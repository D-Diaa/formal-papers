module

public import PaperLib.NumberTheory.Additive.CompleteSequence.FloorScaled

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Positive Perturbation Stability for Complete Scaled Sequences

This module proves Hegyvári's positive perturbation theorem (1995) for complete floor-scaled
sequences: for a strictly increasing sequence `s : ℕ → ℕ` with positive terms, unbounded first
differences `s (n + 1) - s n → ∞`, and asymptotic growth ratio `s (n + 1) < γ * s n` with
`1 < γ < 2`, every complete scaling parameter `α ∈ completeScaleSet s` admits a right-hand
interval `Set.Ico α (α + δ) ⊆ completeScaleSet s` (`δ > 0`).

## Main declarations

- `PaperLib.Nat.Ico_subset_prefixSubsetSums_of_monotone`,
  `PaperLib.Nat.Ico_add_subset_prefixSubsetSums_succ_of_Ico`,
  `PaperLib.Nat.Ico_two_mul_subset_prefixSubsetSums_succ`,
  `PaperLib.Nat.isCompleteSeq_of_Ico_prefixSubsetSums_of_tail_le_two_mul`: prefix-interval
  subset-sum lemmas and a completeness criterion from an initial covered interval plus a tail
  doubling bound.
- `PaperLib.Nat.floorScaleSeq_eq_on_Iic_of_lt`,
  `PaperLib.Nat.floorScaleSeq_succ_le_two_mul_of_ratio`: local constancy of finite prefixes of
  `floorScaleSeq` under small positive perturbations and tail doubling stability under
  `s (n + 1) < γ * s n`.
- `PaperLib.Nat.exists_Ico_subset_completeScaleSet`,
  `PaperLib.Nat.exists_pos_forall_mem_Ico_isCompleteSeq_floorScaleSeq`: Hegyvári's positive
  perturbation stability theorem for `completeScaleSet` and its unpacked completeness form.
- `PaperLib.Nat.exists_Ico_subset_completeScaleSet_floor_three_halves`,
  `PaperLib.Nat.not_exists_Ico_subset_completeScaleSet_two_pow`: positive stability witness for
  `n ↦ ⌊(3 / 2 : ℝ) ^ (n + 1)⌋₊` at `α = 1`, and sharpness witness for `n ↦ 2 ^ n` showing
  that `γ < 2` cannot be relaxed to `γ ≤ 2`.

## References

- J. L. Brown, *Note on Complete Sequences of Integers*, Amer. Math. Monthly **68** (1961), no. 6,
  557, `doi:10.2307/2311150`.
- J. Folkman, *On the Representation of Integers as Sums of Distinct Terms from a Fixed Sequence*,
  Canad. J. Math. **18** (1966), 643–655, `doi:10.4153/cjm-1966-065-2`.
- H. Halberstam and K. F. Roth, *Sequences*, Springer, 1983, ISBN `978-0-387-90801-4`,
  `doi:10.1007/978-1-4613-8227-0`.
- M. B. Nathanson, *Additive Number Theory*, Springer, 1996, ISBN `9781441928481`,
  `doi:10.1007/978-1-4757-3845-2`.
-/

public section

namespace PaperLib.Nat

/-! ### 1. Prefix-Interval Completeness Lemmas -/

private lemma add_mem_prefixSubsetSums_succ {a : ℕ → ℕ} {K m : ℕ}
    (hm : m ∈ prefixSubsetSums a K) : m + a K ∈ prefixSubsetSums a (K + 1) := by
  obtain ⟨F, hFK, rfl⟩ := mem_prefixSubsetSums_iff.mp hm
  have hnotMem : K ∉ F := fun hmem ↦ (Finset.mem_range.mp (hFK hmem)).ne rfl
  refine mem_prefixSubsetSums_iff.mpr ⟨insert K F, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hiF
    · exact Finset.mem_range.mpr (Nat.lt_succ_self i)
    · exact Finset.range_mono (Nat.le_succ K) (hFK hiF)
  · rw [Finset.sum_insert hnotMem, add_comm]

/-- If `a : ℕ → ℕ` is monotone and every natural number `m ≥ N₀` is a finite subset sum of `a`,
then every `m ∈ Set.Ico N₀ (a K)` is already a `K`-prefix subset sum. -/
theorem Ico_subset_prefixSubsetSums_of_monotone {a : ℕ → ℕ} (hmono : Monotone a)
    {N₀ : ℕ} (hcomp : ∀ m ≥ N₀, m ∈ subsetSums a) (K : ℕ) :
    Set.Ico N₀ (a K) ⊆ prefixSubsetSums a K := by
  intro m hm
  rw [Set.mem_Ico] at hm
  obtain ⟨F, hF⟩ := mem_subsetSums_iff.mp (hcomp m hm.1)
  refine mem_prefixSubsetSums_iff.mpr ⟨F, ?_, hF⟩
  intro i hi
  rw [Finset.mem_range]
  by_contra hge
  have hKi : K ≤ i := Nat.le_of_not_lt hge
  have h1 : a K ≤ a i := hmono hKi
  have h2 : a i ≤ ∑ j ∈ F, a j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
  omega

/-- Shifting an interval `Set.Ico N₀ (a K) ⊆ prefixSubsetSums a K` by `a K` yields
`Set.Ico (N₀ + a K) (2 * a K) ⊆ prefixSubsetSums a (K + 1)`. -/
theorem Ico_add_subset_prefixSubsetSums_succ_of_Ico {a : ℕ → ℕ} {N₀ K : ℕ}
    (hIco : Set.Ico N₀ (a K) ⊆ prefixSubsetSums a K) :
    Set.Ico (N₀ + a K) (2 * a K) ⊆ prefixSubsetSums a (K + 1) := by
  intro m hm
  rw [Set.mem_Ico] at hm
  have hsub : m - a K ∈ Set.Ico N₀ (a K) := Set.mem_Ico.mpr ⟨by omega, by omega⟩
  have hadd := add_mem_prefixSubsetSums_succ (hIco hsub)
  rwa [Nat.sub_add_cancel (by omega)] at hadd

/-- Under `Monotone a`, completeness above `N₀`, and `N₀ + a K ≤ a (K + 1)`, the `(K + 1)`-prefix
subset sums cover `Set.Ico N₀ (2 * a K)`. -/
theorem Ico_two_mul_subset_prefixSubsetSums_succ {a : ℕ → ℕ} (hmono : Monotone a)
    {N₀ K : ℕ} (hcomp : ∀ m ≥ N₀, m ∈ subsetSums a) (hgap : N₀ + a K ≤ a (K + 1)) :
    Set.Ico N₀ (2 * a K) ⊆ prefixSubsetSums a (K + 1) := by
  have hK : Set.Ico N₀ (a K) ⊆ prefixSubsetSums a K :=
    Ico_subset_prefixSubsetSums_of_monotone hmono hcomp K
  have hK1 : Set.Ico N₀ (a (K + 1)) ⊆ prefixSubsetSums a (K + 1) :=
    Ico_subset_prefixSubsetSums_of_monotone hmono hcomp (K + 1)
  have hadd : Set.Ico (N₀ + a K) (2 * a K) ⊆ prefixSubsetSums a (K + 1) :=
    Ico_add_subset_prefixSubsetSums_succ_of_Ico hK
  intro m hm
  rw [Set.mem_Ico] at hm
  by_cases hlt : m < a (K + 1)
  · exact hK1 (Set.mem_Ico.mpr ⟨hm.1, hlt⟩)
  · exact hadd (Set.mem_Ico.mpr ⟨by omega, hm.2⟩)

/-- If the `K`-prefix subset sums of `a : ℕ → ℕ` cover `Set.Ico N₀ (B + 1)` with
`N₀ + a K ≤ B + 1`, and every tail term `n ≥ K` satisfies `1 ≤ a n` and `a (n + 1) ≤ 2 * a n`,
then `a` is complete. -/
theorem isCompleteSeq_of_Ico_prefixSubsetSums_of_tail_le_two_mul {a : ℕ → ℕ} {N₀ K B : ℕ}
    (hIco : Set.Ico N₀ (B + 1) ⊆ prefixSubsetSums a K)
    (hgap : N₀ + a K ≤ B + 1)
    (hdbl : ∀ n ≥ K, a (n + 1) ≤ 2 * a n)
    (hpos : ∀ n ≥ K, 1 ≤ a n) :
    IsCompleteSeq a := by
  have hstep : ∀ t : ℕ, ∃ U, B + t ≤ U ∧ N₀ + a (K + t) ≤ U + 1 ∧
      Set.Ico N₀ (U + 1) ⊆ prefixSubsetSums a (K + t) := by
    intro t
    induction t with
    | zero => exact ⟨B, le_rfl, hgap, hIco⟩
    | succ t ih =>
      obtain ⟨U, hBU, hUgap, hUIco⟩ := ih
      refine ⟨U + a (K + t), ?_, ?_, ?_⟩
      · have h1 : 1 ≤ a (K + t) := hpos (K + t) (Nat.le_add_right K t)
        omega
      · have h2 : a (K + t + 1) ≤ 2 * a (K + t) := hdbl (K + t) (Nat.le_add_right K t)
        rw [← add_assoc]
        omega
      · intro m hm
        rw [Set.mem_Ico] at hm
        by_cases hlt : m < U + 1
        · exact prefixSubsetSums_mono (Nat.le_succ (K + t))
            (hUIco (Set.mem_Ico.mpr ⟨hm.1, hlt⟩))
        · have hsub : m - a (K + t) ∈ Set.Ico N₀ (U + 1) :=
            Set.mem_Ico.mpr ⟨by omega, by omega⟩
          have hadd := add_mem_prefixSubsetSums_succ (hUIco hsub)
          rwa [Nat.sub_add_cancel (by omega)] at hadd
  rw [isCompleteSeq_iff]
  refine ⟨N₀, fun m hm ↦ ?_⟩
  obtain ⟨U, hBU, _, hUIco⟩ := hstep m
  have hmU : m ∈ Set.Ico N₀ (U + 1) := Set.mem_Ico.mpr ⟨hm, by omega⟩
  exact prefixSubsetSums_subset_subsetSums a (K + m) (hUIco hmU)

/-! ### 2. Floor-Scaled Stability Lemmas -/

private lemma floorScaleSeq_eq_of_lt_single {s : ℕ → ℕ} {i : ℕ} (hsi : 0 < s i)
    {α : ℝ} (hα : 0 ≤ α) :
    ∃ δ > 0, ∀ β ∈ Set.Ico α (α + δ), floorScaleSeq s β i = floorScaleSeq s α i := by
  have hsi_real : (0 : ℝ) < s i := Nat.cast_pos.mpr hsi
  let δ : ℝ := ((floorScaleSeq s α i : ℝ) + 1 - α * (s i : ℝ)) / (s i : ℝ)
  have hlt : α * (s i : ℝ) < (floorScaleSeq s α i : ℝ) + 1 := by
    rw [floorScaleSeq_apply]
    exact Nat.lt_floor_add_one _
  have hδ_pos : 0 < δ := _root_.div_pos (by linarith) hsi_real
  refine ⟨δ, hδ_pos, ?_⟩
  · intro β hβ
    rw [Set.mem_Ico] at hβ
    have hβ_nonneg : 0 ≤ β := hα.trans hβ.1
    rw [floorScaleSeq_apply, Nat.floor_eq_iff (mul_nonneg hβ_nonneg (Nat.cast_nonneg (s i)))]
    have hle : (floorScaleSeq s α i : ℝ) ≤ α * (s i : ℝ) := by
      rw [floorScaleSeq_apply]
      exact Nat.floor_le (mul_nonneg hα (Nat.cast_nonneg (s i)))
    have hmul_lo : α * (s i : ℝ) ≤ β * (s i : ℝ) :=
      mul_le_mul_of_nonneg_right hβ.1 (Nat.cast_nonneg (s i))
    have hmul_hi : β * (s i : ℝ) <
        (α + ((floorScaleSeq s α i : ℝ) + 1 - α * (s i : ℝ)) / (s i : ℝ)) * (s i : ℝ) :=
      mul_lt_mul_of_pos_right hβ.2 hsi_real
    have hcancel :
        (α + ((floorScaleSeq s α i : ℝ) + 1 - α * (s i : ℝ)) / (s i : ℝ)) * (s i : ℝ) =
          (floorScaleSeq s α i : ℝ) + 1 := by
      rw [add_mul, div_mul_cancel₀ _ hsi_real.ne']
      ring
    exact ⟨hle.trans hmul_lo, hmul_hi.trans_eq hcancel⟩

/-- Given `s : ℕ → ℕ` with positive terms, `0 ≤ α`, and an index bound `M : ℕ`, there exists
`δ > 0` such that `floorScaleSeq s β i = floorScaleSeq s α i` for all `β ∈ Set.Ico α (α + δ)` and
all `i ≤ M`. -/
theorem floorScaleSeq_eq_on_Iic_of_lt {s : ℕ → ℕ} (hs : ∀ i, 0 < s i)
    {α : ℝ} (hα : 0 ≤ α) (M : ℕ) :
    ∃ δ > 0, ∀ β ∈ Set.Ico α (α + δ), ∀ i ≤ M,
      floorScaleSeq s β i = floorScaleSeq s α i := by
  induction M with
  | zero =>
    obtain ⟨δ, hδ, h⟩ := floorScaleSeq_eq_of_lt_single (hs 0) hα
    refine ⟨δ, hδ, fun β hβ i hi ↦ ?_⟩
    rw [Nat.le_zero.mp hi]
    exact h β hβ
  | succ M ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih
    obtain ⟨δ₂, hδ₂, h₂⟩ := floorScaleSeq_eq_of_lt_single (hs (M + 1)) hα
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun β hβ i hi ↦ ?_⟩
    have hβ₁ : β ∈ Set.Ico α (α + δ₁) :=
      ⟨hβ.1, lt_of_lt_of_le hβ.2 (by linarith [min_le_left δ₁ δ₂])⟩
    have hβ₂ : β ∈ Set.Ico α (α + δ₂) :=
      ⟨hβ.1, lt_of_lt_of_le hβ.2 (by linarith [min_le_right δ₁ δ₂])⟩
    rcases Nat.le_succ_iff.mp hi with hiM | rfl
    · exact h₁ β hβ₁ i hiM
    · exact h₂ β hβ₂

/-- If `0 < α`, `1 < γ < 2`, `(s (n + 1) : ℝ) < γ * (s n : ℝ)`, and
`2 ≤ (2 - γ) * α * (s n : ℝ)`, then for every `β ≥ α`, `1 ≤ floorScaleSeq s β n` and
`floorScaleSeq s β (n + 1) ≤ 2 * floorScaleSeq s β n`. -/
theorem floorScaleSeq_succ_le_two_mul_of_ratio {s : ℕ → ℕ} {n : ℕ} {α γ β : ℝ}
    (hα : 0 < α) (hγ1 : 1 < γ) (hγ2 : γ < 2)
    (hratio : (s (n + 1) : ℝ) < γ * (s n : ℝ))
    (hlarge : 2 ≤ (2 - γ) * α * (s n : ℝ))
    (hβ : α ≤ β) :
    1 ≤ floorScaleSeq s β n ∧ floorScaleSeq s β (n + 1) ≤ 2 * floorScaleSeq s β n := by
  have hβ_pos : 0 < β := lt_of_lt_of_le hα hβ
  have hsn_pos : (0 : ℝ) < s n := by
    by_contra hle
    push Not at hle
    have hzero : (s n : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg (s n))
    rw [hzero, mul_zero] at hlarge
    linarith
  have h2γ_pos : 0 < 2 - γ := sub_pos.mpr hγ2
  have h2γ_lt : 2 - γ < 1 := by linarith
  have hαsn_pos : 0 < α * (s n : ℝ) := mul_pos hα hsn_pos
  have hαsn_gt2 : 2 < α * (s n : ℝ) := by
    have hmul : (2 - γ) * (α * (s n : ℝ)) < 1 * (α * (s n : ℝ)) :=
      mul_lt_mul_of_pos_right h2γ_lt hαsn_pos
    linarith
  have hβsn_gt1 : 1 ≤ β * (s n : ℝ) := by
    have hmul : α * (s n : ℝ) ≤ β * (s n : ℝ) :=
      mul_le_mul_of_nonneg_right hβ hsn_pos.le
    linarith
  have h1 : 1 ≤ floorScaleSeq s β n := by
    rw [floorScaleSeq_apply, Nat.one_le_floor_iff]
    exact hβsn_gt1
  have hβ_ratio : β * (s (n + 1) : ℝ) < γ * (β * (s n : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_left hratio hβ_pos
    linarith
  have hgap_β : 2 ≤ (2 - γ) * (β * (s n : ℝ)) := by
    have hmul : (2 - γ) * α * (s n : ℝ) ≤ (2 - γ) * β * (s n : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβ h2γ_pos.le) hsn_pos.le
    linarith
  have hlt_floor : β * (s (n + 1) : ℝ) < 2 * (floorScaleSeq s β n : ℝ) := by
    have hlt1 : β * (s n : ℝ) < (floorScaleSeq s β n : ℝ) + 1 := by
      rw [floorScaleSeq_apply]
      exact Nat.lt_floor_add_one _
    linarith
  have h2 : floorScaleSeq s β (n + 1) ≤ 2 * floorScaleSeq s β n := by
    have hle_real : (floorScaleSeq s β (n + 1) : ℝ) ≤ β * (s (n + 1) : ℝ) := by
      rw [floorScaleSeq_apply]
      exact Nat.floor_le (mul_nonneg hβ_pos.le (Nat.cast_nonneg (s (n + 1))))
    have hlt_nat :
        ((floorScaleSeq s β (n + 1) : ℕ) : ℝ) < ((2 * floorScaleSeq s β n : ℕ) : ℝ) := by
      push_cast
      exact lt_of_le_of_lt hle_real hlt_floor
    exact le_of_lt (Nat.cast_lt.mp hlt_nat)
  exact ⟨h1, h2⟩

/-! ### 3. Hegyvári's Positive Perturbation Theorem (1995) -/

/-- Hegyvári's positive perturbation theorem (1995): if `s : ℕ → ℕ` is strictly increasing with
positive terms, `s (n + 1) - s n → ∞`, and eventually `(s (n + 1) : ℝ) < γ * (s n : ℝ)` for some
`1 < γ < 2`, then every `α ∈ completeScaleSet s` admits `δ > 0` with
`Set.Ico α (α + δ) ⊆ completeScaleSet s`. -/
theorem exists_Ico_subset_completeScaleSet {s : ℕ → ℕ} (hs_mono : StrictMono s)
    (hs_pos : ∀ n, 0 < s n)
    (h_diff : Filter.Tendsto (fun n ↦ s (n + 1) - s n) Filter.atTop Filter.atTop)
    {γ α : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    (h_ratio : ∀ᶠ n in Filter.atTop, (s (n + 1) : ℝ) < γ * (s n : ℝ))
    (hα : α ∈ completeScaleSet s) :
    ∃ δ > 0, Set.Ico α (α + δ) ⊆ completeScaleSet s := by
  obtain ⟨hα_pos, hα_comp⟩ := mem_completeScaleSet_iff.mp hα
  obtain ⟨N₀, hN₀⟩ := isCompleteSeq_iff.mp hα_comp
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp h_ratio
  have h2γ_pos : 0 < 2 - γ := sub_pos.mpr hγ2
  have hc_pos : 0 < (2 - γ) * α := mul_pos h2γ_pos hα_pos
  let K₂ : ℕ := Nat.ceil (((N₀ : ℝ) + 2) / ((2 - γ) * α))
  have hK₂ : ∀ n ≥ K₂, (N₀ : ℝ) + 2 ≤ (2 - γ) * α * (s n : ℝ) := by
    intro n hn
    have hceil : ((N₀ : ℝ) + 2) / ((2 - γ) * α) ≤ (K₂ : ℝ) := Nat.le_ceil _
    have hns : (K₂ : ℝ) ≤ (s n : ℝ) := by
      exact_mod_cast hn.trans (hs_mono.id_le n)
    have hle := hceil.trans hns
    have hmul := (div_le_iff₀ hc_pos).mp hle
    linarith
  obtain ⟨K₃, hK₃⟩ := Filter.tendsto_atTop_atTop.mp h_diff (Nat.ceil (((N₀ : ℝ) + 1) / α))
  let K : ℕ := max K₁ (max K₂ K₃)
  have hK_K₁ : K₁ ≤ K := le_max_left _ _
  have hK_K₂ : K₂ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hK_K₃ : K₃ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have hlarge : ∀ n ≥ K, 2 ≤ (2 - γ) * α * (s n : ℝ) := by
    intro n hn
    have h := hK₂ n (hK_K₂.trans hn)
    have hN0_nonneg : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg N₀
    linarith
  have hgap_succ : N₀ + floorScaleSeq s α K ≤ floorScaleSeq s α (K + 1) := by
    have hdiffK : Nat.ceil (((N₀ : ℝ) + 1) / α) ≤ s (K + 1) - s K := hK₃ K hK_K₃
    have hdiff_real : ((N₀ : ℝ) + 1) / α ≤ ((s (K + 1) - s K : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hdiffK)
    have hs_le : s K ≤ s (K + 1) := (hs_mono (Nat.lt_succ_self K)).le
    rw [Nat.cast_sub hs_le] at hdiff_real
    have hmul : (N₀ : ℝ) + 1 ≤ α * ((s (K + 1) : ℝ) - (s K : ℝ)) := by
      have h := (div_le_iff₀ hα_pos).mp hdiff_real
      linarith
    have hleK : (floorScaleSeq s α K : ℝ) ≤ α * (s K : ℝ) := by
      rw [floorScaleSeq_apply]
      exact Nat.floor_le (mul_nonneg hα_pos.le (Nat.cast_nonneg (s K)))
    have hltK1 : α * (s (K + 1) : ℝ) < (floorScaleSeq s α (K + 1) : ℝ) + 1 := by
      rw [floorScaleSeq_apply]
      exact Nat.lt_floor_add_one _
    have hlt_nat :
        ((N₀ + floorScaleSeq s α K : ℕ) : ℝ) < (floorScaleSeq s α (K + 1) : ℝ) := by
      push_cast
      linarith
    exact (Nat.cast_lt.mp hlt_nat).le
  have hIco_K1 :
      Set.Ico N₀ (2 * floorScaleSeq s α K) ⊆ prefixSubsetSums (floorScaleSeq s α) (K + 1) :=
    Ico_two_mul_subset_prefixSubsetSums_succ
      (floorScaleSeq_monotone hs_mono.monotone hα_pos.le) hN₀ hgap_succ
  have hK_pos : 1 ≤ floorScaleSeq s α K :=
    (floorScaleSeq_succ_le_two_mul_of_ratio hα_pos hγ1 hγ2 (hK₁ K hK_K₁)
      (hlarge K le_rfl) le_rfl).1
  have hgap_B : N₀ + floorScaleSeq s α (K + 1) ≤ 2 * floorScaleSeq s α K := by
    have hleK1 : (floorScaleSeq s α (K + 1) : ℝ) ≤ α * (s (K + 1) : ℝ) := by
      rw [floorScaleSeq_apply]
      exact Nat.floor_le (mul_nonneg hα_pos.le (Nat.cast_nonneg (s (K + 1))))
    have hratio_α : α * (s (K + 1) : ℝ) < γ * (α * (s K : ℝ)) := by
      have hmul := mul_lt_mul_of_pos_left (hK₁ K hK_K₁) hα_pos
      linarith
    have hltK : α * (s K : ℝ) < (floorScaleSeq s α K : ℝ) + 1 := by
      rw [floorScaleSeq_apply]
      exact Nat.lt_floor_add_one _
    have hK₂K := hK₂ K hK_K₂
    have hlt_nat :
        ((N₀ + floorScaleSeq s α (K + 1) : ℕ) : ℝ) < ((2 * floorScaleSeq s α K : ℕ) : ℝ) := by
      push_cast
      linarith
    exact (Nat.cast_lt.mp hlt_nat).le
  obtain ⟨δ, hδ, hconst⟩ := floorScaleSeq_eq_on_Iic_of_lt hs_pos hα_pos.le (K + 1)
  refine ⟨δ, hδ, fun β hβ ↦ ?_⟩
  rw [mem_completeScaleSet_iff]
  refine ⟨lt_of_lt_of_le hα_pos hβ.1, ?_⟩
  let B : ℕ := 2 * floorScaleSeq s α K - 1
  have hB : B + 1 = 2 * floorScaleSeq s α K := Nat.sub_add_cancel (by omega)
  refine isCompleteSeq_of_Ico_prefixSubsetSums_of_tail_le_two_mul
    (N₀ := N₀) (K := K + 1) (B := B) ?_ ?_
    (fun n hn ↦ (floorScaleSeq_succ_le_two_mul_of_ratio hα_pos hγ1 hγ2
      (hK₁ n (hK_K₁.trans (Nat.le_of_succ_le hn)))
      (hlarge n (Nat.le_of_succ_le hn)) hβ.1).2)
    (fun n hn ↦ (floorScaleSeq_succ_le_two_mul_of_ratio hα_pos hγ1 hγ2
      (hK₁ n (hK_K₁.trans (Nat.le_of_succ_le hn)))
      (hlarge n (Nat.le_of_succ_le hn)) hβ.1).1)
  · intro m hm
    rw [hB] at hm
    obtain ⟨F, hFK1, hFsum⟩ := mem_prefixSubsetSums_iff.mp (hIco_K1 hm)
    refine mem_prefixSubsetSums_iff.mpr ⟨F, hFK1, ?_⟩
    calc
      ∑ i ∈ F, floorScaleSeq s β i = ∑ i ∈ F, floorScaleSeq s α i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact hconst β hβ i (Finset.mem_range.mp (hFK1 hi)).le
      _ = m := hFsum
  · rw [hconst β hβ (K + 1) le_rfl, hB]
    exact hgap_B

/-- Unpacked form of Hegyvári's positive perturbation theorem: under the same growth assumptions on
`s`, if `0 < α` and `floorScaleSeq s α` is complete, then `floorScaleSeq s β` is complete for all
`β ∈ Set.Ico α (α + δ)` for some `δ > 0`. -/
theorem exists_pos_forall_mem_Ico_isCompleteSeq_floorScaleSeq {s : ℕ → ℕ}
    (hs_mono : StrictMono s) (hs_pos : ∀ n, 0 < s n)
    (h_diff : Filter.Tendsto (fun n ↦ s (n + 1) - s n) Filter.atTop Filter.atTop)
    {γ α : ℝ} (hγ1 : 1 < γ) (hγ2 : γ < 2)
    (h_ratio : ∀ᶠ n in Filter.atTop, (s (n + 1) : ℝ) < γ * (s n : ℝ))
    (hα_pos : 0 < α) (hα_comp : IsCompleteSeq (floorScaleSeq s α)) :
    ∃ δ > 0, ∀ β ∈ Set.Ico α (α + δ), IsCompleteSeq (floorScaleSeq s β) := by
  obtain ⟨δ, hδ, hsub⟩ := exists_Ico_subset_completeScaleSet hs_mono hs_pos h_diff hγ1 hγ2 h_ratio
    (mem_completeScaleSet_iff.mpr ⟨hα_pos, hα_comp⟩)
  exact ⟨δ, hδ, fun β hβ ↦ (mem_completeScaleSet_iff.mp (hsub hβ)).2⟩

/-! ### 4. Positive and Sharpness Witnesses -/

/-- For the sequence `s n = ⌊(3 / 2 : ℝ) ^ (n + 1)⌋₊`, the scaling parameter `1` lies in
`completeScaleSet s` together with a whole right-hand interval `Set.Ico 1 (1 + δ)`. -/
theorem exists_Ico_subset_completeScaleSet_floor_three_halves :
    ∃ δ > 0, Set.Ico (1 : ℝ) (1 + δ) ⊆ completeScaleSet (fun n ↦ ⌊(3 / 2 : ℝ) ^ (n + 1)⌋₊) := by
  let s : ℕ → ℕ := fun n ↦ ⌊(3 / 2 : ℝ) ^ (n + 1)⌋₊
  have hs0 : s 0 = 1 := by
    rw [show s 0 = ⌊(3 / 2 : ℝ) ^ (0 + 1)⌋₊ from rfl]
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hs1 : s 1 = 2 := by
    rw [show s 1 = ⌊(3 / 2 : ℝ) ^ (1 + 1)⌋₊ from rfl]
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hs2 : s 2 = 3 := by
    rw [show s 2 = ⌊(3 / 2 : ℝ) ^ (2 + 1)⌋₊ from rfl]
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hs_mono : StrictMono s := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    rcases n with _ | n
    · rw [hs0, hs1]
      omega
    · have hpow_ge : (9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ (n + 2) := by
        have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2)
          (show 2 ≤ n + 2 by omega)
        norm_num at h
        exact h
      have hle_real : (s (n + 1) : ℝ) ≤ (3 / 2 : ℝ) ^ (n + 2) :=
        Nat.floor_le (by positivity)
      have hpow_step : (3 / 2 : ℝ) ^ (n + 3) =
          (3 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (n + 2) := by
        ring
      have hsucc : ((s (n + 1) + 1 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) ^ (n + 3) := by
        push_cast
        linarith
      exact Nat.lt_of_succ_le (Nat.le_floor hsucc)
  have hs_pos : ∀ n, 0 < s n := fun n ↦ by
    have h0 : 0 < s 0 := by omega
    exact lt_of_lt_of_le h0 (hs_mono.monotone (Nat.zero_le n))
  have hs_dbl : ∀ n, s (n + 1) ≤ 2 * s n := by
    intro n
    rcases n with _ | _ | n
    · rw [hs0, hs1]
    · rw [hs1, hs2]
      omega
    · have hpow_ge : (27 / 8 : ℝ) ≤ (3 / 2 : ℝ) ^ (n + 3) := by
        have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2)
          (show 3 ≤ n + 3 by omega)
        norm_num at h
        exact h
      have hlt_sn : (3 / 2 : ℝ) ^ (n + 3) < (s (n + 2) : ℝ) + 1 := Nat.lt_floor_add_one _
      have hle_sn1 : (s (n + 3) : ℝ) ≤ (3 / 2 : ℝ) ^ (n + 4) := Nat.floor_le (by positivity)
      have hpow_step : (3 / 2 : ℝ) ^ (n + 4) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (n + 3) := by
        ring
      have hlt_nat : (s (n + 3) : ℝ) < ((2 * s (n + 2) + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      exact Nat.le_of_lt_succ (Nat.cast_lt.mp hlt_nat)
  have h1_mem : (1 : ℝ) ∈ completeScaleSet s := by
    refine mem_completeScaleSet_iff.mpr ⟨zero_lt_one, ?_⟩
    have hstrong : IsStronglyCompleteSeq s :=
      isStronglyCompleteSeq_of_le_two_mul hs0 hs_mono.monotone hs_dbl
    refine hstrong.isCompleteSeq.congr fun n ↦ ?_
    rw [floorScaleSeq_apply, one_mul, Nat.floor_natCast]
  have hbern : ∀ n : ℕ, 1 + ((n + 1 : ℕ) : ℝ) * (1 / 2) ≤ (3 / 2 : ℝ) ^ (n + 1) := by
    intro n
    have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) (n + 1)
    norm_num at h ⊢
    exact h
  have h_diff : Filter.Tendsto (fun n ↦ s (n + 1) - s n) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨4 * M + 5, fun n hn ↦ ?_⟩
    have hle_sn : (s n : ℝ) ≤ (3 / 2 : ℝ) ^ (n + 1) := Nat.floor_le (by positivity)
    have hlt_sn1 : (3 / 2 : ℝ) ^ (n + 2) < (s (n + 1) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow_step : (3 / 2 : ℝ) ^ (n + 2) =
        (3 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (n + 1) := by
      ring
    have hb := hbern n
    have hn_real : (4 * M + 5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsub_gt : (M : ℝ) < (s (n + 1) : ℝ) - (s n : ℝ) := by
      push_cast at hb
      linarith
    have hs_le : s n ≤ s (n + 1) := (hs_mono (Nat.lt_succ_self n)).le
    have hlt_nat : (M : ℝ) < ((s (n + 1) - s n : ℕ) : ℝ) := by
      rw [Nat.cast_sub hs_le]
      exact hsub_gt
    exact (Nat.cast_lt.mp hlt_nat).le
  have h_ratio : ∀ᶠ n in Filter.atTop, (s (n + 1) : ℝ) < (7 / 4 : ℝ) * (s n : ℝ) := by
    rw [Filter.eventually_atTop]
    refine ⟨12, fun n hn ↦ ?_⟩
    have hle_sn1 : (s (n + 1) : ℝ) ≤ (3 / 2 : ℝ) ^ (n + 2) := Nat.floor_le (by positivity)
    have hlt_sn : (3 / 2 : ℝ) ^ (n + 1) < (s n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow_step : (3 / 2 : ℝ) ^ (n + 2) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ (n + 1) := by
      ring
    have hb := hbern n
    have hn_real : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hge7 : (7 : ℝ) ≤ (3 / 2 : ℝ) ^ (n + 1) := by
      push_cast at hb
      linarith
    linarith
  exact exists_Ico_subset_completeScaleSet hs_mono hs_pos h_diff
    (by norm_num : (1 : ℝ) < 7 / 4) (by norm_num : (7 / 4 : ℝ) < 2) h_ratio h1_mem

/-- For `s n = 2 ^ n`, even though `1 ∈ completeScaleSet s`, no positive right-hand interval
`Set.Ico 1 (1 + δ)` is contained in `completeScaleSet s`, demonstrating sharpness of `γ < 2`. -/
theorem not_exists_Ico_subset_completeScaleSet_two_pow :
    ¬ ∃ δ > 0, Set.Ico (1 : ℝ) (1 + δ) ⊆ completeScaleSet (fun n ↦ 2 ^ n) := by
  rintro ⟨δ, hδ, hsub⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  let k : ℕ := m + 1
  have hk_lt_pow : k < 2 ^ k := Nat.lt_two_pow_self
  have hpow_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hk_real_lt : (k : ℝ) < (2 ^ k : ℝ) := by exact_mod_cast hk_lt_pow
  have hdiv_lt : 1 / (2 ^ k : ℝ) < δ :=
    lt_trans (one_div_lt_one_div_of_lt (by positivity) hk_real_lt) (by simpa [k] using hm)
  let α : ℝ := 1 + 1 / (2 ^ k : ℝ)
  have hα_mem : α ∈ Set.Ico (1 : ℝ) (1 + δ) := ⟨le_add_of_nonneg_right (by positivity), by linarith⟩
  obtain ⟨_, hcomp⟩ := mem_completeScaleSet_iff.mp (hsub hα_mem)
  obtain ⟨N, hN⟩ := isCompleteSeq_iff.mp hcomp
  let a : ℕ → ℕ := floorScaleSeq (fun n ↦ 2 ^ n) α
  have ha_lt : ∀ i < k, a i = 2 ^ i := by
    intro i hi
    change floorScaleSeq (fun n ↦ 2 ^ n) α i = 2 ^ i
    rw [floorScaleSeq_apply, Nat.floor_eq_iff (by positivity)]
    have hpow_lt : (2 ^ i : ℕ) < 2 ^ k := Nat.pow_lt_pow_right (by omega) hi
    have hpow_lt_real : (2 ^ i : ℝ) < (2 ^ k : ℝ) := by exact_mod_cast hpow_lt
    have hdiv_lt_one : (2 ^ i : ℝ) / (2 ^ k : ℝ) < 1 := (div_lt_one hpow_pos).mpr hpow_lt_real
    have hmul : α * ((2 ^ i : ℕ) : ℝ) = ((2 ^ i : ℕ) : ℝ) + (2 ^ i : ℝ) / (2 ^ k : ℝ) := by
      dsimp [α]
      push_cast
      ring
    rw [hmul]
    exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩
  have ha_ge : ∀ i, k ≤ i → a i = (2 ^ k + 1) * 2 ^ (i - k) := by
    intro i hi
    change floorScaleSeq (fun n ↦ 2 ^ n) α i = (2 ^ k + 1) * 2 ^ (i - k)
    rw [floorScaleSeq_apply]
    have hpow_split : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hi]
    have hmul : α * ((2 ^ i : ℕ) : ℝ) = (((2 ^ k + 1) * 2 ^ (i - k) : ℕ) : ℝ) := by
      rw [hpow_split]
      dsimp [α]
      push_cast
      rw [add_mul, one_mul, ← mul_assoc, div_mul_cancel₀ _ hpow_pos.ne']
      ring
    rw [hmul, Nat.floor_natCast]
  have hsum_range : ∀ t : ℕ, ∑ i ∈ Finset.range t, 2 ^ i < 2 ^ t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ, Nat.pow_succ']
      omega
  obtain ⟨F, hF⟩ := hN ((2 ^ k + 1) * N + 2 ^ k) (by
    have h1 : 1 ≤ 2 ^ k + 1 := by omega
    nlinarith)
  have hsum_split :
      ∑ i ∈ F, a i = ∑ i ∈ F.filter (· < k), a i + ∑ i ∈ F.filter (fun i ↦ ¬ i < k), a i :=
    (Finset.sum_filter_add_sum_filter_not F (· < k) a).symm
  have hlow_lt : ∑ i ∈ F.filter (· < k), a i < 2 ^ k := by
    calc
      ∑ i ∈ F.filter (· < k), a i = ∑ i ∈ F.filter (· < k), 2 ^ i := by
        refine Finset.sum_congr rfl fun i hi ↦ ha_lt i (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i ∈ Finset.range k, 2 ^ i := by
        refine Finset.sum_le_sum_of_subset fun i hi ↦ ?_
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      _ < 2 ^ k := hsum_range k
  have hhigh_dvd : (2 ^ k + 1) ∣ ∑ i ∈ F.filter (fun i ↦ ¬ i < k), a i := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have hki : k ≤ i := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
    rw [ha_ge i hki]
    exact dvd_mul_right (2 ^ k + 1) (2 ^ (i - k))
  obtain ⟨q, hq⟩ := hhigh_dvd
  have hmod1 : (∑ i ∈ F, a i) % (2 ^ k + 1) < 2 ^ k := by
    rw [hsum_split, hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    exact hlow_lt
  have hmod2 : ((2 ^ k + 1) * N + 2 ^ k) % (2 ^ k + 1) = 2 ^ k := by
    rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [hF, hmod2] at hmod1
  exact lt_irrefl (2 ^ k) hmod1

end PaperLib.Nat
