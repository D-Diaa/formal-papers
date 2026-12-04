module

public import PaperLib.Probability.Exchangeability.Randomization

import Mathlib.MeasureTheory.Measure.Count

/-!
# Conformal Prediction: Plausibility Contours and Finite-Sample Validity

This module develops finite-sample distribution-free conformal prediction on top of `Mathlib` and
`PaperLib.Probability.Exchangeability.Randomization`. All results are proved under standard Lean
axioms:

1. **Leave-One-Out Bags, Nonconformity Scores, Plausibility Contours, and Conformal Regions**:
   computable `PaperLib.Statistics.Conformal.leaveOneOutBag` with permutation equivariance
   (`PaperLib.Statistics.Conformal.leaveOneOutBag_comp_perm`), `Multiset.erase` equivalence
   (`PaperLib.Statistics.Conformal.leaveOneOutBag_eq_erase`), and calibration-bag evaluation at
   `Fin.last n`; computable `PaperLib.Statistics.Conformal.conformalScore` with permutation
   equivariance (`PaperLib.Statistics.Conformal.conformalScore_comp_perm`);
   `PaperLib.Statistics.Conformal.conformalPlausibility` with nonnegativity, unit upper bound,
   strict positivity, and monotone/strictly-increasing score-transformation properties
   (`PaperLib.Statistics.Conformal.conformalPlausibility_comp_strictMono`); and
   `PaperLib.Statistics.Conformal.conformalRegion`.
2. **Combinatorial Tail-Count Bounds and Finite-Sample Conformal Validity**:
   the deterministic tie-safe rank-counting inequality
   `PaperLib.Statistics.Conformal.card_filter_count_ge_lt_le`, exact tie-free rank counting
   `PaperLib.Statistics.Conformal.card_filter_count_ge_lt_eq_of_injective`, measurability and
   exchangeability preservation of leave-one-out conformal scores
   (`PaperLib.Statistics.Conformal.aemeasurable_conformalScore` and
   `PaperLib.ProbabilityTheory.IsExchangeable.conformalScore`), preimage and probability
   identification between conformal regions and tail counts
   (`PaperLib.Statistics.Conformal.conformalRegion_preimage_eq` and
   `PaperLib.Statistics.Conformal.measureReal_conformalRegion_eq_tailCount`), finite-sample
   coverage lower bounds for `0 ≤ αLevel`
   (`PaperLib.ProbabilityTheory.IsExchangeable.measureReal_tailCount_ge` and
   `PaperLib.Statistics.Conformal.conformalRegion_coverage_ge`), exact tie-free coverage identity
   on `Set.Icc 0 1` (`PaperLib.ProbabilityTheory.IsExchangeable.measureReal_tailCount_eq_of_ae_ne`
   and `PaperLib.Statistics.Conformal.conformalRegion_coverage_eq_of_ae_pairwise_ne`), tie-free
   upper coverage bounds for `αLevel ≤ 1 + 1 / (n + 1)`
   (`PaperLib.ProbabilityTheory.IsExchangeable.measureReal_tailCount_le_of_ae_ne` and
   `PaperLib.Statistics.Conformal.conformalRegion_coverage_le_of_ae_pairwise_ne`), and strict
   positivity of excess coverage (`PaperLib.Statistics.Conformal.lt_conformalUpperCoverage`) with
   asymptotic convergence from above
   (`PaperLib.Statistics.Conformal.tendsto_conformalUpperCoverage_atTop`).

## Main definitions

- `PaperLib.Statistics.Conformal.leaveOneOutBag`
- `PaperLib.Statistics.Conformal.conformalScore`
- `PaperLib.Statistics.Conformal.conformalPlausibility`
- `PaperLib.Statistics.Conformal.conformalRegion`
- `PaperLib.Statistics.Conformal.conformalUpperCoverage`

## Main results

- `PaperLib.Statistics.Conformal.leaveOneOutBag_comp_perm`,
  `PaperLib.Statistics.Conformal.leaveOneOutBag_snoc_last`,
  `PaperLib.Statistics.Conformal.conformalScore_comp_perm`.
- `PaperLib.Statistics.Conformal.conformalPlausibility_nonneg`,
  `PaperLib.Statistics.Conformal.conformalPlausibility_le_one`,
  `PaperLib.Statistics.Conformal.inv_natCast_succ_le_conformalPlausibility`,
  `PaperLib.Statistics.Conformal.conformalPlausibility_pos`,
  `PaperLib.Statistics.Conformal.mem_conformalRegion_iff`,
  `PaperLib.Statistics.Conformal.conformalPlausibility_comp_strictMono`,
  `PaperLib.Statistics.Conformal.conformalRegion_comp_strictMono`,
  `PaperLib.Statistics.Conformal.conformalPlausibility_comp_mono`,
  `PaperLib.Statistics.Conformal.conformalRegion_comp_mono`.
- `PaperLib.Statistics.Conformal.card_filter_count_ge_lt_le`,
  `PaperLib.Statistics.Conformal.card_filter_count_ge_lt_eq_of_injective`,
  `PaperLib.Statistics.Conformal.aemeasurable_conformalScore`,
  `PaperLib.Statistics.Conformal.conformalRegion_preimage_eq`.
- `PaperLib.ProbabilityTheory.IsExchangeable.measureReal_tailCount_ge`,
  `PaperLib.ProbabilityTheory.IsExchangeable.conformalScore`,
  `PaperLib.ProbabilityTheory.IsExchangeable.measureReal_tailCount_eq_of_ae_ne`,
  `PaperLib.ProbabilityTheory.IsExchangeable.measureReal_tailCount_le_of_ae_ne`.
- `PaperLib.Statistics.Conformal.measureReal_conformalRegion_eq_tailCount`,
  `PaperLib.Statistics.Conformal.conformalRegion_coverage_ge`,
  `PaperLib.Statistics.Conformal.conformalRegion_coverage_eq_of_ae_pairwise_ne`,
  `PaperLib.Statistics.Conformal.conformalRegion_coverage_le_of_ae_pairwise_ne`,
  `PaperLib.Statistics.Conformal.lt_conformalUpperCoverage`,
  `PaperLib.Statistics.Conformal.tendsto_conformalUpperCoverage_atTop`,
  `PaperLib.Statistics.Conformal.tendsto_conformalUpperCoverage_atTop_nhds`.

## References

- V. Vovk, A. Gammerman, and G. Shafer, *Algorithmic Learning in a Random World*, 2nd ed.,
  Springer, 2022, doi:10.1007/978-3-031-06649-8.
- G. Shafer and V. Vovk, *A tutorial on conformal prediction*, J. Mach. Learn. Res. 9 (2008),
  371--421, doi:10.48550/arxiv.0706.3188.
- J. Lei, M. G'Sell, A. Rinaldo, R. J. Tibshirani, and L. Wasserman, *Distribution-Free Predictive
  Inference for Regression*, J. Amer. Statist. Assoc. 113 (2018), no. 523, 1094--1111,
  doi:10.1080/01621459.2017.1307116.

## Tags

conformal prediction, plausibility contour, exchangeability, finite-sample validity, rank counting
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace PaperLib.Statistics.Conformal

/-! ### Leave-One-Out Bags, Nonconformity Scores, Plausibility Contours, and Regions -/

section CoreConformal

variable {α : Type*} {n : ℕ}

/-- Leave-one-out multiset obtained by deleting the `i`-th observation `z i` from the full
`(n + 1)`-tuple `z : Fin (n + 1) → α`. -/
def leaveOneOutBag {α : Type*} {n : ℕ} (z : Fin (n + 1) → α)
    (i : Fin (n + 1)) : Multiset α :=
  (Finset.univ.erase i).val.map z

/-- Definitional unfolding of `PaperLib.Statistics.Conformal.leaveOneOutBag`. -/
lemma leaveOneOutBag_def (z : Fin (n + 1) → α) (i : Fin (n + 1)) :
    leaveOneOutBag z i = (Finset.univ.erase i).val.map z := by
  rfl

/-- Equivalence between `PaperLib.Statistics.Conformal.leaveOneOutBag` and `Multiset.erase` on
`Multiset.ofList (List.ofFn z)`. -/
lemma leaveOneOutBag_eq_erase [DecidableEq α] (z : Fin (n + 1) → α) (i : Fin (n + 1)) :
    leaveOneOutBag z i = (Multiset.ofList (List.ofFn z)).erase (z i) := by
  have h_univ : (Finset.univ : Finset (Fin (n + 1))).val =
      i ::ₘ (Finset.univ.erase i).val :=
    (Multiset.cons_erase (Finset.mem_univ i)).symm
  have h_ofFn : Multiset.ofList (List.ofFn z) =
      (Finset.univ : Finset (Fin (n + 1))).val.map z := by
    rw [List.ofFn_eq_map, ← Multiset.map_coe]
    rfl
  rw [leaveOneOutBag_def, h_ofFn, h_univ, Multiset.map_cons, Multiset.erase_cons_head]

/-- Permuting coordinates of `z` commutes with `PaperLib.Statistics.Conformal.leaveOneOutBag`. -/
@[simp, grind =]
lemma leaveOneOutBag_comp_perm (z : Fin (n + 1) → α) (σ : Equiv.Perm (Fin (n + 1)))
    (i : Fin (n + 1)) :
    leaveOneOutBag (z ∘ σ) i = leaveOneOutBag z (σ i) := by
  rw [leaveOneOutBag_def, leaveOneOutBag_def, ← Multiset.map_map]
  congr 1
  have h : (Finset.univ.erase i).map σ.toEmbedding = Finset.univ.erase (σ i) := by
    ext j
    simp
  exact congr_arg Finset.val h

/-- Deleting the appended test point `Fin.last n` from `Fin.snoc y yNew` recovers the calibration
multiset of `y : Fin n → α`. -/
lemma leaveOneOutBag_snoc_last (y : Fin n → α) (yNew : α) :
    leaveOneOutBag (Fin.snoc y yNew) (Fin.last n) = Multiset.ofList (List.ofFn y) := by
  rw [leaveOneOutBag_def]
  have h_erase : Finset.univ.erase (Fin.last n) =
      (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro k
      simp [Fin.castSucc_inj]
  have h_ofFn : Multiset.ofList (List.ofFn y) =
      (Finset.univ : Finset (Fin n)).val.map y := by
    rw [List.ofFn_eq_map, ← Multiset.map_coe]
    rfl
  rw [h_erase, Finset.map_val, Multiset.map_map, h_ofFn]
  refine Multiset.map_congr rfl fun k _ ↦ ?_
  simp

/-- Leave-one-out nonconformity score `Δ (leaveOneOutBag z i) (z i)` assigned to observation `i`
within an `(n + 1)`-tuple `z : Fin (n + 1) → α`. -/
def conformalScore {α : Type*} {n : ℕ} (Δ : Multiset α → α → ℝ)
    (z : Fin (n + 1) → α) (i : Fin (n + 1)) : ℝ :=
  Δ (leaveOneOutBag z i) (z i)

/-- Definitional unfolding of `PaperLib.Statistics.Conformal.conformalScore`. -/
lemma conformalScore_def (Δ : Multiset α → α → ℝ) (z : Fin (n + 1) → α) (i : Fin (n + 1)) :
    conformalScore Δ z i = Δ (leaveOneOutBag z i) (z i) := by
  rfl

/-- Permuting coordinates of `z` commutes with `PaperLib.Statistics.Conformal.conformalScore`. -/
@[simp, grind =]
lemma conformalScore_comp_perm (Δ : Multiset α → α → ℝ) (z : Fin (n + 1) → α)
    (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    conformalScore Δ (z ∘ σ) i = conformalScore Δ z (σ i) := by
  simp only [conformalScore_def, leaveOneOutBag_comp_perm, Function.comp_apply]

/-- Conformal plausibility contour (p-value) of candidate label `yNew : α` given calibration
sample `y : Fin n → α` and nonconformity measure `Δ`. -/
noncomputable def conformalPlausibility {α : Type*} (Δ : Multiset α → α → ℝ) {n : ℕ}
    (y : Fin n → α) (yNew : α) : ℝ :=
  ((n + 1 : ℕ) : ℝ)⁻¹ *
    ∑ i : Fin (n + 1), if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
      conformalScore Δ (Fin.snoc y yNew) i then (1 : ℝ) else 0

/-- Definitional unfolding of `PaperLib.Statistics.Conformal.conformalPlausibility`. -/
lemma conformalPlausibility_def (Δ : Multiset α → α → ℝ) (y : Fin n → α) (yNew : α) :
    conformalPlausibility Δ y yNew =
      ((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (n + 1), if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
          conformalScore Δ (Fin.snoc y yNew) i then (1 : ℝ) else 0 := by
  rfl

/-- Nonnegativity of `PaperLib.Statistics.Conformal.conformalPlausibility`. -/
theorem conformalPlausibility_nonneg (Δ : Multiset α → α → ℝ) (y : Fin n → α) (yNew : α) :
    0 ≤ conformalPlausibility Δ y yNew := by
  rw [conformalPlausibility_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ ↦ ?_)
  split_ifs <;> norm_num

/-- Upper bound `conformalPlausibility Δ y yNew ≤ 1`. -/
theorem conformalPlausibility_le_one (Δ : Multiset α → α → ℝ) (y : Fin n → α) (yNew : α) :
    conformalPlausibility Δ y yNew ≤ 1 := by
  rw [conformalPlausibility_def]
  have h_sum : (∑ i : Fin (n + 1), if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
      conformalScore Δ (Fin.snoc y yNew) i then (1 : ℝ) else 0) ≤ ((n + 1 : ℕ) : ℝ) := by
    calc ∑ i : Fin (n + 1), (if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
          conformalScore Δ (Fin.snoc y yNew) i then (1 : ℝ) else 0)
        ≤ ∑ _i : Fin (n + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs <;> norm_num
      _ = ((n + 1 : ℕ) : ℝ) := by simp
  have h_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  calc ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ i : Fin (n + 1),
          if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
            conformalScore Δ (Fin.snoc y yNew) i then (1 : ℝ) else 0)
      ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left h_sum (inv_nonneg.mpr h_pos.le)
    _ = 1 := inv_mul_cancel₀ h_pos.ne'

/-- Lower bound `((n + 1 : ℕ) : ℝ)⁻¹ ≤ conformalPlausibility Δ y yNew` from self-comparison at
`Fin.last n`. -/
theorem inv_natCast_succ_le_conformalPlausibility (Δ : Multiset α → α → ℝ) (y : Fin n → α)
    (yNew : α) :
    ((n + 1 : ℕ) : ℝ)⁻¹ ≤ conformalPlausibility Δ y yNew := by
  rw [conformalPlausibility_def]
  have h_term : (1 : ℝ) ≤ ∑ i : Fin (n + 1),
      if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
        conformalScore Δ (Fin.snoc y yNew) i then (1 : ℝ) else 0 := by
    have h_le := Finset.single_le_sum
      (f := fun i ↦ if conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
        conformalScore Δ (Fin.snoc y yNew) i then (1 : ℝ) else 0)
      (fun i _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ (Fin.last n))
    simpa only [le_rfl, ↓reduceIte] using h_le
  have h_nonneg : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  simpa using mul_le_mul_of_nonneg_left h_term h_nonneg

/-- Strict positivity of `PaperLib.Statistics.Conformal.conformalPlausibility`. -/
theorem conformalPlausibility_pos (Δ : Multiset α → α → ℝ) (y : Fin n → α) (yNew : α) :
    0 < conformalPlausibility Δ y yNew :=
  lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
    (inv_natCast_succ_le_conformalPlausibility Δ y yNew)

/-- Conformal prediction set `{yNew | αLevel < conformalPlausibility Δ y yNew}` at calibration
size `n` and nominal miscoverage level `αLevel`. -/
def conformalRegion {α : Type*} (Δ : Multiset α → α → ℝ) (n : ℕ) (αLevel : ℝ)
    (y : Fin n → α) : Set α :=
  {yNew | αLevel < conformalPlausibility Δ y yNew}

/-- Definitional unfolding of `PaperLib.Statistics.Conformal.conformalRegion`. -/
lemma conformalRegion_def (Δ : Multiset α → α → ℝ) (n : ℕ) (αLevel : ℝ) (y : Fin n → α) :
    conformalRegion Δ n αLevel y =
      {yNew | αLevel < conformalPlausibility Δ y yNew} := by
  rfl

/-- Membership characterization for `PaperLib.Statistics.Conformal.conformalRegion`. -/
@[simp, grind =]
lemma mem_conformalRegion_iff (Δ : Multiset α → α → ℝ) (n : ℕ) (αLevel : ℝ)
    (y : Fin n → α) (yNew : α) :
    yNew ∈ conformalRegion Δ n αLevel y ↔
      αLevel < conformalPlausibility Δ y yNew := by
  rfl

/-- Strictly increasing post-composition of the nonconformity score leaves
`PaperLib.Statistics.Conformal.conformalPlausibility` invariant. -/
theorem conformalPlausibility_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f)
    (Δ : Multiset α → α → ℝ) (y : Fin n → α) (yNew : α) :
    conformalPlausibility (fun s a ↦ f (Δ s a)) y yNew = conformalPlausibility Δ y yNew := by
  rw [conformalPlausibility_def, conformalPlausibility_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
      conformalScore Δ (Fin.snoc y yNew) i
  · have hf_le : conformalScore (fun s a ↦ f (Δ s a)) (Fin.snoc y yNew) (Fin.last n) ≤
        conformalScore (fun s a ↦ f (Δ s a)) (Fin.snoc y yNew) i := hf.le_iff_le.mpr h
    simp only [hf_le, h, ↓reduceIte]
  · have hf_nle : ¬ (conformalScore (fun s a ↦ f (Δ s a)) (Fin.snoc y yNew) (Fin.last n) ≤
        conformalScore (fun s a ↦ f (Δ s a)) (Fin.snoc y yNew) i) := by
      rwa [conformalScore_def, conformalScore_def, hf.le_iff_le]
    simp only [hf_nle, h, ↓reduceIte]

/-- Strictly increasing post-composition of the nonconformity score leaves
`PaperLib.Statistics.Conformal.conformalRegion` invariant. -/
theorem conformalRegion_comp_strictMono {f : ℝ → ℝ} (hf : StrictMono f)
    (Δ : Multiset α → α → ℝ) (n : ℕ) (αLevel : ℝ) (y : Fin n → α) :
    conformalRegion (fun s a ↦ f (Δ s a)) n αLevel y = conformalRegion Δ n αLevel y := by
  ext yNew
  simp only [mem_conformalRegion_iff, conformalPlausibility_comp_strictMono hf]

/-- Monotone post-composition of the nonconformity score can only increase
`PaperLib.Statistics.Conformal.conformalPlausibility`. -/
theorem conformalPlausibility_comp_mono {f : ℝ → ℝ} (hf : Monotone f)
    (Δ : Multiset α → α → ℝ) (y : Fin n → α) (yNew : α) :
    conformalPlausibility Δ y yNew ≤ conformalPlausibility (fun s a ↦ f (Δ s a)) y yNew := by
  rw [conformalPlausibility_def, conformalPlausibility_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  by_cases h₁ : conformalScore Δ (Fin.snoc y yNew) (Fin.last n) ≤
      conformalScore Δ (Fin.snoc y yNew) i
  · have h₂ : conformalScore (fun s a ↦ f (Δ s a)) (Fin.snoc y yNew) (Fin.last n) ≤
        conformalScore (fun s a ↦ f (Δ s a)) (Fin.snoc y yNew) i := hf h₁
    simp only [h₁, h₂, ↓reduceIte, le_rfl]
  · simp only [h₁, ↓reduceIte]
    split_ifs <;> norm_num

/-- Monotone post-composition of the nonconformity score enlarges
`PaperLib.Statistics.Conformal.conformalRegion`. -/
theorem conformalRegion_comp_mono {f : ℝ → ℝ} (hf : Monotone f)
    (Δ : Multiset α → α → ℝ) (n : ℕ) (αLevel : ℝ) (y : Fin n → α) :
    conformalRegion Δ n αLevel y ⊆ conformalRegion (fun s a ↦ f (Δ s a)) n αLevel y :=
  fun yNew hy ↦ lt_of_lt_of_le hy (conformalPlausibility_comp_mono hf Δ y yNew)

end CoreConformal

/-! ### Combinatorial Rank-Counting Bounds and Finite-Sample Conformal Validity -/

section FiniteSampleValidity

private noncomputable def tailCount {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j ↦ x i ≤ x j).card

private lemma tailCount_comp_perm {m : ℕ} (x : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    tailCount (x ∘ σ) i = tailCount x (σ i) := by
  simp only [tailCount, Function.comp_apply]
  refine Finset.card_equiv σ fun j ↦ ?_
  simp

private lemma tailCount_pos {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : 0 < tailCount x i :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩⟩

private lemma tailCount_le {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : tailCount x i ≤ m := by
  simpa [tailCount] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin m)) (fun j ↦ x i ≤ x j))

/-- Deterministic tie-safe rank-counting bound: for any finite family `x : Fin m → ℝ` and
threshold `k : ℕ`, at most `k - 1` indices `i` have fewer than `k` coordinates `j` satisfying
`x i ≤ x j`. -/
theorem card_filter_count_ge_lt_le {m : ℕ} (x : Fin m → ℝ) (k : ℕ) :
    (Finset.univ.filter fun i ↦ (Finset.univ.filter fun j ↦ x i ≤ x j).card < k).card ≤
      k - 1 := by
  by_contra h_not
  have h_gt : k - 1 <
      (Finset.univ.filter fun i ↦ (Finset.univ.filter fun j ↦ x i ≤ x j).card < k).card :=
    lt_of_not_ge h_not
  have h_ne :
      (Finset.univ.filter fun i ↦ (Finset.univ.filter fun j ↦ x i ≤ x j).card < k).Nonempty :=
    Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h_gt)
  obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image _ x h_ne
  have hi₀_lt : (Finset.univ.filter fun j ↦ x i₀ ≤ x j).card < k :=
    (Finset.mem_filter.mp hi₀_mem).2
  have h_sub : (Finset.univ.filter fun i ↦ (Finset.univ.filter fun j ↦ x i ≤ x j).card < k) ⊆
      Finset.univ.filter fun j ↦ x i₀ ≤ x j :=
    fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi₀_min i hi⟩
  have h_card_le :
      (Finset.univ.filter fun i ↦ (Finset.univ.filter fun j ↦ x i ≤ x j).card < k).card ≤
        (Finset.univ.filter fun j ↦ x i₀ ≤ x j).card :=
    Finset.card_le_card h_sub
  omega

/-- Exact tie-free rank-counting identity: when `x : Fin m → ℝ` has pairwise distinct coordinates
and `1 ≤ k ≤ m + 1`, the number of indices `i` with fewer than `k` coordinates `j` satisfying
`x i ≤ x j` equals `k - 1`. -/
theorem card_filter_count_ge_lt_eq_of_injective {m : ℕ} {x : Fin m → ℝ}
    (hx : Function.Injective x) {k : ℕ} (hk₁ : 1 ≤ k) (hkm : k ≤ m + 1) :
    (Finset.univ.filter fun i ↦ (Finset.univ.filter fun j ↦ x i ≤ x j).card < k).card =
      k - 1 := by
  have h_inj_tc : Function.Injective (tailCount x) := by
    intro i₁ i₂ h_eq
    by_contra h_ne
    rcases lt_or_gt_of_ne (hx.ne h_ne) with hlt | hlt
    · have h_ssub : (Finset.univ.filter fun j ↦ x i₂ ≤ x j) ⊂
          Finset.univ.filter fun j ↦ x i₁ ≤ x j := by
        rw [Finset.ssubset_iff_of_subset
          (fun j hj ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, le_trans hlt.le (Finset.mem_filter.mp hj).2⟩)]
        exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ i₁, le_rfl⟩,
          fun hmem ↦ not_le_of_gt hlt (Finset.mem_filter.mp hmem).2⟩
      exact (Finset.card_lt_card h_ssub).ne h_eq.symm
    · have h_ssub : (Finset.univ.filter fun j ↦ x i₁ ≤ x j) ⊂
          Finset.univ.filter fun j ↦ x i₂ ≤ x j := by
        rw [Finset.ssubset_iff_of_subset
          (fun j hj ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, le_trans hlt.le (Finset.mem_filter.mp hj).2⟩)]
        exact ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ i₂, le_rfl⟩,
          fun hmem ↦ not_le_of_gt hlt (Finset.mem_filter.mp hmem).2⟩
      exact (Finset.card_lt_card h_ssub).ne h_eq
  have h_img_sub : Finset.univ.image (tailCount x) ⊆ Finset.Icc 1 m := by
    intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_Icc.mpr ⟨tailCount_pos x i, tailCount_le x i⟩
  have h_img_eq : Finset.univ.image (tailCount x) = Finset.Icc 1 m :=
    Finset.eq_of_subset_of_card_le h_img_sub (by
      rw [Finset.card_image_of_injective _ h_inj_tc, Finset.card_fin, Nat.card_Icc]
      omega)
  have h_filter_img :
      (Finset.univ.filter fun i ↦ tailCount x i < k).image (tailCount x) =
        (Finset.Icc 1 m).filter fun r ↦ r < k := by
    rw [← h_img_eq]
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, hi⟩
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨i, hi, rfl⟩
  have h_icc_eq : ((Finset.Icc 1 m).filter fun r ↦ r < k) = Finset.Icc 1 (k - 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  change (Finset.univ.filter fun i ↦ tailCount x i < k).card = k - 1
  rw [← Finset.card_image_of_injective _ h_inj_tc, h_filter_img, h_icc_eq, Nat.card_Icc]
  omega

private lemma measurable_tailCount {n : ℕ} (i : Fin (n + 1)) :
    Measurable (fun x : Fin (n + 1) → ℝ ↦ tailCount x i) := by
  have h_eq : (fun x : Fin (n + 1) → ℝ ↦ tailCount x i) =
      fun x ↦ ∑ j : Fin (n + 1), if x i ≤ x j then (1 : ℕ) else 0 := by
    ext x
    simp only [tailCount, Finset.card_filter]
  rw [h_eq]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  exact measurable_const.ite (measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))
    measurable_const

private lemma measureReal_tailCount_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {D : Ω → Fin (n + 1) → ℝ}
    (hD_exch : IsExchangeable D P) (hD_meas : AEMeasurable D P) (k : ℤ) :
    ((n + 1 : ℕ) : ℝ) * P.real {ω | k ≤ (tailCount (D ω) (Fin.last n) : ℤ)} =
      ∫ ω, (∑ i : Fin (n + 1),
        {ω' | k ≤ (tailCount (hD_meas.mk D ω') i : ℤ)}.indicator (1 : Ω → ℝ) ω) ∂P := by
  let D' : Ω → Fin (n + 1) → ℝ := hD_meas.mk D
  have hD'_meas : Measurable D' := hD_meas.measurable_mk
  have hD_ae : D =ᵐ[P] D' := hD_meas.ae_eq_mk
  have h_meas_set : ∀ i : Fin (n + 1),
      MeasurableSet {ω | k ≤ (tailCount (D' ω) i : ℤ)} := fun i ↦
    (MeasurableSet.of_discrete (s := {m : ℕ | k ≤ (m : ℤ)})).preimage
      ((measurable_tailCount i).comp hD'_meas)
  have h_int : ∀ i : Fin (n + 1),
      Integrable ({ω | k ≤ (tailCount (D' ω) i : ℤ)}.indicator (1 : Ω → ℝ)) P :=
    fun i ↦ (integrable_const (1 : ℝ)).indicator (h_meas_set i)
  have h_prob_eq : ∀ i : Fin (n + 1),
      P.real {ω | k ≤ (tailCount (D ω) i : ℤ)} =
        P.real {ω | k ≤ (tailCount (D ω) (Fin.last n) : ℤ)} := by
    intro i
    let E : Set (Fin (n + 1) → ℝ) := {x | k ≤ (tailCount x (Fin.last n) : ℤ)}
    have hE : MeasurableSet E :=
      (MeasurableSet.of_discrete (s := {m : ℕ | k ≤ (m : ℤ)})).preimage
        (measurable_tailCount (Fin.last n))
    have h_perm := hD_exch.measureReal_preimage_comp_perm hD_meas (Equiv.swap i (Fin.last n)) hE
    have h_set_eq : {ω | (fun j ↦ D ω (Equiv.swap i (Fin.last n) j)) ∈ E} =
        {ω | k ≤ (tailCount (D ω) i : ℤ)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, E]
      change k ≤ (tailCount (D ω ∘ Equiv.swap i (Fin.last n)) (Fin.last n) : ℤ) ↔
        k ≤ (tailCount (D ω) i : ℤ)
      rw [tailCount_comp_perm, Equiv.swap_apply_right]
    rwa [h_set_eq] at h_perm
  have h_sum_prob :
      ((n + 1 : ℕ) : ℝ) * P.real {ω | k ≤ (tailCount (D ω) (Fin.last n) : ℤ)} =
        ∑ i : Fin (n + 1), P.real {ω | k ≤ (tailCount (D' ω) i : ℤ)} := by
    calc ((n + 1 : ℕ) : ℝ) * P.real {ω | k ≤ (tailCount (D ω) (Fin.last n) : ℤ)}
        = ∑ _i : Fin (n + 1), P.real {ω | k ≤ (tailCount (D ω) (Fin.last n) : ℤ)} := by
          simp
      _ = ∑ i : Fin (n + 1), P.real {ω | k ≤ (tailCount (D ω) i : ℤ)} :=
          Finset.sum_congr rfl fun i _ ↦ (h_prob_eq i).symm
      _ = ∑ i : Fin (n + 1), P.real {ω | k ≤ (tailCount (D' ω) i : ℤ)} := by
          refine Finset.sum_congr rfl fun i _ ↦ measureReal_congr ?_
          filter_upwards [hD_ae] with ω hω
          simp [hω]
  rw [h_sum_prob, integral_finsetSum _ fun i _ ↦ h_int i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (integral_indicator_one (h_meas_set i)).symm

private lemma card_filter_le_add_lt_eq {m : ℕ} (x : Fin m → ℝ) (k : ℕ) :
    (Finset.univ.filter fun i ↦ k ≤ tailCount x i).card +
      (Finset.univ.filter fun i ↦ tailCount x i < k).card = m := by
  have h_disj : Disjoint (Finset.univ.filter fun i ↦ k ≤ tailCount x i)
      (Finset.univ.filter fun i ↦ tailCount x i < k) :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ not_lt_of_ge h₁ h₂
  have h_union : (Finset.univ.filter fun i ↦ k ≤ tailCount x i) ∪
      (Finset.univ.filter fun i ↦ tailCount x i < k) = Finset.univ := by
    ext i
    simp [le_or_gt]
  rw [← Finset.card_union_of_disjoint h_disj, h_union, Finset.card_fin]

private lemma measurable_conformalScore_eval {α : Type*} [MeasurableSpace α] {n : ℕ}
    (Δ : Multiset α → α → ℝ)
    (hΔ : Measurable (fun z : Fin (n + 1) → α ↦
      conformalScore Δ z (Fin.last n))) :
    Measurable (fun (z : Fin (n + 1) → α) (i : Fin (n + 1)) ↦
      conformalScore Δ z i) := by
  refine Measurable.of_eval fun i ↦ ?_
  have h_eq : (fun z : Fin (n + 1) → α ↦ conformalScore Δ z i) =
      (fun z ↦ conformalScore Δ z (Fin.last n)) ∘
        (fun z j ↦ z (Equiv.swap i (Fin.last n) j)) := by
    ext z
    change conformalScore Δ z i =
      conformalScore Δ (z ∘ Equiv.swap i (Fin.last n)) (Fin.last n)
    rw [conformalScore_comp_perm, Equiv.swap_apply_right]
  rw [h_eq]
  exact hΔ.comp (measurable_comp_perm measurable_id (Equiv.swap i (Fin.last n)))

/-- Almost-everywhere measurability of the leave-one-out conformal score vector
`ω ↦ (i ↦ conformalScore Δ (Y ω) i)` whenever `Y` is `AEMeasurable` and the `Fin.last n`
score functional is `Measurable`. -/
theorem aemeasurable_conformalScore {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {n : ℕ} {Y : Ω → Fin (n + 1) → α}
    (hY_meas : AEMeasurable Y P) (Δ : Multiset α → α → ℝ)
    (hΔ : Measurable (fun z : Fin (n + 1) → α ↦
      conformalScore Δ z (Fin.last n))) :
    AEMeasurable (fun ω i ↦ conformalScore Δ (Y ω) i) P :=
  (measurable_conformalScore_eval Δ hΔ).comp_aemeasurable hY_meas

/-- Upper coverage envelope `1 - αLevel + 1 / m` for conformal prediction regions at total sample
size `m = n + 1` under tie-free exchangeable scores. -/
noncomputable def conformalUpperCoverage (m : ℕ) (αLevel : ℝ) : ℝ :=
  1 - αLevel + 1 / (m : ℝ)

/-- Definitional unfolding of `PaperLib.Statistics.Conformal.conformalUpperCoverage`. -/
lemma conformalUpperCoverage_def (m : ℕ) (αLevel : ℝ) :
    conformalUpperCoverage m αLevel = 1 - αLevel + 1 / (m : ℝ) := by
  rfl

private lemma mem_conformalRegion_snoc_iff_tailCount {α : Type*} (Δ : Multiset α → α → ℝ)
    (n : ℕ) (αLevel : ℝ) (z : Fin (n + 1) → α) :
    z (Fin.last n) ∈ conformalRegion Δ n αLevel (z ∘ Fin.castSucc) ↔
      ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 1 ≤
        (tailCount (fun i ↦ conformalScore Δ z i) (Fin.last n) : ℤ) := by
  have h_snoc : Fin.snoc (z ∘ Fin.castSucc) (z (Fin.last n)) = z := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp
  rw [mem_conformalRegion_iff, conformalPlausibility_def, h_snoc]
  have h_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  rw [inv_mul_eq_div, lt_div_iff₀' h_pos]
  have h_sum_eq : (∑ i : Fin (n + 1),
      if conformalScore Δ z (Fin.last n) ≤ conformalScore Δ z i then (1 : ℝ) else 0) =
      ((tailCount (fun i ↦ conformalScore Δ z i) (Fin.last n) : ℤ) : ℝ) := by
    simp [tailCount, Finset.sum_boole]
  rw [h_sum_eq, ← Int.floor_lt]
  omega

/-- Preimage identity equating membership of `Y ω (Fin.last n)` in `conformalRegion` with the
leave-one-out rank tail-count threshold `⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 1`. -/
lemma conformalRegion_preimage_eq {Ω α : Type*} (Δ : Multiset α → α → ℝ)
    (n : ℕ) (αLevel : ℝ) (Y : Ω → Fin (n + 1) → α) :
    {ω | Y ω (Fin.last n) ∈ conformalRegion Δ n αLevel (Y ω ∘ Fin.castSucc)} =
      {ω | ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 1 ≤
        (Finset.univ.filter fun i ↦
          conformalScore Δ (Y ω) (Fin.last n) ≤ conformalScore Δ (Y ω) i).card} :=
  Set.ext fun ω ↦ mem_conformalRegion_snoc_iff_tailCount Δ n αLevel (Y ω)

end FiniteSampleValidity

end PaperLib.Statistics.Conformal

namespace PaperLib.ProbabilityTheory

open PaperLib.Statistics.Conformal

section ExchangeableConformal

/-- Finite-sample rank-tail lower bound for exchangeable real random vectors: for any exchangeable,
`AEMeasurable` family `D : Ω → Fin (n + 1) → ℝ` on a probability space `(Ω, P)` and any
`0 ≤ αLevel`, the tail-count event `{ω | ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 1 ≤
(univ.filter fun i ↦ D ω (last n) ≤ D ω i).card}` has probability at least `1 - αLevel`. -/
theorem IsExchangeable.measureReal_tailCount_ge {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {D : Ω → Fin (n + 1) → ℝ}
    (hD_exch : IsExchangeable D P) (hD_meas : AEMeasurable D P)
    {αLevel : ℝ} (hα : 0 ≤ αLevel) :
    1 - αLevel ≤ P.real {ω | ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 1 ≤
      (Finset.univ.filter fun i ↦ D ω (Fin.last n) ≤ D ω i).card} := by
  by_cases hα_one : 1 ≤ αLevel
  · exact le_trans (sub_nonpos.mpr hα_one) measureReal_nonneg
  · have hα_lt : αLevel < 1 := lt_of_not_ge hα_one
    let D' : Ω → Fin (n + 1) → ℝ := hD_meas.mk D
    let k : ℤ := ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 1
    have h_floor_nonneg : 0 ≤ ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ :=
      Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hα)
    have hk_nonneg : 0 ≤ k := by dsimp only [k]; omega
    let kNat : ℕ := Int.toNat k
    have hkNat_eq : (kNat : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
    have h_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h_floor_lt : ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ < ((n + 1 : ℕ) : ℤ) := by
      rw [Int.floor_lt]
      simpa using mul_lt_mul_of_pos_left hα_lt h_pos
    have hkNat_le : kNat ≤ n + 1 := by omega
    have h_pt_bound : ∀ ω : Ω,
        ((n + 1 : ℕ) : ℝ) - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) ≤
          ∑ i : Fin (n + 1),
            {ω' | k ≤ (tailCount (D' ω') i : ℤ)}.indicator (1 : Ω → ℝ) ω := by
      intro ω
      have h_card_lt : (Finset.univ.filter fun i ↦ tailCount (D' ω) i < kNat).card ≤ kNat - 1 :=
        card_filter_count_ge_lt_le (D' ω) kNat
      have h_split := card_filter_le_add_lt_eq (D' ω) kNat
      have h_nat_ge : n + 1 - (kNat - 1) ≤
          (Finset.univ.filter fun i ↦ kNat ≤ tailCount (D' ω) i).card := by
        omega
      have h_sum_card : (∑ i : Fin (n + 1),
          {ω' | k ≤ (tailCount (D' ω') i : ℤ)}.indicator (1 : Ω → ℝ) ω) =
          ((Finset.univ.filter fun i ↦ kNat ≤ tailCount (D' ω) i).card : ℝ) := by
        have h_iff : ∀ i : Fin (n + 1),
            (k ≤ (tailCount (D' ω) i : ℤ)) ↔ kNat ≤ tailCount (D' ω) i := fun i ↦ by
          rw [← hkNat_eq, Int.ofNat_le]
        simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, h_iff, Finset.sum_boole]
      rw [h_sum_card]
      have h_real_eq :
          ((n + 1 : ℕ) : ℝ) - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) =
            ((n + 1 - (kNat - 1) : ℕ) : ℝ) := by
        have hk_sub : kNat - 1 = Int.toNat ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ := by omega
        have hk_sub_le : kNat - 1 ≤ n + 1 := by omega
        rw [Nat.cast_sub hk_sub_le, hk_sub]
        have h_toNat : ((Int.toNat ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℕ) : ℝ) =
            (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg h_floor_nonneg
        rw [h_toNat]
      rw [h_real_eq]
      exact Nat.cast_le.mpr h_nat_ge
    have h_int_const :
        Integrable (fun _ : Ω ↦ ((n + 1 : ℕ) : ℝ) - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ)) P :=
      integrable_const _
    have h_int_sum : Integrable (fun ω ↦
        ∑ i : Fin (n + 1), {ω' | k ≤ (tailCount (D' ω') i : ℤ)}.indicator (1 : Ω → ℝ) ω) P :=
      integrable_finsetSum _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator
        ((MeasurableSet.of_discrete (s := {m : ℕ | k ≤ (m : ℤ)})).preimage
          ((measurable_tailCount i).comp hD_meas.measurable_mk))
    have h_int_mono : ((n + 1 : ℕ) : ℝ) - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) ≤
        ∫ ω, (∑ i : Fin (n + 1),
          {ω' | k ≤ (tailCount (D' ω') i : ℤ)}.indicator (1 : Ω → ℝ) ω) ∂P := by
      calc ((n + 1 : ℕ) : ℝ) - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ)
          = ∫ _ : Ω, (((n + 1 : ℕ) : ℝ) - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ)) ∂P := by simp
        _ ≤ ∫ ω, (∑ i : Fin (n + 1),
              {ω' | k ≤ (tailCount (D' ω') i : ℤ)}.indicator (1 : Ω → ℝ) ω) ∂P :=
            integral_mono h_int_const h_int_sum h_pt_bound
    have h_eq := measureReal_tailCount_eq_integral hD_exch hD_meas k
    change ((n + 1 : ℕ) : ℝ) * P.real {ω | k ≤ ((Finset.univ.filter fun i ↦
        D ω (Fin.last n) ≤ D ω i).card : ℤ)} =
      ∫ ω, (∑ i : Fin (n + 1),
        {ω' | k ≤ (tailCount (D' ω') i : ℤ)}.indicator (1 : Ω → ℝ) ω) ∂P at h_eq
    have hk_le : (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * αLevel :=
      Int.floor_le _
    have h_mul_le : ((n + 1 : ℕ) : ℝ) * (1 - αLevel) ≤
        ((n + 1 : ℕ) : ℝ) * P.real {ω | k ≤ ((Finset.univ.filter fun i ↦
          D ω (Fin.last n) ≤ D ω i).card : ℤ)} := by
      calc ((n + 1 : ℕ) : ℝ) * (1 - αLevel)
          = ((n + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) * αLevel := by ring
        _ ≤ ((n + 1 : ℕ) : ℝ) - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) := by linarith
        _ ≤ ((n + 1 : ℕ) : ℝ) * P.real {ω | k ≤ ((Finset.univ.filter fun i ↦
              D ω (Fin.last n) ≤ D ω i).card : ℤ)} := by
            linarith [h_int_mono, h_eq]
    exact le_of_mul_le_mul_left h_mul_le h_pos

/-- Exchangeability of the leave-one-out conformal score vector
`ω ↦ (i ↦ PaperLib.Statistics.Conformal.conformalScore Δ (Y ω) i)` whenever `Y` is exchangeable
and `AEMeasurable`, and the `Fin.last n` score functional is `Measurable`. -/
theorem IsExchangeable.conformalScore {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {n : ℕ} {Y : Ω → Fin (n + 1) → α}
    (hY_exch : IsExchangeable Y P) (hY_meas : AEMeasurable Y P)
    (Δ : Multiset α → α → ℝ)
    (hΔ : Measurable (fun z : Fin (n + 1) → α ↦
      PaperLib.Statistics.Conformal.conformalScore Δ z (Fin.last n))) :
    IsExchangeable (fun ω i ↦ PaperLib.Statistics.Conformal.conformalScore Δ (Y ω) i) P := by
  rw [isExchangeable_iff]
  intro σ
  let F : (Fin (n + 1) → α) → Fin (n + 1) → ℝ :=
    fun z i ↦ PaperLib.Statistics.Conformal.conformalScore Δ z i
  have hF : Measurable F := measurable_conformalScore_eval Δ hΔ
  have h_perm :
      (fun ω i ↦ PaperLib.Statistics.Conformal.conformalScore Δ (Y ω) (σ i)) =
        F ∘ (fun ω j ↦ Y ω (σ j)) := by
    ext ω i
    change PaperLib.Statistics.Conformal.conformalScore Δ (Y ω) (σ i) =
      PaperLib.Statistics.Conformal.conformalScore Δ (Y ω ∘ σ) i
    exact (conformalScore_comp_perm Δ (Y ω) σ i).symm
  have h_base :
      (fun ω i ↦ PaperLib.Statistics.Conformal.conformalScore Δ (Y ω) i) = F ∘ Y := rfl
  rw [h_perm, h_base,
    ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable (aemeasurable_comp_perm hY_meas σ),
    hY_exch.map_comp_perm σ, AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hY_meas]

/-- Exact tie-free finite-sample coverage identity: when `D : Ω → Fin (n + 1) → ℝ` is
exchangeable, `AEMeasurable`, and almost surely pairwise distinct, and
`αLevel ∈ Set.Icc (0 : ℝ) 1`, the tail-count coverage probability equals
`1 - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) / ((n + 1 : ℕ) : ℝ)`. -/
theorem IsExchangeable.measureReal_tailCount_eq_of_ae_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {D : Ω → Fin (n + 1) → ℝ}
    (hD_exch : IsExchangeable D P) (hD_meas : AEMeasurable D P)
    (hD_ne : ∀ i j : Fin (n + 1), i ≠ j → ∀ᵐ ω ∂P, D ω i ≠ D ω j)
    {αLevel : ℝ} (hα : αLevel ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 1 ≤
      (Finset.univ.filter fun i ↦ D ω (Fin.last n) ≤ D ω i).card} =
      1 - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  let D' : Ω → Fin (n + 1) → ℝ := hD_meas.mk D
  let k : ℤ := ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 1
  have h_floor_nonneg : 0 ≤ ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hα.1)
  have hk_nonneg : 0 ≤ k := by dsimp only [k]; omega
  let kNat : ℕ := Int.toNat k
  have hkNat_eq : (kNat : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
  have h_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have h_floor_le : ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ ≤ ((n + 1 : ℕ) : ℤ) := by
    calc ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋
        ≤ ⌊((n + 1 : ℕ) : ℝ) * 1⌋ :=
          Int.floor_mono (mul_le_mul_of_nonneg_left hα.2 h_pos.le)
      _ = ((n + 1 : ℕ) : ℤ) := by simp
  have hkNat_ge : 1 ≤ kNat := by omega
  have hkNat_le : kNat ≤ n + 2 := by omega
  have hD'_inj_ae : ∀ᵐ ω ∂P, Function.Injective (D' ω) := by
    have h_pair : ∀ i j : Fin (n + 1), ∀ᵐ ω ∂P, i ≠ j → D ω i ≠ D ω j := by
      intro i j
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd hij h
      · filter_upwards [hD_ne i j hij] with ω hω _
        exact hω
    have h_all : ∀ᵐ ω ∂P, ∀ i j : Fin (n + 1), i ≠ j → D ω i ≠ D ω j :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ h_pair i j
    filter_upwards [hD_meas.ae_eq_mk, h_all] with ω hω h_ne
    intro i j h_eq
    by_contra hij
    exact h_ne i j hij ((congr_fun hω i).trans (h_eq.trans (congr_fun hω j).symm))
  have h_ae_sum : (fun ω ↦ ∑ i : Fin (n + 1),
      {ω' | k ≤ (tailCount (D' ω') i : ℤ)}.indicator (1 : Ω → ℝ) ω) =ᵐ[P]
      fun _ ↦ ((n + 1 : ℕ) : ℝ) - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) := by
    filter_upwards [hD'_inj_ae] with ω h_inj
    have h_iff : ∀ i : Fin (n + 1),
        (k ≤ (tailCount (D' ω) i : ℤ)) ↔ kNat ≤ tailCount (D' ω) i := fun i ↦ by
      rw [← hkNat_eq, Int.ofNat_le]
    have h_sum_card : (∑ i : Fin (n + 1),
        {ω' | k ≤ (tailCount (D' ω') i : ℤ)}.indicator (1 : Ω → ℝ) ω) =
        ((Finset.univ.filter fun i ↦ kNat ≤ tailCount (D' ω) i).card : ℝ) := by
      simp_rw [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, h_iff, Finset.sum_boole]
    rw [h_sum_card]
    have h_card_lt := card_filter_count_ge_lt_eq_of_injective h_inj hkNat_ge (by omega)
    change (Finset.univ.filter fun i ↦ tailCount (D' ω) i < kNat).card = kNat - 1 at h_card_lt
    have h_split := card_filter_le_add_lt_eq (D' ω) kNat
    have h_card_ge : (Finset.univ.filter fun i ↦ kNat ≤ tailCount (D' ω) i).card =
        n + 1 - (kNat - 1) := by
      omega
    have hk_sub_le : kNat - 1 ≤ n + 1 := by omega
    have hkNat_real : (kNat : ℝ) = (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) + 1 := by
      exact_mod_cast hkNat_eq
    rw [h_card_ge, Nat.cast_sub hk_sub_le, Nat.cast_sub hkNat_ge, Nat.cast_one, hkNat_real]
    ring
  have h_eq := measureReal_tailCount_eq_integral hD_exch hD_meas k
  change ((n + 1 : ℕ) : ℝ) * P.real {ω | k ≤ ((Finset.univ.filter fun i ↦
      D ω (Fin.last n) ≤ D ω i).card : ℤ)} =
    ∫ ω, (∑ i : Fin (n + 1),
      {ω' | k ≤ (tailCount (D' ω') i : ℤ)}.indicator (1 : Ω → ℝ) ω) ∂P at h_eq
  have h_int_val : ((n + 1 : ℕ) : ℝ) * P.real {ω | k ≤ ((Finset.univ.filter fun i ↦
      D ω (Fin.last n) ≤ D ω i).card : ℤ)} =
      ((n + 1 : ℕ) : ℝ) - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) := by
    rw [h_eq, integral_congr_ae h_ae_sum, integral_const, probReal_univ, one_smul]
  have h_div : P.real {ω | k ≤ ((Finset.univ.filter fun i ↦
      D ω (Fin.last n) ≤ D ω i).card : ℤ)} =
      ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ)) := by
    rw [← h_int_val, inv_mul_cancel_left₀ h_pos.ne']
  rw [h_div, inv_mul_eq_div, sub_div, div_self h_pos.ne']

/-- Tie-free finite-sample upper coverage bound: when `D : Ω → Fin (n + 1) → ℝ` is exchangeable,
`AEMeasurable`, and almost surely pairwise distinct, and `αLevel ≤ 1 + 1 / ((n + 1 : ℕ) : ℝ)`, the
tail-count coverage probability is at most
`conformalUpperCoverage (n + 1) αLevel = 1 - αLevel + 1 / (n + 1)`. -/
theorem IsExchangeable.measureReal_tailCount_le_of_ae_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {D : Ω → Fin (n + 1) → ℝ}
    (hD_exch : IsExchangeable D P) (hD_meas : AEMeasurable D P)
    (hD_ne : ∀ i j : Fin (n + 1), i ≠ j → ∀ᵐ ω ∂P, D ω i ≠ D ω j)
    {αLevel : ℝ} (hα : αLevel ≤ 1 + 1 / ((n + 1 : ℕ) : ℝ)) :
    P.real {ω | ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 1 ≤
      (Finset.univ.filter fun i ↦ D ω (Fin.last n) ≤ D ω i).card} ≤
      conformalUpperCoverage (n + 1) αLevel := by
  rcases lt_or_ge αLevel 0 with hα_neg | hα_nonneg
  · have h_le_one : P.real {ω | ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 1 ≤
        (Finset.univ.filter fun i ↦ D ω (Fin.last n) ≤ D ω i).card} ≤ 1 := by
      calc P.real {ω | ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 1 ≤
            (Finset.univ.filter fun i ↦ D ω (Fin.last n) ≤ D ω i).card}
          ≤ P.real Set.univ := measureReal_mono (Set.subset_univ _)
        _ = 1 := probReal_univ
    have h_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h_inv_pos : 0 < 1 / ((n + 1 : ℕ) : ℝ) := div_pos one_pos h_pos
    rw [conformalUpperCoverage_def]
    linarith
  · rcases le_or_gt αLevel 1 with hα_le_one | hα_gt_one
    · rw [IsExchangeable.measureReal_tailCount_eq_of_ae_ne hD_exch hD_meas hD_ne
          ⟨hα_nonneg, hα_le_one⟩, conformalUpperCoverage_def]
      have h_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have h_sub_lt : ((n + 1 : ℕ) : ℝ) * αLevel - 1 < ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ :=
        Int.sub_one_lt_floor _
      have h_div_le : (((n + 1 : ℕ) : ℝ) * αLevel - 1) / ((n + 1 : ℕ) : ℝ) ≤
          (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) / ((n + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right h_sub_lt.le h_pos.le
      have h_eq : (((n + 1 : ℕ) : ℝ) * αLevel - 1) / ((n + 1 : ℕ) : ℝ) =
          αLevel - 1 / ((n + 1 : ℕ) : ℝ) := by
        field_simp [h_pos.ne']
      linarith
    · have h_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have h_lt_mul : ((n + 1 : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) * αLevel := by
        simpa using mul_lt_mul_of_pos_left hα_gt_one h_pos
      have h_le_floor : ((n + 1 : ℕ) : ℤ) ≤ ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ :=
        Int.le_floor.mpr (by exact_mod_cast h_lt_mul.le)
      have h_empty : {ω | ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 1 ≤
          ((Finset.univ.filter fun i ↦ D ω (Fin.last n) ≤ D ω i).card : ℤ)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have h_card : (Finset.univ.filter fun i ↦ D ω (Fin.last n) ≤ D ω i).card ≤ n + 1 := by
          simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1)))
            (fun i ↦ D ω (Fin.last n) ≤ D ω i)
        omega
      rw [h_empty, measureReal_empty, conformalUpperCoverage_def]
      linarith

end ExchangeableConformal

end PaperLib.ProbabilityTheory

namespace PaperLib.Statistics.Conformal

section ConformalCoverage

/-- Exact probability equality identifying the conformal coverage probability
`P.real {ω | Y ω (Fin.last n) ∈ conformalRegion Δ n αLevel (Y ω ∘ Fin.castSucc)}` with the
leave-one-out rank tail-count probability
`P.real {ω | ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 1 ≤ ...}`. -/
theorem measureReal_conformalRegion_eq_tailCount {Ω α : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {n : ℕ} (Y : Ω → Fin (n + 1) → α) (Δ : Multiset α → α → ℝ)
    (αLevel : ℝ) :
    P.real {ω | Y ω (Fin.last n) ∈ conformalRegion Δ n αLevel (Y ω ∘ Fin.castSucc)} =
      P.real {ω | ⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ + 1 ≤
        (Finset.univ.filter fun i ↦
          conformalScore Δ (Y ω) (Fin.last n) ≤ conformalScore Δ (Y ω) i).card} := by
  rw [conformalRegion_preimage_eq]

/-- Finite-sample conformal validity theorem: for any exchangeable, `AEMeasurable` sequence
`Y : Ω → Fin (n + 1) → α` on a probability space `(Ω, P)`, any nonconformity measure `Δ` whose
`Fin.last n` score is `Measurable`, and any `0 ≤ αLevel`, the conformal region constructed from the
first `n` observations covers `Y ω (Fin.last n)` with probability at least `1 - αLevel`. -/
theorem conformalRegion_coverage_ge {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {Y : Ω → Fin (n + 1) → α}
    (hY_exch : IsExchangeable Y P) (hY_meas : AEMeasurable Y P)
    (Δ : Multiset α → α → ℝ)
    (hΔ : Measurable (fun z : Fin (n + 1) → α ↦ conformalScore Δ z (Fin.last n)))
    {αLevel : ℝ} (hα : 0 ≤ αLevel) :
    1 - αLevel ≤
      P.real {ω | Y ω (Fin.last n) ∈ conformalRegion Δ n αLevel (Y ω ∘ Fin.castSucc)} := by
  have hD_exch := PaperLib.ProbabilityTheory.IsExchangeable.conformalScore hY_exch hY_meas Δ hΔ
  have hD_meas := aemeasurable_conformalScore hY_meas Δ hΔ
  rw [measureReal_conformalRegion_eq_tailCount]
  exact PaperLib.ProbabilityTheory.IsExchangeable.measureReal_tailCount_ge hD_exch hD_meas hα

/-- Exact tie-free coverage identity for `PaperLib.Statistics.Conformal.conformalRegion` when
the leave-one-out conformal scores are almost surely pairwise distinct and
`αLevel ∈ Set.Icc (0 : ℝ) 1`. -/
theorem conformalRegion_coverage_eq_of_ae_pairwise_ne {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Y : Ω → Fin (n + 1) → α} (hY_exch : IsExchangeable Y P) (hY_meas : AEMeasurable Y P)
    (Δ : Multiset α → α → ℝ)
    (hΔ : Measurable (fun z : Fin (n + 1) → α ↦ conformalScore Δ z (Fin.last n)))
    (h_ne : ∀ i j : Fin (n + 1), i ≠ j →
      ∀ᵐ ω ∂P, conformalScore Δ (Y ω) i ≠ conformalScore Δ (Y ω) j)
    {αLevel : ℝ} (hα : αLevel ∈ Set.Icc (0 : ℝ) 1) :
    P.real {ω | Y ω (Fin.last n) ∈ conformalRegion Δ n αLevel (Y ω ∘ Fin.castSucc)} =
      1 - (⌊((n + 1 : ℕ) : ℝ) * αLevel⌋ : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  have hD_exch := PaperLib.ProbabilityTheory.IsExchangeable.conformalScore hY_exch hY_meas Δ hΔ
  have hD_meas := aemeasurable_conformalScore hY_meas Δ hΔ
  rw [measureReal_conformalRegion_eq_tailCount]
  exact PaperLib.ProbabilityTheory.IsExchangeable.measureReal_tailCount_eq_of_ae_ne
    hD_exch hD_meas h_ne hα

/-- Tie-free finite-sample upper coverage bound for
`PaperLib.Statistics.Conformal.conformalRegion`: when the leave-one-out conformal scores are
almost surely pairwise distinct and `αLevel ≤ 1 + 1 / ((n + 1 : ℕ) : ℝ)`, the coverage probability
is at most `conformalUpperCoverage (n + 1) αLevel = 1 - αLevel + 1 / (n + 1)`. -/
theorem conformalRegion_coverage_le_of_ae_pairwise_ne {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Y : Ω → Fin (n + 1) → α} (hY_exch : IsExchangeable Y P) (hY_meas : AEMeasurable Y P)
    (Δ : Multiset α → α → ℝ)
    (hΔ : Measurable (fun z : Fin (n + 1) → α ↦ conformalScore Δ z (Fin.last n)))
    (h_ne : ∀ i j : Fin (n + 1), i ≠ j →
      ∀ᵐ ω ∂P, conformalScore Δ (Y ω) i ≠ conformalScore Δ (Y ω) j)
    {αLevel : ℝ} (hα : αLevel ≤ 1 + 1 / ((n + 1 : ℕ) : ℝ)) :
    P.real {ω | Y ω (Fin.last n) ∈ conformalRegion Δ n αLevel (Y ω ∘ Fin.castSucc)} ≤
      conformalUpperCoverage (n + 1) αLevel := by
  have hD_exch := PaperLib.ProbabilityTheory.IsExchangeable.conformalScore hY_exch hY_meas Δ hΔ
  have hD_meas := aemeasurable_conformalScore hY_meas Δ hΔ
  rw [measureReal_conformalRegion_eq_tailCount]
  exact PaperLib.ProbabilityTheory.IsExchangeable.measureReal_tailCount_le_of_ae_ne
    hD_exch hD_meas h_ne hα

/-- For every positive sample size `1 ≤ m` and nominal level `αLevel : ℝ`, the upper coverage
envelope `conformalUpperCoverage m αLevel` strictly exceeds `1 - αLevel`. -/
theorem lt_conformalUpperCoverage {m : ℕ} (hm : 1 ≤ m) (αLevel : ℝ) :
    1 - αLevel < conformalUpperCoverage m αLevel := by
  rw [conformalUpperCoverage_def]
  exact lt_add_of_pos_right _ (div_pos one_pos (Nat.cast_pos.mpr hm))

/-- Asymptotic convergence from above of
`PaperLib.Statistics.Conformal.conformalUpperCoverage m αLevel` to `1 - αLevel` as `m → atTop`. -/
theorem tendsto_conformalUpperCoverage_atTop (αLevel : ℝ) :
    Tendsto (fun m : ℕ ↦ conformalUpperCoverage m αLevel) atTop (𝓝[>] (1 - αLevel)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have h_div : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [conformalUpperCoverage_def] using tendsto_const_nhds.add h_div
  · filter_upwards [eventually_ge_atTop 1] with m hm
    exact lt_conformalUpperCoverage hm αLevel

/-- Asymptotic convergence of `PaperLib.Statistics.Conformal.conformalUpperCoverage m αLevel` to
`1 - αLevel` in `𝓝 (1 - αLevel)` as `m → atTop`. -/
theorem tendsto_conformalUpperCoverage_atTop_nhds (αLevel : ℝ) :
    Tendsto (fun m : ℕ ↦ conformalUpperCoverage m αLevel) atTop (𝓝 (1 - αLevel)) :=
  (tendsto_conformalUpperCoverage_atTop αLevel).mono_right nhdsWithin_le_nhds

end ConformalCoverage

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

private noncomputable def uniformCountMeasure (Ω : Type*) [Fintype Ω] [MeasurableSpace Ω] :
    Measure Ω :=
  ((Fintype.card Ω : ℝ≥0∞)⁻¹) • Measure.count

private lemma isProbabilityMeasure_uniformCountMeasure (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    [MeasurableSpace Ω] :
    IsProbabilityMeasure (uniformCountMeasure Ω) where
  measure_univ := by
    rw [uniformCountMeasure, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe, smul_eq_mul, ENNReal.inv_mul_cancel]
    · exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    · exact ENNReal.natCast_ne_top _

private lemma isExchangeable_permUniform {m : ℕ} (x₀ : Fin m → ℝ) :
    @IsExchangeable (Equiv.Perm (Fin m)) (Fin m) ℝ ⊤ _
      (fun (π : Equiv.Perm (Fin m)) i ↦ x₀ (π i))
      (@uniformCountMeasure (Equiv.Perm (Fin m)) _ ⊤) := by
  let mΩ : MeasurableSpace (Equiv.Perm (Fin m)) := ⊤
  rw [isExchangeable_iff]
  intro σ
  ext E hE
  have h_meas_σ : @Measurable (Equiv.Perm (Fin m)) (Fin m → ℝ) mΩ _
      (fun (π : Equiv.Perm (Fin m)) j ↦ x₀ (π (σ j))) := fun _ _ ↦ trivial
  have h_meas_id : @Measurable (Equiv.Perm (Fin m)) (Fin m → ℝ) mΩ _
      (fun (π : Equiv.Perm (Fin m)) j ↦ x₀ (π j)) := fun _ _ ↦ trivial
  rw [Measure.map_apply h_meas_σ hE, Measure.map_apply h_meas_id hE,
    uniformCountMeasure, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  let e : Equiv.Perm (Equiv.Perm (Fin m)) := Equiv.mulRight σ
  let S : Set (Equiv.Perm (Fin m)) := (fun π : Equiv.Perm (Fin m) ↦ (fun j ↦ x₀ (π j))) ⁻¹' E
  have h_pre : (fun π : Equiv.Perm (Fin m) ↦ (fun j ↦ x₀ (π (σ j)))) ⁻¹' E = e ⁻¹' S := by
    ext π; rfl
  rw [h_pre, @Measure.count_apply _ mΩ (e ⁻¹' S) trivial, @Measure.count_apply _ mΩ S trivial,
    ← e.image_symm_eq_preimage, e.symm.injective.encard_image]

private noncomputable def leaveOneOutAbsSumScore (s : Multiset ℝ) (x : ℝ) : ℝ :=
  (s.map fun y ↦ |x - y|).sum

private lemma conformalScore_leaveOneOutAbsSumScore {n : ℕ} (z : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    conformalScore leaveOneOutAbsSumScore z i =
      ∑ j ∈ Finset.univ.erase i, |z i - z j| := by
  rw [conformalScore_def, leaveOneOutAbsSumScore, leaveOneOutBag_def,
    Multiset.map_map, ← Finset.sum_eq_multiset_sum]
  rfl

private lemma measurable_conformalScore_leaveOneOutAbsSumScore (n : ℕ) :
    Measurable (fun z : Fin (n + 1) → ℝ ↦
      conformalScore leaveOneOutAbsSumScore z (Fin.last n)) := by
  have h_eq : (fun z : Fin (n + 1) → ℝ ↦
      conformalScore leaveOneOutAbsSumScore z (Fin.last n)) =
      fun z ↦ ∑ j ∈ Finset.univ.erase (Fin.last n), |z (Fin.last n) - z j| :=
    funext fun z ↦ conformalScore_leaveOneOutAbsSumScore z (Fin.last n)
  rw [h_eq]
  exact Continuous.measurable (by fun_prop)

/-- Finite-sample non-vacuity witness: on the symmetric group `Equiv.Perm (Fin 3)` equipped with
the uniform probability measure, the permuted vector `![0, 1, 3]` and leave-one-out $L^1$
nonconformity score satisfy all hypotheses of both `conformalRegion_coverage_ge` and
`conformalRegion_coverage_le_of_ae_pairwise_ne`, with exact coverage `1 / 3` strictly inside
`(1 - αLevel, conformalUpperCoverage 3 αLevel) = (1 / 4, 7 / 12)` at `αLevel = 3 / 4`. -/
private theorem exists_conformalRegion_coverage_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Y : Ω → Fin 3 → ℝ)
      (_ : IsExchangeable Y P) (_ : AEMeasurable Y P)
      (Δ : Multiset ℝ → ℝ → ℝ)
      (_ : Measurable (fun z : Fin 3 → ℝ ↦ conformalScore Δ z (Fin.last 2)))
      (αLevel : ℝ) (_ : αLevel ∈ Set.Icc (0 : ℝ) 1),
      (∀ i j : Fin 3, i ≠ j → ∀ᵐ ω ∂P, conformalScore Δ (Y ω) i ≠ conformalScore Δ (Y ω) j) ∧
        1 - αLevel <
          P.real {ω | Y ω (Fin.last 2) ∈ conformalRegion Δ 2 αLevel (Y ω ∘ Fin.castSucc)} ∧
        P.real {ω | Y ω (Fin.last 2) ∈ conformalRegion Δ 2 αLevel (Y ω ∘ Fin.castSucc)} <
          conformalUpperCoverage 3 αLevel := by
  let Ω := Equiv.Perm (Fin 3)
  have h_nontriv : Nontrivial Ω := ⟨⟨1, Equiv.swap 0 1, by decide⟩⟩
  let mΩ : MeasurableSpace Ω := ⊤
  let P : @Measure Ω mΩ := @uniformCountMeasure Ω _ mΩ
  have hP : @IsProbabilityMeasure Ω mΩ P := @isProbabilityMeasure_uniformCountMeasure Ω _ _ mΩ
  let x₀ : Fin 3 → ℝ := ![0, 1, 3]
  let Y : Ω → Fin 3 → ℝ := fun π i ↦ x₀ (π i)
  have hY_exch : @IsExchangeable Ω (Fin 3) ℝ mΩ _ Y P := isExchangeable_permUniform x₀
  have hY_meas : @AEMeasurable Ω (Fin 3 → ℝ) _ mΩ Y P :=
    @Measurable.aemeasurable Ω (Fin 3 → ℝ) mΩ _ Y P (fun _ _ ↦ trivial)
  have hΔ : Measurable (fun z : Fin 3 → ℝ ↦
      conformalScore leaveOneOutAbsSumScore z (Fin.last 2)) :=
    measurable_conformalScore_leaveOneOutAbsSumScore 2
  have hx₀_scores :
      conformalScore leaveOneOutAbsSumScore x₀ 0 = 4 ∧
      conformalScore leaveOneOutAbsSumScore x₀ 1 = 3 ∧
      conformalScore leaveOneOutAbsSumScore x₀ 2 = 5 := by
    simp only [conformalScore_leaveOneOutAbsSumScore]
    refine ⟨?_, ?_, ?_⟩
    · rw [show (Finset.univ.erase (0 : Fin 3)) = {1, 2} by decide]; norm_num [x₀]
    · rw [show (Finset.univ.erase (1 : Fin 3)) = {0, 2} by decide]; norm_num [x₀]
    · rw [show (Finset.univ.erase (2 : Fin 3)) = {0, 1} by decide]; norm_num [x₀]
  have h_ne : ∀ i j : Fin 3, i ≠ j →
      ∀ᵐ ω ∂P, conformalScore leaveOneOutAbsSumScore (Y ω) i ≠
        conformalScore leaveOneOutAbsSumScore (Y ω) j := by
    intro i j hij
    refine Filter.Eventually.of_forall fun π ↦ ?_
    change conformalScore leaveOneOutAbsSumScore (x₀ ∘ π) i ≠
      conformalScore leaveOneOutAbsSumScore (x₀ ∘ π) j
    rw [conformalScore_comp_perm, conformalScore_comp_perm]
    have hπ : π i ≠ π j := π.injective.ne hij
    obtain ⟨a, ha⟩ : ∃ a : Fin 3, π i = a := ⟨π i, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin 3, π j = b := ⟨π j, rfl⟩
    fin_cases a <;> fin_cases b <;>
      simp_all [hx₀_scores.1, hx₀_scores.2.1, hx₀_scores.2.2]
  have hα : (3 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h_eq := @conformalRegion_coverage_eq_of_ae_pairwise_ne Ω ℝ mΩ _ P hP 2 Y
    hY_exch hY_meas leaveOneOutAbsSumScore hΔ h_ne (3 / 4) hα
  have h_floor : ⌊((2 + 1 : ℕ) : ℝ) * (3 / 4 : ℝ)⌋ = 2 := by norm_num
  have h_val : @Measure.real Ω mΩ P {ω | Y ω (Fin.last 2) ∈
      conformalRegion leaveOneOutAbsSumScore 2 (3 / 4) (Y ω ∘ Fin.castSucc)} = 1 / 3 := by
    rw [h_eq, h_floor]; norm_num
  refine ⟨Ω, h_nontriv, mΩ, P, hP, Y, hY_exch, hY_meas,
    leaveOneOutAbsSumScore, hΔ, 3 / 4, hα, h_ne, ?_, ?_⟩
  · rw [h_val]; norm_num
  · rw [h_val, conformalUpperCoverage_def]; norm_num

/-- Sharpness witness for tie saturation: when all observations are tied (`Y` constant on
`Equiv.Perm (Fin 3)`), the conformal region covers with probability `1`, strictly exceeding
`conformalUpperCoverage 3 (3 / 4) = 7 / 12` and demonstrating that the almost-sure pairwise
distinctness assumption in `conformalRegion_coverage_le_of_ae_pairwise_ne` is sharp. -/
private theorem exists_conformalRegion_tie_saturation_witness :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (Y : Ω → Fin 3 → ℝ)
      (_ : IsExchangeable Y P) (_ : AEMeasurable Y P)
      (Δ : Multiset ℝ → ℝ → ℝ)
      (_ : Measurable (fun z : Fin 3 → ℝ ↦ conformalScore Δ z (Fin.last 2)))
      (αLevel : ℝ) (_ : αLevel ≤ 1 + 1 / ((2 + 1 : ℕ) : ℝ)),
      conformalUpperCoverage 3 αLevel <
        P.real {ω | Y ω (Fin.last 2) ∈ conformalRegion Δ 2 αLevel (Y ω ∘ Fin.castSucc)} := by
  let Ω := Equiv.Perm (Fin 3)
  have h_nontriv : Nontrivial Ω := ⟨⟨1, Equiv.swap 0 1, by decide⟩⟩
  let mΩ : MeasurableSpace Ω := ⊤
  let P : @Measure Ω mΩ := @uniformCountMeasure Ω _ mΩ
  have hP : @IsProbabilityMeasure Ω mΩ P := @isProbabilityMeasure_uniformCountMeasure Ω _ _ mΩ
  let Y : Ω → Fin 3 → ℝ := fun _ _ ↦ 0
  have hY_exch : @IsExchangeable Ω (Fin 3) ℝ mΩ _ Y P := @isExchangeable_const Ω (Fin 3) ℝ mΩ _ 0 P
  have hY_meas : @AEMeasurable Ω (Fin 3 → ℝ) _ mΩ Y P :=
    @Measurable.aemeasurable Ω (Fin 3 → ℝ) mΩ _ Y P (fun _ _ ↦ trivial)
  have hΔ : Measurable (fun z : Fin 3 → ℝ ↦
      conformalScore leaveOneOutAbsSumScore z (Fin.last 2)) :=
    measurable_conformalScore_leaveOneOutAbsSumScore 2
  have hα : (3 / 4 : ℝ) ≤ 1 + 1 / ((2 + 1 : ℕ) : ℝ) := by norm_num
  have h_all : {ω | Y ω (Fin.last 2) ∈
      conformalRegion leaveOneOutAbsSumScore 2 (3 / 4) (Y ω ∘ Fin.castSucc)} = Set.univ := by
    ext π
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, mem_conformalRegion_iff]
    have h_plaus : conformalPlausibility leaveOneOutAbsSumScore (Y π ∘ Fin.castSucc)
        (Y π (Fin.last 2)) = 1 := by
      have h_snoc : Fin.snoc (Y π ∘ Fin.castSucc) (Y π (Fin.last 2)) = Y π :=
        funext fun i ↦ Fin.lastCases (Fin.snoc_last _ _) (fun j ↦ Fin.snoc_castSucc _ _ j) i
      rw [conformalPlausibility_def, h_snoc]
      simp_rw [conformalScore_leaveOneOutAbsSumScore]
      simp [Y]
    rw [h_plaus]; norm_num
  refine ⟨Ω, h_nontriv, mΩ, P, hP, Y, hY_exch, hY_meas,
    leaveOneOutAbsSumScore, hΔ, 3 / 4, hα, ?_⟩
  rw [h_all, @probReal_univ Ω mΩ P hP, conformalUpperCoverage_def]; norm_num

end Witnesses

end PaperLib.Statistics.Conformal
