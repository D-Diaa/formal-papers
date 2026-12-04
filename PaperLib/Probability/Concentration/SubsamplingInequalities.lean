module

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Bernstein
import TauCeti.Probability.Moments.Pi

/-!
# Subsampling, Leave-One-Out Variance, Without-Replacement Bernstein, and Subset-Product Chernoff

This module develops reusable combinatorial and subsampling concentration inequalities on finite
subsets, product measures, and weakly dependent indicator families:

1. **Leave-one-out subset variance inequality on `Finset.powersetCard`**:
   For `f : Finset (Fin n) → ℝ`, `subsetMean n w f`, `subsetVar n w f`, and
   `looSubsetMean n w f i` satisfy the orthogonal-projection variance bound
   `(n : ℝ)⁻¹ * ∑ i : Fin n, (looSubsetMean n w f i - subsetMean n w f) ^ 2 ≤
     (w : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - (w : ℝ))) * subsetVar n w f`
   whenever `w + 1 ≤ n` and `2 ≤ n` (including `w = 0`).
2. **Without-replacement disjoint-block convex and Bernstein inequalities**:
   - `ProbabilityTheory.withoutReplacementAvg`: complete average of `ψ : (Fin w → α) → ℝ` over
     embeddings `Fin w ↪ Fin n`.
   - `ProbabilityTheory.withoutReplacement_convex_le_iid_blocks`: convex expectation comparison by
     averaging `m` disjoint blocks of size `w` (`m * w ≤ n`) over random permutations of `Fin n`.
   - `ProbabilityTheory.withoutReplacement_centered_bernstein_tail`,
     `ProbabilityTheory.withoutReplacement_centered_bernstein_tail_min` (with sharp factor
     `3 * m / 8` from `σ² + Δ / 3 ≤ (4 / 3) * max σ² Δ`), and
     `ProbabilityTheory.withoutReplacement_centered_bernstein_tail_of_var_zero`: two-sided
     exponential Bernstein concentration for `withoutReplacementAvg ψ S` under `S ~ D^n`.
3. **Subset-product multiplicative Chernoff bound**:
   - `ProbabilityTheory.mgf_sum_le_exp_of_forall_subset_prod_le`,
     `ProbabilityTheory.measureReal_sum_ge_le_exp_bennettRate_of_forall_subset_prod_le`,
     `ProbabilityTheory.measureReal_sum_ge_le_exp_of_forall_subset_prod_le`,
     `ProbabilityTheory.measureReal_sum_ge_le_exp_of_forall_iInter_le`,
     `ProbabilityTheory.measureReal_card_ge_le_exp_of_forall_iInter_le`:
     multiplicative upper-tail bound `exp (-δ ^ 2 * p * |ι| / (2 + δ))` for `[0, 1]`-valued
     variables under `∀ G, E[∏ i ∈ G, X i] ≤ p ^ G.card`.
4. **Concrete `[Nontrivial]` non-vacuity and sharpness witnesses**:
   attaining equality and strict inequality in leave-one-out variance, two-trial Rademacher
   Bernstein tails, and two-coordinate subset-product Chernoff tails.

## Main declarations

* `ProbabilityTheory.subsetMean`, `ProbabilityTheory.subsetVar`,
  `ProbabilityTheory.looSubsetMean`, `ProbabilityTheory.mean_looSubsetMean`,
  `ProbabilityTheory.variance_looSubsetMean_le`,
  `ProbabilityTheory.variance_looSubsetMean_le_uniformOn`
* `ProbabilityTheory.withoutReplacementAvg`,
  `ProbabilityTheory.withoutReplacement_convex_le_iid_blocks`,
  `ProbabilityTheory.withoutReplacement_centered_bernstein_tail_of_var_zero`,
  `ProbabilityTheory.withoutReplacement_centered_bernstein_tail`,
  `ProbabilityTheory.withoutReplacement_centered_bernstein_tail_min`
* `ProbabilityTheory.mgf_sum_le_exp_of_forall_subset_prod_le`,
  `ProbabilityTheory.measureReal_sum_ge_le_exp_bennettRate_of_forall_subset_prod_le`,
  `ProbabilityTheory.measureReal_sum_ge_le_exp_of_forall_subset_prod_le`,
  `ProbabilityTheory.measureReal_sum_ge_le_exp_of_forall_iInter_le`,
  `ProbabilityTheory.measureReal_card_ge_le_exp_of_forall_iInter_le`
* `ProbabilityTheory.exists_looSubsetMean_eq_and_strict_lt`,
  `ProbabilityTheory.exists_withoutReplacement_bernstein_witness`,
  `ProbabilityTheory.exists_subset_prod_chernoff_witness`
-/

public section

open Filter Finset MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Leave-One-Out Subset Variance on `powersetCard` -/

section LeaveOneOutVariance

private lemma integral_uniformOn_finset {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (s : Finset Ω) (f : Ω → ℝ) :
    ∫ x, f x ∂uniformOn (s : Set Ω) = (∑ x ∈ s, f x) / (s.card : ℝ) := by
  classical
  let : Fintype Ω := Fintype.ofFinite Ω
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have := isProbabilityMeasure_uniformOn s.finite_toSet (Finset.coe_nonempty.mpr hs)
  rw [integral_fintype (Integrable.of_finite (μ := uniformOn (s : Set Ω)))]
  have hval : ∀ x : Ω, (uniformOn (s : Set Ω)).real {x} =
      if x ∈ s then (s.card : ℝ)⁻¹ else 0 := fun x ↦ by
    rw [measureReal_def, show uniformOn (s : Set Ω) ({x} : Set Ω) =
        (#(s ∩ ({x} : Finset Ω)) : ℝ≥0∞) / (#s : ℝ≥0∞) by
      simpa using uniformOn_apply_finset (s := s) (t := ({x} : Finset Ω)), ENNReal.toReal_div]
    by_cases hxs : x ∈ s
    · simp [hxs]
    · have hem : s ∩ ({x} : Finset Ω) = ∅ := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        intro hys hyx
        exact hxs (hyx ▸ hys)
      rw [hem]
      simp [hxs]
  simp_rw [hval, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
    ← Finset.mul_sum, mul_comm, div_eq_mul_inv]

private lemma variance_uniformOn_finset {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (s : Finset Ω) (f : Ω → ℝ) :
    Var[f; uniformOn (s : Set Ω)] =
      (∑ x ∈ s, (f x - (∑ y ∈ s, f y) / (s.card : ℝ)) ^ 2) / (s.card : ℝ) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have := isProbabilityMeasure_uniformOn s.finite_toSet (Finset.coe_nonempty.mpr hs)
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable, ← integral_uniformOn_finset s f]
  exact integral_uniformOn_finset s (fun x ↦ (f x - ∫ y, f y ∂uniformOn (s : Set Ω)) ^ 2)

/-- The uniform mean of `f : Finset (Fin n) → ℝ` over all `w`-element subsets of `Fin n`. -/
noncomputable def subsetMean (n w : ℕ) (f : Finset (Fin n) → ℝ) : ℝ :=
  (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard w, f T) / (Nat.choose n w : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.subsetMean`. -/
theorem subsetMean_def (n w : ℕ) (f : Finset (Fin n) → ℝ) :
    subsetMean n w f =
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard w, f T) / (Nat.choose n w : ℝ) := by
  rfl

/-- The uniform mean of a constant function on `w`-element subsets (`w ≤ n`) is that constant. -/
@[simp]
theorem subsetMean_const {n w : ℕ} (hw : w ≤ n) (c : ℝ) :
    subsetMean n w (fun _ ↦ c) = c := by
  rw [subsetMean_def, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr (Nat.choose_pos hw).ne')

/-- Bridge between `subsetMean n w f` and the Bochner integral on `uniformOn` of
`powersetCard w`. -/
theorem subsetMean_eq_integral (n w : ℕ) (f : Finset (Fin n) → ℝ) :
    subsetMean n w f = ∫ T, f T ∂uniformOn
      (((Finset.univ : Finset (Fin n)).powersetCard w : Finset _) : Set _) := by
  rw [integral_uniformOn_finset, Finset.card_powersetCard, Finset.card_fin, subsetMean_def]

/-- The uniform variance of `f : Finset (Fin n) → ℝ` over all `w`-element subsets of `Fin n`. -/
noncomputable def subsetVar (n w : ℕ) (f : Finset (Fin n) → ℝ) : ℝ :=
  (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard w, (f T - subsetMean n w f) ^ 2) /
    (Nat.choose n w : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.subsetVar`. -/
theorem subsetVar_def (n w : ℕ) (f : Finset (Fin n) → ℝ) :
    subsetVar n w f =
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard w, (f T - subsetMean n w f) ^ 2) /
        (Nat.choose n w : ℝ) := by
  rfl

/-- `subsetVar n w f` is always nonnegative. -/
theorem subsetVar_nonneg (n w : ℕ) (f : Finset (Fin n) → ℝ) : 0 ≤ subsetVar n w f :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- Every constant function has zero subset variance. -/
@[simp]
theorem subsetVar_const (n w : ℕ) (c : ℝ) : subsetVar n w (fun _ ↦ c) = 0 := by
  by_cases hw : w ≤ n
  · simp [subsetVar_def, subsetMean_const hw]
  · simp [subsetVar_def, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hw)]

/-- Bridge between `subsetVar n w f` and `ProbabilityTheory.variance` on `uniformOn` of
`powersetCard w`. -/
theorem subsetVar_eq_variance (n w : ℕ) (f : Finset (Fin n) → ℝ) :
    subsetVar n w f = Var[f; uniformOn
      (((Finset.univ : Finset (Fin n)).powersetCard w : Finset _) : Set _)] := by
  rw [variance_uniformOn_finset, Finset.card_powersetCard, Finset.card_fin, subsetVar_def,
    subsetMean_def]

/-- The leave-one-out uniform mean of `f : Finset (Fin n) → ℝ` over all `w`-element subsets of
`(Finset.univ : Finset (Fin n)).erase i`. -/
noncomputable def looSubsetMean (n w : ℕ) (f : Finset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  (∑ T ∈ ((Finset.univ : Finset (Fin n)).erase i).powersetCard w, f T) /
    (Nat.choose (n - 1) w : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.looSubsetMean`. -/
theorem looSubsetMean_def (n w : ℕ) (f : Finset (Fin n) → ℝ) (i : Fin n) :
    looSubsetMean n w f i =
      (∑ T ∈ ((Finset.univ : Finset (Fin n)).erase i).powersetCard w, f T) /
        (Nat.choose (n - 1) w : ℝ) := by
  rfl

/-- The leave-one-out subset mean of a constant function (`w + 1 ≤ n`) is that constant. -/
@[simp]
theorem looSubsetMean_const {n w : ℕ} (hw : w + 1 ≤ n) (c : ℝ) (i : Fin n) :
    looSubsetMean n w (fun _ ↦ c) i = c := by
  rw [looSubsetMean_def, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')

/-- Bridge between `looSubsetMean n w f i` and the Bochner integral on `uniformOn` of
`(Finset.univ.erase i).powersetCard w`. -/
theorem looSubsetMean_eq_integral (n w : ℕ) (f : Finset (Fin n) → ℝ) (i : Fin n) :
    looSubsetMean n w f i =
      ∫ T, f T ∂uniformOn
        ((((Finset.univ : Finset (Fin n)).erase i).powersetCard w : Finset _) : Set _) := by
  rw [integral_uniformOn_finset, Finset.card_powersetCard,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, looSubsetMean_def]

private lemma powersetCard_erase_eq_filter {n w : ℕ} (i : Fin n) :
    ((Finset.univ : Finset (Fin n)).erase i).powersetCard w =
      ((Finset.univ : Finset (Fin n)).powersetCard w).filter (fun T ↦ i ∉ T) := by
  ext T
  simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_univ, true_and]
  exact ⟨fun ⟨hT, hc⟩ ↦ ⟨hc, fun hi ↦ (Finset.mem_erase.mp (hT hi)).1 rfl⟩,
    fun ⟨hc, hi⟩ ↦ ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨by rintro rfl; exact hi hx, mem_univ x⟩, hc⟩⟩

private lemma nat_sub_mul_choose_eq {n w : ℕ} (hw : w + 1 ≤ n) :
    (n - w) * Nat.choose n w = n * Nat.choose (n - 1) w := by
  have h1 : n - w = (n - w - 1) + 1 := by omega
  have h2 : n = (n - 1) + 1 := by omega
  have hsub : (n - 1) - w = n - w - 1 := by omega
  calc
    (n - w) * Nat.choose n w
        = Nat.choose ((n - 1) + 1) ((n - w - 1) + 1) * ((n - w - 1) + 1) := by
          rw [← h1, ← h2, mul_comm, Nat.choose_symm (by omega)]
    _ = ((n - 1) + 1) * Nat.choose (n - 1) (n - w - 1) :=
          (Nat.add_one_mul_choose_eq (n - 1) (n - w - 1)).symm
    _ = n * Nat.choose (n - 1) w := by rw [← h2, ← hsub, Nat.choose_symm (by omega)]

private lemma sum_loo_powersetCard {n w : ℕ} (g : Finset (Fin n) → ℝ) :
    (∑ i : Fin n, ∑ T ∈ ((Finset.univ : Finset (Fin n)).erase i).powersetCard w, g T) =
      ((n - w : ℕ) : ℝ) * ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard w, g T := by
  simp_rw [powersetCard_erase_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hcnt : (Finset.univ.filter fun i : Fin n ↦ i ∉ T).card = n - w := by
    rw [show Finset.univ.filter (fun i : Fin n ↦ i ∉ T) = Tᶜ by ext; simp,
      Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hT).2]
  rw [← Finset.sum_filter, Finset.sum_const, hcnt, nsmul_eq_mul]

/-- The uniform average of the leave-one-out subset means over `i : Fin n` equals `subsetMean`
whenever `w + 1 ≤ n`. -/
theorem mean_looSubsetMean {n w : ℕ} (hw : w + 1 ≤ n) (f : Finset (Fin n) → ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, looSubsetMean n w f i = subsetMean n w f := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hch1_pos : (0 : ℝ) < Nat.choose (n - 1) w := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch_pos : (0 : ℝ) < Nat.choose n w := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hcast : ((n - w : ℕ) : ℝ) * (Nat.choose n w : ℝ) = (n : ℝ) * (Nat.choose (n - 1) w : ℝ) := by
    exact_mod_cast nat_sub_mul_choose_eq hw
  simp_rw [looSubsetMean_def, ← Finset.sum_div]
  rw [sum_loo_powersetCard, subsetMean_def]
  field_simp [hn_pos.ne', hch1_pos.ne', hch_pos.ne']
  linear_combination (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard w, f T) * hcast

private lemma sum_powersetCard_linear_sq {n w : ℕ} (hw1 : 1 ≤ w) (hw : w + 1 ≤ n)
    (α : Fin n → ℝ) (hα : ∑ i : Fin n, α i = 0) :
    ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard w, (∑ i ∈ T, α i) ^ 2 =
      (Nat.choose (n - 2) (w - 1) : ℝ) * ∑ i : Fin n, α i ^ 2 := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard w
  have hexp : ∀ T ∈ P, (∑ i ∈ T, α i) ^ 2 =
      ∑ i ∈ T, α i ^ 2 + ∑ i ∈ T, ∑ j ∈ T.erase i, α i * α j := fun T _ ↦ by
    have h1 : (∑ i ∈ T, α i) ^ 2 = ∑ i ∈ T, ∑ j ∈ T, α i * α j := by
      rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.add_sum_erase T (fun j ↦ α i * α j) hi, sq, add_comm]
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib]
  have hdiag : ∑ T ∈ P, ∑ i ∈ T, α i ^ 2 =
      (Nat.choose (n - 1) (w - 1) : ℝ) * ∑ i : Fin n, α i ^ 2 := by
    have hsw : ∑ T ∈ P, ∑ i ∈ T, α i ^ 2 =
        ∑ i : Fin n, ∑ T ∈ P.filter (fun T ↦ ({i} : Finset (Fin n)) ⊆ T), α i ^ 2 := by
      simp_rw [Finset.singleton_subset_iff, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [← Finset.sum_filter]; congr 1; ext i; simp
    rw [hsw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_const, Finset.card_filter_powersetCard_subset _ _ _
      (Finset.subset_univ _) (by simpa using hw1), Finset.card_fin, Finset.card_singleton,
      nsmul_eq_mul]
  rcases eq_or_lt_of_le hw1 with rfl | hw2
  · have hoff : ∑ T ∈ P, ∑ i ∈ T, ∑ j ∈ T.erase i, α i * α j = 0 := by
      refine Finset.sum_eq_zero fun T hT ↦ Finset.sum_eq_zero fun i hi ↦ ?_
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT).2
      subst hk; simp [Finset.mem_singleton.mp hi]
    rw [hdiag, hoff, add_zero, Nat.sub_self, Nat.choose_zero_right, Nat.choose_zero_right]
  · have hoff_sum : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, α i * α j =
        -∑ i : Fin n, α i ^ 2 := by
      have htot : (∑ i : Fin n, ∑ j : Fin n, α i * α j) = 0 := by
        simp_rw [← Finset.mul_sum, hα, mul_zero, Finset.sum_const_zero]
      have hsplit : ∑ i : Fin n, ∑ j : Fin n, α i * α j =
          ∑ i : Fin n, α i ^ 2 + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, α i * α j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ α i * α j) (Finset.mem_univ i), sq]
      linarith
    have hoff : ∑ T ∈ P, ∑ i ∈ T, ∑ j ∈ T.erase i, α i * α j =
        -(Nat.choose (n - 2) (w - 2) : ℝ) * ∑ i : Fin n, α i ^ 2 := by
      have hinner : ∀ T ∈ P, ∑ i ∈ T, ∑ j ∈ T.erase i, α i * α j =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            if ({i, j} : Finset (Fin n)) ⊆ T then α i * α j else 0 := fun T _ ↦ by
        have h1 : ∀ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            (if ({i, j} : Finset (Fin n)) ⊆ T then α i * α j else 0) =
            if i ∈ T then ∑ j ∈ T.erase i, α i * α j else 0 := fun i ↦ by
          by_cases hi : i ∈ T
          · simp only [hi, ↓reduceIte, ← Finset.sum_filter]
            exact Finset.sum_congr (by ext j; simp [Finset.insert_subset_iff, hi]) fun _ _ ↦ rfl
          · simp only [hi, ↓reduceIte]
            exact Finset.sum_eq_zero fun j _ ↦ by simp [Finset.insert_subset_iff, hi]
        simp_rw [h1, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
      have hsw : ∑ T ∈ P, ∑ i ∈ T, ∑ j ∈ T.erase i, α i * α j =
          ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            ∑ _T ∈ P.filter (fun T ↦ ({i, j} : Finset (Fin n)) ⊆ T), α i * α j := by
        rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_filter _ _).symm
      rw [hsw]
      have hconst : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i,
          ∑ _T ∈ P.filter (fun T ↦ ({i, j} : Finset (Fin n)) ⊆ T), α i * α j =
            (Nat.choose (n - 2) (w - 2) : ℝ) * (α i * α j) := fun i j hj ↦ by
        have hpair : ({i, j} : Finset (Fin n)).card = 2 :=
          Finset.card_pair (Finset.mem_erase.mp hj).1.symm
        rw [Finset.sum_const, Finset.card_filter_powersetCard_subset _ _ _
          (Finset.subset_univ _) (by omega), Finset.card_fin, hpair, nsmul_eq_mul]
      calc
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
            ∑ _T ∈ P.filter (fun T ↦ ({i, j} : Finset (Fin n)) ⊆ T), α i * α j
            = ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
                (Nat.choose (n - 2) (w - 2) : ℝ) * (α i * α j) :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ hconst i j hj
        _ = (Nat.choose (n - 2) (w - 2) : ℝ) *
              ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, α i * α j := by
              simp_rw [← Finset.mul_sum]
        _ = -(Nat.choose (n - 2) (w - 2) : ℝ) * ∑ i : Fin n, α i ^ 2 := by
              rw [hoff_sum]; ring
    have hpas : Nat.choose (n - 1) (w - 1) =
        Nat.choose (n - 2) (w - 2) + Nat.choose (n - 2) (w - 1) := by
      have hn1 : n - 1 = (n - 2) + 1 := by omega
      have hw1' : w - 1 = (w - 2) + 1 := by omega
      rw [hn1, hw1', Nat.choose_succ_succ]
    have hpasR : (Nat.choose (n - 1) (w - 1) : ℝ) - (Nat.choose (n - 2) (w - 2) : ℝ) =
        (Nat.choose (n - 2) (w - 1) : ℝ) := by
      have : (Nat.choose (n - 1) (w - 1) : ℝ) =
          (Nat.choose (n - 2) (w - 2) : ℝ) + (Nat.choose (n - 2) (w - 1) : ℝ) := by
        exact_mod_cast hpas
      linarith
    rw [hdiag, hoff]
    linear_combination (∑ i : Fin n, α i ^ 2) * hpasR

/-- **Leave-one-out subset variance inequality on `Finset.powersetCard`**: for `w + 1 ≤ n` and
`2 ≤ n`, the uniform variance of the leave-one-out means `looSubsetMean n w f i` is at most
`w / ((n - 1) * (n - w))` times `subsetVar n w f`. -/
theorem variance_looSubsetMean_le {w n : ℕ} (hw : w + 1 ≤ n) (hn : 2 ≤ n)
    (f : Finset (Fin n) → ℝ) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (looSubsetMean n w f i - subsetMean n w f) ^ 2 ≤
      (w : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - (w : ℝ))) * subsetVar n w f := by
  rcases Nat.eq_zero_or_pos w with rfl | hw1
  · have hzero : ∀ i : Fin n, looSubsetMean n 0 f i = subsetMean n 0 f := fun i ↦ by
      rw [looSubsetMean_def, subsetMean_def, Finset.powersetCard_zero, Finset.powersetCard_zero]
      simp
    simp [hzero]
  let P := (Finset.univ : Finset (Fin n)).powersetCard w
  let μ := subsetMean n w f
  let f0 : Finset (Fin n) → ℝ := fun T ↦ f T - μ
  have hch_pos : (0 : ℝ) < Nat.choose n w := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch1_pos : (0 : ℝ) < Nat.choose (n - 1) w := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc0_pos : (0 : ℝ) < Nat.choose (n - 2) (w - 1) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hf0_sum : ∑ T ∈ P, f0 T = 0 := by
    simp only [f0, Finset.sum_sub_distrib, Finset.sum_const, P, Finset.card_powersetCard,
      Finset.card_fin, nsmul_eq_mul, μ, subsetMean_def]
    rw [mul_div_cancel₀ _ hch_pos.ne', sub_self]
  let S : Fin n → ℝ := fun i ↦ ∑ T ∈ ((Finset.univ : Finset (Fin n)).erase i).powersetCard w, f0 T
  have hS_sum : ∑ i : Fin n, S i = 0 := by rw [sum_loo_powersetCard f0, hf0_sum, mul_zero]
  let c0 : ℝ := Nat.choose (n - 2) (w - 1)
  let α : Fin n → ℝ := fun i ↦ -S i / c0
  have hα_sum : ∑ i : Fin n, α i = 0 := by
    simp only [α, ← Finset.sum_div, neg_div, Finset.sum_neg_distrib, hS_sum, zero_div, neg_zero]
  let g : Finset (Fin n) → ℝ := fun T ↦ ∑ i ∈ T, α i
  have hg_sq : ∑ T ∈ P, g T ^ 2 = c0 * ∑ i : Fin n, α i ^ 2 :=
    sum_powersetCard_linear_sq hw1 hw α hα_sum
  have hfg : ∑ T ∈ P, f0 T * g T = c0 * ∑ i : Fin n, α i ^ 2 := by
    have hpt : ∀ T ∈ P, f0 T * g T = ∑ i : Fin n, if i ∈ T then α i * f0 T else 0 := fun T _ ↦ by
      rw [← Finset.sum_filter, show Finset.univ.filter (fun i ↦ i ∈ T) = T by ext i; simp,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hsw : ∑ T ∈ P, f0 T * g T =
        ∑ i : Fin n, α i * ∑ T ∈ P.filter (fun T ↦ i ∈ T), f0 T := by
      rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_filter]
    have hmem_sum : ∀ i : Fin n, ∑ T ∈ P.filter (fun T ↦ i ∈ T), f0 T = -S i := fun i ↦ by
      have hadd := Finset.sum_filter_add_sum_filter_not P (fun T ↦ i ∈ T) f0
      rw [hf0_sum, ← powersetCard_erase_eq_filter] at hadd
      change ∑ T ∈ P.filter (fun T ↦ i ∈ T), f0 T + S i = 0 at hadd
      linarith
    rw [hsw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hmem_sum i]
    dsimp only [α]
    field_simp [hc0_pos.ne']
  have hproj_nn : 0 ≤ ∑ T ∈ P, (f0 T - g T) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hproj_exp : ∑ T ∈ P, (f0 T - g T) ^ 2 =
      ∑ T ∈ P, f0 T ^ 2 - 2 * ∑ T ∈ P, f0 T * g T + ∑ T ∈ P, g T ^ 2 := by
    have hsq : ∀ T ∈ P, (f0 T - g T) ^ 2 = f0 T ^ 2 - 2 * (f0 T * g T) + g T ^ 2 := fun T _ ↦ by
      ring
    rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hbound : c0 * ∑ i : Fin n, α i ^ 2 ≤ ∑ T ∈ P, f0 T ^ 2 := by linarith
  have hS_loo : ∀ i : Fin n, S i =
      (Nat.choose (n - 1) w : ℝ) * (looSubsetMean n w f i - μ) := fun i ↦ by
    have hcard : (((Finset.univ : Finset (Fin n)).erase i).powersetCard w).card =
        Nat.choose (n - 1) w := by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    dsimp only [S, f0, looSubsetMean]
    rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
    field_simp [hch1_pos.ne']
  have hα_loo : c0 * ∑ i : Fin n, α i ^ 2 =
      ((Nat.choose (n - 1) w : ℝ) ^ 2 / c0) *
        ∑ i : Fin n, (looSubsetMean n w f i - μ) ^ 2 := by
    have hterm : ∀ i : Fin n, α i ^ 2 =
        ((Nat.choose (n - 1) w : ℝ) ^ 2 / c0 ^ 2) * (looSubsetMean n w f i - μ) ^ 2 := fun i ↦ by
      dsimp only [α]; rw [hS_loo i]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    field_simp [hc0_pos.ne']
  have hbin1 : (n - w) * Nat.choose n w = n * Nat.choose (n - 1) w := nat_sub_mul_choose_eq hw
  have hbin2 : w * Nat.choose (n - 1) w = (n - 1) * Nat.choose (n - 2) (w - 1) := by
    have hn1 : n - 1 = (n - 2) + 1 := by omega
    have hw1' : w = (w - 1) + 1 := by omega
    have hmul := Nat.add_one_mul_choose_eq (n - 2) (w - 1)
    rw [← hn1, ← hw1'] at hmul
    linarith
  have hbinR : (((n : ℝ) - (w : ℝ)) * (Nat.choose n w : ℝ)) *
      (((n : ℝ) - 1) * c0) = (n : ℝ) * (w : ℝ) * (Nat.choose (n - 1) w : ℝ) ^ 2 := by
    have h1 : ((n : ℝ) - (w : ℝ)) * (Nat.choose n w : ℝ) =
        (n : ℝ) * (Nat.choose (n - 1) w : ℝ) := by
      have : ((n - w : ℕ) : ℝ) = (n : ℝ) - (w : ℝ) := by rw [Nat.cast_sub (by omega)]
      rw [← this]; exact_mod_cast hbin1
    have h2 : (w : ℝ) * (Nat.choose (n - 1) w : ℝ) = ((n : ℝ) - 1) * c0 := by
      have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      dsimp only [c0]; rw [← this]; exact_mod_cast hbin2
    rw [h1, ← h2]; ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hnw_pos : (0 : ℝ) < (n : ℝ) - (w : ℝ) := by
    have : (w : ℝ) + 1 ≤ n := by exact_mod_cast hw
    linarith
  rw [hα_loo] at hbound
  have hvar : subsetVar n w f = (∑ T ∈ P, f0 T ^ 2) / (Nat.choose n w : ℝ) := rfl
  rw [hvar]
  have hstep : ∑ i : Fin n, (looSubsetMean n w f i - μ) ^ 2 ≤
      (c0 / (Nat.choose (n - 1) w : ℝ) ^ 2) * ∑ T ∈ P, f0 T ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hbound
      (by positivity : 0 ≤ c0 / (Nat.choose (n - 1) w : ℝ) ^ 2)
    refine (le_of_eq ?_).trans hmul
    dsimp only [c0]
    field_simp [hc0_pos.ne', hch1_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hn_pos.le)
  refine hmul.trans_eq ?_
  field_simp [hn_pos.ne', hn1_pos.ne', hnw_pos.ne', hch_pos.ne', hch1_pos.ne']
  linear_combination (∑ T ∈ P, f0 T ^ 2) * hbinR

/-- Measure-theoretic bridge for `variance_looSubsetMean_le`: the variance of `looSubsetMean n w f`
under the uniform measure on `Fin n` is at most `w / ((n - 1) * (n - w))` times the variance of `f`
under `uniformOn (Finset.univ.powersetCard w)`. -/
theorem variance_looSubsetMean_le_uniformOn {w n : ℕ} (hw : w + 1 ≤ n) (hn : 2 ≤ n)
    (f : Finset (Fin n) → ℝ) :
    Var[looSubsetMean n w f; uniformOn (Set.univ : Set (Fin n))] ≤
      (w : ℝ) / (((n : ℝ) - 1) * ((n : ℝ) - (w : ℝ))) * Var[f; uniformOn
        (((Finset.univ : Finset (Fin n)).powersetCard w : Finset _) : Set _)] := by
  have hvar_loo : Var[looSubsetMean n w f; uniformOn (Set.univ : Set (Fin n))] =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (looSubsetMean n w f i - subsetMean n w f) ^ 2 := by
    rw [show (Set.univ : Set (Fin n)) = ((Finset.univ : Finset (Fin n)) : Set (Fin n))
        from Finset.coe_univ.symm,
      variance_uniformOn_finset, Finset.card_fin]
    have hmean_div : (∑ i : Fin n, looSubsetMean n w f i) / (n : ℝ) = subsetMean n w f := by
      rw [div_eq_inv_mul]; exact mean_looSubsetMean hw f
    rw [hmean_div, div_eq_inv_mul]
  rw [hvar_loo, ← subsetVar_eq_variance]
  exact variance_looSubsetMean_le hw hn f

end LeaveOneOutVariance

/-! ### 2. Without-Replacement Disjoint-Block Convex and Bernstein Inequalities -/

section WithoutReplacementBernstein

/-- Complete without-replacement average of a `w`-ary statistic `ψ : (Fin w → α) → ℝ` over all
injective embeddings `Fin w ↪ Fin n` of a sample `S : Fin n → α`. Returns `0` when `n < w`. -/
noncomputable def withoutReplacementAvg {α : Type*} {w n : ℕ}
    (ψ : (Fin w → α) → ℝ) (S : Fin n → α) : ℝ :=
  (Fintype.card (Fin w ↪ Fin n) : ℝ)⁻¹ * ∑ e : Fin w ↪ Fin n, ψ (fun j ↦ S (e j))

/-- Definitional unfolding of `ProbabilityTheory.withoutReplacementAvg`. -/
theorem withoutReplacementAvg_def {α : Type*} {w n : ℕ}
    (ψ : (Fin w → α) → ℝ) (S : Fin n → α) :
    withoutReplacementAvg ψ S =
      (Fintype.card (Fin w ↪ Fin n) : ℝ)⁻¹ * ∑ e : Fin w ↪ Fin n, ψ (fun j ↦ S (e j)) := by
  rfl

/-- The without-replacement average of a constant statistic (`w ≤ n`) equals that constant. -/
@[simp]
theorem withoutReplacementAvg_const {α : Type*} {w n : ℕ} (hw : w ≤ n) (c : ℝ) (S : Fin n → α) :
    withoutReplacementAvg (fun _ : Fin w → α ↦ c) S = c := by
  have : Nonempty (Fin w ↪ Fin n) := ⟨Fin.castLEEmb hw⟩
  have hpos : (0 : ℝ) < Fintype.card (Fin w ↪ Fin n) := Nat.cast_pos.mpr Fintype.card_pos
  rw [withoutReplacementAvg_def, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    inv_mul_cancel_left₀ hpos.ne']

/-- Negating the statistic `ψ` negates `withoutReplacementAvg ψ S`. -/
@[simp]
theorem withoutReplacementAvg_neg {α : Type*} {w n : ℕ}
    (ψ : (Fin w → α) → ℝ) (S : Fin n → α) :
    withoutReplacementAvg (-ψ) S = -withoutReplacementAvg ψ S := by
  simp [withoutReplacementAvg_def, Finset.sum_neg_distrib]

/-- Measurability of `S ↦ withoutReplacementAvg ψ S` when `ψ` is measurable. -/
theorem measurable_withoutReplacementAvg {α : Type*} [MeasurableSpace α] {w n : ℕ}
    {ψ : (Fin w → α) → ℝ} (hψ : Measurable ψ) :
    Measurable (withoutReplacementAvg (n := n) ψ) := by
  unfold withoutReplacementAvg
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun e _ ↦ hψ.comp ?_)
  exact measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (e j)

private lemma convexOn_univ_exists_affine_le {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ∃ a : ℝ, ∀ x : ℝ, f 0 + a * x ≤ f x := by
  let S : Set ℝ := {m : ℝ | ∃ x < (0 : ℝ), m = (f x - f 0) / x}
  have hSne : S.Nonempty := ⟨(f (-1) - f 0) / (-1), -1, by norm_num, rfl⟩
  have hSbd : BddAbove S := by
    refine ⟨f 1 - f 0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hsec := hf.secant_mono (Set.mem_univ 0) (Set.mem_univ x) (Set.mem_univ 1)
      hx.ne one_ne_zero (by linarith)
    simpa using hsec
  refine ⟨sSup S, fun x ↦ ?_⟩
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hle : (f x - f 0) / x ≤ sSup S := le_csSup hSbd ⟨x, hx, rfl⟩
    have hmul : sSup S * x ≤ (f x - f 0) / x * x := mul_le_mul_of_nonpos_right hle hx.le
    rw [div_mul_cancel₀ _ hx.ne] at hmul; linarith
  · simp
  · have hle : sSup S ≤ (f x - f 0) / x := by
      refine csSup_le hSne ?_
      rintro _ ⟨y, hy, rfl⟩
      have hsec := hf.secant_mono (Set.mem_univ 0) (Set.mem_univ y) (Set.mem_univ x)
        hy.ne hx.ne' (by linarith)
      simpa using hsec
    have hmul : sSup S * x ≤ (f x - f 0) / x * x := mul_le_mul_of_nonneg_right hle hx.le
    rw [div_mul_cancel₀ _ hx.ne'] at hmul; linarith

private lemma sum_perm_eq_sum_embedding {w n : ℕ} (e₀ : Fin w ↪ Fin n)
    (G : (Fin w ↪ Fin n) → ℝ) :
    (Nat.factorial n : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n), G (e₀.trans p.toEmbedding) =
      (Fintype.card (Fin w ↪ Fin n) : ℝ)⁻¹ * ∑ e : Fin w ↪ Fin n, G e := by
  classical
  let F : (Fin w ↪ Fin n) → Finset (Equiv.Perm (Fin n)) := fun e ↦
    Finset.univ.filter fun p ↦ e₀.trans p.toEmbedding = e
  have hcard_eq : ∀ e : Fin w ↪ Fin n, (F e).card = (F e₀).card := fun e ↦ by
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair e₀ e e₀.injective e.injective
    symm
    refine Finset.card_bij (fun p _ ↦ σ * p) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun τ hτ ↦ ?_)
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      ext j
      have hpj : p (e₀ j) = e₀ j := congrArg (fun f : Fin w ↪ Fin n ↦ f j) hp
      simp [Equiv.Perm.mul_apply, hpj, hσ]
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      refine ⟨σ⁻¹ * τ, ?_, by simp⟩
      refine DFunLike.ext _ _ fun j ↦ ?_
      have hτj : τ (e₀ j) = e j := congrArg (fun f : Fin w ↪ Fin n ↦ f j) hτ
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.Perm.mul_apply, hτj]
      exact σ.injective (by simp [hσ j])
  have htot : (Nat.factorial n : ℝ) =
      (Fintype.card (Fin w ↪ Fin n) : ℝ) * ((F e₀).card : ℝ) := by
    have hnat : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
        ∑ e : Fin w ↪ Fin n, (F e).card := by
      simpa [F] using Finset.card_eq_sum_card_fiberwise
        (f := fun p : Equiv.Perm (Fin n) ↦ e₀.trans p.toEmbedding)
        (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
    have hsum_card : ∑ e : Fin w ↪ Fin n, (F e).card =
        Fintype.card (Fin w ↪ Fin n) * (F e₀).card := by
      rw [Finset.sum_congr rfl fun e _ ↦ hcard_eq e, Finset.sum_const, Finset.card_univ,
        smul_eq_mul]
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hnat
    exact_mod_cast (hnat.trans hsum_card)
  have hsum_fib : ∑ p : Equiv.Perm (Fin n), G (e₀.trans p.toEmbedding) =
      ((F e₀).card : ℝ) * ∑ e : Fin w ↪ Fin n, G e := by
    have hf := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun p : Equiv.Perm (Fin n) ↦ e₀.trans p.toEmbedding)
      (fun _ _ ↦ Finset.mem_univ _) (fun p ↦ G (e₀.trans p.toEmbedding))
    rw [← hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hconst : ∑ p ∈ F e, G (e₀.trans p.toEmbedding) = ∑ _p ∈ F e, G e :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [show Finset.univ.filter (fun p : Equiv.Perm (Fin n) ↦ e₀.trans p.toEmbedding = e) = F e
        from rfl, hconst, Finset.sum_const, hcard_eq e, nsmul_eq_mul]
  have : Nonempty (Fin w ↪ Fin n) := ⟨e₀⟩
  have hE_pos : (0 : ℝ) < Fintype.card (Fin w ↪ Fin n) := Nat.cast_pos.mpr Fintype.card_pos
  have hfac_pos : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [hsum_fib]
  field_simp [hfac_pos.ne', hE_pos.ne']
  rw [htot]; ring

private def blockEmb {w n m : ℕ} (hmw : m * w ≤ n) (k : Fin m) : Fin w ↪ Fin n where
  toFun j := ⟨k.1 * w + j.1, by
    calc
      k.1 * w + j.1 < k.1 * w + w := Nat.add_lt_add_left j.isLt _
      _ = (k.1 + 1) * w := by ring
      _ ≤ m * w := Nat.mul_le_mul_right w k.isLt
      _ ≤ n := hmw⟩
  inj' j₁ j₂ h := by ext; have hval := congrArg Fin.val h; dsimp only at hval; omega

private def blockSigmaEmb {w n m : ℕ} (hmw : m * w ≤ n) : ((_ : Fin m) × Fin w) ↪ Fin n where
  toFun p := blockEmb hmw p.1 p.2
  inj' p₁ p₂ h := by
    rcases p₁ with ⟨k₁, j₁⟩
    rcases p₂ with ⟨k₂, j₂⟩
    have hv : k₁.1 * w + j₁.1 = k₂.1 * w + j₂.1 := congrArg Fin.val h
    have hk : k₁ = k₂ := by
      ext
      rcases lt_trichotomy k₁.1 k₂.1 with hlt | heq | hgt
      · exfalso
        have : (k₁.1 + 1) * w ≤ k₂.1 * w := Nat.mul_le_mul_right w hlt
        nlinarith [j₁.isLt, j₂.isLt]
      · exact heq
      · exfalso
        have : (k₂.1 + 1) * w ≤ k₁.1 * w := Nat.mul_le_mul_right w hgt
        nlinarith [j₁.isLt, j₂.isLt]
    subst hk
    have hj : j₁ = j₂ := Fin.ext (by omega)
    subst hj; rfl

private lemma measurePreserving_blockPerm {α : Type*} [MeasurableSpace α]
    (D : Measure α) [IsProbabilityMeasure D] {w n m : ℕ} (hmw : m * w ≤ n)
    (p : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun (S : Fin n → α) (k : Fin m) (j : Fin w) ↦ S (p (blockEmb hmw k j)))
      (Measure.pi fun _ : Fin n ↦ D)
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin w ↦ D) := by
  let e := (blockSigmaEmb hmw).trans p.toEmbedding
  have h1 := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ D) e
  have h2 := TauCeti.measurePreserving_piCurry (fun (_ : Fin m) (_ : Fin w) ↦ D)
  exact h2.comp h1

/-- **Without-replacement disjoint-block convex comparison**: for `S ~ D^n`, `1 ≤ m` with
`m * w ≤ n`, any measurable `ψ : (Fin w → α) → ℝ` in `L¹(D^w)`, and any convex function
`f : ℝ → ℝ` on `Set.univ` such that `U ↦ f (m⁻¹ * ∑ k, ψ (U k))` is `D^{mw}`-integrable,
`∫ S, f (withoutReplacementAvg ψ S) ∂D^n ≤ ∫ U, f (m⁻¹ * ∑ k, ψ (U k)) ∂(D^w)^m`. -/
theorem withoutReplacement_convex_le_iid_blocks {α : Type*} [MeasurableSpace α]
    {D : Measure α} [IsProbabilityMeasure D] {w n m : ℕ} (hm : 1 ≤ m) (hmw : m * w ≤ n)
    {ψ : (Fin w → α) → ℝ} (hψ_meas : Measurable ψ)
    (hψ_int : Integrable ψ (Measure.pi fun _ : Fin w ↦ D))
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf_int : Integrable (fun U : Fin m → Fin w → α ↦
        f ((m : ℝ)⁻¹ * ∑ k : Fin m, ψ (U k)))
        (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin w ↦ D)) :
    ∫ S, f (withoutReplacementAvg ψ S) ∂Measure.pi (fun _ : Fin n ↦ D) ≤
      ∫ U : Fin m → Fin w → α, f ((m : ℝ)⁻¹ * ∑ k : Fin m, ψ (U k))
        ∂Measure.pi (fun _ : Fin m ↦ Measure.pi fun _ : Fin w ↦ D) := by
  let μn := Measure.pi (fun _ : Fin n ↦ D)
  let μw := Measure.pi (fun _ : Fin w ↦ D)
  let μmw := Measure.pi (fun _ : Fin m ↦ μw)
  let blockAvg : Equiv.Perm (Fin n) → (Fin n → α) → ℝ := fun p S ↦
    (m : ℝ)⁻¹ * ∑ k : Fin m, ψ (fun j ↦ S (p (blockEmb hmw k j)))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hfac_pos : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have havg_eq : ∀ S : Fin n → α, withoutReplacementAvg ψ S =
      (Nat.factorial n : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n), blockAvg p S :=
    fun S ↦ by
      have hterm : ∀ k : Fin m, (Nat.factorial n : ℝ)⁻¹ *
          ∑ p : Equiv.Perm (Fin n), ψ (fun j ↦ S (p (blockEmb hmw k j))) =
          withoutReplacementAvg ψ S := fun k ↦
        sum_perm_eq_sum_embedding (blockEmb hmw k) (fun e ↦ ψ (fun j ↦ S (e j)))
      calc
        withoutReplacementAvg ψ S
            = (m : ℝ)⁻¹ * ∑ _k : Fin m, withoutReplacementAvg ψ S := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hm_pos.ne']
        _ = (m : ℝ)⁻¹ * ∑ k : Fin m, (Nat.factorial n : ℝ)⁻¹ *
              ∑ p : Equiv.Perm (Fin n), ψ (fun j ↦ S (p (blockEmb hmw k j))) := by
              congr 1; exact Finset.sum_congr rfl fun k _ ↦ (hterm k).symm
        _ = (Nat.factorial n : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n), blockAvg p S := by
              simp_rw [blockAvg, ← Finset.mul_sum]; rw [Finset.sum_comm]; ring_nf
  have hpt : ∀ S : Fin n → α, f (withoutReplacementAvg ψ S) ≤
      (Nat.factorial n : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n), f (blockAvg p S) := fun S ↦ by
    rw [havg_eq S]
    have hj := hf.map_sum_le (t := Finset.univ) (w := fun _ ↦ (Nat.factorial n : ℝ)⁻¹)
      (p := fun p ↦ blockAvg p S) (fun _ _ ↦ inv_nonneg.mpr hfac_pos.le)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        mul_inv_cancel₀ hfac_pos.ne'])
      (fun _ _ ↦ Set.mem_univ _)
    simpa only [smul_eq_mul, ← Finset.mul_sum] using hj
  have hmp_p : ∀ p : Equiv.Perm (Fin n),
      MeasurePreserving (fun S : Fin n → α ↦ fun k j ↦ S (p (blockEmb hmw k j))) μn μmw :=
    fun p ↦ measurePreserving_blockPerm D hmw p
  have hf_int_p : ∀ p : Equiv.Perm (Fin n), Integrable (fun S ↦ f (blockAvg p S)) μn := fun p ↦
    (hmp_p p).integrable_comp_of_integrable hf_int
  have hf_cont : Continuous f := hf.locallyLipschitz.continuous
  have hf_lhs_meas : AEStronglyMeasurable (fun S ↦ f (withoutReplacementAvg ψ S)) μn :=
    (hf_cont.measurable.comp (measurable_withoutReplacementAvg hψ_meas)).aestronglyMeasurable
  have havg_int : Integrable (withoutReplacementAvg (n := n) ψ) μn := by
    unfold withoutReplacementAvg
    refine Integrable.const_mul (integrable_finsetSum Finset.univ fun e _ ↦ ?_) _
    have hmp_e := TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ D) e
    exact hmp_e.integrable_comp_of_integrable hψ_int
  obtain ⟨a, ha⟩ := convexOn_univ_exists_affine_le hf
  have hlow_int : Integrable (fun S ↦ f 0 + a * withoutReplacementAvg ψ S) μn :=
    (integrable_const (f 0)).add (havg_int.const_mul a)
  have hupp_int : Integrable
      (fun S ↦ (Nat.factorial n : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n), f (blockAvg p S)) μn :=
    (integrable_finsetSum Finset.univ fun p _ ↦ hf_int_p p).const_mul _
  have hf_lhs_int : Integrable (fun S ↦ f (withoutReplacementAvg ψ S)) μn := by
    have hdiff_int : Integrable
        (fun S ↦ f (withoutReplacementAvg ψ S) - (f 0 + a * withoutReplacementAvg ψ S)) μn := by
      refine Integrable.mono (hupp_int.sub hlow_int)
        (hf_lhs_meas.sub hlow_int.aestronglyMeasurable) (Eventually.of_forall fun S ↦ ?_)
      have h1 : 0 ≤ f (withoutReplacementAvg ψ S) - (f 0 + a * withoutReplacementAvg ψ S) :=
        sub_nonneg.mpr (ha (withoutReplacementAvg ψ S))
      have h2 : f (withoutReplacementAvg ψ S) - (f 0 + a * withoutReplacementAvg ψ S) ≤
          (Nat.factorial n : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n), f (blockAvg p S) -
            (f 0 + a * withoutReplacementAvg ψ S) := sub_le_sub_right (hpt S) _
      dsimp only [Pi.sub_apply]
      rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg (h1.trans h2)]
      exact h2
    have heq : (fun S : Fin n → α ↦ f (withoutReplacementAvg ψ S)) =
        fun S : Fin n → α ↦
          (f (withoutReplacementAvg ψ S) - (f 0 + a * withoutReplacementAvg ψ S)) +
            (f 0 + a * withoutReplacementAvg ψ S) := by ext S; ring
    rw [heq]; exact hdiff_int.add hlow_int
  have hint_le := integral_mono hf_lhs_int hupp_int hpt
  rw [integral_const_mul, integral_finsetSum Finset.univ fun p _ ↦ hf_int_p p] at hint_le
  have hterm_eq : ∀ p : Equiv.Perm (Fin n), ∫ S, f (blockAvg p S) ∂μn =
      ∫ U : Fin m → Fin w → α, f ((m : ℝ)⁻¹ * ∑ k : Fin m, ψ (U k)) ∂μmw := fun p ↦ by
    have hmp := hmp_p p
    change ∫ S, (fun U : Fin m → Fin w → α ↦ f ((m : ℝ)⁻¹ * ∑ k : Fin m, ψ (U k)))
      ((fun S k j ↦ S (p (blockEmb hmw k j))) S) ∂μn = _
    rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
      (hmp.map_eq.symm ▸ hf_int.aestronglyMeasurable)]
  simp_rw [hterm_eq, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hfac_pos.ne', one_mul] at hint_le
  exact hint_le

private lemma withoutReplacement_bernstein_one_sided {α : Type*} [MeasurableSpace α]
    {D : Measure α} [IsProbabilityMeasure D] {w n m : ℕ} (hm : 1 ≤ m) (hmw : m * w ≤ n)
    {ψ : (Fin w → α) → ℝ} (hψ_meas : Measurable ψ)
    (hψ_mean : ∫ u, ψ u ∂Measure.pi (fun _ : Fin w ↦ D) = 0)
    (hψ_bd : ∀ᵐ u ∂Measure.pi (fun _ : Fin w ↦ D), |ψ u| ≤ 1)
    {Δ : ℝ} (hΔ : 0 < Δ) (hσ : 0 < ∫ u, ψ u ^ 2 ∂Measure.pi (fun _ : Fin w ↦ D)) :
    (Measure.pi (fun _ : Fin n ↦ D)).real {S | Δ ≤ withoutReplacementAvg ψ S} ≤
      Real.exp (-(m : ℝ) * Δ ^ 2 /
        (2 * (∫ u, ψ u ^ 2 ∂Measure.pi (fun _ : Fin w ↦ D) + Δ / 3))) := by
  let μn := Measure.pi (fun _ : Fin n ↦ D)
  let μw := Measure.pi (fun _ : Fin w ↦ D)
  let μmw := Measure.pi (fun _ : Fin m ↦ μw)
  let σ2 : ℝ := ∫ u, ψ u ^ 2 ∂μw
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hD : 0 < σ2 + Δ / 3 := by positivity
  let s : ℝ := Δ / (σ2 + Δ / 3)
  let t : ℝ := (m : ℝ) * s
  have hs_nn : 0 ≤ s := by positivity
  have ht_nn : 0 ≤ t := by positivity
  have hs_lt : s * 1 < 3 := by
    rw [mul_one, div_lt_iff₀ hD]; change Δ < 3 * (σ2 + Δ / 3); linarith
  have hψ_bd_norm : ∀ᵐ u ∂μw, ‖ψ u‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hψ_bd
  have hψ_Lp2 : MemLp ψ 2 μw := MemLp.of_bound hψ_meas.aestronglyMeasurable 1 hψ_bd_norm
  have hψ_int : Integrable ψ μw := hψ_Lp2.integrable one_le_two
  have hψ_le1 : ∀ᵐ u ∂μw, ψ u ≤ 1 := by
    filter_upwards [hψ_bd] with u hu using (le_abs_self _).trans hu
  have hmgf_block : mgf ψ μw s ≤ Real.exp (σ2 * s ^ 2 / (2 * (1 - s * 1 / 3))) :=
    hψ_Lp2.mgf_le_exp_of_ae_le hψ_mean hψ_le1 hs_nn hs_lt
  have hU_bd : ∀ᵐ U ∂μmw, |(m : ℝ)⁻¹ * ∑ k : Fin m, ψ (U k)| ≤ 1 := by
    have hall : ∀ᵐ U ∂μmw, ∀ k : Fin m, |ψ (U k)| ≤ 1 :=
      (Filter.eventually_all).2 fun k ↦
        (measurePreserving_eval (fun _ : Fin m ↦ μw) k).quasiMeasurePreserving.ae hψ_bd
    filter_upwards [hall] with U hU
    calc
      |(m : ℝ)⁻¹ * ∑ k : Fin m, ψ (U k)|
          = (m : ℝ)⁻¹ * |∑ k : Fin m, ψ (U k)| := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
      _ ≤ (m : ℝ)⁻¹ * ∑ k : Fin m, |ψ (U k)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hm_pos.le)
      _ ≤ (m : ℝ)⁻¹ * ∑ _k : Fin m, (1 : ℝ) := by gcongr; exact hU _
      _ = 1 := by simp [hm_pos.ne']
  have hU_int : Integrable (fun U : Fin m → Fin w → α ↦
      Real.exp (t * ((m : ℝ)⁻¹ * ∑ k : Fin m, ψ (U k)))) μmw := by
    refine Integrable.of_bound ?_ (Real.exp t) ?_
    · refine (Real.continuous_exp.measurable.comp (measurable_const.mul ?_)).aestronglyMeasurable
      exact measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦
        hψ_meas.comp (measurable_pi_apply k))
    · filter_upwards [hU_bd] with U hU
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (le_abs_self _ |>.trans hU) ht_nn)
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ Real.exp (t * x)) :=
    (convexOn_exp.comp_affineMap (t • ContinuousLinearMap.id ℝ ℝ).toAffineMap)
  have hjensen := withoutReplacement_convex_le_iid_blocks hm hmw hψ_meas hψ_int hconv hU_int
  have he_bd : ∀ e : Fin w ↪ Fin n, ∀ᵐ S ∂μn, |ψ (fun j ↦ S (e j))| ≤ 1 := fun e ↦
    (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ D) e).quasiMeasurePreserving.ae
      hψ_bd
  have hS_bd : ∀ᵐ S ∂μn, withoutReplacementAvg ψ S ≤ 1 := by
    have hall : ∀ᵐ S ∂μn, ∀ e : Fin w ↪ Fin n, |ψ (fun j ↦ S (e j))| ≤ 1 :=
      (Filter.eventually_all).2 he_bd
    have : Nonempty (Fin w ↪ Fin n) := ⟨blockEmb hmw ⟨0, hm⟩⟩
    have hE_pos : (0 : ℝ) < Fintype.card (Fin w ↪ Fin n) := Nat.cast_pos.mpr Fintype.card_pos
    filter_upwards [hall] with S hS
    calc
      withoutReplacementAvg ψ S
          ≤ |withoutReplacementAvg ψ S| := le_abs_self _
      _ ≤ (Fintype.card (Fin w ↪ Fin n) : ℝ)⁻¹ * ∑ e : Fin w ↪ Fin n, |ψ (fun j ↦ S (e j))| := by
            rw [withoutReplacementAvg_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hE_pos.le)]
            exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
              (inv_nonneg.mpr hE_pos.le)
      _ ≤ (Fintype.card (Fin w ↪ Fin n) : ℝ)⁻¹ * ∑ _e : Fin w ↪ Fin n, (1 : ℝ) := by
            gcongr; exact hS _
      _ = 1 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
              inv_mul_cancel₀ hE_pos.ne']
  have hS_exp_int : Integrable (fun S ↦ Real.exp (t * withoutReplacementAvg ψ S)) μn :=
    integrable_exp_mul_of_le t 1 ht_nn (measurable_withoutReplacementAvg hψ_meas).aemeasurable
      hS_bd
  have hU_mgf : ∫ U : Fin m → Fin w → α,
      Real.exp (t * ((m : ℝ)⁻¹ * ∑ k : Fin m, ψ (U k))) ∂μmw =
      ∏ _k : Fin m, mgf ψ μw s := by
    have heq : (fun U : Fin m → Fin w → α ↦
        Real.exp (t * ((m : ℝ)⁻¹ * ∑ k : Fin m, ψ (U k)))) =
        fun U ↦ Real.exp (s * ∑ k : Fin m, ψ (U k)) := by
      ext U
      rw [show t * ((m : ℝ)⁻¹ * ∑ k : Fin m, ψ (U k)) =
          ((m : ℝ) * (m : ℝ)⁻¹) * (s * ∑ k : Fin m, ψ (U k)) by dsimp only [t]; ring,
        mul_inv_cancel₀ hm_pos.ne', one_mul]
    rw [heq]
    simpa [mgf, Finset.mul_sum] using TauCeti.mgf_sum_pi (μ := fun _ : Fin m ↦ μw)
      (fun _ : Fin m ↦ ψ) s
  have hmarkov := measure_ge_le_exp_mul_mgf Δ ht_nn hS_exp_int
  have hprod_le : ∏ _k : Fin m, mgf ψ μw s ≤
      Real.exp ((m : ℝ) * (σ2 * s ^ 2 / (2 * (1 - s * 1 / 3)))) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (pow_le_pow_left₀ mgf_nonneg hmgf_block m).trans_eq (by rw [← Real.exp_nat_mul])
  have halg : -t * Δ + (m : ℝ) * (σ2 * s ^ 2 / (2 * (1 - s * 1 / 3))) =
      -(m : ℝ) * Δ ^ 2 / (2 * (σ2 + Δ / 3)) := by
    have h3 : 0 < σ2 * 3 + Δ := by positivity
    have h1s : 1 - s * 1 / 3 = σ2 / (σ2 + Δ / 3) := by
      dsimp only [s]; field_simp [hD.ne', h3.ne']; ring
    rw [h1s]
    dsimp only [t, s]
    field_simp [hD.ne', hσ.ne', h3.ne']
    rw [div_self hσ.ne']
    ring
  calc
    μn.real {S | Δ ≤ withoutReplacementAvg ψ S}
        ≤ Real.exp (-t * Δ) * mgf (withoutReplacementAvg ψ) μn t := hmarkov
    _ ≤ Real.exp (-t * Δ) *
          Real.exp ((m : ℝ) * (σ2 * s ^ 2 / (2 * (1 - s * 1 / 3)))) := by
          gcongr
          exact hjensen.trans (hU_mgf.le.trans hprod_le)
    _ = Real.exp (-(m : ℝ) * Δ ^ 2 / (2 * (σ2 + Δ / 3))) := by
          rw [← Real.exp_add, halg]

/-- Degenerate zero-variance companion to `withoutReplacement_centered_bernstein_tail`: if
`∫ u, ψ u ^ 2 ∂D^w = 0` (`ψ ∈ L^2(D^w)`) and `0 < Δ`, then
`P(|withoutReplacementAvg ψ S| ≥ Δ) = 0`. -/
theorem withoutReplacement_centered_bernstein_tail_of_var_zero {α : Type*} [MeasurableSpace α]
    {D : Measure α} [IsProbabilityMeasure D] {w n : ℕ}
    {ψ : (Fin w → α) → ℝ}
    (hψ_sq : ∫ u, ψ u ^ 2 ∂Measure.pi (fun _ : Fin w ↦ D) = 0)
    (hψ_int : MemLp ψ 2 (Measure.pi fun _ : Fin w ↦ D)) {Δ : ℝ} (hΔ : 0 < Δ) :
    (Measure.pi (fun _ : Fin n ↦ D)).real {S | Δ ≤ |withoutReplacementAvg ψ S|} = 0 := by
  let μn := Measure.pi (fun _ : Fin n ↦ D)
  let μw := Measure.pi (fun _ : Fin w ↦ D)
  have hψ_zero : ψ =ᵐ[μw] 0 := by
    have hnn : 0 ≤ᵐ[μw] fun u ↦ ψ u ^ 2 := Eventually.of_forall fun _ ↦ sq_nonneg _
    have h0 := (integral_eq_zero_iff_of_nonneg_ae hnn hψ_int.integrable_sq).1 hψ_sq
    filter_upwards [h0] with u hu
    exact sq_eq_zero_iff.mp hu
  have hS_zero : ∀ᵐ S ∂μn, withoutReplacementAvg ψ S = 0 := by
    have hall : ∀ᵐ S ∂μn, ∀ e : Fin w ↪ Fin n, ψ (fun j ↦ S (e j)) = 0 :=
      (Filter.eventually_all).2 fun e ↦
        (TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin n ↦ D)
          e).quasiMeasurePreserving.ae hψ_zero
    filter_upwards [hall] with S hS
    simp [withoutReplacementAvg_def, hS]
  rw [measureReal_eq_zero_iff]
  refine measure_mono_null (fun S (hS : Δ ≤ |withoutReplacementAvg ψ S|) ↦ ?_) (ae_iff.1 hS_zero)
  intro h0
  rw [h0, abs_zero] at hS
  linarith

/-- **Without-replacement two-sided Bernstein inequality**: for `S ~ D^n`, `1 ≤ m` with
`m * w ≤ n`, and a centered measurable `[-1, 1]`-bounded statistic `ψ : (Fin w → α) → ℝ` with
variance `σ² = ∫ u, ψ u ^ 2 ∂D^w`, for all `Δ ≥ 0`,
`P(|withoutReplacementAvg ψ S| ≥ Δ) ≤ 2 * exp (-(m : ℝ) * Δ ^ 2 / (2 * (σ² + Δ / 3)))`. -/
theorem withoutReplacement_centered_bernstein_tail {α : Type*} [MeasurableSpace α]
    {D : Measure α} [IsProbabilityMeasure D] {w n m : ℕ} (hm : 1 ≤ m) (hmw : m * w ≤ n)
    {ψ : (Fin w → α) → ℝ} (hψ_meas : Measurable ψ)
    (hψ_mean : ∫ u, ψ u ∂Measure.pi (fun _ : Fin w ↦ D) = 0)
    (hψ_bd : ∀ᵐ u ∂Measure.pi (fun _ : Fin w ↦ D), |ψ u| ≤ 1)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (Measure.pi (fun _ : Fin n ↦ D)).real {S | Δ ≤ |withoutReplacementAvg ψ S|} ≤
      2 * Real.exp (-(m : ℝ) * Δ ^ 2 /
        (2 * (∫ u, ψ u ^ 2 ∂Measure.pi (fun _ : Fin w ↦ D) + Δ / 3))) := by
  let μn := Measure.pi (fun _ : Fin n ↦ D)
  let μw := Measure.pi (fun _ : Fin w ↦ D)
  rcases hΔ.eq_or_lt with rfl | hΔ_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
      Real.exp_zero, mul_one]
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans (by norm_num)
  have hψ_bd_norm : ∀ᵐ u ∂μw, ‖ψ u‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hψ_bd
  have hψ_Lp2 : MemLp ψ 2 μw := MemLp.of_bound hψ_meas.aestronglyMeasurable 1 hψ_bd_norm
  have hσ_nn : 0 ≤ ∫ u, ψ u ^ 2 ∂μw := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hσ_nn.eq_or_lt with hσ_zero | hσ_pos
  · rw [withoutReplacement_centered_bernstein_tail_of_var_zero hσ_zero.symm hψ_Lp2 hΔ_pos]
    positivity
  have hupper := withoutReplacement_bernstein_one_sided hm hmw hψ_meas hψ_mean hψ_bd hΔ_pos hσ_pos
  have hneg_mean : ∫ u, (-ψ) u ∂μw = 0 := by
    change ∫ u, -ψ u ∂μw = 0; rw [integral_neg, hψ_mean, neg_zero]
  have hneg_bd : ∀ᵐ u ∂μw, |(-ψ) u| ≤ 1 := by simpa using hψ_bd
  have hneg_sq : ∫ u, (-ψ) u ^ 2 ∂μw = ∫ u, ψ u ^ 2 ∂μw := by simp
  have hlower := withoutReplacement_bernstein_one_sided hm hmw hψ_meas.neg hneg_mean hneg_bd
    hΔ_pos (by simpa [hneg_sq] using hσ_pos)
  rw [hneg_sq] at hlower
  have hlower' : μn.real {S | Δ ≤ -withoutReplacementAvg ψ S} ≤
      Real.exp (-(m : ℝ) * Δ ^ 2 / (2 * (∫ u, ψ u ^ 2 ∂μw + Δ / 3))) := by
    simpa only [withoutReplacementAvg_neg] using hlower
  calc
    μn.real {S | Δ ≤ |withoutReplacementAvg ψ S|}
        ≤ μn.real {S | Δ ≤ withoutReplacementAvg ψ S} +
            μn.real {S | Δ ≤ -withoutReplacementAvg ψ S} := TauCeti.measureReal_le_abs_le_add
    _ ≤ _ := (add_le_add hupper hlower').trans_eq (by ring)

/-- **Minimum-rate form of the without-replacement two-sided Bernstein inequality**:
`P(|withoutReplacementAvg ψ S| ≥ Δ) ≤ 2 * exp (-(3 * m / 8) * min Δ (Δ ^ 2 / σ²))`, using the
exact sharp comparison `2 * (σ² + Δ / 3) ≤ (8 / 3) * max σ² Δ`. -/
theorem withoutReplacement_centered_bernstein_tail_min {α : Type*} [MeasurableSpace α]
    {D : Measure α} [IsProbabilityMeasure D] {w n m : ℕ} (hm : 1 ≤ m) (hmw : m * w ≤ n)
    {ψ : (Fin w → α) → ℝ} (hψ_meas : Measurable ψ)
    (hψ_mean : ∫ u, ψ u ∂Measure.pi (fun _ : Fin w ↦ D) = 0)
    (hψ_bd : ∀ᵐ u ∂Measure.pi (fun _ : Fin w ↦ D), |ψ u| ≤ 1)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    (Measure.pi (fun _ : Fin n ↦ D)).real {S | Δ ≤ |withoutReplacementAvg ψ S|} ≤
      2 * Real.exp (-(3 * (m : ℝ) / 8) *
        min Δ (Δ ^ 2 / ∫ u, ψ u ^ 2 ∂Measure.pi (fun _ : Fin w ↦ D))) := by
  have hbase := withoutReplacement_centered_bernstein_tail hm hmw hψ_meas hψ_mean hψ_bd hΔ
  refine hbase.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
  set σ2 : ℝ := ∫ u, ψ u ^ 2 ∂Measure.pi (fun _ : Fin w ↦ D)
  have hσ2_nn : 0 ≤ σ2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rcases hσ2_nn.eq_or_lt with hσ_zero | hσ_pos
  · rw [← hσ_zero, div_zero, min_eq_right hΔ]
    have hnonpos : -(m : ℝ) * Δ ^ 2 / (2 * (0 + Δ / 3)) ≤ 0 := by
      rw [neg_mul, neg_div]; exact neg_nonpos.mpr (by positivity)
    simpa using hnonpos
  · have hrate : (3 / 8 : ℝ) * min Δ (Δ ^ 2 / σ2) ≤ Δ ^ 2 / (2 * (σ2 + Δ / 3)) := by
      have hmax_pos : 0 < max σ2 Δ := lt_max_of_lt_left hσ_pos
      have hden_le : 2 * (σ2 + Δ / 3) ≤ (8 / 3 : ℝ) * max σ2 Δ := by
        linarith [le_max_left σ2 Δ, le_max_right σ2 Δ]
      have hmin_eq : min Δ (Δ ^ 2 / σ2) = Δ ^ 2 / max σ2 Δ := by
        rcases le_total σ2 Δ with hle | hle
        · rw [max_eq_right hle]
          rcases hΔ.eq_or_lt with rfl | hΔ_pos
          · simp
          · have hle_div : Δ ≤ Δ ^ 2 / σ2 := by rw [le_div_iff₀ hσ_pos]; nlinarith
            rw [min_eq_left hle_div, sq, mul_div_cancel_right₀ _ hΔ_pos.ne']
        · rw [max_eq_left hle]
          have hdiv_le : Δ ^ 2 / σ2 ≤ Δ := by rw [div_le_iff₀ hσ_pos]; nlinarith
          exact min_eq_right hdiv_le
      rw [hmin_eq]
      calc
        (3 / 8 : ℝ) * (Δ ^ 2 / max σ2 Δ) = Δ ^ 2 / ((8 / 3 : ℝ) * max σ2 Δ) := by ring
        _ ≤ Δ ^ 2 / (2 * (σ2 + Δ / 3)) :=
            div_le_div_of_nonneg_left (sq_nonneg Δ) (by positivity) hden_le
    have hmul := mul_le_mul_of_nonneg_left hrate hm_nn
    linarith [
      show -(3 * (m : ℝ) / 8) * min Δ (Δ ^ 2 / σ2) =
        -((m : ℝ) * ((3 / 8 : ℝ) * min Δ (Δ ^ 2 / σ2))) by ring,
      show -(m : ℝ) * Δ ^ 2 / (2 * (σ2 + Δ / 3)) =
        -((m : ℝ) * (Δ ^ 2 / (2 * (σ2 + Δ / 3)))) by ring]

end WithoutReplacementBernstein

/-! ### 3. Subset-Product Multiplicative Chernoff Bounds -/

section SubsetProductChernoff

/-- **Subset-product MGF bound**: if `(X i)_{i : ι}` are a.e. measurable `[0, 1]`-valued random
variables on `(Ω, P)` satisfying `∫ ω, ∏ i ∈ G, X i ω ∂P ≤ p ^ G.card` for every `G : Finset ι`,
then for every `t ≥ 0`, `mgf (fun ω ↦ ∑ i, X i ω) P t ≤ exp (p * |ι| * (exp t - 1))`. -/
theorem mgf_sum_le_exp_of_forall_subset_prod_le {Ω ι : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_01 : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {p t : ℝ} (hG : ∀ G : Finset ι, ∫ ω, ∏ i ∈ G, X i ω ∂P ≤ p ^ G.card) (ht : 0 ≤ t) :
    mgf (fun ω ↦ ∑ i : ι, X i ω) P t ≤
      Real.exp (p * (Fintype.card ι : ℝ) * (Real.exp t - 1)) := by
  classical
  have hall : ∀ᵐ ω ∂P, ∀ i : ι, X i ω ∈ Set.Icc (0 : ℝ) 1 := (Filter.eventually_all).2 hX_01
  have hexp_nn : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
  have hpt : ∀ᵐ ω ∂P,
      Real.exp (t * ∑ i : ι, X i ω) ≤
        ∑ G : Finset ι, (Real.exp t - 1) ^ G.card * ∏ i ∈ G, X i ω := by
    filter_upwards [hall] with ω hω
    have h1 : Real.exp (t * ∑ i : ι, X i ω) = ∏ i : ι, Real.exp (t * X i ω) := by
      rw [Finset.mul_sum, Real.exp_sum]
    have hle : ∀ i : ι, Real.exp (t * X i ω) ≤ 1 + (Real.exp t - 1) * X i ω := fun i ↦ by
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
        (sub_nonneg.mpr (hω i).2) (hω i).1 (sub_add_cancel 1 (X i ω))
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
      rw [mul_comm (X i ω) t] at hconv
      linarith [hconv, show (Real.exp t - 1) * X i ω = X i ω * Real.exp t - X i ω by ring]
    have hprod_le : ∏ i : ι, Real.exp (t * X i ω) ≤ ∏ i : ι, (1 + (Real.exp t - 1) * X i ω) :=
      Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos _).le) fun i _ ↦ hle i
    have hexp_prod : ∏ i : ι, (1 + (Real.exp t - 1) * X i ω) =
        ∑ G : Finset ι, (Real.exp t - 1) ^ G.card * ∏ i ∈ G, X i ω := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, mul_comm]
    exact h1.le.trans (hprod_le.trans_eq hexp_prod)
  have hG_int : ∀ G : Finset ι,
      Integrable (fun ω ↦ (Real.exp t - 1) ^ G.card * ∏ i ∈ G, X i ω) P := fun G ↦ by
    refine Integrable.const_mul (Integrable.of_bound ?_ 1 ?_) _
    · exact (Finset.aemeasurable_fun_prod G fun i _ ↦ hX_meas i).aestronglyMeasurable
    · filter_upwards [hall] with ω hω
      rw [Real.norm_eq_abs, abs_prod]
      exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _)
        fun i _ ↦ by rw [abs_of_nonneg (hω i).1]; exact (hω i).2
  have hS_bd : ∀ᵐ ω ∂P, ∑ i : ι, X i ω ≤ (Fintype.card ι : ℝ) := by
    filter_upwards [hall] with ω hω
    calc
      ∑ i : ι, X i ω ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hω i).2
      _ = Fintype.card ι := by simp
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i : ι, X i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX_meas i
  have hsum_int : Integrable
      (fun ω ↦ ∑ G : Finset ι, (Real.exp t - 1) ^ G.card * ∏ i ∈ G, X i ω) P :=
    integrable_finsetSum Finset.univ fun G _ ↦ hG_int G
  have hmono := integral_mono_ae (integrable_exp_mul_of_le t _ ht hS_meas hS_bd) hsum_int hpt
  rw [integral_finsetSum Finset.univ fun G _ ↦ hG_int G] at hmono
  have hterm_le : ∀ G : Finset ι,
      ∫ ω, (Real.exp t - 1) ^ G.card * ∏ i ∈ G, X i ω ∂P ≤
        ((Real.exp t - 1) * p) ^ G.card := fun G ↦ by
    rw [integral_const_mul, mul_pow]
    exact mul_le_mul_of_nonneg_left (hG G) (pow_nonneg hexp_nn _)
  have hbinom : ∑ G : Finset ι, ((Real.exp t - 1) * p) ^ G.card =
      (1 + p * (Real.exp t - 1)) ^ Fintype.card ι := by
    have h1 : ∏ _i : ι, (1 + p * (Real.exp t - 1)) =
        ∑ G : Finset ι, ((Real.exp t - 1) * p) ^ G.card := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      rw [Finset.prod_const, mul_comm p _]
    rw [← h1, Finset.prod_const, Finset.card_univ]
  have h_one_add : (1 + p * (Real.exp t - 1)) ^ Fintype.card ι ≤
      Real.exp (p * (Fintype.card ι : ℝ) * (Real.exp t - 1)) := by
    rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
    · simp [Fintype.card_eq_zero]
    · have hGi := hG {i₀}
      simp only [Finset.prod_singleton, Finset.card_singleton, pow_one] at hGi
      have hi₀_nn : 0 ≤ ∫ ω, X i₀ ω ∂P := integral_nonneg_of_ae <| by
        filter_upwards [hX_01 i₀] with ω hω using hω.1
      have h0 : 0 ≤ 1 + p * (Real.exp t - 1) :=
        add_nonneg zero_le_one (mul_nonneg (hi₀_nn.trans hGi) hexp_nn)
      calc
        (1 + p * (Real.exp t - 1)) ^ Fintype.card ι
            ≤ (Real.exp (p * (Real.exp t - 1))) ^ Fintype.card ι :=
              pow_le_pow_left₀ h0 (by linarith [Real.add_one_le_exp (p * (Real.exp t - 1))]) _
        _ = Real.exp ((Fintype.card ι : ℝ) * (p * (Real.exp t - 1))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (p * (Fintype.card ι : ℝ) * (Real.exp t - 1)) := by ring_nf
  exact hmono.trans ((Finset.sum_le_sum fun G _ ↦ hterm_le G).trans (hbinom ▸ h_one_add))

/-- **Bennett-rate subset-product multiplicative Chernoff bound**:
`P.real {ω | (1 + δ) * p * |ι| ≤ ∑ i, X i ω} ≤ exp (-p * |ι| * bennettRate δ)` for `δ ≥ 0`. -/
theorem measureReal_sum_ge_le_exp_bennettRate_of_forall_subset_prod_le {Ω ι : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_01 : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {p δ : ℝ} (hG : ∀ G : Finset ι, ∫ ω, ∏ i ∈ G, X i ω ∂P ≤ p ^ G.card) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * p * (Fintype.card ι : ℝ) ≤ ∑ i : ι, X i ω} ≤
      Real.exp (-p * (Fintype.card ι : ℝ) * bennettRate δ) := by
  let t : ℝ := Real.log (1 + δ)
  have ht : 0 ≤ t := Real.log_nonneg (by linarith)
  have hexp_t : Real.exp t - 1 = δ := by dsimp only [t]; rw [Real.exp_log (by linarith)]; ring
  have hall : ∀ᵐ ω ∂P, ∀ i : ι, X i ω ∈ Set.Icc (0 : ℝ) 1 := (Filter.eventually_all).2 hX_01
  have hS_bd : ∀ᵐ ω ∂P, ∑ i : ι, X i ω ≤ (Fintype.card ι : ℝ) := by
    filter_upwards [hall] with ω hω
    calc
      ∑ i : ι, X i ω ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hω i).2
      _ = Fintype.card ι := by simp
  have hS_meas : AEMeasurable (fun ω ↦ ∑ i : ι, X i ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hX_meas i
  have hmarkov := measure_ge_le_exp_mul_mgf ((1 + δ) * p * (Fintype.card ι : ℝ)) ht
    (integrable_exp_mul_of_le t _ ht hS_meas hS_bd)
  have hmgf := mgf_sum_le_exp_of_forall_subset_prod_le hX_meas hX_01 hG ht
  rw [hexp_t] at hmgf
  calc
    P.real {ω | (1 + δ) * p * (Fintype.card ι : ℝ) ≤ ∑ i : ι, X i ω}
        ≤ Real.exp (-t * ((1 + δ) * p * (Fintype.card ι : ℝ))) *
            Real.exp (p * (Fintype.card ι : ℝ) * δ) :=
          hmarkov.trans (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le)
    _ = Real.exp (-p * (Fintype.card ι : ℝ) * bennettRate δ) := by
          rw [← Real.exp_add, bennettRate_def]; congr 1; dsimp only [t]; ring

/-- **Subset-product multiplicative Chernoff bound**: for `[0, 1]`-valued variables `(X i)_{i : ι}`
with `∀ G, ∫ ω, ∏ i ∈ G, X i ω ∂P ≤ p ^ G.card`, `0 ≤ p`, and `0 ≤ δ`,
`P.real {ω | (1 + δ) * p * |ι| ≤ ∑ i, X i ω} ≤ exp (-δ ^ 2 * p * |ι| / (2 + δ))`. -/
theorem measureReal_sum_ge_le_exp_of_forall_subset_prod_le {Ω ι : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ι → Ω → ℝ} (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hX_01 : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1)
    {p δ : ℝ} (hp : 0 ≤ p)
    (hG : ∀ G : Finset ι, ∫ ω, ∏ i ∈ G, X i ω ∂P ≤ p ^ G.card) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * p * (Fintype.card ι : ℝ) ≤ ∑ i : ι, X i ω} ≤
      Real.exp (-δ ^ 2 * p * (Fintype.card ι : ℝ) / (2 + δ)) := by
  have hbase := measureReal_sum_ge_le_exp_bennettRate_of_forall_subset_prod_le hX_meas hX_01 hG hδ
  refine hbase.trans (Real.exp_le_exp.mpr ?_)
  have hrate : δ ^ 2 / (2 + δ) ≤ bennettRate δ := by
    have h1 : δ ^ 2 / (2 + δ) ≤ δ ^ 2 / (2 * (1 + δ / 3)) :=
      div_le_div_of_nonneg_left (sq_nonneg δ) (by positivity) (by linarith)
    exact h1.trans (bernstein_rate_le_bennettRate hδ)
  have hmul := mul_le_mul_of_nonneg_left hrate (mul_nonneg hp (Nat.cast_nonneg (Fintype.card ι)))
  linarith [show -δ ^ 2 * p * (Fintype.card ι : ℝ) / (2 + δ) =
    -(p * (Fintype.card ι : ℝ) * (δ ^ 2 / (2 + δ))) by ring]

/-- Event-indicator specialization of `measureReal_sum_ge_le_exp_of_forall_subset_prod_le`:
for measurable events `(A i)_{i : ι}` satisfying `P.real (⋂ i ∈ G, A i) ≤ p ^ G.card`,
`P.real {ω | (1 + δ) * p * |ι| ≤ ∑ i, (A i).indicator 1 ω} ≤ exp (-δ ^ 2 * p * |ι| / (2 + δ))`. -/
theorem measureReal_sum_ge_le_exp_of_forall_iInter_le {Ω ι : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i))
    {p δ : ℝ} (hp : 0 ≤ p)
    (hG : ∀ G : Finset ι, P.real (⋂ i ∈ G, A i) ≤ p ^ G.card) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * p * (Fintype.card ι : ℝ) ≤
        ∑ i : ι, (A i).indicator (fun _ ↦ (1 : ℝ)) ω} ≤
      Real.exp (-δ ^ 2 * p * (Fintype.card ι : ℝ) / (2 + δ)) := by
  let X : ι → Ω → ℝ := fun i ω ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) ω
  have hX_meas : ∀ i, AEMeasurable (X i) P := fun i ↦
    (measurable_const.indicator (hA i)).aemeasurable
  have hX_01 : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ Eventually.of_forall fun ω ↦ by
    by_cases hω : ω ∈ A i <;> simp [X, hω]
  have hG_prod : ∀ G : Finset ι, ∫ ω, ∏ i ∈ G, X i ω ∂P ≤ p ^ G.card := fun G ↦ by
    have hprod : (fun ω ↦ ∏ i ∈ G, X i ω) =
        (⋂ i ∈ G, A i).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hω : ω ∈ ⋂ i ∈ G, A i
      · have hi : ∀ i ∈ G, ω ∈ A i := by simpa using hω
        rw [Set.indicator_of_mem hω]
        exact Finset.prod_eq_one fun i hig ↦ Set.indicator_of_mem (hi i hig) _
      · have ⟨i₀, hi₀, hni₀⟩ : ∃ i ∈ G, ω ∉ A i := by simpa using hω
        rw [Set.indicator_of_notMem hω]
        exact Finset.prod_eq_zero hi₀ (Set.indicator_of_notMem hni₀ _)
    have hmeas : MeasurableSet (⋂ i ∈ G, A i) := MeasurableSet.biInter G.countable_toSet
      fun i _ ↦ hA i
    rw [hprod, integral_indicator_const _ hmeas, smul_eq_mul, mul_one]
    exact hG G
  exact measureReal_sum_ge_le_exp_of_forall_subset_prod_le hX_meas hX_01 hp hG_prod hδ

/-- Cardinality form of `measureReal_sum_ge_le_exp_of_forall_iInter_le` for decidable measurable
events `(A i)_{i : ι}`. -/
theorem measureReal_card_ge_le_exp_of_forall_iInter_le {Ω ι : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) [∀ i ω, Decidable (ω ∈ A i)]
    {p δ : ℝ} (hp : 0 ≤ p)
    (hG : ∀ G : Finset ι, P.real (⋂ i ∈ G, A i) ≤ p ^ G.card) (hδ : 0 ≤ δ) :
    P.real {ω | (1 + δ) * p * (Fintype.card ι : ℝ) ≤
        ((Finset.univ.filter fun i : ι ↦ ω ∈ A i).card : ℝ)} ≤
      Real.exp (-δ ^ 2 * p * (Fintype.card ι : ℝ) / (2 + δ)) := by
  have heq : ∀ ω, ((Finset.univ.filter fun i : ι ↦ ω ∈ A i).card : ℝ) =
      ∑ i : ι, (A i).indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hω : ω ∈ A i <;> simp [hω]
  simpa only [heq] using measureReal_sum_ge_le_exp_of_forall_iInter_le hA hp hG hδ

end SubsetProductChernoff

/-! ### 4. Concrete `[Nontrivial]` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma uniformOn_bool_integral (g : Bool → ℝ) :
    ∫ b, g b ∂(uniformOn (Set.univ : Set Bool)) = (g true + g false) / 2 := by
  rw [show (Set.univ : Set Bool) = ((Finset.univ : Finset Bool) : Set Bool)
      from Finset.coe_univ.symm,
    integral_uniformOn_finset, Fintype.sum_bool, Finset.card_univ, Fintype.card_bool]
  norm_num

private lemma uniformOn_bool_singleton (b : Bool) :
    (uniformOn (Set.univ : Set Bool)) {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [show (Set.univ : Set Bool) = ((Finset.univ : Finset Bool) : Set Bool)
      from Finset.coe_univ.symm]
  simpa using uniformOn_apply_finset (s := (Finset.univ : Finset Bool)) (t := ({b} : Finset Bool))

/-- Non-vacuity and sharpness witness for `variance_looSubsetMean_le`: equality is attained on
`Fin 2` (`w = 1`, `f {i} = ±1`), and strict inequality with strictly positive variance is attained
on `Fin 4` (`w = 2`, indicator of `{0, 1} ⊆ T`). -/
theorem exists_looSubsetMean_eq_and_strict_lt :
    (∃ f : Finset (Fin 2) → ℝ, 0 < subsetVar 2 1 f ∧
      (2 : ℝ)⁻¹ * ∑ i : Fin 2, (looSubsetMean 2 1 f i - subsetMean 2 1 f) ^ 2 =
        (1 : ℝ) / (((2 : ℝ) - 1) * ((2 : ℝ) - 1)) * subsetVar 2 1 f) ∧
    (∃ g : Finset (Fin 4) → ℝ, 0 < subsetVar 4 2 g ∧
      (4 : ℝ)⁻¹ * ∑ i : Fin 4, (looSubsetMean 4 2 g i - subsetMean 4 2 g) ^ 2 <
        (2 : ℝ) / (((4 : ℝ) - 1) * ((4 : ℝ) - 2)) * subsetVar 4 2 g) := by
  classical
  constructor
  · let f : Finset (Fin 2) → ℝ := fun T ↦ if (0 : Fin 2) ∈ T then 1 else -1
    have hsum1 : ∑ T ∈ (Finset.univ : Finset (Fin 2)).powersetCard 1, f T = 0 := by
      rw [Finset.powersetCard_one, Finset.sum_map, Fin.sum_univ_two]; simp [f]
    have hm : subsetMean 2 1 f = 0 := by simp [subsetMean_def, hsum1]
    have hv : subsetVar 2 1 f = 1 := by
      rw [subsetVar_def, hm, Finset.powersetCard_one, Finset.sum_map, Fin.sum_univ_two]; simp [f]
    have hloo0 : looSubsetMean 2 1 f 0 = -1 := by
      rw [looSubsetMean_def, show ((Finset.univ : Finset (Fin 2)).erase 0).powersetCard 1 = {{1}}
          by decide]
      simp [f]
    have hloo1 : looSubsetMean 2 1 f 1 = 1 := by
      rw [looSubsetMean_def, show ((Finset.univ : Finset (Fin 2)).erase 1).powersetCard 1 = {{0}}
          by decide]
      simp [f]
    refine ⟨f, by rw [hv]; norm_num, ?_⟩
    rw [Fin.sum_univ_two, hloo0, hloo1, hm, hv]; norm_num
  · let g : Finset (Fin 4) → ℝ := fun T ↦ if (0 : Fin 4) ∈ T ∧ (1 : Fin 4) ∈ T then 1 else 0
    let P : Finset (Finset (Fin 4)) := (Finset.univ : Finset (Fin 4)).powersetCard 2
    let T0 : Finset (Fin 4) := {0, 1}
    have hT0 : T0 ∈ P := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by decide⟩
    have hcardP : P.card = 6 := by rw [Finset.card_powersetCard, Finset.card_fin]; decide
    have hg_other : ∀ T ∈ P.erase T0, g T = 0 := fun T hT ↦ by
      have hne := (Finset.mem_erase.mp hT).1
      have hc := (Finset.mem_powersetCard.mp (Finset.mem_erase.mp hT).2).2
      by_contra hg0
      have hsub : T0 ⊆ T := by
        intro x hx
        simp only [T0, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> simp_all [g]
      exact hne (Finset.eq_of_subset_of_card_le hsub (by simp [T0, hc])).symm
    have hm : subsetMean 4 2 g = 1 / 6 := by
      rw [subsetMean_def, ← Finset.add_sum_erase P g hT0,
        Finset.sum_eq_zero (fun T hT ↦ hg_other T hT)]
      norm_num [g, T0, Nat.choose]
    have hv : subsetVar 4 2 g = 5 / 36 := by
      rw [subsetVar_def, hm, ← Finset.add_sum_erase P (fun T ↦ (g T - 1 / 6) ^ 2) hT0,
        Finset.sum_congr rfl (fun T hT ↦ by rw [hg_other T hT]), Finset.sum_const,
        Finset.card_erase_of_mem hT0, hcardP]
      norm_num [g, T0, Nat.choose]
    have hloo01 : ∀ i ∈ ({0, 1} : Finset (Fin 4)), looSubsetMean 4 2 g i = 0 := fun i hi ↦ by
      rw [looSubsetMean_def, Finset.sum_eq_zero (fun T hT ↦ ?_), zero_div]
      have hsub := (Finset.mem_powersetCard.mp hT).1
      have hni : i ∉ T := fun him ↦ (Finset.mem_erase.mp (hsub him)).1 rfl
      rcases Finset.mem_insert.mp hi with rfl | hi1
      · simp [g, hni]
      · rw [Finset.mem_singleton.mp hi1] at hni; simp [g, hni]
    have hloo23 : ∀ i ∈ ({2, 3} : Finset (Fin 4)), looSubsetMean 4 2 g i = 1 / 3 := fun i hi ↦ by
      let Pi := ((Finset.univ : Finset (Fin 4)).erase i).powersetCard 2
      have hT0i : T0 ∈ Pi := Finset.mem_powersetCard.mpr ⟨fun x hx ↦
        Finset.mem_erase.mpr ⟨by fin_cases i <;> fin_cases x <;> simp_all [T0], Finset.mem_univ _⟩,
        by decide⟩
      have hsum : ∑ T ∈ Pi, g T = 1 := by
        rw [← Finset.add_sum_erase Pi g hT0i, Finset.sum_eq_zero fun T hT ↦ ?_]
        · simp [g, T0]
        · have hTP : T ∈ P := Finset.mem_powersetCard.mpr
            ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp (Finset.mem_erase.mp hT).2).2⟩
          exact hg_other T (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hT).1, hTP⟩)
      rw [looSubsetMean_def, hsum]; norm_num
    refine ⟨g, by rw [hv]; norm_num, ?_⟩
    rw [Fin.sum_univ_four, hloo01 0 (by simp), hloo01 1 (by simp),
      hloo23 2 (by simp), hloo23 3 (by simp), hm, hv]
    norm_num

/-- Non-vacuity witness for `withoutReplacement_centered_bernstein_tail` on the nontrivial carrier
`Bool`: for `w = 1`, `m = n = 2`, `ψ ![b] = ±1`, and `Δ = 1`, one has `σ² = 1` and
`P(|withoutReplacementAvg ψ S| ≥ 1) = 1 / 2 ≤ 2 * exp (-3 / 4)`. -/
theorem exists_withoutReplacement_bernstein_witness :
    let D : Measure Bool := uniformOn (Set.univ : Set Bool)
    let ψ : (Fin 1 → Bool) → ℝ := fun u ↦ if u 0 then 1 else -1
    Nontrivial Bool ∧ IsProbabilityMeasure D ∧
      ∫ u, ψ u ∂Measure.pi (fun _ : Fin 1 ↦ D) = 0 ∧
      ∫ u, ψ u ^ 2 ∂Measure.pi (fun _ : Fin 1 ↦ D) = 1 ∧
      (Measure.pi (fun _ : Fin 2 ↦ D)).real {S | 1 ≤ |withoutReplacementAvg ψ S|} = 1 / 2 ∧
      (Measure.pi (fun _ : Fin 2 ↦ D)).real {S | 1 ≤ |withoutReplacementAvg ψ S|} ≤
        2 * Real.exp (-(2 : ℝ) * 1 ^ 2 / (2 * (1 + 1 / 3))) := by
  let D : Measure Bool := uniformOn (Set.univ : Set Bool)
  let ψ : (Fin 1 → Bool) → ℝ := fun u ↦ if u 0 then 1 else -1
  have : IsProbabilityMeasure D := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hmp1 := measurePreserving_eval (fun _ : Fin 1 ↦ D) 0
  have hmean : ∫ u, ψ u ∂Measure.pi (fun _ : Fin 1 ↦ D) = 0 := by
    let g : Bool → ℝ := fun b ↦ if b then 1 else -1
    have him : ∫ b, g b ∂Measure.map (Function.eval 0) (Measure.pi fun _ : Fin 1 ↦ D) =
        ∫ u, g (Function.eval 0 u) ∂Measure.pi (fun _ : Fin 1 ↦ D) :=
      integral_map hmp1.measurable.aemeasurable
        (by rw [hmp1.map_eq]; exact Measurable.of_discrete.aestronglyMeasurable)
    rw [hmp1.map_eq] at him
    change ∫ u, g (Function.eval 0 u) ∂Measure.pi (fun _ : Fin 1 ↦ D) = 0
    rw [← him, uniformOn_bool_integral]
    norm_num [g]
  have hsq : ∫ u, ψ u ^ 2 ∂Measure.pi (fun _ : Fin 1 ↦ D) = 1 := by
    let g2 : Bool → ℝ := fun b ↦ (if b then (1 : ℝ) else -1) ^ 2
    have him : ∫ b, g2 b ∂Measure.map (Function.eval 0) (Measure.pi fun _ : Fin 1 ↦ D) =
        ∫ u, g2 (Function.eval 0 u) ∂Measure.pi (fun _ : Fin 1 ↦ D) :=
      integral_map hmp1.measurable.aemeasurable
        (by rw [hmp1.map_eq]; exact Measurable.of_discrete.aestronglyMeasurable)
    rw [hmp1.map_eq] at him
    change ∫ u, g2 (Function.eval 0 u) ∂Measure.pi (fun _ : Fin 1 ↦ D) = 1
    rw [← him, uniformOn_bool_integral]
    norm_num [g2]
  have havg : ∀ S : Fin 2 → Bool,
      withoutReplacementAvg ψ S = ((if S 0 then (1 : ℝ) else -1) + (if S 1 then 1 else -1)) / 2 :=
    fun S ↦ by
      let eqv : (Fin 1 ↪ Fin 2) ≃ Fin 2 :=
        { toFun := fun e ↦ e 0
          invFun := fun k ↦ ⟨fun _ ↦ k, fun a b _ ↦ Subsingleton.elim a b⟩
          left_inv := fun e ↦ by ext j; rw [Subsingleton.elim j 0]; rfl
          right_inv := fun _ ↦ rfl }
      have hsum : ∑ e : Fin 1 ↪ Fin 2, ψ (fun j ↦ S (e j)) =
          ∑ k : Fin 2, (if S k then (1 : ℝ) else -1) := by
        refine Fintype.sum_equiv eqv _ _ fun e ↦ ?_
        have hfn : (fun j : Fin 1 ↦ S (e j)) = fun _ ↦ S (e 0) := by
          ext j; rw [Subsingleton.elim j 0]
        simp [ψ, hfn, eqv]
      rw [withoutReplacementAvg_def, Fintype.card_congr eqv, Fintype.card_fin, hsum,
        Fin.sum_univ_two]
      ring
  have hset : {S : Fin 2 → Bool | 1 ≤ |withoutReplacementAvg ψ S|} =
      ({fun _ ↦ true, fun _ ↦ false} : Set (Fin 2 → Bool)) := by
    ext S
    simp only [Set.mem_ofPred_eq, havg, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases h0 : S 0 <;> rcases h1 : S 1
      · right; ext i; fin_cases i <;> simp [h0, h1]
      · simp [h0, h1] at h; norm_num at h
      · simp [h0, h1] at h; norm_num at h
      · left; ext i; fin_cases i <;> simp [h0, h1]
    · rintro (rfl | rfl) <;> norm_num
  have hsing : ∀ S₀ : Fin 2 → Bool,
      (Measure.pi (fun _ : Fin 2 ↦ D)).real {S₀} = 1 / 4 := fun S₀ ↦ by
    rw [measureReal_def, show ({S₀} : Set (Fin 2 → Bool)) = Set.univ.pi (fun i ↦ {S₀ i}) by
      ext S; simp [funext_iff], Measure.pi_pi]
    simp only [D, uniformOn_bool_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hprob : (Measure.pi (fun _ : Fin 2 ↦ D)).real {S | 1 ≤ |withoutReplacementAvg ψ S|} =
      1 / 2 := by
    rw [hset, ← Set.singleton_union, measureReal_def,
      measure_union (by simp [funext_iff]) (MeasurableSet.singleton _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
      ← measureReal_def, hsing, hsing]
    norm_num
  have htail := withoutReplacement_centered_bernstein_tail (D := D) (w := 1) (n := 2) (m := 2)
    (by decide) (by decide) Measurable.of_discrete hmean
    (Eventually.of_forall fun u ↦ by by_cases h : u 0 <;> simp [ψ, h]) zero_le_one
  rw [hsq] at htail
  exact ⟨inferInstance, inferInstance, hmean, hsq, hprob, htail⟩

/-- Non-vacuity witness for the subset-product multiplicative Chernoff bound on `Fin 2 → Bool`:
independent fair Boolean indicators (`p = 1 / 2, δ = 1`) satisfy `P(X₀ + X₁ ≥ 2) = 1 / 4 ≤
exp (-1 / 3)`. -/
theorem exists_subset_prod_chernoff_witness :
    let P : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ uniformOn (Set.univ : Set Bool))
    let X : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ if ω i then 1 else 0
    Nontrivial (Fin 2 → Bool) ∧ IsProbabilityMeasure P ∧
      (∀ G : Finset (Fin 2), ∫ ω, ∏ i ∈ G, X i ω ∂P ≤ (1 / 2 : ℝ) ^ G.card) ∧
      P.real {ω | (1 + 1) * (1 / 2 : ℝ) * 2 ≤ ∑ i : Fin 2, X i ω} = 1 / 4 ∧
      P.real {ω | (1 + 1) * (1 / 2 : ℝ) * 2 ≤ ∑ i : Fin 2, X i ω} ≤
        Real.exp (-1 ^ 2 * (1 / 2 : ℝ) * 2 / (2 + 1)) := by
  let D : Measure Bool := uniformOn (Set.univ : Set Bool)
  let P : Measure (Fin 2 → Bool) := Measure.pi (fun _ : Fin 2 ↦ D)
  let X : Fin 2 → (Fin 2 → Bool) → ℝ := fun i ω ↦ if ω i then 1 else 0
  have : IsProbabilityMeasure D := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hG : ∀ G : Finset (Fin 2), ∫ ω, ∏ i ∈ G, X i ω ∂P ≤ (1 / 2 : ℝ) ^ G.card := fun G ↦ by
    have hprod : (fun ω : Fin 2 → Bool ↦ ∏ i ∈ G, X i ω) =
        fun ω ↦ ∏ i : Fin 2, (if i ∈ G then X i ω else 1) := by
      ext ω; rw [← Finset.prod_filter]; congr 1; ext i; simp
    rw [hprod]
    have hint := integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 ↦ D)
      (fun i (b : Bool) ↦ if i ∈ G then (if b then (1 : ℝ) else 0) else 1)
    change ∫ ω, ∏ i : Fin 2, (if i ∈ G then X i ω else 1) ∂P ≤ _
    rw [hint]
    have hfac : ∀ i : Fin 2,
        ∫ b, (if i ∈ G then (if b then (1 : ℝ) else 0) else 1) ∂D =
          if i ∈ G then (1 / 2 : ℝ) else 1 := fun i ↦ by
      by_cases hi : i ∈ G
      · simp only [hi, ↓reduceIte]
        change ∫ b, (if b then (1 : ℝ) else 0) ∂(uniformOn (Set.univ : Set Bool)) = 1 / 2
        rw [uniformOn_bool_integral]; norm_num
      · simp only [hi, ↓reduceIte]
        rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    simp_rw [hfac, ← Finset.prod_filter]
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ i ∈ G) = G := by ext i; simp
    rw [hfilt, Finset.prod_const]
  have hset : {ω : Fin 2 → Bool | (1 + 1) * (1 / 2 : ℝ) * 2 ≤ ∑ i : Fin 2, X i ω} =
      ({fun _ ↦ true} : Set (Fin 2 → Bool)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_two, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases h0 : ω 0 <;> rcases h1 : ω 1
      · simp [X, h0, h1] at h; norm_num at h
      · simp [X, h0, h1] at h; norm_num at h
      · simp [X, h0, h1] at h; norm_num at h
      · ext i; fin_cases i <;> simp [h0, h1]
    · rintro rfl; norm_num [X]
  have hprob : P.real {ω | (1 + 1) * (1 / 2 : ℝ) * 2 ≤ ∑ i : Fin 2, X i ω} = 1 / 4 := by
    rw [hset, measureReal_def, show ({fun _ : Fin 2 ↦ true} : Set (Fin 2 → Bool)) =
        Set.univ.pi (fun _ ↦ {true}) by ext ω; simp [funext_iff], Measure.pi_pi]
    simp only [D, uniformOn_bool_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hchernoff := measureReal_sum_ge_le_exp_of_forall_subset_prod_le (P := P) (X := X)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (fun i ↦ Eventually.of_forall fun ω ↦ by by_cases h : ω i <;> simp [X, h])
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hG zero_le_one
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hchernoff
  exact ⟨inferInstance, inferInstance, hG, hprob, hchernoff⟩

end Witnesses

end ProbabilityTheory
