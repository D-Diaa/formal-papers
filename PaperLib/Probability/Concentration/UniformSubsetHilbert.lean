module

public import PaperLib.Probability.Concentration.UniformSubset
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Empirical Mean Concentration on Uniform Subsets in Hilbert Spaces

Finite-sample L² expectation bounds, swap-Lipschitz Azuma–Hoeffding exponential concentration, and
logarithmic confidence bounds for empirical averages of bounded vectors over uniform fixed-size
subsets `A.powersetCard m` in an arbitrary real inner product space (with no separability or
completeness assumptions):

1. **Empirical means & sample averages**: `ProbabilityTheory.uniformSubsetMean` and
   `ProbabilityTheory.uniformSubsetSampleAvg`, with basic linearity, norm, and centering identities.
2. **Expectation & L²/L¹ deviation bounds**: `ProbabilityTheory.sum_powersetCard_sum`,
   `ProbabilityTheory.sum_powersetCard_sum_smul`,
   `ProbabilityTheory.sum_powersetCard_norm_sq_sub_mean_le` (variance `≤ C ^ 2 / m` via
   off-diagonal cancellation), and `ProbabilityTheory.sum_powersetCard_norm_sub_mean_le`
   (mean deviation `≤ C / √m` via Cauchy–Schwarz).
3. **Swap-Lipschitz & exponential tail bounds**:
   `ProbabilityTheory.isSwapLipschitz_norm_avg_sub_mean` and
   `ProbabilityTheory.powersetCard_norm_avg_sub_mean_tail_exp`.
4. **Logarithmic confidence & two-sample product bounds**:
   `ProbabilityTheory.powersetCard_norm_avg_sub_mean_tail_log_half`,
   `ProbabilityTheory.powersetCard_norm_avg_sub_mean_tail_log`, and
   `ProbabilityTheory.prod_powersetCard_norm_avg_sub_mean_tail_log`.
5. **Positive & negative witnesses on `EuclideanSpace ℝ (Fin 2)`**: nontrivial strictly positive
   and strictly sub-unit tail witnesses (`Fin 4`, `m = 2`), exact L²/L¹ equality tightness
   (`Fin 2`, `m = 1`), unbounded-vector violation, and zero-draw (`m = 0`) minimax
   indistinguishability.

## Main declarations

* `ProbabilityTheory.uniformSubsetMean`, `ProbabilityTheory.uniformSubsetSampleAvg`
* `ProbabilityTheory.sum_powersetCard_sum`, `ProbabilityTheory.sum_powersetCard_sum_smul`,
  `ProbabilityTheory.sum_powersetCard_sampleAvg`
* `ProbabilityTheory.sum_powersetCard_norm_sq_sub_mean_le`,
  `ProbabilityTheory.sum_powersetCard_norm_sub_mean_le`
* `ProbabilityTheory.isSwapLipschitz_norm_avg_sub_mean`,
  `ProbabilityTheory.powersetCard_norm_avg_sub_mean_tail_exp`
* `ProbabilityTheory.powersetCard_norm_avg_sub_mean_tail_log_half`,
  `ProbabilityTheory.powersetCard_norm_avg_sub_mean_tail_log`,
  `ProbabilityTheory.prod_powersetCard_norm_avg_sub_mean_tail_log`
* `ProbabilityTheory.exists_powersetCard_norm_avg_sub_mean_tail_nontrivial`,
  `ProbabilityTheory.exists_prod_powersetCard_norm_avg_sub_mean_tail_log_nontrivial`,
  `ProbabilityTheory.exists_powersetCard_norm_avg_sub_mean_tail_exp_fails_unbounded`,
  `ProbabilityTheory.exists_powersetCard_norm_sq_and_l1_eq_tight`,
  `ProbabilityTheory.exists_zero_draw_indistinguishable`
-/

public section

open Finset
open scoped RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Uniform-Subset Empirical Mean and Sample Average -/

section EmpiricalMean

/-- The empirical population mean `(#A)⁻¹ • ∑ x ∈ A, f x` of `f : V → E` over a finite set
`A : Finset V`. -/
noncomputable def uniformSubsetMean {V E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Finset V) (f : V → E) : E :=
  (#A : ℝ)⁻¹ • ∑ x ∈ A, f x

/-- Definitional unfolding of `ProbabilityTheory.uniformSubsetMean`. -/
theorem uniformSubsetMean_def {V E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Finset V) (f : V → E) :
    uniformSubsetMean A f = (#A : ℝ)⁻¹ • ∑ x ∈ A, f x := by rfl

/-- The empirical mean over the empty finset `∅` vanishes. -/
@[simp]
theorem uniformSubsetMean_empty {V E : Type*} [AddCommMonoid E] [Module ℝ E] (f : V → E) :
    uniformSubsetMean (∅ : Finset V) f = 0 := by
  simp [uniformSubsetMean]

/-- The empirical mean over a singleton `{a}` equals `f a`. -/
@[simp]
theorem uniformSubsetMean_singleton {V E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a : V) (f : V → E) : uniformSubsetMean {a} f = f a := by
  simp [uniformSubsetMean]

/-- The empirical mean of the zero function over `A` vanishes. -/
@[simp]
theorem uniformSubsetMean_zero {V E : Type*} [AddCommMonoid E] [Module ℝ E] (A : Finset V) :
    uniformSubsetMean A (fun _ : V ↦ (0 : E)) = 0 := by
  simp [uniformSubsetMean]

/-- Over any nonempty finset `A`, the empirical mean of a constant function `fun _ ↦ c` is `c`. -/
theorem uniformSubsetMean_const {V E : Type*} [AddCommMonoid E] [Module ℝ E]
    {A : Finset V} (hA : A.Nonempty) (c : E) :
    uniformSubsetMean A (fun _ ↦ c) = c := by
  have hcard : (#A : ℝ) ≠ 0 := (Nat.cast_pos.mpr hA.card_pos).ne'
  rw [uniformSubsetMean, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

/-- Pointwise additivity of `ProbabilityTheory.uniformSubsetMean`. -/
theorem uniformSubsetMean_add {V E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Finset V) (f g : V → E) :
    uniformSubsetMean A (fun x ↦ f x + g x) = uniformSubsetMean A f + uniformSubsetMean A g := by
  simp [uniformSubsetMean, sum_add_distrib, smul_add]

/-- Pointwise linearity under subtraction of `ProbabilityTheory.uniformSubsetMean`. -/
theorem uniformSubsetMean_sub {V E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Finset V) (f g : V → E) :
    uniformSubsetMean A (fun x ↦ f x - g x) = uniformSubsetMean A f - uniformSubsetMean A g := by
  simp [uniformSubsetMean, sum_sub_distrib, smul_sub]

/-- Pointwise homogeneity under negation of `ProbabilityTheory.uniformSubsetMean`. -/
theorem uniformSubsetMean_neg {V E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Finset V) (f : V → E) :
    uniformSubsetMean A (fun x ↦ -f x) = -uniformSubsetMean A f := by
  simp [uniformSubsetMean, sum_neg_distrib]

/-- Real scalar homogeneity of `ProbabilityTheory.uniformSubsetMean`. -/
theorem uniformSubsetMean_smul {V E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Finset V) (a : ℝ) (f : V → E) :
    uniformSubsetMean A (fun x ↦ a • f x) = a • uniformSubsetMean A f := by
  rw [uniformSubsetMean, uniformSubsetMean, ← smul_sum, smul_comm]

/-- On any nonempty finite set `A`, the centered sum `∑ x ∈ A, (f x - uniformSubsetMean A f)`
vanishes. -/
theorem sum_sub_uniformSubsetMean {V E : Type*} [AddCommGroup E] [Module ℝ E]
    {A : Finset V} (hA : A.Nonempty) (f : V → E) :
    ∑ x ∈ A, (f x - uniformSubsetMean A f) = 0 := by
  have hcard : (#A : ℝ) ≠ 0 := (Nat.cast_pos.mpr hA.card_pos).ne'
  rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, uniformSubsetMean,
    smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]

/-- If `‖f x‖ ≤ C` for all `x ∈ A` with `0 ≤ C`, then `‖uniformSubsetMean A f‖ ≤ C`. -/
theorem norm_uniformSubsetMean_le {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Finset V} {f : V → E} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x ∈ A, ‖f x‖ ≤ C) :
    ‖uniformSubsetMean A f‖ ≤ C := by
  by_cases hA : A.Nonempty
  · have hpos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
    rw [uniformSubsetMean, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc (#A : ℝ)⁻¹ * ‖∑ x ∈ A, f x‖
        ≤ (#A : ℝ)⁻¹ * ∑ x ∈ A, ‖f x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le A f) (inv_nonneg.mpr hpos.le)
      _ ≤ (#A : ℝ)⁻¹ * ∑ _x ∈ A, C :=
          mul_le_mul_of_nonneg_left (sum_le_sum hf) (inv_nonneg.mpr hpos.le)
      _ = C := by
          rw [sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  · rw [not_nonempty_iff_eq_empty.mp hA, uniformSubsetMean_empty, norm_zero]
    exact hC

/-- The empirical sample average `(#S)⁻¹ • ∑ x ∈ S, f x` of `f : V → E` over a finite subset
`S : Finset V`. -/
noncomputable def uniformSubsetSampleAvg {V E : Type*} [AddCommMonoid E] [Module ℝ E]
    (S : Finset V) (f : V → E) : E :=
  (#S : ℝ)⁻¹ • ∑ x ∈ S, f x

/-- Definitional unfolding of `ProbabilityTheory.uniformSubsetSampleAvg`. -/
theorem uniformSubsetSampleAvg_def {V E : Type*} [AddCommMonoid E] [Module ℝ E]
    (S : Finset V) (f : V → E) :
    uniformSubsetSampleAvg S f = (#S : ℝ)⁻¹ • ∑ x ∈ S, f x := by rfl

/-- The sample average over the empty finset `∅` vanishes. -/
@[simp]
theorem uniformSubsetSampleAvg_empty {V E : Type*} [AddCommMonoid E] [Module ℝ E] (f : V → E) :
    uniformSubsetSampleAvg (∅ : Finset V) f = 0 := by
  simp [uniformSubsetSampleAvg]

/-- The sample average over a singleton `{a}` equals `f a`. -/
@[simp]
theorem uniformSubsetSampleAvg_singleton {V E : Type*} [AddCommMonoid E] [Module ℝ E]
    (a : V) (f : V → E) : uniformSubsetSampleAvg {a} f = f a := by
  simp [uniformSubsetSampleAvg]

/-- The sample average of the zero function over `S` vanishes. -/
@[simp]
theorem uniformSubsetSampleAvg_zero {V E : Type*} [AddCommMonoid E] [Module ℝ E] (S : Finset V) :
    uniformSubsetSampleAvg S (fun _ : V ↦ (0 : E)) = 0 := by
  simp [uniformSubsetSampleAvg]

/-- Coincidence of `ProbabilityTheory.uniformSubsetSampleAvg` and
`ProbabilityTheory.uniformSubsetMean`. -/
theorem uniformSubsetSampleAvg_eq_mean {V E : Type*} [AddCommMonoid E] [Module ℝ E]
    (S : Finset V) (f : V → E) :
    uniformSubsetSampleAvg S f = uniformSubsetMean S f := by rfl

/-- For every `S ∈ A.powersetCard m`, `#S = m`, so `uniformSubsetSampleAvg S f` simplifies to
`(m : ℝ)⁻¹ • ∑ x ∈ S, f x`. -/
theorem uniformSubsetSampleAvg_eq_of_mem_powersetCard {V E : Type*}
    [AddCommMonoid E] [Module ℝ E] {A S : Finset V} {m : ℕ}
    (hS : S ∈ A.powersetCard m) (f : V → E) :
    uniformSubsetSampleAvg S f = (m : ℝ)⁻¹ • ∑ x ∈ S, f x := by
  rw [uniformSubsetSampleAvg, (mem_powersetCard.mp hS).2]

/-- If `‖f x‖ ≤ C` for all `x ∈ S` with `0 ≤ C`, then `‖uniformSubsetSampleAvg S f‖ ≤ C`. -/
theorem norm_uniformSubsetSampleAvg_le {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Finset V} {f : V → E} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x ∈ S, ‖f x‖ ≤ C) :
    ‖uniformSubsetSampleAvg S f‖ ≤ C :=
  norm_uniformSubsetMean_le hC hf

end EmpiricalMean

/-! ### 2. Expectation and L²/L¹ Moments of Uniform-Subset Sample Averages -/

section SubsetMoments

private lemma choose_mul_eq_choose_pred {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    (N : ℝ) * ((N - 1).choose (m - 1) : ℝ) = (N.choose m : ℝ) * (m : ℝ) := by
  have hnat := Nat.add_one_mul_choose_eq (N - 1) (m - 1)
  rw [Nat.sub_add_cancel (hm.trans hmN), Nat.sub_add_cancel hm] at hnat
  exact_mod_cast hnat

private lemma card_powersetCard_filter_mem {V : Type*} [DecidableEq V]
    {A : Finset V} {m : ℕ} (hm : 1 ≤ m) {x : V} (hx : x ∈ A) :
    #((A.powersetCard m).filter (fun S ↦ x ∈ S)) = (#A - 1).choose (m - 1) := by
  have hbij : #((A.powersetCard m).filter (fun S ↦ x ∈ S)) =
      #((A.erase x).powersetCard (m - 1)) := by
    refine card_bij (fun S _ ↦ S.erase x) (fun S hS ↦ ?_)
      (fun S₁ hS₁ S₂ hS₂ heq ↦ by
        rw [← insert_erase (mem_filter.mp hS₁).2, ← insert_erase (mem_filter.mp hS₂).2, heq])
      (fun R hR ↦ ?_)
    · rcases mem_filter.mp hS with ⟨hSm, hxS⟩
      rcases mem_powersetCard.mp hSm with ⟨hSA, hSc⟩
      exact mem_powersetCard.mpr ⟨erase_subset_erase x hSA, by rw [card_erase_of_mem hxS, hSc]⟩
    · rcases mem_powersetCard.mp hR with ⟨hRA, hRc⟩
      have hxR : x ∉ R := fun h ↦ (mem_erase.mp (hRA h)).1 rfl
      refine ⟨insert x R, mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hx, hRA.trans (erase_subset x A)⟩, ?_⟩, mem_insert_self x R⟩,
        erase_insert hxR⟩
      rw [card_insert_of_notMem hxR, hRc, Nat.sub_add_cancel hm]
  rw [hbij, card_powersetCard, card_erase_of_mem hx]

private lemma card_powersetCard_filter_mem_pair {V : Type*} [DecidableEq V]
    {A : Finset V} {m : ℕ} (hm : 2 ≤ m) {x y : V} (hx : x ∈ A) (hy : y ∈ A.erase x) :
    #((A.powersetCard m).filter (fun S ↦ x ∈ S ∧ y ∈ S)) = (#A - 2).choose (m - 2) := by
  have hyx : y ≠ x := (mem_erase.mp hy).1
  have hyA : y ∈ A := (mem_erase.mp hy).2
  have hbij : #((A.powersetCard m).filter (fun S ↦ x ∈ S ∧ y ∈ S)) =
      #(((A.erase x).erase y).powersetCard (m - 2)) := by
    refine card_bij (fun S _ ↦ (S.erase x).erase y) (fun S hS ↦ ?_)
      (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_) (fun R hR ↦ ?_)
    · rcases mem_filter.mp hS with ⟨hSm, hxS, hyS⟩
      rcases mem_powersetCard.mp hSm with ⟨hSA, hSc⟩
      refine mem_powersetCard.mpr ⟨erase_subset_erase y (erase_subset_erase x hSA), ?_⟩
      have hySx : y ∈ S.erase x := mem_erase.mpr ⟨hyx, hyS⟩
      rw [card_erase_of_mem hySx, card_erase_of_mem hxS, hSc]; omega
    · rcases mem_filter.mp hS₁ with ⟨_, hx₁, hy₁⟩
      rcases mem_filter.mp hS₂ with ⟨_, hx₂, hy₂⟩
      have hy₁' : y ∈ S₁.erase x := mem_erase.mpr ⟨hyx, hy₁⟩
      have hy₂' : y ∈ S₂.erase x := mem_erase.mpr ⟨hyx, hy₂⟩
      have heq1 : S₁.erase x = S₂.erase x := by
        rw [← insert_erase hy₁', ← insert_erase hy₂', heq]
      rw [← insert_erase hx₁, ← insert_erase hx₂, heq1]
    · rcases mem_powersetCard.mp hR with ⟨hRA, hRc⟩
      have hyR : y ∉ R := fun h ↦ (mem_erase.mp (hRA h)).1 rfl
      have hxR : x ∉ R := fun h ↦ (mem_erase.mp (erase_subset y (A.erase x) (hRA h))).1 rfl
      have hxyR : x ∉ insert y R := by simp [hyx.symm, hxR]
      refine ⟨insert x (insert y R), mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · refine insert_subset_iff.mpr ⟨hx, insert_subset_iff.mpr ⟨hyA, ?_⟩⟩
        exact hRA.trans ((erase_subset y _).trans (erase_subset x A))
      · rw [card_insert_of_notMem hxyR, card_insert_of_notMem hyR, hRc]; omega
      · exact ⟨mem_insert_self x _, mem_insert_of_mem (mem_insert_self y R)⟩
      · rw [erase_insert hxyR, erase_insert hyR]
  rw [hbij, card_powersetCard, card_erase_of_mem hy, card_erase_of_mem hx, Nat.sub_sub]

/-- Exact sum of subset sums `∑ S ∈ A.powersetCard m, ∑ x ∈ S, f x` for `1 ≤ m`. -/
private theorem sum_powersetCard_sum {V E : Type*} [AddCommMonoid E] [Module ℝ E]
    {A : Finset V} {m : ℕ} (hm : 1 ≤ m) (f : V → E) :
    ∑ S ∈ A.powersetCard m, ∑ x ∈ S, f x =
      ((#A - 1).choose (m - 1) : ℝ) • ∑ x ∈ A, f x := by
  classical
  have hrewrite : ∀ S ∈ A.powersetCard m,
      ∑ x ∈ S, f x = ∑ x ∈ A, if x ∈ S then f x else 0 := fun S hS ↦ by
    rw [← sum_filter]; congr 1; ext x
    exact ⟨fun hx ↦ mem_filter.mpr ⟨(mem_powersetCard.mp hS).1 hx, hx⟩,
      fun hx ↦ (mem_filter.mp hx).2⟩
  rw [sum_congr rfl hrewrite, sum_comm]
  have hinner : ∀ x ∈ A,
      (∑ S ∈ A.powersetCard m, if x ∈ S then f x else 0) =
        ((#A - 1).choose (m - 1) : ℝ) • f x := fun x hx ↦ by
    rw [← sum_filter, sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
      card_powersetCard_filter_mem hm hx]
  rw [sum_congr rfl hinner, ← smul_sum]

/-- Exact sum of sample averages over `A.powersetCard m` for `1 ≤ m ≤ #A`. -/
theorem sum_powersetCard_sum_smul {V E : Type*} [AddCommMonoid E] [Module ℝ E]
    {A : Finset V} {m : ℕ} (hm : 1 ≤ m) (hmA : m ≤ #A) (f : V → E) :
    (∑ S ∈ A.powersetCard m, (m : ℝ)⁻¹ • ∑ x ∈ S, f x) =
      (#(A.powersetCard m) : ℝ) • uniformSubsetMean A f := by
  rw [← smul_sum, sum_powersetCard_sum hm, uniformSubsetMean, smul_smul, smul_smul,
    card_powersetCard]
  have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hA_ne : (#A : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hm.trans hmA)).ne'
  have hch := choose_mul_eq_choose_pred hm hmA
  congr 1
  rw [inv_mul_eq_div, mul_comm ((#A).choose m : ℝ), ← div_eq_inv_mul,
    div_eq_div_iff hm_ne hA_ne]
  linarith

/-- Exact sum of `uniformSubsetSampleAvg S f` over `S ∈ A.powersetCard m` for `1 ≤ m ≤ #A`. -/
theorem sum_powersetCard_sampleAvg {V E : Type*} [AddCommMonoid E] [Module ℝ E]
    {A : Finset V} {m : ℕ} (hm : 1 ≤ m) (hmA : m ≤ #A) (f : V → E) :
    (∑ S ∈ A.powersetCard m, uniformSubsetSampleAvg S f) =
      (#(A.powersetCard m) : ℝ) • uniformSubsetMean A f := by
  rw [sum_congr rfl fun S hS ↦ uniformSubsetSampleAvg_eq_of_mem_powersetCard hS f]
  exact sum_powersetCard_sum_smul hm hmA f

private lemma sum_norm_sub_mean_sq_le {V E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Finset V} (hA : A.Nonempty) (f : V → E) :
    ∑ x ∈ A, ‖f x - uniformSubsetMean A f‖ ^ 2 ≤ ∑ x ∈ A, ‖f x‖ ^ 2 := by
  set μ := uniformSubsetMean A f
  have hexpand : ∀ x ∈ A,
      ‖f x‖ ^ 2 = ‖f x - μ‖ ^ 2 + 2 * ⟪f x - μ, μ⟫ + ‖μ‖ ^ 2 := fun x _ ↦ by
    simpa [sub_add_cancel] using norm_add_sq_real (f x - μ) μ
  have hsum : ∑ x ∈ A, ‖f x‖ ^ 2 =
      ∑ x ∈ A, ‖f x - μ‖ ^ 2 + 2 * ⟪∑ x ∈ A, (f x - μ), μ⟫ + (#A : ℝ) * ‖μ‖ ^ 2 := by
    rw [sum_congr rfl hexpand, sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_inner,
      sum_const, nsmul_eq_mul]
  rw [sum_sub_uniformSubsetMean hA f, inner_zero_left, mul_zero, add_zero] at hsum
  have hnonneg : 0 ≤ (#A : ℝ) * ‖μ‖ ^ 2 := by positivity
  linarith

private lemma sum_offDiag_inner_le_zero {V E : Type*} [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Finset V} {g : V → E} (hg : ∑ x ∈ A, g x = 0) :
    ∑ x ∈ A, ∑ y ∈ A.erase x, ⟪g x, g y⟫ ≤ 0 := by
  have hsq : ∑ x ∈ A, ∑ y ∈ A, ⟪g x, g y⟫ = 0 := by
    calc ∑ x ∈ A, ∑ y ∈ A, ⟪g x, g y⟫
        = ⟪∑ x ∈ A, g x, ∑ y ∈ A, g y⟫ := by simp_rw [sum_inner, inner_sum]
      _ = 0 := by rw [hg, inner_zero_left]
  have hsplit : ∑ x ∈ A, ∑ y ∈ A, ⟪g x, g y⟫ =
      ∑ x ∈ A, ‖g x‖ ^ 2 + ∑ x ∈ A, ∑ y ∈ A.erase x, ⟪g x, g y⟫ := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [← add_sum_erase A (fun y ↦ ⟪g x, g y⟫) hx, real_inner_self_eq_norm_sq]
  have hnonneg : 0 ≤ ∑ x ∈ A, ‖g x‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

private lemma sum_powersetCard_offDiag_inner_le_zero {V E : Type*} [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Finset V} {m : ℕ} (hm : 1 ≤ m) {g : V → E} (hg : ∑ x ∈ A, g x = 0) :
    ∑ S ∈ A.powersetCard m, ∑ x ∈ S, ∑ y ∈ S.erase x, ⟪g x, g y⟫ ≤ 0 := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have hzero : ∀ S ∈ A.powersetCard 1,
        ∑ x ∈ S, ∑ y ∈ S.erase x, ⟪g x, g y⟫ = 0 := fun S hS ↦ by
      have hSc : #S = 1 := (mem_powersetCard.mp hS).2
      refine sum_eq_zero fun x hx ↦ ?_
      have hcard0 : #(S.erase x) = 0 := by rw [card_erase_of_mem hx, hSc]
      rw [card_eq_zero.mp hcard0, sum_empty]
    rw [sum_congr rfl hzero, sum_const_zero]
  · have hrewrite : ∀ S ∈ A.powersetCard m,
        ∑ x ∈ S, ∑ y ∈ S.erase x, ⟪g x, g y⟫ =
          ∑ x ∈ A, ∑ y ∈ A.erase x, if x ∈ S ∧ y ∈ S then ⟪g x, g y⟫ else 0 :=
      fun S hS ↦ by
        have hSA : S ⊆ A := (mem_powersetCard.mp hS).1
        have houter : ∀ x ∈ S, (∑ y ∈ S.erase x, ⟪g x, g y⟫) =
            ∑ y ∈ A.erase x, if x ∈ S ∧ y ∈ S then ⟪g x, g y⟫ else 0 := fun x hx ↦ by
          rw [← sum_filter]; congr 1; ext y
          simp only [mem_filter, mem_erase]
          exact ⟨fun ⟨hyx, hyS⟩ ↦ ⟨⟨hyx, hSA hyS⟩, hx, hyS⟩,
            fun ⟨⟨hyx, _⟩, _, hyS⟩ ↦ ⟨hyx, hyS⟩⟩
        rw [sum_congr rfl houter]
        exact sum_subset hSA fun x _ hxS ↦ by simp [hxS]
    rw [sum_congr rfl hrewrite, sum_comm]
    simp_rw [sum_comm (s := A.powersetCard m) (t := A.erase _)]
    have hcount : ∀ x ∈ A, ∀ y ∈ A.erase x,
        (∑ S ∈ A.powersetCard m, if x ∈ S ∧ y ∈ S then ⟪g x, g y⟫ else 0) =
          ((#A - 2).choose (m - 2) : ℝ) * ⟪g x, g y⟫ := fun x hx y hy ↦ by
      rw [← sum_filter, sum_const, nsmul_eq_mul, card_powersetCard_filter_mem_pair hm2 hx hy]
    have hsum_eq :
        (∑ x ∈ A, ∑ y ∈ A.erase x,
          ∑ S ∈ A.powersetCard m, if x ∈ S ∧ y ∈ S then ⟪g x, g y⟫ else 0) =
          ((#A - 2).choose (m - 2) : ℝ) * ∑ x ∈ A, ∑ y ∈ A.erase x, ⟪g x, g y⟫ := by
      rw [mul_sum]
      refine sum_congr rfl fun x hx ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun y hy ↦ hcount x hx y hy
    rw [hsum_eq]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sum_offDiag_inner_le_zero hg)

/-- **Uniform-subset Hilbert L² empirical mean bound**: for `1 ≤ m ≤ #A` and `‖f x‖ ≤ C` on `A`
(`0 ≤ C`), the mean squared norm deviation over `S ∈ A.powersetCard m` is at most `C ^ 2 / m`. -/
theorem sum_powersetCard_norm_sq_sub_mean_le {V E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Finset V} {m : ℕ} (hm : 1 ≤ m) (hmA : m ≤ #A)
    {f : V → E} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x ∈ A, ‖f x‖ ≤ C) :
    (∑ S ∈ A.powersetCard m,
        ‖(m : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖ ^ 2) /
      (#(A.powersetCard m) : ℝ) ≤
      C ^ 2 / (m : ℝ) := by
  classical
  have hA : A.Nonempty := card_pos.mp (hm.trans hmA)
  set μ := uniformSubsetMean A f
  set g : V → E := fun x ↦ f x - μ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hch_pos : (0 : ℝ) < (#(A.powersetCard m) : ℝ) := by
    rw [card_powersetCard]; exact Nat.cast_pos.mpr (Nat.choose_pos hmA)
  have hcenter : ∀ S ∈ A.powersetCard m,
      ‖(m : ℝ)⁻¹ • ∑ x ∈ S, f x - μ‖ ^ 2 = (m : ℝ)⁻¹ ^ 2 * ‖∑ x ∈ S, g x‖ ^ 2 := by
    intro S hS
    have hSc : #S = m := (mem_powersetCard.mp hS).2
    have hsub : (m : ℝ)⁻¹ • ∑ x ∈ S, f x - μ = (m : ℝ)⁻¹ • ∑ x ∈ S, g x := by
      rw [show ∑ x ∈ S, g x = ∑ x ∈ S, f x - (#S : ℝ) • μ by
        simp [g, sum_sub_distrib, sum_const, Nat.cast_smul_eq_nsmul],
        hSc, smul_sub, smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), mul_pow]
  have hexp_sum : ∀ S ∈ A.powersetCard m,
      ‖∑ x ∈ S, g x‖ ^ 2 =
        ∑ x ∈ S, ‖g x‖ ^ 2 + ∑ x ∈ S, ∑ y ∈ S.erase x, ⟪g x, g y⟫ := fun S _ ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [← add_sum_erase S (fun y ↦ ⟪g x, g y⟫) hx, real_inner_self_eq_norm_sq]
  have hoff := sum_powersetCard_offDiag_inner_le_zero hm (sum_sub_uniformSubsetMean hA f)
  have hdiag : ∑ S ∈ A.powersetCard m, ∑ x ∈ S, ‖g x‖ ^ 2 =
      ((#A - 1).choose (m - 1) : ℝ) * ∑ x ∈ A, ‖g x‖ ^ 2 := by
    simpa [smul_eq_mul] using sum_powersetCard_sum hm (fun x ↦ ‖g x‖ ^ 2)
  have hg_sq : ∑ x ∈ A, ‖g x‖ ^ 2 ≤ (#A : ℝ) * C ^ 2 := by
    refine (sum_norm_sub_mean_sq_le hA f).trans ?_
    calc ∑ x ∈ A, ‖f x‖ ^ 2
        ≤ ∑ _x ∈ A, C ^ 2 := sum_le_sum fun x hx ↦ by
          nlinarith [norm_nonneg (f x), hf x hx, hC]
      _ = (#A : ℝ) * C ^ 2 := by rw [sum_const, nsmul_eq_mul]
  have htot : ∑ S ∈ A.powersetCard m, ‖(m : ℝ)⁻¹ • ∑ x ∈ S, f x - μ‖ ^ 2 ≤
      (m : ℝ)⁻¹ ^ 2 * (((#A - 1).choose (m - 1) : ℝ) * ((#A : ℝ) * C ^ 2)) := by
    rw [sum_congr rfl hcenter, ← mul_sum, sum_congr rfl hexp_sum, sum_add_distrib, hdiag]
    have h1 : ((#A - 1).choose (m - 1) : ℝ) * ∑ x ∈ A, ‖g x‖ ^ 2 +
          ∑ S ∈ A.powersetCard m, ∑ x ∈ S, ∑ y ∈ S.erase x, ⟪g x, g y⟫ ≤
        ((#A - 1).choose (m - 1) : ℝ) * ((#A : ℝ) * C ^ 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) ((#A - 1).choose (m - 1))]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  refine (div_le_div_of_nonneg_right htot hch_pos.le).trans_eq ?_
  have hchoose := choose_mul_eq_choose_pred hm hmA
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hch_ne : ((#A).choose m : ℝ) ≠ 0 := by
    rw [← card_powersetCard]; exact hch_pos.ne'
  rw [card_powersetCard]
  calc (m : ℝ)⁻¹ ^ 2 * (((#A - 1).choose (m - 1) : ℝ) * ((#A : ℝ) * C ^ 2)) /
          ((#A).choose m : ℝ)
      = (m : ℝ)⁻¹ ^ 2 * (((#A : ℝ) * ((#A - 1).choose (m - 1) : ℝ)) * C ^ 2) /
          ((#A).choose m : ℝ) := by ring
    _ = (m : ℝ)⁻¹ ^ 2 * ((((#A).choose m : ℝ) * (m : ℝ)) * C ^ 2) /
          ((#A).choose m : ℝ) := by rw [hchoose]
    _ = C ^ 2 / (m : ℝ) := by field_simp [hm_ne, hch_ne]

/-- **Uniform-subset Hilbert L¹ empirical mean bound**: via Cauchy–Schwarz, the average norm
deviation over `S ∈ A.powersetCard m` is at most `C / √m`. -/
theorem sum_powersetCard_norm_sub_mean_le {V E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Finset V} {m : ℕ} (hm : 1 ≤ m) (hmA : m ≤ #A)
    {f : V → E} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x ∈ A, ‖f x‖ ≤ C) :
    (∑ S ∈ A.powersetCard m,
        ‖(m : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖) /
      (#(A.powersetCard m) : ℝ) ≤
      C / Real.sqrt (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hch_pos : (0 : ℝ) < (#(A.powersetCard m) : ℝ) := by
    rw [card_powersetCard]; exact Nat.cast_pos.mpr (Nat.choose_pos hmA)
  set T := A.powersetCard m
  set a : Finset V → ℝ := fun S ↦ ‖(m : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖
  have hcs : (∑ S ∈ T, a S) ^ 2 ≤ (#T : ℝ) * ∑ S ∈ T, (a S) ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq T (fun _ ↦ (1 : ℝ)) a
  have hsq : ((∑ S ∈ T, a S) / (#T : ℝ)) ^ 2 ≤ (C / Real.sqrt (m : ℝ)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hm_pos.le]
    calc (∑ S ∈ T, a S) ^ 2 / (#T : ℝ) ^ 2
        ≤ ((#T : ℝ) * ∑ S ∈ T, (a S) ^ 2) / (#T : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hcs (sq_nonneg _)
      _ = (∑ S ∈ T, (a S) ^ 2) / (#T : ℝ) := by field_simp [hch_pos.ne']
      _ ≤ C ^ 2 / (m : ℝ) := sum_powersetCard_norm_sq_sub_mean_le hm hmA hC hf
  exact le_of_sq_le_sq hsq (div_nonneg hC (Real.sqrt_nonneg _))

end SubsetMoments

/-! ### 3. Swap-Lipschitz Property and Exponential Concentration -/

section ExponentialTail

/-- For `1 ≤ m` and `‖f x‖ ≤ C` on `A`, `S ↦ ‖m⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖`
is `(2 * C / m)`-swap-Lipschitz on `A.powersetCard m`. -/
theorem isSwapLipschitz_norm_avg_sub_mean {V E : Type*} [DecidableEq V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Finset V) (m : ℕ) (hm : 1 ≤ m) {f : V → E} {C : ℝ} (hf : ∀ x ∈ A, ‖f x‖ ≤ C) :
    IsSwapLipschitz A m (2 * C / (m : ℝ))
      (fun S ↦ ‖(m : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_inv_nonneg : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
  rw [isSwapLipschitz_iff]
  intro Q hQ u hu v hv
  rcases mem_powersetCard.mp hQ with ⟨hQA, _⟩
  rcases mem_sdiff.mp hv with ⟨hvA, hvQ⟩
  have hvQu : v ∉ Q.erase u := fun h ↦ hvQ (mem_of_mem_erase h)
  have hdiff : ((m : ℝ)⁻¹ • ∑ x ∈ insert v (Q.erase u), f x - uniformSubsetMean A f) -
      ((m : ℝ)⁻¹ • ∑ x ∈ Q, f x - uniformSubsetMean A f) = (m : ℝ)⁻¹ • (f v - f u) := by
    rw [sub_sub_sub_cancel_right, ← smul_sub, sum_insert hvQu,
      ← add_sum_erase Q f hu]
    congr 1; abel
  calc |‖(m : ℝ)⁻¹ • ∑ x ∈ insert v (Q.erase u), f x - uniformSubsetMean A f‖ -
          ‖(m : ℝ)⁻¹ • ∑ x ∈ Q, f x - uniformSubsetMean A f‖|
      ≤ ‖((m : ℝ)⁻¹ • ∑ x ∈ insert v (Q.erase u), f x - uniformSubsetMean A f) -
          ((m : ℝ)⁻¹ • ∑ x ∈ Q, f x - uniformSubsetMean A f)‖ :=
        abs_norm_sub_norm_le _ _
    _ = (m : ℝ)⁻¹ * ‖f v - f u‖ := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg hm_inv_nonneg]
    _ ≤ (m : ℝ)⁻¹ * (‖f v‖ + ‖f u‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hm_inv_nonneg
    _ ≤ (m : ℝ)⁻¹ * (C + C) :=
        mul_le_mul_of_nonneg_left (add_le_add (hf v hvA) (hf u (hQA hu))) hm_inv_nonneg
    _ = 2 * C / (m : ℝ) := by ring

/-- **Uniform-subset Hilbert exponential concentration**: for `1 ≤ m ≤ #A`, `0 < C`, `‖f x‖ ≤ C`
on `A`, and `0 ≤ t`, the fraction of `m`-subsets of `A` whose sample average deviates from
`uniformSubsetMean A f` by at least `C / √m + t` is at most `exp (-m * t ^ 2 / (2 * C ^ 2))`. -/
theorem powersetCard_norm_avg_sub_mean_tail_exp {V E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Finset V} {m : ℕ} (hm : 1 ≤ m) (hmA : m ≤ #A)
    {f : V → E} {C : ℝ} (hC : 0 < C) (hf : ∀ x ∈ A, ‖f x‖ ≤ C)
    {t : ℝ} (ht : 0 ≤ t) :
    (#((A.powersetCard m).filter (fun S ↦
        C / Real.sqrt (m : ℝ) + t ≤
          ‖(m : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖)) : ℝ) /
      (#(A.powersetCard m) : ℝ) ≤
      Real.exp (-(m : ℝ) * t ^ 2 / (2 * C ^ 2)) := by
  classical
  set g : Finset V → ℝ := fun S ↦ ‖(m : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc_pos : 0 < 2 * C / (m : ℝ) := div_pos (by positivity) hm_pos
  have hmean := sum_powersetCard_norm_sub_mean_le hm hmA hC.le hf
  have hsub : (A.powersetCard m).filter (fun S ↦ C / Real.sqrt (m : ℝ) + t ≤ g S) ⊆
      (A.powersetCard m).filter (fun S ↦
        t ≤ g S - (∑ P ∈ A.powersetCard m, g P) / (#(A.powersetCard m) : ℝ)) := by
    intro S hS
    rcases mem_filter.mp hS with ⟨hSm, hSt⟩
    exact mem_filter.mpr ⟨hSm, by linarith⟩
  have hcard_le :
      (#((A.powersetCard m).filter (fun S ↦ C / Real.sqrt (m : ℝ) + t ≤ g S)) : ℝ) /
          (#(A.powersetCard m) : ℝ) ≤
        (#((A.powersetCard m).filter (fun S ↦
            t ≤ g S - (∑ P ∈ A.powersetCard m, g P) / (#(A.powersetCard m) : ℝ))) : ℝ) /
          (#(A.powersetCard m) : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (Nat.cast_nonneg _)
  have hazuma := powersetCard_azuma_hoeffding_upper hm hmA hc_pos
    (isSwapLipschitz_norm_avg_sub_mean A m hm hf) ht
  refine hcard_le.trans (hazuma.trans_eq ?_)
  congr 1
  field_simp [hm_pos.ne', hC.ne']

end ExponentialTail

/-! ### 4. Logarithmic Confidence and Two-Sample Product Bounds -/

section LogarithmicTails

private lemma one_add_sqrt_two_mul_log_four_div_le {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    1 + Real.sqrt (2 * Real.log (4 / δ)) ≤ 4 * Real.log (2 / δ) := by
  set u : ℝ := Real.log (2 / δ)
  have hu_gt : 0.6931471803 < u := by
    have h2 : (2 : ℝ) < 2 / δ := by rw [lt_div_iff₀ hδ₀]; linarith
    exact Real.log_two_gt_d9.trans (Real.log_lt_log (by norm_num) h2)
  have hlog4 : Real.log (4 / δ) = Real.log 2 + u := by
    rw [show (4 : ℝ) / δ = 2 * (2 / δ) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hquad : 2 * (Real.log 2 + u) ≤ (4 * u - 1) ^ 2 := by
    have hlog2_lt := Real.log_two_lt_d9
    nlinarith
  have hsqrt : Real.sqrt (2 * Real.log (4 / δ)) ≤ 4 * u - 1 := by
    rw [hlog4]
    exact Real.sqrt_le_iff.mpr ⟨by linarith, hquad⟩
  linarith

/-- **Single-sample logarithmic confidence tail bound (level `δ / 2`)**: for `1 ≤ m ≤ #A`,
`0 ≤ C`, `‖f x‖ ≤ C` on `A`, and `δ ∈ (0, 1)`, the fraction of `m`-subsets exceeding deviation
`4 * C * log (2 / δ) / √m` is at most `δ / 2`. -/
theorem powersetCard_norm_avg_sub_mean_tail_log_half {V E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Finset V} {m : ℕ} (hm : 1 ≤ m) (hmA : m ≤ #A)
    {f : V → E} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x ∈ A, ‖f x‖ ≤ C)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (#((A.powersetCard m).filter (fun S ↦
        4 * C * Real.log (2 / δ) / Real.sqrt (m : ℝ) <
          ‖(m : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖)) : ℝ) /
      (#(A.powersetCard m) : ℝ) ≤
      δ / 2 := by
  classical
  rcases hC.eq_or_lt with rfl | hC_pos
  · have hzero : ∀ x ∈ A, f x = 0 := fun x hx ↦ norm_le_zero_iff.mp (hf x hx)
    have hmean0 : uniformSubsetMean A f = 0 := by
      rw [uniformSubsetMean, sum_congr rfl fun x hx ↦ hzero x hx, sum_const_zero, smul_zero]
    have hempty : (A.powersetCard m).filter (fun S ↦
        4 * (0 : ℝ) * Real.log (2 / δ) / Real.sqrt (m : ℝ) <
          ‖(m : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖) = ∅ := by
      refine filter_eq_empty_iff.mpr fun S hS ↦ ?_
      have hSA : S ⊆ A := (mem_powersetCard.mp hS).1
      have hsum0 : ∑ x ∈ S, f x = 0 := sum_eq_zero fun x hx ↦ hzero x (hSA hx)
      simp [hsum0, hmean0]
    rw [hempty, card_empty, Nat.cast_zero, zero_div]
    linarith
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hlog_pos : 0 ≤ Real.log (4 / δ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hδ₀]; linarith)
    set t : ℝ := C * Real.sqrt (2 * Real.log (4 / δ)) / Real.sqrt (m : ℝ)
    have ht_nonneg : 0 ≤ t := by positivity
    have hthr : C / Real.sqrt (m : ℝ) + t ≤ 4 * C * Real.log (2 / δ) / Real.sqrt (m : ℝ) := by
      rw [show C / Real.sqrt (m : ℝ) + t =
          C * (1 + Real.sqrt (2 * Real.log (4 / δ))) / Real.sqrt (m : ℝ) by dsimp [t]; ring,
        show 4 * C * Real.log (2 / δ) / Real.sqrt (m : ℝ) =
          C * (4 * Real.log (2 / δ)) / Real.sqrt (m : ℝ) by ring]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (one_add_sqrt_two_mul_log_four_div_le hδ₀ hδ₁) hC_pos.le)
        hsqrt_pos.le
    have hsub : (A.powersetCard m).filter (fun S ↦
          4 * C * Real.log (2 / δ) / Real.sqrt (m : ℝ) <
            ‖(m : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖) ⊆
        (A.powersetCard m).filter (fun S ↦
          C / Real.sqrt (m : ℝ) + t ≤
            ‖(m : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖) := fun S hS ↦ by
      rcases mem_filter.mp hS with ⟨hSm, hlt⟩
      exact mem_filter.mpr ⟨hSm, hthr.trans hlt.le⟩
    have hcard_le :
        (#((A.powersetCard m).filter (fun S ↦
            4 * C * Real.log (2 / δ) / Real.sqrt (m : ℝ) <
              ‖(m : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖)) : ℝ) /
            (#(A.powersetCard m) : ℝ) ≤
          (#((A.powersetCard m).filter (fun S ↦
              C / Real.sqrt (m : ℝ) + t ≤
                ‖(m : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖)) : ℝ) /
            (#(A.powersetCard m) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (Nat.cast_nonneg _)
    have hexp := powersetCard_norm_avg_sub_mean_tail_exp hm hmA hC_pos hf ht_nonneg
    have hval : Real.exp (-(m : ℝ) * t ^ 2 / (2 * C ^ 2)) = δ / 4 := by
      have harg : -(m : ℝ) * t ^ 2 / (2 * C ^ 2) = Real.log (δ / 4) := by
        dsimp [t]
        rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) hlog_pos),
          Real.sq_sqrt hm_pos.le]
        have h1 : -(m : ℝ) * (C ^ 2 * (2 * Real.log (4 / δ)) / (m : ℝ)) / (2 * C ^ 2) =
            -Real.log (4 / δ) := by
          field_simp [hm_pos.ne', hC_pos.ne']
        rw [h1, ← Real.log_inv, inv_div]
      rw [harg, Real.exp_log (by positivity)]
    linarith [hcard_le.trans hexp, hval]

/-- **Single-sample logarithmic confidence tail bound (level `δ`)**. -/
theorem powersetCard_norm_avg_sub_mean_tail_log {V E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {A : Finset V} {m : ℕ} (hm : 1 ≤ m) (hmA : m ≤ #A)
    {f : V → E} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ x ∈ A, ‖f x‖ ≤ C)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (#((A.powersetCard m).filter (fun S ↦
        4 * C * Real.log (2 / δ) / Real.sqrt (m : ℝ) <
          ‖(m : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖)) : ℝ) /
      (#(A.powersetCard m) : ℝ) ≤
      δ :=
  (powersetCard_norm_avg_sub_mean_tail_log_half hm hmA hC hf hδ₀ hδ₁).trans (by linarith)

/-- **Two-sample product logarithmic confidence tail bound**: for independent uniform draws
`(p.1, p.2) ∈ A₁.powersetCard m₁ ×ˢ A₂.powersetCard m₂` with `1 ≤ mᵢ ≤ #Aᵢ`, `‖fᵢ x‖ ≤ Cᵢ`
(`0 ≤ Cᵢ`), and `δ ∈ (0, 1)`, the union-bad event where either sample average deviates by more
than `4 * Cᵢ * log (2 / δ) / √mᵢ` has fraction at most `δ`. -/
theorem prod_powersetCard_norm_avg_sub_mean_tail_log {V₁ V₂ E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {A₁ : Finset V₁} {A₂ : Finset V₂} {m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hm₁A : m₁ ≤ #A₁) (hm₂ : 1 ≤ m₂) (hm₂A : m₂ ≤ #A₂)
    {f₁ : V₁ → E₁} {f₂ : V₂ → E₂} {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hf₁ : ∀ x ∈ A₁, ‖f₁ x‖ ≤ C₁)
    (hC₂ : 0 ≤ C₂) (hf₂ : ∀ x ∈ A₂, ‖f₂ x‖ ≤ C₂)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (#((A₁.powersetCard m₁ ×ˢ A₂.powersetCard m₂).filter (fun p ↦
        4 * C₁ * Real.log (2 / δ) / Real.sqrt (m₁ : ℝ) <
          ‖(m₁ : ℝ)⁻¹ • ∑ x ∈ p.1, f₁ x - uniformSubsetMean A₁ f₁‖ ∨
        4 * C₂ * Real.log (2 / δ) / Real.sqrt (m₂ : ℝ) <
          ‖(m₂ : ℝ)⁻¹ • ∑ x ∈ p.2, f₂ x - uniformSubsetMean A₂ f₂‖)) : ℝ) /
      (#(A₁.powersetCard m₁ ×ˢ A₂.powersetCard m₂) : ℝ) ≤
      δ := by
  classical
  set T₁ := A₁.powersetCard m₁
  set T₂ := A₂.powersetCard m₂
  set B₁ := T₁.filter (fun S ↦
    4 * C₁ * Real.log (2 / δ) / Real.sqrt (m₁ : ℝ) <
      ‖(m₁ : ℝ)⁻¹ • ∑ x ∈ S, f₁ x - uniformSubsetMean A₁ f₁‖)
  set B₂ := T₂.filter (fun S ↦
    4 * C₂ * Real.log (2 / δ) / Real.sqrt (m₂ : ℝ) <
      ‖(m₂ : ℝ)⁻¹ • ∑ x ∈ S, f₂ x - uniformSubsetMean A₂ f₂‖)
  have hT₁ : (0 : ℝ) < (#T₁ : ℝ) := by
    rw [card_powersetCard]; exact Nat.cast_pos.mpr (Nat.choose_pos hm₁A)
  have hT₂ : (0 : ℝ) < (#T₂ : ℝ) := by
    rw [card_powersetCard]; exact Nat.cast_pos.mpr (Nat.choose_pos hm₂A)
  have hsub : (T₁ ×ˢ T₂).filter (fun p ↦
      4 * C₁ * Real.log (2 / δ) / Real.sqrt (m₁ : ℝ) <
        ‖(m₁ : ℝ)⁻¹ • ∑ x ∈ p.1, f₁ x - uniformSubsetMean A₁ f₁‖ ∨
      4 * C₂ * Real.log (2 / δ) / Real.sqrt (m₂ : ℝ) <
        ‖(m₂ : ℝ)⁻¹ • ∑ x ∈ p.2, f₂ x - uniformSubsetMean A₂ f₂‖) ⊆
      (B₁ ×ˢ T₂) ∪ (T₁ ×ˢ B₂) := by
    intro ⟨S₁, S₂⟩ hp
    rcases mem_filter.mp hp with ⟨hpT, h1 | h2⟩
    · rcases mem_product.mp hpT with ⟨hS₁, hS₂⟩
      exact mem_union_left _ (mem_product.mpr ⟨mem_filter.mpr ⟨hS₁, h1⟩, hS₂⟩)
    · rcases mem_product.mp hpT with ⟨hS₁, hS₂⟩
      exact mem_union_right _ (mem_product.mpr ⟨hS₁, mem_filter.mpr ⟨hS₂, h2⟩⟩)
  have hcard : (#((T₁ ×ˢ T₂).filter (fun p ↦
      4 * C₁ * Real.log (2 / δ) / Real.sqrt (m₁ : ℝ) <
        ‖(m₁ : ℝ)⁻¹ • ∑ x ∈ p.1, f₁ x - uniformSubsetMean A₁ f₁‖ ∨
      4 * C₂ * Real.log (2 / δ) / Real.sqrt (m₂ : ℝ) <
        ‖(m₂ : ℝ)⁻¹ • ∑ x ∈ p.2, f₂ x - uniformSubsetMean A₂ f₂‖)) : ℝ) ≤
      (#B₁ : ℝ) * (#T₂ : ℝ) + (#T₁ : ℝ) * (#B₂ : ℝ) := by
    have hnat := (card_le_card hsub).trans (card_union_le (B₁ ×ˢ T₂) (T₁ ×ˢ B₂))
    rw [card_product, card_product] at hnat
    exact_mod_cast hnat
  have hdiv : (#((T₁ ×ˢ T₂).filter (fun p ↦
      4 * C₁ * Real.log (2 / δ) / Real.sqrt (m₁ : ℝ) <
        ‖(m₁ : ℝ)⁻¹ • ∑ x ∈ p.1, f₁ x - uniformSubsetMean A₁ f₁‖ ∨
      4 * C₂ * Real.log (2 / δ) / Real.sqrt (m₂ : ℝ) <
        ‖(m₂ : ℝ)⁻¹ • ∑ x ∈ p.2, f₂ x - uniformSubsetMean A₂ f₂‖)) : ℝ) /
      (#(T₁ ×ˢ T₂) : ℝ) ≤
      (#B₁ : ℝ) / (#T₁ : ℝ) + (#B₂ : ℝ) / (#T₂ : ℝ) := by
    rw [card_product, Nat.cast_mul]
    calc (#((T₁ ×ˢ T₂).filter _) : ℝ) / ((#T₁ : ℝ) * (#T₂ : ℝ))
        ≤ ((#B₁ : ℝ) * (#T₂ : ℝ) + (#T₁ : ℝ) * (#B₂ : ℝ)) / ((#T₁ : ℝ) * (#T₂ : ℝ)) :=
          div_le_div_of_nonneg_right hcard (mul_nonneg hT₁.le hT₂.le)
      _ = (#B₁ : ℝ) / (#T₁ : ℝ) + (#B₂ : ℝ) / (#T₂ : ℝ) := by
          field_simp [hT₁.ne', hT₂.ne']
  have hb₁ := powersetCard_norm_avg_sub_mean_tail_log_half hm₁ hm₁A hC₁ hf₁ hδ₀ hδ₁
  have hb₂ := powersetCard_norm_avg_sub_mean_tail_log_half hm₂ hm₂A hC₂ hf₂ hδ₀ hδ₁
  linarith

end LogarithmicTails

/-! ### 5. Positive and Negative Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private noncomputable def witnessE0 : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 : ℝ)

private noncomputable def witnessVec4 : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ if i.val < 2 then witnessE0 else -witnessE0

private lemma norm_witnessE0 : ‖witnessE0‖ = 1 := by
  simp [witnessE0, PiLp.norm_single]

private lemma norm_witnessVec4 (x : Fin 4) : ‖witnessVec4 x‖ ≤ (1 : ℝ) := by
  fin_cases x <;> simp [witnessVec4, witnessE0, PiLp.norm_single]

private lemma mean_witnessVec4 : uniformSubsetMean (univ : Finset (Fin 4)) witnessVec4 = 0 := by
  simp [uniformSubsetMean, Fin.sum_univ_four, witnessVec4]

/-- **Positive non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`**: on `Fin 4` with `m = 2`,
`C = 1`, and `t = 1 / 4`, the unit-norm map `witnessVec4` has mean `0`, strictly positive L²
deviation mean, strictly positive tail fraction, and nontrivial exponential tail bound
`≤ exp (-1 / 16) < 1`. -/
theorem exists_powersetCard_norm_avg_sub_mean_tail_nontrivial :
    ∃ (A : Finset (Fin 4)) (f : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (∀ x ∈ A, ‖f x‖ ≤ (1 : ℝ)) ∧
      uniformSubsetMean A f = 0 ∧
      0 < (∑ S ∈ A.powersetCard 2,
          ‖(2 : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖ ^ 2) /
        (#(A.powersetCard 2) : ℝ) ∧
      0 < (#((A.powersetCard 2).filter (fun S ↦
          (1 : ℝ) / Real.sqrt (2 : ℝ) + 1 / 4 ≤
            ‖(2 : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖)) : ℝ) /
        (#(A.powersetCard 2) : ℝ) ∧
      (#((A.powersetCard 2).filter (fun S ↦
          (1 : ℝ) / Real.sqrt (2 : ℝ) + 1 / 4 ≤
            ‖(2 : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖)) : ℝ) /
        (#(A.powersetCard 2) : ℝ) ≤
        Real.exp (-(2 : ℝ) * (1 / 4) ^ 2 / (2 * (1 : ℝ) ^ 2)) ∧
      Real.exp (-(2 : ℝ) * (1 / 4) ^ 2 / (2 * (1 : ℝ) ^ 2)) < 1 := by
  refine ⟨univ, witnessVec4, inferInstance, fun x _ ↦ norm_witnessVec4 x, mean_witnessVec4, ?_,
    ?_, ?_, ?_⟩
  · have hmem : ({0, 1} : Finset (Fin 4)) ∈ (univ : Finset (Fin 4)).powersetCard 2 := by
      decide
    have h01_norm :
        ‖(2 : ℝ)⁻¹ • ∑ x ∈ ({0, 1} : Finset (Fin 4)), witnessVec4 x -
            uniformSubsetMean univ witnessVec4‖ ^ 2 = 1 := by
      have h01 : ∑ x ∈ ({0, 1} : Finset (Fin 4)), witnessVec4 x = (2 : ℝ) • witnessE0 := by
        rw [sum_pair (by decide)]; simp [witnessVec4, two_smul]
      rw [h01, mean_witnessVec4, sub_zero, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul,
        norm_witnessE0, one_pow]
    have hle :
        ‖(2 : ℝ)⁻¹ • ∑ x ∈ ({0, 1} : Finset (Fin 4)), witnessVec4 x -
            uniformSubsetMean univ witnessVec4‖ ^ 2 ≤
          ∑ S ∈ (univ : Finset (Fin 4)).powersetCard 2,
            ‖(2 : ℝ)⁻¹ • ∑ x ∈ S, witnessVec4 x - uniformSubsetMean univ witnessVec4‖ ^ 2 :=
      single_le_sum (f := fun S ↦
        ‖(2 : ℝ)⁻¹ • ∑ x ∈ S, witnessVec4 x - uniformSubsetMean univ witnessVec4‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) hmem
    have hsum_pos : 0 < ∑ S ∈ (univ : Finset (Fin 4)).powersetCard 2,
        ‖(2 : ℝ)⁻¹ • ∑ x ∈ S, witnessVec4 x - uniformSubsetMean univ witnessVec4‖ ^ 2 := by
      linarith
    exact div_pos hsum_pos
      (Nat.cast_pos.mpr (by decide : 0 < #((univ : Finset (Fin 4)).powersetCard 2)))
  · have hS₀ : ({0, 1} : Finset (Fin 4)) ∈
        ((univ : Finset (Fin 4)).powersetCard 2).filter (fun S ↦
          (1 : ℝ) / Real.sqrt (2 : ℝ) + 1 / 4 ≤
            ‖(2 : ℝ)⁻¹ • ∑ x ∈ S, witnessVec4 x - uniformSubsetMean univ witnessVec4‖) := by
      refine mem_filter.mpr ⟨by decide, ?_⟩
      have h01 : ∑ x ∈ ({0, 1} : Finset (Fin 4)), witnessVec4 x = (2 : ℝ) • witnessE0 := by
        rw [sum_pair (by decide)]; simp [witnessVec4, two_smul]
      rw [h01, mean_witnessVec4, sub_zero, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul,
        norm_witnessE0]
      have hsq : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_add' _ _ _ hsqrt_pos.ne', div_le_one hsqrt_pos]; linarith
    have hpos_card : (0 : ℝ) < (#(((univ : Finset (Fin 4)).powersetCard 2).filter _) : ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨{0, 1}, hS₀⟩)
    exact div_pos hpos_card
      (Nat.cast_pos.mpr (by decide : 0 < #((univ : Finset (Fin 4)).powersetCard 2)))
  · exact powersetCard_norm_avg_sub_mean_tail_exp (by norm_num) (by decide) (by norm_num)
      (fun x _ ↦ norm_witnessVec4 x) (by norm_num)
  · rw [Real.exp_lt_one_iff]; norm_num

/-- **Positive two-sample product witness on `EuclideanSpace ℝ (Fin 2)`**: for `m₁ = m₂ = 2`,
`#A₁ = #A₂ = 4`, `C₁ = C₂ = 1`, and `δ = 1 / 2`, `prod_powersetCard_norm_avg_sub_mean_tail_log`
yields a nontrivial confidence bound `≤ 1 / 2 < 1`. -/
theorem exists_prod_powersetCard_norm_avg_sub_mean_tail_log_nontrivial :
    ∃ (A : Finset (Fin 4)) (f : Fin 4 → EuclideanSpace ℝ (Fin 2)),
      (#((A.powersetCard 2 ×ˢ A.powersetCard 2).filter (fun p ↦
          4 * (1 : ℝ) * Real.log (2 / (1 / 2 : ℝ)) / Real.sqrt (2 : ℝ) <
            ‖(2 : ℝ)⁻¹ • ∑ x ∈ p.1, f x - uniformSubsetMean A f‖ ∨
          4 * (1 : ℝ) * Real.log (2 / (1 / 2 : ℝ)) / Real.sqrt (2 : ℝ) <
            ‖(2 : ℝ)⁻¹ • ∑ x ∈ p.2, f x - uniformSubsetMean A f‖)) : ℝ) /
        (#(A.powersetCard 2 ×ˢ A.powersetCard 2) : ℝ) ≤
        (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) < 1 :=
  ⟨univ, witnessVec4,
    prod_powersetCard_norm_avg_sub_mean_tail_log (by norm_num) (by decide)
      (by norm_num) (by decide) (by norm_num) (fun x _ ↦ norm_witnessVec4 x)
      (by norm_num) (fun x _ ↦ norm_witnessVec4 x) (by norm_num) (by norm_num),
    by norm_num⟩

/-- **Negative witness (necessity of boundedness `‖f x‖ ≤ C`)**: dropping the norm bound on
`Fin 2` (`m = 1`, `C = 1`, `t = 2`, `f 0 = 3 • e₀`, `f 1 = -3 • e₀`) violates the exponential
tail bound `powersetCard_norm_avg_sub_mean_tail_exp`. -/
theorem exists_powersetCard_norm_avg_sub_mean_tail_exp_fails_unbounded :
    ∃ (A : Finset (Fin 2)) (f : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      1 ≤ #A ∧
      ¬ (∀ x ∈ A, ‖f x‖ ≤ (1 : ℝ)) ∧
      Real.exp (-(1 : ℝ) * (2 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) <
        (#((A.powersetCard 1).filter (fun S ↦
            (1 : ℝ) / Real.sqrt (1 : ℝ) + 2 ≤
              ‖(1 : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖)) : ℝ) /
          (#(A.powersetCard 1) : ℝ) := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ if i = 0 then (3 : ℝ) • witnessE0 else (-3 : ℝ) • witnessE0
  refine ⟨univ, f, by decide, ?_, ?_⟩
  · intro h
    have h0 := h 0 (mem_univ 0)
    simp only [f, ↓reduceIte, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      norm_witnessE0, mul_one] at h0
    norm_num at h0
  · have hmean : uniformSubsetMean univ f = 0 := by
      simp [uniformSubsetMean, Fin.sum_univ_two, f]
    have hflt : ((univ : Finset (Fin 2)).powersetCard 1).filter (fun S ↦
        (1 : ℝ) / Real.sqrt (1 : ℝ) + 2 ≤
          ‖(1 : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean univ f‖) =
        (univ : Finset (Fin 2)).powersetCard 1 := by
      refine filter_eq_self.mpr fun S hS ↦ ?_
      rw [hmean, sub_zero, inv_one, one_smul, Real.sqrt_one, div_one]
      have hSc : #S = 1 := (mem_powersetCard.mp hS).2
      obtain ⟨x, hx⟩ := card_eq_one.mp hSc
      subst hx
      rw [sum_singleton]
      fin_cases x <;> simp [f, norm_smul, norm_witnessE0] <;> norm_num
    rw [hflt, div_self (Nat.cast_ne_zero.mpr (by decide)), Real.exp_lt_one_iff]
    norm_num

/-- **Tightness witness for `L²` and `L¹` bounds**: on `Fin 2` with `m = 1`, `C = 1`, and
`f = ![e₀, -e₀]`, both `sum_powersetCard_norm_sq_sub_mean_le` and
`sum_powersetCard_norm_sub_mean_le` hold with exact equality (`1 ^ 2 / 1` and `1 / √1`). -/
theorem exists_powersetCard_norm_sq_and_l1_eq_tight :
    ∃ (A : Finset (Fin 2)) (f : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      1 ≤ #A ∧
      (∀ x ∈ A, ‖f x‖ ≤ (1 : ℝ)) ∧
      uniformSubsetMean A f = 0 ∧
      (∑ S ∈ A.powersetCard 1,
          ‖(1 : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖ ^ 2) /
        (#(A.powersetCard 1) : ℝ) = (1 : ℝ) ^ 2 / (1 : ℝ) ∧
      (∑ S ∈ A.powersetCard 1,
          ‖(1 : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean A f‖) /
        (#(A.powersetCard 1) : ℝ) = (1 : ℝ) / Real.sqrt (1 : ℝ) := by
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![witnessE0, -witnessE0]
  have hf : ∀ x ∈ (univ : Finset (Fin 2)), ‖f x‖ ≤ (1 : ℝ) := fun x _ ↦ by
    fin_cases x <;> simp [f, norm_witnessE0]
  have hmean : uniformSubsetMean (univ : Finset (Fin 2)) f = 0 := by
    simp [uniformSubsetMean, Fin.sum_univ_two, f]
  have hterm : ∀ S ∈ (univ : Finset (Fin 2)).powersetCard 1,
      ‖(1 : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean (univ : Finset (Fin 2)) f‖ = 1 := by
    intro S hS
    obtain ⟨x, hx⟩ := card_eq_one.mp (mem_powersetCard.mp hS).2
    subst hx
    rw [hmean, sub_zero, inv_one, one_smul, sum_singleton]
    fin_cases x <;> simp [f, norm_witnessE0]
  have hcard : (#((univ : Finset (Fin 2)).powersetCard 1) : ℝ) = 2 := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]; norm_num
  refine ⟨univ, f, by decide, hf, hmean, ?_, ?_⟩
  · have hsum_sq : ∑ S ∈ (univ : Finset (Fin 2)).powersetCard 1,
        ‖(1 : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean (univ : Finset (Fin 2)) f‖ ^ 2 = 2 := by
      rw [sum_congr rfl fun S hS ↦ by rw [hterm S hS, one_pow], sum_const, nsmul_eq_mul,
        mul_one, hcard]
    rw [hsum_sq, hcard]; norm_num
  · have hsum_l1 : ∑ S ∈ (univ : Finset (Fin 2)).powersetCard 1,
        ‖(1 : ℝ)⁻¹ • ∑ x ∈ S, f x - uniformSubsetMean (univ : Finset (Fin 2)) f‖ = 2 := by
      rw [sum_congr rfl fun S hS ↦ hterm S hS, sum_const, nsmul_eq_mul, mul_one, hcard]
    rw [hsum_l1, hcard, Real.sqrt_one]; norm_num

/-- **Zero-draw minimax indistinguishability at `m = 0`**: on `Fin 2`, the constant maps
`f₁ ≡ e₀` and `f₂ ≡ -e₀` both satisfy `‖fᵢ x‖ ≤ 1` and agree with sum `0` on every subset
`S ∈ A.powersetCard 0` (`S = ∅`), yet `‖uniformSubsetMean A f₁ - uniformSubsetMean A f₂‖ = 2`,
forcing every candidate estimator `est` to incur worst-case error at least `1`. -/
theorem exists_zero_draw_indistinguishable :
    ∃ (A : Finset (Fin 2)) (f₁ f₂ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      1 ≤ #A ∧
      (∀ x ∈ A, ‖f₁ x‖ ≤ (1 : ℝ)) ∧
      (∀ x ∈ A, ‖f₂ x‖ ≤ (1 : ℝ)) ∧
      (∀ S ∈ A.powersetCard 0, S = ∅ ∧ ∑ x ∈ S, f₁ x = 0 ∧ ∑ x ∈ S, f₂ x = 0) ∧
      ‖uniformSubsetMean A f₁ - uniformSubsetMean A f₂‖ = 2 ∧
      ∀ est : EuclideanSpace ℝ (Fin 2),
        1 ≤ max ‖est - uniformSubsetMean A f₁‖ ‖est - uniformSubsetMean A f₂‖ := by
  let f₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ witnessE0
  let f₂ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ -witnessE0
  have hm₁ : uniformSubsetMean (univ : Finset (Fin 2)) f₁ = witnessE0 :=
    uniformSubsetMean_const univ_nonempty witnessE0
  have hm₂ : uniformSubsetMean (univ : Finset (Fin 2)) f₂ = -witnessE0 :=
    uniformSubsetMean_const univ_nonempty (-witnessE0)
  have hdiff : ‖uniformSubsetMean (univ : Finset (Fin 2)) f₁ -
      uniformSubsetMean (univ : Finset (Fin 2)) f₂‖ = 2 := by
    rw [hm₁, hm₂, sub_neg_eq_add, ← two_smul ℝ witnessE0, norm_smul,
      Real.norm_of_nonneg (by norm_num), norm_witnessE0, mul_one]
  refine ⟨univ, f₁, f₂, by decide, fun _ _ ↦ by simp [f₁, norm_witnessE0],
    fun _ _ ↦ by simp [f₂, norm_witnessE0], fun S hS ↦ ?_, hdiff, fun est ↦ ?_⟩
  · have hSe : S = ∅ := card_eq_zero.mp (mem_powersetCard.mp hS).2
    subst hSe
    exact ⟨rfl, sum_empty, sum_empty⟩
  · have htri : ‖uniformSubsetMean (univ : Finset (Fin 2)) f₁ -
        uniformSubsetMean (univ : Finset (Fin 2)) f₂‖ ≤
        ‖est - uniformSubsetMean (univ : Finset (Fin 2)) f₂‖ +
        ‖est - uniformSubsetMean (univ : Finset (Fin 2)) f₁‖ := by
      calc ‖uniformSubsetMean (univ : Finset (Fin 2)) f₁ -
              uniformSubsetMean (univ : Finset (Fin 2)) f₂‖
          = ‖(est - uniformSubsetMean (univ : Finset (Fin 2)) f₂) -
              (est - uniformSubsetMean (univ : Finset (Fin 2)) f₁)‖ := by
            congr 1; abel
        _ ≤ ‖est - uniformSubsetMean (univ : Finset (Fin 2)) f₂‖ +
            ‖est - uniformSubsetMean (univ : Finset (Fin 2)) f₁‖ := norm_sub_le _ _
    have hm1 : ‖est - uniformSubsetMean (univ : Finset (Fin 2)) f₁‖ ≤
        max ‖est - uniformSubsetMean (univ : Finset (Fin 2)) f₁‖
          ‖est - uniformSubsetMean (univ : Finset (Fin 2)) f₂‖ := le_max_left _ _
    have hm2 : ‖est - uniformSubsetMean (univ : Finset (Fin 2)) f₂‖ ≤
        max ‖est - uniformSubsetMean (univ : Finset (Fin 2)) f₁‖
          ‖est - uniformSubsetMean (univ : Finset (Fin 2)) f₂‖ := le_max_right _ _
    linarith

end Witnesses

end ProbabilityTheory
