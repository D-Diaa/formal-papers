module

public import PaperLib.Statistics.MultipleTesting.StepUp
public import Mathlib.NumberTheory.Harmonic.Defs

import PaperLib.Statistics.MultipleTesting.BenjaminiHochberg
import Mathlib.Tactic.FinCases

/-!
# Harmonic Reshaping, Benjamini--Yekutieli Step-Up, and DAGGER Multiple Testing

Multiple hypothesis testing under arbitrary dependence via Blanchard--Roquain harmonic reshaping,
the Benjamini--Yekutieli linear step-up procedure, and the top-down DAGGER procedure on finite
layered directed acyclic graphs:

1. **Blanchard--Roquain harmonic reshaping**: positivity and bounds for `harmonic n` in `ℝ`
   (`Statistics.harmonic_nonneg`, `Statistics.harmonic_pos`, `Statistics.one_le_harmonic`),
   single-coordinate reshaped expectation control (`Statistics.integral_div_card_le_of_reshaped`),
   and weighted FDR bounds (`Statistics.reshapedFdr_le`, `Statistics.reshapedFdr_le_of_sum_le_one`).
2. **Benjamini--Yekutieli step-up procedure**: harmonic-rescaled critical thresholds, counts, and
   rejection sets (`Statistics.byThreshold`, `Statistics.byCount`, `Statistics.byRejectionSet`),
   inclusion in `Statistics.bhRejectionSet`, measurability, and arbitrary-dependence FDR control
   (`Statistics.fdr_byRejectionSet_le`, `Statistics.fdr_byRejectionSet_le_level`).
3. **DAGGER sequential testing on finite layered DAGs**: `Statistics.LayeredDAG`, leaf-flow and
   normalized weights (`Statistics.dagLeafWeight`, `Statistics.dagNormWeight`), layer-by-layer
   monotone pruning (`Statistics.daggerCandidates`, `Statistics.daggerPruneStep`,
   `Statistics.daggerLevelStep`, `Statistics.daggerPrefix`, `Statistics.daggerWeightedRejectionSet`,
   `Statistics.daggerRejectionSet`), fixed-point stabilization, ancestor heredity, measurability,
   and FDR control (`Statistics.fdr_daggerWeightedRejectionSet_le`,
   `Statistics.fdr_daggerRejectionSet_le`).
4. **Non-vacuity witness**: a 3-node 2-level DAG on `Fin 3` (`Statistics.daggerWitnessDAG`,
   `Statistics.daggerWitness_fdr_le`) demonstrating partial rejection, ancestor gating, and FDR
   control under comonotonic (perfectly dependent) superuniform null `p`-values.

## Main declarations

- `Statistics.harmonic_nonneg`, `Statistics.harmonic_pos`, `Statistics.one_le_harmonic`,
  `Statistics.integral_div_card_le_of_reshaped`, `Statistics.reshapedFdr_le`,
  `Statistics.reshapedFdr_le_of_sum_le_one`.
- `Statistics.byThreshold`, `Statistics.byCount`, `Statistics.byRejectionSet`,
  `Statistics.card_byRejectionSet`, `Statistics.byRejectionSet_subset_bhRejectionSet`,
  `Statistics.fdr_byRejectionSet_le`, `Statistics.fdr_byRejectionSet_le_level`.
- `Statistics.LayeredDAG`, `Statistics.dagLeafWeight`, `Statistics.dagNormWeight`,
  `Statistics.daggerWeightedRejectionSet`, `Statistics.daggerRejectionSet`,
  `Statistics.mem_daggerRejectionSet_of_parent`, `Statistics.fdr_daggerWeightedRejectionSet_le`,
  `Statistics.fdr_daggerRejectionSet_le`.
- `Statistics.daggerWitnessDAG`, `Statistics.daggerWitness_fdr_le`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set PaperLib.Statistics
open scoped Finset

namespace Statistics

/-! ### Harmonic numbers and Blanchard--Roquain reshaping under arbitrary dependence -/

/-- Every harmonic number cast to `ℝ` is nonnegative. -/
theorem harmonic_nonneg (n : ℕ) : (0 : ℝ) ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih => rw [harmonic_succ]; push_cast; positivity

/-- For `0 < n`, the `n`-th harmonic number cast to `ℝ` is strictly positive. -/
theorem harmonic_pos {n : ℕ} (hn : 0 < n) : (0 : ℝ) < (harmonic n : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hk := harmonic_nonneg k
  rw [harmonic_succ]; push_cast; positivity

/-- For `1 ≤ n`, the `n`-th harmonic number cast to `ℝ` is at least `1`. -/
theorem one_le_harmonic {n : ℕ} (hn : 1 ≤ n) : (1 : ℝ) ≤ (harmonic n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [harmonic_succ]
  | succ k _ ih =>
    rw [harmonic_succ]; push_cast
    linarith [show (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ by positivity]

private theorem measureReal_le_of_superUniform_Icc {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {f : 𝒳 → ℝ}
    (hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | f x ≤ u} ≤ u) {v : ℝ} (hv : 0 ≤ v) :
    μ.real {x | f x ≤ v} ≤ v := by
  by_cases hv1 : v ≤ 1
  · exact hf v ⟨hv, hv1⟩
  · linarith [show μ.real {x | f x ≤ v} ≤ 1 by simp]

private theorem measurable_of_finset_codomain {ι β : Type*} [Finite ι] [MeasurableSpace β]
    (f : Finset ι → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private theorem sum_inv_mul_diff_eq_abel (F : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹ * (if j = 1 then F 1 else F j - F (j - 1))) =
      (∑ j ∈ Finset.Ico 1 m, F j * ((j : ℝ)⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹)) + (m : ℝ)⁻¹ * F m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Ico_succ_top hk]
    have hk1 : k + 1 ≠ 1 := by omega
    simp only [hk1, ↓reduceIte, Nat.add_sub_cancel]; ring

private theorem sum_mul_inv_diff_add_one_eq_harmonic {m : ℕ} (hm : 1 ≤ m) :
    (∑ j ∈ Finset.Ico 1 m, (j : ℝ) * ((j : ℝ)⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹)) + 1 =
      (harmonic m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [harmonic_succ]
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, harmonic_succ]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm : (k : ℝ) * ((k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹) = ((k : ℝ) + 1)⁻¹ := by
      field_simp [hk0]; ring
    push_cast at ih ⊢; linarith

private theorem exists_mem_reshaped_cell (t : ℕ → ℝ) {y : ℝ} {k : ℕ} (hk : 1 ≤ k) (hy : y ≤ t k) :
    ∃ j ∈ Finset.Icc 1 k, y ∈ (if j = 1 then Set.Iic (t 1) else Set.Ioc (t (j - 1)) (t j)) := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩, by simpa using hy⟩
  | succ n _ ih =>
    by_cases hyn : y ≤ t n
    · obtain ⟨j, hj, hmem⟩ := ih hyn
      rw [Finset.mem_Icc] at hj
      exact ⟨j, Finset.mem_Icc.mpr ⟨hj.1, hj.2.trans (Nat.le_succ n)⟩, hmem⟩
    · refine ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
      have hn1 : n + 1 ≠ 1 := by omega
      simp only [hn1, ↓reduceIte, Nat.add_sub_cancel, Set.mem_Ioc]
      exact ⟨lt_of_not_ge hyn, hy⟩

section Reshaping

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]

/-- Single-coordinate Blanchard--Roquain harmonic reshaping expectation bound under a probability
measure `μ`. -/
theorem integral_div_card_le_of_reshaped {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {Shat : 𝒳 → Finset ι} (hS_meas : Measurable Shat) {f : 𝒳 → ℝ} (hf_meas : Measurable f)
    (hf_unif : ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | f x ≤ u} ≤ u) (i : ι) {c : ℝ} (hc : 0 ≤ c)
    (h_thresh : ∀ x, i ∈ Shat x → f x ≤ (#(Shat x) : ℝ) * c / (harmonic (Fintype.card ι) : ℝ)) :
    ∫ x, (if i ∈ Shat x then (1 : ℝ) / max (#(Shat x) : ℝ) 1 else 0) ∂μ ≤ c := by
  set m := Fintype.card ι
  have hm_pos : 0 < m := Fintype.card_pos_iff.mpr ⟨i⟩
  have hH_pos : (0 : ℝ) < (harmonic m : ℝ) := harmonic_pos hm_pos
  set r : ℝ := c / (harmonic m : ℝ)
  have hr : 0 ≤ r := div_nonneg hc hH_pos.le
  let t : ℕ → ℝ := fun j ↦ (j : ℝ) * r
  let A : ℕ → Set ℝ := fun j ↦ if j = 1 then Set.Iic (t 1) else Set.Ioc (t (j - 1)) (t j)
  have hA_meas (j : ℕ) : MeasurableSet {x | f x ∈ A j} := by
    dsimp only [A]; split_ifs <;> [exact hf_meas measurableSet_Iic; exact hf_meas measurableSet_Ioc]
  let g : 𝒳 → ℝ := fun x ↦ if i ∈ Shat x then (1 : ℝ) / max (#(Shat x) : ℝ) 1 else 0
  let U : 𝒳 → ℝ := fun x ↦
    ∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹ * {y | f y ∈ A j}.indicator (fun _ ↦ (1 : ℝ)) x
  have hg_int : Integrable g μ := by
    have hg_m : Measurable g := (measurable_of_finset_codomain fun S : Finset ι ↦
      if i ∈ S then (1 : ℝ) / max (#S : ℝ) 1 else 0).comp hS_meas
    refine Integrable.of_bound hg_m.aestronglyMeasurable 1 (ae_of_all μ fun x ↦ ?_)
    dsimp only [g]; split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (le_max_right _ _) (by positivity)
    · simp
  have hU_int : Integrable U μ := MeasureTheory.integrable_finsetSum _ fun j _ ↦
    ((integrable_const (1 : ℝ)).indicator (hA_meas j)).const_mul _
  have h_pw (x : 𝒳) : g x ≤ U x := by
    dsimp only [g, U]
    have hnn (j : ℕ) (_ : j ∈ Finset.Icc 1 m) :
        0 ≤ (j : ℝ)⁻¹ * {y | f y ∈ A j}.indicator (fun _ ↦ (1 : ℝ)) x :=
      mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
    split_ifs with hi
    · have hk1 : 1 ≤ #(Shat x) := Finset.card_pos.mpr ⟨i, hi⟩
      have hfx : f x ≤ t #(Shat x) := by simpa [t, r, m, mul_div_assoc] using h_thresh x hi
      obtain ⟨j₀, hj₀, hmem⟩ := exists_mem_reshaped_cell t hk1 hfx
      rw [Finset.mem_Icc] at hj₀
      have hj₀_m : j₀ ∈ Finset.Icc 1 m :=
        Finset.mem_Icc.mpr ⟨hj₀.1, hj₀.2.trans (Finset.card_le_univ _)⟩
      have hle_inv : (1 : ℝ) / max (#(Shat x) : ℝ) 1 ≤ (j₀ : ℝ)⁻¹ := by
        rw [max_eq_left (by exact_mod_cast hk1), one_div]
        exact inv_anti₀ (Nat.cast_pos.mpr hj₀.1) (Nat.cast_le.mpr hj₀.2)
      have hind : {y | f y ∈ A j₀}.indicator (fun _ ↦ (1 : ℝ)) x = 1 :=
        Set.indicator_of_mem (s := {y | f y ∈ A j₀}) hmem _
      exact hle_inv.trans (by simpa [hind] using Finset.single_le_sum hnn hj₀_m)
    · exact Finset.sum_nonneg hnn
  let F : ℕ → ℝ := fun j ↦ μ.real {x | f x ≤ t j}
  have hA_prob (j : ℕ) :
      μ.real {x | f x ∈ A j} = if j = 1 then F 1 else F j - F (j - 1) := by
    dsimp only [A, F]; split_ifs with hj1
    · subst hj1; rfl
    · have hle_t : t (j - 1) ≤ t j :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le j 1)) hr
      have hunion : {x | f x ≤ t (j - 1)} ∪ {x | f x ∈ Set.Ioc (t (j - 1)) (t j)} =
          {x | f x ≤ t j} := by
        ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Ioc]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.trans hle_t) And.right,
          fun h ↦ (le_or_gt (f x) (t (j - 1))).imp id fun hgt ↦ ⟨hgt, h⟩⟩
      have hdisj : Disjoint {x | f x ≤ t (j - 1)} {x | f x ∈ Set.Ioc (t (j - 1)) (t j)} :=
        Set.disjoint_left.mpr fun _ hx1 hx2 ↦ not_lt_of_ge hx1 hx2.1
      have hadd := measureReal_union (μ := μ) hdisj (hf_meas measurableSet_Ioc)
      rw [hunion] at hadd; linarith
  have hF_le (j : ℕ) : F j ≤ (j : ℝ) * r :=
    measureReal_le_of_superUniform_Icc hf_unif (mul_nonneg (Nat.cast_nonneg j) hr)
  calc
    ∫ x, g x ∂μ ≤ ∫ x, U x ∂μ := integral_mono hg_int hU_int h_pw
    _ = ∑ j ∈ Finset.Icc 1 m, (j : ℝ)⁻¹ * (if j = 1 then F 1 else F j - F (j - 1)) := by
      dsimp only [U]
      rw [MeasureTheory.integral_finsetSum _ fun j _ ↦
        ((integrable_const (1 : ℝ)).indicator (hA_meas j)).const_mul _]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_indicator (hA_meas j), setIntegral_const, smul_eq_mul,
        mul_one, hA_prob j]
    _ = (∑ j ∈ Finset.Ico 1 m, F j * ((j : ℝ)⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹)) + (m : ℝ)⁻¹ * F m :=
      sum_inv_mul_diff_eq_abel F hm_pos
    _ ≤ (∑ j ∈ Finset.Ico 1 m, ((j : ℝ) * r) * ((j : ℝ)⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹)) +
          (m : ℝ)⁻¹ * ((m : ℝ) * r) := by
      refine add_le_add (Finset.sum_le_sum fun j hj ↦ ?_)
        (mul_le_mul_of_nonneg_left (hF_le m) (by positivity))
      rw [Finset.mem_Ico] at hj
      exact mul_le_mul_of_nonneg_right (hF_le j)
        (sub_nonneg.mpr (inv_anti₀ (Nat.cast_pos.mpr hj.1) (Nat.cast_le.mpr (Nat.le_succ j))))
    _ = r * ((∑ j ∈ Finset.Ico 1 m, (j : ℝ) * ((j : ℝ)⁻¹ - ((j + 1 : ℕ) : ℝ)⁻¹)) + 1) := by
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hlast : (m : ℝ)⁻¹ * ((m : ℝ) * r) = r := by field_simp [hm0]
      rw [hlast, mul_add, mul_one, Finset.mul_sum]
      exact congrArg (· + r) (Finset.sum_congr rfl fun _ _ ↦ by ring)
    _ = c := by
      rw [sum_mul_inv_diff_add_one_eq_harmonic hm_pos]; exact div_mul_cancel₀ c hH_pos.ne'

/-- Blanchard--Roquain weighted FDR bound under arbitrary dependence. -/
theorem reshapedFdr_le (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {Shat : 𝒳 → Finset ι} (hS_meas : Measurable Shat) {P : ι → 𝒳 → ℝ} {w : ι → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hw : ∀ i ∈ trueNulls H μ, 0 ≤ w i)
    (hP_meas : ∀ i ∈ trueNulls H μ, Measurable (P i))
    (hP_unif : ∀ i ∈ trueNulls H μ, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u)
    (h_thresh : ∀ x, ∀ i ∈ Shat x ∩ trueNulls H μ,
      P i x ≤ (#(Shat x) : ℝ) * w i * α / (harmonic (Fintype.card ι) : ℝ)) :
    fdr H μ Shat ≤ α * ∑ i ∈ trueNulls H μ, w i := by
  have hfdp_eq (x : 𝒳) : fdp H μ (Shat x) =
      ∑ i ∈ trueNulls H μ, if i ∈ Shat x then (1 : ℝ) / max (#(Shat x) : ℝ) 1 else 0 := by
    rw [fdp_def, falseDiscoveries_def, Finset.inter_comm, ← Finset.filter_mem_eq_inter,
      Finset.card_filter, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  have hint (i : ι) :
      Integrable (fun x ↦ if i ∈ Shat x then (1 : ℝ) / max (#(Shat x) : ℝ) 1 else 0) μ := by
    have hm := (measurable_of_finset_codomain fun S : Finset ι ↦
      if i ∈ S then (1 : ℝ) / max (#S : ℝ) 1 else 0).comp hS_meas
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all μ fun x ↦ ?_)
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (le_max_right _ _) (by positivity)
    · simp
  rw [fdr_def]; simp_rw [hfdp_eq]
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hint i]
  calc
    ∑ i ∈ trueNulls H μ, ∫ x, (if i ∈ Shat x then (1 : ℝ) / max (#(Shat x) : ℝ) 1 else 0) ∂μ
      ≤ ∑ i ∈ trueNulls H μ, w i * α := Finset.sum_le_sum fun i hi ↦
        integral_div_card_le_of_reshaped hS_meas (hP_meas i hi) (hP_unif i hi) i
          (mul_nonneg (hw i hi) hα) fun x hx ↦ by
            simpa [mul_assoc] using h_thresh x i (Finset.mem_inter.mpr ⟨hx, hi⟩)
    _ = α * ∑ i ∈ trueNulls H μ, w i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Normalized Blanchard--Roquain FDR bound when true-null weights sum to at most `1`. -/
theorem reshapedFdr_le_of_sum_le_one (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] {Shat : 𝒳 → Finset ι} (hS_meas : Measurable Shat)
    {P : ι → 𝒳 → ℝ} {w : ι → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hw : ∀ i ∈ trueNulls H μ, 0 ≤ w i) (hsum : ∑ i ∈ trueNulls H μ, w i ≤ 1)
    (hP_meas : ∀ i ∈ trueNulls H μ, Measurable (P i))
    (hP_unif : ∀ i ∈ trueNulls H μ, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u)
    (h_thresh : ∀ x, ∀ i ∈ Shat x ∩ trueNulls H μ,
      P i x ≤ (#(Shat x) : ℝ) * w i * α / (harmonic (Fintype.card ι) : ℝ)) :
    fdr H μ Shat ≤ α :=
  (reshapedFdr_le H hS_meas hα hw hP_meas hP_unif h_thresh).trans
    ((mul_le_mul_of_nonneg_left hsum hα).trans_eq (mul_one α))

end Reshaping

/-! ### Benjamini--Yekutieli (2001) linear step-up procedure under arbitrary dependence -/

section BenjaminiYekutieli

/-- The Benjamini--Yekutieli critical threshold `bhThreshold ι (α / harmonic (#ι)) k`. -/
noncomputable def byThreshold (ι : Type*) [Fintype ι] (α : ℝ) (k : ℕ) : ℝ :=
  bhThreshold ι (α / (harmonic (Fintype.card ι) : ℝ)) k

/-- Definitional equality for `byThreshold`. -/
theorem byThreshold_def (ι : Type*) [Fintype ι] (α : ℝ) (k : ℕ) :
    byThreshold ι α k = bhThreshold ι (α / (harmonic (Fintype.card ι) : ℝ)) k := rfl

/-- Explicit rational formula `α * k / (#ι * harmonic (#ι))` for `byThreshold`. -/
theorem byThreshold_eq (ι : Type*) [Fintype ι] (α : ℝ) (k : ℕ) :
    byThreshold ι α k =
      α * (k : ℝ) / ((Fintype.card ι : ℝ) * (harmonic (Fintype.card ι) : ℝ)) := by
  rw [byThreshold_def, bhThreshold_def, div_mul_eq_mul_div, div_div, mul_comm (harmonic _ : ℝ)]

/-- For nonnegative level `α`, `k ↦ byThreshold ι α k` is monotone. -/
theorem monotone_byThreshold (ι : Type*) [Fintype ι] {α : ℝ} (hα : 0 ≤ α) :
    Monotone (byThreshold ι α) :=
  monotone_bhThreshold ι (div_nonneg hα (harmonic_nonneg _))

/-- For nonnegative level `α`, every Benjamini--Yekutieli threshold is nonnegative. -/
theorem byThreshold_nonneg (ι : Type*) [Fintype ι] {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    0 ≤ byThreshold ι α k :=
  bhThreshold_nonneg ι (div_nonneg hα (harmonic_nonneg _)) k

/-- For nonnegative level `α`, `byThreshold ι α k ≤ bhThreshold ι α k`. -/
theorem byThreshold_le_bhThreshold (ι : Type*) [Fintype ι] {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    byThreshold ι α k ≤ bhThreshold ι α k := by
  rw [byThreshold_def, bhThreshold_def, bhThreshold_def]
  by_cases hm : 1 ≤ Fintype.card ι
  · exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (div_le_self hα (one_le_harmonic hm)) (Nat.cast_nonneg k))
      (Nat.cast_nonneg _)
  · simp [show Fintype.card ι = 0 by omega]

variable {ι 𝒳 : Type*} [Fintype ι]

/-- The Benjamini--Yekutieli step-up rejection count `bhCount (α / harmonic (#ι)) p`. -/
noncomputable def byCount (α : ℝ) (p : ι → ℝ) : ℕ :=
  bhCount (α / (harmonic (Fintype.card ι) : ℝ)) p

/-- Definitional equality for `byCount`. -/
theorem byCount_def (α : ℝ) (p : ι → ℝ) :
    byCount α p = bhCount (α / (harmonic (Fintype.card ι) : ℝ)) p := rfl

/-- The Benjamini--Yekutieli step-up rejection set `bhRejectionSet (α / harmonic (#ι)) p`. -/
noncomputable def byRejectionSet (α : ℝ) (p : ι → ℝ) : Finset ι :=
  bhRejectionSet (α / (harmonic (Fintype.card ι) : ℝ)) p

/-- Definitional equality for `byRejectionSet`. -/
theorem byRejectionSet_def (α : ℝ) (p : ι → ℝ) :
    byRejectionSet α p = bhRejectionSet (α / (harmonic (Fintype.card ι) : ℝ)) p := rfl

/-- For nonnegative level `α`, `#(byRejectionSet α p) = byCount α p`. -/
theorem card_byRejectionSet {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ) :
    #(byRejectionSet α p) = byCount α p :=
  card_bhRejectionSet (div_nonneg hα (harmonic_nonneg _)) p

/-- For nonnegative level `α`, `byCount α p ≤ bhCount α p`. -/
theorem byCount_le_bhCount {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ) : byCount α p ≤ bhCount α p :=
  stepUpCount_mono_threshold (fun k _ ↦ byThreshold_le_bhThreshold ι hα k) p

/-- For nonnegative level `α`, `byRejectionSet α p ⊆ bhRejectionSet α p`. -/
theorem byRejectionSet_subset_bhRejectionSet {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ) :
    byRejectionSet α p ⊆ bhRejectionSet α p :=
  stepUpSet_mono_threshold ((monotone_bhThreshold ι hα).monotoneOn _)
    (fun k _ ↦ byThreshold_le_bhThreshold ι hα k) p

/-- `byRejectionSet` is monotone in the target level when the upper level is nonnegative. -/
theorem byRejectionSet_mono_level {α₁ α₂ : ℝ} (hα₂ : 0 ≤ α₂) (hα : α₁ ≤ α₂) (p : ι → ℝ) :
    byRejectionSet α₁ p ⊆ byRejectionSet α₂ p :=
  bhRejectionSet_mono_level (div_nonneg hα₂ (harmonic_nonneg _))
    (div_le_div_of_nonneg_right hα (harmonic_nonneg _)) p

/-- For nonnegative level `α`, `byRejectionSet α` is antitone in `p`. -/
theorem byRejectionSet_anti_pvalues {α : ℝ} (hα : 0 ≤ α) {p q : ι → ℝ} (hpq : ∀ i, p i ≤ q i) :
    byRejectionSet α q ⊆ byRejectionSet α p :=
  bhRejectionSet_anti_pvalues (div_nonneg hα (harmonic_nonneg _)) hpq

/-- Coordinatewise measurability of `P` implies measurability of `byCount`. -/
theorem measurable_byCount [MeasurableSpace 𝒳] (α : ℝ) {P : ι → 𝒳 → ℝ}
    (hP : ∀ i, Measurable (P i)) : Measurable fun x ↦ byCount α (fun i ↦ P i x) :=
  measurable_bhCount _ hP

/-- Coordinatewise measurability of `P` implies measurability of `byRejectionSet`. -/
theorem measurable_byRejectionSet [MeasurableSpace 𝒳] (α : ℝ) {P : ι → 𝒳 → ℝ}
    (hP : ∀ i, Measurable (P i)) : Measurable fun x ↦ byRejectionSet α (fun i ↦ P i x) :=
  measurable_bhRejectionSet _ hP

/-- Benjamini--Yekutieli (2001) FDR bound under arbitrary dependence:
`fdr H μ (x ↦ byRejectionSet α (P · x)) ≤ (#(trueNulls H μ) / #ι) * α`. -/
theorem fdr_byRejectionSet_le [DecidableEq ι] [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳))
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ i, Measurable (P i))
    (hP_unif : ∀ i ∈ trueNulls H μ, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    fdr H μ (fun x ↦ byRejectionSet α (fun i ↦ P i x)) ≤
      (#(trueNulls H μ) : ℝ) / (Fintype.card ι : ℝ) * α := by
  let w : ι → ℝ := fun _ ↦ 1 / (Fintype.card ι : ℝ)
  have hle := reshapedFdr_le H (measurable_byRejectionSet α hP_meas) hα
    (w := w) (fun _ _ ↦ by positivity) (fun i _ ↦ hP_meas i) hP_unif ?_
  · refine hle.trans_eq ?_; simp only [w, Finset.sum_const, nsmul_eq_mul]; ring
  · intro x i hi
    have hi_by : i ∈ byRejectionSet α (fun j ↦ P j x) := (Finset.mem_inter.mp hi).1
    have hcard := card_byRejectionSet hα (fun j ↦ P j x)
    rw [byRejectionSet_def, bhRejectionSet_def, mem_stepUpSet_iff] at hi_by
    rw [byRejectionSet_def, bhRejectionSet_def, byCount_def, bhCount_def] at hcard
    have hpi : P i x ≤ byThreshold ι α #(byRejectionSet α (fun j ↦ P j x)) := by
      rw [byThreshold_def]; convert hi_by.2 using 2; exact hcard
    rw [byThreshold_eq] at hpi; exact hpi.trans_eq (by dsimp only [w]; ring)

/-- Nominal-level Benjamini--Yekutieli FDR bound `fdr H μ (x ↦ byRejectionSet α (P · x)) ≤ α`. -/
theorem fdr_byRejectionSet_le_level [DecidableEq ι] [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳))
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 ≤ α) {P : ι → 𝒳 → ℝ}
    (hP_meas : ∀ i, Measurable (P i))
    (hP_unif : ∀ i ∈ trueNulls H μ, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    fdr H μ (fun x ↦ byRejectionSet α (fun i ↦ P i x)) ≤ α := by
  refine (fdr_byRejectionSet_le H hα hP_meas hP_unif).trans ?_
  have hfrac : (#(trueNulls H μ) : ℝ) / (Fintype.card ι : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_univ _)) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_right hfrac hα).trans_eq (one_mul α)

end BenjaminiYekutieli

/-! ### Finite layered DAGs, leaf-flow weights, and the DAGGER procedure -/

/-- A finite-depth layered directed acyclic graph on `ι`, equipped with parent sets `parents` and
a strict topological layer map `depth` bounded by `maxDepth`. -/
@[ext]
structure LayeredDAG (ι : Type*) [DecidableEq ι] where
  /-- Direct parent (prerequisite) vertices of node `v`. -/
  parents : ι → Finset ι
  /-- Nonnegative integer layer depth of node `v`. -/
  depth : ι → ℕ
  /-- Strict upper bound on all vertex depths in the graph. -/
  maxDepth : ℕ
  /-- Every vertex has depth strictly less than `maxDepth`. -/
  depth_lt_maxDepth : ∀ v, depth v < maxDepth
  /-- Every parent of `v` lies at a strictly smaller depth than `v`. -/
  depth_parent_lt : ∀ {u v}, u ∈ parents v → depth u < depth v

section LayeredDAGBasic

variable {ι : Type*} [DecidableEq ι]

/-- No parent edge in a `LayeredDAG` is a self-loop. -/
theorem LayeredDAG.ne_of_mem_parents (G : LayeredDAG ι) {u v : ι} (h : u ∈ G.parents v) :
    u ≠ v := fun huv ↦ Nat.lt_irrefl _ (huv ▸ G.depth_parent_lt h)

/-- No vertex in a `LayeredDAG` is a parent of itself. -/
theorem LayeredDAG.notMem_parents_self (G : LayeredDAG ι) (v : ι) : v ∉ G.parents v :=
  fun h ↦ G.ne_of_mem_parents h rfl

/-- Any root vertex of depth `0` in a `LayeredDAG` has no parents. -/
theorem LayeredDAG.parents_eq_empty_of_depth_zero (G : LayeredDAG ι) {v : ι} (hv : G.depth v = 0) :
    G.parents v = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hu ↦ by have := G.depth_parent_lt hu; omega

end LayeredDAGBasic

section Dagger

variable {ι 𝒳 : Type*} [Fintype ι]

/-- One step of DAGGER monotone threshold pruning on candidate set `C` given `prevCard` prior
rejections. -/
noncomputable def daggerPruneStep (C : Finset ι) (prevCard : ℕ) (w : ι → ℝ) (α : ℝ)
    (p : ι → ℝ) (S : Finset ι) : Finset ι := by
  classical
  exact C.filter fun v ↦
    p v ≤ α * w v * ((prevCard + #S : ℝ) / (harmonic (Fintype.card ι) : ℝ))

@[simp, grind =]
theorem mem_daggerPruneStep_iff (C : Finset ι) (prevCard : ℕ) (w : ι → ℝ) (α : ℝ)
    (p : ι → ℝ) (S : Finset ι) (v : ι) :
    v ∈ daggerPruneStep C prevCard w α p S ↔
      v ∈ C ∧ p v ≤ α * w v * ((prevCard + #S : ℝ) / (harmonic (Fintype.card ι) : ℝ)) := by
  classical simp [daggerPruneStep]

/-- Every pruned set `daggerPruneStep C prevCard w α p S` is contained in `C`. -/
theorem daggerPruneStep_subset (C : Finset ι) (prevCard : ℕ) (w : ι → ℝ) (α : ℝ)
    (p : ι → ℝ) (S : Finset ι) : daggerPruneStep C prevCard w α p S ⊆ C :=
  fun _ hv ↦ ((mem_daggerPruneStep_iff C prevCard w α p S _).mp hv).1

private theorem daggerPruneStep_iterate_subset (C : Finset ι) (prevCard : ℕ) (w : ι → ℝ) (α : ℝ)
    (p : ι → ℝ) (k : ℕ) : ((daggerPruneStep C prevCard w α p)^[k] C) ⊆ C := by
  cases k with
  | zero => exact Finset.Subset.rfl
  | succ n => rw [Function.iterate_succ_apply']; exact daggerPruneStep_subset C prevCard w α p _

/-- For `0 ≤ α` and nonnegative weights on `C`, `daggerPruneStep` is monotone in `S`. -/
theorem daggerPruneStep_mono {C : Finset ι} (prevCard : ℕ) {w : ι → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hw : ∀ v ∈ C, 0 ≤ w v) (p : ι → ℝ) {S₁ S₂ : Finset ι} (hS : S₁ ⊆ S₂) :
    daggerPruneStep C prevCard w α p S₁ ⊆ daggerPruneStep C prevCard w α p S₂ := by
  intro v hv
  rw [mem_daggerPruneStep_iff] at hv ⊢
  refine ⟨hv.1, hv.2.trans ?_⟩
  have hcard : (#S₁ : ℝ) ≤ (#S₂ : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hS)
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (add_le_add_right hcard _) (harmonic_nonneg _))
    (mul_nonneg hα (hw v hv.1))

/-- Finite stabilization of `daggerPruneStep`: for `0 ≤ α` and nonnegative weights on `C`, `#C`
iterations of `daggerPruneStep` reach a fixed point. -/
theorem daggerPruneStep_iterate_fixed {C : Finset ι} (prevCard : ℕ) {w : ι → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hw : ∀ v ∈ C, 0 ≤ w v) (p : ι → ℝ) :
    daggerPruneStep C prevCard w α p ((daggerPruneStep C prevCard w α p)^[#C] C) =
      (daggerPruneStep C prevCard w α p)^[#C] C := by
  classical
  set Φ := daggerPruneStep C prevCard w α p
  have hmono_iter (k : ℕ) : Monotone (Φ^[k]) := by
    induction k with
    | zero => exact monotone_id
    | succ n ih => intro A B hAB; exact ih (daggerPruneStep_mono prevCard hα hw p hAB)
  have hdesc (k : ℕ) : Φ^[k + 1] C ⊆ Φ^[k] C :=
    hmono_iter k (daggerPruneStep_subset C prevCard w α p C)
  have hex : ∃ r ≤ #C, Φ^[r + 1] C = Φ^[r] C := by
    by_contra hno; push Not at hno
    have hcard (n : ℕ) (hn : n ≤ #C + 1) : #(Φ^[n] C) + n ≤ #C := by
      induction n with
      | zero => simp
      | succ m ih =>
        have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hdesc m, hno m (by omega)⟩)
        have ihm := ih (by omega)
        omega
    have := hcard (#C + 1) le_rfl; omega
  obtain ⟨r, hr, heq⟩ := hex
  have heq' : Φ (Φ^[r] C) = Φ^[r] C := by rwa [← Function.iterate_succ_apply' Φ r C]
  have hstab (k : ℕ) (hrk : r ≤ k) : Φ^[k] C = Φ^[r] C := by
    induction k, hrk using Nat.le_induction with
    | base => rfl
    | succ n _ ih => rw [Function.iterate_succ_apply' Φ n C, ih, heq']
  rw [hstab #C hr, heq']

private theorem measurable_daggerPruneStep_iterate [MeasurableSpace 𝒳] (C : Finset ι)
    (prevCard : ℕ) (w : ι → ℝ) (α : ℝ) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) (k : ℕ) :
    Measurable fun x ↦ (daggerPruneStep C prevCard w α (fun i ↦ P i x))^[k] C := by
  induction k with
  | zero => exact measurable_const
  | succ n ih =>
    rw [measurable_finset_iff]; intro v
    refine measurableSet_setOfPred.mp ?_
    have hset : {x | v ∈ (daggerPruneStep C prevCard w α (fun i ↦ P i x))^[n + 1] C} =
        {x | v ∈ C} ∩ {x | P v x ≤ α * w v *
          ((prevCard + #((daggerPruneStep C prevCard w α (fun i ↦ P i x))^[n] C) : ℝ) /
            (harmonic (Fintype.card ι) : ℝ))} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      rw [Function.iterate_succ_apply', mem_daggerPruneStep_iff]
    rw [hset]
    have hrhs := (measurable_of_finset_codomain fun S : Finset ι ↦
      α * w v * ((prevCard + #S : ℝ) / (harmonic (Fintype.card ι) : ℝ))).comp ih
    exact (MeasurableSet.const (v ∈ C)).inter (measurableSet_le (hP v) hrhs)

variable [DecidableEq ι]

/-- Direct children of node `u` in a finite `LayeredDAG`: `{v | u ∈ G.parents v}`. -/
def LayeredDAG.children (G : LayeredDAG ι) (u : ι) : Finset ι :=
  Finset.univ.filter fun v ↦ u ∈ G.parents v

@[simp, grind =]
theorem LayeredDAG.mem_children_iff (G : LayeredDAG ι) (u v : ι) :
    v ∈ G.children u ↔ u ∈ G.parents v := by simp [LayeredDAG.children]

/-- Every child `v ∈ G.children u` has strictly larger depth than `u`. -/
theorem LayeredDAG.depth_lt_of_mem_children (G : LayeredDAG ι) {u v : ι} (hv : v ∈ G.children u) :
    G.depth u < G.depth v := G.depth_parent_lt ((G.mem_children_iff u v).mp hv)

/-- Leaf vertices of a finite `LayeredDAG`: nodes with no children. -/
def LayeredDAG.leaves (G : LayeredDAG ι) : Finset ι :=
  Finset.univ.filter fun u ↦ G.children u = ∅

@[simp, grind =]
theorem LayeredDAG.mem_leaves_iff (G : LayeredDAG ι) (u : ι) :
    u ∈ G.leaves ↔ G.children u = ∅ := by simp [LayeredDAG.leaves]

/-- Bottom-up leaf-flow weight `ℓ_u` in a finite `LayeredDAG` (Ramdas--Chen--Wainwright--Jordan
2019): equal to `1` on leaves and `∑ v ∈ G.children u, dagLeafWeight G v / #(G.parents v)` on
internal nodes. -/
noncomputable def dagLeafWeight (G : LayeredDAG ι) (u : ι) : ℝ :=
  if G.children u = ∅ then 1
  else
    ∑ v ∈ (G.children u).attach,
      have : G.maxDepth - G.depth v.1 < G.maxDepth - G.depth u := by
        have := G.depth_lt_of_mem_children v.2; have := G.depth_lt_maxDepth v.1; omega
      dagLeafWeight G v.1 / (#(G.parents v.1) : ℝ)
termination_by G.maxDepth - G.depth u

/-- Recursive unfolding formula for `dagLeafWeight`. -/
theorem dagLeafWeight_def (G : LayeredDAG ι) (u : ι) :
    dagLeafWeight G u =
      if G.children u = ∅ then 1
      else ∑ v ∈ G.children u, dagLeafWeight G v / (#(G.parents v) : ℝ) := by
  rw [dagLeafWeight]; split_ifs
  · rfl
  · exact Finset.sum_attach (G.children u) fun v ↦ dagLeafWeight G v / (#(G.parents v) : ℝ)

@[simp]
theorem dagLeafWeight_of_children_eq_empty (G : LayeredDAG ι) {u : ι} (hu : G.children u = ∅) :
    dagLeafWeight G u = 1 := by simp [dagLeafWeight_def, hu]

/-- Every leaf of `G` has leaf-flow weight `1`. -/
theorem dagLeafWeight_of_mem_leaves (G : LayeredDAG ι) {u : ι} (hu : u ∈ G.leaves) :
    dagLeafWeight G u = 1 := dagLeafWeight_of_children_eq_empty G ((G.mem_leaves_iff u).mp hu)

/-- Every vertex in a finite `LayeredDAG` has strictly positive leaf-flow weight. -/
theorem dagLeafWeight_pos (G : LayeredDAG ι) (u : ι) : 0 < dagLeafWeight G u := by
  suffices ∀ n (v : ι), G.maxDepth - G.depth v ≤ n → 0 < dagLeafWeight G v from
    this (G.maxDepth - G.depth u) u le_rfl
  intro n; induction n with
  | zero => intro v hv; have := G.depth_lt_maxDepth v; omega
  | succ k ih =>
    intro v hv; rw [dagLeafWeight_def]; split_ifs with hem
    · exact zero_lt_one
    · refine Finset.sum_pos (fun w hw ↦ ?_) (Finset.nonempty_iff_ne_empty.mpr hem)
      have := G.depth_lt_of_mem_children hw; have := G.depth_lt_maxDepth w
      exact div_pos (ih w (by omega))
        (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, (G.mem_children_iff v w).mp hw⟩))

/-- Every vertex in a finite `LayeredDAG` has nonnegative leaf-flow weight. -/
theorem dagLeafWeight_nonneg (G : LayeredDAG ι) (u : ι) : 0 ≤ dagLeafWeight G u :=
  (dagLeafWeight_pos G u).le

/-- Normalized DAGGER leaf-flow weight `dagLeafWeight G u / ∑ w, dagLeafWeight G w`. -/
noncomputable def dagNormWeight (G : LayeredDAG ι) (u : ι) : ℝ :=
  dagLeafWeight G u / ∑ w : ι, dagLeafWeight G w

/-- Definitional equality for `dagNormWeight`. -/
theorem dagNormWeight_def (G : LayeredDAG ι) (u : ι) :
    dagNormWeight G u = dagLeafWeight G u / ∑ w : ι, dagLeafWeight G w := rfl

/-- Every vertex in a finite `LayeredDAG` has strictly positive normalized leaf-flow weight. -/
theorem dagNormWeight_pos (G : LayeredDAG ι) (u : ι) : 0 < dagNormWeight G u :=
  div_pos (dagLeafWeight_pos G u)
    (Finset.sum_pos (fun w _ ↦ dagLeafWeight_pos G w) ⟨u, Finset.mem_univ u⟩)

/-- Every vertex in a finite `LayeredDAG` has nonnegative normalized leaf-flow weight. -/
theorem dagNormWeight_nonneg (G : LayeredDAG ι) (u : ι) : 0 ≤ dagNormWeight G u :=
  (dagNormWeight_pos G u).le

/-- On a nonempty vertex set, the normalized leaf-flow weights sum to `1`. -/
theorem sum_dagNormWeight_eq_one [Nonempty ι] (G : LayeredDAG ι) :
    ∑ u : ι, dagNormWeight G u = 1 := by
  simp_rw [dagNormWeight_def, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun w _ ↦ dagLeafWeight_pos G w) Finset.univ_nonempty).ne'

/-- The normalized leaf-flow weights sum to at most `1` on any finite vertex type. -/
theorem sum_dagNormWeight_le_one (G : LayeredDAG ι) : ∑ u : ι, dagNormWeight G u ≤ 1 := by
  by_cases hne : Nonempty ι
  · exact (sum_dagNormWeight_eq_one G).le
  · rw [not_nonempty_iff] at hne; simp

/-- Active candidate vertices at depth `d` given prior rejections `Rprev`. -/
def daggerCandidates (G : LayeredDAG ι) (d : ℕ) (Rprev : Finset ι) : Finset ι :=
  Finset.univ.filter fun v ↦ G.depth v = d ∧ G.parents v ⊆ Rprev

@[simp, grind =]
theorem mem_daggerCandidates_iff (G : LayeredDAG ι) (d : ℕ) (Rprev : Finset ι) (v : ι) :
    v ∈ daggerCandidates G d Rprev ↔ G.depth v = d ∧ G.parents v ⊆ Rprev := by
  simp [daggerCandidates]

/-- Single-layer update of DAGGER at depth `d` from cumulative prior rejections `Rprev`. -/
noncomputable def daggerLevelStep (G : LayeredDAG ι) (w : ι → ℝ) (α : ℝ) (p : ι → ℝ)
    (d : ℕ) (Rprev : Finset ι) : Finset ι :=
  let C := daggerCandidates G d Rprev
  Rprev ∪ (daggerPruneStep C #Rprev w α p)^[#C] C

/-- Definitional equality for `daggerLevelStep`. -/
theorem daggerLevelStep_def (G : LayeredDAG ι) (w : ι → ℝ) (α : ℝ) (p : ι → ℝ)
    (d : ℕ) (Rprev : Finset ι) :
    daggerLevelStep G w α p d Rprev =
      Rprev ∪ (daggerPruneStep (daggerCandidates G d Rprev) #Rprev w α p)^[
        #(daggerCandidates G d Rprev)] (daggerCandidates G d Rprev) := rfl

/-- Prior rejections are preserved by `daggerLevelStep`. -/
theorem subset_daggerLevelStep (G : LayeredDAG ι) (w : ι → ℝ) (α : ℝ) (p : ι → ℝ)
    (d : ℕ) (Rprev : Finset ι) : Rprev ⊆ daggerLevelStep G w α p d Rprev :=
  Finset.subset_union_left

/-- Cumulative DAGGER rejection set across depths `< d`. -/
noncomputable def daggerPrefix (G : LayeredDAG ι) (w : ι → ℝ) (α : ℝ) (p : ι → ℝ) :
    ℕ → Finset ι
  | 0 => ∅
  | d + 1 => daggerLevelStep G w α p d (daggerPrefix G w α p d)

@[simp]
theorem daggerPrefix_zero (G : LayeredDAG ι) (w : ι → ℝ) (α : ℝ) (p : ι → ℝ) :
    daggerPrefix G w α p 0 = ∅ := rfl

@[simp]
theorem daggerPrefix_succ (G : LayeredDAG ι) (w : ι → ℝ) (α : ℝ) (p : ι → ℝ) (d : ℕ) :
    daggerPrefix G w α p (d + 1) = daggerLevelStep G w α p d (daggerPrefix G w α p d) := rfl

/-- The cumulative rejection sets `daggerPrefix G w α p d` grow monotonically with `d`. -/
theorem daggerPrefix_mono (G : LayeredDAG ι) (w : ι → ℝ) (α : ℝ) (p : ι → ℝ) {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) : daggerPrefix G w α p d₁ ⊆ daggerPrefix G w α p d₂ := by
  induction d₂, hd using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ k _ ih => exact ih.trans (subset_daggerLevelStep G w α p k _)

/-- Depth invariant: every vertex in `daggerPrefix G w α p d` has depth strictly less than `d`. -/
theorem depth_lt_of_mem_daggerPrefix (G : LayeredDAG ι) (w : ι → ℝ) (α : ℝ) (p : ι → ℝ)
    {d : ℕ} {v : ι} (hv : v ∈ daggerPrefix G w α p d) : G.depth v < d := by
  induction d with
  | zero => simp at hv
  | succ k ih =>
    rw [daggerPrefix_succ, daggerLevelStep_def, Finset.mem_union] at hv
    rcases hv with hv_prev | hv_new
    · exact (ih hv_prev).trans (Nat.lt_succ_self k)
    · have hv_c := daggerPruneStep_iterate_subset _ _ w α p _ hv_new
      rw [mem_daggerCandidates_iff] at hv_c; omega

/-- Weighted DAGGER rejection set across all layers `0, ..., G.maxDepth - 1`. -/
noncomputable def daggerWeightedRejectionSet (G : LayeredDAG ι) (w : ι → ℝ) (α : ℝ)
    (p : ι → ℝ) : Finset ι :=
  daggerPrefix G w α p G.maxDepth

/-- Definitional equality for `daggerWeightedRejectionSet`. -/
theorem daggerWeightedRejectionSet_def (G : LayeredDAG ι) (w : ι → ℝ) (α : ℝ) (p : ι → ℝ) :
    daggerWeightedRejectionSet G w α p = daggerPrefix G w α p G.maxDepth := rfl

/-- Equivalence between `daggerWeightedRejectionSet` and a left fold over `List.range`. -/
theorem daggerWeightedRejectionSet_eq_foldl (G : LayeredDAG ι) (w : ι → ℝ) (α : ℝ)
    (p : ι → ℝ) :
    daggerWeightedRejectionSet G w α p =
      (List.range G.maxDepth).foldl (fun R d ↦ daggerLevelStep G w α p d R) ∅ := by
  suffices ∀ d, daggerPrefix G w α p d =
      (List.range d).foldl (fun R l ↦ daggerLevelStep G w α p l R) ∅ from this G.maxDepth
  intro d; induction d with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]; rfl

/-- Canonical DAGGER rejection set using normalized leaf-flow weights `dagNormWeight G`. -/
noncomputable def daggerRejectionSet (G : LayeredDAG ι) (α : ℝ) (p : ι → ℝ) : Finset ι :=
  daggerWeightedRejectionSet G (dagNormWeight G) α p

/-- Definitional equality for `daggerRejectionSet`. -/
theorem daggerRejectionSet_def (G : LayeredDAG ι) (α : ℝ) (p : ι → ℝ) :
    daggerRejectionSet G α p = daggerWeightedRejectionSet G (dagNormWeight G) α p := rfl

private theorem le_of_mem_daggerPrefix (G : LayeredDAG ι) {w : ι → ℝ} {α : ℝ} (hα : 0 ≤ α)
    (hw : ∀ v, 0 ≤ w v) (p : ι → ℝ) :
    ∀ d {v : ι}, v ∈ daggerPrefix G w α p d →
      p v ≤ α * w v * ((#(daggerPrefix G w α p d) : ℝ) / (harmonic (Fintype.card ι) : ℝ)) := by
  intro d; induction d with
  | zero => simp
  | succ k ih =>
    intro v hv
    set Rprev := daggerPrefix G w α p k
    set C := daggerCandidates G k Rprev
    set S := (daggerPruneStep C #Rprev w α p)^[#C] C
    have hdisj : Disjoint Rprev S := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      have hlt := depth_lt_of_mem_daggerPrefix G w α p hz1
      have heq := ((mem_daggerCandidates_iff G k Rprev z).mp
        (daggerPruneStep_iterate_subset C #Rprev w α p #C hz2)).1
      omega
    have hcard : #(daggerLevelStep G w α p k Rprev) = #Rprev + #S :=
      Finset.card_union_of_disjoint hdisj
    rw [daggerPrefix_succ] at hv ⊢
    rcases Finset.mem_union.mp hv with hv_prev | hv_new
    · have hle_c := Finset.card_le_card (subset_daggerLevelStep G w α p k Rprev)
      exact (ih hv_prev).trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_c) (harmonic_nonneg _))
        (mul_nonneg hα (hw v)))
    · have hfix : S = daggerPruneStep C #Rprev w α p S :=
        (daggerPruneStep_iterate_fixed #Rprev hα (fun u _ ↦ hw u) p).symm
      have hbound := ((mem_daggerPruneStep_iff C #Rprev w α p S v).mp (hfix ▸ hv_new)).2
      rw [hcard, Nat.cast_add]; exact hbound

/-- Reshaped fixed-point threshold property of `daggerWeightedRejectionSet`. -/
theorem le_of_mem_daggerWeightedRejectionSet (G : LayeredDAG ι) {w : ι → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (hw : ∀ v, 0 ≤ w v) (p : ι → ℝ) {v : ι}
    (hv : v ∈ daggerWeightedRejectionSet G w α p) :
    p v ≤ α * w v *
      ((#(daggerWeightedRejectionSet G w α p) : ℝ) / (harmonic (Fintype.card ι) : ℝ)) :=
  le_of_mem_daggerPrefix G hα hw p G.maxDepth hv

/-- Reshaped fixed-point threshold property of `daggerRejectionSet`. -/
theorem le_of_mem_daggerRejectionSet (G : LayeredDAG ι) {α : ℝ} (hα : 0 ≤ α) (p : ι → ℝ)
    {v : ι} (hv : v ∈ daggerRejectionSet G α p) :
    p v ≤ α * dagNormWeight G v *
      ((#(daggerRejectionSet G α p) : ℝ) / (harmonic (Fintype.card ι) : ℝ)) :=
  le_of_mem_daggerWeightedRejectionSet G hα (dagNormWeight_nonneg G) p hv

/-- Hereditary ancestor closure of `daggerWeightedRejectionSet`: if `v` is rejected and
`u ∈ G.parents v`, then `u` is also rejected. -/
theorem mem_daggerWeightedRejectionSet_of_parent (G : LayeredDAG ι) (w : ι → ℝ) (α : ℝ)
    (p : ι → ℝ) {u v : ι} (hv : v ∈ daggerWeightedRejectionSet G w α p)
    (huv : u ∈ G.parents v) : u ∈ daggerWeightedRejectionSet G w α p := by
  suffices ∀ d {x y : ι}, y ∈ daggerPrefix G w α p d → x ∈ G.parents y →
      x ∈ daggerPrefix G w α p d from this G.maxDepth hv huv
  intro d; induction d with
  | zero => simp
  | succ k ih =>
    intro x y hy hxy
    rw [daggerPrefix_succ, daggerLevelStep_def, Finset.mem_union] at hy
    rcases hy with hy_prev | hy_new
    · exact subset_daggerLevelStep G w α p k _ (ih hy_prev hxy)
    · have hy_c := daggerPruneStep_iterate_subset _ _ w α p _ hy_new
      exact subset_daggerLevelStep G w α p k _ (((mem_daggerCandidates_iff G k _ y).mp hy_c).2 hxy)

/-- Hereditary ancestor closure of `daggerRejectionSet`. -/
theorem mem_daggerRejectionSet_of_parent (G : LayeredDAG ι) (α : ℝ) (p : ι → ℝ) {u v : ι}
    (hv : v ∈ daggerRejectionSet G α p) (huv : u ∈ G.parents v) :
    u ∈ daggerRejectionSet G α p :=
  mem_daggerWeightedRejectionSet_of_parent G (dagNormWeight G) α p hv huv

/-- Coordinatewise measurability of `P` implies measurability of `daggerWeightedRejectionSet`. -/
theorem measurable_daggerWeightedRejectionSet [MeasurableSpace 𝒳] (G : LayeredDAG ι)
    (w : ι → ℝ) (α : ℝ) {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ daggerWeightedRejectionSet G w α (fun i ↦ P i x) := by
  suffices ∀ d, Measurable fun x ↦ daggerPrefix G w α (fun i ↦ P i x) d from this G.maxDepth
  intro d; induction d with
  | zero => exact measurable_const
  | succ k ih =>
    have hstep (R₀ : Finset ι) :
        Measurable fun x ↦ daggerLevelStep G w α (fun i ↦ P i x) k R₀ :=
      (measurable_of_finset_codomain fun S : Finset ι ↦ R₀ ∪ S).comp
        (measurable_daggerPruneStep_iterate (daggerCandidates G k R₀) #R₀ w α hP
          #(daggerCandidates G k R₀))
    rw [measurable_finset_iff]; intro v
    refine measurableSet_setOfPred.mp ?_
    have hset : {x | v ∈ daggerPrefix G w α (fun i ↦ P i x) (k + 1)} =
        ⋃ R₀ : Finset ι, ({x | daggerPrefix G w α (fun i ↦ P i x) k = R₀} ∩
          {x | v ∈ daggerLevelStep G w α (fun i ↦ P i x) k R₀}) := by
      ext x; simp only [daggerPrefix_succ, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun hv ↦ ⟨_, rfl, hv⟩, fun ⟨_, hR, hv⟩ ↦ hR.symm ▸ hv⟩
    rw [hset]
    refine MeasurableSet.iUnion fun R₀ ↦
      (ih (Set.Finite.measurableSet (Set.finite_singleton R₀))).inter
        (measurableSet_setOfPred.mpr ((measurable_finset_iff.mp (hstep R₀)) v))

/-- Coordinatewise measurability of `P` implies measurability of `daggerRejectionSet`. -/
theorem measurable_daggerRejectionSet [MeasurableSpace 𝒳] (G : LayeredDAG ι) (α : ℝ)
    {P : ι → 𝒳 → ℝ} (hP : ∀ i, Measurable (P i)) :
    Measurable fun x ↦ daggerRejectionSet G α (fun i ↦ P i x) :=
  measurable_daggerWeightedRejectionSet G (dagNormWeight G) α hP

/-- Weighted DAGGER FDR control under arbitrary dependence. -/
theorem fdr_daggerWeightedRejectionSet_le [MeasurableSpace 𝒳] (G : LayeredDAG ι)
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {w : ι → ℝ} (hw : ∀ v, 0 ≤ w v) {α : ℝ} (hα : 0 ≤ α)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_unif : ∀ i ∈ trueNulls H μ, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    fdr H μ (fun x ↦ daggerWeightedRejectionSet G w α (fun i ↦ P i x)) ≤
      α * ∑ i ∈ trueNulls H μ, w i := by
  refine reshapedFdr_le H (measurable_daggerWeightedRejectionSet G w α hP_meas) hα
    (fun i _ ↦ hw i) (fun i _ ↦ hP_meas i) hP_unif fun x i hi ↦ ?_
  exact (le_of_mem_daggerWeightedRejectionSet G hα hw (fun j ↦ P j x)
    (Finset.mem_inter.mp hi).1).trans_eq (by ring)

/-- True-null weight-adaptive FDR bound for `daggerRejectionSet` under arbitrary dependence. -/
theorem fdr_daggerRejectionSet_le_sum [MeasurableSpace 𝒳] (G : LayeredDAG ι)
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 ≤ α)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_unif : ∀ i ∈ trueNulls H μ, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    fdr H μ (fun x ↦ daggerRejectionSet G α (fun i ↦ P i x)) ≤
      α * ∑ i ∈ trueNulls H μ, dagNormWeight G i :=
  fdr_daggerWeightedRejectionSet_le G H (dagNormWeight_nonneg G) hα hP_meas hP_unif

/-- Canonical DAGGER FDR control under arbitrary dependence (Ramdas--Chen--Wainwright--Jordan
2019): `fdr H μ (x ↦ daggerRejectionSet G α (P · x)) ≤ α`. -/
theorem fdr_daggerRejectionSet_le [MeasurableSpace 𝒳] (G : LayeredDAG ι)
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 ≤ α)
    {P : ι → 𝒳 → ℝ} (hP_meas : ∀ i, Measurable (P i))
    (hP_unif : ∀ i ∈ trueNulls H μ, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) :
    fdr H μ (fun x ↦ daggerRejectionSet G α (fun i ↦ P i x)) ≤ α := by
  refine (fdr_daggerRejectionSet_le_sum G H hα hP_meas hP_unif).trans ?_
  have hsub : ∑ i ∈ trueNulls H μ, dagNormWeight G i ≤ 1 :=
    (Finset.sum_le_univ_sum_of_nonneg (dagNormWeight_nonneg G)).trans (sum_dagNormWeight_le_one G)
  exact (mul_le_mul_of_nonneg_left hsub hα).trans_eq (mul_one α)

end Dagger

/-! ### Concrete `[Nontrivial]` non-vacuity witness on a 3-node 2-level DAG -/

/-- Explicit 3-node, 2-level `LayeredDAG` on `Fin 3` with root `0` at depth `0` and children
`1, 2` of `0` at depth `1`. -/
def daggerWitnessDAG : LayeredDAG (Fin 3) where
  parents v := if v = 0 then ∅ else {0}
  depth v := if v = 0 then 0 else 1
  maxDepth := 2
  depth_lt_maxDepth v := by split_ifs <;> omega
  depth_parent_lt {u v} huv := by split_ifs at huv ⊢ <;> simp_all

/-- Concrete `[Nontrivial]` non-vacuity witness on `daggerWitnessDAG` demonstrating partial
rejection, root-gating ancestor heredity separating `daggerRejectionSet` from `byRejectionSet`, and
FDR control under comonotonic (`P 1 = P 2`) superuniform null `p`-values. -/
theorem daggerWitness_fdr_le :
    Nontrivial (Fin 3) ∧
      daggerRejectionSet daggerWitnessDAG (11 / 12) ![0, 1 / 4, 1] = {0, 1} ∧
      daggerRejectionSet daggerWitnessDAG (11 / 12) ![1, 0, 0] = ∅ ∧
      byRejectionSet (11 / 12) (![1, 0, 0] : Fin 3 → ℝ) = {1, 2} ∧
      ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ)
        (H : Fin 3 → Set (Measure ℝ)) (P : Fin 3 → ℝ → ℝ),
        (∀ i, Measurable (P i)) ∧ trueNulls H μ = {1, 2} ∧ P 1 = P 2 ∧
        (∀ i ∈ trueNulls H μ, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u) ∧
        0 < μ.real {x | (daggerRejectionSet daggerWitnessDAG (11 / 12) (fun i ↦ P i x)).Nonempty} ∧
        fdr H μ (fun x ↦ daggerRejectionSet daggerWitnessDAG (11 / 12) (fun i ↦ P i x)) ≤
          11 / 12 := by
  have hH3 : (harmonic (Fintype.card (Fin 3)) : ℝ) = 11 / 6 := by
    rw [Fintype.card_fin]; norm_num [harmonic_succ]
  have hch0 : daggerWitnessDAG.children 0 = {1, 2} := by decide
  have hch1 : daggerWitnessDAG.children 1 = ∅ := by decide
  have hch2 : daggerWitnessDAG.children 2 = ∅ := by decide
  have hlw1 : dagLeafWeight daggerWitnessDAG 1 = 1 := dagLeafWeight_of_children_eq_empty _ hch1
  have hlw2 : dagLeafWeight daggerWitnessDAG 2 = 1 := dagLeafWeight_of_children_eq_empty _ hch2
  have hlw0 : dagLeafWeight daggerWitnessDAG 0 = 2 := by
    rw [dagLeafWeight_def]; simp only [hch0]
    have hne : ({1, 2} : Finset (Fin 3)) ≠ ∅ := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, Finset.sum_pair (by decide)]
    have hp1 : #(daggerWitnessDAG.parents 1) = 1 := by decide
    have hp2 : #(daggerWitnessDAG.parents 2) = 1 := by decide
    rw [hlw1, hlw2, hp1, hp2]; norm_num
  have hsum_lw : ∑ w : Fin 3, dagLeafWeight daggerWitnessDAG w = 4 := by
    rw [Fin.sum_univ_three, hlw0, hlw1, hlw2]; norm_num
  have hnw0 : dagNormWeight daggerWitnessDAG 0 = 1 / 2 := by
    rw [dagNormWeight_def, hlw0, hsum_lw]; norm_num
  have hnw1 : dagNormWeight daggerWitnessDAG 1 = 1 / 4 := by
    rw [dagNormWeight_def, hlw1, hsum_lw]
  have hnw2 : dagNormWeight daggerWitnessDAG 2 = 1 / 4 := by
    rw [dagNormWeight_def, hlw2, hsum_lw]
  have hcand0 : daggerCandidates daggerWitnessDAG 0 ∅ = {0} := by decide
  have hrej1 : daggerRejectionSet daggerWitnessDAG (11 / 12) ![0, 1 / 4, 1] = {0, 1} := by
    change daggerPrefix daggerWitnessDAG (dagNormWeight daggerWitnessDAG) (11 / 12)
      ![0, 1 / 4, 1] 2 = {0, 1}
    have hp0 : daggerPrefix daggerWitnessDAG (dagNormWeight daggerWitnessDAG) (11 / 12)
        ![0, 1 / 4, 1] 1 = {0} := by
      rw [daggerPrefix_succ, daggerPrefix_zero, daggerLevelStep_def, hcand0]
      simp only [Finset.card_empty, Finset.card_singleton, Function.iterate_one, Finset.empty_union]
      ext v; simp only [mem_daggerPruneStep_iff, Finset.mem_singleton, hH3]
      fin_cases v <;> norm_num [hnw0]
    have hcand1 : daggerCandidates daggerWitnessDAG 1 {0} = {1, 2} := by decide
    have hcard12 : #({1, 2} : Finset (Fin 3)) = 2 := by decide
    rw [daggerPrefix_succ, hp0, daggerLevelStep_def, hcand1, Finset.card_singleton, hcard12]
    have hs1 : daggerPruneStep {1, 2} 1 (dagNormWeight daggerWitnessDAG) (11 / 12)
        ![0, 1 / 4, 1] {1, 2} = {1} := by
      ext v; simp only [mem_daggerPruneStep_iff, hcard12, hH3, Finset.mem_singleton,
        Finset.mem_insert]
      fin_cases v <;> norm_num [hnw1, hnw2]
    have hs2 : daggerPruneStep {1, 2} 1 (dagNormWeight daggerWitnessDAG) (11 / 12)
        ![0, 1 / 4, 1] {1} = {1} := by
      ext v; simp only [mem_daggerPruneStep_iff, Finset.card_singleton, hH3, Finset.mem_singleton,
        Finset.mem_insert]
      fin_cases v <;> norm_num [hnw1, hnw2]
    rw [Function.iterate_succ_apply, Function.iterate_one, hs1, hs2]; decide
  have hrej2 : daggerRejectionSet daggerWitnessDAG (11 / 12) ![1, 0, 0] = ∅ := by
    change daggerPrefix daggerWitnessDAG (dagNormWeight daggerWitnessDAG) (11 / 12)
      ![1, 0, 0] 2 = ∅
    have hp0 : daggerPrefix daggerWitnessDAG (dagNormWeight daggerWitnessDAG) (11 / 12)
        ![1, 0, 0] 1 = ∅ := by
      rw [daggerPrefix_succ, daggerPrefix_zero, daggerLevelStep_def, hcand0]
      simp only [Finset.card_empty, Finset.card_singleton, Function.iterate_one, Finset.empty_union]
      ext v; simp only [mem_daggerPruneStep_iff, Finset.mem_singleton, hH3, Finset.notMem_empty,
        iff_false]
      fin_cases v <;> norm_num [hnw0]
    have hcand1_empty : daggerCandidates daggerWitnessDAG 1 ∅ = ∅ := by decide
    rw [daggerPrefix_succ, hp0, daggerLevelStep_def, hcand1_empty]; simp
  have hby : byRejectionSet (11 / 12) (![1, 0, 0] : Fin 3 → ℝ) = {1, 2} := by
    classical
    have hτ2 : byThreshold (Fin 3) (11 / 12) 2 = 1 / 3 := by
      rw [byThreshold_eq, hH3, Fintype.card_fin]; norm_num
    have hτ3 : byThreshold (Fin 3) (11 / 12) 3 = 1 / 2 := by
      rw [byThreshold_eq, hH3, Fintype.card_fin]; norm_num
    have hge : 2 ≤ byCount (11 / 12) (![1, 0, 0] : Fin 3 → ℝ) := by
      refine le_stepUpCount_of_le_card_filter _ _ (by omega) (by simp) ?_
      have hsub : ({1, 2} : Finset (Fin 3)) ⊆ Finset.univ.filter fun i : Fin 3 ↦
          (![1, 0, 0] : Fin 3 → ℝ) i ≤ byThreshold (Fin 3) (11 / 12) 2 := by
        intro i hi; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ i, ?_⟩
        rw [hτ2]; fin_cases i <;> simp_all
      exact (by decide : 2 ≤ #({1, 2} : Finset (Fin 3))).trans (Finset.card_le_card hsub)
    have hle : byCount (11 / 12) (![1, 0, 0] : Fin 3 → ℝ) ≤ 2 := by
      by_contra hgt
      have hle3 : byCount (11 / 12) (![1, 0, 0] : Fin 3 → ℝ) ≤ 3 := by
        simpa [byCount_def, bhCount_def] using stepUpCount_le_card _ (![1, 0, 0] : Fin 3 → ℝ)
      have heq3 : stepUpCount (byThreshold (Fin 3) (11 / 12)) (![1, 0, 0] : Fin 3 → ℝ) = 3 := by
        change byCount (11 / 12) (![1, 0, 0] : Fin 3 → ℝ) = 3; omega
      have hfilt := stepUpCount_le_card_filter_of_pos (byThreshold (Fin 3) (11 / 12))
        (![1, 0, 0] : Fin 3 → ℝ) (by rw [heq3]; omega)
      rw [heq3] at hfilt
      have hsub : (Finset.univ.filter fun i : Fin 3 ↦
          (![1, 0, 0] : Fin 3 → ℝ) i ≤ byThreshold (Fin 3) (11 / 12) 3) ⊆ {1, 2} := by
        intro i hi; rw [Finset.mem_filter, hτ3] at hi
        fin_cases i
        · norm_num at hi
        · simp
        · simp
      have hcard_le := (Finset.card_le_card hsub).trans_eq
        (by decide : #({1, 2} : Finset (Fin 3)) = 2)
      exact absurd (hfilt.trans hcard_le) (by omega)
    have hcnt : byCount (11 / 12) (![1, 0, 0] : Fin 3 → ℝ) = 2 := le_antisymm hle hge
    ext i
    rw [byRejectionSet_def, bhRejectionSet_def, mem_stepUpSet_iff, ← bhCount_def, ← byCount_def,
      hcnt, ← byThreshold_def, hτ2]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    fin_cases i <;> norm_num
  have hP_meas (i : Fin 3) : Measurable (fun x : ℝ ↦ if i = 0 then (0 : ℝ) else x) := by
    by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte]
    · exact measurable_const
    · exact measurable_id
  have hP_unif (i : Fin 3) (hi : i ∈ trueNulls (fun j : Fin 3 ↦
        if j = 0 then ∅ else {uniformUnitIntervalMeasure}) uniformUnitIntervalMeasure)
      (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      uniformUnitIntervalMeasure.real {x : ℝ | (if i = 0 then (0 : ℝ) else x) ≤ u} ≤ u := by
    have hi0 : i ≠ 0 := fun h0 ↦ by subst h0; simp [mem_trueNulls_iff] at hi
    simp only [hi0, ↓reduceIte]
    exact (uniformUnitIntervalMeasure_real_Iic hu).le
  refine ⟨inferInstance, hrej1, hrej2, hby, uniformUnitIntervalMeasure, inferInstance,
    (fun i ↦ if i = 0 then ∅ else {uniformUnitIntervalMeasure}),
    (fun i x ↦ if i = 0 then 0 else x), hP_meas, ?_, ?_, hP_unif, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [mem_trueNulls_iff]
  · ext x; simp
  · have hsub : Set.Iic (1 / 4 : ℝ) ⊆
        {x : ℝ | (daggerRejectionSet daggerWitnessDAG (11 / 12)
          (fun i : Fin 3 ↦ if i = 0 then 0 else x)).Nonempty} := by
      intro x _; refine ⟨0, ?_⟩
      refine daggerPrefix_mono daggerWitnessDAG (dagNormWeight daggerWitnessDAG) (11 / 12) _
        (by decide : 1 ≤ daggerWitnessDAG.maxDepth) ?_
      rw [daggerPrefix_succ, daggerPrefix_zero, daggerLevelStep_def, hcand0]
      simp only [Finset.card_empty, Finset.card_singleton, Function.iterate_one,
        Finset.empty_union, mem_daggerPruneStep_iff, Finset.mem_singleton, true_and, ↓reduceIte,
        hnw0, hH3]
      norm_num
    have hle_m := measureReal_mono (μ := uniformUnitIntervalMeasure) hsub
    have hq := uniformUnitIntervalMeasure_real_Iic (u := 1 / 4) ⟨by norm_num, by norm_num⟩
    linarith
  · exact fdr_daggerRejectionSet_le daggerWitnessDAG _ (by norm_num) hP_meas hP_unif

end Statistics
