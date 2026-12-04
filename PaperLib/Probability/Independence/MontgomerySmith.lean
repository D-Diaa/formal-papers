module

public import PaperLib.Probability.Independence.HoffmannJorgensen

import PaperLib.Probability.Independence.BorelCantelli

/-!
# Countable Empirical-Supremum Transfers and Montgomery–Smith's Maximal Inequality

Monotone finite-subfamily transfers of maximal inequalities to countable empirical suprema, together
with Montgomery–Smith's maximal inequality for partial sums of independent and identically
distributed random vectors in second-countable Borel-measurable real seminormed spaces (and its
countable empirical-supremum counterpart).

## Main declarations

- `ProbabilityTheory.measureReal_maxPartialSup_gt_three_mul_add_le`,
  `ProbabilityTheory.integrable_maxPartialSup_of_integrable_maxSingleSup`,
  `ProbabilityTheory.integral_maxPartialSup_le`,
  `ProbabilityTheory.integral_partialSup_le`: Hoffmann–Jørgensen tail and $L^1$ maximal inequalities
  for countable-class empirical suprema `maxPartialSup` and `partialSup`.
- `ProbabilityTheory.measureReal_maxPartialNorm_gt_le_eighteen_mul`,
  `ProbabilityTheory.measureReal_maxPartialNorm_ge_le_eighteen_mul`,
  `ProbabilityTheory.measureReal_maxPartialNorm_gt_le_thirty_mul`,
  `ProbabilityTheory.measureReal_maxPartialNorm_ge_le_thirty_mul`: Montgomery–Smith's maximal
  inequalities for mutually independent identically distributed random vectors in a real seminormed
  space.
- `ProbabilityTheory.measureReal_maxPartialSup_gt_le_eighteen_mul`,
  `ProbabilityTheory.measureReal_maxPartialSup_ge_le_eighteen_mul`,
  `ProbabilityTheory.measureReal_maxPartialSup_gt_le_thirty_mul`,
  `ProbabilityTheory.measureReal_maxPartialSup_ge_le_thirty_mul`: Montgomery–Smith's maximal
  inequalities for countable empirical suprema of i.i.d. observations.
- `ProbabilityTheory.exists_non_identDistrib_montgomerySmith_counterexample`,
  `ProbabilityTheory.exists_empirical_supremum_witness`: necessity of identical distribution in
  Montgomery–Smith's inequality and nontrivial countable empirical-supremum realization.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

section EmpiricalSuprema

private lemma exists_finset_exhaustion (ι : Type*) [Countable ι] :
    ∃ s : ℕ → Finset ι, Monotone s ∧ (⋃ m, (s m : Set ι)) = Set.univ := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    exact ⟨fun _ ↦ ∅, monotone_const, Set.eq_univ_of_forall isEmptyElim⟩
  | inr _ =>
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    refine ⟨fun m ↦ (Finset.range (m + 1)).image e, fun a b hab ↦ Finset.image_subset_image
      (Finset.range_mono (Nat.add_le_add_right hab 1)), Set.eq_univ_of_forall fun j ↦ ?_⟩
    obtain ⟨m, rfl⟩ := he j
    exact mem_iUnion.mpr ⟨m, Finset.mem_coe.mpr
      (Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self m)))⟩

private lemma csup_exhaustion_tendsto {ι : Type*} {s : ℕ → Finset ι} (hmono : Monotone s)
    (hcov : (⋃ m, (s m : Set ι)) = Set.univ) {g : ι → ℝ} (hg_nn : ∀ j, 0 ≤ g j)
    (hbdd : BddAbove (range g)) :
    (∀ m, (⨆ j : s m, g j.1) ≤ ⨆ j : ι, g j) ∧
      Monotone (fun m ↦ ⨆ j : s m, g j.1) ∧
      Tendsto (fun m ↦ ⨆ j : s m, g j.1) atTop (𝓝 (⨆ j : ι, g j)) := by
  have hb (m : ℕ) : BddAbove (range fun j : s m ↦ g j.1) := by
    obtain ⟨C, hC⟩ := hbdd; exact ⟨C, by rintro _ ⟨j, rfl⟩; exact hC ⟨j.1, rfl⟩⟩
  have hle (m : ℕ) : (⨆ j : s m, g j.1) ≤ ⨆ j : ι, g j :=
    Real.iSup_le (fun j ↦ le_ciSup hbdd j.1) (Real.iSup_nonneg hg_nn)
  have hm : Monotone (fun m ↦ ⨆ j : s m, g j.1) := fun m₁ m₂ h₁₂ ↦
    Real.iSup_le (fun j ↦ le_ciSup (hb m₂) ⟨j.1, hmono h₁₂ j.2⟩)
      (Real.iSup_nonneg fun j ↦ hg_nn j.1)
  refine ⟨hle, hm, tendsto_atTop_nhds.mpr fun U hU hopen ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen _ hU
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    refine ⟨0, fun m _ ↦ hball ?_⟩
    have : IsEmpty (s m) := ⟨fun j ↦ isEmptyElim j.1⟩
    simp [hε]
  | inr _ =>
    obtain ⟨_, ⟨j₀, rfl⟩, hj₀⟩ := exists_lt_of_lt_csSup (range_nonempty g) (sub_lt_self _ hε)
    obtain ⟨m₀, hm₀⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ j₀)
    refine ⟨m₀, fun m hm_ge ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hle m))]
    have hj_le : g j₀ ≤ ⨆ j : s m, g j.1 :=
      (le_ciSup (hb m₀) ⟨j₀, Finset.mem_coe.mp hm₀⟩).trans (hm hm_ge)
    have : ⨆ j : ι, g j = sSup (range g) := rfl
    linarith

private lemma finset_sup'_tendsto {α : Type*} (t : Finset α) (ht : t.Nonempty)
    (u : ℕ → α → ℝ) (v : α → ℝ)
    (hlim : ∀ a ∈ t, Tendsto (fun m ↦ u m a) atTop (𝓝 (v a))) :
    Tendsto (fun m ↦ t.sup' ht (u m)) atTop (𝓝 (t.sup' ht v)) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact absurd ht Finset.not_nonempty_empty
  | insert a t _ ih =>
    by_cases hte : t.Nonempty
    · simp_rw [Finset.sup'_insert hte]
      exact (hlim a (Finset.mem_insert_self a t)).max
        (ih hte fun b hb ↦ hlim b (Finset.mem_insert_of_mem hb))
    · rcases Finset.not_nonempty_iff_eq_empty.mp hte with rfl
      simpa using hlim a (Finset.mem_insert_self a ∅)

private lemma exists_empirical_finset_approx {n : ℕ} {ι Ω S : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω}
    {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {X : Fin n → Ω → S}
    (hbdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (range fun j : ι ↦ |f j (X i ω)|)) :
    ∃ s : ℕ → Finset ι,
      let Y (m : ℕ) : Fin n → Ω → (s m → ℝ) := fun i ω j ↦ f j.1 (X i ω)
      (∀ m j, Measurable (fun x : S ↦ (fun j' : s m ↦ f j'.1 x) j)) ∧
      ∀ᵐ ω ∂μ,
        (∀ m, maxPartialNorm (Y m) ω ≤ maxPartialSup f X ω) ∧
        (∀ m k, ‖∑ i : Fin n with i.1 < k, Y m i ω‖ ≤ partialSup f X k ω) ∧
        (∀ m, maxSingleNorm (Y m) ω ≤ maxSingleSup f X ω) ∧
        Monotone (fun m ↦ maxPartialNorm (Y m) ω) ∧
        (∀ k, Monotone (fun m ↦ ‖∑ i : Fin n with i.1 < k, Y m i ω‖)) ∧
        Monotone (fun m ↦ maxSingleNorm (Y m) ω) ∧
        Tendsto (fun m ↦ maxPartialNorm (Y m) ω) atTop (𝓝 (maxPartialSup f X ω)) ∧
        (∀ k, Tendsto (fun m ↦ ‖∑ i : Fin n with i.1 < k, Y m i ω‖) atTop
          (𝓝 (partialSup f X k ω))) ∧
        Tendsto (fun m ↦ maxSingleNorm (Y m) ω) atTop (𝓝 (maxSingleSup f X ω)) := by
  obtain ⟨s, hs_mono, hs_cov⟩ := exists_finset_exhaustion ι
  refine ⟨s, ?_⟩
  intro Y
  refine ⟨fun m j ↦ hf j.1, ?_⟩
  filter_upwards [ae_all_iff.mpr hbdd] with ω hω
  have hpi_sup (m : ℕ) (v : s m → ℝ) : ‖v‖ = ⨆ j : s m, |v j| := by
    rw [Pi.norm_def]
    cases isEmpty_or_nonempty (s m) with
    | inl _ => simp
    | inr _ =>
      apply le_antisymm
      · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
          (fun j : s m ↦ ‖v j‖₊)
        have hb : BddAbove (range fun j : s m ↦ |v j|) := (Set.finite_range _).bddAbove
        rw [hj₀, coe_nnNorm, Real.norm_eq_abs]
        exact le_ciSup hb j₀
      · refine Real.iSup_le (fun j ↦ ?_) (NNReal.coe_nonneg _)
        have hj : ‖v j‖₊ ≤ Finset.univ.sup fun k : s m ↦ ‖v k‖₊ :=
          Finset.le_sup (f := fun k : s m ↦ ‖v k‖₊) (Finset.mem_univ j)
        exact (by simpa [coe_nnNorm, Real.norm_eq_abs] using NNReal.coe_le_coe.mpr hj)
  have hnorm_sum (m k : ℕ) :
      ‖∑ i : Fin n with i.1 < k, Y m i ω‖ =
        ⨆ j : s m, |∑ i : Fin n with i.1 < k, f j.1 (X i ω)| := by
    rw [hpi_sup m]
    exact congrArg iSup (funext fun j ↦ by simp [Y, Finset.sum_apply])
  have hnorm_single (m : ℕ) (i : Fin n) : ‖Y m i ω‖ = ⨆ j : s m, |f j.1 (X i ω)| :=
    hpi_sup m (Y m i ω)
  have hbdd_sum (k : ℕ) :
      BddAbove (range fun j : ι ↦ |∑ i : Fin n with i.1 < k, f j (X i ω)|) := by
    choose C hC using fun i : Fin n ↦ hω i
    refine ⟨∑ i : Fin n with i.1 < k, C i, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hC i ⟨j, rfl⟩)
  have hpart (k : ℕ) := csup_exhaustion_tendsto hs_mono hs_cov (fun _ ↦ abs_nonneg _) (hbdd_sum k)
  have hsing (i : Fin n) := csup_exhaustion_tendsto hs_mono hs_cov (fun _ ↦ abs_nonneg _) (hω i)
  refine ⟨fun m ↦ ?_, fun m k ↦ ?_, fun m ↦ ?_, fun m₁ m₂ h₁₂ ↦ ?_, fun k m₁ m₂ h₁₂ ↦ ?_,
    fun m₁ m₂ h₁₂ ↦ ?_, ?_, fun k ↦ ?_, ?_⟩
  · rw [maxPartialNorm_le_iff]; intro k hk
    rw [hnorm_sum]
    exact ((hpart k).1 m).trans
      (by rw [← partialSup_def]; exact partialSup_le_maxPartialSup f X ω hk)
  · rw [hnorm_sum, partialSup_def]; exact (hpart k).1 m
  · rw [maxSingleNorm_le_iff]
    exact ⟨maxSingleSup_nonneg f X ω, fun i ↦ by
      rw [hnorm_single]; exact ((hsing i).1 m).trans ((maxSingleSup_le_iff.mp le_rfl).2 i)⟩
  · rw [maxPartialNorm_le_iff]; intro k hk
    refine le_trans ?_ (norm_sum_lt_le_maxPartialNorm (Y m₂) ω hk)
    rw [hnorm_sum, hnorm_sum]; exact (hpart k).2.1 h₁₂
  · dsimp; rw [hnorm_sum, hnorm_sum]; exact (hpart k).2.1 h₁₂
  · rw [maxSingleNorm_le_iff]
    exact ⟨maxSingleNorm_nonneg (Y m₂) ω, fun i ↦ by
      refine le_trans ?_ (norm_le_maxSingleNorm (Y m₂) ω i)
      rw [hnorm_single, hnorm_single]; exact (hsing i).2.1 h₁₂⟩
  · simp_rw [maxPartialNorm_def, maxPartialSup_def]
    refine finset_sup'_tendsto _ _ _ _ fun k _ ↦ ?_
    simp_rw [hnorm_sum, partialSup_def]; exact (hpart k).2.2
  · simp_rw [hnorm_sum, partialSup_def]; exact (hpart k).2.2
  · simp_rw [maxSingleNorm_def, maxSingleSup_def]
    refine finset_sup'_tendsto _ _ _ _ fun o _ ↦ ?_
    cases o with
    | none => exact tendsto_const_nhds
    | some i => simp_rw [Option.elim_some, hnorm_single]; exact (hsing i).2.2

private lemma tendsto_measureReal_gt_of_monotone {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : ℕ → Ω → ℝ} {g_lim : Ω → ℝ}
    (hae : ∀ᵐ ω ∂μ, (∀ m, g m ω ≤ g_lim ω) ∧ Monotone (fun m ↦ g m ω) ∧
      Tendsto (fun m ↦ g m ω) atTop (𝓝 (g_lim ω))) (u : ℝ) :
    Tendsto (fun m ↦ μ.real {ω | u < g m ω}) atTop (𝓝 (μ.real {ω | u < g_lim ω})) := by
  let S : Set Ω := {ω | (∀ m, g m ω ≤ g_lim ω) ∧ Monotone (fun m ↦ g m ω) ∧
    Tendsto (fun m ↦ g m ω) atTop (𝓝 (g_lim ω))}
  let A : ℕ → Set Ω := fun m ↦ S ∩ {ω | u < g m ω}
  have hA_mono : Monotone A := fun m₁ m₂ h₁₂ ω ⟨hS, hlt⟩ ↦ ⟨hS, lt_of_lt_of_le hlt (hS.2.1 h₁₂)⟩
  have hA_eq (m : ℕ) : μ.real {ω | u < g m ω} = μ.real (A m) :=
    measureReal_congr (by filter_upwards [hae] with _ hω
                          exact ⟨fun h ↦ ⟨hω, h⟩, fun h ↦ h.2⟩)
  have hunion_ae : ({ω : Ω | u < g_lim ω} : Set Ω) =ᵐ[μ] ⋃ m : ℕ, A m := by
    filter_upwards [hae] with ω hω
    refine ⟨fun hlt ↦ ?_, fun hmem ↦ ?_⟩
    · obtain ⟨m, hm⟩ := ((tendsto_order.mp hω.2.2).1 u hlt).exists
      exact mem_iUnion.mpr ⟨m, hω, hm⟩
    · obtain ⟨m, _, hm⟩ := mem_iUnion.mp hmem
      exact lt_of_lt_of_le hm (hω.1 m)
  rw [measureReal_congr hunion_ae]
  simp_rw [hA_eq, measureReal_def]
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp (tendsto_measure_iUnion_atTop hA_mono)

/-- **Hoffmann–Jørgensen Tail Inequality** for countable-class empirical suprema of mutually
independent observations:
$\mu_{\mathbb{R}}(\{\max_{k \le n} \sup_{j \in \iota} |\sum_{i < k} f_j(X_i)| > 3t + s\}) \le
\mu_{\mathbb{R}}(\{\max_{i < n} \sup_{j \in \iota} |f_j(X_i)| > s\}) +
\mu_{\mathbb{R}}(\{\max_{k \le n} \sup_{j \in \iota} |\sum_{i < k} f_j(X_i)| > t\})^2$. -/
theorem measureReal_maxPartialSup_gt_three_mul_add_le {n : ℕ} {ι Ω S : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω}
    {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {X : Fin n → Ω → S} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hbdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (range fun j : ι ↦ |f j (X i ω)|)) (t s : ℝ) :
    μ.real {ω : Ω | 3 * t + s < maxPartialSup f X ω} ≤
      μ.real {ω : Ω | s < maxSingleSup f X ω} +
        (μ.real {ω : Ω | t < maxPartialSup f X ω}) ^ 2 := by
  have := hind.isProbabilityMeasure
  obtain ⟨s_exh, hφ_meas, hae⟩ := exists_empirical_finset_approx hf hbdd
  let Y : ∀ m : ℕ, Fin n → Ω → (s_exh m → ℝ) := fun m i ω j ↦ f j.1 (X i ω)
  have hφ (m : ℕ) : Measurable (fun (x : S) (j : s_exh m) ↦ f j.1 x) :=
    Measurable.of_eval fun j ↦ hφ_meas m j
  have hY_meas (m : ℕ) (i : Fin n) : AEMeasurable (Y m i) μ :=
    (hφ m).comp_aemeasurable (hX i)
  have hY_ind (m : ℕ) : iIndepFun (Y m) μ :=
    hind.comp (fun _ (x : S) (j : s_exh m) ↦ f j.1 x) fun _ ↦ hφ m
  have hae_M : ∀ᵐ ω ∂μ, (∀ m, maxPartialNorm (Y m) ω ≤ maxPartialSup f X ω) ∧
      Monotone (fun m ↦ maxPartialNorm (Y m) ω) ∧
      Tendsto (fun m ↦ maxPartialNorm (Y m) ω) atTop (𝓝 (maxPartialSup f X ω)) := by
    filter_upwards [hae] with ω hω; exact ⟨hω.1, hω.2.2.2.1, hω.2.2.2.2.2.2.1⟩
  have hae_N : ∀ᵐ ω ∂μ, (∀ m, maxSingleNorm (Y m) ω ≤ maxSingleSup f X ω) ∧
      Monotone (fun m ↦ maxSingleNorm (Y m) ω) ∧
      Tendsto (fun m ↦ maxSingleNorm (Y m) ω) atTop (𝓝 (maxSingleSup f X ω)) := by
    filter_upwards [hae] with ω hω; exact ⟨hω.2.2.1, hω.2.2.2.2.2.1, hω.2.2.2.2.2.2.2.2⟩
  refine le_of_tendsto_of_tendsto
    (tendsto_measureReal_gt_of_monotone hae_M (3 * t + s))
    ((tendsto_measureReal_gt_of_monotone hae_N s).add
      ((tendsto_measureReal_gt_of_monotone hae_M t).pow 2))
    (Eventually.of_forall fun m ↦
      measureReal_maxPartialNorm_gt_three_mul_add_le (hY_meas m) (hY_ind m) t s)

/-- If `maxSingleSup f X` is integrable and each coordinate envelope is a.e.-bounded above, then
`maxPartialSup f X` is integrable. -/
theorem integrable_maxPartialSup_of_integrable_maxSingleSup {n : ℕ} {ι Ω S : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω}
    {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {X : Fin n → Ω → S} (hX : ∀ i, AEMeasurable (X i) μ)
    (hbdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (range fun j : ι ↦ |f j (X i ω)|))
    (hInt : Integrable (maxSingleSup f X) μ) :
    Integrable (maxPartialSup f X) μ :=
  (hInt.const_mul (n : ℝ)).mono' (aemeasurable_maxPartialSup hf hX).aestronglyMeasurable
    (by filter_upwards [ae_all_iff.mpr hbdd] with ω hω
        rw [Real.norm_of_nonneg (maxPartialSup_nonneg f X ω)]
        exact maxPartialSup_le_mul_maxSingleSup hω)

/-- **Hoffmann–Jørgensen $L^1$ Inequality** for countable-class empirical suprema: if $t_0 \ge 0$
satisfies $\mu_{\mathbb{R}}(\{\max_{k \le n} \sup_{j \in \iota} |\sum_{i < k} f_j(X_i)| > t_0\})
\le 1/8$, then
$\int \max_{k \le n} \sup_{j \in \iota} |\sum_{i < k} f_j(X_i)|\,\mathrm{d}\mu \le
8\,(t_0 + \int \max_{i < n} \sup_{j \in \iota} |f_j(X_i)|\,\mathrm{d}\mu)$. -/
theorem integral_maxPartialSup_le {n : ℕ} {ι Ω S : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω}
    {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {X : Fin n → Ω → S} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hbdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (range fun j : ι ↦ |f j (X i ω)|))
    (hInt : Integrable (maxSingleSup f X) μ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hp : μ.real {ω : Ω | t₀ < maxPartialSup f X ω} ≤ 1 / 8) :
    ∫ ω, maxPartialSup f X ω ∂μ ≤ 8 * (t₀ + ∫ ω, maxSingleSup f X ω ∂μ) := by
  have := hind.isProbabilityMeasure
  linarith [integral_le_six_mul_add_eight_mul_of_tail
    (integrable_maxPartialSup_of_integrable_maxSingleSup hf hX hbdd hInt) hInt
    (Eventually.of_forall (maxPartialSup_nonneg f X))
    (Eventually.of_forall (maxSingleSup_nonneg f X)) ht₀ hp
    (fun t s _ _ ↦ measureReal_maxPartialSup_gt_three_mul_add_le hf hX hind hbdd t s)]

/-- **Hoffmann–Jørgensen $L^1$ Inequality** for the prefix empirical supremum `partialSup f X k`
at any horizon $k \le n$. -/
theorem integral_partialSup_le {n : ℕ} {ι Ω S : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω}
    {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {X : Fin n → Ω → S} (hX : ∀ i, AEMeasurable (X i) μ) (hind : iIndepFun X μ)
    (hbdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (range fun j : ι ↦ |f j (X i ω)|))
    (hInt : Integrable (maxSingleSup f X) μ) {k : ℕ} (hk : k ≤ n) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (hp : μ.real {ω : Ω | t₀ < maxPartialSup f X ω} ≤ 1 / 8) :
    ∫ ω, partialSup f X k ω ∂μ ≤ 8 * (t₀ + ∫ ω, maxSingleSup f X ω ∂μ) := by
  have hM_int := integrable_maxPartialSup_of_integrable_maxSingleSup hf hX hbdd hInt
  have hpart_int : Integrable (partialSup f X k) μ :=
    hM_int.mono' (aemeasurable_partialSup hf hX k).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (partialSup_nonneg f X k ω)]
        exact partialSup_le_maxPartialSup f X ω hk)
  exact (integral_mono hpart_int hM_int fun ω ↦ partialSup_le_maxPartialSup f X ω hk).trans
    (integral_maxPartialSup_le hf hX hind hbdd hInt ht₀ hp)

end EmpiricalSuprema

section MontgomerySmith

private lemma norm_le_add_two_mul_of_approx_additive {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {c : ℕ → E} {B C : ℝ} (hn : ‖c n‖ ≤ B)
    (hadd : ∀ j m : ℕ, j + m ≤ n → ‖c (j + m) - c j - c m‖ ≤ C) :
    ∀ k ≤ n, ‖c k‖ ≤ B + 2 * C := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hn
  have hC : 0 ≤ C := (norm_nonneg _).trans (hadd 0 0 (Nat.zero_le n))
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ :=
    (Finset.range (n + 1)).exists_max_image (fun k ↦ ‖c k‖) Finset.nonempty_range_add_one
  have hk₀_le : k₀ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀_mem)
  have hmax (k : ℕ) (hk : k ≤ n) : ‖c k‖ ≤ ‖c k₀‖ :=
    hk₀_max k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have h2_smul (v : E) : ‖v + v‖ = 2 * ‖v‖ := by
    rw [← two_smul ℝ v, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hk₀_bound : ‖c k₀‖ ≤ B + 2 * C := by
    by_cases hhalf : 2 * k₀ ≤ n
    · have h1 := hadd k₀ k₀ (by omega)
      have htri : ‖c k₀ + c k₀‖ ≤ ‖c k₀‖ + C := by
        calc ‖c k₀ + c k₀‖
            = ‖c (k₀ + k₀) - (c (k₀ + k₀) - c k₀ - c k₀)‖ := by congr 1; abel
          _ ≤ ‖c (k₀ + k₀)‖ + ‖c (k₀ + k₀) - c k₀ - c k₀‖ := norm_sub_le _ _
          _ ≤ ‖c k₀‖ + C := add_le_add (hmax (k₀ + k₀) (by omega)) h1
      rw [h2_smul] at htri
      linarith
    · let r := n - k₀
      let d := k₀ - r
      have hr : k₀ + r = n := by omega
      have hd : d + r = k₀ := by omega
      have hd_le : d ≤ n := by omega
      have h1 : ‖c n - c k₀ - c r‖ ≤ C := by simpa only [hr] using hadd k₀ r (by omega)
      have h2 : ‖c k₀ - c d - c r‖ ≤ C := by simpa only [hd] using hadd d r (by omega)
      have htri : ‖c k₀ + c k₀‖ ≤ B + ‖c k₀‖ + 2 * C := by
        calc ‖c k₀ + c k₀‖
            = ‖(c n + c d) + ((c k₀ - c d - c r) - (c n - c k₀ - c r))‖ := by congr 1; abel
          _ ≤ ‖c n + c d‖ + ‖(c k₀ - c d - c r) - (c n - c k₀ - c r)‖ := norm_add_le _ _
          _ ≤ (‖c n‖ + ‖c d‖) + (‖c k₀ - c d - c r‖ + ‖c n - c k₀ - c r‖) :=
              add_le_add (norm_add_le _ _) (norm_sub_le _ _)
          _ ≤ (B + ‖c k₀‖) + (C + C) := add_le_add (add_le_add hn (hmax d hd_le)) (add_le_add h2 h1)
          _ = B + ‖c k₀‖ + 2 * C := by ring
      rw [h2_smul] at htri
      linarith
  exact fun k hk ↦ (hmax k hk).trans hk₀_bound

private lemma nonempty_inter_of_add_gt_one {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {A B : Set α} (hB : MeasurableSet B) (h : 1 < P.real A + P.real B) :
    (A ∩ B).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hun : P.real (A ∪ B) = P.real A + P.real B :=
    measureReal_union (Set.disjoint_iff_inter_eq_empty.mpr hemp) hB
  linarith [measureReal_le_one (μ := P) (s := A ∪ B)]

private lemma exists_slice_measureReal_le {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {U : Set (α × α)} (hU : MeasurableSet U) {c : ℝ}
    (hc : (P.prod P).real U ≤ c) :
    ∃ y : α, P.real {x : α | (x, y) ∈ U} ≤ c := by
  have hnn : 0 ≤ c := measureReal_nonneg.trans hc
  by_contra h_all
  push Not at h_all
  have hgt_enn (y : α) : ENNReal.ofReal c < P ((fun x ↦ (x, y)) ⁻¹' U) := by
    have heq : ((fun x ↦ (x, y)) ⁻¹' U) = {x : α | (x, y) ∈ U} := rfl
    rw [heq, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnn).mpr (h_all y)
  have hprod : (P.prod P) U = ∫⁻ y, P ((fun x ↦ (x, y)) ⁻¹' U) ∂P := Measure.prod_apply_symm hU
  have hmeas_slice : Measurable (fun y : α ↦ P ((fun x ↦ (x, y)) ⁻¹' U)) :=
    measurable_measure_prodMk_right hU
  have hdiff_zero : ∫⁻ y, (P ((fun x ↦ (x, y)) ⁻¹' U) - ENNReal.ofReal c) ∂P = 0 := by
    have hadd : ∫⁻ y, ENNReal.ofReal c ∂P +
        ∫⁻ y, (P ((fun x ↦ (x, y)) ⁻¹' U) - ENNReal.ofReal c) ∂P = (P.prod P) U := by
      rw [hprod, ← lintegral_add_left measurable_const]
      exact lintegral_congr fun y ↦ add_tsub_cancel_of_le (hgt_enn y).le
    have hconst : ∫⁻ _ : α, ENNReal.ofReal c ∂P = ENNReal.ofReal c := by simp [lintegral_const]
    have hle_enn : (P.prod P) U ≤ ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top (P.prod P) U)]
      exact ENNReal.ofReal_le_ofReal hc
    have hle_zero : ENNReal.ofReal c +
        ∫⁻ y, (P ((fun x ↦ (x, y)) ⁻¹' U) - ENNReal.ofReal c) ∂P ≤ ENNReal.ofReal c + 0 := by
      rw [add_zero]
      calc ENNReal.ofReal c + ∫⁻ y, (P ((fun x ↦ (x, y)) ⁻¹' U) - ENNReal.ofReal c) ∂P
          = ∫⁻ _ : α, ENNReal.ofReal c ∂P +
              ∫⁻ y, (P ((fun x ↦ (x, y)) ⁻¹' U) - ENNReal.ofReal c) ∂P := by rw [hconst]
        _ = (P.prod P) U := hadd
        _ ≤ ENNReal.ofReal c := hle_enn
    exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle_zero)
  have hae_zero : (fun y : α ↦ P ((fun x ↦ (x, y)) ⁻¹' U) - ENNReal.ofReal c) =ᵐ[P] 0 :=
    (lintegral_eq_zero_iff (hmeas_slice.sub measurable_const)).mp hdiff_zero
  obtain ⟨y₀, hy₀⟩ := hae_zero.exists
  exact (tsub_pos_iff_lt.mpr (hgt_enn y₀)).ne' hy₀

private lemma sum_fin_split_prefix {n : ℕ} {E : Type*} [AddCommGroup E] (x : Fin n → E)
    (j m : ℕ) :
    (∑ i : Fin n with i.1 < j + m, x i) =
      (∑ i : Fin n with i.1 < j, x i) + ∑ i : Fin n with j ≤ i.1 ∧ i.1 < j + m, x i := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ i.1 < j)
      (Finset.univ.filter fun i : Fin n ↦ j ≤ i.1 ∧ i.1 < j + m) :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ not_le_of_gt h₁ h₂.1
  have hun : (Finset.univ.filter fun i : Fin n ↦ i.1 < j) ∪
      (Finset.univ.filter fun i : Fin n ↦ j ≤ i.1 ∧ i.1 < j + m) =
      Finset.univ.filter (fun i : Fin n ↦ i.1 < j + m) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [← Finset.sum_union hdisj, hun]

private lemma map_window_pi_eq {n : ℕ} {E : Type*} [MeasurableSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] {j m : ℕ} (hjm : j + m ≤ n) :
    (Measure.pi fun _ : Fin n ↦ ν).map
      (fun (x : Fin n → E) (r : Fin m) ↦ x ⟨j + r.1, by omega⟩) =
      Measure.pi fun _ : Fin m ↦ ν := by
  have hmeas : Measurable (fun (x : Fin n → E) (r : Fin m) ↦ x ⟨j + r.1, by omega⟩) :=
    Measurable.of_eval fun r ↦ measurable_pi_apply (⟨j + r.1, by omega⟩ : Fin n)
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (.univ_pi hs)]
  have hpre : (fun (x : Fin n → E) (r : Fin m) ↦ x ⟨j + r.1, by omega⟩) ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i : Fin n ↦
        if hi : j ≤ i.1 ∧ i.1 < j + m then s ⟨i.1 - j, by omega⟩ else Set.univ) := by
    ext x; simp only [mem_preimage, mem_univ_pi]
    refine ⟨fun hx i ↦ ?_, fun hx r ↦ ?_⟩
    · by_cases hi : j ≤ i.1 ∧ i.1 < j + m
      · rw [dite_eq_left_of_eq_true (eq_true hi)]
        have heq : (⟨j + (⟨i.1 - j, by omega⟩ : Fin m).1, by omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp; omega)
        simpa [heq] using hx ⟨i.1 - j, by omega⟩
      · simp [hi]
    · have hr : j ≤ (⟨j + r.1, by omega⟩ : Fin n).1 ∧ (⟨j + r.1, by omega⟩ : Fin n).1 < j + m := by
        dsimp; omega
      have hsub : (⟨(⟨j + r.1, by omega⟩ : Fin n).1 - j, by omega⟩ : Fin m) = r :=
        Fin.ext (by dsimp; omega)
      have hxi := hx ⟨j + r.1, by omega⟩
      rwa [dite_eq_left_of_eq_true (eq_true hr), hsub] at hxi
  rw [hpre, Measure.pi_pi]
  have hprod : (∏ i : Fin n,
      ν (if hi : j ≤ i.1 ∧ i.1 < j + m then s ⟨i.1 - j, by omega⟩ else Set.univ)) =
      ∏ i : Fin n with j ≤ i.1 ∧ i.1 < j + m,
        ν (if hi : j ≤ i.1 ∧ i.1 < j + m then s ⟨i.1 - j, by omega⟩ else Set.univ) := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun i _ hnot ↦ ?_).symm
    have hne : ¬ (j ≤ i.1 ∧ i.1 < j + m) := fun hi ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    simp [hne]
  rw [hprod]
  refine (Finset.prod_bij (fun (r : Fin m) _ ↦ (⟨j + r.1, by omega⟩ : Fin n))
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
    (fun r₁ _ r₂ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    (fun i hi ↦ by
      have h := (Finset.mem_filter.mp hi).2
      exact ⟨⟨i.1 - j, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun r _ ↦ ?_)).symm
  have hr : j ≤ (⟨j + r.1, by omega⟩ : Fin n).1 ∧ (⟨j + r.1, by omega⟩ : Fin n).1 < j + m := by
    dsimp; omega
  have hsub : (⟨(⟨j + r.1, by omega⟩ : Fin n).1 - j, by omega⟩ : Fin m) = r :=
    Fin.ext (by dsimp; omega)
  rw [dite_eq_left_of_eq_true (eq_true hr), hsub]

private lemma sum_window_eq {n : ℕ} {E : Type*} [AddCommMonoid E] (x : Fin n → E) {j m : ℕ}
    (hjm : j + m ≤ n) :
    (∑ i : Fin n with j ≤ i.1 ∧ i.1 < j + m, x i) =
      ∑ r : Fin m, x ⟨j + r.1, by omega⟩ := by
  refine (Finset.sum_bij (fun (r : Fin m) _ ↦ (⟨j + r.1, by omega⟩ : Fin n))
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
    (fun r₁ _ r₂ _ h ↦ by ext; have hval : j + r₁.1 = j + r₂.1 := congrArg Fin.val h; omega)
    (fun i hi ↦ by
      have h := (Finset.mem_filter.mp hi).2
      exact ⟨⟨i.1 - j, by omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩)
    (fun _ _ ↦ rfl)).symm

private lemma measureReal_block_sum_eq_prefix {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (ν : Measure E)
    [IsProbabilityMeasure ν] {j m : ℕ} (hjm : j + m ≤ n) (c : E) (u : ℝ) :
    (Measure.pi fun _ : Fin n ↦ ν).real
        {x : Fin n → E | ‖(∑ i : Fin n with j ≤ i.1 ∧ i.1 < j + m, x i) - c‖ ≤ u} =
      (Measure.pi fun _ : Fin n ↦ ν).real
        {x : Fin n → E | ‖(∑ i : Fin n with i.1 < m, x i) - c‖ ≤ u} := by
  let P : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ ν
  let Q : Measure (Fin m → E) := Measure.pi fun _ : Fin m ↦ ν
  let A : Set (Fin m → E) := {w : Fin m → E | ‖(∑ r : Fin m, w r) - c‖ ≤ u}
  have hA_meas : MeasurableSet A :=
    (isClosed_le (continuous_norm.comp
      ((continuous_finsetSum _ fun r _ ↦ continuous_apply r).sub continuous_const))
      continuous_const).measurableSet
  have h1 : P.real {x : Fin n → E | ‖(∑ i : Fin n with j ≤ i.1 ∧ i.1 < j + m, x i) - c‖ ≤ u} =
      Q.real A := by
    have hpre : {x : Fin n → E | ‖(∑ i : Fin n with j ≤ i.1 ∧ i.1 < j + m, x i) - c‖ ≤ u} =
        (fun (x : Fin n → E) (r : Fin m) ↦ x ⟨j + r.1, by omega⟩) ⁻¹' A := by
      ext x; simp only [A, mem_preimage, Set.mem_ofPred_eq, sum_window_eq x hjm]
    rw [hpre, measureReal_def, measureReal_def,
      ← Measure.map_apply (Measurable.of_eval fun r ↦ measurable_pi_apply _) hA_meas,
      map_window_pi_eq ν hjm]
  have h2 : P.real {x : Fin n → E | ‖(∑ i : Fin n with i.1 < m, x i) - c‖ ≤ u} = Q.real A := by
    have h0m : 0 + m ≤ n := by omega
    have hfilt : ∀ x : Fin n → E,
        (∑ i : Fin n with 0 ≤ i.1 ∧ i.1 < 0 + m, x i) = ∑ i : Fin n with i.1 < m, x i := fun x ↦ by
      congr 1; ext i; simp
    have hpre : {x : Fin n → E | ‖(∑ i : Fin n with i.1 < m, x i) - c‖ ≤ u} =
        (fun (x : Fin n → E) (r : Fin m) ↦ x ⟨0 + r.1, by omega⟩) ⁻¹' A := by
      ext x; simp only [A, mem_preimage, Set.mem_ofPred_eq, ← hfilt x, sum_window_eq x h0m]
    rw [hpre, measureReal_def, measureReal_def,
      ← Measure.map_apply (Measurable.of_eval fun r ↦ measurable_pi_apply _) hA_meas,
      map_window_pi_eq ν h0m]
  exact h1.trans h2.symm

/-- **Montgomery–Smith's Maximal Inequality** (strict tail form, constant $18$) for mutually
independent identically distributed random vectors in a second-countable Borel-measurable real
seminormed space:
$\mu_{\mathbb{R}}(\{\max_{k \le n} \|\sum_{i < k} X_i\| > t\}) \le
18\,\mu_{\mathbb{R}}(\{\|\sum_{i < n} X_i\| > t / 18\})$. -/
theorem measureReal_maxPartialNorm_gt_le_eighteen_mul {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i j : Fin n, IdentDistrib (X i) (X j) μ μ) (t : ℝ) :
    μ.real {ω : Ω | t < maxPartialNorm X ω} ≤
      18 * μ.real {ω : Ω | t / 18 < ‖∑ i : Fin n, X i ω‖} := by
  have := hind.isProbabilityMeasure
  by_cases ht : t < 0
  · rw [(Set.eq_univ_of_forall fun ω ↦ lt_of_lt_of_le (by linarith) (norm_nonneg _) :
        {ω : Ω | t / 18 < ‖∑ i : Fin n, X i ω‖} = Set.univ), probReal_univ]
    linarith [measureReal_le_one (μ := μ) (s := {ω : Ω | t < maxPartialNorm X ω})]
  push Not at ht
  by_cases hn : n = 0
  · subst hn
    have hemp : {ω : Ω | t < maxPartialNorm X ω} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω ↦ by
        obtain ⟨k, hk0, hgt⟩ := lt_maxPartialNorm_iff.mp hω
        have hk : k = 0 := by omega
        simp [hk] at hgt; linarith
    rw [hemp, measureReal_empty]
    positivity
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  let i₀ : Fin n := ⟨0, hn_pos⟩
  have hX_ae (i : Fin n) : AEMeasurable (X i) μ := (hident i i).aemeasurable_fst
  let X' : Fin n → Ω → E := fun i ↦ (hX_ae i).mk (X i)
  have hX'_meas (i : Fin n) : Measurable (X' i) := (hX_ae i).measurable_mk
  have hX'_ae (i : Fin n) : X' i =ᵐ[μ] X i := (hX_ae i).ae_eq_mk.symm
  have hind' : iIndepFun X' μ := hind.congr fun i ↦ (hX_ae i).ae_eq_mk
  have h_all : ∀ᵐ ω ∂μ, ∀ i, X' i ω = X i ω := ae_all_iff.mpr hX'_ae
  let ν : Measure E := μ.map (X' i₀)
  have : IsProbabilityMeasure ν := inferInstance
  have hmap_eq (i : Fin n) : μ.map (X' i) = ν := by
    rw [Measure.map_congr (hX'_ae i), (hident i i₀).map_eq, ← Measure.map_congr (hX'_ae i₀)]
  let P : Measure (Fin n → E) := Measure.pi fun _ : Fin n ↦ ν
  have hmap_pi : μ.map (fun ω i ↦ X' i ω) = P := by
    rw [hind'.map_fun_eq_pi_map fun i ↦ (hX'_meas i).aemeasurable]
    exact congrArg Measure.pi (funext hmap_eq)
  let s : ℝ := t / 18
  have hs : 0 ≤ s := by positivity
  have hcont_part (k : ℕ) : Continuous (fun x : Fin n → E ↦ ‖∑ i : Fin n with i.1 < k, x i‖) :=
    continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
  have hcont_vec : Continuous (fun x : Fin n → E ↦ ∑ i : Fin n, x i) :=
    continuous_finsetSum _ fun i _ ↦ continuous_apply i
  have hcont_full : Continuous (fun x : Fin n → E ↦ ‖∑ i : Fin n, x i‖) :=
    continuous_norm.comp hcont_vec
  have h_lhs : μ.real {ω : Ω | t < maxPartialNorm X ω} =
      P.real {x : Fin n → E | t < maxPartialNorm (fun i y ↦ y i) x} := by
    have hmeas_M : MeasurableSet {x : Fin n → E | t < maxPartialNorm (fun i y ↦ y i) x} := by
      have heq : {x : Fin n → E | t < maxPartialNorm (fun i y ↦ y i) x} =
          ⋃ k ∈ Finset.range (n + 1), {x : Fin n → E | t < ‖∑ i : Fin n with i.1 < k, x i‖} := by
        ext x; simp [lt_maxPartialNorm_iff]
      rw [heq]
      exact Finset.measurableSet_biUnion _ fun k _ ↦
        (isOpen_lt continuous_const (hcont_part k)).measurableSet
    have hpre_M : {ω : Ω | t < maxPartialNorm X' ω} =
        (fun ω i ↦ X' i ω) ⁻¹' {x : Fin n → E | t < maxPartialNorm (fun i y ↦ y i) x} := by
      ext ω; simp [lt_maxPartialNorm_iff]
    rw [measureReal_congr (by filter_upwards [h_all] with ω hω
                              simp only [lt_maxPartialNorm_iff, hω] :
        ({ω : Ω | t < maxPartialNorm X ω} : Set Ω) =ᵐ[μ]
          {ω : Ω | t < maxPartialNorm X' ω}),
      hpre_M, measureReal_def, measureReal_def, ← hmap_pi,
      Measure.map_apply (Measurable.of_eval hX'_meas) hmeas_M]
  have h_rhs : μ.real {ω : Ω | s < ‖∑ i : Fin n, X i ω‖} =
      P.real {x : Fin n → E | s < ‖∑ i : Fin n, x i‖} := by
    rw [measureReal_congr (by filter_upwards [h_all] with ω hω; simp only [hω] :
        ({ω : Ω | s < ‖∑ i : Fin n, X i ω‖} : Set Ω) =ᵐ[μ] {ω : Ω | s < ‖∑ i : Fin n, X' i ω‖}),
      measureReal_def, measureReal_def, ← hmap_pi,
      Measure.map_apply (Measurable.of_eval hX'_meas)
        (isOpen_lt continuous_const hcont_full).measurableSet]; rfl
  rw [h_lhs, h_rhs]
  let p : ℝ := P.real {x : Fin n → E | s < ‖∑ i : Fin n, x i‖}
  by_cases hp_large : (1 / 16 : ℝ) < p
  · linarith [measureReal_le_one (μ := P)
      (s := {x : Fin n → E | t < maxPartialNorm (fun i y ↦ y i) x})]
  push Not at hp_large
  -- Step 1: Symmetrize via R = Measure.pi (fun _ : Fin n ↦ ν.prod ν) and apply Lévy's inequality.
  let R : Measure (Fin n → E × E) := Measure.pi fun _ : Fin n ↦ ν.prod ν
  let Z : Fin n → (Fin n → E × E) → E := fun i z ↦ (z i).1 - (z i).2
  have hZ_meas (i : Fin n) : Measurable (Z i) :=
    (measurable_fst.sub measurable_snd).comp (measurable_pi_apply i)
  have hZ_ind : iIndepFun Z R :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp
      (fun _ (uv : E × E) ↦ uv.1 - uv.2) fun _ ↦ measurable_fst.sub measurable_snd
  have hZ_symm (i : Fin n) : R.map (Z i) = R.map (-Z i) := by
    have hproj : R.map (fun z : Fin n → E × E ↦ z i) = ν.prod ν :=
      (measurePreserving_eval (fun _ : Fin n ↦ ν.prod ν) i).map_eq
    have hsub_meas : Measurable (fun uv : E × E ↦ uv.1 - uv.2) := measurable_fst.sub measurable_snd
    have hneg_eq : (-Z i) = (fun uv : E × E ↦ uv.1 - uv.2) ∘ Prod.swap ∘ (fun z ↦ z i) := by
      ext z; simp [Z, neg_sub]
    have hpos_eq : Z i = (fun uv : E × E ↦ uv.1 - uv.2) ∘ (fun z ↦ z i) := rfl
    calc R.map (Z i)
        = (R.map (fun z ↦ z i)).map (fun uv : E × E ↦ uv.1 - uv.2) := by
          rw [hpos_eq, ← Measure.map_map hsub_meas (measurable_pi_apply i)]
      _ = ((ν.prod ν).map Prod.swap).map (fun uv : E × E ↦ uv.1 - uv.2) := by
          rw [hproj, Measure.prod_swap]
      _ = R.map (-Z i) := by
          rw [← hproj, Measure.map_map measurable_swap (measurable_pi_apply i),
            Measure.map_map hsub_meas (measurable_swap.comp (measurable_pi_apply i)), ← hneg_eq]
  have hmp_arrow : R.map (MeasurableEquiv.arrowProdEquivProdArrow E E (Fin n)) = P.prod P :=
    (measurePreserving_arrowProdEquivProdArrow E E (Fin n) (fun _ ↦ ν) (fun _ ↦ ν)).map_eq
  have hsymm_tail (k : ℕ) (hk : k ≤ n) :
      (P.prod P).real {xy : (Fin n → E) × (Fin n → E) |
        2 * s < ‖(∑ i : Fin n with i.1 < k, xy.1 i) - ∑ i : Fin n with i.1 < k, xy.2 i‖} ≤
        1 / 4 := by
    let U : Set ((Fin n → E) × (Fin n → E)) :=
      {xy | 2 * s < ‖(∑ i : Fin n with i.1 < k, xy.1 i) - ∑ i : Fin n with i.1 < k, xy.2 i‖}
    have hU_meas : MeasurableSet U :=
      (isOpen_lt continuous_const (continuous_norm.comp
        (((continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp continuous_fst)).sub
          (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp continuous_snd))))
        |>.measurableSet
    have hU_eq : (P.prod P).real U =
        R.real {z : Fin n → E × E | 2 * s < ‖∑ i : Fin n with i.1 < k, Z i z‖} := by
      rw [measureReal_def, ← hmp_arrow,
        Measure.map_apply (MeasurableEquiv.arrowProdEquivProdArrow E E (Fin n)).measurable hU_meas,
        ← measureReal_def]
      congr 1; ext z
      simp [U, Z, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
        Finset.sum_sub_distrib]
    let Un : Set ((Fin n → E) × (Fin n → E)) :=
      {xy | 2 * s < ‖(∑ i : Fin n, xy.1 i) - ∑ i : Fin n, xy.2 i‖}
    have hUn_meas : MeasurableSet Un :=
      (isOpen_lt continuous_const (continuous_norm.comp
        ((continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp continuous_fst).sub
          (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp continuous_snd))))
        |>.measurableSet
    have hUn_eq : R.real {z : Fin n → E × E | 2 * s < ‖∑ i : Fin n, Z i z‖} =
        (P.prod P).real Un := by
      rw [measureReal_def (μ := P.prod P), ← hmp_arrow,
        Measure.map_apply (MeasurableEquiv.arrowProdEquivProdArrow E E (Fin n)).measurable hUn_meas,
        ← measureReal_def]
      congr 1; ext z
      simp [Un, Z, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow,
        Finset.sum_sub_distrib]
    have hUn_le : (P.prod P).real Un ≤ 2 * p := by
      have hsub : Un ⊆ ({x : Fin n → E | s < ‖∑ i : Fin n, x i‖} ×ˢ Set.univ) ∪
          (Set.univ ×ˢ {y : Fin n → E | s < ‖∑ i : Fin n, y i‖}) := fun xy hxy ↦ by
        simp only [Un, Set.mem_ofPred_eq] at hxy
        by_contra hnot
        simp only [mem_union, mem_prod, mem_univ, and_true, true_and, Set.mem_ofPred_eq,
          not_or, not_lt] at hnot
        have htri := norm_sub_le (∑ i : Fin n, xy.1 i) (∑ i : Fin n, xy.2 i)
        linarith
      calc (P.prod P).real Un
          ≤ (P.prod P).real ({x | s < ‖∑ i : Fin n, x i‖} ×ˢ Set.univ) +
              (P.prod P).real (Set.univ ×ˢ {y | s < ‖∑ i : Fin n, y i‖}) :=
            (measureReal_mono hsub).trans (measureReal_union_le _ _)
        _ = 2 * p := by
            rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, mul_one, one_mul]
            ring
    calc (P.prod P).real U
        = R.real {z : Fin n → E × E | 2 * s < ‖∑ i : Fin n with i.1 < k, Z i z‖} := hU_eq
      _ ≤ R.real {z : Fin n → E × E | 2 * s < maxPartialNorm Z z} :=
          measureReal_mono fun z hz ↦
            lt_of_lt_of_le (mem_ofPred.mp hz) (norm_sum_lt_le_maxPartialNorm Z z hk)
      _ ≤ 2 * R.real {z : Fin n → E × E | 2 * s < ‖∑ i : Fin n, Z i z‖} :=
          measureReal_maxPartialNorm_gt_le_two_mul (fun i ↦ (hZ_meas i).aemeasurable) hZ_ind
            hZ_symm (2 * s)
      _ = 2 * (P.prod P).real Un := by rw [hUn_eq]
      _ ≤ 2 * (2 * p) := mul_le_mul_of_nonneg_left hUn_le (by norm_num)
      _ ≤ 1 / 4 := by linarith
  -- Step 2: Extract deterministic centers c k with P.real {‖S_k - c k‖ ≤ 2 s} ≥ 3 / 4.
  have hex_center : ∃ c : ℕ → E,
      ∀ k ≤ n, (3 / 4 : ℝ) ≤
        P.real {x : Fin n → E | ‖(∑ i : Fin n with i.1 < k, x i) - c k‖ ≤ 2 * s} := by
    have hex_k (k : ℕ) : ∃ v : E, k ≤ n → (3 / 4 : ℝ) ≤
        P.real {x : Fin n → E | ‖(∑ i : Fin n with i.1 < k, x i) - v‖ ≤ 2 * s} := by
      by_cases hkn : k ≤ n
      · have hmeas_U : MeasurableSet {xy : (Fin n → E) × (Fin n → E) |
            2 * s < ‖(∑ i : Fin n with i.1 < k, xy.1 i) - ∑ i : Fin n with i.1 < k, xy.2 i‖} :=
          (isOpen_lt continuous_const (continuous_norm.comp
            ((continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp continuous_fst).sub
              (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp continuous_snd))))
            |>.measurableSet
        obtain ⟨y, hy⟩ := exists_slice_measureReal_le hmeas_U (hsymm_tail k hkn)
        refine ⟨∑ i : Fin n with i.1 < k, y i, fun _ ↦ ?_⟩
        have hmeas_ball : MeasurableSet
            {x : Fin n → E | ‖(∑ i : Fin n with i.1 < k, x i) - ∑ i : Fin n with i.1 < k, y i‖ ≤
              2 * s} :=
          (isClosed_le (continuous_norm.comp
            ((continuous_finsetSum _ fun i _ ↦ continuous_apply i).sub continuous_const))
            continuous_const).measurableSet
        have hcompl : {x : Fin n → E | (x, y) ∈ {xy : (Fin n → E) × (Fin n → E) |
            2 * s < ‖(∑ i : Fin n with i.1 < k, xy.1 i) - ∑ i : Fin n with i.1 < k, xy.2 i‖}} =
            {x : Fin n → E |
              ‖(∑ i : Fin n with i.1 < k, x i) - ∑ i : Fin n with i.1 < k, y i‖ ≤ 2 * s}ᶜ := by
          ext x; simp [not_le]
        rw [hcompl, probReal_compl_eq_one_sub hmeas_ball] at hy
        linarith
      · exact ⟨0, fun h ↦ absurd h hkn⟩
    choose c hc_prob using hex_k
    exact ⟨c, hc_prob⟩
  obtain ⟨c, hc_prob⟩ := hex_center
  have hmeas_cball (k : ℕ) (v : E) (u : ℝ) :
      MeasurableSet {x : Fin n → E | ‖(∑ i : Fin n with i.1 < k, x i) - v‖ ≤ u} :=
    (isClosed_le (continuous_norm.comp
      ((continuous_finsetSum _ fun i _ ↦ continuous_apply i).sub continuous_const))
      continuous_const).measurableSet
  -- Step 3: Bound ‖c n‖ ≤ 3 s and approximate additivity ‖c (j + m) - c j - c m‖ ≤ 6 s.
  have hcn : ‖c n‖ ≤ 3 * s := by
    have hSn_eq : ∀ x : Fin n → E, (∑ i : Fin n with i.1 < n, x i) = ∑ i : Fin n, x i := fun x ↦ by
      rw [Finset.filter_true_of_mem fun (i : Fin n) _ ↦ i.2]
    have hA : (15 / 16 : ℝ) ≤ P.real {x : Fin n → E | ‖∑ i : Fin n, x i‖ ≤ s} := by
      have hcompl : {x : Fin n → E | s < ‖∑ i : Fin n, x i‖} =
          {x : Fin n → E | ‖∑ i : Fin n, x i‖ ≤ s}ᶜ := by ext x; simp [not_le]
      have hp' : p = 1 - P.real {x : Fin n → E | ‖∑ i : Fin n, x i‖ ≤ s} := by
        dsimp [p]; rw [hcompl, probReal_compl_eq_one_sub
          (isClosed_le hcont_full continuous_const).measurableSet]
      linarith
    have hB := hc_prob n le_rfl
    obtain ⟨x, hx₁, hx₂⟩ := nonempty_inter_of_add_gt_one (hmeas_cball n (c n) (2 * s))
      (by linarith : 1 < P.real {x : Fin n → E | ‖∑ i : Fin n, x i‖ ≤ s} +
        P.real {x : Fin n → E | ‖(∑ i : Fin n with i.1 < n, x i) - c n‖ ≤ 2 * s})
    simp only [Set.mem_ofPred_eq, hSn_eq] at hx₁ hx₂
    calc ‖c n‖
        = ‖(∑ i : Fin n, x i) - ((∑ i : Fin n, x i) - c n)‖ := by congr 1; abel
      _ ≤ ‖∑ i : Fin n, x i‖ + ‖(∑ i : Fin n, x i) - c n‖ := norm_sub_le _ _
      _ ≤ s + 2 * s := add_le_add hx₁ hx₂
      _ = 3 * s := by ring
  have hc_add (j m : ℕ) (hjm : j + m ≤ n) : ‖c (j + m) - c j - c m‖ ≤ 6 * s := by
    let A₁ : Set (Fin n → E) := {x | ‖(∑ i : Fin n with i.1 < j, x i) - c j‖ ≤ 2 * s}
    let A₂ : Set (Fin n → E) :=
      {x | ‖(∑ i : Fin n with j ≤ i.1 ∧ i.1 < j + m, x i) - c m‖ ≤ 2 * s}
    let A₃ : Set (Fin n → E) := {x | ‖(∑ i : Fin n with i.1 < j + m, x i) - c (j + m)‖ ≤ 2 * s}
    have hA₁_prob : (3 / 4 : ℝ) ≤ P.real A₁ := hc_prob j (by omega)
    have hA₂_prob : (3 / 4 : ℝ) ≤ P.real A₂ := by
      rw [show P.real A₂ = P.real {x | ‖(∑ i : Fin n with i.1 < m, x i) - c m‖ ≤ 2 * s} from
        measureReal_block_sum_eq_prefix ν hjm (c m) (2 * s)]
      exact hc_prob m (by omega)
    have hA₃_prob : (3 / 4 : ℝ) ≤ P.real A₃ := hc_prob (j + m) hjm
    let S₁ : Set ((Finset.univ.filter fun i : Fin n ↦ i.1 < j) → E) :=
      {u | ‖(∑ i, u i) - c j‖ ≤ 2 * s}
    let S₂ : Set ((Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < j) → E) :=
      {v | ‖(∑ i with i.1.1 < j + m, v i) - c m‖ ≤ 2 * s}
    have hS₁_meas : MeasurableSet S₁ :=
      (isClosed_le (continuous_norm.comp
        ((continuous_finsetSum _ fun i _ ↦ continuous_apply i).sub continuous_const))
        continuous_const).measurableSet
    have hS₂_meas : MeasurableSet S₂ :=
      (isClosed_le (continuous_norm.comp
        ((continuous_finsetSum _ fun i _ ↦ continuous_apply i).sub continuous_const))
        continuous_const).measurableSet
    have hA₁_pre : A₁ =
        (fun x (i : Finset.univ.filter fun i : Fin n ↦ i.1 < j) ↦ x i.1) ⁻¹' S₁ := by
      ext x; simp only [A₁, S₁, mem_preimage, Set.mem_ofPred_eq]
      rw [Finset.sum_coe_sort (Finset.univ.filter fun i : Fin n ↦ i.1 < j) x]
    have hA₂_pre : A₂ =
        (fun x (i : Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < j) ↦ x i.1) ⁻¹' S₂ := by
      ext x; simp only [A₂, S₂, mem_preimage, Set.mem_ofPred_eq]
      have hsum_eq : (∑ i : {i : Fin n // i ∈ Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < j}
          with i.1.1 < j + m, x i.1) = ∑ i : Fin n with j ≤ i.1 ∧ i.1 < j + m, x i := by
        refine Finset.sum_bij (fun i _ ↦ i.1)
          (fun i hi ↦ by
            have h1 := (Finset.mem_filter.mp i.2).2
            have h2 := (Finset.mem_filter.mp hi).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ by
            have h := (Finset.mem_filter.mp hi).2
            exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr h.1⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_eq]
    have hind_pi : iIndepFun (fun (i : Fin n) (x : Fin n → E) ↦ x i) P :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    have hA₁₂_mul : P.real (A₁ ∩ A₂) = P.real A₁ * P.real A₂ := by
      rw [hA₁_pre, hA₂_pre, measureReal_def, measureReal_def, measureReal_def,
        indepFun_iff_measure_inter_preimage_eq_mul.mp
          (hind_pi.indepFun_finset _ _ (Finset.disjoint_filter_filter_not _ _ _)
            fun i ↦ measurable_pi_apply i)
          S₁ S₂ hS₁_meas hS₂_meas, ENNReal.toReal_mul]
    have hA₁₂_prob : (9 / 16 : ℝ) ≤ P.real (A₁ ∩ A₂) := by
      rw [hA₁₂_mul]; nlinarith
    obtain ⟨x, ⟨hx₁, hx₂⟩, hx₃⟩ :=
      nonempty_inter_of_add_gt_one (hmeas_cball (j + m) (c (j + m)) (2 * s))
        (by linarith : 1 < P.real (A₁ ∩ A₂) + P.real A₃)
    have hx₁' : ‖(∑ i : Fin n with i.1 < j, x i) - c j‖ ≤ 2 * s := hx₁
    have hx₂' : ‖(∑ i : Fin n with j ≤ i.1 ∧ i.1 < j + m, x i) - c m‖ ≤ 2 * s := hx₂
    have hx₃' : ‖(∑ i : Fin n with i.1 < j + m, x i) - c (j + m)‖ ≤ 2 * s := hx₃
    have hsplit := sum_fin_split_prefix x j m
    calc ‖c (j + m) - c j - c m‖
        = ‖((∑ i : Fin n with i.1 < j, x i) - c j) +
            ((∑ i : Fin n with j ≤ i.1 ∧ i.1 < j + m, x i) - c m) -
            ((∑ i : Fin n with i.1 < j + m, x i) - c (j + m))‖ := by
          rw [hsplit]; congr 1; abel
      _ ≤ ‖((∑ i : Fin n with i.1 < j, x i) - c j) +
            ((∑ i : Fin n with j ≤ i.1 ∧ i.1 < j + m, x i) - c m)‖ +
            ‖(∑ i : Fin n with i.1 < j + m, x i) - c (j + m)‖ := norm_sub_le _ _
      _ ≤ ‖(∑ i : Fin n with i.1 < j, x i) - c j‖ +
            ‖(∑ i : Fin n with j ≤ i.1 ∧ i.1 < j + m, x i) - c m‖ +
            ‖(∑ i : Fin n with i.1 < j + m, x i) - c (j + m)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 2 * s + 2 * s + 2 * s := add_le_add (add_le_add hx₁' hx₂') hx₃'
      _ = 6 * s := by ring
  -- Step 4: Conclude ‖c k‖ ≤ 15 s for all k ≤ n, hence P.real {‖S_n - S_k‖ ≤ 17 s} ≥ 3 / 4.
  have hc_le (k : ℕ) (hk : k ≤ n) : ‖c k‖ ≤ 15 * s := by
    have h := norm_le_add_two_mul_of_approx_additive hcn hc_add k hk
    linarith
  have htail_rem (k : ℕ) (hk : k ≤ n) :
      (3 / 4 : ℝ) ≤ P.real {x : Fin n → E |
        ‖(∑ i : Fin n, x i) - ∑ i : Fin n with i.1 < k, x i‖ ≤ 17 * s} := by
    let m := n - k
    have hkm : k + m = n := by omega
    have hrem_eq (x : Fin n → E) :
        (∑ i : Fin n, x i) - (∑ i : Fin n with i.1 < k, x i) =
          ∑ i : Fin n with k ≤ i.1 ∧ i.1 < k + m, x i := by
      have h1 := sum_fin_split_prefix x k m
      have hfull : (∑ i : Fin n with i.1 < k + m, x i) = ∑ i : Fin n, x i := by
        rw [hkm, Finset.filter_true_of_mem fun (i : Fin n) _ ↦ i.2]
      rw [hfull] at h1
      exact sub_eq_of_eq_add' h1
    have hsub : {x : Fin n → E |
        ‖(∑ i : Fin n with k ≤ i.1 ∧ i.1 < k + m, x i) - c m‖ ≤ 2 * s} ⊆
        {x : Fin n → E | ‖(∑ i : Fin n, x i) - ∑ i : Fin n with i.1 < k, x i‖ ≤ 17 * s} :=
      fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [hrem_eq x]
        calc ‖∑ i : Fin n with k ≤ i.1 ∧ i.1 < k + m, x i‖
            = ‖((∑ i : Fin n with k ≤ i.1 ∧ i.1 < k + m, x i) - c m) + c m‖ := by congr 1; abel
          _ ≤ ‖(∑ i : Fin n with k ≤ i.1 ∧ i.1 < k + m, x i) - c m‖ + ‖c m‖ := norm_add_le _ _
          _ ≤ 2 * s + 15 * s := add_le_add hx (hc_le m (by omega))
          _ = 17 * s := by ring
    refine le_trans ?_ (measureReal_mono hsub)
    rw [measureReal_block_sum_eq_prefix ν hkm.le (c m) (2 * s)]
    exact hc_prob m (by omega)
  -- Step 5: Ottaviani stopping at threshold t = 18 s.
  let H : ℕ → Set (Fin n → E) := fun k ↦
    (⋂ j ∈ Finset.range k, {x : Fin n → E | ‖∑ i : Fin n with i.1 < j, x i‖ ≤ t}) ∩
      {x : Fin n → E | t < ‖∑ i : Fin n with i.1 < k, x i‖}
  let T : ℕ → Set (Fin n → E) := fun k ↦
    {x : Fin n → E | ‖(∑ i : Fin n, x i) - ∑ i : Fin n with i.1 < k, x i‖ ≤ 17 * s}
  have hH_meas (k : ℕ) : MeasurableSet (H k) :=
    (Finset.measurableSet_biInter _ fun j _ ↦
      (isClosed_le (hcont_part j) continuous_const).measurableSet).inter
      (isOpen_lt continuous_const (hcont_part k)).measurableSet
  have hT_meas (k : ℕ) : MeasurableSet (T k) :=
    (isClosed_le (continuous_norm.comp (hcont_vec.sub
      (continuous_finsetSum _ fun i _ ↦ continuous_apply i))) continuous_const).measurableSet
  have hH_disj : Pairwise fun k₁ k₂ ↦ Disjoint (H k₁) (H k₂) := fun k₁ k₂ hne ↦
    Set.disjoint_left.mpr fun x h₁ h₂ ↦ (lt_or_gt_of_ne hne).elim
      (fun hlt ↦ not_lt_of_ge
        (mem_ofPred.mp (mem_iInter₂.mp h₂.1 k₁ (Finset.mem_range.mpr hlt))) (mem_ofPred.mp h₁.2))
      (fun hgt ↦ not_lt_of_ge
        (mem_ofPred.mp (mem_iInter₂.mp h₁.1 k₂ (Finset.mem_range.mpr hgt))) (mem_ofPred.mp h₂.2))
  have h_un : (⋃ k ∈ Finset.range (n + 1), H k) =
      {x : Fin n → E | t < maxPartialNorm (fun i y ↦ y i) x} := by
    classical
    ext x
    simp only [mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, exists_prop, H, mem_inter_iff,
      mem_iInter, Set.mem_ofPred_eq, lt_maxPartialNorm_iff]
    refine ⟨fun ⟨k, hk, _, hgt⟩ ↦ ⟨k, hk, hgt⟩, fun hex ↦ ?_⟩
    have hk₀ := Nat.find_spec hex
    refine ⟨Nat.find hex, hk₀.1, ⟨fun j hj ↦ ?_, hk₀.2⟩⟩
    have hmin := Nat.find_min hex hj; push Not at hmin; exact hmin (hj.le.trans hk₀.1)
  have hind_HT (k : ℕ) : P.real (H k ∩ T k) = P.real (H k) * P.real (T k) := by
    let SH : Set ((Finset.univ.filter fun i : Fin n ↦ i.1 < k) → E) :=
      (⋂ j ∈ Finset.range k, {u | ‖∑ i with i.1.1 < j, u i‖ ≤ t}) ∩ {u | t < ‖∑ i, u i‖}
    let ST : Set ((Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < k) → E) :=
      {v | ‖∑ i, v i‖ ≤ 17 * s}
    have hSH_meas : MeasurableSet SH :=
      (Finset.measurableSet_biInter _ fun j _ ↦
        (isClosed_le (continuous_norm.comp
          (continuous_finsetSum _ fun i _ ↦ continuous_apply i)) continuous_const).measurableSet)
        |>.inter ((isOpen_lt continuous_const
          (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ continuous_apply i)))
          |>.measurableSet)
    have hST_meas : MeasurableSet ST :=
      (isClosed_le (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ continuous_apply i))
        continuous_const).measurableSet
    have hH_pre : H k =
        (fun x (i : Finset.univ.filter fun i : Fin n ↦ i.1 < k) ↦ x i.1) ⁻¹' SH := by
      ext x
      simp only [H, SH, mem_preimage, mem_inter_iff, mem_iInter, Finset.mem_range,
        Set.mem_ofPred_eq]
      rw [Finset.sum_coe_sort (Finset.univ.filter fun i : Fin n ↦ i.1 < k) x]
      refine and_congr_left fun _ ↦ forall_congr' fun j ↦ imp_congr_right fun hj ↦ ?_
      have hsum_j : (∑ i : {i : Fin n // i ∈ Finset.univ.filter fun i : Fin n ↦ i.1 < k}
          with i.1.1 < j, x i.1) = ∑ i : Fin n with i.1 < j, x i :=
        Finset.sum_bij (fun i _ ↦ i.1)
          (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun i hi ↦ by
            have hij := (Finset.mem_filter.mp hi).2
            exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij.trans hj⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsum_j]
    have hT_pre : T k =
        (fun x (i : Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < k) ↦ x i.1) ⁻¹' ST := by
      ext x
      simp only [T, ST, mem_preimage, Set.mem_ofPred_eq]
      rw [Finset.sum_coe_sort (Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < k) x]
      have hsplit : (∑ i : Fin n, x i) =
          (∑ i : Fin n with i.1 < k, x i) + ∑ i : Fin n with ¬ i.1 < k, x i :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k) x).symm
      rw [hsplit, add_sub_cancel_left]
    have hind_pi : iIndepFun (fun (i : Fin n) (x : Fin n → E) ↦ x i) P :=
      iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    rw [hH_pre, hT_pre, measureReal_def, measureReal_def, measureReal_def,
      indepFun_iff_measure_inter_preimage_eq_mul.mp
        (hind_pi.indepFun_finset _ _ (Finset.disjoint_filter_filter_not _ _ _)
          fun i ↦ measurable_pi_apply i)
        SH ST hSH_meas hST_meas, ENNReal.toReal_mul]
  have hHT_sub : (⋃ k ∈ Finset.range (n + 1), H k ∩ T k) ⊆
      {x : Fin n → E | s < ‖∑ i : Fin n, x i‖} := by
    intro x hx
    obtain ⟨k, _, ⟨_, hgt⟩, hrem⟩ := mem_iUnion₂.mp hx
    simp only [T, Set.mem_ofPred_eq] at hgt hrem ⊢
    have htri : ‖∑ i : Fin n with i.1 < k, x i‖ ≤
        ‖∑ i : Fin n, x i‖ + ‖(∑ i : Fin n, x i) - ∑ i : Fin n with i.1 < k, x i‖ := by
      calc ‖∑ i : Fin n with i.1 < k, x i‖
          = ‖(∑ i : Fin n, x i) - ((∑ i : Fin n, x i) - ∑ i : Fin n with i.1 < k, x i)‖ := by
            congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have ht_eq : t = 18 * s := by dsimp [s]; ring
    linarith
  have hott : (3 / 4 : ℝ) * P.real {x : Fin n → E | t < maxPartialNorm (fun i y ↦ y i) x} ≤ p := by
    rw [← h_un, measureReal_biUnion_finset (fun k₁ _ k₂ _ hne ↦ hH_disj hne)
      (fun k _ ↦ hH_meas k), Finset.mul_sum]
    calc ∑ k ∈ Finset.range (n + 1), (3 / 4 : ℝ) * P.real (H k)
        ≤ ∑ k ∈ Finset.range (n + 1), P.real (H k ∩ T k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [hind_HT k, mul_comm (P.real (H k))]
          exact mul_le_mul_of_nonneg_right
            (htail_rem k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) measureReal_nonneg
      _ = P.real (⋃ k ∈ Finset.range (n + 1), H k ∩ T k) :=
          (measureReal_biUnion_finset
            (fun k₁ _ k₂ _ hne ↦ (hH_disj hne).mono inter_subset_left inter_subset_left)
            fun k _ ↦ (hH_meas k).inter (hT_meas k)).symm
      _ ≤ p := measureReal_mono hHT_sub
  have hp_nn : 0 ≤ p := measureReal_nonneg
  linarith

/-- **Montgomery–Smith's Maximal Inequality** (weak tail form, constant $18$) for mutually
independent identically distributed random vectors in a second-countable Borel-measurable real
seminormed space:
$\mu_{\mathbb{R}}(\{\max_{k \le n} \|\sum_{i < k} X_i\| \ge t\}) \le
18\,\mu_{\mathbb{R}}(\{\|\sum_{i < n} X_i\| \ge t / 18\})$. -/
theorem measureReal_maxPartialNorm_ge_le_eighteen_mul {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i j : Fin n, IdentDistrib (X i) (X j) μ μ) (t : ℝ) :
    μ.real {ω : Ω | t ≤ maxPartialNorm X ω} ≤
      18 * μ.real {ω : Ω | t / 18 ≤ ‖∑ i : Fin n, X i ω‖} := by
  have := hind.isProbabilityMeasure
  have hX (i : Fin n) : AEMeasurable (X i) μ := (hident i i).aemeasurable_fst
  have hsum : AEMeasurable (fun ω ↦ ‖∑ i : Fin n, X i ω‖) μ :=
    (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ continuous_apply i)).measurable
      |>.comp_aemeasurable (AEMeasurable.of_eval hX)
  exact measureReal_le_of_lt_tail_bound (aemeasurable_maxPartialNorm hX) hsum (by norm_num)
    (measureReal_maxPartialNorm_gt_le_eighteen_mul hind hident) t

/-- **Montgomery–Smith's Maximal Inequality** (strict tail form, universal constant $30$):
$\mu_{\mathbb{R}}(\{\max_{k \le n} \|\sum_{i < k} X_i\| > t\}) \le
30\,\mu_{\mathbb{R}}(\{\|\sum_{i < n} X_i\| > t / 30\})$. -/
theorem measureReal_maxPartialNorm_gt_le_thirty_mul {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i j : Fin n, IdentDistrib (X i) (X j) μ μ) (t : ℝ) :
    μ.real {ω : Ω | t < maxPartialNorm X ω} ≤
      30 * μ.real {ω : Ω | t / 30 < ‖∑ i : Fin n, X i ω‖} := by
  have := hind.isProbabilityMeasure
  by_cases ht : t < 0
  · rw [(Set.eq_univ_of_forall fun ω ↦ lt_of_lt_of_le (by linarith) (norm_nonneg _) :
        {ω : Ω | t / 30 < ‖∑ i : Fin n, X i ω‖} = Set.univ), probReal_univ]
    linarith [measureReal_le_one (μ := μ) (s := {ω : Ω | t < maxPartialNorm X ω})]
  push Not at ht
  have hmono : μ.real {ω : Ω | t / 18 < ‖∑ i : Fin n, X i ω‖} ≤
      μ.real {ω : Ω | t / 30 < ‖∑ i : Fin n, X i ω‖} :=
    measureReal_mono fun ω hω ↦ lt_of_le_of_lt (by linarith) (mem_ofPred.mp hω)
  have h18 := measureReal_maxPartialNorm_gt_le_eighteen_mul hind hident t
  have hnn : 0 ≤ μ.real {ω : Ω | t / 30 < ‖∑ i : Fin n, X i ω‖} := measureReal_nonneg
  linarith

/-- **Montgomery–Smith's Maximal Inequality** (weak tail form, universal constant $30$):
$\mu_{\mathbb{R}}(\{\max_{k \le n} \|\sum_{i < k} X_i\| \ge t\}) \le
30\,\mu_{\mathbb{R}}(\{\|\sum_{i < n} X_i\| \ge t / 30\})$. -/
theorem measureReal_maxPartialNorm_ge_le_thirty_mul {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {X : Fin n → Ω → E}
    (hind : iIndepFun X μ) (hident : ∀ i j : Fin n, IdentDistrib (X i) (X j) μ μ) (t : ℝ) :
    μ.real {ω : Ω | t ≤ maxPartialNorm X ω} ≤
      30 * μ.real {ω : Ω | t / 30 ≤ ‖∑ i : Fin n, X i ω‖} := by
  have := hind.isProbabilityMeasure
  have hX (i : Fin n) : AEMeasurable (X i) μ := (hident i i).aemeasurable_fst
  have hsum : AEMeasurable (fun ω ↦ ‖∑ i : Fin n, X i ω‖) μ :=
    (continuous_norm.comp (continuous_finsetSum _ fun i _ ↦ continuous_apply i)).measurable
      |>.comp_aemeasurable (AEMeasurable.of_eval hX)
  exact measureReal_le_of_lt_tail_bound (aemeasurable_maxPartialNorm hX) hsum (by norm_num)
    (measureReal_maxPartialNorm_gt_le_thirty_mul hind hident) t

/-- **Montgomery–Smith's Maximal Inequality** for countable-class empirical suprema (strict tail
form, constant $18$):
$\mu_{\mathbb{R}}(\{\max_{k \le n} \sup_{j \in \iota} |\sum_{i < k} f_j(X_i)| > t\}) \le
18\,\mu_{\mathbb{R}}(\{\sup_{j \in \iota} |\sum_{i < n} f_j(X_i)| > t / 18\})$. -/
theorem measureReal_maxPartialSup_gt_le_eighteen_mul {n : ℕ} {ι Ω S : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω}
    {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {X : Fin n → Ω → S} (hind : iIndepFun X μ)
    (hident : ∀ i j : Fin n, IdentDistrib (X i) (X j) μ μ)
    (hbdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (range fun j : ι ↦ |f j (X i ω)|)) (t : ℝ) :
    μ.real {ω : Ω | t < maxPartialSup f X ω} ≤
      18 * μ.real {ω : Ω | t / 18 < partialSup f X n ω} := by
  have := hind.isProbabilityMeasure
  have hX (i : Fin n) : AEMeasurable (X i) μ := (hident i i).aemeasurable_fst
  obtain ⟨s_exh, hφ_meas, hae⟩ := exists_empirical_finset_approx hf hbdd
  let Y : ∀ m : ℕ, Fin n → Ω → (s_exh m → ℝ) := fun m i ω j ↦ f j.1 (X i ω)
  have hφ (m : ℕ) : Measurable (fun (x : S) (j : s_exh m) ↦ f j.1 x) :=
    Measurable.of_eval fun j ↦ hφ_meas m j
  have hY_ind (m : ℕ) : iIndepFun (Y m) μ :=
    hind.comp (fun _ (x : S) (j : s_exh m) ↦ f j.1 x) fun _ ↦ hφ m
  have hY_id (m : ℕ) (i j : Fin n) : IdentDistrib (Y m i) (Y m j) μ μ :=
    (hident i j).comp (hφ m)
  have hae_M : ∀ᵐ ω ∂μ, (∀ m, maxPartialNorm (Y m) ω ≤ maxPartialSup f X ω) ∧
      Monotone (fun m ↦ maxPartialNorm (Y m) ω) ∧
      Tendsto (fun m ↦ maxPartialNorm (Y m) ω) atTop (𝓝 (maxPartialSup f X ω)) := by
    filter_upwards [hae] with ω hω; exact ⟨hω.1, hω.2.2.2.1, hω.2.2.2.2.2.2.1⟩
  have hsum_eq (m : ℕ) (ω : Ω) : (∑ i : Fin n with i.1 < n, Y m i ω) = ∑ i : Fin n, Y m i ω := by
    rw [Finset.filter_true_of_mem fun (i : Fin n) _ ↦ i.2]
  have hae_S : ∀ᵐ ω ∂μ, (∀ m, ‖∑ i : Fin n, Y m i ω‖ ≤ partialSup f X n ω) ∧
      Monotone (fun m ↦ ‖∑ i : Fin n, Y m i ω‖) ∧
      Tendsto (fun m ↦ ‖∑ i : Fin n, Y m i ω‖) atTop (𝓝 (partialSup f X n ω)) := by
    filter_upwards [hae] with ω hω
    refine ⟨fun m ↦ ?_, fun m₁ m₂ h₁₂ ↦ ?_, ?_⟩
    · rw [← hsum_eq]; exact hω.2.1 m n
    · dsimp; rw [← hsum_eq, ← hsum_eq]; exact hω.2.2.2.2.1 n h₁₂
    · simp_rw [← hsum_eq]; exact hω.2.2.2.2.2.2.2.1 n
  exact le_of_tendsto_of_tendsto
    (tendsto_measureReal_gt_of_monotone hae_M t)
    ((tendsto_measureReal_gt_of_monotone hae_S (t / 18)).const_mul 18)
    (Eventually.of_forall fun m ↦ measureReal_maxPartialNorm_gt_le_eighteen_mul (hY_ind m)
      (hY_id m) t)

/-- **Montgomery–Smith's Maximal Inequality** for countable-class empirical suprema (weak tail
form, constant $18$). -/
theorem measureReal_maxPartialSup_ge_le_eighteen_mul {n : ℕ} {ι Ω S : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω}
    {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {X : Fin n → Ω → S} (hind : iIndepFun X μ)
    (hident : ∀ i j : Fin n, IdentDistrib (X i) (X j) μ μ)
    (hbdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (range fun j : ι ↦ |f j (X i ω)|)) (t : ℝ) :
    μ.real {ω : Ω | t ≤ maxPartialSup f X ω} ≤
      18 * μ.real {ω : Ω | t / 18 ≤ partialSup f X n ω} := by
  have := hind.isProbabilityMeasure
  have hX (i : Fin n) : AEMeasurable (X i) μ := (hident i i).aemeasurable_fst
  exact measureReal_le_of_lt_tail_bound (aemeasurable_maxPartialSup hf hX)
    (aemeasurable_partialSup hf hX n) (by norm_num)
    (measureReal_maxPartialSup_gt_le_eighteen_mul hf hind hident hbdd) t

/-- **Montgomery–Smith's Maximal Inequality** for countable-class empirical suprema (strict tail
form, universal constant $30$). -/
theorem measureReal_maxPartialSup_gt_le_thirty_mul {n : ℕ} {ι Ω S : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω}
    {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {X : Fin n → Ω → S} (hind : iIndepFun X μ)
    (hident : ∀ i j : Fin n, IdentDistrib (X i) (X j) μ μ)
    (hbdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (range fun j : ι ↦ |f j (X i ω)|)) (t : ℝ) :
    μ.real {ω : Ω | t < maxPartialSup f X ω} ≤
      30 * μ.real {ω : Ω | t / 30 < partialSup f X n ω} := by
  have := hind.isProbabilityMeasure
  by_cases ht : t < 0
  · rw [(Set.eq_univ_of_forall fun ω ↦ lt_of_lt_of_le (by linarith) (partialSup_nonneg f X n ω) :
        {ω : Ω | t / 30 < partialSup f X n ω} = Set.univ), probReal_univ]
    linarith [measureReal_le_one (μ := μ) (s := {ω : Ω | t < maxPartialSup f X ω})]
  push Not at ht
  have hmono : μ.real {ω : Ω | t / 18 < partialSup f X n ω} ≤
      μ.real {ω : Ω | t / 30 < partialSup f X n ω} :=
    measureReal_mono fun ω hω ↦ lt_of_le_of_lt (by linarith) (mem_ofPred.mp hω)
  have h18 := measureReal_maxPartialSup_gt_le_eighteen_mul hf hind hident hbdd t
  have hnn : 0 ≤ μ.real {ω : Ω | t / 30 < partialSup f X n ω} := measureReal_nonneg
  linarith

/-- **Montgomery–Smith's Maximal Inequality** for countable-class empirical suprema (weak tail
form, universal constant $30$). -/
theorem measureReal_maxPartialSup_ge_le_thirty_mul {n : ℕ} {ι Ω S : Type*} [Countable ι]
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω}
    {f : ι → S → ℝ} (hf : ∀ j, Measurable (f j))
    {X : Fin n → Ω → S} (hind : iIndepFun X μ)
    (hident : ∀ i j : Fin n, IdentDistrib (X i) (X j) μ μ)
    (hbdd : ∀ i : Fin n, ∀ᵐ ω ∂μ, BddAbove (range fun j : ι ↦ |f j (X i ω)|)) (t : ℝ) :
    μ.real {ω : Ω | t ≤ maxPartialSup f X ω} ≤
      30 * μ.real {ω : Ω | t / 30 ≤ partialSup f X n ω} := by
  have := hind.isProbabilityMeasure
  have hX (i : Fin n) : AEMeasurable (X i) μ := (hident i i).aemeasurable_fst
  exact measureReal_le_of_lt_tail_bound (aemeasurable_maxPartialSup hf hX)
    (aemeasurable_partialSup hf hX n) (by norm_num)
    (measureReal_maxPartialSup_gt_le_thirty_mul hf hind hident hbdd) t

end MontgomerySmith

section Witnesses

open TauCeti.Probability

/-- **Necessity of identical distribution in Montgomery–Smith's inequality**: without identical
distribution, independent variables $X_0 \equiv 1$, $X_1 \equiv -1$ on
$(\mathbb{R}, \mu_{\mathrm{Rad}})$ satisfy $\mu_{\mathbb{R}}(\{\max_{k \le 2} |S_k| > 1/2\}) = 1$
while $\mu_{\mathbb{R}}(\{|S_2| > (1/2)/K\}) = 0$ for every $K > 0$. -/
theorem exists_non_identDistrib_montgomerySmith_counterexample :
    ∃ (X : Fin 2 → ℝ → ℝ), (∀ i, Measurable (X i)) ∧ iIndepFun X rademacherMeasure ∧
      rademacherMeasure.real {ω | (1 / 2 : ℝ) < maxPartialNorm X ω} = 1 ∧
      ∀ K : ℝ, 0 < K →
        rademacherMeasure.real {ω | (1 / 2 : ℝ) / K < ‖∑ i : Fin 2, X i ω‖} = 0 := by
  let Y : Fin 2 → ℝ → ℝ := ![fun _ ↦ 1, fun _ ↦ -1]
  have hY_meas : ∀ i, Measurable (Y i) := fun i ↦ by fin_cases i <;> exact measurable_const
  have hY_ind : iIndepFun Y rademacherMeasure := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets _
    by_cases hmem : ∀ i ∈ s, Y i 0 ∈ sets i
    · have hpre (i : Fin 2) (hi : i ∈ s) : Y i ⁻¹' sets i = univ :=
        eq_univ_of_forall fun ω ↦ by fin_cases i <;> simpa [Y] using hmem _ hi
      have hinter : (⋂ i ∈ s, Y i ⁻¹' sets i) = univ :=
        eq_univ_of_forall fun ω ↦ mem_iInter₂.mpr fun i hi ↦ by rw [hpre i hi]; trivial
      rw [hinter, measure_univ, Finset.prod_eq_one fun i hi ↦ by rw [hpre i hi, measure_univ]]
    · push Not at hmem; obtain ⟨i₀, hi₀, hnot⟩ := hmem
      have hpre : Y i₀ ⁻¹' sets i₀ = ∅ :=
        eq_empty_of_forall_notMem fun ω hω ↦ hnot (by fin_cases i₀ <;> simpa [Y] using hω)
      have hsub : (⋂ i ∈ s, Y i ⁻¹' sets i) ⊆ ∅ :=
        (biInter_subset_of_mem hi₀).trans hpre.subset
      rw [subset_empty_iff.mp hsub, measure_empty, Finset.prod_eq_zero hi₀ (by simp [hpre])]
  refine ⟨Y, hY_meas, hY_ind, ?_, fun K hK ↦ ?_⟩
  · have hu : {ω : ℝ | (1 / 2 : ℝ) < maxPartialNorm Y ω} = univ := eq_univ_of_forall fun ω ↦
      lt_maxPartialNorm_iff.mpr ⟨1, by decide, by
        have hf : Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 1) = {0} := by decide
        rw [hf, Finset.sum_singleton]; simp [Y]; norm_num⟩
    rw [hu, probReal_univ]
  · have he : {ω : ℝ | (1 / 2 : ℝ) / K < ‖∑ i : Fin 2, Y i ω‖} = ∅ :=
      eq_empty_of_forall_notMem fun ω hω ↦ by
        simp [Fin.sum_univ_two, Y] at hω
        linarith [div_pos (show (0 : ℝ) < 1 / 2 by norm_num) hK]
    rw [he, measureReal_empty]

/-- **Countable empirical-supremum witness**: for two independent Rademacher variables on
$(\mathrm{Fin}\,2 \to \mathbb{R}, \mu_{\mathrm{Rad}}^{\otimes 2})$ and the countable test family
$f_j(x) = \frac{j + 1}{j + 2}\,x$ ($j \in \mathbb{N}$), all hypotheses of the countable
Hoffmann–Jørgensen and Montgomery–Smith empirical-supremum theorems hold with
$\mu_{\mathbb{R}}(\{\max_{k \le 2} \sup_{j \in \mathbb{N}} |\sum_{i < k} f_j(X_i)| \ge 1\}) = 1$
and $\int \max_{i < 2} \sup_{j \in \mathbb{N}} |f_j(X_i)|\,\mathrm{d}\mu = 1$. -/
theorem exists_empirical_supremum_witness :
    let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ rademacherMeasure)
    let X : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i ω ↦ ω i
    let f : ℕ → ℝ → ℝ := fun j x ↦ (((j : ℝ) + 1) / ((j : ℝ) + 2)) * x
    (∀ j, Measurable (f j)) ∧ iIndepFun X μ ∧ (∀ i j, IdentDistrib (X i) (X j) μ μ) ∧
      (∀ i : Fin 2, ∀ᵐ ω ∂μ, BddAbove (range fun j : ℕ ↦ |f j (X i ω)|)) ∧
      μ.real {ω | (1 : ℝ) ≤ maxPartialSup f X ω} = 1 ∧
      ∫ ω, maxSingleSup f X ω ∂μ = 1 := by
  intro μ X f
  have hmeas_f (j : ℕ) : Measurable (f j) := measurable_const.mul measurable_id
  have hind : iIndepFun X μ := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hproj (i : Fin 2) : μ.map (X i) = rademacherMeasure :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) i).map_eq
  have hident (i j : Fin 2) : IdentDistrib (X i) (X j) μ μ :=
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply j).aemeasurable,
      by rw [hproj i, hproj j]⟩
  have hsupp : ∀ᵐ ω ∂μ, ∀ i : Fin 2, ω i = 1 ∨ ω i = -1 :=
    ae_all_iff.mpr fun i ↦ ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hproj i)
  have hcoef_le (j : ℕ) : ((j : ℝ) + 1) / ((j : ℝ) + 2) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have hcoef_nn (j : ℕ) : 0 ≤ ((j : ℝ) + 1) / ((j : ℝ) + 2) := by positivity
  have hbdd (i : Fin 2) : ∀ᵐ ω ∂μ, BddAbove (range fun j : ℕ ↦ |f j (X i ω)|) :=
    Eventually.of_forall fun ω ↦ ⟨|X i ω|, by
      rintro _ ⟨j, rfl⟩
      simp only [f, abs_mul, abs_of_nonneg (hcoef_nn j)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hcoef_le j)⟩
  have hsup_one : (⨆ j : ℕ, ((j : ℝ) + 1) / ((j : ℝ) + 2)) = 1 := by
    refine le_antisymm (Real.iSup_le hcoef_le zero_le_one) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    have hj2 : 1 / ((j : ℝ) + 2) < ε :=
      lt_trans (one_div_lt_one_div_of_lt (by positivity) (by linarith)) hj
    have h_eq : 1 - 1 / ((j : ℝ) + 2) = ((j : ℝ) + 1) / ((j : ℝ) + 2) := by
      field_simp; ring
    have hbdd_coef : BddAbove (range fun k : ℕ ↦ ((k : ℝ) + 1) / ((k : ℝ) + 2)) :=
      ⟨1, by rintro _ ⟨k, rfl⟩; exact hcoef_le k⟩
    have hle_sup : ((j : ℝ) + 1) / ((j : ℝ) + 2) ≤ ⨆ k : ℕ, ((k : ℝ) + 1) / ((k : ℝ) + 2) :=
      le_ciSup hbdd_coef j
    linarith
  have hS_ae : maxSingleSup f X =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hsupp] with ω hω
    have hi (i : Fin 2) : (⨆ j : ℕ, |f j (X i ω)|) = 1 := by
      have hXi : |X i ω| = 1 := by rcases hω i with h | h <;> simp [X, h]
      simp_rw [f, abs_mul, hXi, mul_one, abs_of_nonneg (hcoef_nn _)]
      exact hsup_one
    apply le_antisymm
    · rw [maxSingleSup_le_iff]; exact ⟨zero_le_one, fun i ↦ (hi i).le⟩
    · rw [le_maxSingleSup_iff one_pos]; exact ⟨0, (hi 0).ge⟩
  have hM_ae : ({ω : Fin 2 → ℝ | (1 : ℝ) ≤ maxPartialSup f X ω} : Set (Fin 2 → ℝ)) =ᵐ[μ] univ := by
    filter_upwards [hsupp] with ω hω
    refine ⟨fun _ ↦ trivial, fun _ ↦ le_maxPartialSup_iff.mpr ⟨1, by decide, ?_⟩⟩
    have hf1 : Finset.univ.filter (fun i : Fin 2 ↦ i.1 < 1) = {0} := by decide
    have hX0 : |X 0 ω| = 1 := by rcases hω 0 with h | h <;> simp [X, h]
    rw [partialSup_def]
    simp_rw [hf1, Finset.sum_singleton, f, abs_mul, hX0, mul_one, abs_of_nonneg (hcoef_nn _)]
    exact hsup_one.ge
  refine ⟨hmeas_f, hind, hident, hbdd, ?_, ?_⟩
  · rw [measureReal_congr hM_ae, probReal_univ]
  · rw [integral_congr_ae hS_ae, integral_const, probReal_univ, one_smul]

end Witnesses

end ProbabilityTheory
