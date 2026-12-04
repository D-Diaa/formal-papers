module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Extended Continuous Mapping Theorem on Borel Subspaces of Metric Spaces

This module establishes the Borel-subspace Extended Continuous Mapping Theorem (adapting
van der Vaart and Wellner, 1996, Theorem 1.11.1) via a direct closed-set Portmanteau
diagonalization argument on pseudometric and metric spaces, together with positive Gaussian shift
witnesses and a sharpness counterexample separating sequential convergence along convergent
sequences from pointwise convergence everywhere.

1. **Sequential convergence implies continuity**: if a sequence of maps `g_n : X → Y` and a limit
   map `g : X → Y` between pseudometric spaces satisfy `g_n n (u n) → g x` along every sequence
   `u n → x` in `s ⊆ X`, then `g` is continuous on `s` (and globally continuous when
   `s = Set.univ`).
2. **Extended Continuous Mapping Theorem**: if random elements `X n` converge in distribution to
   `Z` in a pseudometric Borel space `ℋ` with `X n` and `Z` supported almost surely in a measurable
   subset `ℋ₀ ⊆ ℋ`, and maps `g_n, g : ℋ → 𝒦` into a pseudometric Borel space `𝒦` satisfy
   `g_n n (u n) → g x` for every sequence `u n → x` in `ℋ₀`, then `g ∘ Z` is automatically almost
   everywhere measurable and `g_n n ∘ X n` converges in distribution to `g ∘ Z`. Both ambient-domain
   and subtype-domain (`I_n, I : ℋ₀ → 𝒦`) formulations are provided alongside `ProbabilityMeasure`
   pushforward versions and tight-limit specializations.
3. **Sharpness and benchmark witnesses**: a non-constant Gaussian shift sequence converging in
   distribution via `PaperLib.MeasureTheory.TendstoInDistribution.comp_seq`, and a moving-spike
   counterexample of continuous tent maps `g_n n x = max 0 (1 - |(n + 1) * x - 1|)` converging
   pointwise everywhere on `ℝ` to `0` while mapping `dirac (1 / (n + 1)) → dirac 0` constantly to
   `dirac 1 ≠ dirac 0`.

## Main declarations

* `PaperLib.Topology.continuousOn_of_tendsto_seq_apply`,
  `PaperLib.Topology.continuous_of_tendsto_seq_apply`: sequential convergence
  `u n → x ⟹ g_n n (u n) → g x` implies `ContinuousOn g s` and `Continuous g`.
* `PaperLib.MeasureTheory.exists_isCompact_seq_ae_mem_iUnion_of_isTightMeasureSet`,
  `PaperLib.MeasureTheory.exists_measurableSet_isSeparable_ae_mem_of_isTightMeasureSet`: tight
  Borel measures concentrate almost everywhere on countable unions of compact sets (hence
  separable Borel sets in metric spaces).
* `PaperLib.MeasureTheory.TendstoInDistribution.comp_seq_on_subset`,
  `PaperLib.MeasureTheory.TendstoInDistribution.comp_seq_on_subset_of_measurable_restrict`,
  `PaperLib.MeasureTheory.TendstoInDistribution.comp_seq`,
  `PaperLib.MeasureTheory.TendstoInDistribution.comp_seq_of_measurable`: ambient-domain Extended
  Continuous Mapping Theorems for `TendstoInDistribution`.
* `PaperLib.MeasureTheory.TendstoInDistribution.comp_seq_subtype`,
  `PaperLib.MeasureTheory.TendstoInDistribution.comp_seq_subtype_of_isTightMeasureSet`:
  subtype-domain and tight-limit Extended Continuous Mapping Theorems for measurable maps
  `I_n, I : ℋ₀ → 𝒦`.
* `PaperLib.MeasureTheory.ProbabilityMeasure.tendsto_map_seq_on_subset`,
  `PaperLib.MeasureTheory.ProbabilityMeasure.tendsto_map_seq_on_subset_of_measurable_restrict`,
  `PaperLib.MeasureTheory.ProbabilityMeasure.tendsto_map_seq`,
  `PaperLib.MeasureTheory.ProbabilityMeasure.tendsto_map_seq_of_measurable`: Extended Continuous
  Mapping Theorems for `ProbabilityMeasure` pushforwards.
* `PaperLib.MeasureTheory.ProbabilityMeasure.tendstoInDistribution_gaussianReal_add_inv_succ`,
  `PaperLib.MeasureTheory.ProbabilityMeasure.exists_tendsto_map_seq_gaussianReal_shift`,
  `PaperLib.MeasureTheory.ProbabilityMeasure.exists_pointwise_tendsto_not_tendsto_map_seq`:
  positive Gaussian shift witness and moving-spike sharpness counterexample.
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal NNReal Topology

/-! ### Diagonal sequence extension and continuity from sequential convergence -/

namespace PaperLib.Topology

section SeqContinuity

private lemma exists_strictMono_and_seq_tendsto {X : Type*} [TopologicalSpace X] {s : Set X}
    {x : X} (hx : x ∈ s) {y : ℕ → X} (hy_mem : ∀ k, y k ∈ s) (hy_lim : Tendsto y atTop (𝓝 x))
    (n_seq : ℕ → ℕ) (hn_seq : ∀ r, r ≤ n_seq r) :
    ∃ (r m : ℕ → ℕ) (u : ℕ → X),
      StrictMono r ∧ StrictMono m ∧ (∀ k, m k = n_seq (r k)) ∧
        (∀ n, u n ∈ s) ∧ (∀ k, u (m k) = y (r k)) ∧ Tendsto u atTop (𝓝 x) := by
  classical
  let r : ℕ → ℕ := Nat.rec 0 fun k rk ↦ max (k + 1) (n_seq rk + 1)
  let m : ℕ → ℕ := fun k ↦ n_seq (r k)
  have hr_step : ∀ k, r k < r (k + 1) := fun k ↦
    (hn_seq (r k)).trans_lt ((Nat.lt_succ_self _).trans_le (le_max_right _ _))
  have hr : StrictMono r := strictMono_nat_of_lt_succ hr_step
  have hm_step : ∀ k, m k < m (k + 1) := fun k ↦ by
    have h1 : m k + 1 ≤ r (k + 1) := le_max_right (k + 1) (n_seq (r k) + 1)
    exact (Nat.lt_succ_self (m k)).trans_le (h1.trans (hn_seq (r (k + 1))))
  have hm : StrictMono m := strictMono_nat_of_lt_succ hm_step
  let u : ℕ → X := fun n ↦ if h : ∃ k, m k = n then y (r (Classical.choose h)) else x
  have hu_mem : ∀ n, u n ∈ s := fun n ↦ by
    dsimp only [u]
    split_ifs with h
    · exact hy_mem _
    · exact hx
  have hu_apply : ∀ k, u (m k) = y (r k) := fun k ↦ by
    have hex : ∃ j, m j = m k := ⟨k, rfl⟩
    have hchoose : Classical.choose hex = k := hm.injective (Classical.choose_spec hex)
    simp only [u, hex, ↓reduceDIte, hchoose]
  have hyr_lim : Tendsto (fun k ↦ y (r k)) atTop (𝓝 x) := hy_lim.comp hr.tendsto_atTop
  have hu_lim : Tendsto u atTop (𝓝 x) := by
    rw [Filter.tendsto_def]
    intro U hU
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hyr_lim.eventually hU)
    refine Filter.eventually_atTop.mpr ⟨m K, fun n hn ↦ ?_⟩
    dsimp only [u]
    split_ifs with h
    · have hk_eq : m (Classical.choose h) = n := Classical.choose_spec h
      have hKk : K ≤ Classical.choose h := hm.le_iff_le.mp (hk_eq.symm ▸ hn)
      exact hK (Classical.choose h) hKk
    · exact mem_of_mem_nhds hU
  exact ⟨r, m, u, hr, hm, fun _ ↦ rfl, hu_mem, hu_apply, hu_lim⟩

/-- If maps `g_n : X → Y` (`n : ℕ`) and `g : X → Y` between pseudometric spaces satisfy
`g_n n (u n) → g x` along every sequence `u` in `s ⊆ X` converging to `x ∈ s`, then `g` is
continuous on `s`. -/
theorem continuousOn_of_tendsto_seq_apply {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {s : Set X} {g_n : ℕ → X → Y} {g : X → Y}
    (hseq : ∀ (u : ℕ → X) (x : X), (∀ n, u n ∈ s) → x ∈ s →
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ g_n n (u n)) atTop (𝓝 (g x))) :
    ContinuousOn g s := by
  by_contra hnot
  rw [Metric.continuousOn_iff] at hnot
  push Not at hnot
  obtain ⟨x, hx, ε, hε, hbad⟩ := hnot
  have hex_y : ∀ k : ℕ, ∃ a ∈ s, dist a x < 1 / (k + 1 : ℝ) ∧ ε ≤ dist (g a) (g x) := fun k ↦
    hbad (1 / (k + 1 : ℝ)) (by positivity)
  choose y hy_mem hy_dist hy_far using hex_y
  have hy_lim : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hη))
    exact ⟨K, fun k hk ↦ (hy_dist k).trans (hK k hk)⟩
  have hpoint : ∀ k : ℕ, ∃ N : ℕ, k ≤ N ∧ dist (g_n N (y k)) (g (y k)) < ε / 2 := fun k ↦ by
    have hconst : Tendsto (fun n ↦ g_n n (y k)) atTop (𝓝 (g (y k))) :=
      hseq (fun _ ↦ y k) (y k) (fun _ ↦ hy_mem k) (hy_mem k) tendsto_const_nhds
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hconst (ε / 2) (half_pos hε)
    exact ⟨max k N₀, le_max_left k N₀, hN₀ (max k N₀) (le_max_right k N₀)⟩
  choose n_seq hn_ge hn_close using hpoint
  obtain ⟨r, m, u, -, hm, hm_eq, hu_mem, hu_apply, hu_lim⟩ :=
    exists_strictMono_and_seq_tendsto hx hy_mem hy_lim n_seq hn_ge
  have hsub : Tendsto (fun k ↦ g_n (m k) (y (r k))) atTop (𝓝 (g x)) := by
    have hgu := (hseq u x hu_mem hx hu_lim).comp hm.tendsto_atTop
    exact hgu.congr fun k ↦ congrArg (g_n (m k)) (hu_apply k)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hsub (ε / 2) (half_pos hε)
  have hclose_K : dist (g (y (r K))) (g_n (m K) (y (r K))) < ε / 2 := by
    rw [dist_comm, hm_eq K]
    exact hn_close (r K)
  have htri : dist (g (y (r K))) (g x) < ε :=
    calc
      dist (g (y (r K))) (g x)
          ≤ dist (g (y (r K))) (g_n (m K) (y (r K))) + dist (g_n (m K) (y (r K))) (g x) :=
        dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hclose_K (hK K le_rfl)
      _ = ε := add_halves ε
  exact (hy_far (r K)).not_gt htri

/-- Global specialization of `continuousOn_of_tendsto_seq_apply`: if `g_n n (u n) → g x` along
every convergent sequence `u n → x` in a pseudometric space `X`, then `g : X → Y` is continuous. -/
theorem continuous_of_tendsto_seq_apply {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {g_n : ℕ → X → Y} {g : X → Y}
    (hseq : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ g_n n (u n)) atTop (𝓝 (g x))) :
    Continuous g := by
  rw [← continuousOn_univ]
  exact continuousOn_of_tendsto_seq_apply fun u x _ _ hu ↦ hseq u x hu

end SeqContinuity

end PaperLib.Topology

/-! ### Sigma-compact and separable full-measure supports of tight measures -/

namespace PaperLib.MeasureTheory

section TightConcentration

/-- Every singleton tight Borel measure on a Hausdorff topological space with measurable open sets
concentrates almost everywhere on a countable union of compact sets. -/
theorem exists_isCompact_seq_ae_mem_iUnion_of_isTightMeasureSet
    {ℋ : Type*} [TopologicalSpace ℋ] [T2Space ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    {ν : Measure ℋ} (hTight : IsTightMeasureSet ({ν} : Set (Measure ℋ))) :
    ∃ K : ℕ → Set ℋ, (∀ j, IsCompact (K j)) ∧ MeasurableSet (⋃ j, K j) ∧
      ∀ᵐ x ∂ν, x ∈ ⋃ j, K j := by
  rcases exists_seq_strictAnti_tendsto (0 : ℝ≥0) with ⟨εs, -, hεs_pos, hεs_lim⟩
  have hex : ∀ j : ℕ, ∃ K : Set ℋ, IsCompact K ∧ ν Kᶜ ≤ (εs j : ℝ≥0∞) := fun j ↦ by
    obtain ⟨K, hKc, hKle⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight
      (εs j : ℝ≥0∞) (ENNReal.coe_pos.mpr (hεs_pos j))
    exact ⟨K, hKc, hKle ν rfl⟩
  choose K hK_comp hK_compl using hex
  have hmeas : MeasurableSet (⋃ j, K j) :=
    MeasurableSet.iUnion fun j ↦ (hK_comp j).isClosed.measurableSet
  refine ⟨K, hK_comp, hmeas, ?_⟩
  rw [ae_iff]
  have hcompl_le : ∀ j : ℕ, ν {x | x ∉ ⋃ i, K i} ≤ (εs j : ℝ≥0∞) := fun j ↦ by
    have hsub : {x | x ∉ ⋃ i, K i} ⊆ (K j)ᶜ := fun x hx hxK ↦ hx (mem_iUnion.mpr ⟨j, hxK⟩)
    exact (measure_mono hsub).trans (hK_compl j)
  have hlim0 : Tendsto (fun j ↦ (εs j : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa only [ENNReal.coe_zero] using ENNReal.tendsto_coe.mpr hεs_lim
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' hlim0 hcompl_le)

/-- Every singleton tight Borel measure on a metric Borel space concentrates almost everywhere on a
measurable separable subset. -/
theorem exists_measurableSet_isSeparable_ae_mem_of_isTightMeasureSet
    {ℋ : Type*} [MetricSpace ℋ] [MeasurableSpace ℋ] [BorelSpace ℋ]
    {ν : Measure ℋ} (hTight : IsTightMeasureSet ({ν} : Set (Measure ℋ))) :
    ∃ S : Set ℋ, MeasurableSet S ∧ TopologicalSpace.IsSeparable S ∧ ∀ᵐ x ∂ν, x ∈ S := by
  obtain ⟨K, hK_comp, hmeas, hae⟩ := exists_isCompact_seq_ae_mem_iUnion_of_isTightMeasureSet hTight
  exact ⟨⋃ j, K j, hmeas, .iUnion fun j ↦ (hK_comp j).isSeparable, hae⟩

end TightConcentration

end PaperLib.MeasureTheory

/-! ### Extended Continuous Mapping Theorem via closed-set Portmanteau -/

namespace PaperLib.MeasureTheory.TendstoInDistribution

section ExtendedContinuousMapping

private lemma aemeasurable_comp_of_measurable_domRestrict
    {Ω₀ ℋ 𝒦 : Type*} [MeasurableSpace Ω₀] [MeasurableSpace ℋ] [MeasurableSpace 𝒦]
    {ν : Measure Ω₀} {ℋ₀ : Set ℋ} (hℋ₀ : MeasurableSet ℋ₀) {f : ℋ → 𝒦}
    (hf : Measurable (ℋ₀.domRestrict f)) {Y : Ω₀ → ℋ} (hY : AEMeasurable Y ν)
    (hY_mem : ∀ᵐ ω ∂ν, Y ω ∈ ℋ₀) :
    AEMeasurable (fun ω ↦ f (Y ω)) ν := by
  classical
  rcases isEmpty_or_nonempty 𝒦 with h_empty | hne
  · exact (measurable_of_subsingleton_codomain _).aemeasurable
  · let k₀ : 𝒦 := hne.some
    let f_ext : ℋ → 𝒦 := fun x ↦ if hx : x ∈ ℋ₀ then ℋ₀.domRestrict f ⟨x, hx⟩ else k₀
    have hf_ext : Measurable f_ext := by
      intro A hA
      have h_eq : f_ext ⁻¹' A = Subtype.val '' (ℋ₀.domRestrict f ⁻¹' A) ∪
          (if k₀ ∈ A then ℋ₀ᶜ else ∅) := by
        ext x
        by_cases hx : x ∈ ℋ₀
        · simp only [f_ext, hx, ↓reduceDIte, mem_preimage, mem_union, mem_image, Subtype.exists,
            exists_and_right, exists_eq_right, exists_true_left, domRestrict_apply]
          refine ⟨Or.inl, fun h ↦ h.elim id fun hmem ↦ ?_⟩
          split_ifs at hmem <;> simp_all
        · by_cases hk : k₀ ∈ A
          · simp only [f_ext, hx, ↓reduceDIte, mem_preimage, hk, ↓reduceIte, mem_union, mem_image,
              Subtype.exists, mem_compl_iff, not_false_eq_true, or_true]
          · simp only [f_ext, hx, ↓reduceDIte, mem_preimage, hk, ↓reduceIte, mem_union, mem_image,
              Subtype.exists, mem_empty_iff_false, or_false, false_iff]
            rintro ⟨y, hy, -, rfl⟩
            exact hx hy
      rw [h_eq]
      refine ((MeasurableEmbedding.subtype_coe hℋ₀).measurableSet_image.mpr (hf hA)).union ?_
      split_ifs
      · exact hℋ₀.compl
      · exact MeasurableSet.empty
    refine (hf_ext.comp_aemeasurable hY).congr ?_
    filter_upwards [hY_mem] with ω hω
    simp only [Function.comp_apply, f_ext, hω, ↓reduceDIte, domRestrict_apply]

private lemma comp_seq_on_subset_tangential
    {ℋ 𝒦 Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    [PseudoMetricSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    {X : (n : ℕ) → Ω n → ℋ} {Z : Ω' → ℋ} {ℋ₀ ℋ_lim : Set ℋ}
    {g_n : ℕ → ℋ → 𝒦} {g : ℋ → 𝒦}
    (h_sub : ℋ_lim ⊆ ℋ₀)
    (h : TendstoInDistribution X atTop Z μ μ')
    (hseq : ∀ (u : ℕ → ℋ) (x : ℋ), (∀ n, u n ∈ ℋ₀) → x ∈ ℋ_lim →
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ g_n n (u n)) atTop (𝓝 (g x)))
    (hX_mem : ∀ n, ∀ᵐ ω ∂(μ n), X n ω ∈ ℋ₀)
    (hZ_mem : ∀ᵐ ω' ∂μ', Z ω' ∈ ℋ_lim)
    (h_meas_n : ∀ n, AEMeasurable (fun ω ↦ g_n n (X n ω)) (μ n))
    (h_meas_lim : AEMeasurable (fun ω' ↦ g (Z ω')) μ') :
    TendstoInDistribution (fun n ω ↦ g_n n (X n ω)) atTop (fun ω' ↦ g (Z ω')) μ μ' where
  forall_aemeasurable := h_meas_n
  aemeasurable_limit := h_meas_lim
  tendsto := by
    refine tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_
    let B : ℕ → Set ℋ := fun m ↦ closure (⋃ n ≥ m, {x ∈ ℋ₀ | g_n n x ∈ F})
    have hB_closed : ∀ m, IsClosed (B m) := fun _ ↦ isClosed_closure
    have hB_meas : ∀ m, MeasurableSet (B m) := fun m ↦ (hB_closed m).measurableSet
    have hB_anti : Antitone B := fun m₁ m₂ hm ↦
      closure_mono fun x hx ↦ by
        obtain ⟨n, hn, hx'⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨n, hm.trans hn, hx'⟩
    have h_step_n : ∀ m n, m ≤ n →
        ((μ n).map (fun ω ↦ g_n n (X n ω))) F ≤ ((μ n).map (X n)) (B m) := fun m n hmn ↦ by
      rw [Measure.map_apply_of_aemeasurable (h_meas_n n) hF.measurableSet,
        Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) (hB_meas m)]
      have hnull : (μ n) {ω | X n ω ∉ ℋ₀} = 0 := ae_iff.mp (hX_mem n)
      have hsub_ev : (fun ω ↦ g_n n (X n ω)) ⁻¹' F ⊆ X n ⁻¹' B m ∪ {ω | X n ω ∉ ℋ₀} := by
        intro ω hω
        by_cases hx : X n ω ∈ ℋ₀
        · refine Or.inl (subset_closure ?_)
          exact mem_iUnion₂.mpr ⟨n, hmn, hx, hω⟩
        · exact Or.inr hx
      calc
        (μ n) ((fun ω ↦ g_n n (X n ω)) ⁻¹' F)
            ≤ (μ n) (X n ⁻¹' B m ∪ {ω | X n ω ∉ ℋ₀}) := measure_mono hsub_ev
        _ ≤ (μ n) (X n ⁻¹' B m) + (μ n) {ω | X n ω ∉ ℋ₀} := measure_union_le _ _
        _ = (μ n) (X n ⁻¹' B m) := by rw [hnull, add_zero]
    have h_limsup_le_Bm : ∀ m,
        atTop.limsup (fun n ↦ ((μ n).map (fun ω ↦ g_n n (X n ω))) F) ≤
          (μ'.map Z) (B m) := fun m ↦ by
      have hev : ∀ᶠ n in atTop,
          ((μ n).map (fun ω ↦ g_n n (X n ω))) F ≤ ((μ n).map (X n)) (B m) :=
        (eventually_ge_atTop m).mono fun n hmn ↦ h_step_n m n hmn
      exact (limsup_le_limsup hev).trans
        (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto (hB_closed m))
    have h_lim_Bm : Tendsto (fun m ↦ (μ'.map Z) (B m)) atTop (𝓝 ((μ'.map Z) (⋂ m, B m))) :=
      tendsto_measure_iInter_atTop (fun m ↦ (hB_meas m).nullMeasurableSet) hB_anti
        ⟨0, measure_ne_top _ _⟩
    have h_limsup_le_iInter :
        atTop.limsup (fun n ↦ ((μ n).map (fun ω ↦ g_n n (X n ω))) F) ≤
          (μ'.map Z) (⋂ m, B m) :=
      ge_of_tendsto' h_lim_Bm h_limsup_le_Bm
    have h_inter_sub : (⋂ m, B m) ∩ ℋ_lim ⊆ g ⁻¹' F := by
      rintro x ⟨hx_inter, hx_lim⟩
      have hex_k : ∀ r : ℕ, ∃ n_r : ℕ, ∃ y : ℋ,
          r ≤ n_r ∧ y ∈ ℋ₀ ∧ g_n n_r y ∈ F ∧ dist y x < 1 / (r + 1 : ℝ) := fun r ↦ by
        have hx_Br : x ∈ B r := mem_iInter.mp hx_inter r
        obtain ⟨y, hy_mem, hy_dist⟩ :=
          Metric.mem_closure_iff.mp hx_Br (1 / (r + 1 : ℝ)) (by positivity)
        obtain ⟨n_r, hnr, hy_ℋ₀, hgy_F⟩ := mem_iUnion₂.mp hy_mem
        rw [dist_comm] at hy_dist
        exact ⟨n_r, y, hnr, hy_ℋ₀, hgy_F, hy_dist⟩
      choose n_seq y_seq hn_seq hy_ℋ₀ hgy_F hy_dist using hex_k
      have hy_lim : Tendsto y_seq atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hη))
        exact ⟨K, fun r hr ↦ (hy_dist r).trans (hK r hr)⟩
      obtain ⟨r, m, u, -, hm, hm_eq, hu_mem, hu_apply, hu_lim⟩ :=
        PaperLib.Topology.exists_strictMono_and_seq_tendsto
          (h_sub hx_lim) hy_ℋ₀ hy_lim n_seq hn_seq
      have hsub : Tendsto (fun k ↦ g_n (m k) (y_seq (r k))) atTop (𝓝 (g x)) := by
        have hgu := (hseq u x hu_mem hx_lim hu_lim).comp hm.tendsto_atTop
        exact hgu.congr fun k ↦ congrArg (g_n (m k)) (hu_apply k)
      exact hF.mem_of_tendsto hsub (.of_forall fun k ↦ hm_eq k ▸ hgy_F (r k))
    have hZ_null : μ' {ω' | Z ω' ∉ ℋ_lim} = 0 := ae_iff.mp hZ_mem
    have hZ_iInter_le : (μ'.map Z) (⋂ m, B m) ≤ (μ'.map (fun ω' ↦ g (Z ω'))) F := by
      rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit
          (MeasurableSet.iInter hB_meas),
        Measure.map_apply_of_aemeasurable h_meas_lim hF.measurableSet]
      have hpre_sub : Z ⁻¹' (⋂ m, B m) ⊆
          (fun ω' ↦ g (Z ω')) ⁻¹' F ∪ {ω' | Z ω' ∉ ℋ_lim} := by
        intro ω' hω'
        by_cases hz : Z ω' ∈ ℋ_lim
        · exact Or.inl (h_inter_sub ⟨hω', hz⟩)
        · exact Or.inr hz
      calc
        μ' (Z ⁻¹' (⋂ m, B m))
            ≤ μ' ((fun ω' ↦ g (Z ω')) ⁻¹' F ∪ {ω' | Z ω' ∉ ℋ_lim}) :=
          measure_mono hpre_sub
        _ ≤ μ' ((fun ω' ↦ g (Z ω')) ⁻¹' F) + μ' {ω' | Z ω' ∉ ℋ_lim} :=
          measure_union_le _ _
        _ = μ' ((fun ω' ↦ g (Z ω')) ⁻¹' F) := by rw [hZ_null, add_zero]
    exact h_limsup_le_iInter.trans hZ_iInter_le

/-- **Extended Continuous Mapping Theorem** (ambient-domain form on a measurable subset `ℋ₀ ⊆ ℋ`):
if `X n` converges in distribution to `Z` in a pseudometric space `ℋ` with measurable open sets,
`X n` and `Z` take values almost everywhere in a measurable subset `ℋ₀`, each `g_n n ∘ X n` is
almost everywhere measurable into a pseudometric Borel space `𝒦`, and `u n → x` in `ℋ₀` implies
`g_n n (u n) → g x` in `𝒦`, then `g ∘ Z` is almost everywhere measurable and `g_n n ∘ X n`
converges in distribution to `g ∘ Z`. -/
theorem comp_seq_on_subset
    {ℋ 𝒦 Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    [PseudoMetricSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    {X : (n : ℕ) → Ω n → ℋ} {Z : Ω' → ℋ} {ℋ₀ : Set ℋ}
    {g_n : ℕ → ℋ → 𝒦} {g : ℋ → 𝒦}
    (h : TendstoInDistribution X atTop Z μ μ')
    (hℋ₀ : MeasurableSet ℋ₀)
    (hseq : ∀ (u : ℕ → ℋ) (x : ℋ), (∀ n, u n ∈ ℋ₀) → x ∈ ℋ₀ →
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ g_n n (u n)) atTop (𝓝 (g x)))
    (hX_mem : ∀ n, ∀ᵐ ω ∂(μ n), X n ω ∈ ℋ₀)
    (hZ_mem : ∀ᵐ ω' ∂μ', Z ω' ∈ ℋ₀)
    (h_meas_n : ∀ n, AEMeasurable (fun ω ↦ g_n n (X n ω)) (μ n)) :
    TendstoInDistribution (fun n ω ↦ g_n n (X n ω)) atTop (fun ω' ↦ g (Z ω')) μ μ' := by
  have hg_cont : Continuous (ℋ₀.domRestrict g) :=
    continuousOn_iff_continuous_domRestrict.mp
      (PaperLib.Topology.continuousOn_of_tendsto_seq_apply hseq)
  have h_meas_lim : AEMeasurable (fun ω' ↦ g (Z ω')) μ' :=
    aemeasurable_comp_of_measurable_domRestrict hℋ₀ hg_cont.measurable h.aemeasurable_limit hZ_mem
  exact comp_seq_on_subset_tangential Subset.rfl h hseq hX_mem hZ_mem h_meas_n h_meas_lim

/-- **Extended Continuous Mapping Theorem** on a measurable subset `ℋ₀ ⊆ ℋ` when each domain
restriction `ℋ₀.domRestrict (g_n n)` is measurable. -/
theorem comp_seq_on_subset_of_measurable_restrict
    {ℋ 𝒦 Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    [PseudoMetricSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    {X : (n : ℕ) → Ω n → ℋ} {Z : Ω' → ℋ} {ℋ₀ : Set ℋ}
    {g_n : ℕ → ℋ → 𝒦} {g : ℋ → 𝒦}
    (h : TendstoInDistribution X atTop Z μ μ')
    (hℋ₀ : MeasurableSet ℋ₀)
    (hseq : ∀ (u : ℕ → ℋ) (x : ℋ), (∀ n, u n ∈ ℋ₀) → x ∈ ℋ₀ →
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ g_n n (u n)) atTop (𝓝 (g x)))
    (hX_mem : ∀ n, ∀ᵐ ω ∂(μ n), X n ω ∈ ℋ₀)
    (hZ_mem : ∀ᵐ ω' ∂μ', Z ω' ∈ ℋ₀)
    (h_meas_n : ∀ n, Measurable (ℋ₀.domRestrict (g_n n))) :
    TendstoInDistribution (fun n ω ↦ g_n n (X n ω)) atTop (fun ω' ↦ g (Z ω')) μ μ' :=
  comp_seq_on_subset h hℋ₀ hseq hX_mem hZ_mem fun n ↦
    aemeasurable_comp_of_measurable_domRestrict hℋ₀ (h_meas_n n) (h.forall_aemeasurable n)
      (hX_mem n)

/-- **Extended Continuous Mapping Theorem** on the full ambient space (`ℋ₀ = Set.univ`). -/
theorem comp_seq
    {ℋ 𝒦 Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    [PseudoMetricSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    {X : (n : ℕ) → Ω n → ℋ} {Z : Ω' → ℋ}
    {g_n : ℕ → ℋ → 𝒦} {g : ℋ → 𝒦}
    (h : TendstoInDistribution X atTop Z μ μ')
    (hseq : ∀ (u : ℕ → ℋ) (x : ℋ),
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ g_n n (u n)) atTop (𝓝 (g x)))
    (h_meas_n : ∀ n, AEMeasurable (fun ω ↦ g_n n (X n ω)) (μ n)) :
    TendstoInDistribution (fun n ω ↦ g_n n (X n ω)) atTop (fun ω' ↦ g (Z ω')) μ μ' :=
  comp_seq_on_subset h MeasurableSet.univ (fun u x _ _ hu ↦ hseq u x hu)
    (fun _ ↦ .of_forall fun _ ↦ mem_univ _) (.of_forall fun _ ↦ mem_univ _) h_meas_n

/-- **Extended Continuous Mapping Theorem** on the full ambient space for globally measurable maps
`g_n n : ℋ → 𝒦`. -/
theorem comp_seq_of_measurable
    {ℋ 𝒦 Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    [PseudoMetricSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    {X : (n : ℕ) → Ω n → ℋ} {Z : Ω' → ℋ}
    {g_n : ℕ → ℋ → 𝒦} {g : ℋ → 𝒦}
    (h : TendstoInDistribution X atTop Z μ μ')
    (hseq : ∀ (u : ℕ → ℋ) (x : ℋ),
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ g_n n (u n)) atTop (𝓝 (g x)))
    (h_meas_n : ∀ n, Measurable (g_n n)) :
    TendstoInDistribution (fun n ω ↦ g_n n (X n ω)) atTop (fun ω' ↦ g (Z ω')) μ μ' :=
  comp_seq h hseq fun n ↦ (h_meas_n n).comp_aemeasurable (h.forall_aemeasurable n)

/-- **Extended Continuous Mapping Theorem** (subtype-domain form): for a measurable subset
`ℋ₀ ⊆ ℋ`, measurable maps `I_n n, I : ℋ₀ → 𝒦` satisfying `u n → x ⟹ I_n n (u n) → I x` in `ℋ₀`,
and random elements `H_n n` and `H` valued in `ℋ₀` with `H_n →ᵈ H` in `ℋ`, the compositions
`ω ↦ I_n n ⟨H_n n ω, hH_n n ω⟩` converge in distribution to `ω' ↦ I ⟨H ω', hH ω'⟩` in `𝒦`. -/
theorem comp_seq_subtype
    {ℋ 𝒦 Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    [PseudoMetricSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    {H_n : (n : ℕ) → Ω n → ℋ} {H : Ω' → ℋ} {ℋ₀ : Set ℋ}
    {I_n : ℕ → ℋ₀ → 𝒦} {I : ℋ₀ → 𝒦}
    (h : TendstoInDistribution H_n atTop H μ μ')
    (hℋ₀ : MeasurableSet ℋ₀)
    (hI_n : ∀ n, Measurable (I_n n)) (hI : Measurable I)
    (hseq : ∀ (u : ℕ → ℋ₀) (x : ℋ₀),
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ I_n n (u n)) atTop (𝓝 (I x)))
    (hH_n : ∀ n ω, H_n n ω ∈ ℋ₀) (hH : ∀ ω', H ω' ∈ ℋ₀) :
    TendstoInDistribution (fun n ω ↦ I_n n ⟨H_n n ω, hH_n n ω⟩) atTop
      (fun ω' ↦ I ⟨H ω', hH ω'⟩) μ μ' := by
  classical
  rcases isEmpty_or_nonempty 𝒦 with h_empty | hne
  · exact tendstoInDistribution_of_isEmpty
  · let k₀ : 𝒦 := hne.some
    let g_n : ℕ → ℋ → 𝒦 := fun n x ↦ if hx : x ∈ ℋ₀ then I_n n ⟨x, hx⟩ else k₀
    let g : ℋ → 𝒦 := fun x ↦ if hx : x ∈ ℋ₀ then I ⟨x, hx⟩ else k₀
    have hg_n_res : ∀ n, ℋ₀.domRestrict (g_n n) = I_n n := fun n ↦ by
      ext ⟨x, hx⟩
      simp only [domRestrict_apply, g_n, hx, ↓reduceDIte]
    have hg_res : ℋ₀.domRestrict g = I := by
      ext ⟨x, hx⟩
      simp only [domRestrict_apply, g, hx, ↓reduceDIte]
    have hg_seq : ∀ (u : ℕ → ℋ) (x : ℋ), (∀ n, u n ∈ ℋ₀) → x ∈ ℋ₀ →
        Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ g_n n (u n)) atTop (𝓝 (g x)) := by
      intro u x hu hx hu_lim
      have hu' : Tendsto (fun n ↦ (⟨u n, hu n⟩ : ℋ₀)) atTop (𝓝 (⟨x, hx⟩ : ℋ₀)) :=
        tendsto_subtype_rng.mpr hu_lim
      have hgx : g x = I ⟨x, hx⟩ := by simp only [g, hx, ↓reduceDIte]
      rw [hgx]
      refine (hseq _ _ hu').congr fun n ↦ ?_
      simp only [g_n, hu n, ↓reduceDIte]
    have h_meas_n : ∀ n, AEMeasurable (fun ω ↦ g_n n (H_n n ω)) (μ n) := fun n ↦
      aemeasurable_comp_of_measurable_domRestrict hℋ₀ (hg_n_res n ▸ hI_n n)
        (h.forall_aemeasurable n) (.of_forall (hH_n n))
    have h_meas_lim : AEMeasurable (fun ω' ↦ g (H ω')) μ' :=
      aemeasurable_comp_of_measurable_domRestrict hℋ₀ (hg_res ▸ hI)
        h.aemeasurable_limit (.of_forall hH)
    have hres := comp_seq_on_subset_tangential Subset.rfl h hg_seq
      (fun n ↦ .of_forall (hH_n n)) (.of_forall hH) h_meas_n h_meas_lim
    exact hres.congr (fun n ↦ .of_forall fun ω ↦ by simp only [g_n, hH_n n ω, ↓reduceDIte])
      (.of_forall fun ω' ↦ by simp only [g, hH ω', ↓reduceDIte])

/-- **Extended Continuous Mapping Theorem** (subtype-domain form with tight limit law on metric
Borel spaces, matching van der Vaart and Wellner, 1996, Theorem 1.11.1 under tightness): the tight
limit law `μ'.map H` concentrates on a σ-compact separable Borel subset `S ⊆ ℋ`, and sequential
convergence `u n → x ⟹ I_n n (u n) → I x` yields `I_n n (H_n n) →ᵈ I H` in `𝒦`. -/
theorem comp_seq_subtype_of_isTightMeasureSet
    {ℋ 𝒦 Ω' : Type*} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    [MetricSpace ℋ] [MeasurableSpace ℋ] [BorelSpace ℋ]
    [MetricSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    {H_n : (n : ℕ) → Ω n → ℋ} {H : Ω' → ℋ} {ℋ₀ : Set ℋ}
    {I_n : ℕ → ℋ₀ → 𝒦} {I : ℋ₀ → 𝒦}
    (h : TendstoInDistribution H_n atTop H μ μ')
    (hTight : IsTightMeasureSet ({μ'.map H} : Set (Measure ℋ)))
    (hℋ₀ : MeasurableSet ℋ₀)
    (hI_n : ∀ n, Measurable (I_n n)) (hI : Measurable I)
    (hseq : ∀ (u : ℕ → ℋ₀) (x : ℋ₀),
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ I_n n (u n)) atTop (𝓝 (I x)))
    (hH_n : ∀ n ω, H_n n ω ∈ ℋ₀) (hH : ∀ ω', H ω' ∈ ℋ₀) :
    TendstoInDistribution (fun n ω ↦ I_n n ⟨H_n n ω, hH_n n ω⟩) atTop
      (fun ω' ↦ I ⟨H ω', hH ω'⟩) μ μ' := by
  classical
  rcases isEmpty_or_nonempty 𝒦 with h_empty | hne
  · exact tendstoInDistribution_of_isEmpty
  · let k₀ : 𝒦 := hne.some
    obtain ⟨S, hS_meas, -, hS_ae_map⟩ :=
      PaperLib.MeasureTheory.exists_measurableSet_isSeparable_ae_mem_of_isTightMeasureSet hTight
    have hH_S : ∀ᵐ ω' ∂μ', H ω' ∈ ℋ₀ ∩ S := by
      have hS_ae : ∀ᵐ ω' ∂μ', H ω' ∈ S := (ae_map_iff h.aemeasurable_limit hS_meas).mp hS_ae_map
      filter_upwards [hS_ae] with ω' hω' using ⟨hH ω', hω'⟩
    let g_n : ℕ → ℋ → 𝒦 := fun n x ↦ if hx : x ∈ ℋ₀ then I_n n ⟨x, hx⟩ else k₀
    let g : ℋ → 𝒦 := fun x ↦ if hx : x ∈ ℋ₀ then I ⟨x, hx⟩ else k₀
    have hg_n_res : ∀ n, ℋ₀.domRestrict (g_n n) = I_n n := fun n ↦ by
      ext ⟨x, hx⟩
      simp only [domRestrict_apply, g_n, hx, ↓reduceDIte]
    have hg_res : ℋ₀.domRestrict g = I := by
      ext ⟨x, hx⟩
      simp only [domRestrict_apply, g, hx, ↓reduceDIte]
    have hg_seq : ∀ (u : ℕ → ℋ) (x : ℋ), (∀ n, u n ∈ ℋ₀) → x ∈ ℋ₀ ∩ S →
        Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ g_n n (u n)) atTop (𝓝 (g x)) := by
      intro u x hu hx hu_lim
      have hu' : Tendsto (fun n ↦ (⟨u n, hu n⟩ : ℋ₀)) atTop (𝓝 (⟨x, hx.1⟩ : ℋ₀)) :=
        tendsto_subtype_rng.mpr hu_lim
      have hgx : g x = I ⟨x, hx.1⟩ := by simp only [g, hx.1, ↓reduceDIte]
      rw [hgx]
      refine (hseq _ _ hu').congr fun n ↦ ?_
      simp only [g_n, hu n, ↓reduceDIte]
    have h_meas_n : ∀ n, AEMeasurable (fun ω ↦ g_n n (H_n n ω)) (μ n) := fun n ↦
      aemeasurable_comp_of_measurable_domRestrict hℋ₀ (hg_n_res n ▸ hI_n n)
        (h.forall_aemeasurable n) (.of_forall (hH_n n))
    have h_meas_lim : AEMeasurable (fun ω' ↦ g (H ω')) μ' :=
      aemeasurable_comp_of_measurable_domRestrict hℋ₀ (hg_res ▸ hI)
        h.aemeasurable_limit (.of_forall hH)
    have hres := comp_seq_on_subset_tangential inter_subset_left h hg_seq
      (fun n ↦ .of_forall (hH_n n)) hH_S h_meas_n h_meas_lim
    exact hres.congr (fun n ↦ .of_forall fun ω ↦ by simp only [g_n, hH_n n ω, ↓reduceDIte])
      (.of_forall fun ω' ↦ by simp only [g, hH ω', ↓reduceDIte])

end ExtendedContinuousMapping

end PaperLib.MeasureTheory.TendstoInDistribution

/-! ### Extended Continuous Mapping Theorem for `ProbabilityMeasure`s -/

namespace PaperLib.MeasureTheory.ProbabilityMeasure

section ExtendedContinuousMapping

/-- **Extended Continuous Mapping Theorem** for `ProbabilityMeasure`s on a measurable subset
`ℋ₀ ⊆ ℋ`: if `μs n → μ` weakly in `ProbabilityMeasure ℋ`, each `μs n` and `μ` concentrate almost
everywhere on `ℋ₀`, each `g_n n` is `(μs n)`-a.e. measurable into a pseudometric Borel space `𝒦`,
and `u n → x` in `ℋ₀` implies `g_n n (u n) → g x` in `𝒦`, then `(μs n).map (g_n n) → μ.map g`
weakly in `ProbabilityMeasure 𝒦`. -/
theorem tendsto_map_seq_on_subset
    {ℋ 𝒦 : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    [PseudoMetricSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    {μs : ℕ → ProbabilityMeasure ℋ} {μ : ProbabilityMeasure ℋ} {ℋ₀ : Set ℋ}
    {g_n : ℕ → ℋ → 𝒦} {g : ℋ → 𝒦}
    (hlim : Tendsto μs atTop (𝓝 μ)) (hℋ₀ : MeasurableSet ℋ₀)
    (hseq : ∀ (u : ℕ → ℋ) (x : ℋ), (∀ n, u n ∈ ℋ₀) → x ∈ ℋ₀ →
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ g_n n (u n)) atTop (𝓝 (g x)))
    (hμs_mem : ∀ n, ∀ᵐ x ∂(μs n : Measure ℋ), x ∈ ℋ₀)
    (hμ_mem : ∀ᵐ x ∂(μ : Measure ℋ), x ∈ ℋ₀)
    (h_meas_n : ∀ n, AEMeasurable (g_n n) (μs n)) :
    Tendsto (fun n ↦ (μs n).map (g_n n)) atTop (𝓝 (μ.map g)) := by
  have htd_id : TendstoInDistribution (fun _ : ℕ ↦ (id : ℋ → ℋ)) atTop (id : ℋ → ℋ)
      (fun n ↦ (μs n : Measure ℋ)) (μ : Measure ℋ) :=
    { forall_aemeasurable := fun _ ↦ measurable_id.aemeasurable
      aemeasurable_limit := measurable_id.aemeasurable
      tendsto := by
        have hlim_eq : (⟨(μ : Measure ℋ).map (id : ℋ → ℋ), inferInstance⟩ :
            ProbabilityMeasure ℋ) = μ :=
          ProbabilityMeasure.toMeasure_injective Measure.map_id
        rw [hlim_eq]
        refine hlim.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
        simpa only [ProbabilityMeasure.coe_mk] using Measure.map_id.symm }
  exact (PaperLib.MeasureTheory.TendstoInDistribution.comp_seq_on_subset
    htd_id hℋ₀ hseq hμs_mem hμ_mem h_meas_n).tendsto

/-- **Extended Continuous Mapping Theorem** for `ProbabilityMeasure`s when each domain restriction
`ℋ₀.domRestrict (g_n n)` is measurable. -/
theorem tendsto_map_seq_on_subset_of_measurable_restrict
    {ℋ 𝒦 : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    [PseudoMetricSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    {μs : ℕ → ProbabilityMeasure ℋ} {μ : ProbabilityMeasure ℋ} {ℋ₀ : Set ℋ}
    {g_n : ℕ → ℋ → 𝒦} {g : ℋ → 𝒦}
    (hlim : Tendsto μs atTop (𝓝 μ)) (hℋ₀ : MeasurableSet ℋ₀)
    (hseq : ∀ (u : ℕ → ℋ) (x : ℋ), (∀ n, u n ∈ ℋ₀) → x ∈ ℋ₀ →
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ g_n n (u n)) atTop (𝓝 (g x)))
    (hμs_mem : ∀ n, ∀ᵐ x ∂(μs n : Measure ℋ), x ∈ ℋ₀)
    (hμ_mem : ∀ᵐ x ∂(μ : Measure ℋ), x ∈ ℋ₀)
    (h_meas_n : ∀ n, Measurable (ℋ₀.domRestrict (g_n n))) :
    Tendsto (fun n ↦ (μs n).map (g_n n)) atTop (𝓝 (μ.map g)) := by
  have htd_id : TendstoInDistribution (fun _ : ℕ ↦ (id : ℋ → ℋ)) atTop (id : ℋ → ℋ)
      (fun n ↦ (μs n : Measure ℋ)) (μ : Measure ℋ) :=
    { forall_aemeasurable := fun _ ↦ measurable_id.aemeasurable
      aemeasurable_limit := measurable_id.aemeasurable
      tendsto := by
        have hlim_eq : (⟨(μ : Measure ℋ).map (id : ℋ → ℋ), inferInstance⟩ :
            ProbabilityMeasure ℋ) = μ :=
          ProbabilityMeasure.toMeasure_injective Measure.map_id
        rw [hlim_eq]
        refine hlim.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
        simpa only [ProbabilityMeasure.coe_mk] using Measure.map_id.symm }
  exact (PaperLib.MeasureTheory.TendstoInDistribution.comp_seq_on_subset_of_measurable_restrict
    htd_id hℋ₀ hseq hμs_mem hμ_mem h_meas_n).tendsto

/-- **Extended Continuous Mapping Theorem** for `ProbabilityMeasure`s on the full space `ℋ`. -/
theorem tendsto_map_seq
    {ℋ 𝒦 : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    [PseudoMetricSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    {μs : ℕ → ProbabilityMeasure ℋ} {μ : ProbabilityMeasure ℋ}
    {g_n : ℕ → ℋ → 𝒦} {g : ℋ → 𝒦}
    (hlim : Tendsto μs atTop (𝓝 μ))
    (hseq : ∀ (u : ℕ → ℋ) (x : ℋ),
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ g_n n (u n)) atTop (𝓝 (g x)))
    (h_meas_n : ∀ n, AEMeasurable (g_n n) (μs n)) :
    Tendsto (fun n ↦ (μs n).map (g_n n)) atTop (𝓝 (μ.map g)) :=
  tendsto_map_seq_on_subset hlim MeasurableSet.univ (fun u x _ _ hu ↦ hseq u x hu)
    (fun _ ↦ .of_forall fun _ ↦ mem_univ _) (.of_forall fun _ ↦ mem_univ _) h_meas_n

/-- **Extended Continuous Mapping Theorem** for `ProbabilityMeasure`s and globally measurable maps
`g_n n : ℋ → 𝒦`. -/
theorem tendsto_map_seq_of_measurable
    {ℋ 𝒦 : Type*} [PseudoMetricSpace ℋ] [MeasurableSpace ℋ] [OpensMeasurableSpace ℋ]
    [PseudoMetricSpace 𝒦] [MeasurableSpace 𝒦] [BorelSpace 𝒦]
    {μs : ℕ → ProbabilityMeasure ℋ} {μ : ProbabilityMeasure ℋ}
    {g_n : ℕ → ℋ → 𝒦} {g : ℋ → 𝒦}
    (hlim : Tendsto μs atTop (𝓝 μ))
    (hseq : ∀ (u : ℕ → ℋ) (x : ℋ),
      Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ g_n n (u n)) atTop (𝓝 (g x)))
    (h_meas_n : ∀ n, Measurable (g_n n)) :
    Tendsto (fun n ↦ (μs n).map (g_n n)) atTop (𝓝 (μ.map g)) :=
  tendsto_map_seq hlim hseq fun n ↦ (h_meas_n n).aemeasurable

end ExtendedContinuousMapping

/-! ### Benchmark witnesses and pointwise-convergence sharpness counterexample -/

section SharpnessWitnesses

/-- Positive benchmark witness for `PaperLib.MeasureTheory.TendstoInDistribution.comp_seq`:
applying the non-constant shift sequence `g_n n x = x + 1 / (n + 1)` to random variables with
shifted Gaussian laws `gaussianReal (1 / (n + 1)) 1 → gaussianReal 0 1` yields convergence in
distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_gaussianReal_add_inv_succ :
    TendstoInDistribution (fun (n : ℕ) (x : ℝ) ↦ x + 1 / (n + 1 : ℝ)) atTop (id : ℝ → ℝ)
      (fun n ↦ ProbabilityTheory.gaussianReal (1 / (n + 1 : ℝ)) 1)
      (ProbabilityTheory.gaussianReal 0 1) := by
  let γ₀ : Measure ℝ := ProbabilityTheory.gaussianReal 0 1
  let shift (n : ℕ) (x : ℝ) : ℝ := x + 1 / (n + 1 : ℝ)
  have hshift_meas : ∀ n, Measurable (shift n) := fun _ ↦ by fun_prop
  have hbase_shift : TendstoInDistribution shift atTop (id : ℝ → ℝ) (fun _ ↦ γ₀) γ₀ := by
    refine tendstoInDistribution_of_ae_tendsto (fun n ↦ (hshift_meas n).aemeasurable)
      measurable_id.aemeasurable (.of_forall fun x ↦ ?_)
    simpa only [shift, id_eq, add_zero] using
      (tendsto_const_nhds (x := x)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hmap_eq : ∀ n, γ₀.map (shift n) = ProbabilityTheory.gaussianReal (1 / (n + 1 : ℝ)) 1 :=
    fun n ↦ by
      simpa only [γ₀, shift, zero_add] using
        ProbabilityTheory.gaussianReal_map_add_const (μ := 0) (v := 1) (1 / (n + 1 : ℝ))
  have hbase : TendstoInDistribution (fun _ : ℕ ↦ (id : ℝ → ℝ)) atTop (id : ℝ → ℝ)
      (fun n ↦ ProbabilityTheory.gaussianReal (1 / (n + 1 : ℝ)) 1) γ₀ :=
    { forall_aemeasurable := fun _ ↦ measurable_id.aemeasurable
      aemeasurable_limit := measurable_id.aemeasurable
      tendsto := by
        refine hbase_shift.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
        simpa only [ProbabilityMeasure.coe_mk] using (hmap_eq n).trans Measure.map_id.symm }
  refine PaperLib.MeasureTheory.TendstoInDistribution.comp_seq_of_measurable
    hbase (fun u x hu ↦ ?_) hshift_meas
  simpa only [shift, id_eq, add_zero] using
    hu.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Existential positive witness for `tendsto_map_seq`: there exist pairwise distinct Gaussian laws
`μs n = gaussianReal (1 / (n + 1)) 1` converging weakly to `μ = gaussianReal 0 1` and pairwise
distinct maps `g_n n x = x + 1 / (n + 1)` distinct from `id` whose pushforwards `(μs n).map (g_n n)`
converge weakly to `μ`. -/
theorem exists_tendsto_map_seq_gaussianReal_shift :
    ∃ (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ) (g_n : ℕ → ℝ → ℝ),
      Function.Injective g_n ∧ (∀ n, g_n n ≠ id) ∧ (∀ n, μs n ≠ μ) ∧
        Tendsto μs atTop (𝓝 μ) ∧
        Tendsto (fun n ↦ (μs n).map (g_n n)) atTop (𝓝 (μ.map id)) := by
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨ProbabilityTheory.gaussianReal (1 / (n + 1 : ℝ)) 1, inferInstance⟩
  let μ : ProbabilityMeasure ℝ := ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩
  let g_n : ℕ → ℝ → ℝ := fun n x ↦ x + 1 / (n + 1 : ℝ)
  have hinj : Function.Injective g_n := by
    intro m n hmn
    have h0 := congrFun hmn 0
    simp only [g_n, zero_add, one_div, inv_inj] at h0
    exact Nat.cast_injective (add_right_cancel h0)
  have hne_id : ∀ n, g_n n ≠ id := fun n h ↦ by
    have h0 := congrFun h 0
    simp only [g_n, zero_add, id_eq] at h0
    exact (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)).ne' h0
  have hne_μ : ∀ n, μs n ≠ μ := fun n h ↦ by
    have hm : ∫ x, x ∂((μs n : ProbabilityMeasure ℝ) : Measure ℝ) =
        ∫ x, x ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ) := by rw [h]
    simp only [μs, μ, ProbabilityMeasure.coe_mk, ProbabilityTheory.integral_id_gaussianReal] at hm
    exact (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ)).ne' hm
  have htd := tendstoInDistribution_gaussianReal_add_inv_succ
  have hlim_μs : Tendsto μs atTop (𝓝 μ) := by
    let shift (n : ℕ) (x : ℝ) : ℝ := x + 1 / (n + 1 : ℝ)
    have hbase_shift : TendstoInDistribution shift atTop (id : ℝ → ℝ)
        (fun _ ↦ ProbabilityTheory.gaussianReal 0 1) (ProbabilityTheory.gaussianReal 0 1) := by
      refine tendstoInDistribution_of_ae_tendsto (fun _ ↦ by fun_prop) measurable_id.aemeasurable
        (.of_forall fun x ↦ ?_)
      simpa only [shift, id_eq, add_zero] using
        (tendsto_const_nhds (x := x)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlim_id : (ProbabilityTheory.gaussianReal 0 1).map (id : ℝ → ℝ) =
        ProbabilityTheory.gaussianReal 0 1 := Measure.map_id
    have hlim_eq : (⟨(ProbabilityTheory.gaussianReal 0 1).map (id : ℝ → ℝ), inferInstance⟩ :
        ProbabilityMeasure ℝ) = μ := ProbabilityMeasure.toMeasure_injective hlim_id
    rw [← hlim_eq]
    refine hbase_shift.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    simpa only [μs, ProbabilityMeasure.coe_mk, shift, zero_add] using
      ProbabilityTheory.gaussianReal_map_add_const (μ := 0) (v := 1) (1 / (n + 1 : ℝ))
  have hlim_map : Tendsto (fun n ↦ (μs n).map (g_n n)) atTop (𝓝 (μ.map id)) := htd.tendsto
  exact ⟨μs, μ, g_n, hinj, hne_id, hne_μ, hlim_μs, hlim_map⟩

/-- Sharpness counterexample showing that pointwise convergence `g_n n x → g x` everywhere on `ℝ`
(even for globally continuous maps `g_n n` and `g = 0`) does **not** suffice for weak convergence
`(μs n).map (g_n n) → μ.map g` when the sequential convergence condition
`u n → x ⟹ g_n n (u n) → g x` fails: for `μs n = dirac (1 / (n + 1)) → dirac 0` and
`g_n n x = max 0 (1 - |(n + 1) * x - 1|)`, each pushforward `(μs n).map (g_n n)` equals `dirac 1`
and fails to converge weakly to `dirac 0`. -/
theorem exists_pointwise_tendsto_not_tendsto_map_seq :
    ∃ (μs : ℕ → ProbabilityMeasure ℝ) (μ : ProbabilityMeasure ℝ)
      (g_n : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
      (∀ n, Continuous (g_n n)) ∧ Continuous g ∧
        Tendsto μs atTop (𝓝 μ) ∧
        (∀ x : ℝ, Tendsto (fun n ↦ g_n n x) atTop (𝓝 (g x))) ∧
        (∀ n, (μs n).map (g_n n) = ⟨Measure.dirac 1, inferInstance⟩) ∧
        μ.map g = ⟨Measure.dirac 0, inferInstance⟩ ∧
        ¬ Tendsto (fun n ↦ (μs n).map (g_n n)) atTop (𝓝 (μ.map g)) := by
  let μs : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨Measure.dirac (1 / (n + 1 : ℝ)), inferInstance⟩
  let μ : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  let g_n : ℕ → ℝ → ℝ := fun n x ↦ max 0 (1 - |((n : ℝ) + 1) * x - 1|)
  let g : ℝ → ℝ := fun _ ↦ 0
  have hg_n_cont : ∀ n, Continuous (g_n n) := fun _ ↦ by fun_prop
  have hg_cont : Continuous g := continuous_const
  have hlim_μs : Tendsto μs atTop (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]
    intro f
    simp only [μs, μ, ProbabilityMeasure.coe_mk, lintegral_dirac]
    exact (ENNReal.continuous_coe.comp f.continuous).tendsto 0 |>.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hpointwise : ∀ x : ℝ, Tendsto (fun n ↦ g_n n x) atTop (𝓝 (g x)) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    rcases le_or_gt x 0 with hx | hx
    · refine .of_forall fun n ↦ ?_
      have hmul : ((n : ℝ) + 1) * x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hx
      have habs : 1 ≤ |((n : ℝ) + 1) * x - 1| := by
        rw [abs_of_nonpos (by linarith)]
        linarith
      exact (max_eq_left (sub_nonpos.mpr habs)).symm
    · obtain ⟨N, hN⟩ := exists_nat_ge (2 / x)
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hn_real : 2 / x ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      have hmul : 2 ≤ ((n : ℝ) + 1) * x := by
        have h2 : 2 ≤ (n : ℝ) * x := (div_le_iff₀ hx).mp hn_real
        nlinarith
      have habs : 1 ≤ |((n : ℝ) + 1) * x - 1| :=
        (by linarith : (1 : ℝ) ≤ ((n : ℝ) + 1) * x - 1).trans (le_abs_self _)
      exact (max_eq_left (sub_nonpos.mpr habs)).symm
  have hmap_n : ∀ n, (μs n).map (g_n n) = ⟨Measure.dirac 1, inferInstance⟩ := fun n ↦ by
    refine ProbabilityMeasure.toMeasure_injective ?_
    change ((Measure.dirac (1 / (n + 1 : ℝ))).map (g_n n)) = Measure.dirac 1
    rw [Measure.map_dirac' (hg_n_cont n).measurable]
    congr 1
    have h1 : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 :=
      mul_one_div_cancel (by positivity)
    simp only [g_n, h1, sub_self, abs_zero, sub_zero, zero_le_one, max_eq_right]
  have hmap_0 : μ.map g = ⟨Measure.dirac 0, inferInstance⟩ := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    change ((Measure.dirac (0 : ℝ)).map g) = Measure.dirac 0
    rw [Measure.map_dirac' hg_cont.measurable]
  have hnot_lim : ¬ Tendsto (fun n ↦ (μs n).map (g_n n)) atTop (𝓝 (μ.map g)) := by
    intro hbad
    have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hbad
      (isClosed_singleton (x := (1 : ℝ)))
    simp only [hmap_n, hmap_0, limsup_const, ProbabilityMeasure.coe_mk] at hport
    have h1_val : (Measure.dirac (1 : ℝ)) {1} = 1 := by simp
    have h0_val : (Measure.dirac (0 : ℝ)) {1} = 0 := by simp
    rw [h1_val, h0_val] at hport
    exact one_ne_zero (nonpos_iff_eq_zero.mp hport)
  exact ⟨μs, μ, g_n, g, hg_n_cont, hg_cont, hlim_μs, hpointwise, hmap_n, hmap_0, hnot_lim⟩

end SharpnessWitnesses

end PaperLib.MeasureTheory.ProbabilityMeasure
