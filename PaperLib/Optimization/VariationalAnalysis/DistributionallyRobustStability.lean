module

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Voronoi Discretization and Stability of Kantorovich Minimax Programs

This module develops quantitative stability and finite-support discretization theory for
Wasserstein-1 (Kantorovich) distributionally robust minimax programs on pseudometric spaces,
reusing `Metric.voronoiCell` from `PaperLib.Probability.StochasticGeometry.VoronoiTessellation`
and `TauCeti.wassersteinEDist` / Kantorovich–Rubinstein weak duality from `TauCeti`:

1. **Indexed measurable Voronoi partitions and projection measures**: `IsVoronoiPartition`,
   canonical index-ordered tie-breaking cells `canonicalVoronoiCell`, discrete atomic projection
   measures `voronoiProjectionMeasure`, and the exact Wasserstein-1 quantization bound
   `wassersteinEDist_one_voronoiProjection_le`.
2. **Parametric optimization stability (Liu–Xu Lemma 3.8)**: uniform infimum perturbation
   (`abs_sInf_sub_sInf_le_of_uniform`), closedness of minimizers under uniform convergence
   (`isMinOn_of_tendsto_uniform`), pointwise distance-to-argmin convergence on compact feasible
   sets (`tendsto_infDist_argmin_of_compact`), and full-set excess-distance convergence of
   minimizer sets (`tendsto_sSup_infDist_argmin_of_compact`).
3. **Kantorovich balls, $3\beta_V$ Hausdorff stability, and minimax perturbation bounds**:
   `kantorovichBall`, `discreteKantorovichMeasureBall`, mixture convexity of
   `TauCeti.wassersteinEDist 1`, radial retraction onto Kantorovich balls, the Pichler–Xu /
   Chen–Sun–Xu two-sided $3\beta$ / $\beta$ Hausdorff approximation, abstract Hausdorff minimax
   stability (`abs_sInf_sSup_sub_le_of_hausdorff`), and the concrete $3 K \beta$ Kantorovich
   minimax bound (`abs_minimax_kantorovichBall_sub_discrete_le`).
4. **Two-regime concentration calibration radius (Fournier–Guillin inversion)**:
   `twoRegimeTailBound`, `twoRegimeCalibrationRadius`, exact tail-level inversion
   (`twoRegimeTailBound_twoRegimeCalibrationRadius_eq`), and vanishing radius as $N \to \infty$
   (`tendsto_twoRegimeCalibrationRadius_zero`).
5. **Non-vacuity and separation witnesses**: explicit witnesses on $\mathbb{R}$ for
   `IsVoronoiPartition`, `kantorovichBall`, and `twoRegimeCalibrationRadius`.

## Main declarations

- `VariationalAnalysis.IsVoronoiPartition`, `VariationalAnalysis.canonicalVoronoiCell`,
  `VariationalAnalysis.isVoronoiPartition_canonicalVoronoiCell`,
  `VariationalAnalysis.measurableSet_canonicalVoronoiCell`,
  `VariationalAnalysis.voronoiProjectionMeasure`,
  `VariationalAnalysis.isProbabilityMeasure_voronoiProjectionMeasure`,
  `VariationalAnalysis.voronoiProjectionMeasure_compl_range_eq_zero`,
  `VariationalAnalysis.wassersteinEDist_one_voronoiProjection_le`.
- `VariationalAnalysis.abs_sInf_sub_sInf_le_of_uniform`,
  `VariationalAnalysis.isMinOn_of_tendsto_uniform`,
  `VariationalAnalysis.tendsto_infDist_argmin_of_compact`,
  `VariationalAnalysis.tendsto_sSup_infDist_argmin_of_compact`.
- `VariationalAnalysis.kantorovichBall`, `VariationalAnalysis.discreteKantorovichMeasureBall`,
  `VariationalAnalysis.wassersteinEDist_one_mix_right_le`,
  `VariationalAnalysis.wassersteinEDist_one_mix_left_le`,
  `VariationalAnalysis.exists_mem_kantorovichBall_wassersteinEDist_one_le`,
  `VariationalAnalysis.exists_mem_discreteKantorovichMeasureBall_wassersteinEDist_one_le`,
  `VariationalAnalysis.exists_mem_kantorovichBall_of_mem_discrete_wassersteinEDist_one_le`,
  `VariationalAnalysis.abs_integral_sub_integral_le_mul_toReal_wassersteinEDist_one`,
  `VariationalAnalysis.abs_sSup_sub_sSup_le_of_hausdorff`,
  `VariationalAnalysis.abs_sInf_sSup_sub_le_of_hausdorff`,
  `VariationalAnalysis.abs_minimax_kantorovichBall_sub_discrete_le`.
- `VariationalAnalysis.twoRegimeTailBound`, `VariationalAnalysis.twoRegimeCalibrationRadius`,
  `VariationalAnalysis.twoRegimeTailBound_twoRegimeCalibrationRadius_eq`,
  `VariationalAnalysis.tendsto_twoRegimeCalibrationRadius_zero`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace VariationalAnalysis

/-! ### Indexed Measurable Voronoi Partitions and Projection Measures -/

section VoronoiPartition

variable {X : Type*} [PseudoMetricSpace X]

/-- A finite indexed family `cells : Fin V → Set X` is a Voronoi partition of `S : Set X` relative
to `centers : Fin V → X` if every cell lies in `S ∩ Metric.voronoiCell (Set.range centers)
(centers j)`, the cells are pairwise disjoint, and their union equals `S`. -/
def IsVoronoiPartition {V : ℕ} (S : Set X) (centers : Fin V → X) (cells : Fin V → Set X) : Prop :=
  (∀ j, cells j ⊆ S ∩ Metric.voronoiCell (Set.range centers) (centers j)) ∧
    Pairwise (Disjoint on cells) ∧ (⋃ j, cells j) = S

/-- Definitional equality for `IsVoronoiPartition`. -/
theorem isVoronoiPartition_def {V : ℕ} (S : Set X) (centers : Fin V → X) (cells : Fin V → Set X) :
    IsVoronoiPartition S centers cells =
      ((∀ j, cells j ⊆ S ∩ Metric.voronoiCell (Set.range centers) (centers j)) ∧
        Pairwise (Disjoint on cells) ∧ (⋃ j, cells j) = S) :=
  rfl

/-- Unfolding equivalence for `IsVoronoiPartition`. -/
@[simp, grind =]
theorem isVoronoiPartition_iff {V : ℕ} {S : Set X} {centers : Fin V → X} {cells : Fin V → Set X} :
    IsVoronoiPartition S centers cells ↔
      (∀ j, cells j ⊆ S ∩ Metric.voronoiCell (Set.range centers) (centers j)) ∧
        Pairwise (Disjoint on cells) ∧ (⋃ j, cells j) = S :=
  Iff.rfl

/-- Every cell of a Voronoi partition lies in `S` intersected with its closed Voronoi cell. -/
theorem IsVoronoiPartition.subset_inter_voronoiCell {V : ℕ} {S : Set X} {centers : Fin V → X}
    {cells : Fin V → Set X} (h : IsVoronoiPartition S centers cells) (j : Fin V) :
    cells j ⊆ S ∩ Metric.voronoiCell (Set.range centers) (centers j) :=
  h.1 j

/-- Every cell of a Voronoi partition of `S` is a subset of `S`. -/
theorem IsVoronoiPartition.subset_support {V : ℕ} {S : Set X} {centers : Fin V → X}
    {cells : Fin V → Set X} (h : IsVoronoiPartition S centers cells) (j : Fin V) :
    cells j ⊆ S :=
  (h.1 j).trans Set.inter_subset_left

/-- Every cell of a Voronoi partition is contained in the closed Voronoi cell of its center. -/
theorem IsVoronoiPartition.subset_voronoiCell {V : ℕ} {S : Set X} {centers : Fin V → X}
    {cells : Fin V → Set X} (h : IsVoronoiPartition S centers cells) (j : Fin V) :
    cells j ⊆ Metric.voronoiCell (Set.range centers) (centers j) :=
  (h.1 j).trans Set.inter_subset_right

/-- Distinct cells of a Voronoi partition are pairwise disjoint. -/
theorem IsVoronoiPartition.pairwise_disjoint {V : ℕ} {S : Set X} {centers : Fin V → X}
    {cells : Fin V → Set X} (h : IsVoronoiPartition S centers cells) :
    Pairwise (Disjoint on cells) :=
  h.2.1

/-- The indexed union of all cells in a Voronoi partition equals the support set `S`. -/
theorem IsVoronoiPartition.iUnion_eq {V : ℕ} {S : Set X} {centers : Fin V → X}
    {cells : Fin V → Set X} (h : IsVoronoiPartition S centers cells) :
    (⋃ j, cells j) = S :=
  h.2.2

/-- Any point in cell `j` of a Voronoi partition is at least as close to `centers j` as to any
other center `centers k`. -/
theorem IsVoronoiPartition.dist_le_of_mem {V : ℕ} {S : Set X} {centers : Fin V → X}
    {cells : Fin V → Set X} (h : IsVoronoiPartition S centers cells) {j : Fin V} {x : X}
    (hx : x ∈ cells j) (k : Fin V) :
    dist x (centers j) ≤ dist x (centers k) :=
  (Metric.mem_voronoiCell_iff.1 (h.subset_voronoiCell j hx)) (centers k) ⟨k, rfl⟩

/-- If every point of `S` lies within distance `β` of some center, then every point in cell `j`
of a Voronoi partition of `S` lies within distance `β` of `centers j`. -/
theorem IsVoronoiPartition.dist_le_of_forall_exists {V : ℕ} {S : Set X} {centers : Fin V → X}
    {cells : Fin V → Set X} (h : IsVoronoiPartition S centers cells) {β : ℝ}
    (hcover : ∀ s ∈ S, ∃ k, dist s (centers k) ≤ β) {j : Fin V} {x : X} (hx : x ∈ cells j) :
    dist x (centers j) ≤ β := by
  obtain ⟨k, hk⟩ := hcover x (h.subset_support j hx)
  exact (h.dist_le_of_mem hx k).trans hk

/-- Canonical tie-breaking Voronoi cell of index `j : Fin V` inside `S`: points in `S` belonging
to the closed Voronoi cell of `centers j` and to no earlier closed Voronoi cell of index `k < j`. -/
def canonicalVoronoiCell {V : ℕ} (S : Set X) (centers : Fin V → X) (j : Fin V) : Set X :=
  (S ∩ Metric.voronoiCell (Set.range centers) (centers j)) \
    (⋃ (k : Fin V) (_ : k < j), Metric.voronoiCell (Set.range centers) (centers k))

/-- Definitional equality for `canonicalVoronoiCell`. -/
theorem canonicalVoronoiCell_def {V : ℕ} (S : Set X) (centers : Fin V → X) (j : Fin V) :
    canonicalVoronoiCell S centers j =
      (S ∩ Metric.voronoiCell (Set.range centers) (centers j)) \
        (⋃ (k : Fin V) (_ : k < j), Metric.voronoiCell (Set.range centers) (centers k)) :=
  rfl

/-- Membership characterization for `canonicalVoronoiCell`. -/
@[simp, grind =]
theorem mem_canonicalVoronoiCell_iff {V : ℕ} {S : Set X} {centers : Fin V → X} {j : Fin V}
    {x : X} :
    x ∈ canonicalVoronoiCell S centers j ↔
      x ∈ S ∧ x ∈ Metric.voronoiCell (Set.range centers) (centers j) ∧
        ∀ k : Fin V, k < j → x ∉ Metric.voronoiCell (Set.range centers) (centers k) := by
  simp only [canonicalVoronoiCell, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_iUnion, exists_prop,
    not_exists, not_and, and_assoc]

/-- For any positive number of centers `0 < V`, the canonical tie-breaking cells
`canonicalVoronoiCell S centers` form a Voronoi partition of `S`. -/
theorem isVoronoiPartition_canonicalVoronoiCell {V : ℕ} (hV : 0 < V) (S : Set X)
    (centers : Fin V → X) :
    IsVoronoiPartition S centers (canonicalVoronoiCell S centers) := by
  classical
  refine ⟨fun j x hx ↦ ⟨(mem_canonicalVoronoiCell_iff.1 hx).1,
      (mem_canonicalVoronoiCell_iff.1 hx).2.1⟩, ?_, ?_⟩
  · intro j₁ j₂ hne
    refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (mem_canonicalVoronoiCell_iff.1 hx₂).2.2 j₁ hlt (mem_canonicalVoronoiCell_iff.1 hx₁).2.1
    · exact (mem_canonicalVoronoiCell_iff.1 hx₁).2.2 j₂ hgt (mem_canonicalVoronoiCell_iff.1 hx₂).2.1
  · ext x
    simp only [Set.mem_iUnion, mem_canonicalVoronoiCell_iff]
    refine ⟨fun ⟨_, hxS, _, _⟩ ↦ hxS, fun hxS ↦ ?_⟩
    have hne : (Set.range centers).Nonempty := ⟨centers ⟨0, hV⟩, ⟨⟨0, hV⟩, rfl⟩⟩
    have hcov := Metric.iUnion_voronoiCell_of_finite (Set.finite_range centers) hne
    have hx_mem : x ∈ ⋃ y ∈ Set.range centers, Metric.voronoiCell (Set.range centers) y := by
      rw [hcov]
      exact Set.mem_univ x
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop] at hx_mem
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hx_mem
    let s : Finset (Fin V) :=
      Finset.univ.filter fun k ↦ x ∈ Metric.voronoiCell (Set.range centers) (centers k)
    have hs : s.Nonempty := ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩⟩
    let j₀ : Fin V := s.min' hs
    refine ⟨j₀, hxS, (Finset.mem_filter.1 (Finset.min'_mem s hs)).2, fun k hk hxk ↦ ?_⟩
    exact not_le_of_gt hk (Finset.min'_le s k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hxk⟩))

/-- Whenever `S` is measurable and open sets are measurable (in particular, in any Borel space),
each canonical Voronoi cell `canonicalVoronoiCell S centers j` is measurable. -/
theorem measurableSet_canonicalVoronoiCell [MeasurableSpace X] [OpensMeasurableSpace X] {V : ℕ}
    {S : Set X} (hS : MeasurableSet S) (centers : Fin V → X) (j : Fin V) :
    MeasurableSet (canonicalVoronoiCell S centers j) := by
  rw [canonicalVoronoiCell_def]
  refine (hS.inter (Metric.isClosed_voronoiCell _ _).measurableSet).diff ?_
  exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
    (Metric.isClosed_voronoiCell _ _).measurableSet

end VoronoiPartition

section VoronoiProjectionMeasure

variable {X : Type*} [MeasurableSpace X]

/-- The discrete atomic projection of a measure `μ` onto `centers : Fin V → X` with weights given
by the cell masses `μ (cells j)`. -/
noncomputable def voronoiProjectionMeasure {V : ℕ} (μ : Measure X) (centers : Fin V → X)
    (cells : Fin V → Set X) : Measure X :=
  ∑ j : Fin V, μ (cells j) • Measure.dirac (centers j)

/-- Definitional equality for `voronoiProjectionMeasure`. -/
theorem voronoiProjectionMeasure_def {V : ℕ} (μ : Measure X) (centers : Fin V → X)
    (cells : Fin V → Set X) :
    voronoiProjectionMeasure μ centers cells =
      ∑ j : Fin V, μ (cells j) • Measure.dirac (centers j) :=
  rfl

/-- Evaluation of `voronoiProjectionMeasure` on any subset `A : Set X`. -/
@[simp, grind =]
theorem voronoiProjectionMeasure_apply {V : ℕ} (μ : Measure X) (centers : Fin V → X)
    (cells : Fin V → Set X) (A : Set X) :
    voronoiProjectionMeasure μ centers cells A =
      ∑ j : Fin V, μ (cells j) * Measure.dirac (centers j) A := by
  simp [voronoiProjectionMeasure]

/-- Evaluation of `voronoiProjectionMeasure` on a measurable set `A` via indicator weights. -/
theorem voronoiProjectionMeasure_apply_of_measurableSet {V : ℕ} (μ : Measure X)
    (centers : Fin V → X) (cells : Fin V → Set X) {A : Set X} (hA : MeasurableSet A) :
    voronoiProjectionMeasure μ centers cells A =
      ∑ j : Fin V, μ (cells j) * A.indicator 1 (centers j) := by
  simp [voronoiProjectionMeasure_apply, Measure.dirac_apply' _ hA]

/-- The Voronoi projection measure assigns zero mass to the complement of any measurable set
containing all centers. -/
theorem voronoiProjectionMeasure_compl_eq_zero {V : ℕ} (μ : Measure X) (centers : Fin V → X)
    (cells : Fin V → Set X) {T : Set X} (hT : MeasurableSet T) (hsub : Set.range centers ⊆ T) :
    voronoiProjectionMeasure μ centers cells Tᶜ = 0 := by
  rw [voronoiProjectionMeasure_apply_of_measurableSet _ _ _ hT.compl]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj : centers j ∉ Tᶜ := fun h ↦ h (hsub ⟨j, rfl⟩)
  simp [Set.indicator_of_notMem hj]

/-- When singletons are measurable, the Voronoi projection measure vanishes outside
`Set.range centers`. -/
theorem voronoiProjectionMeasure_compl_range_eq_zero [MeasurableSingletonClass X] {V : ℕ}
    (μ : Measure X) (centers : Fin V → X) (cells : Fin V → Set X) :
    voronoiProjectionMeasure μ centers cells (Set.range centers)ᶜ = 0 :=
  voronoiProjectionMeasure_compl_eq_zero μ centers cells (Set.finite_range centers).measurableSet
    Set.Subset.rfl

/-- The total mass of `voronoiProjectionMeasure μ centers cells` equals `μ Set.univ` whenever
`cells` is a measurable Voronoi partition of a full-measure set `S`. -/
theorem voronoiProjectionMeasure_univ [PseudoMetricSpace X] {V : ℕ} {S : Set X}
    {centers : Fin V → X} {cells : Fin V → Set X} {μ : Measure X}
    (hpart : IsVoronoiPartition S centers cells) (hmeas : ∀ j, MeasurableSet (cells j))
    (hsupp : μ Sᶜ = 0) :
    voronoiProjectionMeasure μ centers cells Set.univ = μ Set.univ := by
  have hS : MeasurableSet S := hpart.iUnion_eq ▸ MeasurableSet.iUnion hmeas
  calc
    voronoiProjectionMeasure μ centers cells Set.univ
        = ∑ j : Fin V, μ (cells j) := by simp
    _ = ∑' j : Fin V, μ (cells j) := (tsum_fintype _).symm
    _ = μ (⋃ j : Fin V, cells j) := (measure_iUnion hpart.pairwise_disjoint hmeas).symm
    _ = μ S := by rw [hpart.iUnion_eq]
    _ = μ S + μ Sᶜ := by rw [hsupp, add_zero]
    _ = μ Set.univ := measure_add_measure_compl hS

/-- Pushing a probability measure supported on `S` through a measurable Voronoi partition of `S`
produces a probability measure. -/
theorem isProbabilityMeasure_voronoiProjectionMeasure [PseudoMetricSpace X] {V : ℕ} {S : Set X}
    {centers : Fin V → X} {cells : Fin V → Set X} {μ : Measure X} [IsProbabilityMeasure μ]
    (hpart : IsVoronoiPartition S centers cells) (hmeas : ∀ j, MeasurableSet (cells j))
    (hsupp : μ Sᶜ = 0) :
    IsProbabilityMeasure (voronoiProjectionMeasure μ centers cells) :=
  ⟨by rw [voronoiProjectionMeasure_univ hpart hmeas hsupp, measure_univ]⟩

private lemma nonempty_of_prob_compl_eq_zero {μ : Measure X} [IsProbabilityMeasure μ] {S : Set X}
    (hsupp : μ Sᶜ = 0) : S.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  simp only [h, Set.compl_empty, measure_univ, one_ne_zero] at hsupp

/-- **Exact Wasserstein-1 Voronoi projection bound.** If `cells` is a measurable Voronoi partition
of a full-measure support `S` for a probability measure `μ` and every point of `S` lies within
distance `β` of some center, then `W₁(μ, voronoiProjectionMeasure μ centers cells) ≤ ofReal β`. -/
theorem wassersteinEDist_one_voronoiProjection_le [PseudoMetricSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {V : ℕ} {S : Set X} {centers : Fin V → X} {cells : Fin V → Set X}
    {μ : Measure X} [IsProbabilityMeasure μ] {β : ℝ}
    (hpart : IsVoronoiPartition S centers cells) (hmeas : ∀ j, MeasurableSet (cells j))
    (hsupp : μ Sᶜ = 0) (hcover : ∀ s ∈ S, ∃ j, dist s (centers j) ≤ β) :
    TauCeti.wassersteinEDist 1 μ (voronoiProjectionMeasure μ centers cells) ≤
      ENNReal.ofReal β := by
  classical
  have hS : MeasurableSet S := hpart.iUnion_eq ▸ MeasurableSet.iUnion hmeas
  obtain ⟨s₀, hs₀⟩ := nonempty_of_prob_compl_eq_zero hsupp
  obtain ⟨j₀, _⟩ := hcover s₀ hs₀
  let T : X → X := fun x ↦
    if h : ∃ j : Fin V, x ∈ cells j then centers (Classical.choose h) else centers j₀
  have hT_cell : ∀ j : Fin V, ∀ x ∈ cells j, T x = centers j := by
    intro j x hx
    have hex : ∃ k : Fin V, x ∈ cells k := ⟨j, hx⟩
    simp only [T, dite_eq_left hex]
    have heq : Classical.choose hex = j := by
      by_contra hne
      exact (Set.disjoint_left.1 (hpart.pairwise_disjoint hne) (Classical.choose_spec hex)) hx
    rw [heq]
  have hT_notS : ∀ x ∈ Sᶜ, T x = centers j₀ := by
    intro x hx
    have hnex : ¬ ∃ k : Fin V, x ∈ cells k := fun ⟨k, hxk⟩ ↦ hx (hpart.subset_support k hxk)
    simp only [T, dite_eq_right hnex]
  have hT_meas : Measurable T := by
    intro A _
    have hpre :
        T ⁻¹' A =
          (⋃ j : Fin V, if centers j ∈ A then cells j else ∅) ∪
            (if centers j₀ ∈ A then Sᶜ else ∅) := by
      ext x
      by_cases hxS : x ∈ S
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hpart.iUnion_eq.symm ▸ hxS)
        simp only [Set.mem_preimage, hT_cell j x hj, Set.mem_union, Set.mem_iUnion]
        refine ⟨fun hA ↦ Or.inl ⟨j, by simpa [hA] using hj⟩, ?_⟩
        rintro (⟨k, hk⟩ | hcompl)
        · split_ifs at hk with hkA
          · have heq : k = j := by
              by_contra hne
              exact (Set.disjoint_left.1 (hpart.pairwise_disjoint hne) hk) hj
            simpa [heq] using hkA
          · exact False.elim hk
        · split_ifs at hcompl with hc
          · exact False.elim (hcompl hxS)
          · exact False.elim hcompl
      · simp only [Set.mem_preimage, hT_notS x hxS, Set.mem_union, Set.mem_iUnion]
        refine ⟨fun hA ↦ Or.inr (by simpa [hA] using hxS), ?_⟩
        rintro (⟨k, hk⟩ | hcompl)
        · split_ifs at hk with hkA
          · exact False.elim (hxS (hpart.subset_support k hk))
          · exact False.elim hk
        · split_ifs at hcompl with hc
          · exact hc
          · exact False.elim hcompl
    rw [hpre]
    refine (MeasurableSet.iUnion fun j ↦ ?_).union ?_
    · split_ifs <;> [exact hmeas j; exact MeasurableSet.empty]
    · split_ifs <;> [exact hS.compl; exact MeasurableSet.empty]
  have hmap : μ.map T = voronoiProjectionMeasure μ centers cells := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply hT_meas hA, voronoiProjectionMeasure_apply_of_measurableSet _ _ _ hA]
    have hsplit : μ (T ⁻¹' A) = μ (T ⁻¹' A ∩ S) := by
      have hzero : μ (T ⁻¹' A \ S) = 0 :=
        measure_mono_null (fun _ hx ↦ hx.2) hsupp
      calc
        μ (T ⁻¹' A) = μ (T ⁻¹' A ∩ S) + μ (T ⁻¹' A \ S) :=
          (measure_inter_add_sdiff (T ⁻¹' A) hS).symm
        _ = μ (T ⁻¹' A ∩ S) := by rw [hzero, add_zero]
    rw [hsplit]
    have hinter : T ⁻¹' A ∩ S = ⋃ j : Fin V, (T ⁻¹' A ∩ cells j) := by
      rw [← hpart.iUnion_eq, Set.inter_iUnion]
    have hdisj : Pairwise (Disjoint on fun j : Fin V ↦ T ⁻¹' A ∩ cells j) := fun i j hij ↦
      (hpart.pairwise_disjoint hij).mono Set.inter_subset_right Set.inter_subset_right
    rw [hinter, measure_iUnion hdisj fun j ↦ (hT_meas hA).inter (hmeas j), tsum_fintype]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjA : centers j ∈ A
    · have heq : T ⁻¹' A ∩ cells j = cells j := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, and_iff_right_iff_imp]
        intro hx
        rwa [hT_cell j x hx]
      rw [heq, Set.indicator_of_mem hjA, Pi.one_apply, mul_one]
    · have heq : T ⁻¹' A ∩ cells j = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_empty_iff_false, iff_false, not_and]
        intro hTx hx
        rw [hT_cell j x hx] at hTx
        exact hjA hTx
      rw [heq, measure_empty, Set.indicator_of_notMem hjA, mul_zero]
  rw [← hmap]
  refine (TauCeti.wassersteinEDist_map_le measurable_edist hT_meas.aemeasurable 1).trans ?_
  have hmeas_d : AEStronglyMeasurable (fun x ↦ edist x (T x)) μ :=
    (measurable_edist.comp (measurable_id.prodMk hT_meas)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas_d]
  have hae : ∀ᵐ x ∂μ, ‖edist x (T x)‖ₑ ≤ ENNReal.ofReal β := by
    have hSae : ∀ᵐ x ∂μ, x ∈ S := ae_iff.2 hsupp
    filter_upwards [hSae] with x hxS
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hpart.iUnion_eq.symm ▸ hxS)
    rw [eNorm_eq_self, hT_cell j x hj, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hpart.dist_le_of_forall_exists hcover hj)
  calc
    ∫⁻ x, ‖edist x (T x)‖ₑ ∂μ ≤ ∫⁻ _x, ENNReal.ofReal β ∂μ := lintegral_mono_ae hae
    _ = ENNReal.ofReal β * μ Set.univ := lintegral_const _
    _ = ENNReal.ofReal β := by rw [measure_univ, mul_one]

end VoronoiProjectionMeasure

/-! ### Parametric Optimization Stability (Liu–Xu Lemma 3.8) -/

section ParametricStability

/-- Optimal value perturbation bound under uniform objective approximation on a nonempty feasible
set `Z`. -/
theorem abs_sInf_sub_sInf_le_of_uniform {α : Type*} {Z : Set α} {f g : α → ℝ} {ε : ℝ}
    (hZ : Z.Nonempty) (hf : BddBelow (f '' Z)) (hfg : ∀ z ∈ Z, |f z - g z| ≤ ε) :
    |sInf (f '' Z) - sInf (g '' Z)| ≤ ε := by
  obtain ⟨m, hm⟩ := hf
  have hg : BddBelow (g '' Z) := by
    refine ⟨m - ε, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    linarith [hm ⟨z, hz, rfl⟩, (abs_le.1 (hfg z hz)).2]
  have h1 : sInf (f '' Z) - ε ≤ sInf (g '' Z) := by
    refine le_csInf (hZ.image g) ?_
    rintro _ ⟨z, hz, rfl⟩
    linarith [csInf_le ⟨m, hm⟩ ⟨z, hz, rfl⟩, (abs_le.1 (hfg z hz)).2]
  have h2 : sInf (g '' Z) - ε ≤ sInf (f '' Z) := by
    refine le_csInf (hZ.image f) ?_
    rintro _ ⟨z, hz, rfl⟩
    linarith [csInf_le hg ⟨z, hz, rfl⟩, (abs_le.1 (hfg z hz)).1]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Closedness of optimal solutions under uniform convergence: if `f i → f₀` uniformly on `Z`,
`z i ∈ Z` minimizes `f i` on `Z` eventually along a nontrivial filter `l`, `z i → z₀`, and `f₀`
is continuous within `Z` at `z₀`, then `z₀` minimizes `f₀` on `Z`. -/
theorem isMinOn_of_tendsto_uniform {X ι : Type*} [TopologicalSpace X] {l : Filter ι} [l.NeBot]
    {Z : Set X} {f : ι → X → ℝ} {f₀ : X → ℝ} {z : ι → X} {z₀ : X}
    (hcont : ContinuousWithinAt f₀ Z z₀) (hunif : TendstoUniformlyOn f f₀ l Z)
    (hz_mem : ∀ᶠ i in l, z i ∈ Z) (hz_lim : Tendsto z l (𝓝 z₀))
    (hmin : ∀ᶠ i in l, IsMinOn (f i) Z (z i)) :
    IsMinOn f₀ Z z₀ := by
  have hf₀_lim : Tendsto (fun i ↦ f₀ (z i)) l (𝓝 (f₀ z₀)) :=
    hcont.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hz_lim, hz_mem⟩)
  have hf_diag : Tendsto (fun i ↦ f i (z i)) l (𝓝 (f₀ z₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := (Metric.tendstoUniformlyOn_iff.1 hunif) (ε / 2) (half_pos hε)
    have h2 := (Metric.tendsto_nhds.1 hf₀_lim) (ε / 2) (half_pos hε)
    filter_upwards [h1, h2, hz_mem] with i hi1 hi2 himem
    have hdist1 : dist (f i (z i)) (f₀ (z i)) < ε / 2 := by
      simpa only [dist_comm] using hi1 (z i) himem
    calc
      dist (f i (z i)) (f₀ z₀)
          ≤ dist (f i (z i)) (f₀ (z i)) + dist (f₀ (z i)) (f₀ z₀) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdist1 hi2
      _ = ε := add_halves ε
  intro y hy
  exact le_of_tendsto_of_tendsto hf_diag (hunif.tendsto_at hy) (hmin.mono fun _ hi ↦ hi hy)

/-- **Parametric argmin convergence on compact sets (Liu–Xu Lemma 3.8).** If `Z` is compact,
`f₀` is continuous on `Z`, `f n → f₀` uniformly on `Z`, and each `z n ∈ Z` minimizes `f n` on
`Z`, then `Metric.infDist (z n) {x ∈ Z | IsMinOn f₀ Z x} → 0` as `n → ∞`. -/
theorem tendsto_infDist_argmin_of_compact {X : Type*} [PseudoMetricSpace X] {Z : Set X}
    {f : ℕ → X → ℝ} {f₀ : X → ℝ} {z : ℕ → X}
    (hK : IsCompact Z) (hcont : ContinuousOn f₀ Z)
    (hunif : TendstoUniformlyOn f f₀ atTop Z)
    (hz : ∀ n, z n ∈ Z) (hmin : ∀ n, IsMinOn (f n) Z (z n)) :
    Tendsto (fun n ↦ Metric.infDist (z n) {x ∈ Z | IsMinOn f₀ Z x}) atTop (𝓝 0) := by
  let S₀ : Set X := {x ∈ Z | IsMinOn f₀ Z x}
  rw [Metric.tendsto_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hfreq' : ∃ᶠ n in atTop, ε ≤ Metric.infDist (z n) S₀ := by
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hn, hdist⟩ := hfreq N
    refine ⟨n, hn, ?_⟩
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hdist
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := extraction_of_frequently_atTop hfreq'
  obtain ⟨z₀, hz₀, ψ, hψ_mono, hz_lim⟩ := hK.tendsto_subseq (fun k ↦ hz (φ k))
  have hcomp_mono : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
  have hunif_sub : TendstoUniformlyOn (f ∘ φ ∘ ψ) f₀ atTop Z := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro δ hδ
    exact hcomp_mono.tendsto_atTop.eventually (hunif δ hδ)
  have hz₀_min : IsMinOn f₀ Z z₀ :=
    isMinOn_of_tendsto_uniform (hcont z₀ hz₀) hunif_sub
      (Eventually.of_forall fun k ↦ hz (φ (ψ k))) hz_lim
      (Eventually.of_forall fun k ↦ hmin (φ (ψ k)))
  have hz₀_mem : z₀ ∈ S₀ := ⟨hz₀, hz₀_min⟩
  have hdist_lim : Tendsto (fun k ↦ dist (z (φ (ψ k))) z₀) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hz_lim
  have hle_zero : ε ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hdist_lim (Eventually.of_forall fun k ↦
      (hφ_ge (ψ k)).trans (Metric.infDist_le_dist_of_mem hz₀_mem))
  exact not_lt_of_ge hle_zero hε

/-- **Full-set excess-distance convergence of minimizers (Liu–Xu Lemma 3.8).** On a compact
pseudometric set `Z`, if `f n → f₀` uniformly on `Z` with `ContinuousOn f₀ Z`, then the full-set
excess distance `sSup ((fun z ↦ Metric.infDist z S₀) '' S_n)` from the exact minimizer set
`S_n = {z ∈ Z | IsMinOn (f n) Z z}` to `S₀ = {z ∈ Z | IsMinOn f₀ Z z}` converges to `0`. -/
theorem tendsto_sSup_infDist_argmin_of_compact {X : Type*} [PseudoMetricSpace X] {Z : Set X}
    {f : ℕ → X → ℝ} {f₀ : X → ℝ}
    (hK : IsCompact Z) (hcont : ContinuousOn f₀ Z)
    (hunif : TendstoUniformlyOn f f₀ atTop Z) :
    Tendsto (fun n ↦ sSup ((fun z ↦ Metric.infDist z {z ∈ Z | IsMinOn f₀ Z z}) ''
      {z ∈ Z | IsMinOn (f n) Z z})) atTop (𝓝 0) := by
  let S₀ : Set X := {z ∈ Z | IsMinOn f₀ Z z}
  let S : ℕ → Set X := fun n ↦ {z ∈ Z | IsMinOn (f n) Z z}
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ n in atTop, ∀ z ∈ S n, Metric.infDist z S₀ ≤ ε / 2 := by
    by_contra hnot
    have hfreq : ∃ᶠ n in atTop, ∃ z ∈ S n, ε / 2 < Metric.infDist z S₀ := by
      simpa only [Filter.not_eventually, not_forall, not_le, exists_prop] using hnot
    obtain ⟨φ, hφ_mono, hφ_ex⟩ := extraction_of_frequently_atTop hfreq
    choose z hz_mem hz_gt using hφ_ex
    have hunif_sub : TendstoUniformlyOn (f ∘ φ) f₀ atTop Z := by
      rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
      intro δ hδ
      exact hφ_mono.tendsto_atTop.eventually (hunif δ hδ)
    have hlim : Tendsto (fun k ↦ Metric.infDist (z k) S₀) atTop (𝓝 0) :=
      tendsto_infDist_argmin_of_compact hK hcont hunif_sub
        (fun k ↦ (hz_mem k).1) (fun k ↦ (hz_mem k).2)
    have hle_zero : ε / 2 ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (Eventually.of_forall fun k ↦ le_of_lt (hz_gt k))
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨N, fun n hn ↦ ?_⟩
  have hnonneg : 0 ≤ sSup ((fun z ↦ Metric.infDist z S₀) '' S n) :=
    Real.sSup_nonneg (by rintro _ ⟨z, _, rfl⟩; exact Metric.infDist_nonneg)
  have hle : sSup ((fun z ↦ Metric.infDist z S₀) '' S n) ≤ ε / 2 :=
    Real.sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact hN n hn z hz) (by positivity)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

end ParametricStability

/-! ### Kantorovich Balls, $3\beta_V$ Stability, and Minimax Perturbation Bounds -/

section KantorovichBalls

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The Wasserstein-1 Kantorovich ambiguity ball of radius `r` centered at `Q₀` among probability
measures supported on `S`. -/
def kantorovichBall (S : Set X) (Q₀ : Measure X) (r : ℝ) : Set (Measure X) :=
  {Q | IsProbabilityMeasure Q ∧ Q Sᶜ = 0 ∧ TauCeti.wassersteinEDist 1 Q Q₀ ≤ ENNReal.ofReal r}

/-- Definitional equality for `kantorovichBall`. -/
theorem kantorovichBall_def (S : Set X) (Q₀ : Measure X) (r : ℝ) :
    kantorovichBall S Q₀ r =
      {Q | IsProbabilityMeasure Q ∧ Q Sᶜ = 0 ∧
        TauCeti.wassersteinEDist 1 Q Q₀ ≤ ENNReal.ofReal r} :=
  rfl

/-- Membership characterization for `kantorovichBall`. -/
@[simp, grind =]
theorem mem_kantorovichBall_iff {S : Set X} {Q₀ Q : Measure X} {r : ℝ} :
    Q ∈ kantorovichBall S Q₀ r ↔
      IsProbabilityMeasure Q ∧ Q Sᶜ = 0 ∧ TauCeti.wassersteinEDist 1 Q Q₀ ≤ ENNReal.ofReal r :=
  Iff.rfl

/-- The center `Q₀` belongs to its own Kantorovich ball whenever it is a probability measure
supported on `S` and the ground extended distance is measurable. -/
theorem self_mem_kantorovichBall [OpensMeasurableSpace X] [SecondCountableTopology X]
    {S : Set X} {Q₀ : Measure X} [IsProbabilityMeasure Q₀] (hsupp : Q₀ Sᶜ = 0) (r : ℝ) :
    Q₀ ∈ kantorovichBall S Q₀ r := by
  refine ⟨inferInstance, hsupp, ?_⟩
  rw [TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist]
  exact zero_le

/-- Increasing the radius enlarges a Kantorovich ball. -/
theorem kantorovichBall_mono_radius {S : Set X} {Q₀ : Measure X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    kantorovichBall S Q₀ r₁ ⊆ kantorovichBall S Q₀ r₂ := fun _ hQ ↦
  ⟨hQ.1, hQ.2.1, hQ.2.2.trans (ENNReal.ofReal_le_ofReal hr)⟩

/-- Enlarging the support set enlarges a Kantorovich ball. -/
theorem kantorovichBall_mono_support {S₁ S₂ : Set X} {Q₀ : Measure X} {r : ℝ} (hS : S₁ ⊆ S₂) :
    kantorovichBall S₁ Q₀ r ⊆ kantorovichBall S₂ Q₀ r := fun _ hQ ↦
  ⟨hQ.1, measure_mono_null (Set.compl_subset_compl.2 hS) hQ.2.1, hQ.2.2⟩

/-- The discrete Kantorovich ambiguity ball of radius `r` centered at `Q₀` among probability
measures supported on the finite center set `Set.range centers`. -/
def discreteKantorovichMeasureBall {V : ℕ} (centers : Fin V → X) (Q₀ : Measure X) (r : ℝ) :
    Set (Measure X) :=
  kantorovichBall (Set.range centers) Q₀ r

/-- Definitional equality for `discreteKantorovichMeasureBall`. -/
theorem discreteKantorovichMeasureBall_def {V : ℕ} (centers : Fin V → X) (Q₀ : Measure X)
    (r : ℝ) :
    discreteKantorovichMeasureBall centers Q₀ r = kantorovichBall (Set.range centers) Q₀ r :=
  rfl

/-- Membership characterization for `discreteKantorovichMeasureBall`. -/
@[simp, grind =]
theorem mem_discreteKantorovichMeasureBall_iff {V : ℕ} {centers : Fin V → X} {Q₀ Q : Measure X}
    {r : ℝ} :
    Q ∈ discreteKantorovichMeasureBall centers Q₀ r ↔
      IsProbabilityMeasure Q ∧ Q (Set.range centers)ᶜ = 0 ∧
        TauCeti.wassersteinEDist 1 Q Q₀ ≤ ENNReal.ofReal r :=
  Iff.rfl

/-- Mixture convexity of `TauCeti.wassersteinEDist 1` toward the right endpoint: mixing `μ` and
`ν` with weights `1 - t` and `t` contracts the Wasserstein-1 distance to `ν` by at most `1 - t`. -/
theorem wassersteinEDist_one_mix_right_le [OpensMeasurableSpace X] [SecondCountableTopology X]
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (μ ν : Measure X) :
    TauCeti.wassersteinEDist 1 (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν) ν ≤
      ENNReal.ofReal (1 - t) * TauCeti.wassersteinEDist 1 μ ν := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hsum : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
    rw [← ENNReal.ofReal_add h1t ht.1, sub_add_cancel, ENNReal.ofReal_one]
  have hν_eq : ν = ENNReal.ofReal (1 - t) • ν + ENNReal.ofReal t • ν := by
    rw [← add_smul, hsum, one_smul]
  rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
    TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
  calc
    TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2)
        (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν) ν
        = TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2)
            (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν)
            (ENNReal.ofReal (1 - t) • ν + ENNReal.ofReal t • ν) :=
      congrArg (TauCeti.transportCost _ _) hν_eq
    _ ≤ TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2)
            (ENNReal.ofReal (1 - t) • μ) (ENNReal.ofReal (1 - t) • ν) +
          TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2)
            (ENNReal.ofReal t • ν) (ENNReal.ofReal t • ν) :=
      TauCeti.transportCost_add_le _ _ _ _ _
    _ = ENNReal.ofReal (1 - t) * TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2) μ ν +
          ENNReal.ofReal t * TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2) ν ν := by
      rw [TauCeti.transportCost_smul ENNReal.ofReal_ne_top,
        TauCeti.transportCost_smul ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (1 - t) * TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2) μ ν := by
      have hν0 : TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2) ν ν = 0 := by
        rw [← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
          TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist]
      rw [hν0, mul_zero, add_zero]

/-- Mixture convexity of `TauCeti.wassersteinEDist 1` from the left endpoint: mixing `μ` and `ν`
with weights `1 - t` and `t` moves `μ` by at most `t` times `W₁(μ, ν)`. -/
theorem wassersteinEDist_one_mix_left_le [OpensMeasurableSpace X] [SecondCountableTopology X]
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (μ ν : Measure X) :
    TauCeti.wassersteinEDist 1 μ (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν) ≤
      ENNReal.ofReal t * TauCeti.wassersteinEDist 1 μ ν := by
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
  calc
    TauCeti.wassersteinEDist 1 μ (ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • ν)
        = TauCeti.wassersteinEDist 1 (ENNReal.ofReal (1 - (1 - t)) • ν +
            ENNReal.ofReal (1 - t) • μ) μ := by
          rw [TauCeti.wassersteinEDist_comm measurable_edist, sub_sub_cancel, add_comm]
    _ ≤ ENNReal.ofReal (1 - (1 - t)) * TauCeti.wassersteinEDist 1 ν μ :=
      wassersteinEDist_one_mix_right_le ht' ν μ
    _ = ENNReal.ofReal t * TauCeti.wassersteinEDist 1 μ ν := by
      rw [sub_sub_cancel, TauCeti.wassersteinEDist_comm measurable_edist]

/-- **Radial retraction onto a Kantorovich ball.** If a probability measure `P` supported on `T`
lies at Wasserstein-1 distance at most `r + δ` from a probability center `Q₀` supported on `T`
(with `r ≥ 0` and `δ ≥ 0`), then a convex mixture of `P` and `Q₀` lies in `kantorovichBall T Q₀ r`
at Wasserstein-1 distance at most `δ` from `P`. -/
theorem exists_mem_kantorovichBall_wassersteinEDist_one_le [OpensMeasurableSpace X]
    [SecondCountableTopology X] {T : Set X} {P Q₀ : Measure X} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q₀] {r δ : ℝ} (hPsupp : P Tᶜ = 0) (hQ₀supp : Q₀ Tᶜ = 0)
    (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hdist : TauCeti.wassersteinEDist 1 P Q₀ ≤ ENNReal.ofReal (r + δ)) :
    ∃ Q ∈ kantorovichBall T Q₀ r, TauCeti.wassersteinEDist 1 P Q ≤ ENNReal.ofReal δ := by
  have hne_top : TauCeti.wassersteinEDist 1 P Q₀ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist
  let d : ℝ := (TauCeti.wassersteinEDist 1 P Q₀).toReal
  have hd_eq : ENNReal.ofReal d = TauCeti.wassersteinEDist 1 P Q₀ := ENNReal.ofReal_toReal hne_top
  have hd_le : d ≤ r + δ :=
    (ENNReal.ofReal_le_ofReal_iff (add_nonneg hr hδ)).1 (hd_eq.trans_le hdist)
  by_cases hdr : d ≤ r
  · refine ⟨P, ⟨inferInstance, hPsupp, hd_eq ▸ ENNReal.ofReal_le_ofReal hdr⟩, ?_⟩
    rw [TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist]
    exact zero_le
  · push Not at hdr
    have hd_pos : 0 < d := hr.trans_lt hdr
    let t : ℝ := (d - r) / d
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.2 hdr.le) hd_pos.le
    have ht1 : t ≤ 1 := (div_le_one hd_pos).2 (by linarith)
    have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1⟩
    have h1t : 1 - t = r / d := by
      dsimp only [t]
      field_simp [hd_pos.ne']
      ring
    let Q : Measure X := ENNReal.ofReal (1 - t) • P + ENNReal.ofReal t • Q₀
    have hQ_prob : IsProbabilityMeasure Q := by
      refine ⟨?_⟩
      simp only [Q, _root_.add_apply, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (sub_nonneg.2 ht1) ht0, sub_add_cancel, ENNReal.ofReal_one]
    have hQ_supp : Q Tᶜ = 0 := by simp [Q, hPsupp, hQ₀supp]
    have hQ_ball : TauCeti.wassersteinEDist 1 Q Q₀ ≤ ENNReal.ofReal r := by
      calc
        TauCeti.wassersteinEDist 1 Q Q₀
            ≤ ENNReal.ofReal (1 - t) * TauCeti.wassersteinEDist 1 P Q₀ :=
          wassersteinEDist_one_mix_right_le ht P Q₀
        _ = ENNReal.ofReal (r / d) * ENNReal.ofReal d := by rw [h1t, hd_eq]
        _ = ENNReal.ofReal ((r / d) * d) := (ENNReal.ofReal_mul (div_nonneg hr hd_pos.le)).symm
        _ = ENNReal.ofReal r := by rw [div_mul_cancel₀ r hd_pos.ne']
    have hPQ : TauCeti.wassersteinEDist 1 P Q ≤ ENNReal.ofReal δ := by
      calc
        TauCeti.wassersteinEDist 1 P Q
            ≤ ENNReal.ofReal t * TauCeti.wassersteinEDist 1 P Q₀ :=
          wassersteinEDist_one_mix_left_le ht P Q₀
        _ = ENNReal.ofReal ((d - r) / d) * ENNReal.ofReal d := by rw [hd_eq]
        _ = ENNReal.ofReal (((d - r) / d) * d) := (ENNReal.ofReal_mul ht0).symm
        _ = ENNReal.ofReal (d - r) := by rw [div_mul_cancel₀ _ hd_pos.ne']
        _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal (by linarith)
    exact ⟨Q, ⟨hQ_prob, hQ_supp, hQ_ball⟩, hPQ⟩

/-- **Pichler–Xu / Chen–Sun–Xu $3\beta_V$ approximation (continuous to discrete direction).**
Every distribution `Q` in the continuous Kantorovich ball `kantorovichBall S Q₀ r` lies within
Wasserstein-1 distance `3 * β` of a distribution `Q'` in the discrete Kantorovich ball around
`voronoiProjectionMeasure Q₀ centers cells`. -/
theorem exists_mem_discreteKantorovichMeasureBall_wassersteinEDist_one_le
    [OpensMeasurableSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    {V : ℕ} {S : Set X} {centers : Fin V → X} {cells : Fin V → Set X}
    {Q₀ Q : Measure X} [IsProbabilityMeasure Q₀] {r β : ℝ}
    (hpart : IsVoronoiPartition S centers cells) (hmeas : ∀ j, MeasurableSet (cells j))
    (hQ₀supp : Q₀ Sᶜ = 0) (hr : 0 ≤ r) (hβ : 0 ≤ β)
    (hcover : ∀ s ∈ S, ∃ j, dist s (centers j) ≤ β) (hQ : Q ∈ kantorovichBall S Q₀ r) :
    ∃ Q' ∈ discreteKantorovichMeasureBall centers (voronoiProjectionMeasure Q₀ centers cells) r,
      TauCeti.wassersteinEDist 1 Q Q' ≤ ENNReal.ofReal (3 * β) := by
  have : IsProbabilityMeasure Q := hQ.1
  let Q_V := voronoiProjectionMeasure Q₀ centers cells
  let P := voronoiProjectionMeasure Q centers cells
  have : IsProbabilityMeasure Q_V :=
    isProbabilityMeasure_voronoiProjectionMeasure hpart hmeas hQ₀supp
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_voronoiProjectionMeasure hpart hmeas hQ.2.1
  have hQ₀_proj : TauCeti.wassersteinEDist 1 Q₀ Q_V ≤ ENNReal.ofReal β :=
    wassersteinEDist_one_voronoiProjection_le hpart hmeas hQ₀supp hcover
  have hQ_proj : TauCeti.wassersteinEDist 1 Q P ≤ ENNReal.ofReal β :=
    wassersteinEDist_one_voronoiProjection_le hpart hmeas hQ.2.1 hcover
  have hPQV : TauCeti.wassersteinEDist 1 P Q_V ≤ ENNReal.ofReal (r + 2 * β) := by
    calc
      TauCeti.wassersteinEDist 1 P Q_V
          ≤ TauCeti.wassersteinEDist 1 P Q + TauCeti.wassersteinEDist 1 Q Q_V :=
        TauCeti.wassersteinEDist_triangle measurable_edist le_rfl P Q Q_V
      _ ≤ TauCeti.wassersteinEDist 1 P Q +
            (TauCeti.wassersteinEDist 1 Q Q₀ + TauCeti.wassersteinEDist 1 Q₀ Q_V) :=
        add_le_add le_rfl (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl Q Q₀ Q_V)
      _ ≤ ENNReal.ofReal β + (ENNReal.ofReal r + ENNReal.ofReal β) := by
        rw [TauCeti.wassersteinEDist_comm measurable_edist 1 P Q]
        exact add_le_add hQ_proj (add_le_add hQ.2.2 hQ₀_proj)
      _ = ENNReal.ofReal (r + 2 * β) := by
        rw [← ENNReal.ofReal_add hr hβ, ← ENNReal.ofReal_add hβ (add_nonneg hr hβ)]
        congr 1; ring
  obtain ⟨Q', hQ'_mem, hPQ'⟩ :=
    exists_mem_kantorovichBall_wassersteinEDist_one_le
      (voronoiProjectionMeasure_compl_range_eq_zero Q centers cells)
      (voronoiProjectionMeasure_compl_range_eq_zero Q₀ centers cells)
      hr (by positivity : 0 ≤ 2 * β) hPQV
  refine ⟨Q', hQ'_mem, ?_⟩
  calc
    TauCeti.wassersteinEDist 1 Q Q'
        ≤ TauCeti.wassersteinEDist 1 Q P + TauCeti.wassersteinEDist 1 P Q' :=
      TauCeti.wassersteinEDist_triangle measurable_edist le_rfl Q P Q'
    _ ≤ ENNReal.ofReal β + ENNReal.ofReal (2 * β) := add_le_add hQ_proj hPQ'
    _ = ENNReal.ofReal (3 * β) := by
      rw [← ENNReal.ofReal_add hβ (by positivity)]
      congr 1; ring

/-- **Pichler–Xu / Chen–Sun–Xu approximation (discrete to continuous direction).**
Every distribution `Q'` in the discrete Kantorovich ball around
`voronoiProjectionMeasure Q₀ centers cells` lies within Wasserstein-1 distance `β` (hence `3 * β`)
of a distribution `Q` in the continuous Kantorovich ball `kantorovichBall S Q₀ r`. -/
theorem exists_mem_kantorovichBall_of_mem_discrete_wassersteinEDist_one_le
    [OpensMeasurableSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    {V : ℕ} {S : Set X} {centers : Fin V → X} {cells : Fin V → Set X}
    {Q₀ Q' : Measure X} [IsProbabilityMeasure Q₀] {r β : ℝ}
    (hpart : IsVoronoiPartition S centers cells) (hmeas : ∀ j, MeasurableSet (cells j))
    (hsub : Set.range centers ⊆ S) (hQ₀supp : Q₀ Sᶜ = 0) (hr : 0 ≤ r) (hβ : 0 ≤ β)
    (hcover : ∀ s ∈ S, ∃ j, dist s (centers j) ≤ β)
    (hQ' : Q' ∈ discreteKantorovichMeasureBall centers
      (voronoiProjectionMeasure Q₀ centers cells) r) :
    ∃ Q ∈ kantorovichBall S Q₀ r, TauCeti.wassersteinEDist 1 Q' Q ≤ ENNReal.ofReal β := by
  have : IsProbabilityMeasure Q' := hQ'.1
  let Q_V := voronoiProjectionMeasure Q₀ centers cells
  have : IsProbabilityMeasure Q_V :=
    isProbabilityMeasure_voronoiProjectionMeasure hpart hmeas hQ₀supp
  have hQ₀_proj : TauCeti.wassersteinEDist 1 Q₀ Q_V ≤ ENNReal.ofReal β :=
    wassersteinEDist_one_voronoiProjection_le hpart hmeas hQ₀supp hcover
  have hQ'supp : Q' Sᶜ = 0 := measure_mono_null (Set.compl_subset_compl.2 hsub) hQ'.2.1
  have hQ'Q₀ : TauCeti.wassersteinEDist 1 Q' Q₀ ≤ ENNReal.ofReal (r + β) := by
    calc
      TauCeti.wassersteinEDist 1 Q' Q₀
          ≤ TauCeti.wassersteinEDist 1 Q' Q_V + TauCeti.wassersteinEDist 1 Q_V Q₀ :=
        TauCeti.wassersteinEDist_triangle measurable_edist le_rfl Q' Q_V Q₀
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal β := by
        rw [TauCeti.wassersteinEDist_comm measurable_edist 1 Q_V Q₀]
        exact add_le_add hQ'.2.2 hQ₀_proj
      _ = ENNReal.ofReal (r + β) := (ENNReal.ofReal_add hr hβ).symm
  exact exists_mem_kantorovichBall_wassersteinEDist_one_le hQ'supp hQ₀supp hr hβ hQ'Q₀

/-- **Lipschitz expectation bound via Kantorovich–Rubinstein weak duality.** For probability
measures `μ, ν` at finite Wasserstein-1 distance and any `K`-Lipschitz integrable function
`f : X → ℝ`, the difference of expectations satisfies `|∫ f ∂μ - ∫ f ∂ν| ≤ K * (W₁(μ, ν)).toReal`.
-/
theorem abs_integral_sub_integral_le_mul_toReal_wassersteinEDist_one
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : ℝ≥0} {f : X → ℝ} (hf : LipschitzWith K f)
    (hμ : Integrable f μ) (hν : Integrable f ν)
    (hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ (K : ℝ) * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  by_cases hK : K = 0
  · subst hK
    obtain ⟨x₀⟩ := μ.nonempty_of_neZero
    have hconst : ∀ x : X, f x = f x₀ := fun x ↦ by
      have hd := hf.dist_le_mul x x₀
      simp only [NNReal.coe_zero, zero_mul, dist_le_zero] at hd
      exact hd
    simp only [hconst, integral_const, probReal_univ, one_smul, sub_self, abs_zero,
      NNReal.coe_zero, zero_mul, le_refl]
  · have hKpos : (0 : ℝ) < K := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hK)
    let g : X → ℝ := fun x ↦ (K : ℝ)⁻¹ * f x
    have hg_lip : LipschitzWith 1 g := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      simp only [g, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hKpos),
        NNReal.coe_one, one_mul]
      exact (inv_mul_le_iff₀ hKpos).2 (by simpa only [Real.dist_eq] using hf.dist_le_mul x y)
    have hdir : ∀ (ρ σ : Measure X), Integrable g ρ → Integrable g σ →
        TauCeti.wassersteinEDist 1 ρ σ = TauCeti.wassersteinEDist 1 μ ν →
        ∫ x, g x ∂ρ - ∫ x, g x ∂σ ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal := by
      intro ρ σ hρ hσ heq
      have hle := heq ▸ TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg_lip hρ hσ
      have hto := ENNReal.toReal_mono hfin hle
      by_cases hpos : 0 ≤ ∫ x, g x ∂ρ - ∫ x, g x ∂σ
      · rwa [ENNReal.toReal_ofReal hpos] at hto
      · exact (le_of_not_ge hpos).trans ENNReal.toReal_nonneg
    have h1 := hdir μ ν (hμ.const_mul _) (hν.const_mul _) rfl
    have h2 := hdir ν μ (hν.const_mul _) (hμ.const_mul _)
      (TauCeti.wassersteinEDist_comm measurable_edist 1 ν μ)
    have habs : |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ (TauCeti.wassersteinEDist 1 μ ν).toReal :=
      abs_le.2 ⟨by linarith, h1⟩
    have hmul : ∫ x, g x ∂μ - ∫ x, g x ∂ν = (K : ℝ)⁻¹ * (∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
      simp only [g, integral_const_mul, mul_sub]
    rw [hmul, abs_mul, abs_of_pos (inv_pos.2 hKpos)] at habs
    exact (inv_mul_le_iff₀ hKpos).1 habs

end KantorovichBalls

section MinimaxStability

/-- Supremum perturbation bound under two-sided Hausdorff closeness of the maximization sets. -/
theorem abs_sSup_sub_sSup_le_of_hausdorff {α : Type*} {A B : Set α} {u : α → ℝ} {d : α → α → ℝ}
    {K H : ℝ} (hA : A.Nonempty) (hB : B.Nonempty) (hK : 0 ≤ K) (hbddA : BddAbove (u '' A))
    (hlip : ∀ a ∈ A, ∀ b ∈ B, |u a - u b| ≤ K * d a b)
    (hAB : ∀ a ∈ A, ∃ b ∈ B, d a b ≤ H) (hBA : ∀ b ∈ B, ∃ a ∈ A, d a b ≤ H) :
    |sSup (u '' A) - sSup (u '' B)| ≤ K * H := by
  have hB_pt : ∀ b ∈ B, u b ≤ sSup (u '' A) + K * H := by
    intro b hb
    obtain ⟨a, ha, hab⟩ := hBA b hb
    linarith [(abs_le.1 (hlip a ha b hb)).1, mul_le_mul_of_nonneg_left hab hK,
      le_csSup hbddA ⟨a, ha, rfl⟩]
  have hbddB : BddAbove (u '' B) :=
    ⟨sSup (u '' A) + K * H, by rintro _ ⟨b, hb, rfl⟩; exact hB_pt b hb⟩
  have hB_le : sSup (u '' B) ≤ sSup (u '' A) + K * H :=
    csSup_le (hB.image u) (by rintro _ ⟨b, hb, rfl⟩; exact hB_pt b hb)
  have hA_le : sSup (u '' A) ≤ sSup (u '' B) + K * H := by
    refine csSup_le (hA.image u) ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, hab⟩ := hAB a ha
    linarith [(abs_le.1 (hlip a ha b hb)).2, mul_le_mul_of_nonneg_left hab hK,
      le_csSup hbddB ⟨b, hb, rfl⟩]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Abstract Hausdorff minimax stability theorem.** If `|v z a - v z b| ≤ K * d a b` uniformly
over `z ∈ Z` and the maximization sets `A, B` are within two-sided `d`-Hausdorff distance `H`,
then the minimax optimal values differ by at most `K * H`. -/
theorem abs_sInf_sSup_sub_le_of_hausdorff {ι α : Type*} {Z : Set ι} {A B : Set α}
    {v : ι → α → ℝ} {d : α → α → ℝ} {K H : ℝ}
    (hZ : Z.Nonempty) (hA : A.Nonempty) (hB : B.Nonempty) (hK : 0 ≤ K)
    (hbddA : ∀ z ∈ Z, BddAbove (v z '' A))
    (hinfA : BddBelow ((fun z ↦ sSup (v z '' A)) '' Z))
    (hlip : ∀ z ∈ Z, ∀ a ∈ A, ∀ b ∈ B, |v z a - v z b| ≤ K * d a b)
    (hAB : ∀ a ∈ A, ∃ b ∈ B, d a b ≤ H) (hBA : ∀ b ∈ B, ∃ a ∈ A, d a b ≤ H) :
    |sInf ((fun z ↦ sSup (v z '' A)) '' Z) - sInf ((fun z ↦ sSup (v z '' B)) '' Z)| ≤ K * H :=
  abs_sInf_sub_sInf_le_of_uniform hZ hinfA fun z hz ↦
    abs_sSup_sub_sSup_le_of_hausdorff hA hB hK (hbddA z hz) (hlip z hz) hAB hBA

/-- **Kantorovich–Voronoi minimax stability theorem ($3 K \beta_V$ bound).** Under a measurable
Voronoi partition of `S` with covering radius `β` and `K`-Lipschitz loss functions `f z` for
`z ∈ Z`, discretizing the Wasserstein-1 Kantorovich ambiguity ball around `Q₀` onto
`Set.range centers` centered at `voronoiProjectionMeasure Q₀ centers cells` perturbs the minimax
optimal value by at most `3 * K * β`. -/
theorem abs_minimax_kantorovichBall_sub_discrete_le
    {ι X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] [StandardBorelSpace X]
    {V : ℕ} {Z : Set ι} {S : Set X} {centers : Fin V → X} {cells : Fin V → Set X}
    {Q₀ : Measure X} [IsProbabilityMeasure Q₀] {f : ι → X → ℝ} {K : ℝ≥0} {r β : ℝ}
    (hZ : Z.Nonempty) (hpart : IsVoronoiPartition S centers cells)
    (hmeas : ∀ j, MeasurableSet (cells j)) (hsub : Set.range centers ⊆ S)
    (hQ₀supp : Q₀ Sᶜ = 0) (hr : 0 ≤ r) (hβ : 0 ≤ β)
    (hcover : ∀ s ∈ S, ∃ j, dist s (centers j) ≤ β)
    (hlip : ∀ z ∈ Z, LipschitzWith K (f z))
    (hinf : BddBelow ((fun z ↦
      sSup ((fun Q ↦ ∫ x, f z x ∂Q) '' kantorovichBall S Q₀ r)) '' Z)) :
    |sInf ((fun z ↦ sSup ((fun Q ↦ ∫ x, f z x ∂Q) '' kantorovichBall S Q₀ r)) '' Z) -
      sInf ((fun z ↦ sSup ((fun Q ↦ ∫ x, f z x ∂Q) ''
        discreteKantorovichMeasureBall centers
          (voronoiProjectionMeasure Q₀ centers cells) r)) '' Z)| ≤
      3 * (K : ℝ) * β := by
  let Q_V := voronoiProjectionMeasure Q₀ centers cells
  have : IsProbabilityMeasure Q_V :=
    isProbabilityMeasure_voronoiProjectionMeasure hpart hmeas hQ₀supp
  let A := kantorovichBall S Q₀ r
  let B := discreteKantorovichMeasureBall centers Q_V r
  have hA_ne : A.Nonempty := ⟨Q₀, self_mem_kantorovichBall hQ₀supp r⟩
  have hB_ne : B.Nonempty :=
    ⟨Q_V, self_mem_kantorovichBall
      (voronoiProjectionMeasure_compl_range_eq_zero Q₀ centers cells) r⟩
  obtain ⟨s₀, hs₀⟩ := nonempty_of_prob_compl_eq_zero hQ₀supp
  obtain ⟨j₀, _⟩ := hcover s₀ hs₀
  have hS_bdd : Bornology.IsBounded S := by
    obtain ⟨R, hR⟩ := (Set.finite_range centers).isBounded.subset_closedBall (centers j₀)
    refine (Metric.isBounded_iff_subset_closedBall (centers j₀)).2 ⟨β + R, fun s hs ↦ ?_⟩
    obtain ⟨j, hj⟩ := hcover s hs
    have hjj₀ : dist (centers j) (centers j₀) ≤ R := Metric.mem_closedBall.1 (hR ⟨j, rfl⟩)
    exact Metric.mem_closedBall.2 ((dist_triangle s (centers j) (centers j₀)).trans (by linarith))
  have hmom : ∀ Q : Measure X, IsProbabilityMeasure Q → Q Sᶜ = 0 →
      TauCeti.HasFiniteMoment 1 Q := fun Q _ hQsupp ↦
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (centers j₀) hS_bdd (ae_iff.2 hQsupp)
  have hbddA : ∀ z ∈ Z, BddAbove ((fun Q ↦ ∫ x, f z x ∂Q) '' A) := by
    intro z hz
    obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall (centers j₀)
    refine ⟨|f z (centers j₀)| + (K : ℝ) * max R 0, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have : IsProbabilityMeasure Q := hQ.1
    have hint : Integrable (f z) Q := (hmom Q hQ.1 hQ.2.1).integrable_of_lipschitzWith (hlip z hz)
    have hae : ∀ᵐ x ∂Q, f z x ≤ |f z (centers j₀)| + (K : ℝ) * max R 0 := by
      filter_upwards [ae_iff.2 hQ.2.1] with x hx
      have hdx : dist x (centers j₀) ≤ max R 0 :=
        (Metric.mem_closedBall.1 (hR hx)).trans (le_max_left R 0)
      have hfx : |f z x - f z (centers j₀)| ≤ (K : ℝ) * dist x (centers j₀) := by
        simpa only [Real.dist_eq] using (hlip z hz).dist_le_mul x (centers j₀)
      linarith [(abs_le.1 hfx).2, le_abs_self (f z (centers j₀)),
        mul_le_mul_of_nonneg_left hdx K.coe_nonneg]
    calc
      ∫ x, f z x ∂Q ≤ ∫ _x, (|f z (centers j₀)| + (K : ℝ) * max R 0) ∂Q :=
        integral_mono_ae hint (integrable_const _) hae
      _ = |f z (centers j₀)| + (K : ℝ) * max R 0 := by simp
  let d : Measure X → Measure X → ℝ := fun P Q ↦ (TauCeti.wassersteinEDist 1 P Q).toReal
  have hlip_v : ∀ z ∈ Z, ∀ Q ∈ A, ∀ Q' ∈ B,
      |∫ x, f z x ∂Q - ∫ x, f z x ∂Q'| ≤ (K : ℝ) * d Q Q' := by
    intro z hz Q hQ Q' hQ'
    have : IsProbabilityMeasure Q := hQ.1
    have : IsProbabilityMeasure Q' := hQ'.1
    have hQmom := hmom Q hQ.1 hQ.2.1
    have hQ'mom := hmom Q' hQ'.1 (measure_mono_null (Set.compl_subset_compl.2 hsub) hQ'.2.1)
    have hfin : TauCeti.wassersteinEDist 1 Q Q' ≠ ⊤ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
        hQmom).1 hQ'mom
    exact abs_integral_sub_integral_le_mul_toReal_wassersteinEDist_one (hlip z hz)
      (hQmom.integrable_of_lipschitzWith (hlip z hz))
      (hQ'mom.integrable_of_lipschitzWith (hlip z hz)) hfin
  have hAB : ∀ Q ∈ A, ∃ Q' ∈ B, d Q Q' ≤ 3 * β := by
    intro Q hQ
    obtain ⟨Q', hQ', hW⟩ :=
      exists_mem_discreteKantorovichMeasureBall_wassersteinEDist_one_le
        hpart hmeas hQ₀supp hr hβ hcover hQ
    exact ⟨Q', hQ', by simpa only [d, ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * β)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hW⟩
  have hBA : ∀ Q' ∈ B, ∃ Q ∈ A, d Q Q' ≤ 3 * β := by
    intro Q' hQ'
    obtain ⟨Q, hQ, hW⟩ :=
      exists_mem_kantorovichBall_of_mem_discrete_wassersteinEDist_one_le
        hpart hmeas hsub hQ₀supp hr hβ hcover hQ'
    have hW' : TauCeti.wassersteinEDist 1 Q Q' ≤ ENNReal.ofReal (3 * β) := by
      rw [TauCeti.wassersteinEDist_comm measurable_edist]
      exact hW.trans (ENNReal.ofReal_le_ofReal (by linarith))
    exact ⟨Q, hQ, by simpa only [d, ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * β)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hW'⟩
  simpa only [mul_left_comm, mul_assoc] using
    abs_sInf_sSup_sub_le_of_hausdorff hZ hA_ne hB_ne K.coe_nonneg hbddA hinf hlip_v hAB hBA

end MinimaxStability

/-! ### Two-Regime Concentration Calibration Radius (Fournier–Guillin Inversion) -/

section TwoRegimeCalibration

/-- Two-regime measure-concentration tail upper bound modeling Fournier–Guillin Wasserstein
concentration: quadratic exponent `r ^ 2` in the small-radius regime `r ≤ 1` and tail exponent
`r ^ q` in the large-radius regime `r > 1`. -/
noncomputable def twoRegimeTailBound (C₁ C₂ q : ℝ) (N : ℕ) (r : ℝ) : ℝ :=
  if r ≤ 1 then C₁ * Real.exp (-C₂ * N * r ^ 2) else C₁ * Real.exp (-C₂ * N * r ^ q)

/-- Definitional equality for `twoRegimeTailBound`. -/
theorem twoRegimeTailBound_def (C₁ C₂ q : ℝ) (N : ℕ) (r : ℝ) :
    twoRegimeTailBound C₁ C₂ q N r =
      if r ≤ 1 then C₁ * Real.exp (-C₂ * N * r ^ 2) else C₁ * Real.exp (-C₂ * N * r ^ q) :=
  rfl

/-- Evaluation of `twoRegimeTailBound` in the small-radius regime `r ≤ 1`. -/
@[simp, grind =]
theorem twoRegimeTailBound_of_le_one {C₁ C₂ q : ℝ} {N : ℕ} {r : ℝ} (hr : r ≤ 1) :
    twoRegimeTailBound C₁ C₂ q N r = C₁ * Real.exp (-C₂ * N * r ^ 2) :=
  ite_eq_left hr

/-- Evaluation of `twoRegimeTailBound` in the large-radius regime `1 < r`. -/
@[simp, grind =]
theorem twoRegimeTailBound_of_one_lt {C₁ C₂ q : ℝ} {N : ℕ} {r : ℝ} (hr : 1 < r) :
    twoRegimeTailBound C₁ C₂ q N r = C₁ * Real.exp (-C₂ * N * r ^ q) :=
  ite_eq_right (not_le_of_gt hr)

/-- Nonnegativity of `twoRegimeTailBound` whenever the prefactor `C₁` is nonnegative. -/
theorem twoRegimeTailBound_nonneg {C₁ C₂ q : ℝ} {N : ℕ} {r : ℝ} (hC₁ : 0 ≤ C₁) :
    0 ≤ twoRegimeTailBound C₁ C₂ q N r := by
  by_cases hr : r ≤ 1
  · rw [twoRegimeTailBound_of_le_one hr]; exact mul_nonneg hC₁ (Real.exp_pos _).le
  · rw [twoRegimeTailBound_of_one_lt (lt_of_not_ge hr)]; exact mul_nonneg hC₁ (Real.exp_pos _).le

/-- Explicit confidence-level calibration radius inverting `twoRegimeTailBound` at significance
level `θ`: uses the `1 / 2` exponent above the regime threshold `Real.log (C₁ * θ⁻¹) / C₂ ≤ N`
and the `1 / q` exponent below it. -/
noncomputable def twoRegimeCalibrationRadius (C₁ C₂ q θ : ℝ) (N : ℕ) : ℝ :=
  if Real.log (C₁ * θ⁻¹) / C₂ ≤ (N : ℝ) then
    (Real.log (C₁ * θ⁻¹) / (C₂ * N)) ^ ((1 : ℝ) / 2)
  else
    (Real.log (C₁ * θ⁻¹) / (C₂ * N)) ^ (1 / q)

/-- Definitional equality for `twoRegimeCalibrationRadius`. -/
theorem twoRegimeCalibrationRadius_def (C₁ C₂ q θ : ℝ) (N : ℕ) :
    twoRegimeCalibrationRadius C₁ C₂ q θ N =
      if Real.log (C₁ * θ⁻¹) / C₂ ≤ (N : ℝ) then
        (Real.log (C₁ * θ⁻¹) / (C₂ * N)) ^ ((1 : ℝ) / 2)
      else
        (Real.log (C₁ * θ⁻¹) / (C₂ * N)) ^ (1 / q) :=
  rfl

/-- Evaluation of `twoRegimeCalibrationRadius` in the large-sample regime. -/
@[simp, grind =]
theorem twoRegimeCalibrationRadius_of_le {C₁ C₂ q θ : ℝ} {N : ℕ}
    (hN : Real.log (C₁ * θ⁻¹) / C₂ ≤ (N : ℝ)) :
    twoRegimeCalibrationRadius C₁ C₂ q θ N =
      (Real.log (C₁ * θ⁻¹) / (C₂ * N)) ^ ((1 : ℝ) / 2) :=
  ite_eq_left hN

/-- Evaluation of `twoRegimeCalibrationRadius` in the small-sample regime. -/
@[simp, grind =]
theorem twoRegimeCalibrationRadius_of_lt {C₁ C₂ q θ : ℝ} {N : ℕ}
    (hN : (N : ℝ) < Real.log (C₁ * θ⁻¹) / C₂) :
    twoRegimeCalibrationRadius C₁ C₂ q θ N =
      (Real.log (C₁ * θ⁻¹) / (C₂ * N)) ^ (1 / q) :=
  ite_eq_right (not_le_of_gt hN)

/-- Nonnegativity of `twoRegimeCalibrationRadius` whenever `0 < θ ≤ C₁` and `0 ≤ C₂`. -/
theorem twoRegimeCalibrationRadius_nonneg {C₁ C₂ q θ : ℝ} {N : ℕ}
    (hθ : 0 < θ) (hθC₁ : θ ≤ C₁) (hC₂ : 0 ≤ C₂) :
    0 ≤ twoRegimeCalibrationRadius C₁ C₂ q θ N := by
  have hlog : 0 ≤ Real.log (C₁ * θ⁻¹) :=
    Real.log_nonneg ((le_mul_inv_iff₀ hθ).2 (by simpa using hθC₁))
  have hbase : 0 ≤ Real.log (C₁ * θ⁻¹) / (C₂ * N) := div_nonneg hlog (by positivity)
  by_cases hN : Real.log (C₁ * θ⁻¹) / C₂ ≤ (N : ℝ)
  · rw [twoRegimeCalibrationRadius_of_le hN]; exact Real.rpow_nonneg hbase _
  · rw [twoRegimeCalibrationRadius_of_lt (lt_of_not_ge hN)]; exact Real.rpow_nonneg hbase _

/-- **Exact two-regime tail inversion.** For `0 < θ ≤ C₁`, `0 < C₂`, `0 < q`, and `0 < N`,
evaluating `twoRegimeTailBound` at `twoRegimeCalibrationRadius C₁ C₂ q θ N` recovers `θ`
identically across both concentration regimes. -/
theorem twoRegimeTailBound_twoRegimeCalibrationRadius_eq {C₁ C₂ q θ : ℝ} {N : ℕ}
    (hθ : 0 < θ) (hθC₁ : θ ≤ C₁) (hC₂ : 0 < C₂) (hq : 0 < q) (hN : 0 < N) :
    twoRegimeTailBound C₁ C₂ q N (twoRegimeCalibrationRadius C₁ C₂ q θ N) = θ := by
  have hC₁ : 0 < C₁ := hθ.trans_le hθC₁
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hC₂N : 0 < C₂ * (N : ℝ) := mul_pos hC₂ hNpos
  set L : ℝ := Real.log (C₁ * θ⁻¹) with hL_def
  have hL_nonneg : 0 ≤ L := Real.log_nonneg ((le_mul_inv_iff₀ hθ).2 (by simpa using hθC₁))
  have hexp : C₁ * Real.exp (-L) = θ := by
    rw [Real.exp_neg, hL_def, Real.exp_log (mul_pos hC₁ (inv_pos.2 hθ)), mul_inv, inv_inv]
    field_simp [hC₁.ne']
  have harg : -C₂ * (N : ℝ) * (L / (C₂ * N)) = -L := by field_simp [hC₂.ne', hNpos.ne']
  by_cases hreg : L / C₂ ≤ (N : ℝ)
  · have hr_eq := twoRegimeCalibrationRadius_of_le (C₁ := C₁) (q := q) hreg
    have hx0 : 0 ≤ L / (C₂ * N) := div_nonneg hL_nonneg hC₂N.le
    have hx1 : L / (C₂ * N) ≤ 1 :=
      (div_le_one hC₂N).2 (((div_le_iff₀ hC₂).1 hreg).trans_eq (mul_comm _ _))
    have hr1 : twoRegimeCalibrationRadius C₁ C₂ q θ N ≤ 1 :=
      hr_eq ▸ Real.rpow_le_one hx0 hx1 (by positivity)
    rw [twoRegimeTailBound_of_le_one hr1, hr_eq]
    have hpow : ((L / (C₂ * N)) ^ ((1 : ℝ) / 2)) ^ 2 = L / (C₂ * N) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
    rw [hpow, harg, hexp]
  · have hreg' : (N : ℝ) < L / C₂ := lt_of_not_ge hreg
    have hr_eq := twoRegimeCalibrationRadius_of_lt (C₁ := C₁) (q := q) hreg'
    have hx1 : 1 < L / (C₂ * N) :=
      (one_lt_div hC₂N).2 (by linarith [(lt_div_iff₀ hC₂).1 hreg'])
    have hr1 : 1 < twoRegimeCalibrationRadius C₁ C₂ q θ N :=
      hr_eq ▸ Real.one_lt_rpow hx1 (one_div_pos.2 hq)
    rw [twoRegimeTailBound_of_one_lt hr1, hr_eq, ← Real.rpow_mul (zero_le_one.trans hx1.le),
      one_div_mul_cancel hq.ne', Real.rpow_one, harg, hexp]

/-- As the sample size `N → ∞`, the two-regime calibration radius converges to `0`. -/
theorem tendsto_twoRegimeCalibrationRadius_zero {C₁ C₂ q θ : ℝ} (hC₂ : 0 < C₂) :
    Tendsto (fun N : ℕ ↦ twoRegimeCalibrationRadius C₁ C₂ q θ N) atTop (𝓝 0) := by
  have hev :
      (fun N : ℕ ↦ twoRegimeCalibrationRadius C₁ C₂ q θ N) =ᶠ[atTop]
        fun N : ℕ ↦ (Real.log (C₁ * θ⁻¹) / (C₂ * N)) ^ ((1 : ℝ) / 2) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (Real.log (C₁ * θ⁻¹) / C₂)]
      with N hN
    exact twoRegimeCalibrationRadius_of_le hN
  rw [tendsto_congr' hev]
  have hmul : Tendsto (fun N : ℕ ↦ C₂ * (N : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hC₂ tendsto_natCast_atTop_atTop
  have hdiv : Tendsto (fun N : ℕ ↦ Real.log (C₁ * θ⁻¹) / (C₂ * (N : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hmul
  have hcont : Continuous fun x : ℝ ↦ x ^ ((1 : ℝ) / 2) :=
    Real.continuous_rpow_const (by positivity)
  have hlim : Tendsto (fun N : ℕ ↦ (Real.log (C₁ * θ⁻¹) / (C₂ * (N : ℝ))) ^ ((1 : ℝ) / 2))
      atTop (𝓝 ((0 : ℝ) ^ ((1 : ℝ) / 2))) :=
    (hcont.tendsto 0).comp hdiv
  rwa [Real.zero_rpow (by positivity)] at hlim

end TwoRegimeCalibration

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma range_neg_one_one : Set.range (![(-1 : ℝ), 1]) = {(-1 : ℝ), 1} := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩

/-- Explicit first canonical Voronoi cell of `{-1, 1}` in `ℝ`: the closed half-line `(-∞, 0]`. -/
theorem canonicalVoronoiCell_real_neg_one_one_zero :
    canonicalVoronoiCell (Set.univ : Set ℝ) ![(-1 : ℝ), 1] 0 = Set.Iic 0 := by
  ext x
  simp only [mem_canonicalVoronoiCell_iff, Set.mem_univ, true_and, range_neg_one_one,
    Matrix.cons_val_zero, Metric.voronoiCell_real_neg_one_one_left, Set.mem_Iic]
  exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun k hk ↦ False.elim (Fin.not_lt_zero k hk)⟩⟩

/-- Explicit second canonical Voronoi cell of `{-1, 1}` in `ℝ`: the open half-line `(0, ∞)`. -/
theorem canonicalVoronoiCell_real_neg_one_one_one :
    canonicalVoronoiCell (Set.univ : Set ℝ) ![(-1 : ℝ), 1] 1 = Set.Ioi 0 := by
  ext x
  simp only [mem_canonicalVoronoiCell_iff, Set.mem_univ, true_and, range_neg_one_one,
    Matrix.cons_val_one, Matrix.cons_val_zero, Metric.voronoiCell_real_neg_one_one_right,
    Set.mem_Ici, Set.mem_Ioi]
  constructor
  · intro ⟨_, hnot⟩
    have h0 : x ∉ Set.Iic (0 : ℝ) := by
      simpa only [Matrix.cons_val_zero, Metric.voronoiCell_real_neg_one_one_left] using
        hnot 0 (by decide)
    exact lt_of_not_ge h0
  · intro hx
    refine ⟨hx.le, fun k hk ↦ ?_⟩
    fin_cases k
    · change x ∉ Metric.voronoiCell {(-1 : ℝ), 1} (-1)
      rw [Metric.voronoiCell_real_neg_one_one_left, Set.mem_Iic]
      exact not_le_of_gt hx
    · exact False.elim ((lt_irrefl _) hk)

/-- Non-vacuity witness for `IsVoronoiPartition` on `ℝ` with centers `-1` and `1`. -/
theorem isVoronoiPartition_real_neg_one_one :
    IsVoronoiPartition (Set.univ : Set ℝ) ![(-1 : ℝ), 1]
      (canonicalVoronoiCell Set.univ ![(-1 : ℝ), 1]) :=
  isVoronoiPartition_canonicalVoronoiCell (by norm_num) Set.univ ![(-1 : ℝ), 1]

/-- Non-tautology witness for `IsVoronoiPartition`: overlapping full-space cells on `ℝ` fail
pairwise disjointness. -/
theorem not_isVoronoiPartition_real_univ :
    ¬ IsVoronoiPartition (Set.univ : Set ℝ) ![(-1 : ℝ), 1] (fun _ ↦ Set.univ) := by
  intro h
  have hdisj : Disjoint (Set.univ : Set ℝ) Set.univ :=
    h.pairwise_disjoint (show (0 : Fin 2) ≠ 1 by decide)
  exact Set.disjoint_left.1 hdisj (Set.mem_univ (0 : ℝ)) (Set.mem_univ (0 : ℝ))

/-- Positive membership witness for `kantorovichBall` on `ℝ`: `δ₁` lies in the unit ball around
`δ₀`. -/
theorem dirac_mem_kantorovichBall_real :
    Measure.dirac (1 : ℝ) ∈ kantorovichBall Set.univ (Measure.dirac (0 : ℝ)) 1 := by
  refine ⟨inferInstance, by simp, ?_⟩
  rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq]
  norm_num

/-- Negative membership witness for `kantorovichBall` on `ℝ`: `δ₂` lies outside the unit ball
around `δ₀`. -/
theorem dirac_notMem_kantorovichBall_real :
    Measure.dirac (2 : ℝ) ∉ kantorovichBall Set.univ (Measure.dirac (0 : ℝ)) 1 := by
  intro h
  have hle := h.2.2
  rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, edist_dist, Real.dist_eq] at hle
  norm_num at hle

/-- Concrete evaluation witness for `twoRegimeTailBound_twoRegimeCalibrationRadius_eq` at
`C₁ = 2`, `C₂ = 1`, `q = 1`, `θ = 1 / 2`, and `N = 1`. -/
theorem twoRegimeTailBound_twoRegimeCalibrationRadius_real_witness :
    twoRegimeTailBound 2 1 1 1 (twoRegimeCalibrationRadius 2 1 1 (1 / 2) 1) = 1 / 2 :=
  twoRegimeTailBound_twoRegimeCalibrationRadius_eq (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end Witnesses

end VariationalAnalysis
