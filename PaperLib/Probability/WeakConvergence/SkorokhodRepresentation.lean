module

public import Mathlib.Topology.MetricSpace.Polish
public import PaperLib.Probability.Cdf.Basic
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf

import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Skorokhod's Representation Theorem on the Real Line and Polish Spaces

This module proves Skorokhod's representation theorem both on the real line (via generalized
inverse quantile functions and `ProbabilityTheory.IsCdf`) and on arbitrary Polish spaces (via
nested null-frontier Borel partition trees on `[0, 1)`), together with counterexamples
demonstrating that changing the underlying probability space can be necessary and that weak
convergence cannot be omitted:

1. **Real-line quantile convergence and `IsCdf` Skorokhod representation**: pointwise convergence
   `ProbabilityTheory.tendsto_quantile_of_tendsto_of_continuousWithinAt` of `Measure.quantile` at
   interior continuity levels along arbitrary filters, almost-everywhere convergence
   `ProbabilityTheory.ae_tendsto_quantile_of_tendsto_probabilityMeasure` on `(0, 1)`, the
   measure-level real-line representation
   `ProbabilityTheory.exists_measurable_cdf_ae_tendsto_volume_Ioo_of_tendsto`, Borel measurability
   `ProbabilityTheory.IsCdf.measurable_genInvCdf`, and the functional cumulative distribution
   function representations
   `ProbabilityTheory.IsCdf.ae_tendsto_genInvCdf_of_forall_continuousAt_tendsto` and
   `ProbabilityTheory.IsCdf.exists_ae_tendsto_of_forall_continuousAt_tendsto`.
2. **Null-frontier measurable partition trees**: existence
   `MeasureTheory.Measure.exists_null_frontier_partition_tree` of a refining sequence of countable
   Borel partitions of any separable metric space into sets of `μ`-null frontier whose closures have
   diameter at most `(1 / 2) ^ k` at depth `k ≥ 1`.
3. **General Polish-space Skorokhod representation**: measure-level Skorokhod coupling
   `MeasureTheory.ProbabilityMeasure.exists_measurable_ae_tendsto_of_tendsto` on
   `(ℝ, volume.restrict (Set.Ico 0 1))` and random-element Skorokhod coupling
   `MeasureTheory.TendstoInDistribution.exists_identDistrib_ae_tendsto` for families of random
   elements taking values in an arbitrary Polish Borel space `E`.
4. **Counterexamples and sharpness of hypotheses**: the explicit alternating Rademacher sequence on
   `(0, 1)` (`ProbabilityTheory.tendstoInDistribution_altRademacher_not_ae_tendsto_and_skorokhod`,
   `ProbabilityTheory.exists_tendstoInDistribution_not_ae_tendsto_and_skorokhod`) that converges in
   distribution and admits an almost-surely convergent Skorokhod coupling while diverging pointwise
   everywhere on its original space, and an alternating Dirac sequence
   (`ProbabilityTheory.not_exists_ae_tendsto_coupling_of_alternating_dirac`) admitting no
   almost-surely convergent coupling on any probability space.

## Main declarations

* `ProbabilityTheory.tendsto_quantile_of_tendsto_of_continuousWithinAt`,
  `ProbabilityTheory.ae_tendsto_quantile_of_tendsto_probabilityMeasure`: interior continuity-point
  and almost-everywhere quantile convergence along weakly convergent families on `ℝ`.
* `ProbabilityTheory.exists_measurable_cdf_ae_tendsto_volume_Ioo_of_tendsto`,
  `ProbabilityTheory.IsCdf.measurable_genInvCdf`,
  `ProbabilityTheory.IsCdf.ae_tendsto_genInvCdf_of_forall_continuousAt_tendsto`,
  `ProbabilityTheory.IsCdf.exists_ae_tendsto_of_forall_continuousAt_tendsto`: real-line Skorokhod
  representation theorems for `ProbabilityMeasure ℝ`, `ProbabilityTheory.cdf`, and
  `ProbabilityTheory.IsCdf`.
* `MeasureTheory.Measure.exists_null_frontier_partition_tree`: nested countable Borel partition
  trees with null boundaries and exponentially shrinking closure diameters on separable metric
  spaces.
* `MeasureTheory.ProbabilityMeasure.exists_measurable_ae_tendsto_of_tendsto`,
  `MeasureTheory.TendstoInDistribution.exists_identDistrib_ae_tendsto`: Skorokhod's representation
  theorem on general Polish Borel spaces.
* `ProbabilityTheory.tendstoInDistribution_altRademacher_not_ae_tendsto_and_skorokhod`,
  `ProbabilityTheory.exists_tendstoInDistribution_not_ae_tendsto_and_skorokhod`,
  `ProbabilityTheory.not_exists_ae_tendsto_coupling_of_alternating_dirac`: counterexamples showing
  that changing the probability space can be necessary and that weak convergence cannot be omitted.
-/

public section

open BoundedContinuousFunction Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Real-line quantile convergence and `IsCdf` Skorokhod representation -/

namespace ProbabilityTheory

/-- Along any weakly convergent family of probability measures on `ℝ`, the lower quantile functions
converge at every level `u ∈ (0, 1)` at which the limiting quantile function is continuous within
`(0, 1)`. -/
theorem tendsto_quantile_of_tendsto_of_continuousWithinAt {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (hμs : Tendsto μs l (𝓝 μ))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hcont : ContinuousWithinAt (μ : Measure ℝ).quantile (Ioo 0 1) u) :
    Tendsto (fun i ↦ (μs i : Measure ℝ).quantile u) l (𝓝 ((μ : Measure ℝ).quantile u)) := by
  have hdense : Dense {x : ℝ | ¬ ContinuousAt (cdf (μ : Measure ℝ)) x}ᶜ :=
    ((cdf (μ : Measure ℝ)).mono.countable_not_continuousAt).dense_compl ℝ
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨x, ⟨hax, hxq⟩, hx_cont⟩ :=
      hdense.inter_open_nonempty (Ioo a ((μ : Measure ℝ).quantile u)) isOpen_Ioo
        (nonempty_Ioo.2 ha)
    have hcdf_lt : cdf (μ : Measure ℝ) x < u :=
      ((μ : Measure ℝ).lt_quantile_iff hu.1 hu.2).1 hxq
    have h_ev :=
      (ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hμs
        (not_not.1 hx_cont)).eventually (gt_mem_nhds hcdf_lt)
    filter_upwards [h_ev] with i hi
    exact hax.trans (((μs i : Measure ℝ).lt_quantile_iff hu.1 hu.2).2 hi)
  · set m := ((μ : Measure ℝ).quantile u + b) / 2
    have hqm : (μ : Measure ℝ).quantile u < m := by dsimp [m]; linarith
    have hmb : m < b := by dsimp [m]; linarith
    have hca : ContinuousAt (μ : Measure ℝ).quantile u :=
      hcont.continuousAt (Ioo_mem_nhds hu.1 hu.2)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.mem_nhds_iff.1 (hca.eventually (gt_mem_nhds hqm))
    set v := u + min (δ / 2) ((1 - u) / 2)
    have huv : u < v := by
      have : 0 < min (δ / 2) ((1 - u) / 2) := lt_min (half_pos hδ0) (by linarith [hu.2])
      linarith
    have hv1 : v < 1 := by
      have : min (δ / 2) ((1 - u) / 2) ≤ (1 - u) / 2 := min_le_right _ _
      linarith [hu.2]
    have hv_ball : v ∈ Metric.ball u δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 huv)]
      have h1 : v - u ≤ δ / 2 := by dsimp [v]; exact add_sub_cancel_left u _ ▸ min_le_left _ _
      linarith
    have hqv : (μ : Measure ℝ).quantile v < m := hδ hv_ball
    obtain ⟨y, ⟨hmy, hyb⟩, hy_cont⟩ :=
      hdense.inter_open_nonempty (Ioo m b) isOpen_Ioo (nonempty_Ioo.2 hmb)
    have hvcdf : v ≤ cdf (μ : Measure ℝ) y :=
      ((μ : Measure ℝ).quantile_le_iff (hu.1.trans huv) hv1).1 (hqv.trans hmy).le
    have hucdf : u < cdf (μ : Measure ℝ) y := huv.trans_le hvcdf
    have h_ev :=
      (ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hμs
        (not_not.1 hy_cont)).eventually (lt_mem_nhds hucdf)
    filter_upwards [h_ev] with i hi
    exact (((μs i : Measure ℝ).quantile_le_iff hu.1 hu.2).2 hi.le).trans_lt hyb

/-- Along any weakly convergent family of probability measures on `ℝ`, the quantile functions
converge almost everywhere with respect to Lebesgue measure restricted to `(0, 1)`. -/
theorem ae_tendsto_quantile_of_tendsto_probabilityMeasure {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (hμs : Tendsto μs l (𝓝 μ)) :
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun i ↦ (μs i : Measure ℝ).quantile u) l (𝓝 ((μ : Measure ℝ).quantile u)) := by
  refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
  filter_upwards [((μ : Measure ℝ).monotoneOn_quantile).countable_not_continuousWithinAt.ae_notMem
    volume] with u hnot hu
  exact tendsto_quantile_of_tendsto_of_continuousWithinAt hμs hu
    (by_contra fun hc ↦ hnot ⟨hu, hc⟩)

/-- **Real-line Skorokhod representation on `(0, 1)`.** Given `Tendsto μs l (𝓝 μ)` in
`ProbabilityMeasure ℝ`, the quantile maps on `(ℝ, volume.restrict (Ioo 0 1))` are measurable, have
exact pushforward laws `μs i` and `μ` (and matching `ProbabilityTheory.cdf`), and converge almost
everywhere along `l`. -/
theorem exists_measurable_cdf_ae_tendsto_volume_Ioo_of_tendsto {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} (hμs : Tendsto μs l (𝓝 μ)) :
    ∃ (Y : ι → ℝ → ℝ) (Y₀ : ℝ → ℝ),
      (∀ i, Measurable (Y i)) ∧ Measurable Y₀ ∧
      (∀ i, (volume.restrict (Ioo (0 : ℝ) 1)).map (Y i) = (μs i : Measure ℝ)) ∧
      (volume.restrict (Ioo (0 : ℝ) 1)).map Y₀ = (μ : Measure ℝ) ∧
      (∀ i, cdf ((volume.restrict (Ioo (0 : ℝ) 1)).map (Y i)) = cdf (μs i : Measure ℝ)) ∧
      cdf ((volume.restrict (Ioo (0 : ℝ) 1)).map Y₀) = cdf (μ : Measure ℝ) ∧
      ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), Tendsto (fun i ↦ Y i u) l (𝓝 (Y₀ u)) := by
  refine ⟨fun i ↦ (μs i : Measure ℝ).quantile, (μ : Measure ℝ).quantile,
    fun i ↦ (μs i : Measure ℝ).measurable_quantile, (μ : Measure ℝ).measurable_quantile,
    fun i ↦ (μs i : Measure ℝ).map_quantile_volume_Ioo,
    (μ : Measure ℝ).map_quantile_volume_Ioo,
    fun i ↦ by rw [(μs i : Measure ℝ).map_quantile_volume_Ioo],
    by rw [(μ : Measure ℝ).map_quantile_volume_Ioo],
    ae_tendsto_quantile_of_tendsto_probabilityMeasure hμs⟩

/-- For any cumulative distribution function `F`, its lower generalized inverse `genInvCdf F` is
Borel measurable on `ℝ`. -/
theorem IsCdf.measurable_genInvCdf {F : ℝ → ℝ} (hF : IsCdf F) :
    Measurable (genInvCdf F) := by
  have hq : genInvCdf F = hF.toStieltjesFunction.measure.quantile := by
    ext u
    exact (hF.quantile_measure u).symm
  rw [hq]
  exact hF.toStieltjesFunction.measure.measurable_quantile

/-- For cumulative distribution functions `F_n` converging to `F` at every continuity point of `F`
along a countably generated filter `l`, the lower generalized inverses `genInvCdf (F_n i)` and
`genInvCdf F` are Borel measurable on `ℝ`, push `volume.restrict (Ioo 0 1)` forward to laws with
cumulative distribution functions `F_n i` and `F`, and satisfy `genInvCdf (F_n i) u → genInvCdf F u`
for `volume.restrict (Ioo 0 1)`-almost every `u`. -/
theorem IsCdf.ae_tendsto_genInvCdf_of_forall_continuousAt_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {F_n : ι → ℝ → ℝ} {F : ℝ → ℝ} (hFn : ∀ i, IsCdf (F_n i)) (hF : IsCdf F)
    (hlim : ∀ x, ContinuousAt F x → Tendsto (fun i ↦ F_n i x) l (𝓝 (F x))) :
    (∀ i, Measurable (genInvCdf (F_n i))) ∧ Measurable (genInvCdf F) ∧
    (∀ i, (cdf ((volume.restrict (Ioo (0 : ℝ) 1)).map (genInvCdf (F_n i))) : ℝ → ℝ) = F_n i) ∧
    (cdf ((volume.restrict (Ioo (0 : ℝ) 1)).map (genInvCdf F)) : ℝ → ℝ) = F ∧
    ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      Tendsto (fun i ↦ genInvCdf (F_n i) u) l (𝓝 (genInvCdf F u)) := by
  let μs : ι → ProbabilityMeasure ℝ :=
    fun i ↦ ⟨(hFn i).toStieltjesFunction.measure, (hFn i).isProbabilityMeasure_measure⟩
  let μ : ProbabilityMeasure ℝ := ⟨hF.toStieltjesFunction.measure, hF.isProbabilityMeasure_measure⟩
  have hcdf_s (i : ι) : (cdf (μs i : Measure ℝ) : ℝ → ℝ) = F_n i := (hFn i).cdf_measure
  have hcdf_0 : (cdf (μ : Measure ℝ) : ℝ → ℝ) = F := hF.cdf_measure
  have hweak : Tendsto μs l (𝓝 μ) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf]
    intro x hx
    rw [hcdf_0] at hx
    simpa only [hcdf_s, hcdf_0] using hlim x hx
  have hq_s (i : ι) : (μs i : Measure ℝ).quantile = genInvCdf (F_n i) := by
    ext u
    exact (hFn i).quantile_measure u
  have hq_0 : (μ : Measure ℝ).quantile = genInvCdf F := by
    ext u
    exact hF.quantile_measure u
  refine ⟨fun i ↦ (hFn i).measurable_genInvCdf, hF.measurable_genInvCdf, fun i ↦ ?_, ?_, ?_⟩
  · have hmap : (volume.restrict (Ioo (0 : ℝ) 1)).map (genInvCdf (F_n i)) = (μs i : Measure ℝ) := by
      rw [← hq_s i]
      exact (μs i : Measure ℝ).map_quantile_volume_Ioo
    rw [hmap, hcdf_s i]
  · have hmap : (volume.restrict (Ioo (0 : ℝ) 1)).map (genInvCdf F) = (μ : Measure ℝ) := by
      rw [← hq_0]
      exact (μ : Measure ℝ).map_quantile_volume_Ioo
    rw [hmap, hcdf_0]
  · simpa only [hq_s, hq_0] using ae_tendsto_quantile_of_tendsto_probabilityMeasure hweak

/-- **Skorokhod's representation theorem for cumulative distribution functions on `ℝ`.** If
`F_n : ℕ → ℝ → ℝ` and `F : ℝ → ℝ` satisfy `IsCdf` and `F_n n x → F x` at every continuity point
`x` of `F`, then there exist a probability space `(Ω, mΩ, P)` and measurable random variables
`Y : ℕ → Ω → ℝ` and `Y₀ : Ω → ℝ` with cumulative distribution functions `F_n n` and `F` such that
`Y n ω → Y₀ ω` almost surely. -/
theorem IsCdf.exists_ae_tendsto_of_forall_continuousAt_tendsto
    {F_n : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (hFn : ∀ n, IsCdf (F_n n)) (hF : IsCdf F)
    (hlim : ∀ x, ContinuousAt F x → Tendsto (fun n ↦ F_n n x) atTop (𝓝 (F x))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y : ℕ → Ω → ℝ) (Y₀ : Ω → ℝ),
      (∀ n, Measurable (Y n)) ∧ Measurable Y₀ ∧
      (∀ n, (cdf (P.map (Y n)) : ℝ → ℝ) = F_n n) ∧
      (cdf (P.map Y₀) : ℝ → ℝ) = F ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω)) := by
  obtain ⟨hmeas_n, hmeas_0, hcdf_n, hcdf_0, hae⟩ :=
    IsCdf.ae_tendsto_genInvCdf_of_forall_continuousAt_tendsto hFn hF hlim
  have hP : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  exact ⟨ℝ, inferInstance, volume.restrict (Ioo (0 : ℝ) 1), hP,
    fun n ↦ genInvCdf (F_n n), genInvCdf F, hmeas_n, hmeas_0, hcdf_n, hcdf_0, hae⟩

end ProbabilityTheory

/-! ### Null-frontier measurable partition trees on separable metric spaces -/

namespace MeasureTheory.Measure

private def buildCell {E : Type*} (basePart : ℕ → ℕ → Set E) : ∀ k : ℕ, (Fin k → ℕ) → Set E
  | 0, _ => univ
  | k + 1, α => buildCell basePart k (Fin.init α) ∩ basePart k (α (Fin.last k))

/-- On any separable metric space equipped with an s-finite Borel-compatible measure `μ`, there
exists a nested sequence of countable measurable partitions `cell k : (Fin k → ℕ) → Set E` such
that `cell 0 _ = univ`, the children `cell (k + 1) (Fin.snoc β j)` partition `cell k β`, every cell
has `μ`-null frontier, and for `k ≥ 1` every `closure (cell k α)` has diameter at most
`(1 / 2) ^ k`. -/
theorem exists_null_frontier_partition_tree
    {E : Type*} [MetricSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E) [SFinite μ] :
    ∃ cell : ∀ k : ℕ, (Fin k → ℕ) → Set E,
      (∀ α, cell 0 α = univ) ∧
      (∀ k (β : Fin k → ℕ), Pairwise (Disjoint on fun j : ℕ ↦ cell (k + 1) (Fin.snoc β j))) ∧
      (∀ k (β : Fin k → ℕ), (⋃ j : ℕ, cell (k + 1) (Fin.snoc β j)) = cell k β) ∧
      (∀ k α, MeasurableSet (cell k α)) ∧
      (∀ k, Pairwise (Disjoint on cell k)) ∧
      (∀ k, (⋃ α : Fin k → ℕ, cell k α) = univ) ∧
      (∀ k α, μ (frontier (cell k α)) = 0) ∧
      ∀ k ≥ 1, ∀ (α : Fin k → ℕ), ∀ x ∈ closure (cell k α), ∀ y ∈ closure (cell k α),
        dist x y ≤ (1 / 2 : ℝ) ^ k := by
  rcases isEmpty_or_nonempty E with hE | hE
  · refine ⟨fun _ _ ↦ ∅,
      fun _ ↦ (univ_eq_empty_iff.2 hE).symm,
      fun _ _ _ _ _ ↦ disjoint_empty _,
      fun _ _ ↦ iUnion_const _,
      fun _ _ ↦ .empty,
      fun _ _ _ _ ↦ disjoint_empty _,
      fun _ ↦ (iUnion_const _).trans (univ_eq_empty_iff.2 hE).symm,
      fun _ _ ↦ by simp,
      fun _ _ _ x _ ↦ False.elim (hE.false x)⟩
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  have hpow_lt (k : ℕ) : (1 / 2 : ℝ) ^ (k + 3) < (1 / 2 : ℝ) ^ (k + 2) := by
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 2) := by positivity
    calc (1 / 2 : ℝ) ^ (k + 3) = (1 / 2) * (1 / 2 : ℝ) ^ (k + 2) := by ring
      _ < 1 * (1 / 2 : ℝ) ^ (k + 2) := by linarith
      _ = (1 / 2 : ℝ) ^ (k + 2) := one_mul _
  choose ρ hρ_mem hρ_null using fun k : ℕ ↦
    μ.exists_forall_null_frontier_thickening (fun m : ℕ ↦ ({u m} : Set E)) (hpow_lt k)
  simp only [Metric.thickening_singleton] at hρ_null
  let basePart (k : ℕ) : ℕ → Set E := disjointed (fun m ↦ Metric.ball (u m) (ρ k))
  have hbase_meas (k m : ℕ) : MeasurableSet (basePart k m) :=
    disjointedRec (p := MeasurableSet) (fun _ _ ht ↦ ht.diff measurableSet_ball)
      measurableSet_ball
  have hbase_disj (k : ℕ) : Pairwise (Disjoint on basePart k) := disjoint_disjointed _
  have hbase_union (k : ℕ) : (⋃ m : ℕ, basePart k m) = univ := by
    rw [iUnion_disjointed, eq_univ_iff_forall]
    intro x
    have hρ_pos : 0 < ρ k := lt_trans (by positivity) (hρ_mem k).1
    obtain ⟨m, hm⟩ := (Metric.denseRange_iff.1 hu) x (ρ k) hρ_pos
    exact mem_iUnion.2 ⟨m, Metric.mem_ball.2 hm⟩
  have hbase_front (k m : ℕ) : μ (frontier (basePart k m)) = 0 := by
    refine disjointedRec (p := fun t ↦ μ (frontier t) = 0) (fun t j ht ↦ ?_) (hρ_null k m)
    rw [Set.sdiff_eq]
    exact null_frontier_inter ht (by rw [frontier_compl]; exact hρ_null k j)
  have hbase_diam (k m : ℕ) {x y : E}
      (hx : x ∈ closure (basePart k m)) (hy : y ∈ closure (basePart k m)) :
      dist x y ≤ (1 / 2 : ℝ) ^ (k + 1) := by
    have hsub : closure (basePart k m) ⊆ Metric.closedBall (u m) (ρ k) :=
      Metric.isClosed_closedBall.closure_subset_iff.2
        ((disjointed_subset _ m).trans Metric.ball_subset_closedBall)
    have hxu : dist x (u m) ≤ ρ k := Metric.mem_closedBall.1 (hsub hx)
    have hyu : dist y (u m) ≤ ρ k := Metric.mem_closedBall.1 (hsub hy)
    have hρ_hi : ρ k < (1 / 2 : ℝ) ^ (k + 2) := (hρ_mem k).2
    have htwo : 2 * (1 / 2 : ℝ) ^ (k + 2) = (1 / 2 : ℝ) ^ (k + 1) := by ring
    calc dist x y ≤ dist x (u m) + dist (u m) y := dist_triangle x (u m) y
      _ = dist x (u m) + dist y (u m) := by rw [dist_comm (u m) y]
      _ ≤ ρ k + ρ k := add_le_add hxu hyu
      _ ≤ 2 * (1 / 2 : ℝ) ^ (k + 2) := by linarith
      _ = (1 / 2 : ℝ) ^ (k + 1) := htwo
  let cell := buildCell basePart
  have hcell_snoc (k : ℕ) (β : Fin k → ℕ) (j : ℕ) :
      cell (k + 1) (Fin.snoc β j) = cell k β ∩ basePart k j := by
    simp only [cell, buildCell, Fin.init_snoc, Fin.snoc_last]
  refine ⟨cell, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k β i j hij
    rw [onFun, hcell_snoc, hcell_snoc]
    exact (hbase_disj k hij).mono inter_subset_right inter_subset_right
  · intro k β
    simp_rw [hcell_snoc, ← inter_iUnion, hbase_union, inter_univ]
  · intro k
    induction k with
    | zero => exact fun _ ↦ .univ
    | succ k ih => exact fun α ↦ (ih (Fin.init α)).inter (hbase_meas k _)
  · intro k
    induction k with
    | zero =>
      intro α₁ α₂ hne
      exact (hne (Subsingleton.elim α₁ α₂)).elim
    | succ k ih =>
      intro α₁ α₂ hne
      by_cases hinit : Fin.init α₁ = Fin.init α₂
      · have hlast : α₁ (Fin.last k) ≠ α₂ (Fin.last k) := by
          intro hlast_eq
          apply hne
          rw [← Fin.snoc_init_self α₁, ← Fin.snoc_init_self α₂, hinit, hlast_eq]
        exact (hbase_disj k hlast).mono inter_subset_right inter_subset_right
      · exact (ih hinit).mono inter_subset_left inter_subset_left
  · intro k
    induction k with
    | zero => exact iUnion_const univ
    | succ k ih =>
      rw [eq_univ_iff_forall]
      intro x
      obtain ⟨β, hβ⟩ := mem_iUnion.1 (ih.symm ▸ mem_univ x)
      obtain ⟨j, hj⟩ := mem_iUnion.1 ((hbase_union k).symm ▸ mem_univ x)
      refine mem_iUnion.2 ⟨Fin.snoc β j, ?_⟩
      rw [hcell_snoc]
      exact ⟨hβ, hj⟩
  · intro k
    induction k with
    | zero => exact fun _ ↦ by simp [cell, buildCell]
    | succ k ih =>
      exact fun α ↦ null_frontier_inter (ih (Fin.init α)) (hbase_front k _)
  · intro k hk α x hx y hy
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hsub : closure (cell (m + 1) α) ⊆ closure (basePart m (α (Fin.last m))) :=
      closure_mono inter_subset_right
    exact hbase_diam m (α (Fin.last m)) (hsub hx) (hsub hy)

end MeasureTheory.Measure

/-! ### Polish-space Skorokhod construction on `[0, 1)` -/

section PolishSkorokhodConstruction

private lemma iUnion_Ico_eq_of_monotone_tendsto {S : ℕ → ℝ} {R : ℝ}
    (hmono : Monotone S) (htend : Tendsto S atTop (𝓝 R)) :
    (⋃ j : ℕ, Ico (S j) (S (j + 1))) = Ico (S 0) R := by
  refine Subset.antisymm (iUnion_subset fun j t ht ↦ ?_) fun t ht ↦ ?_
  · exact ⟨(hmono (Nat.zero_le j)).trans ht.1,
      ht.2.trans_le (ge_of_tendsto htend (eventually_atTop.2 ⟨j + 1, fun _ hm ↦ hmono hm⟩))⟩
  · classical
    have hex : ∃ n : ℕ, t < S n := (htend.eventually (lt_mem_nhds ht.2)).exists
    set m := Nat.find hex
    have hm_spec : t < S m := Nat.find_spec hex
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ (hm0 ▸ hm_spec).not_ge ht.1
    refine mem_iUnion.2 ⟨m - 1, ?_, ?_⟩
    · exact not_lt.1 (Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one))
    · rwa [Nat.sub_add_cancel hm_pos]

private lemma pairwise_disjoint_Ico_of_monotone {S : ℕ → ℝ} (hmono : Monotone S) :
    Pairwise (Disjoint on fun j : ℕ ↦ Ico (S j) (S (j + 1))) := by
  intro i j hij
  rw [onFun, Set.disjoint_left]
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · intro t hti htj
    exact (hti.2.trans_le (hmono (Nat.succ_le_of_lt hlt))).not_ge htj.1
  · intro t hti htj
    exact (htj.2.trans_le (hmono (Nat.succ_le_of_lt hgt))).not_ge hti.1

private lemma tendsto_sum_range_measureReal_iUnion {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsFiniteMeasure ν] {s : ℕ → Set E}
    (hs_meas : ∀ j, MeasurableSet (s j)) (hs_disj : Pairwise (Disjoint on s)) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ν.real (s j)) atTop (𝓝 (ν.real (⋃ j, s j))) := by
  have hsum : HasSum (fun j ↦ ν (s j)) (ν (⋃ j, s j)) := by
    rw [measure_iUnion hs_disj hs_meas]
    exact CompleteLattice.summable.hasSum
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hsum.tendsto_sum_nat
  refine hreal.congr fun n ↦ ?_
  simp only [Function.comp_apply, measureReal_def]
  exact ENNReal.toReal_sum fun j _ ↦ measure_ne_top ν (s j)

private structure PartitionTree (E : Type*) [MetricSpace E] [MeasurableSpace E]
    (μ : Measure E) where
  cell : ∀ k : ℕ, (Fin k → ℕ) → Set E
  cell_zero : ∀ α, cell 0 α = univ
  child_disjoint : ∀ k (β : Fin k → ℕ),
    Pairwise (Disjoint on fun j : ℕ ↦ cell (k + 1) (Fin.snoc β j))
  child_iUnion : ∀ k (β : Fin k → ℕ), (⋃ j : ℕ, cell (k + 1) (Fin.snoc β j)) = cell k β
  measurableSet_cell : ∀ k α, MeasurableSet (cell k α)
  pairwise_disjoint : ∀ k, Pairwise (Disjoint on cell k)
  iUnion_cell : ∀ k, (⋃ α : Fin k → ℕ, cell k α) = univ
  null_frontier : ∀ k α, μ (frontier (cell k α)) = 0
  dist_le_of_mem_closure : ∀ k ≥ 1, ∀ (α : Fin k → ℕ),
    ∀ x ∈ closure (cell k α), ∀ y ∈ closure (cell k α), dist x y ≤ (1 / 2 : ℝ) ^ k

section BasicTree

variable {E : Type*} [MetricSpace E] [MeasurableSpace E]

private lemma PartitionTree.cell_subset_init {μ : Measure E} (T : PartitionTree E μ)
    (k : ℕ) (α : Fin (k + 1) → ℕ) :
    T.cell (k + 1) α ⊆ T.cell k (Fin.init α) := by
  conv_lhs => rw [← Fin.snoc_init_self α]
  rw [← T.child_iUnion k (Fin.init α)]
  exact subset_iUnion (fun j : ℕ ↦ T.cell (k + 1) (Fin.snoc (Fin.init α) j)) (α (Fin.last k))

private noncomputable def PartitionTree.repPt {μ : Measure E} (T : PartitionTree E μ)
    (x₀ : E) (k : ℕ) (α : Fin k → ℕ) : E := by
  classical
  exact if h : (T.cell k α).Nonempty then h.some else x₀

private lemma PartitionTree.repPt_mem {μ : Measure E} (T : PartitionTree E μ) (x₀ : E)
    {k : ℕ} {α : Fin k → ℕ} (h : (T.cell k α).Nonempty) :
    T.repPt x₀ k α ∈ T.cell k α := by
  unfold PartitionTree.repPt
  simp only [h, ↓reduceDIte]
  exact h.some_mem

private noncomputable def PartitionTree.leftEnd {μ : Measure E} (T : PartitionTree E μ)
    (ν : Measure E) : ∀ k : ℕ, (Fin k → ℕ) → ℝ
  | 0, _ => 0
  | k + 1, α =>
    T.leftEnd ν k (Fin.init α) +
      ∑ j ∈ Finset.range (α (Fin.last k)), ν.real (T.cell (k + 1) (Fin.snoc (Fin.init α) j))

private noncomputable def PartitionTree.rightEnd {μ : Measure E} (T : PartitionTree E μ)
    (ν : Measure E) (k : ℕ) (α : Fin k → ℕ) : ℝ :=
  T.leftEnd ν k α + ν.real (T.cell k α)

private noncomputable def PartitionTree.subInt {μ : Measure E} (T : PartitionTree E μ)
    (ν : Measure E) (k : ℕ) (α : Fin k → ℕ) : Set ℝ :=
  Ico (T.leftEnd ν k α) (T.rightEnd ν k α)

private lemma PartitionTree.leftEnd_snoc {μ : Measure E} (T : PartitionTree E μ)
    (ν : Measure E) (k : ℕ) (β : Fin k → ℕ) (n : ℕ) :
    T.leftEnd ν (k + 1) (Fin.snoc β n) =
      T.leftEnd ν k β + ∑ j ∈ Finset.range n, ν.real (T.cell (k + 1) (Fin.snoc β j)) := by
  simp only [PartitionTree.leftEnd, Fin.init_snoc, Fin.snoc_last]

private lemma PartitionTree.rightEnd_snoc_eq_leftEnd_succ {μ : Measure E}
    (T : PartitionTree E μ) (ν : Measure E) (k : ℕ) (β : Fin k → ℕ) (n : ℕ) :
    T.rightEnd ν (k + 1) (Fin.snoc β n) = T.leftEnd ν (k + 1) (Fin.snoc β (n + 1)) := by
  rw [PartitionTree.rightEnd, T.leftEnd_snoc, T.leftEnd_snoc, Finset.sum_range_succ, add_assoc]

private lemma PartitionTree.monotone_leftEnd_snoc {μ : Measure E} (T : PartitionTree E μ)
    (ν : Measure E) (k : ℕ) (β : Fin k → ℕ) :
    Monotone (fun n : ℕ ↦ T.leftEnd ν (k + 1) (Fin.snoc β n)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [← T.rightEnd_snoc_eq_leftEnd_succ, PartitionTree.rightEnd]
  exact le_add_of_nonneg_right measureReal_nonneg

private lemma PartitionTree.tendsto_leftEnd_snoc {μ : Measure E} (T : PartitionTree E μ)
    (ν : Measure E) [IsFiniteMeasure ν] (k : ℕ) (β : Fin k → ℕ) :
    Tendsto (fun n : ℕ ↦ T.leftEnd ν (k + 1) (Fin.snoc β n)) atTop
      (𝓝 (T.rightEnd ν k β)) := by
  simp_rw [T.leftEnd_snoc, PartitionTree.rightEnd, ← T.child_iUnion k β]
  exact tendsto_const_nhds.add
    (tendsto_sum_range_measureReal_iUnion ν
      (fun j ↦ T.measurableSet_cell (k + 1) (Fin.snoc β j)) (T.child_disjoint k β))

private lemma PartitionTree.iUnion_child_subInt {μ : Measure E} (T : PartitionTree E μ)
    (ν : Measure E) [IsFiniteMeasure ν] (k : ℕ) (β : Fin k → ℕ) :
    (⋃ j : ℕ, T.subInt ν (k + 1) (Fin.snoc β j)) = T.subInt ν k β := by
  have h0 : T.leftEnd ν (k + 1) (Fin.snoc β 0) = T.leftEnd ν k β := by
    rw [T.leftEnd_snoc, Finset.range_zero, Finset.sum_empty, add_zero]
  simp_rw [PartitionTree.subInt, T.rightEnd_snoc_eq_leftEnd_succ]
  rw [iUnion_Ico_eq_of_monotone_tendsto (T.monotone_leftEnd_snoc ν k β)
    (T.tendsto_leftEnd_snoc ν k β), h0]

private lemma PartitionTree.subInt_subset_init {μ : Measure E} (T : PartitionTree E μ)
    (ν : Measure E) [IsFiniteMeasure ν] (k : ℕ) (α : Fin (k + 1) → ℕ) :
    T.subInt ν (k + 1) α ⊆ T.subInt ν k (Fin.init α) := by
  conv_lhs => rw [← Fin.snoc_init_self α]
  rw [← T.iUnion_child_subInt ν k (Fin.init α)]
  exact subset_iUnion (fun j : ℕ ↦ T.subInt ν (k + 1) (Fin.snoc (Fin.init α) j)) (α (Fin.last k))

private lemma PartitionTree.pairwise_disjoint_subInt {μ : Measure E} (T : PartitionTree E μ)
    (ν : Measure E) [IsFiniteMeasure ν] :
    ∀ k : ℕ, Pairwise (Disjoint on T.subInt ν k)
  | 0 => fun α₁ α₂ hne ↦ (hne (Subsingleton.elim α₁ α₂)).elim
  | k + 1 => by
    intro α₁ α₂ hne
    by_cases hinit : Fin.init α₁ = Fin.init α₂
    · have hlast : α₁ (Fin.last k) ≠ α₂ (Fin.last k) := by
        intro hlast_eq
        apply hne
        rw [← Fin.snoc_init_self α₁, ← Fin.snoc_init_self α₂, hinit, hlast_eq]
      rw [onFun, ← Fin.snoc_init_self α₁, ← Fin.snoc_init_self α₂, hinit]
      have hpair := pairwise_disjoint_Ico_of_monotone (T.monotone_leftEnd_snoc ν k (Fin.init α₂))
      simpa only [onFun, PartitionTree.subInt, T.rightEnd_snoc_eq_leftEnd_succ] using hpair hlast
    · exact (T.pairwise_disjoint_subInt ν k hinit).mono
        (T.subInt_subset_init ν k α₁) (T.subInt_subset_init ν k α₂)

private lemma PartitionTree.iUnion_subInt {μ : Measure E} (T : PartitionTree E μ)
    (ν : Measure E) [IsProbabilityMeasure ν] :
    ∀ k : ℕ, (⋃ α : Fin k → ℕ, T.subInt ν k α) = Ico (0 : ℝ) 1
  | 0 => by
    have h0 (α : Fin 0 → ℕ) : T.subInt ν 0 α = Ico (0 : ℝ) 1 := by
      simp [PartitionTree.subInt, PartitionTree.leftEnd, PartitionTree.rightEnd, T.cell_zero]
    simp_rw [h0]
    exact iUnion_const _
  | k + 1 => by
    refine Subset.antisymm (iUnion_subset fun α ↦ ?_) fun t ht ↦ ?_
    · exact (T.subInt_subset_init ν k α).trans
        ((subset_iUnion (T.subInt ν k) (Fin.init α)).trans (T.iUnion_subInt ν k).subset)
    · obtain ⟨β, hβ⟩ := mem_iUnion.1 ((T.iUnion_subInt ν k).symm ▸ ht)
      obtain ⟨j, hj⟩ := mem_iUnion.1 ((T.iUnion_child_subInt ν k β).symm ▸ hβ)
      exact mem_iUnion.2 ⟨Fin.snoc β j, hj⟩

private lemma PartitionTree.subInt_subset_Ico {μ : Measure E} (T : PartitionTree E μ)
    (ν : Measure E) [IsProbabilityMeasure ν] (k : ℕ) (α : Fin k → ℕ) :
    T.subInt ν k α ⊆ Ico (0 : ℝ) 1 :=
  (subset_iUnion (T.subInt ν k) α).trans (T.iUnion_subInt ν k).subset

private lemma PartitionTree.nonempty_cell_of_mem_subInt {μ : Measure E} (T : PartitionTree E μ)
    (ν : Measure E) {k : ℕ} {α : Fin k → ℕ} {t : ℝ} (ht : t ∈ T.subInt ν k α) :
    (T.cell k α).Nonempty := by
  have hlt : T.leftEnd ν k α < T.rightEnd ν k α := ht.1.trans_lt ht.2
  rw [PartitionTree.rightEnd, lt_add_iff_pos_right] at hlt
  exact nonempty_iff_ne_empty.2 fun hemp ↦ by simp [hemp] at hlt

private lemma PartitionTree.measure_restrict_subInt {μ : Measure E} (T : PartitionTree E μ)
    (ν : Measure E) [IsProbabilityMeasure ν] (k : ℕ) (α : Fin k → ℕ) :
    (volume.restrict (Ico (0 : ℝ) 1)) (T.subInt ν k α) = ν (T.cell k α) := by
  have hsub : T.subInt ν k α ⊆ Ico (0 : ℝ) 1 := T.subInt_subset_Ico ν k α
  rw [PartitionTree.subInt] at hsub ⊢
  rw [Measure.restrict_apply measurableSet_Ico, inter_eq_left.2 hsub, Real.volume_Ico,
    PartitionTree.rightEnd, add_sub_cancel_left, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top ν _)]

private noncomputable def PartitionTree.approxMap {μ : Measure E} (T : PartitionTree E μ)
    (x₀ : E) (ν : Measure E) (k : ℕ) (t : ℝ) : E := by
  classical
  exact if h : ∃ α : Fin k → ℕ, t ∈ T.subInt ν k α then T.repPt x₀ k h.choose else x₀

private lemma PartitionTree.approxMap_of_mem {μ : Measure E} (T : PartitionTree E μ)
    (x₀ : E) (ν : Measure E) [IsFiniteMeasure ν] {k : ℕ} {α : Fin k → ℕ} {t : ℝ}
    (ht : t ∈ T.subInt ν k α) :
    T.approxMap x₀ ν k t = T.repPt x₀ k α := by
  have hex : ∃ α' : Fin k → ℕ, t ∈ T.subInt ν k α' := ⟨α, ht⟩
  unfold PartitionTree.approxMap
  simp only [hex, ↓reduceDIte]
  have heq : hex.choose = α := by
    by_contra hne
    exact Set.disjoint_left.1 (T.pairwise_disjoint_subInt ν k hne) hex.choose_spec ht
  rw [heq]

private lemma PartitionTree.approxMap_of_notMem {μ : Measure E} (T : PartitionTree E μ)
    (x₀ : E) (ν : Measure E) [IsProbabilityMeasure ν] {k : ℕ} {t : ℝ}
    (ht : t ∉ Ico (0 : ℝ) 1) :
    T.approxMap x₀ ν k t = x₀ := by
  have hnot : ¬ ∃ α : Fin k → ℕ, t ∈ T.subInt ν k α := by
    rintro ⟨α, hα⟩
    exact ht (T.subInt_subset_Ico ν k α hα)
  unfold PartitionTree.approxMap
  simp only [hnot, ↓reduceDIte]

private lemma PartitionTree.measurable_approxMap {μ : Measure E} (T : PartitionTree E μ)
    (x₀ : E) (ν : Measure E) [IsProbabilityMeasure ν] (k : ℕ) :
    Measurable (T.approxMap x₀ ν k) := by
  intro s _
  have hpre : T.approxMap x₀ ν k ⁻¹' s =
      ((Ico (0 : ℝ) 1)ᶜ ∩ {t | x₀ ∈ s}) ∪
        ⋃ α : Fin k → ℕ, (T.subInt ν k α ∩ {t | T.repPt x₀ k α ∈ s}) := by
    ext t
    by_cases ht : t ∈ Ico (0 : ℝ) 1
    · obtain ⟨α, hα⟩ := mem_iUnion.1 ((T.iUnion_subInt ν k).symm ▸ ht)
      simp only [mem_preimage, T.approxMap_of_mem x₀ ν hα, mem_union, mem_inter_iff,
        mem_compl_iff, ht, not_true_eq_false, false_and, false_or, mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun hs ↦ ⟨α, hα, hs⟩, ?_⟩
      rintro ⟨α', hα', hs⟩
      have heq : α' = α := by
        by_contra hne
        exact Set.disjoint_left.1 (T.pairwise_disjoint_subInt ν k hne) hα' hα
      rwa [← heq]
    · simp only [mem_preimage, T.approxMap_of_notMem x₀ ν ht, mem_union, mem_inter_iff,
        mem_compl_iff, ht, not_false_eq_true, true_and, mem_iUnion, Set.mem_ofPred_eq]
      refine ⟨fun hs ↦ Or.inl hs, ?_⟩
      rintro (hs | ⟨α, hα, _⟩)
      · exact hs
      · exact False.elim (ht (T.subInt_subset_Ico ν k α hα))
  rw [hpre]
  exact (measurableSet_Ico.compl.inter (.const _)).union
    (MeasurableSet.iUnion fun α ↦ (by rw [PartitionTree.subInt]; exact measurableSet_Ico :
      MeasurableSet (T.subInt ν k α)).inter (.const _))

private lemma PartitionTree.exists_fin_add_mem_subInt {μ : Measure E} (T : PartitionTree E μ)
    (ν : Measure E) [IsFiniteMeasure ν] {t : ℝ} :
    ∀ (d k : ℕ) (α : Fin k → ℕ), t ∈ T.subInt ν k α →
      ∃ β : Fin (k + d) → ℕ, t ∈ T.subInt ν (k + d) β ∧ T.cell (k + d) β ⊆ T.cell k α
  | 0, k, α, ht => ⟨α, ht, Subset.rfl⟩
  | d + 1, k, α, ht => by
    obtain ⟨β, hβ, hsub⟩ := T.exists_fin_add_mem_subInt ν d k α ht
    obtain ⟨j, hj⟩ := mem_iUnion.1 ((T.iUnion_child_subInt ν (k + d) β).symm ▸ hβ)
    refine ⟨Fin.snoc β j, hj, ?_⟩
    exact (T.cell_subset_init (k + d) (Fin.snoc β j)).trans (by rwa [Fin.init_snoc])

private lemma PartitionTree.dist_approxMap_succ_le {μ : Measure E} (T : PartitionTree E μ)
    (x₀ : E) (ν : Measure E) [IsProbabilityMeasure ν] {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    dist (T.approxMap x₀ ν k t) (T.approxMap x₀ ν (k + 1) t) ≤ (1 / 2 : ℝ) ^ k := by
  by_cases ht : t ∈ Ico (0 : ℝ) 1
  · obtain ⟨α, hα⟩ := mem_iUnion.1 ((T.iUnion_subInt ν (k + 1)).symm ▸ ht)
    have hα_init : t ∈ T.subInt ν k (Fin.init α) := T.subInt_subset_init ν k α hα
    rw [T.approxMap_of_mem x₀ ν hα_init, T.approxMap_of_mem x₀ ν hα]
    have hmem₁ : T.repPt x₀ k (Fin.init α) ∈ closure (T.cell k (Fin.init α)) :=
      subset_closure (T.repPt_mem x₀ (T.nonempty_cell_of_mem_subInt ν hα_init))
    have hmem₂ : T.repPt x₀ (k + 1) α ∈ closure (T.cell k (Fin.init α)) :=
      subset_closure
        (T.cell_subset_init k α (T.repPt_mem x₀ (T.nonempty_cell_of_mem_subInt ν hα)))
    exact T.dist_le_of_mem_closure k hk (Fin.init α) _ hmem₁ _ hmem₂
  · rw [T.approxMap_of_notMem x₀ ν ht, T.approxMap_of_notMem x₀ ν ht, dist_self]
    positivity

private lemma PartitionTree.cauchySeq_approxMap {μ : Measure E} (T : PartitionTree E μ)
    (x₀ : E) (ν : Measure E) [IsProbabilityMeasure ν] (t : ℝ) :
    CauchySeq (fun k ↦ T.approxMap x₀ ν k t) := by
  have hshift : CauchySeq (fun m ↦ T.approxMap x₀ ν (m + 1) t) := by
    refine cauchySeq_of_dist_le_of_summable (fun m ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m)
      (fun m ↦ ?_) (summable_geometric_two.mul_left _)
    simpa only [pow_succ'] using T.dist_approxMap_succ_le x₀ ν (Nat.succ_pos m) t
  exact (cauchySeq_shift 1).1 hshift

private noncomputable def PartitionTree.spaceApprox {μ : Measure E} (T : PartitionTree E μ)
    (x₀ : E) (k : ℕ) (x : E) : E :=
  T.repPt x₀ k (mem_iUnion.1 ((T.iUnion_cell k).symm ▸ mem_univ x)).choose

private lemma PartitionTree.spaceApprox_of_mem {μ : Measure E} (T : PartitionTree E μ)
    (x₀ : E) {k : ℕ} {α : Fin k → ℕ} {x : E} (hx : x ∈ T.cell k α) :
    T.spaceApprox x₀ k x = T.repPt x₀ k α := by
  have hex := mem_iUnion.1 ((T.iUnion_cell k).symm ▸ mem_univ x)
  unfold PartitionTree.spaceApprox
  have heq : hex.choose = α := by
    by_contra hne
    exact Set.disjoint_left.1 (T.pairwise_disjoint k hne) hex.choose_spec hx
  rw [heq]

private lemma PartitionTree.measurable_spaceApprox {μ : Measure E} (T : PartitionTree E μ)
    (x₀ : E) (k : ℕ) :
    Measurable (T.spaceApprox x₀ k) := by
  intro s _
  have hpre : T.spaceApprox x₀ k ⁻¹' s =
      ⋃ α : Fin k → ℕ, (T.cell k α ∩ {x | T.repPt x₀ k α ∈ s}) := by
    ext x
    obtain ⟨α, hα⟩ := mem_iUnion.1 ((T.iUnion_cell k).symm ▸ mem_univ x)
    simp only [mem_preimage, T.spaceApprox_of_mem x₀ hα, mem_iUnion, mem_inter_iff,
      Set.mem_ofPred_eq]
    refine ⟨fun hs ↦ ⟨α, hα, hs⟩, ?_⟩
    rintro ⟨α', hα', hs⟩
    have heq : α' = α := by
      by_contra hne
      exact Set.disjoint_left.1 (T.pairwise_disjoint k hne) hα' hα
    rwa [← heq]
  rw [hpre]
  exact MeasurableSet.iUnion fun α ↦ (T.measurableSet_cell k α).inter (.const _)

private lemma PartitionTree.tendsto_spaceApprox {μ : Measure E} (T : PartitionTree E μ)
    (x₀ : E) (x : E) :
    Tendsto (fun k ↦ T.spaceApprox x₀ k x) atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (max m 1)] with k hk
  obtain ⟨α, hα⟩ := mem_iUnion.1 ((T.iUnion_cell k).symm ▸ mem_univ x)
  rw [T.spaceApprox_of_mem x₀ hα]
  have hrep : T.repPt x₀ k α ∈ closure (T.cell k α) :=
    subset_closure (T.repPt_mem x₀ ⟨x, hα⟩)
  have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ m :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (le_of_max_le_left hk)
  exact (T.dist_le_of_mem_closure k (le_of_max_le_right hk) α _ hrep x (subset_closure hα)).trans_lt
    (hpow.trans_lt hm)

private lemma PartitionTree.map_approxMap_eq_map_spaceApprox {μ : Measure E}
    (T : PartitionTree E μ) (x₀ : E) (ν : Measure E) [IsProbabilityMeasure ν] (k : ℕ) :
    (volume.restrict (Ico (0 : ℝ) 1)).map (T.approxMap x₀ ν k) =
      ν.map (T.spaceApprox x₀ k) := by
  classical
  ext s hs
  rw [Measure.map_apply (T.measurable_approxMap x₀ ν k) hs,
    Measure.map_apply (T.measurable_spaceApprox x₀ k) hs]
  set U := volume.restrict (Ico (0 : ℝ) 1)
  have hpre_U : T.approxMap x₀ ν k ⁻¹' s ∩ Ico (0 : ℝ) 1 =
      ⋃ α : Fin k → ℕ, (if T.repPt x₀ k α ∈ s then T.subInt ν k α else ∅) := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨hs_t, ht⟩
      obtain ⟨α, hα⟩ := mem_iUnion.1 ((T.iUnion_subInt ν k).symm ▸ ht)
      rw [T.approxMap_of_mem x₀ ν hα] at hs_t
      exact ⟨α, by simp [hs_t, hα]⟩
    · rintro ⟨α, hα⟩
      by_cases hrep : T.repPt x₀ k α ∈ s
      · simp only [hrep, ↓reduceIte] at hα
        rw [T.approxMap_of_mem x₀ ν hα]
        exact ⟨hrep, T.subInt_subset_Ico ν k α hα⟩
      · simp [hrep] at hα
  have hpre_ν : T.spaceApprox x₀ k ⁻¹' s =
      ⋃ α : Fin k → ℕ, (if T.repPt x₀ k α ∈ s then T.cell k α else ∅) := by
    ext x
    obtain ⟨α, hα⟩ := mem_iUnion.1 ((T.iUnion_cell k).symm ▸ mem_univ x)
    simp only [mem_preimage, T.spaceApprox_of_mem x₀ hα, mem_iUnion]
    refine ⟨fun hs_x ↦ ⟨α, by simp [hs_x, hα]⟩, ?_⟩
    rintro ⟨α', hα'⟩
    by_cases hrep : T.repPt x₀ k α' ∈ s
    · simp only [hrep, ↓reduceIte] at hα'
      have heq : α' = α := by
        by_contra hne
        exact Set.disjoint_left.1 (T.pairwise_disjoint k hne) hα' hα
      rwa [← heq]
    · simp [hrep] at hα'
  have hU_eq : U (T.approxMap x₀ ν k ⁻¹' s) = U (T.approxMap x₀ ν k ⁻¹' s ∩ Ico (0 : ℝ) 1) := by
    rw [Measure.restrict_apply ((T.measurable_approxMap x₀ ν k) hs),
      Measure.restrict_apply (((T.measurable_approxMap x₀ ν k) hs).inter measurableSet_Ico),
      inter_assoc, inter_self]
  have hd_U : Pairwise (Disjoint on
      fun α : Fin k → ℕ ↦ if T.repPt x₀ k α ∈ s then T.subInt ν k α else ∅) := by
    intro α₁ α₂ hne
    refine (T.pairwise_disjoint_subInt ν k hne).mono ?_ ?_ <;>
      (dsimp only; split_ifs <;> [exact Subset.rfl; exact empty_subset _])
  have hm_U (α : Fin k → ℕ) :
      MeasurableSet (if T.repPt x₀ k α ∈ s then T.subInt ν k α else ∅) := by
    split_ifs
    · rw [PartitionTree.subInt]; exact measurableSet_Ico
    · exact .empty
  have hd_ν : Pairwise (Disjoint on
      fun α : Fin k → ℕ ↦ if T.repPt x₀ k α ∈ s then T.cell k α else ∅) := by
    intro α₁ α₂ hne
    refine (T.pairwise_disjoint k hne).mono ?_ ?_ <;>
      (dsimp only; split_ifs <;> [exact Subset.rfl; exact empty_subset _])
  have hm_ν (α : Fin k → ℕ) :
      MeasurableSet (if T.repPt x₀ k α ∈ s then T.cell k α else ∅) := by
    split_ifs
    · exact T.measurableSet_cell k α
    · exact .empty
  rw [hU_eq, hpre_U, hpre_ν, measure_iUnion hd_U hm_U, measure_iUnion hd_ν hm_ν]
  refine tsum_congr fun α ↦ ?_
  by_cases hrep : T.repPt x₀ k α ∈ s
  · simp only [hrep, ↓reduceIte]
    exact T.measure_restrict_subInt ν k α
  · simp [hrep]

private noncomputable def PartitionTree.endpointSet {μ : Measure E}
    (T : PartitionTree E μ) : Set ℝ :=
  ⋃ (k : ℕ) (α : Fin k → ℕ), ({T.leftEnd μ k α, T.rightEnd μ k α} : Set ℝ)

private lemma PartitionTree.countable_endpointSet {μ : Measure E} (T : PartitionTree E μ) :
    T.endpointSet.Countable :=
  Set.countable_iUnion fun _ ↦
    Set.countable_iUnion fun _ ↦ (Set.countable_singleton _).insert _

end BasicTree

section BorelTree

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

private lemma PartitionTree.continuousAt_measureReal_cell (μ : ProbabilityMeasure E)
    (T : PartitionTree E (μ : Measure E)) (k : ℕ) (α : Fin k → ℕ) :
    ContinuousAt (fun ν : ProbabilityMeasure E ↦ (ν : Measure E).real (T.cell k α)) μ := by
  have hm := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (tendsto_id : Tendsto id (𝓝 μ) (𝓝 μ)) (T.null_frontier k α)
  exact (ENNReal.tendsto_toReal (measure_ne_top (μ : Measure E) (T.cell k α))).comp hm

private lemma PartitionTree.continuousAt_leftEnd (μ : ProbabilityMeasure E)
    (T : PartitionTree E (μ : Measure E)) :
    ∀ (k : ℕ) (α : Fin k → ℕ),
      ContinuousAt (fun ν : ProbabilityMeasure E ↦ T.leftEnd (ν : Measure E) k α) μ
  | 0, _ => continuousAt_const
  | k + 1, α => by
    refine (T.continuousAt_leftEnd μ k (Fin.init α)).add ?_
    have hsum : ∀ n : ℕ, ContinuousAt (fun ν : ProbabilityMeasure E ↦
        ∑ j ∈ Finset.range n,
          (ν : Measure E).real (T.cell (k + 1) (Fin.snoc (Fin.init α) j))) μ := by
      intro n
      induction n with
      | zero => simpa only [Finset.range_zero, Finset.sum_empty] using continuousAt_const
      | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (T.continuousAt_measureReal_cell μ (k + 1) (Fin.snoc (Fin.init α) n))
    exact hsum (α (Fin.last k))

private lemma PartitionTree.continuousAt_rightEnd (μ : ProbabilityMeasure E)
    (T : PartitionTree E (μ : Measure E)) (k : ℕ) (α : Fin k → ℕ) :
    ContinuousAt (fun ν : ProbabilityMeasure E ↦ T.rightEnd (ν : Measure E) k α) μ :=
  (T.continuousAt_leftEnd μ k α).add (T.continuousAt_measureReal_cell μ k α)

end BorelTree

section CompleteOnly

variable {E : Type*} [MetricSpace E] [CompleteSpace E] [MeasurableSpace E]

private noncomputable def PartitionTree.skorokhodMap {μ : Measure E} (T : PartitionTree E μ)
    (x₀ : E) (ν : Measure E) (t : ℝ) : E := by
  classical
  exact if h : ∃ y : E, Tendsto (fun k ↦ T.approxMap x₀ ν k t) atTop (𝓝 y) then h.choose else x₀

private lemma PartitionTree.tendsto_approxMap {μ : Measure E} (T : PartitionTree E μ)
    (x₀ : E) (ν : Measure E) [IsProbabilityMeasure ν] (t : ℝ) :
    Tendsto (fun k ↦ T.approxMap x₀ ν k t) atTop (𝓝 (T.skorokhodMap x₀ ν t)) := by
  have hex : ∃ y : E, Tendsto (fun k ↦ T.approxMap x₀ ν k t) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (T.cauchySeq_approxMap x₀ ν t)
  unfold PartitionTree.skorokhodMap
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

private lemma PartitionTree.skorokhodMap_mem_closure {μ : Measure E} (T : PartitionTree E μ)
    (x₀ : E) (ν : Measure E) [IsProbabilityMeasure ν] {k : ℕ} {α : Fin k → ℕ} {t : ℝ}
    (ht : t ∈ T.subInt ν k α) :
    T.skorokhodMap x₀ ν t ∈ closure (T.cell k α) := by
  have h_subseq : Tendsto (fun d ↦ T.approxMap x₀ ν (d + k) t) atTop
      (𝓝 (T.skorokhodMap x₀ ν t)) :=
    (tendsto_add_atTop_iff_nat k).2 (T.tendsto_approxMap x₀ ν t)
  refine isClosed_closure.mem_of_tendsto h_subseq (Eventually.of_forall fun d ↦ ?_)
  obtain ⟨β, hβ, hsub⟩ := T.exists_fin_add_mem_subInt ν d k α ht
  rw [Nat.add_comm d k, T.approxMap_of_mem x₀ ν hβ]
  exact subset_closure (hsub (T.repPt_mem x₀ (T.nonempty_cell_of_mem_subInt ν hβ)))

end CompleteOnly

section CompleteTree

variable {E : Type*} [MetricSpace E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

private lemma PartitionTree.measurable_skorokhodMap {μ : Measure E} (T : PartitionTree E μ)
    (x₀ : E) (ν : Measure E) [IsProbabilityMeasure ν] :
    Measurable (T.skorokhodMap x₀ ν) :=
  measurable_of_tendsto_metrizable (fun k ↦ T.measurable_approxMap x₀ ν k)
    (tendsto_pi_nhds.2 (T.tendsto_approxMap x₀ ν))

private lemma PartitionTree.map_skorokhodMap {μ : Measure E} (T : PartitionTree E μ)
    (x₀ : E) (ν : Measure E) [IsProbabilityMeasure ν] :
    (volume.restrict (Ico (0 : ℝ) 1)).map (T.skorokhodMap x₀ ν) = ν := by
  set U := volume.restrict (Ico (0 : ℝ) 1)
  have hU : IsProbabilityMeasure U := ⟨by simp [U]⟩
  have : IsProbabilityMeasure (U.map (T.skorokhodMap x₀ ν)) :=
    (Measure.isProbabilityMeasure_map_iff (T.measurable_skorokhodMap x₀ ν).aemeasurable).2 hU
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f : E →ᵇ ℝ ↦ ?_
  have hint_lhs : Tendsto (fun k ↦ ∫ t, f (T.approxMap x₀ ν k t) ∂U) atTop
      (𝓝 (∫ x, f x ∂(U.map (T.skorokhodMap x₀ ν)))) := by
    rw [integral_map (T.measurable_skorokhodMap x₀ ν).aemeasurable
      f.continuous.aestronglyMeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun k ↦ (f.continuous.measurable.comp
        (T.measurable_approxMap x₀ ν k)).aestronglyMeasurable)
      (integrable_const ‖f‖)
      (fun _ ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
      (Eventually.of_forall fun t ↦ (f.continuous.tendsto _).comp (T.tendsto_approxMap x₀ ν t))
  have hint_rhs : Tendsto (fun k ↦ ∫ x, f (T.spaceApprox x₀ k x) ∂ν) atTop
      (𝓝 (∫ x, f x ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun k ↦ (f.continuous.measurable.comp (T.measurable_spaceApprox x₀ k)).aestronglyMeasurable)
      (integrable_const ‖f‖)
      (fun _ ↦ Eventually.of_forall fun _ ↦ f.norm_coe_le_norm _)
      (Eventually.of_forall fun x ↦ (f.continuous.tendsto x).comp (T.tendsto_spaceApprox x₀ x))
  have heq_k (k : ℕ) :
      ∫ t, f (T.approxMap x₀ ν k t) ∂U = ∫ x, f (T.spaceApprox x₀ k x) ∂ν := by
    rw [← integral_map (T.measurable_approxMap x₀ ν k).aemeasurable
      f.continuous.aestronglyMeasurable,
      ← integral_map (T.measurable_spaceApprox x₀ k).aemeasurable
      f.continuous.aestronglyMeasurable,
      T.map_approxMap_eq_map_spaceApprox x₀ ν k]
  exact tendsto_nhds_unique hint_lhs (by simpa only [heq_k] using hint_rhs)

private lemma PartitionTree.continuousAt_skorokhodMap (μ : ProbabilityMeasure E)
    (T : PartitionTree E (μ : Measure E)) (x₀ : E) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) 1) (htN : t ∉ T.endpointSet) :
    ContinuousAt (fun ν : ProbabilityMeasure E ↦ T.skorokhodMap x₀ (ν : Measure E) t) μ := by
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  set k := m + 1
  have hk1 : 1 ≤ k := Nat.succ_pos m
  have hpow : (1 / 2 : ℝ) ^ k < ε :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ m)).trans_lt hm
  obtain ⟨α, hα⟩ := mem_iUnion.1 ((T.iUnion_subInt (μ : Measure E) k).symm ▸ ht)
  have hne_left : t ≠ T.leftEnd (μ : Measure E) k α := fun heq ↦
    htN (mem_iUnion₂.2 ⟨k, α, by simp [heq]⟩)
  have hlt_left : T.leftEnd (μ : Measure E) k α < t := lt_of_le_of_ne hα.1 hne_left.symm
  have hlt_right : t < T.rightEnd (μ : Measure E) k α := hα.2
  have h_ev₁ := (T.continuousAt_leftEnd μ k α).eventually (gt_mem_nhds hlt_left)
  have h_ev₂ := (T.continuousAt_rightEnd μ k α).eventually (lt_mem_nhds hlt_right)
  filter_upwards [h_ev₁, h_ev₂] with ν hν₁ hν₂
  have ht_ν : t ∈ T.subInt (ν : Measure E) k α := ⟨hν₁.le, hν₂⟩
  have hmem_ν := T.skorokhodMap_mem_closure x₀ (ν : Measure E) ht_ν
  have hmem_μ := T.skorokhodMap_mem_closure x₀ (μ : Measure E) hα
  exact (T.dist_le_of_mem_closure k hk1 α _ hmem_ν _ hmem_μ).trans_lt hpow

end CompleteTree

end PolishSkorokhodConstruction

/-! ### General Polish-space Skorokhod representation theorems -/

namespace MeasureTheory.ProbabilityMeasure

/-- **Skorokhod's representation theorem for probability measures on a Polish space.** Given a
family `μs` of Borel probability measures on a Polish space `E` converging weakly to `μ` along any
filter `l`, there exist measurable maps `Y i : ℝ → E` and `Y₀ : ℝ → E` pushing
`volume.restrict (Ico 0 1)` forward to `μs i` and `μ` and converging
`volume.restrict (Ico 0 1)`-almost everywhere along `l`. -/
theorem exists_measurable_ae_tendsto_of_tendsto
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (hμs : Tendsto μs l (𝓝 μ)) :
    ∃ (Y : ι → ℝ → E) (Y₀ : ℝ → E),
      (∀ i, Measurable (Y i)) ∧ Measurable Y₀ ∧
      (∀ i, (volume.restrict (Ico (0 : ℝ) 1)).map (Y i) = (μs i : Measure E)) ∧
      (volume.restrict (Ico (0 : ℝ) 1)).map Y₀ = (μ : Measure E) ∧
      ∀ᵐ t ∂volume.restrict (Ico (0 : ℝ) 1), Tendsto (fun i ↦ Y i t) l (𝓝 (Y₀ t)) := by
  let _ : TopologicalSpace.UpgradedIsCompletelyMetrizableSpace E :=
    TopologicalSpace.upgradeIsCompletelyMetrizable E
  have hne : Nonempty E := nonempty_of_isProbabilityMeasure (μ : Measure E)
  let x₀ : E := hne.some
  obtain ⟨cell, h0, hcd, hcu, hm, hd, hu, hf, hdiam⟩ :=
    (μ : Measure E).exists_null_frontier_partition_tree
  let T : PartitionTree E (μ : Measure E) := ⟨cell, h0, hcd, hcu, hm, hd, hu, hf, hdiam⟩
  refine ⟨fun i ↦ T.skorokhodMap x₀ (μs i : Measure E), T.skorokhodMap x₀ (μ : Measure E),
    fun i ↦ T.measurable_skorokhodMap x₀ (μs i : Measure E),
    T.measurable_skorokhodMap x₀ (μ : Measure E),
    fun i ↦ T.map_skorokhodMap x₀ (μs i : Measure E),
    T.map_skorokhodMap x₀ (μ : Measure E), ?_⟩
  refine (ae_restrict_iff' measurableSet_Ico).2 ?_
  filter_upwards [T.countable_endpointSet.ae_notMem volume] with t htN ht
  exact (T.continuousAt_skorokhodMap μ x₀ ht htN).tendsto.comp hμs

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory

/-- **Skorokhod's representation theorem for random elements in a Polish space.** If a family `X` of
random elements in a Polish Borel space `E` converges in distribution along `l` to `Z`, there exist
a probability space `(Ω₀, mΩ₀, P)` and measurable random elements `Y i : Ω₀ → E` and `Y₀ : Ω₀ → E`
with `IdentDistrib (Y i) (X i) P (μ i)` and `IdentDistrib Y₀ Z P μ'` such that `Y i ω → Y₀ ω`
almost surely along `l`. -/
theorem TendstoInDistribution.exists_identDistrib_ae_tendsto
    {E : Type*} [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    {ι Ω' : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {μ : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ i)]
    {m' : MeasurableSpace Ω'} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : (i : ι) → Ω i → E} {Z : Ω' → E} {l : Filter ι}
    (h : TendstoInDistribution X l Z μ μ') :
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P : Measure Ω₀) (_ : IsProbabilityMeasure P)
      (Y : ι → Ω₀ → E) (Y₀ : Ω₀ → E),
      (∀ i, Measurable (Y i)) ∧ Measurable Y₀ ∧
      (∀ i, IdentDistrib (Y i) (X i) P (μ i)) ∧
      IdentDistrib Y₀ Z P μ' ∧
      ∀ᵐ ω ∂P, Tendsto (fun i ↦ Y i ω) l (𝓝 (Y₀ ω)) := by
  obtain ⟨Y, Y₀, hYm, hY₀m, hYmap, hY₀map, hae⟩ :=
    ProbabilityMeasure.exists_measurable_ae_tendsto_of_tendsto h.tendsto
  have hP : IsProbabilityMeasure (volume.restrict (Ico (0 : ℝ) 1)) := ⟨by simp⟩
  exact ⟨ℝ, inferInstance, volume.restrict (Ico (0 : ℝ) 1), hP, Y, Y₀, hYm, hY₀m,
    fun i ↦ ⟨(hYm i).aemeasurable, h.forall_aemeasurable i, hYmap i⟩,
    ⟨hY₀m.aemeasurable, h.aemeasurable_limit, hY₀map⟩, hae⟩

end MeasureTheory

/-! ### Counterexamples and sharpness of hypotheses -/

namespace ProbabilityTheory

private lemma eq_of_tendsto_even_odd {α : Type*} [TopologicalSpace α] [T2Space α]
    {u : ℕ → α} {a b c : α} (hu : Tendsto u atTop (𝓝 c))
    (heven : ∀ k, u (2 * k) = a) (hodd : ∀ k, u (2 * k + 1) = b) : a = b := by
  have h1 : Tendsto (fun _ : ℕ ↦ a) atTop (𝓝 c) :=
    (hu.comp (tendsto_atTop_mono (fun k : ℕ ↦ Nat.le_mul_of_pos_left k two_pos) tendsto_id)).congr
      heven
  have h2 : Tendsto (fun _ : ℕ ↦ b) atTop (𝓝 c) :=
    (hu.comp (tendsto_atTop_mono
      (fun k : ℕ ↦ (Nat.le_mul_of_pos_left k two_pos).trans (Nat.le_succ _))
      tendsto_id)).congr hodd
  exact (tendsto_nhds_unique tendsto_const_nhds h1).trans
    (tendsto_nhds_unique h2 tendsto_const_nhds)

/-- **Necessity of changing the probability space in Skorokhod's theorem (explicit alternating
Rademacher counterexample).** For `P₀ = volume.restrict (Ioo 0 1)` on `ℝ`,
`X₀ ω = if ω < 1 / 2 then 1 else -1`, and `X n ω = if Even n then X₀ ω else -X₀ ω`, the random
variables `X n` and `X₀` are Borel measurable, `X` converges in distribution to `X₀` under `P₀` and
admits an almost-surely convergent Skorokhod coupling on a probability space `(Ω', mΩ', P')`, yet
`X n ω` diverges at every `ω ∈ ℝ` and fails to converge `P₀`-almost surely to any random variable
`Z : ℝ → ℝ`. -/
theorem tendstoInDistribution_altRademacher_not_ae_tendsto_and_skorokhod
    (P₀ : Measure ℝ) [IsProbabilityMeasure P₀]
    (hP₀ : P₀ = volume.restrict (Ioo (0 : ℝ) 1))
    (X₀ : ℝ → ℝ) (hX₀ : ∀ ω, X₀ ω = if ω < 1 / 2 then 1 else -1)
    (X : ℕ → ℝ → ℝ) (hX : ∀ n ω, X n ω = if Even n then X₀ ω else -X₀ ω) :
    (∀ n, Measurable (X n)) ∧ Measurable X₀ ∧
      TendstoInDistribution X atTop X₀ (fun _ ↦ P₀) P₀ ∧
      (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
        (Y : ℕ → Ω' → ℝ) (Y₀ : Ω' → ℝ),
        (∀ n, Measurable (Y n)) ∧ Measurable Y₀ ∧
        (∀ n, IdentDistrib (Y n) (X n) P' P₀) ∧
        IdentDistrib Y₀ X₀ P' P₀ ∧
        ∀ᵐ ω ∂P', Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω))) ∧
      (∀ ω : ℝ, ¬ ∃ L : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 L)) ∧
      ¬ ∃ Z : ℝ → ℝ, ∀ᵐ ω ∂P₀, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω)) := by
  have hX₀_eq : X₀ = fun ω : ℝ ↦ if ω < 1 / 2 then (1 : ℝ) else -1 := funext hX₀
  have hX₀_meas : Measurable X₀ := by
    rw [hX₀_eq]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const
  have hX_meas (n : ℕ) : Measurable (X n) := by
    by_cases hn : Even n
    · exact (show X n = X₀ from funext fun ω ↦ by simp [hX n ω, hn]) ▸ hX₀_meas
    · exact (show X n = -X₀ from funext fun ω ↦ by simp [hX n ω, hn]) ▸ hX₀_meas.neg
  have hrefl_map : P₀.map (fun ω : ℝ ↦ 1 - ω) = P₀ := by
    ext s hs
    have hm : Measurable (fun ω : ℝ ↦ 1 - ω) := measurable_const.sub measurable_id
    rw [hP₀, Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
    have hset : ((fun ω : ℝ ↦ 1 - ω) ⁻¹' s) ∩ Ioo (0 : ℝ) 1 =
        (fun ω : ℝ ↦ 1 - ω) ⁻¹' (s ∩ Ioo (0 : ℝ) 1) := by
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_Ioo]
      exact ⟨fun ⟨hs, h0, h1⟩ ↦ ⟨hs, by linarith, by linarith⟩,
        fun ⟨hs, h0, h1⟩ ↦ ⟨hs, by linarith, by linarith⟩⟩
    rw [hset]
    exact (Measure.measurePreserving_sub_left volume (1 : ℝ)).measure_preimage
      (hs.inter measurableSet_Ioo).nullMeasurableSet
  have hident (n : ℕ) : IdentDistrib (X 0) (X n) P₀ P₀ := by
    have hX0 : X 0 = X₀ := funext fun ω ↦ by simp [hX 0 ω]
    by_cases hn : Even n
    · rw [hX0, show X n = X₀ from funext fun ω ↦ by simp [hX n ω, hn]]
      exact IdentDistrib.refl hX₀_meas.aemeasurable
    · refine ⟨(hX_meas 0).aemeasurable, (hX_meas n).aemeasurable, ?_⟩
      have hae : X n =ᵐ[P₀] (X₀ ∘ fun ω : ℝ ↦ 1 - ω) := by
        rw [hP₀]
        refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
        filter_upwards [(Set.countable_singleton (1 / 2 : ℝ)).ae_notMem volume] with ω hne _
        have hne' : ω ≠ 1 / 2 := hne
        simp only [Function.comp_apply, hX n ω, hn, ↓reduceIte, hX₀ ω, hX₀ (1 - ω)]
        split_ifs
        · linarith
        · norm_num
        · norm_num
        · exfalso; apply hne'; linarith
      have hm_sub : Measurable (fun ω : ℝ ↦ 1 - ω) := measurable_const.sub measurable_id
      rw [hX0, Measure.map_congr hae, ← Measure.map_map hX₀_meas hm_sub, hrefl_map]
  have hX0 : X 0 = X₀ := funext fun ω ↦ by simp [hX 0 ω]
  have htdist : TendstoInDistribution X atTop X₀ (fun _ ↦ P₀) P₀ :=
    tendstoInDistribution_of_identDistrib 0 hident
      (by rw [hX0]; exact IdentDistrib.refl hX₀_meas.aemeasurable)
  have hdiv (ω : ℝ) : ¬ ∃ L : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 L) := by
    rintro ⟨L, hL⟩
    have heq : X₀ ω = -X₀ ω :=
      eq_of_tendsto_even_odd hL (fun k ↦ by simp [hX (2 * k) ω]) fun k ↦ by
        have hnot : ¬ Even (2 * k + 1) := by simp
        simp [hX (2 * k + 1) ω, hnot]
    rw [hX₀ ω] at heq
    split_ifs at heq <;> norm_num at heq
  have hnot_ae : ¬ ∃ Z : ℝ → ℝ, ∀ᵐ ω ∂P₀, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω)) := by
    rintro ⟨Z, hae⟩
    obtain ⟨ω, hω⟩ := hae.exists
    exact hdiv ω ⟨Z ω, hω⟩
  exact ⟨hX_meas, hX₀_meas, htdist, htdist.exists_identDistrib_ae_tendsto, hdiv, hnot_ae⟩

/-- **Necessity of changing the probability space in Skorokhod's theorem.** On
`(ℝ, volume.restrict (Ioo 0 1))`, the explicit alternating Rademacher sequence
`X n ω = if Even n then X₀ ω else -X₀ ω` with `X₀ ω = if ω < 1 / 2 then 1 else -1` converges in
distribution to `X₀` and admits an almost-surely convergent Skorokhod coupling, yet diverges at
every `ω ∈ ℝ` and fails to converge almost surely to any random variable on the original space. -/
theorem exists_tendstoInDistribution_not_ae_tendsto_and_skorokhod :
    ∃ (P₀ : Measure ℝ) (_ : IsProbabilityMeasure P₀) (X : ℕ → ℝ → ℝ) (X₀ : ℝ → ℝ),
      P₀ = volume.restrict (Ioo (0 : ℝ) 1) ∧
      (∀ ω, X₀ ω = if ω < 1 / 2 then 1 else -1) ∧
      (∀ n ω, X n ω = if Even n then X₀ ω else -X₀ ω) ∧
      (∀ n, Measurable (X n)) ∧ Measurable X₀ ∧
      TendstoInDistribution X atTop X₀ (fun _ ↦ P₀) P₀ ∧
      (∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
        (Y : ℕ → Ω' → ℝ) (Y₀ : Ω' → ℝ),
        (∀ n, Measurable (Y n)) ∧ Measurable Y₀ ∧
        (∀ n, IdentDistrib (Y n) (X n) P' P₀) ∧
        IdentDistrib Y₀ X₀ P' P₀ ∧
        ∀ᵐ ω ∂P', Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω))) ∧
      (∀ ω : ℝ, ¬ ∃ L : ℝ, Tendsto (fun n ↦ X n ω) atTop (𝓝 L)) ∧
      ¬ ∃ Z : ℝ → ℝ, ∀ᵐ ω ∂P₀, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Z ω)) := by
  let P₀ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hP₀ : IsProbabilityMeasure P₀ := ⟨by simp [P₀]⟩
  let X₀ : ℝ → ℝ := fun ω ↦ if ω < 1 / 2 then 1 else -1
  let X : ℕ → ℝ → ℝ := fun n ω ↦ if Even n then X₀ ω else -X₀ ω
  obtain ⟨hXm, hX₀m, htdist, hskor, hdiv, hnot_ae⟩ :=
    tendstoInDistribution_altRademacher_not_ae_tendsto_and_skorokhod P₀ rfl
      X₀ (fun _ ↦ rfl) X (fun _ _ ↦ rfl)
  exact ⟨P₀, hP₀, X, X₀, rfl, fun _ ↦ rfl, fun _ _ ↦ rfl,
    hXm, hX₀m, htdist, hskor, hdiv, hnot_ae⟩

/-- **Necessity of weak convergence in Skorokhod's theorem.** For the alternating sequence of Dirac
probability measures `μs n = if Even n then δ₀ else δ₁` on `ℝ`, `μs` does not converge weakly and
there exist no probability space `(Ω', mΩ', P')` and measurable random variables `Y : ℕ → Ω' → ℝ`
and `Y₀ : Ω' → ℝ` with laws `P'.map (Y n) = μs n` converging almost surely. -/
theorem not_exists_ae_tendsto_coupling_of_alternating_dirac.{u}
    (μs : ℕ → ProbabilityMeasure ℝ)
    (hμs : ∀ n, (μs n : Measure ℝ) = if Even n then Measure.dirac 0 else Measure.dirac 1) :
    (¬ ∃ μ : ProbabilityMeasure ℝ, Tendsto μs atTop (𝓝 μ)) ∧
    ¬ ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (Y : ℕ → Ω' → ℝ) (Y₀ : Ω' → ℝ),
      (∀ n, Measurable (Y n)) ∧ Measurable Y₀ ∧
      (∀ n, P'.map (Y n) = (μs n : Measure ℝ)) ∧
      ∀ᵐ ω ∂P', Tendsto (fun n ↦ Y n ω) atTop (𝓝 (Y₀ ω)) := by
  have hnot_weak : ¬ ∃ μ : ProbabilityMeasure ℝ, Tendsto μs atTop (𝓝 μ) := by
    rintro ⟨μ, hμ⟩
    let δ₀ : ProbabilityMeasure ℝ := (Measure.dirac 0).toProbabilityMeasure
    let δ₁ : ProbabilityMeasure ℝ := (Measure.dirac 1).toProbabilityMeasure
    have heq : δ₀ = δ₁ :=
      eq_of_tendsto_even_odd (α := ProbabilityMeasure ℝ) hμ
        (fun k ↦ ProbabilityMeasure.toMeasure_injective (by simp [δ₀, hμs (2 * k)]))
        (fun k ↦ ProbabilityMeasure.toMeasure_injective (by
          have hnot : ¬ Even (2 * k + 1) := by simp
          simp [δ₁, hμs (2 * k + 1), hnot]))
    have hm : (Measure.dirac (0 : ℝ)) {(0 : ℝ)} = (Measure.dirac (1 : ℝ)) {(0 : ℝ)} :=
      congrArg (fun ν : ProbabilityMeasure ℝ ↦ (ν : Measure ℝ) {(0 : ℝ)}) heq
    simp at hm
  refine ⟨hnot_weak, ?_⟩
  rintro ⟨Ω', _, P', hP', Y, Y₀, hYm, hY₀m, hmap, hae⟩
  have htdist : TendstoInDistribution Y atTop Y₀ (fun _ ↦ P') P' :=
    tendstoInDistribution_of_ae_tendsto (fun n ↦ (hYm n).aemeasurable) hY₀m.aemeasurable hae
  apply hnot_weak
  refine ⟨⟨P'.map Y₀, (Measure.isProbabilityMeasure_map_iff hY₀m.aemeasurable).2 hP'⟩, ?_⟩
  exact htdist.tendsto.congr (fun n ↦ ProbabilityMeasure.toMeasure_injective (by simp [hmap n]))

end ProbabilityTheory
