module

public import PaperLib.Topology.MetricSpace.CompatibleMetric.Defs
public import PaperLib.Topology.Dimension.InductiveDimension

import PaperLib.Topology.Dimension.ZeroDimensional
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences

/-!
# Proper Compatible Metrics, Openness of the Proper Locus, and Distance Embeddings

This module develops proper compatible metrics on `PaperLib.TopologicalSpace.CompatibleMetric`:

- `PaperLib.TopologicalSpace.CompatibleMetric.exists_isProper`: every locally compact,
  $\sigma$-compact metrizable space admits a proper compatible metric (`d₀ x y + |f x - f y|` for
  a continuous coercive exhaustion sum `f : X → ℝ` built from a `CompactExhaustion X`).
- `PaperLib.TopologicalSpace.CompatibleMetric.isOpen_properSet`: the set `properSet X` of proper
  compatible metrics is open in `(CompatibleMetric X, supEDist)`.
- `PaperLib.TopologicalSpace.CompatibleMetric.isEmbedding_dist_of_isProper_isStronglyRigid` (and
  closed-embedding and `Set.Ici 0` variants): for a proper strongly rigid compatible metric `d` and
  basepoint `ξ`, the distance map `x ↦ d x ξ` is a closed topological embedding into `ℝ` and into
  `Set.Ici 0`.
- Sharpness counterexample on `ℝ → Bool`: `ℝ → Bool` is compact, $\sigma$-compact, locally
  compact, Hausdorff, and ultranormal, yet not first-countable and therefore not metrizable,
  admitting no compatible metrics.

## Main declarations

- `PaperLib.TopologicalSpace.CompatibleMetric.exists_isProper`: existence of proper compatible
  metrics on locally compact, $\sigma$-compact metrizable spaces.
- `PaperLib.TopologicalSpace.CompatibleMetric.isOpen_properSet`: openness of `properSet X`.
- `PaperLib.TopologicalSpace.CompatibleMetric.isClosedEmbedding_dist_of_isProper_isStronglyRigid`,
  `PaperLib.TopologicalSpace.CompatibleMetric.isEmbedding_dist_of_isProper_isStronglyRigid`,
`PaperLib.TopologicalSpace.CompatibleMetric.isClosedEmbedding_dist_Ici_of_isProper_isStronglyRigid`,
  `PaperLib.TopologicalSpace.CompatibleMetric.isEmbedding_dist_Ici_of_isProper_isStronglyRigid`:
  distance-from-a-point closed topological embeddings for proper strongly rigid metrics.
- `PaperLib.TopologicalSpace.CompatibleMetric.compactSpace_real_to_bool`,
  `PaperLib.TopologicalSpace.CompatibleMetric.sigmaCompactSpace_real_to_bool`,
  `PaperLib.TopologicalSpace.CompatibleMetric.locallyCompactSpace_real_to_bool`,
  `PaperLib.TopologicalSpace.CompatibleMetric.t2Space_real_to_bool`,
  `PaperLib.TopologicalSpace.CompatibleMetric.ultranormalSpace_real_to_bool`,
  `PaperLib.TopologicalSpace.CompatibleMetric.not_firstCountableTopology_real_to_bool`,
  `PaperLib.TopologicalSpace.CompatibleMetric.not_metrizableSpace_real_to_bool`,
  `PaperLib.TopologicalSpace.CompatibleMetric.isEmpty_compatibleMetric_real_to_bool`:
  sharpness counterexample on `ℝ → Bool`.
-/

public section

open Filter Set Topology
open scoped ENNReal

namespace PaperLib.TopologicalSpace.CompatibleMetric

open _root_.TopologicalSpace (MetrizableSpace)

section ProperExistenceAndOpenness

private lemma isClosed_le_compat {X : Type*} [TopologicalSpace X] (d : CompatibleMetric X)
    (x : X) (r : ℝ) :
    IsClosed {y : X | d x y ≤ r} := by
  let _ : MetricSpace X := d.toMetricSpace
  convert _root_.Metric.isClosed_closedBall (x := x) (ε := r) using 1
  ext y
  simp only [mem_ofPred_eq, _root_.Metric.mem_closedBall, d.toMetricSpace_dist, d.dist_comm]

/-- Every locally compact, $\sigma$-compact metrizable space admits a proper compatible metric. -/
theorem exists_isProper (X : Type*) [TopologicalSpace X]
    [SigmaCompactSpace X] [LocallyCompactSpace X] [MetrizableSpace X] :
    ∃ d : CompatibleMetric X, d.IsProper := by
  obtain ⟨d₀⟩ := (nonempty_iff_metrizableSpace (X := X)).mpr inferInstance
  by_cases hcomp : CompactSpace X
  · refine ⟨d₀, ?_⟩
    rw [isProper_iff]
    intro x r
    exact isCompact_univ.of_isClosed_subset (isClosed_le_compat d₀ x r) (subset_univ _)
  · have hne : Nonempty X := by
      by_contra hempty
      have _ : IsEmpty X := not_nonempty_iff.mp hempty
      exact hcomp inferInstance
    obtain ⟨x₀⟩ := hne
    let K₀ : CompactExhaustion X := CompactExhaustion.choice X
    let m₀ : ℕ := K₀.find x₀
    let K : ℕ → Set X := fun n ↦ K₀ (m₀ + n)
    have hKc : ∀ n, IsCompact (K n) := fun n ↦ K₀.isCompact (m₀ + n)
    have hKne : ∀ n, (K n).Nonempty := fun n ↦
      ⟨x₀, K₀.subset (Nat.le_add_right m₀ n) (K₀.mem_find x₀)⟩
    have hKint : ∀ n, K n ⊆ interior (K (n + 1)) := fun n ↦ by
      have heq : m₀ + (n + 1) = (m₀ + n) + 1 := by omega
      change K₀ (m₀ + n) ⊆ interior (K₀ (m₀ + (n + 1)))
      rw [heq]
      exact K₀.subset_interior_succ (m₀ + n)
    have hKmono : Monotone K := fun _ _ hmn ↦ K₀.subset (Nat.add_le_add_left hmn m₀)
    have hKcov : ∀ x : X, ∃ n, x ∈ K n := fun x ↦
      ⟨K₀.find x, K₀.subset (Nat.le_add_left (K₀.find x) m₀) (K₀.mem_find x)⟩
    have hKcompl_ne : ∀ n, (interior (K (n + 1)))ᶜ.Nonempty := by
      intro n
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hempty
      have huniv : K (n + 1) = Set.univ :=
        eq_univ_of_univ_subset (hempty ▸ interior_subset)
      exact hcomp ⟨huniv ▸ hKc (n + 1)⟩
    let _ : MetricSpace X := d₀.toMetricSpace
    let u : ℕ → X → ℝ := fun n x ↦
      _root_.Metric.infDist x (K n) /
        (_root_.Metric.infDist x (K n) + _root_.Metric.infDist x (interior (K (n + 1)))ᶜ)
    have hu_den_pos : ∀ n x,
        0 < _root_.Metric.infDist x (K n) + _root_.Metric.infDist x (interior (K (n + 1)))ᶜ := by
      intro n x
      have h1 : 0 ≤ _root_.Metric.infDist x (K n) := _root_.Metric.infDist_nonneg
      have h2 : 0 ≤ _root_.Metric.infDist x (interior (K (n + 1)))ᶜ := _root_.Metric.infDist_nonneg
      refine lt_of_le_of_ne (add_nonneg h1 h2) ?_
      intro heq
      have h10 : _root_.Metric.infDist x (K n) = 0 := by linarith
      have h20 : _root_.Metric.infDist x (interior (K (n + 1)))ᶜ = 0 := by linarith
      have hxK : x ∈ K n := ((hKc n).isClosed.mem_iff_infDist_zero (hKne n)).mpr h10
      have hxC : x ∈ (interior (K (n + 1)))ᶜ :=
        (isOpen_interior.isClosed_compl.mem_iff_infDist_zero (hKcompl_ne n)).mpr h20
      exact hxC (hKint n hxK)
    have hu_cont : ∀ n, Continuous (u n) := fun n ↦
      (_root_.Metric.continuous_infDist_pt (K n)).div
        ((_root_.Metric.continuous_infDist_pt (K n)).add
          (_root_.Metric.continuous_infDist_pt (interior (K (n + 1)))ᶜ))
        (fun x ↦ ne_of_gt (hu_den_pos n x))
    have hu_nonneg : ∀ n x, 0 ≤ u n x := fun n x ↦
      div_nonneg _root_.Metric.infDist_nonneg (hu_den_pos n x).le
    have hu_zero_of_mem : ∀ n {x}, x ∈ K n → u n x = 0 := fun n x hx ↦ by
      simp [u, _root_.Metric.infDist_zero_of_mem_closure (subset_closure hx)]
    have hu_one_of_notMem : ∀ n {x}, x ∉ K (n + 1) → u n x = 1 := fun n x hx ↦ by
      have hxC : x ∈ (interior (K (n + 1)))ᶜ := fun hxi ↦ hx (interior_subset hxi)
      have hinfC : _root_.Metric.infDist x (interior (K (n + 1)))ᶜ = 0 :=
        _root_.Metric.infDist_zero_of_mem_closure (subset_closure hxC)
      have hpos : _root_.Metric.infDist x (K n) ≠ 0 := by
        have hden := hu_den_pos n x
        rw [hinfC, add_zero] at hden
        exact hden.ne'
      simp [u, hinfC, div_self hpos]
    let f : X → ℝ := fun x ↦ ∑' n : ℕ, u n x
    have hf_eq_sum : ∀ (N : ℕ) {y : X}, y ∈ K N → f y = ∑ n ∈ Finset.range N, u n y := by
      intro N y hy
      refine tsum_eq_sum fun n hn ↦ ?_
      have hNn : N ≤ n := by simpa [Finset.mem_range] using hn
      exact hu_zero_of_mem n (hKmono hNn hy)
    have hf_cont : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro x
      obtain ⟨N, hxN⟩ := hKcov x
      have hnhd : interior (K (N + 1)) ∈ 𝓝 x :=
        isOpen_interior.mem_nhds (hKint N hxN)
      have hev : f =ᶠ[𝓝 x] fun y ↦ ∑ n ∈ Finset.range (N + 1), u n y := by
        filter_upwards [hnhd] with y hy
        exact hf_eq_sum (N + 1) (interior_subset hy)
      refine ContinuousAt.congr_of_eventuallyEq ?_ hev
      exact Continuous.continuousAt (by fun_prop)
    have hf_coercive : ∀ (R : ℝ), 0 ≤ R → ∀ {y : X}, f y ≤ R → y ∈ K (Nat.floor R + 1) := by
      intro R _ y hy
      by_contra hnot
      obtain ⟨M, hyM⟩ := hKcov y
      have hlt : Nat.floor R + 1 < M := by
        by_contra! hle
        exact hnot (hKmono hle hyM)
      have hsum_eq : f y = ∑ n ∈ Finset.range M, u n y := hf_eq_sum M hyM
      have hsub : Finset.range (Nat.floor R + 1) ⊆ Finset.range M :=
        Finset.range_mono hlt.le
      have hsum_ge : ∑ n ∈ Finset.range (Nat.floor R + 1), u n y ≤ f y := by
        rw [hsum_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hu_nonneg n y
      have hones : ∑ n ∈ Finset.range (Nat.floor R + 1), u n y = (Nat.floor R + 1 : ℝ) := by
        have hterm : ∀ n ∈ Finset.range (Nat.floor R + 1), u n y = 1 := by
          intro n hn
          rw [Finset.mem_range] at hn
          refine hu_one_of_notMem n fun hyn ↦ hnot (hKmono (by omega : n + 1 ≤ Nat.floor R + 1) hyn)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        norm_cast
      have hgt : R < (Nat.floor R + 1 : ℝ) := Nat.lt_floor_add_one R
      linarith
    let d : CompatibleMetric X :=
      { dist x y := d₀ x y + |f x - f y|
        dist_self x := by simp
        eq_of_dist_eq_zero x y h := by
          have hd0 : d₀ x y = 0 := by
            have h1 : 0 ≤ d₀ x y := d₀.dist_nonneg x y
            have h2 : 0 ≤ |f x - f y| := abs_nonneg _
            linarith
          exact d₀.eq_of_dist_eq_zero hd0
        dist_comm x y := by rw [d₀.dist_comm x y, abs_sub_comm]
        dist_triangle x y z := by
          have h1 := d₀.dist_triangle x y z
          have h2 := abs_sub_le (f x) (f y) (f z)
          linarith
        isOpen_iff s := by
          rw [d₀.isOpen_iff]
          refine forall₂_congr fun x _ ↦ ⟨fun ⟨ε, hε, hball⟩ ↦ ?_, fun ⟨ε, hε, hball⟩ ↦ ?_⟩
          · refine ⟨ε, hε, fun y hy ↦ hball y ?_⟩
            have ha : 0 ≤ |f x - f y| := abs_nonneg _
            linarith
          · obtain ⟨δ, hδ, hfball⟩ :=
              _root_.Metric.continuousAt_iff.mp hf_cont.continuousAt (ε / 2) (by positivity)
            refine ⟨min (ε / 2) δ, lt_min (by positivity) hδ, fun y hy ↦ hball y ?_⟩
            have hy1 : d₀ x y < ε / 2 := hy.trans_le (min_le_left _ _)
            have hy2 : d₀ y x < δ := by
              rw [d₀.dist_comm y x]
              exact hy.trans_le (min_le_right _ _)
            have hf2 : |f y - f x| < ε / 2 := by
              simpa [Real.dist_eq, d₀.toMetricSpace_dist] using hfball hy2
            rw [abs_sub_comm]
            linarith }
    refine ⟨d, ?_⟩
    rw [isProper_iff]
    intro x r
    have hsub : {y : X | d x y ≤ r} ⊆ K (Nat.floor (max 0 (f x + r)) + 1) := by
      intro y hy
      simp only [mem_ofPred_eq, d] at hy
      have hfx : |f x - f y| ≤ r := by linarith [d₀.dist_nonneg x y]
      have hfy : f y ≤ max 0 (f x + r) := by
        have := (abs_le.mp hfx).1
        linarith [le_max_right (0 : ℝ) (f x + r)]
      exact hf_coercive (max 0 (f x + r)) (le_max_left _ _) hfy
    exact (hKc _).of_isClosed_subset (isClosed_le_compat d x r) hsub

/-- On any topological space `X`, the set of proper compatible metrics is open in
`(CompatibleMetric X, supEDist)`. -/
theorem isOpen_properSet (X : Type*) [TopologicalSpace X] :
    IsOpen (properSet X) := by
  rw [EMetric.isOpen_iff]
  intro d hd
  refine ⟨1, one_pos, fun e he ↦ ?_⟩
  rw [mem_properSet_iff, isProper_iff] at hd ⊢
  intro x r
  have h1 : edist e d < ENNReal.ofReal 1 := by simpa using he
  have hsub : {y : X | e x y ≤ r} ⊆ {y : X | d x y ≤ r + 1} := by
    intro y hy
    simp only [mem_ofPred_eq] at hy ⊢
    have hlt : |e x y - d x y| < 1 := abs_sub_lt_of_edist_lt h1 x y
    linarith [(abs_le.mp hlt.le).1]
  exact (hd x (r + 1)).of_isClosed_subset (isClosed_le_compat e x r) hsub

end ProperExistenceAndOpenness

section DistanceEmbeddings

/-- For any proper strongly rigid compatible metric `d` and basepoint `ξ`, the distance map
`x ↦ d x ξ` is a closed topological embedding into `ℝ`. -/
theorem isClosedEmbedding_dist_of_isProper_isStronglyRigid {X : Type*} [TopologicalSpace X]
    {d : CompatibleMetric X} (hp : d.IsProper) (hsr : PaperLib.Metric.IsStronglyRigid d)
    (ξ : X) :
    IsClosedEmbedding (fun x ↦ d x ξ) := by
  let _ : MetricSpace X := d.toMetricSpace
  let φ : X → ℝ := fun x ↦ d x ξ
  have hcont : Continuous φ := by
    have hc : Continuous (fun x : X ↦ @Dist.dist X d.toMetricSpace.toDist x ξ) :=
      continuous_dist.comp (continuous_id.prodMk continuous_const)
    simpa only [φ, d.toMetricSpace_dist] using hc
  have hinj : Function.Injective φ := by
    intro x y hxy
    by_cases h0 : d x ξ = 0
    · exact (d.eq_of_dist_eq_zero h0).trans (d.eq_of_dist_eq_zero (hxy.symm.trans h0)).symm
    · have hpair : ({x, ξ} : Set X) = {y, ξ} := hsr hxy h0
      have hx : x ∈ ({y, ξ} : Set X) := hpair ▸ (by simp)
      rcases hx with rfl | hxξ
      · rfl
      · rw [hxξ] at hpair ⊢
        have hy : y ∈ ({ξ, ξ} : Set X) := hpair.symm ▸ (by simp)
        exact (by simpa using hy : y = ξ).symm
  have hclosed : IsClosedMap φ := by
    intro F hF
    refine _root_.IsSeqClosed.isClosed fun u r hu hur ↦ ?_
    choose x hxF hxu using hu
    obtain ⟨R, hR⟩ := (_root_.Metric.isBounded_range_of_tendsto u hur).subset_closedBall (0 : ℝ)
    have hball : ∀ n, x n ∈ {y : X | d ξ y ≤ R} := fun n ↦ by
      have hn : u n ∈ _root_.Metric.closedBall (0 : ℝ) R := hR (mem_range_self n)
      rw [_root_.Metric.mem_closedBall, Real.dist_eq, sub_zero] at hn
      simp only [mem_ofPred_eq]
      rw [d.dist_comm ξ (x n)]
      change φ (x n) ≤ R
      rw [hxu n]
      exact (le_abs_self _).trans hn
    have hcomp : IsCompact {y : X | d ξ y ≤ R} := (isProper_iff d).mp hp ξ R
    obtain ⟨y₀, _, ψ, hψ, hy₀⟩ := hcomp.isSeqCompact hball
    have hy₀F : y₀ ∈ F := hF.mem_of_tendsto hy₀ (Eventually.of_forall fun k ↦ hxF (ψ k))
    have hlim : Tendsto (fun k ↦ u (ψ k)) atTop (𝓝 (φ y₀)) := by
      have hcont_seq : Tendsto (fun k ↦ φ (x (ψ k))) atTop (𝓝 (φ y₀)) :=
        hcont.continuousAt.tendsto.comp hy₀
      simpa [hxu] using hcont_seq
    have heq : r = φ y₀ := tendsto_nhds_unique (hur.comp hψ.tendsto_atTop) hlim
    exact ⟨y₀, hy₀F, heq.symm⟩
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap hcont hinj hclosed

/-- For any proper strongly rigid compatible metric `d` and basepoint `ξ`, the distance map
`x ↦ d x ξ` is a topological embedding into `ℝ`. -/
theorem isEmbedding_dist_of_isProper_isStronglyRigid {X : Type*} [TopologicalSpace X]
    {d : CompatibleMetric X} (hp : d.IsProper) (hsr : PaperLib.Metric.IsStronglyRigid d)
    (ξ : X) :
    IsEmbedding (fun x ↦ d x ξ) :=
  (isClosedEmbedding_dist_of_isProper_isStronglyRigid hp hsr ξ).isEmbedding

/-- For any proper strongly rigid compatible metric `d` and basepoint `ξ`, the distance map
`x ↦ ⟨d x ξ, _⟩` into `Set.Ici (0 : ℝ)` is a closed topological embedding. -/
theorem isClosedEmbedding_dist_Ici_of_isProper_isStronglyRigid {X : Type*} [TopologicalSpace X]
    {d : CompatibleMetric X} (hp : d.IsProper) (hsr : PaperLib.Metric.IsStronglyRigid d)
    (ξ : X) :
    IsClosedEmbedding (fun x : X ↦ (⟨d x ξ, d.dist_nonneg x ξ⟩ : Set.Ici (0 : ℝ))) :=
  IsClosedEmbedding.of_comp IsEmbedding.subtypeVal
    (isClosedEmbedding_dist_of_isProper_isStronglyRigid hp hsr ξ)

/-- For any proper strongly rigid compatible metric `d` and basepoint `ξ`, the distance map
`x ↦ ⟨d x ξ, _⟩` into `Set.Ici (0 : ℝ)` is a topological embedding. -/
theorem isEmbedding_dist_Ici_of_isProper_isStronglyRigid {X : Type*} [TopologicalSpace X]
    {d : CompatibleMetric X} (hp : d.IsProper) (hsr : PaperLib.Metric.IsStronglyRigid d)
    (ξ : X) :
    IsEmbedding (fun x : X ↦ (⟨d x ξ, d.dist_nonneg x ξ⟩ : Set.Ici (0 : ℝ))) :=
  (isClosedEmbedding_dist_Ici_of_isProper_isStronglyRigid hp hsr ξ).isEmbedding

end DistanceEmbeddings

section SharpnessCounterexample

/-- The product space `ℝ → Bool` is compact. -/
theorem compactSpace_real_to_bool : CompactSpace (ℝ → Bool) :=
  inferInstance

/-- The product space `ℝ → Bool` is $\sigma$-compact. -/
theorem sigmaCompactSpace_real_to_bool : SigmaCompactSpace (ℝ → Bool) :=
  inferInstance

/-- The product space `ℝ → Bool` is locally compact. -/
theorem locallyCompactSpace_real_to_bool : LocallyCompactSpace (ℝ → Bool) :=
  inferInstance

/-- The product space `ℝ → Bool` is Hausdorff. -/
theorem t2Space_real_to_bool : T2Space (ℝ → Bool) :=
  inferInstance

/-- The product space `ℝ → Bool` is ultranormal. -/
theorem ultranormalSpace_real_to_bool : UltranormalSpace (ℝ → Bool) :=
  ultranormalSpace_of_lindelofSpace_zeroDimensionalSpace

/-- The product space `ℝ → Bool` is not first-countable. -/
theorem not_firstCountableTopology_real_to_bool : ¬ FirstCountableTopology (ℝ → Bool) := by
  intro hfc
  let f₀ : ℝ → Bool := fun _ ↦ false
  obtain ⟨U, hU⟩ := (𝓝 f₀).exists_antitone_basis
  have hfin : ∀ n : ℕ, ∃ F : Finset ℝ,
      {g : ℝ → Bool | ∀ r ∈ F, g r = false} ⊆ U n := by
    intro n
    have hmem : U n ∈ 𝓝 f₀ := hU.mem n
    rw [nhds_pi, Filter.mem_pi'] at hmem
    obtain ⟨F, V, hV, hsub⟩ := hmem
    refine ⟨F, fun g hg ↦ hsub fun r hr ↦ ?_⟩
    rw [hg r hr]
    exact mem_of_mem_nhds (hV r)
  choose F hF using hfin
  let S : Set ℝ := ⋃ n : ℕ, (F n : Set ℝ)
  have hS : S.Countable := Set.countable_iUnion fun n ↦ (F n).countable_toSet
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ ∉ S := by
    by_contra! hall
    exact Set.not_countable_univ ((Set.eq_univ_iff_forall.mpr hall) ▸ hS)
  let W : Set (ℝ → Bool) := (fun p : ℝ → Bool ↦ p r₀) ⁻¹' {false}
  have hW_mem : W ∈ 𝓝 f₀ :=
    ((isOpen_discrete ({false} : Set Bool)).preimage (continuous_apply r₀)).mem_nhds rfl
  obtain ⟨n, hnW⟩ := hU.mem_iff.mp hW_mem
  let g : ℝ → Bool := fun r ↦ if r = r₀ then true else false
  have hgF : ∀ r ∈ F n, g r = false := by
    intro r hr
    have hne : r ≠ r₀ := fun heq ↦ hr₀ (mem_iUnion.mpr ⟨n, heq ▸ hr⟩)
    simp [g, hne]
  have hgW : g ∈ W := hnW (hF n hgF)
  have htrue : g r₀ = true := by simp [g]
  have hfalse : g r₀ = false := hgW
  exact Bool.noConfusion (htrue.symm.trans hfalse)

/-- The product space `ℝ → Bool` is not metrizable (showing metrizability cannot be omitted
from `PaperLib.TopologicalSpace.CompatibleMetric.exists_isProper`). -/
theorem not_metrizableSpace_real_to_bool : ¬ MetrizableSpace (ℝ → Bool) :=
  fun _ ↦ not_firstCountableTopology_real_to_bool inferInstance

/-- The product space `ℝ → Bool` admits no compatible metrics. -/
theorem isEmpty_compatibleMetric_real_to_bool : IsEmpty (CompatibleMetric (ℝ → Bool)) :=
  not_nonempty_iff.mp (nonempty_iff_metrizableSpace.not.mpr not_metrizableSpace_real_to_bool)

end SharpnessCounterexample

end PaperLib.TopologicalSpace.CompatibleMetric
