module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.MetricSpace.Lipschitz
public import TauCeti.Analysis.BoundedVariation.DensityEstimates
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary
public import TauCeti.Topology.MetricSpace.Length
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.LipschitzCutoff
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.Topology.Path.Variation
import TauCeti.Topology.Sets.Opens

/-!
# Cube-Grid Slicing, Perimeter-to-Frontier Bounds, and Open-Set Lipschitz Smoothing

This module provides reusable geometric-analytic tools for BV and Gromov–Hausdorff stability
arguments in `ℝⁿ` and `ℝ³`:
1. **Perimeter-to-Hausdorff-frontier bounds**:
   `perimeter μ Ω s ≤ n μ(ball 0 1) μH[n - 1] (Ω ∩ frontier s)`
   in arbitrary finite-dimensional real inner product spaces, specialized in `ℝ³` to
   `perimeter volume Ω s ≤ 16 * μHE[2] (Ω ∩ frontier s)`, together with a general finite
   Hausdorff ball-covering lemma `exists_finset_ball_cover_of_hausdorffMeasure_nat_lt_top`.
2. **Smooth approximation of Lipschitz functions**: uniform `ε`-approximation of any `K`-Lipschitz
   function on an arbitrary subset (in particular an open set `U`) by `C^∞` functions with
   Fréchet derivative norm bounded by `K` (and hence `K + η` for any `η ≥ 0`).
3. **3D cube-grid slicing and straight-segment translation avoidance**: integer-lattice open cubes
   `gridCube`, centers `gridCubeCenter`, balls `gridBall`, bounded `4 δ`-ball overlap
   `tsum_measure_inter_gridBall_le`, localized obstacle cube-slicing
   `exists_cubeSlice_of_small_boundary`, and straight-segment avoidance
   `exists_segment_avoiding_of_small_boundary`, accompanied by positive and negative witnesses.

## Main declarations

- `TauCeti.exists_finset_ball_cover_of_hausdorffMeasure_nat_lt_top`
- `TauCeti.perimeter_le_mul_hausdorffMeasure_frontier`
- `TauCeti.perimeter_le_mul_euclideanHausdorffMeasure_frontier_fin_three`
- `TauCeti.exists_contDiff_approx_of_lipschitzOnWith`
- `TauCeti.exists_contDiffOn_approx_of_lipschitzOnWith`
- `TauCeti.exists_contDiffOn_approx_abs_Ioo_witness`
- `TauCeti.not_exists_contDiffOn_exact_abs_Ioo`
- `TauCeti.gridCube`, `TauCeti.gridCubeCenter`, `TauCeti.gridBall`
- `TauCeti.volume_gridCube`, `TauCeti.gridCube_subset_gridBall`, `TauCeti.gridCube_pairwiseDisjoint`
- `TauCeti.tsum_measure_inter_gridBall_le`
- `TauCeti.exists_cubeSlice_of_small_boundary`
- `TauCeti.exists_segment_avoiding_of_small_boundary`
- `TauCeti.cubeSlice_of_empty_obstacle`
- `TauCeti.not_exists_segment_avoiding_square_wall`
-/

public section

noncomputable section

open MeasureTheory Measure Metric Set Filter TopologicalSpace Module TestFunction
open scoped ENNReal NNReal Topology RealInnerProductSpace Distributions ContDiff

namespace TauCeti

/-! ### 1. Perimeter-to-Hausdorff-Frontier Bound -/

section PerimeterFrontier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- If `φ ∈ 𝓓(Ω, E)` has topological support disjoint from `frontier s`, its divergence pairing
with `s.indicator 1` vanishes against any additive Haar measure. -/
private lemma integral_divergenceCLM_indicator_eq_zero_of_disjoint_frontier
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {s : Set E}
    (φ : 𝓓(Ω, E)) (hdisj : Disjoint (tsupport φ) (frontier s)) :
    ∫ x, divergenceCLM φ x * s.indicator (1 : E → ℝ) x ∂μ = 0 := by
  have hsupp : tsupport φ ⊆ (frontier s)ᶜ := Disjoint.subset_compl_right hdisj
  have hcov : ∀ x ∈ tsupport φ, ∃ r > 0, ball x r ⊆ s ∨ ball x r ⊆ sᶜ := fun x hx ↦ by
    have hxf : x ∉ frontier s := hsupp hx
    rw [frontier, Set.mem_sdiff, not_and_or, not_not] at hxf
    rcases hxf with hcl | hint
    · obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl x hcl
      exact ⟨r, hr, Or.inr (hrb.trans (compl_subset_compl.2 subset_closure))⟩
    · obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 isOpen_interior x hint
      exact ⟨r, hr, Or.inl (hrb.trans interior_subset)⟩
  choose r hr_pos hr_sub using hcov
  let V : tsupport φ → Set E := fun x ↦ ball (x : E) (r x.1 x.2)
  have hV_cov : tsupport φ ⊆ ⋃ x : tsupport φ, V x := fun y hy ↦
    mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr_pos y hy)⟩
  obtain ⟨F, ψ, hψV, hψsum, -⟩ := φ.exists_sum_subordinate V (fun _ ↦ isOpen_ball) hV_cov
  let B (i : F) : Opens E := ⟨V i.1, isOpen_ball⟩
  let ψB (i : F) : 𝓓(B i, E) := ⟨ψ i, (ψ i).contDiff, (ψ i).hasCompactSupport, hψV i⟩
  have hdiv (i : F) (x : E) : divergenceCLM (ψ i) x = divergenceCLM (ψB i) x := by simp [ψB]
  have hzero (i : F) : ∫ x, divergenceCLM (ψ i) x * s.indicator (1 : E → ℝ) x ∂μ = 0 := by
    simp_rw [hdiv i]
    rcases hr_sub i.1.1 i.1.2 with hBs | hBsc
    · have hae : s.indicator (1 : E → ℝ) =ᵐ[μ.restrict (B i)] 1 :=
        (ae_restrict_mem (B i).isOpen.measurableSet).mono fun x hx ↦ indicator_of_mem (hBs hx) _
      rw [integral_divergenceCLM_mul_congr_ae hae]
      simpa using integral_divergenceCLM_eq_zero (μ := μ) (ψB i)
    · have hae : s.indicator (1 : E → ℝ) =ᵐ[μ.restrict (B i)] 0 :=
        (ae_restrict_mem (B i).isOpen.measurableSet).mono fun x hx ↦ indicator_of_notMem (hBsc hx) _
      rw [integral_divergenceCLM_mul_congr_ae hae]; simp
  have hint (i : F) : Integrable (fun x ↦ divergenceCLM (ψ i) x * s.indicator (1 : E → ℝ) x) μ := by
    simp_rw [hdiv i]
    have hout (x : E) (hx : x ∉ (B i : Set E)) : divergenceCLM (ψB i) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx ((divergenceCLM (ψB i)).tsupport_subset hm)
    rcases hr_sub i.1.1 i.1.2 with hBs | hBsc
    · refine ((divergenceCLM (ψB i)).integrable
        ((locallyIntegrable_const (μ := μ) (1 : ℝ)).locallyIntegrableOn (B i : Set E))).congr ?_
      filter_upwards with x
      by_cases hx : x ∈ (B i : Set E)
      · simp [indicator_of_mem (hBs hx)]
      · simp [hout x hx]
    · refine (integrable_zero _ _ _).congr ?_
      filter_upwards with x
      by_cases hx : x ∈ (B i : Set E)
      · simp [indicator_of_notMem (hBsc hx)]
      · simp [hout x hx]
  have hpt : (fun x ↦ divergenceCLM φ x * s.indicator (1 : E → ℝ) x) =
      fun x ↦ ∑ i : F, divergenceCLM (ψ i) x * s.indicator (1 : E → ℝ) x := by
    ext x
    have hdivx : divergenceCLM φ x = ∑ i : F, divergenceCLM (ψ i) x := by
      simpa only [_root_.map_sum, sum_apply] using
        congrArg (fun g : 𝓓(Ω, ℝ) ↦ g x) (congrArg divergenceCLM hψsum.symm)
    rw [hdivx, Finset.sum_mul]
  rw [hpt, integral_finsetSum _ fun i _ ↦ hint i]
  exact Finset.sum_eq_zero fun i _ ↦ hzero i

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Given finitely many balls `ball (c i) (r i)` (`0 < r i`), the smooth cutoff
`1 - ∏ (1 - ψ i)` equals `1` on a neighborhood of `⋃ closedBall (c i) (r i)` and is supported in
`⋃ ball (c i) (2 * r i)` with controlled gradient sum. -/
private lemma exists_smooth_cutoff_finset_balls
    {ι : Type*} (F : Finset ι) (c : ι → E) (r : ι → ℝ) (hr : ∀ i ∈ F, 0 < r i) :
    ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ range χ ⊆ Icc 0 1 ∧
      (⋃ i ∈ F, closedBall (c i) (r i)) ⊆ interior (χ ⁻¹' {1}) ∧
      Function.support χ ⊆ ⋃ i ∈ F, ball (c i) (2 * r i) ∧
      ∀ y, ‖fderiv ℝ χ y‖ₑ ≤
        ∑ i ∈ F, (ball (c i) (2 * r i)).indicator (fun _ ↦ ENNReal.ofReal (2 / r i)) y := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨0, contDiff_const, fun _ ⟨_, h⟩ ↦ h ▸ ⟨le_rfl, zero_le_one⟩, by simp, by simp,
      fun _ ↦ by simp⟩
  | @insert a G haG ih =>
    have hra : 0 < r a := hr a (Finset.mem_insert_self a G)
    obtain ⟨χG, hχGs, hχG01, hχG1, hχGsupp, hχGgrad⟩ :=
      ih (fun i hi ↦ hr i (Finset.mem_insert_of_mem hi))
    have hKlt : (2 * r a - 5 / 4 * r a)⁻¹ < ((2 / r a).toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity), show 2 * r a - 5 / 4 * r a = 3 / 4 * r a by ring,
        inv_lt_iff_one_lt_mul₀ (by positivity)]
      have hprod : 3 / 4 * r a * (2 / r a) = 3 / 2 := by field_simp; ring
      linarith
    obtain ⟨ψ, hψs, hψ01, hψ1, hψsupp, hψK⟩ :=
      exists_contDiff_cutoff_closedBall_lipschitzWith (c a) (r := 5 / 4 * r a) (R := 2 * r a)
        (by linarith) (K := (2 / r a).toNNReal) hKlt
    let χ : E → ℝ := fun y ↦ 1 - (1 - ψ y) * (1 - χG y)
    have hψ_nonneg (y : E) : 0 ≤ ψ y := (hψ01 (mem_range_self y)).1
    have hψ_le1 (y : E) : ψ y ≤ 1 := (hψ01 (mem_range_self y)).2
    have hχG_nonneg (y : E) : 0 ≤ χG y := (hχG01 (mem_range_self y)).1
    have hχG_le1 (y : E) : χG y ≤ 1 := (hχG01 (mem_range_self y)).2
    have hc_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ‖1 - t‖ₑ ≤ 1 := by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sub_nonneg.2 h1)]
      exact ENNReal.ofReal_le_one.2 (by linarith)
    refine ⟨χ, contDiff_const.sub ((contDiff_const.sub hψs).mul (contDiff_const.sub hχGs)),
      ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨y, rfl⟩
      have hp1 : 0 ≤ (1 - ψ y) * (1 - χG y) :=
        mul_nonneg (sub_nonneg.2 (hψ_le1 y)) (sub_nonneg.2 (hχG_le1 y))
      have hp2 : (1 - ψ y) * (1 - χG y) ≤ 1 := by
        nlinarith [hψ_nonneg y, hψ_le1 y, hχG_nonneg y, hχG_le1 y]
      exact ⟨by linarith, by linarith⟩
    · intro y hy; rw [Finset.set_biUnion_insert] at hy
      rcases hy with hya | hyG
      · rw [mem_interior_iff_mem_nhds]
        have hball : ball (c a) (5 / 4 * r a) ∈ 𝓝 y :=
          isOpen_ball.mem_nhds (mem_ball.2 ((mem_closedBall.1 hya).trans_lt (by linarith)))
        filter_upwards [hball] with z hz
        simp [χ, hψ1 (ball_subset_closedBall hz)]
      · rw [mem_interior_iff_mem_nhds]
        filter_upwards [mem_interior_iff_mem_nhds.1 (hχG1 hyG)] with z (hz : χG z = 1)
        simp [χ, hz]
    · intro y hy; rw [Finset.set_biUnion_insert]; by_contra hnot; rw [mem_union, not_or] at hnot
      have hψ0 : ψ y = 0 := Function.notMem_support.1 fun h ↦ hnot.1 (hψsupp h)
      have hχG0 : χG y = 0 := Function.notMem_support.1 fun h ↦ hnot.2 (hχGsupp h)
      exact hy (by simp [χ, hψ0, hχG0])
    · intro y; rw [Finset.sum_insert haG]
      have hdψ : DifferentiableAt ℝ ψ y := hψs.differentiable (by simp) y
      have hdχG : DifferentiableAt ℝ χG y := hχGs.differentiable (by simp) y
      have hderiv : fderiv ℝ χ y = (1 - χG y) • fderiv ℝ ψ y + (1 - ψ y) • fderiv ℝ χG y := by
        have h1 := HasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) y) hdψ.hasFDerivAt
        have h2 := HasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) y) hdχG.hasFDerivAt
        have h3 := HasFDerivAt.sub (hasFDerivAt_const (1 : ℝ) y) (h1.mul h2)
        change HasFDerivAt χ _ y at h3; rw [h3.fderiv]; ext v
        simp only [FunLike.coe_sub, Pi.sub_apply, zero_apply, add_apply, smul_apply, smul_eq_mul]
        ring
      rw [hderiv]
      calc ‖(1 - χG y) • fderiv ℝ ψ y + (1 - ψ y) • fderiv ℝ χG y‖ₑ
          ≤ ‖(1 - χG y) • fderiv ℝ ψ y‖ₑ + ‖(1 - ψ y) • fderiv ℝ χG y‖ₑ := eNorm_add_le _ _
        _ ≤ ‖fderiv ℝ ψ y‖ₑ + ‖fderiv ℝ χG y‖ₑ := by
            gcongr <;> rw [eNorm_smul]
            · exact mul_le_of_le_one_left zero_le (hc_le (hχG_nonneg y) (hχG_le1 y))
            · exact mul_le_of_le_one_left zero_le (hc_le (hψ_nonneg y) (hψ_le1 y))
        _ ≤ (ball (c a) (2 * r a)).indicator (fun _ ↦ ENNReal.ofReal (2 / r a)) y +
              ∑ i ∈ G, (ball (c i) (2 * r i)).indicator (fun _ ↦ ENNReal.ofReal (2 / r i)) y := by
            gcongr
            · by_cases hyB : y ∈ ball (c a) (2 * r a)
              · rw [indicator_of_mem hyB, ← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal <|
                  (norm_fderiv_le_of_lipschitz ℝ hψK).trans_eq (Real.coe_toNNReal _ (by positivity))
              · rw [indicator_of_notMem hyB]
                have h0 : fderiv ℝ ψ y = 0 := Function.notMem_support.1 fun h ↦
                  hyB (support_fderiv_subset_ball_sdiff_ball hψ01 hψ1 hψsupp h).1
                simp [h0]
            · exact hχGgrad y

/-- Every compact set `L` with `μH[d] L < ⊤` (`d : ℕ`) can be covered by a finite family of open
balls `ball (c i) (r i)` (`i ∈ F`) of positive radii `r i ≤ δ` (`0 < δ`) satisfying
`∑ i ∈ F, ENNReal.ofReal (2 * r i) ^ d < 2 ^ d * (μH[(d : ℝ)] L + ε)` (`0 < ε`). -/
theorem exists_finset_ball_cover_of_hausdorffMeasure_nat_lt_top
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    {L : Set X} (hLc : IsCompact L) (d : ℕ) (hLH : μH[(d : ℝ)] L < ⊤)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset ℕ) (c : ℕ → X) (r : ℕ → ℝ),
      (∀ i ∈ F, 0 < r i) ∧ (∀ i ∈ F, r i ≤ δ) ∧ (∀ i ∈ F, c i ∈ L) ∧
      L ⊆ ⋃ i ∈ F, ball (c i) (r i) ∧
      ∑ i ∈ F, ENNReal.ofReal (2 * r i) ^ d <
        (2 : ℝ≥0∞) ^ d * (μH[(d : ℝ)] L + ENNReal.ofReal ε) := by
  classical
  obtain ⟨x_def⟩ := ‹Nonempty X›
  rcases L.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · refine ⟨∅, fun _ ↦ x_def, fun _ ↦ δ, by simp, by simp, by simp, by simp, ?_⟩
    simp only [Finset.sum_empty, measure_empty, zero_add]
    exact ENNReal.mul_pos (pow_ne_zero d two_ne_zero) (ENNReal.ofReal_pos.2 hε).ne'
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  have hcov : ∃ u : ℕ → Set X, L ⊆ ⋃ k, u k ∧ (∀ k, ediam (u k) ≤ ENNReal.ofReal (δ / 2)) ∧
      ∑' k, ⨆ _ : (u k).Nonempty, ediam (u k) ^ (d : ℝ) <
        μH[(d : ℝ)] L + ENNReal.ofReal (ε / 2) := by
    have hpos : 0 < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.2 (half_pos hδ)
    have hle := (le_iSup₂ (f := fun ρ (_ : 0 < ρ) ↦
      ⨅ (u : ℕ → Set X) (_ : L ⊆ ⋃ k, u k) (_ : ∀ k, ediam (u k) ≤ ρ),
        ∑' k, ⨆ _ : (u k).Nonempty, ediam (u k) ^ (d : ℝ)) _ hpos).trans_eq
      (hausdorffMeasure_apply (d : ℝ) L).symm
    obtain ⟨u, hu⟩ := iInf_lt_iff.1 (hle.trans_lt (ENNReal.lt_add_right hLH.ne hε2))
    obtain ⟨huL, hu⟩ := iInf_lt_iff.1 hu
    obtain ⟨hur, hu⟩ := iInf_lt_iff.1 hu
    exact ⟨u, huL, hur, hu⟩
  obtain ⟨u₀, huL₀, hur₀, husum₀⟩ := hcov
  let u : ℕ → Set X := fun k ↦ u₀ k ∩ L
  have huL : L ⊆ ⋃ k, u k := fun y hy ↦
    let ⟨k, hk⟩ := mem_iUnion.1 (huL₀ hy); mem_iUnion.2 ⟨k, hk, hy⟩
  have hur (k : ℕ) : ediam (u k) ≤ ENNReal.ofReal (δ / 2) :=
    (ediam_mono inter_subset_left).trans (hur₀ k)
  have husum : ∑' k, ⨆ _ : (u k).Nonempty, ediam (u k) ^ (d : ℝ) <
      μH[(d : ℝ)] L + ENNReal.ofReal (ε / 2) :=
    lt_of_le_of_lt (tsum_le_tsum fun k ↦ iSup_le fun hne ↦ by
      rw [ciSup_pos (hne.mono inter_subset_left)]
      exact ENNReal.rpow_le_rpow (ediam_mono inter_subset_left) (Nat.cast_nonneg d)) husum₀
  let S := {k : ℕ // (u k).Nonempty}
  have hball (s : S) : ∃ (x : X) (ρ : ℝ), x ∈ L ∧ 0 < ρ ∧ ρ ≤ δ ∧ u s.1 ⊆ ball x ρ ∧
      ENNReal.ofReal ρ ^ d ≤ ediam (u s.1) ^ d + ENNReal.ofReal (ε / 2 / 2 ^ (s.1 + 2)) := by
    obtain ⟨x, hx, hxL⟩ := s.2
    have htop : ediam (u s.1) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hur s.1)
    set D := Metric.diam (u s.1)
    have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
    have hD_ediam : ENNReal.ofReal D = ediam (u s.1) := ENNReal.ofReal_toReal htop
    have hD_le : D ≤ δ / 2 := (ENNReal.ofReal_le_ofReal_iff (half_pos hδ).le).1 (hD_ediam ▸ hur s.1)
    set t : ℝ := ε / 2 / 2 ^ (s.1 + 2)
    have ht_pos : 0 < t := by positivity
    obtain ⟨η₀, hη₀_pos, hη₀⟩ :=
      Metric.continuousAt_iff.1 ((continuous_pow d).continuousAt (x := D)) t ht_pos
    set η := min (δ / 2) (η₀ / 2)
    have hη_pos : 0 < η := lt_min (half_pos hδ) (half_pos hη₀_pos)
    have hpow : (D + η) ^ d ≤ D ^ d + t := by
      have hd_lt : dist (D + η) D < η₀ := by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hη₀_pos)
      linarith [(abs_lt.1 (Real.dist_eq ((D + η) ^ d) (D ^ d) ▸ hη₀ hd_lt)).2]
    refine ⟨x, D + η, hxL, by linarith, by linarith [min_le_left (δ / 2) (η₀ / 2)],
      fun y hy ↦ mem_ball.2 (dist_comm y x ▸
        (Metric.dist_le_diam_of_mem' htop ⟨hx, hxL⟩ hy).trans_lt (by linarith)), ?_⟩
    rw [← hD_ediam, ← ENNReal.ofReal_pow hD_nonneg, ← ENNReal.ofReal_pow (by linarith),
      ← ENNReal.ofReal_add (pow_nonneg hD_nonneg d) ht_pos.le]
    exact ENNReal.ofReal_le_ofReal hpow
  choose cS rS hcS_mem hrS_pos hrS_le hrS_sub hrS_pow using hball
  have hLcov : L ⊆ ⋃ s : S, ball (cS s) (rS s) := fun y hy ↦
    let ⟨k, hk⟩ := mem_iUnion.1 (huL hy); mem_iUnion.2 ⟨⟨k, ⟨y, hk⟩⟩, hrS_sub ⟨k, ⟨y, hk⟩⟩ hk⟩
  obtain ⟨G, hGcov⟩ := hLc.elim_finite_subcover (fun s : S ↦ ball (cS s) (rS s))
    (fun _ ↦ isOpen_ball) hLcov
  let F : Finset ℕ := G.image Subtype.val
  let c : ℕ → X := fun k ↦ if hk : (u k).Nonempty then cS ⟨k, hk⟩ else x₀
  let r : ℕ → ℝ := fun k ↦ if hk : (u k).Nonempty then rS ⟨k, hk⟩ else δ
  refine ⟨F, c, r, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk; obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hk; simp [r, s.2, hrS_pos s]
  · intro k hk; obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hk; simp [r, s.2, hrS_le s]
  · intro k hk; obtain ⟨s, _, rfl⟩ := Finset.mem_image.1 hk; simpa [c, s.2] using hcS_mem s
  · intro y hy; obtain ⟨s, hsG, hys⟩ := mem_iUnion₂.1 (hGcov hy)
    exact mem_iUnion₂.2 ⟨s.1, Finset.mem_image_of_mem _ hsG, by simpa [c, r, s.2] using hys⟩
  · have hsum_eq : ∑ k ∈ F, ENNReal.ofReal (2 * r k) ^ d =
        (∑ s ∈ G, ENNReal.ofReal (rS s) ^ d) * (2 : ℝ≥0∞) ^ d := by
      rw [Finset.sum_image (fun s₁ _ s₂ _ h ↦ Subtype.ext h), Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [r, s.2, ↓reduceDIte]
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_pow, mul_comm]
    rw [hsum_eq, mul_comm ((2 : ℝ≥0∞) ^ d)]
    refine ENNReal.mul_lt_mul_left (pow_ne_zero d two_ne_zero)
      (ENNReal.pow_ne_top ENNReal.ofNat_ne_top) ?_
    calc ∑ s ∈ G, ENNReal.ofReal (rS s) ^ d
        ≤ ∑ s ∈ G, (ediam (u s.1) ^ d + ENNReal.ofReal (ε / 2 / 2 ^ (s.1 + 2))) :=
          Finset.sum_le_sum fun s _ ↦ hrS_pow s
      _ = (∑ s ∈ G, ediam (u s.1) ^ d) + ∑ s ∈ G, ENNReal.ofReal (ε / 2 / 2 ^ (s.1 + 2)) :=
          Finset.sum_add_distrib
      _ ≤ (∑' k, ⨆ _ : (u k).Nonempty, ediam (u k) ^ (d : ℝ)) + ENNReal.ofReal (ε / 4) := by
          gcongr
          · have h1 : ∑ s ∈ G, ediam (u s.1) ^ d =
                ∑ k ∈ F, ⨆ _ : (u k).Nonempty, ediam (u k) ^ (d : ℝ) := by
              rw [Finset.sum_image (fun s₁ _ s₂ _ h ↦ Subtype.ext h)]
              exact Finset.sum_congr rfl fun s _ ↦ by rw [ciSup_pos s.2, ENNReal.rpow_natCast]
            exact h1 ▸ sum_le_tsum F
          · have h2 : ∑ s ∈ G, ENNReal.ofReal (ε / 2 / 2 ^ (s.1 + 2)) =
                ∑ k ∈ F, ENNReal.ofReal (ε / 2 / 2 ^ (k + 2)) :=
              (Finset.sum_image (f := fun k : ℕ ↦ ENNReal.ofReal (ε / 2 / 2 ^ (k + 2)))
                (fun s₁ _ s₂ _ h ↦ Subtype.ext h)).symm
            rw [h2, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hfun : (fun k : ℕ ↦ ε / 2 / 2 ^ (k + 2)) =
                fun k : ℕ ↦ (ε / 8) * (1 / 2 : ℝ) ^ k := by
              ext k; rw [pow_add, one_div, inv_pow]; ring
            have hgeom : Summable (fun k : ℕ ↦ ε / 2 / 2 ^ (k + 2)) :=
              hfun ▸ summable_geometric_two.mul_left _
            calc ∑ k ∈ F, ε / 2 / 2 ^ (k + 2)
                ≤ ∑' k : ℕ, ε / 2 / 2 ^ (k + 2) := hgeom.sum_le_tsum F (fun _ _ ↦ by positivity)
              _ = ε / 4 := by rw [hfun, tsum_mul_left, tsum_geometric_two]; ring
      _ < (μH[(d : ℝ)] L + ENNReal.ofReal (ε / 2)) + ENNReal.ofReal (ε / 2) :=
          ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top husum
            (ENNReal.ofReal_le_ofReal (by linarith))
      _ = μH[(d : ℝ)] L + ENNReal.ofReal ε := by
          rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

private lemma totalVariationOn_indicator_eq_zero_of_finrank_zero
    {μ : Measure E} [μ.IsAddHaarMeasure] (hn0 : finrank ℝ E = 0) (U : Opens E) (s : Set E) :
    totalVariationOn μ U (s.indicator 1) = 0 := by
  have : Subsingleton E := finrank_zero_iff.1 hn0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x ∈ (U : Set E), s.indicator (1 : E → ℝ) x = c := by
    rcases (U : Set E).eq_empty_or_nonempty with hemp | ⟨x₀, _⟩
    · exact ⟨0, fun x hx ↦ (hemp ▸ hx).elim⟩
    · exact ⟨s.indicator 1 x₀, fun x _ ↦ congrArg (s.indicator 1) (Subsingleton.elim x x₀)⟩
  rw [totalVariationOn_congr_ae ((ae_restrict_mem U.isOpen.measurableSet).mono hc),
    totalVariationOn_const]

/-- If `Ω ∩ frontier s` has finite `(n - 1)`-dimensional Hausdorff measure, then `s` has locally
finite perimeter in `Ω`. -/
private lemma exists_perimeter_ne_top_of_hausdorffMeasure_frontier_ne_top
    {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E} {s : Set E}
    (hH : μH[((finrank ℝ E - 1 : ℕ) : ℝ)] ((Ω : Set E) ∩ frontier s) ≠ ⊤)
    (hloc : LocallyIntegrableOn (s.indicator (1 : E → ℝ)) Ω μ)
    (K : Set E) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ U : Opens E, K ⊆ (U : Set E) ∧ totalVariationOn μ U (s.indicator 1) ≠ ⊤ := by
  set n := finrank ℝ E
  set d : ℕ := n - 1
  obtain ⟨U, hKU, hUclΩ, hUcl⟩ := Opens.exists_between_and_isCompact_closure hK hKΩ
  refine ⟨U, hKU, ?_⟩
  rcases eq_or_ne n 0 with hn0 | hn0
  · rw [totalVariationOn_indicator_eq_zero_of_finrank_zero hn0 U s]; exact ENNReal.zero_ne_top
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  set L := closure (U : Set E) ∩ frontier s
  have hLc : IsCompact L := hUcl.inter_right isClosed_frontier
  have hLH : μH[(d : ℝ)] L < ⊤ :=
    (measure_mono (inter_subset_inter_left _ hUclΩ)).trans_lt hH.lt_top
  set ω_vol := μ.real (ball (0 : E) 1)
  have hω_nonneg : 0 ≤ ω_vol := measureReal_nonneg
  set Bnd : ℝ≥0∞ := ENNReal.ofReal (6 * ω_vol) * ((2 : ℝ≥0∞) ^ d * (μH[(d : ℝ)] L + 1))
  have hBnd_top : Bnd ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      (ENNReal.add_ne_top.2 ⟨hLH.ne, ENNReal.one_ne_top⟩))
  refine ne_top_of_le_ne_top hBnd_top (totalVariationOn_le_iff.2 fun φ hφ ↦ ?_)
  obtain ⟨M₀, hM₀⟩ := (divergenceCLM φ).hasCompactSupport.exists_bound_of_continuous
    (divergenceCLM φ).continuous
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hM_le (x : E) : |divergenceCLM φ x| ≤ M :=
    (Real.norm_eq_abs _ ▸ hM₀ x).trans (le_max_left _ _)
  set δ : ℝ := (M + 1)⁻¹
  have hδ_pos : 0 < δ := inv_pos.2 (by linarith)
  have hMδ : M * δ ≤ 1 := by
    rw [show δ = (M + 1)⁻¹ from rfl, ← div_eq_mul_inv, div_le_one (by linarith)]; linarith
  obtain ⟨F, c, r, hr_pos, hr_le, -, hLcov, hFsum⟩ :=
    exists_finset_ball_cover_of_hausdorffMeasure_nat_lt_top hLc d hLH hδ_pos one_pos
  have hLcov_closed : L ⊆ ⋃ i ∈ F, closedBall (c i) (r i) :=
    hLcov.trans (iUnion₂_mono fun i _ ↦ ball_subset_closedBall)
  obtain ⟨χ, hχs, hχ01, hχ1, hχsupp, hχgrad⟩ := exists_smooth_cutoff_finset_balls F c r hr_pos
  let φ₀ : 𝓓(U, E) := ⟨fun y ↦ (1 - χ y) • φ y, (contDiff_const.sub hχs).smul φ.contDiff,
    φ.hasCompactSupport.smul_left, (tsupport_smul_subset_right _ _).trans φ.tsupport_subset⟩
  let φ₁ : 𝓓(U, E) := ⟨fun y ↦ χ y • φ y, hχs.smul φ.contDiff,
    φ.hasCompactSupport.smul_left, (tsupport_smul_subset_right _ _).trans φ.tsupport_subset⟩
  have hφ_eq : φ = φ₀ + φ₁ := by ext y; simp [φ₀, φ₁, sub_smul, one_smul]
  have hdisj₀ : Disjoint (tsupport φ₀) (frontier s) := by
    refine Set.disjoint_left.2 fun x hx₀ hxf ↦ ?_
    have hxU : x ∈ closure (U : Set E) := subset_closure (φ.tsupport_subset
      ((tsupport_smul_subset_right (fun y ↦ 1 - χ y) (φ : E → E)) hx₀))
    have hnhds : ∀ᶠ y in 𝓝 x, (1 : ℝ) - χ y = 0 := by
      filter_upwards [mem_interior_iff_mem_nhds.1 (hχ1 (hLcov_closed ⟨hxU, hxf⟩))] with y
        (hy : χ y = 1)
      linarith
    exact notMem_tsupport_iff_eventuallyEq.2 hnhds
      (tsupport_smul_subset_left (fun y ↦ 1 - χ y) (φ : E → E) hx₀)
  have hint_u : LocallyIntegrableOn (s.indicator (1 : E → ℝ)) U μ :=
    hloc.mono_set (hUclΩ.trans' subset_closure)
  have hsplit : ∫ x, divergenceCLM φ x * s.indicator (1 : E → ℝ) x ∂μ =
      ∫ x, divergenceCLM φ₁ x * s.indicator (1 : E → ℝ) x ∂μ := by
    have hadd : (fun x ↦ divergenceCLM φ x * s.indicator (1 : E → ℝ) x) =
        fun x ↦ divergenceCLM φ₀ x * s.indicator (1 : E → ℝ) x +
          divergenceCLM φ₁ x * s.indicator (1 : E → ℝ) x := by
      ext x; rw [hφ_eq]; simp [add_mul]
    rw [hadd, integral_add
      (by simpa using (divergenceCLM φ₀).integrable_smul hint_u)
      (by simpa using (divergenceCLM φ₁).integrable_smul hint_u),
      integral_divergenceCLM_indicator_eq_zero_of_disjoint_frontier φ₀ hdisj₀, zero_add]
  rw [hsplit]
  refine (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans ?_
  rw [← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have hpt (x : E) : ‖divergenceCLM φ₁ x * s.indicator (1 : E → ℝ) x‖ₑ ≤
      ∑ i ∈ F, (ball (c i) (2 * r i)).indicator
        (fun _ ↦ ENNReal.ofReal M + ENNReal.ofReal (2 / r i)) x := by
    have hind_le : ‖s.indicator (1 : E → ℝ) x‖ₑ ≤ 1 := by by_cases hxs : x ∈ s <;> simp [hxs]
    have hmul_le : ‖divergenceCLM φ₁ x * s.indicator (1 : E → ℝ) x‖ₑ ≤ ‖divergenceCLM φ₁ x‖ₑ := by
      rw [eNorm_mul]; exact mul_le_of_le_one_right zero_le hind_le
    refine hmul_le.trans ?_
    have hdiv₁ : divergenceCLM φ₁ x = χ x * divergenceCLM φ x + fderiv ℝ χ x (φ x) := by
      rw [divergenceCLM_apply]
      simpa [φ₁, divergenceCLM_apply] using
        trace_fderiv_smul (hχs.differentiable (by simp) x) (φ.contDiff.differentiable (by simp) x)
    rw [hdiv₁]
    have hχ0 : 0 ≤ χ x := (hχ01 (mem_range_self x)).1
    have hχle1 : χ x ≤ 1 := (hχ01 (mem_range_self x)).2
    have hterm1 : ‖χ x * divergenceCLM φ x‖ₑ ≤
        ∑ i ∈ F, (ball (c i) (2 * r i)).indicator (fun _ ↦ ENNReal.ofReal M) x := by
      by_cases hxsupp : χ x = 0
      · simp [hxsupp]
      · obtain ⟨i, hiF, hxi⟩ := mem_iUnion₂.1 (hχsupp hxsupp)
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) hiF)
        rw [indicator_of_mem hxi, Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg hχ0]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [hM_le x])
    have hterm2 : ‖fderiv ℝ χ x (φ x)‖ₑ ≤
        ∑ i ∈ F, (ball (c i) (2 * r i)).indicator (fun _ ↦ ENNReal.ofReal (2 / r i)) x := by
      have hφx : ‖φ x‖ₑ ≤ (1 : ℝ≥0∞) := by
        rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 (hφ x)
      refine ((fderiv ℝ χ x).le_opENorm_of_le hφx).trans ?_
      rw [mul_one]; exact hχgrad x
    calc ‖χ x * divergenceCLM φ x + fderiv ℝ χ x (φ x)‖ₑ
        ≤ ‖χ x * divergenceCLM φ x‖ₑ + ‖fderiv ℝ χ x (φ x)‖ₑ := eNorm_add_le _ _
      _ ≤ (∑ i ∈ F, (ball (c i) (2 * r i)).indicator (fun _ ↦ ENNReal.ofReal M) x) +
            ∑ i ∈ F, (ball (c i) (2 * r i)).indicator (fun _ ↦ ENNReal.ofReal (2 / r i)) x :=
          add_le_add hterm1 hterm2
      _ = ∑ i ∈ F, (ball (c i) (2 * r i)).indicator
            (fun _ ↦ ENNReal.ofReal M + ENNReal.ofReal (2 / r i)) x := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by
            by_cases hx : x ∈ ball (c i) (2 * r i) <;> simp [hx]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_finsetSum _ fun i _ ↦ measurable_const.indicator measurableSet_ball]
  have hterm_le (i : ℕ) (hi : i ∈ F) :
      ∫⁻ x, (ball (c i) (2 * r i)).indicator
          (fun _ ↦ ENNReal.ofReal M + ENNReal.ofReal (2 / r i)) x ∂μ ≤
        ENNReal.ofReal (6 * ω_vol) * ENNReal.ofReal (2 * r i) ^ d := by
    have hri : 0 < r i := hr_pos i hi
    have h2ri : 0 < 2 * r i := by positivity
    rw [lintegral_indicator_const measurableSet_ball, μ.addHaar_ball_of_pos (c i) h2ri,
      (ofReal_measureReal measure_ball_lt_top.ne).symm]
    change (ENNReal.ofReal M + ENNReal.ofReal (2 / r i)) *
        (ENNReal.ofReal ((2 * r i) ^ n) * ENNReal.ofReal ω_vol) ≤
      ENNReal.ofReal (6 * ω_vol) * ENNReal.ofReal (2 * r i) ^ d
    have hpow_split : (2 * r i) ^ n = (2 * r i) * (2 * r i) ^ d := by
      rw [(Nat.sub_add_cancel hn1).symm, pow_succ']
    rw [← ENNReal.ofReal_add hM_nonneg (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_pow h2ri.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hpow_split, show (M + 2 / r i) * ((2 * r i * (2 * r i) ^ d) * ω_vol) =
      (M * (2 * r i) + (2 / r i) * (2 * r i)) * ω_vol * (2 * r i) ^ d by ring,
      show (2 / r i) * (2 * r i) = 4 by field_simp; ring]
    have hMri : M * (2 * r i) ≤ 2 := by
      calc M * (2 * r i) = 2 * (M * r i) := by ring
        _ ≤ 2 * (M * δ) := by gcongr; exact hr_le i hi
        _ ≤ 2 * 1 := by gcongr
        _ = 2 := mul_one 2
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) hω_nonneg) (by positivity)
  have hFsum_le : ∑ i ∈ F, ENNReal.ofReal (2 * r i) ^ d ≤
      (2 : ℝ≥0∞) ^ d * (μH[(d : ℝ)] L + 1) := by simpa only [ENNReal.ofReal_one] using hFsum.le
  refine (Finset.sum_le_sum hterm_le).trans ?_
  rw [← Finset.mul_sum]; dsimp only [Bnd]; gcongr

/-- **Perimeter-to-Hausdorff-frontier bound in `ℝⁿ`.** For any set `s` in a finite-dimensional real
inner product space `E`, any open set `Ω : Opens E`, and any additive Haar measure `μ` on `E`,
the relative perimeter of `s` in `Ω` satisfies
`P(s; Ω) ≤ n μ(ball 0 1) μH[n - 1] (Ω ∩ frontier s)` (`n = finrank ℝ E`), with no measurability,
boundedness, or finite-perimeter hypothesis on `s`. -/
theorem perimeter_le_mul_hausdorffMeasure_frontier
    {μ : Measure E} [μ.IsAddHaarMeasure] (Ω : Opens E) (s : Set E) :
    perimeter μ Ω s ≤
      ENNReal.ofReal (finrank ℝ E * μ.real (ball (0 : E) 1)) *
        μH[((finrank ℝ E - 1 : ℕ) : ℝ)] ((Ω : Set E) ∩ frontier s) := by
  set n := finrank ℝ E
  set d : ℝ := ((n - 1 : ℕ) : ℝ)
  rcases eq_or_ne n 0 with hn0 | hn0
  · rw [perimeter_def, totalVariationOn_indicator_eq_zero_of_finrank_zero hn0 Ω s]; exact zero_le
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  by_cases hH : μH[d] ((Ω : Set E) ∩ frontier s) = ⊤
  · rw [hH, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (mul_pos (Nat.cast_pos.2 hn1)
        (ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne))).ne'
  have hnull : μ ((Ω : Set E) ∩ frontier s) = 0 :=
    absolutelyContinuous_isAddHaarMeasure μ μH[(n : ℝ)]
      ((hausdorffMeasure_zero_or_top (Nat.cast_lt.2 (Nat.sub_lt hn1 one_pos)) _).resolve_right hH)
  have hsm : NullMeasurableSet (s ∩ Ω) μ := by
    have hsub : (s ∩ Ω) \ (interior s ∩ Ω) ⊆ (Ω : Set E) ∩ frontier s :=
      fun x ⟨⟨hxs, hxΩ⟩, hni⟩ ↦ ⟨hxΩ, subset_closure hxs, fun hint ↦ hni ⟨hint, hxΩ⟩⟩
    rw [(union_sdiff_cancel (inter_subset_inter_left _ interior_subset)).symm]
    exact (isOpen_interior.inter Ω.isOpen).measurableSet.nullMeasurableSet.union
      (NullMeasurableSet.of_null (measure_mono_null hsub hnull))
  have hloc : LocallyIntegrableOn (s.indicator (1 : E → ℝ)) Ω μ :=
    locallyIntegrableOn_indicator_const
      ((nullMeasurableSet_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 hsm) 1
  have hfin := exists_perimeter_ne_top_of_hausdorffMeasure_frontier_ne_top hH hloc
  rw [perimeter_def, ← variationMeasure_univ hloc hfin]
  have hconc : variationMeasure μ Ω (s.indicator 1) univ =
      variationMeasure μ Ω (s.indicator 1) (((↑) : Ω → E) ⁻¹' reducedBoundary μ Ω s) :=
    (measure_congr ((ae_mem_reducedBoundary (μ := μ) (Ω := Ω) (s := s)).mono fun _ hy ↦ by
      simp [hy])).symm
  rw [hconc]
  refine (variationMeasure_preimage_le_mul_hausdorffMeasure subset_rfl).trans ?_
  gcongr; exact subset_inter reducedBoundary_subset reducedBoundary_subset_frontier

/-- **Perimeter-to-Euclidean-Hausdorff-frontier bound in `ℝ³`.** For any
`s : Set (EuclideanSpace ℝ (Fin 3))` and `Ω : Opens (EuclideanSpace ℝ (Fin 3))`,
`perimeter volume Ω s ≤ 16 * μHE[2] (Ω ∩ frontier s)` (where `3 * ω_3 / (ω_2 / 4) = 16`). -/
theorem perimeter_le_mul_euclideanHausdorffMeasure_frontier_fin_three
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) (s : Set (EuclideanSpace ℝ (Fin 3))) :
    perimeter volume Ω s ≤ 16 * μHE[2] ((Ω : Set (EuclideanSpace ℝ (Fin 3))) ∩ frontier s) := by
  have h := perimeter_le_mul_hausdorffMeasure_frontier (μ := volume) Ω s
  rw [finrank_euclideanSpace_fin, show ((3 - 1 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num] at h
  rw [euclideanHausdorffMeasure_eq_smul_hausdorffMeasure 2, smul_apply, smul_eq_mul, ← mul_assoc]
  refine h.trans ?_
  gcongr
  rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, EuclideanSpace.volume_ball_fin_two,
    ENNReal.ofReal_one, one_pow, one_mul, show Real.pi * 4 / 3 = 4 * Real.pi / 3 by ring,
    ENNReal.toReal_ofReal (by positivity), one_pow, one_mul]
  have h16 : (16 : ℝ≥0∞) * (ENNReal.ofReal Real.pi / 2 ^ 2) = ENNReal.ofReal (4 * Real.pi) := by
    rw [show (2 : ℝ≥0∞) ^ 2 = ENNReal.ofReal 4 by norm_num,
      ← ENNReal.ofReal_div_of_pos (by norm_num),
      show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  rw [h16]; exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_pos])

end PerimeterFrontier

/-! ### 2. Smooth Uniform and Gradient-Norm Approximation of Lipschitz Functions -/

section LipschitzSmoothing

open scoped Convolution

/-- **Global smooth approximation of Lipschitz-on-set functions.** For any `K`-Lipschitz function
`f : E → ℝ` on an arbitrary subset `s` of a finite-dimensional real normed vector space `E` and any
`ε > 0`, there exists `g : E → ℝ` that is globally `C^∞` (`ContDiff ℝ ∞ g`), satisfies
`|g x - f x| ≤ ε` for all `x ∈ s`, and satisfies `‖fderiv ℝ g x‖ ≤ K` everywhere on `E`. -/
theorem exists_contDiff_approx_of_lipschitzOnWith
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzOnWith K f s) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x ∈ s, |g x - f x| ≤ ε) ∧ ∀ x, ‖fderiv ℝ g x‖ ≤ (K : ℝ) := by
  borelize E
  set μ : Measure E := Measure.addHaar
  obtain ⟨f_ext, hK_ext, heq⟩ := hf.extend_real
  let R : ℝ := ε / ((K : ℝ) + 1)
  have hR_pos : 0 < R := by positivity
  let ρ : ContDiffBump (0 : E) := ⟨R / 2, R, half_pos hR_pos, half_lt_self hR_pos⟩
  let g : E → ℝ := ρ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f_ext
  refine ⟨g, ρ.hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) ρ.contDiff_normed
    hK_ext.continuous.locallyIntegrable, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · rw [heq hx, ← Real.dist_eq]
    refine (ρ.dist_normed_convolution_le (μ := μ) (ε := (K : ℝ) * R)
      hK_ext.continuous.aestronglyMeasurable fun y hy ↦ ?_).trans ?_
    · calc dist (f_ext y) (f_ext x) ≤ (K : ℝ) * dist y x := hK_ext.dist_le_mul y x
        _ ≤ (K : ℝ) * R := mul_le_mul_of_nonneg_left (mem_ball.1 hy).le K.coe_nonneg
    · calc (K : ℝ) * R = (K : ℝ) / ((K : ℝ) + 1) * ε := by simp only [R]; ring
        _ ≤ 1 * ε := mul_le_mul_of_nonneg_right
            ((div_le_one (by positivity)).2 (by linarith)) hε.le
        _ = ε := one_mul ε
  · exact ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg
      (hK_ext.norm_fderiv_normed_convolution_apply_le ρ x)

/-- **Open-set smooth approximation of Lipschitz functions with gradient-norm control.** For any
`K`-Lipschitz function `f : E → ℝ` on a subset `U` of a finite-dimensional real normed vector
space `E`, and any `ε > 0`, `η ≥ 0`, there exists `g : E → ℝ` with `ContDiffOn ℝ ∞ g U` such that
`|g x - f x| ≤ ε` and `‖fderiv ℝ g x‖ ≤ K + η` for all `x ∈ U`. -/
theorem exists_contDiffOn_approx_of_lipschitzOnWith
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {K : ℝ≥0} {f : E → ℝ} (hf : LipschitzOnWith K f U)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η) :
    ∃ g : E → ℝ, ContDiffOn ℝ ∞ g U ∧
      ∀ x ∈ U, |g x - f x| ≤ ε ∧ ‖fderiv ℝ g x‖ ≤ (K : ℝ) + η := by
  obtain ⟨g, hg, happrox, hderiv⟩ := exists_contDiff_approx_of_lipschitzOnWith hf hε
  exact ⟨g, hg.contDiffOn, fun x hx ↦ ⟨happrox x hx, (hderiv x).trans (le_add_of_nonneg_right hη)⟩⟩

/-! #### Positive and Negative Witnesses -/

/-- **Positive smoothing witness:** the `1`-Lipschitz function `x ↦ |x|` on `(-1, 1)` admits a
`C^∞` approximation `g` within any `ε > 0` whose derivative norm is at most `1 + η` (`0 ≤ η`). -/
theorem exists_contDiffOn_approx_abs_Ioo_witness {ε η : ℝ} (hε : 0 < ε) (hη : 0 ≤ η) :
    ∃ g : ℝ → ℝ, ContDiffOn ℝ ∞ g (Ioo (-1) 1) ∧
      ∀ x ∈ Ioo (-1) 1, |g x - abs x| ≤ ε ∧ ‖fderiv ℝ g x‖ ≤ 1 + η := by
  have hLip : LipschitzOnWith 1 (abs : ℝ → ℝ) (Ioo (-1) 1) :=
    (LipschitzWith.mk_one fun x y ↦ by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le x y).lipschitzOnWith
  simpa using exists_contDiffOn_approx_of_lipschitzOnWith hLip hε hη

/-- **Sharpness / negative witness (`ε = 0` fails):** no `C¹` function on `(-1, 1)` equals
`x ↦ |x|` everywhere on `(-1, 1)` (the strict `ε > 0` hypothesis is necessary). -/
theorem not_exists_contDiffOn_exact_abs_Ioo :
    ¬ ∃ g : ℝ → ℝ, ContDiffOn ℝ 1 g (Ioo (-1) 1) ∧
      ∀ x ∈ Ioo (-1) 1, |g x - abs x| ≤ 0 := by
  rintro ⟨g, hg, hexact⟩
  have heq : g =ᶠ[𝓝 (0 : ℝ)] abs := by
    filter_upwards [isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1)] with x hx
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (hexact x hx))
  have hdiff : DifferentiableAt ℝ g 0 :=
    (hg.contDiffAt (isOpen_Ioo.mem_nhds (by norm_num))).differentiableAt one_ne_zero
  exact not_differentiableAt_abs_zero (hdiff.congr_of_eventuallyEq heq.symm)

end LipschitzSmoothing

/-! ### 3. 3D Cube-Grid Slicing and Straight-Segment Translation Avoidance -/

section CubeGridSlicing

/-- The open `δ`-mesh grid cube `∏_{i=0}^2 (k_i δ, (k_i + 1) δ)` in `EuclideanSpace ℝ (Fin 3)`. -/
def gridCube (δ : ℝ) (k : Fin 3 → ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, (k i : ℝ) * δ < x i ∧ x i < ((k i : ℝ) + 1) * δ}

/-- Definitional expansion of `TauCeti.gridCube`. -/
theorem gridCube_def (δ : ℝ) (k : Fin 3 → ℤ) :
    gridCube δ k = {x | ∀ i : Fin 3, (k i : ℝ) * δ < x i ∧ x i < ((k i : ℝ) + 1) * δ} := (rfl)

@[simp, grind =]
theorem mem_gridCube_iff {δ : ℝ} {k : Fin 3 → ℤ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ gridCube δ k ↔ ∀ i : Fin 3, (k i : ℝ) * δ < x i ∧ x i < ((k i : ℝ) + 1) * δ := (Iff.rfl)

/-- Center `((k_i + 1/2) δ)_{i < 3}` of `gridCube δ k` in `EuclideanSpace ℝ (Fin 3)`. -/
def gridCubeCenter (δ : ℝ) (k : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ ((k i : ℝ) + 1 / 2) * δ

/-- Definitional expansion of `TauCeti.gridCubeCenter`. -/
theorem gridCubeCenter_def (δ : ℝ) (k : Fin 3 → ℤ) :
    gridCubeCenter δ k = WithLp.toLp 2 fun i : Fin 3 ↦ ((k i : ℝ) + 1 / 2) * δ := (rfl)

@[simp, grind =]
theorem gridCubeCenter_apply (δ : ℝ) (k : Fin 3 → ℤ) (i : Fin 3) :
    gridCubeCenter δ k i = ((k i : ℝ) + 1 / 2) * δ := (rfl)

/-- Open Euclidean ball of radius `r` centered at `gridCubeCenter δ k`. -/
def gridBall (δ r : ℝ) (k : Fin 3 → ℤ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ball (gridCubeCenter δ k) r

/-- Definitional expansion of `TauCeti.gridBall`. -/
theorem gridBall_def (δ r : ℝ) (k : Fin 3 → ℤ) :
    gridBall δ r k = ball (gridCubeCenter δ k) r := (rfl)

@[simp, grind =]
theorem mem_gridBall_iff {δ r : ℝ} {k : Fin 3 → ℤ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ gridBall δ r k ↔ dist x (gridCubeCenter δ k) < r := mem_ball

/-- Every `gridCube δ k` is open in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isOpen_gridCube (δ : ℝ) (k : Fin 3 → ℤ) : IsOpen (gridCube δ k) := by
  rw [show gridCube δ k = ⋂ i : Fin 3,
      {x : EuclideanSpace ℝ (Fin 3) | (k i : ℝ) * δ < x i ∧ x i < ((k i : ℝ) + 1) * δ} by
    ext x; simp]
  exact isOpen_iInter_of_finite fun i ↦
    (isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).inter
      (isOpen_lt (EuclideanSpace.proj i).continuous continuous_const)

/-- Every `gridCube δ k` is convex. -/
theorem convex_gridCube (δ : ℝ) (k : Fin 3 → ℤ) : Convex ℝ (gridCube δ k) := by
  rw [show gridCube δ k = (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap ⁻¹'
      Set.pi univ fun i : Fin 3 ↦ Ioo ((k i : ℝ) * δ) (((k i : ℝ) + 1) * δ) by
    ext x; simp [mem_gridCube_iff, mem_Ioo]]
  exact (convex_pi fun _ _ ↦ convex_Ioo _ _).linear_preimage _

/-- For `δ > 0`, `gridCubeCenter δ k ∈ gridCube δ k`. -/
theorem gridCubeCenter_mem_gridCube {δ : ℝ} (hδ : 0 < δ) (k : Fin 3 → ℤ) :
    gridCubeCenter δ k ∈ gridCube δ k := fun i ↦ by
  simp only [gridCubeCenter_apply]; constructor <;> nlinarith

/-- For `δ ≥ 0`, `volume (gridCube δ k) = ENNReal.ofReal (δ ^ 3)`. -/
theorem volume_gridCube {δ : ℝ} (hδ : 0 ≤ δ) (k : Fin 3 → ℤ) :
    volume (gridCube δ k) = ENNReal.ofReal (δ ^ 3) := by
  rw [show gridCube δ k = WithLp.ofLp ⁻¹'
      Set.pi univ (fun i : Fin 3 ↦ Ioo ((k i : ℝ) * δ) (((k i : ℝ) + 1) * δ)) by
    ext x; simp [mem_gridCube_iff, mem_Ioo],
    (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_three]
  have hsub (i : Fin 3) : ((k i : ℝ) + 1) * δ - (k i : ℝ) * δ = δ := by ring
  simp only [Real.volume_Ioo, hsub]
  rw [← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_mul (mul_nonneg hδ hδ)]; congr 1; ring

/-- For `0 < δ ≤ r`, `gridCube δ k ⊆ gridBall δ r k` (since `(√3 / 2) δ < δ ≤ r`). -/
theorem gridCube_subset_gridBall {δ r : ℝ} (hδ : 0 < δ) (hr : δ ≤ r) (k : Fin 3 → ℤ) :
    gridCube δ k ⊆ gridBall δ r k := fun x hx ↦ by
  rw [mem_gridBall_iff, EuclideanSpace.dist_eq, Fin.sum_univ_three]
  have hc (i : Fin 3) : dist (x i) (gridCubeCenter δ k i) ^ 2 < (δ / 2) ^ 2 := by
    rw [Real.dist_eq, sq_abs, gridCubeCenter_apply]; nlinarith [(hx i).1, (hx i).2]
  calc √(dist (x 0) (gridCubeCenter δ k 0) ^ 2 + dist (x 1) (gridCubeCenter δ k 1) ^ 2 +
        dist (x 2) (gridCubeCenter δ k 2) ^ 2)
      < √(r ^ 2) := Real.sqrt_lt_sqrt (by positivity)
          (by nlinarith [hc 0, hc 1, hc 2, mul_self_le_mul_self hδ.le hr])
    _ = r := Real.sqrt_sq (hδ.le.trans hr)

/-- Distinct grid indices yield disjoint open cubes `gridCube δ k` (`0 ≤ δ`). -/
theorem gridCube_pairwiseDisjoint {δ : ℝ} (hδ : 0 ≤ δ) :
    Pairwise fun k l : Fin 3 → ℤ ↦ Disjoint (gridCube δ k) (gridCube δ l) := fun k l hne ↦ by
  refine Set.disjoint_left.2 fun x hxk hxl ↦ hne (funext fun i ↦ ?_)
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · linarith [(hxk i).1, (hxk i).2]
  · by_contra hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · have hle : ((k i : ℝ) + 1) ≤ (l i : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
      nlinarith [(hxk i).2, (hxl i).1, mul_le_mul_of_nonneg_right hle hδ_pos.le]
    · have hle : ((l i : ℝ) + 1) ≤ (k i : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
      nlinarith [(hxl i).2, (hxk i).1, mul_le_mul_of_nonneg_right hle hδ_pos.le]

/-- **Bounded overlap of `4 δ`-balls over the integer lattice.** For any measure `μ` on
`EuclideanSpace ℝ (Fin 3)`, any set `A`, and any `δ`,
`∑' k : Fin 3 → ℤ, μ (A ∩ gridBall δ (4 * δ) k) ≤ 11 ^ 3 * μ A`. -/
theorem tsum_measure_inter_gridBall_le (μ : Measure (EuclideanSpace ℝ (Fin 3)))
    (δ : ℝ) (A : Set (EuclideanSpace ℝ (Fin 3))) :
    ∑' k : Fin 3 → ℤ, μ (A ∩ gridBall δ (4 * δ) k) ≤ 11 ^ 3 * μ A := by
  rcases le_or_gt δ 0 with hδ | hδ
  · simp [show ∀ k : Fin 3 → ℤ, gridBall δ (4 * δ) k = ∅ from fun _ ↦
      Metric.ball_eq_empty.2 (by linarith)]
  let res : (Fin 3 → ℤ) → (Fin 3 → Fin 11) := fun k i ↦
    ⟨(k i % 11).toNat, by
      have h1 := Int.emod_nonneg (k i) (by decide : (11 : ℤ) ≠ 0)
      have h2 := Int.emod_lt_of_pos (k i) (by decide : (0 : ℤ) < 11); omega⟩
  have hdisj_fiber (c : Fin 3 → Fin 11) :
      Pairwise fun u v : res ⁻¹' {c} ↦
        Disjoint (gridBall δ (4 * δ) u.1) (gridBall δ (4 * δ) v.1) := by
    intro u v huv
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (fun h ↦ huv (Subtype.ext h) : u.1 ≠ v.1)
    have hmod : u.1 i % 11 = v.1 i % 11 := by
      have hu := congrArg (fun f : Fin 3 → Fin 11 ↦ (f i).1) u.2
      have hv := congrArg (fun f : Fin 3 → Fin 11 ↦ (f i).1) v.2
      have hu0 := Int.emod_nonneg (u.1 i) (by decide : (11 : ℤ) ≠ 0)
      have hv0 := Int.emod_nonneg (v.1 i) (by decide : (11 : ℤ) ≠ 0)
      dsimp only [res] at hu hv; omega
    obtain ⟨q, hq⟩ := Int.ModEq.dvd hmod.symm
    have h11_le : (11 : ℝ) ≤ |(u.1 i : ℝ) - (v.1 i : ℝ)| := by
      have h1 : (11 : ℤ) ≤ |u.1 i - v.1 i| := by
        rw [hq, abs_mul, show |(11 : ℤ)| = 11 by decide]
        exact le_mul_of_one_le_right (by decide)
          (Int.one_le_abs fun h0 ↦ hi (sub_eq_zero.1 (by omega)))
      exact_mod_cast h1
    refine Set.disjoint_left.2 fun x hxu hxv ↦ ?_
    have hd : dist (gridCubeCenter δ u.1) (gridCubeCenter δ v.1) < 8 * δ :=
      (dist_triangle (gridCubeCenter δ u.1) x (gridCubeCenter δ v.1)).trans_lt <| by
        rw [dist_comm (gridCubeCenter δ u.1) x]
        linarith [mem_gridBall_iff.1 hxu, mem_gridBall_iff.1 hxv]
    have hle := PiLp.norm_apply_le (gridCubeCenter δ u.1 - gridCubeCenter δ v.1) i
    rw [← dist_eq_norm, PiLp.sub_apply, gridCubeCenter_apply, gridCubeCenter_apply,
      Real.norm_eq_abs, show ((u.1 i : ℝ) + 1 / 2) * δ - ((v.1 i : ℝ) + 1 / 2) * δ =
        ((u.1 i : ℝ) - (v.1 i : ℝ)) * δ by ring, abs_mul, abs_of_pos hδ] at hle
    nlinarith
  rw [← tsum_fiberwise (fun k ↦ μ (A ∩ gridBall δ (4 * δ) k)) res, tsum_fintype]
  refine (Finset.sum_le_sum (g := fun _ ↦ μ A) fun c _ ↦ ?_).trans_eq ?_
  · let B : res ⁻¹' {c} → Set (EuclideanSpace ℝ (Fin 3)) := fun u ↦ gridBall δ (4 * δ) u.1
    have hB_meas (u : res ⁻¹' {c}) : MeasurableSet (B u) := measurableSet_ball
    have hnu : (μ.restrict A) (⋃ u, B u) = ∑' u, (μ.restrict A) (B u) :=
      measure_iUnion (hdisj_fiber c) hB_meas
    have hterm (u : res ⁻¹' {c}) : (μ.restrict A) (B u) = μ (A ∩ B u) := by
      rw [Measure.restrict_apply (hB_meas u), inter_comm]
    simp_rw [hterm] at hnu
    rw [← hnu, Measure.restrict_apply (MeasurableSet.iUnion hB_meas), inter_comm]
    exact measure_mono inter_subset_left
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Fintype.card_fin, nsmul_eq_mul]; norm_num

private def projXY (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 0, x 1]

private def liftXY (p : EuclideanSpace ℝ (Fin 2)) (z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p 0, p 1, z]

private lemma liftXY_projXY_self (x : EuclideanSpace ℝ (Fin 3)) :
    liftXY (projXY x) (x 2) = x := by ext i; fin_cases i <;> rfl

private lemma dist_liftXY_same_xy (p : EuclideanSpace ℝ (Fin 2)) (z₁ z₂ : ℝ) :
    dist (liftXY p z₁) (liftXY p z₂) = |z₁ - z₂| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]; simp [Real.dist_eq, Real.sqrt_sq_eq_abs, liftXY]

private lemma lipschitzWith_projXY : LipschitzWith 1 projXY :=
  LipschitzWith.mk_one fun x y ↦ by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_three]
    exact Real.sqrt_le_sqrt (by simp [projXY])

private def linePath3 (x y : EuclideanSpace ℝ (Fin 3)) : Path x y where
  toFun t := AffineMap.lineMap x y (t : ℝ)
  continuous_toFun := AffineMap.lineMap_continuous.comp continuous_subtype_val
  source' := AffineMap.lineMap_apply_zero x y
  target' := AffineMap.lineMap_apply_one x y

private lemma range_linePath3 (x y : EuclideanSpace ℝ (Fin 3)) :
    range (linePath3 x y) = segment ℝ x y := by
  rw [segment_eq_image_lineMap]; ext z; simp [linePath3, unitInterval]

private lemma eVariationOn_linePath3 (x y : EuclideanSpace ℝ (Fin 3)) :
    eVariationOn (linePath3 x y) univ = edist x y := by
  rw [← (linePath3 x y).eVariationOn_extend]
  have heq : EqOn (linePath3 x y).extend (AffineMap.lineMap x y) (Icc 0 1) :=
    fun t ht ↦ (linePath3 x y).extend_extends' ⟨t, ht⟩
  rw [eVariationOn.eq_of_eqOn heq, (isGeodesicSegment_lineMap x y).eVariationOn_eq]

private lemma subset_compl_of_isPreconnected_of_disjoint_frontier
    {X : Type*} [TopologicalSpace X] {C W : Set X}
    (hC : IsPreconnected C) (hdisj : Disjoint C (frontier W)) : C ⊆ Wᶜ ∨ C ⊆ W := by
  have hcov : C ⊆ interior W ∪ (closure W)ᶜ := fun x hxC ↦ by
    by_cases hcl : x ∈ closure W
    · rw [closure_eq_interior_union_frontier] at hcl
      exact Or.inl (hcl.resolve_right fun hfr ↦ Set.disjoint_left.1 hdisj hxC hfr)
    · exact Or.inr hcl
  rcases hC.subset_or_subset isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_iff_inter_eq_empty.2 (eq_empty_of_forall_notMem fun x ⟨hi, hnc⟩ ↦
      hnc (subset_closure (interior_subset hi)))) hcov with hW | hWc
  · exact Or.inr (hW.trans interior_subset)
  · exact Or.inl (hWc.trans (compl_subset_compl.2 subset_closure))

private lemma volume_gridCube_projXY_le (δ : ℝ) (k : Fin 3 → ℤ)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B) :
    volume {x ∈ gridCube δ k | projXY x ∈ B} ≤ ENNReal.ofReal δ * volume B := by
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) × ℝ := fun x ↦ (projXY x, x 2)
  have hmp : MeasurePreserving f volume (volume.prod volume) := by
    let g : (Fin 3 → ℝ) → (Fin 2 → ℝ) × ℝ := fun x ↦ (![x 0, x 1], x 2)
    have hf : f = Prod.map (WithLp.toLp 2) id ∘ g ∘ WithLp.ofLp := by
      ext x i <;> first | (fin_cases i <;> rfl) | rfl
    let e1 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) 2
    have hg : MeasurePreserving g volume (volume.prod volume) := by
      rw [show g = Prod.swap ∘ e1 from funext fun _ ↦ Prod.ext (by ext i; fin_cases i <;> rfl) rfl]
      exact Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) 2)
    rw [hf]
    exact (((PiLp.volume_preserving_toLp (Fin 2)).prod (MeasurePreserving.id volume)).comp hg).comp
      (PiLp.volume_preserving_ofLp (Fin 3))
  have hsub : {x ∈ gridCube δ k | projXY x ∈ B} ⊆
      f ⁻¹' (B ×ˢ Ioo ((k 2 : ℝ) * δ) (((k 2 : ℝ) + 1) * δ)) := fun x ⟨hxk, hxB⟩ ↦ ⟨hxB, hxk 2⟩
  refine (measure_mono hsub).trans ?_
  rw [hmp.measure_preimage (hB.prod measurableSet_Ioo).nullMeasurableSet, Measure.prod_prod,
    Real.volume_Ioo, show ((k 2 : ℝ) + 1) * δ - (k 2 : ℝ) * δ = δ by ring, mul_comm]

private lemma cubeSlice_subset_compl_of_disjoint
    {W C : Set (EuclideanSpace ℝ (Fin 3))} (hWc : IsCompact W) {δ₁ : ℝ} (hδ₁ : 0 < δ₁)
    (hW_vol : volume.real W < (1 / 2) * δ₁ ^ 3) (k : Fin 3 → ℤ) (hC_pc : IsPathConnected C)
    (hC_disj : Disjoint C (frontier W))
    (hC_exc : volume.real (gridCube δ₁ k \ C) ≤ (1 / 2) * δ₁ ^ 3) : C ⊆ Wᶜ := by
  rcases subset_compl_of_isPreconnected_of_disjoint_frontier hC_pc.isConnected.isPreconnected
    hC_disj with hWc_sub | hW_sub
  · exact hWc_sub
  · exfalso
    have hcube_fin : volume (gridCube δ₁ k) ≠ ⊤ := by
      rw [volume_gridCube hδ₁.le k]; exact ENNReal.ofReal_ne_top
    have hex_fin : volume (gridCube δ₁ k \ C) ≠ ⊤ :=
      ne_top_of_le_ne_top hcube_fin (measure_mono sdiff_subset)
    have hcov : gridCube δ₁ k ⊆ W ∪ (gridCube δ₁ k \ C) := fun x hx ↦ by
      by_cases hxC : x ∈ C
      · exact Or.inl (hW_sub hxC)
      · exact Or.inr ⟨hx, hxC⟩
    have hle : ENNReal.ofReal (δ₁ ^ 3) ≤
        ENNReal.ofReal (volume.real W + volume.real (gridCube δ₁ k \ C)) := by
      rw [ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg,
        ofReal_measureReal hWc.isBounded.measure_lt_top.ne, ofReal_measureReal hex_fin,
        ← volume_gridCube hδ₁.le k]
      exact (measure_mono hcov).trans (measure_union_le _ _)
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle]

private lemma exists_cubeSlice_good_fibers {K₃ : Set (EuclideanSpace ℝ (Fin 3))}
    (hK₃_cpt : IsCompact K₃) {δ₁ m Ak : ℝ} (hδ₁ : 0 < δ₁) (hm : 0 < m) (hmδ₁ : 8 * m < δ₁ ^ 2)
    (hAk_nonneg : 0 ≤ Ak) (hAk_le_m : Ak ≤ m) (hK₃_area : μHE[2] K₃ ≤ ENNReal.ofReal Ak)
    (k : Fin 3 → ℤ) :
    ∃ (z₀ : ℝ) (v₀ : ℝ) (U_bad : Set ℝ) (B_xy Q2 : Set (EuclideanSpace ℝ (Fin 2)))
      (p_base : EuclideanSpace ℝ (Fin 2)),
      z₀ ∈ Ioo ((k 2 : ℝ) * δ₁) (((k 2 : ℝ) + 1) * δ₁) ∧
      v₀ ∈ Ioo ((k 1 : ℝ) * δ₁) (((k 1 : ℝ) + 1) * δ₁) ∧
      U_bad = (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) ''
        (K₃ ∩ (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) ⁻¹' {z₀}) ∧
      B_xy = projXY '' K₃ ∪ {p | p 0 ∈ U_bad} ∧
      Q2 = {p | (k 0 : ℝ) * δ₁ < p 0 ∧ p 0 < ((k 0 : ℝ) + 1) * δ₁ ∧
        (k 1 : ℝ) * δ₁ < p 1 ∧ p 1 < ((k 1 : ℝ) + 1) * δ₁} ∧
      IsOpen Q2 ∧ MeasurableSet B_xy ∧ volume (Q2 ∩ B_xy) ≤ ENNReal.ofReal (4 * Ak) ∧
      p_base ∈ Q2 \ B_xy ∧ ∀ x ∈ K₃, x 2 = z₀ → x 1 ≠ v₀ := by
  let Q2 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | (k 0 : ℝ) * δ₁ < p 0 ∧ p 0 < ((k 0 : ℝ) + 1) * δ₁ ∧
      (k 1 : ℝ) * δ₁ < p 1 ∧ p 1 < ((k 1 : ℝ) + 1) * δ₁}
  have hQ2_open : IsOpen Q2 :=
    (isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous).inter <|
      (isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const).inter <|
        (isOpen_lt continuous_const (EuclideanSpace.proj 1).continuous).inter
          (isOpen_lt (EuclideanSpace.proj 1).continuous continuous_const)
  have hQ2_vol : volume Q2 = ENNReal.ofReal (δ₁ ^ 2) := by
    have heq : Q2 = WithLp.ofLp ⁻¹' Set.pi univ (fun i : Fin 2 ↦
        Ioo (![(k 0 : ℝ) * δ₁, (k 1 : ℝ) * δ₁] i)
          (![((k 0 : ℝ) + 1) * δ₁, ((k 1 : ℝ) + 1) * δ₁] i)) := by
      ext p; simp only [Q2, Set.mem_ofPred_eq, mem_preimage, Set.mem_pi, mem_univ,
        forall_true_left, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo]
      tauto
    rw [heq, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
      volume_pi_pi, Fin.prod_univ_two]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.volume_Ioo]
    rw [show ((k 0 : ℝ) + 1) * δ₁ - (k 0 : ℝ) * δ₁ = δ₁ by ring,
      show ((k 1 : ℝ) + 1) * δ₁ - (k 1 : ℝ) * δ₁ = δ₁ by ring, ← ENNReal.ofReal_mul hδ₁.le, ← sq]
  let PK₃ : Set (EuclideanSpace ℝ (Fin 2)) := projXY '' K₃
  have hPK₃_cpt : IsCompact PK₃ := hK₃_cpt.image lipschitzWith_projXY.continuous
  have hPK₃_area : volume PK₃ ≤ ENNReal.ofReal Ak := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    exact ((lipschitzWith_projXY.lipschitzOnWith.euclideanHausdorffMeasure_image_le 2).trans_eq
      (by simp)).trans hK₃_area
  let f2 : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ x 2
  have hf2_lip : LipschitzOnWith 1 f2 K₃ := (LipschitzWith.mk_one fun x y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) 2).lipschitzOnWith
  obtain ⟨G_fib, hGm, hGle, hGint⟩ :=
    hf2_lip.exists_measurable_hausdorffMeasure_inter_preimage_le (t := 1) volume
  have hGint_bound : ∫⁻ z, G_fib z ≤ ENNReal.ofReal (8 / Real.pi * Ak) := by
    rw [Module.finrank_self, show volume (ball (0 : ℝ) 1) = ENNReal.ofReal 2 by
        rw [Real.volume_ball]; norm_num, pow_one, ENNReal.coe_one, mul_one,
      show ((1 : ℕ) : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num] at hGint
    have hsmul := congr($(euclideanHausdorffMeasure_eq_smul_hausdorffMeasure
      (X := EuclideanSpace ℝ (Fin 3)) 2) K₃)
    rw [smul_apply, smul_eq_mul, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one,
      one_pow, one_mul, show ENNReal.ofReal Real.pi / 2 ^ 2 = ENNReal.ofReal (Real.pi / 4) by
        rw [show (2 : ℝ≥0∞) ^ 2 = ENNReal.ofReal 4 by norm_num,
          ENNReal.ofReal_div_of_pos (by norm_num)]] at hsmul
    have hK₃_H2 : μH[(2 : ℕ)] K₃ ≤ ENNReal.ofReal (4 / Real.pi * Ak) := by
      calc μH[(2 : ℕ)] K₃ = ENNReal.ofReal (4 / Real.pi) *
            (ENNReal.ofReal (Real.pi / 4) * μH[(2 : ℕ)] K₃) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              show 4 / Real.pi * (Real.pi / 4) = 1 by field_simp, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal (4 / Real.pi) * ENNReal.ofReal Ak :=
            mul_le_mul_of_nonneg_left (hsmul ▸ hK₃_area) bot_le
        _ = ENNReal.ofReal (4 / Real.pi * Ak) := (ENNReal.ofReal_mul (by positivity)).symm
    exact hGint.trans ((mul_le_mul_of_nonneg_left hK₃_H2 bot_le).trans_eq
      (by rw [← ENNReal.ofReal_mul zero_le_two]; congr 1; ring))
  let Iz : Set ℝ := Ioo ((k 2 : ℝ) * δ₁) (((k 2 : ℝ) + 1) * δ₁)
  have hνz_ne : volume.restrict Iz ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]; linarith
  obtain ⟨z₀, hz₀_compl, hz₀_le⟩ := exists_notMem_null_le_laverage hνz_ne
    (hGm.aemeasurable.mono_measure Measure.restrict_le_self)
    (by rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty])
  let Kz₀ : Set (EuclideanSpace ℝ (Fin 3)) := K₃ ∩ f2 ⁻¹' {z₀}
  have hKz₀_cpt : IsCompact Kz₀ :=
    hK₃_cpt.inter_right (isClosed_singleton.preimage (EuclideanSpace.proj 2).continuous)
  have hKz₀_H1 : μH[1] Kz₀ ≤ ENNReal.ofReal (3 * Ak / δ₁) := by
    have h8 : 8 / Real.pi * Ak / δ₁ ≤ 3 * Ak / δ₁ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((div_le_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three]))
        hAk_nonneg) hδ₁.le
    calc μH[1] Kz₀ ≤ G_fib z₀ := hGle z₀
      _ ≤ ⨍⁻ z in Iz, G_fib z := hz₀_le
      _ ≤ ENNReal.ofReal (8 / Real.pi * Ak) / ENNReal.ofReal δ₁ := by
          rw [laverage_eq, Measure.restrict_apply_univ, Real.volume_Ioo,
            show ((k 2 : ℝ) + 1) * δ₁ - (k 2 : ℝ) * δ₁ = δ₁ by ring]
          gcongr; exact (setLIntegral_le_lintegral Iz G_fib).trans hGint_bound
      _ = ENNReal.ofReal (8 / Real.pi * Ak / δ₁) := (ENNReal.ofReal_div_of_pos hδ₁).symm
      _ ≤ ENNReal.ofReal (3 * Ak / δ₁) := ENNReal.ofReal_le_ofReal h8
  have hlip (i : Fin 3) : LipschitzWith 1 (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) :=
    LipschitzWith.mk_one fun x y ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using PiLp.norm_apply_le (x - y) i
  have hproj_vol (i : Fin 3) :
      volume ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) '' Kz₀) ≤ ENNReal.ofReal (3 * Ak / δ₁) := by
    rw [← hausdorffMeasure_real]
    exact ((hlip i).hausdorffMeasure_image_le zero_le_one Kz₀).trans (by simp [hKz₀_H1])
  let U_bad : Set ℝ := (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) '' Kz₀
  let V_bad : Set ℝ := (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) '' Kz₀
  have hU_cpt : IsCompact U_bad := hKz₀_cpt.image (hlip 0).continuous
  let Iv : Set ℝ := Ioo ((k 1 : ℝ) * δ₁) (((k 1 : ℝ) + 1) * δ₁)
  obtain ⟨v₀, hv₀_Iv, hv₀_not_V⟩ : (Iv \ V_bad).Nonempty := by
    by_contra hemp_v; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp_v
    have hle := (measure_mono hemp_v).trans (hproj_vol 1)
    rw [Real.volume_Ioo, show ((k 1 : ℝ) + 1) * δ₁ - (k 1 : ℝ) * δ₁ = δ₁ by ring] at hle
    have h3Ak : 3 * Ak / δ₁ < δ₁ := (div_lt_iff₀ hδ₁).2 (by linarith [hm, hmδ₁, hAk_le_m])
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle]
  let B_xy : Set (EuclideanSpace ℝ (Fin 2)) := PK₃ ∪ {p | p 0 ∈ U_bad}
  have hB_meas : MeasurableSet B_xy := hPK₃_cpt.isClosed.measurableSet.union
    (hU_cpt.isClosed.measurableSet.preimage (EuclideanSpace.proj 0).continuous.measurable)
  have hB_in_Q2_vol : volume (Q2 ∩ B_xy) ≤ ENNReal.ofReal (4 * Ak) := by
    have hsub : Q2 ∩ B_xy ⊆ PK₃ ∪
        WithLp.ofLp ⁻¹' Set.pi univ (fun i : Fin 2 ↦ ![U_bad, Iv] i) := fun p ⟨hpQ, hpB⟩ ↦ by
      rcases hpB with hpP | hpU
      · exact Or.inl hpP
      · refine Or.inr ?_; simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left,
          Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact ⟨hpU, hpQ.2.2.1, hpQ.2.2.2⟩
    have hprod_vol : volume (WithLp.ofLp ⁻¹' Set.pi univ
        (fun i : Fin 2 ↦ ![U_bad, Iv] i) : Set (EuclideanSpace ℝ (Fin 2))) ≤
          ENNReal.ofReal (3 * Ak) := by
      rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
        (MeasurableSet.univ_pi <| Fin.forall_fin_two.2
          ⟨hU_cpt.isClosed.measurableSet, measurableSet_Ioo⟩).nullMeasurableSet,
        volume_pi_pi, Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Iv, Real.volume_Ioo,
        show ((k 1 : ℝ) + 1) * δ₁ - (k 1 : ℝ) * δ₁ = δ₁ by ring]
      exact (mul_le_mul_of_nonneg_right (hproj_vol 0) bot_le).trans_eq
        (by rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hδ₁.ne'])
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
      ((add_le_add hPK₃_area hprod_vol).trans_eq
        (by rw [← ENNReal.ofReal_add hAk_nonneg (by positivity)]; congr 1; ring))
  obtain ⟨p_base, hp_base⟩ : (Q2 \ B_xy).Nonempty := by
    by_contra hemp_good; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp_good
    have hle := (measure_mono (subset_inter Subset.rfl hemp_good)).trans hB_in_Q2_vol
    rw [hQ2_vol] at hle
    linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hle, hm, hmδ₁, hAk_le_m]
  exact ⟨z₀, v₀, U_bad, B_xy, Q2, p_base, notMem_compl_iff.1 hz₀_compl, hv₀_Iv, rfl, rfl, rfl,
    hQ2_open, hB_meas, hB_in_Q2_vol, hp_base, fun x hxK hx2 hx1 ↦ hv₀_not_V ⟨x, ⟨hxK, hx2⟩, hx1⟩⟩

private lemma cubeSlice_spine_rib_col_join {δ₁ z₀ v₀ : ℝ} (hδ₁ : 0 < δ₁) (k : Fin 3 → ℤ)
    (hz₀_Iz : z₀ ∈ Ioo ((k 2 : ℝ) * δ₁) (((k 2 : ℝ) + 1) * δ₁))
    (hv₀_Iv : v₀ ∈ Ioo ((k 1 : ℝ) * δ₁) (((k 1 : ℝ) + 1) * δ₁))
    {U_bad : Set ℝ} {B_xy : Set (EuclideanSpace ℝ (Fin 2))}
    (hB_U : ∀ {p : EuclideanSpace ℝ (Fin 2)}, p 0 ∈ U_bad → p ∈ B_xy)
    {p_base : EuclideanSpace ℝ (Fin 2)}
    (hp0 : (k 0 : ℝ) * δ₁ < p_base 0 ∧ p_base 0 < ((k 0 : ℝ) + 1) * δ₁) :
    let Spine : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ gridCube δ₁ k | x 1 = v₀ ∧ x 2 = z₀}
    let Rib : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ gridCube δ₁ k | x 0 ∉ U_bad ∧ x 2 = z₀}
    let Col : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ gridCube δ₁ k | projXY x ∉ B_xy}
    let Ck' := Spine ∪ Rib ∪ Col
    Ck' ⊆ gridCube δ₁ k ∧ IsPathConnected Ck' ∧
      (∀ x₁ ∈ Ck', ∀ x₂ ∈ Ck', ∃ γ : Path x₁ x₂,
        range γ ⊆ Ck' ∧ eVariationOn γ univ ≤ ENNReal.ofReal (5 * δ₁)) := by
  let Spine : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ gridCube δ₁ k | x 1 = v₀ ∧ x 2 = z₀}
  let Rib : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ gridCube δ₁ k | x 0 ∉ U_bad ∧ x 2 = z₀}
  let Col : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ gridCube δ₁ k | projXY x ∉ B_xy}
  let Ck' : Set (EuclideanSpace ℝ (Fin 3)) := Spine ∪ Rib ∪ Col
  have hCk'_sub : Ck' ⊆ gridCube δ₁ k :=
    union_subset (union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1)) (fun _ h ↦ h.1)
  let hub : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun x ↦ WithLp.toLp 2 ![x 0, v₀, z₀]
  have hhub_mem {x : EuclideanSpace ℝ (Fin 3)} (hxk : x ∈ gridCube δ₁ k) : hub x ∈ Spine :=
    ⟨fun i ↦ by fin_cases i <;> [exact hxk 0; exact hv₀_Iv; exact hz₀_Iz], rfl, rfl⟩
  have hto_hub (x : EuclideanSpace ℝ (Fin 3)) (hx : x ∈ Ck') :
      ∃ γ : Path x (hub x), range γ ⊆ Ck' ∧ eVariationOn γ univ ≤ ENNReal.ofReal (2 * δ₁) := by
    have hxk : x ∈ gridCube δ₁ k := hCk'_sub hx
    let mid : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![x 0, x 1, z₀]
    have hmid_cube : mid ∈ gridCube δ₁ k :=
      fun i ↦ by fin_cases i <;> [exact hxk 0; exact hxk 1; exact hz₀_Iz]
    have hdist1 : dist x mid ≤ δ₁ := by
      rw [show x = liftXY (projXY x) (x 2) from (liftXY_projXY_self x).symm,
        show mid = liftXY (projXY x) z₀ by ext i; fin_cases i <;> rfl, dist_liftXY_same_xy]
      exact abs_le.2 ⟨by linarith [(hxk 2).1, hz₀_Iz.2], by linarith [(hxk 2).2, hz₀_Iz.1]⟩
    have hdist2 : dist mid (hub x) ≤ δ₁ := by
      have hsq : dist mid (hub x) ^ 2 = (x 1 - v₀) ^ 2 := by
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_three]
        change dist (x 0) (x 0) ^ 2 + dist (x 1) v₀ ^ 2 + dist z₀ z₀ ^ 2 = (x 1 - v₀) ^ 2
        simp [Real.dist_eq, sq_abs]
      have hle : |x 1 - v₀| ≤ δ₁ :=
        abs_le.2 ⟨by linarith [(hxk 1).1, hv₀_Iv.2], by linarith [(hxk 1).2, hv₀_Iv.1]⟩
      nlinarith [dist_nonneg (x := mid) (y := hub x), abs_nonneg (x 1 - v₀), sq_abs (x 1 - v₀)]
    rcases hx with (⟨_, hx1, hx2⟩ | ⟨_, hx0_notU, hx2⟩) | ⟨_, hx_notB⟩
    · have heq : hub x = x := by ext i; fin_cases i <;> simp [hub, hx1, hx2]
      refine ⟨linePath3 x (hub x), ?_, ?_⟩
      · rw [range_linePath3, heq, segment_same]
        exact singleton_subset_iff.2 (Or.inl (Or.inl ⟨hxk, hx1, hx2⟩))
      · rw [eVariationOn_linePath3, edist_dist, heq, dist_self]
        exact ENNReal.ofReal_le_ofReal (by positivity)
    · refine ⟨linePath3 x (hub x), ?_, ?_⟩
      · rw [range_linePath3]; rintro y hy
        have hy_cube := (convex_gridCube δ₁ k).segment_subset hxk (hhub_mem hxk).1 hy
        obtain ⟨u, v, _, _, huv, rfl⟩ := hy
        have hy0 : (u • x + v • hub x) 0 = x 0 := by
          change u * x.ofLp 0 + v * x.ofLp 0 = x.ofLp 0; rw [← add_mul, huv, one_mul]
        have hy2 : (u • x + v • hub x) 2 = z₀ := by
          change u * x.ofLp 2 + v * z₀ = z₀; rw [hx2, ← add_mul, huv, one_mul]
        exact Or.inl (Or.inr ⟨hy_cube, hy0 ▸ hx0_notU, hy2⟩)
      · have hx_mid : x = mid := by ext i; fin_cases i <;> simp [mid, hx2]
        rw [eVariationOn_linePath3, edist_dist, hx_mid]
        exact ENNReal.ofReal_le_ofReal (hdist2.trans (by linarith))
    · have hx0_notU : x 0 ∉ U_bad := fun hU ↦ hx_notB (hB_U hU)
      refine ⟨(linePath3 x mid).trans (linePath3 mid (hub x)), ?_, ?_⟩
      · rw [Path.trans_range, range_linePath3, range_linePath3, union_subset_iff]
        refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
        · have hy_cube := (convex_gridCube δ₁ k).segment_subset hxk hmid_cube hy
          obtain ⟨u, v, _, _, huv, rfl⟩ := hy
          have hy_proj : projXY (u • x + v • mid) = projXY x := by
            ext i; fin_cases i <;>
              (change u * x.ofLp _ + v * x.ofLp _ = x.ofLp _; rw [← add_mul, huv, one_mul])
          exact Or.inr ⟨hy_cube, hy_proj ▸ hx_notB⟩
        · have hy_cube := (convex_gridCube δ₁ k).segment_subset hmid_cube (hhub_mem hxk).1 hy
          obtain ⟨u, v, _, _, huv, rfl⟩ := hy
          have hy0 : (u • mid + v • hub x) 0 = x 0 := by
            change u * x.ofLp 0 + v * x.ofLp 0 = x.ofLp 0; rw [← add_mul, huv, one_mul]
          have hy2 : (u • mid + v • hub x) 2 = z₀ := by
            change u * z₀ + v * z₀ = z₀; rw [← add_mul, huv, one_mul]
          exact Or.inl (Or.inr ⟨hy_cube, hy0 ▸ hx0_notU, hy2⟩)
      · rw [Path.eVariationOn_trans, eVariationOn_linePath3, eVariationOn_linePath3,
          edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
        exact ENNReal.ofReal_le_ofReal (by linarith)
  have hspine_join {s₁ s₂ : EuclideanSpace ℝ (Fin 3)} (hs₁ : s₁ ∈ Spine) (hs₂ : s₂ ∈ Spine) :
      ∃ γ : Path s₁ s₂, range γ ⊆ Ck' ∧ eVariationOn γ univ ≤ ENNReal.ofReal δ₁ := by
    refine ⟨linePath3 s₁ s₂, ?_, ?_⟩
    · rw [range_linePath3]; intro y hy
      have hy_cube := (convex_gridCube δ₁ k).segment_subset hs₁.1 hs₂.1 hy
      obtain ⟨u, v, _, _, huv, rfl⟩ := hy
      have hy1 : (u • s₁ + v • s₂) 1 = v₀ := by
        change u * s₁.ofLp 1 + v * s₂.ofLp 1 = v₀; rw [hs₁.2.1, hs₂.2.1, ← add_mul, huv, one_mul]
      have hy2 : (u • s₁ + v • s₂) 2 = z₀ := by
        change u * s₁.ofLp 2 + v * s₂.ofLp 2 = z₀; rw [hs₁.2.2, hs₂.2.2, ← add_mul, huv, one_mul]
      exact Or.inl (Or.inl ⟨hy_cube, hy1, hy2⟩)
    · rw [eVariationOn_linePath3, edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
      have hsq : dist s₁ s₂ ^ 2 = (s₁ 0 - s₂ 0) ^ 2 := by
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          Fin.sum_univ_three]
        simp only [hs₁.2.1, hs₂.2.1, hs₁.2.2, hs₂.2.2, Real.dist_eq, sub_self, sq_abs]; ring
      have hle : |s₁ 0 - s₂ 0| ≤ δ₁ := abs_le.2
        ⟨by linarith [(hs₁.1 0).1, (hs₂.1 0).2], by linarith [(hs₁.1 0).2, (hs₂.1 0).1]⟩
      nlinarith [dist_nonneg (x := s₁) (y := s₂), abs_nonneg (s₁ 0 - s₂ 0), sq_abs (s₁ 0 - s₂ 0)]
  have hjoin_all (x₁ : EuclideanSpace ℝ (Fin 3)) (hx₁ : x₁ ∈ Ck')
      (x₂ : EuclideanSpace ℝ (Fin 3)) (hx₂ : x₂ ∈ Ck') :
      ∃ γ : Path x₁ x₂, range γ ⊆ Ck' ∧ eVariationOn γ univ ≤ ENNReal.ofReal (5 * δ₁) := by
    obtain ⟨γ₁, hγ₁_sub, hγ₁_len⟩ := hto_hub x₁ hx₁
    obtain ⟨γ₂, hγ₂_sub, hγ₂_len⟩ := hto_hub x₂ hx₂
    obtain ⟨γs, hγs_sub, hγs_len⟩ :=
      hspine_join (hhub_mem (hCk'_sub hx₁)) (hhub_mem (hCk'_sub hx₂))
    refine ⟨(γ₁.trans γs).trans γ₂.symm, ?_, ?_⟩
    · rw [Path.trans_range, Path.trans_range, Path.symm_range]
      exact union_subset (union_subset hγ₁_sub hγs_sub) hγ₂_sub
    · rw [Path.eVariationOn_trans, Path.eVariationOn_trans, Path.eVariationOn_symm]
      calc (eVariationOn γ₁ univ + eVariationOn γs univ) + eVariationOn γ₂ univ
          ≤ (ENNReal.ofReal (2 * δ₁) + ENNReal.ofReal δ₁) + ENNReal.ofReal (2 * δ₁) :=
            add_le_add (add_le_add hγ₁_len hγs_len) hγ₂_len
        _ = ENNReal.ofReal (5 * δ₁) := by
            rw [← ENNReal.ofReal_add (by positivity) hδ₁.le,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
  let x_base : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![p_base 0, v₀, z₀]
  have hx_base : x_base ∈ Ck' := Or.inl <| Or.inl
    ⟨fun i ↦ by fin_cases i <;> [exact hp0; exact hv₀_Iv; exact hz₀_Iz], rfl, rfl⟩
  have hpc : IsPathConnected Ck' := ⟨x_base, hx_base, fun {y} hy ↦ by
    obtain ⟨γ, hγ_sub, -⟩ := hjoin_all x_base hx_base y hy
    exact ⟨γ, fun t ↦ hγ_sub ⟨t, rfl⟩⟩⟩
  exact ⟨hCk'_sub, hpc, hjoin_all⟩

/-- **3D cube slicing with small boundary.** Given a compact set `W ⊆ ℝ³` and a grid cube
`gridCube δ₁ k` with `0 < δ₁`, `0 < m`, `8 * m < δ₁ ^ 2`, `(μHE[2] (frontier W)).toReal ≤ m`,
and `volume.real W < (1 / 2) * δ₁ ^ 3`, there exists a path-connected subset
`Ck' ⊆ gridCube δ₁ k ∩ Wᶜ` excising at most
`8 * δ₁ * (μHE[2] (frontier W ∩ gridBall δ₁ (4 * δ₁) k)).toReal` in volume, in
which every two points are joined by a curve in `Ck'` of length at most `5 * δ₁`. Moreover, if
`frontier W ∩ gridBall δ₁ (4 * δ₁) k = ∅` one has `Ck' = gridCube δ₁ k`. -/
theorem exists_cubeSlice_of_small_boundary
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hWc : IsCompact W)
    {δ₁ m : ℝ} (hδ₁ : 0 < δ₁) (hm : 0 < m) (hmδ₁ : 8 * m < δ₁ ^ 2)
    (hFr_fin : μHE[2] (frontier W) ≠ ⊤) (hFr_area : (μHE[2] (frontier W)).toReal ≤ m)
    (hW_vol : volume.real W < (1 / 2) * δ₁ ^ 3) (k : Fin 3 → ℤ) :
    ∃ Ck' : Set (EuclideanSpace ℝ (Fin 3)),
      Ck' ⊆ gridCube δ₁ k ∩ Wᶜ ∧ IsPathConnected Ck' ∧
      volume.real (gridCube δ₁ k \ Ck') ≤
        8 * δ₁ * (μHE[2] (frontier W ∩ gridBall δ₁ (4 * δ₁) k)).toReal ∧
      (∀ x₁ ∈ Ck', ∀ x₂ ∈ Ck', ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
        IsCurveJoining γ x₁ x₂ ∧ MapsTo γ (Icc 0 1) Ck' ∧
        eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (5 * δ₁)) ∧
      (frontier W ∩ gridBall δ₁ (4 * δ₁) k = ∅ → Ck' = gridCube δ₁ k) := by
  set Fr := frontier W
  have hcube_fin : volume (gridCube δ₁ k) ≠ ⊤ := by
    rw [volume_gridCube hδ₁.le k]; exact ENNReal.ofReal_ne_top
  by_cases hemp : Fr ∩ gridBall δ₁ (4 * δ₁) k = ∅
  · have hdisj : Disjoint (gridCube δ₁ k) Fr :=
      disjoint_iff_inter_eq_empty.2 (eq_empty_of_forall_notMem fun x ⟨hxk, hxFr⟩ ↦
        (eq_empty_iff_forall_notMem.1 hemp x)
          ⟨hxFr, gridCube_subset_gridBall hδ₁ (by linarith) k hxk⟩)
    have hpc : IsPathConnected (gridCube δ₁ k) :=
      (convex_gridCube δ₁ k).isPathConnected
        ⟨gridCubeCenter δ₁ k, gridCubeCenter_mem_gridCube hδ₁ k⟩
    have hcompl : gridCube δ₁ k ⊆ Wᶜ :=
      cubeSlice_subset_compl_of_disjoint hWc hδ₁ hW_vol k hpc hdisj
        (by rw [sdiff_self, measureReal_empty]; positivity)
    refine ⟨gridCube δ₁ k, subset_inter Subset.rfl hcompl, hpc, ?_, fun x₁ hx₁ x₂ hx₂ ↦ ?_,
      fun _ ↦ rfl⟩
    · rw [hemp]; simp
    · refine ⟨AffineMap.lineMap x₁ x₂, (isGeodesicSegment_lineMap x₁ x₂).isCurveJoining,
        fun t ht ↦ (convex_gridCube δ₁ k).segment_subset hx₁ hx₂
          (segment_eq_image_lineMap ℝ x₁ x₂ ▸ mem_image_of_mem _ ht), ?_⟩
      rw [(isGeodesicSegment_lineMap x₁ x₂).eVariationOn_eq, edist_dist]
      have hb₁ := mem_gridBall_iff.1 (gridCube_subset_gridBall hδ₁ le_rfl k hx₁)
      have hb₂ := mem_gridBall_iff.1 (gridCube_subset_gridBall hδ₁ le_rfl k hx₂)
      have hd : dist x₁ x₂ < 2 * δ₁ :=
        (dist_triangle x₁ (gridCubeCenter δ₁ k) x₂).trans_lt
          (by rw [dist_comm (gridCubeCenter δ₁ k)]; linarith)
      exact ENNReal.ofReal_le_ofReal (by linarith)
  · set Frk := Fr ∩ gridBall δ₁ (4 * δ₁) k
    have hFrk_fin : μHE[2] Frk ≠ ⊤ :=
      ne_top_of_le_ne_top hFr_fin (measure_mono inter_subset_left)
    set Ak : ℝ := (μHE[2] Frk).toReal
    have hAk_nonneg : 0 ≤ Ak := ENNReal.toReal_nonneg
    have hAk_le_m : Ak ≤ m :=
      (ENNReal.toReal_mono hFr_fin (measure_mono inter_subset_left)).trans hFr_area
    let K₃ : Set (EuclideanSpace ℝ (Fin 3)) := Fr ∩ closedBall (gridCubeCenter δ₁ k) δ₁
    have hK₃_area : μHE[2] K₃ ≤ ENNReal.ofReal Ak :=
      (measure_mono (inter_subset_inter_right _ (closedBall_subset_ball (by linarith)))).trans_eq
        (ENNReal.ofReal_toReal hFrk_fin).symm
    obtain ⟨z₀, v₀, U_bad, B_xy, Q2, p_base, hz₀_Iz, hv₀_Iv, hU_eq, hB_eq, hQ2_eq,
        hQ2_open, hB_meas, hB_vol, hp_base, hno_v₀⟩ :=
      exists_cubeSlice_good_fibers ((isCompact_closedBall _ _).inter_left isClosed_frontier)
        hδ₁ hm hmδ₁ hAk_nonneg hAk_le_m hK₃_area k
    have hB_U : ∀ {p : EuclideanSpace ℝ (Fin 2)}, p 0 ∈ U_bad → p ∈ B_xy :=
      fun hpU ↦ hB_eq ▸ Or.inr hpU
    have hp0 : (k 0 : ℝ) * δ₁ < p_base 0 ∧ p_base 0 < ((k 0 : ℝ) + 1) * δ₁ := by
      have hpQ := hp_base.1; rw [hQ2_eq] at hpQ; exact ⟨hpQ.1, hpQ.2.1⟩
    obtain ⟨hCk'_sub, hCk'_pc, hjoin_all⟩ :=
      cubeSlice_spine_rib_col_join hδ₁ k hz₀_Iz hv₀_Iv hB_U hp0
    let Spine : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ gridCube δ₁ k | x 1 = v₀ ∧ x 2 = z₀}
    let Rib : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ gridCube δ₁ k | x 0 ∉ U_bad ∧ x 2 = z₀}
    let Col : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ gridCube δ₁ k | projXY x ∉ B_xy}
    let Ck' := Spine ∪ Rib ∪ Col
    have hCk'_disj : Disjoint Ck' Fr := Set.disjoint_left.2 fun x hxCk hxFr ↦ by
      have hxK₃ : x ∈ K₃ :=
        ⟨hxFr, ball_subset_closedBall (gridCube_subset_gridBall hδ₁ le_rfl k (hCk'_sub hxCk))⟩
      rcases hxCk with (⟨_, hx1, hx2⟩ | ⟨_, hx0, hx2⟩) | ⟨_, hxB⟩
      · exact hno_v₀ x hxK₃ hx2 hx1
      · exact hx0 (hU_eq ▸ ⟨x, ⟨hxK₃, hx2⟩, rfl⟩)
      · exact hxB (hB_eq ▸ Or.inl ⟨x, hxK₃, rfl⟩)
    have hsub_exc : gridCube δ₁ k \ Ck' ⊆ {x ∈ gridCube δ₁ k | projXY x ∈ Q2 ∩ B_xy} :=
      fun x ⟨hxk, hnot⟩ ↦ ⟨hxk, hQ2_eq ▸ ⟨(hxk 0).1, (hxk 0).2, (hxk 1).1, (hxk 1).2⟩,
        by by_contra hnotB; exact hnot (Or.inr ⟨hxk, hnotB⟩)⟩
    have hexc_le : volume (gridCube δ₁ k \ Ck') ≤ ENNReal.ofReal (4 * δ₁ * Ak) := calc
      volume (gridCube δ₁ k \ Ck') ≤ volume {x ∈ gridCube δ₁ k | projXY x ∈ Q2 ∩ B_xy} :=
          measure_mono hsub_exc
      _ ≤ ENNReal.ofReal δ₁ * volume (Q2 ∩ B_xy) :=
          volume_gridCube_projXY_le δ₁ k (hQ2_open.measurableSet.inter hB_meas)
      _ ≤ ENNReal.ofReal δ₁ * ENNReal.ofReal (4 * Ak) := by gcongr
      _ = ENNReal.ofReal (4 * δ₁ * Ak) := by rw [← ENNReal.ofReal_mul hδ₁.le]; congr 1; ring
    have hexc_real4 : volume.real (gridCube δ₁ k \ Ck') ≤ 4 * δ₁ * Ak :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
        (ofReal_measureReal (ne_top_of_le_ne_top hcube_fin (measure_mono sdiff_subset)) ▸ hexc_le)
    refine ⟨Ck', subset_inter hCk'_sub (cubeSlice_subset_compl_of_disjoint hWc hδ₁ hW_vol k hCk'_pc
        hCk'_disj (by nlinarith [hexc_real4, hAk_le_m, hmδ₁, hδ₁])), hCk'_pc,
      by nlinarith [hexc_real4, hAk_nonneg, hδ₁], fun x₁ hx₁ x₂ hx₂ ↦ ?_,
      fun h_empty ↦ (hemp h_empty).elim⟩
    obtain ⟨γ, hγ_sub, hγ_len⟩ := hjoin_all x₁ hx₁ x₂ hx₂
    exact ⟨γ.extend, isCurveJoining_extend γ,
      fun t ht ↦ γ.extend_extends' ⟨t, ht⟩ ▸ hγ_sub ⟨⟨t, ht⟩, rfl⟩,
      γ.eVariationOn_extend.symm ▸ hγ_len⟩

/-- **Straight-segment translation avoidance.** Let `k ≠ l` in `Fin 3 → ℤ`, let
`v = WithLp.toLp 2 fun i ↦ ((l i - k i : ℤ) : ℝ) * δ₁` be the cube translation from `gridCube δ₁ k`
to `gridCube δ₁ l`, and let `Ck' ⊆ gridCube δ₁ k`, `Cl' ⊆ ℝ³`, and closed `S ⊆ ℝ³`
satisfy `volume.real (gridCube δ₁ k \ Ck') ≤ m * δ₁ ^ 3`,
`volume.real (gridCube δ₁ l \ Cl') ≤ m * δ₁ ^ 3`, and `(μHE[2] S).toReal ≤ m` (`μHE[2] S ≠ ⊤`),
with `0 < δ₁`, `0 < m`, `m < 1 / 4`, and `10 * m < δ₁ ^ 2`. Then there exists `x₀' ∈ Ck'` such that
`x₀' + v ∈ Cl'` and `Disjoint (segment ℝ x₀' (x₀' + v)) S`. -/
theorem exists_segment_avoiding_of_small_boundary
    {δ₁ m : ℝ} (hδ₁ : 0 < δ₁) (hm : 0 < m) (hm4 : m < 1 / 4) (hmδ : 10 * m < δ₁ ^ 2)
    {k l : Fin 3 → ℤ} (hkl : k ≠ l)
    {Ck' Cl' S : Set (EuclideanSpace ℝ (Fin 3))} (hCk : Ck' ⊆ gridCube δ₁ k)
    (hS_closed : IsClosed S) (hS_fin : μHE[2] S ≠ ⊤)
    (hCk_vol : volume.real (gridCube δ₁ k \ Ck') ≤ m * δ₁ ^ 3)
    (hCl_vol : volume.real (gridCube δ₁ l \ Cl') ≤ m * δ₁ ^ 3)
    (hS_area : (μHE[2] S).toReal ≤ m) :
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i ↦ ((l i - k i : ℤ) : ℝ) * δ₁
    ∃ x₀' ∈ Ck', x₀' + v ∈ Cl' ∧ Disjoint (segment ℝ x₀' (x₀' + v)) S := by
  intro v
  have hv_ne : v ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hkl.symm
    intro hv0; have hvi : v i = 0 := by simp [hv0]
    exact mul_ne_zero (by exact_mod_cast sub_ne_zero.2 hi) hδ₁.ne' hvi
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
  let e : EuclideanSpace ℝ (Fin 3) := ‖v‖⁻¹ • v; have he : ‖e‖ = 1 := norm_smul_inv_norm hv_ne
  let G : Set (EuclideanSpace ℝ (Fin 3)) := Ck' ∩ (fun x ↦ x + v) ⁻¹' Cl'
  have hG_sub : G ⊆ gridCube δ₁ k := inter_subset_left.trans hCk
  have htranslate_cube : (fun x ↦ x + v) ⁻¹' gridCube δ₁ l = gridCube δ₁ k := by
    ext x; simp only [mem_preimage, mem_gridCube_iff, PiLp.add_apply, v, Int.cast_sub]
    exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hG_diff : gridCube δ₁ k \ G ⊆
      (gridCube δ₁ k \ Ck') ∪ (fun x ↦ x + v) ⁻¹' (gridCube δ₁ l \ Cl') := fun x ⟨hxk, hxG⟩ ↦ by
    by_cases hxCk : x ∈ Ck'
    · refine Or.inr ⟨?_, fun hxCl ↦ hxG ⟨hxCk, hxCl⟩⟩
      change x ∈ (fun y ↦ y + v) ⁻¹' gridCube δ₁ l; rwa [htranslate_cube]
    · exact Or.inl ⟨hxk, hxCk⟩
  have hcube_fin (q : Fin 3 → ℤ) : volume (gridCube δ₁ q) ≠ ⊤ := by
    rw [volume_gridCube hδ₁.le q]; exact ENNReal.ofReal_ne_top
  have hCk_fin : volume (gridCube δ₁ k \ Ck') ≠ ⊤ :=
    ne_top_of_le_ne_top (hcube_fin k) (measure_mono sdiff_subset)
  have hCl_fin : volume (gridCube δ₁ l \ Cl') ≠ ⊤ :=
    ne_top_of_le_ne_top (hcube_fin l) (measure_mono sdiff_subset)
  have hvol_G_compl : volume (gridCube δ₁ k \ G) ≤ ENNReal.ofReal (2 * m * δ₁ ^ 3) := calc
    volume (gridCube δ₁ k \ G)
        ≤ volume (gridCube δ₁ k \ Ck') + volume ((fun x ↦ x + v) ⁻¹' (gridCube δ₁ l \ Cl')) :=
          (measure_mono hG_diff).trans (measure_union_le _ _)
    _ = ENNReal.ofReal (volume.real (gridCube δ₁ k \ Ck')) +
          ENNReal.ofReal (volume.real (gridCube δ₁ l \ Cl')) := by
        rw [measure_preimage_add_right, ofReal_measureReal hCk_fin, ofReal_measureReal hCl_fin]
    _ ≤ ENNReal.ofReal (m * δ₁ ^ 3) + ENNReal.ofReal (m * δ₁ ^ 3) := by gcongr
    _ = ENNReal.ofReal (2 * m * δ₁ ^ 3) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  have hvol_G_lb : ENNReal.ofReal ((1 - 2 * m) * δ₁ ^ 3) ≤ volume G := by
    have hcov : gridCube δ₁ k ⊆ G ∪ (gridCube δ₁ k \ G) :=
      fun x hx ↦ (em (x ∈ G)).imp id fun hxG ↦ ⟨hx, hxG⟩
    have hsum : ENNReal.ofReal (δ₁ ^ 3) ≤ volume G + ENNReal.ofReal (2 * m * δ₁ ^ 3) :=
      (volume_gridCube hδ₁.le k).symm.trans_le
        (((measure_mono hcov).trans (measure_union_le _ _)).trans (add_le_add le_rfl hvol_G_compl))
    rw [show ENNReal.ofReal (δ₁ ^ 3) =
        ENNReal.ofReal ((1 - 2 * m) * δ₁ ^ 3) + ENNReal.ofReal (2 * m * δ₁ ^ 3) by
      rw [← ENNReal.ofReal_add (mul_nonneg (by linarith) (by positivity)) (by positivity)]
      congr 1; ring] at hsum
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hsum
  by_contra! hno
  let Ksub : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (ℝ ∙ e)ᗮ
  let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] Ksub := Ksub.orthogonalProjectionOnto
  have hPS_meas : MeasurableSet (P '' S) := by
    rw [show P '' S = ⋃ n : ℕ, P '' (S ∩ closedBall 0 n) by
      ext w; simp only [mem_image, mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
      exact ⟨fun ⟨x, hxS, hxw⟩ ↦ let ⟨n, hn⟩ := exists_nat_ge ‖x‖; ⟨n, x, ⟨hxS, hn⟩, hxw⟩,
        fun ⟨_, x, ⟨hxS, _⟩, hxw⟩ ↦ ⟨x, hxS, hxw⟩⟩]
    exact MeasurableSet.iUnion fun n ↦
      (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) n).inter_left
        hS_closed).image P.continuous).isClosed.measurableSet
  let H : Set (EuclideanSpace ℝ (Fin 3)) := gridCube δ₁ k ∩ P ⁻¹' (P '' S)
  have hH_meas : MeasurableSet H :=
    (isOpen_gridCube δ₁ k).measurableSet.inter (hPS_meas.preimage P.continuous.measurable)
  have hPe : P e = 0 := Ksub.orthogonalProjectionOnto_apply_of_mem_orthogonal
    ((ℝ ∙ e).le_orthogonal_orthogonal (Submodule.mem_span_singleton_self e))
  have hG_sub_H : G ⊆ H := fun x hxG ↦ by
    refine ⟨hG_sub hxG, ?_⟩
    obtain ⟨z, hz_seg, hz_S⟩ := not_disjoint_iff.1 (hno x hxG.1 hxG.2)
    rw [segment_eq_image_lineMap] at hz_seg; obtain ⟨u, _, rfl⟩ := hz_seg
    refine ⟨AffineMap.lineMap x (x + v) u, hz_S, ?_⟩
    have hlin : AffineMap.lineMap x (x + v) u = x + (u * ‖v‖) • e := by
      rw [AffineMap.lineMap_apply_module]
      simp only [e, smul_add, sub_smul, one_smul, smul_smul, mul_inv_cancel_right₀ hv_norm_pos.ne']
      abel
    rw [hlin, map_add, map_smul, hPe, smul_zero, add_zero]
  have hPS_vol_le : volume (P '' S) ≤ ENNReal.ofReal m := by
    have hdim : Module.finrank ℝ Ksub = 2 := by
      have h1 := (ℝ ∙ e).finrank_add_finrank_orthogonal
      have h2 : Module.finrank ℝ (ℝ ∙ e) = 1 :=
        finrank_span_singleton fun he0 ↦ by rw [he0, norm_zero] at he; norm_num at he
      rw [finrank_euclideanSpace_fin, h2] at h1; dsimp only [Ksub]; omega
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, hdim]
    have hlip := Ksub.lipschitzWith_orthogonalProjectionOnto.lipschitzOnWith (s := S)
    exact ((hlip.euclideanHausdorffMeasure_image_le 2).trans_eq
      (by simp [ENNReal.ofReal_toReal hS_fin])).trans (ENNReal.ofReal_le_ofReal hS_area)
  have hH_vol_le : volume H ≤ ENNReal.ofReal (4 * δ₁ * m) := by
    rw [volume_eq_lintegral_volume_lineSection e he hH_meas.nullMeasurableSet]
    have hsec (y : Ksub) :
        volume {t : ℝ | (y : EuclideanSpace ℝ (Fin 3)) + t • e ∈ H} ≤
          (P '' S).indicator (fun _ ↦ ENNReal.ofReal (4 * δ₁)) y := by
      have hPy (t : ℝ) : P ((y : EuclideanSpace ℝ (Fin 3)) + t • e) = y := by
        rw [map_add, map_smul, hPe, smul_zero, add_zero,
          Ksub.orthogonalProjectionOnto_mem_subspace_eq_self]
      by_cases hyS : y ∈ P '' S
      · rw [indicator_of_mem hyS]
        let Lsec := {t : ℝ | (y : EuclideanSpace ℝ (Fin 3)) + t • e ∈ H}
        rcases Lsec.eq_empty_or_nonempty with hemp | ⟨t₀, ht₀⟩
        · simp [Lsec, hemp]
        · have hsub_Icc : Lsec ⊆ Icc (t₀ - 2 * δ₁) (t₀ + 2 * δ₁) := fun t ht ↦ by
            have hd_eq : |t - t₀| = dist ((y : EuclideanSpace ℝ (Fin 3)) + t • e)
                ((y : EuclideanSpace ℝ (Fin 3)) + t₀ • e) := by
              rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
            have hb1 := mem_gridBall_iff.1 (gridCube_subset_gridBall hδ₁ le_rfl k ht.1)
            have hb0 := mem_gridBall_iff.1 (gridCube_subset_gridBall hδ₁ le_rfl k ht₀.1)
            have hd_lt : dist ((y : EuclideanSpace ℝ (Fin 3)) + t • e)
                ((y : EuclideanSpace ℝ (Fin 3)) + t₀ • e) ≤ 2 * δ₁ :=
              (dist_triangle _ (gridCubeCenter δ₁ k) _).trans
                (by rw [dist_comm (gridCubeCenter δ₁ k)]; linarith)
            rw [← hd_eq] at hd_lt
            exact ⟨by linarith [(abs_le.1 hd_lt).1], by linarith [(abs_le.1 hd_lt).2]⟩
          exact (measure_mono hsub_Icc).trans_eq
            (by rw [Real.volume_Icc, show (t₀ + 2 * δ₁) - (t₀ - 2 * δ₁) = 4 * δ₁ by ring])
      · rw [indicator_of_notMem hyS]
        have hemp_sec : {t : ℝ | (y : EuclideanSpace ℝ (Fin 3)) + t • e ∈ H} = ∅ :=
          eq_empty_of_forall_notMem fun t (ht : _ ∈ H) ↦ hyS (hPy t ▸ ht.2)
        simp [hemp_sec]
    refine (lintegral_mono hsec).trans ?_; rw [lintegral_indicator_const hPS_meas]
    exact (mul_le_mul_of_nonneg_left hPS_vol_le bot_le).trans_eq
      (ENNReal.ofReal_mul (by positivity)).symm
  have hreal_ineq : (1 - 2 * m) * δ₁ ^ 3 ≤ 4 * δ₁ * m :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
      (hvol_G_lb.trans ((measure_mono hG_sub_H).trans hH_vol_le))
  have hdiv : (1 - 2 * m) * δ₁ ^ 2 ≤ 4 * m := by nlinarith
  nlinarith

/-! #### Positive and Negative Witnesses for 3D Cube Slicing -/

/-- **Positive cube-slicing witness:** for the empty obstacle `W = ∅`, every grid cube
`gridCube δ₁ k` (`0 < δ₁`) satisfies `Ck' = gridCube δ₁ k` with zero excised volume and intrinsic
diameter at most `5 * δ₁`. -/
theorem cubeSlice_of_empty_obstacle {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (k : Fin 3 → ℤ) :
    ∃ Ck' : Set (EuclideanSpace ℝ (Fin 3)),
      Ck' = gridCube δ₁ k ∧ IsPathConnected Ck' ∧ volume.real (gridCube δ₁ k \ Ck') = 0 ∧
      ∀ x₁ ∈ Ck', ∀ x₂ ∈ Ck', ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
        IsCurveJoining γ x₁ x₂ ∧ MapsTo γ (Icc 0 1) Ck' ∧
        eVariationOn γ (Icc 0 1) ≤ ENNReal.ofReal (5 * δ₁) := by
  have harea0 : (μHE[2] (frontier (∅ : Set (EuclideanSpace ℝ (Fin 3))))).toReal ≤ δ₁ ^ 2 / 16 := by
    rw [frontier_empty, measure_empty, ENNReal.toReal_zero]; positivity
  have hvol0 : volume.real (∅ : Set (EuclideanSpace ℝ (Fin 3))) < (1 / 2) * δ₁ ^ 3 := by
    rw [measureReal_empty]; positivity
  obtain ⟨Ck', _, hpc, _, hcurve, heq⟩ := exists_cubeSlice_of_small_boundary isCompact_empty
    hδ₁ (by positivity) (by nlinarith) (by simp) harea0 hvol0 k
  have hCk_eq : Ck' = gridCube δ₁ k := heq (by simp)
  exact ⟨Ck', hCk_eq, hpc, by simp [hCk_eq], hcurve⟩

/-- **Sharpness / negative witness for segment avoidance:** without the small-area bound
`10 * m < δ₁ ^ 2`, the compact square wall `S = [0, δ₁] × [0, δ₁] × {δ₁}` of area `δ₁ ^ 2` blocks
every straight segment `[x₀', x₀' + (0, 0, δ₁)]` joining `gridCube δ₁ 0` to
`gridCube δ₁ ![0, 0, 1]`. -/
theorem not_exists_segment_avoiding_square_wall {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    let l : Fin 3 → ℤ := ![0, 0, 1]
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, δ₁]
    let S : Set (EuclideanSpace ℝ (Fin 3)) :=
      {z | 0 ≤ z 0 ∧ z 0 ≤ δ₁ ∧ 0 ≤ z 1 ∧ z 1 ≤ δ₁ ∧ z 2 = δ₁}
    IsClosed S ∧ μHE[2] S = ENNReal.ofReal (δ₁ ^ 2) ∧
      ¬ ∃ x₀' ∈ gridCube δ₁ 0, x₀' + v ∈ gridCube δ₁ l ∧ Disjoint (segment ℝ x₀' (x₀' + v)) S := by
  intro l v S
  have hc (i : Fin 3) : Continuous fun z : EuclideanSpace ℝ (Fin 3) ↦ z i :=
    (EuclideanSpace.proj i).continuous
  have hS_closed : IsClosed S :=
    (isClosed_le continuous_const (hc 0)).inter <| (isClosed_le (hc 0) continuous_const).inter <|
      (isClosed_le continuous_const (hc 1)).inter <|
        (isClosed_le (hc 1) continuous_const).inter (isClosed_eq (hc 2) continuous_const)
  let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ WithLp.toLp 2 ![p 0, p 1, δ₁]
  have hφ_iso : Isometry φ := Isometry.of_dist_eq fun p q ↦ by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [φ]
  have hS_img : S = φ '' (WithLp.ofLp ⁻¹' Set.pi univ (fun _ : Fin 2 ↦ Icc (0 : ℝ) δ₁)) := by
    ext z; simp only [S, φ, Set.mem_ofPred_eq, mem_image, mem_preimage, Set.mem_pi, mem_univ,
      forall_true_left, Fin.forall_fin_two, mem_Icc]
    exact ⟨fun ⟨h0a, h0b, h1a, h1b, h2⟩ ↦ ⟨WithLp.toLp 2 ![z 0, z 1], ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩,
      by ext i; fin_cases i <;> simp [h2]⟩,
      fun ⟨_, ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩, hz⟩ ↦ hz ▸ ⟨h0a, h0b, h1a, h1b, rfl⟩⟩
  have hS_area : μHE[2] S = ENNReal.ofReal (δ₁ ^ 2) := by
    rw [hS_img, hφ_iso.euclideanHausdorffMeasure_image,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
      volume_pi_pi, Fin.prod_univ_two, Real.volume_Icc, sub_zero, sq, ← ENNReal.ofReal_mul hδ₁.le]
  refine ⟨hS_closed, hS_area, fun ⟨x₀', hx0, _, hdisj⟩ ↦ ?_⟩
  have hx2_0 : (0 : ℝ) < x₀' 2 := by simpa using (hx0 2).1
  have hx2_1 : x₀' 2 < δ₁ := by simpa using (hx0 2).2
  set u : ℝ := (δ₁ - x₀' 2) / δ₁
  let z := AffineMap.lineMap x₀' (x₀' + v) u
  have hz_seg : z ∈ segment ℝ x₀' (x₀' + v) := by
    rw [segment_eq_image_lineMap]
    exact ⟨u, ⟨div_nonneg (by linarith) hδ₁.le, (div_le_one hδ₁).2 (by linarith)⟩, rfl⟩
  have hz_eq : z = x₀' + u • v := by
    dsimp only [z]; rw [AffineMap.lineMap_apply_module]
    simp only [smul_add, sub_smul, one_smul]; abel
  have hz0_eq : z 0 = x₀' 0 := by simp [hz_eq, v]
  have hz1_eq : z 1 = x₀' 1 := by simp [hz_eq, v]
  have hz2_eq : z 2 = δ₁ := by
    rw [hz_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, show v 2 = δ₁ from rfl,
      div_mul_cancel₀ _ hδ₁.ne']; ring
  have hx0_b := hx0 0; have hx1_b := hx0 1
  simp only [Fin.isValue, Pi.zero_apply, Int.cast_zero, zero_mul, zero_add, one_mul] at hx0_b hx1_b
  exact Set.disjoint_left.1 hdisj hz_seg
    ⟨by linarith, by linarith, by linarith, by linarith, hz2_eq⟩

end CubeGridSlicing

end TauCeti
