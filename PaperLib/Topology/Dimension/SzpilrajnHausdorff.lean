module

public import PaperLib.Topology.Dimension.SeparableCoincidence
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Szpilrajn's Theorem Relating Covering Dimension and Hausdorff Dimension

Szpilrajn's theorem bounding topological dimension by Hausdorff measure and Hausdorff dimension on
metric spaces:
1. **Level-set measure-zero lemma**: if $f : X \to \mathbb{R}$ is $1$-Lipschitz, $s \ge 0$, and
   $\mathcal{H}^{s+1}(S) = 0$, then $\mathcal{H}^s(S \cap f^{-1}(\{r\})) = 0$ for
   Lebesgue-almost every $r \in \mathbb{R}$.
2. **Inductive dimension bound**: $\mathcal{H}^{n+1}(X) = 0$ implies `HasSmallInductiveDimensionLE
   X n` by induction on $n \in \mathbb{N}$ using distance balls centered at each point.
3. **Szpilrajn's theorem**: $\mathcal{H}^{n+1}(X) = 0$ (or $\dim_{\mathcal{H}}(X) < n + 1$)
   implies $\dim X \le n$, via separability from finite Hausdorff measure and
   Urysohn–Tumarkin–Hurewicz dimension coincidence, yielding the lower bound
   $n \le \dim_{\mathcal{H}}(X)$ whenever $n \le \dim X$ (both for $X$ and for subsets $s \subseteq
   X$).

## Main declarations

- `MeasureTheory.hausdorffMeasure_inter_preimage_eq_zero_ae`.
- `Metric.hasSmallInductiveDimensionLE_of_hausdorffMeasure_eq_zero`,
  `Metric.hasCoveringDimLE_of_hausdorffMeasure_eq_zero`,
  `Metric.coveringDim_le_of_hausdorffMeasure_eq_zero`,
  `Metric.hasSmallInductiveDimensionLE_of_dimH_lt`,
  `Metric.coveringDim_le_of_dimH_lt`, `Metric.natCast_le_dimH_of_le_coveringDim`,
  `Metric.dimH_eq_top_of_coveringDim_eq_top`,
  `Metric.coveringDim_subtype_le_of_hausdorffMeasure_eq_zero`,
  `Metric.coveringDim_subtype_le_of_dimH_lt`,
  `Metric.natCast_le_dimH_of_le_coveringDim_subtype`.
-/

public section

open Filter Set Topology TopologicalSpace Metric
open scoped ENNReal MeasureTheory NNReal

namespace MeasureTheory

private lemma exists_cover_hausdorffMeasure_eq_zero {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {S : Set X} {d : ℝ} (hS : μH[d] S = 0)
    {r ε : ℝ≥0∞} (hr : 0 < r) (hε : 0 < ε) :
    ∃ t : ℕ → Set X, S ⊆ ⋃ k, t k ∧ (∀ k, ediam (t k) ≤ r) ∧
      (∑' k, ⨆ _ : (t k).Nonempty, ediam (t k) ^ d) < ε := by
  have hle :
      (⨅ (t : ℕ → Set X) (_ : S ⊆ ⋃ k, t k) (_ : ∀ k, ediam (t k) ≤ r),
        ∑' k, ⨆ _ : (t k).Nonempty, ediam (t k) ^ d) ≤ μH[d] S := by
    rw [Measure.hausdorffMeasure_apply]
    exact le_iSup₂_of_le r hr le_rfl
  obtain ⟨t, ht1, ht2, ht3⟩ := by simpa only [iInf_lt_iff] using (hle.trans_eq hS).trans_lt hε
  exact ⟨t, ht1, ht2, ht3⟩

/-- **Szpilrajn's level-set measure-zero lemma**: if $f : X \to \mathbb{R}$ is $1$-Lipschitz,
$s \ge 0$, and $\mathcal{H}^{s+1}(S) = 0$, then $\mathcal{H}^s(S \cap f^{-1}(\{r\})) = 0$ for
Lebesgue-almost every $r \in \mathbb{R}$. -/
theorem hausdorffMeasure_inter_preimage_eq_zero_ae
    {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → ℝ} (hf : LipschitzWith 1 f) (S : Set X) {s : ℝ} (hs : 0 ≤ s)
    (hS : μH[s + 1] S = 0) :
    ∀ᵐ r ∂(volume : Measure ℝ), μH[s] (S ∩ f ⁻¹' {r}) = 0 := by
  classical
  let rMesh : ℕ → ℝ≥0∞ := fun m ↦ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hrMesh_pos (m : ℕ) : 0 < rMesh m :=
    ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
  have hrMesh_ne_top (m : ℕ) : rMesh m ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  let eps : ℕ → ℝ≥0∞ := fun m ↦ (2 : ℝ≥0∞)⁻¹ ^ (m + 1)
  have heps_pos (m : ℕ) : 0 < eps m :=
    ENNReal.pow_pos (ENNReal.inv_pos.mpr (by norm_num)) _
  have hcov_all (m : ℕ) :
      ∃ t : ℕ → Set X, S ⊆ ⋃ k, t k ∧ (∀ k, ediam (t k) ≤ rMesh m) ∧
        (∑' k, ⨆ _ : (t k).Nonempty, ediam (t k) ^ (s + 1)) < eps m :=
    exists_cover_hausdorffMeasure_eq_zero hS (hrMesh_pos m) (heps_pos m)
  choose t ht_cov ht_diam ht_sum using hcov_all
  let B : ℕ → ℕ → Set ℝ := fun m k ↦
    if h : (t m k).Nonempty then Metric.closedBall (f h.some) (ediam (t m k)).toReal else ∅
  let w : ℕ → ℕ → ℝ≥0∞ := fun m k ↦
    if (t m k).Nonempty then ediam (t m k) ^ s else 0
  let G : ℕ → ℝ → ℝ≥0∞ := fun m r ↦
    ∑' k : ℕ, (B m k).indicator (fun _ ↦ w m k) r
  have hB_meas (m k : ℕ) : MeasurableSet (B m k) := by
    dsimp [B]
    split_ifs
    · exact Metric.isClosed_closedBall.measurableSet
    · exact MeasurableSet.empty
  have hterm_meas (m k : ℕ) : Measurable ((B m k).indicator (fun _ ↦ w m k)) :=
    measurable_const.indicator (hB_meas m k)
  have hG_meas (m : ℕ) : Measurable (G m) := by
    have hfun : G m = fun r ↦ ⨆ N : ℕ, ∑ k ∈ Finset.range N, (B m k).indicator (fun _ ↦ w m k) r :=
      funext fun r ↦ ENNReal.tsum_eq_iSup_nat
    rw [hfun]
    exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun k _ ↦ hterm_meas m k
  have hG_int (m : ℕ) : ∫⁻ r, G m r ∂volume ≤ 2 * eps m := by
    have hint : ∫⁻ r, G m r ∂volume =
        ∑' k, ∫⁻ r, (B m k).indicator (fun _ ↦ w m k) r ∂volume := by
      dsimp [G]
      exact lintegral_tsum fun k ↦ (hterm_meas m k).aemeasurable
    rw [hint]
    have hterm_le (k : ℕ) :
        ∫⁻ r, (B m k).indicator (fun _ ↦ w m k) r ∂volume ≤
          2 * ⨆ _ : (t m k).Nonempty, ediam (t m k) ^ (s + 1) := by
      rw [lintegral_indicator (hB_meas m k), setLIntegral_const]
      dsimp [B, w]
      split_ifs with hne
      · have hdiam_ne_top : ediam (t m k) ≠ ⊤ :=
          ne_top_of_le_ne_top (hrMesh_ne_top m) (ht_diam m k)
        have hvol :
            volume (Metric.closedBall (f hne.some) (ediam (t m k)).toReal) =
              2 * ediam (t m k) := by
          rw [Real.volume_closedBall, ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hdiam_ne_top]
        rw [hvol, ciSup_pos hne, ← mul_assoc, mul_comm (ediam (t m k) ^ s) 2, mul_assoc]
        have hrpow : ediam (t m k) ^ s * ediam (t m k) = ediam (t m k) ^ (s + 1) := by
          rcases eq_or_ne (ediam (t m k)) 0 with h0 | h0
          · rw [h0, mul_zero, ENNReal.zero_rpow_of_pos (by linarith)]
          · rw [ENNReal.rpow_add s 1 h0 hdiam_ne_top, ENNReal.rpow_one]
        rw [hrpow]
      · simp
    calc
      ∑' k, ∫⁻ r, (B m k).indicator (fun _ ↦ w m k) r ∂volume
          ≤ ∑' k, 2 * ⨆ _ : (t m k).Nonempty, ediam (t m k) ^ (s + 1) :=
        tsum_le_tsum hterm_le
      _ = 2 * ∑' k, ⨆ _ : (t m k).Nonempty, ediam (t m k) ^ (s + 1) := ENNReal.tsum_mul_left
      _ ≤ 2 * eps m := by gcongr; exact (ht_sum m).le
  have hsum_int : ∫⁻ r, (∑' m, G m r) ∂volume < ⊤ := by
    have hint : ∫⁻ r, (∑' m, G m r) ∂volume = ∑' m, ∫⁻ r, G m r ∂volume :=
      lintegral_tsum fun m ↦ (hG_meas m).aemeasurable
    rw [hint]
    have hgeom : ∑' m : ℕ, eps m ≤ 2 := by
      have h1 : ∑' m : ℕ, eps m ≤ ∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m :=
        tsum_le_tsum fun m ↦ by
          dsimp [eps]
          rw [pow_succ]
          exact mul_le_of_le_one_right (by positivity) (by norm_num)
      have h2 : (∑' m : ℕ, (2 : ℝ≥0∞)⁻¹ ^ m) = 2 := by
        rw [ENNReal.tsum_geometric]
        norm_num
      exact h1.trans_eq h2
    calc
      ∑' m, ∫⁻ r, G m r ∂volume ≤ ∑' m, 2 * eps m := tsum_le_tsum hG_int
      _ = 2 * ∑' m, eps m := ENNReal.tsum_mul_left
      _ ≤ 2 * 2 := by gcongr
      _ < ⊤ := by norm_num
  have hsum_meas : Measurable (fun r ↦ ∑' m, G m r) := by
    have hfun : (fun r ↦ ∑' m, G m r) = fun r ↦ ⨆ N : ℕ, ∑ m ∈ Finset.range N, G m r :=
      funext fun r ↦ ENNReal.tsum_eq_iSup_nat
    rw [hfun]
    exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun m _ ↦ hG_meas m
  have hae_lt : ∀ᵐ r ∂(volume : Measure ℝ), ∑' m, G m r < ⊤ :=
    ae_lt_top hsum_meas hsum_int.ne
  filter_upwards [hae_lt] with r hr_lt
  rw [← nonpos_iff_eq_zero]
  have hr_tend : Tendsto (fun m ↦ G m r) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hr_lt.ne
  have hrMesh_tend : Tendsto rMesh atTop (𝓝 0) := by
    have hcomp : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) = (fun n : ℕ ↦ (n : ℝ≥0∞)⁻¹) ∘ (· + 1) :=
      rfl
    change Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0)
    rw [hcomp]
    exact ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  let ι : ℕ → Type := fun m ↦ {k : ℕ // r ∈ B m k}
  let u : ∀ m : ℕ, ι m → Set X := fun m i ↦ t m i.1
  have hu_diam : ∀ᶠ m in atTop, ∀ i : ι m, ediam (u m i) ≤ rMesh m :=
    Eventually.of_forall fun m i ↦ ht_diam m i.1
  have hu_cov : ∀ᶠ m in atTop, S ∩ f ⁻¹' {r} ⊆ ⋃ i : ι m, u m i :=
    Eventually.of_forall fun m x hx ↦ by
      obtain ⟨k, hxk⟩ := mem_iUnion.mp (ht_cov m hx.1)
      have hne : (t m k).Nonempty := ⟨x, hxk⟩
      have hdiam_ne_top : ediam (t m k) ≠ ⊤ :=
        ne_top_of_le_ne_top (hrMesh_ne_top m) (ht_diam m k)
      have hed : edist (f hne.some) (f x) ≤ ediam (t m k) := by
        calc
          edist (f hne.some) (f x) ≤ 1 * edist hne.some x := hf hne.some x
          _ = edist hne.some x := one_mul _
          _ ≤ ediam (t m k) := edist_le_ediam_of_mem hne.some_mem hxk
      have hdist : dist (f hne.some) (f x) ≤ (ediam (t m k)).toReal := by
        rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hdiam_ne_top, ← edist_dist]
        exact hed
      have hfx : f x = r := hx.2
      have hrB : r ∈ B m k := by
        dsimp [B]
        split_ifs
        rw [Metric.mem_closedBall, dist_comm, ← hfx]
        exact hdist
      exact mem_iUnion.mpr ⟨⟨k, hrB⟩, hxk⟩
  have hle :=
    Measure.hausdorffMeasure_le_liminf_tsum s (S ∩ f ⁻¹' {r}) rMesh hrMesh_tend u hu_diam hu_cov
  have hsum_eq (m : ℕ) : (∑' i : ι m, ediam (u m i) ^ s) = G m r := by
    have hterm_eq (i : ι m) : ediam (u m i) ^ s = (B m i.1).indicator (fun _ ↦ w m i.1) r := by
      have hne : (t m i.1).Nonempty := by
        by_contra hnot
        have hmem := i.2
        dsimp [B] at hmem
        split_ifs at hmem with hpos
        · exact hnot hpos
        · exact hmem
      rw [indicator_of_mem i.2]
      dsimp [u, w]
      split_ifs
      rfl
    simp_rw [hterm_eq]
    have htsum_sub :
        (∑' i : {k : ℕ | r ∈ B m k}, (B m i.1).indicator (fun _ ↦ w m i.1) r) =
          ∑' k : ℕ, (B m k).indicator (fun _ ↦ w m k) r := by
      refine tsum_subtype_eq_of_support_subset (f := fun k ↦ (B m k).indicator (fun _ ↦ w m k) r) ?_
      intro k hk
      by_contra hnot
      exact hk (Set.indicator_of_notMem (show r ∉ B m k from hnot) _)
    exact htsum_sub
  simp_rw [hsum_eq] at hle
  rwa [hr_tend.liminf_eq] at hle

end MeasureTheory

namespace Metric

open MeasureTheory

private lemma exists_ball_frontier_hausdorffMeasure_eq_zero {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 ≤ s)
    (hX : μH[s + 1] (Set.univ : Set X) = 0) (x : X) {U : Set X} (hUo : IsOpen U)
    (hxU : x ∈ U) :
    ∃ r > 0, Metric.ball x r ⊆ U ∧ μH[s] (frontier (Metric.ball x r)) = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
  let f : X → ℝ := fun y ↦ dist x y
  have hf : LipschitzWith 1 f :=
    lipschitzWith_iff_dist_le_mul.mpr fun y z ↦ by
      simpa [f, one_mul, Real.dist_eq, dist_comm] using abs_dist_sub_le y z x
  have hvol : 0 < volume (Set.Ioo (0 : ℝ) ε) := by
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_pos]
    exact hε
  have hae : ∀ᵐ r ∂(volume : Measure ℝ), μH[s] (Set.univ ∩ f ⁻¹' {r}) = 0 :=
    MeasureTheory.hausdorffMeasure_inter_preimage_eq_zero_ae hf Set.univ hs hX
  obtain ⟨r, hr, hr0⟩ : ∃ r ∈ Set.Ioo (0 : ℝ) ε, μH[s] (Set.univ ∩ f ⁻¹' {r}) = 0 := by
    by_contra! hnot
    have h0 : volume {r | μH[s] (Set.univ ∩ f ⁻¹' {r}) ≠ 0} = 0 := ae_iff.mp hae
    exact hvol.not_ge ((measure_mono fun r hr ↦ hnot r hr).trans h0.le)
  have hfr_sub : frontier (Metric.ball x r) ⊆ Set.univ ∩ f ⁻¹' {r} := fun y hy ↦ by
    rw [Metric.isOpen_ball.frontier_eq] at hy
    refine ⟨Set.mem_univ _, ?_⟩
    have hle : dist y x ≤ r :=
      Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall hy.1)
    have hnotlt : ¬ dist y x < r := fun hlt ↦ hy.2 (Metric.mem_ball.mpr hlt)
    change dist x y = r
    rw [dist_comm]
    exact le_antisymm hle (not_lt.mp hnotlt)
  exact ⟨r, hr.1, (Metric.ball_subset_ball hr.2.le).trans hball,
    nonpos_iff_eq_zero.mp ((measure_mono hfr_sub).trans hr0.le)⟩

/-- **Szpilrajn's inductive-dimension bound**: if $\mathcal{H}^{n+1}(X) = 0$ on a metric space $X$,
then $\mathrm{ind}(X) \le n$. -/
theorem hasSmallInductiveDimensionLE_of_hausdorffMeasure_eq_zero :
    ∀ {n : ℕ} {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X],
      μH[((n + 1 : ℕ) : ℝ)] (Set.univ : Set X) = 0 → HasSmallInductiveDimensionLE X n := by
  intro n
  induction n with
  | zero =>
    intro X _ _ _ h
    rw [HasSmallInductiveDimensionLE, hasSmallInductiveDimensionLT_succ_iff]
    intro x U hUo hxU
    obtain ⟨r, hr, hball, hfr0⟩ := exists_ball_frontier_hausdorffMeasure_eq_zero
      (s := 0) le_rfl (by simpa using h) x hUo hxU
    have hemp : frontier (Metric.ball x r) = ∅ := by
      by_contra hne
      have h1 : (1 : ℝ≥0∞) ≤ μH[0] (frontier (Metric.ball x r)) :=
        MeasureTheory.Measure.one_le_hausdorffMeasure_zero_of_nonempty
          (Set.nonempty_iff_ne_empty.mpr hne)
      rw [hfr0] at h1
      exact one_ne_zero (nonpos_iff_eq_zero.mp h1)
    have : IsEmpty (frontier (Metric.ball x r)) := Set.isEmpty_coe_sort.mpr hemp
    exact ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, hball,
      hasSmallInductiveDimensionLT_zero_iff.mpr this⟩
  | succ n ih =>
    intro X _ _ _ h
    rw [HasSmallInductiveDimensionLE, hasSmallInductiveDimensionLT_succ_iff]
    intro x U hUo hxU
    obtain ⟨r, hr, hball, hfr0⟩ := exists_ball_frontier_hausdorffMeasure_eq_zero
      (s := (n + 1 : ℕ)) (Nat.cast_nonneg _) (by convert h using 2; push_cast; rfl) x hUo hxU
    have hfr_zero : μH[((n + 1 : ℕ) : ℝ)] (Set.univ : Set (frontier (Metric.ball x r))) = 0 := by
      have himg :
          μH[((n + 1 : ℕ) : ℝ)] ((Subtype.val : frontier (Metric.ball x r) → X) '' Set.univ) =
            μH[((n + 1 : ℕ) : ℝ)] (Set.univ : Set (frontier (Metric.ball x r))) :=
        isometry_subtype_coe.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg _)) _
      rw [Set.image_univ, Subtype.range_coe, hfr0] at himg
      exact himg.symm
    exact ⟨Metric.ball x r, Metric.isOpen_ball, Metric.mem_ball_self hr, hball, ih hfr_zero⟩

/-- **Szpilrajn's covering-dimension bound (measure form)**: if $\mathcal{H}^{n+1}(X) = 0$ on a
metric space $X$, then `HasCoveringDimLE X n`. -/
theorem hasCoveringDimLE_of_hausdorffMeasure_eq_zero
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    (h : μH[((n + 1 : ℕ) : ℝ)] (Set.univ : Set X) = 0) :
    HasCoveringDimLE X n := by
  have hsep : SeparableSpace X :=
    TopologicalSpace.isSeparable_univ_iff.mp
      (MeasureTheory.Measure.isSeparable_of_hausdorffMeasure_ne_top
        (by rw [h]; exact ENNReal.zero_ne_top))
  exact hasCoveringDimLE_iff_hasSmallInductiveDimensionLE.mpr
    (hasSmallInductiveDimensionLE_of_hausdorffMeasure_eq_zero h)

/-- **Szpilrajn's theorem (Hausdorff-measure form)**: if $\mathcal{H}^{n+1}(X) = 0$ on a metric
space $X$, then $\dim X \le n$. -/
theorem coveringDim_le_of_hausdorffMeasure_eq_zero
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    (h : μH[((n + 1 : ℕ) : ℝ)] (Set.univ : Set X) = 0) :
    coveringDim X ≤ n :=
  coveringDim_le_iff.mpr (hasCoveringDimLE_of_hausdorffMeasure_eq_zero h)

/-- If $\dim_{\mathcal{H}}(X) < n + 1$ on a metric space $X$, then $\mathrm{ind}(X) \le n$. -/
theorem hasSmallInductiveDimensionLE_of_dimH_lt
    {X : Type*} [MetricSpace X] {n : ℕ} (h : _root_.dimH (Set.univ : Set X) < (n + 1 : ℕ)) :
    HasSmallInductiveDimensionLE X n := by
  borelize X
  have hmeas : μH[((n + 1 : ℕ) : ℝ)] (Set.univ : Set X) = 0 := by
    convert _root_.hausdorffMeasure_of_dimH_lt (d := (n + 1 : ℕ)) (by simpa using h)
    norm_cast
  exact hasSmallInductiveDimensionLE_of_hausdorffMeasure_eq_zero hmeas

/-- **Szpilrajn's theorem (Hausdorff-dimension form)**: if $\dim_{\mathcal{H}}(X) < n + 1$ on a
metric space $X$, then $\dim X \le n$. -/
theorem coveringDim_le_of_dimH_lt
    {X : Type*} [MetricSpace X] {n : ℕ} (h : _root_.dimH (Set.univ : Set X) < (n + 1 : ℕ)) :
    coveringDim X ≤ n := by
  borelize X
  have hmeas : μH[((n + 1 : ℕ) : ℝ)] (Set.univ : Set X) = 0 := by
    convert _root_.hausdorffMeasure_of_dimH_lt (d := (n + 1 : ℕ)) (by simpa using h)
    norm_cast
  exact coveringDim_le_of_hausdorffMeasure_eq_zero hmeas

/-- **Szpilrajn's inequality**: for every metric space $X$ and $n \in \mathbb{N}$ with
$n \le \dim X$, one has $n \le \dim_{\mathcal{H}}(X)$. -/
theorem natCast_le_dimH_of_le_coveringDim
    {X : Type*} [MetricSpace X] {n : ℕ} (h : (n : WithBot ℕ∞) ≤ coveringDim X) :
    (n : ℝ≥0∞) ≤ _root_.dimH (Set.univ : Set X) := by
  cases n with
  | zero => simp
  | succ k =>
    by_contra! hlt
    have hdim : coveringDim X ≤ k := coveringDim_le_of_dimH_lt hlt
    have hle : ((k + 1 : ℕ) : WithBot ℕ∞) ≤ (k : WithBot ℕ∞) := h.trans hdim
    have hnat : k + 1 ≤ k := by exact_mod_cast hle
    omega

/-- If a metric space $X$ has infinite covering dimension, then $\dim_{\mathcal{H}}(X) = \infty$. -/
theorem dimH_eq_top_of_coveringDim_eq_top
    {X : Type*} [MetricSpace X] (h : coveringDim X = ⊤) :
    _root_.dimH (Set.univ : Set X) = ⊤ := by
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
  exact absurd (natCast_le_dimH_of_le_coveringDim (h ▸ le_top)) hn.not_ge

/-- Subtype form of Szpilrajn's theorem: if $\mathcal{H}^{n+1}(s) = 0$ for $s \subseteq X$, then
$\dim s \le n$. -/
theorem coveringDim_subtype_le_of_hausdorffMeasure_eq_zero
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] {s : Set X} {n : ℕ}
    (h : μH[((n + 1 : ℕ) : ℝ)] s = 0) :
    coveringDim s ≤ n := by
  have hs : μH[((n + 1 : ℕ) : ℝ)] (Set.univ : Set s) = 0 := by
    have himg :
        μH[((n + 1 : ℕ) : ℝ)] ((Subtype.val : s → X) '' Set.univ) =
          μH[((n + 1 : ℕ) : ℝ)] (Set.univ : Set s) :=
      isometry_subtype_coe.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg _)) _
    rw [← himg, Set.image_univ, Subtype.range_coe, h]
  exact coveringDim_le_of_hausdorffMeasure_eq_zero hs

/-- Subtype Hausdorff-dimension form of Szpilrajn's theorem: if $\dim_{\mathcal{H}}(s) < n + 1$
for $s \subseteq X$, then $\dim s \le n$. -/
theorem coveringDim_subtype_le_of_dimH_lt
    {X : Type*} [MetricSpace X] {s : Set X} {n : ℕ} (h : _root_.dimH s < (n + 1 : ℕ)) :
    coveringDim s ≤ n := by
  have himg : _root_.dimH (Set.univ : Set s) = _root_.dimH s := by
    have h1 := isometry_subtype_coe.dimH_image (Set.univ : Set s)
    simpa [Set.image_univ, Subtype.range_coe] using h1.symm
  exact coveringDim_le_of_dimH_lt (himg.symm ▸ h)

/-- Subtype form of Szpilrajn's inequality: for $s \subseteq X$ and $n \in \mathbb{N}$,
$n \le \dim s$ implies $n \le \dim_{\mathcal{H}}(s)$. -/
theorem natCast_le_dimH_of_le_coveringDim_subtype
    {X : Type*} [MetricSpace X] {s : Set X} {n : ℕ} (h : (n : WithBot ℕ∞) ≤ coveringDim s) :
    (n : ℝ≥0∞) ≤ _root_.dimH s := by
  have himg : _root_.dimH (Set.univ : Set s) = _root_.dimH s := by
    have h1 := isometry_subtype_coe.dimH_image (Set.univ : Set s)
    simpa [Set.image_univ, Subtype.range_coe] using h1.symm
  exact himg ▸ natCast_le_dimH_of_le_coveringDim h

end Metric
