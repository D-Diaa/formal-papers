/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SkorokhodSpace.SeparableMetric

/-!
# Stopped Skorokhod Path Spaces and Continuity of Path Stopping

Develops stopped càdlàg paths (`PaperLib.ProbabilityTheory.stopAt`), Borel measurability of
stopping on general separable pseudometric Borel spaces (`measurable_stopAt`), joint evaluation
measurability (`measurable_uncurry_eval`), stopped path slices `stoppedPathSlice`, the stopped
path space `StoppedPathSpace`, closedness of the stopped path graph
(`StoppedPathSpace.isClosed_range_toProd`) and slices (`isClosed_stoppedPathSlice`), closedness
of post-$\tau$ continuous paths (`isClosed_continuousOn_Ioi`), continuity of `stopAt τ` on
post-$\tau$ continuous paths (`continuousOn_stopAt_continuousOn_Ioi`), and stopped finite
measures `IsStoppedFiniteMeasure`.
-/

public section

open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Stopped Càdlàg Paths, Continuity of Stopping, and Stopped Path Spaces -/

section StopAt

variable {E : Type*} [TopologicalSpace E]

/-- Stopping a càdlàg path at time $t \in \mathbb{R}_{\ge 0}$ preserves the càdlàg property. -/
lemma isCadlag_stopAt (t : ℝ≥0) (y : SkorokhodSpace E) :
    IsCadlag (fun s : ℝ≥0 ↦ y (min s t)) where
  isRightContinuous s := by
    rcases lt_or_ge s t with hst | hts
    · change Tendsto (fun u : ℝ≥0 ↦ y (min u t)) (𝓝[>] s) (𝓝 (y (min s t)))
      rw [min_eq_left hst.le]
      refine (y.isRightContinuous s).tendsto.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hst] with u hu
      exact congrArg y (min_eq_left hu.2.le).symm
    · have hconst : Tendsto (fun _ : ℝ≥0 ↦ y t) (𝓝[>] s) (𝓝 (y (min s t))) := by
        rw [min_eq_right hts]; exact tendsto_const_nhds
      refine hconst.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact congrArg y (min_eq_right (hts.trans (le_of_lt hu))).symm
  tendsto_nhdsLT s := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with rfl | hs_pos
    · refine ⟨y (min 0 t), ?_⟩
      have hbot : (𝓝[<] (0 : ℝ≥0)) = ⊥ := by
        rw [show Iio (0 : ℝ≥0) = ∅ by ext x; simp, nhdsWithin_empty]
      rw [hbot]; exact tendsto_bot
    · rcases le_or_gt s t with hst | hts
      · obtain ⟨L, hL⟩ := y.isCadlag.tendsto_nhdsLT s
        refine ⟨L, hL.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hut : u ≤ t := le_trans (le_of_lt hu) hst
        exact congrArg y (min_eq_left hut).symm
      · refine ⟨y t, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT hts] with u hu
        exact congrArg y (min_eq_right hu.1.le).symm

/-- Stop a càdlàg path $y \in D([0, \infty), E)$ at time $t \in \mathbb{R}_{\ge 0}$, sending
$s \mapsto y(\min(s, t))$. -/
@[expose]
def stopAt (t : ℝ≥0) (y : SkorokhodSpace E) : SkorokhodSpace E :=
  ⟨fun s ↦ y (min s t), isCadlag_stopAt t y⟩

lemma stopAt_def (t : ℝ≥0) (y : SkorokhodSpace E) :
    stopAt t y = ⟨fun s ↦ y (min s t), isCadlag_stopAt t y⟩ := rfl

@[simp, grind =]
lemma stopAt_apply (t : ℝ≥0) (y : SkorokhodSpace E) (s : ℝ≥0) :
    stopAt t y s = y (min s t) := rfl

@[simp]
lemma stopAt_stopAt (s t : ℝ≥0) (y : SkorokhodSpace E) :
    stopAt t (stopAt s y) = stopAt (min s t) y := by
  ext u; simp [min_assoc, min_comm s t]

@[simp]
lemma stopAt_zero (y : SkorokhodSpace E) : stopAt 0 y = SkorokhodSpace.const (y 0) := by
  ext u; simp

@[simp]
lemma const_stopAt (t : ℝ≥0) (x : E) :
    stopAt t (SkorokhodSpace.const x) = SkorokhodSpace.const x := by
  ext u; simp

/-- Stopping a continuous path at time $t$ preserves path continuity. -/
theorem continuous_stopAt_path {t : ℝ≥0} {y : SkorokhodSpace E} (hy : Continuous y) :
    Continuous (stopAt t y) :=
  hy.comp (continuous_id.min continuous_const)

end StopAt

section ConstAndMeasurability

/-- The constant-path embedding $x \mapsto \mathrm{const}(x)$ into `SkorokhodSpace E` is
continuous for any pseudometric space $E$. -/
@[continuity, fun_prop]
theorem continuous_const_path {E : Type*} [PseudoMetricSpace E] :
    Continuous (SkorokhodSpace.const : E → SkorokhodSpace E) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine SkorokhodSpace.tendsto_of_uniformOn_Iic fun T ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy t _
  simpa [dist_comm] using Metric.mem_ball.mp hy

/-- The constant-path embedding $x \mapsto \mathrm{const}(x)$ is measurable for any pseudometric
space $E$ with opens measurable. -/
@[fun_prop]
theorem measurable_const_path {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] :
    Measurable (SkorokhodSpace.const : E → SkorokhodSpace E) :=
  continuous_const_path.measurable

/-- Stopping a càdlàg path at time $t \in \mathbb{R}_{\ge 0}$ is Borel measurable on
`SkorokhodSpace E` for any separable pseudometric Borel space $E$. -/
@[fun_prop]
theorem measurable_stopAt {E : Type*} [PseudoMetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] (t : ℝ≥0) :
    Measurable (stopAt (E := E) t) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (stopAt (E := E) t)
    (inferInstance : MeasurableSpace (SkorokhodSpace E)) ≤ _
  rw [SkorokhodSpace.instMeasurableSpace_eq_cylindricalSigmaAlgebra,
    SkorokhodSpace.cylindricalSigmaAlgebra_def, MeasurableSpace.comap_iSup]
  refine iSup_le fun s ↦ ?_
  rw [MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp
    (by simpa [Function.comp_def] using
      SkorokhodSpace.measurable_eval_of_separable (E := E) (min s t))

private noncomputable def dyadicCeil (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  (⌈(t : ℝ) * (2 : ℝ) ^ n⌉₊ : ℝ≥0) / (2 : ℝ≥0) ^ n

private lemma le_dyadicCeil (n : ℕ) (t : ℝ≥0) : t ≤ dyadicCeil n t := by
  rw [← NNReal.coe_le_coe, dyadicCeil, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_ofNat, le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

private lemma tendsto_dyadicCeil_nhdsGE (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ dyadicCeil n t) atTop (𝓝[≥] t) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, Eventually.of_forall fun n ↦ le_dyadicCeil n t⟩
  rw [← NNReal.tendsto_coe]
  have htop : Tendsto (fun n : ℕ ↦ (t : ℝ) + (1 / 2 : ℝ) ^ n) atTop (𝓝 (t : ℝ)) := by
    simpa using tendsto_const_nhds.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun n ↦ NNReal.coe_le_coe.mpr (le_dyadicCeil n t)) (fun n ↦ ?_)
  rw [dyadicCeil, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat,
    one_div, inv_pow]
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hceil : (⌈(t : ℝ) * (2 : ℝ) ^ n⌉₊ : ℝ) < (t : ℝ) * (2 : ℝ) ^ n + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  rw [div_le_iff₀ h2]
  have hmul : ((t : ℝ) + ((2 : ℝ) ^ n)⁻¹) * (2 : ℝ) ^ n = (t : ℝ) * (2 : ℝ) ^ n + 1 := by
    field_simp [h2.ne']
  linarith

/-- Joint Borel measurability of evaluation `(t, y) ↦ y t` on `ℝ≥0 × SkorokhodSpace E` for any
separable metric Borel space `E`. -/
@[fun_prop]
theorem measurable_uncurry_eval {E : Type*} [MetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] :
    Measurable (fun p : ℝ≥0 × SkorokhodSpace E ↦ p.2 p.1) := by
  have happrox : ∀ n : ℕ,
      Measurable (fun p : ℝ≥0 × SkorokhodSpace E ↦ p.2 (dyadicCeil n p.1)) := fun n ↦ by
    have hstep : Measurable (fun q : ℕ × SkorokhodSpace E ↦ q.2 ((q.1 : ℝ≥0) / (2 : ℝ≥0) ^ n)) := by
      intro s hs
      have heq : (fun q : ℕ × SkorokhodSpace E ↦ q.2 ((q.1 : ℝ≥0) / (2 : ℝ≥0) ^ n)) ⁻¹' s =
          ⋃ k : ℕ, ({k} : Set ℕ) ×ˢ {y : SkorokhodSpace E | y ((k : ℝ≥0) / (2 : ℝ≥0) ^ n) ∈ s} := by
        ext ⟨k, y⟩; simp
      rw [heq]
      exact MeasurableSet.iUnion fun k ↦
        (measurableSet_singleton k).prod (SkorokhodSpace.measurable_eval_of_separable _ hs)
    have hceil : Measurable (fun t : ℝ≥0 ↦ ⌈(t : ℝ) * (2 : ℝ) ^ n⌉₊) :=
      (Monotone.measurable fun _ _ h ↦ Nat.ceil_mono h).comp
        ((NNReal.continuous_coe.measurable).mul_const _)
    exact hstep.comp ((hceil.comp measurable_fst).prodMk measurable_snd)
  refine measurable_of_tendsto_metrizable happrox (tendsto_pi_nhds.mpr fun p ↦ ?_)
  exact (continuousWithinAt_Ioi_iff_Ici.mp (p.2.isRightContinuous p.1)).tendsto.comp
    (tendsto_dyadicCeil_nhdsGE p.1)

end ConstAndMeasurability

section StoppedSpaces

/-- The slice $D_t(\mathbb{R}_+, E) = \{y \in D([0, \infty), E) \mid y^t = y\}$ of càdlàg paths
stopped at time $t$. -/
@[expose]
def stoppedPathSlice (E : Type*) [TopologicalSpace E] (t : ℝ≥0) : Set (SkorokhodSpace E) :=
  {y | stopAt t y = y}

lemma stoppedPathSlice_def (E : Type*) [TopologicalSpace E] (t : ℝ≥0) :
    stoppedPathSlice E t = {y | stopAt t y = y} := rfl

@[simp, grind =]
lemma mem_stoppedPathSlice_iff {E : Type*} [TopologicalSpace E] (t : ℝ≥0)
    (y : SkorokhodSpace E) :
    y ∈ stoppedPathSlice E t ↔ stopAt t y = y := Iff.rfl

/-- Every constant path lies in `stoppedPathSlice E t`. -/
lemma const_mem_stoppedPathSlice {E : Type*} [TopologicalSpace E] (t : ℝ≥0) (x : E) :
    SkorokhodSpace.const x ∈ stoppedPathSlice E t :=
  const_stopAt t x

/-- Stopping any càdlàg path at $t$ places it in `stoppedPathSlice E t`. -/
lemma stopAt_mem_stoppedPathSlice {E : Type*} [TopologicalSpace E] (t : ℝ≥0)
    (y : SkorokhodSpace E) :
    stopAt t y ∈ stoppedPathSlice E t := by simp

/-- The stopped path space $\hat{E} = \{(t, y^t) \mid t \ge 0,\ y \in D([0, \infty), E)\}$
equipped with the subspace topology from $\mathbb{R}_{\ge 0} \times D([0, \infty), E)$. -/
@[ext]
structure StoppedPathSpace (E : Type*) [TopologicalSpace E] where
  /-- The time coordinate $t \in \mathbb{R}_{\ge 0}$. -/
  time : ℝ≥0
  /-- The stopped càdlàg path $y^t \in D([0, \infty), E)$. -/
  proj : SkorokhodSpace E
  /-- Stopping invariance $y^t = y$. -/
  stopped_eq : stopAt time proj = proj

namespace StoppedPathSpace

section Topology

variable {E : Type*} [PseudoMetricSpace E]

/-- Canonical embedding `(t, y^t) ↦ (t, y^t)` into `ℝ≥0 × SkorokhodSpace E`. -/
@[expose]
def toProd (p : StoppedPathSpace E) : ℝ≥0 × SkorokhodSpace E := (p.time, p.proj)

/-- Subspace topology on `StoppedPathSpace E` induced by `toProd`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (StoppedPathSpace E) :=
  TopologicalSpace.induced toProd inferInstance

/-- Borel measurable space on `StoppedPathSpace E`. -/
noncomputable instance instMeasurableSpace : MeasurableSpace (StoppedPathSpace E) :=
  borel (StoppedPathSpace E)

instance instBorelSpace : BorelSpace (StoppedPathSpace E) := ⟨rfl⟩

/-- The initial spatial embedding $x \mapsto (0, \mathrm{const}(x))$ from $E$ into
`StoppedPathSpace E`. -/
@[expose]
def ofPoint (x : E) : StoppedPathSpace E :=
  ⟨0, SkorokhodSpace.const x, by simp⟩

@[simp]
lemma time_ofPoint (x : E) : (ofPoint x).time = 0 := rfl

@[simp]
lemma proj_ofPoint (x : E) : (ofPoint x).proj = SkorokhodSpace.const x := rfl

/-- The embedding `toProd : StoppedPathSpace E → ℝ≥0 × SkorokhodSpace E` is continuous. -/
@[continuity, fun_prop]
theorem continuous_toProd : Continuous (toProd : StoppedPathSpace E → ℝ≥0 × SkorokhodSpace E) :=
  continuous_induced_dom

/-- The time coordinate `time : StoppedPathSpace E → ℝ≥0` is continuous. -/
@[continuity, fun_prop]
theorem continuous_time : Continuous (time : StoppedPathSpace E → ℝ≥0) :=
  continuous_fst.comp continuous_toProd

/-- The projection $\Pi : \hat{E} \to D([0, \infty), E)$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_proj : Continuous (proj : StoppedPathSpace E → SkorokhodSpace E) :=
  continuous_snd.comp continuous_toProd

/-- The initial spatial embedding $E \to \hat{E}$ is continuous. -/
@[continuity, fun_prop]
theorem continuous_ofPoint : Continuous (ofPoint : E → StoppedPathSpace E) :=
  continuous_induced_rng.mpr (continuous_const.prodMk continuous_const_path)

end Topology

/-- The stopped path graph `{(t, y) | stopAt t y = y}` is closed in `ℝ≥0 × SkorokhodSpace E`
for any metric space `E`. -/
theorem isClosed_range_toProd {E : Type*} [MetricSpace E] :
    IsClosed (Set.range (toProd : StoppedPathSpace E → ℝ≥0 × SkorokhodSpace E)) := by
  have hrange : Set.range (toProd : StoppedPathSpace E → ℝ≥0 × SkorokhodSpace E) =
      {p : ℝ≥0 × SkorokhodSpace E | stopAt p.1 p.2 = p.2} := by
    ext ⟨t, y⟩
    exact ⟨fun ⟨q, hq⟩ ↦ by cases hq; exact q.stopped_eq, fun h ↦ ⟨⟨t, y, h⟩, rfl⟩⟩
  rw [hrange, ← closure_eq_iff_isClosed]
  refine Subset.antisymm (fun ⟨t, y⟩ hty ↦ ?_) subset_closure
  change stopAt t y = y
  ext s
  rw [stopAt_apply]
  rcases le_or_gt s t with hst | hts
  · rw [min_eq_left hst]
  · rw [min_eq_right hts.le]
    refine dist_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg)
    rw [zero_add]
    obtain ⟨δ₁, hδ₁, hy₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp (y.isRightContinuous t)
      (ε / 4) (by positivity)
    obtain ⟨δ₂, hδ₂, hy₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp (y.isRightContinuous s)
      (ε / 4) (by positivity)
    let u : ℝ≥0 := t + Real.toNNReal (min (δ₁ / 2) ((s - t : ℝ≥0) / 2))
    let s' : ℝ≥0 := s + Real.toNNReal (δ₂ / 2)
    have hst_pos : 0 < (s : ℝ) - (t : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hts)
    have hu_coe : (u : ℝ) = (t : ℝ) + min (δ₁ / 2) (((s : ℝ) - (t : ℝ)) / 2) := by
      dsimp only [u]
      rw [NNReal.coe_add, Real.coe_toNNReal _ (le_min (by positivity) (by positivity))]
      simp [hts.le]
    have hu_gt : t < u := by
      rw [← NNReal.coe_lt_coe, hu_coe]; linarith [lt_min (half_pos hδ₁) (half_pos hst_pos)]
    have hu_dist : dist u t < δ₁ := by
      rw [NNReal.dist_eq, hu_coe, add_sub_cancel_left,
        abs_of_pos (lt_min (half_pos hδ₁) (half_pos hst_pos))]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
    have hs'_coe : (s' : ℝ) = (s : ℝ) + δ₂ / 2 := by
      dsimp only [s']; rw [NNReal.coe_add, Real.coe_toNNReal _ (by positivity)]
    have hs'_gt : s < s' := by rw [← NNReal.coe_lt_coe, hs'_coe]; linarith
    have hs'_dist : dist s' s < δ₂ := by
      rw [NNReal.dist_eq, hs'_coe, add_sub_cancel_left, abs_of_pos (half_pos hδ₂)]
      exact half_lt_self hδ₂
    let η : ℝ := min (min ((u : ℝ) - (t : ℝ)) (δ₁ - dist u t))
      (min (min ((s' : ℝ) - (s : ℝ)) (δ₂ - dist s' s)) (ε / 4))
    have hη_pos : 0 < η :=
      lt_min (lt_min (sub_pos.mpr hu_gt) (sub_pos.mpr hu_dist))
        (lt_min (lt_min (sub_pos.mpr hs'_gt) (sub_pos.mpr hs'_dist)) (by positivity))
    have hmem_nhds : (Metric.ball t η ×ˢ
        {z : SkorokhodSpace E | ∃ γ : SkorokhodSpace.TimeChange,
          SkorokhodSpace.skorokhodCostAt y z s' γ < η}) ∈ 𝓝 (t, y) := by
      rw [nhds_prod_eq]
      exact prod_mem_prod (Metric.ball_mem_nhds t hη_pos)
        ((SkorokhodSpace.nhds_hasBasis y).mem_of_mem (i := (s', η)) hη_pos)
    obtain ⟨⟨t', z⟩, ⟨ht'_ball, ⟨γ, hγ⟩⟩, hz_stop⟩ :=
      mem_closure_iff_nhds.mp hty _ hmem_nhds
    have ht'_lt_u : t' < u := by
      have h1 : |(t' : ℝ) - (t : ℝ)| < η := by
        simpa [NNReal.dist_eq] using Metric.mem_ball.mp ht'_ball
      have h2 : η ≤ (u : ℝ) - (t : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
      rw [← NNReal.coe_lt_coe]; linarith [(abs_lt.mp h1).2]
    have hu_le : u ≤ s' := by
      rw [← NNReal.coe_le_coe, hu_coe, hs'_coe]
      linarith [min_le_right (δ₁ / 2) (((s : ℝ) - (t : ℝ)) / 2), hδ₂]
    have hγu_lt : |(γ u : ℝ) - (u : ℝ)| < η :=
      ((SkorokhodSpace.abs_coe_sub_le_timeDistortion γ hu_le).trans
        (SkorokhodSpace.timeDistortion_le_skorokhodCostAt y z s' γ)).trans_lt hγ
    have hγs'_lt : |(γ s' : ℝ) - (s' : ℝ)| < η :=
      ((SkorokhodSpace.abs_coe_sub_le_timeDistortion γ le_rfl).trans
        (SkorokhodSpace.timeDistortion_le_skorokhodCostAt y z s' γ)).trans_lt hγ
    have hγu_gt_t : t < γ u := by
      rw [← NNReal.coe_lt_coe]
      have h2 : η ≤ (u : ℝ) - (t : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
      linarith [(abs_lt.mp hγu_lt).1]
    have hγu_dist : dist (γ u) t < δ₁ := by
      rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hγu_gt_t))]
      have h2 : η ≤ δ₁ - dist u t := (min_le_left _ _).trans (min_le_right _ _)
      have h3 : dist u t = (u : ℝ) - (t : ℝ) := by
        rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hu_gt))]
      linarith [(abs_lt.mp hγu_lt).2]
    have hγs'_gt_s : s < γ s' := by
      rw [← NNReal.coe_lt_coe]
      have h2 : η ≤ (s' : ℝ) - (s : ℝ) :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      linarith [(abs_lt.mp hγs'_lt).1]
    have hγs'_dist : dist (γ s') s < δ₂ := by
      rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hγs'_gt_s))]
      have h2 : η ≤ δ₂ - dist s' s :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
      have h3 : dist s' s = (s' : ℝ) - (s : ℝ) := by
        rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs'_gt))]
      linarith [(abs_lt.mp hγs'_lt).2]
    have hz_eq : z u = z s' := by
      have hz' : stopAt t' z = z := hz_stop
      have hzu : z u = z t' := by
        simpa [stopAt_apply, min_eq_right ht'_lt_u.le] using (DFunLike.congr_fun hz' u).symm
      have hzs' : z s' = z t' := by
        simpa [stopAt_apply, min_eq_right (ht'_lt_u.le.trans hu_le)] using
          (DFunLike.congr_fun hz' s').symm
      exact hzu.trans hzs'.symm
    have hd1 : dist (y t) (y (γ u)) < ε / 4 := by rw [dist_comm]; exact hy₁ hγu_gt_t hγu_dist
    have hd2 : dist (y (γ u)) (z u) < ε / 4 :=
      ((SkorokhodSpace.dist_le_distSupAt y z γ hu_le).trans
        (SkorokhodSpace.distSupAt_le_skorokhodCostAt y z s' γ)).trans_lt
          (hγ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hd3 : dist (z s') (y (γ s')) < ε / 4 := by
      rw [dist_comm]
      exact ((SkorokhodSpace.dist_le_distSupAt y z γ le_rfl).trans
        (SkorokhodSpace.distSupAt_le_skorokhodCostAt y z s' γ)).trans_lt
          (hγ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hd4 : dist (y (γ s')) (y s) < ε / 4 := hy₂ hγs'_gt_s hγs'_dist
    have htri1 : dist (y t) (y s) ≤ dist (y t) (y (γ u)) + dist (y (γ u)) (y s) :=
      dist_triangle _ _ _
    have htri2 : dist (y (γ u)) (y s) ≤ dist (y (γ u)) (z u) + dist (z u) (y s) :=
      dist_triangle _ _ _
    have htri3 : dist (z u) (y s) ≤ dist (z u) (y (γ s')) + dist (y (γ s')) (y s) :=
      dist_triangle _ _ _
    have htri4 : dist (z u) (y (γ s')) = dist (z s') (y (γ s')) := by rw [hz_eq]
    linarith

end StoppedPathSpace

/-- For any metric space $E$ and $t \in \mathbb{R}_{\ge 0}$, the stopped path slice
$D_t(\mathbb{R}_+, E)$ is closed in the Skorokhod $J_1$ topology. -/
theorem isClosed_stoppedPathSlice {E : Type*} [MetricSpace E] (t : ℝ≥0) :
    IsClosed (stoppedPathSlice E t) := by
  have heq : stoppedPathSlice E t =
      (fun y : SkorokhodSpace E ↦ (t, y)) ⁻¹'
        Set.range (StoppedPathSpace.toProd : StoppedPathSpace E → ℝ≥0 × SkorokhodSpace E) := by
    ext y
    exact ⟨fun h ↦ ⟨⟨t, y, h⟩, rfl⟩, fun ⟨q, hq⟩ ↦ by cases hq; exact q.stopped_eq⟩
  rw [heq]
  exact StoppedPathSpace.isClosed_range_toProd.preimage (continuous_const.prodMk continuous_id)

private lemma continuousAt_of_left_limit_eq {E : Type*} [MetricSpace E]
    {y : SkorokhodSpace E} {u : ℝ≥0} (hL : Tendsto y (𝓝[<] u) (𝓝 (y u))) :
    ContinuousAt y u := by
  have hge : Tendsto y (𝓝[≥] u) (𝓝 (y u)) :=
    (continuousWithinAt_Ioi_iff_Ici.mp (y.isRightContinuous u)).tendsto
  have hunion : 𝓝 u = 𝓝[<] u ⊔ 𝓝[≥] u := by
    rw [← nhdsWithin_union, Set.Iio_union_Ici, nhdsWithin_univ]
  rw [ContinuousAt, hunion]
  exact hL.sup hge

private lemma not_gt_of_jump_and_continuousOn_Ioi {E : Type*} [MetricSpace E]
    {τ u T : ℝ≥0} {y z : SkorokhodSpace E} {L : E} {δ₁ η : ℝ}
    (hL : ∀ v < u, dist v u < δ₁ → dist (y v) L < dist L (y u) / 4)
    (hz : ContinuousOn z (Set.Ioi τ)) (hδ₁ : 0 < δ₁) (hη_lt_one : η < 1)
    (hη_r : η ≤ dist L (y u) / 4) (hT : u + 1 ≤ T)
    {γ : SkorokhodSpace.TimeChange} (hγ : SkorokhodSpace.skorokhodCostAt y z T γ < η) :
    γ.symm u ≤ τ := by
  by_contra hgt
  push Not at hgt
  set w := γ.symm u
  have hγw : γ w = u := γ.apply_symm_apply u
  have hw_lt_T : w < u + 1 := by
    by_contra hge; push Not at hge
    have h1 : (γ (u + 1) : ℝ) ≤ (u : ℝ) :=
      NNReal.coe_le_coe.mpr (by simpa [hγw] using γ.monotone hge)
    have h2 : |(γ (u + 1) : ℝ) - ((u + 1 : ℝ≥0) : ℝ)| < η :=
      ((SkorokhodSpace.abs_coe_sub_le_timeDistortion γ hT).trans
        (SkorokhodSpace.timeDistortion_le_skorokhodCostAt y z T γ)).trans_lt hγ
    have h3 := (abs_lt.mp h2).1
    rw [NNReal.coe_add, NNReal.coe_one] at h3; linarith
  have hw_le_T : w ≤ T := hw_lt_T.le.trans hT
  have hr_pos : 0 < dist L (y u) := by
    have hη_pos : 0 < η := (SkorokhodSpace.skorokhodCostAt_nonneg y z T γ).trans_lt hγ
    linarith
  have hz_cont : ContinuousAt z w := hz.continuousAt (isOpen_Ioi.mem_nhds hgt)
  obtain ⟨δz, hδz, hzv⟩ :=
    Metric.continuousAt_iff.mp hz_cont (dist L (y u) / 4) (by positivity)
  obtain ⟨δγ, hδγ, hγv⟩ :=
    Metric.continuousAt_iff.mp (γ.toHomeomorph.continuous.continuousAt (x := w)) δ₁ hδ₁
  have hw_pos : (0 : ℝ) < (w : ℝ) := NNReal.coe_pos.mpr ((zero_le : (0 : ℝ≥0) ≤ τ).trans_lt hgt)
  let δ : ℝ := min (min δz δγ) (w : ℝ)
  have hδ_pos : 0 < δ := lt_min (lt_min hδz hδγ) hw_pos
  have hδ_le_w : δ ≤ (w : ℝ) := min_le_right _ _
  let v : ℝ≥0 := ⟨(w : ℝ) - δ / 2, by linarith⟩
  have hvw : v < w := by
    rw [← NNReal.coe_lt_coe]; change (w : ℝ) - δ / 2 < (w : ℝ); linarith
  have hdist_vw : dist v w < δ := by
    rw [NNReal.dist_eq]
    change |((w : ℝ) - δ / 2) - (w : ℝ)| < δ
    rw [show ((w : ℝ) - δ / 2) - (w : ℝ) = -(δ / 2) by ring, abs_neg, abs_of_pos (by positivity)]
    linarith
  have hvz : dist (z v) (z w) < dist L (y u) / 4 :=
    hzv (hdist_vw.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hvγ : dist (γ v) u < δ₁ := by
    simpa [hγw] using hγv (hdist_vw.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hd1 : dist L (y (γ v)) < dist L (y u) / 4 := by
    rw [dist_comm]; exact hL (γ v) (by simpa [hγw] using γ.strictMono hvw) hvγ
  have hd2 : dist (y (γ v)) (z v) < dist L (y u) / 4 :=
    (((SkorokhodSpace.dist_le_distSupAt y z γ (hvw.le.trans hw_le_T)).trans
      (SkorokhodSpace.distSupAt_le_skorokhodCostAt y z T γ)).trans_lt hγ).trans_le hη_r
  have hd4 : dist (z w) (y u) < dist L (y u) / 4 := by
    have h4 : dist (y (γ w)) (z w) < dist L (y u) / 4 :=
      (((SkorokhodSpace.dist_le_distSupAt y z γ hw_le_T).trans
        (SkorokhodSpace.distSupAt_le_skorokhodCostAt y z T γ)).trans_lt hγ).trans_le hη_r
    rwa [hγw, dist_comm] at h4
  have htri1 : dist L (y u) ≤ dist L (y (γ v)) + dist (y (γ v)) (y u) := dist_triangle _ _ _
  have htri2 : dist (y (γ v)) (y u) ≤ dist (y (γ v)) (z v) + dist (z v) (y u) := dist_triangle _ _ _
  have htri3 : dist (z v) (y u) ≤ dist (z v) (z w) + dist (z w) (y u) := dist_triangle _ _ _
  linarith

/-- For any metric space $E$ and $\tau \in \mathbb{R}_{\ge 0}$, the set of càdlàg paths continuous
on $(\tau, \infty)$ is closed in the Skorokhod $J_1$ topology. -/
theorem isClosed_continuousOn_Ioi {E : Type*} [MetricSpace E] (τ : ℝ≥0) :
    IsClosed {y : SkorokhodSpace E | ContinuousOn y (Set.Ioi τ)} := by
  rw [← closure_eq_iff_isClosed]
  refine Subset.antisymm (fun y hy u hu ↦ ?_) subset_closure
  refine (continuousAt_of_left_limit_eq ?_).continuousWithinAt
  obtain ⟨L, hL⟩ := y.isCadlag.tendsto_nhdsLT u
  suffices hEq : L = y u by simpa [hEq] using hL
  by_contra hne
  have hr : 0 < dist L (y u) := dist_pos.mpr hne
  obtain ⟨δ₁, hδ₁, hyL⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL (dist L (y u) / 4) (by positivity)
  have hu_sub : 0 < (u : ℝ) - (τ : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hu)
  let η : ℝ := min (min (1 / 2) (((u : ℝ) - (τ : ℝ)) / 2)) (dist L (y u) / 4)
  have hη_pos : 0 < η := lt_min (lt_min (by norm_num) (half_pos hu_sub)) (by positivity)
  rw [mem_closure_iff_nhds_basis (SkorokhodSpace.nhds_hasBasis y)] at hy
  obtain ⟨z, hz, γ, hγ⟩ := hy (u + 1, η) hη_pos
  have hw_le : γ.symm u ≤ τ :=
    not_gt_of_jump_and_continuousOn_Ioi (fun v hv hvd ↦ hyL hv hvd) hz hδ₁
      (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by norm_num))
      (min_le_right _ _) le_rfl hγ
  have hτu : τ ≤ u := le_of_lt hu
  have hw_le_T : γ.symm u ≤ u + 1 := hw_le.trans (hτu.trans le_self_add)
  have hdist : |(u : ℝ) - ((γ.symm u : ℝ≥0) : ℝ)| < η := by
    have h1 := ((SkorokhodSpace.abs_coe_sub_le_timeDistortion γ hw_le_T).trans
      (SkorokhodSpace.timeDistortion_le_skorokhodCostAt y z (u + 1) γ)).trans_lt hγ
    simpa [γ.apply_symm_apply u] using h1
  have hle_half : η ≤ ((u : ℝ) - (τ : ℝ)) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hle_tau : ((γ.symm u : ℝ≥0) : ℝ) ≤ (τ : ℝ) := NNReal.coe_le_coe.mpr hw_le
  linarith [(abs_lt.mp hdist).2]

private noncomputable def pinTimeChange (γ : SkorokhodSpace.TimeChange) (τ : ℝ≥0) :
    SkorokhodSpace.TimeChange where
  toFun s := if s ≤ γ.symm τ then γ s else τ + (s - γ.symm τ)
  invFun t := if t ≤ τ then γ.symm t else γ.symm τ + (t - τ)
  left_inv s := by
    by_cases hs : s ≤ γ.symm τ
    · have hγs : γ s ≤ τ := by simpa [γ.apply_symm_apply τ] using γ.monotone hs
      simp [hs, hγs]
    · have hnot : ¬ τ + (s - γ.symm τ) ≤ τ :=
        not_le.mpr (lt_add_of_pos_right τ (tsub_pos_of_lt (not_le.mp hs)))
      simp [hs, hnot, add_tsub_cancel_of_le (not_le.mp hs).le]
  right_inv t := by
    by_cases ht : t ≤ τ
    · simp [ht, γ.symm.monotone ht]
    · have hnot : ¬ γ.symm τ + (t - τ) ≤ γ.symm τ :=
        not_le.mpr (lt_add_of_pos_right _ (tsub_pos_of_lt (not_le.mp ht)))
      simp [ht, hnot, add_tsub_cancel_of_le (not_le.mp ht).le]
  map_rel_iff' {s₁ s₂} := by
    by_cases h1 : s₁ ≤ γ.symm τ <;> by_cases h2 : s₂ ≤ γ.symm τ
    · simp [h1, h2]
    · have hγ1 : γ s₁ ≤ τ := by simpa [γ.apply_symm_apply τ] using γ.monotone h1
      have h12 : s₁ ≤ s₂ := h1.trans (not_le.mp h2).le
      simpa [h1, h2] using iff_of_true (hγ1.trans le_self_add) h12
    · have hγ2 : γ s₂ ≤ τ := by simpa [γ.apply_symm_apply τ] using γ.monotone h2
      have hlt : τ < τ + (s₁ - γ.symm τ) := lt_add_of_pos_right τ (tsub_pos_of_lt (not_le.mp h1))
      have hnot : ¬ s₁ ≤ s₂ := not_le.mpr (h2.trans_lt (not_le.mp h1))
      simpa [h1, h2] using iff_of_false (not_le.mpr (hγ2.trans_lt hlt)) hnot
    · simpa [h1, h2] using
        (add_le_add_iff_left τ).trans (tsub_le_tsub_iff_right (not_le.mp h2).le)

private lemma pinTimeChange_apply (γ : SkorokhodSpace.TimeChange) (τ s : ℝ≥0) :
    pinTimeChange γ τ s = if s ≤ γ.symm τ then γ s else τ + (s - γ.symm τ) := rfl

/-- Stopping at time $\tau$ is continuous in the Skorokhod $J_1$ topology when restricted to paths
that are continuous on $(\tau, \infty)$ (even if they jump at or before $\tau$). -/
theorem continuousOn_stopAt_continuousOn_Ioi {E : Type*} [MetricSpace E] (τ : ℝ≥0) :
    ContinuousOn (stopAt (E := E) τ) {y : SkorokhodSpace E | ContinuousOn y (Set.Ioi τ)} := by
  intro y hy
  rw [ContinuousWithinAt, (SkorokhodSpace.nhds_hasBasis (stopAt τ y)).tendsto_right_iff]
  rintro ⟨T, ε⟩ hε
  have hpin_case : ∀ {δ₂ η : ℝ} {T₀ : ℝ≥0},
      0 < δ₂ → 0 < η → η < ε / 2 → η ≤ δ₂ → η < 1 → max T τ + 1 ≤ T₀ →
      (∀ v : ℝ≥0, τ ≤ v → dist v τ < δ₂ → dist (y v) (y τ) < ε / 4) →
      ∀ {z : SkorokhodSpace E} {γ : SkorokhodSpace.TimeChange},
        SkorokhodSpace.skorokhodCostAt y z T₀ γ < η → γ.symm τ ≤ τ →
        SkorokhodSpace.skorokhodCostAt (stopAt τ y) (stopAt τ z) T (pinTimeChange γ τ) < ε := by
    intro δ₂ η T₀ hδ₂ hη_pos hη_eps hη_δ₂ hη_one hT₀ hy_right z γ hγ hw_le
    set w := γ.symm τ with hw_def
    have hγw : γ w = τ := γ.apply_symm_apply τ
    have hτ_le_T₀ : τ ≤ T₀ := ((le_max_right T τ).trans le_self_add).trans hT₀
    have hw_le_T₀ : w ≤ T₀ := hw_le.trans hτ_le_T₀
    have hγ_time : ∀ s ≤ T₀, |(γ s : ℝ) - (s : ℝ)| < η := fun s hs ↦
      ((SkorokhodSpace.abs_coe_sub_le_timeDistortion γ hs).trans
        (SkorokhodSpace.timeDistortion_le_skorokhodCostAt y z T₀ γ)).trans_lt hγ
    have hγ_dist : ∀ s ≤ T₀, dist (y (γ s)) (z s) < η := fun s hs ↦
      ((SkorokhodSpace.dist_le_distSupAt y z γ hs).trans
        (SkorokhodSpace.distSupAt_le_skorokhodCostAt y z T₀ γ)).trans_lt hγ
    have hτw_lt : |(τ : ℝ) - (w : ℝ)| < η := by simpa [hγw] using hγ_time w hw_le_T₀
    rw [SkorokhodSpace.skorokhodCostAt_lt_iff]
    refine ⟨?_, ?_⟩
    · refine (SkorokhodSpace.timeDistortion_le (c := η) fun s hs ↦ ?_).trans_lt (by linarith)
      rw [pinTimeChange_apply, ← hw_def]
      by_cases hsw : s ≤ w
      · simp only [hsw, ↓reduceIte]
        exact (hγ_time s (hs.trans (((le_max_left T τ).trans le_self_add).trans hT₀))).le
      · simp only [hsw, ↓reduceIte]
        have heq : ((τ + (s - w) : ℝ≥0) : ℝ) - (s : ℝ) = (τ : ℝ) - (w : ℝ) := by
          rw [NNReal.coe_add, NNReal.coe_sub (not_le.mp hsw).le]; ring
        rw [heq]; exact hτw_lt.le
    · refine (SkorokhodSpace.distSupAt_le (c := 3 * ε / 4) fun s hs ↦ ?_).trans_lt
        (by linarith : 3 * ε / 4 < ε)
      rw [stopAt_apply, stopAt_apply, pinTimeChange_apply, ← hw_def]
      by_cases hsw : s ≤ w
      · simp only [hsw, ↓reduceIte]
        have hγs_le : γ s ≤ τ := by simpa [hγw] using γ.monotone hsw
        rw [min_eq_left hγs_le, min_eq_left (hsw.trans hw_le)]
        exact (hγ_dist s (hsw.trans hw_le_T₀)).le.trans (by linarith)
      · simp only [hsw, ↓reduceIte]
        rw [min_eq_right (le_self_add : τ ≤ τ + (s - w))]
        set u := min s τ
        have hu_ge : w ≤ u := le_min (not_le.mp hsw).le hw_le
        have hu_le_τ : u ≤ τ := min_le_right s τ
        have hγu_ge : τ ≤ γ u := by simpa [hγw] using γ.monotone hu_ge
        have hγu_dist : dist (γ u) τ < δ₂ := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hγu_ge))]
          have h1 : (γ u : ℝ) ≤ (γ τ : ℝ) := NNReal.coe_le_coe.mpr (γ.monotone hu_le_τ)
          linarith [(abs_lt.mp (hγ_time τ hτ_le_T₀)).2]
        have hd1 : dist (y τ) (y (γ u)) < ε / 4 := by
          rw [dist_comm]; exact hy_right (γ u) hγu_ge hγu_dist
        have hd2 : dist (y (γ u)) (z u) < η := hγ_dist u (hu_le_τ.trans hτ_le_T₀)
        have htri : dist (y τ) (z u) ≤ dist (y τ) (y (γ u)) + dist (y (γ u)) (z u) :=
          dist_triangle _ _ _
        linarith
  by_cases hcont : ContinuousAt y τ
  · obtain ⟨δ, hδ, hy_cont⟩ := Metric.continuousAt_iff.mp hcont (ε / 4) (by positivity)
    let η : ℝ := min (1 / 2) (min (δ / 2) (ε / 4))
    have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (half_pos hδ) (by positivity))
    let T₀ : ℝ≥0 := max T τ + 1
    change _ ∈ 𝓝[{y | ContinuousOn y (Set.Ioi τ)}] y
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨{z | ∃ γ, SkorokhodSpace.skorokhodCostAt y z T₀ γ < η},
      (SkorokhodSpace.nhds_hasBasis y).mem_of_mem (i := (T₀, η)) hη_pos, ?_⟩
    rintro z ⟨⟨γ, hγ⟩, _⟩
    by_cases hw : γ.symm τ ≤ τ
    · exact ⟨pinTimeChange γ τ, hpin_case hδ hη_pos
        (((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith))
        (((min_le_right _ _).trans (min_le_left _ _)).trans (half_le_self hδ.le))
        ((min_le_left _ _).trans_lt (by norm_num)) le_rfl
        (fun v _ hvd ↦ hy_cont hvd) hγ hw⟩
    · refine ⟨γ, ?_⟩
      have hγτ_le : γ τ ≤ τ := by simpa [γ.apply_symm_apply τ] using γ.monotone (not_le.mp hw).le
      have hτ_le_T₀ : τ ≤ T₀ := (le_max_right T τ).trans le_self_add
      have hT_le_T₀ : T ≤ T₀ := (le_max_left T τ).trans le_self_add
      have hγ_time : ∀ s ≤ T₀, |(γ s : ℝ) - (s : ℝ)| < η := fun s hs ↦
        ((SkorokhodSpace.abs_coe_sub_le_timeDistortion γ hs).trans
          (SkorokhodSpace.timeDistortion_le_skorokhodCostAt y z T₀ γ)).trans_lt hγ
      have hγ_dist : ∀ s ≤ T₀, dist (y (γ s)) (z s) < η := fun s hs ↦
        ((SkorokhodSpace.dist_le_distSupAt y z γ hs).trans
          (SkorokhodSpace.distSupAt_le_skorokhodCostAt y z T₀ γ)).trans_lt hγ
      have hη_eps : η ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
      have hη_δ : η ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      rw [SkorokhodSpace.skorokhodCostAt_lt_iff]
      refine ⟨(SkorokhodSpace.timeDistortion_le (c := η) fun s hs ↦
        (hγ_time s (hs.trans hT_le_T₀)).le).trans_lt (by linarith),
        (SkorokhodSpace.distSupAt_le (c := 3 * ε / 4) fun s hs ↦ ?_).trans_lt
          (by linarith : 3 * ε / 4 < ε)⟩
      rw [stopAt_apply, stopAt_apply]
      by_cases hsτ : s ≤ τ
      · rw [min_eq_left hsτ, min_eq_left ((γ.monotone hsτ).trans hγτ_le)]
        exact (hγ_dist s (hs.trans hT_le_T₀)).le.trans (by linarith)
      · rw [min_eq_right (not_le.mp hsτ).le]
        have hd_yτ_zτ : dist (y τ) (z τ) < ε / 2 := by
          have h1 : dist (γ τ) τ < δ := by
            rw [NNReal.dist_eq]; linarith [hγ_time τ hτ_le_T₀]
          have h2 : dist (y τ) (y (γ τ)) < ε / 4 := by rw [dist_comm]; exact hy_cont h1
          have h3 : dist (y (γ τ)) (z τ) < η := hγ_dist τ hτ_le_T₀
          exact (dist_triangle (y τ) (y (γ τ)) (z τ)).trans_lt (by linarith)
        have hd_left : dist (y (min (γ s) τ)) (y τ) ≤ ε / 4 := by
          by_cases hγs : γ s ≤ τ
          · rw [min_eq_left hγs]
            have hdist_γs : dist (γ s) τ < δ := by
              rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hγs))]
              have h1 := (abs_lt.mp (hγ_time τ hτ_le_T₀)).1
              have h2 : (γ τ : ℝ) ≤ (γ s : ℝ) :=
                NNReal.coe_le_coe.mpr (γ.monotone (not_le.mp hsτ).le)
              linarith
            exact (hy_cont hdist_γs).le
          · rw [min_eq_right (not_le.mp hγs).le, dist_self]; positivity
        exact (dist_triangle (y (min (γ s) τ)) (y τ) (z τ)).trans (by linarith)
  · obtain ⟨L, hL⟩ := y.isCadlag.tendsto_nhdsLT τ
    have hne : L ≠ y τ := fun hEq ↦ hcont (continuousAt_of_left_limit_eq (by simpa [hEq] using hL))
    have hr : 0 < dist L (y τ) := dist_pos.mpr hne
    obtain ⟨δ₁, hδ₁, hyL⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL (dist L (y τ) / 4) (by positivity)
    obtain ⟨δ₂, hδ₂, hyR⟩ := Metric.tendsto_nhdsWithin_nhds.mp (y.isRightContinuous τ)
      (ε / 4) (by positivity)
    let η : ℝ := min (1 / 2) (min δ₂ (min (ε / 4) (dist L (y τ) / 4)))
    have hη_pos : 0 < η :=
      lt_min (by norm_num) (lt_min hδ₂ (lt_min (by positivity) (by positivity)))
    let T₀ : ℝ≥0 := max T τ + 1
    change _ ∈ 𝓝[{y | ContinuousOn y (Set.Ioi τ)}] y
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    refine ⟨{z | ∃ γ, SkorokhodSpace.skorokhodCostAt y z T₀ γ < η},
      (SkorokhodSpace.nhds_hasBasis y).mem_of_mem (i := (T₀, η)) hη_pos, ?_⟩
    rintro z ⟨⟨γ, hγ⟩, hz⟩
    have hw_le : γ.symm τ ≤ τ :=
      not_gt_of_jump_and_continuousOn_Ioi (fun v hv hvd ↦ hyL hv hvd) hz hδ₁
        ((min_le_left _ _).trans_lt (by norm_num))
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        (add_le_add (le_max_right T τ) le_rfl) hγ
    refine ⟨pinTimeChange γ τ, hpin_case hδ₂ hη_pos
      (((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt
        (by linarith))
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans_lt (by norm_num)) le_rfl
      (fun v hv hvd ↦ ?_) hγ hw_le⟩
    rcases eq_or_lt_of_le hv with rfl | hlt
    · simpa using (by positivity : (0 : ℝ) < ε / 4)
    · exact hyR hlt hvd

/-- The property $\mu \in M^t_F(D(\mathbb{R}_+, E))$ of being a finite Borel measure on
`SkorokhodSpace E` concentrated on paths stopped at time $t \in \mathbb{R}_{\ge 0}$. -/
@[expose]
def IsStoppedFiniteMeasure {E : Type*} [PseudoMetricSpace E]
    (t : ℝ≥0) (μ : Measure (SkorokhodSpace E)) : Prop :=
  IsFiniteMeasure μ ∧ μ {y | stopAt t y ≠ y} = 0

lemma isStoppedFiniteMeasure_iff {E : Type*} [PseudoMetricSpace E]
    (t : ℝ≥0) (μ : Measure (SkorokhodSpace E)) :
    IsStoppedFiniteMeasure t μ ↔ IsFiniteMeasure μ ∧ μ {y | stopAt t y ≠ y} = 0 := Iff.rfl

/-- The zero measure belongs to $M^t_F(D(\mathbb{R}_+, E))$ for every $t \in \mathbb{R}_{\ge 0}$. -/
theorem isStoppedFiniteMeasure_zero {E : Type*} [PseudoMetricSpace E] (t : ℝ≥0) :
    IsStoppedFiniteMeasure t (0 : Measure (SkorokhodSpace E)) :=
  ⟨inferInstance, rfl⟩

/-- Pushing forward a finite Borel measure $m$ on a metric space $E$ along the constant-path
embedding `SkorokhodSpace.const` yields a measure in $M^t_F(D(\mathbb{R}_+, E))$ for every
$t \in \mathbb{R}_{\ge 0}$. -/
theorem isStoppedFiniteMeasure_map_const {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (t : ℝ≥0) {m : Measure E} [IsFiniteMeasure m] :
    IsStoppedFiniteMeasure t (m.map SkorokhodSpace.const) := by
  refine ⟨Measure.isFiniteMeasure_map m SkorokhodSpace.const, ?_⟩
  have hopen : IsOpen {y : SkorokhodSpace E | stopAt t y ≠ y} :=
    (isClosed_stoppedPathSlice t).isOpen_compl
  rw [Measure.map_apply measurable_const_path hopen.measurableSet]
  have hpre : SkorokhodSpace.const ⁻¹' {y : SkorokhodSpace E | stopAt t y ≠ y} = ∅ := by
    ext x; simp
  rw [hpre, measure_empty]

end StoppedSpaces


end PaperLib.ProbabilityTheory
