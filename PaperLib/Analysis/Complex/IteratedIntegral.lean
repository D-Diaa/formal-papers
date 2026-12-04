module

public import PaperLib.Analysis.Complex.HolomorphicForm
public import Mathlib.Topology.Germ

/-!
# Local Holomorphicity and Homotopy Invariance of Iterated Path Integrals

Chart-ball local holomorphicity and homotopy invariance of iterated path integrals of closed,
wedge-zero holomorphic `1`-forms on complex manifolds: radial iterated integrals in preferred
extended chart balls, parametric complex differentiability, subspace tensor sums, local germ
evaluation `II_Y^y₀`, and coincidence with path iterated integrals inside chart balls.

## Main declarations

* `Complex.chartBallRadius`, `Complex.chartBall`, `Complex.chartBall_def`,
  `Complex.chartBallRadius_pos`, `Complex.ball_chartBallRadius_subset`,
  `Complex.chartBall_image_eq`, `Complex.isOpen_chartBall_image`,
  `Complex.self_mem_chartBall_image`, `Complex.convex_chartBall_mem`
* `Complex.subTensorSpace`, `Complex.subTensorSpace_def`, `Complex.subTensorToFull`,
  `Complex.subTensorToFull_of`, `Complex.subTensorSpace_list_props`,
  `Complex.subTensorSpace_directSum_induction`, `Complex.subTensorSpace_zero_nontrivial`
* `Complex.iteratedIntegralChart`, `Complex.iteratedIntegralChartDeriv`,
  `Complex.iteratedIntegralChart_zero`, `Complex.hasFDerivAt_iteratedIntegralChart`,
  `Complex.iteratedIntegralList_eq_iteratedIntegralChart`
* `Complex.iteratedIntegralLocal`, `Complex.iteratedIntegralLocal_of_mem`,
  `Complex.iteratedIntegralGermFull`, `Complex.iteratedIntegralGermFull_apply`,
  `Complex.iteratedIntegralGerm`, `Complex.iteratedIntegralGerm_apply`,
  `Complex.iteratedIntegralPath_eq_iteratedIntegralLocal`,
  `Complex.iteratedIntegralList_eq_iteratedIntegralLocal`,
  `Complex.hasFDerivAt_iteratedIntegralLocal`, `Complex.iteratedIntegralGerm_nonvacuity_complex`
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff DirectSum Interval Manifold TensorProduct

noncomputable section

namespace Complex

/-! ### Chart balls -/

section ChartBall

/-- Positive radius of a convex ball inside the extended chart target centered at `y₀`. -/
def chartBallRadius (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] (y₀ : Y) : ℝ :=
  Classical.choose (Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds (I := 𝓘(ℂ, E)) y₀))

/-- Open convex ball in the preferred chart centered at `y₀` inside the chart target. -/
abbrev chartBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] (y₀ : Y) : Set E :=
  ball ((extChartAt 𝓘(ℂ, E) y₀) y₀) (chartBallRadius E y₀)

/-- Definitional unfolding of `chartBall`. -/
theorem chartBall_def (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] (y₀ : Y) :
    chartBall E y₀ = ball ((extChartAt 𝓘(ℂ, E) y₀) y₀) (chartBallRadius E y₀) := rfl

/-- The chart-ball radius `chartBallRadius E y₀` is strictly positive. -/
theorem chartBallRadius_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] (y₀ : Y) : 0 < chartBallRadius E y₀ :=
  (Classical.choose_spec (Metric.mem_nhds_iff.mp
    (extChartAt_target_mem_nhds (I := 𝓘(ℂ, E)) y₀))).1

/-- The chart ball `chartBall E y₀` is contained in the extended chart target at `y₀`. -/
theorem ball_chartBallRadius_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] (y₀ : Y) :
    chartBall E y₀ ⊆ (extChartAt 𝓘(ℂ, E) y₀).target :=
  (Classical.choose_spec (Metric.mem_nhds_iff.mp
    (extChartAt_target_mem_nhds (I := 𝓘(ℂ, E)) y₀))).2

section ChartBallGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y]

private lemma mdifferentiableAt_restrictScalars_real' {F Z : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [TopologicalSpace Z] [ChartedSpace F Z] {φ : Y → Z} {y : Y}
    (hφ : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) φ y) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) φ y := by
  have hfℂ := (mdifferentiableAt_iff φ y).mp hφ
  have hdℂ : DifferentiableAt ℂ (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, F) y φ)
      ((extChartAt 𝓘(ℂ, E) y) y) := differentiableWithinAt_univ.mp (by simpa using hfℂ.2)
  exact (mdifferentiableAt_iff φ y).mpr
    ⟨hfℂ.1, by simpa using (hdℂ.restrictScalars ℝ).differentiableWithinAt⟩

/-- Convexity of `chartBall E y₀` along real line segments. -/
theorem convex_chartBall_mem (y₀ : Y) {x₀ z : E} (hx₀ : x₀ ∈ chartBall E y₀)
    (hz : z ∈ chartBall E y₀) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    x₀ + (s : ℂ) • (z - x₀) ∈ chartBall E y₀ := by
  have heq : x₀ + (s : ℂ) • (z - x₀) = (1 - s) • x₀ + s • z := by rw [Complex.coe_smul]; module
  rw [heq]; exact convex_ball _ _ hx₀ hz (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)

/-- Characterization of the chart-ball image `(extChartAt y₀).symm '' chartBall E y₀`. -/
theorem chartBall_image_eq (y₀ : Y) :
    (extChartAt 𝓘(ℂ, E) y₀).symm '' chartBall E y₀ =
      (extChartAt 𝓘(ℂ, E) y₀).source ∩ (extChartAt 𝓘(ℂ, E) y₀) ⁻¹' chartBall E y₀ := by
  ext z; constructor
  · rintro ⟨w, hw, rfl⟩
    have hwt := ball_chartBallRadius_subset y₀ hw
    refine ⟨(extChartAt 𝓘(ℂ, E) y₀).mapsTo_symm hwt, ?_⟩
    change extChartAt 𝓘(ℂ, E) y₀ ((extChartAt 𝓘(ℂ, E) y₀).symm w) ∈ chartBall E y₀
    rwa [(extChartAt 𝓘(ℂ, E) y₀).right_inv hwt]
  · rintro ⟨hsrc, hball⟩
    exact ⟨extChartAt 𝓘(ℂ, E) y₀ z, hball, (extChartAt 𝓘(ℂ, E) y₀).left_inv hsrc⟩

/-- The manifold image of `chartBall E y₀` under `(extChartAt 𝓘(ℂ, E) y₀).symm` is open. -/
theorem isOpen_chartBall_image (y₀ : Y) :
    IsOpen ((extChartAt 𝓘(ℂ, E) y₀).symm '' chartBall E y₀) := by
  rw [chartBall_image_eq]
  exact (continuousOn_extChartAt y₀).isOpen_inter_preimage
    (isOpen_extChartAt_source y₀) isOpen_ball

/-- The center `y₀` lies in the chart-ball image
`(extChartAt 𝓘(ℂ, E) y₀).symm '' chartBall E y₀`. -/
theorem self_mem_chartBall_image (y₀ : Y) :
    y₀ ∈ (extChartAt 𝓘(ℂ, E) y₀).symm '' chartBall E y₀ := by
  rw [chartBall_image_eq]
  exact ⟨mem_extChartAt_source y₀, mem_ball_self (chartBallRadius_pos y₀)⟩

end ChartBallGeometry

end ChartBall

/-! ### Local holomorphicity and homotopy invariance in chart balls -/

section LocalHolomorphicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]

private lemma isManifold_real' : IsManifold 𝓘(ℝ, E) 1 Y :=
  (IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ω Y)).of_le le_top

/-- The `ℂ`-subspace `∑ᵢ Im((H_sub i)^⊗w) ⊆ H^⊗w`. -/
def subTensorSpace {H : Submodule ℂ (HolomorphicOneForm E Y)} {ι : Type*}
    (Hsub : ι → Submodule ℂ H) (w : ℕ) : Submodule ℂ (⨂[ℂ]^w H) :=
  ⨆ i : ι, LinearMap.range (PiTensorProduct.map fun _ : Fin w ↦ (Hsub i).subtype)

/-- Definitional unfolding of `subTensorSpace`. -/
theorem subTensorSpace_def {H : Submodule ℂ (HolomorphicOneForm E Y)} {ι : Type*}
    (Hsub : ι → Submodule ℂ H) (w : ℕ) :
    subTensorSpace Hsub w =
      ⨆ i : ι, LinearMap.range (PiTensorProduct.map fun _ : Fin w ↦ (Hsub i).subtype) := rfl

private lemma continuous_chartSeg :
    Continuous (fun p : (E × E) × ℝ ↦ p.1.1 + (p.2 : ℂ) • (p.1.2 - p.1.1)) :=
  continuous_fst.fst.add ((continuous_ofReal.comp continuous_snd).smul
    (continuous_fst.snd.sub continuous_fst.fst))

private lemma continuous_chartRay (x₀ : E) :
    Continuous (fun p : E × ℝ ↦ x₀ + (p.2 : ℂ) • (p.1 - x₀)) :=
  continuous_const.add ((continuous_ofReal.comp continuous_snd).smul
    (continuous_fst.sub continuous_const))

private lemma continuous_chartRay_pt (x₀ z : E) :
    Continuous (fun s : ℝ ↦ x₀ + (s : ℂ) • (z - x₀)) :=
  continuous_const.add (continuous_ofReal.smul continuous_const)

/-- Radial iterated integral in the preferred chart centered at `y₀`. -/
noncomputable def iteratedIntegralChart (y₀ : Y) (x₀ z : E) :
    List (HolomorphicOneForm E Y) → ℝ → ℂ
  | [], _ => 1
  | η :: rest, t => ∫ s in (0 : ℝ)..t,
      η.inChartAt y₀ (x₀ + (s : ℂ) • (z - x₀)) (z - x₀) * iteratedIntegralChart y₀ x₀ z rest s

/-- Parametric differential in `z` of `iteratedIntegralChart y₀ x₀ z ws t`. -/
noncomputable def iteratedIntegralChartDeriv (y₀ : Y) (x₀ z : E) :
    List (HolomorphicOneForm E Y) → ℝ → (E →L[ℂ] ℂ)
  | [], _ => 0
  | η :: rest, t => ((t : ℂ) * iteratedIntegralChart y₀ x₀ z rest t) •
      η.inChartAt y₀ (x₀ + (t : ℂ) • (z - x₀))

/-- Evaluating `iteratedIntegralChart` at `t = 0` yields `1` on the empty list and `0` otherwise. -/
@[simp] theorem iteratedIntegralChart_zero (y₀ : Y) (x₀ z : E)
    (ws : List (HolomorphicOneForm E Y)) :
    iteratedIntegralChart y₀ x₀ z ws 0 = if ws = [] then 1 else 0 := by
  cases ws <;> simp [iteratedIntegralChart]

private lemma continuousOn_parametric_primitive {X : Type*} [TopologicalSpace X]
    {S : Set X} {F : X → ℝ → ℂ} (hF : ContinuousOn (fun p : X × ℝ ↦ F p.1 p.2) (S ×ˢ Icc 0 1)) :
    ContinuousOn (fun p : X × ℝ ↦ ∫ s in (0 : ℝ)..p.2, F p.1 s) (S ×ˢ Icc 0 1) := by
  rintro ⟨x₀, t₀⟩ ⟨hx₀, ht₀⟩; rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  have h1 : ∀ s : Icc (0 : ℝ) 1, ∃ U ∈ 𝓝[S] x₀, ∃ r > 0,
      ∀ x ∈ U, ∀ s' ∈ ball s.1 r ∩ Icc (0 : ℝ) 1, ‖F x s' - F x₀ s'‖ < ε / 4 := fun s ↦ by
    have hca := hF (x₀, s.1) ⟨hx₀, s.2⟩
    dsimp only [ContinuousWithinAt] at hca; rw [nhdsWithin_prod_eq, Metric.tendsto_nhds] at hca
    rcases Filter.mem_prod_iff.mp (hca (ε / 8) (by positivity)) with ⟨U, hU, V, hV, hUV⟩
    rcases Metric.mem_nhdsWithin_iff.mp hV with ⟨r, hr, hVr⟩
    refine ⟨U, hU, r, hr, fun x hx s' hs' ↦ ?_⟩
    have hxs : ‖F x s' - F x₀ s.1‖ < ε / 8 := by
      simpa [dist_eq_norm] using hUV (mk_mem_prod hx (hVr hs'))
    have hx0s : ‖F x₀ s' - F x₀ s.1‖ < ε / 8 := by
      simpa [dist_eq_norm] using hUV (mk_mem_prod (mem_of_mem_nhdsWithin hx₀ hU) (hVr hs'))
    calc ‖F x s' - F x₀ s'‖ = ‖(F x s' - F x₀ s.1) - (F x₀ s' - F x₀ s.1)‖ := by ring_nf
      _ ≤ ‖F x s' - F x₀ s.1‖ + ‖F x₀ s' - F x₀ s.1‖ := norm_sub_le _ _
      _ < ε / 8 + ε / 8 := add_lt_add hxs hx0s
      _ = ε / 4 := by ring
  choose U hU r hr hF_bound using h1
  obtain ⟨K, hK_sub⟩ := isCompact_Icc.elim_finite_subcover
    (fun s : Icc (0 : ℝ) 1 ↦ ball s.1 (r s)) (fun _ ↦ isOpen_ball)
    fun s hs ↦ mem_iUnion.mpr ⟨⟨s, hs⟩, mem_ball_self (hr ⟨s, hs⟩)⟩
  have hU_inter : (⋂ s ∈ K, U s) ∈ 𝓝[S] x₀ :=
    (Filter.biInter_mem K.finite_toSet).mpr fun s _ ↦ hU s
  have hF_int : ∀ x ∈ S, IntervalIntegrable (F x) volume 0 1 := fun x hx ↦
    (hF.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
      fun _ hs ↦ ⟨hx, hs⟩).intervalIntegrable_of_Icc zero_le_one
  have ht_cont : ContinuousWithinAt (fun t ↦ ∫ s in (0 : ℝ)..t, F x₀ s) (Icc 0 1) t₀ := by
    have hcp := intervalIntegral.continuousOn_primitive_interval' (hF_int x₀ hx₀)
      (left_mem_uIcc : (0 : ℝ) ∈ [[0, 1]])
    simpa only [uIcc_of_le (zero_le_one' ℝ)] using
      hcp t₀ (by simpa [uIcc_of_le (zero_le_one' ℝ)] using ht₀)
  have h_prod : ((⋂ s ∈ K, U s) ∩ S) ×ˢ
      {t ∈ Icc (0 : ℝ) 1 | dist (∫ s in (0 : ℝ)..t, F x₀ s)
        (∫ s in (0 : ℝ)..t₀, F x₀ s) < ε / 2} ∈ 𝓝[S ×ˢ Icc (0 : ℝ) 1] (x₀, t₀) := by
    rw [nhdsWithin_prod_eq]
    exact Filter.prod_mem_prod (inter_mem hU_inter self_mem_nhdsWithin)
      (inter_mem self_mem_nhdsWithin (Metric.tendsto_nhds.mp ht_cont (ε / 2) (by positivity)))
  filter_upwards [h_prod] with ⟨x, t⟩ ⟨⟨hxU, hxS⟩, ht_icc, ht_dist⟩
  have h_unif : ∀ s' ∈ Icc (0 : ℝ) 1, ‖F x s' - F x₀ s'‖ ≤ ε / 4 := fun s' hs' ↦ by
    obtain ⟨s, hsK, hs_ball⟩ := mem_iUnion₂.mp (hK_sub hs')
    exact (hF_bound s x (mem_iInter₂.mp hxU s hsK) s' ⟨hs_ball, hs'⟩).le
  have h_int_diff : ‖(∫ s in (0 : ℝ)..t, F x s) - (∫ s in (0 : ℝ)..t, F x₀ s)‖ ≤ ε / 4 := by
    rw [← intervalIntegral.integral_sub ((hF_int x hxS).mono_set (uIcc_subset_uIcc (by simp)
        (by simpa [uIcc_of_le zero_le_one] using ht_icc)))
      ((hF_int x₀ hx₀).mono_set (uIcc_subset_uIcc (by simp)
        (by simpa [uIcc_of_le zero_le_one] using ht_icc)))]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 4) fun s hs ↦ ?_).trans
      ?_
    · rw [uIoc_of_le ht_icc.1] at hs; exact h_unif s ⟨hs.1.le, hs.2.trans ht_icc.2⟩
    · rw [sub_zero, abs_of_nonneg ht_icc.1]; exact mul_le_of_le_one_right (by positivity) ht_icc.2
  calc dist (∫ s in (0 : ℝ)..t, F x s) (∫ s in (0 : ℝ)..t₀, F x₀ s)
      ≤ ‖(∫ s in (0 : ℝ)..t, F x s) - (∫ s in (0 : ℝ)..t, F x₀ s)‖ +
        dist (∫ s in (0 : ℝ)..t, F x₀ s) (∫ s in (0 : ℝ)..t₀, F x₀ s) := by
          rw [← dist_eq_norm]; exact dist_triangle _ _ _
    _ < ε / 4 + ε / 2 := add_lt_add_of_le_of_lt h_int_diff ht_dist
    _ < ε := by linarith

private lemma continuousOn_iteratedIntegralChart (y₀ : Y) (ws : List (HolomorphicOneForm E Y)) :
    ContinuousOn (fun p : (E × E) × ℝ ↦ iteratedIntegralChart y₀ p.1.1 p.1.2 ws p.2)
      ((chartBall E y₀ ×ˢ chartBall E y₀) ×ˢ Icc 0 1) := by
  induction ws with
  | nil => exact continuousOn_const
  | cons η rest ih =>
    have hc1 : ContinuousOn (fun p : (E × E) × ℝ ↦
        η.inChartAt y₀ (p.1.1 + (p.2 : ℂ) • (p.1.2 - p.1.1)))
        ((chartBall E y₀ ×ˢ chartBall E y₀) ×ˢ Icc 0 1) :=
      (η.contDiffOn_chartExpr y₀).continuousOn.comp continuous_chartSeg.continuousOn
        fun _ hp ↦ ball_chartBallRadius_subset y₀ (convex_chartBall_mem y₀ hp.1.1 hp.1.2 hp.2)
    have hc2 : ContinuousOn (fun p : (E × E) × ℝ ↦ p.1.2 - p.1.1)
        ((chartBall E y₀ ×ˢ chartBall E y₀) ×ˢ Icc 0 1) :=
      (continuous_fst.snd.sub continuous_fst.fst).continuousOn
    exact continuousOn_parametric_primitive (X := E × E) (S := chartBall E y₀ ×ˢ chartBall E y₀)
      (F := fun p s ↦ η.inChartAt y₀ (p.1 + (s : ℂ) • (p.2 - p.1)) (p.2 - p.1) *
        iteratedIntegralChart y₀ p.1 p.2 rest s) ((hc1.clm_apply hc2).mul ih)

private lemma intervalIntegrable_chartSeg (y₀ : Y) {x₀ z : E} (hx₀ : x₀ ∈ chartBall E y₀)
    (hz : z ∈ chartBall E y₀) (η : HolomorphicOneForm E Y) :
    IntervalIntegrable (fun s : ℝ ↦ η.inChartAt y₀ (x₀ + (s : ℂ) • (z - x₀)) (z - x₀))
      volume 0 1 :=
  have hc1 : ContinuousOn (fun s : ℝ ↦ η.inChartAt y₀ (x₀ + (s : ℂ) • (z - x₀))) (Icc 0 1) :=
    (η.contDiffOn_chartExpr y₀).continuousOn.comp (continuous_chartRay_pt x₀ z).continuousOn
      fun _ hs ↦ ball_chartBallRadius_subset y₀ (convex_chartBall_mem y₀ hx₀ hz hs)
  (hc1.clm_apply continuousOn_const).intervalIntegrable_of_Icc zero_le_one

private lemma continuousOn_chartSeg_integrand (y₀ : Y) {x₀ z : E} (hx₀ : x₀ ∈ chartBall E y₀)
    (hz : z ∈ chartBall E y₀) (η : HolomorphicOneForm E Y)
    (rest : List (HolomorphicOneForm E Y)) :
    ContinuousOn (fun s : ℝ ↦ η.inChartAt y₀ (x₀ + (s : ℂ) • (z - x₀)) (z - x₀) *
      iteratedIntegralChart y₀ x₀ z rest s) (Icc 0 1) := by
  have hc1 : ContinuousOn (fun s : ℝ ↦ η.inChartAt y₀ (x₀ + (s : ℂ) • (z - x₀))) (Icc 0 1) :=
    (η.contDiffOn_chartExpr y₀).continuousOn.comp (continuous_chartRay_pt x₀ z).continuousOn
      fun _ hs ↦ ball_chartBallRadius_subset y₀ (convex_chartBall_mem y₀ hx₀ hz hs)
  have hc2 : ContinuousOn (fun s : ℝ ↦ iteratedIntegralChart y₀ x₀ z rest s) (Icc 0 1) :=
    (continuousOn_iteratedIntegralChart y₀ rest).comp
      ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (x₀, z)) _).prodMk continuousOn_id)
      fun _ hs ↦ ⟨⟨hx₀, hz⟩, hs⟩
  exact (hc1.clm_apply continuousOn_const).mul hc2

private lemma intervalIntegrable_iteratedIntegralChart (y₀ : Y) {x₀ z : E}
    (hx₀ : x₀ ∈ chartBall E y₀) (hz : z ∈ chartBall E y₀) (η : HolomorphicOneForm E Y)
    (rest : List (HolomorphicOneForm E Y)) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun s ↦ η.inChartAt y₀ (x₀ + (s : ℂ) • (z - x₀)) (z - x₀) *
      iteratedIntegralChart y₀ x₀ z rest s) volume a b :=
  ((continuousOn_chartSeg_integrand y₀ hx₀ hz η rest).intervalIntegrable_of_Icc
    zero_le_one).mono_set (uIcc_subset_uIcc (by simpa [uIcc_of_le zero_le_one] using ha)
      (by simpa [uIcc_of_le zero_le_one] using hb))

private lemma hasDerivAt_iteratedIntegralChart_right (y₀ : Y) {x₀ z : E}
    (hx₀ : x₀ ∈ chartBall E y₀) (hz : z ∈ chartBall E y₀) (η : HolomorphicOneForm E Y)
    (rest : List (HolomorphicOneForm E Y)) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ iteratedIntegralChart y₀ x₀ z (η :: rest) t)
      (η.inChartAt y₀ (x₀ + (s : ℂ) • (z - x₀)) (z - x₀) *
        iteratedIntegralChart y₀ x₀ z rest s) s :=
  have hc := continuousOn_chartSeg_integrand y₀ hx₀ hz η rest
  intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_iteratedIntegralChart y₀ hx₀ hz η rest (by norm_num : (0 : ℝ) ∈ Icc 0 1)
      (Ioo_subset_Icc_self hs))
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (hc.continuousAt (Icc_mem_nhds hs.1 hs.2))

/-- Parametric complex differentiability of `z ↦ iteratedIntegralChart y₀ x₀ z ws t`. -/
theorem hasFDerivAt_iteratedIntegralChart (y₀ : Y) :
    ∀ (ws : List (HolomorphicOneForm E Y)),
      (∀ η ∈ ws, IsClosedForm η) → ws.Pairwise WedgeZero →
      ∀ {x₀ z : E}, x₀ ∈ chartBall E y₀ → z ∈ chartBall E y₀ →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      HasFDerivAt (fun u ↦ iteratedIntegralChart y₀ x₀ u ws t)
        (iteratedIntegralChartDeriv y₀ x₀ z ws t) z
  | [], _, _, _, _, _, _, _, _ => by
    simp [iteratedIntegralChart, iteratedIntegralChartDeriv, hasFDerivAt_const]
  | η :: rest, hc, hw, x₀, z, hx₀, hz, t, ht => by
    have hη_closed : IsClosedForm η := hc η (by simp)
    have hrest_closed : ∀ η' ∈ rest, IsClosedForm η' := fun η' h' ↦ hc η' (by simp [h'])
    have hw_head : ∀ η' ∈ rest, WedgeZero η η' := (List.pairwise_cons.mp hw).1
    have hrest_w : rest.Pairwise WedgeZero := (List.pairwise_cons.mp hw).2
    let γu (u : E) (s : ℝ) : E := x₀ + (s : ℂ) • (u - x₀)
    let Lη (u : E) (s : ℝ) : E →L[ℂ] ℂ :=
      ((fderiv ℂ (η.inChartAt y₀) (γu u s)).comp ((s : ℂ) • ContinuousLinearMap.id ℂ E)).flip
        (u - x₀) + (η.inChartAt y₀ (γu u s)).comp (ContinuousLinearMap.id ℂ E)
    let F (u : E) (s : ℝ) : ℂ :=
      η.inChartAt y₀ (γu u s) (u - x₀) * iteratedIntegralChart y₀ x₀ u rest s
    let F' (u : E) (s : ℝ) : E →L[ℂ] ℂ :=
      (η.inChartAt y₀ (γu u s) (u - x₀)) • iteratedIntegralChartDeriv y₀ x₀ u rest s +
        (iteratedIntegralChart y₀ x₀ u rest s) • Lη u s
    have hγu_mem : ∀ u ∈ chartBall E y₀, ∀ s ∈ Icc (0 : ℝ) 1, γu u s ∈ chartBall E y₀ :=
      fun u hu s hs ↦ convex_chartBall_mem y₀ hx₀ hu hs
    have hF_deriv : ∀ u ∈ chartBall E y₀, ∀ s ∈ Icc (0 : ℝ) 1,
        HasFDerivAt (fun y ↦ F y s) (F' u s) u := fun u hu s hs ↦ by
      have h_inChart_at : DifferentiableAt ℂ (η.inChartAt y₀) (γu u s) :=
        ((η.contDiffOn_chartExpr y₀).differentiableOn (by simp) (γu u s)
          (ball_chartBallRadius_subset y₀ (hγu_mem u hu s hs))).differentiableAt
          ((isOpen_extChartAt_target y₀).mem_nhds
            (ball_chartBallRadius_subset y₀ (hγu_mem u hu s hs)))
      have h_lin : HasFDerivAt (fun y ↦ x₀ + (s : ℂ) • (y - x₀))
          ((s : ℂ) • ContinuousLinearMap.id ℂ E) u :=
        (((hasFDerivAt_id u).sub_const x₀).const_smul (s : ℂ)).const_add x₀
      have h_eval := (h_inChart_at.hasFDerivAt.comp u h_lin).clm_apply
        ((hasFDerivAt_id u).sub_const x₀)
      have h_rest := hasFDerivAt_iteratedIntegralChart y₀ rest hrest_closed hrest_w hx₀ hu hs
      refine (h_eval.mul h_rest).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      change η.inChartAt y₀ (γu u s) (u - x₀) * iteratedIntegralChartDeriv y₀ x₀ u rest s v +
          iteratedIntegralChart y₀ x₀ u rest s * (η.inChartAt y₀ (γu u s) v +
            fderiv ℂ (η.inChartAt y₀) (γu u s) ((s : ℂ) • v) (u - x₀)) =
        η.inChartAt y₀ (γu u s) (u - x₀) * iteratedIntegralChartDeriv y₀ x₀ u rest s v +
          iteratedIntegralChart y₀ x₀ u rest s * (fderiv ℂ (η.inChartAt y₀) (γu u s)
            ((s : ℂ) • v) (u - x₀) + η.inChartAt y₀ (γu u s) v)
      ring
    have hsub : chartBall E y₀ ×ˢ [[0, t]] ⊆ chartBall E y₀ ×ˢ Icc 0 1 := prod_mono Subset.rfl
      (by simpa [uIcc_of_le ht.1] using Icc_subset_Icc_right ht.2)
    have hc_inChart : ContinuousOn (fun p : E × ℝ ↦ η.inChartAt y₀ (γu p.1 p.2))
        (chartBall E y₀ ×ˢ Icc 0 1) :=
      (η.contDiffOn_chartExpr y₀).continuousOn.comp (continuous_chartRay x₀).continuousOn
        fun _ hp ↦ ball_chartBallRadius_subset y₀ (hγu_mem _ hp.1 _ hp.2)
    have hc_rest : ContinuousOn (fun p : E × ℝ ↦ iteratedIntegralChart y₀ x₀ p.1 rest p.2)
        (chartBall E y₀ ×ˢ Icc 0 1) :=
      (continuousOn_iteratedIntegralChart y₀ rest).comp
        ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd)
        fun _ hp ↦ ⟨⟨hx₀, hp.1⟩, hp.2⟩
    have hF₁ : ContinuousOn F.uncurry (chartBall E y₀ ×ˢ [[0, t]]) :=
      ((hc_inChart.clm_apply (continuousOn_fst.sub continuousOn_const)).mul hc_rest).mono hsub
    have hF₂ : ∀ s ∈ [[0, t]], DifferentiableOn ℂ (fun u ↦ F u s) (chartBall E y₀) :=
      fun s hs u hu ↦ by
      rw [uIcc_of_le ht.1] at hs
      exact (hF_deriv u hu s ⟨hs.1, hs.2.trans ht.2⟩).differentiableAt.differentiableWithinAt
    have hF'cont : ContinuousOn (fun p : E × ℝ ↦ F' p.1 p.2) (chartBall E y₀ ×ˢ Icc 0 1) := by
      have hfderiv_cont : ContinuousOn (fderiv ℂ (η.inChartAt y₀))
          (extChartAt 𝓘(ℂ, E) y₀).target :=
        (((η.contDiffOn_chartExpr y₀).fderivWithin (isOpen_extChartAt_target y₀).uniqueDiffOn
          (m := ω) (n := ω) (by simp)).continuousOn).congr fun w hw ↦
          (fderivWithin_of_isOpen (isOpen_extChartAt_target y₀) hw).symm
      have hc_fderiv : ContinuousOn (fun p : E × ℝ ↦ fderiv ℂ (η.inChartAt y₀) (γu p.1 p.2))
          (chartBall E y₀ ×ˢ Icc 0 1) :=
        hfderiv_cont.comp (continuous_chartRay x₀).continuousOn
          fun _ hp ↦ ball_chartBallRadius_subset y₀ (hγu_mem _ hp.1 _ hp.2)
      have hc_deriv : ContinuousOn (fun p : E × ℝ ↦
          iteratedIntegralChartDeriv y₀ x₀ p.1 rest p.2) (chartBall E y₀ ×ˢ Icc 0 1) := by
        cases rest with
        | nil => exact continuousOn_const
        | cons η' rest' =>
          have hc' : ContinuousOn (fun p : E × ℝ ↦ iteratedIntegralChart y₀ x₀ p.1 rest' p.2)
              (chartBall E y₀ ×ˢ Icc 0 1) := (continuousOn_iteratedIntegralChart y₀ rest').comp
            ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd)
            fun _ hp ↦ ⟨⟨hx₀, hp.1⟩, hp.2⟩
          have hη' : ContinuousOn (fun p : E × ℝ ↦ η'.inChartAt y₀ (γu p.1 p.2))
              (chartBall E y₀ ×ˢ Icc 0 1) :=
            (η'.contDiffOn_chartExpr y₀).continuousOn.comp (continuous_chartRay x₀).continuousOn
              fun _ hp ↦ ball_chartBallRadius_subset y₀ (hγu_mem _ hp.1 _ hp.2)
          exact (((continuous_ofReal.comp continuous_snd).continuousOn).mul hc').smul hη'
      have hc_Lη : ContinuousOn (fun p : E × ℝ ↦ Lη p.1 p.2) (chartBall E y₀ ×ˢ Icc 0 1) :=
        (((ContinuousLinearMap.flipₗᵢ ℂ E E ℂ).continuous.comp_continuousOn
          (hc_fderiv.clm_comp (((continuous_ofReal.comp continuous_snd).continuousOn).smul
            continuousOn_const))).clm_apply
          (continuousOn_fst.sub continuousOn_const)).add (hc_inChart.clm_comp continuousOn_const)
      exact ((hc_inChart.clm_apply (continuousOn_fst.sub continuousOn_const)).smul hc_deriv).add
        (hc_rest.smul hc_Lη)
    have hF₃ : ContinuousOn (fun p : E × ℝ ↦ fderiv ℂ (fun y ↦ F y p.2) p.1)
        (chartBall E y₀ ×ˢ [[0, t]]) :=
      (hF'cont.mono hsub).congr fun p hp ↦ (hF_deriv p.1 hp.1 p.2 (hsub hp).2).fderiv
    refine (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (isOpen_ball.mem_nhds hz) hF₁ hF₂ hF₃).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hF'z_int : IntervalIntegrable (F' z) volume 0 t :=
      (hF'cont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
        fun _ hs ↦ ⟨hz, hs⟩).intervalIntegrable_of_Icc zero_le_one |>.mono_set
        (uIcc_subset_uIcc (by simp) (by simpa [uIcc_of_le ht.1] using ht))
    have hF'zv_int : IntervalIntegrable (fun s ↦ F' z s v) volume 0 t :=
      (((ContinuousLinearMap.apply ℂ ℂ v).continuous.comp_continuousOn
        (hF'cont.comp (ContinuousOn.prodMk continuousOn_const continuousOn_id)
          fun _ hs ↦ ⟨hz, hs⟩)).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have h_fderiv_eq : (∫ s in (0 : ℝ)..t, fderiv ℂ (fun x ↦ F x s) z) =
        ∫ s in (0 : ℝ)..t, F' z s := intervalIntegral.integral_congr fun s hs ↦
      (hF_deriv z hz s (hsub (mk_mem_prod hz hs)).2).fderiv
    have happly : (∫ s in (0 : ℝ)..t, F' z s) v = ∫ s in (0 : ℝ)..t, F' z s v :=
      ((ContinuousLinearMap.apply ℂ ℂ v).intervalIntegral_comp_comm hF'z_int).symm
    rw [h_fderiv_eq, happly]
    let Φ : ℝ → ℂ := fun s ↦ (s : ℂ) * η.inChartAt y₀ (γu z s) v *
      iteratedIntegralChart y₀ x₀ z rest s
    have hΦ_cont : ContinuousOn Φ (Icc 0 t) := by
      have hc_z : ContinuousOn (fun s : ℝ ↦ η.inChartAt y₀ (γu z s)) (Icc 0 1) :=
        (η.contDiffOn_chartExpr y₀).continuousOn.comp (continuous_chartRay_pt x₀ z).continuousOn
          fun _ hs ↦ ball_chartBallRadius_subset y₀ (hγu_mem z hz _ hs)
      have hc_rz : ContinuousOn (fun s : ℝ ↦ iteratedIntegralChart y₀ x₀ z rest s) (Icc 0 1) :=
        (continuousOn_iteratedIntegralChart y₀ rest).comp
          ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (x₀, z)) _).prodMk continuousOn_id)
          fun _ hs ↦ ⟨⟨hx₀, hz⟩, hs⟩
      exact (((continuous_ofReal.continuousOn).mul (hc_z.clm_apply continuousOn_const)).mul
        hc_rz).mono (Icc_subset_Icc_right ht.2)
    have hΦ_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt Φ (F' z s v) s := fun s hs ↦ by
      have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hs_icc := Ioo_subset_Icc_self hs01
      have h_inChart_at := ((η.contDiffOn_chartExpr y₀).differentiableOn (by simp) (γu z s)
        (ball_chartBallRadius_subset y₀ (hγu_mem z hz s hs_icc))).differentiableAt
        ((isOpen_extChartAt_target y₀).mem_nhds
          (ball_chartBallRadius_subset y₀ (hγu_mem z hz s hs_icc)))
      have hγz_d : HasDerivAt (fun u : ℝ ↦ γu z u) (z - x₀) s := by
        simpa [γu] using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt).smul_const
          (z - x₀)).const_add x₀
      have hη_d : HasDerivAt (fun u ↦ η.inChartAt y₀ (γu z u) v)
          (fderiv ℂ (η.inChartAt y₀) (γu z s) (z - x₀) v) s :=
        ((ContinuousLinearMap.apply ℂ ℂ v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
          ((h_inChart_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hγz_d)
      have h_rest_d : HasDerivAt (fun u ↦ iteratedIntegralChart y₀ x₀ z rest u)
          (match rest with
            | [] => 0
            | η' :: rest' =>
              η'.inChartAt y₀ (γu z s) (z - x₀) * iteratedIntegralChart y₀ x₀ z rest' s) s := by
        cases rest with
        | nil => simp [iteratedIntegralChart, hasDerivAt_const]
        | cons η' rest' => exact hasDerivAt_iteratedIntegralChart_right y₀ hx₀ hz η' rest' hs01
      refine ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt.mul hη_d).mul h_rest_d).congr_deriv ?_
      have hsym := hη_closed y₀ (γu z s) (ball_chartBallRadius_subset y₀ (hγu_mem z hz s hs_icc))
        v (z - x₀)
      cases rest with
      | nil =>
        simp only [iteratedIntegralChart, iteratedIntegralChartDeriv, F', Lη, add_apply,
          smul_apply, zero_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, Complex.ofRealCLM_apply,
          Complex.ofReal_one, one_mul, mul_zero, add_zero, zero_add]
        rw [hsym]; ring
      | cons η' rest' =>
        have hw' := (hw_head η' (by simp)).inChartAt y₀ (γu z s) v (z - x₀)
        simp only [iteratedIntegralChartDeriv, F', Lη, add_apply, smul_apply, Pi.mul_apply,
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, Complex.ofRealCLM_apply,
          Complex.ofReal_one, one_mul]
        rw [hsym]
        linear_combination (s : ℂ) * iteratedIntegralChart y₀ x₀ z rest' s * hw'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hΦ_cont hΦ_deriv hF'zv_int]
    simp only [Φ, iteratedIntegralChartDeriv, γu, smul_apply, smul_eq_mul, Complex.ofReal_zero,
      zero_mul, sub_zero]
    ring

private lemma ftc_chart_piece (y₀ : Y) {φ : E → ℂ} {φ' : E → E →L[ℂ] ℂ}
    (hφ_cont : ContinuousOn φ (chartBall E y₀))
    (hφ_deriv : ∀ w ∈ chartBall E y₀, HasFDerivAt φ (φ' w) w)
    {γ : ℝ → Y} {u v : ℝ} (huv : u < v)
    (hpiece : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc u v))
    (he_mem : ∀ s ∈ Icc u v,
      γ s ∈ (extChartAt 𝓘(ℂ, E) y₀).source ∧ extChartAt 𝓘(ℂ, E) y₀ (γ s) ∈ chartBall E y₀)
    {g : ℝ → ℂ} (hg_int : IntervalIntegrable g volume u v)
    (hg_eq : ∀ s ∈ Ioo u v, MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s →
      φ' (extChartAt 𝓘(ℂ, E) y₀ (γ s)) (deriv (extChartAt 𝓘(ℂ, E) y₀ ∘ γ) s) = g s) :
    φ (extChartAt 𝓘(ℂ, E) y₀ (γ v)) - φ (extChartAt 𝓘(ℂ, E) y₀ (γ u)) = ∫ s in u..v, g s := by
  let e := extChartAt 𝓘(ℂ, E) y₀
  have hg_cont : ContinuousOn (φ ∘ (e ∘ γ)) (Icc u v) :=
    hφ_cont.comp ((continuousOn_extChartAt y₀).comp hpiece.continuousOn
      fun _ hs ↦ (he_mem _ hs).1) fun _ hs ↦ (he_mem _ hs).2
  have hg_deriv : ∀ s ∈ Ioo u v, HasDerivAt (φ ∘ (e ∘ γ)) (g s) s := fun s hs ↦ by
    have hs_icc := Ioo_subset_Icc_self hs
    have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ s :=
      (hpiece.mdifferentiableOn one_ne_zero s hs_icc).mdifferentiableAt (Icc_mem_nhds hs.1 hs.2)
    have he_md_f : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e (γ s) :=
      mdifferentiableAt_extChartAt
        ((extChartAt_source (I := 𝓘(ℂ, E)) y₀).symm ▸ (he_mem s hs_icc).1)
    have heγ_d : HasDerivAt (e ∘ γ) (deriv (e ∘ γ) s) s :=
      (((mdifferentiableAt_restrictScalars_real' he_md_f).comp s hγ_md).differentiableAt).hasDerivAt
    have hcomp := ((hφ_deriv (e (γ s)) (he_mem s hs_icc).2).restrictScalars ℝ).comp_hasDerivAt s
      heγ_d
    exact (hg_eq s hs hγ_md) ▸ hcomp
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le huv.le hg_cont hg_deriv hg_int).symm

private lemma continuousOn_iteratedIntegralChart_snd (y₀ : Y) {x₀ : E} (hx₀ : x₀ ∈ chartBall E y₀)
    (ws : List (HolomorphicOneForm E Y)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun w ↦ iteratedIntegralChart y₀ x₀ w ws t) (chartBall E y₀) :=
  (continuousOn_iteratedIntegralChart y₀ ws).comp
    ((ContinuousOn.prodMk continuousOn_const continuousOn_id).prodMk continuousOn_const)
    fun _ hw ↦ ⟨⟨hx₀, hw⟩, ht⟩

private lemma iteratedIntegralChart_cons_piece (y₀ : Y) (η : HolomorphicOneForm E Y)
    (rest : List (HolomorphicOneForm E Y)) (hc : ∀ η' ∈ η :: rest, IsClosedForm η')
    (hw : (η :: rest).Pairwise WedgeZero) {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1)
    (he_mem : ∀ s ∈ Icc (0 : ℝ) 1,
      γ s ∈ (extChartAt 𝓘(ℂ, E) y₀).source ∧ extChartAt 𝓘(ℂ, E) y₀ (γ s) ∈ chartBall E y₀)
    (ih : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → iteratedIntegralList γ rest t =
      iteratedIntegralChart y₀ (extChartAt 𝓘(ℂ, E) y₀ (γ 0))
        (extChartAt 𝓘(ℂ, E) y₀ (γ t)) rest 1)
    {u v : ℝ} (huv : u < v) (hpiece : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Icc u v))
    (hu0 : 0 ≤ u) (hv1 : v ≤ 1) :
    iteratedIntegralChart y₀ (extChartAt 𝓘(ℂ, E) y₀ (γ 0))
        (extChartAt 𝓘(ℂ, E) y₀ (γ v)) (η :: rest) 1 -
      iteratedIntegralChart y₀ (extChartAt 𝓘(ℂ, E) y₀ (γ 0))
        (extChartAt 𝓘(ℂ, E) y₀ (γ u)) (η :: rest) 1 =
      ∫ s in u..v, pathPullback γ η s * iteratedIntegralList γ rest s := by
  have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hu0, huv.le.trans hv1⟩
  have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨hu0.trans huv.le, hv1⟩
  have hsub01 : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu01.1 hv01.2
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ftc_chart_piece y₀
    (φ := fun w ↦ iteratedIntegralChart y₀ (extChartAt 𝓘(ℂ, E) y₀ (γ 0)) w (η :: rest) 1)
    (φ' := fun w ↦ iteratedIntegralChartDeriv y₀ (extChartAt 𝓘(ℂ, E) y₀ (γ 0)) w (η :: rest) 1)
    (continuousOn_iteratedIntegralChart_snd y₀ (he_mem 0 h0_mem).2 (η :: rest) h1_mem)
    (fun w hw' ↦ hasFDerivAt_iteratedIntegralChart y₀ (η :: rest) hc hw (he_mem 0 h0_mem).2 hw'
      h1_mem)
    huv hpiece (fun s hs ↦ he_mem s (hsub01 hs))
    (intervalIntegrable_iteratedList hγ η rest hu01 hv01) (fun s hs hγ_md ↦ ?_)
  have hs01 := hsub01 (Ioo_subset_Icc_self hs)
  simp only [iteratedIntegralChartDeriv, smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul,
    one_smul, add_sub_cancel]
  rw [pathPullback_eq_inChartAt y₀ η hγ_md (he_mem s hs01).1, ih hs01, mul_comm]

/-- Coincidence of `iteratedIntegralList` along a path inside the chart ball around `y₀` with
`iteratedIntegralChart`. -/
theorem iteratedIntegralList_eq_iteratedIntegralChart (y₀ : Y) {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1)
    (hball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (extChartAt 𝓘(ℂ, E) y₀).symm '' chartBall E y₀)
    (ws : List (HolomorphicOneForm E Y)) (hc : ∀ η ∈ ws, IsClosedForm η)
    (hw : ws.Pairwise WedgeZero) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedIntegralList γ ws t =
      iteratedIntegralChart y₀ (extChartAt 𝓘(ℂ, E) y₀ (γ 0))
        (extChartAt 𝓘(ℂ, E) y₀ (γ t)) ws 1 := by
  have he_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (extChartAt 𝓘(ℂ, E) y₀).source ∧
      extChartAt 𝓘(ℂ, E) y₀ (γ s) ∈ chartBall E y₀ := fun s hs ↦ by
    have h := hball s hs; rwa [chartBall_image_eq (E := E) y₀] at h
  induction ws generalizing t with
  | nil => simp [iteratedIntegralChart]
  | cons η rest ih =>
    have hrest_c : ∀ η' ∈ rest, IsClosedForm η' := fun η' h' ↦ hc η' (by simp [h'])
    have hrest_w : rest.Pairwise WedgeZero := (List.pairwise_cons.mp hw).2
    have h_piece : ∀ a b, 0 ≤ a → a < b → b ≤ 1 →
        TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ a b →
        iteratedIntegralChart y₀ (extChartAt 𝓘(ℂ, E) y₀ (γ 0))
            (extChartAt 𝓘(ℂ, E) y₀ (γ b)) (η :: rest) 1 -
          iteratedIntegralChart y₀ (extChartAt 𝓘(ℂ, E) y₀ (γ 0))
            (extChartAt 𝓘(ℂ, E) y₀ (γ a)) (η :: rest) 1 =
        ∫ s in a..b, pathPullback γ η s * iteratedIntegralList γ rest s :=
      fun a b ha hab hb hseg ↦ hseg.induction_on (P := fun u v ↦ 0 ≤ u → v ≤ 1 →
          iteratedIntegralChart y₀ (extChartAt 𝓘(ℂ, E) y₀ (γ 0))
              (extChartAt 𝓘(ℂ, E) y₀ (γ v)) (η :: rest) 1 -
            iteratedIntegralChart y₀ (extChartAt 𝓘(ℂ, E) y₀ (γ 0))
              (extChartAt 𝓘(ℂ, E) y₀ (γ u)) (η :: rest) 1 =
          ∫ s in u..v, pathPullback γ η s * iteratedIntegralList γ rest s)
        (fun u v huv hp hu hv ↦
          iteratedIntegralChart_cons_piece y₀ η rest hc hw hγ he_mem (ih hrest_c hrest_w) huv hp
            hu hv)
        (fun u v w huv hvw ih1 ih2 hu hw' ↦ by
          have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨hu, by linarith⟩
          have hv01 : v ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
          have hw01 : w ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hw'⟩
          rw [← intervalIntegral.integral_add_adjacent_intervals
              (intervalIntegrable_iteratedList hγ η rest hu01 hv01)
              (intervalIntegrable_iteratedList hγ η rest hv01 hw01),
            ← ih1 hu hv01.2, ← ih2 hv01.1 hw']; abel) ha hb
    have hg0 : iteratedIntegralChart y₀ (extChartAt 𝓘(ℂ, E) y₀ (γ 0))
        (extChartAt 𝓘(ℂ, E) y₀ (γ 0)) (η :: rest) 1 = 0 := by
      simp [iteratedIntegralChart, ContinuousLinearMap.map_zero]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [iteratedIntegralList_zero, hg0]; simp
    · have hres := h_piece 0 t le_rfl ht_pos ht.2 (hγ.mono le_rfl ht_pos ht.2)
      rw [hg0, sub_zero] at hres; simpa [iteratedIntegralList_cons] using hres.symm

private lemma iteratedIntegralChart_eq_fold (y₀ : Y) (x₀ z : E)
    (ws : List (HolomorphicOneForm E Y)) (t : ℝ) :
    iteratedIntegralChart y₀ x₀ z ws t =
      foldIntegralList (fun η s ↦ η.inChartAt y₀ (x₀ + (s : ℂ) • (z - x₀)) (z - x₀)) ws t := by
  induction ws generalizing t with
  | nil => rfl
  | cons η rest ih =>
    change ∫ s in (0 : ℝ)..t,
        η.inChartAt y₀ (x₀ + (s : ℂ) • (z - x₀)) (z - x₀) * iteratedIntegralChart y₀ x₀ z rest s =
      ∫ s in (0 : ℝ)..t,
        η.inChartAt y₀ (x₀ + (s : ℂ) • (z - x₀)) (z - x₀) * foldIntegralList _ rest s
    simp_rw [ih]

/-- Local radial iterated integral around `y₀` as a `ℂ`-linear map to `Y → ℂ`. -/
def iteratedIntegralLocal (y₀ : Y) :
    (⨁ w : ℕ, ⨂[ℂ]^w (HolomorphicOneForm E Y)) →ₗ[ℂ] (Y → ℂ) where
  toFun T z := by
    classical
    exact if hz : z ∈ (extChartAt 𝓘(ℂ, E) y₀).symm '' chartBall E y₀ then
      have hzB : (extChartAt 𝓘(ℂ, E) y₀) z ∈ chartBall E y₀ :=
        (chartBall_image_eq (E := E) y₀ ▸ hz).2
      DirectSum.toModule ℂ ℕ ℂ (fun w ↦ PiTensorProduct.lift
        { toFun := fun ws ↦ iteratedIntegralChart y₀ ((extChartAt 𝓘(ℂ, E) y₀) y₀)
            ((extChartAt 𝓘(ℂ, E) y₀) z) (List.ofFn ws) 1
          map_update_add' := fun {_} ws i η₁ η₂ ↦ by
            simp only [iteratedIntegralChart_eq_fold]
            convert foldIntegralList_ofFn_update_add
              (intervalIntegrable_chartSeg y₀ (mem_ball_self (chartBallRadius_pos y₀)) hzB)
              (fun a b s ↦ by change a.inChartAt y₀ _ _ + b.inChartAt y₀ _ _ = _; rfl)
              w ws i η₁ η₂ 1 (by norm_num)
          map_update_smul' := fun {_} ws i c η ↦ by
            simp only [iteratedIntegralChart_eq_fold, smul_eq_mul]
            convert foldIntegralList_ofFn_update_smul
              (intervalIntegrable_chartSeg y₀ (mem_ball_self (chartBallRadius_pos y₀)) hzB)
              (fun c a s ↦ by change c * a.inChartAt y₀ _ _ = _; rfl)
              w ws i c η 1 (by norm_num) }) T
    else 0
  map_add' T₁ T₂ := by classical ext z; dsimp only; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c T := by
    classical ext z; dsimp only; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- Evaluation of `iteratedIntegralLocal y₀` on a pure tensor inside the chart ball around
`y₀`. -/
theorem iteratedIntegralLocal_of_mem {y₀ z : Y}
    (hz : z ∈ (extChartAt 𝓘(ℂ, E) y₀).symm '' chartBall E y₀)
    (w : ℕ) (ws : Fin w → HolomorphicOneForm E Y) :
    iteratedIntegralLocal y₀ (DirectSum.of _ w (PiTensorProduct.tprod ℂ ws)) z =
      iteratedIntegralChart y₀ (extChartAt 𝓘(ℂ, E) y₀ y₀)
        (extChartAt 𝓘(ℂ, E) y₀ z) (List.ofFn ws) 1 := by
  classical
  simp only [iteratedIntegralLocal, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs
  change DirectSum.toModule ℂ ℕ ℂ _
      (DirectSum.lof ℂ ℕ (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm E Y)) w
        (PiTensorProduct.tprod ℂ ws)) = _
  rw [DirectSum.toModule_lof, PiTensorProduct.lift.tprod]; rfl

/-- Canonical embedding `⨁ w, subTensorSpace Hsub w →ₗ[ℂ] ⨁ w, ⨂[ℂ]^w (HolomorphicOneForm E Y)`. -/
def subTensorToFull {H : Submodule ℂ (HolomorphicOneForm E Y)} {ι : Type*}
    (Hsub : ι → Submodule ℂ H) :
    (⨁ w : ℕ, subTensorSpace Hsub w) →ₗ[ℂ] (⨁ w : ℕ, ⨂[ℂ]^w (HolomorphicOneForm E Y)) :=
  DirectSum.toModule ℂ ℕ _ fun w ↦ (DirectSum.lof ℂ ℕ _ w).comp
    ((PiTensorProduct.map fun _ : Fin w ↦ H.subtype).comp (subTensorSpace Hsub w).subtype)

/-- Evaluation of `subTensorToFull` on a degree-`w` direct-sum summand. -/
@[simp, grind =] theorem subTensorToFull_of {H : Submodule ℂ (HolomorphicOneForm E Y)}
    {ι : Type*} (Hsub : ι → Submodule ℂ H) (w : ℕ) (x : subTensorSpace Hsub w) :
    subTensorToFull Hsub (DirectSum.of (fun w ↦ subTensorSpace Hsub w) w x) =
      DirectSum.of (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm E Y)) w
        ((PiTensorProduct.map fun _ : Fin w ↦ H.subtype) (x : ⨂[ℂ]^w H)) := by
  change DirectSum.toModule ℂ ℕ _ _ (DirectSum.lof ℂ ℕ (fun w ↦ subTensorSpace Hsub w) w x) = _
  rw [DirectSum.toModule_lof]; rfl

/-- Iterated integral germ map on `⨁ w, ⨂[ℂ]^w (HolomorphicOneForm E Y)`. -/
def iteratedIntegralGermFull (y₀ : Y) :
    (⨁ w : ℕ, ⨂[ℂ]^w (HolomorphicOneForm E Y)) →ₗ[ℂ] Filter.Germ (𝓝 y₀) ℂ where
  toFun T := (iteratedIntegralLocal y₀ T : Filter.Germ (𝓝 y₀) ℂ)
  map_add' T₁ T₂ := by rw [map_add]; rfl
  map_smul' c T := by rw [map_smul]; rfl

/-- Evaluation of `iteratedIntegralGermFull y₀` as the germ of `iteratedIntegralLocal y₀`. -/
@[simp, grind =] theorem iteratedIntegralGermFull_apply (y₀ : Y)
    (T : ⨁ w : ℕ, ⨂[ℂ]^w (HolomorphicOneForm E Y)) :
    iteratedIntegralGermFull y₀ T = (iteratedIntegralLocal y₀ T : Filter.Germ (𝓝 y₀) ℂ) := rfl

/-- Iterated integral germ map `II_Y^y₀` on `⨁ w, subTensorSpace Hsub w`. -/
def iteratedIntegralGerm {H : Submodule ℂ (HolomorphicOneForm E Y)} {ι : Type*}
    (Hsub : ι → Submodule ℂ H) (y₀ : Y) :
    (⨁ w : ℕ, subTensorSpace Hsub w) →ₗ[ℂ] Filter.Germ (𝓝 y₀) ℂ :=
  (iteratedIntegralGermFull y₀).comp (subTensorToFull Hsub)

/-- Evaluation of `iteratedIntegralGerm Hsub y₀` as the germ of `iteratedIntegralLocal y₀`. -/
@[simp, grind =] theorem iteratedIntegralGerm_apply
    {H : Submodule ℂ (HolomorphicOneForm E Y)} {ι : Type*}
    (Hsub : ι → Submodule ℂ H) (y₀ : Y) (T : ⨁ w : ℕ, subTensorSpace Hsub w) :
    iteratedIntegralGerm Hsub y₀ T =
      (iteratedIntegralLocal y₀ (subTensorToFull Hsub T) : Filter.Germ (𝓝 y₀) ℂ) := rfl

/-- Forms coming from a single subspace `Hsub i` satisfy closedness and pairwise `WedgeZero`. -/
theorem subTensorSpace_list_props {H : Submodule ℂ (HolomorphicOneForm E Y)} {ι : Type*}
    {Hsub : ι → Submodule ℂ H}
    (hclosed : ∀ i, ∀ η ∈ Hsub i, IsClosedForm (η : HolomorphicOneForm E Y))
    (hwedge : ∀ i, ∀ η₁ ∈ Hsub i, ∀ η₂ ∈ Hsub i,
      WedgeZero (η₁ : HolomorphicOneForm E Y) (η₂ : HolomorphicOneForm E Y))
    {i : ι} {w : ℕ} (ws : Fin w → Hsub i) :
    (∀ η ∈ List.ofFn (fun k ↦ ((ws k : H) : HolomorphicOneForm E Y)), IsClosedForm η) ∧
    (List.ofFn (fun k ↦ ((ws k : H) : HolomorphicOneForm E Y))).Pairwise WedgeZero := by
  refine ⟨fun η hη ↦ ?_, ?_⟩
  · rw [List.mem_ofFn] at hη; rcases hη with ⟨k, rfl⟩; exact hclosed i _ (ws k).2
  · rw [List.pairwise_iff_get]; intro a b _
    simp only [List.get_eq_getElem, List.getElem_ofFn]; exact hwedge i _ (ws _).2 _ (ws _).2

/-- Induction principle for elements of `⨁ w, subTensorSpace Hsub w` via pure tensors in each
summand `Hsub i`. -/
theorem subTensorSpace_directSum_induction {H : Submodule ℂ (HolomorphicOneForm E Y)}
    {ι : Type*} {Hsub : ι → Submodule ℂ H}
    {P : (⨁ w : ℕ, subTensorSpace Hsub w) → Prop} (hzero : P 0)
    (hadd : ∀ a b, P a → P b → P (a + b))
    (hpure : ∀ (w : ℕ) (i : ι) (c : ℂ) (ws : Fin w → Hsub i)
      (hmem : c • PiTensorProduct.tprod ℂ (fun k ↦ (ws k : H)) ∈ subTensorSpace Hsub w),
      P (DirectSum.of (fun w ↦ subTensorSpace Hsub w) w
        ⟨c • PiTensorProduct.tprod ℂ (fun k ↦ (ws k : H)), hmem⟩))
    (T : ⨁ w : ℕ, subTensorSpace Hsub w) : P T := by
  classical
  induction T using DirectSum.induction_on with
  | zero => exact hzero
  | add a b ha hb => exact hadd a b ha hb
  | of w x =>
    rcases x with ⟨x, hx⟩
    have hsub : ∀ y (hy : y ∈ subTensorSpace Hsub w),
        ∃ hy' : y ∈ subTensorSpace Hsub w,
          P (DirectSum.of (fun w ↦ subTensorSpace Hsub w) w ⟨y, hy'⟩) := fun y hy ↦ by
      refine Submodule.iSup_induction (fun i ↦ LinearMap.range
        (PiTensorProduct.map fun _ : Fin w ↦ (Hsub i).subtype))
        (motive := fun y ↦ ∃ hy : y ∈ subTensorSpace Hsub w,
          P (DirectSum.of (fun w ↦ subTensorSpace Hsub w) w ⟨y, hy⟩))
        hy (fun i z hz ↦ ?_) ⟨Submodule.zero_mem _, by
          convert hzero
          exact map_zero (DirectSum.of (fun w ↦ subTensorSpace Hsub w) w)⟩
        (fun a b ⟨ha', ha⟩ ⟨hb', hb⟩ ↦ ⟨Submodule.add_mem _ ha' hb', by
          have heq : (DirectSum.of (fun w ↦ subTensorSpace Hsub w) w
              ⟨a + b, Submodule.add_mem _ ha' hb'⟩) =
              DirectSum.of _ w ⟨a, ha'⟩ + DirectSum.of _ w ⟨b, hb'⟩ := by
            rw [← map_add]; rfl
          rw [heq]; exact hadd _ _ ha hb⟩)
      rcases hz with ⟨u, rfl⟩
      induction u using PiTensorProduct.induction_on with
      | smul_tprod c ws =>
        have hmem : c • PiTensorProduct.tprod ℂ (fun k ↦ (ws k : H)) ∈ subTensorSpace Hsub w :=
          Submodule.smul_mem _ c (Submodule.mem_iSup_of_mem i ⟨PiTensorProduct.tprod ℂ ws, by simp⟩)
        refine ⟨Submodule.mem_iSup_of_mem i ⟨c • PiTensorProduct.tprod ℂ ws, rfl⟩, ?_⟩
        convert hpure w i c ws hmem using 2
        ext; simp [map_smul, PiTensorProduct.map_tprod]
      | add a b ha hb =>
        rcases ha with ⟨ha', hpa⟩; rcases hb with ⟨hb', hpb⟩
        refine ⟨Submodule.mem_iSup_of_mem i ⟨a + b, rfl⟩, ?_⟩
        have heq : (DirectSum.of (fun w ↦ subTensorSpace Hsub w) w
            ⟨(PiTensorProduct.map fun _ : Fin w ↦ (Hsub i).subtype) (a + b),
              Submodule.mem_iSup_of_mem i ⟨a + b, rfl⟩⟩) =
            DirectSum.of _ w ⟨_, ha'⟩ + DirectSum.of _ w ⟨_, hb'⟩ := by
          rw [← map_add]; congr 1; ext; simp [map_add]
        rw [heq]; exact hadd _ _ hpa hpb
    exact (hsub x hx).2

/-- For any nonempty index type `ι`, the degree-`0` subspace `subTensorSpace Hsub 0` is
nontrivial (containing the unit pure tensor `PiTensorProduct.tprod ℂ Fin.elim0`). -/
theorem subTensorSpace_zero_nontrivial {H : Submodule ℂ (HolomorphicOneForm E Y)}
    {ι : Type*} [Nonempty ι] (Hsub : ι → Submodule ℂ H) :
    Nontrivial (subTensorSpace Hsub 0) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hmem : PiTensorProduct.tprod ℂ (Fin.elim0 : Fin 0 → H) ∈ subTensorSpace Hsub 0 := by
    refine Submodule.mem_iSup_of_mem i ⟨PiTensorProduct.tprod ℂ Fin.elim0, ?_⟩
    rw [PiTensorProduct.map_tprod]; congr 1; funext k; exact Fin.elim0 k
  let ε : (⨂[ℂ]^0 H) →ₗ[ℂ] ℂ := PiTensorProduct.lift
    { toFun := fun _ ↦ 1
      map_update_add' := fun {_} _ k ↦ Fin.elim0 k
      map_update_smul' := fun {_} _ k ↦ Fin.elim0 k }
  refine ⟨⟨⟨PiTensorProduct.tprod ℂ Fin.elim0, hmem⟩, 0, fun h ↦ ?_⟩⟩
  have hval := congrArg (fun x : subTensorSpace Hsub 0 ↦ ε x.1) h
  simp [ε, PiTensorProduct.lift.tprod] at hval

/-- Homotopy invariance in a chart ball around `y₀`. -/
theorem iteratedIntegralPath_eq_iteratedIntegralLocal {H : Submodule ℂ (HolomorphicOneForm E Y)}
    {ι : Type*} {Hsub : ι → Submodule ℂ H}
    (hclosed : ∀ i, ∀ η ∈ Hsub i, IsClosedForm (η : HolomorphicOneForm E Y))
    (hwedge : ∀ i, ∀ η₁ ∈ Hsub i, ∀ η₂ ∈ Hsub i,
      WedgeZero (η₁ : HolomorphicOneForm E Y) (η₂ : HolomorphicOneForm E Y))
    (y₀ : Y) {γ : ℝ → Y} (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1)
    (hγ0 : γ 0 = y₀)
    (hball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (extChartAt 𝓘(ℂ, E) y₀).symm '' chartBall E y₀)
    (T : ⨁ w : ℕ, subTensorSpace Hsub w) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedIntegralPath hγ ht (DirectSum.toModule ℂ ℕ _ (fun w ↦
      (DirectSum.lof ℂ ℕ _ w).comp (subTensorSpace Hsub w).subtype) T) =
      iteratedIntegralLocal y₀ (subTensorToFull Hsub T) (γ t) := by
  refine subTensorSpace_directSum_induction
    (P := fun T ↦ iteratedIntegralPath hγ ht (DirectSum.toModule ℂ ℕ _ (fun w ↦
      (DirectSum.lof ℂ ℕ _ w).comp (subTensorSpace Hsub w).subtype) T) =
      iteratedIntegralLocal y₀ (subTensorToFull Hsub T) (γ t))
    (by simp)
    (fun a b ha hb ↦ by rw [map_add, map_add, map_add, map_add, Pi.add_apply, ha, hb])
    (fun w i c ws hmem ↦ ?_) T
  obtain ⟨hws_c, hws_w⟩ := subTensorSpace_list_props hclosed hwedge ws
  have h1 : (DirectSum.toModule ℂ ℕ (⨁ w : ℕ, ⨂[ℂ]^w H) (fun w ↦
      (DirectSum.lof ℂ ℕ _ w).comp (subTensorSpace Hsub w).subtype))
      (DirectSum.of (fun w ↦ subTensorSpace Hsub w) w
        ⟨c • PiTensorProduct.tprod ℂ (fun k ↦ (ws k : H)), hmem⟩) =
      c • DirectSum.of (fun w ↦ ⨂[ℂ]^w H) w (PiTensorProduct.tprod ℂ fun k ↦ (ws k : H)) := by
    change DirectSum.toModule ℂ ℕ _ _ (DirectSum.lof ℂ ℕ _ w _) = _
    rw [DirectSum.toModule_lof]; simp [map_smul]; rfl
  have h2 : subTensorToFull Hsub (DirectSum.of (fun w ↦ subTensorSpace Hsub w) w
        ⟨c • PiTensorProduct.tprod ℂ (fun k ↦ (ws k : H)), hmem⟩) =
      c • DirectSum.of (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm E Y)) w
        (PiTensorProduct.tprod ℂ fun k ↦ ((ws k : H) : HolomorphicOneForm E Y)) := by
    rw [subTensorToFull_of]
    change DirectSum.lof ℂ ℕ (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm E Y)) w _ =
      c • DirectSum.lof ℂ ℕ (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm E Y)) w _
    simp [map_smul, PiTensorProduct.map_tprod]
  rw [h1, h2, map_smul, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    iteratedIntegralPath_of, iteratedIntegralLocal_of_mem (hball t ht),
    iteratedIntegralList_eq_iteratedIntegralChart y₀ hγ hball _ hws_c hws_w ht, hγ0]

/-- List-level homotopy invariance inside a chart ball around `y₀`. -/
theorem iteratedIntegralList_eq_iteratedIntegralLocal (y₀ : Y) {γ : ℝ → Y}
    (hγ : TauCeti.Manifold.IsPiecewiseContMDiffOn 𝓘(ℝ, E) 1 γ 0 1) (hγ0 : γ 0 = y₀)
    (hball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (extChartAt 𝓘(ℂ, E) y₀).symm '' chartBall E y₀)
    (ws : List (HolomorphicOneForm E Y)) (hc : ∀ η ∈ ws, IsClosedForm η)
    (hw : ws.Pairwise WedgeZero) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    iteratedIntegralList γ ws t = iteratedIntegralLocal y₀
      (DirectSum.of _ ws.length (PiTensorProduct.tprod ℂ fun i ↦ ws[i])) (γ t) := by
  rw [iteratedIntegralLocal_of_mem (hball t ht),
    iteratedIntegralList_eq_iteratedIntegralChart y₀ hγ hball ws hc hw ht, hγ0]; simp

/-- Local holomorphicity of `iteratedIntegralLocal` on the chart ball around `y₀`. -/
theorem hasFDerivAt_iteratedIntegralLocal {H : Submodule ℂ (HolomorphicOneForm E Y)}
    {ι : Type*} {Hsub : ι → Submodule ℂ H}
    (hclosed : ∀ i, ∀ η ∈ Hsub i, IsClosedForm (η : HolomorphicOneForm E Y))
    (hwedge : ∀ i, ∀ η₁ ∈ Hsub i, ∀ η₂ ∈ Hsub i,
      WedgeZero (η₁ : HolomorphicOneForm E Y) (η₂ : HolomorphicOneForm E Y))
    (y₀ : Y) (T : ⨁ w : ℕ, subTensorSpace Hsub w) :
    DifferentiableOn ℂ (fun u ↦ iteratedIntegralLocal y₀ (subTensorToFull Hsub T)
      ((extChartAt 𝓘(ℂ, E) y₀).symm u)) (chartBall E y₀) := by
  let e := extChartAt 𝓘(ℂ, E) y₀
  refine subTensorSpace_directSum_induction
    (P := fun T ↦ DifferentiableOn ℂ (fun u ↦ iteratedIntegralLocal y₀
      (subTensorToFull Hsub T) (e.symm u)) (chartBall E y₀))
    (by simp [differentiableOn_const])
    (fun a b ha hb ↦ by
      have : (fun u ↦ iteratedIntegralLocal y₀ (subTensorToFull Hsub (a + b)) (e.symm u)) =
          (fun u ↦ iteratedIntegralLocal y₀ (subTensorToFull Hsub a) (e.symm u) +
            iteratedIntegralLocal y₀ (subTensorToFull Hsub b) (e.symm u)) := by
        ext u; simp only [map_add, Pi.add_apply]
      rw [this]; exact ha.add hb)
    (fun w i c ws hmem ↦ ?_) T
  obtain ⟨hws_c, hws_w⟩ := subTensorSpace_list_props hclosed hwedge ws
  have h2 : subTensorToFull Hsub (DirectSum.of (fun w ↦ subTensorSpace Hsub w) w
        ⟨c • PiTensorProduct.tprod ℂ (fun k ↦ (ws k : H)), hmem⟩) =
      c • DirectSum.of (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm E Y)) w
        (PiTensorProduct.tprod ℂ fun k ↦ ((ws k : H) : HolomorphicOneForm E Y)) := by
    rw [subTensorToFull_of]
    change DirectSum.lof ℂ ℕ (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm E Y)) w _ =
      c • DirectSum.lof ℂ ℕ (fun w ↦ ⨂[ℂ]^w (HolomorphicOneForm E Y)) w _
    simp [map_smul, PiTensorProduct.map_tprod]
  have heq : EqOn (fun u ↦ iteratedIntegralLocal y₀ (subTensorToFull Hsub
        (DirectSum.of (fun w ↦ subTensorSpace Hsub w) w
          ⟨c • PiTensorProduct.tprod ℂ (fun k ↦ (ws k : H)), hmem⟩)) (e.symm u))
      (fun u ↦ c * iteratedIntegralChart y₀ (e y₀) u
        (List.ofFn fun k ↦ ((ws k : H) : HolomorphicOneForm E Y)) 1) (chartBall E y₀) := by
    intro u hu; dsimp only
    rw [h2, map_smul, Pi.smul_apply, smul_eq_mul,
      iteratedIntegralLocal_of_mem ⟨u, hu, rfl⟩,
      e.right_inv (ball_chartBallRadius_subset y₀ hu)]
  refine (DifferentiableOn.const_mul (fun u hu ↦ ?_) c).congr heq
  exact (hasFDerivAt_iteratedIntegralChart y₀ _ hws_c hws_w
    (mem_ball_self (chartBallRadius_pos y₀)) hu
    (by norm_num : (1 : ℝ) ∈ Icc 0 1)).differentiableAt.differentiableWithinAt

end LocalHolomorphicity

/-- Non-vacuity witness on `ℂ`: with `H = span {dzForm}` and `Hsub _ = ⊤`, all closedness and
wedge-zero hypotheses hold and `iteratedIntegralGerm Hsub 0` maps the degree-`0` unit to the
nonzero germ `1`. -/
theorem iteratedIntegralGerm_nonvacuity_complex :
    let H : Submodule ℂ (HolomorphicOneForm ℂ ℂ) := Submodule.span ℂ {dzForm}
    let Hsub : Unit → Submodule ℂ H := fun _ ↦ ⊤
    (∀ i, ∀ η ∈ Hsub i, IsClosedForm (η : HolomorphicOneForm ℂ ℂ)) ∧
    (∀ i, ∀ η₁ ∈ Hsub i, ∀ η₂ ∈ Hsub i,
      WedgeZero (η₁ : HolomorphicOneForm ℂ ℂ) (η₂ : HolomorphicOneForm ℂ ℂ)) ∧
    ∃ T : ⨁ w : ℕ, subTensorSpace Hsub w,
      iteratedIntegralGerm Hsub (0 : ℂ) T = (1 : Filter.Germ (𝓝 (0 : ℂ)) ℂ) ∧
        iteratedIntegralGerm Hsub (0 : ℂ) T ≠ 0 := by
  intro H Hsub
  have hclosed : ∀ i, ∀ η ∈ Hsub i, IsClosedForm (η : HolomorphicOneForm ℂ ℂ) := fun _ η _ ↦
    isClosedForm_of_finrank_le_one (E := ℂ) (by simp) η.1
  have hwedge : ∀ i, ∀ η₁ ∈ Hsub i, ∀ η₂ ∈ Hsub i,
      WedgeZero (η₁ : HolomorphicOneForm ℂ ℂ) (η₂ : HolomorphicOneForm ℂ ℂ) :=
    fun _ η₁ _ η₂ _ ↦ wedgeZero_of_finrank_le_one (E := ℂ) (by simp) η₁.1 η₂.1
  have hmem : PiTensorProduct.tprod ℂ (Fin.elim0 : Fin 0 → H) ∈ subTensorSpace Hsub 0 := by
    refine Submodule.mem_iSup_of_mem () ⟨PiTensorProduct.tprod ℂ Fin.elim0, ?_⟩
    rw [PiTensorProduct.map_tprod]; congr 1; funext k; exact Fin.elim0 k
  let T : ⨁ w : ℕ, subTensorSpace Hsub w :=
    DirectSum.of (fun w ↦ subTensorSpace Hsub w) 0 ⟨PiTensorProduct.tprod ℂ Fin.elim0, hmem⟩
  have hT : iteratedIntegralGerm Hsub (0 : ℂ) T = (1 : Filter.Germ (𝓝 (0 : ℂ)) ℂ) := by
    rw [iteratedIntegralGerm_apply, subTensorToFull_of]
    have heq : (PiTensorProduct.map fun _ : Fin 0 ↦ H.subtype)
        (PiTensorProduct.tprod ℂ (Fin.elim0 : Fin 0 → H)) =
        PiTensorProduct.tprod ℂ (Fin.elim0 : Fin 0 → HolomorphicOneForm ℂ ℂ) := by
      rw [PiTensorProduct.map_tprod]; congr 1; funext k; exact Fin.elim0 k
    rw [heq]
    refine Filter.Germ.coe_eq.mpr ?_
    filter_upwards [(isOpen_chartBall_image (E := ℂ) (0 : ℂ)).mem_nhds
      (self_mem_chartBall_image (0 : ℂ))] with z hz
    rw [iteratedIntegralLocal_of_mem hz]
    simp [iteratedIntegralChart]
  refine ⟨hclosed, hwedge, T, hT, ?_⟩
  rw [hT]
  intro hzero
  obtain ⟨_, hz⟩ := (Filter.Germ.coe_eq.mp hzero).exists
  exact one_ne_zero hz

end Complex
