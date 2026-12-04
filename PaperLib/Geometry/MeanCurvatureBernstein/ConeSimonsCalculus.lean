module

public import PaperLib.Geometry.MeanCurvatureBernstein.SmoothConeCharts
import TauCeti.Analysis.BoundedVariation.BlowUp

/-!
# Intrinsic Differential Geometry on Smooth Minimal Cones

This module builds the chart-independent intrinsic calculus on the regular locus of a perimeter
minimizer and establishes scaling identities on smooth minimal cones:

1. **Intrinsic second fundamental form (`smoothSecondFFNormSq`)**: chart-independent definition
   and smoothness (`chart_secondFFNormSq_eq`, `smoothSecondFFNormSq_chart_map`,
   `contDiffOn_smoothSecondFFNormSq_comp_map`), plus centered chart construction at any reduced
   boundary point (`exists_smoothMinimalChart_centered_at_reducedBoundary`).
2. **Chart-independent integration by parts and surface Laplacian**:
   `chart_integral_graphLaplacian_mul` and `graphLaplacian_chart_eq` prove that the scaled Beltrami
   Laplacian `c.scale⁻¹ ^ 2 * graphLaplacian c.fn (G ∘ c.map) y` is independent of the chart.
3. **Smooth minimal cones (`IsSmoothMinimalCone`) and scaling**: rescaled charts
   `SmoothMinimalChart.smul`, homogeneity of `outerNormal` and `smoothSecondFFNormSq`, and
   orthogonality `⟪z, outerNormal volume ⊤ C z⟫ = 0`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set Topology TopologicalSpace
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace symmDiff

namespace TauCeti

open PaperLib.Geometry.MeanCurvatureBernstein
open PaperLib.Geometry.MeasureTheory

section IntrinsicSecondFF

variable {m : ℕ} {s : Set (EuclideanSpace ℝ (Fin (m + 1)))}

/-- The chart map `c.map` is `C⁴` on `ball 0 c.radius`. -/
lemma SmoothMinimalChart.contDiffOn_map (c : SmoothMinimalChart s) :
    ContDiffOn ℝ 4 c.map (ball 0 c.radius) := by
  have heq : c.map = fun y ↦ c.base + c.scale • c.rot (graphSplitCLE m (y, c.fn y)) :=
    funext fun y ↦ by rw [c.map_eq, graphSplitCLE_eq_graphImmersion]
  rw [heq]
  have h1 : ContDiffOn ℝ 4 (fun y ↦ (y, c.fn y)) (ball 0 c.radius) :=
    contDiffOn_id.prodMk c.contDiff
  have h2 : ContDiff ℝ 4 (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦
      c.base + c.scale • c.rot (graphSplitCLE m p)) :=
    contDiff_const.add
      ((c.rot.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
        (graphSplitCLE m).toContinuousLinearMap.contDiff).const_smul c.scale)
  exact h2.comp_contDiffOn h1

/-- The horizontal chart coordinate `c.coord` is `C^∞` on `ℝ^{m+1}`. -/
lemma SmoothMinimalChart.contDiff_coord (c : SmoothMinimalChart s) :
    ContDiff ℝ (∞ : WithTop ℕ∞) c.coord := by
  have hsimInv : ContDiff ℝ (∞ : WithTop ℕ∞) c.simInv := by
    have heq : c.simInv = fun z ↦ c.rot.symm (c.scale⁻¹ • (z - c.base)) :=
      funext fun z ↦ c.simInv_eq z
    rw [heq]
    exact c.rot.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      ((contDiff_id.sub contDiff_const).const_smul c.scale⁻¹)
  have hcoord : c.coord = fun z ↦ projInit m (c.simInv z) := funext fun z ↦ c.coord_eq z
  rw [hcoord]
  exact (projInit m).contDiff.comp hsimInv

/-- Every point of `perimeterSupport ⊤ s ∩ c.openDom` is recovered by `c.map ∘ c.coord`. -/
lemma SmoothMinimalChart.map_coord_eq (c : SmoothMinimalChart s)
    {z : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ perimeterSupport (⊤ : Opens _) s ∩ c.openDom) :
    c.coord z ∈ ball (0 : EuclideanSpace ℝ (Fin m)) c.radius ∧ c.map (c.coord z) = z := by
  rw [c.support_inter_openDom] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  simpa using hy

/-- Every point of `c.openDom` has horizontal chart coordinate in `ball 0 c.radius`. -/
lemma SmoothMinimalChart.coord_mem_ball_of_mem_openDom (c : SmoothMinimalChart s)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ c.openDom) :
    c.coord z ∈ ball (0 : EuclideanSpace ℝ (Fin m)) c.radius := by
  rw [c.mem_openDom_iff] at hz
  have hsplit := (graphSplitCLE_mem_openCylinder_iff (n := m) (r := c.radius) (h := c.height)
    (x := projInit m (c.simInv z)) (t := (c.simInv z) (Fin.last m))).mp
    (by rwa [graphSplitCLE_projInit_last])
  rw [c.coord_eq]
  exact hsplit.1

/-- **Chart independence of the squared norm of the second fundamental form**: on overlapping
`SmoothMinimalChart`s of a set of locally finite perimeter, `c.scale⁻¹ ^ 2 * |A_{c.fn}|²` agrees
pointwise. -/
theorem chart_secondFFNormSq_eq (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s)
    (c₁ c₂ : SmoothMinimalChart s) {y₁ y₂ : EuclideanSpace ℝ (Fin m)}
    (hy₁ : y₁ ∈ ball 0 c₁.radius) (hy₂ : y₂ ∈ ball 0 c₂.radius)
    (heq : c₁.map y₁ = c₂.map y₂) :
    c₁.scale⁻¹ ^ 2 * graphSecondFFNormSq c₁.fn y₁ =
      c₂.scale⁻¹ ^ 2 * graphSecondFFNormSq c₂.fn y₂ := by
  let z₀ := c₁.map y₁
  let V : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun z ↦ c₁.rot (graphUpwardNormal c₁.fn (c₁.coord z))
  have hN1_cd : ContDiffOn ℝ 3 (graphUpwardNormal c₁.fn) (ball 0 c₁.radius) :=
    contDiffOn_graphUpwardNormal isOpen_ball (by simpa using c₁.contDiff)
  have hV_diff : DifferentiableAt ℝ V z₀ := by
    have hcoord_cd : ContDiffAt ℝ 3 c₁.coord z₀ :=
      (c₁.contDiff_coord.of_le (by simp)).contDiffAt
    have hN_at : ContDiffAt ℝ 3 (graphUpwardNormal c₁.fn) (c₁.coord z₀) := by
      rw [show c₁.coord z₀ = y₁ from c₁.coord_map y₁]
      exact hN1_cd.contDiffAt (isOpen_ball.mem_nhds hy₁)
    exact (c₁.rot.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp z₀
      (hN_at.comp z₀ hcoord_cd)).differentiableAt (by norm_num)
  have hV_eq1 : ∀ᶠ y' in 𝓝 y₁,
      V (c₁.base + c₁.scale • c₁.rot (graphImmersion c₁.fn y')) =
        (1 : ℝ) • ((1 : ℝ) • c₁.rot (graphUpwardNormal c₁.fn y')) :=
    Eventually.of_forall fun y' ↦ by
      simp only [V, ← c₁.map_eq, c₁.coord_map, one_smul]
  have hV_eq2 : ∀ᶠ y' in 𝓝 y₂,
      V (c₂.base + c₂.scale • c₂.rot (graphImmersion c₂.fn y')) =
        (1 : ℝ) • ((1 : ℝ) • c₂.rot (graphUpwardNormal c₂.fn y')) := by
    have hcont2 : ContinuousAt c₂.map y₂ :=
      c₂.contDiffOn_map.continuousOn.continuousAt (isOpen_ball.mem_nhds hy₂)
    have hmem_dom : c₂.map y₂ ∈ c₁.openDom := heq ▸ c₁.map_mem_openDom hy₁
    have hnhds : c₂.map ⁻¹' c₁.openDom ∈ 𝓝 y₂ :=
      hcont2.preimage_mem_nhds (c₁.isOpen_openDom.mem_nhds hmem_dom)
    filter_upwards [isOpen_ball.mem_nhds hy₂, hnhds] with y' hy' hdom'
    have hmem2 : c₂.map y' ∈ perimeterSupport (⊤ : Opens _) s ∩ c₂.openDom := by
      rw [c₂.support_inter_openDom]; exact ⟨y', hy', rfl⟩
    obtain ⟨hy1', hmap1'⟩ := c₁.map_coord_eq ⟨hmem2.1, hdom'⟩
    have hnorm1 := (c₁.mem_reducedBoundary_and_outerNormal hs hy1').2
    have hnorm2 := (c₂.mem_reducedBoundary_and_outerNormal hs hy').2
    rw [hmap1'] at hnorm1
    simp only [V, ← c₂.map_eq, one_smul]
    rw [← hnorm1, hnorm2]
  have hV_diff1 : DifferentiableAt ℝ V (c₁.base + c₁.scale • c₁.rot (graphImmersion c₁.fn y₁)) := by
    rw [← c₁.map_eq]; exact hV_diff
  have htr1 := trace_tangential_and_sq_of_normal_variation
    ((c₁.contDiff.contDiffAt (isOpen_ball.mem_nhds hy₁)).of_le (by norm_num))
    c₁.scale_pos (by norm_num : (1 : ℝ) ^ 2 = 1) c₁.base c₁.rot
    (differentiableAt_const (1 : ℝ)) hV_diff1 hV_eq1
  have hV_diff2 : DifferentiableAt ℝ V (c₂.base + c₂.scale • c₂.rot (graphImmersion c₂.fn y₂)) := by
    rw [← c₂.map_eq, ← heq]; exact hV_diff
  have htr2 := trace_tangential_and_sq_of_normal_variation
    ((c₂.contDiff.contDiffAt (isOpen_ball.mem_nhds hy₂)).of_le (by norm_num))
    c₂.scale_pos (by norm_num : (1 : ℝ) ^ 2 = 1) c₂.base c₂.rot
    (differentiableAt_const (1 : ℝ)) hV_diff2 hV_eq2
  have hν_eq : (1 : ℝ) • c₁.rot (graphUpwardNormal c₁.fn y₁) =
      (1 : ℝ) • c₂.rot (graphUpwardNormal c₂.fn y₂) := by
    rw [one_smul, one_smul, ← (c₁.mem_reducedBoundary_and_outerNormal hs hy₁).2, heq,
      (c₂.mem_reducedBoundary_and_outerNormal hs hy₂).2]
  have hz_eq : c₁.base + c₁.scale • c₁.rot (graphImmersion c₁.fn y₁) =
      c₂.base + c₂.scale • c₂.rot (graphImmersion c₂.fn y₂) := by
    rw [← c₁.map_eq, ← c₂.map_eq, heq]
  have h1 := htr1.2.2
  have h2 := htr2.2.2
  rw [hz_eq, hν_eq] at h1
  have hcomb : (1 / c₁.scale) ^ 2 * graphSecondFFNormSq c₁.fn y₁ =
      (1 / c₂.scale) ^ 2 * graphSecondFFNormSq c₂.fn y₂ := h1.symm.trans h2
  simpa only [one_div] using hcomb

/-- Intrinsic squared norm of the second fundamental form on the regular locus of `s`, defined as
the supremum over all `SmoothMinimalChart`s covering `z` (and `0` elsewhere). -/
noncomputable def smoothSecondFFNormSq (s : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (z : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  sSup {a : ℝ | ∃ c : SmoothMinimalChart s,
    ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) c.radius,
      c.map y = z ∧ a = c.scale⁻¹ ^ 2 * graphSecondFFNormSq c.fn y}

/-- On any `SmoothMinimalChart` of a set of locally finite perimeter, `smoothSecondFFNormSq` equals
`c.scale⁻¹ ^ 2 * graphSecondFFNormSq c.fn y`. -/
theorem smoothSecondFFNormSq_chart_map (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s)
    (c : SmoothMinimalChart s) {y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ ball 0 c.radius) :
    smoothSecondFFNormSq s (c.map y) = c.scale⁻¹ ^ 2 * graphSecondFFNormSq c.fn y := by
  have hset : {a : ℝ | ∃ c' : SmoothMinimalChart s,
      ∃ y' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) c'.radius,
        c'.map y' = c.map y ∧ a = c'.scale⁻¹ ^ 2 * graphSecondFFNormSq c'.fn y'} =
      {c.scale⁻¹ ^ 2 * graphSecondFFNormSq c.fn y} := by
    ext a
    simp only [mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro ⟨c', y', hy', hmap', rfl⟩
      exact chart_secondFFNormSq_eq hs c' c hy' hy hmap'
    · rintro rfl
      exact ⟨c, y, hy, rfl, rfl⟩
  rw [smoothSecondFFNormSq, hset, csSup_singleton]

lemma smoothSecondFFNormSq_nonneg (s : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (z : EuclideanSpace ℝ (Fin (m + 1))) : 0 ≤ smoothSecondFFNormSq s z := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨c, y, hy, _, rfl⟩
  exact mul_nonneg (sq_nonneg _)
    (graphSecondFFNormSq_nonneg ((c.contDiff.contDiffAt (isOpen_ball.mem_nhds hy)).of_le
      (by norm_num)))

lemma contDiffOn_smoothSecondFFNormSq_comp_map
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s) (c : SmoothMinimalChart s) :
    ContDiffOn ℝ 2 (fun y ↦ smoothSecondFFNormSq s (c.map y)) (ball 0 c.radius) := by
  have hcd : ContDiffOn ℝ 2 (fun y ↦ c.scale⁻¹ ^ 2 * graphSecondFFNormSq c.fn y)
      (ball 0 c.radius) :=
    contDiffOn_const.mul (contDiffOn_graphSecondFFNormSq isOpen_ball (by simpa using c.contDiff))
  exact hcd.congr fun y hy ↦ smoothSecondFFNormSq_chart_map hs c hy

/-- Every point of the reduced boundary of a global perimeter minimizer in `ℝ^{m+1}` (`m ≥ 1`)
admits a centered `SmoothMinimalChart` tangent to `outerNormal` at `0`. -/
theorem exists_smoothMinimalChart_centered_at_reducedBoundary (hm : 1 ≤ m)
    (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (hx₀ : x₀ ∈ reducedBoundary volume (⊤ : Opens _) s) :
    ∃ c : SmoothMinimalChart s,
      c.base = x₀ ∧ c.rot (eLast m) = outerNormal volume (⊤ : Opens _) s x₀ ∧
        c.fn 0 = 0 ∧ ∇ c.fn 0 = 0 := by
  let rseq : ℕ → ℝ := fun k ↦ ((k + 1 : ℕ) : ℝ)⁻¹
  have hr_pos (k : ℕ) : 0 < rseq k := inv_pos.mpr (by positivity)
  have hr_lim : Tendsto rseq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hr_nhds : Tendsto rseq atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_lim
      (Eventually.of_forall hr_pos)
  have hdim : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  refine exists_smoothMinimalChart_of_halfSpace_tangentCone hm hs
    (reducedBoundary_subset_perimeterSupport hx₀)
    (norm_outerNormal hx₀) hr_pos hr_lim fun R hR ↦ ?_
  have hblow := (tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter hdim hx₀
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R)).comp hr_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hblow
    (fun _ ↦ bot_le) fun k ↦ ?_
  refine measure_mono fun z hz ↦ ⟨?_, ball_subset_closedBall hz.2⟩
  have hpre : (fun y ↦ x₀ + rseq k • y) ⁻¹' s = (rseq k • ·) ⁻¹' ((· + x₀) ⁻¹' s) := by
    ext y; simp [add_comm x₀]
  rw [hpre]; exact hz.1

end IntrinsicSecondFF

section ChartLaplacian

variable {m : ℕ} {s : Set (EuclideanSpace ℝ (Fin (m + 1)))}

private lemma isClosed_perimeterSupport_top (s : Set (EuclideanSpace ℝ (Fin (m + 1)))) :
    IsClosed (perimeterSupport (⊤ : Opens _) s) :=
  closure_subset_iff_isClosed.mp (by
    simpa using (closure_perimeterSupport_inter_eq (⊤ : Opens _) s).subset)

private lemma continuousOn_sum_fin {α : Type*} [TopologicalSpace α] {n : ℕ}
    {U : Set α} {f : Fin n → α → ℝ} (hf : ∀ i : Fin n, ContinuousOn (f i) U) :
    ContinuousOn (fun x ↦ ∑ i : Fin n, f i x) U := by
  have h : ∀ t : Finset (Fin n), ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) U := fun t ↦ by
    induction t using Finset.cons_induction with
    | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : α ↦ (0 : ℝ)) U)
    | cons a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ Finset.cons a s ha, f i x) =
          fun x ↦ f a x + ∑ i ∈ s, f i x := funext fun x ↦ Finset.sum_cons ha
      rw [heq]
      exact (hf a).add ih
  exact h Finset.univ

private lemma continuousOn_graphLaplacian_of_minimal {n : ℕ} {u f : EuclideanSpace ℝ (Fin n) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hu : ContDiffOn ℝ 2 u U) (hf : ContDiffOn ℝ 2 f U)
    (hH : ∀ x ∈ U, graphMeanCurvature u x = 0) :
    ContinuousOn (graphLaplacian u f) U := by
  have hinv_cont (i j : Fin n) : ContinuousOn (fun x ↦ invGraphMetricMatrix (∇ u x) i j) U := by
    have hgrad (l : Fin n) : ContinuousOn (fun x ↦ (∇ u x) l) U := by
      have h1 : (fun x ↦ (∇ u x) l) = fun x ↦ fderiv ℝ u x (EuclideanSpace.single l 1) :=
        funext fun x ↦ gradient_euclidean_apply u x l
      rw [h1]
      exact ((hu.fderiv_of_isOpen hU
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn).clm_apply continuousOn_const
    have hden : ContinuousOn (fun x ↦ 1 + ‖∇ u x‖ ^ 2) U := by
      have h1 : (fun x ↦ 1 + ‖∇ u x‖ ^ 2) = fun x ↦ 1 + ∑ l : Fin n, ((∇ u x) l) ^ 2 :=
        funext fun x ↦ by rw [EuclideanSpace.real_norm_sq_eq]
      rw [h1]
      exact continuousOn_const.add (continuousOn_sum_fin fun l ↦ (hgrad l).pow 2)
    have heq : (fun x ↦ invGraphMetricMatrix (∇ u x) i j) =
        fun x ↦ (if i = j then (1 : ℝ) else 0) - (∇ u x) i * (∇ u x) j / (1 + ‖∇ u x‖ ^ 2) :=
      funext fun x ↦ invGraphMetricMatrix_apply (∇ u x) i j
    rw [heq]
    exact continuousOn_const.sub (((hgrad i).mul (hgrad j)).div hden fun x _ ↦ by positivity)
  have hhess_cont (i j : Fin n) : ContinuousOn (fun x ↦ graphHessianMatrix f x i j) U := by
    have h1 : (fun x ↦ graphHessianMatrix f x i j) =
        fun x ↦ fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
      funext fun x ↦ graphHessianMatrix_apply f x i j
    rw [h1]
    have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
      hf.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hf2 : ContinuousOn (fderiv ℝ (fderiv ℝ f)) U :=
      (hf1.fderiv_of_isOpen hU (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn
    exact (hf2.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hsum : ContinuousOn (fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
      invGraphMetricMatrix (∇ u x) i j * graphHessianMatrix f x i j) U :=
    continuousOn_sum_fin fun i ↦ continuousOn_sum_fin fun j ↦ (hinv_cont i j).mul (hhess_cont i j)
  exact hsum.congr fun x hx ↦
    graphLaplacian_eq_sum_of_minimal (hu.contDiffAt (hU.mem_nhds hx))
      (hf.contDiffAt (hU.mem_nhds hx)) (hH x hx)

/-- **Integration by parts in a `SmoothMinimalChart`**: for `m ≥ 1`, an open set `U ⊆ c.openDom`,
`G ∈ C²(U)`, and `φ ∈ C_c¹(U)`, integrating `φ * Δ_Σ G` in chart coordinates equals minus the
intrinsic tangential-gradient pairing over `∂*s ∩ c.openDom`. -/
theorem chart_integral_graphLaplacian_mul (hm : 1 ≤ m)
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s)
    (c : SmoothMinimalChart s) {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU : IsOpen U) (hU_sub : U ⊆ c.openDom)
    {G φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hG : ContDiffOn ℝ 2 G U) (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_hc : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ U) :
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) c.radius,
      φ (c.map y) * (c.scale⁻¹ ^ 2 * graphLaplacian c.fn (G ∘ c.map) y) *
        (c.scale ^ m * graphAreaElement c.fn y) =
      -∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ c.openDom,
        ⟪tangentialProj (outerNormal volume (⊤ : Opens _) s z) (∇ φ z),
          tangentialProj (outerNormal volume (⊤ : Opens _) s z) (∇ G z)⟫ ∂μHE[m] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let s₁ : Set (EuclideanSpace ℝ (Fin (k + 1))) := ball 0 c.radius ∩ c.map ⁻¹' U
  have hs₁ : IsOpen s₁ :=
    c.contDiffOn_map.continuousOn.isOpen_inter_preimage isOpen_ball hU
  let K₀ : Set (EuclideanSpace ℝ (Fin (k + 1 + 1))) :=
    perimeterSupport (⊤ : Opens _) s ∩ tsupport φ
  have hK₀_cpt : IsCompact K₀ :=
    hφ_hc.isCompact.inter_left (isClosed_perimeterSupport_top s)
  let K₁ : Set (EuclideanSpace ℝ (Fin (k + 1))) := ball 0 c.radius ∩ c.map ⁻¹' tsupport φ
  have hK₁_eq : K₁ = c.coord '' K₀ := by
    ext y
    constructor
    · rintro ⟨hy, hyt⟩
      have hmem : c.map y ∈ perimeterSupport (⊤ : Opens _) s ∩ c.openDom := by
        rw [c.support_inter_openDom]; exact ⟨y, hy, rfl⟩
      exact ⟨c.map y, ⟨hmem.1, hyt⟩, c.coord_map y⟩
    · rintro ⟨z, ⟨hzs, hzt⟩, rfl⟩
      obtain ⟨hyb, hmap⟩ := c.map_coord_eq ⟨hzs, hU_sub (hφ_supp hzt)⟩
      exact ⟨hyb, by change c.map (c.coord z) ∈ tsupport φ; rwa [hmap]⟩
  have hK₁_cpt : IsCompact K₁ := hK₁_eq ▸ hK₀_cpt.image c.contDiff_coord.continuous
  have hK₁_sub : K₁ ⊆ s₁ := fun y hy ↦ ⟨hy.1, hφ_supp hy.2⟩
  let φ₁ : EuclideanSpace ℝ (Fin (k + 1)) → ℝ := Set.indicator (ball 0 c.radius) (φ ∘ c.map)
  have hφ₁_zero : ∀ y ∉ K₁, φ₁ y = 0 := fun y hy ↦ by
    by_cases hyb : y ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) c.radius
    · have hnot : c.map y ∉ tsupport φ := fun h ↦ hy ⟨hyb, h⟩
      simp [φ₁, Set.indicator_of_mem hyb, image_eq_zero_of_notMem_tsupport hnot]
    · simp [φ₁, Set.indicator_of_notMem hyb]
  have hφ₁_supp : tsupport φ₁ ⊆ K₁ :=
    closure_minimal (fun y hy ↦ by_contra fun hnot ↦ hy (hφ₁_zero y hnot)) hK₁_cpt.isClosed
  have hφ₁_hc : HasCompactSupport φ₁ := HasCompactSupport.of_support_subset_isCompact hK₁_cpt
    (subset_closure.trans hφ₁_supp)
  have hφ₁_cd : ContDiff ℝ 1 φ₁ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hys : y ∈ s₁
    · have hev : φ₁ =ᶠ[𝓝 y] φ ∘ c.map := by
        filter_upwards [hs₁.mem_nhds hys] with x hx
        exact Set.indicator_of_mem hx.1 _
      have hcomp : ContDiffAt ℝ 1 (φ ∘ c.map) y :=
        hφ_cd.contDiffAt.comp y
          ((c.contDiffOn_map.contDiffAt (isOpen_ball.mem_nhds hys.1)).of_le (by norm_num))
      exact hcomp.congr_of_eventuallyEq hev
    · have hev : φ₁ =ᶠ[𝓝 y] 0 := by
        filter_upwards [hK₁_cpt.isClosed.isOpen_compl.mem_nhds fun h ↦ hys (hK₁_sub h)] with x hx
        exact hφ₁_zero x hx
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hu₁ : ContDiffOn ℝ 2 c.fn s₁ := (c.contDiff.of_le (by norm_num)).mono inter_subset_left
  have hf₁ : ContDiffOn ℝ 2 (G ∘ c.map) s₁ :=
    hG.comp ((c.contDiffOn_map.of_le (by norm_num)).mono inter_subset_left) inter_subset_right
  have hibp := integral_graphLaplacian_mul hs₁ hu₁ hf₁ hφ₁_cd hφ₁_hc (hφ₁_supp.trans hK₁_sub)
  have hlhs_ball :
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin (k + 1))) c.radius,
        φ (c.map y) * (c.scale⁻¹ ^ 2 * graphLaplacian c.fn (G ∘ c.map) y) *
          (c.scale ^ (k + 1) * graphAreaElement c.fn y) =
      (c.scale⁻¹ ^ 2 * c.scale ^ (k + 1)) *
        ∫ y in s₁, φ₁ y * graphLaplacian c.fn (G ∘ c.map) y * graphAreaElement c.fn y := by
    rw [← integral_const_mul]
    have hsub_int :
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin (k + 1))) c.radius,
          φ (c.map y) * (c.scale⁻¹ ^ 2 * graphLaplacian c.fn (G ∘ c.map) y) *
            (c.scale ^ (k + 1) * graphAreaElement c.fn y) =
        ∫ y in s₁,
          φ (c.map y) * (c.scale⁻¹ ^ 2 * graphLaplacian c.fn (G ∘ c.map) y) *
            (c.scale ^ (k + 1) * graphAreaElement c.fn y) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin (k + 1))))
          (ε := c.radius)).nullMeasurableSet
        inter_subset_left (Eventually.of_forall fun y hy ↦ ?_)
      have hnot : c.map y ∉ tsupport φ := fun h ↦ hy.2 ⟨hy.1, hφ_supp h⟩
      simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [hsub_int]
    refine setIntegral_congr_fun hs₁.measurableSet fun y hy ↦ ?_
    simp only [φ₁, Set.indicator_of_mem hy.1, comp_apply]
    ring
  let g : EuclideanSpace ℝ (Fin (k + 1 + 1)) → ℝ := fun z ↦
    ⟪tangentialProj (outerNormal volume (⊤ : Opens _) s z) (∇ φ z),
      tangentialProj (outerNormal volume (⊤ : Opens _) s z) (∇ G z)⟫
  let g₀ : EuclideanSpace ℝ (Fin (k + 1 + 1)) → ℝ := fun z ↦
    ⟪tangentialProj (c.rot (graphUpwardNormal c.fn (c.coord z))) (∇ φ z),
      tangentialProj (c.rot (graphUpwardNormal c.fn (c.coord z))) (∇ G z)⟫
  have hg₀_cont : ContinuousOn g₀ c.openDom := by
    intro z hz
    have hN_cont : ContinuousAt (fun x ↦ c.rot (graphUpwardNormal c.fn (c.coord x))) z := by
      have hN_cd : ContDiffOn ℝ 3 (graphUpwardNormal c.fn) (ball 0 c.radius) :=
        contDiffOn_graphUpwardNormal isOpen_ball (by simpa using c.contDiff)
      exact c.rot.continuous.continuousAt.comp
        ((hN_cd.continuousOn.continuousAt
          (isOpen_ball.mem_nhds (c.coord_mem_ball_of_mem_openDom hz))).comp
          c.contDiff_coord.continuous.continuousAt)
    by_cases hzU : z ∈ U
    · have hφ_gr : ContinuousAt (∇ φ) z := by
        rw [show ∇ φ = fun x ↦ (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ φ x) from rfl]
        exact (InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp
          (hφ_cd.continuous_fderiv one_ne_zero).continuousAt
      have hG_gr : ContinuousAt (∇ G) z := by
        have hG_f : ContinuousOn (fderiv ℝ G) U :=
          (hG.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
        rw [show ∇ G = fun x ↦ (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ G x) from rfl]
        exact (InnerProductSpace.toDual ℝ _).symm.continuous.continuousAt.comp
          (hG_f.continuousAt (hU.mem_nhds hzU))
      have ht (v : EuclideanSpace ℝ (Fin (k + 1 + 1)) → EuclideanSpace ℝ (Fin (k + 1 + 1)))
          (hv : ContinuousAt v z) :
          ContinuousAt (fun x ↦ tangentialProj (c.rot (graphUpwardNormal c.fn (c.coord x))) (v x))
            z := by
        have heq : (fun x ↦ tangentialProj (c.rot (graphUpwardNormal c.fn (c.coord x))) (v x)) =
            fun x ↦ v x - ⟪c.rot (graphUpwardNormal c.fn (c.coord x)), v x⟫ •
              c.rot (graphUpwardNormal c.fn (c.coord x)) :=
          funext fun x ↦ tangentialProj_apply _ _
        rw [heq]
        have hinner_c : ContinuousAt
            (fun x ↦ ⟪c.rot (graphUpwardNormal c.fn (c.coord x)), v x⟫) z :=
          hN_cont.inner hv
        exact hv.sub (hinner_c.smul hN_cont)
      exact ((ht _ hφ_gr).inner (ht _ hG_gr)).continuousWithinAt
    · have hev : g₀ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds fun h ↦ hzU (hφ_supp h)] with
          x hx
        simp [g₀, gradient_of_notMem_tsupport hx]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hg_aesm : AEStronglyMeasurable g
      (μHE[k + 1].restrict (reducedBoundary volume (⊤ : Opens _) s ∩ c.openDom)) := by
    have hmeas_dom : MeasurableSet (reducedBoundary volume (⊤ : Opens _) s ∩ c.openDom) :=
      measurableSet_reducedBoundary_measurability.inter c.isOpen_openDom.measurableSet
    have hg₀_aesm : AEStronglyMeasurable g₀
        (μHE[k + 1].restrict (reducedBoundary volume (⊤ : Opens _) s ∩ c.openDom)) :=
      (hg₀_cont.mono inter_subset_right).aestronglyMeasurable hmeas_dom
    refine hg₀_aesm.congr (ae_restrict_of_forall_mem hmeas_dom fun z hz ↦ ?_)
    have hz_supp : z ∈ perimeterSupport (⊤ : Opens _) s ∩ c.openDom :=
      ⟨reducedBoundary_subset_perimeterSupport hz.1, hz.2⟩
    obtain ⟨hyb, hmap⟩ := c.map_coord_eq hz_supp
    have hnorm := (c.mem_reducedBoundary_and_outerNormal hs hyb).2
    rw [hmap] at hnorm
    simp only [g, g₀, hnorm]
  have hrhs_ball :
      ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ c.openDom, g z ∂μHE[k + 1] =
        (c.scale⁻¹ ^ 2 * c.scale ^ (k + 1)) *
          ∫ y in s₁, ⟪∇ φ₁ y, graphBeltramiFlux c.fn (G ∘ c.map) y⟫ := by
    rw [c.setIntegral_openDom hs hg_aesm, ← integral_const_mul]
    have hsub_int :
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin (k + 1))) c.radius,
          g (c.map y) * (c.scale ^ (k + 1) * graphAreaElement c.fn y) =
        ∫ y in s₁, g (c.map y) * (c.scale ^ (k + 1) * graphAreaElement c.fn y) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin (k + 1))))
          (ε := c.radius)).nullMeasurableSet
        inter_subset_left (Eventually.of_forall fun y hy ↦ ?_)
      have hnot : c.map y ∉ tsupport φ := fun h ↦ hy.2 ⟨hy.1, hφ_supp h⟩
      simp [g, gradient_of_notMem_tsupport hnot]
    rw [hsub_int]
    refine setIntegral_congr_fun hs₁.measurableSet fun y hy ↦ ?_
    have hgrad_eq : ∇ φ₁ y = ∇ (φ ∘ c.map) y := by
      have hev : φ₁ =ᶠ[𝓝 y] φ ∘ c.map := by
        filter_upwards [hs₁.mem_nhds hy] with x hx; exact Set.indicator_of_mem hx.1 _
      ext i; rw [gradient_euclidean_apply, gradient_euclidean_apply, hev.fderiv_eq]
    have hG_diff : DifferentiableAt ℝ G (c.base + c.scale • c.rot (graphImmersion c.fn y)) := by
      rw [← c.map_eq]
      exact (hG.contDiffAt (hU.mem_nhds hy.2)).differentiableAt (by norm_num)
    have hinner := inner_tangentialProj_gradient_eq_invGraphMetric
      ((c.contDiff.contDiffAt (isOpen_ball.mem_nhds hy.1)).differentiableAt (by norm_num))
      c.scale_pos (by norm_num : (1 : ℝ) ^ 2 = 1) c.base c.rot
      (hφ_cd.differentiable one_ne_zero _) hG_diff
    dsimp only at hinner
    have hnorm := (c.mem_reducedBoundary_and_outerNormal hs hy.1).2
    have hφ_map : (fun y' ↦ c.base + c.scale • c.rot (graphImmersion c.fn y')) = c.map :=
      funext fun y' ↦ (c.map_eq y').symm
    rw [hφ_map, one_smul, ← hnorm, ← c.map_eq] at hinner
    have hg_eq : g (c.map y) = c.scale⁻¹ ^ 2 * ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
        invGraphMetricMatrix (∇ c.fn y) i j * (∇ (φ ∘ c.map) y) i * (∇ (G ∘ c.map) y) j := hinner
    have hflux_inner : ⟪∇ φ₁ y, graphBeltramiFlux c.fn (G ∘ c.map) y⟫ =
        graphAreaElement c.fn y * ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
          invGraphMetricMatrix (∇ c.fn y) i j * (∇ (φ ∘ c.map) y) i * (∇ (G ∘ c.map) y) j := by
      rw [hgrad_eq, PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, graphBeltramiFlux_apply, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hB : graphBeltramiMatrix (∇ c.fn y) i j =
          graphAreaElement c.fn y * invGraphMetricMatrix (∇ c.fn y) i j := by
        have hv_pos : 0 < √(1 + ‖∇ c.fn y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hv_sq : √(1 + ‖∇ c.fn y‖ ^ 2) ^ 2 = 1 + ‖∇ c.fn y‖ ^ 2 := Real.sq_sqrt (by positivity)
        rw [graphBeltramiMatrix_apply, graphAreaElement_apply, invGraphMetricMatrix_apply, mul_sub]
        congr 1
        calc (∇ c.fn y) i * (∇ c.fn y) j / √(1 + ‖∇ c.fn y‖ ^ 2)
            = √(1 + ‖∇ c.fn y‖ ^ 2) *
                ((∇ c.fn y) i * (∇ c.fn y) j / √(1 + ‖∇ c.fn y‖ ^ 2) ^ 2) := by
              field_simp [hv_pos.ne']
          _ = √(1 + ‖∇ c.fn y‖ ^ 2) * ((∇ c.fn y) i * (∇ c.fn y) j / (1 + ‖∇ c.fn y‖ ^ 2)) := by
              rw [hv_sq]
      rw [hB]; ring
    rw [hg_eq, hflux_inner]
    ring
  rw [hlhs_ball, hibp, hrhs_ball]
  ring

/-- **Chart independence of the surface Laplace–Beltrami operator**: for `m ≥ 1`, any `C²` ambient
function `G` on an open set `U`, and two overlapping `SmoothMinimalChart`s `c₁, c₂` with
`c₁.map y₁ = c₂.map y₂ ∈ U`, the scaled graphical Laplacians agree at `y₁` and `y₂`. -/
theorem graphLaplacian_chart_eq (hm : 1 ≤ m)
    (hs : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) s)
    (c₁ c₂ : SmoothMinimalChart s) {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU : IsOpen U) {G : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hG : ContDiffOn ℝ 2 G U)
    {y₁ y₂ : EuclideanSpace ℝ (Fin m)}
    (hy₁ : y₁ ∈ ball 0 c₁.radius) (hy₂ : y₂ ∈ ball 0 c₂.radius)
    (hmap : c₁.map y₁ = c₂.map y₂) (hzU : c₁.map y₁ ∈ U) :
    c₁.scale⁻¹ ^ 2 * graphLaplacian c₁.fn (G ∘ c₁.map) y₁ =
      c₂.scale⁻¹ ^ 2 * graphLaplacian c₂.fn (G ∘ c₂.map) y₂ := by
  let z₀ := c₁.map y₁
  let s₁ : Set (EuclideanSpace ℝ (Fin m)) := ball 0 c₁.radius ∩ c₁.map ⁻¹' U
  let s₂ : Set (EuclideanSpace ℝ (Fin m)) := ball 0 c₂.radius ∩ c₂.map ⁻¹' U
  have hs₁ : IsOpen s₁ := c₁.contDiffOn_map.continuousOn.isOpen_inter_preimage isOpen_ball hU
  have hs₂ : IsOpen s₂ := c₂.contDiffOn_map.continuousOn.isOpen_inter_preimage isOpen_ball hU
  let W : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    U ∩ (c₁.openDom ∩ c₂.openDom) ∩ (c₁.coord ⁻¹' s₁ ∩ c₂.coord ⁻¹' s₂)
  have hW_open : IsOpen W :=
    (hU.inter (c₁.isOpen_openDom.inter c₂.isOpen_openDom)).inter
      ((hs₁.preimage c₁.contDiff_coord.continuous).inter
        (hs₂.preimage c₂.contDiff_coord.continuous))
  have hz₀_W : z₀ ∈ W := by
    refine ⟨⟨hzU, c₁.map_mem_openDom hy₁, ?_⟩, ?_, ?_⟩
    · change c₁.map y₁ ∈ c₂.openDom; rw [hmap]; exact c₂.map_mem_openDom hy₂
    · simp only [mem_preimage, z₀, c₁.coord_map]; exact ⟨hy₁, hzU⟩
    · simp only [mem_preimage, z₀, hmap, c₂.coord_map]
      exact ⟨hy₂, show c₂.map y₂ ∈ U by rw [← hmap]; exact hzU⟩
  let L₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun z ↦ c₁.scale⁻¹ ^ 2 * graphLaplacian c₁.fn (G ∘ c₁.map) (c₁.coord z)
  let L₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun z ↦ c₂.scale⁻¹ ^ 2 * graphLaplacian c₂.fn (G ∘ c₂.map) (c₂.coord z)
  have hL₁_cont : ContinuousOn L₁ W :=
    continuousOn_const.mul
      ((continuousOn_graphLaplacian_of_minimal hs₁
        ((c₁.contDiff.of_le (by norm_num)).mono inter_subset_left)
        (hG.comp ((c₁.contDiffOn_map.of_le (by norm_num)).mono inter_subset_left)
          inter_subset_right)
        (fun y hy ↦ c₁.minimal y hy.1)).comp c₁.contDiff_coord.continuous.continuousOn
        fun _ hz ↦ hz.2.1)
  have hL₂_cont : ContinuousOn L₂ W :=
    continuousOn_const.mul
      ((continuousOn_graphLaplacian_of_minimal hs₂
        ((c₂.contDiff.of_le (by norm_num)).mono inter_subset_left)
        (hG.comp ((c₂.contDiffOn_map.of_le (by norm_num)).mono inter_subset_left)
          inter_subset_right)
        (fun y hy ↦ c₂.minimal y hy.1)).comp c₂.contDiff_coord.continuous.continuousOn
        fun _ hz ↦ hz.2.2)
  have hdiff_cont : ContinuousOn (fun z ↦ L₁ z - L₂ z) W := hL₁_cont.sub hL₂_cont
  have hL_eq_zero : ∀ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) c₁.radius,
        φ (c₁.map y) * (L₁ (c₁.map y) - L₂ (c₁.map y)) *
          (c₁.scale ^ m * graphAreaElement c₁.fn y) = 0 := by
    intro φ hφ_cd hφ_hc hφ_supp
    have hW_U : W ⊆ U := fun _ hz ↦ hz.1.1
    have hW_d1 : W ⊆ c₁.openDom := fun _ hz ↦ hz.1.2.1
    have hW_d2 : W ⊆ c₂.openDom := fun _ hz ↦ hz.1.2.2
    have hibp1 := chart_integral_graphLaplacian_mul hm hs c₁ hW_open hW_d1 (hG.mono hW_U)
      hφ_cd hφ_hc hφ_supp
    have hibp2 := chart_integral_graphLaplacian_mul hm hs c₂ hW_open hW_d2 (hG.mono hW_U)
      hφ_cd hφ_hc hφ_supp
    have hprod_cont (L : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (hL : ContinuousOn L W) :
        Continuous (fun z ↦ φ z * L z) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hzW : z ∈ W
      · exact (hφ_cd.continuous.continuousAt).mul (hL.continuousAt (hW_open.mem_nhds hzW))
      · have hev : (fun x ↦ φ x * L x) =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds
            fun h ↦ hzW (hφ_supp h)] with x hx
          simp [image_eq_zero_of_notMem_tsupport hx]
        exact continuousAt_const.congr hev.symm
    have hint_eq (c : SmoothMinimalChart s) (L : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
        (hW_dc : W ⊆ c.openDom) :
        ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ c.openDom, φ z * L z ∂μHE[m] =
          ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ W, φ z * L z ∂μHE[m] := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
        (measurableSet_reducedBoundary_measurability.inter
          c.isOpen_openDom.measurableSet).nullMeasurableSet
        (inter_subset_inter_right _ hW_dc)
        (Eventually.of_forall fun z hz ↦ ?_)
      have hnot : z ∉ tsupport φ := fun h ↦ hz.2 ⟨hz.1.1, hφ_supp h⟩
      simp [image_eq_zero_of_notMem_tsupport hnot]
    have h1_eq : ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ W, φ z * L₁ z ∂μHE[m] =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) c₁.radius,
          φ (c₁.map y) * (c₁.scale⁻¹ ^ 2 * graphLaplacian c₁.fn (G ∘ c₁.map) y) *
            (c₁.scale ^ m * graphAreaElement c₁.fn y) := by
      rw [← hint_eq c₁ L₁ hW_d1,
        c₁.setIntegral_openDom hs (hprod_cont L₁ hL₁_cont).aestronglyMeasurable]
      refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
      simp only [L₁, c₁.coord_map]
    have h2_eq : ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ W, φ z * L₂ z ∂μHE[m] =
        ∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) c₂.radius,
          φ (c₂.map y) * (c₂.scale⁻¹ ^ 2 * graphLaplacian c₂.fn (G ∘ c₂.map) y) *
            (c₂.scale ^ m * graphAreaElement c₂.fn y) := by
      rw [← hint_eq c₂ L₂ hW_d2,
        c₂.setIntegral_openDom hs (hprod_cont L₂ hL₂_cont).aestronglyMeasurable]
      refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
      simp only [L₂, c₂.coord_map]
    have hrhs_eq :
        ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ c₁.openDom,
          ⟪tangentialProj (outerNormal volume (⊤ : Opens _) s z) (∇ φ z),
            tangentialProj (outerNormal volume (⊤ : Opens _) s z) (∇ G z)⟫ ∂μHE[m] =
        ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ c₂.openDom,
          ⟪tangentialProj (outerNormal volume (⊤ : Opens _) s z) (∇ φ z),
            tangentialProj (outerNormal volume (⊤ : Opens _) s z) (∇ G z)⟫ ∂μHE[m] := by
      have hcut (c : SmoothMinimalChart s) (hW_dc : W ⊆ c.openDom) :
          ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ c.openDom,
            ⟪tangentialProj (outerNormal volume (⊤ : Opens _) s z) (∇ φ z),
              tangentialProj (outerNormal volume (⊤ : Opens _) s z) (∇ G z)⟫ ∂μHE[m] =
          ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ W,
            ⟪tangentialProj (outerNormal volume (⊤ : Opens _) s z) (∇ φ z),
              tangentialProj (outerNormal volume (⊤ : Opens _) s z) (∇ G z)⟫ ∂μHE[m] := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          (measurableSet_reducedBoundary_measurability.inter
            c.isOpen_openDom.measurableSet).nullMeasurableSet
          (inter_subset_inter_right _ hW_dc)
          (Eventually.of_forall fun z hz ↦ ?_)
        have hnot : z ∉ tsupport φ := fun h ↦ hz.2 ⟨hz.1.1, hφ_supp h⟩
        simp [gradient_of_notMem_tsupport hnot]
      rw [hcut c₁ hW_d1, hcut c₂ hW_d2]
    have hL1_eq_L2 :
        ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ W, φ z * L₁ z ∂μHE[m] =
          ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ W, φ z * L₂ z ∂μHE[m] := by
      rw [h1_eq, hibp1, hrhs_eq, ← hibp2, ← h2_eq]
    have hμW_fin (L : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (hL : ContinuousOn L W) :
        IntegrableOn (fun z ↦ φ z * L z)
          (reducedBoundary volume (⊤ : Opens _) s ∩ W) μHE[m] := by
      obtain ⟨M, hM⟩ := hφ_hc.isCompact.exists_bound_of_continuousOn
        (hprod_cont L hL).continuousOn
      have hfin_K : μHE[m] (reducedBoundary volume (⊤ : Opens _) s ∩ tsupport φ) < (∞ : ℝ≥0∞) := by
        simpa [finrank_euclideanSpace_fin] using
          euclideanHausdorffMeasure_reducedBoundary_inter_lt_top (Ω := (⊤ : Opens _)) s
            hφ_hc.isCompact (subset_univ _)
      have hint_K : IntegrableOn (fun z ↦ φ z * L z)
          (reducedBoundary volume (⊤ : Opens _) s ∩ tsupport φ) μHE[m] :=
        Measure.integrableOn_of_bounded hfin_K.ne (hprod_cont L hL).aestronglyMeasurable
          (M := max M 0)
          (ae_restrict_of_forall_mem
            (measurableSet_reducedBoundary_measurability.inter (isClosed_tsupport φ).measurableSet)
            fun z hz ↦ (hM z hz.2).trans (le_max_left _ _))
      have hint_diff : IntegrableOn (fun z ↦ φ z * L z)
          ((reducedBoundary volume (⊤ : Opens _) s ∩ W) \
            (reducedBoundary volume (⊤ : Opens _) s ∩ tsupport φ)) μHE[m] := by
        refine (integrableOn_zero (μ := μHE[m])).congr_fun (fun z hz ↦ ?_)
          ((measurableSet_reducedBoundary_measurability.inter hW_open.measurableSet).diff
            (measurableSet_reducedBoundary_measurability.inter (isClosed_tsupport φ).measurableSet))
        have hnot : z ∉ tsupport φ := fun h ↦ hz.2 ⟨hz.1.1, h⟩
        simp [image_eq_zero_of_notMem_tsupport hnot]
      have hunion : (reducedBoundary volume (⊤ : Opens _) s ∩ tsupport φ) ∪
          ((reducedBoundary volume (⊤ : Opens _) s ∩ W) \
            (reducedBoundary volume (⊤ : Opens _) s ∩ tsupport φ)) =
          reducedBoundary volume (⊤ : Opens _) s ∩ W :=
        union_sdiff_cancel (inter_subset_inter_right _ hφ_supp)
      rw [← hunion]
      exact hint_K.union hint_diff
    have hsub_zero : ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ c₁.openDom,
        φ z * (L₁ z - L₂ z) ∂μHE[m] = 0 := by
      rw [hint_eq c₁ (fun z ↦ L₁ z - L₂ z) hW_d1]
      have hcongr : ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ W,
          φ z * (L₁ z - L₂ z) ∂μHE[m] =
        ∫ z in reducedBoundary volume (⊤ : Opens _) s ∩ W,
          (φ z * L₁ z - φ z * L₂ z) ∂μHE[m] :=
        setIntegral_congr_fun
          (measurableSet_reducedBoundary_measurability.inter hW_open.measurableSet)
          fun _ _ ↦ mul_sub _ _ _
      rw [hcongr, integral_sub (hμW_fin L₁ hL₁_cont) (hμW_fin L₂ hL₂_cont), hL1_eq_L2, sub_self]
    rw [← hsub_zero]
    exact (c₁.setIntegral_openDom hs (hprod_cont _ hdiff_cont).aestronglyMeasurable).symm
  have hL1_eq : L₁ z₀ = c₁.scale⁻¹ ^ 2 * graphLaplacian c₁.fn (G ∘ c₁.map) y₁ := by
    simp [L₁, z₀]
  have hL2_eq : L₂ z₀ = c₂.scale⁻¹ ^ 2 * graphLaplacian c₂.fn (G ∘ c₂.map) y₂ := by
    simp [L₂, z₀, hmap]
  rw [← hL1_eq, ← hL2_eq]
  by_contra hne
  have hsign : ∃ σ : ℝ, 0 < σ * (L₁ z₀ - L₂ z₀) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨-1, by linarith⟩
    · exact ⟨1, by linarith⟩
  obtain ⟨σ, hσ_pos⟩ := hsign
  let d : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ σ * (L₁ z - L₂ z)
  have hd_cont : ContinuousAt d z₀ :=
    continuousAt_const.mul (hdiff_cont.continuousAt (hW_open.mem_nhds hz₀_W))
  have hnhds_pos : {z | d z₀ / 2 < d z} ∈ 𝓝 z₀ :=
    hd_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds (half_lt_self hσ_pos))
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (inter_mem (hW_open.mem_nhds hz₀_W) hnhds_pos)
  let φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun z ↦ smoothStepDown ((r / 2) ^ 2) (r ^ 2) (‖z - z₀‖ ^ 2)
  have hr2_lt : r / 2 < r := half_lt_self hr_pos
  have hr2_sq : (r / 2) ^ 2 < r ^ 2 := by nlinarith
  have hφ_cd : ContDiff ℝ 1 φ := by
    have hnorm_sq : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖z - z₀‖ ^ 2) := by
      have heq : (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖z - z₀‖ ^ 2) =
          fun z ↦ ⟪z - z₀, z - z₀⟫ := funext fun z ↦ (real_inner_self_eq_norm_sq _).symm
      rw [heq]
      exact (contDiff_id.sub contDiff_const).inner ℝ (contDiff_id.sub contDiff_const)
    exact ((contDiff_smoothStepDown _ _).of_le (by simp)).comp hnorm_sq
  have hφ_supp_ball : tsupport φ ⊆ ball z₀ r := by
    have hpre := tsupport_smoothStepDown_norm_sq_subset (E := EuclideanSpace ℝ (Fin (m + 1)))
      (half_pos hr_pos) hr2_lt
    have hcomp : φ = (fun x ↦ smoothStepDown ((r / 2) ^ 2) (r ^ 2) (‖x‖ ^ 2)) ∘ (· - z₀) := rfl
    rw [hcomp]
    refine (tsupport_comp_subset_preimage _ (continuous_sub_right z₀)).trans ?_
    intro z hz
    have hmem : z - z₀ ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r := hpre hz
    simpa [Metric.mem_ball, dist_eq_norm] using hmem
  have hφ_hc : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ r)
      ((subset_closure.trans hφ_supp_ball).trans ball_subset_closedBall)
  have hφ_W : tsupport φ ⊆ W := hφ_supp_ball.trans fun _ hz ↦ (hr_sub hz).1
  have hzero_int : ∫ y in ball (0 : EuclideanSpace ℝ (Fin m)) c₁.radius,
      φ (c₁.map y) * d (c₁.map y) * (c₁.scale ^ m * graphAreaElement c₁.fn y) = 0 := by
    have heq : (fun y ↦ φ (c₁.map y) * d (c₁.map y) *
          (c₁.scale ^ m * graphAreaElement c₁.fn y)) =
        fun y ↦ σ * (φ (c₁.map y) * (L₁ (c₁.map y) - L₂ (c₁.map y)) *
          (c₁.scale ^ m * graphAreaElement c₁.fn y)) := funext fun y ↦ by dsimp [d]; ring
    rw [heq, integral_const_mul, hL_eq_zero φ hφ_cd hφ_hc hφ_W, mul_zero]
  let h : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun y ↦ φ (c₁.map y) * d (c₁.map y) * (c₁.scale ^ m * graphAreaElement c₁.fn y)
  have hh_nonneg : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) c₁.radius, 0 ≤ h y := fun y _ ↦ by
    by_cases hmem : c₁.map y ∈ ball z₀ r
    · have hd_pos : 0 ≤ d (c₁.map y) := by
        have h1 : d z₀ / 2 < d (c₁.map y) := (hr_sub hmem).2
        dsimp only [d] at h1 ⊢
        linarith [hσ_pos]
      exact mul_nonneg (mul_nonneg (smoothStepDown_nonneg hr2_sq _) hd_pos)
        (mul_nonneg (pow_nonneg c₁.scale_pos.le m) (graphAreaElement_pos c₁.fn y).le)
    · have h0 : φ (c₁.map y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun ht ↦ hmem (hφ_supp_ball ht)
      simp [h, h0]
  have hh_int : IntegrableOn h (ball 0 c₁.radius) volume := by
    let K₁ : Set (EuclideanSpace ℝ (Fin m)) :=
      c₁.coord '' (perimeterSupport (⊤ : Opens _) s ∩ tsupport φ)
    have hK₁_cpt : IsCompact K₁ :=
      (hφ_hc.isCompact.inter_left (isClosed_perimeterSupport_top s)).image
        c₁.contDiff_coord.continuous
    have hK₁_sub : K₁ ⊆ ball 0 c₁.radius := by
      rintro _ ⟨z, ⟨hzs, hzt⟩, rfl⟩
      exact (c₁.map_coord_eq ⟨hzs, (hφ_W hzt).1.2.1⟩).1
    have hφd_cont : Continuous (fun z ↦ φ z * d z) := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hzW : z ∈ W
      · exact hφ_cd.continuous.continuousAt.mul
          (continuousAt_const.mul (hdiff_cont.continuousAt (hW_open.mem_nhds hzW)))
      · have hev : (fun x ↦ φ x * d x) =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds
            fun ht ↦ hzW (hφ_W ht)] with x hx
          simp [image_eq_zero_of_notMem_tsupport hx]
        exact continuousAt_const.congr hev.symm
    have harea_cont : ContinuousOn (fun y ↦ c₁.scale ^ m * graphAreaElement c₁.fn y)
        (ball 0 c₁.radius) := by
      have heq : (fun y ↦ c₁.scale ^ m * graphAreaElement c₁.fn y) =
          fun y ↦ c₁.scale ^ m * √(1 + ∑ i : Fin m, ((∇ c₁.fn y) i) ^ 2) :=
        funext fun y ↦ by rw [graphAreaElement_apply, EuclideanSpace.real_norm_sq_eq]
      rw [heq]
      refine continuousOn_const.mul ((continuousOn_const.add
        (continuousOn_sum_fin fun i ↦ ?_)).sqrt)
      have hgi : ContinuousOn (fun y ↦ (∇ c₁.fn y) i) (ball 0 c₁.radius) := by
        have h1 : (fun y ↦ (∇ c₁.fn y) i) =
            fun y ↦ fderiv ℝ c₁.fn y (EuclideanSpace.single i 1) :=
          funext fun y ↦ gradient_euclidean_apply c₁.fn y i
        rw [h1]
        exact (((c₁.contDiff.of_le (by norm_num)).fderiv_of_isOpen isOpen_ball
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn).clm_apply continuousOn_const
      exact hgi.pow 2
    have hh_cont : ContinuousOn h (ball 0 c₁.radius) :=
      (hφd_cont.comp_continuousOn c₁.contDiffOn_map.continuousOn).mul harea_cont
    have hh_zero_off : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) c₁.radius, y ∉ K₁ → h y = 0 := by
      intro y hyb hyK
      have hnot : c₁.map y ∉ tsupport φ := fun ht ↦ by
        have hsupp : c₁.map y ∈ perimeterSupport (⊤ : Opens _) s ∩ c₁.openDom := by
          rw [c₁.support_inter_openDom]; exact ⟨y, hyb, rfl⟩
        exact hyK ⟨c₁.map y, ⟨hsupp.1, ht⟩, c₁.coord_map y⟩
      simp [h, image_eq_zero_of_notMem_tsupport hnot]
    have hh_K₁ : IntegrableOn h K₁ volume := (hh_cont.mono hK₁_sub).integrableOn_compact hK₁_cpt
    have hh_diff : IntegrableOn h (ball 0 c₁.radius \ K₁) volume := by
      refine (integrableOn_zero (μ := volume) (s := ball 0 c₁.radius \ K₁)).congr_fun
        (fun y hy ↦ (hh_zero_off y hy.1 hy.2).symm)
        (measurableSet_ball.diff hK₁_cpt.isClosed.measurableSet)
    have hunion : K₁ ∪ (ball 0 c₁.radius \ K₁) = ball 0 c₁.radius :=
      union_sdiff_cancel hK₁_sub
    rw [← hunion]
    exact hh_K₁.union hh_diff
  have hopen_nbhd : IsOpen (ball (0 : EuclideanSpace ℝ (Fin m)) c₁.radius ∩
      c₁.map ⁻¹' ball z₀ (r / 2)) :=
    c₁.contDiffOn_map.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ball
  have hy₁_nbhd : y₁ ∈ ball (0 : EuclideanSpace ℝ (Fin m)) c₁.radius ∩
      c₁.map ⁻¹' ball z₀ (r / 2) :=
    ⟨hy₁, by simp [z₀, half_pos hr_pos]⟩
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hopen_nbhd y₁ hy₁_nbhd
  let c₀ : ℝ := d z₀ / 2 * c₁.scale ^ m
  have hc₀_pos : 0 < c₀ := mul_pos (half_pos hσ_pos) (pow_pos c₁.scale_pos m)
  have hη_ball : ball y₁ η ⊆ ball 0 c₁.radius := fun y hy ↦ (hη_sub hy).1
  have hle_on : ∀ y ∈ ball y₁ η, c₀ ≤ h y := fun y hy ↦ by
    have hmap_r2 : c₁.map y ∈ ball z₀ (r / 2) := (hη_sub hy).2
    have hmap_r : c₁.map y ∈ ball z₀ r := ball_subset_ball hr2_lt.le hmap_r2
    have hφ_one : φ (c₁.map y) = 1 := by
      refine smoothStepDown_eq_one hr2_sq ?_
      have hlt : ‖c₁.map y - z₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hmap_r2
      nlinarith [norm_nonneg (c₁.map y - z₀)]
    have hd_ge : d z₀ / 2 ≤ d (c₁.map y) := (hr_sub hmap_r).2.le
    have harea_ge : 1 ≤ graphAreaElement c₁.fn y := by
      rw [graphAreaElement_apply]
      calc (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ ≤ √(1 + ‖∇ c₁.fn y‖ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    have hscale_le : c₁.scale ^ m ≤ c₁.scale ^ m * graphAreaElement c₁.fn y :=
      le_mul_of_one_le_right (pow_nonneg c₁.scale_pos.le m) harea_ge
    dsimp only [h, c₀]
    rw [hφ_one, one_mul]
    exact mul_le_mul hd_ge hscale_le (pow_nonneg c₁.scale_pos.le m) (by linarith [hσ_pos])
  have hvol_pos : 0 < volume.real (ball y₁ η) :=
    ENNReal.toReal_pos (measure_ball_pos volume y₁ hη_pos).ne' measure_ball_lt_top.ne
  have hpos_int : 0 < ∫ y in ball 0 c₁.radius, h y := by
    calc (0 : ℝ) < volume.real (ball y₁ η) * c₀ := mul_pos hvol_pos hc₀_pos
      _ = ∫ _ in ball y₁ η, c₀ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in ball y₁ η, h y :=
        setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) (hh_int.mono_set hη_ball)
          measurableSet_ball hle_on
      _ ≤ ∫ y in ball 0 c₁.radius, h y :=
        setIntegral_mono_set hh_int
          (ae_restrict_of_forall_mem measurableSet_ball hh_nonneg)
          (Eventually.of_forall hη_ball)
  linarith

end ChartLaplacian

section SmoothMinimalCone

variable {m : ℕ}

/-- A smooth minimal cone in `ℝ^{m+1}` is a global perimeter minimizer `C` that is a.e. positively
dilation-invariant, contains `0` in its perimeter support, and admits a `SmoothMinimalChart`
around every nonzero point of `perimeterSupport ⊤ C`. -/
structure IsSmoothMinimalCone (C : Set (EuclideanSpace ℝ (Fin (m + 1)))) : Prop where
  /-- Global perimeter minimizer on `⊤`. -/
  isMinimizer : IsPerimeterMinimizerOn (⊤ : Opens _) C
  /-- The vertex `0` lies in the perimeter support. -/
  zero_mem : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ perimeterSupport (⊤ : Opens _) C
  /-- Positive dilation invariance up to Lebesgue-null sets. -/
  cone_ae : ∀ t : ℝ, 0 < t → ((t • ·) ⁻¹' C : Set _) =ᵐ[volume] C
  /-- Local `C⁴` minimal graphical regularity away from the origin. -/
  smooth_off_zero : ∀ z ∈ perimeterSupport (⊤ : Opens _) C, z ≠ 0 →
    ∃ c : SmoothMinimalChart C, z ∈ c.openDom

/-- Rescale a `SmoothMinimalChart` on a positively dilation-invariant set by `t > 0`. -/
noncomputable def SmoothMinimalChart.smul {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (c : SmoothMinimalChart C) {t : ℝ} (ht : 0 < t)
    (hcone : ((t • ·) ⁻¹' C : Set _) =ᵐ[volume] C) : SmoothMinimalChart C where
  base := t • c.base
  scale := t * c.scale
  scale_pos := mul_pos ht c.scale_pos
  rot := c.rot
  fn := c.fn
  radius := c.radius
  radius_pos := c.radius_pos
  height := c.height
  height_pos := c.height_pos
  contDiff := c.contDiff
  fn_bound := c.fn_bound
  minimal := c.minimal
  support_eq := by
    have hae : c.rot ⁻¹' (((t * c.scale) • ·) ⁻¹' ((· + t • c.base) ⁻¹' C)) =ᵐ[volume]
        c.rot ⁻¹' ((c.scale • ·) ⁻¹' ((· + c.base) ⁻¹' C)) := by
      have hpre : c.rot ⁻¹' (((t * c.scale) • ·) ⁻¹' ((· + t • c.base) ⁻¹' C)) =
          c.rot ⁻¹' ((c.scale • ·) ⁻¹' ((· + c.base) ⁻¹' ((t • ·) ⁻¹' C))) := by
        ext w; simp only [mem_preimage, mul_smul, ← smul_add]
      rw [hpre]
      have h1 : (· + c.base) ⁻¹' ((t • ·) ⁻¹' C) =ᵐ[volume] (· + c.base) ⁻¹' C :=
        (measurePreserving_add_right volume c.base).quasiMeasurePreserving.preimage_ae_eq hcone
      have hqmp_smul : QuasiMeasurePreserving (c.scale • · : EuclideanSpace ℝ (Fin (m + 1)) → _)
          volume volume := by
        refine ⟨(continuous_const_smul c.scale).measurable.aemeasurable,
          Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ ?_⟩
        rw [Measure.map_apply (continuous_const_smul c.scale).measurable hA,
          Measure.addHaar_preimage_smul volume c.scale_pos.ne' A, hA0, mul_zero]
      have h2 := hqmp_smul.preimage_ae_eq h1
      exact c.rot.measurePreserving.quasiMeasurePreserving.preimage_ae_eq h2
    have hsupp := perimeterSupport_congr_ae (Ω := (⊤ : Opens _))
      (by simpa [Measure.restrict_univ] using hae)
    rw [hsupp]
    exact c.support_eq
  ae_subgraph := by
    let S₁ := c.rot ⁻¹' (((t * c.scale) • ·) ⁻¹' ((· + t • c.base) ⁻¹' C))
    let S₀ := c.rot ⁻¹' ((c.scale • ·) ⁻¹' ((· + c.base) ⁻¹' C))
    have hnull : volume (S₁ ∆ S₀) = 0 := by
      have hpre : S₁ ∆ S₀ =
          c.rot ⁻¹' ((c.scale • ·) ⁻¹' ((· + c.base) ⁻¹' (((t • ·) ⁻¹' C) ∆ C))) := by
        ext w
        simp only [S₁, S₀, mem_symmDiff, mem_preimage, mul_smul, ← smul_add]
      rw [hpre]
      have h0 : volume (((t • ·) ⁻¹' C) ∆ C) = 0 :=
        MeasureTheory.ae_eq_set.mp hcone |>.elim fun h1 h2 ↦
          measure_union_null h1 h2
      have h1 : volume ((· + c.base) ⁻¹' (((t • ·) ⁻¹' C) ∆ C)) = 0 :=
        (measurePreserving_add_right volume c.base).quasiMeasurePreserving.preimage_null h0
      have h2 : volume ((c.scale • ·) ⁻¹' ((· + c.base) ⁻¹' (((t • ·) ⁻¹' C) ∆ C))) = 0 := by
        rw [Measure.addHaar_preimage_smul volume c.scale_pos.ne', h1, mul_zero]
      exact c.rot.measurePreserving.quasiMeasurePreserving.preimage_null h2
    refine measure_mono_null (fun w hw ↦ ?_) (measure_union_null hnull c.ae_subgraph)
    by_cases hw0 : w ∈ S₁ ∆ S₀
    · exact Or.inl hw0
    · refine Or.inr ⟨?_, hw.2⟩
      have hw1 := hw.1
      simp only [S₁, S₀, mem_symmDiff] at hw1 hw0 ⊢
      tauto

@[simp] lemma SmoothMinimalChart.smul_base {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (c : SmoothMinimalChart C) {t : ℝ} (ht : 0 < t)
    (hcone : ((t • ·) ⁻¹' C : Set _) =ᵐ[volume] C) :
    (c.smul ht hcone).base = t • c.base := by
  rfl

@[simp] lemma SmoothMinimalChart.smul_scale {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (c : SmoothMinimalChart C) {t : ℝ} (ht : 0 < t)
    (hcone : ((t • ·) ⁻¹' C : Set _) =ᵐ[volume] C) :
    (c.smul ht hcone).scale = t * c.scale := by
  rfl

@[simp] lemma SmoothMinimalChart.smul_rot {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (c : SmoothMinimalChart C) {t : ℝ} (ht : 0 < t)
    (hcone : ((t • ·) ⁻¹' C : Set _) =ᵐ[volume] C) :
    (c.smul ht hcone).rot = c.rot := by
  rfl

@[simp] lemma SmoothMinimalChart.smul_fn {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (c : SmoothMinimalChart C) {t : ℝ} (ht : 0 < t)
    (hcone : ((t • ·) ⁻¹' C : Set _) =ᵐ[volume] C) :
    (c.smul ht hcone).fn = c.fn := by
  rfl

@[simp] lemma SmoothMinimalChart.smul_radius {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (c : SmoothMinimalChart C) {t : ℝ} (ht : 0 < t)
    (hcone : ((t • ·) ⁻¹' C : Set _) =ᵐ[volume] C) :
    (c.smul ht hcone).radius = c.radius := by
  rfl

@[simp] lemma SmoothMinimalChart.smul_map {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (c : SmoothMinimalChart C) {t : ℝ} (ht : 0 < t)
    (hcone : ((t • ·) ⁻¹' C : Set _) =ᵐ[volume] C) (y : EuclideanSpace ℝ (Fin m)) :
    (c.smul ht hcone).map y = t • c.map y := by
  rw [map_eq, map_eq, smul_base, smul_scale, smul_rot, smul_fn, smul_add, mul_smul]

lemma IsSmoothMinimalCone.smul_mem_perimeterSupport {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hC : IsSmoothMinimalCone C) {t : ℝ} (ht : 0 < t) {z : EuclideanSpace ℝ (Fin (m + 1))} :
    t • z ∈ perimeterSupport (⊤ : Opens _) C ↔ z ∈ perimeterSupport (⊤ : Opens _) C := by
  have h1 := mem_perimeterSupport_preimage_smul ht C z
  have h2 := perimeterSupport_congr_ae (Ω := (⊤ : Opens _))
    (by simpa [Measure.restrict_univ] using hC.cone_ae t ht)
  rw [h2] at h1
  exact h1.symm

lemma IsSmoothMinimalCone.mem_reducedBoundary_of_mem_perimeterSupport
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hC : IsSmoothMinimalCone C)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ perimeterSupport (⊤ : Opens _) C) (hz0 : z ≠ 0) :
    z ∈ reducedBoundary volume (⊤ : Opens _) C := by
  obtain ⟨c, hdom⟩ := hC.smooth_off_zero z hz hz0
  obtain ⟨hy, hmap⟩ := c.map_coord_eq ⟨hz, hdom⟩
  rw [← hmap]
  exact (c.mem_reducedBoundary_and_outerNormal hC.isMinimizer.1 hy).1

lemma IsSmoothMinimalCone.outerNormal_smul {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hC : IsSmoothMinimalCone C) {t : ℝ} (ht : 0 < t) {z : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ reducedBoundary volume (⊤ : Opens _) C) :
    outerNormal volume (⊤ : Opens _) C (t • z) = outerNormal volume (⊤ : Opens _) C z := by
  have hmin_t : HasLocallyFinitePerimeterOn volume (⊤ : Opens _) ((t • ·) ⁻¹' C) :=
    (hC.isMinimizer.preimage_smul ht).1
  have hae : ((t • ·) ⁻¹' C : Set _) =ᵐ[
      volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) : Set _)] C := by
    simpa [Measure.restrict_univ] using hC.cone_ae t ht
  have heq := mem_reducedBoundary_and_outerNormal_eq_of_ae_eq_restrict
    hmin_t hC.isMinimizer.1 hae (z := z) trivial
  have hzt : z ∈ reducedBoundary volume (⊤ : Opens _) ((t • ·) ⁻¹' C) := heq.1.mpr hz
  have htz : t • z ∈ reducedBoundary volume (⊤ : Opens _) C :=
    (mem_reducedBoundary_preimage_smul ht).mp hzt
  have hon := outerNormal_preimage_smul ht htz
  rw [← hon, heq.2 hzt]

lemma IsSmoothMinimalCone.smoothSecondFFNormSq_smul {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hC : IsSmoothMinimalCone C) {t : ℝ} (ht : 0 < t) {z : EuclideanSpace ℝ (Fin (m + 1))}
    (hz : z ∈ perimeterSupport (⊤ : Opens _) C) (hz0 : z ≠ 0) :
    smoothSecondFFNormSq C (t • z) = t⁻¹ ^ 2 * smoothSecondFFNormSq C z := by
  obtain ⟨c, hdom⟩ := hC.smooth_off_zero z hz hz0
  obtain ⟨hy, hmap⟩ := c.map_coord_eq ⟨hz, hdom⟩
  let y := c.coord z
  have hy' : y ∈ ball (0 : EuclideanSpace ℝ (Fin m)) c.radius := hy
  have hmap' : c.map y = z := hmap
  let cs := c.smul ht (hC.cone_ae t ht)
  have hmap_s : cs.map y = t • z := by simp [cs, hmap']
  rw [← hmap_s, smoothSecondFFNormSq_chart_map hC.isMinimizer.1 cs (by simpa [cs] using hy'),
    ← hmap', smoothSecondFFNormSq_chart_map hC.isMinimizer.1 c hy']
  simp only [cs, SmoothMinimalChart.smul_scale, SmoothMinimalChart.smul_fn, mul_inv_rev, mul_pow]
  ring

/-- At every nonzero point of a smooth minimal cone, the position vector is orthogonal to the
outer unit normal: `⟪z, ν_C(z)⟫ = 0`. -/
theorem IsSmoothMinimalCone.inner_self_outerNormal_eq_zero
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hC : IsSmoothMinimalCone C)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ perimeterSupport (⊤ : Opens _) C) (hz0 : z ≠ 0) :
    ⟪z, outerNormal volume (⊤ : Opens _) C z⟫ = 0 := by
  obtain ⟨c, hdom⟩ := hC.smooth_off_zero z hz hz0
  obtain ⟨hy₀, hmap₀⟩ := c.map_coord_eq ⟨hz, hdom⟩
  let y₀ := c.coord z
  have hray_cont : Continuous (fun t : ℝ ↦ t • z) := continuous_id.smul continuous_const
  have hnhds : {t : ℝ | 0 < t ∧ t • z ∈ c.openDom} ∈ 𝓝 (1 : ℝ) :=
    inter_mem (isOpen_Ioi.mem_nhds zero_lt_one)
      (hray_cont.continuousAt.preimage_mem_nhds (c.isOpen_openDom.mem_nhds (by simpa using hdom)))
  have heq_ev : (fun t : ℝ ↦ c.simInv (t • z)) =ᶠ[𝓝 (1 : ℝ)]
      fun t : ℝ ↦ graphImmersion c.fn (c.coord (t • z)) := by
    filter_upwards [hnhds] with t ht
    have hts : t • z ∈ perimeterSupport (⊤ : Opens _) C :=
      (hC.smul_mem_perimeterSupport ht.1).mpr hz
    have hmap_t := (c.map_coord_eq ⟨hts, ht.2⟩).2
    have hsim := congrArg c.simInv hmap_t
    rw [c.map_eq, ← c.sim_eq, c.simInv_sim] at hsim
    exact hsim.symm
  have hd_lhs : HasDerivAt (fun t : ℝ ↦ c.simInv (t • z))
      (c.rot.symm (c.scale⁻¹ • z)) (1 : ℝ) := by
    have hfun : (fun t : ℝ ↦ c.simInv (t • z)) =
        fun t ↦ c.rot.symm (c.scale⁻¹ • (t • z - c.base)) := funext fun t ↦ c.simInv_eq _
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ ↦ t • z - c.base) z (1 : ℝ) := by
      simpa using ((hasDerivAt_id (1 : ℝ)).smul_const z).sub_const c.base
    have h2 := h1.const_smul c.scale⁻¹
    exact c.rot.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      (1 : ℝ) h2
  have hcoord_d : DifferentiableAt ℝ (fun t : ℝ ↦ c.coord (t • z)) (1 : ℝ) :=
    (c.contDiff_coord.differentiable (by simp) _).comp (1 : ℝ)
      ((differentiableAt_id.smul_const z))
  let v : EuclideanSpace ℝ (Fin m) := deriv (fun t : ℝ ↦ c.coord (t • z)) (1 : ℝ)
  have hcoord_hd : HasDerivAt (fun t : ℝ ↦ c.coord (t • z)) v (1 : ℝ) := hcoord_d.hasDerivAt
  have hfn_d : DifferentiableAt ℝ c.fn y₀ :=
    (c.contDiff.contDiffAt (isOpen_ball.mem_nhds hy₀)).differentiableAt (by norm_num)
  have hgi_hd : HasFDerivAt (graphImmersion c.fn)
      ((graphSplitCLE m).toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ c.fn y₀))) y₀ := by
    have hfun : graphImmersion c.fn = fun y ↦ graphSplitCLE m (y, c.fn y) :=
      funext fun y ↦ (graphSplitCLE_eq_graphImmersion c.fn y).symm
    rw [hfun]
    exact (graphSplitCLE m).toContinuousLinearMap.hasFDerivAt.comp y₀
      ((hasFDerivAt_id y₀).prodMk hfn_d.hasFDerivAt)
  have hd_rhs : HasDerivAt (fun t : ℝ ↦ graphImmersion c.fn (c.coord (t • z)))
      (graphSplitCLE m (v, fderiv ℝ c.fn y₀ v)) (1 : ℝ) := by
    have h0 : c.coord ((1 : ℝ) • z) = y₀ := by simp [y₀]
    have hgi_hd' : HasFDerivAt (graphImmersion c.fn)
        ((graphSplitCLE m).toContinuousLinearMap.comp
          ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ c.fn y₀))) (c.coord ((1 : ℝ) • z)) := by
      rwa [h0]
    exact hgi_hd'.comp_hasDerivAt (1 : ℝ) hcoord_hd
  have hderiv_eq : c.rot.symm (c.scale⁻¹ • z) = graphSplitCLE m (v, fderiv ℝ c.fn y₀ v) :=
    hd_lhs.unique (hd_rhs.congr_of_eventuallyEq heq_ev)
  have horth : ⟪graphSplitCLE m (v, fderiv ℝ c.fn y₀ v), graphUpwardNormal c.fn y₀⟫ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
    simp only [graphSplitCLE_castSucc, graphSplitCLE_last, graphUpwardNormal_castSucc,
      graphUpwardNormal_last, RCLike.inner_apply, conj_trivial]
    have hsum : ∑ i : Fin m, -((graphAreaElement c.fn y₀)⁻¹ * (∇ c.fn y₀) i) * v i =
        -(graphAreaElement c.fn y₀)⁻¹ * ⟪∇ c.fn y₀, v⟫ := by
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have hsum' : ∑ i : Fin m, -(graphAreaElement c.fn y₀)⁻¹ * (∇ c.fn y₀) i * v i =
        -(graphAreaElement c.fn y₀)⁻¹ * ⟪∇ c.fn y₀, v⟫ := by
      simpa [neg_mul] using hsum
    rw [hsum', inner_gradient_left]
    ring
  have hrot_inner : ⟪c.rot.symm (c.scale⁻¹ • z), graphUpwardNormal c.fn y₀⟫ = 0 := by
    rw [hderiv_eq, horth]
  have hnorm : outerNormal volume (⊤ : Opens _) C z = c.rot (graphUpwardNormal c.fn y₀) := by
    have h := (c.mem_reducedBoundary_and_outerNormal hC.isMinimizer.1 hy₀).2
    rwa [hmap₀] at h
  rw [← c.rot.inner_map_map, LinearIsometryEquiv.apply_symm_apply, inner_smul_left,
    conj_trivial] at hrot_inner
  rw [hnorm]
  exact (mul_eq_zero.mp hrot_inner).resolve_left (inv_ne_zero c.scale_pos.ne')

end SmoothMinimalCone

end TauCeti
