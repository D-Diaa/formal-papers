/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticLef.EllipticAtlas

/-!
# Smooth Density Cocycle, Atlas Integral, and Orthonormal Bundle Frames

Builds the measure-theoretic and Riemannian-bundle layer over a `FixedPtAtlas`:

1. **Smooth positive density cocycle and atlas integral**: constructs smooth positive chart
   densities `ρ_i` satisfying the exact Jacobian cocycle `ρ_k = (ρ_i ∘ τ_{ki}) * |det Dτ_{ki}|`
   and `ρ = 1` on each fixed-point outer ball, compactly supported smooth chart weights
   `chartWeight i = (γ_i ∘ csymm_i) * √ρ_i`, and `atlasIntegral` with exact chart and
   fixed-point-ball localization.
2. **Smooth Gram–Schmidt and orthonormal bundle frames (`TauCeti.OrthoFrame`)**: proves smooth
   Gram–Schmidt orthonormalization in `Fin r → ℝ` and constructs a smooth positive-definite fiber
   metric and local orthonormal frames `frame i` with smooth orthogonal transition matrices
   `transMat i j` and smooth local matrices `liftMat` of geometric bundle lifts.
-/

@[expose] public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix

/-! ### 1. Smooth Positive Density Cocycle and Atlas Integral -/

section DensityAndIntegral

open PaperLib.Geometry.IndexTheory TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {f : M → M} {U : M → Set M}

namespace PaperLib.Geometry.IndexTheory.FixedPtAtlas

variable (A : FixedPtAtlas I f U)

/-- Smooth positive density `ρ_i` in chart `i`, built from `γ_j²` and transition Jacobians. -/
def density (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)) : ℝ :=
  ∑ j : Fin A.m,
    (A.bigDom j).indicator
      (fun _ ↦ (A.γ j (A.csymm i y)) ^ 2 * |(fderiv ℝ (A.transition i j) y).det|)
      (A.csymm i y)

theorem density_def (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)) :
    A.density i y =
      ∑ j : Fin A.m,
        (A.bigDom j).indicator
          (fun _ ↦ (A.γ j (A.csymm i y)) ^ 2 * |(fderiv ℝ (A.transition i j) y).det|)
          (A.csymm i y) := rfl

theorem density_pos [IsManifold I ∞ M] {i : Fin A.m}
    {y : CoordinateSpace (Module.finrank ℝ E)} (hy : y ∈ ball 0 (2 * A.radius i)) :
    0 < A.density i y := by
  have hterm_nn : ∀ j : Fin A.m,
      0 ≤ (A.bigDom j).indicator
        (fun _ ↦ (A.γ j (A.csymm i y)) ^ 2 * |(fderiv ℝ (A.transition i j) y).det|)
        (A.csymm i y) := by
    intro j
    by_cases hmem : A.csymm i y ∈ A.bigDom j
    · rw [Set.indicator_of_mem hmem]
      exact mul_nonneg (sq_nonneg _) (abs_nonneg _)
    · rw [Set.indicator_of_notMem hmem]
  have hex : ∃ j : Fin A.m, A.γ j (A.csymm i y) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ j : Fin A.m, (A.γ j (A.csymm i y)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hall j, zero_pow two_ne_zero]
    rw [A.sum_γ_sq] at h0
    exact one_ne_zero h0
  rcases hex with ⟨j, hj⟩
  have hdom : A.csymm i y ∈ A.dom j := by
    rw [A.dom_eq]
    exact A.tsupport_γ_subset j (subset_tsupport _ hj)
  have hmem : A.csymm i y ∈ A.bigDom j := A.dom_subset_bigDom j hdom
  have hov : y ∈ A.overlap i j := by
    rw [A.overlap_eq]
    exact ⟨hy, hmem⟩
  have hdet_pos : 0 < |(fderiv ℝ (A.transition i j) y).det| :=
    abs_pos.mpr (A.fderiv_transition_det_ne_zero hov)
  have hj_pos : 0 < (A.bigDom j).indicator
      (fun _ ↦ (A.γ j (A.csymm i y)) ^ 2 * |(fderiv ℝ (A.transition i j) y).det|)
      (A.csymm i y) := by
    rw [Set.indicator_of_mem hmem]
    exact mul_pos (sq_pos_of_ne_zero hj) hdet_pos
  rw [density_def]
  exact Finset.sum_pos' (fun k _ ↦ hterm_nn k) ⟨j, Finset.mem_univ j, hj_pos⟩

theorem contDiffAt_density [IsManifold I ∞ M] {i : Fin A.m}
    {y : CoordinateSpace (Module.finrank ℝ E)} (hy : y ∈ ball 0 (2 * A.radius i)) :
    ContDiffAt ℝ ∞ (A.density i) y := by
  rw [show A.density i = fun z ↦ ∑ j : Fin A.m,
      (A.bigDom j).indicator
        (fun _ ↦ (A.γ j (A.csymm i z)) ^ 2 * |(fderiv ℝ (A.transition i j) z).det|)
        (A.csymm i z) from funext (A.density_def i)]
  refine ContDiffAt.sum fun j _ ↦ ?_
  by_cases hmem : A.csymm i y ∈ A.bigDom j
  · have hov : y ∈ A.overlap i j := by rw [A.overlap_eq]; exact ⟨hy, hmem⟩
    have hev : (fun z ↦ (A.bigDom j).indicator
        (fun _ ↦ (A.γ j (A.csymm i z)) ^ 2 * |(fderiv ℝ (A.transition i j) z).det|)
        (A.csymm i z)) =ᶠ[𝓝 y]
        (fun z ↦ (A.γ j (A.csymm i z)) ^ 2 *
          Real.sqrt (((fderiv ℝ (A.transition i j) z).det) ^ 2)) := by
      filter_upwards [(A.isOpen_overlap i j).mem_nhds hov] with z hz
      rw [A.overlap_eq] at hz
      rw [Set.indicator_of_mem (Set.mem_preimage.mp hz.2), Real.sqrt_sq_eq_abs]
    have hγc : ContDiffAt ℝ ∞ (fun z ↦ A.γ j (A.csymm i z)) y := by
      have h1 : ContMDiffAt 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) I ∞ (A.csymm i) y := by
        rw [A.csymm_eq]
        exact contMDiffAt_centeredChartSymm I isOpen_ball (fun _ hz ↦ A.target_subset_ball i hz) hy
      exact contMDiffAt_iff_contDiffAt.mp (((A.γ j).contMDiff _).comp y h1)
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ (A.transition i j)) y :=
      (A.contDiffAt_transition hov).fderiv_right (by simp)
    have hdet : ContDiffAt ℝ ∞ (fun z ↦ (fderiv ℝ (A.transition i j) z).det) y :=
      (contDiff_clm_det.contDiffAt).comp y hfd
    have hdet2_ne : ((fderiv ℝ (A.transition i j) y).det) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (A.fderiv_transition_det_ne_zero hov)
    have hsqrt : ContDiffAt ℝ ∞
        (fun z ↦ Real.sqrt (((fderiv ℝ (A.transition i j) z).det) ^ 2)) y :=
      (Real.contDiffAt_sqrt hdet2_ne).comp y (hdet.pow 2)
    exact ((hγc.pow 2).mul hsqrt).congr_of_eventuallyEq hev
  · have hnot_ts : A.csymm i y ∉ tsupport (A.γ j) := fun h ↦ by
      have hdom : A.csymm i y ∈ A.dom j := by
        rw [A.dom_eq]
        exact A.tsupport_γ_subset j h
      exact hmem (A.dom_subset_bigDom j hdom)
    have hzero_x : ∀ᶠ x in 𝓝 (A.csymm i y), A.γ j x = 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hnot_ts
    have hcs_cont : ContinuousAt (A.csymm i) y := by
      rw [A.csymm_eq]
      exact (continuousOn_centeredChartSymm I (fun _ hz ↦ A.target_subset_ball i hz)).continuousAt
        (isOpen_ball.mem_nhds hy)
    have hev : (fun z ↦ (A.bigDom j).indicator
        (fun _ ↦ (A.γ j (A.csymm i z)) ^ 2 * |(fderiv ℝ (A.transition i j) z).det|)
        (A.csymm i z)) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hcs_cont.preimage_mem_nhds hzero_x] with z hz
      by_cases hzm : A.csymm i z ∈ A.bigDom j
      · rw [Set.indicator_of_mem hzm, hz, zero_pow two_ne_zero, zero_mul]
      · rw [Set.indicator_of_notMem hzm]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Exact Jacobian density cocycle on chart overlaps. -/
theorem density_cocycle [IsManifold I ∞ M] {k i : Fin A.m}
    {y : CoordinateSpace (Module.finrank ℝ E)} (hy : y ∈ A.overlap k i) :
    A.density k y = A.density i (A.transition k i y) * |(fderiv ℝ (A.transition k i) y).det| := by
  rw [density_def, density_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [A.csymm_transition hy]
  by_cases hmem : A.csymm k y ∈ A.bigDom j
  · have hyj : y ∈ A.overlap k j := by
      rw [A.overlap_eq] at hy ⊢; exact ⟨hy.1, hmem⟩
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, mul_assoc]
    congr 1
    rw [A.fderiv_transition_comp hy hyj, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, abs_mul]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_mul]

/-- The density in each fixed-point chart is identically `1` on the outer isolation ball. -/
theorem density_fixChart_eq_one {p : {x : M // f x = x}}
    {y : CoordinateSpace (Module.finrank ℝ E)} (hy : y ∈ ball 0 (A.fixOuterRadius p)) :
    A.density (A.fixChart p) y = 1 := by
  let i := A.fixChart p
  have hx : A.csymm i y ∈ A.fixBall p := by
    rw [A.fixBall_eq, A.csymm_eq, A.center_fixChart p]
    exact ⟨y, hy, rfl⟩
  have hy2 : y ∈ ball 0 (2 * A.radius i) := by
    have hlt := A.fixOuterRadius_le p
    have hr := A.radius_pos i
    exact ball_subset_ball (by linarith) hy
  rw [density_def]
  rw [Finset.sum_eq_single i]
  · have hmem : A.csymm i y ∈ A.bigDom i := A.dom_subset_bigDom i (A.fixBall_subset_dom p hx)
    rw [Set.indicator_of_mem hmem, A.γ_fixChart_eq_one hx, one_pow, one_mul,
      A.fderiv_transition_self hy2, ContinuousLinearMap.det]
    simp
  · intro j _ hji
    have hnot : A.csymm i y ∉ A.bigDom j := fun hmem ↦ by
      rw [A.bigDom_eq] at hmem
      rw [A.fixBall_eq] at hx
      exact Set.disjoint_left.mp (A.disjoint_bigDom_fixBall p j hji) hmem hx
    rw [Set.indicator_of_notMem hnot]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Compactly supported smooth chart weight `w_i(y) = γ_i(csymm_i y) * √(ρ_i(y))` extended by `0`
outside `ball 0 (radius i)`. Its square equals `(γ_i ∘ csymm_i)² * ρ_i`. -/
def chartWeight (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)) : ℝ :=
  (ball (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius i)).indicator
    (fun z ↦ A.γ i (A.csymm i z) * Real.sqrt (A.density i z)) y

theorem chartWeight_def (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)) :
    A.chartWeight i y =
      (ball (0 : CoordinateSpace (Module.finrank ℝ E)) (A.radius i)).indicator
        (fun z ↦ A.γ i (A.csymm i z) * Real.sqrt (A.density i z)) y := rfl

theorem chartWeight_sq [IsManifold I ∞ M] (i : Fin A.m)
    {y : CoordinateSpace (Module.finrank ℝ E)} (hy : y ∈ ball 0 (A.radius i)) :
    (A.chartWeight i y) ^ 2 = (A.γ i (A.csymm i y)) ^ 2 * A.density i y := by
  have hy2 : y ∈ ball 0 (2 * A.radius i) := by
    have hr := A.radius_pos i; exact ball_subset_ball (by linarith) hy
  rw [chartWeight_def, Set.indicator_of_mem hy, mul_pow,
    Real.sq_sqrt (le_of_lt (A.density_pos hy2))]

theorem contDiff_chartWeight [CompactSpace M] [IsManifold I ∞ M] (i : Fin A.m) :
    ContDiff ℝ ∞ (A.chartWeight i) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ ball 0 (A.radius i)
  · have hy2 : y ∈ ball 0 (2 * A.radius i) := by
      have hr := A.radius_pos i; exact ball_subset_ball (by linarith) hy
    have hev : A.chartWeight i =ᶠ[𝓝 y]
        fun z ↦ A.γ i (A.csymm i z) * Real.sqrt (A.density i z) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      rw [chartWeight_def, Set.indicator_of_mem hz]
    have hγc : ContDiffAt ℝ ∞ (fun z ↦ A.γ i (A.csymm i z)) y := by
      have h1 : ContMDiffAt 𝓘(ℝ, CoordinateSpace (Module.finrank ℝ E)) I ∞ (A.csymm i) y := by
        rw [A.csymm_eq]
        exact contMDiffAt_centeredChartSymm I isOpen_ball
          (fun _ hz ↦ A.target_subset_ball i hz) hy2
      exact contMDiffAt_iff_contDiffAt.mp (((A.γ i).contMDiff _).comp y h1)
    have hsq : ContDiffAt ℝ ∞ (fun z ↦ Real.sqrt (A.density i z)) y :=
      (Real.contDiffAt_sqrt (ne_of_gt (A.density_pos hy2))).comp y (A.contDiffAt_density hy2)
    exact (hγc.mul hsq).congr_of_eventuallyEq hev
  · let K : Set (CoordinateSpace (Module.finrank ℝ E)) := A.cmap i '' tsupport (A.γ i)
    have hdom_src : centeredChartSymm I (A.center i) '' ball 0 (A.radius i) ⊆
        (extChartAt I (A.center i)).source := by
      rw [← A.dom_eq]
      exact A.dom_subset_source i
    have hK_comp : IsCompact K := by
      dsimp only [K]
      rw [A.cmap_eq]
      exact (isClosed_tsupport _).isCompact.image_of_continuousOn
        ((continuousOn_centeredChart I (A.center i)).mono
          ((A.tsupport_γ_subset i).trans hdom_src))
    have hK_sub : K ⊆ ball 0 (A.radius i) := by
      rintro _ ⟨x, hx, rfl⟩
      have hdom : x ∈ A.dom i := by
        rw [A.dom_eq]
        exact A.tsupport_γ_subset i hx
      exact A.cmap_mem_ball_of_mem_dom hdom
    have hyK : y ∉ K := fun h ↦ hy (hK_sub h)
    have hev : A.chartWeight i =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hyK] with z hz
      rw [chartWeight_def]
      by_cases hzb : z ∈ ball 0 (A.radius i)
      · rw [Set.indicator_of_mem hzb]
        have hnot : A.csymm i z ∉ tsupport (A.γ i) := by
          intro hts
          have h2 : z ∈ closedBall 0 (2 * A.radius i) := by
            have hr := A.radius_pos i
            exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hzb)
          exact hz ⟨A.csymm i z, hts, A.cmap_csymm h2⟩
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul]
      · rw [Set.indicator_of_notMem hzb]
    exact contDiffAt_const.congr_of_eventuallyEq hev

theorem tsupport_chartWeight_subset [CompactSpace M] (i : Fin A.m) :
    tsupport (A.chartWeight i) ⊆ ball 0 (A.radius i) := by
  let K : Set (CoordinateSpace (Module.finrank ℝ E)) := A.cmap i '' tsupport (A.γ i)
  have hdom_src : centeredChartSymm I (A.center i) '' ball 0 (A.radius i) ⊆
      (extChartAt I (A.center i)).source := by
    rw [← A.dom_eq]
    exact A.dom_subset_source i
  have hK_comp : IsCompact K := by
    dsimp only [K]
    rw [A.cmap_eq]
    exact (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_centeredChart I (A.center i)).mono
        ((A.tsupport_γ_subset i).trans hdom_src))
  have hK_sub : K ⊆ ball 0 (A.radius i) := by
    rintro _ ⟨x, hx, rfl⟩
    have hdom : x ∈ A.dom i := by
      rw [A.dom_eq]
      exact A.tsupport_γ_subset i hx
    exact A.cmap_mem_ball_of_mem_dom hdom
  have hsupp : Function.support (A.chartWeight i) ⊆ K := by
    intro y hy
    rw [Function.mem_support, chartWeight_def] at hy
    by_cases hzb : y ∈ ball 0 (A.radius i)
    · rw [Set.indicator_of_mem hzb] at hy
      have hγne : A.γ i (A.csymm i y) ≠ 0 := left_ne_zero_of_mul hy
      have h2 : y ∈ closedBall 0 (2 * A.radius i) := by
        have hr := A.radius_pos i
        exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hzb)
      exact ⟨A.csymm i y, subset_tsupport _ hγne, A.cmap_csymm h2⟩
    · rw [Set.indicator_of_notMem hzb] at hy; exact absurd rfl hy
  exact (closure_minimal hsupp hK_comp.isClosed).trans hK_sub

/-- Smooth manifold integral defined via the atlas partition of unity and density cocycle. -/
def atlasIntegral {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (g : M → F') : F' :=
  ∑ i : Fin A.m,
    ∫ y in ball 0 (A.radius i),
      ((A.γ i (A.csymm i y)) ^ 2 * A.density i y) • g (A.csymm i y)

theorem atlasIntegral_def {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (g : M → F') :
    A.atlasIntegral g =
      ∑ i : Fin A.m,
        ∫ y in ball 0 (A.radius i),
          ((A.γ i (A.csymm i y)) ^ 2 * A.density i y) • g (A.csymm i y) := rfl

theorem atlasIntegral_smul {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (c : ℝ) (g : M → F') :
    A.atlasIntegral (fun x ↦ c • g x) = c • A.atlasIntegral g := by
  simp only [atlasIntegral_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← integral_smul]
  refine setIntegral_congr_fun measurableSet_ball fun y _ ↦ ?_
  rw [smul_comm]

theorem atlasIntegral_add {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {g₁ g₂ : M → F'}
    (hg₁ : ∀ i, IntegrableOn (fun y ↦ ((A.γ i (A.csymm i y)) ^ 2 * A.density i y) •
      g₁ (A.csymm i y)) (ball 0 (A.radius i)))
    (hg₂ : ∀ i, IntegrableOn (fun y ↦ ((A.γ i (A.csymm i y)) ^ 2 * A.density i y) •
      g₂ (A.csymm i y)) (ball 0 (A.radius i))) :
    A.atlasIntegral (fun x ↦ g₁ x + g₂ x) = A.atlasIntegral g₁ + A.atlasIntegral g₂ := by
  simp only [atlasIntegral_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [smul_add]
  exact integral_add (hg₁ i) (hg₂ i)

theorem atlasIntegral_nonneg [IsManifold I ∞ M] {g : M → ℝ} (hg : ∀ x, 0 ≤ g x) :
    0 ≤ A.atlasIntegral g := by
  rw [atlasIntegral_def]
  refine Finset.sum_nonneg fun i _ ↦ setIntegral_nonneg measurableSet_ball fun y hy ↦ ?_
  have hy2 : y ∈ ball 0 (2 * A.radius i) := by
    have hr := A.radius_pos i; exact ball_subset_ball (by linarith) hy
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (le_of_lt (A.density_pos hy2))) (hg _)

/-- Exact localization of `atlasIntegral` to a single chart `k` whenever `g` vanishes outside
`bigDom k`. -/
theorem atlasIntegral_eq_chart_integral [IsManifold I ∞ M]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (k : Fin A.m) {g : M → F'} (hsupp : ∀ x ∉ A.bigDom k, g x = 0)
    (hint : IntegrableOn (fun z ↦ A.density k z • g (A.csymm k z)) (ball 0 (2 * A.radius k))) :
    A.atlasIntegral g =
      ∫ z in ball 0 (2 * A.radius k), A.density k z • g (A.csymm k z) := by
  have hterm : ∀ i : Fin A.m,
      (∫ y in ball 0 (A.radius i),
        ((A.γ i (A.csymm i y)) ^ 2 * A.density i y) • g (A.csymm i y)) =
      ∫ z in ball 0 (2 * A.radius k),
        ((A.γ i (A.csymm k z)) ^ 2 * A.density k z) • g (A.csymm k z) := by
    intro i
    let Fi : CoordinateSpace (Module.finrank ℝ E) → F' :=
      fun y ↦ ((A.γ i (A.csymm i y)) ^ 2 * A.density i y) • g (A.csymm i y)
    have h1 : ∫ y in ball 0 (A.radius i), Fi y = ∫ y in A.overlap i k, Fi y := by
      rw [← integral_indicator measurableSet_ball,
        ← integral_indicator (A.isOpen_overlap i k).measurableSet]
      congr 1; funext y
      by_cases hyb : y ∈ ball 0 (A.radius i)
      · have hy2 : y ∈ ball 0 (2 * A.radius i) := by
          have hr := A.radius_pos i; exact ball_subset_ball (by linarith) hyb
        by_cases hmem : A.csymm i y ∈ A.bigDom k
        · have hov : y ∈ A.overlap i k := by rw [A.overlap_eq]; exact ⟨hy2, hmem⟩
          rw [Set.indicator_of_mem hyb, Set.indicator_of_mem hov]
        · have hnov : y ∉ A.overlap i k := fun h ↦ by rw [A.overlap_eq] at h; exact hmem h.2
          rw [Set.indicator_of_mem hyb, Set.indicator_of_notMem hnov]
          simp [Fi, hsupp _ hmem]
      · rw [Set.indicator_of_notMem hyb]
        by_cases hov : y ∈ A.overlap i k
        · rw [Set.indicator_of_mem hov]
          have hov' : y ∈ ball 0 (2 * A.radius i) ∧ A.csymm i y ∈ A.bigDom k := by
            rwa [A.overlap_eq] at hov
          have hnot_dom : A.csymm i y ∉ A.dom i := by
            intro hdom
            have hcmp := A.cmap_mem_ball_of_mem_dom hdom
            rw [A.cmap_csymm (ball_subset_closedBall hov'.1)] at hcmp
            exact hyb hcmp
          simp [Fi, A.γ_eq_zero_of_not_mem_dom hnot_dom]
        · rw [Set.indicator_of_notMem hov]
    have h2 : ∫ y in A.overlap i k, Fi y =
        ∫ z in A.overlap k i,
          ((A.γ i (A.csymm k z)) ^ 2 * A.density k z) • g (A.csymm k z) := by
      rw [← A.transition_image_overlap k i,
        integral_image_eq_integral_abs_det_fderiv_smul volume
          (A.isOpen_overlap k i).measurableSet
          (fun z hz ↦ ((A.contDiffAt_transition hz).differentiableAt (by simp)).hasFDerivAt
            |>.hasFDerivWithinAt)
          (A.injOn_transition k i)]
      refine setIntegral_congr_fun (A.isOpen_overlap k i).measurableSet fun z hz ↦ ?_
      dsimp only [Fi]
      rw [A.csymm_transition hz, smul_smul, A.density_cocycle hz]
      congr 1; ring
    have h3 : ∫ z in A.overlap k i,
          ((A.γ i (A.csymm k z)) ^ 2 * A.density k z) • g (A.csymm k z) =
        ∫ z in ball 0 (2 * A.radius k),
          ((A.γ i (A.csymm k z)) ^ 2 * A.density k z) • g (A.csymm k z) := by
      rw [← integral_indicator (A.isOpen_overlap k i).measurableSet,
        ← integral_indicator measurableSet_ball]
      congr 1; funext z
      by_cases hzb : z ∈ ball 0 (2 * A.radius k)
      · rw [Set.indicator_of_mem hzb]
        by_cases hmem : A.csymm k z ∈ A.bigDom i
        · have hov : z ∈ A.overlap k i := by rw [A.overlap_eq]; exact ⟨hzb, hmem⟩
          rw [Set.indicator_of_mem hov]
        · have hnov : z ∉ A.overlap k i := fun h ↦ by rw [A.overlap_eq] at h; exact hmem h.2
          rw [Set.indicator_of_notMem hnov]
          have hnot_dom : A.csymm k z ∉ A.dom i := fun hd ↦ hmem (A.dom_subset_bigDom i hd)
          simp [A.γ_eq_zero_of_not_mem_dom hnot_dom]
      · have hnov : z ∉ A.overlap k i := fun h ↦ by rw [A.overlap_eq] at h; exact hzb h.1
        rw [Set.indicator_of_notMem hzb, Set.indicator_of_notMem hnov]
    exact h1.trans (h2.trans h3)
  rw [atlasIntegral_def]
  simp_rw [hterm]
  have hint_i : ∀ i : Fin A.m,
      IntegrableOn (fun z ↦ ((A.γ i (A.csymm k z)) ^ 2 * A.density k z) • g (A.csymm k z))
        (ball 0 (2 * A.radius k)) := by
    intro i
    have hrew : (fun z ↦ ((A.γ i (A.csymm k z)) ^ 2 * A.density k z) • g (A.csymm k z)) =
        (fun z ↦ (A.γ i (A.csymm k z)) ^ 2) • (fun z ↦ A.density k z • g (A.csymm k z)) := by
      funext z; exact mul_smul _ _ _
    rw [hrew]
    refine Integrable.bdd_smul hint 1 ?_ ?_
    · have hc : ContinuousOn (fun z ↦ (A.γ i (A.csymm k z)) ^ 2) (ball 0 (2 * A.radius k)) := by
        have hcs : ContinuousOn (A.csymm k) (ball 0 (2 * A.radius k)) := by
          rw [A.csymm_eq]
          exact continuousOn_centeredChartSymm I fun _ hz ↦ A.target_subset_ball k hz
        exact (((A.γ i).contMDiff.continuous.continuousOn.comp hcs
          (Set.mapsTo_univ _ _)).pow 2)
      exact hc.aestronglyMeasurable measurableSet_ball
    · refine ae_of_all _ fun z ↦ ?_
      have hle : (A.γ i (A.csymm k z)) ^ 2 ≤ 1 := by
        rw [← A.sum_γ_sq (A.csymm k z)]
        exact Finset.single_le_sum (f := fun j ↦ (A.γ j (A.csymm k z)) ^ 2)
          (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hle
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hint_i i)]
  refine setIntegral_congr_fun measurableSet_ball fun z _ ↦ ?_
  have hsum : (∑ i : Fin A.m, ((A.γ i (A.csymm k z)) ^ 2 * A.density k z) • g (A.csymm k z)) =
      ((∑ i : Fin A.m, (A.γ i (A.csymm k z)) ^ 2) * A.density k z) • g (A.csymm k z) := by
    rw [Finset.sum_mul, Finset.sum_smul]
  rw [hsum, A.sum_γ_sq, one_mul]

/-- Exact localization of `atlasIntegral` on a fixed-point outer ball, where `density = 1`. -/
theorem atlasIntegral_eq_fixBall_integral [IsManifold I ∞ M]
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    (p : {x : M // f x = x}) {g : M → F'} (hsupp : ∀ x ∉ A.fixBall p, g x = 0)
    (hint : IntegrableOn (fun z ↦ g (centeredChartSymm I p.1 z))
      (ball 0 (A.fixOuterRadius p))) :
    A.atlasIntegral g = ∫ z in ball 0 (A.fixOuterRadius p), g (centeredChartSymm I p.1 z) := by
  let k := A.fixChart p
  have hsub : A.fixBall p ⊆ A.bigDom k :=
    (A.fixBall_subset_dom p).trans (A.dom_subset_bigDom k)
  have hball_sub : ball (0 : CoordinateSpace (Module.finrank ℝ E)) (A.fixOuterRadius p) ⊆
      ball 0 (2 * A.radius k) := by
    have hlt := A.fixOuterRadius_le p
    have hr := A.radius_pos k
    exact ball_subset_ball (by linarith)
  have hzero_out : ∀ z ∈ ball 0 (2 * A.radius k), z ∉ ball 0 (A.fixOuterRadius p) →
      A.density k z • g (A.csymm k z) = 0 := by
    intro z hz hnot
    have hnot_fb : A.csymm k z ∉ A.fixBall p := by
      rw [A.fixBall_eq]
      rintro ⟨y, hy, hyEq⟩
      have h1 : y ∈ closedBall 0 (2 * A.radius k) := ball_subset_closedBall (hball_sub hy)
      have h2 : z ∈ closedBall 0 (2 * A.radius k) := ball_subset_closedBall hz
      have hcy : A.csymm k y = A.csymm k z := by
        rw [← hyEq, A.csymm_eq, A.center_fixChart p]
      have hyz : y = z := by
        rw [← A.cmap_csymm h1, ← A.cmap_csymm h2, hcy]
      exact hnot (hyz ▸ hy)
    rw [hsupp _ hnot_fb, smul_zero]
  have hint_big : IntegrableOn (fun z ↦ A.density k z • g (A.csymm k z))
      (ball 0 (2 * A.radius k)) := by
    have hEq_ind : Set.indicator (ball 0 (2 * A.radius k))
          (fun z ↦ A.density k z • g (A.csymm k z)) =
        Set.indicator (ball 0 (A.fixOuterRadius p))
          (fun z ↦ g (centeredChartSymm I p.1 z)) := by
      funext z
      by_cases hzf : z ∈ ball 0 (A.fixOuterRadius p)
      · rw [Set.indicator_of_mem (hball_sub hzf), Set.indicator_of_mem hzf,
          A.density_fixChart_eq_one hzf, one_smul, A.csymm_eq, A.center_fixChart p]
      · rw [Set.indicator_of_notMem hzf]
        by_cases hzb : z ∈ ball 0 (2 * A.radius k)
        · rw [Set.indicator_of_mem hzb, hzero_out z hzb hzf]
        · rw [Set.indicator_of_notMem hzb]
    rw [← integrable_indicator_iff measurableSet_ball, hEq_ind,
      integrable_indicator_iff measurableSet_ball]
    exact hint
  rw [A.atlasIntegral_eq_chart_integral k (fun x hx ↦ hsupp x fun h ↦ hx (hsub h)) hint_big]
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  congr 1; funext z
  by_cases hzf : z ∈ ball 0 (A.fixOuterRadius p)
  · rw [Set.indicator_of_mem (hball_sub hzf), Set.indicator_of_mem hzf,
      A.density_fixChart_eq_one hzf, one_smul, A.csymm_eq, A.center_fixChart p]
  · rw [Set.indicator_of_notMem hzf]
    by_cases hzb : z ∈ ball 0 (2 * A.radius k)
    · rw [Set.indicator_of_mem hzb, hzero_out z hzb hzf]
    · rw [Set.indicator_of_notMem hzb]

end PaperLib.Geometry.IndexTheory.FixedPtAtlas

end DensityAndIntegral

namespace TauCeti

open PaperLib.Geometry.IndexTheory

/-! ### 2. Smooth Gram–Schmidt and Orthonormal Bundle Frames -/

section GramSchmidtSection

/-- Explicit recursive Gram–Schmidt orthonormalization of the standard basis of `Fin r → ℝ`
with respect to a positive-definite symmetric Gram matrix `G`. -/
def gramSchmidtVec {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) : ℕ → (Fin r → ℝ)
  | 0 =>
    if h : 0 < r then
      let e : Fin r → ℝ := Pi.single ⟨0, h⟩ 1
      (1 / Real.sqrt (dotProduct e (G.mulVec e))) • e
    else 0
  | k + 1 =>
    if h : k + 1 < r then
      let e : Fin r → ℝ := Pi.single ⟨k + 1, h⟩ 1
      let proj : Fin r → ℝ :=
        ∑ j : Fin (k + 1),
          (dotProduct e (G.mulVec (gramSchmidtVec G j.1))) • gramSchmidtVec G j.1
      let w : Fin r → ℝ := e - proj
      (1 / Real.sqrt (dotProduct w (G.mulVec w))) • w
    else 0

theorem gramSchmidtVec_zero {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) :
    gramSchmidtVec G 0 =
      if h : 0 < r then
        let e : Fin r → ℝ := Pi.single ⟨0, h⟩ 1
        (1 / Real.sqrt (dotProduct e (G.mulVec e))) • e
      else 0 := by
  rw [gramSchmidtVec]

theorem gramSchmidtVec_succ {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) (k : ℕ) :
    gramSchmidtVec G (k + 1) =
      if h : k + 1 < r then
        let e : Fin r → ℝ := Pi.single ⟨k + 1, h⟩ 1
        let proj : Fin r → ℝ :=
          ∑ j : Fin (k + 1),
            (dotProduct e (G.mulVec (gramSchmidtVec G j.1))) • gramSchmidtVec G j.1
        let w : Fin r → ℝ := e - proj
        (1 / Real.sqrt (dotProduct w (G.mulVec w))) • w
      else 0 := by
  rw [gramSchmidtVec]

/-- Upper-triangular support property: `gramSchmidtVec G k` vanishes at coordinates `> k`. -/
theorem gramSchmidtVec_eq_zero_of_lt {r : ℕ} (G : Matrix (Fin r) (Fin r) ℝ) :
    ∀ (k : ℕ) (a : Fin r), k < a.1 → gramSchmidtVec G k a = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a hka
    cases k with
    | zero =>
      rw [gramSchmidtVec_zero]
      split_ifs with h0
      · simp only [Pi.smul_apply, smul_eq_mul]
        have hne : a ≠ ⟨0, h0⟩ := fun h ↦ by subst h; exact Nat.not_lt_zero _ hka
        rw [Pi.single_eq_of_ne hne, mul_zero]
      · rfl
    | succ k =>
      rw [gramSchmidtVec_succ]
      split_ifs with hk
      · simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
        have hne : a ≠ ⟨k + 1, hk⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hka
        rw [Pi.single_eq_of_ne hne, zero_sub]
        have hsum0 : ∑ j : Fin (k + 1),
            dotProduct (Pi.single ⟨k + 1, hk⟩ 1) (G.mulVec (gramSchmidtVec G j.1)) *
              gramSchmidtVec G j.1 a = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [ih j.1 j.2 a (Nat.lt_trans j.2 hka), mul_zero]
        rw [hsum0, neg_zero, mul_zero]
      · rfl

/-- Orthonormality of `gramSchmidtVec G` for any symmetric positive-definite matrix `G`. -/
theorem gramSchmidtVec_orthonormal {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ}
    (hSymm : G.IsSymm) (hPos : ∀ v : Fin r → ℝ, v ≠ 0 → 0 < dotProduct v (G.mulVec v)) :
    ∀ a b : Fin r,
      dotProduct (gramSchmidtVec G a.1) (G.mulVec (gramSchmidtVec G b.1)) =
        if a = b then 1 else 0 := by
  have hsymm_dot : ∀ u v : Fin r → ℝ, dotProduct u (G.mulVec v) = dotProduct v (G.mulVec u) := by
    intro u v
    rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hSymm.eq]
  have hmain : ∀ k : ℕ, k < r →
      dotProduct (gramSchmidtVec G k) (G.mulVec (gramSchmidtVec G k)) = 1 ∧
        ∀ j : ℕ, j < k →
          dotProduct (gramSchmidtVec G k) (G.mulVec (gramSchmidtVec G j)) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero =>
        refine ⟨?_, fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
        rw [gramSchmidtVec_zero]
        simp only [hk, ↓reduceDIte]
        set e : Fin r → ℝ := Pi.single ⟨0, hk⟩ 1
        have he_ne : e ≠ 0 := by
          intro h0; have := congrFun h0 ⟨0, hk⟩; simp [e] at this
        have hc : 0 < dotProduct e (G.mulVec e) := hPos e he_ne
        rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hsq : (1 / Real.sqrt (dotProduct e (G.mulVec e))) *
            (1 / Real.sqrt (dotProduct e (G.mulVec e))) * dotProduct e (G.mulVec e) = 1 := by
          rw [one_div, ← mul_inv, Real.mul_self_sqrt (le_of_lt hc), inv_mul_cancel₀ (ne_of_gt hc)]
        linarith
      | succ k =>
        rw [gramSchmidtVec_succ]
        simp only [hk, ↓reduceDIte]
        set e : Fin r → ℝ := Pi.single ⟨k + 1, hk⟩ 1
        set proj : Fin r → ℝ :=
          ∑ j : Fin (k + 1),
            (dotProduct e (G.mulVec (gramSchmidtVec G j.1))) • gramSchmidtVec G j.1
        set w : Fin r → ℝ := e - proj
        have hw_coord : w ⟨k + 1, hk⟩ = 1 := by
          simp only [w, proj, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [show e ⟨k + 1, hk⟩ = 1 from Pi.single_eq_same _ _]
          have hsum0 : ∑ j : Fin (k + 1),
              dotProduct e (G.mulVec (gramSchmidtVec G j.1)) *
                gramSchmidtVec G j.1 ⟨k + 1, hk⟩ = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [gramSchmidtVec_eq_zero_of_lt G j.1 ⟨k + 1, hk⟩ j.2, mul_zero]
          rw [hsum0, sub_zero]
        have hw_ne : w ≠ 0 := fun h0 ↦ by
          have := congrFun h0 ⟨k + 1, hk⟩; rw [hw_coord] at this; exact one_ne_zero this
        have hc : 0 < dotProduct w (G.mulVec w) := hPos w hw_ne
        have horth_w : ∀ j : ℕ, j < k + 1 →
            dotProduct w (G.mulVec (gramSchmidtVec G j)) = 0 := by
          intro j hj
          have h1 : dotProduct w (G.mulVec (gramSchmidtVec G j)) =
              dotProduct e (G.mulVec (gramSchmidtVec G j)) -
                dotProduct proj (G.mulVec (gramSchmidtVec G j)) := sub_dotProduct _ _ _
          rw [h1]
          have h2 : dotProduct proj (G.mulVec (gramSchmidtVec G j)) =
              ∑ l : Fin (k + 1),
                dotProduct e (G.mulVec (gramSchmidtVec G l.1)) *
                  dotProduct (gramSchmidtVec G l.1) (G.mulVec (gramSchmidtVec G j)) := by
            simp only [proj, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
              Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp_rw [mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [h2, Finset.sum_eq_single (⟨j, hj⟩ : Fin (k + 1))]
          · rw [(ih j hj (Nat.lt_trans hj hk)).1, mul_one, sub_self]
          · intro l _ hlj
            have hne : l.1 ≠ j := fun h ↦ hlj (Fin.ext h)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [hsymm_dot (gramSchmidtVec G l.1) (gramSchmidtVec G j),
                (ih j hj (Nat.lt_trans hj hk)).2 l.1 hlt, mul_zero]
            · rw [(ih l.1 l.2 (Nat.lt_trans l.2 hk)).2 j hgt, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        refine ⟨?_, ?_⟩
        · rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          have hsq : (1 / Real.sqrt (dotProduct w (G.mulVec w))) *
              (1 / Real.sqrt (dotProduct w (G.mulVec w))) * dotProduct w (G.mulVec w) = 1 := by
            rw [one_div, ← mul_inv, Real.mul_self_sqrt (le_of_lt hc), inv_mul_cancel₀ (ne_of_gt hc)]
          linarith
        · intro j hj
          rw [smul_dotProduct, smul_eq_mul, horth_w j hj, mul_zero]
  intro a b
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · have hne : a ≠ b := fun h ↦ by subst h; exact Nat.lt_irrefl _ hlt
    simp only [hne, ↓reduceIte]
    rw [hsymm_dot]
    exact (hmain b.1 b.2).2 a.1 hlt
  · have hab : a = b := Fin.ext heq
    simp only [hab, ↓reduceIte]
    exact (hmain b.1 b.2).1
  · have hne : a ≠ b := fun h ↦ by subst h; exact Nat.lt_irrefl _ hgt
    simp only [hne, ↓reduceIte]
    exact (hmain a.1 a.2).2 b.1 hgt

/-- Smoothness of `gramSchmidtVec` in a smooth manifold family of symmetric positive-definite
matrices. -/
theorem contMDiffAt_gramSchmidtVec {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    {r : ℕ} {G : M → Matrix (Fin r) (Fin r) ℝ} {x₀ : M}
    (hG_smooth : ∀ a b, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ G x a b) x₀)
    (hPos : ∀ v : Fin r → ℝ, v ≠ 0 → 0 < dotProduct v ((G x₀).mulVec v)) :
    ∀ (k : ℕ) (a : Fin r), ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ gramSchmidtVec (G x) k a) x₀ := by
  have hdot_smooth : ∀ {u v : M → Fin r → ℝ},
      (∀ a, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ u x a) x₀) →
      (∀ a, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ v x a) x₀) →
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ dotProduct (u x) ((G x).mulVec (v x))) x₀ := by
    intro u v hu hv
    simp_rw [dotProduct, Matrix.mulVec, dotProduct]
    refine ContMDiffAt.sum fun i _ ↦
      (hu i).mul (ContMDiffAt.sum fun j _ ↦ (hG_smooth i j).mul (hv j))
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro a
    cases k with
    | zero =>
      simp_rw [gramSchmidtVec_zero]
      split_ifs with h0
      · set e : Fin r → ℝ := Pi.single ⟨0, h0⟩ 1
        have he_ne : e ≠ 0 := fun h ↦ by have := congrFun h ⟨0, h0⟩; simp [e] at this
        have hdot : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ dotProduct e ((G x).mulVec e)) x₀ :=
          hdot_smooth (u := fun _ ↦ e) (v := fun _ ↦ e)
            (fun _ ↦ contMDiffAt_const) (fun _ ↦ contMDiffAt_const)
        have hpos0 := hPos e he_ne
        have hsqrt : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
            (fun x ↦ Real.sqrt (dotProduct e ((G x).mulVec e))) x₀ :=
          (Real.contDiffAt_sqrt (ne_of_gt hpos0)).contMDiffAt.comp x₀ hdot
        have hinv : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
            (fun x ↦ 1 / Real.sqrt (dotProduct e ((G x).mulVec e))) x₀ :=
          contMDiffAt_const.div₀ hsqrt (ne_of_gt (Real.sqrt_pos.mpr hpos0))
        exact hinv.mul contMDiffAt_const
      · exact contMDiffAt_const
    | succ k =>
      simp_rw [gramSchmidtVec_succ]
      split_ifs with hk
      · set e : Fin r → ℝ := Pi.single ⟨k + 1, hk⟩ 1
        let proj : M → Fin r → ℝ := fun x ↦
          ∑ j : Fin (k + 1),
            (dotProduct e ((G x).mulVec (gramSchmidtVec (G x) j.1))) •
              gramSchmidtVec (G x) j.1
        let w : M → Fin r → ℝ := fun x ↦ e - proj x
        have hproj_smooth : ∀ b, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ proj x b) x₀ := by
          intro b
          simp_rw [proj, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine ContMDiffAt.sum fun j _ ↦ ?_
          exact (hdot_smooth (u := fun _ ↦ e)
            (fun _ ↦ contMDiffAt_const) (ih j.1 j.2)).mul (ih j.1 j.2 b)
        have hw_smooth : ∀ b, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ w x b) x₀ := fun b ↦
          contMDiffAt_const.sub (hproj_smooth b)
        have hw_coord : w x₀ ⟨k + 1, hk⟩ = 1 := by
          simp only [w, proj, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [show e ⟨k + 1, hk⟩ = 1 from Pi.single_eq_same _ _]
          have hsum0 : ∑ j : Fin (k + 1),
              dotProduct e ((G x₀).mulVec (gramSchmidtVec (G x₀) j.1)) *
                gramSchmidtVec (G x₀) j.1 ⟨k + 1, hk⟩ = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [gramSchmidtVec_eq_zero_of_lt (G x₀) j.1 ⟨k + 1, hk⟩ j.2, mul_zero]
          rw [hsum0, sub_zero]
        have hw_ne : w x₀ ≠ 0 := fun h0 ↦ by
          have := congrFun h0 ⟨k + 1, hk⟩; rw [hw_coord] at this; exact one_ne_zero this
        have hpos0 := hPos (w x₀) hw_ne
        have hdot : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ dotProduct (w x) ((G x).mulVec (w x))) x₀ :=
          hdot_smooth hw_smooth hw_smooth
        have hsqrt : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
            (fun x ↦ Real.sqrt (dotProduct (w x) ((G x).mulVec (w x)))) x₀ :=
          (Real.contDiffAt_sqrt (ne_of_gt hpos0)).contMDiffAt.comp x₀ hdot
        have hinv : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
            (fun x ↦ 1 / Real.sqrt (dotProduct (w x) ((G x).mulVec (w x)))) x₀ :=
          contMDiffAt_const.div₀ hsqrt (ne_of_gt (Real.sqrt_pos.mpr hpos0))
        exact hinv.mul (hw_smooth a)
      · exact contMDiffAt_const

end GramSchmidtSection

section OrthoFrameSection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth positive-definite fiber metric and chartwise smooth orthonormal frames for a real
vector bundle `(F, V)` over a `FixedPtAtlas`. -/
structure OrthoFrame {f : M → M} {U : M → Set M} (A : FixedPtAtlas I f U) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I] where
  /-- Smooth positive-definite symmetric fiber inner product (plain function, avoiding topology
  diamonds with the bundle fiber topology). -/
  fiberInner : ∀ x : M, V x → V x → ℝ
  /-- Additivity in the first argument. -/
  fiberInner_add_left : ∀ x u v w, fiberInner x (u + v) w = fiberInner x u w + fiberInner x v w
  /-- Real homogeneity in the first argument. -/
  fiberInner_smul_left : ∀ x (c : ℝ) u w, fiberInner x (c • u) w = c * fiberInner x u w
  /-- Symmetry. -/
  fiberInner_symm : ∀ x u w, fiberInner x u w = fiberInner x w u
  /-- Nonnegativity. -/
  fiberInner_self_nonneg : ∀ x v, 0 ≤ fiberInner x v v
  /-- Definiteness. -/
  fiberInner_self_eq_zero : ∀ x v, fiberInner x v v = 0 → v = 0
  /-- Local orthonormal frame sections `frame i x a : V x` on `bigDom i`. -/
  frame : Fin A.m → ∀ x : M, Fin (Module.finrank ℝ F) → V x
  /-- Orthonormality of `frame i` on `bigDom i`. -/
  frame_orthonormal : ∀ i, ∀ x ∈ A.bigDom i, ∀ a b : Fin (Module.finrank ℝ F),
    fiberInner x (frame i x a) (frame i x b) = if a = b then 1 else 0
  /-- Smoothness of each local frame vector on `bigDom i`. -/
  contMDiffAt_frame : ∀ i, ∀ x ∈ A.bigDom i, ∀ a : Fin (Module.finrank ℝ F),
    ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun z ↦ TotalSpace.mk' F z (frame i z a)) x
  /-- Smoothness of `fiberInner` applied to two smooth sections. -/
  contMDiff_fiberInner : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ fiberInner x (s₁ x) (s₂ x))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

namespace OrthoFrame

variable {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U} (O : OrthoFrame A F V)

theorem fiberInner_add_right (x : M) (u v w : V x) :
    O.fiberInner x u (v + w) = O.fiberInner x u v + O.fiberInner x u w := by
  rw [O.fiberInner_symm, O.fiberInner_add_left, O.fiberInner_symm, O.fiberInner_symm x w u]

theorem fiberInner_smul_right (x : M) (c : ℝ) (u w : V x) :
    O.fiberInner x u (c • w) = c * O.fiberInner x u w := by
  rw [O.fiberInner_symm, O.fiberInner_smul_left, O.fiberInner_symm]

@[simp]
theorem fiberInner_zero_left (x : M) (w : V x) : O.fiberInner x 0 w = 0 := by
  have h := O.fiberInner_smul_left x 0 0 w
  simpa using h

@[simp]
theorem fiberInner_zero_right (x : M) (u : V x) : O.fiberInner x u 0 = 0 := by
  rw [O.fiberInner_symm, O.fiberInner_zero_left]

theorem fiberInner_sum_left {ι : Type*} (s : Finset ι) (x : M) (u : ι → V x) (w : V x) :
    O.fiberInner x (∑ k ∈ s, u k) w = ∑ k ∈ s, O.fiberInner x (u k) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, O.fiberInner_add_left, ih, Finset.sum_insert ha]

theorem fiberInner_sum_right {ι : Type*} (s : Finset ι) (x : M) (u : V x) (w : ι → V x) :
    O.fiberInner x u (∑ k ∈ s, w k) = ∑ k ∈ s, O.fiberInner x u (w k) := by
  rw [O.fiberInner_symm, O.fiberInner_sum_left]
  refine Finset.sum_congr rfl fun k _ ↦ O.fiberInner_symm x _ _

/-- Coordinate functional in the orthonormal frame `frame i x`. -/
def frameCoord (i : Fin A.m) (x : M) (a : Fin (Module.finrank ℝ F)) : V x →ₗ[ℝ] ℝ where
  toFun v := O.fiberInner x (O.frame i x a) v
  map_add' u v := O.fiberInner_add_right x _ u v
  map_smul' c v := O.fiberInner_smul_right x c _ v

theorem frameCoord_def (i : Fin A.m) (x : M) (a : Fin (Module.finrank ℝ F)) (v : V x) :
    O.frameCoord i x a v = O.fiberInner x (O.frame i x a) v := rfl

/-- Frame expansion on `bigDom i`. -/
theorem sum_frameCoord_smul_frame {i : Fin A.m} {x : M} (hx : x ∈ A.bigDom i) (v : V x) :
    ∑ a : Fin (Module.finrank ℝ F), O.frameCoord i x a v • O.frame i x a = v := by
  let b_lin : (Fin (Module.finrank ℝ F) → ℝ) →ₗ[ℝ] V x :=
    { toFun := fun c ↦ ∑ a, c a • O.frame i x a
      map_add' := fun _ _ ↦ by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]; rfl }
  have hinj : Function.Injective b_lin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    funext a
    have h0 := congrArg (O.frameCoord i x a) hc
    simp only [map_zero, frameCoord_def, b_lin, LinearMap.coe_mk, AddHom.coe_mk,
      O.fiberInner_sum_right, O.fiberInner_smul_right, O.frame_orthonormal i x hx] at h0
    simpa using h0
  let e_triv := (trivializationAt F V x).linearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt' x)
  let _ : FiniteDimensional ℝ (V x) := e_triv.symm.finiteDimensional
  have hfin : Module.finrank ℝ (Fin (Module.finrank ℝ F) → ℝ) = Module.finrank ℝ (V x) := by
    rw [Module.finrank_fin_fun, e_triv.finrank_eq]
  have hsurj : Function.Surjective b_lin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hinj
  obtain ⟨c, rfl⟩ := hsurj v
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  simp only [frameCoord_def, b_lin, LinearMap.coe_mk, AddHom.coe_mk,
    O.fiberInner_sum_right, O.fiberInner_smul_right, O.frame_orthonormal i x hx, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Parseval identity for `fiberInner` in `frameCoord` on `bigDom i`. -/
theorem fiberInner_eq_sum_frameCoord {i : Fin A.m} {x : M} (hx : x ∈ A.bigDom i) (v w : V x) :
    O.fiberInner x v w =
      ∑ a : Fin (Module.finrank ℝ F), O.frameCoord i x a v * O.frameCoord i x a w := by
  conv_lhs => rw [← O.sum_frameCoord_smul_frame hx v]
  rw [O.fiberInner_sum_left]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [O.fiberInner_smul_left]
  rfl

/-- Orthogonal transition matrix `g_{ij}(x)_{a,b} = ⟨frame i x a, frame j x b⟩`. -/
def transMat (i j : Fin A.m) (x : M) :
    Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ :=
  fun a b ↦ O.fiberInner x (O.frame i x a) (O.frame j x b)

theorem transMat_def (i j : Fin A.m) (x : M) (a b : Fin (Module.finrank ℝ F)) :
    O.transMat i j x a b = O.fiberInner x (O.frame i x a) (O.frame j x b) := rfl

theorem frameCoord_change {i j : Fin A.m} {x : M} (hxj : x ∈ A.bigDom j)
    (a : Fin (Module.finrank ℝ F)) (v : V x) :
    O.frameCoord i x a v =
      ∑ b : Fin (Module.finrank ℝ F), O.transMat i j x a b * O.frameCoord j x b v := by
  conv_lhs => rw [← O.sum_frameCoord_smul_frame hxj v]
  simp only [frameCoord_def, O.fiberInner_sum_right, O.fiberInner_smul_right, transMat_def]
  refine Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

@[simp]
theorem transMat_transpose (i j : Fin A.m) (x : M) :
    (O.transMat i j x)ᵀ = O.transMat j i x := by
  ext a b
  exact O.fiberInner_symm x _ _

theorem transMat_mul_transMat {i j k : Fin A.m} {x : M} (hxj : x ∈ A.bigDom j) :
    O.transMat i j x * O.transMat j k x = O.transMat i k x := by
  ext a c
  simp only [Matrix.mul_apply, transMat_def]
  have h := O.frameCoord_change (i := i) (j := j) hxj a (O.frame k x c)
  simpa only [frameCoord_def, transMat_def] using h.symm

theorem transMat_self {i : Fin A.m} {x : M} (hxi : x ∈ A.bigDom i) :
    O.transMat i i x = 1 := by
  ext a b
  simpa [transMat_def, Matrix.one_apply] using O.frame_orthonormal i x hxi a b

theorem transMat_mul_transpose {i j : Fin A.m} {x : M}
    (hxi : x ∈ A.bigDom i) (hxj : x ∈ A.bigDom j) :
    O.transMat i j x * (O.transMat i j x)ᵀ = 1 := by
  rw [O.transMat_transpose, O.transMat_mul_transMat hxj, O.transMat_self hxi]

/-- Extend a local frame vector `frame i · a` near `x₀ ∈ bigDom i` to a global smooth section. -/
theorem exists_global_section_eq_frame_nhds [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
    {i : Fin A.m} {x₀ : M} (hx₀ : x₀ ∈ A.bigDom i) (a : Fin (Module.finrank ℝ F)) :
    ∃ s : Cₛ^∞⟮I; F, V⟯, ∀ᶠ z in 𝓝 x₀, s z = O.frame i z a := by
  obtain ⟨χ, hχ0, hχ1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    (A.isOpen_bigDom i).isClosed_compl isClosed_singleton
    (disjoint_singleton_right.mpr fun h ↦ h hx₀)
  let raw : ∀ z : M, V z := fun z ↦ χ z • O.frame i z a
  have hsmooth : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun z ↦ TotalSpace.mk' F z (raw z)) := by
    intro y
    by_cases hy : y ∈ A.bigDom i
    · have he := O.contMDiffAt_frame i y hy a
      have hχ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ χ y := χ.contMDiff y
      let e := trivializationAt F V y
      have hye : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
      rw [e.contMDiffAt_section_iff hye] at he ⊢
      have hev : (fun z ↦ (e ⟨z, raw z⟩).2) =ᶠ[𝓝 y] (fun z ↦ χ z • (e ⟨z, O.frame i z a⟩).2) := by
        filter_upwards [e.open_baseSet.mem_nhds hye] with z hz
        exact (e.linearEquivAt ℝ z hz).map_smul (χ z) (O.frame i z a)
      exact (hχ.smul he).congr_of_eventuallyEq hev
    · have hmem : ∀ᶠ z in 𝓝 y, χ z = 0 := (eventually_nhdsSet_iff_forall.mp hχ0) y hy
      have hzero : (fun z ↦ TotalSpace.mk' F z (raw z)) =ᶠ[𝓝 y]
          (fun z ↦ TotalSpace.mk' F z (0 : V z)) := by
        filter_upwards [hmem] with z hz
        simp [raw, hz]
      exact (contMDiff_zeroSection (𝕜 := ℝ) (IB := I) (F := F) (E := V) (n := ∞) y)
        |>.congr_of_eventuallyEq hzero
  refine ⟨⟨raw, hsmooth⟩, ?_⟩
  filter_upwards [(eventually_nhdsSet_iff_forall.mp hχ1) x₀ rfl] with z hz
  change χ z • O.frame i z a = O.frame i z a
  rw [hz, one_smul]

theorem contMDiffAt_frameCoord_section [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
    (s : Cₛ^∞⟮I; F, V⟯) {i : Fin A.m} {x₀ : M}
    (hx₀ : x₀ ∈ A.bigDom i) (a : Fin (Module.finrank ℝ F)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ O.frameCoord i x a (s x)) x₀ := by
  obtain ⟨sf, hsf⟩ := O.exists_global_section_eq_frame_nhds hx₀ a
  have hev : (fun x ↦ O.frameCoord i x a (s x)) =ᶠ[𝓝 x₀]
      fun x ↦ O.fiberInner x (sf x) (s x) := by
    filter_upwards [hsf] with z hz
    simp only [frameCoord_def, hz]
  exact ((O.contMDiff_fiberInner sf s) x₀).congr_of_eventuallyEq hev

theorem contMDiffAt_transMat [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
    {i j : Fin A.m} {x₀ : M}
    (hxi : x₀ ∈ A.bigDom i) (hxj : x₀ ∈ A.bigDom j) (a b : Fin (Module.finrank ℝ F)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ O.transMat i j x a b) x₀ := by
  obtain ⟨si, hsi⟩ := O.exists_global_section_eq_frame_nhds hxi a
  obtain ⟨sj, hsj⟩ := O.exists_global_section_eq_frame_nhds hxj b
  have hev : (fun x ↦ O.transMat i j x a b) =ᶠ[𝓝 x₀]
      fun x ↦ O.fiberInner x (si x) (sj x) := by
    filter_upwards [hsi, hsj] with z hzi hzj
    simp only [transMat_def, hzi, hzj]
  exact ((O.contMDiff_fiberInner si sj) x₀).congr_of_eventuallyEq hev

/-- Build a global smooth section supported in `dom i` from smooth local frame coordinates
supported in `dom i`. -/
theorem contMDiff_section_of_frameCoords {i : Fin A.m}
    {c : Fin (Module.finrank ℝ F) → M → ℝ}
    (hc_smooth : ∀ a, ∀ x ∈ A.bigDom i, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (c a) x)
    (hc_supp : ∀ a, tsupport (c a) ⊆ A.dom i) :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞
      (fun x ↦ TotalSpace.mk' F x (∑ a : Fin (Module.finrank ℝ F), c a x • O.frame i x a)) := by
  intro y
  by_cases hy : y ∈ A.bigDom i
  · let e := trivializationAt F V y
    have hye : y ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
    rw [e.contMDiffAt_section_iff hye]
    have hev : (fun z ↦ (e ⟨z, ∑ a, c a z • O.frame i z a⟩).2) =ᶠ[𝓝 y]
        fun z ↦ ∑ a, c a z • (e ⟨z, O.frame i z a⟩).2 := by
      filter_upwards [e.open_baseSet.mem_nhds hye] with z hz
      change e.linearEquivAt ℝ z hz (∑ a, c a z • O.frame i z a) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ (e.linearEquivAt ℝ z hz).map_smul _ _
    have hsum : ContMDiffAt I 𝓘(ℝ, F) ∞
        (fun z ↦ ∑ a, c a z • (e ⟨z, O.frame i z a⟩).2) y := by
      refine ContMDiffAt.sum fun a _ ↦ (hc_smooth a y hy).smul ?_
      exact (e.contMDiffAt_section_iff hye).mp (O.contMDiffAt_frame i y hy a)
    exact hsum.congr_of_eventuallyEq hev
  · have hzero : ∀ a, ∀ᶠ z in 𝓝 y, c a z = 0 := fun a ↦
      notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hy (A.dom_subset_bigDom i (hc_supp a h))
    have hall : ∀ᶠ z in 𝓝 y, ∀ a, c a z = 0 := Filter.eventually_all.mpr hzero
    have hev : (fun z ↦ TotalSpace.mk' F z (∑ a, c a z • O.frame i z a)) =ᶠ[𝓝 y]
        fun z ↦ TotalSpace.mk' F z (0 : V z) := by
      filter_upwards [hall] with z hz
      simp [hz]
    exact (contMDiff_zeroSection (𝕜 := ℝ) (IB := I) (F := F) (E := V) (n := ∞) y)
      |>.congr_of_eventuallyEq hev

/-- Matrix representation of a geometric bundle lift `φ : ∀ x, V (f x) →ₗ[ℝ] V x` in orthonormal
frames `(i, j)`. -/
def liftMat (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (i j : Fin A.m) (x : M) :
    Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ :=
  fun a b ↦ O.frameCoord i x a (φ x (O.frame j (f x) b))

theorem liftMat_def (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (i j : Fin A.m) (x : M)
    (a b : Fin (Module.finrank ℝ F)) :
    O.liftMat φ i j x a b = O.frameCoord i x a (φ x (O.frame j (f x) b)) := rfl

theorem contMDiffAt_liftMat [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
    (T : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; F, V⟯)
    (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (hT : ∀ s x, T s x = φ x (s (f x)))
    (hf : Continuous f) {i j : Fin A.m} {x₀ : M}
    (hxi : x₀ ∈ A.bigDom i) (hfxj : f x₀ ∈ A.bigDom j) (a b : Fin (Module.finrank ℝ F)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ O.liftMat φ i j x a b) x₀ := by
  obtain ⟨sj, hsj⟩ := O.exists_global_section_eq_frame_nhds hfxj b
  have hev : (fun x ↦ O.liftMat φ i j x a b) =ᶠ[𝓝 x₀]
      fun x ↦ O.frameCoord i x a ((T sj) x) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds hsj] with z hz
    rw [liftMat_def, hT sj z, hz]
  exact (O.contMDiffAt_frameCoord_section (T sj) hxi a).congr_of_eventuallyEq hev

/-- At a fixed point `p`, the trace of `liftMat φ (fixChart p) (fixChart p) p.1` equals the trace
of the transported fiber endomorphism `v ↦ φ p.1 (p.2.symm ▸ v)`. -/
theorem trace_liftMat_fixChart (φ : ∀ x : M, V (f x) →ₗ[ℝ] V x) (p : {x : M // f x = x})
    (ψ : V p.1 →ₗ[ℝ] V p.1) (hψ : ∀ v : V p.1, ψ v = φ p.1 (p.2.symm ▸ v)) :
    (O.liftMat φ (A.fixChart p) (A.fixChart p) p.1).trace = LinearMap.trace ℝ (V p.1) ψ := by
  let i := A.fixChart p
  have hp_mem : p.1 ∈ A.bigDom i := by
    refine A.dom_subset_bigDom i (A.fixBall_subset_dom p ?_)
    rw [A.fixBall_eq]
    exact ⟨0, Metric.mem_ball_self (A.fixOuterRadius_pos p), centeredChartSymm_zero I p.1⟩
  let e_triv := (trivializationAt F V p.1).linearEquivAt ℝ p.1
    (FiberBundle.mem_baseSet_trivializationAt' p.1)
  let _ : FiniteDimensional ℝ (V p.1) := e_triv.symm.finiteDimensional
  let bLin : (Fin (Module.finrank ℝ F) → ℝ) →ₗ[ℝ] V p.1 :=
    { toFun := fun c ↦ ∑ a, c a • O.frame i p.1 a
      map_add' := fun _ _ ↦ by simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]; rfl }
  have hb_inv : ∀ v : V p.1, bLin (fun a ↦ O.frameCoord i p.1 a v) = v :=
    fun v ↦ O.sum_frameCoord_smul_frame hp_mem v
  have hb_left : ∀ c : Fin (Module.finrank ℝ F) → ℝ,
      (fun a ↦ O.frameCoord i p.1 a (bLin c)) = c := by
    intro c; funext a
    simp only [frameCoord_def, bLin, LinearMap.coe_mk, AddHom.coe_mk,
      O.fiberInner_sum_right, O.fiberInner_smul_right, O.frame_orthonormal i p.1 hp_mem,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  let b : Module.Basis (Fin (Module.finrank ℝ F)) ℝ (V p.1) :=
    Module.Basis.ofEquivFun
      { toFun := fun v a ↦ O.frameCoord i p.1 a v
        invFun := bLin
        map_add' := fun u v ↦ by funext a; exact map_add _ u v
        map_smul' := fun r v ↦ by funext a; exact map_smul _ r v
        left_inv := hb_inv
        right_inv := hb_left }
  rw [LinearMap.trace_eq_matrix_trace ℝ b]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [LinearMap.toMatrix_apply]
  have hba : b a = O.frame i p.1 a := by
    apply b.repr.injective
    ext c
    simp only [b, Module.Basis.repr_self, Finsupp.single_apply, Module.Basis.ofEquivFun_repr_apply,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, frameCoord_def,
      O.frame_orthonormal i p.1 hp_mem]
    by_cases hca : c = a
    · subst hca; simp
    · simp [hca, Ne.symm hca]
  rw [hba, hψ]
  change O.frameCoord i p.1 a (φ p.1 (O.frame i (f p.1) a)) =
    O.frameCoord i p.1 a (φ p.1 (p.2.symm ▸ O.frame i p.1 a))
  have htr : ∀ {y : M} (hy : y = p.1), O.frame i y a = hy.symm ▸ O.frame i p.1 a := by
    rintro y rfl; rfl
  rw [htr p.2]

end OrthoFrame

/-- Construction of an `OrthoFrame` for any smooth finite-rank vector bundle `(F, V)` trivialized
over every double ball of a `FixedPtAtlas`. -/
theorem exists_orthoFrame [CompactSpace M] [T2Space M] [IsManifold I ∞ M]
    {f : M → M} {U : M → Set M} (A : FixedPtAtlas I f U)
    (hU_triv : ∀ i : Fin A.m, A.closedBigDom i ⊆ (trivializationAt F V (A.center i)).baseSet) :
    Nonempty (OrthoFrame A F V) := by
  classical
  let r := Module.finrank ℝ F
  let eF : F ≃L[ℝ] EuclideanSpace ℝ (Fin r) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  let triv : Fin A.m → Trivialization F (TotalSpace.proj (F := F) (E := V)) :=
    fun i ↦ trivializationAt F V (A.center i)
  let h_inner : ∀ x : M, V x → V x → ℝ := fun x v w ↦
    ∑ k : Fin A.m,
      if hx : x ∈ (triv k).baseSet then
        (A.γ k x) ^ 2 *
          inner ℝ (eF ((triv k).linearEquivAt ℝ x hx v)) (eF ((triv k).linearEquivAt ℝ x hx w))
      else 0
  have h_add : ∀ x u v w, h_inner x (u + v) w = h_inner x u w + h_inner x v w := by
    intro x u v w
    simp only [h_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hx
    · rw [map_add, map_add, inner_add_left, mul_add]
    · rw [add_zero]
  have h_smul : ∀ x (c : ℝ) u w, h_inner x (c • u) w = c * h_inner x u w := by
    intro x c u w
    simp only [h_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hx
    · rw [map_smul, map_smul, real_inner_smul_left]; ring
    · rw [mul_zero]
  have h_symm : ∀ x u w, h_inner x u w = h_inner x w u := by
    intro x u w
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hx
    · rw [real_inner_comm]
    · rfl
  have h_nn : ∀ x v, 0 ≤ h_inner x v v := by
    intro x v
    refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs with hx
    · exact mul_nonneg (sq_nonneg _) (real_inner_self_nonneg)
    · exact le_rfl
  have h_def : ∀ x v, h_inner x v v = 0 → v = 0 := by
    intro x v hv
    have hall : ∀ k ∈ (Finset.univ : Finset (Fin A.m)),
        (if hx : x ∈ (triv k).baseSet then
          (A.γ k x) ^ 2 * inner ℝ (eF ((triv k).linearEquivAt ℝ x hx v))
            (eF ((triv k).linearEquivAt ℝ x hx v)) else 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by
        split_ifs
        · exact mul_nonneg (sq_nonneg _) real_inner_self_nonneg
        · exact le_rfl).mp hv
    have hex : ∃ k : Fin A.m, A.γ k x ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have h0 : ∑ k : Fin A.m, (A.γ k x) ^ 2 = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hnone k, zero_pow two_ne_zero]
      rw [A.sum_γ_sq] at h0
      exact one_ne_zero h0
    rcases hex with ⟨k, hk⟩
    have hdom : x ∈ A.dom k := by
      rw [A.dom_eq]
      exact A.tsupport_γ_subset k (subset_tsupport _ hk)
    have hx : x ∈ (triv k).baseSet :=
      hU_triv k (A.bigDom_subset_closedBigDom k (A.dom_subset_bigDom k hdom))
    have hk0 := hall k (Finset.mem_univ k)
    simp only [hx, ↓reduceDIte] at hk0
    have hinner0 : inner ℝ (eF ((triv k).linearEquivAt ℝ x hx v))
        (eF ((triv k).linearEquivAt ℝ x hx v)) = 0 :=
      (mul_eq_zero.mp hk0).resolve_left (pow_ne_zero 2 hk)
    have hv0 : eF ((triv k).linearEquivAt ℝ x hx v) = 0 := inner_self_eq_zero.mp hinner0
    have hv1 : (triv k).linearEquivAt ℝ x hx v = 0 := eF.injective (by rw [hv0, map_zero])
    exact ((triv k).linearEquivAt ℝ x hx).injective (by rw [hv1, map_zero])
  have h_smooth : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x ↦ h_inner x (s₁ x) (s₂ x)) := by
    intro s₁ s₂ x₀
    refine ContMDiffAt.sum fun k _ ↦ ?_
    by_cases hx : x₀ ∈ (triv k).baseSet
    · have hev : (fun x ↦ if hx' : x ∈ (triv k).baseSet then
          (A.γ k x) ^ 2 * inner ℝ (eF ((triv k).linearEquivAt ℝ x hx' (s₁ x)))
            (eF ((triv k).linearEquivAt ℝ x hx' (s₂ x))) else 0) =ᶠ[𝓝 x₀]
          fun x ↦ (A.γ k x) ^ 2 *
            inner ℝ (eF ((triv k) ⟨x, s₁ x⟩).2) (eF ((triv k) ⟨x, s₂ x⟩).2) := by
        filter_upwards [(triv k).open_baseSet.mem_nhds hx] with z hz
        simp only [hz, ↓reduceDIte]; rfl
      have h1 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞
          (fun x ↦ eF ((triv k) ⟨x, s₁ x⟩).2) x₀ :=
        eF.contDiff.contMDiff.contMDiffAt.comp x₀
          (((triv k).contMDiffAt_section_iff hx).mp (s₁.contMDiff x₀))
      have h2 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) ∞
          (fun x ↦ eF ((triv k) ⟨x, s₂ x⟩).2) x₀ :=
        eF.contDiff.contMDiff.contMDiffAt.comp x₀
          (((triv k).contMDiffAt_section_iff hx).mp (s₂.contMDiff x₀))
      have h_inn : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun x ↦ inner ℝ (eF ((triv k) ⟨x, s₁ x⟩).2) (eF ((triv k) ⟨x, s₂ x⟩).2)) x₀ := by
        have hsum : (fun x ↦ inner ℝ (eF ((triv k) ⟨x, s₁ x⟩).2) (eF ((triv k) ⟨x, s₂ x⟩).2)) =
            fun x ↦ ∑ a : Fin r,
              ((eF ((triv k) ⟨x, s₂ x⟩).2).ofLp a) * ((eF ((triv k) ⟨x, s₁ x⟩).2).ofLp a) := by
          funext x
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun a _ ↦ by simp
        rw [hsum]
        refine ContMDiffAt.sum fun a _ ↦ ?_
        have hproj : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin r)) 𝓘(ℝ, ℝ) ∞
            (fun v : EuclideanSpace ℝ (Fin r) ↦ v.ofLp a) :=
          (EuclideanSpace.proj (𝕜 := ℝ) a : EuclideanSpace ℝ (Fin r) →L[ℝ] ℝ).contDiff.contMDiff
        exact (hproj.contMDiffAt.comp x₀ h2).mul (hproj.contMDiffAt.comp x₀ h1)
      exact (((A.γ k).contMDiff x₀).pow 2 |>.mul h_inn).congr_of_eventuallyEq hev
    · have hnot_ts : x₀ ∉ tsupport (A.γ k) := fun h ↦ by
        have hdom : x₀ ∈ A.dom k := by
          rw [A.dom_eq]
          exact A.tsupport_γ_subset k h
        exact hx (hU_triv k (A.bigDom_subset_closedBigDom k (A.dom_subset_bigDom k hdom)))
      have hev : (fun x ↦ if hx' : x ∈ (triv k).baseSet then
          (A.γ k x) ^ 2 * inner ℝ (eF ((triv k).linearEquivAt ℝ x hx' (s₁ x)))
            (eF ((triv k).linearEquivAt ℝ x hx' (s₂ x))) else 0) =ᶠ[𝓝 x₀]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot_ts] with z hz
        split_ifs <;> simp [hz]
      exact contMDiffAt_const.congr_of_eventuallyEq hev
  let stdBasis : Fin r → F := fun a ↦ eF.symm (EuclideanSpace.single a 1)
  let rawFrame : Fin A.m → ∀ x : M, Fin r → V x := fun i x a ↦ (triv i).symmL ℝ x (stdBasis a)
  let G : Fin A.m → M → Matrix (Fin r) (Fin r) ℝ :=
    fun i x a b ↦ h_inner x (rawFrame i x a) (rawFrame i x b)
  have hG_symm : ∀ i x, (G i x).IsSymm := fun i x ↦ by
    ext a b; exact h_symm x _ _
  have hG_pos : ∀ i, ∀ x ∈ A.bigDom i, ∀ v : Fin r → ℝ, v ≠ 0 →
      0 < dotProduct v ((G i x).mulVec v) := by
    intro i x hx v hv
    let u : V x := ∑ a : Fin r, v a • rawFrame i x a
    have hdot_eq : dotProduct v ((G i x).mulVec v) = h_inner x u u := by
      have hsum_l : ∀ w : V x, h_inner x u w = ∑ a : Fin r, v a * h_inner x (rawFrame i x a) w := by
        intro w
        have hind : ∀ s : Finset (Fin r),
            h_inner x (∑ a ∈ s, v a • rawFrame i x a) w =
              ∑ a ∈ s, v a * h_inner x (rawFrame i x a) w := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            have h0 := h_smul x 0 0 w; simpa using h0
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, h_add x, h_smul x, ih, Finset.sum_insert ha]
        exact hind Finset.univ
      have hsum_r : ∀ a, h_inner x (rawFrame i x a) u =
          ∑ b : Fin r, h_inner x (rawFrame i x a) (rawFrame i x b) * v b := by
        intro a
        rw [h_symm x, hsum_l]
        refine Finset.sum_congr rfl fun b _ ↦ by rw [h_symm x, mul_comm]
      rw [hsum_l]
      simp_rw [hsum_r, dotProduct, Matrix.mulVec, dotProduct, G]
    rw [hdot_eq]
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hxe : x ∈ (triv i).baseSet := hU_triv i (A.bigDom_subset_closedBigDom i hx)
      have h0 := congrArg (fun z ↦ eF ((triv i).linearEquivAt ℝ x hxe z)) hu0
      simp only [u, map_sum, map_smul, map_zero, rawFrame] at h0
      have hlin : ∀ a, eF ((triv i).linearEquivAt ℝ x hxe ((triv i).symmL ℝ x (stdBasis a))) =
          EuclideanSpace.single a (1 : ℝ) := fun a ↦ by
        rw [(triv i).symmL_apply hxe, ← (triv i).linearEquivAt_symm_apply (R := ℝ) x hxe,
          LinearEquiv.apply_symm_apply]
        simp [stdBasis]
      simp_rw [hlin] at h0
      apply hv
      funext a
      have ha := congrArg (fun w : EuclideanSpace ℝ (Fin r) ↦ w.ofLp a) h0
      simpa [EuclideanSpace.single, Pi.single_apply] using ha
    exact lt_of_le_of_ne (h_nn x u) (Ne.symm fun h0 ↦ hu_ne (h_def x u h0))
  have hG_smooth : ∀ i, ∀ x₀ ∈ A.bigDom i, ∀ a b : Fin r,
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x ↦ G i x a b) x₀ := by
    intro i x₀ hx₀ a b
    have hxe : x₀ ∈ (triv i).baseSet := hU_triv i (A.bigDom_subset_closedBigDom i hx₀)
    have hloc : ∀ c : Fin r, ∃ s : Cₛ^∞⟮I; F, V⟯, ∀ᶠ z in 𝓝 x₀, s z = rawFrame i z c := by
      intro c
      obtain ⟨χ, hχ0, hχ1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
        (triv i).open_baseSet.isClosed_compl isClosed_singleton
        (disjoint_singleton_right.mpr fun h ↦ h hxe)
      let raw : ∀ z : M, V z := fun z ↦ χ z • rawFrame i z c
      have hsm : ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun z ↦ TotalSpace.mk' F z (raw z)) := by
        intro y
        by_cases hy : y ∈ (triv i).baseSet
        · rw [(triv i).contMDiffAt_section_iff hy]
          have hev : (fun z ↦ ((triv i) ⟨z, raw z⟩).2) =ᶠ[𝓝 y] fun z ↦ χ z • stdBasis c := by
            filter_upwards [(triv i).open_baseSet.mem_nhds hy] with z hz
            change (triv i).linearEquivAt ℝ z hz (χ z • (triv i).symmL ℝ z (stdBasis c)) = _
            rw [map_smul, (triv i).symmL_apply hz,
              ← (triv i).linearEquivAt_symm_apply (R := ℝ) z hz, LinearEquiv.apply_symm_apply]
          exact ((χ.contMDiff y).smul contMDiffAt_const).congr_of_eventuallyEq hev
        · have hmem : ∀ᶠ z in 𝓝 y, χ z = 0 := (eventually_nhdsSet_iff_forall.mp hχ0) y hy
          have hzero : (fun z ↦ TotalSpace.mk' F z (raw z)) =ᶠ[𝓝 y]
              fun z ↦ TotalSpace.mk' F z (0 : V z) := by
            filter_upwards [hmem] with z hz; simp [raw, hz]
          exact (contMDiff_zeroSection (𝕜 := ℝ) (IB := I) (F := F) (E := V) (n := ∞) y)
            |>.congr_of_eventuallyEq hzero
      refine ⟨⟨raw, hsm⟩, ?_⟩
      filter_upwards [(eventually_nhdsSet_iff_forall.mp hχ1) x₀ rfl] with z hz
      change χ z • rawFrame i z c = rawFrame i z c
      rw [hz, one_smul]
    obtain ⟨sa', hsa'⟩ := hloc a
    obtain ⟨sb', hsb'⟩ := hloc b
    have hev : (fun x ↦ G i x a b) =ᶠ[𝓝 x₀] fun x ↦ h_inner x (sa' x) (sb' x) := by
      filter_upwards [hsa', hsb'] with z hza hzb
      simp only [G, hza, hzb]
    exact (h_smooth sa' sb' x₀).congr_of_eventuallyEq hev
  let frame : Fin A.m → ∀ x : M, Fin r → V x :=
    fun i x a ↦ ∑ c : Fin r, gramSchmidtVec (G i x) a.1 c • rawFrame i x c
  have hframe_orth : ∀ i, ∀ x ∈ A.bigDom i, ∀ a b : Fin r,
      h_inner x (frame i x a) (frame i x b) = if a = b then 1 else 0 := by
    intro i x hx a b
    have hsum_l : ∀ (u : Fin r → ℝ) (w : V x),
        h_inner x (∑ c : Fin r, u c • rawFrame i x c) w =
          ∑ c : Fin r, u c * h_inner x (rawFrame i x c) w := by
      intro u w
      have hind : ∀ s : Finset (Fin r),
          h_inner x (∑ c ∈ s, u c • rawFrame i x c) w =
            ∑ c ∈ s, u c * h_inner x (rawFrame i x c) w := by
        intro s
        induction s using Finset.induction_on with
        | empty => have h0 := h_smul x 0 0 w; simpa using h0
        | @insert c s hc ih =>
          rw [Finset.sum_insert hc, h_add x, h_smul x, ih, Finset.sum_insert hc]
      exact hind Finset.univ
    have hbilin : ∀ u v : Fin r → ℝ,
        h_inner x (∑ c : Fin r, u c • rawFrame i x c) (∑ d : Fin r, v d • rawFrame i x d) =
          dotProduct u ((G i x).mulVec v) := by
      intro u v
      rw [hsum_l]
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      congr 1
      rw [h_symm x, hsum_l]
      refine Finset.sum_congr rfl fun d _ ↦ by rw [h_symm x, mul_comm]
    rw [hbilin]
    exact gramSchmidtVec_orthonormal (hG_symm i x) (hG_pos i x hx) a b
  have hframe_smooth : ∀ i, ∀ x₀ ∈ A.bigDom i, ∀ a : Fin r,
      ContMDiffAt I (I.prod 𝓘(ℝ, F)) ∞ (fun z ↦ TotalSpace.mk' F z (frame i z a)) x₀ := by
    intro i x₀ hx₀ a
    have hxe : x₀ ∈ (triv i).baseSet := hU_triv i (A.bigDom_subset_closedBigDom i hx₀)
    rw [(triv i).contMDiffAt_section_iff hxe]
    have hev : (fun z ↦ ((triv i) ⟨z, frame i z a⟩).2) =ᶠ[𝓝 x₀]
        fun z ↦ ∑ c : Fin r, gramSchmidtVec (G i z) a.1 c • stdBasis c := by
      filter_upwards [(triv i).open_baseSet.mem_nhds hxe] with z hz
      change (triv i).linearEquivAt ℝ z hz
        (∑ c : Fin r, gramSchmidtVec (G i z) a.1 c • (triv i).symmL ℝ z (stdBasis c)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [map_smul, (triv i).symmL_apply hz,
        ← (triv i).linearEquivAt_symm_apply (R := ℝ) z hz, LinearEquiv.apply_symm_apply]
    have hsm : ContMDiffAt I 𝓘(ℝ, F) ∞
        (fun z ↦ ∑ c : Fin r, gramSchmidtVec (G i z) a.1 c • stdBasis c) x₀ := by
      refine ContMDiffAt.sum fun c _ ↦ ?_
      exact (contMDiffAt_gramSchmidtVec I (hG_smooth i x₀ hx₀) (hG_pos i x₀ hx₀) a.1 c).smul
        contMDiffAt_const
    exact hsm.congr_of_eventuallyEq hev
  exact ⟨{
    fiberInner := h_inner
    fiberInner_add_left := h_add
    fiberInner_smul_left := h_smul
    fiberInner_symm := h_symm
    fiberInner_self_nonneg := h_nn
    fiberInner_self_eq_zero := h_def
    frame := frame
    frame_orthonormal := hframe_orth
    contMDiffAt_frame := hframe_smooth
    contMDiff_fiberInner := h_smooth
  }⟩

end OrthoFrameSection

end TauCeti
