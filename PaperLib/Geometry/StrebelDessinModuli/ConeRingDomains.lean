module

public import PaperLib.Geometry.StrebelDessinModuli.ConeRingChart

/-!
# Abstract Radial Ring-Domain Foliations and Inverse Metric Realization

Develops the abstract complex-analytic theory of maximal unit-disk ring-domain parameterizations
on an arbitrary complex 1-manifold `X` equipped with a continuous radial coordinate and local
disk charts (`RadialDiskChart`, `RadialDiskAtlas`), and bridges it to `SlitDevAtlas` on
`OnePoint ℂ` to realize every all-anti-diagonal normalized `(3π, 3π, 3π, 3π)` cone metric as
the Strebel metric of its canonical quadratic differential.

All results in this module compile under standard Lean axioms.

## Main definitions

* `PaperLib.Geometry.StrebelDessinModuli.RadialDiskChart`: local biholomorphic disk chart
  flattening a real radial function `rad : X → ℝ` to `‖η ·‖`.
* `PaperLib.Geometry.StrebelDessinModuli.RadialDiskAtlas`: continuous radial function on `X`
  admitting local radial disk charts on `{x | rad x < 1}`, with open domain `radialDomain`.
* `PaperLib.Geometry.StrebelDessinModuli.IsRingParam`: holomorphic disk parameterization
  `φ : ball 0 r → X` (`0 < r ≤ 1`) with prescribed local germ at `0` and `rad (φ w) = ‖w‖`.
* `PaperLib.Geometry.StrebelDessinModuli.SlitDevAtlas.toRadialDiskChart`,
  `PaperLib.Geometry.StrebelDessinModuli.SlitDevAtlas.toRadialDiskAtlas`: bridge from
  `SlitDevAtlas` on `OnePoint ℂ` to the abstract radial disk atlas API.

## Main results

* `PaperLib.Geometry.StrebelDessinModuli.exists_isRingParam_one`: maximal unit-disk extension
  of a local radial germ on any compact Hausdorff complex 1-manifold.
* `PaperLib.Geometry.StrebelDessinModuli.ringParams_inj_disjoint`: unified injectivity and
  pairwise disjointness of unit-disk ring parameterizations based at distinct zeros of `rad`.
* `PaperLib.Geometry.StrebelDessinModuli.iUnion_ringDomains_eq_radialDomain`: exhaustion of
  `A.radialDomain` by the union of unit-disk ring domains via radial descent.
* `PaperLib.Geometry.StrebelDessinModuli.quadDiff_isStrebel_and_metric_eq`: for any
  all-anti-diagonal normalized `B : SlitDevAtlas g`, `B.quadDiff` is a unit four-simple-zero
  Strebel differential whose induced cone metric equals `g`.

## References

* Kurt Strebel, *Quadratic Differentials*, Ergebnisse der Mathematik und ihrer Grenzgebiete,
  Springer, 1984.
* Frederick P. Gardiner and Nikola Lakic, *Quasiconformal Teichmüller Theory*, Mathematical
  Surveys and Monographs, vol. 76, American Mathematical Society, 2000.
* Alexandre Eremenko, *Metrics of positive curvature with conic singularities on the sphere*,
  Proceedings of the American Mathematical Society 132 (2004), 3349–3355.
-/

public noncomputable section

open Complex Filter Function IsManifold Matrix Metric OnePoint Set Topology
open scoped Manifold MatrixGroups

namespace PaperLib.Geometry.StrebelDessinModuli

open TauCeti.RiemannSurface

/-! ### 1. Abstract Radial Disk Charts, Atlases, and Ring Parameterizations -/

/-- A local biholomorphic disk chart `(V, η, τ)` around a point `y : X` on a complex
1-manifold flattening a real radial function `rad : X → ℝ` to `‖η ·‖`. -/
structure RadialDiskChart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (rad : X → ℝ) (y : X) where
  /-- Open chart neighborhood of `y` in `X`. -/
  V : Set X
  /-- Radius of the coordinate disk `ball (η y) δ`. -/
  δ : ℝ
  /-- Forward holomorphic chart coordinate flattening `rad` to `‖η ·‖`. -/
  η : X → ℂ
  /-- Inverse holomorphic coordinate from `ball (η y) δ` to `V`. -/
  τ : ℂ → X
  isOpen_V : IsOpen V
  mem_V : y ∈ V
  δ_pos : 0 < δ
  mapsTo_η : MapsTo η V (ball (η y) δ)
  mapsTo_τ : MapsTo τ (ball (η y) δ) V
  leftInvOn : LeftInvOn τ η V
  rightInvOn : RightInvOn τ η (ball (η y) δ)
  mdiff_η : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) η V
  mdiff_τ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) τ (ball (η y) δ)
  norm_η : ∀ x ∈ V, ‖η x‖ = rad x

/-- A global continuous radial coordinate `rad : X → ℝ` on a complex 1-manifold `X` admitting
canonical `RadialDiskChart` coordinates around every point of `{x | rad x < 1}`. -/
structure RadialDiskAtlas (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] where
  /-- Global continuous radial coordinate on `X`. -/
  rad : X → ℝ
  continuous_rad : Continuous rad
  exists_chart : ∀ {y : X}, rad y < 1 → Nonempty (RadialDiskChart rad y)

/-- The open radial sublevel domain `{x : X | A.rad x < 1}` of a `RadialDiskAtlas X`. -/
@[expose] def RadialDiskAtlas.radialDomain {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (A : RadialDiskAtlas X) : Set X :=
  {x : X | A.rad x < 1}

/-- The radial sublevel domain `A.radialDomain` is open in `X`. -/
lemma RadialDiskAtlas.isOpen_radialDomain {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (A : RadialDiskAtlas X) : IsOpen A.radialDomain :=
  isOpen_lt A.continuous_rad continuous_const

/-- Identity theorem for holomorphic maps from a connected open subset of `ℂ` into any
Hausdorff complex 1-manifold `X`. -/
private lemma mdifferentiableOn_eqOn_of_eventuallyEq_manifold
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {U : Set ℂ} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {f g : ℂ → X} (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f U)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hev : f =ᶠ[𝓝 z₀] g) :
    EqOn f g U := by
  let S : Set ℂ := {z ∈ U | f =ᶠ[𝓝 z] g}
  have hSopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hfg⟩
    filter_upwards [hUo.mem_nhds hzU, hfg.eventually_nhds] with w hwU hwfg
    exact ⟨hwU, hwfg⟩
  have hSclosed : ∀ z ∈ U, z ∈ closure S → z ∈ S := by
    intro z hzU hzcl
    have hfc : ContinuousAt f z := (hf.mdifferentiableAt (hUo.mem_nhds hzU)).continuousAt
    have hgc : ContinuousAt g z := (hg.mdifferentiableAt (hUo.mem_nhds hzU)).continuousAt
    have hfz_eq : f z = g z := by
      by_contra hne
      obtain ⟨V₁, V₂, hV₁, hV₂, hfV₁, hgV₂, hdisj⟩ := t2_separation hne
      have hnhds : f ⁻¹' V₁ ∩ g ⁻¹' V₂ ∈ 𝓝 z :=
        Filter.inter_mem (hfc.preimage_mem_nhds (hV₁.mem_nhds hfV₁))
          (hgc.preimage_mem_nhds (hV₂.mem_nhds hgV₂))
      obtain ⟨w, ⟨hw1, hw2⟩, hwS⟩ := mem_closure_iff_nhds.mp hzcl _ hnhds
      exact Set.disjoint_left.mp hdisj hw1 (hwS.2.self_of_nhds ▸ hw2)
    let e := chartAt ℂ (f z)
    have hnhds : U ∩ f ⁻¹' e.source ∩ g ⁻¹' e.source ∈ 𝓝 z :=
      Filter.inter_mem
        (Filter.inter_mem (hUo.mem_nhds hzU)
          (hfc.preimage_mem_nhds (e.open_source.mem_nhds (mem_chart_source ℂ (f z)))))
        (hgc.preimage_mem_nhds (e.open_source.mem_nhds (hfz_eq ▸ mem_chart_source ℂ (f z))))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨w, hwB, hwS⟩ := mem_closure_iff_nhds.mp hzcl (ball z r) (ball_mem_nhds z hr)
    have hfa : AnalyticOnNhd ℂ (e ∘ f) (ball z r) := by
      refine DifferentiableOn.analyticOnNhd (fun t ht ↦ ?_) isOpen_ball
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ f) t :=
        (mdifferentiableAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (f z)) (hball ht).1.2).comp
          t (hf.mdifferentiableAt (hUo.mem_nhds (hball ht).1.1))
      exact (mdifferentiableAt_iff_differentiableAt.mp h1).differentiableWithinAt
    have hga : AnalyticOnNhd ℂ (e ∘ g) (ball z r) := by
      refine DifferentiableOn.analyticOnNhd (fun t ht ↦ ?_) isOpen_ball
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ g) t :=
        (mdifferentiableAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (f z)) (hball ht).2).comp
          t (hg.mdifferentiableAt (hUo.mem_nhds (hball ht).1.1))
      exact (mdifferentiableAt_iff_differentiableAt.mp h1).differentiableWithinAt
    have heq_ball : EqOn (e ∘ f) (e ∘ g) (ball z r) :=
      hfa.eqOn_of_preconnected_of_eventuallyEq hga (convex_ball z r).isPreconnected hwB
        (hwS.2.mono fun _ h ↦ congrArg e h)
    refine ⟨hzU, Filter.mem_of_superset (ball_mem_nhds z hr) fun t ht ↦ ?_⟩
    have h2 := congrArg e.symm (heq_ball ht)
    simp only [Function.comp_apply] at h2
    rwa [e.left_inv (hball ht).1.2, e.left_inv (hball ht).2] at h2
  have hcompl_open : IsOpen (U \ S) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hzS⟩
    have hz_not_cl : z ∉ closure S := fun hcl ↦ hzS (hSclosed z hzU hcl)
    filter_upwards [hUo.mem_nhds hzU, isClosed_closure.isOpen_compl.mem_nhds hz_not_cl]
      with w hwU hwnc
    exact ⟨hwU, fun hwS ↦ hwnc (subset_closure hwS)⟩
  have hUsub : U ⊆ S ∪ (U \ S) := fun z hz ↦ by
    by_cases h : z ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  have h1 : (U ∩ S).Nonempty := ⟨z₀, hz₀, hz₀, hev⟩
  have h2 : ¬ (U ∩ (U \ S)).Nonempty := by
    intro hne
    obtain ⟨w, _, hwS, _, hwnS⟩ := hUc S (U \ S) hSopen hcompl_open hUsub h1 hne
    exact hwnS hwS
  intro z hzU
  by_contra hne
  have hz_notS : z ∉ S := fun hzS ↦ hne hzS.2.self_of_nhds
  exact h2 ⟨z, hzU, hzU, hz_notS⟩

/-- A holomorphic disk parameterization `φ : ball 0 r → X` (`0 < r ≤ 1`) based at `p : X` with
normalized local germ `C₀.τ` at `0` and exact radial normalization `rad (φ w) = ‖w‖`. -/
@[expose] def IsRingParam {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {rad : X → ℝ} {p : X} (C₀ : RadialDiskChart rad p) (r : ℝ) (φ : ℂ → X) : Prop :=
  0 < r ∧ r ≤ 1 ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (ball (0 : ℂ) r) ∧
  φ 0 = p ∧ (∀ w ∈ ball (0 : ℂ) r, rad (φ w) = ‖w‖) ∧ φ =ᶠ[𝓝 (0 : ℂ)] C₀.τ

/-- Base ring-domain parameterization given by `C₀.τ` on `ball 0 (min C₀.δ 1)` when
`rad p = 0`. -/
lemma isRingParam_base {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {rad : X → ℝ} {p : X} (C₀ : RadialDiskChart rad p) (hp : rad p = 0) :
    IsRingParam C₀ (min C₀.δ 1) C₀.τ := by
  have hηp : C₀.η p = 0 := by
    rw [← norm_eq_zero, C₀.norm_η p C₀.mem_V, hp]
  have hr : 0 < min C₀.δ 1 := lt_min C₀.δ_pos one_pos
  have hsub : ball (0 : ℂ) (min C₀.δ 1) ⊆ ball (C₀.η p) C₀.δ := by
    rw [hηp]; exact Metric.ball_subset_ball (min_le_left _ _)
  refine ⟨hr, min_le_right _ _, C₀.mdiff_τ.mono hsub, ?_, ?_, Filter.EventuallyEq.rfl⟩
  · rw [← hηp]; exact C₀.leftInvOn C₀.mem_V
  · intro w hw
    have hwC : w ∈ ball (C₀.η p) C₀.δ := hsub hw
    rw [← C₀.norm_η (C₀.τ w) (C₀.mapsTo_τ hwC), C₀.rightInvOn hwC]

/-- Any two ring-domain parameterizations with the same base chart agree on the smaller disk. -/
lemma isRingParam_eqOn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {rad : X → ℝ} {p : X} {C₀ : RadialDiskChart rad p}
    {r₁ r₂ : ℝ} {φ₁ φ₂ : ℂ → X}
    (h₁ : IsRingParam C₀ r₁ φ₁) (h₂ : IsRingParam C₀ r₂ φ₂) :
    EqOn φ₁ φ₂ (ball (0 : ℂ) (min r₁ r₂)) := by
  have hr : 0 < min r₁ r₂ := lt_min h₁.1 h₂.1
  exact mdifferentiableOn_eqOn_of_eventuallyEq_manifold isOpen_ball
    (convex_ball (0 : ℂ) (min r₁ r₂)).isPreconnected
    (h₁.2.2.1.mono (Metric.ball_subset_ball (min_le_left _ _)))
    (h₂.2.2.1.mono (Metric.ball_subset_ball (min_le_right _ _)))
    (mem_ball_self hr) (h₁.2.2.2.2.2.trans h₂.2.2.2.2.2.symm)

/-- Any ring-domain parameterization maps `ball 0 r` into `{x : X | rad x < 1}`. -/
lemma isRingParam_rad_lt_one {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {rad : X → ℝ} {p : X} {C₀ : RadialDiskChart rad p}
    {r : ℝ} {φ : ℂ → X} (hφ : IsRingParam C₀ r φ)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) r) : rad (φ w) < 1 := by
  rw [hφ.2.2.2.2.1 w hw]
  exact lt_of_lt_of_le (by simpa [Metric.mem_ball] using hw) hφ.2.1

/-- Near any point `w₀ ∈ ball 0 r`, a ring parameterization `φ` composes with any `RadialDiskChart`
whose domain contains `φ w₀` as a pure rotation `w ↦ c * w` (`‖c‖ = 1`). -/
lemma isRingParam_local_chart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {rad : X → ℝ} {p y : X} {C₀ : RadialDiskChart rad p}
    {r : ℝ} {φ : ℂ → X} (hφ : IsRingParam C₀ r φ)
    {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) r) (C : RadialDiskChart rad y) (hmem : φ w₀ ∈ C.V) :
    ∃ (δ₁ : ℝ) (c : ℂ), 0 < δ₁ ∧ ball w₀ δ₁ ⊆ ball (0 : ℂ) r ∧
      MapsTo φ (ball w₀ δ₁) C.V ∧ ‖c‖ = 1 ∧
      (∀ w ∈ ball w₀ δ₁, C.η (φ w) = c * w) ∧
      (∀ w ∈ ball w₀ δ₁, φ w = C.τ (c * w)) := by
  have hcont : ContinuousAt φ w₀ :=
    (hφ.2.2.1.mdifferentiableAt (isOpen_ball.mem_nhds hw₀)).continuousAt
  have hnhds : ball (0 : ℂ) r ∩ φ ⁻¹' C.V ∈ 𝓝 w₀ :=
    Filter.inter_mem (isOpen_ball.mem_nhds hw₀)
      (hcont.preimage_mem_nhds (C.isOpen_V.mem_nhds hmem))
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hsub : ball w₀ δ₁ ⊆ ball (0 : ℂ) r := fun w hw ↦ (hball hw).1
  have hmaps : MapsTo φ (ball w₀ δ₁) C.V := fun w hw ↦ (hball hw).2
  have hdiff : DifferentiableOn ℂ (C.η ∘ φ) (ball w₀ δ₁) := fun w hw ↦ by
    have hmd1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ w :=
      hφ.2.2.1.mdifferentiableAt (isOpen_ball.mem_nhds (hsub hw))
    have hmd2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) C.η (φ w) :=
      C.mdiff_η.mdifferentiableAt (C.isOpen_V.mem_nhds (hmaps hw))
    exact (mdifferentiableAt_iff_differentiableAt.mp (hmd2.comp w hmd1)).differentiableWithinAt
  have hnorm : ∀ w ∈ ball w₀ δ₁, ‖(C.η ∘ φ) w‖ = ‖w‖ := fun w hw ↦ by
    simp only [Function.comp_apply, C.norm_η (φ w) (hmaps hw), hφ.2.2.2.2.1 w (hsub hw)]
  obtain ⟨c, hc1, hc_eq⟩ := holo_eq_const_mul_id_of_norm_eq_norm hδ₁ hdiff hnorm
  refine ⟨δ₁, c, hδ₁, hsub, hmaps, hc1, hc_eq, fun w hw ↦ ?_⟩
  have h1 : C.η (φ w) = c * w := hc_eq w hw
  rw [← h1, C.leftInvOn (hmaps hw)]

/-- The image of `ball 0 r` under any `IsRingParam` for a `RadialDiskAtlas` is open in `X`. -/
lemma isRingParam_isOpen_image {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (A : RadialDiskAtlas X) {p : X} {C₀ : RadialDiskChart A.rad p}
    {r : ℝ} {φ : ℂ → X} (hφ : IsRingParam C₀ r φ) :
    IsOpen (φ '' ball (0 : ℂ) r) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨w₀, hw₀, rfl⟩
  obtain ⟨C⟩ := A.exists_chart (isRingParam_rad_lt_one hφ hw₀)
  obtain ⟨δ₁, c, hδ₁, hsub, _, hc1, hc_η, hc_τ⟩ :=
    isRingParam_local_chart hφ hw₀ C C.mem_V
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc1; norm_num at hc1
  let W : Set X := C.V ∩ C.η ⁻¹' ball (c * w₀) δ₁
  have hWo : IsOpen W := C.mdiff_η.continuousOn.isOpen_inter_preimage C.isOpen_V isOpen_ball
  have hxW : φ w₀ ∈ W := by
    refine ⟨C.mem_V, ?_⟩
    change C.η (φ w₀) ∈ ball (c * w₀) δ₁
    rw [hc_η w₀ (mem_ball_self hδ₁)]
    exact mem_ball_self hδ₁
  refine Filter.mem_of_superset (hWo.mem_nhds hxW) fun y hy ↦ ?_
  let w : ℂ := c⁻¹ * C.η y
  have hw_ball : w ∈ ball w₀ δ₁ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : w - w₀ = c⁻¹ * (C.η y - c * w₀) := by simp only [w]; field_simp [hc0]
    rw [hdiff, norm_mul, norm_inv, hc1, inv_one, one_mul]
    simpa [Metric.mem_ball, dist_eq_norm] using hy.2
  refine ⟨w, hsub hw_ball, ?_⟩
  rw [hc_τ w hw_ball, show c * w = C.η y by simp only [w]; field_simp [hc0], C.leftInvOn hy.1]

/-- Pullback of a quadratic differential `q : QuadraticDifferential X` along `IsRingParam` equals
`res / w₀ ^ 2` whenever `q` pulls back along a local radial chart `C` to `res / w ^ 2`. -/
lemma isRingParam_pullback_coeff {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X]
    {rad : X → ℝ} (q : QuadraticDifferential X) (res : ℂ)
    {p : X} {C₀ : RadialDiskChart rad p} {r : ℝ} {φ : ℂ → X}
    (hφ : IsRingParam C₀ r φ) {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) r \ {0})
    (C : RadialDiskChart rad (φ w₀))
    (hpb : ∀ w ∈ ball (C.η (φ w₀)) C.δ, w ≠ 0 →
      (q.pullback C.τ).coeff (OpenPartialHomeomorph.refl ℂ) w = res / w ^ 2) :
    (q.pullback φ).coeff (OpenPartialHomeomorph.refl ℂ) w₀ = res / w₀ ^ 2 := by
  obtain ⟨δ₁, c, hδ₁, _, _, hc1, hc_η, hc_τ⟩ :=
    isRingParam_local_chart hφ hw₀.1 C C.mem_V
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc1; norm_num at hc1
  have hcw₀_ball : c * w₀ ∈ ball (C.η (φ w₀)) C.δ := by
    rw [hc_η w₀ (mem_ball_self hδ₁)]; exact mem_ball_self C.δ_pos
  have hcw₀_ne : c * w₀ ≠ 0 := mul_ne_zero hc0 hw₀.2
  have hev : φ =ᶠ[𝓝 w₀] fun t : ℂ ↦ C.τ (c * t) :=
    Filter.mem_of_superset (Metric.ball_mem_nhds w₀ hδ₁) hc_τ
  let d := chartAt ℂ (φ w₀)
  have hφ_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ w₀ :=
    hφ.2.2.1.mdifferentiableAt (isOpen_ball.mem_nhds hw₀.1)
  have hτ_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) C.τ (c * w₀) :=
    C.mdiff_τ.mdifferentiableAt (isOpen_ball.mem_nhds hcw₀_ball)
  have hpb_φ := q.coeff_pullback (φ := φ) (x := w₀)
    (e := chartAt ℂ w₀) (d := d) (chart_mem_maximalAtlas w₀) (chart_mem_maximalAtlas (φ w₀))
    (mem_chart_source ℂ w₀) (mem_chart_source ℂ (φ w₀)) hφ_md
  have hτcw : C.τ (c * w₀) = φ w₀ := (hc_τ w₀ (mem_ball_self hδ₁)).symm
  have hτ_src : C.τ (c * w₀) ∈ d.source := by rw [hτcw]; exact mem_chart_source ℂ (φ w₀)
  have hpb_τ := q.coeff_pullback (φ := C.τ) (x := c * w₀)
    (e := chartAt ℂ (c * w₀)) (d := d) (chart_mem_maximalAtlas (c * w₀))
    (chart_mem_maximalAtlas (φ w₀)) (mem_chart_source ℂ (c * w₀)) hτ_src hτ_md
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm,
    id_eq, comp_id] at hpb_φ hpb_τ
  have hd_τ_diff : DifferentiableAt ℂ (d ∘ C.τ) (c * w₀) := by
    have hd_md : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) d (C.τ (c * w₀)) :=
      mdifferentiableAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (φ w₀)) hτ_src
    exact mdifferentiableAt_iff_differentiableAt.mp (hd_md.comp (c * w₀) hτ_md)
  have hder_eq : deriv (d ∘ φ) w₀ = deriv (d ∘ C.τ) (c * w₀) * c := by
    have hev_d : (d ∘ φ) =ᶠ[𝓝 w₀] fun t ↦ (d ∘ C.τ) (c * t) :=
      hev.mono fun t ht ↦ by simp only [Function.comp_apply, ht]
    rw [hev_d.deriv_eq]
    simpa only [Function.comp_def, mul_one] using
      (hd_τ_diff.hasDerivAt.comp w₀ ((hasDerivAt_id w₀).const_mul c)).deriv
  have hcoeff_eq : q.coeff d (d (C.τ (c * w₀))) = q.coeff d (d (φ w₀)) := by
    rw [hτcw]
  rw [hcoeff_eq] at hpb_τ
  rw [hpb_φ, hder_eq, mul_pow, ← mul_assoc, ← hpb_τ,
    hpb (c * w₀) hcw₀_ball hcw₀_ne]
  field_simp [hc0, hw₀.2]

/-! ### 2. Radial-Projection Ball Gluing and Maximal Extension to `R = 1` -/

/-- Radial projection onto the circle of radius `R` never increases Euclidean distance to any
point on `{‖w_c‖ = R}`: for `‖w‖ ≥ R > 0`, `‖(R / ‖w‖) • w - w_c‖ ≤ ‖w - w_c‖`. -/
private lemma norm_radial_proj_sub_le {R : ℝ} (hR : 0 < R) {w w_c : ℂ}
    (hw : R ≤ ‖w‖) (hwc : ‖w_c‖ = R) :
    ‖((R / ‖w‖ : ℝ) : ℂ) * w - w_c‖ ≤ ‖w - w_c‖ := by
  have hnw_pos : 0 < ‖w‖ := lt_of_lt_of_le hR hw
  set w₀ : ℂ := ((R / ‖w‖ : ℝ) : ℂ) * w
  have hw₀_norm : ‖w₀‖ = R := by
    simp only [w₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR.le hnw_pos.le)]
    field_simp [hnw_pos.ne']
  set lam : ℝ := ‖w‖ / R
  have hlam : 1 ≤ lam := (one_le_div hR).mpr hw
  have hw_eq : w = (lam : ℂ) * w₀ := by
    simp only [w₀, lam, ← mul_assoc, ← Complex.ofReal_mul]
    have h1 : ‖w‖ / R * (R / ‖w‖) = 1 := by field_simp [hR.ne', hnw_pos.ne']
    rw [h1, Complex.ofReal_one, one_mul]
  have hsq : ‖w₀ - w_c‖ ^ 2 ≤ ‖w - w_c‖ ^ 2 := by
    have hnorm_sub (u v : ℂ) :
        ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u.re * v.re + u.im * v.im) := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im]; ring
    have hdot_le : w₀.re * w_c.re + w₀.im * w_c.im ≤ R ^ 2 := by
      have hcs : (w₀.re * w_c.re + w₀.im * w_c.im) ^ 2 ≤
          (w₀.re ^ 2 + w₀.im ^ 2) * (w_c.re ^ 2 + w_c.im ^ 2) := by
        nlinarith [sq_nonneg (w₀.re * w_c.im - w₀.im * w_c.re)]
      have h1 : w₀.re ^ 2 + w₀.im ^ 2 = R ^ 2 := by
        rw [← hw₀_norm, Complex.sq_norm, Complex.normSq_apply]; ring
      have h2 : w_c.re ^ 2 + w_c.im ^ 2 = R ^ 2 := by
        rw [← hwc, Complex.sq_norm, Complex.normSq_apply]; ring
      rw [h1, h2] at hcs
      nlinarith [sq_nonneg R]
    rw [hnorm_sub w₀ w_c, hnorm_sub w w_c, hw_eq]
    have hnorm_lam : ‖(lam : ℂ) * w₀‖ = lam * R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hw₀_norm]
    rw [hnorm_lam, hw₀_norm, hwc]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero]
    have hnonneg :
        0 ≤ (lam - 1) * ((lam + 1) * R ^ 2 - 2 * (w₀.re * w_c.re + w₀.im * w_c.im)) :=
      mul_nonneg (sub_nonneg.mpr hlam) (by nlinarith [hdot_le, sq_nonneg R])
    nlinarith
  nlinarith [norm_nonneg (w₀ - w_c), norm_nonneg (w - w_c)]

/-- Local holomorphic extension of `φ_max` across a boundary point `w_b ∈ sphere 0 R`
(`0 < R < 1`), using compactness of `X` and `A.exists_chart`. -/
private lemma radial_local_ext {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X]
    (A : RadialDiskAtlas X) {p : X} {C₀ : RadialDiskChart A.rad p}
    {R : ℝ} (hR_pos : 0 < R) (hR_lt : R < 1) {φ_max : ℂ → X}
    (hφ_max : IsRingParam C₀ R φ_max)
    {w_b : ℂ} (hwb : w_b ∈ sphere (0 : ℂ) R) :
    ∃ (ρ : ℝ) (ψ : ℂ → X), 0 < ρ ∧ ρ < R ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ (ball w_b ρ) ∧
      (∀ w ∈ ball w_b ρ, A.rad (ψ w) = ‖w‖) ∧
      EqOn ψ φ_max (ball (0 : ℂ) R ∩ ball w_b ρ) := by
  have hwb_norm : ‖w_b‖ = R := by simpa [Metric.mem_sphere] using hwb
  let seq : ℕ → X := fun n ↦
    φ_max ((((n : ℝ) + 1) / ((n : ℝ) + 2) : ℝ) * w_b)
  obtain ⟨x_b, _, hx_cl⟩ :=
    isCompact_univ.exists_clusterPt (f := Filter.map seq atTop) (by simp)
  have hcl_ex : ∀ {s : Set X} {q : ℕ → Prop},
      s ∈ 𝓝 x_b → (∀ᶠ n in atTop, q n) → ∃ n : ℕ, seq n ∈ s ∧ q n := by
    intro s q hs hq
    have hmem : s ∩ seq '' {n : ℕ | q n} ∈ 𝓝 x_b ⊓ Filter.map seq atTop :=
      Filter.inter_mem_inf hs (Filter.image_mem_map hq)
    obtain ⟨_, hys, n, hnq, rfl⟩ := hx_cl.nonempty_of_mem hmem
    exact ⟨n, hys, hnq⟩
  have ht_lt (n : ℕ) : ((n : ℝ) + 1) / ((n : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have ht_pos (n : ℕ) : 0 < ((n : ℝ) + 1) / ((n : ℝ) + 2) := by positivity
  have ht_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
        fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) := funext fun n ↦ by
      have hne : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne]; ring
    rw [heq]
    simpa only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two,
      sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
  have hrad_xb : A.rad x_b = R := by
    have hlim2 : Tendsto (fun n : ℕ ↦ A.rad (seq n)) atTop (𝓝 R) := by
      have heq : (fun n : ℕ ↦ A.rad (seq n)) =
          fun n : ℕ ↦ (((n : ℝ) + 1) / ((n : ℝ) + 2)) * R := funext fun n ↦ by
        have hmem : ((((n : ℝ) + 1) / ((n : ℝ) + 2) : ℝ) : ℂ) * w_b ∈ ball (0 : ℂ) R := by
          rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (ht_pos _).le, hwb_norm]
          exact mul_lt_of_lt_one_left hR_pos (ht_lt _)
        rw [show seq n = φ_max ((((n : ℝ) + 1) / ((n : ℝ) + 2) : ℝ) * w_b) from rfl,
          hφ_max.2.2.2.2.1 _ hmem, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (ht_pos _).le, hwb_norm]
      rw [heq]
      simpa using ht_lim.mul_const R
    by_contra hne
    obtain ⟨U, V, hUo, hVo, hxbU, hRV, hdisj⟩ := t2_separation hne
    have hs : A.rad ⁻¹' U ∈ 𝓝 x_b :=
      A.continuous_rad.continuousAt.preimage_mem_nhds (hUo.mem_nhds hxbU)
    have hq : ∀ᶠ n in atTop, A.rad (seq n) ∈ V := hlim2.eventually (hVo.mem_nhds hRV)
    obtain ⟨n, hnU, hnV⟩ := hcl_ex hs hq
    exact Set.disjoint_left.mp hdisj hnU hnV
  have hxb_lt : A.rad x_b < 1 := by linarith
  obtain ⟨C⟩ := A.exists_chart hxb_lt
  let ρ : ℝ := min (C.δ / 3) (R / 2)
  have hρ_pos : 0 < ρ := lt_min (by linarith [C.δ_pos]) (by linarith)
  have hρ_lt_R : ρ < R := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hcontη : ContinuousAt C.η x_b := (C.mdiff_η.mdifferentiableAt
    (C.isOpen_V.mem_nhds C.mem_V)).continuousAt
  have hWb_nhds : C.V ∩ C.η ⁻¹' ball (C.η x_b) (C.δ / 3) ∈ 𝓝 x_b :=
    Filter.inter_mem (C.isOpen_V.mem_nhds C.mem_V)
      (hcontη.preimage_mem_nhds (Metric.ball_mem_nhds (C.η x_b) (by linarith [C.δ_pos])))
  have hev3 : ∀ᶠ n : ℕ in atTop, (1 - (((n : ℝ) + 1) / ((n : ℝ) + 2))) * R < ρ := by
    have hlim3 : Tendsto (fun n : ℕ ↦ (1 - (((n : ℝ) + 1) / ((n : ℝ) + 2))) * R)
        atTop (𝓝 0) := by
      simpa only [sub_self, zero_mul] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_lim).mul_const R
    exact hlim3.eventually (gt_mem_nhds hρ_pos)
  obtain ⟨n, ⟨hnV, hnη⟩, hndist⟩ := hcl_ex hWb_nhds hev3
  have hnη_norm : ‖C.η (seq n) - C.η x_b‖ < C.δ / 3 := by
    simpa [Metric.mem_ball, dist_eq_norm] using hnη
  set t_n : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 2)
  set w_n : ℂ := (t_n : ℂ) * w_b
  have hwn_ball : w_n ∈ ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (ht_pos _).le, hwb_norm]
    exact mul_lt_of_lt_one_left hR_pos (ht_lt _)
  have hwn_wb : w_n ∈ ball w_b ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : w_n - w_b = -(((1 - t_n : ℝ) : ℂ) * w_b) := by
      simp only [w_n]; push_cast; ring
    rw [hsub, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [ht_lt n]), hwb_norm]
    exact hndist
  obtain ⟨δ₁, c, hδ₁, _, _, hc1, hc_η, hc_τ⟩ :=
    isRingParam_local_chart hφ_max hwn_ball C hnV
  have hc_wn : C.η (φ_max w_n) = c * w_n := hc_η w_n (mem_ball_self hδ₁)
  have hmaps_c : MapsTo (fun w : ℂ ↦ c * w) (ball w_b ρ) (ball (C.η x_b) C.δ) := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    have h1 : ‖c * w - c * w_b‖ < C.δ / 3 := by
      rw [← mul_sub, norm_mul, hc1, one_mul]
      exact lt_of_lt_of_le hw (min_le_left _ _)
    have h2 : ‖c * w_b - c * w_n‖ < C.δ / 3 := by
      rw [← mul_sub, norm_mul, hc1, one_mul, norm_sub_rev]
      have hwn_norm : ‖w_n - w_b‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hwn_wb
      exact lt_of_lt_of_le hwn_norm (min_le_left _ _)
    have h3 : ‖c * w_n - C.η x_b‖ < C.δ / 3 := by rw [← hc_wn]; exact hnη_norm
    have htri : ‖c * w - C.η x_b‖ ≤
        ‖c * w - c * w_b‖ + ‖c * w_b - c * w_n‖ + ‖c * w_n - C.η x_b‖ := by
      calc ‖c * w - C.η x_b‖
          ≤ ‖c * w - c * w_n‖ + ‖c * w_n - C.η x_b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (‖c * w - c * w_b‖ + ‖c * w_b - c * w_n‖) + ‖c * w_n - C.η x_b‖ := by
            linarith [norm_sub_le_norm_sub_add_norm_sub (c * w) (c * w_b) (c * w_n)]
    linarith
  let ψ : ℂ → X := fun w ↦ C.τ (c * w)
  have hψ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ (ball w_b ρ) := fun w hw ↦ by
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun t : ℂ ↦ c * t) w :=
      (differentiableAt_id.const_mul c).mdifferentiableAt
    have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) C.τ (c * w) :=
      C.mdiff_τ.mdifferentiableAt (isOpen_ball.mem_nhds (hmaps_c hw))
    exact (h2.comp w h1).mdifferentiableWithinAt
  have hψ_rad : ∀ w ∈ ball w_b ρ, A.rad (ψ w) = ‖w‖ := fun w hw ↦ by
    have hcw : c * w ∈ ball (C.η x_b) C.δ := hmaps_c hw
    rw [← C.norm_η (C.τ (c * w)) (C.mapsTo_τ hcw), C.rightInvOn hcw, norm_mul, hc1, one_mul]
  have hψ_eq : EqOn ψ φ_max (ball (0 : ℂ) R ∩ ball w_b ρ) := by
    have hconn : IsPreconnected (ball (0 : ℂ) R ∩ ball w_b ρ) :=
      ((convex_ball (0 : ℂ) R).inter (convex_ball w_b ρ)).isPreconnected
    have hev_wn : ψ =ᶠ[𝓝 w_n] φ_max :=
      Filter.mem_of_superset (Metric.ball_mem_nhds w_n hδ₁) fun w hw ↦ (hc_τ w hw).symm
    exact mdifferentiableOn_eqOn_of_eventuallyEq_manifold (isOpen_ball.inter isOpen_ball) hconn
      (hψ_md.mono inter_subset_right) (hφ_max.2.2.1.mono inter_subset_left)
      ⟨hwn_ball, hwn_wb⟩ hev_wn
  exact ⟨ρ, ψ, hρ_pos, hρ_lt_R, hψ_md, hψ_rad, hψ_eq⟩

/-- Two local holomorphic extensions centered on `sphere 0 R` that agree with `φ_max` on
`ball 0 R` agree on their full overlap `ball w₁ ρ₁ ∩ ball w₂ ρ₂`, by radial projection. -/
private lemma radial_overlap_eqOn {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
    {R : ℝ} (hR_pos : 0 < R) {φ_max : ℂ → X}
    {w₁ w₂ : ℂ} {ρ₁ ρ₂ : ℝ} {ψ₁ ψ₂ : ℂ → X}
    (hw₁ : ‖w₁‖ = R) (hw₂ : ‖w₂‖ = R)
    (hmd₁ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ₁ (ball w₁ ρ₁))
    (hmd₂ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ₂ (ball w₂ ρ₂))
    (heq₁ : EqOn ψ₁ φ_max (ball (0 : ℂ) R ∩ ball w₁ ρ₁))
    (heq₂ : EqOn ψ₂ φ_max (ball (0 : ℂ) R ∩ ball w₂ ρ₂)) :
    EqOn ψ₁ ψ₂ (ball w₁ ρ₁ ∩ ball w₂ ρ₂) := by
  intro w hw
  by_cases hlt : ‖w‖ < R
  · have hwR : w ∈ ball (0 : ℂ) R := by simpa [Metric.mem_ball] using hlt
    rw [heq₁ ⟨hwR, hw.1⟩, heq₂ ⟨hwR, hw.2⟩]
  · have hge : R ≤ ‖w‖ := not_lt.mp hlt
    set w₀ : ℂ := ((R / ‖w‖ : ℝ) : ℂ) * w
    have hw₀_norm : ‖w₀‖ = R := by
      have hnw : 0 < ‖w‖ := lt_of_lt_of_le hR_pos hge
      simp only [w₀, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hR_pos.le hnw.le)]
      field_simp [hnw.ne']
    have hw₀_mem : w₀ ∈ ball w₁ ρ₁ ∩ ball w₂ ρ₂ := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        exact lt_of_le_of_lt (norm_radial_proj_sub_le hR_pos hge hw₁)
          (by simpa [Metric.mem_ball, dist_eq_norm] using hw.1)
      · rw [Metric.mem_ball, dist_eq_norm]
        exact lt_of_le_of_lt (norm_radial_proj_sub_le hR_pos hge hw₂)
          (by simpa [Metric.mem_ball, dist_eq_norm] using hw.2)
    have hcont_t : ContinuousAt (fun t : ℝ ↦ (t : ℂ) * w₀) 1 := by fun_prop
    have hev_in : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
        (t : ℂ) * w₀ ∈ ball (0 : ℂ) R ∩ (ball w₁ ρ₁ ∩ ball w₂ ρ₂) := by
      have h1 : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), (t : ℂ) * w₀ ∈ ball w₁ ρ₁ ∩ ball w₂ ρ₂ :=
        nhdsWithin_le_nhds (hcont_t.preimage_mem_nhds
          ((isOpen_ball.inter isOpen_ball).mem_nhds (by simpa using hw₀_mem)))
      have h2 : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), 0 < t ∧ t < 1 :=
        Filter.Eventually.and (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one))
          self_mem_nhdsWithin
      filter_upwards [h1, h2] with t ht1 ⟨ht0, ht_lt⟩
      refine ⟨?_, ht1⟩
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht0.le, hw₀_norm]
      exact mul_lt_of_lt_one_left hR_pos ht_lt
    obtain ⟨t, htR, ht12⟩ := hev_in.exists
    set w' := (t : ℂ) * w₀
    have hev_w' : ψ₁ =ᶠ[𝓝 w'] ψ₂ := by
      have hopen3 : IsOpen (ball (0 : ℂ) R ∩ (ball w₁ ρ₁ ∩ ball w₂ ρ₂)) :=
        isOpen_ball.inter (isOpen_ball.inter isOpen_ball)
      filter_upwards [hopen3.mem_nhds ⟨htR, ht12⟩] with u ⟨huR, hu1, hu2⟩
      rw [heq₁ ⟨huR, hu1⟩, heq₂ ⟨huR, hu2⟩]
    exact mdifferentiableOn_eqOn_of_eventuallyEq_manifold (isOpen_ball.inter isOpen_ball)
      ((convex_ball w₁ ρ₁).inter (convex_ball w₂ ρ₂)).isPreconnected
      (hmd₁.mono inter_subset_left) (hmd₂.mono inter_subset_right) ht12 hev_w' hw

/-- Compact finite-subcover gluing on `sphere 0 R` extending `IsRingParam C₀ R φ_max`
(`0 < R < 1`) to a strictly larger radius `R' > R`. -/
private lemma radial_compact_extend {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X]
    (A : RadialDiskAtlas X) {p : X} {C₀ : RadialDiskChart A.rad p}
    {R : ℝ} (hR_pos : 0 < R) (hR_lt : R < 1) {φ_max : ℂ → X}
    (hφ_max : IsRingParam C₀ R φ_max) :
    ∃ R' : ℝ, R < R' ∧ ∃ φ' : ℂ → X, IsRingParam C₀ R' φ' := by
  choose ρ_of ψ_of hρ_pos _ hψ_md hψ_rad hψ_eq using
    fun x : sphere (0 : ℂ) R ↦ radial_local_ext A hR_pos hR_lt hφ_max x.2
  have hcover : sphere (0 : ℂ) R ⊆ ⋃ x : sphere (0 : ℂ) R, ball x.1 (ρ_of x) := fun w hw ↦
    Set.mem_iUnion.mpr ⟨⟨w, hw⟩, mem_ball_self (hρ_pos ⟨w, hw⟩)⟩
  obtain ⟨F, hF_cov⟩ := (isCompact_sphere (0 : ℂ) R).elim_finite_subcover
    (fun x : sphere (0 : ℂ) R ↦ ball x.1 (ρ_of x)) (fun _ ↦ isOpen_ball) hcover
  let O : Set ℂ := ball (0 : ℂ) R ∪ ⋃ x ∈ F, ball x.1 (ρ_of x)
  have hOo : IsOpen O := isOpen_ball.union (isOpen_biUnion fun _ _ ↦ isOpen_ball)
  have hcb_sub : closedBall (0 : ℂ) R ⊆ O := by
    intro w hw
    have hle : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall] using hw
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Or.inr (hF_cov (by simpa [Metric.mem_sphere] using heq))
    · exact Or.inl (by simpa [Metric.mem_ball] using hlt)
  obtain ⟨R', hR'_gt, hR'_le, hR'_sub⟩ : ∃ R' : ℝ, R < R' ∧ R' ≤ 1 ∧ ball (0 : ℂ) R' ⊆ O := by
    by_contra hno
    push Not at hno
    have hbad : ∀ n : ℕ, ∃ z : ℂ, z ∈ ball (0 : ℂ) (min (R + 1 / ((n : ℝ) + 1)) 1) ∧ z ∉ O := by
      intro n
      have hgt : R < min (R + 1 / ((n : ℝ) + 1)) 1 :=
        lt_min (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) hR_lt
      have hns := hno (min (R + 1 / ((n : ℝ) + 1)) 1) hgt (min_le_right _ _)
      exact Set.not_subset.mp hns
    choose z hz_ball hz_notO using hbad
    have hz_cb : ∀ n : ℕ, z n ∈ closedBall (0 : ℂ) 1 := fun n ↦
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_right _ _) (hz_ball n))
    obtain ⟨z_lim, _, m, hm_mono, hm_lim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hz_cb
    have hz_lim_le : ‖z_lim‖ ≤ R := by
      have hlim_norm : Tendsto (fun n ↦ ‖z (m n)‖) atTop (𝓝 ‖z_lim‖) :=
        continuous_norm.continuousAt.tendsto.comp hm_lim
      have hlim_rhs : Tendsto (fun n : ℕ ↦ R + 1 / ((m n : ℝ) + 1)) atTop (𝓝 R) := by
        simpa only [Function.comp_apply, add_zero] using (tendsto_const_nhds (x := R)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm_mono.tendsto_atTop)
      refine le_of_tendsto_of_tendsto hlim_norm hlim_rhs (Eventually.of_forall fun n ↦ ?_)
      have h1 : ‖z (m n)‖ < min (R + 1 / ((m n : ℝ) + 1)) 1 := by
        simpa [Metric.mem_ball] using hz_ball (m n)
      exact le_of_lt (lt_of_lt_of_le h1 (min_le_left _ _))
    have hz_lim_O : z_lim ∈ O := hcb_sub (by simpa [Metric.mem_closedBall] using hz_lim_le)
    obtain ⟨n, hnO⟩ := (hm_lim.eventually (hOo.mem_nhds hz_lim_O)).exists
    exact hz_notO (m n) hnO
  let φ' : ℂ → X := fun w ↦ by
    classical
    exact if w ∈ ball (0 : ℂ) R then φ_max w
      else if h : ∃ x ∈ F, w ∈ ball x.1 (ρ_of x) then ψ_of (Classical.choose h) w
      else p
  have hφ'_on_R : EqOn φ' φ_max (ball (0 : ℂ) R) := by
    intro w hw; classical dsimp only [φ']; rw [ite_eq_left_iff]; exact fun h ↦ absurd hw h
  have hφ'_on_F : ∀ x ∈ F, EqOn φ' (ψ_of x) (ball x.1 (ρ_of x)) := by
    intro x hx w hw
    classical
    by_cases hwR : w ∈ ball (0 : ℂ) R
    · rw [hφ'_on_R hwR, (hψ_eq x ⟨hwR, hw⟩).symm]
    · have hex : ∃ y ∈ F, w ∈ ball y.1 (ρ_of y) := ⟨x, hx, hw⟩
      simp only [φ', hwR, hex, ↓reduceIte, ↓reduceDIte]
      set y := Classical.choose hex
      have hy_spec := Classical.choose_spec hex
      exact radial_overlap_eqOn hR_pos (mem_sphere_zero_iff_norm.mp y.2)
        (mem_sphere_zero_iff_norm.mp x.2) (hψ_md y) (hψ_md x) (hψ_eq y) (hψ_eq x) ⟨hy_spec.2, hw⟩
  refine ⟨R', hR'_gt, φ', lt_trans hR_pos hR'_gt, hR'_le, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases hR'_sub hw with hwR | hwF
    · have hev : φ' =ᶠ[𝓝 w] φ_max :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hwR) hφ'_on_R
      exact ((hφ_max.2.2.1.mdifferentiableAt (isOpen_ball.mem_nhds hwR)).congr_of_eventuallyEq
        hev).mdifferentiableWithinAt
    · simp only [Set.mem_iUnion] at hwF
      obtain ⟨x, hxF, hwx⟩ := hwF
      have hev : φ' =ᶠ[𝓝 w] ψ_of x :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hwx) (hφ'_on_F x hxF)
      exact (((hψ_md x).mdifferentiableAt (isOpen_ball.mem_nhds hwx)).congr_of_eventuallyEq
        hev).mdifferentiableWithinAt
  · rw [hφ'_on_R (mem_ball_self hR_pos), hφ_max.2.2.2.1]
  · intro w hw
    rcases hR'_sub hw with hwR | hwF
    · rw [hφ'_on_R hwR, hφ_max.2.2.2.2.1 w hwR]
    · simp only [Set.mem_iUnion] at hwF
      obtain ⟨x, hxF, hwx⟩ := hwF
      rw [hφ'_on_F x hxF hwx, hψ_rad x w hwx]
  · have hev : φ' =ᶠ[𝓝 (0 : ℂ)] φ_max :=
      Filter.mem_of_superset (Metric.ball_mem_nhds 0 hR_pos) hφ'_on_R
    exact hev.trans hφ_max.2.2.2.2.2

/-- Every point `p : X` with `A.rad p = 0` and local radial chart `C₀` admits a full
unit-disk ring parameterization `IsRingParam C₀ 1 φ`. -/
theorem exists_isRingParam_one {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X]
    (A : RadialDiskAtlas X) {p : X} (hp : A.rad p = 0) (C₀ : RadialDiskChart A.rad p) :
    ∃ φ : ℂ → X, IsRingParam C₀ 1 φ := by
  let S : Set ℝ := {r : ℝ | ∃ φ : ℂ → X, IsRingParam C₀ r φ}
  have hbase := isRingParam_base C₀ hp
  have hS_ne : S.Nonempty := ⟨min C₀.δ 1, C₀.τ, hbase⟩
  have hS_bdd : BddAbove S := ⟨1, fun r ⟨_, hφ⟩ ↦ hφ.2.1⟩
  let R : ℝ := sSup S
  have hR_pos : 0 < R := lt_of_lt_of_le (lt_min C₀.δ_pos one_pos)
    (le_csSup hS_bdd ⟨C₀.τ, hbase⟩)
  have hR_le : R ≤ 1 := csSup_le hS_ne fun r ⟨_, hφ⟩ ↦ hφ.2.1
  -- Glue all `r ∈ S` into a maximal parameterization `φ_max` on `ball 0 R`.
  let φ_max : ℂ → X := fun w ↦ by
    classical
    exact if h : ∃ r ∈ S, w ∈ ball (0 : ℂ) r then
      Classical.choose (Classical.choose_spec h).1 w
    else p
  have hφ_max_eq : ∀ {r : ℝ} {φ : ℂ → X}, IsRingParam C₀ r φ →
      EqOn φ_max φ (ball (0 : ℂ) r) := by
    intro r φ hφ w hw
    classical
    have hex : ∃ r' ∈ S, w ∈ ball (0 : ℂ) r' := ⟨r, ⟨φ, hφ⟩, hw⟩
    simp only [φ_max, hex, ↓reduceDIte]
    set r' := Classical.choose hex
    have hr'_spec := Classical.choose_spec hex
    set φ' := Classical.choose hr'_spec.1
    have hφ' : IsRingParam C₀ r' φ' := Classical.choose_spec hr'_spec.1
    have hw_min : w ∈ ball (0 : ℂ) (min r' r) := by
      simp only [Metric.mem_ball, dist_zero_right, lt_min_iff]
      exact ⟨by simpa [Metric.mem_ball, r'] using hr'_spec.2, by simpa [Metric.mem_ball] using hw⟩
    exact isRingParam_eqOn hφ' hφ hw_min
  have hφ_max : IsRingParam C₀ R φ_max := by
    refine ⟨hR_pos, hR_le, ?_, ?_, ?_, ?_⟩
    · intro w hw
      have hnw : ‖w‖ < R := by simpa [Metric.mem_ball] using hw
      obtain ⟨r, ⟨φ, hφ⟩, hrw⟩ := exists_lt_of_lt_csSup hS_ne hnw
      have hwr : w ∈ ball (0 : ℂ) r := by simpa [Metric.mem_ball] using hrw
      have hev : φ_max =ᶠ[𝓝 w] φ :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hwr) (hφ_max_eq hφ)
      exact ((hφ.2.2.1.mdifferentiableAt (isOpen_ball.mem_nhds hwr)).congr_of_eventuallyEq
        hev).mdifferentiableWithinAt
    · rw [hφ_max_eq hbase (mem_ball_self hbase.1), hbase.2.2.2.1]
    · intro w hw
      have hnw : ‖w‖ < R := by simpa [Metric.mem_ball] using hw
      obtain ⟨r, ⟨φ, hφ⟩, hrw⟩ := exists_lt_of_lt_csSup hS_ne hnw
      have hwr : w ∈ ball (0 : ℂ) r := by simpa [Metric.mem_ball] using hrw
      rw [hφ_max_eq hφ hwr, hφ.2.2.2.2.1 w hwr]
    · have hev : φ_max =ᶠ[𝓝 (0 : ℂ)] C₀.τ :=
        Filter.mem_of_superset (Metric.ball_mem_nhds 0 hbase.1) (hφ_max_eq hbase)
      exact hev.trans hbase.2.2.2.2.2
  by_cases hR1 : R = 1
  · exact ⟨φ_max, hR1 ▸ hφ_max⟩
  · exfalso
    have hR_lt : R < 1 := lt_of_le_of_ne hR_le hR1
    obtain ⟨R', hR'_gt, φ', hφ'⟩ := radial_compact_extend A hR_pos hR_lt hφ_max
    have hR'_le_R : R' ≤ R := le_csSup hS_bdd ⟨φ', hφ'⟩
    linarith

/-! ### 3. Unified Injectivity, Pairwise Disjointness, and Radial-Descent Exhaustion -/

/-- Unified injectivity and pairwise disjointness of maximal unit-disk ring parameterizations
`φ p` (`p ∈ P`) on `ball 0 1`, where `P : Finset X` consists of zeros of `A.rad`. -/
theorem ringParams_inj_disjoint {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [T2Space X]
    (A : RadialDiskAtlas X) {P : Finset X} (hP_zero : ∀ p ∈ P, A.rad p = 0)
    {C₀ : ∀ p : P, RadialDiskChart A.rad p.1}
    {φ : P → ℂ → X}
    (hφ : ∀ p : P, IsRingParam (C₀ p) 1 (φ p)) :
    ∀ (p₁ p₂ : P) (w₁ w₂ : ℂ),
      w₁ ∈ ball (0 : ℂ) 1 → w₂ ∈ ball (0 : ℂ) 1 →
      φ p₁ w₁ = φ p₂ w₂ → p₁ = p₂ ∧ w₁ = w₂ := by
  let E : Set ℝ := {r : ℝ | 0 < r ∧ r ≤ 1 ∧
    ∀ (p₁ p₂ : P) (w₁ w₂ : ℂ), ‖w₁‖ < r → ‖w₂‖ < r → φ p₁ w₁ = φ p₂ w₂ → p₁ = p₂ ∧ w₁ = w₂}
  -- Step 1: `E` is nonempty (centers are distinct in Hausdorff `X`, and `φ p =ᶠ (C₀ p).τ`).
  have hE_ne : E.Nonempty := by
    have hdisj_pair : ∀ (p q : P), p ≠ q →
        ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p.1 ∈ U ∧ q.1 ∈ V ∧ Disjoint U V :=
      fun _ _ hpq ↦ t2_separation (fun h ↦ hpq (Subtype.ext h))
    have hW_all : ∀ p : P, ∃ r_p : ℝ, 0 < r_p ∧ r_p ≤ 1 ∧
        (∀ w ∈ ball (0 : ℂ) r_p, φ p w = (C₀ p).τ w) ∧
        (∀ w ∈ ball (0 : ℂ) r_p, w ∈ ball ((C₀ p).η p.1) (C₀ p).δ) := by
      intro p
      have hηp : (C₀ p).η p.1 = 0 := by
        rw [← norm_eq_zero, (C₀ p).norm_η p.1 (C₀ p).mem_V, hP_zero p.1 p.2]
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hφ p).2.2.2.2.2
      let r_p : ℝ := min (min r₁ (C₀ p).δ) 1
      have hr_p : 0 < r_p := lt_min (lt_min hr₁ (C₀ p).δ_pos) one_pos
      refine ⟨r_p, hr_p, min_le_right _ _, fun w hw ↦ hball₁ ?_, fun w hw ↦ ?_⟩
      · exact Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hw
      · rw [hηp]; exact Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hw
    choose r_p hr_p_pos _ hφ_eq_τ hball_C₀ using hW_all
    have hdisj_r : ∀ (p q : P), p ≠ q → ∃ r_pq : ℝ, 0 < r_pq ∧
        Disjoint (φ p '' ball (0 : ℂ) r_pq) (φ q '' ball (0 : ℂ) r_pq) := by
      intro p q hpq
      obtain ⟨U, V, hUo, hVo, hpU, hqV, hdisj⟩ := hdisj_pair p q hpq
      have hcp : ContinuousAt (φ p) 0 :=
        ((hφ p).2.2.1.mdifferentiableAt (Metric.ball_mem_nhds 0 one_pos)).continuousAt
      have hcq : ContinuousAt (φ q) 0 :=
        ((hφ q).2.2.1.mdifferentiableAt (Metric.ball_mem_nhds 0 one_pos)).continuousAt
      have hnhds : φ p ⁻¹' U ∩ φ q ⁻¹' V ∈ 𝓝 (0 : ℂ) :=
        Filter.inter_mem (hcp.preimage_mem_nhds (hUo.mem_nhds (by rwa [(hφ p).2.2.2.1])))
          (hcq.preimage_mem_nhds (hVo.mem_nhds (by rwa [(hφ q).2.2.2.1])))
      obtain ⟨r_pq, hr_pq, hsub⟩ := Metric.mem_nhds_iff.mp hnhds
      refine ⟨r_pq, hr_pq, Set.disjoint_left.mpr ?_⟩
      rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, h12⟩
      exact Set.disjoint_left.mp hdisj (hsub hw₁).1 (h12 ▸ (hsub hw₂).2)
    have hfin_r : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 ∧ (∀ p : P, r₀ ≤ r_p p) ∧
        (∀ p q : P, p ≠ q → Disjoint (φ p '' ball (0 : ℂ) r₀) (φ q '' ball (0 : ℂ) r₀)) := by
      classical
      let f_pair : P × P → ℝ := fun pq ↦
        if h : pq.1 ≠ pq.2 then Classical.choose (hdisj_r pq.1 pq.2 h) else 1
      have hf_pos : ∀ pq : P × P, 0 < f_pair pq := fun pq ↦ by
        simp only [f_pair]; split_ifs with h
        · exact (Classical.choose_spec (hdisj_r pq.1 pq.2 h)).1
        · exact one_pos
      let s_all : Finset ℝ :=
        ({1} : Finset ℝ) ∪ (Finset.univ.image r_p) ∪ (Finset.univ.image f_pair)
      have hs_ne : s_all.Nonempty := ⟨1, by simp [s_all]⟩
      let r₀ : ℝ := s_all.min' hs_ne
      have hr₀_pos : 0 < r₀ := by
        rw [Finset.lt_min'_iff]
        intro x hx
        simp only [s_all, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
          Finset.mem_univ, true_and] at hx
        rcases hx with (rfl | ⟨p, rfl⟩) | ⟨pq, rfl⟩
        · exact one_pos
        · exact hr_p_pos p
        · exact hf_pos pq
      refine ⟨r₀, hr₀_pos, Finset.min'_le _ 1 (by simp [s_all]), fun p ↦
        Finset.min'_le _ (r_p p) (by simp [s_all]), fun p q hpq ↦ ?_⟩
      have hle : r₀ ≤ Classical.choose (hdisj_r p q hpq) := by
        have hmem : f_pair (p, q) ∈ s_all := by simp [s_all]
        have := Finset.min'_le s_all (f_pair (p, q)) hmem
        simpa [f_pair, hpq] using this
      exact (Classical.choose_spec (hdisj_r p q hpq)).2.mono
        (Set.image_mono (Metric.ball_subset_ball hle))
        (Set.image_mono (Metric.ball_subset_ball hle))
    obtain ⟨r₀, hr₀_pos, hr₀_le, hr₀_rp, hr₀_disj⟩ := hfin_r
    refine ⟨r₀, hr₀_pos, hr₀_le, fun p₁ p₂ w₁ w₂ hw₁ hw₂ heq ↦ ?_⟩
    have hw₁b : w₁ ∈ ball (0 : ℂ) r₀ := by simpa [Metric.mem_ball] using hw₁
    have hw₂b : w₂ ∈ ball (0 : ℂ) r₀ := by simpa [Metric.mem_ball] using hw₂
    have hp12 : p₁ = p₂ := by
      by_contra hne
      exact Set.disjoint_left.mp (hr₀_disj p₁ p₂ hne) ⟨w₁, hw₁b, rfl⟩ ⟨w₂, hw₂b, heq.symm⟩
    subst hp12
    refine ⟨rfl, ?_⟩
    have hw₁' : w₁ ∈ ball (0 : ℂ) (r_p p₁) := Metric.ball_subset_ball (hr₀_rp p₁) hw₁b
    have hw₂' : w₂ ∈ ball (0 : ℂ) (r_p p₁) := Metric.ball_subset_ball (hr₀_rp p₁) hw₂b
    rw [hφ_eq_τ p₁ w₁ hw₁', hφ_eq_τ p₁ w₂ hw₂'] at heq
    have := congrArg (C₀ p₁).η heq
    rwa [(C₀ p₁).rightInvOn (hball_C₀ p₁ w₁ hw₁'), (C₀ p₁).rightInvOn (hball_C₀ p₁ w₂ hw₂')] at this
  have hE_bdd : BddAbove E := ⟨1, fun _ hr ↦ hr.2.1⟩
  let rStar : ℝ := sSup E
  have hrStar_pos : 0 < rStar := by
    obtain ⟨r₀, hr₀⟩ := hE_ne; exact lt_of_lt_of_le hr₀.1 (le_csSup hE_bdd hr₀)
  have hrStar_le : rStar ≤ 1 := csSup_le hE_ne fun _ hr ↦ hr.2.1
  have hrStar_mem : rStar ∈ E := by
    refine ⟨hrStar_pos, hrStar_le, fun p₁ p₂ w₁ w₂ hw₁ hw₂ heq ↦ ?_⟩
    obtain ⟨r, hrE, hmax_lt⟩ := exists_lt_of_lt_csSup hE_ne (max_lt hw₁ hw₂)
    exact hrE.2.2 p₁ p₂ w₁ w₂ (lt_of_le_of_lt (le_max_left _ _) hmax_lt)
      (lt_of_le_of_lt (le_max_right _ _) hmax_lt) heq
  -- Step 2: Show `rStar = 1`.
  have hrStar_eq : rStar = 1 := by
    by_contra hne
    have hrStar_lt : rStar < 1 := lt_of_le_of_ne hrStar_le hne
    have hcoll : ∀ (p₁ p₂ : P) (w₁ w₂ : ℂ), ‖w₁‖ = rStar → ‖w₂‖ = rStar →
        φ p₁ w₁ = φ p₂ w₂ → p₁ = p₂ ∧ w₁ = w₂ := by
      intro p₁ p₂ w₁ w₂ hw₁ hw₂ heq
      have hw₁_ball : w₁ ∈ ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, hw₁] using hrStar_lt
      have hw₂_ball : w₂ ∈ ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, hw₂] using hrStar_lt
      obtain ⟨C⟩ := A.exists_chart (isRingParam_rad_lt_one (hφ p₁) hw₁_ball)
      obtain ⟨δ₁, c₁, hδ₁, _, _, _, hc₁_η, hc₁_τ⟩ :=
        isRingParam_local_chart (hφ p₁) hw₁_ball C C.mem_V
      obtain ⟨δ₂, c₂, hδ₂, _, _, _, hc₂_η, hc₂_τ⟩ :=
        isRingParam_local_chart (hφ p₂) hw₂_ball C (heq ▸ C.mem_V)
      have hcw_eq : c₁ * w₁ = c₂ * w₂ := by
        rw [← hc₁_η w₁ (mem_ball_self hδ₁), ← hc₂_η w₂ (mem_ball_self hδ₂)]
        exact congrArg C.η heq
      let δ : ℝ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      let t : ℝ := max (1 / 2) (1 - δ / (2 * rStar))
      have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      have ht_lt : t < 1 :=
        max_lt (by norm_num) (by linarith [div_pos hδ (by linarith : 0 < 2 * rStar)])
      have h1mt : (1 - t) * rStar < δ := by
        have hle : 1 - t ≤ δ / (2 * rStar) := by
          linarith [le_max_right (1 / 2) (1 - δ / (2 * rStar))]
        have hmul : (1 - t) * rStar ≤ δ / 2 := by
          calc (1 - t) * rStar ≤ (δ / (2 * rStar)) * rStar :=
                mul_le_mul_of_nonneg_right hle hrStar_pos.le
            _ = δ / 2 := by field_simp [hrStar_pos.ne']
        linarith
      have htw₁ : (t : ℂ) * w₁ ∈ ball w₁ δ₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : (t : ℂ) * w₁ - w₁ = -(((1 - t : ℝ) : ℂ) * w₁) := by push_cast; ring
        rw [hsub, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), hw₁]
        exact lt_of_lt_of_le h1mt (min_le_left _ _)
      have htw₂ : (t : ℂ) * w₂ ∈ ball w₂ δ₂ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : (t : ℂ) * w₂ - w₂ = -(((1 - t : ℝ) : ℂ) * w₂) := by push_cast; ring
        rw [hsub, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), hw₂]
        exact lt_of_lt_of_le h1mt (min_le_right _ _)
      have heq_t : φ p₁ ((t : ℂ) * w₁) = φ p₂ ((t : ℂ) * w₂) := by
        rw [hc₁_τ _ htw₁, hc₂_τ _ htw₂]
        congr 1
        calc c₁ * ((t : ℂ) * w₁) = (t : ℂ) * (c₁ * w₁) := by ring
          _ = (t : ℂ) * (c₂ * w₂) := by rw [hcw_eq]
          _ = c₂ * ((t : ℂ) * w₂) := by ring
      have hntw₁ : ‖(t : ℂ) * w₁‖ < rStar := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hw₁]
        exact mul_lt_of_lt_one_left hrStar_pos ht_lt
      have hntw₂ : ‖(t : ℂ) * w₂‖ < rStar := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hw₂]
        exact mul_lt_of_lt_one_left hrStar_pos ht_lt
      obtain ⟨hp12, htw12⟩ := hrStar_mem.2.2 p₁ p₂ _ _ hntw₁ hntw₂ heq_t
      have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      exact ⟨hp12, mul_left_cancel₀ htC htw12⟩
    let mid : ℝ := (rStar + 1) / 2
    have hmid_gt : rStar < mid := by dsimp only [mid]; linarith
    have hmid_lt : mid < 1 := by dsimp only [mid]; linarith
    have hbad : ∀ n : ℕ, ∃ (p₁ p₂ : P) (w₁ w₂ : ℂ),
        ‖w₁‖ < min mid (rStar + 1 / ((n : ℝ) + 1)) ∧ ‖w₂‖ < min mid (rStar + 1 / ((n : ℝ) + 1)) ∧
        φ p₁ w₁ = φ p₂ w₂ ∧ ¬ (p₁ = p₂ ∧ w₁ = w₂) := by
      intro n
      set rn := min mid (rStar + 1 / ((n : ℝ) + 1))
      have hrn_gt : rStar < rn :=
        lt_min hmid_gt (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      have hrn_not : rn ∉ E := fun hmem ↦ not_le.mpr hrn_gt (le_csSup hE_bdd hmem)
      have hrn_pos : 0 < rn := lt_trans hrStar_pos hrn_gt
      have hrn_le : rn ≤ 1 := (min_le_left _ _).trans hmid_lt.le
      change ¬ (0 < rn ∧ rn ≤ 1 ∧ ∀ (p₁ p₂ : P) (w₁ w₂ : ℂ),
        ‖w₁‖ < rn → ‖w₂‖ < rn → φ p₁ w₁ = φ p₂ w₂ → p₁ = p₂ ∧ w₁ = w₂) at hrn_not
      push Not at hrn_not
      obtain ⟨p₁, p₂, w₁, w₂, hw₁, hw₂, heq, hneq⟩ := hrn_not hrn_pos hrn_le
      exact ⟨p₁, p₂, w₁, w₂, hw₁, hw₂, heq, fun h ↦ hneq h.1 h.2⟩
    choose p₁ p₂ w₁ w₂ hw₁ hw₂ heq hneq using hbad
    have hw_cb : ∀ n : ℕ, (w₁ n, w₂ n) ∈ closedBall (0 : ℂ) mid ×ˢ closedBall (0 : ℂ) mid := fun n ↦
      ⟨by simpa [Metric.mem_closedBall] using le_of_lt (lt_of_lt_of_le (hw₁ n) (min_le_left _ _)),
        by simpa [Metric.mem_closedBall] using le_of_lt (lt_of_lt_of_le (hw₂ n) (min_le_left _ _))⟩
    obtain ⟨⟨z₁, z₂⟩, _, m, hm_mono, hm_lim⟩ :=
      ((isCompact_closedBall (0 : ℂ) mid).prod (isCompact_closedBall (0 : ℂ) mid)).tendsto_subseq
        hw_cb
    obtain ⟨⟨q₁, q₂⟩, hq_inf_coe⟩ :=
      Finite.exists_infinite_fiber (fun n : ℕ ↦ (p₁ (m n), p₂ (m n)))
    have hq_inf : ({n : ℕ | (p₁ (m n), p₂ (m n)) = (q₁, q₂)}).Infinite :=
      Set.infinite_coe_iff.mp hq_inf_coe
    have hstep : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ p₁ (m n) = q₁ ∧ p₂ (m n) = q₂ := by
      intro N
      obtain ⟨n, hn_mem, hn_gt⟩ := hq_inf.exists_gt N
      exact ⟨n, hn_gt, Prod.mk.inj hn_mem⟩
    let k : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0))
      fun _ prev ↦ Classical.choose (hstep prev)
    have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun n ↦
      (Classical.choose_spec (hstep (k n))).1
    have hk_eq : ∀ n : ℕ, p₁ (m (k n)) = q₁ ∧ p₂ (m (k n)) = q₂ := by
      intro n; cases n with
      | zero => exact (Classical.choose_spec (hstep 0)).2
      | succ n => exact (Classical.choose_spec (hstep (k n))).2
    have hlim₁ : Tendsto (fun n ↦ w₁ (m (k n))) atTop (𝓝 z₁) :=
      (continuous_fst.continuousAt.tendsto.comp hm_lim).comp hk_mono.tendsto_atTop
    have hlim₂ : Tendsto (fun n ↦ w₂ (m (k n))) atTop (𝓝 z₂) :=
      (continuous_snd.continuousAt.tendsto.comp hm_lim).comp hk_mono.tendsto_atTop
    have hnorm_eq : ∀ n : ℕ, ‖w₁ n‖ = ‖w₂ n‖ := fun n ↦ by
      have hw₁1 : w₁ n ∈ ball (0 : ℂ) 1 := by
        simpa [Metric.mem_ball] using lt_trans (lt_of_lt_of_le (hw₁ n) (min_le_left _ _)) hmid_lt
      have hw₂1 : w₂ n ∈ ball (0 : ℂ) 1 := by
        simpa [Metric.mem_ball] using lt_trans (lt_of_lt_of_le (hw₂ n) (min_le_left _ _)) hmid_lt
      rw [← (hφ (p₁ n)).2.2.2.2.1 _ hw₁1, heq n, (hφ (p₂ n)).2.2.2.2.1 _ hw₂1]
    have hnorm_ge : ∀ n : ℕ, rStar ≤ ‖w₁ n‖ := fun n ↦ by
      by_contra hlt
      push Not at hlt
      exact hneq n (hrStar_mem.2.2 (p₁ n) (p₂ n) (w₁ n) (w₂ n) hlt (hnorm_eq n ▸ hlt) (heq n))
    have hz₁_norm : ‖z₁‖ = rStar := by
      have hln : Tendsto (fun n ↦ ‖w₁ (m (k n))‖) atTop (𝓝 ‖z₁‖) :=
        continuous_norm.continuousAt.tendsto.comp hlim₁
      have hlo : rStar ≤ ‖z₁‖ := ge_of_tendsto hln (Eventually.of_forall fun n ↦ hnorm_ge _)
      have hhi : ‖z₁‖ ≤ rStar := by
        have hrhs : Tendsto (fun n : ℕ ↦ rStar + 1 / ((m (k n) : ℝ) + 1)) atTop (𝓝 rStar) := by
          simpa only [Function.comp_apply, add_zero] using (tendsto_const_nhds (x := rStar)).add
            (tendsto_one_div_add_atTop_nhds_zero_nat.comp
              (hm_mono.comp hk_mono).tendsto_atTop)
        exact le_of_tendsto_of_tendsto hln hrhs (Eventually.of_forall fun n ↦
          le_of_lt (lt_of_lt_of_le (hw₁ _) (min_le_right _ _)))
      exact le_antisymm hhi hlo
    have hz₂_norm : ‖z₂‖ = rStar := by
      have hln1 : Tendsto (fun n ↦ ‖w₁ (m (k n))‖) atTop (𝓝 ‖z₁‖) :=
        continuous_norm.continuousAt.tendsto.comp hlim₁
      have hln2 : Tendsto (fun n ↦ ‖w₂ (m (k n))‖) atTop (𝓝 ‖z₂‖) :=
        continuous_norm.continuousAt.tendsto.comp hlim₂
      have heq_fn : (fun n ↦ ‖w₁ (m (k n))‖) = fun n ↦ ‖w₂ (m (k n))‖ :=
        funext fun n ↦ hnorm_eq _
      rw [heq_fn] at hln1
      rw [← tendsto_nhds_unique hln1 hln2, hz₁_norm]
    have hz₁_ball : z₁ ∈ ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, hz₁_norm] using hrStar_lt
    have hz₂_ball : z₂ ∈ ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, hz₂_norm] using hrStar_lt
    have hφ_lim_eq : φ q₁ z₁ = φ q₂ z₂ := by
      have h1 : Tendsto (fun n ↦ φ q₁ (w₁ (m (k n)))) atTop (𝓝 (φ q₁ z₁)) :=
        ((hφ q₁).2.2.1.mdifferentiableAt (isOpen_ball.mem_nhds hz₁_ball)).continuousAt.tendsto.comp
          hlim₁
      have h2 : Tendsto (fun n ↦ φ q₂ (w₂ (m (k n)))) atTop (𝓝 (φ q₂ z₂)) :=
        ((hφ q₂).2.2.1.mdifferentiableAt (isOpen_ball.mem_nhds hz₂_ball)).continuousAt.tendsto.comp
          hlim₂
      have heq_fn : (fun n ↦ φ q₁ (w₁ (m (k n)))) = fun n ↦ φ q₂ (w₂ (m (k n))) :=
        funext fun n ↦ by
          have ⟨h1n, h2n⟩ := hk_eq n
          rw [← h1n, ← h2n, heq (m (k n))]
      rw [heq_fn] at h1
      exact tendsto_nhds_unique h1 h2
    obtain ⟨hq12, hz12⟩ := hcoll q₁ q₂ z₁ z₂ hz₁_norm hz₂_norm hφ_lim_eq
    subst hq12; subst hz12
    obtain ⟨C⟩ := A.exists_chart (isRingParam_rad_lt_one (hφ q₁) hz₁_ball)
    obtain ⟨δ₁, c, _, _, _, hc1, hc_η, _⟩ := isRingParam_local_chart (hφ q₁) hz₁_ball C C.mem_V
    have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc1; norm_num at hc1
    have hev₁ := hlim₁.eventually (Metric.ball_mem_nhds z₁ ‹0 < δ₁›)
    have hev₂ := hlim₂.eventually (Metric.ball_mem_nhds z₁ ‹0 < δ₁›)
    obtain ⟨n, hn1, hn2⟩ := (hev₁.and hev₂).exists
    have ⟨h1n, h2n⟩ := hk_eq n
    have heqn : φ q₁ (w₁ (m (k n))) = φ q₁ (w₂ (m (k n))) :=
      calc φ q₁ (w₁ (m (k n))) = φ (p₁ (m (k n))) (w₁ (m (k n))) := by rw [h1n]
        _ = φ (p₂ (m (k n))) (w₂ (m (k n))) := heq (m (k n))
        _ = φ q₁ (w₂ (m (k n))) := by rw [h2n]
    have hcw : c * w₁ (m (k n)) = c * w₂ (m (k n)) := by
      rw [← hc_η _ hn1, ← hc_η _ hn2, heqn]
    exact hneq (m (k n)) ⟨h1n.trans h2n.symm, mul_left_cancel₀ hc0 hcw⟩
  intro p₁ p₂ w₁ w₂ hw₁ hw₂ heq
  exact hrStar_mem.2.2 p₁ p₂ w₁ w₂ (by simpa [Metric.mem_ball, hrStar_eq] using hw₁)
    (by simpa [Metric.mem_ball, hrStar_eq] using hw₂) heq

/-- Exhaustion of `A.radialDomain` by the union of the maximal ring domains `⋃ p, φ p '' ball 0 1`,
proved by radial descent from a minimum of `A.rad` on a compact sublevel complement. -/
theorem iUnion_ringDomains_eq_radialDomain {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X]
    (A : RadialDiskAtlas X) (hnonneg : ∀ x : X, 0 ≤ A.rad x)
    {P : Finset X} (hzero_mem : ∀ x : X, A.rad x = 0 → x ∈ P)
    {C₀ : ∀ p : P, RadialDiskChart A.rad p.1}
    {φ : P → ℂ → X}
    (hφ : ∀ p : P, IsRingParam (C₀ p) 1 (φ p)) :
    (⋃ p : P, φ p '' ball (0 : ℂ) 1) = A.radialDomain := by
  let U_all : Set X := ⋃ p : P, φ p '' ball (0 : ℂ) 1
  have hU_open : IsOpen U_all := isOpen_iUnion fun p ↦ isRingParam_isOpen_image A (hφ p)
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨p, rfl⟩, w, hw, rfl⟩
    exact isRingParam_rad_lt_one (hφ p) hw
  · intro y hy
    by_contra hyU
    let r₀ : ℝ := A.rad y
    have hr₀_lt : r₀ < 1 := hy
    let K₀ : Set X := {x : X | A.rad x ≤ r₀} ∩ U_allᶜ
    have hK₀_closed : IsClosed K₀ :=
      (isClosed_le A.continuous_rad continuous_const).inter hU_open.isClosed_compl
    have hK₀_compact : IsCompact K₀ := hK₀_closed.isCompact
    have hK₀_ne : K₀.Nonempty := ⟨y, le_refl r₀, hyU⟩
    obtain ⟨xStar, hxStar_K, hxStar_min⟩ :=
      hK₀_compact.exists_isMinOn hK₀_ne A.continuous_rad.continuousOn
    have hxStar_om : A.rad xStar < 1 := lt_of_le_of_lt hxStar_K.1 hr₀_lt
    have hrad_pos : 0 < A.rad xStar := by
      rcases lt_or_eq_of_le (hnonneg xStar) with hpos | h0_eq
      · exact hpos
      · exfalso
        have hxP : xStar ∈ P := hzero_mem xStar h0_eq.symm
        exact hxStar_K.2 (Set.mem_iUnion.mpr
          ⟨⟨xStar, hxP⟩, 0, mem_ball_self one_pos, (hφ ⟨xStar, hxP⟩).2.2.2.1⟩)
    obtain ⟨C⟩ := A.exists_chart hxStar_om
    have hη_norm : ‖C.η xStar‖ = A.rad xStar := C.norm_η xStar C.mem_V
    let t : ℝ := max (1 / 2) (1 - C.δ / (2 * A.rad xStar))
    have ht_pos : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ht_lt : t < 1 := max_lt (by norm_num)
      (by linarith [div_pos C.δ_pos (by linarith : 0 < 2 * A.rad xStar)])
    have h1mt : (1 - t) * A.rad xStar < C.δ := by
      have hle : 1 - t ≤ C.δ / (2 * A.rad xStar) := by
        linarith [le_max_right (1 / 2) (1 - C.δ / (2 * A.rad xStar))]
      have hmul : (1 - t) * A.rad xStar ≤ C.δ / 2 := by
        calc (1 - t) * A.rad xStar ≤ (C.δ / (2 * A.rad xStar)) * A.rad xStar :=
              mul_le_mul_of_nonneg_right hle hrad_pos.le
          _ = C.δ / 2 := by field_simp [hrad_pos.ne']
      linarith [C.δ_pos]
    have htη_ball : (t : ℂ) * C.η xStar ∈ ball (C.η xStar) C.δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (t : ℂ) * C.η xStar - C.η xStar = -(((1 - t : ℝ) : ℂ) * C.η xStar) := by
        push_cast; ring
      rw [hsub, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), hη_norm]
      exact h1mt
    set x' : X := C.τ ((t : ℂ) * C.η xStar)
    have hx'_V : x' ∈ C.V := C.mapsTo_τ htη_ball
    have hx'_rad : A.rad x' = t * A.rad xStar := by
      rw [← C.norm_η x' hx'_V, C.rightInvOn htη_ball, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le, hη_norm]
    have hx'_lt : A.rad x' < A.rad xStar := by
      rw [hx'_rad]; exact mul_lt_of_lt_one_left hrad_pos ht_lt
    have hx'_U : x' ∈ U_all := by
      by_contra hx'_notU
      have hx'_K : x' ∈ K₀ := ⟨le_trans hx'_lt.le hxStar_K.1, hx'_notU⟩
      exact not_le.mpr hx'_lt (hxStar_min hx'_K)
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hx'_U
    obtain ⟨w', hw', hφw'⟩ := hp
    obtain ⟨δ₁, c, hδ₁, _, _, hc1, hc_η, hc_τ⟩ :=
      isRingParam_local_chart (hφ p) hw' C (hφw'.symm ▸ hx'_V)
    have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc1; norm_num at hc1
    set wStar : ℂ := c⁻¹ * C.η xStar
    have hwStar_ball : wStar ∈ ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_inv, hc1, inv_one, one_mul, hη_norm]
      exact hxStar_om
    let W_seg : Set ℂ := ball (0 : ℂ) 1 ∩ ((fun w : ℂ ↦ c * w) ⁻¹' ball (C.η xStar) C.δ)
    have hW_open : IsOpen W_seg :=
      isOpen_ball.inter (isOpen_ball.preimage (continuous_const.mul continuous_id))
    have hW_ball_eq : ((fun w : ℂ ↦ c * w) ⁻¹' ball (C.η xStar) C.δ) = ball wStar C.δ := by
      ext w
      simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, wStar]
      have hsub : c * w - C.η xStar = c * (w - c⁻¹ * C.η xStar) := by field_simp [hc0]
      rw [hsub, norm_mul, hc1, one_mul]
    have hW_conn : IsPreconnected W_seg := by
      rw [show W_seg = ball (0 : ℂ) 1 ∩ ball wStar C.δ by simp only [W_seg, hW_ball_eq]]
      exact ((convex_ball (0 : ℂ) 1).inter (convex_ball wStar C.δ)).isPreconnected
    have hw'_W : w' ∈ W_seg := by
      refine ⟨hw', ?_⟩
      change c * w' ∈ ball (C.η xStar) C.δ
      rw [← hc_η w' (mem_ball_self hδ₁), hφw', C.rightInvOn htη_ball]
      exact htη_ball
    have hwStar_W : wStar ∈ W_seg := by
      refine ⟨hwStar_ball, ?_⟩
      change c * wStar ∈ ball (C.η xStar) C.δ
      rw [show c * wStar = C.η xStar by simp only [wStar]; field_simp [hc0]]
      exact mem_ball_self C.δ_pos
    have hmd_rhs : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ C.τ (c * w)) W_seg := fun w hw ↦ by
      have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun t : ℂ ↦ c * t) w :=
        (differentiableAt_id.const_mul c).mdifferentiableAt
      have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) C.τ (c * w) :=
        C.mdiff_τ.mdifferentiableAt (isOpen_ball.mem_nhds hw.2)
      exact (h2.comp w h1).mdifferentiableWithinAt
    have hev_w' : φ p =ᶠ[𝓝 w'] fun w : ℂ ↦ C.τ (c * w) :=
      Filter.mem_of_superset (Metric.ball_mem_nhds w' hδ₁) hc_τ
    have hφ_eq_xStar : φ p wStar = xStar := by
      have h1 := mdifferentiableOn_eqOn_of_eventuallyEq_manifold hW_open hW_conn
        ((hφ p).2.2.1.mono inter_subset_left) hmd_rhs hw'_W hev_w' hwStar_W
      dsimp only at h1
      rw [h1, show c * wStar = C.η xStar by simp only [wStar]; field_simp [hc0],
        C.leftInvOn C.mem_V]
    exact hxStar_K.2 (Set.mem_iUnion.mpr ⟨p, wStar, hwStar_ball, hφ_eq_xStar⟩)

/-! ### 4. `SlitDevAtlas` Bridge and Inverse Metric Realization -/

/-- Convert a `SlitDevAtlas.LocalDiskChart` on `OnePoint ℂ` into a generic `RadialDiskChart`. -/
@[expose] def SlitDevAtlas.toRadialDiskChart {g : FourThreePiConeMetric}
    {B : SlitDevAtlas g} {y : OnePoint ℂ} (C : B.LocalDiskChart y) :
    RadialDiskChart B.rad y where
  V := C.V
  δ := C.δ
  η := C.η
  τ := C.τ
  isOpen_V := C.isOpen_V
  mem_V := C.mem_V
  δ_pos := C.δ_pos
  mapsTo_η := C.mapsTo_η
  mapsTo_τ := C.mapsTo_τ
  leftInvOn := C.leftInvOn
  rightInvOn := C.rightInvOn
  mdiff_η := C.mdiff_η
  mdiff_τ := C.mdiff_τ
  norm_η := C.norm_η

/-- Package an all-anti-diagonal normalized `SlitDevAtlas g` as a
`RadialDiskAtlas (OnePoint ℂ)`. -/
@[expose, simps] def SlitDevAtlas.toRadialDiskAtlas {g : FourThreePiConeMetric} (B : SlitDevAtlas g)
    (h0 : B.aInf 0 = 1) (hanti : ∀ i : Fin 4, IsAntiDiagSU2 (B.R i)) :
    RadialDiskAtlas (OnePoint ℂ) where
  rad := B.rad
  continuous_rad := B.continuous_rad h0 hanti
  exists_chart hy :=
    let ⟨C⟩ := B.exists_localDiskChart h0 hanti hy
    ⟨SlitDevAtlas.toRadialDiskChart C⟩

/-- For an all-anti-diagonal normalized `SlitDevAtlas g`, `B.quadDiff` is a unit-residue
four-simple-zero Jenkins–Strebel differential whose cone spherical metric equals `g`. -/
theorem quadDiff_isStrebel_and_metric_eq {g : FourThreePiConeMetric} (B : SlitDevAtlas g)
    (h0 : B.aInf 0 = 1) (hanti : ∀ i : Fin 4, IsAntiDiagSU2 (B.R i)) :
    ∃ hq : IsUnitFourSimpleZeroStrebel B.quadDiff,
      strebelConeMetric ⟨B.quadDiff, hq⟩ = g := by
  have hR_diag : ∀ i : Fin 4, IsDiagOrAntiDiagSU2 (B.R i) := fun i ↦ Or.inr (hanti i)
  obtain ⟨hmero, hnt, hpole_iff, hhol_off, hring, hzero_iff, hP_card, hZ_ncard⟩ :=
    B.quadDiff_profile h0 hanti
  let A : RadialDiskAtlas (OnePoint ℂ) := SlitDevAtlas.toRadialDiskAtlas B h0 hanti
  let P : Finset (OnePoint ℂ) := B.quadDiff.poleFinset
  have hP_zero : ∀ p ∈ P, A.rad p = 0 := fun p hp ↦
    (B.rad_eq_zero_iff hR_diag p).mpr ((hpole_iff p).mp hp)
  have hzero_mem : ∀ x : OnePoint ℂ, A.rad x = 0 → x ∈ P := fun x hx ↦
    (hpole_iff x).mpr ((B.rad_eq_zero_iff hR_diag x).mp hx)
  let C₀ : ∀ p : P, RadialDiskChart A.rad p.1 := fun p ↦
    SlitDevAtlas.toRadialDiskChart
      (Classical.choice (B.exists_localDiskChart h0 hanti
        (B.isPolar_mem_radOmega hR_diag ((hpole_iff p.1).mp p.2))))
  have hφ_ex : ∀ p : P, ∃ φ_p : ℂ → OnePoint ℂ, IsRingParam (C₀ p) 1 φ_p := fun p ↦
    exists_isRingParam_one A (hP_zero p.1 p.2) (C₀ p)
  choose φ hφ using hφ_ex
  have hinj := ringParams_inj_disjoint A hP_zero hφ
  have hunion : (⋃ p : P, φ p '' ball (0 : ℂ) 1) = B.radOmega :=
    iUnion_ringDomains_eq_radialDomain A B.rad_nonneg hzero_mem hφ
  let U : P → Set (OnePoint ℂ) := fun p ↦ φ p '' ball (0 : ℂ) 1
  let ψ : P → OnePoint ℂ → ℂ := fun p x ↦ by
    classical
    exact if h : x ∈ U p then Classical.choose h else 0
  have hψ_maps : ∀ p : P, MapsTo (ψ p) (U p) (ball (0 : ℂ) 1) := fun p x hx ↦ by
    classical simp only [ψ, hx, ↓reduceDIte]; exact (Classical.choose_spec hx).1
  have hright : ∀ p : P, RightInvOn (ψ p) (φ p) (U p) := fun p x hx ↦ by
    classical simp only [ψ, hx, ↓reduceDIte]; exact (Classical.choose_spec hx).2
  have hleft : ∀ p : P, LeftInvOn (ψ p) (φ p) (ball (0 : ℂ) 1) := fun p w hw ↦ by
    have hmem : φ p w ∈ U p := ⟨w, hw, rfl⟩
    exact (hinj p p (ψ p (φ p w)) w (hψ_maps p hmem) hw (hright p hmem)).2
  have hψ_md_and_dens : ∀ p : P, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (ψ p) (U p) ∧
      ∀ z : ℂ, (z : OnePoint ℂ) ∈ U p →
        g.1.density z = roundSphereDensity (ψ p (z : OnePoint ℂ)) *
          ‖deriv (fun u : ℂ ↦ ψ p (u : OnePoint ℂ)) z‖ ^ 2 := by
    intro p
    have hloc : ∀ x ∈ U p, ∃ (C : B.LocalDiskChart x) (c : ℂ),
        ‖c‖ = 1 ∧ ψ p =ᶠ[𝓝 x] fun y ↦ c⁻¹ * C.η y := by
      intro x hx
      obtain ⟨w₀, hw₀, rfl⟩ := hx
      obtain ⟨C⟩ := B.exists_localDiskChart h0 hanti (isRingParam_rad_lt_one (hφ p) hw₀)
      obtain ⟨δ₁, c, hδ₁, hsub, _, hc1, hc_η, hc_τ⟩ :=
        isRingParam_local_chart (hφ p) hw₀ (SlitDevAtlas.toRadialDiskChart C) C.mem_V
      have hc_η' : ∀ w ∈ ball w₀ δ₁, C.η (φ p w) = c * w := hc_η
      have hc_τ' : ∀ w ∈ ball w₀ δ₁, φ p w = C.τ (c * w) := hc_τ
      have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc1; norm_num at hc1
      let W : Set (OnePoint ℂ) := C.V ∩ C.η ⁻¹' ball (c * w₀) δ₁
      have hWo : IsOpen W := C.mdiff_η.continuousOn.isOpen_inter_preimage C.isOpen_V isOpen_ball
      have hxW : φ p w₀ ∈ W := by
        refine ⟨C.mem_V, ?_⟩
        change C.η (φ p w₀) ∈ ball (c * w₀) δ₁
        rw [hc_η' w₀ (mem_ball_self hδ₁)]
        exact mem_ball_self hδ₁
      refine ⟨C, c, hc1, Filter.mem_of_superset (hWo.mem_nhds hxW) fun y hy ↦ ?_⟩
      let w : ℂ := c⁻¹ * C.η y
      have hw_b : w ∈ ball w₀ δ₁ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hdiff : w - w₀ = c⁻¹ * (C.η y - c * w₀) := by simp only [w]; field_simp [hc0]
        rw [hdiff, norm_mul, norm_inv, hc1, inv_one, one_mul]
        simpa [Metric.mem_ball, dist_eq_norm] using hy.2
      have hφw : φ p w = y := by
        rw [hc_τ' w hw_b, show c * w = C.η y by simp only [w]; field_simp [hc0], C.leftInvOn hy.1]
      change ψ p y = c⁻¹ * C.η y
      rw [← hφw, hleft p (hsub hw_b), hφw]
    refine ⟨fun x hx ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨C, c, _, hev⟩ := hloc x hx
      have hmd_mul : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ ↦ c⁻¹ * z) (C.η x) :=
        (differentiableAt_id.const_mul c⁻¹).mdifferentiableAt
      have hmd_rhs : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y : OnePoint ℂ ↦ c⁻¹ * C.η y) x :=
        hmd_mul.comp x (C.mdiff_η.mdifferentiableAt (C.isOpen_V.mem_nhds C.mem_V))
      exact (hmd_rhs.congr_of_eventuallyEq hev).mdifferentiableWithinAt
    · obtain ⟨C, c, hc1, hev⟩ := hloc (z : OnePoint ℂ) hz
      have hη_diff : DifferentiableAt ℂ (fun u : ℂ ↦ C.η (u : OnePoint ℂ)) z :=
        mdifferentiableAt_iff_differentiableAt.mp
          ((C.mdiff_η.mdifferentiableAt (C.isOpen_V.mem_nhds C.mem_V)).comp z
            ((OnePoint.contMDiff_coe (𝕜 := ℂ) z).mdifferentiableAt (by simp)))
      have hev_coe : (fun u : ℂ ↦ ψ p (u : OnePoint ℂ)) =ᶠ[𝓝 z]
          fun u : ℂ ↦ c⁻¹ * C.η (u : OnePoint ℂ) :=
        OnePoint.continuous_coe.continuousAt.eventually hev
      have hself : ψ p (z : OnePoint ℂ) = c⁻¹ * C.η (z : OnePoint ℂ) := hev_coe.self_of_nhds
      rw [hev_coe.deriv_eq, hself, deriv_const_mul c⁻¹ hη_diff, roundSphereDensity_def,
        norm_mul, norm_mul, norm_inv, hc1, inv_one, one_mul, one_mul,
        ← roundSphereDensity_def, C.density_eq z C.mem_V]
  have hst : B.quadDiff.IsStrebelOn P (fun _ ↦ 1) := by
    refine ⟨hmero, hhol_off, fun p hp ↦ (hring p hp).1, fun p hp ↦ (hring p hp).2, U, φ, ψ,
      fun p ↦
        ⟨isRingParam_isOpen_image A (hφ p), 0, mem_ball_self one_pos, (hφ p).2.2.2.1⟩,
      fun p₁ p₂ hne ↦ Set.disjoint_left.mpr ?_,
      by rw [show (⋃ p : P, U p) = B.radOmega from hunion]; exact B.dense_radOmega hR_diag,
      fun p ↦ ⟨fun w hw ↦ ⟨w, hw, rfl⟩, hψ_maps p, hleft p, hright p, (hφ p).2.2.2.1,
        (hφ p).2.2.1, (hψ_md_and_dens p).1, fun w hw ↦ ?_⟩⟩
    · rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, h12⟩
      exact hne (hinj p₁ p₂ w₁ w₂ hw₁ hw₂ h12.symm).1
    · obtain ⟨C_w⟩ := B.exists_localDiskChart h0 hanti (isRingParam_rad_lt_one (hφ p) hw.1)
      simpa using isRingParam_pullback_coeff B.quadDiff
        (-(((1 : ℂ) / (2 * Real.pi)) ^ 2)) (hφ p) hw
        (SlitDevAtlas.toRadialDiskChart C_w) C_w.pullback_quadDiff
  have hq : IsUnitFourSimpleZeroStrebel B.quadDiff := ⟨P, hP_card, hst, hZ_ncard⟩
  refine ⟨hq, ?_⟩
  -- Build the matching `RingAtlas` and prove `strebelConeMetric ⟨B.quadDiff, hq⟩ = g`.
  let D : RingAtlas B.quadDiff P := {
    U := U
    φ := φ
    ψ := ψ
    isOpen_mem := fun p ↦
      ⟨isRingParam_isOpen_image A (hφ p), 0, mem_ball_self one_pos, (hφ p).2.2.2.1⟩
    pairwise_disjoint := fun p₁ p₂ hne ↦ Set.disjoint_left.mpr fun _ ⟨w₁, hw₁, h1⟩ ⟨w₂, hw₂, h2⟩ ↦
      hne (hinj p₁ p₂ w₁ w₂ hw₁ hw₂ (h1.trans h2.symm)).1
    dense_iUnion := by
      rw [show (⋃ p : P, U p) = B.radOmega from hunion]; exact B.dense_radOmega hR_diag
    mapsTo_φ := fun p w hw ↦ ⟨w, hw, rfl⟩
    mapsTo_ψ := hψ_maps
    leftInvOn := hleft
    rightInvOn := hright
    φ_zero := fun p ↦ (hφ p).2.2.2.1
    mdiff_φ := fun p ↦ (hφ p).2.2.1
    mdiff_ψ := fun p ↦ (hψ_md_and_dens p).1
    pullback_coeff := fun p w hw ↦
      let ⟨C_w⟩ := B.exists_localDiskChart h0 hanti (isRingParam_rad_lt_one (hφ p) hw.1)
      isRingParam_pullback_coeff B.quadDiff (-(((1 : ℂ) / (2 * Real.pi)) ^ 2)) (hφ p) hw
        (SlitDevAtlas.toRadialDiskChart C_w) C_w.pullback_quadDiff
  }
  set g₁ := strebelConeMetric ⟨B.quadDiff, hq⟩
  have hdiv_eq : g₁.1.divisor = g.1.divisor := by
    obtain ⟨S, _, hSg⟩ := g.2
    have hZ_eq_S : B.quadDiff.zeroFinset = S := by
      ext x
      rw [QuadraticDifferential.mem_zeroFinset_iff hmero hnt, hzero_iff x]
      have hxS : x ∈ S ↔ x ∈ g.1.divisor.support := by rw [hSg, support_fourThreePiDivisor]
      rw [hxS]
      cases x with
      | infty =>
        simp only [B.infty_notMem, iff_false, not_exists]
        exact fun i h ↦ OnePoint.coe_ne_infty (B.s i) h.symm
      | coe z =>
        rw [B.support_eq]
        simp only [OnePoint.coe_eq_coe]
    rw [strebelConeMetric_divisor ⟨B.quadDiff, hq⟩,
      strebelConeDivisorOf_eq_fourThreePiDivisor hq, hZ_eq_S, hSg]
  apply Subtype.ext
  refine ConeSphericalMetric.ext (funext fun z ↦ ?_) hdiv_eq
  by_cases hz : (z : OnePoint ℂ) ∈ g.1.divisor.support
  · rw [g₁.1.density_eq_zero z (hdiv_eq ▸ hz), g.1.density_eq_zero z hz]
  · have hcont₁ : ContinuousAt g₁.1.density z := by
      have hz₁ : (z : OnePoint ℂ) ∉ g₁.1.divisor.support := hdiv_eq ▸ hz
      have hev : ∀ᶠ w in 𝓝 z, 0 < g₁.1.density w :=
        Filter.Eventually.mono
          ((g₁.1.divisor.support.finite_toSet.isClosed.isOpen_compl.preimage
            OnePoint.continuous_coe).mem_nhds hz₁) fun w hw ↦ g₁.1.density_pos w hw
      exact (Real.continuous_exp.continuousAt.comp
        (g₁.1.smooth_log_density z hz₁).continuousAt).congr (hev.mono fun _ h ↦ Real.exp_log h)
    have hcont : ContinuousAt g.1.density z := by
      have hev : ∀ᶠ w in 𝓝 z, 0 < g.1.density w :=
        Filter.Eventually.mono
          ((g.1.divisor.support.finite_toSet.isClosed.isOpen_compl.preimage
            OnePoint.continuous_coe).mem_nhds hz) fun w hw ↦ g.1.density_pos w hw
      exact (Real.continuous_exp.continuousAt.comp
        (g.1.smooth_log_density z hz).continuousAt).congr (hev.mono fun _ h ↦ Real.exp_log h)
    -- `((↑) : ℂ → OnePoint ℂ) ⁻¹' B.radOmega` is dense in `ℂ`, and the densities agree on it.
    let Ω_C : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' B.radOmega
    have hΩ_dense : Dense Ω_C := by
      rw [dense_iff_inter_open]
      intro V hVo hVne
      let V' : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' V
      have hV'_eq : V' = affineChart.source ∩ affineChart ⁻¹' V := by
        ext x; simp only [V', mem_image, mem_inter_iff, mem_preimage]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨by rw [OnePoint.affineChart_source]; exact OnePoint.coe_ne_infty u,
            by simpa [OnePoint.affineChart_coe] using hu⟩
        · rintro ⟨hxs, hxV⟩
          cases x with
          | infty =>
            rw [OnePoint.affineChart_source] at hxs
            exact absurd rfl hxs
          | coe u => exact ⟨u, by simpa [OnePoint.affineChart_coe] using hxV, rfl⟩
      have hV'o : IsOpen V' := by
        rw [hV'_eq]
        exact affineChart.continuousOn.isOpen_inter_preimage affineChart.open_source hVo
      obtain ⟨x, hxV', hxom⟩ :=
        (B.dense_radOmega hR_diag).inter_open_nonempty V' hV'o (hVne.image _)
      obtain ⟨u, huV, rfl⟩ := hxV'
      exact ⟨u, huV, hxom⟩
    have hmem_cl : z ∈ closure Ω_C := hΩ_dense z
    have hne_bot : (𝓝[Ω_C] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem_cl
    refine tendsto_nhds_unique (hcont₁.tendsto.mono_left (nhdsWithin_le_nhds (s := Ω_C)))
      ((hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ω_C))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hwU : (w : OnePoint ℂ) ∈ ⋃ p : P, U p := hunion.symm ▸ hw
    obtain ⟨p, hwp⟩ := Set.mem_iUnion.mp hwU
    rw [strebelConeMetric_density_eq ⟨B.quadDiff, hq⟩ hst D, strebelDensityOf_of_mem D hwp]
    exact (hψ_md_and_dens p).2 w hwp

end PaperLib.Geometry.StrebelDessinModuli
