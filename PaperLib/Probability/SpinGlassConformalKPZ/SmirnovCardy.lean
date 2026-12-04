module

public import PaperLib.Probability.SpinGlassConformalKPZ.TriangularCrossing

import PaperLib.Probability.SpinGlassConformalKPZ.SmirnovLimit

/-!
# Smirnov's Cardy Formula for Critical Site Percolation on the Triangular Lattice

Geometric, combinatorial, and probabilistic theory of critical site percolation on
`SimpleGraph.triangularLatticeGraph`, culminating in a complete proof under standard Lean axioms
of Smirnov's Cardy
formula in Carleson's equilateral normalization (`smirnov_cardy_formula`), together with its
foundational geometry, base cases, sharpness counterexamples (re-exported via `TriangularCrossing`),
and conformal-invariance corollaries.

## Main declarations

* Equilateral triangle geometry (via `TriangularCrossing`): `equilateralTopVertex`,
  `equilateralTriangle`, `norm_lt_one_of_mem_equilateralTriangle`,
  `isJordanDomain_equilateralTriangle`, `closure_equilateralTriangle`,
  `closure_equilateralTriangle_eq_convexHull`, `equilateralReflection`.
* Eisenstein embedding and Voronoi tiling (via `TriangularCrossing`): `triangularEmbed`,
  `triangularConj`, `triangularVoronoiCell`,
  `triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one`, `iUnion_triangularVoronoiCell`,
  `finite_triangularVoronoiCell_inter_of_isBounded`.
* Crossing events and laws (via `TriangularCrossing`): `triangularOpenRegion`,
  `triangularCrossingEvent`, `triangularCrossingProb`, `isUpperSet_triangularCrossingEvent`,
  `measurableSet_triangularCrossingEvent`, `triangularCrossingProb_mono_prob`,
  `triangularCrossingProb_mono_arcs`, `triangularCrossingProb_scale`, `triangularCrossingProb_conj`.
* Base cases and sharpness (under standard Lean axioms) (via `TriangularCrossing`):
  `triangularCrossingProb_empty_right`, `tendsto_triangularCrossingProb_empty_right`,
  `triangularCrossingProb_coarse_equilateralTriangle`,
  `triangularCrossingProb_zero`, `triangularCrossingProb_one_of_conformal`,
  `not_tendsto_triangularCrossingProb_zero`, `not_tendsto_triangularCrossingProb_one`,
  `not_tendsto_triangularCrossingProb_of_notMem_Icc`.
* Main theorem and corollaries: `criticalTriangularSiteProb`, `smirnov_cardy_formula`,
  `smirnov_cardy_equilateralTriangle`, `smirnov_cardy_midpoint_eq_half`,
  `smirnov_cardy_conformal_invariance`, `smirnov_cardy_complementary`,
  `smirnov_cardy_complementary_sum_one`, `smirnov_cardy_eventually_mem_Ioo`.
-/

@[expose] public section
noncomputable section

open Complex Filter Set Topology

namespace ProbabilityTheory

/-! ### Smirnov's Cardy Formula and Conformal-Invariance Corollaries -/

section SmirnovCardyTheorem

/-- **Smirnov's Cardy Formula (2001)** for critical site percolation ($p_c = 1 / 2$) on
`SimpleGraph.triangularLatticeGraph`: for every Jordan domain $\Omega \subset \mathbb{C}$,
conformal bijection $\varphi : \Omega \to T$ onto `equilateralTriangle` extending continuously
and bijectively to $\overline{\Omega} \to \overline{T}$, and modulus $x \in (0, 1)$, the crossing
probability between $\varphi^{-1}([0, 1])$ and $\varphi^{-1}([(1 - x)\tau, \tau])$ converges to
$x$ as $\delta \to 0^+$. -/
theorem smirnov_cardy_formula
    {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ Ω)
    (hφ_cont : ContinuousOn φ (closure Ω))
    (hφ_bij : Set.BijOn φ Ω equilateralTriangle)
    (hφ_cl : Set.BijOn φ (closure Ω) (closure equilateralTriangle))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun δ : ℝ ↦
      triangularCrossingProb Ω
        (closure Ω ∩ φ ⁻¹' segment ℝ (0 : ℂ) 1)
        (closure Ω ∩ φ ⁻¹' segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex)
          equilateralTopVertex)
        δ criticalTriangularSiteProb)
      (𝓝[>] (0 : ℝ)) (𝓝 x) :=
  smirnov_cardy_formula_proof hΩ hφ_diff hφ_cont hφ_bij hφ_cl hx

/-- Carleson's linear Cardy formula on `equilateralTriangle` itself. -/
theorem smirnov_cardy_equilateralTriangle {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun δ : ℝ ↦
      triangularCrossingProb equilateralTriangle (segment ℝ (0 : ℂ) 1)
        (segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex) equilateralTopVertex)
        δ criticalTriangularSiteProb) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  have h1 := Set.inter_eq_right.mpr segment_zero_one_subset_closure_equilateralTriangle
  have h2 : closure equilateralTriangle ∩
      segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex) equilateralTopVertex =
      segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex) equilateralTopVertex :=
    Set.inter_eq_right.mpr (convex_equilateralTriangle.closure.segment_subset
      (segment_zero_top_subset_closure_equilateralTriangle ⟨x, 1 - x, hx.1.le,
        sub_nonneg.mpr hx.2.le, add_sub_cancel x 1, by simp [real_smul]⟩)
      equilateralTopVertex_mem_closure)
  simpa only [Set.preimage_id, h1, h2] using smirnov_cardy_formula
    isJordanDomain_equilateralTriangle differentiableOn_id continuousOn_id (Set.bijOn_id _)
    (Set.bijOn_id _) hx

/-- At $x = 1 / 2$, the critical crossing probability of any conformal Jordan quadrilateral tends
to $1 / 2$. -/
theorem smirnov_cardy_midpoint_eq_half {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ Ω) (hφ_cont : ContinuousOn φ (closure Ω))
    (hφ_bij : Set.BijOn φ Ω equilateralTriangle)
    (hφ_cl : Set.BijOn φ (closure Ω) (closure equilateralTriangle)) :
    Tendsto (fun δ : ℝ ↦
      triangularCrossingProb Ω (closure Ω ∩ φ ⁻¹' segment ℝ (0 : ℂ) 1)
        (closure Ω ∩ φ ⁻¹' segment ℝ (((1 / 2 : ℝ) : ℂ) * equilateralTopVertex)
          equilateralTopVertex) δ criticalTriangularSiteProb)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 : ℝ) / 2)) := by
  have h := smirnov_cardy_formula hΩ hφ_diff hφ_cont hφ_bij hφ_cl (x := (1 / 2 : ℝ)) (by norm_num)
  rwa [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at h

/-- **Conformal invariance**: two Jordan quadrilaterals of equal modulus $x \in (0, 1)$ have
asymptotically identical critical crossing probabilities. -/
theorem smirnov_cardy_conformal_invariance {Ω₁ Ω₂ : Set ℂ} (hΩ₁ : TauCeti.IsJordanDomain Ω₁)
    (hΩ₂ : TauCeti.IsJordanDomain Ω₂) {φ₁ φ₂ : ℂ → ℂ}
    (hφ₁_diff : DifferentiableOn ℂ φ₁ Ω₁) (hφ₁_cont : ContinuousOn φ₁ (closure Ω₁))
    (hφ₁_bij : Set.BijOn φ₁ Ω₁ equilateralTriangle)
    (hφ₁_cl : Set.BijOn φ₁ (closure Ω₁) (closure equilateralTriangle))
    (hφ₂_diff : DifferentiableOn ℂ φ₂ Ω₂) (hφ₂_cont : ContinuousOn φ₂ (closure Ω₂))
    (hφ₂_bij : Set.BijOn φ₂ Ω₂ equilateralTriangle)
    (hφ₂_cl : Set.BijOn φ₂ (closure Ω₂) (closure equilateralTriangle))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun δ : ℝ ↦
      triangularCrossingProb Ω₁ (closure Ω₁ ∩ φ₁ ⁻¹' segment ℝ (0 : ℂ) 1)
        (closure Ω₁ ∩ φ₁ ⁻¹' segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex)
          equilateralTopVertex) δ criticalTriangularSiteProb -
      triangularCrossingProb Ω₂ (closure Ω₂ ∩ φ₂ ⁻¹' segment ℝ (0 : ℂ) 1)
        (closure Ω₂ ∩ φ₂ ⁻¹' segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex)
          equilateralTopVertex) δ criticalTriangularSiteProb) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa only [sub_self] using
    (smirnov_cardy_formula hΩ₁ hφ₁_diff hφ₁_cont hφ₁_bij hφ₁_cl hx).sub
      (smirnov_cardy_formula hΩ₂ hφ₂_diff hφ₂_cont hφ₂_bij hφ₂_cl hx)

section ConformalQuadCorollaries
variable {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω) {φ : ℂ → ℂ}
  (hφ_diff : DifferentiableOn ℂ φ Ω) (hφ_cont : ContinuousOn φ (closure Ω))
  (hφ_bij : Set.BijOn φ Ω equilateralTriangle)
  (hφ_cl : Set.BijOn φ (closure Ω) (closure equilateralTriangle))
  {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
include hΩ hφ_diff hφ_cont hφ_bij hφ_cl hx

/-- **Complementary crossing duality**: the critical crossing probability between
$\varphi^{-1}([1, \tau])$ and $\varphi^{-1}([0, (1 - x)\tau])$ converges to $1 - x$. -/
theorem smirnov_cardy_complementary :
    Tendsto (fun δ : ℝ ↦
      triangularCrossingProb Ω (closure Ω ∩ φ ⁻¹' segment ℝ (1 : ℂ) equilateralTopVertex)
        (closure Ω ∩ φ ⁻¹' segment ℝ (0 : ℂ) (((1 - x : ℝ) : ℂ) * equilateralTopVertex))
        δ criticalTriangularSiteProb) (𝓝[>] (0 : ℝ)) (𝓝 (1 - x)) := by
  have hbij : ∀ S : Set ℂ, Set.BijOn (starRingEnd ℂ) (starRingEnd ℂ '' S) S := fun _ ↦
    ⟨by rintro _ ⟨w, hw, rfl⟩; simpa using hw, (starRingEnd ℂ).injective.injOn,
      fun w hw ↦ ⟨starRingEnd ℂ w, ⟨w, hw, rfl⟩, by simp⟩⟩
  have hcl' : closure (starRingEnd ℂ '' Ω) = starRingEnd ℂ '' closure Ω :=
    (Complex.conjCLE.toHomeomorph.image_closure Ω).symm
  have hlim := smirnov_cardy_formula (isJordanDomain_conj hΩ)
    (differentiableOn_equilateralReflection_comp_conj hΩ.isOpen hφ_diff)
    (isometry_equilateralReflection.continuous.continuousOn.comp
      (hφ_cont.comp Complex.continuous_conj.continuousOn (hcl'.symm ▸ (hbij _).mapsTo))
      (Set.mapsTo_univ _ _))
    (bijOn_equilateralReflection_equilateralTriangle.comp (hφ_bij.comp (hbij Ω)))
    (bijOn_equilateralReflection_closure_equilateralTriangle.comp
      (hφ_cl.comp (hcl'.symm ▸ hbij _))) ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩
  rw [show (1 - (1 - x) : ℝ) = x by ring,
    conj_preimage_reflection_arc Ω _ _ φ image_equilateralReflection_segment_zero_one,
    conj_preimage_reflection_arc Ω _ _ φ (image_equilateralReflection_segment_mul_top x)] at hlim
  exact hlim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hδ ↦
    triangularCrossingProb_conj hΩ.isBounded _ _ hδ criticalTriangularSiteProb)

/-- **Complementary sum law**: a crossing probability and its complementary dual sum to $1$. -/
theorem smirnov_cardy_complementary_sum_one :
    Tendsto (fun δ : ℝ ↦
      triangularCrossingProb Ω (closure Ω ∩ φ ⁻¹' segment ℝ (0 : ℂ) 1)
        (closure Ω ∩ φ ⁻¹' segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex)
          equilateralTopVertex) δ criticalTriangularSiteProb +
      triangularCrossingProb Ω (closure Ω ∩ φ ⁻¹' segment ℝ (1 : ℂ) equilateralTopVertex)
        (closure Ω ∩ φ ⁻¹' segment ℝ (0 : ℂ) (((1 - x : ℝ) : ℂ) * equilateralTopVertex))
        δ criticalTriangularSiteProb) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  simpa only [add_sub_cancel] using
    (smirnov_cardy_formula hΩ hφ_diff hφ_cont hφ_bij hφ_cl hx).add
      (smirnov_cardy_complementary hΩ hφ_diff hφ_cont hφ_bij hφ_cl hx)

/-- **Small-mesh non-degeneracy**: for $x \in (0, 1)$, the critical crossing probability lies in
$(0, 1)$ for all sufficiently small $\delta > 0$. -/
theorem smirnov_cardy_eventually_mem_Ioo :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      triangularCrossingProb Ω (closure Ω ∩ φ ⁻¹' segment ℝ (0 : ℂ) 1)
        (closure Ω ∩ φ ⁻¹' segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex)
          equilateralTopVertex) δ criticalTriangularSiteProb ∈ Set.Ioo (0 : ℝ) 1 :=
  (smirnov_cardy_formula hΩ hφ_diff hφ_cont hφ_bij hφ_cl hx).eventually (isOpen_Ioo.mem_nhds hx)

end ConformalQuadCorollaries

end SmirnovCardyTheorem

end ProbabilityTheory
