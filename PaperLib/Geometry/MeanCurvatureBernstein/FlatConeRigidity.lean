module

public import PaperLib.Geometry.MeanCurvatureBernstein.ConeSimonsCalculus
import PaperLib.Geometry.MeanCurvatureBernstein.CylinderCalibration
import PaperLib.Geometry.MeanCurvatureBernstein.CylinderSlicing
import PaperLib.Geometry.MeanCurvatureBernstein.GraphJacobiOperator
import PaperLib.Geometry.MeanCurvatureBernstein.MinimizerCones
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Flat-Component Rigidity and Dimension-Reduction Cone Smoothness

This module establishes the core rigidity and smoothness building blocks used in Federer's
dimension reduction and De Giorgi's `n = 7` jump:

1. **Flat-component rigidity (`m ≥ 2`)** (`IsSmoothMinimalCone.ae_eq_halfSpace_of_flat_component`):
   if a smooth minimal cone `C ⊂ ℝ^{m+1}` (`m ≥ 2`) has `smoothSecondFFNormSq C = 0` on one
   connected component of `perimeterSupport ⊤ C \ {0}`, then that component is a punctured
   hyperplane `H \ {0}`, the elementary barrier `g(z) = ⟪z, ν₀⟫ - m₁ ‖z‖` rules out any further
   components via `graphLaplacian_inner_graphImmersion` and `graphLaplacian_norm_graphImmersion`,
   and `C` agrees a.e. with a half-space `{z | ⟪z, ν⟫ < 0}`.
2. **Base-case cone classification (`m = 0`)** (`cone_ae_eq_halfSpace_fin_one`): every nontrivial
   dilation-invariant measurable set in `ℝ¹` with `0 ∈ perimeterSupport ⊤ C` is a.e. a half-line.
3. **Cylinder splitting and cone smoothness (`m ≥ 1`)** (`exists_cylinder_tangentCone_of_cone` and
   `isSmoothMinimalCone_of_lower_dim_cone_rigidity`): any tangent cone at a nonzero boundary point
   of a minimizing cone splits off the radial line, so half-space rigidity of minimizing cones in
   `ℝᵐ` implies `IsSmoothMinimalCone` for every minimizing cone in `ℝ^{m+1}`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace symmDiff

namespace TauCeti

open PaperLib.Geometry.MeanCurvatureBernstein

section PerimeterSupportHelpers

variable {m : ℕ}

/-- The perimeter support `perimeterSupport ⊤ s` is closed in `ℝ^{m+1}`. -/
lemma isClosed_perimeterSupport_top (s : Set (EuclideanSpace ℝ (Fin (m + 1)))) :
    IsClosed (perimeterSupport (⊤ : Opens _) s) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [mem_compl_iff, mem_perimeterSupport_iff, Opens.coe_top, mem_univ, true_and,
    not_forall, not_and] at hx
  obtain ⟨r, hr, hzero⟩ := hx
  refine mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hr)) fun y hy ↦ ?_
  have hδ : 0 < r - dist y x := sub_pos.mpr (mem_ball.mp hy)
  intro hys
  obtain ⟨hpos1, hpos2⟩ := hys.2 (r - dist y x) hδ
  have hsub : ball y (r - dist y x) ⊆ ball x r :=
    ball_subset_ball' (by linarith [dist_comm y x])
  by_cases h1 : 0 < volume (s ∩ ball x r)
  · exact (hzero h1) (hpos2.trans_le (measure_mono (sdiff_subset_sdiff_left hsub)))
  · exact h1 (hpos1.trans_le (measure_mono (inter_subset_inter_right _ hsub)))

/-- If `perimeterSupport ⊤ C` is nonempty and contained in a hyperplane `{z | ⟪z, ν₀⟫ = 0}` with
`‖ν₀‖ = 1`, then `C` agrees a.e. with one of the two open half-spaces bounded by that hyperplane. -/
theorem ae_eq_halfSpace_of_perimeterSupport_subset_hyperplane
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {z₀ ν₀ : EuclideanSpace ℝ (Fin (m + 1))} (hz₀ : z₀ ∈ perimeterSupport (⊤ : Opens _) C)
    (hν₀ : ‖ν₀‖ = 1) (hsub : perimeterSupport (⊤ : Opens _) C ⊆ {z | ⟪z, ν₀⟫ = 0}) :
    ∃ ν : EuclideanSpace ℝ (Fin (m + 1)), ‖ν‖ = 1 ∧
      C =ᵐ[volume] {z : EuclideanSpace ℝ (Fin (m + 1)) | ⟪z, ν⟫ < 0} := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let H : Set E := {z | ⟪z, ν₀⟫ = 0}
  let Hp : Opens E :=
    ⟨{z | 0 < ⟪z, ν₀⟫}, isOpen_lt continuous_const (continuous_id.inner continuous_const)⟩
  let Hm : Opens E :=
    ⟨{z | ⟪z, ν₀⟫ < 0}, isOpen_lt (continuous_id.inner continuous_const) continuous_const⟩
  have hH_vol : volume H = 0 := by
    let S : Submodule ℝ E := (ℝ ∙ ν₀)ᗮ
    have hHS : H = (S : Set E) := by
      ext z
      simp only [H, S, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
        real_inner_comm]
      rfl
    have hS_ne : S ≠ ⊤ := by
      intro htop
      have hmem : ν₀ ∈ S := htop ▸ Submodule.mem_top
      have h0 : ⟪ν₀, ν₀⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hmem
      rw [real_inner_self_eq_norm_sq, hν₀] at h0
      norm_num at h0
    rw [hHS]
    exact Measure.addHaar_submodule volume S hS_ne
  have hHp_conn : IsConnected (Hp : Set E) := by
    refine ⟨⟨ν₀, by change 0 < ⟪ν₀, ν₀⟫; rw [real_inner_self_eq_norm_sq, hν₀]; norm_num⟩, ?_⟩
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
    change 0 < ⟪a • x + b • y, ν₀⟫
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hx' : 0 < ⟪x, ν₀⟫ := hx
    have hy' : 0 < ⟪y, ν₀⟫ := hy
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp [hy']
    · nlinarith
  have hHm_conn : IsConnected (Hm : Set E) := by
    refine ⟨⟨-ν₀, by
      change ⟪-ν₀, ν₀⟫ < 0
      rw [inner_neg_left, real_inner_self_eq_norm_sq, hν₀]; norm_num⟩, ?_⟩
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
    change ⟪a • x + b • y, ν₀⟫ < 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hx' : ⟪x, ν₀⟫ < 0 := hx
    have hy' : ⟪y, ν₀⟫ < 0 := hy
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp [hy']
    · nlinarith
  have hHp_disj : Disjoint (Hp : Set E) (perimeterSupport (⊤ : Opens E) C) :=
    Set.disjoint_left.mpr fun z hzp hzs ↦ (ne_of_gt (show 0 < ⟪z, ν₀⟫ from hzp)) (hsub hzs)
  have hHm_disj : Disjoint (Hm : Set E) (perimeterSupport (⊤ : Opens E) C) :=
    Set.disjoint_left.mpr fun z hzm hzs ↦ (ne_of_lt (show ⟪z, ν₀⟫ < 0 from hzm)) (hsub hzs)
  have hcase_p := empty_or_full_of_isConnected_disjoint_perimeterSupport hHp_conn hHp_disj
  have hcase_m := empty_or_full_of_isConnected_disjoint_perimeterSupport hHm_conn hHm_disj
  rcases hcase_p with hp0 | hp1 <;> rcases hcase_m with hm0 | hm1
  · exfalso
    have hC0 : volume C = 0 := by
      have hsubC : C ⊆ (C ∩ (Hp : Set E)) ∪ (C ∩ (Hm : Set E)) ∪ H := fun z hz ↦ by
        rcases lt_trichotomy ⟪z, ν₀⟫ 0 with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨hz, hlt⟩)
        · exact Or.inr heq
        · exact Or.inl (Or.inl ⟨hz, hgt⟩)
      exact measure_mono_null hsubC
        (measure_union_null (measure_union_null hp0 hm0) hH_vol)
    have hpos := (hz₀.2 1 one_pos).1
    exact (measure_mono_null inter_subset_left hC0) ▸ hpos.ne' |> fun h ↦ h rfl
  · refine ⟨ν₀, hν₀, ?_⟩
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun z ⟨hzC, hzn⟩ ↦ ?_) (measure_union_null hp0 hH_vol), hm1⟩
    rcases lt_trichotomy ⟪z, ν₀⟫ 0 with hlt | heq | hgt
    · exact (hzn hlt).elim
    · exact Or.inr heq
    · exact Or.inl ⟨hzC, hgt⟩
  · refine ⟨-ν₀, by rw [norm_neg, hν₀], ?_⟩
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun z ⟨hzC, hzn⟩ ↦ ?_) (measure_union_null hm0 hH_vol), ?_⟩
    · rcases lt_trichotomy ⟪z, ν₀⟫ 0 with hlt | heq | hgt
      · exact Or.inl ⟨hzC, hlt⟩
      · exact Or.inr heq
      · exact (hzn (by change ⟪z, -ν₀⟫ < 0; rw [inner_neg_right]; linarith)).elim
    · refine measure_mono_null (fun z ⟨hzpos, hzn⟩ ↦ ?_) hp1
      refine ⟨?_, hzn⟩
      change ⟪z, -ν₀⟫ < 0 at hzpos
      change 0 < ⟪z, ν₀⟫
      rw [inner_neg_right] at hzpos
      linarith
  · exfalso
    have hC1 : volume Cᶜ = 0 := by
      have hsubC : Cᶜ ⊆ ((Hp : Set E) \ C) ∪ ((Hm : Set E) \ C) ∪ H := fun z hz ↦ by
        rcases lt_trichotomy ⟪z, ν₀⟫ 0 with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨hlt, hz⟩)
        · exact Or.inr heq
        · exact Or.inl (Or.inl ⟨hgt, hz⟩)
      exact measure_mono_null hsubC
        (measure_union_null (measure_union_null hp1 hm1) hH_vol)
    have hpos := (hz₀.2 1 one_pos).2
    have hsubB : ball z₀ 1 \ C ⊆ Cᶜ := fun _ hx ↦ hx.2
    exact (measure_mono_null hsubB hC1) ▸ hpos.ne' |> fun h ↦ h rfl

end PerimeterSupportHelpers

/-! ### Section 1: Flat-Component Rigidity for Smooth Minimal Cones (`m ≥ 2`) -/

section FlatComponentRigidity

variable {m : ℕ}

/-- Second-derivative test for the minimal-graph Laplacian: at a local minimum `x` of a `C²`
function `f`, `0 ≤ graphLaplacian u f x` whenever `graphMeanCurvature u x = 0`. -/
private lemma graphLaplacian_nonneg_of_isLocalMin {u f : EuclideanSpace ℝ (Fin m) → ℝ}
    {x : EuclideanSpace ℝ (Fin m)} (hu : ContDiffAt ℝ 2 u x) (hf : ContDiffAt ℝ 2 f x)
    (hH : graphMeanCurvature u x = 0) (hmin : IsLocalMin f x) :
    0 ≤ graphLaplacian u f x := by
  rw [graphLaplacian_eq_sum_of_minimal hu hf hH]
  let R := sqrtInvGraphMetricMatrix (∇ u x)
  have hR_symm : R.IsSymm := sqrtInvGraphMetricMatrix_isSymm (∇ u x)
  have hR_mul : R * R = invGraphMetricMatrix (∇ u x) := sqrtInvGraphMetricMatrix_mul_self (∇ u x)
  have hsum_eq : (∑ i : Fin m, ∑ j : Fin m,
        invGraphMetricMatrix (∇ u x) i j * graphHessianMatrix f x i j) =
      ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, R k i * R k j * graphHessianMatrix f x i j := by
    have hterm (i j : Fin m) : invGraphMetricMatrix (∇ u x) i j = ∑ k : Fin m, R k i * R k j := by
      rw [← hR_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsym : R i k = R k i := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hR_symm k) i
      rw [hsym]
    calc (∑ i : Fin m, ∑ j : Fin m, invGraphMetricMatrix (∇ u x) i j * graphHessianMatrix f x i j)
        = ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, R k i * R k j * graphHessianMatrix f x i j := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hterm i j, Finset.sum_mul]
      _ = ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, R k i * R k j * graphHessianMatrix f x i j := by
          have hinner (i : Fin m) :
              ∑ j : Fin m, ∑ k : Fin m, R k i * R k j * graphHessianMatrix f x i j =
              ∑ k : Fin m, ∑ j : Fin m, R k i * R k j * graphHessianMatrix f x i j :=
            Finset.sum_comm
          simp_rw [hinner]
          rw [Finset.sum_comm]
  rw [hsum_eq]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  let v : EuclideanSpace ℝ (Fin m) := ∑ i : Fin m, R k i • EuclideanSpace.single i 1
  have hquad : ∑ i : Fin m, ∑ j : Fin m, R k i * R k j * graphHessianMatrix f x i j =
      fderiv ℝ (fderiv ℝ f) x v v := by
    simp only [v, map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul,
      graphHessianMatrix_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad]
  let γ : ℝ → ℝ := fun t ↦ f (x + t • v)
  have hline_cd : ContDiff ℝ 2 (fun t : ℝ ↦ x + t • v) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hline_hd (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  obtain ⟨U, hU_nhds, hfU⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨V, hVU, hV_open, hxV⟩ := _root_.mem_nhds_iff.mp hU_nhds
  have hfV : ContDiffOn ℝ 2 f V := hfU.mono hVU
  have hpre_nhds : (fun t : ℝ ↦ x + t • v) ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
    (hV_open.preimage hline_cd.continuous).mem_nhds (by simpa using hxV)
  have hγ_min : IsLocalMin γ 0 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := hline_cd.continuous.continuousAt
    have hmin' : ∀ᶠ y in 𝓝 (x + (0 : ℝ) • v), f (x + (0 : ℝ) • v) ≤ f y := by
      simp only [zero_smul, add_zero]
      exact hmin
    exact hcont.eventually hmin'
  have hdγ0 : deriv γ 0 = 0 := hγ_min.deriv_eq_zero
  have hdγ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt γ (fderiv ℝ f (x + t • v) v) t := by
    filter_upwards [hpre_nhds] with t ht
    have hdiff : DifferentiableAt ℝ f (x + t • v) :=
      (hfV.contDiffAt (hV_open.mem_nhds ht)).differentiableAt (by norm_num)
    exact hdiff.hasFDerivAt.comp_hasDerivAt t (hline_hd t)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hd2γ : HasDerivAt (deriv γ) (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (x + t • v) v)
        (fderiv ℝ (fderiv ℝ f) x v v) 0 := by
      have hfd0 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) (x + (0 : ℝ) • v) := by
        simpa using hfd_diff.hasFDerivAt
      have hcomp := hfd0.comp_hasDerivAt 0 (hline_hd 0)
      simpa using hcomp.clm_apply (hasDerivAt_const (0 : ℝ) v)
    exact h1.congr_of_eventuallyEq (hdγ_ev.mono fun _ ht ↦ ht.deriv)
  by_contra hlt
  push Not at hlt
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * deriv γ t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ f) x v v)) := by
    have hslope := hd2γ.tendsto_slope_zero_right
    simpa [smul_eq_mul, hdγ0, sub_zero] using hslope
  have hneg_ev : ∀ᶠ t in 𝓝[>] 0, deriv γ t < 0 := by
    filter_upwards [htend.eventually (gt_mem_nhds hlt), self_mem_nhdsWithin] with t ht ht0
    have hpos : (0 : ℝ) < t := ht0
    nlinarith [inv_pos.mpr hpos]
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhdsWithin_iff.mp hneg_ev
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.mem_nhds_iff.mp (hγ_min.and hdγ_ev)
  let δ : ℝ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := half_pos (lt_min hδ₁ hδ₂)
  have hIcc_diff : ∀ s ∈ Icc (0 : ℝ) δ, HasDerivAt γ (deriv γ s) s := fun s hs ↦ by
    have hdist : s ∈ ball (0 : ℝ) δ₂ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact hs.2.trans_lt (lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _))
    have hhd := (hsub₂ hdist).2
    rwa [hhd.deriv]
  have hcont_Icc : ContinuousOn γ (Icc 0 δ) := fun s hs ↦
    (hIcc_diff s hs).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope γ (deriv γ) hδ hcont_Icc
    (fun s hs ↦ hIcc_diff s (Ioo_subset_Icc_self hs))
  have hc_neg : deriv γ c < 0 := by
    apply hsub₁
    refine ⟨?_, hc.1⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact hc.2.trans (lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _))
  have hγ_ge : γ 0 ≤ γ δ := (hsub₂ (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _))).1
  have hslope_nn : 0 ≤ (γ δ - γ 0) / (δ - 0) := div_nonneg (sub_nonneg.mpr hγ_ge) (by linarith)
  linarith

/-- On a sub-ball of a `SmoothMinimalChart` where `smoothSecondFFNormSq C` vanishes, `c.fn` is
affine, `outerNormal` is constant, and `c.map` maps the ball into the tangent hyperplane through
`0`. -/
private lemma SmoothMinimalChart.flat_subball_props
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hC : IsSmoothMinimalCone C)
    (c : SmoothMinimalChart C) {y₀ : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    (hball : ball y₀ r ⊆ ball 0 c.radius) (hz0 : c.map y₀ ≠ 0)
    (hflat : ∀ y ∈ ball y₀ r, smoothSecondFFNormSq C (c.map y) = 0) :
    let ν := outerNormal volume (⊤ : Opens _) C (c.map y₀)
    ‖ν‖ = 1 ∧
    (∀ y ∈ ball y₀ r, outerNormal volume (⊤ : Opens _) C (c.map y) = ν) ∧
    (∀ y ∈ ball y₀ r, ⟪c.map y, ν⟫ = 0) := by
  intro ν
  have hy₀_rad : y₀ ∈ ball 0 c.radius := hball (mem_ball_self hr)
  have hred₀ := c.mem_reducedBoundary_and_outerNormal hC.isMinimizer.1 hy₀_rad
  have hν_eq : ν = c.rot (graphUpwardNormal c.fn y₀) := hred₀.2
  have hν_norm : ‖ν‖ = 1 := by
    rw [hν_eq, c.rot.norm_map, norm_graphUpwardNormal_eq_one]
  have hfderiv2_zero : ∀ y ∈ ball y₀ r, fderiv ℝ (fderiv ℝ c.fn) y = 0 := fun y hy ↦ by
    have hyR : y ∈ ball 0 c.radius := hball hy
    have hsc := smoothSecondFFNormSq_chart_map hC.isMinimizer.1 c hyR
    rw [hflat y hy] at hsc
    have hsq0 : graphSecondFFNormSq c.fn y = 0 :=
      (mul_eq_zero.mp hsc.symm).resolve_left (pow_ne_zero 2 (inv_ne_zero c.scale_pos.ne'))
    exact (graphSecondFFNormSq_eq_zero_iff
      ((c.contDiff.contDiffAt (isOpen_ball.mem_nhds hyR)).of_le (by norm_num))).mp hsq0
  have hfd_const : ∀ y ∈ ball y₀ r, fderiv ℝ c.fn y = fderiv ℝ c.fn y₀ := by
    intro y hy
    refine (convex_ball y₀ r).is_const_of_fderivWithin_eq_zero
      (fun w hw ↦ (((c.contDiff.contDiffAt (isOpen_ball.mem_nhds (hball hw))).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 4)).differentiableAt
        one_ne_zero).differentiableWithinAt)
      (fun w hw ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hw]
        exact hfderiv2_zero w hw)
      hy (mem_ball_self hr)
  have hgrad_const : ∀ y ∈ ball y₀ r, ∇ c.fn y = ∇ c.fn y₀ := fun y hy ↦ by
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ c.fn y) =
      (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ c.fn y₀)
    rw [hfd_const y hy]
  have hfn_aff : ∀ y ∈ ball y₀ r, c.fn y = c.fn y₀ + fderiv ℝ c.fn y₀ (y - y₀) := by
    let g : EuclideanSpace ℝ (Fin m) → ℝ := fun y ↦ c.fn y - fderiv ℝ c.fn y₀ (y - y₀)
    have hg_fd (w : EuclideanSpace ℝ (Fin m)) (hw : w ∈ ball y₀ r) :
        HasFDerivAt g (0 : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) w := by
      have h1 : HasFDerivAt c.fn (fderiv ℝ c.fn w) w :=
        ((c.contDiff.contDiffAt (isOpen_ball.mem_nhds (hball hw))).differentiableAt
          (by norm_num)).hasFDerivAt
      have h2 : HasFDerivAt (fun z ↦ fderiv ℝ c.fn y₀ (z - y₀)) (fderiv ℝ c.fn y₀) w := by
        have hcomp := (fderiv ℝ c.fn y₀).hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const y₀)
        simpa [Function.comp_def] using hcomp
      simpa [g, hfd_const w hw] using h1.fun_sub h2
    have hg_const : ∀ y ∈ ball y₀ r, g y = g y₀ := fun y hy ↦
      (convex_ball y₀ r).is_const_of_fderivWithin_eq_zero
        (fun w hw ↦ (hg_fd w hw).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ by rw [fderivWithin_of_isOpen isOpen_ball hw, (hg_fd w hw).fderiv])
        hy (mem_ball_self hr)
    intro y hy
    have := hg_const y hy
    simp only [g, sub_self, map_zero, sub_zero] at this
    linarith
  have hnorm_const : ∀ y ∈ ball y₀ r, outerNormal volume (⊤ : Opens _) C (c.map y) = ν := by
    intro y hy
    rw [(c.mem_reducedBoundary_and_outerNormal hC.isMinimizer.1 (hball hy)).2, hν_eq]
    congr 1
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [graphUpwardNormal_last, graphAreaElement_apply, hgrad_const y hy]
    · simp only [graphUpwardNormal_castSucc, graphAreaElement_apply, hgrad_const y hy]
  have hz₀_inner : ⟪c.map y₀, ν⟫ = 0 :=
    hC.inner_self_outerNormal_eq_zero (reducedBoundary_subset_perimeterSupport hred₀.1) hz0
  refine ⟨hν_norm, hnorm_const, fun y hy ↦ ?_⟩
  have hdiff : c.map y - c.map y₀ =
      c.scale • c.rot (graphImmersion c.fn y - graphImmersion c.fn y₀) := by
    simp only [SmoothMinimalChart.map_eq, add_sub_add_left_eq_sub, ← smul_sub, ← map_sub]
  have hperp : ⟪c.map y - c.map y₀, ν⟫ = 0 := by
    rw [hdiff, hν_eq, real_inner_smul_left, c.rot.inner_map_map]
    have hgi_inner : ⟪graphImmersion c.fn y - graphImmersion c.fn y₀,
        graphUpwardNormal c.fn y₀⟫ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
      have hlast : (graphImmersion c.fn y - graphImmersion c.fn y₀) (Fin.last m) =
          c.fn y - c.fn y₀ := by simp [graphImmersion_last]
      have hcast (i : Fin m) : (graphImmersion c.fn y - graphImmersion c.fn y₀) i.castSucc =
          (y - y₀) i := by simp [graphImmersion_castSucc]
      simp only [hlast, hcast, graphUpwardNormal_last, graphUpwardNormal_castSucc,
        RCLike.inner_apply, conj_trivial]
      have hlin : ∑ i : Fin m, (-(graphAreaElement c.fn y₀)⁻¹ * (∇ c.fn y₀) i) * (y - y₀) i =
          -(graphAreaElement c.fn y₀)⁻¹ * ⟪∇ c.fn y₀, y - y₀⟫ := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by
          simp only [RCLike.inner_apply, conj_trivial]; ring
      have hgrad_fd : ⟪∇ c.fn y₀, y - y₀⟫ = fderiv ℝ c.fn y₀ (y - y₀) := by
        change ⟪(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ c.fn y₀), y - y₀⟫ = _
        rw [InnerProductSpace.toDual_symm_apply]
      rw [hlin, hgrad_fd, hfn_aff y hy]
      ring
    rw [hgi_inner, mul_zero]
  rw [inner_sub_left, hz₀_inner, sub_zero] at hperp
  exact hperp

/-- Translating a point `y₁ ∈ ball 0 r` by `pH` keeps `w - pH ∈ ball 0 r` on a neighborhood of
`y₁ + pH`. -/
private lemma eventually_sub_mem_ball {y₁ pH : EuclideanSpace ℝ (Fin m)} {r : ℝ}
    (hy₁ : y₁ ∈ ball 0 r) :
    ∀ᶠ w in 𝓝 (y₁ + pH), w - pH ∈ ball 0 r := by
  have hδ : 0 < r - ‖y₁‖ := sub_pos.mpr (mem_ball_zero_iff.mp hy₁)
  filter_upwards [Metric.ball_mem_nhds (y₁ + pH) hδ] with w hw
  rw [mem_ball_zero_iff]
  rw [mem_ball, dist_eq_norm] at hw
  have htr : w - pH = (w - (y₁ + pH)) + y₁ := by abel
  calc ‖w - pH‖ = ‖(w - (y₁ + pH)) + y₁‖ := by rw [htr]
    _ ≤ ‖w - (y₁ + pH)‖ + ‖y₁‖ := norm_add_le _ _
    _ < r := by linarith

/-- Translating the domain and adding a constant to a `SmoothMinimalChart` height function
preserves `C²` regularity and zero mean curvature at `y₁ + pH`. -/
private lemma translated_chart_minimal_at {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (c : SmoothMinimalChart C) {y₁ pH : EuclideanSpace ℝ (Fin m)} {pv : ℝ}
    (hy₁ : y₁ ∈ ball 0 c.radius) :
    ContDiffAt ℝ 2 (fun w ↦ c.fn (w - pH) + pv) (y₁ + pH) ∧
      graphMeanCurvature (fun w ↦ c.fn (w - pH) + pv) (y₁ + pH) = 0 := by
  let ut : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦ c.fn (w - pH) + pv
  have hw₁_sub : y₁ + pH - pH = y₁ := add_sub_cancel_right y₁ pH
  have hc2 : ContDiffOn ℝ 2 c.fn (ball 0 c.radius) := c.contDiff.of_le (by norm_num)
  have hut_cd : ContDiffAt ℝ 2 ut (y₁ + pH) := by
    have h1 : ContDiffAt ℝ 2 c.fn (y₁ + pH - pH) := by
      rw [hw₁_sub]; exact hc2.contDiffAt (isOpen_ball.mem_nhds hy₁)
    exact (h1.comp (y₁ + pH) (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const
  refine ⟨hut_cd, ?_⟩
  have hgrad_ut : ∀ᶠ w in 𝓝 (y₁ + pH), ∇ ut w = ∇ c.fn (w - pH) := by
    filter_upwards [eventually_sub_mem_ball hy₁] with w hw
    have hdiff : DifferentiableAt ℝ c.fn (w - pH) :=
      (hc2.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num)
    have hfd : HasFDerivAt ut (fderiv ℝ c.fn (w - pH)) w := by
      have h1 := hdiff.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const pH)
      simpa only [ut, Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h1.add_const pv
    change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ ut w) =
      (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ c.fn (w - pH))
    rw [hfd.fderiv]
  rw [graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement hut_cd, ← c.minimal y₁ hy₁,
    graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement
      (hc2.contDiffAt (isOpen_ball.mem_nhds hy₁))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev_i : (fun w ↦ (∇ ut w) i / graphAreaElement ut w) =ᶠ[𝓝 (y₁ + pH)]
      fun w ↦ (∇ c.fn (w - pH)) i / graphAreaElement c.fn (w - pH) :=
    hgrad_ut.mono fun w hw ↦ by simp [graphAreaElement_apply, hw]
  rw [hev_i.fderiv_eq]
  have hdiff_i : DifferentiableAt ℝ (fun y ↦ (∇ c.fn y) i / graphAreaElement c.fn y)
      (y₁ + pH - pH) := by
    rw [hw₁_sub]
    have hcd_grad : ContDiffAt ℝ 1 (∇ c.fn) y₁ :=
      (InnerProductSpace.toDual ℝ _).symm.contDiff.contDiffAt.comp _
        ((hc2.contDiffAt (isOpen_ball.mem_nhds hy₁)).fderiv_right
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    have hcd_i : ContDiffAt ℝ 1 (fun y ↦ (∇ c.fn y) i) y₁ := by
      change ContDiffAt ℝ 1 ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ ∇ c.fn) y₁
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp y₁ hcd_grad
    have hcd_a : ContDiffAt ℝ 1 (graphAreaElement c.fn) y₁ := by
      have heq : graphAreaElement c.fn = fun y ↦ √(1 + ‖∇ c.fn y‖ ^ 2) :=
        funext fun y ↦ graphAreaElement_apply c.fn y
      rw [heq]
      exact (contDiffAt_const.add (hcd_grad.norm_sq ℝ)).sqrt (by positivity)
    exact (hcd_i.div hcd_a (graphAreaElement_ne_zero _ _)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt
      (fun w ↦ (∇ c.fn (w - pH)) i / graphAreaElement c.fn (w - pH))
      (fderiv ℝ (fun y ↦ (∇ c.fn y) i / graphAreaElement c.fn y) (y₁ + pH - pH)) (y₁ + pH) := by
    have h1 := hdiff_i.hasFDerivAt.comp (y₁ + pH) ((hasFDerivAt_id (y₁ + pH)).sub_const pH)
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using h1
  rw [hcomp.fderiv, hw₁_sub]

/-- Pointwise barrier contradiction: on a minimal `C²` graph `ut` over `ℝ^m` (`m ≥ 2`), the
function `w ↦ ⟪graphImmersion ut w, v⟫ - m₁ * ‖graphImmersion ut w‖` (`m₁ > 0`) cannot attain a
local minimum at a point `w₁` where `graphImmersion ut w₁ ≠ 0`. -/
private lemma not_localMin_cone_barrier (hm2 : 2 ≤ m)
    {ut : EuclideanSpace ℝ (Fin m) → ℝ} {w₁ : EuclideanSpace ℝ (Fin m)}
    {v : EuclideanSpace ℝ (Fin (m + 1))} {m₁ : ℝ} (hm₁ : 0 < m₁)
    (hut_cd : ContDiffAt ℝ 2 ut w₁) (hut_H : graphMeanCurvature ut w₁ = 0)
    (hgi_ne : graphImmersion ut w₁ ≠ 0)
    (hmin : IsLocalMin (fun w ↦ ⟪graphImmersion ut w, v⟫ - m₁ * ‖graphImmersion ut w‖) w₁) :
    False := by
  let f₁ : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦ ⟪graphImmersion ut w, v⟫
  let f₂ : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦ ‖graphImmersion ut w‖
  let f : EuclideanSpace ℝ (Fin m) → ℝ := fun w ↦ f₁ w - m₁ * f₂ w
  have hgi_cd : ContDiffAt ℝ 2 (graphImmersion ut) w₁ := by
    have heq : graphImmersion ut = fun w ↦ graphSplitCLE m (w, ut w) :=
      funext fun w ↦ (graphSplitCLE_eq_graphImmersion ut w).symm
    rw [heq]
    exact (graphSplitCLE m).contDiff.contDiffAt.comp w₁ (contDiffAt_id.prodMk hut_cd)
  have hf₁_cd : ContDiffAt ℝ 2 f₁ w₁ := hgi_cd.inner ℝ contDiffAt_const
  have hf₂_cd : ContDiffAt ℝ 2 f₂ w₁ := (contDiffAt_norm ℝ hgi_ne).comp w₁ hgi_cd
  have hf_cd : ContDiffAt ℝ 2 f w₁ := hf₁_cd.sub (contDiffAt_const.mul hf₂_cd)
  have hlap_nn : 0 ≤ graphLaplacian ut f w₁ :=
    graphLaplacian_nonneg_of_isLocalMin hut_cd hf_cd hut_H hmin
  have hlap_eq : graphLaplacian ut f w₁ =
      graphLaplacian ut f₁ w₁ - m₁ * graphLaplacian ut f₂ w₁ := by
    rw [graphLaplacian_eq_sum_of_minimal hut_cd hf_cd hut_H,
      graphLaplacian_eq_sum_of_minimal hut_cd hf₁_cd hut_H,
      graphLaplacian_eq_sum_of_minimal hut_cd hf₂_cd hut_H,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hhess : graphHessianMatrix f w₁ i j =
        graphHessianMatrix f₁ w₁ i j - m₁ * graphHessianMatrix f₂ w₁ i j := by
      simp only [graphHessianMatrix_apply]
      have hfd_ev : fderiv ℝ f =ᶠ[𝓝 w₁] fderiv ℝ f₁ - m₁ • fderiv ℝ f₂ := by
        obtain ⟨W, hW_nhds, hcd1⟩ := hf₁_cd.contDiffOn (m := 2) le_rfl (by simp)
        obtain ⟨W', hW'_nhds, hcd2⟩ := hf₂_cd.contDiffOn (m := 2) le_rfl (by simp)
        obtain ⟨U, hU_sub, hU_open, hw₁U⟩ := _root_.mem_nhds_iff.mp (inter_mem hW_nhds hW'_nhds)
        filter_upwards [hU_open.mem_nhds hw₁U] with w hw
        have hd1 := ((hcd1.mono (hU_sub.trans inter_subset_left)).contDiffAt
          (hU_open.mem_nhds hw)).differentiableAt (by norm_num)
        have hd2 := ((hcd2.mono (hU_sub.trans inter_subset_right)).contDiffAt
          (hU_open.mem_nhds hw)).differentiableAt (by norm_num)
        exact (hd1.hasFDerivAt.sub (hd2.hasFDerivAt.const_mul m₁)).fderiv
      have hfd1_diff : DifferentiableAt ℝ (fderiv ℝ f₁) w₁ :=
        (hf₁_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
      have hfd2_diff : DifferentiableAt ℝ (fderiv ℝ f₂) w₁ :=
        (hf₂_cd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
      rw [hfd_ev.fderiv_eq, (hfd1_diff.hasFDerivAt.sub
        (hfd2_diff.hasFDerivAt.const_smul m₁)).fderiv]
      simp
    rw [hhess]; ring
  rw [hlap_eq, graphLaplacian_inner_graphImmersion hut_cd hut_H v,
    graphLaplacian_norm_graphImmersion hut_cd hut_H hgi_ne] at hlap_nn
  have hnum_pos : 0 < ((m : ℝ) - 1) * ‖graphImmersion ut w₁‖ ^ 2 +
      ⟪graphImmersion ut w₁, graphUpwardNormal ut w₁⟫ ^ 2 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hsq_pos : 0 < ‖graphImmersion ut w₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgi_ne)
    nlinarith [sq_nonneg ⟪graphImmersion ut w₁, graphUpwardNormal ut w₁⟫]
  have hden_pos : 0 < ‖graphImmersion ut w₁‖ ^ 3 := pow_pos (norm_pos_iff.mpr hgi_ne) 3
  have hfrac_pos : 0 < (((m : ℝ) - 1) * ‖graphImmersion ut w₁‖ ^ 2 +
      ⟪graphImmersion ut w₁, graphUpwardNormal ut w₁⟫ ^ 2) / ‖graphImmersion ut w₁‖ ^ 3 :=
    div_pos hnum_pos hden_pos
  nlinarith

/-- Barrier maximum-principle lemma: if a smooth minimal cone `C ⊂ ℝ^{m+1}` (`m ≥ 2`) has its
boundary locally contained in a hyperplane `H = {z | ⟪z, w₀⟫ = 0}` near every nonzero point of
`H`, then `perimeterSupport ⊤ C \ {0}` cannot intersect the open half-space `{z | 0 < ⟪z, w₀⟫}`. -/
private lemma not_pos_inner_of_isolated_hyperplane
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hm2 : 2 ≤ m)
    (hC : IsSmoothMinimalCone C) {w₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hloc : ∀ z ∈ ({z : EuclideanSpace ℝ (Fin (m + 1)) | ⟪z, w₀⟫ = 0} \ {0}),
      ∃ U : Set (EuclideanSpace ℝ (Fin (m + 1))), IsOpen U ∧ z ∈ U ∧
        U ∩ (perimeterSupport (⊤ : Opens _) C \ {0}) ⊆
          {z : EuclideanSpace ℝ (Fin (m + 1)) | ⟪z, w₀⟫ = 0}) :
    ∀ z ∈ perimeterSupport (⊤ : Opens _) C \ {0}, ¬ 0 < ⟪z, w₀⟫ := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Sset : Set E := perimeterSupport (⊤ : Opens _) C \ {0}
  let H : Set E := {z : E | ⟪z, w₀⟫ = 0}
  by_contra hex
  push Not at hex
  obtain ⟨z_ex, hz_exSset, hz_ex_pos⟩ := hex
  let K : Set E := {z ∈ Sset ∩ sphere (0 : E) 1 | 0 < ⟪z, w₀⟫}
  have hK_ne : K.Nonempty := by
    let u : E := ‖z_ex‖⁻¹ • z_ex
    have hzn : 0 < ‖z_ex‖ := norm_pos_iff.mpr hz_exSset.2
    refine ⟨u, ⟨⟨(hC.smul_mem_perimeterSupport (inv_pos.mpr hzn)).mpr hz_exSset.1,
      smul_ne_zero (inv_ne_zero hzn.ne') hz_exSset.2⟩, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le),
        inv_mul_cancel₀ hzn.ne']
    · rw [real_inner_smul_left]
      exact mul_pos (inv_pos.mpr hzn) hz_ex_pos
  have hK_closed : IsClosed K := by
    let Wopen : Set E :=
      ⋃ z ∈ H \ {0}, ⋃ (U : Set E) (_ : IsOpen U ∧ z ∈ U ∧ U ∩ Sset ⊆ H), U
    have hK_eq : K = ((perimeterSupport (⊤ : Opens _) C ∩ sphere (0 : E) 1) ∩
        {z : E | 0 ≤ ⟪z, w₀⟫}) \ Wopen := by
      ext z
      constructor
      · rintro ⟨⟨⟨hzs, hz0⟩, hzsph⟩, hpos⟩
        refine ⟨⟨⟨hzs, hzsph⟩, hpos.le⟩, ?_⟩
        simp only [Wopen, mem_iUnion, not_exists]
        intro x _ U ⟨_, _, hUSset⟩ hzU
        exact hpos.ne' (hUSset ⟨hzU, hzs, hz0⟩)
      · rintro ⟨⟨⟨hzs, hzsph⟩, hnn⟩, hnotU⟩
        have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hzsph
        refine ⟨⟨⟨hzs, hz0⟩, hzsph⟩, lt_of_le_of_ne hnn fun h0 ↦ ?_⟩
        have hzH : z ∈ H := h0.symm
        obtain ⟨U, hU_open, hzU, hUSset⟩ := hloc z ⟨hzH, hz0⟩
        refine hnotU ?_
        simp only [Wopen, mem_iUnion]
        exact ⟨z, ⟨hzH, hz0⟩, U, ⟨hU_open, hzU, hUSset⟩, hzU⟩
    rw [hK_eq]
    exact (((isClosed_perimeterSupport_top C).inter isClosed_sphere).inter
      (isClosed_le continuous_const (continuous_id.inner continuous_const))).sdiff
      (isOpen_biUnion fun _ _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun h ↦ h.1)
  have hK_cpt : IsCompact K :=
    isCompact_sphere (0 : E) 1 |>.of_isClosed_subset hK_closed fun _ hz ↦ hz.1.2
  obtain ⟨z₁, hz₁K, hz₁_min⟩ := hK_cpt.exists_isMinOn (f := fun z : E ↦ ⟪z, w₀⟫) hK_ne
    (continuous_id.inner continuous_const).continuousOn
  have hm₁_pos : 0 < ⟪z₁, w₀⟫ := hz₁K.2
  have hz₁_norm : ‖z₁‖ = 1 := mem_sphere_zero_iff_norm.mp hz₁K.1.2
  have hz₁_ne : z₁ ≠ 0 := hz₁K.1.1.2
  have hg_nonneg : ∀ z ∈ Sset, 0 < ⟪z, w₀⟫ → 0 ≤ ⟪z, w₀⟫ - ⟪z₁, w₀⟫ * ‖z‖ :=
      fun z hzSset hzpos ↦ by
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hzSset.2
    have huK : ‖z‖⁻¹ • z ∈ K := by
      refine ⟨⟨⟨(hC.smul_mem_perimeterSupport (inv_pos.mpr hzn)).mpr hzSset.1,
        smul_ne_zero (inv_ne_zero hzn.ne') hzSset.2⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le),
          inv_mul_cancel₀ hzn.ne']
      · rw [real_inner_smul_left]; exact mul_pos (inv_pos.mpr hzn) hzpos
    have hle : ⟪z₁, w₀⟫ ≤ ⟪‖z‖⁻¹ • z, w₀⟫ := hz₁_min huK
    rw [real_inner_smul_left] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hzn.le
    rw [← mul_assoc, mul_inv_cancel₀ hzn.ne', one_mul] at hmul
    linarith
  obtain ⟨c, hdom₁⟩ := hC.smooth_off_zero z₁ hz₁K.1.1.1 hz₁_ne
  obtain ⟨hy₁, hmap₁⟩ := c.map_coord_eq ⟨hz₁K.1.1.1, hdom₁⟩
  set y₁ : EuclideanSpace ℝ (Fin m) := c.coord z₁
  set p : E := c.scale⁻¹ • c.rot.symm c.base
  set pH : EuclideanSpace ℝ (Fin m) := projInit m p
  set pv : ℝ := p (Fin.last m)
  have hut_map (w : EuclideanSpace ℝ (Fin m)) :
      c.map (w - pH) = c.scale • c.rot (graphImmersion (fun x ↦ c.fn (x - pH) + pv) w) := by
    have hp_gi : p + graphImmersion c.fn (w - pH) =
        graphImmersion (fun x ↦ c.fn (x - pH) + pv) w := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · change p (Fin.last m) + graphImmersion c.fn (w - pH) (Fin.last m) =
          graphImmersion (fun x ↦ c.fn (x - pH) + pv) w (Fin.last m)
        simp only [pv, graphImmersion_last, add_comm]
      · change p j.castSucc + graphImmersion c.fn (w - pH) j.castSucc =
          graphImmersion (fun x ↦ c.fn (x - pH) + pv) w j.castSucc
        rw [graphImmersion_castSucc, graphImmersion_castSucc]
        change p j.castSucc + (w j - pH j) = w j
        simp only [pH, projInit_apply]
        ring
    rw [SmoothMinimalChart.map_eq, ← hp_gi, map_add, smul_add]
    simp [p, smul_inv_smul₀ c.scale_pos.ne']
  have hw₁_sub : y₁ + pH - pH = y₁ := add_sub_cancel_right y₁ pH
  obtain ⟨hut_cd, hut_H⟩ := translated_chart_minimal_at c (pH := pH) (pv := pv) hy₁
  have hgi_ne : graphImmersion (fun x ↦ c.fn (x - pH) + pv) (y₁ + pH) ≠ 0 := by
    intro h0
    have := hut_map (y₁ + pH)
    rw [hw₁_sub, hmap₁, h0, map_zero, smul_zero] at this
    exact hz₁_ne this
  have hmin : IsLocalMin (fun w ↦
      ⟪graphImmersion (fun x ↦ c.fn (x - pH) + pv) w, c.rot.symm w₀⟫ -
        ⟪z₁, w₀⟫ * ‖graphImmersion (fun x ↦ c.fn (x - pH) + pv) w‖) (y₁ + pH) := by
    have hcmap : ContinuousAt c.map ((fun w : EuclideanSpace ℝ (Fin m) ↦ w - pH) (y₁ + pH)) := by
      change ContinuousAt c.map (y₁ + pH - pH)
      rw [hw₁_sub]; exact c.contDiffOn_map.continuousOn.continuousAt (isOpen_ball.mem_nhds hy₁)
    have hcont : ContinuousAt (fun w ↦ ⟪c.map (w - pH), w₀⟫) (y₁ + pH) :=
      (hcmap.comp (f := fun w : EuclideanSpace ℝ (Fin m) ↦ w - pH)
        (continuous_sub_right pH).continuousAt).inner continuousAt_const
    have h2 := hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds
      (show 0 < ⟪c.map (y₁ + pH - pH), w₀⟫ by rw [hw₁_sub, hmap₁]; exact hm₁_pos))
    filter_upwards [eventually_sub_mem_ball hy₁, h2] with w hwR hwpos
    simp only [mem_preimage, mem_Ioi] at hwpos
    have hscale (x : EuclideanSpace ℝ (Fin m)) :
        c.scale * (⟪graphImmersion (fun t ↦ c.fn (t - pH) + pv) x, c.rot.symm w₀⟫ -
          ⟪z₁, w₀⟫ * ‖graphImmersion (fun t ↦ c.fn (t - pH) + pv) x‖) =
          ⟪c.map (x - pH), w₀⟫ - ⟪z₁, w₀⟫ * ‖c.map (x - pH)‖ := by
      rw [hut_map x, real_inner_smul_left, norm_smul, Real.norm_of_nonneg c.scale_pos.le,
        c.rot.norm_map, ← c.rot.inner_map_map, c.rot.apply_symm_apply]
      ring
    have h0_eq : c.scale * (⟪graphImmersion (fun t ↦ c.fn (t - pH) + pv) (y₁ + pH),
        c.rot.symm w₀⟫ - ⟪z₁, w₀⟫ *
        ‖graphImmersion (fun t ↦ c.fn (t - pH) + pv) (y₁ + pH)‖) = 0 := by
      rw [hscale (y₁ + pH), hw₁_sub, hmap₁, hz₁_norm, mul_one, sub_self]
    have hne0 : c.map (w - pH) ≠ 0 := fun h0 ↦ by
      rw [h0, inner_zero_left] at hwpos; exact hwpos.false
    have hmemSset : c.map (w - pH) ∈ Sset :=
      ⟨reducedBoundary_subset_perimeterSupport
        (c.mem_reducedBoundary_and_outerNormal hC.isMinimizer.1 hwR).1, hne0⟩
    have hnn : 0 ≤ c.scale * (⟪graphImmersion (fun t ↦ c.fn (t - pH) + pv) w, c.rot.symm w₀⟫ -
        ⟪z₁, w₀⟫ * ‖graphImmersion (fun t ↦ c.fn (t - pH) + pv) w‖) := by
      rw [hscale w]
      exact hg_nonneg _ hmemSset hwpos
    exact le_of_mul_le_mul_left (by linarith) c.scale_pos
  exact not_localMin_cone_barrier hm2 hm₁_pos hut_cd hut_H hgi_ne hmin

/-- **Flat-component rigidity for smooth minimal cones (`m ≥ 2`)**: if `C ⊂ ℝ^{m+1}` is a smooth
minimal cone with `2 ≤ m` and `smoothSecondFFNormSq C` vanishes on the connected component of a
nonzero boundary point `z₀ ∈ perimeterSupport ⊤ C \ {0}`, then `C` agrees a.e. with a half-space. -/
theorem IsSmoothMinimalCone.ae_eq_halfSpace_of_flat_component
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hm2 : 2 ≤ m)
    (hC : IsSmoothMinimalCone C) {z₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hz₀ : z₀ ∈ perimeterSupport (⊤ : Opens _) C) (hz₀0 : z₀ ≠ 0)
    (hflat : ∀ z ∈ connectedComponentIn (perimeterSupport (⊤ : Opens _) C \ {0}) z₀,
      smoothSecondFFNormSq C z = 0) :
    ∃ ν : EuclideanSpace ℝ (Fin (m + 1)), ‖ν‖ = 1 ∧
      C =ᵐ[volume] {z : EuclideanSpace ℝ (Fin (m + 1)) | ⟪z, ν⟫ < 0} := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Sset : Set E := perimeterSupport (⊤ : Opens _) C \ {0}
  let S₀ : Set E := connectedComponentIn Sset z₀
  have hz₀Sset : z₀ ∈ Sset := ⟨hz₀, hz₀0⟩
  have hz₀S₀ : z₀ ∈ S₀ := mem_connectedComponentIn hz₀Sset
  let ν₀ : E := outerNormal volume (⊤ : Opens _) C z₀
  let H : Set E := {z : E | ⟪z, ν₀⟫ = 0}
  -- Helper: around any `z ∈ Sset`, pick a chart `c` and a small sub-ball avoiding `0`.
  have hex_chart (z : E) (hz : z ∈ Sset) :
      ∃ (c : SmoothMinimalChart C) (r : ℝ), 0 < r ∧ ball (c.coord z) r ⊆ ball 0 c.radius ∧
        z ∈ c.openDom ∧ c.map (c.coord z) = z ∧
        (∀ y ∈ ball (c.coord z) r, c.map y ≠ 0) ∧
        (c.map '' ball (c.coord z) r ⊆ connectedComponentIn Sset z) := by
    obtain ⟨c, hdom⟩ := hC.smooth_off_zero z hz.1 hz.2
    obtain ⟨hy, hmap⟩ := c.map_coord_eq ⟨hz.1, hdom⟩
    have hopen : IsOpen (ball (0 : EuclideanSpace ℝ (Fin m)) c.radius ∩
        (c.map ⁻¹' ({(0 : E)}ᶜ))) := by
      have hcont : ContinuousOn c.map (ball 0 c.radius) := c.contDiffOn_map.continuousOn
      obtain ⟨U, hU_open, hU_eq⟩ := continuousOn_iff'.mp hcont ({(0 : E)}ᶜ) isOpen_compl_singleton
      have : ball 0 c.radius ∩ c.map ⁻¹' ({(0 : E)}ᶜ) = U ∩ ball 0 c.radius := by
        rw [inter_comm]; exact hU_eq
      rw [this]
      exact hU_open.inter isOpen_ball
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen (c.coord z) ⟨hy, by simp [hmap, hz.2]⟩
    have hball : ball (c.coord z) r ⊆ ball 0 c.radius := hsub.trans inter_subset_left
    have hne0 : ∀ y ∈ ball (c.coord z) r, c.map y ≠ 0 := fun y hy' ↦ (hsub hy').2
    have himg_sub : c.map '' ball (c.coord z) r ⊆ Sset := by
      rintro w ⟨y, hy', rfl⟩
      exact ⟨reducedBoundary_subset_perimeterSupport
        (c.mem_reducedBoundary_and_outerNormal hC.isMinimizer.1 (hball hy')).1, hne0 y hy'⟩
    have himg_conn : IsPreconnected (c.map '' ball (c.coord z) r) :=
      (convex_ball (c.coord z) r).isPreconnected.image c.map
        (c.contDiffOn_map.continuousOn.mono hball)
    have hz_in : z ∈ c.map '' ball (c.coord z) r := ⟨c.coord z, mem_ball_self hr, hmap⟩
    exact ⟨c, r, hr, hball, hdom, hmap, hne0,
      himg_conn.subset_connectedComponentIn hz_in himg_sub⟩
  have hν₀_norm : ‖ν₀‖ = 1 := by
    obtain ⟨c, r, hr, hball, _, hmap, _, hcomp⟩ := hex_chart z₀ hz₀Sset
    have hprops := c.flat_subball_props hC hr hball (by rw [hmap]; exact hz₀0)
      (fun y hy ↦ hflat _ (hcomp ⟨y, hy, rfl⟩))
    simpa [ν₀, hmap] using hprops.1
  -- Step 1: `S₀ ⊆ H` and `outerNormal` on `S₀` lies in `{ν₀, -ν₀}`.
  let B : Set E := {z ∈ S₀ | ⟪z, ν₀⟫ = 0 ∧
    (outerNormal volume (⊤ : Opens _) C z = ν₀ ∨ outerNormal volume (⊤ : Opens _) C z = -ν₀)}
  have hB_eq : B = S₀ := by
    have hB_sub : B ⊆ S₀ := fun _ hz ↦ hz.1
    have hz₀B : z₀ ∈ B :=
      ⟨hz₀S₀, hC.inner_self_outerNormal_eq_zero hz₀ hz₀0, Or.inl rfl⟩
    have hB_open : ∃ U : Set E, IsOpen U ∧ S₀ ∩ U = B := by
      let U : Set E := ⋃ z ∈ B, ⋃ (c : SmoothMinimalChart C) (r : ℝ)
        (_ : 0 < r ∧ ball (c.coord z) r ⊆ ball 0 c.radius ∧ z ∈ c.openDom ∧ c.map (c.coord z) = z ∧
          c.map '' ball (c.coord z) r ⊆ S₀),
        c.openDom ∩ c.coord ⁻¹' ball (c.coord z) r
      refine ⟨U, isOpen_biUnion fun z _ ↦ isOpen_iUnion fun c ↦ isOpen_iUnion fun r ↦
        isOpen_iUnion fun _ ↦
          c.isOpen_openDom.inter (isOpen_ball.preimage c.contDiff_coord.continuous),
        Subset.antisymm ?_ ?_⟩
      · rintro w ⟨hwS₀, hwU⟩
        simp only [U, mem_iUnion] at hwU
        obtain ⟨z, hzB, c, r, ⟨hr, hball, _, hmap, hcomp⟩, hdomw, hyw⟩ := hwU
        have hw_supp : w ∈ perimeterSupport (⊤ : Opens _) C :=
          (connectedComponentIn_subset Sset z₀ hwS₀).1
        have hmapw := (c.map_coord_eq ⟨hw_supp, hdomw⟩).2
        have hprops := c.flat_subball_props hC hr hball
          (by rw [hmap]; exact (connectedComponentIn_subset Sset z₀ hzB.1).2)
          (fun y hy ↦ hflat _ (hcomp ⟨y, hy, rfl⟩))
        have hnw : outerNormal volume (⊤ : Opens _) C w = outerNormal volume (⊤ : Opens _) C z := by
          rw [← hmapw, ← hmap]; exact hprops.2.1 _ hyw
        have hinner_w : ⟪w, outerNormal volume (⊤ : Opens _) C z⟫ = 0 := by
          rw [← hmapw, ← hmap]; exact hprops.2.2 _ hyw
        refine ⟨hwS₀, ?_, hnw.symm ▸ hzB.2.2⟩
        rcases hzB.2.2 with hpos | hneg
        · rwa [hpos] at hinner_w
        · rw [hneg, inner_neg_right, neg_eq_zero] at hinner_w; exact hinner_w
      · intro z hzB
        refine ⟨hzB.1, ?_⟩
        obtain ⟨c, r, hr, hball, hdom, hmap, _, hcomp⟩ :=
          hex_chart z (connectedComponentIn_subset Sset z₀ hzB.1)
        have hcomp0 : c.map '' ball (c.coord z) r ⊆ S₀ := by
          have heq : S₀ = connectedComponentIn Sset z := connectedComponentIn_eq hzB.1
          rwa [heq]
        simp only [U, mem_iUnion]
        exact ⟨z, hzB, c, r, ⟨hr, hball, hdom, hmap, hcomp0⟩, hdom, mem_ball_self hr⟩
    have hBc_open : ∃ V : Set E, IsOpen V ∧ S₀ ∩ V = S₀ \ B := by
      let V : Set E := ⋃ z ∈ S₀ \ B, ⋃ (c : SmoothMinimalChart C) (r : ℝ)
        (_ : 0 < r ∧ ball (c.coord z) r ⊆ ball 0 c.radius ∧ z ∈ c.openDom ∧ c.map (c.coord z) = z ∧
          c.map '' ball (c.coord z) r ⊆ S₀),
        c.openDom ∩ c.coord ⁻¹' ball (c.coord z) r
      refine ⟨V, isOpen_biUnion fun z _ ↦ isOpen_iUnion fun c ↦ isOpen_iUnion fun r ↦
        isOpen_iUnion fun _ ↦
          c.isOpen_openDom.inter (isOpen_ball.preimage c.contDiff_coord.continuous),
        Subset.antisymm ?_ ?_⟩
      · rintro w ⟨hwS₀, hwV⟩
        refine ⟨hwS₀, fun hwB ↦ ?_⟩
        simp only [V, mem_iUnion] at hwV
        obtain ⟨z, ⟨hzS₀, hznotB⟩, c, r, ⟨hr, hball, _, hmap, hcomp⟩, hdomw, hyw⟩ := hwV
        have hw_supp : w ∈ perimeterSupport (⊤ : Opens _) C :=
          (connectedComponentIn_subset Sset z₀ hwS₀).1
        have hmapw := (c.map_coord_eq ⟨hw_supp, hdomw⟩).2
        have hprops := c.flat_subball_props hC hr hball
          (by rw [hmap]; exact (connectedComponentIn_subset Sset z₀ hzS₀).2)
          (fun y hy ↦ hflat _ (hcomp ⟨y, hy, rfl⟩))
        have hnw : outerNormal volume (⊤ : Opens _) C w = outerNormal volume (⊤ : Opens _) C z := by
          rw [← hmapw, ← hmap]; exact hprops.2.1 _ hyw
        have hz_norm_pm : outerNormal volume (⊤ : Opens _) C z = ν₀ ∨
            outerNormal volume (⊤ : Opens _) C z = -ν₀ := hnw ▸ hwB.2.2
        have hz_inner : ⟪z, ν₀⟫ = 0 := by
          have hz_self := hC.inner_self_outerNormal_eq_zero
            (connectedComponentIn_subset Sset z₀ hzS₀).1
            (connectedComponentIn_subset Sset z₀ hzS₀).2
          rcases hz_norm_pm with hp | hn
          · rwa [hp] at hz_self
          · rw [hn, inner_neg_right, neg_eq_zero] at hz_self; exact hz_self
        exact hznotB ⟨hzS₀, hz_inner, hz_norm_pm⟩
      · rintro z ⟨hzS₀, hznotB⟩
        refine ⟨hzS₀, ?_⟩
        obtain ⟨c, r, hr, hball, hdom, hmap, _, hcomp⟩ :=
          hex_chart z (connectedComponentIn_subset Sset z₀ hzS₀)
        have hcomp0 : c.map '' ball (c.coord z) r ⊆ S₀ := by
          have heq : S₀ = connectedComponentIn Sset z := connectedComponentIn_eq hzS₀
          rwa [heq]
        simp only [V, mem_iUnion]
        exact ⟨z, ⟨hzS₀, hznotB⟩, c, r, ⟨hr, hball, hdom, hmap, hcomp0⟩, hdom, mem_ball_self hr⟩
    obtain ⟨U, hU_open, hU_eq⟩ := hB_open
    obtain ⟨V, hV_open, hV_eq⟩ := hBc_open
    have hconn : IsPreconnected S₀ := isPreconnected_connectedComponentIn
    have hsubUV : S₀ ⊆ U ∪ V := fun z hz ↦ by
      by_cases hzB : z ∈ B
      · exact Or.inl (hU_eq.symm.subset hzB).2
      · exact Or.inr (hV_eq.symm.subset ⟨hz, hzB⟩).2
    have hdisj : (S₀ ∩ (U ∩ V)).Nonempty → False := by
      rintro ⟨z, hzS₀, hzU, hzV⟩
      have h1 : z ∈ B := hU_eq.subset ⟨hzS₀, hzU⟩
      have h2 : z ∈ S₀ \ B := hV_eq.subset ⟨hzS₀, hzV⟩
      exact h2.2 h1
    by_contra hne
    have hne_diff : (S₀ \ B).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hem
      exact hne (Subset.antisymm hB_sub (sdiff_eq_empty.mp hem))
    obtain ⟨z₁, hz₁⟩ := hne_diff
    have hneU : (S₀ ∩ U).Nonempty := ⟨z₀, hU_eq.symm.subset hz₀B⟩
    have hneV : (S₀ ∩ V).Nonempty := ⟨z₁, hV_eq.symm.subset hz₁⟩
    exact hdisj (hconn U V hU_open hV_open hsubUV hneU hneV)
  -- Step 2: `H \ {0} = S₀`, and every point of `H \ {0}` has an open neighborhood `U` with
  -- `U ∩ Sset ⊆ H`.
  have hS₀_sub_H0 : S₀ ⊆ H \ {0} := fun z hz ↦ by
    have hzB : z ∈ B := hB_eq.symm ▸ hz
    exact ⟨hzB.2.1, (connectedComponentIn_subset Sset z₀ hz).2⟩
  have hlocal_H (z : E) (hz : z ∈ S₀) :
      ∃ U : Set E, IsOpen U ∧ z ∈ U ∧ U ∩ H ⊆ S₀ ∧ U ∩ Sset ⊆ H := by
    obtain ⟨c, r, hr, hball, hdom, hmap, _, hcomp⟩ :=
      hex_chart z (connectedComponentIn_subset Sset z₀ hz)
    have hcomp0 : c.map '' ball (c.coord z) r ⊆ S₀ := by
      have heq : S₀ = connectedComponentIn Sset z := connectedComponentIn_eq hz
      rwa [heq]
    let U : Set E := c.openDom ∩ c.coord ⁻¹' ball (c.coord z) r
    have hU_open : IsOpen U :=
      c.isOpen_openDom.inter (isOpen_ball.preimage c.contDiff_coord.continuous)
    refine ⟨U, hU_open, ⟨hdom, mem_ball_self hr⟩, ?_, ?_⟩
    · rintro w ⟨⟨hdomw, hyw⟩, hwH⟩
      let y := c.coord w
      have hmapy_mem : c.map y ∈ S₀ := hcomp0 ⟨y, hyw, rfl⟩
      have hmapy_H : ⟪c.map y, ν₀⟫ = 0 := (hS₀_sub_H0 hmapy_mem).1
      have hproj_eq : projInit m (c.simInv w) = projInit m (c.simInv (c.map y)) := by
        rw [← SmoothMinimalChart.coord_eq, ← SmoothMinimalChart.coord_eq, c.coord_map]
      let t : ℝ := (c.simInv w - c.simInv (c.map y)) (Fin.last m)
      have heLast_last : (eLast m) (Fin.last m) = 1 := by
        rw [← inner_eLast_right, real_inner_self_eq_norm_sq, norm_eLast, one_pow]
      have heLast_cast (j : Fin m) : (eLast m) j.castSucc = 0 := by
        rw [← projInit_apply, projInit_eLast]; rfl
      have hsimInv_diff : c.simInv w - c.simInv (c.map y) = t • eLast m := by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [t, heLast_last]
        · have hj := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ (v : Fin m → ℝ))
            hproj_eq) j
          simp only [projInit_apply] at hj
          simp [heLast_cast, hj]
      have hw_diff : w - c.map y = (c.scale * t) • c.rot (eLast m) := by
        have h1 := congrArg c.sim (eq_add_of_sub_eq hsimInv_diff)
        rw [c.sim_simInv] at h1
        have h2 : c.sim (t • eLast m + c.simInv (c.map y)) =
            c.map y + (c.scale * t) • c.rot (eLast m) := by
          calc c.sim (t • eLast m + c.simInv (c.map y))
              = c.base + c.scale • c.rot (t • eLast m + c.simInv (c.map y)) := c.sim_eq _
            _ = (c.base + c.scale • c.rot (c.simInv (c.map y))) +
                  (c.scale * t) • c.rot (eLast m) := by
                rw [map_add, map_smul, smul_add, ← mul_smul]; abel
            _ = c.sim (c.simInv (c.map y)) + (c.scale * t) • c.rot (eLast m) := by
                rw [c.sim_eq]
            _ = c.map y + (c.scale * t) • c.rot (eLast m) := by rw [c.sim_simInv]
        rw [h2] at h1
        exact sub_eq_of_eq_add' h1
      have hinner0 : ⟪w - c.map y, ν₀⟫ = 0 := by
        rw [inner_sub_left, hwH, hmapy_H, sub_zero]
      rw [hw_diff, real_inner_smul_left] at hinner0
      have hνz_pm : outerNormal volume (⊤ : Opens _) C z = ν₀ ∨
          outerNormal volume (⊤ : Opens _) C z = -ν₀ := (hB_eq.symm ▸ hz).2.2
      have hne_inner : ⟪c.rot (eLast m), ν₀⟫ ≠ 0 := by
        have hredz := (c.mem_reducedBoundary_and_outerNormal hC.isMinimizer.1
          (hball (mem_ball_self hr))).2
        rw [hmap] at hredz
        have hdot : ⟪c.rot (eLast m), c.rot (graphUpwardNormal c.fn (c.coord z))⟫ =
            (graphAreaElement c.fn (c.coord z))⁻¹ := by
          rw [c.rot.inner_map_map, inner_eLast_left, graphUpwardNormal_last]
        rcases hνz_pm with hpos | hneg
        · rw [← hpos, hredz, hdot]
          exact inv_ne_zero (graphAreaElement_ne_zero _ _)
        · rw [← neg_neg ν₀, ← hneg, inner_neg_right, hredz, hdot, neg_ne_zero]
          exact inv_ne_zero (graphAreaElement_ne_zero _ _)
      have ht0 : c.scale * t = 0 := (mul_eq_zero.mp hinner0).resolve_right hne_inner
      rw [ht0, zero_smul] at hw_diff
      rw [sub_eq_zero.mp hw_diff]
      exact hmapy_mem
    · rintro w ⟨⟨hdomw, hyw⟩, hwSset⟩
      have hmapw := (c.map_coord_eq ⟨hwSset.1, hdomw⟩).2
      rw [← hmapw]
      exact (hS₀_sub_H0 (hcomp0 ⟨c.coord w, hyw, rfl⟩)).1
  have hH0_eq_S₀ : H \ {0} = S₀ := by
    let H' : Submodule ℝ E := (ℝ ∙ ν₀)ᗮ
    have hH'_coe : (H' : Set E) = H := by
      ext z
      simp only [H', H, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      rfl
    have hfin_H' : finrank ℝ H' = m := by
      have hν0_ne : ν₀ ≠ 0 := fun h0 ↦ by simp [h0] at hν₀_norm
      have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ ν₀)
      rw [finrank_span_singleton hν0_ne, finrank_euclideanSpace_fin] at hsum
      dsimp only [H']; omega
    have hrank_H' : 1 < Module.rank ℝ H' := by
      rw [← finrank_eq_rank, hfin_H']; exact_mod_cast (by omega : 1 < m)
    have hH0_conn : IsPreconnected (H \ {0}) := by
      have hconn' := (isConnected_compl_singleton_of_one_lt_rank hrank_H' (0 : H')).isPreconnected
      have himg : Subtype.val '' ({(0 : H')}ᶜ) = H \ {0} := by
        ext z
        constructor
        · rintro ⟨⟨w, hw⟩, hw0, rfl⟩
          exact ⟨hH'_coe ▸ hw, fun h0 ↦ hw0 (Subtype.ext h0)⟩
        · rintro ⟨hzH, hz0⟩
          have hzH' : z ∈ H' := by rwa [← SetLike.mem_coe, hH'_coe]
          exact ⟨⟨z, hzH'⟩, fun h0 ↦ hz0 (congrArg Subtype.val h0), rfl⟩
      rw [← himg]
      exact hconn'.image Subtype.val continuous_subtype_val.continuousOn
    let U : Set E := ⋃ z ∈ S₀, ⋃ (W : Set E) (_ : IsOpen W ∧ z ∈ W ∧ W ∩ H ⊆ S₀), W
    have hU_open : IsOpen U :=
      isOpen_biUnion fun _ _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun h ↦ h.1
    have hU_eq : (H \ {0}) ∩ U = S₀ := by
      refine Subset.antisymm ?_ ?_
      · rintro w ⟨⟨hwH, _⟩, hwU⟩
        simp only [U, mem_iUnion] at hwU
        obtain ⟨_, _, W, ⟨_, _, hWH⟩, hwW⟩ := hwU
        exact hWH ⟨hwW, hwH⟩
      · intro z hz
        obtain ⟨W, hW_open, hzW, hWH, _⟩ := hlocal_H z hz
        refine ⟨hS₀_sub_H0 hz, ?_⟩
        simp only [U, mem_iUnion]
        exact ⟨z, hz, W, ⟨hW_open, hzW, hWH⟩, hzW⟩
    let V : Set E := (perimeterSupport (⊤ : Opens _) C)ᶜ ∪
      ⋃ z ∈ Sset \ S₀, ⋃ (c : SmoothMinimalChart C) (r : ℝ)
        (_ : 0 < r ∧ ball (c.coord z) r ⊆ ball 0 c.radius ∧ z ∈ c.openDom ∧ c.map (c.coord z) = z ∧
          c.map '' ball (c.coord z) r ⊆ connectedComponentIn Sset z),
        c.openDom ∩ c.coord ⁻¹' ball (c.coord z) r
    have hV_open : IsOpen V :=
      (isClosed_perimeterSupport_top C).isOpen_compl.union
        (isOpen_biUnion fun _ _ ↦ isOpen_iUnion fun c ↦ isOpen_iUnion fun r ↦
          isOpen_iUnion fun _ ↦
            c.isOpen_openDom.inter (isOpen_ball.preimage c.contDiff_coord.continuous))
    have hV_eq : (H \ {0}) ∩ V = (H \ {0}) \ S₀ := by
      refine Subset.antisymm ?_ ?_
      · rintro w ⟨hwH0, hwV⟩
        refine ⟨hwH0, fun hwS₀ ↦ ?_⟩
        rcases hwV with hw_not | hw_u
        · exact hw_not (connectedComponentIn_subset Sset z₀ hwS₀).1
        · simp only [mem_iUnion] at hw_u
          obtain ⟨z, ⟨hzSset, hznotS₀⟩, c, r, ⟨_, _, _, _, hcomp⟩, hdomw, hyw⟩ := hw_u
          have hmapw := (c.map_coord_eq ⟨(connectedComponentIn_subset Sset z₀ hwS₀).1, hdomw⟩).2
          have hw_in_z : w ∈ connectedComponentIn Sset z := hmapw ▸ hcomp ⟨c.coord w, hyw, rfl⟩
          have heq_w : connectedComponentIn Sset z = connectedComponentIn Sset w :=
            connectedComponentIn_eq hw_in_z
          have heq_w0 : S₀ = connectedComponentIn Sset w := connectedComponentIn_eq hwS₀
          have hz_in_S₀ : z ∈ S₀ := by
            rw [heq_w0, ← heq_w]
            exact mem_connectedComponentIn hzSset
          exact hznotS₀ hz_in_S₀
      · rintro z ⟨hzH0, hznotS₀⟩
        refine ⟨hzH0, ?_⟩
        by_cases hz_supp : z ∈ perimeterSupport (⊤ : Opens _) C
        · right
          have hzSset : z ∈ Sset := ⟨hz_supp, hzH0.2⟩
          obtain ⟨c, r, hr, hball, hdom, hmap, _, hcomp⟩ := hex_chart z hzSset
          simp only [mem_iUnion]
          exact ⟨z, ⟨hzSset, hznotS₀⟩, c, r, ⟨hr, hball, hdom, hmap, hcomp⟩, hdom, mem_ball_self hr⟩
        · exact Or.inl hz_supp
    have hsubUV : H \ {0} ⊆ U ∪ V := fun z hz ↦ by
      by_cases hzS₀ : z ∈ S₀
      · exact Or.inl (hU_eq.symm.subset hzS₀).2
      · exact Or.inr (hV_eq.symm.subset ⟨hz, hzS₀⟩).2
    by_contra hne
    have hne_diff : ((H \ {0}) \ S₀).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hem
      exact hne (Subset.antisymm (sdiff_eq_empty.mp hem) hS₀_sub_H0)
    obtain ⟨z₁, hz₁⟩ := hne_diff
    obtain ⟨w, hwH0, hwU, hwV⟩ := hH0_conn U V hU_open hV_open hsubUV
      ⟨z₀, hU_eq.symm.subset hz₀S₀⟩ ⟨z₁, hV_eq.symm.subset hz₁⟩
    exact (hV_eq.subset ⟨hwH0, hwV⟩).2 (hU_eq.subset ⟨hwH0, hwU⟩)
  -- Step 3: Barrier argument rules out any point of `Sset` with `⟪z, ν₀⟫ > 0` or `⟪z, ν₀⟫ < 0`.
  have hloc_H : ∀ z ∈ H \ {0}, ∃ U : Set E, IsOpen U ∧ z ∈ U ∧ U ∩ Sset ⊆ H := fun z hz ↦ by
    obtain ⟨U, hU_open, hzU, _, hUSset⟩ := hlocal_H z (hH0_eq_S₀ ▸ hz)
    exact ⟨U, hU_open, hzU, hUSset⟩
  have hloc_neg : ∀ z ∈ ({z : E | ⟪z, -ν₀⟫ = 0} \ {0}),
      ∃ U : Set E, IsOpen U ∧ z ∈ U ∧ U ∩ Sset ⊆ {z : E | ⟪z, -ν₀⟫ = 0} := by
    have hH_neg : {z : E | ⟪z, -ν₀⟫ = 0} = H := by ext w; simp [H, inner_neg_right]
    rw [hH_neg]
    exact hloc_H
  have hsupp_sub : perimeterSupport (⊤ : Opens _) C ⊆ H := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0; exact inner_zero_left ν₀
    · have hnot_pos := not_pos_inner_of_isolated_hyperplane hm2 hC hloc_H z ⟨hz, hz0⟩
      have hnot_neg := not_pos_inner_of_isolated_hyperplane hm2 hC hloc_neg z ⟨hz, hz0⟩
      rw [inner_neg_right] at hnot_neg
      change ⟪z, ν₀⟫ = 0
      linarith
  exact ae_eq_halfSpace_of_perimeterSupport_subset_hyperplane hz₀ hν₀_norm hsupp_sub

end FlatComponentRigidity

/-! ### Section 2: One-Dimensional Cone Classification (`m = 0`) -/

section FinOneCone

/-- Any dilation-invariant measurable subset of `ℝ` is a.e. empty or a.e. full on `(0, ∞)`. -/
private lemma real_cone_empty_or_full_Ioi {A : Set ℝ} (hA : MeasurableSet A)
    (hcone : ∀ t : ℝ, 0 < t → ((t * ·) ⁻¹' A : Set ℝ) =ᵐ[volume] A) :
    volume (A ∩ Ioi 0) = 0 ∨ volume (Ioi 0 \ A) = 0 := by
  let c : ℝ≥0∞ := volume (A ∩ Ioc 0 1)
  have hc_le : c ≤ 1 := by
    calc c ≤ volume (Ioc (0 : ℝ) 1) := measure_mono inter_subset_right
      _ = 1 := by simp [Real.volume_Ioc]
  have hc_ne : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hc_le
  have hIoc_zero (b : ℝ) (hb : 0 ≤ b) : volume (A ∩ Ioc 0 b) = c * ENNReal.ofReal b := by
    rcases hb.eq_or_lt with rfl | hbpos
    · simp
    · have hpre : (b⁻¹ • · : ℝ → ℝ) ⁻¹' (A ∩ Ioc 0 1) = ((b⁻¹ * ·) ⁻¹' A) ∩ Ioc 0 b := by
        ext x
        simp only [mem_preimage, mem_inter_iff, mem_Ioc, smul_eq_mul]
        exact ⟨fun ⟨hxA, h1, h2⟩ ↦ ⟨hxA, (mul_pos_iff_of_pos_left (inv_pos.mpr hbpos)).mp h1,
          (inv_mul_le_iff₀ hbpos).mp h2 |>.trans_eq (mul_one b)⟩,
          fun ⟨hxA, h1, h2⟩ ↦ ⟨hxA, mul_pos (inv_pos.mpr hbpos) h1,
            (inv_mul_le_iff₀ hbpos).mpr (by linarith)⟩⟩
      have hvol := Measure.addHaar_preimage_smul (μ := (volume : Measure ℝ))
        (inv_ne_zero hbpos.ne') (A ∩ Ioc 0 1)
      rw [hpre, Module.finrank_self, pow_one, inv_inv, abs_of_pos hbpos,
        measure_congr ((hcone b⁻¹ (inv_pos.mpr hbpos)).inter EventuallyEqSet.rfl)] at hvol
      rw [hvol, mul_comm]
  have hmeas_eq : volume.restrict (A ∩ Ioi 0) = c • volume.restrict (Ioi 0) := by
    refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
    rw [Measure.restrict_apply measurableSet_Ioc, smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ioc]
    by_cases hb0 : b ≤ 0
    · have hem : Ioc a b ∩ Ioi 0 = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_Ioc, mem_Ioi, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, h2⟩, h3⟩; linarith
      have hem2 : Ioc a b ∩ (A ∩ Ioi 0) = ∅ := by
        rw [inter_left_comm, inter_comm (Ioc a b) (Ioi 0), ← inter_comm (Ioc a b) (Ioi 0), hem,
          inter_empty]
      rw [hem, hem2, measure_empty, mul_zero]
    · push Not at hb0
      by_cases ha0 : a ≤ 0
      · have heq : Ioc a b ∩ Ioi 0 = Ioc 0 b := by
          ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ioi]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith, h2⟩, h1⟩⟩
        rw [inter_comm (Ioc a b), inter_assoc, inter_comm (Ioi 0), heq, Real.volume_Ioc, sub_zero,
          hIoc_zero b hb0.le]
      · push Not at ha0
        have heq : Ioc a b ∩ Ioi 0 = Ioc a b := inter_eq_left.mpr fun _ hx ↦ ha0.trans hx.1
        rw [inter_comm (Ioc a b), inter_assoc, inter_comm (Ioi 0), heq, Real.volume_Ioc]
        have hunion : A ∩ Ioc 0 b = (A ∩ Ioc 0 a) ∪ (A ∩ Ioc a b) := by
          rw [← inter_union_distrib_left, Ioc_union_Ioc_eq_Ioc ha0.le hab.le]
        have hdisj : Disjoint (A ∩ Ioc 0 a) (A ∩ Ioc a b) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.2.not_gt h2.2.1
        have hadd := measure_union (μ := volume) hdisj (hA.inter measurableSet_Ioc)
        rw [← hunion, hIoc_zero b hb0.le, hIoc_zero a ha0.le] at hadd
        have hfin_a : c * ENNReal.ofReal a ≠ ⊤ :=
          ENNReal.mul_ne_top hc_ne ENNReal.ofReal_ne_top
        have hsum : c * ENNReal.ofReal b = c * ENNReal.ofReal a + c * ENNReal.ofReal (b - a) := by
          rw [← mul_add, ← ENNReal.ofReal_add ha0.le (sub_nonneg.mpr hab.le), add_sub_cancel]
        rw [hsum] at hadd
        exact (ENNReal.add_right_inj hfin_a).mp hadd.symm
  have hval := congrArg (fun μ : Measure ℝ ↦ μ (A ∩ Ioc 0 1)) hmeas_eq
  simp only [Measure.restrict_apply (hA.inter measurableSet_Ioc), smul_apply, smul_eq_mul] at hval
  have hinter1 : (A ∩ Ioc 0 1) ∩ (A ∩ Ioi 0) = A ∩ Ioc 0 1 :=
    inter_eq_left.mpr fun _ hx ↦ ⟨hx.1, hx.2.1⟩
  have hinter2 : (A ∩ Ioc 0 1) ∩ Ioi 0 = A ∩ Ioc 0 1 :=
    inter_eq_left.mpr fun _ hx ↦ hx.2.1
  rw [hinter1, hinter2] at hval
  have hsq : c.toReal = c.toReal * c.toReal := by
    have := congrArg ENNReal.toReal hval
    rwa [ENNReal.toReal_mul] at this
  have h01 : c = 0 ∨ c = 1 := by
    have hfac : c.toReal * (c.toReal - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · left; exact (ENNReal.toReal_eq_zero_iff c).mp h0 |>.resolve_right hc_ne
    · right
      have : c.toReal = 1 := by linarith
      rw [← ENNReal.ofReal_toReal hc_ne, this, ENNReal.ofReal_one]
  rcases h01 with hc0 | hc1
  · left
    have h0 := congrArg (fun μ : Measure ℝ ↦ μ univ) hmeas_eq
    simp only [Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_apply, smul_eq_mul,
      hc0, zero_mul] at h0
    exact h0
  · right
    have h1 := congrArg (fun μ : Measure ℝ ↦ μ (Ioi 0 \ A)) hmeas_eq
    simp only [Measure.restrict_apply (measurableSet_Ioi.diff hA), smul_apply, smul_eq_mul,
      hc1, one_mul] at h1
    have hem : (Ioi 0 \ A) ∩ (A ∩ Ioi 0) = ∅ := by
      ext x; simp only [mem_inter_iff, Set.mem_sdiff, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, hnot⟩, hxA, _⟩; exact hnot hxA
    have hself : (Ioi 0 \ A) ∩ Ioi 0 = Ioi 0 \ A := inter_eq_left.mpr sdiff_subset
    rw [hem, measure_empty, hself] at h1
    exact h1.symm

/-- **One-dimensional cone rigidity (`m = 0`)**: every measurable positive-dilation-invariant set
`C ⊂ ℝ¹` with `0 ∈ perimeterSupport ⊤ C` agrees a.e. with a half-line `{z | ⟪z, ν⟫ < 0}`. -/
theorem cone_ae_eq_halfSpace_fin_one {C : Set (EuclideanSpace ℝ (Fin 1))}
    (hC_meas : MeasurableSet C)
    (h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ perimeterSupport (⊤ : Opens _) C)
    (hcone : ∀ t : ℝ, 0 < t → ((t • ·) ⁻¹' C : Set _) =ᵐ[volume] C) :
    ∃ ν : EuclideanSpace ℝ (Fin 1), ‖ν‖ = 1 ∧
      C =ᵐ[volume] {z : EuclideanSpace ℝ (Fin 1) | ⟪z, ν⟫ < 0} := by
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  have he_mp : MeasurePreserving e volume volume := e.measurePreserving
  have he_symm_mp : MeasurePreserving e.symm volume volume := e.symm.measurePreserving
  let A : Set ℝ := e ⁻¹' C
  have hA_meas : MeasurableSet A := hC_meas.preimage e.continuous.measurable
  have hA_cone : ∀ t : ℝ, 0 < t → ((t * ·) ⁻¹' A : Set ℝ) =ᵐ[volume] A := fun t ht ↦ by
    have hpre : ((t * ·) ⁻¹' A : Set ℝ) = e ⁻¹' ((t • ·) ⁻¹' C) := by
      ext r
      change e (t * r) ∈ C ↔ t • e r ∈ C
      rw [← smul_eq_mul, map_smul]
    rw [hpre]
    exact he_mp.quasiMeasurePreserving.preimage_ae_eq (hcone t ht)
  have hpos := real_cone_empty_or_full_Ioi hA_meas hA_cone
  have hneg_cone : ∀ t : ℝ, 0 < t → ((t * ·) ⁻¹' (Neg.neg ⁻¹' A) : Set ℝ) =ᵐ[volume]
      (Neg.neg ⁻¹' A) := fun t ht ↦ by
    have hpre : ((t * ·) ⁻¹' (Neg.neg ⁻¹' A) : Set ℝ) = Neg.neg ⁻¹' ((t * ·) ⁻¹' A) := by
      ext r; simp [mul_neg]
    rw [hpre]
    exact (Measure.measurePreserving_neg volume).quasiMeasurePreserving.preimage_ae_eq
      (hA_cone t ht)
  have hneg0 := real_cone_empty_or_full_Ioi (hA_meas.preimage measurable_neg) hneg_cone
  have hneg : volume (A ∩ Iio 0) = 0 ∨ volume (Iio 0 \ A) = 0 := by
    have hmap_Iio (S : Set ℝ) : volume (Neg.neg ⁻¹' S) = volume S :=
      (Measure.measurePreserving_neg volume).measure_preimage_emb
        (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding S
    rcases hneg0 with h1 | h2
    · left
      have heq : Neg.neg ⁻¹' (A ∩ Iio 0) = (Neg.neg ⁻¹' A) ∩ Ioi 0 := by
        ext r; simp [mem_Ioi]
      rw [← hmap_Iio, heq]; exact h1
    · right
      have heq : Neg.neg ⁻¹' (Iio 0 \ A) = Ioi 0 \ (Neg.neg ⁻¹' A) := by
        ext r; simp [mem_Ioi]
      rw [← hmap_Iio, heq]; exact h2
  have h0_vol : volume ({(0 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
  have he1_norm : ‖e 1‖ = 1 := by rw [e.norm_map, norm_one]
  have hinner_e (z : EuclideanSpace ℝ (Fin 1)) : ⟪z, e 1⟫ = e.symm z := by
    rw [← e.symm.inner_map_map, e.symm_apply_apply]; simp
  rcases hpos with hp0 | hp1 <;> rcases hneg with hm0 | hm1
  · exfalso
    have hA0 : volume A = 0 := by
      have hsub : A ⊆ (A ∩ Ioi 0) ∪ (A ∩ Iio 0) ∪ {0} := fun r hr ↦ by
        rcases lt_trichotomy r 0 with hlt | rfl | hgt
        · exact Or.inl (Or.inr ⟨hr, hlt⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inl ⟨hr, hgt⟩)
      exact measure_mono_null hsub (measure_union_null (measure_union_null hp0 hm0) h0_vol)
    have hC0 : volume C = 0 := by
      rw [← he_mp.measure_preimage hC_meas.nullMeasurableSet]; exact hA0
    exact (measure_mono_null inter_subset_left hC0) ▸ (h0.2 1 one_pos).1.ne' |> fun h ↦ h rfl
  · refine ⟨e 1, he1_norm, ?_⟩
    have hA_ae : A =ᵐ[volume] Iio 0 := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun r ⟨hrA, hrn⟩ ↦ ?_) (measure_union_null hp0 h0_vol), hm1⟩
      rcases lt_trichotomy r 0 with hlt | rfl | hgt
      · exact (hrn hlt).elim
      · exact Or.inr rfl
      · exact Or.inl ⟨hrA, hgt⟩
    have hpre_eq : e.symm ⁻¹' Iio 0 = {z : EuclideanSpace ℝ (Fin 1) | ⟪z, e 1⟫ < 0} := by
      ext z; simp [hinner_e]
    have hC_eq : C = e.symm ⁻¹' A := by ext z; simp [A]
    rw [hC_eq, ← hpre_eq]
    exact he_symm_mp.quasiMeasurePreserving.preimage_ae_eq hA_ae
  · refine ⟨-(e 1), by rw [norm_neg, he1_norm], ?_⟩
    have hA_ae : A =ᵐ[volume] Ioi 0 := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun r ⟨hrA, hrn⟩ ↦ ?_) (measure_union_null hm0 h0_vol), hp1⟩
      rcases lt_trichotomy r 0 with hlt | rfl | hgt
      · exact Or.inl ⟨hrA, hlt⟩
      · exact Or.inr rfl
      · exact (hrn hgt).elim
    have hpre_eq : e.symm ⁻¹' Ioi 0 = {z : EuclideanSpace ℝ (Fin 1) | ⟪z, -(e 1)⟫ < 0} := by
      ext z; simp [inner_neg_right, hinner_e]
    have hC_eq : C = e.symm ⁻¹' A := by ext z; simp [A]
    rw [hC_eq, ← hpre_eq]
    exact he_symm_mp.quasiMeasurePreserving.preimage_ae_eq hA_ae
  · exfalso
    have hA1 : volume Aᶜ = 0 := by
      have hsub : Aᶜ ⊆ (Ioi 0 \ A) ∪ (Iio 0 \ A) ∪ {0} := fun r hr ↦ by
        rcases lt_trichotomy r 0 with hlt | rfl | hgt
        · exact Or.inl (Or.inr ⟨hlt, hr⟩)
        · exact Or.inr rfl
        · exact Or.inl (Or.inl ⟨hgt, hr⟩)
      exact measure_mono_null hsub (measure_union_null (measure_union_null hp1 hm1) h0_vol)
    have hC1 : volume Cᶜ = 0 := by
      rw [← he_mp.measure_preimage hC_meas.compl.nullMeasurableSet]; exact hA1
    have hsubB : ball (0 : EuclideanSpace ℝ (Fin 1)) 1 \ C ⊆ Cᶜ := fun _ hx ↦ hx.2
    exact (measure_mono_null hsubB hC1) ▸ (h0.2 1 one_pos).2.ne' |> fun h ↦ h rfl

end FinOneCone

/-! ### Section 3: Cylinder Splitting and Cone Smoothness from Lower-Dimensional Rigidity -/

section ConeDimensionReduction

variable {m : ℕ}

/-- **Cylinder splitting of tangent cones of cones**: if `C` and `T` are positive-dilation-invariant
sets in `ℝ^{m+1}` and `T` is the `L¹_loc` limit of blow-ups `(r_k • ·)⁻¹' ((· + z₀)⁻¹' C)` along
`r_k → 0⁺`, then `T` is translation-invariant along `z₀`. -/
theorem exists_cylinder_tangentCone_of_cone
    {C T : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hC_cone : ∀ t : ℝ, 0 < t → ((t • ·) ⁻¹' C : Set _) =ᵐ[volume] C)
    (hT_cone : ∀ t : ℝ, 0 < t → ((t • ·) ⁻¹' T : Set _) =ᵐ[volume] T)
    {z₀ : EuclideanSpace ℝ (Fin (m + 1))} {rseq : ℕ → ℝ}
    (hr_pos : ∀ k, 0 < rseq k) (hr_lim : Tendsto rseq atTop (𝓝 0))
    (hconv : ∀ K : Set (EuclideanSpace ℝ (Fin (m + 1))), IsCompact K →
      Tendsto (fun k ↦ volume ((((rseq k • ·) ⁻¹' ((· + z₀) ⁻¹' C)) ∆ T) ∩ K)) atTop (𝓝 0))
    (s : ℝ) :
    ((· + s • z₀) ⁻¹' T : Set _) =ᵐ[volume] T := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let Ck : ℕ → Set E := fun k ↦ (rseq k • ·) ⁻¹' ((· + z₀) ⁻¹' C)
  have hball_zero (R : ℝ) (hR : 0 < R) :
      volume ((((· + s • z₀) ⁻¹' T) ∆ T) ∩ ball 0 R) = 0 := by
    let R₁ : ℝ := R + |s| * ‖z₀‖ + 1
    let R₂ : ℝ := 2 * R + 1
    have hlim1 : Tendsto (fun k ↦ volume ((Ck k ∆ T) ∩ closedBall 0 R₁)) atTop (𝓝 0) :=
      hconv (closedBall 0 R₁) (isCompact_closedBall 0 R₁)
    have hlim2 : Tendsto (fun k ↦ ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) *
        volume ((Ck k ∆ T) ∩ closedBall 0 R₂)) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((2 : ℝ) ^ (m + 1)))
        (hconv (closedBall 0 R₂) (isCompact_closedBall 0 R₂)) (Or.inr ENNReal.ofReal_ne_top)
      rwa [mul_zero] at h
    have hlam_lim : Tendsto (fun k ↦ 1 + rseq k * s) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hr_lim.mul_const s)
    have hev_le : ∀ᶠ k in atTop,
        volume ((((· + s • z₀) ⁻¹' T) ∆ T) ∩ ball 0 R) ≤
          volume ((Ck k ∆ T) ∩ closedBall 0 R₁) +
          ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * volume ((Ck k ∆ T) ∩ closedBall 0 R₂) := by
      filter_upwards [hlam_lim.eventually (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
        (by norm_num : (1 : ℝ) < 2))] with k ⟨hlam_lo, hlam_hi⟩
      let lam : ℝ := 1 + rseq k * s
      have hlam_pos : 0 < lam := by linarith
      have hshift_eq : ((· + s • z₀) ⁻¹' Ck k : Set E) =ᵐ[volume] ((lam⁻¹ • ·) ⁻¹' Ck k) := by
        have h1 : ((· + s • z₀) ⁻¹' Ck k : Set E) =
            (fun x : E ↦ rseq k • x + lam • z₀) ⁻¹' C := by
          ext x
          simp only [Ck, mem_preimage, smul_add, add_smul, one_smul, lam, mul_smul]
          abel_nf
        have h2 : ((lam⁻¹ • ·) ⁻¹' Ck k : Set E) =
            (fun x : E ↦ rseq k • x + lam • z₀) ⁻¹' ((lam⁻¹ • ·) ⁻¹' C) := by
          ext x
          simp only [Ck, mem_preimage, smul_add, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul,
            mul_comm (lam⁻¹) (rseq k)]
        rw [h1, h2]
        have hqmp : QuasiMeasurePreserving (fun x : E ↦ rseq k • x + lam • z₀) volume volume := by
          have hsm : QuasiMeasurePreserving (rseq k • · : E → E) volume volume :=
            ⟨(continuous_const_smul (rseq k)).measurable.aemeasurable,
              Measure.AbsolutelyContinuous.mk fun S hS hS0 ↦ by
                rw [Measure.map_apply (continuous_const_smul (rseq k)).measurable hS,
                  Measure.addHaar_preimage_smul volume (hr_pos k).ne', hS0, mul_zero]⟩
          exact (measurePreserving_add_right volume (lam • z₀)).quasiMeasurePreserving.comp hsm
        exact hqmp.preimage_ae_eq (hC_cone lam⁻¹ (inv_pos.mpr hlam_pos)).symm
      have hT_scale : ((lam⁻¹ • ·) ⁻¹' T : Set E) =ᵐ[volume] T :=
        hT_cone lam⁻¹ (inv_pos.mpr hlam_pos)
      let A1 : Set E := (· + s • z₀) ⁻¹' (T ∆ Ck k)
      let A2 : Set E := ((· + s • z₀) ⁻¹' Ck k) ∆ ((lam⁻¹ • ·) ⁻¹' Ck k)
      let A3 : Set E := (lam⁻¹ • ·) ⁻¹' (Ck k ∆ T)
      let A4 : Set E := ((lam⁻¹ • ·) ⁻¹' T) ∆ T
      have hsub : (((· + s • z₀) ⁻¹' T) ∆ T) ∩ ball 0 R ⊆
          (A1 ∩ ball 0 R) ∪ (A2 ∩ ball 0 R) ∪ (A3 ∩ ball 0 R) ∪ (A4 ∩ ball 0 R) := by
        intro x ⟨hx, hxR⟩
        have htri : x ∈ A1 ∪ A2 ∪ A3 ∪ A4 := by
          have h1 := symmDiff_triangle ((· + s • z₀) ⁻¹' T) ((· + s • z₀) ⁻¹' Ck k) T hx
          rcases h1 with ha | hb
          · exact Or.inl (Or.inl (Or.inl ha))
          · have h2 := symmDiff_triangle ((· + s • z₀) ⁻¹' Ck k) ((lam⁻¹ • ·) ⁻¹' Ck k) T hb
            rcases h2 with hc | hd
            · exact Or.inl (Or.inl (Or.inr hc))
            · have h3 := symmDiff_triangle ((lam⁻¹ • ·) ⁻¹' Ck k) ((lam⁻¹ • ·) ⁻¹' T) T hd
              rcases h3 with he | hf
              · exact Or.inl (Or.inr he)
              · exact Or.inr hf
        rcases htri with ((h1 | h2) | h3) | h4
        · exact Or.inl (Or.inl (Or.inl ⟨h1, hxR⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨h2, hxR⟩))
        · exact Or.inl (Or.inr ⟨h3, hxR⟩)
        · exact Or.inr ⟨h4, hxR⟩
      have hterm2 : volume (A2 ∩ ball 0 R) = 0 :=
        measure_mono_null inter_subset_left (ae_eq_set.mp hshift_eq |> fun h ↦ by
          dsimp only [A2]; rw [symmDiff_def]; exact measure_union_null h.1 h.2)
      have hterm4 : volume (A4 ∩ ball 0 R) = 0 :=
        measure_mono_null inter_subset_left (ae_eq_set.mp hT_scale |> fun h ↦ by
          dsimp only [A4]; rw [symmDiff_def]; exact measure_union_null h.1 h.2)
      have hterm1 : volume (A1 ∩ ball 0 R) ≤
          volume ((Ck k ∆ T) ∩ closedBall 0 R₁) := by
        have hsub1 : A1 ∩ ball 0 R ⊆
            (· + s • z₀) ⁻¹' ((Ck k ∆ T) ∩ closedBall 0 R₁) := by
          rintro x ⟨hx, hxR⟩
          refine ⟨symmDiff_comm T (Ck k) ▸ hx, ?_⟩
          rw [mem_closedBall_zero_iff]
          rw [mem_ball_zero_iff] at hxR
          calc ‖x + s • z₀‖ ≤ ‖x‖ + ‖s • z₀‖ := norm_add_le _ _
            _ = ‖x‖ + |s| * ‖z₀‖ := by rw [norm_smul, Real.norm_eq_abs]
            _ ≤ R₁ := by dsimp only [R₁]; linarith
        calc volume (A1 ∩ ball 0 R)
            ≤ volume ((· + s • z₀) ⁻¹' ((Ck k ∆ T) ∩ closedBall 0 R₁)) := measure_mono hsub1
          _ = volume ((Ck k ∆ T) ∩ closedBall 0 R₁) :=
              (measurePreserving_add_right volume (s • z₀)).measure_preimage_emb
                (Homeomorph.addRight (s • z₀)).toMeasurableEquiv.measurableEmbedding _
      have hterm3 : volume (A3 ∩ ball 0 R) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * volume ((Ck k ∆ T) ∩ closedBall 0 R₂) := by
        have hsub3 : A3 ∩ ball 0 R ⊆
            (lam⁻¹ • ·) ⁻¹' ((Ck k ∆ T) ∩ closedBall 0 R₂) := by
          rintro x ⟨hx, hxR⟩
          refine ⟨hx, ?_⟩
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
          rw [mem_ball_zero_iff] at hxR
          have hinv_le : lam⁻¹ ≤ 2 :=
            (inv_le_comm₀ hlam_pos zero_lt_two).mpr (by linarith)
          have hmul : lam⁻¹ * ‖x‖ ≤ 2 * R :=
            mul_le_mul hinv_le hxR.le (norm_nonneg x) zero_le_two
          dsimp only [R₂]; linarith
        calc volume (A3 ∩ ball 0 R)
            ≤ volume ((lam⁻¹ • ·) ⁻¹' ((Ck k ∆ T) ∩ closedBall 0 R₂)) := measure_mono hsub3
          _ = ENNReal.ofReal (|lam| ^ (m + 1)) * volume ((Ck k ∆ T) ∩ closedBall 0 R₂) := by
              rw [Measure.addHaar_preimage_smul volume (inv_ne_zero hlam_pos.ne'),
                finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_pow]
          _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * volume ((Ck k ∆ T) ∩ closedBall 0 R₂) := by
              refine mul_le_mul_of_nonneg_right ?_ bot_le
              rw [abs_of_pos hlam_pos]
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hlam_pos.le hlam_hi.le _)
      calc volume ((((· + s • z₀) ⁻¹' T) ∆ T) ∩ ball 0 R)
          ≤ volume (A1 ∩ ball 0 R) + volume (A2 ∩ ball 0 R) +
            volume (A3 ∩ ball 0 R) + volume (A4 ∩ ball 0 R) :=
            (measure_mono hsub).trans (by
              calc volume ((A1 ∩ ball 0 R) ∪ (A2 ∩ ball 0 R) ∪ (A3 ∩ ball 0 R) ∪ (A4 ∩ ball 0 R))
                  ≤ volume ((A1 ∩ ball 0 R) ∪ (A2 ∩ ball 0 R) ∪ (A3 ∩ ball 0 R)) +
                    volume (A4 ∩ ball 0 R) := measure_union_le _ _
                _ ≤ volume ((A1 ∩ ball 0 R) ∪ (A2 ∩ ball 0 R)) + volume (A3 ∩ ball 0 R) +
                    volume (A4 ∩ ball 0 R) := add_le_add (measure_union_le _ _) le_rfl
                _ ≤ volume (A1 ∩ ball 0 R) + volume (A2 ∩ ball 0 R) + volume (A3 ∩ ball 0 R) +
                    volume (A4 ∩ ball 0 R) :=
                    add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl)
        _ ≤ volume ((Ck k ∆ T) ∩ closedBall 0 R₁) +
            ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * volume ((Ck k ∆ T) ∩ closedBall 0 R₂) := by
            rw [hterm2, hterm4, add_zero, add_zero]
            exact add_le_add hterm1 hterm3
    have hsum_lim : Tendsto (fun k ↦ volume ((Ck k ∆ T) ∩ closedBall 0 R₁) +
        ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * volume ((Ck k ∆ T) ∩ closedBall 0 R₂))
        atTop (𝓝 0) := by
      simpa using hlim1.add hlim2
    exact le_antisymm (ge_of_tendsto hsum_lim hev_le) bot_le
  have hsymm_zero : volume (((· + s • z₀) ⁻¹' T) ∆ T) = 0 := by
    have hunion : (((· + s • z₀) ⁻¹' T) ∆ T) =
        ⋃ n : ℕ, (((· + s • z₀) ⁻¹' T) ∆ T) ∩ ball 0 ((n : ℝ) + 1) := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_ball_zero_iff]
      constructor
      · intro hx; obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖; exact ⟨n, hx, by linarith⟩
      · rintro ⟨_, hx, _⟩; exact hx
    rw [hunion]
    exact measure_iUnion_null fun n ↦ hball_zero ((n : ℝ) + 1) (by positivity)
  exact ae_eq_set.mpr
    ⟨measure_mono_null (subset_union_left.trans (by rw [← symmDiff_def])) hsymm_zero,
      measure_mono_null (subset_union_right.trans (by rw [← symmDiff_def])) hsymm_zero⟩

/-- **Smoothness away from `0` from lower-dimensional cone rigidity (`m ≥ 1`)**: if every global
perimeter minimizing cone in `ℝᵐ` is a.e. a half-space, then every global perimeter minimizing cone
`C ⊂ ℝ^{m+1}` with `0 ∈ perimeterSupport ⊤ C` is an `IsSmoothMinimalCone`. -/
theorem isSmoothMinimalCone_of_lower_dim_cone_rigidity (hm : 1 ≤ m)
    (hlower : ∀ D : Set (EuclideanSpace ℝ (Fin m)),
      MeasurableSet D → IsPerimeterMinimizerOn (⊤ : Opens _) D →
      (0 : EuclideanSpace ℝ (Fin m)) ∈ perimeterSupport (⊤ : Opens _) D →
      (∀ t : ℝ, 0 < t → ((t • ·) ⁻¹' D : Set _) =ᵐ[volume] D) →
      ∃ w : EuclideanSpace ℝ (Fin m), ‖w‖ = 1 ∧
        D =ᵐ[volume] {y : EuclideanSpace ℝ (Fin m) | ⟪y, w⟫ < 0})
    {C : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hC_min : IsPerimeterMinimizerOn (⊤ : Opens _) C)
    (h0 : (0 : EuclideanSpace ℝ (Fin (m + 1))) ∈ perimeterSupport (⊤ : Opens _) C)
    (hcone : ∀ t : ℝ, 0 < t → ((t • ·) ⁻¹' C : Set _) =ᵐ[volume] C) :
    IsSmoothMinimalCone C := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  refine ⟨hC_min, h0, hcone, fun z₀ hz₀ hz₀0 ↦ ?_⟩
  have hdim : 2 ≤ finrank ℝ E := by rw [finrank_euclideanSpace_fin]; omega
  let rseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hr_pos : ∀ k, 0 < rseq k := fun k ↦ inv_pos.mpr (by positivity)
  have hr_lim : Tendsto rseq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨T, hT_meas, hT_min, hT0, _, hT_cone, φ, hφ_mono, hT_conv⟩ :=
    exists_tangentCone_of_mem_perimeterSupport hdim hC_min hz₀ hr_pos hr_lim
  let e : E := ‖z₀‖⁻¹ • z₀
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₀0)]
  have hT_inv : ∀ t : ℝ, ((· + t • e) ⁻¹' T : Set E) =ᵐ[volume] T := fun t ↦ by
    have heq : t • e = (t * ‖z₀‖⁻¹) • z₀ := by rw [smul_smul]
    rw [heq]
    exact exists_cylinder_tangentCone_of_cone hcone hT_cone (fun k ↦ hr_pos (φ k))
      (hr_lim.comp hφ_mono.tendsto_atTop) hT_conv (t * ‖z₀‖⁻¹)
  obtain ⟨F, hF_meas, hT_cyl⟩ :=
    exists_cylinderSet_ae_eq_of_forall_add_smul he hT_meas.nullMeasurableSet hT_inv
  have hcyl_min : IsPerimeterMinimizerOn (⊤ : Opens E) (cylinderSet e he F) :=
    hT_min.congr_ae (by simpa [Measure.restrict_univ] using hT_cyl)
  have hcyl_0 : (0 : E) ∈ perimeterSupport (⊤ : Opens E) (cylinderSet e he F) := by
    rwa [← perimeterSupport_congr_ae (Ω := (⊤ : Opens E))
      (by simpa [Measure.restrict_univ] using hT_cyl)]
  have hcyl_cone (t : ℝ) (ht : 0 < t) :
      ((t • ·) ⁻¹' cylinderSet e he F : Set E) =ᵐ[volume] cylinderSet e he F := by
    have hqmp : QuasiMeasurePreserving (t • · : E → E) volume volume :=
      ⟨(continuous_const_smul t).measurable.aemeasurable,
        Measure.AbsolutelyContinuous.mk fun S hS hS0 ↦ by
          rw [Measure.map_apply (continuous_const_smul t).measurable hS,
            Measure.addHaar_preimage_smul volume ht.ne', hS0, mul_zero]⟩
    exact (hqmp.preimage_ae_eq hT_cyl.symm).trans ((hT_cone t ht).trans hT_cyl)
  have hF_min : IsPerimeterMinimizerOn (⊤ : Opens (ℝ ∙ e)ᗮ) F :=
    isPerimeterMinimizerOn_of_isPerimeterMinimizerOn_cylinderSet he hF_meas.nullMeasurableSet
      hcyl_min
  have hF0 : (0 : (ℝ ∙ e)ᗮ) ∈ perimeterSupport (⊤ : Opens (ℝ ∙ e)ᗮ) F :=
    zero_mem_perimeterSupport_of_cylinderSet he hF_meas.nullMeasurableSet hcyl_0
  have hF_cone (t : ℝ) (ht : 0 < t) : ((t • ·) ⁻¹' F : Set (ℝ ∙ e)ᗮ) =ᵐ[volume] F :=
    ae_eq_preimage_smul_of_cylinderSet he (hcyl_cone t ht)
  -- Transfer `F ⊆ (ℝ ∙ e)ᗮ` to `D ⊆ EuclideanSpace ℝ (Fin m)` via a linear isometry equivalence.
  have hfin_orth : finrank ℝ (ℝ ∙ e)ᗮ = m := by
    have he_ne : e ≠ 0 := fun h0 ↦ by simp [h0] at he
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ e)
    rw [finrank_span_singleton he_ne, finrank_euclideanSpace_fin] at hsum
    omega
  let eOrth : (ℝ ∙ e)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    ((stdOrthonormalBasis ℝ (ℝ ∙ e)ᗮ).reindex (finCongr hfin_orth)).repr
  let D : Set (EuclideanSpace ℝ (Fin m)) := eOrth.symm ⁻¹' F
  have hD_meas : MeasurableSet D := hF_meas.preimage eOrth.symm.continuous.measurable
  have hD_min : IsPerimeterMinimizerOn (⊤ : Opens _) D := by
    have h := hF_min.preimage_lie eOrth.symm eOrth.symm.measurePreserving
    have htop : (⟨eOrth.symm ⁻¹' (⊤ : Opens (ℝ ∙ e)ᗮ),
        (⊤ : Opens (ℝ ∙ e)ᗮ).isOpen.preimage eOrth.symm.continuous⟩ :
        Opens (EuclideanSpace ℝ (Fin m))) = ⊤ := by
      ext x; simp
    rwa [htop] at h
  have hD0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ perimeterSupport (⊤ : Opens _) D := by
    refine ⟨trivial, fun r hr ↦ ?_⟩
    have hemb := eOrth.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hpre1 : D ∩ ball (0 : EuclideanSpace ℝ (Fin m)) r =
        eOrth.symm ⁻¹' (F ∩ ball (0 : (ℝ ∙ e)ᗮ) r) := by
      ext y; simp [D, mem_ball, dist_eq_norm]
    have hpre2 : ball (0 : EuclideanSpace ℝ (Fin m)) r \ D =
        eOrth.symm ⁻¹' (ball (0 : (ℝ ∙ e)ᗮ) r \ F) := by
      ext y; simp [D, mem_ball, dist_eq_norm]
    rw [hpre1, hpre2, eOrth.symm.measurePreserving.measure_preimage_emb hemb,
      eOrth.symm.measurePreserving.measure_preimage_emb hemb]
    exact hF0.2 r hr
  have hD_cone (t : ℝ) (ht : 0 < t) : ((t • ·) ⁻¹' D : Set _) =ᵐ[volume] D := by
    have hpre : ((t • ·) ⁻¹' D : Set _) = eOrth.symm ⁻¹' ((t • ·) ⁻¹' F) := by
      ext y; simp [D, map_smul]
    rw [hpre]
    exact eOrth.symm.measurePreserving.quasiMeasurePreserving.preimage_ae_eq (hF_cone t ht)
  obtain ⟨w', hw', hD_ae⟩ := hlower D hD_meas hD_min hD0 hD_cone
  let w : (ℝ ∙ e)ᗮ := eOrth.symm w'
  have hF_ae : F =ᵐ[volume] {y : (ℝ ∙ e)ᗮ | ⟪y, w⟫ < 0} := by
    have hF_eq : F = eOrth ⁻¹' D := by ext y; simp [D]
    have hH_eq : eOrth ⁻¹' {y : EuclideanSpace ℝ (Fin m) | ⟪y, w'⟫ < 0} =
        {y : (ℝ ∙ e)ᗮ | ⟪y, w⟫ < 0} := by
      ext y
      simp only [mem_preimage, mem_ofPred_eq, w]
      rw [← eOrth.symm.inner_map_map, eOrth.symm_apply_apply]
    rw [hF_eq, ← hH_eq]
    exact eOrth.measurePreserving.quasiMeasurePreserving.preimage_ae_eq hD_ae
  have hT_half : T =ᵐ[volume] {z : E | ⟪z, (w : E)⟫ < 0} :=
    hT_cyl.trans (cylinderSet_ae_eq_setOf_inner_lt he hF_ae)
  have hw_norm : ‖(w : E)‖ = 1 := by
    change ‖w‖ = 1
    rw [eOrth.symm.norm_map, hw']
  have hconv_half : ∀ R > 0, Tendsto (fun k ↦ volume
      ((((rseq (φ k) • ·) ⁻¹' ((· + z₀) ⁻¹' C)) ∆ {z : E | ⟪z, (w : E)⟫ < 0}) ∩ ball 0 R))
      atTop (𝓝 0) := fun R hR ↦ by
    have hcongr (k : ℕ) : volume ((((rseq (φ k) • ·) ⁻¹' ((· + z₀) ⁻¹' C)) ∆
          {z : E | ⟪z, (w : E)⟫ < 0}) ∩ ball 0 R) =
        volume ((((rseq (φ k) • ·) ⁻¹' ((· + z₀) ⁻¹' C)) ∆ T) ∩ ball 0 R) := by
      exact measure_congr
        ((EventuallyEqSet.symmDiff EventuallyEqSet.rfl hT_half.symm).inter EventuallyEqSet.rfl)
    simp_rw [hcongr]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hT_conv (closedBall 0 R) (isCompact_closedBall 0 R))
      (fun _ ↦ bot_le)
      (fun k ↦ measure_mono (inter_subset_inter_right _ ball_subset_closedBall))
  obtain ⟨c, hbase, _, hfn0, _⟩ := exists_smoothMinimalChart_of_halfSpace_tangentCone hm hC_min hz₀
    hw_norm (fun k ↦ hr_pos (φ k)) (hr_lim.comp hφ_mono.tendsto_atTop) hconv_half
  refine ⟨c, ?_⟩
  have hmap0 : c.map 0 = z₀ := by
    have hgi0 : graphImmersion c.fn 0 = 0 := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [graphImmersion_last, hfn0]
      · simp [graphImmersion_castSucc]
    rw [SmoothMinimalChart.map_eq, hgi0, map_zero, smul_zero, add_zero, hbase]
  rw [← hmap0]
  exact c.map_mem_openDom (mem_ball_self c.radius_pos)

end ConeDimensionReduction

end TauCeti
