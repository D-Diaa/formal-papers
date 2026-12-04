/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BonnetMyers
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic

import PaperLib.Geometry.Riemannian.ParallelSplitting
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Compact
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
import TauCeti.Geometry.Manifold.Riemannian.Homogeneous
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.Completeness
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# The Cheeger–Gromoll Splitting Theorem

Pure-formalization under standard Lean axioms of the **Cheeger–Gromoll Splitting Theorem**
(Cheeger–Gromoll 1971, *J. Diff. Geom.* 6, 119–128): every complete, connected, Hausdorff,
boundaryless smooth Riemannian manifold `(M, g)` of dimension `n + 1` with `Ric ≥ 0` containing a
geodesic line splits smoothly and isometrically as `ℝ × N` with `(N, g_N)` complete, connected,
`n`-dimensional, and having `Ric ≥ 0`.

## Main declarations
* `TauCeti.IsGeodesicLine`, `isGeodesicLine_iff`, `IsGeodesicLine.{riemannianEDist_eq, injective,
  reverse, shift, map_riemannianIsometry, not_compactSpace, isometry, dist_eq, isGeodesicCurve,
  norm_curveVelocity}`, `isGeodesicLine_comp_riemannianIsometry_iff`, `isGeodesicLine_real_id`,
  `isGeodesicLine_prod_left`, `not_exists_isGeodesicLine_of_ricciTensor_ge`: proved in Lean with
  standard axioms, geodesic-line API and Bonnet–Myers obstruction.
* `TauCeti.cheegerGromoll_splitting`: pure-proof under standard Lean axioms of the Cheeger–Gromoll
  splitting theorem.
* `TauCeti.ricciTensor_eq_zero_of_splitting`,
  `TauCeti.not_exists_isGeodesicLine_of_ricciTensor_pos_of_splitting`,
  `TauCeti.exists_riemannianIsometry_real_of_finrank_eq_one_of_splitting`,
  `TauCeti.curvatureTensor_eq_zero_of_finrank_eq_two_of_splitting`,
  `TauCeti.ricciTensor_eq_zero_of_finrank_eq_two_of_splitting`: consequences in Lean with standard
  axioms of a
  product splitting `ℝ × N ≃ M`.
* `TauCeti.cheegerGromoll_splitting_corollaries`: proved under standard Lean axioms, headline
  bundle combining all five
  unconditional splitting consequences.
* `TauCeti.euclideanSplittingIsometry`, `TauCeti.cheegerGromoll_witness_euclideanSpace`,
  `TauCeti.cheegerGromoll_witness_cylinder_sphere`: proved under standard Lean axioms, base-case
  witnesses.
* `TauCeti.UpperHalfSpace.{verticalGeodesicLine, isGeodesicLine_verticalGeodesicLine,
  cheegerGromoll_sharpness_hyperbolicPlane}`, `TauCeti.cheegerGromoll_sharpness_sphere`: proved in
  standard Lean axioms, hypothesis-sharpness counterexamples.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open TauCeti.Manifold
open scoped ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti

/-! ### 1. Geodesic lines and (under standard Lean axioms) obstructions -/

section GeodesicLineBasic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- A curve `γ : ℝ → M` is a **geodesic line** in a Riemannian manifold `(M, g)` if it realizes
the intrinsic Riemannian extended distance globally for all parameter values:
`riemannianEDist I (γ s) (γ t) = ENNReal.ofReal |s - t|` for all `s, t : ℝ`. -/
def IsGeodesicLine (γ : ℝ → M) : Prop :=
  ∀ s t : ℝ, riemannianEDist I (γ s) (γ t) = ENNReal.ofReal |s - t|

/-- Definitional characterization of a geodesic line via `riemannianEDist`. -/
theorem isGeodesicLine_iff {γ : ℝ → M} :
    IsGeodesicLine I γ ↔ ∀ s t : ℝ, riemannianEDist I (γ s) (γ t) = ENNReal.ofReal |s - t| :=
  Iff.rfl

/-- A geodesic line realizes the intrinsic Riemannian extended distance between any two points on
the curve. -/
theorem IsGeodesicLine.riemannianEDist_eq {γ : ℝ → M} (hγ : IsGeodesicLine I γ) (s t : ℝ) :
    riemannianEDist I (γ s) (γ t) = ENNReal.ofReal |s - t| :=
  hγ s t

/-- Every geodesic line is injective. -/
theorem IsGeodesicLine.injective {γ : ℝ → M} (hγ : IsGeodesicLine I γ) : Function.Injective γ := by
  intro s t hst
  have h0 : ENNReal.ofReal |s - t| = 0 := by rw [← hγ s t, hst, riemannianEDist_self]
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp h0) (abs_nonneg _)))

/-- Reversing the parametrization of a geodesic line yields a geodesic line. -/
theorem IsGeodesicLine.reverse {γ : ℝ → M} (hγ : IsGeodesicLine I γ) :
    IsGeodesicLine I (fun t : ℝ ↦ γ (-t)) := fun s t ↦ by
  rw [hγ (-s) (-t), show -s - -t = -(s - t) by ring, abs_neg]

/-- Translating the parameter of a geodesic line yields a geodesic line. -/
theorem IsGeodesicLine.shift {γ : ℝ → M} (hγ : IsGeodesicLine I γ) (c : ℝ) :
    IsGeodesicLine I (fun t : ℝ ↦ γ (t + c)) := fun s t ↦ by
  rw [hγ (s + c) (t + c), show s + c - (t + c) = s - t by ring]

/-- A smooth Riemannian isometry preserves and reflects geodesic lines. -/
@[simp]
theorem isGeodesicLine_comp_riemannianIsometry_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) {γ : ℝ → M} :
    IsGeodesicLine J (Φ ∘ γ) ↔ IsGeodesicLine I γ := by
  simp only [isGeodesicLine_iff, Function.comp_apply, Φ.riemannianEDist_eq]

/-- Pushing a geodesic line forward along a smooth Riemannian isometry yields a geodesic line. -/
theorem IsGeodesicLine.map_riemannianIsometry
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry I J M N) {γ : ℝ → M} (hγ : IsGeodesicLine I γ) :
    IsGeodesicLine J (Φ ∘ γ) :=
  (isGeodesicLine_comp_riemannianIsometry_iff Φ).mpr hγ

/-- Any Hausdorff `C¹` Riemannian manifold containing a geodesic line is noncompact. -/
theorem IsGeodesicLine.not_compactSpace [T2Space M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} (hγ : IsGeodesicLine I γ) : ¬ CompactSpace M := by
  intro hcomp
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  have hcov : (univ : Set M) ⊆ ⋃ x ∈ (univ : Set M), Metric.eball x 1 := fun x _ ↦
    mem_biUnion (mem_univ x) (Metric.mem_eball_self zero_lt_one)
  obtain ⟨s, -, hs_fin, hs⟩ := isCompact_univ.elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_eball) hcov
  classical
  let sFin := hs_fin.toFinset.filter fun x ↦ edist (γ 0) x < ⊤
  let R : ℝ := ∑ x ∈ sFin, (edist (γ 0) x).toReal + 1
  have hR_nn : 0 ≤ R := add_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) zero_le_one
  have hbound : ∀ t : ℝ, edist (γ 0) (γ t) ≤ ENNReal.ofReal R := fun t ↦ by
    obtain ⟨x, hxs, hxt⟩ := mem_iUnion₂.mp (hs (mem_univ (γ t)))
    have h0t : edist (γ 0) (γ t) = ENNReal.ofReal |t| := by
      rw [IsRiemannianManifold.out (I := I), hγ 0 t, zero_sub, abs_neg]
    have hx_lt : edist (γ 0) x < ⊤ := (edist_triangle _ (γ t) _).trans_lt <|
      ENNReal.add_lt_top.mpr
        ⟨h0t ▸ ENNReal.ofReal_lt_top, (mem_eball.mp hxt).trans ENNReal.one_lt_top⟩
    have hle : (edist (γ 0) x).toReal ≤ ∑ y ∈ sFin, (edist (γ 0) y).toReal :=
      Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_filter.mpr ⟨hs_fin.mem_toFinset.mpr hxs, hx_lt⟩)
    calc edist (γ 0) (γ t) ≤ edist (γ 0) x + edist x (γ t) := edist_triangle _ _ _
      _ ≤ edist (γ 0) x + 1 := by gcongr; exact (mem_eball'.mp hxt).le
      _ = ENNReal.ofReal ((edist (γ 0) x).toReal + 1) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one,
            ENNReal.ofReal_toReal hx_lt.ne, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal (by linarith)
  have hcontra := hbound (R + 1)
  rw [IsRiemannianManifold.out (I := I), hγ 0 (R + 1), zero_sub, abs_neg,
    abs_of_nonneg (by linarith)] at hcontra
  linarith [(ENNReal.ofReal_le_ofReal_iff hR_nn).mp hcontra]

end GeodesicLineBasic

section GeodesicLineAmbient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- On a Riemannian manifold carrying a compatible `PseudoEMetricSpace`, a geodesic line is an
isometric embedding of `ℝ`. -/
theorem IsGeodesicLine.isometry {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {γ : ℝ → M} (hγ : IsGeodesicLine I γ) : Isometry γ := fun s t ↦ by
  rw [IsRiemannianManifold.out (I := I), hγ s t, edist_dist, Real.dist_eq]

/-- On a Riemannian manifold carrying a compatible `MetricSpace`, a geodesic line satisfies
`dist (γ s) (γ t) = |s - t|` for all `s, t : ℝ`. -/
theorem IsGeodesicLine.dist_eq {M : Type*} [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {γ : ℝ → M} (hγ : IsGeodesicLine I γ) (s t : ℝ) : dist (γ s) (γ t) = |s - t| := by
  simpa only [Real.dist_eq] using hγ.isometry.dist_eq s t

end GeodesicLineAmbient

section GeodesicLineRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [PreconnectedSpace M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Every geodesic line in a preconnected Hausdorff boundaryless `C^∞` Riemannian manifold is a
smooth all-time geodesic of the Levi-Civita connection. -/
theorem IsGeodesicLine.isGeodesicCurve {γ : ℝ → M} (hγ : IsGeodesicLine I γ) :
    IsGeodesicCurve I γ := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : MetricSpace M := MetricSpace.ofRiemannianMetric I M
  have hloc : ∀ t₀ : ℝ, ∃ δ > 0, IsGeodesicCurveOn I γ (Ioo (t₀ - δ) (t₀ + δ)) := fun t₀ ↦ by
    let η : ℝ → M := fun s ↦ γ (t₀ + s)
    have hη_dist : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, dist (η s) (η t) = |s - t| :=
      fun s _ t _ ↦ by
        simpa only [η, show t₀ + s - (t₀ + t) = s - t by ring] using hγ.dist_eq (t₀ + s) (t₀ + t)
    obtain ⟨v, -, heq⟩ := exists_eventuallyEq_riemannianExp_smul_of_dist_eq_abs
      (I := I) zero_lt_one hη_dist
    obtain ⟨δ, hδ, hδ_sub⟩ := Metric.eventually_nhds_iff.mp
      (Filter.eventually_and.mpr
        ⟨heq, (isOpen_geodesicInterval (I := I) (M := M)).mem_nhds zero_mem_geodesicInterval⟩)
    have hgeo_η : IsGeodesicCurveOn I η (Ioo (-δ) δ) := by
      have hmax := (isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) (η 0)
        v).isGeodesicCurveOn
      have hsub : Ioo (-δ) δ ⊆ geodesicInterval I M (η 0) v := fun s hs ↦
        (hδ_sub (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hs)).2
      refine (hmax.mono (uniqueDiffOn_Ioo (-δ) δ) hsub).congr fun s hs ↦ ?_
      exact (hδ_sub (by rw [Real.dist_eq, sub_zero, abs_lt]; exact hs)).1.trans
        (riemannianExp_smul (η 0) v s)
    refine ⟨δ, hδ, (hgeo_η.comp_affine 1 (-t₀) (uniqueDiffOn_Ioo (t₀ - δ) (t₀ + δ))
      fun t ht ↦ by simp only [one_mul, mem_Ioo] at ht ⊢; constructor <;> linarith [ht.1, ht.2])
      |>.congr fun t _ ↦ by simp [η]⟩
  rw [isGeodesicCurve_iff]
  refine ⟨fun t₀ ↦ ?_, fun t₀ ↦ ?_⟩
  · obtain ⟨δ, hδ, hgeo⟩ := hloc t₀
    exact (hgeo.contMDiffOn.contMDiffAt
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)).contMDiffWithinAt
  · obtain ⟨δ, hδ, hgeo⟩ := hloc t₀
    exact ((isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).mp hgeo).2 t₀ ⟨by linarith, by linarith⟩

/-- Every geodesic line in a preconnected Hausdorff boundaryless `C^∞` Riemannian manifold has unit
speed everywhere. -/
theorem IsGeodesicLine.norm_curveVelocity {γ : ℝ → M} (hγ : IsGeodesicLine I γ) (t₀ : ℝ) :
    ‖curveVelocity I γ t₀‖ = 1 := by
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  let _ : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let _ : MetricSpace M := MetricSpace.ofRiemannianMetric I M
  let η : ℝ → M := fun s ↦ γ (t₀ + s)
  have hη_dist : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, dist (η s) (η t) = |s - t| :=
    fun s _ t _ ↦ by
      simpa only [η, show t₀ + s - (t₀ + t) = s - t by ring] using hγ.dist_eq (t₀ + s) (t₀ + t)
  have hη_norm : ‖curveVelocity I η 0‖ = 1 :=
    norm_curveVelocity_eq_one_of_dist_eq_abs (I := I) zero_lt_one hη_dist
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (t₀ + 0) :=
    ((isGeodesicCurveOn_univ.mpr hγ.isGeodesicCurve).contMDiffOn.mdifferentiableOn
      (by norm_num) (t₀ + 0) (mem_univ _)).mdifferentiableAt univ_mem
  have hd : HasDerivAt (fun s : ℝ ↦ t₀ + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add t₀
  have hcomp : TotalSpace.mk' E (η 0) (curveVelocity I η 0) =
      TotalSpace.mk' E (γ t₀) (curveVelocity I γ t₀) := by
    change TotalSpace.mk' E ((γ ∘ fun s ↦ t₀ + s) 0) (curveVelocity I (γ ∘ fun s ↦ t₀ + s) 0) = _
    rw [curveVelocity_comp hd hγ_diff, one_smul, Function.comp_apply]
    exact congrArg (fun r : ℝ ↦ TotalSpace.mk' E (γ r) (curveVelocity I γ r)) (add_zero t₀)
  exact (congrArg (fun z : TangentBundle I M ↦ ‖z.2‖) hcomp).symm.trans hη_norm

end GeodesicLineRegularity

section GeodesicLineExamples

/-- The identity curve `id : ℝ → ℝ` is a geodesic line in `ℝ`. -/
theorem isGeodesicLine_real_id : IsGeodesicLine 𝓘(ℝ, ℝ) (id : ℝ → ℝ) := fun s t ↦ by
  rw [← IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ)), edist_dist, Real.dist_eq]; rfl

/-- In any Riemannian product `ℝ × N`, every horizontal slice `t ↦ (t, y₀)` is a geodesic line. -/
theorem isGeodesicLine_prod_left
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)] (y₀ : N) :
    IsGeodesicLine (𝓘(ℝ, ℝ).prod J) (fun t : ℝ ↦ (t, y₀)) := by
  intro s t
  apply le_antisymm
  · let c : ℝ → ℝ × N := fun u ↦ (s + u * (t - s), y₀)
    have hc_fst : ContDiff ℝ 1 (fun u : ℝ ↦ s + u * (t - s)) := by fun_prop
    have hc_smooth : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) 1 c (Icc 0 1) :=
      (hc_fst.contMDiff.prodMk contMDiff_const).contMDiffOn
    refine (riemannianEDist_le_pathELength (I := 𝓘(ℝ, ℝ).prod J)
      (x := (s, y₀)) (y := (t, y₀)) hc_smooth (by simp [c]) (by simp [c]) zero_le_one).trans_eq ?_
    rw [pathELength_eq_lintegral_mfderiv_Ioo]
    have hvel : ∀ u : ℝ,
        ‖mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) c u (1 : ℝ)‖ₑ = ENNReal.ofReal |s - t| := fun u ↦ by
      have hd : HasDerivAt (fun r : ℝ ↦ s + r * (t - s)) (t - s) u := by
        simpa only [one_mul] using ((hasDerivAt_id' u).mul_const (t - s)).const_add s
      have hprod := hd.hasFDerivAt.hasMFDerivAt.prodMk (hasMFDerivAt_const (I' := J) y₀ u)
      have hpair : tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (c u)
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) c u (1 : ℝ)) =
          ((NormedSpace.fromTangentSpace (c u).1).symm (t - s), (0 : TangentSpace J (c u).2)) := by
        rw [tangentSpaceProdEquiv_apply, hprod.mfderiv]
        refine Prod.ext ?_ rfl
        rw [NormedSpace.fromTangentSpace_symm_apply]
        change (1 : ℝ) • (t - s) = t - s
        exact one_smul ℝ (t - s)
      rw [← ofReal_norm, norm_eq_sqrt_real_inner, inner_tangentSpace_prod, hpair, inner_zero_left,
        add_zero, ← norm_eq_sqrt_real_inner, norm_tangentSpace_vectorSpace,
        ContinuousLinearEquiv.apply_symm_apply, Real.norm_eq_abs, abs_sub_comm]
    calc ∫⁻ u in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) c u (1 : ℝ)‖ₑ
        = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal |s - t| :=
          MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ hvel u
      _ = ENNReal.ofReal |s - t| := by simp
  · refine le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
    have hdist_le : ENNReal.ofReal |s - t| ≤ pathELength 𝓘(ℝ, ℝ) (Prod.fst ∘ γ) 0 1 := by
      have h1' := riemannianEDist_le_pathELength (I := 𝓘(ℝ, ℝ)) (x := s) (y := t)
        (contMDiff_fst.comp_contMDiffOn hγ) (by simp [h0]) (by simp [h1]) zero_le_one
      rwa [← IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ)), edist_dist, Real.dist_eq] at h1'
    refine hdist_le.trans ?_
    rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
    refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
    have hγu : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) γ u :=
      (hγ.contMDiffAt (Icc_mem_nhds hu.1 hu.2)).mdifferentiableAt one_ne_zero
    have hfst_diff : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) Prod.fst (γ u) :=
      (contMDiff_fst (n := ∞)).mdifferentiable (by simp) (γ u)
    have hchain : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Prod.fst ∘ γ) u (1 : TangentSpace 𝓘(ℝ, ℝ) u) =
        (tangentSpaceProdEquiv (γ u)
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) γ u (1 : TangentSpace 𝓘(ℝ, ℝ) u))).1 := by
      rw [mfderiv_comp_apply u hfst_diff hγu, mfderiv_fst, tangentSpaceProdEquiv_apply]
      rfl
    change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Prod.fst ∘ γ) u (1 : TangentSpace 𝓘(ℝ, ℝ) u)‖ₑ ≤
      ‖mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) γ u (1 : TangentSpace 𝓘(ℝ, ℝ) u)‖ₑ
    rw [hchain, ← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    set v := mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) γ u (1 : TangentSpace 𝓘(ℝ, ℝ) u)
    have hsq : ‖(tangentSpaceProdEquiv (γ u) v).1‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_tangentSpace_prod,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      linarith [sq_nonneg ‖(tangentSpaceProdEquiv (γ u) v).2‖]
    nlinarith [norm_nonneg (tangentSpaceProdEquiv (γ u) v).1, norm_nonneg v]

end GeodesicLineExamples

section StandardAxiomsObstructions

private theorem subsingleton_of_finrank_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [PreconnectedSpace M]
    (h0 : Module.finrank ℝ E = 0) : Subsingleton M := by
  have hSubE : Subsingleton E := Module.finrank_zero_iff.mp h0
  have hSubH : Subsingleton H := ⟨fun x y ↦ I.injective (Subsingleton.elim (I x) (I y))⟩
  have hdisc : DiscreteTopology M := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have heq : {x} = (chartAt H x).source := by
      ext y
      constructor
      · intro hy; rw [Set.mem_singleton_iff.mp hy]; exact mem_chart_source H x
      · intro hy; exact (chartAt H x).injOn hy (mem_chart_source H x) (Subsingleton.elim _ _)
    rw [heq]; exact (chartAt H x).open_source
  exact ⟨fun x y ↦ by
    have huniv : ({x} : Set M) = Set.univ :=
      Set.eq_univ_of_forall fun z ↦
        isPreconnected_univ.subset_isClopen ⟨isClosed_discrete _, isOpen_discrete _⟩
          ⟨x, mem_univ x, rfl⟩ (mem_univ z)
    exact (Set.mem_singleton_iff.mp (huniv.symm ▸ mem_univ y)).symm⟩

/-- **standard Lean axioms Bonnet–Myers obstruction to geodesic lines.** A geodesically
complete,
preconnected, Hausdorff, boundaryless smooth Riemannian manifold `(M, g)` with uniformly positive
Ricci curvature (`c * ‖v‖² ≤ Ric_x(v, v)` for some `c > 0`) contains no geodesic line. -/
theorem not_exists_isGeodesicLine_of_ricciTensor_ge
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [PreconnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    {c : ℝ} (hc : 0 < c)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      c * ‖v‖ ^ 2 ≤ (leviCivitaConnection I M).ricciTensor x v v) :
    ¬ ∃ γ : ℝ → M, IsGeodesicLine I γ := by
  rintro ⟨γ, hγ⟩
  by_cases hdim : 2 ≤ Module.finrank ℝ E
  · have hsub_pos : 0 < (Module.finrank ℝ E : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.ofNat_le_cast.mpr hdim
      linarith
    have hRic' : ∀ (x : M) (v : TangentSpace I x),
        ((Module.finrank ℝ E : ℝ) - 1) * (c / ((Module.finrank ℝ E : ℝ) - 1)) * ‖v‖ ^ 2 ≤
          (leviCivitaConnection I M).ricciTensor x v v := fun x v ↦ by
      rw [mul_div_cancel₀ c hsub_pos.ne']; exact hRic x v
    have hM_comp : CompactSpace M :=
      compactSpace_of_isGeodesicallyCompleteAt_of_ricciTensor_ge (I := I) hcomp hdim
        (div_pos hc hsub_pos) hRic'
    have _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    exact hγ.not_compactSpace hM_comp
  · have hlt : Module.finrank ℝ E = 0 ∨ Module.finrank ℝ E = 1 := by omega
    rcases hlt with h0 | h1
    · have _ : Subsingleton M := subsingleton_of_finrank_eq_zero (I := I) h0
      exact zero_ne_one (hγ.injective (Subsingleton.elim (γ 0) (γ 1)))
    · have _ : Nontrivial (TangentSpace I (γ 0)) := Module.nontrivial_of_finrank_pos
        (by rw [TauCeti.finrank_tangentSpace, h1]; exact zero_lt_one)
      obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I (γ 0))
      have hle := hRic (γ 0) v
      rw [(leviCivitaConnection I M).ricciTensor_eq_zero_of_finrank_le_one (γ 0) h1.le] at hle
      have hvn : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      change c * ‖v‖ ^ 2 ≤ 0 at hle
      nlinarith

/-- Under standard Lean axioms, helper: no nonempty compact Hausdorff `C¹` Riemannian manifold is
smoothly
Riemannian-isometric to any product `ℝ × N`. -/
private theorem not_nonempty_riemannianIsometry_prod_real_of_compactSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [CompactSpace M] [Nonempty M]
    [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)] :
    ¬ Nonempty (RiemannianIsometry (𝓘(ℝ, ℝ).prod J) I (ℝ × N) M) := by
  rintro ⟨Φ⟩
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨p, -⟩ := Φ.surjective x₀
  exact ((isGeodesicLine_prod_left (J := J) p.2).map_riemannianIsometry Φ).not_compactSpace
    inferInstance

end StandardAxiomsObstructions

/-! ### 2. Cheeger–Gromoll Splitting Theorem -/

section CheegerGromollPillar

universe u

/-- **Cheeger–Gromoll Splitting Theorem** (Cheeger–Gromoll 1971, *J. Diff. Geom.* 6, 119–128,
Theorem 2): let `(M, g)` be a geodesically complete, connected, Hausdorff, boundaryless smooth
Riemannian manifold of dimension `n + 1` having nonnegative Ricci curvature everywhere
(`0 ≤ Ric_x(v, v)`). If `(M, g)` contains a geodesic line `γ : ℝ → M`, then there exist a
geodesically complete, connected, Hausdorff, boundaryless smooth `n`-dimensional Riemannian
manifold `(N, g_N)` with nonnegative Ricci curvature everywhere and a smooth Riemannian isometry
`Φ : ℝ × N → M` (for the product metric on `ℝ × N`) sending a line `t ↦ (t, y₀)` to `γ`. -/
theorem cheegerGromoll_splitting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} (hdim : Module.finrank ℝ E = n + 1)
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x)
    (hRic : ∀ (x : M) (v : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x v v)
    {γ : ℝ → M} (hγ : IsGeodesicLine I γ) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 n) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y))
      (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (ℝ × N) M),
      (∀ y : N, IsGeodesicallyCompleteAt (𝓡 n) N y) ∧
      (∀ (y : N) (w : TangentSpace (𝓡 n) y),
        0 ≤ (leviCivitaConnection (𝓡 n) N).ricciTensor y w w) ∧
      ∃ y₀ : N, ∀ t : ℝ, Φ (t, y₀) = γ t :=
  cheegerGromoll_splitting_proof hdim hcomp hRic hγ

end CheegerGromollPillar

/-! ### 3. standard Lean axioms Splitting Consequences and Headline Corollary -/

section CheegerGromollCorollaries

universe u

private theorem finrank_add_one_eq_of_riemannianIsometry_prod_real
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [Nonempty M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod J) I (ℝ × N) M) :
    1 + Module.finrank ℝ F = Module.finrank ℝ E := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  set p := Φ.symm x₀
  have h1 : Module.finrank ℝ (TangentSpace (𝓘(ℝ, ℝ).prod J) p) =
      Module.finrank ℝ (TangentSpace I (Φ p)) :=
    (Φ.toDiffeomorph.mfderivToContinuousLinearEquiv (by simp) p).toLinearEquiv.finrank_eq
  have h2 : Module.finrank ℝ (TangentSpace (𝓘(ℝ, ℝ).prod J) p) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) p.1 × TangentSpace J p.2) :=
    (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) p).toLinearEquiv.finrank_eq
  rw [h2, Module.finrank_prod, TauCeti.finrank_tangentSpace, TauCeti.finrank_tangentSpace,
    TauCeti.finrank_tangentSpace, Module.finrank_self] at h1
  exact h1

private theorem finrank_eq_pred_succ_of_isGeodesicLine
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [PreconnectedSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {γ : ℝ → M} (hγ : IsGeodesicLine I γ) :
    Module.finrank ℝ E = (Module.finrank ℝ E - 1) + 1 := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | hpos
  · have : Subsingleton M := subsingleton_of_finrank_eq_zero (I := I) h0
    exact absurd (hγ.injective (Subsingleton.elim (γ 0) (γ 1))) zero_ne_one
  · omega

private theorem ricciTensor_nonneg_of_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hdim : Module.finrank ℝ E = 1) (x : M) (v : TangentSpace I x) :
    0 ≤ (leviCivitaConnection I M).ricciTensor x v v := by
  rw [(leviCivitaConnection I M).ricciTensor_eq_zero_of_finrank_le_one x hdim.le]; rfl

private theorem elim_cheegerGromoll_splitting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {γ : ℝ → M} {P : Prop}
    (hsplit :
      ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
        (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 n) ∞ N)
        (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
        (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun y : N ↦ TangentSpace (𝓡 n) y))
        (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (ℝ × N) M),
        (∀ y : N, IsGeodesicallyCompleteAt (𝓡 n) N y) ∧
        (∀ (y : N) (w : TangentSpace (𝓡 n) y),
          0 ≤ (leviCivitaConnection (𝓡 n) N).ricciTensor y w w) ∧
        ∃ y₀ : N, ∀ t : ℝ, Φ (t, y₀) = γ t)
    (hP : ∀ {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
      [T2Space N] [ConnectedSpace N] [IsManifold (𝓡 n) ∞ N]
      [RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y)]
      [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y)],
      RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (ℝ × N) M → P) :
    P := by
  obtain ⟨N, _, _, _, _, _, _, _, Φ, -, -, -⟩ := hsplit
  exact hP Φ

private theorem nonempty_splitting_of_cheegerGromoll
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {n : ℕ} {γ : ℝ → M}
    (hsplit :
      ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
        (_ : T2Space N) (_ : ConnectedSpace N) (_ : IsManifold (𝓡 n) ∞ N)
        (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
        (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun y : N ↦ TangentSpace (𝓡 n) y))
        (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (ℝ × N) M),
        (∀ y : N, IsGeodesicallyCompleteAt (𝓡 n) N y) ∧
        (∀ (y : N) (w : TangentSpace (𝓡 n) y),
          0 ≤ (leviCivitaConnection (𝓡 n) N).ricciTensor y w w) ∧
        ∃ y₀ : N, ∀ t : ℝ, Φ (t, y₀) = γ t) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
      (_ : T2Space N) (_ : IsManifold (𝓡 n) ∞ N)
      (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun y : N ↦ TangentSpace (𝓡 n) y)),
      Nonempty (RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (ℝ × N) M) := by
  obtain ⟨N, _, _, _, _, _, _, _, Φ, -, -, -⟩ := hsplit
  exact ⟨N, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ⟨Φ⟩⟩

/-- **Splitting-direction Ricci vanishing.** On any smooth Hausdorff Riemannian manifold `(M, g)`
admitting a smooth Riemannian isometry `Φ : ℝ × N ≃ M`, every point `x : M` admits a unit
tangent vector `v` whose Ricci curvature vanishes (`Ric_x(v, v) = 0`). -/
theorem ricciTensor_eq_zero_of_splitting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod J) I (ℝ × N) M) (x : M) :
    ∃ v : TangentSpace I x, ‖v‖ = 1 ∧ (leviCivitaConnection I M).ricciTensor x v v = 0 := by
  have hat : ∀ p : ℝ × N, ∃ v : TangentSpace I (Φ p),
      ‖v‖ = 1 ∧ (leviCivitaConnection I M).ricciTensor (Φ p) v v = 0 := fun p ↦ by
    let u : TangentSpace (𝓘(ℝ, ℝ).prod J) p :=
      (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) p).symm
        ((NormedSpace.fromTangentSpace p.1).symm (1 : ℝ), (0 : TangentSpace J p.2))
    refine ⟨mfderiv (𝓘(ℝ, ℝ).prod J) I Φ p u, ?_, ?_⟩
    · rw [Φ.norm_mfderiv, norm_eq_sqrt_real_inner, inner_tangentSpace_prod]
      simp only [u, ContinuousLinearEquiv.apply_symm_apply, inner_zero_left, add_zero,
        ← norm_eq_sqrt_real_inner, norm_tangentSpace_vectorSpace, norm_one]
    · rw [Φ.isLocalRiemannianIsometry.ricciTensor_mfderiv, ricciTensor_leviCivitaConnection_prod]
      simp only [u, ContinuousLinearEquiv.apply_symm_apply,
        ricciTensor_leviCivitaConnection_model_space, map_zero, LinearMap.zero_apply, add_zero]
  rw [← Φ.apply_symm_apply x]
  exact hat (Φ.symm x)

/-- **Single-point strictly positive Ricci obstruction (reduction under standard Lean axioms from
splitting).**
A preconnected Hausdorff smooth Riemannian manifold `(M, g)` with strictly positive Ricci
curvature at a single point `x₀` contains no geodesic line whenever every geodesic line in
positive dimension induces a smooth Riemannian product splitting `ℝ × N ≃ M`. -/
theorem not_exists_isGeodesicLine_of_ricciTensor_pos_of_splitting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [PreconnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {x₀ : M} (hpos : ∀ v : TangentSpace I x₀, v ≠ 0 →
      0 < (leviCivitaConnection I M).ricciTensor x₀ v v)
    (hsplit : ∀ {n : ℕ} {γ : ℝ → M}, Module.finrank ℝ E = n + 1 → IsGeodesicLine I γ →
      ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) N)
        (_ : T2Space N) (_ : IsManifold (𝓡 n) ∞ N)
        (_ : RiemannianBundle (fun y : N ↦ TangentSpace (𝓡 n) y))
        (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
          (fun y : N ↦ TangentSpace (𝓡 n) y)),
        Nonempty (RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) I (ℝ × N) M)) :
    ¬ ∃ γ : ℝ → M, IsGeodesicLine I γ := by
  rintro ⟨γ, hγ⟩
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with h0 | hdim_pos
  · have : Subsingleton M := subsingleton_of_finrank_eq_zero (I := I) h0
    exact zero_ne_one (hγ.injective (Subsingleton.elim (γ 0) (γ 1)))
  · have hdim : Module.finrank ℝ E = (Module.finrank ℝ E - 1) + 1 := by omega
    obtain ⟨N, _, _, _, _, _, _, ⟨Φ⟩⟩ := hsplit hdim hγ
    obtain ⟨v, hv_norm, hv_ric⟩ := ricciTensor_eq_zero_of_splitting Φ x₀
    exact (hpos v (norm_ne_zero_iff.mp (by rw [hv_norm]; exact one_ne_zero))).ne' hv_ric

/-- **Dimension-1 classification via product splitting.** Every nonempty `1`-dimensional smooth
Riemannian manifold `(M, g)` admitting a smooth Riemannian isometry `Φ : ℝ × N ≃ M` with `N`
preconnected is smoothly Riemannian-isometric to `ℝ`. -/
theorem exists_riemannianIsometry_real_of_finrank_eq_one_of_splitting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [Nonempty M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [PreconnectedSpace N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    (hdim : Module.finrank ℝ E = 1)
    (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod J) I (ℝ × N) M) :
    Nonempty (RiemannianIsometry 𝓘(ℝ, ℝ) I ℝ M) := by
  have hdimF : Module.finrank ℝ F = 0 := by
    have hsum := finrank_add_one_eq_of_riemannianIsometry_prod_real Φ
    omega
  have : Subsingleton N := subsingleton_of_finrank_eq_zero (I := J) hdimF
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let y₀ : N := (Φ.symm x₀).2
  let ι : RiemannianIsometry 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) ℝ (ℝ × N) :=
    { toFun := fun t ↦ (t, y₀)
      invFun := Prod.fst
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim y₀ p.2)
      contMDiff_toFun := contMDiff_id.prodMk contMDiff_const
      contMDiff_invFun := contMDiff_fst
      inner_mfderiv' := fun t v w ↦ by
        have hprod :=
          (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMk (hasMFDerivAt_const (I' := J) y₀ t)
        have happly : ∀ u : TangentSpace 𝓘(ℝ, ℝ) t,
            tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) (t, y₀)
              (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) (fun r ↦ (r, y₀)) t u) =
              (u, (0 : TangentSpace J y₀)) := fun u ↦ by
          change tangentSpaceProdEquiv (t, y₀)
            (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) (fun r ↦ (id r, y₀)) t u) = _
          rw [tangentSpaceProdEquiv_apply, hprod.mfderiv]
          rfl
        change inner ℝ (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) (fun r ↦ (r, y₀)) t v)
            (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod J) (fun r ↦ (r, y₀)) t w) = inner ℝ v w
        rw [inner_tangentSpace_prod, happly v, happly w, inner_zero_left, add_zero] }
  exact ⟨ι.trans Φ⟩

/-- **Dimension-2 flatness via product splitting.** Every `2`-dimensional Hausdorff smooth
Riemannian manifold `(M, g)` admitting a smooth Riemannian isometry `Φ : ℝ × N ≃ M` with `N`
a finite-dimensional Hausdorff smooth Riemannian manifold is flat (`R ≡ 0`). -/
theorem curvatureTensor_eq_zero_of_finrank_eq_two_of_splitting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (hdim : Module.finrank ℝ E = 2)
    (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod J) I (ℝ × N) M) (x : M) :
    (leviCivitaConnection I M).curvatureTensor x = 0 := by
  have : Nonempty M := ⟨x⟩
  have hdimF : Module.finrank ℝ F ≤ 1 := by
    have hsum := finrank_add_one_eq_of_riemannianIsometry_prod_real Φ
    omega
  refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ LinearMap.ext fun w ↦ ?_
  apply Φ.symm.isLocalRiemannianIsometry.mfderiv_injective x
  rw [Φ.symm.isLocalRiemannianIsometry.mfderiv_curvatureTensor x u v w,
    LinearMap.zero_apply, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  set p := Φ.symm x
  apply (tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := J) p).injective
  rw [tangentSpaceProdEquiv_curvatureTensor_leviCivitaConnection_prod,
    curvatureTensor_leviCivitaConnection_model_space,
    (leviCivitaConnection J N).curvatureTensor_eq_zero_of_finrank_le_one p.2
      (by rw [TauCeti.finrank_tangentSpace]; exact hdimF)]
  simp only [LinearMap.zero_apply, map_zero]
  rfl

/-- **Dimension-2 Ricci flatness via product splitting.** Every `2`-dimensional Hausdorff smooth
Riemannian manifold `(M, g)` admitting a smooth Riemannian isometry `Φ : ℝ × N ≃ M` with `N`
a finite-dimensional Hausdorff smooth Riemannian manifold is Ricci-flat (`Ric ≡ 0`). -/
theorem ricciTensor_eq_zero_of_finrank_eq_two_of_splitting
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
    [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
    [IsContMDiffRiemannianBundle J ∞ F (fun y : N ↦ TangentSpace J y)]
    (hdim : Module.finrank ℝ E = 2)
    (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod J) I (ℝ × N) M) (x : M) :
    (leviCivitaConnection I M).ricciTensor x = 0 :=
  (leviCivitaConnection I M).ricciTensor_eq_zero_of_curvatureTensor_eq_zero x
    (curvatureTensor_eq_zero_of_finrank_eq_two_of_splitting hdim Φ x)

/-- **Corollaries of the Cheeger–Gromoll Splitting Theorem.** On any geodesically complete,
connected, Hausdorff, boundaryless smooth Riemannian manifold `(M, g)`:
1. If `Ric ≥ 0` and `(M, g)` contains a geodesic line, every point admits a unit tangent vector
   with vanishing Ricci curvature.
2. If `Ric ≥ 0` everywhere and `Ric > 0` at a single point `x₀`, then `(M, g)` contains no
   geodesic line.
3. If `dim M = 1` and `(M, g)` contains a geodesic line, then `(M, g)` is smoothly
   Riemannian-isometric to `ℝ`.
4. If `dim M = 2`, `Ric ≥ 0`, and `(M, g)` contains a geodesic line, then `Ric ≡ 0`.
5. If `dim M = 2`, `Ric ≥ 0`, and `(M, g)` contains a geodesic line, then `R ≡ 0`. -/
theorem cheegerGromoll_splitting_corollaries
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [ConnectedSpace M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hcomp : ∀ x : M, IsGeodesicallyCompleteAt I M x) :
    ((∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v) →
      (∃ γ : ℝ → M, IsGeodesicLine I γ) →
      ∀ x : M, ∃ v : TangentSpace I x, ‖v‖ = 1 ∧
        (leviCivitaConnection I M).ricciTensor x v v = 0) ∧
    ((∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v) →
      ∀ x₀ : M, (∀ v : TangentSpace I x₀, v ≠ 0 →
        0 < (leviCivitaConnection I M).ricciTensor x₀ v v) →
      ¬ ∃ γ : ℝ → M, IsGeodesicLine I γ) ∧
    (Module.finrank ℝ E = 1 → (∃ γ : ℝ → M, IsGeodesicLine I γ) →
      Nonempty (RiemannianIsometry 𝓘(ℝ, ℝ) I ℝ M)) ∧
    (Module.finrank ℝ E = 2 →
      (∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v) →
      (∃ γ : ℝ → M, IsGeodesicLine I γ) →
      ∀ x : M, (leviCivitaConnection I M).ricciTensor x = 0) ∧
    (Module.finrank ℝ E = 2 →
      (∀ (x : M) (v : TangentSpace I x), 0 ≤ (leviCivitaConnection I M).ricciTensor x v v) →
      (∃ γ : ℝ → M, IsGeodesicLine I γ) →
      ∀ x : M, (leviCivitaConnection I M).curvatureTensor x = 0) :=
  ⟨fun hRic hγ x ↦
      hγ.elim fun _ hγ' ↦
        elim_cheegerGromoll_splitting
          (cheegerGromoll_splitting (finrank_eq_pred_succ_of_isGeodesicLine hγ') hcomp hRic hγ')
          fun Φ ↦ ricciTensor_eq_zero_of_splitting Φ x,
    fun hRic _ hpos ↦
      not_exists_isGeodesicLine_of_ricciTensor_pos_of_splitting hpos fun hdim hγ ↦
        nonempty_splitting_of_cheegerGromoll (cheegerGromoll_splitting hdim hcomp hRic hγ),
    fun hdim hγ ↦
      hγ.elim fun _ hγ' ↦
        elim_cheegerGromoll_splitting
          (cheegerGromoll_splitting (n := 0) hdim hcomp
            (ricciTensor_nonneg_of_finrank_eq_one hdim) hγ')
          fun Φ ↦ exists_riemannianIsometry_real_of_finrank_eq_one_of_splitting hdim Φ,
    fun hdim hRic hγ x ↦
      hγ.elim fun _ hγ' ↦
        elim_cheegerGromoll_splitting (cheegerGromoll_splitting (n := 1) hdim hcomp hRic hγ')
          fun Φ ↦ ricciTensor_eq_zero_of_finrank_eq_two_of_splitting hdim Φ x,
    fun hdim hRic hγ x ↦
      hγ.elim fun _ hγ' ↦
        elim_cheegerGromoll_splitting (cheegerGromoll_splitting (n := 1) hdim hcomp hRic hγ')
          fun Φ ↦ curvatureTensor_eq_zero_of_finrank_eq_two_of_splitting hdim Φ x⟩

end CheegerGromollCorollaries

/-! ### 4. Base-Case (under standard Lean axioms) Witnesses -/

section BaseCaseWitnesses

private def euclideanConsCLE (n : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp)
      invFun := fun x ↦ (x.ofLp 0, WithLp.toLp 2 (Fin.tail x.ofLp))
      map_add' := fun p q ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
      map_smul' := fun c p ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
      left_inv := fun p ↦ Prod.ext (by simp) (by ext i; simp [Fin.tail])
      right_inv := fun x ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail] }

private theorem euclideanConsCLE_eq_add (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    euclideanConsCLE n p =
      ((euclideanConsCLE n).toContinuousLinearMap.comp (.inl ℝ ℝ _)) p.1 +
        ((euclideanConsCLE n).toContinuousLinearMap.comp (.inr ℝ ℝ _)) p.2 := by
  change euclideanConsCLE n p = euclideanConsCLE n (p.1, 0) + euclideanConsCLE n (0, p.2)
  rw [← map_add]; exact congrArg (euclideanConsCLE n) (Prod.ext (by simp) (by simp))

/-- The canonical smooth Riemannian splitting isometry `ℝ × ℝⁿ ≃ ℝ^(n + 1)`. -/
def euclideanSplittingIsometry (n : ℕ) :
    RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1))
      (ℝ × EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (n + 1))) where
  toEquiv := (euclideanConsCLE n).toEquiv
  contMDiff_toFun := by
    let L₁ := (euclideanConsCLE n).toContinuousLinearMap.comp (.inl ℝ ℝ (EuclideanSpace ℝ (Fin n)))
    let L₂ := (euclideanConsCLE n).toContinuousLinearMap.comp (.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
    have hfun : ((euclideanConsCLE n).toEquiv :
        ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) =
        fun p ↦ L₁ p.1 + L₂ p.2 := funext (euclideanConsCLE_eq_add n)
    rw [hfun]
    exact (L₁.contDiff.contMDiff.comp contMDiff_fst).add (L₂.contDiff.contMDiff.comp contMDiff_snd)
  contMDiff_invFun := by
    let P₁ := (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
      (euclideanConsCLE n).symm.toContinuousLinearMap
    let P₂ := (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
      (euclideanConsCLE n).symm.toContinuousLinearMap
    exact P₁.contDiff.contMDiff.prodMk P₂.contDiff.contMDiff
  inner_mfderiv' p v w := by
    let L₁ := (euclideanConsCLE n).toContinuousLinearMap.comp (.inl ℝ ℝ (EuclideanSpace ℝ (Fin n)))
    let L₂ := (euclideanConsCLE n).toContinuousLinearMap.comp (.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
    have hd := (L₁.hasFDerivAt.hasMFDerivAt.comp p (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n) p))
      |>.add (L₂.hasFDerivAt.hasMFDerivAt.comp p (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 n) p))
    have hfun : (euclideanConsCLE n : _ → _) = (⇑L₁ ∘ Prod.fst) + (⇑L₂ ∘ Prod.snd) :=
      funext (euclideanConsCLE_eq_add n)
    have hval : ∀ u : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) p,
        NormedSpace.fromTangentSpace (euclideanConsCLE n p)
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (euclideanConsCLE n) p u) =
          euclideanConsCLE n
            (NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p u).1,
              NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p u).2) := fun u ↦ by
      rw [hfun, hd.mfderiv, NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply,
        NormedSpace.fromTangentSpace_apply, tangentSpaceProdEquiv_apply]
      rfl
    change inner ℝ (NormedSpace.fromTangentSpace _
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (euclideanConsCLE n) p v))
        (NormedSpace.fromTangentSpace _
          (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1)) (euclideanConsCLE n) p w)) = inner ℝ v w
    rw [hval v, hval w, inner_tangentSpace_prod]
    set v₁ : ℝ := NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p v).1
    set v₂ : EuclideanSpace ℝ (Fin n) :=
      NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2
    set w₁ : ℝ := NormedSpace.fromTangentSpace p.1 (tangentSpaceProdEquiv p w).1
    set w₂ : EuclideanSpace ℝ (Fin n) :=
      NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p w).2
    change inner ℝ (euclideanConsCLE n (v₁, v₂)) (euclideanConsCLE n (w₁, w₂)) =
      inner ℝ v₁ w₁ + inner ℝ v₂ w₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [euclideanConsCLE, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Pi.star_apply, star_trivial, Fin.sum_univ_succ,
      Fin.cons_zero, Fin.cons_succ, RCLike.inner_apply, conj_trivial]

/-- Explicit coordinate formula for `euclideanSplittingIsometry`. -/
@[simp]
theorem euclideanSplittingIsometry_apply (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    euclideanSplittingIsometry n p = WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp) := by
  change euclideanConsCLE n p = _; rfl

/-- Explicit coordinate formula for the inverse of `euclideanSplittingIsometry`. -/
@[simp]
theorem euclideanSplittingIsometry_symm_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (euclideanSplittingIsometry n).symm x = (x.ofLp 0, WithLp.toLp 2 (Fin.tail x.ofLp)) := by
  apply EquivLike.injective (euclideanSplittingIsometry n)
  rw [RiemannianIsometry.apply_symm_apply, euclideanSplittingIsometry_apply]
  ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail]

/-- **Base-case (under standard Lean axioms) witness 1 (Euclidean space `ℝ^(n + 1)`).** For every `n
: ℕ`,
`EuclideanSpace ℝ (Fin (n + 1))` is geodesically complete everywhere, has nonnegative (in fact
zero) Ricci curvature, contains a geodesic line `γ`, and splits smoothly and isometrically as
`ℝ × EuclideanSpace ℝ (Fin n)` with `Φ (t, 0) = γ t`. -/
theorem cheegerGromoll_witness_euclideanSpace (n : ℕ) :
    (∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      IsGeodesicallyCompleteAt (𝓡 (n + 1)) (EuclideanSpace ℝ (Fin (n + 1))) x) ∧
    (∀ (x : EuclideanSpace ℝ (Fin (n + 1))) (v : TangentSpace (𝓡 (n + 1)) x),
      0 ≤ (leviCivitaConnection (𝓡 (n + 1)) (EuclideanSpace ℝ (Fin (n + 1)))).ricciTensor x v v) ∧
    ∃ (γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)))
      (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓡 (n + 1))
        (ℝ × EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin (n + 1)))),
      IsGeodesicLine (𝓡 (n + 1)) γ ∧ ∀ t : ℝ, Φ (t, 0) = γ t := by
  refine ⟨fun x ↦ isGeodesicallyCompleteAt_model_space x, fun x v ↦ ?_, ?_⟩
  · rw [ricciTensor_leviCivitaConnection_model_space]; rfl
  · let Φ := euclideanSplittingIsometry n
    let γ := Φ ∘ fun t : ℝ ↦ (t, (0 : EuclideanSpace ℝ (Fin n)))
    exact ⟨γ, Φ, (isGeodesicLine_prod_left (J := 𝓡 n) 0).map_riemannianIsometry Φ, fun _ ↦ rfl⟩

private theorem isGeodesicallyCompleteAt_of_isPretransitive_isom
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    (X : Type*) [TopologicalSpace X] [ChartedSpace H X] [T3Space X] [IsManifold I ∞ X]
    [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : X ↦ TangentSpace I x)]
    [MulAction.IsPretransitive (Isom I X) X] (p : X) :
    IsGeodesicallyCompleteAt I X p := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞) (F := E)
    (V := fun x : X ↦ TangentSpace I x)
  let : EMetricSpace X := EMetricSpace.ofRiemannianMetric I X
  have := completeSpace_ofRiemannianMetric_of_isPretransitive_isom (I := I) X
  exact isGeodesicallyCompleteAt_of_completeSpace (I := I) p

/-- **Base-case (under standard Lean axioms) witness 2 (Riemannian cylinder `ℝ × Sⁿ`).** For every
  `n
≥ 1`, the
product cylinder `ℝ × Sⁿ` (with `Sⁿ ⊂ ℝ^(n + 1)` carrying its round metric) is geodesically
complete everywhere, connected, has nonnegative Ricci curvature (strictly positive along `Sⁿ` when
`n ≥ 2`), contains a geodesic line `t ↦ (t, p₀)`, and splits smoothly and isometrically as
`ℝ × Sⁿ`. -/
theorem cheegerGromoll_witness_cylinder_sphere {n : ℕ} (hn : 1 ≤ n) :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    ConnectedSpace (ℝ × S) ∧
    (∀ p : ℝ × S, IsGeodesicallyCompleteAt (𝓘(ℝ, ℝ).prod (𝓡 n)) (ℝ × S) p) ∧
    (∀ (p : ℝ × S) (v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 n)) p),
      0 ≤ (leviCivitaConnection (𝓘(ℝ, ℝ).prod (𝓡 n)) (ℝ × S)).ricciTensor p v v) ∧
    ∃ (γ : ℝ → ℝ × S) (p₀ : S)
      (Φ : RiemannianIsometry (𝓘(ℝ, ℝ).prod (𝓡 n)) (𝓘(ℝ, ℝ).prod (𝓡 n)) (ℝ × S) (ℝ × S)),
      IsGeodesicLine (𝓘(ℝ, ℝ).prod (𝓡 n)) γ ∧ ∀ t : ℝ, Φ (t, p₀) = γ t := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : NeZero n := ⟨by omega⟩
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have _ : ConnectedSpace S := connectedSpace_sphere n
  refine ⟨inferInstance, fun p ↦ isGeodesicallyCompleteAt_of_isPretransitive_isom
    (I := 𝓘(ℝ, ℝ).prod (𝓡 n)) (ℝ × S) p, ?_, ?_⟩
  · intro p v
    rw [ricciTensor_leviCivitaConnection_prod, ricciTensor_leviCivitaConnection_model_space,
      LinearMap.zero_apply, LinearMap.zero_apply, zero_add, ricciTensor_sphere,
      real_inner_self_eq_norm_sq]
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    exact mul_nonneg (by linarith) (sq_nonneg _)
  · obtain ⟨p₀⟩ : Nonempty S := inferInstance
    exact ⟨fun t ↦ (t, p₀), p₀, RiemannianIsometry.refl (𝓘(ℝ, ℝ).prod (𝓡 n)) _,
      isGeodesicLine_prod_left (J := 𝓡 n) p₀, fun _ ↦ RiemannianIsometry.refl_apply _ _ _⟩

end BaseCaseWitnesses

/-! ### 5. Hypothesis (under standard Lean axioms)-Sharpness Counterexamples -/

namespace UpperHalfSpace

/-- The vertical unit-speed geodesic line `t ↦ (0, exp t)` in the upper half-space model
`UpperHalfSpace E`. -/
def verticalGeodesicLine {E : Type*} [NormedAddCommGroup E] (t : ℝ) : UpperHalfSpace E :=
  mk (WithLp.toLp 2 (0, Real.exp t)) (Real.exp_pos t)

/-- Underlying Euclidean coordinates of `verticalGeodesicLine`. -/
@[simp]
theorem coe_verticalGeodesicLine {E : Type*} [NormedAddCommGroup E] (t : ℝ) :
    (verticalGeodesicLine (E := E) t : WithLp 2 (E × ℝ)) = WithLp.toLp 2 (0, Real.exp t) :=
  coe_mk _ _

/-- Height coordinate of `verticalGeodesicLine`. -/
@[simp]
theorem height_verticalGeodesicLine {E : Type*} [NormedAddCommGroup E] (t : ℝ) :
    height (verticalGeodesicLine (E := E) t) = Real.exp t :=
  height_mk _ _

/-- For every real inner product space `E`, the vertical curve `t ↦ (0, exp t)` is a geodesic line
in `UpperHalfSpace E`. -/
theorem isGeodesicLine_verticalGeodesicLine {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    IsGeodesicLine 𝓘(ℝ, WithLp 2 (E × ℝ)) (verticalGeodesicLine (E := E)) := by
  let J := 𝓘(ℝ, WithLp 2 (E × ℝ))
  have hcast_curve : ∀ (γ : ℝ → UpperHalfSpace E) (u : ℝ),
      MDifferentiableAt 𝓘(ℝ, ℝ) J γ u →
        tangentSpaceCastModel J (γ u) (mfderiv 𝓘(ℝ, ℝ) J γ u (1 : ℝ)) =
          fderiv ℝ (coe ∘ γ) u (1 : ℝ) := fun γ u hγu ↦ by
    have h := hγu.tangentSpaceCastModel_mfderiv_apply (1 : ℝ)
    have hwr : writtenInExtChartAt 𝓘(ℝ, ℝ) J u γ = coe ∘ γ := by
      ext r; simp [writtenInExtChartAt, extChartAt, chartAt_apply, J]
    rw [hwr, extChartAt_model_space_eq_id] at h
    exact h
  intro s t
  apply le_antisymm
  · let c : ℝ → UpperHalfSpace E := fun u ↦ verticalGeodesicLine (s + u * (t - s))
    have hc_eq : coe ∘ c = fun u ↦ WithLp.toLp 2 ((0 : E), Real.exp (s + u * (t - s))) :=
      funext fun u ↦ coe_verticalGeodesicLine _
    have hc_coe_smooth : ContDiff ℝ ∞ (coe ∘ c) := by
      rw [hc_eq]
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
        (contDiff_const.prodMk (Real.contDiff_exp.comp (by fun_prop)))
    have hc_m : ContMDiff 𝓘(ℝ, ℝ) J 1 c :=
      (contMDiff_coe_comp_iff (n := 1)).mp (hc_coe_smooth.contMDiff.of_le (by simp))
    refine (riemannianEDist_le_pathELength (I := J) (x := verticalGeodesicLine s)
      (y := verticalGeodesicLine t) hc_m.contMDiffOn (by simp [c]) (by simp [c])
      zero_le_one).trans_eq ?_
    rw [pathELength_eq_lintegral_mfderiv_Ioo]
    have hvel : ∀ u : ℝ,
        ‖mfderiv 𝓘(ℝ, ℝ) J c u (1 : ℝ)‖ₑ = ENNReal.ofReal |s - t| := fun u ↦ by
      have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (s + r * (t - s)))
          ((t - s) * Real.exp (s + u * (t - s))) u := by
        have h1 : HasDerivAt (fun r : ℝ ↦ s + r * (t - s)) (t - s) u := by
          simpa only [one_mul] using ((hasDerivAt_id' u).mul_const (t - s)).const_add s
        exact ((Real.hasDerivAt_exp _).comp u h1).congr_deriv (mul_comm _ _)
      have hcoe_d : HasDerivAt (coe ∘ c)
          (WithLp.toLp 2 ((0 : E), (t - s) * Real.exp (s + u * (t - s)))) u := by
        rw [hc_eq]
        exact (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.hasFDerivAt
          |>.comp_hasDerivAt u ((hasDerivAt_const u (0 : E)).prodMk hexp_d)
      have hcast : tangentSpaceCastModel J (c u) (mfderiv 𝓘(ℝ, ℝ) J c u (1 : ℝ)) =
          WithLp.toLp 2 ((0 : E), (t - s) * Real.exp (s + u * (t - s))) := by
        rw [hcast_curve c u (hc_m.mdifferentiable one_ne_zero u), hcoe_d.hasFDerivAt.fderiv]
        simp
      rw [← ofReal_norm, norm_def, hcast, WithLp.prod_norm_eq_of_L2]
      simp only [c, height_verticalGeodesicLine, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
        zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_sub_comm]
      rw [Real.sqrt_sq (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le),
        mul_div_cancel_right₀ _ (Real.exp_pos _).ne']
    calc ∫⁻ u in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) J c u (1 : ℝ)‖ₑ
        = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal |s - t| :=
          MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ hvel u
      _ = ENNReal.ofReal |s - t| := by simp
  · refine le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
    let f : ℝ → ℝ := fun u ↦ Real.log (height (γ u))
    have hlog_smooth : ContMDiff J 𝓘(ℝ, ℝ) 1 (fun x : UpperHalfSpace E ↦ Real.log (height x)) := by
      have hfun : (fun x : UpperHalfSpace E ↦ Real.log (height x)) =
          (fun p : WithLp 2 (E × ℝ) ↦ Real.log p.snd) ∘ coe := funext fun x ↦ by simp [snd_coe]
      rw [hfun]
      intro x
      have hne : (WithLp.sndL 2 ℝ E ℝ) (coe x) ≠ 0 := by
        simpa only [WithLp.sndL_apply, snd_coe] using (height_pos x).ne'
      have h1 : ContDiffAt ℝ 1 (fun p : WithLp 2 (E × ℝ) ↦ Real.log p.snd) (coe x) :=
        ((WithLp.sndL 2 ℝ E ℝ).contDiff.contDiffAt.log hne).of_le le_top
      exact h1.contMDiffAt.comp x ((contMDiff_coe (E := E)).of_le (by simp) x)
    have hdist_le : ENNReal.ofReal |s - t| ≤ pathELength 𝓘(ℝ, ℝ) f 0 1 := by
      have h1' := riemannianEDist_le_pathELength (I := 𝓘(ℝ, ℝ)) (x := s) (y := t)
        (hlog_smooth.comp_contMDiffOn hγ) (by simp [h0]) (by simp [h1]) zero_le_one
      rwa [← IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ)), edist_dist, Real.dist_eq] at h1'
    refine hdist_le.trans ?_
    rw [pathELength_eq_lintegral_mfderiv_Ioo, pathELength_eq_lintegral_mfderiv_Ioo]
    refine MeasureTheory.setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_
    have hγu : MDifferentiableAt 𝓘(ℝ, ℝ) J γ u :=
      (hγ.contMDiffAt (Icc_mem_nhds hu.1 hu.2)).mdifferentiableAt one_ne_zero
    have hcoe_γu : DifferentiableAt ℝ (coe ∘ γ) u :=
      ((contMDiff_coe.mdifferentiable (by simp) (γ u)).comp u hγu).differentiableAt
    have hlog_d : HasFDerivAt (fun p : WithLp 2 (E × ℝ) ↦ Real.log p.snd)
        ((height (γ u))⁻¹ • WithLp.sndL 2 ℝ E ℝ) (coe (γ u)) := by
      have hd : HasDerivAt Real.log (height (γ u))⁻¹ (WithLp.sndL 2 ℝ E ℝ (coe (γ u))) := by
        simpa only [WithLp.sndL_apply, snd_coe] using Real.hasDerivAt_log (height_pos (γ u)).ne'
      exact hd.comp_hasFDerivAt (coe (γ u)) (WithLp.sndL 2 ℝ E ℝ).hasFDerivAt
    have hf_eq : f = (fun p : WithLp 2 (E × ℝ) ↦ Real.log p.snd) ∘ (coe ∘ γ) :=
      funext fun r ↦ by simp [f, snd_coe]
    have hfd : HasFDerivAt f
        (((height (γ u))⁻¹ • WithLp.sndL 2 ℝ E ℝ).comp (fderiv ℝ (coe ∘ γ) u)) u :=
      hf_eq ▸ hlog_d.comp u hcoe_γu.hasFDerivAt
    have hnorm_f : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f u (1 : ℝ)‖ =
        ‖(((height (γ u))⁻¹ • WithLp.sndL 2 ℝ E ℝ).comp (fderiv ℝ (coe ∘ γ) u)) (1 : ℝ)‖ := by
      rw [norm_tangentSpace_vectorSpace, hfd.hasMFDerivAt.mfderiv,
        NormedSpace.fromTangentSpace_apply]
      rfl
    have hnorm_γ : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) γ u (1 : ℝ)‖ =
        ‖fderiv ℝ (coe ∘ γ) u (1 : ℝ)‖ / height (γ u) := by
      rw [norm_def]; exact congrArg (‖·‖ / height (γ u)) (hcast_curve γ u hγu)
    change ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f u (1 : ℝ)‖ₑ ≤
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, WithLp 2 (E × ℝ)) γ u (1 : ℝ)‖ₑ
    rw [← ofReal_norm, ← ofReal_norm, hnorm_f, hnorm_γ]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ContinuousLinearMap.comp_apply, smul_apply, WithLp.sndL_apply,
      smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (height_pos (γ u)),
      inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (height_pos (γ u)).le
    simpa only [Real.norm_eq_abs] using WithLp.norm_snd_le (x := fderiv ℝ (coe ∘ γ) u (1 : ℝ))

/-- **Under standard Lean axioms, hypothesis-sharpness counterexample 1 (dropping `Ric ≥ 0`:
hyperbolic plane `ℍ²`).**
The upper half-space model `ℍ² = UpperHalfSpace (EuclideanSpace ℝ (Fin 1))` is geodesically
complete everywhere, connected, and contains a geodesic line, yet has strictly negative Ricci
curvature on every nonzero tangent vector and admits no smooth Riemannian isometry from any product
`ℝ × N` (with `N` a finite-dimensional smooth Hausdorff Riemannian manifold). -/
theorem cheegerGromoll_sharpness_hyperbolicPlane :
    let H2 := UpperHalfSpace (EuclideanSpace ℝ (Fin 1))
    let J := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
    ConnectedSpace H2 ∧
    (∀ x : H2, IsGeodesicallyCompleteAt J H2 x) ∧
    (∃ γ : ℝ → H2, IsGeodesicLine J γ) ∧
    (∀ (x : H2) (v : TangentSpace J x), v ≠ 0 →
      (leviCivitaConnection J H2).ricciTensor x v v < 0) ∧
    (∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
      (G : Type) [TopologicalSpace G] (K : ModelWithCorners ℝ F G)
      (N : Type) [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold K ∞ N]
      [RiemannianBundle (fun y : N ↦ TangentSpace K y)]
      [IsContMDiffRiemannianBundle K ∞ F (fun y : N ↦ TangentSpace K y)],
      ¬ Nonempty (RiemannianIsometry (𝓘(ℝ, ℝ).prod K) J (ℝ × N) H2)) := by
  let H2 := UpperHalfSpace (EuclideanSpace ℝ (Fin 1))
  let J := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
  refine ⟨inferInstance, ?_, ⟨verticalGeodesicLine, isGeodesicLine_verticalGeodesicLine⟩, ?_, ?_⟩
  · intro x
    let _ : MetricSpace H2 := MetricSpace.ofRiemannianMetric J H2
    have _ : CompleteSpace H2 := completeSpace_of_riemannianMetric (E := EuclideanSpace ℝ (Fin 1))
    exact isGeodesicallyCompleteAt_of_completeSpace (I := J) x
  · intro x v hv
    rw [ricciTensor_eq, finrank_euclideanSpace_fin, real_inner_self_eq_norm_sq, Nat.cast_one]
    have hpos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    nlinarith
  · intro F _ _ _ G _ K N _ _ _ _ _ _
    rintro ⟨Φ⟩
    obtain ⟨v, hv_norm, hv_ric⟩ :=
      ricciTensor_eq_zero_of_splitting Φ (verticalGeodesicLine 0)
    rw [ricciTensor_eq, finrank_euclideanSpace_fin, real_inner_self_eq_norm_sq, hv_norm] at hv_ric
    norm_num at hv_ric

end UpperHalfSpace

/-- **Under standard Lean axioms, hypothesis-sharpness counterexample 2 (dropping existence of a
geodesic line: round
unit spheres `Sⁿ` for `n ≥ 2`).** Every round unit `n`-sphere (`n ≥ 2`) is geodesically complete
everywhere, connected, and has strictly positive (in particular nonnegative) Ricci curvature, yet
contains no geodesic line and admits no smooth Riemannian isometry from any product `ℝ × N`. -/
theorem cheegerGromoll_sharpness_sphere {n : ℕ} (hn : 2 ≤ n) :
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    ConnectedSpace S ∧
    (∀ p : S, IsGeodesicallyCompleteAt (𝓡 n) S p) ∧
    (∀ (p : S) (v : TangentSpace (𝓡 n) p),
      0 ≤ (leviCivitaConnection (𝓡 n) S).ricciTensor p v v) ∧
    (∀ (p : S) (v : TangentSpace (𝓡 n) p), v ≠ 0 →
      0 < (leviCivitaConnection (𝓡 n) S).ricciTensor p v v) ∧
    (¬ ∃ γ : ℝ → S, IsGeodesicLine (𝓡 n) γ) ∧
    (∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      (G : Type) [TopologicalSpace G] (K : ModelWithCorners ℝ F G)
      (N : Type) [TopologicalSpace N] [ChartedSpace G N]
      [RiemannianBundle (fun y : N ↦ TangentSpace K y)],
      ¬ Nonempty (RiemannianIsometry (𝓘(ℝ, ℝ).prod K) (𝓡 n) (ℝ × N) S)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : NeZero n := ⟨by omega⟩
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
  have _ : ConnectedSpace S := connectedSpace_sphere n
  have _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
      (fun p : S ↦ TangentSpace (𝓡 n) p) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓡 n) (n := ∞)
  have hpos_coeff : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  refine ⟨inferInstance, fun p ↦ isGeodesicallyCompleteAt_of_compactSpace (I := 𝓡 n) p,
    ?_, ?_, ?_, ?_⟩
  · intro p v
    rw [ricciTensor_sphere, real_inner_self_eq_norm_sq]
    exact mul_nonneg hpos_coeff.le (sq_nonneg _)
  · intro p v hv
    rw [ricciTensor_sphere, real_inner_self_eq_norm_sq]
    exact mul_pos hpos_coeff (sq_pos_of_pos (norm_pos_iff.mpr hv))
  · rintro ⟨γ, hγ⟩
    exact hγ.not_compactSpace inferInstance
  · intro F _ _ G _ K N _ _ _
    exact not_nonempty_riemannianIsometry_prod_real_of_compactSpace (I := 𝓡 n) (M := S) (J := K)

end TauCeti

end
