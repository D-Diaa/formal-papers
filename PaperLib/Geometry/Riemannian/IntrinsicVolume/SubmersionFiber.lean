/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.Riemannian.Submersion.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

import PaperLib.Geometry.Riemannian.IntrinsicVolume.GaussBonnet
import TauCeti.Geometry.Manifold.Flow.Related
import TauCeti.Geometry.Manifold.Riemannian.Submersion.Connection

/-!
# Regular Fiber Geometry and Local Trivializations of Riemannian Submersions

Establishes the regular submanifold structure, induced pullback Riemannian metric, and Riemannian
volume measure on every fiber `Z_b = π⁻¹({b})` of a smooth Riemannian submersion `π : M → B`, and
constructs smooth horizontal-flow local trivializations around every base point, proving fiber
diffeomorphism invariance and constancy of the topological Euler characteristic over connected
bases under standard Lean axioms.

## Main declarations

- `PaperLib.IsRiemannianSubmersion.fiberChartedSpace`: regular-fiber charted space on
  `{x : M // π x = b}`.
- `PaperLib.IsRiemannianSubmersion.isManifold_fiber`: smooth manifold structure on
  `{x : M // π x = b}`.
- `PaperLib.IsRiemannianSubmersion.isSmoothEmbedding_fiberVal`: smooth embedding of
  `{x : M // π x = b}` into `M`.
- `PaperLib.IsRiemannianSubmersion.range_mfderiv_fiberVal`: identification of the tangent image of
  the fiber inclusion with `ker (dπ)`.
- `PaperLib.IsRiemannianSubmersion.fiberMetric`: smooth pullback Riemannian metric on
  `{x : M // π x = b}`.
- `PaperLib.IsRiemannianSubmersion.fiberVolume`,
  `PaperLib.IsRiemannianSubmersion.integral_fiberVolume`, and
  `PaperLib.IsRiemannianSubmersion.lintegral_fiberVolume`: Riemannian volume measure on
  `{x : M // π x = b}` and transport lemmas for fiber integrals.
- `PaperLib.IsRiemannianSubmersion.compactSpace_fiber`,
  `PaperLib.IsRiemannianSubmersion.t2Space_fiber`, and
  `PaperLib.IsRiemannianSubmersion.finiteCWType_fiber`: compactness, Hausdorff separation, and
  finite CW type of fibers of a Riemannian submersion from a compact Hausdorff boundaryless
  manifold.
- `PaperLib.IsRiemannianSubmersion.exists_localTrivialization`: Ehresmann-type horizontal-flow local
  trivialization `Z_{b₀} × U ≃ₘ π⁻¹(U)`.
- `PaperLib.IsRiemannianSubmersion.diffeomorph_fiber` and
  `PaperLib.IsRiemannianSubmersion.eulerChar_fiber_eq`: fiber diffeomorphism invariance and
  constancy of the topological Euler characteristic over a connected base.
-/

public section

noncomputable section

open Bundle (ContMDiffRiemannianMetric RiemannianBundle TotalSpace)
open FiberBundle Filter MeasureTheory Module Riemannian.Tensor Set TauCeti Topology
open scoped Bundle ContDiff ENNReal InnerProductSpace Manifold

namespace PaperLib.IsRiemannianSubmersion

/-! ### 1. Submersion fibers, induced pullback metric, and fiber volume -/

section FiberStructure

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B]
  [RiemannianBundle (fun y : B ↦ TangentSpace J y)]
  {p : M → B}

/-- Every point of the base is a regular value of a smooth Riemannian submersion. -/
private theorem isRegularValue_of_isRiemannianSubmersion
    (h : IsRiemannianSubmersion I J p) (b : B) :
    IsRegularValue I J p b := by
  rw [isRegularValue_iff]
  intro x _
  exact isRegularPoint_iff.2 (h.isSubmersion.surjective_mfderiv (by simp) x)

/-- Each fiber of a submersion from a compact manifold into a Hausdorff base is compact. -/
theorem compactSpace_fiber (h : IsRiemannianSubmersion I J p)
    [CompactSpace M] [T2Space B] (b : B) :
    CompactSpace {x : M // p x = b} := by
  have hcl : IsClosed {x : M | p x = b} :=
    isClosed_singleton.preimage h.isSubmersion.contMDiff.continuous
  exact isCompact_iff_compactSpace.mp hcl.isCompact

/-- Each fiber of a submersion from a Hausdorff manifold is Hausdorff. -/
theorem t2Space_fiber (_h : IsRiemannianSubmersion I J p) [T2Space M] (b : B) :
    T2Space {x : M // p x = b} :=
  inferInstance

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
  [FiniteDimensional ℝ F] [J.Boundaryless] [IsManifold J ∞ B]

/-- Regular-fiber charted space structure on `{x : M // p x = b}`, modelled on
`Fin (finrank ℝ E - finrank ℝ F) → ℝ`. -/
@[expose, instance_reducible]
def fiberChartedSpace (h : IsRiemannianSubmersion I J p) (b : B) :
    ChartedSpace (Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) {x : M // p x = b} :=
  TauCeti.regularFiberChartedSpace (by simp) h.isSubmersion.contMDiff
    BoundarylessManifold.isInteriorPoint
    (by
      rw [isRegularValue_iff]
      intro x _
      exact isRegularPoint_iff.2 (h.isSubmersion.surjective_mfderiv (by simp) x))

/-- Each fiber `{x : M // p x = b}` of a smooth Riemannian submersion is a smooth manifold of
dimension `dim M - dim B`. -/
theorem isManifold_fiber (h : IsRiemannianSubmersion I J p) (b : B) :
    let _ := fiberChartedSpace h b
    IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) ∞
      {x : M // p x = b} :=
  TauCeti.isManifold_regularFiber (by simp) h.isSubmersion.contMDiff
    BoundarylessManifold.isInteriorPoint (isRegularValue_of_isRiemannianSubmersion h b)

/-- The canonical inclusion `{x : M // p x = b} → M` is a smooth embedding. -/
theorem isSmoothEmbedding_fiberVal (h : IsRiemannianSubmersion I J p) (b : B) :
    let _ := fiberChartedSpace h b
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) I ∞
      (Subtype.val : {x : M // p x = b} → M) :=
  TauCeti.isSmoothEmbedding_coe_regularFiber (by simp) h.isSubmersion.contMDiff
    BoundarylessManifold.isInteriorPoint (isRegularValue_of_isRiemannianSubmersion h b)

/-- The differential of the fiber inclusion maps `T_z Z_b` onto the vertical space
`ker (dp_{z})`. -/
theorem range_mfderiv_fiberVal (h : IsRiemannianSubmersion I J p) (b : B) :
    let _ := fiberChartedSpace h b
    ∀ z : {x : M // p x = b},
      (mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) I
        (Subtype.val : {x : M // p x = b} → M) z).range =
        (mfderiv I J p z.1).ker :=
  TauCeti.range_mfderiv_coe_regularFiber (by simp) h.isSubmersion.contMDiff
    BoundarylessManifold.isInteriorPoint (isRegularValue_of_isRiemannianSubmersion h b)

/-- Each fiber of a smooth Riemannian submersion from a compact Hausdorff boundaryless manifold
has finite CW type. -/
theorem finiteCWType_fiber (h : IsRiemannianSubmersion I J p)
    [CompactSpace M] [T2Space M] [T2Space B] (b : B) :
    FiniteCWType {x : M // p x = b} := by
  let _ := fiberChartedSpace h b
  have _ := isManifold_fiber h b
  have _ := compactSpace_fiber h b
  have _ := t2Space_fiber h b
  exact PaperLib.Riemannian.finiteCWType_of_closedManifold
    𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) {x : M // p x = b}

/-- The smooth pullback Riemannian metric `ι_b^* g_M` on the fiber `{x : M // p x = b}`. -/
@[expose]
def fiberMetric (h : IsRiemannianSubmersion I J p)
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (b : B) :
    let _ := fiberChartedSpace h b
    let _ := isManifold_fiber h b
    ContMDiffRiemannianMetric 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) ∞
      (Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
      (fun z : {x : M // p x = b} ↦
        TangentSpace (M := {x : M // p x = b})
          𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) z) := by
  let _ := fiberChartedSpace h b
  let _ := isManifold_fiber h b
  let _ : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) 1
      {x : M // p x = b} := (isManifold_fiber h b).of_le (by simp)
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  exact gM.pullback (I := 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ))
    (Subtype.val : {x : M // p x = b} → M)
    (by simpa using (isSmoothEmbedding_fiberVal h b).contMDiff)
    ((isSmoothEmbedding_fiberVal h b).isImmersion.mfderiv_injective (by simp))

/-- Pointwise evaluation of the pullback Riemannian metric `fiberMetric h b` on
`{x : M // p x = b}`. -/
@[simp]
theorem fiberMetric_inner (h : IsRiemannianSubmersion I J p)
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (b : B)
    (z : {x : M // p x = b}) :
    let _ := fiberChartedSpace h b
    let _ := isManifold_fiber h b
    ∀ (v w : TangentSpace (M := {x : M // p x = b})
        𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) z),
      (fiberMetric h b).inner z v w =
        ⟪mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) I
            (Subtype.val : {x : M // p x = b} → M) z v,
          mfderiv 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) I
            (Subtype.val : {x : M // p x = b} → M) z w⟫_ℝ := by
  let _ := fiberChartedSpace h b
  let _ := isManifold_fiber h b
  intro _ _ v w
  rw [fiberMetric, ContMDiffRiemannianMetric.pullback_inner,
    ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
  rfl

/-- The Riemannian volume measure on the fiber `{x : M // p x = b}`, pushed forward from
`WithMetric (fiberMetric h b)`. -/
@[expose]
def fiberVolume (h : IsRiemannianSubmersion I J p)
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [CompactSpace M] [T2Space B] [MeasurableSpace M] (b : B) :
    Measure {x : M // p x = b} :=
  let _ := fiberChartedSpace h b
  let _ := isManifold_fiber h b
  let _ : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) 1
      {x : M // p x = b} := (isManifold_fiber h b).of_le (by simp)
  have _ := compactSpace_fiber h b
  let K := 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
  (TauCeti.riemannianVolume K (TauCeti.WithMetric (fiberMetric h b))).map
    TauCeti.WithMetric.ofWithMetric

/-- Definitional unfolding of `PaperLib.IsRiemannianSubmersion.fiberVolume`. -/
theorem fiberVolume_def (h : IsRiemannianSubmersion I J p)
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [CompactSpace M] [T2Space B] [MeasurableSpace M] (b : B) :
    fiberVolume h b =
      let _ := fiberChartedSpace h b
      let _ := isManifold_fiber h b
      let _ : IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ) 1
          {x : M // p x = b} := (isManifold_fiber h b).of_le (by simp)
      have _ := compactSpace_fiber h b
      let K := 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
      (TauCeti.riemannianVolume K (TauCeti.WithMetric (fiberMetric h b))).map
        TauCeti.WithMetric.ofWithMetric :=
  rfl

/-- Bochner integration against `fiberVolume h b` reduces to integration on
`WithMetric (fiberMetric h b)`. -/
@[simp]
theorem integral_fiberVolume (h : IsRiemannianSubmersion I J p)
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [CompactSpace M] [T2Space B] [MeasurableSpace M] [BorelSpace M] (b : B)
    {f : {x : M // p x = b} → ℝ} (hf : Continuous f) :
    let := fiberChartedSpace h b
    have := isManifold_fiber h b
    have := compactSpace_fiber h b
    ∫ z, f z ∂fiberVolume h b =
      ∫ z, f z.ofWithMetric ∂TauCeti.riemannianVolume
        𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
        (TauCeti.WithMetric (fiberMetric h b)) := by
  let := fiberChartedSpace h b
  have := isManifold_fiber h b
  have := compactSpace_fiber h b
  let K := 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
  exact integral_map (TauCeti.WithMetric.continuous_ofWithMetric (I := K)).aemeasurable
    hf.aestronglyMeasurable

/-- Lower Lebesgue integration against `fiberVolume h b` reduces to integration on
`WithMetric (fiberMetric h b)`. -/
theorem lintegral_fiberVolume (h : IsRiemannianSubmersion I J p)
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [CompactSpace M] [T2Space B] [MeasurableSpace M] [BorelSpace M] (b : B)
    {f : {x : M // p x = b} → ℝ≥0∞} (hf : Measurable f) :
    let := fiberChartedSpace h b
    have := isManifold_fiber h b
    have := compactSpace_fiber h b
    ∫⁻ z, f z ∂fiberVolume h b =
      ∫⁻ z, f z.ofWithMetric ∂TauCeti.riemannianVolume
        𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
        (TauCeti.WithMetric (fiberMetric h b)) := by
  let := fiberChartedSpace h b
  have := isManifold_fiber h b
  have := compactSpace_fiber h b
  let K := 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
  exact lintegral_map hf (TauCeti.WithMetric.continuous_ofWithMetric (I := K)).measurable

end FiberStructure

/-! ### 2. Horizontal-Flow Local Trivialization and Fiber Euler Characteristic Invariance -/

section BumpFlow

variable
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [T2Space B]
  [IsManifold J ∞ B] [BoundarylessManifold J B]

omit [FiniteDimensional ℝ F] [T2Space B] [IsManifold J ∞ B] [BoundarylessManifold J B] in
/-- The inner ball `Metric.ball (extChartAt J b₀ b₀) ρ.rIn` lies inside
`(extChartAt J b₀).target`. -/
private lemma ball_rIn_subset_extChartAt_target
    (b₀ : B) (ρ : SmoothBumpFunction J b₀) :
    Metric.ball (extChartAt J b₀ b₀) ρ.rIn ⊆ (extChartAt J b₀).target := by
  refine Subset.trans (Metric.ball_subset_closedBall.trans
    (Metric.closedBall_subset_closedBall ρ.rIn_lt_rOut.le)) ?_
  have hcb := ρ.closedBall_subset
  rwa [J.range_eq_univ, inter_univ] at hcb

/-- Along a chart coordinate direction `bF k` inside the inner ball of a smooth bump function
`ρ` at `b₀`, the global flow of `ρ • chartLocalFrame b₀ k` translates in `extChartAt J b₀` by
`t • bF k`. -/
private theorem globalFlow_bumpChartLocalFrame_eq
    (b₀ : B) (ρ : SmoothBumpFunction J b₀) (k : Fin (Module.finrank ℝ F))
    (hY : ContMDiff J J.tangent 1
      (T% ((ρ : B → ℝ) • chartLocalFrame (I := J) b₀ k)))
    (hYc : IsCompleteVectorField
      ((ρ : B → ℝ) • chartLocalFrame (I := J) b₀ k))
    {w : F} (hw : ‖w - extChartAt J b₀ b₀‖ < ρ.rIn / 2)
    {t : ℝ} (ht : |t| * ‖Module.finBasis ℝ F k‖ < ρ.rIn / 2) :
    TauCeti.globalFlow ((ρ : B → ℝ) • chartLocalFrame (I := J) b₀ k)
        hY hYc t ((extChartAt J b₀).symm w) =
      (extChartAt J b₀).symm (w + t • Module.finBasis ℝ F k) := by
  set φ := extChartAt J b₀
  set c₀ := φ b₀
  set v₀ := Module.finBasis ℝ F k
  by_cases hv₀ : ‖v₀‖ = 0
  · have hv₀_zero : v₀ = 0 := norm_eq_zero.mp hv₀
    have hY_zero : ∀ y,
        ((ρ : B → ℝ) • chartLocalFrame (I := J) b₀ k) y = 0 := fun y ↦ by
      simp [chartLocalFrame_eq_symmL, v₀, hv₀_zero]
    rw [hv₀_zero, smul_zero, add_zero]
    exact (TauCeti.forall_globalFlow_eq_self_iff hY hYc _).2 (hY_zero _) t
  · have hv₀_pos : 0 < ‖v₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv₀)
    set r₀ : ℝ := ρ.rIn / (2 * ‖v₀‖)
    have hr₀_pos : 0 < r₀ := div_pos ρ.rIn_pos (by positivity)
    have ht_lt : |t| < r₀ := by
      dsimp only [r₀]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hball_sub : Metric.ball c₀ ρ.rIn ⊆ φ.target :=
      ball_rIn_subset_extChartAt_target b₀ ρ
    let γ : ℝ → B := fun s ↦ φ.symm (w + s • v₀)
    have hmem_ball (s : ℝ) (hs : s ∈ Set.Ioo (-r₀) r₀) :
        w + s • v₀ ∈ Metric.ball c₀ ρ.rIn := by
      have hs_abs : |s| < r₀ := abs_lt.mpr hs
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖(w + s • v₀) - c₀‖ = ‖(w - c₀) + s • v₀‖ := by abel_nf
        _ ≤ ‖w - c₀‖ + ‖s • v₀‖ := norm_add_le _ _
        _ = ‖w - c₀‖ + |s| * ‖v₀‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ‖w - c₀‖ + r₀ * ‖v₀‖ := by nlinarith [norm_nonneg v₀]
        _ < ρ.rIn / 2 + ρ.rIn / 2 := by
          have hr_eq : r₀ * ‖v₀‖ = ρ.rIn / 2 := by
            dsimp only [r₀]; field_simp
          linarith
        _ = ρ.rIn := add_halves _
    have hγ_curve : IsMIntegralCurveOn γ
        ((ρ : B → ℝ) • chartLocalFrame (I := J) b₀ k) (Set.Ioo (-r₀) r₀) := by
      intro s hs
      have hws : w + s • v₀ ∈ Metric.ball c₀ ρ.rIn := hmem_ball s hs
      have hwt : w + s • v₀ ∈ φ.target := hball_sub hws
      have hγs_src : γ s ∈ (chartAt G b₀).source := by
        rw [← extChartAt_source J b₀]
        exact φ.map_target hwt
      have hφγs : φ (γ s) = w + s • v₀ := φ.right_inv hwt
      have hρs : ρ (γ s) = 1 := by
        refine ρ.one_of_dist_le hγs_src ?_
        rw [hφγs]
        exact le_of_lt (Metric.mem_ball.mp hws)
      have hline : HasDerivAt (fun u : ℝ ↦ w + u • v₀) v₀ s := by
        simpa using ((hasDerivAt_id' s).smul_const v₀).const_add w
      have hmd : MDifferentiableAt 𝓘(ℝ, F) J φ.symm (w + s • v₀) := by
        have h1 := mdifferentiableWithinAt_extChartAt_symm (I := J) hwt
        rwa [J.range_eq_univ, mdifferentiableWithinAt_univ] at h1
      have hsymm : HasMFDerivAt 𝓘(ℝ, F) J φ.symm (w + s • v₀)
          (mfderivWithin 𝓘(ℝ, F) J φ.symm Set.univ (w + s • v₀)) := by
        rw [mfderivWithin_univ]
        exact hmd.hasMFDerivAt
      have hcomp := (hsymm.comp s hline.hasFDerivAt.hasMFDerivAt).hasMFDerivWithinAt (s := Set.univ)
      have hvec : mfderivWithin 𝓘(ℝ, F) J φ.symm Set.univ (w + s • v₀) v₀ =
          ((ρ : B → ℝ) • chartLocalFrame (I := J) b₀ k) (γ s) := by
        simp only [Pi.smul_apply', hρs, one_smul,
          chartLocalFrame_eq_symmL,
          TangentBundle.symmL_trivializationAt hγs_src]
        rw [← hφγs, J.range_eq_univ]
        rfl
      have hclm :
          (mfderivWithin 𝓘(ℝ, F) J φ.symm Set.univ (w + s • v₀)).comp
            (ContinuousLinearMap.toSpanSingleton ℝ v₀) =
          (1 : ℝ →L[ℝ] ℝ).smulRight
            (((ρ : B → ℝ) • chartLocalFrame (I := J) b₀ k) (γ s)) := by
        ext
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          one_apply_eq_self, one_smul]
        change mfderivWithin 𝓘(ℝ, F) J φ.symm Set.univ (w + s • v₀) ((1 : ℝ) • v₀) = _
        rw [one_smul]
        exact hvec
      rw [← hclm]
      exact hcomp.mono (Set.subset_univ _)
    have hγ0 : γ 0 = φ.symm w := by simp [γ]
    have ht_mem : t ∈ Set.Ioo (-r₀) r₀ := abs_lt.mp ht_lt
    rw [← TauCeti.flowOf_eq_globalFlow hY hYc, TauCeti.flowOf_apply]
    exact hγ_curve.eqOn_maximalIntegralCurve hY
      (Set.mem_Ioo.mpr ⟨neg_lt_zero.mpr hr₀_pos, hr₀_pos⟩) hγ0 ht_mem

end BumpFlow

section FlowComposition

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] in
private theorem fin_foldl_diffeo_init (k : ℕ) (a : M ≃ₘ^∞⟮I, I⟯ M)
    (g : Fin k → M ≃ₘ^∞⟮I, I⟯ M) (y : M) :
    (Fin.foldl k (fun acc i ↦ (g i).trans acc) a) y =
      a ((Fin.foldl k (fun acc i ↦ (g i).trans acc) (Diffeomorph.refl I M ∞)) y) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ihk =>
    rw [Fin.foldl_succ, Fin.foldl_succ, ihk ((g 0).trans a),
      ihk ((g 0).trans (Diffeomorph.refl I M ∞))]
    simp only [Diffeomorph.coe_trans, Diffeomorph.coe_refl, Function.comp_apply, id_eq]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] in
private theorem fin_foldr_diffeo_init (k : ℕ) (g : Fin k → M ≃ₘ^∞⟮I, I⟯ M)
    (b : M ≃ₘ^∞⟮I, I⟯ M) (z : M) :
    (Fin.foldr k (fun i acc ↦ acc.trans (g i)) b) z =
      (Fin.foldr k (fun i acc ↦ acc.trans (g i)) (Diffeomorph.refl I M ∞)) (b z) := by
  induction k with
  | zero => rfl
  | succ k ihk =>
    rw [Fin.foldr_succ, Fin.foldr_succ]
    simp only [Diffeomorph.coe_trans, Function.comp_apply]
    rw [ihk]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] in
private theorem fin_foldr_symm_foldl_self :
    ∀ (n : ℕ) (g : Fin n → ℝ → M ≃ₘ^∞⟮I, I⟯ M) (u : Fin n → ℝ) (x : M),
      (Fin.foldr n (fun k acc ↦ (g k (u k)).symm.trans acc) (Diffeomorph.refl I M ∞))
        ((Fin.foldl n (fun acc k ↦ (g k (u k)).trans acc) (Diffeomorph.refl I M ∞)) x) = x
  | 0, _, _, x => rfl
  | n + 1, g, u, x => by
    rw [Fin.foldl_succ, Fin.foldr_succ, fin_foldl_diffeo_init]
    simp only [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_refl, id_eq,
      Diffeomorph.symm_apply_apply]
    exact fin_foldr_symm_foldl_self n (fun k ↦ g k.succ) (fun k ↦ u k.succ) x

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] [BoundarylessManifold I M] in
private theorem fin_foldl_foldr_symm_self :
    ∀ (n : ℕ) (g : Fin n → ℝ → M ≃ₘ^∞⟮I, I⟯ M) (u : Fin n → ℝ) (x : M),
      (Fin.foldl n (fun acc k ↦ (g k (u k)).trans acc) (Diffeomorph.refl I M ∞))
        ((Fin.foldr n (fun k acc ↦ (g k (u k)).symm.trans acc) (Diffeomorph.refl I M ∞)) x) = x
  | 0, _, _, x => rfl
  | n + 1, g, u, x => by
    rw [Fin.foldl_succ, Fin.foldr_succ, fin_foldl_diffeo_init]
    simp only [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_refl, id_eq]
    rw [fin_foldl_foldr_symm_self n (fun k ↦ g k.succ) (fun k ↦ u k.succ) ((g 0 (u 0)).symm x),
      Diffeomorph.apply_symm_apply]

private theorem contMDiff_fin_foldl_globalFlow :
    ∀ (n : ℕ) (V : Fin n → Π x : M, TangentSpace I x)
      (_hVc : ∀ k, ContMDiff I I.tangent 1 (T% (V k)))
      (hVcomp : ∀ k, IsCompleteVectorField (V k))
      (hVsm : ∀ k, CMDiff ∞ (T% (V k))),
      ContMDiff (𝓘(ℝ, Fin n → ℝ).prod I) I ∞
        (fun q : (Fin n → ℝ) × M ↦
          (Fin.foldl n (fun acc k ↦
            (globalFlowDiffeomorph (hVcomp k) le_top (hVsm k) (q.1 k)).trans acc)
            (Diffeomorph.refl I M ∞)) q.2)
  | 0, _, _, _, _ => contMDiff_snd
  | n + 1, V, _hVc, hVcomp, hVsm => by
    have hstep : ContMDiff (𝓘(ℝ, Fin (n + 1) → ℝ).prod I) I ∞
        (fun q : (Fin (n + 1) → ℝ) × M ↦
          globalFlow (V (Fin.last n)) (_hVc (Fin.last n)) (hVcomp (Fin.last n))
            (q.1 (Fin.last n)) q.2) :=
      (contMDiff_globalFlow_uncurry (hVcomp (Fin.last n)) le_top (hVsm (Fin.last n))).comp
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ)
          (Fin.last n)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    have htail : ContMDiff (𝓘(ℝ, Fin (n + 1) → ℝ).prod I) (𝓘(ℝ, Fin n → ℝ).prod I) ∞
        (fun q : (Fin (n + 1) → ℝ) × M ↦ ((fun k : Fin n ↦ q.1 k.castSucc),
          globalFlow (V (Fin.last n)) (_hVc (Fin.last n)) (hVcomp (Fin.last n))
            (q.1 (Fin.last n)) q.2)) := by
      refine ContMDiff.prodMk ?_ hstep
      rw [contMDiff_pi_module_iff]
      intro k
      exact (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) ↦ ℝ) k.castSucc).contMDiff.comp contMDiff_fst
    have ih := contMDiff_fin_foldl_globalFlow n (fun k ↦ V k.castSucc) (fun k ↦ _hVc k.castSucc)
      (fun k ↦ hVcomp k.castSucc) (fun k ↦ hVsm k.castSucc)
    convert ih.comp htail using 1
    ext q
    rw [Fin.foldl_succ_last]
    simp [globalFlowDiffeomorph_apply]

private theorem contMDiff_fin_foldr_globalFlow_symm :
    ∀ (n : ℕ) (V : Fin n → Π x : M, TangentSpace I x)
      (_hVc : ∀ k, ContMDiff I I.tangent 1 (T% (V k)))
      (hVcomp : ∀ k, IsCompleteVectorField (V k))
      (hVsm : ∀ k, CMDiff ∞ (T% (V k))),
      ContMDiff (𝓘(ℝ, Fin n → ℝ).prod I) I ∞
        (fun q : (Fin n → ℝ) × M ↦
          (Fin.foldr n (fun k acc ↦
            (globalFlowDiffeomorph (hVcomp k) le_top (hVsm k) (q.1 k)).symm.trans acc)
            (Diffeomorph.refl I M ∞)) q.2)
  | 0, _, _, _, _ => contMDiff_snd
  | n + 1, V, _hVc, hVcomp, hVsm => by
    have hstep : ContMDiff (𝓘(ℝ, Fin (n + 1) → ℝ).prod I) I ∞
        (fun q : (Fin (n + 1) → ℝ) × M ↦
          globalFlow (V 0) (_hVc 0) (hVcomp 0) (-q.1 0) q.2) :=
      (contMDiff_globalFlow_uncurry (hVcomp 0) le_top (hVsm 0)).comp
        ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) 0).contMDiff.comp
          contMDiff_fst).neg).prodMk contMDiff_snd)
    have htail : ContMDiff (𝓘(ℝ, Fin (n + 1) → ℝ).prod I) (𝓘(ℝ, Fin n → ℝ).prod I) ∞
        (fun q : (Fin (n + 1) → ℝ) × M ↦ ((fun k : Fin n ↦ q.1 k.succ),
          globalFlow (V 0) (_hVc 0) (hVcomp 0) (-q.1 0) q.2)) := by
      refine ContMDiff.prodMk ?_ hstep
      rw [contMDiff_pi_module_iff]
      intro k
      exact (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (n + 1) ↦ ℝ) k.succ).contMDiff.comp contMDiff_fst
    have ih := contMDiff_fin_foldr_globalFlow_symm n (fun k ↦ V k.succ) (fun k ↦ _hVc k.succ)
      (fun k ↦ hVcomp k.succ) (fun k ↦ hVsm k.succ)
    convert ih.comp htail using 1
    ext q
    simp [Fin.foldr_succ, globalFlowDiffeomorph_symm_apply]

variable
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [T2Space B]

omit [T2Space B] in
private theorem foldl_bumpFlow_proj {p : M → B}
    (b₀ : B) (ρ : SmoothBumpFunction J b₀)
    (YBar : Fin (Module.finrank ℝ F) → Π x : M, TangentSpace I x)
    (hYBar_c1 : ∀ k, ContMDiff I I.tangent 1 (T% (YBar k)))
    (hYBar_comp : ∀ k, IsCompleteVectorField (YBar k))
    (hYBar_sm : ∀ k, CMDiff ∞ (T% (YBar k)))
    (hflow_proj : ∀ k t x, p x ∈ (extChartAt J b₀).source →
      p (globalFlow (YBar k) (hYBar_c1 k) (hYBar_comp k) t x) =
        (extChartAt J b₀).symm ((extChartAt J b₀) (p x) + t • Module.finBasis ℝ F k) ∨
      ¬ (‖(extChartAt J b₀) (p x) - extChartAt J b₀ b₀‖ < ρ.rIn / 2 ∧
         |t| * ‖Module.finBasis ℝ F k‖ < ρ.rIn / 2))
    {r : ℝ} (hr_pos : 0 < r)
    (hr_sum_lt : r * ∑ k : Fin (Module.finrank ℝ F), ‖Module.finBasis ℝ F k‖ < ρ.rIn / 2)
    (u : Fin (Module.finrank ℝ F) → ℝ) (hu : ∀ k, |u k| < r)
    (x : M) (hx : p x = b₀) :
    p ((Fin.foldl (Module.finrank ℝ F)
      (fun acc k ↦ (globalFlowDiffeomorph (hYBar_comp k) le_top (hYBar_sm k) (u k)).trans acc)
      (Diffeomorph.refl I M ∞)) x) =
      (extChartAt J b₀).symm (extChartAt J b₀ b₀ +
        ∑ k : Fin (Module.finrank ℝ F), u k • Module.finBasis ℝ F k) := by
  let m := Module.finrank ℝ F
  let bF := Module.finBasis ℝ F
  let φ := extChartAt J b₀
  let c₀ := φ b₀
  let step (i : Fin m) (t : ℝ) : M ≃ₘ^∞⟮I, I⟯ M :=
    globalFlowDiffeomorph (hYBar_comp i) le_top (hYBar_sm i) t
  suffices ∀ (n : ℕ) (hn : n ≤ m) (z : M),
      p z = φ.symm (c₀ + ∑ j : Fin (m - n), u ⟨j.1 + n, by omega⟩ • bF ⟨j.1 + n, by omega⟩) →
      p ((Fin.foldl n (fun acc (k : Fin n) ↦
        (step ⟨k.1, by omega⟩ (u ⟨k.1, by omega⟩)).trans acc)
        (Diffeomorph.refl I M ∞)) z) =
      φ.symm (c₀ + ∑ k : Fin m, u k • bF k) by
    exact this m le_rfl x (by simp [hx, c₀, φ.left_inv (mem_extChartAt_source (I := J) b₀)])
  intro n
  induction n with
  | zero =>
    intro _ z hz
    simp only [Fin.foldl_zero, Diffeomorph.coe_refl, id_eq, Nat.sub_zero, Nat.add_zero] at hz ⊢
    exact hz
  | succ n ih =>
    intro hn z hz
    have hlast : (⟨(Fin.last n).1, by omega⟩ : Fin m) = ⟨n, hn⟩ := Fin.ext (Fin.val_last n)
    have hcast (i : Fin n) : (⟨(Fin.castSucc i).1, by omega⟩ : Fin m) = ⟨i.1, by omega⟩ :=
      Fin.ext (Fin.val_castSucc i)
    rw [Fin.foldl_succ_last]
    simp only [Diffeomorph.coe_trans, Function.comp_apply, step, globalFlowDiffeomorph_apply,
      hlast, hcast]
    have hsum_step :
        (∑ j : Fin (m - (n + 1)), u ⟨j.1 + (n + 1), by omega⟩ • bF ⟨j.1 + (n + 1), by omega⟩) +
          u ⟨n, hn⟩ • bF ⟨n, hn⟩ =
        ∑ j : Fin (m - n), u ⟨j.1 + n, by omega⟩ • bF ⟨j.1 + n, by omega⟩ := by
      have hmn : m - n = (m - (n + 1)) + 1 := by omega
      let e : Fin ((m - (n + 1)) + 1) ≃ Fin (m - n) := finCongr hmn.symm
      rw [← e.sum_comp, Fin.sum_univ_succ]
      have hidx0 : (⟨(e 0).1 + n, by omega⟩ : Fin m) = ⟨n, hn⟩ :=
        Fin.ext (by simp [e])
      have hidx (j : Fin (m - (n + 1))) :
          (⟨(e j.succ).1 + n, by omega⟩ : Fin m) = ⟨j.1 + (n + 1), by omega⟩ :=
        Fin.ext (by simp [e]; omega)
      simp only [hidx0, hidx]
      abel
    have hw_norm :
        ‖(c₀ + ∑ j : Fin (m - (n + 1)),
          u ⟨j.1 + (n + 1), by omega⟩ • bF ⟨j.1 + (n + 1), by omega⟩) - c₀‖ < ρ.rIn / 2 := by
      rw [add_sub_cancel_left]
      let emb : Fin (m - (n + 1)) ↪ Fin m :=
        ⟨fun j ↦ ⟨j.1 + (n + 1), by omega⟩, fun x y h ↦ Fin.ext (by simp at h; omega)⟩
      have hmap2 : (∑ j : Fin (m - (n + 1)), r * ‖bF (emb j)‖) =
          ∑ k ∈ Finset.univ.map emb, r * ‖bF k‖ :=
        (Finset.sum_map Finset.univ emb (fun k ↦ r * ‖bF k‖)).symm
      calc ‖∑ j : Fin (m - (n + 1)),
            u ⟨j.1 + (n + 1), by omega⟩ • bF ⟨j.1 + (n + 1), by omega⟩‖
          ≤ ∑ j : Fin (m - (n + 1)),
              ‖u ⟨j.1 + (n + 1), by omega⟩ • bF ⟨j.1 + (n + 1), by omega⟩‖ := norm_sum_le _ _
        _ = ∑ j : Fin (m - (n + 1)),
              |u ⟨j.1 + (n + 1), by omega⟩| * ‖bF ⟨j.1 + (n + 1), by omega⟩‖ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j : Fin (m - (n + 1)), r * ‖bF (emb j)‖ :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hu _).le (norm_nonneg _)
        _ ≤ ∑ k : Fin m, r * ‖bF k‖ := by
            rw [hmap2]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ ↦ by positivity)
        _ = r * ∑ k : Fin m, ‖bF k‖ := (Finset.mul_sum _ _ _).symm
        _ < ρ.rIn / 2 := hr_sum_lt
    have ht_norm : |u ⟨n, hn⟩| * ‖bF ⟨n, hn⟩‖ < ρ.rIn / 2 := by
      have h1 : r * ‖bF ⟨n, hn⟩‖ ≤ r * ∑ k : Fin m, ‖bF k‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun k _ ↦ norm_nonneg _) (Finset.mem_univ _)) hr_pos.le
      have h2 : |u ⟨n, hn⟩| * ‖bF ⟨n, hn⟩‖ ≤ r * ‖bF ⟨n, hn⟩‖ :=
        mul_le_mul_of_nonneg_right (hu _).le (norm_nonneg _)
      linarith
    have hball_sub : Metric.ball c₀ ρ.rIn ⊆ φ.target :=
      ball_rIn_subset_extChartAt_target b₀ ρ
    have hw_mem : c₀ + ∑ j : Fin (m - (n + 1)),
        u ⟨j.1 + (n + 1), by omega⟩ • bF ⟨j.1 + (n + 1), by omega⟩ ∈ φ.target :=
      hball_sub (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith [ρ.rIn_pos]))
    have hpz_src : p z ∈ φ.source := by
      rw [hz]
      exact φ.map_target hw_mem
    have hz1 : p ((globalFlow (YBar ⟨n, hn⟩) (hYBar_c1 _) (hYBar_comp _)
        (u ⟨n, hn⟩) z)) =
        φ.symm (c₀ + ∑ j : Fin (m - n), u ⟨j.1 + n, by omega⟩ • bF ⟨j.1 + n, by omega⟩) := by
      have hpz_φ : φ (p z) = c₀ + ∑ j : Fin (m - (n + 1)),
          u ⟨j.1 + (n + 1), by omega⟩ • bF ⟨j.1 + (n + 1), by omega⟩ := by
        rw [hz]; exact φ.right_inv hw_mem
      have hst := hflow_proj ⟨n, hn⟩ (u ⟨n, hn⟩) z hpz_src
      rw [hpz_φ] at hst
      rcases hst with hok | hno
      · rw [hok, add_assoc, hsum_step]
      · exact absurd ⟨hw_norm, ht_norm⟩ hno
    exact ih (by omega) _ hz1

omit [T2Space B] in
private theorem foldr_bumpFlow_symm_proj {p : M → B}
    (b₀ : B) (ρ : SmoothBumpFunction J b₀)
    (YBar : Fin (Module.finrank ℝ F) → Π x : M, TangentSpace I x)
    (hYBar_c1 : ∀ k, ContMDiff I I.tangent 1 (T% (YBar k)))
    (hYBar_comp : ∀ k, IsCompleteVectorField (YBar k))
    (hYBar_sm : ∀ k, CMDiff ∞ (T% (YBar k)))
    (hflow_proj : ∀ k t x, p x ∈ (extChartAt J b₀).source →
      p (globalFlow (YBar k) (hYBar_c1 k) (hYBar_comp k) t x) =
        (extChartAt J b₀).symm ((extChartAt J b₀) (p x) + t • Module.finBasis ℝ F k) ∨
      ¬ (‖(extChartAt J b₀) (p x) - extChartAt J b₀ b₀‖ < ρ.rIn / 2 ∧
         |t| * ‖Module.finBasis ℝ F k‖ < ρ.rIn / 2))
    {r : ℝ} (hr_pos : 0 < r)
    (hr_sum_lt : r * ∑ k : Fin (Module.finrank ℝ F), ‖Module.finBasis ℝ F k‖ < ρ.rIn / 2)
    (u : Fin (Module.finrank ℝ F) → ℝ) (hu : ∀ k, |u k| < r)
    (x : M) (hx : p x = (extChartAt J b₀).symm (extChartAt J b₀ b₀ +
      ∑ k : Fin (Module.finrank ℝ F), u k • Module.finBasis ℝ F k)) :
    p ((Fin.foldr (Module.finrank ℝ F)
      (fun k acc ↦ (globalFlowDiffeomorph (hYBar_comp k) le_top (hYBar_sm k) (u k)).symm.trans acc)
      (Diffeomorph.refl I M ∞)) x) = b₀ := by
  let m := Module.finrank ℝ F
  let bF := Module.finBasis ℝ F
  let φ := extChartAt J b₀
  let c₀ := φ b₀
  let step (i : Fin m) (t : ℝ) : M ≃ₘ^∞⟮I, I⟯ M :=
    globalFlowDiffeomorph (hYBar_comp i) le_top (hYBar_sm i) t
  suffices ∀ (n s : ℕ) (hsn : s + n = m) (y : M),
      p y = φ.symm (c₀ + ∑ j : Fin (m - s), u ⟨j.1 + s, by omega⟩ • bF ⟨j.1 + s, by omega⟩) →
      p ((Fin.foldr n (fun (k : Fin n) acc ↦
        (step ⟨k.1 + s, by omega⟩ (u ⟨k.1 + s, by omega⟩)).symm.trans acc)
        (Diffeomorph.refl I M ∞)) y) = b₀ by
    refine this m 0 (by omega) x ?_
    rw [hx]
    congr 2
  intro n
  induction n with
  | zero =>
    intro s hsn y hy
    have hzero : (∑ j : Fin (m - s),
        u ⟨j.1 + s, by omega⟩ • bF ⟨j.1 + s, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ False.elim (by have := j.2; omega)
    rw [Fin.foldr_zero, Diffeomorph.coe_refl, id_eq]
    rw [hy, hzero, add_zero]
    exact φ.left_inv (mem_extChartAt_source (I := J) b₀)
  | succ n ih =>
    intro s hsn y hy
    have hs0 : (⟨(0 : Fin (n + 1)).1 + s, by omega⟩ : Fin m) = ⟨s, by omega⟩ := Fin.ext (by simp)
    have hsucc (i : Fin n) :
        (⟨i.succ.1 + s, by omega⟩ : Fin m) = ⟨i.1 + (s + 1), by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [Fin.foldr_succ]
    simp only [Diffeomorph.coe_trans, Function.comp_apply, step, globalFlowDiffeomorph_symm_apply,
      hs0, hsucc]
    refine ih (s + 1) (by omega) _ ?_
    have hw_norm :
        ‖(c₀ + ∑ j : Fin (m - s), u ⟨j.1 + s, by omega⟩ • bF ⟨j.1 + s, by omega⟩) - c₀‖ <
          ρ.rIn / 2 := by
      rw [add_sub_cancel_left]
      let emb : Fin (m - s) ↪ Fin m :=
        ⟨fun j ↦ ⟨j.1 + s, by omega⟩, fun a b h ↦ Fin.ext (by simp at h; omega)⟩
      have hmap2 : (∑ j : Fin (m - s), r * ‖bF (emb j)‖) =
          ∑ k ∈ Finset.univ.map emb, r * ‖bF k‖ :=
        (Finset.sum_map Finset.univ emb (fun k ↦ r * ‖bF k‖)).symm
      calc ‖∑ j : Fin (m - s), u ⟨j.1 + s, by omega⟩ • bF ⟨j.1 + s, by omega⟩‖
          ≤ ∑ j : Fin (m - s), ‖u ⟨j.1 + s, by omega⟩ • bF ⟨j.1 + s, by omega⟩‖ := norm_sum_le _ _
        _ = ∑ j : Fin (m - s), |u ⟨j.1 + s, by omega⟩| * ‖bF ⟨j.1 + s, by omega⟩‖ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j : Fin (m - s), r * ‖bF (emb j)‖ :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hu _).le (norm_nonneg _)
        _ ≤ ∑ k : Fin m, r * ‖bF k‖ := by
            rw [hmap2]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ ↦ by positivity)
        _ = r * ∑ k : Fin m, ‖bF k‖ := (Finset.mul_sum _ _ _).symm
        _ < ρ.rIn / 2 := hr_sum_lt
    have ht_norm : |-u ⟨s, by omega⟩| * ‖bF ⟨s, by omega⟩‖ < ρ.rIn / 2 := by
      rw [abs_neg]
      have h1 : r * ‖bF ⟨s, by omega⟩‖ ≤ r * ∑ k : Fin m, ‖bF k‖ :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun k _ ↦ norm_nonneg _) (Finset.mem_univ _)) hr_pos.le
      have h2 : |u ⟨s, by omega⟩| * ‖bF ⟨s, by omega⟩‖ ≤ r * ‖bF ⟨s, by omega⟩‖ :=
        mul_le_mul_of_nonneg_right (hu _).le (norm_nonneg _)
      linarith
    have hball_sub : Metric.ball c₀ ρ.rIn ⊆ φ.target :=
      ball_rIn_subset_extChartAt_target b₀ ρ
    have hw_mem : c₀ + ∑ j : Fin (m - s), u ⟨j.1 + s, by omega⟩ • bF ⟨j.1 + s, by omega⟩ ∈
        φ.target :=
      hball_sub (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith [ρ.rIn_pos]))
    have hpy_src : p y ∈ φ.source := by
      rw [hy]
      exact φ.map_target hw_mem
    have hpy_φ : φ (p y) =
        c₀ + ∑ j : Fin (m - s), u ⟨j.1 + s, by omega⟩ • bF ⟨j.1 + s, by omega⟩ := by
      rw [hy]; exact φ.right_inv hw_mem
    have hst := hflow_proj ⟨s, by omega⟩ (-u ⟨s, by omega⟩) y hpy_src
    rw [hpy_φ] at hst
    have hstep :
        p (globalFlow (YBar ⟨s, by omega⟩) (hYBar_c1 _) (hYBar_comp _) (-u ⟨s, by omega⟩) y) =
        φ.symm ((c₀ + ∑ j : Fin (m - s), u ⟨j.1 + s, by omega⟩ • bF ⟨j.1 + s, by omega⟩) +
          (-u ⟨s, by omega⟩) • bF ⟨s, by omega⟩) :=
      hst.resolve_right (fun hno ↦ hno ⟨hw_norm, ht_norm⟩)
    have h1 : φ.symm
        ((c₀ + ∑ j : Fin (m - s), u ⟨j.1 + s, by omega⟩ • bF ⟨j.1 + s, by omega⟩) +
          (-u ⟨s, by omega⟩) • bF ⟨s, by omega⟩) =
        φ.symm (c₀ + ∑ j : Fin (m - (s + 1)),
          u ⟨j.1 + (s + 1), by omega⟩ • bF ⟨j.1 + (s + 1), by omega⟩) := by
      congr 1
      have hms : m - s = (m - (s + 1)) + 1 := by omega
      let e : Fin ((m - (s + 1)) + 1) ≃ Fin (m - s) := finCongr hms.symm
      rw [← e.sum_comp, Fin.sum_univ_succ]
      have hidx0 : (⟨(e 0).1 + s, by omega⟩ : Fin m) = ⟨s, by omega⟩ := Fin.ext (by simp [e])
      have hidx (j : Fin (m - (s + 1))) :
          (⟨(e j.succ).1 + s, by omega⟩ : Fin m) = ⟨j.1 + (s + 1), by omega⟩ :=
        Fin.ext (by simp [e]; omega)
      simp only [hidx0, hidx, neg_smul]
      abel
    exact hstep.trans h1

end FlowComposition

section LocalTrivialization

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [T2Space M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [T2Space B]
  [IsManifold J ∞ B] [BoundarylessManifold J B]
  [RiemannianBundle (fun y : B ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ F (fun y : B ↦ TangentSpace J y)]
  {p : M → B}

/-- **Ehresmann-type horizontal-flow local trivialization**: around every point `b₀ : B`, there
exist an open neighborhood `U` of `b₀` and a smooth diffeomorphism
`Ψ : ({x : M // p x = b₀} × U) ≃ₘ^∞ π⁻¹(U)` projecting onto `U` and restricting to the
identity over `b₀`. -/
theorem exists_localTrivialization (h : IsRiemannianSubmersion I J p) (b₀ : B) :
    let _ := fiberChartedSpace h b₀
    ∃ (U : TopologicalSpace.Opens B) (hb₀ : b₀ ∈ U),
      ∃ (Ψ : ({x : M // p x = b₀} × U) ≃ₘ^∞⟮
          (𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)).prod J, I⟯
          (⟨{x : M | p x ∈ U}, U.2.preimage h.isSubmersion.contMDiff.continuous⟩ :
            TopologicalSpace.Opens M)),
        (∀ (z : {x : M // p x = b₀}) (b : U), p (Ψ (z, b)).1 = b.1) ∧
        (∀ z : {x : M // p x = b₀}, (Ψ (z, ⟨b₀, hb₀⟩)).1 = z.1) := by
  let := fiberChartedSpace h b₀
  have := isManifold_fiber h b₀
  have : IsManifold J ((∞ : ℕ∞ω) + 1) B := by simpa using (inferInstance : IsManifold J ∞ B)
  have : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let K := 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
  let m := Module.finrank ℝ F
  let bF := Module.finBasis ℝ F
  let φ := extChartAt J b₀
  let c₀ := φ b₀
  obtain ⟨ρ⟩ := (inferInstance : Nonempty (SmoothBumpFunction J b₀))
  let Y (k : Fin m) : Π y : B, TangentSpace J y :=
    (ρ : B → ℝ) • chartLocalFrame (I := J) b₀ k
  have hY_sm (k : Fin m) : CMDiff ∞ (T% (Y k)) := by
    have htr : tsupport ρ ⊆ (trivializationAt F (TangentSpace J) b₀).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source J b₀]
      exact ρ.tsupport_subset_extChartAt_source
    exact ρ.contMDiff.contMDiffOn.smul_section_of_tsupport
      (trivializationAt F (TangentSpace J) b₀).open_baseSet htr
      (contMDiffOn_chartLocalFrame (I := J) (n := ∞) b₀ k)
  have hY_c1 (k : Fin m) : ContMDiff J J.tangent 1 (T% (Y k)) := (hY_sm k).of_le (by simp)
  have hY_comp (k : Fin m) : IsCompleteVectorField (Y k) :=
    isCompleteVectorField_of_isCompact_of_eq_zero_off (hY_c1 k) ρ.hasCompactSupport
      fun y hy ↦ by simp [Y, image_eq_zero_of_notMem_tsupport hy]
  let YBar (k : Fin m) : Π x : M, TangentSpace I x := fun x ↦ h.horizontalLift x (Y k (p x))
  have hYBar_sm (k : Fin m) : CMDiff ∞ (T% (YBar k)) := fun x ↦
    h.contMDiffAt_horizontalLift (n := ∞) ((hY_sm k) (p x))
      (by simp : (∞ : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω))
  have hYBar_c1 (k : Fin m) : ContMDiff I I.tangent 1 (T% (YBar k)) := (hYBar_sm k).of_le (by simp)
  have hYBar_comp (k : Fin m) : IsCompleteVectorField (YBar k) :=
    isCompleteVectorField_of_compactSpace (hYBar_c1 k)
  have hflow_proj (k : Fin m) (t : ℝ) (x : M) :
      p (globalFlow (YBar k) (hYBar_c1 k) (hYBar_comp k) t x) =
        globalFlow (Y k) (hY_c1 k) (hY_comp k) t (p x) := by
    rw [← flowOf_eq_globalFlow (hYBar_c1 k) (hYBar_comp k),
      ← flowOf_eq_globalFlow (hY_c1 k) (hY_comp k)]
    exact (h.isSubmersion.contMDiff.mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)).apply_flowOf
      (hY_c1 k) (fun z ↦ h.mfderiv_horizontalLift z _) ((hYBar_comp k).mem_flowDomain t x)
  have hflow_chart (k : Fin m) (t : ℝ) (x : M) (hpx_src : p x ∈ φ.source) :
      p (globalFlow (YBar k) (hYBar_c1 k) (hYBar_comp k) t x) =
        φ.symm (φ (p x) + t • bF k) ∨
      ¬ (‖φ (p x) - c₀‖ < ρ.rIn / 2 ∧ |t| * ‖bF k‖ < ρ.rIn / 2) := by
    by_cases hcond : ‖φ (p x) - c₀‖ < ρ.rIn / 2 ∧ |t| * ‖bF k‖ < ρ.rIn / 2
    · left
      rw [hflow_proj]
      have heq := globalFlow_bumpChartLocalFrame_eq b₀ ρ k (hY_c1 k) (hY_comp k) hcond.1 hcond.2
      rwa [φ.left_inv hpx_src] at heq
    · exact Or.inr hcond
  let r : ℝ := ρ.rIn / (2 * (∑ k : Fin m, ‖bF k‖ + 1))
  have hr_pos : 0 < r := div_pos ρ.rIn_pos (by positivity)
  have hr_sum_lt : r * ∑ k : Fin m, ‖bF k‖ < ρ.rIn / 2 := by
    have hpos_den : 0 < 2 * (∑ k : Fin m, ‖bF k‖ + 1) := by positivity
    dsimp only [r]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ hpos_den zero_lt_two]
    nlinarith [ρ.rIn_pos, Finset.sum_nonneg (s := (Finset.univ : Finset (Fin m)))
      (fun k _ ↦ norm_nonneg (bF k))]
  have hF_proj (u : Fin m → ℝ) (hu : ∀ k, |u k| < r) (x : M) (hx : p x = b₀) :
      p ((Fin.foldl m (fun acc k ↦
        (globalFlowDiffeomorph (hYBar_comp k) le_top (hYBar_sm k) (u k)).trans acc)
        (Diffeomorph.refl I M ∞)) x) = φ.symm (c₀ + ∑ k : Fin m, u k • bF k) :=
    foldl_bumpFlow_proj b₀ ρ YBar hYBar_c1 hYBar_comp hYBar_sm hflow_chart hr_pos hr_sum_lt
      u hu x hx
  have hFinv_proj (u : Fin m → ℝ) (hu : ∀ k, |u k| < r) (x : M)
      (hx : p x = φ.symm (c₀ + ∑ k : Fin m, u k • bF k)) :
      p ((Fin.foldr m (fun k acc ↦
        (globalFlowDiffeomorph (hYBar_comp k) le_top (hYBar_sm k) (u k)).symm.trans acc)
        (Diffeomorph.refl I M ∞)) x) = b₀ :=
    foldr_bumpFlow_symm_proj b₀ ρ YBar hYBar_c1 hYBar_comp hYBar_sm hflow_chart hr_pos hr_sum_lt
      u hu x hx
  let Q_F : Set F := {w : F | ∀ k : Fin m, |bF.repr (w - c₀) k| < r}
  have hQ_open : IsOpen Q_F := by
    have heq : Q_F = ⋂ k : Fin m,
        (fun w : F ↦ |bF.repr (w - c₀) k|) ⁻¹' Set.Iio r := by
      ext w; simp [Q_F]
    rw [heq]
    exact isOpen_iInter_of_finite fun k ↦
      isOpen_Iio.preimage (continuous_abs.comp
        ((bF.coord k).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)))
  have hc₀_Q : c₀ ∈ Q_F := by simp [Q_F, hr_pos]
  obtain ⟨U, hb₀, hU_sub⟩ : ∃ (U : TopologicalSpace.Opens B),
      b₀ ∈ U ∧ ∀ y ∈ U, y ∈ (extChartAt J b₀).source ∩ (extChartAt J b₀) ⁻¹' Q_F :=
    ⟨⟨(extChartAt J b₀).source ∩ (extChartAt J b₀) ⁻¹' Q_F,
      (continuousOn_extChartAt (I := J) b₀).isOpen_inter_preimage
        (by rw [extChartAt_source J b₀]; exact (chartAt G b₀).open_source) hQ_open⟩,
      ⟨mem_extChartAt_source (I := J) b₀, hc₀_Q⟩, fun _ hy ↦ hy⟩
  let W : TopologicalSpace.Opens M :=
    ⟨{x : M | p x ∈ U}, U.2.preimage h.isSubmersion.contMDiff.continuous⟩
  let uOf (y : B) : Fin m → ℝ := fun k ↦ bF.repr (φ y - c₀) k
  have huOf_eq (b : U) : φ.symm (c₀ + ∑ k : Fin m, uOf b.1 k • bF k) = b.1 := by
    have hrepr : (∑ k : Fin m, uOf b.1 k • bF k) = φ b.1 - c₀ :=
      bF.sum_repr (φ b.1 - c₀)
    rw [hrepr, add_sub_cancel]
    exact φ.left_inv (hU_sub b.1 b.2).1
  have huOf_smooth : ContMDiff J 𝓘(ℝ, Fin m → ℝ) ∞ (fun b : U ↦ uOf b.1) := by
    rw [contMDiff_pi_module_iff]
    intro k
    have hchart : ContMDiffOn J 𝓘(ℝ, F) ∞ (extChartAt J b₀) (extChartAt J b₀).source := by
      rw [extChartAt_source J b₀]
      exact contMDiffOn_extChartAt
    have hφU : ContMDiff J 𝓘(ℝ, F) ∞ (fun b : U ↦ φ b.1) :=
      hchart.comp_contMDiff (contMDiff_subtype_val (U := U)) fun b ↦ (hU_sub b.1 b.2).1
    exact ((bF.coord k).toContinuousLinearMap.contMDiff).comp (hφU.sub contMDiff_const)
  let fwdMap (u : Fin m → ℝ) (x : M) : M :=
    (Fin.foldl m (fun acc k ↦
      (globalFlowDiffeomorph (hYBar_comp k) le_top (hYBar_sm k) (u k)).trans acc)
      (Diffeomorph.refl I M ∞)) x
  let invMap (u : Fin m → ℝ) (x : M) : M :=
    (Fin.foldr m (fun k acc ↦
      (globalFlowDiffeomorph (hYBar_comp k) le_top (hYBar_sm k) (u k)).symm.trans acc)
      (Diffeomorph.refl I M ∞)) x
  have hfwd_mem (z : {x : M // p x = b₀}) (b : U) : fwdMap (uOf b.1) z.1 ∈ W := by
    change p (fwdMap (uOf b.1) z.1) ∈ U
    rw [hF_proj (uOf b.1) (hU_sub b.1 b.2).2 z.1 z.2, huOf_eq b]
    exact b.2
  have hinv_mem (x : W) : p (invMap (uOf (p x.1)) x.1) = b₀ := by
    refine hFinv_proj (uOf (p x.1)) (hU_sub (p x.1) x.2).2 x.1 ?_
    rw [huOf_eq ⟨p x.1, x.2⟩]
  have hemb_z := isSmoothEmbedding_fiberVal h b₀
  have hF_sm : ContMDiff (𝓘(ℝ, Fin m → ℝ).prod I) I ∞
      (fun q : (Fin m → ℝ) × M ↦ fwdMap q.1 q.2) :=
    contMDiff_fin_foldl_globalFlow m YBar hYBar_c1 hYBar_comp hYBar_sm
  have hFinv_sm : ContMDiff (𝓘(ℝ, Fin m → ℝ).prod I) I ∞
      (fun q : (Fin m → ℝ) × M ↦ invMap q.1 q.2) :=
    contMDiff_fin_foldr_globalFlow_symm m YBar hYBar_c1 hYBar_comp hYBar_sm
  have hW_p : ContMDiff I J ∞ (fun x : W ↦ (⟨p x.1, x.2⟩ : U)) :=
    (ContMDiff.subtypeVal_comp_iff _ _).1
      (h.isSubmersion.contMDiff.comp (contMDiff_subtype_val (U := W)))
  have hW_z : ContMDiff I K ∞
      (fun x : W ↦ (⟨invMap (uOf (p x.1)) x.1, hinv_mem x⟩ : {x : M // p x = b₀})) := by
    rw [Manifold.IsSmoothEmbedding.contMDiff_iff_comp hemb_z]
    have hcomp : (Subtype.val ∘
        fun x : W ↦ (⟨invMap (uOf (p x.1)) x.1, hinv_mem x⟩ : {x : M // p x = b₀})) =
        (fun q : (Fin m → ℝ) × M ↦ invMap q.1 q.2) ∘
          fun x : W ↦ (uOf (p x.1), x.1) := rfl
    rw [hcomp]
    exact hFinv_sm.comp ((huOf_smooth.comp hW_p).prodMk (contMDiff_subtype_val (U := W)))
  refine ⟨U, hb₀,
    { toFun := fun q ↦ ⟨fwdMap (uOf q.2.1) q.1.1, hfwd_mem q.1 q.2⟩
      invFun := fun x ↦ ⟨⟨invMap (uOf (p x.1)) x.1, hinv_mem x⟩, ⟨p x.1, x.2⟩⟩
      left_inv := fun ⟨z, b⟩ ↦ by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · dsimp only
          rw [hF_proj (uOf b.1) (hU_sub b.1 b.2).2 z.1 z.2, huOf_eq b]
          exact fin_foldr_symm_foldl_self m
            (fun k t ↦ globalFlowDiffeomorph (hYBar_comp k) le_top (hYBar_sm k) t)
            (uOf b.1) z.1
        · dsimp only
          rw [hF_proj (uOf b.1) (hU_sub b.1 b.2).2 z.1 z.2, huOf_eq b]
      right_inv := fun x ↦ by
        refine Subtype.ext ?_
        dsimp only [fwdMap, invMap]
        exact fin_foldl_foldr_symm_self m
          (fun k t ↦ globalFlowDiffeomorph (hYBar_comp k) le_top (hYBar_sm k) t)
          (uOf (p x.1)) x.1
      contMDiff_toFun :=
        (ContMDiff.subtypeVal_comp_iff _ _).1
          (hF_sm.comp ((huOf_smooth.comp contMDiff_snd).prodMk
            (hemb_z.contMDiff.comp contMDiff_fst)))
      contMDiff_invFun := hW_z.prodMk hW_p },
    fun z b ↦ ?_, fun z ↦ ?_⟩
  · change p (fwdMap (uOf b.1) z.1) = b.1
    rw [hF_proj (uOf b.1) (hU_sub b.1 b.2).2 z.1 z.2, huOf_eq b]
  · change fwdMap (uOf b₀) z.1 = z.1
    dsimp only [fwdMap]
    have hu_zero : uOf b₀ = 0 := by ext k; simp [uOf, c₀]
    rw [hu_zero]
    suffices ∀ (n : ℕ) (hn : n ≤ m),
        (Fin.foldl n (fun acc (k : Fin n) ↦
          (globalFlowDiffeomorph (hYBar_comp ⟨k.1, by omega⟩) le_top
            (hYBar_sm ⟨k.1, by omega⟩) (0 : ℝ)).trans acc)
          (Diffeomorph.refl I M ∞)) z.1 = z.1 from
      this m le_rfl
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Fin.foldl_succ_last]
      simp only [Diffeomorph.coe_trans, Function.comp_apply, globalFlowDiffeomorph_apply,
        Flow.map_zero_apply]
      exact ih (by omega)

/-- Around every base point `b₀ : B`, there is an open neighborhood `U` over which all fibers
`Z_b` (`b ∈ U`) are smoothly diffeomorphic to `Z_{b₀}`. -/
private theorem exists_nhds_diffeomorph_fiber (h : IsRiemannianSubmersion I J p) (b₀ : B) :
    let _ := fiberChartedSpace h b₀
    ∃ U : Set B, IsOpen U ∧ b₀ ∈ U ∧ ∀ b ∈ U,
      let _ := fiberChartedSpace h b
      Nonempty ({x : M // p x = b₀} ≃ₘ^∞⟮
        𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ),
        𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)⟯
        {x : M // p x = b}) := by
  let := fiberChartedSpace h b₀
  have := isManifold_fiber h b₀
  let K := 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
  obtain ⟨U, hb₀, Ψ, hΨp, _⟩ := exists_localTrivialization h b₀
  let W : TopologicalSpace.Opens M :=
    ⟨{x : M | p x ∈ U}, U.2.preimage h.isSubmersion.contMDiff.continuous⟩
  refine ⟨U.1, U.2, hb₀, fun b hb ↦ ?_⟩
  let := fiberChartedSpace h b
  have := isManifold_fiber h b
  have hemb_b := isSmoothEmbedding_fiberVal h b
  have hw_mem (w : {x : M // p x = b}) : w.1 ∈ W := by
    change p w.1 ∈ U
    rw [w.2]
    exact hb
  refine ⟨{
    toFun := fun z ↦ ⟨(Ψ (z, ⟨b, hb⟩)).1, hΨp z ⟨b, hb⟩⟩
    invFun := fun w ↦ (Ψ.symm (⟨w.1, hw_mem w⟩ : W)).1
    left_inv := fun z ↦ by
      dsimp only
      have h1 : (⟨(Ψ (z, ⟨b, hb⟩)).1, hw_mem ⟨(Ψ (z, ⟨b, hb⟩)).1, hΨp z ⟨b, hb⟩⟩⟩ : W) =
          Ψ (z, ⟨b, hb⟩) := Subtype.ext rfl
      rw [h1, Ψ.symm_apply_apply]
    right_inv := fun w ↦ by
      dsimp only
      set q : {x : M // p x = b₀} × U := Ψ.symm (⟨w.1, hw_mem w⟩ : W)
      have hq : Ψ q = (⟨w.1, hw_mem w⟩ : W) := Ψ.apply_symm_apply _
      have hq_val : (Ψ q).1 = w.1 := congrArg Subtype.val hq
      have hq2 : q.2 = ⟨b, hb⟩ :=
        Subtype.ext ((hΨp q.1 q.2).symm.trans ((congrArg p hq_val).trans w.2))
      ext
      have hq1 : (Ψ (q.1, ⟨b, hb⟩)).1 = w.1 := by
        rw [← hq2]
        exact hq_val
      exact hq1
    contMDiff_toFun := by
      rw [Manifold.IsSmoothEmbedding.contMDiff_iff_comp hemb_b]
      exact ((contMDiff_subtype_val (U := W)).comp Ψ.contMDiff).comp
        ((contMDiff_id (I := K)).prodMk (contMDiff_const (I := K) (I' := J) (c := (⟨b, hb⟩ : U))))
    contMDiff_invFun :=
      contMDiff_fst.comp (Ψ.symm.contMDiff.comp
        ((ContMDiff.subtypeVal_comp_iff _ _).1 hemb_b.contMDiff))
  }⟩

/-- **Fiber diffeomorphism invariance**: over a connected base `B`, any two fibers of a smooth
Riemannian submersion from a compact boundaryless manifold are smoothly diffeomorphic. -/
theorem diffeomorph_fiber (h : IsRiemannianSubmersion I J p) [ConnectedSpace B]
    (b₁ b₂ : B) :
    let _ := fiberChartedSpace h b₁
    let _ := fiberChartedSpace h b₂
    Nonempty ({x : M // p x = b₁} ≃ₘ^∞⟮
      𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ),
      𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)⟯
      {x : M // p x = b₂}) := by
  let := fiberChartedSpace h b₁
  let := isManifold_fiber h b₁
  let K := 𝓘(ℝ, Fin (Module.finrank ℝ E - Module.finrank ℝ F) → ℝ)
  let S : Set B := {b : B |
    let _ := fiberChartedSpace h b
    Nonempty ({x : M // p x = b₁} ≃ₘ^∞⟮K, K⟯ {x : M // p x = b})}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro b₀ hb₀
    obtain ⟨U, hU_open, hb₀U, hU_diff⟩ := exists_nhds_diffeomorph_fiber h b₀
    filter_upwards [hU_open.mem_nhds hb₀U] with b hb
    let := fiberChartedSpace h b₀
    let := fiberChartedSpace h b
    obtain ⟨e₁⟩ := hb₀
    obtain ⟨e₂⟩ := hU_diff b hb
    exact ⟨e₁.trans e₂⟩
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro b₀ hb₀
    obtain ⟨U, hU_open, hb₀U, hU_diff⟩ := exists_nhds_diffeomorph_fiber h b₀
    filter_upwards [hU_open.mem_nhds hb₀U] with b hb hbS
    let := fiberChartedSpace h b₀
    let := fiberChartedSpace h b
    obtain ⟨e₁⟩ := hbS
    obtain ⟨e₂⟩ := hU_diff b hb
    exact hb₀ ⟨e₁.trans e₂.symm⟩
  have hS_eq : S = Set.univ :=
    (isClopen_iff.mp ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨b₁, ⟨Diffeomorph.refl K {x : M // p x = b₁} ∞⟩⟩)
  exact Set.eq_univ_iff_forall.mp hS_eq b₂

/-- **Constancy of fiber Euler characteristic**: over a connected base `B`, all fibers of a smooth
Riemannian submersion from a compact boundaryless manifold have the same topological Euler
characteristic. -/
theorem eulerChar_fiber_eq (h : IsRiemannianSubmersion I J p) [ConnectedSpace B]
    (b₁ b₂ : B) :
    @eulerChar {x : M // p x = b₁} _ (finiteCWType_fiber h b₁) =
      @eulerChar {x : M // p x = b₂} _ (finiteCWType_fiber h b₂) := by
  let := fiberChartedSpace h b₁
  let := fiberChartedSpace h b₂
  obtain ⟨e⟩ := diffeomorph_fiber h b₁ b₂
  exact @Homeomorph.eulerChar_eq {x : M // p x = b₁} _ (finiteCWType_fiber h b₁)
    {x : M // p x = b₂} _ (finiteCWType_fiber h b₂) e.toHomeomorph

end LocalTrivialization

end PaperLib.IsRiemannianSubmersion
