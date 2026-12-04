/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.CoordinateWordDeriv
public import PaperLib.Geometry.IndexTheory.BundleFraming
public import PaperLib.Geometry.IndexTheory.EllipticEdgeCases
public import TauCeti.Analysis.Pseudodifferential.DifferentialSymbol
public import TauCeti.Geometry.Manifold.DifferentialOperator.Coordinates

/-!
# Local Coordinate Representation and Principal Symbols of Differential Operators

Represents any Grothendieck differential operator `D` of order `≤ d` between framed smooth vector
bundles over concentric chart balls and `BallAtlas` charts as a finite coordinate differential
operator with smooth compactly supported matrix coefficients (`localScalarCoeff`, `localMatRealOf`,
`localMatReal`, `localMatC`), matches its Fourier symbol `localDiffSymbol D i` with
`TauCeti.differentialSymbol` and `TauCeti.bundlePrincipalSymbol`, and proves local ellipticity
(`localPrincipalReal_isInvertible`, `localPrincipalC_isInvertible`).

The reusable Euclidean multi-index word, coordinate derivative, and integration-by-parts lemmas
live in `PaperLib.Analysis.Calculus.CoordinateWordDeriv`.

## Main declarations

- `PaperLib.Geometry.IndexTheory.contMDiffSection_sum_apply`
- `PaperLib.Geometry.IndexTheory.pushChartFun`, `PaperLib.Geometry.IndexTheory.bumpLift`,
  `PaperLib.Geometry.IndexTheory.gLift`, `PaperLib.Geometry.IndexTheory.embedCoord`,
  `PaperLib.Geometry.IndexTheory.projCoord`, `PaperLib.Geometry.IndexTheory.localEntry`,
  `PaperLib.Geometry.IndexTheory.localScalarCoeff`,
  `PaperLib.Geometry.IndexTheory.tsupport_localScalarCoeff_subset`
- `PaperLib.Geometry.IndexTheory.localMatRealOf`,
  `PaperLib.Geometry.IndexTheory.localDiffApplyRealOf`,
  `PaperLib.Geometry.IndexTheory.localFun_diffOp_apply_eq_of_bump`,
  `PaperLib.Geometry.IndexTheory.diffOp_sectionOfLocal_eq_of_bump`
- `PaperLib.Geometry.IndexTheory.localMatReal`, `PaperLib.Geometry.IndexTheory.localMatC`,
  `PaperLib.Geometry.IndexTheory.localDiffApplyReal`,
  `PaperLib.Geometry.IndexTheory.localDiffApplyC`,
  `PaperLib.Geometry.IndexTheory.localDiffSymbol`,
  `PaperLib.Geometry.IndexTheory.quantizeSchwartzValue_localDiffSymbol`
- `PaperLib.Geometry.IndexTheory.localPrincipalReal`,
  `PaperLib.Geometry.IndexTheory.localPrincipalC`,
  `PaperLib.Geometry.IndexTheory.coordPhaseOf`, `PaperLib.Geometry.IndexTheory.coordPhase`,
  `PaperLib.Geometry.IndexTheory.localPrincipalReal_eq_bundlePrincipalSymbol`,
  `PaperLib.Geometry.IndexTheory.localPrincipalReal_isInvertible`,
  `PaperLib.Geometry.IndexTheory.localPrincipalC_isInvertible`,
  `PaperLib.Geometry.IndexTheory.localPrincipalReal_comp`,
  `PaperLib.Geometry.IndexTheory.localFun_smulCommutator_pow_coordPhase`
-/

public section

noncomputable section

open Bundle Filter Finset MeasureTheory Metric Module Set Topology
open PaperLib.Analysis.Calculus
open TauCeti
open scoped ContDiff Manifold RealInnerProductSpace SchwartzMap Nat

namespace PaperLib.Geometry.IndexTheory

/-- Pointwise evaluation of a finite sum of smooth sections. -/
theorem contMDiffSection_sum_apply {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V]
    {ι : Type*} (s : Finset ι) (f : ι → Cₛ^∞⟮I; F, V⟯) (x : M) :
    (∑ a ∈ s, f a) x = ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ContMDiffSection.coe_add, Pi.add_apply, ih]

/-! ### Concentric chart-ball localizations and coordinate matrix representation -/

section LocalMatrixRep

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {A : BallAtlas I M n}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {rV : ℕ}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  {rW : ℕ}

/-- Push a smooth function compactly supported in `Metric.ball 0 R` forward onto `M` along any
coordinate chart `chart` with target `Metric.ball 0 R`, extending by `0` outside `chart.source`. -/
def pushChartFun [T2Space M] {R : ℝ} (chart : OpenPartialHomeomorph M (CoordinateSpace n))
    (hchart_target : chart.target = Metric.ball 0 R)
    (hchart_smooth : ContMDiffOn I 𝓘(ℝ, CoordinateSpace n) ∞ chart chart.source)
    (g : CoordinateSpace n → ℝ) (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g)
    (hsupp : tsupport g ⊆ Metric.ball 0 R) : C^∞⟮I, M; ℝ⟯ :=
  ⟨Set.indicator chart.source (fun x ↦ g (chart x)), by
    intro x
    by_cases hx : x ∈ chart.source
    · have hsm : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ g (chart y)) x :=
        (hg.contMDiff.comp_contMDiffOn hchart_smooth).contMDiffAt
          (chart.open_source.mem_nhds hx)
      refine hsm.congr_of_eventuallyEq ?_
      filter_upwards [chart.open_source.mem_nhds hx] with y hy
      exact Set.indicator_of_mem hy _
    · set K : Set M := chart.symm '' tsupport g
      have hK_compact : IsCompact K :=
        hcs.image_of_continuousOn
          (chart.continuousOn_invFun.mono (by rw [hchart_target]; exact hsupp))
      have hK_sub : K ⊆ chart.source := by
        rintro _ ⟨y, hy, rfl⟩
        exact chart.map_target (by rw [hchart_target]; exact hsupp hy)
      have hxK : x ∉ K := fun h ↦ hx (hK_sub h)
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      by_cases hys : y ∈ chart.source
      · have hyts : chart y ∉ tsupport g := fun h ↦ hy ⟨chart y, h, chart.left_inv hys⟩
        rw [Set.indicator_of_mem hys, image_eq_zero_of_notMem_tsupport hyts]
      · exact Set.indicator_of_notMem hys _⟩

/-- Pointwise evaluation formula for `pushChartFun` inside `chart.source`. -/
theorem pushChartFun_apply_of_mem [T2Space M] {R : ℝ}
    (chart : OpenPartialHomeomorph M (CoordinateSpace n))
    (hchart_target : chart.target = Metric.ball 0 R)
    (hchart_smooth : ContMDiffOn I 𝓘(ℝ, CoordinateSpace n) ∞ chart chart.source)
    (g : CoordinateSpace n → ℝ) (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g)
    (hsupp : tsupport g ⊆ Metric.ball 0 R) {x : M} (hx : x ∈ chart.source) :
    pushChartFun chart hchart_target hchart_smooth g hg hcs hsupp x = g (chart x) := by
  change Set.indicator chart.source (fun y ↦ g (chart y)) x = g (chart x)
  exact Set.indicator_of_mem hx _

/-- `pushChartFun` vanishes outside `chart.source`. -/
theorem pushChartFun_apply_of_notMem [T2Space M] {R : ℝ}
    (chart : OpenPartialHomeomorph M (CoordinateSpace n))
    (hchart_target : chart.target = Metric.ball 0 R)
    (hchart_smooth : ContMDiffOn I 𝓘(ℝ, CoordinateSpace n) ∞ chart chart.source)
    (g : CoordinateSpace n → ℝ) (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g)
    (hsupp : tsupport g ⊆ Metric.ball 0 R) {x : M} (hx : x ∉ chart.source) :
    pushChartFun chart hchart_target hchart_smooth g hg hcs hsupp x = 0 := by
  change Set.indicator chart.source (fun y ↦ g (chart y)) x = 0
  exact Set.indicator_of_notMem hx _

/-- Radial smooth bump equal to `1` on `closedBall 0 r₁` and supported in `closedBall 0 r₂`
for arbitrary concentric radii `0 < r₁ < r₂`. -/
@[expose] def bumpLift (n : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    ContDiffBump (0 : CoordinateSpace n) where
  rIn := r₁
  rOut := r₂
  rIn_pos := hr₁
  rIn_lt_rOut := hr

/-- Inner plateau radius of `bumpLift n hr₁ hr`. -/
theorem bumpLift_rIn (n : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    (bumpLift n hr₁ hr).rIn = r₁ := rfl

/-- Outer support radius of `bumpLift n hr₁ hr`. -/
theorem bumpLift_rOut (n : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) :
    (bumpLift n hr₁ hr).rOut = r₂ := rfl

/-- Lift a smooth scalar function `g` on `CoordinateSpace n` to `M` along any coordinate chart
`chart` with target `Metric.ball 0 R`, localized by a smooth bump `χ` with `χ.rOut < R`. -/
def gLift [T2Space M] {R : ℝ} (chart : OpenPartialHomeomorph M (CoordinateSpace n))
    (hchart_target : chart.target = Metric.ball 0 R)
    (hchart_smooth : ContMDiffOn I 𝓘(ℝ, CoordinateSpace n) ∞ chart chart.source)
    (χ : ContDiffBump (0 : CoordinateSpace n)) (hχ : χ.rOut < R)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  pushChartFun chart hchart_target hchart_smooth (fun y ↦ χ y * g y)
    (χ.contDiff.mul (contMDiff_iff_contDiff.1 g.contMDiff))
    χ.hasCompactSupport.mul_right
    ((tsupport_mul_subset_left (f := χ) (g := g)).trans (by
      rw [χ.tsupport_eq]
      exact Metric.closedBall_subset_ball hχ))

/-- Pulling `gLift` back along `chart.symm` recovers `g` on `closedBall 0 χ.rIn`. -/
theorem gLift_comp_symm_of_mem [T2Space M] {R : ℝ}
    (chart : OpenPartialHomeomorph M (CoordinateSpace n))
    (hchart_target : chart.target = Metric.ball 0 R)
    (hchart_smooth : ContMDiffOn I 𝓘(ℝ, CoordinateSpace n) ∞ chart chart.source)
    (χ : ContDiffBump (0 : CoordinateSpace n)) (hχ : χ.rOut < R)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)
    {y : CoordinateSpace n} (hy : y ∈ Metric.closedBall 0 χ.rIn) :
    gLift chart hchart_target hchart_smooth χ hχ g (chart.symm y) = g y := by
  have hyR : y ∈ Metric.ball (0 : CoordinateSpace n) R :=
    Metric.closedBall_subset_ball (χ.rIn_lt_rOut.trans hχ) hy
  have hx : chart.symm y ∈ chart.source := chart.map_target (by rw [hchart_target]; exact hyR)
  rw [gLift, pushChartFun_apply_of_mem _ _ _ _ _ _ _ hx,
    chart.right_inv (by rw [hchart_target]; exact hyR), χ.one_of_mem_closedBall hy, one_mul]

/-- Embed a scalar smooth function on `CoordinateSpace n` into `Cₛ^∞(V)` along basis vector `b`
of chart `i`, localized by an arbitrary smooth bump `χ` with `χ.rOut < 5`. -/
def embedCoord [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (FrmV : BundleFraming A F V rV) (i : Fin A.card) (b : Fin rV)
    (χ : ContDiffBump (0 : CoordinateSpace n)) (hχ : χ.rOut < 5)
    (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯) : Cₛ^∞⟮I; F, V⟯ :=
  FrmV.sectionOfLocal i
    (fun y ↦ (χ y * f y) • EuclideanSpace.single b (1 : ℝ))
    ((χ.contDiff.mul (contMDiff_iff_contDiff.1 f.contMDiff)).smul contDiff_const)
    (χ.hasCompactSupport.mul_right.smul_right)
    ((tsupport_smul_subset_left
      (f := fun y ↦ χ y * f y) (g := fun _ ↦ EuclideanSpace.single b (1 : ℝ))).trans
      ((tsupport_mul_subset_left (f := χ) (g := f)).trans (by
        rw [χ.tsupport_eq]
        exact Metric.closedBall_subset_ball hχ)))

/-- Project a section of `W` to its `a`-th coordinate in chart `i`, localized by an arbitrary
smooth bump `χ` with `χ.rOut < 5`. -/
def projCoord [ContMDiffVectorBundle ∞ G W I]
    (FrmW : BundleFraming A G W rW) (i : Fin A.card) (a : Fin rW)
    (χ : ContDiffBump (0 : CoordinateSpace n)) (hχ : χ.rOut < 5)
    (t : Cₛ^∞⟮I; G, W⟯) : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ :=
  ⟨fun y ↦ χ y * (FrmW.localFun t i y) a, by
    rw [contMDiff_iff_contDiff, contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Metric.ball (0 : CoordinateSpace n) 5
    · exact χ.contDiff.contDiffAt.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contDiffAt.comp y
          ((FrmW.contDiffOn_localFun t i).contDiffAt (Metric.isOpen_ball.mem_nhds hy)))
    · have hyOut : y ∉ Metric.closedBall (0 : CoordinateSpace n) χ.rOut := fun h ↦
        hy (Metric.closedBall_subset_ball hχ h)
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hyOut] with z hz
      have hz0 : χ z = 0 := image_eq_zero_of_notMem_tsupport (by rw [χ.tsupport_eq]; exact hz)
      simp [hz0]⟩

private theorem embedCoord_add [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (FrmV : BundleFraming A F V rV) (i : Fin A.card) (b : Fin rV)
    (χ : ContDiffBump (0 : CoordinateSpace n)) (hχ : χ.rOut < 5)
    (f₁ f₂ : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯) :
    embedCoord FrmV i b χ hχ (f₁ + f₂) =
      embedCoord FrmV i b χ hχ f₁ + embedCoord FrmV i b χ hχ f₂ := by
  ext x
  by_cases hx : x ∈ (A.chart i).source
  · rw [ContMDiffSection.coe_add, Pi.add_apply, embedCoord, embedCoord, embedCoord,
      FrmV.sectionOfLocal_apply_of_mem _ _ _ _ _ hx,
      FrmV.sectionOfLocal_apply_of_mem _ _ _ _ _ hx,
      FrmV.sectionOfLocal_apply_of_mem _ _ _ _ _ hx]
    let _ := FrmV.isLinear i
    have hbase := FrmV.source_subset_baseSet i hx
    simp only [ContMDiffMap.coe_add, Pi.add_apply, mul_add, add_smul, map_add]
    exact ((FrmV.triv i).linearEquivAt ℝ x hbase).symm.map_add _ _
  · rw [ContMDiffSection.coe_add, Pi.add_apply, embedCoord, embedCoord, embedCoord,
      FrmV.sectionOfLocal_apply_of_notMem _ _ _ _ _ hx,
      FrmV.sectionOfLocal_apply_of_notMem _ _ _ _ _ hx,
      FrmV.sectionOfLocal_apply_of_notMem _ _ _ _ _ hx, add_zero]

private theorem embedCoord_smul_real [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (FrmV : BundleFraming A F V rV) (i : Fin A.card) (b : Fin rV)
    (χ : ContDiffBump (0 : CoordinateSpace n)) (hχ : χ.rOut < 5)
    (c : ℝ) (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯) :
    embedCoord FrmV i b χ hχ (c • f) = c • embedCoord FrmV i b χ hχ f := by
  ext x
  by_cases hx : x ∈ (A.chart i).source
  · rw [ContMDiffSection.coe_smul, Pi.smul_apply, embedCoord, embedCoord,
      FrmV.sectionOfLocal_apply_of_mem _ _ _ _ _ hx,
      FrmV.sectionOfLocal_apply_of_mem _ _ _ _ _ hx]
    let _ := FrmV.isLinear i
    have hbase := FrmV.source_subset_baseSet i hx
    have hmul : χ (A.chart i x) * (c • f) (A.chart i x) =
        c * (χ (A.chart i x) * f (A.chart i x)) := by
      simp [mul_left_comm]
    rw [hmul, mul_smul, map_smul]
    exact ((FrmV.triv i).linearEquivAt ℝ x hbase).symm.map_smul c _
  · rw [ContMDiffSection.coe_smul, Pi.smul_apply, embedCoord, embedCoord,
      FrmV.sectionOfLocal_apply_of_notMem _ _ _ _ _ hx,
      FrmV.sectionOfLocal_apply_of_notMem _ _ _ _ _ hx, smul_zero]

private theorem embedCoord_mul [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (FrmV : BundleFraming A F V rV) (i : Fin A.card) (b : Fin rV)
    {χ_emb χ_lift : ContDiffBump (0 : CoordinateSpace n)}
    (h_emb : χ_emb.rOut < 5) (h_lift : χ_lift.rOut < 5) (hle : χ_emb.rOut ≤ χ_lift.rIn)
    (g f : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯) :
    embedCoord FrmV i b χ_emb h_emb (g * f) =
      gLift (A.chart i) (A.target_eq i) (A.contMDiffOn_chart i) χ_lift h_lift g •
        embedCoord FrmV i b χ_emb h_emb f := by
  ext x
  by_cases hx : x ∈ (A.chart i).source
  · rw [ContMDiffSection.smul_apply, embedCoord, embedCoord,
      FrmV.sectionOfLocal_apply_of_mem _ _ _ _ _ hx,
      FrmV.sectionOfLocal_apply_of_mem _ _ _ _ _ hx]
    let _ := FrmV.isLinear i
    have hbase := FrmV.source_subset_baseSet i hx
    set y := A.chart i x
    by_cases hy : y ∈ Metric.closedBall (0 : CoordinateSpace n) χ_lift.rIn
    · have hg :
          gLift (A.chart i) (A.target_eq i) (A.contMDiffOn_chart i) χ_lift h_lift g x = g y := by
        simpa [y, (A.chart i).left_inv hx] using
          gLift_comp_symm_of_mem (A.chart i) (A.target_eq i) (A.contMDiffOn_chart i)
            χ_lift h_lift g hy
      rw [hg]
      have hmul : χ_emb y * (g * f) y = g y * (χ_emb y * f y) := by
        simp [mul_left_comm]
      rw [hmul, mul_smul, map_smul]
      exact ((FrmV.triv i).linearEquivAt ℝ x hbase).symm.map_smul (g y) _
    · have hy0 : χ_emb y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
        rw [χ_emb.tsupport_eq] at h
        exact hy (Metric.closedBall_subset_closedBall hle h)
      simp only [hy0, zero_mul, zero_smul, map_zero]
      have h0 : (FrmV.triv i).symm x 0 = 0 :=
        ((FrmV.triv i).linearEquivAt ℝ x hbase).symm.map_zero
      rw [h0, smul_zero]
  · rw [ContMDiffSection.smul_apply, embedCoord, embedCoord,
      FrmV.sectionOfLocal_apply_of_notMem _ _ _ _ _ hx,
      FrmV.sectionOfLocal_apply_of_notMem _ _ _ _ _ hx, smul_zero]

private theorem projCoord_smul_gLift [T2Space M] [ContMDiffVectorBundle ∞ G W I]
    (FrmW : BundleFraming A G W rW) (i : Fin A.card) (a : Fin rW)
    {χ_proj χ_lift : ContDiffBump (0 : CoordinateSpace n)}
    (h_proj : χ_proj.rOut < 5) (h_lift : χ_lift.rOut < 5) (hle : χ_proj.rOut ≤ χ_lift.rIn)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯)
    (t : Cₛ^∞⟮I; G, W⟯) :
    projCoord FrmW i a χ_proj h_proj
        (gLift (A.chart i) (A.target_eq i) (A.contMDiffOn_chart i) χ_lift h_lift g • t) =
      g * projCoord FrmW i a χ_proj h_proj t := by
  ext y
  change χ_proj y *
      (FrmW.localFun
        (gLift (A.chart i) (A.target_eq i) (A.contMDiffOn_chart i) χ_lift h_lift g • t) i y) a =
    g y * (χ_proj y * (FrmW.localFun t i y) a)
  by_cases hy : y ∈ Metric.closedBall (0 : CoordinateSpace n) χ_lift.rIn
  · have hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5 :=
      Metric.closedBall_subset_ball (χ_lift.rIn_lt_rOut.trans h_lift) hy
    rw [FrmW.localFun_smul_fun
        (gLift (A.chart i) (A.target_eq i) (A.contMDiffOn_chart i) χ_lift h_lift g) t i hy5,
      gLift_comp_symm_of_mem (A.chart i) (A.target_eq i) (A.contMDiffOn_chart i) χ_lift h_lift g hy]
    simp [mul_left_comm]
  · have hy0 : χ_proj y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ by
      rw [χ_proj.tsupport_eq] at h
      exact hy (Metric.closedBall_subset_closedBall hle h)
    simp [hy0]

/-- The `(a, b)` scalar coordinate operator of a linear map `L : Cₛ^∞(V) → Cₛ^∞(W)` in chart `i`,
localized by concentric bumps `χ_proj` and `χ_emb` with `χ_proj.rOut, χ_emb.rOut < 5`. -/
def localEntry [T2Space M] [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    (χ_proj χ_emb : ContDiffBump (0 : CoordinateSpace n))
    (hproj : χ_proj.rOut < 5) (hemb : χ_emb.rOut < 5)
    (L : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯) (i : Fin A.card) (a : Fin rW) (b : Fin rV) :
    C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ where
  toFun f := projCoord FrmW i a χ_proj hproj (L (embedCoord FrmV i b χ_emb hemb f))
  map_add' f₁ f₂ := by
    ext y
    change χ_proj y * (FrmW.localFun (L (embedCoord FrmV i b χ_emb hemb (f₁ + f₂))) i y) a =
      χ_proj y * (FrmW.localFun (L (embedCoord FrmV i b χ_emb hemb f₁)) i y) a +
        χ_proj y * (FrmW.localFun (L (embedCoord FrmV i b χ_emb hemb f₂)) i y) a
    rw [embedCoord_add, map_add, FrmW.localFun_add]
    simp [mul_add]
  map_smul' c f := by
    ext y
    change χ_proj y * (FrmW.localFun (L (embedCoord FrmV i b χ_emb hemb (c • f))) i y) a =
      c * (χ_proj y * (FrmW.localFun (L (embedCoord FrmV i b χ_emb hemb f)) i y) a)
    rw [embedCoord_smul_real, map_smul, FrmW.localFun_smul_real]
    simp [mul_left_comm]

private theorem smulCommutator_localEntry [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {χ_proj χ_emb χ_lift : ContDiffBump (0 : CoordinateSpace n)}
    (hproj : χ_proj.rOut < 5) (hemb : χ_emb.rOut < 5) (hlift : χ_lift.rOut < 5)
    (hle_proj : χ_proj.rOut ≤ χ_lift.rIn) (hle_emb : χ_emb.rOut ≤ χ_lift.rIn)
    (L : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯)
    (i : Fin A.card) (a : Fin rW) (b : Fin rV)
    (g : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯) :
    smulCommutator ℝ g (localEntry FrmV FrmW χ_proj χ_emb hproj hemb L i a b) =
      localEntry FrmV FrmW χ_proj χ_emb hproj hemb
        (smulCommutator ℝ
          (gLift (A.chart i) (A.target_eq i) (A.contMDiffOn_chart i) χ_lift hlift g) L)
        i a b := by
  ext f y
  rw [smulCommutator_apply_apply]
  simp only [ContMDiffMap.coe_sub, Pi.sub_apply, smul_eq_mul, localEntry,
    LinearMap.coe_mk, AddHom.coe_mk, smulCommutator_apply_apply]
  rw [embedCoord_mul FrmV i b hemb hlift hle_emb,
    ← projCoord_smul_gLift FrmW i a hproj hlift hle_proj g]
  set gL := gLift (A.chart i) (A.target_eq i) (A.contMDiffOn_chart i) χ_lift hlift g
  change χ_proj y * (FrmW.localFun (L (gL • embedCoord FrmV i b χ_emb hemb f)) i y) a -
      χ_proj y * (FrmW.localFun (gL • L (embedCoord FrmV i b χ_emb hemb f)) i y) a =
    χ_proj y * (FrmW.localFun
      (L (gL • embedCoord FrmV i b χ_emb hemb f) - gL • L (embedCoord FrmV i b χ_emb hemb f))
      i y) a
  have hsub : ∀ s₁ s₂ : Cₛ^∞⟮I; G, W⟯,
      FrmW.localFun (s₁ - s₂) i y = FrmW.localFun s₁ i y - FrmW.localFun s₂ i y := fun s₁ s₂ ↦ by
    rw [sub_eq_add_neg, FrmW.localFun_add, ← neg_one_smul ℝ s₂, FrmW.localFun_smul_real,
      neg_one_smul, sub_eq_add_neg]
  rw [hsub]
  simp [mul_sub]

private theorem exists_lift_bump (n : ℕ) {χ_proj χ_emb : ContDiffBump (0 : CoordinateSpace n)}
    (hproj : χ_proj.rOut < 5) (hemb : χ_emb.rOut < 5) :
    ∃ χ_lift : ContDiffBump (0 : CoordinateSpace n),
      χ_lift.rOut < 5 ∧ χ_proj.rOut ≤ χ_lift.rIn ∧ χ_emb.rOut ≤ χ_lift.rIn := by
  let rIn : ℝ := max χ_proj.rOut χ_emb.rOut
  have hrIn_pos : 0 < rIn := lt_of_lt_of_le (χ_proj.rIn_pos.trans χ_proj.rIn_lt_rOut)
    (le_max_left _ _)
  have hrIn_lt5 : rIn < 5 := max_lt hproj hemb
  let rOut : ℝ := (rIn + 5) / 2
  have hrIn_lt_rOut : rIn < rOut := by dsimp [rOut]; linarith
  have hrOut_lt5 : rOut < 5 := by dsimp [rOut]; linarith
  exact ⟨bumpLift n hrIn_pos hrIn_lt_rOut, hrOut_lt5, le_max_left _ _, le_max_right _ _⟩

private theorem localEntry_mem_differentialOperators [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {χ_proj χ_emb : ContDiffBump (0 : CoordinateSpace n)}
    (hproj : χ_proj.rOut < 5) (hemb : χ_emb.rOut < 5)
    (i : Fin A.card) (a : Fin rW) (b : Fin rV) :
    ∀ {m : ℕ} {L : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯},
      L ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ m →
      localEntry FrmV FrmW χ_proj χ_emb hproj hemb L i a b ∈
        differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
          C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯
          C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ m
  | 0, L, hL => by
    obtain ⟨χ_lift, hlift, hle_proj, hle_emb⟩ := exists_lift_bump n hproj hemb
    rw [mem_differentialOperators_zero_iff_smulCommutator] at hL ⊢
    intro g
    rw [smulCommutator_localEntry FrmV FrmW hproj hemb hlift hle_proj hle_emb,
      hL (gLift (A.chart i) (A.target_eq i) (A.contMDiffOn_chart i) χ_lift hlift g)]
    ext f y
    change χ_proj y * (FrmW.localFun 0 i y) a = 0
    simp [FrmW.localFun_zero]
  | m + 1, L, hL => by
    obtain ⟨χ_lift, hlift, hle_proj, hle_emb⟩ := exists_lift_bump n hproj hemb
    rw [mem_differentialOperators_succ_iff] at hL ⊢
    intro g
    rw [smulCommutator_localEntry FrmV FrmW hproj hemb hlift hle_proj hle_emb]
    exact localEntry_mem_differentialOperators FrmV FrmW hproj hemb i a b
      (hL (gLift (A.chart i) (A.target_eq i) (A.contMDiffOn_chart i) χ_lift hlift g))

/-- Scalar `(a, b)` multi-index coefficient of `D` in chart `i`, localized by concentric bumps
`χ_proj` and `χ_emb` with `χ_proj.rOut, χ_emb.rOut < 5`. -/
def localScalarCoeff [T2Space M] [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    (χ_proj χ_emb : ContDiffBump (0 : CoordinateSpace n))
    (hproj : χ_proj.rOut < 5) (hemb : χ_emb.rOut < 5) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (a : Fin rW) (b : Fin rV) (α : Fin n → ℕ) :
    C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ :=
  coordinateCoeff (coordBasis n).smoothCoord
    (localEntry FrmV FrmW χ_proj χ_emb hproj hemb D.1 i a b) α

/-- Each local scalar coefficient `localScalarCoeff` is supported in
`Metric.closedBall 0 χ_proj.rOut`. -/
theorem tsupport_localScalarCoeff_subset [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    (χ_proj χ_emb : ContDiffBump (0 : CoordinateSpace n))
    (hproj : χ_proj.rOut < 5) (hemb : χ_emb.rOut < 5) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (a : Fin rW) (b : Fin rV) (α : Fin n → ℕ) :
    tsupport (localScalarCoeff FrmV FrmW χ_proj χ_emb hproj hemb D i a b α) ⊆
      Metric.closedBall 0 χ_proj.rOut := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro y hy
  by_contra hnot
  have hb0 : χ_proj y = 0 := image_eq_zero_of_notMem_tsupport (by
    rw [χ_proj.tsupport_eq]; exact hnot)
  apply hy
  rw [localScalarCoeff, coordinateCoeff_def]
  simp only [ContMDiffMap.coe_smul, ContMDiffMap.coe_sum, Pi.smul_apply, Finset.sum_apply]
  refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun γ _ ↦ ?_)
  change _ * (χ_proj y * (FrmW.localFun _ i y) a) = 0
  simp [hb0]

/-- Real matrix coefficient `A_{i,α}(y) : ℝ^{rV} →L[ℝ] ℝ^{rW}` of `D` in chart `i`, localized by
concentric bumps `χ_proj` and `χ_emb`. -/
def localMatRealOf [T2Space M] [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    (χ_proj χ_emb : ContDiffBump (0 : CoordinateSpace n))
    (hproj : χ_proj.rOut < 5) (hemb : χ_emb.rOut < 5) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (α : Fin n → ℕ) (y : CoordinateSpace n) :
    EuclideanSpace ℝ (Fin rV) →L[ℝ] EuclideanSpace ℝ (Fin rW) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 fun a : Fin rW ↦
        ∑ b : Fin rV, localScalarCoeff FrmV FrmW χ_proj χ_emb hproj hemb D i a b α y * v b
      map_add' := fun v₁ v₂ ↦ by
        ext a; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        ext a; simp [Finset.mul_sum, mul_left_comm] }

/-- Entrywise evaluation of `localMatRealOf`. -/
theorem localMatRealOf_apply [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    (χ_proj χ_emb : ContDiffBump (0 : CoordinateSpace n))
    (hproj : χ_proj.rOut < 5) (hemb : χ_emb.rOut < 5) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (α : Fin n → ℕ) (y : CoordinateSpace n)
    (v : EuclideanSpace ℝ (Fin rV)) (a : Fin rW) :
    localMatRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i α y v a =
      ∑ b : Fin rV, localScalarCoeff FrmV FrmW χ_proj χ_emb hproj hemb D i a b α y * v b := by rfl

/-- Smoothness of the real local matrix coefficient `localMatRealOf`. -/
theorem contDiff_localMatRealOf [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    (χ_proj χ_emb : ContDiffBump (0 : CoordinateSpace n))
    (hproj : χ_proj.rOut < 5) (hemb : χ_emb.rOut < 5) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (α : Fin n → ℕ) :
    ContDiff ℝ ∞ (localMatRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i α) := by
  let rankOne (a : Fin rW) (b : Fin rV) :
      EuclideanSpace ℝ (Fin rV) →L[ℝ] EuclideanSpace ℝ (Fin rW) :=
    (EuclideanSpace.proj (𝕜 := ℝ) b).smulRight (EuclideanSpace.single a (1 : ℝ))
  have hEq : localMatRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i α =
      fun y ↦ ∑ a : Fin rW, ∑ b : Fin rV,
        localScalarCoeff FrmV FrmW χ_proj χ_emb hproj hemb D i a b α y • rankOne a b := by
    funext y
    ext v a
    rw [localMatRealOf_apply]
    simp only [sum_apply, smul_apply, rankOne, ContinuousLinearMap.smulRight_apply,
      WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
      PiLp.proj_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp
  rw [hEq]
  exact ContDiff.sum fun a _ ↦ ContDiff.sum fun b _ ↦
    (contMDiff_iff_contDiff.1
      (localScalarCoeff FrmV FrmW χ_proj χ_emb hproj hemb D i a b α).contMDiff).smul
      contDiff_const

/-- Support containment `tsupport (localMatRealOf ...) ⊆ Metric.closedBall 0 χ_proj.rOut`. -/
theorem tsupport_localMatRealOf_subset [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    (χ_proj χ_emb : ContDiffBump (0 : CoordinateSpace n))
    (hproj : χ_proj.rOut < 5) (hemb : χ_emb.rOut < 5) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (α : Fin n → ℕ) :
    tsupport (localMatRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i α) ⊆
      Metric.closedBall 0 χ_proj.rOut := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro y hy
  by_contra hnot
  apply hy
  ext v a
  simp only [localMatRealOf_apply, zero_apply, PiLp.zero_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have h0 : localScalarCoeff FrmV FrmW χ_proj χ_emb hproj hemb D i a b α y = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦
      hnot (tsupport_localScalarCoeff_subset FrmV FrmW χ_proj χ_emb hproj hemb D i a b α h)
  simp [h0]

/-- Compact support of `localMatRealOf`. -/
theorem hasCompactSupport_localMatRealOf [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    (χ_proj χ_emb : ContDiffBump (0 : CoordinateSpace n))
    (hproj : χ_proj.rOut < 5) (hemb : χ_emb.rOut < 5) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (α : Fin n → ℕ) :
    HasCompactSupport (localMatRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i α) :=
  (isCompact_closedBall (0 : CoordinateSpace n) χ_proj.rOut).of_isClosed_subset isClosed_closure
    (tsupport_localMatRealOf_subset FrmV FrmW χ_proj χ_emb hproj hemb D i α)

/-- Local coordinate differential expression acting on smooth `ℝ^{rV}`-valued functions,
parametrized by concentric bumps `χ_proj` and `χ_emb`. -/
def localDiffApplyRealOf [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    (χ_proj χ_emb : ContDiffBump (0 : CoordinateSpace n))
    (hproj : χ_proj.rOut < 5) (hemb : χ_emb.rOut < 5) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℝ (Fin rV))
    (y : CoordinateSpace n) : EuclideanSpace ℝ (Fin rW) :=
  ∑ k ∈ Finset.range (d + 1), ∑ α ∈ piAntidiag Finset.univ k,
    localMatRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i α y
      (coordinateDeriv (multiIndexWord α) u y)

private theorem bumpFour_rOut_lt_five' (n : ℕ) : (bumpFour n).rOut < 5 := by
  rw [bumpFour_rOut]; norm_num

private theorem bumpOuter_rOut_lt_five' (n : ℕ) : (bumpOuter n).rOut < 5 := by
  rw [bumpOuter_rOut]; norm_num

/-- Real matrix coefficient `A_{i,α}(y) : ℝ^{rV} →L[ℝ] ℝ^{rW}` of `D` in chart `i` using the
standard `BallAtlas` bumps `bumpFour` and `bumpOuter`. -/
def localMatReal [T2Space M] [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (α : Fin n → ℕ) (y : CoordinateSpace n) :
    EuclideanSpace ℝ (Fin rV) →L[ℝ] EuclideanSpace ℝ (Fin rW) :=
  localMatRealOf FrmV FrmW (bumpFour n) (bumpOuter n)
    (by rw [bumpFour_rOut]; norm_num) (by rw [bumpOuter_rOut]; norm_num) D i α y

@[simp] theorem localMatReal_apply [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (α : Fin n → ℕ) (y : CoordinateSpace n)
    (v : EuclideanSpace ℝ (Fin rV)) (a : Fin rW) :
    localMatReal FrmV FrmW D i α y v a =
      ∑ b : Fin rV,
        localScalarCoeff FrmV FrmW (bumpFour n) (bumpOuter n)
          (by rw [bumpFour_rOut]; norm_num) (by rw [bumpOuter_rOut]; norm_num) D i a b α y *
          v b := by rfl

/-- Smoothness of the real local matrix coefficient `localMatReal`. -/
theorem contDiff_localMatReal [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (α : Fin n → ℕ) :
    ContDiff ℝ ∞ (localMatReal FrmV FrmW D i α) :=
  contDiff_localMatRealOf FrmV FrmW (bumpFour n) (bumpOuter n)
    (bumpFour_rOut_lt_five' n) (bumpOuter_rOut_lt_five' n) D i α

/-- Support containment `tsupport (localMatReal ...) ⊆ closedBall 0 (46 / 10)`. -/
theorem tsupport_localMatReal_subset [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (α : Fin n → ℕ) :
    tsupport (localMatReal FrmV FrmW D i α) ⊆ Metric.closedBall 0 (46 / 10) := by
  have h := tsupport_localMatRealOf_subset FrmV FrmW (bumpFour n) (bumpOuter n)
    (bumpFour_rOut_lt_five' n) (bumpOuter_rOut_lt_five' n) D i α
  rw [bumpFour_rOut] at h
  exact h

/-- Compact support of the real local matrix coefficient `localMatReal`. -/
theorem hasCompactSupport_localMatReal [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (α : Fin n → ℕ) :
    HasCompactSupport (localMatReal FrmV FrmW D i α) :=
  hasCompactSupport_localMatRealOf FrmV FrmW (bumpFour n) (bumpOuter n)
    (bumpFour_rOut_lt_five' n) (bumpOuter_rOut_lt_five' n) D i α

/-- Complexified matrix coefficient `A_{i,α,ℂ}(y) : ℂ^{rV} →L[ℂ] ℂ^{rW}` of `D` in chart `i`. -/
def localMatC [T2Space M] [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (α : Fin n → ℕ) (y : CoordinateSpace n) :
    EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW) :=
  complexifyCLM (localMatReal FrmV FrmW D i α y)

/-- Smoothness of the complexified local matrix coefficient `localMatC`. -/
theorem contDiff_localMatC [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (α : Fin n → ℕ) :
    ContDiff ℝ ∞ (localMatC FrmV FrmW D i α) :=
  complexifyCLM.contDiff.comp (contDiff_localMatReal FrmV FrmW D i α)

/-- Support containment `tsupport (localMatC ...) ⊆ closedBall 0 (46 / 10)`. -/
theorem tsupport_localMatC_subset [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (α : Fin n → ℕ) :
    tsupport (localMatC FrmV FrmW D i α) ⊆ Metric.closedBall 0 (46 / 10) :=
  (tsupport_comp_subset (map_zero complexifyCLM) _).trans
    (tsupport_localMatReal_subset FrmV FrmW D i α)

/-- Local coordinate differential expression acting on smooth `ℝ^{rV}`-valued functions. -/
def localDiffApplyReal [T2Space M] [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℝ (Fin rV))
    (y : CoordinateSpace n) : EuclideanSpace ℝ (Fin rW) :=
  localDiffApplyRealOf FrmV FrmW (bumpFour n) (bumpOuter n)
    (by rw [bumpFour_rOut]; norm_num) (by rw [bumpOuter_rOut]; norm_num) D i u y

/-- Local coordinate differential expression acting on smooth `ℂ^{rV}`-valued functions. -/
def localDiffApplyC [T2Space M] [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℂ (Fin rV))
    (y : CoordinateSpace n) : EuclideanSpace ℂ (Fin rW) :=
  ∑ k ∈ Finset.range (d + 1), ∑ α ∈ piAntidiag Finset.univ k,
    localMatC FrmV FrmW D i α y (coordinateDeriv (multiIndexWord α) u y)

/-- Expansion of `localDiffApplyReal` as a sum over multi-indices of degree `≤ d`. -/
theorem localDiffApplyReal_eq [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℝ (Fin rV))
    (y : CoordinateSpace n) :
    localDiffApplyReal FrmV FrmW D i u y =
      ∑ k ∈ Finset.range (d + 1), ∑ α ∈ piAntidiag Finset.univ k,
        localMatReal FrmV FrmW D i α y (coordinateDeriv (multiIndexWord α) u y) := by rfl

/-- Expansion of `localDiffApplyC` as a sum over multi-indices of degree `≤ d`. -/
theorem localDiffApplyC_eq [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    [ContMDiffVectorBundle ∞ G W I] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℂ (Fin rV))
    (y : CoordinateSpace n) :
    localDiffApplyC FrmV FrmW D i u y =
      ∑ k ∈ Finset.range (d + 1), ∑ α ∈ piAntidiag Finset.univ k,
        localMatC FrmV FrmW D i α y (coordinateDeriv (multiIndexWord α) u y) := by rfl

/-- The Kohn–Nirenberg Fourier differential symbol of `D` in chart `i`. -/
def localDiffSymbol [T2Space M] [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) :
    CoordinateSpace n × CoordinateSpace n →
      EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW) :=
  differentialSymbol (multiIndexFinset n d)
    (fun α j ↦ EuclideanSpace.single ((multiIndexWord α).get j) (1 : ℝ))
    (localMatC FrmV FrmW D i)

/-- Pointwise polynomial formula for the local Fourier symbol `localDiffSymbol`. -/
theorem localDiffSymbol_apply [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (y ξ : CoordinateSpace n) :
    localDiffSymbol FrmV FrmW D i (y, ξ) =
      ∑ k ∈ Finset.range (d + 1), ∑ α ∈ piAntidiag Finset.univ k,
        (Complex.I ^ k * ∏ a : Fin n, (ξ a : ℂ) ^ (α a)) • localMatC FrmV FrmW D i α y := by
  rw [localDiffSymbol, differentialSymbol_eq_sum_pow_mul, sum_multiIndexFinset]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α hα ↦ ?_
  rw [mem_piAntidiag] at hα
  rw [prod_get_eq_list_prod_map (multiIndexWord α)
    (fun a ↦ (⟪ξ, EuclideanSpace.single a 1⟫ : ℂ)),
    list_prod_map_multiIndexWord, length_multiIndexWord, hα.1]
  congr 2
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  simp

/-- Quantizing `localDiffSymbol D i` on a Schwartz function reproduces `localDiffApplyC D i`. -/
theorem quantizeSchwartzValue_localDiffSymbol [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (u : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin rV)))
    (y : CoordinateSpace n) :
    quantizeSchwartzValue (localDiffSymbol FrmV FrmW D i) u y =
      localDiffApplyC FrmV FrmW D i u y := by
  rw [localDiffSymbol, quantizeSchwartzValue_differentialSymbol_eq_sum_iteratedFDeriv,
    sum_multiIndexFinset, localDiffApplyC]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  rw [← coordinateDeriv_eq_iteratedFDeriv (multiIndexWord α) (u.smooth _)]

private theorem sectionOfLocal_eq_sum_embedCoord [T2Space M] [ContMDiffVectorBundle ∞ F V I]
    (FrmV : BundleFraming A F V rV) (i : Fin A.card)
    (χ_emb : ContDiffBump (0 : CoordinateSpace n)) (hemb : χ_emb.rOut < 5)
    (u : CoordinateSpace n → EuclideanSpace ℝ (Fin rV))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsupp : tsupport u ⊆ Metric.ball 0 χ_emb.rIn) :
    FrmV.sectionOfLocal i u hu hcs
        (hsupp.trans (Metric.ball_subset_ball (χ_emb.rIn_lt_rOut.trans hemb).le)) =
      ∑ b : Fin rV, embedCoord FrmV i b χ_emb hemb
        ⟨fun y ↦ u y b, contMDiff_iff_contDiff.2
          ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.comp hu)⟩ := by
  ext x
  rw [contMDiffSection_sum_apply]
  by_cases hx : x ∈ (A.chart i).source
  · let _ := FrmV.isLinear i
    have hbase := FrmV.source_subset_baseSet i hx
    rw [FrmV.sectionOfLocal_apply_of_mem _ _ _ _ _ hx]
    have hsum : ∀ b : Fin rV,
        embedCoord FrmV i b χ_emb hemb
          ⟨fun y ↦ u y b, contMDiff_iff_contDiff.2
            ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.comp hu)⟩ x =
          ((FrmV.triv i).linearEquivAt ℝ x hbase).symm
            (FrmV.fiberEquiv.symm ((χ_emb (A.chart i x) * u (A.chart i x) b) •
              EuclideanSpace.single b (1 : ℝ))) := fun b ↦ by
      dsimp only [embedCoord]
      rw [FrmV.sectionOfLocal_apply_of_mem _ _ _ _ _ hx]
      rfl
    simp_rw [hsum, ← map_sum]
    congr 2
    ext a
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
    by_cases hy : A.chart i x ∈ Metric.ball (0 : CoordinateSpace n) χ_emb.rIn
    · rw [χ_emb.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_mul]
    · have hu0 : u (A.chart i x) = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hy (hsupp h)
      simp [hu0]
  · rw [FrmV.sectionOfLocal_apply_of_notMem _ _ _ _ _ hx]
    symm
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    exact FrmV.sectionOfLocal_apply_of_notMem _ _ _ _ _ hx

/-- Exact coordinate representation on compactly supported local sections for arbitrary
concentric chart bumps `χ_proj` and `χ_emb`. -/
theorem bump_smul_localFun_diffOp_sectionOfLocal [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    (χ_proj χ_emb : ContDiffBump (0 : CoordinateSpace n))
    (hproj : χ_proj.rOut < 5) (hemb : χ_emb.rOut < 5) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℝ (Fin rV))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsupp : tsupport u ⊆ Metric.ball 0 χ_emb.rIn) (y : CoordinateSpace n) :
    χ_proj y •
        FrmW.localFun (D.1 (FrmV.sectionOfLocal i u hu hcs
          (hsupp.trans (Metric.ball_subset_ball (χ_emb.rIn_lt_rOut.trans hemb).le)))) i y =
      localDiffApplyRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i u y := by
  ext a
  rw [sectionOfLocal_eq_sum_embedCoord FrmV i χ_emb hemb u hu hcs hsupp, map_sum]
  have hloc_sum : ∀ (s : Finset (Fin rV)) (f : Fin rV → Cₛ^∞⟮I; G, W⟯),
      FrmW.localFun (∑ b ∈ s, f b) i y = ∑ b ∈ s, FrmW.localFun (f b) i y := fun s f ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [FrmW.localFun_zero]
    | insert b s hb ih => simp [Finset.sum_insert hb, FrmW.localFun_add, ih]
  rw [hloc_sum, localDiffApplyRealOf]
  simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum,
    localMatRealOf_apply]
  have hcomp : ∀ (b : Fin rV),
      χ_proj y *
        (FrmW.localFun (D.1 (embedCoord FrmV i b χ_emb hemb
          ⟨fun z ↦ u z b, contMDiff_iff_contDiff.2
            ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.comp hu)⟩)) i y) a =
      ∑ k ∈ Finset.range (d + 1), ∑ α ∈ piAntidiag Finset.univ k,
        localScalarCoeff FrmV FrmW χ_proj χ_emb hproj hemb D i a b α y *
          (coordinateDeriv (multiIndexWord α) u y) b := fun b ↦ by
    let fb : C^∞⟮𝓘(ℝ, CoordinateSpace n), CoordinateSpace n; ℝ⟯ :=
      ⟨fun z ↦ u z b, contMDiff_iff_contDiff.2
        ((EuclideanSpace.proj (𝕜 := ℝ) b).contDiff.comp hu)⟩
    have hD_eq := (coordBasis n).eq_coordinateOperator_coordinateCoeff
      (localEntry_mem_differentialOperators FrmV FrmW hproj hemb i a b D.2)
    have hval := congrArg (fun T ↦ T fb y) hD_eq
    change ((localEntry FrmV FrmW χ_proj χ_emb hproj hemb D.1 i a b) fb) y = _
    rw [hval, coordinateOperator_apply]
    simp only [ContMDiffMap.coe_sum, Finset.sum_apply, smul_eq_mul, ContMDiffMap.coe_mul,
      Pi.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
    rw [multiIndexDeriv_coordBasis_apply, mul_comm]
    congr 1
    exact (EuclideanSpace.proj (𝕜 := ℝ) b).coordinateDeriv_comp_left
      (multiIndexWord α) (hu.of_le (by simp)) y
  simp_rw [hcomp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]

/-- Exact coordinate representation on compactly supported local sections for `bumpFour` and
`bumpOuter`. -/
theorem bumpFour_smul_localFun_diffOp_sectionOfLocal [T2Space M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℝ (Fin rV))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsupp : tsupport u ⊆ Metric.ball 0 (47 / 10)) (y : CoordinateSpace n) :
    bumpFour n y •
        FrmW.localFun (D.1 (FrmV.sectionOfLocal i u hu hcs
          (hsupp.trans (Metric.ball_subset_ball (by norm_num))))) i y =
      localDiffApplyReal FrmV FrmW D i u y :=
  bump_smul_localFun_diffOp_sectionOfLocal FrmV FrmW (bumpFour n) (bumpOuter n)
    (bumpFour_rOut_lt_five' n) (bumpOuter_rOut_lt_five' n) D i u hu hcs
    (by rw [bumpOuter_rIn]; exact hsupp) y

/-- Pointwise coordinate formula for `D s` on `Metric.ball 0 χ_proj.rIn` for arbitrary concentric
bumps `χ_proj` and `χ_emb` (`χ_proj.rOut < χ_emb.rIn`, `χ_emb.rOut < 5`). -/
theorem localFun_diffOp_apply_eq_of_bump [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    (χ_proj χ_emb : ContDiffBump (0 : CoordinateSpace n))
    (h_conc : χ_proj.rOut < χ_emb.rIn) (hemb : χ_emb.rOut < 5) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (s : Cₛ^∞⟮I; F, V⟯) {u : CoordinateSpace n → EuclideanSpace ℝ (Fin rV)}
    (hu : ContDiff ℝ ∞ u) {y : CoordinateSpace n} (hy : y ∈ Metric.ball 0 χ_proj.rIn)
    (heq : u =ᶠ[𝓝 y] FrmV.localFun s i) :
    FrmW.localFun (D.1 s) i y =
      localDiffApplyRealOf FrmV FrmW χ_proj χ_emb
        (h_conc.trans (χ_emb.rIn_lt_rOut.trans hemb)) hemb D i u y := by
  have hproj : χ_proj.rOut < 5 := h_conc.trans (χ_emb.rIn_lt_rOut.trans hemb)
  let ucut : CoordinateSpace n → EuclideanSpace ℝ (Fin rV) := fun z ↦ χ_proj z • u z
  have hucut_cd : ContDiff ℝ ∞ ucut := χ_proj.contDiff.smul hu
  have hucut_cs : HasCompactSupport ucut := χ_proj.hasCompactSupport.smul_right
  have hucut_supp : tsupport ucut ⊆ Metric.ball 0 χ_emb.rIn :=
    (tsupport_smul_subset_left (f := χ_proj) (g := u)).trans (by
      rw [χ_proj.tsupport_eq]
      exact Metric.closedBall_subset_ball h_conc)
  let scut : Cₛ^∞⟮I; F, V⟯ :=
    FrmV.sectionOfLocal i ucut hucut_cd hucut_cs
      (hucut_supp.trans (Metric.ball_subset_ball (χ_emb.rIn_lt_rOut.trans hemb).le))
  have hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5 :=
    Metric.ball_subset_ball (χ_proj.rIn_lt_rOut.trans hproj).le hy
  have hx : (A.chart i).symm y ∈ (A.chart i).source :=
    (A.chart i).map_target (by rw [A.target_eq]; exact hy5)
  have hnhds_y : ucut =ᶠ[𝓝 y] u := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    simp [ucut, χ_proj.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
  have hnhds_sec : ∀ᶠ x in 𝓝 ((A.chart i).symm y), (s - scut) x = 0 := by
    have hcont_chart : ContinuousAt (A.chart i) ((A.chart i).symm y) :=
      (A.chart i).continuousAt hx
    have hchart_eq : A.chart i ((A.chart i).symm y) = y :=
      (A.chart i).right_inv (by rw [A.target_eq]; exact hy5)
    have h1 := hcont_chart.eventually (hchart_eq.symm ▸ (hnhds_y.trans heq))
    have h2 := (A.chart i).open_source.mem_nhds hx
    filter_upwards [h1, h2] with x hx1 hx2
    rw [ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero]
    let _ := FrmV.isLinear i
    have hbase := FrmV.source_subset_baseSet i hx2
    have hloc : FrmV.localFun scut i (A.chart i x) = FrmV.localFun s i (A.chart i x) := by
      rw [FrmV.localFun_sectionOfLocal_self]; exact hx1
    rw [FrmV.localFun_comp_chart scut i hx2, FrmV.localFun_comp_chart s i hx2] at hloc
    have htr := FrmV.fiberEquiv.injective hloc
    exact (((FrmV.triv i).linearEquivAt ℝ x hbase).injective htr).symm
  have hD_eq : D.1 s ((A.chart i).symm y) = D.1 scut ((A.chart i).symm y) := by
    have h0 := diffOp_apply_eq_zero_of_eventuallyEq_zero D hnhds_sec
    rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at h0
    exact h0
  have hlocD : FrmW.localFun (D.1 s) i y = FrmW.localFun (D.1 scut) i y := by
    rw [FrmW.localFun_apply_of_mem _ i hy5, FrmW.localFun_apply_of_mem _ i hy5, hD_eq]
  have hb1 : χ_proj y = 1 :=
    χ_proj.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  rw [hlocD, ← one_smul ℝ (FrmW.localFun (D.1 scut) i y), ← hb1,
    bump_smul_localFun_diffOp_sectionOfLocal FrmV FrmW χ_proj χ_emb hproj hemb D i ucut
      hucut_cd hucut_cs hucut_supp y]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_
  rw [(hnhds_y.coordinateDeriv (multiIndexWord α)).eq_of_nhds]

/-- Pointwise coordinate formula for `D s` on `Metric.ball 0 (42 / 10)` using any smooth function
`u` agreeing with `FrmV.localFun s i` near `y`. -/
theorem localFun_diffOp_apply_eq [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (s : Cₛ^∞⟮I; F, V⟯) {u : CoordinateSpace n → EuclideanSpace ℝ (Fin rV)}
    (hu : ContDiff ℝ ∞ u) {y : CoordinateSpace n} (hy : y ∈ Metric.ball 0 (42 / 10))
    (heq : u =ᶠ[𝓝 y] FrmV.localFun s i) :
    FrmW.localFun (D.1 s) i y = localDiffApplyReal FrmV FrmW D i u y :=
  localFun_diffOp_apply_eq_of_bump FrmV FrmW (bumpFour n) (bumpOuter n)
    (by rw [bumpFour_rOut, bumpOuter_rIn]; norm_num) (bumpOuter_rOut_lt_five' n) D i s hu
    (by rw [bumpFour_rIn]; exact hy) heq

/-- Complexified pointwise coordinate formula on `Metric.ball 0 (42 / 10)`. -/
theorem localComplex_diffOp_apply_eq [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (s : ComplexSection I F V)
    {u : CoordinateSpace n → EuclideanSpace ℂ (Fin rV)} (hu : ContDiff ℝ ∞ u)
    {y : CoordinateSpace n} (hy : y ∈ Metric.ball 0 (42 / 10))
    (heq : u =ᶠ[𝓝 y] FrmV.localComplex s i) :
    FrmW.localComplex (complexifyLinearMap D.1 s) i y = localDiffApplyC FrmV FrmW D i u y := by
  have hre : (fun z ↦ reEucl rV (u z)) =ᶠ[𝓝 y] FrmV.localFun s.re i := by
    filter_upwards [heq] with z hz; simp [hz, FrmV.localComplex_eq]
  have him : (fun z ↦ imEucl rV (u z)) =ᶠ[𝓝 y] FrmV.localFun s.im i := by
    filter_upwards [heq] with z hz; simp [hz, FrmV.localComplex_eq]
  have h1 := localFun_diffOp_apply_eq FrmV FrmW D i s.re ((reEucl rV).contDiff.comp hu) hy hre
  have h2 := localFun_diffOp_apply_eq FrmV FrmW D i s.im ((imEucl rV).contDiff.comp hu) hy him
  rw [FrmW.localComplex_eq, complexifyLinearMap_re, complexifyLinearMap_im, h1, h2,
    localDiffApplyReal, localDiffApplyReal, localDiffApplyRealOf, localDiffApplyRealOf,
    localDiffApplyC]
  have hmk_sum : ∀ {ι : Type} (t : Finset ι)
      (f g : ι → EuclideanSpace ℝ (Fin rW)),
      mkComplexEucl rW (∑ j ∈ t, f j) (∑ j ∈ t, g j) =
        ∑ j ∈ t, mkComplexEucl rW (f j) (g j) := fun t f g ↦ by
    ext a; apply Complex.ext <;> simp
  refine (hmk_sum (Finset.range (d + 1)) _ _).trans ?_
  refine Finset.sum_congr rfl fun k _ ↦ (hmk_sum (piAntidiag Finset.univ k) _ _).trans ?_
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [localMatC, complexifyCLM_apply]
  congr 2
  · exact (reEucl rV).coordinateDeriv_comp_left (multiIndexWord α) (hu.of_le (by simp)) y
  · exact (imEucl rV).coordinateDeriv_comp_left (multiIndexWord α) (hu.of_le (by simp)) y

/-- For a compactly supported section `s` with `tsupport u ⊆ Metric.ball 0 χ_proj.rIn`, `D s`
equals `sectionOfLocal` of `localDiffApplyRealOf ... D i u`. -/
theorem diffOp_sectionOfLocal_eq_of_bump [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    (χ_proj χ_emb : ContDiffBump (0 : CoordinateSpace n))
    (h_conc : χ_proj.rOut < χ_emb.rIn) (hemb : χ_emb.rOut < 5) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℝ (Fin rV))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsupp : tsupport u ⊆ Metric.ball 0 χ_proj.rIn) :
    let hproj : χ_proj.rOut < 5 := h_conc.trans (χ_emb.rIn_lt_rOut.trans hemb)
    ∃ (hcd : ContDiff ℝ ∞ (localDiffApplyRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i u))
      (hcs' : HasCompactSupport (localDiffApplyRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i u))
      (hsupp' :
        tsupport (localDiffApplyRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i u) ⊆ Metric.ball 0 5),
      D.1 (FrmV.sectionOfLocal i u hu hcs
        (hsupp.trans (Metric.ball_subset_ball (χ_proj.rIn_lt_rOut.trans hproj).le))) =
      FrmW.sectionOfLocal i (localDiffApplyRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i u)
        hcd hcs' hsupp' := by
  have hproj : χ_proj.rOut < 5 := h_conc.trans (χ_emb.rIn_lt_rOut.trans hemb)
  have hrIn5 : χ_proj.rIn ≤ 5 := (χ_proj.rIn_lt_rOut.trans hproj).le
  have hcd : ContDiff ℝ ∞ (localDiffApplyRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i u) :=
    ContDiff.sum fun k _ ↦ ContDiff.sum fun α _ ↦
      (contDiff_localMatRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i α).clm_apply
        (hu.coordinateDeriv _)
  have hts : tsupport (localDiffApplyRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i u) ⊆
      tsupport u := by
    refine closure_minimal (fun y hy ↦ ?_) isClosed_closure
    by_contra hnot
    apply hy
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun α _ ↦ ?_
    have h0 : coordinateDeriv (multiIndexWord α) u y = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦
        hnot (tsupport_coordinateDeriv_subset (multiIndexWord α) u h)
    simp [h0]
  have hcs' :
      HasCompactSupport (localDiffApplyRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i u) :=
    hcs.of_isClosed_subset isClosed_closure hts
  have hsupp' :
      tsupport (localDiffApplyRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i u) ⊆ Metric.ball 0 5 :=
    hts.trans (hsupp.trans (Metric.ball_subset_ball hrIn5))
  refine ⟨hcd, hcs', hsupp', ?_⟩
  set s := FrmV.sectionOfLocal i u hu hcs (hsupp.trans (Metric.ball_subset_ball hrIn5))
  ext x
  by_cases hx : x ∈ (A.chart i).source
  · set y := A.chart i x
    have hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5 := by
      rw [← A.target_eq]; exact (A.chart i).map_source hx
    rw [FrmW.sectionOfLocal_apply_of_mem i _ hcd hcs' hsupp' hx]
    let _ := FrmW.isLinear i
    have hbase := FrmW.source_subset_baseSet i hx
    refine ((FrmW.triv i).linearEquivAt ℝ x hbase).injective ?_
    refine FrmW.fiberEquiv.injective ?_
    have htr := ((FrmW.triv i).linearEquivAt ℝ x hbase).apply_symm_apply
      (FrmW.fiberEquiv.symm (localDiffApplyRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i u y))
    simp only [Trivialization.linearEquivAt_symm_apply] at htr
    rw [htr, FrmW.fiberEquiv.apply_symm_apply]
    change FrmW.fiberEquiv ((FrmW.triv i ⟨x, D.1 s x⟩).2) = _
    rw [← FrmW.localFun_comp_chart (D.1 s) i hx]
    by_cases hyIn : y ∈ Metric.ball (0 : CoordinateSpace n) χ_proj.rIn
    · have heq : u =ᶠ[𝓝 y] FrmV.localFun s i :=
        Eventually.of_forall fun z ↦ (FrmV.localFun_sectionOfLocal_self i u hu hcs _ z).symm
      exact localFun_diffOp_apply_eq_of_bump FrmV FrmW χ_proj χ_emb h_conc hemb D i s hu hyIn heq
    · have hnot : y ∉ tsupport u := fun h ↦ hyIn (hsupp h)
      have hR0 : localDiffApplyRealOf FrmV FrmW χ_proj χ_emb hproj hemb D i u y = 0 :=
        image_eq_zero_of_notMem_tsupport fun h ↦ hnot (hts h)
      have hEv_s : ∀ᶠ x' in 𝓝 x, s x' = 0 := by
        have hcont := (A.chart i).continuousAt hx
        filter_upwards [(A.chart i).open_source.mem_nhds hx,
          hcont.eventually (isClosed_closure.isOpen_compl.mem_nhds hnot)] with x' hx' hnot'
        rw [FrmV.sectionOfLocal_apply_of_mem i u hu hcs _ hx',
          image_eq_zero_of_notMem_tsupport hnot', map_zero]
        let _ := FrmV.isLinear i
        exact ((FrmV.triv i).linearEquivAt ℝ x' (FrmV.source_subset_baseSet i hx')).symm.map_zero
      have hDs0 : D.1 s x = 0 := diffOp_apply_eq_zero_of_eventuallyEq_zero D hEv_s
      rw [hR0, FrmW.localFun_comp_chart _ i hx, hDs0]
      change FrmW.fiberEquiv ((FrmW.triv i).linearEquivAt ℝ x hbase 0) = 0
      rw [map_zero, map_zero]
  · rw [FrmW.sectionOfLocal_apply_of_notMem i _ hcd hcs' hsupp' hx]
    set K : Set M := (A.chart i).symm '' tsupport u
    have hK_compact : IsCompact K :=
      hcs.image_of_continuousOn ((A.chart i).continuousOn_invFun.mono
        (by rw [A.target_eq]; exact hsupp.trans (Metric.ball_subset_ball hrIn5)))
    have hK_sub : K ⊆ (A.chart i).source := by
      rintro _ ⟨z, hz, rfl⟩
      exact (A.chart i).map_target (by
        rw [A.target_eq]; exact Metric.ball_subset_ball hrIn5 (hsupp hz))
    have hxK : x ∉ K := fun h ↦ hx (hK_sub h)
    refine diffOp_apply_eq_zero_of_eventuallyEq_zero D ?_
    filter_upwards [hK_compact.isClosed.isOpen_compl.mem_nhds hxK] with x' hx'
    by_cases hx's : x' ∈ (A.chart i).source
    · have hnot : A.chart i x' ∉ tsupport u := fun h ↦
        hx' ⟨A.chart i x', h, (A.chart i).left_inv hx's⟩
      rw [FrmV.sectionOfLocal_apply_of_mem i u hu hcs _ hx's,
        image_eq_zero_of_notMem_tsupport hnot, map_zero]
      let _ := FrmV.isLinear i
      exact ((FrmV.triv i).linearEquivAt ℝ x' (FrmV.source_subset_baseSet i hx's)).symm.map_zero
    · exact FrmV.sectionOfLocal_apply_of_notMem i u hu hcs _ hx's

/-- For a compactly supported section `s` with `tsupport u ⊆ ball 0 (42 / 10)`, `D s` equals
`sectionOfLocal` of `localDiffApplyReal D i u`. -/
theorem diffOp_sectionOfLocal_eq [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (u : CoordinateSpace n → EuclideanSpace ℝ (Fin rV))
    (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsupp : tsupport u ⊆ Metric.ball 0 (42 / 10)) :
    ∃ (hcd : ContDiff ℝ ∞ (localDiffApplyReal FrmV FrmW D i u))
      (hcs' : HasCompactSupport (localDiffApplyReal FrmV FrmW D i u))
      (hsupp' : tsupport (localDiffApplyReal FrmV FrmW D i u) ⊆ Metric.ball 0 5),
      D.1 (FrmV.sectionOfLocal i u hu hcs
        (hsupp.trans (Metric.ball_subset_ball (by norm_num)))) =
      FrmW.sectionOfLocal i (localDiffApplyReal FrmV FrmW D i u) hcd hcs' hsupp' :=
  diffOp_sectionOfLocal_eq_of_bump FrmV FrmW (bumpFour n) (bumpOuter n)
    (by rw [bumpFour_rOut, bumpOuter_rIn]; norm_num) (bumpOuter_rOut_lt_five' n) D i u hu hcs
    (by rw [bumpFour_rIn]; exact hsupp)

end LocalMatrixRep

/-! ### Principal symbol in coordinates and local ellipticity -/

section LocalPrincipal

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ} {A : BallAtlas I M n}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]
  {rV : ℕ}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  {rW : ℕ}

/-- Geometric real principal symbol `∑_{|α|=d} ξ^α • A_{i,α}(y)` of `D` in chart `i`. -/
def localPrincipalReal [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (y ξ : CoordinateSpace n) :
    EuclideanSpace ℝ (Fin rV) →L[ℝ] EuclideanSpace ℝ (Fin rW) :=
  ∑ α ∈ piAntidiag Finset.univ d, (∏ a : Fin n, (ξ a) ^ (α a)) • localMatReal FrmV FrmW D i α y

/-- Complexified geometric principal symbol `σ_{D,i,ℂ}(y, ξ)` of `D` in chart `i`. -/
def localPrincipalC [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (y ξ : CoordinateSpace n) :
    EuclideanSpace ℂ (Fin rV) →L[ℂ] EuclideanSpace ℂ (Fin rW) :=
  complexifyCLM (localPrincipalReal FrmV FrmW D i y ξ)

/-- The complexified local principal symbol is `complexifyCLM` of `localPrincipalReal`. -/
theorem localPrincipalC_eq [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (y ξ : CoordinateSpace n) :
    localPrincipalC FrmV FrmW D i y ξ =
      complexifyCLM (localPrincipalReal FrmV FrmW D i y ξ) := by rfl

/-- Explicit degree-`d` homogeneous polynomial expansion of `localPrincipalC`. -/
theorem localPrincipalC_eq_sum [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) (y ξ : CoordinateSpace n) :
    localPrincipalC FrmV FrmW D i y ξ =
      ∑ α ∈ piAntidiag Finset.univ d,
        (∏ a : Fin n, (ξ a : ℂ) ^ (α a)) • localMatC FrmV FrmW D i α y := by
  rw [localPrincipalC, localPrincipalReal, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, localMatC]
  ext w a
  simp only [smul_apply, PiLp.smul_apply, Complex.real_smul]
  push_cast
  rfl

/-- Joint smoothness of `localPrincipalReal` in `(y, ξ)`. -/
theorem contDiff_localPrincipalReal [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) :
    ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
      localPrincipalReal FrmV FrmW D i p.1 p.2) := by
  refine ContDiff.sum fun α _ ↦ ?_
  have hpoly : ContDiff ℝ ∞ (fun p : CoordinateSpace n × CoordinateSpace n ↦
      ∏ a : Fin n, (p.2 a) ^ (α a)) :=
    contDiff_prod fun a _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp contDiff_snd).pow (α a)
  exact hpoly.smul ((contDiff_localMatReal FrmV FrmW D i α).comp contDiff_fst)

/-- Coordinate linear phase function `z ↦ χ z * ⟪ξ, z - y₀⟫` pushed forward onto `M` along any
coordinate chart `chart` with target `Metric.ball 0 R` and smooth bump `χ` (`χ.rOut < R`). -/
def coordPhaseOf {R : ℝ} (chart : OpenPartialHomeomorph M (CoordinateSpace n))
    (hchart_target : chart.target = Metric.ball 0 R)
    (hchart_smooth : ContMDiffOn I 𝓘(ℝ, CoordinateSpace n) ∞ chart chart.source)
    (χ : ContDiffBump (0 : CoordinateSpace n)) (hχ : χ.rOut < R)
    (y₀ ξ : CoordinateSpace n) : C^∞⟮I, M; ℝ⟯ :=
  pushChartFun chart hchart_target hchart_smooth (fun z ↦ χ z * ⟪ξ, z - y₀⟫)
    (χ.contDiff.mul ((innerSL ℝ ξ).contDiff.comp (contDiff_id.sub contDiff_const)))
    χ.hasCompactSupport.mul_right
    ((tsupport_mul_subset_left (f := χ) (g := fun z ↦ ⟪ξ, z - y₀⟫)).trans (by
      rw [χ.tsupport_eq]
      exact Metric.closedBall_subset_ball hχ))

/-- On `Metric.closedBall 0 χ.rIn`, `coordPhaseOf` equals the linear phase `z ↦ ⟪ξ, z - y₀⟫`. -/
theorem coordPhaseOf_apply_symm_of_mem {R : ℝ}
    (chart : OpenPartialHomeomorph M (CoordinateSpace n))
    (hchart_target : chart.target = Metric.ball 0 R)
    (hchart_smooth : ContMDiffOn I 𝓘(ℝ, CoordinateSpace n) ∞ chart chart.source)
    (χ : ContDiffBump (0 : CoordinateSpace n)) (hχ : χ.rOut < R)
    (y₀ ξ : CoordinateSpace n) {z : CoordinateSpace n} (hz : z ∈ Metric.closedBall 0 χ.rIn) :
    coordPhaseOf chart hchart_target hchart_smooth χ hχ y₀ ξ (chart.symm z) = ⟪ξ, z - y₀⟫ := by
  have hzR : z ∈ Metric.ball (0 : CoordinateSpace n) R :=
    Metric.closedBall_subset_ball (χ.rIn_lt_rOut.trans hχ) hz
  have hx : chart.symm z ∈ chart.source := chart.map_target (by rw [hchart_target]; exact hzR)
  rw [coordPhaseOf, pushChartFun_apply_of_mem _ _ _ _ _ _ _ hx,
    chart.right_inv (by rw [hchart_target]; exact hzR), χ.one_of_mem_closedBall hz, one_mul]

/-- For nonzero covector `ξ ≠ 0`, the differential of `coordPhaseOf` at `y ∈ ball 0 χ.rIn` is
nonzero. -/
theorem mvfderiv_coordPhaseOf_ne_zero {R : ℝ}
    (chart : OpenPartialHomeomorph M (CoordinateSpace n))
    (hchart_target : chart.target = Metric.ball 0 R)
    (hchart_smooth : ContMDiffOn I 𝓘(ℝ, CoordinateSpace n) ∞ chart chart.source)
    (hchart_symm_smooth : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) I ∞ chart.symm (Metric.ball 0 R))
    (χ : ContDiffBump (0 : CoordinateSpace n)) (hχ : χ.rOut < R)
    {y ξ : CoordinateSpace n} (hy : y ∈ Metric.ball 0 χ.rIn) (hξ : ξ ≠ 0) :
    mvfderiv I (coordPhaseOf chart hchart_target hchart_smooth χ hχ y ξ) (chart.symm y) ≠ 0 := by
  intro h0
  set x := chart.symm y
  set g := coordPhaseOf chart hchart_target hchart_smooth χ hχ y ξ
  have hyR : y ∈ Metric.ball (0 : CoordinateSpace n) R :=
    Metric.ball_subset_ball (χ.rIn_lt_rOut.trans hχ).le hy
  have hsymm_mdiff : MDifferentiableAt 𝓘(ℝ, CoordinateSpace n) I chart.symm y :=
    (hchart_symm_smooth.contMDiffAt (Metric.isOpen_ball.mem_nhds hyR)).mdifferentiableAt (by simp)
  have hg_mdiff : MDifferentiableAt I 𝓘(ℝ, ℝ) g x :=
    (g.contMDiff x).mdifferentiableAt (by simp)
  let ξT : TangentSpace 𝓘(ℝ, CoordinateSpace n) y :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm ξ
  let v : TangentSpace I x := mfderiv 𝓘(ℝ, CoordinateSpace n) I chart.symm y ξT
  have hv0 : mvfderiv I g x v = 0 := by rw [h0, zero_apply]
  have hcomp : mvfderiv 𝓘(ℝ, CoordinateSpace n) (g ∘ chart.symm) y ξT = 0 := by
    have hmc := mvfderiv_comp y hg_mdiff hsymm_mdiff
    exact (DFunLike.congr_fun hmc ξT).trans hv0
  have hEv : (g ∘ chart.symm) =ᶠ[𝓝 y] fun z ↦ ⟪ξ, z - y⟫ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    exact coordPhaseOf_apply_symm_of_mem chart hchart_target hchart_smooth χ hχ y ξ
      (Metric.ball_subset_closedBall hz)
  have hfderiv_eq : fderiv ℝ (g ∘ chart.symm) y = innerSL ℝ ξ := by
    rw [hEv.fderiv_eq]
    exact ((innerSL ℝ ξ).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) (E := CoordinateSpace n) y).sub_const y)).fderiv
  rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, hfderiv_eq] at hcomp
  have hfrom : NormedSpace.fromTangentSpace (𝕜 := ℝ) y ξT = ξ :=
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).apply_symm_apply ξ
  change (innerSL ℝ ξ) ((NormedSpace.fromTangentSpace (𝕜 := ℝ) y) ξT) = 0 at hcomp
  rw [hfrom, innerSL_apply_apply] at hcomp
  exact hξ (inner_self_eq_zero.1 hcomp)

/-- Coordinate linear phase function `z ↦ bumpFour z * ⟪ξ, z - y₀⟫` pushed forward to `M`. -/
def coordPhase (A : BallAtlas I M n) (i : Fin A.card) (y₀ ξ : CoordinateSpace n) :
    C^∞⟮I, M; ℝ⟯ :=
  coordPhaseOf (A.chart i) (A.target_eq i) (A.contMDiffOn_chart i) (bumpFour n)
    (by rw [bumpFour_rOut]; norm_num) y₀ ξ

/-- On `Metric.ball 0 (42 / 10)`, `coordPhase A i y₀ ξ` equals the linear phase
`z ↦ ⟪ξ, z - y₀⟫`. -/
theorem coordPhase_apply_symm_of_mem (A : BallAtlas I M n) (i : Fin A.card)
    (y₀ ξ : CoordinateSpace n) {z : CoordinateSpace n} (hz : z ∈ Metric.ball 0 (42 / 10)) :
    coordPhase A i y₀ ξ ((A.chart i).symm z) = ⟪ξ, z - y₀⟫ :=
  coordPhaseOf_apply_symm_of_mem (A.chart i) (A.target_eq i) (A.contMDiffOn_chart i) (bumpFour n)
    (bumpFour_rOut_lt_five' n) y₀ ξ (by rw [bumpFour_rIn]; exact Metric.ball_subset_closedBall hz)

/-- For nonzero covector `ξ ≠ 0`, the differential of `coordPhase A i y ξ` at `y` is nonzero. -/
theorem mvfderiv_coordPhase_ne_zero (A : BallAtlas I M n) (i : Fin A.card)
    {y ξ : CoordinateSpace n} (hy : y ∈ Metric.ball 0 (42 / 10)) (hξ : ξ ≠ 0) :
    mvfderiv I (coordPhase A i y ξ) ((A.chart i).symm y) ≠ 0 :=
  mvfderiv_coordPhaseOf_ne_zero (A.chart i) (A.target_eq i) (A.contMDiffOn_chart i)
    (A.contMDiffOn_symm i) (bumpFour n) (bumpFour_rOut_lt_five' n)
    (by rw [bumpFour_rIn]; exact hy) hξ

/-- Exact identification of `localPrincipalReal` with `bundlePrincipalSymbol` on `ball 0 4.2`. -/
theorem localPrincipalReal_eq_bundlePrincipalSymbol [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW) {d : ℕ}
    (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (i : Fin A.card) {y : CoordinateSpace n} (hy : y ∈ Metric.ball 0 (42 / 10))
    (hx : I.IsInteriorPoint ((A.chart i).symm y)) (ξ : CoordinateSpace n)
    (v : EuclideanSpace ℝ (Fin rV)) :
    localPrincipalReal FrmV FrmW D i y ξ v =
      FrmW.fiberEquiv ((FrmW.triv i
        ⟨(A.chart i).symm y,
          bundlePrincipalSymbol I F V G W D ((A.chart i).symm y) hx
            (mvfderiv I (coordPhase A i y ξ) ((A.chart i).symm y))
            ((FrmV.triv i).symm ((A.chart i).symm y) (FrmV.fiberEquiv.symm v))⟩).2) := by
  set x := (A.chart i).symm y
  set g := coordPhase A i y ξ
  have hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5 := Metric.ball_subset_ball (by norm_num) hy
  have hxs : x ∈ (A.chart i).source := (A.chart i).map_target (by rw [A.target_eq]; exact hy5)
  have hg0 : g x = 0 := by rw [coordPhase_apply_symm_of_mem A i y ξ hy, sub_self, inner_zero_right]
  let u_s : CoordinateSpace n → EuclideanSpace ℝ (Fin rV) := fun z ↦ bumpFour n z • v
  have hu_cd : ContDiff ℝ ∞ u_s := (bumpFour n).contDiff.smul contDiff_const
  have hu_cs : HasCompactSupport u_s := (bumpFour n).hasCompactSupport.smul_right
  have hu_supp : tsupport u_s ⊆ Metric.ball 0 5 :=
    (tsupport_smul_subset_left (f := bumpFour n) (g := fun _ ↦ v)).trans (by
      rw [(bumpFour n).tsupport_eq, bumpFour_rOut]
      exact Metric.closedBall_subset_ball (by norm_num))
  let s : Cₛ^∞⟮I; F, V⟯ := FrmV.sectionOfLocal i u_s hu_cd hu_cs hu_supp
  have hsx : s x = (FrmV.triv i).symm x (FrmV.fiberEquiv.symm v) := by
    rw [FrmV.sectionOfLocal_apply_of_mem i u_s hu_cd hu_cs hu_supp hxs,
      (A.chart i).right_inv (by rw [A.target_eq]; exact hy5)]
    simp [u_s, (bumpFour n).one_of_mem_closedBall
      (by rw [bumpFour_rIn]; exact Metric.ball_subset_closedBall hy)]
  rw [← hsx, bundlePrincipalSymbol_mvfderiv_eq_factorial_inv_smul_pow D hx hg0 s]
  let _ := FrmW.isLinear i
  have hbaseW := FrmW.source_subset_baseSet i hxs
  have hsmul : FrmW.fiberEquiv ((FrmW.triv i ⟨x, ((d ! : ℝ)⁻¹) • D.1 (g ^ d • s) x⟩).2) =
      ((d ! : ℝ)⁻¹) • FrmW.localFun (D.1 (g ^ d • s)) i y := by
    rw [FrmW.localFun_apply_of_mem _ i hy5]
    change FrmW.fiberEquiv ((FrmW.triv i).linearEquivAt ℝ x hbaseW _) = _
    rw [map_smul, map_smul]
    rfl
  rw [hsmul]
  have heq : (fun z ↦ ⟪ξ, z - y⟫ ^ d • v) =ᶠ[𝓝 y] FrmV.localFun (g ^ d • s) i := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
    have hz5 : z ∈ Metric.ball (0 : CoordinateSpace n) 5 :=
      Metric.ball_subset_ball (by norm_num) hz
    rw [FrmV.localFun_smul_fun (g ^ d) s i hz5, FrmV.localFun_sectionOfLocal_self]
    have hgz : (g ^ d) ((A.chart i).symm z) = ⟪ξ, z - y⟫ ^ d := by
      simp [g, coordPhase_apply_symm_of_mem A i y ξ hz]
    rw [hgz]
    simp [u_s, (bumpFour n).one_of_mem_closedBall
      (by rw [bumpFour_rIn]; exact Metric.ball_subset_closedBall hz)]
  have hcd_p : ContDiff ℝ ∞ (fun z : CoordinateSpace n ↦ ⟪ξ, z - y⟫ ^ d • v) :=
    (((innerSL ℝ ξ).contDiff.comp (contDiff_id.sub contDiff_const)).pow d).smul contDiff_const
  rw [localFun_diffOp_apply_eq FrmV FrmW D i (g ^ d • s) hcd_p hy heq, localDiffApplyReal,
    localDiffApplyRealOf]
  have hmat : ∀ α, localMatRealOf FrmV FrmW (bumpFour n) (bumpOuter n)
      (by rw [bumpFour_rOut]; norm_num) (by rw [bumpOuter_rOut]; norm_num) D i α y =
      localMatReal FrmV FrmW D i α y := fun _ ↦ rfl
  simp_rw [hmat]
  have hterm : ∀ k ∈ Finset.range (d + 1), ∀ α ∈ piAntidiag Finset.univ k,
      localMatReal FrmV FrmW D i α y
        (coordinateDeriv (multiIndexWord α) (fun z ↦ ⟪ξ, z - y⟫ ^ d • v) y) =
      if k = d then (d ! : ℝ) • ((∏ a : Fin n, (ξ a) ^ (α a)) •
        localMatReal FrmV FrmW D i α y v) else 0 := fun k hk α hα ↦ by
    rw [Finset.mem_range] at hk
    rw [mem_piAntidiag] at hα
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin rV) :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight v
    have hL : (fun z ↦ ⟪ξ, z - y⟫ ^ d • v) = L ∘ (fun z ↦ ⟪ξ, z - y⟫ ^ d) := by
      funext z; simp [L]
    have hcd_s : ContDiff ℝ ∞ (fun z : CoordinateSpace n ↦ ⟪ξ, z - y⟫ ^ d) :=
      ((innerSL ℝ ξ).contDiff.comp (contDiff_id.sub contDiff_const)).pow d
    rw [hL, L.coordinateDeriv_comp_left (multiIndexWord α) (hcd_s.of_le (by simp)) y,
      coordinateDeriv_inner_sub_pow_self ξ y d α (hα.1 ▸ Nat.lt_succ_iff.1 hk), hα.1]
    split_ifs with hkd
    · simp [L, map_smul, mul_smul]
    · simp [L]
  have hsum : ∑ k ∈ Finset.range (d + 1), ∑ α ∈ piAntidiag Finset.univ k,
        localMatReal FrmV FrmW D i α y
          (coordinateDeriv (multiIndexWord α) (fun z ↦ ⟪ξ, z - y⟫ ^ d • v) y) =
      (d ! : ℝ) • localPrincipalReal FrmV FrmW D i y ξ v := by
    rw [Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun α hα ↦ hterm k hk α hα]
    rw [Finset.sum_eq_single d]
    · simp [localPrincipalReal, Finset.smul_sum]
    · intro k _ hkd; simp [hkd]
    · intro hd; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self d)) hd
  rw [hsum, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)), one_smul]

/-- Under ellipticity, `localPrincipalReal D i y ξ` is invertible on `Metric.ball 0 (42 / 10)`
for all `ξ ≠ 0`. -/
theorem localPrincipalReal_isInvertible [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) {y ξ : CoordinateSpace n}
    (hy : y ∈ Metric.ball 0 (42 / 10)) (hξ : ξ ≠ 0) :
    (localPrincipalReal FrmV FrmW D i y ξ).IsInvertible := by
  set x := (A.chart i).symm y
  have hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5 := Metric.ball_subset_ball (by norm_num) hy
  have hxs : x ∈ (A.chart i).source := (A.chart i).map_target (by rw [A.target_eq]; exact hy5)
  have hx : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint (I := I) (x := x)
  have hbij_sym := (isEllipticDifferentialOperator_iff D).1 hD x hx
    (mvfderiv I (coordPhase A i y ξ) x) (mvfderiv_coordPhase_ne_zero A i hy hξ)
  let _ := FrmV.isLinear i
  let _ := FrmW.isLinear i
  have hbaseV := FrmV.source_subset_baseSet i hxs
  have hbaseW := FrmW.source_subset_baseSet i hxs
  have hfun : ⇑(localPrincipalReal FrmV FrmW D i y ξ) =
      FrmW.fiberEquiv ∘ (FrmW.triv i).linearEquivAt ℝ x hbaseW ∘
        bundlePrincipalSymbol I F V G W D x hx (mvfderiv I (coordPhase A i y ξ) x) ∘
        ((FrmV.triv i).linearEquivAt ℝ x hbaseV).symm ∘ FrmV.fiberEquiv.symm := by
    funext v
    exact localPrincipalReal_eq_bundlePrincipalSymbol FrmV FrmW D i hy hx ξ v
  have hbij : Function.Bijective (localPrincipalReal FrmV FrmW D i y ξ) := by
    rw [hfun]
    exact FrmW.fiberEquiv.bijective.comp <|
      ((FrmW.triv i).linearEquivAt ℝ x hbaseW).bijective.comp <|
        hbij_sym.comp <|
          ((FrmV.triv i).linearEquivAt ℝ x hbaseV).symm.bijective.comp
            FrmV.fiberEquiv.symm.bijective
  let e := LinearEquiv.ofBijective (localPrincipalReal FrmV FrmW D i y ξ).toLinearMap hbij
  exact ⟨{ e with
    continuous_toFun := (localPrincipalReal FrmV FrmW D i y ξ).continuous
    continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }, rfl⟩

/-- Invertibility of the complexified local principal symbol `localPrincipalC` of an elliptic
operator on `Metric.ball 0 (42 / 10)` for `ξ ≠ 0`. -/
theorem localPrincipalC_isInvertible [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} {D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d}
    (hD : IsEllipticDifferentialOperator D) (i : Fin A.card) {y ξ : CoordinateSpace n}
    (hy : y ∈ Metric.ball 0 (42 / 10)) (hξ : ξ ≠ 0) :
    (localPrincipalC FrmV FrmW D i y ξ).IsInvertible :=
  complexifyCLM_isInvertible (localPrincipalReal_isInvertible FrmV FrmW hD i hy hξ)

/-- Multiplicativity of `localPrincipalReal` under composition of differential operators. -/
theorem localPrincipalReal_comp [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    {U : M → Type*} [TopologicalSpace (TotalSpace K U)]
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
    [FiberBundle K U] [VectorBundle ℝ K U] [ContMDiffVectorBundle ∞ K U I] {rU : ℕ}
    [BoundarylessManifold I M]
    (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    (FrmU : BundleFraming A K U rU) {d₁ d₂ : ℕ}
    (P : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; G, W⟯ Cₛ^∞⟮I; K, U⟯ d₁)
    (Q : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d₂)
    (i : Fin A.card) {y : CoordinateSpace n} (hy : y ∈ Metric.ball 0 (42 / 10))
    (ξ : CoordinateSpace n) :
    localPrincipalReal FrmV FrmU ⟨P.1 ∘ₗ Q.1, comp_mem_differentialOperators P.2 Q.2⟩ i y ξ =
      (localPrincipalReal FrmW FrmU P i y ξ).comp (localPrincipalReal FrmV FrmW Q i y ξ) := by
  set x := (A.chart i).symm y
  have hy5 : y ∈ Metric.ball (0 : CoordinateSpace n) 5 := Metric.ball_subset_ball (by norm_num) hy
  have hxs : x ∈ (A.chart i).source := (A.chart i).map_target (by rw [A.target_eq]; exact hy5)
  have hx : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint (I := I) (x := x)
  let _ := FrmW.isLinear i
  have hbaseW := FrmW.source_subset_baseSet i hxs
  ext v
  rw [ContinuousLinearMap.comp_apply,
    localPrincipalReal_eq_bundlePrincipalSymbol FrmV FrmU _ i hy hx ξ v,
    localPrincipalReal_eq_bundlePrincipalSymbol FrmW FrmU P i hy hx ξ,
    localPrincipalReal_eq_bundlePrincipalSymbol FrmV FrmW Q i hy hx ξ v,
    bundlePrincipalSymbol_comp, LinearMap.comp_apply]
  rw [FrmW.fiberEquiv.symm_apply_apply]
  have hsym := ((FrmW.triv i).linearEquivAt ℝ x hbaseW).symm_apply_apply
    (bundlePrincipalSymbol I F V G W Q x hx (mvfderiv I (coordPhase A i y ξ) x)
      ((FrmV.triv i).symm x (FrmV.fiberEquiv.symm v)))
  simp only [Trivialization.linearEquivAt_apply, Trivialization.linearEquivAt_symm_apply] at hsym
  rw [hsym]

/-- Evaluation of the `d`-fold commutator `(smulCommutator (coordPhase A j y₀ ξ))^d D` on
`Metric.ball 0 (42 / 10)` equals `d! • localPrincipalReal D j z ξ`. -/
theorem localFun_smulCommutator_pow_coordPhase [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]
    [ContMDiffVectorBundle ∞ F V I] [ContMDiffVectorBundle ∞ G W I]
    [BoundarylessManifold I M] (FrmV : BundleFraming A F V rV) (FrmW : BundleFraming A G W rW)
    {d : ℕ} (D : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ d)
    (j : Fin A.card) (y₀ ξ : CoordinateSpace n) (s : Cₛ^∞⟮I; F, V⟯)
    {z : CoordinateSpace n} (hz : z ∈ Metric.ball 0 (42 / 10)) :
    FrmW.localFun (((smulCommutator ℝ (coordPhase A j y₀ ξ)) ^ d) D.1 s) j z =
      (d ! : ℝ) • localPrincipalReal FrmV FrmW D j z ξ (FrmV.localFun s j z) := by
  set x := (A.chart j).symm z
  have hz5 : z ∈ Metric.ball (0 : CoordinateSpace n) 5 := Metric.ball_subset_ball (by norm_num) hz
  have hxs : x ∈ (A.chart j).source := (A.chart j).map_target (by rw [A.target_eq]; exact hz5)
  have hx : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint (I := I) (x := x)
  set g := coordPhase A j y₀ ξ
  set gz : C^∞⟮I, M; ℝ⟯ := g - algebraMap ℝ C^∞⟮I, M; ℝ⟯ (g x)
  have hcomm_eq :
      smulCommutator (R := ℝ) (M := Cₛ^∞⟮I; F, V⟯) (N := Cₛ^∞⟮I; G, W⟯) g =
        smulCommutator (R := ℝ) (M := Cₛ^∞⟮I; F, V⟯) (N := Cₛ^∞⟮I; G, W⟯) gz := by
    ext L u p
    simp only [smulCommutator_apply_apply, gz, sub_smul, map_sub,
      algebraMap_smul, map_smul, sub_sub_sub_cancel_right]
  have hgz0 : gz x = 0 := by simp [gz]
  have hgz_ev : gz =ᶠ[𝓝 x] coordPhase A j z ξ := by
    have hcont := (A.chart j).continuousAt hxs
    have hchart_z : A.chart j x = z := (A.chart j).right_inv (by rw [A.target_eq]; exact hz5)
    filter_upwards [(A.chart j).open_source.mem_nhds hxs,
      hcont.eventually (hchart_z.symm ▸ Metric.isOpen_ball.mem_nhds hz)] with x' hx's hx'b
    have hgx' : g x' = ⟪ξ, A.chart j x' - y₀⟫ := by
      simpa [(A.chart j).left_inv hx's] using coordPhase_apply_symm_of_mem A j y₀ ξ hx'b
    have hgx : g x = ⟪ξ, z - y₀⟫ := coordPhase_apply_symm_of_mem A j y₀ ξ hz
    have hgzx' : coordPhase A j z ξ x' = ⟪ξ, A.chart j x' - z⟫ := by
      simpa [(A.chart j).left_inv hx's] using coordPhase_apply_symm_of_mem A j z ξ hx'b
    change g x' - g x = coordPhase A j z ξ x'
    rw [hgx', hgx, hgzx', ← inner_sub_right]
    congr 1; abel
  have hmvf_eq : mvfderiv I gz x = mvfderiv I (coordPhase A j z ξ) x :=
    Filter.EventuallyEq.mvfderiv_eq hgz_ev
  have hval := smulCommutator_pow_apply_of_eval_zero D.1 hgz0 d s
  have hsym := bundlePrincipalSymbol_mvfderiv_eq_factorial_inv_smul_pow D hx hgz0 s
  rw [hmvf_eq] at hsym
  have hDpow : (((smulCommutator ℝ g) ^ d) D.1 s) x =
      (d ! : ℝ) • bundlePrincipalSymbol I F V G W D x hx
        (mvfderiv I (coordPhase A j z ξ) x) (s x) := by
    rw [hcomm_eq, hval, hsym, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)), one_smul]
  let _ := FrmV.isLinear j
  let _ := FrmW.isLinear j
  have hbaseV := FrmV.source_subset_baseSet j hxs
  have hbaseW := FrmW.source_subset_baseSet j hxs
  rw [FrmW.localFun_apply_of_mem _ j hz5, hDpow]
  have hs_back : (FrmV.triv j).symm x (FrmV.fiberEquiv.symm (FrmV.localFun s j z)) = s x := by
    rw [FrmV.localFun_apply_of_mem s j hz5, FrmV.fiberEquiv.symm_apply_apply]
    have htr := ((FrmV.triv j).linearEquivAt ℝ x hbaseV).symm_apply_apply (s x)
    simpa only [Trivialization.linearEquivAt_apply, Trivialization.linearEquivAt_symm_apply]
      using htr
  rw [localPrincipalReal_eq_bundlePrincipalSymbol FrmV FrmW D j hz hx ξ, hs_back]
  change FrmW.fiberEquiv ((FrmW.triv j).linearEquivAt ℝ x hbaseW _) = _
  rw [map_smul, map_smul]
  rfl

end LocalPrincipal

end PaperLib.Geometry.IndexTheory
