module

public import PaperLib.Analysis.MicrolocalRadialPropagation.BCoordField

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PaperLib.Analysis.MicrolocalRadialPropagation.CoordDiffOp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Bounded Sobolev Extensions of $\mathrm{b}$-Differential Operators

Proves that every smooth $\mathrm{b}$-vector field and every operator $A \in \Psi_{\mathrm{b}}^m(X)$
extends uniquely to a bounded linear operator
$$H_{\mathrm{b}}^{s, \ell}(X) \longrightarrow H_{\mathrm{b}}^{s - m, \ell}(X).$$

## Main declarations

- `Microlocal.bSobolevChartProj`, `Microlocal.bSobolevFromComponents`,
  `Microlocal.collarLocWeight`.
- `Microlocal.exists_realBVectorField_CLM`, `Microlocal.exists_bVectorField_CLM`,
  `Microlocal.exists_bDiffOp_CLM`.
- `Microlocal.bDiffOpExtendConst`, `Microlocal.bOpExtend`,
  `Microlocal.bOpExtend_embedDotSmooth`.

## Source correspondence

- `sec:mrp_manifold_pillars`, `thm:mrp_melrose_manifold_b_calculus`: fields `opExtend` and
  `opExtend_embedDotSmooth` of `ManifoldBCalculus`.
-/

@[expose] public section

open scoped ContDiff InnerProductSpace Manifold Topology SchwartzMap LineDeriv BesselPotentialSpace
open Bundle MeasureTheory Set Filter

noncomputable section

open PaperLib.Microlocal

namespace Microlocal

universe u
/-! ### Section 2: Bounded Extensions of Smooth $\mathrm{b}$-Vector Fields -/

section VectorFieldExtend

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
  [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]

/-- Coordinate projection from `ConstBSobolevSpace hρ atlas r ℓ` to chart `idx`. -/
def bSobolevChartProj (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (r ℓ : ℝ) (idx : BChartIdx atlas) :
    ConstBSobolevSpace hρ atlas r ℓ →L[ℂ] H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ) :=
  (PiLp.proj 2 (fun _ : BChartIdx atlas ↦ H^{r}(TauCeti.CoordinateSpace (n + 1), ℂ)) idx) ∘L
    (bSobolevSubmodule hρ atlas r ℓ).subtypeL ∘L
    (uliftHilbertEquiv.{u} _).toContinuousLinearEquiv.toContinuousLinearMap

omit [T2Space X] in
lemma bSobolevChartProj_embedDotSmooth_inl (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) (a : Fin atlas.intCount)
    (u : vanishingToInfiniteOrder ρ) :
    bSobolevChartProj hρ atlas r ℓ (.inl a) (embedDotSmoothConst hρ atlas r ℓ u) =
      SchwartzMap.toBesselPotentialSpaceCLM r 2 (bIntLocSchwartz hρ atlas a u) := by
  change SchwartzMap.toBesselPotentialSpaceCLM r 2
      (bChartLocSchwartz hρ atlas ℓ (Sum.inl a) u) = _
  rw [bChartLocSchwartz_inl]

omit [T2Space X] in
lemma bSobolevChartProj_embedDotSmooth_inr (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) (i : Fin atlas.bdryCov.count)
    (u : vanishingToInfiniteOrder ρ) :
    bSobolevChartProj hρ atlas r ℓ (.inr i) (embedDotSmoothConst hρ atlas r ℓ u) =
      SchwartzMap.toBesselPotentialSpaceCLM r 2 (bCollarLocSchwartz hρ atlas i ℓ u) := by
  change SchwartzMap.toBesselPotentialSpaceCLM r 2
      (bChartLocSchwartz hρ atlas ℓ (Sum.inr i) u) = _
  rw [bChartLocSchwartz_inr]

/-- Assemble a bounded operator between constant-order weighted $\mathrm{b}$-Sobolev spaces from
chart-component operators agreeing with `L` on `embedDotSmoothConst`. -/
def bSobolevFromComponents (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {r₁ r₂ ℓ : ℝ}
    (L : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)
    (TInt : Fin atlas.intCount →
      ConstBSobolevSpace hρ atlas r₁ ℓ →L[ℂ] H^{r₂}(TauCeti.CoordinateSpace (n + 1), ℂ))
    (TCol : Fin atlas.bdryCov.count →
      ConstBSobolevSpace hρ atlas r₁ ℓ →L[ℂ] H^{r₂}(TauCeti.CoordinateSpace (n + 1), ℂ))
    (hInt : ∀ a u, TInt a (embedDotSmoothConst hρ atlas r₁ ℓ u) =
      SchwartzMap.toBesselPotentialSpaceCLM r₂ 2 (bIntLocSchwartz hρ atlas a (L u)))
    (hCol : ∀ i u, TCol i (embedDotSmoothConst hρ atlas r₁ ℓ u) =
      SchwartzMap.toBesselPotentialSpaceCLM r₂ 2 (bCollarLocSchwartz hρ atlas i ℓ (L u))) :
    ConstBSobolevSpace hρ atlas r₁ ℓ →L[ℂ] ConstBSobolevSpace hρ atlas r₂ ℓ :=
  let TAmb : ConstBSobolevSpace hρ atlas r₁ ℓ →L[ℂ] BAmbient atlas r₂ :=
    (∑ a : Fin atlas.intCount,
      piLpSingleCLM (fun _ : BChartIdx atlas ↦ H^{r₂}(TauCeti.CoordinateSpace (n + 1), ℂ))
        (Sum.inl a) ∘L TInt a) +
    (∑ i : Fin atlas.bdryCov.count,
      piLpSingleCLM (fun _ : BChartIdx atlas ↦ H^{r₂}(TauCeti.CoordinateSpace (n + 1), ℂ))
        (Sum.inr i) ∘L TCol i)
  have hTAmb : ∀ u : vanishingToInfiniteOrder ρ,
      TAmb (embedDotSmoothConst hρ atlas r₁ ℓ u) = bLocAmbient hρ atlas r₂ ℓ (L u) := by
    intro u
    refine PiLp.ext fun idx ↦ ?_
    change TAmb (embedDotSmoothConst hρ atlas r₁ ℓ u) idx =
      (embedDotSmoothConst hρ atlas r₂ ℓ (L u)).val.1 idx
    rw [embedDotSmoothConst_val_apply]
    simp only [TAmb, add_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      PiLp.add_apply, WithLp.ofLp_sum]
    cases idx with
    | inl a =>
      simp [piLpSingleCLM_apply, hInt, bChartLocSchwartz_inl]
    | inr i =>
      simp [piLpSingleCLM_apply, hCol, bChartLocSchwartz_inr]
  (uliftHilbertEquiv.{u} _).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (TAmb.codRestrict (bSobolevSubmodule hρ atlas r₂ ℓ) fun v ↦ by
      have hcl :
          TAmb '' (range (embedDotSmoothConst hρ atlas r₁ ℓ)) ⊆
            (bSobolevSubmodule hρ atlas r₂ ℓ : Set (BAmbient atlas r₂)) := by
        rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
        rw [hTAmb u]
        exact subset_closure ⟨L u, rfl⟩
      have hmem : v ∈ closure (range (embedDotSmoothConst hρ atlas r₁ ℓ)) :=
        (denseRange_embedDotSmoothConst hρ atlas r₁ ℓ) v
      exact closure_minimal hcl
        (Submodule.isClosed_topologicalClosure (LinearMap.range (bLocAmbient hρ atlas r₂ ℓ)))
        (image_closure_subset_closure_image TAmb.continuous ⟨v, hmem, rfl⟩))

omit [T2Space X] in
lemma bSobolevFromComponents_embedDotSmooth (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {r₁ r₂ ℓ : ℝ}
    (L : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ)
    (TInt : Fin atlas.intCount →
      ConstBSobolevSpace hρ atlas r₁ ℓ →L[ℂ] H^{r₂}(TauCeti.CoordinateSpace (n + 1), ℂ))
    (TCol : Fin atlas.bdryCov.count →
      ConstBSobolevSpace hρ atlas r₁ ℓ →L[ℂ] H^{r₂}(TauCeti.CoordinateSpace (n + 1), ℂ))
    (hInt : ∀ a u, TInt a (embedDotSmoothConst hρ atlas r₁ ℓ u) =
      SchwartzMap.toBesselPotentialSpaceCLM r₂ 2 (bIntLocSchwartz hρ atlas a (L u)))
    (hCol : ∀ i u, TCol i (embedDotSmoothConst hρ atlas r₁ ℓ u) =
      SchwartzMap.toBesselPotentialSpaceCLM r₂ 2 (bCollarLocSchwartz hρ atlas i ℓ (L u)))
    (u : vanishingToInfiniteOrder ρ) :
    bSobolevFromComponents hρ atlas L TInt TCol hInt hCol
        (embedDotSmoothConst hρ atlas r₁ ℓ u) =
      embedDotSmoothConst hρ atlas r₂ ℓ (L u) := by
  apply ULiftHilbert.ext
  apply Subtype.ext
  refine PiLp.ext fun idx ↦ ?_
  change ((∑ a : Fin atlas.intCount,
    piLpSingleCLM (fun _ : BChartIdx atlas ↦ H^{r₂}(TauCeti.CoordinateSpace (n + 1), ℂ))
      (Sum.inl a) ∘L TInt a) +
    (∑ i : Fin atlas.bdryCov.count,
      piLpSingleCLM (fun _ : BChartIdx atlas ↦ H^{r₂}(TauCeti.CoordinateSpace (n + 1), ℂ))
        (Sum.inr i) ∘L TCol i)) (embedDotSmoothConst hρ atlas r₁ ℓ u) idx =
    (embedDotSmoothConst hρ atlas r₂ ℓ (L u)).val.1 idx
  rw [embedDotSmoothConst_val_apply]
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    PiLp.add_apply, WithLp.ofLp_sum]
  cases idx with
  | inl a =>
    simp [piLpSingleCLM_apply, hInt, bChartLocSchwartz_inl]
  | inr i =>
    simp [piLpSingleCLM_apply, hCol, bChartLocSchwartz_inr]

/-- Smooth collar localization weight on `ℝ × CoordinateSpace n` (without the exponential
weight factor `exp (-ℓ * x)`). -/
def collarLocWeight {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    (q : ℝ × TauCeti.CoordinateSpace n) : ℂ :=
  let _ := Classical.propDecidable
    (q.2 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target)
  if q.2 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target then
    ((radCutVal0 c q.1 *
      atlas.bdryCov.cutoff i
        ((chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).symm q.2) *
      √(closedChartDensity atlas.bdryCov i q.2) : ℝ) : ℂ)
  else 0

omit [T2Space X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
lemma collarLocWeight_eq_zero_of_tail_notMem {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) {q : ℝ × TauCeti.CoordinateSpace n}
    (hq : q.2 ∉ closedChartCompact atlas.bdryCov i) :
    collarLocWeight atlas i q = 0 := by
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  by_cases ht : q.2 ∈ ei.target
  · have hy : ei.symm q.2 ∉ tsupport (atlas.bdryCov.cutoff i : ↥((𝓡∂ (n + 1)).boundary X) → ℝ) :=
      fun hm ↦ hq ⟨_, hm, ei.right_inv ht⟩
    simp [collarLocWeight, ei, ht, image_eq_zero_of_notMem_tsupport hy]
  · simp [collarLocWeight, ei, ht]

omit [T2Space X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
lemma collarLocWeight_eq_zero_of_rad_ge {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) {q : ℝ × TauCeti.CoordinateSpace n} (hq : c.eps / 5 ≤ q.1) :
    collarLocWeight atlas i q = 0 := by
  by_cases ht : q.2 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)).target
  · simp [collarLocWeight, ht, radCutVal0_eq_zero_of_le c hq]
  · simp [collarLocWeight, ht]

omit [T2Space X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
lemma contDiff_collarLocWeight (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count) :
    ContDiff ℝ ∞ (collarLocWeight atlas i) := by
  have _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  have hsymm_md : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm ei.target := by
    simpa [extChartAt, ei] using
      contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (atlas.bdryCov.center i)
  have hcut_cd : ContDiffOn ℝ ∞ (fun z ↦ atlas.bdryCov.cutoff i (ei.symm z)) ei.target :=
    contMDiffOn_iff_contDiffOn.mp ((atlas.bdryCov.cutoff i).contMDiff.comp_contMDiffOn hsymm_md)
  have hdens_cd : ContDiffOn ℝ ∞ (fun z ↦ √(closedChartDensity atlas.bdryCov i z)) ei.target :=
    contDiffOn_sqrt_closedChartDensity atlas.bdryCov i
  have hon : ContDiffOn ℝ ∞ (collarLocWeight atlas i) (univ ×ˢ ei.target) := by
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × TauCeti.CoordinateSpace n ↦
        ((radCutVal0 c q.1 * atlas.bdryCov.cutoff i (ei.symm q.2) *
          √(closedChartDensity atlas.bdryCov i q.2) : ℝ) : ℂ)) (univ ×ˢ ei.target) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((((contDiff_radCutVal0 c).comp contDiff_fst).contDiffOn.mul
          (hcut_cd.comp contDiff_snd.contDiffOn (fun (p : ℝ × TauCeti.CoordinateSpace n)
            (hp : p ∈ univ ×ˢ ei.target) ↦ hp.2))).mul
          (hdens_cd.comp contDiff_snd.contDiffOn (fun (p : ℝ × TauCeti.CoordinateSpace n)
            (hp : p ∈ univ ×ˢ ei.target) ↦ hp.2)))
    exact h1.congr fun q hq ↦ by simp [collarLocWeight, ei, hq.2]
  refine contDiff_iff_contDiffAt.mpr fun q ↦ ?_
  by_cases hqt : q.2 ∈ ei.target
  · exact hon.contDiffAt ((isOpen_univ.prod ei.open_target).mem_nhds ⟨trivial, hqt⟩)
  · have hopen : IsOpen (univ ×ˢ (closedChartCompact atlas.bdryCov i)ᶜ :
        Set (ℝ × TauCeti.CoordinateSpace n)) :=
      isOpen_univ.prod (isCompact_closedChartCompact atlas.bdryCov i).isClosed.isOpen_compl
    have hmem : q ∈ (univ ×ˢ (closedChartCompact atlas.bdryCov i)ᶜ :
        Set (ℝ × TauCeti.CoordinateSpace n)) :=
      ⟨trivial, fun hm ↦ hqt (closedChartCompact_subset_target atlas.bdryCov i hm)⟩
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact collarLocWeight_eq_zero_of_tail_notMem atlas i hp.2

omit [T2Space X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
lemma fderiv_collarLocWeight_eq_zero_of_tail_notMem (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    {q : ℝ × TauCeti.CoordinateSpace n}
    (hq : q.2 ∉ closedChartCompact atlas.bdryCov i) :
    fderiv ℝ (collarLocWeight atlas i) q = 0 := by
  have _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
  have hopen : IsOpen (univ ×ˢ (closedChartCompact atlas.bdryCov i)ᶜ :
      Set (ℝ × TauCeti.CoordinateSpace n)) :=
    isOpen_univ.prod (isCompact_closedChartCompact atlas.bdryCov i).isClosed.isOpen_compl
  have hev : collarLocWeight atlas i =ᶠ[𝓝 q] 0 := by
    filter_upwards [hopen.mem_nhds ⟨trivial, hq⟩] with p hp
    exact collarLocWeight_eq_zero_of_tail_notMem atlas i hp.2
  simp [hev.fderiv_eq]

omit [T2Space X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)] in
lemma fderiv_collarLocWeight_eq_zero_of_rad_ge (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count) {q : ℝ × TauCeti.CoordinateSpace n}
    (hq : c.eps / 5 ≤ q.1) :
    fderiv ℝ (collarLocWeight atlas i) q = 0 := by
  have hcont : Continuous (fun p : ℝ × TauCeti.CoordinateSpace n ↦
      fderiv ℝ (collarLocWeight atlas i) p) :=
    (contDiff_collarLocWeight hρ atlas i).continuous_fderiv (by simp)
  let seq : ℕ → ℝ × TauCeti.CoordinateSpace n := fun m ↦ (q.1 + ((m : ℝ) + 1)⁻¹, q.2)
  have hseq_t : Tendsto seq atTop (𝓝 q) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using (tendsto_const_nhds.add hinv).prodMk_nhds (tendsto_const_nhds (x := q.2))
  have hfd_zero : ∀ m : ℕ, fderiv ℝ (collarLocWeight atlas i) (seq m) = 0 := fun m ↦ by
    have hgt : c.eps / 5 < (seq m).1 := by
      have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      dsimp only [seq]; linarith
    have hopen : IsOpen {p : ℝ × TauCeti.CoordinateSpace n | c.eps / 5 < p.1} :=
      isOpen_lt continuous_const continuous_fst
    have hev : collarLocWeight atlas i =ᶠ[𝓝 (seq m)] 0 := by
      filter_upwards [hopen.mem_nhds hgt] with p hp
      exact collarLocWeight_eq_zero_of_rad_ge atlas i hp.le
    simp [hev.fderiv_eq]
  have hlim1 : Tendsto (fun m ↦ fderiv ℝ (collarLocWeight atlas i) (seq m)) atTop
      (𝓝 (fderiv ℝ (collarLocWeight atlas i) q)) :=
    (hcont.tendsto q).comp hseq_t
  have hlim2 : Tendsto (fun m ↦ fderiv ℝ (collarLocWeight atlas i) (seq m)) atTop (𝓝 0) := by
    simp_rw [hfd_zero]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim1 hlim2

omit [T2Space X] [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
lemma bCollarLocFun_eq_mul_collarLocWeight {c : RhoCollar ρ} (atlas : BChartAtlas c)
    (i : Fin atlas.bdryCov.count) (ℓ : ℝ) (u : vanishingToInfiniteOrder ρ)
    {p : TauCeti.CoordinateSpace (n + 1)} (hp : p ∈ collarLogOpen c atlas i) :
    bCollarLocFun atlas i ℓ u p =
      ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * collarLocWeight atlas i (Real.exp (p 0), tailCoord p) *
        u.1 (collarRawParam atlas i p) := by
  rw [bCollarLocFun_apply_of_mem atlas i ℓ u hp]
  simp only [collarLocWeight, hp.2, ↓reduceIte, Complex.ofReal_mul]
  ring

/-- Helper: every real $\mathrm{b}$-vector field extends boundedly from
$H_{\mathrm{b}}^{r, \ell}(X)$ to $H_{\mathrm{b}}^{r - 1, \ell}(X)$. -/
theorem exists_realBVectorField_CLM (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ)
    (δ : Derivation ℝ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯ C^∞⟮𝓡∂ (n + 1), X; ℝ⟯)
    (hδ : IsRealBVectorField ρ δ)
    (hV : IsBVectorField ρ (Derivation.complexify δ)) :
    ∃ T : ConstBSobolevSpace hρ atlas r ℓ →L[ℂ] ConstBSobolevSpace hρ atlas (r - 1) ℓ,
      ∀ u : vanishingToInfiniteOrder ρ,
        T (embedDotSmoothConst hρ atlas r ℓ u) =
          embedDotSmoothConst hρ atlas (r - 1) ℓ
            (bVectorFieldOnVanishing ρ (Derivation.complexify δ) hV u) := by
  have _ : CompactSpace ↥((𝓡∂ (n + 1)).boundary X) := compactSpace_boundary hρ
  let L : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ :=
    bVectorFieldOnVanishing ρ (Derivation.complexify δ) hV
  have hint : ∀ a : Fin atlas.intCount,
      ∃ T : ConstBSobolevSpace hρ atlas r ℓ →L[ℂ]
          H^{r - 1}(TauCeti.CoordinateSpace (n + 1), ℂ),
        ∀ u : vanishingToInfiniteOrder ρ,
          T (embedDotSmoothConst hρ atlas r ℓ u) =
            SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 (bIntLocSchwartz hρ atlas a (L u)) :=
    fun a ↦ by
      let ea := extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)
      let U := intChartOpen ρ (atlas.intCenter a)
      let K := intChartCompact atlas a
      have hU : IsOpen U := isOpen_intChartOpen hρ (atlas.intCenter a)
      have hK_comp : IsCompact K := isCompact_intChartCompact atlas a
      have hK_U : K ⊆ U := intChartCompact_subset_open atlas a
      obtain ⟨χ, hχ_cs, hχ_U, hχ_1, -⟩ := exists_schwartz_cutoff_between hK_comp hU hK_U
      let W : TauCeti.CoordinateSpace (n + 1) → ℂ := fun z ↦
        ((intWeight atlas a (ea.symm z) * √(intBDensity atlas a z) : ℝ) : ℂ)
      have hW_cd : ContDiffOn ℝ ∞ W U :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn
          ((contMDiffOn_iff_contDiffOn.mp ((intWeight atlas a).contMDiff.comp_contMDiffOn
              (contMDiffOn_extChartAt_symm_intChartOpen (atlas.intCenter a)))).mul
            (contDiffOn_sqrt_intBDensity atlas a))
      have hW_zero : ∀ z ∈ U, z ∉ K → W z = 0 := fun z hz hnz ↦ by
        have hx : ea.symm z ∉ tsupport (intWeight atlas a : X → ℝ) := fun hm ↦
          hnz ⟨_, hm, ea.right_inv (intChartOpen_subset_target _ hz)⟩
        simp only [W, image_eq_zero_of_notMem_tsupport hx, zero_mul, Complex.ofReal_zero]
      have hv_cd : ContDiffOn ℝ ∞ (intCoordVF (atlas.intCenter a) δ) U :=
        contDiffOn_intCoordVF (atlas.intCenter a) δ
      have hfdW_cd : ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ W z) U :=
        (hW_cd.fderivWithin hU.uniqueDiffOn (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).congr
          fun z hz ↦ (fderivWithin_of_isOpen hU hz).symm
      let α : TauCeti.CoordinateSpace (n + 1) → ℂ :=
        U.indicator fun z ↦ -(fderiv ℝ W z (intCoordVF (atlas.intCenter a) δ z))
      have hα_cd : ContDiffOn ℝ ∞ α U :=
        (hfdW_cd.clm_apply hv_cd).neg.congr fun z hz ↦ Set.indicator_of_mem hz _
      have hα_zero : ∀ z ∉ K, α z = 0 := fun z hnz ↦ by
        by_cases hzU : z ∈ U
        · have hopen : IsOpen (U ∩ Kᶜ) := hU.inter hK_comp.isClosed.isOpen_compl
          have hev : W =ᶠ[𝓝 z] 0 := by
            filter_upwards [hopen.mem_nhds ⟨hzU, hnz⟩] with y hy
            exact hW_zero y hy.1 hy.2
          simp [α, Set.indicator_of_mem hzU, hev.fderiv_eq]
        · exact Set.indicator_of_notMem hzU _
      obtain ⟨T_rem, hT_rem⟩ := exists_compactIntPullback_CLM hρ atlas (r - 1) ℓ a
        hK_comp hK_U hα_cd hα_zero
      let coeffFun : Fin (n + 1) → TauCeti.CoordinateSpace (n + 1) → ℂ := fun k z ↦
        U.indicator (fun y ↦ ((χ y * intCoordVF (atlas.intCenter a) δ y k : ℝ) : ℂ)) z
      have hcoeff_cs : ∀ k, HasCompactSupport (coeffFun k) := fun k ↦
        HasCompactSupport.intro hχ_cs fun z hnz ↦ by
          by_cases hzU : z ∈ U
          · simp [coeffFun, Set.indicator_of_mem hzU, image_eq_zero_of_notMem_tsupport hnz]
          · exact Set.indicator_of_notMem hzU _
      have hcoeff_cd : ∀ k, ContDiff ℝ ∞ (coeffFun k) := fun k ↦ by
        have hon : ContDiffOn ℝ ∞ (coeffFun k) U :=
          (Complex.ofRealCLM.contDiff.comp_contDiffOn
            (χ.smooth'.contDiffOn.mul
              ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn hv_cd))).congr
            fun z hz ↦ Set.indicator_of_mem hz _
        refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
        by_cases hzU : z ∈ U
        · exact hon.contDiffAt (hU.mem_nhds hzU)
        · have hopen : IsOpen (tsupport (χ : TauCeti.CoordinateSpace (n + 1) → ℝ))ᶜ :=
            (isClosed_tsupport _).isOpen_compl
          have hnz : z ∉ tsupport (χ : TauCeti.CoordinateSpace (n + 1) → ℝ) := fun hm ↦
            hzU (hχ_U hm)
          refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
          filter_upwards [hopen.mem_nhds hnz] with y hy
          by_cases hyU : y ∈ U
          · simp [coeffFun, Set.indicator_of_mem hyU, image_eq_zero_of_notMem_tsupport hy]
          · exact Set.indicator_of_notMem hyU _
      let coeffSch : Fin (n + 1) → 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := fun k ↦
        (hcoeff_cs k).toSchwartzMap (hcoeff_cd k)
      let T_main : ConstBSobolevSpace hρ atlas r ℓ →L[ℂ]
          H^{r - 1}(TauCeti.CoordinateSpace (n + 1), ℂ) :=
        ∑ k : Fin (n + 1),
          (BesselPotentialSpace.smulLeftCLM (r - 1) (coeffSch k) ∘L
            coordDerivSobolev r k) ∘L bSobolevChartProj hρ atlas r ℓ (.inl a)
      refine ⟨T_main + T_rem ∘L bSobolevInclConst hρ atlas (by linarith : r - 1 ≤ r) le_rfl,
        fun u ↦ ?_⟩
      let F : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := bIntLocSchwartz hρ atlas a u
      let G_remFun : TauCeti.CoordinateSpace (n + 1) → ℂ :=
        U.indicator fun z ↦ α z * u.1 (ea.symm z)
      have hG_rem_cs : HasCompactSupport G_remFun :=
        HasCompactSupport.intro hK_comp fun z hnz ↦ by
          by_cases hzU : z ∈ U
          · simp [G_remFun, Set.indicator_of_mem hzU, hα_zero z hnz]
          · exact Set.indicator_of_notMem hzU _
      have hG_rem_cd : ContDiff ℝ ∞ G_remFun := by
        have hu_cd : ContDiffOn ℝ ∞ (fun z ↦ u.1 (ea.symm z)) U :=
          contMDiffOn_iff_contDiffOn.mp
            (u.1.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm_intChartOpen _))
        have hon : ContDiffOn ℝ ∞ G_remFun U :=
          (hα_cd.mul hu_cd).congr fun z hz ↦ Set.indicator_of_mem hz _
        refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
        by_cases hzU : z ∈ U
        · exact hon.contDiffAt (hU.mem_nhds hzU)
        · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
          filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds fun hm ↦ hzU (hK_U hm)] with y hy
          by_cases hyU : y ∈ U
          · simp [G_remFun, Set.indicator_of_mem hyU, hα_zero y hy]
          · exact Set.indicator_of_notMem hyU _
      let G_rem : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) :=
        hG_rem_cs.toSchwartzMap hG_rem_cd
      have hG_rem_eq : ∀ z, U.indicator (fun y ↦ α y * u.1 (ea.symm y)) z = G_rem z := fun z ↦
        (HasCompactSupport.toSchwartzMap_toFun hG_rem_cs hG_rem_cd z).symm
      have hT_rem_u :
          (T_rem ∘L bSobolevInclConst hρ atlas (by linarith : r - 1 ≤ r) le_rfl)
              (embedDotSmoothConst hρ atlas r ℓ u) =
            SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 G_rem := by
        rw [ContinuousLinearMap.comp_apply, bSobolevInclConst_embedDotSmooth,
          hT_rem u G_rem hG_rem_eq]
      have hT_main_u : T_main (embedDotSmoothConst hρ atlas r ℓ u) =
          SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2
            (∑ k : Fin (n + 1),
              SchwartzMap.smulLeftCLM ℂ (coeffSch k : TauCeti.CoordinateSpace (n + 1) → ℂ)
                (∂_{EuclideanSpace.single k (1 : ℝ)} F)) := by
        rw [map_sum]
        dsimp only [T_main]
        rw [FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          bSobolevChartProj_embedDotSmooth_inl, coordDerivSobolev_toBessel,
          ← smulBoundedCLM_eq_smulLeftCLM]
        exact smulBoundedCLM_toBessel (r - 1)
          (g := (coeffSch k : TauCeti.CoordinateSpace (n + 1) → ℂ))
          (coeffSch k).smooth' (bounded_derivs_schwartz (coeffSch k)).2 _
      rw [add_apply, hT_main_u, hT_rem_u, ← map_add]
      congr 1
      ext z
      simp only [add_apply, sum_apply, bIntLocSchwartz_apply]
      have hsum_eval : (∑ k : Fin (n + 1),
            SchwartzMap.smulLeftCLM ℂ (coeffSch k : TauCeti.CoordinateSpace (n + 1) → ℂ)
              (∂_{EuclideanSpace.single k (1 : ℝ)} F) z) =
          ∑ k : Fin (n + 1), coeffFun k z *
            ((∂_{EuclideanSpace.single k (1 : ℝ)} F :
              𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) z) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [SchwartzMap.smulLeftCLM_apply_apply (coeffSch k).hasTemperateGrowth, smul_eq_mul,
          HasCompactSupport.toSchwartzMap_toFun]
      rw [hsum_eval, ← hG_rem_eq z]
      by_cases hzK : z ∈ K
      · have hzU : z ∈ U := hK_U hzK
        have hχz : χ z = 1 := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hχ_1 z hzK)
        rw [bIntLocFun_apply_of_mem atlas a (L u) hzU]
        simp only [coeffFun, α, Set.indicator_of_mem hzU, hχz, one_mul]
        have hsum_fd : ∑ k : Fin (n + 1),
            ((intCoordVF (atlas.intCenter a) δ z k : ℝ) : ℂ) *
              ((∂_{EuclideanSpace.single k (1 : ℝ)} F :
                𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) z) =
            fderiv ℝ F z (intCoordVF (atlas.intCenter a) δ z) := by
          have hbasis : intCoordVF (atlas.intCenter a) δ z =
              ∑ k : Fin (n + 1), (intCoordVF (atlas.intCenter a) δ z k) •
                EuclideanSpace.single k (1 : ℝ) := by
            ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
          conv_rhs => rw [hbasis, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, Complex.real_smul, SchwartzMap.lineDerivOp_apply_eq_fderiv]
        rw [hsum_fd]
        have hevF : (F : TauCeti.CoordinateSpace (n + 1) → ℂ) =ᶠ[𝓝 z]
            fun y ↦ W y * u.1 (ea.symm y) := by
          filter_upwards [hU.mem_nhds hzU] with y hy
          rw [bIntLocSchwartz_apply, bIntLocFun_apply_of_mem atlas a u hy]
        have hW_d : DifferentiableAt ℝ W z :=
          (hW_cd.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
        have hu_d : DifferentiableAt ℝ (fun y ↦ u.1 (ea.symm y)) z :=
          ((contMDiffOn_iff_contDiffOn.mp (u.1.contMDiff.comp_contMDiffOn
            (contMDiffOn_extChartAt_symm_intChartOpen _))).contDiffAt
              (hU.mem_nhds hzU)).differentiableAt (by simp)
        have hprod := hW_d.hasFDerivAt.fun_mul hu_d.hasFDerivAt
        have hfu : fderiv ℝ (fun y ↦ u.1 (ea.symm y)) z (intCoordVF (atlas.intCenter a) δ z) =
            (L u).1 (ea.symm z) :=
          fderiv_comp_extChartAt_symm_intCoordVF hρ (atlas.intCenter a) δ u.1 hzU
        rw [hevF.fderiv_eq, hprod.fderiv]
        simp only [add_apply, smul_apply, smul_eq_mul, hfu]
        change (W z * (L u).1 (ea.symm z) + u.1 (ea.symm z) *
            fderiv ℝ W z (intCoordVF (atlas.intCenter a) δ z)) +
            -(fderiv ℝ W z (intCoordVF (atlas.intCenter a) δ z)) * u.1 (ea.symm z) =
          W z * (L u).1 (ea.symm z)
        ring
      · have hF_ev : (F : TauCeti.CoordinateSpace (n + 1) → ℂ) =ᶠ[𝓝 z] 0 := by
          filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hzK] with y hy
          rw [bIntLocSchwartz_apply]
          exact bIntLocFun_eq_zero_of_notMem atlas a u hy
        have hderiv_zero : ∀ k,
            ((∂_{EuclideanSpace.single k (1 : ℝ)} F :
              𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) z) = 0 := fun k ↦ by
          rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hF_ev.fderiv_eq]
          change fderiv ℝ (fun _ : TauCeti.CoordinateSpace (n + 1) ↦ (0 : ℂ)) z _ = 0
          rw [(hasFDerivAt_const (0 : ℂ) z).fderiv]; rfl
        have hsum_zero : ∑ k : Fin (n + 1), coeffFun k z *
            ((∂_{EuclideanSpace.single k (1 : ℝ)} F :
              𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) z) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [hderiv_zero k, mul_zero]
        rw [hsum_zero, zero_add, bIntLocFun_eq_zero_of_notMem atlas a (L u) hzK]
        by_cases hzU : z ∈ U
        · simp [Set.indicator_of_mem hzU, hα_zero z hzK]
        · exact Set.indicator_of_notMem hzU _
  have hcol : ∀ i : Fin atlas.bdryCov.count,
      ∃ T : ConstBSobolevSpace hρ atlas r ℓ →L[ℂ]
          H^{r - 1}(TauCeti.CoordinateSpace (n + 1), ℂ),
        ∀ u : vanishingToInfiniteOrder ρ,
          T (embedDotSmoothConst hρ atlas r ℓ u) =
            SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2
              (bCollarLocSchwartz hρ atlas i ℓ (L u)) := fun i ↦ by
    let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
    let K := closedChartCompact atlas.bdryCov i
    have hK_comp : IsCompact K := isCompact_closedChartCompact atlas.bdryCov i
    have hK_sub : K ⊆ ei.target := closedChartCompact_subset_target atlas.bdryCov i
    obtain ⟨ψ, hψ_cs, hψ_sub, hψ_1, -⟩ :=
      exists_schwartz_cutoff_between hK_comp ei.open_target hK_sub
    let S : Set (ℝ × TauCeti.CoordinateSpace n) := Icc (0 : ℝ) (c.eps / 4) ×ˢ univ
    have hIcc_sub : Icc (0 : ℝ) (c.eps / 4) ⊆ Ico (0 : ℝ) c.eps := fun t ht ↦
      ⟨ht.1, by linarith [ht.2, c.eps_pos]⟩
    let v0Cut : ℝ × TauCeti.CoordinateSpace n → ℝ := fun q ↦
      let _ := Classical.propDecidable (q.2 ∈ ei.target)
      if q.2 ∈ ei.target then ψ q.2 * collarCoordVF0 atlas i δ hδ q else 0
    let vTailCut : ℝ × TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n := fun q ↦
      let _ := Classical.propDecidable (q.2 ∈ ei.target)
      if q.2 ∈ ei.target then ψ q.2 • collarCoordVFTail atlas i δ q else 0
    let vCut : ℝ × TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace (n + 1) := fun q ↦
      consCoord (v0Cut q) (vTailCut q)
    have hv0_cd : ContDiffOn ℝ ∞ v0Cut S := by
      have hon : ContDiffOn ℝ ∞ v0Cut (Icc (0 : ℝ) (c.eps / 4) ×ˢ ei.target) :=
        ((ψ.smooth'.comp contDiff_snd).contDiffOn.mul
          ((contDiffOn_collarCoordVF0 atlas i δ hδ).mono (prod_mono hIcc_sub Subset.rfl))).congr
          fun q hq ↦ by simp only [v0Cut, ei, hq.2, ↓reduceIte]; rfl
      intro q hq
      by_cases hqt : q.2 ∈ ei.target
      · have hnhds : Icc (0 : ℝ) (c.eps / 4) ×ˢ ei.target ∈ 𝓝[S] q :=
          mem_nhdsWithin.mpr ⟨univ ×ˢ ei.target, isOpen_univ.prod ei.open_target, ⟨trivial, hqt⟩,
            fun p hp ↦ ⟨hp.2.1, hp.1.2⟩⟩
        exact (hon q ⟨hq.1, hqt⟩).mono_of_mem_nhdsWithin hnhds
      · have hopen : IsOpen (univ ×ˢ (tsupport (ψ : TauCeti.CoordinateSpace n → ℝ))ᶜ :
            Set (ℝ × TauCeti.CoordinateSpace n)) :=
          isOpen_univ.prod (isClosed_tsupport _).isOpen_compl
        have hnz : q.2 ∉ tsupport (ψ : TauCeti.CoordinateSpace n → ℝ) := fun hm ↦ hqt (hψ_sub hm)
        refine (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq_of_mem ?_ hq
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds ⟨trivial, hnz⟩)] with p hp
        by_cases hpt : p.2 ∈ ei.target
        · simp [v0Cut, hpt, image_eq_zero_of_notMem_tsupport hp.2]
        · simp [v0Cut, hpt]
    have hvTail_cd : ContDiffOn ℝ ∞ vTailCut S := by
      have hon : ContDiffOn ℝ ∞ vTailCut (Icc (0 : ℝ) (c.eps / 4) ×ˢ ei.target) :=
        ((ψ.smooth'.comp contDiff_snd).contDiffOn.smul
          ((contDiffOn_collarCoordVFTail atlas i δ).mono (prod_mono hIcc_sub Subset.rfl))).congr
          fun q hq ↦ by simp only [vTailCut, ei, hq.2, ↓reduceIte]; rfl
      intro q hq
      by_cases hqt : q.2 ∈ ei.target
      · have hnhds : Icc (0 : ℝ) (c.eps / 4) ×ˢ ei.target ∈ 𝓝[S] q :=
          mem_nhdsWithin.mpr ⟨univ ×ˢ ei.target, isOpen_univ.prod ei.open_target, ⟨trivial, hqt⟩,
            fun p hp ↦ ⟨hp.2.1, hp.1.2⟩⟩
        exact (hon q ⟨hq.1, hqt⟩).mono_of_mem_nhdsWithin hnhds
      · have hopen : IsOpen (univ ×ˢ (tsupport (ψ : TauCeti.CoordinateSpace n → ℝ))ᶜ :
            Set (ℝ × TauCeti.CoordinateSpace n)) :=
          isOpen_univ.prod (isClosed_tsupport _).isOpen_compl
        have hnz : q.2 ∉ tsupport (ψ : TauCeti.CoordinateSpace n → ℝ) := fun hm ↦ hqt (hψ_sub hm)
        refine (contDiffWithinAt_const
          (c := (0 : TauCeti.CoordinateSpace n))).congr_of_eventuallyEq_of_mem ?_ hq
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds ⟨trivial, hnz⟩)] with p hp
        by_cases hpt : p.2 ∈ ei.target
        · simp [vTailCut, hpt, image_eq_zero_of_notMem_tsupport hp.2]
        · simp [vTailCut, hpt]
    have hvCut_cd : ContDiffOn ℝ ∞ vCut S :=
      (consCoordCLM n).contDiff.comp_contDiffOn (hv0_cd.prodMk hvTail_cd)
    let gFun : Fin (n + 1) → TauCeti.CoordinateSpace (n + 1) → ℂ := fun k p ↦
      collarRadCut c (p 0) * ((vCut (Real.exp (p 0), tailCoord p) k : ℝ) : ℂ)
    have hg_bd : ∀ k, ContDiff ℝ ∞ (gFun k) ∧
        ∀ m : ℕ, ∃ C : ℝ, ∀ p : TauCeti.CoordinateSpace (n + 1),
          ‖iteratedFDeriv ℝ m (gFun k) p‖ ≤ C := fun k ↦
      bounded_derivs_collarPullback_of_contDiffOn c hψ_cs
        (F := fun q ↦ ((vCut q k : ℝ) : ℂ))
        (Complex.ofRealCLM.contDiff.comp_contDiffOn
          ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp_contDiffOn hvCut_cd))
        (fun q hnq ↦ by
          have hv0z : v0Cut q = 0 := by
            by_cases hqt : q.2 ∈ ei.target
            · simp [v0Cut, hqt, image_eq_zero_of_notMem_tsupport hnq]
            · simp [v0Cut, hqt]
          have hvTz : vTailCut q = 0 := by
            by_cases hqt : q.2 ∈ ei.target
            · simp [vTailCut, hqt, image_eq_zero_of_notMem_tsupport hnq]
            · simp [vTailCut, hqt]
          have hvc : vCut q = 0 := by
            dsimp only [vCut]; rw [hv0z, hvTz]
            ext j; exact Fin.cases (by simp [consCoord_zero]) (fun l ↦ by simp [consCoord_succ]) j
          simp [hvc])
        (contDiff_collarRadCut c) (bounded_derivs_collarRadCut c)
        (log_two_ninths_lt_log_div_four c) (fun _ hx ↦ collarRadCut_eq_zero_of_ge c hx)
    let F_rem : ℝ × TauCeti.CoordinateSpace n → ℂ := fun q ↦
      -(((((-ℓ * v0Cut q : ℝ) : ℂ) * collarLocWeight atlas i q) +
        fderiv ℝ (collarLocWeight atlas i) q (q.1 * v0Cut q, vTailCut q)))
    have hF_rem_cd : ContDiffOn ℝ ∞ F_rem S := by
      have hW_cd : ContDiff ℝ ∞ (collarLocWeight atlas i) := contDiff_collarLocWeight hρ atlas i
      have hfd_cd : ContDiff ℝ ∞ (fun q ↦ fderiv ℝ (collarLocWeight atlas i) q) :=
        hW_cd.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
      have hterm1 : ContDiffOn ℝ ∞
          (fun q ↦ (((-ℓ * v0Cut q : ℝ) : ℂ) * collarLocWeight atlas i q)) S :=
        (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hv0_cd)).mul
          hW_cd.contDiffOn
      have hterm2 : ContDiffOn ℝ ∞
          (fun q ↦ fderiv ℝ (collarLocWeight atlas i) q (q.1 * v0Cut q, vTailCut q)) S :=
        hfd_cd.contDiffOn.clm_apply ((contDiff_fst.contDiffOn.mul hv0_cd).prodMk hvTail_cd)
      exact (hterm1.add hterm2).neg
    have hF_rem_tail : ∀ q : ℝ × TauCeti.CoordinateSpace n, q.2 ∉ K → F_rem q = 0 := fun q hnq ↦ by
      simp [F_rem, collarLocWeight_eq_zero_of_tail_notMem atlas i hnq,
        fderiv_collarLocWeight_eq_zero_of_tail_notMem hρ atlas i hnq]
    have hF_rem_rad : ∀ q : ℝ × TauCeti.CoordinateSpace n, c.eps / 5 ≤ q.1 → F_rem q = 0 :=
      fun q hq ↦ by
        simp [F_rem, collarLocWeight_eq_zero_of_rad_ge atlas i hq,
          fderiv_collarLocWeight_eq_zero_of_rad_ge hρ atlas i hq]
    obtain ⟨T_rem, hT_rem⟩ := exists_collarWeightedPullback_CLM hρ atlas (r - 1) ℓ i
      hF_rem_cd hF_rem_tail hF_rem_rad
    let T_main : ConstBSobolevSpace hρ atlas r ℓ →L[ℂ]
        H^{r - 1}(TauCeti.CoordinateSpace (n + 1), ℂ) :=
      ∑ k : Fin (n + 1),
        (smulBoundedCLM (r - 1) (gFun k) ∘L coordDerivSobolev r k) ∘L
          bSobolevChartProj hρ atlas r ℓ (.inr i)
    refine ⟨T_main + T_rem ∘L bSobolevInclConst hρ atlas (by linarith : r - 1 ≤ r) le_rfl,
      fun u ↦ ?_⟩
    let F : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := bCollarLocSchwartz hρ atlas i ℓ u
    let G_diff : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) :=
      bCollarLocSchwartz hρ atlas i ℓ (L u) -
        ∑ k : Fin (n + 1),
          SchwartzMap.smulLeftCLM ℂ (gFun k) (∂_{EuclideanSpace.single k (1 : ℝ)} F)
    have hG_diff_eq : ∀ p, (collarLogOpen c atlas i).indicator
        (fun q ↦ ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * F_rem (Real.exp (q 0), tailCoord q) *
          u.1 (collarRawParam atlas i q)) p = G_diff p := fun p ↦ by
      have htg : ∀ k, (gFun k).HasTemperateGrowth := fun k ↦
        hasTemperateGrowth_of_bounded_derivs (hg_bd k).1 (hg_bd k).2
      simp only [G_diff, sub_apply, sum_apply, bCollarLocSchwartz_apply]
      have hsum_eval : (∑ k : Fin (n + 1),
            SchwartzMap.smulLeftCLM ℂ (gFun k) (∂_{EuclideanSpace.single k (1 : ℝ)} F) p) =
          ∑ k : Fin (n + 1), gFun k p *
            ((∂_{EuclideanSpace.single k (1 : ℝ)} F :
              𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) p) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [SchwartzMap.smulLeftCLM_apply_apply (htg k), smul_eq_mul]
      rw [hsum_eval]
      by_cases hrad : p 0 ≤ Real.log (c.eps / 5)
      · by_cases htail : tailCoord p ∈ K
        · have hp_open : p ∈ collarLogOpen c atlas i :=
            ⟨lt_of_le_of_lt hrad
              (Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos])),
              hK_sub htail⟩
          have hcut1 : collarRadCut c (p 0) = 1 := collarRadCut_eq_one_of_le c hrad
          have hψ1 : ψ (tailCoord p) = 1 :=
            mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hψ_1 (tailCoord p) htail)
          let q0 : ℝ × TauCeti.CoordinateSpace n := (Real.exp (p 0), tailCoord p)
          have hv0_eq : v0Cut q0 = collarCoordVF0 atlas i δ hδ q0 := by
            simp [v0Cut, q0, ei, hp_open.2, hψ1]
          have hvT_eq : vTailCut q0 = collarCoordVFTail atlas i δ q0 := by
            simp [vTailCut, q0, ei, hp_open.2, hψ1]
          have hv_eq : vCut q0 = collarCoordVF atlas i δ hδ q0 :=
            congrArg₂ consCoord hv0_eq hvT_eq
          have hsum_fd : ∑ k : Fin (n + 1), gFun k p *
              ((∂_{EuclideanSpace.single k (1 : ℝ)} F :
                𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) p) =
              fderiv ℝ F p (collarCoordVF atlas i δ hδ q0) := by
            have hbasis : collarCoordVF atlas i δ hδ q0 =
                ∑ k : Fin (n + 1), (collarCoordVF atlas i δ hδ q0 k) •
                  EuclideanSpace.single k (1 : ℝ) := by
              ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
            conv_rhs => rw [hbasis, map_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hv_k : vCut (Real.exp (p 0), tailCoord p) k = collarCoordVF atlas i δ hδ q0 k :=
              congrArg (fun w : TauCeti.CoordinateSpace (n + 1) ↦ w k) hv_eq
            simp only [gFun, hcut1, one_mul, hv_k, map_smul, Complex.real_smul,
              SchwartzMap.lineDerivOp_apply_eq_fderiv]
          rw [Set.indicator_of_mem hp_open, hsum_fd,
            bCollarLocFun_eq_mul_collarLocWeight atlas i ℓ (L u) hp_open]
          have hevF : (F : TauCeti.CoordinateSpace (n + 1) → ℂ) =ᶠ[𝓝 p]
              fun q ↦ (((Real.exp (-ℓ * q 0) : ℝ) : ℂ) *
                collarLocWeight atlas i (Real.exp (q 0), tailCoord q)) *
                u.1 (collarRawParam atlas i q) := by
            filter_upwards [(isOpen_collarLogOpen c atlas i).mem_nhds hp_open] with q hq
            rw [bCollarLocSchwartz_apply, bCollarLocFun_eq_mul_collarLocWeight atlas i ℓ u hq]
          let eFun : TauCeti.CoordinateSpace (n + 1) → ℂ := fun q ↦
            ((Real.exp (-ℓ * q 0) : ℝ) : ℂ)
          let Φ : TauCeti.CoordinateSpace (n + 1) → ℝ × TauCeti.CoordinateSpace n := fun q ↦
            (Real.exp (q 0), tailCoord q)
          have heFun_d : HasFDerivAt eFun
              (Complex.ofRealCLM.comp
                ((Real.exp (-ℓ * p 0) * (-ℓ)) • (headCLM n))) p := by
            have hlin : HasFDerivAt (fun q : TauCeti.CoordinateSpace (n + 1) ↦ -ℓ * q 0)
                ((-ℓ) • (headCLM n)) p :=
              (headCLM n).hasFDerivAt.const_mul (-ℓ)
            have hexp : HasFDerivAt (fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (-ℓ * q 0))
                (Real.exp (-ℓ * p 0) • ((-ℓ) • (headCLM n))) p := hlin.exp
            have hcomp : HasFDerivAt eFun
                (Complex.ofRealCLM.comp (Real.exp (-ℓ * p 0) • ((-ℓ) • (headCLM n)))) p :=
              Complex.ofRealCLM.hasFDerivAt.comp p hexp
            rwa [smul_smul] at hcomp
          have hΦ_d : HasFDerivAt Φ
              ((Real.exp (p 0) • (headCLM n)).prod (tailCLM n)) p :=
            (headCLM n).hasFDerivAt.exp.prodMk (tailCLM n).hasFDerivAt
          have hW_d : HasFDerivAt (fun q ↦ collarLocWeight atlas i (Φ q))
              ((fderiv ℝ (collarLocWeight atlas i) q0).comp
                ((Real.exp (p 0) • (headCLM n)).prod (tailCLM n))) p :=
            HasFDerivAt.comp (g := collarLocWeight atlas i) (f := Φ) p
              ((contDiff_collarLocWeight hρ atlas i).differentiable (by simp) q0).hasFDerivAt hΦ_d
          have hu_d : DifferentiableAt ℝ (fun q ↦ u.1 (collarRawParam atlas i q)) p :=
            ((contMDiffOn_iff_contDiffOn.mp (u.1.contMDiff.comp_contMDiffOn
              (contMDiffOn_collarRawParam atlas i))).contDiffAt
                ((isOpen_collarLogOpen c atlas i).mem_nhds hp_open)).differentiableAt (by simp)
          have hprod := (heFun_d.fun_mul hW_d).fun_mul hu_d.hasFDerivAt
          rw [hevF.fderiv_eq, hprod.fderiv]
          let v := collarCoordVF atlas i δ hδ q0
          have hv0_p : v 0 = collarCoordVF0 atlas i δ hδ q0 := consCoord_zero _ _
          have hvT_p : tailCoord v = collarCoordVFTail atlas i δ q0 := tailCoord_consCoord _ _
          have hfu : fderiv ℝ (fun q ↦ u.1 (collarRawParam atlas i q)) p
              (collarCoordVF atlas i δ hδ q0) = (L u).1 (collarRawParam atlas i p) :=
            fderiv_comp_collarRawParam_collarCoordVF atlas i δ hδ u.1 hp_open
          simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.prod_apply, headCLM_apply, tailCLM_apply,
            Complex.ofRealCLM_apply, smul_eq_mul, hfu]
          change ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * F_rem q0 * u.1 (collarRawParam atlas i p) =
            ((Real.exp (-ℓ * p 0) : ℝ) : ℂ) * collarLocWeight atlas i q0 *
              (L u).1 (collarRawParam atlas i p) -
            (eFun p * collarLocWeight atlas i q0 * (L u).1 (collarRawParam atlas i p) +
              u.1 (collarRawParam atlas i p) *
                (eFun p *
                    fderiv ℝ (collarLocWeight atlas i) q0 (Real.exp (p 0) * v 0, tailCoord v) +
                  collarLocWeight atlas i q0 * ((Real.exp (-ℓ * p 0) * -ℓ * v 0 : ℝ) : ℂ)))
          dsimp only [F_rem, eFun]
          rw [hv0_eq, hvT_eq, hv0_p, hvT_p]
          simp only [Complex.ofReal_mul]
          ring
        · have hopen : IsOpen {q : TauCeti.CoordinateSpace (n + 1) | tailCoord q ∉ K} :=
            hK_comp.isClosed.isOpen_compl.preimage (tailCLM n).continuous
          have hF_ev : (F : TauCeti.CoordinateSpace (n + 1) → ℂ) =ᶠ[𝓝 p] 0 := by
            filter_upwards [hopen.mem_nhds htail] with q hq
            rw [bCollarLocSchwartz_apply]
            exact bCollarLocFun_eq_zero_of_tail_notMem atlas i ℓ u hq
          have hderiv_zero : ∀ k,
              ((∂_{EuclideanSpace.single k (1 : ℝ)} F :
                𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) p) = 0 := fun k ↦ by
            rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hF_ev.fderiv_eq]
            change fderiv ℝ (fun _ : TauCeti.CoordinateSpace (n + 1) ↦ (0 : ℂ)) p _ = 0
            rw [(hasFDerivAt_const (0 : ℂ) p).fderiv]; rfl
          have hsum_zero : ∑ k : Fin (n + 1), gFun k p *
              ((∂_{EuclideanSpace.single k (1 : ℝ)} F :
                𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) p) = 0 :=
            Finset.sum_eq_zero fun k _ ↦ by rw [hderiv_zero k, mul_zero]
          rw [hsum_zero, bCollarLocFun_eq_zero_of_tail_notMem atlas i ℓ (L u) htail, sub_zero]
          by_cases hp_open : p ∈ collarLogOpen c atlas i
          · simp [Set.indicator_of_mem hp_open, hF_rem_tail (Real.exp (p 0), tailCoord p) htail]
          · exact Set.indicator_of_notMem hp_open _
      · have hgt : Real.log (c.eps / 5) < p 0 := not_le.mp hrad
        have hopen : IsOpen {q : TauCeti.CoordinateSpace (n + 1) | Real.log (c.eps / 5) < q 0} :=
          isOpen_lt continuous_const (headCLM n).continuous
        have hF_ev : (F : TauCeti.CoordinateSpace (n + 1) → ℂ) =ᶠ[𝓝 p] 0 := by
          filter_upwards [hopen.mem_nhds hgt] with q hq
          rw [bCollarLocSchwartz_apply]
          exact bCollarLocFun_eq_zero_of_ge atlas i ℓ u hq.le
        have hderiv_zero : ∀ k,
            ((∂_{EuclideanSpace.single k (1 : ℝ)} F :
              𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) p) = 0 := fun k ↦ by
          rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hF_ev.fderiv_eq]
          change fderiv ℝ (fun _ : TauCeti.CoordinateSpace (n + 1) ↦ (0 : ℂ)) p _ = 0
          rw [(hasFDerivAt_const (0 : ℂ) p).fderiv]; rfl
        have hsum_zero : ∑ k : Fin (n + 1), gFun k p *
            ((∂_{EuclideanSpace.single k (1 : ℝ)} F :
              𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)) p) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by rw [hderiv_zero k, mul_zero]
        have hexp_ge : c.eps / 5 ≤ Real.exp (p 0) := by
          calc c.eps / 5 = Real.exp (Real.log (c.eps / 5)) :=
                (Real.exp_log (by linarith [c.eps_pos])).symm
            _ ≤ Real.exp (p 0) := Real.exp_le_exp.mpr hgt.le
        rw [hsum_zero, bCollarLocFun_eq_zero_of_ge atlas i ℓ (L u) hgt.le, sub_zero]
        by_cases hp_open : p ∈ collarLogOpen c atlas i
        · simp [Set.indicator_of_mem hp_open, hF_rem_rad (Real.exp (p 0), tailCoord p) hexp_ge]
        · exact Set.indicator_of_notMem hp_open _
    have hT_rem_u :
        (T_rem ∘L bSobolevInclConst hρ atlas (by linarith : r - 1 ≤ r) le_rfl)
            (embedDotSmoothConst hρ atlas r ℓ u) =
          SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 G_diff := by
      rw [ContinuousLinearMap.comp_apply, bSobolevInclConst_embedDotSmooth,
        hT_rem u G_diff hG_diff_eq]
    have hT_main_u : T_main (embedDotSmoothConst hρ atlas r ℓ u) =
        SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2
          (∑ k : Fin (n + 1),
            SchwartzMap.smulLeftCLM ℂ (gFun k) (∂_{EuclideanSpace.single k (1 : ℝ)} F)) := by
      rw [map_sum]
      dsimp only [T_main]
      rw [FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        bSobolevChartProj_embedDotSmooth_inr, coordDerivSobolev_toBessel,
        smulBoundedCLM_toBessel (r - 1) (hg_bd k).1 (hg_bd k).2]
    rw [add_apply, hT_main_u, hT_rem_u, ← map_add]
    congr 1
    simp [G_diff]
  choose TInt hTInt using hint
  choose TCol hTCol using hcol
  exact ⟨bSobolevFromComponents hρ atlas L TInt TCol hTInt hTCol,
    bSobolevFromComponents_embedDotSmooth hρ atlas L TInt TCol hTInt hTCol⟩

/-- Every complex smooth $\mathrm{b}$-vector field extends boundedly from
$H_{\mathrm{b}}^{r, \ell}(X)$ to $H_{\mathrm{b}}^{r - 1, \ell}(X)$. -/
theorem exists_bVectorField_CLM (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ)
    (V : Derivation ℂ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hV : IsBVectorField ρ V) :
    ∃ T : ConstBSobolevSpace hρ atlas r ℓ →L[ℂ] ConstBSobolevSpace hρ atlas (r - 1) ℓ,
      ∀ u : vanishingToInfiniteOrder ρ,
        T (embedDotSmoothConst hρ atlas r ℓ u) =
          embedDotSmoothConst hρ atlas (r - 1) ℓ (bVectorFieldOnVanishing ρ V hV u) := by
  have hre : IsRealBVectorField ρ V.re := isRealBVectorField_re hV
  have him : IsRealBVectorField ρ V.im := isRealBVectorField_im hV
  have hCre : IsBVectorField ρ (Derivation.complexify V.re) := by
    rcases hre with ⟨g, hg⟩
    exact ⟨ContMDiffMap.ofReal g, by rw [Derivation.complexify_apply_ofReal, hg, map_mul]⟩
  have hCim : IsBVectorField ρ (Derivation.complexify V.im) := by
    rcases him with ⟨g, hg⟩
    exact ⟨ContMDiffMap.ofReal g, by rw [Derivation.complexify_apply_ofReal, hg, map_mul]⟩
  obtain ⟨Tre, hTre⟩ := exists_realBVectorField_CLM hρ atlas r ℓ V.re hre hCre
  obtain ⟨Tim, hTim⟩ := exists_realBVectorField_CLM hρ atlas r ℓ V.im him hCim
  refine ⟨Tre + Complex.I • Tim, fun u ↦ ?_⟩
  rw [add_apply, smul_apply, hTre u, hTim u, ← map_smul, ← map_add]
  congr 1
  have hV_eq : V = Derivation.complexify V.re + Complex.I • Derivation.complexify V.im := by
    apply Derivation.ext_re_im <;> simp
  apply Subtype.ext
  simp only [bVectorFieldOnVanishing_apply, Submodule.coe_add, Submodule.coe_smul_of_tower]
  conv_rhs => rw [hV_eq]
  rfl

end VectorFieldExtend

/-! ### Section 3: Constant-Order and Variable-Order $\mathrm{b}$-Operator Extensions -/

section DiffOpExtend

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}
  [CompactSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]

/-- Every $k$-th order $\mathrm{b}$-differential operator extends boundedly from
$H_{\mathrm{b}}^{r, \ell}(X)$ to $H_{\mathrm{b}}^{r - k, \ell}(X)$. -/
theorem exists_bDiffOp_CLM (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) :
    ∀ (k : ℕ) ⦃A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ⦄,
      A ∈ bDiffOpSubmodule ρ k → ∀ (r ℓ : ℝ),
        ∃ T : ConstBSobolevSpace hρ atlas r ℓ →L[ℂ]
            ConstBSobolevSpace hρ atlas (r - (k : ℝ)) ℓ,
          ∀ u : vanishingToInfiniteOrder ρ,
            T (embedDotSmoothConst hρ atlas r ℓ u) =
              embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (A u)
  | 0, A, hA, r, ℓ => by
    obtain ⟨f, rfl⟩ := bDiffOpSubmodule_zero_iff.mp hA
    obtain ⟨T, hT⟩ := exists_mulOnVanishing_CLM hρ atlas r ℓ f
    have hr : r = r - ((0 : ℕ) : ℝ) := by simp
    refine ⟨(constBSobolevCast hρ atlas hr).toContinuousLinearEquiv.toContinuousLinearMap ∘L T,
      fun u ↦ ?_⟩
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, hT u, constBSobolevCast_embedDotSmooth]
  | k + 1, A, hA, r, ℓ => by
    refine bDiffOpSubmodule_succ_induction
      (p := fun Q ↦ ∃ T : ConstBSobolevSpace hρ atlas r ℓ →L[ℂ]
          ConstBSobolevSpace hρ atlas (r - ((k + 1 : ℕ) : ℝ)) ℓ,
        ∀ u : vanishingToInfiniteOrder ρ,
          T (embedDotSmoothConst hρ atlas r ℓ u) =
            embedDotSmoothConst hρ atlas (r - ((k + 1 : ℕ) : ℝ)) ℓ (Q u))
      ?_ ?_ ?_ ?_ ?_ hA
    · intro Q hQk
      obtain ⟨T, hT⟩ := exists_bDiffOp_CLM hρ atlas k hQk r ℓ
      have hle : r - ((k + 1 : ℕ) : ℝ) ≤ r - (k : ℝ) := by push_cast; linarith
      refine ⟨bSobolevInclConst hρ atlas hle le_rfl ∘L T, fun u ↦ ?_⟩
      rw [ContinuousLinearMap.comp_apply, hT u, bSobolevInclConst_embedDotSmooth]
    · intro V hV R hRk
      obtain ⟨T_R, hT_R⟩ := exists_bDiffOp_CLM hρ atlas k hRk r ℓ
      obtain ⟨T_V, hT_V⟩ := exists_bVectorField_CLM hρ atlas (r - (k : ℝ)) ℓ V hV
      have hr : r - (k : ℝ) - 1 = r - ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      refine ⟨(constBSobolevCast hρ atlas hr).toContinuousLinearEquiv.toContinuousLinearMap ∘L
          T_V ∘L T_R, fun u ↦ ?_⟩
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, hT_R u, hT_V (R u),
        constBSobolevCast_embedDotSmooth, LinearMap.comp_apply]
    · refine ⟨0, fun u ↦ ?_⟩
      simp
    · rintro A₁ A₂ - - ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩
      refine ⟨T₁ + T₂, fun u ↦ ?_⟩
      rw [add_apply, hT₁ u, hT₂ u, LinearMap.add_apply, map_add]
    · rintro a Q - ⟨T, hT⟩
      refine ⟨a • T, fun u ↦ ?_⟩
      rw [smul_apply, hT u, LinearMap.smul_apply, map_smul]

/-- Canonical bounded extension of $A \in \mathrm{Diff}_{\mathrm{b}}^k(X)$ to
$H_{\mathrm{b}}^{r, \ell}(X) \to H_{\mathrm{b}}^{r - k, \ell}(X)$. -/
def bDiffOpExtendConst (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {k : ℕ}
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) (r ℓ : ℝ) :
    ConstBSobolevSpace hρ atlas r ℓ →L[ℂ] ConstBSobolevSpace hρ atlas (r - (k : ℝ)) ℓ :=
  Classical.choose (exists_bDiffOp_CLM hρ atlas k hA r ℓ)

@[simp]
lemma bDiffOpExtendConst_embedDotSmooth (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {k : ℕ}
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) (r ℓ : ℝ) (u : vanishingToInfiniteOrder ρ) :
    bDiffOpExtendConst hρ atlas hA r ℓ (embedDotSmoothConst hρ atlas r ℓ u) =
      embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (A u) :=
  Classical.choose_spec (exists_bDiffOp_CLM hρ atlas k hA r ℓ) u

lemma bDiffOpExtendConst_unique (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {k : ℕ}
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) (r ℓ : ℝ)
    (T : ConstBSobolevSpace hρ atlas r ℓ →L[ℂ] ConstBSobolevSpace hρ atlas (r - (k : ℝ)) ℓ)
    (hT : ∀ u : vanishingToInfiniteOrder ρ,
      T (embedDotSmoothConst hρ atlas r ℓ u) =
        embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (A u)) :
    T = bDiffOpExtendConst hρ atlas hA r ℓ :=
  constBSobolev_clm_ext hρ atlas fun u ↦ by
    rw [hT u, bDiffOpExtendConst_embedDotSmooth]

lemma bDiffOpExtendConst_comp (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {k₁ k₂ : ℕ}
    {A₁ A₂ : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA₁ : A₁ ∈ bDiffOpSubmodule ρ k₁) (hA₂ : A₂ ∈ bDiffOpSubmodule ρ k₂)
    (hcomp : A₁.comp A₂ ∈ bDiffOpSubmodule ρ (k₁ + k₂)) (r ℓ : ℝ) :
    bDiffOpExtendConst hρ atlas hcomp r ℓ =
      (constBSobolevCast hρ atlas (by push_cast; ring : r - (k₂ : ℝ) - (k₁ : ℝ) =
        r - ((k₁ + k₂ : ℕ) : ℝ))).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      bDiffOpExtendConst hρ atlas hA₁ (r - (k₂ : ℝ)) ℓ ∘L
      bDiffOpExtendConst hρ atlas hA₂ r ℓ :=
  constBSobolev_clm_ext hρ atlas fun u ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, bDiffOpExtendConst_embedDotSmooth,
      constBSobolevCast_embedDotSmooth, LinearMap.comp_apply]

lemma bDiffOpExtendConst_zero (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (k : ℕ) (r ℓ : ℝ) :
    bDiffOpExtendConst hρ atlas (Submodule.zero_mem (bDiffOpSubmodule ρ k)) r ℓ = 0 :=
  (bDiffOpExtendConst_unique hρ atlas (Submodule.zero_mem (bDiffOpSubmodule ρ k)) r ℓ 0
    fun u ↦ by simp).symm

lemma bDiffOpExtendConst_add (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {k : ℕ}
    {A B : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) (hB : B ∈ bDiffOpSubmodule ρ k) (r ℓ : ℝ) :
    bDiffOpExtendConst hρ atlas (Submodule.add_mem _ hA hB) r ℓ =
      bDiffOpExtendConst hρ atlas hA r ℓ + bDiffOpExtendConst hρ atlas hB r ℓ :=
  (bDiffOpExtendConst_unique hρ atlas (Submodule.add_mem _ hA hB) r ℓ _
    fun u ↦ by simp).symm

lemma bDiffOpExtendConst_smul (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {k : ℕ}
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ bDiffOpSubmodule ρ k) (a : ℂ) (r ℓ : ℝ) :
    bDiffOpExtendConst hρ atlas (Submodule.smul_mem _ a hA) r ℓ =
      a • bDiffOpExtendConst hρ atlas hA r ℓ :=
  (bDiffOpExtendConst_unique hρ atlas (Submodule.smul_mem _ a hA) r ℓ _
    fun u ↦ by simp).symm

lemma bDiffOpExtendConst_mono (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA₁ : A ∈ bDiffOpSubmodule ρ k₁) (hA₂ : A ∈ bDiffOpSubmodule ρ k₂) (r ℓ : ℝ) :
    bDiffOpExtendConst hρ atlas hA₂ r ℓ =
      bSobolevInclConst hρ atlas (by gcongr : r - (k₂ : ℝ) ≤ r - (k₁ : ℝ)) le_rfl ∘L
        bDiffOpExtendConst hρ atlas hA₁ r ℓ :=
  constBSobolev_clm_ext hρ atlas fun u ↦ by
    simp only [ContinuousLinearMap.comp_apply, bDiffOpExtendConst_embedDotSmooth,
      bSobolevInclConst_embedDotSmooth]

/-- Canonical bounded extension of $A \in \Psi_{\mathrm{b}}^m(X)$ to the order-minimum weighted
$\mathrm{b}$-Sobolev spaces $H_{\mathrm{b}}^{\min s, \ell}(X) \to
H_{\mathrm{b}}^{\min (s - m), \ell}(X)$. -/
def bOpExtend [Nonempty X] (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) {m : ℝ}
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ psiBOp ρ m)
    (s : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; ℝ⟯) (ℓ : ℝ) :
    ConstBSobolevSpace hρ atlas (sMin s) ℓ →L[ℂ]
      ConstBSobolevSpace hρ atlas (sMin (s - ContMDiffMap.const m)) ℓ :=
  if hm : m < 0 then
    0
  else
    have hA' : A ∈ bDiffOpSubmodule ρ ⌊m⌋₊ := by
      rwa [psiBOp_of_nonneg (not_lt.mp hm)] at hA
    (constBSobolevCast hρ atlas
        (sMin_sub_const s m).symm).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      bSobolevInclConst hρ atlas
        (by linarith [Nat.floor_le (not_lt.mp hm)] : sMin s - m ≤ sMin s - (⌊m⌋₊ : ℝ)) le_rfl ∘L
      bDiffOpExtendConst hρ atlas hA' (sMin s) ℓ

theorem bOpExtend_embedDotSmooth [Nonempty X] (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c) {m : ℝ}
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ psiBOp ρ m)
    (s : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; ℝ⟯) (ℓ : ℝ)
    (u : vanishingToInfiniteOrder ρ) :
    bOpExtend hρ atlas hA s ℓ (embedDotSmoothConst hρ atlas (sMin s) ℓ u) =
      embedDotSmoothConst hρ atlas (sMin (s - ContMDiffMap.const m)) ℓ (A u) := by
  dsimp only [bOpExtend]
  split_ifs with hm
  · have hA0 : A = 0 := by
      rw [psiBOp_of_neg hm] at hA
      exact (Submodule.mem_bot ℂ).mp hA
    simp [hA0]
  · let eCast :=
      (constBSobolevCast hρ atlas (ℓ := ℓ) (sMin_sub_const s m).symm).toContinuousLinearEquiv
    change (eCast.toContinuousLinearMap ∘L
        bSobolevInclConst hρ atlas
          (by linarith [Nat.floor_le (not_lt.mp hm)] : sMin s - m ≤ sMin s - (⌊m⌋₊ : ℝ))
          le_rfl ∘L
        bDiffOpExtendConst hρ atlas (A := A) (by rwa [psiBOp_of_nonneg (not_lt.mp hm)] at hA)
          (sMin s) ℓ)
        (embedDotSmoothConst hρ atlas (sMin s) ℓ u) =
      embedDotSmoothConst hρ atlas (sMin (s - ContMDiffMap.const m)) ℓ (A u)
    simp only [eCast, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      bDiffOpExtendConst_embedDotSmooth, bSobolevInclConst_embedDotSmooth,
      constBSobolevCast_embedDotSmooth]

lemma bOpExtend_natCast [Nonempty X] (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c) {k : ℕ}
    {A : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ psiBOp ρ (k : ℝ))
    (s : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; ℝ⟯) (ℓ : ℝ) :
    bOpExtend hρ atlas hA s ℓ =
      (constBSobolevCast hρ atlas
          (sMin_sub_const s (k : ℝ)).symm).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        bDiffOpExtendConst hρ atlas (A := A) (by rwa [psiBOp_natCast] at hA) (sMin s) ℓ :=
  constBSobolev_clm_ext hρ atlas fun u ↦ by
    change bOpExtend hρ atlas hA s ℓ (embedDotSmoothConst hρ atlas (sMin s) ℓ u) =
      ((constBSobolevCast hρ atlas
          (sMin_sub_const s (k : ℝ)).symm).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        bDiffOpExtendConst hρ atlas (A := A) (by rwa [psiBOp_natCast] at hA) (sMin s) ℓ)
        (embedDotSmoothConst hρ atlas (sMin s) ℓ u)
    rw [bOpExtend_embedDotSmooth]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      bDiffOpExtendConst_embedDotSmooth, constBSobolevCast_embedDotSmooth]

end DiffOpExtend

end Microlocal
