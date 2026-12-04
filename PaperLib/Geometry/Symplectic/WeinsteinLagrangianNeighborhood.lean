module

public import TauCeti.Geometry.Manifold.Morse.MinCriticalCount
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic

import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Relative.FirstJet
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Section
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Neighborhood
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Radial
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.ZeroSection
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
import TauCeti.Geometry.Symplectic.Manifold.Flat
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Weinstein Lagrangian Neighborhoods and Nearby Lagrangian Graphs

Weinstein's Lagrangian tubular neighborhood theorem and nearby Lagrangian / exact Lagrangian graph
intersection bounds under standard Lean axioms. Identifying the normal bundle of a compact
boundaryless embedded Lagrangian $f \colon L \hookrightarrow M$ with $T^* L$ via a compatible
almost complex structure and applying Moser's relative deformation along the Poincaré primitive
yields a symplectomorphism $\Psi \colon U \xrightarrow{\sim} V$ with $\Psi \circ \zeta_0 = f$,
closed and exact cotangent graph characterizations, Lusternik--Schnirelmann critical-point bounds,
and sharp Morse height witnesses on $S^n$.

## Main definitions

- `PaperLib.Symplectic.cotangentOneFormSection`, `PaperLib.Symplectic.weinsteinGraph`,
  `PaperLib.Symplectic.weinsteinLiouvilleForm`, `PaperLib.Symplectic.smoothDifferential`,
  `PaperLib.Symplectic.weinsteinGraphExactIntersectionEquiv`

## Main results

- `PaperLib.SmoothTwoForm.IsSymplectic.exists_weinstein_lagrangian_neighborhood`
- `PaperLib.Symplectic.isSmoothEmbedding_weinsteinGraph`,
  `PaperLib.Symplectic.isLagrangianEmbedding_weinsteinGraph_iff`,
  `PaperLib.Symplectic.isExactLagrangianMap_weinsteinGraph_iff`,
  `PaperLib.Symplectic.exists_isExactLagrangianMap_weinsteinGraph_iff`
- `PaperLib.Symplectic.minCriticalCount_le_encard_weinsteinGraph_exact_inter`,
  `PaperLib.Symplectic.two_le_encard_weinsteinGraph_exact_inter`,
  `PaperLib.Symplectic.minCriticalCount_le_encard_weinsteinGraph_inter_of_subsingleton_deRham`
- `PaperLib.Symplectic.isLagrangianEmbedding_cotangentZeroSection`,
  `PaperLib.Symplectic.exists_weinstein_lagrangian_neighborhood_sphere`,
  `PaperLib.Symplectic.encard_sphereHeight_cotangentGraph_inter_zeroSection`

## References

- A. Weinstein, *Symplectic manifolds and their Lagrangian submanifolds*, Adv. Math. 6 (1971),
  329–346.
- D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017.
-/

public section

noncomputable section

open Bundle Function Manifold Metric Module Set TopologicalSpace Topology TauCeti
open scoped Bundle ContDiff Manifold RealInnerProductSpace

/-! ### 1. Auxiliary differential-geometric and relative Moser lemmas -/

namespace PaperLib.Symplectic
section Aux

local notation "JF[" JL ", " F "]" => ModelWithCorners.prod JL 𝓘(ℝ, F)
local notation "JC[" JL ", " EL "]" => ModelWithCorners.prod JL 𝓘(ℝ, EL →L[ℝ] ℝ)
local notation "ζ₀[" EL ", " JL ", " L "]" =>
  zeroSection (EL →L[ℝ] ℝ) (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ)

private theorem exists_smooth_time_clamp :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧ (∀ t ∈ Icc (-1 / 4 : ℝ) (5 / 4), τ t = t) ∧
      ∀ t : ℝ, τ t ∈ Icc (-1 / 2 : ℝ) (3 / 2) := by
  obtain ⟨ρ, hρ_smooth, hρ_mem, hρ_tsupp, hρ_one⟩ :=
    isClosed_Icc.exists_contMDiff_tsupport_subset_eq_one_iff (I := 𝓘(ℝ, ℝ)) isOpen_Ioo
      (fun t (ht : t ∈ Icc (-1 / 4 : ℝ) (5 / 4)) ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩ :
        Icc (-1 / 4 : ℝ) (5 / 4) ⊆ Ioo (-1 / 2) (3 / 2))
  refine ⟨fun t ↦ ρ t * t, (contMDiff_iff_contDiff.mp hρ_smooth).mul contDiff_id,
    fun t ht ↦ by dsimp only; rw [(hρ_one t).mp ht, one_mul], fun t ↦ ?_⟩
  by_cases ht : t ∈ Ioo (-1 / 2 : ℝ) (3 / 2)
  · rcases le_or_gt 0 t with _ | _
    · exact ⟨by nlinarith [(hρ_mem t).1], by nlinarith [(hρ_mem t).1, (hρ_mem t).2, ht.2]⟩
    · exact ⟨by nlinarith [(hρ_mem t).1, (hρ_mem t).2, ht.1], by nlinarith [(hρ_mem t).1]⟩
  · dsimp only; rw [image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hρ_tsupp hm), zero_mul]
    exact ⟨by norm_num, by norm_num⟩

private theorem secondCountableTopology_cotangentBundle_of_compact
    {EL HL L : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
    [TopologicalSpace HL] (JL : ModelWithCorners ℝ EL HL) [TopologicalSpace L] [ChartedSpace HL L]
    [IsManifold JL ∞ L] [SecondCountableTopology L] [CompactSpace L] :
    SecondCountableTopology (CotangentBundle JL L) := by
  have : LocallyCompactSpace HL := JL.locallyCompactSpace
  have : LocallyCompactSpace L := ChartedSpace.locallyCompactSpace HL L
  let V_cot : L → Type _ := fun y ↦ TangentSpace JL y →L[ℝ] ℝ
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : L ↦ (trivializationAt (EL →L[ℝ] ℝ) V_cot x).baseSet)
    (fun x ↦ (trivializationAt (EL →L[ℝ] ℝ) V_cot x).open_baseSet)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, FiberBundle.mem_baseSet_trivializationAt' x⟩)
  have hsigma : IsSigmaCompact (univ : Set (CotangentBundle JL L)) := by
    rw [show (univ : Set (CotangentBundle JL L)) =
      ⋃ x ∈ s, (trivializationAt (EL →L[ℝ] ℝ) V_cot x).source by
      ext z; simp only [mem_univ, true_iff, mem_iUnion,
        (trivializationAt (EL →L[ℝ] ℝ) V_cot _).mem_source]; simpa using hs (mem_univ z.proj)]
    refine isSigmaCompact_biUnion s.countable_toSet fun x _ ↦ ?_
    let tr := trivializationAt (EL →L[ℝ] ℝ) V_cot x
    have : LocallyCompactSpace tr.baseSet := tr.open_baseSet.locallyCompactSpace
    have : SigmaCompactSpace (tr.baseSet × (EL →L[ℝ] ℝ)) :=
      sigmaCompactSpace_of_locallyCompact_secondCountable
    have htarget : IsSigmaCompact tr.target := by
      rw [tr.target_eq, show tr.baseSet ×ˢ (univ : Set (EL →L[ℝ] ℝ)) =
        range (fun p : tr.baseSet × (EL →L[ℝ] ℝ) ↦ (p.1.1, p.2)) by ext ⟨b, v⟩; simp]
      exact isSigmaCompact_range ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd)
    rw [← tr.toPartialEquiv.symm_image_target_eq_source]
    exact htarget.image_of_continuousOn tr.toOpenPartialHomeomorph.continuousOn_invFun
  have : SigmaCompactSpace (CotangentBundle JL L) := ⟨hsigma⟩
  have : SecondCountableTopology HL := JL.secondCountableTopology
  have : SecondCountableTopology (ModelProd HL (EL →L[ℝ] ℝ)) :=
    inferInstanceAs (SecondCountableTopology (HL × (EL →L[ℝ] ℝ)))
  exact ChartedSpace.secondCountable_of_sigmaCompact (ModelProd HL (EL →L[ℝ] ℝ)) _

private theorem strongDualCotangentSymplecticForm_zeroSectionTangentEquiv_symm
    {EL HL L : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
    (JL : ModelWithCorners ℝ EL HL) [TopologicalSpace L] [ChartedSpace HL L] [IsManifold JL 1 L]
    (x : L) (u₁ u₂ : TangentSpace JL x) (α₁ α₂ : TangentSpace JL x →L[ℝ] ℝ) :
    strongDualCotangentSymplecticForm (V := EL)
        ((TauCeti.Bundle.zeroSectionTangentEquiv (I := JL) (F := EL →L[ℝ] ℝ)
          (V := fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) x).symm (u₁, α₁))
        ((TauCeti.Bundle.zeroSectionTangentEquiv (I := JL) (F := EL →L[ℝ] ℝ)
          (V := fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) x).symm (u₂, α₂)) = α₂ u₁ - α₁ u₂ := by
  have heval (α : TangentSpace JL x →L[ℝ] ℝ) (u : TangentSpace JL x) :
      ((trivializationAt (EL →L[ℝ] ℝ) (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) x) ⟨x, α⟩).2 u =
        α u := by
    change ContinuousLinearMap.inCoordinates EL (TangentSpace JL) ℝ (Bundle.Trivial L ℝ)
      x x x x α u = α u
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]
    exact congrArg α (TauCeti.Manifold.symmL_trivializationAt_self (I := JL) x u)
  rw [TauCeti.Bundle.zeroSectionTangentEquiv_symm_apply,
    TauCeti.Bundle.zeroSectionTangentEquiv_symm_apply]
  erw [strongDualCotangentSymplecticForm_apply]
  simp only [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _
    (FiberBundle.mem_baseSet_trivializationAt' x), heval]

private theorem mfderiv_vectorBundleRadialPartialDiffeomorph_zeroSection
    {EL HL L F : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
    (JL : ModelWithCorners ℝ EL HL) [TopologicalSpace L] [ChartedSpace HL L]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : L → Type*)
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
    [IsContMDiffRiemannianBundle JL ∞ F V]
    (x : L) (w : TangentSpace JF[JL, F] (zeroSection F V x)) :
    mfderiv JF[JL, F] JF[JL, F]
      (vectorBundleRadialPartialDiffeomorph (I := JL) (F := F) (V := V) (n := ∞))
      (zeroSection F V x) w =
      tangentSpaceCast JF[JL, F] (zeroSection F V x)
        (vectorBundleRadialPartialDiffeomorph (I := JL) (F := F) (V := V) (n := ∞)
          (zeroSection F V x)) w := by
  let R := (vectorBundleRadialPartialDiffeomorph (I := JL) (F := F) (V := V) (n := ∞) :
    TotalSpace F V → TotalSpace F V)
  have hR_smooth : ContMDiff JF[JL, F] JF[JL, F] ∞ R := by
    rw [← contMDiffOn_univ,
      ← vectorBundleRadialPartialDiffeomorph_source (I := JL) (F := F) (V := V) (n := ∞)]
    exact (vectorBundleRadialPartialDiffeomorph (I := JL) (F := F) (V := V)
      (n := ∞)).contMDiffOn_toFun
  have hR0_pt : R (zeroSection F V x) = zeroSection F V x := by
    simp [R, zeroSection, TotalSpace.radialMap_apply]
  let eqv := TauCeti.Bundle.zeroSectionTangentEquiv (I := JL) (F := F) (V := V) x
  obtain ⟨⟨u, v⟩, rfl⟩ := eqv.symm.surjective w
  have h_horiz : mfderiv JF[JL, F] JF[JL, F] R (zeroSection F V x)
      (mfderiv JL JF[JL, F] (zeroSection F V) x u) =
      tangentSpaceCast JF[JL, F] (zeroSection F V x) (R (zeroSection F V x))
        (mfderiv JL JF[JL, F] (zeroSection F V) x u) := by
    rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp x (hR_smooth.mdifferentiable (by simp) _)
      ((contMDiff_zeroSection ℝ V).mdifferentiable one_ne_zero x),
      show R ∘ zeroSection F V = zeroSection F V by
        funext y; simp [R, zeroSection, TotalSpace.radialMap_apply]]
    exact congrArg (fun p ↦ (mfderiv JL JF[JL, F] (zeroSection F V) x u :
      TangentSpace JF[JL, F] p)) hR0_pt
  have h_vert : mfderiv JF[JL, F] JF[JL, F] R (zeroSection F V x) (eqv.symm (0, v)) =
      tangentSpaceCast JF[JL, F] (zeroSection F V x) (R (zeroSection F V x))
        (eqv.symm (0, v)) := by
    let γ : ℝ → TotalSpace F V := fun t ↦ ⟨x, t • v⟩
    have hγ0 : γ 0 = zeroSection F V x := by simp [γ, zeroSection]
    have hcurve : MDifferentiableAt 𝓘(ℝ) JF[JL, F] γ 0 :=
      (TotalSpace.hasMFDerivAt_smul_curve (⟨x, v⟩ : TotalSpace F V)
        (hasDerivAt_id' (0 : ℝ))).mdifferentiableAt
    have h1 : mfderiv JF[JL, F] JF[JL, F] R (zeroSection F V x) (eqv.symm (0, v)) =
        mfderiv JF[JL, F] JF[JL, F] R (γ 0) (mfderiv 𝓘(ℝ) JF[JL, F] γ 0 1) :=
      congr_arg₂ (fun (z : TotalSpace F V) (q : EL × F) ↦
        (mfderiv JF[JL, F] JF[JL, F] R z : EL × F →L[ℝ] EL × F) q)
        hγ0.symm (TauCeti.Bundle.zeroSectionTangentEquiv_symm_inr (I := JL) (F := F) (V := V) x v)
    rw [h1, ← ContinuousLinearMap.comp_apply,
      ← mfderiv_comp (0 : ℝ) (hR_smooth.mdifferentiableAt (by simp)) hcurve]
    let s : ℝ → ℝ := fun t ↦ (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹ * t
    have hR_curve : R ∘ γ = fun t : ℝ ↦ (⟨x, s t • v⟩ : TotalSpace F V) := by
      funext t; simp only [Function.comp_apply, R, γ, vectorBundleRadialPartialDiffeomorph_apply,
        TotalSpace.radialMap_apply]
      have hn : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ext1; · rfl
      · simp [s, hn, smul_smul]
    have hs_deriv : HasDerivAt s 1 0 := by
      rw [hasDerivAt_iff_tendsto_slope_zero]
      have hcont : ContinuousAt (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹) 0 :=
        ((Real.continuous_sqrt.comp (continuous_const.add ((continuous_pow 2).mul
          continuous_const))).continuousAt).inv₀ (by simp)
      have htend : Filter.Tendsto (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ‖v‖ ^ 2))⁻¹)
          (𝓝[≠] 0) (𝓝 1) := by simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine htend.congr' (eventually_nhdsWithin_iff.mpr
        (Filter.Eventually.of_forall fun t (_ : t ≠ 0) ↦ ?_))
      simp only [s, mul_zero, sub_zero, smul_eq_mul, zero_add]; field_simp
    have hd_R' := TotalSpace.hasMFDerivAt_smul_curve (IB := JL) (⟨x, v⟩ : TotalSpace F V) hs_deriv
    have hd_0' := TotalSpace.hasMFDerivAt_smul_curve (IB := JL) (⟨x, v⟩ : TotalSpace F V)
      (hasDerivAt_id' (0 : ℝ))
    rw [hR_curve, hd_R'.mfderiv,
      TauCeti.Bundle.zeroSectionTangentEquiv_symm_inr (I := JL) (F := F) (V := V), hd_0'.mfderiv]
    simp only [tangentSpaceCast, one_smul]; rfl
  change mfderiv JF[JL, F] JF[JL, F] R (zeroSection F V x) (eqv.symm (u, v)) =
    tangentSpaceCast JF[JL, F] (zeroSection F V x) (R (zeroSection F V x)) (eqv.symm (u, v))
  rw [TauCeti.Bundle.zeroSectionTangentEquiv_symm_eq, map_add, map_add, h_horiz, h_vert]

private theorem exists_radial_partialDiffeomorph_subset_zeroSection
    {EL HL L F : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
    [TopologicalSpace HL] (JL : ModelWithCorners ℝ EL HL) [TopologicalSpace L] [ChartedSpace HL L]
    [IsManifold JL ∞ L] [T2Space L] [SigmaCompactSpace L] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (V : L → Type*) [TopologicalSpace (TotalSpace F V)]
    [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V JL]
    {S : Set (TotalSpace F V)} (hS : IsOpen S) (h0 : ∀ x : L, zeroSection F V x ∈ S) :
    ∃ R₁ : PartialDiffeomorph JF[JL, F] JF[JL, F] (TotalSpace F V) (TotalSpace F V) ∞,
      R₁.source = univ ∧ R₁.target ⊆ S ∧ (∀ x : L, R₁ (zeroSection F V x) = zeroSection F V x) ∧
      ∀ (x : L) (w : TangentSpace JF[JL, F] (zeroSection F V x)),
        mfderiv JF[JL, F] JF[JL, F] R₁ (zeroSection F V x) w =
          tangentSpaceCast JF[JL, F] (zeroSection F V x) (R₁ (zeroSection F V x)) w := by
  obtain ⟨g₀⟩ := nonempty_contMDiffRiemannianMetric (IB := JL) (n := ⊤) (F := F) (E := V)
  obtain ⟨r_rad, hr_pos, hr_sub⟩ : ∃ r : C^∞⟮JL, L; 𝓘(ℝ), ℝ⟯, (∀ x, 0 < r x) ∧
      ∀ z : TotalSpace F V, g₀.inner z.proj z.2 z.2 ≤ r z.proj ^ 2 → z ∈ S := by
    let : RiemannianBundle V := ⟨g₀.toRiemannianMetric⟩
    let : IsContinuousRiemannianBundle F V := ⟨g₀.inner, g₀.contMDiff.continuous, fun _ _ _ ↦ rfl⟩
    obtain ⟨r, hr_pos, -, hr_sub⟩ := hS.exists_contMDiffMap_norm_le_subset_bundle
      (I := JL) (n := (⊤ : ℕ∞)) h0 (continuous_const (y := (1 : ℝ))) (fun _ ↦ zero_lt_one)
    refine ⟨r, hr_pos, fun z hz ↦ hr_sub z.proj z.2 ?_⟩
    have hsq : ‖z.2‖ ^ 2 = g₀.inner z.proj z.2 z.2 := (real_inner_self_eq_norm_sq z.2).symm
    nlinarith [norm_nonneg z.2, hr_pos z.proj]
  let scale_fn : L → ℝ := fun x ↦ (r_rad x ^ 2)⁻¹
  let g₁ := g₀.rescale scale_fn ((r_rad.contMDiff.pow 2).inv₀ fun x ↦ pow_ne_zero 2 (hr_pos x).ne')
    (fun x ↦ inv_pos.mpr (pow_pos (hr_pos x) 2))
  let : RiemannianBundle V := ⟨g₁.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle JL ∞ F V := Bundle.instIsContMDiffRiemannianBundle g₁
  refine ⟨vectorBundleRadialPartialDiffeomorph (I := JL) (F := F) (V := V) (n := ∞),
    vectorBundleRadialPartialDiffeomorph_source, fun z hz ↦ ?_,
    fun x ↦ by simp [zeroSection, TotalSpace.radialMap_apply],
    fun x w ↦ mfderiv_vectorBundleRadialPartialDiffeomorph_zeroSection JL V x w⟩
  rw [vectorBundleRadialPartialDiffeomorph_target] at hz; apply hr_sub
  have hsq1 : ‖z.2‖ ^ 2 = scale_fn z.proj * g₀.inner z.proj z.2 z.2 :=
    (real_inner_self_eq_norm_sq z.2).symm.trans
      (Bundle.ContMDiffRiemannianMetric.rescale_inner g₀ _ _ _ z.proj z.2 z.2)
  have hlt1 : ‖z.2‖ ^ 2 < 1 := by nlinarith [norm_nonneg z.2, show ‖z.2‖ < 1 from hz]
  have hr2 : 0 < r_rad z.proj ^ 2 := pow_pos (hr_pos z.proj) 2
  have hlt := mul_lt_mul_of_pos_left (hsq1 ▸ hlt1) hr2
  dsimp only [scale_fn] at hlt; rw [mul_inv_cancel_left₀ hr2.ne', mul_one] at hlt; exact hlt.le

section GeneralMoser

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem flat_add_smul (ω₀ η : SmoothTwoForm I M) (c : ℝ) (z : M) :
    (ω₀ + c • η).flat z = ω₀.flat z + c • η.flat z := by
  ext v w; simp [SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply]

private theorem contMDiff_flat_interp (ω₀ η : SmoothTwoForm I M)
    {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) q.2
        (ω₀.flat q.2 + τ q.1 • η.flat q.2)) := by
  intro q₀
  have hc (γ : SmoothTwoForm I M) : ContMDiffAt (𝓘(ℝ, ℝ).prod I)
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun q : ℝ × M ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ) q.2 (γ.flat q.2)) q₀ :=
    (γ.contMDiff_flat.comp contMDiff_snd) q₀
  have h₀ := (contMDiffAt_hom_bundle _).mp (hc ω₀)
  have h₁ := (contMDiffAt_hom_bundle _).mp (hc η)
  have hτ_at : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M ↦ τ q.1) q₀ :=
    (hτ.contMDiff.comp contMDiff_fst) q₀
  refine (contMDiffAt_hom_bundle _).mpr ⟨contMDiffAt_snd,
    (h₀.2.add (hτ_at.smul h₁.2)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_)⟩
  ext v w; simp [ContinuousLinearMap.inCoordinates]

private theorem isOpen_setOf_isInvertible_flat_interp [FiniteDimensional ℝ E]
    (ω₀ η : SmoothTwoForm I M) :
    IsOpen {q : ℝ × M | (ω₀.flat q.2 + q.1 • η.flat q.2).IsInvertible} := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  rw [isOpen_iff_mem_nhds]; intro q₀ hq₀
  have hcoord :=
    (contMDiffAt_hom_bundle _ |>.mp (contMDiff_flat_interp ω₀ η contDiff_id q₀)).2.continuousAt
  let A_coord := fun q : ℝ × M ↦ ContinuousLinearMap.inCoordinates E (TangentSpace I)
    (E →L[ℝ] ℝ) (fun z ↦ TangentSpace I z →L[ℝ] ℝ) q₀.2 q.2 q₀.2 q.2
    (ω₀.flat q.2 + q.1 • η.flat q.2)
  have hinv_iff {q : ℝ × M} (hb1 : q.2 ∈ (trivializationAt E (TangentSpace I) q₀.2).baseSet)
      (hb2 : q.2 ∈ (trivializationAt (E →L[ℝ] ℝ)
        (fun z ↦ TangentSpace I z →L[ℝ] ℝ) q₀.2).baseSet) :
      (A_coord q).toBilinForm.Nondegenerate ↔ (ω₀.flat q.2 + q.1 • η.flat q.2).IsInvertible := by
    let e₁ := (trivializationAt E (TangentSpace I) q₀.2).continuousLinearEquivAt ℝ q.2 hb1
    let e₂ := (trivializationAt (E →L[ℝ] ℝ)
      (fun z ↦ TangentSpace I z →L[ℝ] ℝ) q₀.2).continuousLinearEquivAt ℝ q.2 hb2
    have hA : A_coord q = e₂.toContinuousLinearMap ∘L
        (ω₀.flat q.2 + q.1 • η.flat q.2) ∘L e₁.symm.toContinuousLinearMap := by
      simp only [A_coord, ContinuousLinearMap.inCoordinates, e₁, e₂,
        Trivialization.coe_continuousLinearEquivAt_eq',
        Trivialization.symm_continuousLinearEquivAt_eq']
    rw [← ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm, hA,
      ContinuousLinearMap.isInvertible_equiv_comp, ContinuousLinearMap.isInvertible_comp_equiv]
  filter_upwards [hcoord.eventually_toBilinForm_nondegenerate
      ((hinv_iff (FiberBundle.mem_baseSet_trivializationAt' q₀.2)
        (FiberBundle.mem_baseSet_trivializationAt' q₀.2)).mpr hq₀),
    continuous_snd.continuousAt.preimage_mem_nhds ((trivializationAt E (TangentSpace I)
      q₀.2).open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' q₀.2)),
    continuous_snd.continuousAt.preimage_mem_nhds ((trivializationAt (E →L[ℝ] ℝ)
      (fun z ↦ TangentSpace I z →L[ℝ] ℝ) q₀.2).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' q₀.2))] with q hq hb1 hb2
  exact (hinv_iff hb1 hb2).mp hq

private theorem contMDiff_moser_vectorField [FiniteDimensional ℝ E]
    (ω₀ η : SmoothTwoForm I M) (β : SmoothForm I M ℝ 1) {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ) {W₁ : Set M} (htsupp : tsupport χ ⊆ W₁)
    (hW₁_inv : ∀ t : ℝ, ∀ z ∈ W₁, (ω₀.flat z + τ t • η.flat z).IsInvertible) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, -(χ p.2 • ((ω₀.flat p.2 + τ p.1 • η.flat p.2).inverse
        (SmoothForm.degreeOneEquiv β p.2)))⟩ : TangentBundle I M)) := by
  have hsnd : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Prod.snd : ℝ × M → M) := contMDiff_snd
  intro p₀; by_cases hp₀ : p₀.2 ∈ W₁
  · have hinv_at := ContMDiffAt.clm_bundle_inverse (E₁ := TangentSpace I)
      (E₂ := fun z ↦ TangentSpace I z →L[ℝ] ℝ) (b := Prod.snd)
      (ϕ := fun p : ℝ × M ↦ ω₀.flat p.2 + τ p.1 • η.flat p.2) (x := p₀)
      ((contMDiff_flat_interp ω₀ η hτ) p₀) (hW₁_inv p₀.1 p₀.2 hp₀)
    refine (((contDiff_neg.comp_contMDiff (hχ.comp hsnd)) p₀).smul_totalSpace
      (hinv_at.clm_bundle_apply (((SmoothForm.degreeOneEquiv β).contMDiff.comp hsnd)
        p₀))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ ?_)
    ext1; · rfl
    · simp [neg_smul]
  · refine (((contMDiff_zeroSection ℝ (TangentSpace I) (IB := I) (n := ∞)).comp hsnd)
      p₀).congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport χ).isOpen_compl.mem_nhds fun hm ↦ hp₀ (htsupp hm))] with p hp
    simp [image_eq_zero_of_notMem_tsupport hp, zeroSection]

private theorem exists_relative_moser_of_primitive [FiniteDimensional ℝ E] [I.Boundaryless]
    [T2Space M] [SecondCountableTopology M] {ω₀ ω₁ : SmoothTwoForm I M}
    (hω₀ : ω₀.IsSymplectic) (hω₁ : ω₁.IsClosed) {K₀ : Set M} (hK₀ : IsCompact K₀)
    (hω_K₀ : ∀ z ∈ K₀, ω₁.1 z = ω₀.1 z) (β : SmoothForm I M ℝ 1)
    (hdβ : mextDeriv β.1 = ω₁.1 - ω₀.1) (hβ_K₀ : ∀ z ∈ K₀, β.1 z = 0) :
    ∃ (U : Opens M) (Φ : M ≃ₘ⟮I, I⟯ M),
      K₀ ⊆ U ∧ (∀ z ∈ K₀, Φ z = z) ∧ ∀ z ∈ U, mpullback I I Φ ω₁.1 z = ω₀.1 z := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by simp)
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓘(ℝ, ℝ).prod I) 1 (ℝ × M) := .of_le (n := ∞) (by simp)
  have : LocallyCompactSpace H := I.locallyCompactSpace; let η : SmoothTwoForm I M := ω₁ - ω₀
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  have hsnd : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (Prod.snd : ℝ × M → M) := contMDiff_snd
  have hsl (t : ℝ) : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (Prod.mk t : M → ℝ × M) :=
    contMDiff_const.prodMk (contMDiff_id (I := I) (M := M))
  obtain ⟨τ, hτ_smooth, hτ_id, hτ_mem⟩ := exists_smooth_time_clamp
  let τ_map : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun p ↦ τ p.1, hτ_smooth.contMDiff.comp contMDiff_fst⟩
  let Ω : SmoothTwoForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) :=
    SmoothForm.mpullback Prod.snd hsnd ω₀ +
      SmoothForm.funSMulₗ τ_map (SmoothForm.mpullback Prod.snd hsnd η)
  let ω_slice (t : ℝ) : SmoothTwoForm I M := SmoothForm.mpullback (Prod.mk t) (hsl t) Ω
  have hω_slice_eq (t : ℝ) : ω_slice t = ω₀ + τ t • η := by
    have h_snd_mk (γ : SmoothTwoForm I M) :
        SmoothForm.mpullback (Prod.mk t) (hsl t) (SmoothForm.mpullback Prod.snd hsnd γ) = γ := by
      rw [SmoothForm.mpullback_mpullback]; exact LinearMap.congr_fun SmoothForm.mpullback_id γ
    dsimp only [ω_slice, Ω]; rw [map_add, h_snd_mk ω₀]; congr 1; refine Subtype.ext ?_
    rw [SmoothForm.coe_mpullback, SmoothForm.coe_funSMulₗ, mpullback_fun_smul]; funext z
    have hη_mk := congrArg (fun φ : SmoothTwoForm I M ↦ φ.1 z) (h_snd_mk η)
    rw [SmoothForm.coe_mpullback] at hη_mk; exact congr_arg (τ t • ·) hη_mk
  have hω_slice_closed (t : ℝ) : (ω_slice t).IsClosed := by
    rw [hω_slice_eq t]; exact hω₀.isClosed.add ((hω₁.sub hω₀.isClosed).smul (τ t))
  let S_inv : Set (ℝ × M) := {q | (ω₀.flat q.2 + q.1 • η.flat q.2).IsInvertible}
  have hprod_sub : Icc (-1 / 2 : ℝ) (3 / 2) ×ˢ K₀ ⊆ S_inv := by
    rintro ⟨s, z⟩ ⟨_, hz⟩
    have h0 : ω₀.flat z + s • η.flat z = ω₀.flat z :=
      ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ by
        change ω₀.flat z v w + s • η.flat z v w = ω₀.flat z v w
        rw [SmoothTwoForm.flat_apply η, SmoothBundleForm.eval₂_apply, Submodule.coe_sub,
          Pi.sub_apply, hω_K₀ z hz, sub_self]
        change ω₀.flat z v w + s • (0 : ℝ) = ω₀.flat z v w; rw [smul_zero, add_zero]
    change (ω₀.flat z + s • η.flat z).IsInvertible
    rw [h0]; exact hω₀.isNondegenerate.isInvertible_flat z
  obtain ⟨U_time, W₁, _, hW₁_open, hIcc_Ut, hK₀_W₁, hprod_S⟩ :=
    generalized_tube_lemma isCompact_Icc hK₀ (isOpen_setOf_isInvertible_flat_interp ω₀ η) hprod_sub
  have hW₁_inv (t : ℝ) (z : M) (hz : z ∈ W₁) : (ω₀.flat z + τ t • η.flat z).IsInvertible :=
    show (τ t, z) ∈ S_inv from hprod_S ⟨hIcc_Ut (hτ_mem t), hz⟩
  obtain ⟨K₁, hK₁_comp, hK₀_intK₁, hK₁_W₁⟩ := exists_compact_between hK₀ hW₁_open hK₀_W₁
  obtain ⟨K₂, hK₂_comp, hK₁_intK₂, hK₂_W₁⟩ := exists_compact_between hK₁_comp hW₁_open hK₁_W₁
  let U₁ : Set M := interior K₁
  obtain ⟨χ, hχ_smooth, -, hχ_tsupp, hχ_one⟩ :=
    hK₁_comp.isClosed.exists_contMDiff_tsupport_subset_eq_one_iff (I := I) isOpen_interior hK₁_intK₂
  let Y : ℝ → (z : M) → TangentSpace I z := fun t z ↦
    -(χ z • ((ω₀.flat z + τ t • η.flat z).inverse (SmoothForm.degreeOneEquiv β z)))
  have hY_smooth : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M)) :=
    contMDiff_moser_vectorField ω₀ η β hτ_smooth hχ_smooth
      (hχ_tsupp.trans (interior_subset.trans hK₂_W₁)) hW₁_inv
  have hc : IsCompleteVectorField (timeDependentSuspensionField Y) :=
    isCompleteVectorField_timeDependentSuspensionField (hY_smooth.of_le (by simp)) hK₂_comp
      fun t z hz ↦ by
        simp [Y, image_eq_zero_of_notMem_tsupport fun hm ↦ hz (interior_subset (hχ_tsupp hm))]
  have hflow_K₀ (t : ℝ) {z : M} (hz : z ∈ K₀) : timeDependentFlowOf Y 0 t z = z :=
    timeDependentFlowOf_eq_self_of_forall_eq_zero (hY_smooth.of_le (by simp))
      (fun _ ↦ by
        have hβ0 : SmoothForm.degreeOneEquiv β z = 0 := by ext v; simp [hβ_K₀ z hz]
        simp [Y, hβ0]) 0 t
  have hflow_good_open : IsOpen {q : ℝ × M | timeDependentFlowOf Y 0 q.1 q.2 ∈ U₁} :=
    isOpen_interior.preimage <| (contMDiff_timeDependentFlowOf hc (n := 1) le_rfl
      (hY_smooth.of_le (by simp))).continuous.comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  let U_set : Set M := {z | ∀ t ∈ Icc (-1 / 8 : ℝ) (9 / 8), timeDependentFlowOf Y 0 t z ∈ U₁}
  have hU_open : IsOpen U_set := by
    rw [isOpen_iff_mem_nhds]; intro z₀ hz₀
    obtain ⟨_, W_z, _, hWz_open, hIcc_sub, hz₀_Wz, hprod_good⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hflow_good_open
        (by rintro ⟨t, _⟩ ⟨ht, rfl⟩; exact hz₀ t ht)
    exact Filter.mem_of_superset (hWz_open.mem_nhds (hz₀_Wz rfl)) fun z hz t ht ↦
      show (t, z) ∈ {q : ℝ × M | timeDependentFlowOf Y 0 q.1 q.2 ∈ U₁} from
        hprod_good ⟨hIcc_sub ht, hz⟩
  have hmoser_eq : ∀ z ∈ U_set, mpullback I I (timeDependentFlowOf Y 0 1) ω₁.1 z = ω₀.1 z := by
    intro z hz
    let P : ℝ → E [⋀^Fin 2]→L[ℝ] ℝ := fun u ↦
      mpullback I I (timeDependentFlowOf Y 0 u) (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk u) Ω.1) z
    have hP_deriv (t : ℝ) (ht : t ∈ Ioo (-1 / 8 : ℝ) (9 / 8)) : HasDerivAt P 0 t := by
      refine (hasDerivAt_mpullback_timeDependentFlowOf_mpullback_prodMk
        (hY_smooth.of_le (by simp)) (s := 0) (t := t) (x := z)
        (by rw [timeDependentFlowDomain_eq_univ hc]; exact mem_univ _)
        (Ω.contMDiff _ |>.of_le (by simp))).congr_deriv ?_
      set w := timeDependentFlowOf Y 0 t z
      have htime : mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
          (mlieDerivForm (fun _ : ℝ × M ↦ ((1 : ℝ), (0 : E))) Ω.1) w = η.1 w := by
        let a : E [⋀^Fin 2]→L[ℝ] ℝ := ω₀.1 w; let b : E [⋀^Fin 2]→L[ℝ] ℝ := η.1 w
        refine (hasDerivAt_mpullback_prodMk t w (Ω.mdifferentiableAt (t, w))).unique ?_
        have hev : (fun u ↦ (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk u) Ω.1 w :
            E [⋀^Fin 2]→L[ℝ] ℝ)) =ᶠ[𝓝 t] fun u ↦ a + u • b := by
          filter_upwards [isOpen_Ioo.mem_nhds
            (⟨by linarith [ht.1], by linarith [ht.2]⟩ : t ∈ Ioo (-1 / 4 : ℝ) (5 / 4))] with u hu
          have hslice_u := congrFun (congrArg Subtype.val (hω_slice_eq u)) w
          rw [SmoothForm.coe_mpullback] at hslice_u
          rw [hslice_u, hτ_id u ⟨hu.1.le, hu.2.le⟩]; rfl
        exact (((hasDerivAt_id t).smul_const b).const_add a |>.congr_deriv
          (one_smul ℝ b)).congr_of_eventuallyEq hev
      have hlie : mlieDerivForm (Y t)
          (mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) Ω.1) w = -η.1 w := by
        rw [← SmoothForm.coe_mpullback (Prod.mk t) (hsl t) Ω,
          SmoothForm.mlieDerivForm_eq_mextDeriv_interior
            ((hY_smooth.comp (hsl t)).mdifferentiable (by simp)) (hω_slice_closed t)]
        have hint_ev : ∀ᶠ y in 𝓝 w, RoughForm.interior (Y t) (ω_slice t).1 y = (-β.1) y := by
          filter_upwards [isOpen_interior.mem_nhds (hz t ⟨ht.1.le, ht.2.le⟩)] with y hy
          have hy_K₁ : y ∈ K₁ := interior_subset hy
          ext v; rw [RoughForm.interior_apply, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
            show Matrix.vecCons (Y t y) v = ![Y t y, v 0] by funext i; fin_cases i <;> rfl,
            ← SmoothBundleForm.eval₂_apply (ω_slice t) y (Y t y) (v 0), ← SmoothTwoForm.flat_apply]
          have hYt_y : Y t y =
              -((ω₀.flat y + τ t • η.flat y).inverse (SmoothForm.degreeOneEquiv β y)) := by
            simp [Y, (hχ_one y).mp hy_K₁]
          conv_rhs => rw [show v = ![v 0] by funext i; fin_cases i; rfl]
          rw [hω_slice_eq t, flat_add_smul, hYt_y, map_neg, neg_apply,
            (hW₁_inv t y (hK₁_W₁ hy_K₁)).self_apply_inverse,
            SmoothForm.degreeOneEquiv_apply_apply_vec]
        rw [mextDeriv_congr_of_eventuallyEq hint_ev, mextDeriv_neg, hdβ]; rfl
      ext v; rw [mpullback_apply, Pi.add_apply, htime, hlie, add_neg_cancel]; rfl
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht ↦ (hP_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hP_deriv t ht).deriv) (show (1 : ℝ) ∈ Ioo (-1 / 8) (9 / 8) by norm_num)
      (show (0 : ℝ) ∈ Ioo (-1 / 8) (9 / 8) by norm_num)
    have hP1 : P 1 = mpullback I I (timeDependentFlowOf Y 0 1) ω₁.1 z := by
      have h1 : (ω_slice 1).1 = ω₁.1 := by
        rw [hω_slice_eq 1, hτ_id 1 ⟨by norm_num, by norm_num⟩, one_smul]; simp [η]
      dsimp only [P]; rw [← SmoothForm.coe_mpullback (Prod.mk 1) (hsl 1) Ω, h1]
    have hP0 : P 0 = ω₀.1 z := by
      have h0 : (ω_slice 0).1 = ω₀.1 := by
        rw [hω_slice_eq 0, hτ_id 0 ⟨by norm_num, by norm_num⟩, zero_smul, add_zero]
      have hid : timeDependentFlowOf Y 0 0 = id := funext (timeDependentFlowOf_self Y 0)
      dsimp only [P]; rw [← SmoothForm.coe_mpullback (Prod.mk 0) (hsl 0) Ω, h0]
      exact (congrArg (fun f ↦ (mpullback I I f ω₀.1 z : E [⋀^Fin 2]→L[ℝ] ℝ)) hid).trans
        (congrFun (mpullback_id ω₀.1) z)
    exact hP1.symm.trans (hconst.trans hP0)
  refine ⟨⟨U_set, hU_open⟩, timeDependentFlowDiffeomorph hc (by simp) hY_smooth 0 1,
    fun z hz t _ ↦ by rw [hflow_K₀ t hz]; exact hK₀_intK₁ hz,
    fun z hz ↦ (timeDependentFlowDiffeomorph_apply hc (by simp) hY_smooth 0 1 z).trans
      (hflow_K₀ 1 hz), fun z hz ↦ ?_⟩
  rw [show ⇑(timeDependentFlowDiffeomorph hc (by simp) hY_smooth 0 1) = timeDependentFlowOf Y 0 1
    from funext (timeDependentFlowDiffeomorph_apply hc (by simp) hY_smooth 0 1)]
  exact hmoser_eq z hz

end GeneralMoser

private theorem exists_weinstein_relative_moser
    {EL HL L : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
    [TopologicalSpace HL] {JL : ModelWithCorners ℝ EL HL} [JL.Boundaryless]
    [TopologicalSpace L] [ChartedSpace HL L] [IsManifold JL ∞ L] [CompactSpace L]
    [T2Space (CotangentBundle JL L)] [SecondCountableTopology (CotangentBundle JL L)]
    (ω₁ : SmoothTwoForm JC[JL, EL] (CotangentBundle JL L)) (hω₁_closed : ω₁.IsClosed)
    (hω₁_ζ₀ : ∀ x : L,
      ω₁.1 (ζ₀[EL, JL, L] x) = (CotangentBundle.symplecticForm JL L).1 (ζ₀[EL, JL, L] x)) :
    ∃ (U : Opens (CotangentBundle JL L))
      (Φ : CotangentBundle JL L ≃ₘ⟮JC[JL, EL], JC[JL, EL]⟯ CotangentBundle JL L),
      (∀ x : L, ζ₀[EL, JL, L] x ∈ U) ∧ (∀ x : L, Φ (ζ₀[EL, JL, L] x) = ζ₀[EL, JL, L] x) ∧
      ∀ z ∈ U, mpullback JC[JL, EL] JC[JL, EL] Φ ω₁.1 z =
        (CotangentBundle.symplecticForm JL L).1 z := by
  have : IsManifold JL 2 L := .of_le (n := ∞) (by simp)
  have : IsManifold JC[JL, EL] 1 (CotangentBundle JL L) := .of_le (n := ∞) (by simp)
  let ω₀ : SmoothTwoForm JC[JL, EL] (CotangentBundle JL L) := CotangentBundle.symplecticForm JL L
  have hω₀_symp : ω₀.IsSymplectic := CotangentBundle.isSymplectic_symplecticForm
  let η : SmoothTwoForm JC[JL, EL] (CotangentBundle JL L) := ω₁ - ω₀
  have hη_closed : mextDeriv η.1 = 0 :=
    (SmoothForm.isClosed_def η).mp (hω₁_closed.sub hω₀_symp.isClosed)
  have hη_pull_ζ₀ : mpullback JL JC[JL, EL] ζ₀[EL, JL, L] η.1 = 0 := by
    funext x; ext v; rw [mpullback_apply, Submodule.coe_sub, Pi.sub_apply, hω₁_ζ₀ x, sub_self]; rfl
  have : IsManifold JL (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) L := .of_le (n := ∞) (by simp)
  have : ContMDiffVectorBundle (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) (EL →L[ℝ] ℝ)
      (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) JL := .of_le (n := ∞) (by simp)
  let β : SmoothForm JC[JL, EL] (CotangentBundle JL L) ℝ 1 :=
    ⟨vectorBundlePoincareHomotopy η.1,
      (η.isSmoothForm.vectorBundlePoincareHomotopy (r := (⊤ : ℕ∞))).mem_smoothBundleForms⟩
  have hdβ : mextDeriv β.1 = ω₁.1 - ω₀.1 :=
    mextDeriv_vectorBundlePoincareHomotopy_of_mpullback_zeroSection_eq_zero
      (η.isSmoothForm.of_le (by simp)) hη_closed hη_pull_ζ₀
  have hζ₀_comp : IsCompact (range ζ₀[EL, JL, L]) :=
    isCompact_range (contMDiff_zeroSection ℝ (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ)
      (IB := JL) (n := ∞)).continuous
  obtain ⟨U, Φ, hK₀_U, hΦ_K₀, hmoser_eq⟩ := exists_relative_moser_of_primitive hω₀_symp hω₁_closed
    hζ₀_comp (by rintro _ ⟨x, rfl⟩; exact hω₁_ζ₀ x) β hdβ
    (by rintro _ ⟨x, rfl⟩; exact vectorBundlePoincareHomotopy_zeroSection η.1 x)
  exact ⟨U, Φ, fun x ↦ hK₀_U ⟨x, rfl⟩, fun x ↦ hΦ_K₀ _ ⟨x, rfl⟩, hmoser_eq⟩

section TubularAux

variable {E H M EL HL L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [TopologicalSpace HL]
  {JL : ModelWithCorners ℝ EL HL} [JL.Boundaryless] [TopologicalSpace L] [ChartedSpace HL L]
  [IsManifold JL ∞ L] [Nonempty L]

omit [JL.Boundaryless] in
private theorem exists_weinstein_normal_exp {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {f : L → M} (hf : hσ.isNondegenerate.IsLagrangianEmbedding JL f) :
    ∃ (D_cot : Set (CotangentBundle JL L)) (E_cot : CotangentBundle JL L → M),
      IsOpen D_cot ∧ (∀ x : L, ζ₀[EL, JL, L] x ∈ D_cot) ∧
      ContMDiffOn JC[JL, EL] I ∞ E_cot D_cot ∧ (∀ x : L, E_cot (ζ₀[EL, JL, L] x) = f x) ∧
      ∀ (x : L) (v₁ v₂ : TangentSpace JC[JL, EL] (ζ₀[EL, JL, L] x)),
        σ.eval₂ (f x) (mfderiv JC[JL, EL] I E_cot (ζ₀[EL, JL, L] x) v₁)
          (mfderiv JC[JL, EL] I E_cot (ζ₀[EL, JL, L] x) v₂) =
          (CotangentBundle.symplecticForm JL L).eval₂ (ζ₀[EL, JL, L] x) v₁ v₂ := by
  obtain ⟨x_arb⟩ := ‹Nonempty L›
  have : IsManifold JL 2 L := .of_le (n := ∞) (by simp)
  have : IsManifold JC[JL, EL] 1 (CotangentBundle JL L) := .of_le (n := ∞) (by simp)
  have : Nonempty M := ⟨f x_arb⟩; have : T2Space L := hf.isEmbedding.t2Space
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨J_M, hJ⟩ := hσ.isNondegenerate.exists_compatible
  obtain ⟨g_M⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g_M.toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle g_M
  have : ∀ x : L, IsNormableSpace ℝ (TangentSpace JL x) :=
    fun x ↦ instIsNormableSpaceTangentSpace JL x
  let ϕ' : ∀ x : L, TangentSpace JL x →L[ℝ] (TangentSpace JL x →L[ℝ] ℝ) := fun x ↦
    (ContinuousLinearMap.compL ℝ (TangentSpace JL x) (TangentSpace I (f x)) ℝ).flip
      (mfderiv JL I f x) ∘L (-(σ.flat (f x))) ∘L (J_M.toEndomorphism (f x)) ∘L (mfderiv JL I f x)
  have hϕ'_apply (x : L) (w u : TangentSpace JL x) :
      ϕ' x w u = σ.eval₂ (f x) (mfderiv JL I f x u) (J_M (f x) (mfderiv JL I f x w)) := by
    simp only [ϕ', ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.compL_apply, neg_apply, SmoothTwoForm.flat_apply]
    simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply] using
      (hσ.isNondegenerate.symplecticFormAt (f x)).neg_eq
        (J_M (f x) (mfderiv JL I f x w)) (mfderiv JL I f x u)
  have hϕ'_bij (x : L) : Bijective (ϕ' x) := by
    let ϕ'_EL : EL →L[ℝ] EL →L[ℝ] ℝ := ϕ' x
    refine (ContinuousLinearMap.isInvertible_of_pos (L := ϕ'_EL) fun w hw ↦ ?_).bijective
    change 0 < ϕ' x w w; rw [hϕ'_apply x w w]
    simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply] using
      (hσ.isNondegenerate.compatible_iff.mp hJ (f x)).tames _ fun h0 ↦
        hw (hf.isImmersion.mfderiv_injective (by simp) x (h0.trans (map_zero _).symm))
  let e_ϕ : ∀ x : L, TangentSpace JL x ≃L[ℝ] (TangentSpace JL x →L[ℝ] ℝ) := fun x ↦
    (LinearEquiv.ofBijective (ϕ' x).toLinearMap (hϕ'_bij x)).toContinuousLinearEquiv
  have he_ϕ_smooth : ContMDiff JL.tangent JC[JL, EL] ∞ (fun p : TangentBundle JL L ↦
      (⟨p.proj, (e_ϕ p.proj p.2 : TangentSpace JL p.proj →L[ℝ] ℝ)⟩ : CotangentBundle JL L)) := by
    have hj := J_M.contMDiff_apply (hf.isImmersion.contMDiff.contMDiff_tangentMap (m := ∞)
      (by simp))
    have hflat_along : ContMDiff JL.tangent (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
        (fun p : TangentBundle JL L ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          (f p.proj) ((-σ).flat (f p.proj))) :=
      (-σ).contMDiff_flat.comp
        (hf.isImmersion.contMDiff.comp (Bundle.contMDiff_proj (F := EL) (TangentSpace JL)))
    refine (CotangentBundle.contMDiff_mk_comp_mfderiv (f := f)
      (g := fun p : TangentBundle JL L ↦ p.proj) (fun _ ↦ rfl) (hflat_along.clm_bundle_apply hj)
      (Bundle.contMDiff_proj (F := EL) (TangentSpace JL))
      hf.isImmersion.contMDiff (by simp)).congr fun p ↦ ?_
    congr 1; exact ContinuousLinearMap.ext fun _ ↦ by
      simp [e_ϕ, ϕ', SmoothTwoForm.flat_apply, SmoothBundleForm.eval₂_apply]
  let Φ_bundle := bundleDiffeomorph e_ϕ he_ϕ_smooth
  let ν : ∀ x : L, (TangentSpace JL x →L[ℝ] ℝ) →L[ℝ] TangentSpace I (f x) := fun x ↦
    (J_M.toEndomorphism (f x)).comp ((mfderiv JL I f x).comp (e_ϕ x).symm.toContinuousLinearMap)
  have hν_smooth : ContMDiff JC[JL, EL] I.tangent ∞
      (fun z : CotangentBundle JL L ↦ (⟨f z.proj, ν z.proj z.2⟩ : TangentBundle I M)) :=
    (J_M.contMDiff_apply ((hf.isImmersion.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
      Φ_bundle.symm.contMDiff)).congr fun z ↦ by
      dsimp only [Function.comp_apply, Φ_bundle]; rw [bundleDiffeomorph_symm_apply]; rfl
  have hσ_df_df (x : L) (u₁ u₂ : TangentSpace JL x) :
      σ.eval₂ (f x) (mfderiv JL I f x u₁) (mfderiv JL I f x u₂) = 0 :=
    SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mp hf.isLagrangianMap.isIsotropicMap x u₁ u₂
  have hσ_df_ν (x : L) (u : TangentSpace JL x) (α : TangentSpace JL x →L[ℝ] ℝ) :
      σ.eval₂ (f x) (mfderiv JL I f x u) (ν x α) = α u := by
    have h1 := (hϕ'_apply x ((e_ϕ x).symm α) u).symm
    change _ = (e_ϕ x ((e_ϕ x).symm α)) u at h1; rwa [(e_ϕ x).apply_symm_apply α] at h1
  have hσ_ν_ν (x : L) (α₁ α₂ : TangentSpace JL x →L[ℝ] ℝ) :
      σ.eval₂ (f x) (ν x α₁) (ν x α₂) = 0 := by
    have hinv := (hσ.isNondegenerate.compatible_iff.mp hJ (f x)).invariant_apply
      (mfderiv JL I f x ((e_ϕ x).symm α₁)) (mfderiv JL I f x ((e_ϕ x).symm α₂))
    simp only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at hinv
    exact hinv.trans (hσ_df_df x _ _)
  let D_cot : Set (CotangentBundle JL L) :=
    {z | ν z.proj z.2 ∈ TauCeti.Manifold.expDomain I M (f z.proj)}
  have hD_open : IsOpen D_cot :=
    TauCeti.Manifold.isOpen_setOfPred_mem_expDomain.preimage hν_smooth.continuous
  have hζ₀_D (x : L) : ζ₀[EL, JL, L] x ∈ D_cot := by simp [D_cot, zeroSection, map_zero]
  let E_cot : CotangentBundle JL L → M := fun z ↦
    TauCeti.Manifold.riemannianExp I M (f z.proj) (ν z.proj z.2)
  have hE_smooth : ContMDiffOn JC[JL, EL] I ∞ E_cot D_cot :=
    TauCeti.Manifold.contMDiffOn_riemannianExp_tangentBundle.comp hν_smooth.contMDiffOn fun _ h ↦ h
  have hE_ζ₀ (x : L) : E_cot (ζ₀[EL, JL, L] x) = f x := by
    simp [E_cot, zeroSection, map_zero, TauCeti.Manifold.riemannianExp_zero]
  have hdE_ζ₀ (x : L) (u : TangentSpace JL x) (α : TangentSpace JL x →L[ℝ] ℝ) :
      mfderiv JC[JL, EL] I E_cot (ζ₀[EL, JL, L] x)
        ((TauCeti.Bundle.zeroSectionTangentEquiv (I := JL) x).symm (u, α)) =
        mfderiv JL I f x u + ν x α := by
    let eqv := TauCeti.Bundle.zeroSectionTangentEquiv (I := JL) (F := EL →L[ℝ] ℝ)
      (V := fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) x
    have hE_diff : MDifferentiableAt JC[JL, EL] I E_cot (ζ₀[EL, JL, L] x) :=
      (hE_smooth.contMDiffAt (hD_open.mem_nhds (hζ₀_D x))).mdifferentiableAt (by simp)
    rw [TauCeti.Bundle.zeroSectionTangentEquiv_symm_eq, map_add]; congr 1
    · rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp x hE_diff
        ((contMDiff_zeroSection ℝ (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ)).mdifferentiable
          one_ne_zero x), show E_cot ∘ ζ₀[EL, JL, L] = f from funext hE_ζ₀]; rfl
    · let γ : ℝ → CotangentBundle JL L := fun t ↦ ⟨x, t • α⟩
      have hγ0 : γ 0 = ζ₀[EL, JL, L] x := by simp [γ, zeroSection]
      have hcurve : MDifferentiableAt 𝓘(ℝ) JC[JL, EL] γ 0 :=
        (TotalSpace.hasMFDerivAt_smul_curve (⟨x, α⟩ : CotangentBundle JL L)
          (hasDerivAt_id' 0)).mdifferentiableAt
      have h1 : mfderiv JC[JL, EL] I E_cot (ζ₀[EL, JL, L] x) (eqv.symm (0, α)) =
          mfderiv JC[JL, EL] I E_cot (γ 0) (mfderiv 𝓘(ℝ) JC[JL, EL] γ 0 1) :=
        congr_arg₂ (fun (z : CotangentBundle JL L) (q : EL × (EL →L[ℝ] ℝ)) ↦
          (mfderiv JC[JL, EL] I E_cot z : EL × (EL →L[ℝ] ℝ) →L[ℝ] E) q) hγ0.symm
          (TauCeti.Bundle.zeroSectionTangentEquiv_symm_inr (I := JL) (F := EL →L[ℝ] ℝ)
            (V := fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) x α)
      rw [h1, ← ContinuousLinearMap.comp_apply, ← mfderiv_comp 0 (hγ0.symm ▸ hE_diff) hcurve,
        show E_cot ∘ γ = (TauCeti.Manifold.riemannianExp I M (f x) ∘ fun t : ℝ ↦ t • ν x α) by
          funext t; simp [E_cot, γ, map_smul]]
      have hexp_d : MDifferentiableAt 𝓘(ℝ, TangentSpace I (f x)) I
          (TauCeti.Manifold.riemannianExp I M (f x)) 0 :=
        (TauCeti.Manifold.contMDiffAt_riemannianExp
          (TauCeti.Manifold.zero_mem_expDomain (f x))).mdifferentiableAt (by simp)
      have hlin_d : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, TangentSpace I (f x)) (fun t : ℝ ↦ t • ν x α) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight (ν x α)) := by
        have h := ((hasDerivAt_id (0 : ℝ)).smul_const (ν x α)).hasFDerivAt
        rw [one_smul] at h; exact hasMFDerivAt_iff_hasFDerivAt.2 h
      have h0_ν : (0 : ℝ) • ν x α = 0 := zero_smul ℝ (ν x α)
      have hcomp := ((h0_ν.symm ▸ hexp_d.hasMFDerivAt).comp (0 : ℝ) hlin_d).mfderiv
      have hc1 := (DFunLike.congr_fun hcomp (1 : ℝ)).trans <|
        congr_arg (mfderiv 𝓘(ℝ, TangentSpace I (f x)) I
          (TauCeti.Manifold.riemannianExp I M (f x)) ((0 : ℝ) • ν x α))
          (ContinuousLinearMap.smulRight_apply.trans (one_smul ℝ (ν x α)))
      have hc2 := congr_arg (fun v ↦ (mfderiv 𝓘(ℝ, TangentSpace I (f x)) I
        (TauCeti.Manifold.riemannianExp I M (f x)) v : TangentSpace I (f x) →L[ℝ] E) (ν x α)) h0_ν
      exact hc1.trans (hc2.trans (TauCeti.Manifold.mfderiv_riemannianExp_apply_zero (f x) (ν x α)))
  refine ⟨D_cot, E_cot, hD_open, hζ₀_D, hE_smooth, hE_ζ₀, fun x v₁ v₂ ↦ ?_⟩
  let eqv := TauCeti.Bundle.zeroSectionTangentEquiv (I := JL) (F := EL →L[ℝ] ℝ)
    (V := fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) x
  obtain ⟨⟨u₁, α₁⟩, rfl⟩ := eqv.symm.surjective v₁; obtain ⟨⟨u₂, α₂⟩, rfl⟩ := eqv.symm.surjective v₂
  rw [hdE_ζ₀ x u₁ α₁, hdE_ζ₀ x u₂ α₂, CotangentBundle.eval₂_symplecticForm,
    strongDualCotangentSymplecticForm_zeroSectionTangentEquiv_symm JL]
  have hbilin : σ.eval₂ (f x) (mfderiv JL I f x u₁ + ν x α₁) (mfderiv JL I f x u₂ + ν x α₂) =
      σ.eval₂ (f x) (mfderiv JL I f x u₁) (mfderiv JL I f x u₂) +
      σ.eval₂ (f x) (mfderiv JL I f x u₁) (ν x α₂) + σ.eval₂ (f x) (ν x α₁) (mfderiv JL I f x u₂) +
      σ.eval₂ (f x) (ν x α₁) (ν x α₂) := by
    simp only [← SmoothTwoForm.flat_apply, map_add, add_apply]; abel
  have hskew : σ.eval₂ (f x) (ν x α₁) (mfderiv JL I f x u₂) =
      -σ.eval₂ (f x) (mfderiv JL I f x u₂) (ν x α₁) := by
    simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply] using
      ((hσ.isNondegenerate.symplecticFormAt (f x)).neg_eq (mfderiv JL I f x u₂) (ν x α₁)).symm
  rw [hbilin, hσ_df_df, hσ_df_ν, hskew, hσ_df_ν, hσ_ν_ν]; ring

private theorem exists_weinstein_tubular_diffeomorph [CompactSpace L]
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {f : L → M} (hf : hσ.isNondegenerate.IsLagrangianEmbedding JL f) :
    ∃ (W_open : Opens M) (Θ : CotangentBundle JL L ≃ₘ⟮JC[JL, EL], I⟯ W_open),
      (∀ x : L, (Θ (ζ₀[EL, JL, L] x) : M) = f x) ∧
      ∀ x : L, (SmoothForm.mpullback ((Subtype.val : W_open → M) ∘ Θ)
        (contMDiff_subtype_val.comp Θ.contMDiff) σ).1 (ζ₀[EL, JL, L] x) =
        (CotangentBundle.symplecticForm JL L).1 (ζ₀[EL, JL, L] x) := by
  obtain ⟨x_arb⟩ := ‹Nonempty L›; have : Nonempty (CotangentBundle JL L) := ⟨ζ₀[EL, JL, L] x_arb⟩
  have : IsManifold JL 2 L := .of_le (n := ∞) (by simp)
  have : IsManifold JC[JL, EL] 1 (CotangentBundle JL L) := .of_le (n := ∞) (by simp)
  have : T2Space L := hf.isEmbedding.t2Space; have : LocallyCompactSpace H := I.locallyCompactSpace
  have : SecondCountableTopology L := hf.isEmbedding.isInducing.secondCountableTopology
  have : T2Space (CotangentBundle JL L) := FiberBundle.t2Space_totalSpace (F := EL →L[ℝ] ℝ)
  have : SecondCountableTopology (CotangentBundle JL L) :=
    secondCountableTopology_cotangentBundle_of_compact JL
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  have : MetrizableSpace M := Manifold.metrizableSpace I M
  have : LocallyCompactSpace HL := JL.locallyCompactSpace
  have : LocallyCompactSpace (ModelProd HL (EL →L[ℝ] ℝ)) :=
    @Prod.locallyCompactSpace HL (EL →L[ℝ] ℝ) _ _ _ _
  have : LocallyCompactSpace (CotangentBundle JL L) :=
    ChartedSpace.locallyCompactSpace (ModelProd HL (EL →L[ℝ] ℝ)) (CotangentBundle JL L)
  have : SigmaCompactSpace (CotangentBundle JL L) :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  have : MetrizableSpace (CotangentBundle JL L) :=
    Manifold.metrizableSpace JC[JL, EL] (CotangentBundle JL L)
  have hdim : 2 * finrank ℝ EL = finrank ℝ E :=
    hf.isLagrangianMap.two_mul_finrank (hf.isImmersion.mfderiv_injective (by simp) x_arb)
  obtain ⟨D_cot, E_cot, hD_open, hζ₀_D, hE_smooth, hE_ζ₀, hdE_pull⟩ :=
    exists_weinstein_normal_exp hσ hf
  have hloc_at (x : L) : IsLocalDiffeomorphAt JC[JL, EL] I ∞ E_cot (ζ₀[EL, JL, L] x) := by
    have hinj : Injective (mfderiv JC[JL, EL] I E_cot (ζ₀[EL, JL, L] x)) :=
      fun v₁ v₂ hv ↦ sub_eq_zero.mp <| SmoothTwoForm.isNondegenerate_iff_separatingLeft.1
        (CotangentBundle.isSymplectic_symplecticForm (I := JL) (M := L)).isNondegenerate
        (ζ₀[EL, JL, L] x) (v₁ - v₂) fun w ↦ by
        rw [← SmoothTwoForm.flat_apply, map_sub, sub_apply, SmoothTwoForm.flat_apply,
          SmoothTwoForm.flat_apply, ← hdE_pull x v₁ w, ← hdE_pull x v₂ w, hv, sub_self]
    exact TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv hE_smooth hD_open (hζ₀_D x)
      BoundarylessManifold.isInteriorPoint (by simp) hinj
      (by rw [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq, ← two_mul, hdim])
  have hlocal_on : IsLocalDiffeomorphOn JC[JL, EL] I ∞ E_cot
      (D_cot ∩ {z | IsLocalDiffeomorphAt JC[JL, EL] I ∞ E_cot z}) := fun z ↦ z.2.2
  obtain ⟨Φ_tub, hζ₀_tub, _, _, htub_coe⟩ :=
    hlocal_on.exists_partialDiffeomorph_near_section (s := ζ₀[EL, JL, L])
      (hD_open.inter (isOpen_iff_eventually.mpr fun _ hz ↦ hz.eventually))
      (by rintro _ ⟨x, rfl⟩; exact ⟨hζ₀_D x, hloc_at x⟩)
      (contMDiff_zeroSection ℝ (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ)
        (IB := JL) (n := ∞)).continuous
      TotalSpace.proj (FiberBundle.continuous_proj _ _) (fun _ ↦ rfl)
      (by rw [show E_cot ∘ ζ₀[EL, JL, L] = f from funext hE_ζ₀]; exact hf.isEmbedding.isInducing)
  obtain ⟨R₁, hR₁_src, hR₁_tgt, hR₁_ζ₀, hdR₁⟩ :=
    exists_radial_partialDiffeomorph_subset_zeroSection JL
      (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) Φ_tub.open_source (fun x ↦ hζ₀_tub ⟨x, rfl⟩)
  let Θ_part := R₁.trans Φ_tub
  have hΘ_src : Θ_part.source = univ := by
    change (R₁.toPartialEquiv.trans Φ_tub.toPartialEquiv).source = univ
    rw [PartialEquiv.trans_source, hR₁_src, univ_inter, eq_univ_iff_forall]
    exact fun z ↦ hR₁_tgt (R₁.map_source (by rw [hR₁_src]; trivial))
  let W_open : Opens M := ⟨Θ_part.target, Θ_part.open_target⟩
  let toW : CotangentBundle JL L → W_open :=
    fun z ↦ ⟨Θ_part z, Θ_part.map_source (by rw [hΘ_src]; trivial)⟩
  let Θ_clean : CotangentBundle JL L ≃ₘ⟮JC[JL, EL], I⟯ W_open :=
    { toFun := toW, invFun := fun y ↦ Θ_part.toPartialEquiv.symm y.1
      left_inv := fun z ↦ Θ_part.left_inv (by rw [hΘ_src]; trivial)
      right_inv := fun y ↦ Subtype.ext (Θ_part.right_inv y.2)
      contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff W_open toW).mp
        (by rw [show (Subtype.val : W_open → M) ∘ toW = ⇑Θ_part from rfl, ← contMDiffOn_univ,
          ← hΘ_src]; exact Θ_part.contMDiffOn_toFun)
      contMDiff_invFun := Θ_part.contMDiffOn_invFun.comp_contMDiff contMDiff_subtype_val (·.2) }
  have hΘ_val (z : CotangentBundle JL L) : (Θ_clean z : M) = E_cot (R₁ z) := by
    change Φ_tub.toPartialEquiv (R₁ z) = E_cot (R₁ z); rw [htub_coe]
  have hΘ_ζ₀ (x : L) : (Θ_clean (ζ₀[EL, JL, L] x) : M) = f x := by rw [hΘ_val, hR₁_ζ₀ x, hE_ζ₀]
  refine ⟨W_open, Θ_clean, hΘ_ζ₀, fun x ↦ ?_⟩
  have hR_smooth : ContMDiff JC[JL, EL] JC[JL, EL] ∞ R₁ := by
    rw [← contMDiffOn_univ, ← hR₁_src]; exact R₁.contMDiffOn_toFun
  have h_eq_comp : (Subtype.val : W_open → M) ∘ Θ_clean = E_cot ∘ R₁ := funext hΘ_val
  have hE_diff_R : MDifferentiableAt JC[JL, EL] I E_cot (R₁ (ζ₀[EL, JL, L] x)) := by
    rw [hR₁_ζ₀ x]
    exact (hE_smooth.contMDiffAt (hD_open.mem_nhds (hζ₀_D x))).mdifferentiableAt (by simp)
  have hdΘ_apply (u : TangentSpace JC[JL, EL] (ζ₀[EL, JL, L] x)) :
      mfderiv JC[JL, EL] I ((Subtype.val : W_open → M) ∘ Θ_clean) (ζ₀[EL, JL, L] x) u =
        mfderiv JC[JL, EL] I E_cot (ζ₀[EL, JL, L] x) u := by
    have h0 := congr_arg (fun g : CotangentBundle JL L → M ↦
      id (α := E) (mfderiv JC[JL, EL] I g (ζ₀[EL, JL, L] x) u)) h_eq_comp
    have h1 : @Eq E (mfderiv JC[JL, EL] I (E_cot ∘ R₁) (ζ₀[EL, JL, L] x) u)
        (mfderiv JC[JL, EL] I E_cot (R₁ (ζ₀[EL, JL, L] x))
          (mfderiv JC[JL, EL] JC[JL, EL] R₁ (ζ₀[EL, JL, L] x) u)) :=
      DFunLike.congr_fun (mfderiv_comp (ζ₀[EL, JL, L] x) hE_diff_R
        (hR_smooth.mdifferentiableAt (by simp))) u
    have h2 : @Eq E (mfderiv JC[JL, EL] I E_cot (R₁ (ζ₀[EL, JL, L] x))
          (mfderiv JC[JL, EL] JC[JL, EL] R₁ (ζ₀[EL, JL, L] x) u))
        (mfderiv JC[JL, EL] I E_cot (R₁ (ζ₀[EL, JL, L] x)) u) :=
      congr_arg (mfderiv JC[JL, EL] I E_cot (R₁ (ζ₀[EL, JL, L] x))) (hdR₁ x u)
    have h3 := congr_arg (fun z : CotangentBundle JL L ↦
      id (α := E) (mfderiv JC[JL, EL] I E_cot z (id (α := EL × (EL →L[ℝ] ℝ)) u))) (hR₁_ζ₀ x)
    exact ((h0.trans h1).trans h2).trans h3
  ext v; rw [show v = ![v 0, v 1] by funext i; fin_cases i <;> rfl,
    SmoothForm.coe_mpullback, mpullback_apply]
  have hp := hdE_pull x (v 0) (v 1); simp only [SmoothBundleForm.eval₂_apply] at hp
  rw [← hp, show (fun i : Fin 2 ↦
      mfderiv JC[JL, EL] I ((Subtype.val : W_open → M) ∘ Θ_clean) (ζ₀[EL, JL, L] x)
        (![v 0, v 1] i)) =
      fun i ↦ tangentSpaceCast I (f x) (((Subtype.val : W_open → M) ∘ Θ_clean) (ζ₀[EL, JL, L] x))
        (![mfderiv JC[JL, EL] I E_cot (ζ₀[EL, JL, L] x) (v 0),
          mfderiv JC[JL, EL] I E_cot (ζ₀[EL, JL, L] x) (v 1)] i) by
    funext i; fin_cases i <;> · dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; exact (hdΘ_apply _).trans (congr_arg _ rfl)]
  exact (RoughForm.apply_tangentSpaceCast (hΘ_ζ₀ x).symm _).trans
    (SmoothBundleForm.eval₂_apply σ (f x) _ _).symm

end TubularAux
end Aux
end PaperLib.Symplectic

/-! ### 2. Weinstein's Lagrangian neighborhood theorem -/

namespace PaperLib.SmoothTwoForm

/-- **Weinstein's Lagrangian neighborhood theorem.**
Let $(M, \sigma)$ be a Hausdorff second-countable boundaryless finite-dimensional symplectic
manifold, and let $f \colon L \hookrightarrow M$ be a smooth Lagrangian embedding of a compact
boundaryless smooth manifold $L$. Then there exist open neighborhoods $U \subseteq T^* L$ of
$\zeta_0(L)$ and $V \subseteq M$ of $f(L)$ and a smooth diffeomorphism $\Psi \colon U \simeq V$
pulling $\sigma|_V$ back to $\omega_{\mathrm{can}}|_U$ with $\Psi \circ \zeta_0 = f$. -/
theorem IsSymplectic.exists_weinstein_lagrangian_neighborhood
    {E H M EL HL L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL] [TopologicalSpace HL]
    {JL : ModelWithCorners ℝ EL HL} [JL.Boundaryless] [TopologicalSpace L] [ChartedSpace HL L]
    [IsManifold JL ∞ L] [CompactSpace L] {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {f : L → M} (hf : hσ.isNondegenerate.IsLagrangianEmbedding JL f) :
    ∃ (U : Opens (CotangentBundle JL L)) (V : Opens M)
      (hU₀ : ∀ x : L, zeroSection (EL →L[ℝ] ℝ) (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) x ∈ U)
      (Ψ : U ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V),
      SmoothForm.mpullback Ψ Ψ.contMDiff
          (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtype_val σ) =
        SmoothForm.mpullback (Subtype.val : U → CotangentBundle JL L) contMDiff_subtype_val
          (CotangentBundle.symplecticForm JL L) ∧
      ∀ x : L,
        (Ψ ⟨zeroSection (EL →L[ℝ] ℝ) (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) x, hU₀ x⟩ : M) =
          f x := by
  by_cases hL_empty : IsEmpty L
  · have : IsEmpty (CotangentBundle JL L) := ⟨fun z ↦ hL_empty.false z.proj⟩
    have : IsEmpty (⊥ : Opens (CotangentBundle JL L)) := ⟨fun z ↦ z.2⟩
    have : IsEmpty (⊥ : Opens M) := ⟨fun z ↦ z.2⟩
    exact ⟨⊥, ⊥, isEmptyElim, ⟨Equiv.equivOfIsEmpty _ _, isEmptyElim, isEmptyElim⟩,
      SmoothBundleForm.ext isEmptyElim, isEmptyElim⟩
  have : Nonempty L := not_isEmpty_iff.mp hL_empty; have : T2Space L := hf.isEmbedding.t2Space
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold JL 2 L := .of_le (n := ∞) (by simp)
  have : IsManifold (JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ)) 1 (CotangentBundle JL L) :=
    .of_le (n := ∞) (by simp)
  obtain ⟨W_open, Θ_clean, hΘ_ζ₀, hω₁_ζ₀_comp⟩ :=
    Symplectic.exists_weinstein_tubular_diffeomorph hσ hf
  have : IsManifold I 1 W_open := .of_le (n := ∞) (by simp)
  have : T2Space (CotangentBundle JL L) := FiberBundle.t2Space_totalSpace (F := EL →L[ℝ] ℝ)
  have : SecondCountableTopology (CotangentBundle JL L) :=
    Θ_clean.toHomeomorph.isEmbedding.secondCountableTopology
  let ω₁ : SmoothTwoForm (JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ)) (CotangentBundle JL L) :=
    SmoothForm.mpullback Θ_clean Θ_clean.contMDiff
      (SmoothForm.mpullback (Subtype.val : W_open → M) contMDiff_subtype_val σ)
  have hω₁_eq_comp : ω₁ = SmoothForm.mpullback ((Subtype.val : W_open → M) ∘ Θ_clean)
      (contMDiff_subtype_val.comp Θ_clean.contMDiff) σ := SmoothForm.mpullback_mpullback _ _ _ _ σ
  have hω₁_closed : ω₁.IsClosed :=
    (hσ.isClosed.mpullback _ contMDiff_subtype_val).mpullback Θ_clean Θ_clean.contMDiff
  obtain ⟨U, Φ_moser, hU₀, hΦ_ζ₀, hmoser_eq⟩ := Symplectic.exists_weinstein_relative_moser ω₁
    hω₁_closed (fun x ↦ hω₁_eq_comp.symm ▸ hω₁_ζ₀_comp x)
  let Ξ : CotangentBundle JL L ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ W_open := Φ_moser.trans Θ_clean
  have hV_open : IsOpen (((Subtype.val : W_open → M) ∘ Ξ) '' (U : Set (CotangentBundle JL L))) := by
    rw [image_comp]; exact W_open.2.isOpenMap_subtype_val _ (Ξ.toHomeomorph.isOpenMap U U.2)
  let V : Opens M := ⟨((Subtype.val : W_open → M) ∘ Ξ) '' U, hV_open⟩
  have hV_sub_W : (V : Set M) ⊆ W_open := by rintro _ ⟨z, _, rfl⟩; exact (Ξ z).2
  let toV : U → V := fun z ↦ ⟨(Ξ z.1 : M), ⟨z.1, z.2, rfl⟩⟩
  let fromV : V → U := fun y ↦ ⟨Ξ.symm ⟨y.1, hV_sub_W y.2⟩, by
    obtain ⟨z, hz, hyz⟩ := y.2
    simpa [show (⟨y.1, hV_sub_W y.2⟩ : W_open) = Ξ z from Subtype.ext hyz.symm] using hz⟩
  let Ψ : U ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V :=
    { toFun := toV, invFun := fromV
      left_inv := fun z ↦ Subtype.ext (by simp [toV, fromV])
      right_inv := fun y ↦ Subtype.ext <| by
        dsimp only [toV, fromV]; exact congrArg Subtype.val (Ξ.apply_symm_apply ⟨y.1, hV_sub_W y.2⟩)
      contMDiff_toFun := (TauCeti.ContMDiff.subtypeVal_comp_iff V toV).mp
        ((contMDiff_subtype_val (U := W_open)).comp
          (Ξ.contMDiff.comp (contMDiff_subtype_val (U := U))))
      contMDiff_invFun := (TauCeti.ContMDiff.subtypeVal_comp_iff U fromV).mp <|
        Ξ.symm.contMDiff.comp <| (TauCeti.ContMDiff.subtypeVal_comp_iff W_open
          (fun y : V ↦ (⟨y.1, hV_sub_W y.2⟩ : W_open))).mp (contMDiff_subtype_val (U := V)) }
  have hΨ_val (z : U) : (Ψ z : M) = (Θ_clean (Φ_moser z.1) : M) := rfl
  refine ⟨U, V, hU₀, Ψ, ?_, fun x ↦ by rw [hΨ_val, hΦ_ζ₀ x, hΘ_ζ₀ x]⟩
  let g : CotangentBundle JL L → M := ((Subtype.val : W_open → M) ∘ ⇑Θ_clean) ∘ ⇑Φ_moser
  have hg : ContMDiff (JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ)) I ∞ g :=
    ((contMDiff_subtype_val (U := W_open)).comp Θ_clean.contMDiff).comp Φ_moser.contMDiff
  have hg_eq : SmoothForm.mpullback g hg σ =
      SmoothForm.mpullback Φ_moser Φ_moser.contMDiff ω₁ := by
    rw [hω₁_eq_comp, SmoothForm.mpullback_mpullback]
  have hcomp : SmoothForm.mpullback Ψ Ψ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtype_val σ) =
      SmoothForm.mpullback (Subtype.val : U → CotangentBundle JL L) contMDiff_subtype_val
        (SmoothForm.mpullback Φ_moser Φ_moser.contMDiff ω₁) :=
    (SmoothForm.mpullback_mpullback _ _ _ _ σ).trans <|
      (SmoothForm.mpullback_mpullback (Subtype.val : U → _) g contMDiff_subtype_val hg σ).symm
        |>.trans
          (congr_arg (SmoothForm.mpullback (Subtype.val : U → _) contMDiff_subtype_val) hg_eq)
  refine hcomp.trans <| Subtype.ext <|
    (SmoothForm.coe_mpullback _ _ _).trans (Eq.trans ?_ (SmoothForm.coe_mpullback _ _ _).symm)
  funext z; exact ContinuousAlternatingMap.ext fun v ↦
    (TauCeti.mpullback_apply _ _ z v).trans <|
      (DFunLike.congr_fun ((congrFun (SmoothForm.coe_mpullback _ _ ω₁) z.1).trans
        (hmoser_eq z.1 z.2)) _).trans (TauCeti.mpullback_apply _ _ z v).symm

end PaperLib.SmoothTwoForm

/-! ### 3. Nearby Lagrangian graphs and critical-point intersections -/

namespace PaperLib.Symplectic
section NearbyLagrangianGraphs

variable {E H M EL HL L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL] {JL : ModelWithCorners ℝ EL HL}
  [TopologicalSpace L] [ChartedSpace HL L] [IsManifold JL ∞ L]
  {U : Opens (CotangentBundle JL L)} {V : Opens M}

/-- The section $\Gamma_\alpha \colon L \to T^* L$ determined by $\alpha \in \Omega^1(L)$. -/
@[expose] def cotangentOneFormSection (α : SmoothForm JL L ℝ 1) (x : L) : CotangentBundle JL L :=
  TotalSpace.mk' (EL →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x)

/-- Definitional formula for `PaperLib.Symplectic.cotangentOneFormSection`. -/
theorem cotangentOneFormSection_def (α : SmoothForm JL L ℝ 1) :
    cotangentOneFormSection α =
      fun x ↦ TotalSpace.mk' (EL →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) := rfl

/-- Pointwise evaluation of `PaperLib.Symplectic.cotangentOneFormSection`. -/
@[simp, grind =] theorem cotangentOneFormSection_apply (α : SmoothForm JL L ℝ 1) (x : L) :
    cotangentOneFormSection α x =
      TotalSpace.mk' (EL →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) := rfl

/-- Transport of $\Gamma_\alpha \colon L \to U \subseteq T^* L$ into $M$ via a Weinstein chart. -/
@[expose] def weinsteinGraph (Ψ : U ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V) (α : SmoothForm JL L ℝ 1)
    (hαU : ∀ x : L, cotangentOneFormSection α x ∈ U) (x : L) : M :=
  (Ψ ⟨cotangentOneFormSection α x, hαU x⟩ : M)

/-- Definitional formula for `PaperLib.Symplectic.weinsteinGraph`. -/
theorem weinsteinGraph_def (Ψ : U ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V) (α : SmoothForm JL L ℝ 1)
    (hαU : ∀ x : L, cotangentOneFormSection α x ∈ U) :
    weinsteinGraph Ψ α hαU = fun x ↦ (Ψ ⟨cotangentOneFormSection α x, hαU x⟩ : M) := rfl

/-- Pointwise evaluation of `PaperLib.Symplectic.weinsteinGraph`. -/
@[simp, grind =] theorem weinsteinGraph_apply (Ψ : U ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V)
    (α : SmoothForm JL L ℝ 1) (hαU : ∀ x : L, cotangentOneFormSection α x ∈ U) (x : L) :
    weinsteinGraph Ψ α hαU x = (Ψ ⟨cotangentOneFormSection α x, hαU x⟩ : M) := rfl

/-- The smooth differential one-form $dh \in \Omega^1(L)$ of $h \in C^\infty(L)$. -/
@[expose] def smoothDifferential (h : L → ℝ) (hh : ContMDiff JL 𝓘(ℝ) ∞ h) : SmoothForm JL L ℝ 1 :=
  mextDerivₗ JL 0
    ⟨RoughForm.ofFunction JL h, (isSmoothForm_ofFunction_iff.mpr hh).mem_smoothBundleForms⟩

/-- Definitional formula for `PaperLib.Symplectic.smoothDifferential`. -/
theorem smoothDifferential_def (h : L → ℝ) (hh : ContMDiff JL 𝓘(ℝ) ∞ h) :
    smoothDifferential h hh = mextDerivₗ JL 0
      ⟨RoughForm.ofFunction JL h, (isSmoothForm_ofFunction_iff.mpr hh).mem_smoothBundleForms⟩ := rfl

/-- Pointwise underlying rough form of `PaperLib.Symplectic.smoothDifferential`. -/
@[simp, grind =] theorem coe_smoothDifferential (h : L → ℝ) (hh : ContMDiff JL 𝓘(ℝ) ∞ h) :
    (smoothDifferential h hh).1 = mextDeriv (RoughForm.ofFunction JL h) := mextDerivₗ_apply JL 0 _

/-- **Bijection between exact Lagrangian graph intersections and critical points.** -/
def weinsteinGraphExactIntersectionEquiv
    {hU₀ : ∀ x : L, zeroSection (EL →L[ℝ] ℝ) (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) x ∈ U}
    (Ψ : U ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V) {f : L → M}
    (hΨ_zero : ∀ x : L,
      (Ψ ⟨zeroSection (EL →L[ℝ] ℝ) (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) x, hU₀ x⟩ : M) = f x)
    {h : L → ℝ} (hh : ContMDiff JL 𝓘(ℝ) ∞ h)
    (hdhU : ∀ x : L, cotangentOneFormSection (smoothDifferential h hh) x ∈ U) :
    criticalPoints JL h ≃
      (range (weinsteinGraph Ψ (smoothDifferential h hh) hdhU) ∩ range f : Set M) := by
  have hmem_iff (x : L) :
      weinsteinGraph Ψ (smoothDifferential h hh) hdhU x ∈ range f ↔ x ∈ criticalPoints JL h := by
    constructor
    · rintro ⟨y, hy⟩; rw [← hΨ_zero y, weinsteinGraph_apply] at hy
      have htot_eq := congrArg Subtype.val (Ψ.injective (Subtype.ext hy.symm))
      have hxy : x = y := congrArg TotalSpace.proj htot_eq; subst hxy
      have hcov_zero : SmoothForm.degreeOneEquiv (smoothDifferential h hh) x = 0 := by
        simpa [cotangentOneFormSection, zeroSection] using htot_eq
      rw [mem_criticalPoints]; ext v
      have hv := DFunLike.congr_fun hcov_zero v
      rwa [SmoothForm.degreeOneEquiv_apply_apply, coe_smoothDifferential, mextDeriv_ofFunction,
        ContinuousAlternatingMap.ofSubsingleton_apply_apply] at hv
    · intro hx; rw [mem_criticalPoints] at hx
      have hcov_zero : SmoothForm.degreeOneEquiv (smoothDifferential h hh) x = 0 := by
        ext v
        rw [SmoothForm.degreeOneEquiv_apply_apply, coe_smoothDifferential, mextDeriv_ofFunction,
          ContinuousAlternatingMap.ofSubsingleton_apply_apply, hx, zero_apply]
      have hsec_eq : (⟨cotangentOneFormSection (smoothDifferential h hh) x, hdhU x⟩ : U) =
          ⟨zeroSection (EL →L[ℝ] ℝ) (fun z : L ↦ TangentSpace JL z →L[ℝ] ℝ) x, hU₀ x⟩ :=
        Subtype.ext (by simp [cotangentOneFormSection, zeroSection, hcov_zero])
      exact ⟨x, (hΨ_zero x).symm.trans (congrArg (fun u : U ↦ (Ψ u : M)) hsec_eq.symm)⟩
  have hinj : Injective (weinsteinGraph Ψ (smoothDifferential h hh) hdhU) := fun x₁ x₂ hx ↦
    congrArg (TotalSpace.proj ∘ Subtype.val) (Ψ.injective (Subtype.ext hx))
  exact
    { toFun := fun x ↦
        ⟨weinsteinGraph Ψ (smoothDifferential h hh) hdhU x.1, ⟨x.1, rfl⟩, (hmem_iff x.1).mpr x.2⟩
      invFun := fun p ↦ ⟨p.2.1.choose, (hmem_iff p.2.1.choose).mp (p.2.1.choose_spec.symm ▸ p.2.2)⟩
      left_inv := fun x ↦ Subtype.ext <| hinj <| by
        simpa [weinsteinGraph] using (⟨x.1, rfl⟩ :
          weinsteinGraph Ψ (smoothDifferential h hh) hdhU x.1 ∈ range _).choose_spec
      right_inv := fun p ↦ Subtype.ext p.2.1.choose_spec }

/-- **Critical-point lower bounds for exact Lagrangian graph intersections.** -/
theorem minCriticalCount_le_encard_weinsteinGraph_exact_inter
    {hU₀ : ∀ x : L, zeroSection (EL →L[ℝ] ℝ) (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) x ∈ U}
    (Ψ : U ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V) {f : L → M}
    (hΨ_zero : ∀ x : L,
      (Ψ ⟨zeroSection (EL →L[ℝ] ℝ) (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) x, hU₀ x⟩ : M) = f x)
    {h : L → ℝ} (hh : ContMDiff JL 𝓘(ℝ) ∞ h)
    (hdhU : ∀ x : L, cotangentOneFormSection (smoothDifferential h hh) x ∈ U) :
    (range (weinsteinGraph Ψ (smoothDifferential h hh) hdhU) ∩ range f).encard =
        totalCriticalCount JL h ∧
      minCriticalCount JL L ≤
        (range (weinsteinGraph Ψ (smoothDifferential h hh) hdhU) ∩ range f).encard := by
  have heq : (range (weinsteinGraph Ψ (smoothDifferential h hh) hdhU) ∩ range f).encard =
      totalCriticalCount JL h := by
    rw [totalCriticalCount_def]
    exact (Set.encard_congr (weinsteinGraphExactIntersectionEquiv Ψ hΨ_zero hh hdhU)).symm
  exact ⟨heq, heq ▸ minCriticalCount_le hh⟩

/-- **Minimum-maximum intersection bound ($\ge 2$) on compact nontrivial Lagrangians.** -/
theorem two_le_encard_weinsteinGraph_exact_inter [JL.Boundaryless] [CompactSpace L] [Nontrivial L]
    {hU₀ : ∀ x : L, zeroSection (EL →L[ℝ] ℝ) (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) x ∈ U}
    (Ψ : U ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V) {f : L → M}
    (hΨ_zero : ∀ x : L,
      (Ψ ⟨zeroSection (EL →L[ℝ] ℝ) (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) x, hU₀ x⟩ : M) = f x)
    {h : L → ℝ} (hh : ContMDiff JL 𝓘(ℝ) ∞ h)
    (hdhU : ∀ x : L, cotangentOneFormSection (smoothDifferential h hh) x ∈ U) :
    2 ≤ (range (weinsteinGraph Ψ (smoothDifferential h hh) hdhU) ∩ range f).encard :=
  two_le_minCriticalCount.trans
    (minCriticalCount_le_encard_weinsteinGraph_exact_inter Ψ hΨ_zero hh hdhU).2

private theorem contMDiff_cotangentOneFormSection_sub (α : SmoothForm JL L ℝ 1)
    (hαU : ∀ x : L, cotangentOneFormSection α x ∈ U) :
    ContMDiff JL (JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ)) ∞
      (fun x : L ↦ (⟨cotangentOneFormSection α x, hαU x⟩ : U)) :=
  (TauCeti.ContMDiff.subtypeVal_comp_iff U _).mp (SmoothForm.degreeOneEquiv α).contMDiff

variable [IsManifold I ∞ M]

/-- Pushforward $(\Psi^{-1})^*(\lambda|_U) \in \Omega^1(V)$ of the Liouville one-form. -/
@[expose] def weinsteinLiouvilleForm (Ψ : U ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V) :
    SmoothForm I V ℝ 1 :=
  SmoothForm.mpullback Ψ.symm Ψ.symm.contMDiff
    (SmoothForm.mpullback (Subtype.val : U → CotangentBundle JL L) contMDiff_subtype_val
      (CotangentBundle.liouvilleForm JL L))

/-- Definitional formula for `PaperLib.Symplectic.weinsteinLiouvilleForm`. -/
theorem weinsteinLiouvilleForm_def (Ψ : U ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V) :
    weinsteinLiouvilleForm Ψ = SmoothForm.mpullback Ψ.symm Ψ.symm.contMDiff
      (SmoothForm.mpullback (Subtype.val : U → CotangentBundle JL L) contMDiff_subtype_val
        (CotangentBundle.liouvilleForm JL L)) := rfl

private theorem mpullback_weinsteinLiouvilleForm
    (Ψ : U ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V) (α : SmoothForm JL L ℝ 1)
    (hαU : ∀ x : L, cotangentOneFormSection α x ∈ U) :
    mpullback JL I (fun x ↦ Ψ ⟨cotangentOneFormSection α x, hαU x⟩)
      (weinsteinLiouvilleForm Ψ).1 = α.1 := by
  have h1 : (SmoothForm.mpullback (Ψ ∘ fun x ↦ ⟨cotangentOneFormSection α x, hαU x⟩)
      (Ψ.contMDiff.comp (contMDiff_cotangentOneFormSection_sub α hαU))
      (weinsteinLiouvilleForm Ψ)).1 = α.1 := by
    rw [weinsteinLiouvilleForm_def, SmoothForm.mpullback_mpullback,
      SmoothForm.mpullback_mpullback, SmoothForm.coe_mpullback,
      show ((Subtype.val : U → _) ∘ ⇑Ψ.symm ∘ ⇑Ψ ∘ fun x ↦ ⟨cotangentOneFormSection α x, hαU x⟩) =
        fun x ↦ TotalSpace.mk' (EL →L[ℝ] ℝ) x (SmoothForm.degreeOneEquiv α x) by
        funext x; simp [cotangentOneFormSection]]
    have hliouv := congrArg Subtype.val (CotangentBundle.mpullback_liouvilleForm α)
    rwa [SmoothForm.coe_mpullback] at hliouv
  rwa [SmoothForm.coe_mpullback] at h1

private theorem isLagrangianMap_weinsteinGraph_sub_iff [FiniteDimensional ℝ EL]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (Ψ : U ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V)
    (hΨ : SmoothForm.mpullback Ψ Ψ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtype_val σ) =
      SmoothForm.mpullback (Subtype.val : U → CotangentBundle JL L) contMDiff_subtype_val
        (CotangentBundle.symplecticForm JL L))
    (α : SmoothForm JL L ℝ 1) (hαU : ∀ x : L, cotangentOneFormSection α x ∈ U) :
    (hσ.mpullback_subtype_val V).IsLagrangianMap JL
      (fun x ↦ Ψ ⟨cotangentOneFormSection α x, hαU x⟩) ↔ α.IsClosed := by
  have hω_nd := (CotangentBundle.isSymplectic_symplecticForm (I := JL) (M := L)).isNondegenerate
  exact ((hω_nd.mpullback_subtype_val U).isLagrangianMap_diffeomorph_comp_iff
      (J := JL) (hσ₂ := hσ.mpullback_subtype_val V) Ψ hΨ).trans
    (((hω_nd.isLagrangianMap_subtype_val_comp_iff (U := U)).symm).trans
      (CotangentBundle.isLagrangianMap_section_iff α))

/-- Every Weinstein graph $\Psi \circ \Gamma_\alpha \colon L \to M$ is a smooth embedding. -/
theorem isSmoothEmbedding_weinsteinGraph [FiniteDimensional ℝ EL] [FiniteDimensional ℝ E]
    [JL.Boundaryless] [I.Boundaryless] (Ψ : U ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V)
    (α : SmoothForm JL L ℝ 1) (hαU : ∀ x : L, cotangentOneFormSection α x ∈ U) :
    IsSmoothEmbedding JL I ∞ (weinsteinGraph Ψ α hαU) := by
  have hsec_tot : IsSmoothEmbedding JL (JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ)) ∞ (cotangentOneFormSection α) :=
    ⟨(SmoothForm.degreeOneEquiv α).contMDiff.isImmersion_of_leftInverse (by simp)
        (fun x ↦ (Bundle.contMDiff_proj _).mdifferentiableAt one_ne_zero) (fun _ ↦ rfl),
      Topology.IsEmbedding.of_leftInverse (fun _ ↦ rfl)
        (FiberBundle.continuous_proj _ _) (SmoothForm.degreeOneEquiv α).contMDiff.continuous⟩
  exact TauCeti.isSmoothEmbedding_subtypeVal_comp_iff.mpr
    (Ψ.isSmoothEmbedding_comp (by simp) (TauCeti.isSmoothEmbedding_subtypeVal_comp_iff.mp hsec_tot))

/-- **Nearby Lagrangian graphs in a Weinstein chart**: $\Psi \circ \Gamma_\alpha$ is Lagrangian
iff $d\alpha = 0$. -/
theorem isLagrangianEmbedding_weinsteinGraph_iff [FiniteDimensional ℝ EL] [FiniteDimensional ℝ E]
    [JL.Boundaryless] [I.Boundaryless] {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate)
    (Ψ : U ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V)
    (hΨ : SmoothForm.mpullback Ψ Ψ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtype_val σ) =
      SmoothForm.mpullback (Subtype.val : U → CotangentBundle JL L) contMDiff_subtype_val
        (CotangentBundle.symplecticForm JL L))
    (α : SmoothForm JL L ℝ 1) (hαU : ∀ x : L, cotangentOneFormSection α x ∈ U) :
    hσ.IsLagrangianEmbedding JL (weinsteinGraph Ψ α hαU) ↔ α.IsClosed := by
  rw [hσ.isLagrangianEmbedding_iff_of_isSmoothEmbedding (isSmoothEmbedding_weinsteinGraph Ψ α hαU)]
  exact hσ.isLagrangianMap_subtype_val_comp_iff.trans
    (isLagrangianMap_weinsteinGraph_sub_iff hσ Ψ hΨ α hαU)

/-- **Exact nearby Lagrangian graphs in a Weinstein chart (primitive characterization).** -/
theorem isExactLagrangianMap_weinsteinGraph_iff [FiniteDimensional ℝ EL]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (Ψ : U ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V)
    (hΨ : SmoothForm.mpullback Ψ Ψ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtype_val σ) =
      SmoothForm.mpullback (Subtype.val : U → CotangentBundle JL L) contMDiff_subtype_val
        (CotangentBundle.symplecticForm JL L))
    (α : SmoothForm JL L ℝ 1) (hαU : ∀ x : L, cotangentOneFormSection α x ∈ U) {h : L → ℝ} :
    (hσ.mpullback_subtype_val V).IsExactLagrangianMap JL (weinsteinLiouvilleForm Ψ)
        (fun x ↦ Ψ ⟨cotangentOneFormSection α x, hαU x⟩) h ↔
      ContMDiff JL 𝓘(ℝ) ∞ h ∧ α.1 = mextDeriv (RoughForm.ofFunction JL h) := by
  rw [SmoothTwoForm.IsNondegenerate.isExactLagrangianMap_iff,
    mpullback_weinsteinLiouvilleForm Ψ α hαU,
    isLagrangianMap_weinsteinGraph_sub_iff hσ Ψ hΨ α hαU]
  refine ⟨fun ⟨_, hh, hα⟩ ↦ ⟨hh, hα⟩, fun ⟨hh, hα⟩ ↦ ⟨?_, hh, hα⟩⟩
  rw [SmoothForm.isClosed_def, hα]; exact mextDeriv_mextDeriv_ofFunction (hh.of_le (by simp))

/-- **Existence of an exact primitive for a nearby Weinstein graph** ($\pm \Psi_* \lambda$). -/
theorem exists_isExactLagrangianMap_weinsteinGraph_iff [FiniteDimensional ℝ EL]
    {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) (Ψ : U ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V)
    (hΨ : SmoothForm.mpullback Ψ Ψ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtype_val σ) =
      SmoothForm.mpullback (Subtype.val : U → CotangentBundle JL L) contMDiff_subtype_val
        (CotangentBundle.symplecticForm JL L))
    (α : SmoothForm JL L ℝ 1) (hαU : ∀ x : L, cotangentOneFormSection α x ∈ U) :
    ((∃ h : L → ℝ, (hσ.mpullback_subtype_val V).IsExactLagrangianMap JL (weinsteinLiouvilleForm Ψ)
        (fun x ↦ Ψ ⟨cotangentOneFormSection α x, hαU x⟩) h) ↔ α ∈ exactForms JL L 1) ∧
    ((∃ h : L → ℝ, (hσ.mpullback_subtype_val V).IsExactLagrangianMap JL
        (-weinsteinLiouvilleForm Ψ) (fun x ↦ Ψ ⟨cotangentOneFormSection α x, hαU x⟩) h) ↔
      α ∈ exactForms JL L 1) := by
  have hpos : (∃ h : L → ℝ, (hσ.mpullback_subtype_val V).IsExactLagrangianMap JL
      (weinsteinLiouvilleForm Ψ) (fun x ↦ Ψ ⟨cotangentOneFormSection α x, hαU x⟩) h) ↔
      α ∈ exactForms JL L 1 :=
    (exists_congr fun _ ↦ (isExactLagrangianMap_weinsteinGraph_iff hσ Ψ hΨ α hαU).trans
      (CotangentBundle.isExactLagrangianMap_section_iff α).symm).trans
      (CotangentBundle.exists_isExactLagrangianMap_section_iff α)
  have hneg_pull : mpullback JL I (fun x ↦ Ψ ⟨cotangentOneFormSection α x, hαU x⟩)
      (-weinsteinLiouvilleForm Ψ).1 = -α.1 := by
    rw [Submodule.coe_neg, ← neg_one_smul ℝ (weinsteinLiouvilleForm Ψ).1, mpullback_smul,
      mpullback_weinsteinLiouvilleForm Ψ α hαU, neg_one_smul]
  refine ⟨hpos, (Iff.trans ?_ (neg_mem_iff (x := α)))⟩
  constructor
  · rintro ⟨h, _, hh, hpull⟩
    refine (CotangentBundle.exists_isExactLagrangianMap_section_iff (-α)).mp
      ⟨h, (CotangentBundle.isExactLagrangianMap_section_iff (-α)).mpr ⟨hh, ?_⟩⟩
    rw [Submodule.coe_neg, ← hneg_pull]; exact hpull
  · intro hneg_ex
    obtain ⟨h, hex_sec⟩ :=
      (CotangentBundle.exists_isExactLagrangianMap_section_iff α).mpr (neg_mem_iff.mp hneg_ex)
    obtain ⟨hh, hα_eq⟩ := (CotangentBundle.isExactLagrangianMap_section_iff α).mp hex_sec
    obtain ⟨hlag, -, _⟩ := (isExactLagrangianMap_weinsteinGraph_iff hσ Ψ hΨ α hαU).mpr ⟨hh, hα_eq⟩
    refine ⟨-h, hlag, hh.neg, ?_⟩
    rw [hneg_pull, hα_eq, ← neg_one_smul ℝ h, RoughForm.ofFunction_smul, neg_one_smul,
      mextDeriv_neg]

/-- **Cohomological Lagrangian intersection bound when $H^1_{\mathrm{dR}}(L) = 0$.** -/
theorem minCriticalCount_le_encard_weinsteinGraph_inter_of_subsingleton_deRham
    [FiniteDimensional ℝ EL] [FiniteDimensional ℝ E] [JL.Boundaryless] [I.Boundaryless]
    (hH1 : Subsingleton (deRhamCohomology JL L 1)) {σ : SmoothTwoForm I M}
    (hσ : σ.IsNondegenerate)
    {hU₀ : ∀ x : L, zeroSection (EL →L[ℝ] ℝ) (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) x ∈ U}
    (Ψ : U ≃ₘ⟮JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ), I⟯ V) {f : L → M}
    (hΨ : SmoothForm.mpullback Ψ Ψ.contMDiff
        (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtype_val σ) =
      SmoothForm.mpullback (Subtype.val : U → CotangentBundle JL L) contMDiff_subtype_val
        (CotangentBundle.symplecticForm JL L))
    (hΨ_zero : ∀ x : L,
      (Ψ ⟨zeroSection (EL →L[ℝ] ℝ) (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ) x, hU₀ x⟩ : M) = f x)
    (α : SmoothForm JL L ℝ 1) (hαU : ∀ x : L, cotangentOneFormSection α x ∈ U)
    (hLagr : hσ.IsLagrangianEmbedding JL (weinsteinGraph Ψ α hαU)) :
    minCriticalCount JL L ≤ (range (weinsteinGraph Ψ α hαU) ∩ range f).encard := by
  have hclosed : α ∈ closedForms JL L 1 := by
    rw [mem_closedForms_iff_mextDerivₗ_eq_zero, ← SmoothForm.isClosed_iff_mextDerivₗ_eq_zero]
    exact (isLagrangianEmbedding_weinsteinGraph_iff hσ Ψ hΨ α hαU).mp hLagr
  have hexact : α ∈ exactForms JL L 1 := by
    rw [← deRhamCohomology.mk_eq_zero_iff JL 1 ⟨α, hclosed⟩]; exact hH1.elim _ _
  obtain ⟨h, hh, hα_eq⟩ := exists_contMDiff_mextDeriv_eq_of_mem_exactForms JL hexact
  have hα_dh : α = smoothDifferential h hh :=
    Subtype.ext (hα_eq.symm.trans (coe_smoothDifferential h hh).symm)
  subst hα_dh; exact (minCriticalCount_le_encard_weinsteinGraph_exact_inter Ψ hΨ_zero hh hαU).2

end NearbyLagrangianGraphs

/-! ### 4. Compact unit-sphere Lagrangian witnesses and sharpness -/

section SphereWitness

/-- The zero section $\zeta_0 \colon L \to T^* L$ is a smooth Lagrangian embedding. -/
theorem isLagrangianEmbedding_cotangentZeroSection
    {EL HL L : Type*} [NormedAddCommGroup EL] [NormedSpace ℝ EL] [FiniteDimensional ℝ EL]
    [TopologicalSpace HL] (JL : ModelWithCorners ℝ EL HL) [JL.Boundaryless]
    [TopologicalSpace L] [ChartedSpace HL L] [IsManifold JL ∞ L] :
    (CotangentBundle.isSymplectic_symplecticForm (I := JL) (M := L)).isNondegenerate
      |>.IsLagrangianEmbedding JL
      (zeroSection (EL →L[ℝ] ℝ) (fun y : L ↦ TangentSpace JL y →L[ℝ] ℝ)) := by
  let V_cot : L → Type _ := fun y ↦ TangentSpace JL y →L[ℝ] ℝ
  have hse : IsSmoothEmbedding JL (JL.prod 𝓘(ℝ, EL →L[ℝ] ℝ)) ∞ (zeroSection (EL →L[ℝ] ℝ) V_cot) :=
    ⟨(contMDiff_zeroSection ℝ V_cot (IB := JL) (n := ∞)).isImmersion_of_leftInverse (by simp)
        (fun x ↦ (Bundle.contMDiff_proj V_cot (IB := JL) (n := 1)).mdifferentiableAt one_ne_zero)
        (fun _ ↦ rfl),
      Topology.IsEmbedding.of_leftInverse (fun _ ↦ rfl) (FiberBundle.continuous_proj _ V_cot)
        (contMDiff_zeroSection ℝ V_cot (IB := JL) (n := ∞)).continuous⟩
  exact ((CotangentBundle.isSymplectic_symplecticForm (I := JL) (M := L)).isNondegenerate
    |>.isLagrangianEmbedding_iff_of_isSmoothEmbedding hse).mpr
    CotangentBundle.isLagrangianMap_zeroSection

/-- **Non-vacuity on compact unit spheres $S^n$.** -/
theorem exists_weinstein_lagrangian_neighborhood_sphere
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = n + 1)] :
    ∃ (U V : Opens (CotangentBundle (𝓡 n) (sphere (0 : E) 1)))
      (hU₀ : ∀ x : sphere (0 : E) 1, zeroSection (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y →L[ℝ] ℝ) x ∈ U)
      (Ψ : U ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
          (𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)⟯ V),
      SmoothForm.mpullback Ψ Ψ.contMDiff
          (SmoothForm.mpullback (Subtype.val : V → _) contMDiff_subtype_val
            (CotangentBundle.symplecticForm (𝓡 n) (sphere (0 : E) 1))) =
        SmoothForm.mpullback (Subtype.val : U → _) contMDiff_subtype_val
          (CotangentBundle.symplecticForm (𝓡 n) (sphere (0 : E) 1)) ∧
      ∀ x : sphere (0 : E) 1,
        (Ψ ⟨zeroSection (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y →L[ℝ] ℝ) x, hU₀ x⟩ :
          CotangentBundle (𝓡 n) (sphere (0 : E) 1)) =
          zeroSection (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
            (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y →L[ℝ] ℝ) x := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ (Fact.out : finrank ℝ E = n + 1)
  have : T2Space (CotangentBundle (𝓡 n) (sphere (0 : E) 1)) :=
    FiberBundle.t2Space_totalSpace (F := EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (E := fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y →L[ℝ] ℝ)
  have : SecondCountableTopology (CotangentBundle (𝓡 n) (sphere (0 : E) 1)) :=
    secondCountableTopology_cotangentBundle_of_compact (L := sphere (0 : E) 1) (𝓡 n)
  exact PaperLib.SmoothTwoForm.IsSymplectic.exists_weinstein_lagrangian_neighborhood
    CotangentBundle.isSymplectic_symplecticForm
    (isLagrangianEmbedding_cotangentZeroSection (𝓡 n))

/-- **Sharpness of the two-point intersection bound on $S^n$ ($n \ge 1$).** -/
theorem encard_sphereHeight_cotangentGraph_inter_zeroSection
    {n : ℕ} (hn : 1 ≤ n) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = n + 1)] (v : sphere (0 : E) 1) :
    let ζ₀ := zeroSection (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y →L[ℝ] ℝ)
    let α := smoothDifferential (JL := 𝓡 n) (sphereHeight v) (contMDiff_sphereHeight v)
    (CotangentBundle.isSymplectic_symplecticForm (I := 𝓡 n)
        (M := sphere (0 : E) 1)).isNondegenerate.IsLagrangianEmbedding (𝓡 n)
        (cotangentOneFormSection α) ∧
      range (cotangentOneFormSection α) ≠ range ζ₀ ∧
      (range (cotangentOneFormSection α) ∩ range ζ₀).encard = 2 := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ (Fact.out : finrank ℝ E = n + 1)
  let JC := (𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
  let ζ₀ := zeroSection (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (fun y : sphere (0 : E) 1 ↦ TangentSpace (𝓡 n) y →L[ℝ] ℝ)
  let α := smoothDifferential (JL := 𝓡 n) (sphereHeight v) (contMDiff_sphereHeight v)
  let U_top : Opens (CotangentBundle (𝓡 n) (sphere (0 : E) 1)) := ⊤
  let Ψ_id : U_top ≃ₘ⟮JC, JC⟯ U_top := Diffeomorph.refl JC U_top ∞
  have hΨ_zero : ∀ x : sphere (0 : E) 1,
      (Ψ_id ⟨ζ₀ x, trivial⟩ : CotangentBundle (𝓡 n) (sphere (0 : E) 1)) = ζ₀ x := fun _ ↦ rfl
  have hgraph_eq : weinsteinGraph Ψ_id α (fun _ ↦ trivial) = cotangentOneFormSection α := rfl
  have hΨ_symp : SmoothForm.mpullback Ψ_id Ψ_id.contMDiff
      (SmoothForm.mpullback (Subtype.val : U_top → _) contMDiff_subtype_val
        (CotangentBundle.symplecticForm (𝓡 n) (sphere (0 : E) 1))) =
      SmoothForm.mpullback (Subtype.val : U_top → _) contMDiff_subtype_val
        (CotangentBundle.symplecticForm (𝓡 n) (sphere (0 : E) 1)) :=
    LinearMap.congr_fun SmoothForm.mpullback_id _
  have hLagr : (CotangentBundle.isSymplectic_symplecticForm (I := 𝓡 n)
      (M := sphere (0 : E) 1)).isNondegenerate.IsLagrangianEmbedding (𝓡 n)
      (cotangentOneFormSection α) := by
    rw [← hgraph_eq, isLagrangianEmbedding_weinsteinGraph_iff
      (CotangentBundle.isSymplectic_symplecticForm (I := 𝓡 n)
        (M := sphere (0 : E) 1)).isNondegenerate Ψ_id hΨ_symp α (fun _ ↦ trivial)]
    exact SmoothForm.isClosed_mextDerivₗ _
  have hencard : (range (cotangentOneFormSection α) ∩ range ζ₀).encard = 2 := by
    rw [← hgraph_eq, (minCriticalCount_le_encard_weinsteinGraph_exact_inter Ψ_id hΨ_zero
      (contMDiff_sphereHeight v) (fun _ ↦ trivial)).1, totalCriticalCount_def,
      criticalPoints_sphereHeight, Set.encard_pair (ne_neg_of_mem_unit_sphere ℝ v)]
  refine ⟨hLagr, fun hEq ↦ ?_, hencard⟩
  have hE_dim : finrank ℝ E = n + 1 := Fact.out
  have hK_pos : 0 < finrank ℝ (ℝ ∙ (v : E))ᗮ := by
    have h := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (v : E))
    rw [finrank_span_singleton (ne_zero_of_mem_unit_sphere v)] at h; omega
  have : Nontrivial (ℝ ∙ (v : E))ᗮ := Module.nontrivial_of_finrank_pos hK_pos
  obtain ⟨w, hw⟩ := exists_norm_eq (ℝ ∙ (v : E))ᗮ zero_le_one
  let u : sphere (0 : E) 1 := ⟨w, mem_sphere_zero_iff_norm.mpr (by simpa using hw)⟩
  obtain ⟨y, hy⟩ : cotangentOneFormSection α u ∈ range ζ₀ := hEq ▸ ⟨u, rfl⟩
  have huy : y = u := congrArg TotalSpace.proj hy; subst huy
  have hcov0 : SmoothForm.degreeOneEquiv α u = 0 := by
    simpa [ζ₀, cotangentOneFormSection, zeroSection] using hy.symm
  have hu_crit : u ∈ criticalPoints (𝓡 n) (sphereHeight v) := by
    rw [mem_criticalPoints]; ext ξ
    simpa [α, coe_smoothDifferential, mextDeriv_ofFunction] using DFunLike.congr_fun hcov0 ξ
  rw [criticalPoints_sphereHeight, mem_insert_iff, mem_singleton_iff] at hu_crit
  have hu_h : sphereHeight v u = 0 := by
    simpa [u, sphereHeight_apply] using Submodule.mem_orthogonal_singleton_iff_inner_left.mp w.2
  have hv_h : sphereHeight v v = 1 := by
    rw [sphereHeight_apply, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere v, one_pow]
  have hv_neg : sphereHeight v (-v) = -1 := by
    rw [sphereHeight_apply, real_inner_comm, ← sphereHeight_apply, sphereHeight_neg, Pi.neg_apply,
      hv_h]
  rcases hu_crit with huv | huv <;> · rw [huv] at hu_h; linarith

end SphereWitness
end PaperLib.Symplectic
