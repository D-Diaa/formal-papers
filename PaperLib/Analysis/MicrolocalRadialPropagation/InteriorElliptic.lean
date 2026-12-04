module

public import PaperLib.Analysis.MicrolocalRadialPropagation.MicrolocalPullback

/-!
# Interior and Away-from-Boundary Microlocal $\mathrm{b}$-Elliptic Estimates

Proves the interior and away-from-boundary one-step localized $\mathrm{b}$-elliptic regularity
estimates on compact manifolds with boundary $(X, \rho)$:

1. **Elementary norm, cutoff, and commutator helpers**: `norm_embedDotSmoothConst_le_sum`,
   `exists_mulOnVanishing_const_bound`, and `exists_bDiffOp_comm_mulOnVanishing_bound`.
2. **Interior chart elliptic estimates (`exists_bIntLoc_supported_elliptic_bound`)**: combines
   `exists_intCoordDiffOp`, `LocalElliptic.local_elliptic_estimate_one_step`, and
   `exists_compactIntPullback_CLM` for sections supported inside a closed subset of the elliptic
   locus.
3. **Away-from-boundary elliptic estimates (`exists_awayFromBdry_supported_elliptic_bound`)**:
   controls both interior and collar chart components for sections supported in
   $\{\rho \ge \varepsilon / 8\} \cap \mathrm{Ell}_{\mathrm{b}}(G)$.

## Main declarations

- `Microlocal.exists_bIntLoc_supported_elliptic_bound`
- `Microlocal.exists_awayFromBdry_supported_elliptic_bound`
-/

@[expose] public section

noncomputable section

open Set Topology Filter Function Real Bundle
open scoped Manifold ContDiff SchwartzMap LineDeriv BigOperators
open PaperLib.Microlocal

namespace Microlocal
open PaperLib.Analysis.MicrolocalRadialPropagation

universe u

/-! ### Section 1: Elementary Norm, Cutoff, and Commutator Helpers -/

section MicrolocalHelpers

lemma contDiff_indicator_of_tsupport_subset {d : ℕ}
    {U : Set (TauCeti.CoordinateSpace d)} (hU : IsOpen U)
    {ψ : 𝓢(TauCeti.CoordinateSpace d, ℂ)}
    (hψ_sub : tsupport (ψ : TauCeti.CoordinateSpace d → ℂ) ⊆ U)
    {g : TauCeti.CoordinateSpace d → ℂ} (hg : ContDiffOn ℝ ∞ g U) :
    ContDiff ℝ ∞ (U.indicator fun y ↦ ψ y * g y) := by
  have hon : ContDiffOn ℝ ∞ (U.indicator fun y ↦ ψ y * g y) U :=
    (ψ.smooth'.contDiffOn.mul hg).congr fun _ hz ↦ Set.indicator_of_mem hz _
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  by_cases hz : z ∈ U
  · exact hon.contDiffAt (hU.mem_nhds hz)
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport (ψ : TauCeti.CoordinateSpace d → ℂ)).isOpen_compl.mem_nhds
      fun hm ↦ hz (hψ_sub hm)] with y hy
    by_cases hyU : y ∈ U
    · rw [Set.indicator_of_mem hyU, image_eq_zero_of_notMem_tsupport hy, zero_mul]
    · exact Set.indicator_of_notMem hyU _

lemma exists_open_of_eventually_eq_one_coord {d : ℕ}
    {s : Set (TauCeti.CoordinateSpace d)} {χ : TauCeti.CoordinateSpace d → ℂ}
    (h : ∀ᶠ x in 𝓝ˢ s, χ x = 1) :
    ∃ W : Set (TauCeti.CoordinateSpace d), IsOpen W ∧ s ⊆ W ∧ ∀ x ∈ W, χ x = 1 := by
  rw [eventually_nhdsSet_iff_forall] at h
  have h1 : ∀ x ∈ s, ∃ U : Set (TauCeti.CoordinateSpace d),
      IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, χ y = 1 := fun x hx ↦ by
    rcases mem_nhds_iff.mp (h x hx) with ⟨U, hUsub, hUopen, hxU⟩
    exact ⟨U, hUopen, hxU, hUsub⟩
  choose U hUopen hxU hU1 using h1
  refine ⟨⋃ (x : TauCeti.CoordinateSpace d) (hx : x ∈ s), U x hx,
    isOpen_iUnion fun x ↦ isOpen_iUnion fun hx ↦ hUopen x hx,
    fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, hxU x hx⟩, fun y hy ↦ ?_⟩
  rcases mem_iUnion₂.mp hy with ⟨x, hx, hyU⟩
  exact hU1 x hx y hyU

lemma sum_sq_le_sq_sum_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have ht0 : 0 ≤ ∑ i ∈ t, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

variable {n : ℕ} {X : Type u} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [CompactSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X] [IsManifold (𝓡∂ (n + 1)) ∞ X]
  [MeasurableSpace X] [BorelSpace X]
  [RiemannianBundle (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (Euc n)
    (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  {ρ : C^∞⟮𝓡∂ (n + 1), X; ℝ⟯}

omit [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
lemma norm_embedDotSmoothConst_le_sum (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (r ℓ : ℝ) (u : vanishingToInfiniteOrder ρ) :
    ‖embedDotSmoothConst hρ atlas r ℓ u‖ ≤
      (∑ a : Fin atlas.intCount,
          ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (bIntLocSchwartz hρ atlas a u)‖) +
        ∑ i : Fin atlas.bdryCov.count,
          ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (bCollarLocSchwartz hρ atlas i ℓ u)‖ := by
  let x := (embedDotSmoothConst hρ atlas r ℓ u).val.1
  change ‖x‖ ≤ _
  have hsum_nn : 0 ≤ (∑ a : Fin atlas.intCount,
      ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (bIntLocSchwartz hρ atlas a u)‖) +
      ∑ i : Fin atlas.bdryCov.count,
        ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (bCollarLocSchwartz hρ atlas i ℓ u)‖ :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hsq : ‖x‖ ^ 2 ≤ ((∑ a : Fin atlas.intCount,
      ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (bIntLocSchwartz hρ atlas a u)‖) +
      ∑ i : Fin atlas.bdryCov.count,
        ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (bCollarLocSchwartz hρ atlas i ℓ u)‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have h1 := sum_sq_le_sq_sum_nonneg (Finset.univ : Finset (BChartIdx atlas))
      (fun idx ↦ ‖x idx‖) (fun _ _ ↦ norm_nonneg _)
    have h2 : ∑ idx : BChartIdx atlas, ‖x idx‖ =
        (∑ a : Fin atlas.intCount,
          ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (bIntLocSchwartz hρ atlas a u)‖) +
        ∑ i : Fin atlas.bdryCov.count,
          ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (bCollarLocSchwartz hρ atlas i ℓ u)‖ := by
      rw [Fintype.sum_sum_type]
      rfl
    simpa only [h2] using h1
  exact le_of_sq_le_sq hsq hsum_nn

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
lemma exists_mulOnVanishing_const_bound (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯) (r ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : vanishingToInfiniteOrder ρ,
      ‖embedDotSmoothConst hρ atlas r ℓ (mulOnVanishing ρ f u)‖ ≤
        C * ‖embedDotSmoothConst hρ atlas r ℓ u‖ := by
  have hf : mulOnVanishing ρ f ∈ bDiffOpSubmodule ρ 0 := mulOnVanishing_mem_bDiffOpSubmodule ρ f
  let T := bDiffOpExtendConst hρ atlas hf r ℓ
  have hcast : r - ((0 : ℕ) : ℝ) = r := by simp
  refine ⟨‖T‖, norm_nonneg _, fun u ↦ ?_⟩
  have heq : embedDotSmoothConst hρ atlas r ℓ (mulOnVanishing ρ f u) =
      constBSobolevCast hρ atlas hcast (T (embedDotSmoothConst hρ atlas r ℓ u)) := by
    rw [bDiffOpExtendConst_embedDotSmooth, constBSobolevCast_embedDotSmooth]
  rw [heq, LinearIsometryEquiv.norm_map]
  exact T.le_opNorm _

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
lemma exists_bDiffOp_comm_mulOnVanishing_bound (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c) (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    {k : ℕ} {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k) (r ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : vanishingToInfiniteOrder ρ,
      ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ
          (((mulOnVanishing ρ f).comp G - G.comp (mulOnVanishing ρ f)) u)‖ ≤
        C * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ u‖ := by
  cases k with
  | zero =>
    rcases bDiffOpSubmodule_zero_iff.mp hG with ⟨g, rfl⟩
    refine ⟨0, le_rfl, fun u ↦ ?_⟩
    rw [mulOnVanishing_comm_mulOnVanishing, LinearMap.zero_apply, map_zero, norm_zero, zero_mul]
  | succ k' =>
    have hcomm : (mulOnVanishing ρ f).comp G - G.comp (mulOnVanishing ρ f) ∈
        bDiffOpSubmodule ρ k' := by
      simpa only [Nat.add_sub_cancel] using mulOnVanishing_comm_mem_bDiffOpSubmodule f hG
    let T := bDiffOpExtendConst hρ atlas hcomm (r - 1) ℓ
    have hcast : (r - 1) - (k' : ℝ) = r - ((k' + 1 : ℕ) : ℝ) := by push_cast; ring
    refine ⟨‖T‖, norm_nonneg _, fun u ↦ ?_⟩
    have heq : embedDotSmoothConst hρ atlas (r - ((k' + 1 : ℕ) : ℝ)) ℓ
          (((mulOnVanishing ρ f).comp G - G.comp (mulOnVanishing ρ f)) u) =
        constBSobolevCast hρ atlas hcast (T (embedDotSmoothConst hρ atlas (r - 1) ℓ u)) := by
      rw [bDiffOpExtendConst_embedDotSmooth, constBSobolevCast_embedDotSmooth]
    rw [heq, LinearIsometryEquiv.norm_map]
    exact T.le_opNorm _

/-! ### Section 2: Interior and Away-from-Boundary Elliptic Bounds -/

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma exists_intSupported_schwartz_elliptic_bound (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c) (a : Fin atlas.intCount)
    {k : ℕ} {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k) (r ℓ : ℝ)
    (φ : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ))
    (hφ_cs : HasCompactSupport (φ : TauCeti.CoordinateSpace (n + 1) → ℂ))
    (hφ_sub : tsupport (φ : TauCeti.CoordinateSpace (n + 1) → ℂ) ⊆
      intChartOpen ρ (atlas.intCenter a) ∩
        (extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm ⁻¹' baseEllipticSet c k G) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : vanishingToInfiniteOrder ρ) (w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ)),
        (∀ z, w z = (intChartOpen ρ (atlas.intCenter a)).indicator
          (fun y ↦ φ y * u.1 ((extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)).symm y)) z) →
        ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 w‖ ≤
          C * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖ +
          C * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ u‖ := by
  let ea := extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)
  let O : Set (TauCeti.CoordinateSpace (n + 1)) :=
    intChartOpen ρ (atlas.intCenter a) ∩ ea.symm ⁻¹' baseEllipticSet c k G
  have hO_open : IsOpen O :=
    (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).continuousOn.isOpen_inter_preimage
      (isOpen_intChartOpen hρ _) (isOpen_baseEllipticSet c k G)
  obtain ⟨χ, hχ_cs, hχ_O, hχ_1⟩ := exists_complex_schwartz_cutoff_between hφ_cs hO_open hφ_sub
  obtain ⟨χ', hχ'_cs, hχ'_O, hχ'_1⟩ := exists_complex_schwartz_cutoff_between hχ_cs hO_open hχ_O
  obtain ⟨ψ, _hψ_cs, hψ_O, hψ_1⟩ := exists_complex_schwartz_cutoff_between hχ'_cs hO_open hχ'_O
  obtain ⟨W₀, hW₀_open, hχ'W₀, hψW₀⟩ := exists_open_of_eventually_eq_one_coord hψ_1
  let W : Set (TauCeti.CoordinateSpace (n + 1)) := W₀ ∩ O
  have hW_open : IsOpen W := hW₀_open.inter hO_open
  have hW_int : W ⊆ intChartOpen ρ (atlas.intCenter a) := inter_subset_right.trans inter_subset_left
  have hχ'_W : tsupport (χ' : TauCeti.CoordinateSpace (n + 1) → ℂ) ⊆ W :=
    subset_inter hχ'W₀ hχ'_O
  obtain ⟨P, hP_act, hP_sym⟩ := exists_intCoordDiffOp c hρ (atlas.intCenter a) ψ
    (hψ_O.trans inter_subset_left) hW_open hW_int (fun z hz ↦ hψW₀ z hz.1) hG
  have hφ_sub_χ : tsupport (φ : TauCeti.CoordinateSpace (n + 1) → ℂ) ⊆
      tsupport (χ : TauCeti.CoordinateSpace (n + 1) → ℂ) := fun z hz ↦ by
    have h1 : χ z = 1 := mem_of_mem_nhds (eventually_nhdsSet_iff_forall.mp hχ_1 z hz)
    exact subset_tsupport _ (Function.mem_support.mpr (by rw [h1]; exact one_ne_zero))
  have hχ_sub_χ' : tsupport (χ : TauCeti.CoordinateSpace (n + 1) → ℂ) ⊆
      tsupport (χ' : TauCeti.CoordinateSpace (n + 1) → ℂ) := fun z hz ↦ by
    have h1 : χ' z = 1 := mem_of_mem_nhds (eventually_nhdsSet_iff_forall.mp hχ'_1 z hz)
    exact subset_tsupport _ (Function.mem_support.mpr (by rw [h1]; exact one_ne_zero))
  have hell : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x ∈ tsupport (φ : TauCeti.CoordinateSpace (n + 1) → ℂ),
      ∀ ξ : TauCeti.CoordinateSpace (n + 1), c₀ * ‖ξ‖ ^ k ≤ ‖P.principalPoly x ξ‖ := by
    refine P.exists_elliptic_bound_on_compact hφ_cs (fun z hz ξ hξ1 ↦ ?_) (fun h0 ↦ by omega)
    have hzW : z ∈ W := hχ'_W (hχ_sub_χ' (hφ_sub_χ hz))
    have hzO : z ∈ O := hφ_sub hz
    have hξ0 : ξ ≠ 0 := fun h0 ↦ by simp [h0] at hξ1
    rw [hP_sym hzW hξ0]
    have hsnd : (intLift c (atlas.intCenter a) (z, ξ)).2 ≠ 0 :=
      intLift_snd_ne_zero c (atlas.intCenter a) (intChartOpen_subset_target (ρ := ρ) _ hzO.1)
        (symm_mem_intSource_of_mem_intChartOpen hzO.1).2 hξ0
    refine homogExt_ne_zero_of_ne_zero (k : ℝ) hsnd ?_
    exact (mem_baseEllipticSet_iff c k G _).mp hzO.2 _
      (by rw [UnitTangentBundle.normalizeTangent_proj]; rfl)
  obtain ⟨Cell, hCell0, hell_est⟩ :=
    local_elliptic_estimate_one_step P φ χ hφ_cs hχ_cs hχ_1 hell r
  obtain ⟨T₁, hT₁⟩ := exists_compactIntPullback_CLM hρ atlas (r - (k : ℝ)) ℓ a hχ_cs
    (hχ_O.trans inter_subset_left) χ.smooth'.contDiffOn
    (fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz)
  obtain ⟨T₂, hT₂⟩ := exists_compactIntPullback_CLM hρ atlas (r - 1) ℓ a hχ_cs
    (hχ_O.trans inter_subset_left) χ.smooth'.contDiffOn
    (fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz)
  refine ⟨max (Cell * ‖T₁‖) (Cell * ‖T₂‖), le_trans (by positivity) (le_max_left _ _),
    fun u w hw_val ↦ ?_⟩
  have hu_cd : ContDiffOn ℝ ∞ (fun y ↦ u.1 (ea.symm y)) (intChartOpen ρ (atlas.intCenter a)) :=
    contMDiffOn_iff_contDiffOn.mp
      (u.1.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _))
  let vFun : TauCeti.CoordinateSpace (n + 1) → ℂ :=
    (intChartOpen ρ (atlas.intCenter a)).indicator fun y ↦ χ' y * u.1 (ea.symm y)
  have hv_cs : HasCompactSupport vFun :=
    HasCompactSupport.intro hχ'_cs fun y hy ↦ by
      dsimp only [vFun]
      by_cases hyI : y ∈ intChartOpen ρ (atlas.intCenter a)
      · rw [Set.indicator_of_mem hyI, image_eq_zero_of_notMem_tsupport hy, zero_mul]
      · exact Set.indicator_of_notMem hyI _
  have hv_cd : ContDiff ℝ ∞ vFun :=
    contDiff_indicator_of_tsupport_subset (isOpen_intChartOpen hρ _) (hχ'_O.trans inter_subset_left)
      hu_cd
  let v : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := hv_cs.toSchwartzMap hv_cd
  have hv_apply : ∀ y, v y = vFun y := HasCompactSupport.toSchwartzMap_toFun hv_cs hv_cd
  have hw_eq : SchwartzMap.smulLeftCLM ℂ (φ : TauCeti.CoordinateSpace (n + 1) → ℂ) v = w := by
    ext z
    rw [SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth, smul_eq_mul, hv_apply, hw_val]
    by_cases hzφ : z ∈ tsupport (φ : TauCeti.CoordinateSpace (n + 1) → ℂ)
    · have hzI : z ∈ intChartOpen ρ (atlas.intCenter a) := (hφ_sub hzφ).1
      have hχ'z : χ' z = 1 :=
        mem_of_mem_nhds (eventually_nhdsSet_iff_forall.mp hχ'_1 z (hφ_sub_χ hzφ))
      dsimp only [vFun]
      rw [Set.indicator_of_mem hzI, Set.indicator_of_mem hzI, hχ'z, one_mul]
    · have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hzφ
      rw [hφ0, zero_mul]
      symm
      exact Set.indicator_apply_eq_zero.mpr fun _ ↦ by rw [hφ0, zero_mul]
  have hχP_eq : ∀ z, (intChartOpen ρ (atlas.intCenter a)).indicator
        (fun y ↦ χ y * (G u).1 (ea.symm y)) z =
      ((hχ_cs.mul_right (f' := P.applySchwartz v)).toSchwartzMap
        (χ.smooth'.mul (by
          have hfun : P.applySchwartz v = TauCeti.quantizeSchwartzValue P.toSymbol.coefficient v :=
            funext fun y ↦ (P.quantizeSchwartzValue_toSymbol v y).symm
          rw [hfun]
          exact P.toSymbol.contDiff_quantizeSchwartzValue v))) z := fun z ↦ by
    rw [HasCompactSupport.toSchwartzMap_toFun]
    by_cases hzχ : z ∈ tsupport (χ : TauCeti.CoordinateSpace (n + 1) → ℂ)
    · have hzW : z ∈ W := hχ'_W (hχ_sub_χ' hzχ)
      have hzI : z ∈ intChartOpen ρ (atlas.intCenter a) := hW_int hzW
      have hv_ev : (v : TauCeti.CoordinateSpace (n + 1) → ℂ) =ᶠ[𝓝 z] fun y ↦ u.1 (ea.symm y) := by
        filter_upwards [(isOpen_intChartOpen hρ _).mem_nhds hzI,
          eventually_nhdsSet_iff_forall.mp hχ'_1 z hzχ] with y hyI hχ'y
        rw [hv_apply]
        dsimp only [vFun]
        rw [Set.indicator_of_mem hyI, hχ'y, one_mul]
      rw [Set.indicator_of_mem hzI]
      change χ z * (G u).1 (ea.symm z) = χ z * P.applySchwartz v z
      rw [hP_act u v hzW hv_ev]
    · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzχ
      change (intChartOpen ρ (atlas.intCenter a)).indicator _ z = χ z * P.applySchwartz v z
      rw [hχ0, zero_mul]
      exact Set.indicator_apply_eq_zero.mpr fun _ ↦ by rw [hχ0, zero_mul]
  have hχv_eq : ∀ z, (intChartOpen ρ (atlas.intCenter a)).indicator
        (fun y ↦ χ y * u.1 (ea.symm y)) z =
      SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace (n + 1) → ℂ) v z := fun z ↦ by
    rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, smul_eq_mul, hv_apply]
    by_cases hzχ : z ∈ tsupport (χ : TauCeti.CoordinateSpace (n + 1) → ℂ)
    · have hzI : z ∈ intChartOpen ρ (atlas.intCenter a) := (hχ_O hzχ).1
      have hχ'z : χ' z = 1 := mem_of_mem_nhds (eventually_nhdsSet_iff_forall.mp hχ'_1 z hzχ)
      dsimp only [vFun]
      rw [Set.indicator_of_mem hzI, Set.indicator_of_mem hzI, hχ'z, one_mul]
    · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzχ
      rw [hχ0, zero_mul]
      exact Set.indicator_apply_eq_zero.mpr fun _ ↦ by rw [hχ0, zero_mul]
  have h1 := hell_est v
  rw [hw_eq, ← hT₁ (G u) _ hχP_eq, ← hT₂ u _ hχv_eq] at h1
  calc ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 w‖
      ≤ Cell * ‖T₁ (embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u))‖ +
          Cell * ‖T₂ (embedDotSmoothConst hρ atlas (r - 1) ℓ u)‖ := h1
    _ ≤ Cell * (‖T₁‖ * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖) +
          Cell * (‖T₂‖ * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ u‖) :=
        add_le_add (mul_le_mul_of_nonneg_left (T₁.le_opNorm _) hCell0)
          (mul_le_mul_of_nonneg_left (T₂.le_opNorm _) hCell0)
    _ ≤ max (Cell * ‖T₁‖) (Cell * ‖T₂‖) * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖ +
          max (Cell * ‖T₁‖) (Cell * ‖T₂‖) * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ u‖ := by
        rw [← mul_assoc, ← mul_assoc]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
lemma exists_bIntLoc_supported_elliptic_bound (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c) (a : Fin atlas.intCount)
    {k : ℕ} {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    {K : Set X} (hK : IsClosed K) (hK_sub : K ⊆ baseEllipticSet c k G) (r ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : vanishingToInfiniteOrder ρ, (∀ x ∉ K, v.1 x = 0) →
      ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (bIntLocSchwartz hρ atlas a v)‖ ≤
        C * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
        C * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
  let ea := extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)
  obtain ⟨hK_cut, V, _hV_open, hKV, hhK_sub, hhK_1⟩ :=
    exists_contMDiff_cutoff_between (n := n) hK (isOpen_baseEllipticSet c k G) hK_sub
  let Ka : Set (TauCeti.CoordinateSpace (n + 1)) :=
    ea '' (tsupport (intWeight atlas a : X → ℝ) ∩ tsupport (hK_cut : X → ℂ))
  have hKa_comp : IsCompact Ka :=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
      ((contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (n := ∞)
        (x := atlas.intCenter a)).continuousOn.mono
        (inter_subset_left.trans ((tsupport_intWeight_subset atlas a).trans fun _ hx ↦ hx.1)))
  have hKa_sub : Ka ⊆ intChartOpen ρ (atlas.intCenter a) ∩ ea.symm ⁻¹' baseEllipticSet c k G := by
    rintro _ ⟨x, ⟨hxa, hxh⟩, rfl⟩
    have hxsrc := tsupport_intWeight_subset atlas a hxa
    refine ⟨⟨x, hxsrc, rfl⟩, ?_⟩
    simp only [Set.mem_preimage, ea.left_inv (by rw [extChartAt_source]; exact hxsrc.1)]
    exact hhK_sub hxh
  let φFun : TauCeti.CoordinateSpace (n + 1) → ℂ :=
    (intChartOpen ρ (atlas.intCenter a)).indicator fun y ↦
      ((intWeight atlas a (ea.symm y) * √(intBDensity atlas a y) : ℝ) : ℂ) * hK_cut (ea.symm y)
  have hφ_zero : ∀ y ∉ Ka, φFun y = 0 := fun y hy ↦ by
    by_cases hyI : y ∈ intChartOpen ρ (atlas.intCenter a)
    · by_cases hwa : ea.symm y ∈ tsupport (intWeight atlas a : X → ℝ)
      · have hnh : ea.symm y ∉ tsupport (hK_cut : X → ℂ) := fun hh ↦
          hy ⟨ea.symm y, ⟨hwa, hh⟩, ea.right_inv (intChartOpen_subset_target (ρ := ρ) _ hyI)⟩
        dsimp only [φFun]
        rw [Set.indicator_of_mem hyI, image_eq_zero_of_notMem_tsupport hnh, mul_zero]
      · dsimp only [φFun]
        rw [Set.indicator_of_mem hyI, image_eq_zero_of_notMem_tsupport hwa]
        simp
    · exact Set.indicator_of_notMem hyI _
  have hφ_cs : HasCompactSupport φFun := HasCompactSupport.intro hKa_comp hφ_zero
  have hφ_tsub : tsupport φFun ⊆
      intChartOpen ρ (atlas.intCenter a) ∩ ea.symm ⁻¹' baseEllipticSet c k G :=
    (closure_minimal (fun _ hz ↦ by by_contra hm; exact hz (hφ_zero _ hm))
      hKa_comp.isClosed).trans hKa_sub
  have hφ_cd : ContDiff ℝ ∞ φFun := by
    have hon : ContDiffOn ℝ ∞ φFun (intChartOpen ρ (atlas.intCenter a)) := by
      have hsymm := contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) (atlas.intCenter a)
      have hw : ContDiffOn ℝ ∞ (fun y ↦ intWeight atlas a (ea.symm y))
          (intChartOpen ρ (atlas.intCenter a)) :=
        contMDiffOn_iff_contDiffOn.mp ((intWeight atlas a).contMDiff.comp_contMDiffOn hsymm)
      have hh : ContDiffOn ℝ ∞ (fun y ↦ hK_cut (ea.symm y))
          (intChartOpen ρ (atlas.intCenter a)) :=
        contMDiffOn_iff_contDiffOn.mp (hK_cut.contMDiff.comp_contMDiffOn hsymm)
      exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hw.mul (contDiffOn_sqrt_intBDensity atlas a))).mul hh).congr
        fun _ hz ↦ Set.indicator_of_mem hz _
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ intChartOpen ρ (atlas.intCenter a)
    · exact hon.contDiffAt ((isOpen_intChartOpen hρ _).mem_nhds hz)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem
          (hKa_comp.isClosed.isOpen_compl.mem_nhds fun hm ↦ hz (hKa_sub hm).1)
          fun _ hw ↦ hφ_zero _ hw)
  let φ : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := hφ_cs.toSchwartzMap hφ_cd
  have hφ_coe : (φ : TauCeti.CoordinateSpace (n + 1) → ℂ) = φFun :=
    funext (HasCompactSupport.toSchwartzMap_toFun hφ_cs hφ_cd)
  obtain ⟨C, hC0, hC⟩ := exists_intSupported_schwartz_elliptic_bound hρ atlas a hG r ℓ φ
    (hφ_coe ▸ hφ_cs) (hφ_coe ▸ hφ_tsub)
  refine ⟨C, hC0, fun v hv ↦ hC v (bIntLocSchwartz hρ atlas a v) fun z ↦ ?_⟩
  rw [bIntLocSchwartz_apply, hφ_coe]
  by_cases hzI : z ∈ intChartOpen ρ (atlas.intCenter a)
  · rw [bIntLocFun_apply_of_mem atlas a v hzI, Set.indicator_of_mem hzI]
    dsimp only [φFun]
    rw [Set.indicator_of_mem hzI]
    by_cases hxK : ea.symm z ∈ K
    · rw [hhK_1 _ (hKV hxK), mul_one]
    · rw [hv _ hxK, mul_zero, mul_zero]
  · rw [bIntLocFun_apply_of_notMem atlas a v hzI, Set.indicator_of_notMem hzI]

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [CompactSpace ↥((𝓡∂ (n + 1)).boundary X)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
lemma exists_awayFromBdry_supported_elliptic_bound (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c)
    {k : ℕ} {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    {K : Set X} (hK : IsClosed K) (hK_sub : K ⊆ baseEllipticSet c k G)
    (hK_ge : ∀ x ∈ K, c.eps / 8 ≤ ρ x) (r ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : vanishingToInfiniteOrder ρ, (∀ x ∉ K, v.1 x = 0) →
      ‖embedDotSmoothConst hρ atlas r ℓ v‖ ≤
        C * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
        C * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
  have hint := fun a : Fin atlas.intCount ↦
    exists_bIntLoc_supported_elliptic_bound hρ atlas a hG hK hK_sub r ℓ
  choose C_int hC_int0 hC_int using hint
  obtain ⟨hK_cut, V, _hV_open, hKV, hhK_sub, hhK_1⟩ :=
    exists_contMDiff_cutoff_between (n := n) hK
      ((isOpen_lt (continuous_const (y := (0 : ℝ))) ρ.contMDiff.continuous).inter
        (isOpen_baseEllipticSet c k G))
      fun x hx ↦ ⟨lt_of_lt_of_le (div_pos c.eps_pos (by norm_num)) (hK_ge x hx), hK_sub hx⟩
  have hcol : ∀ i : Fin atlas.bdryCov.count, ∃ C_i : ℝ, 0 ≤ C_i ∧
      ∀ v : vanishingToInfiniteOrder ρ, (∀ x ∉ K, v.1 x = 0) →
        ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (bCollarLocSchwartz hρ atlas i ℓ v)‖ ≤
          C_i * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
          C_i * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := fun i ↦ by
    let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
    have hterm : ∀ a : Fin atlas.intCount, ∃ C_a : ℝ, 0 ≤ C_a ∧
        ∀ v : vanishingToInfiniteOrder ρ, (∀ x ∉ K, v.1 x = 0) →
          ∃ F : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ),
            (∀ p, F p = (collarLogOpen c atlas i).indicator (fun q ↦
              ((Real.exp (-ℓ * q 0) * radCutVal0 c (Real.exp (q 0)) *
                atlas.bdryCov.cutoff i (ei.symm (tailCoord q)) *
                √(closedChartDensity atlas.bdryCov i (tailCoord q)) *
                (atlas.intCutoff a (collarRawParam atlas i q)) ^ 2 : ℝ) : ℂ) *
                v.1 (collarRawParam atlas i q)) p) ∧
            ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 F‖ ≤
              C_a * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
              C_a * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := fun a ↦ by
      let ea := extChartAt (𝓡∂ (n + 1)) (atlas.intCenter a)
      let Sa : Set X :=
        (chartAt (EuclideanHalfSpace (n + 1)) (atlas.intCenter a)).source ∩ {y | 0 < ρ y}
      have hSa : IsOpen Sa :=
        (chartAt _ _).open_source.inter (isOpen_lt continuous_const ρ.contMDiff.continuous)
      let Ka : Set (TauCeti.CoordinateSpace (n + 1)) :=
        ea '' (tsupport (atlas.intCutoff a : X → ℝ) ∩ tsupport (hK_cut : X → ℂ))
      have hKa_comp : IsCompact Ka :=
        ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
          ((contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (n := ∞)
            (x := atlas.intCenter a)).continuousOn.mono
            (inter_subset_left.trans ((atlas.tsupport_intCutoff_subset a).trans fun _ hx ↦ hx.1)))
      have hKa_sub : Ka ⊆
          intChartOpen ρ (atlas.intCenter a) ∩ ea.symm ⁻¹' baseEllipticSet c k G := by
        rintro _ ⟨x, ⟨hxa, hxh⟩, rfl⟩
        have hxsrc := atlas.tsupport_intCutoff_subset a hxa
        refine ⟨⟨x, hxsrc, rfl⟩, ?_⟩
        simp only [Set.mem_preimage, ea.left_inv (by rw [extChartAt_source]; exact hxsrc.1)]
        exact (hhK_sub hxh).2
      let φFun : TauCeti.CoordinateSpace (n + 1) → ℂ :=
        (intChartOpen ρ (atlas.intCenter a)).indicator fun y ↦
          ((atlas.intCutoff a (ea.symm y) : ℝ) : ℂ) * hK_cut (ea.symm y)
      have hφ_zero : ∀ y ∉ Ka, φFun y = 0 := fun y hy ↦ by
        by_cases hyI : y ∈ intChartOpen ρ (atlas.intCenter a)
        · by_cases hca : ea.symm y ∈ tsupport (atlas.intCutoff a : X → ℝ)
          · have hnh : ea.symm y ∉ tsupport (hK_cut : X → ℂ) := fun hh ↦
              hy ⟨ea.symm y, ⟨hca, hh⟩, ea.right_inv (intChartOpen_subset_target (ρ := ρ) _ hyI)⟩
            dsimp only [φFun]
            rw [Set.indicator_of_mem hyI, image_eq_zero_of_notMem_tsupport hnh, mul_zero]
          · dsimp only [φFun]
            rw [Set.indicator_of_mem hyI, image_eq_zero_of_notMem_tsupport hca]
            simp
        · exact Set.indicator_of_notMem hyI _
      have hφ_cs : HasCompactSupport φFun := HasCompactSupport.intro hKa_comp hφ_zero
      have hφ_tsub : tsupport φFun ⊆
          intChartOpen ρ (atlas.intCenter a) ∩ ea.symm ⁻¹' baseEllipticSet c k G :=
        (closure_minimal (fun _ hz ↦ by by_contra hm; exact hz (hφ_zero _ hm))
          hKa_comp.isClosed).trans hKa_sub
      have hφ_cd : ContDiff ℝ ∞ φFun := by
        have hon : ContDiffOn ℝ ∞ φFun (intChartOpen ρ (atlas.intCenter a)) := by
          have hsymm := contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) (atlas.intCenter a)
          have hc : ContDiffOn ℝ ∞ (fun y ↦ atlas.intCutoff a (ea.symm y))
              (intChartOpen ρ (atlas.intCenter a)) :=
            contMDiffOn_iff_contDiffOn.mp
              ((atlas.intCutoff a).contMDiff.comp_contMDiffOn hsymm)
          have hh : ContDiffOn ℝ ∞ (fun y ↦ hK_cut (ea.symm y))
              (intChartOpen ρ (atlas.intCenter a)) :=
            contMDiffOn_iff_contDiffOn.mp (hK_cut.contMDiff.comp_contMDiffOn hsymm)
          exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn hc).mul hh).congr
            fun _ hz ↦ Set.indicator_of_mem hz _
        refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
        by_cases hz : z ∈ intChartOpen ρ (atlas.intCenter a)
        · exact hon.contDiffAt ((isOpen_intChartOpen hρ _).mem_nhds hz)
        · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
            (Filter.eventually_of_mem
              (hKa_comp.isClosed.isOpen_compl.mem_nhds fun hm ↦ hz (hKa_sub hm).1)
              fun _ hw ↦ hφ_zero _ hw)
      let φ : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := hφ_cs.toSchwartzMap hφ_cd
      have hφ_coe : (φ : TauCeti.CoordinateSpace (n + 1) → ℂ) = φFun :=
        funext (HasCompactSupport.toSchwartzMap_toFun hφ_cs hφ_cd)
      obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_intSupported_schwartz_elliptic_bound hρ atlas a hG r ℓ φ
        (hφ_coe ▸ hφ_cs) (hφ_coe ▸ hφ_tsub)
      let U : Set (TauCeti.CoordinateSpace (n + 1)) :=
        collarLogOpen c atlas i ∩ collarRawParam atlas i ⁻¹' Sa
      let V' : Set (TauCeti.CoordinateSpace (n + 1)) :=
        intChartOpen ρ (atlas.intCenter a) ∩ ea.symm ⁻¹' collarChartSource atlas i
      have hU : IsOpen U :=
        (contMDiffOn_collarRawParam atlas i).continuousOn.isOpen_inter_preimage
          (isOpen_collarLogOpen c atlas i) hSa
      have hV' : IsOpen V' :=
        (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).continuousOn.isOpen_inter_preimage
          (isOpen_intChartOpen hρ _) (isOpen_collarChartSource atlas i)
      let Φ : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1) :=
        ea ∘ collarRawParam atlas i
      let Ψ : TauCeti.CoordinateSpace (n + 1) → TauCeti.CoordinateSpace (n + 1) :=
        collarLogCoord atlas i ∘ ea.symm
      have hΦ : ContDiffOn ℝ ∞ Φ U := by
        have h1 : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, TauCeti.CoordinateSpace (n + 1)) ∞ ea Sa :=
          (contMDiffOn_extChartAt (I := 𝓡∂ (n + 1)) (n := ∞) (x := atlas.intCenter a)).mono
            fun _ hy ↦ hy.1
        exact contMDiffOn_iff_contDiffOn.mp <| h1.comp
          ((contMDiffOn_collarRawParam atlas i).mono inter_subset_left) fun _ hp ↦ hp.2
      have hΨ : ContDiffOn ℝ ∞ Ψ V' :=
        contMDiffOn_iff_contDiffOn.mp <| (contMDiffOn_collarLogCoord atlas i).comp
          ((contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _).mono inter_subset_left)
          fun _ hz ↦ hz.2
      have hΦ_maps : MapsTo Φ U V' := fun p hp ↦
        ⟨⟨collarRawParam atlas i p, hp.2, rfl⟩, by
          simp only [Set.mem_preimage, Φ, Function.comp_apply,
            ea.left_inv (by rw [extChartAt_source]; exact hp.2.1)]
          exact collarRawParam_mem_collarChartSource atlas i hp.1⟩
      have hΨ_maps : MapsTo Ψ V' U := fun z hz ↦
        ⟨collarLogCoord_mem_collarLogOpen atlas i hz.2, by
          simp only [Set.mem_preimage, Ψ, Function.comp_apply,
            collarRawParam_collarLogCoord atlas i hz.2]
          exact symm_mem_intSource_of_mem_intChartOpen hz.1⟩
      have hΨΦ : LeftInvOn Ψ Φ U := fun p hp ↦ by
        simp only [Ψ, Φ, Function.comp_apply,
          ea.left_inv (by rw [extChartAt_source]; exact hp.2.1),
          collarLogCoord_collarRawParam atlas i hp.1]
      have hΦΨ : LeftInvOn Φ Ψ V' := fun z hz ↦ by
        simp only [Ψ, Φ, Function.comp_apply, collarRawParam_collarLogCoord atlas i hz.2,
          ea.right_inv (intChartOpen_subset_target (ρ := ρ) _ hz.1)]
      let KX : Set X :=
        tsupport (atlas.intCutoff a : X → ℝ) ∩ tsupport (collarWeight atlas i : X → ℝ)
      have hKX_src : KX ⊆ collarChartSource atlas i := fun x hx ↦ by
        have h1 := atlas.tsupport_intCutoff_subset a hx.1
        have h2 := tsupport_collarWeight_subset atlas i hx.2
        exact ⟨h1.2, h2.1, atlas.bdryCov.tsupport_cutoff_subset i h2.2.2⟩
      let K_pull : Set (TauCeti.CoordinateSpace (n + 1)) := collarLogCoord atlas i '' KX
      have hKpull_comp : IsCompact K_pull :=
        ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
          ((contMDiffOn_collarLogCoord atlas i).continuousOn.mono hKX_src)
      have hKpull_U : K_pull ⊆ U := by
        rintro _ ⟨x, hxKX, rfl⟩
        refine ⟨collarLogCoord_mem_collarLogOpen atlas i (hKX_src hxKX), ?_⟩
        simp only [Set.mem_preimage, collarRawParam_collarLogCoord atlas i (hKX_src hxKX)]
        exact atlas.tsupport_intCutoff_subset a hxKX.1
      let ηFun : TauCeti.CoordinateSpace (n + 1) → ℂ := U.indicator fun q ↦
        ((Real.exp (-ℓ * q 0) * collarWeight atlas i (collarRawParam atlas i q) *
          √(closedChartDensity atlas.bdryCov i (tailCoord q)) *
          atlas.intCutoff a (collarRawParam atlas i q) : ℝ) : ℂ)
      have hη_zero : ∀ p ∉ K_pull, ηFun p = 0 := fun p hp ↦ by
        by_cases hpU : p ∈ U
        · have hx_not : collarRawParam atlas i p ∉ KX := fun hx ↦
            hp ⟨collarRawParam atlas i p, hx, collarLogCoord_collarRawParam atlas i hpU.1⟩
          dsimp only [ηFun]
          rw [Set.indicator_of_mem hpU]
          by_cases h1 : collarRawParam atlas i p ∈ tsupport (atlas.intCutoff a : X → ℝ)
          · have h2 : collarRawParam atlas i p ∉ tsupport (collarWeight atlas i : X → ℝ) :=
              fun h2 ↦ hx_not ⟨h1, h2⟩
            rw [image_eq_zero_of_notMem_tsupport h2]
            simp
          · rw [image_eq_zero_of_notMem_tsupport h1]
            simp
        · exact Set.indicator_of_notMem hpU _
      have hon : ContDiffOn ℝ ∞ ηFun U := by
        have hraw := (contMDiffOn_collarRawParam atlas i).mono
          (inter_subset_left (t := collarRawParam atlas i ⁻¹' Sa))
        have hexp : ContDiffOn ℝ ∞ (fun q : TauCeti.CoordinateSpace (n + 1) ↦ Real.exp (-ℓ * q 0))
            U := (Real.contDiff_exp.comp (contDiff_const.mul (headCLM n).contDiff)).contDiffOn
        have hcw : ContDiffOn ℝ ∞ (fun q ↦ collarWeight atlas i (collarRawParam atlas i q)) U :=
          contMDiffOn_iff_contDiffOn.mp ((collarWeight atlas i).contMDiff.comp_contMDiffOn hraw)
        have hdens : ContDiffOn ℝ ∞
            (fun q ↦ √(closedChartDensity atlas.bdryCov i (tailCoord q))) U :=
          (contDiffOn_sqrt_closedChartDensity atlas.bdryCov i).comp (tailCLM n).contDiff.contDiffOn
            fun _ hp ↦ hp.1.2
        have hic : ContDiffOn ℝ ∞ (fun q ↦ atlas.intCutoff a (collarRawParam atlas i q)) U :=
          contMDiffOn_iff_contDiffOn.mp ((atlas.intCutoff a).contMDiff.comp_contMDiffOn hraw)
        exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
          (((hexp.mul hcw).mul hdens).mul hic)).congr fun _ hp ↦ Set.indicator_of_mem hp _
      obtain ⟨T, hT⟩ := exists_smooth_cutoff_pullback_clm r hU hV' hΦ hΨ hΦ_maps hΨ_maps
        hΨΦ hΦΨ hKpull_comp hKpull_U hη_zero hon
      refine ⟨‖T‖ * Cφ, mul_nonneg (norm_nonneg _) hCφ0, fun v hv ↦ ?_⟩
      let wFun : TauCeti.CoordinateSpace (n + 1) → ℂ :=
        (intChartOpen ρ (atlas.intCenter a)).indicator fun y ↦ φ y * v.1 (ea.symm y)
      have hv_cd : ContDiffOn ℝ ∞ (fun y ↦ v.1 (ea.symm y))
          (intChartOpen ρ (atlas.intCenter a)) :=
        contMDiffOn_iff_contDiffOn.mp
          (v.1.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm_intChartOpen (ρ := ρ) _))
      have hw_cs : HasCompactSupport wFun :=
        HasCompactSupport.intro (hφ_coe ▸ hφ_cs) fun y hy ↦ by
          dsimp only [wFun]
          by_cases hyI : y ∈ intChartOpen ρ (atlas.intCenter a)
          · rw [Set.indicator_of_mem hyI, image_eq_zero_of_notMem_tsupport hy, zero_mul]
          · exact Set.indicator_of_notMem hyI _
      have hw_cd : ContDiff ℝ ∞ wFun :=
        contDiff_indicator_of_tsupport_subset (isOpen_intChartOpen hρ _)
          ((hφ_coe ▸ hφ_tsub).trans inter_subset_left) hv_cd
      let w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := hw_cs.toSchwartzMap hw_cd
      have hw_apply : ∀ y, w y = wFun y := HasCompactSupport.toSchwartzMap_toFun hw_cs hw_cd
      obtain ⟨F, hF_val, hF_eq⟩ := hT w
      refine ⟨F, fun p ↦ ?_, ?_⟩
      · rw [hF_val]
        by_cases hpU : p ∈ U
        · have hΦI : Φ p ∈ intChartOpen ρ (atlas.intCenter a) := (hΦ_maps hpU).1
          have hleft : ea.symm (Φ p) = collarRawParam atlas i p :=
            ea.left_inv (by rw [extChartAt_source]; exact hpU.2.1)
          have hsrc := collarRawParam_mem_collarChartSource atlas i hpU.1
          have hcol : collarRawParam atlas i p ∈ (c.collarOpens : Set X) := hsrc.2.1
          have hrho : ρ (collarRawParam atlas i p) = Real.exp (p 0) :=
            rho_collarRawParam atlas i hpU.1.1
          have ht : Real.exp (p 0) ∈ Set.Ico (0 : ℝ) c.eps :=
            ⟨(Real.exp_pos _).le, by
              calc Real.exp (p 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hpU.1.1
                _ = c.eps := Real.exp_log c.eps_pos⟩
          have hproj : collarBdryProj c ⟨collarRawParam atlas i p, hcol⟩ =
              ei.symm (tailCoord p) := by
            have hsub : (⟨collarRawParam atlas i p, hcol⟩ : c.collarOpens) =
                ⟨collarParam c (ei.symm (tailCoord p)) ht,
                  collarParam_mem_collarOpens c _ ht⟩ :=
              Subtype.ext (collarRawParam_of_lt atlas i hpU.1.1)
            rw [hsub]
            exact collarBdryProj_collarParam c _ ht
          have hcw_eq : collarWeight atlas i (collarRawParam atlas i p) =
              radCutVal0 c (Real.exp (p 0)) * atlas.bdryCov.cutoff i (ei.symm (tailCoord p)) := by
            rw [collarWeight_apply_of_mem atlas i hcol, radCut0_apply, hrho, hproj]
          rw [Set.indicator_of_mem hpU, Set.indicator_of_mem hpU.1, hw_apply]
          dsimp only [ηFun, wFun]
          rw [Set.indicator_of_mem hpU, Set.indicator_of_mem hΦI, hφ_coe]
          dsimp only [φFun]
          rw [Set.indicator_of_mem hΦI, hleft, hcw_eq]
          by_cases hxK : collarRawParam atlas i p ∈ K
          · rw [hhK_1 _ (hKV hxK), mul_one]
            simp only [Complex.ofReal_mul, Complex.ofReal_pow]
            ring
          · rw [hv _ hxK, mul_zero, mul_zero, mul_zero]
        · rw [Set.indicator_of_notMem hpU]
          symm
          refine Set.indicator_apply_eq_zero.mpr fun hpi ↦ ?_
          have hns : collarRawParam atlas i p ∉ Sa := fun hs ↦ hpU ⟨hpi, hs⟩
          have hnc : collarRawParam atlas i p ∉ tsupport (atlas.intCutoff a : X → ℝ) := fun hc ↦
            hns (atlas.tsupport_intCutoff_subset a hc)
          rw [image_eq_zero_of_notMem_tsupport hnc]
          simp
      · rw [← hF_eq]
        calc ‖T (SchwartzMap.toBesselPotentialSpaceCLM r 2 w)‖
            ≤ ‖T‖ * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 w‖ := T.le_opNorm _
          _ ≤ ‖T‖ * (Cφ * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
                Cφ * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖) :=
              mul_le_mul_of_nonneg_left (hCφ v w hw_apply) (norm_nonneg _)
          _ = (‖T‖ * Cφ) * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
                (‖T‖ * Cφ) * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by ring
    choose Ca hCa0 hCa using hterm
    refine ⟨∑ a : Fin atlas.intCount, Ca a, Finset.sum_nonneg fun _ _ ↦ hCa0 _, fun v hv ↦ ?_⟩
    choose Fa hFa_val hFa_le using fun a ↦ hCa a v hv
    have hsum_eq : bCollarLocSchwartz hρ atlas i ℓ v = ∑ a : Fin atlas.intCount, Fa a := by
      ext p
      rw [bCollarLocSchwartz_apply, sum_apply]
      simp_rw [hFa_val]
      by_cases hpi : p ∈ collarLogOpen c atlas i
      · rw [bCollarLocFun_apply_of_mem atlas i ℓ v hpi]
        simp_rw [Set.indicator_of_mem hpi]
        by_cases hxK : collarRawParam atlas i p ∈ K
        · have hge10 : c.eps / 10 ≤ ρ (collarRawParam atlas i p) := by
            have := hK_ge _ hxK; linarith [c.eps_pos]
          have hsum1 : ∑ a : Fin atlas.intCount,
              (((atlas.intCutoff a (collarRawParam atlas i p)) ^ 2 : ℝ) : ℂ) = 1 := by
            exact_mod_cast atlas.sum_intCutoff_sq _ hge10
          simp only [Complex.ofReal_mul]
          calc (Real.exp (-ℓ * p 0) : ℂ) * (radCutVal0 c (Real.exp (p 0)) : ℂ) *
                (atlas.bdryCov.cutoff i (ei.symm (tailCoord p)) : ℂ) *
                (√(closedChartDensity atlas.bdryCov i (tailCoord p)) : ℂ) *
                v.1 (collarRawParam atlas i p)
              = (∑ a : Fin atlas.intCount,
                  (((atlas.intCutoff a (collarRawParam atlas i p)) ^ 2 : ℝ) : ℂ)) *
                  ((Real.exp (-ℓ * p 0) : ℂ) * (radCutVal0 c (Real.exp (p 0)) : ℂ) *
                    (atlas.bdryCov.cutoff i (ei.symm (tailCoord p)) : ℂ) *
                    (√(closedChartDensity atlas.bdryCov i (tailCoord p)) : ℂ) *
                    v.1 (collarRawParam atlas i p)) := by rw [hsum1, one_mul]
            _ = _ := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ ↦ by ring
        · rw [hv _ hxK, mul_zero]
          symm
          exact Finset.sum_eq_zero fun a _ ↦ by rw [mul_zero]
      · rw [bCollarLocFun_apply_of_notMem atlas i ℓ v hpi]
        simp_rw [Set.indicator_of_notMem hpi]
        simp
    rw [hsum_eq, map_sum]
    calc ‖∑ a : Fin atlas.intCount, SchwartzMap.toBesselPotentialSpaceCLM r 2 (Fa a)‖
        ≤ ∑ a : Fin atlas.intCount, ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (Fa a)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ a : Fin atlas.intCount,
            (Ca a * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
              Ca a * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖) :=
          Finset.sum_le_sum fun a _ ↦ hFa_le a
      _ = (∑ a : Fin atlas.intCount, Ca a) *
            ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
          (∑ a : Fin atlas.intCount, Ca a) * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  choose C_col hC_col0 hC_col using hcol
  refine ⟨(∑ a : Fin atlas.intCount, C_int a) + ∑ i : Fin atlas.bdryCov.count, C_col i,
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ hC_int0 _) (Finset.sum_nonneg fun _ _ ↦ hC_col0 _),
    fun v hv ↦ ?_⟩
  calc ‖embedDotSmoothConst hρ atlas r ℓ v‖
      ≤ (∑ a : Fin atlas.intCount,
            ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (bIntLocSchwartz hρ atlas a v)‖) +
          ∑ i : Fin atlas.bdryCov.count,
            ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (bCollarLocSchwartz hρ atlas i ℓ v)‖ :=
        norm_embedDotSmoothConst_le_sum hρ atlas r ℓ v
    _ ≤ (∑ a : Fin atlas.intCount,
            (C_int a * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
              C_int a * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖)) +
          ∑ i : Fin atlas.bdryCov.count,
            (C_col i * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
              C_col i * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖) :=
        add_le_add (Finset.sum_le_sum fun a _ ↦ hC_int a v hv)
          (Finset.sum_le_sum fun i _ ↦ hC_col i v hv)
    _ = ((∑ a : Fin atlas.intCount, C_int a) + ∑ i : Fin atlas.bdryCov.count, C_col i) *
          ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
        ((∑ a : Fin atlas.intCount, C_int a) + ∑ i : Fin atlas.bdryCov.count, C_col i) *
          ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
        ring


end MicrolocalHelpers

end Microlocal
