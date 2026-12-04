module

public import PaperLib.Analysis.MicrolocalRadialPropagation.InteriorElliptic

/-!
# Quantitative Microlocal $\mathrm{b}$-Elliptic Regularity on Compact Manifolds with Boundary

Proves the quantitative microlocal $\mathrm{b}$-elliptic regularity estimate
(`ManifoldBCalculus.microlocal_elliptic_estimate`) under standard Lean axioms for the canonical
manifold
$\mathrm{b}$-calculus on a compact smooth manifold with boundary $(X, \rho)$:

1. **Near-boundary collar elliptic estimates**: separates the deep left tail (controlled by
   `cylinder_local_elliptic_estimate`, `exists_collarTail_schwartz_and_bound`,
   `exists_coordDiffOp_comm_smul_bound`, and Hadamard $O(e^R)$ absorption from
   `exists_collarCoordDiffOp`) from the compact collar band (controlled by
   `LocalElliptic.local_elliptic_estimate_one_step` and `exists_compactCollarPullback_bound`).
2. **Global localized iteration and variable-order lift (`microlocal_elliptic_estimate_const`,
   `microlocal_elliptic_estimate_proof`)**: upgrades the one-step localized estimate to arbitrary
   order drop $s'$ via nested smooth cutoffs and lifts to variable orders $s, s'$ via `sMin`.

## Main declarations

- `Microlocal.microlocal_elliptic_estimate_const`
- `Microlocal.microlocal_elliptic_estimate_proof`
-/

@[expose] public section

noncomputable section

open Set Topology Filter Function Real Bundle
open scoped Manifold ContDiff SchwartzMap LineDeriv BigOperators
open PaperLib.Microlocal

namespace Microlocal
open PaperLib.Analysis.MicrolocalRadialPropagation

universe u

section MicrolocalElliptic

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

/-! ### Section 1: Near-Boundary Collar Elliptic Bounds -/

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsManifold (𝓡 n) ∞ ↥((𝓡∂ (n + 1)).boundary X)]
  [RiemannianBundle (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma exists_collar_bdry_nhds_delta (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    {k : ℕ} {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    {K : Set X} (hK : IsClosed K) (hK_sub : K ⊆ baseEllipticSet c k G) :
    ∃ (U_bdry : Set ↥((𝓡∂ (n + 1)).boundary X)) (δ : ℝ),
      IsOpen U_bdry ∧ 0 < δ ∧ δ ≤ c.eps / 10 ∧
      closure U_bdry ⊆ {y : ↥((𝓡∂ (n + 1)).boundary X) | y.1 ∈ baseEllipticSet c k G} ∧
      ∀ (x : X) (hx : x ∈ (c.collarOpens : Set X)),
        x ∈ K → ρ x ≤ δ → collarBdryProj c ⟨x, hx⟩ ∈ U_bdry := by
  let K_bdry : Set ↥((𝓡∂ (n + 1)).boundary X) := Subtype.val ⁻¹' K
  let O_bdry : Set ↥((𝓡∂ (n + 1)).boundary X) := Subtype.val ⁻¹' baseEllipticSet c k G
  have hKb_closed : IsClosed K_bdry := hK.preimage continuous_subtype_val
  have hOb_open : IsOpen O_bdry := (isOpen_baseEllipticSet c k G).preimage continuous_subtype_val
  have hdisj : Disjoint K_bdry O_bdryᶜ := Set.disjoint_compl_right_iff_subset.mpr
    fun y hy ↦ hK_sub hy
  obtain ⟨U_bdry, V_bdry, hU_open, hV_open, hKU, hOV, hUV⟩ :=
    normal_separation hKb_closed hOb_open.isClosed_compl hdisj
  have hcl_sub : closure U_bdry ⊆ O_bdry :=
    (closure_minimal hUV.subset_compl_right hV_open.isClosed_compl).trans
      (Set.compl_subset_comm.mp hOV)
  let W_col : Set X := Subtype.val '' (collarBdryProj c ⁻¹' U_bdry)
  have hW_open : IsOpen W_col :=
    c.collarOpens.isOpen.isOpenMap_subtype_val _
      (hU_open.preimage (contMDiff_collarBdryProj c).continuous)
  let K_out : Set X := K ∩ W_colᶜ
  have hKout_comp : IsCompact K_out := (hK.inter hW_open.isClosed_compl).isCompact
  have hKout_pos : ∀ x ∈ K_out, 0 < ρ x := fun x ⟨hxK, hxnotW⟩ ↦ by
    by_contra hle
    have hρ0 : ρ x = 0 := le_antisymm (not_lt.mp hle) (hρ.nonneg x)
    have hx_bdry : (𝓡∂ (n + 1)).IsBoundaryPoint x := (hρ.eq_zero_iff x).mp hρ0
    have hx_col : x ∈ (c.collarOpens : Set X) := by
      rw [c.collarOpens_eq]; change ρ x < c.eps; linarith [c.eps_pos]
    have hproj : collarBdryProj c ⟨x, hx_col⟩ = ⟨x, hx_bdry⟩ :=
      c.apply_boundary ⟨x, hx_bdry⟩ hx_col
    refine hxnotW ⟨⟨x, hx_col⟩, ?_, rfl⟩
    change collarBdryProj c ⟨x, hx_col⟩ ∈ U_bdry
    rw [hproj]
    exact hKU hxK
  obtain ⟨δ, hδ0, hδ10, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ c.eps / 10 ∧ ∀ x ∈ K_out, δ < ρ x := by
    by_cases hne : K_out.Nonempty
    · obtain ⟨x₀, hx₀, hx₀_min⟩ := hKout_comp.exists_isMinOn hne ρ.contMDiff.continuous.continuousOn
      have hpos := hKout_pos x₀ hx₀
      refine ⟨min (ρ x₀ / 2) (c.eps / 10), lt_min (half_pos hpos) (by linarith [c.eps_pos]),
        min_le_right _ _, fun x hx ↦ ?_⟩
      calc min (ρ x₀ / 2) (c.eps / 10) ≤ ρ x₀ / 2 := min_le_left _ _
        _ < ρ x₀ := half_lt_self hpos
        _ ≤ ρ x := hx₀_min hx
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨c.eps / 10, by linarith [c.eps_pos], le_rfl,
        fun x hx ↦ by rw [hne] at hx; exact hx.elim⟩
  refine ⟨U_bdry, δ, hU_open, hδ0, hδ10, hcl_sub, fun x hx_col hxK hρle ↦ ?_⟩
  have hnot_out : x ∉ K_out := fun hout ↦ (not_lt_of_ge hρle) (hδ_lt x hout)
  have hxW : x ∈ W_col := by
    by_contra hnotW
    exact hnot_out ⟨hxK, hnotW⟩
  rcases hxW with ⟨⟨y, hy_col⟩, hyU, hyx⟩
  dsimp only at hyx
  subst hyx
  exact hyU

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma exists_nearBdry_deepTail_bound (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    {k : ℕ} {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    {K : Set X} {U_bdry : Set ↥((𝓡∂ (n + 1)).boundary X)} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ10 : δ ≤ c.eps / 10)
    (hcl_sub : closure U_bdry ⊆ {y : ↥((𝓡∂ (n + 1)).boundary X) | y.1 ∈ baseEllipticSet c k G})
    (hK_proj : ∀ (x : X) (hx : x ∈ (c.collarOpens : Set X)),
      x ∈ K → ρ x ≤ δ → collarBdryProj c ⟨x, hx⟩ ∈ U_bdry)
    (r ℓ : ℝ) :
    ∃ C_had : ℝ, 0 ≤ C_had ∧
      ∀ R : ℝ, R ≤ Real.log δ - 4 →
        ∃ C_R : ℝ, 0 ≤ C_R ∧
          ∀ v : vanishingToInfiniteOrder ρ, (∀ x ∉ K, v.1 x = 0) →
            ‖SchwartzMap.toBesselPotentialSpaceCLM r 2
                (SchwartzMap.smulLeftCLM ℂ
                  (fun p : TauCeti.CoordinateSpace (n + 1) ↦ collarLeftCut R (p 0))
                  (bCollarLocSchwartz hρ atlas i ℓ v))‖ ≤
              C_had * Real.exp R * ‖embedDotSmoothConst hρ atlas r ℓ v‖ +
              C_R * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
              C_R * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  let O_bdry : Set ↥((𝓡∂ (n + 1)).boundary X) := Subtype.val ⁻¹' baseEllipticSet c k G
  have hOb_open : IsOpen O_bdry := (isOpen_baseEllipticSet c k G).preimage continuous_subtype_val
  let Wi : Set (TauCeti.CoordinateSpace n) := ei.target ∩ ei.symm ⁻¹' O_bdry
  have hWi_open : IsOpen Wi :=
    ei.continuousOn_symm.isOpen_inter_preimage ei.open_target hOb_open
  let K_i : Set (TauCeti.CoordinateSpace n) :=
    ei '' (ei.symm '' closedChartCompact atlas.bdryCov i ∩ closure U_bdry)
  have hKi_comp : IsCompact K_i :=
    (((isCompact_closedChartCompact atlas.bdryCov i).image_of_continuousOn
      (ei.continuousOn_symm.mono (closedChartCompact_subset_target atlas.bdryCov i))).inter_right
        isClosed_closure).image_of_continuousOn
      (ei.continuousOn.mono fun y hy ↦ by
        rcases hy.1 with ⟨z, hz, rfl⟩
        exact ei.map_target (closedChartCompact_subset_target atlas.bdryCov i hz))
  have hKi_Wi : K_i ⊆ Wi := by
    rintro _ ⟨y, ⟨⟨z, hz, rfl⟩, hycl⟩, rfl⟩
    rw [ei.right_inv (closedChartCompact_subset_target atlas.bdryCov i hz)]
    exact ⟨closedChartCompact_subset_target atlas.bdryCov i hz, hcl_sub hycl⟩
  obtain ⟨φ, hφ_cs, hφ_Wi, hφ_1⟩ := exists_complex_schwartz_cutoff_between hKi_comp hWi_open hKi_Wi
  obtain ⟨χ, hχ_cs, hχ_Wi, hχ_1⟩ := exists_complex_schwartz_cutoff_between hφ_cs hWi_open hφ_Wi
  obtain ⟨χ', hχ'_cs, hχ'_Wi, hχ'_1⟩ := exists_complex_schwartz_cutoff_between hχ_cs hWi_open hχ_Wi
  obtain ⟨ψ, hψ_cs, hψ_Wi, hψ_1⟩ := exists_complex_schwartz_cutoff_between hχ'_cs hWi_open hχ'_Wi
  obtain ⟨W₀, hW₀_open, hχ'W₀, hψW₀⟩ := exists_open_of_eventually_eq_one_coord hψ_1
  let W' : Set (TauCeti.CoordinateSpace n) := W₀ ∩ Wi
  have hW'_open : IsOpen W' := hW₀_open.inter hWi_open
  have hW'_tgt : W' ⊆ ei.target := inter_subset_right.trans inter_subset_left
  have hχ'_W' : tsupport (χ' : TauCeti.CoordinateSpace n → ℂ) ⊆ W' := subset_inter hχ'W₀ hχ'_Wi
  have hφ_sub_χ : tsupport (φ : TauCeti.CoordinateSpace n → ℂ) ⊆
      tsupport (χ : TauCeti.CoordinateSpace n → ℂ) := fun z hz ↦ by
    have h1 : χ z = 1 := mem_of_mem_nhds (eventually_nhdsSet_iff_forall.mp hχ_1 z hz)
    exact subset_tsupport _ (Function.mem_support.mpr (by rw [h1]; exact one_ne_zero))
  have hχ_sub_χ' : tsupport (χ : TauCeti.CoordinateSpace n → ℂ) ⊆
      tsupport (χ' : TauCeti.CoordinateSpace n → ℂ) := fun z hz ↦ by
    have h1 : χ' z = 1 := mem_of_mem_nhds (eventually_nhdsSet_iff_forall.mp hχ'_1 z hz)
    exact subset_tsupport _ (Function.mem_support.mpr (by rw [h1]; exact one_ne_zero))
  obtain ⟨P, N, _hP_bdd, hN_bdd, hN_indep, hP_act, _hP_sym, hN_sym, _hN_mel, hPN_had⟩ :=
    exists_collarCoordDiffOp hρ atlas i ℓ ψ hψ_cs (hψ_Wi.trans inter_subset_left)
      hW'_open hW'_tgt (fun z hz ↦ hψW₀ z hz.1) hG
  have hell_N : ∀ z ∈ tsupport (φ : TauCeti.CoordinateSpace n → ℂ),
      ∀ ξ : TauCeti.CoordinateSpace (n + 1), ξ ≠ 0 →
        N.principalPoly (consCoord 0 z) ξ ≠ 0 := fun z hz ξ hξ ↦ by
    have hzW' : z ∈ W' := hχ'_W' (hχ_sub_χ' (hφ_sub_χ hz))
    have hzWi : z ∈ Wi := hφ_Wi hz
    have htail : tailCoord (consCoord 0 z) = z := tailCoord_consCoord 0 z
    rw [hN_sym (by rw [htail]; exact hzW') hξ, htail]
    have hsnd := collarLift_snd_ne_zero hρ atlas i (q := (0, z)) ⟨⟨le_rfl, c.eps_pos⟩, hzWi.1⟩ hξ
    refine homogExt_ne_zero_of_ne_zero (k : ℝ) hsnd ?_
    have hproj : (UnitTangentBundle.normalizeTangent (collarLift hρ atlas i (0, z) ξ)).proj =
        (ei.symm z).1 := by
      rw [UnitTangentBundle.normalizeTangent_proj, collarLift_proj,
        collarChartPt_val_zero hρ atlas i z]
    exact (mem_baseEllipticSet_iff c k G _).mp hzWi.2 _ hproj
  obtain ⟨Ccyl, hCcyl0, hcyl⟩ :=
    cylinder_local_elliptic_estimate N hN_bdd hN_indep φ χ χ' hφ_cs hχ_cs hχ_1 hχ'_1 hell_N r
  let R₀ : ℝ := Real.log δ - 2
  have hR₀_le : R₀ ≤ Real.log (c.eps / 10) - 2 := by
    have hlog : Real.log δ ≤ Real.log (c.eps / 10) := Real.log_le_log hδ0 hδ10
    linarith
  obtain ⟨Wψ, hWψ_val, hWψ_bd⟩ :=
    exists_collarTail_schwartz_and_bound hρ atlas i ℓ ψ hψ_cs (hψ_Wi.trans inter_subset_left) hR₀_le
  obtain ⟨Wχ, hWχ_val, hWχ_bd⟩ :=
    exists_collarTail_schwartz_and_bound hρ atlas i ℓ χ hχ_cs (hχ_Wi.trans inter_subset_left) hR₀_le
  obtain ⟨C_Wψ_r, hC_Wψ_r0, hWψ_r⟩ := hWψ_bd r
  obtain ⟨C_Wψ_m, hC_Wψ_m0, hWψ_m⟩ := hWψ_bd (r - 1)
  obtain ⟨C_Wχ, hC_Wχ0, hWχ_rk⟩ := hWχ_bd (r - (k : ℝ))
  obtain ⟨Chad_op, hChad_op0, hhad_op⟩ := hPN_had r
  let wtS : 𝓢(TauCeti.CoordinateSpace n, ℂ) :=
    closedLocSchwartz atlas.bdryCov i (ContMDiffMap.const (1 : ℂ))
  have hwt_tail := bounded_derivs_comp_tail (bounded_derivs_schwartz wtS).1
    (bounded_derivs_schwartz wtS).2
  obtain ⟨Cwt, hCwt0, hCwt⟩ := exists_norm_smul_toBessel_le r hwt_tail.1 hwt_tail.2
  have hχ_tail := bounded_derivs_comp_tail (bounded_derivs_schwartz χ).1
    (bounded_derivs_schwartz χ).2
  obtain ⟨Cχ_m, hCχ_m0, hCχ_m⟩ := exists_norm_smul_toBessel_le (r - (k : ℝ)) hχ_tail.1 hχ_tail.2
  have hχ'_tail := bounded_derivs_comp_tail (bounded_derivs_schwartz χ').1
    (bounded_derivs_schwartz χ').2
  obtain ⟨Cχ'_m, hCχ'_m0, hCχ'_m⟩ := exists_norm_smul_toBessel_le (r - 1) hχ'_tail.1 hχ'_tail.2
  have hφ_tail := bounded_derivs_comp_tail (bounded_derivs_schwartz φ).1
    (bounded_derivs_schwartz φ).2
  have hwt_tg := hasTemperateGrowth_of_bounded_derivs hwt_tail.1 hwt_tail.2
  have hφ_tg := hasTemperateGrowth_of_bounded_derivs hφ_tail.1 hφ_tail.2
  have hχ_tg := hasTemperateGrowth_of_bounded_derivs hχ_tail.1 hχ_tail.2
  have hχ'_tg := hasTemperateGrowth_of_bounded_derivs hχ'_tail.1 hχ'_tail.2
  refine ⟨Cwt * Ccyl * Cχ_m * Chad_op * C_Wψ_r, by positivity, fun R hR ↦ ?_⟩
  have hR_le_5 : R ≤ Real.log (c.eps / 5) - 2 := by
    have hlog : Real.log δ ≤ Real.log (c.eps / 5) :=
      Real.log_le_log hδ0 (hδ10.trans (by linarith [c.eps_pos]))
    linarith
  have hcutR := bounded_derivs_comp_head (n := n)
    (contDiff_collarLeftCut R) (bounded_derivs_collarLeftCut R)
  have hcutR_tg := hasTemperateGrowth_of_bounded_derivs hcutR.1 hcutR.2
  obtain ⟨Ccut_rk, hCcut_rk0, hCcut_rk⟩ :=
    exists_norm_smul_toBessel_le (r - (k : ℝ)) hcutR.1 hcutR.2
  obtain ⟨Ccut_m, hCcut_m0, hCcut_m⟩ := exists_norm_smul_toBessel_le (r - 1) hcutR.1 hcutR.2
  obtain ⟨Ccomm, hCcomm0, hcomm⟩ :=
    exists_coordDiffOp_comm_smul_bound N hN_bdd hcutR.1 hcutR.2 r
  let C1 : ℝ := Cwt * Ccyl * Ccut_rk * C_Wχ
  let C2 : ℝ := Cwt * Ccyl * (Cχ_m * Ccomm + Cχ'_m * Ccut_m) * C_Wψ_m
  refine ⟨max C1 C2, le_trans (by positivity : (0 : ℝ) ≤ C1) (le_max_left _ _), fun v hv ↦ ?_⟩
  let w_v : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := Wψ v
  let u_R : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ collarLeftCut R (p 0)) w_v
  have hlhs_eq :
      SchwartzMap.smulLeftCLM ℂ
          (fun p : TauCeti.CoordinateSpace (n + 1) ↦ collarLeftCut R (p 0))
          (bCollarLocSchwartz hρ atlas i ℓ v) =
        SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ wtS (tailCoord p))
          (SchwartzMap.smulLeftCLM ℂ
            (fun p : TauCeti.CoordinateSpace (n + 1) ↦ φ (tailCoord p)) u_R) := by
    ext p
    rw [SchwartzMap.smulLeftCLM_apply_apply hcutR_tg, SchwartzMap.smulLeftCLM_apply_apply hwt_tg,
      SchwartzMap.smulLeftCLM_apply_apply hφ_tg, SchwartzMap.smulLeftCLM_apply_apply hcutR_tg,
      bCollarLocSchwartz_apply, hWψ_val]
    simp only [smul_eq_mul]
    by_cases hcut0 : collarLeftCut R (p 0) = 0
    · rw [hcut0]; ring
    · have hp_lt_R1 : p 0 < R + 1 := by
        by_contra hge
        exact hcut0 (collarLeftCut_eq_zero_of_ge R (not_lt.mp hge))
      have hp_le_R0 : p 0 ≤ R₀ := by linarith
      have hcutR0_1 : collarLeftCut R₀ (p 0) = 1 := collarLeftCut_eq_one_of_le R₀ hp_le_R0
      have hexp_le_δ : Real.exp (p 0) ≤ δ := by
        calc Real.exp (p 0) ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
          _ = δ := Real.exp_log hδ0
      have hrad1 : radCutVal0 c (Real.exp (p 0)) = 1 :=
        radCutVal0_eq_one_of_le c (hexp_le_δ.trans hδ10)
      by_cases hpi : p ∈ collarLogOpen c atlas i
      · rw [bCollarLocFun_apply_of_mem atlas i ℓ v hpi, Set.indicator_of_mem hpi, hcutR0_1,
          one_mul, hrad1]
        have hwt_val : wtS (tailCoord p) =
            ((atlas.bdryCov.cutoff i (ei.symm (tailCoord p)) *
              √(closedChartDensity atlas.bdryCov i (tailCoord p)) : ℝ) : ℂ) := by
          rw [show wtS (tailCoord p) =
              closedLocFun atlas.bdryCov i (ContMDiffMap.const (1 : ℂ)) (tailCoord p) from
              closedLocSchwartz_apply _ _ _ _,
            closedLocFun_apply_of_mem atlas.bdryCov i _ hpi.2]
          exact mul_one _
        rw [hwt_val]
        by_cases hcc : tailCoord p ∈ closedChartCompact atlas.bdryCov i
        · by_cases hxK : collarRawParam atlas i p ∈ K
          · have hsrc := collarRawParam_mem_collarChartSource atlas i hpi
            have hcol : collarRawParam atlas i p ∈ (c.collarOpens : Set X) := hsrc.2.1
            have hrho : ρ (collarRawParam atlas i p) = Real.exp (p 0) :=
              rho_collarRawParam atlas i hpi.1
            have ht : Real.exp (p 0) ∈ Set.Ico (0 : ℝ) c.eps :=
              ⟨(Real.exp_pos _).le, by
                calc Real.exp (p 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hpi.1
                  _ = c.eps := Real.exp_log c.eps_pos⟩
            have hproj : collarBdryProj c ⟨collarRawParam atlas i p, hcol⟩ =
                ei.symm (tailCoord p) := by
              have hsub : (⟨collarRawParam atlas i p, hcol⟩ : c.collarOpens) =
                  ⟨collarParam c (ei.symm (tailCoord p)) ht,
                    collarParam_mem_collarOpens c _ ht⟩ :=
                Subtype.ext (collarRawParam_of_lt atlas i hpi.1)
              rw [hsub]
              exact collarBdryProj_collarParam c _ ht
            have hyU : ei.symm (tailCoord p) ∈ U_bdry := by
              rw [← hproj]
              exact hK_proj _ hcol hxK (by rwa [hrho])
            have hzKi : tailCoord p ∈ K_i :=
              ⟨ei.symm (tailCoord p), ⟨⟨tailCoord p, hcc, rfl⟩, subset_closure hyU⟩,
                ei.right_inv hpi.2⟩
            have hφ1 : φ (tailCoord p) = 1 :=
              mem_of_mem_nhds (eventually_nhdsSet_iff_forall.mp hφ_1 _ hzKi)
            have hψ1 : ψ (tailCoord p) = 1 :=
              hψW₀ (tailCoord p) (hχ'_W' (hχ_sub_χ' (hφ_sub_χ (subset_tsupport _
                (Function.mem_support.mpr (by rw [hφ1]; exact one_ne_zero)))))).1
            rw [hφ1, hψ1]
            dsimp only [ei]
            simp only [Complex.ofReal_mul, Complex.ofReal_one, neg_mul]
            ring
          · rw [hv _ hxK]; ring
        · have hcut_b0 : atlas.bdryCov.cutoff i (ei.symm (tailCoord p)) = 0 := by
            have hnt : ei.symm (tailCoord p) ∉ tsupport (atlas.bdryCov.cutoff i : _ → ℝ) :=
              fun hmem ↦ hcc ⟨ei.symm (tailCoord p), hmem, ei.right_inv hpi.2⟩
            exact image_eq_zero_of_notMem_tsupport hnt
          rw [hcut_b0]; simp
      · rw [bCollarLocFun_apply_of_notMem atlas i ℓ v hpi, Set.indicator_of_notMem hpi]
        ring
  have hpieceA_eq :
      SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ χ (tailCoord p))
          (SchwartzMap.smulLeftCLM ℂ
            (fun p : TauCeti.CoordinateSpace (n + 1) ↦ collarLeftCut R (p 0))
            (P.applySchwartzMap w_v)) =
        SchwartzMap.smulLeftCLM ℂ
          (fun p : TauCeti.CoordinateSpace (n + 1) ↦ collarLeftCut R (p 0)) (Wχ (G v)) := by
    ext p
    rw [SchwartzMap.smulLeftCLM_apply_apply hχ_tg, SchwartzMap.smulLeftCLM_apply_apply hcutR_tg,
      SchwartzMap.smulLeftCLM_apply_apply hcutR_tg, P.applySchwartzMap_apply _hP_bdd, hWχ_val]
    simp only [smul_eq_mul]
    by_cases hcut0 : collarLeftCut R (p 0) = 0
    · rw [hcut0]; ring
    · by_cases hzχ : tailCoord p ∈ tsupport (χ : TauCeti.CoordinateSpace n → ℂ)
      · have hp_lt_R1 : p 0 < R + 1 := by
          by_contra hge
          exact hcut0 (collarLeftCut_eq_zero_of_ge R (not_lt.mp hge))
        have hp_lt_R0 : p 0 < R₀ := by linarith
        have hp_lt_5 : p 0 < Real.log (c.eps / 5) := by linarith [hR_le_5]
        have hp_lt_eps : p 0 < Real.log c.eps := by
          have : Real.log (c.eps / 5) < Real.log c.eps :=
            Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos])
          linarith
        have hzW' : tailCoord p ∈ W' := hχ'_W' (hχ_sub_χ' hzχ)
        have hpi : p ∈ collarLogOpen c atlas i := ⟨hp_lt_eps, hW'_tgt hzW'⟩
        have hw_ev : (w_v : TauCeti.CoordinateSpace (n + 1) → ℂ) =ᶠ[𝓝 p]
            fun q ↦ ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * v.1 (collarRawParam atlas i q) := by
          have h1 : ∀ᶠ q in 𝓝 p, q 0 < R₀ :=
            (isOpen_lt (headCLM n).continuous (continuous_const (y := R₀))).mem_nhds hp_lt_R0
          have h2 : ∀ᶠ q in 𝓝 p, tailCoord q ∈ W' :=
            (hW'_open.preimage (tailCLM n).continuous).mem_nhds hzW'
          have h3 : ∀ᶠ q in 𝓝 p, q ∈ collarLogOpen c atlas i :=
            (isOpen_collarLogOpen c atlas i).mem_nhds hpi
          filter_upwards [h1, h2, h3] with q hqR0 hqW' hqi
          rw [hWψ_val, Set.indicator_of_mem hqi, collarLeftCut_eq_one_of_le R₀ hqR0.le,
            hψW₀ (tailCoord q) hqW'.1, one_mul, one_mul]
        rw [Set.indicator_of_mem hpi, hP_act v w_v hp_lt_5 hzW' hw_ev,
          collarLeftCut_eq_one_of_le R₀ hp_lt_R0.le, one_mul]
        ring
      · have hχ0 : χ (tailCoord p) = 0 := image_eq_zero_of_notMem_tsupport hzχ
        rw [hχ0, zero_mul]
        symm
        by_cases hpi : p ∈ collarLogOpen c atlas i
        · rw [Set.indicator_of_mem hpi, hχ0]; ring
        · rw [Set.indicator_of_notMem hpi, mul_zero]
  have hNuR_decomp :
      SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ χ (tailCoord p))
          (N.applySchwartzMap u_R) =
        SchwartzMap.smulLeftCLM ℂ
            (fun p : TauCeti.CoordinateSpace (n + 1) ↦ collarLeftCut R (p 0)) (Wχ (G v)) -
          SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ χ (tailCoord p))
            (SchwartzMap.smulLeftCLM ℂ
              (fun p : TauCeti.CoordinateSpace (n + 1) ↦ collarLeftCut R (p 0))
              (P.applySchwartzMap w_v - N.applySchwartzMap w_v)) +
          SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ χ (tailCoord p))
            (N.applySchwartzMap u_R -
              SchwartzMap.smulLeftCLM ℂ
                (fun p : TauCeti.CoordinateSpace (n + 1) ↦ collarLeftCut R (p 0))
                (N.applySchwartzMap w_v)) := by
    rw [← hpieceA_eq]
    simp only [map_sub]
    abel
  have hNuR_bd :
      ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
          (SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ χ (tailCoord p))
            (N.applySchwartzMap u_R))‖ ≤
        Ccut_rk * C_Wχ * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
        Cχ_m * Chad_op * C_Wψ_r * Real.exp R * ‖embedDotSmoothConst hρ atlas r ℓ v‖ +
        Cχ_m * Ccomm * C_Wψ_m * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
    rw [hNuR_decomp, map_add, map_sub]
    have hA : ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
          (SchwartzMap.smulLeftCLM ℂ
            (fun p : TauCeti.CoordinateSpace (n + 1) ↦ collarLeftCut R (p 0)) (Wχ (G v)))‖ ≤
        Ccut_rk * C_Wχ * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ := by
      calc _ ≤ Ccut_rk * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2 (Wχ (G v))‖ :=
            hCcut_rk _
        _ ≤ Ccut_rk * (C_Wχ * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖) :=
            mul_le_mul_of_nonneg_left (hWχ_rk (G v)) hCcut_rk0
        _ = _ := by ring
    have hB : ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
          (SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ χ (tailCoord p))
            (SchwartzMap.smulLeftCLM ℂ
              (fun p : TauCeti.CoordinateSpace (n + 1) ↦ collarLeftCut R (p 0))
              (P.applySchwartzMap w_v - N.applySchwartzMap w_v)))‖ ≤
        Cχ_m * Chad_op * C_Wψ_r * Real.exp R * ‖embedDotSmoothConst hρ atlas r ℓ v‖ := by
      calc _ ≤ Cχ_m * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
              (SchwartzMap.smulLeftCLM ℂ
                (fun p : TauCeti.CoordinateSpace (n + 1) ↦ collarLeftCut R (p 0))
                (P.applySchwartzMap w_v - N.applySchwartzMap w_v))‖ := hCχ_m _
        _ ≤ Cχ_m * (Chad_op * Real.exp R * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 w_v‖) :=
            mul_le_mul_of_nonneg_left (hhad_op R hR_le_5 w_v) hCχ_m0
        _ ≤ Cχ_m * (Chad_op * Real.exp R * (C_Wψ_r * ‖embedDotSmoothConst hρ atlas r ℓ v‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hWψ_r v) (by positivity)) hCχ_m0
        _ = _ := by ring
    have hC : ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
          (SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ χ (tailCoord p))
            (N.applySchwartzMap u_R -
              SchwartzMap.smulLeftCLM ℂ
                (fun p : TauCeti.CoordinateSpace (n + 1) ↦ collarLeftCut R (p 0))
                (N.applySchwartzMap w_v)))‖ ≤
        Cχ_m * Ccomm * C_Wψ_m * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
      calc _ ≤ Cχ_m * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
              (N.applySchwartzMap u_R -
                SchwartzMap.smulLeftCLM ℂ
                  (fun p : TauCeti.CoordinateSpace (n + 1) ↦ collarLeftCut R (p 0))
                  (N.applySchwartzMap w_v))‖ := hCχ_m _
        _ ≤ Cχ_m * (Ccomm * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 w_v‖) :=
            mul_le_mul_of_nonneg_left (hcomm w_v) hCχ_m0
        _ ≤ Cχ_m * (Ccomm * (C_Wψ_m * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hWψ_m v) hCcomm0) hCχ_m0
        _ = _ := by ring
    calc ‖_ - _ + _‖ ≤ ‖_ - _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ (‖_‖ + ‖_‖) + ‖_‖ := add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ _ := by linarith
  have huR_m_bd :
      ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2
          (SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ χ' (tailCoord p))
            u_R)‖ ≤
        Cχ'_m * Ccut_m * C_Wψ_m * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
    calc _ ≤ Cχ'_m * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 u_R‖ := hCχ'_m _
      _ ≤ Cχ'_m * (Ccut_m * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2 w_v‖) :=
          mul_le_mul_of_nonneg_left (hCcut_m w_v) hCχ'_m0
      _ ≤ Cχ'_m * (Ccut_m * (C_Wψ_m * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hWψ_m v) hCcut_m0) hCχ'_m0
      _ = _ := by ring
  rw [hlhs_eq]
  have hcyl_v := hcyl u_R
  have hstep : ‖SchwartzMap.toBesselPotentialSpaceCLM r 2
        (SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ wtS (tailCoord p))
          (SchwartzMap.smulLeftCLM ℂ
            (fun p : TauCeti.CoordinateSpace (n + 1) ↦ φ (tailCoord p)) u_R))‖ ≤
      Cwt * Ccyl * Cχ_m * Chad_op * C_Wψ_r * Real.exp R * ‖embedDotSmoothConst hρ atlas r ℓ v‖ +
      C1 * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
      C2 * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
    calc _ ≤ Cwt * ‖SchwartzMap.toBesselPotentialSpaceCLM r 2
            (SchwartzMap.smulLeftCLM ℂ
              (fun p : TauCeti.CoordinateSpace (n + 1) ↦ φ (tailCoord p)) u_R)‖ := hCwt _
      _ ≤ Cwt * (Ccyl * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - (k : ℝ)) 2
              (SchwartzMap.smulLeftCLM ℂ
                (fun p : TauCeti.CoordinateSpace (n + 1) ↦ χ (tailCoord p))
                (N.applySchwartzMap u_R))‖ +
            Ccyl * ‖SchwartzMap.toBesselPotentialSpaceCLM (r - 1) 2
              (SchwartzMap.smulLeftCLM ℂ
                (fun p : TauCeti.CoordinateSpace (n + 1) ↦ χ' (tailCoord p)) u_R)‖) :=
          mul_le_mul_of_nonneg_left hcyl_v hCwt0
      _ ≤ Cwt * (Ccyl * (Ccut_rk * C_Wχ * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
              Cχ_m * Chad_op * C_Wψ_r * Real.exp R * ‖embedDotSmoothConst hρ atlas r ℓ v‖ +
              Cχ_m * Ccomm * C_Wψ_m * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖) +
            Ccyl * (Cχ'_m * Ccut_m * C_Wψ_m * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖)) := by
          refine mul_le_mul_of_nonneg_left ?_ hCwt0
          exact add_le_add (mul_le_mul_of_nonneg_left hNuR_bd hCcyl0)
            (mul_le_mul_of_nonneg_left huR_m_bd hCcyl0)
      _ = _ := by dsimp only [C1, C2]; ring
  calc _ ≤ Cwt * Ccyl * Cχ_m * Chad_op * C_Wψ_r * Real.exp R *
          ‖embedDotSmoothConst hρ atlas r ℓ v‖ +
        C1 * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
        C2 * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := hstep
    _ ≤ _ := by
        gcongr
        · exact le_max_left C1 C2
        · exact le_max_right C1 C2

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma exists_nearBdry_compactBand_bound (hρ : IsSmoothBoundaryDefFun ρ) {c : RhoCollar ρ}
    (atlas : BChartAtlas c) (i : Fin atlas.bdryCov.count)
    {k : ℕ} {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    {K : Set X} (hK : IsClosed K) (hK_sub : K ⊆ baseEllipticSet c k G)
    (hK_le : ∀ x ∈ K, ρ x ≤ c.eps / 7) (r ℓ R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : vanishingToInfiniteOrder ρ, (∀ x ∉ K, v.1 x = 0) →
      ‖SchwartzMap.toBesselPotentialSpaceCLM r 2
          (SchwartzMap.smulLeftCLM ℂ
            (fun p : TauCeti.CoordinateSpace (n + 1) ↦ 1 - collarLeftCut R (p 0))
            (bCollarLocSchwartz hρ atlas i ℓ v))‖ ≤
        C * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
        C * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (atlas.bdryCov.center i)
  obtain ⟨hK_cut, V_K, _hVK_open, hKVK, hhK_sub, hhK_1⟩ :=
    exists_contMDiff_cutoff_between (n := n) hK
      ((isOpen_lt ρ.contMDiff.continuous (continuous_const (y := c.eps / 6))).inter
        (isOpen_baseEllipticSet c k G))
      fun x hx ↦
        ⟨lt_of_le_of_lt (hK_le x hx) (div_lt_div_of_pos_left c.eps_pos (by norm_num) (by norm_num)),
          hK_sub hx⟩
  obtain ⟨ψ_b, hψb_cs, hψb_tgt, hψb_1⟩ := exists_complex_schwartz_cutoff_between
    (isCompact_closedChartCompact atlas.bdryCov i) ei.open_target
    (closedChartCompact_subset_target atlas.bdryCov i)
  obtain ⟨W₀, hW₀_open, hccW₀, hψW₀⟩ := exists_open_of_eventually_eq_one_coord hψb_1
  let W_b : Set (TauCeti.CoordinateSpace n) := W₀ ∩ ei.target
  have hWb_open : IsOpen W_b := hW₀_open.inter ei.open_target
  obtain ⟨P, _N, _hP_bdd, _hN_bdd, _hN_indep, hP_act, hP_sym, _hN_sym, _hN_mel, _hPN_had⟩ :=
    exists_collarCoordDiffOp hρ atlas i ℓ ψ_b hψb_cs hψb_tgt hWb_open inter_subset_right
      (fun z hz ↦ hψW₀ z hz.1) hG
  let O_b : Set (TauCeti.CoordinateSpace (n + 1)) :=
    {p | p 0 < Real.log (c.eps / 5) ∧ tailCoord p ∈ W_b} ∩
      collarRawParam atlas i ⁻¹' baseEllipticSet c k G
  have hOb_sub_col : O_b ⊆ collarLogOpen c atlas i := fun p hp ↦
    ⟨lt_trans hp.1.1 (Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos])),
      hp.1.2.2⟩
  have hOb_open : IsOpen O_b := by
    have h1 : IsOpen {p : TauCeti.CoordinateSpace (n + 1) |
        p 0 < Real.log (c.eps / 5) ∧ tailCoord p ∈ W_b} :=
      (isOpen_lt (headCLM n).continuous (continuous_const (y := Real.log (c.eps / 5)))).inter
        (hWb_open.preimage (tailCLM n).continuous)
    have h1_sub : {p : TauCeti.CoordinateSpace (n + 1) |
        p 0 < Real.log (c.eps / 5) ∧ tailCoord p ∈ W_b} ⊆ collarLogOpen c atlas i := fun p hp ↦
      ⟨lt_trans hp.1 (Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos])), hp.2.2⟩
    exact ((contMDiffOn_collarRawParam atlas i).continuousOn.mono h1_sub).isOpen_inter_preimage
      h1 (isOpen_baseEllipticSet c k G)
  let K_box : Set (TauCeti.CoordinateSpace (n + 1)) :=
    (consCoordMeasEquiv n) ''
      (Set.Icc R (Real.log (c.eps / 6)) ×ˢ closedChartCompact atlas.bdryCov i)
  have hKbox_comp : IsCompact K_box := by
    have hcont : Continuous (consCoordMeasEquiv n :
        ℝ × TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace (n + 1)) := by
      have h1 : (consCoordMeasEquiv n : ℝ × TauCeti.CoordinateSpace n → _) = consCoordCLM n := by
        funext q
        exact (consCoordMeasEquiv_apply (n := n) q.1 q.2).trans (consCoordCLM_apply n q).symm
      rw [h1]
      exact (consCoordCLM n).continuous
    exact (isCompact_Icc.prod (isCompact_closedChartCompact atlas.bdryCov i)).image hcont
  have hKbox_col : K_box ⊆ collarLogOpen c atlas i := by
    rintro _ ⟨⟨t, z⟩, ⟨⟨_, ht⟩, hz⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [consCoordMeasEquiv_apply, consCoord_zero]
      exact lt_of_le_of_lt ht (Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos]))
    · simp only [consCoordMeasEquiv_apply, tailCoord_consCoord]
      exact closedChartCompact_subset_target atlas.bdryCov i hz
  let K_b : Set (TauCeti.CoordinateSpace (n + 1)) :=
    K_box ∩ collarRawParam atlas i ⁻¹' tsupport (hK_cut : X → ℂ)
  have hKb_comp : IsCompact K_b := by
    have hcl : IsClosed K_b := by
      rw [← closure_subset_iff_isClosed]
      intro p hp
      have hpbox : p ∈ K_box :=
        hKbox_comp.isClosed.closure_subset (closure_mono inter_subset_left hp)
      refine ⟨hpbox, ?_⟩
      have hcont : ContinuousAt (collarRawParam atlas i) p :=
        ((contMDiffOn_collarRawParam atlas i).continuousOn.continuousAt
          ((isOpen_collarLogOpen c atlas i).mem_nhds (hKbox_col hpbox)))
      by_contra hnot
      have hnhds : collarRawParam atlas i ⁻¹' (tsupport (hK_cut : X → ℂ))ᶜ ∈ 𝓝 p :=
        hcont.preimage_mem_nhds ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot)
      obtain ⟨q, hq1, hq2⟩ := mem_closure_iff_nhds.mp hp _ hnhds
      exact hq1 hq2.2
    exact hKbox_comp.of_isClosed_subset hcl inter_subset_left
  have hKb_Ob : K_b ⊆ O_b := by
    rintro p ⟨⟨⟨t, z⟩, ⟨⟨_, ht⟩, hz⟩, rfl⟩, hph⟩
    refine ⟨⟨?_, ?_⟩, (hhK_sub hph).2⟩
    · simp only [consCoordMeasEquiv_apply, consCoord_zero]
      exact lt_of_le_of_lt ht (Real.log_lt_log (by linarith [c.eps_pos]) (by linarith [c.eps_pos]))
    · simp only [consCoordMeasEquiv_apply, tailCoord_consCoord]
      exact ⟨hccW₀ hz, closedChartCompact_subset_target atlas.bdryCov i hz⟩
  let wtS : 𝓢(TauCeti.CoordinateSpace n, ℂ) :=
    closedLocSchwartz atlas.bdryCov i (ContMDiffMap.const (1 : ℂ))
  let αFun : TauCeti.CoordinateSpace (n + 1) → ℂ := (collarLogOpen c atlas i).indicator fun q ↦
    (1 - collarLeftCut R (q 0)) * ((radCutVal0 c (Real.exp (q 0)) : ℝ) : ℂ) *
      wtS (tailCoord q) * hK_cut (collarRawParam atlas i q)
  have hα_zero : ∀ p ∉ K_b, αFun p = 0 := fun p hp ↦ by
    by_cases hpi : p ∈ collarLogOpen c atlas i
    · dsimp only [αFun]
      rw [Set.indicator_of_mem hpi]
      by_cases hpR : R ≤ p 0
      · by_cases hcc : tailCoord p ∈ closedChartCompact atlas.bdryCov i
        · by_cases hph : collarRawParam atlas i p ∈ tsupport (hK_cut : X → ℂ)
          · have hlt6 : ρ (collarRawParam atlas i p) < c.eps / 6 := (hhK_sub hph).1
            rw [rho_collarRawParam atlas i hpi.1] at hlt6
            have hp6 : p 0 ≤ Real.log (c.eps / 6) := by
              rw [← Real.exp_le_exp, Real.exp_log (by linarith [c.eps_pos])]
              exact hlt6.le
            exfalso
            refine hp ⟨⟨(p 0, tailCoord p), ⟨⟨hpR, hp6⟩, hcc⟩, ?_⟩, hph⟩
            exact (consCoordMeasEquiv_apply (n := n) (p 0) (tailCoord p)).trans
              (consCoord_head_tail p)
          · rw [image_eq_zero_of_notMem_tsupport hph, mul_zero]
        · have hcut_b0 : atlas.bdryCov.cutoff i (ei.symm (tailCoord p)) = 0 := by
            have hnt : ei.symm (tailCoord p) ∉ tsupport (atlas.bdryCov.cutoff i : _ → ℝ) :=
              fun hmem ↦ hcc ⟨ei.symm (tailCoord p), hmem, ei.right_inv hpi.2⟩
            exact image_eq_zero_of_notMem_tsupport hnt
          have hwt0 : wtS (tailCoord p) = 0 := by
            rw [show wtS (tailCoord p) =
                closedLocFun atlas.bdryCov i (ContMDiffMap.const (1 : ℂ)) (tailCoord p) from
                closedLocSchwartz_apply _ _ _ _,
              closedLocFun_apply_of_mem atlas.bdryCov i _ hpi.2, hcut_b0]
            simp
          rw [hwt0]; ring
      · rw [collarLeftCut_eq_one_of_le R (le_of_not_ge hpR), sub_self]; ring
    · exact Set.indicator_of_notMem hpi _
  have hα_cs : HasCompactSupport αFun := HasCompactSupport.intro hKb_comp hα_zero
  have hα_tsub : tsupport αFun ⊆ O_b :=
    (closure_minimal (fun _ hz ↦ by by_contra hm; exact hz (hα_zero _ hm))
      hKb_comp.isClosed).trans hKb_Ob
  have hα_cd : ContDiff ℝ ∞ αFun := by
    have hon : ContDiffOn ℝ ∞ αFun (collarLogOpen c atlas i) := by
      have h1 : ContDiffOn ℝ ∞ (fun q : TauCeti.CoordinateSpace (n + 1) ↦
          1 - collarLeftCut R (q 0)) (collarLogOpen c atlas i) :=
        (contDiff_const.sub ((contDiff_collarLeftCut R).comp (headCLM n).contDiff)).contDiffOn
      have h2 : ContDiffOn ℝ ∞ (fun q : TauCeti.CoordinateSpace (n + 1) ↦
          ((radCutVal0 c (Real.exp (q 0)) : ℝ) : ℂ)) (collarLogOpen c atlas i) :=
        ((bounded_derivs_radCutVal0_exp c).1.comp (headCLM n).contDiff).contDiffOn
      have h3 : ContDiffOn ℝ ∞ (fun q : TauCeti.CoordinateSpace (n + 1) ↦ wtS (tailCoord q))
          (collarLogOpen c atlas i) := (wtS.smooth'.comp (tailCLM n).contDiff).contDiffOn
      have h4 : ContDiffOn ℝ ∞ (fun q ↦ hK_cut (collarRawParam atlas i q))
          (collarLogOpen c atlas i) :=
        contMDiffOn_iff_contDiffOn.mp
          (hK_cut.contMDiff.comp_contMDiffOn (contMDiffOn_collarRawParam atlas i))
      exact (((h1.mul h2).mul h3).mul h4).congr fun _ hz ↦ Set.indicator_of_mem hz _
    refine contDiff_iff_contDiffAt.mpr fun p ↦ ?_
    by_cases hp : p ∈ collarLogOpen c atlas i
    · exact hon.contDiffAt ((isOpen_collarLogOpen c atlas i).mem_nhds hp)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem
          (hKb_comp.isClosed.isOpen_compl.mem_nhds fun hm ↦ hp (hOb_sub_col (hKb_Ob hm)))
          fun _ hw ↦ hα_zero _ hw)
  let α : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := hα_cs.toSchwartzMap hα_cd
  have hα_coe : (α : TauCeti.CoordinateSpace (n + 1) → ℂ) = αFun :=
    funext (HasCompactSupport.toSchwartzMap_toFun hα_cs hα_cd)
  have hα_cs' : HasCompactSupport (α : TauCeti.CoordinateSpace (n + 1) → ℂ) := hα_coe ▸ hα_cs
  have hα_Ob : tsupport (α : TauCeti.CoordinateSpace (n + 1) → ℂ) ⊆ O_b := hα_coe ▸ hα_tsub
  obtain ⟨χ, hχ_cs, hχ_Ob, hχ_1⟩ := exists_complex_schwartz_cutoff_between hα_cs' hOb_open hα_Ob
  obtain ⟨χ', hχ'_cs, hχ'_Ob, hχ'_1⟩ := exists_complex_schwartz_cutoff_between hχ_cs hOb_open hχ_Ob
  have hα_sub_χ : tsupport (α : TauCeti.CoordinateSpace (n + 1) → ℂ) ⊆
      tsupport (χ : TauCeti.CoordinateSpace (n + 1) → ℂ) := fun z hz ↦ by
    have h1 : χ z = 1 := mem_of_mem_nhds (eventually_nhdsSet_iff_forall.mp hχ_1 z hz)
    exact subset_tsupport _ (Function.mem_support.mpr (by rw [h1]; exact one_ne_zero))
  have hell : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ p ∈ tsupport (α : TauCeti.CoordinateSpace (n + 1) → ℂ),
      ∀ ξ : TauCeti.CoordinateSpace (n + 1), c₀ * ‖ξ‖ ^ k ≤ ‖P.principalPoly p ξ‖ := by
    refine P.exists_elliptic_bound_on_compact hα_cs' (fun p hp ξ hξ1 ↦ ?_) (fun h0 ↦ by omega)
    have hpO : p ∈ O_b := hα_Ob hp
    have hpi : p ∈ collarLogOpen c atlas i := hOb_sub_col hpO
    have hξ0 : ξ ≠ 0 := fun h0 ↦ by simp [h0] at hξ1
    rw [hP_sym hpO.1.1.le hpO.1.2 hξ0]
    have ht_mem : Real.exp (p 0) ∈ Set.Ico (0 : ℝ) c.eps :=
      ⟨(Real.exp_pos _).le, by
        calc Real.exp (p 0) < Real.exp (Real.log c.eps) := Real.exp_lt_exp.mpr hpi.1
          _ = c.eps := Real.exp_log c.eps_pos⟩
    have hsnd := collarLift_snd_ne_zero hρ atlas i (q := (Real.exp (p 0), tailCoord p))
      ⟨ht_mem, hpi.2⟩ hξ0
    refine homogExt_ne_zero_of_ne_zero (k : ℝ) hsnd ?_
    have hproj : (UnitTangentBundle.normalizeTangent
        (collarLift hρ atlas i (Real.exp (p 0), tailCoord p) ξ)).proj =
        collarRawParam atlas i p := by
      rw [UnitTangentBundle.normalizeTangent_proj, collarLift_proj,
        collarChartPt_val_exp_tail atlas i hpi.1]
    exact (mem_baseEllipticSet_iff c k G _).mp hpO.2 _ hproj
  obtain ⟨Cell, hCell0, hell_est⟩ :=
    local_elliptic_estimate_one_step P α χ hα_cs' hχ_cs hχ_1 hell r
  obtain ⟨C1, hC10, hC1⟩ := exists_compactCollarPullback_bound hρ atlas (r - (k : ℝ)) ℓ i χ hχ_cs
    (hχ_Ob.trans hOb_sub_col)
  obtain ⟨C2, hC20, hC2⟩ := exists_compactCollarPullback_bound hρ atlas (r - 1) ℓ i χ hχ_cs
    (hχ_Ob.trans hOb_sub_col)
  have hcut_sub_cd : ContDiff ℝ ∞ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
      1 - collarLeftCut R (p 0)) :=
    contDiff_const.sub ((contDiff_collarLeftCut R).comp (headCLM n).contDiff)
  have hcut_sub_bd : ∀ m : ℕ, ∃ C, ∀ p : TauCeti.CoordinateSpace (n + 1),
      ‖iteratedFDeriv ℝ m (fun q : TauCeti.CoordinateSpace (n + 1) ↦
        1 - collarLeftCut R (q 0)) p‖ ≤ C := by
    have hbd1 : ∀ m : ℕ, ∃ C, ∀ x : ℝ, ‖iteratedFDeriv ℝ m (fun t ↦ 1 - collarLeftCut R t) x‖ ≤ C :=
      bounded_derivs_of_eventually_const (contDiff_const.sub (contDiff_collarLeftCut R))
        (a := R) (b := R + 1)
        (fun x hx ↦ by rw [collarLeftCut_eq_one_of_le R hx, collarLeftCut_eq_one_of_le R le_rfl])
        (fun x hx ↦ by rw [collarLeftCut_eq_zero_of_ge R hx, collarLeftCut_eq_zero_of_ge R le_rfl])
    exact (bounded_derivs_comp_head (contDiff_const.sub (contDiff_collarLeftCut R)) hbd1).2
  have hcut_sub_tg := hasTemperateGrowth_of_bounded_derivs hcut_sub_cd hcut_sub_bd
  refine ⟨max (Cell * C1) (Cell * C2), le_trans (by positivity) (le_max_left _ _), fun v hv ↦ ?_⟩
  let wFun : TauCeti.CoordinateSpace (n + 1) → ℂ := (collarLogOpen c atlas i).indicator fun q ↦
    χ' q * (((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * v.1 (collarRawParam atlas i q))
  have hv_col_cd : ContDiffOn ℝ ∞ (fun q : TauCeti.CoordinateSpace (n + 1) ↦
      ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * v.1 (collarRawParam atlas i q))
      (collarLogOpen c atlas i) := by
    have hexp : ContDiffOn ℝ ∞ (fun q : TauCeti.CoordinateSpace (n + 1) ↦
        ((Real.exp (-ℓ * q 0) : ℝ) : ℂ)) (collarLogOpen c atlas i) :=
      (Complex.ofRealCLM.contDiff.comp
        (Real.contDiff_exp.comp (contDiff_const.mul (headCLM n).contDiff))).contDiffOn
    have hvcd : ContDiffOn ℝ ∞ (fun q ↦ v.1 (collarRawParam atlas i q))
        (collarLogOpen c atlas i) :=
      contMDiffOn_iff_contDiffOn.mp
        (v.1.contMDiff.comp_contMDiffOn (contMDiffOn_collarRawParam atlas i))
    exact hexp.mul hvcd
  have hw_cs : HasCompactSupport wFun :=
    HasCompactSupport.intro hχ'_cs fun q hq ↦ by
      dsimp only [wFun]
      by_cases hqi : q ∈ collarLogOpen c atlas i
      · rw [Set.indicator_of_mem hqi, image_eq_zero_of_notMem_tsupport hq, zero_mul]
      · exact Set.indicator_of_notMem hqi _
  have hw_cd : ContDiff ℝ ∞ wFun :=
    contDiff_indicator_of_tsupport_subset (isOpen_collarLogOpen c atlas i)
      (hχ'_Ob.trans hOb_sub_col) hv_col_cd
  let w : 𝓢(TauCeti.CoordinateSpace (n + 1), ℂ) := hw_cs.toSchwartzMap hw_cd
  have hw_apply : ∀ q, w q = wFun q := HasCompactSupport.toSchwartzMap_toFun hw_cs hw_cd
  have hlhs_eq :
      SchwartzMap.smulLeftCLM ℂ (α : TauCeti.CoordinateSpace (n + 1) → ℂ) w =
        SchwartzMap.smulLeftCLM ℂ
          (fun p : TauCeti.CoordinateSpace (n + 1) ↦ 1 - collarLeftCut R (p 0))
          (bCollarLocSchwartz hρ atlas i ℓ v) := by
    ext p
    rw [SchwartzMap.smulLeftCLM_apply_apply α.hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply hcut_sub_tg, smul_eq_mul, smul_eq_mul,
      hw_apply, bCollarLocSchwartz_apply, hα_coe]
    by_cases hpi : p ∈ collarLogOpen c atlas i
    · rw [bCollarLocFun_apply_of_mem atlas i ℓ v hpi]
      dsimp only [αFun, wFun]
      rw [Set.indicator_of_mem hpi, Set.indicator_of_mem hpi]
      have hwt_val : wtS (tailCoord p) =
          ((atlas.bdryCov.cutoff i (ei.symm (tailCoord p)) *
            √(closedChartDensity atlas.bdryCov i (tailCoord p)) : ℝ) : ℂ) := by
        rw [show wtS (tailCoord p) =
            closedLocFun atlas.bdryCov i (ContMDiffMap.const (1 : ℂ)) (tailCoord p) from
            closedLocSchwartz_apply _ _ _ _,
          closedLocFun_apply_of_mem atlas.bdryCov i _ hpi.2]
        exact mul_one _
      rw [hwt_val]
      by_cases hpα : p ∈ tsupport (α : TauCeti.CoordinateSpace (n + 1) → ℂ)
      · have hχ'1 : χ' p = 1 :=
          mem_of_mem_nhds (eventually_nhdsSet_iff_forall.mp hχ'_1 p (hα_sub_χ hpα))
        rw [hχ'1, one_mul]
        by_cases hxK : collarRawParam atlas i p ∈ K
        · rw [hhK_1 _ (hKVK hxK), mul_one]
          simp only [Complex.ofReal_mul]
          ring
        · rw [hv _ hxK]; ring
      · have hα0 : α p = 0 := image_eq_zero_of_notMem_tsupport hpα
        rw [hα_coe] at hα0
        dsimp only [αFun] at hα0
        rw [Set.indicator_of_mem hpi, hwt_val] at hα0
        rw [hα0, zero_mul]
        by_cases hxK : collarRawParam atlas i p ∈ K
        · rw [hhK_1 _ (hKVK hxK), mul_one] at hα0
          symm
          calc (1 - collarLeftCut R (p 0)) *
                (((Real.exp (-ℓ * p 0) * radCutVal0 c (Real.exp (p 0)) *
                  atlas.bdryCov.cutoff i (ei.symm (tailCoord p)) *
                  √(closedChartDensity atlas.bdryCov i (tailCoord p)) : ℝ) : ℂ) *
                  v.1 (collarRawParam atlas i p))
              = ((1 - collarLeftCut R (p 0)) * (radCutVal0 c (Real.exp (p 0)) : ℂ) *
                  ((atlas.bdryCov.cutoff i (ei.symm (tailCoord p)) *
                    √(closedChartDensity atlas.bdryCov i (tailCoord p)) : ℝ) : ℂ)) *
                  ((Real.exp (-ℓ * p 0) : ℂ) * v.1 (collarRawParam atlas i p)) := by
                  simp only [Complex.ofReal_mul]; ring
            _ = 0 := by rw [hα0, zero_mul]
        · rw [hv _ hxK]; ring
    · rw [bCollarLocFun_apply_of_notMem atlas i ℓ v hpi]
      dsimp only [αFun, wFun]
      rw [Set.indicator_of_notMem hpi, Set.indicator_of_notMem hpi]
      ring
  have hG1 : ∀ p, ((hχ_cs.mul_right (f' := P.applySchwartz w)).toSchwartzMap
        (χ.smooth'.mul (by
          have hfun : P.applySchwartz w = TauCeti.quantizeSchwartzValue P.toSymbol.coefficient w :=
            funext fun y ↦ (P.quantizeSchwartzValue_toSymbol w y).symm
          rw [hfun]
          exact P.toSymbol.contDiff_quantizeSchwartzValue w))) p =
      (collarLogOpen c atlas i).indicator
        (fun q ↦ χ q * ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * (G v).1 (collarRawParam atlas i q)) p := by
    intro p
    rw [HasCompactSupport.toSchwartzMap_toFun]
    by_cases hpχ : p ∈ tsupport (χ : TauCeti.CoordinateSpace (n + 1) → ℂ)
    · have hpO : p ∈ O_b := hχ_Ob hpχ
      have hpi : p ∈ collarLogOpen c atlas i := hOb_sub_col hpO
      have hw_ev : (w : TauCeti.CoordinateSpace (n + 1) → ℂ) =ᶠ[𝓝 p]
          fun q ↦ ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * v.1 (collarRawParam atlas i q) := by
        filter_upwards [(isOpen_collarLogOpen c atlas i).mem_nhds hpi,
          eventually_nhdsSet_iff_forall.mp hχ'_1 p hpχ] with q hqi hχ'q
        rw [hw_apply]
        dsimp only [wFun]
        rw [Set.indicator_of_mem hqi, hχ'q, one_mul]
      rw [Set.indicator_of_mem hpi]
      change χ p * P.applySchwartz w p = _
      rw [hP_act v w hpO.1.1 hpO.1.2 hw_ev]
      ring
    · have hχ0 : χ p = 0 := image_eq_zero_of_notMem_tsupport hpχ
      change χ p * P.applySchwartz w p = _
      rw [hχ0, zero_mul]
      symm
      exact Set.indicator_apply_eq_zero.mpr fun _ ↦ by rw [hχ0, zero_mul, zero_mul]
  have hG2 : ∀ p, SchwartzMap.smulLeftCLM ℂ (χ : TauCeti.CoordinateSpace (n + 1) → ℂ) w p =
      (collarLogOpen c atlas i).indicator
        (fun q ↦ χ q * ((Real.exp (-ℓ * q 0) : ℝ) : ℂ) * v.1 (collarRawParam atlas i q)) p := by
    intro p
    rw [SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth, smul_eq_mul, hw_apply]
    by_cases hpχ : p ∈ tsupport (χ : TauCeti.CoordinateSpace (n + 1) → ℂ)
    · have hpi : p ∈ collarLogOpen c atlas i := hOb_sub_col (hχ_Ob hpχ)
      have hχ'1 : χ' p = 1 := mem_of_mem_nhds (eventually_nhdsSet_iff_forall.mp hχ'_1 p hpχ)
      dsimp only [wFun]
      rw [Set.indicator_of_mem hpi, Set.indicator_of_mem hpi, hχ'1, one_mul]
      ring
    · have hχ0 : χ p = 0 := image_eq_zero_of_notMem_tsupport hpχ
      rw [hχ0, zero_mul]
      symm
      exact Set.indicator_apply_eq_zero.mpr fun _ ↦ by rw [hχ0, zero_mul, zero_mul]
  have hest := hell_est w
  rw [hlhs_eq] at hest
  calc ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 _‖
      ≤ Cell * (C1 * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖) +
          Cell * (C2 * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖) :=
        hest.trans (add_le_add (mul_le_mul_of_nonneg_left (hC1 (G v) _ hG1) hCell0)
          (mul_le_mul_of_nonneg_left (hC2 v _ hG2) hCell0))
    _ ≤ max (Cell * C1) (Cell * C2) * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
          max (Cell * C1) (Cell * C2) * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
        rw [← mul_assoc, ← mul_assoc]
        exact add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma exists_nearBdry_supported_elliptic_bound (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c)
    {k : ℕ} {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    {K : Set X} (hK : IsClosed K) (hK_sub : K ⊆ baseEllipticSet c k G)
    (hK_le : ∀ x ∈ K, ρ x ≤ c.eps / 7) (r ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : vanishingToInfiniteOrder ρ, (∀ x ∉ K, v.1 x = 0) →
      ‖embedDotSmoothConst hρ atlas r ℓ v‖ ≤
        C * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
        C * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
  obtain ⟨U_bdry, δ, _hU_open, hδ0, hδ10, hcl_sub, hK_proj⟩ :=
    exists_collar_bdry_nhds_delta hρ hK hK_sub
  have hint := fun a : Fin atlas.intCount ↦
    exists_bIntLoc_supported_elliptic_bound hρ atlas a hG hK hK_sub r ℓ
  choose C_int hC_int0 hC_int using hint
  have htail := fun i : Fin atlas.bdryCov.count ↦
    exists_nearBdry_deepTail_bound hρ atlas i hG hδ0 hδ10 hcl_sub hK_proj r ℓ
  choose C_had hC_had0 hC_tail using htail
  let S_had : ℝ := ∑ i : Fin atlas.bdryCov.count, C_had i
  have hShad0 : 0 ≤ S_had := Finset.sum_nonneg fun _ _ ↦ hC_had0 _
  let R : ℝ := min (Real.log δ - 4) (Real.log (1 / (2 * (S_had + 1))))
  have hR_le : R ≤ Real.log δ - 4 := min_le_left _ _
  have hShad_exp : S_had * Real.exp R ≤ 1 / 2 := by
    have hpos : 0 < 2 * (S_had + 1) := by linarith
    have hexp : Real.exp R ≤ 1 / (2 * (S_had + 1)) := by
      calc Real.exp R ≤ Real.exp (Real.log (1 / (2 * (S_had + 1)))) :=
            Real.exp_le_exp.mpr (min_le_right _ _)
        _ = 1 / (2 * (S_had + 1)) := Real.exp_log (div_pos one_pos hpos)
    calc S_had * Real.exp R ≤ S_had * (1 / (2 * (S_had + 1))) :=
          mul_le_mul_of_nonneg_left hexp hShad0
      _ ≤ (S_had + 1) * (1 / (2 * (S_had + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp
  choose C_t hC_t0 hC_t using fun i ↦ hC_tail i R hR_le
  have hband := fun i : Fin atlas.bdryCov.count ↦
    exists_nearBdry_compactBand_bound hρ atlas i hG hK hK_sub hK_le r ℓ R
  choose C_b hC_b0 hC_b using hband
  have hcutR := bounded_derivs_comp_head (n := n)
    (contDiff_collarLeftCut R) (bounded_derivs_collarLeftCut R)
  have hcutR_tg := hasTemperateGrowth_of_bounded_derivs hcutR.1 hcutR.2
  have hcut_sub_cd : ContDiff ℝ ∞ (fun p : TauCeti.CoordinateSpace (n + 1) ↦
      1 - collarLeftCut R (p 0)) :=
    contDiff_const.sub ((contDiff_collarLeftCut R).comp (headCLM n).contDiff)
  have hcut_sub_bd : ∀ m : ℕ, ∃ C, ∀ p : TauCeti.CoordinateSpace (n + 1),
      ‖iteratedFDeriv ℝ m (fun q : TauCeti.CoordinateSpace (n + 1) ↦
        1 - collarLeftCut R (q 0)) p‖ ≤ C := by
    have hbd1 : ∀ m : ℕ, ∃ C, ∀ x : ℝ, ‖iteratedFDeriv ℝ m (fun t ↦ 1 - collarLeftCut R t) x‖ ≤ C :=
      bounded_derivs_of_eventually_const (contDiff_const.sub (contDiff_collarLeftCut R))
        (a := R) (b := R + 1)
        (fun x hx ↦ by rw [collarLeftCut_eq_one_of_le R hx, collarLeftCut_eq_one_of_le R le_rfl])
        (fun x hx ↦ by rw [collarLeftCut_eq_zero_of_ge R hx, collarLeftCut_eq_zero_of_ge R le_rfl])
    exact (bounded_derivs_comp_head (n := n) (contDiff_const.sub (contDiff_collarLeftCut R)) hbd1).2
  have hcut_sub_tg := hasTemperateGrowth_of_bounded_derivs hcut_sub_cd hcut_sub_bd
  let C_tot : ℝ := (∑ a : Fin atlas.intCount, C_int a) +
    (∑ i : Fin atlas.bdryCov.count, C_t i) + ∑ i : Fin atlas.bdryCov.count, C_b i
  have hCtot0 : 0 ≤ C_tot := add_nonneg
    (add_nonneg (Finset.sum_nonneg fun _ _ ↦ hC_int0 _) (Finset.sum_nonneg fun _ _ ↦ hC_t0 _))
    (Finset.sum_nonneg fun _ _ ↦ hC_b0 _)
  refine ⟨2 * C_tot, by positivity, fun v hv ↦ ?_⟩
  have hcol_le : ∀ i : Fin atlas.bdryCov.count,
      ‖SchwartzMap.toBesselPotentialSpaceCLM r 2 (bCollarLocSchwartz hρ atlas i ℓ v)‖ ≤
        C_had i * Real.exp R * ‖embedDotSmoothConst hρ atlas r ℓ v‖ +
        (C_t i + C_b i) * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
        (C_t i + C_b i) * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := fun i ↦ by
    have hsplit : bCollarLocSchwartz hρ atlas i ℓ v =
        SchwartzMap.smulLeftCLM ℂ (fun p : TauCeti.CoordinateSpace (n + 1) ↦ collarLeftCut R (p 0))
          (bCollarLocSchwartz hρ atlas i ℓ v) +
        SchwartzMap.smulLeftCLM ℂ
          (fun p : TauCeti.CoordinateSpace (n + 1) ↦ 1 - collarLeftCut R (p 0))
          (bCollarLocSchwartz hρ atlas i ℓ v) := by
      ext p
      rw [add_apply, SchwartzMap.smulLeftCLM_apply_apply hcutR_tg,
        SchwartzMap.smulLeftCLM_apply_apply hcut_sub_tg, smul_eq_mul, smul_eq_mul]
      ring
    rw [hsplit, map_add]
    have h1 := hC_t i v hv
    have h2 := hC_b i v hv
    calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  have hsum : ‖embedDotSmoothConst hρ atlas r ℓ v‖ ≤
      S_had * Real.exp R * ‖embedDotSmoothConst hρ atlas r ℓ v‖ +
      C_tot * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
      C_tot * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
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
              (C_had i * Real.exp R * ‖embedDotSmoothConst hρ atlas r ℓ v‖ +
                (C_t i + C_b i) * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
                (C_t i + C_b i) * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖) :=
          add_le_add (Finset.sum_le_sum fun a _ ↦ hC_int a v hv)
            (Finset.sum_le_sum fun i _ ↦ hcol_le i)
      _ = S_had * Real.exp R * ‖embedDotSmoothConst hρ atlas r ℓ v‖ +
            C_tot * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
            C_tot * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul, S_had, C_tot]
          ring
  have habs : S_had * Real.exp R * ‖embedDotSmoothConst hρ atlas r ℓ v‖ ≤
      (1 / 2) * ‖embedDotSmoothConst hρ atlas r ℓ v‖ :=
    mul_le_mul_of_nonneg_right hShad_exp (norm_nonneg _)
  linarith

/-! ### Section 2: Global Localized Elliptic Iteration and Variable-Order Lift -/

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma exists_supported_elliptic_one_step (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c)
    {k : ℕ} {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    {K : Set X} (hK : IsClosed K) (hK_sub : K ⊆ baseEllipticSet c k G) (r ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : vanishingToInfiniteOrder ρ, (∀ x ∉ K, v.1 x = 0) →
      ‖embedDotSmoothConst hρ atlas r ℓ v‖ ≤
        C * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
        C * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
  have hden_pos : 0 < c.eps / 7 - c.eps / 8 := by linarith [c.eps_pos]
  let tFun : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t - c.eps / 8) / (c.eps / 7 - c.eps / 8))
  have ht_cd : ContDiff ℝ ∞ tFun :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  let ξ_in : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ⟨fun x ↦ ((1 - tFun (ρ x) : ℝ) : ℂ),
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub ht_cd)).contMDiff.comp ρ.contMDiff⟩
  let ξ_out : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯ :=
    ⟨fun x ↦ ((tFun (ρ x) : ℝ) : ℂ),
      (Complex.ofRealCLM.contDiff.comp ht_cd).contMDiff.comp ρ.contMDiff⟩
  have hξ_sum : ∀ x : X, ξ_in x + ξ_out x = 1 := fun x ↦ by
    change ((1 - tFun (ρ x) : ℝ) : ℂ) + ((tFun (ρ x) : ℝ) : ℂ) = 1
    rw [← Complex.ofReal_add]
    simp
  have hξ_in_zero : ∀ x : X, c.eps / 7 ≤ ρ x → ξ_in x = 0 := fun x hx ↦ by
    have hge1 : 1 ≤ (ρ x - c.eps / 8) / (c.eps / 7 - c.eps / 8) :=
      (one_le_div hden_pos).mpr (by linarith)
    change ((1 - Real.smoothTransition ((ρ x - c.eps / 8) / (c.eps / 7 - c.eps / 8)) : ℝ) : ℂ) = 0
    rw [Real.smoothTransition.one_of_one_le hge1, sub_self, Complex.ofReal_zero]
  have hξ_out_zero : ∀ x : X, ρ x ≤ c.eps / 8 → ξ_out x = 0 := fun x hx ↦ by
    have hle0 : (ρ x - c.eps / 8) / (c.eps / 7 - c.eps / 8) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le
    change ((Real.smoothTransition ((ρ x - c.eps / 8) / (c.eps / 7 - c.eps / 8)) : ℝ) : ℂ) = 0
    rw [Real.smoothTransition.zero_of_nonpos hle0, Complex.ofReal_zero]
  let K_in : Set X := K ∩ {x : X | ρ x ≤ c.eps / 7}
  let K_out : Set X := K ∩ {x : X | c.eps / 8 ≤ ρ x}
  have hKin_cl : IsClosed K_in := hK.inter (isClosed_le ρ.contMDiff.continuous continuous_const)
  have hKout_cl : IsClosed K_out := hK.inter (isClosed_le continuous_const ρ.contMDiff.continuous)
  obtain ⟨Cin, hCin0, hin⟩ := exists_nearBdry_supported_elliptic_bound hρ atlas hG
    hKin_cl (inter_subset_left.trans hK_sub) (fun _ hx ↦ hx.2) r ℓ
  obtain ⟨Cout, hCout0, hout⟩ := exists_awayFromBdry_supported_elliptic_bound hρ atlas hG
    hKout_cl (inter_subset_left.trans hK_sub) (fun _ hx ↦ hx.2) r ℓ
  obtain ⟨Cm_in_g, hCm_in_g0, hm_in_g⟩ :=
    exists_mulOnVanishing_const_bound hρ atlas ξ_in (r - (k : ℝ)) ℓ
  obtain ⟨Cm_out_g, hCm_out_g0, hm_out_g⟩ :=
    exists_mulOnVanishing_const_bound hρ atlas ξ_out (r - (k : ℝ)) ℓ
  obtain ⟨Cc_in, hCc_in0, hc_in⟩ := exists_bDiffOp_comm_mulOnVanishing_bound hρ atlas ξ_in hG r ℓ
  obtain ⟨Cc_out, hCc_out0, hc_out⟩ :=
    exists_bDiffOp_comm_mulOnVanishing_bound hρ atlas ξ_out hG r ℓ
  obtain ⟨Cm_in_m, hCm_in_m0, hm_in_m⟩ := exists_mulOnVanishing_const_bound hρ atlas ξ_in (r - 1) ℓ
  obtain ⟨Cm_out_m, hCm_out_m0, hm_out_m⟩ :=
    exists_mulOnVanishing_const_bound hρ atlas ξ_out (r - 1) ℓ
  let C1 : ℝ := Cin * Cm_in_g + Cout * Cm_out_g
  let C2 : ℝ := Cin * (Cc_in + Cm_in_m) + Cout * (Cc_out + Cm_out_m)
  refine ⟨max C1 C2, le_trans (by positivity : (0 : ℝ) ≤ C1) (le_max_left _ _), fun v hv ↦ ?_⟩
  let v_in := mulOnVanishing ρ ξ_in v
  let v_out := mulOnVanishing ρ ξ_out v
  have hv_split : v = v_in + v_out := by
    ext x
    change v.1 x = ξ_in x * v.1 x + ξ_out x * v.1 x
    rw [← add_mul, hξ_sum x, one_mul]
  have hvin_supp : ∀ x ∉ K_in, v_in.1 x = 0 := fun x hx ↦ by
    change ξ_in x * v.1 x = 0
    by_cases hxK : x ∈ K
    · have hgt : c.eps / 7 < ρ x := not_le.mp fun hle ↦ hx ⟨hxK, hle⟩
      rw [hξ_in_zero x hgt.le, zero_mul]
    · rw [hv x hxK, mul_zero]
  have hvout_supp : ∀ x ∉ K_out, v_out.1 x = 0 := fun x hx ↦ by
    change ξ_out x * v.1 x = 0
    by_cases hxK : x ∈ K
    · have hlt : ρ x < c.eps / 8 := not_le.mp fun hge ↦ hx ⟨hxK, hge⟩
      rw [hξ_out_zero x hlt.le, zero_mul]
    · rw [hv x hxK, mul_zero]
  have hGvin : ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v_in)‖ ≤
      Cm_in_g * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
      Cc_in * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
    have heq : G v_in = mulOnVanishing ρ ξ_in (G v) -
        ((mulOnVanishing ρ ξ_in).comp G - G.comp (mulOnVanishing ρ ξ_in)) v := by
      simp [v_in]
    rw [heq, map_sub]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hm_in_g (G v)) (hc_in v)
  have hGvout : ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v_out)‖ ≤
      Cm_out_g * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
      Cc_out * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
    have heq : G v_out = mulOnVanishing ρ ξ_out (G v) -
        ((mulOnVanishing ρ ξ_out).comp G - G.comp (mulOnVanishing ρ ξ_out)) v := by
      simp [v_out]
    rw [heq, map_sub]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hm_out_g (G v)) (hc_out v)
  have h1 := hin v_in hvin_supp
  have h2 := hout v_out hvout_supp
  have h3 := hm_in_m v
  have h4 := hm_out_m v
  have htri : ‖embedDotSmoothConst hρ atlas r ℓ v‖ ≤
      ‖embedDotSmoothConst hρ atlas r ℓ v_in‖ + ‖embedDotSmoothConst hρ atlas r ℓ v_out‖ := by
    rw [hv_split, map_add]
    exact norm_add_le _ _
  have hC12 : ‖embedDotSmoothConst hρ atlas r ℓ v‖ ≤
      C1 * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
      C2 * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := by
    have hin' : ‖embedDotSmoothConst hρ atlas r ℓ v_in‖ ≤
        Cin * (Cm_in_g * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
          Cc_in * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖) +
        Cin * (Cm_in_m * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖) :=
      h1.trans (add_le_add (mul_le_mul_of_nonneg_left hGvin hCin0)
        (mul_le_mul_of_nonneg_left h3 hCin0))
    have hout' : ‖embedDotSmoothConst hρ atlas r ℓ v_out‖ ≤
        Cout * (Cm_out_g * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
          Cc_out * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖) +
        Cout * (Cm_out_m * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖) :=
      h2.trans (add_le_add (mul_le_mul_of_nonneg_left hGvout hCout0)
        (mul_le_mul_of_nonneg_left h4 hCout0))
    dsimp only [C1, C2]
    linarith
  calc ‖embedDotSmoothConst hρ atlas r ℓ v‖
      ≤ C1 * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
          C2 * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ := hC12
    _ ≤ max C1 C2 * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G v)‖ +
          max C1 C2 * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ v‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma exists_mulOnVanishing_elliptic_one_step (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c)
    {k : ℕ} {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hf : tsupport (f : X → ℂ) ⊆ baseEllipticSet c k G) (r ℓ : ℝ) :
    ∃ g : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯,
      tsupport (g : X → ℂ) ⊆ baseEllipticSet c k G ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : vanishingToInfiniteOrder ρ,
        ‖embedDotSmoothConst hρ atlas r ℓ (mulOnVanishing ρ f u)‖ ≤
          C * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖ +
          C * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ (mulOnVanishing ρ g u)‖ := by
  obtain ⟨g, V, hV_open, hfV, hg_sub, hg_1⟩ :=
    exists_contMDiff_cutoff_between (n := n) (isClosed_tsupport (f : X → ℂ))
      (isOpen_baseEllipticSet c k G) hf
  obtain ⟨C0, hC0, hstep⟩ := exists_supported_elliptic_one_step hρ atlas hG
    (isClosed_tsupport (f : X → ℂ)) hf r ℓ
  obtain ⟨Cf, hCf0, hCf⟩ := exists_mulOnVanishing_const_bound hρ atlas f (r - (k : ℝ)) ℓ
  obtain ⟨Cc, hCc0, hCc⟩ := exists_bDiffOp_comm_mulOnVanishing_bound hρ atlas f hG r ℓ
  obtain ⟨Cfm, hCfm0, hCfm⟩ := exists_mulOnVanishing_const_bound hρ atlas f (r - 1) ℓ
  let C1 : ℝ := C0 * Cf
  let C2 : ℝ := C0 * (Cc + Cfm)
  refine ⟨g, hg_sub, max C1 C2, le_trans (by positivity : (0 : ℝ) ≤ C1) (le_max_left _ _),
    fun u ↦ ?_⟩
  have hfg_u : mulOnVanishing ρ f (mulOnVanishing ρ g u) = mulOnVanishing ρ f u := by
    ext x
    change f x * (g x * u.1 x) = f x * u.1 x
    by_cases hx : x ∈ V
    · rw [hg_1 x hx, one_mul]
    · have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hfV hm)
      rw [hf0, zero_mul, zero_mul]
  have hfg_Gu : mulOnVanishing ρ f (G (mulOnVanishing ρ g u)) = mulOnVanishing ρ f (G u) := by
    have hw_zero : ∀ y ∈ V, (mulOnVanishing ρ g u - u).1 y = 0 := fun y hy ↦ by
      change g y * u.1 y - u.1 y = 0
      rw [hg_1 y hy, one_mul, sub_self]
    have hGw := bDiffOpSubmodule_eq_zero_on_open hV_open hG (mulOnVanishing ρ g u - u) hw_zero
    ext x
    change f x * (G (mulOnVanishing ρ g u)).1 x = f x * (G u).1 x
    by_cases hx : x ∈ V
    · have hsub0 := hGw x hx
      rw [map_sub] at hsub0
      have heq : (G (mulOnVanishing ρ g u)).1 x = (G u).1 x := sub_eq_zero.mp hsub0
      rw [heq]
    · have hf0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hfV hm)
      rw [hf0, zero_mul, zero_mul]
  have hGfu_eq : G (mulOnVanishing ρ f u) = mulOnVanishing ρ f (G u) -
      ((mulOnVanishing ρ f).comp G - G.comp (mulOnVanishing ρ f)) (mulOnVanishing ρ g u) := by
    rw [← hfg_u, ← hfg_Gu]
    simp
  have hGfu_bd : ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G (mulOnVanishing ρ f u))‖ ≤
      Cf * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖ +
      Cc * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ (mulOnVanishing ρ g u)‖ := by
    rw [hGfu_eq, map_sub]
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hCf (G u)) (hCc (mulOnVanishing ρ g u))
  have hfu_m : ‖embedDotSmoothConst hρ atlas (r - 1) ℓ (mulOnVanishing ρ f u)‖ ≤
      Cfm * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ (mulOnVanishing ρ g u)‖ := by
    rw [← hfg_u]
    exact hCfm (mulOnVanishing ρ g u)
  have hbase := hstep (mulOnVanishing ρ f u) fun x hx ↦ by
    change f x * u.1 x = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  have hC12 : ‖embedDotSmoothConst hρ atlas r ℓ (mulOnVanishing ρ f u)‖ ≤
      C1 * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖ +
      C2 * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ (mulOnVanishing ρ g u)‖ := by
    have hcomb := hbase.trans (add_le_add (mul_le_mul_of_nonneg_left hGfu_bd hC0)
      (mul_le_mul_of_nonneg_left hfu_m hC0))
    dsimp only [C1, C2]
    linarith
  calc ‖embedDotSmoothConst hρ atlas r ℓ (mulOnVanishing ρ f u)‖
      ≤ C1 * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖ +
          C2 * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ (mulOnVanishing ρ g u)‖ := hC12
    _ ≤ max C1 C2 * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖ +
          max C1 C2 * ‖embedDotSmoothConst hρ atlas (r - 1) ℓ (mulOnVanishing ρ g u)‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
private lemma exists_mulOnVanishing_elliptic_iter (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c)
    {k : ℕ} {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k) (N : ℕ) :
    ∀ (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯),
      tsupport (f : X → ℂ) ⊆ baseEllipticSet c k G →
      ∀ (r ℓ : ℝ),
        ∃ C : ℝ, 0 ≤ C ∧ ∀ u : vanishingToInfiniteOrder ρ,
          ‖embedDotSmoothConst hρ atlas r ℓ (mulOnVanishing ρ f u)‖ ≤
            C * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖ +
            C * ‖embedDotSmoothConst hρ atlas (r - (N : ℝ)) ℓ u‖ := by
  induction N with
  | zero =>
    intro f _ r ℓ
    obtain ⟨C, hC0, hC⟩ := exists_mulOnVanishing_const_bound hρ atlas f r ℓ
    refine ⟨C, hC0, fun u ↦ ?_⟩
    have h0 : r - ((0 : ℕ) : ℝ) = r := by simp
    rw [h0]
    have hnn : 0 ≤ C * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖ :=
      mul_nonneg hC0 (norm_nonneg _)
    linarith [hC u]
  | succ N ih =>
    intro f hf r ℓ
    obtain ⟨g, hg, C1, hC10, hstep1⟩ :=
      exists_mulOnVanishing_elliptic_one_step hρ atlas hG f hf r ℓ
    obtain ⟨C2, hC20, hstep2⟩ := ih g hg (r - 1) ℓ
    let incl := bSobolevInclConst hρ atlas (r₁ := (r - 1) - (k : ℝ)) (r₂ := r - (k : ℝ))
      (ℓ₁ := ℓ) (ℓ₂ := ℓ) (by linarith) le_rfl
    have hcast : (r - 1) - (N : ℝ) = r - ((N + 1 : ℕ) : ℝ) := by push_cast; ring
    let Cg : ℝ := C1 + C1 * C2 * ‖incl‖
    let Cu : ℝ := C1 * C2
    refine ⟨max Cg Cu, le_trans (by positivity : (0 : ℝ) ≤ Cu) (le_max_right _ _), fun u ↦ ?_⟩
    have hinc_bd : ‖embedDotSmoothConst hρ atlas ((r - 1) - (k : ℝ)) ℓ (G u)‖ ≤
        ‖incl‖ * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖ := by
      have hinc_eq : incl (embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)) =
          embedDotSmoothConst hρ atlas ((r - 1) - (k : ℝ)) ℓ (G u) :=
        bSobolevInclConst_embedDotSmooth hρ atlas (by linarith) le_rfl (G u)
      rw [← hinc_eq]
      exact incl.le_opNorm _
    have hnorm_eq : ‖embedDotSmoothConst hρ atlas ((r - 1) - (N : ℝ)) ℓ u‖ =
        ‖embedDotSmoothConst hρ atlas (r - ((N + 1 : ℕ) : ℝ)) ℓ u‖ := by
      rw [← constBSobolevCast_embedDotSmooth hρ atlas hcast u,
        LinearIsometryEquiv.norm_map]
    have hcomb : ‖embedDotSmoothConst hρ atlas r ℓ (mulOnVanishing ρ f u)‖ ≤
        Cg * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖ +
        Cu * ‖embedDotSmoothConst hρ atlas (r - ((N + 1 : ℕ) : ℝ)) ℓ u‖ := by
      have h1 := hstep1 u
      have h2 := hstep2 u
      rw [hnorm_eq] at h2
      have h2' : ‖embedDotSmoothConst hρ atlas (r - 1) ℓ (mulOnVanishing ρ g u)‖ ≤
          C2 * (‖incl‖ * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖) +
          C2 * ‖embedDotSmoothConst hρ atlas (r - ((N + 1 : ℕ) : ℝ)) ℓ u‖ :=
        h2.trans (add_le_add (mul_le_mul_of_nonneg_left hinc_bd hC20) le_rfl)
      have h3 := h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2' hC10))
      dsimp only [Cg, Cu]
      linarith
    calc ‖embedDotSmoothConst hρ atlas r ℓ (mulOnVanishing ρ f u)‖
        ≤ Cg * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖ +
            Cu * ‖embedDotSmoothConst hρ atlas (r - ((N + 1 : ℕ) : ℝ)) ℓ u‖ := hcomb
      _ ≤ max Cg Cu * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖ +
            max Cg Cu * ‖embedDotSmoothConst hρ atlas (r - ((N + 1 : ℕ) : ℝ)) ℓ u‖ :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
/-- Constant-order quantitative microlocal $\mathrm{b}$-elliptic regularity estimate for a smooth
multiplier supported inside the elliptic base locus of $G \in \mathrm{Diff}_{\mathrm{b}}^k(X)$. -/
theorem microlocal_elliptic_estimate_const (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c)
    {k : ℕ} {G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hG : G ∈ bDiffOpSubmodule ρ k)
    (f : C^∞⟮𝓡∂ (n + 1), X; 𝓘(ℝ, ℂ), ℂ⟯)
    (hf : tsupport (f : X → ℂ) ⊆ baseEllipticSet c k G) (r r' ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : vanishingToInfiniteOrder ρ,
      ‖embedDotSmoothConst hρ atlas r ℓ (mulOnVanishing ρ f u)‖ ≤
        C * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖ +
        C * ‖embedDotSmoothConst hρ atlas r' ℓ u‖ := by
  let N : ℕ := Nat.ceil (max (r - r') 0)
  have hle : r - (N : ℝ) ≤ r' := by
    have hceil : max (r - r') 0 ≤ (N : ℝ) := Nat.le_ceil _
    linarith [le_max_left (r - r') 0]
  obtain ⟨C0, hC0, hiter⟩ := exists_mulOnVanishing_elliptic_iter hρ atlas hG N f hf r ℓ
  let incl := bSobolevInclConst hρ atlas hle (le_rfl : ℓ ≤ ℓ)
  let C : ℝ := max C0 (C0 * ‖incl‖)
  refine ⟨C, le_trans hC0 (le_max_left _ _), fun u ↦ ?_⟩
  have hinc : ‖embedDotSmoothConst hρ atlas (r - (N : ℝ)) ℓ u‖ ≤
      ‖incl‖ * ‖embedDotSmoothConst hρ atlas r' ℓ u‖ := by
    have hinc_eq : incl (embedDotSmoothConst hρ atlas r' ℓ u) =
        embedDotSmoothConst hρ atlas (r - (N : ℝ)) ℓ u :=
      bSobolevInclConst_embedDotSmooth hρ atlas hle le_rfl u
    rw [← hinc_eq]
    exact incl.le_opNorm _
  have h1 : ‖embedDotSmoothConst hρ atlas r ℓ (mulOnVanishing ρ f u)‖ ≤
      C0 * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖ +
      (C0 * ‖incl‖) * ‖embedDotSmoothConst hρ atlas r' ℓ u‖ := by
    have h2 := (hiter u).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hinc hC0))
    linarith
  calc ‖embedDotSmoothConst hρ atlas r ℓ (mulOnVanishing ρ f u)‖
      ≤ C0 * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖ +
          (C0 * ‖incl‖) * ‖embedDotSmoothConst hρ atlas r' ℓ u‖ := h1
    _ ≤ C * ‖embedDotSmoothConst hρ atlas (r - (k : ℝ)) ℓ (G u)‖ +
          C * ‖embedDotSmoothConst hρ atlas r' ℓ u‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [IsContinuousRiemannianBundle (Euc n) (fun x : X ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n))
    (fun y : ↥((𝓡∂ (n + 1)).boundary X) ↦ TangentSpace (𝓡 n) y)] in
/-- Quantitative variable-order microlocal $\mathrm{b}$-elliptic regularity estimate realizing
`ManifoldBCalculus.microlocal_elliptic_estimate`. -/
theorem microlocal_elliptic_estimate_proof [Nonempty X] (hρ : IsSmoothBoundaryDefFun ρ)
    {c : RhoCollar ρ} (atlas : BChartAtlas c) {m : ℝ}
    {A G : vanishingToInfiniteOrder ρ →ₗ[ℂ] vanishingToInfiniteOrder ρ}
    (hA : A ∈ psiBOp ρ 0) (hG : G ∈ psiBOp ρ m)
    (hsub : operatorMicrosupport ρ A ⊆ {q : UnitTangentBundle n X | principalSymbol c m G q ≠ 0})
    (s s' : C^∞⟮𝓡∂ (2 * n + 1), UnitTangentBundle n X; ℝ⟯) (ℓ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : vanishingToInfiniteOrder ρ,
      ‖embedDotSmoothConst hρ atlas (sMin s) ℓ (A u)‖ ≤
        C * ‖embedDotSmoothConst hρ atlas (sMin (s - ContMDiffMap.const m)) ℓ (G u)‖ +
        C * ‖embedDotSmoothConst hρ atlas (sMin s') ℓ u‖ := by
  have hA0 : A ∈ bDiffOpSubmodule ρ 0 := by
    have hA' : A ∈ psiBOp ρ ((0 : ℕ) : ℝ) := by simpa using hA
    rwa [psiBOp_natCast] at hA'
  rcases bDiffOpSubmodule_zero_iff.mp hA0 with ⟨f, rfl⟩
  by_cases hm : ∃ k : ℕ, (k : ℝ) = m
  · rcases hm with ⟨k, rfl⟩
    rw [psiBOp_natCast] at hG
    have hf_sub : tsupport (f : X → ℂ) ⊆ baseEllipticSet c k G := by
      intro x hx
      rw [mem_baseEllipticSet_iff]
      intro q hq
      have hqm : q ∈ operatorMicrosupport ρ (mulOnVanishing ρ f) := by
        rw [mem_operatorMicrosupport_iff, operatorBaseSupport_mulOnVanishing hρ f, hq]
        exact hx
      have hne : principalSymbol c (k : ℝ) G q ≠ 0 := hsub hqm
      rwa [principalSymbol_natCast] at hne
    obtain ⟨C, hC0, hest⟩ := microlocal_elliptic_estimate_const hρ atlas hG f hf_sub
      (sMin s) (sMin s') ℓ
    refine ⟨C, hC0, fun u ↦ ?_⟩
    have hcast : sMin s - (k : ℝ) = sMin (s - ContMDiffMap.const (k : ℝ)) :=
      (sMin_sub_const s (k : ℝ)).symm
    have hnorm : ‖embedDotSmoothConst hρ atlas (sMin s - (k : ℝ)) ℓ (G u)‖ =
        ‖embedDotSmoothConst hρ atlas (sMin (s - ContMDiffMap.const (k : ℝ))) ℓ (G u)‖ := by
      rw [← constBSobolevCast_embedDotSmooth hρ atlas hcast (G u),
        LinearIsometryEquiv.norm_map]
    have hu := hest u
    rw [hnorm] at hu
    exact hu
  · have hempty : operatorBaseSupport ρ (mulOnVanishing ρ f) = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      obtain ⟨q, hq⟩ := UnitTangentBundle.baseProj_surjective (n := n) (X := X) x
      have hqm : q ∈ operatorMicrosupport ρ (mulOnVanishing ρ f) := by
        rw [mem_operatorMicrosupport_iff, ← UnitTangentBundle.baseProj_apply, hq]
        exact hx
      have hne : principalSymbol c m G q ≠ 0 := hsub hqm
      rw [principalSymbol_of_not_nat c hm G] at hne
      exact hne rfl
    have hzero : mulOnVanishing ρ f = 0 := operatorBaseSupport_eq_empty_iff.mp hempty
    refine ⟨0, le_rfl, fun u ↦ ?_⟩
    rw [hzero, LinearMap.zero_apply, map_zero, norm_zero, zero_mul, zero_mul, add_zero]

end MicrolocalElliptic

end Microlocal
