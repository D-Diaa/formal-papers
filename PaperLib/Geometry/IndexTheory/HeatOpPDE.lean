/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.FormHeatKernel
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Operator Smoothness, Uniform `2`-Jet Laplacian Bounds, and Heat PDE

This module lifts the pointwise kernel properties from `FormHeatKernel` to the integral heat
operator `heatOpApprox C N t α`:

## Main results

- `TauCeti.exists_bound_formNorm_roughMidLaplacian_of_compact`: uniform `2`-jet operator bound
  for `roughMidLaplacian` on compact subsets of a normal frame chart `P.frameCoord`.
- `TauCeti.isSmoothForm_heatOpApprox`: `C^m` smoothness of `heatOpApprox C N t α` for any `C^0`
  `2k`-form `α` when `m + 4 ≤ 2 * (N - 2 * k)`.
- `TauCeti.exists_bound_formNorm_heatOpApprox_and_laplacian_on_Icc`: uniform `formNorm` bounds
  for both `heatOpApprox C N t α` and `roughMidLaplacian hk o (heatOpApprox C N t α)` on
  `[t₁, t₂] × M`.
- `TauCeti.roughMidLaplacian_heatOpApprox`: commutation of `roughMidLaplacian` with the spatial
  integral defining `heatOpApprox C N t α`.
- `TauCeti.hasDerivAt_heatOpApprox`: exact operator heat equation
  `(∂_t + Δ_x) (heatOpApprox C N t α) = 0` for `2 * k + 3 ≤ N` and `t > 0`.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology Module TauCeti.Manifold
open PaperLib.Geometry.IndexTheory
open scoped Manifold ContDiff InnerProductSpace BigOperators

namespace TauCeti

open PaperLib (NormalFramePatch)

section HeatOpPDE

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {k : ℕ} {hdim : Module.finrank ℝ E = 4 * k}
  {o : Manifold.Orientation 𝓘(ℝ, E) M (Fin (4 * k))}

/-! ### 1. Uniform `2`-jet operator bound for `roughMidLaplacian` on compact subsets -/

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- For a pure-degree-`2k` smooth coordinate function `h : V → ExteriorSpace (4 * k)`,
`u ↦ frameHodgeLaplacian P.frame (h ∘ P.chartToV) (P.chartFromV u)` is continuous on
`P.frameCoord`. -/
private theorem continuousOn_frameHodgeLaplacian_of_pure_degree (hk : 1 ≤ k)
    (C : NormalFrameCover hdim o) (P : NormalFramePatch hdim o)
    {h : EuclideanSpace ℝ (Fin (4 * k)) → ExteriorSpace (4 * k)}
    (hh_cd : ContDiff ℝ ∞ h)
    (hh_deg : ∀ u (S : Finset (Fin (4 * k))), S.card ≠ 2 * k → h u S = 0) :
    ContinuousOn
      (fun u ↦ frameHodgeLaplacian P.frame (h ∘ P.chartToV) (P.chartFromV u))
      P.frameCoord := by
  classical
  intro u₀ hu₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp P.isOpen_frameCoord u₀ hu₀
  let b : ContDiffBump u₀ :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hcb_sub : Metric.closedBall u₀ (r / 2) ⊆ P.frameCoord :=
    (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
  let K₀ : Set M := P.chartFromV '' Metric.closedBall u₀ (r / 2)
  have hK₀_cmp : IsCompact K₀ :=
    (isCompact_closedBall u₀ (r / 2)).image_of_continuousOn
      ((P.contMDiffOn_chartFromV_frameCoord).continuousOn.mono hcb_sub)
  have hK₀_cl : IsClosed K₀ := hK₀_cmp.isClosed
  let β : RoughForm 𝓘(ℝ, E) M ℝ (2 * k) := fun x ↦
    if hx : x ∈ P.frameSet then
      b (P.chartToV x) • extToForm (P.frameBasisAt hx) (2 * k) (h (P.chartToV x))
    else 0
  have hβ_zero : ∀ x ∉ K₀, β x = 0 := fun x hxK ↦ by
    dsimp only [β]
    split_ifs with hxP
    · have hnot : P.chartToV x ∉ Metric.closedBall u₀ (r / 2) := fun hmem ↦
        hxK ⟨P.chartToV x, hmem, P.chartFromV_chartToV hxP⟩
      have hb0 : b (P.chartToV x) = 0 := by
        apply b.zero_of_le_dist
        have hlt := not_le.mp (show ¬ dist (P.chartToV x) u₀ ≤ r / 2 from hnot)
        exact hlt.le
      rw [hb0, zero_smul]
    · rfl
  have hβ_ext : ∀ x ∈ P.frameSet,
      formToExtFrame P.frame (2 * k) β x = b (P.chartToV x) • h (P.chartToV x) := fun x hx ↦ by
    rw [formToExtFrame_eq_formToExt P.isLocalFrame P.orthonormal (2 * k) β hx,
      frameOrthonormalBasis_eq_frameBasisAt P hx]
    have hval : β x =
        b (P.chartToV x) • extToForm (P.frameBasisAt hx) (2 * k) (h (P.chartToV x)) := by
      dsimp only [β]; simp [hx]
    rw [hval, map_smul, formToExt_extToForm_of_pure_degree (P.frameBasisAt hx) (2 * k)
      (hh_deg (P.chartToV x))]
  have hβ_sm : IsSmoothForm 𝓘(ℝ, E) ∞ β := by
    refine isSmoothForm_of_forall_frame (hdim := hdim) (o := o) le_rfl fun x₁ ↦ ?_
    by_cases hx₁ : x₁ ∈ P.frameSet
    · refine ⟨P, hx₁, ?_⟩
      have hcd_v : ContDiff ℝ ∞ (fun u ↦ b u • h u) := b.contDiff.smul hh_cd
      have hmd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace (4 * k)) ∞
          (fun x ↦ b (P.chartToV x) • h (P.chartToV x)) P.frameSet :=
        hcd_v.contMDiff.comp_contMDiffOn P.contMDiffOn_chartToV
      refine (hmd.contMDiffAt (P.isOpen_frameSet.mem_nhds hx₁)).congr_of_eventuallyEq ?_
      filter_upwards [P.isOpen_frameSet.mem_nhds hx₁] with x hx
      exact hβ_ext x hx
    · have hx₁_not : x₁ ∉ K₀ := fun ⟨u, hu, hux⟩ ↦
        hx₁ (hux ▸ P.chartFromV_mem_frameSet (hcb_sub hu))
      obtain ⟨j, hj⟩ := C.exists_mem_support x₁
      let Q := C.patch j
      have hx₁Q : x₁ ∈ Q.frameSet := Q.baseSet_subset_frameSet (C.support_subset_baseSet j hj)
      refine ⟨Q, hx₁Q, ?_⟩
      refine contMDiffAt_const (c := (0 : ExteriorSpace (4 * k))).congr_of_eventuallyEq ?_
      filter_upwards [(hK₀_cl.isOpen_compl.inter Q.isOpen_frameSet).mem_nhds
        ⟨hx₁_not, hx₁Q⟩] with x hx
      rw [formToExtFrame_eq_formToExt Q.isLocalFrame Q.orthonormal (2 * k) β hx.2,
        hβ_zero x hx.1, map_zero]
  have hlap_sm : IsSmoothForm 𝓘(ℝ, E) ∞ (roughMidLaplacian hk o β) := by
    have hβ_sm' : IsSmoothForm 𝓘(ℝ, E) (((⊤ : ℕ∞) : WithTop ℕ∞) + 2) β :=
      hβ_sm.of_le (by simp)
    simpa using isSmoothForm_roughMidLaplacian hk o (n := (⊤ : ℕ∞)) hβ_sm'
  have hlap_cont : ContinuousOn
      (fun u ↦ formToExtFrame P.frame (2 * k) (roughMidLaplacian hk o β) (P.chartFromV u))
      P.frameCoord :=
    ((PaperLib.contMDiffOn_formToExtFrame_of_normalFramePatch P (by simp)
      hlap_sm).continuousOn).comp
      P.contMDiffOn_chartFromV_frameCoord.continuousOn fun _ hu ↦ P.chartFromV_mem_frameSet hu
  have hcont_at : ContinuousAt
      (fun u ↦ formToExtFrame P.frame (2 * k) (roughMidLaplacian hk o β) (P.chartFromV u)) u₀ :=
    hlap_cont.continuousAt (P.isOpen_frameCoord.mem_nhds hu₀)
  refine (hcont_at.congr ?_).continuousWithinAt
  have hball_nhds : Metric.ball u₀ (r / 4) ∈ 𝓝 u₀ :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity))
  have hball_sub : Metric.ball u₀ (r / 4) ⊆ P.frameCoord :=
    (Metric.ball_subset_ball (by linarith)).trans hr_sub
  filter_upwards [hball_nhds] with u hu
  have hu_fr : u ∈ P.frameCoord := hball_sub hu
  have hx_fr : P.chartFromV u ∈ P.frameSet := P.chartFromV_mem_frameSet hu_fr
  rw [PaperLib.formToExtFrame_roughMidLaplacian_of_isSmoothForm_two hk P
    (hβ_sm.of_le (by simp)) hx_fr]
  refine frameHodgeLaplacian_congr P.frame ?_
  have hopen_ball : IsOpen (P.frameSet ∩ P.chartToV ⁻¹' Metric.ball u₀ (r / 4)) :=
    P.contMDiffOn_chartToV.continuousOn.isOpen_inter_preimage P.isOpen_frameSet Metric.isOpen_ball
  have hx_mem : P.chartFromV u ∈ P.frameSet ∩ P.chartToV ⁻¹' Metric.ball u₀ (r / 4) := by
    refine ⟨hx_fr, ?_⟩
    change P.chartToV (P.chartFromV u) ∈ Metric.ball u₀ (r / 4)
    rwa [P.chartToV_chartFromV_of_frameCoord hu_fr]
  filter_upwards [hopen_ball.mem_nhds hx_mem] with x hx
  rw [hβ_ext x hx.1, Function.comp_apply]
  have hb1 : b (P.chartToV x) = 1 :=
    b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.2)
  rw [hb1, one_smul]

/-- Pure-degree expansion of `v : ExteriorSpace n` in the `extBasis` of cardinality `r`. -/
private theorem ext_expand_of_pure_degree {n r : ℕ} (v : ExteriorSpace n)
    (hv : ∀ S : Finset (Fin n), S.card ≠ r → v S = 0) :
    v = ∑ s : Set.powersetCard (Fin n) r, (v s.1) • extBasis s.1 := by
  ext S
  change v S = (∑ s : Set.powersetCard (Fin n) r, (v s.1) • extBasis s.1) S
  simp_rw [← inner_extBasis_left]
  rw [inner_sum]
  simp_rw [real_inner_smul_right, inner_extBasis]
  by_cases hS : S.card = r
  · have hmem : S ∈ Set.powersetCard (Fin n) r := hS
    rw [Finset.sum_eq_single (⟨S, hmem⟩ : Set.powersetCard (Fin n) r)]
    · simp
    · intro s _ hne
      have hSne : S ≠ s.1 := fun h ↦ hne (Subtype.ext h.symm)
      simp [hSne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · rw [inner_extBasis_left, hv S hS]
    symm
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hSne : S ≠ s.1 := fun h ↦ hS (h ▸ s.2)
    simp [hSne]

/-- Coordinate bound `|v S| ≤ ‖v‖` in `ExteriorSpace n`. -/
private theorem abs_ext_coord_le_norm {n : ℕ} (v : ExteriorSpace n) (S : Finset (Fin n)) :
    |v S| ≤ ‖v‖ := by
  have hnorm1 : ‖extBasis S‖ = 1 := by
    have hsq : ‖extBasis S‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_extBasis]; simp
    nlinarith [norm_nonneg (extBasis S)]
  have h1 := abs_real_inner_le_norm (extBasis S) v
  rw [inner_extBasis_left, hnorm1, one_mul] at h1
  exact h1

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Pure-degree continuity of `frameLapJet0` on `extBasis s.1`. -/
private theorem continuousOn_frameLapJet0_extBasis (hk : 1 ≤ k)
    (C : NormalFrameCover hdim o) (P : NormalFramePatch hdim o)
    (s : Set.powersetCard (Fin (4 * k)) (2 * k)) :
    ContinuousOn (fun u ↦ frameLapJet0 P u (extBasis s.1)) P.frameCoord := by
  have hdeg : ∀ (_ : EuclideanSpace ℝ (Fin (4 * k))) (S : Finset (Fin (4 * k))),
      S.card ≠ 2 * k → extBasis s.1 S = 0 := fun _ S hS ↦ by
    have hne : s.1 ≠ S := fun h ↦ hS (h ▸ s.2)
    simp [extBasis_apply, hne]
  have hc := continuousOn_frameHodgeLaplacian_of_pure_degree hk C P
    (h := fun _ ↦ extBasis s.1) contDiff_const hdeg
  refine hc.congr fun u hu ↦ ?_
  dsimp only
  rw [frameHodgeLaplacian_eq_clm_jet P hu contDiffAt_const]
  have hf1 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (4 * k)) ↦ extBasis s.1) u = 0 :=
    fderiv_const_apply (extBasis s.1)
  have hf2 : fderiv ℝ (fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (4 * k)) ↦ extBasis s.1)) u = 0 := by
    have : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (4 * k)) ↦ extBasis s.1) = fun _ ↦ 0 :=
      funext fun _ ↦ fderiv_const_apply (extBasis s.1)
    rw [this]; exact fderiv_const_apply 0
  rw [hf1, hf2, map_zero, map_zero, add_zero, add_zero]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Pure-degree continuity of `frameLapJet1` on rank-1 maps `(proj a).smulRight (extBasis s.1)`. -/
private theorem continuousOn_frameLapJet1_rankOne (hk : 1 ≤ k)
    (C : NormalFrameCover hdim o) (P : NormalFramePatch hdim o)
    (a : Fin (4 * k)) (s : Set.powersetCard (Fin (4 * k)) (2 * k)) :
    ContinuousOn
      (fun u ↦ frameLapJet1 P u ((EuclideanSpace.proj (𝕜 := ℝ) a).smulRight (extBasis s.1)))
      P.frameCoord := by
  let L : EuclideanSpace ℝ (Fin (4 * k)) →L[ℝ] ExteriorSpace (4 * k) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).smulRight (extBasis s.1)
  have hdeg : ∀ (u : EuclideanSpace ℝ (Fin (4 * k))) (S : Finset (Fin (4 * k))),
      S.card ≠ 2 * k → L u S = 0 := fun u S hS ↦ by
    have hne : s.1 ≠ S := fun h ↦ hS (h ▸ s.2)
    have h0 : extBasis s.1 S = 0 := by simp [extBasis_apply, hne]
    change (u a • extBasis s.1) S = 0
    rw [← inner_extBasis_left, real_inner_smul_right, inner_extBasis_left, h0, mul_zero]
  have hc := continuousOn_frameHodgeLaplacian_of_pure_degree hk C P
    (h := fun u ↦ L u) L.contDiff hdeg
  have hsub : ContinuousOn
      (fun u ↦ frameHodgeLaplacian P.frame ((fun v ↦ L v) ∘ P.chartToV) (P.chartFromV u) -
        u a • frameLapJet0 P u (extBasis s.1)) P.frameCoord :=
    hc.sub (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.continuousOn).smul
      (continuousOn_frameLapJet0_extBasis hk C P s))
  refine hsub.congr fun u hu ↦ ?_
  dsimp only
  rw [frameHodgeLaplacian_eq_clm_jet P hu L.contDiff.contDiffAt]
  have hf1 : fderiv ℝ (fun v ↦ L v) u = L := L.fderiv
  have hf2 : fderiv ℝ (fderiv ℝ (fun v ↦ L v)) u = 0 := by
    have : fderiv ℝ (fun v ↦ L v) = fun _ ↦ L := funext fun _ ↦ L.fderiv
    rw [this]; exact fderiv_const_apply L
  have hL0 : frameLapJet0 P u (L u) = u a • frameLapJet0 P u (extBasis s.1) := by
    change frameLapJet0 P u (u a • extBasis s.1) = _
    exact map_smul _ _ _
  rw [hf1, hf2, map_zero, add_zero, hL0, add_sub_cancel_left]

/-- Rank-1 expansion of `A : V →L[ℝ] ExteriorSpace (4 * k)` taking pure degree-`2k` values. -/
private theorem clm_expand_of_pure_degree {n r : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] ExteriorSpace n)
    (hA : ∀ (w : EuclideanSpace ℝ (Fin n)) (S : Finset (Fin n)), S.card ≠ r → A w S = 0) :
    A = ∑ a : Fin n, ∑ s : Set.powersetCard (Fin n) r,
      (A (EuclideanSpace.single a 1) s.1) •
        ((EuclideanSpace.proj (𝕜 := ℝ) a).smulRight (extBasis s.1)) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hrhs : (∑ a : Fin n, ∑ s : Set.powersetCard (Fin n) r,
        (A (EuclideanSpace.single a 1) s.1) •
          ((EuclideanSpace.proj (𝕜 := ℝ) a).smulRight (extBasis s.1))) v =
      ∑ a : Fin n, ∑ s : Set.powersetCard (Fin n) r,
        (A (EuclideanSpace.single a 1) s.1) • (v a • extBasis s.1) := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rfl
  rw [hrhs]
  have hv_eq : v = ∑ a : Fin n, v a • EuclideanSpace.single a (1 : ℝ) := by
    simpa [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v).symm
  conv_lhs => rw [hv_eq, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul]
  conv_lhs => rw [ext_expand_of_pure_degree (r := r) (A (EuclideanSpace.single a 1)) (hA _)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ smul_comm _ _ _

/-- Generic triangle-inequality bound for a linear map evaluated on a finite linear combination. -/
private theorem norm_linear_bound_on_basis {ι V W : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : V →L[ℝ] W) (e : ι → V) (c : ι → ℝ) (M : ι → ℝ) (x : V) (r : ℝ)
    (hx : x = ∑ i : ι, c i • e i) (hc : ∀ i, |c i| ≤ r) (hM : ∀ i, ‖T (e i)‖ ≤ M i)
    (hr : 0 ≤ r) :
    ‖T x‖ ≤ (∑ i : ι, M i) * r := by
  rw [hx, map_sum]
  refine (norm_sum_le Finset.univ _).trans ?_
  calc ∑ i : ι, ‖T (c i • e i)‖
      = ∑ i : ι, |c i| * ‖T (e i)‖ := Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : ι, r * M i := Finset.sum_le_sum fun i _ ↦
        mul_le_mul (hc i) (hM i) (norm_nonneg _) hr
    _ = (∑ i : ι, M i) * r := by rw [← Finset.mul_sum, mul_comm]

/-- Nested-sum variant of `norm_linear_bound_on_basis`. -/
private theorem norm_linear_bound_on_basis2 {ι₁ ι₂ V W : Type*} [Fintype ι₁] [Fintype ι₂]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : V →L[ℝ] W) (e : ι₁ → ι₂ → V) (c : ι₁ → ι₂ → ℝ) (M : ι₁ → ι₂ → ℝ) (x : V) (r : ℝ)
    (hx : x = ∑ i : ι₁, ∑ j : ι₂, c i j • e i j)
    (hc : ∀ i j, |c i j| ≤ r) (hM : ∀ i j, ‖T (e i j)‖ ≤ M i j) (hr : 0 ≤ r) :
    ‖T x‖ ≤ (∑ i : ι₁, ∑ j : ι₂, M i j) * r := by
  rw [hx, map_sum]
  refine (norm_sum_le Finset.univ _).trans ?_
  calc ∑ i : ι₁, ‖T (∑ j : ι₂, c i j • e i j)‖
      ≤ ∑ i : ι₁, (∑ j : ι₂, M i j) * r := Finset.sum_le_sum fun i _ ↦
        norm_linear_bound_on_basis T (e i) (c i) (M i) _ r rfl (hc i) (hM i) hr
    _ = (∑ i : ι₁, ∑ j : ι₂, M i j) * r := by rw [← Finset.sum_mul]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Uniform `2`-jet operator bound for `roughMidLaplacian` on a compact subset `Kx ⊆ P.frameCoord`.
This yields uniform-in-`x` bounds on `formNorm (roughMidLaplacian hk o α x)` directly from
uniform bounds on the coordinate `0, 1, 2`-jets of `α`. -/
theorem exists_bound_formNorm_roughMidLaplacian_of_compact (hk : 1 ≤ k)
    (C : NormalFrameCover hdim o) (P : NormalFramePatch hdim o)
    {Kx : Set (EuclideanSpace ℝ (Fin (4 * k)))}
    (hKx : IsCompact Kx) (hKx_sub : Kx ⊆ P.frameCoord) :
    ∃ M_lap : ℝ, 0 ≤ M_lap ∧
      ∀ u ∈ Kx, ∀ α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k), IsSmoothForm 𝓘(ℝ, E) 2 α →
        formNorm (TangentSpace 𝓘(ℝ, E) (P.chartFromV u)) (2 * k)
          (roughMidLaplacian hk o α (P.chartFromV u)) ≤
        M_lap * (‖formToExtFrame P.frame (2 * k) α (P.chartFromV u)‖ +
          ‖fderiv ℝ (formToExtFrame P.frame (2 * k) α ∘ P.chartFromV) u‖ +
          ‖fderiv ℝ (fderiv ℝ (formToExtFrame P.frame (2 * k) α ∘ P.chartFromV)) u‖) := by
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let W := ExteriorSpace (4 * k)
  let L_as : Fin (4 * k) → Set.powersetCard (Fin (4 * k)) (2 * k) → (V →L[ℝ] W) :=
    fun a s ↦ (EuclideanSpace.proj (𝕜 := ℝ) a).smulRight (extBasis s.1)
  have hM0_ex : ∀ s : Set.powersetCard (Fin (4 * k)) (2 * k),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Kx, ‖frameLapJet0 P u (extBasis s.1)‖ ≤ M := fun s ↦ by
    obtain ⟨M, hM⟩ := hKx.exists_bound_of_continuousOn
      ((continuousOn_frameLapJet0_extBasis hk C P s).mono hKx_sub)
    exact ⟨max M 0, le_max_right _ _, fun u hu ↦ (hM u hu).trans (le_max_left _ _)⟩
  choose M0 hM0_nn hM0 using hM0_ex
  let C0 : ℝ := ∑ s : Set.powersetCard (Fin (4 * k)) (2 * k), M0 s
  have hC0_nn : 0 ≤ C0 := Finset.sum_nonneg fun s _ ↦ hM0_nn s
  have hM1_ex : ∀ (a : Fin (4 * k)) (s : Set.powersetCard (Fin (4 * k)) (2 * k)),
      ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Kx, ‖frameLapJet1 P u (L_as a s)‖ ≤ M := fun a s ↦ by
    obtain ⟨M, hM⟩ := hKx.exists_bound_of_continuousOn
      ((continuousOn_frameLapJet1_rankOne hk C P a s).mono hKx_sub)
    exact ⟨max M 0, le_max_right _ _, fun u hu ↦ (hM u hu).trans (le_max_left _ _)⟩
  choose M1 hM1_nn hM1 using hM1_ex
  let C1 : ℝ := ∑ a : Fin (4 * k), ∑ s : Set.powersetCard (Fin (4 * k)) (2 * k), M1 a s
  have hM2_ex : ∀ i : Fin (4 * k), ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Kx, ‖frameVecCoord P i u‖ ≤ M :=
    fun i ↦ by
      obtain ⟨M, hM⟩ := hKx.exists_bound_of_continuousOn
        ((contDiffOn_frameVecCoord P i).continuousOn.mono hKx_sub)
      exact ⟨max M 0, le_max_right _ _, fun u hu ↦ (hM u hu).trans (le_max_left _ _)⟩
  choose M2 hM2_nn hM2 using hM2_ex
  let C2 : ℝ := ∑ i : Fin (4 * k), (M2 i) ^ 2
  refine ⟨max C0 (max C1 C2), le_max_of_le_left hC0_nn, fun u hu α hα ↦ ?_⟩
  have hu_fr : u ∈ P.frameCoord := hKx_sub hu
  have hx_fr : P.chartFromV u ∈ P.frameSet := P.chartFromV_mem_frameSet hu_fr
  let g : V → W := formToExtFrame P.frame (2 * k) α ∘ P.chartFromV
  have hg_cd : ContDiffAt ℝ 2 g u :=
    (contMDiffOn_iff_contDiffOn.mp
      ((PaperLib.contMDiffOn_formToExtFrame_of_normalFramePatch P (by simp) hα).comp
        (P.contMDiffOn_chartFromV_frameCoord.of_le (by simp))
        fun _ hv ↦ P.chartFromV_mem_frameSet hv)).contDiffAt (P.isOpen_frameCoord.mem_nhds hu_fr)
  have hcongr : frameHodgeLaplacian P.frame (g ∘ P.chartToV) (P.chartFromV u) =
      frameHodgeLaplacian P.frame (formToExtFrame P.frame (2 * k) α) (P.chartFromV u) := by
    refine frameHodgeLaplacian_congr P.frame ?_
    filter_upwards [P.isOpen_frameSet.mem_nhds hx_fr] with y hy
    simp [g, Function.comp_apply, P.chartFromV_chartToV hy]
  have hnorm_eq : formNorm (TangentSpace 𝓘(ℝ, E) (P.chartFromV u)) (2 * k)
      (roughMidLaplacian hk o α (P.chartFromV u)) =
      ‖frameLapJet0 P u (g u) + frameLapJet1 P u (fderiv ℝ g u) +
        frameLapJet2 P u (fderiv ℝ (fderiv ℝ g) u)‖ := by
    rw [formNorm_eq_norm_formToExt P hx_fr, ← frameOrthonormalBasis_eq_frameBasisAt P hx_fr,
      ← formToExtFrame_eq_formToExt P.isLocalFrame P.orthonormal (2 * k) _ hx_fr,
      PaperLib.formToExtFrame_roughMidLaplacian_of_isSmoothForm_two hk P hα hx_fr,
      ← hcongr, frameHodgeLaplacian_eq_clm_jet P hu_fr hg_cd]
  have hg_deg : ∀ v ∈ P.frameCoord, ∀ S : Finset (Fin (4 * k)), S.card ≠ 2 * k → g v S = 0 :=
    fun v _ S hS ↦ by
      simp only [g, Function.comp_apply, formToExtFrame_apply_coord]
      split_ifs with h
      · exact False.elim (hS h)
      · rfl
  have hdg_deg : ∀ (w : V) (S : Finset (Fin (4 * k))), S.card ≠ 2 * k →
      (fderiv ℝ g u w) S = 0 := fun w S hS ↦ by
    let evS : W →L[ℝ] ℝ := innerSL ℝ (extBasis S)
    have hdiff_g : DifferentiableAt ℝ g u := hg_cd.differentiableAt (by norm_num)
    have hcomp : HasFDerivAt (evS ∘ g) (evS.comp (fderiv ℝ g u)) u :=
      evS.hasFDerivAt.comp u hdiff_g.hasFDerivAt
    have hev_zero : (evS ∘ g) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [P.isOpen_frameCoord.mem_nhds hu_fr] with v hv
      change ⟪extBasis S, g v⟫_ℝ = 0
      rw [inner_extBasis_left, hg_deg v hv S hS]
    have h0 : HasFDerivAt (evS ∘ g) (0 : V →L[ℝ] ℝ) u :=
      (hasFDerivAt_const (0 : ℝ) u).congr_of_eventuallyEq hev_zero
    have h1 := congr_arg (fun L : V →L[ℝ] ℝ ↦ L w) (hcomp.unique h0)
    change ⟪extBasis S, fderiv ℝ g u w⟫_ℝ = 0 at h1
    rwa [inner_extBasis_left] at h1
  have hbd0 : ‖frameLapJet0 P u (g u)‖ ≤ C0 * ‖g u‖ :=
    norm_linear_bound_on_basis (frameLapJet0 P u) (fun s ↦ extBasis s.1)
      (fun s ↦ g u s.1) M0 (g u) ‖g u‖
      (ext_expand_of_pure_degree (r := 2 * k) (g u) (hg_deg u hu_fr))
      (fun s ↦ abs_ext_coord_le_norm (g u) s.1) (fun s ↦ hM0 s u hu) (norm_nonneg _)
  have hbd1 : ‖frameLapJet1 P u (fderiv ℝ g u)‖ ≤ C1 * ‖fderiv ℝ g u‖ :=
    norm_linear_bound_on_basis2 (frameLapJet1 P u) L_as
      (fun a s ↦ fderiv ℝ g u (EuclideanSpace.single a 1) s.1) M1 (fderiv ℝ g u) ‖fderiv ℝ g u‖
      (clm_expand_of_pure_degree (r := 2 * k) (fderiv ℝ g u) hdg_deg)
      (fun a s ↦ by
        have hsn : ‖EuclideanSpace.single a (1 : ℝ)‖ = 1 := by
          rw [← EuclideanSpace.basisFun_apply]
          exact (EuclideanSpace.basisFun (Fin (4 * k)) ℝ).orthonormal.1 a
        calc |fderiv ℝ g u (EuclideanSpace.single a 1) s.1|
            ≤ ‖fderiv ℝ g u (EuclideanSpace.single a 1)‖ := abs_ext_coord_le_norm _ _
          _ ≤ ‖fderiv ℝ g u‖ * ‖EuclideanSpace.single a (1 : ℝ)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ g u‖ := by rw [hsn, mul_one])
      (fun a s ↦ hM1 a s u hu) (ContinuousLinearMap.opNorm_nonneg _)
  have hbd2 : ‖frameLapJet2 P u (fderiv ℝ (fderiv ℝ g) u)‖ ≤
      C2 * ‖fderiv ℝ (fderiv ℝ g) u‖ := by
    rw [frameLapJet2_apply, norm_neg]
    calc ‖∑ i : Fin (4 * k),
            (fderiv ℝ (fderiv ℝ g) u) (frameVecCoord P i u) (frameVecCoord P i u)‖
        ≤ ∑ i : Fin (4 * k),
            ‖(fderiv ℝ (fderiv ℝ g) u) (frameVecCoord P i u) (frameVecCoord P i u)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin (4 * k), ‖fderiv ℝ (fderiv ℝ g) u‖ * (M2 i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            have hv := hM2 i u hu
            calc ‖(fderiv ℝ (fderiv ℝ g) u) (frameVecCoord P i u) (frameVecCoord P i u)‖
                ≤ ‖(fderiv ℝ (fderiv ℝ g) u) (frameVecCoord P i u)‖ * ‖frameVecCoord P i u‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ (‖fderiv ℝ (fderiv ℝ g) u‖ * ‖frameVecCoord P i u‖) * ‖frameVecCoord P i u‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ = ‖fderiv ℝ (fderiv ℝ g) u‖ * ‖frameVecCoord P i u‖ ^ 2 := by ring
              _ ≤ ‖fderiv ℝ (fderiv ℝ g) u‖ * (M2 i) ^ 2 :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (norm_nonneg _)
      _ = C2 * ‖fderiv ℝ (fderiv ℝ g) u‖ := by rw [← Finset.mul_sum, mul_comm]
  rw [hnorm_eq]
  have hM_ge0 : C0 ≤ max C0 (max C1 C2) := le_max_left _ _
  have hM_ge1 : C1 ≤ max C0 (max C1 C2) := le_max_of_le_right (le_max_left _ _)
  have hM_ge2 : C2 ≤ max C0 (max C1 C2) := le_max_of_le_right (le_max_right _ _)
  have htr : ‖frameLapJet0 P u (g u) + frameLapJet1 P u (fderiv ℝ g u) +
      frameLapJet2 P u (fderiv ℝ (fderiv ℝ g) u)‖ ≤
      ‖frameLapJet0 P u (g u)‖ + ‖frameLapJet1 P u (fderiv ℝ g u)‖ +
        ‖frameLapJet2 P u (fderiv ℝ (fderiv ℝ g) u)‖ := by
    calc _ ≤ ‖frameLapJet0 P u (g u) + frameLapJet1 P u (fderiv ℝ g u)‖ +
            ‖frameLapJet2 P u (fderiv ℝ (fderiv ℝ g) u)‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  calc _ ≤ C0 * ‖g u‖ + C1 * ‖fderiv ℝ g u‖ + C2 * ‖fderiv ℝ (fderiv ℝ g) u‖ := by linarith
    _ ≤ max C0 (max C1 C2) * (‖g u‖ + ‖fderiv ℝ g u‖ + ‖fderiv ℝ (fderiv ℝ g) u‖) := by
        nlinarith [norm_nonneg (g u), norm_nonneg (fderiv ℝ g u),
          norm_nonneg (fderiv ℝ (fderiv ℝ g) u)]

/-! ### 2. Smoothness, uniform bounds, and heat PDE for `heatOpApprox` -/

/-- Helper: `y ↦ C.pou r y • formToExtFrame (C.patch r).frame (2 * k) α y` is continuous, hence
integrable on compact `M`. -/
private theorem integrable_pou_smul_formToExtFrame (C : NormalFrameCover hdim o)
    (r : Fin C.numPatches) {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)}
    (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    Integrable (fun y ↦ C.pou r y • formToExtFrame (C.patch r).frame (2 * k) α y)
      (riemannianVolume 𝓘(ℝ, E) M) := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hcont : Continuous (fun y ↦ C.pou r y • formToExtFrame (C.patch r).frame (2 * k) α y) := by
    rw [continuous_iff_continuousAt]
    intro y₀
    by_cases hy₀ : y₀ ∈ (C.patch r).frameSet
    · exact ((C.pou r).2.continuous.continuousAt).smul
        ((PaperLib.contMDiffOn_formToExtFrame_of_normalFramePatch (C.patch r) (by simp)
          hα).continuousOn.continuousAt ((C.patch r).isOpen_frameSet.mem_nhds hy₀))
    · have hy₀_not : y₀ ∉ tsupport (C.pou r) := fun h ↦
        hy₀ ((C.patch r).baseSet_subset_frameSet (C.tsupport_subset_baseSet r h))
      refine (continuousAt_const (y := (0 : ExteriorSpace (4 * k)))).congr ?_
      filter_upwards [(_root_.isClosed_tsupport (C.pou r)).isOpen_compl.mem_nhds hy₀_not] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Weighted patch-coordinate decomposition of `formToExtFrame Qx.frame (2 * k) (heatOpApprox ...)`
as a finite sum over `r : Fin C.numPatches` of `kernelInFrame` integrals. -/
private theorem formToExtFrame_heatOpApprox_eq_sum (C : NormalFrameCover hdim o) {N : ℕ}
    (hN : 2 * k ≤ N) (hN4 : 4 ≤ 2 * (N - 2 * k)) {t : ℝ} (ht : 0 < t)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α)
    (Qx : NormalFramePatch hdim o) {u : EuclideanSpace ℝ (Fin (4 * k))} (hu : u ∈ Qx.frameCoord) :
    formToExtFrame Qx.frame (2 * k) (heatOpApprox C N t α) (Qx.chartFromV u) =
      ∑ r : Fin C.numPatches,
        ∫ y, kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u y
          (C.pou r y • formToExtFrame (C.patch r).frame (2 * k) α y)
          ∂riemannianVolume 𝓘(ℝ, E) M := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hx : Qx.chartFromV u ∈ Qx.frameSet := Qx.chartFromV_mem_frameSet hu
  rw [formToExtFrame_eq_formToExt Qx.isLocalFrame Qx.orthonormal (2 * k) _ hx,
    frameOrthonormalBasis_eq_frameBasisAt Qx hx]
  have hint := integrable_heatKernelApprox_apply C hN hN4 ht hα (Qx.chartFromV u)
  let fE := (formToExt (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap
  change fE (∫ y, heatKernelApprox C N t (Qx.chartFromV u) y (α y)
    ∂riemannianVolume 𝓘(ℝ, E) M) = _
  rw [← fE.integral_comp_comm hint]
  have hterm_eq : ∀ (r : Fin C.numPatches) (y : M),
      kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u y
        (C.pou r y • formToExtFrame (C.patch r).frame (2 * k) α y) =
      C.pou r y • fE (heatKernelApprox C N t (Qx.chartFromV u) y (α y)) := fun r y ↦ by
    by_cases hy : y ∈ tsupport (C.pou r)
    · have hy_fr : y ∈ (C.patch r).frameSet :=
        (C.patch r).baseSet_subset_frameSet (C.tsupport_subset_baseSet r hy)
      rw [map_smul]
      congr 1
      rw [formToExtFrame_eq_formToExt (C.patch r).isLocalFrame (C.patch r).orthonormal
          (2 * k) α hy_fr, frameOrthonormalBasis_eq_frameBasisAt (C.patch r) hy_fr]
      have h1 := formToExtFrame_kernel_apply_eq Qx (C.patch r) (heatKernelApprox C N t)
        hu hy_fr (α y)
      rw [← h1, formToExtFrame_eq_formToExt Qx.isLocalFrame Qx.orthonormal (2 * k) _ hx,
        frameOrthonormalBasis_eq_frameBasisAt Qx hx]
      rfl
    · have hp0 : C.pou r y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hp0]
  have hint_r : ∀ r : Fin C.numPatches, Integrable
      (fun y ↦ kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u y
        (C.pou r y • formToExtFrame (C.patch r).frame (2 * k) α y))
      (riemannianVolume 𝓘(ℝ, E) M) := fun r ↦ by
    have hEq_r : (fun y ↦ kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u y
          (C.pou r y • formToExtFrame (C.patch r).frame (2 * k) α y)) =
        fun y ↦ C.pou r y • fE (heatKernelApprox C N t (Qx.chartFromV u) y (α y)) :=
      funext (hterm_eq r)
    rw [hEq_r]
    exact ((C.pou r).2.continuous.smul (fE.continuous.comp
      (continuous_heatKernelApprox_apply C hN hN4 ht hα
        (Qx.chartFromV u)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum _ fun r _ ↦ hint_r r]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp_rw [hterm_eq]
  rw [← Finset.sum_smul, C.sum_pou_eq_one, one_smul]

/-- `heatOpApprox C N t α` is `C^m` on `M` for any `C^0` `2k`-form `α` when
`m + 4 ≤ 2 * (N - 2 * k)`. -/
theorem isSmoothForm_heatOpApprox (C : NormalFrameCover hdim o) {N m : ℕ}
    (hN : 2 * k ≤ N) (hm : m + 4 ≤ 2 * (N - 2 * k)) {t : ℝ} (ht : 0 < t)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    IsSmoothForm 𝓘(ℝ, E) (m : WithTop ℕ∞) (heatOpApprox C N t α) := by
  refine isSmoothForm_of_forall_frame (hdim := hdim) (o := o) (by simp) fun x₀ ↦ ?_
  obtain ⟨ix, hix⟩ := C.exists_mem_support x₀
  let Qx := C.patch ix
  have hx₀ : x₀ ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  refine ⟨Qx, hx₀, ?_⟩
  let g_r : Fin C.numPatches → M → ExteriorSpace (4 * k) :=
    fun r y ↦ C.pou r y • formToExtFrame (C.patch r).frame (2 * k) α y
  have hcd_sum : ContDiffOn ℝ (m : WithTop ℕ∞)
      (fun u ↦ ∑ r : Fin C.numPatches,
        ∫ y, kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u y (g_r r y)
          ∂riemannianVolume 𝓘(ℝ, E) M) Qx.frameCoord :=
    ContDiffOn.sum fun r _ ↦
      (contDiffOn_integral_kernelInFrame_heatKernelApprox C hN hm Qx r ht
        (integrable_pou_smul_formToExtFrame C r hα)
        (fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy])).1
  have hmd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ExteriorSpace (4 * k)) (m : WithTop ℕ∞)
      (fun x ↦ ∑ r : Fin C.numPatches,
        ∫ y, kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) (Qx.chartToV x) y (g_r r y)
          ∂riemannianVolume 𝓘(ℝ, E) M) Qx.frameSet :=
    hcd_sum.contMDiffOn.comp (Qx.contMDiffOn_chartToV.of_le (by simp))
      fun _ hx ↦ Qx.chartToV_mem_frameCoord hx
  refine (hmd.contMDiffAt (Qx.isOpen_frameSet.mem_nhds hx₀)).congr_of_eventuallyEq ?_
  filter_upwards [Qx.isOpen_frameSet.mem_nhds hx₀] with x hx
  have heq := formToExtFrame_heatOpApprox_eq_sum C hN (by omega) ht hα Qx
    (Qx.chartToV_mem_frameCoord hx)
  rwa [Qx.chartFromV_chartToV hx] at heq

omit [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Helper: image of `tsupport (C.pou r)` in patch `r` is compact. -/
private theorem isCompact_tsupport_chartToV (C : NormalFrameCover hdim o) (r : Fin C.numPatches) :
    IsCompact ((C.patch r).chartToV '' tsupport (C.pou r)) :=
  (C.isCompact_tsupport r).image_of_continuousOn
    ((C.patch r).contMDiffOn_chartToV.continuousOn.mono
      ((C.tsupport_subset_baseSet r).trans (C.patch r).baseSet_subset_frameSet))

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Helper: image of `tsupport (C.pou r)` in patch `r` lies inside `frameCoord`. -/
private theorem tsupport_chartToV_subset_frameCoord (C : NormalFrameCover hdim o)
    (r : Fin C.numPatches) :
    (C.patch r).chartToV '' tsupport (C.pou r) ⊆ (C.patch r).frameCoord := by
  rintro _ ⟨y, hy, rfl⟩
  exact (C.patch r).chartToV_mem_frameCoord
    ((C.patch r).baseSet_subset_frameSet (C.tsupport_subset_baseSet r hy))

/-- Uniform `formNorm` bounds for BOTH `heatOpApprox C N t α` and
`roughMidLaplacian hk o (heatOpApprox C N t α)` over `(t, x) ∈ [t₁, t₂] × M`. -/
theorem exists_bound_formNorm_heatOpApprox_and_laplacian_on_Icc (hk : 1 ≤ k)
    (C : NormalFrameCover hdim o) {N : ℕ} (hN : 2 * k + 3 ≤ N)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc t₁ t₂, ∀ x : M,
      formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOpApprox C N t α x) ≤ B ∧
      formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (roughMidLaplacian hk o (heatOpApprox C N t α) x) ≤ B := by
  classical
  have hN0 : 2 * k ≤ N := by omega
  have hm2 : 2 + 4 ≤ 2 * (N - 2 * k) := by omega
  let g_r : Fin C.numPatches → M → ExteriorSpace (4 * k) :=
    fun r y ↦ C.pou r y • formToExtFrame (C.patch r).frame (2 * k) α y
  have hg_int : ∀ r : Fin C.numPatches, Integrable (g_r r) (riemannianVolume 𝓘(ℝ, E) M) :=
    fun r ↦ integrable_pou_smul_formToExtFrame C r hα
  have hg_supp : ∀ (r : Fin C.numPatches) (y : M), y ∉ tsupport (C.pou r) → g_r r y = 0 :=
    fun r y hy ↦ by simp [g_r, image_eq_zero_of_notMem_tsupport hy]
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let W := ExteriorSpace (4 * k)
  let c1 : ℝ := ‖curry1CLM V W‖
  let c2 : ℝ := ‖curry2CLM V W‖
  have hpatch : ∀ q : Fin C.numPatches, ∃ Bq : ℝ, 0 ≤ Bq ∧
      ∀ t ∈ Set.Icc t₁ t₂, ∀ x ∈ tsupport (C.pou q),
        formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOpApprox C N t α x) ≤ Bq ∧
        formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
          (roughMidLaplacian hk o (heatOpApprox C N t α) x) ≤ Bq := fun q ↦ by
    let Qx := C.patch q
    let Kq := Qx.chartToV '' tsupport (C.pou q)
    obtain ⟨M_lap, hMlap_nn, hMlap⟩ :=
      exists_bound_formNorm_roughMidLaplacian_of_compact hk C Qx
        (isCompact_tsupport_chartToV C q) (tsupport_chartToV_subset_frameCoord C q)
    choose Br hBr_nn hBr using fun r : Fin C.numPatches ↦
      exists_bound_iteratedFDeriv_integral_kernelInFrame_heatKernelApprox C hN0 hm2 Qx r ht₁ ht₁₂
        (isCompact_tsupport_chartToV C q) (tsupport_chartToV_subset_frameCoord C q)
    let S_bd : ℝ := ∑ r : Fin C.numPatches,
      Br r * ∫ y, ‖g_r r y‖ ∂riemannianVolume 𝓘(ℝ, E) M
    have hS_nn : 0 ≤ S_bd := Finset.sum_nonneg fun r _ ↦
      mul_nonneg (hBr_nn r) (integral_nonneg fun _ ↦ norm_nonneg _)
    let Bq : ℝ := max S_bd (M_lap * (S_bd + c1 * S_bd + c2 * S_bd))
    refine ⟨Bq, le_max_of_le_left hS_nn, fun t ht x hx ↦ ?_⟩
    have ht_pos : 0 < t := ht₁.trans_le ht.1
    have hx_fr : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.tsupport_subset_baseSet q hx)
    let u := Qx.chartToV x
    have hu_Kq : u ∈ Kq := ⟨x, hx, rfl⟩
    have hu_fr : u ∈ Qx.frameCoord := tsupport_chartToV_subset_frameCoord C q hu_Kq
    have hsm : IsSmoothForm 𝓘(ℝ, E) 2 (heatOpApprox C N t α) := by
      exact_mod_cast isSmoothForm_heatOpApprox C hN0 hm2 ht_pos hα
    let F_r : Fin C.numPatches → V → W := fun r u' ↦
      ∫ y, kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u' y (g_r r y)
        ∂riemannianVolume 𝓘(ℝ, E) M
    have hEq_ev : (formToExtFrame Qx.frame (2 * k) (heatOpApprox C N t α) ∘ Qx.chartFromV)
        =ᶠ[𝓝 u] fun u' ↦ ∑ r : Fin C.numPatches, F_r r u' := by
      filter_upwards [Qx.isOpen_frameCoord.mem_nhds hu_fr] with u' hu'
      exact formToExtFrame_heatOpApprox_eq_sum C hN0 (by omega) ht_pos hα Qx hu'
    have hcd_r : ∀ r : Fin C.numPatches, ∀ j ≤ 2, ContDiffAt ℝ (j : WithTop ℕ∞) (F_r r) u :=
      fun r j hj ↦ ((contDiffOn_integral_kernelInFrame_heatKernelApprox C hN0 hm2 Qx r ht_pos
        (hg_int r) (hg_supp r)).1.contDiffAt (Qx.isOpen_frameCoord.mem_nhds hu_fr)).of_le
          (by exact_mod_cast hj)
    have hiter_le : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j
        (formToExtFrame Qx.frame (2 * k) (heatOpApprox C N t α) ∘ Qx.chartFromV) u‖ ≤ S_bd := by
      intro j hj
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hEq_ev j).eq_of_nhds]
      have hsum_iter : iteratedFDeriv ℝ j (fun u' ↦ ∑ r : Fin C.numPatches, F_r r u') u =
          ∑ r : Fin C.numPatches, iteratedFDeriv ℝ j (F_r r) u := by
        have hsum_fn : (fun u' ↦ ∑ r : Fin C.numPatches, F_r r u') =
            ∑ r : Fin C.numPatches, F_r r := funext fun u' ↦ by simp
        rw [hsum_fn]
        exact iteratedFDeriv_sum_apply fun r _ ↦ hcd_r r j (by exact_mod_cast hj)
      rw [hsum_iter]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦
        hBr r t ht u hu_Kq j hj (g_r r) (hg_int r) (hg_supp r))
    have h0 : ‖formToExtFrame Qx.frame (2 * k) (heatOpApprox C N t α) x‖ ≤ S_bd := by
      have h := hiter_le 0 (by omega)
      rw [norm_iteratedFDeriv_zero, Function.comp_apply, Qx.chartFromV_chartToV hx_fr] at h
      exact h
    have hnorm_u : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) (heatOpApprox C N t α x) ≤ S_bd := by
      rw [formNorm_eq_norm_formToExt Qx hx_fr, ← frameOrthonormalBasis_eq_frameBasisAt Qx hx_fr,
        ← formToExtFrame_eq_formToExt Qx.isLocalFrame Qx.orthonormal (2 * k) _ hx_fr]
      exact h0
    have h1 : ‖fderiv ℝ (formToExtFrame Qx.frame (2 * k) (heatOpApprox C N t α) ∘
        Qx.chartFromV) u‖ ≤ c1 * S_bd := by
      rw [← curry1CLM_iteratedFDeriv]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (hiter_le 1 (by omega)) (ContinuousLinearMap.opNorm_nonneg _))
    have h2 : ‖fderiv ℝ (fderiv ℝ (formToExtFrame Qx.frame (2 * k) (heatOpApprox C N t α) ∘
        Qx.chartFromV)) u‖ ≤ c2 * S_bd := by
      rw [← curry2CLM_iteratedFDeriv]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (hiter_le 2 le_rfl) (ContinuousLinearMap.opNorm_nonneg _))
    have hlap := hMlap u hu_Kq (heatOpApprox C N t α) hsm
    rw [Qx.chartFromV_chartToV hx_fr] at hlap
    have hlap_bd : formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k)
        (roughMidLaplacian hk o (heatOpApprox C N t α) x) ≤
        M_lap * (S_bd + c1 * S_bd + c2 * S_bd) :=
      hlap.trans (mul_le_mul_of_nonneg_left (by linarith) hMlap_nn)
    exact ⟨hnorm_u.trans (le_max_left _ _), hlap_bd.trans (le_max_right _ _)⟩
  choose Bq hBq_nn hBq using hpatch
  refine ⟨∑ q : Fin C.numPatches, Bq q, Finset.sum_nonneg fun q _ ↦ hBq_nn q, fun t ht x ↦ ?_⟩
  obtain ⟨q, hq⟩ := C.exists_mem_support x
  have hle : Bq q ≤ ∑ q' : Fin C.numPatches, Bq q' :=
    Finset.single_le_sum (fun q' _ ↦ hBq_nn q') (Finset.mem_univ q)
  have hb := hBq q t ht x (subset_tsupport _ hq)
  exact ⟨hb.1.trans hle, hb.2.trans hle⟩

/-- `roughMidLaplacian` commutes with the spatial integral defining `heatOpApprox C N t α`. -/
theorem roughMidLaplacian_heatOpApprox (hk : 1 ≤ k) (C : NormalFrameCover hdim o)
    {N : ℕ} (hN : 2 * k + 3 ≤ N) {t : ℝ} (ht : 0 < t)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (x : M) :
    roughMidLaplacian hk o (heatOpApprox C N t α) x =
      ∫ y, roughMidLaplacian hk o (fun z ↦ heatKernelApprox C N t z y (α y)) x
        ∂riemannianVolume 𝓘(ℝ, E) M := by
  have hN0 : 2 * k ≤ N := by omega
  have hm2 : 2 + 4 ≤ 2 * (N - 2 * k) := by omega
  obtain ⟨ix, hix⟩ := C.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  let u₀ := Qx.chartToV x
  have hu₀ : u₀ ∈ Qx.frameCoord := Qx.chartToV_mem_frameCoord hx
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let F : M → RoughForm 𝓘(ℝ, E) M ℝ (2 * k) := fun y z ↦ heatKernelApprox C N t z y (α y)
  let g_r : Fin C.numPatches → M → ExteriorSpace (4 * k) :=
    fun r y ↦ C.pou r y • formToExtFrame (C.patch r).frame (2 * k) α y
  let H_r : Fin C.numPatches → EuclideanSpace ℝ (Fin (4 * k)) → M → ExteriorSpace (4 * k) :=
    fun r u y ↦ kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u y (g_r r y)
  have hgr_int : ∀ r : Fin C.numPatches, Integrable (g_r r) μ :=
    fun r ↦ integrable_pou_smul_formToExtFrame C r hα
  have hgr_supp : ∀ (r : Fin C.numPatches) (y : M), y ∉ tsupport (C.pou r) → g_r r y = 0 :=
    fun r y hy ↦ by simp [g_r, image_eq_zero_of_notMem_tsupport hy]
  have hF_ext : ∀ (y : M) {u : EuclideanSpace ℝ (Fin (4 * k))}, u ∈ Qx.frameCoord →
      formToExtFrame Qx.frame (2 * k) (F y) (Qx.chartFromV u) =
        ∑ r : Fin C.numPatches, H_r r u y := fun y {u} hu ↦ by
    have hsum_y : ∑ r : Fin C.numPatches, H_r r u y =
        ∑ r : Fin C.numPatches, C.pou r y • formToExtFrame Qx.frame (2 * k) (F y)
          (Qx.chartFromV u) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hy : y ∈ tsupport (C.pou r)
      · have hy_fr : y ∈ (C.patch r).frameSet :=
          (C.patch r).baseSet_subset_frameSet (C.tsupport_subset_baseSet r hy)
        dsimp only [H_r, g_r]
        rw [map_smul]
        congr 1
        rw [formToExtFrame_eq_formToExt (C.patch r).isLocalFrame (C.patch r).orthonormal
            (2 * k) α hy_fr, frameOrthonormalBasis_eq_frameBasisAt (C.patch r) hy_fr]
        exact (formToExtFrame_kernel_apply_eq Qx (C.patch r) (heatKernelApprox C N t)
          hu hy_fr (α y)).symm
      · simp [H_r, g_r, image_eq_zero_of_notMem_tsupport hy]
    rw [hsum_y, ← Finset.sum_smul, C.sum_pou_eq_one, one_smul]
  have hF_ext_ev : ∀ y : M, (formToExtFrame Qx.frame (2 * k) (F y) ∘ Qx.chartFromV) =ᶠ[𝓝 u₀]
      fun u ↦ ∑ r : Fin C.numPatches, H_r r u y := fun y ↦ by
    filter_upwards [Qx.isOpen_frameCoord.mem_nhds hu₀] with u hu
    exact hF_ext y hu
  have hHr_int_j : ∀ r : Fin C.numPatches, ∀ j ≤ 2,
      Integrable (fun y ↦ iteratedFDeriv ℝ j (H_r r · y) u₀) μ := fun r j hj ↦
    integrable_iteratedFDeriv_kernelInFrame_heatKernelApprox_apply C hN0 hm2 Qx r ht hu₀ hj
      (hgr_int r) (hgr_supp r)
  have hcd_Hr : ∀ r : Fin C.numPatches, ∀ y : M, ∀ j ≤ 2,
      ContDiffAt ℝ (j : WithTop ℕ∞) (H_r r · y) u₀ := fun r y j hj ↦ by
    by_cases hy : y ∈ tsupport (C.pou r)
    · exact (((ContinuousLinearMap.apply ℝ _ (g_r r y)).contDiff.comp_contDiffOn
        (contDiffOn_kernelInFrame_heatKernelApprox_x C hN0 hm2 ht Qx (C.patch r)
          ((C.patch r).baseSet_subset_frameSet (C.tsupport_subset_baseSet r hy)))).contDiffAt
            (Qx.isOpen_frameCoord.mem_nhds hu₀)).of_le (by exact_mod_cast hj)
    · have h0 : (H_r r · y) = fun _ ↦ 0 := funext fun _ ↦ by simp [H_r, hgr_supp r y hy]
      rw [h0]; exact contDiffAt_const
  have hiter_F_eq : ∀ y : M, ∀ j ≤ 2,
      iteratedFDeriv ℝ j (formToExtFrame Qx.frame (2 * k) (F y) ∘ Qx.chartFromV) u₀ =
        ∑ r : Fin C.numPatches, iteratedFDeriv ℝ j (H_r r · y) u₀ := fun y j hj ↦ by
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ (hF_ext_ev y) j).eq_of_nhds]
    have hsum_fn : (fun u ↦ ∑ r : Fin C.numPatches, H_r r u y) =
        ∑ r : Fin C.numPatches, (H_r r · y) := funext fun u ↦ by simp
    rw [hsum_fn]
    exact iteratedFDeriv_sum_apply fun r _ ↦ hcd_Hr r y j (by exact_mod_cast hj)
  have hint_iter : ∀ j ≤ 2, Integrable
      (fun y ↦ iteratedFDeriv ℝ j (formToExtFrame Qx.frame (2 * k) (F y) ∘ Qx.chartFromV) u₀)
      μ := fun j hj ↦ by
    simp_rw [hiter_F_eq _ j hj]
    exact integrable_finsetSum Finset.univ fun r _ ↦ hHr_int_j r j hj
  have hiter_comm : ∀ j ≤ 2,
      iteratedFDeriv ℝ j (fun u ↦ ∫ y, formToExtFrame Qx.frame (2 * k) (F y) (Qx.chartFromV u) ∂μ)
        u₀ =
      ∫ y, iteratedFDeriv ℝ j (formToExtFrame Qx.frame (2 * k) (F y) ∘ Qx.chartFromV) u₀ ∂μ := by
    intro j hj
    have hEq_int : (fun u ↦ ∫ y, formToExtFrame Qx.frame (2 * k) (F y) (Qx.chartFromV u) ∂μ)
        =ᶠ[𝓝 u₀] fun u ↦ ∑ r : Fin C.numPatches, ∫ y, H_r r u y ∂μ := by
      filter_upwards [Qx.isOpen_frameCoord.mem_nhds hu₀] with u hu
      have h1 := formToExtFrame_heatOpApprox_eq_sum C hN0 (by omega) ht hα Qx hu
      have h2 : formToExtFrame Qx.frame (2 * k) (heatOpApprox C N t α) (Qx.chartFromV u) =
          ∫ y, formToExtFrame Qx.frame (2 * k) (F y) (Qx.chartFromV u) ∂μ := by
        have hxu := Qx.chartFromV_mem_frameSet hu
        rw [formToExtFrame_eq_formToExt Qx.isLocalFrame Qx.orthonormal (2 * k) _ hxu,
          frameOrthonormalBasis_eq_frameBasisAt Qx hxu]
        let fE := (formToExt (Qx.frameBasisAt hxu) (2 * k)).toContinuousLinearMap
        change fE (∫ y, F y (Qx.chartFromV u) ∂μ) = _
        rw [← fE.integral_comp_comm
          (integrable_heatKernelApprox_apply C hN0 (by omega) ht hα (Qx.chartFromV u))]
        refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [formToExtFrame_eq_formToExt Qx.isLocalFrame Qx.orthonormal (2 * k) _ hxu,
          frameOrthonormalBasis_eq_frameBasisAt Qx hxu]; rfl
      rw [← h2, h1]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hEq_int j).eq_of_nhds]
    have hcd_int : ∀ r : Fin C.numPatches, ContDiffAt ℝ (j : WithTop ℕ∞)
        (fun u ↦ ∫ y, H_r r u y ∂μ) u₀ := fun r ↦
      ((contDiffOn_integral_kernelInFrame_heatKernelApprox C hN0 hm2 Qx r ht
        (hgr_int r) (hgr_supp r)).1.contDiffAt
          (Qx.isOpen_frameCoord.mem_nhds hu₀)).of_le (by exact_mod_cast hj)
    have hsum_fn : (fun u ↦ ∑ r : Fin C.numPatches, ∫ y, H_r r u y ∂μ) =
        ∑ r : Fin C.numPatches, (fun u ↦ ∫ y, H_r r u y ∂μ) := funext fun u ↦ by simp
    rw [hsum_fn, iteratedFDeriv_sum_apply fun r _ ↦ hcd_int r]
    simp_rw [hiter_F_eq _ j hj]
    rw [integral_finsetSum _ fun r _ ↦ hHr_int_j r j hj]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact (contDiffOn_integral_kernelInFrame_heatKernelApprox C hN0 hm2 Qx r ht
      (hgr_int r) (hgr_supp r)).2 u₀ hu₀ j hj
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let W := ExteriorSpace (4 * k)
  have hint0 : Integrable (fun y ↦ formToExtFrame Qx.frame (2 * k) (F y) x) μ := by
    have h1 := (formToExt (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap.integrable_comp
      (integrable_heatKernelApprox_apply C hN0 (by omega) ht hα x)
    refine h1.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [formToExtFrame_eq_formToExt Qx.isLocalFrame Qx.orthonormal (2 * k) _ hx,
      frameOrthonormalBasis_eq_frameBasisAt Qx hx]; rfl
  have hint1 : Integrable (fun y ↦ fderiv ℝ (formToExtFrame Qx.frame (2 * k) (F y) ∘
      Qx.chartFromV) u₀) μ := by
    have hEq : (fun y ↦ fderiv ℝ (formToExtFrame Qx.frame (2 * k) (F y) ∘ Qx.chartFromV) u₀) =
        fun y ↦ curry1CLM V W (iteratedFDeriv ℝ 1
          (formToExtFrame Qx.frame (2 * k) (F y) ∘ Qx.chartFromV) u₀) :=
      funext fun y ↦ (curry1CLM_iteratedFDeriv _ u₀).symm
    rw [hEq]; exact (curry1CLM V W).integrable_comp (hint_iter 1 (by omega))
  have hint2 : Integrable (fun y ↦ fderiv ℝ (fderiv ℝ (formToExtFrame Qx.frame (2 * k) (F y) ∘
      Qx.chartFromV)) u₀) μ := by
    have hEq : (fun y ↦ fderiv ℝ (fderiv ℝ (formToExtFrame Qx.frame (2 * k) (F y) ∘
          Qx.chartFromV)) u₀) =
        fun y ↦ curry2CLM V W (iteratedFDeriv ℝ 2
          (formToExtFrame Qx.frame (2 * k) (F y) ∘ Qx.chartFromV) u₀) :=
      funext fun y ↦ (curry2CLM_iteratedFDeriv _ u₀).symm
    rw [hEq]; exact (curry2CLM V W).integrable_comp (hint_iter 2 le_rfl)
  have hf1 : fderiv ℝ (fun u ↦ ∫ y, formToExtFrame Qx.frame (2 * k) (F y) (Qx.chartFromV u) ∂μ)
      u₀ = ∫ y, fderiv ℝ (formToExtFrame Qx.frame (2 * k) (F y) ∘ Qx.chartFromV) u₀ ∂μ :=
    fderiv_integral_of_iteratedFDeriv_eq (hiter_comm 1 (by omega)) (hint_iter 1 (by omega))
  have hf2 : fderiv ℝ (fderiv ℝ (fun u ↦
        ∫ y, formToExtFrame Qx.frame (2 * k) (F y) (Qx.chartFromV u) ∂μ)) u₀ =
      ∫ y, fderiv ℝ (fderiv ℝ (formToExtFrame Qx.frame (2 * k) (F y) ∘ Qx.chartFromV)) u₀ ∂μ :=
    fderiv_fderiv_integral_of_iteratedFDeriv_eq (hiter_comm 2 le_rfl) (hint_iter 2 le_rfl)
  have hfun_op : heatOpApprox C N t α = fun z ↦ ∫ y, F y z ∂μ := rfl
  have hsm_int : IsSmoothForm 𝓘(ℝ, E) 2 (fun z ↦ ∫ y, F y z ∂μ) := by
    rw [← hfun_op]
    exact_mod_cast isSmoothForm_heatOpApprox C hN0 hm2 ht hα
  rw [hfun_op]
  exact PaperLib.roughMidLaplacian_integral_eq hk Qx hx
    (fun z _ ↦ integrable_heatKernelApprox_apply C hN0 (by omega) ht hα z)
    (ae_of_all _ fun y ↦ by
      exact_mod_cast isSmoothForm_heatKernelApprox_x C hN0 hm2 ht y (α y))
    hsm_int
    hint0 hint1 hint2 hf1 hf2

/-- **Exact heat PDE for `heatOpApprox C N t α`**:
for `2 * k + 3 ≤ N`, `t₀ > 0`, `C^0` `2k`-form `α`, and `x : M`:
`HasDerivAt (fun t ↦ heatOpApprox C N t α x)`
`(-roughMidLaplacian hk o (heatOpApprox C N t₀ α) x) t₀`. -/
theorem hasDerivAt_heatOpApprox (hk : 1 ≤ k) (C : NormalFrameCover hdim o)
    {N : ℕ} (hN : 2 * k + 3 ≤ N) {t₀ : ℝ} (ht₀ : 0 < t₀)
    {α : RoughForm 𝓘(ℝ, E) M ℝ (2 * k)} (hα : IsSmoothForm 𝓘(ℝ, E) 0 α) (x : M) :
    HasDerivAt (fun t ↦ heatOpApprox C N t α x)
      (-roughMidLaplacian hk o (heatOpApprox C N t₀ α) x) t₀ := by
  let _ : IsFiniteMeasure (riemannianVolume 𝓘(ℝ, E) M) := isFiniteMeasure_riemannianVolume
  have hN0 : 2 * k ≤ N := by omega
  have hm2 : 2 + 4 ≤ 2 * (N - 2 * k) := by omega
  let μ := riemannianVolume 𝓘(ℝ, E) M
  let F : ℝ → M → TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ :=
    fun t y ↦ heatKernelApprox C N t x y (α y)
  let F' : ℝ → M → TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ :=
    fun t y ↦ -roughMidLaplacian hk o (fun z ↦ heatKernelApprox C N t z y (α y)) x
  let a : ℝ := t₀ / 2
  let b : ℝ := 3 * t₀ / 2
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hball_sub : Metric.ball t₀ (t₀ / 2) ⊆ Set.Icc a b := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    exact ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
  have hball_nhds : Metric.ball t₀ (t₀ / 2) ∈ 𝓝 t₀ :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith))
  obtain ⟨ix, hix⟩ := C.exists_mem_support x
  let Qx := C.patch ix
  have hx : x ∈ Qx.frameSet := Qx.baseSet_subset_frameSet (C.support_subset_baseSet ix hix)
  let back := (extToForm (Qx.frameBasisAt hx) (2 * k)).toContinuousLinearMap
  have hnorm_back : ∀ v : TangentSpace 𝓘(ℝ, E) x [⋀^Fin (2 * k)]→L[ℝ] ℝ,
      ‖v‖ ≤ ‖back‖ * formNorm (TangentSpace 𝓘(ℝ, E) x) (2 * k) v := fun v ↦ by
    rw [formNorm_eq_norm_formToExt Qx hx]
    have h1 : v = back (formToExt (Qx.frameBasisAt hx) (2 * k) v) :=
      (extToForm_formToExt (Qx.frameBasisAt hx) (2 * k) v).symm
    conv_lhs => rw [h1]
    exact ContinuousLinearMap.le_opNorm _ _
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_formNorm_of_isSmoothForm hα).continuousOn
  let Mα : ℝ := max M₀ 0
  have hα_le : ∀ y : M, formNorm (TangentSpace 𝓘(ℝ, E) y) (2 * k) (α y) ≤ Mα := fun y ↦ by
    have h1 := hM₀ y (Set.mem_univ y)
    rw [Real.norm_of_nonneg (formNorm_nonneg _ _)] at h1
    exact h1.trans (le_max_left _ _)
  let u₀ := Qx.chartToV x
  have hu₀ : u₀ ∈ Qx.frameCoord := Qx.chartToV_mem_frameCoord hx
  obtain ⟨M_lap, hMlap_nn, hMlap⟩ := exists_bound_formNorm_roughMidLaplacian_of_compact hk C Qx
    isCompact_singleton (Set.singleton_subset_iff.mpr hu₀)
  let V := EuclideanSpace ℝ (Fin (4 * k))
  let W := ExteriorSpace (4 * k)
  let c1 : ℝ := ‖curry1CLM V W‖
  let c2 : ℝ := ‖curry2CLM V W‖
  have hpair_bd : ∀ r : Fin C.numPatches, ∃ Br : ℝ, 0 ≤ Br ∧
      ∀ t ∈ Set.Icc a b, ∀ y ∈ tsupport (C.pou r), ∀ j ≤ 2,
        ‖iteratedFDeriv ℝ j (fun u' ↦ kernelInFrame Qx (C.patch r) (heatKernelApprox C N t) u' y)
          u₀‖ ≤ Br := fun r ↦ by
    let Pr := C.patch r
    obtain ⟨Br, hBr_nn, hBr⟩ := exists_bound_iteratedFDeriv_heatKernelApprox_on_Icc C hN0 hm2
      ha_pos hab Qx Pr isCompact_singleton (Set.singleton_subset_iff.mpr hu₀)
      (isCompact_tsupport_chartToV C r) (tsupport_chartToV_subset_frameCoord C r)
    refine ⟨Br, hBr_nn, fun t ht y hy j hj ↦ ?_⟩
    have hy_fr := Pr.baseSet_subset_frameSet (C.tsupport_subset_baseSet r hy)
    have h1 := hBr t ht u₀ rfl (Pr.chartToV y) ⟨y, hy, rfl⟩ j hj
    rwa [Pr.chartFromV_chartToV hy_fr] at h1
  choose Br hBr_nn hBr using hpair_bd
  let Bmax : ℝ := ∑ r : Fin C.numPatches, Br r
  let C_bound : ℝ := ‖back‖ * (M_lap * ((1 + c1 + c2) * (Bmax * Mα)))
  have hF'_le : ∀ t ∈ Metric.ball t₀ (t₀ / 2), ∀ y : M, ‖F' t y‖ ≤ C_bound := fun t ht y ↦ by
    have ht_Icc := hball_sub ht
    have ht_pos : 0 < t := ha_pos.trans_le ht_Icc.1
    obtain ⟨r, hr⟩ := C.exists_mem_support y
    let Pr := C.patch r
    have hy_fr : y ∈ Pr.frameSet := Pr.baseSet_subset_frameSet (C.support_subset_baseSet r hr)
    have hsm : IsSmoothForm 𝓘(ℝ, E) 2 (fun z ↦ heatKernelApprox C N t z y (α y)) := by
      exact_mod_cast isSmoothForm_heatKernelApprox_x C hN0 hm2 ht_pos y (α y)
    let ev := ContinuousLinearMap.apply ℝ W (formToExt (Pr.frameBasisAt hy_fr) (2 * k) (α y))
    have hev_le : ‖ev‖ ≤ Mα := by
      refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun L ↦ ?_
      have hfn : ‖formToExt (Pr.frameBasisAt hy_fr) (2 * k) (α y)‖ ≤ Mα := by
        rw [← formNorm_eq_norm_formToExt Pr hy_fr]; exact hα_le y
      calc ‖L (formToExt (Pr.frameBasisAt hy_fr) (2 * k) (α y))‖
          ≤ ‖L‖ * ‖formToExt (Pr.frameBasisAt hy_fr) (2 * k) (α y)‖ :=
            ContinuousLinearMap.le_opNorm L _
        _ ≤ ‖L‖ * Mα :=
            mul_le_mul_of_nonneg_left hfn (ContinuousLinearMap.opNorm_nonneg L)
        _ = Mα * ‖L‖ := mul_comm _ _
    have hcongr : (formToExtFrame Qx.frame (2 * k) (fun z ↦ heatKernelApprox C N t z y (α y)) ∘
        Qx.chartFromV) =ᶠ[𝓝 u₀]
        ev ∘ fun u' ↦ kernelInFrame Qx Pr (heatKernelApprox C N t) u' y := by
      filter_upwards [Qx.isOpen_frameCoord.mem_nhds hu₀] with u' hu'
      exact formToExtFrame_kernel_apply_eq Qx Pr (heatKernelApprox C N t) hu' hy_fr (α y)
    have hiter : ∀ j ≤ 2, ‖iteratedFDeriv ℝ j
        (formToExtFrame Qx.frame (2 * k) (fun z ↦ heatKernelApprox C N t z y (α y)) ∘
          Qx.chartFromV) u₀‖ ≤ Bmax * Mα := fun j hj ↦ by
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hcongr j).eq_of_nhds]
      have hcd : ContDiffAt ℝ (j : WithTop ℕ∞)
          (fun u' ↦ kernelInFrame Qx Pr (heatKernelApprox C N t) u' y) u₀ :=
        ((contDiffOn_kernelInFrame_heatKernelApprox_x C hN0 hm2 ht_pos Qx Pr hy_fr).contDiffAt
          (Qx.isOpen_frameCoord.mem_nhds hu₀)).of_le (by exact_mod_cast hj)
      rw [ev.iteratedFDeriv_comp_left hcd le_rfl]
      have hK_le : ‖iteratedFDeriv ℝ j
          (fun u' ↦ kernelInFrame Qx Pr (heatKernelApprox C N t) u' y) u₀‖ ≤ Bmax :=
        (hBr r t ht_Icc y (subset_tsupport _ hr) j hj).trans
          (Finset.single_le_sum (fun r' _ ↦ hBr_nn r') (Finset.mem_univ r))
      calc ‖ev.compContinuousMultilinearMap _‖
          ≤ ‖ev‖ * ‖iteratedFDeriv ℝ j
              (fun u' ↦ kernelInFrame Qx Pr (heatKernelApprox C N t) u' y) u₀‖ :=
            ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
        _ ≤ Mα * Bmax := mul_le_mul hev_le hK_le (norm_nonneg _) (le_max_right _ _)
        _ = Bmax * Mα := mul_comm _ _
    have h0 := hiter 0 (by omega)
    rw [norm_iteratedFDeriv_zero, Function.comp_apply, Qx.chartFromV_chartToV hx] at h0
    have h1 : ‖fderiv ℝ (formToExtFrame Qx.frame (2 * k)
        (fun z ↦ heatKernelApprox C N t z y (α y)) ∘ Qx.chartFromV) u₀‖ ≤
        c1 * (Bmax * Mα) := by
      rw [← curry1CLM_iteratedFDeriv]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (hiter 1 (by omega)) (ContinuousLinearMap.opNorm_nonneg _))
    have h2 : ‖fderiv ℝ (fderiv ℝ (formToExtFrame Qx.frame (2 * k)
        (fun z ↦ heatKernelApprox C N t z y (α y)) ∘ Qx.chartFromV)) u₀‖ ≤
        c2 * (Bmax * Mα) := by
      rw [← curry2CLM_iteratedFDeriv]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (hiter 2 le_rfl) (ContinuousLinearMap.opNorm_nonneg _))
    have hlap := hMlap u₀ rfl (fun z ↦ heatKernelApprox C N t z y (α y)) hsm
    rw [Qx.chartFromV_chartToV hx] at hlap
    dsimp only [F']
    rw [norm_neg]
    refine (hnorm_back _).trans (mul_le_mul_of_nonneg_left ?_ (ContinuousLinearMap.opNorm_nonneg _))
    refine hlap.trans (mul_le_mul_of_nonneg_left ?_ hMlap_nn)
    nlinarith
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μ := by
    filter_upwards [hball_nhds] with t ht
    exact (continuous_heatKernelApprox_apply C hN0 (by omega)
      (ha_pos.trans_le (hball_sub ht).1) hα x).aestronglyMeasurable
  have hF_int : Integrable (F t₀) μ :=
    integrable_heatKernelApprox_apply C hN0 (by omega) ht₀ hα x
  have hF'_meas : AEStronglyMeasurable (F' t₀) μ := by
    let hn : ℕ → ℝ := fun n ↦ (t₀ / 4) / ((n : ℝ) + 1)
    have hn_pos : ∀ n : ℕ, 0 < hn n := fun n ↦ by dsimp only [hn]; positivity
    have hn_tend : Tendsto hn atTop (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [hn, div_eq_mul_inv] using h0.const_mul (t₀ / 4)
    have hdiff_meas : ∀ n : ℕ,
        AEStronglyMeasurable (fun y ↦ (hn n)⁻¹ • (F (t₀ + hn n) y - F t₀ y)) μ := fun n ↦ by
      have ht_p : 0 < t₀ + hn n := by linarith [hn_pos n]
      exact (((continuous_heatKernelApprox_apply C hN0 (by omega) ht_p hα x).sub
        (continuous_heatKernelApprox_apply C hN0 (by omega) ht₀ hα x)).const_smul
          (hn n)⁻¹).aestronglyMeasurable
    refine aestronglyMeasurable_of_tendsto_ae atTop hdiff_meas (ae_of_all _ fun y ↦ ?_)
    have hderiv := (hasDerivAt_heatKernelApprox hk C hN ht₀ x y (α y)).tendsto_slope_zero_right
    have hn_within : Tendsto hn atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hn_tend, Eventually.of_forall hn_pos⟩
    have hc := hderiv.comp hn_within
    exact hc
  have hderiv_res := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := F') (bound := fun _ ↦ C_bound) (s := Metric.ball t₀ (t₀ / 2))
    hball_nhds hF_meas hF_int hF'_meas
    (ae_of_all _ fun y t ht ↦ hF'_le t ht y)
    (integrable_const C_bound)
    (ae_of_all _ fun y t ht ↦ hasDerivAt_heatKernelApprox hk C hN
      (ha_pos.trans_le (hball_sub ht).1) x y (α y))
  have hlap_eq : ∫ y, F' t₀ y ∂μ = -roughMidLaplacian hk o (heatOpApprox C N t₀ α) x := by
    dsimp only [F']
    rw [integral_neg, ← roughMidLaplacian_heatOpApprox hk C hN ht₀ hα x]
  rw [hlap_eq] at hderiv_res
  exact hderiv_res.2

end HeatOpPDE

end TauCeti

end
