/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticLef.SobolevEval
public import PaperLib.Geometry.IndexTheory.EllipticLef.EllipticResolvent
public import TauCeti.Analysis.Pseudodifferential.Sobolev
public import TauCeti.Analysis.Pseudodifferential.OffDiagonalKernel
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Semiclassical Bounds for Elliptic Resolvents and Rescaled Symbols

This module establishes the two analytic foundations for the semiclassical parametrix of
`R_ε^N = (I + ε^{2d} L)^{-N}`:

1. **Uniform Riesz vector bounds**:
   - `exists_norm_resolventPowLift_le`: `‖R_ε^N‖_{H^0 → H^{2d N}} ≤ C * ε^{-2d N}` for
     `0 < ε ≤ 1`.
   - `exists_norm_evRecover_resolventPowLift_le`: for `n < 4 d N`, the chart evaluation functionals
     satisfy `‖evRecover O hk i y ∘L R_ε^N‖ ≤ C * ε^{-n / 2}` (and likewise for their adjoints),
     uniformly in `y` and `0 < ε ≤ 1`.

2. **Frequency-rescaled symbols `Symbol.scaleFreq`**:
   - `Symbol.scaleFreq a hε` has coefficient `(x, ξ) ↦ a(x, ε • ξ)`, preserving smoothness,
     uniformity, compact spatial support, algebraic operations, and spatial/frequency derivatives.
   - `exists_norm_inclusion_quantizeSobolev_scaleFreq_le`: for `m ≤ 0` and compact spatial support,
     `‖Op(a_ε)‖_{H^0 → H^0} ≤ C` uniformly in ALL `ε > 0`.
   - `exists_norm_quantizeSobolev_scaleFreq_le`: for `m ≤ 0`, `0 < ε ≤ 1`,
     `‖Op(a_ε)‖_{H^0 → H^{-m}} ≤ C * ε ^ m`.
   - `quantizationKernel_scaleFreq_eq` and
     `exists_one_add_norm_div_pow_mul_norm_quantizationKernel_scaleFreq_le`: exact scaling and
     rapid off-diagonal decay `(1 + ‖x - y‖ / ε) ^ M * ‖K_{a_ε}(x, y)‖ ≤ C_M * ε ^ (-n)`.
   - `exists_norm_smulLeftCLM_quantizeSobolev_scaleFreq_smulLeftCLM_le`: for compactly supported
     `φ, ψ` with disjoint `tsupport`, `‖M_φ ∘ Op(a_ε) ∘ M_ψ‖_{H^0 → H^0} ≤ C * ε ^ K` for any `K`.
-/

open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology Real NNReal ENNReal
  FourierTransform SchwartzMap BesselPotentialSpace
open Bundle MeasureTheory Metric ContinuousLinearMap
open PaperLib

namespace TauCeti

open PaperLib.Geometry.IndexTheory

public section

noncomputable section

private theorem norm_adjoint_eq {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℂ] H₂) : ‖T.adjoint‖ = ‖T‖ :=
  ContinuousLinearMap.adjoint.norm_map T

/-! ### Part 1: Uniform Riesz vector bounds for `resolventPowLift` -/

section ResolventRieszBounds

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

omit [BoundarylessManifold I M] in
private theorem norm_globalInclusion_of_eq (O : OrthoFrame A F V) {k₁ k₂ : ℤ} (h : k₁ = k₂)
    (u : GlobalSobolev O k₂) :
    ‖globalInclusion O (le_of_eq h) u‖ = ‖u‖ := by
  apply le_antisymm (norm_globalInclusion_apply_le O (le_of_eq h) u)
  have hback := norm_globalInclusion_apply_le O (le_of_eq h.symm)
    (globalInclusion O (le_of_eq h) u)
  rw [globalInclusion_comp, globalInclusion_self] at hback
  exact hback

omit [BoundarylessManifold I M] in
/-- Evaluating `evRecover` at `u` agrees with `besselToC0` on `chartRecoverEta O i k u.1`. -/
theorem evRecover_apply_eq (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)) (u : GlobalSobolev O k) :
    evRecover O hk i y u = besselToC0 hk (chartRecoverEta O i k u.1) y := by
  have hclm : evRecover O hk i y =
      c0EvalCLM y ∘L besselToC0 hk ∘L chartRecoverEta O i k ∘L (GlobalSobolev O k).subtypeL := by
    refine globalSobolev_clm_ext O fun s ↦ ?_
    rw [evRecover_chartEmbedGlobal]
    simp only [comp_apply, c0EvalCLM_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      chartEmbedGlobal_coe, chartRecoverEta_chartEmbedSobolev, besselToC0_toBesselPotentialSpaceCLM]
  have hu := congrArg (fun T : GlobalSobolev O k →L[ℂ] _ ↦ T u) hclm
  simpa only [comp_apply, c0EvalCLM_apply, Submodule.coe_subtypeL, Submodule.coe_subtype] using hu

omit [BoundarylessManifold I M] in
/-- Explicit formula for `resolventStepOp O L ε k` on `GlobalSobolev O (2d + k)`. -/
theorem resolventStepOp_apply (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (ε : ℝ) (k : ℕ) (u : GlobalSobolev O (((d + d) + k : ℕ) : ℤ)) :
    resolventStepOp O L ε k u =
      globalInclusion O (Int.ofNat_le.mpr (Nat.le_add_left k (d + d))) u +
        ((ε ^ (2 * d) : ℝ) : ℂ) • laplacianOp O L k u := by
  have hclm : resolventStepOp O L ε k =
      globalInclusion O (Int.ofNat_le.mpr (Nat.le_add_left k (d + d))) +
        ((ε ^ (2 * d) : ℝ) : ℂ) • laplacianOp O L k := by
    refine globalSobolev_clm_ext O fun s ↦ ?_
    rw [resolventStepOp_chartEmbedGlobal, add_apply, smul_apply,
      globalInclusion_chartEmbedGlobal, laplacianOp_chartEmbedGlobal, map_add, map_smul]
  exact congrArg (fun T : GlobalSobolev O (((d + d) + k : ℕ) : ℤ) →L[ℂ] _ ↦ T u) hclm

/-- `R_ε^{N + 1} = R_ε^N ∘ R_ε` on `GlobalSobolev O 0`. -/
theorem resolventPowOp_comm_resolventOp (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N : ℕ) (v : GlobalSobolev O 0) :
    resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε (N + 1) v =
      resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N
        (resolventOp O L hL_pos hL_symm hL_nonneg hε v) := by
  induction N with
  | zero =>
    rw [resolventPowOp_succ, resolventPowOp_zero, comp_apply, id_apply, id_apply]
  | succ N ih =>
    rw [resolventPowOp_succ, comp_apply, ih, resolventPowOp_succ, comp_apply]

/-- Embedding `R_ε^{N + 1}` from `H^{2d(N+1)}` into `H^{2d N}` equals `R_ε^N ∘ R_ε`. -/
theorem globalInclusion_resolventPowLift_succ (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N : ℕ) (v : GlobalSobolev O 0) :
    globalInclusion O (Int.ofNat_le.mpr (Nat.mul_le_mul_left (d + d) (Nat.le_succ N)))
        (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε (N + 1) v) =
      resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N
        (resolventOp O L hL_pos hL_symm hL_nonneg hε v) := by
  apply globalInclusion_injective O (Int.natCast_nonneg ((d + d) * N))
  rw [globalInclusion_comp]
  change (globalInclusion O (Int.natCast_nonneg ((d + d) * (N + 1))) ∘L
      resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε (N + 1)) v =
    (globalInclusion O (Int.natCast_nonneg ((d + d) * N)) ∘L
      resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N)
      (resolventOp O L hL_pos hL_symm hL_nonneg hε v)
  rw [← resolventPowOp_eq, ← resolventPowOp_eq]
  exact resolventPowOp_comm_resolventOp O L hL_pos hL_symm hL_nonneg hd hε N v

/-- **Uniform Sobolev bound for iterated resolvent lifts**: for each `N : ℕ`, there is `C > 0`
such that `‖R_ε^N v‖_{H^{2d N}} ≤ C * (ε ^ ((d + d) * N))⁻¹ * ‖v‖_{H^0}` for all `0 < ε ≤ 1`. -/
theorem exists_norm_resolventPowLift_le (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 → ∀ v : GlobalSobolev O 0,
      ‖resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v‖ ≤
        C * (ε ^ ((d + d) * N))⁻¹ * ‖v‖ := by
  induction N with
  | zero =>
    refine ⟨1, zero_lt_one, fun {ε} hε _ v ↦ ?_⟩
    rw [resolventPowLift_zero, id_apply]
    simp
  | succ N ih =>
    obtain ⟨CN, hCN_pos, hCN⟩ := ih
    obtain ⟨Cap, hCap_nonneg, hCap⟩ := lef_apriori_est O L hL_pos
      (Int.ofNat_le.mpr (Nat.le_add_left ((d + d) * N) (d + d)))
    refine ⟨max 1 (Cap * (3 * CN)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun {ε} hε hε1 v ↦ ?_⟩
    let k : ℕ := (d + d) * N
    let w : GlobalSobolev O (((d + d) + k : ℕ) : ℤ) :=
      (resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε k).symm
        (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v)
    have hlift_eq : resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε (N + 1) v =
        globalInclusion O (Int.ofNat_le.mpr (Nat.le_of_eq (by ring))) w := by
      rw [resolventPowLift_succ]
      rfl
    have hnorm_lift : ‖resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε (N + 1) v‖ = ‖w‖ := by
      rw [hlift_eq]
      exact norm_globalInclusion_of_eq O (by push_cast [k]; ring) w
    have hinc_w :
        globalInclusion O (Int.ofNat_le.mpr (Nat.le_add_left k (d + d))) w =
          resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N
            (resolventOp O L hL_pos hL_symm hL_nonneg hε v) := by
      have h1 := globalInclusion_resolventPowLift_succ O L hL_pos hL_symm hL_nonneg hd hε N v
      rw [hlift_eq, globalInclusion_comp] at h1
      exact h1
    have hnorm_inc_w :
        ‖globalInclusion O (Int.ofNat_le.mpr (Nat.le_add_left k (d + d))) w‖ ≤
          CN * (ε ^ k)⁻¹ * ‖v‖ := by
      rw [hinc_w]
      calc ‖resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N
              (resolventOp O L hL_pos hL_symm hL_nonneg hε v)‖
          ≤ CN * (ε ^ k)⁻¹ * ‖resolventOp O L hL_pos hL_symm hL_nonneg hε v‖ :=
            hCN hε hε1 _
        _ ≤ CN * (ε ^ k)⁻¹ * ‖v‖ := by
            gcongr
            exact norm_resolventOp_apply_le O L hL_pos hL_symm hL_nonneg hε v
    have hstep :
        globalInclusion O (Int.ofNat_le.mpr (Nat.le_add_left k (d + d))) w +
          ((ε ^ (2 * d) : ℝ) : ℂ) • laplacianOp O L k w =
        resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v := by
      rw [← resolventStepOp_apply, ← resolventStepEquiv_apply O L hL_pos hL_symm hL_nonneg hd hε]
      exact (resolventStepEquiv O L hL_pos hL_symm hL_nonneg hd hε k).apply_symm_apply _
    have hsmul_lap :
        ((ε ^ (2 * d) : ℝ) : ℂ) • laplacianOp O L k w =
          resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v -
            globalInclusion O (Int.ofNat_le.mpr (Nat.le_add_left k (d + d))) w :=
      eq_sub_of_add_eq' hstep
    have hε2d_pos : 0 < ε ^ (2 * d) := pow_pos hε (2 * d)
    have hpow_eq : ε ^ (2 * d) * ε ^ k = ε ^ ((d + d) * (N + 1)) := by
      rw [← pow_add]
      congr 1
      dsimp only [k]
      ring
    have hnorm_lap : ‖laplacianOp O L k w‖ ≤ (2 * CN) * (ε ^ ((d + d) * (N + 1)))⁻¹ * ‖v‖ := by
      have h1 : ε ^ (2 * d) * ‖laplacianOp O L k w‖ ≤ (2 * CN) * (ε ^ k)⁻¹ * ‖v‖ := by
        have hnorm_smul : ε ^ (2 * d) * ‖laplacianOp O L k w‖ =
            ‖((ε ^ (2 * d) : ℝ) : ℂ) • laplacianOp O L k w‖ := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε2d_pos.le]
        rw [hnorm_smul, hsmul_lap]
        calc ‖resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v -
                globalInclusion O (Int.ofNat_le.mpr (Nat.le_add_left k (d + d))) w‖
            ≤ ‖resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v‖ +
                ‖globalInclusion O (Int.ofNat_le.mpr (Nat.le_add_left k (d + d))) w‖ :=
              norm_sub_le _ _
          _ ≤ CN * (ε ^ k)⁻¹ * ‖v‖ + CN * (ε ^ k)⁻¹ * ‖v‖ := add_le_add (hCN hε hε1 v) hnorm_inc_w
          _ = (2 * CN) * (ε ^ k)⁻¹ * ‖v‖ := by ring
      have h2 := (le_div_iff₀' hε2d_pos).mpr h1
      refine h2.trans_eq ?_
      rw [← hpow_eq, mul_inv]
      ring
    have hnorm_diff :
        ‖lefDiffOpSob O O L (((d + d) + k : ℕ) : ℤ) w‖ = ‖laplacianOp O L k w‖ := by
      rw [laplacianOp_eq O L k, comp_apply]
      exact (norm_globalInclusion_of_eq O (by push_cast; ring) _).symm
    have hinv_mono : (ε ^ k)⁻¹ ≤ (ε ^ ((d + d) * (N + 1)))⁻¹ := by
      refine inv_anti₀ (pow_pos hε _) ?_
      exact pow_le_pow_of_le_one hε.le hε1 (Nat.mul_le_mul_left (d + d) (Nat.le_succ N))
    rw [hnorm_lift]
    calc ‖w‖
        ≤ Cap * (‖lefDiffOpSob O O L (((d + d) + k : ℕ) : ℤ) w‖ +
            ‖globalInclusion O (Int.ofNat_le.mpr (Nat.le_add_left k (d + d))) w‖) := hCap w
      _ ≤ Cap * ((2 * CN) * (ε ^ ((d + d) * (N + 1)))⁻¹ * ‖v‖ +
            CN * (ε ^ ((d + d) * (N + 1)))⁻¹ * ‖v‖) := by
          gcongr
          · rw [hnorm_diff]; exact hnorm_lap
          · exact hnorm_inc_w.trans (by gcongr)
      _ = (Cap * (3 * CN)) * (ε ^ ((d + d) * (N + 1)))⁻¹ * ‖v‖ := by ring
      _ ≤ max 1 (Cap * (3 * CN)) * (ε ^ ((d + d) * (N + 1)))⁻¹ * ‖v‖ := by
          gcongr
          exact le_max_right _ _

private theorem norm_besselInclusion_chartRecoverEta_resolventPowLift_le
    (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (N : ℕ) (i : Fin A.m)
    (h0s : (0 : ℝ) ≤ ((((d + d) * N : ℕ) : ℤ) : ℝ)) (v : GlobalSobolev O 0) :
    ‖BesselPotentialSpace.inclusion h0s
        (chartRecoverEta O i (((d + d) * N : ℕ) : ℤ)
          (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v).1)‖ ≤
      (∑ j : Fin A.m, ‖chartRecoverEta O j 0‖) * ‖v‖ := by
  let s : ℤ := (((d + d) * N : ℕ) : ℤ)
  let n : ℕ := Module.finrank ℝ E
  have hcomp := congrArg
    (fun T : ChartSobolev n (Module.finrank ℝ F) A.m s →L[ℂ] _ ↦
      T (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v).1)
    (inclusion_comp_chartRecoverEta O i (Int.natCast_nonneg ((d + d) * N)))
  simp only [comp_apply] at hcomp
  have hnorm_eq :
      ‖BesselPotentialSpace.inclusion h0s
          (chartRecoverEta O i s
            (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v).1)‖ =
        ‖BesselPotentialSpace.inclusion
          (Int.cast_le.mpr (Int.natCast_nonneg ((d + d) * N)))
          (chartRecoverEta O i s
            (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v).1)‖ := by
    have h1 :
        BesselPotentialSpace.inclusion h0s
            (chartRecoverEta O i s
              (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v).1) =
          BesselPotentialSpace.inclusion (by simp : (0 : ℝ) ≤ ((0 : ℤ) : ℝ))
            (BesselPotentialSpace.inclusion
              (Int.cast_le.mpr (Int.natCast_nonneg ((d + d) * N)))
              (chartRecoverEta O i s
                (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v).1)) := by
      rw [BesselPotentialSpace.inclusion_inclusion]
    rw [h1]
    apply le_antisymm (BesselPotentialSpace.norm_inclusion_apply_le _ _)
    have hback := BesselPotentialSpace.norm_inclusion_apply_le
      (by simp : ((0 : ℤ) : ℝ) ≤ (0 : ℝ))
      (BesselPotentialSpace.inclusion (by simp : (0 : ℝ) ≤ ((0 : ℤ) : ℝ))
        (BesselPotentialSpace.inclusion
          (Int.cast_le.mpr (Int.natCast_nonneg ((d + d) * N)))
          (chartRecoverEta O i s
            (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v).1)))
    rw [BesselPotentialSpace.inclusion_inclusion, BesselPotentialSpace.inclusion_self] at hback
    exact hback
  rw [hnorm_eq, hcomp]
  have hval :
      chartInclusion n (Module.finrank ℝ F) A.m (Int.natCast_nonneg ((d + d) * N))
          (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v).1 =
        (resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N v).1 := by
    rw [← globalInclusion_coe]
    exact congrArg Subtype.val (by
      change (globalInclusion O (Int.natCast_nonneg ((d + d) * N)) ∘L
        resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N) v = _
      rw [← resolventPowOp_eq])
  rw [hval]
  calc ‖chartRecoverEta O i 0
          (resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N v).1‖
      ≤ ‖chartRecoverEta O i 0‖ *
          ‖resolventPowOp O L hL_pos hL_symm hL_nonneg hd hε N v‖ :=
        (chartRecoverEta O i 0).le_opNorm _
    _ ≤ (∑ j : Fin A.m, ‖chartRecoverEta O j 0‖) * ‖v‖ := by
        gcongr
        · exact Finset.single_le_sum (f := fun j ↦ ‖chartRecoverEta O j 0‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
        · exact norm_resolventPowOp_apply_le O L hL_pos hL_symm hL_nonneg hd hε N v

private theorem exists_norm_evRecover_resolventPowLift_op_le (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {N : ℕ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N : ℕ) : ℤ) : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E))
      {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ‖evRecover O hk i y ∘L resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N‖ ≤
        C * ε ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  let n : ℕ := Module.finrank ℝ E
  let s : ℤ := (((d + d) * N : ℕ) : ℤ)
  obtain ⟨Csob, hCsob_pos, hCsob⟩ := besselToC0_rescaled_norm_le
    (E := CoordinateSpace n) (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) hk
  obtain ⟨Clift, hClift_pos, hClift⟩ :=
    exists_norm_resolventPowLift_le O L hL_pos hL_symm hL_nonneg hd N
  let M0 : ℝ := ∑ i : Fin A.m, ‖chartRecoverEta O i 0‖
  let Ms : ℝ := ∑ i : Fin A.m, ‖chartRecoverEta O i s‖
  let C : ℝ := Csob * (M0 + Ms * Clift + 1)
  have hC_pos : 0 < C := by
    have hM0 : 0 ≤ M0 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hMs : 0 ≤ Ms := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  refine ⟨C, hC_pos, fun i y {ε} hε hε1 ↦ ?_⟩
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [comp_apply, evRecover_apply_eq]
  have h1 := hCsob ε hε hε1
    (chartRecoverEta O i s (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v).1) y
  have hfin : Module.finrank ℝ (CoordinateSpace n) = n := finrank_euclideanSpace_fin
  simp only [hfin] at h1
  have h0_bound :
      ‖BesselPotentialSpace.inclusion
          (by linarith [Nat.cast_nonneg (α := ℝ) n] : (0 : ℝ) ≤ (s : ℝ))
          (chartRecoverEta O i s
            (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v).1)‖ ≤
        M0 * ‖v‖ :=
    norm_besselInclusion_chartRecoverEta_resolventPowLift_le O L hL_pos hL_symm hL_nonneg
      hd hε N i _ v
  have hs_bound :
      ‖chartRecoverEta O i s (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v).1‖ ≤
        (Ms * Clift) * (ε ^ ((d + d) * N))⁻¹ * ‖v‖ := by
    calc ‖chartRecoverEta O i s
            (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v).1‖
        ≤ ‖chartRecoverEta O i s‖ *
            ‖resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v‖ :=
          (chartRecoverEta O i s).le_opNorm _
      _ ≤ Ms * (Clift * (ε ^ ((d + d) * N))⁻¹ * ‖v‖) := by
          gcongr
          · exact Finset.single_le_sum (f := fun j ↦ ‖chartRecoverEta O j s‖)
              (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
          · exact hClift hε hε1 v
      _ = (Ms * Clift) * (ε ^ ((d + d) * N))⁻¹ * ‖v‖ := by ring
  have hexp :
      ε ^ ((s : ℝ) - (n : ℝ) / 2) * (ε ^ ((d + d) * N))⁻¹ = ε ^ (-(n : ℝ) / 2) := by
    have hs_eq : (s : ℝ) = (((d + d) * N : ℕ) : ℝ) := by simp [s]
    rw [hs_eq, show (((d + d) * N : ℕ) : ℝ) - (n : ℝ) / 2 =
        (((d + d) * N : ℕ) : ℝ) + -(n : ℝ) / 2 by ring,
      Real.rpow_add hε, Real.rpow_natCast, mul_right_comm,
      mul_inv_cancel₀ (pow_ne_zero _ hε.ne'), one_mul]
  calc ‖besselToC0 hk (chartRecoverEta O i s
          (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N v).1) y‖
      ≤ Csob * (ε ^ (-(n : ℝ) / 2) * (M0 * ‖v‖) +
          ε ^ ((s : ℝ) - (n : ℝ) / 2) * ((Ms * Clift) * (ε ^ ((d + d) * N))⁻¹ * ‖v‖)) := by
        refine h1.trans ?_
        gcongr
    _ = Csob * (M0 + Ms * Clift) * ε ^ (-(n : ℝ) / 2) * ‖v‖ := by
        have hterm :
            ε ^ ((s : ℝ) - (n : ℝ) / 2) * ((Ms * Clift) * (ε ^ ((d + d) * N))⁻¹ * ‖v‖) =
              ε ^ (-(n : ℝ) / 2) * ((Ms * Clift) * ‖v‖) := by
          calc ε ^ ((s : ℝ) - (n : ℝ) / 2) * ((Ms * Clift) * (ε ^ ((d + d) * N))⁻¹ * ‖v‖)
              = (ε ^ ((s : ℝ) - (n : ℝ) / 2) * (ε ^ ((d + d) * N))⁻¹) * ((Ms * Clift) * ‖v‖) :=
                by ring
            _ = ε ^ (-(n : ℝ) / 2) * ((Ms * Clift) * ‖v‖) := by rw [hexp]
        rw [hterm]
        ring
    _ ≤ C * ε ^ (-(n : ℝ) / 2) * ‖v‖ := by
        have hle : Csob * (M0 + Ms * Clift) ≤ C :=
          mul_le_mul_of_nonneg_left (by linarith) hCsob_pos.le
        gcongr

/-- **Uniform Riesz vector bound**: for `n < 4 d N`, there is `C > 0` such that for every chart
`i`, point `y`, and `0 < ε ≤ 1`, `‖evRecover O hk i y ∘L R_ε^N‖ ≤ C * ε ^ (-n / 2)` and the same
bound holds for its Hilbert-space adjoint. -/
theorem exists_norm_evRecover_resolventPowLift_le (O : OrthoFrame A F V) {d : ℕ}
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (hd : 0 < d) {N : ℕ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * N : ℕ) : ℤ) : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (i : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E))
      {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ‖evRecover O hk i y ∘L resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N‖ ≤
        C * ε ^ (-(Module.finrank ℝ E : ℝ) / 2) ∧
      ‖(evRecover O hk i y ∘L resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N).adjoint‖ ≤
        C * ε ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_norm_evRecover_resolventPowLift_op_le O L hL_pos hL_symm hL_nonneg hd hk
  refine ⟨C, hC_pos, fun i y {ε} hε hε1 ↦ ?_⟩
  have hop := hC i y hε hε1
  have hadj :
      ‖(evRecover O hk i y ∘L resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N).adjoint‖ =
        ‖evRecover O hk i y ∘L resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε N‖ :=
    norm_adjoint_eq (H₁ := GlobalSobolev O 0)
      (H₂ := EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) _
  exact ⟨hop, hadj.trans_le hop⟩

end ResolventRieszBounds

/-! ### Part 2: Frequency-rescaled symbols `Symbol.scaleFreq` and semiclassical bounds -/

section ScaleFreq

variable {n : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Iterated coordinate derivatives of a dilated function `η ↦ f (ε • η)`. -/
theorem coordinateDeriv_comp_smul {f : CoordinateSpace n → A} (hf : ContDiff ℝ ∞ f)
    (ε : ℝ) (β : List (Fin n)) (ξ : CoordinateSpace n) :
    coordinateDeriv β (fun η ↦ f (ε • η)) ξ = (ε ^ β.length) • coordinateDeriv β f (ε • ξ) := by
  induction β generalizing ξ with
  | nil =>
    simp [coordinateDeriv_nil]
  | cons j js ih =>
    have hfun : coordinateDeriv js (fun η ↦ f (ε • η)) =
        ε ^ js.length • fun η ↦ coordinateDeriv js f (ε • η) :=
      funext ih
    rw [coordinateDeriv_cons, hfun]
    have hg : ContDiff ℝ ∞ (coordinateDeriv js f) := hf.coordinateDeriv js
    have hd1 : HasFDerivAt (fun η : CoordinateSpace n ↦ coordinateDeriv js f (ε • η))
        ((fderiv ℝ (coordinateDeriv js f) (ε • ξ)).comp
          (ε • ContinuousLinearMap.id ℝ (CoordinateSpace n))) ξ :=
      ((hg.differentiable (by simp) (ε • ξ)).hasFDerivAt).comp ξ
        ((hasFDerivAt_id ξ).const_smul ε)
    have hd2 := hd1.const_smul (ε ^ js.length)
    rw [hd2.fderiv]
    simp only [smul_apply, comp_apply, id_apply, map_smul, smul_smul, List.length_cons, pow_succ]
    rw [← coordinateDeriv_cons]

/-- Mixed derivatives of a frequency-rescaled map `(x, ξ) ↦ a (x, ε • ξ)`. -/
theorem mixedDeriv_comp_scaleFreq {a : CoordinateSpace n × CoordinateSpace n → A}
    (ha : ContDiff ℝ ∞ a) (ε : ℝ) (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (fun p ↦ a (p.1, ε • p.2)) x ξ =
      (ε ^ β.length) • mixedDeriv α β a x (ε • ξ) := by
  rw [mixedDeriv_def, mixedDeriv_def]
  have hfun : (fun y ↦ coordinateDeriv β (fun η ↦ a (y, ε • η)) ξ) =
      fun y ↦ (ε ^ β.length) • coordinateDeriv β (fun η ↦ a (y, η)) (ε • ξ) := by
    funext y
    exact coordinateDeriv_comp_smul (ha.comp (contDiff_prodMk_right y)) ε β ξ
  rw [hfun]
  exact congrFun (coordinateDeriv_const_smul α
    (fun y ↦ coordinateDeriv β (fun η ↦ a (y, η)) (ε • ξ)) (ε ^ β.length)) x

/-- Weight comparison for dilated frequencies: for `t ≤ 0` and `0 < ε ≤ 1`,
`⟨ε ξ⟩ ^ t ≤ ε ^ t ⟨ξ⟩ ^ t`. -/
theorem rpow_weight_smul_le_of_nonpos {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ht : t ≤ 0)
    (ξ : CoordinateSpace n) :
    (1 + ‖ε • ξ‖ ^ 2) ^ (t / 2) ≤ ε ^ t * (1 + ‖ξ‖ ^ 2) ^ (t / 2) := by
  have hε2 : ε ^ 2 ≤ 1 := by nlinarith
  have hge : ε ^ 2 * (1 + ‖ξ‖ ^ 2) ≤ 1 + ‖ε • ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hε.le, mul_pow]
    nlinarith [sq_nonneg ‖ξ‖]
  have hr : (1 + ‖ε • ξ‖ ^ 2) ^ (t / 2) ≤ (ε ^ 2 * (1 + ‖ξ‖ ^ 2)) ^ (t / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
  refine hr.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ε 2,
    ← Real.rpow_mul hε.le]
  congr 2
  ring

/-- Weight comparison for dilated frequencies for any `ε > 0` and any real order `t`. -/
theorem rpow_weight_smul_le_general {ε : ℝ} (hε : 0 < ε) (t : ℝ) (ξ : CoordinateSpace n) :
    (1 + ‖ε • ξ‖ ^ 2) ^ (t / 2) ≤
      (if 0 ≤ t then (max 1 (ε ^ 2)) ^ (t / 2) else (min 1 (ε ^ 2)) ^ (t / 2)) *
        (1 + ‖ξ‖ ^ 2) ^ (t / 2) := by
  have hnorm : ‖ε • ξ‖ ^ 2 = ε ^ 2 * ‖ξ‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hε.le, mul_pow]
  split_ifs with ht
  · have hle : 1 + ‖ε • ξ‖ ^ 2 ≤ max 1 (ε ^ 2) * (1 + ‖ξ‖ ^ 2) := by
      rw [hnorm]
      have h1 : (1 : ℝ) ≤ max 1 (ε ^ 2) := le_max_left _ _
      have h2 : ε ^ 2 ≤ max 1 (ε ^ 2) := le_max_right _ _
      nlinarith [sq_nonneg ‖ξ‖]
    calc (1 + ‖ε • ξ‖ ^ 2) ^ (t / 2)
        ≤ (max 1 (ε ^ 2) * (1 + ‖ξ‖ ^ 2)) ^ (t / 2) :=
          Real.rpow_le_rpow (by positivity) hle (by linarith)
      _ = (max 1 (ε ^ 2)) ^ (t / 2) * (1 + ‖ξ‖ ^ 2) ^ (t / 2) :=
          Real.mul_rpow (by positivity) (by positivity)
  · have hge : min 1 (ε ^ 2) * (1 + ‖ξ‖ ^ 2) ≤ 1 + ‖ε • ξ‖ ^ 2 := by
      rw [hnorm]
      have h1 : min 1 (ε ^ 2) ≤ 1 := min_le_left _ _
      have h2 : min 1 (ε ^ 2) ≤ ε ^ 2 := min_le_right _ _
      nlinarith [sq_nonneg ‖ξ‖]
    have hmin_pos : 0 < min 1 (ε ^ 2) := lt_min zero_lt_one (pow_pos hε 2)
    calc (1 + ‖ε • ξ‖ ^ 2) ^ (t / 2)
        ≤ (min 1 (ε ^ 2) * (1 + ‖ξ‖ ^ 2)) ^ (t / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hge (by linarith)
      _ = (min 1 (ε ^ 2)) ^ (t / 2) * (1 + ‖ξ‖ ^ 2) ^ (t / 2) :=
          Real.mul_rpow hmin_pos.le (by positivity)

namespace Symbol

variable {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup U] [NormedSpace ℂ U]
  {m m' : ℝ}

/-- Semiclassical frequency rescaling `(x, ξ) ↦ a(x, ε • ξ)` of a symbol `a ∈ S^m_{1,0}`. -/
def scaleFreq (a : Symbol n V W m) {ε : ℝ} (hε : 0 < ε) : Symbol n V W m where
  coefficient p := a.coefficient (p.1, ε • p.2)
  contDiff_coefficient :=
    a.contDiff_coefficient.comp (contDiff_fst.prodMk (contDiff_snd.const_smul ε))
  exists_bound K hK α β := by
    obtain ⟨C, hC, hCK⟩ := a.exists_bound K hK α β
    let t : ℝ := m - β.length
    let M : ℝ := if 0 ≤ t then (max 1 (ε ^ 2)) ^ (t / 2) else (min 1 (ε ^ 2)) ^ (t / 2)
    have hM_nonneg : 0 ≤ M := by
      dsimp only [M]
      split_ifs <;> positivity
    refine ⟨ε ^ β.length * C * M, by positivity, fun x hx ξ ↦ ?_⟩
    rw [mixedDeriv_comp_scaleFreq a.contDiff_coefficient ε α β x ξ,
      norm_smul, Real.norm_of_nonneg (pow_nonneg hε.le _)]
    calc ε ^ β.length * ‖mixedDeriv α β a.coefficient x (ε • ξ)‖
        ≤ ε ^ β.length * (C * (1 + ‖ε • ξ‖ ^ 2) ^ (t / 2)) := by
          gcongr
          exact hCK x hx (ε • ξ)
      _ ≤ ε ^ β.length * (C * (M * (1 + ‖ξ‖ ^ 2) ^ (t / 2))) := by
          gcongr
          exact rpow_weight_smul_le_general hε t ξ
      _ = ε ^ β.length * C * M * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by ring

@[simp]
theorem coefficient_scaleFreq (a : Symbol n V W m) {ε : ℝ} (hε : 0 < ε)
    (x ξ : CoordinateSpace n) :
    (a.scaleFreq hε).coefficient (x, ξ) = a.coefficient (x, ε • ξ) := by
  dsimp only [scaleFreq]

theorem mixedDeriv_scaleFreq (a : Symbol n V W m) {ε : ℝ} (hε : 0 < ε)
    (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (a.scaleFreq hε).coefficient x ξ =
      (ε ^ β.length) • mixedDeriv α β a.coefficient x (ε • ξ) := by
  have hcoef : (a.scaleFreq hε).coefficient = fun p ↦ a.coefficient (p.1, ε • p.2) :=
    funext fun ⟨x', ξ'⟩ ↦ coefficient_scaleFreq a hε x' ξ'
  rw [hcoef]
  exact mixedDeriv_comp_scaleFreq a.contDiff_coefficient ε α β x ξ

theorem IsUniform.scaleFreq {a : Symbol n V W m} (ha : a.IsUniform) {ε : ℝ} (hε : 0 < ε) :
    (a.scaleFreq hε).IsUniform := by
  rw [isUniform_iff] at ha ⊢
  intro α β
  obtain ⟨C, hC, hCa⟩ := ha α β
  let t : ℝ := m - β.length
  let M : ℝ := if 0 ≤ t then (max 1 (ε ^ 2)) ^ (t / 2) else (min 1 (ε ^ 2)) ^ (t / 2)
  have hM_nonneg : 0 ≤ M := by
    dsimp only [M]
    split_ifs <;> positivity
  refine ⟨ε ^ β.length * C * M, by positivity, fun x ξ ↦ ?_⟩
  rw [mixedDeriv_scaleFreq, norm_smul, Real.norm_of_nonneg (pow_nonneg hε.le _)]
  calc ε ^ β.length * ‖mixedDeriv α β a.coefficient x (ε • ξ)‖
      ≤ ε ^ β.length * (C * (1 + ‖ε • ξ‖ ^ 2) ^ (t / 2)) := by
        gcongr
        exact hCa x (ε • ξ)
    _ ≤ ε ^ β.length * (C * (M * (1 + ‖ξ‖ ^ 2) ^ (t / 2))) := by
        gcongr
        exact rpow_weight_smul_le_general hε t ξ
    _ = ε ^ β.length * C * M * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by ring

theorem HasCompactSpatialSupport.scaleFreq {a : Symbol n V W m}
    (ha : a.HasCompactSpatialSupport) {ε : ℝ} (hε : 0 < ε) :
    (a.scaleFreq hε).HasCompactSpatialSupport := by
  rw [hasCompactSpatialSupport_iff] at ha ⊢
  obtain ⟨K, hK, hKa⟩ := ha
  exact ⟨K, hK, fun x hx ξ ↦ by rw [coefficient_scaleFreq, hKa x hx (ε • ξ)]⟩

@[simp]
theorem scaleFreq_add (a b : Symbol n V W m) {ε : ℝ} (hε : 0 < ε) :
    (a + b).scaleFreq hε = a.scaleFreq hε + b.scaleFreq hε := by
  apply Symbol.ext
  funext ⟨x, ξ⟩
  simp only [coefficient_scaleFreq, coefficient_add, Pi.add_apply]

@[simp]
theorem scaleFreq_smul (c : ℂ) (a : Symbol n V W m) {ε : ℝ} (hε : 0 < ε) :
    (c • a).scaleFreq hε = c • a.scaleFreq hε := by
  apply Symbol.ext
  funext ⟨x, ξ⟩
  simp only [coefficient_scaleFreq, coefficient_smul, Pi.smul_apply]

@[simp]
theorem scaleFreq_zero {ε : ℝ} (hε : 0 < ε) :
    (0 : Symbol n V W m).scaleFreq hε = 0 := by
  apply Symbol.ext
  funext ⟨x, ξ⟩
  simp only [coefficient_scaleFreq, coefficient_zero, Pi.zero_apply]

@[simp]
theorem scaleFreq_neg (a : Symbol n V W m) {ε : ℝ} (hε : 0 < ε) :
    (-a).scaleFreq hε = -(a.scaleFreq hε) := by
  apply Symbol.ext
  funext ⟨x, ξ⟩
  simp only [coefficient_scaleFreq, coefficient_neg, Pi.neg_apply]

@[simp]
theorem scaleFreq_sub (a b : Symbol n V W m) {ε : ℝ} (hε : 0 < ε) :
    (a - b).scaleFreq hε = a.scaleFreq hε - b.scaleFreq hε := by
  apply Symbol.ext
  funext ⟨x, ξ⟩
  simp only [coefficient_scaleFreq, coefficient_sub, Pi.sub_apply]

@[simp]
theorem scaleFreq_comp (b : Symbol n W U m') (a : Symbol n V W m) {ε : ℝ} (hε : 0 < ε) :
    (b.comp a).scaleFreq hε = (b.scaleFreq hε).comp (a.scaleFreq hε) := by
  apply Symbol.ext
  funext ⟨x, ξ⟩
  simp only [coefficient_scaleFreq, coefficient_comp]

@[simp]
theorem scaleFreq_inclusion (h : m ≤ m') (a : Symbol n V W m) {ε : ℝ} (hε : 0 < ε) :
    (inclusion h a).scaleFreq hε = inclusion h (a.scaleFreq hε) := by
  apply Symbol.ext
  funext ⟨x, ξ⟩
  simp only [coefficient_scaleFreq, coefficient_inclusion]

@[simp]
theorem scaleFreq_const (T : V →L[ℂ] W) {ε : ℝ} (hε : 0 < ε) :
    (const (n := n) T).scaleFreq hε = const T := by
  apply Symbol.ext
  funext ⟨x, ξ⟩
  simp only [coefficient_scaleFreq, coefficient_const]

@[simp]
theorem scaleFreq_ofSpatial (f : CoordinateSpace n → V →L[ℂ] W) (hf : ContDiff ℝ ∞ f)
    {ε : ℝ} (hε : 0 < ε) :
    (ofSpatial f hf).scaleFreq hε = ofSpatial f hf := by
  apply Symbol.ext
  funext ⟨x, ξ⟩
  simp only [coefficient_scaleFreq, coefficient_ofSpatial]

theorem spatialDeriv_scaleFreq (j : Fin n) (a : Symbol n V W m) {ε : ℝ} (hε : 0 < ε) :
    spatialDeriv j (a.scaleFreq hε) = (spatialDeriv j a).scaleFreq hε := by
  apply Symbol.ext
  funext ⟨x, ξ⟩
  simp only [coefficient_spatialDeriv, coefficient_scaleFreq]

theorem frequencyDeriv_scaleFreq (j : Fin n) (a : Symbol n V W m) {ε : ℝ} (hε : 0 < ε) :
    frequencyDeriv j (a.scaleFreq hε) = (ε : ℂ) • (frequencyDeriv j a).scaleFreq hε := by
  apply Symbol.ext
  funext ⟨x, ξ⟩
  simp only [coefficient_frequencyDeriv, coefficient_smul, coefficient_scaleFreq, Pi.smul_apply]
  have hslice : ContDiff ℝ ∞ (fun η : CoordinateSpace n ↦ a.coefficient (x, η)) :=
    a.contDiff_coefficient.comp (contDiff_prodMk_right x)
  have h := coordinateDeriv_comp_smul hslice ε [j] ξ
  simpa only [List.length_singleton, pow_one, Complex.coe_smul] using h

theorem frequencyLaplacian_scaleFreq (a : Symbol n V W m) {ε : ℝ} (hε : 0 < ε) :
    frequencyLaplacian (a.scaleFreq hε) =
      ((ε ^ 2 : ℝ) : ℂ) • (frequencyLaplacian a).scaleFreq hε := by
  apply Symbol.ext
  funext ⟨x, ξ⟩
  simp only [coefficient_frequencyLaplacian, coefficient_smul, coefficient_scaleFreq, Pi.smul_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hslice : ContDiff ℝ ∞ (fun η : CoordinateSpace n ↦ a.coefficient (x, η)) :=
    a.contDiff_coefficient.comp (contDiff_prodMk_right x)
  have h1 : (fun η ↦ coordinateDeriv [j] (fun ζ ↦ a.coefficient (x, ε • ζ)) η) =
      ε • fun η ↦ coordinateDeriv [j] (fun ζ ↦ a.coefficient (x, ζ)) (ε • η) := by
    funext η
    have h := coordinateDeriv_comp_smul hslice ε [j] η
    simpa only [List.length_singleton, pow_one, Pi.smul_apply] using h
  rw [h1]
  have h2 := congrFun (coordinateDeriv_const_smul [j]
    (fun η ↦ coordinateDeriv [j] (fun ζ ↦ a.coefficient (x, ζ)) (ε • η)) ε) ξ
  rw [h2]
  have h3 := coordinateDeriv_comp_smul (hslice.coordinateDeriv [j]) ε [j] ξ
  simp only [List.length_singleton, pow_one] at h3
  rw [Pi.smul_apply, h3, smul_smul, ← sq, Complex.coe_smul]

theorem frequencyLaplacianPow_scaleFreq (N : ℕ) (a : Symbol n V W m) {ε : ℝ} (hε : 0 < ε) :
    frequencyLaplacianPow N (a.scaleFreq hε) =
      ((ε ^ (2 * N) : ℝ) : ℂ) • (frequencyLaplacianPow N a).scaleFreq hε := by
  induction N generalizing m a with
  | zero =>
    apply Symbol.ext
    funext ⟨x, ξ⟩
    simp only [coefficient_frequencyLaplacianPow_zero, coefficient_scaleFreq,
      mul_zero, pow_zero, Complex.ofReal_one, one_smul]
  | succ N ih =>
    apply Symbol.ext
    funext ⟨x, ξ⟩
    rw [coefficient_frequencyLaplacianPow_succ, frequencyLaplacian_scaleFreq, map_smul,
      ih (frequencyLaplacian a)]
    simp only [coefficient_smul, coefficient_scaleFreq, Pi.smul_apply, smul_smul,
      coefficient_frequencyLaplacianPow_succ]
    congr 1
    push_cast
    rw [show 2 * (N + 1) = 2 + 2 * N by ring, pow_add]

/-! ### Semiclassical Sobolev operator norm bounds -/

section SobolevScaleFreq

variable {V' W' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']
  [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [CompleteSpace W']

/-- **Uniform `H^0 → H^0` bound for frequency-rescaled symbols of nonpositive order**:
for `a ∈ S^m_{1,0}` with `m ≤ 0` and compact spatial support, `Op(a_ε) : H^0 → H^0` is bounded
uniformly in ALL `ε > 0`. -/
theorem exists_norm_inclusion_quantizeSobolev_scaleFreq_le (a : Symbol n V' W' m)
    (ha : a.HasCompactSpatialSupport) (hm : m ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} (hε : 0 < ε),
      ‖BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          (a.scaleFreq hε).quantizeSobolev (ha.scaleFreq hε) 0‖ ≤ C := by
  obtain ⟨Kset, hKset, hKa⟩ := hasCompactSpatialSupport_iff.mp ha
  let K : TopologicalSpace.Compacts (CoordinateSpace n) := ⟨Kset, hKset⟩
  let a0 : Symbol n V' W' 0 := inclusion hm a
  have ha0 : a0.HasCompactSpatialSupport := ha.inclusion hm
  obtain ⟨t, C0, hC0_nonneg, hC0⟩ :=
    exists_norm_quantizeSobolev_le_sum_seminorm (n := n) (V := V') (W := W') (m := (0 : ℝ)) K 0
  refine ⟨C0 * ∑ α ∈ t, Symbol.seminorm K α [] a0,
    mul_nonneg hC0_nonneg (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _), fun {ε} hε ↦ ?_⟩
  have heq :
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          (a.scaleFreq hε).quantizeSobolev (ha.scaleFreq hε) 0 =
        BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - 0) ∘L
          (a0.scaleFreq hε).quantizeSobolev (ha0.scaleFreq hε) 0 := by
    refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
    refine BesselPotentialSpace.ext ?_
    ext φ
    simp only [comp_apply, BesselPotentialSpace.toDistr_inclusion,
      toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply]
    have hco : (a0.scaleFreq hε).coefficient = (a.scaleFreq hε).coefficient := by
      funext ⟨x, ξ⟩
      simp only [a0, coefficient_scaleFreq, coefficient_inclusion]
    rw [hco]
  rw [heq]
  have hsem : ∀ α ∈ t, Symbol.seminorm K α [] (a0.scaleFreq hε) ≤ Symbol.seminorm K α [] a0 := by
    intro α _
    refine Symbol.seminorm_le_bound K α [] (a0.scaleFreq hε) (apply_nonneg _ _) fun x hx ξ ↦ ?_
    rw [mixedDeriv_scaleFreq]
    simp only [List.length_nil, pow_zero, one_smul, Nat.cast_zero, sub_zero, zero_div,
      Real.rpow_zero, mul_one]
    have hle := Symbol.le_seminorm K α [] a0 hx (ε • ξ)
    simpa only [List.length_nil, Nat.cast_zero, sub_zero, zero_div, Real.rpow_zero, mul_one]
      using hle
  have hnorm_inc :
      ‖BesselPotentialSpace.inclusion (E := CoordinateSpace n) (G := W')
          (by norm_num : (0 : ℝ) ≤ 0 - 0)‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun w ↦ by
      simpa only [one_mul] using BesselPotentialSpace.norm_inclusion_apply_le _ w
  calc ‖BesselPotentialSpace.inclusion (by norm_num : (0 : ℝ) ≤ 0 - 0) ∘L
          (a0.scaleFreq hε).quantizeSobolev (ha0.scaleFreq hε) 0‖
      ≤ ‖BesselPotentialSpace.inclusion (E := CoordinateSpace n) (G := W')
            (by norm_num : (0 : ℝ) ≤ 0 - 0)‖ *
          ‖(a0.scaleFreq hε).quantizeSobolev (ha0.scaleFreq hε) 0‖ := opNorm_comp_le _ _
    _ ≤ 1 * (C0 * ∑ α ∈ t, Symbol.seminorm K α [] (a0.scaleFreq hε)) := by
        gcongr
        exact hC0 (a0.scaleFreq hε) (ha0.scaleFreq hε)
          (fun x hx ξ ↦ by rw [coefficient_scaleFreq, coefficient_inclusion, hKa x hx (ε • ξ)])
    _ ≤ C0 * ∑ α ∈ t, Symbol.seminorm K α [] a0 := by
        rw [one_mul]
        gcongr with α hα
        exact hsem α hα

/-- **Semiclassical `H^0 → H^{-m}` bound for frequency-rescaled symbols of nonpositive order**:
for `a ∈ S^m_{1,0}` with `m ≤ 0` and compact spatial support, `‖Op(a_ε)‖_{H^0 → H^{-m}} ≤ C * ε ^ m`
for all `0 < ε ≤ 1`. -/
theorem exists_norm_quantizeSobolev_scaleFreq_le (a : Symbol n V' W' m)
    (ha : a.HasCompactSpatialSupport) (hm : m ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ‖(a.scaleFreq hε).quantizeSobolev (ha.scaleFreq hε) 0‖ ≤ C * ε ^ m := by
  obtain ⟨Kset, hKset, hKa⟩ := hasCompactSpatialSupport_iff.mp ha
  let K : TopologicalSpace.Compacts (CoordinateSpace n) := ⟨Kset, hKset⟩
  obtain ⟨t, C0, hC0_nonneg, hC0⟩ :=
    exists_norm_quantizeSobolev_le_sum_seminorm (n := n) (V := V') (W := W') (m := m) K 0
  refine ⟨C0 * ∑ α ∈ t, Symbol.seminorm K α [] a,
    mul_nonneg hC0_nonneg (Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _), fun {ε} hε hε1 ↦ ?_⟩
  have hsem : ∀ α ∈ t,
      Symbol.seminorm K α [] (a.scaleFreq hε) ≤ ε ^ m * Symbol.seminorm K α [] a := by
    intro α _
    refine Symbol.seminorm_le_bound K α [] (a.scaleFreq hε)
      (mul_nonneg (Real.rpow_nonneg hε.le _) (apply_nonneg _ _)) fun x hx ξ ↦ ?_
    rw [mixedDeriv_scaleFreq]
    simp only [List.length_nil, pow_zero, one_smul, Nat.cast_zero, sub_zero]
    have hle := Symbol.le_seminorm K α [] a hx (ε • ξ)
    simp only [List.length_nil, Nat.cast_zero, sub_zero] at hle
    calc ‖mixedDeriv α [] a.coefficient x (ε • ξ)‖
        ≤ Symbol.seminorm K α [] a * (1 + ‖ε • ξ‖ ^ 2) ^ (m / 2) := hle
      _ ≤ Symbol.seminorm K α [] a * (ε ^ m * (1 + ‖ξ‖ ^ 2) ^ (m / 2)) := by
          gcongr
          exact rpow_weight_smul_le_of_nonpos hε hε1 hm ξ
      _ = ε ^ m * Symbol.seminorm K α [] a * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by ring
  calc ‖(a.scaleFreq hε).quantizeSobolev (ha.scaleFreq hε) 0‖
      ≤ C0 * ∑ α ∈ t, Symbol.seminorm K α [] (a.scaleFreq hε) :=
        hC0 (a.scaleFreq hε) (ha.scaleFreq hε)
          (fun x hx ξ ↦ by rw [coefficient_scaleFreq, hKa x hx (ε • ξ)])
    _ ≤ C0 * ∑ α ∈ t, (ε ^ m * Symbol.seminorm K α [] a) := by
        gcongr with α hα
        exact hsem α hα
    _ = (C0 * ∑ α ∈ t, Symbol.seminorm K α [] a) * ε ^ m := by
        rw [← Finset.mul_sum]
        ring

end SobolevScaleFreq

/-! ### Kernel scaling, rapid off-diagonal decay, and disjoint-support `O(ε^K)` bound -/

/-- Exact scaling law for the quantization kernel under frequency dilation `ξ ↦ ε • ξ`. -/
theorem quantizationKernel_scaleFreq_eq (a : CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W)
    {ε : ℝ} (hε : 0 < ε) (x y : CoordinateSpace n) :
    quantizationKernel (fun p ↦ a (p.1, ε • p.2)) x y =
      (ε ^ n)⁻¹ • quantizationKernel a x (x - ε⁻¹ • (x - y)) := by
  rw [quantizationKernel_def, quantizationKernel_def]
  have hinner : ∀ ζ : CoordinateSpace n,
      ⟪ζ, x - y⟫_ℝ = ⟪ε • ζ, x - (x - ε⁻¹ • (x - y))⟫_ℝ := fun ζ ↦ by
    rw [sub_sub_cancel, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      ← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul]
  let f : CoordinateSpace n → V →L[ℂ] W :=
    fun η ↦ 𝐞 ⟪η, x - (x - ε⁻¹ • (x - y))⟫_ℝ • a (x, (2 * π) • η)
  have hrew : (fun ζ : CoordinateSpace n ↦ 𝐞 ⟪ζ, x - y⟫_ℝ • a (x, ε • (2 * π) • ζ)) =
      fun ζ : CoordinateSpace n ↦ f (ε • ζ) := by
    funext ζ
    dsimp only [f]
    rw [hinner ζ, smul_comm]
  rw [hrew, Measure.integral_comp_smul_of_nonneg (volume : Measure (CoordinateSpace n)) f ε
    (hR := hε.le), finrank_euclideanSpace_fin]

/-- **Uniform rapid off-diagonal kernel decay**: for a uniform symbol `a ∈ S^m_{1,0}` with
`m < -n` and any `M : ℕ`, there is `C ≥ 0` such that
`(1 + ‖x - y‖ / ε) ^ M * ‖K_{a_ε}(x, y)‖ ≤ C * (ε ^ n)⁻¹` for all `ε > 0` and `x, y`. -/
theorem exists_one_add_norm_div_pow_mul_norm_quantizationKernel_scaleFreq_le
    (a : Symbol n V W m) (ha : a.IsUniform) (hm : m < -n) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} (hε : 0 < ε) (x y : CoordinateSpace n),
      (1 + ‖x - y‖ / ε) ^ M * ‖quantizationKernel (a.scaleFreq hε).coefficient x y‖ ≤
        C * (ε ^ n)⁻¹ := by
  rw [isUniform_iff] at ha
  have hint_w : Integrable (fun ξ : CoordinateSpace n ↦ (1 + ‖ξ‖ ^ 2) ^ (m / 2)) volume := by
    simpa only [neg_neg] using
      integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure (CoordinateSpace n)))
        (r := -m) (by rw [finrank_euclideanSpace_fin]; linarith)
  obtain ⟨C0, hC0_nonneg, hC0⟩ := ha [] []
  choose Cj hCj_nonneg hCj using fun j : Fin n ↦ ha [] (List.replicate M j)
  let Cmax : ℝ := C0 + ∑ j : Fin n, Cj j
  have hCmax_nonneg : 0 ≤ Cmax :=
    add_nonneg hC0_nonneg (Finset.sum_nonneg fun j _ ↦ hCj_nonneg j)
  let I0 : ℝ := ∫ ξ : CoordinateSpace n, (1 + ‖ξ‖ ^ 2) ^ (m / 2)
  have hI0_nonneg : 0 ≤ I0 := integral_nonneg fun _ ↦ by positivity
  let A0 : ℝ := Cmax * I0
  have hA0_nonneg : 0 ≤ A0 := mul_nonneg hCmax_nonneg hI0_nonneg
  let Ctot : ℝ := 2 ^ M * (1 + √n ^ M) * ((2 * π) ^ n)⁻¹ * A0
  refine ⟨Ctot, by positivity, fun {ε} hε x y ↦ ?_⟩
  have h0 : ∫ ξ, ‖a.coefficient (x, ξ)‖ ≤ A0 := by
    have hle : ∀ ξ, ‖a.coefficient (x, ξ)‖ ≤ Cmax * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := fun ξ ↦ by
      have h1 := hC0 x ξ
      simp only [mixedDeriv_nil_nil, List.length_nil, Nat.cast_zero, sub_zero] at h1
      refine h1.trans ?_
      gcongr
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hCj_nonneg j)
    calc ∫ ξ, ‖a.coefficient (x, ξ)‖
        ≤ ∫ ξ, Cmax * (1 + ‖ξ‖ ^ 2) ^ (m / 2) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hint_w.const_mul Cmax) (ae_of_all _ hle)
      _ = A0 := integral_const_mul Cmax _
  have hM : ∀ j : Fin n,
      ∫ ξ, ‖mixedDeriv [] (List.replicate M j) a.coefficient x ξ‖ ≤ A0 * (1 : ℝ) ^ M := by
    intro j
    rw [one_pow, mul_one]
    have hle : ∀ ξ, ‖mixedDeriv [] (List.replicate M j) a.coefficient x ξ‖ ≤
        Cmax * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := fun ξ ↦ by
      have h1 := hCj j x ξ
      have h2 : (1 + ‖ξ‖ ^ 2) ^ ((m - (List.replicate M j).length) / 2) ≤
          (1 + ‖ξ‖ ^ 2) ^ (m / 2) :=
        rpow_weight_le_rpow_weight ξ (by simp)
      calc ‖mixedDeriv [] (List.replicate M j) a.coefficient x ξ‖
          ≤ Cj j * (1 + ‖ξ‖ ^ 2) ^ ((m - (List.replicate M j).length) / 2) := h1
        _ ≤ Cj j * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := mul_le_mul_of_nonneg_left h2 (hCj_nonneg j)
        _ ≤ Cmax * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
            gcongr
            exact le_add_of_nonneg_of_le hC0_nonneg
              (Finset.single_le_sum (fun k _ ↦ hCj_nonneg k) (Finset.mem_univ j))
    calc ∫ ξ, ‖mixedDeriv [] (List.replicate M j) a.coefficient x ξ‖
        ≤ ∫ ξ, Cmax * (1 + ‖ξ‖ ^ 2) ^ (m / 2) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (hint_w.const_mul Cmax) (ae_of_all _ hle)
      _ = A0 := integral_const_mul Cmax _
  let y' : CoordinateSpace n := x - ε⁻¹ • (x - y)
  have hker := one_add_norm_div_pow_mul_norm_quantizationKernel_le a hm zero_lt_one M h0 hM y'
  have hdist : ‖x - y'‖ / 1 = ‖x - y‖ / ε := by
    dsimp only [y']
    rw [div_one, sub_sub_cancel, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le),
      inv_mul_eq_div]
  rw [hdist] at hker
  have hscale : (a.scaleFreq hε).coefficient = fun p ↦ a.coefficient (p.1, ε • p.2) :=
    funext fun ⟨x', ξ'⟩ ↦ coefficient_scaleFreq a hε x' ξ'
  rw [hscale, quantizationKernel_scaleFreq_eq a.coefficient hε x y, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hε.le n))]
  calc (1 + ‖x - y‖ / ε) ^ M * ((ε ^ n)⁻¹ * ‖quantizationKernel a.coefficient x y'‖)
      = ((1 + ‖x - y‖ / ε) ^ M * ‖quantizationKernel a.coefficient x y'‖) * (ε ^ n)⁻¹ := by ring
    _ ≤ Ctot * (ε ^ n)⁻¹ := by gcongr

private theorem exists_pos_dist_of_disjoint_compact {X : Type*} [NormedAddCommGroup X]
    {K₁ K₂ : Set X} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hdisj : Disjoint K₁ K₂) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K₁, ∀ y ∈ K₂, δ ≤ ‖x - y‖ := by
  by_cases hne : (K₁ ×ˢ K₂).Nonempty
  · have hcont : Continuous (fun p : X × X ↦ ‖p.1 - p.2‖) :=
      (continuous_fst.sub continuous_snd).norm
    obtain ⟨⟨x₀, y₀⟩, hmem, hmin⟩ := (hK₁.prod hK₂).exists_isMinOn hne hcont.continuousOn
    have hxy : x₀ ≠ y₀ := fun h ↦
      Set.disjoint_left.mp hdisj hmem.1 (h ▸ hmem.2)
    refine ⟨‖x₀ - y₀‖, norm_pos_iff.mpr (sub_ne_zero.mpr hxy), fun x hx y hy ↦ ?_⟩
    exact hmin (Set.mk_mem_prod hx hy)
  · refine ⟨1, zero_lt_one, fun x hx y hy ↦ ?_⟩
    exact absurd ⟨(x, y), hx, hy⟩ hne

private theorem smulLeftCLM_toBesselPotentialSpaceCLM_eq {E' F' : Type*} [MeasurableSpace E']
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [BorelSpace E']
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    (s : ℝ) (φ : 𝓢(E', ℂ)) (u : 𝓢(E', F')) :
    BesselPotentialSpace.smulLeftCLM s φ (SchwartzMap.toBesselPotentialSpaceCLM s 2 u) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (SchwartzMap.smulLeftCLM F' (φ : E' → ℂ) u) := by
  refine BesselPotentialSpace.ext ?_
  rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq u]

/-- **Disjoint-support off-diagonal `O(ε^K)` bound**: for `a ∈ S^m_{1,0}` with `m ≤ 0` and
compact spatial support, compactly supported `φ, ψ ∈ 𝓢(ℝⁿ, ℂ)` with `Disjoint (tsupport φ)
(tsupport ψ)`, and any `K : ℕ`, `‖M_φ ∘ Op(a_ε) ∘ M_ψ‖_{H^0 → H^0} ≤ C * ε ^ K` for `0 < ε ≤ 1`. -/
theorem exists_norm_smulLeftCLM_quantizeSobolev_scaleFreq_smulLeftCLM_le
    {V' W' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']
    [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [CompleteSpace W']
    (a : Symbol n V' W' m) (ha : a.HasCompactSpatialSupport) (hm : m ≤ 0)
    (φ ψ : 𝓢(CoordinateSpace n, ℂ)) (hφ : HasCompactSupport φ) (hψ : HasCompactSupport ψ)
    (hdisj : Disjoint (tsupport (φ : CoordinateSpace n → ℂ))
      (tsupport (ψ : CoordinateSpace n → ℂ))) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ‖BesselPotentialSpace.smulLeftCLM 0 φ ∘L
          BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
          (a.scaleFreq hε).quantizeSobolev (ha.scaleFreq hε) 0 ∘L
          BesselPotentialSpace.smulLeftCLM 0 ψ‖ ≤ C * ε ^ K := by
  let N : ℕ := ⌈(m + (n : ℝ)) / 2⌉₊ + n + K + 1
  have hN : m - 2 * (N : ℝ) < -(n : ℝ) := by
    have hceil : (m + (n : ℝ)) / 2 ≤ (⌈(m + (n : ℝ)) / 2⌉₊ : ℝ) := Nat.le_ceil _
    have hN_cast : (N : ℝ) = (⌈(m + (n : ℝ)) / 2⌉₊ : ℝ) + (n : ℝ) + (K : ℝ) + 1 := by
      simp [N]
    linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) K]
  have hNK : n + K ≤ 2 * N := by omega
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_dist_of_disjoint_compact hφ hψ hdisj
  have haN_unif : (frequencyLaplacianPow N a).IsUniform := by
    have hcs : ∀ (k : ℕ) {r : ℝ} (b : Symbol n V' W' r),
        b.HasCompactSpatialSupport → (frequencyLaplacianPow k b).HasCompactSpatialSupport := by
      intro k
      induction k with
      | zero =>
        intro r b hb
        exact hb.of_coefficient_eq (coefficient_frequencyLaplacianPow_zero b)
      | succ k ih =>
        intro r b hb
        have hlap : (frequencyLaplacian b).HasCompactSpatialSupport := by
          rw [hasCompactSpatialSupport_iff] at hb ⊢
          obtain ⟨Kb, hKb, hKba⟩ := hb
          refine ⟨Kb, hKb, fun x hx ξ ↦ ?_⟩
          rw [coefficient_frequencyLaplacian]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have h1 : (fun η ↦ coordinateDeriv [j] (fun ζ ↦ b.coefficient (x, ζ)) η) = 0 := by
            funext η
            rw [show (fun ζ ↦ b.coefficient (x, ζ)) = 0 from funext (hKba x hx),
              coordinateDeriv_zero, Pi.zero_apply]
          rw [h1, coordinateDeriv_zero, Pi.zero_apply]
        exact (ih (frequencyLaplacian b) hlap).of_coefficient_eq
          (coefficient_frequencyLaplacianPow_succ k b)
    exact (hcs N a ha).isUniform
  obtain ⟨C0, hC0_nonneg, hC0⟩ :=
    exists_one_add_norm_div_pow_mul_norm_quantizationKernel_scaleFreq_le
      (frequencyLaplacianPow N a) haN_unif hN 0
  let C1 : ℝ := C0 / δ ^ (2 * N)
  have hC1_nonneg : 0 ≤ C1 := div_nonneg hC0_nonneg (pow_nonneg hδ_pos.le _)
  let Cφ : ℝ := ‖φ.toLp 2 (volume : Measure (CoordinateSpace n))‖
  let Cψ : ℝ := ‖ψ.toLp 2 (volume : Measure (CoordinateSpace n))‖
  refine ⟨C1 * Cφ * Cψ, by positivity, fun {ε} hε hε1 ↦ ?_⟩
  let T : H^{(0 : ℝ)}(CoordinateSpace n, V') →L[ℂ] H^{(0 : ℝ)}(CoordinateSpace n, W') :=
    BesselPotentialSpace.smulLeftCLM 0 φ ∘L
      BesselPotentialSpace.inclusion (by linarith : (0 : ℝ) ≤ 0 - m) ∘L
      (a.scaleFreq hε).quantizeSobolev (ha.scaleFreq hε) 0 ∘L
      BesselPotentialSpace.smulLeftCLM 0 ψ
  have hker_bound : ∀ x ∈ tsupport (φ : CoordinateSpace n → ℂ),
      ∀ y ∈ tsupport (ψ : CoordinateSpace n → ℂ),
      ‖offDiagonalKernel (a.scaleFreq hε) x y‖ ≤ C1 * ε ^ K := by
    intro x hx y hy
    have hxy : x ≠ y := fun h ↦ Set.disjoint_left.mp hdisj hx (h ▸ hy)
    have hdist : δ ≤ ‖x - y‖ := hδ x hx y hy
    rw [offDiagonalKernel_eq (a.scaleFreq hε) hN hxy, frequencyLaplacianPow_scaleFreq,
      coefficient_smul, quantizationKernel_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_div,
      abs_pow, abs_neg, abs_one, one_pow,
      abs_of_pos (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _),
      Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hε.le _)]
    have hk0 := hC0 hε x y
    simp only [pow_zero, one_mul] at hk0
    have hpow_le : ε ^ (2 * N) * (ε ^ n)⁻¹ ≤ ε ^ K := by
      have hsub : 2 * N = (2 * N - n) + n :=
        (Nat.sub_add_cancel (le_trans (Nat.le_add_right n K) hNK)).symm
      rw [hsub, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hε.ne'), mul_one]
      exact pow_le_pow_of_le_one hε.le hε1 (by omega)
    calc (1 / ‖x - y‖ ^ (2 * N)) * (ε ^ (2 * N) *
            ‖quantizationKernel ((frequencyLaplacianPow N a).scaleFreq hε).coefficient x y‖)
        ≤ (1 / δ ^ (2 * N)) * (ε ^ (2 * N) * (C0 * (ε ^ n)⁻¹)) := by
          gcongr
      _ = C1 * (ε ^ (2 * N) * (ε ^ n)⁻¹) := by
          dsimp only [C1]
          ring
      _ ≤ C1 * ε ^ K := by gcongr
  have hsch : ∀ u : 𝓢(CoordinateSpace n, V'),
      ‖T (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u)‖ ≤
        (C1 * Cφ * Cψ * ε ^ K) * ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ := by
    intro u
    let uψ : 𝓢(CoordinateSpace n, V') := SchwartzMap.smulLeftCLM V' (ψ : CoordinateSpace n → ℂ) u
    have huψ_apply : ∀ y, uψ y = ψ y • u y := fun y ↦
      SchwartzMap.smulLeftCLM_apply_apply ψ.hasTemperateGrowth u y
    have htsupp_sub : tsupport (uψ : CoordinateSpace n → V') ⊆
        tsupport (ψ : CoordinateSpace n → ℂ) := by
      refine closure_minimal (fun y hy ↦ subset_closure ?_) isClosed_closure
      intro h0
      apply hy
      simp [huψ_apply y, h0]
    have huψ_cs : HasCompactSupport (uψ : CoordinateSpace n → V') :=
      hψ.of_isClosed_subset (isClosed_tsupport _) htsupp_sub
    let g : CoordinateSpace n → W' :=
      fun x ↦ φ x • quantizeSchwartzValue (a.scaleFreq hε).coefficient uψ x
    have hg_cont : Continuous g :=
      φ.continuous.smul (continuous_quantizeSchwartzValue_coefficient (a.scaleFreq hε) uψ)
    have hg_cs : HasCompactSupport g := hφ.smul_right
    have hg_memLp : MemLp g 2 (volume : Measure (CoordinateSpace n)) :=
      hg_cont.memLp_of_hasCompactSupport hg_cs
    have hT_eq : T (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) =
        (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n) W' 0 2).symm (hg_memLp.toLp g) := by
      refine BesselPotentialSpace.ext ?_
      rw [BesselPotentialSpace.toDistr_toLpₗᵢ_zero_symm_apply]
      ext η
      dsimp only [T]
      simp only [comp_apply]
      rw [smulLeftCLM_toBesselPotentialSpaceCLM_eq, BesselPotentialSpace.toDistr_smulLeftCLM,
        TemperedDistribution.smulLeftCLM_apply_apply, BesselPotentialSpace.toDistr_inclusion,
        toDistr_quantizeSobolev_toBesselPotentialSpaceCLM_apply,
        Lp.toTemperedDistribution_apply]
      refine integral_congr_ae (hg_memLp.coeFn_toLp.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, SchwartzMap.smulLeftCLM_apply_apply φ.hasTemperateGrowth]
      dsimp only [g, uψ]
      rw [smul_eq_mul, mul_smul, smul_comm]
    rw [hT_eq, LinearIsometryEquiv.norm_map]
    -- Pointwise bound on `g x` via Cauchy–Schwarz on `L²(ℝⁿ, ℝ)`.
    have hCS : ∫ y : CoordinateSpace n, ‖ψ y‖ * ‖u y‖ ≤ Cψ * ‖u.toLp 2 volume‖ := by
      have hψLp : MemLp (fun y ↦ ‖ψ y‖) 2 (volume : Measure (CoordinateSpace n)) :=
        (ψ.memLp 2 volume).norm
      have huLp : MemLp (fun y ↦ ‖u y‖) 2 (volume : Measure (CoordinateSpace n)) :=
        (u.memLp 2 volume).norm
      let fψ : Lp ℝ 2 (volume : Measure (CoordinateSpace n)) := hψLp.toLp (fun y ↦ ‖ψ y‖)
      let fu : Lp ℝ 2 (volume : Measure (CoordinateSpace n)) := huLp.toLp (fun y ↦ ‖u y‖)
      have hinner_eq : ∫ y : CoordinateSpace n, ‖ψ y‖ * ‖u y‖ = ⟪fψ, fu⟫_ℝ := by
        rw [L2.inner_def]
        refine integral_congr_ae ((hψLp.coeFn_toLp.and huLp.coeFn_toLp).mono fun y ⟨h1, h2⟩ ↦ ?_)
        dsimp only [fψ, fu]
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      have hfψ_norm : ‖fψ‖ = Cψ := le_antisymm
        (Lp.norm_le_norm_of_ae_le ((hψLp.coeFn_toLp.and (SchwartzMap.coeFn_toLp ψ 2 volume)).mono
          fun y ⟨h1, h2⟩ ↦ by dsimp only [fψ]; rw [h1, h2, Real.norm_of_nonneg (norm_nonneg _)]))
        (Lp.norm_le_norm_of_ae_le ((hψLp.coeFn_toLp.and (SchwartzMap.coeFn_toLp ψ 2 volume)).mono
          fun y ⟨h1, h2⟩ ↦ by dsimp only [fψ]; rw [h1, h2, Real.norm_of_nonneg (norm_nonneg _)]))
      have hfu_norm : ‖fu‖ = ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ := le_antisymm
        (Lp.norm_le_norm_of_ae_le ((huLp.coeFn_toLp.and (SchwartzMap.coeFn_toLp u 2 volume)).mono
          fun y ⟨h1, h2⟩ ↦ by dsimp only [fu]; rw [h1, h2, Real.norm_of_nonneg (norm_nonneg _)]))
        (Lp.norm_le_norm_of_ae_le ((huLp.coeFn_toLp.and (SchwartzMap.coeFn_toLp u 2 volume)).mono
          fun y ⟨h1, h2⟩ ↦ by dsimp only [fu]; rw [h1, h2, Real.norm_of_nonneg (norm_nonneg _)]))
      rw [hinner_eq, ← hfψ_norm, ← hfu_norm]
      exact real_inner_le_norm fψ fu
    have hg_pt : ∀ x : CoordinateSpace n,
        ‖g x‖ ≤ (C1 * ε ^ K * (Cψ * ‖u.toLp 2 volume‖)) * ‖φ x‖ := by
      intro x
      by_cases hx : x ∈ tsupport (φ : CoordinateSpace n → ℂ)
      · have hx_not : x ∉ tsupport (uψ : CoordinateSpace n → V') :=
          fun h ↦ Set.disjoint_left.mp hdisj hx (htsupp_sub h)
        dsimp only [g]
        rw [norm_smul, quantizeSchwartzValue_eq_integral_offDiagonalKernel (a.scaleFreq hε)
          huψ_cs hx_not]
        have hint : Integrable (fun y : CoordinateSpace n ↦ ‖ψ y‖ * ‖u y‖) volume :=
          (ψ.memLp 2 volume).norm.integrable_mul (u.memLp 2 volume).norm
        have hdom : ∀ y : CoordinateSpace n,
            ‖offDiagonalKernel (a.scaleFreq hε) x y (uψ y)‖ ≤ (C1 * ε ^ K) * (‖ψ y‖ * ‖u y‖) := by
          intro y
          by_cases hy : y ∈ tsupport (ψ : CoordinateSpace n → ℂ)
          · calc ‖offDiagonalKernel (a.scaleFreq hε) x y (uψ y)‖
                ≤ ‖offDiagonalKernel (a.scaleFreq hε) x y‖ * ‖uψ y‖ :=
                  (offDiagonalKernel (a.scaleFreq hε) x y).le_opNorm _
              _ ≤ (C1 * ε ^ K) * (‖ψ y‖ * ‖u y‖) := by
                  rw [huψ_apply y, norm_smul]
                  gcongr
                  exact hker_bound x hx y hy
          · have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
            simp [huψ_apply y, hψ0]
        have hint_bound : ‖∫ y, offDiagonalKernel (a.scaleFreq hε) x y (uψ y)‖ ≤
            (C1 * ε ^ K) * (Cψ * ‖u.toLp 2 volume‖) := by
          calc ‖∫ y, offDiagonalKernel (a.scaleFreq hε) x y (uψ y)‖
              ≤ ∫ y, (C1 * ε ^ K) * (‖ψ y‖ * ‖u y‖) :=
                norm_integral_le_of_norm_le (hint.const_mul _) (ae_of_all _ hdom)
            _ = (C1 * ε ^ K) * ∫ y, ‖ψ y‖ * ‖u y‖ := integral_const_mul _ _
            _ ≤ (C1 * ε ^ K) * (Cψ * ‖u.toLp 2 volume‖) := by gcongr
        calc ‖φ x‖ * ‖∫ y, offDiagonalKernel (a.scaleFreq hε) x y (uψ y)‖
            ≤ ‖φ x‖ * ((C1 * ε ^ K) * (Cψ * ‖u.toLp 2 volume‖)) := by gcongr
          _ = (C1 * ε ^ K * (Cψ * ‖u.toLp 2 volume‖)) * ‖φ x‖ := by ring
      · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp [g, hφ0]
    let M : ℝ := C1 * ε ^ K * (Cψ * ‖u.toLp 2 volume‖)
    have hM_nonneg : 0 ≤ M := by positivity
    have hnorm_g : ‖hg_memLp.toLp g‖ ≤ M * Cφ := by
      have hae : ∀ᵐ x ∂(volume : Measure (CoordinateSpace n)),
          ‖(hg_memLp.toLp g) x‖ ≤ ‖(M • φ.toLp 2 volume) x‖ := by
        filter_upwards [hg_memLp.coeFn_toLp, Lp.coeFn_smul M (φ.toLp 2 volume),
          SchwartzMap.coeFn_toLp φ 2 volume] with x hxg hsm hxφ
        calc ‖(hg_memLp.toLp g) x‖
            = ‖g x‖ := by rw [hxg]
          _ ≤ M * ‖φ x‖ := hg_pt x
          _ = ‖M • (φ.toLp 2 volume) x‖ := by
              rw [norm_smul, Real.norm_of_nonneg hM_nonneg, hxφ]
          _ = ‖(M • φ.toLp 2 volume) x‖ := by rw [hsm, Pi.smul_apply]
      calc ‖hg_memLp.toLp g‖
          ≤ ‖M • φ.toLp 2 (volume : Measure (CoordinateSpace n))‖ :=
            Lp.norm_le_norm_of_ae_le hae
        _ = M * Cφ := by
            rw [norm_smul, Real.norm_of_nonneg hM_nonneg]
    refine hnorm_g.trans_eq ?_
    have hu_norm : ‖u.toLp 2 (volume : Measure (CoordinateSpace n))‖ =
        ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖ := by
      rw [← BesselPotentialSpace.norm_toLp_eq, SchwartzMap.toLp_toBesselPotentialSpaceCLM_zero]
    dsimp only [M]
    rw [hu_norm]
    ring
  refine opNorm_le_bound T (by positivity) fun v ↦ ?_
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM
    (E := CoordinateSpace n) (F := V') 0 (p := 2) ENNReal.ofNat_ne_top
  have hclosed : IsClosed {w : H^{(0 : ℝ)}(CoordinateSpace n, V') |
      ‖T w‖ ≤ (C1 * Cφ * Cψ * ε ^ K) * ‖w‖} :=
    isClosed_le (continuous_norm.comp T.continuous)
      (continuous_const.mul continuous_norm)
  have hmem : v ∈ {w : H^{(0 : ℝ)}(CoordinateSpace n, V') |
      ‖T w‖ ≤ (C1 * Cφ * Cψ * ε ^ K) * ‖w‖} := by
    rw [← hclosed.closure_eq]
    exact (closure_mono (Set.range_subset_iff.mpr hsch)) (hdense v)
  have hmem' : ‖T v‖ ≤ C1 * Cφ * Cψ * ε ^ K * ‖v‖ := hmem
  simpa only [mul_assoc] using hmem'

end Symbol

end ScaleFreq

end

end

end TauCeti
