/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticLef.ChartLift
import PaperLib.Geometry.IndexTheory.EllipticLef.SemiclassicalBounds
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Global Semiclassical Parametrix and `O(ε^{N+1})` Remainder Bound

This module builds the global semiclassical parametrix `globalParametrix` for
`resolventPowLift ... M` (`(I + ε^{2d} L)^{-M}`) from the chart lifts in `ChartLift` and proves
that its global remainder is `O(ε^{N + 1})` in `H^0 → H^0` operator norm:

1. `localParametrixOp`, `globalParametrix`, and `globalParametrixRem`, with exact algebraic
   difference `globalParametrix_sub_resolventPowLift`.
2. Exact decomposition of `globalParametrixRem` into interior higher-order remainders
   (`remChartTermOp`) and disjoint-support shell commutators (`commChartTermOp`).
3. Uniform `O(ε^{N + 1})` operator-norm bound `exists_norm_globalParametrixRem_le`.
-/

open scoped Manifold ContDiff InnerProductSpace FourierTransform SchwartzMap LineDeriv
  BesselPotentialSpace
open Bundle MeasureTheory Metric Set Filter Topology ContinuousLinearMap

namespace TauCeti

open PaperLib.Geometry.IndexTheory

noncomputable section

public section

section GlobalParametrix

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M] [BoundarylessManifold I M]
  [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Local chart-`i` order-`N` semiclassical parametrix operator `H^0 →L[ℂ] H^{2d M}` built from
`cutParametrixSym`. -/
def localParametrixOp (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (i : Fin A.m) (M N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    H^{(0 : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) →L[ℂ]
      H^{((((d + d) * M : ℕ) : ℤ) : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) :=
  ∑ k ∈ Finset.range (N + 1),
    ((ε : ℂ) ^ k) •
      (BesselPotentialSpace.inclusion (by push_cast; linarith) ∘L
        ((PaperLib.cutParametrixSym (localCoeffCLM O O L i) (contDiff_localCoeffCLM O O L i)
          (contDiff_chartCutoff1 A i) d
          (localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
            (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
            (tsupport_chartCutoff1_subset A i))
          (contDiff_chartCutoff0 A i) M k).scaleFreq hε).quantizeSobolev
          ((PaperLib.hasCompactSpatialSupport_cutParametrixSym (localCoeffCLM O O L i)
            (contDiff_localCoeffCLM O O L i) (contDiff_chartCutoff1 A i) d
            (localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
              (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
              (tsupport_chartCutoff1_subset A i))
            (contDiff_chartCutoff0 A i) (hasCompactSupport_chartCutoff0 A i) M k).scaleFreq hε)
          0)

/-- Evaluation of `localParametrixOp` on a Schwartz function. -/
theorem localParametrixOp_toBesselPotentialSpaceCLM (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (i : Fin A.m) (M N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (u : 𝓢(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))) :
    localParametrixOp O hd L hL_pos i M N hε (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) =
      ∑ k ∈ Finset.range (N + 1),
        ((ε : ℂ) ^ k) •
          SchwartzMap.toBesselPotentialSpaceCLM ((((d + d) * M : ℕ) : ℤ) : ℝ) 2
            (Symbol.quantizeUniformCLM
              ((PaperLib.cutParametrixSym (localCoeffCLM O O L i)
                (contDiff_localCoeffCLM O O L i) (contDiff_chartCutoff1 A i) d
                (localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
                  (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
                  (tsupport_chartCutoff1_subset A i))
                (contDiff_chartCutoff0 A i) M k).scaleFreq hε)
              ((PaperLib.isUniform_cutParametrixSym (localCoeffCLM O O L i)
                (contDiff_localCoeffCLM O O L i) (contDiff_chartCutoff1 A i) d
                (localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
                  (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
                  (tsupport_chartCutoff1_subset A i))
                (contDiff_chartCutoff0 A i) (hasCompactSupport_chartCutoff0 A i) M k).scaleFreq
                hε) u) := by
  dsimp only [localParametrixOp]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, comp_apply,
    quantizeSobolev_toBesselPotentialSpaceCLM_eq,
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]

/-- Global order-`N` semiclassical parametrix `GlobalSobolev O 0 →L[ℂ] GlobalSobolev O (2d M)`. -/
def globalParametrix (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (M N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    GlobalSobolev O 0 →L[ℂ] GlobalSobolev O (((d + d) * M : ℕ) : ℤ) :=
  ∑ i : Fin A.m,
    chartLiftGlobal O i (((d + d) * M : ℕ) : ℤ) ∘L
      localParametrixOp O hd L hL_pos i M N hε ∘L
      BesselPotentialSpace.smulLeftCLM 0 (chartGammaInvSqrtSchwartz A i) ∘L
      chartProjZero O i

/-- Unfolding lemma for `globalParametrix`. -/
theorem globalParametrix_eq (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (M N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    globalParametrix O hd L hL_pos M N hε =
      ∑ i : Fin A.m,
        chartLiftGlobal O i (((d + d) * M : ℕ) : ℤ) ∘L
          localParametrixOp O hd L hL_pos i M N hε ∘L
          BesselPotentialSpace.smulLeftCLM 0 (chartGammaInvSqrtSchwartz A i) ∘L
          chartProjZero O i := by
  rfl

/-- Global parametrix remainder operator `(I + ε^{2d} L)^M ∘ P_ε - I` on `GlobalSobolev O 0`. -/
def globalParametrixRem (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (M N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    GlobalSobolev O 0 →L[ℂ] GlobalSobolev O 0 :=
  iterResolventStepOp O L ε M ∘L globalParametrix O hd L hL_pos M N hε -
    ContinuousLinearMap.id ℂ _

@[simp]
theorem globalParametrixRem_apply (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (M N : ℕ) {ε : ℝ} (hε : 0 < ε) (u : GlobalSobolev O 0) :
    globalParametrixRem O hd L hL_pos M N hε u =
      iterResolventStepOp O L ε M (globalParametrix O hd L hL_pos M N hε u) - u := by
  rfl

/-- Exact algebraic difference `P_ε - R_ε^M = R_ε^M ∘ (iterResolventStepOp ∘ P_ε - I)`. -/
theorem globalParametrix_sub_resolventPowLift (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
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
    (M N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    globalParametrix O hd L hL_pos M N hε -
        resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε M =
      resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε M ∘L
        globalParametrixRem O hd L hL_pos M N hε := by
  dsimp only [globalParametrixRem]
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, ← ContinuousLinearMap.comp_assoc,
    resolventPowLift_comp_iterResolventStepOp, ContinuousLinearMap.id_comp]

private def remChartTermOp (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (i : Fin A.m) (M t k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    H^{(0 : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) →L[ℂ]
      H^{(0 : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) :=
  BesselPotentialSpace.inclusion
      (by push_cast; linarith : (0 : ℝ) ≤ 0 - (-(((k + t : ℕ) : ℝ)))) ∘L
    ((PaperLib.remParametrixSym (localCoeffCLM O O L i) (contDiff_localCoeffCLM O O L i)
      (contDiff_chartCutoff1 A i) d
      (localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
        (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
        (tsupport_chartCutoff1_subset A i))
      (contDiff_chartCutoff0 A i) M t k).scaleFreq hε).quantizeSobolev
      ((PaperLib.hasCompactSpatialSupport_remParametrixSym (localCoeffCLM O O L i)
        (contDiff_localCoeffCLM O O L i) (contDiff_chartCutoff1 A i) d
        (localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
          (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
          (tsupport_chartCutoff1_subset A i))
        (contDiff_chartCutoff0 A i) (hasCompactSupport_chartCutoff0 A i) M t k).scaleFreq hε) 0

private def commChartTermOp (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (i : Fin A.m) (M t k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    H^{(0 : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) →L[ℂ]
      H^{(0 : ℝ)}(CoordinateSpace (Module.finrank ℝ E),
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) :=
  BesselPotentialSpace.smulLeftCLM 0 (chartShellSchwartz A i) ∘L
    BesselPotentialSpace.inclusion
      (by push_cast; linarith : (0 : ℝ) ≤ 0 - (-(((k + t : ℕ) : ℝ)))) ∘L
    ((PaperLib.commParametrixSym (localCoeffCLM O O L i) (contDiff_localCoeffCLM O O L i)
      (contDiff_chartCutoff1 A i) d
      (localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
        (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
        (tsupport_chartCutoff1_subset A i))
      (contDiff_chartCutoff0 A i) M t k).scaleFreq hε).quantizeSobolev
      ((PaperLib.hasCompactSpatialSupport_commParametrixSym (localCoeffCLM O O L i)
        (contDiff_localCoeffCLM O O L i) (contDiff_chartCutoff1 A i) d
        (localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
          (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
          (tsupport_chartCutoff1_subset A i))
        (contDiff_chartCutoff0 A i) (hasCompactSupport_chartCutoff0 A i) M t k).scaleFreq hε)
      0 ∘L
    BesselPotentialSpace.smulLeftCLM 0 (chartGammaInvSqrtSchwartz A i)

private theorem smulLeftCLM_chartShell_commParametrix (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (i : Fin A.m) (M t k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    let sym := PaperLib.commParametrixSym (localCoeffCLM O O L i)
      (contDiff_localCoeffCLM O O L i) (contDiff_chartCutoff1 A i) d
      (localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
        (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
        (tsupport_chartCutoff1_subset A i))
      (contDiff_chartCutoff0 A i) M t k
    let hcs := PaperLib.hasCompactSpatialSupport_commParametrixSym (localCoeffCLM O O L i)
      (contDiff_localCoeffCLM O O L i) (contDiff_chartCutoff1 A i) d
      (localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
        (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
        (tsupport_chartCutoff1_subset A i))
      (contDiff_chartCutoff0 A i) (hasCompactSupport_chartCutoff0 A i) M t k
    BesselPotentialSpace.smulLeftCLM 0 (chartShellSchwartz A i) ∘L
        BesselPotentialSpace.inclusion
          (by push_cast; linarith : (0 : ℝ) ≤ 0 - (-(((k + t : ℕ) : ℝ)))) ∘L
        (sym.scaleFreq hε).quantizeSobolev (hcs.scaleFreq hε) 0 =
      BesselPotentialSpace.inclusion
          (by push_cast; linarith : (0 : ℝ) ≤ 0 - (-(((k + t : ℕ) : ℝ)))) ∘L
        (sym.scaleFreq hε).quantizeSobolev (hcs.scaleFreq hε) 0 := by
  intro sym hcs
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  simp only [comp_apply, quantizeSobolev_toBesselPotentialSpaceCLM_eq,
    BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
  refine BesselPotentialSpace.ext ?_
  rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
    TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
  congr 1
  refine SchwartzMap.ext fun y ↦ ?_
  rw [SchwartzMap.smulLeftCLM_apply_apply (chartShellSchwartz A i).hasTemperateGrowth,
    Symbol.quantizeUniformCLM_apply, quantizeSchwartzValue_def]
  by_cases hy : y ∈ tsupport (chartCutoff0 A i) \ interior {z | chartCutoff0 A i z = 1}
  · rw [chartShellSchwartz_apply_eq_one_of_mem_shell A i hy, one_smul]
  · have hzero : ∀ ζ : CoordinateSpace (Module.finrank ℝ E),
        (sym.scaleFreq hε).coefficient (y, (2 * Real.pi) • ζ) = 0 := fun ζ ↦ by
      rw [Symbol.coefficient_scaleFreq]
      exact PaperLib.coefficient_commParametrixSym_eq_zero_of_notMem_shell
        (localCoeffCLM O O L i) (contDiff_localCoeffCLM O O L i) (contDiff_chartCutoff1 A i) d
        (localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
          (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
          (tsupport_chartCutoff1_subset A i))
        (contDiff_chartCutoff0 A i) M t k hy _
    simp_rw [hzero]
    simp

private theorem globalParametrixRem_eq_sum (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (M N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    globalParametrixRem O hd L hL_pos M N hε =
      (∑ i : Fin A.m,
        chartLiftGlobalZero O i ∘L
          (∑ k ∈ Finset.range (N + 1),
            ∑ t ∈ Finset.range (2 * d * M + 1),
              if N + 1 ≤ k + t then
                ((ε : ℂ) ^ (k + t)) • remChartTermOp O hd L hL_pos i M t k hε
              else 0) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (chartGammaInvSqrtSchwartz A i) ∘L
          chartProjZero O i) +
      (∑ i : Fin A.m,
        chartLiftGlobalZero O i ∘L
          (∑ k ∈ Finset.range (N + 1),
            ∑ t ∈ Finset.range (2 * d * M + 1),
              ((ε : ℂ) ^ (k + t)) • commChartTermOp O hd L hL_pos i M t k hε) ∘L
          chartProjZero O i) := by
  have hchart : ∀ i : Fin A.m,
      iterResolventStepOp O L ε M ∘L chartLiftGlobal O i (((d + d) * M : ℕ) : ℤ) ∘L
          localParametrixOp O hd L hL_pos i M N hε ∘L
          BesselPotentialSpace.smulLeftCLM 0 (chartGammaInvSqrtSchwartz A i) =
        chartLiftGlobalZero O i ∘L
          BesselPotentialSpace.smulLeftCLM 0 (chartGammaInvSqrtSchwartz A i) +
        chartLiftGlobalZero O i ∘L
          (∑ k ∈ Finset.range (N + 1),
            ∑ t ∈ Finset.range (2 * d * M + 1),
              if N + 1 ≤ k + t then
                ((ε : ℂ) ^ (k + t)) • remChartTermOp O hd L hL_pos i M t k hε
              else 0) ∘L
          BesselPotentialSpace.smulLeftCLM 0 (chartGammaInvSqrtSchwartz A i) +
        chartLiftGlobalZero O i ∘L
          (∑ k ∈ Finset.range (N + 1),
            ∑ t ∈ Finset.range (2 * d * M + 1),
              ((ε : ℂ) ^ (k + t)) • commChartTermOp O hd L hL_pos i M t k hε) := by
    intro i
    refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
    let v : 𝓢(CoordinateSpace (Module.finrank ℝ E),
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) :=
      SchwartzMap.smulLeftCLM _ (chartGammaInvSqrtSchwartz A i : _ → ℂ) u
    have hv_eq : BesselPotentialSpace.smulLeftCLM 0 (chartGammaInvSqrtSchwartz A i)
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) =
        SchwartzMap.toBesselPotentialSpaceCLM 0 2 v := by
      refine BesselPotentialSpace.ext ?_
      rw [BesselPotentialSpace.toDistr_smulLeftCLM, SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
    let w : 𝓢(CoordinateSpace (Module.finrank ℝ E),
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) :=
      ∑ k ∈ Finset.range (N + 1),
        ((ε : ℂ) ^ k) •
          Symbol.quantizeUniformCLM
            ((PaperLib.cutParametrixSym (localCoeffCLM O O L i)
              (contDiff_localCoeffCLM O O L i) (contDiff_chartCutoff1 A i) d
              (localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
                (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
                (tsupport_chartCutoff1_subset A i))
              (contDiff_chartCutoff0 A i) M k).scaleFreq hε)
            ((PaperLib.isUniform_cutParametrixSym (localCoeffCLM O O L i)
              (contDiff_localCoeffCLM O O L i) (contDiff_chartCutoff1 A i) d
              (localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
                (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
                (tsupport_chartCutoff1_subset A i))
              (contDiff_chartCutoff0 A i) (hasCompactSupport_chartCutoff0 A i) M k).scaleFreq
              hε) v
    have hw_bessel : localParametrixOp O hd L hL_pos i M N hε
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v) =
        SchwartzMap.toBesselPotentialSpaceCLM ((((d + d) * M : ℕ) : ℤ) : ℝ) 2 w := by
      dsimp only [localParametrixOp, w]
      simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, comp_apply,
        quantizeSobolev_toBesselPotentialSpaceCLM_eq,
        BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM, map_sum, map_smul]
    have hw_ts : tsupport (w : CoordinateSpace (Module.finrank ℝ E) →
          EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) ⊆
        {y | chartCutoff1 A i y = 1} := by
      have hsub0 : tsupport (w : CoordinateSpace (Module.finrank ℝ E) →
            EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) ⊆
          tsupport (chartCutoff0 A i) := by
        refine closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport _)
        by_contra hnot
        apply hy
        dsimp only [w]
        simp only [FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [smul_apply, Symbol.quantizeUniformCLM_apply, quantizeSchwartzValue_def]
        have h0 : ∀ ζ : CoordinateSpace (Module.finrank ℝ E),
            ((PaperLib.cutParametrixSym (localCoeffCLM O O L i)
              (contDiff_localCoeffCLM O O L i) (contDiff_chartCutoff1 A i) d
              (localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
                (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
                (tsupport_chartCutoff1_subset A i))
              (contDiff_chartCutoff0 A i) M k).scaleFreq hε).coefficient
              (y, (2 * Real.pi) • ζ) = 0 := fun ζ ↦ by
          rw [Symbol.coefficient_scaleFreq, PaperLib.coefficient_cutParametrixSym,
            image_eq_zero_of_notMem_tsupport hnot, Complex.ofReal_zero, zero_smul]
        simp_rw [h0]
        simp
      exact hsub0.trans ((tsupport_chartCutoff0_subset_interior_chartCutoff1 A i).trans
        interior_subset)
    have hκ0v : Symbol.quantizeUniformCLM (ofSpatialScalar (chartCutoff0 A i)
          (contDiff_chartCutoff0 A i))
          (isUniform_ofSpatialScalar (contDiff_chartCutoff0 A i)
            (hasCompactSupport_chartCutoff0 A i)) v = v := by
      refine SchwartzMap.ext fun y ↦ ?_
      rw [PaperLib.quantizeUniformCLM_ofSpatialScalar_apply]
      dsimp only [v]
      rw [SchwartzMap.smulLeftCLM_apply_apply (chartGammaInvSqrtSchwartz A i).hasTemperateGrowth,
        smul_smul, chartCutoff0_mul_chartGammaInvSqrtSchwartz]
    have hg₀_inv : ∀ p,
        ((PaperLib.extPrincipalSym (localCoeffCLM O O L i) (contDiff_localCoeffCLM O O L i)
          d (chartCutoff1 A i) (contDiff_chartCutoff1 A i)).coefficient p).comp
          ((localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
            (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
            (tsupport_chartCutoff1_subset A i)).coefficient p) =
          ContinuousLinearMap.id ℂ _ := fun p ↦ by
      have hext :
          (PaperLib.extPrincipalSym (localCoeffCLM O O L i) (contDiff_localCoeffCLM O O L i)
            d (chartCutoff1 A i) (contDiff_chartCutoff1 A i)).coefficient p =
            (localExtPrincipal O L i (chartCutoff1 A i)
              (contDiff_chartCutoff1 A i)).coefficient p := by
        rw [PaperLib.coefficient_extPrincipalSym, PaperLib.coefficient_topPolySym,
          ← coefficient_localTopPolySym O L i p, ← Prod.eta p,
          coefficient_localExtPrincipal]
      rw [hext]
      exact coefficient_localExtPrincipal_comp_inv O hd L hL_pos i (contDiff_chartCutoff1 A i)
        (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
        (tsupport_chartCutoff1_subset A i) p
    simp only [comp_apply, add_apply, hv_eq, hw_bessel]
    rw [iterResolventStepOp_chartLiftGlobal_of_tsupport_subset O L i ε M w hw_ts]
    rw [PaperLib.cutParametrix_expansion (localCoeffCLM O O L i) (contDiff_localCoeffCLM O O L i)
      (contDiff_chartCutoff1 A i) d
      (localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
        (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
        (tsupport_chartCutoff1_subset A i))
      (hasCompactSupport_chartCutoff1 A i) hg₀_inv (contDiff_chartCutoff0 A i)
      (hasCompactSupport_chartCutoff0 A i) M N hε v, hκ0v]
    simp only [map_add, map_sum]
    congr 1
    · congr 1
      simp only [FunLike.coe_sum, Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      split_ifs with hkt
      · dsimp only [remChartTermOp]
        simp only [smul_apply, comp_apply, quantizeSobolev_toBesselPotentialSpaceCLM_eq,
          BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM, map_smul]
      · simp
    · simp only [FunLike.coe_sum, Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      rw [smul_apply, map_smul, map_smul, map_smul]
      congr 1
      have hcomm_sh := congrArg (fun T ↦ T (SchwartzMap.toBesselPotentialSpaceCLM 0 2 v))
        (smulLeftCLM_chartShell_commParametrix O hd L hL_pos i M t k hε)
      dsimp only [commChartTermOp]
      simp only [comp_apply, hv_eq] at hcomm_sh ⊢
      rw [hcomm_sh, quantizeSobolev_toBesselPotentialSpaceCLM_eq,
        BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
  refine ContinuousLinearMap.ext fun u ↦ ?_
  dsimp only [globalParametrixRem, globalParametrix]
  simp only [sub_apply, ContinuousLinearMap.id_apply, comp_apply, FunLike.coe_sum,
    Finset.sum_apply, map_sum, add_apply]
  have hterm : ∀ i : Fin A.m,
      iterResolventStepOp O L ε M (chartLiftGlobal O i (((d + d) * M : ℕ) : ℤ)
        (localParametrixOp O hd L hL_pos i M N hε
          (BesselPotentialSpace.smulLeftCLM 0 (chartGammaInvSqrtSchwartz A i)
            (chartProjZero O i u)))) =
      chartLiftGlobalZero O i
        (BesselPotentialSpace.smulLeftCLM 0 (chartGammaInvSqrtSchwartz A i) (chartProjZero O i u)) +
      chartLiftGlobalZero O i
        ((∑ k ∈ Finset.range (N + 1),
          ∑ t ∈ Finset.range (2 * d * M + 1),
            if N + 1 ≤ k + t then
              ((ε : ℂ) ^ (k + t)) • remChartTermOp O hd L hL_pos i M t k hε
            else 0)
          (BesselPotentialSpace.smulLeftCLM 0 (chartGammaInvSqrtSchwartz A i)
            (chartProjZero O i u))) +
      chartLiftGlobalZero O i
        ((∑ k ∈ Finset.range (N + 1),
          ∑ t ∈ Finset.range (2 * d * M + 1),
            ((ε : ℂ) ^ (k + t)) • commChartTermOp O hd L hL_pos i M t k hε)
          (chartProjZero O i u)) := fun i ↦ by
    simpa only [comp_apply, add_apply] using congrArg (fun T ↦ T (chartProjZero O i u)) (hchart i)
  simp_rw [hterm, Finset.sum_add_distrib, sum_chartLiftGlobalZero_gammaInvSqrt O u, add_assoc,
    add_sub_cancel_left]
  simp only [FunLike.coe_sum, Finset.sum_apply, map_sum]

/-- **Semiclassical global parametrix remainder bound**: for any `M, N : ℕ`, there is `C ≥ 0` such
that `‖globalParametrixRem ... M N hε‖ ≤ C * ε ^ (N + 1)` for all `0 < ε ≤ 1`. -/
theorem exists_norm_globalParametrixRem_le (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
    (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
    (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
      ξ ≠ 0 → v ≠ 0 →
      0 < (-1 : ℝ) ^ d * O.fiberInner x
        (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)
    (M N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ‖globalParametrixRem O hd L hL_pos M N hε‖ ≤ C * ε ^ (N + 1) := by
  have hrem_bd : ∀ (i : Fin A.m) (k t : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} (hε : 0 < ε),
      ‖remChartTermOp O hd L hL_pos i M t k hε‖ ≤ C := fun i k t ↦ by
    dsimp only [remChartTermOp]
    exact Symbol.exists_norm_inclusion_quantizeSobolev_scaleFreq_le _
      (PaperLib.hasCompactSpatialSupport_remParametrixSym (localCoeffCLM O O L i)
        (contDiff_localCoeffCLM O O L i) (contDiff_chartCutoff1 A i) d
        (localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
          (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
          (tsupport_chartCutoff1_subset A i))
        (contDiff_chartCutoff0 A i) (hasCompactSupport_chartCutoff0 A i) M t k)
      (by push_cast; linarith)
  choose Crem hCrem_nn hCrem using hrem_bd
  have hcomm_bd : ∀ (i : Fin A.m) (k t : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ‖commChartTermOp O hd L hL_pos i M t k hε‖ ≤ C * ε ^ (N + 1) := fun i k t ↦ by
    dsimp only [commChartTermOp]
    exact Symbol.exists_norm_smulLeftCLM_quantizeSobolev_scaleFreq_smulLeftCLM_le _
      (PaperLib.hasCompactSpatialSupport_commParametrixSym (localCoeffCLM O O L i)
        (contDiff_localCoeffCLM O O L i) (contDiff_chartCutoff1 A i) d
        (localExtPrincipalInv O hd L hL_pos i (contDiff_chartCutoff1 A i)
          (chartCutoff1_mem_Icc A i) (hasCompactSupport_chartCutoff1 A i)
          (tsupport_chartCutoff1_subset A i))
        (contDiff_chartCutoff0 A i) (hasCompactSupport_chartCutoff0 A i) M t k)
      (by push_cast; linarith)
      (chartShellSchwartz A i) (chartGammaInvSqrtSchwartz A i)
      (hasCompactSupport_chartShellSchwartz A i)
      (hasCompactSupport_chartGammaInvSqrtSchwartz A i)
      (disjoint_tsupport_chartShell_chartGammaInvSqrt A i) (N + 1)
  choose Ccomm hCcomm_nn hCcomm using hcomm_bd
  let A_i : Fin A.m → ℝ := fun i ↦
    ‖chartLiftGlobalZero O i‖ *
      ‖BesselPotentialSpace.smulLeftCLM
          (E := CoordinateSpace (Module.finrank ℝ E))
          (F := EuclideanSpace ℂ (Fin (Module.finrank ℝ F))) 0 (chartGammaInvSqrtSchwartz A i)‖ *
      ‖chartProjZero O i‖
  let B_i : Fin A.m → ℝ := fun i ↦ ‖chartLiftGlobalZero O i‖ * ‖chartProjZero O i‖
  have hAi_nn : ∀ i, 0 ≤ A_i i := fun i ↦ by dsimp only [A_i]; positivity
  have hBi_nn : ∀ i, 0 ≤ B_i i := fun i ↦ by dsimp only [B_i]; positivity
  let Ctot : ℝ :=
    (∑ i : Fin A.m, A_i i * ∑ k ∈ Finset.range (N + 1),
        ∑ t ∈ Finset.range (2 * d * M + 1), Crem i k t) +
    (∑ i : Fin A.m, B_i i * ∑ k ∈ Finset.range (N + 1),
        ∑ t ∈ Finset.range (2 * d * M + 1), Ccomm i k t)
  have hCtot_nn : 0 ≤ Ctot := by
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hAi_nn i)
      (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun t _ ↦ hCrem_nn i k t))
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hBi_nn i)
        (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun t _ ↦ hCcomm_nn i k t))
  refine ⟨Ctot, hCtot_nn, fun {ε} hε hε1 ↦ ?_⟩
  rw [globalParametrixRem_eq_sum]
  refine (@norm_add_le (GlobalSobolev O 0 →L[ℂ] GlobalSobolev O 0) _ _ _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_mul]
    refine (norm_sum_le Finset.univ
        (fun i : Fin A.m ↦ (_ : GlobalSobolev O 0 →L[ℂ] GlobalSobolev O 0))).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    have hcomp :
        ‖chartLiftGlobalZero O i ∘L
            (∑ k ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (2 * d * M + 1),
              if N + 1 ≤ k + t then
                ((ε : ℂ) ^ (k + t)) • remChartTermOp O hd L hL_pos i M t k hε
              else 0) ∘L
            BesselPotentialSpace.smulLeftCLM 0 (chartGammaInvSqrtSchwartz A i) ∘L
            chartProjZero O i‖ ≤
        A_i i *
          ‖∑ k ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (2 * d * M + 1),
            if N + 1 ≤ k + t then
              ((ε : ℂ) ^ (k + t)) • remChartTermOp O hd L hL_pos i M t k hε
            else 0‖ := by
      dsimp only [A_i]
      calc _ ≤ ‖chartLiftGlobalZero O i‖ * _ := opNorm_comp_le _ _
        _ ≤ ‖chartLiftGlobalZero O i‖ * (_ * _) := by gcongr; exact opNorm_comp_le _ _
        _ ≤ ‖chartLiftGlobalZero O i‖ * (_ * (_ * _)) := by gcongr; exact opNorm_comp_le _ _
        _ = _ := by ring
    refine hcomp.trans ?_
    conv_rhs => rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hAi_nn i)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    split_ifs with hkt
    · rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]
      calc ε ^ (k + t) * _
          ≤ ε ^ (N + 1) * Crem i k t :=
            mul_le_mul (pow_le_pow_of_le_one hε.le hε1 hkt) (hCrem i k t hε)
              (norm_nonneg _) (pow_nonneg hε.le _)
        _ = Crem i k t * ε ^ (N + 1) := mul_comm _ _
    · rw [norm_zero]
      exact mul_nonneg (hCrem_nn i k t) (pow_nonneg hε.le _)
  · rw [Finset.sum_mul]
    refine (norm_sum_le Finset.univ
        (fun i : Fin A.m ↦ (_ : GlobalSobolev O 0 →L[ℂ] GlobalSobolev O 0))).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    have hcomp :
        ‖chartLiftGlobalZero O i ∘L
            (∑ k ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (2 * d * M + 1),
              ((ε : ℂ) ^ (k + t)) • commChartTermOp O hd L hL_pos i M t k hε) ∘L
            chartProjZero O i‖ ≤
        B_i i *
          ‖∑ k ∈ Finset.range (N + 1), ∑ t ∈ Finset.range (2 * d * M + 1),
            ((ε : ℂ) ^ (k + t)) • commChartTermOp O hd L hL_pos i M t k hε‖ := by
      dsimp only [B_i]
      calc _ ≤ ‖chartLiftGlobalZero O i‖ * _ := opNorm_comp_le _ _
        _ ≤ ‖chartLiftGlobalZero O i‖ * (_ * _) := by gcongr; exact opNorm_comp_le _ _
        _ = _ := by ring
    refine hcomp.trans ?_
    conv_rhs => rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hBi_nn i)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]
    calc ε ^ (k + t) * _
        ≤ 1 * (Ccomm i k t * ε ^ (N + 1)) :=
          mul_le_mul (pow_le_one₀ hε.le hε1) (hCcomm i k t hε hε1)
            (norm_nonneg _) zero_le_one
      _ = Ccomm i k t * ε ^ (N + 1) := one_mul _

end GlobalParametrix

end

end

end TauCeti
