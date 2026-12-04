/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_5_1P1.CompactOpenSeminorms
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Topology.Algebra.Module.UniformConvergence
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.UniformSpace.Completion

import Mathlib.Topology.UrysohnsLemma

/-!
# Bounded Continuous Functions and Quasi-Completeness for Locally Convex Targets

Locally convex function-space foundations complementing compact-open seminorms and compactly
supported functions for nuclear (LF)-spaces:

1. **One-point compactification and vanishing at infinity**: every `f : C₀(X, E)` has von Neumann
   bounded range (`ZeroAtInftyContinuousMap.isVonNBounded_range`), and on `R1Space X` vanishing at
   infinity is equivalent to von Neumann bounded range plus continuous extension to `OnePoint X`
   tending to `0` at `∞`
   (`ZeroAtInftyContinuousMap.tendsto_cocompact_zero_iff_isVonNBounded_and_onePoint`).
2. **Quasi-completeness permanence & fixed-support Fréchet spaces**: closed uniform linear
   subspaces inherit `QuasiCompleteSpace`
   (`QuasiCompleteSpace.of_isUniformEmbedding_isClosed_range`), giving
   `ContinuousMap.instQuasiCompleteSpace`, `ContinuousMapSupportedIn.instQuasiCompleteSpace`,
   `ContinuousMapSupportedIn.quasiCompleteSpace_of_isCompact`, and
   `ContinuousMapSupportedIn.isFrechetSpace`.
3. **Locally convex bounded continuous functions `ContinuousMap.VonNBounded 𝕜 X E` (`C_b(X, E)`)**:
   uniformity from `X →ᵤ E`, `uniformSeminorm`, `withSeminorms`, `locallyConvexSpace`,
   `polynormableSpace`, `instCompleteSpace`, `instQuasiCompleteSpace`, `isFrechetSpace`,
   `toContinuousMapCLM`, `ContinuousMapSupportedIn.toVonNBounded`, and
   `equivBoundedContinuousFunction`.
4. **Locally convex `C₀(X, E)` with uniform convergence (`ZeroAtInftyContinuousMap.Uniform X E`)**:
   closed uniform linear embedding `toVonNBoundedCLM`, `withSeminorms`, completeness,
   quasi-completeness, Fréchet structure, and density of `C_c(X, E)`
   (`CompactlySupportedContinuousMap.denseRange_toUniformZeroAtInfty`).

## Main declarations

- `ZeroAtInftyContinuousMap.isVonNBounded_range`,
  `ZeroAtInftyContinuousMap.tendsto_cocompact_zero_iff_isVonNBounded_and_onePoint`
- `QuasiCompleteSpace.of_isUniformEmbedding_isClosed_range`,
  `ContinuousMap.instQuasiCompleteSpace`, `ContinuousMapSupportedIn.instQuasiCompleteSpace`,
  `ContinuousMapSupportedIn.quasiCompleteSpace_of_isCompact`,
  `ContinuousMapSupportedIn.isFrechetSpace`
- `ContinuousMap.VonNBounded`, `ContinuousMap.VonNBounded.isUniformEmbedding_toUniformFun`,
  `ContinuousMap.VonNBounded.uniformSeminorm`, `ContinuousMap.VonNBounded.withSeminorms`,
  `ContinuousMap.VonNBounded.locallyConvexSpace`, `ContinuousMap.VonNBounded.polynormableSpace`,
  `ContinuousMap.VonNBounded.instCompleteSpace`, `ContinuousMap.VonNBounded.instQuasiCompleteSpace`,
  `ContinuousMap.VonNBounded.isFrechetSpace`, `ContinuousMap.VonNBounded.toContinuousMapCLM`,
  `ContinuousMapSupportedIn.toVonNBounded`,
  `ContinuousMap.VonNBounded.equivBoundedContinuousFunction`
- `ZeroAtInftyContinuousMap.Uniform`, `ZeroAtInftyContinuousMap.Uniform.toVonNBoundedCLM`,
  `ZeroAtInftyContinuousMap.Uniform.withSeminorms`,
  `ZeroAtInftyContinuousMap.Uniform.instCompleteSpace`,
  `ZeroAtInftyContinuousMap.Uniform.instQuasiCompleteSpace`,
  `ZeroAtInftyContinuousMap.Uniform.isFrechetSpace`,
  `CompactlySupportedContinuousMap.denseRange_toUniformZeroAtInfty`
- `ContinuousMap.quasiCompleteSpace_real_continuousMap`,
  `ZeroAtInftyContinuousMap.Uniform.completeSpace_real_continuousMap`,
  `ContinuousMapSupportedIn.isFrechetSpace_Icc_continuousMap`

## Source correspondence

- Bourbaki, *Topological Vector Spaces*, Ch. III, §1 and Ch. III, §2; Section C.5.1.
-/

@[expose] public section

open BoundedContinuousFunction Filter Set Topology TopologicalSpace Bornology
open scoped CompactlySupported OnePoint ZeroAtInfty UniformConvergence Uniformity NNReal Pointwise

noncomputable section

/-! ### Section 1: One-point compactification and locally convex vanishing at infinity -/

namespace ZeroAtInftyContinuousMap

/-- Every continuous map `f : C₀(X, E)` vanishing at infinity into a topological `𝕜`-vector space
over a nontrivially normed field `𝕜` has von Neumann bounded range. -/
theorem isVonNBounded_range {𝕜 X E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] (f : C₀(X, E)) :
    Bornology.IsVonNBounded 𝕜 (Set.range f) := by
  intro U hU
  obtain ⟨V, ⟨hV, hVbal⟩, hVU⟩ := (nhds_basis_balanced 𝕜 E).mem_iff.mp hU
  have hmem : f ⁻¹' V ∈ cocompact X :=
    (ZeroAtInftyContinuousMapClass.zero_at_infty f).eventually hV
  obtain ⟨K, hKcomp, hKsub⟩ := Filter.mem_cocompact.mp hmem
  have hKbd : Bornology.IsVonNBounded 𝕜 (f '' K) := (hKcomp.image f.continuous).isVonNBounded 𝕜
  have hsub : Set.range f ⊆ (f '' K) ∪ V := by
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ K
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr (hKsub hx)
  exact ((hKbd hV).union hVbal.absorbs_self).mono hVU hsub

/-- On an `R1` space `X` (in particular any Hausdorff space) and a topological `𝕜`-vector space `E`
over a nontrivially normed field `𝕜`, a continuous map `f : C(X, E)` vanishes at infinity if and
only if its range is von Neumann bounded and it admits a continuous extension to `OnePoint X`
tending to `0` at `∞`. -/
theorem tendsto_cocompact_zero_iff_isVonNBounded_and_onePoint {𝕜 X E : Type*}
    [NontriviallyNormedField 𝕜] [TopologicalSpace X] [R1Space X]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] (f : C(X, E)) :
    Tendsto f (cocompact X) (𝓝 (0 : E)) ↔
      Bornology.IsVonNBounded 𝕜 (Set.range f) ∧
        ∃ F : C(OnePoint X, E), (∀ x : X, F x = f x) ∧
          Tendsto F (𝓝 (∞ : OnePoint X)) (𝓝 (0 : E)) := by
  constructor
  · intro hf
    let f₀ : C₀(X, E) := ⟨f, hf⟩
    refine ⟨f₀.isVonNBounded_range, f₀.toOnePoint, fun x ↦ f₀.toOnePoint_coe x, ?_⟩
    simpa only [f₀.toOnePoint_infty] using f₀.toOnePoint.continuous.tendsto (∞ : OnePoint X)
  · rintro ⟨_, F, hF_eq, hF_lim⟩
    have hlim : Tendsto (fun x : X ↦ F x) (coclosedCompact X) (𝓝 (0 : E)) :=
      hF_lim.comp OnePoint.tendsto_coe_infty
    rw [coclosedCompact_eq_cocompact] at hlim
    simpa only [hF_eq] using hlim

end ZeroAtInftyContinuousMap

/-! ### Section 2: Quasi-completeness permanence and function-space quasi-completeness -/

/-- **Quasi-completeness permanence for closed uniform linear subspaces**: if `j : M →L[𝕜] E` is a
continuous `𝕜`-linear uniform embedding with closed range into a quasi-complete space `E`, then
`M` is quasi-complete. -/
theorem QuasiCompleteSpace.of_isUniformEmbedding_isClosed_range {𝕜 M E : Type*}
    [NormedDivisionRing 𝕜] [AddCommGroup M] [Module 𝕜 M] [UniformSpace M]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [QuasiCompleteSpace 𝕜 E]
    (j : M →L[𝕜] E) (hj : IsUniformEmbedding j) (hclosed : IsClosed (Set.range j)) :
    QuasiCompleteSpace 𝕜 M where
  quasiComplete s hs hsc := by
    have hce : Topology.IsClosedEmbedding j := ⟨hj.isEmbedding, hclosed⟩
    exact hj.isComplete_iff.mp
      (QuasiCompleteSpace.quasiComplete (hs.image j) (hce.isClosedMap s hsc))

/-- Helper for function-space quasi-completeness: if a filter `𝓕` supported on a von Neumann bounded
set `S ⊆ M` has image under `coe ∘ ev` converging in `Completion E` to `z`, then `z` lies in the
image of `E → Completion E`. -/
private lemma exists_completion_coe_eq_of_isVonNBounded {𝕜 M E : Type*} [NormedField 𝕜]
    [AddCommGroup M] [Module 𝕜 M] [TopologicalSpace M]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [UniformContinuousConstSMul 𝕜 E] [T2Space E] [QuasiCompleteSpace 𝕜 E]
    {S : Set M} (hS : Bornology.IsVonNBounded 𝕜 S) {𝓕 : Filter M} (h𝓕 : 𝓕.NeBot)
    (h𝓕S : 𝓕 ≤ 𝓟 S) (ev : M →L[𝕜] E) {z : UniformSpace.Completion E}
    (hlim : Tendsto (fun f : M ↦ (ev f : UniformSpace.Completion E)) 𝓕 (𝓝 z)) :
    ∃ y : E, (y : UniformSpace.Completion E) = z := by
  have hι_emb := UniformSpace.Completion.isUniformEmbedding_coe E
  let B : Set E := closure (ev '' S)
  have hB_closed : IsClosed (((↑) : E → UniformSpace.Completion E) '' B) :=
    (hι_emb.isComplete_iff.mpr
      (QuasiCompleteSpace.quasiComplete (hS.image ev).closure isClosed_closure)).isClosed
  have hmem : ∀ᶠ f in 𝓕, (ev f : UniformSpace.Completion E) ∈
      ((↑) : E → UniformSpace.Completion E) '' B := by
    filter_upwards [Filter.le_principal_iff.mp h𝓕S] with f hf
    exact ⟨ev f, subset_closure ⟨f, hf, rfl⟩, rfl⟩
  exact (hB_closed.mem_of_tendsto hlim hmem).imp fun _ hy ↦ hy.2

namespace ContinuousMap

/-- **Quasi-completeness of `C(X, E)`**: for a compactly coherent domain `X` and a Hausdorff
quasi-complete uniform topological vector space `E` over a normed field `𝕜`, `C(X, E)` with the
compact-convergence uniformity is quasi-complete. -/
instance instQuasiCompleteSpace {𝕜 X E : Type*} [NormedField 𝕜] [TopologicalSpace X]
    [CompactlyCoherentSpace X] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsUniformAddGroup E] [UniformContinuousConstSMul 𝕜 E] [T2Space E]
    [QuasiCompleteSpace 𝕜 E] : QuasiCompleteSpace 𝕜 C(X, E) where
  quasiComplete S hS hSc := by
    intro 𝓕 h𝓕 h𝓕S
    let ι : C(E, UniformSpace.Completion E) := ⟨(↑), UniformSpace.Completion.continuous_coe E⟩
    have hι_emb := UniformSpace.Completion.isUniformEmbedding_coe E
    let Φ : C(X, E) → C(X, UniformSpace.Completion E) := ContinuousMap.comp ι
    have hΦ_emb : IsUniformEmbedding Φ := ContinuousMap.isUniformEmbedding_comp ι hι_emb
    obtain ⟨gHat, hgHat⟩ := CompleteSpace.complete (h𝓕.map hΦ_emb.uniformContinuous)
    have hmem_range : ∀ x : X, ∃ y : E, (y : UniformSpace.Completion E) = gHat x := fun x ↦
      exists_completion_coe_eq_of_isVonNBounded hS h𝓕.1 h𝓕S (ContinuousMap.evalCLM 𝕜 x) <| by
        simpa only [Filter.tendsto_map'_iff, Function.comp_def, Φ, ContinuousMap.comp_apply, ι,
          ContinuousMap.coe_mk, ContinuousMap.evalCLM_apply] using
            ((continuous_eval_const x).tendsto gHat).mono_left hgHat
    choose g hg using hmem_range
    have hg_cont : Continuous g := by
      rw [hι_emb.isEmbedding.isInducing.continuous_iff]
      simpa only [show ((↑) : E → UniformSpace.Completion E) ∘ g = gHat from funext hg] using
        gHat.continuous
    let gC : C(X, E) := ⟨g, hg_cont⟩
    have h𝓕_lim : 𝓕 ≤ 𝓝 gC := by
      rw [hΦ_emb.isEmbedding.isInducing.nhds_eq_comap, ← Filter.map_le_iff_le_comap,
        show Φ gC = gHat from ContinuousMap.ext hg]
      exact hgHat
    have : 𝓕.NeBot := h𝓕.1
    exact ⟨gC, hSc.mem_of_tendsto h𝓕_lim (Filter.le_principal_iff.mp h𝓕S), h𝓕_lim⟩

end ContinuousMap

namespace ContinuousMapSupportedIn

/-- For a compactly coherent domain `X` and a Hausdorff quasi-complete uniform vector space `E`,
`ContinuousMapSupportedIn X K E` is quasi-complete. -/
instance instQuasiCompleteSpace {𝕜 X E : Type*} {K : Set X} [NormedField 𝕜] [TopologicalSpace X]
    [CompactlyCoherentSpace X] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
    [IsUniformAddGroup E] [UniformContinuousConstSMul 𝕜 E] [T2Space E]
    [QuasiCompleteSpace 𝕜 E] : QuasiCompleteSpace 𝕜 (ContinuousMapSupportedIn X K E) := by
  let j : ContinuousMapSupportedIn X K E →L[𝕜] C(X, E) :=
    { toLinearMap := toContinuousMapLM 𝕜 K
      cont := isEmbedding_toContinuousMap.continuous }
  exact QuasiCompleteSpace.of_isUniformEmbedding_isClosed_range j
    isUniformEmbedding_toContinuousMap isClosed_range_toContinuousMap

/-- Restriction to `K` as a continuous `𝕜`-linear map
`ContinuousMapSupportedIn X K E →L[𝕜] C(K, E)`. -/
def restrictCompactCLM (𝕜 : Type*) [Semiring 𝕜] {X E : Type*} [TopologicalSpace X]
    (K : Set X) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul 𝕜 E] :
    ContinuousMapSupportedIn X K E →L[𝕜] C(K, E) where
  toFun f := f.toContinuousMap.restrict K
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    let incl : C(K, X) := ⟨Subtype.val, continuous_subtype_val⟩
    exact (ContinuousMap.continuous_precomp incl).comp isEmbedding_toContinuousMap.continuous

@[simp]
theorem restrictCompactCLM_apply (𝕜 : Type*) [Semiring 𝕜] {X E : Type*} [TopologicalSpace X]
    (K : Set X) [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousConstSMul 𝕜 E] (f : ContinuousMapSupportedIn X K E) (x : K) :
    restrictCompactCLM 𝕜 K f x = f x := rfl

/-- For a compact set `K : Compacts X`, restriction `ContinuousMapSupportedIn X K E → C(K, E)` is
a uniform embedding (since every function in the domain vanishes outside `K`, closeness on `K`
controls closeness on every compact subset of `X`). -/
theorem isUniformEmbedding_restrictCompact {X E : Type*} [TopologicalSpace X]
    (K : Compacts X) [UniformSpace E] [Zero E] :
    IsUniformEmbedding (fun f : ContinuousMapSupportedIn X (K : Set X) E ↦
      f.toContinuousMap.restrict (K : Set X)) := by
  refine ⟨⟨le_antisymm ?_ ?_⟩, ?_⟩
  · rw [isUniformEmbedding_toContinuousMap.comap_uniformity.symm,
      (ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact.comap _).le_basis_iff
        (ContinuousMap.hasBasis_compactConvergenceUniformity.comap _)]
    rintro ⟨L, V⟩ ⟨_, hV⟩
    refine ⟨V, hV, fun ⟨f, g⟩ hfg x _ ↦ ?_⟩
    by_cases hx : x ∈ (K : Set X)
    · exact hfg ⟨x, hx⟩
    · simp only [coe_toContinuousMap, f.apply_eq_zero_of_notMem hx,
        g.apply_eq_zero_of_notMem hx]
      exact refl_mem_uniformity hV
  · rw [isUniformEmbedding_toContinuousMap.comap_uniformity.symm,
      (ContinuousMap.hasBasis_compactConvergenceUniformity.comap _).le_basis_iff
        (ContinuousMap.hasBasis_compactConvergenceUniformity_of_compact.comap _)]
    intro V hV
    refine ⟨((K : Set X), V), ⟨K.isCompact, hV⟩, fun ⟨f, g⟩ hfg x ↦ hfg x.1 x.2⟩
  · intro f g hfg
    ext x
    by_cases hx : x ∈ (K : Set X)
    · exact congrArg (fun h : C((K : Set X), E) ↦ h ⟨x, hx⟩) hfg
    · rw [f.apply_eq_zero_of_notMem hx, g.apply_eq_zero_of_notMem hx]

/-- For a compact set `K : Compacts X` and a uniform target `E` with `0`, the range of restriction
`ContinuousMapSupportedIn X K E → C(K, E)` is closed in `C(K, E)`. -/
theorem isClosed_range_restrictCompact {X E : Type*} [TopologicalSpace X]
    (K : Compacts X) [UniformSpace E] [Zero E] :
    IsClosed (Set.range (fun f : ContinuousMapSupportedIn X (K : Set X) E ↦
      f.toContinuousMap.restrict (K : Set X))) := by
  classical
  refine isClosed_iff_forall_filter.mpr fun g 𝓕 h𝓕 hmem hlim ↦ ?_
  let extFn : X → E := fun x ↦ if hx : x ∈ (K : Set X) then g ⟨x, hx⟩ else 0
  have hcont_ext : Continuous extFn := by
    have hunif : TendstoUniformly (fun f : C((K : Set X), E) ↦
        fun x : X ↦ if hx : x ∈ (K : Set X) then f ⟨x, hx⟩ else 0) extFn 𝓕 := by
      have hK_unif : TendstoUniformly (fun f : C((K : Set X), E) ↦ (f : K → E)) g 𝓕 :=
        (ContinuousMap.tendsto_iff_tendstoUniformly).mp hlim
      intro U hU
      filter_upwards [hK_unif U hU] with f hf x
      by_cases hx : x ∈ (K : Set X)
      · simp only [extFn, dite_eq_left hx]
        exact hf ⟨x, hx⟩
      · simp only [extFn, dite_eq_right hx]
        exact refl_mem_uniformity hU
    refine hunif.continuous (Filter.Eventually.frequently ?_)
    have hrange : Set.range (fun f : ContinuousMapSupportedIn X (K : Set X) E ↦
        f.toContinuousMap.restrict (K : Set X)) ∈ 𝓕 := Filter.le_principal_iff.mp hmem
    filter_upwards [hrange] with h hh
    rcases hh with ⟨f, rfl⟩
    have heq : (fun x : X ↦ if hx : x ∈ (K : Set X) then
        (f.toContinuousMap.restrict (K : Set X)) ⟨x, hx⟩ else 0) = (f : X → E) := by
      funext x
      by_cases hx : x ∈ (K : Set X)
      · rw [dite_eq_left hx]
        rfl
      · rw [dite_eq_right hx, f.apply_eq_zero_of_notMem hx]
    rw [heq]
    exact f.continuous
  refine ⟨⟨⟨extFn, hcont_ext⟩, fun x hx ↦ dite_eq_right hx⟩, ?_⟩
  ext x
  exact dite_eq_left x.2

/-- **Quasi-completeness of `ContinuousMapSupportedIn X K E` for compact `K`**: holds on ANY
topological space `X` (without assuming `CompactlyCoherentSpace X`) via the closed uniform linear
embedding into `C(K, E)`. -/
theorem quasiCompleteSpace_of_isCompact {𝕜 X E : Type*} [NormedField 𝕜] [TopologicalSpace X]
    (K : Compacts X) [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [UniformContinuousConstSMul 𝕜 E] [T2Space E] [QuasiCompleteSpace 𝕜 E] :
    QuasiCompleteSpace 𝕜 (ContinuousMapSupportedIn X (K : Set X) E) := by
  have : CompactSpace (K : Set X) := isCompact_iff_compactSpace.mp K.isCompact
  exact QuasiCompleteSpace.of_isUniformEmbedding_isClosed_range
    (restrictCompactCLM 𝕜 (K : Set X))
    (isUniformEmbedding_restrictCompact K)
    (isClosed_range_restrictCompact K)

/-- **Completeness of `ContinuousMapSupportedIn X K E` for compact `K`**: holds on ANY topological
space `X` whenever `E` is complete (via the closed uniform embedding into `C(K, E)`). -/
theorem completeSpace_of_isCompact {X E : Type*} [TopologicalSpace X] (K : Compacts X)
    [UniformSpace E] [CompleteSpace E] [Zero E] :
    CompleteSpace (ContinuousMapSupportedIn X (K : Set X) E) := by
  have : CompactSpace (K : Set X) := isCompact_iff_compactSpace.mp K.isCompact
  exact (completeSpace_iff_isComplete_range
    (isUniformEmbedding_restrictCompact K).isUniformInducing).mpr
    (isClosed_range_restrictCompact K).isComplete

/-- **Fréchet structure on `ContinuousMapSupportedIn X (K : Set X) E`**: for any compact set
`K : Compacts X` in an arbitrary topological space `X` and any Fréchet space `E` over `𝕜`,
`ContinuousMapSupportedIn X (K : Set X) E` is a Fréchet space over `𝕜`. -/
theorem isFrechetSpace {𝕜 X E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
    (K : Compacts X) [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousConstSMul 𝕜 E] [hE : IsFrechetSpace 𝕜 E] :
    IsFrechetSpace 𝕜 (ContinuousMapSupportedIn X (K : Set X) E) := by
  have : T2Space E := hE.t2Space
  have : CompleteSpace E := hE.completeSpace
  have : CompleteSpace (ContinuousMapSupportedIn X (K : Set X) E) := completeSpace_of_isCompact K
  obtain ⟨p, _, hp⟩ := hE.exists_monotone_nat
  exact IsFrechetSpace.of_withSeminorms (withSeminorms_compactOpenSeminorm K hp)

end ContinuousMapSupportedIn

/-! ### Section 3: Locally convex bounded continuous functions `ContinuousMap.VonNBounded 𝕜 X E` -/

namespace ContinuousMap

/-- The space `C_b(X, E)` of continuous maps `X → E` whose range is von Neumann bounded over `𝕜`.
-/
structure VonNBounded (𝕜 X E : Type*) [SeminormedRing 𝕜] [TopologicalSpace X]
    [TopologicalSpace E] [Zero E] [SMul 𝕜 E] extends ContinuousMap X E where
  /-- The range of the function is von Neumann bounded over `𝕜`. -/
  isVonNBounded_range' : Bornology.IsVonNBounded 𝕜 (Set.range toFun)

namespace VonNBounded

section Basics

variable {𝕜 X E : Type*} [SeminormedRing 𝕜] [TopologicalSpace X] [TopologicalSpace E]
  [Zero E] [SMul 𝕜 E]

instance instFunLike : FunLike (VonNBounded 𝕜 X E) X E where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨_, _⟩, _⟩ := f
    obtain ⟨⟨_, _⟩, _⟩ := g
    congr

instance instContinuousMapClass : ContinuousMapClass (VonNBounded 𝕜 X E) X E where
  map_continuous f := f.continuous_toFun

@[ext]
theorem ext {f g : VonNBounded 𝕜 X E} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toContinuousMap (f : VonNBounded 𝕜 X E) : (f.toContinuousMap : X → E) = f := rfl

@[simp]
theorem coe_mk (f : C(X, E)) (h : Bornology.IsVonNBounded 𝕜 (Set.range f)) :
    ⇑(⟨f, h⟩ : VonNBounded 𝕜 X E) = f := rfl

/-- The range of any `f : VonNBounded 𝕜 X E` is von Neumann bounded over `𝕜`. -/
theorem isVonNBounded_range (f : VonNBounded 𝕜 X E) :
    Bornology.IsVonNBounded 𝕜 (Set.range f) :=
  f.isVonNBounded_range'

theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : VonNBounded 𝕜 X E → C(X, E)) :=
  fun _ _ h ↦ ext fun x ↦ congrArg (fun g : C(X, E) ↦ g x) h

end Basics

section ZeroInstance

variable {𝕜 X E : Type*} [NormedField 𝕜] [TopologicalSpace X] [TopologicalSpace E]
  [AddCommGroup E] [Module 𝕜 E] [ContinuousSMul 𝕜 E]

instance instZero : Zero (VonNBounded 𝕜 X E) where
  zero := ⟨0, (isVonNBounded_singleton (𝕜 := 𝕜) (0 : E)).subset <| by
    rintro _ ⟨_, rfl⟩; exact Set.mem_singleton 0⟩

instance instInhabited : Inhabited (VonNBounded 𝕜 X E) := ⟨0⟩

@[simp]
theorem coe_zero : ⇑(0 : VonNBounded 𝕜 X E) = 0 := rfl

@[simp]
theorem zero_apply (x : X) : (0 : VonNBounded 𝕜 X E) x = 0 := rfl

end ZeroInstance

section AddNegSub

variable {𝕜 X E : Type*} [NormedField 𝕜] [TopologicalSpace X] [TopologicalSpace E]
  [AddCommGroup E] [Module 𝕜 E] [IsTopologicalAddGroup E]

instance instAdd : Add (VonNBounded 𝕜 X E) where
  add f g := ⟨f.toContinuousMap + g.toContinuousMap,
    (f.isVonNBounded_range.add g.isVonNBounded_range).subset <| by
      rintro _ ⟨x, rfl⟩
      exact Set.add_mem_add ⟨x, rfl⟩ ⟨x, rfl⟩⟩

@[simp]
theorem coe_add (f g : VonNBounded 𝕜 X E) : ⇑(f + g) = f + g := rfl

@[simp]
theorem add_apply (f g : VonNBounded 𝕜 X E) (x : X) : (f + g) x = f x + g x := rfl

instance instNeg : Neg (VonNBounded 𝕜 X E) where
  neg f := ⟨-f.toContinuousMap, f.isVonNBounded_range.neg.subset <| by
    rintro _ ⟨x, rfl⟩
    exact Set.neg_mem_neg.mpr ⟨x, rfl⟩⟩

@[simp]
theorem coe_neg (f : VonNBounded 𝕜 X E) : ⇑(-f) = -f := rfl

@[simp]
theorem neg_apply (f : VonNBounded 𝕜 X E) (x : X) : (-f) x = -f x := rfl

instance instSub : Sub (VonNBounded 𝕜 X E) where
  sub f g := ⟨f.toContinuousMap - g.toContinuousMap,
    (f.isVonNBounded_range.sub g.isVonNBounded_range).subset <| by
      rintro _ ⟨x, rfl⟩
      exact Set.sub_mem_sub ⟨x, rfl⟩ ⟨x, rfl⟩⟩

@[simp]
theorem coe_sub (f g : VonNBounded 𝕜 X E) : ⇑(f - g) = f - g := rfl

@[simp]
theorem sub_apply (f g : VonNBounded 𝕜 X E) (x : X) : (f - g) x = f x - g x := rfl

end AddNegSub

section SMulAndModule

variable {𝕜 X E : Type*} [NormedField 𝕜] [TopologicalSpace X] [TopologicalSpace E]
  [AddCommGroup E] [Module 𝕜 E]

instance instSMul {R : Type*} [SMulZeroClass R E] [ContinuousConstSMul R E]
    [SMulCommClass 𝕜 R E] : SMul R (VonNBounded 𝕜 X E) where
  smul c f := ⟨c • f.toContinuousMap, by
    have hsmul : Bornology.IsVonNBounded 𝕜 (c • Set.range f) := by
      intro U hU
      have hc : (c • · : E → E) ⁻¹' U ∈ 𝓝 (0 : E) :=
        (continuous_const_smul c).continuousAt.preimage_mem_nhds (by simpa [smul_zero] using hU)
      filter_upwards [f.isVonNBounded_range hc] with a ha
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, rfl⟩ := ha hy
      exact ⟨c • z, hz, smul_comm a c z⟩
    exact hsmul.subset <| by
      rintro _ ⟨x, rfl⟩
      exact ⟨f x, ⟨x, rfl⟩, rfl⟩⟩

@[simp]
theorem coe_smul {R : Type*} [SMulZeroClass R E] [ContinuousConstSMul R E]
    [SMulCommClass 𝕜 R E] (c : R) (f : VonNBounded 𝕜 X E) : ⇑(c • f) = c • ⇑f := rfl

@[simp]
theorem smul_apply {R : Type*} [SMulZeroClass R E] [ContinuousConstSMul R E]
    [SMulCommClass 𝕜 R E] (c : R) (f : VonNBounded 𝕜 X E) (x : X) :
    (c • f) x = c • f x := rfl

instance instAddCommGroup [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] :
    AddCommGroup (VonNBounded 𝕜 X E) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule {R : Type*} [Semiring R] [Module R E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [ContinuousConstSMul R E] [SMulCommClass 𝕜 R E] :
    Module R (VonNBounded 𝕜 X E) :=
  DFunLike.coe_injective.module R
    (⟨⟨DFunLike.coe, coe_zero⟩, coe_add⟩ : VonNBounded 𝕜 X E →+ X → E) coe_smul

instance instIsScalarTower {R S : Type*} [SMul R S] [SMulZeroClass R E] [SMulZeroClass S E]
    [ContinuousConstSMul R E] [ContinuousConstSMul S E] [SMulCommClass 𝕜 R E]
    [SMulCommClass 𝕜 S E] [IsScalarTower R S E] : IsScalarTower R S (VonNBounded 𝕜 X E) where
  smul_assoc r s f := ext fun x ↦ smul_assoc r s (f x)

end SMulAndModule

section UniformTopology

variable {𝕜 X E : Type*} [NormedField 𝕜] [TopologicalSpace X] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E]

/-- Coercion from `VonNBounded 𝕜 X E` to `X →ᵤ E` (the uniform space of uniform convergence). -/
def toUniformFun (f : VonNBounded 𝕜 X E) : X →ᵤ E :=
  UniformFun.ofFun f

@[simp]
theorem toFun_toUniformFun (f : VonNBounded 𝕜 X E) :
    UniformFun.toFun (toUniformFun f) = f := rfl

theorem toUniformFun_injective :
    Function.Injective (toUniformFun : VonNBounded 𝕜 X E → X →ᵤ E) :=
  fun _ _ h ↦ ext fun x ↦ congrArg (fun g : X →ᵤ E ↦ UniformFun.toFun g x) h

/-- The uniform structure of uniform convergence on `VonNBounded 𝕜 X E`, pulled back from
`X →ᵤ E`. -/
instance instUniformSpace : UniformSpace (VonNBounded 𝕜 X E) :=
  UniformSpace.comap toUniformFun inferInstance

theorem isUniformEmbedding_toUniformFun :
    IsUniformEmbedding (toUniformFun : VonNBounded 𝕜 X E → X →ᵤ E) :=
  ⟨⟨rfl⟩, toUniformFun_injective⟩

instance instT2Space [T2Space E] : T2Space (VonNBounded 𝕜 X E) :=
  isUniformEmbedding_toUniformFun.isEmbedding.t2Space

instance instIsUniformAddGroup [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] :
    IsUniformAddGroup (VonNBounded 𝕜 X E) :=
  isUniformEmbedding_toUniformFun.isUniformInducing.isUniformAddGroup
    (AddMonoidHom.mk' toUniformFun fun _ _ ↦ rfl)

instance instIsTopologicalAddGroup [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] :
    IsTopologicalAddGroup (VonNBounded 𝕜 X E) :=
  inferInstance

instance instUniformContinuousConstSMul {R : Type*} [SMulZeroClass R E]
    [UniformContinuousConstSMul R E] [SMulCommClass 𝕜 R E] :
    UniformContinuousConstSMul R (VonNBounded 𝕜 X E) :=
  isUniformEmbedding_toUniformFun.isUniformInducing.uniformContinuousConstSMul fun _ _ ↦ rfl

instance instContinuousConstSMul {R : Type*} [Monoid R] [DistribMulAction R E]
    [IsUniformAddGroup E] [ContinuousConstSMul R E] [SMulCommClass 𝕜 R E] :
    ContinuousConstSMul R (VonNBounded 𝕜 X E) := by
  have : UniformContinuousConstSMul R E := uniformContinuousConstSMul_of_continuousConstSMul R E
  infer_instance

instance instContinuousSMul [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] :
    ContinuousSMul 𝕜 (VonNBounded 𝕜 X E) := by
  let φ : VonNBounded 𝕜 X E →ₗ[𝕜] (X → E) :=
    { toFun := DFunLike.coe
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact UniformFun.continuousSMul_induced_of_range_bounded 𝕜 X E (VonNBounded 𝕜 X E) φ
    isUniformEmbedding_toUniformFun.isEmbedding.isInducing fun f ↦ f.isVonNBounded_range

end UniformTopology

section UniformSeminormsBdd

variable {𝕜 X E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- For every `f : VonNBounded 𝕜 X E` and continuous seminorm `ν` on `E`, the values `ν (f x)`
are bounded above on `X`. -/
theorem bddAbove_range_seminorm (ν : Seminorm 𝕜 E) (hν : Continuous ν) (f : VonNBounded 𝕜 X E) :
    BddAbove (Set.range fun x : X ↦ ν (f x)) := by
  have hball : ν.ball 0 1 ∈ 𝓝 (0 : E) := ν.ball_mem_nhds hν one_pos
  obtain ⟨r, hr, hrb⟩ := (f.isVonNBounded_range hball).exists_pos
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm 𝕜 r
  have ha0 : a ≠ 0 := norm_pos_iff.mp (hr.trans ha)
  refine ⟨‖a‖, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hx : f x ∈ a • ν.ball 0 1 := hrb a ha.le ⟨x, rfl⟩
  rw [Seminorm.smul_ball_zero ha0, mul_one, Seminorm.mem_ball_zero] at hx
  exact hx.le

end UniformSeminormsBdd

section UniformSeminormsDef

variable {𝕜 X E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E]

/-- The uniform seminorm `f ↦ ⨆ x : X, ν (f x)` on `VonNBounded 𝕜 X E` induced by a continuous
seminorm `ν : Seminorm 𝕜 E`. -/
def uniformSeminorm (ν : Seminorm 𝕜 E) (hν : Continuous ν) :
    Seminorm 𝕜 (VonNBounded 𝕜 X E) where
  toFun f := ⨆ x : X, ν (f x)
  map_zero' := by
    simp only [zero_apply, map_zero]
    exact Real.iSup_const_zero
  add_le' f g := by
    rcases isEmpty_or_nonempty X with hE | hNE
    · simp
    · refine ciSup_le fun x ↦ ?_
      have h1 : ν (f x) ≤ ⨆ y : X, ν (f y) := le_ciSup (bddAbove_range_seminorm ν hν f) x
      have h2 : ν (g x) ≤ ⨆ y : X, ν (g y) := le_ciSup (bddAbove_range_seminorm ν hν g) x
      exact (map_add_le_add ν (f x) (g x)).trans (add_le_add h1 h2)
  neg' f := by
    simp only [neg_apply, map_neg_eq_map]
  smul' c f := by
    simp only [smul_apply, map_smul_eq_mul]
    rw [← Real.mul_iSup_of_nonneg (norm_nonneg c)]

/-- Definitional formula for `uniformSeminorm`. -/
theorem uniformSeminorm_def (ν : Seminorm 𝕜 E) (hν : Continuous ν) :
    (uniformSeminorm (X := X) ν hν : VonNBounded 𝕜 X E → ℝ) = fun f ↦ ⨆ x : X, ν (f x) := rfl

@[simp, grind =]
theorem uniformSeminorm_apply (ν : Seminorm 𝕜 E) (hν : Continuous ν) (f : VonNBounded 𝕜 X E) :
    uniformSeminorm ν hν f = ⨆ x : X, ν (f x) := rfl

/-- `uniformSeminorm ν hν f` is always nonnegative. -/
theorem uniformSeminorm_nonneg (ν : Seminorm 𝕜 E) (hν : Continuous ν) (f : VonNBounded 𝕜 X E) :
    0 ≤ uniformSeminorm ν hν f :=
  apply_nonneg (uniformSeminorm ν hν) f

/-- Pointwise bound `ν (f x) ≤ uniformSeminorm ν hν f`. -/
theorem apply_le_uniformSeminorm {ν : Seminorm 𝕜 E} (hν : Continuous ν) (f : VonNBounded 𝕜 X E)
    (x : X) : ν (f x) ≤ uniformSeminorm ν hν f :=
  le_ciSup (bddAbove_range_seminorm ν hν f) x

/-- Closed-ball characterization of `uniformSeminorm` for `0 ≤ C`. -/
theorem uniformSeminorm_le_iff {ν : Seminorm 𝕜 E} (hν : Continuous ν) {f : VonNBounded 𝕜 X E}
    {C : ℝ} (hC : 0 ≤ C) : uniformSeminorm ν hν f ≤ C ↔ ∀ x : X, ν (f x) ≤ C := by
  constructor
  · intro h x
    exact (apply_le_uniformSeminorm hν f x).trans h
  · intro h
    rcases isEmpty_or_nonempty X with hE | hNE
    · simpa [uniformSeminorm_apply] using hC
    · exact ciSup_le h

end UniformSeminormsDef

section UniformSeminormsTopology

variable {𝕜 X E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]

/-- Continuity of `uniformSeminorm ν hν` on `VonNBounded 𝕜 X E`. -/
@[fun_prop]
theorem continuous_uniformSeminorm (ν : Seminorm 𝕜 E) (hν : Continuous ν) :
    Continuous (uniformSeminorm (X := X) ν hν) := by
  refine Seminorm.continuous_of_forall fun r hr ↦ ?_
  have hmem : {f : VonNBounded 𝕜 X E | ∀ x : X, f x ∈ ν.ball 0 (r / 2)} ∈
      𝓝 (0 : VonNBounded 𝕜 X E) := by
    rw [isUniformEmbedding_toUniformFun.isEmbedding.isInducing.nhds_eq_comap]
    exact Filter.mem_comap.mpr ⟨{g : X →ᵤ E | ∀ x : X, UniformFun.toFun g x ∈ ν.ball 0 (r / 2)},
      UniformFun.hasBasis_nhds_zero.mem_of_mem (ν.ball_mem_nhds hν (half_pos hr)),
      fun f hf x ↦ hf x⟩
  refine Filter.mem_of_superset hmem fun f hf ↦ ?_
  rw [Seminorm.mem_ball_zero]
  have hle : uniformSeminorm ν hν f ≤ r / 2 :=
    (uniformSeminorm_le_iff hν (half_pos hr).le).mpr fun x ↦ by
      have hx := hf x
      rw [Seminorm.mem_ball_zero] at hx
      exact hx.le
  exact lt_of_le_of_lt hle (half_lt_self hr)

/-- **Generating seminorm family for `VonNBounded 𝕜 X E`**: if `p : SeminormFamily 𝕜 E ι` generates
the topology of `E` (`WithSeminorms p`), then `i ↦ uniformSeminorm (p i) _` generates the uniform
convergence topology on `VonNBounded 𝕜 X E`. -/
theorem withSeminorms {ι : Type*} {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) :
    WithSeminorms (fun i : ι ↦ uniformSeminorm (X := X) (p i) (hp.continuous_seminorm i)) := by
  classical
  let q : SeminormFamily 𝕜 (VonNBounded 𝕜 X E) ι :=
    fun i ↦ uniformSeminorm (p i) (hp.continuous_seminorm i)
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun i ↦ ?_
    rw [← Filter.tendsto_iff_comap]
    exact (continuous_uniformSeminorm (p i) (hp.continuous_seminorm i)).tendsto' 0 0 (map_zero _)
  · intro U hU
    have hbasis : (𝓝 (0 : VonNBounded 𝕜 X E)).HasBasis (fun sr : Finset ι × ℝ ↦ 0 < sr.2)
        fun sr ↦ {f : VonNBounded 𝕜 X E | ∀ x : X, f x ∈ (sr.1.sup p).ball 0 sr.2} := by
      rw [isUniformEmbedding_toUniformFun.isEmbedding.isInducing.nhds_eq_comap]
      exact (UniformFun.hasBasis_nhds_zero_of_basis hp.hasBasis_zero_ball).comap toUniformFun
    obtain ⟨⟨s, r⟩, hr, hsub⟩ := hbasis.mem_iff.mp hU
    have hmem : (s.sup q).ball 0 r ∈ ⨅ i, (𝓝 0).comap (q i) := by
      rw [← q.filter_eq_iInf]
      exact q.moduleFilterBasis.toFilterBasis.mem_filter_of_mem (q.basisSets_mem s hr)
    refine Filter.mem_of_superset hmem fun f hf ↦ hsub fun x ↦ ?_
    rw [Seminorm.mem_ball_zero] at hf ⊢
    refine Seminorm.finset_sup_apply_lt hr fun i hi ↦ ?_
    have hle : q i f ≤ (s.sup q) f := (Finset.le_sup (f := q) hi) f
    exact (apply_le_uniformSeminorm (hp.continuous_seminorm i) f x).trans_lt (hle.trans_lt hf)

/-- `VonNBounded 𝕜 X E` is polynormable over `𝕜` whenever `E` is polynormable over `𝕜`. -/
theorem polynormableSpace [PolynormableSpace 𝕜 E] :
    PolynormableSpace 𝕜 (VonNBounded 𝕜 X E) :=
  (withSeminorms (X := X) (PolynormableSpace.withSeminorms 𝕜 E)).toPolynormableSpace

/-- `VonNBounded 𝕜 X E` is locally convex over `ℝ` whenever `E` is polynormable over `𝕜`
(with `[NormedSpace ℝ 𝕜] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]`). -/
theorem locallyConvexSpace [NormedSpace ℝ 𝕜] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [ContinuousConstSMul ℝ E] [SMulCommClass 𝕜 ℝ E] [PolynormableSpace 𝕜 E] :
    LocallyConvexSpace ℝ (VonNBounded 𝕜 X E) :=
  (withSeminorms (X := X) (PolynormableSpace.withSeminorms 𝕜 E)).toLocallyConvexSpace

end UniformSeminormsTopology

section Completeness

variable {𝕜 X E : Type*} [NormedField 𝕜] [TopologicalSpace X] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]

/-- The image of `VonNBounded 𝕜 X E` in `X →ᵤ E` is closed: uniform limits of continuous
von Neumann bounded functions are continuous and von Neumann bounded. -/
theorem isClosed_range_toUniformFun :
    IsClosed (Set.range (toUniformFun : VonNBounded 𝕜 X E → X →ᵤ E)) := by
  refine isClosed_iff_forall_filter.mpr fun g 𝓕 h𝓕 hmem hlim ↦ ?_
  have hcont : Continuous (UniformFun.toFun g) := by
    have hcl : IsClosed {f : X →ᵤ E | Continuous (UniformFun.toFun f)} :=
      UniformFun.isClosed_setOfPred_continuous X
    refine hcl.mem_of_tendsto hlim ?_
    have hrange : Set.range (toUniformFun : VonNBounded 𝕜 X E → X →ᵤ E) ∈ 𝓕 :=
      Filter.le_principal_iff.mp hmem
    filter_upwards [hrange] with h hh
    rcases hh with ⟨f, rfl⟩
    exact f.continuous
  have hbd : Bornology.IsVonNBounded 𝕜 (Set.range (UniformFun.toFun g)) := by
    by_cases hnt : ∃ c : 𝕜, 1 < ‖c‖
    · let : NontriviallyNormedField 𝕜 := ⟨hnt⟩
      intro U hU
      obtain ⟨V, hVo, hV0, hVV⟩ := exists_open_nhds_zero_add_subset hU
      have hVnhds : V ∈ 𝓝 (0 : E) := hVo.mem_nhds hV0
      obtain ⟨W, ⟨hWnhds, hWbal⟩, hWV⟩ := (nhds_basis_balanced 𝕜 E).mem_iff.mp hVnhds
      have hW_ent : {p : E × E | p.1 - p.2 ∈ W} ∈ 𝓤 E := by
        rw [uniformity_eq_comap_nhds_zero_swapped E]
        exact Filter.mem_comap.mpr ⟨W, hWnhds, fun _ hp ↦ hp⟩
      have hnhds_g : {h : X →ᵤ E | ∀ x : X, UniformFun.toFun g x - UniformFun.toFun h x ∈ W} ∈
          𝓝 g :=
        (UniformFun.hasBasis_nhds X E g).mem_of_mem hW_ent
      have hrange : Set.range (toUniformFun : VonNBounded 𝕜 X E → X →ᵤ E) ∈ 𝓕 :=
        Filter.le_principal_iff.mp hmem
      obtain ⟨h0, ⟨f, rfl⟩, hgf⟩ := h𝓕.nonempty_of_mem (Filter.inter_mem hrange (hlim hnhds_g))
      have hsub : Set.range (UniformFun.toFun g) ⊆ W + Set.range f := by
        rintro _ ⟨x, rfl⟩
        exact ⟨UniformFun.toFun g x - f x, hgf x, f x, ⟨x, rfl⟩, sub_add_cancel _ _⟩
      have hW_abs : Absorbs 𝕜 V W := hWbal.absorbs_self.mono_left hWV
      have hf_abs : Absorbs 𝕜 V (Set.range f) := f.isVonNBounded_range hVnhds
      exact (hW_abs.add hf_abs).mono hVV hsub
    · have : BoundedSpace 𝕜 := ⟨Metric.isBounded_iff.mpr ⟨1, by simp_all [dist_eq_norm]⟩⟩
      exact Bornology.IsVonNBounded.of_boundedSpace
  exact ⟨⟨⟨UniformFun.toFun g, hcont⟩, hbd⟩, rfl⟩

/-- **Completeness of `VonNBounded 𝕜 X E`**: whenever `E` is complete, `VonNBounded 𝕜 X E` is
complete with respect to the uniformity of uniform convergence. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (VonNBounded 𝕜 X E) :=
  (completeSpace_iff_isComplete_range isUniformEmbedding_toUniformFun.isUniformInducing).mpr
    isClosed_range_toUniformFun.isComplete

/-- **Quasi-completeness of `VonNBounded 𝕜 X E`**: whenever `E` is Hausdorff and quasi-complete,
`VonNBounded 𝕜 X E` is quasi-complete. -/
instance instQuasiCompleteSpace [UniformContinuousConstSMul 𝕜 E] [T2Space E]
    [QuasiCompleteSpace 𝕜 E] : QuasiCompleteSpace 𝕜 (VonNBounded 𝕜 X E) where
  quasiComplete S hS hSc := by
    intro 𝓕 h𝓕 h𝓕S
    let ι : E → UniformSpace.Completion E := (↑)
    have hι_emb := UniformSpace.Completion.isUniformEmbedding_coe E
    let Φ : VonNBounded 𝕜 X E → (X →ᵤ UniformSpace.Completion E) := fun f ↦ UniformFun.ofFun (ι ∘ f)
    have hΦ_emb : IsUniformEmbedding Φ :=
      (UniformFun.postcomp_isUniformEmbedding hι_emb).comp isUniformEmbedding_toUniformFun
    obtain ⟨gHat, hgHat⟩ := CompleteSpace.complete (h𝓕.map hΦ_emb.uniformContinuous)
    have hmem_range : ∀ x : X, ∃ y : E, ι y = UniformFun.toFun gHat x := fun x ↦ by
      let evx : VonNBounded 𝕜 X E →L[𝕜] E :=
        { toFun f := f x, map_add' _ _ := rfl, map_smul' _ _ := rfl
          cont := (UniformFun.uniformContinuous_eval E x).continuous.comp
            isUniformEmbedding_toUniformFun.isEmbedding.continuous }
      exact exists_completion_coe_eq_of_isVonNBounded hS h𝓕.1 h𝓕S evx <| by
        have h1 := ((UniformFun.uniformContinuous_eval (UniformSpace.Completion E) x).continuous
          |>.tendsto gHat).mono_left hgHat
        have h2 : Tendsto (fun f : VonNBounded 𝕜 X E ↦ (f x : UniformSpace.Completion E)) 𝓕
            (𝓝 (UniformFun.toFun gHat x)) := by
          simpa only [Filter.tendsto_map'_iff, Function.comp_def, Φ, UniformFun.toFun_ofFun,
            Function.eval, ι] using h1
        exact h2
    choose g hg using hmem_range
    have hg_unif : Tendsto toUniformFun 𝓕 (𝓝 (UniformFun.ofFun g)) := by
      have hpost := UniformFun.postcomp_isUniformEmbedding (α := X) hι_emb
      rw [hpost.isEmbedding.isInducing.tendsto_nhds_iff]
      have heq : (UniformFun.ofFun ∘ (ι ∘ ·) ∘ UniformFun.toFun) (UniformFun.ofFun g) = gHat :=
        UniformFun.toFun.injective (funext hg)
      rw [heq]
      exact hgHat
    have : 𝓕.NeBot := h𝓕.1
    obtain ⟨gB, hgB⟩ := isClosed_range_toUniformFun.mem_of_tendsto hg_unif
      (Filter.Eventually.of_forall fun f ↦ ⟨f, rfl⟩)
    have h𝓕_lim : 𝓕 ≤ 𝓝 gB := by
      rw [isUniformEmbedding_toUniformFun.isEmbedding.isInducing.nhds_eq_comap,
        ← Filter.map_le_iff_le_comap, hgB]
      exact hg_unif
    exact ⟨gB, hSc.mem_of_tendsto h𝓕_lim (Filter.le_principal_iff.mp h𝓕S), h𝓕_lim⟩

end Completeness

section Frechet

/-- **Fréchet structure on `VonNBounded 𝕜 X E`**: if `E` is a Fréchet space over a nontrivially
normed field `𝕜`, then `VonNBounded 𝕜 X E` is a Fréchet space over `𝕜`. -/
theorem isFrechetSpace {𝕜 X E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [hE : IsFrechetSpace 𝕜 E] : IsFrechetSpace 𝕜 (VonNBounded 𝕜 X E) := by
  have : T2Space E := hE.t2Space
  have : CompleteSpace E := hE.completeSpace
  obtain ⟨p, _, hp⟩ := hE.exists_monotone_nat
  exact IsFrechetSpace.of_withSeminorms (withSeminorms (X := X) hp)

end Frechet

section MorphismsAndEquiv

/-- Canonical continuous `𝕜`-linear inclusion `VonNBounded 𝕜 X E →L[𝕜] C(X, E)` (since uniform
convergence is finer than compact convergence). -/
def toContinuousMapCLM (𝕜 X E : Type*) [NormedField 𝕜] [TopologicalSpace X]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] :
    VonNBounded 𝕜 X E →L[𝕜] C(X, E) where
  toFun f := f.toContinuousMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    have hind := ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact
      (α := X) (β := E) |>.isEmbedding.isInducing
    rw [hind.continuous_iff]
    exact (UniformOnFun.uniformContinuous_ofUniformFun (α := X) E {K | IsCompact K}).continuous.comp
      isUniformEmbedding_toUniformFun.isEmbedding.continuous

@[simp]
theorem toContinuousMapCLM_apply {𝕜 X E : Type*} [NormedField 𝕜] [TopologicalSpace X]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
    (f : VonNBounded 𝕜 X E) : toContinuousMapCLM 𝕜 X E f = f.toContinuousMap := rfl

/-- For a normed space `F` over a nontrivially normed field `𝕜`, `VonNBounded 𝕜 X F` is
canonically continuously linearly equivalent to `X →ᵇ F` (`BoundedContinuousFunction X F`). -/
def equivBoundedContinuousFunction (𝕜 X F : Type*) [NontriviallyNormedField 𝕜]
    [TopologicalSpace X] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] :
    VonNBounded 𝕜 X F ≃L[𝕜] (X →ᵇ F) where
  toFun f := ⟨f.toContinuousMap,
    Metric.isBounded_range_iff.mp ((NormedSpace.isVonNBounded_iff 𝕜).mp f.isVonNBounded_range)⟩
  invFun f := ⟨f.toContinuousMap,
    (NormedSpace.isVonNBounded_iff 𝕜).mpr (Metric.isBounded_range_iff.mpr f.bounded)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by
    rw [BoundedContinuousFunction.isInducing_coeFn.continuous_iff]
    exact isUniformEmbedding_toUniformFun.isEmbedding.continuous
  continuous_invFun := by
    rw [isUniformEmbedding_toUniformFun.isEmbedding.isInducing.continuous_iff]
    exact BoundedContinuousFunction.isInducing_coeFn.continuous

@[simp]
theorem equivBoundedContinuousFunction_apply {𝕜 X F : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace X] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : VonNBounded 𝕜 X F) (x : X) :
    equivBoundedContinuousFunction 𝕜 X F f x = f x := rfl

@[simp]
theorem equivBoundedContinuousFunction_symm_apply {𝕜 X F : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace X] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]
    (f : X →ᵇ F) (x : X) :
    (equivBoundedContinuousFunction 𝕜 X F).symm f x = f x := rfl

end MorphismsAndEquiv

end VonNBounded

end ContinuousMap

namespace ContinuousMapSupportedIn

section ToVonNBoundedDef

/-- For a compact set `K : Compacts X`, every `f : ContinuousMapSupportedIn X K E` has von Neumann
bounded range (as a subset of `f '' K ∪ {0}`), yielding a canonical continuous linear map
`ContinuousMapSupportedIn X K E →L[𝕜] ContinuousMap.VonNBounded 𝕜 X E`. -/
def toVonNBounded (𝕜 : Type*) [NormedField 𝕜] {X E : Type*} [TopologicalSpace X]
    (K : Compacts X) [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul 𝕜 E] :
    ContinuousMapSupportedIn X (K : Set X) E →L[𝕜] ContinuousMap.VonNBounded 𝕜 X E where
  toFun f := ⟨f.toContinuousMap, by
    have hcomp : IsCompact (f '' (K : Set X) ∪ {0}) :=
      (K.isCompact.image f.continuous).union isCompact_singleton
    refine (hcomp.isVonNBounded 𝕜).subset ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ (K : Set X)
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr (by simp [f.apply_eq_zero_of_notMem hx])⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    have hind := ContinuousMap.VonNBounded.isUniformEmbedding_toUniformFun
      (𝕜 := 𝕜) (X := X) (E := E) |>.isEmbedding.isInducing
    rw [hind.continuous_iff]
    refine UniformContinuous.continuous ?_
    rw [UniformContinuous, isUniformEmbedding_toContinuousMap.comap_uniformity.symm,
      (ContinuousMap.hasBasis_compactConvergenceUniformity.comap _).tendsto_iff
        (UniformFun.hasBasis_uniformity X E)]
    intro V hV
    refine ⟨((K : Set X), V), ⟨K.isCompact, hV⟩, fun ⟨f, g⟩ hfg x ↦ ?_⟩
    by_cases hx : x ∈ (K : Set X)
    · exact hfg x hx
    · change (f x, g x) ∈ V
      rw [f.apply_eq_zero_of_notMem hx, g.apply_eq_zero_of_notMem hx]
      exact refl_mem_uniformity hV

end ToVonNBoundedDef

section ToVonNBoundedProps

variable {𝕜 X E : Type*} [NormedField 𝕜] [TopologicalSpace X] [AddCommGroup E] [Module 𝕜 E]
  [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]

@[simp]
theorem toVonNBounded_apply (K : Compacts X) (f : ContinuousMapSupportedIn X (K : Set X) E)
    (x : X) : toVonNBounded 𝕜 K f x = f x := rfl

/-- For compact `K : Compacts X`, `toVonNBounded 𝕜 K` is a uniform embedding. -/
theorem isUniformEmbedding_toVonNBounded (K : Compacts X) :
    IsUniformEmbedding (toVonNBounded 𝕜 K (E := E)) := by
  refine ⟨⟨le_antisymm ?_ ?_⟩, fun f g hfg ↦ ext fun x ↦
    congrArg (fun h : ContinuousMap.VonNBounded 𝕜 X E ↦ h x) hfg⟩
  · rw [isUniformEmbedding_toContinuousMap.comap_uniformity.symm,
      ContinuousMap.VonNBounded.isUniformEmbedding_toUniformFun.comap_uniformity.symm,
      Filter.comap_comap,
      (UniformFun.hasBasis_uniformity X E |>.comap _).le_basis_iff
        (ContinuousMap.hasBasis_compactConvergenceUniformity.comap _)]
    rintro ⟨L, V⟩ ⟨_, hV⟩
    exact ⟨V, hV, fun ⟨f, g⟩ hfg x _ ↦ hfg x⟩
  · rw [isUniformEmbedding_toContinuousMap.comap_uniformity.symm,
      ContinuousMap.VonNBounded.isUniformEmbedding_toUniformFun.comap_uniformity.symm,
      Filter.comap_comap,
      (ContinuousMap.hasBasis_compactConvergenceUniformity.comap _).le_basis_iff
        (UniformFun.hasBasis_uniformity X E |>.comap _)]
    intro V hV
    refine ⟨((K : Set X), V), ⟨K.isCompact, hV⟩, fun ⟨f, g⟩ hfg x ↦ ?_⟩
    by_cases hx : x ∈ (K : Set X)
    · exact hfg x hx
    · change (f x, g x) ∈ V
      rw [f.apply_eq_zero_of_notMem hx, g.apply_eq_zero_of_notMem hx]
      exact refl_mem_uniformity hV

/-- For compact `K : Compacts X` and `T1Space E`, `toVonNBounded 𝕜 K` has closed range in
`ContinuousMap.VonNBounded 𝕜 X E`. -/
theorem isClosed_range_toVonNBounded [T1Space E] (K : Compacts X) :
    IsClosed (Set.range (toVonNBounded 𝕜 K (E := E))) := by
  have hrange : Set.range (toVonNBounded 𝕜 K (E := E)) =
      ⋂ x ∈ (K : Set X)ᶜ, {f : ContinuousMap.VonNBounded 𝕜 X E | f x = 0} := by
    ext f
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g, rfl⟩ x hx
      exact g.apply_eq_zero_of_notMem hx
    · intro hf
      exact ⟨⟨f.toContinuousMap, hf⟩, by ext x; rfl⟩
  rw [hrange]
  exact isClosed_biInter fun x _ ↦
    isClosed_singleton.preimage
      ((UniformFun.uniformContinuous_eval E x).continuous.comp
        ContinuousMap.VonNBounded.isUniformEmbedding_toUniformFun.isEmbedding.continuous)

end ToVonNBoundedProps

end ContinuousMapSupportedIn

/-! ### Section 4: Locally convex `C₀(X, E)` with uniform convergence and density of `C_c(X, E)` -/

namespace ZeroAtInftyContinuousMap

/-- Type synonym for `C₀(X, E)` endowed with the uniformity and topology of uniform convergence
pulled back from `UniformFun X E` (`X →ᵤ E`), suitable for arbitrary locally convex targets `E`. -/
def Uniform (X E : Type*) [TopologicalSpace X] [TopologicalSpace E] [Zero E] :=
  C₀(X, E)

namespace Uniform

section Basics

variable {X E : Type*} [TopologicalSpace X]

/-- Identity equivalence `C₀(X, E) ≃ ZeroAtInftyContinuousMap.Uniform X E`. -/
def ofZeroAtInfty [TopologicalSpace E] [Zero E] : C₀(X, E) ≃ Uniform X E := Equiv.refl _

instance instFunLike [TopologicalSpace E] [Zero E] : FunLike (Uniform X E) X E :=
  inferInstanceAs (FunLike C₀(X, E) X E)

instance instZeroAtInftyContinuousMapClass [TopologicalSpace E] [Zero E] :
    ZeroAtInftyContinuousMapClass (Uniform X E) X E :=
  inferInstanceAs (ZeroAtInftyContinuousMapClass C₀(X, E) X E)

@[ext]
theorem ext [TopologicalSpace E] [Zero E] {f g : Uniform X E} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

instance instZero [TopologicalSpace E] [Zero E] : Zero (Uniform X E) :=
  inferInstanceAs (Zero C₀(X, E))

instance instInhabited [TopologicalSpace E] [Zero E] : Inhabited (Uniform X E) := ⟨0⟩

instance instAddCommGroup [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E] :
    AddCommGroup (Uniform X E) :=
  inferInstanceAs (AddCommGroup C₀(X, E))

instance instModule {R : Type*} [Semiring R] [TopologicalSpace E] [AddCommGroup E]
    [IsTopologicalAddGroup E] [Module R E] [ContinuousConstSMul R E] :
    Module R (Uniform X E) :=
  inferInstanceAs (Module R C₀(X, E))

instance instIsScalarTower {R S : Type*} [SMul R S] [Semiring R] [Semiring S]
    [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E] [Module R E] [Module S E]
    [ContinuousConstSMul R E] [ContinuousConstSMul S E] [IsScalarTower R S E] :
    IsScalarTower R S (Uniform X E) :=
  inferInstanceAs (IsScalarTower R S C₀(X, E))

/-- Coercion from `ZeroAtInftyContinuousMap.Uniform X E` to `X →ᵤ E`. -/
def toUniformFun [TopologicalSpace E] [Zero E] (f : Uniform X E) : X →ᵤ E :=
  UniformFun.ofFun f

@[simp]
theorem toFun_toUniformFun [TopologicalSpace E] [Zero E] (f : Uniform X E) :
    UniformFun.toFun (toUniformFun f) = f := rfl

theorem toUniformFun_injective [TopologicalSpace E] [Zero E] :
    Function.Injective (toUniformFun : Uniform X E → X →ᵤ E) :=
  fun _ _ h ↦ ext fun x ↦ congrArg (fun g : X →ᵤ E ↦ UniformFun.toFun g x) h

/-- Uniform structure of uniform convergence on `ZeroAtInftyContinuousMap.Uniform X E`, pulled back
from `X →ᵤ E`. -/
instance instUniformSpace [UniformSpace E] [Zero E] : UniformSpace (Uniform X E) :=
  UniformSpace.comap toUniformFun inferInstance

theorem isUniformEmbedding_toUniformFun [UniformSpace E] [Zero E] :
    IsUniformEmbedding (toUniformFun : Uniform X E → X →ᵤ E) :=
  ⟨⟨rfl⟩, toUniformFun_injective⟩

instance instT2Space [UniformSpace E] [T2Space E] [Zero E] : T2Space (Uniform X E) :=
  isUniformEmbedding_toUniformFun.isEmbedding.t2Space

instance instIsUniformAddGroup [UniformSpace E] [AddCommGroup E] [IsUniformAddGroup E] :
    IsUniformAddGroup (Uniform X E) :=
  isUniformEmbedding_toUniformFun.isUniformInducing.isUniformAddGroup
    (AddMonoidHom.mk' toUniformFun fun _ _ ↦ rfl)

instance instUniformContinuousConstSMul {R : Type*} [Semiring R] [UniformSpace E]
    [AddCommGroup E] [IsUniformAddGroup E] [Module R E] [UniformContinuousConstSMul R E] :
    UniformContinuousConstSMul R (Uniform X E) :=
  isUniformEmbedding_toUniformFun.isUniformInducing.uniformContinuousConstSMul fun _ _ ↦ rfl

/-- The image of `ZeroAtInftyContinuousMap.Uniform X E` in `X →ᵤ E` is closed whenever `E` is a
uniform additive group: a uniform limit of continuous functions vanishing at infinity is continuous
and vanishes at infinity. -/
theorem isClosed_range_toUniformFun [UniformSpace E] [AddCommGroup E] [IsUniformAddGroup E] :
    IsClosed (Set.range (toUniformFun : Uniform X E → X →ᵤ E)) := by
  refine isClosed_iff_forall_filter.mpr fun g 𝓕 h𝓕 hmem hlim ↦ ?_
  have hcont : Continuous (UniformFun.toFun g) := by
    have hcl : IsClosed {f : X →ᵤ E | Continuous (UniformFun.toFun f)} :=
      UniformFun.isClosed_setOfPred_continuous X
    refine hcl.mem_of_tendsto hlim ?_
    have hrange : Set.range (toUniformFun : Uniform X E → X →ᵤ E) ∈ 𝓕 :=
      Filter.le_principal_iff.mp hmem
    filter_upwards [hrange] with h hh
    rcases hh with ⟨f, rfl⟩
    exact map_continuous f
  have hzero : Tendsto (UniformFun.toFun g) (cocompact X) (𝓝 (0 : E)) := by
    rw [Filter.tendsto_def]
    intro U hU
    obtain ⟨V, hVo, hV0, hVV⟩ := exists_open_nhds_zero_add_subset hU
    have hVnhds : V ∈ 𝓝 (0 : E) := hVo.mem_nhds hV0
    have hV_ent : {p : E × E | p.1 - p.2 ∈ V} ∈ 𝓤 E := by
      rw [uniformity_eq_comap_nhds_zero_swapped E]
      exact Filter.mem_comap.mpr ⟨V, hVnhds, fun _ hp ↦ hp⟩
    have hnhds_g : {h : X →ᵤ E | ∀ x : X, UniformFun.toFun g x - UniformFun.toFun h x ∈ V} ∈
        𝓝 g :=
      (UniformFun.hasBasis_nhds X E g).mem_of_mem hV_ent
    have hrange : Set.range (toUniformFun : Uniform X E → X →ᵤ E) ∈ 𝓕 :=
      Filter.le_principal_iff.mp hmem
    obtain ⟨_, ⟨f, rfl⟩, hgf⟩ := h𝓕.nonempty_of_mem (Filter.inter_mem hrange (hlim hnhds_g))
    have hf_ev : f ⁻¹' V ∈ cocompact X :=
      (ZeroAtInftyContinuousMapClass.zero_at_infty f).eventually hVnhds
    refine Filter.mem_of_superset hf_ev fun x hfx ↦ ?_
    have hsum : (UniformFun.toFun g x - f x) + f x = UniformFun.toFun g x :=
      sub_add_cancel (UniformFun.toFun g x) (f x)
    change UniformFun.toFun g x ∈ U
    rw [← hsum]
    exact hVV (Set.add_mem_add (hgf x) hfx)
  exact ⟨ofZeroAtInfty ⟨⟨UniformFun.toFun g, hcont⟩, hzero⟩, rfl⟩

/-- **Completeness of `ZeroAtInftyContinuousMap.Uniform X E`**: complete whenever `E` is a complete
uniform additive group. -/
instance instCompleteSpace [UniformSpace E] [AddCommGroup E] [IsUniformAddGroup E]
    [CompleteSpace E] : CompleteSpace (Uniform X E) :=
  (completeSpace_iff_isComplete_range isUniformEmbedding_toUniformFun.isUniformInducing).mpr
    isClosed_range_toUniformFun.isComplete

end Basics

section ToVonNBoundedDef

/-- Canonical continuous `𝕜`-linear inclusion
`ZeroAtInftyContinuousMap.Uniform X E →L[𝕜] ContinuousMap.VonNBounded 𝕜 X E`. -/
def toVonNBoundedCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜] {X E : Type*} [TopologicalSpace X]
    [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E] :
    Uniform X E →L[𝕜] ContinuousMap.VonNBounded 𝕜 X E where
  toFun f := ⟨(ofZeroAtInfty.symm f).toContinuousMap, (ofZeroAtInfty.symm f).isVonNBounded_range⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    have hind := ContinuousMap.VonNBounded.isUniformEmbedding_toUniformFun
      (𝕜 := 𝕜) (X := X) (E := E) |>.isEmbedding.isInducing
    rw [hind.continuous_iff]
    exact isUniformEmbedding_toUniformFun.isEmbedding.continuous

end ToVonNBoundedDef

section EmbeddingIntoVonNBounded

variable {𝕜 X E : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace X]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]

@[simp]
theorem toVonNBoundedCLM_apply (f : Uniform X E) (x : X) :
    toVonNBoundedCLM 𝕜 f x = f x := rfl

/-- `toVonNBoundedCLM 𝕜` is a uniform embedding of `ZeroAtInftyContinuousMap.Uniform X E` into
`ContinuousMap.VonNBounded 𝕜 X E`. -/
theorem isUniformEmbedding_toVonNBoundedCLM :
    IsUniformEmbedding (toVonNBoundedCLM 𝕜 (X := X) (E := E)) :=
  ContinuousMap.VonNBounded.isUniformEmbedding_toUniformFun.of_comp_iff.mp
    isUniformEmbedding_toUniformFun

/-- The image of `ZeroAtInftyContinuousMap.Uniform X E` in `ContinuousMap.VonNBounded 𝕜 X E` is
closed: a uniform limit of functions vanishing at infinity vanishes at infinity. -/
theorem isClosed_range_toVonNBoundedCLM :
    IsClosed (Set.range (toVonNBoundedCLM 𝕜 (X := X) (E := E))) := by
  have hpre : Set.range (toVonNBoundedCLM 𝕜 (X := X) (E := E)) =
      ContinuousMap.VonNBounded.toUniformFun ⁻¹'
        Set.range (toUniformFun : Uniform X E → X →ᵤ E) := by
    ext f
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, hg⟩
      refine ⟨g, ContinuousMap.VonNBounded.ext fun x ↦ ?_⟩
      exact congrArg (fun h : X →ᵤ E ↦ UniformFun.toFun h x) hg
  rw [hpre]
  exact isClosed_range_toUniformFun.preimage
    ContinuousMap.VonNBounded.isUniformEmbedding_toUniformFun.isEmbedding.continuous

instance instContinuousSMul : ContinuousSMul 𝕜 (Uniform X E) :=
  (isUniformEmbedding_toVonNBoundedCLM (𝕜 := 𝕜)).isEmbedding.isInducing.continuousSMul
    (f := id) continuous_id rfl

/-- **Generating seminorms on `ZeroAtInftyContinuousMap.Uniform X E`**: pulled back from the
uniform seminorms on `ContinuousMap.VonNBounded 𝕜 X E`. -/
theorem withSeminorms {ι : Type*} {p : SeminormFamily 𝕜 E ι} (hp : WithSeminorms p) :
    WithSeminorms (fun i : ι ↦
      (ContinuousMap.VonNBounded.uniformSeminorm (X := X) (p i) (hp.continuous_seminorm i)).comp
        (toVonNBoundedCLM 𝕜 (X := X) (E := E)).toLinearMap) :=
  isUniformEmbedding_toVonNBoundedCLM.isEmbedding.isInducing.withSeminorms
    (ContinuousMap.VonNBounded.withSeminorms hp)

/-- `ZeroAtInftyContinuousMap.Uniform X E` is polynormable over `𝕜` whenever `E` is polynormable.
-/
theorem polynormableSpace [PolynormableSpace 𝕜 E] : PolynormableSpace 𝕜 (Uniform X E) :=
  (withSeminorms (𝕜 := 𝕜) (PolynormableSpace.withSeminorms 𝕜 E)).toPolynormableSpace

/-- `ZeroAtInftyContinuousMap.Uniform X E` is locally convex over `ℝ` whenever `E` is polynormable
over `𝕜`. -/
theorem locallyConvexSpace [NormedSpace ℝ 𝕜] [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [ContinuousConstSMul ℝ E] [PolynormableSpace 𝕜 E] :
    LocallyConvexSpace ℝ (Uniform X E) :=
  (withSeminorms (𝕜 := 𝕜) (PolynormableSpace.withSeminorms 𝕜 E)).toLocallyConvexSpace

/-- **Quasi-completeness of `ZeroAtInftyContinuousMap.Uniform X E`**: quasi-complete whenever `E`
is Hausdorff and quasi-complete. -/
instance instQuasiCompleteSpace [UniformContinuousConstSMul 𝕜 E] [T2Space E]
    [QuasiCompleteSpace 𝕜 E] : QuasiCompleteSpace 𝕜 (Uniform X E) :=
  QuasiCompleteSpace.of_isUniformEmbedding_isClosed_range (toVonNBoundedCLM 𝕜)
    isUniformEmbedding_toVonNBoundedCLM isClosed_range_toVonNBoundedCLM

/-- **Fréchet structure on `ZeroAtInftyContinuousMap.Uniform X E`**: Fréchet whenever `E` is a
Fréchet space over `𝕜`. -/
theorem isFrechetSpace [hE : IsFrechetSpace 𝕜 E] : IsFrechetSpace 𝕜 (Uniform X E) := by
  have : T2Space E := hE.t2Space
  have : CompleteSpace E := hE.completeSpace
  obtain ⟨p, _, hp⟩ := hE.exists_monotone_nat
  exact IsFrechetSpace.of_withSeminorms (withSeminorms (𝕜 := 𝕜) hp)

end EmbeddingIntoVonNBounded

end Uniform

end ZeroAtInftyContinuousMap

namespace CompactlySupportedContinuousMap

/-- Canonical map `C_c(X, E) → ZeroAtInftyContinuousMap.Uniform X E`. -/
def toUniformZeroAtInfty {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] [Zero E]
    (f : C_c(X, E)) : ZeroAtInftyContinuousMap.Uniform X E :=
  ZeroAtInftyContinuousMap.Uniform.ofZeroAtInfty (toZeroAtInfty f)

@[simp]
theorem toUniformZeroAtInfty_apply {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [Zero E] (f : C_c(X, E)) (x : X) : toUniformZeroAtInfty f x = f x := rfl

/-- **Density of `C_c(X, E)` in `C₀(X, E)` with uniform convergence**: on a locally compact
Hausdorff space `X` and a real uniform topological vector space `E`, the compactly supported
continuous functions are uniformly dense in `ZeroAtInftyContinuousMap.Uniform X E`. -/
theorem denseRange_toUniformZeroAtInfty {X E : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℝ E] :
    DenseRange (toUniformZeroAtInfty (X := X) (E := E)) := by
  rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
  intro f
  rw [mem_closure_iff_nhds]
  intro U hU
  have hind :=
    ZeroAtInftyContinuousMap.Uniform.isUniformEmbedding_toUniformFun (X := X) (E := E)
      |>.isEmbedding.isInducing
  have hbasis : (𝓝 (0 : ZeroAtInftyContinuousMap.Uniform X E)).HasBasis
      (fun V : Set E ↦ V ∈ 𝓝 (0 : E) ∧ Balanced ℝ V)
      fun V ↦ {h : ZeroAtInftyContinuousMap.Uniform X E | ∀ x : X, h x ∈ V} := by
    rw [hind.nhds_eq_comap]
    exact (UniformFun.hasBasis_nhds_zero_of_basis (nhds_basis_balanced ℝ E)).comap
      ZeroAtInftyContinuousMap.Uniform.toUniformFun
  have hU0 : (fun h : ZeroAtInftyContinuousMap.Uniform X E ↦ f + h) ⁻¹' U ∈
      𝓝 (0 : ZeroAtInftyContinuousMap.Uniform X E) := by
    have hcont : Continuous (fun h : ZeroAtInftyContinuousMap.Uniform X E ↦ f + h) :=
      continuous_const.add continuous_id
    exact hcont.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨V, ⟨hVnhds, hVbal⟩, hVsub⟩ := hbasis.mem_iff.mp hU0
  have hmem : f ⁻¹' (-V) ∈ cocompact X :=
    (ZeroAtInftyContinuousMapClass.zero_at_infty f).eventually (neg_mem_nhds_zero E hVnhds)
  obtain ⟨K, hKcomp, hKsub⟩ := Filter.mem_cocompact.mp hmem
  obtain ⟨φ, hφK, _, hφsupp, hφ01⟩ :=
    exists_continuous_one_zero_of_isCompact hKcomp isClosed_empty (disjoint_empty K)
  let g : C_c(X, E) :=
    ⟨⟨fun x ↦ φ x • f x, φ.continuous.smul f.continuous⟩, hφsupp.smul_right⟩
  refine ⟨toUniformZeroAtInfty g, ?_, ⟨g, rfl⟩⟩
  have hdiff : toUniformZeroAtInfty g - f ∈
      {h : ZeroAtInftyContinuousMap.Uniform X E | ∀ x : X, h x ∈ V} := by
    intro x
    change φ x • f x - f x ∈ V
    by_cases hx : x ∈ K
    · have h1 : φ x = 1 := hφK hx
      rw [h1, one_smul, sub_self]
      exact mem_of_mem_nhds hVnhds
    · have hfx : -f x ∈ V := by
        have hmx : f x ∈ -V := hKsub hx
        simpa using hmx
      have heq : φ x • f x - f x = (1 - φ x) • (-f x) := by
        rw [smul_neg, sub_smul, one_smul, neg_sub]
      rw [heq]
      have hnorm : ‖(1 : ℝ) - φ x‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (sub_nonneg.mpr (hφ01 x).2)]
        linarith [(hφ01 x).1]
      exact hVbal.smul_mem hnorm hfx
  have hmemU : f + (toUniformZeroAtInfty g - f) ∈ U := hVsub hdiff
  simpa [add_sub_cancel] using hmemU

end CompactlySupportedContinuousMap

/-! ### Section 5: Concrete non-vacuity witnesses on infinite-dimensional `E = C(ℝ, ℂ)` -/

section NonVacuityWitnesses

/-- Concrete infinite-dimensional non-vacuity witness: `C(ℝ, C(ℝ, ℂ))` is nontrivial and
quasi-complete over `ℂ`. -/
theorem ContinuousMap.quasiCompleteSpace_real_continuousMap :
    Nontrivial C(ℝ, C(ℝ, ℂ)) ∧ QuasiCompleteSpace ℂ C(ℝ, C(ℝ, ℂ)) := by
  have hF : IsFrechetSpace ℂ C(ℝ, ℂ) := ContinuousMap.isFrechetSpace_real_complex.2
  have : CompleteSpace C(ℝ, ℂ) := hF.completeSpace
  have : T2Space C(ℝ, ℂ) := hF.t2Space
  have : UniformContinuousConstSMul ℂ C(ℝ, ℂ) :=
    uniformContinuousConstSMul_of_continuousConstSMul ℂ C(ℝ, ℂ)
  refine ⟨⟨0, ContinuousMap.const ℝ (ContinuousMap.const ℝ (1 : ℂ)), fun h ↦ ?_⟩, inferInstance⟩
  have h0 := congrArg (fun f : C(ℝ, C(ℝ, ℂ)) ↦ f 0 0) h
  simp at h0

/-- Concrete infinite-dimensional non-vacuity witness:
`ZeroAtInftyContinuousMap.Uniform ℝ C(ℝ, ℂ)` is complete and Fréchet over `ℂ`. -/
theorem ZeroAtInftyContinuousMap.Uniform.completeSpace_real_continuousMap :
    CompleteSpace (ZeroAtInftyContinuousMap.Uniform ℝ C(ℝ, ℂ)) ∧
      IsFrechetSpace ℂ (ZeroAtInftyContinuousMap.Uniform ℝ C(ℝ, ℂ)) := by
  have hF : IsFrechetSpace ℂ C(ℝ, ℂ) := ContinuousMap.isFrechetSpace_real_complex.2
  have : CompleteSpace C(ℝ, ℂ) := hF.completeSpace
  exact ⟨inferInstance, ZeroAtInftyContinuousMap.Uniform.isFrechetSpace⟩

/-- Concrete infinite-dimensional non-vacuity witness:
`ContinuousMapSupportedIn ℝ (Set.Icc (0 : ℝ) 1) C(ℝ, ℂ)` is a Fréchet space over `ℂ`. -/
theorem ContinuousMapSupportedIn.isFrechetSpace_Icc_continuousMap :
    IsFrechetSpace ℂ (ContinuousMapSupportedIn ℝ (Set.Icc (0 : ℝ) 1) C(ℝ, ℂ)) := by
  have : IsFrechetSpace ℂ C(ℝ, ℂ) := ContinuousMap.isFrechetSpace_real_complex.2
  exact ContinuousMapSupportedIn.isFrechetSpace
    (⟨Set.Icc (0 : ℝ) 1, isCompact_Icc⟩ : Compacts ℝ)

end NonVacuityWitnesses
