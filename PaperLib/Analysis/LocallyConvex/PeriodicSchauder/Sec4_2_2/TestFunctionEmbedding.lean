/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Closed Topological Embeddings of Fixed-Support Test Function Spaces

This module establishes the foundational topological embeddings and logarithmic coordinate
identifications for compactly supported smooth test function spaces:

1. **General closed topological embedding `𝓓^{n}_{K}(E, F) ↪ 𝓓^{n}(Ω, F)`** (Schwartz,
   *Théorie des distributions*, Thm. II, p. 66; Schaefer, *Topological Vector Spaces*,
   Ch. II, §6.4): for arbitrary real normed spaces `E, F`, open set `Ω ⊆ E`, regularity
   `n : ℕ∞`, and compact `K ⊆ Ω`, the global derivative structure maps
   `globalStructureMapCLM` factor through `TestFunction.ofSupportedIn`, showing that the
   canonical inclusion `𝓓^{n}_{K}(E, F) → 𝓓^{n}(Ω, F)` is a closed topological embedding.
   The same method yields that compact inclusions `ContDiffMapSupportedIn.monoCLM` for
   `K₁ ⊆ K₂` are closed topological embeddings.
2. **Logarithmic coordinate isomorphism on `(0, ∞)`**: for compact subsets `K ⊆ (0, ∞)` and
   `L ⊆ ℝ`, the diffeomorphism `exp : ℝ → (0, ∞)` with inverse `log : (0, ∞) → ℝ` induces
   canonical `ℂ`-linear topological isomorphisms
   `logPullbackCLE : 𝓓_{K}(ℝ, ℂ) ≃L[ℂ] 𝓓_{logCompacts K hK}(ℝ, ℂ)` and
   `expPushforwardCLE : 𝓓_{L}(ℝ, ℂ) ≃L[ℂ] 𝓓_{expCompacts L}(ℝ, ℂ)`.
3. **Closed embedding into Schwartz space**: for every compact `K ⊆ ℝ`, the canonical
   inclusion `supportedInToSchwartzCLM : 𝓓_{K}(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)` is a closed topological
   embedding.
4. **Non-vacuity witness**: an explicit smooth bump function in
   `𝓓_{[1/2, 2]}(ℝ, ℂ)` taking the value `1` at `1`.

## Main declarations

- `PeriodicSchauder.Sec4_2_2.globalStructureMapCLM`,
  `PeriodicSchauder.Sec4_2_2.globalStructureMapCLM_apply`,
  `PeriodicSchauder.Sec4_2_2.globalStructureMapCLM_ofSupportedIn`
- `PeriodicSchauder.Sec4_2_2.isInducing_ofSupportedIn`,
  `PeriodicSchauder.Sec4_2_2.isEmbedding_ofSupportedIn`,
  `PeriodicSchauder.Sec4_2_2.isClosedEmbedding_ofSupportedIn`,
  `PeriodicSchauder.Sec4_2_2.isClosedEmbedding_ofSupportedInCLM`,
  `PeriodicSchauder.Sec4_2_2.isClosedEmbedding_monoCLM`
- `PeriodicSchauder.Sec4_2_2.posRealOpens`,
  `PeriodicSchauder.Sec4_2_2.logCompacts`,
  `PeriodicSchauder.Sec4_2_2.expCompacts`,
  `PeriodicSchauder.Sec4_2_2.logCompacts_expCompacts`,
  `PeriodicSchauder.Sec4_2_2.expCompacts_logCompacts`
- `PeriodicSchauder.Sec4_2_2.logPullbackCLE`,
  `PeriodicSchauder.Sec4_2_2.expPushforwardCLE`
- `PeriodicSchauder.Sec4_2_2.supportedInToSchwartzCLM`,
  `PeriodicSchauder.Sec4_2_2.isClosedEmbedding_supportedInToSchwartzCLM`
- `PeriodicSchauder.Sec4_2_2.exists_nonzero_supportedIn_Icc_posReal`
-/

@[expose] public section

open Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions SchwartzMap Topology

namespace PeriodicSchauder.Sec4_2_2

section GeneralEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `i`-th iterated derivative on `𝓓^{n}(Ω, F)` as a continuous `ℝ`-linear map into bounded
continuous `i`-multilinear maps, constructed from the fixed-support structure maps via the
inductive-limit universal property `TestFunction.limitCLM`. -/
@[nolint defsWithUnderscore]
noncomputable def globalStructureMapCLM (Ω : Opens E) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ∞) (i : ℕ) :
    𝓓^{n}(Ω, F) →L[ℝ] (E →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) F) :=
  TestFunction.limitCLM ℝ
    (fun f : 𝓓^{n}(Ω, F) ↦ ContDiffMapSupportedIn.structureMapCLM ℝ n i
      (ContDiffMapSupportedIn.of_support_subset (K := ⟨tsupport f, f.hasCompactSupport⟩)
        f.contDiff subset_closure))
    (fun _ _ ↦ ContDiffMapSupportedIn.structureMapCLM ℝ n i)
    (fun _ _ f ↦ by
      ext x
      simp only [ContDiffMapSupportedIn.structureMapCLM_apply]
      split_ifs <;> rfl)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise evaluation of `globalStructureMapCLM` gives the `i`-th iterated derivative when
`i ≤ n` and `0` otherwise. -/
@[simp]
theorem globalStructureMapCLM_apply {Ω : Opens E} {n : ℕ∞} {i : ℕ} (f : 𝓓^{n}(Ω, F)) :
    (globalStructureMapCLM Ω F n i f :
        E → ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) F) =
      if i ≤ n then iteratedFDeriv ℝ i f else 0 := by
  ext x
  simp only [globalStructureMapCLM, TestFunction.limitCLM_apply,
    ContDiffMapSupportedIn.structureMapCLM_apply]
  split_ifs <;> rfl

/-- Composing `globalStructureMapCLM` with the fixed-support inclusion `TestFunction.ofSupportedIn`
recovers `ContDiffMapSupportedIn.structureMapCLM`. -/
@[simp]
theorem globalStructureMapCLM_ofSupportedIn {Ω : Opens E} {n : ℕ∞} {K : Compacts E}
    (hK : (K : Set E) ⊆ Ω) (i : ℕ) (f : 𝓓^{n}_{K}(E, F)) :
    globalStructureMapCLM Ω F n i (TestFunction.ofSupportedIn hK f) =
      ContDiffMapSupportedIn.structureMapCLM ℝ n i f := by
  ext x
  simp [globalStructureMapCLM_apply, ContDiffMapSupportedIn.structureMapCLM_apply]

/-- For every compact `K ⊆ Ω`, the canonical inclusion `𝓓^{n}_{K}(E, F) → 𝓓^{n}(Ω, F)` induces
the Fréchet/Banach topology of `𝓓^{n}_{K}(E, F)` from the LF topology of `𝓓^{n}(Ω, F)`. -/
theorem isInducing_ofSupportedIn {Ω : Opens E} {n : ℕ∞} {K : Compacts E}
    (hK : (K : Set E) ⊆ Ω) :
    Topology.IsInducing (TestFunction.ofSupportedIn (E := E) (F := F) (n := n) hK) := by
  let G : 𝓓^{n}(Ω, F) →L[ℝ]
      ∀ i : ℕ, E →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) F :=
    ContinuousLinearMap.pi (globalStructureMapCLM Ω F n)
  have hcomp :
      G ∘ TestFunction.ofSupportedIn (E := E) (F := F) (n := n) hK =
        ContinuousLinearMap.pi (ContDiffMapSupportedIn.structureMapCLM ℝ n) := by
    ext f i x
    simp [G]
  refine Topology.IsInducing.of_comp (TestFunction.continuous_ofSupportedIn hK) G.continuous ?_
  rw [hcomp]
  exact (ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM ℝ).isInducing

/-- For every compact `K ⊆ Ω`, the canonical inclusion `𝓓^{n}_{K}(E, F) → 𝓓^{n}(Ω, F)` is a
topological embedding. -/
theorem isEmbedding_ofSupportedIn {Ω : Opens E} {n : ℕ∞} {K : Compacts E}
    (hK : (K : Set E) ⊆ Ω) :
    Topology.IsEmbedding (TestFunction.ofSupportedIn (E := E) (F := F) (n := n) hK) where
  toIsInducing := isInducing_ofSupportedIn hK
  injective _ _ hfg := ContDiffMapSupportedIn.ext fun x ↦
    congrArg (fun h : 𝓓^{n}(Ω, F) ↦ h x) hfg

/-- The range of `TestFunction.ofSupportedIn hK` consists precisely of test functions on `Ω`
vanishing outside `K`. -/
theorem range_ofSupportedIn {Ω : Opens E} {n : ℕ∞} {K : Compacts E} (hK : (K : Set E) ⊆ Ω) :
    Set.range (TestFunction.ofSupportedIn (E := E) (F := F) (n := n) hK) =
      ⋂ x ∈ (K : Set E)ᶜ, {f : 𝓓^{n}(Ω, F) | f x = 0} := by
  ext g
  simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, rfl⟩ x hx
    exact f.zero_on_compl hx
  · intro hg
    refine ⟨⟨g, g.contDiff, fun x hx ↦ hg x hx⟩, TestFunction.ext fun _ ↦ rfl⟩

/-- For every compact `K ⊆ Ω`, the canonical inclusion `𝓓^{n}_{K}(E, F) → 𝓓^{n}(Ω, F)` is a
closed topological embedding. -/
theorem isClosedEmbedding_ofSupportedIn {Ω : Opens E} {n : ℕ∞} {K : Compacts E}
    (hK : (K : Set E) ⊆ Ω) :
    Topology.IsClosedEmbedding (TestFunction.ofSupportedIn (E := E) (F := F) (n := n) hK) where
  toIsEmbedding := isEmbedding_ofSupportedIn hK
  isClosed_range := by
    rw [range_ofSupportedIn hK]
    exact isClosed_biInter fun x _ ↦ isClosed_eq (continuous_eval_const x) continuous_const

/-- The `𝕜`-linear continuous inclusion `TestFunction.ofSupportedInCLM 𝕜 hK` is a closed
topological embedding for every nontrivially normed scalar field `𝕜` acting compatibly on `F`. -/
theorem isClosedEmbedding_ofSupportedInCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] {Ω : Opens E} {n : ℕ∞} {K : Compacts E}
    (hK : (K : Set E) ⊆ Ω) :
    Topology.IsClosedEmbedding
      (TestFunction.ofSupportedInCLM (E := E) (F := F) (n := n) 𝕜 hK) :=
  isClosedEmbedding_ofSupportedIn hK

/-- For compact sets `K₁ ≤ K₂`, the canonical `𝕜`-linear inclusion
`ContDiffMapSupportedIn.monoCLM 𝕜 : 𝓓^{n}_{K₁}(E, F) →L[𝕜] 𝓓^{n}_{K₂}(E, F)` is a closed
topological embedding. -/
theorem isClosedEmbedding_monoCLM (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] {n : ℕ∞} {K₁ K₂ : Compacts E} (hK : K₁ ≤ K₂) :
    Topology.IsClosedEmbedding
      (ContDiffMapSupportedIn.monoCLM (E := E) (F := F) (n₁ := n) (n₂ := n)
        (K₁ := K₁) (K₂ := K₂) 𝕜) := by
  let ι : 𝓓^{n}_{K₁}(E, F) →L[𝕜] 𝓓^{n}_{K₂}(E, F) := ContDiffMapSupportedIn.monoCLM 𝕜
  have hι_apply : ∀ (f : 𝓓^{n}_{K₁}(E, F)) (x : E), ι f x = f x := fun f x ↦ by
    simp [ι, hK]
  have hind : Topology.IsInducing ι := by
    let G : 𝓓^{n}_{K₂}(E, F) →L[ℝ]
        ∀ i : ℕ, E →ᵇ ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) F :=
      ContinuousLinearMap.pi (ContDiffMapSupportedIn.structureMapCLM ℝ n)
    have hcomp :
        G ∘ ι = ContinuousLinearMap.pi (ContDiffMapSupportedIn.structureMapCLM ℝ n) := by
      ext f i x
      have hf : (ι f : E → F) = f := funext (hι_apply f)
      simp [G, ContDiffMapSupportedIn.structureMapCLM_apply, hf]
    refine Topology.IsInducing.of_comp ι.continuous G.continuous ?_
    rw [hcomp]
    exact (ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM ℝ).isInducing
  have hinj : Function.Injective ι := fun f g hfg ↦
    ContDiffMapSupportedIn.ext fun x ↦ by
      rw [← hι_apply f x, ← hι_apply g x, hfg]
  have hrange : Set.range ι = ⋂ x ∈ (K₁ : Set E)ᶜ, {g : 𝓓^{n}_{K₂}(E, F) | g x = 0} := by
    ext g
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f, rfl⟩ x hx
      rw [hι_apply]
      exact f.zero_on_compl hx
    · intro hg
      refine ⟨⟨g, g.contDiff, fun x hx ↦ hg x hx⟩, ContDiffMapSupportedIn.ext fun x ↦ ?_⟩
      exact hι_apply _ x
  refine ⟨⟨hind, hinj⟩, ?_⟩
  rw [hrange]
  exact isClosed_biInter fun x _ ↦ isClosed_eq (continuous_eval_const x) continuous_const

end GeneralEmbedding

section PosRealLogExp

/-- The open positive half-line `(0, ∞)` as an element of `TopologicalSpace.Opens ℝ`. -/
@[nolint defsWithUnderscore]
def posRealOpens : Opens ℝ :=
  ⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩

@[simp]
theorem coe_posRealOpens : (posRealOpens : Set ℝ) = Set.Ioi (0 : ℝ) :=
  rfl

@[simp]
theorem mem_posRealOpens_iff {t : ℝ} : t ∈ posRealOpens ↔ 0 < t :=
  Iff.rfl

/-- The compact image `Real.log '' K` of a compact subset `K ⊆ (0, ∞)`. -/
@[nolint defsWithUnderscore]
noncomputable def logCompacts (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0) : Compacts ℝ :=
  ⟨Real.log '' (K : Set ℝ),
    K.isCompact.image_of_continuousOn
      (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt (hK hx))⟩

@[simp]
theorem coe_logCompacts (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0) :
    (logCompacts K hK : Set ℝ) = Real.log '' (K : Set ℝ) :=
  rfl

/-- Membership in `logCompacts K hK` is equivalent to `Real.exp u ∈ K`. -/
theorem mem_logCompacts_iff (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0) {u : ℝ} :
    u ∈ logCompacts K hK ↔ Real.exp u ∈ K := by
  change u ∈ Real.log '' (K : Set ℝ) ↔ Real.exp u ∈ (K : Set ℝ)
  constructor
  · rintro ⟨t, ht, rfl⟩
    rwa [Real.exp_log (hK ht)]
  · intro hu
    exact ⟨Real.exp u, hu, Real.log_exp u⟩

/-- The compact image `Real.exp '' L` of a compact subset `L ⊆ ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def expCompacts (L : Compacts ℝ) : Compacts ℝ :=
  ⟨Real.exp '' (L : Set ℝ), L.isCompact.image Real.continuous_exp⟩

@[simp]
theorem coe_expCompacts (L : Compacts ℝ) : (expCompacts L : Set ℝ) = Real.exp '' (L : Set ℝ) :=
  rfl

/-- Every compact image `expCompacts L` lies in the open positive half-line `(0, ∞)`. -/
theorem expCompacts_subset_Ioi (L : Compacts ℝ) : (expCompacts L : Set ℝ) ⊆ Set.Ioi (0 : ℝ) := by
  rintro _ ⟨u, _, rfl⟩
  exact Real.exp_pos u

/-- Membership in `expCompacts L` is equivalent to `0 < t ∧ Real.log t ∈ L`. -/
theorem mem_expCompacts_iff (L : Compacts ℝ) {t : ℝ} :
    t ∈ expCompacts L ↔ 0 < t ∧ Real.log t ∈ L := by
  change t ∈ Real.exp '' (L : Set ℝ) ↔ 0 < t ∧ Real.log t ∈ (L : Set ℝ)
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Real.exp_pos u, by rwa [Real.log_exp]⟩
  · rintro ⟨ht, hlog⟩
    exact ⟨Real.log t, hlog, Real.exp_log ht⟩

/-- Taking `logCompacts` after `expCompacts` recovers the original compact set `L`. -/
@[simp]
theorem logCompacts_expCompacts (L : Compacts ℝ) :
    logCompacts (expCompacts L) (expCompacts_subset_Ioi L) = L := by
  ext u
  simp

/-- Taking `expCompacts` after `logCompacts` recovers the original compact set `K ⊆ (0, ∞)`. -/
@[simp]
theorem expCompacts_logCompacts (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0) :
    expCompacts (logCompacts K hK) = K := by
  ext t
  simp only [coe_expCompacts, coe_logCompacts, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    rwa [Real.exp_log (hK hs)]
  · intro ht
    exact ⟨Real.log t, ⟨t, ht, rfl⟩, Real.exp_log (hK ht)⟩

/-- `logCompacts` is monotone with respect to compact set inclusion. -/
theorem logCompacts_mono {K₁ K₂ : Compacts ℝ} {hK₁ : (K₁ : Set ℝ) ⊆ Set.Ioi 0}
    {hK₂ : (K₂ : Set ℝ) ⊆ Set.Ioi 0} (h : K₁ ≤ K₂) :
    logCompacts K₁ hK₁ ≤ logCompacts K₂ hK₂ :=
  Set.image_mono h

/-- `expCompacts` is monotone with respect to compact set inclusion. -/
theorem expCompacts_mono {L₁ L₂ : Compacts ℝ} (h : L₁ ≤ L₂) :
    expCompacts L₁ ≤ expCompacts L₂ :=
  Set.image_mono h

private theorem zero_on_compl_compLog {L K : Compacts ℝ}
    (hLK : ∀ t, 0 < t → Real.log t ∈ L → t ∈ K) (ψ : 𝓓_{L}(ℝ, ℂ)) :
    Set.EqOn (fun t ↦ if 0 < t then ψ (Real.log t) else 0) 0 (K : Set ℝ)ᶜ := by
  intro t ht
  simp only [Pi.zero_apply]
  split_ifs with hpos
  · exact ψ.zero_on_compl fun hmem ↦ ht (hLK t hpos hmem)
  · rfl

private theorem contDiff_compLog {L K : Compacts ℝ} (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (hLK : ∀ t, 0 < t → Real.log t ∈ L → t ∈ K) (ψ : 𝓓_{L}(ℝ, ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ if 0 < t then ψ (Real.log t) else 0) := by
  refine contDiff_iff_contDiffAt.2 fun t ↦ ?_
  by_cases ht : 0 < t
  · have hev : (fun s ↦ if 0 < s then ψ (Real.log s) else 0) =ᶠ[𝓝 t] fun s ↦ ψ (Real.log s) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      simp [Set.mem_Ioi.1 hs]
    exact (ψ.contDiff.contDiffAt.comp t (Real.contDiffAt_log.2 ht.ne')).congr_of_eventuallyEq hev
  · have htK : t ∈ (K : Set ℝ)ᶜ := fun hmem ↦ ht (hK hmem)
    have hev : (fun s ↦ if 0 < s then ψ (Real.log s) else 0) =ᶠ[𝓝 t] fun _ ↦ (0 : ℂ) := by
      filter_upwards [K.isCompact.isClosed.isOpen_compl.mem_nhds htK] with s hs
      exact zero_on_compl_compLog hLK ψ hs
    exact contDiffAt_const.congr_of_eventuallyEq hev

private theorem continuous_compExp {K L : Compacts ℝ}
    (f : 𝓓_{K}(ℝ, ℂ) →ₗ[ℂ] 𝓓_{L}(ℝ, ℂ)) (hf : ∀ φ u, f φ u = φ (Real.exp u)) :
    Continuous f := by
  refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ K)
    (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ L) f (Seminorm.IsBounded.of_real fun i ↦ ?_)
  choose R hR using fun l : ℕ ↦ L.isCompact.exists_bound_of_continuousOn
    ((Real.contDiff_exp (n := ∞)).continuous_iteratedFDeriv (m := l) (by simp)).continuousOn
  set D : ℝ := 1 + ∑ l ∈ Finset.range (i + 1), |R l|
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hD : ∀ l ≤ i, ∀ u ∈ L, ‖iteratedFDeriv ℝ l Real.exp u‖ ≤ D := fun l hl u hu ↦
    (hR l u hu).trans <| (le_abs_self _).trans <|
      (Finset.single_le_sum (f := fun m ↦ |R m|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl))).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨Finset.range (i + 1), (i.factorial : ℝ) * D ^ i, fun φ ↦ ?_⟩
  have hC : 0 ≤ (i.factorial : ℝ) * D ^ i := by positivity
  refine (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ
    (mul_nonneg hC (apply_nonneg _ _)) i (f φ)).2 fun u hu ↦ ?_
  have hfun : (f φ : ℝ → ℂ) = (φ : ℝ → ℂ) ∘ Real.exp := funext (hf φ)
  rw [hfun]
  have hcomp := norm_iteratedFDeriv_comp_le φ.contDiff Real.contDiff_exp (n := i) (by simp) u
    (C := ((Finset.range (i + 1)).sup (ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ K)) φ)
    (D := D)
    (fun j hj ↦ (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
      (Seminorm.le_finset_sup_apply (Finset.mem_range.2 (Nat.lt_succ_of_le hj))))
    (fun l hl1 hl2 ↦ (hD l hl2 u hu).trans (le_self_pow₀ hD1 (by omega)))
  linarith

private theorem continuous_compLog {L K : Compacts ℝ} (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (f : 𝓓_{L}(ℝ, ℂ) →ₗ[ℂ] 𝓓_{K}(ℝ, ℂ))
    (hf : ∀ ψ t, f ψ t = if 0 < t then ψ (Real.log t) else 0) :
    Continuous f := by
  refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ L)
    (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ K) f (Seminorm.IsBounded.of_real fun i ↦ ?_)
  have hlog : ContDiffOn ℝ ∞ Real.log (Set.Ioi (0 : ℝ)) :=
    Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx
  choose R hR using fun l : ℕ ↦ K.isCompact.exists_bound_of_continuousOn
    ((hlog.continuousOn_iteratedFDerivWithin (m := l) (by simp) isOpen_Ioi.uniqueDiffOn).mono hK)
  set D : ℝ := 1 + ∑ l ∈ Finset.range (i + 1), |R l|
  have hD1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hD : ∀ l ≤ i, ∀ t ∈ K,
      ‖iteratedFDerivWithin ℝ l Real.log (Set.Ioi 0) t‖ ≤ D := fun l hl t ht ↦
    (hR l t ht).trans <| (le_abs_self _).trans <|
      (Finset.single_le_sum (f := fun m ↦ |R m|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl))).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨Finset.range (i + 1), (i.factorial : ℝ) * D ^ i, fun ψ ↦ ?_⟩
  have hC : 0 ≤ (i.factorial : ℝ) * D ^ i := by positivity
  refine (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ
    (mul_nonneg hC (apply_nonneg _ _)) i (f ψ)).2 fun t ht ↦ ?_
  have htpos : t ∈ Set.Ioi (0 : ℝ) := hK ht
  have hev : (f ψ : ℝ → ℂ) =ᶠ[𝓝 t] (ψ : ℝ → ℂ) ∘ Real.log := by
    filter_upwards [isOpen_Ioi.mem_nhds htpos] with s hs
    simp [hf ψ s, Set.mem_Ioi.1 hs]
  rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, ← iteratedFDerivWithin_of_isOpen i isOpen_Ioi htpos]
  have hcomp := norm_iteratedFDerivWithin_comp_le ψ.contDiff.contDiffOn hlog (n := i) (by simp)
    uniqueDiffOn_univ isOpen_Ioi.uniqueDiffOn (mapsTo_univ _ _) htpos
    (C := ((Finset.range (i + 1)).sup (ContDiffMapSupportedIn.seminorm ℂ ℝ ℂ ⊤ L)) ψ)
    (D := D)
    (fun j hj ↦ by
      rw [iteratedFDerivWithin_univ]
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
        (Seminorm.le_finset_sup_apply (Finset.mem_range.2 (Nat.lt_succ_of_le hj))))
    (fun l hl1 hl2 ↦ (hD l hl2 t ht).trans (le_self_pow₀ hD1 (by omega)))
  linarith

/-- The canonical logarithmic-coordinate `ℂ`-linear topological isomorphism
`𝓓_{K}(ℝ, ℂ) ≃L[ℂ] 𝓓_{logCompacts K hK}(ℝ, ℂ)` sending `φ ↦ φ ∘ exp`, with inverse
`ψ ↦ (t ↦ if 0 < t then ψ (log t) else 0)`. -/
@[nolint defsWithUnderscore]
noncomputable def logPullbackCLE (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0) :
    𝓓_{K}(ℝ, ℂ) ≃L[ℂ] 𝓓_{logCompacts K hK}(ℝ, ℂ) :=
  let hLK : ∀ t, 0 < t → Real.log t ∈ logCompacts K hK → t ∈ K := fun t ht hmem ↦ by
    rw [mem_logCompacts_iff, Real.exp_log ht] at hmem
    exact hmem
  let toLM : 𝓓_{K}(ℝ, ℂ) →ₗ[ℂ] 𝓓_{logCompacts K hK}(ℝ, ℂ) :=
    { toFun φ := ⟨fun u ↦ φ (Real.exp u), by exact φ.contDiff.comp Real.contDiff_exp,
        fun u hu ↦ φ.zero_on_compl fun hmem ↦ hu ((mem_logCompacts_iff K hK).2 hmem)⟩
      map_add' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl
      map_smul' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl }
  let invLM : 𝓓_{logCompacts K hK}(ℝ, ℂ) →ₗ[ℂ] 𝓓_{K}(ℝ, ℂ) :=
    { toFun ψ := ⟨fun t ↦ if 0 < t then ψ (Real.log t) else 0,
        by exact contDiff_compLog hK hLK ψ, by exact zero_on_compl_compLog hLK ψ⟩
      map_add' ψ₁ ψ₂ := ContDiffMapSupportedIn.ext fun t ↦ by
        change (if 0 < t then (ψ₁ + ψ₂) (Real.log t) else (0 : ℂ)) =
          (if 0 < t then ψ₁ (Real.log t) else 0) + (if 0 < t then ψ₂ (Real.log t) else 0)
        split_ifs <;> simp
      map_smul' c ψ := ContDiffMapSupportedIn.ext fun t ↦ by
        change (if 0 < t then (c • ψ) (Real.log t) else (0 : ℂ)) =
          c • (if 0 < t then ψ (Real.log t) else 0)
        split_ifs <;> simp }
  { toLinearEquiv := LinearEquiv.ofLinearMap toLM invLM
      (LinearMap.ext fun ψ ↦ ContDiffMapSupportedIn.ext fun u ↦ by
        change (if 0 < Real.exp u then ψ (Real.log (Real.exp u)) else 0) = ψ u
        simp [Real.exp_pos])
      (LinearMap.ext fun φ ↦ ContDiffMapSupportedIn.ext fun t ↦ by
        change (if 0 < t then φ (Real.exp (Real.log t)) else 0) = φ t
        split_ifs with ht
        · rw [Real.exp_log ht]
        · exact (φ.zero_on_compl fun hmem ↦ ht (hK hmem)).symm)
    continuous_toFun := by exact continuous_compExp toLM fun _ _ ↦ rfl
    continuous_invFun := by exact continuous_compLog hK invLM fun _ _ ↦ rfl }

@[simp]
theorem logPullbackCLE_apply (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (φ : 𝓓_{K}(ℝ, ℂ)) (u : ℝ) :
    logPullbackCLE K hK φ u = φ (Real.exp u) :=
  rfl

/-- Pointwise formula for `(logPullbackCLE K hK).symm`. -/
theorem logPullbackCLE_symm_apply (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (ψ : 𝓓_{logCompacts K hK}(ℝ, ℂ)) (t : ℝ) :
    (logPullbackCLE K hK).symm ψ t = if 0 < t then ψ (Real.log t) else 0 :=
  rfl

@[simp]
theorem logPullbackCLE_symm_apply_of_pos (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (ψ : 𝓓_{logCompacts K hK}(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) :
    (logPullbackCLE K hK).symm ψ t = ψ (Real.log t) := by
  simp [logPullbackCLE_symm_apply, ht]

@[simp]
theorem logPullbackCLE_symm_apply_of_nonpos (K : Compacts ℝ) (hK : (K : Set ℝ) ⊆ Set.Ioi 0)
    (ψ : 𝓓_{logCompacts K hK}(ℝ, ℂ)) {t : ℝ} (ht : t ≤ 0) :
    (logPullbackCLE K hK).symm ψ t = 0 := by
  simp [logPullbackCLE_symm_apply, not_lt.2 ht]

/-- The canonical exponential pushforward `ℂ`-linear topological isomorphism
`𝓓_{L}(ℝ, ℂ) ≃L[ℂ] 𝓓_{expCompacts L}(ℝ, ℂ)` sending `ψ` to `t ↦ if 0 < t then ψ (log t) else 0`,
with inverse `φ ↦ φ ∘ exp`. -/
@[nolint defsWithUnderscore]
noncomputable def expPushforwardCLE (L : Compacts ℝ) :
    𝓓_{L}(ℝ, ℂ) ≃L[ℂ] 𝓓_{expCompacts L}(ℝ, ℂ) :=
  let hLK : ∀ t, 0 < t → Real.log t ∈ L → t ∈ expCompacts L := fun t ht hmem ↦
    (mem_expCompacts_iff L).2 ⟨ht, hmem⟩
  let toLM : 𝓓_{L}(ℝ, ℂ) →ₗ[ℂ] 𝓓_{expCompacts L}(ℝ, ℂ) :=
    { toFun ψ := ⟨fun t ↦ if 0 < t then ψ (Real.log t) else 0,
        by exact contDiff_compLog (expCompacts_subset_Ioi L) hLK ψ,
        by exact zero_on_compl_compLog hLK ψ⟩
      map_add' ψ₁ ψ₂ := ContDiffMapSupportedIn.ext fun t ↦ by
        change (if 0 < t then (ψ₁ + ψ₂) (Real.log t) else (0 : ℂ)) =
          (if 0 < t then ψ₁ (Real.log t) else 0) + (if 0 < t then ψ₂ (Real.log t) else 0)
        split_ifs <;> simp
      map_smul' c ψ := ContDiffMapSupportedIn.ext fun t ↦ by
        change (if 0 < t then (c • ψ) (Real.log t) else (0 : ℂ)) =
          c • (if 0 < t then ψ (Real.log t) else 0)
        split_ifs <;> simp }
  let invLM : 𝓓_{expCompacts L}(ℝ, ℂ) →ₗ[ℂ] 𝓓_{L}(ℝ, ℂ) :=
    { toFun φ := ⟨fun u ↦ φ (Real.exp u), by exact φ.contDiff.comp Real.contDiff_exp,
        fun u hu ↦ φ.zero_on_compl fun hmem ↦ hu <| by
          simpa [mem_expCompacts_iff] using hmem⟩
      map_add' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl
      map_smul' _ _ := ContDiffMapSupportedIn.ext fun _ ↦ rfl }
  { toLinearEquiv := LinearEquiv.ofLinearMap toLM invLM
      (LinearMap.ext fun φ ↦ ContDiffMapSupportedIn.ext fun t ↦ by
        change (if 0 < t then φ (Real.exp (Real.log t)) else 0) = φ t
        split_ifs with ht
        · rw [Real.exp_log ht]
        · exact (φ.zero_on_compl fun hmem ↦ ht (expCompacts_subset_Ioi L hmem)).symm)
      (LinearMap.ext fun ψ ↦ ContDiffMapSupportedIn.ext fun u ↦ by
        change (if 0 < Real.exp u then ψ (Real.log (Real.exp u)) else 0) = ψ u
        simp [Real.exp_pos])
    continuous_toFun := by exact continuous_compLog (expCompacts_subset_Ioi L) toLM fun _ _ ↦ rfl
    continuous_invFun := by exact continuous_compExp invLM fun _ _ ↦ rfl }

/-- Pointwise formula for `expPushforwardCLE L`. -/
theorem expPushforwardCLE_apply (L : Compacts ℝ) (ψ : 𝓓_{L}(ℝ, ℂ)) (t : ℝ) :
    expPushforwardCLE L ψ t = if 0 < t then ψ (Real.log t) else 0 :=
  rfl

@[simp]
theorem expPushforwardCLE_apply_of_pos (L : Compacts ℝ) (ψ : 𝓓_{L}(ℝ, ℂ)) {t : ℝ} (ht : 0 < t) :
    expPushforwardCLE L ψ t = ψ (Real.log t) := by
  simp [expPushforwardCLE_apply, ht]

@[simp]
theorem expPushforwardCLE_apply_of_nonpos (L : Compacts ℝ) (ψ : 𝓓_{L}(ℝ, ℂ)) {t : ℝ}
    (ht : t ≤ 0) :
    expPushforwardCLE L ψ t = 0 := by
  simp [expPushforwardCLE_apply, not_lt.2 ht]

@[simp]
theorem expPushforwardCLE_symm_apply (L : Compacts ℝ) (φ : 𝓓_{expCompacts L}(ℝ, ℂ)) (u : ℝ) :
    (expPushforwardCLE L).symm φ u = φ (Real.exp u) :=
  rfl

end PosRealLogExp

section SchwartzEmbedding

/-- The canonical continuous `ℂ`-linear inclusion `𝓓_{K}(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)` of smooth
functions supported in a compact set `K ⊆ ℝ` into Schwartz space. -/
@[nolint defsWithUnderscore]
noncomputable def supportedInToSchwartzCLM (K : Compacts ℝ) : 𝓓_{K}(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  let toLM : 𝓓_{K}(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) :=
    { toFun φ := φ.hasCompactSupport.toSchwartzMap φ.contDiff
      map_add' _ _ := SchwartzMap.ext fun _ ↦ rfl
      map_smul' _ _ := SchwartzMap.ext fun _ ↦ rfl }
  { toLinearMap := toLM
    cont := by
      refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ K)
        (schwartz_withSeminorms ℂ ℝ ℂ) toLM (Seminorm.IsBounded.of_real fun ⟨k, i⟩ ↦ ?_)
      obtain ⟨R, hR⟩ := K.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
      set M : ℝ := max 0 R
      have hM : 0 ≤ M := le_max_left _ _
      refine ⟨{i}, M ^ k, fun φ ↦ ?_⟩
      simp only [Finset.sup_singleton, SchwartzMap.schwartzSeminormFamily_apply]
      refine SchwartzMap.seminorm_le_bound ℂ k i (toLM φ) (by positivity) fun x ↦ ?_
      change ‖x‖ ^ k * ‖iteratedFDeriv ℝ i φ x‖ ≤ M ^ k * N[ℂ]_{K, i} φ
      by_cases hx : x ∈ (K : Set ℝ)
      · have hxM : ‖x‖ ≤ M := (hR x hx).trans (le_max_right _ _)
        gcongr
        exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ
      · rw [φ.iteratedFDeriv_zero_on_compl hx, Pi.zero_apply, norm_zero, mul_zero]
        positivity }

@[simp]
theorem supportedInToSchwartzCLM_apply (K : Compacts ℝ) (φ : 𝓓_{K}(ℝ, ℂ)) (x : ℝ) :
    supportedInToSchwartzCLM K φ x = φ x :=
  rfl

/-- The range of `supportedInToSchwartzCLM K` consists precisely of Schwartz functions vanishing
outside `K`. -/
theorem range_supportedInToSchwartzCLM (K : Compacts ℝ) :
    Set.range (supportedInToSchwartzCLM K) = ⋂ x ∈ (K : Set ℝ)ᶜ, {g : 𝓢(ℝ, ℂ) | g x = 0} := by
  ext g
  simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨φ, rfl⟩ x hx
    exact φ.zero_on_compl hx
  · intro hg
    refine ⟨⟨g, g.smooth ⊤, fun x hx ↦ hg x hx⟩, SchwartzMap.ext fun _ ↦ rfl⟩

/-- For every compact `K ⊆ ℝ`, the canonical inclusion `𝓓_{K}(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)` is a closed
topological embedding. -/
theorem isClosedEmbedding_supportedInToSchwartzCLM (K : Compacts ℝ) :
    Topology.IsClosedEmbedding (supportedInToSchwartzCLM K) := by
  let ι := supportedInToSchwartzCLM K
  have hind : Topology.IsInducing ι := by
    refine ⟨le_antisymm (continuous_iff_le_induced.1 ι.continuous) ?_⟩
    rw [← continuous_id_iff_le]
    exact WithSeminorms.continuous_of_isBounded
      (ι.toLinearMap.withSeminorms_induced (schwartz_withSeminorms ℂ ℝ ℂ))
      (ContDiffMapSupportedIn.withSeminorms ℂ ℝ ℂ ⊤ K) LinearMap.id fun i ↦
      ⟨{(0, i)}, 1, fun φ ↦ by
        simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_coe, id_eq,
          SeminormFamily.comp_apply, SchwartzMap.schwartzSeminormFamily_apply]
        refine (ContDiffMapSupportedIn.seminorm_top_le_iff ℂ (apply_nonneg _ _) i φ).2 fun x _ ↦ ?_
        have hcoe : (ι φ : ℝ → ℂ) = (φ : ℝ → ℂ) := rfl
        rw [← hcoe]
        simpa using SchwartzMap.le_seminorm ℂ 0 i (ι φ) x⟩
  have hinj : Function.Injective ι := fun φ ψ h ↦
    ContDiffMapSupportedIn.ext fun x ↦ congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g x) h
  have hclosed : IsClosed (Set.range ι) := by
    rw [range_supportedInToSchwartzCLM K]
    refine isClosed_biInter fun x _ ↦ isClosed_eq ?_ continuous_const
    exact (continuous_eval_const (F := ℝ →ᵇ ℂ) x).comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℝ ℝ ℂ).continuous
  exact ⟨⟨hind, hinj⟩, hclosed⟩

end SchwartzEmbedding

section NonVacuity

/-- Concrete non-vacuity witness: there exists a smooth complex-valued function supported in the
compact interval `[1/2, 2] ⊆ (0, ∞)` taking the value `1` at `1` (and hence nonzero). -/
theorem exists_nonzero_supportedIn_Icc_posReal :
    ∃ φ : 𝓓_{⟨Set.Icc (1 / 2 : ℝ) 2, isCompact_Icc⟩}(ℝ, ℂ), φ 1 = 1 ∧ φ ≠ 0 := by
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : 𝓓_{⟨Set.Icc (1 / 2 : ℝ) 2, isCompact_Icc⟩}(ℝ, ℂ) :=
    ⟨fun x ↦ Complex.ofRealCLM (b x), Complex.ofRealCLM.contDiff.comp b.contDiff, fun x hx ↦ by
      have hnot : x ∉ Metric.ball (1 : ℝ) (1 / 2) := by
        intro hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
        exact hx ⟨by linarith, by linarith⟩
      have hb0 : b x = 0 := by
        rw [← Function.notMem_support, b.support_eq]
        exact hnot
      simp [hb0]⟩
  have h1 : φ 1 = 1 := by
    have hb1 : b 1 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    change Complex.ofRealCLM (b 1) = 1
    simp [hb1]
  refine ⟨φ, h1, fun h0 ↦ ?_⟩
  have : (1 : ℂ) = 0 := by
    simpa [h1] using congrArg (fun f : 𝓓_{⟨Set.Icc (1 / 2 : ℝ) 2, isCompact_Icc⟩}(ℝ, ℂ) ↦ f 1) h0
  exact one_ne_zero this

end NonVacuity

end PeriodicSchauder.Sec4_2_2
