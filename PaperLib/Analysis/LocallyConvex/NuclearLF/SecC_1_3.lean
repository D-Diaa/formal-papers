/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_3.Completion
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_3.Metrizability
public import PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_3.Nets

import PaperLib.Analysis.LocallyConvex.Bornological
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Convergence, Completeness, Metrizability, and Fréchet Quotients (Section C.1.3)

Canonical umbrella module for Section C.1.3 (*Convergence and completeness*) of the locally convex
and nuclear LF-space foundations. It re-exports and bridges the three helper modules:

1. **Birkhoff–Kakutani metrizability and translation-invariant group norms**
   (`PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_3.Metrizability`):
   metrizability of a Hausdorff commutative topological additive group is equivalent to countable
   generation of `𝓝 0` (and to first-countability), and every such group or uniform group admits a
   compatible `AddGroupNorm` (translation-invariant metric), together with metrizable (`ℝ²`,
   `ℕ → ℝ`) and non-metrizable (`ℝ → ℝ`) witnesses.
2. **Nets, Cauchy nets, net–filter equivalence, and sequential completeness**
   (`PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_3.Nets`):
   net convergence (`LocallyConvex.NetTendsto`, `LocallyConvex.IsNetConvergent`), Cauchy nets
   (`LocallyConvex.IsCauchyNet`), equivalence of Cauchy nets (`LocallyConvex.CauchyNetEquiv`),
   the Bartle–Smiley net–filter correspondence (`LocallyConvex.FilterNetIndex`,
   `LocallyConvex.filterNetMap`), completeness of subsets via nets (`LocallyConvex.IsNetComplete`),
   direct net-to-sequence extraction (`LocallyConvex.exists_monotone_cauchySeq_of_isCauchyNet`),
   and equivalence of sequential completeness with completeness when `𝓝 0` is countably generated.
3. **Completion universal property, Fréchet spaces, strict LF non-metrizability, and quotients**
   (`PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_3.Completion`):
   initial-object universal property of `(UniformSpace.Completion E, toComplL)`, embedding and
   closed `0`-neighborhood basis descriptions, local convexity permanence under completion,
   Baire–Fréchet stabilization and non-metrizability of strict countable Fréchet covers and of the
   canonical countable-dimensional strict LF-space `⨁_{n : ℕ} ℝ`, and Fréchet quotient permanence
   modulo closed subspaces.

In addition, this umbrella module bridges `IsFrechetSpace` directly with the exact triad in
Definition C.1.3.1(5): over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, a uniform topological
vector space is Fréchet if and only if it is locally convex, complete, and metrizable (and
equivalently, locally convex, net-complete, and metrizable).

## Main declarations

- `LocallyConvex.isFrechetSpace_iff_locallyConvex_complete_metrizable`:
  for a uniform topological vector space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$,
  `IsFrechetSpace 𝕜 E` is equivalent to `LocallyConvexSpace ℝ E ∧ CompleteSpace E ∧
  TopologicalSpace.MetrizableSpace E`.
- `LocallyConvex.isFrechetSpace_iff_locallyConvex_isNetComplete_metrizable`:
  equivalent characterization via `LocallyConvex.IsNetComplete (Set.univ : Set E)`.
- `LocallyConvex.isFrechetSpace_of_locallyConvex_cauchySeq_metrizable`:
  a Hausdorff locally convex metrizable uniform topological vector space over
  $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ in which every Cauchy sequence converges is Fréchet.
- All public declarations re-exported from
  `PaperLib.Analysis.LocallyConvex.NuclearLF.SecC_1_3.{Metrizability,Nets,Completion}`.

## Source correspondence

- Nuclear LF-space notes, Section C.1.3 (*Convergence and completeness*):
  - Birkhoff–Kakutani metrizability and translation-invariant pseudo-norm / metric:
    `LocallyConvex.metrizableSpace_iff_isCountablyGenerated_nhds_zero`,
    `LocallyConvex.exists_addGroupNorm_inducing_uniformity`,
    `LocallyConvex.exists_addGroupNorm_inducing_topology`,
    `LocallyConvex.exists_translationInvariant_metricSpace`.
  - Definition C.1.3.1(1)–(4) (nets, convergence, Cauchy nets, Cauchy-net equivalence,
    completeness of subsets via nets, Bartle–Smiley net–filter correspondence):
    `LocallyConvex.NetTendsto`, `LocallyConvex.IsNetConvergent`,
    `LocallyConvex.netTendsto_iff_tendsto`, `LocallyConvex.NetTendsto.unique`,
    `LocallyConvex.IsCauchyNet`, `LocallyConvex.isCauchyNet_iff_cauchy_map`,
    `LocallyConvex.CauchyNetEquiv`, `LocallyConvex.cauchyNetEquiv_iff_netTendsto_zero`,
    `LocallyConvex.CauchyNetEquiv.refl`, `LocallyConvex.CauchyNetEquiv.symm`,
    `LocallyConvex.CauchyNetEquiv.trans`, `LocallyConvex.FilterNetIndex`,
    `LocallyConvex.filterNetMap`, `LocallyConvex.map_filterNetMap_atTop`,
    `LocallyConvex.IsNetComplete`, `LocallyConvex.isNetComplete_iff_t2_and_isComplete`.
  - Definition C.1.3.1(5) (Fréchet spaces as locally convex, complete, metrizable TVS):
    `IsFrechetSpace`,
    `LocallyConvex.isFrechetSpace_iff_locallyConvex_complete_metrizable`,
    `LocallyConvex.isFrechetSpace_iff_locallyConvex_isNetComplete_metrizable`,
    `LocallyConvex.isFrechetSpace_of_locallyConvex_cauchySeq_metrizable`.
  - Sequential completeness implies completeness in metrizable TVS:
    `LocallyConvex.exists_monotone_cauchySeq_of_isCauchyNet`,
    `LocallyConvex.isComplete_iff_cauchySeq_nat_converges`,
    `LocallyConvex.completeSpace_iff_cauchySeq_nat_converges`.
  - Completion of Hausdorff TVS (initial object, topological embedding, closed `0`-nhd base,
    local convexity permanence):
    `UniformSpace.Completion.isEmbedding_toComplL`,
    `UniformSpace.Completion.injective_toComplL`,
    `UniformSpace.Completion.hasBasis_closed_nhds_zero`,
    `UniformSpace.Completion.existsUnique_continuousLinearMap_extension`,
    `UniformSpace.Completion.locallyConvexSpace`.
  - Non-metrizability of strict countable LF-spaces and canonical witness
    $\bigoplus_{n \in \mathbb{N}} \mathbb{R}$:
    `LocallyConvex.exists_surjective_and_isOpenMap_of_iUnion_range_eq_univ`,
    `LocallyConvex.not_firstCountableTopology_of_complete_strict_frechet_cover`,
    `LocallyConvex.not_metrizableSpace_of_complete_strict_frechet_cover`,
    `LocallyConvex.countableDirectSumTopology`,
    `LocallyConvex.t2Space_countableDirectSumTopology`,
    `LocallyConvex.locallyConvexSpace_countableDirectSumTopology`,
    `LocallyConvex.isEmbedding_finSupportIncl`,
    `LocallyConvex.not_metrizableSpace_countableDirectSumTopology`.
  - Remark C.1.3.4 (quotients of Fréchet spaces modulo closed subspaces are Fréchet):
    `LocallyConvex.locallyConvexSpace_quotient`,
    `IsFrechetSpace.quotient`,
    `IsFrechetSpace.quotient_t2Space`,
    `IsFrechetSpace.quotient_metrizableSpace`,
    `IsFrechetSpace.quotient_completeSpace`,
    `LocallyConvex.frechet_quotient_summary`,
    `LocallyConvex.euclideanSpace_quotient_frechet_witness`.
-/

@[expose] public section

open Filter Set Topology UniformSpace
open scoped ComplexOrder

namespace LocallyConvex

section FrechetCharacterization

universe u

variable {𝕜 : Type*} {E : Type u} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]

/-- **Definition C.1.3.1(5) bridge**: a uniform topological vector space over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is a Fréchet space (`IsFrechetSpace 𝕜 E`) if and only
if it is locally convex, complete, and metrizable. -/
theorem isFrechetSpace_iff_locallyConvex_complete_metrizable :
    IsFrechetSpace 𝕜 E ↔
      LocallyConvexSpace ℝ E ∧ CompleteSpace E ∧ TopologicalSpace.MetrizableSpace E := by
  constructor
  · intro h
    have _ : IsFrechetSpace 𝕜 E := h
    have _ : TopologicalSpace.IsCompletelyMetrizableSpace E := h.isCompletelyMetrizableSpace
    exact ⟨h.locallyConvexSpace, h.completeSpace, inferInstance⟩
  · rintro ⟨hLC, hComp, hMet⟩
    have _ : LocallyConvexSpace ℝ E := hLC
    have _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
    have _ : LocallyConvexSpace 𝕜 E := LocallyConvexSpace.of_real
    have _ : PolynormableSpace 𝕜 E := LocallyConvexSpace.toPolynormableSpace
    have _ : FirstCountableTopology E := inferInstance
    have _ : T2Space E := inferInstance
    exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, hComp⟩

/-- **Net-completeness characterization of Fréchet spaces**: a uniform topological vector space over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is a Fréchet space if and only if it is locally convex,
net-complete (`IsNetComplete Set.univ`), and metrizable. -/
theorem isFrechetSpace_iff_locallyConvex_isNetComplete_metrizable :
    IsFrechetSpace 𝕜 E ↔
      LocallyConvexSpace ℝ E ∧ IsNetComplete (Set.univ : Set E) ∧
        TopologicalSpace.MetrizableSpace E := by
  rw [isFrechetSpace_iff_locallyConvex_complete_metrizable]
  constructor
  · rintro ⟨hLC, hComp, hMet⟩
    have _ : T2Space E := inferInstance
    exact ⟨hLC, completeSpace_iff_isNetComplete_univ.mp hComp, hMet⟩
  · rintro ⟨hLC, hNet, hMet⟩
    have _ : T2Space E := inferInstance
    exact ⟨hLC, completeSpace_iff_isNetComplete_univ.mpr hNet, hMet⟩

/-- A locally convex metrizable uniform topological vector space over
$\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ in which every Cauchy sequence converges is a Fréchet
space. -/
theorem isFrechetSpace_of_locallyConvex_cauchySeq_metrizable
    [LocallyConvexSpace ℝ E] [TopologicalSpace.MetrizableSpace E]
    (hseq : ∀ u : ℕ → E, IsCauchyNet u → IsNetConvergent u) :
    IsFrechetSpace 𝕜 E := by
  have _ : (𝓝 (0 : E)).IsCountablyGenerated :=
    metrizableSpace_iff_isCountablyGenerated_nhds_zero.mp inferInstance
  have hcomp : CompleteSpace E := completeSpace_iff_cauchySeq_nat_converges.mpr hseq
  exact isFrechetSpace_iff_locallyConvex_complete_metrizable.mpr
    ⟨inferInstance, hcomp, inferInstance⟩

end FrechetCharacterization

end LocallyConvex
