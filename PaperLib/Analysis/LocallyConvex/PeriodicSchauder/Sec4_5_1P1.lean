/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P1.ExpSchwartzModulated
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P1.ExpSchwartzReal
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P1.ExpSchwartzTorus
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P1.GrothendieckCaveat
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.TorusFourierTensor
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_6_3.ModulatedGroup
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P1.Periodization
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P1.SchwartzBruhatCompact
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P1.SmoothTorus
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P1.TorusOperators
public import PaperLib.Analysis.LocallyConvex.TensorInterop.ProfiniteTensorObstruction

/-!
# Monogenic Periodization on $\mathbb{R}_{>0}$-Modulated Groups

This module exports the monogenic periodization theory on $\mathbb{R}_{>0}$-modulated locally
compact abelian groups `(G, M)` with scaling element $\gamma \in G$ satisfying $|\gamma|_G > 1$ and
continuous character $\chi : G \to_t \mathbb{S}^1$, together with Köthe's Open Mapping Theorem on
locally convex inductive limits, the Lie-group completed projective tensor isomorphism, and
Grothendieck's profinite tensor-inductive limit non-bornologicity theory.

## Main declarations

### Modulated groups and function spaces
- `ModulatedBruhat.ModulatedGroup`, `ModulatedBruhat.ModulatedGroup.kerMod`,
  `ModulatedBruhat.ModulatedGroup.splitEquiv`, `ModulatedBruhat.ModulatedGroup.logSplitEquiv`,
  `ModulatedBruhat.ModulatedGroup.QuotientZPow`,
  `ModulatedBruhat.ModulatedGroup.compactSpace_quotientZPow`:
  $\mathbb{R}_{>0}$-modulated locally compact abelian groups $G \simeq_{t*} G_1 \times
  \mathbb{R}_{>0}$ and compact Hausdorff quotients $G / \gamma^{\mathbb{Z}}$ for $|\gamma|_G > 1$.
- `ModulatedBruhat.modulatedGroupNNRealUnits`, `ModulatedBruhat.modulatedGroupCircleProd`,
  `ModulatedBruhat.modulatedGroupProfiniteProd`,
  `ModulatedBruhat.modulatedGroupIdeleClassGroup`:
  canonical modulated group structures on $\mathbb{R}_{>0}$, $\mathbb{S}^1 \times \mathbb{R}_{>0}$,
  $(\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}) \times \mathbb{R}_{>0}$, and global idele class
  groups `NumberField.IdeleClassGroup (𝓞 K) K`.
- `PeriodicSchauder.SchwartzBruhatCompact`, `PeriodicSchauder.ExpSchwartzPos`,
  `PeriodicSchauder.ExpSchwartzModulated`:
  the Schwartz–Bruhat inductive limit $\mathcal{S}(K)$ on compact abelian groups, the Fréchet space
  $\mathcal{S}_E(\mathbb{R}_{>0})$, and the exponentially decaying Schwartz–Bruhat space
  $\mathcal{S}_E(G)$, with closed $G_1$-isotypic subspaces
  `PeriodicSchauder.ExpSchwartzModulated.isotypicSubmodule`, Fréchet equivalence
  `PeriodicSchauder.ExpSchwartzModulated.isotypicEquivExpSchwartzPos`, Haar isotypic projector
  `PeriodicSchauder.ExpSchwartzModulated.isotypicProjCLM`, and difference operator
  `PeriodicSchauder.ExpSchwartzModulated.diffOpCLM`.

### Monogenic periodization operators and kernel–range structure
- `PeriodicSchauder.periodizeCLM`, `PeriodicSchauder.periodizeSectionCLM`,
  `PeriodicSchauder.surjective_periodizeCLM`, `PeriodicSchauder.isOpenMap_periodizeCLM`,
  `PeriodicSchauder.image_periodize_isotypic_eq`,
  `PeriodicSchauder.isClosed_image_periodize_isotypic`:
  the continuous surjective open periodization operator
  $\Phi_\gamma : \mathcal{S}_E(G) \to_L \mathcal{S}(G / \gamma^{\mathbb{Z}})$ sending
  $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$ onto the closed $G_1$-isotypic subspace of
  $\mathcal{S}(G / \gamma^{\mathbb{Z}})$.
- `PeriodicSchauder.periodizeCharCLM`, `PeriodicSchauder.range_periodizeCharCLM`,
  `PeriodicSchauder.isClosed_range_periodizeCharCLM`,
  `PeriodicSchauder.isOpenMap_rangeRestrict_periodizeCharCLM`:
  the character-projected periodization operator $\Phi_{\chi,\gamma} : \mathcal{S}_E(G) \to_L
  \mathcal{S}(G / \gamma^{\mathbb{Z}})$, its closed range, and its relative openness.
- `PeriodicSchauder.range_diffOpCLM_eq_ker_periodizeCLM`,
  `PeriodicSchauder.isClosed_range_diffOpCLM`,
  `PeriodicSchauder.closure_range_diffOpCLM_eq_ker_periodizeCLM`,
  `PeriodicSchauder.diffOp_isotypic_eq_ker_periodizeChar_inter_isotypic`,
  `PeriodicSchauder.closure_diffOp_isotypic_eq_ker_periodizeChar_inter_isotypic`,
  `PeriodicSchauder.ExpSchwartzModulated.isotypicProjCLM_comp_diffOpCLM`:
  exact equality $\mathrm{range}(P_\gamma) = \ker(\Phi_\gamma)$, closed range of $P_\gamma$,
  commutation of $P_\gamma$ with $G_1$-isotypic projections, and closure characterizations in
  $\mathcal{S}_E(G)$ and $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$.

### Open mapping, Lie tensor isomorphism, and profinite tensor caveat
- `PeriodicSchauder.kothe_openMapping_finalLocallyConvex`,
  `PeriodicSchauder.isOpenMap_of_surjective_expSchwartzModulated_to_schwartzBruhat`:
  Köthe's Open Mapping Theorem from webbed locally convex spaces onto Hausdorff locally convex
  inductive limits of first-countable Baire spaces.
- `PaperLib.PeriodicSchauder.expSchwartzCircleProdEquivCompletedProjectiveTensor`,
  `PaperLib.PeriodicSchauder.bornologicalSpace_completedProjectiveTensor_expSchwartzPos_circle`:
  linear topological isomorphism $\mathcal{S}_E(\mathbb{S}^1 \times \mathbb{R}_{>0}) \simeq_L
  \mathcal{S}_E(\mathbb{R}_{>0}) \widehat{\otimes}_\pi \mathcal{S}(\mathbb{S}^1)$ and bornologicity
  in the compact abelian Lie case.
- `PeriodicSchauder.grothendieck_not_continuousLinearEquiv_inductive_completedProjectiveTensor`,
  `PaperLib.Analysis.LocallyConvex.grothendieck_caveat_cantor_expSchwartzPos`,
  `PaperLib.Analysis.LocallyConvex
    .not_bornologicalSpace_completedProjectiveTensor_cantor_expSchwartzPos`,
  `PaperLib.Analysis.LocallyConvex
    .seqContinuous_periodize_completedProjectiveTensor_cantor`:
  Grothendieck's non-commutation theorem for strict LF-spaces tensor non-normable Fréchet spaces,
  non-bornologicity of $\mathcal{S}(\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}) \widehat{\otimes}_\pi
  \mathcal{S}_E(\mathbb{R}_{>0})$, and sequentially continuous extension of $\Phi_\gamma$.

### Intended-domain non-vacuity witnesses
- `PeriodicSchauder.monogenicPeriodization_nonvacuous_nnrealUnits`,
  `PeriodicSchauder.monogenicPeriodization_nonvacuous_circleProd`,
  `PeriodicSchauder.monogenicPeriodization_nonvacuous_profiniteProd`,
  `PeriodicSchauder.monogenicPeriodization_nonvacuous_ideleClassGroup`:
  joint unconditional instantiations of the full monogenic periodization package on
  $\mathbb{R}_{>0}$, $\mathbb{S}^1 \times \mathbb{R}_{>0}$,
  $(\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}) \times \mathbb{R}_{>0}$, and global idele class
  groups `NumberField.IdeleClassGroup (𝓞 K) K`.
-/

@[expose] public section

noncomputable section

open MeasureTheory NumberField Set Topology
open scoped NNReal

namespace PeriodicSchauder

open ModulatedBruhat

section ConcreteNonVacuity

/-- Bundled statement that a modulated group `(G, M)` admits a scaling element $\gamma \in G$ with
$|\gamma|_G > 1$ for which the periodization operators $\Phi_\gamma$, $\Phi_{\chi,\gamma}$ and the
difference operator $P_\gamma$ simultaneously satisfy surjectivity, openness, closed isotypic image,
closed range and relative openness of $\Phi_{\chi,\gamma}$, closed range of $P_\gamma$, commutation
with $G_1$-isotypic projections, and both closure characterizations for every continuous character
$\chi : G \to_t \mathbb{S}^1$. -/
def HoldsMonogenicPeriodizationPackage {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (M : ModulatedGroup G)
    [MeasurableSpace M.kerMod] [BorelSpace M.kerMod] : Prop :=
  ∃ (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)),
    Function.Surjective (periodizeCLM M γ hγ) ∧
    IsOpenMap (periodizeCLM M γ hγ) ∧
    IsClosed (LinearMap.range (ExpSchwartzModulated.diffOpCLM M γ).toLinearMap :
      Set (ExpSchwartzModulated M)) ∧
    closure (LinearMap.range (ExpSchwartzModulated.diffOpCLM M γ).toLinearMap :
        Set (ExpSchwartzModulated M)) =
      (LinearMap.ker (periodizeCLM M γ hγ).toLinearMap : Set (ExpSchwartzModulated M)) ∧
    ∀ χ : G →ₜ* Circle,
      IsClosed ((periodizeCLM M γ hγ) '' (ExpSchwartzModulated.isotypicSubmodule M χ :
        Set (ExpSchwartzModulated M))) ∧
      IsClosed (LinearMap.range (periodizeCharCLM M γ hγ χ).toLinearMap :
        Set (SchwartzBruhatCompact (ModulatedGroup.QuotientZPow γ))) ∧
      IsOpenMap (periodizeCharCLM M γ hγ χ).rangeRestrict ∧
      (ExpSchwartzModulated.isotypicProjCLM M χ).comp (ExpSchwartzModulated.diffOpCLM M γ) =
        (ExpSchwartzModulated.diffOpCLM M γ).comp (ExpSchwartzModulated.isotypicProjCLM M χ) ∧
      closure {f : ExpSchwartzModulated.isotypicSubmodule M χ |
          ∃ φ : ExpSchwartzModulated.isotypicSubmodule M χ,
            ExpSchwartzModulated.diffOpCLM M γ φ.1 = f.1} =
        {f : ExpSchwartzModulated.isotypicSubmodule M χ |
          f.1 ∈ LinearMap.ker (periodizeCharCLM M γ hγ χ).toLinearMap}

/-- Every $\mathbb{R}_{>0}$-modulated group `(G, M)` equipped with the Borel $\sigma$-algebra on
`M.kerMod` satisfies `HoldsMonogenicPeriodizationPackage M`, witnessed by $\gamma = \tau(e)$. -/
theorem holdsMonogenicPeriodizationPackage_of_modulatedGroup {G : Type*} [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (M : ModulatedGroup G)
    [MeasurableSpace M.kerMod] [BorelSpace M.kerMod] :
    HoldsMonogenicPeriodizationPackage M := by
  let γ : G := M.expSec 1
  have hγ : 1 < nnrealUnitsToReal (M.mod γ) := by
    change 1 < nnrealUnitsToReal (M.mod (M.sec (expNNRealUnits 1)))
    rw [M.mod_sec, nnrealUnitsToReal_expNNRealUnits]
    exact Real.one_lt_exp_iff.mpr zero_lt_one
  refine ⟨γ, hγ,
    surjective_periodizeCLM M γ hγ,
    isOpenMap_periodizeCLM M γ hγ,
    isClosed_range_diffOpCLM M γ hγ,
    closure_range_diffOpCLM_eq_ker_periodizeCLM M γ hγ,
    fun χ ↦ ⟨isClosed_image_periodize_isotypic M γ hγ χ,
      isClosed_range_periodizeCharCLM M γ hγ χ,
      isOpenMap_rangeRestrict_periodizeCharCLM M γ hγ χ,
      ExpSchwartzModulated.isotypicProjCLM_comp_diffOpCLM M χ γ,
      closure_diffOp_isotypic_eq_ker_periodizeChar_inter_isotypic M γ hγ χ⟩⟩

/-- Concrete non-vacuity witness on $G = \mathbb{R}_{>0}$ (`modulatedGroupNNRealUnits`). -/
theorem monogenicPeriodization_nonvacuous_nnrealUnits :
    let _ : MeasurableSpace modulatedGroupNNRealUnits.kerMod :=
      borel modulatedGroupNNRealUnits.kerMod
    have _ : BorelSpace modulatedGroupNNRealUnits.kerMod := ⟨rfl⟩
    HoldsMonogenicPeriodizationPackage modulatedGroupNNRealUnits := by
  let _ : MeasurableSpace modulatedGroupNNRealUnits.kerMod :=
    borel modulatedGroupNNRealUnits.kerMod
  have _ : BorelSpace modulatedGroupNNRealUnits.kerMod := ⟨rfl⟩
  exact holdsMonogenicPeriodizationPackage_of_modulatedGroup modulatedGroupNNRealUnits

/-- Concrete non-vacuity witness on the compact-Lie modulated group
$G = \mathbb{S}^1 \times \mathbb{R}_{>0}$ (`modulatedGroupCircleProd`). -/
theorem monogenicPeriodization_nonvacuous_circleProd :
    let _ : MeasurableSpace modulatedGroupCircleProd.kerMod :=
      borel modulatedGroupCircleProd.kerMod
    have _ : BorelSpace modulatedGroupCircleProd.kerMod := ⟨rfl⟩
    HoldsMonogenicPeriodizationPackage modulatedGroupCircleProd := by
  let _ : MeasurableSpace modulatedGroupCircleProd.kerMod :=
    borel modulatedGroupCircleProd.kerMod
  have _ : BorelSpace modulatedGroupCircleProd.kerMod := ⟨rfl⟩
  exact holdsMonogenicPeriodizationPackage_of_modulatedGroup modulatedGroupCircleProd

/-- Concrete non-vacuity witness on the non-Lie profinite modulated group
$G = (\prod_{\mathbb{N}} \mathbb{Z}/2\mathbb{Z}) \times \mathbb{R}_{>0}$
(`modulatedGroupProfiniteProd`). -/
theorem monogenicPeriodization_nonvacuous_profiniteProd :
    let _ : MeasurableSpace modulatedGroupProfiniteProd.kerMod :=
      borel modulatedGroupProfiniteProd.kerMod
    have _ : BorelSpace modulatedGroupProfiniteProd.kerMod := ⟨rfl⟩
    HoldsMonogenicPeriodizationPackage modulatedGroupProfiniteProd := by
  let _ : MeasurableSpace modulatedGroupProfiniteProd.kerMod :=
    borel modulatedGroupProfiniteProd.kerMod
  have _ : BorelSpace modulatedGroupProfiniteProd.kerMod := ⟨rfl⟩
  exact holdsMonogenicPeriodizationPackage_of_modulatedGroup modulatedGroupProfiniteProd

/-- Concrete arithmetic non-vacuity witness on the global idele class group
`NumberField.IdeleClassGroup (𝓞 K) K` (`modulatedGroupIdeleClassGroup K w`) for every number field
$K$ and infinite place $w$ of $K$. -/
theorem monogenicPeriodization_nonvacuous_ideleClassGroup (K : Type*) [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) :
    let _ : MeasurableSpace (modulatedGroupIdeleClassGroup K w).kerMod :=
      borel (modulatedGroupIdeleClassGroup K w).kerMod
    have _ : BorelSpace (modulatedGroupIdeleClassGroup K w).kerMod := ⟨rfl⟩
    HoldsMonogenicPeriodizationPackage (modulatedGroupIdeleClassGroup K w) := by
  let _ : MeasurableSpace (modulatedGroupIdeleClassGroup K w).kerMod :=
    borel (modulatedGroupIdeleClassGroup K w).kerMod
  have _ : BorelSpace (modulatedGroupIdeleClassGroup K w).kerMod := ⟨rfl⟩
  exact holdsMonogenicPeriodizationPackage_of_modulatedGroup (modulatedGroupIdeleClassGroup K w)

end ConcreteNonVacuity

end PeriodicSchauder
