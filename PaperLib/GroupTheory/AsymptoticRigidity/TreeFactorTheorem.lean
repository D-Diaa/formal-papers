/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.AsymptoticRigidity.TreeBoundaryRigidity
public import PaperLib.GroupTheory.Geometric.TreeProductLattice.BoundaryDescent
public import TauCeti.GroupTheory.Amenable.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Prod
import PaperLib.GroupTheory.Amenable.CompactMetrizable
import PaperLib.GroupTheory.AsymptoticRigidity.TreeBoundaryDescent
import PaperLib.GroupTheory.AsymptoticRigidity.TreeSimplicity

/-!
# Normal Subgroup Factor Theorem and Amenability of Proper Quotients

We combine the `Λ`-equivariant Borel boundary map (`exists_treeProd_boundaryMap_of_pEquivariant`)
with the boundary `σ`-algebra dichotomy (`TreeBoundary.boundary_sigmaAlgebra_dichotomy`) and
stationary Hahn rigidity (`TreeBoundary.hahn_rigidity`) to prove the Burger--Mozes / Bader--Shalom
factor theorem under standard Lean axioms: for finite alphabets `X`, `Y` with `3 ≤ |X|`, `3 ≤ |Y|`,
any discrete cocompact lattice `Λ ≤ AltTreeGroup X × AltTreeGroup Y` with dense coordinate
projections, and any nontrivial normal subgroup `N ⊴ Λ`, `Λ ⧸ N` is amenable (`TauCeti.Amenable`).

## Main definitions and results

- `PaperLib.GroupTheory.AsymptoticRigidity.treeProdAct`,
  `PaperLib.GroupTheory.AsymptoticRigidity.factorMap`,
  `PaperLib.GroupTheory.AsymptoticRigidity.factorMeasure`
- `PaperLib.GroupTheory.AsymptoticRigidity.factorMap_ae_equivariant`,
  `PaperLib.GroupTheory.AsymptoticRigidity.prodMeasure_map_act_le`
- `PaperLib.GroupTheory.AsymptoticRigidity.factorMeasure_stationary₂`,
  `PaperLib.GroupTheory.AsymptoticRigidity.factorMeasure_stationary₁`,
  `PaperLib.GroupTheory.AsymptoticRigidity.factorMeasure_ergodic₂`,
  `PaperLib.GroupTheory.AsymptoticRigidity.factorMeasure_ergodic₁`
- `PaperLib.GroupTheory.AsymptoticRigidity.amenable_quotient_of_normal_ne_bot`,
  `PaperLib.GroupTheory.AsymptoticRigidity.amenable_quotient_of_finiteIndex_normal_ne_bot`,
  `PaperLib.GroupTheory.AsymptoticRigidity.amenable_quotient_of_embed_normal_ne_bot`

## References

- M. Burger and S. Mozes, *Lattices in product of trees*, Publ. Math. IHÉS **92** (2000),
  151–194, DOI `10.1007/bf02698916`.
- U. Bader and Y. Shalom, *Factor and normal subgroup theorems for lattices in products of
  groups*, Invent. Math. **163** (2006), 415–454, DOI `10.1007/s00222-005-0469-5`.
- C. Druţu and M. Kapovich, *Geometric Group Theory*, AMS Colloquium Publications **63** (2018),
  DOI `10.1090/coll/063`.
-/

public section

open MeasureTheory Topology Filter Set
open Group.BurgerMozes PaperLib.Analysis PaperLib.GroupTheory.Amenable
open PaperLib.GroupTheory.Geometric
open scoped ENNReal NNReal BigOperators

namespace PaperLib.GroupTheory.AsymptoticRigidity

/-! ### 1. Factor Map, Factor Measure, and Quasi-Invariance -/

section FactorMapAndMeasure

/-- Diagonal action of `g : AltTreeGroup X × AltTreeGroup Y` on
`Ω.Dom × (TreeBoundary X × TreeBoundary Y)`. -/
@[expose] noncomputable def treeProdAct
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (g : AltTreeGroup X × AltTreeGroup Y)
    (p : Ω.Dom × (TreeBoundary X × TreeBoundary Y)) :
    Ω.Dom × (TreeBoundary X × TreeBoundary Y) :=
  (g • p.fst, g.fst • p.snd.fst, g.snd • p.snd.snd)

/-- Borel factor map `Ω.Dom × (TreeBoundary X × TreeBoundary Y) → Ω.Dom × StateSpace Z`
associated with a boundary map `ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z`. -/
@[expose] noncomputable def factorMap
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    {Z : Type*} [TopologicalSpace Z]
    (ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z)
    (p : Ω.Dom × (TreeBoundary X × TreeBoundary Y)) :
    Ω.Dom × StateSpace Z :=
  (p.fst, ψ (p.fst.val.fst⁻¹ • p.snd.fst, p.fst.val.snd⁻¹ • p.snd.snd))

/-- Factor probability measure `(factorMap Ω ψ)_* (Ω.quotMeasure × ν_X × ν_Y)` on
`Ω.Dom × StateSpace Z`. -/
@[expose] noncomputable def factorMeasure
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    {Z : Type*} [TopologicalSpace Z]
    (ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z) :
    Measure (Ω.Dom × StateSpace Z) :=
  (Ω.quotMeasure.prod
    ((TreeBoundary.visualMeasure X).prod (TreeBoundary.visualMeasure Y))).map
    (factorMap Ω ψ)

private lemma measurable_treeProdAct
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (g : AltTreeGroup X × AltTreeGroup Y) : Measurable (treeProdAct Ω g) :=
  ((continuous_const_smul g).measurable.comp measurable_fst).prodMk
    (((continuous_const_smul g.fst).measurable.comp (measurable_fst.comp measurable_snd)).prodMk
      ((continuous_const_smul g.snd).measurable.comp (measurable_snd.comp measurable_snd)))

@[local fun_prop]
private lemma factorMap_measurable
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    {Z : Type*} [TopologicalSpace Z]
    {ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z} (hψ_meas : Measurable ψ) :
    Measurable (factorMap Ω ψ) :=
  measurable_fst.prodMk (hψ_meas.comp
    ((continuous_smul.comp ((continuous_inv.comp (continuous_fst.comp
      ((TreeProdFundDom.continuous_domVal Ω).comp continuous_fst))).prodMk
      (continuous_fst.comp continuous_snd))).measurable.prodMk
    (continuous_smul.comp ((continuous_inv.comp (continuous_snd.comp
      ((TreeProdFundDom.continuous_domVal Ω).comp continuous_fst))).prodMk
      (continuous_snd.comp continuous_snd))).measurable))

private lemma factorMeasure_isProbability
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 1 ≤ Fintype.card X) (hY : 1 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    {Z : Type*} [TopologicalSpace Z] {ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z}
    (hψ_meas : Measurable ψ) : IsProbabilityMeasure (factorMeasure Ω ψ) := by
  have _ := TreeBoundary.isProbabilityMeasure_visualMeasure (X := X) hX
  have _ := TreeBoundary.isProbabilityMeasure_visualMeasure (X := Y) hY
  exact ⟨by rw [factorMeasure, Measure.map_apply (factorMap_measurable Ω hψ_meas) .univ,
    Set.preimage_univ, measure_univ]⟩

private lemma visualMeasure_map_smul_le {Z : Type*} [Fintype Z] [DecidableEq Z]
    (hZ : 1 ≤ Fintype.card Z) (h : AltTreeGroup Z) :
    (TreeBoundary.visualMeasure Z).map (fun ξ ↦ h • ξ) ≤
      (((2 * Fintype.card Z - 1 : ℕ) : ℝ≥0∞) ^ FreeGroup.norm (h 1)) •
        TreeBoundary.visualMeasure Z := by
  rw [TreeBoundary.map_smul_visualMeasure hZ h]; refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [withDensity_apply _ hs, smul_apply, smul_eq_mul, ← setLIntegral_const s _]
  refine lintegral_mono fun ξ ↦ (TreeBoundary.visualJac_le hZ h ξ).trans_eq ?_
  rw [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- If `ψ` is `(ν_X × ν_Y)`-a.e. `Λ`-equivariant modulo `N`, then for every `g` in
`AltTreeGroup X × AltTreeGroup Y`, `factorMap Ω ψ` intertwines `treeProdAct Ω g` with
`Ω.inducedSMul N g` almost everywhere with respect to `Ω.quotMeasure × ν_X × ν_Y`. -/
theorem factorMap_ae_equivariant
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (N : Subgroup Λ) [N.Normal]
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z]
    {ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z} (hψ_meas : Measurable ψ)
    (hψ_eq : ∀ γ : Λ,
      ∀ᵐ b ∂((TreeBoundary.visualMeasure X).prod (TreeBoundary.visualMeasure Y)),
        ψ (γ.val.fst • b.fst, γ.val.snd • b.snd) = (QuotientGroup.mk γ : Λ ⧸ N) • ψ b)
    (g : AltTreeGroup X × AltTreeGroup Y) :
    ∀ᵐ p ∂(Ω.quotMeasure.prod
        ((TreeBoundary.visualMeasure X).prod (TreeBoundary.visualMeasure Y))),
      factorMap Ω ψ (treeProdAct Ω g p) = Ω.inducedSMul N g (factorMap Ω ψ p) := by
  have hXc : 1 ≤ Fintype.card X := by omega
  have hYc : 1 ≤ Fintype.card Y := by omega
  have _ := TreeBoundary.isProbabilityMeasure_visualMeasure (X := X) hXc
  have _ := TreeBoundary.isProbabilityMeasure_visualMeasure (X := Y) hYc
  have hΦ_meas := factorMap_measurable Ω hψ_meas
  have hbad_m : MeasurableSet {p | factorMap Ω ψ (treeProdAct Ω g p) ≠
      Ω.inducedSMul N g (factorMap Ω ψ p)} :=
    (measurableSet_eq_fun (hΦ_meas.comp (measurable_treeProdAct Ω g))
      ((Ω.continuous_inducedSMul_const N g).measurable.comp hΦ_meas)).compl
  rw [ae_iff, Measure.prod_apply hbad_m]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hbad_m)).mpr
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.zero_apply]; let lam := Ω.cocycle g x
  have hcoc : (g • x).val⁻¹ * g = lam.val * x.val⁻¹ := by
    have h1 := Ω.fundAction_mul_cocycle g x; rw [← Ω.smul_def] at h1
    calc (g • x).val⁻¹ * g = (g • x).val⁻¹ * (g * x.val) * x.val⁻¹ := by group
      _ = (g • x).val⁻¹ * ((g • x).val * lam.val) * x.val⁻¹ := by rw [h1]
      _ = lam.val * x.val⁻¹ := by group
  have hae_b := ((TreeBoundary.quasiMeasurePreserving_smul hXc x.val.fst⁻¹).prodMap
    (TreeBoundary.quasiMeasurePreserving_smul hYc x.val.snd⁻¹)).ae (hψ_eq lam)
  rw [ae_iff] at hae_b; refine measure_mono_null ?_ hae_b
  intro b hb heq; apply hb; refine Prod.ext (by simp [factorMap, treeProdAct]) ?_
  rw [Ω.inducedSMul_snd]
  change ψ ((g • x).val.fst⁻¹ • (g.fst • b.fst), (g • x).val.snd⁻¹ • (g.snd • b.snd)) =
    (QuotientGroup.mk lam : Λ ⧸ N) • ψ (x.val.fst⁻¹ • b.fst, x.val.snd⁻¹ • b.snd)
  have h1 : (g • x).val.fst⁻¹ * g.fst = lam.val.fst * x.val.fst⁻¹ := congrArg Prod.fst hcoc
  have h2 : (g • x).val.snd⁻¹ * g.snd = lam.val.snd * x.val.snd⁻¹ := congrArg Prod.snd hcoc
  rw [← mul_smul, ← mul_smul, h1, h2, mul_smul, mul_smul]; exact heq

/-- Uniform Radon--Nikodym upper bound for the pushforward of `Ω.quotMeasure × ν_X × ν_Y`
under `treeProdAct Ω g`. -/
theorem prodMeasure_map_act_le
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (g : AltTreeGroup X × AltTreeGroup Y) :
    (Ω.quotMeasure.prod
        ((TreeBoundary.visualMeasure X).prod (TreeBoundary.visualMeasure Y))).map
        (treeProdAct Ω g) ≤
      ((((2 * Fintype.card X - 1 : ℕ) : ℝ≥0∞) ^ FreeGroup.norm (g.fst 1)) *
        (((2 * Fintype.card Y - 1 : ℕ) : ℝ≥0∞) ^ FreeGroup.norm (g.snd 1))) •
        (Ω.quotMeasure.prod
          ((TreeBoundary.visualMeasure X).prod (TreeBoundary.visualMeasure Y))) := by
  have hXc : 1 ≤ Fintype.card X := by omega
  have hYc : 1 ≤ Fintype.card Y := by omega
  have _ := Ω.smulInvariantMeasure_quotMeasure hX hY
  let m := Ω.quotMeasure; let m₁ := TreeBoundary.visualMeasure X
  let m₂ := TreeBoundary.visualMeasure Y
  have _ := TreeBoundary.isProbabilityMeasure_visualMeasure (X := X) hXc
  have _ := TreeBoundary.isProbabilityMeasure_visualMeasure (X := Y) hYc
  rw [show treeProdAct Ω g = Prod.map (g • ·)
        (Prod.map (fun ξ : TreeBoundary X ↦ g.fst • ξ) (fun ξ : TreeBoundary Y ↦ g.snd • ξ))
      from rfl,
    ← Measure.map_prod_map m (m₁.prod m₂) (continuous_const_smul g).measurable
      ((continuous_const_smul g.fst).measurable.prodMap (continuous_const_smul g.snd).measurable),
    ← Measure.map_prod_map m₁ m₂ (continuous_const_smul g.fst).measurable
      (continuous_const_smul g.snd).measurable,
    (MeasureTheory.measurePreserving_smul g m).map_eq]
  calc m.prod ((m₁.map (g.fst • ·)).prod (m₂.map (g.snd • ·)))
      ≤ m.prod (((((2 * Fintype.card X - 1 : ℕ) : ℝ≥0∞) ^ FreeGroup.norm (g.fst 1)) • m₁).prod
          ((((2 * Fintype.card Y - 1 : ℕ) : ℝ≥0∞) ^ FreeGroup.norm (g.snd 1)) • m₂)) :=
        Measure.prod_mono le_rfl (Measure.prod_mono
          (visualMeasure_map_smul_le hXc g.fst) (visualMeasure_map_smul_le hYc g.snd))
    _ = _ := by
        rw [Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_smul_right,
          Measure.prod_smul_right, smul_smul]

end FactorMapAndMeasure

/-! ### 2. Coordinate-Swap Helpers and Factor-Measure Stationarity & Ergodicity -/

section StationarityAndErgodicity

private lemma inducedSMul_comm
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (N : Subgroup Λ) [N.Normal] {W : Type*} [MulAction (Λ ⧸ N) W]
    (g₁ : AltTreeGroup X) (g₂ : AltTreeGroup Y) (y : Ω.Dom × W) :
    Ω.inducedSMul N (g₁, 1) (Ω.inducedSMul N (1, g₂) y) =
      Ω.inducedSMul N (1, g₂) (Ω.inducedSMul N (g₁, 1) y) := by
  rw [← Ω.inducedSMul_mul, ← Ω.inducedSMul_mul]
  exact congrArg (fun g ↦ Ω.inducedSMul N g y) (Prod.ext (by simp) (by simp))

private lemma factorMeasure_qmp
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (N : Subgroup Λ) [N.Normal]
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z]
    {ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z} (hψ_meas : Measurable ψ)
    (hψ_eq : ∀ γ : Λ,
      ∀ᵐ b ∂((TreeBoundary.visualMeasure X).prod (TreeBoundary.visualMeasure Y)),
        ψ (γ.val.fst • b.fst, γ.val.snd • b.snd) = (QuotientGroup.mk γ : Λ ⧸ N) • ψ b) :
    ∀ g : AltTreeGroup X × AltTreeGroup Y, (factorMeasure Ω ψ).map (Ω.inducedSMul N g) ≤
      ((((2 * Fintype.card X - 1 : ℕ) : ℝ≥0∞) ^ FreeGroup.norm (g.fst 1)) *
        (((2 * Fintype.card Y - 1 : ℕ) : ℝ≥0∞) ^ FreeGroup.norm (g.snd 1))) •
        factorMeasure Ω ψ := fun g ↦ by
  have hΦ_meas := factorMap_measurable Ω hψ_meas
  rw [show (factorMeasure Ω ψ).map (Ω.inducedSMul N g) = ((Ω.quotMeasure.prod
      ((TreeBoundary.visualMeasure X).prod (TreeBoundary.visualMeasure Y))).map
      (treeProdAct Ω g)).map (factorMap Ω ψ) from by
    rw [factorMeasure, Measure.map_map (Ω.continuous_inducedSMul_const N g).measurable hΦ_meas,
      Measure.map_map hΦ_meas (measurable_treeProdAct Ω g)]
    exact Measure.map_congr
      ((factorMap_ae_equivariant hX hY Ω N hψ_meas hψ_eq g).mono fun _ hp ↦ hp.symm)]
  exact (Measure.map_mono (prodMeasure_map_act_le hX hY Ω g) hΦ_meas).trans_eq
    (Measure.map_smul _ hΦ_meas.aemeasurable)

private lemma not_subset_compact_endStab {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) :
    ∀ K : Set (AltTreeGroup X), IsCompact K →
      ¬ (TreeBoundary.endStab X x₀ : Set (AltTreeGroup X)) ⊆ K := fun _ hK hsub ↦
  TreeBoundary.not_isCompact_endStab x₀
    (hK.of_isClosed_subset (TreeBoundary.isClosed_endStab x₀) hsub)

private lemma symmDiff_preimage_iUnion_subset {α : Type*} (f : α → α) (U : ℕ → Set α) :
    symmDiff (f ⁻¹' (⋃ i, U i)) (⋃ i, U i) ⊆ ⋃ i, symmDiff (f ⁻¹' (U i)) (U i) := fun _ ha ↦ by
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Set.mem_preimage, Set.mem_iUnion] at h1 h2 <;>
    obtain ⟨i, hi⟩ := h1
  · exact Set.mem_iUnion.mpr ⟨i, Or.inl ⟨hi, fun h ↦ h2 ⟨i, h⟩⟩⟩
  · exact Set.mem_iUnion.mpr ⟨i, Or.inr ⟨hi, fun h ↦ h2 ⟨i, h⟩⟩⟩

private lemma false_of_ne_one_ae_cyl_iff {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) {h : AltTreeGroup X} (hh_ne : h ≠ 1)
    (hh_cyl : ∀ u : FreeGroup X, ∀ᵐ ξ ∂(TreeBoundary.visualMeasure X),
      h • ξ ∈ TreeBoundary.cyl u ↔ ξ ∈ TreeBoundary.cyl u) : False := by
  obtain ⟨ξ₀, hξ₀⟩ : ∃ ξ₀ : TreeBoundary X, h • ξ₀ ≠ ξ₀ := by
    by_contra hall; push Not at hall; exact hh_ne (TreeBoundary.smul_faithful (by omega) hall)
  obtain ⟨k, hk⟩ : ∃ k : ℕ, TreeBoundary.ray (h • ξ₀) k ≠ TreeBoundary.ray ξ₀ k := by
    by_contra hall; push Not at hall; exact hξ₀ (TreeBoundary.ext_of_ray hall)
  let u := TreeBoundary.ray ξ₀ k
  let O : Set (TreeBoundary X) :=
    TreeBoundary.cyl u ∩ (fun ξ : TreeBoundary X ↦ h • ξ) ⁻¹' (TreeBoundary.cyl u)ᶜ
  obtain ⟨r, hr⟩ := TreeBoundary.mem_nhds_iff_exists_cyl.mp (((TreeBoundary.isOpen_cyl u).inter
    ((TreeBoundary.isClosed_cyl u).isOpen_compl.preimage (continuous_const_smul h))).mem_nhds
      ⟨TreeBoundary.cyl_ray_mem ξ₀ k, by
        simpa [TreeBoundary.mem_cyl_iff, u, TreeBoundary.norm_ray] using hk⟩)
  let v := TreeBoundary.ray ξ₀ (r + 1)
  have hv_ne : v ≠ 1 := fun h1 ↦ by
    have hnr := TreeBoundary.norm_ray ξ₀ (r + 1); dsimp only [v] at h1
    rw [h1, FreeGroup.norm_one] at hnr; omega
  have hv_sub : TreeBoundary.cyl v ⊆ O := fun ξ hξ ↦ hr (by
    rw [TreeBoundary.mem_cyl_iff, TreeBoundary.norm_ray] at hξ ⊢
    calc TreeBoundary.ray ξ r = parent (TreeBoundary.ray ξ (r + 1)) :=
          (TreeBoundary.parent_ray_succ ξ r).symm
      _ = parent (TreeBoundary.ray ξ₀ (r + 1)) := congrArg parent hξ
      _ = TreeBoundary.ray ξ₀ r := TreeBoundary.parent_ray_succ ξ₀ r)
  have hO_pos : 0 < TreeBoundary.visualMeasure X O := lt_of_lt_of_le (by
    rw [TreeBoundary.visualMeasure_cyl (by omega) hv_ne]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)))) (measure_mono hv_sub)
  have hO_zero : TreeBoundary.visualMeasure X O = 0 := by
    have hae := hh_cyl u; rw [ae_iff] at hae
    refine measure_mono_null ?_ hae; intro ξ hξO heq; exact hξO.2 (heq.mpr hξO.1)
  exact hO_pos.ne' hO_zero

/-- The factor measure `factorMeasure Ω ψ` is stationary for `TreeBoundary.stationaryMeasure Y y₀`
under the second-factor induced action `Ω.inducedSMul N (1, g₂)`. -/
theorem factorMeasure_stationary₂
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (N : Subgroup Λ) [N.Normal] (y₀ : Y)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z]
    {ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z} (hψ_meas : Measurable ψ)
    (hψ_eq : ∀ γ : Λ,
      ∀ᵐ b ∂((TreeBoundary.visualMeasure X).prod (TreeBoundary.visualMeasure Y)),
        ψ (γ.val.fst • b.fst, γ.val.snd • b.snd) = (QuotientGroup.mk γ : Λ ⧸ N) • ψ b) :
    ((TreeBoundary.stationaryMeasure Y y₀).prod (factorMeasure Ω ψ)).map
      (fun p : AltTreeGroup Y × (Ω.Dom × StateSpace Z) ↦ Ω.inducedSMul N (1, p.fst) p.snd) =
      factorMeasure Ω ψ := by
  have _ := Ω.smulInvariantMeasure_quotMeasure hX hY
  let m := Ω.quotMeasure; let B₁ := TreeBoundary X; let B₂ := TreeBoundary Y
  let m₁ := TreeBoundary.visualMeasure X; let m₂ := TreeBoundary.visualMeasure Y
  let μB := m₁.prod m₂; let μProd := m.prod μB; have hΦ_meas := factorMap_measurable Ω hψ_meas
  have _ := TreeBoundary.isProbabilityMeasure_visualMeasure (X := X) (by omega)
  have _ := TreeBoundary.isProbabilityMeasure_visualMeasure (X := Y) (by omega)
  have _ := TreeBoundary.isProbabilityMeasure_stationaryMeasure (X := Y) y₀
  have _ := factorMeasure_isProbability (by omega) (by omega) Ω hψ_meas
  have hact_m : Measurable (fun p : AltTreeGroup Y × (Ω.Dom × StateSpace Z) ↦
      Ω.inducedSMul N (1, p.fst) p.snd) := (Ω.continuous_inducedSMul N).measurable.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  ext S hS; rw [Measure.map_apply hact_m hS, Measure.prod_apply (hS.preimage hact_m)]
  have hE_m : MeasurableSet (factorMap Ω ψ ⁻¹' S) := hS.preimage hΦ_meas
  let I : Ω.Dom × (B₁ × B₂) → ℝ≥0∞ := (factorMap Ω ψ ⁻¹' S).indicator 1
  simp_rw [show ∀ g₂ : AltTreeGroup Y, factorMeasure Ω ψ (Prod.mk g₂ ⁻¹' ((fun p :
      AltTreeGroup Y × (Ω.Dom × StateSpace Z) ↦ Ω.inducedSMul N (1, p.fst) p.snd) ⁻¹' S)) =
      ∫⁻ x, ∫⁻ b₁, ∫⁻ b₂, I (x, b₁, g₂ • b₂) ∂m₂ ∂m₁ ∂m from fun g₂ ↦ by
    have hmap_eq : (factorMeasure Ω ψ).map (Ω.inducedSMul N (1, g₂)) =
        (μProd.map (treeProdAct Ω (1, g₂))).map (factorMap Ω ψ) := by
      rw [factorMeasure, Measure.map_map (Ω.continuous_inducedSMul_const N (1, g₂)).measurable
        hΦ_meas, Measure.map_map hΦ_meas (measurable_treeProdAct Ω (1, g₂))]
      exact Measure.map_congr
        ((factorMap_ae_equivariant hX hY Ω N hψ_meas hψ_eq (1, g₂)).mono fun _ hp ↦ hp.symm)
    change factorMeasure Ω ψ ((Ω.inducedSMul N (1, g₂)) ⁻¹' S) = _
    rw [← Measure.map_apply (Ω.continuous_inducedSMul_const N (1, g₂)).measurable hS, hmap_eq,
      Measure.map_apply hΦ_meas hS, Measure.map_apply (measurable_treeProdAct Ω (1, g₂)) hE_m,
      Measure.prod_apply_symm (hE_m.preimage (measurable_treeProdAct Ω (1, g₂)))]
    let E' : Set (Ω.Dom × (B₁ × B₂)) :=
      {p | (p.fst, p.snd.fst, g₂ • p.snd.snd) ∈ factorMap Ω ψ ⁻¹' S}
    have hEm' : MeasurableSet E' := hE_m.preimage (measurable_fst.prodMk ((measurable_fst.comp
      measurable_snd).prodMk ((continuous_const_smul g₂).measurable.comp
      (measurable_snd.comp measurable_snd))))
    have h1 : ∀ b : B₁ × B₂, m {x : Ω.Dom | treeProdAct Ω (1, g₂) (x, b) ∈ factorMap Ω ψ ⁻¹' S} =
        m ((fun x ↦ (x, b)) ⁻¹' E') := fun b ↦ by
      rw [show {x : Ω.Dom | treeProdAct Ω (1, g₂) (x, b) ∈ factorMap Ω ψ ⁻¹' S} =
          (((1 : AltTreeGroup X), g₂) • ·) ⁻¹' ((fun x ↦ (x, b)) ⁻¹' E') from
        by ext x; simp [treeProdAct, E']]; exact MeasureTheory.measure_preimage_smul m (1, g₂) _
    change ∫⁻ b, m {x : Ω.Dom | treeProdAct Ω (1, g₂) (x, b) ∈ factorMap Ω ψ ⁻¹' S} ∂μB = _
    simp_rw [h1]; rw [← Measure.prod_apply_symm hEm', Measure.prod_apply hEm']
    congr 1; funext x; rw [Measure.prod_apply (hEm'.preimage measurable_prodMk_left)]
    congr 1; funext b₁; exact (lintegral_indicator_one ((hEm'.preimage
      measurable_prodMk_left).preimage measurable_prodMk_left)).symm]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable <| Measurable.lintegral_prod_right'
    (ν := m₁) (Measurable.lintegral_prod_right' (ν := m₂) ((measurable_const.indicator hE_m).comp
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_snd.comp measurable_fst).prodMk (continuous_smul.measurable.comp
          ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
            measurable_snd)))))))]
  simp_rw [show ∀ x : Ω.Dom, ∫⁻ g₂, (∫⁻ b₁, ∫⁻ b₂, I (x, b₁, g₂ • b₂) ∂m₂ ∂m₁)
      ∂(TreeBoundary.stationaryMeasure Y y₀) = μB (Prod.mk x ⁻¹' (factorMap Ω ψ ⁻¹' S)) from
    fun x ↦ by
      rw [lintegral_lintegral_swap (Measurable.lintegral_prod_right' ((measurable_const.indicator
        hE_m).comp (measurable_const.prodMk ((measurable_snd.comp measurable_fst).prodMk
        (continuous_smul.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
        measurable_snd)))))).aemeasurable]
      simp_rw [show ∀ b₁ : B₁, ∫⁻ g₂, ∫⁻ b₂, I (x, b₁, g₂ • b₂) ∂m₂
          ∂(TreeBoundary.stationaryMeasure Y y₀) =
          m₂ (Prod.mk b₁ ⁻¹' (Prod.mk x ⁻¹' (factorMap Ω ψ ⁻¹' S))) from fun b₁ ↦ by
        let T : Set B₂ := Prod.mk b₁ ⁻¹' (Prod.mk x ⁻¹' (factorMap Ω ψ ⁻¹' S))
        have hT : MeasurableSet T :=
          (hE_m.preimage measurable_prodMk_left).preimage measurable_prodMk_left
        have hst := congrArg (fun ν : Measure B₂ ↦ ν T)
          (TreeBoundary.stationaryMeasure_visualMeasure hY y₀)
        rw [Measure.map_apply continuous_smul.measurable hT,
          Measure.prod_apply (hT.preimage continuous_smul.measurable)] at hst
        rw [← hst]; congr 1; funext g₂
        rw [← lintegral_indicator_one ((hT.preimage continuous_smul.measurable).preimage
          measurable_prodMk_left)]; rfl]
      exact (Measure.prod_apply (hE_m.preimage measurable_prodMk_left)).symm]
  rw [← Measure.prod_apply hE_m, factorMeasure, Measure.map_apply hΦ_meas hS]

private lemma subgroup_normal_map_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (N : Subgroup G) [N.Normal] : (N.map e.toMonoidHom).Normal where
  conj_mem k hk h := by rcases hk with ⟨n, hn, rfl⟩; exact ⟨e.symm h * n * (e.symm h)⁻¹,
    Subgroup.Normal.conj_mem n hn (e.symm h), by simp⟩

private noncomputable def swapSpaceHomeo
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    {Z : Type*} [TopologicalSpace Z] : (Ω.Dom × StateSpace Z) ≃ₜ (Ω.swap.Dom × StateSpace Z) :=
  Ω.swapDom.prodCongr (Homeomorph.refl _)

private lemma factorMeasure_swap_eq
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    {Z : Type*} [TopologicalSpace Z] {ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z}
    (hψ_meas : Measurable ψ) :
    (factorMeasure Ω ψ).map (swapSpaceHomeo Ω) = factorMeasure Ω.swap (ψ ∘ Prod.swap) := by
  have _ := TreeBoundary.isProbabilityMeasure_visualMeasure (X := X) (by omega)
  have _ := TreeBoundary.isProbabilityMeasure_visualMeasure (X := Y) (by omega)
  have hswB_mp : MeasurePreserving (Prod.map Ω.swapDom Prod.swap)
      (Ω.quotMeasure.prod ((TreeBoundary.visualMeasure X).prod (TreeBoundary.visualMeasure Y)))
      (Ω.swap.quotMeasure.prod ((TreeBoundary.visualMeasure Y).prod
        (TreeBoundary.visualMeasure X))) :=
    Ω.measurePreserving_swapDom.prod Measure.measurePreserving_swap
  rw [factorMeasure, Measure.map_map (swapSpaceHomeo Ω).continuous.measurable
      (factorMap_measurable Ω hψ_meas), show (swapSpaceHomeo Ω : Ω.Dom × StateSpace Z →
      Ω.swap.Dom × StateSpace Z) ∘ factorMap Ω ψ = factorMap Ω.swap (ψ ∘ Prod.swap) ∘
      Prod.map Ω.swapDom Prod.swap from rfl, ← Measure.map_map (factorMap_measurable Ω.swap
      (hψ_meas.comp measurable_swap)) (Ω.swapDom.continuous.measurable.prodMap measurable_swap),
    hswB_mp.map_eq, factorMeasure]

private lemma swap_ae_equivariant {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (N : Subgroup Λ) [N.Normal]
    (N' : Subgroup (TreeProdFundDom.swapLattice Λ)) [N'.Normal]
    (eQ : Λ ⧸ N ≃* TreeProdFundDom.swapLattice Λ ⧸ N')
    (heQ : ∀ γ : Λ, eQ (QuotientGroup.mk γ) =
      QuotientGroup.mk (TreeProdFundDom.swapLatticeEquiv Λ γ))
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [MulAction (Λ ⧸ N) Z]
    [ContinuousConstSMul (Λ ⧸ N) Z] [MulAction (TreeProdFundDom.swapLattice Λ ⧸ N') Z]
    [ContinuousConstSMul (TreeProdFundDom.swapLattice Λ ⧸ N') Z]
    (hact : ∀ (q : Λ ⧸ N) (z : Z), eQ q • z = q • z)
    {ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z}
    (hψ_eq : ∀ γ : Λ, ∀ᵐ b ∂((TreeBoundary.visualMeasure X).prod (TreeBoundary.visualMeasure Y)),
      ψ (γ.val.fst • b.fst, γ.val.snd • b.snd) = (QuotientGroup.mk γ : Λ ⧸ N) • ψ b) :
    ∀ δ : TreeProdFundDom.swapLattice Λ,
      ∀ᵐ b ∂((TreeBoundary.visualMeasure Y).prod (TreeBoundary.visualMeasure X)),
        (ψ ∘ Prod.swap) (δ.val.fst • b.fst, δ.val.snd • b.snd) = (QuotientGroup.mk δ :
          TreeProdFundDom.swapLattice Λ ⧸ N') • ((ψ ∘ Prod.swap) b) := fun δ ↦ by
  have _ := TreeBoundary.isProbabilityMeasure_visualMeasure (X := X) (by omega)
  have _ := TreeBoundary.isProbabilityMeasure_visualMeasure (X := Y) (by omega)
  let γ := (TreeProdFundDom.swapLatticeEquiv Λ).symm δ
  have hsw := (Measure.measurePreserving_swap (μ := TreeBoundary.visualMeasure Y)
    (ν := TreeBoundary.visualMeasure X)).quasiMeasurePreserving.ae (hψ_eq γ)
  filter_upwards [hsw] with b hb; rcases b with ⟨b₂, b₁⟩
  have hmk : (QuotientGroup.mk δ : TreeProdFundDom.swapLattice Λ ⧸ N') =
      eQ (QuotientGroup.mk γ) := by rw [heQ γ, MulEquiv.apply_symm_apply]
  have hq : (QuotientGroup.mk δ : TreeProdFundDom.swapLattice Λ ⧸ N') • (ψ ∘ Prod.swap) (b₂, b₁) =
      (QuotientGroup.mk γ : Λ ⧸ N) • (ψ ∘ Prod.swap) (b₂, b₁) := by
    apply Subtype.ext; apply WeakDual.toStrongDual.injective; apply ContinuousLinearMap.ext; intro f
    change ((QuotientGroup.mk δ : TreeProdFundDom.swapLattice Λ ⧸ N') •
        (ψ ∘ Prod.swap) (b₂, b₁)).1 f =
      ((QuotientGroup.mk γ : Λ ⧸ N) • (ψ ∘ Prod.swap) (b₂, b₁)).1 f
    rw [smul_stateSpace_apply, smul_stateSpace_apply]; congr 1; ext z; simp [hmk, hact]
  exact (show ψ (δ.val.snd • b₁, δ.val.fst • b₂) = (QuotientGroup.mk γ : Λ ⧸ N) • ψ (b₁, b₂)
    from hb).trans hq.symm

private lemma swapSpaceHomeo_inducedSMul {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    [DecidableEq Y] {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (N : Subgroup Λ) [N.Normal] (N' : Subgroup (TreeProdFundDom.swapLattice Λ)) [N'.Normal]
    (eQ : Λ ⧸ N ≃* TreeProdFundDom.swapLattice Λ ⧸ N')
    (heQ : ∀ γ : Λ, eQ (QuotientGroup.mk γ) =
      QuotientGroup.mk (TreeProdFundDom.swapLatticeEquiv Λ γ))
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [MulAction (Λ ⧸ N) Z]
    [ContinuousConstSMul (Λ ⧸ N) Z] [MulAction (TreeProdFundDom.swapLattice Λ ⧸ N') Z]
    [ContinuousConstSMul (TreeProdFundDom.swapLattice Λ ⧸ N') Z]
    (hact : ∀ (q : Λ ⧸ N) (z : Z), eQ q • z = q • z) (g₁ : AltTreeGroup X)
    (y : Ω.Dom × StateSpace Z) : Ω.swap.inducedSMul N' (1, g₁) (swapSpaceHomeo Ω y) =
      swapSpaceHomeo Ω (Ω.inducedSMul N (g₁, 1) y) := by
  rcases y with ⟨x, μ⟩; apply Prod.ext
  · change (1, g₁) • Ω.swapDom x = Ω.swapDom ((g₁, 1) • x)
    simpa using (Ω.swapDom_smul (g₁, 1) x).symm
  · apply Subtype.ext; apply WeakDual.toStrongDual.injective; apply ContinuousLinearMap.ext; intro f
    have hq_eq : (QuotientGroup.mk (Ω.swap.cocycle (1, g₁) (Ω.swapDom x)) :
        TreeProdFundDom.swapLattice Λ ⧸ N') = eQ (QuotientGroup.mk (Ω.cocycle (g₁, 1) x)) := by
      rw [show Ω.swap.cocycle (1, g₁) (Ω.swapDom x) = TreeProdFundDom.swapLatticeEquiv Λ
        (Ω.cocycle (g₁, 1) x) from by simpa using Ω.swapDom_cocycle (g₁, 1) x, ← heQ]
    change (Ω.swap.inducedSMul N' (1, g₁) (swapSpaceHomeo Ω (x, μ))).snd.1 f =
      (swapSpaceHomeo Ω (Ω.inducedSMul N (g₁, 1) (x, μ))).snd.1 f
    simp only [TreeProdFundDom.inducedSMul_snd, swapSpaceHomeo]
    change ((QuotientGroup.mk (Ω.swap.cocycle (1, g₁) (Ω.swapDom x)) :
        TreeProdFundDom.swapLattice Λ ⧸ N') • μ).1 f =
      ((QuotientGroup.mk (Ω.cocycle (g₁, 1) x) : Λ ⧸ N) • μ).1 f
    rw [smul_stateSpace_apply, smul_stateSpace_apply]; congr 1; ext z; simp [hq_eq, hact]

/-- The factor measure `factorMeasure Ω ψ` is stationary for `TreeBoundary.stationaryMeasure X x₀`
under the first-factor induced action `Ω.inducedSMul N (g₁, 1)`, derived from
`factorMeasure_stationary₂` by coordinate swap. -/
theorem factorMeasure_stationary₁
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (N : Subgroup Λ) [N.Normal] (x₀ : X)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z]
    {ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z} (hψ_meas : Measurable ψ)
    (hψ_eq : ∀ γ : Λ,
      ∀ᵐ b ∂((TreeBoundary.visualMeasure X).prod (TreeBoundary.visualMeasure Y)),
        ψ (γ.val.fst • b.fst, γ.val.snd • b.snd) = (QuotientGroup.mk γ : Λ ⧸ N) • ψ b) :
    ((TreeBoundary.stationaryMeasure X x₀).prod (factorMeasure Ω ψ)).map
      (fun p : AltTreeGroup X × (Ω.Dom × StateSpace Z) ↦ Ω.inducedSMul N (p.fst, 1) p.snd) =
      factorMeasure Ω ψ := by
  let eΛ := TreeProdFundDom.swapLatticeEquiv Λ; let N' := N.map eΛ.toMonoidHom
  have _ : N'.Normal := subgroup_normal_map_mulEquiv eΛ N
  let eQ := QuotientGroup.congr N N' eΛ rfl
  let _ : MulAction (TreeProdFundDom.swapLattice Λ ⧸ N') Z :=
    MulAction.compHom Z eQ.symm.toMonoidHom
  have _ : ContinuousConstSMul (TreeProdFundDom.swapLattice Λ ⧸ N') Z :=
    ⟨fun q ↦ continuous_const_smul (eQ.symm q)⟩
  have hact : ∀ (q : Λ ⧸ N) (z : Z), eQ q • z = q • z := fun q z ↦ by
    change eQ.symm (eQ q) • z = q • z; simp
  have heQ : ∀ γ : Λ, eQ (QuotientGroup.mk γ) = QuotientGroup.mk (eΛ γ) :=
    fun γ ↦ QuotientGroup.congr_mk N N' eΛ rfl γ
  have _ := TreeBoundary.isProbabilityMeasure_stationaryMeasure (X := X) x₀
  have _ := factorMeasure_isProbability (by omega) (by omega) Ω hψ_meas
  have hst2 := factorMeasure_stationary₂ hY hX Ω.swap N' x₀ (hψ_meas.comp measurable_swap)
    (swap_ae_equivariant hX hY N N' eQ heQ hact hψ_eq)
  have hsw_η := factorMeasure_swap_eq hX hY Ω hψ_meas
  have hprod_map : (TreeBoundary.stationaryMeasure X x₀).prod (factorMeasure Ω.swap (ψ ∘ Prod.swap))
      = ((TreeBoundary.stationaryMeasure X x₀).prod (factorMeasure Ω ψ)).map
        (Prod.map id (swapSpaceHomeo Ω)) := by
    rw [← hsw_η, ← Measure.map_prod_map _ _ measurable_id (swapSpaceHomeo Ω).continuous.measurable,
      Measure.map_id]
  have hcomm_act : (fun p : AltTreeGroup X × (Ω.swap.Dom × StateSpace Z) ↦
        Ω.swap.inducedSMul N' (1, p.fst) p.snd) ∘ Prod.map id (swapSpaceHomeo Ω) =
      (swapSpaceHomeo Ω : Ω.Dom × StateSpace Z → Ω.swap.Dom × StateSpace Z) ∘
        (fun p : AltTreeGroup X × (Ω.Dom × StateSpace Z) ↦ Ω.inducedSMul N (p.fst, 1) p.snd) :=
    funext fun ⟨g₁, y⟩ ↦ swapSpaceHomeo_inducedSMul Ω N N' eQ heQ hact g₁ y
  have hact_m : Measurable (fun p : AltTreeGroup X × (Ω.Dom × StateSpace Z) ↦
      Ω.inducedSMul N (p.fst, 1) p.snd) := (Ω.continuous_inducedSMul N).measurable.comp
    ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  have hact'_m : Measurable (fun p : AltTreeGroup X × (Ω.swap.Dom × StateSpace Z) ↦
      Ω.swap.inducedSMul N' (1, p.fst) p.snd) := (Ω.swap.continuous_inducedSMul N').measurable.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have hpush := congrArg (Measure.map (swapSpaceHomeo Ω).symm) hst2
  have hid : (⇑(swapSpaceHomeo Ω (Z := Z)).symm ∘ ⇑(swapSpaceHomeo Ω (Z := Z))) = id :=
    funext (swapSpaceHomeo Ω (Z := Z)).symm_apply_apply
  rw [hprod_map, Measure.map_map hact'_m (measurable_id.prodMap
      (swapSpaceHomeo Ω).continuous.measurable), hcomm_act, ← Measure.map_map
      (swapSpaceHomeo Ω).continuous.measurable hact_m, Measure.map_map
      (swapSpaceHomeo Ω).symm.continuous.measurable (swapSpaceHomeo Ω).continuous.measurable,
    ← hsw_η, Measure.map_map (swapSpaceHomeo Ω).symm.continuous.measurable
      (swapSpaceHomeo Ω).continuous.measurable, hid, Measure.map_id, Measure.map_id] at hpush
  exact hpush

/-- Under dense coordinate projections and nontrivial `N ⊴ Λ`, `factorMeasure Ω ψ` is ergodic
for the second-factor induced action `Ω.inducedSMul N (1, g₂)`. -/
theorem factorMeasure_ergodic₂
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (hproj₁ : (Λ.map (MonoidHom.fst _ _)).topologicalClosure = ⊤)
    (hproj₂ : (Λ.map (MonoidHom.snd _ _)).topologicalClosure = ⊤)
    (N : Subgroup Λ) [N.Normal] (hN : N ≠ ⊥)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z]
    {ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z} (hψ_meas : Measurable ψ)
    (hψ_eq : ∀ γ : Λ,
      ∀ᵐ b ∂((TreeBoundary.visualMeasure X).prod (TreeBoundary.visualMeasure Y)),
        ψ (γ.val.fst • b.fst, γ.val.snd • b.snd) = (QuotientGroup.mk γ : Λ ⧸ N) • ψ b) :
    ∀ W : Set (Ω.Dom × StateSpace Z), MeasurableSet W →
      (∀ g₂ : AltTreeGroup Y,
        factorMeasure Ω ψ (symmDiff ((Ω.inducedSMul N (1, g₂)) ⁻¹' W) W) = 0) →
      factorMeasure Ω ψ W = 0 ∨ factorMeasure Ω ψ Wᶜ = 0 := by
  have _ := Ω.smulInvariantMeasure_quotMeasure hX hY; have _ := Ω.discreteTopology
  obtain ⟨x₀⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y₀⟩ : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  let m := Ω.quotMeasure; let B₁ := TreeBoundary X; let B₂ := TreeBoundary Y
  let m₁ := TreeBoundary.visualMeasure X; let m₂ := TreeBoundary.visualMeasure Y
  let μB := m₁.prod m₂; let μProd := m.prod μB; let Φ := factorMap Ω ψ
  have _ := TreeBoundary.isProbabilityMeasure_visualMeasure (X := X) (by omega)
  have _ := TreeBoundary.isProbabilityMeasure_visualMeasure (X := Y) (by omega)
  have hΦ_meas := factorMap_measurable Ω hψ_meas
  have _ := factorMeasure_isProbability (by omega) (by omega) Ω hψ_meas
  have hΦ_eq := factorMap_ae_equivariant hX hY Ω N hψ_meas hψ_eq
  have hη_le := factorMeasure_qmp hX hY Ω N hψ_meas hψ_eq
  have hη_qmp : ∀ g S, MeasurableSet S → factorMeasure Ω ψ S = 0 →
      factorMeasure Ω ψ ((Ω.inducedSMul N g) ⁻¹' S) = 0 := fun g S hS hS0 ↦ le_antisymm
    (by have hle :=
      hη_le g S; rwa [Measure.map_apply (Ω.continuous_inducedSMul_const N g).measurable
      hS, smul_apply, smul_eq_mul, hS0, mul_zero] at hle) zero_le
  obtain ⟨n₀, hn₀_mem, hn₀_ne⟩ : ∃ n₀ : Λ, n₀ ∈ N ∧ n₀ ≠ 1 := by
    by_contra h; push Not at h; exact hN (eq_bot_iff.mpr fun n hn ↦ Subgroup.mem_bot.mpr (h n hn))
  have hn₀_psi : ∀ᵐ b ∂μB, ψ (n₀.val.fst • b.fst, n₀.val.snd • b.snd) = ψ b := by
    filter_upwards [hψ_eq n₀] with b hb; rwa [(QuotientGroup.eq_one_iff n₀).mpr hn₀_mem,
      one_smul] at hb
  let P₁ : Set B₁ → Prop := fun D ↦ MeasurableSet D ∧ ∃ U : Set (Ω.Dom × StateSpace Z),
    MeasurableSet U ∧ (∀ g₂ : AltTreeGroup Y, factorMeasure Ω ψ
      (symmDiff ((Ω.inducedSMul N (1, g₂)) ⁻¹' U) U) = 0) ∧
      Set.univ ×ˢ (D ×ˢ Set.univ) =ᵐ[μProd] Φ ⁻¹' U
  have hP₁_empty : P₁ ∅ :=
    ⟨.empty, ∅, .empty, fun _ ↦ by simp, by simp [Set.empty_prod, Set.prod_empty]⟩
  have hP₁_compl : ∀ D, P₁ D → P₁ Dᶜ := fun D ⟨hD, U, hU, hUinv, hUeq⟩ ↦
    ⟨hD.compl, Uᶜ, hU.compl, fun g₂ ↦ by
      rw [show symmDiff ((Ω.inducedSMul N (1, g₂)) ⁻¹' Uᶜ) Uᶜ =
        symmDiff ((Ω.inducedSMul N (1, g₂)) ⁻¹' U) U from by ext y; simp [Set.mem_symmDiff]]
      exact hUinv g₂,
    by rw [show (Set.univ : Set Ω.Dom) ×ˢ (Dᶜ ×ˢ (Set.univ : Set B₂)) =
        ((Set.univ : Set Ω.Dom) ×ˢ (D ×ˢ (Set.univ : Set B₂)))ᶜ from by ext ⟨x, b₁, b₂⟩; simp,
        Set.preimage_compl]; exact MeasureTheory.ae_eq_set_compl_compl.mpr hUeq⟩
  have hP₁_iUnion : ∀ D : ℕ → Set B₁, (∀ i, P₁ (D i)) → P₁ (⋃ i, D i) := fun D hD ↦ by
    choose hDm U hUm hUinv hUeq using hD
    refine ⟨MeasurableSet.iUnion hDm, ⋃ i, U i, MeasurableSet.iUnion hUm, fun g₂ ↦
      measure_mono_null (symmDiff_preimage_iUnion_subset _ U)
        (measure_iUnion_null fun i ↦ hUinv i g₂), ?_⟩
    rw [show (Set.univ : Set Ω.Dom) ×ˢ ((⋃ i, D i) ×ˢ (Set.univ : Set B₂)) = ⋃ i,
      (Set.univ : Set Ω.Dom) ×ˢ (D i ×ˢ (Set.univ : Set B₂)) from by ext ⟨x, b₁, b₂⟩; simp,
      Set.preimage_iUnion]
    filter_upwards [ae_all_iff.mpr hUeq] with p hp
    simp only [Set.mem_iUnion]; exact exists_congr hp
  have hP₁_null : ∀ D, MeasurableSet D → m₁ D = 0 → P₁ D := fun D hD hD0 ↦
    ⟨hD, ∅, .empty, fun _ ↦ by simp, MeasureTheory.ae_eq_set.mpr ⟨by
      rw [Set.preimage_empty, Set.sdiff_empty, Measure.prod_prod, Measure.prod_prod, hD0,
        zero_mul, mul_zero], by simp⟩⟩
  have hP₁_inv : ∀ (g₁ : AltTreeGroup X) (D : Set B₁), P₁ D →
      P₁ ((fun ξ : B₁ ↦ g₁ • ξ) ⁻¹' D) := fun g₁ D ⟨hD, U, hU, hUinv, hUeq⟩ ↦ by
    refine ⟨hD.preimage (continuous_const_smul g₁).measurable, (Ω.inducedSMul N (g₁, 1)) ⁻¹' U,
      hU.preimage (Ω.continuous_inducedSMul_const N (g₁, 1)).measurable, fun g₂ ↦ ?_, ?_⟩
    · rw [show symmDiff ((Ω.inducedSMul N (1, g₂)) ⁻¹' ((Ω.inducedSMul N (g₁, 1)) ⁻¹' U))
          ((Ω.inducedSMul N (g₁, 1)) ⁻¹' U) = (Ω.inducedSMul N (g₁, 1)) ⁻¹'
          (symmDiff ((Ω.inducedSMul N (1, g₂)) ⁻¹' U) U) from
        by ext y; simp [Set.mem_symmDiff, inducedSMul_comm Ω N g₁ g₂ y]]
      exact hη_qmp (g₁, 1) _ ((hU.preimage (Ω.continuous_inducedSMul_const N
        (1, g₂)).measurable).symmDiff hU) (hUinv g₂)
    · have hqmp1 : QuasiMeasurePreserving (treeProdAct Ω (g₁, 1)) μProd μProd := by
        rw [show treeProdAct Ω (g₁, 1) = Prod.map (((g₁, 1) : AltTreeGroup X × AltTreeGroup Y) • ·)
          (Prod.map (fun ξ : B₁ ↦ g₁ • ξ) (fun ξ : B₂ ↦ (1 : AltTreeGroup Y) • ξ)) from rfl]
        exact (MeasureTheory.measurePreserving_smul ((g₁, 1) : AltTreeGroup X × AltTreeGroup Y)
          m).quasiMeasurePreserving.prodMap ((TreeBoundary.quasiMeasurePreserving_smul (by omega)
            g₁).prodMap (TreeBoundary.quasiMeasurePreserving_smul (by omega) 1))
      have hΦ_pre : treeProdAct Ω (g₁, 1) ⁻¹' (Φ ⁻¹' U) =ᵐ[μProd]
          Φ ⁻¹' ((Ω.inducedSMul N (g₁, 1)) ⁻¹' U) := by
        filter_upwards [hΦ_eq (g₁, 1)] with p hp
        simp only [Set.mem_preimage]; rw [show Φ _ = _ from hp]
      rw [show (Set.univ : Set Ω.Dom) ×ˢ (((fun ξ : B₁ ↦ g₁ • ξ) ⁻¹' D) ×ˢ (Set.univ : Set B₂)) =
        treeProdAct Ω (g₁, 1) ⁻¹' (Set.univ ×ˢ (D ×ˢ Set.univ)) from
        by ext ⟨x, b₁, b₂⟩; simp [treeProdAct]]
      exact (hqmp1.preimage_ae_eq hUeq).trans hΦ_pre
  have hℱ₁_triv : ∀ D, P₁ D → m₁ D = 0 ∨ m₁ Dᶜ = 0 := by
    have _ : Countable (FreeGroup X) := Function.Surjective.countable Quot.mk_surjective
    rcases TreeBoundary.boundary_sigmaAlgebra_dichotomy hX x₀
        (ℱ := MeasurableSpace.mk P₁ hP₁_empty hP₁_compl hP₁_iUnion)
        (fun _ hD ↦ hD.1) hP₁_inv hP₁_null with htriv | hfull
    · exact htriv
    · exfalso
      have hcyl : ∀ u : FreeGroup X, ∃ U : Set (Ω.Dom × StateSpace Z), MeasurableSet U ∧
          Set.univ ×ˢ (TreeBoundary.cyl u ×ˢ Set.univ) =ᵐ[μProd] Φ ⁻¹' U := fun u ↦ by
        have hm : P₁ (TreeBoundary.cyl u) := by
          change MeasurableSet[MeasurableSpace.mk P₁ hP₁_empty hP₁_compl hP₁_iUnion]
            (TreeBoundary.cyl u); rw [hfull]; exact TreeBoundary.measurableSet_cyl u
        obtain ⟨-, U, hU, -, hUeq⟩ := hm; exact ⟨U, hU, hUeq⟩
      choose U hUm hUeq using hcyl
      have hslice_all : ∀ᵐ x ∂m, ∀ u : FreeGroup X, ∀ᵐ b ∂μB, b.fst ∈ TreeBoundary.cyl u ↔
          (x, ψ (x.val.fst⁻¹ • b.fst, x.val.snd⁻¹ • b.snd)) ∈ U u := by
        refine ae_all_iff.mpr fun u ↦ Measure.ae_ae_of_ae_prod (show ∀ᵐ p ∂(m.prod μB),
          p.snd.fst ∈ TreeBoundary.cyl u ↔ (p.fst, ψ (p.fst.val.fst⁻¹ • p.snd.fst,
            p.fst.val.snd⁻¹ • p.snd.snd)) ∈ U u from by
          filter_upwards [hUeq u] with ⟨x, b₁, b₂⟩ hp; simpa [Φ, factorMap] using hp)
      obtain ⟨x, hx⟩ : ∃ x : Ω.Dom, ∀ u : FreeGroup X, ∀ᵐ b ∂μB, b.fst ∈ TreeBoundary.cyl u ↔
          (x, ψ (x.val.fst⁻¹ • b.fst, x.val.snd⁻¹ • b.snd)) ∈ U u := by
        by_contra hall; rw [ae_iff] at hslice_all
        have h0 : m Set.univ = 0 := by
          refine measure_mono_null ?_ hslice_all; intro x _ hx; exact hall ⟨x, hx⟩
        rw [measure_univ] at h0; exact one_ne_zero h0
      let g := n₀.val; have hg1_ne : g.fst ≠ 1 := (proj_ne_one_of_discrete_dense hX hY hproj₁
        hproj₂ n₀.2 (fun h1 ↦ hn₀_ne (Subtype.ext h1))).1
      let h : AltTreeGroup X := x.val.fst * g.fst * x.val.fst⁻¹
      have hh_ne : h ≠ 1 := fun hh1 ↦ hg1_ne (by
        have : x.val.fst⁻¹ * h * x.val.fst = 1 := by rw [hh1]; group
        simpa [h, mul_assoc] using this)
      refine false_of_ne_one_ae_cyl_iff hX hh_ne fun u ↦ ?_
      have hqmp_x : QuasiMeasurePreserving (fun b : B₁ × B₂ ↦ (x.val.fst • b.fst,
          x.val.snd • b.snd)) μB μB := (TreeBoundary.quasiMeasurePreserving_smul (by omega)
        x.val.fst).prodMap (TreeBoundary.quasiMeasurePreserving_smul (by omega) x.val.snd)
      have hqmp_g : QuasiMeasurePreserving (fun b : B₁ × B₂ ↦ (g.fst • b.fst, g.snd • b.snd))
          μB μB := (TreeBoundary.quasiMeasurePreserving_smul (by omega) g.fst).prodMap
        (TreeBoundary.quasiMeasurePreserving_smul (by omega) g.snd)
      have hstep1 : ∀ᵐ b ∂μB, x.val.fst • b.fst ∈ TreeBoundary.cyl u ↔ (x, ψ b) ∈ U u := by
        filter_upwards [hqmp_x.ae (hx u)] with b hb
        simp only [inv_smul_smul, Prod.mk.eta] at hb; exact hb
      have hstep2 : ∀ᵐ b ∂μB, x.val.fst • (g.fst • b.fst) ∈ TreeBoundary.cyl u ↔
          x.val.fst • b.fst ∈ TreeBoundary.cyl u := by
        filter_upwards [hstep1, hqmp_g.ae hstep1, hn₀_psi] with b hb1 hb2 hpsi
        exact hb2.trans (by rw [hpsi]; exact hb1.symm)
      have hstep3 : ∀ᵐ b₁ ∂m₁, x.val.fst • (g.fst • b₁) ∈ TreeBoundary.cyl u ↔
          x.val.fst • b₁ ∈ TreeBoundary.cyl u := by
        filter_upwards [Measure.ae_ae_of_ae_prod hstep2] with b₁ hb₁
        by_contra hnot; rw [ae_iff] at hb₁
        have h0 : m₂ Set.univ = 0 := measure_mono_null (fun _ _ ↦ hnot) hb₁
        rw [measure_univ] at h0; exact one_ne_zero h0
      filter_upwards [(TreeBoundary.quasiMeasurePreserving_smul (by omega) x.val.fst⁻¹).ae hstep3]
        with ξ hξ
      have heq1 : x.val.fst • (g.fst • (x.val.fst⁻¹ • ξ)) = h • ξ := by simp only [h, mul_smul]
      simpa [heq1, smul_inv_smul] using hξ
  intro W hW hWinv
  let sw : B₁ × Ω.Dom × B₂ ≃ᵐ Ω.Dom × (B₁ × B₂) :=
    { toFun := fun q ↦ (q.snd.fst, q.fst, q.snd.snd), invFun :=
      fun p ↦ (p.snd.fst, p.fst, p.snd.snd)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl
      measurable_toFun := (measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
      measurable_invFun := (measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) }
  have hsw_mp : MeasurePreserving sw (m₁.prod (m.prod m₂)) μProd := by
    refine ⟨sw.measurable, (Measure.prod_eq fun s t hs ht ↦ ?_).symm⟩
    rw [Measure.map_apply sw.measurable (hs.prod ht), Measure.prod_apply ((hs.prod ht).preimage
      sw.measurable)]
    simp_rw [show ∀ b₁ : B₁, (m.prod m₂) (Prod.mk b₁ ⁻¹' (sw ⁻¹' (s ×ˢ t))) =
        m s * m₂ (Prod.mk b₁ ⁻¹' t) from fun b₁ ↦ by rw [show Prod.mk b₁ ⁻¹' (sw ⁻¹' (s ×ˢ t)) =
      s ×ˢ (Prod.mk b₁ ⁻¹' t) from by ext ⟨x, b₂⟩; simp [sw], Measure.prod_prod],
      lintegral_const_mul _ (measurable_measure_prodMk_left ht), ← Measure.prod_apply ht]; rfl
  let _ : MulAction (AltTreeGroup Y) Ω.Dom := Ω.factor₂MulAction
  have _ : ContinuousSMul (AltTreeGroup Y) Ω.Dom := Ω.continuousSMul_factor₂
  have _ : SMulInvariantMeasure (AltTreeGroup Y) Ω.Dom m := Ω.smulInvariantMeasure_factor₂ hX hY
  let E' : Set (B₁ × Ω.Dom × B₂) := sw ⁻¹' (Φ ⁻¹' W)
  have hE'_inv : ∀ g₂ : AltTreeGroup Y, (m₁.prod (m.prod m₂)) (symmDiff
      ((fun p : B₁ × Ω.Dom × B₂ ↦ (p.fst, g₂ • p.snd.fst, g₂ • p.snd.snd)) ⁻¹' E') E') = 0 :=
    fun g₂ ↦ by
      have hcomm : symmDiff
          ((fun p : B₁ × Ω.Dom × B₂ ↦ (p.fst, g₂ • p.snd.fst, g₂ • p.snd.snd)) ⁻¹' E') E' =
          sw ⁻¹' (symmDiff (treeProdAct Ω (1, g₂) ⁻¹' (Φ ⁻¹' W)) (Φ ⁻¹' W)) := by
        ext ⟨b₁, x, b₂⟩
        have hsw_act : sw (b₁, g₂ • x, g₂ • b₂) = treeProdAct Ω (1, g₂) (sw (b₁, x, b₂)) := by
          change (((1 : AltTreeGroup X), g₂) • x, b₁, g₂ • b₂) =
            (((1 : AltTreeGroup X), g₂) • x, (1 : AltTreeGroup X) • b₁, g₂ • b₂); rw [one_smul]
        simp only [Set.mem_symmDiff, Set.mem_preimage, E', hsw_act]
      rw [hcomm, ← Measure.map_apply sw.measurable (((hW.preimage hΦ_meas).preimage
          (measurable_treeProdAct Ω (1, g₂))).symmDiff (hW.preimage hΦ_meas)), hsw_mp.map_eq]
      have hsym_ae : symmDiff (treeProdAct Ω (1, g₂) ⁻¹' (Φ ⁻¹' W)) (Φ ⁻¹' W) =ᵐ[μProd]
          Φ ⁻¹' (symmDiff ((Ω.inducedSMul N (1, g₂)) ⁻¹' W) W) := by
        filter_upwards [hΦ_eq (1, g₂)] with p hp; simp only [Set.mem_symmDiff, Set.mem_preimage]
        rw [show Φ (treeProdAct Ω (1, g₂) p) = Ω.inducedSMul N (1, g₂) (Φ p) from hp]
      rw [measure_congr hsym_ae, ← Measure.map_apply hΦ_meas
        ((hW.preimage (Ω.continuous_inducedSMul_const N (1, g₂)).measurable).symmDiff hW)]
      exact hWinv g₂
  have _ : (AltTreeGroup.altHaar (X := Y)).IsMulRightInvariant :=
    AltTreeGroup.isMulRightInvariant_altHaar hY
  obtain ⟨D, hD_meas, hD_eq⟩ := ae_eq_fst_pullback_of_invariant (AltTreeGroup.isOpen_ballStab 0)
    AltTreeGroup.altHaar_ballStab_zero (fun _ hp ↦ hp) (exists_ballStab_zero_mul_endStab hY y₀)
    (ergodicSMul_noncompact_factor₂ hX hY Ω hproj₁ (not_subset_compact_endStab y₀))
    (map_kHaar_smul_posEnd hY y₀) ((hW.preimage hΦ_meas).preimage sw.measurable) hE'_inv
  have hD_prod : Set.univ ×ˢ (D ×ˢ Set.univ) =ᵐ[μProd] Φ ⁻¹' W := by
    have h0 : μProd (symmDiff (Set.univ ×ˢ (D ×ˢ Set.univ)) (Φ ⁻¹' W)) = 0 := by
      rw [← hsw_mp.map_eq, Measure.map_apply sw.measurable ((MeasurableSet.univ.prod
          (hD_meas.prod .univ)).symmDiff (hW.preimage hΦ_meas)),
        show sw ⁻¹' symmDiff (Set.univ ×ˢ (D ×ˢ Set.univ)) (Φ ⁻¹' W) =
          symmDiff (D ×ˢ Set.univ) E' from by ext ⟨b₁, x, b₂⟩; simp [E', sw, Set.mem_symmDiff]]
      refine measure_mono_null ?_ (measure_union_null (MeasureTheory.ae_eq_set.mp hD_eq).1
        (MeasureTheory.ae_eq_set.mp hD_eq).2)
      rintro q (h | h); · exact Or.inr h
      exact Or.inl h
    exact MeasureTheory.ae_eq_set.mpr
      ⟨measure_mono_null Set.subset_union_left h0, measure_mono_null Set.subset_union_right h0⟩
  have hηW : factorMeasure Ω ψ W = m₁ D := by
    rw [factorMeasure, Measure.map_apply hΦ_meas hW, ← measure_congr hD_prod,
      Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]
  have hηWc : factorMeasure Ω ψ Wᶜ = m₁ Dᶜ := by
    have h1 := measure_add_measure_compl (μ := factorMeasure Ω ψ) hW
    have h2 := measure_add_measure_compl (μ := m₁) hD_meas
    rw [measure_univ, hηW] at h1; rw [measure_univ] at h2
    exact (ENNReal.add_right_inj (measure_ne_top _ _)).mp (h1.trans h2.symm)
  rw [hηW, hηWc]; exact hℱ₁_triv D ⟨hD_meas, W, hW, hWinv, hD_prod⟩

/-- Under dense coordinate projections and nontrivial `N ⊴ Λ`, `factorMeasure Ω ψ` is ergodic
for the first-factor induced action `Ω.inducedSMul N (g₁, 1)`, derived from
`factorMeasure_ergodic₂` by coordinate swap. -/
theorem factorMeasure_ergodic₁
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (hproj₁ : (Λ.map (MonoidHom.fst _ _)).topologicalClosure = ⊤)
    (hproj₂ : (Λ.map (MonoidHom.snd _ _)).topologicalClosure = ⊤)
    (N : Subgroup Λ) [N.Normal] (hN : N ≠ ⊥)
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z]
    {ψ : TreeBoundary X × TreeBoundary Y → StateSpace Z} (hψ_meas : Measurable ψ)
    (hψ_eq : ∀ γ : Λ,
      ∀ᵐ b ∂((TreeBoundary.visualMeasure X).prod (TreeBoundary.visualMeasure Y)),
        ψ (γ.val.fst • b.fst, γ.val.snd • b.snd) = (QuotientGroup.mk γ : Λ ⧸ N) • ψ b) :
    ∀ W : Set (Ω.Dom × StateSpace Z), MeasurableSet W →
      (∀ g₁ : AltTreeGroup X,
        factorMeasure Ω ψ (symmDiff ((Ω.inducedSMul N (g₁, 1)) ⁻¹' W) W) = 0) →
      factorMeasure Ω ψ W = 0 ∨ factorMeasure Ω ψ Wᶜ = 0 := by
  let eΛ := TreeProdFundDom.swapLatticeEquiv Λ; let N' := N.map eΛ.toMonoidHom
  have _ : N'.Normal := subgroup_normal_map_mulEquiv eΛ N
  have hN' : N' ≠ ⊥ := fun hbot ↦ hN (eq_bot_iff.mpr fun n hn ↦ by
    have hmem : eΛ n ∈ N' := ⟨n, hn, rfl⟩; rw [hbot, Subgroup.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr (eΛ.injective (hmem.trans (map_one eΛ).symm)))
  let eQ := QuotientGroup.congr N N' eΛ rfl
  let _ : MulAction (TreeProdFundDom.swapLattice Λ ⧸ N') Z :=
    MulAction.compHom Z eQ.symm.toMonoidHom
  have _ : ContinuousConstSMul (TreeProdFundDom.swapLattice Λ ⧸ N') Z :=
    ⟨fun q ↦ continuous_const_smul (eQ.symm q)⟩
  have hact : ∀ (q : Λ ⧸ N) (z : Z), eQ q • z = q • z := fun q z ↦ by
    change eQ.symm (eQ q) • z = q • z; simp
  have heQ : ∀ γ : Λ, eQ (QuotientGroup.mk γ) = QuotientGroup.mk (eΛ γ) :=
    fun γ ↦ QuotientGroup.congr_mk N N' eΛ rfl γ
  have hproj₁' : ((TreeProdFundDom.swapLattice Λ).map (MonoidHom.fst _ _)).topologicalClosure =
      ⊤ := by rwa [show (TreeProdFundDom.swapLattice Λ).map
    (MonoidHom.fst (AltTreeGroup Y) (AltTreeGroup X)) = Λ.map (MonoidHom.snd (AltTreeGroup X)
      (AltTreeGroup Y)) from by ext y; simp [TreeProdFundDom.mem_swapLattice_iff]]
  have hproj₂' : ((TreeProdFundDom.swapLattice Λ).map (MonoidHom.snd _ _)).topologicalClosure =
      ⊤ := by rwa [show (TreeProdFundDom.swapLattice Λ).map
    (MonoidHom.snd (AltTreeGroup Y) (AltTreeGroup X)) = Λ.map (MonoidHom.fst (AltTreeGroup X)
      (AltTreeGroup Y)) from by ext x; simp [TreeProdFundDom.mem_swapLattice_iff]]
  have herg2 := factorMeasure_ergodic₂ hY hX Ω.swap hproj₁' hproj₂' N' hN'
    (hψ_meas.comp measurable_swap) (swap_ae_equivariant hX hY N N' eQ heQ hact hψ_eq)
  have hsw_η := factorMeasure_swap_eq hX hY Ω hψ_meas
  intro W hW hWinv
  let W' : Set (Ω.swap.Dom × StateSpace Z) := (swapSpaceHomeo Ω).symm ⁻¹' W
  have hW' : MeasurableSet W' := hW.preimage (swapSpaceHomeo Ω).symm.continuous.measurable
  have hpreW : (swapSpaceHomeo Ω) ⁻¹' W' = W := by ext y; simp [W']
  have hW'inv : ∀ g₁ : AltTreeGroup X, factorMeasure Ω.swap (ψ ∘ Prod.swap)
      (symmDiff ((Ω.swap.inducedSMul N' (1, g₁)) ⁻¹' W') W') = 0 := fun g₁ ↦ by
    rw [← hsw_η, Measure.map_apply (swapSpaceHomeo Ω).continuous.measurable
        ((hW'.preimage (Ω.swap.continuous_inducedSMul_const N' (1, g₁)).measurable).symmDiff hW'),
      show (swapSpaceHomeo Ω) ⁻¹' symmDiff ((Ω.swap.inducedSMul N' (1, g₁)) ⁻¹' W') W' =
        symmDiff ((Ω.inducedSMul N (g₁, 1)) ⁻¹' W) W from
        by ext y; simp [W', Set.mem_symmDiff, swapSpaceHomeo_inducedSMul Ω N N' eQ heQ hact g₁ y]]
    exact hWinv g₁
  rcases herg2 W' hW' hW'inv with h0 | h0
  · left; rwa [← hsw_η, Measure.map_apply (swapSpaceHomeo Ω).continuous.measurable hW', hpreW] at h0
  · right; rwa [← hsw_η, Measure.map_apply (swapSpaceHomeo Ω).continuous.measurable hW'.compl,
      Set.preimage_compl, hpreW] at h0

end StationarityAndErgodicity

/-! ### 3. Hahn Rigidity and Amenability of Proper Quotients -/

section FactorTheorem

private lemma map_eq_self_of_stationary_ergodic {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) (x₀ : X) {Y : Type*} [MeasurableSpace Y]
    {act : MulAction (AltTreeGroup X) Y}
    (hact_m : Measurable (fun p : AltTreeGroup X × Y ↦ @SMul.smul _ _ act.toSMul p.fst p.snd))
    (η : Measure Y) [IsProbabilityMeasure η]
    (hη_qmp : ∀ g : AltTreeGroup X, ∀ S : Set Y, MeasurableSet S → η S = 0 →
      η ((fun y ↦ @SMul.smul _ _ act.toSMul g y) ⁻¹' S) = 0)
    (hη_stat : ((TreeBoundary.stationaryMeasure X x₀).prod η).map
      (fun p : AltTreeGroup X × Y ↦ @SMul.smul _ _ act.toSMul p.fst p.snd) = η)
    (hη_erg : ∀ W : Set Y, MeasurableSet W → (∀ g : AltTreeGroup X,
        η (symmDiff ((fun y ↦ @SMul.smul _ _ act.toSMul g y) ⁻¹' W) W) = 0) → η W = 0 ∨ η Wᶜ = 0)
    {T : Y → Y} (hT_meas : Measurable T) (hT_comm : ∀ g : AltTreeGroup X, ∀ y : Y,
      T (@SMul.smul _ _ act.toSMul g y) = @SMul.smul _ _ act.toSMul g (T y))
    {C : ℝ≥0∞} (hC_top : C ≠ ∞) (hT_le : η.map T ≤ C • η) : η.map T = η := by
  let η' := η.map T
  have hAC : η' ≪ η := fun s hs ↦ le_antisymm ((hT_le s).trans (by simp [hs])) zero_le
  have _ : IsProbabilityMeasure η' :=
    ⟨by rw [Measure.map_apply hT_meas .univ, Set.preimage_univ, measure_univ]⟩
  let ρ : Y → ℝ≥0∞ := fun y ↦ min (η'.rnDeriv η y) C
  have hρ_meas : Measurable ρ := (η'.measurable_rnDeriv η).min measurable_const
  have hρ_ae : ρ =ᵐ[η] η'.rnDeriv η := by
    have hle_ae : η'.rnDeriv η ≤ᵐ[η] fun _ ↦ C := ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (η'.measurable_rnDeriv η) fun s _ _ ↦ (Measure.setLIntegral_rnDeriv_le s).trans
        ((hT_le s).trans_eq (by rw [setLIntegral_const, smul_apply, smul_eq_mul]))
    filter_upwards [hle_ae] with y hy; exact min_eq_left hy
  have hwd : η.withDensity ρ = η' := by
    rw [withDensity_congr_ae hρ_ae, Measure.withDensity_rnDeriv_eq η' η hAC]
  have hstat_η' : ((TreeBoundary.stationaryMeasure X x₀).prod (η.withDensity ρ)).map
      (fun p : AltTreeGroup X × Y ↦ @SMul.smul _ _ act.toSMul p.fst p.snd) =
      η.withDensity ρ := by
    rw [hwd]
    have hcomp : (fun p : AltTreeGroup X × Y ↦ @SMul.smul _ _ act.toSMul p.fst p.snd) ∘
        Prod.map id T = T ∘ (fun p : AltTreeGroup X × Y ↦ @SMul.smul _ _ act.toSMul p.fst p.snd) :=
      funext fun ⟨g, y⟩ ↦ (hT_comm g y).symm
    calc ((TreeBoundary.stationaryMeasure X x₀).prod η').map
            (fun p : AltTreeGroup X × Y ↦ @SMul.smul _ _ act.toSMul p.fst p.snd)
        = (((TreeBoundary.stationaryMeasure X x₀).prod η).map (Prod.map id T)).map
            (fun p : AltTreeGroup X × Y ↦ @SMul.smul _ _ act.toSMul p.fst p.snd) := by
          rw [← Measure.map_prod_map _ _ measurable_id hT_meas, Measure.map_id]
      _ = (((TreeBoundary.stationaryMeasure X x₀).prod η).map
            (fun p : AltTreeGroup X × Y ↦ @SMul.smul _ _ act.toSMul p.fst p.snd)).map T := by
          rw [Measure.map_map hact_m (measurable_id.prodMap hT_meas), hcomp,
            Measure.map_map hT_meas hact_m]
      _ = η' := by rw [hη_stat]
  have hρ_one : ρ =ᵐ[η] fun _ ↦ 1 :=
    @TreeBoundary.hahn_rigidity X _ _ hX x₀ Y _ act hact_m η _ hη_qmp hη_stat hη_erg ρ
      hρ_meas ⟨C, hC_top, fun _ ↦ min_le_right _ _⟩ (hwd ▸ inferInstance) hstat_η'
  change η' = η; rw [← hwd, withDensity_congr_ae hρ_one]; exact withDensity_one

private lemma exists_invariantState_of_invariant_factorMeasure
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (N : Subgroup Λ) [N.Normal]
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] [SecondCountableTopology Z]
    [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z]
    [MulAction (Λ ⧸ N) Z] [ContinuousConstSMul (Λ ⧸ N) Z]
    (η : Measure (Ω.Dom × StateSpace Z)) [IsProbabilityMeasure η]
    (hη_fst : η.map Prod.fst = Ω.quotMeasure)
    (hη_invG : ∀ g : AltTreeGroup X × AltTreeGroup Y, η.map (Ω.inducedSMul N g) = η) :
    ∃ L : C(Z, ℝ) →ₚ[ℝ] ℝ, ContinuousMap.IsInvariantState (G := Λ ⧸ N) L := by
  let D := Ω.Dom; let W := D × StateSpace Z; let m := Ω.quotMeasure
  have heval_cont : ∀ F : C(D × Z, ℝ), Continuous (fun y : W ↦ y.snd.1 (F.curry y.fst)) :=
    fun F ↦ continuous_iff_continuousAt.mpr fun y₀ ↦ by
      rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
      have hcur_cont : Continuous (fun y : W ↦ F.curry y.fst) :=
        F.curry.continuous.comp continuous_fst
      have hcont_ev : Continuous (fun μ : StateSpace Z ↦ μ.1 (F.curry y₀.fst)) :=
        (WeakBilin.eval_continuous (topDualPairing ℝ C(Z, ℝ)) (F.curry y₀.fst)).comp
          continuous_subtype_val
      have hev_cont : Continuous (fun y : W ↦ y.snd.1 (F.curry y₀.fst)) :=
        hcont_ev.comp continuous_snd
      filter_upwards [Metric.tendsto_nhds.mp hcur_cont.continuousAt (ε / 2) (half_pos hε),
        Metric.tendsto_nhds.mp hev_cont.continuousAt (ε / 2) (half_pos hε)] with y hy1 hy2
      rw [Real.dist_eq] at hy2 ⊢; rw [dist_eq_norm] at hy1
      have htri : |y.snd.1 (F.curry y.fst) - y₀.snd.1 (F.curry y₀.fst)| ≤
          |y.snd.1 (F.curry y.fst - F.curry y₀.fst)| +
            |y.snd.1 (F.curry y₀.fst) - y₀.snd.1 (F.curry y₀.fst)| := by
        rw [map_sub]; exact abs_sub_le _ _ _
      have h1 := abs_stateSpace_apply_le y.snd (F.curry y.fst - F.curry y₀.fst); linarith
  have hcur_int : ∀ F : C(D × Z, ℝ), Integrable (fun y : W ↦ y.snd.1 (F.curry y.fst)) η :=
    fun F ↦ Integrable.of_bound (heval_cont F).aestronglyMeasurable ‖F‖ (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs]; exact (abs_stateSpace_apply_le y.snd _).trans
        ((ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun z ↦
          ContinuousMap.norm_coe_le_norm F (y.fst, z)))
  let L_G : StateSpace (D × Z) :=
    ⟨WeakDual.toStrongDual.symm (LinearMap.mkContinuous
      { toFun := fun F ↦ ∫ y : W, y.snd.1 (F.curry y.fst) ∂η
        map_add' := fun F₁ F₂ ↦ by
          rw [show (fun y : W ↦ y.snd.1 ((F₁ + F₂).curry y.fst)) = fun y : W ↦
            y.snd.1 (F₁.curry y.fst) + y.snd.1 (F₂.curry y.fst) from
            funext fun y ↦ map_add y.snd.1 (F₁.curry y.fst) (F₂.curry y.fst),
            integral_add (hcur_int F₁) (hcur_int F₂)]
        map_smul' := fun r F ↦ by
          rw [show (fun y : W ↦ y.snd.1 ((r • F).curry y.fst)) = fun y : W ↦
            r * y.snd.1 (F.curry y.fst) from funext fun y ↦ by
            change y.snd.1 (r • F.curry y.fst) = _; rw [map_smul, smul_eq_mul],
            integral_const_mul, RingHom.id_apply, smul_eq_mul] }
      1 fun F ↦ by
        rw [one_mul, Real.norm_eq_abs]
        calc |∫ y : W, y.snd.1 (F.curry y.fst) ∂η| ≤ ∫ y : W, |y.snd.1 (F.curry y.fst)| ∂η := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun y : W ↦ y.snd.1 (F.curry y.fst))
          _ ≤ ∫ _ : W, ‖F‖ ∂η := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
              (integrable_const ‖F‖) (ae_of_all _ fun y ↦ (abs_stateSpace_apply_le y.snd _).trans
                ((ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun z ↦
                  ContinuousMap.norm_coe_le_norm F (y.fst, z)))
          _ = ‖F‖ := by rw [integral_const, probReal_univ, one_smul]),
      mem_stateSpace_iff.mpr ⟨fun F hF ↦ integral_nonneg fun y ↦ stateSpace_nonneg y.snd
        (fun z ↦ hF (y.fst, z)), by
        change ∫ y : W, y.snd.1 ((1 : C(D × Z, ℝ)).curry y.fst) ∂η = 1
        simp_rw [show ∀ y : W, y.snd.1 ((1 : C(D × Z, ℝ)).curry y.fst) = 1 from fun y ↦ by
          rw [show (1 : C(D × Z, ℝ)).curry y.fst = 1 from by ext z; rfl]
          exact stateSpace_apply_one y.snd]
        rw [integral_const, probReal_univ, smul_eq_mul, mul_one]⟩⟩
  have hL_G_marg : ∀ h : C(D, ℝ), L_G.1 (h.comp ⟨Prod.fst, continuous_fst⟩) = ∫ x, h x ∂m :=
    fun h ↦ by
      change ∫ y : W, y.snd.1 ((h.comp ⟨Prod.fst, continuous_fst⟩).curry y.fst) ∂η = ∫ x, h x ∂m
      simp_rw [show ∀ y : W, y.snd.1 ((h.comp ⟨Prod.fst, continuous_fst⟩).curry y.fst) = h y.fst
        from fun y ↦ by rw [show (h.comp ⟨Prod.fst, continuous_fst⟩).curry y.fst =
          h y.fst • (1 : C(Z, ℝ)) from by ext z; simp, map_smul, stateSpace_apply_one y.snd,
          smul_eq_mul, mul_one]]
      dsimp only [m]
      rw [← hη_fst, integral_map continuous_fst.aemeasurable h.continuous.aestronglyMeasurable]
  have hL_G_inv : ∀ g ∈ (⊤ : Subgroup (AltTreeGroup X × AltTreeGroup Y)), ∀ F : C(D × Z, ℝ),
      L_G.1 (F.comp ⟨Ω.inducedSMul N g, Ω.continuous_inducedSMul_const N g⟩) = L_G.1 F :=
    fun g _ F ↦ by
      have h1 : ∀ y : W, y.snd.1 ((F.comp ⟨Ω.inducedSMul N g,
          Ω.continuous_inducedSMul_const N g⟩).curry y.fst) =
          (Ω.inducedSMul N g y).snd.1 (F.curry (Ω.inducedSMul N g y).fst) := fun y ↦ by
        rw [show (F.comp ⟨Ω.inducedSMul N g, Ω.continuous_inducedSMul_const N g⟩).curry y.fst =
            stateCompSMul (Ω.quotCocycle N g y.fst) (F.curry (g • y.fst)) from by
          ext z; simp only [ContinuousMap.curry_apply, ContinuousMap.comp_apply,
            ContinuousMap.coe_mk, stateCompSMul_apply]
          exact congrArg F (Prod.ext (Ω.inducedSMul_fst N g (y.fst, z))
            (Ω.inducedSMul_snd N g (y.fst, z))),
          Ω.inducedSMul_fst, Ω.inducedSMul_snd, smul_stateSpace_apply]
      change ∫ y : W, y.snd.1 ((F.comp ⟨Ω.inducedSMul N g,
          Ω.continuous_inducedSMul_const N g⟩).curry y.fst) ∂η = ∫ y : W, y.snd.1 (F.curry y.fst) ∂η
      simp_rw [h1]; rw [← integral_map (Ω.continuous_inducedSMul_const N g).aemeasurable
        (heval_cont F).aestronglyMeasurable, hη_invG g]
  let _ : TopologicalSpace (Λ ⧸ N) := ⊥; have _ : DiscreteTopology (Λ ⧸ N) := ⟨rfl⟩
  obtain ⟨μ_G, hprob_G, -, hmarg_G, -, hG_inv⟩ :=
    PaperLib.MeasureTheory.exists_measure_of_cocycleInvariantState (H := ⊤) m
      (Ω.quotCocycle N) (Ω.quotCocycle_one N) (Ω.quotCocycle_mul N)
      (fun g ↦ (Ω.isLocallyConstant_quotCocycle N).continuous.comp
        (continuous_const.prodMk continuous_id)) L_G hL_G_marg fun g hg F ↦ hL_G_inv g hg F
  have _ : IsProbabilityMeasure μ_G := hprob_G
  obtain ⟨φ_G, hφG_meas, hφG_dis⟩ :=
    PaperLib.MeasureTheory.exists_state_disintegration m μ_G hmarg_G
  have _ : Countable Λ := Ω.countable_lattice
  have _ : Countable (Λ ⧸ N) := Function.Surjective.countable QuotientGroup.mk_surjective
  have _ := Ω.smulInvariantMeasure_quotMeasure hX hY
  have hc_meas : ∀ g q, MeasurableSet {x : D | Ω.quotCocycle N g x = q} := fun g q ↦
    (((Ω.isLocallyConstant_quotCocycle N).comp_continuous
      (continuous_const.prodMk continuous_id)).isOpen_fiber q).measurableSet
  obtain ⟨F_G, hFG_meas, hFG_left, hFG_right⟩ := exists_treeProd_lift_of_equivariant hX hY Ω N
    (H := ⊤) hφG_meas fun g hg ↦ PaperLib.MeasureTheory.state_disintegration_equivariant m
      (Ω.quotCocycle N) (Ω.quotCocycle_one N) (Ω.quotCocycle_mul N) hφG_meas hφG_dis
      (MeasureTheory.measurePreserving_smul g m) (continuous_const_smul g⁻¹).measurable
      (hc_meas g) (hc_meas g⁻¹) (hG_inv g hg)
  let μG := treeProdHaar X Y; have _ := isMulRightInvariant_treeProdHaar hX hY
  have _ := isMulLeftInvariant_treeProdHaar X Y; have _ := sigmaFinite_treeProdHaar X Y
  have hbad_meas : MeasurableSet {p : (AltTreeGroup X × AltTreeGroup Y) ×
      (AltTreeGroup X × AltTreeGroup Y) | F_G (p.fst * p.snd) ≠ F_G p.fst} :=
    (measurableSet_eq_fun (hFG_meas.comp continuous_mul.measurable)
      (hFG_meas.comp measurable_fst)).compl
  have hae_g0 : ∀ᵐ g₀ ∂μG, μG {h | F_G (g₀ * h) ≠ F_G g₀} = 0 := by
    have hbad_zero : (μG.prod μG) {p | F_G (p.fst * p.snd) ≠ F_G p.fst} = 0 := by
      rw [Measure.prod_apply_symm hbad_meas]
      refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hbad_meas)).mpr
        (ae_of_all _ fun h ↦ by have hae := hFG_right h trivial; rwa [ae_iff] at hae)
    rw [Measure.prod_apply hbad_meas] at hbad_zero
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hbad_meas)).mp hbad_zero
  have hμG_ne : μG Set.univ ≠ 0 := fun h0 ↦ by
    have := measure_mono_null (Set.subset_univ (treeProdK X Y :
      Set (AltTreeGroup X × AltTreeGroup Y))) h0
    rw [treeProdHaar_treeProdK] at this; exact one_ne_zero this
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, μG {h | F_G (g₀ * h) ≠ F_G g₀} = 0 := by
    by_contra hall; push Not at hall; rw [ae_iff] at hae_g0
    exact hμG_ne (measure_mono_null (fun g _ ↦ hall g) hae_g0)
  let ν₀ : StateSpace Z := F_G g₀
  have hFG_const : ∀ᵐ u ∂μG, F_G u = ν₀ := by rw [ae_iff, ← measure_preimage_mul μG g₀]; exact hg₀
  have hν₀_inv : ∀ q : Λ ⧸ N, q • ν₀ = ν₀ := fun q ↦ by
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
    have hboth := hFG_const.and
      ((measurePreserving_mul_left μG γ.val).quasiMeasurePreserving.ae_eq_comp hFG_const)
    obtain ⟨u, hu1, hu2⟩ : ∃ u, F_G u = ν₀ ∧ F_G (γ.val * u) = ν₀ := by
      by_contra hall; rw [ae_iff] at hboth
      refine hμG_ne (measure_mono_null ?_ hboth); intro u _ hu; exact hall ⟨u, hu⟩
    calc (QuotientGroup.mk γ : Λ ⧸ N) • ν₀ = (QuotientGroup.mk γ : Λ ⧸ N) • F_G u := by rw [hu1]
      _ = F_G (γ.val * u) := (hFG_left γ u).symm
      _ = ν₀ := hu2
  refine ⟨stateToPositiveLinearMap ν₀, ContinuousMap.isInvariantState_iff.mpr
    ⟨by rw [stateToPositiveLinearMap_apply]; exact stateSpace_apply_one ν₀, fun q f ↦ ?_⟩⟩
  rw [stateToPositiveLinearMap_apply, stateToPositiveLinearMap_apply,
    show f.comp ⟨fun x ↦ q • x, continuous_const_smul q⟩ = stateCompSMul q f from
      by ext z; simp [stateCompSMul_apply], ← smul_stateSpace_apply, hν₀_inv q]

private theorem amenable_quotient_of_fundDom_normal_ne_bot
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y)} (Ω : TreeProdFundDom X Y Λ)
    (hproj₁ : (Λ.map (MonoidHom.fst _ _)).topologicalClosure = ⊤)
    (hproj₂ : (Λ.map (MonoidHom.snd _ _)).topologicalClosure = ⊤)
    (N : Subgroup Λ) [N.Normal] (hN : N ≠ ⊥)
    [TopologicalSpace (Λ ⧸ N)] [DiscreteTopology (Λ ⧸ N)] : TauCeti.Amenable (Λ ⧸ N) := by
  have _ : Countable Λ := Ω.countable_lattice
  have _ : Countable (Λ ⧸ N) := Function.Surjective.countable QuotientGroup.mk_surjective
  refine amenable_of_forall_compact_secondCountable_exists_isInvariantState ?_
  intro Z _ _ _ _ _ _ _
  let _ : MeasurableSpace Z := borel Z; have _ : BorelSpace Z := ⟨rfl⟩
  have _ : ContinuousConstSMul (Λ ⧸ N) Z := ContinuousSMul.continuousConstSMul
  obtain ⟨x₀⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y₀⟩ : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  have _ := TreeBoundary.isProbabilityMeasure_visualMeasure (X := X) (by omega)
  have _ := TreeBoundary.isProbabilityMeasure_visualMeasure (X := Y) (by omega)
  obtain ⟨ψ, hψ_meas, hψ_eq⟩ := exists_treeProd_boundaryMap_of_pEquivariant hX hY Ω N x₀ y₀ (Z := Z)
  let W := Ω.Dom × StateSpace Z; have hΦ_meas := factorMap_measurable Ω hψ_meas
  have _ := factorMeasure_isProbability (by omega) (by omega) Ω hψ_meas
  have hη_le := factorMeasure_qmp hX hY Ω N hψ_meas hψ_eq
  have hη_qmp : ∀ g S, MeasurableSet S → factorMeasure Ω ψ S = 0 →
      factorMeasure Ω ψ ((Ω.inducedSMul N g) ⁻¹' S) = 0 := fun g S hS hS0 ↦ le_antisymm
    (by have hle :=
      hη_le g S; rwa [Measure.map_apply (Ω.continuous_inducedSMul_const N g).measurable
      hS, smul_apply, smul_eq_mul, hS0, mul_zero] at hle) zero_le
  let act₂ : MulAction (AltTreeGroup Y) W :=
    { smul g₂ y := Ω.inducedSMul N (1, g₂) y, one_smul y := Ω.inducedSMul_one N y
      mul_smul a b y := by
        change Ω.inducedSMul N (1, a * b) y = Ω.inducedSMul N (1, a) (Ω.inducedSMul N (1, b) y)
        rw [← Ω.inducedSMul_mul]
        exact congrArg (fun g ↦ Ω.inducedSMul N g y) (Prod.ext (by simp) rfl) }
  let act₁ : MulAction (AltTreeGroup X) W :=
    { smul g₁ y := Ω.inducedSMul N (g₁, 1) y, one_smul y := Ω.inducedSMul_one N y
      mul_smul a b y := by
        change Ω.inducedSMul N (a * b, 1) y = Ω.inducedSMul N (a, 1) (Ω.inducedSMul N (b, 1) y)
        rw [← Ω.inducedSMul_mul]
        exact congrArg (fun g ↦ Ω.inducedSMul N g y) (Prod.ext rfl (by simp)) }
  have hη_inv₁ : ∀ g₁, (factorMeasure Ω ψ).map (Ω.inducedSMul N (g₁, 1)) = factorMeasure Ω ψ :=
    fun g₁ ↦ map_eq_self_of_stationary_ergodic (act := act₂)
      (C := ((2 * Fintype.card X - 1 : ℕ) : ℝ≥0∞) ^ FreeGroup.norm (g₁ 1)) hY y₀
      ((Ω.continuous_inducedSMul N).measurable.comp ((measurable_const.prodMk measurable_fst).prodMk
        measurable_snd)) (factorMeasure Ω ψ) (fun g₂ ↦ hη_qmp (1, g₂))
      (factorMeasure_stationary₂ hX hY Ω N y₀ hψ_meas hψ_eq)
      (factorMeasure_ergodic₂ hX hY Ω hproj₁ hproj₂ N hN hψ_meas hψ_eq)
      (Ω.continuous_inducedSMul_const N (g₁, 1)).measurable
      (fun g₂ y ↦ inducedSMul_comm Ω N g₁ g₂ y) (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
      (by simpa [FreeGroup.norm_one] using hη_le (g₁, 1))
  have hη_inv₂ : ∀ g₂, (factorMeasure Ω ψ).map (Ω.inducedSMul N (1, g₂)) = factorMeasure Ω ψ :=
    fun g₂ ↦ map_eq_self_of_stationary_ergodic (act := act₁)
      (C := ((2 * Fintype.card Y - 1 : ℕ) : ℝ≥0∞) ^ FreeGroup.norm (g₂ 1)) hX x₀
      ((Ω.continuous_inducedSMul N).measurable.comp ((measurable_fst.prodMk measurable_const).prodMk
        measurable_snd)) (factorMeasure Ω ψ) (fun g₁ ↦ hη_qmp (g₁, 1))
      (factorMeasure_stationary₁ hX hY Ω N x₀ hψ_meas hψ_eq)
      (factorMeasure_ergodic₁ hX hY Ω hproj₁ hproj₂ N hN hψ_meas hψ_eq)
      (Ω.continuous_inducedSMul_const N (1, g₂)).measurable
      (fun g₁ y ↦ (inducedSMul_comm Ω N g₁ g₂ y).symm)
      (ENNReal.pow_ne_top (ENNReal.natCast_ne_top _))
      (by simpa [FreeGroup.norm_one] using hη_le (1, g₂))
  have hη_invG : ∀ g : AltTreeGroup X × AltTreeGroup Y,
      (factorMeasure Ω ψ).map (Ω.inducedSMul N g) = factorMeasure Ω ψ := fun g ↦ by
    have hg : g = (g.fst, 1) * (1, g.snd) := Prod.ext (mul_one g.fst).symm (one_mul g.snd).symm
    rw [show (factorMeasure Ω ψ).map (Ω.inducedSMul N g) = (factorMeasure Ω ψ).map
        (Ω.inducedSMul N (g.fst, 1) ∘ Ω.inducedSMul N (1, g.snd)) from by
        congr 1; funext y; rw [hg, Ω.inducedSMul_mul]; rfl,
      ← Measure.map_map (Ω.continuous_inducedSMul_const N (g.fst, 1)).measurable
        (Ω.continuous_inducedSMul_const N (1, g.snd)).measurable, hη_inv₂ g.snd, hη_inv₁ g.fst]
  have hη_fst : (factorMeasure Ω ψ).map Prod.fst = Ω.quotMeasure := by
    rw [factorMeasure, Measure.map_map continuous_fst.measurable hΦ_meas]
    change (Ω.quotMeasure.prod ((TreeBoundary.visualMeasure X).prod
      (TreeBoundary.visualMeasure Y))).map Prod.fst = Ω.quotMeasure
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  exact exists_invariantState_of_invariant_factorMeasure hX hY Ω N (factorMeasure Ω ψ)
    hη_fst hη_invG

private lemma amenable_quotient_of_mulEquiv
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Γ : Type*} [Group Γ] {Λ' : Subgroup (AltTreeGroup X × AltTreeGroup Y)}
    (Ω : TreeProdFundDom X Y Λ') (e : Γ ≃* Λ')
    (hproj₁ : (Λ'.map (MonoidHom.fst _ _)).topologicalClosure = ⊤)
    (hproj₂ : (Λ'.map (MonoidHom.snd _ _)).topologicalClosure = ⊤)
    (N : Subgroup Γ) [N.Normal] (hN : N ≠ ⊥)
    [TopologicalSpace (Γ ⧸ N)] [DiscreteTopology (Γ ⧸ N)] : TauCeti.Amenable (Γ ⧸ N) := by
  let N' : Subgroup Λ' := N.map e.toMonoidHom
  have _ : N'.Normal := subgroup_normal_map_mulEquiv e N
  have hN' : N' ≠ ⊥ := fun hbot ↦ hN (eq_bot_iff.mpr fun n hn ↦ by
    have hmem : e n ∈ N' := ⟨n, hn, rfl⟩; rw [hbot, Subgroup.mem_bot] at hmem
    exact Subgroup.mem_bot.mpr (e.injective (hmem.trans (map_one e).symm)))
  let _ : TopologicalSpace (Λ' ⧸ N') := ⊥; have _ : DiscreteTopology (Λ' ⧸ N') := ⟨rfl⟩
  have _ : TauCeti.Amenable (Λ' ⧸ N') :=
    amenable_quotient_of_fundDom_normal_ne_bot hX hY Ω hproj₁ hproj₂ N' hN'
  let eQ : Λ' ⧸ N' ≃* Γ ⧸ N := (QuotientGroup.congr N N' e rfl).symm
  exact TauCeti.Amenable.of_denseRange
    ⟨eQ.toMonoidHom, continuous_of_discreteTopology⟩ eQ.surjective.denseRange

/-- **Burger--Mozes / Bader--Shalom Factor Theorem**: for finite alphabets `X`, `Y` with `3 ≤ |X|`
and `3 ≤ |Y|`, every discrete cocompact subgroup `Λ ≤ AltTreeGroup X × AltTreeGroup Y` with dense
projections onto both factors, and every nontrivial normal subgroup `N ⊴ Λ`, the discrete quotient
`Λ ⧸ N` is amenable. -/
theorem amenable_quotient_of_normal_ne_bot
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    (Λ : Subgroup (AltTreeGroup X × AltTreeGroup Y))
    [DiscreteTopology Λ] [CompactSpace ((AltTreeGroup X × AltTreeGroup Y) ⧸ Λ)]
    (hproj₁ : (Λ.map (MonoidHom.fst _ _)).topologicalClosure = ⊤)
    (hproj₂ : (Λ.map (MonoidHom.snd _ _)).topologicalClosure = ⊤)
    (N : Subgroup Λ) [N.Normal] (hN : N ≠ ⊥)
    [TopologicalSpace (Λ ⧸ N)] [DiscreteTopology (Λ ⧸ N)] : TauCeti.Amenable (Λ ⧸ N) := by
  obtain ⟨Ω⟩ := exists_treeProdFundDom Λ
  exact amenable_quotient_of_fundDom_normal_ne_bot hX hY Ω hproj₁ hproj₂ N hN

/-- Every proper quotient `Λ ⧸ N` (`N ≠ ⊥`) of a finite-index subgroup `Λ ≤ Γ` of a discrete
cocompact irreducible lattice `Γ ≤ AltTreeGroup X × AltTreeGroup Y` (`3 ≤ |X|`, `3 ≤ |Y|`) is
amenable. -/
theorem amenable_quotient_of_finiteIndex_normal_ne_bot
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Γ : Subgroup (AltTreeGroup X × AltTreeGroup Y)}
    [DiscreteTopology Γ] [CompactSpace ((AltTreeGroup X × AltTreeGroup Y) ⧸ Γ)]
    (hproj₁ : (Γ.map (MonoidHom.fst _ _)).topologicalClosure = ⊤)
    (hproj₂ : (Γ.map (MonoidHom.snd _ _)).topologicalClosure = ⊤)
    (Λ : Subgroup Γ) [Λ.FiniteIndex] (N : Subgroup Λ) [N.Normal] (hN : N ≠ ⊥)
    [TopologicalSpace (Λ ⧸ N)] [DiscreteTopology (Λ ⧸ N)] : TauCeti.Amenable (Λ ⧸ N) := by
  obtain ⟨Ω₀⟩ := exists_treeProdFundDom Γ
  let Λ' : Subgroup (AltTreeGroup X × AltTreeGroup Y) := Λ.map Γ.subtype
  have hsub : ∀ x : Λ', x.val ∈ Γ := fun x ↦ by
    rcases x.property with ⟨γ, -, hγ⟩; rw [← hγ]; exact γ.property
  have _ : DiscreteTopology Λ' :=
    DiscreteTopology.of_continuous_injective (f := fun x : Λ' ↦ (⟨x.val, hsub x⟩ : Γ))
      (continuous_subtype_val.subtype_mk _)
      (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Γ → _) h))
  let C : Set (AltTreeGroup X × AltTreeGroup Y) :=
    ⋃ q : Γ ⧸ Λ, (· * (Quotient.out q).val) '' Ω₀.carrier
  have _ : Finite (Γ ⧸ Λ) := Subgroup.finite_quotient_of_finiteIndex
  have hC : IsCompact C :=
    isCompact_iUnion fun q ↦ Ω₀.isCompact.image (continuous_id.mul continuous_const)
  have hcov : ∀ g : AltTreeGroup X × AltTreeGroup Y, ∃ c ∈ C, ∃ γ ∈ Λ', g = c * γ := fun g ↦ by
    obtain ⟨⟨⟨x, hx⟩, γ⟩, hg, -⟩ := Ω₀.unique_decomp g; let q : Γ ⧸ Λ := QuotientGroup.mk γ
    refine ⟨x * (Quotient.out q).val, Set.mem_iUnion.mpr ⟨q, x, hx, rfl⟩,
      ((Quotient.out q)⁻¹ * γ).val, ⟨_, (QuotientGroup.leftRel_apply).mp
        (Quotient.eq_mk_iff_out.mp rfl), rfl⟩, ?_⟩
    calc g = x * γ.val := hg
      _ = (x * (Quotient.out q).val) * ((Quotient.out q)⁻¹ * γ).val := by simp [mul_assoc]
  obtain ⟨Ω⟩ := exists_treeProdFundDom_of_compact_cover hC hcov
  have hproj₁' : (Λ'.map (MonoidHom.fst _ _)).topologicalClosure = ⊤ := by
    rw [show Λ'.map (MonoidHom.fst _ _) = Λ.map ((MonoidHom.fst (AltTreeGroup X)
      (AltTreeGroup Y)).comp Γ.subtype) from by ext; simp [Λ']]
    exact dense_of_finiteIndex hX (by
      rwa [show ((MonoidHom.fst _ _).comp Γ.subtype).range = Γ.map (MonoidHom.fst _ _) from
        by ext; simp])
  have hproj₂' : (Λ'.map (MonoidHom.snd _ _)).topologicalClosure = ⊤ := by
    rw [show Λ'.map (MonoidHom.snd _ _) = Λ.map ((MonoidHom.snd (AltTreeGroup X)
      (AltTreeGroup Y)).comp Γ.subtype) from by ext; simp [Λ']]
    exact dense_of_finiteIndex hY (by
      rwa [show ((MonoidHom.snd _ _).comp Γ.subtype).range = Γ.map (MonoidHom.snd _ _) from
        by ext; simp])
  exact amenable_quotient_of_mulEquiv hX hY Ω
    (Λ.equivMapOfInjective Γ.subtype Subtype.coe_injective) hproj₁' hproj₂' N hN

/-- Every proper quotient `Γ ⧸ N` (`N ≠ ⊥`) of a discrete group `Γ` injectively embedded onto a
cocompact irreducible lattice in `AltTreeGroup X × AltTreeGroup Y` (`3 ≤ |X|`, `3 ≤ |Y|`) is
amenable. -/
theorem amenable_quotient_of_embed_normal_ne_bot
    {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (hX : 3 ≤ Fintype.card X) (hY : 3 ≤ Fintype.card Y)
    {Γ : Type*} [Group Γ] (ι : Γ →* AltTreeGroup X × AltTreeGroup Y)
    (hι : Function.Injective ι)
    {C : Set (AltTreeGroup X × AltTreeGroup Y)} (hC : IsCompact C)
    (hcov : ∀ g, ∃ c ∈ C, ∃ γ : Γ, g = c * ι γ)
    [DiscreteTopology ι.range]
    (hproj₁ : (ι.range.map (MonoidHom.fst _ _)).topologicalClosure = ⊤)
    (hproj₂ : (ι.range.map (MonoidHom.snd _ _)).topologicalClosure = ⊤)
    (N : Subgroup Γ) [N.Normal] (hN : N ≠ ⊥)
    [TopologicalSpace (Γ ⧸ N)] [DiscreteTopology (Γ ⧸ N)] :
    TauCeti.Amenable (Γ ⧸ N) := by
  have hcov' : ∀ g : AltTreeGroup X × AltTreeGroup Y, ∃ c ∈ C, ∃ γ ∈ ι.range, g = c * γ :=
    fun g ↦ let ⟨c, hc, γ, hg⟩ := hcov g; ⟨c, hc, ι γ, ⟨γ, rfl⟩, hg⟩
  obtain ⟨Ω⟩ := exists_treeProdFundDom_of_compact_cover hC hcov'
  exact amenable_quotient_of_mulEquiv hX hY Ω (MonoidHom.ofInjective hι) hproj₁ hproj₂ N hN

end FactorTheorem

end PaperLib.GroupTheory.AsymptoticRigidity
