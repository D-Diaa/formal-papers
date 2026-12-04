/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticLocal
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticProjective
public import PaperLib.MeasureTheory.Constructions.OpenSection
public import PaperLib.MeasureTheory.Group.BorelFundamentalDomain
public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.Whittaker
public import Mathlib.MeasureTheory.Measure.Haar.Unique

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Topology and Measure Uniqueness on Discrete Right-Coset Quotients

Building on `PaperLib.MeasureTheory.Constructions.OpenSection`,
`PaperLib.MeasureTheory.Group.BorelFundamentalDomain`, and
`PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SArithmeticLocal`, this module develops the
general topological and measure-theoretic theory of right-coset quotients $H \backslash G$ by
discrete subgroups $H \le G$ of second-countable locally compact Hausdorff groups:

1. **Quotient topology and local homeomorphisms**: `isOpenMap_rightCosetMk`,
   `t2Space_rightCosetQuotient`, `locallyCompactSpace_rightCosetQuotient`,
   `secondCountableTopology_rightCosetQuotient`, `quotientMeasurableSpace_eq_borel`, and
   `exists_open_nhds_isOpenEmbedding_rightCosetMk`.
2. **Quotient unfolding and invariant measure uniqueness**: `quotientSubgroupSum`,
   `isLeftSubgroupInvariant_quotientSubgroupSum`, `unfoldCosetMeasure`,
   `sigmaFinite_unfoldCosetMeasure`, `isRightInvariant_unfoldCosetMeasure`,
   `isOpenPosMeasure_unfoldCosetMeasure`, `lintegral_quotientSubgroupSum`,
   `integrable_quotientSubgroupSum_complex`, `integral_quotientSubgroupSum_complex`, and
   `exists_pos_smul_eq_of_discrete`.

## Main declarations

- `PaperLib.NumberTheory.Automorphic.SphericalSatake.isOpenMap_rightCosetMk`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.t2Space_rightCosetQuotient`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.locallyCompactSpace_rightCosetQuotient`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.secondCountableTopology_rightCosetQuotient`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.quotientMeasurableSpace_eq_borel`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.exists_open_nhds_isOpenEmbedding_rightCosetMk`
- `PaperLib.NumberTheory.Automorphic.SphericalSatake.exists_pos_smul_eq_of_discrete`
-/

public noncomputable section

open AutomorphicForm Filter TopologicalSpace
open MeasureTheory hiding RightCosetQuotient
open scoped ENNReal NNReal Topology

namespace PaperLib.NumberTheory.Automorphic.SphericalSatake

/-! ### 1. Quotient Topology and Local Homeomorphism Charts -/

section RightCosetTopology

/-- The right-coset projection $G \to H \backslash G$ is an open map for any subgroup $H \le G$. -/
theorem isOpenMap_rightCosetMk {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) : IsOpenMap (Quotient.mk (QuotientGroup.rightRel H)) := fun U hU ↦ by
  rw [isOpen_coinduced]
  have hpre : Quotient.mk (QuotientGroup.rightRel H) ⁻¹'
      (Quotient.mk (QuotientGroup.rightRel H) '' U) = ⋃ h : H, ((h : G) * ·) '' U := by
    ext x
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    refine ⟨fun ⟨u, hu, heq⟩ ↦ ⟨⟨x * u⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact heq)⟩,
      u, hu, inv_mul_cancel_right x u⟩, fun ⟨h, u, hu, hxu⟩ ↦ ⟨u, hu, ?_⟩⟩
    subst hxu
    exact Quotient.sound
      (QuotientGroup.rightRel_apply.mpr ((mul_inv_cancel_right (h : G) u).symm ▸ h.2))
  change IsOpen (Quotient.mk (QuotientGroup.rightRel H) ⁻¹' _)
  exact hpre ▸ isOpen_iUnion fun h ↦ (Homeomorph.mulLeft (h : G)).isOpenMap U hU

/-- Hausdorff separation on $H \backslash G$ for any discrete subgroup $H$ of a Hausdorff group. -/
theorem t2Space_rightCosetQuotient {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (H : Subgroup G) [DiscreteTopology H] : T2Space (RightCosetQuotient H) := by
  have : IsClosed (H : Set G) := Subgroup.isClosed_of_discreteTopology
  have : T2Space (G ⧸ H) := QuotientGroup.instT2Space
  exact (Dynamics.rightCosetHomeomorphQuotient H).symm.t2Space

/-- Local compactness of $H \backslash G$ for any subgroup $H$ of a locally compact group $G$. -/
theorem locallyCompactSpace_rightCosetQuotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (H : Subgroup G) :
    LocallyCompactSpace (RightCosetQuotient H) :=
  (IsOpenQuotientMap.of_isOpenMap_isQuotientMap (isOpenMap_rightCosetMk H)
    isQuotientMap_quotient_mk').locallyCompactSpace

/-- Second-countability of $H \backslash G$ for any subgroup $H$ of a second-countable group $G$. -/
theorem secondCountableTopology_rightCosetQuotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] (H : Subgroup G) :
    SecondCountableTopology (RightCosetQuotient H) :=
  Quotient.secondCountableTopology (isOpenMap_rightCosetMk H)

/-- On a second-countable LCH Borel group $G$, the quotient $\sigma$-algebra on $H \backslash G$ is
`borel`. -/
theorem quotientMeasurableSpace_eq_borel {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) [DiscreteTopology H] :
    (Quotient.instMeasurableSpace : MeasurableSpace (RightCosetQuotient H)) =
      borel (RightCosetQuotient H) := by
  have : PolishSpace G := TopologicalSpace.polishSpace_of_locallyCompact_secondCountable G
  have : T2Space (RightCosetQuotient H) := t2Space_rightCosetQuotient H
  let mB : MeasurableSpace (RightCosetQuotient H) := borel (RightCosetQuotient H)
  have hmB : @BorelSpace (RightCosetQuotient H) _ mB := ⟨rfl⟩
  obtain ⟨c, hc⟩ := @MeasureTheory.exists_isBorelRightInverse_of_isOpenMap G (RightCosetQuotient H)
    _ _ _ _ _ _ mB (@BorelSpace.opensMeasurable _ _ mB hmB) (Quotient.mk (QuotientGroup.rightRel H))
    continuous_quot_mk (isOpenMap_rightCosetMk H) Quotient.mk_surjective
  refine le_antisymm (fun S hS ↦ ?_) (MeasurableSpace.generateFrom_le fun U hU ↦
    measurableSet_quotient.mpr (hU.preimage continuous_quot_mk).measurableSet)
  have heq : c ⁻¹' (Quotient.mk (QuotientGroup.rightRel H) ⁻¹' S) = S :=
    Set.ext fun y ↦ by simp only [Set.mem_preimage, hc.apply_eq y]
  exact heq ▸ hc.measurable (measurableSet_quotient.mp hS)

/-- **Local Homeomorphism Theorem for Discrete Right-Coset Quotients**: every point $g \in G$ has
an open neighborhood $U$ mapped homeomorphically onto an open subset of $H \backslash G$. -/
theorem exists_open_nhds_isOpenEmbedding_rightCosetMk {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) [DiscreteTopology H] (g : G) :
    ∃ U : Set G, IsOpen U ∧ g ∈ U ∧ Set.InjOn (Quotient.mk (QuotientGroup.rightRel H)) U ∧
      Topology.IsOpenEmbedding (U.domRestrict (Quotient.mk (QuotientGroup.rightRel H))) := by
  obtain ⟨W, hW_open, hW_one⟩ := isOpen_induced_iff.mp (isOpen_discrete ({(1 : H)} : Set H))
  have h1W : (1 : G) ∈ W := by
    change (1 : H) ∈ Subtype.val ⁻¹' W
    simp [hW_one]
  obtain ⟨V₁, V₂, hV₁, hV₂, h1V₁, h1V₂, hsub⟩ := isOpen_prod_iff.mp
    (hW_open.preimage (continuous_fst.mul continuous_snd.inv)) 1 1 (by simpa using h1W)
  let U : Set G := (· * g) '' (V₁ ∩ V₂)
  have hU_open : IsOpen U := (Homeomorph.mulRight g).isOpenMap _ (hV₁.inter hV₂)
  have hinj : Set.InjOn (Quotient.mk (QuotientGroup.rightRel H)) U := by
    rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩ heq
    have hmemH : (v₂ * g) * (v₁ * g)⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp (Quotient.exact heq)
    rw [show (v₂ * g) * (v₁ * g)⁻¹ = v₂ * v₁⁻¹ by group] at hmemH
    have hmemW : (⟨v₂ * v₁⁻¹, hmemH⟩ : H) ∈ Subtype.val ⁻¹' W := @hsub (v₂, v₁) ⟨hv₂.1, hv₁.2⟩
    rw [hW_one, Set.mem_singleton_iff, Subtype.ext_iff] at hmemW
    rw [mul_inv_eq_one.mp hmemW]
  refine ⟨U, hU_open, ⟨1, ⟨h1V₁, h1V₂⟩, one_mul g⟩, hinj,
    Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_quot_mk.comp continuous_subtype_val)
      (U.injOn_iff_injective.mp hinj) fun O hO ↦ ?_⟩
  have himg : U.domRestrict (Quotient.mk (QuotientGroup.rightRel H)) '' O =
      Quotient.mk (QuotientGroup.rightRel H) '' (Subtype.val '' O) := Set.ext fun z ↦
    ⟨fun ⟨x, hx, hzx⟩ ↦ ⟨x.1, ⟨x, hx, rfl⟩, hzx⟩, fun ⟨_, ⟨x, hx, rfl⟩, hzx⟩ ↦ ⟨x, hx, hzx⟩⟩
  exact himg ▸ isOpenMap_rightCosetMk H _ (hU_open.isOpenMap_subtype_val O hO)

end RightCosetTopology

/-! ### 2. Quotient Unfolding and Invariant Measure Uniqueness -/

section QuotientHaarAndUnfolding

private lemma countable_discrete_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (H : Subgroup G) [DiscreteTopology H] : Countable H :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

private lemma discreteMeasurableSpace_of_discrete {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) [DiscreteTopology H] :
    DiscreteMeasurableSpace H := ⟨fun s ↦ (isOpen_discrete s).measurableSet⟩

private local instance instCountableRelQuotient {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (H₀ H : Subgroup G) [DiscreteTopology H] :
    Countable (RightCosetQuotient (H₀.subgroupOf H)) :=
  have : Countable H := countable_discrete_subgroup H
  Quotient.mk_surjective.countable

private local instance instDiscreteMeasurableRelQuotient {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H₀ H : Subgroup G) [DiscreteTopology H] :
    DiscreteMeasurableSpace (RightCosetQuotient (H₀.subgroupOf H)) :=
  have : DiscreteMeasurableSpace H := discreteMeasurableSpace_of_discrete H
  ⟨fun _ ↦ measurableSet_quotient.mpr MeasurableSet.of_discrete⟩

private lemma discreteTopology_of_le {G : Type*} [Group G] [TopologicalSpace G]
    {H₀ H : Subgroup G} (hle : H₀ ≤ H) [DiscreteTopology H] : DiscreteTopology H₀ :=
  discreteTopology_iff_forall_isOpen.mpr fun S ↦
    (Subgroup.inclusion_injective hle).preimage_image S ▸
      (isOpen_discrete (Subgroup.inclusion hle '' S)).preimage
        (continuous_subtype_val.subtype_mk _)

private lemma continuous_rightMulCoset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G) (g₀ : G) : Continuous (rightMulCoset H g₀) :=
  isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_quot_mk.comp (continuous_mul_const g₀))

private lemma measurable_rightCosetMk {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] (H : Subgroup G)
    {mQ : MeasurableSpace (RightCosetQuotient H)} [@BorelSpace (RightCosetQuotient H) _ mQ] :
    @Measurable G (RightCosetQuotient H) _ mQ (Quotient.mk (QuotientGroup.rightRel H)) := by
  have hm : mQ = borel (RightCosetQuotient H) := @BorelSpace.measurable_eq _ _ mQ ‹_›
  subst hm
  exact measurable_generateFrom fun U hU ↦ (hU.preimage continuous_quot_mk).measurableSet

private lemma measurable_rightMulCoset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (H : Subgroup G)
    {mQ : MeasurableSpace (RightCosetQuotient H)} [@BorelSpace (RightCosetQuotient H) _ mQ]
    (g₀ : G) :
    @Measurable (RightCosetQuotient H) (RightCosetQuotient H) mQ mQ (rightMulCoset H g₀) := by
  have hm : mQ = borel (RightCosetQuotient H) := @BorelSpace.measurable_eq _ _ mQ ‹_›
  subst hm
  exact (continuous_rightMulCoset H g₀).borel_measurable

section SectionHelpers

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G]

private def rightCosetBorelSection (H : Subgroup G) [DiscreteTopology H] :
    RightCosetQuotient H → G :=
  Quotient.lift (fun x : G ↦ ((borelRightCosetCoord H x)⁻¹ : G) * x) fun x y hxy ↦ by
    have hy : y = ((⟨y * x⁻¹, QuotientGroup.rightRel_apply.mp hxy⟩ : H) : G) * x :=
      (inv_mul_cancel_right y x).symm
    rw [hy, borelRightCosetCoord_mul_left]
    simp [mul_assoc]

private lemma rightCosetBorelSection_mk (H : Subgroup G) [DiscreteTopology H] (x : G) :
    rightCosetBorelSection H (Quotient.mk _ x) = ((borelRightCosetCoord H x)⁻¹ : G) * x := rfl

private lemma mk_rightCosetBorelSection (H : Subgroup G) [DiscreteTopology H]
    (z : RightCosetQuotient H) :
    Quotient.mk (QuotientGroup.rightRel H) (rightCosetBorelSection H z) = z :=
  Quotient.inductionOn z fun x ↦ Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
    rw [rightCosetBorelSection_mk,
      show x * (((borelRightCosetCoord H x)⁻¹ : G) * x)⁻¹ = (borelRightCosetCoord H x : G) by group]
    exact (borelRightCosetCoord H x).2))

private lemma mk_mul_rightCosetBorelSection (H : Subgroup G) [DiscreteTopology H]
    (h : H) (z : RightCosetQuotient H) :
    Quotient.mk (QuotientGroup.rightRel H) ((h : G) * rightCosetBorelSection H z) = z :=
  (Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
    have h1 : rightCosetBorelSection H z * ((h : G) * rightCosetBorelSection H z)⁻¹ =
        ((h⁻¹ : H) : G) := by
      rw [Subgroup.coe_inv]
      group
    exact h1 ▸ (h⁻¹ : H).2))).trans (mk_rightCosetBorelSection H z)

private lemma coord_mul_rightCosetBorelSection (H : Subgroup G) [DiscreteTopology H] (x : G) :
    (borelRightCosetCoord H x : G) * rightCosetBorelSection H (Quotient.mk _ x) = x := by
  rw [rightCosetBorelSection_mk, ← mul_assoc, ← Subgroup.coe_inv, ← Subgroup.coe_mul,
    mul_inv_cancel, Subgroup.coe_one, one_mul]

private lemma borelRightCosetCoord_mul_rightCosetBorelSection (H : Subgroup G)
    [DiscreteTopology H] (h : H) (z : RightCosetQuotient H) :
    borelRightCosetCoord H ((h : G) * rightCosetBorelSection H z) = h :=
  Quotient.inductionOn z fun x ↦ by
    rw [rightCosetBorelSection_mk, borelRightCosetCoord_mul_left,
      (borelRightCosetCoord_eq_one_iff H).mpr (inv_borelRightCosetCoord_mul_mem H x), mul_one]

private def unfoldToFun {H₀ H : Subgroup G} [DiscreteTopology H]
    (p : RightCosetQuotient H × RightCosetQuotient (H₀.subgroupOf H)) : RightCosetQuotient H₀ :=
  Quotient.liftOn p.2
    (fun h : H ↦ Quotient.mk (QuotientGroup.rightRel H₀) ((h : G) * rightCosetBorelSection H p.1))
    fun h₁ h₂ hh ↦ Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
      have hprod : ((h₂ : G) * rightCosetBorelSection H p.1) *
          ((h₁ : G) * rightCosetBorelSection H p.1)⁻¹ = ((h₂ * h₁⁻¹ : H) : G) := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv]
        group
      exact hprod ▸ Subgroup.mem_subgroupOf.mp (QuotientGroup.rightRel_apply.mp hh)))

private def unfoldInvFun {H₀ H : Subgroup G} (hle : H₀ ≤ H) [DiscreteTopology H] :
    RightCosetQuotient H₀ → RightCosetQuotient H × RightCosetQuotient (H₀.subgroupOf H) :=
  Quotient.lift (fun g : G ↦ (Quotient.mk (QuotientGroup.rightRel H) g,
      Quotient.mk (QuotientGroup.rightRel (H₀.subgroupOf H)) (borelRightCosetCoord H g)))
    fun g₁ g₂ hgg ↦ by
      have hmem₀ : g₂ * g₁⁻¹ ∈ H₀ := QuotientGroup.rightRel_apply.mp hgg
      have hmemH : g₂ * g₁⁻¹ ∈ H := hle hmem₀
      refine Prod.ext (Quotient.sound (QuotientGroup.rightRel_apply.mpr hmemH)) ?_
      have hg₂ : g₂ = ((⟨g₂ * g₁⁻¹, hmemH⟩ : H) : G) * g₁ := (inv_mul_cancel_right g₂ g₁).symm
      rw [hg₂, borelRightCosetCoord_mul_left]
      refine (Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)).symm
      rw [show borelRightCosetCoord H g₁ *
        (⟨g₂ * g₁⁻¹, hmemH⟩ * borelRightCosetCoord H g₁)⁻¹ = ⟨g₂ * g₁⁻¹, hmemH⟩⁻¹ by group]
      exact inv_mem (Subgroup.mem_subgroupOf.mpr hmem₀)

end SectionHelpers

private lemma map_prod_count_skew {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable Y] [DiscreteMeasurableSpace Y] (μ : Measure X)
    {g : X → X} (hg : Measurable g) (hμ : μ.map g = μ) (β : X → (Y ≃ Y))
    (hT : Measurable (fun p : X × Y ↦ (g p.1, β p.1 p.2))) :
    (μ.prod Measure.count).map (fun p : X × Y ↦ (g p.1, β p.1 p.2)) = μ.prod Measure.count := by
  ext S hS
  rw [Measure.map_apply hT hS, Measure.prod_apply (hT hS)]
  have hslice (x : X) :
      Measure.count (Prod.mk x ⁻¹' ((fun p : X × Y ↦ (g p.1, β p.1 p.2)) ⁻¹' S)) =
        Measure.count (Prod.mk (g x) ⁻¹' S) := by
    let e : Y ≃ᵐ Y := ⟨β x, fun _ _ ↦ MeasurableSet.of_discrete,
      fun _ _ ↦ MeasurableSet.of_discrete⟩
    have hcnt : (Measure.count : Measure Y).map e = Measure.count := by
      refine le_antisymm (e.injective.map_count_le e.measurable) ?_
      have hid : (Measure.count : Measure Y) = (Measure.count.map e.symm).map e := by
        rw [Measure.map_map e.measurable e.symm.measurable]
        simp
      nth_rw 1 [hid]
      exact Measure.map_mono (e.symm.injective.map_count_le e.symm.measurable) e.measurable
    change Measure.count (e ⁻¹' (Prod.mk (g x) ⁻¹' S)) = _
    rw [← Measure.map_apply e.measurable MeasurableSet.of_discrete, hcnt]
  simp_rw [hslice]
  rw [← lintegral_map (measurable_measure_prodMk_left hS) hg, hμ, ← Measure.prod_apply hS]

private def botRightCosetHomeomorph (G : Type*) [Group G] [TopologicalSpace G] :
    G ≃ₜ RightCosetQuotient (⊥ : Subgroup G) where
  toFun := Quotient.mk (QuotientGroup.rightRel (⊥ : Subgroup G))
  invFun := Quotient.lift id fun _ _ hab ↦
    (mul_inv_eq_one.mp (Subgroup.mem_bot.mp (QuotientGroup.rightRel_apply.mp hab))).symm
  left_inv _ := rfl
  right_inv z := Quotient.inductionOn z fun _ ↦ rfl
  continuous_toFun := continuous_quot_mk
  continuous_invFun := isQuotientMap_quotient_mk'.continuous_iff.mpr continuous_id

/-- Coset series $\sum_{\gamma \in H_0 \backslash H} f(\gamma g)$ of $f : G \to M$. -/
@[expose] def quotientSubgroupSum {G M : Type*} [Group G] [TopologicalSpace M] [AddCommMonoid M]
    (H₀ H : Subgroup G) (f : G → M) (g : G) : M :=
  ∑' q : RightCosetQuotient (H₀.subgroupOf H),
    leftCosetEval (H₀.subgroupOf H) (fun h : H ↦ f ((h : G) * g)) q

/-- For any left-$H_0$-invariant $f$, `quotientSubgroupSum H₀ H f` is left-$H$-invariant. -/
theorem isLeftSubgroupInvariant_quotientSubgroupSum {G M : Type*} [Group G] [TopologicalSpace M]
    [AddCommMonoid M] {H₀ H : Subgroup G} {f : G → M} (hf : IsLeftSubgroupInvariant H₀ f) :
    IsLeftSubgroupInvariant H (quotientSubgroupSum H₀ H f) := fun h₁ hh₁ g ↦ by
  have hinv_slice (x : G) : IsLeftSubgroupInvariant (H₀.subgroupOf H)
      (fun h : H ↦ f ((h : G) * x)) := fun k hk h ↦ by
    change f (((k * h : H) : G) * x) = f ((h : G) * x)
    rw [Subgroup.coe_mul, mul_assoc]
    exact hf (k : G) (Subgroup.mem_subgroupOf.mp hk) ((h : G) * x)
  have hterm (q : RightCosetQuotient (H₀.subgroupOf H)) :
      leftCosetEval (H₀.subgroupOf H) (fun h : H ↦ f ((h : G) * (h₁ * g))) q =
        leftCosetEval (H₀.subgroupOf H) (fun h : H ↦ f ((h : G) * g))
          (rightMulCoset (H₀.subgroupOf H) ⟨h₁, hh₁⟩ q) :=
    Quotient.inductionOn q fun h ↦ by
      rw [rightMulCoset_mk, leftCosetEval_mk (hinv_slice (h₁ * g)), leftCosetEval_mk (hinv_slice g)]
      change f ((h : G) * (h₁ * g)) = f (((h * ⟨h₁, hh₁⟩ : H) : G) * g)
      rw [Subgroup.coe_mul, mul_assoc]
  unfold quotientSubgroupSum
  simp_rw [hterm]
  exact (rightMulCoset (H₀.subgroupOf H) ⟨h₁, hh₁⟩).tsum_eq _

section UnfoldAndUnique

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

private lemma measurable_rightCosetBorelSection (H : Subgroup G) [DiscreteTopology H]
    [MeasurableSpace (RightCosetQuotient H)] [BorelSpace (RightCosetQuotient H)] :
    Measurable (rightCosetBorelSection H) := fun t ht ↦ by
  have hm_eq : ‹MeasurableSpace (RightCosetQuotient H)› = Quotient.instMeasurableSpace :=
    BorelSpace.measurable_eq.trans (quotientMeasurableSpace_eq_borel H).symm
  rw [hm_eq, measurableSet_quotient]
  exact (((continuous_of_discreteTopology (f := fun h : H ↦ (h⁻¹ : G))).measurable.comp
    (measurable_borelRightCosetCoord H)).mul measurable_id) ht

section UnfoldOperators

variable {H₀ H : Subgroup G} (hle : H₀ ≤ H) [DiscreteTopology H]
  [MeasurableSpace (RightCosetQuotient H)] [BorelSpace (RightCosetQuotient H)]
  [MeasurableSpace (RightCosetQuotient H₀)] [BorelSpace (RightCosetQuotient H₀)]

private def unfoldDecompEquiv :
    RightCosetQuotient H × RightCosetQuotient (H₀.subgroupOf H) ≃ᵐ RightCosetQuotient H₀ where
  toFun := unfoldToFun
  invFun := unfoldInvFun hle
  left_inv := fun ⟨z, q⟩ ↦ Quotient.inductionOn q fun h ↦ by
    dsimp only [unfoldToFun, unfoldInvFun, Quotient.liftOn_mk, Quotient.lift_mk]
    rw [borelRightCosetCoord_mul_rightCosetBorelSection]
    exact Prod.ext (mk_mul_rightCosetBorelSection H h z) rfl
  right_inv := fun y ↦ Quotient.inductionOn y fun g ↦ by
    dsimp only [unfoldToFun, unfoldInvFun, Quotient.lift_mk, Quotient.liftOn_mk]
    exact congrArg (Quotient.mk _) (coord_mul_rightCosetBorelSection H g)
  measurable_toFun := fun S hS ↦ by
    change MeasurableSet ((unfoldToFun (H₀ := H₀) (H := H)) ⁻¹' S)
    have hunion : (unfoldToFun (H₀ := H₀) (H := H)) ⁻¹' S =
        ⋃ q : RightCosetQuotient (H₀.subgroupOf H),
          ({z : RightCosetQuotient H | unfoldToFun (z, q) ∈ S} ×ˢ {q}) :=
      Set.ext fun ⟨_, _⟩ ↦ by simp
    rw [hunion]
    refine MeasurableSet.iUnion fun q ↦ MeasurableSet.prod ?_ MeasurableSet.of_discrete
    exact Quotient.inductionOn q fun h ↦ ((measurable_rightCosetMk H₀).comp
      ((continuous_const_mul (h : G)).measurable.comp (measurable_rightCosetBorelSection H))) hS
  measurable_invFun := fun S hS ↦ by
    have : DiscreteTopology H₀ := discreteTopology_of_le hle
    have : DiscreteMeasurableSpace H := discreteMeasurableSpace_of_discrete H
    have hm_eq : ‹MeasurableSpace (RightCosetQuotient H₀)› = Quotient.instMeasurableSpace :=
      BorelSpace.measurable_eq.trans (quotientMeasurableSpace_eq_borel H₀).symm
    rw [hm_eq, measurableSet_quotient]
    exact ((measurable_rightCosetMk H).prodMk
      ((measurable_quotient_mk' (s := QuotientGroup.rightRel (H₀.subgroupOf H))).comp
        (measurable_borelRightCosetCoord H))) hS

/-- Canonical lifted Borel measure on $H_0 \backslash G$ induced by $\mu$ on $H \backslash G$. -/
def unfoldCosetMeasure (μ : Measure (RightCosetQuotient H)) : Measure (RightCosetQuotient H₀) :=
  (μ.prod Measure.count).map (unfoldDecompEquiv hle)

/-- `unfoldCosetMeasure hle μ` is $\sigma$-finite whenever $\mu$ is $\sigma$-finite. -/
theorem sigmaFinite_unfoldCosetMeasure (μ : Measure (RightCosetQuotient H)) [SigmaFinite μ] :
    SigmaFinite (unfoldCosetMeasure hle μ) := (unfoldDecompEquiv hle).sigmaFinite_map

/-- `unfoldCosetMeasure hle μ` is right-$G$-invariant when $\mu$ is right-$G$-invariant. -/
theorem isRightInvariant_unfoldCosetMeasure (μ : Measure (RightCosetQuotient H))
    (hinv : IsRightInvariantCosetMeasure H μ) :
    IsRightInvariantCosetMeasure H₀ (unfoldCosetMeasure hle μ) := fun g₀ ↦ by
  have : Countable H := countable_discrete_subgroup H
  have : DiscreteMeasurableSpace H := discreteMeasurableSpace_of_discrete H
  let Ψ := unfoldDecompEquiv hle
  let α (z : RightCosetQuotient H) : H := borelRightCosetCoord H (rightCosetBorelSection H z * g₀)
  have hα : Measurable α := (measurable_borelRightCosetCoord H).comp
    ((continuous_mul_const g₀).measurable.comp (measurable_rightCosetBorelSection H))
  let T (p : RightCosetQuotient H × RightCosetQuotient (H₀.subgroupOf H)) :=
    (rightMulCoset H g₀ p.1, rightMulCoset (H₀.subgroupOf H) (α p.1) p.2)
  have hT₂ : Measurable (fun p : RightCosetQuotient H × RightCosetQuotient (H₀.subgroupOf H) ↦
      rightMulCoset (H₀.subgroupOf H) (α p.1) p.2) := fun S _ ↦ by
    have hun : (fun p : RightCosetQuotient H × RightCosetQuotient (H₀.subgroupOf H) ↦
        rightMulCoset (H₀.subgroupOf H) (α p.1) p.2) ⁻¹' S =
        ⋃ h : H, (α ⁻¹' {h}) ×ˢ (rightMulCoset (H₀.subgroupOf H) h ⁻¹' S) :=
      Set.ext fun ⟨_, _⟩ ↦ by simp
    rw [hun]
    exact MeasurableSet.iUnion fun h ↦ (hα MeasurableSet.of_discrete).prod MeasurableSet.of_discrete
  have hT : Measurable T := ((measurable_rightMulCoset H g₀).comp measurable_fst).prodMk hT₂
  have hcomp : (rightMulCoset H₀ g₀ ∘ Ψ) = Ψ ∘ T := funext fun ⟨z, q⟩ ↦ Ψ.symm.injective (by
    dsimp only [Function.comp_apply]
    rw [Ψ.symm_apply_apply]
    refine Quotient.inductionOn q fun h ↦ ?_
    change unfoldInvFun hle (Quotient.mk _ (((h : G) * rightCosetBorelSection H z) * g₀)) =
      T (z, Quotient.mk _ h)
    rw [mul_assoc]
    dsimp only [unfoldInvFun, T, Quotient.lift_mk]
    rw [borelRightCosetCoord_mul_left, rightMulCoset_mk]
    refine Prod.ext ?_ rfl
    have hmk : Quotient.mk (QuotientGroup.rightRel H)
        ((h : G) * (rightCosetBorelSection H z * g₀)) =
        Quotient.mk (QuotientGroup.rightRel H) (rightCosetBorelSection H z * g₀) :=
      Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
        have h1 : (rightCosetBorelSection H z * g₀) *
            ((h : G) * (rightCosetBorelSection H z * g₀))⁻¹ = ((h⁻¹ : H) : G) := by
          rw [Subgroup.coe_inv]
          group
        exact h1 ▸ (h⁻¹ : H).2))
    rw [hmk, ← rightMulCoset_mk, mk_rightCosetBorelSection])
  unfold unfoldCosetMeasure
  rw [Measure.map_map (measurable_rightMulCoset H₀ g₀) Ψ.measurable, hcomp,
    ← Measure.map_map Ψ.measurable hT,
    map_prod_count_skew μ (measurable_rightMulCoset H g₀) (hinv g₀)
      (fun z ↦ rightMulCoset (H₀.subgroupOf H) (α z)) hT]

/-- `unfoldCosetMeasure hle μ` is open-positive whenever $\mu$ is open-positive. -/
theorem isOpenPosMeasure_unfoldCosetMeasure (μ : Measure (RightCosetQuotient H))
    [Measure.IsOpenPosMeasure μ] : (unfoldCosetMeasure hle μ).IsOpenPosMeasure := ⟨fun U hU hne ↦ by
  let Ψ := unfoldDecompEquiv hle
  obtain ⟨y₀, hy₀⟩ := hne
  obtain ⟨g₀, rfl⟩ := Quotient.exists_rep y₀
  let V : Set (RightCosetQuotient H) :=
    Quotient.mk (QuotientGroup.rightRel H) '' (Quotient.mk (QuotientGroup.rightRel H₀) ⁻¹' U)
  have hV_open : IsOpen V := isOpenMap_rightCosetMk H _ (hU.preimage continuous_quot_mk)
  have hV_pos : 0 < μ V := hV_open.measure_pos μ ⟨Quotient.mk _ g₀, ⟨g₀, hy₀, rfl⟩⟩
  have hle_slice : V.indicator 1 ≤ fun z ↦ Measure.count (Prod.mk z ⁻¹' (Ψ ⁻¹' U)) := fun z ↦ by
    by_cases hz : z ∈ V
    · rw [Set.indicator_of_mem hz, Pi.one_apply]
      obtain ⟨g, hgU, rfl⟩ := hz
      let qg : RightCosetQuotient (H₀.subgroupOf H) := Quotient.mk _ (borelRightCosetCoord H g)
      have hmem : qg ∈ Prod.mk (Quotient.mk (QuotientGroup.rightRel H) g) ⁻¹' (Ψ ⁻¹' U) := by
        change unfoldToFun (Quotient.mk _ g, qg) ∈ U
        dsimp only [unfoldToFun, qg, Quotient.liftOn_mk]
        rwa [coord_mul_rightCosetBorelSection]
      exact (Measure.count_singleton qg).symm ▸ measure_mono (Set.singleton_subset_iff.mpr hmem)
    · simp [Set.indicator_of_notMem hz]
  have hge : μ V ≤ unfoldCosetMeasure hle μ U := by
    unfold unfoldCosetMeasure
    rw [Measure.map_apply Ψ.measurable hU.measurableSet,
      Measure.prod_apply (hU.measurableSet.preimage Ψ.measurable),
      ← lintegral_indicator_one hV_open.measurableSet]
    exact lintegral_mono hle_slice
  exact (hV_pos.trans_le hge).ne'⟩

private lemma quotientSubgroupSum_eval_eq_tsum_unfold {M : Type*} [TopologicalSpace M]
    [AddCommMonoid M] {f : G → M} (hf : IsLeftSubgroupInvariant H₀ f) (z : RightCosetQuotient H) :
    leftCosetEval H (quotientSubgroupSum H₀ H f) z =
      ∑' q : RightCosetQuotient (H₀.subgroupOf H),
        leftCosetEval H₀ f (unfoldDecompEquiv hle (z, q)) := by
  rw [← mk_rightCosetBorelSection H z,
    leftCosetEval_mk (isLeftSubgroupInvariant_quotientSubgroupSum hf),
    mk_rightCosetBorelSection H z]
  unfold quotientSubgroupSum
  refine tsum_congr fun q ↦ Quotient.inductionOn q fun h ↦ ?_
  have hinv_slice : IsLeftSubgroupInvariant (H₀.subgroupOf H)
      (fun k : H ↦ f ((k : G) * rightCosetBorelSection H z)) := fun k hk m ↦ by
    change f (((k * m : H) : G) * rightCosetBorelSection H z) = _
    rw [Subgroup.coe_mul, mul_assoc]
    exact hf (k : G) (Subgroup.mem_subgroupOf.mp hk) _
  exact (leftCosetEval_mk hinv_slice h).trans
    (leftCosetEval_mk hf ((h : G) * rightCosetBorelSection H z)).symm

/-- **Global Quotient Unfolding Theorem (`ENNReal`)**. -/
theorem lintegral_quotientSubgroupSum (μ : Measure (RightCosetQuotient H))
    {f : G → ℝ≥0∞} (hf_meas : Measurable f) (hf_inv : IsLeftSubgroupInvariant H₀ f) :
    ∫⁻ z, leftCosetEval H (quotientSubgroupSum H₀ H f) z ∂μ =
      ∫⁻ y, leftCosetEval H₀ f y ∂(unfoldCosetMeasure hle μ) := by
  have : DiscreteTopology H₀ := discreteTopology_of_le hle
  have hm₀_eq : ‹MeasurableSpace (RightCosetQuotient H₀)› = Quotient.instMeasurableSpace :=
    BorelSpace.measurable_eq.trans (quotientMeasurableSpace_eq_borel H₀).symm
  have hφ_meas : Measurable (leftCosetEval H₀ f) := fun S hS ↦ by
    rw [hm₀_eq, measurableSet_quotient, ← Set.preimage_comp,
      (funext (leftCosetEval_mk hf_inv) :
        leftCosetEval H₀ f ∘ Quotient.mk (QuotientGroup.rightRel H₀) = f)]
    exact hf_meas hS
  let Ψ := unfoldDecompEquiv hle
  unfold unfoldCosetMeasure
  rw [lintegral_map hφ_meas Ψ.measurable,
    lintegral_prod (fun p ↦ leftCosetEval H₀ f (Ψ p)) (hφ_meas.comp Ψ.measurable).aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  rw [lintegral_count]
  exact quotientSubgroupSum_eval_eq_tsum_unfold hle hf_inv z

private lemma integral_count_unfold_eq {f : G → ℂ} (hf_inv : IsLeftSubgroupInvariant H₀ f)
    (z : RightCosetQuotient H) :
    leftCosetEval H (quotientSubgroupSum H₀ H f) z =
      ∫ q, leftCosetEval H₀ f (unfoldDecompEquiv hle (z, q)) ∂Measure.count := by
  rw [quotientSubgroupSum_eval_eq_tsum_unfold hle hf_inv z,
    ← Measure.sum_smul_dirac (Measure.count : Measure (RightCosetQuotient (H₀.subgroupOf H))),
    integral_sum_dirac (f := fun q ↦ leftCosetEval H₀ f (unfoldDecompEquiv hle (z, q)))
      (fun _ ↦ by simp)]
  simp

/-- **Integrability of Folded Coset Series (`ℂ`)**. -/
theorem integrable_quotientSubgroupSum_complex (μ : Measure (RightCosetQuotient H))
    {f : G → ℂ} (hf_inv : IsLeftSubgroupInvariant H₀ f)
    (hf_int : Integrable (leftCosetEval H₀ f) (unfoldCosetMeasure hle μ)) :
    Integrable (leftCosetEval H (quotientSubgroupSum H₀ H f)) μ := by
  let Ψ := unfoldDecompEquiv hle
  have hmp : MeasurePreserving Ψ (μ.prod Measure.count) (unfoldCosetMeasure hle μ) :=
    ⟨Ψ.measurable, rfl⟩
  rw [funext (integral_count_unfold_eq hle hf_inv)]
  exact ((hmp.integrable_comp_emb Ψ.measurableEmbedding).mpr hf_int).integral_prod_left

/-- **Global Quotient Unfolding Theorem (`ℂ`)**. -/
theorem integral_quotientSubgroupSum_complex (μ : Measure (RightCosetQuotient H)) [SigmaFinite μ]
    {f : G → ℂ} (hf_inv : IsLeftSubgroupInvariant H₀ f)
    (hf_int : Integrable (leftCosetEval H₀ f) (unfoldCosetMeasure hle μ)) :
    ∫ z, leftCosetEval H (quotientSubgroupSum H₀ H f) z ∂μ =
      ∫ y, leftCosetEval H₀ f y ∂(unfoldCosetMeasure hle μ) := by
  let Ψ := unfoldDecompEquiv hle
  have hmp : MeasurePreserving Ψ (μ.prod Measure.count) (unfoldCosetMeasure hle μ) :=
    ⟨Ψ.measurable, rfl⟩
  rw [← hmp.integral_comp Ψ.measurableEmbedding (leftCosetEval H₀ f),
    integral_prod (fun p ↦ leftCosetEval H₀ f (Ψ p))
      ((hmp.integrable_comp_emb Ψ.measurableEmbedding).mpr hf_int)]
  exact integral_congr_ae (Eventually.of_forall (integral_count_unfold_eq hle hf_inv))

end UnfoldOperators

/-- **Measure Uniqueness on Discrete Right-Coset Quotients**: any two finite open-positive
right-$G$-invariant Borel measures on $H \backslash G$ differ by a positive scalar multiple. -/
theorem exists_pos_smul_eq_of_discrete (H : Subgroup G) [DiscreteTopology H]
    [MeasurableSpace (RightCosetQuotient H)] [BorelSpace (RightCosetQuotient H)]
    (μ₁ μ₂ : Measure (RightCosetQuotient H))
    [Measure.IsOpenPosMeasure μ₁] [IsFiniteMeasure μ₁] (hinv₁ : IsRightInvariantCosetMeasure H μ₁)
    [Measure.IsOpenPosMeasure μ₂] [IsFiniteMeasure μ₂] (hinv₂ : IsRightInvariantCosetMeasure H μ₂) :
    ∃ c : NNReal, 0 < (c : ℝ) ∧ μ₂ = c • μ₁ := by
  have : BorelSpace (RightCosetQuotient (⊥ : Subgroup G)) :=
    ⟨quotientMeasurableSpace_eq_borel (⊥ : Subgroup G)⟩
  let e₀ := (botRightCosetHomeomorph G).toMeasurableEquiv
  let Φ := (unfoldDecompEquiv (bot_le : (⊥ : Subgroup G) ≤ H)).trans e₀.symm
  let q₁ : RightCosetQuotient ((⊥ : Subgroup G).subgroupOf H) := Quotient.mk _ 1
  obtain ⟨K₀⟩ := PositiveCompacts.nonempty' (α := G)
  let η : Measure G := (Measure.haarMeasure K₀).inv
  have hmap_eq (μ : Measure (RightCosetQuotient H)) :
      (unfoldCosetMeasure (bot_le : (⊥ : Subgroup G) ≤ H) μ).map e₀.symm =
        (μ.prod Measure.count).map Φ :=
    Measure.map_map e₀.symm.measurable (unfoldDecompEquiv bot_le).measurable
  have hrecover (μ : Measure (RightCosetQuotient H)) {A : Set (RightCosetQuotient H)}
      (hA : MeasurableSet A) :
      ((μ.prod Measure.count).map Φ) (Φ.symm ⁻¹' (A ×ˢ {q₁})) = μ A := by
    rw [Measure.map_apply Φ.measurable ((hA.prod MeasurableSet.of_discrete).preimage
      Φ.symm.measurable)]
    have hpre : Φ ⁻¹' (Φ.symm ⁻¹' (A ×ˢ {q₁})) = A ×ˢ {q₁} := Set.ext fun p ↦ by simp
    rw [hpre, Measure.prod_prod, Measure.count_singleton, mul_one]
  let F : Set G := Φ.symm ⁻¹' (Set.univ ×ˢ {q₁})
  have hlift (μ : Measure (RightCosetQuotient H)) [Measure.IsOpenPosMeasure μ] [IsFiniteMeasure μ]
      (hinv : IsRightInvariantCosetMeasure H μ) :
      let ν := (μ.prod Measure.count).map Φ
      ν = (ν.inv K₀) • η ∧ ν.inv K₀ ≠ 0 ∧ ν.inv K₀ ≠ ∞ ∧ η F ≠ 0 := by
    let ν := (μ.prod Measure.count).map Φ
    have : SigmaFinite ν := Φ.sigmaFinite_map
    have : ν.IsMulRightInvariant := ⟨fun g₀ ↦ by
      have hinter : (· * g₀) ∘ e₀.symm = e₀.symm ∘ rightMulCoset ⊥ g₀ :=
        funext fun y ↦ Quotient.inductionOn y fun _ ↦ rfl
      change Measure.map (· * g₀) ((μ.prod Measure.count).map Φ) = (μ.prod Measure.count).map Φ
      rw [← hmap_eq μ, Measure.map_map (measurable_mul_const g₀) e₀.symm.measurable, hinter,
        ← Measure.map_map e₀.symm.measurable (measurable_rightMulCoset ⊥ g₀),
        isRightInvariant_unfoldCosetMeasure bot_le μ hinv g₀]⟩
    have hν_eq : ν = (ν.inv K₀) • η := (Measure.inv_inv ν).symm.trans
      ((congrArg Measure.inv (Measure.haarMeasure_unique ν.inv K₀)).trans
        (Measure.map_smul (ν.inv K₀) continuous_inv.measurable.aemeasurable))
    have hpos : 0 < ν F := (hrecover μ MeasurableSet.univ).symm ▸
      isOpen_univ.measure_pos μ ⟨Quotient.mk _ 1, Set.mem_univ _⟩
    have hlt : ν F < ∞ := (hrecover μ MeasurableSet.univ).symm ▸ measure_lt_top μ Set.univ
    have hη_ne : η F ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ≥0∞) (by
      rw [hν_eq, smul_apply, smul_eq_mul, h0, mul_zero] at hpos
      exact hpos)
    have hc_ne : ν.inv K₀ ≠ 0 := fun h0 ↦ lt_irrefl (0 : ℝ≥0∞) (by
      rw [hν_eq, smul_apply, smul_eq_mul, h0, zero_mul] at hpos
      exact hpos)
    have hc_top : ν.inv K₀ ≠ ∞ := fun htop ↦ lt_irrefl ∞ (by
      rw [hν_eq, smul_apply, smul_eq_mul, htop, ENNReal.top_mul hη_ne] at hlt
      exact hlt)
    exact ⟨hν_eq, hc_ne, hc_top, hη_ne⟩
  let ν₁ := (μ₁.prod Measure.count).map Φ
  let ν₂ := (μ₂.prod Measure.count).map Φ
  obtain ⟨hν₁_eq, hc₁_ne, hc₁_top, _⟩ := hlift μ₁ hinv₁
  obtain ⟨hν₂_eq, hc₂_ne, hc₂_top, _⟩ := hlift μ₂ hinv₂
  let c : NNReal := (ν₂.inv K₀ / ν₁.inv K₀).toNNReal
  have hdiv_ne : ν₂.inv K₀ / ν₁.inv K₀ ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hc₂_ne, hc₁_top⟩
  have hdiv_top : ν₂.inv K₀ / ν₁.inv K₀ ≠ ∞ := ENNReal.div_ne_top hc₂_top hc₁_ne
  have hc_pos : 0 < (c : ℝ) := by exact_mod_cast ENNReal.toNNReal_pos hdiv_ne hdiv_top
  have hν_rel : ν₂ = c • ν₁ := by
    dsimp only [ν₁, ν₂]
    rw [hν₂_eq, hν₁_eq, ENNReal.smul_def, smul_smul, ENNReal.coe_toNNReal hdiv_top,
      ENNReal.div_mul_cancel hc₁_ne hc₁_top]
  refine ⟨c, hc_pos, Measure.ext fun A hA ↦ ?_⟩
  simpa only [smul_apply, ν₁, ν₂, hrecover _ hA] using
    congrArg (fun ν : Measure G ↦ ν (Φ.symm ⁻¹' (A ×ˢ {q₁}))) hν_rel

end UnfoldAndUnique

end QuotientHaarAndUnfolding

end PaperLib.NumberTheory.Automorphic.SphericalSatake
