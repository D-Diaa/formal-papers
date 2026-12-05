/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.RankinSelberg.AdelicQuotientHaar

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bruhat–Weil Unipotent Quotient Haar Measure, Weil–Mackey Uniqueness, and Double-Coset Volumes

For any second-countable locally compact Hausdorff unimodular Borel group $G$ (`[μG.IsHaarMeasure]`,
`[μG.IsMulRightInvariant]`) and closed unimodular subgroup $U \le G$ (`[μU.IsHaarMeasure]`,
`[μU.IsMulRightInvariant]`), constructs the Bruhat–Weil quotient Haar measure
`unipotentQuotientHaar` on $U \backslash G$ (`RightCosetQuotient U`), proves cutoff independence,
Tonelli and complex Bochner Fubini, right-$G$-invariance, $\sigma$-finiteness, open-positivity,
Weil–Mackey scalar uniqueness (`exists_pos_smul_eq_unipotentQuotientHaar`), and double-coset cell
volumes (`unipotentQuotientHaar_image_mul_compact`).

## Main declarations

- `isInvInvariant_of_mulRightInvariant`, `t2Space_rightCosetQuotient_of_isClosed`,
  `quotientMeasurableSpace_eq_borel_of_isClosed`, `measurable_leftCosetEval_iff_of_isClosed`,
  `sigmaFinite_haar_of_isClosed`
- `bruhatWeilCutoff`, `measurable_bruhatWeilCutoff`, `bruhatWeilCutoff_lt_top`,
  `lintegral_bruhatWeilCutoff_eq_one`, `unipotentQuotientHaar`
- `lintegral_unipotentQuotientHaar`, `unipotentQuotientHaar_eq_of_cutoff`,
  `isRightInvariant_unipotentQuotientHaar`, `isFiniteMeasureOnCompacts_unipotentQuotientHaar`,
  `sigmaFinite_unipotentQuotientHaar`, `isOpenPosMeasure_unipotentQuotientHaar`,
  `integrable_and_integral_unipotentQuotientHaar`
- `exists_pos_smul_eq_unipotentQuotientHaar`, `unipotentQuotientHaar_image_mul_compact`

## Source clarifications

None.
-/
public noncomputable section

open AutomorphicForm

open Function Set TopologicalSpace Topology
open MeasureTheory hiding RightCosetQuotient
open scoped BigOperators ENNReal NNReal Pointwise

namespace PaperLib

open AutomorphicForm.RankinSelberg.AdelicRankinSelberg

namespace AutomorphicForm.RankinSelberg.AdelicRankinSelberg.GlobalUnfolding

section BruhatWeilQuotientHaar
/-- Every `s`-finite measure on a measurable group that is both left- and right-translation
invariant is automatically inversion-invariant. -/
theorem isInvInvariant_of_mulRightInvariant {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [SFinite μ]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] : μ.IsInvInvariant where
  inv_eq_self := by
    ext t ht
    rw [Measure.inv_apply]
    by_cases hex : ∃ s : Set G, MeasurableSet s ∧ μ s ≠ 0 ∧ μ s ≠ ⊤
    · rcases hex with ⟨s, hs, hs0, hstop⟩
      have hshear := measure_mul_lintegral_eq μ μ hs (t.indicator fun _ ↦ (1 : ℝ≥0∞))
        (measurable_const.indicator ht)
      rw [lintegral_indicator ht, setLIntegral_one] at hshear
      have hcongr : (fun x ↦ μ ((fun z ↦ z * x) ⁻¹' s) * t.indicator (fun _ ↦ (1 : ℝ≥0∞)) x⁻¹) =
          fun x ↦ μ s * (t⁻¹).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
        ext x
        rw [measure_preimage_mul_right μ x s]
        by_cases hx : x ∈ t⁻¹
        · rw [Set.indicator_of_mem (Set.mem_inv.mp hx), Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem (fun hm ↦ hx (Set.mem_inv.mpr hm)),
            Set.indicator_of_notMem hx]
      rw [hcongr, lintegral_const_mul _ (measurable_const.indicator ht.inv),
        lintegral_indicator ht.inv, setLIntegral_one] at hshear
      exact ((ENNReal.mul_right_inj hs0 hstop).mp hshear).symm
    · by_cases ht0 : μ t = 0
      · rw [ht0]
        exact (measure_inv_null μ).mpr ht0
      · have httop : μ t = ⊤ := by
          by_contra hntop
          exact hex ⟨t, ht, ht0, hntop⟩
        have htinv0 : μ t⁻¹ ≠ 0 := mt (measure_inv_null μ).mp ht0
        have htinvtop : μ t⁻¹ = ⊤ := by
          by_contra hntop
          exact hex ⟨t⁻¹, ht.inv, htinv0, hntop⟩
        rw [htinvtop, httop]

/-- Borel measurable single-sided multiplication on subgroups of Borel topological groups. -/
local instance instMeasurableMulSubgroupUQH {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (U : Subgroup G) : MeasurableMul U :=
  ⟨fun _ ↦ ((continuous_const.mul continuous_id).measurable.comp measurable_subtype_coe).subtype_mk,
   fun _ ↦ ((continuous_id.mul continuous_const).measurable.comp measurable_subtype_coe).subtype_mk⟩

/-- Borel measurable multiplication on subgroups of second-countable Borel topological groups. -/
local instance instMeasurableMul₂SubgroupUQH {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (U : Subgroup G) : MeasurableMul₂ U :=
  ⟨((measurable_subtype_coe.comp measurable_fst).mul
    (measurable_subtype_coe.comp measurable_snd)).subtype_mk⟩

/-- Borel measurable inversion on subgroups of Borel topological groups. -/
local instance instMeasurableInvSubgroupUQH {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (U : Subgroup G) : MeasurableInv U :=
  ⟨(continuous_inv.measurable.comp measurable_subtype_coe).subtype_mk⟩

private lemma measurable_rightCosetMk_borel {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace G] (U : Subgroup G)
    [mQ : MeasurableSpace (RightCosetQuotient U)] [hBQ : BorelSpace (RightCosetQuotient U)] :
    @Measurable G (RightCosetQuotient U) _ mQ (Quotient.mk (QuotientGroup.rightRel U)) := by
  have hm : mQ = borel (RightCosetQuotient U) := @BorelSpace.measurable_eq _ _ mQ hBQ
  subst hm
  exact measurable_generateFrom fun V hV ↦ (hV.preimage continuous_quot_mk).measurableSet

private lemma measurable_rightMulCoset_borel {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : Subgroup G) (g₀ : G)
    [mQ : MeasurableSpace (RightCosetQuotient U)] [hBQ : BorelSpace (RightCosetQuotient U)] :
    @Measurable (RightCosetQuotient U) (RightCosetQuotient U) mQ mQ (rightMulCoset U g₀) := by
  have hm : mQ = borel (RightCosetQuotient U) := @BorelSpace.measurable_eq _ _ mQ hBQ
  subst hm
  have hcont : Continuous (rightMulCoset U g₀) :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr
      (continuous_quot_mk.comp (continuous_id.mul continuous_const))
  exact hcont.borel_measurable

/-- Hausdorff separation on `RightCosetQuotient U` for any closed subgroup `U ≤ G`. -/
theorem t2Space_rightCosetQuotient_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : Subgroup G} (hU : IsClosed (U : Set G)) :
    T2Space (RightCosetQuotient U) := by
  let π := Quotient.mk (QuotientGroup.rightRel U)
  refine ⟨fun q₁ q₂ hne ↦ ?_⟩
  obtain ⟨g₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨g₂, rfl⟩ := Quotient.exists_rep q₂
  have hnot_mem : g₁ * g₂⁻¹ ∉ (U : Set G) := fun hm ↦
    hne (Quotient.sound (QuotientGroup.rightRel_apply.mpr hm)).symm
  have hcont_mul : Continuous (fun p : G × G ↦ p.1 * p.2⁻¹) :=
    continuous_fst.mul (continuous_inv.comp continuous_snd)
  obtain ⟨V₁, V₂, hV₁, hV₂, hg₁, hg₂, hsub⟩ :=
    isOpen_prod_iff.mp (hU.isOpen_compl.preimage hcont_mul) g₁ g₂ hnot_mem
  refine ⟨π '' V₁, π '' V₂, QuotientHaar.isOpenMap_rightCosetMk U V₁ hV₁,
    QuotientHaar.isOpenMap_rightCosetMk U V₂ hV₂, ⟨g₁, hg₁, rfl⟩, ⟨g₂, hg₂, rfl⟩,
    Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq_q⟩
  have hrel : x₂ * x₁⁻¹ ∈ U := QuotientGroup.rightRel_apply.mp (Quotient.exact heq_q.symm)
  have hrel' : x₁ * x₂⁻¹ ∈ (U : Set G) := by
    have hinv_eq : (x₂ * x₁⁻¹)⁻¹ = x₁ * x₂⁻¹ := by group
    rw [← hinv_eq]
    exact U.inv_mem hrel
  exact hsub (Set.mk_mem_prod hx₁ hx₂) hrel'

/-- On a second-countable LCH Borel group $G$, the quotient $\sigma$-algebra on
`RightCosetQuotient U` coincides with `borel` for every closed subgroup $U \le G$. -/
theorem quotientMeasurableSpace_eq_borel_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} (hU : IsClosed (U : Set G)) :
    (Quotient.instMeasurableSpace : MeasurableSpace (RightCosetQuotient U)) =
      borel (RightCosetQuotient U) := by
  have h_pol : PolishSpace G := TopologicalSpace.polishSpace_of_locallyCompact_secondCountable G
  have h_t2 : T2Space (RightCosetQuotient U) := t2Space_rightCosetQuotient_of_isClosed hU
  have h_lc : LocallyCompactSpace (RightCosetQuotient U) :=
    QuotientHaar.locallyCompactSpace_rightCosetQuotient U
  have h_sc : SecondCountableTopology (RightCosetQuotient U) :=
    QuotientHaar.secondCountableTopology_rightCosetQuotient U
  let mB : MeasurableSpace (RightCosetQuotient U) := borel (RightCosetQuotient U)
  have hmB : @BorelSpace (RightCosetQuotient U) _ mB := ⟨rfl⟩
  obtain ⟨c, hc⟩ := @MeasureTheory.exists_isBorelRightInverse_of_isOpenMap G (RightCosetQuotient U)
    _ _ _ _ _ _ mB (@BorelSpace.opensMeasurable _ _ mB hmB)
    (Quotient.mk (QuotientGroup.rightRel U))
    continuous_quot_mk (QuotientHaar.isOpenMap_rightCosetMk U) Quotient.mk_surjective
  refine le_antisymm (fun S hS ↦ ?_) (MeasurableSpace.generateFrom_le fun V hV ↦
    measurableSet_quotient.mpr (hV.preimage continuous_quot_mk).measurableSet)
  have heq : c ⁻¹' (Quotient.mk (QuotientGroup.rightRel U) ⁻¹' S) = S :=
    Set.ext fun y ↦ by simp only [Set.mem_preimage, hc.apply_eq y]
  exact heq ▸ hc.measurable (measurableSet_quotient.mp hS)

/-- Measurability equivalence for `leftCosetEval U` on Borel right-coset quotients of closed
subgroups. -/
theorem measurable_leftCosetEval_iff_of_isClosed {G α : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} (hU : IsClosed (U : Set G))
    [MeasurableSpace (RightCosetQuotient U)] [BorelSpace (RightCosetQuotient U)]
    [Zero α] [MeasurableSpace α] {F_fn : G → α} (hinv : IsLeftSubgroupInvariant U F_fn) :
    Measurable (leftCosetEval U F_fn) ↔ Measurable F_fn := by
  have hm_eq : ‹MeasurableSpace (RightCosetQuotient U)› = Quotient.instMeasurableSpace :=
    BorelSpace.measurable_eq.trans (quotientMeasurableSpace_eq_borel_of_isClosed hU).symm
  constructor
  · intro hm
    have hcomp : leftCosetEval U F_fn ∘ Quotient.mk (QuotientGroup.rightRel U) = F_fn :=
      funext (leftCosetEval_mk hinv)
    rw [← hcomp]
    exact hm.comp (measurable_rightCosetMk_borel U)
  · intro hm s hs
    rw [hm_eq, measurableSet_quotient]
    have hpre : Quotient.mk (QuotientGroup.rightRel U) ⁻¹' (leftCosetEval U F_fn ⁻¹' s) =
        F_fn ⁻¹' s := by
      ext g
      simp only [Set.mem_preimage, leftCosetEval_mk hinv]
    rw [hpre]
    exact hm hs

/-- Every Haar measure on a closed subgroup $U$ of a second-countable locally compact group $G$ is
$\sigma$-finite. -/
theorem sigmaFinite_haar_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    {U : Subgroup G} (hU : IsClosed (U : Set G)) (μU : Measure U) [μU.IsHaarMeasure] :
    SigmaFinite μU :=
  ⟨⟨{
    set := fun n ↦ (Subtype.val : U → G) ⁻¹' compactCovering G n
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ (hU.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_compactCovering G n)).measure_lt_top
    spanning := Set.eq_univ_of_forall fun u ↦ by
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (iUnion_compactCovering G ▸ Set.mem_univ (u : G))
      exact Set.mem_iUnion.mpr ⟨n, hn⟩ }⟩⟩

private def bwCompactNhds (G : Type*) [Group G] [TopologicalSpace G] [LocallyCompactSpace G] :
    Set G := (exists_compact_mem_nhds (1 : G)).choose

private lemma isCompact_bwCompactNhds (G : Type*) [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] : IsCompact (bwCompactNhds G) :=
  (exists_compact_mem_nhds (1 : G)).choose_spec.1

private lemma mem_nhds_bwCompactNhds (G : Type*) [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] : bwCompactNhds G ∈ 𝓝 (1 : G) :=
  (exists_compact_mem_nhds (1 : G)).choose_spec.2

private def bwRawWeight (G : Type*) [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [SecondCountableTopology G] (g : G) : ℝ≥0∞ :=
  ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) *
    (interior (bwCompactNhds G)).indicator (fun _ ↦ (1 : ℝ≥0∞))
      (g * (TopologicalSpace.denseSeq G n)⁻¹)

private lemma measurable_bwRawWeight (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] : Measurable (bwRawWeight G) :=
  Measurable.tsum fun _ ↦ ((measurable_const.indicator isOpen_interior.measurableSet).comp
    (continuous_id.mul continuous_const).measurable).const_mul _

private lemma bwRawWeight_lt_top (G : Type*) [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [SecondCountableTopology G] (g : G) : bwRawWeight G g < ⊤ :=
  lt_of_le_of_lt (Summable.tsum_le_tsum
    (fun _ ↦ mul_le_of_le_one_right (by positivity) (Set.indicator_le_self _ _ _))
    CompleteLattice.summable CompleteLattice.summable) (by
      simp_rw [pow_succ']
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
      exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (by norm_num)).lt_top ENNReal.ofNat_lt_top)

private lemma measure_preimage_bwOpen_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {U : Subgroup G} (hU : IsClosed (U : Set G)) (μU : Measure U)
    [μU.IsHaarMeasure] [μU.IsMulRightInvariant] :
    ∃ M : ℝ≥0∞, M < ⊤ ∧
      ∀ x : G, μU {u : U | (u : G) * x ∈ interior (bwCompactNhds G)} ≤ M := by
  let V : Set G := bwCompactNhds G
  have hV : IsCompact V := isCompact_bwCompactNhds G
  have hVV : IsCompact (V * V⁻¹) := hV.mul hV.inv
  let K_U : Set U := (Subtype.val : U → G) ⁻¹' (V * V⁻¹)
  have hK_comp : IsCompact K_U := hU.isClosedEmbedding_subtypeVal.isCompact_preimage hVV
  refine ⟨μU K_U, hK_comp.measure_lt_top, fun x ↦ ?_⟩
  by_cases hne : {u : U | (u : G) * x ∈ interior V}.Nonempty
  · obtain ⟨u₀, hu₀⟩ := hne
    have hsub : {u : U | (u : G) * x ∈ interior V} ⊆ (· * u₀⁻¹) ⁻¹' K_U := fun u hu ↦ by
      change (((u * u₀⁻¹ : U) : G)) ∈ V * V⁻¹
      have h_eq : ((u * u₀⁻¹ : U) : G) = ((u : G) * x) * ((u₀ : G) * x)⁻¹ := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv]
        group
      rw [h_eq]
      exact Set.mul_mem_mul (interior_subset hu) (Set.inv_mem_inv.mpr (interior_subset hu₀))
    exact (measure_mono hsub).trans_eq (measure_preimage_mul_right μU u₀⁻¹ K_U)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

/-- Canonical Borel Bruhat–Weil cutoff $\eta : G \to [0, \infty]$ for a closed unimodular subgroup
$U \le G$, normalized so $\int_U \eta(u g)\,d\mu_U(u) = 1$ for every $g \in G$. -/
def bruhatWeilCutoff {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] (U : Subgroup G) (μU : Measure U)
    (g : G) : ℝ≥0∞ :=
  bwRawWeight G g * (∫⁻ u : U, bwRawWeight G ((u : G) * g) ∂μU)⁻¹

section CutoffProperties

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  (U : Subgroup G) (μU : Measure U)
  [μU.IsHaarMeasure] [SigmaFinite μU] [μU.IsMulRightInvariant]

omit [T2Space G] [SigmaFinite μU] in
private lemma lintegral_bwRawWeight_pos_and_lt_top (hU : IsClosed (U : Set G)) (g : G) :
    0 < (∫⁻ u : U, bwRawWeight G ((u : G) * g) ∂μU) ∧
      (∫⁻ u : U, bwRawWeight G ((u : G) * g) ∂μU) < ⊤ := by
  let O : Set G := interior (bwCompactNhds G)
  have h1O : (1 : G) ∈ O := mem_interior_iff_mem_nhds.mpr (mem_nhds_bwCompactNhds G)
  have hopen_y : IsOpen {y : G | g * y⁻¹ ∈ O} :=
    isOpen_interior.preimage (continuous_const.mul continuous_inv)
  have hg_mem : g ∈ {y : G | g * y⁻¹ ∈ O} := by
    change g * g⁻¹ ∈ O
    rwa [mul_inv_cancel]
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, g * (TopologicalSpace.denseSeq G n₀)⁻¹ ∈ O :=
    (TopologicalSpace.denseRange_denseSeq G).exists_mem_open hopen_y ⟨g, hg_mem⟩
  let W₀ : Set U := {u : U | (u : G) * (g * (TopologicalSpace.denseSeq G n₀)⁻¹) ∈ O}
  have hW₀_open : IsOpen W₀ :=
    isOpen_interior.preimage (continuous_subtype_val.mul continuous_const)
  have h1W₀ : (1 : U) ∈ W₀ := by
    change (1 : G) * (g * (TopologicalSpace.denseSeq G n₀)⁻¹) ∈ O
    rwa [one_mul]
  have hW₀_pos : 0 < μU W₀ := hW₀_open.measure_pos μU ⟨1, h1W₀⟩
  have hpos : 0 < ∫⁻ u : U, bwRawWeight G ((u : G) * g) ∂μU := by
    have hc_pos : 0 < ((2 : ℝ≥0∞)⁻¹) ^ (n₀ + 1) :=
      ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
    have hle : ((2 : ℝ≥0∞)⁻¹) ^ (n₀ + 1) * μU W₀ ≤
        ∫⁻ u : U, bwRawWeight G ((u : G) * g) ∂μU := by
      rw [← setLIntegral_const, ← lintegral_indicator hW₀_open.measurableSet]
      refine lintegral_mono fun u ↦ ?_
      by_cases hu : u ∈ W₀
      · rw [Set.indicator_of_mem hu]
        unfold bwRawWeight
        refine le_trans ?_ (Summable.le_tsum CompleteLattice.summable n₀ (fun _ _ ↦ bot_le))
        have hmem_u : ((u : G) * g) * (TopologicalSpace.denseSeq G n₀)⁻¹ ∈ O := by
          rw [mul_assoc]
          exact hu
        rw [Set.indicator_of_mem hmem_u, mul_one]
      · rw [Set.indicator_of_notMem hu]
        exact bot_le
    exact lt_of_lt_of_le (ENNReal.mul_pos hc_pos.ne' hW₀_pos.ne') hle
  obtain ⟨M, hM_lt, hM⟩ := measure_preimage_bwOpen_le hU μU
  have hlt : (∫⁻ u : U, bwRawWeight G ((u : G) * g) ∂μU) < ⊤ := by
    have hae_m (n : ℕ) : AEMeasurable (fun u : U ↦ ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) *
        O.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (((u : G) * g) * (TopologicalSpace.denseSeq G n)⁻¹)) μU :=
      (((measurable_const.indicator isOpen_interior.measurableSet).comp
        ((continuous_subtype_val.mul continuous_const).mul
          continuous_const).measurable).const_mul _).aemeasurable
    have htsum_eq : (∫⁻ u : U, bwRawWeight G ((u : G) * g) ∂μU) =
        ∑' n : ℕ, ∫⁻ u : U, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) *
          O.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (((u : G) * g) * (TopologicalSpace.denseSeq G n)⁻¹) ∂μU :=
      lintegral_tsum hae_m
    rw [htsum_eq]
    have hterm (n : ℕ) :
        (∫⁻ u : U, ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) *
          O.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (((u : G) * g) * (TopologicalSpace.denseSeq G n)⁻¹) ∂μU) ≤
          ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) * M := by
      let Su : Set U := {u : U | (u : G) * (g * (TopologicalSpace.denseSeq G n)⁻¹) ∈ O}
      have hms_u : MeasurableSet Su :=
        isOpen_interior.measurableSet.preimage
          (continuous_subtype_val.mul continuous_const).measurable
      have hind_eq (u : U) :
          O.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (((u : G) * g) * (TopologicalSpace.denseSeq G n)⁻¹) =
          Su.indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
        by_cases hm : u ∈ Su
        · have hm' : ((u : G) * g) * (TopologicalSpace.denseSeq G n)⁻¹ ∈ O := by
            rw [mul_assoc]
            exact hm
          rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm]
        · have hm' : ((u : G) * g) * (TopologicalSpace.denseSeq G n)⁻¹ ∉ O := by
            rw [mul_assoc]
            exact hm
          rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm]
      simp_rw [hind_eq]
      rw [lintegral_const_mul _ (measurable_const.indicator hms_u),
        lintegral_indicator hms_u, setLIntegral_one]
      exact mul_le_mul_of_nonneg_left (hM _) bot_le
    refine lt_of_le_of_lt
      (Summable.tsum_le_tsum hterm CompleteLattice.summable CompleteLattice.summable) ?_
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ hM_lt
    simp_rw [pow_succ']
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr (by norm_num)).lt_top ENNReal.ofNat_lt_top
  exact ⟨hpos, hlt⟩

omit [T2Space G] [μU.IsHaarMeasure] [SigmaFinite μU] in
private lemma lintegral_bwRawWeight_left_inv (u₀ : U) (g : G) :
    (∫⁻ u : U, bwRawWeight G ((u : G) * ((u₀ : G) * g)) ∂μU) =
      ∫⁻ u : U, bwRawWeight G ((u : G) * g) ∂μU := by
  have heq : (fun u : U ↦ bwRawWeight G ((u : G) * ((u₀ : G) * g))) =
      fun u : U ↦ bwRawWeight G (((u * u₀ : U) : G) * g) := by
    ext u
    rw [Subgroup.coe_mul, mul_assoc]
  rw [heq, lintegral_mul_right_eq_self (fun v : U ↦ bwRawWeight G ((v : G) * g)) u₀]

omit [T2Space G] [μU.IsHaarMeasure] [μU.IsMulRightInvariant] in
/-- Borel measurability of `bruhatWeilCutoff U μU`. -/
theorem measurable_bruhatWeilCutoff :
    Measurable (bruhatWeilCutoff U μU) := by
  have hm_prod : Measurable (fun p : U × G ↦ bwRawWeight G ((p.1 : G) * p.2)) :=
    (measurable_bwRawWeight G).comp
      ((continuous_subtype_val.comp continuous_fst).mul continuous_snd).measurable
  exact (measurable_bwRawWeight G).mul hm_prod.lintegral_prod_left'.inv

omit [T2Space G] [SigmaFinite μU] in
/-- Pointwise finiteness `bruhatWeilCutoff U μU g < ⊤`. -/
theorem bruhatWeilCutoff_lt_top (hU : IsClosed (U : Set G)) (g : G) :
    bruhatWeilCutoff U μU g < ⊤ :=
  ENNReal.mul_lt_top (bwRawWeight_lt_top G g)
    (ENNReal.inv_lt_top.mpr (lintegral_bwRawWeight_pos_and_lt_top U μU hU g).1)

omit [T2Space G] [SigmaFinite μU] in
/-- Left-$U$-fiber normalization $\int_U \eta(u g)\,d\mu_U(u) = 1$ for every $g \in G$. -/
theorem lintegral_bruhatWeilCutoff_eq_one (hU : IsClosed (U : Set G)) (g : G) :
    (∫⁻ u : U, bruhatWeilCutoff U μU ((u : G) * g) ∂μU) = 1 := by
  obtain ⟨hpos, hlt⟩ := lintegral_bwRawWeight_pos_and_lt_top U μU hU g
  have hcongr (u : U) : bruhatWeilCutoff U μU ((u : G) * g) =
      bwRawWeight G ((u : G) * g) * (∫⁻ v : U, bwRawWeight G ((v : G) * g) ∂μU)⁻¹ := by
    unfold bruhatWeilCutoff
    rw [lintegral_bwRawWeight_left_inv U μU u g]
  have hm_u : Measurable (fun u : U ↦ bwRawWeight G ((u : G) * g)) :=
    (measurable_bwRawWeight G).comp (continuous_subtype_val.mul continuous_const).measurable
  simp_rw [hcongr]
  rw [lintegral_mul_const _ hm_u, ENNReal.mul_inv_cancel hpos.ne' hlt.ne]

/-- Canonical Bruhat–Weil quotient Haar measure on $U \backslash G$ (`RightCosetQuotient U`). -/
def unipotentQuotientHaar (μG : Measure G)
    [MeasurableSpace (RightCosetQuotient U)] : Measure (RightCosetQuotient U) :=
  (μG.withDensity (bruhatWeilCutoff U μU)).map (Quotient.mk (QuotientGroup.rightRel U))

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [μU.IsHaarMeasure] [SigmaFinite μU] in
/-- Left-$U$-invariance of `g ↦ ∫⁻ u : U, f ((u : G) * g) ∂μU`. -/
theorem isLeftSubgroupInvariant_lintegral_fiber (f : G → ℝ≥0∞) :
    IsLeftSubgroupInvariant U (fun g : G ↦ ∫⁻ u : U, f ((u : G) * g) ∂μU) := by
  intro u₀ hu₀ g
  have heq : (fun u : U ↦ f ((u : G) * (u₀ * g))) =
      fun u : U ↦ f (((u * ⟨u₀, hu₀⟩ : U) : G) * g) := by
    ext u
    rw [Subgroup.coe_mul, mul_assoc]
  dsimp only
  rw [heq, lintegral_mul_right_eq_self (fun v : U ↦ f ((v : G) * g)) ⟨u₀, hu₀⟩]

private lemma lintegral_eq_of_cutoff (hU : IsClosed (U : Set G)) (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (RightCosetQuotient U)] [BorelSpace (RightCosetQuotient U)]
    {η : G → ℝ≥0∞} (hη_meas : Measurable η)
    (hη_one : ∀ g : G, (∫⁻ u : U, η ((u : G) * g) ∂μU) = 1)
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ g : G, f g ∂μG) =
      ∫⁻ q : RightCosetQuotient U,
        leftCosetEval U (fun g ↦ ∫⁻ u : U, f ((u : G) * g) ∂μU) q
        ∂((μG.withDensity η).map (Quotient.mk (QuotientGroup.rightRel U))) := by
  have hinv_U : μU.IsInvInvariant := isInvInvariant_of_mulRightInvariant μU
  let F_in : G → ℝ≥0∞ := fun g ↦ ∫⁻ u : U, f ((u : G) * g) ∂μU
  have hF_meas : Measurable F_in :=
    (hf.comp ((continuous_subtype_val.comp continuous_fst).mul
      continuous_snd).measurable).lintegral_prod_left'
  have hF_inv : IsLeftSubgroupInvariant U F_in := isLeftSubgroupInvariant_lintegral_fiber U μU f
  have hq_meas : Measurable (leftCosetEval U F_in) :=
    (measurable_leftCosetEval_iff_of_isClosed hU hF_inv).mpr hF_meas
  have hπ_meas : Measurable (Quotient.mk (QuotientGroup.rightRel U)) :=
    measurable_rightCosetMk_borel U
  rw [lintegral_map hq_meas hπ_meas]
  have hwd_eq : (∫⁻ a : G,
      leftCosetEval U F_in (Quotient.mk (QuotientGroup.rightRel U) a) ∂μG.withDensity η) =
      ∫⁻ g : G, ∫⁻ u : U, η g * f ((u : G) * g) ∂μU ∂μG := by
    refine (lintegral_withDensity_eq_lintegral_mul₀ hη_meas.aemeasurable
      (hq_meas.comp hπ_meas).aemeasurable).trans (lintegral_congr fun g ↦ ?_)
    change η g * leftCosetEval U F_in (Quotient.mk (QuotientGroup.rightRel U) g) = _
    rw [leftCosetEval_mk hF_inv g]
    exact (lintegral_const_mul (η g)
      (hf.comp (continuous_subtype_val.mul continuous_const).measurable)).symm
  rw [hwd_eq]
  have hprod_meas : Measurable (fun p : G × U ↦ η p.1 * f ((p.2 : G) * p.1)) :=
    (hη_meas.comp measurable_fst).mul
      (hf.comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst).measurable)
  rw [lintegral_lintegral_swap hprod_meas.aemeasurable]
  have hshift (u : U) :
      (∫⁻ g : G, η g * f ((u : G) * g) ∂μG) =
        ∫⁻ h : G, η (((u⁻¹ : U) : G) * h) * f h ∂μG := by
    conv_rhs => rw [← lintegral_mul_left_eq_self
      (fun h : G ↦ η (((u⁻¹ : U) : G) * h) * f h) (u : G)]
    refine lintegral_congr fun g ↦ ?_
    rw [Subgroup.coe_inv, inv_mul_cancel_left]
  simp_rw [hshift]
  have hprod_meas2 : Measurable (fun p : U × G ↦ η (((p.1⁻¹ : U) : G) * p.2) * f p.2) :=
    (hη_meas.comp ((continuous_subtype_val.comp (continuous_inv.comp continuous_fst)).mul
      continuous_snd).measurable).mul (hf.comp measurable_snd)
  rw [lintegral_lintegral_swap hprod_meas2.aemeasurable]
  refine (lintegral_congr fun h ↦ ?_).symm
  have hm_u : Measurable (fun u : U ↦ η (((u⁻¹ : U) : G) * h)) :=
    hη_meas.comp ((continuous_subtype_val.comp continuous_inv).mul continuous_const).measurable
  rw [lintegral_mul_const (f h) hm_u,
    lintegral_inv_eq_self (fun u : U ↦ η ((u : G) * h)), hη_one h, one_mul]

/-- **Bruhat–Weil Tonelli Unfolding Identity**: for every Borel-measurable $f : G \to [0, \infty]$,
$\int_G f(g)\,d\mu_G(g) = \int_{U \backslash G} \left(\int_U f(u g)\,d\mu_U(u)\right)
d\mu_{U \backslash G}$. -/
theorem lintegral_unipotentQuotientHaar (hU : IsClosed (U : Set G))
    (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (RightCosetQuotient U)] [BorelSpace (RightCosetQuotient U)]
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ g : G, f g ∂μG) =
      ∫⁻ q : RightCosetQuotient U,
        leftCosetEval U (fun g ↦ ∫⁻ u : U, f ((u : G) * g) ∂μU) q
        ∂(unipotentQuotientHaar U μU μG) :=
  lintegral_eq_of_cutoff U μU hU μG (measurable_bruhatWeilCutoff U μU)
    (lintegral_bruhatWeilCutoff_eq_one U μU hU) hf

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma rightCosetMk_mul_left_eq (g : G) (u : U) :
    Quotient.mk (QuotientGroup.rightRel U) ((u : G) * g) =
      Quotient.mk (QuotientGroup.rightRel U) g :=
  Quotient.sound (QuotientGroup.rightRel_apply.mpr (by
    have heq : g * ((u : G) * g)⁻¹ = ((u⁻¹ : U) : G) := by
      rw [Subgroup.coe_inv]
      group
    rw [heq]
    exact (u⁻¹ : U).2))

/-- **Cutoff Independence**: `unipotentQuotientHaar U μU μG` coincides with
`(μG.withDensity η').map π` for *every* Borel-measurable cutoff $\eta' : G \to [0, \infty]$
satisfying $\int_U \eta'(u g)\,d\mu_U(u) = 1$. -/
theorem unipotentQuotientHaar_eq_of_cutoff (hU : IsClosed (U : Set G))
    (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (RightCosetQuotient U)] [BorelSpace (RightCosetQuotient U)]
    {η' : G → ℝ≥0∞} (hη'_meas : Measurable η')
    (hη'_one : ∀ g : G, (∫⁻ u : U, η' ((u : G) * g) ∂μU) = 1) :
    (μG.withDensity η').map (Quotient.mk (QuotientGroup.rightRel U)) =
      unipotentQuotientHaar U μU μG := by
  let π := Quotient.mk (QuotientGroup.rightRel U)
  have hπ_meas : Measurable π := measurable_rightCosetMk_borel U
  refine Measure.ext fun S hS ↦ ?_
  let f : G → ℝ≥0∞ := fun g ↦ η' g * (π ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) g
  have hf_meas : Measurable f := hη'_meas.mul (measurable_const.indicator (hπ_meas hS))
  have hlhs : ((μG.withDensity η').map π) S = ∫⁻ g : G, f g ∂μG := by
    rw [Measure.map_apply hπ_meas hS, withDensity_apply _ (hπ_meas hS),
      ← lintegral_indicator (hπ_meas hS)]
    refine lintegral_congr fun g ↦ ?_
    by_cases hg : g ∈ π ⁻¹' S
    · simp [f, hg]
    · simp [f, hg]
  have hrhs : unipotentQuotientHaar U μU μG S =
      ∫⁻ q : RightCosetQuotient U,
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) q ∂(unipotentQuotientHaar U μU μG) := by
    rw [lintegral_indicator hS, setLIntegral_one]
  rw [hlhs, hrhs, lintegral_unipotentQuotientHaar U μU hU μG hf_meas]
  refine lintegral_congr fun q ↦ ?_
  obtain ⟨g, rfl⟩ := Quotient.exists_rep q
  rw [leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU f) g]
  have hcongr (u : U) : f ((u : G) * g) =
      η' ((u : G) * g) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (π g) := by
    dsimp only [f, π]
    change η' ((u : G) * g) * S.indicator (fun _ ↦ (1 : ℝ≥0∞))
      (Quotient.mk (QuotientGroup.rightRel U) ((u : G) * g)) = _
    rw [rightCosetMk_mul_left_eq U g u]
  have hm_u : Measurable (fun u : U ↦ η' ((u : G) * g)) :=
    hη'_meas.comp (continuous_subtype_val.mul continuous_const).measurable
  simp_rw [hcongr]
  rw [lintegral_mul_const _ hm_u, hη'_one g, one_mul]

/-- Right-$G$-invariance of `unipotentQuotientHaar` when `μG` is right-invariant. -/
theorem isRightInvariant_unipotentQuotientHaar (hU : IsClosed (U : Set G))
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    [MeasurableSpace (RightCosetQuotient U)] [BorelSpace (RightCosetQuotient U)] :
    IsRightInvariantCosetMeasure U (unipotentQuotientHaar U μU μG) := by
  intro g₀
  let π := Quotient.mk (QuotientGroup.rightRel U)
  have hπ_meas : Measurable π := measurable_rightCosetMk_borel U
  have hrm_meas : Measurable (rightMulCoset U g₀) := measurable_rightMulCoset_borel U g₀
  have hmul_meas : Measurable (fun x : G ↦ x * g₀) :=
    (continuous_id.mul continuous_const).measurable
  let η : G → ℝ≥0∞ := bruhatWeilCutoff U μU
  let η₀ : G → ℝ≥0∞ := fun g ↦ η (g * g₀⁻¹)
  have hmul_inv_meas : Measurable (fun x : G ↦ x * g₀⁻¹) :=
    (continuous_id.mul continuous_const).measurable
  have hη₀_meas : Measurable η₀ := (measurable_bruhatWeilCutoff U μU).comp hmul_inv_meas
  have hη₀_one (g : G) : (∫⁻ u : U, η₀ ((u : G) * g) ∂μU) = 1 := by
    simp_rw [η₀, mul_assoc]
    exact lintegral_bruhatWeilCutoff_eq_one U μU hU (g * g₀⁻¹)
  have hcomm : rightMulCoset U g₀ ∘ π = π ∘ (fun x : G ↦ x * g₀) :=
    funext (rightMulCoset_mk U g₀)
  rw [unipotentQuotientHaar, Measure.map_map hrm_meas hπ_meas, hcomm,
    ← Measure.map_map hπ_meas hmul_meas]
  have hwd : (μG.withDensity η).map (fun x : G ↦ x * g₀) = μG.withDensity η₀ := by
    refine Measure.ext fun A hA ↦ ?_
    have hmp : MeasurePreserving (fun x : G ↦ x * g₀⁻¹) μG μG :=
      measurePreserving_mul_right μG g₀⁻¹
    rw [Measure.map_apply hmul_meas hA, withDensity_apply _ (hA.preimage hmul_meas),
      withDensity_apply _ hA, ← lintegral_indicator (hA.preimage hmul_meas),
      ← lintegral_indicator hA]
    have hpull := (Homeomorph.mulRight g₀⁻¹).measurableEmbedding.lintegral_map (μ := μG)
      (((fun x : G ↦ x * g₀) ⁻¹' A).indicator η)
    change (∫⁻ a : G, ((fun x : G ↦ x * g₀) ⁻¹' A).indicator η a
        ∂Measure.map (fun x : G ↦ x * g₀⁻¹) μG) =
      ∫⁻ a : G, ((fun x : G ↦ x * g₀) ⁻¹' A).indicator η (a * g₀⁻¹) ∂μG at hpull
    rw [hmp.map_eq] at hpull
    rw [hpull]
    refine lintegral_congr fun x ↦ ?_
    have hcanc : (x * g₀⁻¹) * g₀ = x := inv_mul_cancel_right x g₀
    by_cases hx : x ∈ A
    · have hx' : x * g₀⁻¹ ∈ (fun y : G ↦ y * g₀) ⁻¹' A := by
        change (x * g₀⁻¹) * g₀ ∈ A
        rwa [hcanc]
      rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx]
    · have hx' : x * g₀⁻¹ ∉ (fun y : G ↦ y * g₀) ⁻¹' A := by
        change (x * g₀⁻¹) * g₀ ∉ A
        rwa [hcanc]
      rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
  rw [hwd]
  exact unipotentQuotientHaar_eq_of_cutoff U μU hU μG hη₀_meas hη₀_one

omit [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private lemma exists_compact_lift_of_compact_quotient
    {K : Set (RightCosetQuotient U)} (hK : IsCompact K) :
    ∃ C : Set G, IsCompact C ∧ K ⊆ Quotient.mk (QuotientGroup.rightRel U) '' C := by
  let π := Quotient.mk (QuotientGroup.rightRel U)
  have hopen : IsOpenMap π := QuotientHaar.isOpenMap_rightCosetMk U
  choose V hV_comp hV_nhds using fun g : G ↦ exists_compact_mem_nhds g
  have hcov : K ⊆ ⋃ g ∈ π ⁻¹' K, π '' interior (V g) := fun q hq ↦ by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    exact Set.mem_biUnion hq ⟨g, mem_interior_iff_mem_nhds.mpr (hV_nhds g), rfl⟩
  obtain ⟨F_fin, _, hF_fin, hF_cov⟩ := hK.elim_finite_subcover_image
    (fun g _ ↦ hopen _ isOpen_interior) hcov
  refine ⟨⋃ g ∈ F_fin, V g, hF_fin.isCompact_biUnion fun g _ ↦ hV_comp g, hF_cov.trans ?_⟩
  rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨hgF, rfl⟩, x, hx, rfl⟩
  exact ⟨x, Set.mem_biUnion hgF (interior_subset hx), rfl⟩

/-- `unipotentQuotientHaar U μU μG` assigns finite measure to every compact subset of
`RightCosetQuotient U`. -/
theorem isFiniteMeasureOnCompacts_unipotentQuotientHaar (hU : IsClosed (U : Set G))
    (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (RightCosetQuotient U)] [BorelSpace (RightCosetQuotient U)] :
    IsFiniteMeasureOnCompacts (unipotentQuotientHaar U μU μG) where
  lt_top_of_isCompact := by
    intro K hK
    have hT2 : T2Space (RightCosetQuotient U) := t2Space_rightCosetQuotient_of_isClosed hU
    obtain ⟨C, hC_comp, hKC⟩ := exists_compact_lift_of_compact_quotient U hK
    let V_U : Set U := (Subtype.val : U → G) ⁻¹' bwCompactNhds G
    have hVU_comp : IsCompact V_U :=
      hU.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_bwCompactNhds G)
    have hVU_open : IsOpen ((Subtype.val : U → G) ⁻¹' interior (bwCompactNhds G)) :=
      isOpen_interior.preimage continuous_subtype_val
    have hVU_pos : 0 < μU V_U := lt_of_lt_of_le
      (hVU_open.measure_pos μU ⟨1, mem_interior_iff_mem_nhds.mpr (mem_nhds_bwCompactNhds G)⟩)
      (measure_mono (Set.preimage_mono interior_subset))
    let W : Set G := (Subtype.val : U → G) '' V_U
    have hW_comp : IsCompact W := hVU_comp.image continuous_subtype_val
    have hWC_comp : IsCompact (W * C) := hW_comp.mul hC_comp
    have hWC_meas : MeasurableSet (W * C) := hWC_comp.isClosed.measurableSet
    have hbound : μU V_U * unipotentQuotientHaar U μU μG K ≤ μG (W * C) := by
      have h1 : μU V_U * unipotentQuotientHaar U μU μG K =
          ∫⁻ q : RightCosetQuotient U,
            K.indicator (fun _ ↦ μU V_U) q ∂(unipotentQuotientHaar U μU μG) := by
        rw [lintegral_indicator hK.isClosed.measurableSet, setLIntegral_const]
      have h2 : μG (W * C) = ∫⁻ g : G, (W * C).indicator (fun _ ↦ (1 : ℝ≥0∞)) g ∂μG := by
        rw [lintegral_indicator hWC_meas, setLIntegral_one]
      rw [h1, h2, lintegral_unipotentQuotientHaar U μU hU μG (measurable_const.indicator hWC_meas)]
      refine lintegral_mono fun q ↦ ?_
      by_cases hq : q ∈ K
      · rw [Set.indicator_of_mem hq]
        obtain ⟨c, hcC, rfl⟩ := hKC hq
        rw [leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU
          ((W * C).indicator (fun _ ↦ (1 : ℝ≥0∞)))) c]
        have hsub : V_U ⊆ {u : U | (u : G) * c ∈ W * C} := fun u hu ↦
          ⟨(u : G), ⟨u, hu, rfl⟩, c, hcC, rfl⟩
        rw [← setLIntegral_one V_U]
        refine (setLIntegral_mono' hVU_comp.isClosed.measurableSet fun u hu ↦ ?_).trans
          (setLIntegral_le_lintegral _ _)
        have hmem_wc : (u : G) * c ∈ W * C := hsub hu
        rw [Set.indicator_of_mem hmem_wc]
      · rw [Set.indicator_of_notMem hq]
        exact bot_le
    by_contra htop
    rw [not_lt_top_iff] at htop
    rw [htop, ENNReal.mul_top hVU_pos.ne'] at hbound
    exact not_le_of_gt hWC_comp.measure_lt_top hbound

/-- $\sigma$-finiteness of `unipotentQuotientHaar U μU μG`. -/
theorem sigmaFinite_unipotentQuotientHaar (hU : IsClosed (U : Set G))
    (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (RightCosetQuotient U)] [BorelSpace (RightCosetQuotient U)] :
    SigmaFinite (unipotentQuotientHaar U μU μG) := by
  let hfin : IsFiniteMeasureOnCompacts (unipotentQuotientHaar U μU μG) :=
    isFiniteMeasureOnCompacts_unipotentQuotientHaar U μU hU μG
  let π := Quotient.mk (QuotientGroup.rightRel U)
  let S : ℕ → Set (RightCosetQuotient U) := fun n ↦ π '' compactCovering G n
  refine ⟨⟨{
    set := S
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ hfin.lt_top_of_isCompact ((isCompact_compactCovering G n).image
      continuous_quot_mk)
    spanning := Set.eq_univ_of_forall fun q ↦ by
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (iUnion_compactCovering G ▸ Set.mem_univ g)
      exact Set.mem_iUnion.mpr ⟨n, g, hn, rfl⟩ }⟩⟩

/-- Open-positivity of `unipotentQuotientHaar U μU μG`. -/
theorem isOpenPosMeasure_unipotentQuotientHaar (hU : IsClosed (U : Set G))
    (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (RightCosetQuotient U)] [BorelSpace (RightCosetQuotient U)] :
    Measure.IsOpenPosMeasure (unipotentQuotientHaar U μU μG) where
  open_pos := by
    intro V hV hne
    let π := Quotient.mk (QuotientGroup.rightRel U)
    have hπ_meas : Measurable π := measurable_rightCosetMk_borel U
    obtain ⟨q₀, hq₀⟩ := hne
    obtain ⟨g₀, rfl⟩ := Quotient.exists_rep q₀
    have hV_m : MeasurableSet (π ⁻¹' V) := hV.measurableSet.preimage hπ_meas
    have hpos_G : 0 < μG (π ⁻¹' V) :=
      (hV.preimage continuous_quot_mk).measure_pos μG ⟨g₀, hq₀⟩
    intro h0
    have hlhs : μG (π ⁻¹' V) =
        ∫⁻ g : G, (π ⁻¹' V).indicator (fun _ ↦ (1 : ℝ≥0∞)) g ∂μG := by
      rw [lintegral_indicator hV_m, setLIntegral_one]
    rw [hlhs, lintegral_unipotentQuotientHaar U μU hU μG
      (measurable_const.indicator hV_m)] at hpos_G
    have hzero_rhs : (∫⁻ q : RightCosetQuotient U,
        leftCosetEval U (fun g ↦
          ∫⁻ u : U, (π ⁻¹' V).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((u : G) * g) ∂μU) q
        ∂(unipotentQuotientHaar U μU μG)) = 0 := by
      refine (lintegral_eq_zero_iff
        ((measurable_leftCosetEval_iff_of_isClosed hU
          (isLeftSubgroupInvariant_lintegral_fiber U μU _)).mpr
          ((measurable_const.indicator hV_m).comp
            ((continuous_subtype_val.comp continuous_fst).mul
              continuous_snd).measurable).lintegral_prod_left')).mpr ?_
      have hae_not : ∀ᵐ q ∂(unipotentQuotientHaar U μU μG), q ∉ V :=
        ae_iff.mpr (by simpa using h0)
      filter_upwards [hae_not] with q hq
      obtain ⟨g, rfl⟩ := Quotient.mk_surjective q
      rw [leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU
        ((π ⁻¹' V).indicator (fun _ ↦ (1 : ℝ≥0∞)))) g]
      have h0_in (u : U) : (π ⁻¹' V).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((u : G) * g) = 0 := by
        refine Set.indicator_of_notMem (fun hm ↦ hq ?_) _
        change Quotient.mk (QuotientGroup.rightRel U) ((u : G) * g) ∈ V at hm
        rwa [rightCosetMk_mul_left_eq U g u] at hm
      simp_rw [h0_in, lintegral_zero]
      rfl
    exact hpos_G.ne' hzero_rhs

omit [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [μU.IsHaarMeasure] [SigmaFinite μU] in
/-- Left-$U$-invariance of `g ↦ ∫ u : U, f ((u : G) * g) ∂μU`. -/
theorem isLeftSubgroupInvariant_integral_fiber (f : G → ℂ) :
    IsLeftSubgroupInvariant U (fun g : G ↦ ∫ u : U, f ((u : G) * g) ∂μU) := by
  intro u₀ hu₀ g
  dsimp only
  have heq : (fun u : U ↦ f ((u : G) * (u₀ * g))) =
      fun u : U ↦ f (((u * ⟨u₀, hu₀⟩ : U) : G) * g) := by
    ext u
    rw [Subgroup.coe_mul, mul_assoc]
  rw [heq]
  exact (measurePreserving_mul_right μU (⟨u₀, hu₀⟩ : U)).integral_comp
    (Homeomorph.mulRight (⟨u₀, hu₀⟩ : U)).measurableEmbedding (fun v : U ↦ f ((v : G) * g))

private lemma fiber_ae_eq_of_ae_eq (hU : IsClosed (U : Set G)) (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (RightCosetQuotient U)] [BorelSpace (RightCosetQuotient U)]
    {f₁ f₂ : G → ℂ} (hae : f₁ =ᵐ[μG] f₂) :
    ∀ᵐ q ∂(unipotentQuotientHaar U μU μG),
      ∀ g : G, Quotient.mk (QuotientGroup.rightRel U) g = q →
        (fun u : U ↦ f₁ ((u : G) * g)) =ᵐ[μU] fun u : U ↦ f₂ ((u : G) * g) := by
  let N_set : Set G := {g | f₁ g ≠ f₂ g}
  have hN_m : MeasurableSet (toMeasurable μG N_set) := measurableSet_toMeasurable μG N_set
  have hN_null : μG (toMeasurable μG N_set) = 0 := by
    rw [measure_toMeasurable]
    exact hae
  have hN_q : (∫⁻ q : RightCosetQuotient U,
      leftCosetEval U (fun g ↦
        ∫⁻ u : U, (toMeasurable μG N_set).indicator (fun _ ↦ (1 : ℝ≥0∞))
          ((u : G) * g) ∂μU) q
      ∂(unipotentQuotientHaar U μU μG)) = 0 := by
    rw [← lintegral_unipotentQuotientHaar U μU hU μG (measurable_const.indicator hN_m),
      lintegral_indicator hN_m, setLIntegral_one, hN_null]
  have hae_q := (lintegral_eq_zero_iff
    ((measurable_leftCosetEval_iff_of_isClosed hU
      (isLeftSubgroupInvariant_lintegral_fiber U μU _)).mpr
      ((measurable_const.indicator hN_m).comp
        ((continuous_subtype_val.comp continuous_fst).mul
          continuous_snd).measurable).lintegral_prod_left')).mp hN_q
  filter_upwards [hae_q] with q hq0 g rfl
  rw [leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU
    ((toMeasurable μG N_set).indicator (fun _ ↦ (1 : ℝ≥0∞)))) g] at hq0
  have hu_ae := (lintegral_eq_zero_iff
    ((measurable_const.indicator hN_m).comp
      (continuous_subtype_val.mul continuous_const).measurable)).mp hq0
  filter_upwards [hu_ae] with u hu0
  refine not_ne_iff.mp fun hm ↦ ?_
  have hm' := subset_toMeasurable μG N_set hm
  change (toMeasurable μG N_set).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((u : G) * g) = 0 at hu0
  rw [Set.indicator_of_mem hm'] at hu0
  exact one_ne_zero hu0

/-- **Bruhat–Weil Complex Bochner Fubini Identity**: if $f : G \to \mathbb{C}$ is `μG`-integrable,
then the quotient fiber integral $U g \mapsto \int_U f(u g)\,d\mu_U(u)$ is integrable against
`unipotentQuotientHaar U μU μG` and its integral equals $\int_G f(g)\,d\mu_G(g)$ (moreover, any
`AEStronglyMeasurable` $f$ whose iterated norm `lintegral` is finite is `μG`-integrable). -/
theorem integrable_and_integral_unipotentQuotientHaar (hU : IsClosed (U : Set G))
    (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (RightCosetQuotient U)] [BorelSpace (RightCosetQuotient U)] :
    (∀ {f : G → ℂ}, AEStronglyMeasurable f μG →
      (∫⁻ q : RightCosetQuotient U,
        leftCosetEval U (fun g ↦ ∫⁻ u : U, ‖f ((u : G) * g)‖ₑ ∂μU) q
        ∂(unipotentQuotientHaar U μU μG)) < ⊤ →
      Integrable f μG) ∧
    (∀ {f : G → ℂ}, Integrable f μG →
      Integrable (leftCosetEval U (fun g ↦ ∫ u : U, f ((u : G) * g) ∂μU))
        (unipotentQuotientHaar U μU μG) ∧
      (∫ g : G, f g ∂μG) =
        ∫ q : RightCosetQuotient U,
          leftCosetEval U (fun g ↦ ∫ u : U, f ((u : G) * g) ∂μU) q
          ∂(unipotentQuotientHaar U μU μG)) := by
  have hinv_U : μU.IsInvInvariant := isInvInvariant_of_mulRightInvariant μU
  let π := Quotient.mk (QuotientGroup.rightRel U)
  have hπ_meas : Measurable π := measurable_rightCosetMk_borel U
  refine ⟨fun {f} hf_asm hfin ↦ ?_, fun {f} hf_int ↦ ?_⟩
  · let f₀ : G → ℂ := hf_asm.mk f
    have hf₀_meas : Measurable f₀ := hf_asm.measurable_mk
    have hae : f =ᵐ[μG] f₀ := hf_asm.ae_eq_mk
    have hf₀_lt : (∫⁻ g : G, ‖f₀ g‖ₑ ∂μG) < ⊤ := by
      rw [lintegral_unipotentQuotientHaar U μU hU μG hf₀_meas.eNorm]
      have heq_ae : (leftCosetEval U (fun g ↦ ∫⁻ u : U, ‖f₀ ((u : G) * g)‖ₑ ∂μU)) =ᵐ[
          unipotentQuotientHaar U μU μG]
          leftCosetEval U (fun g ↦ ∫⁻ u : U, ‖f ((u : G) * g)‖ₑ ∂μU) := by
        filter_upwards [fiber_ae_eq_of_ae_eq U μU hU μG hae] with q hq
        obtain ⟨g, rfl⟩ := Quotient.mk_surjective q
        rw [leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU (fun x ↦ ‖f₀ x‖ₑ)) g,
          leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU (fun x ↦ ‖f x‖ₑ)) g]
        refine lintegral_congr_ae ?_
        filter_upwards [hq g rfl] with u hu
        rw [hu]
      rw [lintegral_congr_ae heq_ae]
      exact hfin
    exact Integrable.congr ⟨hf₀_meas.aestronglyMeasurable, hf₀_lt⟩ hae.symm
  · let f₀ : G → ℂ := hf_int.1.mk f
    have hf₀_meas : Measurable f₀ := hf_int.1.measurable_mk
    have hae : f =ᵐ[μG] f₀ := hf_int.1.ae_eq_mk
    have hf₀_int : Integrable f₀ μG := hf_int.congr hae
    have hae_int_eq : (leftCosetEval U (fun g ↦ ∫ u : U, f ((u : G) * g) ∂μU)) =ᵐ[
        unipotentQuotientHaar U μU μG]
        leftCosetEval U (fun g ↦ ∫ u : U, f₀ ((u : G) * g) ∂μU) := by
      filter_upwards [fiber_ae_eq_of_ae_eq U μU hU μG hae] with q hq
      obtain ⟨g, rfl⟩ := Quotient.mk_surjective q
      rw [leftCosetEval_mk (isLeftSubgroupInvariant_integral_fiber U μU f) g,
        leftCosetEval_mk (isLeftSubgroupInvariant_integral_fiber U μU f₀) g]
      exact integral_congr_ae (hq g rfl)
    let F₀ : G → ℂ := fun g ↦ ∫ u : U, f₀ ((u : G) * g) ∂μU
    have hF₀_inv : IsLeftSubgroupInvariant U F₀ := isLeftSubgroupInvariant_integral_fiber U μU f₀
    have hF₀_sm : StronglyMeasurable F₀ :=
      (hf₀_meas.stronglyMeasurable.comp_measurable
        ((continuous_subtype_val.comp continuous_fst).mul
          continuous_snd).measurable).integral_prod_left'
    have hqF₀_meas : Measurable (leftCosetEval U F₀) :=
      (measurable_leftCosetEval_iff_of_isClosed hU hF₀_inv).mpr hF₀_sm.measurable
    have hqF₀_int : Integrable (leftCosetEval U F₀) (unipotentQuotientHaar U μU μG) := by
      refine ⟨hqF₀_meas.aestronglyMeasurable, ?_⟩
      refine lt_of_le_of_lt (lintegral_mono fun q ↦ ?_) (by
        rw [← lintegral_unipotentQuotientHaar U μU hU μG hf₀_meas.eNorm]
        exact hf₀_int.2)
      obtain ⟨g, rfl⟩ := Quotient.mk_surjective q
      rw [leftCosetEval_mk hF₀_inv g,
        leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU (fun x ↦ ‖f₀ x‖ₑ)) g]
      exact eNorm_integral_le_lintegral_eNorm _
    refine ⟨hqF₀_int.congr hae_int_eq.symm, ?_⟩
    rw [integral_congr_ae hae, integral_congr_ae hae_int_eq]
    let η : G → ℝ≥0∞ := bruhatWeilCutoff U μU
    have hη_meas : Measurable η := measurable_bruhatWeilCutoff U μU
    have hη_lt (g : G) : η g < ⊤ := bruhatWeilCutoff_lt_top U μU hU g
    have h_one (h : G) :
        (∫⁻ u : U, η (((u⁻¹ : U) : G) * h) * ‖f₀ h‖ₑ ∂μU) = ‖f₀ h‖ₑ := by
      have hm_u : Measurable (fun u : U ↦ η (((u⁻¹ : U) : G) * h)) :=
        hη_meas.comp ((continuous_subtype_val.comp continuous_inv).mul
          continuous_const).measurable
      rw [lintegral_mul_const _ hm_u, lintegral_inv_eq_self (fun u : U ↦ η ((u : G) * h)),
        lintegral_bruhatWeilCutoff_eq_one U μU hU h, one_mul]
    rw [unipotentQuotientHaar, integral_map hπ_meas.aemeasurable hqF₀_int.1,
      integral_withDensity_eq_integral_toReal_smul hη_meas (Filter.Eventually.of_forall hη_lt)]
    have hmk_int : (∫ g : G, (η g).toReal •
        leftCosetEval U F₀ (Quotient.mk (QuotientGroup.rightRel U) g) ∂μG) =
        ∫ g : G, (η g).toReal • F₀ g ∂μG :=
      integral_congr_ae (Filter.Eventually.of_forall fun g ↦
        congrArg ((η g).toReal • ·) (leftCosetEval_mk hF₀_inv g))
    rw [hmk_int]
    let H_prod : G × U → ℂ := fun p ↦ (η p.1).toReal • f₀ ((p.2 : G) * p.1)
    have hH_meas : Measurable H_prod :=
      (hη_meas.ennreal_toReal.comp measurable_fst).smul
        (hf₀_meas.comp ((continuous_subtype_val.comp continuous_snd).mul
          continuous_fst).measurable)
    have hH_int : Integrable H_prod (μG.prod μU) := by
      refine ⟨hH_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod_symm _ hH_meas.eNorm.aemeasurable]
      have hnorm_eq (g : G) (u : U) :
          ‖H_prod (g, u)‖ₑ = η g * ‖f₀ ((u : G) * g)‖ₑ := by
        dsimp only [H_prod]
        rw [eNorm_smul, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (hη_lt g).ne]
      simp_rw [hnorm_eq]
      have hshift (u : U) :
          (∫⁻ g : G, η g * ‖f₀ ((u : G) * g)‖ₑ ∂μG) =
            ∫⁻ h : G, η (((u⁻¹ : U) : G) * h) * ‖f₀ h‖ₑ ∂μG := by
        conv_rhs => rw [← lintegral_mul_left_eq_self
          (fun h : G ↦ η (((u⁻¹ : U) : G) * h) * ‖f₀ h‖ₑ) (u : G)]
        refine lintegral_congr fun g ↦ ?_
        rw [Subgroup.coe_inv, inv_mul_cancel_left]
      simp_rw [hshift]
      have hp2 : Measurable (fun p : U × G ↦ η (((p.1⁻¹ : U) : G) * p.2) * ‖f₀ p.2‖ₑ) :=
        (hη_meas.comp ((continuous_subtype_val.comp (continuous_inv.comp continuous_fst)).mul
          continuous_snd).measurable).mul (hf₀_meas.eNorm.comp measurable_snd)
      rw [lintegral_lintegral_swap hp2.aemeasurable]
      simp_rw [h_one]
      exact hf₀_int.2
    have hsmul_in (g : G) : (η g).toReal • F₀ g = ∫ u : U, H_prod (g, u) ∂μU :=
      (integral_smul (η g).toReal (fun u : U ↦ f₀ ((u : G) * g))).symm
    simp_rw [hsmul_in]
    rw [integral_integral_swap hH_int]
    have hshift_b (u : U) :
        (∫ g : G, H_prod (g, u) ∂μG) =
          ∫ h : G, (η (((u⁻¹ : U) : G) * h)).toReal • f₀ h ∂μG := by
      conv_rhs => rw [← (measurePreserving_mul_left μG (u : G)).integral_comp
        (Homeomorph.mulLeft (u : G)).measurableEmbedding
        (fun h : G ↦ (η (((u⁻¹ : U) : G) * h)).toReal • f₀ h)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
      dsimp only [H_prod, Function.comp_apply]
      rw [Subgroup.coe_inv, inv_mul_cancel_left]
    simp_rw [hshift_b]
    let H_rev : U × G → ℂ := fun p ↦ (η (((p.1⁻¹ : U) : G) * p.2)).toReal • f₀ p.2
    have hH_rev_meas : Measurable H_rev :=
      (hη_meas.ennreal_toReal.comp ((continuous_subtype_val.comp
        (continuous_inv.comp continuous_fst)).mul continuous_snd).measurable).smul
        (hf₀_meas.comp measurable_snd)
    have hH_rev_int : Integrable H_rev (μU.prod μG) := by
      refine ⟨hH_rev_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod_symm _ hH_rev_meas.eNorm.aemeasurable]
      have hnorm_rev (u : U) (h : G) :
          ‖H_rev (u, h)‖ₑ = η (((u⁻¹ : U) : G) * h) * ‖f₀ h‖ₑ := by
        dsimp only [H_rev]
        rw [eNorm_smul, Real.eNorm_eq_ofReal ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (hη_lt _).ne]
      simp_rw [hnorm_rev, h_one]
      exact hf₀_int.2
    rw [integral_integral_swap hH_rev_int]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun h ↦ ?_)).symm
    have hpull_smul : (∫ u : U, H_rev (u, h) ∂μU) =
        (∫ u : U, (η (((u⁻¹ : U) : G) * h)).toReal ∂μU) • f₀ h :=
      integral_smul_const _ (f₀ h)
    rw [hpull_smul]
    have hm_uh : AEMeasurable (fun u : U ↦ η ((u : G) * h)) μU :=
      (hη_meas.comp (continuous_subtype_val.mul continuous_const).measurable).aemeasurable
    have hlt_uh : ∀ᵐ u : U ∂μU, η ((u : G) * h) < ⊤ :=
      Filter.Eventually.of_forall fun u ↦ hη_lt ((u : G) * h)
    have hint_one : (∫ u : U, (η (((u⁻¹ : U) : G) * h)).toReal ∂μU) = 1 := by
      rw [(Measure.measurePreserving_inv μU).integral_comp (Homeomorph.inv U).measurableEmbedding
        (fun u : U ↦ (η ((u : G) * h)).toReal),
        integral_toReal hm_uh hlt_uh,
        lintegral_bruhatWeilCutoff_eq_one U μU hU h, ENNReal.toReal_one]
    rw [hint_one, one_smul]

/-- **Weil–Mackey Quotient Haar Uniqueness**: for any unimodular `μG` and closed unimodular
$U \le G$, every $\sigma$-finite, open-positive, right-$G$-invariant Borel measure `ν` on
`RightCosetQuotient U` is a strictly positive real scalar multiple of
`unipotentQuotientHaar U μU μG`. -/
theorem exists_pos_smul_eq_unipotentQuotientHaar (hU : IsClosed (U : Set G))
    (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    [MeasurableSpace (RightCosetQuotient U)] [BorelSpace (RightCosetQuotient U)]
    (ν : Measure (RightCosetQuotient U)) [SigmaFinite ν] [Measure.IsOpenPosMeasure ν]
    (hν_inv : IsRightInvariantCosetMeasure U ν) :
    ∃ c : ℝ≥0, 0 < (c : ℝ) ∧ ν = c • unipotentQuotientHaar U μU μG := by
  have hinv_G : μG.IsInvInvariant := isInvInvariant_of_mulRightInvariant μG
  let π := Quotient.mk (QuotientGroup.rightRel U)
  have hπ_meas : Measurable π := measurable_rightCosetMk_borel U
  let L_fn (f : G → ℝ≥0∞) : RightCosetQuotient U → ℝ≥0∞ :=
    leftCosetEval U (fun g ↦ ∫⁻ u : U, f ((u : G) * g) ∂μU)
  have hL_meas {f : G → ℝ≥0∞} (hf : Measurable f) : Measurable (L_fn f) :=
    (measurable_leftCosetEval_iff_of_isClosed hU
      (isLeftSubgroupInvariant_lintegral_fiber U μU f)).mpr
      ((hf.comp ((continuous_subtype_val.comp continuous_fst).mul
        continuous_snd).measurable).lintegral_prod_left')
  let lamG : Measure G := Measure.ofMeasurable
    (fun B _ ↦ ∫⁻ q : RightCosetQuotient U,
      L_fn (B.indicator (fun _ ↦ (1 : ℝ≥0∞))) q ∂ν)
    (by
      dsimp only [L_fn]
      simp_rw [Set.indicator_empty, lintegral_zero]
      have h0 : leftCosetEval U (fun _ : G ↦ (0 : ℝ≥0∞)) = fun _ ↦ 0 :=
        funext fun q ↦ Quotient.inductionOn q fun g ↦
          leftCosetEval_mk (fun _ _ _ ↦ rfl) g
      rw [h0, lintegral_zero])
    (fun B hB hdisj ↦ by
      have hind_sum (x : G) :
          (⋃ n : ℕ, B n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x =
            ∑' n : ℕ, (B n).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
        by_cases hx : x ∈ ⋃ n : ℕ, B n
        · obtain ⟨n₀, hn₀⟩ := Set.mem_iUnion.mp hx
          rw [Set.indicator_of_mem hx, tsum_eq_add_tsum_ite n₀,
            Set.indicator_of_mem hn₀, tsum_eq_zero_iff.mpr, add_zero]
          intro m
          split_ifs with hmn
          · rfl
          · exact Set.indicator_of_notMem (fun hm ↦ Set.disjoint_left.mp
              (hdisj (Ne.symm hmn)) hn₀ hm) _
        · rw [Set.indicator_of_notMem hx]
          exact (tsum_eq_zero_iff.mpr fun n ↦
            Set.indicator_of_notMem (fun hm ↦ hx (Set.mem_iUnion.mpr ⟨n, hm⟩)) _).symm
      have hL_sum (q : RightCosetQuotient U) :
          L_fn ((⋃ n : ℕ, B n).indicator (fun _ ↦ (1 : ℝ≥0∞))) q =
            ∑' n : ℕ, L_fn ((B n).indicator (fun _ ↦ (1 : ℝ≥0∞))) q := by
        obtain ⟨g, rfl⟩ := Quotient.mk_surjective q
        dsimp only [L_fn]
        rw [leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU
          ((⋃ n : ℕ, B n).indicator (fun _ ↦ (1 : ℝ≥0∞)))) g]
        simp_rw [leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU
          ((B _).indicator (fun _ ↦ (1 : ℝ≥0∞)))) g, hind_sum]
        exact lintegral_tsum fun n ↦
          ((measurable_const.indicator (hB n)).comp
            (continuous_subtype_val.mul continuous_const).measurable).aemeasurable
      simp_rw [hL_sum]
      exact lintegral_tsum fun n ↦ (hL_meas (measurable_const.indicator (hB n))).aemeasurable)
  have hlamG_apply {B : Set G} (hB : MeasurableSet B) :
      lamG B = ∫⁻ q : RightCosetQuotient U,
        L_fn (B.indicator (fun _ ↦ (1 : ℝ≥0∞))) q ∂ν :=
    Measure.ofMeasurable_apply B hB
  have hlamG_lintegral {f : G → ℝ≥0∞} (hf : Measurable f) :
      (∫⁻ g : G, f g ∂lamG) = ∫⁻ q : RightCosetQuotient U, L_fn f q ∂ν := by
    refine Measurable.ennreal_induction
      (motive := fun f ↦ (∫⁻ g : G, f g ∂lamG) = ∫⁻ q : RightCosetQuotient U, L_fn f q ∂ν)
      ?_ ?_ ?_ hf
    · intro c B hB
      have hind_eq : B.indicator (fun _ : G ↦ c) =
          fun x ↦ c * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
        ext x
        by_cases hx : x ∈ B
        · simp [hx]
        · simp [hx]
      rw [hind_eq, lintegral_const_mul _ (measurable_const.indicator hB),
        lintegral_indicator hB, setLIntegral_one, hlamG_apply hB,
        ← lintegral_const_mul _ (hL_meas (measurable_const.indicator hB))]
      refine lintegral_congr fun q ↦ ?_
      obtain ⟨g, rfl⟩ := Quotient.mk_surjective q
      dsimp only [L_fn]
      rw [leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU
          (B.indicator (fun _ ↦ (1 : ℝ≥0∞)))) g,
        leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU
          (fun x ↦ c * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) x)) g]
      exact (lintegral_const_mul c ((measurable_const.indicator hB).comp
        (continuous_subtype_val.mul continuous_const).measurable)).symm
    · intro f₁ f₂ _ hf₁_m _ ih₁ ih₂
      have hadd_eq : f₁ + f₂ = fun x ↦ f₁ x + f₂ x := rfl
      rw [hadd_eq, lintegral_add_left hf₁_m, ih₁, ih₂, ← lintegral_add_left (hL_meas hf₁_m)]
      refine lintegral_congr fun q ↦ ?_
      obtain ⟨g, rfl⟩ := Quotient.mk_surjective q
      dsimp only [L_fn]
      rw [leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU f₁) g,
        leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU f₂) g,
        leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU (fun x ↦ f₁ x + f₂ x)) g]
      exact (lintegral_add_left
        (hf₁_m.comp (continuous_subtype_val.mul continuous_const).measurable)
        (fun u : U ↦ f₂ ((u : G) * g))).symm
    · intro fn hfn_m hmono ih
      rw [lintegral_iSup hfn_m hmono]
      have hmono_L : Monotone (fun n ↦ L_fn (fn n)) := fun i j hij q ↦ by
        obtain ⟨g, rfl⟩ := Quotient.mk_surjective q
        dsimp only [L_fn]
        rw [leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU (fn i)) g,
          leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU (fn j)) g]
        exact lintegral_mono fun u ↦ hmono hij ((u : G) * g)
      have hiSup_L (q : RightCosetQuotient U) :
          L_fn (fun x ↦ ⨆ n, fn n x) q = ⨆ n, L_fn (fn n) q := by
        obtain ⟨g, rfl⟩ := Quotient.mk_surjective q
        dsimp only [L_fn]
        rw [leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU
          (fun x ↦ ⨆ n, fn n x)) g]
        simp_rw [leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU (fn _)) g]
        exact lintegral_iSup
          (fun n ↦ (hfn_m n).comp (continuous_subtype_val.mul continuous_const).measurable)
          (fun i j hij u ↦ hmono hij ((u : G) * g))
      simp_rw [ih, hiSup_L]
      exact (lintegral_iSup (fun n ↦ hL_meas (hfn_m n)) hmono_L).symm
  have hlamG_rinv : lamG.IsMulRightInvariant := ⟨fun g₀ ↦ Measure.ext fun B hB ↦ by
    have hmul_m : Measurable (fun x : G ↦ x * g₀) :=
      (continuous_id.mul continuous_const).measurable
    have hrm_meas : Measurable (rightMulCoset U g₀) := measurable_rightMulCoset_borel U g₀
    rw [Measure.map_apply hmul_m hB, hlamG_apply (hB.preimage hmul_m), hlamG_apply hB]
    have hpull := lintegral_map (f := L_fn (B.indicator (fun _ ↦ (1 : ℝ≥0∞))))
      (hL_meas (measurable_const.indicator hB)) hrm_meas (μ := ν)
    rw [hν_inv g₀] at hpull
    rw [hpull]
    refine lintegral_congr fun q ↦ ?_
    obtain ⟨g, rfl⟩ := Quotient.mk_surjective q
    dsimp only [L_fn]
    rw [rightMulCoset_mk,
      leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU
        (((fun x : G ↦ x * g₀) ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)))) g,
      leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU
        (B.indicator (fun _ ↦ (1 : ℝ≥0∞)))) (g * g₀)]
    refine lintegral_congr fun u ↦ ?_
    by_cases hm : ((u : G) * g) * g₀ ∈ B
    · have hm' : (u : G) * (g * g₀) ∈ B := by rwa [← mul_assoc]
      rw [Set.indicator_of_mem (show (u : G) * g ∈ (fun x : G ↦ x * g₀) ⁻¹' B from hm),
        Set.indicator_of_mem hm']
    · have hm' : (u : G) * (g * g₀) ∉ B := by rwa [← mul_assoc]
      rw [Set.indicator_of_notMem (show (u : G) * g ∉ (fun x : G ↦ x * g₀) ⁻¹' B from hm),
        Set.indicator_of_notMem hm']⟩
  obtain ⟨M, hM_lt, hM⟩ := measure_preimage_bwOpen_le hU μU
  let O : Set G := interior (bwCompactNhds G)
  have h1O : (1 : G) ∈ O := mem_interior_iff_mem_nhds.mpr (mem_nhds_bwCompactNhds G)
  have hlamG_sf : SigmaFinite lamG := by
    let B_set : ℕ → Set G := fun k ↦
      π ⁻¹' spanningSets ν (Nat.unpair k).1 ∩
        (· * (TopologicalSpace.denseSeq G (Nat.unpair k).2)⁻¹) ⁻¹' O
    refine ⟨⟨{
      set := B_set
      set_mem := fun _ ↦ trivial
      finite := fun k ↦ by
        have hBm : MeasurableSet (B_set k) :=
          ((measurableSet_spanningSets ν _).preimage hπ_meas).inter
            (isOpen_interior.measurableSet.preimage (continuous_id.mul continuous_const).measurable)
        rw [hlamG_apply hBm]
        have hle_fn (q : RightCosetQuotient U) :
            L_fn ((B_set k).indicator (fun _ ↦ (1 : ℝ≥0∞))) q ≤
              (spanningSets ν (Nat.unpair k).1).indicator (fun _ ↦ M) q := by
          obtain ⟨g, rfl⟩ := Quotient.mk_surjective q
          dsimp only [L_fn]
          rw [leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU
            ((B_set k).indicator (fun _ ↦ (1 : ℝ≥0∞)))) g]
          by_cases hq : π g ∈ spanningSets ν (Nat.unpair k).1
          · rw [Set.indicator_of_mem hq]
            let Su : Set U :=
              {u : U | (u : G) * (g * (TopologicalSpace.denseSeq G (Nat.unpair k).2)⁻¹) ∈ O}
            have hO_m : MeasurableSet Su :=
              isOpen_interior.measurableSet.preimage
                (continuous_subtype_val.mul continuous_const).measurable
            refine (lintegral_mono fun u ↦ ?_).trans
              (((lintegral_indicator hO_m _).trans (setLIntegral_one Su)).trans_le (hM _))
            by_cases hu : ((u : G) * g) ∈ B_set k
            · have hu' : u ∈ Su := by
                change (u : G) * (g * (TopologicalSpace.denseSeq G (Nat.unpair k).2)⁻¹) ∈ O
                rw [← mul_assoc]
                exact hu.2
              rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
            · rw [Set.indicator_of_notMem hu]
              exact bot_le
          · rw [Set.indicator_of_notMem hq]
            have h0_u (u : U) :
                (B_set k).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((u : G) * g) = 0 := by
              refine Set.indicator_of_notMem (fun hm ↦ hq ?_) _
              have hm_p : Quotient.mk (QuotientGroup.rightRel U) ((u : G) * g) ∈
                spanningSets ν (Nat.unpair k).1 := hm.1
              rwa [rightCosetMk_mul_left_eq U g u] at hm_p
            simp_rw [h0_u, lintegral_zero, le_rfl]
        refine lt_of_le_of_lt (lintegral_mono hle_fn) ?_
        rw [lintegral_indicator (measurableSet_spanningSets ν _), setLIntegral_const]
        exact ENNReal.mul_lt_top hM_lt (measure_spanningSets_lt_top ν _)
      spanning := Set.eq_univ_of_forall fun g ↦ by
        obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp (iUnion_spanningSets ν ▸ Set.mem_univ (π g))
        have hopen_y : IsOpen {y : G | g * y⁻¹ ∈ O} :=
          isOpen_interior.preimage (continuous_const.mul continuous_inv)
        have hg_mem : g ∈ {y : G | g * y⁻¹ ∈ O} := by
          change g * g⁻¹ ∈ O
          rwa [mul_inv_cancel]
        obtain ⟨n₂, hn₂⟩ :=
          (TopologicalSpace.denseRange_denseSeq G).exists_mem_open hopen_y ⟨g, hg_mem⟩
        refine Set.mem_iUnion.mpr ⟨Nat.pair n₁ n₂, ?_⟩
        dsimp only [B_set]
        rw [Nat.unpair_pair]
        exact ⟨hn₁, hn₂⟩ }⟩⟩
  let η : G → ℝ≥0∞ := bruhatWeilCutoff U μU
  have hη_meas : Measurable η := measurable_bruhatWeilCutoff U μU
  have hrecover : (lamG.withDensity η).map π = ν := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply hπ_meas hS, withDensity_apply _ (hπ_meas hS),
      ← lintegral_indicator (hπ_meas hS)]
    have hlhs : (∫⁻ g : G, (π ⁻¹' S).indicator η g ∂lamG) =
        ∫⁻ g : G, (fun x ↦ η x * (π ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) g ∂lamG := by
      refine lintegral_congr fun g ↦ ?_
      by_cases hg : g ∈ π ⁻¹' S
      · simp [hg]
      · simp [hg]
    have hrhs : ν S = ∫⁻ q : RightCosetQuotient U,
        S.indicator (fun _ ↦ (1 : ℝ≥0∞)) q ∂ν := by
      rw [lintegral_indicator hS, setLIntegral_one]
    rw [hlhs, hrhs,
      hlamG_lintegral (f := fun x ↦ η x * (π ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
        (hη_meas.mul (measurable_const.indicator (hπ_meas hS)))]
    refine lintegral_congr fun q ↦ ?_
    obtain ⟨g, rfl⟩ := Quotient.mk_surjective q
    dsimp only [L_fn]
    rw [leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU
      (fun x ↦ η x * (π ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) x)) g]
    have hcongr (u : U) :
        η ((u : G) * g) * (π ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) ((u : G) * g) =
          η ((u : G) * g) * S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (π g) := by
      change η ((u : G) * g) * S.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (Quotient.mk (QuotientGroup.rightRel U) ((u : G) * g)) = _
      rw [rightCosetMk_mul_left_eq U g u]
    have hm_u : Measurable (fun u : U ↦ η ((u : G) * g)) :=
      hη_meas.comp (continuous_subtype_val.mul continuous_const).measurable
    simp_rw [hcongr]
    rw [lintegral_mul_const _ hm_u, lintegral_bruhatWeilCutoff_eq_one U μU hU g, one_mul]
  obtain ⟨K₀⟩ := PositiveCompacts.nonempty' (α := G)
  have huniq_haar := Measure.haarMeasure_unique lamG.inv K₀
  have huniq_μG := Measure.haarMeasure_unique μG K₀
  have hμG_pos : 0 < μG K₀ :=
    lt_of_lt_of_le (isOpen_interior.measure_pos μG K₀.interior_nonempty)
      (measure_mono interior_subset)
  have hμG_lt : μG K₀ < ⊤ := K₀.isCompact.measure_lt_top
  let c_raw : ℝ≥0∞ := lamG.inv K₀ / μG K₀
  have hlamG_eq : lamG = c_raw • μG := by
    have hinv_eq : lamG.inv = c_raw • μG := by
      rw [huniq_haar, huniq_μG, smul_smul]
      dsimp only [c_raw]
      rw [ENNReal.div_mul_cancel hμG_pos.ne' hμG_lt.ne]
    calc lamG = lamG.inv.inv := (Measure.inv_inv lamG).symm
      _ = (c_raw • μG).inv := congrArg Measure.inv hinv_eq
      _ = c_raw • μG.inv := Measure.map_smul c_raw continuous_inv.measurable.aemeasurable
      _ = c_raw • μG := by rw [Measure.inv_eq_self]
  have hν_eq : ν = c_raw • unipotentQuotientHaar U μU μG := by
    rw [← hrecover, hlamG_eq, withDensity_smul_measure,
      Measure.map_smul c_raw hπ_meas.aemeasurable]
    rfl
  have hν_univ_pos : 0 < ν Set.univ :=
    isOpen_univ.measure_pos ν ⟨π 1, Set.mem_univ _⟩
  obtain ⟨n₀, hn₀_pos⟩ : ∃ n₀ : ℕ, ν (spanningSets ν n₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ν Set.univ = 0 := by
      rw [← iUnion_spanningSets ν]
      exact measure_iUnion_null_iff.mpr hall
    exact hν_univ_pos.ne' h0
  let S₀ : Set (RightCosetQuotient U) := spanningSets ν n₀
  have hS₀_pos : ν S₀ ≠ 0 := hn₀_pos
  have hS₀_lt : ν S₀ < ⊤ := measure_spanningSets_lt_top ν n₀
  have hc_ne0 : c_raw ≠ 0 := fun h0 ↦ hS₀_pos (by
    rw [hν_eq, h0, zero_smul, FunLike.coe_zero, Pi.zero_apply])
  have hc_lt : c_raw < ⊤ := by
    by_contra htop
    rw [not_lt_top_iff] at htop
    have hq_ne0 : unipotentQuotientHaar U μU μG S₀ ≠ 0 := fun hq0 ↦ hS₀_pos (by
      rw [hν_eq, smul_apply, smul_eq_mul, hq0, mul_zero])
    rw [hν_eq, smul_apply, smul_eq_mul, htop, ENNReal.top_mul hq_ne0] at hS₀_lt
    exact lt_irrefl ⊤ hS₀_lt
  let c : ℝ≥0 := c_raw.toNNReal
  have hc_coe : (c : ℝ≥0∞) = c_raw := ENNReal.coe_toNNReal hc_lt.ne
  refine ⟨c, ?_, ?_⟩
  · exact_mod_cast ENNReal.toNNReal_pos hc_ne0 hc_lt.ne
  · rw [ENNReal.smul_def, hc_coe]
    exact hν_eq

/-- **Double-Coset Cell Volume Formula**: for any measurable subgroup $K \le G$ and $d \in G$ such
that `π '' ((d * ·) '' K)` is measurable in `RightCosetQuotient U`,
$\mu_G(K) = \mu_U(\{u \in U \mid d^{-1} u d \in K\}) \cdot
\mu_{U \backslash G}(\pi(d K))$. -/
theorem unipotentQuotientHaar_image_mul_compact (hU : IsClosed (U : Set G))
    (μG : Measure G) [μG.IsHaarMeasure]
    [MeasurableSpace (RightCosetQuotient U)] [BorelSpace (RightCosetQuotient U)]
    (K : Subgroup G) (hK_meas : MeasurableSet (K : Set G)) (d : G)
    (hcell_meas : MeasurableSet
      (Quotient.mk (QuotientGroup.rightRel U) '' ((d * ·) '' (K : Set G)))) :
    μG (K : Set G) =
      μU {u : U | d⁻¹ * (u : G) * d ∈ K} *
        unipotentQuotientHaar U μU μG
          (Quotient.mk (QuotientGroup.rightRel U) '' ((d * ·) '' (K : Set G))) := by
  let π := Quotient.mk (QuotientGroup.rightRel U)
  let dK : Set G := (d * ·) '' (K : Set G)
  have hdK_eq : dK = (d⁻¹ * ·) ⁻¹' (K : Set G) := by
    ext x
    simp only [dK, Set.mem_image, Set.mem_preimage, SetLike.mem_coe]
    exact ⟨fun ⟨k, hk, hxk⟩ ↦ by
        rw [← hxk, inv_mul_cancel_left]
        exact hk,
      fun hx ↦ ⟨d⁻¹ * x, hx, mul_inv_cancel_left d x⟩⟩
  have hdK_meas : MeasurableSet dK :=
    hdK_eq ▸ hK_meas.preimage (continuous_const.mul continuous_id).measurable
  have hlhs : μG (K : Set G) =
      ∫⁻ g : G, dK.indicator (fun _ ↦ (1 : ℝ≥0∞)) g ∂μG := by
    rw [lintegral_indicator hdK_meas, setLIntegral_one, hdK_eq,
      measure_preimage_mul μG d⁻¹ (K : Set G)]
  rw [hlhs, lintegral_unipotentQuotientHaar U μU hU μG (measurable_const.indicator hdK_meas)]
  let C_cell : Set (RightCosetQuotient U) := π '' dK
  have hcongr (q : RightCosetQuotient U) :
      leftCosetEval U (fun g ↦
          ∫⁻ u : U, dK.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((u : G) * g) ∂μU) q =
        C_cell.indicator (fun _ ↦ μU {u : U | d⁻¹ * (u : G) * d ∈ K}) q := by
    by_cases hq : q ∈ C_cell
    · rw [Set.indicator_of_mem hq]
      obtain ⟨x, ⟨k₀, hk₀, rfl⟩, rfl⟩ := hq
      rw [leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU
        (dK.indicator (fun _ ↦ (1 : ℝ≥0∞)))) (d * k₀)]
      have hiff_u (u : U) : (u : G) * (d * k₀) ∈ dK ↔ d⁻¹ * (u : G) * d ∈ K := by
        rw [hdK_eq]
        change d⁻¹ * ((u : G) * (d * k₀)) ∈ K ↔ d⁻¹ * (u : G) * d ∈ K
        have hassoc : d⁻¹ * ((u : G) * (d * k₀)) = (d⁻¹ * (u : G) * d) * k₀ := by group
        rw [hassoc]
        exact K.mul_mem_cancel_right hk₀
      let UK : Set U := {u : U | d⁻¹ * (u : G) * d ∈ K}
      have hind_u (u : U) :
          dK.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((u : G) * (d * k₀)) =
            UK.indicator (fun _ ↦ (1 : ℝ≥0∞)) u := by
        by_cases hu : u ∈ UK
        · have hu' : (u : G) * (d * k₀) ∈ dK := (hiff_u u).mpr hu
          rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu]
        · have hu' : (u : G) * (d * k₀) ∉ dK := mt (hiff_u u).mp hu
          rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]
      have hms_u : MeasurableSet UK :=
        hK_meas.preimage ((continuous_const.mul continuous_subtype_val).mul
          continuous_const).measurable
      simp_rw [hind_u]
      rw [lintegral_indicator hms_u, setLIntegral_one]
    · rw [Set.indicator_of_notMem hq]
      obtain ⟨g, rfl⟩ := Quotient.mk_surjective q
      rw [leftCosetEval_mk (isLeftSubgroupInvariant_lintegral_fiber U μU
        (dK.indicator (fun _ ↦ (1 : ℝ≥0∞)))) g]
      have h0_u (u : U) : dK.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((u : G) * g) = 0 := by
        refine Set.indicator_of_notMem (fun hm ↦ hq ⟨(u : G) * g, hm, ?_⟩) _
        exact rightCosetMk_mul_left_eq U g u
      simp_rw [h0_u, lintegral_zero]
  rw [lintegral_congr hcongr, lintegral_indicator hcell_meas, setLIntegral_const]

end CutoffProperties

end BruhatWeilQuotientHaar

end AutomorphicForm.RankinSelberg.AdelicRankinSelberg.GlobalUnfolding

end PaperLib
