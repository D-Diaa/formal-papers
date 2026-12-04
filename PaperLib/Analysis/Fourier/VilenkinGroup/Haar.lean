module

public import PaperLib.Analysis.Fourier.VilenkinGroup.Group
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# Haar Measure, Filtration Volumes, and Shift Scaling on Vilenkin Groups

This module constructs the canonical additive Haar measure `PaperLib.VilenkinGroup.haarMeasure p`
on the locally compact zero-dimensional Vilenkin group `PaperLib.VilenkinGroup p` (for `1 < p`),
normalized so that `PaperLib.VilenkinGroup.compactSubgroup p` has measure `1`.

## Main declarations

* `PaperLib.VilenkinGroup.compactHaarMeasure`: normalized Haar probability measure on
  `PaperLib.VilenkinGroup.compactSubgroup p`.
* `PaperLib.VilenkinGroup.haarMeasure`: canonical Haar measure on `PaperLib.VilenkinGroup p`,
  satisfying `IsAddLeftInvariant`, `IsAddRightInvariant`, `IsNegInvariant`, `IsOpenPosMeasure`,
  `IsFiniteMeasureOnCompacts`, `SigmaFinite`, and `Measure.IsAddHaarMeasure`.
* `PaperLib.VilenkinGroup.haarMeasure_compactSubgroup`: `haarMeasure p (compactSubgroup p) = 1`.
* `PaperLib.VilenkinGroup.haarMeasure_openSubgroup`:
  `haarMeasure p (openSubgroup p l) = (p : ℝ≥0∞) ^ (-l)` for every `l : ℤ`.
* `PaperLib.VilenkinGroup.haarMeasure_vadd_openSubgroup`: coset measure `(p : ℝ≥0∞) ^ (-l)`.
* `PaperLib.VilenkinGroup.map_shiftAut_haarMeasure`,
  `PaperLib.VilenkinGroup.map_shiftZPow_haarMeasure`: exact Jacobian scaling under the bilateral
  shift `shiftAut p` and its powers `shiftZPow p n`.
* `PaperLib.VilenkinGroup.integral_eq_tsum_discreteSubgroup`: decomposition of Haar integrals over
  cosets of `compactSubgroup p`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace PaperLib.VilenkinGroup

section CompactMeasure

variable (p : ℕ)

private noncomputable def uniformZModMeasure : Measure (ZMod p) :=
  ((p : ℝ≥0∞)⁻¹) • Measure.count

private lemma isProbabilityMeasure_uniformZMod [NeZero p] :
    IsProbabilityMeasure (uniformZModMeasure p) := by
  refine ⟨?_⟩
  rw [uniformZModMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card, ZMod.card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne p)) (ENNReal.natCast_ne_top p)

private lemma uniformZModMeasure_singleton (a : ZMod p) :
    uniformZModMeasure p {a} = (p : ℝ≥0∞)⁻¹ := by
  rw [uniformZModMeasure, smul_apply, smul_eq_mul, Measure.count_singleton a, mul_one]

private noncomputable def prodZModMeasure : Measure (ℕ → ZMod p) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformZModMeasure p

private lemma isProbabilityMeasure_prodZMod [NeZero p] :
    IsProbabilityMeasure (prodZModMeasure p) := by
  let _ := isProbabilityMeasure_uniformZMod p
  rw [prodZModMeasure]
  infer_instance

private lemma isAddLeftInvariant_prodZMod [NeZero p] :
    (prodZModMeasure p).IsAddLeftInvariant := by
  let _ := isProbabilityMeasure_uniformZMod p
  refine ⟨fun g ↦ ?_⟩
  rw [prodZModMeasure]
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ uniformZModMeasure p) fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_const_add g)
    (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k)]
  have hpre : (g + ·) ⁻¹' (s : Set ℕ).pi t = (s : Set ℕ).pi fun k ↦ (g k + ·) ⁻¹' t k := by
    ext x; simp
  rw [hpre, Measure.infinitePi_pi _ fun k _ ↦ (ht k).preimage (measurable_const_add (g k))]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [uniformZModMeasure, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, measure_preimage_add]

private lemma isNegInvariant_prodZMod [NeZero p] :
    (prodZModMeasure p).IsNegInvariant := by
  let _ := isProbabilityMeasure_uniformZMod p
  refine ⟨?_⟩
  rw [Measure.neg_def, prodZModMeasure]
  refine Measure.eq_infinitePi (fun _ : ℕ ↦ uniformZModMeasure p) fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_neg (MeasurableSet.pi s.countable_toSet fun k _ ↦ ht k)]
  have hpre : Neg.neg ⁻¹' (s : Set ℕ).pi t = (s : Set ℕ).pi fun k ↦ Neg.neg ⁻¹' t k := by
    ext x; simp
  rw [hpre, Measure.infinitePi_pi _ fun k _ ↦ (ht k).preimage measurable_neg]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [uniformZModMeasure, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  exact Measure.measure_preimage_neg _ (t k)

private noncomputable def compactHomeomorph :
    compactSubgroup p ≃ₜ (ℕ → ZMod p) where
  toEquiv := (compactSubgroupEquiv p).toEquiv
  continuous_toFun := continuous_pi fun n ↦
    (continuous_evalHom p ((n : ℤ) + 1)).comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_iff_continuousAt.mpr fun f ↦ ?_
    rw [ContinuousAt]
    refine ((nhds_hasBasis_openSubgroup p ((compactSubgroupEquiv p).symm f).1).tendsto_right_iff
      (f := fun x : ℕ → ZMod p ↦ ((compactSubgroupEquiv p).symm x).1)).mpr fun l _ ↦ ?_
    by_cases hl : l ≤ 0
    · refine Filter.Eventually.of_forall fun g ↦
        ⟨((compactSubgroupEquiv p).symm g).1 - ((compactSubgroupEquiv p).symm f).1,
          fun j hj ↦ ?_, by simp⟩
      simp only [sub_coord]
      have h1 : ((compactSubgroupEquiv p).symm g).1 ∈ compactSubgroup p :=
        ((compactSubgroupEquiv p).symm g).2
      have h2 : ((compactSubgroupEquiv p).symm f).1 ∈ compactSubgroup p :=
        ((compactSubgroupEquiv p).symm f).2
      rw [h1 j (hj.trans hl), h2 j (hj.trans hl), sub_self]
    · have hlpos : 0 < l := not_le.mp hl
      have hpi : {g : ℕ → ZMod p | ∀ n < l.toNat, g n = f n} ∈ 𝓝 f := by
        have ho : IsOpen {g : ℕ → ZMod p | ∀ n < l.toNat, g n = f n} := by
          have heq : {g : ℕ → ZMod p | ∀ n < l.toNat, g n = f n} =
              Set.pi (Finset.range l.toNat : Set ℕ) fun n ↦ {f n} := by
            ext g; simp
          rw [heq]
          exact isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _
        exact ho.mem_nhds fun _ _ ↦ rfl
      refine Filter.mem_of_superset hpi fun g hg ↦ ?_
      refine ⟨((compactSubgroupEquiv p).symm g).1 - ((compactSubgroupEquiv p).symm f).1,
        fun j hj ↦ ?_, by simp⟩
      simp only [sub_coord]
      by_cases hj0 : j ≤ 0
      · rw [((compactSubgroupEquiv p).symm g).2 j hj0, ((compactSubgroupEquiv p).symm f).2 j hj0,
          sub_self]
      · have hjpos : 0 < j := not_le.mp hj0
        have hlt : (j - 1).toNat < l.toNat := by omega
        have hj1 : (((j - 1).toNat : ℤ) + 1) = j := by
          have := Int.toNat_of_nonneg (show 0 ≤ j - 1 by omega); omega
        have hg' := hg (j - 1).toNat hlt
        have hcg : ((compactSubgroupEquiv p).symm g).1.coord j = g (j - 1).toNat := by
          have h := (compactSubgroupEquiv_apply p ((compactSubgroupEquiv p).symm g)
            (j - 1).toNat).symm
          rw [(compactSubgroupEquiv p).apply_symm_apply, hj1] at h
          exact h
        have hcf : ((compactSubgroupEquiv p).symm f).1.coord j = f (j - 1).toNat := by
          have h := (compactSubgroupEquiv_apply p ((compactSubgroupEquiv p).symm f)
            (j - 1).toNat).symm
          rw [(compactSubgroupEquiv p).apply_symm_apply, hj1] at h
          exact h
        rw [hcg, hcf, hg', sub_self]

/-- The canonical normalized Haar probability measure on `VilenkinGroup.compactSubgroup p`. -/
noncomputable def compactHaarMeasure : Measure (compactSubgroup p) :=
  Measure.map (compactHomeomorph p).symm (prodZModMeasure p)

private lemma compactHaarMeasure_eq :
    compactHaarMeasure p = Measure.map (compactHomeomorph p).symm (prodZModMeasure p) := rfl

end CompactMeasure

section GlobalHaar

variable (p : ℕ) [NeZero p]

private instance instBorelSpaceCompactSubgroup : BorelSpace (compactSubgroup p) :=
  Subtype.borelSpace _

private instance instBorelSpaceDiscreteSubgroup : BorelSpace (discreteSubgroup p) :=
  Subtype.borelSpace _

private instance instSecondCountableCompactSubgroup :
    SecondCountableTopology (compactSubgroup p) :=
  (compactHomeomorph p).secondCountableTopology

private instance instSecondCountableDiscreteSubgroup :
    SecondCountableTopology (discreteSubgroup p) :=
  TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun h : discreteSubgroup p ↦ ({h} : Set (discreteSubgroup p)))
    (fun _ ↦ isOpen_discrete _) (iUnion_of_singleton _)

private instance instIsTopologicalAddGroupCompactSubgroup :
    IsTopologicalAddGroup (compactSubgroup p) :=
  let coeHom : compactSubgroup p →+ VilenkinGroup p :=
    { toFun := (↑), map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  Topology.IsInducing.subtypeVal.isTopologicalAddGroup coeHom

/-- `compactHaarMeasure p` is a probability measure on `compactSubgroup p`. -/
instance instIsProbabilityMeasureCompactHaarMeasure :
    IsProbabilityMeasure (compactHaarMeasure p) := by
  let _ := isProbabilityMeasure_prodZMod p
  rw [compactHaarMeasure_eq]
  exact (Measure.isProbabilityMeasure_map_iff
    (compactHomeomorph p).symm.continuous.aemeasurable).mpr inferInstance

/-- `compactHaarMeasure p` is invariant under left addition on `compactSubgroup p`. -/
instance instIsAddLeftInvariantCompactHaarMeasure :
    (compactHaarMeasure p).IsAddLeftInvariant := by
  let _ := isProbabilityMeasure_prodZMod p
  let _ := isAddLeftInvariant_prodZMod p
  refine ⟨fun u ↦ ?_⟩
  rw [compactHaarMeasure_eq, Measure.map_map (continuous_const_add u).measurable
    (compactHomeomorph p).symm.continuous.measurable]
  have hcomp : ((u + ·) ∘ (compactHomeomorph p).symm) =
      (compactHomeomorph p).symm ∘ ((compactSubgroupEquiv p u + ·)) := by
    ext f : 1
    change u + (compactSubgroupEquiv p).symm f =
      (compactSubgroupEquiv p).symm (compactSubgroupEquiv p u + f)
    apply (compactSubgroupEquiv p).injective
    rw [map_add, (compactSubgroupEquiv p).apply_symm_apply,
      (compactSubgroupEquiv p).apply_symm_apply]
  rw [hcomp, ← Measure.map_map (compactHomeomorph p).symm.continuous.measurable
    (continuous_const_add _).measurable, Measure.IsAddLeftInvariant.map_add_left_eq_self]

/-- `compactHaarMeasure p` is invariant under negation on `compactSubgroup p`. -/
instance instIsNegInvariantCompactHaarMeasure :
    (compactHaarMeasure p).IsNegInvariant := by
  let _ := isProbabilityMeasure_prodZMod p
  let _ := isNegInvariant_prodZMod p
  refine ⟨?_⟩
  rw [Measure.neg_def, compactHaarMeasure_eq, Measure.map_map continuous_neg.measurable
    (compactHomeomorph p).symm.continuous.measurable]
  have hcomp : (Neg.neg ∘ (compactHomeomorph p).symm) =
      (compactHomeomorph p).symm ∘ Neg.neg := by
    ext f : 1
    change -(compactSubgroupEquiv p).symm f = (compactSubgroupEquiv p).symm (-f)
    apply (compactSubgroupEquiv p).injective
    rw [map_neg, (compactSubgroupEquiv p).apply_symm_apply,
      (compactSubgroupEquiv p).apply_symm_apply]
  rw [hcomp, ← Measure.map_map (compactHomeomorph p).symm.continuous.measurable
    continuous_neg.measurable, ← Measure.neg_def, Measure.IsNegInvariant.neg_eq_self]

/-- The canonical Haar measure on `VilenkinGroup p`, normalized so that `compactSubgroup p`
has measure `1`. -/
noncomputable def haarMeasure : Measure (VilenkinGroup p) :=
  Measure.map (internalSplitContinuousAddEquiv p).symm
    ((Measure.count : Measure (discreteSubgroup p)).prod (compactHaarMeasure p))

omit [NeZero p] in
private lemma haarMeasure_eq :
    haarMeasure p = Measure.map (internalSplitContinuousAddEquiv p).symm
      ((Measure.count : Measure (discreteSubgroup p)).prod (compactHaarMeasure p)) := rfl

private lemma internalSplit_symm_measurable :
    Measurable ((internalSplitContinuousAddEquiv p).symm :
      discreteSubgroup p × compactSubgroup p → VilenkinGroup p) :=
  (internalSplitContinuousAddEquiv p).symm.continuous.measurable

private lemma prod_measure_isAddLeftInvariant :
    ((Measure.count : Measure (discreteSubgroup p)).prod
      (compactHaarMeasure p)).IsAddLeftInvariant := by
  refine ⟨fun ⟨h₀, u₀⟩ ↦ ?_⟩
  have hmap : (((h₀, u₀) + ·) :
      discreteSubgroup p × compactSubgroup p → discreteSubgroup p × compactSubgroup p) =
      Prod.map (h₀ + ·) (u₀ + ·) := by
    ext ⟨h, u⟩ <;> rfl
  rw [hmap, ← Measure.map_prod_map _ _ (continuous_const_add h₀).measurable
    (continuous_const_add u₀).measurable,
    Measure.IsAddLeftInvariant.map_add_left_eq_self h₀,
    Measure.IsAddLeftInvariant.map_add_left_eq_self u₀]

private lemma prod_measure_isNegInvariant :
    ((Measure.count : Measure (discreteSubgroup p)).prod
      (compactHaarMeasure p)).IsNegInvariant := by
  refine ⟨?_⟩
  rw [Measure.neg_def]
  have hmap : (Neg.neg :
      discreteSubgroup p × compactSubgroup p → discreteSubgroup p × compactSubgroup p) =
      Prod.map Neg.neg Neg.neg := by
    ext ⟨h, u⟩ <;> rfl
  rw [hmap, ← Measure.map_prod_map _ _ continuous_neg.measurable continuous_neg.measurable]
  have h1 : Measure.map Neg.neg (Measure.count : Measure (discreteSubgroup p)) =
      Measure.count := by
    rw [← Measure.neg_def]
    exact Measure.IsNegInvariant.neg_eq_self
  have h2 : Measure.map Neg.neg (compactHaarMeasure p) = compactHaarMeasure p := by
    rw [← Measure.neg_def]
    exact Measure.IsNegInvariant.neg_eq_self
  rw [h1, h2]

instance instSFiniteHaarMeasure : SFinite (haarMeasure p) := by
  rw [haarMeasure_eq]
  infer_instance

instance instSigmaFiniteHaarMeasure : SigmaFinite (haarMeasure p) := by
  let _ : SigmaFinite (Measure.count : Measure (discreteSubgroup p)) := inferInstance
  have _ : SigmaFinite ((Measure.count : Measure (discreteSubgroup p)).prod
      (compactHaarMeasure p)) := inferInstance
  let e : (discreteSubgroup p × compactSubgroup p) ≃ᵐ VilenkinGroup p :=
    (internalSplitContinuousAddEquiv p).symm.toHomeomorph.toMeasurableEquiv
  rw [haarMeasure_eq]
  exact e.sigmaFinite_map

instance instIsAddLeftInvariantHaarMeasure : (haarMeasure p).IsAddLeftInvariant := by
  let _ := prod_measure_isAddLeftInvariant p
  refine ⟨fun g ↦ ?_⟩
  rw [haarMeasure_eq, Measure.map_map (measurable_const_add g) (internalSplit_symm_measurable p)]
  have hcomp : ((g + ·) ∘ (internalSplitContinuousAddEquiv p).symm) =
      (internalSplitContinuousAddEquiv p).symm ∘
        (internalSplitContinuousAddEquiv p g + ·) := by
    ext q : 1
    simp [map_add]
  have hadd_meas : Measurable (fun q : discreteSubgroup p × compactSubgroup p ↦
      internalSplitContinuousAddEquiv p g + q) :=
    (continuous_const.add continuous_id).measurable
  rw [hcomp, ← Measure.map_map (internalSplit_symm_measurable p) hadd_meas,
    Measure.IsAddLeftInvariant.map_add_left_eq_self]

instance instIsAddRightInvariantHaarMeasure : (haarMeasure p).IsAddRightInvariant := by
  refine ⟨fun g ↦ ?_⟩
  have hcomm : ((· + g) : VilenkinGroup p → VilenkinGroup p) = (g + ·) := by
    ext x : 1
    exact add_comm x g
  rw [hcomm]
  exact Measure.IsAddLeftInvariant.map_add_left_eq_self g

instance instIsNegInvariantHaarMeasure : (haarMeasure p).IsNegInvariant := by
  let _ := prod_measure_isNegInvariant p
  refine ⟨?_⟩
  rw [Measure.neg_def, haarMeasure_eq, Measure.map_map measurable_neg
    (internalSplit_symm_measurable p)]
  have hcomp : (Neg.neg ∘ (internalSplitContinuousAddEquiv p).symm) =
      (internalSplitContinuousAddEquiv p).symm ∘ Neg.neg := by
    ext q : 1
    simp [map_neg]
  have hneg_meas : Measurable (Neg.neg :
      discreteSubgroup p × compactSubgroup p → discreteSubgroup p × compactSubgroup p) :=
    continuous_neg.measurable
  rw [hcomp, ← Measure.map_map (internalSplit_symm_measurable p) hneg_meas,
    ← Measure.neg_def, Measure.IsNegInvariant.neg_eq_self]

omit [NeZero p] in
private lemma prod_preimage_compactSubgroup :
    (internalSplitContinuousAddEquiv p).symm ⁻¹'
      (compactSubgroup p : Set (VilenkinGroup p)) =
      ({0} : Set (discreteSubgroup p)) ×ˢ (Set.univ : Set (compactSubgroup p)) := by
  ext ⟨h, u⟩
  simp only [mem_preimage, SetLike.mem_coe, internalSplitContinuousAddEquiv_symm_apply,
    mem_prod, mem_singleton_iff, mem_univ, and_true]
  constructor
  · intro hmem
    ext j
    by_cases hj : j ≤ 0
    · have hu := u.2 j hj
      have hsum := hmem j hj
      simp only [add_coord] at hsum
      rw [hu, add_zero] at hsum
      exact hsum
    · exact h.2 j (not_le.mp hj)
  · rintro rfl
    simp

/-- The canonical Haar measure of `compactSubgroup p` equals `1`. -/
@[simp]
theorem haarMeasure_compactSubgroup :
    haarMeasure p (compactSubgroup p : Set (VilenkinGroup p)) = 1 := by
  rw [haarMeasure_eq, Measure.map_apply (internalSplit_symm_measurable p)
    (compactSubgroup p).isOpen.measurableSet, prod_preimage_compactSubgroup,
    Measure.prod_prod, Measure.count_singleton, measure_univ, one_mul]

/-- The Haar measure of any compact set in `VilenkinGroup p` is finite. -/
instance instIsFiniteMeasureOnCompactsHaarMeasure :
    IsFiniteMeasureOnCompacts (haarMeasure p) where
  lt_top_of_isCompact K hK := by
    have hcov :
        K ⊆ ⋃ h : discreteSubgroup p, h.1 +ᵥ (compactSubgroup p : Set (VilenkinGroup p)) :=
      fun x _ ↦ by rw [iUnion_vadd_compactSubgroup p]; exact trivial
    have hopen : ∀ h : discreteSubgroup p,
        IsOpen (h.1 +ᵥ (compactSubgroup p : Set (VilenkinGroup p))) :=
      fun h ↦ (compactSubgroup p).isOpen.vadd h.1
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ hopen hcov
    have hle : haarMeasure p K ≤
        ∑ h ∈ t, haarMeasure p (h.1 +ᵥ (compactSubgroup p : Set (VilenkinGroup p))) :=
      (measure_mono ht).trans (measure_biUnion_finset_le _ _)
    refine lt_of_le_of_lt hle ?_
    have hsum :
        ∑ h ∈ t, haarMeasure p (h.1 +ᵥ (compactSubgroup p : Set (VilenkinGroup p))) =
          t.card := by
      simp [measure_vadd, haarMeasure_compactSubgroup]
    rw [hsum]
    exact ENNReal.natCast_lt_top t.card

private lemma isOpenPosMeasure_compactHaar : (compactHaarMeasure p).IsOpenPosMeasure := by
  let _ := isProbabilityMeasure_uniformZMod p
  let _ := isProbabilityMeasure_prodZMod p
  refine ⟨fun U hU hUne ↦ ?_⟩
  obtain ⟨u, huU⟩ := hUne
  rw [compactHaarMeasure_eq, Measure.map_apply (compactHomeomorph p).symm.continuous.measurable
    hU.measurableSet]
  have himg_open : IsOpen ((compactHomeomorph p).symm ⁻¹' U) :=
    hU.preimage (compactHomeomorph p).symm.continuous
  have hmem : compactHomeomorph p u ∈ (compactHomeomorph p).symm ⁻¹' U := by
    change (compactHomeomorph p).symm (compactHomeomorph p u) ∈ U
    simpa using huU
  rw [isOpen_pi_iff] at himg_open
  obtain ⟨I, t, ht, hIU⟩ := himg_open (compactHomeomorph p u) hmem
  have hpos : 0 < prodZModMeasure p (Set.pi (I : Set ℕ) t) := by
    rw [prodZModMeasure, Measure.infinitePi_pi _ fun _ _ ↦
      DiscreteMeasurableSpace.forall_measurableSet _, CanonicallyOrderedAdd.prod_pos]
    intro k hk
    have hsub : {compactHomeomorph p u k} ⊆ t k := Set.singleton_subset_iff.mpr (ht k hk).2
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [uniformZModMeasure_singleton]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top p)
  exact (hpos.trans_le (measure_mono hIU)).ne'

instance instIsOpenPosMeasureHaarMeasure : (haarMeasure p).IsOpenPosMeasure := by
  let _ := isOpenPosMeasure_compactHaar p
  refine ⟨fun U hU hUne ↦ ?_⟩
  obtain ⟨x, hxU⟩ := hUne
  obtain ⟨l, -, hl⟩ := (nhds_hasBasis_openSubgroup p x).mem_iff.mp (hU.mem_nhds hxU)
  let N := max l 0
  have hsub : x +ᵥ (openSubgroup p N : Set (VilenkinGroup p)) ⊆ U := by
    refine Subset.trans ?_ hl
    exact Set.vadd_set_mono (openSubgroup_antitone p (le_max_left l 0))
  have hpos : 0 < haarMeasure p (openSubgroup p N : Set (VilenkinGroup p)) := by
    have heq : (internalSplitContinuousAddEquiv p).symm ⁻¹'
        (openSubgroup p N : Set (VilenkinGroup p)) =
        ({0} : Set (discreteSubgroup p)) ×ˢ
          {u : compactSubgroup p | ∀ k < N.toNat, compactHomeomorph p u k = 0} := by
      ext ⟨h, u⟩
      simp only [mem_preimage, SetLike.mem_coe, internalSplitContinuousAddEquiv_symm_apply,
        mem_openSubgroup_iff, mem_prod, mem_singleton_iff, mem_ofPred_eq]
      constructor
      · intro hmem
        have hh : h = 0 := by
          ext j
          by_cases hj : j ≤ 0
          · have hjN : j ≤ N := hj.trans (le_max_right l 0)
            have h0 := hmem j hjN
            simp only [add_coord] at h0
            rw [u.2 j hj, add_zero] at h0
            exact h0
          · exact h.2 j (not_le.mp hj)
        refine ⟨hh, fun k hk ↦ ?_⟩
        have hkN : (k : ℤ) + 1 ≤ N := by omega
        have h0 := hmem ((k : ℤ) + 1) hkN
        simp only [add_coord] at h0
        rw [h.2 _ (by omega), zero_add] at h0
        exact h0
      · rintro ⟨rfl, hu⟩ j hj
        simp only [ZeroMemClass.coe_zero, zero_add]
        by_cases hj0 : j ≤ 0
        · exact u.2 j hj0
        · have hjpos : 0 < j := not_le.mp hj0
          have hlt : (j - 1).toNat < N.toNat := by omega
          have h1 : (((j - 1).toNat : ℤ) + 1) = j := by
            have := Int.toNat_of_nonneg (show 0 ≤ j - 1 by omega); omega
          have hu' := hu (j - 1).toNat hlt
          change (compactSubgroupEquiv p u) (j - 1).toNat = 0 at hu'
          rw [compactSubgroupEquiv_apply, h1] at hu'
          exact hu'
    rw [haarMeasure_eq, Measure.map_apply (internalSplit_symm_measurable p)
      (openSubgroup p N).isOpen.measurableSet, heq, Measure.prod_prod, Measure.count_singleton,
      one_mul]
    have ho : IsOpen {u : compactSubgroup p | ∀ k < N.toNat, compactHomeomorph p u k = 0} := by
      have hpre : {u : compactSubgroup p | ∀ k < N.toNat, compactHomeomorph p u k = 0} =
          compactHomeomorph p ⁻¹'
            (Set.pi (Finset.range N.toNat : Set ℕ) fun _ ↦ {(0 : ZMod p)}) := by
        ext u; simp
      rw [hpre]
      exact (isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _).preimage
        (compactHomeomorph p).continuous
    have hne : Set.Nonempty
        {u : compactSubgroup p | ∀ k < N.toNat, compactHomeomorph p u k = 0} :=
      ⟨0, fun k _ ↦ by change (compactSubgroupEquiv p 0) k = 0; simp⟩
    exact ho.measure_pos (compactHaarMeasure p) hne
  have hpos_vadd : 0 < haarMeasure p (x +ᵥ (openSubgroup p N : Set (VilenkinGroup p))) := by
    simpa [measure_vadd] using hpos
  exact (hpos_vadd.trans_le (measure_mono hsub)).ne'

instance instIsAddHaarMeasureHaarMeasure : (haarMeasure p).IsAddHaarMeasure where

end GlobalHaar

section FiltrationAndShift

variable (p : ℕ) [Fact (1 < p)]

private lemma neZero_of_fact : NeZero p :=
  ⟨Nat.ne_of_gt (lt_trans Nat.zero_lt_one Fact.out)⟩

attribute [local instance] neZero_of_fact

omit [Fact (1 < p)] in
private lemma preimage_compact_nonneg (m : ℕ) :
    (compactHomeomorph p).symm ⁻¹'
      {u : compactSubgroup p | u.1 ∈ openSubgroup p (m : ℤ)} =
      ((Finset.range m : Finset ℕ) : Set ℕ).pi fun _ ↦ {(0 : ZMod p)} := by
  ext f
  simp only [mem_preimage, mem_ofPred_eq, mem_openSubgroup_iff, Set.mem_pi, Finset.mem_coe,
    Finset.mem_range, mem_singleton_iff]
  constructor
  · intro h k hk
    have hk1 : (k : ℤ) + 1 ≤ (m : ℤ) := by omega
    have h0 := h ((k : ℤ) + 1) hk1
    change ((compactSubgroupEquiv p).symm f).1.coord ((k : ℤ) + 1) = 0 at h0
    rwa [← compactSubgroupEquiv_apply, (compactSubgroupEquiv p).apply_symm_apply] at h0
  · intro h j hj
    by_cases hj0 : j ≤ 0
    · exact ((compactSubgroupEquiv p).symm f).2 j hj0
    · have hjpos : 0 < j := not_le.mp hj0
      have h1 : (((j - 1).toNat : ℤ) + 1) = j := by
        have := Int.toNat_of_nonneg (show 0 ≤ j - 1 by omega); omega
      have hlt : (j - 1).toNat < m := by omega
      have hf := h (j - 1).toNat hlt
      change ((compactSubgroupEquiv p).symm f).1.coord j = 0
      rw [← h1, ← compactSubgroupEquiv_apply, (compactSubgroupEquiv p).apply_symm_apply]
      exact hf

private lemma haarMeasure_openSubgroup_nonneg (m : ℕ) :
    haarMeasure p (openSubgroup p (m : ℤ) : Set (VilenkinGroup p)) = (p : ℝ≥0∞)⁻¹ ^ m := by
  let _ := isProbabilityMeasure_uniformZMod p
  have heq : (internalSplitContinuousAddEquiv p).symm ⁻¹'
      (openSubgroup p (m : ℤ) : Set (VilenkinGroup p)) =
      ({0} : Set (discreteSubgroup p)) ×ˢ
        {u : compactSubgroup p | u.1 ∈ openSubgroup p (m : ℤ)} := by
    ext ⟨h, u⟩
    simp only [mem_preimage, SetLike.mem_coe, internalSplitContinuousAddEquiv_symm_apply,
      mem_openSubgroup_iff, mem_prod, mem_singleton_iff, mem_ofPred_eq]
    constructor
    · intro hmem
      have hh : h = 0 := by
        ext j
        by_cases hj : j ≤ 0
        · have h0 := hmem j (hj.trans (Nat.cast_nonneg m))
          simp only [add_coord] at h0
          rw [u.2 j hj, add_zero] at h0
          exact h0
        · exact h.2 j (not_le.mp hj)
      refine ⟨hh, fun j hj ↦ ?_⟩
      have h0 := hmem j hj
      simp only [hh, ZeroMemClass.coe_zero, zero_add] at h0
      exact h0
    · rintro ⟨rfl, hu⟩ j hj
      simpa using hu j hj
  rw [haarMeasure_eq, Measure.map_apply (internalSplit_symm_measurable p)
    (openSubgroup p (m : ℤ)).isOpen.measurableSet, heq, Measure.prod_prod, Measure.count_singleton,
    one_mul]
  have hmeas : MeasurableSet {u : compactSubgroup p | u.1 ∈ openSubgroup p (m : ℤ)} :=
    (openSubgroup p (m : ℤ)).isOpen.measurableSet.preimage continuous_subtype_val.measurable
  rw [compactHaarMeasure_eq, Measure.map_apply (compactHomeomorph p).symm.continuous.measurable
    hmeas, preimage_compact_nonneg p m, prodZModMeasure,
    Measure.infinitePi_pi _ fun _ _ ↦ measurableSet_singleton 0]
  simp [uniformZModMeasure_singleton]

private noncomputable def negSubgroupCosetEquiv (m : ℕ) :
    (Fin m → ZMod p) ≃ {h : discreteSubgroup p | h.1 ∈ openSubgroup p (-(m : ℤ))} where
  toFun v :=
    ⟨⟨{ coord := fun j ↦
          if h0 : j ≤ 0 then
            if hlt : (-j).toNat < m then v ⟨(-j).toNat, hlt⟩ else 0
          else 0
        eventually_zero := ⟨-(m : ℤ), fun j hj ↦ by
          have hj0 : j ≤ 0 := by omega
          have hnot : ¬ (-j).toNat < m := by omega
          simp [hj0, hnot]⟩ }, fun j hj ↦ by simp [not_le.mpr hj]⟩,
      fun j hj ↦ by
        have hj0 : j ≤ 0 := by omega
        have hnot : ¬ (-j).toNat < m := by omega
        simp [hj0, hnot]⟩
  invFun h k := h.1.1.coord (-(k.1 : ℤ))
  left_inv v := by
    ext k
    have hk0 : -(k.1 : ℤ) ≤ 0 := by omega
    simp [hk0, k.2]
  right_inv h := by
    ext j
    by_cases hj0 : j ≤ 0
    · by_cases hlt : (-j).toNat < m
      · have h1 : (-((-j).toNat : ℤ)) = j := by
          have := Int.toNat_of_nonneg (show 0 ≤ -j by omega); omega
        simp [hj0, hlt]
      · have hjle : j ≤ -(m : ℤ) := by omega
        have hzero := h.2 j hjle
        simp [hj0, hlt, hzero]
    · simp [hj0, h.1.2 j (not_le.mp hj0)]

omit [Fact (1 < p)] in
private lemma preimage_openSubgroup_neg (m : ℕ) :
    (internalSplitContinuousAddEquiv p).symm ⁻¹'
      (openSubgroup p (-(m : ℤ)) : Set (VilenkinGroup p)) =
      {h : discreteSubgroup p | h.1 ∈ openSubgroup p (-(m : ℤ))} ×ˢ
        (Set.univ : Set (compactSubgroup p)) := by
  ext ⟨h, u⟩
  simp only [mem_preimage, SetLike.mem_coe, internalSplitContinuousAddEquiv_symm_apply,
    mem_openSubgroup_iff, mem_prod, mem_ofPred_eq, mem_univ, and_true]
  constructor
  · intro hmem j hj
    have hj0 : j ≤ 0 := hj.trans (by omega)
    have h0 := hmem j hj
    simp only [add_coord] at h0
    rw [u.2 j hj0, add_zero] at h0
    exact h0
  · intro hh j hj
    have hj0 : j ≤ 0 := hj.trans (by omega)
    simp only [add_coord, hh j hj, u.2 j hj0, add_zero]

private lemma haarMeasure_openSubgroup_neg (m : ℕ) :
    haarMeasure p (openSubgroup p (-(m : ℤ)) : Set (VilenkinGroup p)) = (p : ℝ≥0∞) ^ m := by
  let f : (Fin m → ZMod p) → discreteSubgroup p := fun v ↦ (negSubgroupCosetEquiv p m v).1
  have hf_inj : Function.Injective f :=
    Subtype.val_injective.comp (negSubgroupCosetEquiv p m).injective
  have hset : {h : discreteSubgroup p | h.1 ∈ openSubgroup p (-(m : ℤ))} = Set.range f := by
    ext h
    simp only [mem_ofPred_eq, Set.mem_range]
    exact ⟨fun hh ↦ ⟨(negSubgroupCosetEquiv p m).symm ⟨h, hh⟩, by simp [f]⟩,
      fun ⟨v, hv⟩ ↦ hv ▸ (negSubgroupCosetEquiv p m v).2⟩
  rw [haarMeasure_eq, Measure.map_apply (internalSplit_symm_measurable p)
    (openSubgroup p (-(m : ℤ))).isOpen.measurableSet, preimage_openSubgroup_neg p m,
    Measure.prod_prod, hset, ← Set.image_univ,
    Measure.count_apply (DiscreteMeasurableSpace.forall_measurableSet _),
    hf_inj.encard_image, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, ZMod.card, ENat.toENNReal_coe, Nat.cast_pow, measure_univ,
    mul_one]

omit [Fact (1 < p)] in
private lemma ennreal_inv_pow_eq_zpow (m : ℕ) :
    (p : ℝ≥0∞)⁻¹ ^ m = (p : ℝ≥0∞) ^ (-(m : ℤ)) := by
  rw [ENNReal.zpow_neg, zpow_natCast, ENNReal.inv_pow]

omit [Fact (1 < p)] in
private lemma ennreal_toReal_zpow (m : ℤ) :
    ((p : ℝ≥0∞) ^ m).toReal = (p : ℝ) ^ m := by
  rcases le_or_gt 0 m with hm | hm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    simp [ENNReal.toReal_pow]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -m by omega)
    have hm' : m = -(k : ℤ) := by omega
    rw [hm', ← ennreal_inv_pow_eq_zpow p k, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, zpow_neg, zpow_natCast, inv_pow]

/-- Exact Haar measure of every filtration subgroup: `haarMeasure p (openSubgroup p l) = p ^ (-l)`
for all `l : ℤ`. -/
theorem haarMeasure_openSubgroup (l : ℤ) :
    haarMeasure p (openSubgroup p l : Set (VilenkinGroup p)) = (p : ℝ≥0∞) ^ (-l) := by
  rcases le_or_gt 0 l with hl | hl
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hl
    subst hm
    rw [haarMeasure_openSubgroup_nonneg p m, ennreal_inv_pow_eq_zpow]
  · have hpos : 0 ≤ -l := by omega
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hpos
    have hl' : l = -(m : ℤ) := by omega
    rw [hl', haarMeasure_openSubgroup_neg p m, neg_neg, zpow_natCast]

/-- Exact Haar measure of every coset `g +ᵥ openSubgroup p l`. -/
theorem haarMeasure_vadd_openSubgroup (g : VilenkinGroup p) (l : ℤ) :
    haarMeasure p (g +ᵥ (openSubgroup p l : Set (VilenkinGroup p))) = (p : ℝ≥0∞) ^ (-l) := by
  rw [measure_vadd, haarMeasure_openSubgroup]

/-- Pushforward of `haarMeasure p` under the bilateral shift automorphism `shiftAut p`:
`Measure.map (shiftAut p) (haarMeasure p) = (p : ℝ≥0∞)⁻¹ • haarMeasure p`. -/
theorem map_shiftAut_haarMeasure :
    Measure.map (shiftAut p) (haarMeasure p) = (p : ℝ≥0∞)⁻¹ • haarMeasure p := by
  have hs : Measurable (shiftAut p : VilenkinGroup p → VilenkinGroup p) :=
    (shiftAut p).continuous.measurable
  let μ' : Measure (VilenkinGroup p) :=
    (p : ℝ≥0∞) • Measure.map (shiftAut p) (haarMeasure p)
  have hadd : μ'.IsAddLeftInvariant := by
    refine ⟨fun g ↦ ?_⟩
    rw [Measure.map_smul _ (measurable_const_add g).aemeasurable]
    congr 1
    rw [Measure.map_map (measurable_const_add g) hs]
    have hcomp : ((g + ·) ∘ (shiftAut p : VilenkinGroup p → VilenkinGroup p)) =
        (shiftAut p : VilenkinGroup p → VilenkinGroup p) ∘ (((shiftAut p).symm g) + ·) := by
      ext x : 1; simp [map_add]
    rw [hcomp, ← Measure.map_map hs (measurable_const_add _),
      Measure.IsAddLeftInvariant.map_add_left_eq_self]
  have hfin : IsFiniteMeasureOnCompacts μ' := by
    refine ⟨fun K hK ↦ ?_⟩
    change (p : ℝ≥0∞) * (Measure.map (shiftAut p) (haarMeasure p)) K < ∞
    rw [Measure.map_apply hs hK.measurableSet]
    have hK' : IsCompact ((shiftAut p : VilenkinGroup p → VilenkinGroup p) ⁻¹' K) :=
      (shiftAut p).toHomeomorph.isCompact_preimage.mpr hK
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top p) hK'.measure_lt_top
  have hsmul : μ' = Measure.addHaarScalarFactor μ' (haarMeasure p) • haarMeasure p :=
    Measure.isAddLeftInvariant_eq_smul μ' (haarMeasure p)
  have hU0 : μ' (compactSubgroup p : Set (VilenkinGroup p)) = 1 := by
    change (p : ℝ≥0∞) * (Measure.map (shiftAut p) (haarMeasure p))
      (compactSubgroup p : Set (VilenkinGroup p)) = 1
    rw [Measure.map_apply hs (compactSubgroup p).isOpen.measurableSet]
    have hpre : (shiftAut p : VilenkinGroup p → VilenkinGroup p) ⁻¹'
        (compactSubgroup p : Set (VilenkinGroup p)) =
        (openSubgroup p 1 : Set (VilenkinGroup p)) := by
      ext x
      rw [mem_preimage, SetLike.mem_coe, SetLike.mem_coe, compactSubgroup_eq_openSubgroup]
      change shiftZPow p 1 x ∈ openSubgroup p 0 ↔ x ∈ openSubgroup p 1
      rw [shiftZPow_mem_openSubgroup_iff, zero_add]
    rw [hpre, haarMeasure_openSubgroup p 1, ENNReal.zpow_neg, zpow_one]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (NeZero.ne p)) (ENNReal.natCast_ne_top p)
  have hfac : Measure.addHaarScalarFactor μ' (haarMeasure p) = 1 := by
    have h := congrArg (fun m : Measure (VilenkinGroup p) ↦
      m (compactSubgroup p : Set (VilenkinGroup p))) hsmul
    rw [hU0, smul_apply, haarMeasure_compactSubgroup] at h
    simpa [ENNReal.smul_def] using h.symm
  have hμ' : μ' = haarMeasure p := by rw [hsmul, hfac, one_smul]
  have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hptop : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
  calc Measure.map (shiftAut p) (haarMeasure p)
      = ((p : ℝ≥0∞)⁻¹ * (p : ℝ≥0∞)) • Measure.map (shiftAut p) (haarMeasure p) := by
          rw [ENNReal.inv_mul_cancel hp0 hptop, one_smul]
    _ = (p : ℝ≥0∞)⁻¹ • μ' := by rw [← smul_smul]
    _ = (p : ℝ≥0∞)⁻¹ • haarMeasure p := by rw [hμ']

/-- Pushforward of `haarMeasure p` under `shiftZPow p n`:
`Measure.map (shiftZPow p n) (haarMeasure p) = (p : ℝ≥0∞) ^ (-n) • haarMeasure p`. -/
theorem map_shiftZPow_haarMeasure (n : ℤ) :
    Measure.map (shiftZPow p n) (haarMeasure p) = (p : ℝ≥0∞) ^ (-n) • haarMeasure p := by
  have hs : Measurable (shiftAut p : VilenkinGroup p → VilenkinGroup p) :=
    (shiftAut p).continuous.measurable
  have hs_inv : Measurable ((shiftAut p).symm : VilenkinGroup p → VilenkinGroup p) :=
    (shiftAut p).symm.continuous.measurable
  have hinv : Measure.map (shiftZPow p (-1)) (haarMeasure p) = (p : ℝ≥0∞) • haarMeasure p := by
    have heq : (shiftZPow p (-1) : VilenkinGroup p → VilenkinGroup p) =
        (shiftAut p).symm := by
      ext x j; rfl
    rw [heq]
    have h1 := congrArg (Measure.map ((shiftAut p).symm : VilenkinGroup p → VilenkinGroup p))
      (map_shiftAut_haarMeasure p)
    rw [Measure.map_map hs_inv hs, Measure.map_smul _ hs_inv.aemeasurable] at h1
    have hid : ((shiftAut p).symm ∘ (shiftAut p : VilenkinGroup p → VilenkinGroup p)) = id := by
      ext x : 1; simp
    rw [hid, Measure.map_id] at h1
    have h2 := congrArg ((p : ℝ≥0∞) • ·) h1
    have hp0 : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
    have hptop : (p : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top p
    rw [smul_smul, ENNReal.mul_inv_cancel hp0 hptop, one_smul] at h2
    exact h2.symm
  have hnat : ∀ k : ℕ, Measure.map (shiftZPow p k) (haarMeasure p) =
      (p : ℝ≥0∞)⁻¹ ^ k • haarMeasure p := by
    intro k
    induction k with
    | zero => simp [shiftZPow_zero]
    | succ k ih =>
      have hcomp : (shiftZPow p (k + 1 : ℕ) : VilenkinGroup p → VilenkinGroup p) =
          (shiftAut p) ∘ (shiftZPow p k) := by
        ext x : 1
        rw [Nat.cast_add, Nat.cast_one, add_comm (k : ℤ) 1, shiftZPow_add]
        rfl
      rw [hcomp, ← Measure.map_map hs (continuous_shiftZPow p k).measurable, ih,
        Measure.map_smul _ hs.aemeasurable, map_shiftAut_haarMeasure, smul_smul,
        mul_comm ((p : ℝ≥0∞)⁻¹ ^ k) _, ← pow_succ']
  have hneg : ∀ k : ℕ, Measure.map (shiftZPow p (-(k : ℤ))) (haarMeasure p) =
      (p : ℝ≥0∞) ^ k • haarMeasure p := by
    intro k
    induction k with
    | zero => simp [shiftZPow_zero]
    | succ k ih =>
      have hcomp : (shiftZPow p (-((k + 1 : ℕ) : ℤ)) : VilenkinGroup p → VilenkinGroup p) =
          (shiftZPow p (-1)) ∘ (shiftZPow p (-(k : ℤ))) := by
        ext x : 1
        rw [show (-((k + 1 : ℕ) : ℤ)) = -1 + -(k : ℤ) by omega, shiftZPow_add]
        rfl
      rw [hcomp, ← Measure.map_map (continuous_shiftZPow p (-1)).measurable
        (continuous_shiftZPow p (-(k : ℤ))).measurable, ih,
        Measure.map_smul _ (continuous_shiftZPow p (-1)).measurable.aemeasurable, hinv, smul_smul,
        ← pow_succ]
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hn
    subst hk
    rw [hnat k, ennreal_inv_pow_eq_zpow]
  · have hpos : 0 ≤ -n := by omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hpos
    have hn' : n = -(k : ℤ) := by omega
    rw [hn', hneg k, neg_neg, zpow_natCast]

/-- Integral scaling formula under `shiftAut p`:
`∫ x, f (shiftAut p x) ∂(haarMeasure p) = (p : ℝ)⁻¹ • ∫ x, f x ∂(haarMeasure p)`. -/
theorem integral_comp_shiftAut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : VilenkinGroup p → E) :
    ∫ x, f (shiftAut p x) ∂(haarMeasure p) = (p : ℝ)⁻¹ • ∫ x, f x ∂(haarMeasure p) := by
  have heq : (∫ x, f (shiftAut p x) ∂(haarMeasure p)) =
      ∫ y, f y ∂(Measure.map (shiftAut p) (haarMeasure p)) :=
    (MeasureTheory.integral_map_equiv (shiftAut p).toHomeomorph.toMeasurableEquiv f).symm
  rw [heq, map_shiftAut_haarMeasure, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- Integral scaling formula under `shiftZPow p n`:
`∫ x, f (shiftZPow p n x) ∂(haarMeasure p) = (p : ℝ) ^ (-n) • ∫ x, f x ∂(haarMeasure p)`. -/
theorem integral_comp_shiftZPow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℤ) (f : VilenkinGroup p → E) :
    ∫ x, f (shiftZPow p n x) ∂(haarMeasure p) =
      (p : ℝ) ^ (-n) • ∫ x, f x ∂(haarMeasure p) := by
  have heq : (∫ x, f (shiftZPow p n x) ∂(haarMeasure p)) =
      ∫ y, f y ∂(Measure.map (shiftZPow p n) (haarMeasure p)) :=
    (MeasureTheory.integral_map_equiv
      (shiftZPowContinuousAddEquiv p n).toHomeomorph.toMeasurableEquiv f).symm
  rw [heq, map_shiftZPow_haarMeasure, integral_smul_measure, ennreal_toReal_zpow]

/-- Integral decomposition over cosets of `compactSubgroup p`. -/
theorem integral_eq_tsum_discreteSubgroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : VilenkinGroup p → E} (hf : Integrable f (haarMeasure p)) :
    ∫ x, f x ∂(haarMeasure p) =
      ∑' h : discreteSubgroup p,
        ∫ u : compactSubgroup p, f (h.1 + u.1) ∂(compactHaarMeasure p) := by
  have h1 : ∫ x, f x ∂(haarMeasure p) =
      ∫ q : discreteSubgroup p × compactSubgroup p, f (q.1.1 + q.2.1)
        ∂((Measure.count : Measure (discreteSubgroup p)).prod (compactHaarMeasure p)) := by
    rw [haarMeasure_eq, integral_map (internalSplit_symm_measurable p).aemeasurable
      hf.aestronglyMeasurable]
    rfl
  have hmp : MeasurePreserving (internalSplitContinuousAddEquiv p).symm
      ((Measure.count : Measure (discreteSubgroup p)).prod (compactHaarMeasure p))
      (haarMeasure p) :=
    ⟨internalSplit_symm_measurable p, (haarMeasure_eq p).symm⟩
  have hf_prod : Integrable (fun q : discreteSubgroup p × compactSubgroup p ↦ f (q.1.1 + q.2.1))
      ((Measure.count : Measure (discreteSubgroup p)).prod (compactHaarMeasure p)) :=
    (hmp.integrable_comp_emb
      (internalSplitContinuousAddEquiv p).symm.toHomeomorph.measurableEmbedding).mpr hf
  rw [h1, integral_prod _ hf_prod, MeasureTheory.integral_countable hf_prod.integral_prod_left]
  refine tsum_congr fun h ↦ ?_
  simp [measureReal_def]

end FiltrationAndShift

end PaperLib.VilenkinGroup
