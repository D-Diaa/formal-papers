module

public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions
public import PaperLib.Dynamics.Ergodic.JewettKriegerFdn.UniformBlockRefinementCore1
public import PaperLib.Dynamics.Ergodic.TopologicalModel
public import PaperLib.Dynamics.SymbolicDynamics.CantorMetric

import PaperLib.Dynamics.Ergodic.RokhlinAlpern.InducedMap
import PaperLib.MeasureTheory.Constructions.StandardBorelProbability
import PaperLib.MeasureTheory.Measure.Atomless

/-!
# Strictly Ergodic Cantor Subshift Models from Uniform Separating Sequences and Periodic Systems

This module builds strictly ergodic Cantor subshift models in `ℤ → ℕ → Bool` for invertible ergodic
measure-preserving transformations on standard Borel probability spaces, covering both the
uniformly separating coding regime and the non-aperiodic (periodic/atomic) regime under standard
Lean axioms.

## Main definitions

* `cantorShiftEquivProd`: currying/uncurrying homeomorphism `(ℤ → ℕ → Bool) ≃ₜ (ℤ × ℕ → Bool)`.
* `cantorShiftExhaustion`: standard finite exhaustion of `ℤ × ℕ`.
* `cantorShiftMetricSpace`: explicit generalized Cantor ultrametric `MetricSpace (ℤ → ℕ → Bool)`
  (not a global instance) whose induced topology is definitionally `Pi.topologicalSpace`.
* `cantorShiftHomeomorph`, `cantorSubshiftHomeomorph`: the two-sided left shift homeomorphism on
  `ℤ → ℕ → Bool` and its restriction to any two-sided shift-invariant subset `K`.
* `cantorItinerary`, `prefixPartition`, `projPrefix`: Cantor itinerary coding map, finite-prefix
  partitions, and continuous finite-prefix shift projections.

## Main results

* `eq_measure_of_prefixCylinder_eq`: two shift-invariant Borel probability measures on
  `ℤ → ℕ → Bool` agreeing on all `0`-anchored finite-prefix cylinders are equal.
* `isStrictlyErgodicModel_of_uniform_separating_sequence`: a uniform separating sequence of binary
  measurable observables produces a strictly ergodic Cantor subshift model supported on
  `(μ.map (cantorItinerary e Q)).support`.
* `exists_strictlyErgodic_cantorSubshift_of_not_isAperiodic`: every non-aperiodic ergodic invertible
  probability system on a standard Borel space admits a finite periodic strictly ergodic Cantor
  subshift model.

## References

* E. Glasner, *Ergodic Theory via Joinings*, Mathematical Surveys and Monographs, vol. 101,
  American Mathematical Society, Providence, RI, 2003. DOI: `10.1090/surv/101`.
* W. Krieger, *On unique ergodicity*, in Proceedings of the Sixth Berkeley Symposium on
  Mathematical Statistics and Probability, Vol. II: Probability Theory, University of California
  Press, 1972, pp. 327–346. DOI: `10.1525/9780520423671-022`.
* K. Petersen, *Ergodic Theory*, Cambridge Studies in Advanced Mathematics, vol. 2, Cambridge
  University Press, 1983. DOI: `10.1017/CBO9780511608728`.
* B. Weiss, *Strictly ergodic models for dynamical systems*, Bulletin of the American Mathematical
  Society (N.S.) 13 (1985), no. 2, 143–146. DOI: `10.1090/S0273-0979-1985-15399-6`.
-/

public section

namespace PaperLib.Dynamics.Ergodic.JewettKriegerFdn.CantorSubshiftModel

open Filter Function Set
open scoped Topology ENNReal
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.RokhlinTowerUniformPartitions
  (wordFreq wordCylinder itineraryWord)
open PaperLib.Dynamics.Ergodic.JewettKriegerFdn.UniformBlockRefinement
  (shiftMap shiftMapInv shiftWord shiftCylinder shiftWordFreq itinerary
   HasUniformWordFreq isClopen_shiftCylinder measurableSet_shiftCylinder
   eq_measure_of_shiftCylinder_zero_eq measureReal_shiftCylinder_of_hasUniformWordFreq
   shiftWordFreq_itinerary measurable_zpow_toEquiv shiftMap_iterate)

/-! ### 1. Cantor Shift Space, Ultrametric, and Subshift Homeomorphisms -/

section CantorShiftSpace

/-- The canonical uncurrying homeomorphism `(ℤ → ℕ → Bool) ≃ₜ (ℤ × ℕ → Bool)`. -/
@[expose] def cantorShiftEquivProd : (ℤ → ℕ → Bool) ≃ₜ (ℤ × ℕ → Bool) where
  toFun ω p := ω p.1 p.2
  invFun f t k := f (t, k)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)
  continuous_invFun := continuous_pi fun t => continuous_pi fun k => continuous_apply (t, k)

/-- The standard product exhaustion of `ℤ × ℕ`, mapping `n` to `intStandard n ×ˢ natStandard n`. -/
@[expose] def cantorShiftExhaustion : SymbolicDynamics.FullShift.Exhaustion (ℤ × ℕ) where
  sets n := SymbolicDynamics.FullShift.Exhaustion.intStandard n ×ˢ
    SymbolicDynamics.FullShift.Exhaustion.natStandard n
  empty_zero := by simp
  mono := fun _ _ h => Finset.product_subset_product
    (SymbolicDynamics.FullShift.Exhaustion.intStandard.mono h)
    (SymbolicDynamics.FullShift.Exhaustion.natStandard.mono h)
  mem_exists p := ⟨max (p.1.natAbs + 1) (p.2 + 1), Finset.mem_product.mpr
    ⟨SymbolicDynamics.FullShift.Exhaustion.intStandard.mono (le_max_left _ _)
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      SymbolicDynamics.FullShift.Exhaustion.natStandard.mono (le_max_right _ _)
        (Finset.mem_range.mpr (Nat.lt_succ_self p.2))⟩⟩

/-- Explicit Cantor ultrametric `MetricSpace` structure on `ℤ → ℕ → Bool`, pulled back from
`cantorShiftExhaustion.cantorMetricSpace Bool` via `cantorShiftEquivProd`. Its induced topology
equals `Pi.topologicalSpace` definitionally (`rfl`). Not registered as a global instance. -/
@[expose, instance_reducible]
noncomputable def cantorShiftMetricSpace : MetricSpace (ℤ → ℕ → Bool) :=
  let mProd : MetricSpace (ℤ × ℕ → Bool) := cantorShiftExhaustion.cantorMetricSpace Bool
  let pm : PseudoMetricSpace (ℤ → ℕ → Bool) :=
    (mProd.toPseudoMetricSpace.induced cantorShiftEquivProd).replaceTopology
      cantorShiftEquivProd.isInducing.eq_induced
  { toPseudoMetricSpace := pm
    eq_of_dist_eq_zero := fun h => cantorShiftEquivProd.injective (mProd.eq_of_dist_eq_zero h) }

/-- The topology induced by `cantorShiftMetricSpace` is definitionally `Pi.topologicalSpace`. -/
theorem cantorShiftMetricSpace_toTopologicalSpace :
    cantorShiftMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace (ℤ → ℕ → Bool)) := rfl

/-- The two-sided left shift homeomorphism on `ℤ → ℕ → Bool`. -/
@[expose] def cantorShiftHomeomorph : (ℤ → ℕ → Bool) ≃ₜ (ℤ → ℕ → Bool) where
  toFun ω t := ω (t + 1)
  invFun ω t := ω (t - 1)
  left_inv ω := by funext t k; simp
  right_inv ω := by funext t k; simp
  continuous_toFun := continuous_pi fun t => continuous_apply (t + 1)
  continuous_invFun := continuous_pi fun t => continuous_apply (t - 1)

/-- Evaluation of `cantorShiftHomeomorph`. -/
@[simp] lemma cantorShiftHomeomorph_apply (ω : ℤ → ℕ → Bool) (t : ℤ) :
    cantorShiftHomeomorph ω t = ω (t + 1) := rfl

/-- Evaluation of `cantorShiftHomeomorph.symm`. -/
@[simp] lemma cantorShiftHomeomorph_symm_apply (ω : ℤ → ℕ → Bool) (t : ℤ) :
    cantorShiftHomeomorph.symm ω t = ω (t - 1) := rfl

/-- Restriction of `cantorShiftHomeomorph` to a two-sided shift-invariant subset `K`. -/
@[expose] def cantorSubshiftHomeomorph (K : Set (ℤ → ℕ → Bool))
    (hfwd : MapsTo cantorShiftHomeomorph K K)
    (hbwd : MapsTo cantorShiftHomeomorph.symm K K) : K ≃ₜ K where
  toFun x := ⟨cantorShiftHomeomorph x.1, hfwd x.2⟩
  invFun x := ⟨cantorShiftHomeomorph.symm x.1, hbwd x.2⟩
  left_inv x := Subtype.ext (cantorShiftHomeomorph.left_inv x.1)
  right_inv x := Subtype.ext (cantorShiftHomeomorph.right_inv x.1)
  continuous_toFun := (cantorShiftHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (cantorShiftHomeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- Coercion evaluation of `cantorSubshiftHomeomorph`. -/
@[simp] lemma cantorSubshiftHomeomorph_coe (K : Set (ℤ → ℕ → Bool))
    (hfwd : MapsTo cantorShiftHomeomorph K K)
    (hbwd : MapsTo cantorShiftHomeomorph.symm K K) (x : K) :
    (cantorSubshiftHomeomorph K hfwd hbwd x : ℤ → ℕ → Bool) = cantorShiftHomeomorph x.1 := rfl

/-- Coercion evaluation of `(cantorSubshiftHomeomorph K hfwd hbwd).symm`. -/
@[simp] lemma cantorSubshiftHomeomorph_symm_coe (K : Set (ℤ → ℕ → Bool))
    (hfwd : MapsTo cantorShiftHomeomorph K K)
    (hbwd : MapsTo cantorShiftHomeomorph.symm K K) (x : K) :
    ((cantorSubshiftHomeomorph K hfwd hbwd).symm x : ℤ → ℕ → Bool) =
      cantorShiftHomeomorph.symm x.1 := rfl

end CantorShiftSpace

/-! ### 2. Cantor Itinerary and Finite-Prefix Projections -/

section CantorItinerary

variable {X : Type*} [MeasurableSpace X]

/-- The two-sided Cantor itinerary of `x : X` under an invertible measurable transformation `e`
and a sequence of binary observables `Q : ℕ → X → Bool`. -/
@[expose] def cantorItinerary (e : X ≃ᵐ X) (Q : ℕ → X → Bool) (x : X) : ℤ → ℕ → Bool :=
  fun t k => Q k ((e.toEquiv ^ t) x)

/-- Measurability of `cantorItinerary e Q` whenever every observable `Q k` is measurable. -/
lemma measurable_cantorItinerary (e : X ≃ᵐ X) {Q : ℕ → X → Bool}
    (hQ : ∀ k, Measurable (Q k)) : Measurable (cantorItinerary e Q) :=
  measurable_pi_iff.mpr fun t =>
    measurable_pi_iff.mpr fun k => (hQ k).comp (measurable_zpow_toEquiv e t)

/-- Forward equivariance of `cantorItinerary`: applying `e` corresponds to `cantorShiftHomeomorph`.
-/
lemma cantorItinerary_equivariant (e : X ≃ᵐ X) (Q : ℕ → X → Bool) (x : X) :
    cantorItinerary e Q (e x) = cantorShiftHomeomorph (cantorItinerary e Q x) := by
  funext t k; simp only [cantorItinerary, cantorShiftHomeomorph_apply]
  rw [show (e.toEquiv ^ (t + 1)) x = (e.toEquiv ^ t) (e x) by
    rw [zpow_add_one, Equiv.Perm.mul_apply]; rfl]

/-- Backward equivariance of `cantorItinerary`: applying `e.symm` corresponds to
`cantorShiftHomeomorph.symm`. -/
lemma cantorItinerary_symm_equivariant (e : X ≃ᵐ X) (Q : ℕ → X → Bool) (x : X) :
    cantorItinerary e Q (e.symm x) = cantorShiftHomeomorph.symm (cantorItinerary e Q x) := by
  funext t k; simp only [cantorItinerary, cantorShiftHomeomorph_symm_apply]
  rw [show (e.toEquiv ^ (t - 1)) x = (e.toEquiv ^ t) (e.symm x) by
    rw [zpow_sub_one, Equiv.Perm.mul_apply]; rfl]

/-- The `k`-th finite-prefix partition `x ↦ (Q 0 x, ..., Q k x)` taking values in
`Fin (k + 1) → Bool`. -/
@[expose] def prefixPartition {Y : Type*} (Q : ℕ → Y → Bool) (k : ℕ) (x : Y) : Fin (k + 1) → Bool :=
  fun i => Q i.1 x

/-- Projection of `ℤ → ℕ → Bool` onto the first `k + 1` binary coordinates at every time `t : ℤ`.
-/
@[expose] def projPrefix (k : ℕ) (ω : ℤ → ℕ → Bool) : ℤ → (Fin (k + 1) → Bool) :=
  fun t i => ω t i.1

/-- Continuity of the finite-prefix projection `projPrefix k`. -/
lemma continuous_projPrefix (k : ℕ) : Continuous (projPrefix k) :=
  continuous_pi fun t => continuous_pi fun i => (continuous_apply i.1).comp (continuous_apply t)

/-- Measurability of the finite-prefix projection `projPrefix k`. -/
lemma measurable_projPrefix (k : ℕ) : Measurable (projPrefix k) :=
  (continuous_projPrefix k).measurable

/-- Compatibility of `projPrefix k` with `cantorItinerary` and finite-alphabet `itinerary`. -/
lemma projPrefix_comp_cantorItinerary (e : X ≃ᵐ X) (Q : ℕ → X → Bool) (k : ℕ) (x : X) :
    projPrefix k (cantorItinerary e Q x) = itinerary e (prefixPartition Q k) x := rfl

end CantorItinerary

/-! ### 3. Uniqueness of Shift-Invariant Measures from Finite-Prefix Cylinders -/

section PrefixCylinderUniqueness

open MeasureTheory

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → β} (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma measurePreserving_shiftMap_map_projPrefix
    {ν : Measure (ℤ → ℕ → Bool)} (hmp : MeasurePreserving cantorShiftHomeomorph ν ν) (k : ℕ) :
    MeasurePreserving (shiftMap (Fin (k + 1) → Bool))
      (ν.map (projPrefix k)) (ν.map (projPrefix k)) :=
  ⟨UniformBlockRefinement.measurable_shiftMap, by
    rw [Measure.map_map UniformBlockRefinement.measurable_shiftMap (measurable_projPrefix k),
      show shiftMap (Fin (k + 1) → Bool) ∘ projPrefix k = projPrefix k ∘ cantorShiftHomeomorph
        from rfl,
      ← Measure.map_map (measurable_projPrefix k) cantorShiftHomeomorph.continuous.measurable,
      hmp.map_eq]⟩

/-- Two shift-invariant Borel probability measures on `ℤ → ℕ → Bool` that agree on all
`0`-anchored finite-prefix cylinder sets are equal. -/
lemma eq_measure_of_prefixCylinder_eq
    (ν₁ ν₂ : Measure (ℤ → ℕ → Bool)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hmp₁ : MeasurePreserving cantorShiftHomeomorph ν₁ ν₁)
    (hmp₂ : MeasurePreserving cantorShiftHomeomorph ν₂ ν₂)
    (heq : ∀ (k L : ℕ) (w : Fin L → (Fin (k + 1) → Bool)),
      ν₁ (projPrefix k ⁻¹' shiftCylinder 0 w) = ν₂ (projPrefix k ⁻¹' shiftCylinder 0 w)) :
    ν₁ = ν₂ := by
  classical
  have hmap_eq : ∀ k : ℕ, ν₁.map (projPrefix k) = ν₂.map (projPrefix k) := fun k => by
    have : IsProbabilityMeasure (ν₁.map (projPrefix k)) :=
      isProbabilityMeasure_map_of_measurable (measurable_projPrefix k)
    have : IsProbabilityMeasure (ν₂.map (projPrefix k)) :=
      isProbabilityMeasure_map_of_measurable (measurable_projPrefix k)
    refine eq_measure_of_shiftCylinder_zero_eq _ _
      (measurePreserving_shiftMap_map_projPrefix hmp₁ k)
      (measurePreserving_shiftMap_map_projPrefix hmp₂ k) fun L w => ?_
    rw [Measure.map_apply (measurable_projPrefix k) (measurableSet_shiftCylinder 0 w),
      Measure.map_apply (measurable_projPrefix k) (measurableSet_shiftCylinder 0 w)]
    exact heq k L w
  let C : Set (Set (ℤ → ℕ → Bool)) :=
    {S | ∃ (I : Finset (ℤ × ℕ)) (t : ℤ × ℕ → Set Bool), S = {ω | ∀ p ∈ I, ω p.1 p.2 ∈ t p}}
  have hgen :
      (inferInstance : MeasurableSpace (ℤ → ℕ → Bool)) = MeasurableSpace.generateFrom C := by
    refine le_antisymm (iSup_le fun s => ?_) (MeasurableSpace.generateFrom_le ?_)
    · change MeasurableSpace.comap (fun ω : ℤ → ℕ → Bool => ω s)
          (⨆ j : ℕ, MeasurableSpace.comap (fun f : ℕ → Bool => f j) inferInstance) ≤
        MeasurableSpace.generateFrom C
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun j => by
        rw [MeasurableSpace.comap_comp]
        rintro _ ⟨u, _, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom ⟨{(s, j)}, fun _ => u, by ext ω; simp⟩
    · rintro _ ⟨I, t, rfl⟩
      rw [show {ω : ℤ → ℕ → Bool | ∀ p ∈ I, ω p.1 p.2 ∈ t p} =
        ⋂ p ∈ (I : Set (ℤ × ℕ)), (fun ω : ℤ → ℕ → Bool => ω p.1 p.2) ⁻¹' t p by ext ω; simp]
      exact MeasurableSet.biInter I.countable_toSet fun p _ =>
        ((measurable_pi_apply p.2).comp (measurable_pi_apply p.1)) MeasurableSet.of_discrete
  have hpi : IsPiSystem C := by
    rintro _ ⟨I₁, t₁, rfl⟩ _ ⟨I₂, t₂, rfl⟩ _
    refine ⟨I₁ ∪ I₂, fun p =>
      (if p ∈ I₁ then t₁ p else Set.univ) ∩ (if p ∈ I₂ then t₂ p else Set.univ), ?_⟩
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
    exact ⟨fun ⟨h₁, h₂⟩ p _ => ⟨by split_ifs with hp <;> [exact h₁ p hp; trivial],
        by split_ifs with hp <;> [exact h₂ p hp; trivial]⟩,
      fun h => ⟨fun p hp => by simpa [hp] using (h p (Or.inl hp)).1,
        fun p hp => by simpa [hp] using (h p (Or.inr hp)).2⟩⟩
  refine ext_of_generate_finite C hgen hpi (fun S ⟨I, t, hS⟩ => ?_) (by simp)
  subst hS
  let k : ℕ := I.sup Prod.snd
  let idx : {p // p ∈ I} → Fin (k + 1) :=
    fun p => ⟨p.1.2, Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) p.2)⟩
  let E : Set (ℤ → (Fin (k + 1) → Bool)) :=
    ⋂ p : {p // p ∈ I}, (fun η : ℤ → (Fin (k + 1) → Bool) => η p.1.1 (idx p)) ⁻¹' t p.1
  have hE_meas : MeasurableSet E := MeasurableSet.iInter fun p =>
    ((measurable_pi_apply (idx p)).comp (measurable_pi_apply p.1.1)) MeasurableSet.of_discrete
  rw [show {ω : ℤ → ℕ → Bool | ∀ p ∈ I, ω p.1 p.2 ∈ t p} = projPrefix k ⁻¹' E by
      ext ω; simp [E, idx, projPrefix],
    ← Measure.map_apply (measurable_projPrefix k) hE_meas,
    ← Measure.map_apply (measurable_projPrefix k) hE_meas, hmap_eq k]

end PrefixCylinderUniqueness

/-! ### 4. Strictly Ergodic Model from a Uniform Separating Sequence -/

section UniformSeparatingBridge

open MeasureTheory

private lemma mapsTo_support_of_homeomorph_measurePreserving
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {h : Ω ≃ₜ Ω} {ν : Measure Ω} (hmp : MeasurePreserving h ν ν) :
    MapsTo h ν.support ν.support := fun ω hω => by
  rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hω ⊢
  intro U hmem hU; rw [← hmp.measure_preimage hU.measurableSet.nullMeasurableSet]
  exact hω (h ⁻¹' U) hmem (hU.preimage h.continuous)

private lemma map_comap_subtype_val_eq_self
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} {K : Set Ω}
    (hK : MeasurableSet K) (hnull : ν Kᶜ = 0) :
    (ν.comap (Subtype.val : K → Ω)).map Subtype.val = ν := by
  have hemb : MeasurableEmbedding (Subtype.val : K → Ω) := MeasurableEmbedding.subtype_coe hK
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, hemb.comap_apply, Set.image_preimage_eq_inter_range,
    Subtype.range_coe_subtype, Set.ofPred_mem_eq]
  have hadd := measure_inter_add_sdiff s hK (μ := ν)
  rw [measure_mono_null (Set.sdiff_subset_compl s K) hnull, add_zero] at hadd; exact hadd

private lemma isOpenPosMeasure_comap_support
    {Ω : Type*} [TopologicalSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (ν : Measure Ω) :
    (ν.comap (Subtype.val : ν.support → Ω)).IsOpenPosMeasure :=
  ⟨fun U hU hne => by
    rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
    rcases hne with ⟨⟨ω, hωK⟩, hωV⟩
    rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hωK
    rw [← Measure.map_apply measurable_subtype_coe hV.measurableSet,
      map_comap_subtype_val_eq_self (Measure.isClosed_support (μ := ν)).measurableSet
        (Measure.measure_compl_support (μ := ν))]
    exact (hωK V hωV hV).ne'⟩

private lemma shiftWordFreq_eq_of_eq_on_prefix
    {α : Type*} [DecidableEq α] {η₁ η₂ : ℤ → α} {L W : ℕ}
    (hagree : ∀ m : ℕ, m < W + L → η₁ (m : ℤ) = η₂ (m : ℤ)) (w : Fin L → α) :
    shiftWordFreq η₁ L w W = shiftWordFreq η₂ L w W := by
  have hfilt :
      (Finset.univ : Finset (Fin W)).filter (fun j => shiftWord ((shiftMap α)^[j.1] η₁) L = w) =
      (Finset.univ : Finset (Fin W)).filter (fun j => shiftWord ((shiftMap α)^[j.1] η₂) L = w) := by
    refine Finset.filter_congr fun j _ => ?_
    have hword : shiftWord ((shiftMap α)^[j.1] η₁) L = shiftWord ((shiftMap α)^[j.1] η₂) L := by
      funext i
      change ((shiftMap α)^[j.1] η₁) (i.1 : ℤ) = ((shiftMap α)^[j.1] η₂) (i.1 : ℤ)
      rw [shiftMap_iterate, shiftMap_iterate,
        show (i.1 : ℤ) + (j.1 : ℤ) = ((i.1 + j.1 : ℕ) : ℤ) by push_cast; rfl]
      exact hagree (i.1 + j.1) (by omega)
    rw [hword]
  exact congrArg (fun S : Finset (Fin W) => (S.card : ℝ) / (W : ℝ)) hfilt

private lemma metrizableSpace_cantorShift : TopologicalSpace.MetrizableSpace (ℤ → ℕ → Bool) := by
  let _ : MetricSpace (ℤ → ℕ → Bool) := cantorShiftMetricSpace
  infer_instance

/-- **Cantor Subshift Bridge Theorem**: given an invertible measure-preserving automorphism `e` of
a standard Borel probability space `(X, μ)` and a sequence of measurable binary observables
`Q : ℕ → X → Bool` that separate points on a full-measure invariant subset `X₀` and have uniform
finite-prefix word frequencies on `X₀`, the support `K := (μ.map (cantorItinerary e Q)).support`
carries a strictly ergodic Cantor subshift homeomorphism `S : K ≃ₜ K` that is full-measure
isomorphic to `(X, μ, e)` and hence forms a strictly ergodic model for `(X, μ, e)`. -/
theorem isStrictlyErgodicModel_of_uniform_separating_sequence
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ)
    (Q : ℕ → X → Bool) (hQ : ∀ k, Measurable (Q k))
    (X₀ : Set X) (hX₀_meas : MeasurableSet X₀)
    (hX₀_fwd : MapsTo e X₀ X₀) (_hX₀_bwd : MapsTo e.symm X₀ X₀)
    (hX₀_null : μ X₀ᶜ = 0)
    (hunif : ∀ (k L : ℕ) (w : Fin L → (Fin (k + 1) → Bool)) (ε : ℝ), 0 < ε →
      ∃ W₀ : ℕ, ∀ W ≥ W₀, ∀ x ∈ X₀,
        |wordFreq e (prefixPartition Q k) L w W x -
          μ.real (wordCylinder e (prefixPartition Q k) L w)| < ε)
    (hinj : Set.InjOn (fun x k => Q k x) X₀) :
    let ν := μ.map (cantorItinerary e Q)
    let K := ν.support
    ∃ (_hK_ne : K.Nonempty) (_hK_closed : IsClosed K)
      (hK_fwd : MapsTo cantorShiftHomeomorph K K)
      (hK_bwd : MapsTo cantorShiftHomeomorph.symm K K),
      let S : K ≃ₜ K := cantorSubshiftHomeomorph K hK_fwd hK_bwd
      MeasureTheory.IsStrictlyErgodic (S : K → K) ∧
        MeasureTheory.IsFullMeasureIsomorphic (e : X → X) μ (S : K → K) (ν.comap Subtype.val) ∧
        MeasureTheory.IsStrictlyErgodicModel (e : X → X) μ (S : K → K) := by
  classical
  let Φ : X → ℤ → ℕ → Bool := cantorItinerary e Q
  have hΦ_meas : Measurable Φ := measurable_cantorItinerary e hQ
  let ν : Measure (ℤ → ℕ → Bool) := μ.map Φ
  have hν_prob : IsProbabilityMeasure ν := isProbabilityMeasure_map_of_measurable hΦ_meas
  let K : Set (ℤ → ℕ → Bool) := ν.support
  have hK_closed : IsClosed K := Measure.isClosed_support
  have hK_meas : MeasurableSet K := hK_closed.measurableSet
  have hK_null : ν Kᶜ = 0 := Measure.measure_compl_support
  have hK_ne : K.Nonempty := Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  have hν_mp : MeasurePreserving cantorShiftHomeomorph ν ν :=
    ⟨cantorShiftHomeomorph.continuous.measurable, by
      rw [Measure.map_map cantorShiftHomeomorph.continuous.measurable hΦ_meas,
        show cantorShiftHomeomorph ∘ Φ = Φ ∘ e from
          funext fun x => (cantorItinerary_equivariant e Q x).symm,
        ← Measure.map_map hΦ_meas e.measurable, hmp.map_eq]⟩
  have hK_fwd : MapsTo cantorShiftHomeomorph K K :=
    mapsTo_support_of_homeomorph_measurePreserving hν_mp
  have hK_bwd : MapsTo cantorShiftHomeomorph.symm K K :=
    mapsTo_support_of_homeomorph_measurePreserving
      (MeasurePreserving.symm cantorShiftHomeomorph.toMeasurableEquiv hν_mp)
  refine ⟨hK_ne, hK_closed, hK_fwd, hK_bwd, ?_⟩
  let S : K ≃ₜ K := cantorSubshiftHomeomorph K hK_fwd hK_bwd
  let νK : Measure K := ν.comap Subtype.val
  have hembK : MeasurableEmbedding (Subtype.val : K → ℤ → ℕ → Bool) :=
    MeasurableEmbedding.subtype_coe hK_meas
  have hνK_map : νK.map Subtype.val = ν := map_comap_subtype_val_eq_self hK_meas hK_null
  have hνK_prob : IsProbabilityMeasure νK := ⟨by
    have h1 : νK (Subtype.val ⁻¹' Set.univ) = ν Set.univ := by
      rw [← Measure.map_apply hembK.measurable MeasurableSet.univ, hνK_map]
    simpa [Set.preimage_univ, measure_univ] using h1⟩
  have hS_mp : MeasurePreserving (S : K → K) νK νK :=
    ⟨S.continuous.measurable, by
      rw [← hembK.comap_map (νK.map S), Measure.map_map hembK.measurable S.continuous.measurable,
        show (Subtype.val : K → ℤ → ℕ → Bool) ∘ S = cantorShiftHomeomorph ∘ Subtype.val from rfl,
        ← Measure.map_map cantorShiftHomeomorph.continuous.measurable hembK.measurable,
        show (ν.comap Subtype.val).map Subtype.val = ν from hνK_map, hν_mp.map_eq]⟩
  have hν_cyl_eq : ∀ (k L : ℕ) (w : Fin L → (Fin (k + 1) → Bool)),
      ν.real (projPrefix k ⁻¹' shiftCylinder 0 w) =
        μ.real (wordCylinder e (prefixPartition Q k) L w) := by
    intro k L w
    have hπ : Measurable (prefixPartition Q k) := measurable_pi_iff.mpr fun i => hQ i.1
    have hmeas : MeasurableSet (shiftCylinder (0 : ℤ) w) := measurableSet_shiftCylinder 0 w
    have hEq : ν (projPrefix k ⁻¹' shiftCylinder 0 w) =
        μ (wordCylinder e (prefixPartition Q k) L w) := by
      rw [← Measure.map_apply (measurable_projPrefix k) hmeas,
        Measure.map_map (measurable_projPrefix k) hΦ_meas]
      exact UniformBlockRefinement.itineraryMeasure_shiftCylinder_zero e μ
        (prefixPartition Q k) hπ L w
    rw [Measure.real, Measure.real, hEq]
  have hunif_proj : ∀ k : ℕ,
      HasUniformWordFreq (projPrefix k '' K)
        (fun L w => ν.real (projPrefix k ⁻¹' shiftCylinder 0 w)) := by
    intro k L w ε hε; obtain ⟨W₀, hW₀⟩ := hunif k L w ε hε
    refine ⟨W₀, fun W hW η ⟨ω, hωK, hη⟩ => ?_⟩; subst hη
    let u : Fin (W + L) → (Fin (k + 1) → Bool) := shiftWord (projPrefix k ω) (W + L)
    let U : Set (ℤ → ℕ → Bool) := projPrefix k ⁻¹' shiftCylinder 0 u
    have hU_open : IsOpen U :=
      (isClopen_shiftCylinder 0 u).isOpen.preimage (continuous_projPrefix k)
    change ω ∈ ν.support at hωK
    rw [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq] at hωK
    have hμU_ne : μ (Φ ⁻¹' U) ≠ 0 := by
      rw [← Measure.map_apply hΦ_meas hU_open.measurableSet]
      exact (hωK U (fun i => by rw [zero_add]; rfl) hU_open).ne'
    have hinter_ne : (X₀ ∩ Φ ⁻¹' U).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hμU_ne (measure_mono_null
        (show Φ ⁻¹' U ⊆ X₀ᶜ from fun x hx hx0 => Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hx0, hx⟩)
        hX₀_null)
    rcases hinter_ne with ⟨x, hx0, hxU⟩
    dsimp only
    rw [shiftWordFreq_eq_of_eq_on_prefix (η₂ := projPrefix k (Φ x)) (fun m hm => by
          have hx' := hxU ⟨m, hm⟩; rw [zero_add] at hx'; exact hx'.symm) w,
      projPrefix_comp_cantorItinerary, shiftWordFreq_itinerary, hν_cyl_eq k L w]
    exact hW₀ W hW x hx0
  have hUE : MeasureTheory.IsUniquelyErgodic (S : K → K) := by
    refine ⟨νK, ⟨hS_mp, hνK_prob⟩, fun ρ ⟨hρ_mp, hρ_prob⟩ => ?_⟩
    let ρ' : Measure (ℤ → ℕ → Bool) := ρ.map Subtype.val
    have : IsProbabilityMeasure ρ' := isProbabilityMeasure_map_of_measurable hembK.measurable
    have hρ'_mp : MeasurePreserving cantorShiftHomeomorph ρ' ρ' :=
      ⟨cantorShiftHomeomorph.continuous.measurable, by
        rw [Measure.map_map cantorShiftHomeomorph.continuous.measurable hembK.measurable,
          show cantorShiftHomeomorph ∘ (Subtype.val : K → ℤ → ℕ → Bool) = Subtype.val ∘ S from rfl,
          ← Measure.map_map hembK.measurable S.continuous.measurable, hρ_mp.map_eq]⟩
    have hρ'_K : ρ' Kᶜ = 0 := by
      rw [Measure.map_apply hembK.measurable hK_meas.compl,
        show (Subtype.val : K → ℤ → ℕ → Bool) ⁻¹' Kᶜ = ∅ by ext ⟨ω, hω⟩; simp, measure_empty]
    have hρ'_eq : ρ' = ν :=
      eq_measure_of_prefixCylinder_eq ρ' ν hρ'_mp hν_mp fun k L w => by
        let ρk : Measure (ℤ → (Fin (k + 1) → Bool)) := ρ'.map (projPrefix k)
        have : IsProbabilityMeasure ρk :=
          isProbabilityMeasure_map_of_measurable (measurable_projPrefix k)
        have hρk_supp : ρk (projPrefix k '' K)ᶜ = 0 := by
          have hcl : IsClosed (projPrefix k '' K) :=
            (hK_closed.isCompact.image (continuous_projPrefix k)).isClosed
          rw [Measure.map_apply (measurable_projPrefix k) hcl.measurableSet.compl]
          exact measure_mono_null
            (show projPrefix k ⁻¹' (projPrefix k '' K)ᶜ ⊆ Kᶜ from
              fun ω hω hωK => hω ⟨ω, hωK, rfl⟩) hρ'_K
        have hreal : ρk.real (shiftCylinder 0 w) = ν.real (projPrefix k ⁻¹' shiftCylinder 0 w) :=
          measureReal_shiftCylinder_of_hasUniformWordFreq (projPrefix k '' K)
            (fun L' w' => ν.real (projPrefix k ⁻¹' shiftCylinder 0 w'))
            (hunif_proj k) ρk (measurePreserving_shiftMap_map_projPrefix hρ'_mp k) hρk_supp L w
        rw [Measure.real, Measure.real,
          Measure.map_apply (measurable_projPrefix k) (measurableSet_shiftCylinder 0 w)] at hreal
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ρ' _) (measure_ne_top ν _)).mp hreal
    rw [← hembK.comap_map ρ, show ρ.map Subtype.val = ν from hρ'_eq]
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
  have : TopologicalSpace.MetrizableSpace (ℤ → ℕ → Bool) := metrizableSpace_cantorShift
  have hStrict : MeasureTheory.IsStrictlyErgodic (S : K → K) := by
    rw [MeasureTheory.isStrictlyErgodic_iff_isUniquelyErgodic_and_isOpenPosMeasure S.continuous]
    refine ⟨hUE, ?_⟩
    rw [(hUE.eq_uniqueErgodicMeasure hS_mp hνK_prob).symm]
    exact isOpenPosMeasure_comap_support ν
  have hIso : MeasureTheory.IsFullMeasureIsomorphic (e : X → X) μ (S : K → K) νK := by
    let X₁ : Set X := X₀ ∩ Φ ⁻¹' K
    have hX₁_meas : MeasurableSet X₁ := hX₀_meas.inter (hK_meas.preimage hΦ_meas)
    have hX₁_null : μ X₁ᶜ = 0 := by
      rw [show X₁ᶜ = X₀ᶜ ∪ Φ ⁻¹' Kᶜ by ext x; simp [X₁]]
      exact measure_union_null hX₀_null (by rwa [← Measure.map_apply hΦ_meas hK_meas.compl])
    have hX₁_fwd : MapsTo (e : X → X) X₁ X₁ := fun x ⟨hx0, hxK⟩ =>
      ⟨hX₀_fwd hx0, by change cantorItinerary e Q (e x) ∈ K; rw [cantorItinerary_equivariant]
                       exact hK_fwd hxK⟩
    let Φ₁ : X₁ → K := fun x => ⟨Φ x.1, x.2.2⟩
    have hΦ₁_meas : Measurable Φ₁ := (hΦ_meas.comp measurable_subtype_coe).subtype_mk
    have hΦ₁_inj : Function.Injective Φ₁ := fun x y hxy =>
      Subtype.ext (hinj x.2.1 y.2.1 (funext fun k => by
        simpa [Φ₁, Φ, cantorItinerary] using congrFun (congrFun (congrArg Subtype.val hxy) 0) k))
    have : StandardBorelSpace X₁ :=
      MeasurableEmbedding.standardBorel (MeasurableEmbedding.subtype_coe hX₁_meas)
    have hΦ₁_emb : MeasurableEmbedding Φ₁ := hΦ₁_meas.measurableEmbedding hΦ₁_inj
    let Y₁ : Set K := Set.range Φ₁
    have hY₁_meas : MeasurableSet Y₁ := hΦ₁_emb.measurableSet_range
    have hY₁_fwd : MapsTo (S : K → K) Y₁ Y₁ := by
      rintro _ ⟨x, rfl⟩
      exact ⟨hX₁_fwd.restrict e X₁ X₁ x, Subtype.ext (cantorItinerary_equivariant e Q x.1)⟩
    have hΦ₁_mp : MeasurePreserving Φ₁ (μ.comap Subtype.val) νK :=
      ⟨hΦ₁_meas, by
        rw [← hembK.comap_map ((μ.comap Subtype.val).map Φ₁), ← hembK.comap_map νK,
          Measure.map_map hembK.measurable hΦ₁_meas, hνK_map,
          show (Subtype.val : K → ℤ → ℕ → Bool) ∘ Φ₁ = Φ ∘ (Subtype.val : X₁ → X) from rfl,
          ← Measure.map_map hΦ_meas measurable_subtype_coe,
          map_comap_subtype_val_eq_self hX₁_meas hX₁_null]⟩
    have hY₁_null : νK Y₁ᶜ = 0 := by
      rw [← hΦ₁_mp.map_eq, Measure.map_apply hΦ₁_meas hY₁_meas.compl,
        show Φ₁ ⁻¹' Y₁ᶜ = ∅ by ext x; simp [Y₁], measure_empty]
    let e₁ : X₁ ≃ᵐ Y₁ :=
      (hΦ₁_meas.subtype_mk : Measurable (Set.rangeFactorization Φ₁)).measurableEquivOfBijective
        ⟨fun _ _ h => hΦ₁_inj (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
    have he₁_mp : MeasurePreserving e₁ (μ.comap Subtype.val) (νK.comap Subtype.val) :=
      ⟨e₁.measurable, by
        have hembY₁ : MeasurableEmbedding (Subtype.val : Y₁ → K) :=
          MeasurableEmbedding.subtype_coe hY₁_meas
        rw [← hembY₁.comap_map ((μ.comap Subtype.val).map e₁),
          Measure.map_map hembY₁.measurable e₁.measurable,
          show (Subtype.val : Y₁ → K) ∘ e₁ = Φ₁ from rfl, hΦ₁_mp.map_eq]⟩
    have hconj : ∀ x : X₁, e₁ (hX₁_fwd.restrict e X₁ X₁ x) = hY₁_fwd.restrict S Y₁ Y₁ (e₁ x) :=
      fun x => Subtype.ext (Subtype.ext (cantorItinerary_equivariant e Q x.1))
    exact ⟨X₁, Y₁, hX₁_meas, hY₁_meas, hX₁_null, hY₁_null, hX₁_fwd, hY₁_fwd, e₁, he₁_mp, hconj⟩
  exact ⟨hStrict, hIso, ⟨⟨νK, hS_mp, hνK_prob, hIso⟩, hStrict⟩⟩

end UniformSeparatingBridge

/-! ### 5. Strictly Ergodic Cantor Subshift Model in the Non-Aperiodic Case -/

section PeriodicCase

open MeasureTheory

private lemma measure_iterate_singleton_eq
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (e : X ≃ᵐ X) {μ : Measure X} (hmp : MeasurePreserving e μ μ) (x₀ : X) :
    ∀ k : ℕ, μ {(e : X → X)^[k] x₀} = μ {x₀}
  | 0 => rfl
  | k + 1 => by
    have hpre : (e : X → X) ⁻¹' {(e : X → X)^[k + 1] x₀} = {(e : X → X)^[k] x₀} := by
      ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.iterate_succ_apply']
      exact e.injective.eq_iff
    rw [← measure_iterate_singleton_eq e hmp x₀ k, ← hpre,
      hmp.measure_preimage (measurableSet_singleton _).nullMeasurableSet]

private lemma iterate_sub_eq_of_eq {α : Type*} {f : α → α} (hf : Function.Injective f) {x₀ : α}
    {i j : ℕ} (hle : i ≤ j) (hij : f^[i] x₀ = f^[j] x₀) : f^[j - i] x₀ = x₀ :=
  (hf.iterate i) (by rw [← Function.iterate_add_apply, Nat.add_sub_of_le hle, hij])

private lemma exists_periodic_atom_of_not_isAperiodic
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) (herg : Ergodic e μ)
    (hnot : ¬ RokhlinTowerUniformPartitions.IsAperiodic e μ) :
    ∃ x₀ : X, 0 < μ {x₀} ∧ ∃ p : ℕ, 1 ≤ p ∧ (e : X → X)^[p] x₀ = x₀ := by
  have hex_atom : ∃ x₀ : X, 0 < μ {x₀} := by
    by_contra hall; push Not at hall
    have : NullSingletonClass μ := ⟨fun x => nonpos_iff_eq_zero.mp (hall x)⟩
    have : IsAtomless μ := isAtomless_iff_nullSingletonClass.mpr inferInstance
    exact hnot fun n hn => measure_mono_null (show {x : X | (e : X → X)^[n] x = x} ⊆
      {x : X | ∃ m : ℕ, 1 ≤ m ∧ (e : X → X)^[m] x = x} from fun _ hx => ⟨n, hn, hx⟩)
      (herg.isAperiodic.measure_periodicPts_eq_zero)
  rcases hex_atom with ⟨x₀, hx₀_pos⟩
  refine ⟨x₀, hx₀_pos, ?_⟩
  by_contra hno_per; push Not at hno_per
  have hinj : Function.Injective (fun k : ℕ => (e : X → X)^[k] x₀) := fun i j hij => by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd (iterate_sub_eq_of_eq e.injective hlt.le hij) (hno_per (j - i) (by omega))
    · rfl
    · exact absurd (iterate_sub_eq_of_eq e.injective hgt.le hij.symm) (hno_per (i - j) (by omega))
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt (ne_of_gt hx₀_pos) (by simp : (1 : ℝ≥0∞) ≠ ⊤)
  have hsum : μ (⋃ k ∈ Finset.range N, ({(e : X → X)^[k] x₀} : Set X)) = (N : ℝ≥0∞) * μ {x₀} := by
    rw [measure_biUnion_finset (fun _ _ _ _ hne => Set.disjoint_singleton.mpr fun h => hne (hinj h))
      (fun _ _ => measurableSet_singleton _)]
    simp [measure_iterate_singleton_eq e hmp x₀]
  exact not_lt_of_ge (by rw [← hsum, ← measure_univ (μ := μ)]; exact measure_mono (subset_univ _))
    hN

private lemma cantorShiftHomeomorph_iterate_apply :
    ∀ (k : ℕ) (ω : ℤ → ℕ → Bool) (t : ℤ),
      (cantorShiftHomeomorph : (ℤ → ℕ → Bool) → (ℤ → ℕ → Bool))^[k] ω t = ω (t + (k : ℤ))
  | 0, _, _ => by simp
  | k + 1, ω, t => by
    rw [Function.iterate_succ_apply', cantorShiftHomeomorph_apply,
      cantorShiftHomeomorph_iterate_apply]; congr 1; push_cast; ring

private lemma iterate_step_mod_period {α : Type*} {f : α → α} {x₀ : α} {p : ℕ}
    (hper : f^[p] x₀ = x₀) (k : Fin p) : f (f^[k.1] x₀) = f^[(k.1 + 1) % p] x₀ := by
  rw [← Function.iterate_succ_apply' f k.1 x₀, Nat.succ_eq_add_one]
  by_cases hlt : k.1 + 1 < p
  · rw [Nat.mod_eq_of_lt hlt]
  · rw [show k.1 + 1 = p by omega, Nat.mod_self, hper]; rfl

private lemma preimage_range_eq_of_step {α : Type*} (e : α ≃ α) {p : ℕ} (hp : 0 < p)
    (f : Fin p → α) (hstep : ∀ k : Fin p, e (f k) = f ⟨(k.1 + 1) % p, Nat.mod_lt _ hp⟩) :
    e ⁻¹' Set.range f = Set.range f := by
  ext x; refine ⟨?_, fun ⟨k, hk⟩ => ⟨⟨(k.1 + 1) % p, Nat.mod_lt _ hp⟩, by rw [← hk, hstep]⟩⟩
  rintro ⟨k, hk⟩
  let j : Fin p := ⟨(k.1 + p - 1) % p, Nat.mod_lt _ hp⟩
  have hmod : (j.1 + 1) % p = k.1 := by
    dsimp only [j]
    by_cases hk0 : k.1 = 0
    · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega : p - 1 < p), Nat.sub_add_cancel hp,
        Nat.mod_self]
    · rw [show k.1 + p - 1 = (k.1 - 1) + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : k.1 - 1 < p), Nat.sub_add_cancel (by omega),
        Nat.mod_eq_of_lt k.2]
  exact ⟨j, (e.injective (by
    rw [hstep j, show (⟨(j.1 + 1) % p, Nat.mod_lt _ hp⟩ : Fin p) = k from Fin.ext hmod, hk])).symm⟩

private lemma singleton_eq_inv_of_fin_orbit {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {p : ℕ} (hp : 0 < p) {f : Fin p → α}
    (hinj : Function.Injective f) {μ : Measure α} (hfull : μ (Set.range f) = 1)
    (heq : ∀ k : Fin p, μ {f k} = μ {f ⟨0, hp⟩}) (k : Fin p) :
    μ {f k} = (p : ℝ≥0∞)⁻¹ := by
  have hsum : (p : ℝ≥0∞) * μ {f ⟨0, hp⟩} = 1 := by
    calc (p : ℝ≥0∞) * μ {f ⟨0, hp⟩} = ∑ j : Fin p, μ {f j} := by simp [heq]
      _ = μ (Set.range f) := by
        rw [show Set.range f = ⋃ j ∈ (Finset.univ : Finset (Fin p)), ({f j} : Set α) by
            ext x; simp [eq_comm],
          measure_biUnion_finset (fun _ _ _ _ hne => Set.disjoint_singleton.mpr fun h =>
            hne (hinj h)) (fun _ _ => measurableSet_singleton _)]
      _ = 1 := hfull
  rw [heq k]
  calc μ {f ⟨0, hp⟩} = (p : ℝ≥0∞)⁻¹ * ((p : ℝ≥0∞) * μ {f ⟨0, hp⟩}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp))
          (ENNReal.natCast_ne_top p), one_mul]
    _ = (p : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]

/-- **Periodic / Non-Aperiodic Cantor Subshift Model Theorem**: every ergodic invertible
measure-preserving transformation on a standard Borel probability space that fails to be
aperiodic admits a finite periodic strictly ergodic Cantor subshift model in `ℤ → ℕ → Bool`. -/
theorem exists_strictlyErgodic_cantorSubshift_of_not_isAperiodic
    {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    (e : X ≃ᵐ X) (μ : Measure X) [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving e μ μ) (herg : Ergodic e μ)
    (hnot : ¬ RokhlinTowerUniformPartitions.IsAperiodic e μ) :
    ∃ (K : Set (ℤ → ℕ → Bool)) (_hK_ne : K.Nonempty) (_hK_closed : IsClosed K)
      (hK_fwd : MapsTo cantorShiftHomeomorph K K)
      (hK_bwd : MapsTo cantorShiftHomeomorph.symm K K),
      let S : K ≃ₜ K := cantorSubshiftHomeomorph K hK_fwd hK_bwd
      MeasureTheory.IsStrictlyErgodic (S : K → K) ∧
        MeasureTheory.IsStrictlyErgodicModel (e : X → X) μ (S : K → K) := by
  classical
  obtain ⟨x₀, hx₀_pos, hex⟩ := exists_periodic_atom_of_not_isAperiodic e μ hmp herg hnot
  let p : ℕ := Nat.find hex
  have hp_pos : 0 < p := (Nat.find_spec hex).1
  have hp_per : (e : X → X)^[p] x₀ = x₀ := (Nat.find_spec hex).2
  have hp_min : ∀ m : ℕ, 1 ≤ m → m < p → (e : X → X)^[m] x₀ ≠ x₀ :=
    fun m hm1 hlt hper => Nat.find_min hex hlt ⟨hm1, hper⟩
  let orbX : Fin p → X := fun k => (e : X → X)^[k.1] x₀
  have horbX_inj : Function.Injective orbX := fun i j hij => by
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact absurd (iterate_sub_eq_of_eq e.injective hlt.le hij)
        (hp_min (j.1 - i.1) (by omega) (by omega))
    · exact Fin.ext heq
    · exact absurd (iterate_sub_eq_of_eq e.injective hgt.le hij.symm)
        (hp_min (i.1 - j.1) (by omega) (by omega))
  have horbX_step : ∀ k : Fin p, e (orbX k) = orbX ⟨(k.1 + 1) % p, Nat.mod_lt _ hp_pos⟩ :=
    fun k => iterate_step_mod_period hp_per k
  let O : Set X := Set.range orbX
  have hO_meas : MeasurableSet O := (Set.finite_range orbX).measurableSet
  have hO_pre : (e : X → X) ⁻¹' O = O := preimage_range_eq_of_step e.toEquiv hp_pos orbX horbX_step
  have hO_fwd : MapsTo (e : X → X) O O := Set.mapsTo_iff_subset_preimage.mpr hO_pre.symm.subset
  have hO_null : μ Oᶜ = 0 := by
    have hO_pos : μ O ≠ 0 := ne_of_gt (lt_of_lt_of_le hx₀_pos
      (measure_mono (Set.singleton_subset_iff.mpr ⟨⟨0, hp_pos⟩, rfl⟩)))
    have hpre_ae : ((e : X → X) ⁻¹' O) =ᵐ[μ] O := by rw [hO_pre]
    rcases herg.ae_empty_or_univ hO_meas.nullMeasurableSet hpre_ae with h0 | h1
    · exact absurd (ae_eq_empty.mp h0) hO_pos
    · exact ae_eq_univ.mp h1
  have hμ_atom : ∀ k : Fin p, μ {orbX k} = (p : ℝ≥0∞)⁻¹ := by
    have hO_one : μ O = 1 := by
      have h := measure_add_measure_compl hO_meas (μ := μ)
      rw [hO_null, add_zero, measure_univ] at h; exact h
    exact singleton_eq_inv_of_fin_orbit hp_pos horbX_inj hO_one
      (fun k => measure_iterate_singleton_eq e hmp x₀ k.1)
  let ω₀ : ℤ → ℕ → Bool := fun t _ => decide (t % (p : ℤ) = 0)
  let orbK : Fin p → (ℤ → ℕ → Bool) := fun k =>
    (cantorShiftHomeomorph : (ℤ → ℕ → Bool) → (ℤ → ℕ → Bool))^[k.1] ω₀
  have hω₀_per : (cantorShiftHomeomorph : (ℤ → ℕ → Bool) → (ℤ → ℕ → Bool))^[p] ω₀ = ω₀ := by
    funext t n; rw [cantorShiftHomeomorph_iterate_apply]; simp [ω₀]
  have horbK_inj : Function.Injective orbK := by
    intro i j hij
    have hval := congrFun (congrFun hij (-(i.1 : ℤ))) 0
    simp only [orbK] at hval
    rw [cantorShiftHomeomorph_iterate_apply, cantorShiftHomeomorph_iterate_apply] at hval
    simp only [ω₀, neg_add_cancel, Int.zero_emod, decide_true] at hval
    have hdvd : (p : ℤ) ∣ ((j.1 : ℤ) - (i.1 : ℤ)) := by
      rw [show (j.1 : ℤ) - (i.1 : ℤ) = -(i.1 : ℤ) + (j.1 : ℤ) by ring]
      exact Int.dvd_of_emod_eq_zero (of_decide_eq_true hval.symm)
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by
      have : (0 : ℤ) ≤ i.1 := Int.natCast_nonneg _; have : (0 : ℤ) ≤ j.1 := Int.natCast_nonneg _
      have : (i.1 : ℤ) < p := Int.ofNat_lt.mpr i.2; have : (j.1 : ℤ) < p := Int.ofNat_lt.mpr j.2
      nlinarith
    rw [hq0, mul_zero] at hq
    exact Fin.ext (Int.ofNat.inj (by omega : (j.1 : ℤ) = (i.1 : ℤ))).symm
  have horbK_step : ∀ k : Fin p,
      cantorShiftHomeomorph (orbK k) = orbK ⟨(k.1 + 1) % p, Nat.mod_lt _ hp_pos⟩ :=
    fun k => iterate_step_mod_period hω₀_per k
  let K : Set (ℤ → ℕ → Bool) := Set.range orbK
  have hK_fin : K.Finite := Set.finite_range orbK
  have hK_closed : IsClosed K := hK_fin.isClosed
  have hK_pre : cantorShiftHomeomorph ⁻¹' K = K :=
    preimage_range_eq_of_step cantorShiftHomeomorph.toEquiv hp_pos orbK horbK_step
  have hK_fwd : MapsTo cantorShiftHomeomorph K K :=
    Set.mapsTo_iff_subset_preimage.mpr hK_pre.symm.subset
  have hK_bwd : MapsTo cantorShiftHomeomorph.symm K K := fun x hx =>
    hK_pre ▸ (show cantorShiftHomeomorph (cantorShiftHomeomorph.symm x) ∈ K by simpa using hx)
  refine ⟨K, ⟨ω₀, ⟨⟨0, hp_pos⟩, rfl⟩⟩, hK_closed, hK_fwd, hK_bwd, ?_⟩
  let S : K ≃ₜ K := cantorSubshiftHomeomorph K hK_fwd hK_bwd
  have : Finite K := hK_fin.to_subtype
  let _ : Fintype K := Fintype.ofFinite K
  have : DiscreteMeasurableSpace K := ⟨fun s => s.toFinite.measurableSet⟩
  let eK : Fin p ≃ K := Equiv.ofBijective (fun k : Fin p => (⟨orbK k, ⟨k, rfl⟩⟩ : K))
    ⟨fun _ _ h => horbK_inj (congrArg Subtype.val h), fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩
  let νK : Measure K := (p : ℝ≥0∞)⁻¹ • Measure.count
  have hνK_singleton : ∀ y : K, νK {y} = (p : ℝ≥0∞)⁻¹ := fun y => by simp [νK]
  have hνK_prob : IsProbabilityMeasure νK := ⟨by
    have hcardK : Fintype.card K = p := by
      rw [← Fintype.card_fin p]; exact Fintype.card_congr eK.symm
    have hcount_univ : Measure.count (Set.univ : Set K) = (p : ℝ≥0∞) := by
      rw [Measure.count_apply_finite _ Set.finite_univ,
        show (Set.finite_univ (α := K)).toFinset = Finset.univ by ext; simp,
        Finset.card_univ, hcardK]
    simp [νK, hcount_univ, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos))
      (ENNReal.natCast_ne_top p)]⟩
  have hS_mp : MeasurePreserving (S : K → K) νK νK :=
    ⟨S.continuous.measurable, Measure.ext_of_singleton fun y => by
      rw [Measure.map_apply S.continuous.measurable (measurableSet_singleton y),
        show (S : K → K) ⁻¹' {y} = {S.symm y} by ext z; exact S.toEquiv.eq_symm_apply.symm,
        hνK_singleton, hνK_singleton]⟩
  have hS_iter : ∀ k : Fin p, (S : K → K)^[k.1] (eK ⟨0, hp_pos⟩) = eK k := fun k => Subtype.ext <|
    (Nat.rec (motive := fun n => ((S : K → K)^[n] (eK ⟨0, hp_pos⟩) : ℤ → ℕ → Bool) =
        (cantorShiftHomeomorph : (ℤ → ℕ → Bool) → (ℤ → ℕ → Bool))^[n] ω₀) rfl
      (fun n ih => by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          cantorSubshiftHomeomorph_coe, ih]) k.1)
  have hUE : MeasureTheory.IsUniquelyErgodic (S : K → K) :=
    ⟨νK, ⟨hS_mp, hνK_prob⟩, fun ρ ⟨hρ_mp, hρ_prob⟩ => Measure.ext_of_singleton fun y => by
      have heq := singleton_eq_inv_of_fin_orbit hp_pos eK.injective
        (by rw [eK.range_eq_univ, measure_univ] : ρ (Set.range eK) = 1) (fun k => by
          rw [← hS_iter k]
          exact measure_iterate_singleton_eq S.toMeasurableEquiv hρ_mp (eK ⟨0, hp_pos⟩) k.1)
      rw [← eK.apply_symm_apply y, heq (eK.symm y), hνK_singleton]⟩
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_closed.isCompact
  have : TopologicalSpace.MetrizableSpace (ℤ → ℕ → Bool) := metrizableSpace_cantorShift
  have hStrict : MeasureTheory.IsStrictlyErgodic (S : K → K) := by
    rw [MeasureTheory.isStrictlyErgodic_iff_isUniquelyErgodic_and_isOpenPosMeasure S.continuous]
    refine ⟨hUE, ?_⟩
    rw [(hUE.eq_uniqueErgodicMeasure hS_mp hνK_prob).symm]
    exact ⟨fun U _ ⟨y, hyU⟩ => ne_of_gt (lt_of_lt_of_le
      (by rw [hνK_singleton]; exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top p))
      (measure_mono (Set.singleton_subset_iff.mpr hyU)))⟩
  have hIso : MeasureTheory.IsFullMeasureIsomorphic (e : X → X) μ (S : K → K) νK := by
    have : Finite O := (Set.finite_range orbX).to_subtype
    have : DiscreteMeasurableSpace O := ⟨fun s => s.toFinite.measurableSet⟩
    let eO : Fin p ≃ O := Equiv.ofBijective (fun k : Fin p => (⟨orbX k, ⟨k, rfl⟩⟩ : O))
      ⟨fun _ _ h => horbX_inj (congrArg Subtype.val h), fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩
    let U : Set K := Set.univ
    let φ : O ≃ᵐ U :=
      ⟨eO.symm.trans (eK.trans (Equiv.Set.univ K).symm),
        Measurable.of_discrete, Measurable.of_discrete⟩
    have hφ_mp : MeasurePreserving φ (μ.comap Subtype.val) (νK.comap Subtype.val) :=
      ⟨φ.measurable, Measure.ext_of_singleton fun y => by
        rw [Measure.map_apply φ.measurable (measurableSet_singleton y),
          show φ ⁻¹' {y} = {φ.symm y} by ext z; exact φ.toEquiv.eq_symm_apply.symm,
          (MeasurableEmbedding.subtype_coe hO_meas).comap_apply,
          (MeasurableEmbedding.subtype_coe MeasurableSet.univ).comap_apply,
          Set.image_singleton, Set.image_singleton]
        obtain ⟨k, hk⟩ := eO.surjective (φ.symm y)
        rw [← hk]; change μ {orbX k} = νK {y.1}; rw [hμ_atom k, hνK_singleton]⟩
    have hconj : ∀ x : O, φ (hO_fwd.restrict e O O x) =
        (mapsTo_univ (S : K → K) U).restrict S U U (φ x) := fun x => by
      obtain ⟨k, rfl⟩ := eO.surjective x; apply Subtype.ext; apply Subtype.ext
      rw [show hO_fwd.restrict e O O (eO k) = eO ⟨(k.1 + 1) % p, Nat.mod_lt _ hp_pos⟩ from
        Subtype.ext (horbX_step k)]
      simp only [φ, MeasurableEquiv.coe_mk, Equiv.trans_apply, Equiv.symm_apply_apply]
      exact (horbK_step k).symm
    exact ⟨O, U, hO_meas, MeasurableSet.univ, hO_null, by simp [U],
      hO_fwd, mapsTo_univ (S : K → K) U, φ, hφ_mp, hconj⟩
  exact ⟨hStrict, ⟨⟨νK, hS_mp, hνK_prob, hIso⟩, hStrict⟩⟩

end PeriodicCase

/-! ### 6. Unconditional Non-Degenerate Joint-Hypothesis Witness -/

section NonVacuityWitness

open MeasureTheory

private def boolSwapEquiv : Bool ≃ᵐ Bool :=
  ⟨⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩, Measurable.of_discrete, Measurable.of_discrete⟩

private lemma abs_sum_indicator_bool_not_sub_half_le (b y : Bool) (W : ℕ) :
    |(∑ j ∈ Finset.range W, ({b} : Set Bool).indicator (1 : Bool → ℝ) (Bool.not^[j] y)) -
      (W : ℝ) / 2| ≤ 1 / 2 := by
  induction W using Nat.strong_induction_on generalizing y with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · rw [Finset.sum_range_one]; cases b <;> cases y <;> simp <;> norm_num
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, add_assoc,
        show ({b} : Set Bool).indicator (1 : Bool → ℝ) (Bool.not^[m] y) +
            ({b} : Set Bool).indicator (1 : Bool → ℝ) (Bool.not^[m + 1] y) = 1 by
          rw [Function.iterate_succ_apply']; cases b <;> cases Bool.not^[m] y <;> simp,
        show ((m + 2 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 + 1 by push_cast; ring,
        show (∑ j ∈ Finset.range m, ({b} : Set Bool).indicator (1 : Bool → ℝ) (Bool.not^[j] y)) +
            1 - ((m : ℝ) / 2 + 1) =
          (∑ j ∈ Finset.range m, ({b} : Set Bool).indicator (1 : Bool → ℝ) (Bool.not^[j] y)) -
            (m : ℝ) / 2 by ring]
      exact ih m (by omega) y

private example :
    let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let K := (μ.map (cantorItinerary boolSwapEquiv (fun _ b => b))).support
    ∃ (_ : K.Nonempty) (_ : IsClosed K) (hfwd : MapsTo cantorShiftHomeomorph K K)
      (hbwd : MapsTo cantorShiftHomeomorph.symm K K),
      MeasureTheory.IsStrictlyErgodicModel (boolSwapEquiv : Bool → Bool) μ
        (cantorSubshiftHomeomorph K hfwd hbwd : K → K) := by
  let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
  let Q : ℕ → Bool → Bool := fun _ b => b
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    change ((2 : ℝ≥0∞)⁻¹ • Measure.count) Set.univ = 1
    rw [smul_apply, smul_eq_mul, Measure.count_apply_finite _ Set.finite_univ,
      show ((Set.finite_univ (α := Bool)).toFinset.card : ℝ≥0∞) = 2 by simp,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have hmp : MeasurePreserving boolSwapEquiv μ μ :=
    ⟨boolSwapEquiv.measurable, Measure.ext_of_singleton fun b => by
      rw [Measure.map_apply boolSwapEquiv.measurable (measurableSet_singleton b),
        show (boolSwapEquiv : Bool → Bool) ⁻¹' {b} = {!b} by
          ext x; cases x <;> cases b <;> simp [boolSwapEquiv]]; simp [μ]⟩
  have hunif : ∀ (k L : ℕ) (w : Fin L → (Fin (k + 1) → Bool)) (ε : ℝ), 0 < ε →
      ∃ W₀ : ℕ, ∀ W ≥ W₀, ∀ x ∈ (Set.univ : Set Bool),
        |wordFreq boolSwapEquiv (prefixPartition Q k) L w W x -
          μ.real (wordCylinder boolSwapEquiv (prefixPartition Q k) L w)| < ε := by
    intro k L w ε hε; obtain ⟨W₀, hW₀⟩ := exists_nat_gt (1 / ε)
    refine ⟨max W₀ 1, fun W hW x _ => ?_⟩
    have hW_pos : (0 : ℝ) < W :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_of_max_le_right hW))
    have hW_gt : 1 / ε < (W : ℝ) := lt_of_lt_of_le hW₀ (Nat.cast_le.mpr (le_of_max_le_left hW))
    let C : Set Bool := wordCylinder boolSwapEquiv (prefixPartition Q k) L w
    change |birkhoffAverage ℝ (boolSwapEquiv : Bool → Bool) (C.indicator 1) W x - μ.real C| < ε
    rw [show birkhoffAverage ℝ (boolSwapEquiv : Bool → Bool) (C.indicator 1) W x =
        (∑ j ∈ Finset.range W, C.indicator (1 : Bool → ℝ) (Bool.not^[j] x)) / W by
      simp [birkhoffAverage, birkhoffSum, div_eq_inv_mul, boolSwapEquiv]]
    have hsingle : ∀ b : Bool, C = {b} →
        |(∑ j ∈ Finset.range W, C.indicator (1 : Bool → ℝ) (Bool.not^[j] x)) / W - μ.real C| <
          ε := fun b hC => by
      rw [hC, show μ.real {b} = (1 / 2 : ℝ) by simp [Measure.real, μ],
        show (∑ j ∈ Finset.range W, ({b} : Set Bool).indicator (1 : Bool → ℝ) (Bool.not^[j] x)) /
            (W : ℝ) - 1 / 2 =
          ((∑ j ∈ Finset.range W, ({b} : Set Bool).indicator (1 : Bool → ℝ) (Bool.not^[j] x)) -
            (W : ℝ) / 2) / (W : ℝ) by field_simp, abs_div, abs_of_pos hW_pos]
      rw [div_lt_iff₀ hε] at hW_gt
      exact lt_of_le_of_lt
        (div_le_div_of_nonneg_right (abs_sum_indicator_bool_not_sub_half_le b x W) hW_pos.le)
        ((div_lt_iff₀ hW_pos).mpr (by linarith))
    by_cases hf : false ∈ C <;> by_cases ht : true ∈ C
    · rw [show C = Set.univ by ext b; cases b <;> simp [hf, ht],
        show μ.real (Set.univ : Set Bool) = 1 by
          rw [Measure.real, measure_univ, ENNReal.toReal_one]]
      simp [ne_of_gt hW_pos, hε]
    · exact hsingle false (by ext b; cases b <;> simp [hf, ht])
    · exact hsingle true (by ext b; cases b <;> simp [hf, ht])
    · rw [show C = ∅ by ext b; cases b <;> simp [hf, ht]]; simp [hε]
  obtain ⟨h1, h2, h3, h4, _, _, hM⟩ := isStrictlyErgodicModel_of_uniform_separating_sequence
    boolSwapEquiv μ hmp Q (fun _ => Measurable.of_discrete) Set.univ MeasurableSet.univ
    (mapsTo_univ _ _) (mapsTo_univ _ _) (by rw [Set.compl_univ, measure_empty]) hunif
    (fun _ _ _ _ h => congrFun h 0)
  exact ⟨h1, h2, h3, h4, hM⟩

end NonVacuityWitness

end PaperLib.Dynamics.Ergodic.JewettKriegerFdn.CantorSubshiftModel
