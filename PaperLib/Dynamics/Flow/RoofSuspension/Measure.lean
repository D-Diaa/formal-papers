module

public import PaperLib.Dynamics.Flow.RoofSuspension.Basic
public import PaperLib.Dynamics.Flow.SuspensionMeasure.Abramov

import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-!
# Borel Equivalence, Regular Invariant Measures, and Unique/Strict Ergodicity Equivalence

Measure-theoretic and ergodic classification for continuous positive-roof topological suspension
flows over compact Hausdorff Borel spaces `X` (without assuming second countability on `X`):
Borel isomorphism `Dynamics.specialPhaseEquivRoofSuspension`, pushforward suspension measure
`MeasureTheory.roofSuspensionMeasure`, regularity inheritance
`MeasureTheory.regular_roofSuspensionMeasure`, unconditional flow invariance, regular invariant
measure bijection `Dynamics.existsUnique_regular_baseMeasure_of_roofSuspension`, unique and
strict ergodicity equivalences, and concrete `[Nontrivial]` witnesses on `Bool`.

## Main declarations

- `Dynamics.specialPhaseEquivRoofSuspension`, `Dynamics.specialPhaseEquivRoofSuspension_def`,
  `Dynamics.specialPhaseEquivRoofSuspension_apply`,
  `Dynamics.specialPhaseEquivRoofSuspension_symm_mk`,
  `Dynamics.specialPhaseEquivRoofSuspension_specialSemiflowRestrict`
- `MeasureTheory.roofSuspensionMeasure`, `MeasureTheory.roofSuspensionMeasure_def`,
  `MeasureTheory.isProbabilityMeasure_roofSuspensionMeasure`,
  `MeasureTheory.isProbabilityMeasure_roofSuspensionMeasure_of_compact`,
  `MeasureTheory.roofSuspensionMeasure_eq_map_specialPhaseEquivRoofSuspension`,
  `MeasureTheory.roofSuspensionMeasure_injective`, `MeasureTheory.regular_roofSuspensionMeasure`
- `Dynamics.measurePreserving_roofSuspensionFlow_roofSuspensionMeasure`,
  `Dynamics.existsUnique_regular_baseMeasure_of_roofSuspension`,
  `Dynamics.isUniquelyErgodic_roofSuspensionFlow_iff`,
  `Dynamics.uniqueErgodicMeasure_roofSuspensionFlow`,
  `Dynamics.isStrictlyErgodic_roofSuspensionFlow_iff`
- `Dynamics.boolSwapHomeomorph`, `Dynamics.boolTwoStepRoof`,
  `Dynamics.nontrivial_roofSuspensionSpace_boolSwap`,
  `Dynamics.nontrivial_roofSuspensionSpace_boolRefl`,
  `Dynamics.isStrictlyErgodic_roofSuspensionFlow_boolSwap`,
  `Dynamics.not_isUniquelyErgodic_roofSuspensionFlow_boolRefl`,
  `Dynamics.not_isMinimalSet_univ_roofSuspensionFlow_boolRefl`
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

private lemma homeomorph_zpow_natCast {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (n : ℕ)
    (x : X) : (T ^ (n : ℤ)) x = T^[n] x := by
  induction n with | zero => simp | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, add_comm, zpow_add, zpow_one, Homeomorph.mul_apply, ih,
      Function.iterate_succ_apply']

/-! ### 6. Borel Equivalence with `SpecialPhaseSubtype` -/

namespace Dynamics

section BorelEquivalence

variable {X : Type*} [TopologicalSpace X]

private lemma isOpenEmbedding_roofSuspensionMk_interior (T : X ≃ₜ X) {f : X → ℝ}
    (hf : Continuous f) (hf_lo : ∃ ε > 0, ∀ y, ε ≤ f y) :
    IsOpenEmbedding (fun p : ↥{p : X × ℝ | 0 < p.2 ∧ p.2 < f p.1} ↦
      roofSuspensionMk T f p.1.1 p.1.2) := by
  have hopen : IsOpen {p : X × ℝ | 0 < p.2 ∧ p.2 < f p.1} :=
    (isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd (hf.comp continuous_fst))
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((continuous_roofSuspensionMk T f).comp continuous_subtype_val) ?_ ?_
  · intro p₁ p₂ hp; rcases hf_lo with ⟨ε, hε, hflo⟩
    exact Subtype.ext <| (existsUnique_rep_specialPhaseSpace T hε hflo
      (roofSuspensionMk T f p₁.1.1 p₁.1.2)).unique
      (y₁ := p₁.1) (y₂ := p₂.1) ⟨⟨p₁.2.1.le, p₁.2.2⟩, rfl⟩ ⟨⟨p₂.2.1.le, p₂.2.2⟩, hp.symm⟩
  · intro W hW
    have himg : (fun p : ↥{p : X × ℝ | 0 < p.2 ∧ p.2 < f p.1} ↦
          roofSuspensionMk T f p.1.1 p.1.2) '' W =
        Quotient.mk (roofSuspensionSetoid T f) '' (Subtype.val '' W) := by
      ext z; constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩
      · rintro ⟨q, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
    rw [himg]; exact isOpenMap_quotientMk_roofSuspension T hf _
      (hopen.isOpenEmbedding_subtypeVal.isOpenMap W hW)

variable [CompactSpace X] [T2Space X]

private lemma isClosedEmbedding_roofSuspensionMk_zero (T : X ≃ₜ X) {f : X → ℝ}
    (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    IsClosedEmbedding (fun x : X ↦ roofSuspensionMk T f x 0) := by
  obtain ⟨ε, hε, hflo⟩ := exists_pos_le_of_continuous_pos hf hf_pos
  have _ := t2Space_roofSuspensionSpace T hf hf_pos ⟨ε, hε, hflo⟩
  refine ((continuous_roofSuspensionMk T f).comp
    (continuous_id.prodMk continuous_const)).isClosedEmbedding ?_
  intro x₁ x₂ hx; exact congrArg Prod.fst <| (existsUnique_rep_specialPhaseSpace T hε hflo
    (roofSuspensionMk T f x₁ 0)).unique
    (y₁ := (x₁, 0)) (y₂ := (x₂, 0)) ⟨⟨le_rfl, hf_pos x₁⟩, rfl⟩ ⟨⟨le_rfl, hf_pos x₂⟩, hx.symm⟩

variable [MeasurableSpace X] [BorelSpace X]

/-- Borel isomorphism `Dynamics.SpecialPhaseSubtype f ≃ᵐ RoofSuspensionSpace T f` for arbitrary
compact Hausdorff Borel spaces `X` (without assuming second countability on `X`). -/
noncomputable def specialPhaseEquivRoofSuspension (T : X ≃ₜ X) (f : X → ℝ)
    (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    SpecialPhaseSubtype f ≃ᵐ RoofSuspensionSpace T f where
  toFun p := roofSuspensionMk T f p.1.1 p.1.2
  invFun z :=
    let h := exists_pos_le_of_continuous_pos hf hf_pos
    let hrep := existsUnique_rep_specialPhaseSpace T h.choose_spec.1 h.choose_spec.2 z
    ⟨hrep.choose, hrep.choose_spec.1.1⟩
  left_inv p := by
    dsimp only; let h := exists_pos_le_of_continuous_pos hf hf_pos
    exact Subtype.ext ((existsUnique_rep_specialPhaseSpace T h.choose_spec.1 h.choose_spec.2
      (roofSuspensionMk T f p.1.1 p.1.2)).choose_spec.2 p.1 ⟨p.2, rfl⟩).symm
  right_inv z := by
    dsimp only; let h := exists_pos_le_of_continuous_pos hf hf_pos
    exact (existsUnique_rep_specialPhaseSpace T h.choose_spec.1 h.choose_spec.2 z).choose_spec.1.2
  measurable_toFun := ((continuous_roofSuspensionMk T f).comp continuous_subtype_val).measurable
  measurable_invFun := by
    let Vint : Set (X × ℝ) := {p : X × ℝ | 0 < p.2 ∧ p.2 < f p.1}
    let jInt : ↥Vint → RoofSuspensionSpace T f := fun p ↦ roofSuspensionMk T f p.1.1 p.1.2
    let ι₀ : X → RoofSuspensionSpace T f := fun x ↦ roofSuspensionMk T f x 0
    have hembInt := (isOpenEmbedding_roofSuspensionMk_interior T hf
      (exists_pos_le_of_continuous_pos hf hf_pos)).measurableEmbedding
    have hemb₀ := (isClosedEmbedding_roofSuspensionMk_zero T hf hf_pos).measurableEmbedding
    let i₀ : X → SpecialPhaseSubtype f := fun x ↦ ⟨(x, 0), ⟨le_rfl, hf_pos x⟩⟩
    let iInt : ↥Vint → SpecialPhaseSubtype f := fun p ↦ ⟨p.1, ⟨p.2.1.le, p.2.2⟩⟩
    have hi₀ : Measurable i₀ :=
      (Continuous.subtype_mk (continuous_id.prodMk continuous_const) _).measurable
    have hiInt : Measurable iInt := (Continuous.subtype_mk continuous_subtype_val _).measurable
    intro S hS; let h := exists_pos_le_of_continuous_pos hf hf_pos
    let invFn : RoofSuspensionSpace T f → SpecialPhaseSubtype f := fun z ↦
      ⟨(existsUnique_rep_specialPhaseSpace T h.choose_spec.1 h.choose_spec.2 z).choose,
       (existsUnique_rep_specialPhaseSpace T h.choose_spec.1 h.choose_spec.2 z).choose_spec.1.1⟩
    have hpre : invFn ⁻¹' S = (ι₀ '' (i₀ ⁻¹' S)) ∪ (jInt '' (iInt ⁻¹' S)) := by
      ext z; simp only [mem_preimage, mem_union, mem_image, invFn]; refine ⟨fun hz ↦ ?_, ?_⟩
      · let r := existsUnique_rep_specialPhaseSpace T h.choose_spec.1 h.choose_spec.2 z
        rcases r.choose_spec.1.1 with ⟨hs0, hsf⟩
        rcases eq_or_lt_of_le hs0 with he | hp
        · exact Or.inl ⟨r.choose.1, by rwa [show i₀ r.choose.1 = ⟨r.choose, ⟨hs0, hsf⟩⟩ from
            Subtype.ext (Prod.ext rfl he)], by dsimp [ι₀]; rw [he]; exact r.choose_spec.1.2⟩
        · exact Or.inr ⟨⟨r.choose, ⟨hp, hsf⟩⟩, hz, r.choose_spec.1.2⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨p, hp, rfl⟩)
        · let r := existsUnique_rep_specialPhaseSpace T h.choose_spec.1 h.choose_spec.2 (ι₀ x)
          rwa [show (⟨r.choose, r.choose_spec.1.1⟩ : SpecialPhaseSubtype f) = i₀ x from
            Subtype.ext (r.choose_spec.2 (x, 0) ⟨⟨le_rfl, hf_pos x⟩, rfl⟩).symm]
        · let r := existsUnique_rep_specialPhaseSpace T h.choose_spec.1 h.choose_spec.2 (jInt p)
          rwa [show (⟨r.choose, r.choose_spec.1.1⟩ : SpecialPhaseSubtype f) = iInt p from
            Subtype.ext (r.choose_spec.2 p.1 ⟨⟨p.2.1.le, p.2.2⟩, rfl⟩).symm]
    change MeasurableSet (invFn ⁻¹' S); rw [hpre]
    exact (hemb₀.measurableSet_image.mpr (hi₀ hS)).union
      (hembInt.measurableSet_image.mpr (hiInt hS))

/-- Definitional unfolding of `Dynamics.specialPhaseEquivRoofSuspension`. -/
theorem specialPhaseEquivRoofSuspension_def (T : X ≃ₜ X) (f : X → ℝ) (hf : Continuous f)
    (hf_pos : ∀ x, 0 < f x) (p : SpecialPhaseSubtype f) :
    specialPhaseEquivRoofSuspension T f hf hf_pos p = roofSuspensionMk T f p.1.1 p.1.2 := by rfl

/-- Forward evaluation of `Dynamics.specialPhaseEquivRoofSuspension`. -/
@[simp, grind =]
theorem specialPhaseEquivRoofSuspension_apply (T : X ≃ₜ X) (f : X → ℝ) (hf : Continuous f)
    (hf_pos : ∀ x, 0 < f x) (p : SpecialPhaseSubtype f) :
    specialPhaseEquivRoofSuspension T f hf hf_pos p = roofSuspensionMk T f p.1.1 p.1.2 := by rfl

/-- Inverse evaluation of `Dynamics.specialPhaseEquivRoofSuspension` on `specialPhaseSpace f`. -/
@[simp, grind =]
theorem specialPhaseEquivRoofSuspension_symm_mk (T : X ≃ₜ X) (f : X → ℝ) (hf : Continuous f)
    (hf_pos : ∀ x, 0 < f x) {p : X × ℝ} (hp : p ∈ specialPhaseSpace f) :
    (specialPhaseEquivRoofSuspension T f hf hf_pos).symm (roofSuspensionMk T f p.1 p.2) =
      ⟨p, hp⟩ :=
  (specialPhaseEquivRoofSuspension T f hf hf_pos).symm_apply_apply ⟨p, hp⟩

/-- `Dynamics.specialPhaseEquivRoofSuspension` intertwines `Dynamics.specialSemiflowRestrict`
(`0 ≤ t`) with `Dynamics.roofSuspensionFlow`. -/
theorem specialPhaseEquivRoofSuspension_specialSemiflowRestrict (T : X ≃ₜ X) {f : X → ℝ}
    (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ y, ε ≤ f y)
    {t : ℝ} (ht : 0 ≤ t) (p : SpecialPhaseSubtype f) :
    specialPhaseEquivRoofSuspension T f hf hf_pos (specialSemiflowRestrict T hε hf_lo ht p) =
      roofSuspensionFlow T f hf t (specialPhaseEquivRoofSuspension T f hf hf_pos p) := by
  simp only [specialPhaseEquivRoofSuspension_apply, coe_specialSemiflowRestrict,
    specialSemiflow_fst, specialSemiflow_snd, roofSuspensionFlow_mk]
  set m := lapCount (⇑T) f p.1.1 (p.1.2 + t)
  rw [← _root_.homeomorph_zpow_natCast T m p.1.1, ← roofCocycle_natCast T f m p.1.1,
    roofSuspensionMk_sub_roofCocycle]

end BorelEquivalence

end Dynamics

/-! ### 7. Pushforward Roof Suspension Measure and Regularity -/

namespace MeasureTheory

section RoofSuspensionMeasure

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- Pushforward of `MeasureTheory.suspensionMeasure μ f` onto `Dynamics.RoofSuspensionSpace`. -/
@[expose] noncomputable def roofSuspensionMeasure (T : X ≃ₜ X) (μ : Measure X) (f : X → ℝ) :
    Measure (Dynamics.RoofSuspensionSpace T f) :=
  (suspensionMeasure μ f).map (fun p : X × ℝ ↦ Dynamics.roofSuspensionMk T f p.1 p.2)

/-- Definitional unfolding of `MeasureTheory.roofSuspensionMeasure`. -/
theorem roofSuspensionMeasure_def (T : X ≃ₜ X) (μ : Measure X) (f : X → ℝ) :
    roofSuspensionMeasure T μ f =
      (suspensionMeasure μ f).map (fun p : X × ℝ ↦ Dynamics.roofSuspensionMk T f p.1 p.2) := rfl

variable [BorelSpace X]

/-- `MeasureTheory.roofSuspensionMeasure T μ f` is a probability measure whenever `f` is
`μ`-integrable, nonnegative, and `0 < ∫ x, f x ∂μ`. -/
theorem isProbabilityMeasure_roofSuspensionMeasure (T : X ≃ₜ X) (μ : Measure X) {f : X → ℝ}
    (hf : Measurable f) (hf_int : Integrable f μ) (h_pos : 0 < ∫ x, f x ∂μ)
    (hf_nonneg : ∀ x, 0 ≤ f x) : IsProbabilityMeasure (roofSuspensionMeasure T μ f) := by
  have _ := isProbabilityMeasure_suspensionMeasure μ hf hf_int h_pos hf_nonneg
  have _ := (Dynamics.continuous_roofSuspensionMk T f).measurable
  rw [roofSuspensionMeasure_def]; infer_instance

private lemma integrable_and_integral_pos_of_compact [CompactSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    Integrable f μ ∧ 0 < ∫ x, f x ∂μ := by
  obtain ⟨ε, hε, hflo⟩ := Dynamics.exists_pos_le_of_continuous_pos hf hf_pos
  have hf_int : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  exact ⟨hf_int, hε.trans_le <|
    (by simp : ε = ∫ _x, ε ∂μ).trans_le (integral_mono (integrable_const ε) hf_int hflo)⟩

/-- On compact `X`, `MeasureTheory.roofSuspensionMeasure T μ f` is a probability measure for
every probability measure `μ` and continuous strictly positive roof `f`. -/
theorem isProbabilityMeasure_roofSuspensionMeasure_of_compact [CompactSpace X]
    (T : X ≃ₜ X) (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Continuous f)
    (hf_pos : ∀ x, 0 < f x) : IsProbabilityMeasure (roofSuspensionMeasure T μ f) :=
  let ⟨hf_int, hpos⟩ := integrable_and_integral_pos_of_compact μ hf hf_pos
  isProbabilityMeasure_roofSuspensionMeasure T μ hf.measurable hf_int hpos fun x ↦ (hf_pos x).le

/-- On compact Hausdorff `X`, `roofSuspensionMeasure T μ f` equals the pushforward of
`(suspensionMeasure μ f).comap Subtype.val` under `Dynamics.specialPhaseEquivRoofSuspension`. -/
theorem roofSuspensionMeasure_eq_map_specialPhaseEquivRoofSuspension [CompactSpace X] [T2Space X]
    (T : X ≃ₜ X) (μ : Measure X) {f : X → ℝ} (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    roofSuspensionMeasure T μ f =
      ((suspensionMeasure μ f).comap Subtype.val).map
        (Dynamics.specialPhaseEquivRoofSuspension T f hf hf_pos) := by
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_specialPhaseSpace hf.measurable)
  have hsupp : suspensionMeasure μ f (Dynamics.specialPhaseSpace f)ᶜ = 0 := by
    rw [suspensionMeasure_apply μ hf.measurable, Set.compl_inter_self, measure_empty, mul_zero]
  have hq : (fun p : X × ℝ ↦ Dynamics.roofSuspensionMk T f p.1 p.2) ∘
      (Subtype.val : Dynamics.SpecialPhaseSubtype f → X × ℝ) =
      ⇑(Dynamics.specialPhaseEquivRoofSuspension T f hf hf_pos) := funext fun p ↦ by
    rw [Function.comp_apply, Dynamics.specialPhaseEquivRoofSuspension_apply]
  rw [← hq, ← Measure.map_map (Dynamics.continuous_roofSuspensionMk T f).measurable
      measurable_subtype_coe, hemb.map_comap, Subtype.range_coe,
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp), roofSuspensionMeasure_def]

/-- Injectivity of `μ ↦ roofSuspensionMeasure T μ f` on compact Hausdorff Borel spaces `X`. -/
theorem roofSuspensionMeasure_injective [CompactSpace X] [T2Space X] (T : X ≃ₜ X) {f : X → ℝ}
    (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) {μ₁ μ₂ : Measure X}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (heq : roofSuspensionMeasure T μ₁ f = roofSuspensionMeasure T μ₂ f) : μ₁ = μ₂ := by
  obtain ⟨ε, hε, hflo⟩ := Dynamics.exists_pos_le_of_continuous_pos hf hf_pos
  have hf₁ : Integrable f μ₁ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  let e := Dynamics.specialPhaseEquivRoofSuspension T f hf hf_pos
  have hcomap := e.measurableEmbedding.map_injective
    ((roofSuspensionMeasure_eq_map_specialPhaseEquivRoofSuspension T μ₁ hf hf_pos).symm.trans
      (heq.trans (roofSuspensionMeasure_eq_map_specialPhaseEquivRoofSuspension T μ₂ hf hf_pos)))
  have hemb := MeasurableEmbedding.subtype_coe (measurableSet_specialPhaseSpace hf.measurable)
  have hsupp (ν : Measure X) : suspensionMeasure ν f (Dynamics.specialPhaseSpace f)ᶜ = 0 := by
    rw [suspensionMeasure_apply ν hf.measurable, Set.compl_inter_self, measure_empty, mul_zero]
  have hmap := congrArg (Measure.map Subtype.val) hcomap
  rw [hemb.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hsupp μ₁)),
    hemb.map_comap, Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (hsupp μ₂))]
    at hmap
  exact suspensionMeasure_injective hf.measurable hε hflo hf₁ hmap

private lemma regular_of_innerRegularWRT_isCompact_isOpen [T2Space X] {ν : Measure X}
    [IsFiniteMeasure ν] (hν : ν.InnerRegularWRT IsCompact IsOpen) : ν.Regular :=
  have hweak : ν.WeaklyRegular := Measure.InnerRegularWRT.weaklyRegular_of_finite ν
    fun _U hU r hr ↦ let ⟨K, hKU, hKc, hrK⟩ := hν hU r hr; ⟨K, hKU, hKc.isClosed, hrK⟩
  { outerRegular := hweak.outerRegular, innerRegular := hν }

private lemma prod_volume_open_exists_isCompact_lt [T2Space X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.Regular] {W : Set (X × ℝ)} (hW_open : IsOpen W)
    (hW_fin : (μ.prod volume) W ≠ ⊤) {r' : ℝ≥0∞} (hr' : r' < (μ.prod volume) W) :
    ∃ K : Set (X × ℝ), K ⊆ W ∧ IsCompact K ∧ r' < (μ.prod volume) K := by
  let Uopen (ab : ℚ × ℚ) : Set X :=
    ⋃ (A : Set X) (_ : IsOpen A) (_ : A ×ˢ Ioo (ab.1 : ℝ) (ab.2 : ℝ) ⊆ W), A
  have hUopen_open (ab : ℚ × ℚ) : IsOpen (Uopen ab) :=
    isOpen_iUnion fun _ ↦ isOpen_iUnion fun hA ↦ isOpen_iUnion fun _ ↦ hA
  have hUopen_sub (ab : ℚ × ℚ) : Uopen ab ×ˢ Ioo (ab.1 : ℝ) (ab.2 : ℝ) ⊆ W := by
    rintro ⟨x, s⟩ ⟨hx, hs⟩; simp only [Uopen, mem_iUnion] at hx
    rcases hx with ⟨A, _, hAW, hxA⟩; exact hAW ⟨hxA, hs⟩
  have hW_cov : W = ⋃ ab : ℚ × ℚ, Uopen ab ×ˢ Ioo (ab.1 : ℝ) (ab.2 : ℝ) := by
    refine Subset.antisymm (fun ⟨x, s⟩ hxs ↦ ?_) (iUnion_subset fun ab ↦ hUopen_sub ab)
    obtain ⟨A, J, hAo, hJo, hxA, hsJ, hAJW⟩ := isOpen_prod_iff.mp hW_open x s hxs
    obtain ⟨a, b, hab, habJ⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hJo.mem_nhds hsJ)
    obtain ⟨q₁, haq, hqs⟩ := exists_rat_btwn hab.1; obtain ⟨q₂, hsq, hqb⟩ := exists_rat_btwn hab.2
    exact mem_iUnion.mpr ⟨(q₁, q₂), ⟨mem_iUnion.mpr ⟨A, mem_iUnion.mpr ⟨hAo, mem_iUnion.mpr ⟨
      (prod_mono Subset.rfl fun t (ht : t ∈ Ioo (q₁ : ℝ) (q₂ : ℝ)) ↦
        habJ ⟨haq.trans ht.1, ht.2.trans hqb⟩).trans hAJW, hxA⟩⟩⟩, hqs, hsq⟩⟩
  obtain ⟨g, hg_surj⟩ := exists_surjective_nat (ℚ × ℚ)
  let rect (n : ℕ) := Uopen (g n) ×ˢ Ioo ((g n).1 : ℝ) ((g n).2 : ℝ)
  let Sn (N : ℕ) := ⋃ n ∈ Finset.range N, rect n
  have hW_nat : W = ⋃ N : ℕ, Sn N := by
    rw [hW_cov]; refine Subset.antisymm (iUnion_subset fun ab ↦ ?_)
      (iUnion_subset fun N ↦ iUnion₂_subset fun n _ ↦
        subset_iUnion (fun ab : ℚ × ℚ ↦ Uopen ab ×ˢ Ioo (ab.1 : ℝ) (ab.2 : ℝ)) (g n))
    obtain ⟨n, rfl⟩ := hg_surj ab; exact subset_iUnion_of_subset (n + 1)
      (subset_biUnion_of_mem (u := rect) (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  have hSn_mono : Monotone Sn := fun _ _ hmn ↦ biUnion_subset_biUnion_left (Finset.range_mono hmn)
  rw [hW_nat, hSn_mono.measure_iUnion] at hr'; obtain ⟨N, hN⟩ := lt_iSup_iff.mp hr'
  have hN_pos : 0 < N := by
    by_cases h0 : N = 0
    · subst h0; simp [Sn] at hN
    · exact Nat.pos_of_ne_zero h0
  let δ := (μ.prod volume) (Sn N) - r'; have hδ_pos : 0 < δ := tsub_pos_of_lt hN
  have hterm (n : ℕ) : ∃ K ⊆ Uopen (g n), ∃ L ⊆ Ioo ((g n).1 : ℝ) ((g n).2 : ℝ),
      IsCompact K ∧ IsCompact L ∧ (μ.prod volume) (rect n \ (K ×ˢ L)) < δ / (N : ℝ≥0∞) := by
    have hδ2N : δ / (2 * (N : ℝ≥0∞)) ≠ 0 :=
      (ENNReal.div_pos hδ_pos.ne' (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top N))).ne'
    let A := Uopen (g n); let J := Ioo (((g n).1 : ℝ)) (((g n).2 : ℝ))
    have hJ_top : volume J ≠ ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
    have hJ1 : volume J + 1 ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hJ_top, by norm_num⟩
    obtain ⟨K, hKA, hKc, hμK⟩ := (hUopen_open (g n)).measurableSet.exists_isCompact_sdiff_lt
      (measure_ne_top μ A) (ENNReal.div_pos hδ2N hJ1).ne'
    obtain ⟨L, hLJ, hLc, hvolL⟩ := isOpen_Ioo.measurableSet.exists_isCompact_sdiff_lt hJ_top hδ2N
    refine ⟨K, hKA, L, hLJ, hKc, hLc, ?_⟩
    have hdiff : rect n \ (K ×ˢ L) ⊆ ((A \ K) ×ˢ J) ∪ (A ×ˢ (J \ L)) := by
      rintro ⟨x, s⟩ ⟨⟨hxA, hsJ⟩, hnot⟩
      by_cases hxK : x ∈ K; · exact Or.inr ⟨hxA, hsJ, fun hsL ↦ hnot ⟨hxK, hsL⟩⟩
      · exact Or.inl ⟨⟨hxA, hxK⟩, hsJ⟩
    have h1 : (μ.prod volume) ((A \ K) ×ˢ J) < δ / (2 * (N : ℝ≥0∞)) := by
      rw [Measure.prod_prod]
      exact (mul_le_mul_right le_self_add (μ (A \ K))).trans_lt (ENNReal.mul_lt_of_lt_div hμK)
    have h2 : (μ.prod volume) (A ×ˢ (J \ L)) < δ / (2 * (N : ℝ≥0∞)) := by
      rw [Measure.prod_prod]
      calc μ A * volume (J \ L) ≤ 1 * volume (J \ L) := by
            gcongr; exact (measure_mono (subset_univ A)).trans_eq measure_univ
        _ < δ / (2 * (N : ℝ≥0∞)) := by simpa using hvolL
    calc (μ.prod volume) (rect n \ (K ×ˢ L))
        ≤ (μ.prod volume) ((A \ K) ×ˢ J) + (μ.prod volume) (A ×ˢ (J \ L)) :=
          (measure_mono hdiff).trans (measure_union_le _ _)
      _ < δ / (2 * (N : ℝ≥0∞)) + δ / (2 * (N : ℝ≥0∞)) := ENNReal.add_lt_add h1 h2
      _ = δ / (N : ℝ≥0∞) := by
          rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
            ← mul_assoc, mul_comm δ 2⁻¹, mul_assoc, ← two_mul, ← mul_assoc,
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, div_eq_mul_inv]
  choose K hKA L hLJ hKc hLc hKL_lt using hterm
  let K_all := ⋃ n ∈ Finset.range N, K n ×ˢ L n
  have hK_sub_Sn : K_all ⊆ Sn N := iUnion₂_mono fun n _ ↦ prod_mono (hKA n) (hLJ n)
  have hsum_lt : ∀ (m : ℕ), 0 < m →
      (∑ n ∈ Finset.range m, (μ.prod volume) (rect n \ (K n ×ˢ L n))) <
        (m : ℝ≥0∞) * (δ / (N : ℝ≥0∞)) := fun m hm ↦ by
    induction m with
    | zero => exact absurd hm (lt_irrefl 0)
    | succ m ih =>
      rcases m.eq_zero_or_pos with rfl | hm0
      · simpa using hKL_lt 0
      · rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        exact ENNReal.add_lt_add (ih hm0) (hKL_lt m)
  have hSn_diff_sub : Sn N \ K_all ⊆ ⋃ n ∈ Finset.range N, rect n \ (K n ×ˢ L n) := by
    rintro p ⟨hpSn, hpK⟩; obtain ⟨n, hn, hpn⟩ := mem_iUnion₂.mp hpSn
    exact mem_iUnion₂.mpr ⟨n, hn, hpn, fun hm ↦ hpK (mem_iUnion₂.mpr ⟨n, hn, hm⟩)⟩
  have hSn_diff_lt : (μ.prod volume) (Sn N \ K_all) < δ :=
    ((measure_mono hSn_diff_sub).trans (measure_biUnion_finset_le _ _)).trans_lt
      ((hsum_lt N hN_pos).trans_eq (ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hN_pos.ne')
        (ENNReal.natCast_ne_top N)))
  refine ⟨K_all, hK_sub_Sn.trans (hW_nat ▸ subset_iUnion Sn N),
    Finset.isCompact_biUnion (Finset.range N) fun n _ ↦ (hKc n).prod (hLc n), ?_⟩
  by_contra! hle; classical
  have hSn_top : (μ.prod volume) (Sn N) ≠ ⊤ :=
    ((measure_mono (hW_nat ▸ subset_iUnion Sn N)).trans_lt hW_fin.lt_top).ne
  have hlt1 : (μ.prod volume) (Sn N) < (μ.prod volume) K_all + δ :=
    ((measure_mono fun p hp ↦ if hpK : p ∈ K_all then Or.inl hpK else Or.inr ⟨hp, hpK⟩).trans
      (measure_union_le _ _)).trans_lt
      (ENNReal.add_lt_add_left (ne_top_of_le_ne_top hSn_top (measure_mono hK_sub_Sn)) hSn_diff_lt)
  have hadd : (μ.prod volume) K_all + δ ≤ r' + δ := by gcongr
  rw [add_comm r' δ, tsub_add_cancel_of_le hN.le] at hadd
  exact absurd (hlt1.trans_le hadd) (lt_irrefl _)

/-- On an arbitrary compact Hausdorff Borel space `X`, `MeasureTheory.roofSuspensionMeasure T μ f`
inherits regularity (`Measure.Regular`) from `μ.Regular` without second countability on `X`. -/
theorem regular_roofSuspensionMeasure [CompactSpace X] [T2Space X] (T : X ≃ₜ X)
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.Regular] {f : X → ℝ} (hf : Continuous f)
    (hf_pos : ∀ x, 0 < f x) : (roofSuspensionMeasure T μ f).Regular := by
  let ν := roofSuspensionMeasure T μ f
  have _ := Dynamics.compactSpace_roofSuspensionSpace T hf hf_pos
  have _ := Dynamics.t2Space_roofSuspensionSpace T hf hf_pos
    (Dynamics.exists_pos_le_of_continuous_pos hf hf_pos)
  have _ := isProbabilityMeasure_roofSuspensionMeasure_of_compact T μ hf hf_pos
  obtain ⟨hf_int, hI_pos⟩ := integrable_and_integral_pos_of_compact μ hf hf_pos
  let c := ENNReal.ofReal (∫ x, f x ∂μ)⁻¹
  have hc_pos : 0 < c := ENNReal.ofReal_pos.mpr (inv_pos.mpr hI_pos)
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  let q : X × ℝ → Dynamics.RoofSuspensionSpace T f := fun p ↦ Dynamics.roofSuspensionMk T f p.1 p.2
  refine regular_of_innerRegularWRT_isCompact_isOpen fun U hU r hr ↦ ?_
  let Vint : Set (X × ℝ) := {p : X × ℝ | 0 < p.2 ∧ p.2 < f p.1}
  let W : Set (X × ℝ) := q ⁻¹' U ∩ Vint
  have hW_open : IsOpen W := (hU.preimage (Dynamics.continuous_roofSuspensionMk T f)).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_snd (hf.comp continuous_fst)))
  have hprod_eq : (μ.prod volume) (q ⁻¹' U ∩ Dynamics.specialPhaseSpace f) = (μ.prod volume) W := by
    have hsub : q ⁻¹' U ∩ Dynamics.specialPhaseSpace f ⊆ W ∪ (Set.univ ×ˢ {(0 : ℝ)}) := by
      rintro ⟨x, s⟩ ⟨hU', hs0, hsf⟩
      rcases eq_or_lt_of_le hs0 with rfl | hp
      · exact Or.inr ⟨trivial, rfl⟩
      · exact Or.inl ⟨hU', hp, hsf⟩
    have hzero : (μ.prod volume) (Set.univ ×ˢ {(0 : ℝ)}) = 0 := by
      rw [Measure.prod_prod, Real.volume_singleton, mul_zero]
    exact le_antisymm (((measure_mono hsub).trans (measure_union_le _ _)).trans_eq
      (by rw [hzero, add_zero])) (measure_mono fun p ⟨h1, h2⟩ ↦ ⟨h1, h2.1.le, h2.2⟩)
  have hνU : ν U = c * (μ.prod volume) W := by
    dsimp only [ν]; rw [roofSuspensionMeasure_def,
      Measure.map_apply (Dynamics.continuous_roofSuspensionMk T f).measurable hU.measurableSet,
      suspensionMeasure_apply μ hf.measurable, hprod_eq]
  have hW_sub : W ⊆ Dynamics.specialPhaseSpace f := fun p hp ↦ ⟨hp.2.1.le, hp.2.2⟩
  have hW_fin : (μ.prod volume) W ≠ ⊤ := ((measure_mono hW_sub).trans_lt (by
    rw [prod_volume_specialPhaseSpace μ hf.measurable]
    exact lt_of_le_of_lt (lintegral_mono fun x ↦ (ENNReal.ofReal_le_ofReal
      (le_abs_self (f x))).trans_eq (ofReal_norm (f x))) hf_int.2)).ne
  obtain ⟨K, hKW, hK_cpt, hK_gt⟩ := prod_volume_open_exists_isCompact_lt hW_open hW_fin
    (ENNReal.div_lt_of_lt_mul' (hνU ▸ hr))
  have hsub_qK : K ⊆ q ⁻¹' (q '' K) ∩ Dynamics.specialPhaseSpace f := fun p hp ↦
    ⟨subset_preimage_image q K hp, ⟨(hKW hp).2.1.le, (hKW hp).2.2⟩⟩
  refine ⟨q '' K, fun _ ⟨p, hpK, hpq⟩ ↦ hpq ▸ (hKW hpK).1,
    hK_cpt.image (Dynamics.continuous_roofSuspensionMk T f), ?_⟩
  calc r < c * (μ.prod volume) K := by
        have := ENNReal.mul_lt_mul_right hc_pos.ne' hc_top hK_gt
        rwa [ENNReal.mul_div_cancel hc_pos.ne' hc_top] at this
    _ ≤ c * (μ.prod volume) (q ⁻¹' (q '' K) ∩ Dynamics.specialPhaseSpace f) := by gcongr
    _ = ν (q '' K) := by
        dsimp only [ν]; rw [roofSuspensionMeasure_def, Measure.map_apply
          (Dynamics.continuous_roofSuspensionMk T f).measurable (hK_cpt.image
            (Dynamics.continuous_roofSuspensionMk T f)).isClosed.measurableSet,
          suspensionMeasure_apply μ hf.measurable]

end RoofSuspensionMeasure

end MeasureTheory

/-! ### 8. Measure Preservation, Regular Bijection, and Unique/Strict Ergodicity -/

namespace Dynamics

section SuspensionErgodicClassification

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Unconditional flow invariance of `MeasureTheory.roofSuspensionMeasure T μ f` under
`Dynamics.roofSuspensionFlow T f hf` for all `t : ℝ`. -/
theorem measurePreserving_roofSuspensionFlow_roofSuspensionMeasure (T : X ≃ₜ X)
    {μ : Measure X} (hT : MeasurePreserving T μ μ) {f : X → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) (hf_lo : ∀ y, ε ≤ f y) (t : ℝ) :
    MeasurePreserving (roofSuspensionFlow T f hf t)
      (MeasureTheory.roofSuspensionMeasure T μ f)
      (MeasureTheory.roofSuspensionMeasure T μ f) := by
  let q : X × ℝ → RoofSuspensionSpace T f := fun p ↦ roofSuspensionMk T f p.1 p.2
  have hq_m : Measurable q := (continuous_roofSuspensionMk T f).measurable
  have hnonneg {s : ℝ} (hs : 0 ≤ s) : MeasurePreserving (roofSuspensionFlow T f hf s)
      (MeasureTheory.roofSuspensionMeasure T μ f) (MeasureTheory.roofSuspensionMeasure T μ f) := by
    have hφ_m := ((roofSuspensionFlow T f hf).continuous_toFun s).measurable
    refine ⟨hφ_m, ?_⟩
    have hcomm : roofSuspensionFlow T f hf s ∘ q = q ∘ specialSemiflow (⇑T) f s := by
      ext p; simp only [Function.comp_apply, q, roofSuspensionFlow_mk, specialSemiflow_fst,
        specialSemiflow_snd]
      set m := lapCount (⇑T) f p.1 (p.2 + s)
      rw [← _root_.homeomorph_zpow_natCast T m p.1, ← roofCocycle_natCast T f m p.1,
        roofSuspensionMk_sub_roofCocycle]
    rw [MeasureTheory.roofSuspensionMeasure_def, Measure.map_map hφ_m hq_m, hcomm,
      ← Measure.map_map hq_m (measurable_specialSemiflow hT.measurable hf.measurable hε hf_lo s),
      (measurePreserving_specialSemiflow_suspensionMeasure hT hf.measurable hε hf_lo hs).map_eq]
  by_cases ht : 0 ≤ t
  · exact hnonneg ht
  · have hneg := hnonneg (show 0 ≤ -t by linarith)
    have hφ_m := ((roofSuspensionFlow T f hf).continuous_toFun t).measurable
    refine ⟨hφ_m, ?_⟩
    have hinv : roofSuspensionFlow T f hf t ∘ roofSuspensionFlow T f hf (-t) = id := by
      ext z; rw [Function.comp_apply, ← (roofSuspensionFlow T f hf).map_add, add_neg_cancel,
        _root_.Flow.map_zero, id_eq]
    nth_rw 1 [← hneg.map_eq]
    rw [Measure.map_map hφ_m ((roofSuspensionFlow T f hf).continuous_toFun (-t)).measurable,
      hinv, Measure.map_id]

variable [CompactSpace X] [T2Space X]

private lemma existsUnique_baseMeasure_of_roofSuspension (T : X ≃ₜ X) {f : X → ℝ}
    (hf : Continuous f) (hf_pos : ∀ x, 0 < f x)
    {ν : Measure (RoofSuspensionSpace T f)} [IsProbabilityMeasure ν]
    (hν_inv : ∀ t : ℝ, MeasurePreserving (roofSuspensionFlow T f hf t) ν ν) :
    ∃! μ : Measure X, IsProbabilityMeasure μ ∧ MeasurePreserving T μ μ ∧
      ν = MeasureTheory.roofSuspensionMeasure T μ f := by
  obtain ⟨ε, hε, hflo⟩ := exists_pos_le_of_continuous_pos hf hf_pos
  let e := specialPhaseEquivRoofSuspension T f hf hf_pos
  let νsp : Measure (SpecialPhaseSubtype f) := ν.map e.symm
  let νprod : Measure (X × ℝ) := νsp.map Subtype.val
  have _ : IsProbabilityMeasure νsp := inferInstance
  have _ : IsProbabilityMeasure νprod := inferInstance
  have hsupp : νprod (specialPhaseSpace f)ᶜ = 0 := by
    rw [Measure.map_apply measurable_subtype_coe
      (measurableSet_specialPhaseSpace hf.measurable).compl,
      show (Subtype.val : SpecialPhaseSubtype f → X × ℝ) ⁻¹' (specialPhaseSpace f)ᶜ = ∅ from
        eq_empty_iff_forall_notMem.mpr fun p hp ↦ hp p.2, measure_empty]
  have hνprod_inv (t : ℝ) (ht : 0 ≤ t) :
      MeasurePreserving (specialSemiflow (⇑T) f t) νprod νprod := by
    refine ⟨measurable_specialSemiflow T.continuous.measurable hf.measurable hε hflo t, ?_⟩
    have hcomm1 : specialSemiflow (⇑T) f t ∘ Subtype.val =
        Subtype.val ∘ specialSemiflowRestrict (⇑T) hε hflo ht := rfl
    have hcomm2 : specialSemiflowRestrict (⇑T) hε hflo ht ∘ e.symm =
        e.symm ∘ roofSuspensionFlow T f hf t := by
      funext z; apply e.injective
      rw [Function.comp_apply, Function.comp_apply, e.apply_symm_apply,
        specialPhaseEquivRoofSuspension_specialSemiflowRestrict T hf hf_pos hε hflo ht,
        e.apply_symm_apply]
    have hm_sp :=
      measurable_specialSemiflowRestrict T.continuous.measurable hf.measurable hε hflo ht
    have hm_sf := measurable_specialSemiflow T.continuous.measurable hf.measurable hε hflo t
    rw [Measure.map_map hm_sf measurable_subtype_coe, hcomm1,
      ← Measure.map_map measurable_subtype_coe hm_sp, Measure.map_map hm_sp e.symm.measurable,
      hcomm2, ← Measure.map_map e.symm.measurable
        ((roofSuspensionFlow T f hf).continuous_toFun t).measurable, (hν_inv t).map_eq]
  obtain ⟨μ, ⟨hμ_prob, hT_mp, _, hνprod_eq⟩, _⟩ :=
    existsUnique_baseMeasure_of_measurePreserving_specialSemiflow
      T.continuous.measurable hf.measurable hε hflo hsupp hνprod_inv
  have hν_eq : ν = MeasureTheory.roofSuspensionMeasure T μ f := by
    let q : X × ℝ → RoofSuspensionSpace T f := fun p ↦ roofSuspensionMk T f p.1 p.2
    have hq : q ∘ (Subtype.val : SpecialPhaseSubtype f → X × ℝ) = ⇑e := funext fun p ↦ by
      rw [Function.comp_apply, specialPhaseEquivRoofSuspension_apply]
    rw [← Measure.map_id (μ := ν), ← e.self_comp_symm,
      ← Measure.map_map e.measurable e.symm.measurable, ← hq,
      ← Measure.map_map (continuous_roofSuspensionMk T f).measurable measurable_subtype_coe,
      show (ν.map e.symm).map Subtype.val = νprod from rfl, hνprod_eq,
      MeasureTheory.roofSuspensionMeasure_def]
  exact ⟨μ, ⟨hμ_prob, hT_mp, hν_eq⟩, fun μ' ⟨hμ'_prob, _, hν'_eq⟩ ↦
    MeasureTheory.roofSuspensionMeasure_injective T hf hf_pos (hν'_eq.symm.trans hν_eq)⟩

/-- **Bijection of regular invariant Borel probability measures** for arbitrary compact Hausdorff
Borel spaces `X` (without assuming second countability on `X`). -/
theorem existsUnique_regular_baseMeasure_of_roofSuspension (T : X ≃ₜ X) {f : X → ℝ}
    (hf : Continuous f) (hf_pos : ∀ x, 0 < f x)
    {ν : Measure (RoofSuspensionSpace T f)} [IsProbabilityMeasure ν] [ν.Regular]
    (hν_inv : ∀ t : ℝ, MeasurePreserving (roofSuspensionFlow T f hf t) ν ν) :
    ∃! μ : Measure X, IsProbabilityMeasure μ ∧ μ.Regular ∧ MeasurePreserving T μ μ ∧
      ν = MeasureTheory.roofSuspensionMeasure T μ f := by
  obtain ⟨μ, ⟨hμ_prob, hT_mp, hν_eq⟩, huniq⟩ :=
    existsUnique_baseMeasure_of_roofSuspension T hf hf_pos hν_inv
  have _ := compactSpace_roofSuspensionSpace T hf hf_pos
  obtain ⟨ε, hε, hflo⟩ := exists_pos_le_of_continuous_pos hf hf_pos
  have _ := t2Space_roofSuspensionSpace T hf hf_pos ⟨ε, hε, hflo⟩
  obtain ⟨_, hI_pos⟩ := MeasureTheory.integrable_and_integral_pos_of_compact μ hf hf_pos
  let c := ENNReal.ofReal (∫ x, f x ∂μ)⁻¹ * ENNReal.ofReal ε
  have hc_pos : 0 < c := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr hI_pos)).ne'
    (ENNReal.ofReal_pos.mpr hε).ne'
  have hc_top : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  let q : X × ℝ → RoofSuspensionSpace T f := fun p ↦ roofSuspensionMk T f p.1 p.2
  have hμ_inner : μ.InnerRegularWRT IsCompact IsOpen := by
    intro U hU r hr
    let SU := U ×ˢ Ioo 0 ε
    have hSU_sub : SU ⊆ specialPhaseSpace f := fun p ⟨_, h1, h2⟩ ↦ ⟨h1.le, h2.trans_le (hflo p.1)⟩
    let WU := q '' SU
    have hWU_open : IsOpen WU := isOpenMap_quotientMk_roofSuspension T hf SU (hU.prod isOpen_Ioo)
    have hq_pre_SU : q ⁻¹' WU ∩ specialPhaseSpace f = SU := by
      ext p; refine ⟨fun ⟨⟨p', hp'SU, hp'eq⟩, hp⟩ ↦ ?_,
        fun hp ↦ ⟨subset_preimage_image q SU hp, hSU_sub hp⟩⟩
      rwa [(existsUnique_rep_specialPhaseSpace T hε hflo (q p)).unique
        ⟨hp, rfl⟩ ⟨hSU_sub hp'SU, hp'eq⟩]
    have hνWU : ν WU = c * μ U := by
      rw [hν_eq, MeasureTheory.roofSuspensionMeasure_def,
        Measure.map_apply (continuous_roofSuspensionMk T f).measurable hWU_open.measurableSet,
        suspensionMeasure_apply μ hf.measurable, hq_pre_SU, Measure.prod_prod, Real.volume_Ioo,
        sub_zero]; dsimp only [c]; ring
    obtain ⟨Ktilde, hKW, hKtilde_cpt, hKtilde_lt⟩ := hWU_open.exists_lt_isCompact
      (hνWU ▸ ENNReal.mul_lt_mul_right hc_pos.ne' hc_top hr)
    let Vint : Set (X × ℝ) := {p : X × ℝ | 0 < p.2 ∧ p.2 < f p.1}
    let jInt : ↥Vint → RoofSuspensionSpace T f := fun p ↦ q p.1
    have hjInt_emb := isOpenEmbedding_roofSuspensionMk_interior T hf ⟨ε, hε, hflo⟩
    have hSU_Vint : SU ⊆ Vint := fun p ⟨_, h1, h2⟩ ↦ ⟨h1, h2.trans_le (hflo p.1)⟩
    let K : Set X := (fun p : ↥Vint ↦ p.1.1) '' (jInt ⁻¹' Ktilde)
    have hK_cpt : IsCompact K := (hjInt_emb.isInducing.isCompact_preimage' hKtilde_cpt
      fun z hz ↦ let ⟨p, hpSU, hpq⟩ := hKW hz; ⟨⟨p, hSU_Vint hpSU⟩, hpq⟩).image
        (continuous_fst.comp continuous_subtype_val)
    have hK_sub_U : K ⊆ U := by
      rintro _ ⟨p, hp, rfl⟩; obtain ⟨p', hp'SU, hp'eq⟩ := hKW hp
      rw [← (existsUnique_rep_specialPhaseSpace T hε hflo (q p.1)).unique
        ⟨⟨p.2.1.le, p.2.2⟩, rfl⟩ ⟨hSU_sub hp'SU, hp'eq⟩] at hp'SU; exact hp'SU.1
    have hνK_le : ν Ktilde ≤ c * μ K := by
      rw [hν_eq, MeasureTheory.roofSuspensionMeasure_def,
        Measure.map_apply (continuous_roofSuspensionMk T f).measurable
          hKtilde_cpt.isClosed.measurableSet, suspensionMeasure_apply μ hf.measurable]
      calc ENNReal.ofReal (∫ x, f x ∂μ)⁻¹ * (μ.prod volume) (q ⁻¹' Ktilde ∩ specialPhaseSpace f)
          ≤ ENNReal.ofReal (∫ x, f x ∂μ)⁻¹ * (μ.prod volume) (K ×ˢ Ioo 0 ε) := by
            gcongr; rintro p ⟨hpK, hp_sp⟩; obtain ⟨p', hp'SU, hp'eq⟩ := hKW hpK
            rw [← (existsUnique_rep_specialPhaseSpace T hε hflo (q p)).unique
              ⟨hp_sp, rfl⟩ ⟨hSU_sub hp'SU, hp'eq⟩] at hp'SU
            exact ⟨⟨⟨p, hSU_Vint hp'SU⟩, hpK, rfl⟩, hp'SU.2⟩
        _ = c * μ K := by rw [Measure.prod_prod, Real.volume_Ioo, sub_zero]; dsimp only [c]; ring
    exact ⟨K, hK_sub_U, hK_cpt,
      (ENNReal.mul_lt_mul_iff_right hc_pos.ne' hc_top).mp (hKtilde_lt.trans_le hνK_le)⟩
  exact ⟨μ, ⟨hμ_prob, MeasureTheory.regular_of_innerRegularWRT_isCompact_isOpen hμ_inner,
    hT_mp, hν_eq⟩, fun μ' ⟨hμ'_prob, _, hT'_mp, hν'_eq⟩ ↦ huniq μ' ⟨hμ'_prob, hT'_mp, hν'_eq⟩⟩

/-- **Unique ergodicity equivalence** for continuous positive-roof suspensions over `T`. -/
theorem isUniquelyErgodic_roofSuspensionFlow_iff (T : X ≃ₜ X) {f : X → ℝ}
    (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    (roofSuspensionFlow T f hf).IsUniquelyErgodic ↔ IsUniquelyErgodic (⇑T) := by
  obtain ⟨ε, hε, hflo⟩ := exists_pos_le_of_continuous_pos hf hf_pos
  constructor
  · rintro ⟨ν, ⟨hν_inv, hν_prob⟩, hν_uniq⟩; have _ := hν_prob
    obtain ⟨μ, ⟨hμ_prob, hT_mp, hν_eq⟩, _⟩ :=
      existsUnique_baseMeasure_of_roofSuspension T hf hf_pos hν_inv
    refine ⟨μ, ⟨hT_mp, hμ_prob⟩, fun μ' ⟨hT'_mp, hμ'_prob⟩ ↦ ?_⟩
    have _ := hμ'_prob
    have _ := MeasureTheory.isProbabilityMeasure_roofSuspensionMeasure_of_compact T μ' hf hf_pos
    exact MeasureTheory.roofSuspensionMeasure_injective T hf hf_pos
      ((hν_uniq (MeasureTheory.roofSuspensionMeasure T μ' f)
        ⟨measurePreserving_roofSuspensionFlow_roofSuspensionMeasure T hT'_mp hf hε hflo,
          inferInstance⟩).trans hν_eq)
  · rintro ⟨μ, ⟨hT_mp, hμ_prob⟩, hμ_uniq⟩; have _ := hμ_prob
    refine ⟨MeasureTheory.roofSuspensionMeasure T μ f,
      ⟨measurePreserving_roofSuspensionFlow_roofSuspensionMeasure T hT_mp hf hε hflo,
        MeasureTheory.isProbabilityMeasure_roofSuspensionMeasure_of_compact T μ hf hf_pos⟩,
      fun ν ⟨hν_inv, hν_prob⟩ ↦ ?_⟩
    have _ := hν_prob
    obtain ⟨μ', ⟨hμ'_prob, hT'_mp, hν_eq⟩, _⟩ :=
      existsUnique_baseMeasure_of_roofSuspension T hf hf_pos hν_inv
    rwa [hμ_uniq μ' ⟨hT'_mp, hμ'_prob⟩] at hν_eq

/-- Identification of the unique invariant probability measure of a uniquely ergodic positive-roof
suspension flow as `MeasureTheory.roofSuspensionMeasure T hT.uniqueErgodicMeasure f`. -/
theorem uniqueErgodicMeasure_roofSuspensionFlow (T : X ≃ₜ X) {f : X → ℝ}
    (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) (hT : IsUniquelyErgodic (⇑T)) :
    ((isUniquelyErgodic_roofSuspensionFlow_iff T hf hf_pos).mpr hT).uniqueErgodicMeasure =
      MeasureTheory.roofSuspensionMeasure T hT.uniqueErgodicMeasure f := by
  obtain ⟨ε, hε, hflo⟩ := exists_pos_le_of_continuous_pos hf hf_pos
  have _ := hT.isProbabilityMeasure_uniqueErgodicMeasure
  have _ := MeasureTheory.isProbabilityMeasure_roofSuspensionMeasure_of_compact T
    hT.uniqueErgodicMeasure hf hf_pos
  exact (((isUniquelyErgodic_roofSuspensionFlow_iff T hf hf_pos).mpr hT).eq_uniqueErgodicMeasure
    (measurePreserving_roofSuspensionFlow_roofSuspensionMeasure T
      hT.measurePreserving_uniqueErgodicMeasure hf hε hflo) inferInstance).symm

/-- **Strict ergodicity equivalence** for continuous positive-roof suspensions over `T`. -/
theorem isStrictlyErgodic_roofSuspensionFlow_iff (T : X ≃ₜ X) {f : X → ℝ}
    (hf : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    (roofSuspensionFlow T f hf).IsStrictlyErgodic ↔ IsStrictlyErgodic (⇑T) := by
  rw [_root_.Flow.isStrictlyErgodic_iff, isStrictlyErgodic_iff,
    isMinimalSet_univ_roofSuspensionFlow_iff T hf hf_pos,
    isUniquelyErgodic_roofSuspensionFlow_iff T hf hf_pos]
  exact ⟨fun ⟨hmin, hue⟩ ↦ ⟨T.continuous, hmin, hue⟩, fun ⟨_, hmin, hue⟩ ↦ ⟨hmin, hue⟩⟩

end SuspensionErgodicClassification

/-! ### 9. Concrete `[Nontrivial]` Witnesses on `Bool` -/

section Witnesses

/-- The swap homeomorphism `b ↦ !b` on `Bool`. -/
@[expose] def boolSwapHomeomorph : Bool ≃ₜ Bool :=
  Equiv.toHomeomorphOfDiscrete (Equiv.swap false true)

/-- Definitional unfolding of `Dynamics.boolSwapHomeomorph`. -/
theorem boolSwapHomeomorph_def :
    boolSwapHomeomorph = Equiv.toHomeomorphOfDiscrete (Equiv.swap false true) := rfl

/-- Evaluation of `Dynamics.boolSwapHomeomorph`. -/
@[simp, grind =] theorem boolSwapHomeomorph_apply (b : Bool) : boolSwapHomeomorph b = !b := by
  cases b <;> rfl

/-- Non-constant positive roof function on `Bool` taking values `1` at `true` and `2` at `false`. -/
@[expose] def boolTwoStepRoof (b : Bool) : ℝ := if b then 1 else 2

/-- Definitional unfolding of `Dynamics.boolTwoStepRoof`. -/
theorem boolTwoStepRoof_def (b : Bool) : boolTwoStepRoof b = if b then 1 else 2 := rfl

/-- Evaluation of `Dynamics.boolTwoStepRoof` at `true`. -/
@[simp, grind =] theorem boolTwoStepRoof_true : boolTwoStepRoof true = 1 := rfl

/-- Evaluation of `Dynamics.boolTwoStepRoof` at `false`. -/
@[simp, grind =] theorem boolTwoStepRoof_false : boolTwoStepRoof false = 2 := rfl

private lemma boolTwoStepRoof_pos (b : Bool) : 0 < boolTwoStepRoof b := by cases b <;> norm_num

private lemma one_le_boolTwoStepRoof (b : Bool) : (1 : ℝ) ≤ boolTwoStepRoof b := by
  cases b <;> norm_num

/-- `RoofSuspensionSpace boolSwapHomeomorph boolTwoStepRoof` is nontrivial. -/
theorem nontrivial_roofSuspensionSpace_boolSwap :
    Nontrivial (RoofSuspensionSpace boolSwapHomeomorph boolTwoStepRoof) := by
  refine ⟨roofSuspensionMk boolSwapHomeomorph boolTwoStepRoof false 0,
    roofSuspensionMk boolSwapHomeomorph boolTwoStepRoof false 1, fun heq ↦ ?_⟩
  have huniq := (existsUnique_rep_specialPhaseSpace boolSwapHomeomorph zero_lt_one
    one_le_boolTwoStepRoof (roofSuspensionMk boolSwapHomeomorph boolTwoStepRoof false 0)).unique
    (y₁ := (false, 0)) (y₂ := (false, 1))
    ⟨by simp [mem_specialPhaseSpace_iff], rfl⟩ ⟨by simp [mem_specialPhaseSpace_iff], heq.symm⟩
  norm_num at huniq

/-- `RoofSuspensionSpace (Homeomorph.refl Bool) boolTwoStepRoof` is nontrivial. -/
theorem nontrivial_roofSuspensionSpace_boolRefl :
    Nontrivial (RoofSuspensionSpace (Homeomorph.refl Bool) boolTwoStepRoof) := by
  refine ⟨roofSuspensionMk (Homeomorph.refl Bool) boolTwoStepRoof false 0,
    roofSuspensionMk (Homeomorph.refl Bool) boolTwoStepRoof true 0, fun heq ↦ ?_⟩
  exact Bool.false_ne_true (congrArg Prod.fst <|
    (existsUnique_rep_specialPhaseSpace (Homeomorph.refl Bool) zero_lt_one one_le_boolTwoStepRoof
      (roofSuspensionMk (Homeomorph.refl Bool) boolTwoStepRoof false 0)).unique
      (y₁ := (false, 0)) (y₂ := (true, 0))
      ⟨by simp [mem_specialPhaseSpace_iff], rfl⟩ ⟨by simp [mem_specialPhaseSpace_iff], heq.symm⟩)

/-- Positive `[Nontrivial]` witness: non-constant roof suspension over `boolSwapHomeomorph` is
strictly ergodic. -/
theorem isStrictlyErgodic_roofSuspensionFlow_boolSwap :
    (roofSuspensionFlow boolSwapHomeomorph boolTwoStepRoof
      continuous_of_discreteTopology).IsStrictlyErgodic := by
  rw [isStrictlyErgodic_roofSuspensionFlow_iff boolSwapHomeomorph continuous_of_discreteTopology
    boolTwoStepRoof_pos]
  have hmin : IsMinimalSubset (⇑boolSwapHomeomorph) (Set.univ : Set Bool) := by
    rw [isMinimalSubset_iff]; refine ⟨univ_nonempty, isClosed_univ, mapsTo_univ _ _,
      fun M _ ⟨b, hbM⟩ _ hMmap ↦ Subset.antisymm (subset_univ _) fun c _ ↦ ?_⟩
    have hnb : (!b) ∈ M := by simpa only [boolSwapHomeomorph_apply] using hMmap hbM
    cases b <;> cases c <;> simp only [Bool.not_false, Bool.not_true] at hnb <;> assumption
  have hmp : MeasurePreserving boolSwapHomeomorph boolUniformMeasure boolUniformMeasure := by
    refine ⟨measurable_from_top, Measure.ext fun s _ ↦ ?_⟩
    rw [Measure.map_apply measurable_from_top .of_discrete, boolUniformMeasure_def, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul]; congr 1
    rw [← lintegral_indicator_one .of_discrete, ← lintegral_indicator_one .of_discrete,
      lintegral_count, lintegral_count, tsum_fintype, tsum_fintype, Fintype.sum_bool,
      Fintype.sum_bool, add_comm]
    by_cases ht : true ∈ s <;> by_cases hf : false ∈ s <;> simp [Set.indicator, ht, hf]
  have _ := isProbabilityMeasure_boolUniformMeasure
  refine ⟨continuous_of_discreteTopology, hmin, boolUniformMeasure, ⟨hmp, inferInstance⟩,
    fun μ ⟨hμ_mp, hμ_prob⟩ ↦ ?_⟩
  have _ := hμ_prob
  have hft : μ {false} = μ {true} := (hμ_mp.measure_preimage
    (MeasurableSet.singleton false).nullMeasurableSet).symm.trans (by
      rw [show (⇑boolSwapHomeomorph) ⁻¹' ({false} : Set Bool) = {true} by ext b; cases b <;> simp])
  have hsum : μ {false} + μ {true} = 1 := by
    rw [← measure_union (by simp : Disjoint ({false} : Set Bool) {true}) .of_discrete,
      show ({false} : Set Bool) ∪ {true} = Set.univ by ext b; cases b <;> simp, measure_univ]
  have hhalf : μ {false} = 2⁻¹ := by
    rw [← hft, ← two_mul] at hsum
    calc μ {false} = 2⁻¹ * (2 * μ {false}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ = 2⁻¹ := by rw [hsum, mul_one]
  ext s _; by_cases hf : false ∈ s <;> by_cases ht : true ∈ s
  · rw [show s = Set.univ by ext b; cases b <;> simp [hf, ht], measure_univ, measure_univ]
  · rw [show s = {false} by ext b; cases b <;> simp [hf, ht], hhalf, boolUniformMeasure_singleton]
  · rw [show s = {true} by ext b; cases b <;> simp [hf, ht], ← hft, hhalf,
      boolUniformMeasure_singleton]
  · rw [show s = ∅ by ext b; cases b <;> simp [hf, ht], measure_empty, measure_empty]

/-- Negative `[Nontrivial]` witness: roof suspension flow over `Homeomorph.refl Bool` is not
uniquely ergodic. -/
theorem not_isUniquelyErgodic_roofSuspensionFlow_boolRefl :
    ¬ (roofSuspensionFlow (Homeomorph.refl Bool) boolTwoStepRoof
      continuous_of_discreteTopology).IsUniquelyErgodic := by
  rw [isUniquelyErgodic_roofSuspensionFlow_iff (Homeomorph.refl Bool)
    continuous_of_discreteTopology boolTwoStepRoof_pos]; intro hue
  have h2 := congrArg (fun m : Measure Bool ↦ m {false}) (hue.measure_eq
    (MeasurePreserving.id (Measure.dirac false)) inferInstance
    (MeasurePreserving.id (Measure.dirac true)) inferInstance)
  simp at h2

/-- Negative `[Nontrivial]` witness: roof suspension flow over `Homeomorph.refl Bool` does not
have `Set.univ` as a minimal set. -/
theorem not_isMinimalSet_univ_roofSuspensionFlow_boolRefl :
    ¬ (roofSuspensionFlow (Homeomorph.refl Bool) boolTwoStepRoof
      continuous_of_discreteTopology).IsMinimalSet Set.univ := by
  rw [isMinimalSet_univ_roofSuspensionFlow_iff (Homeomorph.refl Bool)
    continuous_of_discreteTopology boolTwoStepRoof_pos]; intro hmin
  have heq : ({false} : Set Bool) = Set.univ :=
    hmin.eq_of_subset (subset_univ _) (singleton_nonempty false) (isClosed_discrete _) (mapsTo_id _)
  exact absurd (heq.symm ▸ trivial : true ∈ ({false} : Set Bool)) (by decide)

end Witnesses

end Dynamics
