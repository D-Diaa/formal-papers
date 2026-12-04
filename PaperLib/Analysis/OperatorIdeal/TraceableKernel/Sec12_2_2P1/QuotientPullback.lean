module

public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_2P1.DPrimeSequence
public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_2_2P1.QuotientHaar

/-!
# Quotient Pullback Averages and Regular-Point Equivalence

Reusable harmonic analysis lemmas relating fundamental domains, `D'`-sequences, box averages,
smoothenings, and `D'`-regular points under two-variable quotient pullback
`Prod.map QuotientGroup.mk QuotientGroup.mk : G × G → (G ⧸ H) × (G ⧸ H)`. All declarations are
proved unconditionally under standard Lean axioms.

## Main declarations

All public declarations live in `namespace MeasureTheory.DiagonalIndentation`:

* `MeasureTheory.DiagonalIndentation.disjoint_smul_of_isOpen_subset`,
  `MeasureTheory.DiagonalIndentation.injOn_quotientGroup_mk_smul_of_isOpen_subset`,
  `IsOpenDPrimeSequence.quotient_with_inv_eq`:
  strict translate disjointness, injectivity of `QuotientGroup.mk` on translates of open subsets
  of a fundamental domain, and symmetric quotient/product `D'`-sequences.
* `map_restrict_prod_smul_quotientGroup_mk`,
  `integrableOn_comp_prod_quotientGroup_mk_iff`,
  `dPrimeAverage_comp_prod_quotientGroup_mk`,
  `setAverage_norm_sub_comp_prod_quotientGroup_mk`,
  `isDPrimeRegularPoint_comp_prod_quotientGroup_mk_iff`,
  `smoothening_comp_prod_quotientGroup_mk`:
  pushforward measure identity, pullback `IntegrableOn` equivalence, exact `D'`-average and mean
  oscillation identities, regular-point equivalence, and smoothening commutation for
  `u ∘ (QuotientGroup.mk × QuotientGroup.mk)`.
-/

public section

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Set TopologicalSpace Topology
open scoped ENNReal NNReal Pointwise

namespace MeasureTheory.DiagonalIndentation

/-! ### 1. Fundamental domains, injectivity on translates, and symmetric `D'`-sequences -/

section FundamentalDomainQuotient

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G] [MeasurableSpace G]

/-- Open subsets of a fundamental domain have strictly disjoint non-identity `H`-translates
whenever `μG` gives positive measure to nonempty open sets. -/
theorem disjoint_smul_of_isOpen_subset {H : Subgroup G} {D : Set G}
    {μG : Measure G} [μG.IsOpenPosMeasure] (hD : IsFundamentalDomain H D μG)
    {V : Set G} (hV_open : IsOpen V) (hVD : V ⊆ D) {h : H} (hh : h ≠ 1) :
    Disjoint ((h : G) • V) V := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hhV_open : IsOpen ((h : G) • V) := by
    have heq : (h : G) • V = (fun y : G ↦ (h : G)⁻¹ * y) ⁻¹' V := by
      ext y; simp [Set.mem_smul_set_iff_inv_smul_mem]
    rw [heq]; exact hV_open.preimage (continuous_const_mul _)
  have hpos : 0 < μG (((h : G) • V) ∩ V) := (hhV_open.inter hV_open).measure_pos μG ⟨z, hz⟩
  have hsub : ((h : G) • V) ∩ V ⊆ (h • D) ∩ ((1 : H) • D) := by
    rw [one_smul]; exact Set.inter_subset_inter (Set.smul_set_mono hVD) hVD
  exact hpos.ne' (measure_mono_null hsub (hD.aedisjoint hh))

/-- On any left translate `x • V` of an open subset `V ⊆ D` of a fundamental domain `D`, the
quotient projection `QuotientGroup.mk : G → G ⧸ H` is strictly injective. -/
theorem injOn_quotientGroup_mk_smul_of_isOpen_subset {H : Subgroup G} [H.Normal]
    {D : Set G} {μG : Measure G} [μG.IsOpenPosMeasure] (hD : IsFundamentalDomain H D μG)
    {V : Set G} (hV_open : IsOpen V) (hVD : V ⊆ D) (x : G) :
    Set.InjOn (QuotientGroup.mk : G → G ⧸ H) (x • V) := by
  rintro y₁ ⟨v₁, hv₁, rfl⟩ y₂ ⟨v₂, hv₂, rfl⟩ heq
  have hrel' : v₁⁻¹ * v₂ ∈ H := by
    simpa [mul_inv_rev, mul_assoc] using QuotientGroup.eq.mp heq
  have hrel_inv : v₂ * v₁⁻¹ ∈ H := by
    simpa [mul_assoc] using ‹H.Normal›.conj_mem (v₁⁻¹ * v₂) hrel' v₁
  let h : H := ⟨v₂ * v₁⁻¹, hrel_inv⟩
  by_cases hh : h = 1
  · rw [mul_inv_eq_one.mp (Subtype.ext_iff.mp hh)]
  · exfalso
    have hmem : v₂ ∈ ((h : G) • V) ∩ V :=
      ⟨⟨v₁, hv₁, by change v₂ * v₁⁻¹ * v₁ = v₂; simp⟩, hv₂⟩
    exact Set.disjoint_left.mp (disjoint_smul_of_isOpen_subset hD hV_open hVD hh) hmem.1 hmem.2

/-- Symmetric `D'`-sequences inside a fundamental domain descend to symmetric `D'`-sequences on
the quotient and on both self-products. -/
theorem IsOpenDPrimeSequence.quotient_with_inv_eq {G₁ : Type*} [CommGroup G₁]
    [TopologicalSpace G₁] [IsTopologicalGroup G₁] [LocallyCompactSpace G₁] [T2Space G₁]
    [SecondCountableTopology G₁] {H : Subgroup G₁} [DiscreteTopology H] [MeasurableSpace G₁]
    [BorelSpace G₁] {μG : Measure G₁} [IsHaarMeasure μG] (μGH : Measure (G₁ ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G₁} (hD : IsFundamentalDomain H D μG)
    {U : ℕ → Set G₁} (hU : IsOpenDPrimeSequence μG U) (hUD : ∀ k, U k ⊆ D)
    (hU_inv : ∀ k, (U k)⁻¹ = U k) :
    IsOpenDPrimeSequence (μG.prod μG) (fun k ↦ U k ×ˢ U k) ∧
      IsOpenDPrimeSequence μGH (fun k ↦ (QuotientGroup.mk : G₁ → G₁ ⧸ H) '' U k) ∧
      IsOpenDPrimeSequence (μGH.prod μGH)
        (fun k ↦ ((QuotientGroup.mk : G₁ → G₁ ⧸ H) '' U k) ×ˢ
          ((QuotientGroup.mk : G₁ → G₁ ⧸ H) '' U k)) ∧
      (∀ k, (((QuotientGroup.mk : G₁ → G₁ ⧸ H) '' U k)⁻¹ =
        (QuotientGroup.mk : G₁ → G₁ ⧸ H) '' U k)) ∧
      (∀ k, (U k ×ˢ U k)⁻¹ = U k ×ˢ U k) ∧
      (∀ k, (((QuotientGroup.mk : G₁ → G₁ ⧸ H) '' U k) ×ˢ
          ((QuotientGroup.mk : G₁ → G₁ ⧸ H) '' U k))⁻¹ =
        ((QuotientGroup.mk : G₁ → G₁ ⧸ H) '' U k) ×ˢ
          ((QuotientGroup.mk : G₁ → G₁ ⧸ H) '' U k)) :=
  ⟨hU.prod_self, hU.quotient μGH hD hUD, hU.quotient_prod_self μGH hD hUD,
    fun k ↦ image_quotientGroup_mk_inv_eq (hU_inv k),
    fun k ↦ prod_inv_eq (hU_inv k),
    fun k ↦ prod_inv_eq (image_quotientGroup_mk_inv_eq (hU_inv k))⟩

end FundamentalDomainQuotient

/-! ### 2. Two-variable pullback averages and regular-point equivalence -/

private lemma isHaarMeasure_of_quotientMeasureEqMeasurePreimage_pb
    {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
    {H : Subgroup G} [DiscreteTopology H] [MeasurableSpace G] [BorelSpace G]
    [BorelSpace (G ⧸ H)] (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG) :
    IsHaarMeasure μGH := by
  rw [((isFundamentalDomain_op_of_commGroup hD).projection_respects_measure μGH).trans
    (fundDomainQuotientHaar_def μG D).symm]
  exact isHaarMeasure_fundDomainQuotientHaar μG hD

private lemma sigmaFinite_of_locallyCompact_haar_pb {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] (μG : Measure G) [IsHaarMeasure μG] :
    SigmaFinite μG := by
  infer_instance

private lemma prod_smul_set_eq_pb {G : Type*} [Group G] (x y : G) (V₁ V₂ : Set G) :
    ((x, y) : G × G) • (V₁ ×ˢ V₂) = (x • V₁) ×ˢ (y • V₂) := by
  ext ⟨a, b⟩
  simp [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_prod]

private lemma quotient_prod_smul_set_eq_pb {G : Type*} [CommGroup G] {H : Subgroup G}
    (q₁ q₂ : G ⧸ H) (W₁ W₂ : Set (G ⧸ H)) :
    ((q₁, q₂) : (G ⧸ H) × (G ⧸ H)) • (W₁ ×ˢ W₂) = (q₁ • W₁) ×ˢ (q₂ • W₂) := by
  ext ⟨a, b⟩
  simp [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_prod]

private lemma image_quotientGroup_mk_smul_pb {G : Type*} [Group G] {H : Subgroup G} [H.Normal]
    (x : G) (V : Set G) :
    (QuotientGroup.mk : G → G ⧸ H) '' (x • V) =
      (QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' V) := by
  ext q
  simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨QuotientGroup.mk v, ⟨v, hv, rfl⟩, (QuotientGroup.mk_mul (N := H) x v).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨x * v, ⟨v, hv, rfl⟩, QuotientGroup.mk_mul (N := H) x v⟩

private lemma isOpen_smul_set_pb {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]
    {V : Set G} (hV : IsOpen V) (x : G) : IsOpen (x • V) := by
  have heq : x • V = (fun z : G ↦ x⁻¹ * z) ⁻¹' V := by
    ext z; simp [Set.mem_smul_set_iff_inv_smul_mem]
  rw [heq]; exact hV.preimage (continuous_const_mul _)

section QuotientPullback

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  {H : Subgroup G} [DiscreteTopology H]
  [MeasurableSpace G] [BorelSpace G] [BorelSpace (G ⧸ H)]

/-- Pushing forward `(μG.prod μG).restrict ((x • V) ×ˢ (y • V))` along `Prod.map π π` yields
`(μGH.prod μGH).restrict ((π x • (π '' V)) ×ˢ (π y • (π '' V)))`. -/
theorem map_restrict_prod_smul_quotientGroup_mk
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {V : Set G} (hVD : V ⊆ D) (hV : IsOpen V) (x y : G) :
    ((μG.prod μG).restrict ((x • V) ×ˢ (y • V))).map
        (Prod.map (QuotientGroup.mk : G → G ⧸ H) (QuotientGroup.mk : G → G ⧸ H)) =
      (μGH.prod μGH).restrict
        (((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' V)) ×ˢ
          ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' V))) := by
  have : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  have : IsHaarMeasure μGH := isHaarMeasure_of_quotientMeasureEqMeasurePreimage_pb μG μGH hD
  have : SigmaFinite μG := sigmaFinite_of_locallyCompact_haar_pb μG
  have : SigmaFinite μGH := inferInstance
  rw [← Measure.prod_restrict, ← Measure.prod_restrict,
    ← Measure.map_prod_map (μG.restrict (x • V)) (μG.restrict (y • V))
      QuotientGroup.measurable_coe QuotientGroup.measurable_coe,
    map_restrict_smul_quotientGroup_mk_eq_restrict_image μG μGH hD hVD hV x,
    map_restrict_smul_quotientGroup_mk_eq_restrict_image μG μGH hD hVD hV y]

omit [LocallyCompactSpace G] in
private lemma exists_measurable_rightInverse_prod_smul
    (μG : Measure G) [IsHaarMeasure μG] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {V : Set G} (hVD : V ⊆ D) (hV : IsOpen V) (x y : G) :
    let π : G → G ⧸ H := QuotientGroup.mk
    let A : Set (G × G) := (x • V) ×ˢ (y • V)
    let B : Set ((G ⧸ H) × (G ⧸ H)) := (π x • (π '' V)) ×ˢ (π y • (π '' V))
    ∃ σ : (G ⧸ H) × (G ⧸ H) → G × G,
      Measurable σ ∧
      (∀ q ∈ B, σ q ∈ A ∧ Prod.map π π (σ q) = q) ∧
      (∀ p ∈ A, σ (Prod.map π π p) = p) := by
  have : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  let π : G → G ⧸ H := QuotientGroup.mk
  let A : Set (G × G) := (x • V) ×ˢ (y • V)
  let B : Set ((G ⧸ H) × (G ⧸ H)) := (π x • (π '' V)) ×ˢ (π y • (π '' V))
  have hA_open : IsOpen A := (isOpen_smul_set_pb hV x).prod (isOpen_smul_set_pb hV y)
  have hinj_x := injOn_quotientGroup_mk_smul_of_isOpen_subset hD hV hVD x
  have hinj_y := injOn_quotientGroup_mk_smul_of_isOpen_subset hD hV hVD y
  have hinj_A : Set.InjOn (Prod.map π π) A := by
    rintro ⟨a₁, a₂⟩ ⟨ha₁, ha₂⟩ ⟨b₁, b₂⟩ ⟨hb₁, hb₂⟩ heq
    exact Prod.ext (hinj_x ha₁ hb₁ (congrArg Prod.fst heq))
      (hinj_y ha₂ hb₂ (congrArg Prod.snd heq))
  let fV : A → (G ⧸ H) × (G ⧸ H) := Prod.map π π ∘ Subtype.val
  have hfV_open : IsOpenMap fV :=
    (QuotientGroup.isOpenMap_coe.prodMap QuotientGroup.isOpenMap_coe).comp
      hA_open.isOpenEmbedding_subtypeVal.isOpenMap
  have hemb : IsOpenEmbedding fV := IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((QuotientGroup.continuous_mk.prodMap QuotientGroup.continuous_mk).comp continuous_subtype_val)
    (fun a b hab ↦ Subtype.ext (hinj_A a.2 b.2 hab)) hfV_open
  let e := hemb.isEmbedding.toHomeomorph
  have hrange_eq : Set.range fV = B := by
    change Set.range (Prod.map π π ∘ Subtype.val : A → (G ⧸ H) × (G ⧸ H)) = B
    rw [Set.range_comp, Subtype.range_coe_subtype, Set.ofPred_mem_eq, Set.prodMap_image_prod,
      image_quotientGroup_mk_smul_pb, image_quotientGroup_mk_smul_pb]
  classical
  let σ : (G ⧸ H) × (G ⧸ H) → G × G := fun q ↦
    if hq : q ∈ B then (e.symm ⟨q, hrange_eq.symm ▸ hq⟩).1 else (1, 1)
  have hB_meas : MeasurableSet B := (hrange_eq ▸ hemb.isOpen_range).measurableSet
  have hσ_meas : Measurable σ := by
    refine measurable_of_restrict_of_restrict_compl hB_meas ?_ ?_
    · have h1 : B.domRestrict σ = fun q : B ↦ (e.symm ⟨q.1, hrange_eq.symm ▸ q.2⟩).1 :=
        funext fun ⟨q, hq⟩ ↦ dite_eq_left_of_eq_true (eq_true hq)
      rw [h1]
      exact (continuous_subtype_val.comp e.symm.continuous).measurable.comp
        (Measurable.subtype_mk measurable_subtype_coe)
    · have h2 : Bᶜ.domRestrict σ = fun _ ↦ (1, 1) :=
        funext fun ⟨q, hq⟩ ↦ dite_eq_right_of_eq_false (eq_false hq)
      rw [h2]; exact measurable_const
  refine ⟨σ, hσ_meas, fun q hq ↦ ?_, fun p hp ↦ ?_⟩
  · have hσq : σ q = (e.symm ⟨q, hrange_eq.symm ▸ hq⟩).1 := dite_eq_left_of_eq_true (eq_true hq)
    rw [hσq]
    exact ⟨(e.symm ⟨q, hrange_eq.symm ▸ hq⟩).2,
      congrArg Subtype.val (e.apply_symm_apply ⟨q, hrange_eq.symm ▸ hq⟩)⟩
  · have hqB : Prod.map π π p ∈ B := hrange_eq ▸ ⟨⟨p, hp⟩, rfl⟩
    have hσq : σ (Prod.map π π p) = (e.symm ⟨Prod.map π π p, hrange_eq.symm ▸ hqB⟩).1 :=
      dite_eq_left_of_eq_true (eq_true hqB)
    rw [hσq]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨p, hp⟩)

private lemma measurePreserving_rightInverse_prod_smul
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {V : Set G} (hVD : V ⊆ D) (hV : IsOpen V) (x y : G) :
    let π : G → G ⧸ H := QuotientGroup.mk
    let A : Set (G × G) := (x • V) ×ˢ (y • V)
    let B : Set ((G ⧸ H) × (G ⧸ H)) := (π x • (π '' V)) ×ˢ (π y • (π '' V))
    ∃ σ : (G ⧸ H) × (G ⧸ H) → G × G,
      Measurable σ ∧
      (∀ q ∈ B, σ q ∈ A ∧ Prod.map π π (σ q) = q) ∧
      (∀ p ∈ A, σ (Prod.map π π p) = p) ∧
      MeasurePreserving σ ((μGH.prod μGH).restrict B) ((μG.prod μG).restrict A) := by
  obtain ⟨σ, hσ_meas, hσB, hσA⟩ :=
    exists_measurable_rightInverse_prod_smul μG hD hVD hV x y
  refine ⟨σ, hσ_meas, hσB, hσA, hσ_meas, ?_⟩
  let π : G → G ⧸ H := QuotientGroup.mk
  let A : Set (G × G) := (x • V) ×ˢ (y • V)
  let B : Set ((G ⧸ H) × (G ⧸ H)) := (π x • (π '' V)) ×ˢ (π y • (π '' V))
  rw [← map_restrict_prod_smul_quotientGroup_mk μG μGH hD hVD hV x y,
    Measure.map_map hσ_meas
      (QuotientGroup.measurable_coe.prodMap QuotientGroup.measurable_coe)]
  have hA_meas : MeasurableSet A :=
    ((isOpen_smul_set_pb hV x).prod (isOpen_smul_set_pb hV y)).measurableSet
  exact (Measure.map_congr ((ae_restrict_mem hA_meas).mono fun p hp ↦ hσA p hp)).trans
    Measure.map_id

/-- Equivalence of `IntegrableOn` under quotient pullback on shrinking boxes
`(x • V) ×ˢ (y • V)` inside a fundamental domain `D`. -/
theorem integrableOn_comp_prod_quotientGroup_mk_iff
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {V : Set G} (hVD : V ⊆ D) (hV : IsOpen V)
    {E : Type*} [NormedAddCommGroup E] (u : (G ⧸ H) × (G ⧸ H) → E) (x y : G) :
    IntegrableOn (fun p : G × G ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2))
        ((x • V) ×ˢ (y • V)) (μG.prod μG) ↔
      IntegrableOn u
        (((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' V)) ×ˢ
          ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' V)))
        (μGH.prod μGH) := by
  let π : G → G ⧸ H := QuotientGroup.mk
  let A : Set (G × G) := (x • V) ×ˢ (y • V)
  let B : Set ((G ⧸ H) × (G ⧸ H)) := (π x • (π '' V)) ×ˢ (π y • (π '' V))
  have hmap := map_restrict_prod_smul_quotientGroup_mk μG μGH hD hVD hV x y
  obtain ⟨σ, _, hσB, _, hmp⟩ :=
    measurePreserving_rightInverse_prod_smul μG μGH hD hVD hV x y
  have hB_open : IsOpen B := by
    have h1 : IsOpen (π x • (π '' V)) := by
      rw [← image_quotientGroup_mk_smul_pb x V]
      exact QuotientGroup.isOpenMap_coe _ (isOpen_smul_set_pb hV x)
    have h2 : IsOpen (π y • (π '' V)) := by
      rw [← image_quotientGroup_mk_smul_pb y V]
      exact QuotientGroup.isOpenMap_coe _ (isOpen_smul_set_pb hV y)
    exact h1.prod h2
  constructor
  · intro huA
    have hae_meas : AEStronglyMeasurable u ((μGH.prod μGH).restrict B) := by
      refine (huA.aestronglyMeasurable.comp_quasiMeasurePreserving
        hmp.quasiMeasurePreserving).congr ?_
      filter_upwards [ae_restrict_mem hB_open.measurableSet] with q hq
      exact congrArg u (hσB q hq).2
    change Integrable (u ∘ Prod.map π π) ((μG.prod μG).restrict A) at huA
    change Integrable u ((μGH.prod μGH).restrict B)
    rw [← hmap] at hae_meas ⊢
    exact (integrable_map_measure hae_meas
      (QuotientGroup.measurable_coe.prodMap QuotientGroup.measurable_coe).aemeasurable).mpr huA
  · intro huB
    change Integrable (u ∘ Prod.map π π) ((μG.prod μG).restrict A)
    change Integrable u ((μGH.prod μGH).restrict B) at huB
    rw [← hmap] at huB
    exact (integrable_map_measure huB.aestronglyMeasurable
      (QuotientGroup.measurable_coe.prodMap QuotientGroup.measurable_coe).aemeasurable).mp huB

private lemma map_restrict_prod_smul_integral_eq
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {V : Set G} (hVD : V ⊆ D) (hV : IsOpen V)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (G ⧸ H) × (G ⧸ H) → E) (x y : G) :
    (∫ p in (x • V) ×ˢ (y • V), g (QuotientGroup.mk p.1, QuotientGroup.mk p.2) ∂(μG.prod μG)) =
      ∫ q in (((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' V)) ×ˢ
        ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' V))),
        g q ∂(μGH.prod μGH) := by
  let B : Set ((G ⧸ H) × (G ⧸ H)) :=
    ((QuotientGroup.mk x : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' V)) ×ˢ
      ((QuotientGroup.mk y : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' V))
  by_cases hg : IntegrableOn g B (μGH.prod μGH)
  · have hmap := map_restrict_prod_smul_quotientGroup_mk μG μGH hD hVD hV x y
    change ∫ p, (g ∘ Prod.map (QuotientGroup.mk : G → G ⧸ H) (QuotientGroup.mk : G → G ⧸ H)) p
      ∂((μG.prod μG).restrict ((x • V) ×ˢ (y • V))) =
      ∫ q, g q ∂((μGH.prod μGH).restrict B)
    change Integrable g ((μGH.prod μGH).restrict B) at hg
    rw [← hmap] at hg ⊢
    exact (integral_map
      (QuotientGroup.measurable_coe.prodMap QuotientGroup.measurable_coe).aemeasurable
      hg.aestronglyMeasurable).symm
  · have hgA : ¬ IntegrableOn
        (fun p : G × G ↦ g (QuotientGroup.mk p.1, QuotientGroup.mk p.2))
        ((x • V) ×ˢ (y • V)) (μG.prod μG) :=
      mt (integrableOn_comp_prod_quotientGroup_mk_iff μG μGH hD hVD hV g x y).mp hg
    rw [integral_undef hgA, integral_undef hg]

/-- Exact equality between the product `D'`-average of `u ∘ (π × π)` at `(x, y)` and the quotient
product `D'`-average of `u` at `(π x, π y)` when `U k ⊆ D`. -/
theorem dPrimeAverage_comp_prod_quotientGroup_mk
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μG U) (hUD : ∀ k, U k ⊆ D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : (G ⧸ H) × (G ⧸ H) → E) (k : ℕ) (x y : G) :
    dPrimeAverage (μG.prod μG) (fun k ↦ U k ×ˢ U k)
        (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) k (x, y) =
      dPrimeAverage (μGH.prod μGH)
        (fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
          ((QuotientGroup.mk : G → G ⧸ H) '' U k))
        u k (QuotientGroup.mk x, QuotientGroup.mk y) := by
  have : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  have : IsHaarMeasure μGH := isHaarMeasure_of_quotientMeasureEqMeasurePreimage_pb μG μGH hD
  have : SigmaFinite μG := sigmaFinite_of_locallyCompact_haar_pb μG
  have : SigmaFinite μGH := inferInstance
  rw [dPrimeAverage_prod_eq, dPrimeAverage_prod_eq, measureReal_def, measureReal_def,
    quotient_measure_image_open_eq_of_subset_fundamentalDomain μG μGH hD (hUD k) (hU.isOpen k),
    map_restrict_prod_smul_integral_eq μG μGH hD (hUD k) (hU.isOpen k) u x y]

/-- Exact equality between the mean oscillation
`⨍ p in (x, y) • (U k ×ˢ U k), ‖u (π p.1, π p.2) - c‖`
and the quotient mean oscillation `⨍ q in (π x, π y) • ((π '' U k) ×ˢ (π '' U k)), ‖u q - c‖`. -/
theorem setAverage_norm_sub_comp_prod_quotientGroup_mk
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μG U) (hUD : ∀ k, U k ⊆ D)
    {E : Type*} [NormedAddCommGroup E] (u : (G ⧸ H) × (G ⧸ H) → E)
    (c : E) (k : ℕ) (x y : G) :
    ⨍ p in ((x, y) : G × G) • (U k ×ˢ U k),
        ‖u (QuotientGroup.mk p.1, QuotientGroup.mk p.2) - c‖ ∂(μG.prod μG) =
      ⨍ q in ((QuotientGroup.mk x, QuotientGroup.mk y) : (G ⧸ H) × (G ⧸ H)) •
          (((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
            ((QuotientGroup.mk : G → G ⧸ H) '' U k)),
        ‖u q - c‖ ∂(μGH.prod μGH) := by
  have : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  have : IsHaarMeasure μGH := isHaarMeasure_of_quotientMeasureEqMeasurePreimage_pb μG μGH hD
  have : SigmaFinite μG := sigmaFinite_of_locallyCompact_haar_pb μG
  have : SigmaFinite μGH := inferInstance
  rw [prod_smul_set_eq_pb, quotient_prod_smul_set_eq_pb, setAverage_eq, setAverage_eq,
    measureReal_def, measureReal_def, Measure.prod_prod, Measure.prod_prod]
  have hm_eq : ∀ z : G, μG (z • U k) =
      μGH ((QuotientGroup.mk z : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)) := fun z ↦ by
    have hsm1 : μG (z • U k) = μG (U k) := hU.measure_smul_eq k z
    have hsm2 : μGH ((QuotientGroup.mk z : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k)) =
        μGH ((QuotientGroup.mk : G → G ⧸ H) '' U k) := by
      have heq : (QuotientGroup.mk z : G ⧸ H) • ((QuotientGroup.mk : G → G ⧸ H) '' U k) =
          (fun q : G ⧸ H ↦ (QuotientGroup.mk z)⁻¹ * q) ⁻¹'
            ((QuotientGroup.mk : G → G ⧸ H) '' U k) := by
        ext q; simp [Set.mem_smul_set_iff_inv_smul_mem]
      rw [heq, measure_preimage_mul]
    rw [hsm1, hsm2,
      quotient_measure_image_open_eq_of_subset_fundamentalDomain μG μGH hD (hUD k) (hU.isOpen k)]
  rw [hm_eq x, hm_eq y]
  congr 1
  exact map_restrict_prod_smul_integral_eq μG μGH hD (hUD k) (hU.isOpen k)
    (fun q ↦ ‖u q - c‖) x y

/-- Equivalence of `D'`-regular points between `u ∘ (π × π)` at `(x, y)` and `u` at
`(π x, π y)` when `U k ⊆ D`. -/
theorem isDPrimeRegularPoint_comp_prod_quotientGroup_mk_iff
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μG U) (hUD : ∀ k, U k ⊆ D)
    {E : Type*} [NormedAddCommGroup E] (u : (G ⧸ H) × (G ⧸ H) → E) (x y : G) :
    IsDPrimeRegularPoint (μG.prod μG) (fun k ↦ U k ×ˢ U k)
        (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) (x, y) ↔
      IsDPrimeRegularPoint (μGH.prod μGH)
        (fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
          ((QuotientGroup.mk : G → G ⧸ H) '' U k))
        u (QuotientGroup.mk x, QuotientGroup.mk y) := by
  have hint_iff : ∀ k : ℕ,
      IntegrableOn (fun p : G × G ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2))
          (((x, y) : G × G) • (U k ×ˢ U k)) (μG.prod μG) ↔
        IntegrableOn u
          (((QuotientGroup.mk x, QuotientGroup.mk y) : (G ⧸ H) × (G ⧸ H)) •
            (((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
              ((QuotientGroup.mk : G → G ⧸ H) '' U k)))
          (μGH.prod μGH) := fun k ↦ by
    rw [prod_smul_set_eq_pb, quotient_prod_smul_set_eq_pb]
    exact integrableOn_comp_prod_quotientGroup_mk_iff μG μGH hD (hUD k) (hU.isOpen k) u x y
  have havg_eq : ∀ (c : E) (k : ℕ),
      ⨍ p in ((x, y) : G × G) • (U k ×ˢ U k),
          ‖u (QuotientGroup.mk p.1, QuotientGroup.mk p.2) - c‖ ∂(μG.prod μG) =
        ⨍ q in ((QuotientGroup.mk x, QuotientGroup.mk y) : (G ⧸ H) × (G ⧸ H)) •
            (((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
              ((QuotientGroup.mk : G → G ⧸ H) '' U k)),
          ‖u q - c‖ ∂(μGH.prod μGH) := fun c k ↦
    setAverage_norm_sub_comp_prod_quotientGroup_mk μG μGH hD hU hUD u c k x y
  simp only [isDPrimeRegularPoint_def, hint_iff, havg_eq]

/-- Equality of smoothenings between `u ∘ (π × π)` at `(x, y)` and `u` at `(π x, π y)`. -/
theorem smoothening_comp_prod_quotientGroup_mk
    (μG : Measure G) [IsHaarMeasure μG] (μGH : Measure (G ⧸ H))
    [QuotientMeasureEqMeasurePreimage μG μGH] {D : Set G} (hD : IsFundamentalDomain H D μG)
    {U : ℕ → Set G} (hU : IsOpenDPrimeSequence μG U) (hUD : ∀ k, U k ⊆ D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : (G ⧸ H) × (G ⧸ H) → E) (x y : G) :
    smoothening (μG.prod μG) (fun k ↦ U k ×ˢ U k)
        (fun p ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) (x, y) =
      smoothening (μGH.prod μGH)
        (fun k ↦ ((QuotientGroup.mk : G → G ⧸ H) '' U k) ×ˢ
          ((QuotientGroup.mk : G → G ⧸ H) '' U k))
        u (QuotientGroup.mk x, QuotientGroup.mk y) := by
  simp only [smoothening_def]
  congr 1
  ext k
  exact dPrimeAverage_comp_prod_quotientGroup_mk μG μGH hD hU hUD u k x y

end QuotientPullback

end MeasureTheory.DiagonalIndentation
