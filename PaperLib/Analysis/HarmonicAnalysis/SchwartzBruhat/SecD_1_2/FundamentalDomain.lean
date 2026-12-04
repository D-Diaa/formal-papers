/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.QuotientHaar
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import TauCeti.MeasureTheory.Measure.Count.Topology

import PaperLib.MeasureTheory.Constructions.OpenSection
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Bases

/-!
# Measurable Fundamental Domains and Quotient Integration

Let `G` be a second-countable locally compact Hausdorff abelian topological group, `H ≤ G` a
closed discrete subgroup, `μG` a Haar measure on `G`, and `μ = weilQuotientMeasure hH μG
(Measure.count : Measure H)` the induced regular Weil quotient Haar measure on `G ⧸ H`.

Given a Borel measurable fundamental domain `Δ ⊆ G` (a Borel set mapped bijectively onto `G ⧸ H`
by `QuotientGroup.mk`), this module establishes:

- the `IsFundamentalDomain` structure for `Δ`, its Lusin–Souslin Borel isomorphism `Δ ≃ᵐ G ⧸ H`,
  and existence of a Borel measurable fundamental domain for every closed subgroup;
- identification of `weilQuotientMeasure hH μG Measure.count` with the pushforward
  `(μG.restrict Δ).map QuotientGroup.mk`;
- coset sum decomposition `∫ g, f g ∂μG = ∑' h : H, ∫ g in (h : G) • Δ, f g ∂μG` with absolute
  summability for every `f ∈ L¹(G, μG)`;
- transfer of Borel measurability, `μ`-a.e. strong measurability, integrability, and integrals
  between `G ⧸ H` and `Δ`;
- factoring `H`-invariant functions through `QuotientGroup.mk` and independence of integrability
  and integrals over `Δ` from the choice of Borel measurable fundamental domain.

## Main declarations

- `MeasureTheory.countable_of_discreteTopology`,
  `MeasureTheory.bijOn_quotientGroup_mk_iff_bijective`,
  `MeasureTheory.coe_smul_eq_image_mul_right`,
  `MeasureTheory.pairwise_disjoint_smul_fundamentalDomain`,
  `MeasureTheory.iUnion_smul_fundamentalDomain`: countability of discrete subgroups and coset
  partition of `G` by translates of `Δ`.
- `MeasureTheory.isFundamentalDomain_of_bijOn_quotientGroup_mk`,
  `MeasureTheory.isFundamentalDomain_op_of_bijOn_quotientGroup_mk`: `IsFundamentalDomain`
  structures for `H` and `H.op` on `Δ`.
- `MeasureTheory.measurableEmbedding_domRestrict_quotientGroup_mk`,
  `MeasureTheory.fundamentalDomainMeasurableEquiv`,
  `MeasureTheory.exists_measurable_bijOn_quotientGroup_mk`: Lusin–Souslin Borel isomorphism
  `Δ ≃ᵐ G ⧸ H` and existence of Borel measurable fundamental domains.
- `MeasureTheory.quotientIntegral_count_mk`,
  `MeasureTheory.weilQuotientMeasure_count_eq_map_restrict`,
  `MeasureTheory.measurePreserving_quotientGroup_mk_fundamentalDomain`,
  `MeasureTheory.measurePreserving_fundamentalDomainMeasurableEquiv`,
  `MeasureTheory.quasiMeasurePreserving_quotientGroup_mk`: identification of the Weil quotient
  measure for counting measure on `H` with the pushforward of `μG.restrict Δ`.
- `MeasureTheory.cosetDomainIntegral`, `MeasureTheory.summable_norm_cosetDomainIntegral`,
  `MeasureTheory.integrable_cosetDomainIntegral_count`,
  `MeasureTheory.hasSum_cosetDomainIntegral`,
  `MeasureTheory.integral_eq_tsum_cosetDomainIntegral`: coset sum decomposition of integrals over
  `G`.
- `MeasureTheory.measurable_iff_indicator_comp_mk`,
  `MeasureTheory.aestronglyMeasurable_iff_indicator_comp_mk`,
  `MeasureTheory.integrable_iff_integrableOn_comp_mk`,
  `MeasureTheory.integrable_iff_indicator_comp_mk`,
  `MeasureTheory.lintegral_quotient_eq_setLIntegral_fundamentalDomain`,
  `MeasureTheory.integral_quotient_eq_setIntegral_fundamentalDomain`,
  `MeasureTheory.integral_quotient_eq_integral_indicator_fundamentalDomain`: transfer of
  measurability, integrability, and integration between `G ⧸ H` and `Δ`.
- `MeasureTheory.quotientLiftInvariant`, `MeasureTheory.exists_factor_quotientGroup_mk`,
  `MeasureTheory.measurable_comp_quotientGroup_mk_iff`,
  `MeasureTheory.measurable_quotientLiftInvariant_iff`,
  `MeasureTheory.aestronglyMeasurable_comp_quotientGroup_mk_iff`,
  `MeasureTheory.aestronglyMeasurable_quotientLiftInvariant_iff`,
  `MeasureTheory.integrableOn_fundamentalDomain_iff`,
  `MeasureTheory.integrable_indicator_fundamentalDomain_iff`,
  `MeasureTheory.setIntegral_fundamentalDomain_eq`: factorization of `H`-invariant functions and
  independence of integrability and integrals from the choice of measurable fundamental domain.

## Source correspondence

- Proposition D.1.2.4 (measurable fundamental domains: coset sum decomposition, measurability,
  integrability, and quotient integral identity).
- Corollary D.1.2.5 (independence of integrability and integrals of `H`-invariant functions from
  the choice of measurable fundamental domain).
-/

open Set Filter Function TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology Pointwise ENNReal NNReal CompactlySupported

namespace MeasureTheory

@[expose] public section

/-! ### Countability, coset partitions, and fundamental domains -/

section Basic

/-- Every discrete subgroup of a second-countable topological group is countable. -/
theorem countable_of_discreteTopology {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] {H : Subgroup G} [DiscreteTopology H] : Countable H :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

/-- The quotient map `QuotientGroup.mk` maps `Δ` bijectively onto `Set.univ` if and only if its
restriction to `Δ` is bijective. -/
theorem bijOn_quotientGroup_mk_iff_bijective {G : Type*} [Group G] {H : Subgroup G} (Δ : Set G) :
    BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ ↔
      Bijective (Δ.domRestrict (QuotientGroup.mk : G → G ⧸ H)) := by
  constructor
  · rintro ⟨-, hinj, hsurj⟩
    refine ⟨injOn_iff_injective.mp hinj, fun x ↦ ?_⟩
    obtain ⟨g, hg, rfl⟩ := hsurj (mem_univ x)
    exact ⟨⟨g, hg⟩, rfl⟩
  · rintro ⟨hinj, hsurj⟩
    refine ⟨mapsTo_univ _ _, injOn_iff_injective.mpr hinj, fun x _ ↦ ?_⟩
    obtain ⟨⟨g, hg⟩, rfl⟩ := hsurj x
    exact ⟨g, hg, rfl⟩

/-- On a commutative group `G`, the left translate `(h : G) • Δ` coincides with the right translate
`(fun g ↦ g * (h : G)) '' Δ`. -/
theorem coe_smul_eq_image_mul_right {G : Type*} [CommGroup G] {H : Subgroup G} (Δ : Set G)
    (h : H) :
    (h : G) • Δ = (fun g : G ↦ g * (h : G)) '' Δ := by
  ext x
  simp only [mem_smul_set, smul_eq_mul, mem_image]
  exact ⟨fun ⟨g, hg, hEq⟩ ↦ ⟨g, hg, by rwa [mul_comm]⟩,
    fun ⟨g, hg, hEq⟩ ↦ ⟨g, hg, by rwa [mul_comm]⟩⟩

/-- If `QuotientGroup.mk` is injective on `Δ`, then the `H`-translates `(h : G) • Δ` are pairwise
disjoint. -/
theorem pairwise_disjoint_smul_fundamentalDomain {G : Type*} [CommGroup G] {H : Subgroup G}
    {Δ : Set G} (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) :
    Pairwise (Disjoint on fun h : H ↦ (h : G) • Δ) := by
  intro h₁ h₂ hne
  refine disjoint_left.mpr fun g hg₁ hg₂ ↦ hne ?_
  rcases mem_smul_set.mp hg₁ with ⟨d₁, hd₁, rfl⟩
  rcases mem_smul_set.mp hg₂ with ⟨d₂, hd₂, hEq⟩
  have hmk : (d₁ : G ⧸ H) = (d₂ : G ⧸ H) := by
    have h1 : (((h₁ : G) * d₁ : G) : G ⧸ H) = (d₁ : G ⧸ H) := by
      rw [mul_comm]; exact QuotientGroup.mk_mul_of_mem d₁ h₁.2
    have h2 : (((h₂ : G) * d₂ : G) : G ⧸ H) = (d₂ : G ⧸ H) := by
      rw [mul_comm]; exact QuotientGroup.mk_mul_of_mem d₂ h₂.2
    rw [← h1, ← h2]
    exact congrArg (QuotientGroup.mk : G → G ⧸ H) hEq.symm
  have hd : d₁ = d₂ := hΔ_bij.injOn hd₁ hd₂ hmk
  subst hd
  exact Subtype.ext (mul_right_cancel hEq.symm)

/-- If `QuotientGroup.mk` maps `Δ` surjectively onto `G ⧸ H`, then the translates `(h : G) • Δ`
cover `G`. -/
theorem iUnion_smul_fundamentalDomain {G : Type*} [CommGroup G] {H : Subgroup G} {Δ : Set G}
    (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) :
    ⋃ h : H, (h : G) • Δ = univ := by
  ext g
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨d, hd, hmk⟩ := hΔ_bij.surjOn (mem_univ (g : G ⧸ H))
  refine ⟨⟨d⁻¹ * g, QuotientGroup.eq.mp hmk⟩, mem_smul_set.mpr ⟨d, hd, ?_⟩⟩
  simp [mul_comm]

/-- A measurable set `Δ ⊆ G` mapped bijectively onto `G ⧸ H` by `QuotientGroup.mk` is a
fundamental domain for the left action of `H` on a commutative group `G`. -/
theorem isFundamentalDomain_of_bijOn_quotientGroup_mk {G : Type*} [CommGroup G]
    [MeasurableSpace G] {H : Subgroup G} (μG : Measure G) {Δ : Set G}
    (hΔ_meas : MeasurableSet Δ) (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) :
    IsFundamentalDomain H Δ μG := by
  refine IsFundamentalDomain.mk' hΔ_meas.nullMeasurableSet fun g ↦ ?_
  obtain ⟨d, hd, hmk⟩ := hΔ_bij.surjOn (mem_univ (g : G ⧸ H))
  refine ⟨⟨g⁻¹ * d, QuotientGroup.eq.mp hmk.symm⟩, ?_, ?_⟩
  · change (g⁻¹ * d) * g ∈ Δ
    simpa [mul_comm] using hd
  · intro h hh
    have hmk_h : ((h • g : G) : G ⧸ H) = (g : G ⧸ H) := by
      change (((h : G) * g : G) : G ⧸ H) = (g : G ⧸ H)
      rw [mul_comm]; exact QuotientGroup.mk_mul_of_mem g h.2
    have heq_d : (h : G) * g = d := hΔ_bij.injOn hh hd (hmk_h.trans hmk.symm)
    ext
    change (h : G) = g⁻¹ * d
    rw [← heq_d, mul_comm (h : G) g, inv_mul_cancel_left]

/-- A measurable set `Δ ⊆ G` mapped bijectively onto `G ⧸ H` by `QuotientGroup.mk` is a
fundamental domain for the right action of `H.op` on `G`. -/
theorem isFundamentalDomain_op_of_bijOn_quotientGroup_mk {G : Type*} [Group G]
    [MeasurableSpace G] {H : Subgroup G} (μG : Measure G) {Δ : Set G}
    (hΔ_meas : MeasurableSet Δ) (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) :
    IsFundamentalDomain H.op Δ μG := by
  refine IsFundamentalDomain.mk' hΔ_meas.nullMeasurableSet fun g ↦ ?_
  obtain ⟨d, hd, hmk⟩ := hΔ_bij.surjOn (mem_univ (g : G ⧸ H))
  refine ⟨⟨MulOpposite.op (g⁻¹ * d), QuotientGroup.eq.mp hmk.symm⟩, ?_, ?_⟩
  · change g * (g⁻¹ * d) ∈ Δ
    simpa using hd
  · intro h hh
    have hmk_h : ((h • g : G) : G ⧸ H) = (g : G ⧸ H) := by
      change ((g * h.1.unop : G) : G ⧸ H) = (g : G ⧸ H)
      exact QuotientGroup.mk_mul_of_mem g h.2
    have heq_d : g * h.1.unop = d := hΔ_bij.injOn hh hd (hmk_h.trans hmk.symm)
    ext
    apply MulOpposite.unop_injective
    change h.1.unop = g⁻¹ * d
    rw [← heq_d, inv_mul_cancel_left]

end Basic

/-! ### Lusin–Souslin Borel isomorphism and existence of Borel fundamental domains -/

section BorelEquiv

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]

/-- For a closed subgroup `H` of a second-countable locally compact Hausdorff abelian group `G`,
the restriction of `QuotientGroup.mk` to any Borel set `Δ` on which it is injective is a
measurable embedding by the Lusin–Souslin theorem. -/
theorem measurableEmbedding_domRestrict_quotientGroup_mk (hH : IsClosed (H : Set G)) {Δ : Set G}
    (hΔ_meas : MeasurableSet Δ) (hΔ_inj : InjOn (QuotientGroup.mk : G → G ⧸ H) Δ) :
    MeasurableEmbedding (Δ.domRestrict (QuotientGroup.mk : G → G ⧸ H)) := by
  have : IsClosed (H : Set G) := hH
  exact QuotientGroup.continuous_mk.continuousOn.measurableEmbedding hΔ_meas hΔ_inj

/-- The Borel measurable isomorphism `Δ ≃ᵐ G ⧸ H` induced by `QuotientGroup.mk` on a Borel
measurable fundamental domain `Δ`. -/
noncomputable def fundamentalDomainMeasurableEquiv (hH : IsClosed (H : Set G)) {Δ : Set G}
    (hΔ_meas : MeasurableSet Δ) (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) :
    Δ ≃ᵐ G ⧸ H where
  toEquiv := Equiv.ofBijective (Δ.domRestrict (QuotientGroup.mk : G → G ⧸ H))
    ((bijOn_quotientGroup_mk_iff_bijective Δ).mp hΔ_bij)
  measurable_toFun :=
    (measurableEmbedding_domRestrict_quotientGroup_mk hH hΔ_meas hΔ_bij.injOn).measurable
  measurable_invFun := by
    intro s hs
    have hemb := measurableEmbedding_domRestrict_quotientGroup_mk hH hΔ_meas hΔ_bij.injOn
    let e := Equiv.ofBijective (Δ.domRestrict (QuotientGroup.mk : G → G ⧸ H))
      ((bijOn_quotientGroup_mk_iff_bijective Δ).mp hΔ_bij)
    have hpre : e.symm ⁻¹' s = Δ.domRestrict (QuotientGroup.mk : G → G ⧸ H) '' s := by
      rw [← Equiv.image_eq_preimage_symm e s]; rfl
    rw [hpre]
    exact hemb.measurableSet_image.mpr hs

@[simp, grind =]
lemma fundamentalDomainMeasurableEquiv_apply (hH : IsClosed (H : Set G)) {Δ : Set G}
    (hΔ_meas : MeasurableSet Δ) (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) (x : Δ) :
    fundamentalDomainMeasurableEquiv hH hΔ_meas hΔ_bij x = (x.1 : G ⧸ H) :=
  rfl

@[simp, grind =]
lemma mk_fundamentalDomainMeasurableEquiv_symm (hH : IsClosed (H : Set G)) {Δ : Set G}
    (hΔ_meas : MeasurableSet Δ) (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ)
    (x : G ⧸ H) :
    (((fundamentalDomainMeasurableEquiv hH hΔ_meas hΔ_bij).symm x : G) : G ⧸ H) = x :=
  (fundamentalDomainMeasurableEquiv hH hΔ_meas hΔ_bij).apply_symm_apply x

/-- Every closed subgroup `H` of a second-countable locally compact Hausdorff abelian group `G`
admits a Borel measurable fundamental domain `Δ ⊆ G`. -/
theorem exists_measurable_bijOn_quotientGroup_mk (hH : IsClosed (H : Set G)) :
    ∃ Δ : Set G, MeasurableSet Δ ∧ BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ := by
  have : IsClosed (H : Set G) := hH
  have : SecondCountableTopology (G ⧸ H) :=
    Topology.IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  obtain ⟨c, hc⟩ := exists_isBorelRightInverse_of_isOpenMap
    (QuotientGroup.continuous_mk (N := H)) QuotientGroup.isOpenMap_coe QuotientGroup.mk_surjective
  have hc_inj : Injective c := fun x y hxy ↦ by
    simpa [hc.apply_eq] using congrArg (QuotientGroup.mk : G → G ⧸ H) hxy
  have hc_emb : MeasurableEmbedding c := hc.measurable.measurableEmbedding hc_inj
  refine ⟨range c, hc_emb.measurableSet_range, mapsTo_univ _ _, ?_, fun x _ ↦
    ⟨c x, ⟨x, rfl⟩, hc.apply_eq x⟩⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  simp only [hc.apply_eq] at hxy
  rw [hxy]

end BorelEquiv

/-! ### Weil quotient measure identification for counting measure on a discrete subgroup -/

section WeilMeasureBridge

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}

/-- When `H` is discrete in a second-countable group `G`, the orbit average `quotientIntegral`
with respect to counting measure evaluates to the series over `H`. -/
theorem quotientIntegral_count_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [DiscreteTopology H] {f : G → E} {g : G}
    (hf : Integrable (fun h : H ↦ f (g * (h : G))) (Measure.count : Measure H)) :
    quotientIntegral (Measure.count : Measure H) f (g : G ⧸ H) = ∑' h : H, f (g * (h : G)) := by
  have : Countable H := countable_of_discreteTopology
  rw [quotientIntegral_mk, integral_countable hf]
  congr 1 with h
  simp [measureReal_def]

variable [LocallyCompactSpace G] [T2Space G] [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]

private lemma map_restrict_isFiniteMeasureOnCompacts (hH : IsClosed (H : Set G))
    [DiscreteTopology H] (μG : Measure G) [μG.IsHaarMeasure] {Δ : Set G}
    (hΔ_meas : MeasurableSet Δ) (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) :
    IsFiniteMeasureOnCompacts ((μG.restrict Δ).map (QuotientGroup.mk : G → G ⧸ H)) := by
  have : IsClosed (H : Set G) := hH
  have : Countable H := countable_of_discreteTopology
  have hΔ_fd : IsFundamentalDomain H Δ μG :=
    isFundamentalDomain_of_bijOn_quotientGroup_mk μG hΔ_meas hΔ_bij
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨φ, hφ_one, -, hφ_supp, hφ_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  obtain ⟨f, hf_eq, hf_nonneg_imp⟩ :=
    exists_lift_quotientIntegral_eq hH (Measure.count : Measure H) ⟨φ, hφ_supp⟩
  have hf_nonneg : ∀ g : G, 0 ≤ f g := hf_nonneg_imp fun x ↦ (hφ_Icc x).1
  have hle_ind : ∀ x : G ⧸ H, K.indicator (1 : G ⧸ H → ℝ≥0∞) x ≤ ENNReal.ofReal (φ x) := fun x ↦ by
    by_cases hx : x ∈ K
    · simp [hx, hφ_one hx]
    · simp [hx]
  have hofReal_eq : ∀ g : G,
      ENNReal.ofReal (φ (g : G ⧸ H)) = ∑' h : H, ENNReal.ofReal (f ((h : G) * g)) := by
    intro g
    have hint : Integrable (fun h : H ↦ f (g * (h : G))) (Measure.count : Measure H) :=
      integrable_comp_mul_subtype hH _ f.continuous f.hasCompactSupport g
    have hsum : Summable (fun h : H ↦ f (g * (h : G))) :=
      (integrable_count_iff.mp hint).congr fun h ↦ by simp [Real.norm_of_nonneg (hf_nonneg _)]
    have hphi : φ (g : G ⧸ H) = ∑' h : H, f (g * (h : G)) := by
      have hq : φ (g : G ⧸ H) = quotientIntegral (Measure.count : Measure H) (⇑f) (g : G ⧸ H) :=
        (congrFun hf_eq (g : G ⧸ H)).symm
      rw [hq]
      exact quotientIntegral_count_mk hint
    rw [hphi, ENNReal.ofReal_tsum_of_nonneg (fun h ↦ hf_nonneg _) hsum]
    congr 1 with h
    rw [mul_comm]
  have hf_int : Integrable (⇑f) μG :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hfin : ∫⁻ g : G, ENNReal.ofReal (f g) ∂μG < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun g ↦ by rw [Real.eNorm_eq_ofReal (hf_nonneg g)]) hf_int.2
  calc
    ((μG.restrict Δ).map (QuotientGroup.mk : G → G ⧸ H)) K
        = ∫⁻ x : G ⧸ H, K.indicator (1 : G ⧸ H → ℝ≥0∞) x
            ∂((μG.restrict Δ).map (QuotientGroup.mk : G → G ⧸ H)) :=
          (lintegral_indicator_one hK.isClosed.measurableSet).symm
    _ ≤ ∫⁻ x : G ⧸ H, ENNReal.ofReal (φ x)
          ∂((μG.restrict Δ).map (QuotientGroup.mk : G → G ⧸ H)) :=
          lintegral_mono hle_ind
    _ = ∫⁻ g in Δ, ENNReal.ofReal (φ (g : G ⧸ H)) ∂μG :=
          lintegral_map (ENNReal.continuous_ofReal.comp φ.continuous).measurable
            QuotientGroup.continuous_mk.measurable
    _ = ∫⁻ g in Δ, ∑' h : H, ENNReal.ofReal (f ((h : G) * g)) ∂μG := by simp_rw [hofReal_eq]
    _ = ∑' h : H, ∫⁻ g in Δ, ENNReal.ofReal (f ((h : G) * g)) ∂μG :=
          lintegral_tsum fun h ↦
            (ENNReal.continuous_ofReal.comp
              (f.continuous.comp (continuous_const.mul continuous_id))).aemeasurable
    _ = ∫⁻ g : G, ENNReal.ofReal (f g) ∂μG :=
          (hΔ_fd.lintegral_eq_tsum'' (fun g ↦ ENNReal.ofReal (f g))).symm
    _ < ⊤ := hfin

/-- For a closed discrete subgroup `H` of a second-countable locally compact Hausdorff abelian
group `G` and any Borel measurable fundamental domain `Δ`, the Weil quotient Haar measure induced
by `(μG, Measure.count)` coincides with the pushforward `(μG.restrict Δ).map QuotientGroup.mk`. -/
theorem weilQuotientMeasure_count_eq_map_restrict (hH : IsClosed (H : Set G)) [DiscreteTopology H]
    (μG : Measure G) [μG.IsHaarMeasure] {Δ : Set G} (hΔ_meas : MeasurableSet Δ)
    (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) :
    weilQuotientMeasure hH μG (Measure.count : Measure H) =
      (μG.restrict Δ).map (QuotientGroup.mk : G → G ⧸ H) := by
  have : IsClosed (H : Set G) := hH
  have : Countable H := countable_of_discreteTopology
  have : SecondCountableTopology (G ⧸ H) :=
    Topology.IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  let μ' : Measure (G ⧸ H) := (μG.restrict Δ).map (QuotientGroup.mk : G → G ⧸ H)
  have : IsFiniteMeasureOnCompacts μ' :=
    map_restrict_isFiniteMeasureOnCompacts hH μG hΔ_meas hΔ_bij
  have : μ'.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ'
  have hΔ_fd : IsFundamentalDomain H Δ μG :=
    isFundamentalDomain_of_bijOn_quotientGroup_mk μG hΔ_meas hΔ_bij
  symm
  refine weilQuotientMeasure_unique hH μG (Measure.count : Measure H) μ' fun f hfc hfs ↦ ?_
  have hf_int : Integrable f μG := hfc.integrable_of_hasCompactSupport hfs
  have hq_cont : Continuous (quotientIntegral (Measure.count : Measure H) f) :=
    continuous_quotientIntegral_of_hasCompactSupport hH (Measure.count : Measure H) hfc hfs
  have hq_eq : ∀ g : G,
      quotientIntegral (Measure.count : Measure H) f (g : G ⧸ H) =
        ∑' h : H, f ((h : G) * g) := fun g ↦ by
    rw [quotientIntegral_count_mk (integrable_comp_mul_subtype hH _ hfc hfs g)]
    congr 1 with h; rw [mul_comm]
  calc
    ∫ x : G ⧸ H, quotientIntegral (Measure.count : Measure H) f x ∂μ'
        = ∫ g in Δ, quotientIntegral (Measure.count : Measure H) f (g : G ⧸ H) ∂μG :=
          integral_map QuotientGroup.continuous_mk.aemeasurable hq_cont.aestronglyMeasurable
    _ = ∫ g in Δ, ∑' h : H, f ((h : G) * g) ∂μG := by simp_rw [hq_eq]
    _ = ∑' h : H, ∫ g in Δ, f ((h : G) * g) ∂μG := by
          refine integral_tsum (fun h ↦
            (hfc.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) ?_
          have htsum :
              ∑' i : H, ∫⁻ a in Δ, ‖f ((i : G) * a)‖ₑ ∂μG = ∫⁻ g : G, ‖f g‖ₑ ∂μG :=
            (hΔ_fd.lintegral_eq_tsum'' (fun g ↦ ‖f g‖ₑ)).symm
          rw [htsum]
          exact hf_int.2.ne
    _ = ∫ g : G, f g ∂μG := (hΔ_fd.integral_eq_tsum'' f hf_int).symm

/-- The quotient map `QuotientGroup.mk` is measure-preserving from `μG.restrict Δ` to the Weil
quotient measure `weilQuotientMeasure hH μG Measure.count`. -/
theorem measurePreserving_quotientGroup_mk_fundamentalDomain (hH : IsClosed (H : Set G))
    [DiscreteTopology H] (μG : Measure G) [μG.IsHaarMeasure] {Δ : Set G}
    (hΔ_meas : MeasurableSet Δ) (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) :
    MeasurePreserving (QuotientGroup.mk : G → G ⧸ H) (μG.restrict Δ)
      (weilQuotientMeasure hH μG (Measure.count : Measure H)) where
  measurable := QuotientGroup.continuous_mk.measurable
  map_eq := (weilQuotientMeasure_count_eq_map_restrict hH μG hΔ_meas hΔ_bij).symm

/-- The Borel measurable isomorphism `fundamentalDomainMeasurableEquiv` is measure-preserving from
`μG.comap ((↑) : Δ → G)` to `weilQuotientMeasure hH μG Measure.count`. -/
theorem measurePreserving_fundamentalDomainMeasurableEquiv (hH : IsClosed (H : Set G))
    [DiscreteTopology H] (μG : Measure G) [μG.IsHaarMeasure] {Δ : Set G}
    (hΔ_meas : MeasurableSet Δ) (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) :
    MeasurePreserving (fundamentalDomainMeasurableEquiv hH hΔ_meas hΔ_bij)
      (μG.comap ((↑) : Δ → G)) (weilQuotientMeasure hH μG (Measure.count : Measure H)) where
  measurable := (fundamentalDomainMeasurableEquiv hH hΔ_meas hΔ_bij).measurable
  map_eq := by
    have hcomp :
        (fundamentalDomainMeasurableEquiv hH hΔ_meas hΔ_bij : Δ → G ⧸ H) =
          (QuotientGroup.mk : G → G ⧸ H) ∘ ((↑) : Δ → G) := rfl
    rw [hcomp, ← Measure.map_map QuotientGroup.continuous_mk.measurable measurable_subtype_coe,
      map_comap_subtype_coe hΔ_meas,
      ← weilQuotientMeasure_count_eq_map_restrict hH μG hΔ_meas hΔ_bij]

/-- The quotient map `QuotientGroup.mk : G → G ⧸ H` is quasi-measure-preserving from `μG` to
`weilQuotientMeasure hH μG Measure.count`. -/
theorem quasiMeasurePreserving_quotientGroup_mk (hH : IsClosed (H : Set G)) [DiscreteTopology H]
    (μG : Measure G) [μG.IsHaarMeasure] :
    QuasiMeasurePreserving (QuotientGroup.mk : G → G ⧸ H) μG
      (weilQuotientMeasure hH μG (Measure.count : Measure H)) := by
  have : Countable H := countable_of_discreteTopology
  obtain ⟨Δ, hΔ_meas, hΔ_bij⟩ := exists_measurable_bijOn_quotientGroup_mk hH
  have hΔ_fd : IsFundamentalDomain H Δ μG :=
    isFundamentalDomain_of_bijOn_quotientGroup_mk μG hΔ_meas hΔ_bij
  refine ⟨QuotientGroup.continuous_mk.measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_⟩
  rw [weilQuotientMeasure_count_eq_map_restrict hH μG hΔ_meas hΔ_bij,
    Measure.map_apply QuotientGroup.continuous_mk.measurable hs,
    Measure.restrict_apply (QuotientGroup.continuous_mk.measurable hs)] at h0
  rw [Measure.map_apply QuotientGroup.continuous_mk.measurable hs]
  refine hΔ_fd.measure_zero_of_invariant ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' s) (fun h ↦ ?_) h0
  ext g
  simp only [mem_smul_set_iff_inv_smul_mem, mem_preimage, Subgroup.smul_def, smul_eq_mul]
  have hmk : (((h : G)⁻¹ * g : G) : G ⧸ H) = (g : G ⧸ H) := by
    rw [mul_comm]; exact QuotientGroup.mk_mul_of_mem g (inv_mem h.2)
  rw [hmk]

end WeilMeasureBridge

/-! ### Coset sum decomposition of integrals over `G` -/

section CosetDecomposition

variable {G E : Type*} [CommGroup G] [MeasurableSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Subgroup G}

/-- The integral of `f : G → E` over the coset translate `(h : G) • Δ` of a subset `Δ ⊆ G`. -/
noncomputable def cosetDomainIntegral (μG : Measure G) (Δ : Set G) (f : G → E) (h : H) : E :=
  ∫ g in ((h : G) • Δ), f g ∂μG

lemma cosetDomainIntegral_def (μG : Measure G) (Δ : Set G) (f : G → E) (h : H) :
    cosetDomainIntegral μG Δ f h = ∫ g in ((h : G) • Δ), f g ∂μG :=
  rfl

@[simp, grind =]
lemma cosetDomainIntegral_zero (μG : Measure G) (Δ : Set G) (h : H) :
    cosetDomainIntegral μG Δ (0 : G → E) h = 0 := by
  simp [cosetDomainIntegral_def]

@[simp, grind =]
lemma cosetDomainIntegral_smul {𝕜 : Type*} [NormedField 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (μG : Measure G) (Δ : Set G) (c : 𝕜) (f : G → E) (h : H) :
    cosetDomainIntegral μG Δ (c • f) h = c • cosetDomainIntegral μG Δ f h := by
  simpa [cosetDomainIntegral_def] using integral_smul (μ := μG.restrict ((h : G) • Δ)) c f

/-- For a left-invariant measure `μG`, integrating `f` over `(h : G) • Δ` equals integrating
`g ↦ f ((h : G) * g)` over `Δ`. -/
lemma cosetDomainIntegral_eq_setIntegral_mul_left [MeasurableConstSMul G G] (μG : Measure G)
    [μG.IsMulLeftInvariant] (Δ : Set G) (f : G → E) (h : H) :
    cosetDomainIntegral μG Δ f h = ∫ g in Δ, f ((h : G) * g) ∂μG := by
  rw [cosetDomainIntegral_def]
  exact (measurePreserving_smul (h : G) μG).setIntegral_image_emb
    (measurableEmbedding_const_smul (h : G)) f Δ

/-- For a left-invariant measure `μG` on a commutative group `G`, integrating `f` over `(h : G) • Δ`
equals integrating `g ↦ f (g * (h : G))` over `Δ`. -/
lemma cosetDomainIntegral_eq_setIntegral_mul_right [MeasurableConstSMul G G] (μG : Measure G)
    [μG.IsMulLeftInvariant] (Δ : Set G) (f : G → E) (h : H) :
    cosetDomainIntegral μG Δ f h = ∫ g in Δ, f (g * (h : G)) ∂μG := by
  rw [cosetDomainIntegral_eq_setIntegral_mul_left]
  congr 1 with g; rw [mul_comm]

variable [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G]

/-- For every integrable `f : G → E` and Borel fundamental domain `Δ`, the series of coset
integrals `h ↦ ∫ g in (h : G) • Δ, f g ∂μG` is absolutely summable. -/
theorem summable_norm_cosetDomainIntegral [DiscreteTopology H] (μG : Measure G) {Δ : Set G}
    (hΔ_meas : MeasurableSet Δ) (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ)
    {f : G → E} (hf : Integrable f μG) :
    Summable (fun h : H ↦ ‖cosetDomainIntegral μG Δ f h‖) := by
  have : Countable H := countable_of_discreteTopology
  have hnorm_sum := hasSum_integral_iUnion (μ := μG) (f := fun g ↦ ‖f g‖)
    (s := fun h : H ↦ (h : G) • Δ) (fun h ↦ hΔ_meas.const_smul (h : G))
    (pairwise_disjoint_smul_fundamentalDomain hΔ_bij)
    (by simpa [iUnion_smul_fundamentalDomain hΔ_bij] using hf.norm)
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun h ↦ norm_integral_le_integral_norm _) hnorm_sum.summable

/-- For every integrable `f : G → E` and Borel fundamental domain `Δ`, the function
`h ↦ cosetDomainIntegral μG Δ f h` is integrable with respect to counting measure on `H`. -/
theorem integrable_cosetDomainIntegral_count [DiscreteTopology H] (μG : Measure G) {Δ : Set G}
    (hΔ_meas : MeasurableSet Δ) (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ)
    {f : G → E} (hf : Integrable f μG) :
    Integrable (cosetDomainIntegral μG Δ f) (Measure.count : Measure H) :=
  integrable_count_iff.mpr (summable_norm_cosetDomainIntegral μG hΔ_meas hΔ_bij hf)

/-- For every integrable `f : G → E` and Borel fundamental domain `Δ`, the coset integrals
`h ↦ ∫ g in (h : G) • Δ, f g ∂μG` sum to `∫ g, f g ∂μG`. -/
theorem hasSum_cosetDomainIntegral [DiscreteTopology H] (μG : Measure G) {Δ : Set G}
    (hΔ_meas : MeasurableSet Δ) (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ)
    {f : G → E} (hf : Integrable f μG) :
    HasSum (fun h : H ↦ cosetDomainIntegral μG Δ f h) (∫ g : G, f g ∂μG) := by
  have : Countable H := countable_of_discreteTopology
  have hsum := hasSum_integral_iUnion (μ := μG) (f := f) (s := fun h : H ↦ (h : G) • Δ)
    (fun h ↦ hΔ_meas.const_smul (h : G)) (pairwise_disjoint_smul_fundamentalDomain hΔ_bij)
    (by simpa [iUnion_smul_fundamentalDomain hΔ_bij] using hf)
  simpa [cosetDomainIntegral_def, iUnion_smul_fundamentalDomain hΔ_bij] using hsum

/-- For every integrable `f : G → E` and Borel fundamental domain `Δ`, the integral of `f` over `G`
equals the sum of its integrals over the translates `(h : G) • Δ` for `h ∈ H`. -/
theorem integral_eq_tsum_cosetDomainIntegral [DiscreteTopology H] (μG : Measure G) {Δ : Set G}
    (hΔ_meas : MeasurableSet Δ) (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ)
    {f : G → E} (hf : Integrable f μG) :
    ∫ g : G, f g ∂μG = ∑' h : H, ∫ g in ((h : G) • Δ), f g ∂μG :=
  (hasSum_cosetDomainIntegral μG hΔ_meas hΔ_bij hf).tsum_eq.symm

end CosetDecomposition

/-! ### Transfer of measurability, integrability, and integrals between `G ⧸ H` and `Δ` -/

section QuotientTransfer

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]

/-- A function `f : G ⧸ H → α` is Borel measurable if and only if the indicator
`Δ.indicator (f ∘ QuotientGroup.mk)` is Borel measurable on `G`. -/
theorem measurable_iff_indicator_comp_mk {α : Type*} [Zero α] [MeasurableSpace α]
    (hH : IsClosed (H : Set G)) {Δ : Set G} (hΔ_meas : MeasurableSet Δ)
    (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) (f : G ⧸ H → α) :
    Measurable f ↔ Measurable (Δ.indicator (f ∘ (QuotientGroup.mk : G → G ⧸ H))) := by
  constructor
  · intro hf
    exact (hf.comp QuotientGroup.continuous_mk.measurable).indicator hΔ_meas
  · intro h
    let e := fundamentalDomainMeasurableEquiv hH hΔ_meas hΔ_bij
    have hEq : f = (Δ.indicator (f ∘ (QuotientGroup.mk : G → G ⧸ H))) ∘ ((↑) : Δ → G) ∘ e.symm := by
      ext x
      simp only [comp_apply, indicator_of_mem (e.symm x).2]
      exact congrArg f (e.apply_symm_apply x).symm
    rw [hEq]
    exact h.comp (measurable_subtype_coe.comp e.symm.measurable)

private lemma measurePreserving_subtype_coe_restrict {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {s : Set α} (hs : MeasurableSet s) :
    MeasurePreserving ((↑) : s → α) (μ.comap ((↑) : s → α)) (μ.restrict s) where
  measurable := measurable_subtype_coe
  map_eq := map_comap_subtype_coe hs μ

/-- A function `f : G ⧸ H → E` is a.e. strongly measurable for the Weil quotient measure if and
only if `Δ.indicator (f ∘ QuotientGroup.mk)` is a.e. strongly measurable for `μG`. -/
theorem aestronglyMeasurable_iff_indicator_comp_mk {E : Type*} [TopologicalSpace E] [Zero E]
    (hH : IsClosed (H : Set G)) [DiscreteTopology H] (μG : Measure G) [μG.IsHaarMeasure]
    {Δ : Set G} (hΔ_meas : MeasurableSet Δ)
    (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) (f : G ⧸ H → E) :
    AEStronglyMeasurable f (weilQuotientMeasure hH μG (Measure.count : Measure H)) ↔
      AEStronglyMeasurable (Δ.indicator (f ∘ (QuotientGroup.mk : G → G ⧸ H))) μG := by
  let e := fundamentalDomainMeasurableEquiv hH hΔ_meas hΔ_bij
  have hmp_e := measurePreserving_fundamentalDomainMeasurableEquiv hH μG hΔ_meas hΔ_bij
  have hmp_coe := measurePreserving_subtype_coe_restrict μG hΔ_meas
  rw [← hmp_e.aestronglyMeasurable_comp_iff e.measurableEmbedding,
    aestronglyMeasurable_indicator_iff hΔ_meas,
    ← hmp_coe.aestronglyMeasurable_comp_iff (MeasurableEmbedding.subtype_coe hΔ_meas)]
  rfl

/-- A function `f : G ⧸ H → E` is integrable with respect to the Weil quotient measure if and only
if `f ∘ QuotientGroup.mk` is integrable on `Δ` with respect to `μG`. -/
theorem integrable_iff_integrableOn_comp_mk {E : Type*} [NormedAddCommGroup E]
    (hH : IsClosed (H : Set G)) [DiscreteTopology H] (μG : Measure G) [μG.IsHaarMeasure]
    {Δ : Set G} (hΔ_meas : MeasurableSet Δ)
    (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) (f : G ⧸ H → E) :
    Integrable f (weilQuotientMeasure hH μG (Measure.count : Measure H)) ↔
      IntegrableOn (f ∘ (QuotientGroup.mk : G → G ⧸ H)) Δ μG := by
  let e := fundamentalDomainMeasurableEquiv hH hΔ_meas hΔ_bij
  have hmp_e := measurePreserving_fundamentalDomainMeasurableEquiv hH μG hΔ_meas hΔ_bij
  have hmp_coe := measurePreserving_subtype_coe_restrict μG hΔ_meas
  rw [← hmp_e.integrable_comp_emb e.measurableEmbedding, IntegrableOn,
    ← hmp_coe.integrable_comp_emb (MeasurableEmbedding.subtype_coe hΔ_meas)]
  rfl

/-- A function `f : G ⧸ H → E` is integrable with respect to the Weil quotient measure if and only
if `Δ.indicator (f ∘ QuotientGroup.mk)` is integrable with respect to `μG`. -/
theorem integrable_iff_indicator_comp_mk {E : Type*} [NormedAddCommGroup E]
    (hH : IsClosed (H : Set G)) [DiscreteTopology H] (μG : Measure G) [μG.IsHaarMeasure]
    {Δ : Set G} (hΔ_meas : MeasurableSet Δ)
    (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) (f : G ⧸ H → E) :
    Integrable f (weilQuotientMeasure hH μG (Measure.count : Measure H)) ↔
      Integrable (Δ.indicator (f ∘ (QuotientGroup.mk : G → G ⧸ H))) μG :=
  (integrable_iff_integrableOn_comp_mk hH μG hΔ_meas hΔ_bij f).trans
    (integrable_indicator_iff hΔ_meas).symm

/-- For every `f : G ⧸ H → ℝ≥0∞`, the Lebesgue integral of `f` against the Weil quotient measure
equals the set Lebesgue integral of `f ∘ QuotientGroup.mk` over `Δ`. -/
theorem lintegral_quotient_eq_setLIntegral_fundamentalDomain (hH : IsClosed (H : Set G))
    [DiscreteTopology H] (μG : Measure G) [μG.IsHaarMeasure] {Δ : Set G}
    (hΔ_meas : MeasurableSet Δ) (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ)
    (f : G ⧸ H → ℝ≥0∞) :
    ∫⁻ x : G ⧸ H, f x ∂(weilQuotientMeasure hH μG (Measure.count : Measure H)) =
      ∫⁻ g in Δ, f (g : G ⧸ H) ∂μG := by
  let e := fundamentalDomainMeasurableEquiv hH hΔ_meas hΔ_bij
  have hmp_e := measurePreserving_fundamentalDomainMeasurableEquiv hH μG hΔ_meas hΔ_bij
  have hmp_coe := measurePreserving_subtype_coe_restrict μG hΔ_meas
  rw [← hmp_e.lintegral_comp_emb e.measurableEmbedding f,
    ← hmp_coe.lintegral_comp_emb (MeasurableEmbedding.subtype_coe hΔ_meas)
      (fun g : G ↦ f (g : G ⧸ H))]
  rfl

/-- For every `f : G ⧸ H → E`, the Bochner integral of `f` against the Weil quotient measure equals
the set integral of `f ∘ QuotientGroup.mk` over `Δ`. -/
theorem integral_quotient_eq_setIntegral_fundamentalDomain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hH : IsClosed (H : Set G)) [DiscreteTopology H] (μG : Measure G)
    [μG.IsHaarMeasure] {Δ : Set G} (hΔ_meas : MeasurableSet Δ)
    (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) (f : G ⧸ H → E) :
    ∫ x : G ⧸ H, f x ∂(weilQuotientMeasure hH μG (Measure.count : Measure H)) =
      ∫ g in Δ, f (g : G ⧸ H) ∂μG := by
  have hmp_e := measurePreserving_fundamentalDomainMeasurableEquiv hH μG hΔ_meas hΔ_bij
  rw [← hmp_e.integral_comp' f, ← integral_subtype_comap hΔ_meas (fun g : G ↦ f (g : G ⧸ H))]
  rfl

/-- For every `f : G ⧸ H → E`, the Bochner integral of `f` against the Weil quotient measure equals
the integral of `Δ.indicator (f ∘ QuotientGroup.mk)` over `G`. -/
theorem integral_quotient_eq_integral_indicator_fundamentalDomain {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hH : IsClosed (H : Set G)) [DiscreteTopology H] (μG : Measure G)
    [μG.IsHaarMeasure] {Δ : Set G} (hΔ_meas : MeasurableSet Δ)
    (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) (f : G ⧸ H → E) :
    ∫ x : G ⧸ H, f x ∂(weilQuotientMeasure hH μG (Measure.count : Measure H)) =
      ∫ g : G, Δ.indicator (f ∘ (QuotientGroup.mk : G → G ⧸ H)) g ∂μG := by
  rw [integral_quotient_eq_setIntegral_fundamentalDomain hH μG hΔ_meas hΔ_bij f,
    ← integral_indicator hΔ_meas]
  rfl

end QuotientTransfer

/-! ### Factorization of `H`-invariant functions and independence of fundamental domain -/

section DomainIndependence

section Factor

variable {G α : Type*} [Group G] {H : Subgroup G}

/-- The descent of a right `H`-invariant function `f : G → α` to the quotient `G ⧸ H`. -/
def quotientLiftInvariant (f : G → α) (hinv : ∀ (g : G) (h : H), f (g * (h : G)) = f g) :
    G ⧸ H → α :=
  Quotient.lift f fun g₁ g₂ hrel ↦ by
    have hmem : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hrel
    have heq : g₁ * (⟨g₁⁻¹ * g₂, hmem⟩ : H) = g₂ := by simp
    simpa [heq] using (hinv g₁ ⟨g₁⁻¹ * g₂, hmem⟩).symm

@[simp, grind =]
lemma quotientLiftInvariant_mk (f : G → α) (hinv : ∀ (g : G) (h : H), f (g * (h : G)) = f g)
    (g : G) :
    quotientLiftInvariant f hinv (g : G ⧸ H) = f g :=
  rfl

@[simp]
lemma quotientLiftInvariant_comp_mk (f : G → α)
    (hinv : ∀ (g : G) (h : H), f (g * (h : G)) = f g) :
    quotientLiftInvariant f hinv ∘ (QuotientGroup.mk : G → G ⧸ H) = f :=
  rfl

/-- Every right `H`-invariant function `f : G → α` factors uniquely through `QuotientGroup.mk`. -/
theorem exists_factor_quotientGroup_mk (f : G → α)
    (hinv : ∀ (g : G) (h : H), f (g * (h : G)) = f g) :
    ∃! fbar : G ⧸ H → α, f = fbar ∘ (QuotientGroup.mk : G → G ⧸ H) := by
  refine ⟨quotientLiftInvariant f hinv, rfl, fun fbar hfbar ↦ ?_⟩
  ext x
  induction x using QuotientGroup.induction_on with
  | H g => exact (congrFun hfbar g).symm

end Factor

section FactorMeasurability

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]

/-- A function `fbar : G ⧸ H → α` is Borel measurable if and only if its lift
`fbar ∘ QuotientGroup.mk` is Borel measurable on `G`. -/
theorem measurable_comp_quotientGroup_mk_iff {α : Type*} [MeasurableSpace α]
    (hH : IsClosed (H : Set G)) (fbar : G ⧸ H → α) :
    Measurable (fbar ∘ (QuotientGroup.mk : G → G ⧸ H)) ↔ Measurable fbar := by
  have : IsClosed (H : Set G) := hH
  refine ⟨fun hf ↦ ?_, fun hfbar ↦ hfbar.comp QuotientGroup.continuous_mk.measurable⟩
  obtain ⟨c, hc⟩ := exists_isBorelRightInverse_of_isOpenMap
    (QuotientGroup.continuous_mk (N := H)) QuotientGroup.isOpenMap_coe QuotientGroup.mk_surjective
  have heq : fbar = (fbar ∘ (QuotientGroup.mk : G → G ⧸ H)) ∘ c := by
    ext x; simp [hc.apply_eq]
  rw [heq]
  exact hf.comp hc.measurable

/-- An `H`-invariant function `f : G → α` is Borel measurable on `G` if and only if its descent
`quotientLiftInvariant f hinv` is Borel measurable on `G ⧸ H`. -/
theorem measurable_quotientLiftInvariant_iff {α : Type*} [MeasurableSpace α]
    (hH : IsClosed (H : Set G)) (f : G → α) (hinv : ∀ (g : G) (h : H), f (g * (h : G)) = f g) :
    Measurable (quotientLiftInvariant f hinv) ↔ Measurable f :=
  (measurable_comp_quotientGroup_mk_iff hH (quotientLiftInvariant f hinv)).symm

/-- A function `fbar : G ⧸ H → E` is a.e. strongly measurable for the Weil quotient measure if and
only if its lift `fbar ∘ QuotientGroup.mk` is a.e. strongly measurable for `μG`. -/
theorem aestronglyMeasurable_comp_quotientGroup_mk_iff {E : Type*} [TopologicalSpace E] [Zero E]
    (hH : IsClosed (H : Set G)) [DiscreteTopology H] (μG : Measure G) [μG.IsHaarMeasure]
    (fbar : G ⧸ H → E) :
    AEStronglyMeasurable (fbar ∘ (QuotientGroup.mk : G → G ⧸ H)) μG ↔
      AEStronglyMeasurable fbar (weilQuotientMeasure hH μG (Measure.count : Measure H)) := by
  refine ⟨fun hf ↦ ?_, fun hfbar ↦
    hfbar.comp_quasiMeasurePreserving (quasiMeasurePreserving_quotientGroup_mk hH μG)⟩
  obtain ⟨Δ, hΔ_meas, hΔ_bij⟩ := exists_measurable_bijOn_quotientGroup_mk hH
  rw [aestronglyMeasurable_iff_indicator_comp_mk hH μG hΔ_meas hΔ_bij,
    aestronglyMeasurable_indicator_iff hΔ_meas]
  exact hf.restrict

/-- An `H`-invariant function `f : G → E` is a.e. strongly measurable for `μG` if and only if its
descent `quotientLiftInvariant f hinv` is a.e. strongly measurable for the Weil quotient measure.
-/
theorem aestronglyMeasurable_quotientLiftInvariant_iff {E : Type*} [TopologicalSpace E] [Zero E]
    (hH : IsClosed (H : Set G)) [DiscreteTopology H] (μG : Measure G) [μG.IsHaarMeasure]
    (f : G → E) (hinv : ∀ (g : G) (h : H), f (g * (h : G)) = f g) :
    AEStronglyMeasurable (quotientLiftInvariant f hinv)
        (weilQuotientMeasure hH μG (Measure.count : Measure H)) ↔
      AEStronglyMeasurable f μG :=
  (aestronglyMeasurable_comp_quotientGroup_mk_iff hH μG (quotientLiftInvariant f hinv)).symm

end FactorMeasurability

section Independence

variable {G E : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [DiscreteTopology H] [NormedAddCommGroup E]

/-- For an `H`-invariant function `f : G → E`, integrability on a Borel fundamental domain `Δ` is
independent of the choice of Borel fundamental domain. -/
theorem integrableOn_fundamentalDomain_iff (μG : Measure G) [μG.IsMulLeftInvariant]
    {Δ Δ' : Set G} (hΔ_meas : MeasurableSet Δ)
    (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) (hΔ'_meas : MeasurableSet Δ')
    (hΔ'_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ' univ) {f : G → E}
    (hinv : ∀ (g : G) (h : H), f (g * (h : G)) = f g) :
    IntegrableOn f Δ μG ↔ IntegrableOn f Δ' μG := by
  have : Countable H := countable_of_discreteTopology
  exact (isFundamentalDomain_of_bijOn_quotientGroup_mk μG hΔ_meas hΔ_bij).integrableOn_iff
    (isFundamentalDomain_of_bijOn_quotientGroup_mk μG hΔ'_meas hΔ'_bij) fun h g ↦ by
      rw [Subgroup.smul_def, smul_eq_mul, mul_comm, hinv]

/-- For an `H`-invariant function `f : G → E`, integrability of `Δ.indicator f` is independent of
the choice of Borel fundamental domain `Δ`. -/
theorem integrable_indicator_fundamentalDomain_iff (μG : Measure G) [μG.IsMulLeftInvariant]
    {Δ Δ' : Set G} (hΔ_meas : MeasurableSet Δ)
    (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) (hΔ'_meas : MeasurableSet Δ')
    (hΔ'_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ' univ) {f : G → E}
    (hinv : ∀ (g : G) (h : H), f (g * (h : G)) = f g) :
    Integrable (Δ.indicator f) μG ↔ Integrable (Δ'.indicator f) μG := by
  rw [integrable_indicator_iff hΔ_meas, integrable_indicator_iff hΔ'_meas]
  exact integrableOn_fundamentalDomain_iff μG hΔ_meas hΔ_bij hΔ'_meas hΔ'_bij hinv

/-- For an `H`-invariant function `f : G → E`, the integral `∫ g in Δ, f g ∂μG` is independent of
the choice of Borel fundamental domain `Δ`. -/
theorem setIntegral_fundamentalDomain_eq [NormedSpace ℝ E] (μG : Measure G)
    [μG.IsMulLeftInvariant] {Δ Δ' : Set G} (hΔ_meas : MeasurableSet Δ)
    (hΔ_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ univ) (hΔ'_meas : MeasurableSet Δ')
    (hΔ'_bij : BijOn (QuotientGroup.mk : G → G ⧸ H) Δ' univ) {f : G → E}
    (hinv : ∀ (g : G) (h : H), f (g * (h : G)) = f g) :
    ∫ g in Δ, f g ∂μG = ∫ g in Δ', f g ∂μG := by
  have : Countable H := countable_of_discreteTopology
  exact (isFundamentalDomain_of_bijOn_quotientGroup_mk μG hΔ_meas hΔ_bij).setIntegral_eq
    (isFundamentalDomain_of_bijOn_quotientGroup_mk μG hΔ'_meas hΔ'_bij) fun h g ↦ by
      rw [Subgroup.smul_def, smul_eq_mul, mul_comm, hinv]

end Independence

end DomainIndependence

end

end MeasureTheory
