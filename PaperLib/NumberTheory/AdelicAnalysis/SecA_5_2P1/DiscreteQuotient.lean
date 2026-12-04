/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Constructions.OpenSection
public import PaperLib.NumberTheory.AdelicAnalysis.SecA_5_2P1.Defs
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.Topology.Algebra.Group.Quotient

import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Transfer of $D$-, $D'$-, and $D''$-sequences along discrete quotients

This file establishes the Lusin–Suslin Borel image lemma for second-countable locally compact
Hausdorff spaces, constructs the canonical quotient Haar measure $\mu_{G/H}$ on $G / H$ for a
discrete normal subgroup $H$ of a second-countable locally compact Hausdorff unimodular group $G$
without requiring $G / H$ to be compact, proves the local measure identity
$$\mu_G(q^{-1}(A) \cap E) = \mu_{G/H}(A)$$
on injective Borel sets $E$ (and its outer-measure extension to arbitrary subsets of $E$), and
establishes bidirectional transfer of $D$-, Borel $D$-, $D'$-, and $D''$-sequences between $G$ and
$G / H$.

## Main results

* `MeasureTheory.measurableSet_image_of_continuousOn_injOn_locallyCompact`: Lusin–Suslin theorem
  for second-countable locally compact Hausdorff spaces.
* `MeasureTheory.measurableSet_image_quotientGroup_mk_of_injOn` /
  `MeasureTheory.measurableSet_image_quotientAddGroup_mk_of_injOn`: Borel images under the
  quotient projection `G → G ⧸ H` on injective Borel subsets.
* `MeasureTheory.exists_open_symmetric_injOn_mul_inv_quotientGroup_mk` (and additive counterpart):
  existence of a precompact open symmetric neighborhood `E` of the identity such that `q` is
  injective on `E * E⁻¹`.
* `MeasureTheory.quotientHaarMeasure` (and `MeasureTheory.addQuotientHaarMeasure`): canonical
  Haar measure on `G ⧸ H` induced by a bi-invariant Haar measure on `G` and a Borel fundamental
  domain for the discrete normal subgroup `H`, without any compactness or finite-measure assumption
  on `G ⧸ H`.
* `MeasureTheory.isMulLeftInvariant_quotientHaarMeasure` and
  `MeasureTheory.isHaarMeasure_quotientHaarMeasure` (and additive counterparts): left-invariance
  and Haar measure property of `quotientHaarMeasure μ H` for any Borel measurable space on `G ⧸ H`.
* `MeasureTheory.measure_preimage_inter_eq_quotientHaarMeasure` and
  `MeasureTheory.measure_eq_quotientHaarMeasure_image_of_injOn` (and additive counterparts): local
  measure identity on injective Borel sets and its outer-measure extension to arbitrary subsets.
* `MeasureTheory.isDSequence_preimage_inter_iff_quotientGroup`,
  `MeasureTheory.isBorelDSequence_preimage_inter_iff_quotientGroup`,
  `MeasureTheory.isDPrimeSequence_preimage_inter_iff_quotientGroup`,
  `MeasureTheory.isDDoublePrimeSequence_preimage_inter_iff_quotientGroup` (and additive
  counterparts): exact bidirectional transfer of $D$-, Borel $D$-, $D'$-, and $D''$-sequences
  between `G` and `G ⧸ H`.
* `MeasureTheory.exists_open_symmetric_isDPrimeSequence_quotientGroup_iff`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_quotientGroup_iff`,
  `MeasureTheory.exists_open_symmetric_isDDoublePrimeSequence_one_mem_quotientGroup_iff` (and
  additive counterparts): existence equivalence for open symmetric $D'$- and $D''$-sequences
  between `G` and `G ⧸ H` for arbitrary Haar measures.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Pointwise NNReal ENNReal

namespace MeasureTheory

/-! ### Lusin–Suslin for second-countable locally compact Hausdorff spaces -/

section LusinSuslin

/-- **Lusin–Suslin for locally compact second-countable Hausdorff spaces.** If `X` and `Y` are
Hausdorff, `X` is locally compact and second countable, and `f : X → Y` is continuous and injective
on a Borel set `s`, then `f '' s` is Borel measurable in `Y`. -/
theorem measurableSet_image_of_continuousOn_injOn_locallyCompact
    {X Y : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {s : Set X} (hs : MeasurableSet s) {f : X → Y}
    (hf : ContinuousOn f s) (hinj : Set.InjOn f s) :
    MeasurableSet (f '' s) := by
  let _ : PolishSpace X :=
    TopologicalSpace.polishSpace_of_locallyCompact_secondCountable X
  exact hs.image_of_continuousOn_injOn hf hinj

/-- If `H` is a closed normal subgroup of a second-countable locally compact Hausdorff group `G`
and the quotient map `q : G → G ⧸ H` is injective on a Borel set `s`, then `q '' s` is Borel
measurable in `G ⧸ H`. -/
@[to_additive
/-- If `H` is a closed normal subgroup of a second-countable locally compact Hausdorff additive
group `G` and the quotient map `q : G → G ⧸ H` is injective on a Borel set `s`, then `q '' s` is
Borel measurable in `G ⧸ H`. -/]
theorem measurableSet_image_quotientGroup_mk_of_injOn
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) [H.Normal] [IsClosed (H : Set G)]
    [MeasurableSpace (G ⧸ H)] [OpensMeasurableSpace (G ⧸ H)]
    {s : Set G} (hs : MeasurableSet s)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) s) :
    MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' s) :=
  measurableSet_image_of_continuousOn_injOn_locallyCompact hs
    QuotientGroup.continuous_mk.continuousOn hinj

end LusinSuslin

/-! ### Small injective neighborhoods for discrete subgroups -/

section SmallNeighborhood

variable {G : Type*} [Group G]

/-- Injectivity of `QuotientGroup.mk : G → G ⧸ H` on `E` is equivalent to `E⁻¹ * E ∩ H ⊆ {1}`. -/
@[to_additive
/-- Injectivity of `QuotientAddGroup.mk : G → G ⧸ H` on `E` is equivalent to
`(-E) + E ∩ H ⊆ {0}`. -/]
theorem injOn_quotientGroup_mk_iff {H : Subgroup G} {E : Set G} :
    Set.InjOn (QuotientGroup.mk : G → G ⧸ H) E ↔
      ∀ x ∈ E, ∀ y ∈ E, x⁻¹ * y ∈ H → x = y :=
  ⟨fun hinj _ hx _ hy hxy ↦ hinj hx hy (QuotientGroup.eq.mpr hxy),
   fun h x hx y hy hq ↦ h x hx y hy (QuotientGroup.eq.mp hq)⟩

@[to_additive]
private lemma image_quotientGroup_mk_preimage_inter {H : Subgroup G} {E : Set G}
    {A : Set (G ⧸ H)} (hA : A ⊆ (QuotientGroup.mk : G → G ⧸ H) '' E) :
    (QuotientGroup.mk : G → G ⧸ H) '' ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' A ∩ E) = A := by
  rw [Set.image_preimage_inter, Set.inter_eq_left.mpr hA]

/-- If `q : G → G ⧸ H` is injective on `E` and `S ⊆ E`, then `q ⁻¹' (q '' S) ∩ E = S`. -/
@[to_additive
/-- If `q : G → G ⧸ H` is injective on `E` and `S ⊆ E`, then `q ⁻¹' (q '' S) ∩ E = S`. -/]
theorem preimage_image_quotientGroup_mk_inter {H : Subgroup G} {E S : Set G}
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) E) (hS : S ⊆ E) :
    (QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) '' S) ∩ E = S := by
  ext x
  exact ⟨fun ⟨⟨y, hy, hyx⟩, hx⟩ ↦ (hinj (hS hy) hx hyx) ▸ hy, fun hx ↦ ⟨⟨x, hx, rfl⟩, hS hx⟩⟩

/-- For any normal subgroup `H` and subset `S ⊆ G`, the image of `S * S⁻¹` under
`QuotientGroup.mk` equals `(q '' S) * (q '' S)⁻¹`. -/
@[to_additive
/-- For any normal additive subgroup `H` and subset `S ⊆ G`, the image of `S + (-S)` under
`QuotientAddGroup.mk` equals `(q '' S) + (-(q '' S))`. -/]
theorem image_quotientGroup_mk_mul_inv {H : Subgroup G} [H.Normal] (S : Set G) :
    (QuotientGroup.mk : G → G ⧸ H) '' (S * S⁻¹) =
      ((QuotientGroup.mk : G → G ⧸ H) '' S) * ((QuotientGroup.mk : G → G ⧸ H) '' S)⁻¹ := by
  ext z
  simp only [Set.mem_image, Set.mem_mul, Set.mem_inv]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨(a : G ⧸ H), ⟨a, ha, rfl⟩, (b : G ⧸ H), ⟨b⁻¹, hb, by rw [QuotientGroup.mk_inv]⟩,
      by rw [QuotientGroup.mk_mul]⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, y, ⟨b, hb, hby⟩, rfl⟩
    have hy' : y = (b : G ⧸ H)⁻¹ := by simpa using (congrArg Inv.inv hby).symm
    exact ⟨a * b⁻¹, ⟨a, ha, b⁻¹, by simpa using hb, rfl⟩,
      by rw [hy', QuotientGroup.mk_mul, QuotientGroup.mk_inv]⟩

/-- For a discrete subgroup `H` of a locally compact Hausdorff topological group `G`, there exists
an open symmetric neighborhood `E` of `1` with compact closure such that `QuotientGroup.mk` is
injective on `E * E⁻¹` (and in particular on `E`). -/
@[to_additive
/-- For a discrete additive subgroup `H` of a locally compact Hausdorff additive topological group
`G`, there exists an open symmetric neighborhood `E` of `0` with compact closure such that
`QuotientAddGroup.mk` is injective on `E + (-E)` (and in particular on `E`). -/]
theorem exists_open_symmetric_injOn_mul_inv_quotientGroup_mk
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    (H : Subgroup G) [DiscreteTopology H] :
    ∃ E : Set G, IsOpen E ∧ (1 : G) ∈ E ∧ E⁻¹ = E ∧ IsCompact (closure E) ∧
      Set.InjOn (QuotientGroup.mk : G → G ⧸ H) (E * E⁻¹) := by
  have hdisc : IsDiscrete (H : Set G) := isDiscrete_iff_discreteTopology.mpr ‹_›
  obtain ⟨U₀, hU₀_nhds, hU₀_eq⟩ := nhds_inter_eq_singleton_of_mem_discrete hdisc H.one_mem
  obtain ⟨W₁, hW₁_nhds, _, hW₁_symm, hW₁_mul⟩ := exists_closed_nhds_one_inv_eq_mul_subset hU₀_nhds
  obtain ⟨W₂, hW₂_nhds, _, hW₂_symm, hW₂_mul⟩ := exists_closed_nhds_one_inv_eq_mul_subset hW₁_nhds
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨V, hV_sub, hV_open, hV_one⟩ := mem_nhds_iff.mp (Filter.inter_mem hW₂_nhds hK_nhds)
  refine ⟨V ∩ V⁻¹, hV_open.inter hV_open.inv, ⟨hV_one, by simpa using hV_one⟩,
    by simp [Set.inter_comm], ?_, ?_⟩
  · exact hK_comp.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.inter_subset_left.trans (hV_sub.trans Set.inter_subset_right))
        hK_comp.isClosed)
  · rw [injOn_quotientGroup_mk_iff]
    rintro x ⟨a₁, ha₁, b₁, hb₁, rfl⟩ y ⟨a₂, ha₂, b₂, hb₂, rfl⟩ hH
    have hmemW₂ : ∀ z ∈ (V ∩ V⁻¹)⁻¹, z ∈ W₂ := fun z hz ↦ by
      have hzV : z⁻¹⁻¹ ∈ V := hz.2; rw [inv_inv] at hzV; exact (hV_sub hzV).1
    have hinvW₂ : ∀ z ∈ W₂, z⁻¹ ∈ W₂ := fun z hz ↦ by
      rw [← hW₂_symm]; exact Set.inv_mem_inv.mpr hz
    have h1 : (a₁ * b₁)⁻¹ ∈ W₁ := by
      rw [mul_inv_rev]
      exact hW₂_mul ⟨b₁⁻¹, hinvW₂ b₁ (hmemW₂ b₁ hb₁), a₁⁻¹, hinvW₂ a₁ (hV_sub ha₁.1).1, rfl⟩
    have h2 : a₂ * b₂ ∈ W₁ := hW₂_mul ⟨a₂, (hV_sub ha₂.1).1, b₂, hmemW₂ b₂ hb₂, rfl⟩
    exact eq_of_inv_mul_eq_one (Set.mem_singleton_iff.mp
      (hU₀_eq.subset ⟨hW₁_mul ⟨(a₁ * b₁)⁻¹, h1, a₂ * b₂, h2, rfl⟩, hH⟩))

end SmallNeighborhood

/-! ### Canonical quotient Haar measure without compactness of `G / H` -/

section QuotientHaarMeasure

variable {G : Type*} [Group G]

@[to_additive]
private theorem smul_op_ne_self_of_ne_one (H : Subgroup G) (x : G) {h : H.op} (hh : h ≠ 1) :
    h • x ≠ x := by
  intro hx
  have h1 : x * MulOpposite.unop h.1 = x := hx
  have h2 : x * MulOpposite.unop h.1 = x * 1 := by rwa [mul_one]
  exact hh (Subtype.ext (MulOpposite.unop_injective (mul_left_cancel h2)))

@[to_additive]
private lemma quotientGroup_mk_smul_op (H : Subgroup G) (h : H.op) (x : G) :
    (QuotientGroup.mk : G → G ⧸ H) (h • x) = (QuotientGroup.mk : G → G ⧸ H) x :=
  QuotientGroup.eq.mpr (by
    change (x * MulOpposite.unop h.1)⁻¹ * x ∈ H
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
    exact H.inv_mem h.2)

variable [TopologicalSpace G]

@[to_additive]
private theorem countable_of_discreteTopology_subgroup [SecondCountableTopology G]
    (H : Subgroup G) [DiscreteTopology H] : Countable H := by
  let _ : SecondCountableTopology H := inferInstance
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

@[to_additive countable_addOp_of_discreteTopology]
private theorem countable_op_of_discreteTopology [SecondCountableTopology G]
    (H : Subgroup G) [DiscreteTopology H] : Countable H.op := by
  let _ : Countable H := countable_of_discreteTopology_subgroup H
  refine Function.Injective.countable (f := fun x : H.op ↦ (⟨MulOpposite.unop x.1, x.2⟩ : H)) ?_
  intro x y hxy
  exact Subtype.ext (MulOpposite.unop_injective (congrArg Subtype.val hxy))

variable [IsTopologicalGroup G]

@[to_additive]
private theorem properlyDiscontinuousSMul_op_of_discreteTopology
    (H : Subgroup G) [DiscreteTopology H] : ProperlyDiscontinuousSMul H.op G :=
  H.properlyDiscontinuousSMul_opposite_of_tendsto_cofinite <|
    H.tendsto_coe_cofinite_of_isDiscrete <| isDiscrete_iff_discreteTopology.mpr ‹_›

variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]

@[to_additive]
private theorem exists_seq_isOpen_disjoint_smul_op (H : Subgroup G) [DiscreteTopology H] :
    ∃ V : ℕ → Set G, (∀ n, IsOpen (V n)) ∧
      (∀ n (h : H.op), h ≠ 1 → Disjoint (h • V n) (V n)) ∧ ∀ x : G, ∃ n, x ∈ V n := by
  let _ : ProperlyDiscontinuousSMul H.op G := properlyDiscontinuousSMul_op_of_discreteTopology H
  obtain ⟨b, hbc, -, hb⟩ := TopologicalSpace.exists_countable_basis G
  let S : Set (Set G) := insert ∅ {U ∈ b | ∀ h : H.op, h ≠ 1 → Disjoint (h • U) U}
  have hSc : S.Countable := (hbc.mono (Set.sep_subset _ _)).insert ∅
  obtain ⟨V, hV⟩ := hSc.exists_eq_range (Set.insert_nonempty _ _)
  have hVS : ∀ n, V n ∈ S := fun n ↦ by rw [hV]; exact Set.mem_range_self n
  refine ⟨V, fun n ↦ (hVS n).elim (fun h ↦ by rw [h]; exact isOpen_empty) (fun h ↦ hb.isOpen h.1),
    fun n h hh ↦ (hVS n).elim (fun hE ↦ by simp [hE]) (fun hS ↦ hS.2 h hh), fun x ↦ ?_⟩
  obtain ⟨U, hU, hUx⟩ := ProperlyDiscontinuousSMul.exists_nhds_disjoint_image H.op x
  obtain ⟨W, hWb, hxW, hWU⟩ := hb.mem_nhds_iff.mp hU
  have hWS : W ∈ S := Set.mem_insert_of_mem _ ⟨hWb, fun h hh ↦ by
    rw [← Set.image_smul]
    exact (hUx h (smul_op_ne_self_of_ne_one H x hh)).mono (Set.image_mono hWU) hWU⟩
  obtain ⟨n, hn⟩ : W ∈ Set.range V := by rwa [← hV]
  exact ⟨n, hn ▸ hxW⟩

variable [MeasurableSpace G] [BorelSpace G]

/-- Every discrete subgroup `H` of a second-countable locally compact Hausdorff group `G` admits
a Borel fundamental domain `𝓕` for the right action of `H` on `G` with pairwise disjoint
`H`-translates. -/
@[to_additive exists_isAddFundamentalDomain_op_of_discreteTopology
/-- Every discrete additive subgroup `H` of a second-countable locally compact Hausdorff additive
group `G` admits a Borel fundamental domain `𝓕` for the right action of `H` on `G` with pairwise
disjoint `H`-translates. -/]
theorem exists_isFundamentalDomain_op_of_discreteTopology
    (μ : Measure G) (H : Subgroup G) [DiscreteTopology H] :
    ∃ 𝓕 : Set G, MeasurableSet 𝓕 ∧
      (Pairwise fun h₁ h₂ : H.op ↦ Disjoint (h₁ • 𝓕) (h₂ • 𝓕)) ∧
      IsFundamentalDomain H.op 𝓕 μ := by
  classical
  let _ : Countable H.op := countable_op_of_discreteTopology H
  obtain ⟨V, hVo, hVd, hVcov⟩ := exists_seq_isOpen_disjoint_smul_op H
  let 𝓕 : Set G := ⋃ n, V n \ ⋃ k < n, ⋃ h : H.op, h • V k
  have hmem : ∀ {y}, y ∈ 𝓕 ↔ ∃ n, y ∈ V n ∧ ∀ k < n, ∀ h : H.op, y ∉ h • V k := by
    intro y; simp [𝓕]
  have hdisj : Pairwise fun h₁ h₂ : H.op ↦ Disjoint (h₁ • 𝓕) (h₂ • 𝓕) := by
    intro h₁ h₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba : h₂ • b = h₁ • a⟩
    obtain ⟨n, han, hn⟩ := hmem.mp ha
    obtain ⟨m, hbm, hm⟩ := hmem.mp hb
    have hb' : b = (h₂⁻¹ * h₁) • a := by rw [mul_smul, ← hba, inv_smul_smul]
    have ha' : a = (h₁⁻¹ * h₂) • b := by rw [mul_smul, hba, inv_smul_smul]
    rcases lt_trichotomy n m with hnm | rfl | hmn
    · exact hm n hnm _ (hb' ▸ Set.smul_mem_smul_set han)
    · refine Set.disjoint_left.mp (hVd n (h₂⁻¹ * h₁) ?_) (hb' ▸ Set.smul_mem_smul_set han) hbm
      rwa [Ne, inv_mul_eq_one, eq_comm]
    · exact hn m hmn _ (ha' ▸ Set.smul_mem_smul_set hbm)
  have hmeas : MeasurableSet 𝓕 :=
    MeasurableSet.iUnion fun n ↦ (hVo n).measurableSet.diff <|
      MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iUnion fun h ↦ ((hVo k).smul h).measurableSet
  refine ⟨𝓕, hmeas, hdisj, ⟨hmeas.nullMeasurableSet, ?_, fun h₁ h₂ hne ↦ (hdisj hne).aedisjoint⟩⟩
  refine measure_mono_null (fun x hx ↦ ?_) (measure_empty (μ := μ))
  exfalso
  have hex : ∃ n, ∃ h : H.op, h • x ∈ V n := (hVcov x).imp fun n hn ↦ ⟨1, by rwa [one_smul]⟩
  obtain ⟨h, hh⟩ := Nat.find_spec hex
  refine hx ⟨h, hmem.mpr ⟨Nat.find hex, hh, fun k hk h' ⟨y, hy, hyx⟩ ↦ ?_⟩⟩
  exact Nat.find_min hex hk ⟨h'⁻¹ * h, by rwa [mul_smul, ← hyx, inv_smul_smul]⟩

/-- Canonical quotient measure `μ_{G/H}` on `G ⧸ H` for a discrete normal subgroup `H` of a
second-countable locally compact Hausdorff group `G`, constructed as `(μ.restrict 𝓕).map q` for a
Borel fundamental domain `𝓕` of `H.op` on `G`. -/
@[to_additive addQuotientHaarMeasure
/-- Canonical additive quotient measure `μ_{G/H}` on `G ⧸ H` for a discrete normal additive
subgroup `H` of a second-countable locally compact Hausdorff additive group `G`, constructed as
`(μ.restrict 𝓕).map q` for a Borel fundamental domain `𝓕` of `H.op` on `G`. -/]
noncomputable def quotientHaarMeasure (μ : Measure G) (H : Subgroup G) [DiscreteTopology H]
    [MeasurableSpace (G ⧸ H)] : Measure (G ⧸ H) :=
  (μ.restrict (exists_isFundamentalDomain_op_of_discreteTopology μ H).choose).map
    (QuotientGroup.mk : G → G ⧸ H)

/-- The canonical quotient measure `quotientHaarMeasure μ H` is left-invariant whenever `μ` is
bi-invariant on `G`. -/
@[to_additive isAddLeftInvariant_addQuotientHaarMeasure
/-- The canonical additive quotient measure `addQuotientHaarMeasure μ H` is left-invariant whenever
`μ` is bi-invariant on `G`. -/]
theorem isMulLeftInvariant_quotientHaarMeasure
    (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (H : Subgroup G) [H.Normal] [DiscreteTopology H]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] :
    (quotientHaarMeasure μ H).IsMulLeftInvariant := by
  let _ : Countable H.op := countable_op_of_discreteTopology H
  have h𝓕_fd : IsFundamentalDomain H.op
      (exists_isFundamentalDomain_op_of_discreteTopology μ H).choose μ :=
    (exists_isFundamentalDomain_op_of_discreteTopology μ H).choose_spec.2.2
  set 𝓕 := (exists_isFundamentalDomain_op_of_discreteTopology μ H).choose
  have hq_meas : Measurable (QuotientGroup.mk : G → G ⧸ H) :=
    QuotientGroup.continuous_mk.measurable
  rw [← forall_measure_preimage_mul_iff]
  intro z A hA
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  have hpre_meas : MeasurableSet ((fun y : G ⧸ H ↦ (g : G ⧸ H) * y) ⁻¹' A) :=
    (continuous_const.mul continuous_id).measurable hA
  rw [quotientHaarMeasure, Measure.map_apply hq_meas hpre_meas,
    Measure.map_apply hq_meas hA, Measure.restrict_apply (hq_meas hpre_meas),
    Measure.restrict_apply (hq_meas hA)]
  have hset : (QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((fun y : G ⧸ H ↦ (g : G ⧸ H) * y) ⁻¹' A) ∩ 𝓕 =
      (fun x : G ↦ g * x) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' A ∩ g • 𝓕) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, QuotientGroup.mk_mul,
      Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, inv_mul_cancel_left]
  rw [hset, measure_preimage_mul]
  exact (h𝓕_fd.smul_of_comm g).measure_set_eq h𝓕_fd (hq_meas hA) fun h ↦ by
    ext x; simp only [Set.mem_preimage, quotientGroup_mk_smul_op]

/-- **Local measure identity on injective Borel sets.** For a right-invariant measure `μ` on `G`, a
discrete subgroup `H`, a Borel set `E ⊆ G` on which `q : G → G ⧸ H` is injective, and any Borel set
`A ⊆ q '' E`, we have `μ (q ⁻¹' A ∩ E) = (quotientHaarMeasure μ H) A`. -/
@[to_additive measure_preimage_inter_eq_addQuotientHaarMeasure
/-- **Local additive measure identity on injective Borel sets.** For a right-invariant measure `μ`
on `G`, a discrete additive subgroup `H`, a Borel set `E ⊆ G` on which `q : G → G ⧸ H` is
injective, and any Borel set `A ⊆ q '' E`, we have
`μ (q ⁻¹' A ∩ E) = (addQuotientHaarMeasure μ H) A`. -/]
theorem measure_preimage_inter_eq_quotientHaarMeasure
    (μ : Measure G) [μ.IsMulRightInvariant]
    (H : Subgroup G) [DiscreteTopology H]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    {E : Set G} (hE : MeasurableSet E)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) E)
    {A : Set (G ⧸ H)} (hA : MeasurableSet A)
    (hAE : A ⊆ (QuotientGroup.mk : G → G ⧸ H) '' E) :
    μ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' A ∩ E) = quotientHaarMeasure μ H A := by
  let _ : Countable H.op := countable_op_of_discreteTopology H
  have hspec := (exists_isFundamentalDomain_op_of_discreteTopology μ H).choose_spec
  set 𝓕 := (exists_isFundamentalDomain_op_of_discreteTopology μ H).choose
  have hq_meas : Measurable (QuotientGroup.mk : G → G ⧸ H) :=
    QuotientGroup.continuous_mk.measurable
  set q : G → G ⧸ H := QuotientGroup.mk
  have hLHS : μ (q ⁻¹' A ∩ E) = ∑' h : H.op, μ (q ⁻¹' A ∩ E ∩ h • 𝓕) := by
    have hmeas_inter : MeasurableSet (q ⁻¹' A ∩ E) := (hq_meas hA).inter hE
    conv_lhs => rw [← hspec.2.2.sum_restrict]
    rw [Measure.sum_apply _ hmeas_inter]
    exact tsum_congr fun h ↦ Measure.restrict_apply hmeas_inter
  have hRHS : quotientHaarMeasure μ H A = ∑' h : H.op, μ (q ⁻¹' A ∩ 𝓕 ∩ h⁻¹ • E) := by
    rw [quotientHaarMeasure, Measure.map_apply hq_meas hA, Measure.restrict_apply (hq_meas hA)]
    have hdisj : Pairwise (Function.onFun Disjoint fun h : H.op ↦ q ⁻¹' A ∩ 𝓕 ∩ h⁻¹ • E) := by
      intro h₁ h₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro x ⟨_, ⟨y₁, hy₁, hy₁x⟩⟩ ⟨_, ⟨y₂, hy₂, hy₂x⟩⟩
      have hq1 : q x = q y₁ := by rw [← hy₁x]; exact quotientGroup_mk_smul_op H h₁⁻¹ y₁
      have hq2 : q x = q y₂ := by rw [← hy₂x]; exact quotientGroup_mk_smul_op H h₂⁻¹ y₂
      have hy_eq : y₁ = y₂ := hinj hy₁ hy₂ (hq1.symm.trans hq2)
      subst hy_eq
      have hmul : y₁ * MulOpposite.unop h₁⁻¹.1 = y₁ * MulOpposite.unop h₂⁻¹.1 :=
        hy₁x.trans hy₂x.symm
      exact hne (inv_injective (Subtype.ext (MulOpposite.unop_injective (mul_left_cancel hmul))))
    have hcov : q ⁻¹' A ∩ 𝓕 = ⋃ h : H.op, (q ⁻¹' A ∩ 𝓕 ∩ h⁻¹ • E) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun ⟨hxA, hx𝓕⟩ ↦ ?_, fun ⟨_, ⟨hxA, hx𝓕⟩, _⟩ ↦ ⟨hxA, hx𝓕⟩⟩
      obtain ⟨y, hyE, hyq⟩ := hAE hxA
      refine ⟨(⟨MulOpposite.op (y⁻¹ * x), QuotientGroup.eq.mp hyq⟩ : H.op)⁻¹,
        ⟨hxA, hx𝓕⟩, y, hyE, ?_⟩
      rw [inv_inv]; change y * (y⁻¹ * x) = x; simp
    conv_lhs => rw [hcov]
    rw [measure_iUnion hdisj fun h ↦ ((hq_meas hA).inter hspec.1).inter (hE.const_smul h⁻¹)]
  rw [hLHS, hRHS]
  refine tsum_congr fun h ↦ ?_
  have hinv_eq : h⁻¹ • (q ⁻¹' A ∩ E ∩ h • 𝓕) = q ⁻¹' A ∩ 𝓕 ∩ h⁻¹ • E := by
    ext x
    simp only [Set.mem_smul_set_iff_inv_smul_mem, inv_inv, Set.mem_inter_iff, Set.mem_preimage,
      inv_smul_smul]
    rw [show q (h • x) = q x from quotientGroup_mk_smul_op H h x]
    tauto
  rw [← hinv_eq]
  change μ (q ⁻¹' A ∩ E ∩ h • 𝓕) = μ ((fun g ↦ g * MulOpposite.unop h⁻¹.1) '' _)
  rw [Set.image_mul_right, measure_preimage_mul_right]

/-- For a Borel set `E` on which `q : G → G ⧸ H` is injective and any Borel set `S ⊆ E`,
`μ S = (quotientHaarMeasure μ H) (q '' S)`. -/
@[to_additive measure_eq_addQuotientHaarMeasure_image_of_measurableSet
/-- For a Borel set `E` on which `q : G → G ⧸ H` is injective and any Borel set `S ⊆ E`,
`μ S = (addQuotientHaarMeasure μ H) (q '' S)`. -/]
theorem measure_eq_quotientHaarMeasure_image_of_measurableSet
    (μ : Measure G) [μ.IsMulRightInvariant]
    (H : Subgroup G) [H.Normal] [DiscreteTopology H]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    {E S : Set G} (hE : MeasurableSet E) (hS : MeasurableSet S) (hSE : S ⊆ E)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) E) :
    μ S = quotientHaarMeasure μ H ((QuotientGroup.mk : G → G ⧸ H) '' S) := by
  let _ : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  have himg_meas : MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' S) :=
    measurableSet_image_quotientGroup_mk_of_injOn H hS (hinj.mono hSE)
  rw [← measure_preimage_inter_eq_quotientHaarMeasure μ H hE hinj himg_meas
    (Set.image_mono hSE), preimage_image_quotientGroup_mk_inter hinj hSE]

/-- **Outer-measure extension of the local measure identity.** For a Borel set `E` on which
`q : G → G ⧸ H` is injective and an *arbitrary* subset `S ⊆ E` (not necessarily Borel), we still
have `μ S = (quotientHaarMeasure μ H) (q '' S)`. -/
@[to_additive measure_eq_addQuotientHaarMeasure_image_of_injOn
/-- **Outer-measure extension of the local additive measure identity.** For a Borel set `E` on
which `q : G → G ⧸ H` is injective and an *arbitrary* subset `S ⊆ E` (not necessarily Borel), we
still have `μ S = (addQuotientHaarMeasure μ H) (q '' S)`. -/]
theorem measure_eq_quotientHaarMeasure_image_of_injOn
    (μ : Measure G) [μ.IsMulRightInvariant]
    (H : Subgroup G) [H.Normal] [DiscreteTopology H]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    {E S : Set G} (hE : MeasurableSet E) (hSE : S ⊆ E)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) E) :
    μ S = quotientHaarMeasure μ H ((QuotientGroup.mk : G → G ⧸ H) '' S) := by
  let _ : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  set q : G → G ⧸ H := QuotientGroup.mk
  set ν : Measure (G ⧸ H) := quotientHaarMeasure μ H
  apply le_antisymm
  · let B := toMeasurable ν (q '' S)
    have hSB : S ⊆ q ⁻¹' B ∩ E := Set.subset_inter ((Set.subset_preimage_image q S).trans
      (Set.preimage_mono (subset_toMeasurable ν (q '' S)))) hSE
    have hBE : MeasurableSet (B ∩ q '' E) := (measurableSet_toMeasurable ν (q '' S)).inter
      (measurableSet_image_quotientGroup_mk_of_injOn H hE hinj)
    calc
      μ S ≤ μ (q ⁻¹' (B ∩ q '' E) ∩ E) :=
        measure_mono fun x hx ↦ ⟨⟨(hSB hx).1, x, hSE hx, rfl⟩, hSE hx⟩
      _ = ν (B ∩ q '' E) :=
        measure_preimage_inter_eq_quotientHaarMeasure μ H hE hinj hBE Set.inter_subset_right
      _ ≤ ν B := measure_mono Set.inter_subset_left
      _ = ν (q '' S) := measure_toMeasurable (q '' S)
  · let T := toMeasurable μ S ∩ E
    calc
      ν (q '' S) ≤ ν (q '' T) :=
        measure_mono (Set.image_mono (Set.subset_inter (subset_toMeasurable μ S) hSE))
      _ = μ T :=
        (measure_eq_quotientHaarMeasure_image_of_measurableSet μ H hE
          ((measurableSet_toMeasurable μ S).inter hE) Set.inter_subset_right hinj).symm
      _ ≤ μ (toMeasurable μ S) := measure_mono Set.inter_subset_left
      _ = μ S := measure_toMeasurable S

/-- Null-measurability equivalence on an injective Borel set `E`: a subset `S ⊆ E` is
`μ`-null-measurable if and only if `q '' S` is `(quotientHaarMeasure μ H)`-null-measurable. -/
@[to_additive nullMeasurableSet_iff_image_addQuotientHaarMeasure
/-- Null-measurability equivalence on an injective Borel set `E`: a subset `S ⊆ E` is
`μ`-null-measurable if and only if `q '' S` is `(addQuotientHaarMeasure μ H)`-null-measurable. -/]
theorem nullMeasurableSet_iff_image_quotientHaarMeasure
    (μ : Measure G) [μ.IsMulRightInvariant]
    (H : Subgroup G) [H.Normal] [DiscreteTopology H]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    {E S : Set G} (hE : MeasurableSet E) (hSE : S ⊆ E)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) E) :
    NullMeasurableSet S μ ↔
      NullMeasurableSet ((QuotientGroup.mk : G → G ⧸ H) '' S) (quotientHaarMeasure μ H) := by
  let _ : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  set q : G → G ⧸ H := QuotientGroup.mk
  constructor
  · rintro ⟨T, hT, hST⟩
    refine ⟨q '' (T ∩ E),
      measurableSet_image_quotientGroup_mk_of_injOn H (hT.inter hE)
        (hinj.mono Set.inter_subset_right), ?_⟩
    rw [← measure_symmDiff_eq_zero_iff]
    have hsub : symmDiff (q '' S) (q '' (T ∩ E)) ⊆ q '' symmDiff S (T ∩ E) := by
      rintro y (⟨⟨x, hxS, rfl⟩, hyTE⟩ | ⟨⟨x, hxTE, rfl⟩, hyS⟩)
      · exact ⟨x, Or.inl ⟨hxS, fun hx ↦ hyTE ⟨x, hx, rfl⟩⟩, rfl⟩
      · exact ⟨x, Or.inr ⟨hxTE, fun hx ↦ hyS ⟨x, hx, rfl⟩⟩, rfl⟩
    refine measure_mono_null hsub ?_
    have hsd_sub : symmDiff S (T ∩ E) ⊆ E := fun x hx ↦
      hx.elim (fun h ↦ hSE h.1) (fun h ↦ h.1.2)
    rw [← measure_eq_quotientHaarMeasure_image_of_injOn μ H hE hsd_sub hinj]
    exact measure_mono_null (fun x hx ↦ hx.elim
      (fun h ↦ Or.inl ⟨h.1, fun hxT ↦ h.2 ⟨hxT, hSE h.1⟩⟩) (fun h ↦ Or.inr ⟨h.1.1, h.2⟩))
      (measure_symmDiff_eq_zero_iff.mpr hST)
  · rintro ⟨B, hB, hSB⟩
    refine ⟨q ⁻¹' B ∩ E, (QuotientGroup.continuous_mk.measurable hB).inter hE, ?_⟩
    rw [← measure_symmDiff_eq_zero_iff]
    have hsd_sub : symmDiff S (q ⁻¹' B ∩ E) ⊆ E := fun x hx ↦
      hx.elim (fun h ↦ hSE h.1) (fun h ↦ h.1.2)
    rw [measure_eq_quotientHaarMeasure_image_of_injOn μ H hE hsd_sub hinj]
    have himg_sub : q '' symmDiff S (q ⁻¹' B ∩ E) ⊆ symmDiff (q '' S) B := by
      rintro _ ⟨x, (⟨hxS, hxBE⟩ | ⟨⟨hxB, hxE⟩, hxS⟩), rfl⟩
      · exact Or.inl ⟨⟨x, hxS, rfl⟩, fun hxB ↦ hxBE ⟨hxB, hSE hxS⟩⟩
      · exact Or.inr ⟨hxB, fun ⟨y, hyS, hyx⟩ ↦ hxS ((hinj (hSE hyS) hxE hyx) ▸ hyS)⟩
    exact measure_mono_null himg_sub (measure_symmDiff_eq_zero_iff.mpr hSB)

/-- **Haar measure on noncompact discrete quotients.** If `μ` is a bi-invariant Haar measure on a
second-countable locally compact Hausdorff group `G` and `H` is a discrete normal subgroup of `G`,
then `quotientHaarMeasure μ H` is a Haar measure on `G ⧸ H` (with no compactness assumption on
`G ⧸ H`). -/
@[to_additive isAddHaarMeasure_addQuotientHaarMeasure
/-- **Additive Haar measure on noncompact discrete quotients.** If `μ` is a bi-invariant additive
Haar measure on a second-countable locally compact Hausdorff additive group `G` and `H` is a
discrete normal additive subgroup of `G`, then `addQuotientHaarMeasure μ H` is an additive Haar
measure on `G ⧸ H` (with no compactness assumption on `G ⧸ H`). -/]
theorem isHaarMeasure_quotientHaarMeasure
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (H : Subgroup G) [H.Normal] [DiscreteTopology H]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] :
    (quotientHaarMeasure μ H).IsHaarMeasure := by
  let _ : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  let _ : (quotientHaarMeasure μ H).IsMulLeftInvariant :=
    isMulLeftInvariant_quotientHaarMeasure μ H
  obtain ⟨E, hE_open, hE_one, _, _, hE_inj_mul⟩ :=
    exists_open_symmetric_injOn_mul_inv_quotientGroup_mk H
  have hE_sub : E ⊆ E * E⁻¹ := fun x hx ↦ ⟨x, hx, 1, by simpa using hE_one, by simp⟩
  have hE_inj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) E := hE_inj_mul.mono hE_sub
  obtain ⟨K₀, hK₀_comp, hK₀_int, hK₀_sub⟩ := exists_compact_subset hE_open hE_one
  set V : Set G := interior K₀
  have hV_cl_sub : closure V ⊆ K₀ := closure_minimal interior_subset hK₀_comp.isClosed
  have hV_comp : IsCompact (closure V) := hK₀_comp.of_isClosed_subset isClosed_closure hV_cl_sub
  set K : Set (G ⧸ H) := (QuotientGroup.mk : G → G ⧸ H) '' closure V
  have hK_eq : quotientHaarMeasure μ H K = μ (closure V) :=
    (measure_eq_quotientHaarMeasure_image_of_measurableSet μ H hE_open.measurableSet
      isClosed_closure.measurableSet (hV_cl_sub.trans hK₀_sub) hE_inj).symm
  have hK_ne_zero : quotientHaarMeasure μ H K ≠ 0 := by
    rw [hK_eq]
    exact ne_of_gt ((isOpen_interior.measure_pos μ ⟨1, hK₀_int⟩).trans_le
      (measure_mono subset_closure))
  exact Measure.isHaarMeasure_of_isCompact_nonempty_interior (quotientHaarMeasure μ H) K
    (hV_comp.image QuotientGroup.continuous_mk)
    ⟨(1 : G ⧸ H), interior_maximal (Set.image_mono subset_closure)
      (QuotientGroup.isOpenMap_coe _ isOpen_interior) ⟨1, hK₀_int, rfl⟩⟩
    hK_ne_zero (by rw [hK_eq]; exact hV_comp.measure_lt_top.ne)

end QuotientHaarMeasure

/-! ### Bidirectional transfer of $D$-, $D'$-, and $D''$-sequences along discrete quotients -/

section DiscreteQuotientTransfer

variable {G : Type*} [Group G]

@[to_additive]
private lemma image_quotientGroup_mk_inv_eq {H : Subgroup G} [H.Normal] {S : Set G}
    (hS : S⁻¹ = S) :
    ((QuotientGroup.mk : G → G ⧸ H) '' S)⁻¹ = (QuotientGroup.mk : G → G ⧸ H) '' S := by
  ext z
  simp only [Set.mem_inv, Set.mem_image]
  exact ⟨fun ⟨a, ha, haz⟩ ↦ ⟨a⁻¹, by rwa [← hS, Set.mem_inv, inv_inv],
      by simpa [QuotientGroup.mk_inv] using congrArg Inv.inv haz⟩,
    fun ⟨a, ha, h⟩ ↦ ⟨a⁻¹, by rwa [← hS, Set.mem_inv, inv_inv],
      by subst h; simp [QuotientGroup.mk_inv]⟩⟩

@[to_additive]
private lemma preimage_inter_quotientGroup_mk_inv_eq {H : Subgroup G} [H.Normal]
    {E : Set G} (hE : E⁻¹ = E) {S : Set (G ⧸ H)} (hS : S⁻¹ = S) :
    ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' S ∩ E)⁻¹ =
      (QuotientGroup.mk : G → G ⧸ H) ⁻¹' S ∩ E := by
  ext a
  simp only [Set.mem_inv, Set.mem_inter_iff, Set.mem_preimage]
  have hqinv : (QuotientGroup.mk : G → G ⧸ H) a⁻¹ = ((QuotientGroup.mk : G → G ⧸ H) a)⁻¹ :=
    QuotientGroup.mk_inv H a
  rw [hqinv, ← Set.mem_inv, hS, ← Set.mem_inv, hE]

@[to_additive]
private lemma mul_inv_image_mul_right (S : Set G) (x : G) :
    ((· * x⁻¹) '' S) * ((· * x⁻¹) '' S)⁻¹ = S * S⁻¹ := by
  ext z
  simp only [Set.mem_mul, Set.mem_inv, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, y, ⟨b, hb, hby⟩, rfl⟩
    have hy : y = x * b⁻¹ := by simpa [mul_inv_rev] using (congrArg Inv.inv hby).symm
    exact ⟨a, ha, b⁻¹, by simpa using hb, by rw [hy]; group⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a * x⁻¹, ⟨a, ha, rfl⟩, x * b, ⟨b⁻¹, hb, by simp [mul_inv_rev]⟩, by group⟩

@[to_additive]
private lemma exists_shifted_open_aux_one_mem
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [MeasurableMul G] {μ : Measure G} [μ.IsMulRightInvariant] {U V : ℕ → Set G}
    (hUV : IsDDoublePrimeSequence μ U V) (hVo : ∀ k, IsOpen (V k)) (N : ℕ) :
    ∃ V' : ℕ → Set G, IsDDoublePrimeSequence μ (fun k ↦ U (k + N)) V' ∧
      (∀ k, IsOpen (V' k)) ∧ ∀ k, (1 : G) ∈ V' k := by
  have hVne : ∀ k, (V (k + N)).Nonempty := fun k ↦ by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    exact (hUV.measure_aux_pos (k + N)).ne' (by simp [hne])
  choose x hx using hVne
  let V' : ℕ → Set G := fun k ↦ (· * (x k)⁻¹) '' V (k + N)
  have hV'_open : ∀ k, IsOpen (V' k) := fun k ↦
    (Homeomorph.mulRight (x k)⁻¹).isOpenMap _ (hVo (k + N))
  obtain ⟨C', hC'pos, hC'⟩ := hUV.ratio_bound
  exact ⟨V', ⟨hUV.isDPrimeSequence.shift N, fun k ↦ (hV'_open k).measurableSet.nullMeasurableSet,
    fun k ↦ by rw [mul_inv_image_mul_right]; exact hUV.mul_inv_subset (k + N),
    ⟨C', hC'pos, fun k ↦ by
      simpa [V', Set.image_mul_right, measure_preimage_mul_right] using hC' (k + N)⟩⟩,
    hV'_open, fun k ↦ ⟨x k, hx k, by simp⟩⟩

variable [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]

/-- **$D$-sequence transfer across a discrete normal quotient.** Let `H` be a discrete normal
subgroup of a second-countable locally compact Hausdorff group `G` with right-invariant measure
`μ`, and let `E` be a set with `1 ∈ E` such that `q : G → G ⧸ H` is injective on a Borel set `F`
containing `E` and `E * E⁻¹`. For any sequence `U : ℕ → Set (G ⧸ H)` with `U k ⊆ q '' E`,
`fun k ↦ q ⁻¹' U k ∩ E` is a $D$-sequence for `μ` if and only if `U` is a $D$-sequence for
`quotientHaarMeasure μ H`. -/
@[to_additive isAddDSequence_preimage_inter_iff_quotientAddGroup
/-- **Additive $D$-sequence transfer across a discrete normal quotient.** Let `H` be a discrete
normal additive subgroup of a second-countable locally compact Hausdorff additive group `G` with
right-invariant measure `μ`, and let `E` be a set with `0 ∈ E` such that `q : G → G ⧸ H` is
injective on a Borel set `F` containing `E` and `E + (-E)`. For any sequence `U : ℕ → Set (G ⧸ H)`
with `U k ⊆ q '' E`, `fun k ↦ q ⁻¹' U k ∩ E` is an additive $D$-sequence for `μ` if and only if
`U` is an additive $D$-sequence for `addQuotientHaarMeasure μ H`. -/]
theorem isDSequence_preimage_inter_iff_quotientGroup
    (μ : Measure G) [μ.IsMulRightInvariant]
    (H : Subgroup G) [H.Normal] [DiscreteTopology H]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    {E F : Set G} (hF_meas : MeasurableSet F)
    (hE_one : (1 : G) ∈ E) (hEF : E ⊆ F) (hEE_F : E * E⁻¹ ⊆ F)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) F)
    {U : ℕ → Set (G ⧸ H)} (hUE : ∀ k, U k ⊆ (QuotientGroup.mk : G → G ⧸ H) '' E) :
    IsDSequence μ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) ⁻¹' U k ∩ E) ↔
      IsDSequence (quotientHaarMeasure μ H) U := by
  set q : G → G ⧸ H := QuotientGroup.mk
  set ν : Measure (G ⧸ H) := quotientHaarMeasure μ H
  set W : ℕ → Set G := fun k ↦ q ⁻¹' U k ∩ E
  have hWF : ∀ k, W k ⊆ F := fun k ↦ Set.inter_subset_right.trans hEF
  have hqW : ∀ k, q '' W k = U k := fun k ↦ image_quotientGroup_mk_preimage_inter (hUE k)
  have hmeas_eq : ∀ k, μ (W k) = ν (U k) := fun k ↦ by
    rw [measure_eq_quotientHaarMeasure_image_of_injOn μ H hF_meas (hWF k) hinj, hqW k]
  have hmul_eq : ∀ k, μ (W k * (W k)⁻¹) = ν (U k * (U k)⁻¹) := fun k ↦ by
    have hsub : W k * (W k)⁻¹ ⊆ F :=
      (Set.mul_subset_mul Set.inter_subset_right
        (Set.inv_subset_inv.mpr Set.inter_subset_right)).trans hEE_F
    rw [measure_eq_quotientHaarMeasure_image_of_injOn μ H hF_meas hsub hinj,
      image_quotientGroup_mk_mul_inv, hqW k]
  have hnull_iff : ∀ k, NullMeasurableSet (W k) μ ↔ NullMeasurableSet (U k) ν := fun k ↦ by
    rw [nullMeasurableSet_iff_image_quotientHaarMeasure μ H hF_meas (hWF k) hinj, hqW k]
  have hone_iff : ∀ k, (1 : G) ∈ W k ↔ (1 : G ⧸ H) ∈ U k := fun k ↦
    ⟨fun h ↦ h.1, fun h ↦ ⟨h, hE_one⟩⟩
  have hanti_iff : Antitone W ↔ Antitone U :=
    ⟨fun hW i j hij ↦ by rw [← hqW i, ← hqW j]; exact Set.image_mono (hW hij),
     fun hU i j hij ↦ Set.inter_subset_inter_left E (Set.preimage_mono (hU hij))⟩
  change IsDSequence μ W ↔ IsDSequence ν U
  simp only [isDSequence_iff, hmeas_eq, hmul_eq, hnull_iff, hone_iff, hanti_iff]

/-- Borel measurability correspondence for `q ⁻¹' A ∩ E` and `A` under `InjOn q E`. -/
@[to_additive
/-- Borel measurability correspondence for `q ⁻¹' A ∩ E` and `A` under `InjOn q E`. -/]
theorem measurableSet_preimage_inter_iff_quotientGroup
    (H : Subgroup G) [H.Normal] [DiscreteTopology H]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    {E : Set G} (hE_meas : MeasurableSet E)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) E)
    {A : Set (G ⧸ H)} (hAE : A ⊆ (QuotientGroup.mk : G → G ⧸ H) '' E) :
    MeasurableSet ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' A ∩ E) ↔ MeasurableSet A := by
  let _ : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  refine ⟨fun h ↦ ?_, fun h ↦ (QuotientGroup.continuous_mk.measurable h).inter hE_meas⟩
  rw [← image_quotientGroup_mk_preimage_inter hAE]
  exact measurableSet_image_quotientGroup_mk_of_injOn H h (hinj.mono Set.inter_subset_right)

/-- **Borel $D$-sequence transfer across a discrete normal quotient.** Under the hypotheses of
`isDSequence_preimage_inter_iff_quotientGroup`, assuming additionally that `E` is Borel measurable,
`fun k ↦ q ⁻¹' U k ∩ E` is a Borel $D$-sequence for `μ` if and only if `U` is a Borel $D$-sequence
for `quotientHaarMeasure μ H`. -/
@[to_additive isAddBorelDSequence_preimage_inter_iff_quotientAddGroup
/-- **Borel additive $D$-sequence transfer across a discrete normal quotient.** Under the
hypotheses of `isAddDSequence_preimage_inter_iff_quotientAddGroup`, assuming additionally that `E`
is Borel measurable, `fun k ↦ q ⁻¹' U k ∩ E` is a Borel additive $D$-sequence for `μ` if and only
if `U` is a Borel additive $D$-sequence for `addQuotientHaarMeasure μ H`. -/]
theorem isBorelDSequence_preimage_inter_iff_quotientGroup
    (μ : Measure G) [μ.IsMulRightInvariant]
    (H : Subgroup G) [H.Normal] [DiscreteTopology H]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    {E F : Set G} (hE_meas : MeasurableSet E) (hF_meas : MeasurableSet F)
    (hE_one : (1 : G) ∈ E) (hEF : E ⊆ F) (hEE_F : E * E⁻¹ ⊆ F)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) F)
    {U : ℕ → Set (G ⧸ H)} (hUE : ∀ k, U k ⊆ (QuotientGroup.mk : G → G ⧸ H) '' E) :
    IsBorelDSequence μ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) ⁻¹' U k ∩ E) ↔
      IsBorelDSequence (quotientHaarMeasure μ H) U := by
  rw [isBorelDSequence_iff, isBorelDSequence_iff,
    isDSequence_preimage_inter_iff_quotientGroup μ H hF_meas hE_one hEF hEE_F hinj hUE]
  exact and_congr_right fun _ ↦ forall_congr' fun k ↦
    measurableSet_preimage_inter_iff_quotientGroup H hE_meas (hinj.mono hEF) (hUE k)

/-- **$D'$-sequence transfer across a discrete normal quotient.** Under the hypotheses of
`isDSequence_preimage_inter_iff_quotientGroup`, assuming additionally that `1 ∈ interior E`,
`fun k ↦ q ⁻¹' U k ∩ E` is a $D'$-sequence for `μ` if and only if `U` is a $D'$-sequence for
`quotientHaarMeasure μ H`. -/
@[to_additive isAddDPrimeSequence_preimage_inter_iff_quotientAddGroup
/-- **Additive $D'$-sequence transfer across a discrete normal quotient.** Under the hypotheses of
`isAddDSequence_preimage_inter_iff_quotientAddGroup`, assuming additionally that `0 ∈ interior E`,
`fun k ↦ q ⁻¹' U k ∩ E` is an additive $D'$-sequence for `μ` if and only if `U` is an additive
$D'$-sequence for `addQuotientHaarMeasure μ H`. -/]
theorem isDPrimeSequence_preimage_inter_iff_quotientGroup
    (μ : Measure G) [μ.IsMulRightInvariant]
    (H : Subgroup G) [H.Normal] [DiscreteTopology H]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    {E F : Set G} (hF_meas : MeasurableSet F)
    (hE_int : (1 : G) ∈ interior E) (hEF : E ⊆ F) (hEE_F : E * E⁻¹ ⊆ F)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) F)
    {U : ℕ → Set (G ⧸ H)} (hUE : ∀ k, U k ⊆ (QuotientGroup.mk : G → G ⧸ H) '' E) :
    IsDPrimeSequence μ (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) ⁻¹' U k ∩ E) ↔
      IsDPrimeSequence (quotientHaarMeasure μ H) U := by
  set q : G → G ⧸ H := QuotientGroup.mk
  have hD := isDSequence_preimage_inter_iff_quotientGroup μ H hF_meas (interior_subset hE_int)
    hEF hEE_F hinj hUE
  rw [isDPrimeSequence_iff, isDPrimeSequence_iff, hD]
  refine and_congr_right fun _ ↦ ⟨fun hG V hV ↦ ?_, fun hQ V hV ↦ ?_⟩
  · have hqV : q ⁻¹' V ∈ 𝓝 (1 : G) :=
      QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds (by simpa using hV)
    obtain ⟨k, hk⟩ := hG (q ⁻¹' V) hqV
    exact ⟨k, by
      rw [← image_quotientGroup_mk_preimage_inter (hUE k)]
      exact Set.image_subset_iff.mpr hk⟩
  · obtain ⟨V₀, hV₀_sub, hV₀_open, hV₀_one⟩ := mem_nhds_iff.mp hV
    have hqO_nhds : q '' (V₀ ∩ interior E) ∈ 𝓝 (1 : G ⧸ H) :=
      (QuotientGroup.isOpenMap_coe _ (hV₀_open.inter isOpen_interior)).mem_nhds
        ⟨1, ⟨hV₀_one, hE_int⟩, rfl⟩
    obtain ⟨k, hk⟩ := hQ (q '' (V₀ ∩ interior E)) hqO_nhds
    refine ⟨k, fun x ⟨hxU, hxE⟩ ↦ ?_⟩
    obtain ⟨y, ⟨hyV₀, hyInt⟩, hyx⟩ := hk hxU
    exact hV₀_sub (((hinj.mono hEF) (interior_subset hyInt) hxE hyx) ▸ hyV₀)

/-- **$D''$-sequence transfer across a discrete normal quotient.** Under the hypotheses of
`isDPrimeSequence_preimage_inter_iff_quotientGroup`, if `U k ⊆ q '' E` and `V k ⊆ q '' E` for all
`k`, then `(fun k ↦ q ⁻¹' U k ∩ E, fun k ↦ q ⁻¹' V k ∩ E)` is a $D''$-sequence for `μ` if and only
if `(U, V)` is a $D''$-sequence for `quotientHaarMeasure μ H`. -/
@[to_additive isAddDDoublePrimeSequence_preimage_inter_iff_quotientAddGroup
/-- **Additive $D''$-sequence transfer across a discrete normal quotient.** Under the hypotheses of
`isAddDPrimeSequence_preimage_inter_iff_quotientAddGroup`, if `U k ⊆ q '' E` and `V k ⊆ q '' E`
for all `k`, then `(fun k ↦ q ⁻¹' U k ∩ E, fun k ↦ q ⁻¹' V k ∩ E)` is an additive $D''$-sequence
for `μ` if and only if `(U, V)` is an additive $D''$-sequence for `addQuotientHaarMeasure μ H`. -/]
theorem isDDoublePrimeSequence_preimage_inter_iff_quotientGroup
    (μ : Measure G) [μ.IsMulRightInvariant]
    (H : Subgroup G) [H.Normal] [DiscreteTopology H]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    {E F : Set G} (hF_meas : MeasurableSet F)
    (hE_int : (1 : G) ∈ interior E) (hEF : E ⊆ F) (hEE_F : E * E⁻¹ ⊆ F)
    (hinj : Set.InjOn (QuotientGroup.mk : G → G ⧸ H) F)
    {U V : ℕ → Set (G ⧸ H)}
    (hUE : ∀ k, U k ⊆ (QuotientGroup.mk : G → G ⧸ H) '' E)
    (hVE : ∀ k, V k ⊆ (QuotientGroup.mk : G → G ⧸ H) '' E) :
    IsDDoublePrimeSequence μ
        (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) ⁻¹' U k ∩ E)
        (fun k ↦ (QuotientGroup.mk : G → G ⧸ H) ⁻¹' V k ∩ E) ↔
      IsDDoublePrimeSequence (quotientHaarMeasure μ H) U V := by
  set q : G → G ⧸ H := QuotientGroup.mk
  set ν : Measure (G ⧸ H) := quotientHaarMeasure μ H
  set W : ℕ → Set G := fun k ↦ q ⁻¹' U k ∩ E
  set Z : ℕ → Set G := fun k ↦ q ⁻¹' V k ∩ E
  have hD' : IsDPrimeSequence μ W ↔ IsDPrimeSequence ν U :=
    isDPrimeSequence_preimage_inter_iff_quotientGroup μ H hF_meas hE_int hEF hEE_F hinj hUE
  have hqW : ∀ k, q '' W k = U k := fun k ↦ image_quotientGroup_mk_preimage_inter (hUE k)
  have hqZ : ∀ k, q '' Z k = V k := fun k ↦ image_quotientGroup_mk_preimage_inter (hVE k)
  have hWF : ∀ k, W k ⊆ F := fun k ↦ Set.inter_subset_right.trans hEF
  have hZF : ∀ k, Z k ⊆ F := fun k ↦ Set.inter_subset_right.trans hEF
  have hmeas_U : ∀ k, μ (W k) = ν (U k) := fun k ↦ by
    rw [measure_eq_quotientHaarMeasure_image_of_injOn μ H hF_meas (hWF k) hinj, hqW k]
  have hmeas_V : ∀ k, μ (Z k) = ν (V k) := fun k ↦ by
    rw [measure_eq_quotientHaarMeasure_image_of_injOn μ H hF_meas (hZF k) hinj, hqZ k]
  have hnull_V : ∀ k, NullMeasurableSet (Z k) μ ↔ NullMeasurableSet (V k) ν := fun k ↦ by
    rw [nullMeasurableSet_iff_image_quotientHaarMeasure μ H hF_meas (hZF k) hinj, hqZ k]
  have hmul_sub : ∀ k, Z k * (Z k)⁻¹ ⊆ W k ↔ V k * (V k)⁻¹ ⊆ U k := fun k ↦ by
    refine ⟨fun h ↦ ?_, fun h x hx ↦ ?_⟩
    · rw [← hqZ k, ← image_quotientGroup_mk_mul_inv, ← hqW k]; exact Set.image_mono h
    · have hZF_mul : Z k * (Z k)⁻¹ ⊆ F := (Set.mul_subset_mul Set.inter_subset_right
        (Set.inv_subset_inv.mpr Set.inter_subset_right)).trans hEE_F
      have hqx : q x ∈ U k := by
        have hx' : q x ∈ q '' (Z k * (Z k)⁻¹) := ⟨x, hx, rfl⟩
        rw [image_quotientGroup_mk_mul_inv, hqZ k] at hx'
        exact h hx'
      obtain ⟨y, hyW, hyq⟩ := (hqW k).symm ▸ hqx
      exact (hinj (hWF k hyW) (hZF_mul hx) hyq) ▸ hyW
  change IsDDoublePrimeSequence μ W Z ↔ IsDDoublePrimeSequence ν U V
  simp only [isDDoublePrimeSequence_iff, hD', hmeas_U, hmeas_V, hnull_V, hmul_sub]

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
@[to_additive exists_addQuotient_transfer_nbhd]
private lemma exists_quotient_transfer_nbhd (H : Subgroup G) [DiscreteTopology H] :
    ∃ E : Set G, IsOpen E ∧ (1 : G) ∈ E ∧ E⁻¹ = E ∧ (1 : G) ∈ interior E ∧
      E ⊆ E * E⁻¹ ∧ Set.InjOn (QuotientGroup.mk : G → G ⧸ H) (E * E⁻¹) := by
  obtain ⟨E, hE_open, hE_one, hE_symm, _, hE_inj⟩ :=
    exists_open_symmetric_injOn_mul_inv_quotientGroup_mk H
  exact ⟨E, hE_open, hE_one, hE_symm, by rwa [hE_open.interior_eq],
    fun x hx ↦ ⟨x, hx, 1, by simpa using hE_one, by simp⟩, hE_inj⟩

/-- **Existence equivalence for open symmetric $D'$-sequences across a discrete normal quotient.**
Let `H` be a discrete normal subgroup of a second-countable locally compact Hausdorff group `G`,
`μ` a bi-invariant Haar measure on `G`, and `ν` any Haar measure on `G ⧸ H`. Then `G` admits an
open symmetric $D'$-sequence for `μ` if and only if `G ⧸ H` admits an open symmetric $D'$-sequence
for `ν`. -/
@[to_additive exists_open_symmetric_isAddDPrimeSequence_quotientAddGroup_iff
/-- **Existence equivalence for open symmetric additive $D'$-sequences across a discrete normal
quotient.** Let `H` be a discrete normal additive subgroup of a second-countable locally compact
Hausdorff additive group `G`, `μ` a bi-invariant additive Haar measure on `G`, and `ν` any additive
Haar measure on `G ⧸ H`. Then `G` admits an open symmetric additive $D'$-sequence for `μ` if and
only if `G ⧸ H` admits an open symmetric additive $D'$-sequence for `ν`. -/]
theorem exists_open_symmetric_isDPrimeSequence_quotientGroup_iff
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (H : Subgroup G) [H.Normal] [DiscreteTopology H]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (ν : Measure (G ⧸ H)) [ν.IsHaarMeasure] :
    (∃ U : ℕ → Set G, IsDPrimeSequence μ U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k) ↔
      ∃ U : ℕ → Set (G ⧸ H), IsDPrimeSequence ν U ∧ (∀ k, IsOpen (U k)) ∧ ∀ k, (U k)⁻¹ = U k := by
  let _ : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  let _ : (quotientHaarMeasure μ H).IsHaarMeasure := isHaarMeasure_quotientHaarMeasure μ H
  obtain ⟨E, hE_open, hE_one, hE_symm, hE_int, hEF, hE_inj⟩ := exists_quotient_transfer_nbhd H
  set q : G → G ⧸ H := QuotientGroup.mk
  constructor
  · rintro ⟨U, hU, hU_open, hU_symm⟩
    obtain ⟨N, hN⟩ := hU.exists_subset_nhds (hE_open.mem_nhds hE_one)
    have hU'_sub : ∀ k, U (k + N) ⊆ E := fun k ↦
      (hU.isDSequence.antitone (Nat.le_add_left N k)).trans hN
    have hW_q : IsDPrimeSequence (quotientHaarMeasure μ H) (fun k ↦ q '' U (k + N)) := by
      rw [← isDPrimeSequence_preimage_inter_iff_quotientGroup μ H
        hE_open.mul_right.measurableSet hE_int hEF Subset.rfl hE_inj
        (fun k ↦ Set.image_mono (hU'_sub k)),
        funext fun k ↦ preimage_image_quotientGroup_mk_inter (hE_inj.mono hEF) (hU'_sub k)]
      exact hU.shift N
    exact ⟨fun k ↦ q '' U (k + N),
      (isDPrimeSequence_iff_of_isHaarMeasure (quotientHaarMeasure μ H) ν).mpr hW_q,
      fun k ↦ QuotientGroup.isOpenMap_coe _ (hU_open (k + N)),
      fun k ↦ image_quotientGroup_mk_inv_eq (hU_symm (k + N))⟩
  · rintro ⟨U, hU, hU_open, hU_symm⟩
    have hU_q : IsDPrimeSequence (quotientHaarMeasure μ H) U :=
      (isDPrimeSequence_iff_of_isHaarMeasure (quotientHaarMeasure μ H) ν).mp hU
    obtain ⟨N, hN⟩ := hU_q.exists_subset_nhds
      ((QuotientGroup.isOpenMap_coe _ hE_open).mem_nhds ⟨1, hE_one, rfl⟩)
    have hU'_sub : ∀ k, U (k + N) ⊆ q '' E := fun k ↦
      (hU_q.isDSequence.antitone (Nat.le_add_left N k)).trans hN
    exact ⟨fun k ↦ q ⁻¹' U (k + N) ∩ E,
      (isDPrimeSequence_preimage_inter_iff_quotientGroup μ H
        hE_open.mul_right.measurableSet hE_int hEF Subset.rfl hE_inj hU'_sub).mpr (hU_q.shift N),
      fun k ↦ ((hU_open (k + N)).preimage QuotientGroup.continuous_mk).inter hE_open,
      fun k ↦ preimage_inter_quotientGroup_mk_inv_eq hE_symm (hU_symm (k + N))⟩

/-- **Existence equivalence for open symmetric $D''$-sequences across a discrete normal quotient.**
Let `H` be a discrete normal subgroup of a second-countable locally compact Hausdorff group `G`,
`μ` a bi-invariant Haar measure on `G`, and `ν` any bi-invariant Haar measure on `G ⧸ H`. Then `G`
admits a $D''$-sequence `(U, V)` with each `U k` open and symmetric and each `V k` open for `μ` if
and only if `G ⧸ H` admits one for `ν`. -/
@[to_additive exists_open_symmetric_isAddDDoublePrimeSequence_quotientAddGroup_iff
/-- **Existence equivalence for open symmetric additive $D''$-sequences across a discrete normal
quotient.** Let `H` be a discrete normal additive subgroup of a second-countable locally compact
Hausdorff additive group `G`, `μ` a bi-invariant additive Haar measure on `G`, and `ν` any
bi-invariant additive Haar measure on `G ⧸ H`. Then `G` admits an additive $D''$-sequence `(U, V)`
with each `U k` open and symmetric and each `V k` open for `μ` if and only if `G ⧸ H` admits one
for `ν`. -/]
theorem exists_open_symmetric_isDDoublePrimeSequence_quotientGroup_iff
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (H : Subgroup G) [H.Normal] [DiscreteTopology H]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (ν : Measure (G ⧸ H)) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] :
    (∃ U V : ℕ → Set G, IsDDoublePrimeSequence μ U V ∧
        (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧ ∀ k, IsOpen (V k)) ↔
      ∃ U V : ℕ → Set (G ⧸ H), IsDDoublePrimeSequence ν U V ∧
        (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧ ∀ k, IsOpen (V k) := by
  let _ : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  let _ : (quotientHaarMeasure μ H).IsHaarMeasure := isHaarMeasure_quotientHaarMeasure μ H
  obtain ⟨E, hE_open, hE_one, hE_symm, hE_int, hEF, hE_inj⟩ := exists_quotient_transfer_nbhd H
  set q : G → G ⧸ H := QuotientGroup.mk
  constructor
  · rintro ⟨U, V, hUV, hUo, hUs, hVo⟩
    obtain ⟨N, hN⟩ := hUV.isDPrimeSequence.exists_subset_nhds (hE_open.mem_nhds hE_one)
    obtain ⟨V', hUV', hV'_open, hV'_one⟩ := exists_shifted_open_aux_one_mem hUV hVo N
    have hU'_sub : ∀ k, U (k + N) ⊆ E := fun k ↦
      (hUV.isDPrimeSequence.isDSequence.antitone (Nat.le_add_left N k)).trans hN
    have hV'_sub : ∀ k, V' k ⊆ E := fun k y hy ↦
      hU'_sub k <| hUV'.mul_inv_subset k ⟨y, hy, 1, by simpa using hV'_one k, by simp⟩
    have hWZ_q : IsDDoublePrimeSequence (quotientHaarMeasure μ H)
        (fun k ↦ q '' U (k + N)) (fun k ↦ q '' V' k) := by
      rw [← isDDoublePrimeSequence_preimage_inter_iff_quotientGroup μ H
        hE_open.mul_right.measurableSet hE_int hEF Subset.rfl hE_inj
        (fun k ↦ Set.image_mono (hU'_sub k)) (fun k ↦ Set.image_mono (hV'_sub k)),
        funext fun k ↦ preimage_image_quotientGroup_mk_inter (hE_inj.mono hEF) (hU'_sub k),
        funext fun k ↦ preimage_image_quotientGroup_mk_inter (hE_inj.mono hEF) (hV'_sub k)]
      exact hUV'
    exact ⟨fun k ↦ q '' U (k + N), fun k ↦ q '' V' k,
      (isDDoublePrimeSequence_iff_of_isHaarMeasure (quotientHaarMeasure μ H) ν).mpr hWZ_q,
      fun k ↦ QuotientGroup.isOpenMap_coe _ (hUo (k + N)),
      fun k ↦ image_quotientGroup_mk_inv_eq (hUs (k + N)),
      fun k ↦ QuotientGroup.isOpenMap_coe _ (hV'_open k)⟩
  · rintro ⟨U, V, hUV, hUo, hUs, hVo⟩
    have hq_right : (quotientHaarMeasure μ H).IsMulRightInvariant := by
      rw [Measure.isMulLeftInvariant_eq_smul_of_regular (quotientHaarMeasure μ H) ν]
      infer_instance
    have hUV_q : IsDDoublePrimeSequence (quotientHaarMeasure μ H) U V :=
      (isDDoublePrimeSequence_iff_of_isHaarMeasure (quotientHaarMeasure μ H) ν).mp hUV
    obtain ⟨N, hN⟩ := hUV_q.isDPrimeSequence.exists_subset_nhds
      ((QuotientGroup.isOpenMap_coe _ hE_open).mem_nhds ⟨1, hE_one, rfl⟩)
    obtain ⟨V', hUV'_q, hV'_open, hV'_one⟩ := exists_shifted_open_aux_one_mem hUV_q hVo N
    have hU'_sub : ∀ k, U (k + N) ⊆ q '' E := fun k ↦
      (hUV_q.isDPrimeSequence.isDSequence.antitone (Nat.le_add_left N k)).trans hN
    have hV'_sub : ∀ k, V' k ⊆ q '' E := fun k y hy ↦
      hU'_sub k <| hUV'_q.mul_inv_subset k ⟨y, hy, 1, by simpa using hV'_one k, by simp⟩
    exact ⟨fun k ↦ q ⁻¹' U (k + N) ∩ E, fun k ↦ q ⁻¹' V' k ∩ E,
      (isDDoublePrimeSequence_preimage_inter_iff_quotientGroup μ H
        hE_open.mul_right.measurableSet hE_int hEF Subset.rfl hE_inj hU'_sub hV'_sub).mpr hUV'_q,
      fun k ↦ ((hUo (k + N)).preimage QuotientGroup.continuous_mk).inter hE_open,
      fun k ↦ preimage_inter_quotientGroup_mk_inv_eq hE_symm (hUs (k + N)),
      fun k ↦ ((hV'_open k).preimage QuotientGroup.continuous_mk).inter hE_open⟩

/-- **Existence equivalence for open symmetric $D''$-sequences whose auxiliary sets are open,
symmetric, and contain the identity across a discrete normal quotient.** -/
@[to_additive exists_open_symmetric_isAddDDoublePrimeSequence_zero_mem_quotientAddGroup_iff
/-- **Existence equivalence for open symmetric additive $D''$-sequences whose auxiliary sets are
open, symmetric, and contain `0` across a discrete normal quotient.** -/]
theorem exists_open_symmetric_isDDoublePrimeSequence_one_mem_quotientGroup_iff
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (H : Subgroup G) [H.Normal] [DiscreteTopology H]
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    (ν : Measure (G ⧸ H)) [ν.IsHaarMeasure] :
    (∃ U V : ℕ → Set G, IsDDoublePrimeSequence μ U V ∧
        (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
        (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G) ∈ V k) ↔
      ∃ U V : ℕ → Set (G ⧸ H), IsDDoublePrimeSequence ν U V ∧
        (∀ k, IsOpen (U k)) ∧ (∀ k, (U k)⁻¹ = U k) ∧
        (∀ k, IsOpen (V k)) ∧ (∀ k, (V k)⁻¹ = V k) ∧ ∀ k, (1 : G ⧸ H) ∈ V k := by
  let _ : IsClosed (H : Set G) := H.isClosed_of_discreteTopology
  let _ : (quotientHaarMeasure μ H).IsHaarMeasure := isHaarMeasure_quotientHaarMeasure μ H
  obtain ⟨E, hE_open, hE_one, hE_symm, hE_int, hEF, hE_inj⟩ := exists_quotient_transfer_nbhd H
  set q : G → G ⧸ H := QuotientGroup.mk
  constructor
  · rintro ⟨U, V, hUV, hUo, hUs, hVo, hVs, hV1⟩
    obtain ⟨N, hN⟩ := hUV.isDPrimeSequence.exists_subset_nhds (hE_open.mem_nhds hE_one)
    have hU'_sub : ∀ k, U (k + N) ⊆ E := fun k ↦
      (hUV.isDPrimeSequence.isDSequence.antitone (Nat.le_add_left N k)).trans hN
    have hV'_sub : ∀ k, V (k + N) ⊆ E := fun k y hy ↦
      hU'_sub k <| hUV.mul_inv_subset (k + N) ⟨y, hy, 1, by simpa using hV1 (k + N), by simp⟩
    have hWZ_q : IsDDoublePrimeSequence (quotientHaarMeasure μ H)
        (fun k ↦ q '' U (k + N)) (fun k ↦ q '' V (k + N)) := by
      rw [← isDDoublePrimeSequence_preimage_inter_iff_quotientGroup μ H
        hE_open.mul_right.measurableSet hE_int hEF Subset.rfl hE_inj
        (fun k ↦ Set.image_mono (hU'_sub k)) (fun k ↦ Set.image_mono (hV'_sub k)),
        funext fun k ↦ preimage_image_quotientGroup_mk_inter (hE_inj.mono hEF) (hU'_sub k),
        funext fun k ↦ preimage_image_quotientGroup_mk_inter (hE_inj.mono hEF) (hV'_sub k)]
      exact hUV.shift N
    exact ⟨fun k ↦ q '' U (k + N), fun k ↦ q '' V (k + N),
      (isDDoublePrimeSequence_iff_of_isHaarMeasure (quotientHaarMeasure μ H) ν).mpr hWZ_q,
      fun k ↦ QuotientGroup.isOpenMap_coe _ (hUo (k + N)),
      fun k ↦ image_quotientGroup_mk_inv_eq (hUs (k + N)),
      fun k ↦ QuotientGroup.isOpenMap_coe _ (hVo (k + N)),
      fun k ↦ image_quotientGroup_mk_inv_eq (hVs (k + N)),
      fun k ↦ ⟨1, hV1 (k + N), rfl⟩⟩
  · rintro ⟨U, V, hUV, hUo, hUs, hVo, hVs, hV1⟩
    have hUV_q : IsDDoublePrimeSequence (quotientHaarMeasure μ H) U V :=
      (isDDoublePrimeSequence_iff_of_isHaarMeasure (quotientHaarMeasure μ H) ν).mp hUV
    obtain ⟨N, hN⟩ := hUV_q.isDPrimeSequence.exists_subset_nhds
      ((QuotientGroup.isOpenMap_coe _ hE_open).mem_nhds ⟨1, hE_one, rfl⟩)
    have hU'_sub : ∀ k, U (k + N) ⊆ q '' E := fun k ↦
      (hUV_q.isDPrimeSequence.isDSequence.antitone (Nat.le_add_left N k)).trans hN
    have hV'_sub : ∀ k, V (k + N) ⊆ q '' E := fun k y hy ↦
      hU'_sub k <| hUV_q.mul_inv_subset (k + N) ⟨y, hy, 1, by simpa using hV1 (k + N), by simp⟩
    exact ⟨fun k ↦ q ⁻¹' U (k + N) ∩ E, fun k ↦ q ⁻¹' V (k + N) ∩ E,
      (isDDoublePrimeSequence_preimage_inter_iff_quotientGroup μ H
        hE_open.mul_right.measurableSet hE_int hEF Subset.rfl hE_inj hU'_sub hV'_sub).mpr
        (hUV_q.shift N),
      fun k ↦ ((hUo (k + N)).preimage QuotientGroup.continuous_mk).inter hE_open,
      fun k ↦ preimage_inter_quotientGroup_mk_inv_eq hE_symm (hUs (k + N)),
      fun k ↦ ((hVo (k + N)).preimage QuotientGroup.continuous_mk).inter hE_open,
      fun k ↦ preimage_inter_quotientGroup_mk_inv_eq hE_symm (hVs (k + N)),
      fun k ↦ ⟨hV1 (k + N), hE_one⟩⟩

end DiscreteQuotientTransfer

end MeasureTheory
