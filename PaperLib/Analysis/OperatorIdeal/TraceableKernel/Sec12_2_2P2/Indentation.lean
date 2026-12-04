module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.UrysohnsLemma

/-!
# Subgroup Indentations, Diagonalized Weights, and Lifted Kernels

This module develops subgroup indentations ($H$-indentations) on a topological group `G`
relative to a subgroup `H` equipped with a measure `μH`, together with their diagonalized
weights, lifted kernel operators, existence on locally compact second-countable Hausdorff
groups, iterated subgroup factorization, open-subgroup restriction, and an explicit
non-vacuity witness on `Multiplicative ℝ`.

An $H$-indentation (`MeasureTheory.IsSubgroupIndentation H μH u₀`) is a continuous
nonnegative function `u₀ : G → ℝ` whose support intersects every saturated preimage
`π ⁻¹' (π '' K)` of a compact set `K ⊆ G` (where `π : G → G ⧸ H` is the quotient map) in a
compact set, and whose orbit integral `∫ h : H, u₀ ((h : G)⁻¹ * x) ∂μH` equals `1` for every
`x : G`. Given `u₀`, the diagonalized weight
`u₀^Δ(x, y) := ∫ h : H, u₀ ((h : G)⁻¹ * x) * u₀ ((h : G)⁻¹ * y) ∂μH`
(`MeasureTheory.diagIndentationWeight`) is continuous, symmetric, diagonally left-$H$-invariant,
and integrates to `1` along `h ↦ u₀^Δ((h : G)⁻¹ * x, x)`. The lifted kernel operator
`Ψ_{u₀}^Δ(u)(x, y) := u₀^Δ(x, y) * u (π x, π y)` (`MeasureTheory.indentationLift`) preserves
linearity, norms, diagonal $H$-invariance, and multiplication by compactly supported continuous
functions on `(G ⧸ H) × (G ⧸ H)`.

## Main declarations

- `MeasureTheory.IsSubgroupIndentation`, `MeasureTheory.isSubgroupIndentation_def`,
  `MeasureTheory.isSubgroupIndentation_iff`: definition and characterizations of an
  $H$-indentation on `G`, together with compact-preimage, compact-support, and integrability
  lemmas.
- `MeasureTheory.diagIndentationWeight`, `MeasureTheory.diagIndentationWeight_def`,
  `MeasureTheory.diagIndentationWeight_apply`, `MeasureTheory.diagIndentationWeight_nonneg`,
  `MeasureTheory.diagIndentationWeight_comm`, `MeasureTheory.diagIndentationWeight_mul_left`,
  `MeasureTheory.diagIndentationWeight_inv_mul_left`,
  `MeasureTheory.continuous_diagIndentationWeight`,
  `MeasureTheory.IsSubgroupIndentation.hasCompactSupport_diagIndentationWeight_inv_mul_left`,
  `MeasureTheory.IsSubgroupIndentation.integrable_diagIndentationWeight_inv_mul_left`,
  `MeasureTheory.IsSubgroupIndentation.integral_diagIndentationWeight_inv_mul_left`,
  `MeasureTheory.IsSubgroupIndentation.integral_diagIndentationWeight_inv_mul_right`:
  the diagonalized indentation weight $u_0^\Delta$ and its symmetry, invariance, continuity,
  compact-support, and unit-integral properties.
- `MeasureTheory.indentationLift`, `MeasureTheory.indentationLift_def`,
  `MeasureTheory.indentationLift_apply`, `MeasureTheory.indentationLift_zero`,
  `MeasureTheory.indentationLift_add`, `MeasureTheory.indentationLift_smul`,
  `MeasureTheory.indentationLift_mul_left`,
  `MeasureTheory.indentationLift_inv_mul_left_eq_right`,
  `MeasureTheory.norm_indentationLift`, `MeasureTheory.ofReal_norm_indentationLift`,
  `MeasureTheory.indentationLift_mul_comp`, `MeasureTheory.indentationLift_mul_comp_cc`,
  `MeasureTheory.IsSubgroupIndentation.aestronglyMeasurable_indentationLift`,
  `MeasureTheory.IsSubgroupIndentation.locallyIntegrable_indentationLift`,
  `MeasureTheory.IsSubgroupIndentation.locallyIntegrable_indentationLift_mul_cc`:
  the lifted kernel operator $\Psi_{u_0}^\Delta$ and its algebraic, norm, invariance, and
  measurability/local-integrability properties.
- `MeasureTheory.exists_isSubgroupIndentation`: existence of an $H$-indentation on any locally
  compact, second-countable, Hausdorff topological group `G` for a closed normal subgroup `H`
  with a left Haar measure `μH`.
- `MeasureTheory.isSubgroupIndentation_mul_quotient`: iterated subgroup factorization of an
  $H$-indentation through an intermediate closed normal subgroup `G₀`.
- `MeasureTheory.IsSubgroupIndentation.restrict_openSubgroup`: restriction of an
  $H$-indentation supported inside an open subgroup `Gk` to an `(H ⊓ Gk)`-indentation on `Gk`.
- `MeasureTheory.isSubgroupIndentation_bot_multiplicative_real`,
  `MeasureTheory.diagIndentationWeight_bot_multiplicative_real`: explicit non-vacuity witness
  on `Multiplicative ℝ` with the trivial subgroup.
-/

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped CompactlySupported ENNReal Pointwise

namespace MeasureTheory

/-! ### Private topological helpers -/

private lemma exists_isCompact_image_quotient_superset {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] (H : Subgroup G)
    {K' : Set (G ⧸ H)} (hK' : IsCompact K') :
    ∃ K : Set G, IsCompact K ∧ K' ⊆ (QuotientGroup.mk : G → G ⧸ H) '' K := by
  have hpt : ∀ q ∈ K', ∃ V : Set G, IsCompact V ∧
      q ∈ interior ((QuotientGroup.mk : G → G ⧸ H) '' V) := by
    intro q _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds x
    refine ⟨V, hV_comp, ?_⟩
    have hopen : IsOpen ((QuotientGroup.mk : G → G ⧸ H) '' interior V) :=
      QuotientGroup.isOpenMap_coe _ isOpen_interior
    have hsub : (QuotientGroup.mk : G → G ⧸ H) '' interior V ⊆
        interior ((QuotientGroup.mk : G → G ⧸ H) '' V) :=
      interior_maximal (image_mono interior_subset) hopen
    exact hsub ⟨x, mem_interior_iff_mem_nhds.mpr hV_nhds, rfl⟩
  choose V hV_comp hV_int using hpt
  obtain ⟨t, ht_sub⟩ := hK'.elim_nhds_subcover'
    (fun q hq ↦ interior ((QuotientGroup.mk : G → G ⧸ H) '' V q hq))
    (fun q hq ↦ isOpen_interior.mem_nhds (hV_int q hq))
  refine ⟨⋃ q ∈ t, V q.1 q.2, t.isCompact_biUnion fun q _ ↦ hV_comp q.1 q.2, ?_⟩
  intro q hq
  obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.mp (ht_sub hq)
  obtain ⟨x, hx, rfl⟩ := interior_subset hqp
  exact ⟨x, mem_biUnion hp hx, rfl⟩

private lemma isCompact_inv_mul_preimage_tsupport {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {H : Subgroup G} {u₀ : G → ℝ}
    (hclosed : IsClosed (H : Set G)) {K : Set G} (hK : IsCompact K)
    (htsup : IsCompact (tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
      ((QuotientGroup.mk : G → G ⧸ H) '' K)))) :
    IsCompact ((Subtype.val : H → G) ⁻¹' (K * (tsupport u₀ ∩
      ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) '' K)))⁻¹)) := by
  have hS : IsCompact (K * (tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
      ((QuotientGroup.mk : G → G ⧸ H) '' K)))⁻¹) := hK.mul htsup.inv
  have hcomp_inter : IsCompact ((K * (tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
      ((QuotientGroup.mk : G → G ⧸ H) '' K)))⁻¹) ∩ (H : Set G)) :=
    hS.inter_right hclosed
  have heq : (Subtype.val : H → G) ⁻¹' (K * (tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
      ((QuotientGroup.mk : G → G ⧸ H) '' K)))⁻¹) =
      (Subtype.val : H → G) ⁻¹' ((K * (tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
        ((QuotientGroup.mk : G → G ⧸ H) '' K)))⁻¹) ∩ (H : Set G)) := by
    ext h
    simp
  rw [heq]
  exact Topology.IsInducing.subtypeVal.isCompact_preimage' hcomp_inter
    (by simp [Subtype.range_coe_subtype])

private lemma quotient_mk_inv_mul_eq {G : Type*} [Group G] {H : Subgroup G} [H.Normal]
    (h : H) (x : G) :
    (QuotientGroup.mk ((h : G)⁻¹ * x) : G ⧸ H) = QuotientGroup.mk x := by
  rw [QuotientGroup.eq]
  have hmem : x⁻¹ * (h : G) * x ∈ H := by
    simpa [mul_assoc] using Subgroup.Normal.conj_mem' inferInstance (h : G) h.2 x
  have : ((h : G)⁻¹ * x)⁻¹ * x = x⁻¹ * (h : G) * x := by group
  rw [this]
  exact hmem

private lemma quotient_mk_mul_eq {G : Type*} [Group G] {H : Subgroup G} [H.Normal]
    (h : H) (x : G) :
    (QuotientGroup.mk ((h : G) * x) : G ⧸ H) = QuotientGroup.mk x := by
  have := quotient_mk_inv_mul_eq (H := H) h⁻¹ x
  simp only [Subgroup.coe_inv, inv_inv] at this
  exact this

private lemma quotient_mk_inv_mul_eq_of_rel {G : Type*} [Group G] {H G₀ : Subgroup G}
    [hG₀ : G₀.Normal] {h₁ h₂ : H} (hmem : (h₁ : G)⁻¹ * (h₂ : G) ∈ G₀) (x : G) :
    (QuotientGroup.mk ((h₁ : G)⁻¹ * x) : G ⧸ G₀) = QuotientGroup.mk ((h₂ : G)⁻¹ * x) := by
  rw [QuotientGroup.eq]
  have h1 : (h₁ : G) * ((h₁ : G)⁻¹ * (h₂ : G)) * (h₁ : G)⁻¹ ∈ G₀ :=
    hG₀.conj_mem _ hmem (h₁ : G)
  have h2 : ((h₁ : G) * ((h₁ : G)⁻¹ * (h₂ : G)) * (h₁ : G)⁻¹)⁻¹ ∈ G₀ := G₀.inv_mem h1
  have h3 : x⁻¹ * ((h₁ : G) * ((h₁ : G)⁻¹ * (h₂ : G)) * (h₁ : G)⁻¹)⁻¹ * x ∈ G₀ :=
    hG₀.conj_mem' _ h2 x
  have heq : ((h₁ : G)⁻¹ * x)⁻¹ * ((h₂ : G)⁻¹ * x) =
      x⁻¹ * ((h₁ : G) * ((h₁ : G)⁻¹ * (h₂ : G)) * (h₁ : G)⁻¹)⁻¹ * x := by group
  rw [heq]
  exact h3

private lemma mem_preimage_mul_inv_tsupport {G : Type*} [Group G] [TopologicalSpace G]
    {H : Subgroup G} [H.Normal] {u₀ : G → ℝ} {K : Set G} {x : G} (hx : x ∈ K)
    {h : H} (hne : u₀ ((h : G)⁻¹ * x) ≠ 0) :
    h ∈ (Subtype.val : H → G) ⁻¹' (K * (tsupport u₀ ∩
      ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) '' K)))⁻¹) := by
  have hxS : (h : G)⁻¹ * x ∈ tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
      ((QuotientGroup.mk : G → G ⧸ H) '' K)) := by
    refine ⟨subset_tsupport u₀ hne, ?_⟩
    rw [mem_preimage, quotient_mk_inv_mul_eq]
    exact ⟨x, hx, rfl⟩
  refine ⟨x, hx, ((h : G)⁻¹ * x)⁻¹, ?_, ?_⟩
  · simpa [Set.mem_inv] using hxS
  · group

private lemma hasCompactSupport_inv_mul_of_tsupport {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {H : Subgroup G} [H.Normal] {u₀ : G → ℝ}
    (hclosed : IsClosed (H : Set G)) {x : G}
    (hS : IsCompact (tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
      ((QuotientGroup.mk : G → G ⧸ H) '' {x})))) :
    HasCompactSupport (fun h : H ↦ u₀ ((h : G)⁻¹ * x)) := by
  let C : Set H := (Subtype.val : H → G) ⁻¹' ({x} * (tsupport u₀ ∩
    ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) '' {x})))⁻¹)
  have hC_comp : IsCompact C := isCompact_inv_mul_preimage_tsupport hclosed isCompact_singleton hS
  refine HasCompactSupport.intro' hC_comp hC_comp.isClosed fun h hh ↦ ?_
  by_contra hne
  exact hh (mem_preimage_mul_inv_tsupport (mem_singleton x) hne)

/-! ### Subgroup indentations -/

section IsSubgroupIndentation

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- An $H$-indentation on a topological group `G` relative to a subgroup `H` equipped with a
measure `μH` is a continuous nonnegative function `u₀ : G → ℝ` whose topological support
intersects every saturated preimage `π ⁻¹' (π '' K)` of a compact set `K ⊆ G` in a compact set,
and whose orbit integral `∫ h : H, u₀ ((h : G)⁻¹ * x) ∂μH` equals `1` for every `x : G`. -/
def IsSubgroupIndentation (H : Subgroup G) [MeasurableSpace H] (μH : Measure H)
    (u₀ : G → ℝ) : Prop :=
  Continuous u₀ ∧
  (∀ x : G, 0 ≤ u₀ x) ∧
  (∀ K : Set G, IsCompact K →
    IsCompact (tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
      ((QuotientGroup.mk : G → G ⧸ H) '' K)))) ∧
  (∀ x : G, ∫ h : H, u₀ ((h : G)⁻¹ * x) ∂μH = 1)

/-- Definitional characterization of `MeasureTheory.IsSubgroupIndentation`. -/
theorem isSubgroupIndentation_def (H : Subgroup G) [MeasurableSpace H] (μH : Measure H)
    (u₀ : G → ℝ) :
    IsSubgroupIndentation H μH u₀ ↔
      Continuous u₀ ∧
      (∀ x : G, 0 ≤ u₀ x) ∧
      (∀ K : Set G, IsCompact K →
        IsCompact (tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
          ((QuotientGroup.mk : G → G ⧸ H) '' K)))) ∧
      (∀ x : G, ∫ h : H, u₀ ((h : G)⁻¹ * x) ∂μH = 1) :=
  Iff.rfl

/-- Characterization of `MeasureTheory.IsSubgroupIndentation`. -/
@[simp, grind =]
theorem isSubgroupIndentation_iff (H : Subgroup G) [MeasurableSpace H] (μH : Measure H)
    (u₀ : G → ℝ) :
    IsSubgroupIndentation H μH u₀ ↔
      Continuous u₀ ∧
      (∀ x : G, 0 ≤ u₀ x) ∧
      (∀ K : Set G, IsCompact K →
        IsCompact (tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
          ((QuotientGroup.mk : G → G ⧸ H) '' K)))) ∧
      (∀ x : G, ∫ h : H, u₀ ((h : G)⁻¹ * x) ∂μH = 1) :=
  Iff.rfl

namespace IsSubgroupIndentation

variable {H : Subgroup G} [MeasurableSpace H] {μH : Measure H} {u₀ : G → ℝ}

/-- An $H$-indentation is continuous. -/
theorem continuous (hu₀ : IsSubgroupIndentation H μH u₀) : Continuous u₀ :=
  hu₀.1

/-- An $H$-indentation is pointwise nonnegative. -/
theorem nonneg (hu₀ : IsSubgroupIndentation H μH u₀) (x : G) : 0 ≤ u₀ x :=
  hu₀.2.1 x

/-- The orbit integral of an $H$-indentation equals `1` at every point `x : G`. -/
theorem integral_inv_mul_eq_one (hu₀ : IsSubgroupIndentation H μH u₀) (x : G) :
    ∫ h : H, u₀ ((h : G)⁻¹ * x) ∂μH = 1 :=
  hu₀.2.2.2 x

/-- The topological support of an $H$-indentation intersects the preimage of any compact set
`K' ⊆ G ⧸ H` in a compact set. -/
theorem isCompact_tsupport_inter_preimage [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space (G ⧸ H)] (hu₀ : IsSubgroupIndentation H μH u₀) {K' : Set (G ⧸ H)}
    (hK' : IsCompact K') :
    IsCompact (tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' K')) := by
  obtain ⟨K, hK_comp, hK'_sub⟩ := exists_isCompact_image_quotient_superset H hK'
  have hbig : IsCompact (tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
      ((QuotientGroup.mk : G → G ⧸ H) '' K))) :=
    hu₀.2.2.1 K hK_comp
  have hclosed : IsClosed ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' K') :=
    hK'.isClosed.preimage QuotientGroup.continuous_mk
  have hsub : tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' K') ⊆
      tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
        ((QuotientGroup.mk : G → G ⧸ H) '' K)) :=
    inter_subset_inter_right _ (preimage_mono hK'_sub)
  have hclosed_inter : IsClosed (tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' K')) :=
    (isClosed_tsupport u₀).inter hclosed
  exact hbig.of_isClosed_subset hclosed_inter hsub

/-- For each `x : G`, the orbit slice `h ↦ u₀ ((h : G)⁻¹ * x)` of an $H$-indentation has
compact support on `H`. -/
theorem hasCompactSupport_inv_mul [IsTopologicalGroup G] [T2Space G] [H.Normal]
    (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀) (x : G) :
    HasCompactSupport (fun h : H ↦ u₀ ((h : G)⁻¹ * x)) :=
  hasCompactSupport_inv_mul_of_tsupport hclosed (hu₀.2.2.1 {x} isCompact_singleton)

/-- For each `x : G`, the orbit slice `h ↦ u₀ ((h : G)⁻¹ * x)` of an $H$-indentation is
integrable with respect to `μH`. -/
theorem integrable_inv_mul [IsTopologicalGroup G] [T2Space G] [H.Normal]
    [OpensMeasurableSpace H] [IsFiniteMeasureOnCompacts μH]
    (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀) (x : G) :
    Integrable (fun h : H ↦ u₀ ((h : G)⁻¹ * x)) μH := by
  have hcont : Continuous (fun h : H ↦ u₀ ((h : G)⁻¹ * x)) :=
    hu₀.continuous.comp ((continuous_subtype_val.inv).mul continuous_const)
  exact hcont.integrable_of_hasCompactSupport (hu₀.hasCompactSupport_inv_mul hclosed x)

end IsSubgroupIndentation

end IsSubgroupIndentation

/-! ### Diagonalized indentation weight -/

section DiagIndentationWeight

variable {G : Type*} [Group G]

/-- The diagonalized weight $u_0^\Delta(x, y) := \int_H u_0(h^{-1} x)\, u_0(h^{-1} y)\, d\mu_H(h)$
associated with a function `u₀ : G → ℝ` and a measure `μH` on a subgroup `H ≤ G`. -/
noncomputable def diagIndentationWeight (H : Subgroup G) [MeasurableSpace H]
    (μH : Measure H) (u₀ : G → ℝ) (x y : G) : ℝ :=
  ∫ h : H, u₀ ((h : G)⁻¹ * x) * u₀ ((h : G)⁻¹ * y) ∂μH

/-- Definitional equation for `MeasureTheory.diagIndentationWeight`. -/
theorem diagIndentationWeight_def (H : Subgroup G) [MeasurableSpace H]
    (μH : Measure H) (u₀ : G → ℝ) (x y : G) :
    diagIndentationWeight H μH u₀ x y =
      ∫ h : H, u₀ ((h : G)⁻¹ * x) * u₀ ((h : G)⁻¹ * y) ∂μH :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.diagIndentationWeight`. -/
@[simp, grind =]
theorem diagIndentationWeight_apply (H : Subgroup G) [MeasurableSpace H]
    (μH : Measure H) (u₀ : G → ℝ) (x y : G) :
    diagIndentationWeight H μH u₀ x y =
      ∫ h : H, u₀ ((h : G)⁻¹ * x) * u₀ ((h : G)⁻¹ * y) ∂μH :=
  rfl

/-- The diagonalized weight is nonnegative whenever `u₀` is nonnegative. -/
theorem diagIndentationWeight_nonneg {H : Subgroup G} [MeasurableSpace H] {μH : Measure H}
    {u₀ : G → ℝ} (hu₀ : ∀ z : G, 0 ≤ u₀ z) (x y : G) :
    0 ≤ diagIndentationWeight H μH u₀ x y :=
  integral_nonneg fun _ ↦ mul_nonneg (hu₀ _) (hu₀ _)

/-- The diagonalized weight is symmetric in its two group arguments. -/
theorem diagIndentationWeight_comm (H : Subgroup G) [MeasurableSpace H] (μH : Measure H)
    (u₀ : G → ℝ) (x y : G) :
    diagIndentationWeight H μH u₀ x y = diagIndentationWeight H μH u₀ y x := by
  simp only [diagIndentationWeight_def, mul_comm]

/-- The diagonalized weight is invariant under diagonal left translation by elements of `H`
when `μH` is left-invariant. -/
theorem diagIndentationWeight_mul_left {H : Subgroup G} [MeasurableSpace H] [MeasurableMul H]
    {μH : Measure H} [μH.IsMulLeftInvariant] (u₀ : G → ℝ) (h₀ : H) (x y : G) :
    diagIndentationWeight H μH u₀ ((h₀ : G) * x) ((h₀ : G) * y) =
      diagIndentationWeight H μH u₀ x y := by
  rw [diagIndentationWeight_def, diagIndentationWeight_def]
  have hshift := integral_mul_left_eq_self
    (fun h : H ↦ u₀ ((h : G)⁻¹ * ((h₀ : G) * x)) * u₀ ((h : G)⁻¹ * ((h₀ : G) * y))) (μ := μH) h₀
  rw [← hshift]
  congr 1
  ext h
  simp only [Subgroup.coe_mul, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Relating left- and right-shifted diagonal evaluations of `diagIndentationWeight`. -/
theorem diagIndentationWeight_inv_mul_left {H : Subgroup G} [MeasurableSpace H]
    [MeasurableMul H] {μH : Measure H} [μH.IsMulLeftInvariant] (u₀ : G → ℝ) (h₀ : H) (x : G) :
    diagIndentationWeight H μH u₀ ((h₀ : G)⁻¹ * x) x =
      diagIndentationWeight H μH u₀ x ((h₀ : G) * x) := by
  have h := diagIndentationWeight_mul_left (μH := μH) u₀ h₀ ((h₀ : G)⁻¹ * x) x
  simpa [mul_inv_cancel_left] using h.symm

variable [TopologicalSpace G]

/-- The diagonalized weight of an $H$-indentation is jointly continuous on `G × G`. -/
theorem continuous_diagIndentationWeight [IsTopologicalGroup G] [LocallyCompactSpace G]
    {H : Subgroup G} [H.Normal] [MeasurableSpace H] [OpensMeasurableSpace H]
    {μH : Measure H} [IsFiniteMeasureOnCompacts μH] {u₀ : G → ℝ}
    (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀) :
    Continuous (Function.uncurry (diagIndentationWeight H μH u₀)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  obtain ⟨K₁, hK₁_comp, hK₁_nhds⟩ := exists_compact_mem_nhds x₀
  obtain ⟨K₂, hK₂_comp, hK₂_nhds⟩ := exists_compact_mem_nhds y₀
  have hS₁_comp := hu₀.2.2.1 K₁ hK₁_comp
  let C : Set H := (Subtype.val : H → G) ⁻¹' (K₁ * (tsupport u₀ ∩
    ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) '' K₁)))⁻¹)
  have hC_comp : IsCompact C := isCompact_inv_mul_preimage_tsupport hclosed hK₁_comp hS₁_comp
  have hcontOn : ContinuousOn
      (fun p : G × G ↦ ∫ h : H, u₀ ((h : G)⁻¹ * p.1) * u₀ ((h : G)⁻¹ * p.2) ∂μH) (K₁ ×ˢ K₂) := by
    apply continuousOn_integral_of_compact_support hC_comp
    · have hc : Continuous (fun q : (G × G) × H ↦
          u₀ ((q.2 : G)⁻¹ * q.1.1) * u₀ ((q.2 : G)⁻¹ * q.1.2)) := by
        have h1 : Continuous (fun q : (G × G) × H ↦ u₀ ((q.2 : G)⁻¹ * q.1.1)) :=
          hu₀.continuous.comp ((continuous_subtype_val.comp continuous_snd).inv.mul
            (continuous_fst.comp continuous_fst))
        have h2 : Continuous (fun q : (G × G) × H ↦ u₀ ((q.2 : G)⁻¹ * q.1.2)) :=
          hu₀.continuous.comp ((continuous_subtype_val.comp continuous_snd).inv.mul
            (continuous_snd.comp continuous_fst))
        exact h1.mul h2
      exact hc.continuousOn
    · intro p h hp hh
      by_contra hne
      exact hh (mem_preimage_mul_inv_tsupport hp.1 (left_ne_zero_of_mul hne))
  exact hcontOn.continuousAt (prod_mem_nhds hK₁_nhds hK₂_nhds)

namespace IsSubgroupIndentation

/-- For each `x : G`, the function `h ↦ u₀^Δ((h : G)⁻¹ * x, x)` has compact support on `H`. -/
theorem hasCompactSupport_diagIndentationWeight_inv_mul_left [IsTopologicalGroup G] [T2Space G]
    {H : Subgroup G} [H.Normal] [MeasurableSpace H] {μH : Measure H} {u₀ : G → ℝ}
    (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀) (x : G) :
    HasCompactSupport (fun h : H ↦ diagIndentationWeight H μH u₀ ((h : G)⁻¹ * x) x) := by
  have hS := hu₀.2.2.1 {x} isCompact_singleton
  let C : Set H := (Subtype.val : H → G) ⁻¹' ({x} * (tsupport u₀ ∩
    ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) '' {x})))⁻¹)
  have hC_comp : IsCompact C := isCompact_inv_mul_preimage_tsupport hclosed isCompact_singleton hS
  let D : Set H := C * C⁻¹
  have hD_comp : IsCompact D := hC_comp.mul hC_comp.inv
  refine HasCompactSupport.intro' hD_comp hD_comp.isClosed fun h hh ↦ ?_
  rw [diagIndentationWeight_def]
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun k ↦ ?_
  by_contra hne
  apply hh
  have hk1 : u₀ (((h * k : H) : G)⁻¹ * x) ≠ 0 := by
    simpa [Subgroup.coe_mul, mul_inv_rev, mul_assoc] using left_ne_zero_of_mul hne
  have hmem_k : k ∈ C := mem_preimage_mul_inv_tsupport (mem_singleton x) (right_ne_zero_of_mul hne)
  have hmem_hk : h * k ∈ C := mem_preimage_mul_inv_tsupport (mem_singleton x) hk1
  exact ⟨h * k, hmem_hk, k⁻¹, by simpa using hmem_k, by group⟩

/-- For each `x : G`, the function `h ↦ u₀^Δ((h : G)⁻¹ * x, x)` is integrable with respect to
`μH`. -/
theorem integrable_diagIndentationWeight_inv_mul_left [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] {H : Subgroup G} [H.Normal] [MeasurableSpace H]
    [OpensMeasurableSpace H] {μH : Measure H} [IsFiniteMeasureOnCompacts μH] {u₀ : G → ℝ}
    (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀) (x : G) :
    Integrable (fun h : H ↦ diagIndentationWeight H μH u₀ ((h : G)⁻¹ * x) x) μH := by
  have hcont : Continuous (fun h : H ↦ diagIndentationWeight H μH u₀ ((h : G)⁻¹ * x) x) :=
    (continuous_diagIndentationWeight hclosed hu₀).comp
      (((continuous_subtype_val.inv).mul continuous_const).prodMk continuous_const)
  exact hcont.integrable_of_hasCompactSupport
    (hu₀.hasCompactSupport_diagIndentationWeight_inv_mul_left hclosed x)

/-- Integrating the diagonalized weight `h ↦ u₀^Δ((h : G)⁻¹ * x, x)` over `H` yields `1`
when `μH` is right-invariant. -/
theorem integral_diagIndentationWeight_inv_mul_left [IsTopologicalGroup G] [T2Space G]
    {H : Subgroup G} [H.Normal] [MeasurableSpace H] [OpensMeasurableSpace H]
    [MeasurableMul H] {μH : Measure H} [IsFiniteMeasureOnCompacts μH] [μH.IsMulRightInvariant]
    {u₀ : G → ℝ} (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (x : G) :
    ∫ h : H, diagIndentationWeight H μH u₀ ((h : G)⁻¹ * x) x ∂μH = 1 := by
  have hS := hu₀.2.2.1 {x} isCompact_singleton
  let C : Set H := (Subtype.val : H → G) ⁻¹' ({x} * (tsupport u₀ ∩
    ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) '' {x})))⁻¹)
  have hC_comp : IsCompact C := isCompact_inv_mul_preimage_tsupport hclosed isCompact_singleton hS
  let D : Set H := C * C⁻¹
  have hD_comp : IsCompact D := hC_comp.mul hC_comp.inv
  let F : H → H → ℝ := fun h k ↦ u₀ ((k : G)⁻¹ * ((h : G)⁻¹ * x)) * u₀ ((k : G)⁻¹ * x)
  have hF_cont : Continuous F.uncurry := by
    have h1 : Continuous (fun p : H × H ↦ u₀ ((p.2 : G)⁻¹ * ((p.1 : G)⁻¹ * x))) :=
      hu₀.continuous.comp ((continuous_subtype_val.comp continuous_snd).inv.mul
        ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_const))
    have h2 : Continuous (fun p : H × H ↦ u₀ ((p.2 : G)⁻¹ * x)) :=
      hu₀.continuous.comp ((continuous_subtype_val.comp continuous_snd).inv.mul continuous_const)
    exact h1.mul h2
  have hF_supp : HasCompactSupport F.uncurry := by
    refine HasCompactSupport.intro' (hD_comp.prod hC_comp)
      (hD_comp.isClosed.prod hC_comp.isClosed) fun p hp ↦ ?_
    by_contra hne
    apply hp
    have hk1 : u₀ (((p.1 * p.2 : H) : G)⁻¹ * x) ≠ 0 := by
      simpa [Subgroup.coe_mul, mul_inv_rev, mul_assoc] using left_ne_zero_of_mul hne
    have hmem_k : p.2 ∈ C :=
      mem_preimage_mul_inv_tsupport (mem_singleton x) (right_ne_zero_of_mul hne)
    have hmem_hk : p.1 * p.2 ∈ C := mem_preimage_mul_inv_tsupport (mem_singleton x) hk1
    exact ⟨⟨p.1 * p.2, hmem_hk, p.2⁻¹, by simpa using hmem_k, by group⟩, hmem_k⟩
  calc
    ∫ h : H, diagIndentationWeight H μH u₀ ((h : G)⁻¹ * x) x ∂μH
        = ∫ h : H, (∫ k : H, F h k ∂μH) ∂μH := rfl
    _ = ∫ k : H, (∫ h : H, F h k ∂μH) ∂μH :=
      integral_integral_swap_of_hasCompactSupport hF_cont hF_supp
    _ = ∫ k : H, (∫ h : H, u₀ (((h * k : H) : G)⁻¹ * x) ∂μH) * u₀ ((k : G)⁻¹ * x) ∂μH := by
      congr 1
      ext k
      rw [← integral_mul_const]
      congr 1
      ext h
      simp [F, Subgroup.coe_mul, mul_inv_rev, mul_assoc]
    _ = ∫ k : H, (∫ h : H, u₀ ((h : G)⁻¹ * x) ∂μH) * u₀ ((k : G)⁻¹ * x) ∂μH := by
      congr 1
      ext k
      congr 1
      exact integral_mul_right_eq_self (fun h : H ↦ u₀ ((h : G)⁻¹ * x)) k
    _ = 1 := by
      simp_rw [hu₀.integral_inv_mul_eq_one x, one_mul]
      exact hu₀.integral_inv_mul_eq_one x

/-- Integrating the diagonalized weight `h ↦ u₀^Δ(x, (h : G)⁻¹ * x)` over `H` yields `1`
when `μH` is right-invariant. -/
theorem integral_diagIndentationWeight_inv_mul_right [IsTopologicalGroup G] [T2Space G]
    {H : Subgroup G} [H.Normal] [MeasurableSpace H] [OpensMeasurableSpace H]
    [MeasurableMul H] {μH : Measure H} [IsFiniteMeasureOnCompacts μH] [μH.IsMulRightInvariant]
    {u₀ : G → ℝ} (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    (x : G) :
    ∫ h : H, diagIndentationWeight H μH u₀ x ((h : G)⁻¹ * x) ∂μH = 1 := by
  simp_rw [diagIndentationWeight_comm H μH u₀ x]
  exact hu₀.integral_diagIndentationWeight_inv_mul_left hclosed x

end IsSubgroupIndentation

end DiagIndentationWeight

/-! ### Lifted kernel operator `Ψ_{u₀}^Δ` -/

section IndentationLift

variable {G : Type*} [Group G]

/-- The lifted kernel operator
$\Psi_{u_0}^\Delta(u)(x, y) := u_0^\Delta(x, y) \cdot u(\pi(x), \pi(y))$ lifting a function `u`
on `(G ⧸ H) × (G ⧸ H)` to `G × G`. -/
noncomputable def indentationLift (H : Subgroup G) [MeasurableSpace H]
    (μH : Measure H) (u₀ : G → ℝ) (u : (G ⧸ H) × (G ⧸ H) → ℂ) (p : G × G) : ℂ :=
  (diagIndentationWeight H μH u₀ p.1 p.2 : ℂ) * u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)

/-- Definitional equation for `MeasureTheory.indentationLift`. -/
theorem indentationLift_def (H : Subgroup G) [MeasurableSpace H]
    (μH : Measure H) (u₀ : G → ℝ) (u : (G ⧸ H) × (G ⧸ H) → ℂ) (p : G × G) :
    indentationLift H μH u₀ u p =
      (diagIndentationWeight H μH u₀ p.1 p.2 : ℂ) *
        u (QuotientGroup.mk p.1, QuotientGroup.mk p.2) :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.indentationLift`. -/
@[simp, grind =]
theorem indentationLift_apply (H : Subgroup G) [MeasurableSpace H]
    (μH : Measure H) (u₀ : G → ℝ) (u : (G ⧸ H) × (G ⧸ H) → ℂ) (x y : G) :
    indentationLift H μH u₀ u (x, y) =
      (diagIndentationWeight H μH u₀ x y : ℂ) * u (QuotientGroup.mk x, QuotientGroup.mk y) :=
  rfl

/-- The lifted kernel operator maps `0` to `0`. -/
@[simp]
theorem indentationLift_zero (H : Subgroup G) [MeasurableSpace H]
    (μH : Measure H) (u₀ : G → ℝ) (p : G × G) :
    indentationLift H μH u₀ 0 p = 0 := by
  simp [indentationLift_def]

/-- The lifted kernel operator is additive in the kernel `u`. -/
theorem indentationLift_add (H : Subgroup G) [MeasurableSpace H]
    (μH : Measure H) (u₀ : G → ℝ) (u v : (G ⧸ H) × (G ⧸ H) → ℂ) (p : G × G) :
    indentationLift H μH u₀ (u + v) p =
      indentationLift H μH u₀ u p + indentationLift H μH u₀ v p := by
  simp [indentationLift_def, mul_add]

/-- The lifted kernel operator is `ℂ`-homogeneous in the kernel `u`. -/
theorem indentationLift_smul (H : Subgroup G) [MeasurableSpace H]
    (μH : Measure H) (u₀ : G → ℝ) (c : ℂ) (u : (G ⧸ H) × (G ⧸ H) → ℂ) (p : G × G) :
    indentationLift H μH u₀ (c • u) p = c * indentationLift H μH u₀ u p := by
  simp only [indentationLift_def, Pi.smul_apply, smul_eq_mul]
  ring

/-- The lifted kernel is invariant under diagonal left translation by elements of a normal
subgroup `H` when `μH` is left-invariant. -/
theorem indentationLift_mul_left {H : Subgroup G} [H.Normal] [MeasurableSpace H]
    [MeasurableMul H] {μH : Measure H} [μH.IsMulLeftInvariant]
    (u₀ : G → ℝ) (u : (G ⧸ H) × (G ⧸ H) → ℂ) (h₀ : H) (x y : G) :
    indentationLift H μH u₀ u ((h₀ : G) * x, (h₀ : G) * y) =
      indentationLift H μH u₀ u (x, y) := by
  simp only [indentationLift_apply, diagIndentationWeight_mul_left, quotient_mk_mul_eq]

/-- Relating left- and right-shifted diagonal evaluations of `indentationLift`. -/
theorem indentationLift_inv_mul_left_eq_right {H : Subgroup G} [H.Normal] [MeasurableSpace H]
    [MeasurableMul H] {μH : Measure H} [μH.IsMulLeftInvariant]
    (u₀ : G → ℝ) (u : (G ⧸ H) × (G ⧸ H) → ℂ) (h : H) (x : G) :
    indentationLift H μH u₀ u ((h : G)⁻¹ * x, x) =
      indentationLift H μH u₀ u (x, (h : G) * x) := by
  simp only [indentationLift_apply, diagIndentationWeight_inv_mul_left, quotient_mk_inv_mul_eq,
    quotient_mk_mul_eq]

/-- Pointwise norm of the lifted kernel when `u₀` is nonnegative. -/
theorem norm_indentationLift {H : Subgroup G} [MeasurableSpace H] {μH : Measure H}
    {u₀ : G → ℝ} (hu₀ : ∀ z : G, 0 ≤ u₀ z) (u : (G ⧸ H) × (G ⧸ H) → ℂ) (x y : G) :
    ‖indentationLift H μH u₀ u (x, y)‖ =
      diagIndentationWeight H μH u₀ x y * ‖u (QuotientGroup.mk x, QuotientGroup.mk y)‖ := by
  rw [indentationLift_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (diagIndentationWeight_nonneg hu₀ x y)]

/-- Commutation of `indentationLift` with taking pointwise norms when `u₀` is nonnegative. -/
theorem ofReal_norm_indentationLift {H : Subgroup G} [MeasurableSpace H] {μH : Measure H}
    {u₀ : G → ℝ} (hu₀ : ∀ z : G, 0 ≤ u₀ z) (u : (G ⧸ H) × (G ⧸ H) → ℂ) (x y : G) :
    (‖indentationLift H μH u₀ u (x, y)‖ : ℂ) =
      indentationLift H μH u₀ (fun q ↦ (‖u q‖ : ℂ)) (x, y) := by
  rw [norm_indentationLift hu₀, Complex.ofReal_mul, indentationLift_apply]

/-- Multiplication of a kernel on `(G ⧸ H) × (G ⧸ H)` by a function `ρ` commutes with
`indentationLift`. -/
theorem indentationLift_mul_comp (H : Subgroup G) [MeasurableSpace H] (μH : Measure H)
    (u₀ : G → ℝ) (ρ u : (G ⧸ H) × (G ⧸ H) → ℂ) (p : G × G) :
    indentationLift H μH u₀ (fun q ↦ ρ q * u q) p =
      ρ (QuotientGroup.mk p.1, QuotientGroup.mk p.2) * indentationLift H μH u₀ u p := by
  simp only [indentationLift_def]
  ring

/-- Multiplication of a kernel on `(G ⧸ H) × (G ⧸ H)` by a compactly supported continuous
function `ρ ∈ C_c((G ⧸ H) × (G ⧸ H), ℂ)` commutes with `indentationLift`. -/
theorem indentationLift_mul_comp_cc [TopologicalSpace G] (H : Subgroup G) [MeasurableSpace H]
    (μH : Measure H) (u₀ : G → ℝ) (ρ : C_c((G ⧸ H) × (G ⧸ H), ℂ))
    (u : (G ⧸ H) × (G ⧸ H) → ℂ) (p : G × G) :
    indentationLift H μH u₀ (fun q ↦ ρ q * u q) p =
      ρ (QuotientGroup.mk p.1, QuotientGroup.mk p.2) * indentationLift H μH u₀ u p :=
  indentationLift_mul_comp H μH u₀ ρ u p

namespace IsSubgroupIndentation

variable [TopologicalSpace G]

/-- Lifting an `AEStronglyMeasurable` pullback kernel via an $H$-indentation preserves
`AEStronglyMeasurable`. -/
theorem aestronglyMeasurable_indentationLift [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [OpensMeasurableSpace (G × G)]
    {H : Subgroup G} [H.Normal] [MeasurableSpace H] [OpensMeasurableSpace H]
    {μH : Measure H} [IsFiniteMeasureOnCompacts μH] {u₀ : G → ℝ}
    (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    {ν : Measure (G × G)} {u : (G ⧸ H) × (G ⧸ H) → ℂ}
    (hu : AEStronglyMeasurable (fun p : G × G ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) ν) :
    AEStronglyMeasurable (indentationLift H μH u₀ u) ν := by
  have hw : Continuous (fun p : G × G ↦ (diagIndentationWeight H μH u₀ p.1 p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_diagIndentationWeight hclosed hu₀)
  exact hw.aestronglyMeasurable.mul hu

/-- Lifting a locally integrable pullback kernel via an $H$-indentation preserves local
integrability on `G × G`. -/
theorem locallyIntegrable_indentationLift [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace (G × G)]
    {H : Subgroup G} [H.Normal] [MeasurableSpace H] [OpensMeasurableSpace H]
    {μH : Measure H} [IsFiniteMeasureOnCompacts μH] {u₀ : G → ℝ}
    (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    {ν : Measure (G × G)} {u : (G ⧸ H) × (G ⧸ H) → ℂ}
    (hu : LocallyIntegrable (fun p : G × G ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) ν) :
    LocallyIntegrable (indentationLift H μH u₀ u) ν := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hw : Continuous (fun p : G × G ↦ (diagIndentationWeight H μH u₀ p.1 p.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_diagIndentationWeight hclosed hu₀)
  exact IntegrableOn.continuousOn_mul hw.continuousOn (hu.integrableOn_isCompact hK) hK

/-- Multiplying a kernel `u` on `(G ⧸ H) × (G ⧸ H)` by `ρ ∈ C_c((G ⧸ H) × (G ⧸ H), ℂ)`
preserves local integrability of its indentation lift on `G × G`. -/
theorem locallyIntegrable_indentationLift_mul_cc [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace (G × G)]
    {H : Subgroup G} [H.Normal] [MeasurableSpace H] [OpensMeasurableSpace H]
    {μH : Measure H} [IsFiniteMeasureOnCompacts μH] {u₀ : G → ℝ}
    (hclosed : IsClosed (H : Set G)) (hu₀ : IsSubgroupIndentation H μH u₀)
    {ν : Measure (G × G)} (ρ : C_c((G ⧸ H) × (G ⧸ H), ℂ)) {u : (G ⧸ H) × (G ⧸ H) → ℂ}
    (hu : LocallyIntegrable (fun p : G × G ↦ u (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) ν) :
    LocallyIntegrable (indentationLift H μH u₀ (fun q ↦ ρ q * u q)) ν := by
  rw [locallyIntegrable_iff]
  intro K hK
  have hlift : IntegrableOn (indentationLift H μH u₀ u) K ν :=
    (hu₀.locallyIntegrable_indentationLift hclosed hu).integrableOn_isCompact hK
  have hρ : Continuous (fun p : G × G ↦ ρ (QuotientGroup.mk p.1, QuotientGroup.mk p.2)) :=
    ρ.continuous.comp (QuotientGroup.continuous_mk.prodMap QuotientGroup.continuous_mk)
  have heq : indentationLift H μH u₀ (fun q ↦ ρ q * u q) =
      fun p : G × G ↦ ρ (QuotientGroup.mk p.1, QuotientGroup.mk p.2) *
        indentationLift H μH u₀ u p := by
    ext p
    exact indentationLift_mul_comp_cc H μH u₀ ρ u p
  rw [heq]
  exact IntegrableOn.continuousOn_mul hρ.continuousOn hlift hK

end IsSubgroupIndentation

end IndentationLift

/-! ### Existence of subgroup indentations -/

section Existence

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]

private lemma exists_locally_finite_quotient_cover (H : Subgroup G) [H.Normal]
    (hclosed : IsClosed (H : Set G)) :
    ∃ g : G → ℝ, Continuous g ∧ (∀ x : G, 0 ≤ g x) ∧
      (∀ K : Set G, IsCompact K →
        IsCompact (tsupport g ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
          ((QuotientGroup.mk : G → G ⧸ H) '' K)))) ∧
      (∀ q : G ⧸ H, ∃ y : G, (QuotientGroup.mk y : G ⧸ H) = q ∧ 0 < g y) := by
  have : IsClosed (H : Set G) := hclosed
  have : T3Space (G ⧸ H) := QuotientGroup.instT3Space H
  let π : G → G ⧸ H := QuotientGroup.mk
  have hπ_cont : Continuous π := QuotientGroup.continuous_mk
  let E : CompactExhaustion (G ⧸ H) := (CompactExhaustion.choice (G ⧸ H)).shiftr.shiftr
  have hE0 : E 0 = ∅ := rfl
  have hE1 : E 1 = ∅ := rfl
  have hann_comp : ∀ n : ℕ, IsCompact (E (n + 2) \ interior (E (n + 1))) := fun n ↦
    (E.isCompact (n + 2)).diff isOpen_interior
  have hshell_sub : ∀ n : ℕ,
      E (n + 2) \ interior (E (n + 1)) ⊆ interior (E (n + 3)) \ E n := fun n q hq ↦
    ⟨E.subset_interior_succ (n + 2) hq.1, fun hqn ↦ hq.2 (E.subset_interior_succ n hqn)⟩
  have hshell_open : ∀ n : ℕ, IsOpen (interior (E (n + 3)) \ E n) := fun n ↦
    isOpen_interior.sdiff (E.isCompact n).isClosed
  have hbuild : ∀ n : ℕ, ∃ φ : C(G, ℝ), (∀ x, 0 ≤ φ x) ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ π ⁻¹' (E (n + 3) \ interior (E n)) ∧
      (∀ q ∈ E (n + 2) \ interior (E (n + 1)), ∃ x : G, π x = q ∧ φ x = 1) := by
    intro n
    obtain ⟨L, hL_comp, hL_cov⟩ := exists_isCompact_image_quotient_superset H (hann_comp n)
    let K : Set G := L ∩ (π ⁻¹' (E (n + 2) \ interior (E (n + 1))))
    have hK_comp : IsCompact K := hL_comp.inter_right ((hann_comp n).isClosed.preimage hπ_cont)
    obtain ⟨M, -, hM_closed, hKM, hMU⟩ := exists_compact_closed_between hK_comp
      ((hshell_open n).preimage hπ_cont) (fun x hx ↦ hshell_sub n hx.2)
    obtain ⟨φ, hφ_one, hφ_zero, hφ_supp, hφ_Icc⟩ := exists_continuous_one_zero_of_isCompact
      hK_comp isOpen_interior.isClosed_compl (disjoint_compl_right_iff_subset.mpr hKM)
    refine ⟨φ, fun x ↦ (hφ_Icc x).1, hφ_supp, ?_, ?_⟩
    · refine (closure_minimal (fun x hx ↦ ?_) hM_closed).trans fun x hx ↦
        ⟨interior_subset (hMU hx).1, fun hxi ↦ (hMU hx).2 (interior_subset hxi)⟩
      by_contra hxM
      exact hx (hφ_zero fun hxi ↦ hxM (interior_subset hxi))
    · intro q hq
      obtain ⟨x, hxL, hxq⟩ := hL_cov hq
      refine ⟨x, hxq, hφ_one ⟨hxL, ?_⟩⟩
      change (QuotientGroup.mk x : G ⧸ H) ∈ E (n + 2) \ interior (E (n + 1))
      rwa [hxq]
  choose φ hφ_nonneg hφ_supp hφ_tsupp hφ_one using hbuild
  let g : G → ℝ := fun x ↦ ∑' n : ℕ, φ n x
  have hvanish : ∀ (m : ℕ) (x : G), π x ∈ interior (E m) → ∀ n ≥ m, φ n x = 0 := by
    intro m x hx n hn
    by_contra hne
    exact (hφ_tsupp n (subset_tsupport (φ n) hne)).2 (interior_mono (E.subset hn) hx)
  have hg_eq_sum : ∀ (m : ℕ) (x : G), π x ∈ interior (E m) →
      g x = ∑ n ∈ Finset.range m, φ n x := fun m x hx ↦
    tsum_eq_sum fun n hn ↦ hvanish m x hx n (Nat.le_of_not_lt (Finset.mem_range.not.mp hn))
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨m, hm⟩ := E.exists_mem (π x)
    have hsum_cont : Continuous (fun y : G ↦ ∑ n ∈ Finset.range (m + 1), φ n y) := by fun_prop
    refine hsum_cont.continuousAt.congr ?_
    filter_upwards [(isOpen_interior.preimage hπ_cont).mem_nhds (E.subset_interior_succ m hm)]
      with y hy
    exact (hg_eq_sum (m + 1) y hy).symm
  · intro x
    obtain ⟨m, hm⟩ := E.exists_mem (π x)
    rw [hg_eq_sum (m + 1) x (E.subset_interior_succ m hm)]
    exact Finset.sum_nonneg fun n _ ↦ hφ_nonneg n x
  · intro K hK
    have hK_im : IsCompact (π '' K) := hK.image hπ_cont
    obtain ⟨m, hm⟩ := E.exists_superset_of_isCompact hK_im
    let B : Set G := ⋃ n ∈ Finset.range (m + 1), tsupport (φ n)
    have hB_comp : IsCompact B := (Finset.range (m + 1)).isCompact_biUnion fun n _ ↦ hφ_supp n
    have hsub : tsupport g ∩ (π ⁻¹' (π '' K)) ⊆ B := by
      intro x hx
      by_contra hxB
      have hnhds : (π ⁻¹' interior (E (m + 1))) ∩ Bᶜ ∈ 𝓝 x :=
        ((isOpen_interior.preimage hπ_cont).inter hB_comp.isClosed.isOpen_compl).mem_nhds
          ⟨E.subset_interior_succ m (hm hx.2), hxB⟩
      have hnot : x ∉ tsupport g := by
        rw [notMem_tsupport_iff_eventuallyEq]
        filter_upwards [hnhds] with y hy
        rw [hg_eq_sum (m + 1) y hy.1]
        exact Finset.sum_eq_zero fun n hn ↦
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hy.2 (mem_biUnion hn hmem)
      exact hnot hx.1
    exact hB_comp.of_isClosed_subset
      ((isClosed_tsupport g).inter (hK_im.isClosed.preimage hπ_cont)) hsub
  · intro q
    let k := E.find q
    have hk_mem : q ∈ E k := E.mem_find q
    have hk_ge : 2 ≤ k := by
      by_contra hlt
      push Not at hlt
      interval_cases k
      · exact notMem_empty q (hE0 ▸ hk_mem)
      · exact notMem_empty q (hE1 ▸ hk_mem)
    have hq_ann : q ∈ E (k - 2 + 2) \ interior (E (k - 2 + 1)) := by
      refine ⟨by rwa [Nat.sub_add_cancel hk_ge], fun hmem ↦ ?_⟩
      exact (not_le_of_gt (by omega : k - 2 + 1 < k)) (E.mem_iff_find_le.mp (interior_subset hmem))
    obtain ⟨y, hyq, hφy⟩ := hφ_one (k - 2) q hq_ann
    obtain ⟨m, hm⟩ := E.exists_mem (π y)
    let M := max (m + 1) (k - 2 + 1)
    refine ⟨y, hyq, ?_⟩
    rw [hg_eq_sum M y (interior_mono (E.subset (le_max_left _ _)) (E.subset_interior_succ m hm))]
    have hmemM : k - 2 ∈ Finset.range M :=
      Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
    exact lt_of_lt_of_le (by linarith : (0 : ℝ) < φ (k - 2) y)
      (Finset.single_le_sum (fun n _ ↦ hφ_nonneg n y) hmemM)

/-- Every closed normal subgroup `H` of a locally compact, second-countable, Hausdorff
topological group `G`, equipped with a left Haar measure `μH`, admits an $H$-indentation
`u₀ : G → ℝ`. -/
theorem exists_isSubgroupIndentation (H : Subgroup G) [H.Normal] [MeasurableSpace H]
    [BorelSpace H] (μH : Measure H) [μH.IsHaarMeasure] (hclosed : IsClosed (H : Set G)) :
    ∃ u₀ : G → ℝ, IsSubgroupIndentation H μH u₀ := by
  have : IsClosed (H : Set G) := hclosed
  have : T3Space (G ⧸ H) := QuotientGroup.instT3Space H
  obtain ⟨g, hg_cont, hg_nonneg, hg_supp_inter, hg_pos⟩ :=
    exists_locally_finite_quotient_cover H hclosed
  let π : G → G ⧸ H := QuotientGroup.mk
  have hπ_cont : Continuous π := QuotientGroup.continuous_mk
  let I : G → ℝ := fun x ↦ ∫ h : H, g ((h : G)⁻¹ * x) ∂μH
  have hI_cont : Continuous I := by
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds x₀
    let C : Set H := (Subtype.val : H → G) ⁻¹' (K * (tsupport g ∩ (π ⁻¹' (π '' K)))⁻¹)
    have hC_comp : IsCompact C :=
      isCompact_inv_mul_preimage_tsupport hclosed hK_comp (hg_supp_inter K hK_comp)
    have hcontOn : ContinuousOn I K := by
      apply continuousOn_integral_of_compact_support hC_comp
      · exact (hg_cont.comp ((continuous_subtype_val.comp continuous_snd).inv.mul
          continuous_fst)).continuousOn
      · intro x h hx hh
        by_contra hne
        exact hh (mem_preimage_mul_inv_tsupport hx hne)
    exact hcontOn.continuousAt hK_nhds
  have hI_inv : ∀ (h₀ : H) (x : G), I ((h₀ : G)⁻¹ * x) = I x := by
    intro h₀ x
    simp only [I]
    have hshift := integral_mul_left_eq_self (fun h : H ↦ g ((h : G)⁻¹ * ((h₀ : G)⁻¹ * x)))
      (μ := μH) h₀⁻¹
    rw [← hshift]
    congr 1
    ext h
    simp [Subgroup.coe_mul, mul_inv_rev, mul_assoc]
  have hI_pos : ∀ x : G, 0 < I x := by
    intro x
    obtain ⟨y, hyq, hgy_pos⟩ := hg_pos (π x)
    have hyx : ∃ h₁ : H, (h₁ : G)⁻¹ * x = y := by
      have hrel : (QuotientGroup.mk x : G ⧸ H) = QuotientGroup.mk y := hyq.symm
      rw [QuotientGroup.eq] at hrel
      have hmem : x * y⁻¹ ∈ H := by
        have hconj := Subgroup.Normal.conj_mem' inferInstance (x⁻¹ * y) hrel x⁻¹
        have heq : (x⁻¹)⁻¹ * (x⁻¹ * y) * x⁻¹ = y * x⁻¹ := by group
        rw [heq] at hconj
        simpa [mul_inv_rev] using H.inv_mem hconj
      exact ⟨⟨x * y⁻¹, hmem⟩, by simp [mul_inv_rev, mul_assoc]⟩
    obtain ⟨h₁, hh₁⟩ := hyx
    have hslice_cont : Continuous (fun h : H ↦ g ((h : G)⁻¹ * x)) :=
      hg_cont.comp ((continuous_subtype_val.inv).mul continuous_const)
    have hslice_int : Integrable (fun h : H ↦ g ((h : G)⁻¹ * x)) μH :=
      hslice_cont.integrable_of_hasCompactSupport
        (hasCompactSupport_inv_mul_of_tsupport hclosed (hg_supp_inter {x} isCompact_singleton))
    apply (integral_pos_iff_support_of_nonneg (fun _ ↦ hg_nonneg _) hslice_int).mpr
    exact hslice_cont.isOpen_support.measure_pos μH ⟨h₁, by simp [hh₁, hgy_pos.ne']⟩
  refine ⟨fun x ↦ g x / I x, hg_cont.div hI_cont fun x ↦ (hI_pos x).ne',
    fun x ↦ div_nonneg (hg_nonneg x) (hI_pos x).le, ?_, ?_⟩
  · intro K hK
    have htsupp_sub : tsupport (fun x ↦ g x / I x) ⊆ tsupport g :=
      closure_mono fun _ hx ↦ left_ne_zero_of_mul hx
    exact (hg_supp_inter K hK).of_isClosed_subset
      ((isClosed_tsupport _).inter ((hK.image hπ_cont).isClosed.preimage hπ_cont))
      (inter_subset_inter_left _ htsupp_sub)
  · intro x
    have hrew : (fun h : H ↦ g ((h : G)⁻¹ * x) / I ((h : G)⁻¹ * x)) =
        fun h : H ↦ g ((h : G)⁻¹ * x) / I x := by
      ext h
      rw [hI_inv h x]
    rw [hrew, integral_div]
    exact div_self (hI_pos x).ne'

end Existence

/-! ### Iterated subgroup factorization and open-subgroup restriction -/

section Factorization

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Iterated subgroup factorization of an $H$-indentation through a closed normal subgroup
`G₀ ≤ G`. Let `H₀ := G₀.subgroupOf H` (normal in `H`) carry a measure `μH₀`, and let `H ⧸ H₀`
carry a measure `μQ` satisfying the Weil quotient integral identity against `μH`. If
`u₁ : G → ℝ` is continuous and nonnegative with `∫ h₀ : H₀, u₁ ((h₀ : G)⁻¹ * x) ∂μH₀ = 1`
for every `x : G`, `ε : G ⧸ G₀ → ℝ` is continuous and nonnegative with
`∫ q : H ⧸ H₀, ε (q⁻¹ • π₀ x) ∂μQ = 1` for every `x : G` (encoded via the quotient lift on
`H ⧸ H₀`), and the support of `x ↦ ε (QuotientGroup.mk x) * u₁ x` has compact intersection
with every saturated preimage `π_H ⁻¹' (π_H '' K)`, then `u₀ x = ε (QuotientGroup.mk x) * u₁ x`
is an $H$-indentation on `G`. -/
theorem isSubgroupIndentation_mul_quotient [IsTopologicalGroup G] [T2Space G]
    {H G₀ : Subgroup G} [H.Normal] [G₀.Normal]
    [MeasurableSpace H] [MeasurableSpace (G₀.subgroupOf H)]
    [MeasurableSpace (H ⧸ G₀.subgroupOf H)]
    {μH : Measure H} {μH₀ : Measure (G₀.subgroupOf H)} {μQ : Measure (H ⧸ G₀.subgroupOf H)}
    (hclosedH : IsClosed (H : Set G))
    (hweil : ∀ F : H → ℝ, Continuous F → HasCompactSupport F →
      (hinv : ∀ (h₁ h₂ : H), QuotientGroup.mk (s := G₀.subgroupOf H) h₁ =
          QuotientGroup.mk (s := G₀.subgroupOf H) h₂ →
        ∫ h₀ : G₀.subgroupOf H, F (h₁ * (h₀ : H)) ∂μH₀ =
          ∫ h₀ : G₀.subgroupOf H, F (h₂ * (h₀ : H)) ∂μH₀) →
      ∫ h : H, F h ∂μH =
        ∫ q : H ⧸ G₀.subgroupOf H,
          Quotient.lift (fun h' : H ↦ ∫ h₀ : G₀.subgroupOf H, F (h' * (h₀ : H)) ∂μH₀)
            (fun h₁ h₂ hrel ↦ hinv h₁ h₂ (Quotient.sound hrel)) q ∂μQ)
    {ε : G ⧸ G₀ → ℝ} {u₁ : G → ℝ}
    (hε_cont : Continuous ε) (hε_nonneg : ∀ q : G ⧸ G₀, 0 ≤ ε q)
    (hu₁_cont : Continuous u₁) (hu₁_nonneg : ∀ x : G, 0 ≤ u₁ x)
    (hsupp : ∀ K : Set G, IsCompact K →
      IsCompact (tsupport (fun x : G ↦ ε (QuotientGroup.mk x) * u₁ x) ∩
        ((QuotientGroup.mk : G → G ⧸ H) ⁻¹' ((QuotientGroup.mk : G → G ⧸ H) '' K))))
    (hu₁_int : ∀ x : G, ∫ h₀ : G₀.subgroupOf H, u₁ (((h₀ : H) : G)⁻¹ * x) ∂μH₀ = 1)
    (hε_int : ∀ x : G, ∫ q : H ⧸ G₀.subgroupOf H,
      Quotient.lift (fun h' : H ↦ ε (QuotientGroup.mk ((h' : G)⁻¹ * x)))
        (fun h₁ h₂ hrel ↦ by
          have hmem : (h₁ : G)⁻¹ * (h₂ : G) ∈ G₀ :=
            (QuotientGroup.leftRel_apply.mp hrel : (h₁⁻¹ * h₂ : H) ∈ G₀.subgroupOf H)
          exact congrArg ε (quotient_mk_inv_mul_eq_of_rel hmem x)) q ∂μQ = 1) :
    IsSubgroupIndentation H μH (fun x : G ↦ ε (QuotientGroup.mk x) * u₁ x) := by
  let u₀ : G → ℝ := fun x ↦ ε (QuotientGroup.mk x) * u₁ x
  have hu₀_cont : Continuous u₀ := (hε_cont.comp QuotientGroup.continuous_mk).mul hu₁_cont
  have hu₀_nonneg : ∀ x : G, 0 ≤ u₀ x := fun x ↦ mul_nonneg (hε_nonneg _) (hu₁_nonneg x)
  refine ⟨hu₀_cont, hu₀_nonneg, hsupp, fun x ↦ ?_⟩
  let F : H → ℝ := fun h ↦ u₀ ((h : G)⁻¹ * x)
  have hF_cont : Continuous F :=
    hu₀_cont.comp ((continuous_subtype_val.inv).mul continuous_const)
  have hF_supp : HasCompactSupport F :=
    hasCompactSupport_inv_mul_of_tsupport hclosedH (hsupp {x} isCompact_singleton)
  have hinner : ∀ h' : H,
      ∫ h₀ : G₀.subgroupOf H, F (h' * (h₀ : H)) ∂μH₀ =
        ε (QuotientGroup.mk ((h' : G)⁻¹ * x)) := by
    intro h'
    have hfun : (fun h₀ : G₀.subgroupOf H ↦ F (h' * (h₀ : H))) =
        fun h₀ : G₀.subgroupOf H ↦
          ε (QuotientGroup.mk ((h' : G)⁻¹ * x)) *
            u₁ (((h₀ : H) : G)⁻¹ * ((h' : G)⁻¹ * x)) := by
      ext h₀
      have hq : (QuotientGroup.mk (((h' * (h₀ : H) : H) : G)⁻¹ * x) : G ⧸ G₀) =
          QuotientGroup.mk ((h' : G)⁻¹ * x) := by
        rw [Subgroup.coe_mul, mul_inv_rev, mul_assoc]
        exact quotient_mk_inv_mul_eq (H := G₀) ⟨((h₀ : H) : G), h₀.2⟩ ((h' : G)⁻¹ * x)
      change ε (QuotientGroup.mk (((h' * (h₀ : H) : H) : G)⁻¹ * x)) *
          u₁ (((h' * (h₀ : H) : H) : G)⁻¹ * x) = _
      rw [hq]
      simp only [Subgroup.coe_mul, mul_inv_rev, mul_assoc]
    rw [hfun, integral_const_mul, hu₁_int ((h' : G)⁻¹ * x), mul_one]
  have hinv : ∀ (h₁ h₂ : H), QuotientGroup.mk (s := G₀.subgroupOf H) h₁ =
      QuotientGroup.mk (s := G₀.subgroupOf H) h₂ →
      ∫ h₀ : G₀.subgroupOf H, F (h₁ * (h₀ : H)) ∂μH₀ =
        ∫ h₀ : G₀.subgroupOf H, F (h₂ * (h₀ : H)) ∂μH₀ := by
    intro h₁ h₂ hq
    rw [hinner h₁, hinner h₂]
    rw [QuotientGroup.eq] at hq
    exact congrArg ε (quotient_mk_inv_mul_eq_of_rel hq x)
  rw [hweil F hF_cont hF_supp hinv]
  have hlift_eq : (fun q : H ⧸ G₀.subgroupOf H ↦
      Quotient.lift (fun h' : H ↦ ∫ h₀ : G₀.subgroupOf H, F (h' * (h₀ : H)) ∂μH₀)
        (fun h₁ h₂ hrel ↦ hinv h₁ h₂ (Quotient.sound hrel)) q) =
      fun q : H ⧸ G₀.subgroupOf H ↦
        Quotient.lift (fun h' : H ↦ ε (QuotientGroup.mk ((h' : G)⁻¹ * x)))
          (fun h₁ h₂ hrel ↦ by
            have := hinv h₁ h₂ (Quotient.sound hrel)
            rwa [hinner h₁, hinner h₂] at this) q := by
    ext q
    induction q using Quotient.inductionOn' with
    | h h' => exact hinner h'
  rw [hlift_eq]
  exact hε_int x

/-- Restriction of an $H$-indentation to an open subgroup `Gk : OpenSubgroup G`: if `u₀` is
an $H$-indentation on `G` vanishing outside `Gk`, then `x : Gk ↦ u₀ x` is an
`(H.subgroupOf Gk.toSubgroup)`-indentation on `Gk` with respect to the pulled-back measure
`μH.comap ι` induced by the open embedding `ι : H.subgroupOf Gk.toSubgroup → H`. -/
theorem IsSubgroupIndentation.restrict_openSubgroup [IsTopologicalGroup G]
    [MeasurableSpace G] [OpensMeasurableSpace G]
    {H : Subgroup G} {μH : Measure H} {u₀ : G → ℝ} (hu₀ : IsSubgroupIndentation H μH u₀)
    (Gk : OpenSubgroup G) (hsupp_sub : ∀ x : G, x ∉ (Gk : Set G) → u₀ x = 0) :
    let Hk : Subgroup Gk := H.subgroupOf Gk.toSubgroup
    let ι : Hk → H := fun h ↦ ⟨(h.1 : G), h.2⟩
    IsSubgroupIndentation Hk (μH.comap ι) (fun x : Gk ↦ u₀ x) := by
  intro Hk ι
  have hι_inj : Function.Injective ι := fun a b hab ↦ by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (Subtype.val : H → G) hab
  have hι_range : Set.range ι = (Subtype.val : H → G) ⁻¹' (Gk : Set G) := by
    ext ⟨h, hh⟩
    constructor
    · rintro ⟨⟨⟨x, hxGk⟩, hxH⟩, hEq⟩
      have hx : x = h := congrArg (Subtype.val : H → G) hEq
      simpa [hx] using hxGk
    · intro hGk
      exact ⟨⟨⟨h, hGk⟩, hh⟩, rfl⟩
  have hι_meas : Measurable ι :=
    (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  have hι_emb : MeasurableEmbedding ι := by
    refine ⟨hι_inj, hι_meas, fun s hs ↦ ?_⟩
    rw [MeasurableSpace.measurableSet_comap] at hs
    obtain ⟨t, ht, rfl⟩ := hs
    rw [MeasurableSpace.measurableSet_comap] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    have heq : ι '' ((Subtype.val : Hk → Gk) ⁻¹' ((Subtype.val : Gk → G) ⁻¹' u)) =
        (Subtype.val : H → G) ⁻¹' (u ∩ (Gk : Set G)) := by
      ext ⟨h, hh⟩
      constructor
      · rintro ⟨⟨⟨x, hxGk⟩, hxH⟩, hxu, hEq⟩
        have hx : x = h := congrArg (Subtype.val : H → G) hEq
        subst hx
        exact ⟨hxu, hxGk⟩
      · rintro ⟨hu', hGk⟩
        exact ⟨⟨⟨h, hGk⟩, hh⟩, hu', rfl⟩
    rw [heq]
    exact (hu.inter Gk.isOpen.measurableSet).preimage measurable_subtype_coe
  refine ⟨hu₀.continuous.comp continuous_subtype_val, fun x ↦ hu₀.nonneg x, ?_, ?_⟩
  · intro K hK
    let KG : Set G := (Subtype.val : Gk → G) '' K
    have hKG_comp : IsCompact KG := hK.image continuous_subtype_val
    have hbig : IsCompact (tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
        ((QuotientGroup.mk : G → G ⧸ H) '' KG))) :=
      hu₀.2.2.1 KG hKG_comp
    have hbig_Gk : IsCompact ((tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
        ((QuotientGroup.mk : G → G ⧸ H) '' KG))) ∩ (Gk : Set G)) :=
      hbig.inter_right Gk.isClosed
    have hpre_eq : (Subtype.val : Gk → G) ⁻¹' (tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
        ((QuotientGroup.mk : G → G ⧸ H) '' KG))) =
        (Subtype.val : Gk → G) ⁻¹' ((tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
          ((QuotientGroup.mk : G → G ⧸ H) '' KG))) ∩ (Gk : Set G)) := by
      ext x
      simp
    have hpre_comp : IsCompact ((Subtype.val : Gk → G) ⁻¹'
        (tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
          ((QuotientGroup.mk : G → G ⧸ H) '' KG)))) := by
      rw [hpre_eq]
      exact Topology.IsInducing.subtypeVal.isCompact_preimage' hbig_Gk
        (by simp [Subtype.range_coe_subtype])
    have heq_set : tsupport (fun x : Gk ↦ u₀ x) ∩ ((QuotientGroup.mk : Gk → Gk ⧸ Hk) ⁻¹'
        ((QuotientGroup.mk : Gk → Gk ⧸ Hk) '' K)) =
        (Subtype.val : Gk → G) ⁻¹' (tsupport u₀ ∩ ((QuotientGroup.mk : G → G ⧸ H) ⁻¹'
          ((QuotientGroup.mk : G → G ⧸ H) '' KG))) := by
      ext x
      constructor
      · intro hx
        refine ⟨?_, ?_⟩
        · exact tsupport_comp_subset_preimage u₀ continuous_subtype_val hx.1
        · obtain ⟨y, hyK, hyx⟩ := hx.2
          refine ⟨(y : G), ⟨y, hyK, rfl⟩, ?_⟩
          rw [QuotientGroup.eq] at hyx ⊢
          exact hyx
      · intro hx
        refine ⟨?_, ?_⟩
        · by_contra hxnot
          rw [notMem_tsupport_iff_eventuallyEq] at hxnot
          have hopen_eq : u₀ =ᶠ[𝓝 (x : G)] 0 := by
            have hnhds : ((Subtype.val : Gk → G) '' {y : Gk | u₀ y = 0}) ∈ 𝓝 (x : G) :=
              Gk.isOpen.isOpenMap_subtype_val.image_mem_nhds hxnot
            filter_upwards [hnhds] with z hz
            obtain ⟨y, hy, rfl⟩ := hz
            exact hy
          exact (notMem_tsupport_iff_eventuallyEq.mpr hopen_eq) hx.1
        · obtain ⟨z, ⟨y, hyK, rfl⟩, hyx⟩ := hx.2
          refine ⟨y, hyK, ?_⟩
          rw [QuotientGroup.eq] at hyx ⊢
          exact hyx
    rw [heq_set]
    exact hpre_comp
  · intro x
    have hmap : Measure.map ι (μH.comap ι) = μH.restrict (Set.range ι) := by
      ext s hs
      rw [Measure.map_apply hι_meas hs,
        Measure.comap_apply ι hι_inj hι_emb.measurableSet_image' _ (hι_meas hs),
        Measure.restrict_apply hs, Set.image_preimage_eq_inter_range]
    have hcomp : ∫ h : Hk, u₀ (((h : Gk) : G)⁻¹ * (x : G)) ∂(μH.comap ι) =
        ∫ h : H in Set.range ι, u₀ ((h : G)⁻¹ * (x : G)) ∂μH := by
      have := hι_emb.integral_map (μ := μH.comap ι) (g := fun h : H ↦ u₀ ((h : G)⁻¹ * (x : G)))
      rw [hmap] at this
      exact this.symm
    change ∫ h : Hk, u₀ (((h : Gk) : G)⁻¹ * (x : G)) ∂(μH.comap ι) = 1
    rw [hcomp]
    have hzero : ∀ h : H, h ∉ Set.range ι → u₀ ((h : G)⁻¹ * (x : G)) = 0 := by
      intro h hh
      apply hsupp_sub
      intro hmem
      apply hh
      rw [hι_range, mem_preimage]
      have hxGk : (x : G) ∈ Gk := x.2
      have hinv : ((h : G)⁻¹ * (x : G))⁻¹ ∈ Gk := Gk.inv_mem hmem
      have hmul : (x : G) * ((h : G)⁻¹ * (x : G))⁻¹ ∈ Gk := Gk.mul_mem hxGk hinv
      have heq : (x : G) * ((h : G)⁻¹ * (x : G))⁻¹ = (h : G) := by group
      rwa [heq] at hmul
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    exact hu₀.integral_inv_mul_eq_one (x : G)

end Factorization

/-! ### Concrete non-vacuity witness on `Multiplicative ℝ` -/

section Witness

/-- The trivial subgroup `⊥` of `Multiplicative ℝ` with Dirac measure `Measure.dirac 1` admits
the constant function `fun _ ↦ 1` as a `⊥`-indentation. -/
theorem isSubgroupIndentation_bot_multiplicative_real :
    IsSubgroupIndentation (⊥ : Subgroup (Multiplicative ℝ))
      (Measure.dirac (1 : (⊥ : Subgroup (Multiplicative ℝ))))
      (fun _ : Multiplicative ℝ ↦ (1 : ℝ)) := by
  refine ⟨continuous_const, fun _ ↦ zero_le_one, ?_, ?_⟩
  · intro K hK
    let π : Multiplicative ℝ → Multiplicative ℝ ⧸ (⊥ : Subgroup (Multiplicative ℝ)) :=
      QuotientGroup.mk
    have hpre : π ⁻¹' (π '' K) = K := by
      ext x
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨y, hy, hxy⟩
        have heq : y = x := by
          rw [QuotientGroup.eq] at hxy
          have : y⁻¹ * x = 1 := Subgroup.mem_bot.mp hxy
          exact inv_mul_eq_one.mp this
        rwa [← heq]
      · intro hx
        exact ⟨x, hx, rfl⟩
    change IsCompact (tsupport (fun _ : Multiplicative ℝ ↦ (1 : ℝ)) ∩ (π ⁻¹' (π '' K)))
    rw [hpre]
    exact hK.inter_left (isClosed_tsupport _)
  · intro x
    simp

/-- Explicit evaluation of `diagIndentationWeight` for the constant indentation on
`(Multiplicative ℝ, ⊥, Measure.dirac 1)`. -/
theorem diagIndentationWeight_bot_multiplicative_real (x y : Multiplicative ℝ) :
    diagIndentationWeight (⊥ : Subgroup (Multiplicative ℝ))
      (Measure.dirac (1 : (⊥ : Subgroup (Multiplicative ℝ))))
      (fun _ : Multiplicative ℝ ↦ (1 : ℝ)) x y = 1 := by
  simp

end Witness

end MeasureTheory
