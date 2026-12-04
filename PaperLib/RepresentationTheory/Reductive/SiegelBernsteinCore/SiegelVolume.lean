module

public import PaperLib.GroupTheory.ArithmeticLattice.Arithmetic
public import PaperLib.GroupTheory.ArithmeticLattice.Lattice
public import PaperLib.RepresentationTheory.Reductive.SiegelBernsteinCore.SiegelReduction

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Cone Haar Measure on `SL_n(ℝ)`, Siegel Finite Volume, and Unconditional Lattice Criteria

This module establishes unconditionally under standard Lean axioms:

1. **Abstract Siegel-set finite-covolume and quotient-embedding criteria**: inversion-invariance
   of bi-invariant regular Haar measures, finite-covolume lattice criteria from finite-measure
   covering sets (`Γ · S = G` and unimodular `S · Γ = G`), and a Baire-category closed-embedding
   criterion for `H ⧸ (Γ.subgroupOf H) ↪ G ⧸ Γ`.
2. **Cone Haar measure on `SL (Fin n) ℝ` and Siegel finite volume**: construction of the
   bi-invariant cone Haar measure `coneHaarMeasure n` on `SL (Fin n) ℝ`, unimodularity of
   `SL (Fin n) ℝ` for every left Haar measure, and finiteness of Haar measure of Siegel sets
   `siegelSet n t u` via column-by-column Fubini, orthogonal invariance, and dyadic Abel summation.
3. **Unconditional Borel–Harish-Chandra for `SL_n` and Mahler–Godement cocompactness**:
   unconditional proofs that `SL (Fin n) ℤ` and all arithmetic subgroups of `SL (Fin n) ℝ` are
   lattices for every Haar measure `μ`, the exact `↔` Mahler–Godement cocompactness
   characterization for closed subgroups of `SL (Fin n) ℝ`, and concrete witnesses for `n = 2, 3`.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter Topology
open PaperLib
open scoped Matrix NNReal ENNReal Pointwise

/-! ## Section 1: Abstract Siegel-Set Finite-Covolume and Quotient-Embedding Criteria -/

namespace PaperLib.MeasureTheory.Measure

/-- Every regular bi-invariant Haar measure on a locally compact Hausdorff Borel group is
inversion-invariant (`μ.inv = μ`). -/
theorem isInvInvariant_of_isHaarMeasure_of_isMulRightInvariant {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.Regular] [μ.IsMulRightInvariant] : μ.IsInvInvariant := by
  have hinv_left : μ.inv.IsMulLeftInvariant := ⟨fun g ↦ by
    have hcomp : (fun x : G ↦ g * x) ∘ Inv.inv = Inv.inv ∘ (fun x : G ↦ x * g⁻¹) := by
      ext x; simp [mul_inv_rev]
    rw [Measure.inv, Measure.map_map (measurable_const_mul g) measurable_inv, hcomp,
      ← Measure.map_map measurable_inv (measurable_mul_const g⁻¹),
      IsMulRightInvariant.map_mul_right_eq_self]⟩
  have : μ.inv.Regular := Measure.Regular.map (Homeomorph.inv G)
  have : IsFiniteMeasureOnCompacts μ.inv := ⟨fun K hK ↦ by
    rw [Measure.inv,
      Measure.map_apply measurable_inv hK.measurableSet]; exact hK.inv.measure_lt_top⟩
  have hsmul : μ.inv = haarScalarFactor μ.inv μ • μ := isMulLeftInvariant_eq_smul_of_regular μ.inv μ
  obtain ⟨K₀, hK₀_comp, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let K : Set G := K₀ ∪ K₀⁻¹
  have hK_comp : IsCompact K := hK₀_comp.union hK₀_comp.inv
  have hK_pos : 0 < μ K :=
    (isOpen_interior.measure_pos μ ⟨1, mem_interior_iff_mem_nhds.mpr hK₀_nhds⟩).trans_le
      (measure_mono (interior_subset.trans Set.subset_union_left))
  have hinv_K : μ.inv K = μ K := by
    rw [Measure.inv, Measure.map_apply measurable_inv hK_comp.measurableSet]
    exact congr_arg μ (by ext x; simp [K, or_comm])
  have hmul : (haarScalarFactor μ.inv μ : ℝ≥0∞) * μ K = 1 * μ K := by
    have h := congrArg (fun ν : Measure G ↦ ν K) hsmul
    rw [hinv_K, smul_apply, ENNReal.smul_def, smul_eq_mul] at h; rw [one_mul, ← h]
  have hc : haarScalarFactor μ.inv μ = 1 :=
    ENNReal.coe_eq_one.mp ((ENNReal.mul_left_inj hK_pos.ne' hK_comp.measure_lt_top.ne).mp hmul)
  exact ⟨by rw [hsmul, hc, one_smul]⟩

end PaperLib.MeasureTheory.Measure

namespace PaperLib.Subgroup

open _root_.Subgroup

section AbstractSiegel

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **Left-cover finite-covolume criterion.** In a second-countable Borel topological group `G`,
if `Γ ≤ G` is discrete, `μ` is left-invariant, `(Γ : Set G) * S = Set.univ`, and `μ S < ⊤`,
then `Γ` is a lattice with respect to `μ`. -/
theorem isLattice_of_coe_mul_eq_univ_measure_lt_top (Γ : Subgroup G) [DiscreteTopology Γ]
    (μ : Measure G) [μ.IsMulLeftInvariant] {S : Set G}
    (hS : (Γ : Set G) * S = Set.univ) (hμS : μ S < ⊤) : Γ.IsLattice μ := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  exact ⟨inferInstance, inferInstance, (Γ.covolume_le_of_coe_mul_eq_univ μ hS).trans_lt hμS⟩

variable [LocallyCompactSpace G] [T2Space G]

/-- **Right-cover covolume bound (unimodular groups).** For a discrete subgroup `Γ ≤ G` and a
bi-invariant Haar measure `μ`, if `S * (Γ : Set G) = Set.univ`, then `covolume Γ G μ ≤ μ S`. -/
theorem covolume_le_of_mul_coe_eq_univ (Γ : Subgroup G) [DiscreteTopology Γ]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {S : Set G}
    (hS : S * (Γ : Set G) = Set.univ) : covolume Γ G μ ≤ μ S := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  have : μ.IsInvInvariant :=
    PaperLib.MeasureTheory.Measure.isInvInvariant_of_isHaarMeasure_of_isMulRightInvariant μ
  have hSinv : (Γ : Set G) * S⁻¹ = Set.univ :=
    (Γ.coe_mul_eq_univ_iff_inv_mul_eq_univ S⁻¹).mpr (by simpa only [inv_inv] using hS)
  calc covolume Γ G μ ≤ μ S⁻¹ := Γ.covolume_le_of_coe_mul_eq_univ μ hSinv
    _ = μ S := Measure.measure_inv μ S

/-- **Abstract Siegel-set finite-covolume criterion.** In a locally compact second-countable
Hausdorff Borel group `G`, if `Γ ≤ G` is discrete, `μ` is a bi-invariant Haar measure,
`S * (Γ : Set G) = Set.univ`, and `μ S < ⊤`, then `Γ` is a lattice with respect to `μ`. -/
theorem isLattice_of_mul_coe_eq_univ_measure_lt_top (Γ : Subgroup G) [DiscreteTopology Γ]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {S : Set G}
    (hS : S * (Γ : Set G) = Set.univ) (hμS : μ S < ⊤) : Γ.IsLattice μ := by
  have : Countable Γ := Γ.countable_of_discreteTopology
  exact ⟨inferInstance, inferInstance, (covolume_le_of_mul_coe_eq_univ Γ μ hS).trans_lt hμS⟩

end AbstractSiegel

section QuotientClosedEmbedding

/-- Canonical map `H ⧸ Γ.subgroupOf H → G ⧸ Γ` induced by the inclusion `H ↪ G`. -/
def quotientSubgroupOfMap {G : Type*} [Group G] (H Γ : Subgroup G) :
    H ⧸ Γ.subgroupOf H → G ⧸ Γ :=
  fun q ↦ Quotient.liftOn' q (fun h : H ↦ (QuotientGroup.mk (h : G) : G ⧸ Γ)) fun h₁ h₂ hrel ↦
    QuotientGroup.eq.mpr (by
      have h := Subgroup.mem_subgroupOf.mp ((QuotientGroup.leftRel_apply).mp hrel); simpa using h)

/-- Evaluating `quotientSubgroupOfMap` on a coset `QuotientGroup.mk h`. -/
@[simp]
theorem quotientSubgroupOfMap_mk {G : Type*} [Group G] (H Γ : Subgroup G) (h : H) :
    quotientSubgroupOfMap H Γ (QuotientGroup.mk h) = QuotientGroup.mk (h : G) := by rfl

/-- `quotientSubgroupOfMap H Γ` is injective. -/
theorem quotientSubgroupOfMap_injective {G : Type*} [Group G] (H Γ : Subgroup G) :
    Function.Injective (quotientSubgroupOfMap H Γ) := by
  intro q₁ q₂ hq
  obtain ⟨h₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨h₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  rw [quotientSubgroupOfMap_mk, quotientSubgroupOfMap_mk, QuotientGroup.eq] at hq
  exact QuotientGroup.eq.mpr (by simpa [Subgroup.mem_subgroupOf] using hq)

/-- The range of `quotientSubgroupOfMap H Γ` is the image of `H` in `G ⧸ Γ`. -/
theorem range_quotientSubgroupOfMap {G : Type*} [Group G] (H Γ : Subgroup G) :
    Set.range (quotientSubgroupOfMap H Γ) = (QuotientGroup.mk : G → G ⧸ Γ) '' (H : Set G) := by
  ext q; simp only [Set.mem_range, Set.mem_image, SetLike.mem_coe]
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨g, hg, hq⟩ ↦ ⟨QuotientGroup.mk ⟨g, hg⟩, hq⟩⟩
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x; exact ⟨h, h.2, hx⟩

/-- `quotientSubgroupOfMap H Γ` is continuous. -/
theorem continuous_quotientSubgroupOfMap {G : Type*} [Group G] [TopologicalSpace G]
    (H Γ : Subgroup G) : Continuous (quotientSubgroupOfMap H Γ) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (QuotientGroup.continuous_mk.comp continuous_subtype_val)

private theorem isClosed_mul_of_isCompact_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {K B : Set G} (hK : IsCompact K) (hB : IsClosed B) :
    IsClosed (K * B) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]; intro x hx
  have hsub : ∀ k : K, ∃ V W : Set G, IsOpen V ∧ IsOpen W ∧ (k : G) ∈ V ∧ x ∈ W ∧
      ∀ a ∈ V, ∀ b ∈ W, a⁻¹ * b ∉ B := fun k ↦ by
    have hkx : (k : G)⁻¹ * x ∈ Bᶜ := fun hmem ↦
      hx ⟨k, k.2, (k : G)⁻¹ * x, hmem, mul_inv_cancel_left (k : G) x⟩
    obtain ⟨V, W, hV, hW, hkV, hxW, hVW⟩ := isOpen_prod_iff.mp
      (hB.isOpen_compl.preimage (continuous_fst.inv.mul continuous_snd)) (k : G) x hkx
    exact ⟨V, W, hV, hW, hkV, hxW, fun a ha b hb ↦ hVW (⟨ha, hb⟩ : (a, b) ∈ V ×ˢ W)⟩
  choose V W hV hW hkV hxW hdisj using hsub
  obtain ⟨s, hs⟩ :=
    hK.elim_finite_subcover V hV fun k hk ↦ Set.mem_iUnion.mpr ⟨⟨k, hk⟩, hkV ⟨k, hk⟩⟩
  refine ⟨⋂ k ∈ s, W k, fun y hyU hyKB ↦ ?_, isOpen_biInter_finset fun k _ ↦ hW k,
    Set.mem_iInter₂.mpr fun k _ ↦ hxW k⟩
  obtain ⟨k, hkK, b, hbB, rfl⟩ := Set.mem_mul.mp hyKB
  obtain ⟨k₀, hk₀s, hkV₀⟩ := Set.mem_iUnion₂.mp (hs hkK)
  exact hdisj k₀ k hkV₀ (k * b) (Set.mem_iInter₂.mp hyU k₀ hk₀s) (by simpa [mul_assoc] using hbB)

private theorem exists_open_inter_mul_subset_of_isClosed_mul {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] (H Γ : Subgroup G) (hH : IsClosed (H : Set G))
    [DiscreteTopology Γ] (hHΓ : IsClosed ((H : Set G) * (Γ : Set G)))
    {U : Set H} (hU : IsOpen U) (h1U : (1 : H) ∈ U) :
    ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧ W ∩ ((H : Set G) * (Γ : Set G)) ⊆ Subtype.val '' U := by
  have : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : LocallyCompactSpace ↥((H : Set G) * (Γ : Set G)) :=
    hHΓ.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : Countable Γ := Γ.countable_of_discreteTopology
  obtain ⟨U₁, U₂, hU₁, hU₂, h1U₁, h1U₂, hU₁₂⟩ :=
    isOpen_prod_iff.mp (hU.preimage (continuous_mul : Continuous fun p : H × H ↦ p.1 * p.2))
      1 1 (by simpa using h1U)
  obtain ⟨V₁, hV₁_nhds, hV₁_sub, hV₁_comp⟩ :=
    local_compact_nhds ((hU₁.inter hU₂).mem_nhds ⟨h1U₁, h1U₂⟩)
  let V : Set H := V₁ ∩ V₁⁻¹
  have hV_comp : IsCompact V := hV₁_comp.inter_right hV₁_comp.inv.isClosed
  have hV_nhds : V ∈ 𝓝 (1 : H) := Filter.inter_mem hV₁_nhds
    ((continuous_inv.continuousAt (x := (1 : H))).preimage_mem_nhds (by simpa using hV₁_nhds))
  have hVV : V * V ⊆ U := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hU₁₂ (⟨(hV₁_sub ha.1).1, (hV₁_sub hb.1).2⟩ : (a, b) ∈ U₁ ×ˢ U₂)
  obtain ⟨s, hs_count, hs_cov⟩ := isLindelof_univ.elim_countable_subcover
    (fun h : H ↦ h • interior V) (fun h ↦ (Homeomorph.smul h).isOpenMap _ isOpen_interior)
    fun h _ ↦ Set.mem_iUnion.mpr ⟨h, 1, mem_interior_iff_mem_nhds.mpr hV_nhds, mul_one h⟩
  have : Countable s := hs_count.to_subtype
  let X := ↥((H : Set G) * (Γ : Set G))
  have : Nonempty X := ⟨⟨1, ⟨1, H.one_mem, 1, Γ.one_mem, mul_one 1⟩⟩⟩
  let f : s × Γ → Set X := fun p ↦
    (Subtype.val : X → G) ⁻¹' (((p.1.1 : G) • (Subtype.val '' V)) * {(p.2 : G)})
  have hf_closed : ∀ p : s × Γ, IsClosed (f p) := fun p ↦
    (((hV_comp.image continuous_subtype_val).image
      (continuous_const_smul (p.1.1 : G))).mul isCompact_singleton).isClosed.preimage
      continuous_subtype_val
  have hf_cov : (⋃ p : s × Γ, f p) = Set.univ := by
    ext ⟨x, hx⟩; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, f, Set.mem_preimage]
    obtain ⟨h, hhH, γ, hγΓ, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨h₀, hh₀s, v, hv, hv_eq⟩ := Set.mem_iUnion₂.mp (hs_cov (Set.mem_univ ⟨h, hhH⟩))
    refine ⟨(⟨h₀, hh₀s⟩, ⟨γ, hγΓ⟩), (h₀ : G) * (v : G),
      ⟨(v : G), ⟨v, interior_subset hv, rfl⟩, rfl⟩, γ, rfl, ?_⟩
    simpa [smul_eq_mul] using congr_arg (· * γ) (congr_arg Subtype.val hv_eq)
  obtain ⟨p₀, x₀, hx₀_int⟩ := nonempty_interior_of_iUnion_of_closed hf_closed hf_cov
  rw [mem_interior_iff_mem_nhds, nhds_induced] at hx₀_int
  obtain ⟨W₀, hW₀_nhds, hW₀_sub⟩ := hx₀_int
  obtain ⟨W₁, hW₁_sub, hW₁_open, hx₀W₁⟩ := mem_nhds_iff.mp hW₀_nhds
  obtain ⟨_, ⟨_, ⟨v₀, hv₀V, rfl⟩, rfl⟩, _, rfl, hx₀_eq⟩ :=
    Set.mem_mul.mp (hW₀_sub (hW₁_sub hx₀W₁))
  let a₀ : H := p₀.1.1 * v₀
  refine ⟨(fun y : G ↦ (a₀ : G) * y * (p₀.2 : G)) ⁻¹' W₁,
    hW₁_open.preimage ((continuous_const.mul continuous_id).mul continuous_const),
    by change (a₀ : G) * 1 * (p₀.2 : G) ∈ W₁
       rwa [show (a₀ : G) * 1 * (p₀.2 : G) = (x₀ : G) by simpa [a₀, smul_eq_mul] using hx₀_eq],
    fun y ⟨hyW, hyHΓ⟩ ↦ ?_⟩
  have hprod_mem : (a₀ : G) * y * (p₀.2 : G) ∈ (H : Set G) * (Γ : Set G) := by
    obtain ⟨h, hh, γ, hγ, rfl⟩ := Set.mem_mul.mp hyHΓ
    exact ⟨(a₀ : G) * h, H.mul_mem a₀.2 hh, γ * (p₀.2 : G), Γ.mul_mem hγ p₀.2.2, by group⟩
  obtain ⟨_, ⟨_, ⟨v, hvV, rfl⟩, rfl⟩, _, rfl, heq⟩ :=
    Set.mem_mul.mp (show (⟨(a₀ : G) * y * (p₀.2 : G), hprod_mem⟩ : X) ∈ f p₀ from
      hW₀_sub (hW₁_sub hyW))
  have h2 : (v₀ : G) * y = (v : G) := mul_left_cancel (a := (p₀.1.1 : G)) (by
    rw [← mul_assoc]; exact mul_right_cancel (by simpa [a₀, smul_eq_mul, mul_assoc] using heq.symm))
  have hy_eq : y = (v₀⁻¹ * v : H) := by
    calc y = (v₀ : G)⁻¹ * ((v₀ : G) * y) := by group
      _ = (v₀ : G)⁻¹ * (v : G) := by rw [h2]
      _ = ((v₀⁻¹ * v : H) : G) := by simp
  exact ⟨v₀⁻¹ * v, hVV ⟨v₀⁻¹, ⟨hv₀V.2, by simpa using hv₀V.1⟩, v, hvV, rfl⟩, hy_eq.symm⟩

/-- **Baire closed-embedding criterion for coset spaces.** Let `G` be a locally compact,
second-countable Hausdorff topological group, `H ≤ G` closed, `Γ ≤ G` discrete, and
`H · Γ` closed in `G`. Then `H ⧸ Γ.subgroupOf H → G ⧸ Γ` is a closed topological embedding. -/
theorem isClosedEmbedding_quotientSubgroupOfMap {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    (H Γ : Subgroup G) (hH : IsClosed (H : Set G)) [DiscreteTopology Γ]
    (hHΓ : IsClosed ((H : Set G) * (Γ : Set G))) :
    Topology.IsClosedEmbedding (quotientSubgroupOfMap H Γ) := by
  have hopen_mul : ∀ O : Set H, IsOpen O →
      ∃ W : Set G, IsOpen W ∧ W ∩ ((H : Set G) * (Γ : Set G)) = (Subtype.val '' O) * (Γ : Set G) :=
    fun O hO ↦ by
      have hex : ∀ x ∈ (Subtype.val '' O) * (Γ : Set G),
          ∃ W : Set G, IsOpen W ∧ x ∈ W ∧
            W ∩ ((H : Set G) * (Γ : Set G)) ⊆ (Subtype.val '' O) * (Γ : Set G) := fun x hx ↦ by
        obtain ⟨_, ⟨h, hhO, rfl⟩, γ, hγΓ, rfl⟩ := Set.mem_mul.mp hx
        obtain ⟨W₁, hW₁_open, h1W₁, hW₁_sub⟩ := exists_open_inter_mul_subset_of_isClosed_mul H Γ
          hH hHΓ (hO.preimage (continuous_const.mul continuous_id)) (by simpa using hhO)
        refine ⟨(fun y : G ↦ (h : G)⁻¹ * y * γ⁻¹) ⁻¹' W₁,
          hW₁_open.preimage ((continuous_const.mul continuous_id).mul continuous_const),
          by simpa [mul_assoc] using h1W₁, fun y ⟨hyW, hyHΓ⟩ ↦ ?_⟩
        have hy'_mem : (h : G)⁻¹ * y * γ⁻¹ ∈ (H : Set G) * (Γ : Set G) := by
          obtain ⟨h', hh', γ', hγ', rfl⟩ := Set.mem_mul.mp hyHΓ
          exact ⟨(h : G)⁻¹ * h', H.mul_mem (H.inv_mem h.2) hh', γ' * γ⁻¹,
            Γ.mul_mem hγ' (Γ.inv_mem hγΓ), by group⟩
        obtain ⟨u, huU, hu_eq⟩ := hW₁_sub ⟨hyW, hy'_mem⟩
        exact ⟨(h * u : H), ⟨h * u, huU, rfl⟩, γ, hγΓ, by
          calc ((h * u : H) : G) * γ = (h : G) * (u : G) * γ := by simp
            _ = (h : G) * ((h : G)⁻¹ * y * γ⁻¹) * γ := by rw [hu_eq]
            _ = y := by group⟩
      choose W hW_open hxW hW_sub using hex
      refine ⟨⋃ x, ⋃ hx : x ∈ (Subtype.val '' O) * (Γ : Set G), W x hx,
        isOpen_iUnion fun x ↦ isOpen_iUnion fun hx ↦ hW_open x hx, Set.Subset.antisymm ?_ ?_⟩
      · rintro y ⟨hyU, hyHΓ⟩; obtain ⟨x, hx, hyW⟩ := Set.mem_iUnion₂.mp hyU
        exact hW_sub x hx ⟨hyW, hyHΓ⟩
      · intro y hy; obtain ⟨_, ⟨h, _, rfl⟩, γ, hγ, rfl⟩ := Set.mem_mul.mp hy
        exact ⟨Set.mem_iUnion₂.mpr ⟨_, hy, hxW _ hy⟩, (h : G), h.2, γ, hγ, rfl⟩
  have hrange_closed : IsClosed (Set.range (quotientSubgroupOfMap H Γ)) := by
    rw [← (QuotientGroup.isQuotientMap_mk Γ).isClosed_preimage]
    have hpre : (QuotientGroup.mk : G → G ⧸ Γ) ⁻¹' Set.range (quotientSubgroupOfMap H Γ) =
        (H : Set G) * (Γ : Set G) := by
      rw [range_quotientSubgroupOfMap]; ext g
      simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe, Set.mem_mul]
      exact ⟨fun ⟨h, hhH, hgh⟩ ↦ ⟨h, hhH, h⁻¹ * g, QuotientGroup.eq.mp hgh,
        mul_inv_cancel_left h g⟩,
        fun ⟨h, hhH, γ, hγΓ, hhg⟩ ↦
          ⟨h, hhH, QuotientGroup.eq.mpr (by rw [← hhg]; simpa [mul_assoc] using hγΓ)⟩⟩
    rwa [hpre]
  have hinducing : Topology.IsInducing (quotientSubgroupOfMap H Γ) := by
    refine ⟨TopologicalSpace.ext_iff.mpr fun S ↦ ⟨fun hS ↦ ?_, fun ⟨V, hV, hEq⟩ ↦
      hEq ▸ hV.preimage (continuous_quotientSubgroupOfMap H Γ)⟩⟩
    obtain ⟨W, hW_open, hW_eq⟩ := hopen_mul _ (hS.preimage QuotientGroup.continuous_mk)
    refine ⟨(QuotientGroup.mk : G → G ⧸ Γ) '' W,
      QuotientGroup.isOpenQuotientMap_mk.isOpenMap W hW_open, ?_⟩
    ext q; obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    simp only [Set.mem_preimage, quotientSubgroupOfMap_mk, Set.mem_image]
    refine ⟨fun ⟨w, hwW, hw_eq⟩ ↦ ?_, fun hS_mem ↦ ?_⟩
    · have hwOΓ : w ∈ (Subtype.val '' ((QuotientGroup.mk : H → H ⧸ Γ.subgroupOf H) ⁻¹' S)) *
          (Γ : Set G) := hW_eq ▸ ⟨hwW, (h : G), h.2, (h : G)⁻¹ * w,
        by simpa using QuotientGroup.eq.mp hw_eq.symm, mul_inv_cancel_left (h : G) w⟩
      obtain ⟨_, ⟨h', hh'O, rfl⟩, γ, hγΓ, rfl⟩ := Set.mem_mul.mp hwOΓ
      have hh' : QuotientGroup.mk h = QuotientGroup.mk h' :=
        quotientSubgroupOfMap_injective H Γ (by
          rw [quotientSubgroupOfMap_mk, quotientSubgroupOfMap_mk, ← hw_eq]
          exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using Γ.inv_mem hγΓ))
      exact hh' ▸ hh'O
    · have hh_mem : (h : G) ∈ W ∩ ((H : Set G) * (Γ : Set G)) :=
        hW_eq.symm ▸ ⟨(h : G), ⟨h, hS_mem, rfl⟩, 1, Γ.one_mem, mul_one _⟩
      exact ⟨(h : G), hh_mem.1, rfl⟩
  exact { toIsEmbedding := ⟨hinducing, quotientSubgroupOfMap_injective H Γ⟩
          isClosed_range := hrange_closed }

end QuotientClosedEmbedding

end PaperLib.Subgroup

/-! ## Section 2: Cone Haar Measure on `SL (Fin n) ℝ` and Finite Volume of Siegel Sets -/

namespace PaperLib.Matrix.SpecialLinearGroup

open _root_.Matrix _root_.Matrix.SpecialLinearGroup

private theorem locallyCompactSpace_mat (n : ℕ) :
    LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))

private theorem locallyCompactSpace_sl (n : ℕ) :
    LocallyCompactSpace (SpecialLinearGroup (Fin n) ℝ) := by
  have := locallyCompactSpace_mat n
  exact (isClosed_eq continuous_id.matrix_det continuous_const).isClosedEmbedding_subtypeVal
    |>.locallyCompactSpace

private theorem secondCountableTopology_sl (n : ℕ) :
    SecondCountableTopology (SpecialLinearGroup (Fin n) ℝ) :=
  (Topology.IsInducing.mk rfl :
    Topology.IsInducing (fun g : SpecialLinearGroup (Fin n) ℝ ↦
      (g.1 : Fin n → Fin n → ℝ))).secondCountableTopology

private abbrev matVol (n : ℕ) : Measure (Matrix (Fin n) (Fin n) ℝ) :=
  (volume : Measure (Fin n → Fin n → ℝ))

private theorem isAddHaarMeasure_matVol (n : ℕ) : (matVol n).IsAddHaarMeasure := by
  have : ∀ _ : Fin n, (volume : Measure (Fin n → ℝ)).IsAddHaarMeasure :=
    fun _ ↦ MeasureTheory.isAddHaarMeasure_volume_pi (Fin n)
  exact inferInstanceAs
    ((Measure.pi fun _ : Fin n ↦ (volume : Measure (Fin n → ℝ))).IsAddHaarMeasure)

/-- The scalar cone map `(r, g) ↦ r • g` from `ℝ × SL (Fin n) ℝ` to `Matrix (Fin n) (Fin n) ℝ`. -/
def coneMap (n : ℕ) (p : ℝ × SpecialLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  p.1 • (p.2 : Matrix (Fin n) (Fin n) ℝ)

/-- Evaluation formula for `coneMap`. -/
@[simp]
theorem coneMap_apply (n : ℕ) (r : ℝ) (g : SpecialLinearGroup (Fin n) ℝ) :
    coneMap n (r, g) = r • (g : Matrix (Fin n) (Fin n) ℝ) := by rfl

private def posDetCone (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {X | 0 < X.det ∧ X.det ≤ 1}

private theorem measurableSet_posDetCone (n : ℕ) : MeasurableSet (posDetCone n) :=
  (isOpen_lt continuous_const continuous_id.matrix_det).measurableSet.inter
    (isClosed_le continuous_id.matrix_det continuous_const).measurableSet

private def normalizeDet (n : ℕ) (X : Matrix (Fin n) (Fin n) ℝ) : SpecialLinearGroup (Fin n) ℝ :=
  if h : 0 < X.det ∧ 0 < n then
    ⟨(X.det ^ (-(n : ℝ)⁻¹)) • X, by
      rw [Matrix.det_smul, Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul h.1.le, neg_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h.2.ne'), Real.rpow_neg_one, inv_mul_cancel₀ h.1.ne']⟩
  else 1

private theorem coe_normalizeDet_of_pos {n : ℕ} (hn : 0 < n) {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : 0 < X.det) :
    (normalizeDet n X : Matrix (Fin n) (Fin n) ℝ) = (X.det ^ (-(n : ℝ)⁻¹)) • X := by
  simp [normalizeDet, hX, hn]

private theorem normalizeDet_of_not_pos {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : ¬ (0 < X.det ∧ 0 < n)) : normalizeDet n X = 1 := by
  unfold normalizeDet; exact dite_eq_right_iff.mpr fun h ↦ absurd h hX

private theorem measurable_normalizeDet (n : ℕ) [MeasurableSpace (SpecialLinearGroup (Fin n) ℝ)]
    [BorelSpace (SpecialLinearGroup (Fin n) ℝ)] : Measurable (normalizeDet n) := by
  classical
  by_cases hn : 0 < n
  · let U : Set (Matrix (Fin n) (Fin n) ℝ) := {X | 0 < X.det}
    have hU_open : IsOpen U := isOpen_lt continuous_const continuous_id.matrix_det
    have hcontOn : ContinuousOn (normalizeDet n) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hval : Continuous (fun X : U ↦ (normalizeDet n X : Matrix (Fin n) (Fin n) ℝ)) := by
        have hEq : (fun X : U ↦ (normalizeDet n X : Matrix (Fin n) (Fin n) ℝ)) =
            fun X : U ↦ ((X.1.det) ^ (-(n : ℝ)⁻¹)) • X.1 := by
          ext ⟨X, hX⟩ i j; exact congr_fun (congr_fun (coe_normalizeDet_of_pos hn hX) i) j
        rw [hEq]
        exact ((continuous_subtype_val.matrix_det).rpow_const fun X ↦ Or.inl X.2.ne').smul
          continuous_subtype_val
      exact hval.subtype_mk _
    refine measurable_of_isOpen fun s hs ↦ ?_
    have hEq : normalizeDet n ⁻¹' s =
        (U ∩ normalizeDet n ⁻¹' s) ∪ (Uᶜ ∩ if (1 : SpecialLinearGroup (Fin n) ℝ) ∈ s then
          Set.univ else ∅) := by
      ext X; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      by_cases hX : X ∈ U
      · simp [hX]
      · have h1 : normalizeDet n X = 1 := normalizeDet_of_not_pos fun h ↦ hX h.1
        by_cases h1s : (1 : SpecialLinearGroup (Fin n) ℝ) ∈ s <;> simp [hX, h1, h1s]
    rw [hEq]
    refine (hcontOn.isOpen_inter_preimage hU_open hs).measurableSet.union
      (hU_open.isClosed_compl.measurableSet.inter ?_)
    split_ifs <;> simp
  · rw [show normalizeDet n = fun _ ↦ 1 from by ext X i j; simp [normalizeDet, hn]]
    exact measurable_const

private theorem measurePreserving_mulVecLin {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdet : |A.det| = 1) :
    MeasurePreserving (A.mulVecLin : (Fin n → ℝ) → (Fin n → ℝ)) volume volume := by
  have hdetL : LinearMap.det A.mulVecLin = A.det := LinearMap.det_toLin' A
  have hne : LinearMap.det A.mulVecLin ≠ 0 := fun h0 ↦ by
    rw [hdetL] at h0; rw [h0, abs_zero] at hdet; exact zero_ne_one hdet
  refine ⟨A.mulVecLin.continuous_of_finiteDimensional.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply A.mulVecLin.continuous_of_finiteDimensional.measurable hs,
    Measure.addHaar_preimage_linearMap volume hne s, hdetL, abs_inv, hdet, inv_one,
    ENNReal.ofReal_one, one_mul]

private theorem measurePreserving_transpose (n : ℕ) :
    MeasurePreserving (Matrix.transpose : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
      (matVol n) (matVol n) := by
  have : (volume : Measure (Fin n → Fin n → ℝ)).IsAddHaarMeasure := isAddHaarMeasure_matVol n
  let T : (Fin n → Fin n → ℝ) →ₗ[ℝ] (Fin n → Fin n → ℝ) :=
    { toFun := fun A i j ↦ A j i, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hsq : (LinearMap.det T) ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp, show T.comp T = LinearMap.id from by ext A i j; rfl,
      LinearMap.det_id]
  have habs : |LinearMap.det T| = 1 := by rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  have hne : LinearMap.det T ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at habs; exact zero_ne_one habs
  have hmeas : Measurable (T : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ)) :=
    T.continuous_of_finiteDimensional.measurable
  refine ⟨hmeas, Measure.ext fun s hs ↦ ?_⟩
  let s' : Set (Fin n → Fin n → ℝ) := s
  change Measure.map (T : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ)) volume s' = volume s'
  rw [Measure.map_apply hmeas hs,
    Measure.addHaar_preimage_linearMap (volume : Measure (Fin n → Fin n → ℝ)) hne s',
    abs_inv, habs, inv_one, ENNReal.ofReal_one, one_mul]

private theorem measurePreserving_mul_right {n : ℕ} (h : SpecialLinearGroup (Fin n) ℝ) :
    MeasurePreserving (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X * (h : Matrix (Fin n) (Fin n) ℝ))
      (matVol n) (matVol n) := by
  have hdet : |(h : Matrix (Fin n) (Fin n) ℝ)ᵀ.det| = 1 := by
    rw [Matrix.det_transpose, h.prop, abs_one]
  rw [show (fun X : Matrix (Fin n) (Fin n) ℝ ↦ X * (h : Matrix (Fin n) (Fin n) ℝ)) =
      fun X i ↦ (h : Matrix (Fin n) (Fin n) ℝ)ᵀ.mulVecLin (X i) by
    ext X i j; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]]
  change MeasurePreserving (fun (X : Fin n → Fin n → ℝ) (i : Fin n) ↦
    (h : Matrix (Fin n) (Fin n) ℝ)ᵀ.mulVecLin (X i)) volume volume
  exact MeasureTheory.volume_preserving_pi
    (f := fun _ : Fin n ↦ ((h : Matrix (Fin n) (Fin n) ℝ)ᵀ.mulVecLin : (Fin n → ℝ) → (Fin n → ℝ)))
    (fun _ ↦ measurePreserving_mulVecLin hdet)

private theorem measurePreserving_mul_left {n : ℕ} (h : SpecialLinearGroup (Fin n) ℝ) :
    MeasurePreserving (fun X : Matrix (Fin n) (Fin n) ℝ ↦ (h : Matrix (Fin n) (Fin n) ℝ) * X)
      (matVol n) (matVol n) := by
  let ht : SpecialLinearGroup (Fin n) ℝ :=
    ⟨(h : Matrix (Fin n) (Fin n) ℝ)ᵀ, by rw [Matrix.det_transpose, h.prop]⟩
  rw [show (fun X : Matrix (Fin n) (Fin n) ℝ ↦ (h : Matrix (Fin n) (Fin n) ℝ) * X) =
      Matrix.transpose ∘ (fun X ↦ X * (ht : Matrix (Fin n) (Fin n) ℝ)) ∘ Matrix.transpose by
    ext X i j; simp [ht, Matrix.mul_apply, mul_comm]]
  exact (measurePreserving_transpose n).comp
    ((measurePreserving_mul_right ht).comp (measurePreserving_transpose n))

/-- The canonical bi-invariant cone Haar measure on `SL (Fin n) ℝ`, defined for `n ≥ 1` as the
pushforward of Lebesgue measure restricted to `{X : Matrix (Fin n) (Fin n) ℝ | 0 < det X ≤ 1}`
under determinant normalization `X ↦ (det X)^{-1/n} • X`, and as `Measure.dirac 1` for `n = 0`. -/
def coneHaarMeasure (n : ℕ) [MeasurableSpace (SpecialLinearGroup (Fin n) ℝ)] :
    Measure (SpecialLinearGroup (Fin n) ℝ) :=
  if n = 0 then Measure.dirac 1
  else Measure.map (normalizeDet n) ((matVol n).restrict (posDetCone n))

/-- At `n = 0`, `coneHaarMeasure n` is the Dirac measure at `1`. -/
@[simp]
theorem coneHaarMeasure_of_eq_zero {n : ℕ} (hn : n = 0)
    [MeasurableSpace (SpecialLinearGroup (Fin n) ℝ)] :
    coneHaarMeasure n = Measure.dirac 1 := by
  simp [coneHaarMeasure, hn]

/-- For `n > 0` and any Borel measurable subset `s ⊆ SL (Fin n) ℝ`, `coneHaarMeasure n s` equals
the Lebesgue measure in `Matrix (Fin n) (Fin n) ℝ` of the truncated scalar cone
`coneMap n '' (Set.Ioc 0 1 ×ˢ s) = {r • g | r ∈ (0, 1], g ∈ s}`. -/
theorem coneHaarMeasure_apply_of_pos {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (SpecialLinearGroup (Fin n) ℝ)] [BorelSpace (SpecialLinearGroup (Fin n) ℝ)]
    {s : Set (SpecialLinearGroup (Fin n) ℝ)} (hs : MeasurableSet s) :
    coneHaarMeasure n s =
      (volume : Measure (Fin n → Fin n → ℝ)) (coneMap n '' (Set.Ioc (0 : ℝ) 1 ×ˢ s)) := by
  simp only [coneHaarMeasure, hn.ne', ↓reduceIte]
  rw [Measure.map_apply (measurable_normalizeDet n) hs,
    Measure.restrict_apply ((measurable_normalizeDet n) hs)]
  have hset : normalizeDet n ⁻¹' s ∩ posDetCone n =
      coneMap n '' (Set.Ioc (0 : ℝ) 1 ×ˢ s) := by
    ext X
    simp only [Set.mem_inter_iff, Set.mem_preimage, posDetCone, Set.mem_ofPred_eq, Set.mem_image,
      Set.mem_prod, Set.mem_Ioc, Prod.exists]
    refine ⟨fun ⟨hXs, hXpos, hXle⟩ ↦ ⟨X.det ^ ((n : ℝ)⁻¹), normalizeDet n X,
      ⟨⟨Real.rpow_pos_of_pos hXpos _,
        Real.rpow_le_one hXpos.le hXle (inv_nonneg.mpr (Nat.cast_nonneg n))⟩, hXs⟩, by
        rw [coneMap_apply, coe_normalizeDet_of_pos hn hXpos, smul_smul, ← Real.rpow_add hXpos,
          add_neg_cancel, Real.rpow_zero, one_smul]⟩, fun ⟨r, g, ⟨⟨hr_pos, hr_le⟩, hg⟩, hEq⟩ ↦ ?_⟩
    subst hEq; rw [coneMap_apply]
    have hdet : (r • (g : Matrix (Fin n) (Fin n) ℝ)).det = r ^ n := by
      rw [Matrix.det_smul, Fintype.card_fin, g.prop, mul_one]
    have hdet_pos : 0 < (r • (g : Matrix (Fin n) (Fin n) ℝ)).det := hdet ▸ pow_pos hr_pos n
    refine ⟨?_, hdet_pos, hdet ▸ pow_le_one₀ hr_pos.le hr_le⟩
    have hnorm : normalizeDet n (r • (g : Matrix (Fin n) (Fin n) ℝ)) = g := Subtype.ext <| by
      rw [coe_normalizeDet_of_pos hn hdet_pos, hdet, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le,
        mul_neg, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_neg_one, smul_smul,
        inv_mul_cancel₀ hr_pos.ne', one_smul]
    rwa [hnorm]
  exact congr_arg (matVol n) hset

private theorem map_coneHaarMeasure_eq_self {n : ℕ} (hn : n ≠ 0)
    [MeasurableSpace (SpecialLinearGroup (Fin n) ℝ)] [BorelSpace (SpecialLinearGroup (Fin n) ℝ)]
    {φ : SpecialLinearGroup (Fin n) ℝ → SpecialLinearGroup (Fin n) ℝ} (hφ : Measurable φ)
    {ψ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hψ_mp : MeasurePreserving ψ (matVol n) (matVol n))
    (hψ_det : ∀ X, (ψ X).det = X.det)
    (heq : ∀ X, 0 < X.det → φ (normalizeDet n X) = normalizeDet n (ψ X)) :
    Measure.map φ (coneHaarMeasure n) = coneHaarMeasure n := by
  simp only [coneHaarMeasure, hn, ↓reduceIte]
  rw [Measure.map_map hφ (measurable_normalizeDet n)]
  have hae : (φ ∘ normalizeDet n) =ᵐ[(matVol n).restrict (posDetCone n)] (normalizeDet n ∘ ψ) := by
    filter_upwards [ae_restrict_mem (measurableSet_posDetCone n)] with X hX; exact heq X hX.1
  rw [Measure.map_congr hae, ← Measure.map_map (measurable_normalizeDet n) hψ_mp.measurable]
  congr 1
  have hpre : ψ ⁻¹' posDetCone n = posDetCone n := by ext X; simp [posDetCone, hψ_det]
  exact Measure.ext fun s hs ↦ by
    rw [Measure.map_apply hψ_mp.measurable hs, Measure.restrict_apply (hψ_mp.measurable hs),
      Measure.restrict_apply hs, show ψ ⁻¹' s ∩ posDetCone n = ψ ⁻¹' (s ∩ posDetCone n) by
        rw [Set.preimage_inter, hpre]]
    exact hψ_mp.measure_preimage (hs.inter (measurableSet_posDetCone n)).nullMeasurableSet

private theorem isMulLeftInvariant_coneHaarMeasure (n : ℕ)
    [MeasurableSpace (SpecialLinearGroup (Fin n) ℝ)] [BorelSpace (SpecialLinearGroup (Fin n) ℝ)] :
    (coneHaarMeasure n).IsMulLeftInvariant := by
  by_cases hn : n = 0
  · subst hn; refine ⟨fun h ↦ Measure.ext fun s hs ↦ ?_⟩
    have hh1 : h * (1 : SpecialLinearGroup (Fin 0) ℝ) = 1 := by ext i; exact Fin.elim0 i
    simp [hh1]
  · refine ⟨fun h ↦ map_coneHaarMeasure_eq_self hn (measurable_const_mul h)
      (measurePreserving_mul_left h) (fun X ↦ by rw [Matrix.det_mul, h.prop, one_mul])
      fun X hX ↦ ?_⟩
    have hdet : ((h : Matrix (Fin n) (Fin n) ℝ) * X).det = X.det := by
      rw [Matrix.det_mul, h.prop, one_mul]
    apply Subtype.ext
    rw [coe_mul, coe_normalizeDet_of_pos (Nat.pos_of_ne_zero hn) hX,
      coe_normalizeDet_of_pos (Nat.pos_of_ne_zero hn) (hdet ▸ hX), hdet, Matrix.mul_smul]

/-- The cone Haar measure on `SL (Fin n) ℝ` is right-invariant. -/
theorem isMulRightInvariant_coneHaarMeasure (n : ℕ)
    [MeasurableSpace (SpecialLinearGroup (Fin n) ℝ)] [BorelSpace (SpecialLinearGroup (Fin n) ℝ)] :
    (coneHaarMeasure n).IsMulRightInvariant := by
  by_cases hn : n = 0
  · subst hn; refine ⟨fun h ↦ Measure.ext fun s hs ↦ ?_⟩
    have hh1 : (1 : SpecialLinearGroup (Fin 0) ℝ) * h = 1 := by ext i; exact Fin.elim0 i
    simp [hh1]
  · refine ⟨fun h ↦ map_coneHaarMeasure_eq_self hn (measurable_mul_const h)
      (measurePreserving_mul_right h) (fun X ↦ by rw [Matrix.det_mul, h.prop, mul_one])
      fun X hX ↦ ?_⟩
    have hdet : (X * (h : Matrix (Fin n) (Fin n) ℝ)).det = X.det := by
      rw [Matrix.det_mul, h.prop, mul_one]
    apply Subtype.ext
    rw [coe_mul, coe_normalizeDet_of_pos (Nat.pos_of_ne_zero hn) hX,
      coe_normalizeDet_of_pos (Nat.pos_of_ne_zero hn) (hdet ▸ hX), hdet, Matrix.smul_mul]

/-- The cone Haar measure on `SL (Fin n) ℝ` is a left Haar measure. -/
theorem isHaarMeasure_coneHaarMeasure (n : ℕ) [MeasurableSpace (SpecialLinearGroup (Fin n) ℝ)]
    [BorelSpace (SpecialLinearGroup (Fin n) ℝ)] : (coneHaarMeasure n).IsHaarMeasure := by
  have hleft : (coneHaarMeasure n).IsMulLeftInvariant := isMulLeftInvariant_coneHaarMeasure n
  have : (matVol n).IsAddHaarMeasure := isAddHaarMeasure_matVol n
  by_cases hn : n = 0
  · subst hn
    have hfin : IsFiniteMeasureOnCompacts (coneHaarMeasure 0) := ⟨fun K _ ↦ by
      rw [coneHaarMeasure_of_eq_zero rfl]
      exact (measure_mono (Set.subset_univ K)).trans_lt (by simp)⟩
    have hpos : IsOpenPosMeasure (coneHaarMeasure 0) := ⟨fun U _ ⟨g, hg⟩ ↦ by
      have h1U : (1 : SpecialLinearGroup (Fin 0) ℝ) ∈ U :=
        (show g = 1 by ext i; exact Fin.elim0 i) ▸ hg
      simp [h1U]⟩
    exact { toIsMulLeftInvariant := hleft, toIsFiniteMeasureOnCompacts := hfin,
            toIsOpenPosMeasure := hpos }
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hfin : IsFiniteMeasureOnCompacts (coneHaarMeasure n) := ⟨fun K hK ↦ by
      rw [coneHaarMeasure_apply_of_pos hn_pos hK.measurableSet]
      have hcomp : IsCompact (coneMap n '' (Set.Icc (0 : ℝ) 1 ×ˢ K)) :=
        (isCompact_Icc.prod hK).image
          (continuous_fst.smul (continuous_subtype_val.comp continuous_snd))
      exact (measure_mono (Set.image_mono (Set.prod_mono Set.Ioc_subset_Icc_self Set.Subset.rfl)))
        |>.trans_lt (hcomp.measure_lt_top (μ := matVol n))⟩
    have hpos : IsOpenPosMeasure (coneHaarMeasure n) := ⟨fun U hU ⟨g₀, hg₀⟩ ↦ by
      simp only [coneHaarMeasure, hn, ↓reduceIte]
      rw [Measure.map_apply (measurable_normalizeDet n) hU.measurableSet,
        Measure.restrict_apply ((measurable_normalizeDet n) hU.measurableSet)]
      obtain ⟨U', hU'_open, hU'_eq⟩ := isOpen_induced_iff.mp hU
      let W : Set (Matrix (Fin n) (Fin n) ℝ) := {X | (1 / 2 : ℝ) < X.det ∧ X.det < 1}
      have hW_open : IsOpen W := (isOpen_lt continuous_const continuous_id.matrix_det).inter
        (isOpen_lt continuous_id.matrix_det continuous_const)
      let f : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
        fun X ↦ (X.det ^ (-(n : ℝ)⁻¹)) • X
      have hV_open : IsOpen (W ∩ f ⁻¹' U') :=
        ((continuous_id.matrix_det.continuousOn.rpow_const fun X hX ↦
          Or.inl (show X.det ≠ 0 by linarith [hX.1])).smul continuousOn_id).isOpen_inter_preimage
          hW_open hU'_open
      have hV_sub : W ∩ f ⁻¹' U' ⊆ normalizeDet n ⁻¹' U ∩ posDetCone n := fun X ⟨hXW, hXf⟩ ↦ by
        have hXpos : 0 < X.det := by linarith [hXW.1]
        refine ⟨?_, hXpos, hXW.2.le⟩
        change normalizeDet n X ∈ U; rw [← hU'_eq]
        change (normalizeDet n X : Matrix (Fin n) (Fin n) ℝ) ∈ U'
        rwa [coe_normalizeDet_of_pos hn_pos hXpos]
      have hV_nonempty : (W ∩ f ⁻¹' U').Nonempty := by
        let X₀ : Matrix (Fin n) (Fin n) ℝ :=
          ((3 / 4 : ℝ) ^ ((n : ℝ)⁻¹)) • (g₀ : Matrix (Fin n) (Fin n) ℝ)
        have hX₀_det : X₀.det = 3 / 4 := by
          rw [Matrix.det_smul, Fintype.card_fin, g₀.prop, mul_one, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4),
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne'), Real.rpow_one]
        have hX₀_f : f X₀ = (g₀ : Matrix (Fin n) (Fin n) ℝ) := by
          simp only [f, X₀, hX₀_det, smul_smul]
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3 / 4), neg_add_cancel, Real.rpow_zero,
            one_smul]
        have hg₀U' : (g₀ : Matrix (Fin n) (Fin n) ℝ) ∈ U' := by rw [← hU'_eq] at hg₀; exact hg₀
        exact ⟨X₀, ⟨by rw [hX₀_det]; norm_num, by rw [hX₀_det]; norm_num⟩,
          by change f X₀ ∈ U'; rwa [hX₀_f]⟩
      exact (hV_open.measure_pos (matVol n) hV_nonempty).trans_le (measure_mono hV_sub) |>.ne'⟩
    exact { toIsMulLeftInvariant := hleft, toIsFiniteMeasureOnCompacts := hfin,
            toIsOpenPosMeasure := hpos }

/-- **Unimodularity of `SL_n(ℝ)`.** Every left Haar measure on `SL (Fin n) ℝ` is right-invariant. -/
theorem isMulRightInvariant_of_isHaarMeasure (n : ℕ)
    [MeasurableSpace (SpecialLinearGroup (Fin n) ℝ)] [BorelSpace (SpecialLinearGroup (Fin n) ℝ)]
    (μ : Measure (SpecialLinearGroup (Fin n) ℝ)) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := by
  have : LocallyCompactSpace (SpecialLinearGroup (Fin n) ℝ) := locallyCompactSpace_sl n
  have : SecondCountableTopology (SpecialLinearGroup (Fin n) ℝ) := secondCountableTopology_sl n
  have : (coneHaarMeasure n).IsHaarMeasure := isHaarMeasure_coneHaarMeasure n
  have : (coneHaarMeasure n).IsMulRightInvariant := isMulRightInvariant_coneHaarMeasure n
  rw [isMulLeftInvariant_eq_smul_of_regular μ (coneHaarMeasure n)]
  refine ⟨fun g ↦ Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (measurable_mul_const g) hs, smul_apply, smul_apply,
    ← Measure.map_apply (measurable_mul_const g) hs, IsMulRightInvariant.map_mul_right_eq_self]

/-- Every left Haar measure on `SL (Fin n) ℝ` is inversion-invariant (`μ.inv = μ`). -/
theorem isInvInvariant_of_isHaarMeasure (n : ℕ)
    [MeasurableSpace (SpecialLinearGroup (Fin n) ℝ)] [BorelSpace (SpecialLinearGroup (Fin n) ℝ)]
    (μ : Measure (SpecialLinearGroup (Fin n) ℝ)) [μ.IsHaarMeasure] : μ.IsInvInvariant := by
  have : LocallyCompactSpace (SpecialLinearGroup (Fin n) ℝ) := locallyCompactSpace_sl n
  have : SecondCountableTopology (SpecialLinearGroup (Fin n) ℝ) := secondCountableTopology_sl n
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_isHaarMeasure n μ
  exact PaperLib.MeasureTheory.Measure.isInvInvariant_of_isHaarMeasure_of_isMulRightInvariant μ

/-! ### Finite Volume of Siegel Sets via Column-by-Column Fubini and Dyadic Abel Summation -/

private def colVecPi {n m : ℕ} (c : Fin m → (Fin n → ℝ)) (i : Fin m) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (c i)

private theorem gramSchmidt_castSucc {n m : ℕ} (c : Fin (m + 1) → (Fin n → ℝ)) :
    ∀ (i : Fin m),
      InnerProductSpace.gramSchmidt ℝ (colVecPi c) i.castSucc =
        InnerProductSpace.gramSchmidt ℝ (colVecPi (fun r : Fin m ↦ c r.castSucc)) i := by
  suffices ∀ (k : ℕ) (hk : k < m),
      InnerProductSpace.gramSchmidt ℝ (colVecPi c) (⟨k, hk⟩ : Fin m).castSucc =
        InnerProductSpace.gramSchmidt ℝ (colVecPi (fun r : Fin m ↦ c r.castSucc)) ⟨k, hk⟩ from
    fun i ↦ this i.1 i.2
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; rw [InnerProductSpace.gramSchmidt_def, InnerProductSpace.gramSchmidt_def]; congr 1
    have hmap : Finset.Iio (⟨k, hk⟩ : Fin m).castSucc =
        (Finset.Iio (⟨k, hk⟩ : Fin m)).map Fin.castSuccEmb := by
      ext x; simp only [Finset.mem_Iio, Finset.mem_map, Fin.castSuccEmb_apply]
      exact ⟨fun hx ↦ ⟨⟨x.1, by omega⟩, by simpa [Fin.lt_def] using hx, by ext; rfl⟩,
        fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa [Fin.lt_def] using hy⟩
    rw [hmap, Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Fin.castSuccEmb_apply, ih j.1 (by simpa [Fin.lt_def] using Finset.mem_Iio.mp hj) j.2]; rfl

private theorem gramSchmidtNormed_castSucc {n m : ℕ} (c : Fin (m + 1) → (Fin n → ℝ)) (i : Fin m) :
    InnerProductSpace.gramSchmidtNormed ℝ (colVecPi c) i.castSucc =
      InnerProductSpace.gramSchmidtNormed ℝ (colVecPi (fun r : Fin m ↦ c r.castSucc)) i := by
  simp only [InnerProductSpace.gramSchmidtNormed, gramSchmidt_castSucc]

private theorem orthogonalProjection_span_singleton_eq {n : ℕ}
    (v y : EuclideanSpace ℝ (Fin n)) :
    (ℝ ∙ v).starProjection y = inner ℝ (‖v‖⁻¹ • v) y • (‖v‖⁻¹ • v) := by
  let w : EuclideanSpace ℝ (Fin n) := inner ℝ (‖v‖⁻¹ • v) y • (‖v‖⁻¹ • v)
  have hw_mem : w ∈ (ℝ ∙ v) :=
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  have hw_orth : y - w ∈ (ℝ ∙ v)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, inner_smul_left,
      inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_comm v y]
    by_cases hv : ‖v‖ = 0
    · simp [norm_eq_zero.mp hv]
    · field_simp [hv]; ring
  have hu0 : (ℝ ∙ v).starProjection (y - w) = 0 := by
    set u := (ℝ ∙ v).starProjection (y - w)
    have hu_mem : u ∈ (ℝ ∙ v) := Submodule.starProjection_apply_mem (ℝ ∙ v) (y - w)
    have h1 := (Submodule.mem_orthogonal (ℝ ∙ v) (y - w)).mp hw_orth u hu_mem
    have h2 := (Submodule.mem_orthogonal (ℝ ∙ v) (y - w - u)).mp
      (Submodule.sub_starProjection_mem_orthogonal (y - w)) u hu_mem
    rw [inner_sub_right, h1, zero_sub, neg_eq_zero, inner_self_eq_zero] at h2; exact h2
  conv_lhs => rw [(add_sub_cancel w y).symm]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hw_mem, hu0, add_zero]

private theorem gramSchmidt_last_eq_sub_sum {n m : ℕ} (c : Fin (m + 1) → (Fin n → ℝ)) :
    InnerProductSpace.gramSchmidt ℝ (colVecPi c) (Fin.last m) =
      WithLp.toLp 2 (c (Fin.last m)) -
        ∑ i : Fin m,
          inner ℝ (InnerProductSpace.gramSchmidtNormed ℝ
            (colVecPi (fun r : Fin m ↦ c r.castSucc)) i) (WithLp.toLp 2 (c (Fin.last m))) •
            InnerProductSpace.gramSchmidtNormed ℝ (colVecPi (fun r : Fin m ↦ c r.castSucc)) i := by
  rw [InnerProductSpace.gramSchmidt_def]; congr 1
  have hmap : Finset.Iio (Fin.last m) = Finset.univ.map Fin.castSuccEmb := by
    ext x; simp only [Finset.mem_Iio, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.castSuccEmb_apply]
    exact ⟨fun hx ↦ ⟨⟨x.1, by simpa [Fin.lt_def] using hx⟩, by ext; rfl⟩,
      fun ⟨y, hy⟩ ↦ hy ▸ Fin.castSucc_lt_last y⟩
  rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.castSuccEmb_apply, gramSchmidt_castSucc]
  exact orthogonalProjection_span_singleton_eq _ _

private theorem volume_orthogonal_slice_le {n m : ℕ} (hm : m < n)
    {e : Fin m → EuclideanSpace ℝ (Fin n)} (he : Orthonormal ℝ e) {R : Fin n → ℝ} :
    volume {y : Fin n → ℝ |
      (∀ i : Fin m, |inner ℝ (e i) (WithLp.toLp 2 y)| ≤ R ⟨i.1, by omega⟩) ∧
      ‖WithLp.toLp 2 y - ∑ i : Fin m, inner ℝ (e i) (WithLp.toLp 2 y) • e i‖ ≤ R ⟨m, hm⟩} ≤
      ∏ r : Fin n,
        ENNReal.ofReal (2 * R (if h : r.1 < m then ⟨r.1, Nat.lt_trans h hm⟩ else ⟨m, hm⟩)) := by
  let s : Set (Fin n) := {r | r.1 < m}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun r ↦ if h : r.1 < m then e ⟨r.1, h⟩ else 0
  have hv_ortho : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]; intro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a.1 < m := ha; have hb' : b.1 < m := hb
    simp only [Set.domRestrict_apply, v, ha', hb', ↓reduceDIte]
    rw [orthonormal_iff_ite.mp he ⟨a.1, ha'⟩ ⟨b.1, hb'⟩]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : (⟨a.1, ha'⟩ : Fin m) ≠ ⟨b.1, hb'⟩ := fun h ↦
        hab (Fin.ext (by simpa using congr_arg Fin.val h))
      have hne' : (⟨a, ha⟩ : s) ≠ ⟨b, hb⟩ := fun h ↦ hab (congr_arg Subtype.val h)
      simp [hne, hne']
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n))
  have hb_eq : ∀ i : Fin m, b ⟨i.1, by omega⟩ = e i := fun i ↦ by
    simpa [v, i.2] using hb ⟨i.1, by omega⟩ (show (⟨i.1, by omega⟩ : Fin n) ∈ s from i.2)
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (b j).ofLp i
  have hQtQ : Qᵀ * Q = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner := (orthonormal_iff_ite.mp b.orthonormal) i j
    rw [PiLp.inner_apply] at hinner
    convert hinner using 1; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  have hdetQ : |Qᵀ.det| = 1 := by
    rw [Matrix.det_transpose]
    have hsq : Q.det ^ 2 = 1 := by
      have h := congr_arg Matrix.det hQtQ
      rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h
    rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
  let R' : Fin n → ℝ := fun r ↦ R (if h : r.1 < m then ⟨r.1, Nat.lt_trans h hm⟩ else ⟨m, hm⟩)
  let box : Set (Fin n → ℝ) := Set.univ.pi fun r : Fin n ↦ Set.Icc (-R' r) (R' r)
  have hsub : {y : Fin n → ℝ |
      (∀ i : Fin m, |inner ℝ (e i) (WithLp.toLp 2 y)| ≤ R ⟨i.1, by omega⟩) ∧
      ‖WithLp.toLp 2 y - ∑ i : Fin m, inner ℝ (e i) (WithLp.toLp 2 y) • e i‖ ≤ R ⟨m, hm⟩} ⊆
      Qᵀ.mulVecLin ⁻¹' box := by
    intro y ⟨hy1, hy2⟩ r _; rw [Set.mem_Icc, ← abs_le]
    have hcoord : Qᵀ.mulVecLin y r = inner ℝ (b r) (WithLp.toLp 2 y) := by
      change (Qᵀ.mulVec y) r = _; rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
    rw [hcoord]
    by_cases hr : r.1 < m
    · simp only [R', hr, ↓reduceDIte]
      rw [show b r = e ⟨r.1, hr⟩ by convert hb_eq ⟨r.1, hr⟩ using 1]; exact hy1 ⟨r.1, hr⟩
    · simp only [R', hr, ↓reduceDIte]
      let w : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 y - ∑ i : Fin m, inner ℝ (e i) (WithLp.toLp 2 y) • e i
      have hinner_w : inner ℝ (b r) w = inner ℝ (b r) (WithLp.toLp 2 y) := by
        simp only [w, inner_sub_right, inner_sum, inner_smul_right]
        rw [Finset.sum_eq_zero fun i _ ↦ by
          rw [← hb_eq i, orthonormal_iff_ite.mp b.orthonormal r ⟨i.1, by omega⟩,
            ite_eq_right_iff.mpr fun h ↦ (hr (by rw [h]; exact i.2)).elim, mul_zero], sub_zero]
      rw [← hinner_w]
      calc |inner ℝ (b r) w| ≤ ‖b r‖ * ‖w‖ := abs_real_inner_le_norm (b r) w
        _ = ‖w‖ := by rw [b.orthonormal.1 r, one_mul]
        _ ≤ R ⟨m, hm⟩ := hy2
  calc volume {y : Fin n → ℝ | _}
      ≤ volume (Qᵀ.mulVecLin ⁻¹' box) := measure_mono hsub
    _ = volume box := (measurePreserving_mulVecLin hdetQ).measure_preimage
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet
    _ = ∏ r : Fin n, volume (Set.Icc (-R' r) (R' r)) := by
        change Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) box = _; exact Measure.pi_pi _ _
    _ = ∏ r : Fin n, ENNReal.ofReal (2 * R' r) := Finset.prod_congr rfl fun r _ ↦ by
        rw [Real.volume_Icc, sub_neg_eq_add, two_mul]

private theorem isOpen_linearIndependent_colVecPi (n m : ℕ) :
    IsOpen {c : Fin m → (Fin n → ℝ) | LinearIndependent ℝ (colVecPi c)} := by
  let gramDet : (Fin m → (Fin n → ℝ)) → ℝ := fun c ↦
    (Matrix.of fun i j : Fin m ↦ ∑ r : Fin n, c i r * c j r).det
  have hcont : Continuous gramDet := (continuous_pi fun i ↦ continuous_pi fun j ↦ by
    have hterm : ∀ r : Fin n, Continuous (fun c : Fin m → (Fin n → ℝ) ↦ c i r * c j r) :=
      fun r ↦
        ((_root_.continuous_apply r : Continuous fun f : Fin n → ℝ ↦ f r).comp
          (_root_.continuous_apply i : Continuous fun c : Fin m → Fin n → ℝ ↦ c i)).mul
          ((_root_.continuous_apply r : Continuous fun f : Fin n → ℝ ↦ f r).comp
            (_root_.continuous_apply j : Continuous fun c : Fin m → Fin n → ℝ ↦ c j))
    fun_prop).matrix_det
  have hEq : {c : Fin m → (Fin n → ℝ) | LinearIndependent ℝ (colVecPi c)} = gramDet ⁻¹' {0}ᶜ := by
    ext c; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff, gramDet]
    let G : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ ∑ r : Fin n, c i r * c j r
    rw [Fintype.linearIndependent_iff]
    refine ⟨fun hli hdet0 ↦ ?_, fun hdet_ne v hv ↦ ?_⟩
    · obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      have hsq : ∑ r : Fin n, (∑ j : Fin m, v j * c j r) ^ 2 = 0 := by
        have hdot : v ⬝ᵥ G.mulVec v = 0 := by rw [hv0, dotProduct_zero]
        have h1 : v ⬝ᵥ G.mulVec v =
            ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin n, v i * c i r * (v j * c j r) := by
          simp only [dotProduct, Matrix.mulVec, G, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun r _ ↦ by ring
        have h2 : ∑ r : Fin n, (∑ j : Fin m, v j * c j r) ^ 2 =
            ∑ r : Fin n, ∑ i : Fin m, ∑ j : Fin m, v i * c i r * (v j * c j r) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
        have hre : v ⬝ᵥ G.mulVec v = ∑ r : Fin n, (∑ j : Fin m, v j * c j r) ^ 2 := by
          rw [h1, h2]
          exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm).trans Finset.sum_comm
        linarith
      have hlin : ∑ j : Fin m, v j • colVecPi c j = 0 := by
        ext r; simpa [colVecPi] using sq_eq_zero_iff.mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq r (Finset.mem_univ r))
      exact hv_ne (funext (hli v hlin))
    · have hGv : G.mulVec v = 0 := by
        ext i; simp only [Matrix.mulVec, dotProduct, G, Matrix.of_apply, Pi.zero_apply]
        have hvr : ∀ r : Fin n, ∑ j : Fin m, v j * c j r = 0 := fun r ↦ by
          simpa [colVecPi] using congr_arg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp r) hv
        calc ∑ j : Fin m, (∑ r : Fin n, c i r * c j r) * v j
            = ∑ r : Fin n, c i r * (∑ j : Fin m, v j * c j r) := by
              simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := Finset.sum_eq_zero fun r _ ↦ by rw [hvr r, mul_zero]
      have hv0 : v =
        0 := by_contra fun hne ↦ hdet_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hne, hGv⟩)
      exact fun i ↦ congr_fun hv0 i
  rw [hEq]; exact isOpen_ne.preimage hcont

private theorem measurableSet_open_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {U : Set X} (hU : IsOpen U) {f : X → ℝ} (hf : ContinuousOn f U) (R : ℝ) :
    MeasurableSet {x : X | x ∈ U ∧ f x ≤ R} := by
  have hEq : {x : X | x ∈ U ∧ f x ≤ R} = U \ (U ∩ f ⁻¹' Set.Ioi R) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Ioi]
    exact ⟨fun ⟨hxU, hxR⟩ ↦ ⟨hxU, fun ⟨_, hgt⟩ ↦ not_lt.mpr hxR hgt⟩,
      fun ⟨hxU, hnot⟩ ↦ ⟨hxU, le_of_not_gt fun hgt ↦ hnot ⟨hxU, hgt⟩⟩⟩
  rw [hEq]; exact hU.measurableSet.diff (hf.isOpen_inter_preimage hU isOpen_Ioi).measurableSet

private def goodCols (n : ℕ) (u' : ℝ) (k : Fin n → ℤ) (m : ℕ) (hm : m ≤ n) :
    Set (Fin m → (Fin n → ℝ)) :=
  {c | LinearIndependent ℝ (colVecPi c) ∧
    (∀ j : Fin m, ∀ i : Fin m, i < j →
      |inner ℝ (InnerProductSpace.gramSchmidtNormed ℝ (colVecPi c) i) (colVecPi c j)| ≤
        u' * (2 : ℝ) ^ (k ⟨i.1, by omega⟩ + 1)) ∧
    (∀ j : Fin m,
      ‖InnerProductSpace.gramSchmidt ℝ (colVecPi c) j‖ ≤ u' * (2 : ℝ) ^ (k ⟨j.1, by omega⟩ + 1))}

private theorem measurableSet_goodCols (n : ℕ) (u' : ℝ) (k : Fin n → ℤ) (m : ℕ) (hm : m ≤ n) :
    MeasurableSet (goodCols n u' k m hm) := by
  let U : Set (Fin m → (Fin n → ℝ)) := {c | LinearIndependent ℝ (colVecPi c)}
  have hU_open : IsOpen U := isOpen_linearIndependent_colVecPi n m
  have hcol_cont : ∀ j : Fin m, Continuous (fun c : U ↦ colVecPi c.1 j) := fun j ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
      ((_root_.continuous_apply j).comp continuous_subtype_val)
  have hgs_cont : ∀ j : Fin m,
      Continuous (fun c : U ↦ InnerProductSpace.gramSchmidtNormed ℝ (colVecPi c.1) j) :=
    fun j ↦ Continuous.gramSchmidtNormed j (fun i _ ↦ hcol_cont i) fun c ↦ c.2.linearIndepOn _
  have hEq : goodCols n u' k m hm = U ∩
      (⋂ j : Fin m, ⋂ i : Fin m, ⋂ (_ : i < j),
        {c | c ∈ U ∧ |inner ℝ (InnerProductSpace.gramSchmidtNormed ℝ (colVecPi c) i)
          (colVecPi c j)| ≤ u' * (2 : ℝ) ^ (k ⟨i.1, by omega⟩ + 1)}) ∩
      (⋂ j : Fin m, {c | c ∈ U ∧ inner ℝ (InnerProductSpace.gramSchmidtNormed ℝ (colVecPi c) j)
          (colVecPi c j) ≤ u' * (2 : ℝ) ^ (k ⟨j.1, by omega⟩ + 1)}) := by
    ext c; simp only [goodCols, U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      InnerProductSpace.inner_gramSchmidtNormed_eq_norm]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun j i hij ↦ ⟨h1, h2 j i hij⟩⟩, fun j ↦ ⟨h1, h3 j⟩⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun j i hij ↦ (h2 j i hij).2, fun j ↦ (h3 j).2⟩⟩
  rw [hEq]
  refine (hU_open.measurableSet.inter (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_open_le hU_open ?_ _)).inter
    (MeasurableSet.iInter fun j ↦ measurableSet_open_le hU_open ?_ _)
  · rw [continuousOn_iff_continuous_domRestrict]; exact ((hgs_cont i).inner (hcol_cont j)).abs
  · rw [continuousOn_iff_continuous_domRestrict]; exact (hgs_cont j).inner (hcol_cont j)

private theorem volume_goodCols_le (n : ℕ) (u' : ℝ) (k : Fin n → ℤ) :
    ∀ (m : ℕ) (hm : m ≤ n),
      volume (goodCols n u' k m hm) ≤
        ∏ j : Fin m, ∏ r : Fin n,
          ENNReal.ofReal (2 * u' * (2 : ℝ) ^ (k (min r ⟨j.1, by omega⟩) + 1))
  | 0, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      calc volume (goodCols n u' k 0 (Nat.zero_le n))
          ≤ volume (Set.univ : Set (Fin 0 → (Fin n → ℝ))) := measure_mono (Set.subset_univ _)
        _ = 1 := by
            rw [show (Set.univ : Set (Fin 0 → (Fin n → ℝ))) =
              Set.univ.pi (fun _ : Fin 0 ↦ (Set.univ : Set (Fin n → ℝ))) by ext; simp]
            change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure (Fin n → ℝ))) _ = 1
            rw [Measure.pi_pi]; simp
  | m + 1, hm => by
      have hm' : m < n := Nat.lt_of_succ_le hm
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ (Fin n → ℝ)) (Fin.last m)
      have he_mp : MeasurePreserving e volume volume :=
        MeasureTheory.volume_preserving_piFinSuccAbove _ (Fin.last m)
      let A : Set ((Fin n → ℝ) × (Fin m → (Fin n → ℝ))) := e.symm ⁻¹' goodCols n u' k (m + 1) hm
      have hA_meas : MeasurableSet A :=
        (measurableSet_goodCols n u' k (m + 1) hm).preimage e.symm.measurable
      have hvol_eq : volume (goodCols n u' k (m + 1) hm) =
          ∫⁻ c_init : Fin m → (Fin n → ℝ),
            volume ((fun y : Fin n → ℝ ↦ (y, c_init)) ⁻¹' A) ∂volume := by
        rw [(he_mp.symm.measure_preimage
          (measurableSet_goodCols n u' k (m + 1) hm).nullMeasurableSet).symm]
        change (volume.prod volume) A = _; exact Measure.prod_apply_symm hA_meas
      let M : ℝ≥0∞ := ∏ r : Fin n, ENNReal.ofReal (2 * u' * (2 : ℝ) ^ (k (min r ⟨m, hm'⟩) + 1))
      have hslice : ∀ c_init : Fin m → (Fin n → ℝ),
          volume ((fun y : Fin n → ℝ ↦ (y, c_init)) ⁻¹' A) ≤
            (goodCols n u' k m hm'.le).indicator (fun _ ↦ M) c_init := fun c_init ↦ by
        by_cases hc : c_init ∈ goodCols n u' k m hm'.le
        · rw [Set.indicator_of_mem hc]
          let R : Fin n → ℝ := fun r ↦ u' * (2 : ℝ) ^ (k r + 1)
          have hsub : (fun y : Fin n → ℝ ↦ (y, c_init)) ⁻¹' A ⊆ {y : Fin n → ℝ |
              (∀ i : Fin m, |inner ℝ (InnerProductSpace.gramSchmidtNormed ℝ (colVecPi c_init) i)
                (WithLp.toLp 2 y)| ≤ R ⟨i.1, by omega⟩) ∧
              ‖WithLp.toLp 2 y - ∑ i : Fin m,
                inner ℝ (InnerProductSpace.gramSchmidtNormed ℝ (colVecPi c_init) i)
                  (WithLp.toLp 2 y) •
                InnerProductSpace.gramSchmidtNormed ℝ (colVecPi c_init) i‖ ≤ R ⟨m, hm'⟩} := by
            intro y hy; let c : Fin (m + 1) → (Fin n → ℝ) := e.symm (y, c_init)
            have hc_good : c ∈ goodCols n u' k (m + 1) hm := hy
            have hc_last : c (Fin.last m) = y := by simp [c, e]
            have hc_cast : (fun r : Fin m ↦ c r.castSucc) = c_init := by ext r j; simp [c, e]
            refine ⟨fun i ↦ ?_, ?_⟩
            · have h1 := hc_good.2.1 (Fin.last m) i.castSucc (Fin.castSucc_lt_last i)
              rw [gramSchmidtNormed_castSucc, hc_cast] at h1; simpa [colVecPi, hc_last, R] using h1
            · have h2 := hc_good.2.2 (Fin.last m)
              rwa [gramSchmidt_last_eq_sub_sum, hc_cast, hc_last] at h2
          calc volume ((fun y : Fin n → ℝ ↦ (y, c_init)) ⁻¹' A) ≤ _ := measure_mono hsub
            _ ≤ ∏ r : Fin n, ENNReal.ofReal (2 * R (if h : r.1 < m then
                  ⟨r.1, Nat.lt_trans h hm'⟩ else ⟨m, hm'⟩)) :=
                volume_orthogonal_slice_le hm'
                  (InnerProductSpace.gramSchmidtNormed_orthonormal hc.1)
            _ = M := Finset.prod_congr rfl fun r _ ↦ by
                have hmin : (if h : r.1 < m then (⟨r.1, Nat.lt_trans h hm'⟩ : Fin n)
                    else ⟨m, hm'⟩) = min r ⟨m, hm'⟩ := by
                  split_ifs with hr
                  · exact (min_eq_left (Fin.le_def.mpr (Nat.le_of_lt hr))).symm
                  · exact (min_eq_right (Fin.le_def.mpr (Nat.le_of_not_lt hr))).symm
                simp only [R, hmin, mul_assoc]
        · rw [Set.indicator_of_notMem hc]
          have hempty : (fun y : Fin n → ℝ ↦ (y, c_init)) ⁻¹' A = ∅ := by
            ext y; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]; intro hy
            let c : Fin (m + 1) → (Fin n → ℝ) := e.symm (y, c_init)
            have hc_good : c ∈ goodCols n u' k (m + 1) hm := hy
            have hc_cast : (fun r : Fin m ↦ c r.castSucc) = c_init := by ext r j; simp [c, e]
            refine hc ⟨?_, fun j i hij ↦ ?_, fun j ↦ ?_⟩
            · convert hc_good.1.comp Fin.castSucc (Fin.castSucc_injective m) using 1
              ext r i; simp [colVecPi, ← hc_cast]
            · have h1 := hc_good.2.1 j.castSucc i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
              rw [gramSchmidtNormed_castSucc, hc_cast] at h1
              simpa [colVecPi, congr_fun hc_cast j] using h1
            · have h2 := hc_good.2.2 j.castSucc; rwa [gramSchmidt_castSucc, hc_cast] at h2
          rw [hempty, measure_empty]
      rw [hvol_eq]
      calc ∫⁻ c_init, volume ((fun y ↦ (y, c_init)) ⁻¹' A) ∂volume
          ≤ ∫⁻ c_init, (goodCols n u' k m hm'.le).indicator (fun _ ↦ M) c_init ∂volume :=
            lintegral_mono hslice
        _ = M * volume (goodCols n u' k m hm'.le) := by
            rw [lintegral_indicator (measurableSet_goodCols n u' k m hm'.le), setLIntegral_const]
        _ ≤ M * ∏ j : Fin m, ∏ r : Fin n,
              ENNReal.ofReal (2 * u' * (2 : ℝ) ^ (k (min r ⟨j.1, by omega⟩) + 1)) := by
            gcongr; exact volume_goodCols_le n u' k m hm'.le
        _ = ∏ j : Fin (m + 1), ∏ r : Fin n,
              ENNReal.ofReal (2 * u' * (2 : ℝ) ^ (k (min r ⟨j.1, by omega⟩) + 1)) := by
            rw [Fin.prod_univ_castSucc, mul_comm]; rfl

private theorem sum_min_eq_weighted : ∀ (n : ℕ) (k : Fin n → ℤ),
    ∑ j : Fin n, ∑ r : Fin n, k (min r j) =
      ∑ m : Fin n, (2 * (n : ℤ) - 1 - 2 * (m.1 : ℤ)) * k m
  | 0, _ => by simp
  | n + 1, k => by
    have hmin_succ : ∀ r j : Fin n, min r.succ j.succ = (min r j).succ := fun r j ↦
      (Fin.strictMono_succ.monotone.map_min).symm
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have hfirst : ∑ r : Fin n, k (min r.succ 0) = (n : ℤ) * k 0 := by simp
    have hrest : ∑ j : Fin n, ∑ r : Fin (n + 1), k (min r j.succ) =
        (n : ℤ) * k 0 + ∑ j : Fin n, ∑ r : Fin n, k (min r j).succ := by
      simp_rw [Fin.sum_univ_succ, min_eq_left (Fin.zero_le _), hmin_succ]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [min_self, hfirst, hrest, sum_min_eq_weighted n (fun i ↦ k i.succ)]
    conv_rhs => rw [Fin.sum_univ_succ]
    have htail : ∑ m : Fin n, (2 * (n : ℤ) - 1 - 2 * (m.1 : ℤ)) * k m.succ =
        ∑ m : Fin n, (2 * ((n + 1 : ℕ) : ℤ) - 1 - 2 * ((m.succ).1 : ℤ)) * k m.succ :=
      Finset.sum_congr rfl fun m _ ↦ by simp only [Fin.val_succ]; push_cast; ring
    rw [htail]; simp only [Fin.val_zero]; push_cast; ring

private theorem abel_weighted_sum (n : ℕ) (k : Fin n → ℤ) :
    ∑ m : Fin n, (2 * (n : ℤ) - 1 - 2 * (m.1 : ℤ)) * k m =
      (n : ℤ) * (∑ m : Fin n, k m) +
        ∑ r : Fin (n - 1),
          ((r.1 + 1 : ℤ) * ((n : ℤ) - 1 - (r.1 : ℤ))) *
            (k ⟨r.1, by omega⟩ - k ⟨r.1 + 1, by omega⟩) := by
  cases n with
  | zero => simp
  | succ m =>
    have h1 : ∑ r : Fin (m + 1), ((r.1 + 1 : ℤ) * ((m : ℤ) - (r.1 : ℤ))) * k r =
        ∑ r : Fin m, ((r.1 + 1 : ℤ) * ((m : ℤ) - (r.1 : ℤ))) * k r.castSucc := by
      rw [Fin.sum_univ_castSucc]; simp
    have h2 : ∑ r : Fin (m + 1), ((r.1 : ℤ) * ((m : ℤ) - ((r.1 : ℤ) - 1))) * k r =
        ∑ r : Fin m, ((r.1 + 1 : ℤ) * ((m : ℤ) - (r.1 : ℤ))) * k r.succ := by
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, CharP.cast_eq_zero, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun r _ ↦ by simp only [Fin.val_succ]; push_cast; ring
    have hRHS : ∑ r : Fin m,
          ((r.1 + 1 : ℤ) * (((m + 1 : ℕ) : ℤ) - 1 - (r.1 : ℤ))) *
            (k ⟨r.1, by omega⟩ - k ⟨r.1 + 1, by omega⟩) =
        ∑ r : Fin m, ((r.1 + 1 : ℤ) * ((m : ℤ) - (r.1 : ℤ))) * k r.castSucc -
        ∑ r : Fin m, ((r.1 + 1 : ℤ) * ((m : ℤ) - (r.1 : ℤ))) * k r.succ := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by
        change ((r.1 + 1 : ℤ) * (((m + 1 : ℕ) : ℤ) - 1 - (r.1 : ℤ))) *
          (k r.castSucc - k r.succ) = _
        push_cast; ring
    refine Eq.trans ?_ (congr_arg (((m + 1 : ℕ) : ℤ) * (∑ r : Fin (m + 1), k r) + ·) hRHS.symm)
    rw [← h1, ← h2, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by push_cast; ring

private theorem two_zpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (2 : ℝ) ^ (∑ i ∈ s, f i) = ∏ i ∈ s, (2 : ℝ) ^ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ih]

private theorem tsum_inv_two_pow_prod (d : ℕ) :
    (∑' p : ℕ × (Fin d → ℕ),
      ((2 : ℝ≥0∞)⁻¹ ^ p.1) * ∏ r : Fin d, ((2 : ℝ≥0∞)⁻¹ ^ (p.2 r))) < ⊤ := by
  have hgeom : (∑' m : ℕ, ((2 : ℝ≥0∞)⁻¹ ^ m)) = 2 := by
    rw [ENNReal.tsum_geometric, ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero)
      (by rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]), inv_inv]
  have hpi : ∀ (k : ℕ),
      (∑' f : Fin k → ℕ, ∏ r : Fin k, ((2 : ℝ≥0∞)⁻¹ ^ (f r))) = (2 : ℝ≥0∞) ^ k := fun k ↦ by
    induction k with
    | zero => rw [pow_zero, tsum_fintype]; simp
    | succ k ih =>
      let e : ℕ × (Fin k → ℕ) ≃ (Fin (k + 1) → ℕ) := Fin.consEquiv (fun _ : Fin (k + 1) ↦ ℕ)
      rw [← e.tsum_eq]
      simp_rw [show ∀ p : ℕ × (Fin k → ℕ),
          ∏ r : Fin (k + 1), (2 : ℝ≥0∞)⁻¹ ^ (e p r) =
            ((2 : ℝ≥0∞)⁻¹ ^ p.1) * ∏ r : Fin k, ((2 : ℝ≥0∞)⁻¹ ^ (p.2 r)) from fun p ↦ by
        rw [Fin.prod_univ_succ]; simp [e]]
      rw [tsum_prod']; simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right, hgeom, ih, pow_succ']
  rw [tsum_prod']; simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right, hgeom, hpi d]
  exact ENNReal.mul_lt_top ENNReal.ofNat_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)

private theorem exists_two_zpow_bracket {x : ℝ} (hx : 0 < x) :
    ∃ z : ℤ, (2 : ℝ) ^ z ≤ x ∧ x < (2 : ℝ) ^ (z + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let z : ℤ := Int.floor (Real.log x / Real.log 2)
  refine ⟨z, ?_, ?_⟩
  · have h1 : (z : ℝ) * Real.log 2 ≤ Real.log x := (le_div_iff₀ hlog2).mp (Int.floor_le _)
    rw [← Real.rpow_intCast 2 z, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log hx]
    exact Real.exp_le_exp.mpr (by linarith)
  · have h2 : Real.log x < ((z : ℝ) + 1) * Real.log 2 :=
      (div_lt_iff₀ hlog2).mp (Int.lt_floor_add_one _)
    rw [← Real.rpow_intCast 2 (z + 1), Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log hx]
    exact Real.exp_lt_exp.mpr (by push_cast; linarith)

private theorem dyadic_valid_injective {n : ℕ} (hn_pos : 0 < n) (c : ℤ) :
    Function.Injective (fun k : {k : Fin n → ℤ // ∑ m : Fin n, k m ≤ 0 ∧
        ∀ r : Fin (n - 1), k ⟨r.1, by omega⟩ - k ⟨r.1 + 1, by omega⟩ ≤ c} ↦
      ((-(∑ m : Fin n, k.1 m)).toNat,
        fun r : Fin (n - 1) ↦ (c - (k.1 ⟨r.1, by omega⟩ - k.1 ⟨r.1 + 1, by omega⟩)).toNat)) := by
  intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hEq
  have hsum_eq : ∑ m : Fin n, k₁ m = ∑ m : Fin n, k₂ m := by
    have h2 := congr_arg (Nat.cast (R := ℤ)) (congr_arg Prod.fst hEq)
    rw [Int.toNat_of_nonneg (neg_nonneg.mpr hk₁.1),
      Int.toNat_of_nonneg (neg_nonneg.mpr hk₂.1)] at h2; omega
  have hdiff_eq : ∀ r : Fin (n - 1),
      k₁ ⟨r.1, by omega⟩ - k₁ ⟨r.1 + 1, by omega⟩ =
        k₂ ⟨r.1, by omega⟩ - k₂ ⟨r.1 + 1, by omega⟩ := fun r ↦ by
    have h2 := congr_arg (Nat.cast (R := ℤ)) (congr_fun (congr_arg Prod.snd hEq) r)
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hk₁.2 r)),
      Int.toNat_of_nonneg (sub_nonneg.mpr (hk₂.2 r))] at h2; omega
  have hconst : ∀ m : ℕ, (hm : m < n) →
      k₁ ⟨m, hm⟩ - k₂ ⟨m, hm⟩ = k₁ ⟨0, hn_pos⟩ - k₂ ⟨0, hn_pos⟩ := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; have hd := hdiff_eq ⟨m, by omega⟩; dsimp only at hd; have := ih (by omega); omega
  have hsum_diff : (n : ℤ) * (k₁ ⟨0, hn_pos⟩ - k₂ ⟨0, hn_pos⟩) = 0 := by
    have h1 : (n : ℤ) * (k₁ ⟨0, hn_pos⟩ - k₂ ⟨0, hn_pos⟩) =
        ∑ _m : Fin n, (k₁ ⟨0, hn_pos⟩ - k₂ ⟨0, hn_pos⟩) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h1, Finset.sum_congr rfl fun m _ ↦ (hconst m.1 m.2).symm, Finset.sum_sub_distrib, hsum_eq,
      sub_self]
  have h0 : k₁ ⟨0, hn_pos⟩ - k₂ ⟨0, hn_pos⟩ = 0 :=
    (mul_eq_zero.mp hsum_diff).resolve_left (Nat.cast_ne_zero.mpr hn_pos.ne')
  exact Subtype.ext (funext fun m ↦ sub_eq_zero.mp ((hconst m.1 m.2).trans h0))

/-- **Finite Haar measure of Siegel sets.** For every `n : ℕ`, `t > 0`, `u : ℝ`, and any left Haar
measure `μ` on `SL (Fin n) ℝ`, the Siegel set `siegelSet n t u` has finite `μ`-measure. -/
theorem measure_siegelSet_lt_top (n : ℕ) {t u : ℝ} (ht : 0 < t)
    [MeasurableSpace (SpecialLinearGroup (Fin n) ℝ)] [BorelSpace (SpecialLinearGroup (Fin n) ℝ)]
    (μ : Measure (SpecialLinearGroup (Fin n) ℝ)) [μ.IsHaarMeasure] :
    μ (siegelSet n t u) < ⊤ := by
  have : LocallyCompactSpace (SpecialLinearGroup (Fin n) ℝ) := locallyCompactSpace_sl n
  have : SecondCountableTopology (SpecialLinearGroup (Fin n) ℝ) := secondCountableTopology_sl n
  by_cases hn : n ≤ 1
  · have : Subsingleton (SpecialLinearGroup (Fin n) ℝ) := ⟨fun a b ↦ by
      ext i j; interval_cases n
      · exact Fin.elim0 i
      · rw [Fin.eq_zero i, Fin.eq_zero j]
        have ha := a.prop; have hb :=
          b.prop; rw [Matrix.det_fin_one] at ha hb; exact ha.trans hb.symm⟩
    have : CompactSpace (SpecialLinearGroup (Fin n) ℝ) := Finite.compactSpace
    exact (measure_mono (Set.subset_univ _)).trans_lt isCompact_univ.measure_lt_top
  · have hn_pos : 0 < n := by omega
    have : (coneHaarMeasure n).IsHaarMeasure := isHaarMeasure_coneHaarMeasure n
    rw [isMulLeftInvariant_eq_smul_of_regular μ (coneHaarMeasure n), smul_apply, ENNReal.smul_def,
      smul_eq_mul]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    simp only [coneHaarMeasure, hn_pos.ne', ↓reduceIte]
    rw [Measure.map_apply (measurable_normalizeDet n) (measurableSet_siegelSet n t u),
      Measure.restrict_apply ((measurable_normalizeDet n) (measurableSet_siegelSet n t u))]
    let u' : ℝ := max u 1
    have hu'_ge1 : 1 ≤ u' := le_max_right u 1
    have hu'_nonneg : 0 ≤ u' := zero_le_one.trans hu'_ge1
    let c : ℤ := (Nat.ceil (2 * t) : ℤ)
    have hc_bound : 2 * t ≤ (2 : ℝ) ^ c := by
      have h2 : (Nat.ceil (2 * t) : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil (2 * t)) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := Nat.ceil (2 * t))).le
      simpa [c] using (Nat.le_ceil (2 * t)).trans h2
    let Valid : Set (Fin n → ℤ) := {k | ∑ m : Fin n, k m ≤ 0 ∧
      ∀ r : Fin (n - 1), k ⟨r.1, by omega⟩ - k ⟨r.1 + 1, by omega⟩ ≤ c}
    have hcover : normalizeDet n ⁻¹' siegelSet n t u ∩ posDetCone n ⊆
        ⋃ k : Valid, Matrix.transpose ⁻¹' goodCols n u' k.1 n le_rfl := by
      intro X ⟨hXS, hXpos, hXle⟩
      let gX : GL (Fin n) ℝ := Matrix.nonsingInvUnit X (isUnit_iff_ne_zero.mpr hXpos.ne')
      let r : ℝ := X.det ^ ((n : ℝ)⁻¹); have hr_pos : 0 < r := Real.rpow_pos_of_pos hXpos _
      let g₀ : SpecialLinearGroup (Fin n) ℝ := normalizeDet n X
      have hXS' : g₀ ∈ siegelSet n t u := hXS
      rw [mem_siegelSet_iff, GeneralLinearGroup.mem_siegelSet_iff] at hXS'
      have hgX_eq : gX = GeneralLinearGroup.scalar (Fin n) (Units.mk0 r hr_pos.ne') * g₀.toGL := by
        ext i j; change X i j = ((Matrix.scalar (Fin n) r * (g₀ : Matrix (Fin n) (Fin n) ℝ)) i j)
        rw [Matrix.scalar_apply, Matrix.diagonal_mul, coe_normalizeDet_of_pos hn_pos hXpos]
        simp only [Matrix.smul_apply, smul_eq_mul, r]
        rw [← mul_assoc, ← Real.rpow_add hXpos, add_neg_cancel, Real.rpow_zero, one_mul]
      obtain ⟨_, hA_eq, hN_eq⟩ := GeneralLinearGroup.iwasawa_posScalar_mul hr_pos g₀.toGL
      rw [← hgX_eq] at hA_eq hN_eq
      let b : Fin n → ℝ := GeneralLinearGroup.iwasawaA gX
      have hb_pos : ∀ i : Fin n, 0 < b i := GeneralLinearGroup.iwasawaA_pos gX
      have hb_prod : ∏ i : Fin n, b i ≤ 1 := by
        have h1 : ∏ i : Fin n, b i =
          r ^ n * ∏ i : Fin n, GeneralLinearGroup.iwasawaA g₀.toGL i := by
          simp only [b, hA_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
        rw [h1, prod_iwasawaA_eq_one g₀, mul_one, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le,
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne'), Real.rpow_one]; exact hXle
      choose k hk_lo hk_hi using fun i ↦ exists_two_zpow_bracket (hb_pos i)
      have hk_valid : k ∈ Valid := by
        refine ⟨(zpow_le_zpow_iff_right₀ (a := (2 : ℝ)) one_lt_two).mp ?_, fun r ↦ ?_⟩
        · rw [zpow_zero, two_zpow_sum]
          exact (Finset.prod_le_prod₀ (fun _ _ ↦ zpow_nonneg zero_le_two _)
            fun m _ ↦ hk_lo m).trans hb_prod
        · have hb_s : b ⟨r.1, by omega⟩ ≤ t * b ⟨r.1 + 1, by omega⟩ := by
            simp only [b, hA_eq]; nlinarith [hr_pos, hXS'.1 r]
          have hlt : (2 : ℝ) ^ (k ⟨r.1, by omega⟩) < (2 : ℝ) ^ (c + k ⟨r.1 + 1, by omega⟩) :=
            calc (2 : ℝ) ^ (k ⟨r.1, by omega⟩) ≤ b ⟨r.1, by omega⟩ := hk_lo _
              _ ≤ t * b ⟨r.1 + 1, by omega⟩ := hb_s
              _ < t * (2 : ℝ) ^ (k ⟨r.1 + 1, by omega⟩ + 1) := mul_lt_mul_of_pos_left (hk_hi _) ht
              _ = (2 * t) * (2 : ℝ) ^ (k ⟨r.1 + 1, by omega⟩) := by
                  rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
              _ ≤ (2 : ℝ) ^ c * (2 : ℝ) ^ (k ⟨r.1 + 1, by omega⟩) :=
                  mul_le_mul_of_nonneg_right hc_bound (zpow_nonneg zero_le_two _)
              _ = (2 : ℝ) ^ (c + k ⟨r.1 + 1, by omega⟩) :=
                  (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _).symm
          have hlt' := (zpow_lt_zpow_iff_right₀ one_lt_two).mp hlt; omega
      refine Set.mem_iUnion.mpr ⟨⟨k, hk_valid⟩, ?_⟩
      let cols : Fin n → (Fin n → ℝ) := fun j i ↦ X i j
      change cols ∈ goodCols n u' k n le_rfl
      have hli : LinearIndependent ℝ (colVecPi cols) := Fintype.linearIndependent_iff.mpr
        fun v hv ↦ by
          have hmv : X.mulVec v = 0 := by
            ext i; simpa [colVecPi, cols, Matrix.mulVec, dotProduct, mul_comm] using
              congr_arg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) hv
          have h1 := congr_arg ((gX⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).mulVec hmv
          have hinvX : ((gX⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * X = 1 := gX.inv_mul
          rw [Matrix.mulVec_mulVec, hinvX, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
          exact fun i ↦ congr_fun h1 i
      refine ⟨hli, fun j i hij ↦ ?_, fun j ↦ ?_⟩
      · have hKt := congr_arg (fun M : Matrix (Fin n) (Fin n) ℝ ↦
            ((GeneralLinearGroup.iwasawaK gX : Matrix (Fin n) (Fin n) ℝ)ᵀ * M) i j)
          (GeneralLinearGroup.iwasawaK_mul_iwasawaA_mul_iwasawaN gX)
        have hKtK : (GeneralLinearGroup.iwasawaK gX : Matrix (Fin n) (Fin n) ℝ)ᵀ *
            (GeneralLinearGroup.iwasawaK gX : Matrix (Fin n) (Fin n) ℝ) = 1 := by
          have h := (Matrix.mem_unitaryGroup_iff').mp
            (GeneralLinearGroup.iwasawaK_mem_orthogonalGroup gX)
          rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hKtK, Matrix.one_mul,
          Matrix.diagonal_mul] at hKt
        have hinner_eq : inner ℝ (InnerProductSpace.gramSchmidtNormed ℝ (colVecPi cols) i)
            (colVecPi cols j) =
              b i * (GeneralLinearGroup.iwasawaN gX : Matrix (Fin n) (Fin n) ℝ) i j := by
          rw [show b i * (GeneralLinearGroup.iwasawaN gX : Matrix (Fin n) (Fin n) ℝ) i j =
            ((GeneralLinearGroup.iwasawaK gX : Matrix (Fin n) (Fin n) ℝ)ᵀ *
              (gX : Matrix (Fin n) (Fin n) ℝ)) i j from hKt, Matrix.mul_apply, PiLp.inner_apply]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Matrix.transpose_apply, GeneralLinearGroup.iwasawaK_apply]; exact mul_comm _ _
        rw [hinner_eq, abs_mul, abs_of_pos (hb_pos i), hN_eq, mul_comm u']
        exact mul_le_mul (hk_hi i).le ((hXS'.2 i j hij).trans (le_max_left u 1)) (abs_nonneg _)
          (zpow_nonneg zero_le_two _)
      · rw [show ‖InnerProductSpace.gramSchmidt ℝ (colVecPi cols) j‖ = b j by
          rw [show b j = GeneralLinearGroup.iwasawaA gX j from rfl,
            GeneralLinearGroup.iwasawaA_def]; rfl]
        exact (hk_hi j).le.trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right hu'_ge1 (zpow_nonneg zero_le_two _))
    let C₀ : ℤ := ∑ r : Fin (n - 1), ((r.1 + 1 : ℤ) * ((n : ℤ) - 1 - (r.1 : ℤ))) * c
    let Φ : Valid → ℕ × (Fin (n - 1) → ℕ) := fun k ↦
      ((-(∑ m : Fin n, k.1 m)).toNat,
        fun r ↦ (c - (k.1 ⟨r.1, by omega⟩ - k.1 ⟨r.1 + 1, by omega⟩)).toNat)
    let Kconst : ℝ≥0∞ := ENNReal.ofReal ((4 * u') ^ (n * n) * (2 : ℝ) ^ C₀)
    let g : ℕ × (Fin (n - 1) → ℕ) → ℝ≥0∞ := fun p ↦
      ((2 : ℝ≥0∞)⁻¹ ^ p.1) * ∏ r : Fin (n - 1), ((2 : ℝ≥0∞)⁻¹ ^ (p.2 r))
    have hterm_le : ∀ k : Valid,
        matVol n (Matrix.transpose ⁻¹' goodCols n u' k.1 n le_rfl) ≤ Kconst * g (Φ k) := fun k ↦ by
      rw [(measurePreserving_transpose n).measure_preimage
        (measurableSet_goodCols n u' k.1 n le_rfl).nullMeasurableSet]
      have hprod_eq : (∏ j : Fin n, ∏ r : Fin n,
          ENNReal.ofReal (2 * u' * (2 : ℝ) ^ (k.1 (min r j) + 1))) =
          ENNReal.ofReal ((4 * u') ^ (n * n) *
            (2 : ℝ) ^ (∑ j : Fin n, ∑ r : Fin n, k.1 (min r j))) := by
        simp_rw [(ENNReal.ofReal_prod_of_nonneg fun r _ ↦
          mul_nonneg (mul_nonneg zero_le_two hu'_nonneg) (zpow_nonneg zero_le_two _)).symm]
        rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ Finset.prod_nonneg fun r _ ↦
          mul_nonneg (mul_nonneg zero_le_two hu'_nonneg) (zpow_nonneg zero_le_two _)]
        congr 1
        have hstep : ∀ j : Fin n, ∏ r : Fin n, (2 * u' * (2 : ℝ) ^ (k.1 (min r j) + 1)) =
            (4 * u') ^ n * (2 : ℝ) ^ (∑ r : Fin n, k.1 (min r j)) := fun j ↦ by
          simp_rw [show ∀ r : Fin n, 2 * u' * (2 : ℝ) ^ (k.1 (min r j) + 1) =
              (4 * u') * (2 : ℝ) ^ (k.1 (min r j)) from fun r ↦ by
            rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring, Finset.prod_mul_distrib,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← mul_pow, two_zpow_sum]
        simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← pow_mul]; rw [two_zpow_sum]
      have hexp_le : (∑ j : Fin n, ∑ r : Fin n, k.1 (min r j)) ≤
          C₀ - ((Φ k).1 : ℤ) - ∑ r : Fin (n - 1), ((Φ k).2 r : ℤ) := by
        rw [sum_min_eq_weighted, abel_weighted_sum]
        have hs_eq : ((Φ k).1 : ℤ) = -(∑ m : Fin n, k.1 m) :=
          Int.toNat_of_nonneg (neg_nonneg.mpr k.2.1)
        have h1 : (n : ℤ) * (∑ m : Fin n, k.1 m) ≤ -((Φ k).1 : ℤ) := by
          rw [hs_eq, neg_neg]
          have : (1 : ℤ) ≤ (n : ℤ) := by omega
          nlinarith [k.2.1]
        have h2 : ∑ r : Fin (n - 1), ((r.1 + 1 : ℤ) * ((n : ℤ) - 1 - (r.1 : ℤ))) *
            (k.1 ⟨r.1, by omega⟩ - k.1 ⟨r.1 + 1, by omega⟩) ≤
            C₀ - ∑ r : Fin (n - 1), ((Φ k).2 r : ℤ) := by
          simp only [C₀, ← Finset.sum_sub_distrib]
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hr_w : (1 : ℤ) ≤ (r.1 + 1 : ℤ) * ((n : ℤ) - 1 - (r.1 : ℤ)) := by
            have : (1 : ℤ) ≤ (r.1 : ℤ) + 1 := by omega
            have : (1 : ℤ) ≤ (n : ℤ) - 1 - (r.1 : ℤ) := by omega
            nlinarith
          have hd_eq : ((Φ k).2 r : ℤ) = c - (k.1 ⟨r.1, by omega⟩ - k.1 ⟨r.1 + 1, by omega⟩) :=
            Int.toNat_of_nonneg (sub_nonneg.mpr (k.2.2 r))
          rw [hd_eq]; nlinarith [sub_nonneg.mpr (k.2.2 r)]
        linarith
      have hpow_le : (2 : ℝ) ^ (∑ j : Fin n, ∑ r : Fin n, k.1 (min r j)) ≤
          (2 : ℝ) ^ C₀ * ((2 : ℝ)⁻¹ ^ (Φ k).1 * ∏ r : Fin (n - 1), (2 : ℝ)⁻¹ ^ ((Φ k).2 r)) :=
        calc (2 : ℝ) ^ (∑ j : Fin n, ∑ r : Fin n, k.1 (min r j))
            ≤ (2 : ℝ) ^ (C₀ - ((Φ k).1 : ℤ) - ∑ r : Fin (n - 1), ((Φ k).2 r : ℤ)) :=
              (zpow_le_zpow_iff_right₀ one_lt_two).mpr hexp_le
          _ = (2 : ℝ) ^ C₀ * ((2 : ℝ) ^ (-((Φ k).1 : ℤ)) *
                (2 : ℝ) ^ (-(∑ r : Fin (n - 1), ((Φ k).2 r : ℤ)))) := by
              rw [sub_eq_add_neg, sub_eq_add_neg, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
                zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc]
          _ = (2 : ℝ) ^ C₀ * ((2 : ℝ)⁻¹ ^ (Φ k).1 *
                ∏ r : Fin (n - 1), (2 : ℝ)⁻¹ ^ ((Φ k).2 r)) := by
              congr 1; congr 1
              · rw [_root_.zpow_neg, zpow_natCast, inv_pow]
              · rw [← Finset.sum_neg_distrib, two_zpow_sum]
                exact Finset.prod_congr rfl fun r _ ↦ by rw [_root_.zpow_neg, zpow_natCast, inv_pow]
      calc matVol n (goodCols n u' k.1 n le_rfl)
          ≤ ENNReal.ofReal ((4 * u') ^ (n * n) *
              (2 : ℝ) ^ (∑ j : Fin n, ∑ r : Fin n, k.1 (min r j))) :=
            hprod_eq ▸ volume_goodCols_le n u' k.1 n le_rfl
        _ ≤ ENNReal.ofReal ((4 * u') ^ (n * n) * ((2 : ℝ) ^ C₀ * ((2 : ℝ)⁻¹ ^ (Φ k).1 *
              ∏ r : Fin (n - 1), (2 : ℝ)⁻¹ ^ ((Φ k).2 r)))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow_le
              (pow_nonneg (mul_nonneg (by norm_num) hu'_nonneg) _))
        _ = Kconst * g (Φ k) := by
            rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg
              (pow_nonneg (mul_nonneg (by norm_num) hu'_nonneg) _) (zpow_nonneg zero_le_two _))]
            congr 1
            have hinv2 : ENNReal.ofReal (2 : ℝ)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
              rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
            rw [ENNReal.ofReal_mul (pow_nonneg (by norm_num) _),
              ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹), hinv2,
              ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ pow_nonneg (by norm_num) _)]
            congr 1; exact Finset.prod_congr rfl fun r _ ↦ by
              rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹), hinv2]
    have hsum_lt_top :
        (∑' k : Valid, matVol n (Matrix.transpose ⁻¹' goodCols n u' k.1 n le_rfl)) < ⊤ :=
      calc (∑' k : Valid, matVol n (Matrix.transpose ⁻¹' goodCols n u' k.1 n le_rfl))
          ≤ ∑' k : Valid, Kconst * g (Φ k) := tsum_le_tsum hterm_le
        _ = Kconst * ∑' k : Valid, g (Φ k) := ENNReal.tsum_mul_left
        _ ≤ Kconst * ∑' p : ℕ × (Fin (n - 1) → ℕ), g p := by
            gcongr; exact tsum_comp_le_tsum_of_injective (dyadic_valid_injective hn_pos c) g
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tsum_inv_two_pow_prod (n - 1))
    exact ((measure_mono hcover).trans (measure_iUnion_le _)).trans_lt hsum_lt_top

/-! ## Section 3: Unconditional Borel–Harish-Chandra for `SL_n` and Mahler–Godement Criterion -/

/-- The covolume of `SL (Fin n) ℤ` in `SL (Fin n) ℝ` is bounded above by the measure of any
covering Siegel set (`2 / √3 ≤ t`, `1 / 2 ≤ u`). -/
theorem covolume_range_map_intCast_le_siegelSet (n : ℕ) {t u : ℝ} (ht : 2 / Real.sqrt 3 ≤ t)
    (hu : 1 / 2 ≤ u) [MeasurableSpace (SpecialLinearGroup (Fin n) ℝ)]
    [BorelSpace (SpecialLinearGroup (Fin n) ℝ)]
    (μ : Measure (SpecialLinearGroup (Fin n) ℝ)) [μ.IsHaarMeasure] :
    covolume (map (Int.castRingHom ℝ) :
      SpecialLinearGroup (Fin n) ℤ →* SpecialLinearGroup (Fin n) ℝ).range
      (SpecialLinearGroup (Fin n) ℝ) μ ≤ μ (siegelSet n t u) := by
  have : LocallyCompactSpace (SpecialLinearGroup (Fin n) ℝ) := locallyCompactSpace_sl n
  have : SecondCountableTopology (SpecialLinearGroup (Fin n) ℝ) := secondCountableTopology_sl n
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_isHaarMeasure n μ
  exact Subgroup.covolume_le_of_mul_coe_eq_univ _ μ (siegelSet_mul_int_eq_univ n ht hu)

/-- **Unconditional Borel–Harish-Chandra theorem for `SL_n(ℤ)`.** For every `n : ℕ` and every left
Haar measure `μ` on `SL (Fin n) ℝ`, the integer unimodular group `SL (Fin n) ℤ` is a lattice. -/
theorem isLattice_range_map_intCast_unconditional (n : ℕ)
    [MeasurableSpace (SpecialLinearGroup (Fin n) ℝ)] [BorelSpace (SpecialLinearGroup (Fin n) ℝ)]
    (μ : Measure (SpecialLinearGroup (Fin n) ℝ)) [μ.IsHaarMeasure] :
    (map (Int.castRingHom ℝ) :
      SpecialLinearGroup (Fin n) ℤ →* SpecialLinearGroup (Fin n) ℝ).range.IsLattice μ := by
  have : LocallyCompactSpace (SpecialLinearGroup (Fin n) ℝ) := locallyCompactSpace_sl n
  have : SecondCountableTopology (SpecialLinearGroup (Fin n) ℝ) := secondCountableTopology_sl n
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_isHaarMeasure n μ
  have ht : 2 / Real.sqrt 3 ≤ (2 : ℝ) :=
    div_le_self zero_le_two (Real.one_le_sqrt.mpr (by norm_num))
  exact Subgroup.isLattice_of_mul_coe_eq_univ_measure_lt_top _ μ
    (siegelSet_mul_int_eq_univ n ht le_rfl) (measure_siegelSet_lt_top n zero_lt_two μ)

/-- **Unconditional Borel–Harish-Chandra theorem for arithmetic subgroups of `SL_n(ℝ)`.** Every
arithmetic subgroup `Γ ≤ SL (Fin n) ℝ` is a lattice with respect to every left Haar measure `μ`. -/
theorem isLattice_of_isArithmeticSubgroup_unconditional {n : ℕ}
    (Γ : Subgroup (SpecialLinearGroup (Fin n) ℝ)) [IsArithmeticSubgroup Γ]
    [MeasurableSpace (SpecialLinearGroup (Fin n) ℝ)] [BorelSpace (SpecialLinearGroup (Fin n) ℝ)]
    (μ : Measure (SpecialLinearGroup (Fin n) ℝ)) [μ.IsHaarMeasure] : Γ.IsLattice μ := by
  have : SecondCountableTopology (SpecialLinearGroup (Fin n) ℝ) := secondCountableTopology_sl n
  exact ((IsArithmeticSubgroup.is_commensurable (Γ := Γ)).isLattice_iff μ).mpr
    (isLattice_range_map_intCast_unconditional n μ)

/-- **Mahler–Godement cocompactness criterion for closed subgroups of `SL_n(ℝ)`.** Let
`H ≤ SL (Fin n) ℝ` be a closed subgroup and `Γ_ℤ` the image of `SL (Fin n) ℤ`. Then
`Γ_ℤ.subgroupOf H` is a uniform lattice in `H` if and only if `H · Γ_ℤ` is closed in
`SL (Fin n) ℝ` and nonzero integer vectors have uniformly bounded-below Euclidean norms under
`H`. -/
theorem isUniformLattice_int_subgroupOf_iff_isClosed_mul_and_mahler {n : ℕ}
    (H : Subgroup (SpecialLinearGroup (Fin n) ℝ))
    (hH : IsClosed (H : Set (SpecialLinearGroup (Fin n) ℝ))) :
    ((map (Int.castRingHom ℝ) : SpecialLinearGroup (Fin n) ℤ →*
      SpecialLinearGroup (Fin n) ℝ).range.subgroupOf H).IsUniformLattice ↔
      IsClosed ((H : Set (SpecialLinearGroup (Fin n) ℝ)) *
        (((map (Int.castRingHom ℝ) :
          SpecialLinearGroup (Fin n) ℤ →* SpecialLinearGroup (Fin n) ℝ).range) :
            Set (SpecialLinearGroup (Fin n) ℝ))) ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ h ∈ H, ∀ v : Fin n → ℤ, v ≠ 0 →
        ε ≤ ‖WithLp.toLp 2 ((h : Matrix (Fin n) (Fin n) ℝ).mulVec (fun i ↦ (v i : ℝ)))‖) := by
  let Γ : Subgroup (SpecialLinearGroup (Fin n) ℝ) :=
    (map (Int.castRingHom ℝ) : SpecialLinearGroup (Fin n) ℤ →* SpecialLinearGroup (Fin n) ℝ).range
  have : LocallyCompactSpace (SpecialLinearGroup (Fin n) ℝ) := locallyCompactSpace_sl n
  have : SecondCountableTopology (SpecialLinearGroup (Fin n) ℝ) := secondCountableTopology_sl n
  have : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hdisc_sub : DiscreteTopology (Γ.subgroupOf H) := by
    let f : Γ.subgroupOf H → Γ := fun x ↦ ⟨(x.1 : SpecialLinearGroup (Fin n) ℝ), x.2⟩
    have hf_inj : Function.Injective f := fun a b hab ↦
      Subtype.ext (Subtype.ext (congr_arg (fun z : Γ ↦ (z : SpecialLinearGroup (Fin n) ℝ)) hab))
    exact discreteTopology_iff_forall_isOpen.mpr fun s ↦ by
      rw [← hf_inj.preimage_image s]
      exact (isOpen_discrete _).preimage
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  constructor
  · intro hU
    obtain ⟨K_H, hK_H_comp, hK_H_univ⟩ :=
      Subgroup.IsCocompact.exists_isCompact_mul_eq_univ (Γ.subgroupOf H)
    let K : Set (SpecialLinearGroup (Fin n) ℝ) := Subtype.val '' K_H
    have hK_comp : IsCompact K := hK_H_comp.image continuous_subtype_val
    have hH_sub : (H : Set (SpecialLinearGroup (Fin n) ℝ)) ⊆ K * (Γ : Set _) := fun g hg ↦ by
      obtain ⟨k, hk, γ, hγ, hkg⟩ := Set.mem_mul.mp (hK_H_univ ▸ Set.mem_univ (⟨g, hg⟩ : H))
      exact ⟨(k : SpecialLinearGroup (Fin n) ℝ), ⟨k, hk, rfl⟩,
        (γ : SpecialLinearGroup (Fin n) ℝ), hγ, congr_arg Subtype.val hkg⟩
    have hHΓ_eq : (H : Set (SpecialLinearGroup (Fin n) ℝ)) * (Γ : Set _) = K * (Γ : Set _) :=
      Set.Subset.antisymm
        ((Set.mul_subset_mul_right hH_sub).trans (by
          rw [mul_assoc]
          exact Set.mul_subset_mul_left (by rintro _ ⟨a, ha, b, hb, rfl⟩; exact Γ.mul_mem ha hb)))
        (Set.mul_subset_mul_right (by rintro _ ⟨k, _, rfl⟩; exact k.2))
    have hΓ_closed : IsClosed (Γ : Set (SpecialLinearGroup (Fin n) ℝ)) :=
      Subgroup.isClosed_of_discreteTopology
    exact ⟨hHΓ_eq ▸ Subgroup.isClosed_mul_of_isCompact_isClosed hK_comp hΓ_closed,
      mahler_of_subset_isCompact_mul_int hK_comp hH_sub⟩
  · rintro ⟨hHΓ_closed, hmahler⟩
    obtain ⟨K, hK_comp, hH_sub⟩ := exists_isCompact_mul_int_of_mahler hmahler
    have hemb := Subgroup.isClosedEmbedding_quotientSubgroupOfMap H Γ hH hHΓ_closed
    have hrange_sub : Set.range (Subgroup.quotientSubgroupOfMap H Γ) ⊆
        (QuotientGroup.mk : _ → SpecialLinearGroup (Fin n) ℝ ⧸ Γ) '' K := by
      rw [Subgroup.range_quotientSubgroupOfMap]; rintro _ ⟨h, hhH, rfl⟩
      obtain ⟨k, hkK, γ, hγΓ, rfl⟩ := hH_sub hhH
      exact ⟨k, hkK, QuotientGroup.eq.mpr (by simpa using Γ.inv_mem hγΓ)⟩
    have hcomp_quot : CompactSpace (H ⧸ Γ.subgroupOf H) :=
      ⟨hemb.isInducing.isCompact_iff.mpr (by
        simpa [Set.image_univ] using
          (hK_comp.image QuotientGroup.continuous_mk).of_isClosed_subset hemb.isClosed_range
            hrange_sub)⟩
    exact { toIsCocompact := ⟨hcomp_quot⟩, discreteTopology := hdisc_sub }

/-! ## Section 4: Concrete Non-Degenerate Witnesses for `SL_2(ℤ)` and `SL_3(ℤ)` -/

private theorem isLattice_and_covolume_pos_lt_top_borel (n : ℕ) :
    let _ : MeasurableSpace (SpecialLinearGroup (Fin n) ℝ) := borel _
    (coneHaarMeasure n).IsHaarMeasure ∧
    ∀ (μ : Measure (SpecialLinearGroup (Fin n) ℝ)), [μ.IsHaarMeasure] →
      let Γ := (map (Int.castRingHom ℝ) :
        SpecialLinearGroup (Fin n) ℤ →* SpecialLinearGroup (Fin n) ℝ).range
      Γ.IsLattice μ ∧ 0 < covolume Γ (SpecialLinearGroup (Fin n) ℝ) μ ∧
      covolume Γ (SpecialLinearGroup (Fin n) ℝ) μ ≤ μ (siegelSet n 2 (1 / 2)) ∧
      μ (siegelSet n 2 (1 / 2)) < ⊤ := by
  let _ : MeasurableSpace (SpecialLinearGroup (Fin n) ℝ) := borel _
  have : BorelSpace (SpecialLinearGroup (Fin n) ℝ) := ⟨rfl⟩
  have : SecondCountableTopology (SpecialLinearGroup (Fin n) ℝ) := secondCountableTopology_sl n
  refine ⟨isHaarMeasure_coneHaarMeasure n, fun μ _ ↦ ?_⟩
  let Γ := (map (Int.castRingHom ℝ) :
    SpecialLinearGroup (Fin n) ℤ →* SpecialLinearGroup (Fin n) ℝ).range
  have hL : Γ.IsLattice μ := isLattice_range_map_intCast_unconditional n μ
  have : Countable Γ := Γ.countable_of_discreteTopology
  have ht : 2 / Real.sqrt 3 ≤ (2 : ℝ) :=
    div_le_self zero_le_two (Real.one_le_sqrt.mpr (by norm_num))
  exact ⟨hL, Subgroup.IsLattice.covolume_pos Γ μ (NeZero.ne μ),
    covolume_range_map_intCast_le_siegelSet n ht le_rfl μ,
    measure_siegelSet_lt_top n zero_lt_two μ⟩

/-- Non-degenerate witness: `SL (Fin 2) ℤ` is unconditionally a lattice in `SL (Fin 2) ℝ` with
strictly positive finite covolume bounded above by the Siegel set `S_{2, 1/2}` measure for every
Borel Haar measure `μ` (and `coneHaarMeasure 2` is an explicit Borel Haar measure). -/
theorem isLattice_and_covolume_pos_lt_top_fin_two :
    let _ : MeasurableSpace (SpecialLinearGroup (Fin 2) ℝ) := borel _
    (coneHaarMeasure 2).IsHaarMeasure ∧
    ∀ (μ : Measure (SpecialLinearGroup (Fin 2) ℝ)), [μ.IsHaarMeasure] →
      let Γ := (map (Int.castRingHom ℝ) :
        SpecialLinearGroup (Fin 2) ℤ →* SpecialLinearGroup (Fin 2) ℝ).range
      Γ.IsLattice μ ∧ 0 < covolume Γ (SpecialLinearGroup (Fin 2) ℝ) μ ∧
      covolume Γ (SpecialLinearGroup (Fin 2) ℝ) μ ≤ μ (siegelSet 2 2 (1 / 2)) ∧
      μ (siegelSet 2 2 (1 / 2)) < ⊤ :=
  isLattice_and_covolume_pos_lt_top_borel 2

/-- Non-degenerate witness: `SL (Fin 3) ℤ` is unconditionally a lattice in `SL (Fin 3) ℝ` with
strictly positive finite covolume bounded above by the Siegel set `S_{2, 1/2}` measure for every
Borel Haar measure `μ` (and `coneHaarMeasure 3` is an explicit Borel Haar measure). -/
theorem isLattice_and_covolume_pos_lt_top_fin_three :
    let _ : MeasurableSpace (SpecialLinearGroup (Fin 3) ℝ) := borel _
    (coneHaarMeasure 3).IsHaarMeasure ∧
    ∀ (μ : Measure (SpecialLinearGroup (Fin 3) ℝ)), [μ.IsHaarMeasure] →
      let Γ := (map (Int.castRingHom ℝ) :
        SpecialLinearGroup (Fin 3) ℤ →* SpecialLinearGroup (Fin 3) ℝ).range
      Γ.IsLattice μ ∧ 0 < covolume Γ (SpecialLinearGroup (Fin 3) ℝ) μ ∧
      covolume Γ (SpecialLinearGroup (Fin 3) ℝ) μ ≤ μ (siegelSet 3 2 (1 / 2)) ∧
      μ (siegelSet 3 2 (1 / 2)) < ⊤ :=
  isLattice_and_covolume_pos_lt_top_borel 3

end PaperLib.Matrix.SpecialLinearGroup

end
end
