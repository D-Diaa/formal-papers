module

public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import PaperLib.Topology.Hyperspace.Chabauty
public import PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric
public import PaperLib.Topology.Algebra.OrbitSpaceCompact.Separation

import PaperLib.Topology.Algebra.OrbitSpaceCompact.ProperProjection

/-!
# The Chabauty Orbit Space and Functorial Fusion Maps

This module builds the foundational Chabauty orbit space $\mathfrak{X}_G = \mathrm{Sub}(G) / G$
on top of `TopologicalGroup.ChabautySubgroups`:

- subgroup coercions (`ChabautySubgroups.toSubgroup`), unconditional continuity of conjugation
  by fixed elements (`ChabautySubgroups.instContinuousConstSMul`), and topological/closed
  pushforward embeddings (`ChabautySubgroups.mapIncl`) along closed subgroup inclusions;
- the Chabauty orbit space `TopologicalGroup.ChabautyOrbitSpace` ($\mathfrak{X}_G$), its open
  quotient projection (`mk`), compactness, Hausdorffness, second countability, metrizability, and
  Polishness for compact second-countable groups, abelian homeomorphism
  `homeomorphChabautySubgroupsOfIsMulCommutative`, finite-Weyl locus `finiteWeylLocus`, and
  functorial fusion maps `ChabautyOrbitSpace.mapIncl`.

## Main declarations

- `TopologicalGroup.ChabautySubgroups.toSubgroup`,
  `TopologicalGroup.ChabautySubgroups.instContinuousConstSMul`,
  `TopologicalGroup.ChabautySubgroups.mapIncl`,
  `TopologicalGroup.ChabautySubgroups.isEmbedding_mapIncl`,
  `TopologicalGroup.ChabautySubgroups.isClosedEmbedding_mapIncl`.
- `TopologicalGroup.ChabautyOrbitSpace`, `TopologicalGroup.ChabautyOrbitSpace.mk`,
  `TopologicalGroup.ChabautyOrbitSpace.mk_eq_mk_iff`,
  `TopologicalGroup.ChabautyOrbitSpace.isOpenQuotientMap_mk`,
  `TopologicalGroup.ChabautyOrbitSpace.isClosedMap_mk`,
  `TopologicalGroup.ChabautyOrbitSpace.isProperMap_mk`,
  `TopologicalGroup.ChabautyOrbitSpace.instCompactSpace`,
  `TopologicalGroup.ChabautyOrbitSpace.instT2Space`,
  `TopologicalGroup.ChabautyOrbitSpace.instSecondCountableTopology`,
  `TopologicalGroup.ChabautyOrbitSpace.instMetrizableSpace`,
  `TopologicalGroup.ChabautyOrbitSpace.instPolishSpace`,
  `TopologicalGroup.ChabautyOrbitSpace.homeomorphChabautySubgroupsOfIsMulCommutative`,
  `TopologicalGroup.ChabautyOrbitSpace.toOrbitType`,
  `TopologicalGroup.ChabautyOrbitSpace.HasFiniteWeylGroup`,
  `TopologicalGroup.ChabautyOrbitSpace.finiteWeylLocus`,
  `TopologicalGroup.ChabautyOrbitSpace.mapIncl`.
-/

@[expose] public section

open Filter Function Set Topology
open scoped Pointwise

/-! ### 1. Subgroup coercions, unconditional conjugation continuity, and closed inclusion maps -/

namespace TopologicalGroup.ChabautySubgroups

section SubgroupHelpers

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Underlying `Subgroup G` of a point `H : ChabautySubgroups G`. -/
def toSubgroup (H : ChabautySubgroups G) : Subgroup G :=
  H.toClosedSubgroup.toSubgroup

/-- Definitional unfolding of `ChabautySubgroups.toSubgroup`. -/
theorem toSubgroup_def (H : ChabautySubgroups G) :
    H.toSubgroup = H.toClosedSubgroup.toSubgroup := rfl

@[simp, grind =] theorem coe_toSubgroup (H : ChabautySubgroups G) :
    (H.toSubgroup : Set G) = H := rfl

@[simp, grind =] theorem mem_toSubgroup {H : ChabautySubgroups G} {g : G} :
    g ∈ H.toSubgroup ↔ g ∈ H := Iff.rfl

/-- `ChabautySubgroups.toSubgroup` is injective. -/
theorem toSubgroup_injective :
    Injective (toSubgroup : ChabautySubgroups G → Subgroup G) :=
  fun _ _ h ↦ SetLike.coe_injective (congr_arg (SetLike.coe : Subgroup G → Set G) h)

@[simp, grind =] theorem toSubgroup_le_iff {H₁ H₂ : ChabautySubgroups G} :
    H₁.toSubgroup ≤ H₂.toSubgroup ↔ H₁ ≤ H₂ := Iff.rfl

@[simp, grind =] theorem toSubgroup_top : (⊤ : ChabautySubgroups G).toSubgroup = ⊤ := rfl

@[simp, grind =] theorem toSubgroup_bot [T1Space G] :
    (⊥ : ChabautySubgroups G).toSubgroup = ⊥ := rfl

@[simp, grind =] theorem toSubgroup_inf (H₁ H₂ : ChabautySubgroups G) :
    (H₁ ⊓ H₂).toSubgroup = H₁.toSubgroup ⊓ H₂.toSubgroup := rfl

/-- Conjugation in `ChabautySubgroups G` corresponds to pointwise `MulAut.conj` on `Subgroup G`. -/
@[simp, grind =] theorem toSubgroup_smul [IsTopologicalGroup G] (g : G)
    (H : ChabautySubgroups G) :
    (g • H).toSubgroup = MulAut.conj g • H.toSubgroup := by
  ext x
  simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, mul_assoc]

/-- For every topological group `G`, conjugation by any fixed `g : G` is continuous on
`ChabautySubgroups G` without requiring local compactness. -/
instance instContinuousConstSMul [IsTopologicalGroup G] :
    ContinuousConstSMul G (ChabautySubgroups G) where
  continuous_const_smul g := by
    rw [isInducing_toChabautyCloseds.continuous_iff]
    change Continuous (fun H : ChabautySubgroups G ↦ (g • H).toChabautyCloseds)
    rw [continuous_iff_le_induced]
    change instTopologicalSpace ≤ TopologicalSpace.induced
      (fun H : ChabautySubgroups G ↦ (g • H).toChabautyCloseds)
      (TopologicalSpace.generateFrom (TopologicalSpace.ChabautyCloseds.chabautySubbasis G))
    rw [← continuous_iff_le_induced, continuous_generateFrom_iff]
    rintro S (⟨K, hK, rfl⟩ | ⟨U, hU, rfl⟩)
    · let K' : Set G := (fun x : G ↦ g⁻¹ * x * g) '' K
      have hK'_comp : IsCompact K' :=
        hK.image ((continuous_const.mul continuous_id).mul continuous_const)
      have hpre : (fun H : ChabautySubgroups G ↦ (g • H).toChabautyCloseds) ⁻¹'
          TopologicalSpace.ChabautyCloseds.chabautyMiss K =
            toChabautyCloseds ⁻¹' TopologicalSpace.ChabautyCloseds.chabautyMiss K' := by
        ext H
        simp only [mem_preimage, TopologicalSpace.ChabautyCloseds.mem_chabautyMiss,
          coe_toChabautyCloseds, disjoint_right, SetLike.mem_coe, mem_smul_iff, K', mem_image]
        exact ⟨fun h _ ⟨k, hk, hEq⟩ ↦ hEq ▸ h hk, fun h _ hk ↦ h ⟨_, hk, rfl⟩⟩
      rw [hpre]
      exact (TopologicalSpace.ChabautyCloseds.isOpen_chabautyMiss hK'_comp).preimage
        continuous_toChabautyCloseds
    · let U' : Set G := (fun y : G ↦ g * y * g⁻¹) ⁻¹' U
      have hU'_open : IsOpen U' :=
        hU.preimage ((continuous_const.mul continuous_id).mul continuous_const)
      have hpre : (fun H : ChabautySubgroups G ↦ (g • H).toChabautyCloseds) ⁻¹'
          TopologicalSpace.ChabautyCloseds.chabautyHit U =
            toChabautyCloseds ⁻¹' TopologicalSpace.ChabautyCloseds.chabautyHit U' := by
        ext H
        simp only [mem_preimage, TopologicalSpace.ChabautyCloseds.mem_chabautyHit,
          coe_toChabautyCloseds, coe_smul, Set.Nonempty, mem_inter_iff, mem_image,
          SetLike.mem_coe, U']
        constructor
        · rintro ⟨_, ⟨y, hyH, rfl⟩, hyU⟩
          exact ⟨y, hyH, hyU⟩
        · rintro ⟨y, hyH, hyU⟩
          exact ⟨g * y * g⁻¹, ⟨y, hyH, rfl⟩, hyU⟩
      rw [hpre]
      exact (TopologicalSpace.ChabautyCloseds.isOpen_chabautyHit hU'_open).preimage
        continuous_toChabautyCloseds

end SubgroupHelpers

section MapIncl

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Pushforward inclusion `ChabautySubgroups H.toSubgroup → ChabautySubgroups G` along a closed
subgroup `H : ClosedSubgroup G`. -/
def mapIncl (H : ClosedSubgroup G) (K : ChabautySubgroups H.toSubgroup) : ChabautySubgroups G :=
  ⟨{ toSubgroup := K.toSubgroup.map H.toSubgroup.subtype
     isClosed' := by
       change IsClosed (Subtype.val '' (K : Set H.toSubgroup))
       exact H.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _ K.isClosed }⟩

/-- Definitional unfolding of `ChabautySubgroups.mapIncl`. -/
theorem mapIncl_def (H : ClosedSubgroup G) (K : ChabautySubgroups H.toSubgroup) :
    (mapIncl H K).toSubgroup = K.toSubgroup.map H.toSubgroup.subtype := rfl

@[simp, grind =] theorem coe_mapIncl (H : ClosedSubgroup G) (K : ChabautySubgroups H.toSubgroup) :
    ((mapIncl H K : ChabautySubgroups G) : Set G) = Subtype.val '' (K : Set H.toSubgroup) := rfl

@[simp, grind =] theorem mem_mapIncl {H : ClosedSubgroup G} {K : ChabautySubgroups H.toSubgroup}
    {g : G} :
    g ∈ mapIncl H K ↔ ∃ x ∈ K, (x : G) = g := Iff.rfl

@[simp, grind =] theorem mapIncl_le_iff {H : ClosedSubgroup G}
    {K₁ K₂ : ChabautySubgroups H.toSubgroup} :
    mapIncl H K₁ ≤ mapIncl H K₂ ↔ K₁ ≤ K₂ := by
  change K₁.toSubgroup.map H.toSubgroup.subtype ≤ K₂.toSubgroup.map H.toSubgroup.subtype ↔
    K₁.toSubgroup ≤ K₂.toSubgroup
  exact Subgroup.map_le_map_iff_of_injective H.toSubgroup.subtype_injective

/-- `ChabautySubgroups.mapIncl H` is injective. -/
theorem mapIncl_injective (H : ClosedSubgroup G) : Injective (mapIncl H) :=
  fun _ _ h ↦ le_antisymm (mapIncl_le_iff.mp h.le) (mapIncl_le_iff.mp h.ge)

/-- `ChabautySubgroups.mapIncl H` is equivariant with respect to the subgroup conjugation action. -/
@[simp, grind =] theorem mapIncl_smul [IsTopologicalGroup G] (H : ClosedSubgroup G)
    (h : H.toSubgroup) (K : ChabautySubgroups H.toSubgroup) :
    mapIncl H (h • K) = (h : G) • mapIncl H K := by
  refine SetLike.ext fun g ↦ ?_
  simp only [mem_mapIncl, mem_smul_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨h⁻¹ * x * h, hx, by simp [mul_assoc]⟩
  · rintro ⟨x, hx, hEq⟩
    refine ⟨h * x * h⁻¹, by simpa [mul_assoc] using hx, ?_⟩
    simp [Subgroup.coe_mul, InvMemClass.coe_inv, hEq, mul_assoc]

/-- `ChabautySubgroups.mapIncl H` is a topological embedding into `ChabautySubgroups G`. -/
theorem isEmbedding_mapIncl (H : ClosedSubgroup G) : IsEmbedding (mapIncl H) := by
  refine ⟨⟨?_⟩, mapIncl_injective H⟩
  rw [isInducing_toChabautyCloseds.eq_induced]
  symm
  rw [isInducing_toChabautyCloseds.eq_induced, induced_compose]
  refine le_antisymm ?_ ?_
  · change TopologicalSpace.induced
      (toChabautyCloseds ∘ mapIncl H : ChabautySubgroups H.toSubgroup → _) _ ≤
      TopologicalSpace.induced toChabautyCloseds
        (TopologicalSpace.generateFrom
          (TopologicalSpace.ChabautyCloseds.chabautySubbasis H.toSubgroup))
    rw [← continuous_iff_le_induced, continuous_generateFrom_iff]
    rintro S (⟨L, hL, rfl⟩ | ⟨U, hU, rfl⟩)
    · have hL_comp : IsCompact ((Subtype.val : H.toSubgroup → G) '' L) :=
        hL.image continuous_subtype_val
      have hpre : toChabautyCloseds ⁻¹' TopologicalSpace.ChabautyCloseds.chabautyMiss L =
          (toChabautyCloseds ∘ mapIncl H) ⁻¹'
            TopologicalSpace.ChabautyCloseds.chabautyMiss
              ((Subtype.val : H.toSubgroup → G) '' L) := by
        ext K
        simp only [mem_preimage, comp_apply, TopologicalSpace.ChabautyCloseds.mem_chabautyMiss,
          coe_toChabautyCloseds, disjoint_right, mem_image, forall_exists_index, and_imp]
        exact ⟨fun h _ x hx hEq ⟨y, hy, hyEq⟩ ↦
            h hx (Subtype.coe_injective (hyEq.trans hEq.symm) ▸ hy),
          fun h _ hxL hxK ↦ h _ hxL rfl ⟨_, hxK, rfl⟩⟩
      rw [hpre]
      exact isOpen_induced (TopologicalSpace.ChabautyCloseds.isOpen_chabautyMiss hL_comp)
    · obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
      have hpre : toChabautyCloseds ⁻¹'
          TopologicalSpace.ChabautyCloseds.chabautyHit ((Subtype.val : H.toSubgroup → G) ⁻¹' V) =
            (toChabautyCloseds ∘ mapIncl H) ⁻¹'
              TopologicalSpace.ChabautyCloseds.chabautyHit V := by
        ext K
        simp [Set.Nonempty]
      rw [hpre]
      exact isOpen_induced (TopologicalSpace.ChabautyCloseds.isOpen_chabautyHit hV_open)
  · change TopologicalSpace.induced toChabautyCloseds inferInstance ≤
      TopologicalSpace.induced (toChabautyCloseds ∘ mapIncl H)
        (TopologicalSpace.generateFrom (TopologicalSpace.ChabautyCloseds.chabautySubbasis G))
    rw [← continuous_iff_le_induced, continuous_generateFrom_iff]
    rintro S (⟨L, hL, rfl⟩ | ⟨U, hU, rfl⟩)
    · have hL_comp : IsCompact ((Subtype.val : H.toSubgroup → G) ⁻¹' L) :=
        H.isClosed'.isClosedEmbedding_subtypeVal.isCompact_preimage hL
      have hpre : (toChabautyCloseds ∘ mapIncl H) ⁻¹'
          TopologicalSpace.ChabautyCloseds.chabautyMiss L =
            toChabautyCloseds ⁻¹' TopologicalSpace.ChabautyCloseds.chabautyMiss
              ((Subtype.val : H.toSubgroup → G) ⁻¹' L) := by
        ext K
        simp [Set.disjoint_left]
      rw [hpre]
      exact (TopologicalSpace.ChabautyCloseds.isOpen_chabautyMiss hL_comp).preimage
        continuous_toChabautyCloseds
    · have hpre : (toChabautyCloseds ∘ mapIncl H) ⁻¹'
          TopologicalSpace.ChabautyCloseds.chabautyHit U =
            toChabautyCloseds ⁻¹' TopologicalSpace.ChabautyCloseds.chabautyHit
              ((Subtype.val : H.toSubgroup → G) ⁻¹' U) := by
        ext K
        simp [Set.Nonempty]
      rw [hpre]
      exact (TopologicalSpace.ChabautyCloseds.isOpen_chabautyHit
        (hU.preimage continuous_subtype_val)).preimage continuous_toChabautyCloseds

/-- `ChabautySubgroups.mapIncl H` is continuous. -/
@[continuity, fun_prop] theorem continuous_mapIncl (H : ClosedSubgroup G) :
    Continuous (mapIncl H) :=
  (isEmbedding_mapIncl H).continuous

/-- When `G` is locally compact, `ChabautySubgroups.mapIncl H` is a closed embedding onto
`{K : ChabautySubgroups G | K.toClosedSubgroup ≤ H}`. -/
theorem isClosedEmbedding_mapIncl [LocallyCompactSpace G] (H : ClosedSubgroup G) :
    IsClosedEmbedding (mapIncl H) := by
  refine ⟨isEmbedding_mapIncl H, ?_⟩
  have hrange : Set.range (mapIncl H) = {K : ChabautySubgroups G | K.toClosedSubgroup ≤ H} := by
    ext K
    refine ⟨?_, fun hKH ↦ ⟨⟨{ toSubgroup := K.toSubgroup.subgroupOf H.toSubgroup
                              isClosed' := K.isClosed.preimage continuous_subtype_val }⟩, ?_⟩⟩
    · rintro ⟨K₀, rfl⟩ g hg
      obtain ⟨x, _, rfl⟩ := hg
      exact x.2
    · ext g
      exact ⟨fun ⟨x, hx, hEq⟩ ↦ hEq ▸ hx, fun hg ↦ ⟨⟨g, hKH hg⟩, hg, rfl⟩⟩
  rw [hrange]
  exact isClosed_le_chabautySubgroups.preimage
    (continuous_id.prodMk (continuous_const (y := (⟨H⟩ : ChabautySubgroups G))))

end MapIncl

end TopologicalGroup.ChabautySubgroups

/-! ### 2. The Chabauty orbit space `ChabautyOrbitSpace G` -/

namespace TopologicalGroup

/-- The **Chabauty orbit space** $\mathfrak{X}_G = \mathrm{Sub}(G) / G$ of closed subgroups of a
topological group $G$ modulo conjugation, equipped with the quotient topology. -/
abbrev ChabautyOrbitSpace (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :=
  MulAction.orbitRel.Quotient G (ChabautySubgroups G)

namespace ChabautyOrbitSpace

section TopologyAndMaps

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Quotient projection `ChabautySubgroups G → ChabautyOrbitSpace G`, sending a closed subgroup
`H` to its $G$-conjugacy class `(H)`. -/
def mk (H : ChabautySubgroups G) : ChabautyOrbitSpace G :=
  Quotient.mk (MulAction.orbitRel G (ChabautySubgroups G)) H

/-- Definitional unfolding of `ChabautyOrbitSpace.mk`. -/
theorem mk_def (H : ChabautySubgroups G) :
    mk H = Quotient.mk (MulAction.orbitRel G (ChabautySubgroups G)) H := rfl

/-- Induction principle on `ChabautyOrbitSpace G`. -/
@[elab_as_elim]
theorem ind {motive : ChabautyOrbitSpace G → Prop} (h : ∀ H, motive (mk H))
    (x : ChabautyOrbitSpace G) : motive x :=
  Quotient.ind h x

/-- `ChabautyOrbitSpace.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk : ChabautySubgroups G → ChabautyOrbitSpace G) :=
  Quotient.mk_surjective

/-- Conjugation preserves the Chabauty conjugacy class `mk H`. -/
@[simp, grind =] theorem mk_smul (g : G) (H : ChabautySubgroups G) :
    mk (g • H) = mk H :=
  Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩)

/-- Canonical representative projection identity `mk x.out = x`. -/
@[simp] theorem mk_out (x : ChabautyOrbitSpace G) : mk x.out = x :=
  Quotient.out_eq x

/-- Two closed subgroups have the same image in `ChabautyOrbitSpace G` iff they are conjugate by
some element of `G`. -/
theorem mk_eq_mk_iff_exists_smul {H₁ H₂ : ChabautySubgroups G} :
    mk H₁ = mk H₂ ↔ ∃ g : G, g • H₁ = H₂ := by
  rw [mk_def, mk_def, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨g⁻¹, inv_smul_eq_iff.mpr hg.symm⟩,
    fun ⟨g, hg⟩ ↦ ⟨g⁻¹, inv_smul_eq_iff.mpr hg.symm⟩⟩

/-- Two closed subgroups have the same image in `ChabautyOrbitSpace G` iff their underlying
subgroups are conjugate in the sense of `Subgroup.IsConjugate`. -/
theorem mk_eq_mk_iff {H₁ H₂ : ChabautySubgroups G} :
    mk H₁ = mk H₂ ↔ Subgroup.IsConjugate H₁.toSubgroup H₂.toSubgroup := by
  rw [mk_eq_mk_iff_exists_smul, Subgroup.isConjugate_iff]
  refine exists_congr fun g ↦ ?_
  rw [← ChabautySubgroups.toSubgroup_smul]
  exact ⟨fun h ↦ h ▸ rfl, fun h ↦ ChabautySubgroups.toSubgroup_injective h⟩

/-- `ChabautyOrbitSpace.mk` is continuous. -/
@[continuity, fun_prop] theorem continuous_mk :
    Continuous (mk : ChabautySubgroups G → ChabautyOrbitSpace G) :=
  continuous_quot_mk

/-- `ChabautyOrbitSpace.mk` is unconditionally an open map for every topological group `G`. -/
theorem isOpenMap_mk : IsOpenMap (mk : ChabautySubgroups G → ChabautyOrbitSpace G) :=
  isOpenMap_quotient_mk'_mul

/-- `ChabautyOrbitSpace.mk` is unconditionally an open quotient map for every topological group
`G`. -/
theorem isOpenQuotientMap_mk :
    IsOpenQuotientMap (mk : ChabautySubgroups G → ChabautyOrbitSpace G) :=
  MulAction.isOpenQuotientMap_quotientMk

/-- When `G` is compact, `ChabautyOrbitSpace.mk` is a closed map. -/
theorem isClosedMap_mk [CompactSpace G] :
    IsClosedMap (mk : ChabautySubgroups G → ChabautyOrbitSpace G) :=
  PaperLib.MulAction.isClosedMap_quotientMk_of_compactSpace

/-- When `G` is compact, `ChabautyOrbitSpace.mk` is a proper map. -/
theorem isProperMap_mk [CompactSpace G] :
    IsProperMap (mk : ChabautySubgroups G → ChabautyOrbitSpace G) :=
  PaperLib.MulAction.isProperMap_quotientMk_of_compactSpace

instance instInhabited : Inhabited (ChabautyOrbitSpace G) :=
  ⟨mk ⊤⟩

instance instNontrivial [T1Space G] [Nontrivial G] : Nontrivial (ChabautyOrbitSpace G) :=
  ⟨⟨mk ⊥, mk ⊤, fun h ↦ Subgroup.not_isConjugate_bot_top (mk_eq_mk_iff.mp h)⟩⟩

instance instCompactSpace [CompactSpace G] : CompactSpace (ChabautyOrbitSpace G) :=
  Quotient.compactSpace

instance instT2Space [CompactSpace G] : T2Space (ChabautyOrbitSpace G) :=
  PaperLib.MulAction.t2Space_orbitRelQuotient

instance instSecondCountableTopology [LocallyCompactSpace G] [SecondCountableTopology G] :
    SecondCountableTopology (ChabautyOrbitSpace G) :=
  ContinuousConstSMul.secondCountableTopology

instance instMetrizableSpace [CompactSpace G] [SecondCountableTopology G] :
    TopologicalSpace.MetrizableSpace (ChabautyOrbitSpace G) :=
  PaperLib.MulAction.metrizableSpace_orbitRelQuotient

instance instPolishSpace [CompactSpace G] [SecondCountableTopology G] :
    PolishSpace (ChabautyOrbitSpace G) := by
  have hcm : TopologicalSpace.IsCompletelyMetrizableSpace (ChabautySubgroups G) := by
    let m : MetricSpace (ChabautySubgroups G) :=
      TopologicalSpace.metrizableSpaceMetric (ChabautySubgroups G)
    have hc : @CompleteSpace (ChabautySubgroups G) m.toUniformSpace :=
      @completeSpace_iff_isComplete_univ _ m.toUniformSpace |>.mpr
        (@IsCompact.isComplete _ m.toUniformSpace _ (@isCompact_univ _ _ inferInstance))
    exact ⟨⟨m, rfl, hc⟩⟩
  have hp : PolishSpace (ChabautySubgroups G) := {}
  exact PaperLib.MulAction.polishSpace_orbitRelQuotient

/-- When `G` is commutative (`IsMulCommutative G`), conjugation is trivial so `ChabautyOrbitSpace G`
is canonically homeomorphic to `ChabautySubgroups G`. -/
def homeomorphChabautySubgroupsOfIsMulCommutative [IsMulCommutative G] :
    ChabautyOrbitSpace G ≃ₜ ChabautySubgroups G where
  toFun := Quotient.lift id fun H₁ H₂ h ↦ by
    obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp h
    ext x
    change x ∈ g • H₂ ↔ x ∈ H₂
    rw [ChabautySubgroups.mem_smul_iff, mul_comm' g⁻¹ x, mul_assoc, inv_mul_cancel, mul_one]
  invFun := mk
  left_inv x := x.ind fun _ ↦ rfl
  right_inv _ := rfl
  continuous_toFun := continuous_quot_lift _ continuous_id
  continuous_invFun := continuous_mk

@[simp, grind =] theorem homeomorphChabautySubgroupsOfIsMulCommutative_mk
    [IsMulCommutative G] (H : ChabautySubgroups G) :
    homeomorphChabautySubgroupsOfIsMulCommutative (mk H) = H := rfl

@[simp, grind =] theorem homeomorphChabautySubgroupsOfIsMulCommutative_symm
    [IsMulCommutative G] (H : ChabautySubgroups G) :
    homeomorphChabautySubgroupsOfIsMulCommutative.symm H = mk H := rfl

/-- Canonical forgetful injection `ChabautyOrbitSpace G → OrbitType G` forgetting closedness. -/
def toOrbitType (x : ChabautyOrbitSpace G) : OrbitType G :=
  Quotient.liftOn x (fun H ↦ OrbitType.mk H.toSubgroup) fun _ _ h ↦
    OrbitType.mk_eq_mk_iff.mpr (mk_eq_mk_iff.mp (Quotient.sound h))

/-- Definitional unfolding of `ChabautyOrbitSpace.toOrbitType`. -/
theorem toOrbitType_def (x : ChabautyOrbitSpace G) :
    x.toOrbitType = Quotient.liftOn x (fun H ↦ OrbitType.mk H.toSubgroup) fun _ _ h ↦
      OrbitType.mk_eq_mk_iff.mpr (mk_eq_mk_iff.mp (Quotient.sound h)) := rfl

@[simp, grind =] theorem toOrbitType_mk (H : ChabautySubgroups G) :
    (mk H).toOrbitType = OrbitType.mk H.toSubgroup := rfl

/-- `ChabautyOrbitSpace.toOrbitType` is injective. -/
theorem toOrbitType_injective : Injective (toOrbitType : ChabautyOrbitSpace G → OrbitType G) := by
  intro x y h
  induction x using ChabautyOrbitSpace.ind with | h H₁ =>
  induction y using ChabautyOrbitSpace.ind with | h H₂ =>
  exact mk_eq_mk_iff.mpr (OrbitType.mk_eq_mk_iff.mp h)

/-- A conjugacy class `x : ChabautyOrbitSpace G` has **finite Weyl group** if its representatives
have finite normalizer quotient $W(H) = N_G(H) / H$. -/
def HasFiniteWeylGroup (x : ChabautyOrbitSpace G) : Prop :=
  x.toOrbitType.HasFiniteWeylGroup

/-- Definitional unfolding of `ChabautyOrbitSpace.HasFiniteWeylGroup`. -/
theorem hasFiniteWeylGroup_def (x : ChabautyOrbitSpace G) :
    x.HasFiniteWeylGroup = x.toOrbitType.HasFiniteWeylGroup := rfl

@[simp, grind =] theorem hasFiniteWeylGroup_mk_iff (H : ChabautySubgroups G) :
    (mk H).HasFiniteWeylGroup ↔ Finite H.toSubgroup.normalizerQuotient :=
  OrbitType.hasFiniteWeylGroup_mk_iff (H := H.toSubgroup)

theorem hasFiniteWeylGroup_iff_forall (x : ChabautyOrbitSpace G) :
    x.HasFiniteWeylGroup ↔ ∀ H : ChabautySubgroups G, mk H = x →
      Finite H.toSubgroup.normalizerQuotient := by
  refine ⟨fun hx H hHx ↦ ?_, fun h ↦ ?_⟩
  · rw [← hHx, hasFiniteWeylGroup_mk_iff] at hx
    exact hx
  · induction x using ChabautyOrbitSpace.ind with | h H =>
    rw [hasFiniteWeylGroup_mk_iff]
    exact h H rfl

end TopologyAndMaps

section FiniteWeylLocus

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The **finite-Weyl locus** $\Phi_0^{\mathrm{cl}}(G) \subseteq \mathfrak{X}_G$ consisting of
all closed-subgroup conjugacy classes whose Weyl group $W(H) = N_G(H)/H$ is finite. -/
def finiteWeylLocus : Set (ChabautyOrbitSpace G) :=
  {x | x.HasFiniteWeylGroup}

/-- Definitional unfolding of `ChabautyOrbitSpace.finiteWeylLocus`. -/
theorem finiteWeylLocus_def :
    finiteWeylLocus G = {x : ChabautyOrbitSpace G | x.HasFiniteWeylGroup} := rfl

end FiniteWeylLocus

section FusionMaps

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

@[simp, grind =] theorem mem_finiteWeylLocus_iff {x : ChabautyOrbitSpace G} :
    x ∈ finiteWeylLocus G ↔ x.HasFiniteWeylGroup := Iff.rfl

theorem mk_top_mem_finiteWeylLocus :
    mk (⊤ : ChabautySubgroups G) ∈ finiteWeylLocus G := by
  rw [mem_finiteWeylLocus_iff, hasFiniteWeylGroup_mk_iff, ChabautySubgroups.toSubgroup_top]
  infer_instance

/-- Functorial **fusion map** `ChabautyOrbitSpace H.toSubgroup → ChabautyOrbitSpace G` induced by
a closed subgroup inclusion `H : ClosedSubgroup G`. -/
def mapIncl (H : ClosedSubgroup G) (x : ChabautyOrbitSpace H.toSubgroup) : ChabautyOrbitSpace G :=
  Quotient.liftOn x (fun K ↦ mk (ChabautySubgroups.mapIncl H K)) fun K₁ K₂ h ↦ by
    obtain ⟨h₀, rfl⟩ := MulAction.orbitRel_apply.mp h
    rw [ChabautySubgroups.mapIncl_smul, mk_smul]

/-- Definitional unfolding of `ChabautyOrbitSpace.mapIncl`. -/
theorem mapIncl_def (H : ClosedSubgroup G) (x : ChabautyOrbitSpace H.toSubgroup) :
    mapIncl H x = Quotient.liftOn x (fun K ↦ mk (ChabautySubgroups.mapIncl H K)) fun K₁ K₂ h ↦ by
      obtain ⟨h₀, rfl⟩ := MulAction.orbitRel_apply.mp h
      rw [ChabautySubgroups.mapIncl_smul, mk_smul] := rfl

@[simp, grind =] theorem mapIncl_mk (H : ClosedSubgroup G)
    (K : ChabautySubgroups H.toSubgroup) :
    mapIncl H (mk K) = mk (ChabautySubgroups.mapIncl H K) := rfl

/-- The fusion map `ChabautyOrbitSpace.mapIncl H` is continuous. -/
@[continuity, fun_prop] theorem continuous_mapIncl (H : ClosedSubgroup G) :
    Continuous (mapIncl H) :=
  continuous_quot_lift _ (continuous_mk.comp (ChabautySubgroups.continuous_mapIncl H))

/-- Composition law for `ChabautyOrbitSpace.mapIncl` along nested closed subgroups. -/
theorem mapIncl_comp {H₂ : ClosedSubgroup G} (H₁ : ClosedSubgroup H₂.toSubgroup)
    (K : ChabautySubgroups H₁.toSubgroup) :
    mapIncl H₂ (mapIncl H₁ (mk K)) =
      mk ⟨{ toSubgroup := K.toSubgroup.map (H₂.toSubgroup.subtype.comp H₁.toSubgroup.subtype)
            isClosed' := by
              have himg : (K.toSubgroup.map (H₂.toSubgroup.subtype.comp H₁.toSubgroup.subtype) :
                  Set G) = Subtype.val '' (Subtype.val '' (K : Set H₁.toSubgroup)) := by
                ext g; simp
              change IsClosed
                ((K.toSubgroup.map (H₂.toSubgroup.subtype.comp H₁.toSubgroup.subtype) : Set G))
              rw [himg]
              exact H₂.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _
                (H₁.isClosed'.isClosedEmbedding_subtypeVal.isClosedMap _ K.isClosed) }⟩ := by
  apply congr_arg mk
  ext g
  change (∃ y ∈ ChabautySubgroups.mapIncl H₁ K, (y : G) = g) ↔
    g ∈ K.toSubgroup.map (H₂.toSubgroup.subtype.comp H₁.toSubgroup.subtype)
  simp only [ChabautySubgroups.mem_mapIncl, Subgroup.mem_map, MonoidHom.coe_comp,
    Function.comp_apply, Subgroup.coe_subtype]
  exact ⟨fun ⟨y, ⟨z, hz, hy⟩, hEq⟩ ↦ ⟨z, hz, by simpa [hy] using hEq⟩,
    fun ⟨z, hz, hEq⟩ ↦ ⟨(z : H₂.toSubgroup), ⟨z, hz, rfl⟩, hEq⟩⟩

/-- When `G` is commutative, `ChabautyOrbitSpace.mapIncl H` is injective (no fusion occurs). -/
theorem mapIncl_injective_of_isMulCommutative [IsMulCommutative G] (H : ClosedSubgroup G) :
    Injective (mapIncl H) := by
  intro x y hxy
  induction x using ChabautyOrbitSpace.ind with | h K₁ =>
  induction y using ChabautyOrbitSpace.ind with | h K₂ =>
  simp only [mapIncl_mk, mk_eq_mk_iff_exists_smul] at hxy
  obtain ⟨g, hg⟩ := hxy
  have hsmul : g • ChabautySubgroups.mapIncl H K₁ = ChabautySubgroups.mapIncl H K₁ := by
    ext a
    change a ∈ g • ChabautySubgroups.mapIncl H K₁ ↔ a ∈ ChabautySubgroups.mapIncl H K₁
    rw [ChabautySubgroups.mem_smul_iff, mul_comm' g⁻¹ a, mul_assoc, inv_mul_cancel, mul_one]
  rw [hsmul] at hg
  exact congr_arg mk (ChabautySubgroups.mapIncl_injective H hg)

end FusionMaps

end ChabautyOrbitSpace

end TopologicalGroup
