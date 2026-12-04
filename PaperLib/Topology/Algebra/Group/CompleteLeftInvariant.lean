module

public import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
public import PaperLib.Topology.Algebra.Group.RaikovCompletion
public import PaperLib.Topology.TopologicalGroup.PolishIsometryGroup.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup

import PaperLib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Complete Left-Invariant (CLI) Topological Groups and Polish Raïkov Completeness

A topological group `G` is **CLI** (`TopologicalGroup.IsCLI G`) if it is complete in its
canonical left uniformity `IsTopologicalGroup.leftUniformSpace G` (equivalently in
`IsTopologicalGroup.rightUniformSpace G`). On first-countable `T0Space` groups, `IsCLI G` is
equivalent to admitting a compatible complete left-invariant `MetricSpace`, and on
first-countable groups to convergence of all left-Cauchy sequences.

Every CLI group and every completely metrizable (hence every Polish) topological group is
Raïkov-complete (`TopologicalGroup.IsRaikovComplete`), so a first-countable Raïkov-complete
group is CLI iff every left-Cauchy sequence is right-Cauchy. We prove permanence of `IsCLI`
under continuous isomorphisms, closed subgroups, products, discrete and compact topologies,
Raïkov-complete SIN groups, Polish commutative groups, and open subgroups (with an explicit
`[0, 1]`-valued left-invariant complete metric extension), and separate `IsCLI` from Polish
Raïkov completeness on `Sym(ℕ)`.

## Main declarations

- `TopologicalGroup.IsCLI`, `TopologicalAddGroup.IsAddCLI`,
  `TopologicalGroup.isCLI_iff_exists_complete_leftInvariant_metricSpace`,
  `TopologicalGroup.isCLI_iff_cauchySeq_tendsto_left`: CLI groups and metric/sequential criteria.
- `TopologicalGroup.isRaikovComplete_of_isCompletelyMetrizableSpace`,
  `TopologicalGroup.instIsRaikovCompleteOfPolishSpace`,
  `TopologicalGroup.isCLI_iff_leftCauchy_imp_rightCauchy`: Polish Raïkov completeness and
  bilateral sequential criterion for `IsCLI`.
- `ContinuousMulEquiv.isCLI_iff`, `TopologicalGroup.IsCLI.of_isClosed_subgroup`,
  `TopologicalGroup.instIsCLIProd`, `TopologicalGroup.instIsCLIPi`,
  `TopologicalGroup.instIsCLIOfDiscreteTopology`, `TopologicalGroup.instIsCLIOfCompactSpace`,
  `TopologicalGroup.isCLI_of_isSINGroup`, `TopologicalGroup.isCLI_of_commGroup`,
  `TopologicalGroup.isCLI_openSubgroup_iff`,
  `TopologicalGroup.exists_complete_leftInvariant_metric_of_openSubgroup`: permanence and open
  subgroup extension.
- `TopologicalAddGroup.isAddCLI_real`, `TopologicalGroup.isCLI_multiplicative_real`,
  `TopologicalGroup.not_isCLI_pointwiseIsometryGroup_discreteZeroOne_nat`,
  `TopologicalGroup.polishSpace_and_not_isCLI_pointwiseIsometryGroup_discreteZeroOne_nat`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set Topology
open scoped Pointwise Uniformity

/-- A topological additive group `G` is **CLI** if it is complete in
`IsTopologicalAddGroup.leftUniformSpace G`. -/
@[mk_iff]
class TopologicalAddGroup.IsAddCLI (G : Type*) [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] : Prop where
  /-- Completeness of `G` with respect to its left uniformity. -/
  completeSpace_left : @CompleteSpace G (IsTopologicalAddGroup.leftUniformSpace G)

/-- A topological group `G` is **CLI** if it is complete in
`IsTopologicalGroup.leftUniformSpace G`. -/
@[to_additive TopologicalAddGroup.IsAddCLI, mk_iff]
class TopologicalGroup.IsCLI (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Prop where
  /-- Completeness of `G` with respect to its left uniformity. -/
  completeSpace_left : @CompleteSpace G (IsTopologicalGroup.leftUniformSpace G)

attribute [to_additive existing TopologicalAddGroup.isAddCLI_iff] TopologicalGroup.isCLI_iff

namespace TopologicalGroup

section Characterizations

/-- Definitional characterization of `TopologicalGroup.IsCLI`. -/
@[to_additive TopologicalAddGroup.isAddCLI_def
  /-- Definitional characterization of `TopologicalAddGroup.IsAddCLI`. -/]
lemma isCLI_def (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    IsCLI G ↔ @CompleteSpace G (IsTopologicalGroup.leftUniformSpace G) := isCLI_iff G

/-- Inversion identifies left and right uniformities, so `IsCLI G` is equivalent to completeness
in `IsTopologicalGroup.rightUniformSpace G`. -/
@[to_additive TopologicalAddGroup.isAddCLI_iff_completeSpace_right]
theorem isCLI_iff_completeSpace_right (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    IsCLI G ↔ @CompleteSpace G (IsTopologicalGroup.rightUniformSpace G) := by
  rw [isCLI_iff, IsTopologicalGroup.completeSpace_rightUniformSpace_iff_leftUniformSpace]

/-- Every CLI topological group is Raïkov-complete (complete in its bilateral uniformity). -/
@[to_additive]
theorem IsCLI.isRaikovComplete {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [hG : IsCLI G] : IsRaikovComplete G := by
  let _ : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
  refine ⟨⟨fun {ℱ} hℱ ↦ ?_⟩⟩
  have hℱ_left : @Cauchy G (IsTopologicalGroup.leftUniformSpace G) ℱ :=
    ⟨hℱ.1, hℱ.2.trans
      (UniformSpace.le_def.mp (IsTopologicalGroup.twoSidedUniformSpace_le_leftUniformSpace G))⟩
  obtain ⟨g, hg⟩ := @CompleteSpace.complete G (IsTopologicalGroup.leftUniformSpace G)
    hG.completeSpace_left ℱ hℱ_left
  exact ⟨g, (IsTopologicalGroup.twoSidedUniformSpace_toTopologicalSpace_eq G).symm ▸ hg⟩

/-- A left-invariant pseudometric `m` on `(G, t)` induces `IsTopologicalGroup.leftUniformSpace G`
iff `m.toUniformSpace.toTopologicalSpace = t`. -/
@[to_additive TopologicalAddGroup.toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq]
theorem toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq
    {G : Type*} [Group G] [t : TopologicalSpace G] [IsTopologicalGroup G]
    (m : PseudoMetricSpace G) (hd : IsLeftInvariantDist (@dist G m.toDist)) :
    m.toUniformSpace = IsTopologicalGroup.leftUniformSpace G ↔
      m.toUniformSpace.toTopologicalSpace = t := by
  refine ⟨fun h ↦ h ▸ rfl, fun htop ↦ UniformSpace.ext ?_⟩
  have hbasis_left : (𝓤[IsTopologicalGroup.leftUniformSpace G]).HasBasis (fun ε : ℝ ↦ 0 < ε)
      fun ε ↦ { p : G × G | @dist G m.toDist (p.1⁻¹ * p.2) 1 < ε } := by
    change (comap (fun p : G × G ↦ p.1⁻¹ * p.2) (@nhds G t 1)).HasBasis _ _
    rw [show @nhds G t 1 = @nhds G m.toUniformSpace.toTopologicalSpace 1 by rw [htop]]
    exact (@Metric.nhds_basis_ball G m 1).comap (fun p : G × G ↦ p.1⁻¹ * p.2)
  have hdist_eq : ∀ p : G × G, @dist G m.toDist p.1 p.2 = @dist G m.toDist (p.1⁻¹ * p.2) 1 :=
    fun p ↦ (by simpa using hd 1 (p.1⁻¹ * p.2) p.1 :
      @dist G m.toDist p.1 p.2 = @dist G m.toDist 1 (p.1⁻¹ * p.2)).trans
      (@dist_comm G m 1 (p.1⁻¹ * p.2))
  simpa only [hdist_eq] using (@Metric.uniformity_basis_dist G m).eq_of_same_basis
    (by simpa only [← hdist_eq] using hbasis_left)

/-- Metric-space specialization of
`TopologicalGroup.toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq`. -/
@[to_additive
  TopologicalAddGroup.metricSpace_toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq]
theorem metricSpace_toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq
    {G : Type*} [Group G] [t : TopologicalSpace G] [IsTopologicalGroup G]
    (m : MetricSpace G) (hd : IsLeftInvariantDist (@dist G m.toDist)) :
    m.toUniformSpace = IsTopologicalGroup.leftUniformSpace G ↔
      m.toUniformSpace.toTopologicalSpace = t :=
  toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq m.toPseudoMetricSpace hd

/-- On a first-countable `T0Space` group `(G, t)`, `IsCLI G` holds iff `G` admits a compatible
complete left-invariant `MetricSpace` structure. -/
@[to_additive TopologicalAddGroup.isAddCLI_iff_exists_complete_leftInvariant_metricSpace]
theorem isCLI_iff_exists_complete_leftInvariant_metricSpace (G : Type*)
    [Group G] [t : TopologicalSpace G] [IsTopologicalGroup G]
    [FirstCountableTopology G] [T0Space G] :
    IsCLI G ↔ ∃ m : MetricSpace G, m.toUniformSpace.toTopologicalSpace = t ∧
      IsLeftInvariantDist (@dist G m.toDist) ∧ @CompleteSpace G m.toUniformSpace := by
  rw [isCLI_iff]
  refine ⟨fun hcomp ↦ ?_, fun ⟨m, htop, hinv, hcomp⟩ ↦ ?_⟩
  · obtain ⟨m, hm_unif, hm_inv⟩ := exists_leftInvariant_metricSpace (G := G)
    exact ⟨m, hm_unif ▸ rfl, isLeftInvariantDist_iff.mpr hm_inv, hm_unif ▸ hcomp⟩
  · exact ((metricSpace_toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq m hinv).mpr
      htop) ▸ hcomp

@[to_additive]
private lemma cauchySeq_mul_leftUniformSpace_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (u : ℕ → G) :
    @CauchySeq G ℕ (IsTopologicalGroup.leftUniformSpace G) _ u ↔
      ∀ U ∈ 𝓝 (1 : G), ∃ N, ∀ m ≥ N, ∀ n ≥ N, (u m)⁻¹ * u n ∈ U := by
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  exact ((𝓝 (1 : G)).basis_sets.comap (fun p : G × G ↦ p.1⁻¹ * p.2)).cauchySeq_iff

/-- Sequential characterization of `IsCLI` on first-countable topological groups: `G` is CLI iff
every left-Cauchy sequence in `G` converges in `G`. -/
@[to_additive TopologicalAddGroup.isAddCLI_iff_cauchySeq_tendsto_left]
theorem isCLI_iff_cauchySeq_tendsto_left (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [FirstCountableTopology G] :
    IsCLI G ↔ ∀ u : ℕ → G,
      (∀ U ∈ 𝓝 (1 : G), ∃ N, ∀ m ≥ N, ∀ n ≥ N, (u m)⁻¹ * u n ∈ U) →
        ∃ g : G, Filter.Tendsto u Filter.atTop (𝓝 g) := by
  rw [isCLI_iff]
  obtain ⟨m, hm_unif, _⟩ := exists_leftInvariant_pseudoMetricSpace (G := G)
  have _ : (𝓤[IsTopologicalGroup.leftUniformSpace G]).IsCountablyGenerated := by
    rw [← hm_unif]; let _ : PseudoMetricSpace G := m; exact inferInstance
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  refine ⟨fun hcomp u hu ↦ ?_, fun hseq ↦ UniformSpace.complete_of_cauchySeq_tendsto
    fun u hu ↦ hseq u ((cauchySeq_mul_leftUniformSpace_iff u).mp hu)⟩
  have _ : CompleteSpace G := hcomp
  exact cauchySeq_tendsto_of_complete ((cauchySeq_mul_leftUniformSpace_iff u).mpr hu)

end Characterizations

section PolishRaikov

@[to_additive]
private lemma firstCountableTopology_of_isDenseInducing_monoidHom {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [FirstCountableTopology G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (ι : G →ₜ* H) (hdense : IsDenseInducing ι) : FirstCountableTopology H := by
  obtain ⟨U, hU_anti, _⟩ := IsTopologicalGroup.exists_antitone_basis_nhds_one G
  let B : ℕ → Set H := fun n ↦ closure (ι '' U n)
  have hB_mem : ∀ n, B n ∈ 𝓝 (1 : H) := fun n ↦ by
    have hUn : U n ∈ comap ι (𝓝 (1 : H)) := by
      rw [← map_one ι, ← hdense.toIsInducing.nhds_eq_comap]; exact hU_anti.mem n
    obtain ⟨V, hV_nhds, hV_sub⟩ := mem_comap.mp hUn
    obtain ⟨W, hW_sub, hW_open, h1W⟩ := mem_nhds_iff.mp hV_nhds
    refine mem_of_superset (hW_open.mem_nhds h1W) fun y hyW ↦
      mem_closure_iff.mpr fun O hO hyO ↦ ?_
    obtain ⟨_, ⟨⟨hyO', hyW'⟩, x, rfl⟩⟩ :=
      hdense.dense.inter_open_nonempty (O ∩ W) (hO.inter hW_open) ⟨y, hyO, hyW⟩
    exact ⟨ι x, hyO', x, hV_sub (hW_sub hyW'), rfl⟩
  have hB_basis : (𝓝 (1 : H)).HasBasis (fun _ : ℕ ↦ True) B := by
    refine ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨n, _, hn⟩ ↦ mem_of_superset (hB_mem n) hn⟩⟩
    obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hCV⟩ := (closed_nhds_basis (1 : H)).mem_iff.mp hV
    have hC_one : C ∈ 𝓝 (ι 1) := by simpa only [map_one] using hC_nhds
    obtain ⟨n, -, hn⟩ := hU_anti.toHasBasis.mem_iff.mp (ι.continuous.tendsto (1 : G) hC_one)
    exact ⟨n, trivial, (hC_closed.closure_subset_iff.mpr (image_subset_iff.mpr hn)).trans hCV⟩
  have _ : (𝓝 (1 : H)).IsCountablyGenerated := hB_basis.isCountablyGenerated
  exact ⟨fun x ↦ map_mul_left_nhds_one x ▸ Filter.map.isCountablyGenerated _ _⟩

/-- Every completely metrizable topological group is Raïkov-complete. -/
@[to_additive TopologicalAddGroup.isRaikovComplete_of_isCompletelyMetrizableSpace]
theorem isRaikovComplete_of_isCompletelyMetrizableSpace (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace.IsCompletelyMetrizableSpace G] : IsRaikovComplete G := by
  have _ : FirstCountableTopology G := by
    let := TopologicalSpace.upgradeIsCompletelyMetrizable G; exact inferInstance
  have _ : T0Space G := by
    let := TopologicalSpace.upgradeIsCompletelyMetrizable G; exact inferInstance
  have _ : FirstCountableTopology (RaikovCompletion G) :=
    firstCountableTopology_of_isDenseInducing_monoidHom (RaikovCompletion.coeHom G)
      (RaikovCompletion.isDenseInducing_coeHom G)
  have _ : TopologicalSpace.MetrizableSpace (RaikovCompletion G) :=
    metrizableSpace_of_firstCountableTopology (G := RaikovCompletion G)
  let H : Subgroup (RaikovCompletion G) := (RaikovCompletion.coeHom G).toMonoidHom.range
  have _ : TopologicalSpace.IsCompletelyMetrizableSpace H :=
    (RaikovCompletion.isEmbedding_coeHom G).toHomeomorph.symm.isClosedEmbedding
      |>.IsCompletelyMetrizableSpace
  have hH_closed : IsClosed (H : Set (RaikovCompletion G)) :=
    Subgroup.isClosed_of_isCompletelyMetrizableSpace (H := H)
  have hrange_univ : Set.range (RaikovCompletion.coeHom G) = Set.univ := by
    change (H : Set (RaikovCompletion G)) = Set.univ
    rw [← hH_closed.closure_eq]; exact (RaikovCompletion.denseRange_coeHom G).closure_eq
  let uG : UniformSpace G := IsTopologicalGroup.twoSidedUniformSpace G
  refine ⟨?_⟩
  rw [@completeSpace_iff_isComplete_univ G uG,
    ← (RaikovCompletion.isUniformInducing_coeHom G).isComplete_iff, Set.image_univ, hrange_univ]
  exact isComplete_univ

/-- Every Polish topological group is Raïkov-complete. -/
@[to_additive TopologicalAddGroup.instIsRaikovCompleteOfPolishSpace]
instance instIsRaikovCompleteOfPolishSpace (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] : IsRaikovComplete G :=
  isRaikovComplete_of_isCompletelyMetrizableSpace G

/-- On a first-countable Raïkov-complete group `G`, `IsCLI G` holds iff every left-Cauchy
sequence in `G` is right-Cauchy. -/
@[to_additive TopologicalAddGroup.isAddCLI_iff_leftCauchy_imp_rightCauchy]
theorem isCLI_iff_leftCauchy_imp_rightCauchy (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [IsRaikovComplete G] [FirstCountableTopology G] :
    IsCLI G ↔ ∀ u : ℕ → G,
      (∀ U ∈ 𝓝 (1 : G), ∃ N, ∀ m ≥ N, ∀ n ≥ N, (u m)⁻¹ * u n ∈ U) →
        (∀ V ∈ 𝓝 (1 : G), ∃ N, ∀ m ≥ N, ∀ n ≥ N, u m * (u n)⁻¹ ∈ V) := by
  rw [isCLI_iff_cauchySeq_tendsto_left]
  refine ⟨fun hconv u hu V hV ↦ ?_, fun hlr u hu ↦ ?_⟩
  · obtain ⟨g, hg⟩ := hconv u hu
    have hprod : Tendsto (fun p : ℕ × ℕ ↦ u p.1 * (u p.2)⁻¹) (atTop ×ˢ atTop) (𝓝 (1 : G)) := by
      simpa [mul_inv_cancel] using (hg.comp tendsto_fst).mul (hg.comp tendsto_snd).inv
    rcases (atTop_basis.prod_self.tendsto_left_iff.mp hprod) V hV with ⟨N, -, hN⟩
    exact ⟨N, fun m hm n hn ↦ hN (Set.mk_mem_prod hm hn)⟩
  · have hcauchy : @Cauchy G (IsTopologicalGroup.twoSidedUniformSpace G) (map u atTop) := by
      refine ⟨map_neBot, (IsTopologicalGroup.hasBasis_uniformity_twoSided (G := G)).ge_iff.mpr ?_⟩
      intro W hW
      obtain ⟨N₁, hN₁⟩ := hu W hW
      obtain ⟨N₂, hN₂⟩ := hlr u hu W hW
      rw [Filter.prod_map_map_eq]
      exact mem_map.mpr (Filter.mem_prod_self_iff.mpr
        ⟨Set.Ici (max N₁ N₂), mem_atTop (max N₁ N₂), fun ⟨m, n⟩ ⟨hm, hn⟩ ↦
          ⟨hN₁ m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn),
            hN₂ n ((le_max_right _ _).trans hn) m ((le_max_right _ _).trans hm)⟩⟩)
    obtain ⟨g, hg⟩ := @CompleteSpace.complete G (IsTopologicalGroup.twoSidedUniformSpace G)
      IsRaikovComplete.completeSpace_twoSided (map u atTop) hcauchy
    exact ⟨g, (IsTopologicalGroup.twoSidedUniformSpace_toTopologicalSpace_eq G) ▸ hg⟩

end PolishRaikov

section Permanence

/-- Invariance of `IsCLI` across a topological group isomorphism. -/
@[to_additive TopologicalAddGroup.isAddCLI_congr]
theorem isCLI_congr {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (e : G ≃ₜ* H) :
    IsCLI G ↔ IsCLI H := by
  rw [isCLI_iff, isCLI_iff]
  exact @UniformEquiv.completeSpace_iff G H (IsTopologicalGroup.leftUniformSpace G)
    (IsTopologicalGroup.leftUniformSpace H)
    (@UniformEquiv.mk G H (IsTopologicalGroup.leftUniformSpace G)
      (IsTopologicalGroup.leftUniformSpace H) e.toEquiv
      (IsTopologicalGroup.uniformContinuous_left_of_continuous (f := e) e.continuous)
      (IsTopologicalGroup.uniformContinuous_left_of_continuous (f := e.symm) e.symm.continuous))

/-- Every closed subgroup of a CLI topological group is CLI in the subspace topology. -/
@[to_additive]
theorem IsCLI.of_isClosed_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [hG : IsCLI G] {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    IsCLI H := by
  rw [isCLI_iff]
  let uG : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  let uH : UniformSpace H := IsTopologicalGroup.leftUniformSpace H
  have hind := IsTopologicalGroup.isUniformInducing_left_of_isInducing
    (G := H) (H := G) (f := H.subtype) Topology.IsInducing.subtypeVal
  rw [@completeSpace_iff_isComplete_univ H uH, ← hind.isComplete_iff, Set.image_univ,
    Subgroup.coe_subtype, Subtype.range_coe_subtype]
  exact @IsClosed.isComplete G uG hG.completeSpace_left (H : Set G) hH

/-- Binary product of CLI topological groups is CLI. -/
@[to_additive TopologicalAddGroup.instIsAddCLIProd]
instance instIsCLIProd {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [IsCLI G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [IsCLI H] :
    IsCLI (G × H) :=
  ⟨by
    rw [IsTopologicalGroup.leftUniformSpace_prod]
    let _ := IsTopologicalGroup.leftUniformSpace G; let _ := IsTopologicalGroup.leftUniformSpace H
    have _ : CompleteSpace G := IsCLI.completeSpace_left
    have _ : CompleteSpace H := IsCLI.completeSpace_left; exact inferInstance⟩

/-- Arbitrary Cartesian product of CLI topological groups is CLI. -/
@[to_additive TopologicalAddGroup.instIsAddCLIPi]
instance instIsCLIPi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [∀ i, IsCLI (G i)] :
    IsCLI (∀ i, G i) :=
  ⟨by
    rw [IsTopologicalGroup.leftUniformSpace_pi]
    let _ : ∀ i, UniformSpace (G i) := fun i ↦ IsTopologicalGroup.leftUniformSpace (G i)
    have _ : ∀ i, CompleteSpace (G i) := fun _ ↦ IsCLI.completeSpace_left; exact inferInstance⟩

/-- Every discrete topological group is CLI. -/
@[to_additive TopologicalAddGroup.instIsAddCLIOfDiscreteTopology]
instance (priority := 100) instIsCLIOfDiscreteTopology {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [DiscreteTopology G] : IsCLI G := by
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  refine ⟨⟨fun {ℱ} hℱ ↦ ?_⟩⟩
  obtain ⟨A, hA, hAA⟩ := Filter.mem_prod_self_iff.mp
    (hℱ.2 (preimage_mem_comap ((isOpen_discrete ({1} : Set G)).mem_nhds rfl)))
  obtain ⟨g, hg⟩ := hℱ.1.nonempty_of_mem hA
  refine ⟨g, ?_⟩
  change ℱ ≤ 𝓝 g; rw [nhds_discrete, Filter.le_pure_iff]
  exact mem_of_superset hA fun x hx ↦
    (inv_mul_eq_one.mp (Set.mem_singleton_iff.mp (hAA (Set.mk_mem_prod hg hx)))).symm

/-- Every compact topological group is CLI. -/
@[to_additive TopologicalAddGroup.instIsAddCLIOfCompactSpace]
instance (priority := 100) instIsCLIOfCompactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] : IsCLI G :=
  ⟨by let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G; exact inferInstance⟩

/-- Every Raïkov-complete SIN topological group is CLI. -/
@[to_additive TopologicalAddGroup.isAddCLI_of_isSINAddGroup]
theorem isCLI_of_isSINGroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [IsSINGroup G] [IsRaikovComplete G] : IsCLI G := by
  refine ⟨?_⟩
  rw [leftUniformSpace_eq_rightUniformSpace, ← twoSidedUniformSpace_eq_rightUniformSpace]
  exact IsRaikovComplete.completeSpace_twoSided

/-- Every Polish commutative topological group is CLI. -/
@[to_additive TopologicalAddGroup.isAddCLI_of_addCommGroup]
theorem isCLI_of_commGroup (G : Type*) [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [PolishSpace G] : IsCLI G := isCLI_of_isSINGroup

end Permanence

section OpenSubgroupExtension

/-- Open-subgroup invariance of `IsCLI`: for any `U : OpenSubgroup G`, `U` is CLI iff `G` is. -/
@[to_additive TopologicalAddGroup.isAddCLI_openAddSubgroup_iff]
theorem isCLI_openSubgroup_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (U : OpenSubgroup G) : IsCLI U.toSubgroup ↔ IsCLI G := by
  refine ⟨fun hU ↦ ?_, fun _ ↦ IsCLI.of_isClosed_subgroup U.isClosed⟩
  let _ : UniformSpace G := IsTopologicalGroup.leftUniformSpace G
  refine ⟨⟨fun {ℱ} hℱ ↦ ?_⟩⟩
  obtain ⟨A, hA, hAA⟩ := Filter.mem_prod_self_iff.mp (hℱ.2 (preimage_mem_comap U.mem_nhds_one))
  obtain ⟨g₀, hg₀⟩ := hℱ.1.nonempty_of_mem hA
  let φ : U.toSubgroup → G := fun u ↦ g₀ * (u : G)
  have hA_range : A ⊆ Set.range φ := fun x hx ↦
    ⟨⟨g₀⁻¹ * x, hAA (Set.mk_mem_prod hg₀ hx)⟩, mul_inv_cancel_left g₀ x⟩
  let 𝒢 : Filter U.toSubgroup := comap φ ℱ
  have h𝒢_neBot : 𝒢.NeBot := comap_neBot fun S hS ↦ by
    obtain ⟨x, hxS, hxA⟩ := hℱ.1.nonempty_of_mem (inter_mem hS hA)
    obtain ⟨u, rfl⟩ := hA_range hxA; exact ⟨u, hxS⟩
  have h𝒢_cauchy : @Cauchy U.toSubgroup (IsTopologicalGroup.leftUniformSpace U.toSubgroup) 𝒢 := by
    refine ⟨h𝒢_neBot, ((𝓝 (1 : U.toSubgroup)).basis_sets.comap
      (fun q : U.toSubgroup × U.toSubgroup ↦ q.1⁻¹ * q.2)).ge_iff.mpr fun W hW ↦ ?_⟩
    rw [nhds_induced, mem_comap] at hW; obtain ⟨V, hV_nhds, hVW⟩ := hW
    obtain ⟨B, hB, hBB⟩ := Filter.mem_prod_self_iff.mp (hℱ.2 (preimage_mem_comap hV_nhds))
    exact Filter.mem_prod_self_iff.mpr ⟨φ ⁻¹' B, preimage_mem_comap hB, fun ⟨u₁, u₂⟩ ⟨hu₁, hu₂⟩ ↦
      hVW (by simpa [φ, mul_inv_rev, mul_assoc] using hBB (Set.mk_mem_prod hu₁ hu₂))⟩
  obtain ⟨u₀, hu₀⟩ := @CompleteSpace.complete U.toSubgroup
    (IsTopologicalGroup.leftUniformSpace U.toSubgroup) hU.completeSpace_left 𝒢 h𝒢_cauchy
  exact ⟨φ u₀, (map_comap_of_mem (mem_of_superset hA hA_range)).symm.trans_le
    ((map_mono hu₀).trans ((continuous_const.mul continuous_subtype_val).tendsto u₀))⟩

private lemma min_one_le_add_min_one {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ≤ a + b) :
    min c 1 ≤ min a 1 + min b 1 := by
  rcases le_total a 1 with h1 | h1 <;> rcases le_total b 1 with h2 | h2
  · rw [min_eq_left h1, min_eq_left h2]; exact (min_le_left c 1).trans hc
  · rw [min_eq_left h1, min_eq_right h2]; exact (min_le_right c 1).trans (by linarith)
  · rw [min_eq_right h1, min_eq_left h2]; exact (min_le_right c 1).trans (by linarith)
  · rw [min_eq_right h1, min_eq_right h2]; exact (min_le_right c 1).trans (by linarith)

/-- Explicit bounded-by-`1` left-invariant complete metric extension from an open subgroup `U` to
`G` on any first-countable `T0Space` topological group. -/
@[to_additive TopologicalAddGroup.exists_complete_leftInvariant_metric_of_openAddSubgroup]
theorem exists_complete_leftInvariant_metric_of_openSubgroup
    {G : Type*} [Group G] [t : TopologicalSpace G] [IsTopologicalGroup G]
    [FirstCountableTopology G] [T0Space G] (U : OpenSubgroup G) [IsCLI U.toSubgroup] :
    ∃ m : MetricSpace G, m.toUniformSpace.toTopologicalSpace = t ∧
      IsLeftInvariantDist (@dist G m.toDist) ∧ @CompleteSpace G m.toUniformSpace ∧
      ∀ x y : G, @dist G m.toDist x y ≤ 1 := by
  classical
  have _ : FirstCountableTopology U.toSubgroup :=
    Topology.IsInducing.subtypeVal.firstCountableTopology
  obtain ⟨mU, hmU_top, hmU_inv, _⟩ :=
    (isCLI_iff_exists_complete_leftInvariant_metricSpace U.toSubgroup).mp ‹IsCLI U.toSubgroup›
  let φ : G → ℝ := fun z ↦
    if hz : z ∈ U then min (@dist U.toSubgroup mU.toDist 1 ⟨z, hz⟩) 1 else 1
  let dG : G → G → ℝ := fun x y ↦ φ (x⁻¹ * y)
  have hφ_nn : ∀ z : G, 0 ≤ φ z := fun z ↦ by
    dsimp [φ]; split_ifs with hz
    exacts [le_min (@dist_nonneg U.toSubgroup mU.toPseudoMetricSpace 1 ⟨z, hz⟩) zero_le_one,
      zero_le_one]
  have hφ_le : ∀ z : G, φ z ≤ 1 := fun z ↦ by
    dsimp [φ]; split_ifs with hz; exacts [min_le_right _ _, le_rfl]
  have hφ_one : φ 1 = 0 := by
    simp [φ, show @dist U.toSubgroup mU.toDist 1 ⟨1, U.one_mem⟩ = 0 from
      @dist_self U.toSubgroup mU.toPseudoMetricSpace 1]
  have hφ_inv : ∀ z : G, φ z = φ z⁻¹ := fun z ↦ by
    by_cases hz : z ∈ U
    · have hzi : z⁻¹ ∈ U := U.inv_mem hz
      let u : U.toSubgroup := ⟨z, hz⟩
      have hdu : @dist U.toSubgroup mU.toDist 1 u = @dist U.toSubgroup mU.toDist 1 ⟨z⁻¹, hzi⟩ :=
        (@dist_comm U.toSubgroup mU.toPseudoMetricSpace 1 u).trans
          ((hmU_inv u 1 u⁻¹).symm.trans (by simp [u]; rfl))
      simp [φ, hz, hzi, u, hdu]
    · simp [φ, hz, show z⁻¹ ∉ U from fun hzi ↦ hz (inv_inv z ▸ U.inv_mem hzi)]
  have hφ_mul : ∀ a b : G, φ (a * b) ≤ φ a + φ b := fun a b ↦ by
    by_cases ha : a ∈ U
    · by_cases hb : b ∈ U
      · have hab : a * b ∈ U := U.mul_mem ha hb
        let u₁ : U.toSubgroup := ⟨a, ha⟩; let u₂ : U.toSubgroup := ⟨b, hb⟩
        have htriU : @dist U.toSubgroup mU.toDist 1 ⟨a * b, hab⟩ ≤
            @dist U.toSubgroup mU.toDist 1 u₁ + @dist U.toSubgroup mU.toDist 1 u₂ := by
          change @dist U.toSubgroup mU.toDist 1 (u₁ * u₂) ≤ _
          refine (@dist_triangle U.toSubgroup mU.toPseudoMetricSpace 1 u₁ (u₁ * u₂)).trans_eq ?_
          rw [show @dist U.toSubgroup mU.toDist u₁ (u₁ * u₂) =
            @dist U.toSubgroup mU.toDist (u₁ * 1) (u₁ * u₂) by simp, hmU_inv 1 u₂ u₁]
        simpa [φ, ha, hb, hab, u₁, u₂] using min_one_le_add_min_one
          (@dist_nonneg U.toSubgroup mU.toPseudoMetricSpace 1 u₁)
          (@dist_nonneg U.toSubgroup mU.toPseudoMetricSpace 1 u₂) htriU
      · linarith [hφ_le (a * b), hφ_nn a, show φ b = 1 by simp [φ, hb]]
    · linarith [hφ_le (a * b), hφ_nn b, show φ a = 1 by simp [φ, ha]]
  have hdG_eq_zero : ∀ x y : G, dG x y = 0 → x = y := fun x y h0 ↦ by
    by_cases hxy : x⁻¹ * y ∈ U
    · simp only [dG, φ, hxy, ↓reduceDIte] at h0
      have hdu0 : @dist U.toSubgroup mU.toDist 1 ⟨x⁻¹ * y, hxy⟩ = 0 := by
        rcases le_total (@dist U.toSubgroup mU.toDist 1 ⟨x⁻¹ * y, hxy⟩) 1 with hle | hle
        · rwa [min_eq_left hle] at h0
        · exact absurd (min_eq_right hle ▸ h0) one_ne_zero
      exact inv_mul_eq_one.mp
        (congrArg Subtype.val ((@dist_eq_zero U.toSubgroup mU 1 ⟨x⁻¹ * y, hxy⟩).mp hdu0).symm)
    · simp [dG, φ, hxy] at h0
  have hdG_open : ∀ s : Set G,
      IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, dG x y < ε → y ∈ s := fun s ↦ by
    refine ⟨fun hs x hx ↦ ?_, fun hs ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_⟩
    · have hpre : IsOpen ((fun u : U.toSubgroup ↦ x * (u : G)) ⁻¹' s) :=
        hs.preimage (continuous_const.mul continuous_subtype_val)
      rw [← hmU_top] at hpre
      obtain ⟨r, hr_pos, hr_ball⟩ :=
        (@Metric.isOpen_iff U.toSubgroup mU.toPseudoMetricSpace).mp hpre 1 (by simpa using hx)
      refine ⟨min r 1, lt_min hr_pos zero_lt_one, fun y hy ↦ ?_⟩
      by_cases hxy : x⁻¹ * y ∈ U
      · simp only [dG, φ, hxy, ↓reduceDIte] at hy
        have hy_lt_r : @dist U.toSubgroup mU.toDist 1 ⟨x⁻¹ * y, hxy⟩ < r := by
          rcases le_total (@dist U.toSubgroup mU.toDist 1 ⟨x⁻¹ * y, hxy⟩) 1 with hle | hle
          · exact (min_eq_left hle ▸ hy).trans_le (min_le_left r 1)
          · exact absurd ((min_eq_right hle ▸ hy).trans_le (min_le_right r 1)) (lt_irrefl 1)
        have hball : (⟨x⁻¹ * y, hxy⟩ : U.toSubgroup) ∈
            @Metric.ball U.toSubgroup mU.toPseudoMetricSpace 1 r := by
          rw [Metric.mem_ball, @dist_comm U.toSubgroup mU.toPseudoMetricSpace]; exact hy_lt_r
        simpa [mul_inv_cancel_left] using hr_ball hball
      · simp only [dG, φ, hxy, ↓reduceDIte] at hy
        exact absurd (hy.trans_le (min_le_right r 1)) (lt_irrefl 1)
    · obtain ⟨ε, hε_pos, hε_sub⟩ := hs x hx
      let B : Set U.toSubgroup := @Metric.ball U.toSubgroup mU.toPseudoMetricSpace 1 (min ε 1)
      have hB_open_G : IsOpen ((Subtype.val : U.toSubgroup → G) '' B) :=
        U.isOpen.isOpenMap_subtype_val B
          (hmU_top ▸ @Metric.isOpen_ball U.toSubgroup mU.toPseudoMetricSpace 1 _)
      have h1B : (1 : G) ∈ (Subtype.val : U.toSubgroup → G) '' B :=
        ⟨1, @Metric.mem_ball_self U.toSubgroup mU.toPseudoMetricSpace 1 _
          (lt_min hε_pos zero_lt_one), rfl⟩
      have hnhds : (fun g : G ↦ x * g) '' ((Subtype.val : U.toSubgroup → G) '' B) ∈ 𝓝 x := by
        simpa using (Homeomorph.mulLeft x).isOpenMap.image_mem_nhds (hB_open_G.mem_nhds h1B)
      refine mem_of_superset hnhds ?_
      rintro _ ⟨_, ⟨u, huB, rfl⟩, rfl⟩
      refine hε_sub (x * (u : G)) ?_
      have hdu : @dist U.toSubgroup mU.toDist 1 u < min ε 1 := by
        rw [Metric.mem_ball, @dist_comm U.toSubgroup mU.toPseudoMetricSpace] at huB; exact huB
      have hd_eq : dG x (x * (u : G)) = min (@dist U.toSubgroup mU.toDist 1 u) 1 := by
        change φ (x⁻¹ * (x * (u : G))) = _; rw [inv_mul_cancel_left]; simp [φ]
      exact hd_eq.trans_lt ((min_le_left _ _).trans_lt (hdu.trans_le (min_le_left _ _)))
  let mG : MetricSpace G := MetricSpace.ofDistTopology dG
    (fun x ↦ by dsimp [dG]; rw [inv_mul_cancel, hφ_one])
    (fun x y ↦ by dsimp [dG]; rw [hφ_inv, mul_inv_rev, inv_inv])
    (fun x y z ↦ by simpa [dG, mul_assoc] using hφ_mul (x⁻¹ * y) (y⁻¹ * z)) hdG_open hdG_eq_zero
  have hmG_inv : IsLeftInvariantDist (@dist G mG.toDist) :=
    fun x y g ↦ by change φ ((g * x)⁻¹ * (g * y)) = φ (x⁻¹ * y); simp [mul_assoc]
  have hmG_unif : mG.toUniformSpace = IsTopologicalGroup.leftUniformSpace G :=
    (metricSpace_toUniformSpace_eq_leftUniformSpace_iff_toTopologicalSpace_eq mG hmG_inv).mpr rfl
  exact ⟨mG, rfl, hmG_inv,
    hmG_unif ▸ ((isCLI_openSubgroup_iff U).mp ‹IsCLI U.toSubgroup›).completeSpace_left,
    fun x y ↦ hφ_le (x⁻¹ * y)⟩

end OpenSubgroupExtension

end TopologicalGroup

namespace ContinuousMulEquiv

/-- Invariance of `TopologicalGroup.IsCLI` across a topological group isomorphism. -/
theorem isCLI_iff {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (e : G ≃ₜ* H) :
    TopologicalGroup.IsCLI G ↔ TopologicalGroup.IsCLI H := TopologicalGroup.isCLI_congr e

end ContinuousMulEquiv

namespace TopologicalAddGroup

/-- The additive topological group `ℝ` is CLI. -/
theorem isAddCLI_real : IsAddCLI ℝ := isAddCLI_of_addCommGroup ℝ

end TopologicalAddGroup

namespace TopologicalGroup

/-- The multiplicative topological group `Multiplicative ℝ` is CLI. -/
theorem isCLI_multiplicative_real : IsCLI (Multiplicative ℝ) := by
  have _ : PolishSpace (Multiplicative ℝ) :=
    (Homeomorph.isClosedEmbedding (Homeomorph.refl ℝ) :
      IsClosedEmbedding (Multiplicative.toAdd : Multiplicative ℝ → ℝ)).polishSpace
  exact isCLI_of_commGroup (Multiplicative ℝ)

private def cyclePermNat (n : ℕ) : Equiv.Perm ℕ where
  toFun k := if k < n then k + 1 else if k = n then 0 else k
  invFun k := if k = 0 then n else if k ≤ n then k - 1 else k
  left_inv k := by
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · have hk2 : k + 1 ≤ n := hlt; simp [hlt, hk2]
    · simp
    · simp [not_lt.mpr hgt.le, hgt.ne', show ¬ k = 0 by omega, not_le.mpr hgt]
  right_inv k := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hkn : k ≤ n
      · simp [hk0, hkn, show k - 1 < n by omega, show k - 1 + 1 = k by omega]
      · simp [hk0, hkn, show ¬ k < n by omega, show ¬ k = n by omega]

private lemma cyclePermNat_lt {n k : ℕ} (h : k < n) : cyclePermNat n k = k + 1 := by
  simp [cyclePermNat, h]

section
open PaperLib.Metric (DiscreteZeroOne PointwiseIsometryGroup)

/-- **Sharpness counterexample (`Sym(ℕ)`)**: the pointwise isometry group
`PaperLib.Metric.PointwiseIsometryGroup (PaperLib.Metric.DiscreteZeroOne ℕ)` is a Polish
(hence Raïkov-complete) topological group that is **not** CLI. -/
theorem not_isCLI_pointwiseIsometryGroup_discreteZeroOne_nat :
    ¬ IsCLI (PointwiseIsometryGroup (DiscreteZeroOne ℕ)) := by
  intro hCLI
  let u : ℕ → PointwiseIsometryGroup (DiscreteZeroOne ℕ) :=
    fun n ↦ DiscreteZeroOne.ofPerm (cyclePermNat n)
  have hu_left : ∀ U ∈ 𝓝 (1 : PointwiseIsometryGroup (DiscreteZeroOne ℕ)),
      ∃ N, ∀ m ≥ N, ∀ n ≥ N, (u m)⁻¹ * u n ∈ U := fun U hU ↦ by
    obtain ⟨F, hFU⟩ :=
      PointwiseIsometryGroup.exists_finiteStabilizer_subset_of_mem_nhds_one hU
    refine ⟨F.sup DiscreteZeroOne.val + 1, fun m hm n hn ↦ hFU ?_⟩
    rw [SetLike.mem_coe, PointwiseIsometryGroup.mem_finiteStabilizer_iff]
    intro x hx
    have hx_lt_m := lt_of_le_of_lt (Finset.le_sup (f := DiscreteZeroOne.val) hx) hm
    have hx_lt_n := lt_of_le_of_lt (Finset.le_sup (f := DiscreteZeroOne.val) hx) hn
    have hum : u m x = DiscreteZeroOne.ofVal (x.val + 1) := by
      rw [← DiscreteZeroOne.ofVal_val x, DiscreteZeroOne.ofPerm_ofVal,
        cyclePermNat_lt hx_lt_m]
    have hun : u n x = DiscreteZeroOne.ofVal (x.val + 1) := by
      rw [← DiscreteZeroOne.ofVal_val x, DiscreteZeroOne.ofPerm_ofVal,
        cyclePermNat_lt hx_lt_n]
    rw [PointwiseIsometryGroup.mul_apply, hun, ← hum,
      PointwiseIsometryGroup.inv_apply_self]
  obtain ⟨g, hg⟩ := (isCLI_iff_cauchySeq_tendsto_left _).mp hCLI u hu_left
  let k : ℕ := (g⁻¹ (DiscreteZeroOne.ofVal 0)).val
  have hgk : g (DiscreteZeroOne.ofVal k) = DiscreteZeroOne.ofVal 0 := by simp [k]
  have hconv_k : Tendsto (fun n ↦ u n (DiscreteZeroOne.ofVal k)) atTop
      (𝓝 (DiscreteZeroOne.ofVal 0)) :=
    hgk ▸ (PointwiseIsometryGroup.tendsto_nhds_iff.mp hg) (DiscreteZeroOne.ofVal k)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hconv_k.eventually ((isOpen_discrete {_}).mem_nhds rfl))
  let n : ℕ := max N₀ (k + 1)
  have hn_eq : u n (DiscreteZeroOne.ofVal k) = DiscreteZeroOne.ofVal 0 :=
    hN₀ n (le_max_left _ _)
  have hk_lt_n : k < n := lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _)
  have hn_succ : u n (DiscreteZeroOne.ofVal k) =
      DiscreteZeroOne.ofVal (k + 1) := by simp [u, cyclePermNat_lt hk_lt_n]
  exact Nat.succ_ne_zero k (congrArg DiscreteZeroOne.val (hn_succ.symm.trans hn_eq))

/-- `PaperLib.Metric.PointwiseIsometryGroup (PaperLib.Metric.DiscreteZeroOne ℕ)` separates
Raïkov completeness (and even the Polish group property) from `IsCLI`. -/
theorem polishSpace_and_not_isCLI_pointwiseIsometryGroup_discreteZeroOne_nat :
    PolishSpace (PointwiseIsometryGroup (DiscreteZeroOne ℕ)) ∧
      IsRaikovComplete (PointwiseIsometryGroup (DiscreteZeroOne ℕ)) ∧
      ¬ IsCLI (PointwiseIsometryGroup (DiscreteZeroOne ℕ)) :=
  ⟨inferInstance, inferInstance, not_isCLI_pointwiseIsometryGroup_discreteZeroOne_nat⟩

end

end TopologicalGroup
