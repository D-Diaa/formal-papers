module

public import PaperLib.Dynamics.Minimal.Equicontinuous.Coalescence
public import PaperLib.Dynamics.Minimal.Equicontinuous.Witnesses
public import PaperLib.Dynamics.OrbitEquivalence.Profinite
public import PaperLib.Topology.Instances.CantorSpace
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Sets.Closeds

import PaperLib.Topology.Instances.BrouwerCantor
import Mathlib.Topology.Separation.Regular

/-!
# Cantor Actions: Clopen Orbits, Adapted Neighborhood Bases, and Return Equivalence

This module develops foundational topological and dynamical infrastructure for minimal
equicontinuous actions of groups on Cantor and compact zero-dimensional Hausdorff spaces
(cf. Auslander 1988; Dyer–Hurder–Lukina, *Topology Appl.* 2016; Hurder–Lukina, *Ergodic Theory
Dynam. Systems* 2021):

1. **Equicontinuity via finite clopen orbits**: for a continuous group action on a compact
   Hausdorff totally disconnected space, uniform equicontinuity, equicontinuity, and profiniteness
   (`MulAction.IsProfiniteAction`) are each equivalent to every clopen subset having finite
   $G$-orbit (`PaperLib.MulAction.isEquicontinuous_iff_forall_finite_clopen_orbit`,
   `PaperLib.MulAction.isEquicontinuous_iff_isProfiniteAction`).
2. **Adapted clopen sets and stabilizer subgroups**: `PaperLib.MulAction.IsAdapted`, its stabilizer
   characterization `g ∈ stabilizer G U ↔ (g • U ∩ U).Nonempty`, finite-index stabilizers under
   minimality and compactness, strict stabilizer inclusions under minimality (noting that strict
   inclusion can fail without minimality, e.g. for trivial actions), and existence of adapted clopen
   neighborhoods inside any neighborhood of a point.
3. **Adapted neighborhood bases**: `PaperLib.MulAction.AdaptedBasis` bundling a descending sequence
   of adapted clopen neighborhoods of a point $x$ intersecting to $\{x\}$, the induced subgroup
   chain `stabilizerChain`, and existence of (strictly decreasing) adapted bases under
   first-countability and non-isolation (`PaperLib.MulAction.exists_adaptedBasis`,
   `PaperLib.MulAction.exists_strictAnti_adaptedBasis`).
4. **Isomorphism and return equivalence**: `PaperLib.MulAction.AreIsomorphic`, the holonomy group
   `PaperLib.MulAction.holonomyGroup` on an adapted clopen subset (preserving compactness,
   Hausdorffness, total disconnectedness, minimality, and uniform equicontinuity), and
   `PaperLib.MulAction.AreReturnEquivalent`.

## Main definitions

- `PaperLib.MulAction.IsAdapted`, `PaperLib.MulAction.IsAdapted.toClopens`
- `PaperLib.MulAction.AdaptedBasis`, `PaperLib.MulAction.AdaptedBasis.stabilizerChain`
- `PaperLib.MulAction.AreIsomorphic`, `PaperLib.MulAction.adaptedHomeomorph`,
  `PaperLib.MulAction.holonomyHom`, `PaperLib.MulAction.holonomyGroup`,
  `PaperLib.MulAction.AreReturnEquivalent`
- `PaperLib.Dynamics.odometerMulAction`

## Main results

- `PaperLib.MulAction.IsUniformEquicontinuous.finite_range_smul_clopen`,
  `PaperLib.MulAction.isUniformEquicontinuous_iff_forall_finite_clopen_orbit`,
  `PaperLib.MulAction.isEquicontinuous_iff_forall_finite_clopen_orbit`,
  `PaperLib.MulAction.IsEquicontinuous.finite_range_smul_clopen`,
  `PaperLib.MulAction.isProfiniteAction_iff_forall_finite_clopen_orbit`,
  `PaperLib.MulAction.isUniformEquicontinuous_iff_isProfiniteAction`,
  `PaperLib.MulAction.isEquicontinuous_iff_isProfiniteAction`
- `PaperLib.MulAction.IsAdapted.mem_stabilizer_iff`, `PaperLib.MulAction.IsAdapted.smul`,
  `PaperLib.MulAction.IsAdapted.stabilizer_smul`, `PaperLib.MulAction.IsAdapted.disjoint_or_eq`,
  `PaperLib.MulAction.IsAdapted.inter`, `PaperLib.MulAction.IsAdapted.stabilizer_mono`,
  `PaperLib.MulAction.IsAdapted.stabilizer_lt_of_ssubset`,
  `PaperLib.MulAction.IsAdapted.finiteIndex_stabilizer`,
  `PaperLib.MulAction.exists_isAdapted_subset_of_finite_clopen_orbit`,
  `PaperLib.MulAction.exists_isAdapted_subset_of_isEquicontinuous`
- `PaperLib.MulAction.AdaptedBasis.stabilizerChain_antitone`,
  `PaperLib.MulAction.AdaptedBasis.stabilizerChain_strictAnti`,
  `PaperLib.MulAction.AdaptedBasis.mem_nhds_of_iInter_eq_singleton`,
  `PaperLib.MulAction.exists_adaptedBasis`, `PaperLib.MulAction.exists_strictAnti_adaptedBasis`
- `PaperLib.MulAction.AreIsomorphic.refl`, `PaperLib.MulAction.AreIsomorphic.symm`,
  `PaperLib.MulAction.AreIsomorphic.trans`, `PaperLib.MulAction.IsAdapted.isMinimal_holonomyGroup`,
  `PaperLib.MulAction.IsAdapted.isUniformEquicontinuous_holonomyGroup`,
  `PaperLib.MulAction.AreReturnEquivalent.refl`, `PaperLib.MulAction.AreReturnEquivalent.symm`,
  `PaperLib.MulAction.AreIsomorphic.areReturnEquivalent`
- `PaperLib.Dynamics.isMinimal_odometerMulAction`,
  `PaperLib.Dynamics.isUniformEquicontinuous_odometerMulAction`
-/

public section

open Filter Set Topology TopologicalSpace
open scoped Pointwise Uniformity

open _root_.MulAction

namespace PaperLib.MulAction

/-! ### Section 1: Finite Clopen Orbits and Equicontinuity -/

section ClopenOrbits

/-- If a group $G$ acts uniformly equicontinuously on a compact uniform space $X$, then
every clopen subset of $X$ has finite $G$-orbit. -/
theorem IsUniformEquicontinuous.finite_range_smul_clopen {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [MulAction G X] [IsUniformEquicontinuous G X] (U : Clopens X) :
    (Set.range fun g : G ↦ g • (U : Set X)).Finite := by
  classical
  let W : Set (X × X) := ((U : Set X) ×ˢ (U : Set X)) ∪ ((Uᶜ : Clopens X) ×ˢ (Uᶜ : Clopens X))
  have hW_open : IsOpen W :=
    (U.isOpen.prod U.isOpen).union ((Uᶜ : Clopens X).isOpen.prod (Uᶜ : Clopens X).isOpen)
  have hW_diag : Set.diagonal X ⊆ W := by
    rintro ⟨x, y⟩ hxy
    rw [Set.mem_diagonal_iff] at hxy
    obtain rfl : x = y := hxy
    by_cases hx : x ∈ (U : Set X)
    · exact Or.inl ⟨hx, hx⟩
    · exact Or.inr ⟨hx, hx⟩
  have hW_ent : W ∈ 𝓤 X := nhdsSet_diagonal_eq_uniformity (α := X) ▸ hW_open.mem_nhdsSet.mpr hW_diag
  obtain ⟨E, hE_ent, hE⟩ :=
    (isUniformEquicontinuous_iff_entourage (M := G) (X := X)).mp ‹_› W hW_ent
  let B : X → Set X := fun x ↦ interior (SetRel.ball E x)
  have hB_open : ∀ x : X, IsOpen (B x) := fun _ ↦ isOpen_interior
  have hB_mem : ∀ x : X, x ∈ B x := fun x ↦
    mem_interior_iff_mem_nhds.mpr (SetRel.ball_mem_nhds x hE_ent)
  have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, B x := fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hB_mem x⟩
  obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover B hB_open hcov
  let tag : G → Finset X := fun g ↦ S.filter (fun x ↦ x ∈ g • (U : Set X))
  have htag_inj : ∀ g₁ g₂ : G, tag g₁ = tag g₂ → g₁ • (U : Set X) = g₂ • (U : Set X) := by
    intro g₁ g₂ htag
    have hconst : ∀ g : G, ∀ x ∈ S, ∀ y ∈ B x, y ∈ g • (U : Set X) ↔ x ∈ g • (U : Set X) := by
      intro g x _ y hy
      have hxy_E : (y, x) ∈ E := SetRel.mem_ball.mp (interior_subset hy)
      have hW_pair := hE hxy_E g⁻¹
      simp only [Set.mem_smul_set_iff_inv_smul_mem]
      rcases hW_pair with ⟨hyU, hxU⟩ | ⟨hyUc, hxUc⟩
      · exact iff_of_true hyU hxU
      · exact iff_of_false hyUc hxUc
    ext y
    obtain ⟨x, hxS, hyBx⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.mem_univ y))
    have htag_mem : x ∈ tag g₁ ↔ x ∈ tag g₂ := by rw [htag]
    simp only [tag, Finset.mem_filter, hxS, true_and] at htag_mem
    exact (hconst g₁ x hxS y hyBx).trans (htag_mem.trans (hconst g₂ x hxS y hyBx).symm)
  let pick : Finset X → Set X := fun A ↦
    if h : ∃ g : G, tag g = A then h.choose • (U : Set X) else ∅
  refine (Set.finite_range (fun A : S.powerset ↦ pick A.1)).subset ?_
  rintro _ ⟨g, rfl⟩
  have hmem : tag g ∈ S.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  refine ⟨⟨tag g, hmem⟩, ?_⟩
  have hex : ∃ g' : G, tag g' = tag g := ⟨g, rfl⟩
  change (if h : ∃ g' : G, tag g' = tag g then h.choose • (U : Set X) else ∅) = g • (U : Set X)
  rw [dite_eq_left hex]
  exact htag_inj hex.choose g hex.choose_spec

/-- If a group $G$ acts continuously on a compact Hausdorff totally disconnected space $X$ and
every clopen subset of $X$ has finite $G$-orbit, then the action is uniformly equicontinuous. -/
theorem isUniformEquicontinuous_of_forall_finite_clopen_orbit {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [MulAction G X] [ContinuousConstSMul G X]
    (hfin : ∀ U : Clopens X, (Set.range fun g : G ↦ g • (U : Set X)).Finite) :
    IsUniformEquicontinuous G X := by
  classical
  rw [isUniformEquicontinuous_iff_entourage]
  intro V hV_ent
  obtain ⟨W, hW_ent, hW_symm, hWW⟩ := comp_symm_mem_uniformity_sets hV_ent
  have hclopen_nhd : ∀ x : X, ∃ C : Clopens X, x ∈ C ∧ (C : Set X) ⊆ SetRel.ball W x := by
    intro x
    obtain ⟨s, ⟨hs_cl, hxs⟩, hsW⟩ :=
      (nhds_basis_isClopen x).mem_iff.mp (SetRel.ball_mem_nhds x hW_ent)
    exact ⟨⟨s, hs_cl⟩, hxs, hsW⟩
  choose C hxC hCW using hclopen_nhd
  have hcov : (Set.univ : Set X) ⊆ ⋃ x : X, (C x : Set X) :=
    fun x _ ↦ Set.mem_iUnion.mpr ⟨x, hxC x⟩
  obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (C x : Set X))
    (fun x ↦ (C x).isOpen) hcov
  have hfin_clopen : ∀ U : Clopens X, (Set.range fun g : G ↦ smulClopen g U).Finite := by
    intro U
    have himg : ((fun A : Clopens X ↦ (A : Set X)) ''
        Set.range fun g : G ↦ smulClopen g U).Finite := by
      rw [← Set.range_comp]
      simpa only [Function.comp_def, coe_smulClopen] using hfin U
    exact himg.of_finite_image SetLike.coe_injective.injOn
  let F : Finset (Clopens X) := S.biUnion fun x ↦ (hfin_clopen (C x)).toFinset
  have hF_smul : ∀ g : G, ∀ A ∈ F, smulClopen g A ∈ F := by
    intro g A hA
    rw [Finset.mem_biUnion] at hA ⊢
    obtain ⟨x, hxS, hAx⟩ := hA
    rw [Set.Finite.mem_toFinset] at hAx
    obtain ⟨g', rfl⟩ := hAx
    exact ⟨x, hxS, (Set.Finite.mem_toFinset _).mpr ⟨g * g', smulClopen_mul g g' (C x)⟩⟩
  let E : Set (X × X) := ⋃ x : X, ((clopenAtom F x : Clopens X) : Set X) ×ˢ
    ((clopenAtom F x : Clopens X) : Set X)
  have hE_open : IsOpen E := isOpen_iUnion fun x ↦
    (clopenAtom F x).isOpen.prod (clopenAtom F x).isOpen
  have hE_diag : Set.diagonal X ⊆ E := by
    rintro ⟨x, y⟩ hxy
    rw [Set.mem_diagonal_iff] at hxy
    obtain rfl : x = y := hxy
    exact Set.mem_iUnion.mpr ⟨x, mem_clopenAtom_self F x, mem_clopenAtom_self F x⟩
  have hE_ent : E ∈ 𝓤 X := nhdsSet_diagonal_eq_uniformity (α := X) ▸ hE_open.mem_nhdsSet.mpr hE_diag
  refine ⟨E, hE_ent, fun y z hyz g ↦ ?_⟩
  obtain ⟨w, hyw, hzw⟩ := Set.mem_iUnion.mp hyz
  obtain ⟨x, hxS, hgx⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.mem_univ (g • y)))
  have hCxF : C x ∈ F :=
    Finset.mem_biUnion.mpr ⟨x, hxS, (Set.Finite.mem_toFinset _).mpr ⟨1, smulClopen_one (C x)⟩⟩
  have hsmul_mem : smulClopen g⁻¹ (C x) ∈ F := hF_smul g⁻¹ (C x) hCxF
  have hy_mem : y ∈ smulClopen g⁻¹ (C x) := by
    rw [mem_smulClopen_iff, inv_inv]
    exact hgx
  have hz_mem : z ∈ smulClopen g⁻¹ (C x) :=
    ((mem_clopenAtom_iff F w z).mp hzw _ hsmul_mem).mpr
      (((mem_clopenAtom_iff F w y).mp hyw _ hsmul_mem).mp hy_mem)
  have hgz : g • z ∈ (C x : Set X) := by
    rwa [mem_smulClopen_iff, inv_inv] at hz_mem
  have hxy_W : (g • y, x) ∈ W := hCW x hgx
  have _ : SetRel.IsSymm W := hW_symm
  have hxz_W : (x, g • z) ∈ W := SetRel.symm W (hCW x hgz)
  exact hWW (SetRel.prodMk_mem_comp hxy_W hxz_W)

/-- For a continuous group action on a compact Hausdorff totally disconnected uniform space, uniform
equicontinuity is equivalent to every clopen subset having finite $G$-orbit. -/
theorem isUniformEquicontinuous_iff_forall_finite_clopen_orbit {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    IsUniformEquicontinuous G X ↔ ∀ U : Clopens X, (Set.range fun g : G ↦ g • (U : Set X)).Finite :=
  ⟨fun h U ↦ by
    let _ : IsUniformEquicontinuous G X := h
    exact IsUniformEquicontinuous.finite_range_smul_clopen U,
   isUniformEquicontinuous_of_forall_finite_clopen_orbit⟩

/-- For a continuous group action on a compact Hausdorff totally disconnected uniform space,
equicontinuity is equivalent to every clopen subset having finite $G$-orbit. -/
theorem isEquicontinuous_iff_forall_finite_clopen_orbit {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    IsEquicontinuous G X ↔ ∀ U : Clopens X, (Set.range fun g : G ↦ g • (U : Set X)).Finite :=
  (isEquicontinuous_iff_isUniformEquicontinuous (M := G) (X := X)).trans
    isUniformEquicontinuous_iff_forall_finite_clopen_orbit

/-- Every equicontinuous group action on a compact uniform space has finite clopen orbits (without
assuming `[ContinuousConstSMul G X]` separately, as equicontinuity implies it). -/
theorem IsEquicontinuous.finite_range_smul_clopen {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [MulAction G X] [IsEquicontinuous G X] (U : Clopens X) :
    (Set.range fun g : G ↦ g • (U : Set X)).Finite := by
  have : IsUniformEquicontinuous G X :=
    (isEquicontinuous_iff_isUniformEquicontinuous (M := G) (X := X)).mp ‹_›
  exact IsUniformEquicontinuous.finite_range_smul_clopen U

/-- A continuous group action is profinite (`MulAction.IsProfiniteAction`) if and only if every
clopen subset has finite `G`-orbit. -/
theorem isProfiniteAction_iff_forall_finite_clopen_orbit {G X : Type*} [Group G]
    [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X] :
    IsProfiniteAction G X ↔ ∀ U : Clopens X, (Set.range fun g : G ↦ g • (U : Set X)).Finite := by
  rw [isProfiniteAction_iff]
  refine forall_congr' fun U ↦ ?_
  have himg : Set.range (fun g : G ↦ g • (U : Set X)) =
      (fun A : Clopens X ↦ (A : Set X)) '' Set.range (fun g : G ↦ smulClopen g U) := by
    rw [← Set.range_comp]
    simp only [Function.comp_def, coe_smulClopen]
  rw [himg]
  exact ⟨fun h ↦ h.image _, fun h ↦ h.of_finite_image SetLike.coe_injective.injOn⟩

/-- On a compact Hausdorff totally disconnected uniform space, a continuous group action is
uniformly equicontinuous if and only if it is profinite (`MulAction.IsProfiniteAction`). -/
theorem isUniformEquicontinuous_iff_isProfiniteAction {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    IsUniformEquicontinuous G X ↔ IsProfiniteAction G X :=
  isUniformEquicontinuous_iff_forall_finite_clopen_orbit.trans
    isProfiniteAction_iff_forall_finite_clopen_orbit.symm

/-- On a compact Hausdorff totally disconnected uniform space, a continuous group action is
equicontinuous if and only if it is profinite (`MulAction.IsProfiniteAction`). -/
theorem isEquicontinuous_iff_isProfiniteAction {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    [MulAction G X] [ContinuousConstSMul G X] :
    IsEquicontinuous G X ↔ IsProfiniteAction G X :=
  (isEquicontinuous_iff_isUniformEquicontinuous (M := G) (X := X)).trans
    isUniformEquicontinuous_iff_isProfiniteAction

end ClopenOrbits

/-! ### Section 2: Adapted Clopen Sets and Stabilizer Subgroups -/

section Adapted

variable {G X : Type*}

/-- A subset $U \subseteq X$ is *adapted* to a $G$-action on $X$ if $U$ is nonempty and clopen,
and for every $g \in G$, $(g \cdot U \cap U) \ne \emptyset$ implies $g \cdot U = U$. -/
def IsAdapted (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X] (U : Set X) : Prop :=
  U.Nonempty ∧ IsClopen U ∧ ∀ g : G, (g • U ∩ U).Nonempty → g • U = U

/-- Definitional unfolding of `PaperLib.MulAction.IsAdapted`. -/
theorem isAdapted_def (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X] (U : Set X) :
    IsAdapted G U = (U.Nonempty ∧ IsClopen U ∧ ∀ g : G, (g • U ∩ U).Nonempty → g • U = U) := by
  rfl

/-- Characterization of `PaperLib.MulAction.IsAdapted`. -/
@[grind =]
theorem isAdapted_iff (G : Type*) {X : Type*} [TopologicalSpace X] [SMul G X] (U : Set X) :
    IsAdapted G U ↔ U.Nonempty ∧ IsClopen U ∧ ∀ g : G, (g • U ∩ U).Nonempty → g • U = U := by
  rfl

theorem IsAdapted.nonempty [TopologicalSpace X] [SMul G X] {U : Set X} (hU : IsAdapted G U) :
    U.Nonempty := hU.1

theorem IsAdapted.isClopen [TopologicalSpace X] [SMul G X] {U : Set X} (hU : IsAdapted G U) :
    IsClopen U := hU.2.1

theorem IsAdapted.isOpen [TopologicalSpace X] [SMul G X] {U : Set X} (hU : IsAdapted G U) :
    IsOpen U := hU.isClopen.isOpen

theorem IsAdapted.isClosed [TopologicalSpace X] [SMul G X] {U : Set X} (hU : IsAdapted G U) :
    IsClosed U := hU.isClopen.isClosed

theorem IsAdapted.smul_eq_of_nonempty_inter [TopologicalSpace X] [SMul G X] {U : Set X}
    (hU : IsAdapted G U) {g : G} (h : (g • U ∩ U).Nonempty) : g • U = U :=
  hU.2.2 g h

/-- Reinterpret an adapted set `U` as a clopen set `TopologicalSpace.Clopens X`. -/
@[expose] def IsAdapted.toClopens [TopologicalSpace X] [SMul G X] {U : Set X} (hU : IsAdapted G U) :
    Clopens X :=
  ⟨U, hU.isClopen⟩

@[simp, grind =]
theorem IsAdapted.coe_toClopens [TopologicalSpace X] [SMul G X] {U : Set X}
    (hU : IsAdapted G U) : (hU.toClopens : Set X) = U := rfl

/-- When $X$ is nonempty, `Set.univ` is adapted. -/
theorem isAdapted_univ (G : Type*) {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
    [Nonempty X] : IsAdapted G (Set.univ : Set X) :=
  ⟨Set.univ_nonempty, isClopen_univ, fun _ _ ↦ Set.smul_set_univ⟩

section GroupAdapted

variable [Group G] [TopologicalSpace X] [MulAction G X]

/-- For an adapted set `U`, `g ∈ stabilizer G U` if and only if `(g • U ∩ U).Nonempty`. -/
theorem IsAdapted.mem_stabilizer_iff {U : Set X} (hU : IsAdapted G U) (g : G) :
    g ∈ stabilizer G U ↔ (g • U ∩ U).Nonempty := by
  refine ⟨fun hg ↦ ?_, fun h ↦ hU.smul_eq_of_nonempty_inter h⟩
  rw [MulAction.mem_stabilizer_iff.mp hg, Set.inter_self]
  exact hU.nonempty

/-- Translates of an adapted set are adapted when the action is continuous by transformations. -/
theorem IsAdapted.smul [ContinuousConstSMul G X] {U : Set X} (hU : IsAdapted G U) (g : G) :
    IsAdapted G (g • U) := by
  refine ⟨hU.nonempty.smul_set, ⟨hU.isClosed.smul g, hU.isOpen.smul g⟩, fun h hne ↦ ?_⟩
  obtain ⟨x, hx1, hx2⟩ := hne
  have hx1' : ((g⁻¹ * h * g) • U ∩ U).Nonempty := by
    refine ⟨g⁻¹ • x, ?_, ?_⟩
    · rw [mul_smul, mul_smul]
      exact Set.smul_mem_smul_set hx1
    · rwa [← Set.mem_smul_set_iff_inv_smul_mem]
  have heq := hU.smul_eq_of_nonempty_inter hx1'
  calc h • (g • U) = g • ((g⁻¹ * h * g) • U) := by
        simp only [smul_smul, mul_assoc, mul_inv_cancel_left]
    _ = g • U := by rw [heq]

omit [TopologicalSpace X] in
/-- The stabilizer of a translate `g • U` is the conjugate of `stabilizer G U` by `g`. -/
theorem IsAdapted.stabilizer_smul {U : Set X} (g : G) :
    stabilizer G (g • U) = (stabilizer G U).map (MulAut.conj g).toMonoidHom := by
  ext h
  simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_map]
  constructor
  · intro hh
    refine ⟨g⁻¹ * h * g, ?_, by simp [MulAut.conj_apply]; group⟩
    have := congrArg (g⁻¹ • ·) hh
    simpa [smul_smul, mul_assoc] using this
  · rintro ⟨k, hk, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    calc (g * k * g⁻¹) • (g • U) = g • (k • U) := by simp [smul_smul, mul_assoc]
      _ = g • U := by rw [hk]

/-- Two translates `g₁ • U` and `g₂ • U` of an adapted set are either equal or disjoint. -/
theorem IsAdapted.disjoint_or_eq {U : Set X} (hU : IsAdapted G U) (g₁ g₂ : G) :
    g₁ • U = g₂ • U ∨ Disjoint (g₁ • U) (g₂ • U) := by
  by_cases h : (g₁ • U ∩ g₂ • U).Nonempty
  · left
    obtain ⟨x, hx1, hx2⟩ := h
    have hne : ((g₂⁻¹ * g₁) • U ∩ U).Nonempty := by
      refine ⟨g₂⁻¹ • x, ?_, ?_⟩
      · rw [mul_smul]
        exact Set.smul_mem_smul_set hx1
      · rwa [← Set.mem_smul_set_iff_inv_smul_mem]
    have heq := hU.smul_eq_of_nonempty_inter hne
    calc g₁ • U = g₂ • ((g₂⁻¹ * g₁) • U) := by rw [smul_smul, mul_inv_cancel_left]
      _ = g₂ • U := by rw [heq]
  · right
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h)

/-- Translates `g₁ • U` and `g₂ • U` of an adapted set coincide iff `g₁⁻¹ * g₂ ∈ stabilizer G U`. -/
theorem IsAdapted.smul_eq_smul_iff {U : Set X} (hU : IsAdapted G U) (g₁ g₂ : G) :
    g₁ • U = g₂ • U ↔ g₁⁻¹ * g₂ ∈ stabilizer G U := by
  rw [hU.mem_stabilizer_iff]
  constructor
  · intro heq
    have hne : (g₁ • U ∩ g₂ • U).Nonempty := by
      rw [heq, Set.inter_self]
      exact hU.nonempty.smul_set
    obtain ⟨x, hx1, hx2⟩ := hne
    refine ⟨g₁⁻¹ • x, ?_, ?_⟩
    · rw [mul_smul]
      exact Set.smul_mem_smul_set hx2
    · rwa [← Set.mem_smul_set_iff_inv_smul_mem]
  · intro hne
    have heq := hU.smul_eq_of_nonempty_inter hne
    calc g₁ • U = g₁ • ((g₁⁻¹ * g₂) • U) := by rw [heq]
      _ = g₂ • U := by rw [smul_smul, mul_inv_cancel_left]

/-- Nonempty intersection of two adapted sets is adapted. -/
theorem IsAdapted.inter {U V : Set X} (hU : IsAdapted G U) (hV : IsAdapted G V)
    (hUV : (U ∩ V).Nonempty) : IsAdapted G (U ∩ V) := by
  refine ⟨hUV, hU.isClopen.inter hV.isClopen, fun g hne ↦ ?_⟩
  obtain ⟨x, hx1, hx2⟩ := hne
  rw [Set.smul_set_inter] at hx1 ⊢
  have hgU : g • U = U := hU.smul_eq_of_nonempty_inter ⟨x, hx1.1, hx2.1⟩
  have hgV : g • V = V := hV.smul_eq_of_nonempty_inter ⟨x, hx1.2, hx2.2⟩
  rw [hgU, hgV]

/-- If `V ⊆ U` are adapted sets, then `stabilizer G V ≤ stabilizer G U`. -/
theorem IsAdapted.stabilizer_mono {U V : Set X} (hU : IsAdapted G U) (hV : IsAdapted G V)
    (hVU : V ⊆ U) : stabilizer G V ≤ stabilizer G U := by
  intro g hg
  rw [hU.mem_stabilizer_iff]
  rw [hV.mem_stabilizer_iff] at hg
  obtain ⟨x, hx1, hx2⟩ := hg
  exact ⟨x, Set.smul_set_mono hVU hx1, hVU hx2⟩

/-- Under a minimal action, a proper inclusion `V ⊂ U` of adapted sets yields a strict inclusion
`stabilizer G V < stabilizer G U`. -/
theorem IsAdapted.stabilizer_lt_of_ssubset [IsMinimal G X] {U V : Set X} (hU : IsAdapted G U)
    (hV : IsAdapted G V) (hVU : V ⊂ U) : stabilizer G V < stabilizer G U := by
  refine lt_of_le_of_ne (hU.stabilizer_mono hV hVU.1) fun heq ↦ ?_
  have hdiff_ne : (U \ V).Nonempty := Set.sdiff_nonempty.mpr hVU.not_subset
  have hdiff_open : IsOpen (U \ V) := hU.isOpen.sdiff hV.isClosed
  obtain ⟨x, hxV⟩ := hV.nonempty
  obtain ⟨y, hy⟩ := hdiff_ne
  obtain ⟨z, hzUV, g, hgx⟩ :=
    (MulAction.dense_orbit G x).inter_open_nonempty (U \ V) hdiff_open ⟨y, hy⟩
  have hg_in_U : g ∈ stabilizer G U := by
    rw [hU.mem_stabilizer_iff]
    exact ⟨z, hgx ▸ Set.smul_mem_smul_set (hVU.1 hxV), hzUV.1⟩
  have hg_in_V : g ∈ stabilizer G V := heq.symm ▸ hg_in_U
  have hgVx : g • x ∈ V := by
    rw [← MulAction.mem_stabilizer_iff.mp hg_in_V]
    exact Set.smul_mem_smul_set hxV
  exact hzUV.2 (hgx ▸ hgVx)

/-- Under a minimal action, the $G$-translates of any adapted set cover the whole space. -/
theorem IsAdapted.iUnion_smul_eq_univ [IsMinimal G X] {U : Set X} (hU : IsAdapted G U) :
    (⋃ g : G, g • U) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨y, hy, g, hgx⟩ := (MulAction.dense_orbit G x).inter_open_nonempty U hU.isOpen hU.nonempty
  exact ⟨g⁻¹, by
    rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv]
    dsimp only at hgx
    rwa [hgx]⟩

/-- Under a minimal continuous action on a compact space, the stabilizer of any adapted set has
finite index. -/
theorem IsAdapted.finiteIndex_stabilizer [CompactSpace X] [ContinuousConstSMul G X]
    [IsMinimal G X] {U : Set X} (hU : IsAdapted G U) : (stabilizer G U).FiniteIndex := by
  classical
  have hcov : (Set.univ : Set X) ⊆ ⋃ g : G, g • U := hU.iUnion_smul_eq_univ.ge
  obtain ⟨S, hS_cov⟩ := isCompact_univ.elim_finite_subcover (fun g : G ↦ g • U)
    (fun g ↦ hU.isOpen.smul g) hcov
  let f : S → G ⧸ stabilizer G U := fun g ↦ (g.1 : G ⧸ stabilizer G U)
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, hy⟩ := hU.nonempty
    obtain ⟨s, hsS, hgs⟩ := Set.mem_iUnion₂.mp (hS_cov (Set.mem_univ (g • y)))
    refine ⟨⟨s, hsS⟩, QuotientGroup.eq.mpr ?_⟩
    change s⁻¹ * g ∈ stabilizer G U
    rw [← hU.smul_eq_smul_iff]
    rcases hU.disjoint_or_eq s g with heq | hdisj
    · exact heq
    · exact False.elim (hdisj.notMem_of_mem_left hgs (Set.smul_mem_smul_set hy))
  have : Finite (G ⧸ stabilizer G U) := Finite.of_surjective f hf_surj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- If a clopen set `W` containing `x` has finite $G$-orbit, then the clopen atom of `x` generated
by the $G$-orbit of `W` is an adapted clopen subset containing `x` and contained in `W`. -/
theorem exists_isAdapted_subset_of_finite_clopen_orbit [ContinuousConstSMul G X]
    {W : Clopens X} {x : X} (hxW : x ∈ W)
    (hfin : (Set.range fun g : G ↦ g • (W : Set X)).Finite) :
    ∃ U : Clopens X, x ∈ U ∧ U ≤ W ∧ IsAdapted G (U : Set X) := by
  classical
  have hfin_clopen : (Set.range fun g : G ↦ smulClopen g W).Finite := by
    have himg : ((fun A : Clopens X ↦ (A : Set X)) ''
        Set.range fun g : G ↦ smulClopen g W).Finite := by
      rw [← Set.range_comp]
      simpa only [Function.comp_def, coe_smulClopen] using hfin
    exact himg.of_finite_image SetLike.coe_injective.injOn
  let F : Finset (Clopens X) := hfin_clopen.toFinset
  have hF_smul : ∀ g : G, ∀ A ∈ F, smulClopen g A ∈ F := by
    intro g A hA
    rw [Set.Finite.mem_toFinset] at hA ⊢
    obtain ⟨g', rfl⟩ := hA
    exact ⟨g * g', smulClopen_mul g g' W⟩
  have hWF : W ∈ F := (Set.Finite.mem_toFinset _).mpr ⟨1, smulClopen_one W⟩
  let U : Clopens X := clopenAtom F x
  refine ⟨U, mem_clopenAtom_self F x, clopenAtom_le_of_mem hWF hxW,
    ⟨x, mem_clopenAtom_self F x⟩, U.isClopen, fun g ⟨y, hy1, hy2⟩ ↦ ?_⟩
  have hgy_U : g⁻¹ • y ∈ U := by rwa [Set.mem_smul_set_iff_inv_smul_mem] at hy1
  have hgx_equiv : ∀ B ∈ F, (g • x ∈ B ↔ x ∈ B) := by
    intro B hB
    have hinvB : smulClopen g⁻¹ B ∈ F := hF_smul g⁻¹ B hB
    have hyB : y ∈ B ↔ x ∈ B := (mem_clopenAtom_iff F x y).mp hy2 B hB
    have hgy_mem : g⁻¹ • y ∈ smulClopen g⁻¹ B ↔ x ∈ smulClopen g⁻¹ B :=
      (mem_clopenAtom_iff F x (g⁻¹ • y)).mp hgy_U (smulClopen g⁻¹ B) hinvB
    simp only [mem_smulClopen_iff, inv_inv, smul_inv_smul] at hgy_mem
    exact hgy_mem.symm.trans hyB
  ext z
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change (g⁻¹ • z ∈ U) ↔ z ∈ U
  rw [mem_clopenAtom_iff, mem_clopenAtom_iff]
  constructor
  · intro hz B hB
    have h1 := hz (smulClopen g⁻¹ B) (hF_smul g⁻¹ B hB)
    simp only [mem_smulClopen_iff, inv_inv, smul_inv_smul] at h1
    exact h1.trans (hgx_equiv B hB)
  · intro hz A hA
    have hgA : smulClopen g A ∈ F := hF_smul g A hA
    have h1 := hz (smulClopen g A) hgA
    simp only [mem_smulClopen_iff] at h1
    have hgx_inv : g⁻¹ • x ∈ A ↔ x ∈ A := by
      have h2 := hgx_equiv (smulClopen g A) hgA
      simpa only [mem_smulClopen_iff, inv_smul_smul] using h2.symm
    exact h1.trans hgx_inv

end GroupAdapted

/-- In a compact uniform space with an equicontinuous group action, every clopen neighborhood of a
point contains an adapted clopen neighborhood of that point. -/
theorem exists_isAdapted_subset_of_isEquicontinuous {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [MulAction G X] [IsEquicontinuous G X] {W : Clopens X} {x : X} (hxW : x ∈ W) :
    ∃ U : Clopens X, x ∈ U ∧ U ≤ W ∧ IsAdapted G (U : Set X) := by
  have : ContinuousConstSMul G X := inferInstance
  exact exists_isAdapted_subset_of_finite_clopen_orbit hxW
    (IsEquicontinuous.finite_range_smul_clopen W)

end Adapted

/-! ### Section 3: Adapted Neighborhood Bases and Subgroup Chains -/

section AdaptedBasis

/-- An **adapted neighborhood basis** at `x : X` for a $G$-action on `X`: a decreasing sequence
of adapted clopen neighborhoods of `x` whose intersection is `{x}`. -/
@[ext]
structure AdaptedBasis (G X : Type*) [TopologicalSpace X] [SMul G X] (x : X) where
  /-- The sequence of clopen sets in the basis. -/
  sets : ℕ → Clopens X
  /-- Monotone decreasing property `sets m ≤ sets n` for `n ≤ m`. -/
  antitone' : Antitone sets
  /-- Every basis set contains the basepoint `x`. -/
  mem' : ∀ n : ℕ, x ∈ sets n
  /-- Every basis set is adapted to the $G$-action. -/
  isAdapted' : ∀ n : ℕ, IsAdapted G (sets n : Set X)
  /-- The intersection of all basis sets is `{x}`. -/
  iInter_eq_singleton' : (⋂ n : ℕ, (sets n : Set X)) = {x}

namespace AdaptedBasis

section Basic

variable {G X : Type*} [TopologicalSpace X] [SMul G X] {x : X}

/-- Coercion of an `AdaptedBasis` to its sequence of clopen sets `ℕ → Clopens X`. -/
instance instCoeFun : CoeFun (AdaptedBasis G X x) (fun _ ↦ ℕ → Clopens X) where
  coe b := b.sets

theorem antitone (b : AdaptedBasis G X x) : Antitone b.sets := b.antitone'

theorem mem (b : AdaptedBasis G X x) (n : ℕ) : x ∈ b.sets n := b.mem' n

theorem isAdapted (b : AdaptedBasis G X x) (n : ℕ) : IsAdapted G (b.sets n : Set X) :=
  b.isAdapted' n

theorem iInter_eq_singleton (b : AdaptedBasis G X x) : (⋂ n : ℕ, (b.sets n : Set X)) = {x} :=
  b.iInter_eq_singleton'

/-- On a compact space, an adapted basis at `x` actually refines every neighborhood of `x`. -/
theorem mem_nhds_of_iInter_eq_singleton [CompactSpace X] (b : AdaptedBasis G X x)
    {U : Set X} (hU : U ∈ 𝓝 x) : ∃ n : ℕ, (b.sets n : Set X) ⊆ U := by
  have hdir : Directed (· ≥ ·) (fun n : ℕ ↦ (b.sets n : Set X)) := b.antitone.directed_ge
  have hcl : ∀ n : ℕ, IsClosed (b.sets n : Set X) := fun n ↦ (b.sets n).isClosed
  have hsub : ∀ y ∈ ⋂ n : ℕ, (b.sets n : Set X), U ∈ 𝓝 y := by
    intro y hy
    rw [b.iInter_eq_singleton, Set.mem_singleton_iff] at hy
    exact hy ▸ hU
  exact exists_subset_nhds_of_compactSpace hdir hcl (mem_nhdsSet_iff_forall.mpr hsub)

end Basic

section StabilizerChain

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] {x : X}

/-- The stabilizer subgroup chain `Γ_n = stabilizer G (b.sets n : Set X)` associated to an
adapted neighborhood basis `b`. -/
@[expose] def stabilizerChain (b : AdaptedBasis G X x) (n : ℕ) : Subgroup G :=
  stabilizer G (b.sets n : Set X)

theorem stabilizerChain_def (b : AdaptedBasis G X x) (n : ℕ) :
    b.stabilizerChain n = stabilizer G (b.sets n : Set X) := rfl

@[simp, grind =]
theorem mem_stabilizerChain_iff (b : AdaptedBasis G X x) (n : ℕ) (g : G) :
    g ∈ b.stabilizerChain n ↔ (g • (b.sets n : Set X) ∩ (b.sets n : Set X)).Nonempty :=
  (b.isAdapted n).mem_stabilizer_iff g

theorem stabilizerChain_antitone (b : AdaptedBasis G X x) : Antitone b.stabilizerChain :=
  fun _ _ hmn ↦ (b.isAdapted _).stabilizer_mono (b.isAdapted _) (b.antitone hmn)

theorem stabilizerChain_strictAnti [IsMinimal G X] (b : AdaptedBasis G X x)
    (hstrict : StrictAnti b.sets) : StrictAnti b.stabilizerChain :=
  strictAnti_nat_of_succ_lt fun n ↦
    (b.isAdapted n).stabilizer_lt_of_ssubset (b.isAdapted (n + 1)) (hstrict (Nat.lt_succ_self n))

instance instFiniteIndexStabilizerChain [CompactSpace X] [ContinuousConstSMul G X]
    [IsMinimal G X] (b : AdaptedBasis G X x) (n : ℕ) : (b.stabilizerChain n).FiniteIndex :=
  (b.isAdapted n).finiteIndex_stabilizer

end StabilizerChain

end AdaptedBasis

private lemma exists_adaptedBasis_aux {G X : Type*} [Group G] [UniformSpace X] [T2Space X]
    [FirstCountableTopology X] [MulAction G X] (x : X)
    (hstep : ∀ (C : Clopens X) (V : Set X), x ∈ C → IsAdapted G (C : Set X) → V ∈ 𝓝 x →
      ∃ U : Clopens X, x ∈ U ∧ U ≤ C ∧ (U : Set X) ⊆ V ∧ IsAdapted G (U : Set X)) :
    ∃ b : AdaptedBasis G X x, b.sets 0 = ⊤ := by
  classical
  have _ : Nonempty X := ⟨x⟩
  obtain ⟨B, hB⟩ := (𝓝 x).exists_antitone_basis
  have hrec : ∀ (n : ℕ) (s : {C : Clopens X // x ∈ C ∧ IsAdapted G (C : Set X)}),
      {U : Clopens X // x ∈ U ∧ IsAdapted G (U : Set X) ∧ U ≤ s.1 ∧ (U : Set X) ⊆ B n} := by
    intro n s
    have hex := hstep s.1 (B n) s.2.1 s.2.2 (hB.mem_iff.mpr ⟨n, le_rfl⟩)
    exact ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.2.2,
      (Classical.choose_spec hex).2.1, (Classical.choose_spec hex).2.2.1⟩
  let seq : ℕ → {C : Clopens X // x ∈ C ∧ IsAdapted G (C : Set X)} :=
    Nat.rec ⟨⊤, trivial, isAdapted_univ G⟩ fun n s ↦
      let u := hrec n s
      ⟨u.1, u.2.1, u.2.2.1⟩
  have hsucc_le : ∀ n : ℕ, (seq (n + 1)).1 ≤ (seq n).1 := fun n ↦ (hrec n (seq n)).2.2.2.1
  have hsucc_sub : ∀ n : ℕ, ((seq (n + 1)).1 : Set X) ⊆ B n :=
    fun n ↦ (hrec n (seq n)).2.2.2.2
  have hanti : Antitone (fun n ↦ (seq n).1) := antitone_nat_of_succ_le hsucc_le
  have hiInter : (⋂ n : ℕ, ((seq n).1 : Set X)) = {x} := by
    ext y
    simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy n ↦ hy ▸ (seq n).2.1⟩
    by_contra hne
    have hcompl : ({y}ᶜ : Set X) ∈ 𝓝 x :=
      isClosed_singleton.isOpen_compl.mem_nhds (by simp [Ne.symm hne])
    obtain ⟨n, hn⟩ := hB.mem_iff.mp hcompl
    exact hn (hsucc_sub n (hy (n + 1))) rfl
  exact ⟨⟨fun n ↦ (seq n).1, hanti, fun n ↦ (seq n).2.1, fun n ↦ (seq n).2.2, hiInter⟩, rfl⟩

/-- Every equicontinuous group action on a first-countable compact Hausdorff totally disconnected
space admits an adapted neighborhood basis at every point `x`, starting at `⊤`. -/
theorem exists_adaptedBasis {G X : Type*} [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [TotallyDisconnectedSpace X] [FirstCountableTopology X] [MulAction G X]
    [IsEquicontinuous G X] (x : X) :
    ∃ b : AdaptedBasis G X x, b.sets 0 = ⊤ := by
  refine exists_adaptedBasis_aux x fun C V hxC _ hV ↦ ?_
  have hVC : V ∩ (C : Set X) ∈ 𝓝 x := Filter.inter_mem hV (C.isOpen.mem_nhds hxC)
  obtain ⟨W_set, ⟨hW_cl, hxW⟩, hW_sub⟩ := (nhds_basis_isClopen x).mem_iff.mp hVC
  obtain ⟨U, hxU, hUW, hUad⟩ :=
    exists_isAdapted_subset_of_isEquicontinuous (G := G) (W := ⟨W_set, hW_cl⟩) hxW
  exact ⟨U, hxU, fun _ hy ↦ (hW_sub (hUW hy)).2, fun _ hy ↦ (hW_sub (hUW hy)).1, hUad⟩

/-- When `x` is not isolated (`¬ IsOpen ({x} : Set X)`), every equicontinuous group action on a
first-countable compact Hausdorff totally disconnected space admits a strictly decreasing adapted
neighborhood basis at `x` starting at `⊤`. -/
theorem exists_strictAnti_adaptedBasis {G X : Type*} [Group G] [UniformSpace X] [CompactSpace X]
    [T2Space X] [TotallyDisconnectedSpace X] [FirstCountableTopology X] [MulAction G X]
    [IsEquicontinuous G X] {x : X} (hno : ¬ IsOpen ({x} : Set X)) :
    ∃ b : AdaptedBasis G X x, b.sets 0 = ⊤ ∧ StrictAnti b.sets := by
  classical
  have _ : Nonempty X := ⟨x⟩
  obtain ⟨B, hB⟩ := (𝓝 x).exists_antitone_basis
  have hstep : ∀ (n : ℕ) (s : {C : Clopens X // x ∈ C ∧ IsAdapted G (C : Set X)}),
      {U : Clopens X // x ∈ U ∧ IsAdapted G (U : Set X) ∧ U < s.1 ∧ (U : Set X) ⊆ B n} := by
    intro n s
    have hex : ∃ U : Clopens X,
        x ∈ U ∧ IsAdapted G (U : Set X) ∧ U < s.1 ∧ (U : Set X) ⊆ B n := by
      have hne : (s.1 : Set X) ≠ {x} := fun heq ↦ hno (heq ▸ s.1.isOpen)
      have hex_ne : ∃ y ∈ s.1, y ≠ x := by
        by_contra! hall
        exact hne (Set.Subset.antisymm (fun y hy ↦ hall y hy) (Set.singleton_subset_iff.mpr s.2.1))
      obtain ⟨y, hyC, hyx⟩ := hex_ne
      have hnhd : B n ∩ (s.1 : Set X) ∩ ({y}ᶜ : Set X) ∈ 𝓝 x :=
        Filter.inter_mem
          (Filter.inter_mem (hB.mem_iff.mpr ⟨n, le_rfl⟩) (s.1.isOpen.mem_nhds s.2.1))
          (isClosed_singleton.isOpen_compl.mem_nhds (by simp [hyx.symm]))
      obtain ⟨W_set, ⟨hW_cl, hxW⟩, hW_sub⟩ := (nhds_basis_isClopen x).mem_iff.mp hnhd
      obtain ⟨U, hxU, hUW, hUad⟩ :=
        exists_isAdapted_subset_of_isEquicontinuous (G := G) (W := ⟨W_set, hW_cl⟩) hxW
      have hUC : U ≤ s.1 := fun _ hz ↦ (hW_sub (hUW hz)).1.2
      have hyU : y ∉ U := fun hyU ↦ (hW_sub (hUW hyU)).2 rfl
      have hUlt : U < s.1 := lt_of_le_of_ne hUC fun heq ↦ hyU (heq ▸ hyC)
      exact ⟨U, hxU, hUad, hUlt, fun _ hz ↦ (hW_sub (hUW hz)).1.1⟩
    exact ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1,
      (Classical.choose_spec hex).2.2.1, (Classical.choose_spec hex).2.2.2⟩
  let seq : ℕ → {C : Clopens X // x ∈ C ∧ IsAdapted G (C : Set X)} :=
    Nat.rec ⟨⊤, trivial, isAdapted_univ G⟩ fun n s ↦
      let u := hstep n s
      ⟨u.1, u.2.1, u.2.2.1⟩
  have hsucc_lt : ∀ n : ℕ, (seq (n + 1)).1 < (seq n).1 := fun n ↦ (hstep n (seq n)).2.2.2.1
  have hsucc_sub : ∀ n : ℕ, ((seq (n + 1)).1 : Set X) ⊆ B n :=
    fun n ↦ (hstep n (seq n)).2.2.2.2
  have hstrict : StrictAnti (fun n ↦ (seq n).1) := strictAnti_nat_of_succ_lt hsucc_lt
  have hiInter : (⋂ n : ℕ, ((seq n).1 : Set X)) = {x} := by
    ext y
    simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun hy ↦ ?_, fun hy n ↦ hy ▸ (seq n).2.1⟩
    by_contra hne
    have hcompl : ({y}ᶜ : Set X) ∈ 𝓝 x :=
      isClosed_singleton.isOpen_compl.mem_nhds (by simp [Ne.symm hne])
    obtain ⟨n, hn⟩ := hB.mem_iff.mp hcompl
    exact hn (hsucc_sub n (hy (n + 1))) rfl
  exact ⟨⟨fun n ↦ (seq n).1, hstrict.antitone, fun n ↦ (seq n).2.1, fun n ↦ (seq n).2.2,
    hiInter⟩, rfl, hstrict⟩

end AdaptedBasis

/-! ### Section 4: Isomorphism and Return Equivalence of Actions -/

section Equivalence

/-- Two topological group actions `(X₁, G₁)` and `(X₂, G₂)` are *isomorphic* if there exist a
homeomorphism `h : X₁ ≃ₜ X₂` and a group isomorphism `θ : G₁ ≃* G₂` satisfying
`h (g • x) = θ g • h x` for all `g : G₁` and `x : X₁`. -/
def AreIsomorphic (G₁ X₁ G₂ X₂ : Type*) [Group G₁] [Group G₂]
    [TopologicalSpace X₁] [TopologicalSpace X₂] [MulAction G₁ X₁] [MulAction G₂ X₂] : Prop :=
  ∃ (h : X₁ ≃ₜ X₂) (θ : G₁ ≃* G₂), ∀ (g : G₁) (x : X₁), h (g • x) = θ g • h x

/-- Definitional unfolding of `PaperLib.MulAction.AreIsomorphic`. -/
theorem areIsomorphic_def (G₁ X₁ G₂ X₂ : Type*) [Group G₁] [Group G₂]
    [TopologicalSpace X₁] [TopologicalSpace X₂] [MulAction G₁ X₁] [MulAction G₂ X₂] :
    AreIsomorphic G₁ X₁ G₂ X₂ =
      ∃ (h : X₁ ≃ₜ X₂) (θ : G₁ ≃* G₂), ∀ (g : G₁) (x : X₁), h (g • x) = θ g • h x := by
  rfl

/-- Characterization of `PaperLib.MulAction.AreIsomorphic`. -/
@[grind =]
theorem areIsomorphic_iff (G₁ X₁ G₂ X₂ : Type*) [Group G₁] [Group G₂]
    [TopologicalSpace X₁] [TopologicalSpace X₂] [MulAction G₁ X₁] [MulAction G₂ X₂] :
    AreIsomorphic G₁ X₁ G₂ X₂ ↔
      ∃ (h : X₁ ≃ₜ X₂) (θ : G₁ ≃* G₂), ∀ (g : G₁) (x : X₁), h (g • x) = θ g • h x := by
  rfl

theorem AreIsomorphic.refl (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] :
    AreIsomorphic G X G X :=
  ⟨Homeomorph.refl X, MulEquiv.refl G, fun _ _ ↦ rfl⟩

theorem AreIsomorphic.symm {G₁ X₁ G₂ X₂ : Type*} [Group G₁] [Group G₂]
    [TopologicalSpace X₁] [TopologicalSpace X₂] [MulAction G₁ X₁] [MulAction G₂ X₂]
    (his : AreIsomorphic G₁ X₁ G₂ X₂) : AreIsomorphic G₂ X₂ G₁ X₁ := by
  obtain ⟨h, θ, heq⟩ := his
  refine ⟨h.symm, θ.symm, fun g₂ x₂ ↦ ?_⟩
  apply h.injective
  rw [h.apply_symm_apply, heq, θ.apply_symm_apply, h.apply_symm_apply]

theorem AreIsomorphic.trans {G₁ X₁ G₂ X₂ G₃ X₃ : Type*} [Group G₁] [Group G₂] [Group G₃]
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X₃]
    [MulAction G₁ X₁] [MulAction G₂ X₂] [MulAction G₃ X₃]
    (h₁₂ : AreIsomorphic G₁ X₁ G₂ X₂) (h₂₃ : AreIsomorphic G₂ X₂ G₃ X₃) :
    AreIsomorphic G₁ X₁ G₃ X₃ := by
  obtain ⟨h₁, θ₁, heq₁⟩ := h₁₂
  obtain ⟨h₂, θ₂, heq₂⟩ := h₂₃
  refine ⟨h₁.trans h₂, θ₁.trans θ₂, fun g x ↦ ?_⟩
  change h₂ (h₁ (g • x)) = θ₂ (θ₁ g) • h₂ (h₁ x)
  rw [heq₁, heq₂]

private lemma isMinimal_of_equivariant {A₁ B₁ A₂ B₂ : Type*} [Group A₁] [Group A₂]
    [TopologicalSpace B₁] [TopologicalSpace B₂] [MulAction A₁ B₁] [MulAction A₂ B₂]
    (f : B₁ ≃ₜ B₂) (φ : A₁ ≃* A₂) (hfeq : ∀ (g : A₁) (x : B₁), f (g • x) = φ g • f x)
    (hmin : IsMinimal A₁ B₁) : IsMinimal A₂ B₂ := by
  refine ⟨fun x₂ ↦ ?_⟩
  rw [dense_iff_closure_eq]
  have horb : orbit A₂ x₂ = f '' orbit A₁ (f.symm x₂) := by
    ext y₂
    simp only [mem_orbit_iff, Set.mem_image]
    constructor
    · rintro ⟨g₂, rfl⟩
      refine ⟨φ.symm g₂ • f.symm x₂, ⟨φ.symm g₂, rfl⟩, ?_⟩
      rw [hfeq, φ.apply_symm_apply, f.apply_symm_apply]
    · rintro ⟨_, ⟨g₁, rfl⟩, rfl⟩
      exact ⟨φ g₁, by rw [hfeq, f.apply_symm_apply]⟩
  rw [horb, ← f.image_closure, (MulAction.dense_orbit A₁ (f.symm x₂)).closure_eq,
    Set.image_univ, f.range_coe]

/-- Isomorphism of actions preserves minimality. -/
theorem AreIsomorphic.isMinimal_iff {G₁ X₁ G₂ X₂ : Type*} [Group G₁] [Group G₂]
    [TopologicalSpace X₁] [TopologicalSpace X₂] [MulAction G₁ X₁] [MulAction G₂ X₂]
    (his : AreIsomorphic G₁ X₁ G₂ X₂) : IsMinimal G₁ X₁ ↔ IsMinimal G₂ X₂ := by
  obtain ⟨h, θ, heq⟩ := his
  exact ⟨isMinimal_of_equivariant h θ heq,
    isMinimal_of_equivariant h.symm θ.symm fun g₂ x₂ ↦ h.injective (by
      rw [h.apply_symm_apply, heq, θ.apply_symm_apply, h.apply_symm_apply])⟩

private lemma isUniformEquicontinuous_of_equivariant {A₁ B₁ A₂ B₂ : Type*} [Group A₁] [Group A₂]
    [UniformSpace B₁] [UniformSpace B₂] [CompactSpace B₁] [CompactSpace B₂]
    [MulAction A₁ B₁] [MulAction A₂ B₂]
    (f : B₁ ≃ₜ B₂) (φ : A₁ ≃* A₂) (hfeq : ∀ (g : A₁) (x : B₁), f (g • x) = φ g • f x)
    (hueq : IsUniformEquicontinuous A₁ B₁) : IsUniformEquicontinuous A₂ B₂ := by
  have hf_unif : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous f.continuous
  have hfsymm_unif : UniformContinuous f.symm :=
    CompactSpace.uniformContinuous_of_continuous f.symm.continuous
  rw [isUniformEquicontinuous_iff_entourage] at hueq ⊢
  intro V₂ hV₂
  obtain ⟨E₁, hE₁, hE₁_prop⟩ := hueq (Prod.map f f ⁻¹' V₂) (hf_unif hV₂)
  refine ⟨Prod.map f.symm f.symm ⁻¹' E₁, hfsymm_unif hE₁, fun x y hxy g₂ ↦ ?_⟩
  have hact := hE₁_prop hxy (φ.symm g₂)
  change (f (φ.symm g₂ • f.symm x), f (φ.symm g₂ • f.symm y)) ∈ V₂ at hact
  simpa [hfeq, φ.apply_symm_apply, f.apply_symm_apply] using hact

/-- Isomorphism of actions on compact uniform spaces preserves uniform equicontinuity. -/
theorem AreIsomorphic.isUniformEquicontinuous_iff {G₁ X₁ G₂ X₂ : Type*} [Group G₁] [Group G₂]
    [UniformSpace X₁] [UniformSpace X₂] [CompactSpace X₁] [CompactSpace X₂]
    [MulAction G₁ X₁] [MulAction G₂ X₂] (his : AreIsomorphic G₁ X₁ G₂ X₂) :
    IsUniformEquicontinuous G₁ X₁ ↔ IsUniformEquicontinuous G₂ X₂ := by
  obtain ⟨h, θ, heq⟩ := his
  exact ⟨isUniformEquicontinuous_of_equivariant h θ heq,
    isUniformEquicontinuous_of_equivariant h.symm θ.symm fun g₂ x₂ ↦ h.injective (by
      rw [h.apply_symm_apply, heq, θ.apply_symm_apply, h.apply_symm_apply])⟩

section Holonomy

variable {G X : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- Restriction of `g ∈ stabilizer G U` to a self-homeomorphism of `U`. -/
@[expose] def adaptedHomeomorph {U : Set X} (g : stabilizer G U) : U ≃ₜ U where
  toFun x := ⟨g.1 • x.1, (MulAction.mem_stabilizer_iff.mp g.2).subset (Set.smul_mem_smul_set x.2)⟩
  invFun x :=
    ⟨g.1⁻¹ • x.1,
      (MulAction.mem_stabilizer_iff.mp ((stabilizer G U).inv_mem g.2)).subset
        (Set.smul_mem_smul_set x.2)⟩
  left_inv x := Subtype.ext (inv_smul_smul g.1 x.1)
  right_inv x := Subtype.ext (smul_inv_smul g.1 x.1)
  continuous_toFun := ((continuous_const_smul g.1).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_const_smul g.1⁻¹).comp continuous_subtype_val).subtype_mk _

@[simp, grind =]
theorem coe_adaptedHomeomorph_apply {U : Set X} (g : stabilizer G U) (x : U) :
    ((adaptedHomeomorph g x : U) : X) = g.1 • (x : X) := rfl

/-- The group homomorphism from `stabilizer G U` into `U ≃ₜ U` restricting each stabilizing element
to `U`. -/
@[expose] def holonomyHom {U : Set X} (_ : IsAdapted G U) : stabilizer G U →* (U ≃ₜ U) where
  toFun g := adaptedHomeomorph g
  map_one' := by
    ext x
    simp [coe_adaptedHomeomorph_apply]
  map_mul' g₁ g₂ := by
    ext x
    simp [coe_adaptedHomeomorph_apply, mul_smul]

@[simp, grind =]
theorem holonomyHom_apply {U : Set X} (hU : IsAdapted G U) (g : stabilizer G U) (x : U) :
    ((holonomyHom hU g x : U) : X) = g.1 • (x : X) := rfl

/-- The **holonomy group** `ℋ_U = Φ(Γ_U)|_U ≤ Homeo(U)` of an adapted clopen set `U`. -/
@[expose] def holonomyGroup {U : Set X} (hU : IsAdapted G U) : Subgroup (U ≃ₜ U) :=
  (holonomyHom hU).range

theorem holonomyGroup_def {U : Set X} (hU : IsAdapted G U) :
    holonomyGroup hU = (holonomyHom hU).range := rfl

instance instContinuousConstSMulHolonomyGroup {U : Set X} (hU : IsAdapted G U) :
    ContinuousConstSMul (holonomyGroup hU) U where
  continuous_const_smul φ := φ.1.continuous

omit [ContinuousConstSMul G X] in
theorem IsAdapted.compactSpace_subtype [CompactSpace X] {U : Set X} (hU : IsAdapted G U) :
    CompactSpace U :=
  isCompact_iff_compactSpace.mp hU.isClosed.isCompact

/-- Under a minimal continuous action, the holonomy action `(U, ℋ_U)` on any adapted set `U` is
minimal. -/
theorem IsAdapted.isMinimal_holonomyGroup [IsMinimal G X] {U : Set X} (hU : IsAdapted G U) :
    IsMinimal (holonomyGroup hU) U := by
  refine ⟨fun x ↦ ?_⟩
  rw [dense_iff_inter_open]
  intro V hV_open ⟨y, hyV⟩
  obtain ⟨W, hW_open, hWV⟩ := isOpen_induced_iff.mp hV_open
  have hyW : (y : X) ∈ W ∩ U := ⟨Eq.subset hWV.symm hyV, y.2⟩
  have hWU_open : IsOpen (W ∩ U) := hW_open.inter hU.isOpen
  obtain ⟨z, hzWU, g, hgx⟩ :=
    (MulAction.dense_orbit G (x : X)).inter_open_nonempty (W ∩ U) hWU_open ⟨y, hyW⟩
  have hg_stab : g ∈ stabilizer G U := by
    rw [hU.mem_stabilizer_iff]
    exact ⟨z, hgx ▸ Set.smul_mem_smul_set x.2, hzWU.2⟩
  let φ : holonomyGroup hU := ⟨holonomyHom hU ⟨g, hg_stab⟩, ⟨g, hg_stab⟩, rfl⟩
  have hφx_val : ((φ • x : U) : X) = z := hgx
  have hφx_V : φ • x ∈ V := by
    rw [← hWV]
    change ((φ • x : U) : X) ∈ W
    rw [hφx_val]
    exact hzWU.1
  exact ⟨φ • x, hφx_V, φ, rfl⟩

end Holonomy

/-- Under a uniformly equicontinuous action, the holonomy action `(U, ℋ_U)` on any adapted set `U`
is uniformly equicontinuous. -/
theorem IsAdapted.isUniformEquicontinuous_holonomyGroup {G X : Type*} [Group G] [UniformSpace X]
    [MulAction G X] [IsUniformEquicontinuous G X] {U : Set X} (hU : IsAdapted G U) :
    IsUniformEquicontinuous (holonomyGroup hU) U := by
  have : ContinuousConstSMul G X := inferInstance
  rw [isUniformEquicontinuous_iff_entourage]
  intro V hV
  rw [uniformity_subtype, Filter.mem_comap] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  obtain ⟨E, hE, hEW⟩ :=
    (isUniformEquicontinuous_iff_entourage (M := G) (X := X)).mp ‹_› W hW
  refine ⟨(fun p : U × U ↦ ((p.1 : X), (p.2 : X))) ⁻¹' E,
    Filter.preimage_mem_comap hE, fun x y hxy φ ↦ ?_⟩
  obtain ⟨⟨g, hg⟩, hφ⟩ := φ.2
  have hgx : ((φ • x : U) : X) = g • (x : X) := by
    change ((φ.1 x : U) : X) = g • (x : X)
    rw [← hφ, holonomyHom_apply]
  have hgy : ((φ • y : U) : X) = g • (y : X) := by
    change ((φ.1 y : U) : X) = g • (y : X)
    rw [← hφ, holonomyHom_apply]
  refine hWV ?_
  change (((φ • x : U) : X), ((φ • y : U) : X)) ∈ W
  rw [hgx, hgy]
  exact hEW hxy g

/-- Two continuous group actions `(X₁, G₁)` and `(X₂, G₂)` are *return equivalent* if there exist
adapted sets `U₁ ⊆ X₁` and `U₂ ⊆ X₂` whose holonomy actions `(U₁, ℋ_{1,U₁})` and `(U₂, ℋ_{2,U₂})`
are isomorphic. -/
def AreReturnEquivalent (G₁ X₁ G₂ X₂ : Type*) [Group G₁] [Group G₂]
    [TopologicalSpace X₁] [TopologicalSpace X₂] [MulAction G₁ X₁] [MulAction G₂ X₂]
    [ContinuousConstSMul G₁ X₁] [ContinuousConstSMul G₂ X₂] : Prop :=
  ∃ (U₁ : Set X₁) (U₂ : Set X₂) (h₁ : IsAdapted G₁ U₁) (h₂ : IsAdapted G₂ U₂),
    AreIsomorphic (holonomyGroup h₁) U₁ (holonomyGroup h₂) U₂

/-- Definitional unfolding of `PaperLib.MulAction.AreReturnEquivalent`. -/
theorem areReturnEquivalent_def (G₁ X₁ G₂ X₂ : Type*) [Group G₁] [Group G₂]
    [TopologicalSpace X₁] [TopologicalSpace X₂] [MulAction G₁ X₁] [MulAction G₂ X₂]
    [ContinuousConstSMul G₁ X₁] [ContinuousConstSMul G₂ X₂] :
    AreReturnEquivalent G₁ X₁ G₂ X₂ =
      ∃ (U₁ : Set X₁) (U₂ : Set X₂) (h₁ : IsAdapted G₁ U₁) (h₂ : IsAdapted G₂ U₂),
        AreIsomorphic (holonomyGroup h₁) U₁ (holonomyGroup h₂) U₂ := by
  rfl

/-- Characterization of `PaperLib.MulAction.AreReturnEquivalent`. -/
@[grind =]
theorem areReturnEquivalent_iff (G₁ X₁ G₂ X₂ : Type*) [Group G₁] [Group G₂]
    [TopologicalSpace X₁] [TopologicalSpace X₂] [MulAction G₁ X₁] [MulAction G₂ X₂]
    [ContinuousConstSMul G₁ X₁] [ContinuousConstSMul G₂ X₂] :
    AreReturnEquivalent G₁ X₁ G₂ X₂ ↔
      ∃ (U₁ : Set X₁) (U₂ : Set X₂) (h₁ : IsAdapted G₁ U₁) (h₂ : IsAdapted G₂ U₂),
        AreIsomorphic (holonomyGroup h₁) U₁ (holonomyGroup h₂) U₂ := by
  rfl

theorem AreReturnEquivalent.refl (G X : Type*) [Group G] [TopologicalSpace X] [Nonempty X]
    [MulAction G X] [ContinuousConstSMul G X] : AreReturnEquivalent G X G X :=
  ⟨Set.univ, Set.univ, isAdapted_univ G, isAdapted_univ G, AreIsomorphic.refl _ _⟩

theorem AreReturnEquivalent.symm {G₁ X₁ G₂ X₂ : Type*} [Group G₁] [Group G₂]
    [TopologicalSpace X₁] [TopologicalSpace X₂] [MulAction G₁ X₁] [MulAction G₂ X₂]
    [ContinuousConstSMul G₁ X₁] [ContinuousConstSMul G₂ X₂]
    (hre : AreReturnEquivalent G₁ X₁ G₂ X₂) : AreReturnEquivalent G₂ X₂ G₁ X₁ := by
  obtain ⟨U₁, U₂, h₁, h₂, his⟩ := hre
  exact ⟨U₂, U₁, h₂, h₁, his.symm⟩

/-- Isomorphic continuous actions on nonempty spaces are return equivalent. -/
theorem AreIsomorphic.areReturnEquivalent {G₁ X₁ G₂ X₂ : Type*} [Group G₁] [Group G₂]
    [TopologicalSpace X₁] [TopologicalSpace X₂] [Nonempty X₁]
    [MulAction G₁ X₁] [MulAction G₂ X₂] [ContinuousConstSMul G₁ X₁] [ContinuousConstSMul G₂ X₂]
    (his : AreIsomorphic G₁ X₁ G₂ X₂) : AreReturnEquivalent G₁ X₁ G₂ X₂ := by
  obtain ⟨h, θ, heq⟩ := his
  have hne₂ : Nonempty X₂ := ⟨h (Classical.arbitrary X₁)⟩
  let h₁ := isAdapted_univ G₁ (X := X₁)
  let h₂ := isAdapted_univ G₂ (X := X₂)
  refine ⟨Set.univ, Set.univ, h₁, h₂, ?_⟩
  let hU : (Set.univ : Set X₁) ≃ₜ (Set.univ : Set X₂) :=
    (Homeomorph.Set.univ X₁).trans (h.trans (Homeomorph.Set.univ X₂).symm)
  let conj : ((Set.univ : Set X₁) ≃ₜ (Set.univ : Set X₁)) ≃*
      ((Set.univ : Set X₂) ≃ₜ (Set.univ : Set X₂)) :=
    { toFun := fun φ ↦ (hU.symm.trans φ).trans hU
      invFun := fun ψ ↦ (hU.trans ψ).trans hU.symm
      left_inv := fun φ ↦ by
        ext x
        simp
      right_inv := fun ψ ↦ by
        ext x
        simp
      map_mul' := fun φ₁ φ₂ ↦ by
        ext x
        simp [Homeomorph.mul_def] }
  have hmap_mem : ∀ φ ∈ holonomyGroup h₁, conj φ ∈ holonomyGroup h₂ := by
    rintro φ ⟨⟨g, hg⟩, rfl⟩
    refine ⟨⟨θ g, (by
      simp [MulAction.mem_stabilizer_iff] : θ g ∈ stabilizer G₂ (Set.univ : Set X₂))⟩, ?_⟩
    ext x
    change θ g • x.1 = h (g • h.symm x.1)
    rw [heq, h.apply_symm_apply]
  have hmap_inv : ∀ ψ ∈ holonomyGroup h₂, conj.symm ψ ∈ holonomyGroup h₁ := by
    rintro ψ ⟨⟨g₂, hg₂⟩, rfl⟩
    refine ⟨⟨θ.symm g₂, (by
      simp [MulAction.mem_stabilizer_iff] : θ.symm g₂ ∈ stabilizer G₁ (Set.univ : Set X₁))⟩, ?_⟩
    ext x
    change θ.symm g₂ • x.1 = h.symm (g₂ • h x.1)
    apply h.injective
    rw [h.apply_symm_apply, heq, θ.apply_symm_apply]
  let θH : holonomyGroup h₁ ≃* holonomyGroup h₂ :=
    { toFun := fun φ ↦ ⟨conj φ.1, hmap_mem φ.1 φ.2⟩
      invFun := fun ψ ↦ ⟨conj.symm ψ.1, hmap_inv ψ.1 ψ.2⟩
      left_inv := fun φ ↦ Subtype.ext (conj.symm_apply_apply φ.1)
      right_inv := fun ψ ↦ Subtype.ext (conj.apply_symm_apply ψ.1)
      map_mul' := fun φ₁ φ₂ ↦ Subtype.ext (conj.map_mul φ₁.1 φ₂.1) }
  refine ⟨hU, θH, fun φ x ↦ ?_⟩
  change hU (φ.1 x) = (hU.symm.trans φ.1).trans hU (hU x)
  simp

end Equivalence

end PaperLib.MulAction

/-! ### Section 5: Cantor-Space Positive and Negative Separation Witnesses -/

open _root_.Dynamics

namespace PaperLib.Dynamics

/-- The dyadic odometer multiplicative action `Multiplicative ℤ ↷ (ℕ → Bool)`, induced from
`Dynamics.odometerAddAction`. -/
@[expose, instance_reducible]
def odometerMulAction : MulAction (Multiplicative ℤ) (ℕ → Bool) :=
  @Multiplicative.mulAction ℤ (ℕ → Bool) _ odometerAddAction

theorem odometerMulAction_def :
    (odometerMulAction : MulAction (Multiplicative ℤ) (ℕ → Bool)) =
      @Multiplicative.mulAction ℤ (ℕ → Bool) _ odometerAddAction := rfl

/-- Pointwise evaluation of `PaperLib.Dynamics.odometerMulAction`. -/
@[simp, grind =]
theorem odometerMulAction_smul (g : Multiplicative ℤ) (x : ℕ → Bool) :
    @SMul.smul (Multiplicative ℤ) (ℕ → Bool) odometerMulAction.toSMul g x =
      (PiNat.odometer ^ Multiplicative.toAdd g) x := rfl

theorem continuousConstSMul_odometerMulAction :
    @ContinuousConstSMul (Multiplicative ℤ) (ℕ → Bool) _ odometerMulAction.toSMul :=
  @ContinuousConstSMul.mk (Multiplicative ℤ) (ℕ → Bool) _ odometerMulAction.toSMul fun g ↦
    (PiNat.odometer ^ Multiplicative.toAdd g).continuous

theorem isMinimal_odometerMulAction :
    @MulAction.IsMinimal (Multiplicative ℤ) (ℕ → Bool) _ _ odometerMulAction := by
  let _ : AddAction ℤ (ℕ → Bool) := odometerAddAction
  have _ : AddAction.IsMinimal ℤ (ℕ → Bool) := isMinimal_odometerAddAction
  exact ⟨fun x ↦ by rw [Multiplicative.mulAction_orbit]; exact AddAction.dense_orbit ℤ x⟩

theorem isUniformEquicontinuous_odometerMulAction :
    @MulAction.IsUniformEquicontinuous (Multiplicative ℤ) (ℕ → Bool) _
      odometerMulAction.toSMul := by
  let _ : AddAction ℤ (ℕ → Bool) := odometerAddAction
  have _ : AddAction.IsUniformEquicontinuous ℤ (ℕ → Bool) :=
    isUniformEquicontinuous_odometerAddAction
  exact inferInstance

/-- Positive `[Nontrivial]` Cantor-space witness: the dyadic odometer `Multiplicative ℤ ↷
(ℕ → Bool)` on Cantor space `ℕ → Bool` is minimal, uniformly equicontinuous, has finite clopen
orbits, and admits a strictly decreasing adapted neighborhood basis with strictly decreasing
stabilizer chain at `fun _ ↦ false`. -/
private theorem odometerMulAction_cantor_witness :
    ∃ (G X : Type) (_ : Group G) (_ : Nontrivial G) (_ : UniformSpace X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : TotallyDisconnectedSpace X)
      (_ : FirstCountableTopology X) (_ : Nontrivial X)
      (instA : MulAction G X) (_ : ContinuousConstSMul G X),
      @MulAction.IsMinimal G X _ _ instA ∧
      @MulAction.IsUniformEquicontinuous G X _ instA.toSMul ∧
      (∀ U : Clopens X, (Set.range fun g : G ↦ @SMul.smul G (Set X)
        (@Set.smulSet G X instA.toSMul) g (U : Set X)).Finite) ∧
      ∃ (x : X) (b : @PaperLib.MulAction.AdaptedBasis G X _ instA.toSMul x),
        b.sets 0 = ⊤ ∧ StrictAnti b.sets ∧
          StrictAnti (@PaperLib.MulAction.AdaptedBasis.stabilizerChain G X _ _ instA x b) := by
  let instMul := odometerMulAction
  have hcont := continuousConstSMul_odometerMulAction
  have hmin := isMinimal_odometerMulAction
  have hueq := isUniformEquicontinuous_odometerMulAction
  have hfin : ∀ U : Clopens (ℕ → Bool), (Set.range fun g : Multiplicative ℤ ↦
      @SMul.smul (Multiplicative ℤ) (Set (ℕ → Bool))
        (@Set.smulSet (Multiplicative ℤ) (ℕ → Bool) instMul.toSMul)
        g (U : Set (ℕ → Bool))).Finite :=
    fun U ↦ @PaperLib.MulAction.IsUniformEquicontinuous.finite_range_smul_clopen
      (Multiplicative ℤ) (ℕ → Bool) _ _ _ instMul hueq U
  have hno : ¬ IsOpen ({(fun _ : ℕ ↦ false)} : Set (ℕ → Bool)) :=
    TopologicalSpace.not_isOpen_singleton_nat_bool _
  have heq : @MulAction.IsEquicontinuous (Multiplicative ℤ) (ℕ → Bool) _ instMul.toSMul :=
    (@MulAction.isEquicontinuous_iff_isUniformEquicontinuous (Multiplicative ℤ) (ℕ → Bool) _
      instMul.toSMul _).mpr hueq
  obtain ⟨b, hb0, hb_strict⟩ :=
    @PaperLib.MulAction.exists_strictAnti_adaptedBasis (Multiplicative ℤ) (ℕ → Bool) _ _ _ _ _ _
      instMul heq (fun _ ↦ false) hno
  exact ⟨Multiplicative ℤ, ℕ → Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, instMul, hcont, hmin, hueq, hfin,
    (fun _ ↦ false), b, hb0, hb_strict,
    @PaperLib.MulAction.AdaptedBasis.stabilizerChain_strictAnti (Multiplicative ℤ) (ℕ → Bool) _ _
      instMul _ hmin b hb_strict⟩

/-- Negative `[Nontrivial]` separation witness: the two-sided Bernoulli shift
`Multiplicative ℤ ↷ (ℤ → Bool)` on the Cantor space `ℤ → Bool` has a clopen cylinder with
infinite orbit and hence fails equicontinuity. -/
private theorem shift_not_isEquicontinuous_witness :
    ∃ (G X : Type) (_ : Group G) (_ : Nontrivial G) (_ : UniformSpace X)
      (_ : CompactSpace X) (_ : T2Space X) (_ : TotallyDisconnectedSpace X)
      (_ : Nontrivial X) (instA : MulAction G X) (_ : ContinuousConstSMul G X),
      (∃ U : Clopens X, (Set.range fun g : G ↦ @SMul.smul G (Set X)
        (@Set.smulSet G X instA.toSMul) g (U : Set X)).Infinite) ∧
      ¬ @MulAction.IsEquicontinuous G X _ instA.toSMul := by
  let instMul : MulAction (Multiplicative ℤ) (ℤ → Bool) :=
    { smul g x i := x (i + Multiplicative.toAdd g)
      one_smul x := by
        ext i
        change x (i + Multiplicative.toAdd (1 : Multiplicative ℤ)) = x i
        rw [toAdd_one, add_zero]
      mul_smul g₁ g₂ x := by
        ext i
        change x (i + Multiplicative.toAdd (g₁ * g₂)) =
          x ((i + Multiplicative.toAdd g₁) + Multiplicative.toAdd g₂)
        rw [toAdd_mul, add_assoc] }
  have hcont : @ContinuousConstSMul (Multiplicative ℤ) (ℤ → Bool) _ instMul.toSMul :=
    ⟨fun g ↦ continuous_pi fun i ↦ continuous_apply (i + Multiplicative.toAdd g)⟩
  let U : Clopens (ℤ → Bool) :=
    ⟨{x : ℤ → Bool | x 0 = true},
      ⟨isClosed_eq (continuous_apply 0) continuous_const, by
        have h_eq : {x : ℤ → Bool | x 0 = true} = {x : ℤ → Bool | x 0 ≠ false} := by
          ext x
          cases x 0 <;> simp
        rw [h_eq]
        exact isOpen_ne_fun (continuous_apply 0) continuous_const⟩⟩
  have hinf : (Set.range fun g : Multiplicative ℤ ↦
      @SMul.smul (Multiplicative ℤ) (Set (ℤ → Bool))
        (@Set.smulSet (Multiplicative ℤ) (ℤ → Bool) instMul.toSMul)
        g (U : Set (ℤ → Bool))).Infinite := by
    let φ : ℤ → Set (ℤ → Bool) := fun n ↦
      @SMul.smul (Multiplicative ℤ) (Set (ℤ → Bool))
        (@Set.smulSet (Multiplicative ℤ) (ℤ → Bool) instMul.toSMul)
        (Multiplicative.ofAdd (-n)) (U : Set (ℤ → Bool))
    have hinj : Function.Injective φ := by
      intro m n hmn
      let x : ℤ → Bool := fun k ↦ decide (k = m)
      have hxm : x ∈ φ m := by
        refine ⟨fun k ↦ decide (k = 0), rfl, funext fun k ↦ ?_⟩
        change decide (k + Multiplicative.toAdd (Multiplicative.ofAdd (-m)) = 0) = decide (k = m)
        rw [toAdd_ofAdd, decide_eq_decide]
        omega
      have hxn : x ∈ φ n := hmn ▸ hxm
      obtain ⟨y, hyU, hyx⟩ := hxn
      have hyn := congrFun hyx n
      change y (n + Multiplicative.toAdd (Multiplicative.ofAdd (-n))) = decide (n = m) at hyn
      rw [toAdd_ofAdd, add_neg_cancel] at hyn
      have hy0 : y 0 = true := hyU
      rw [hy0] at hyn
      exact (decide_eq_true_iff.mp hyn.symm).symm
    exact (Set.infinite_range_of_injective hinj).mono (by
      rintro _ ⟨n, rfl⟩
      exact ⟨Multiplicative.ofAdd (-n), rfl⟩)
  have hnot : ¬ @MulAction.IsEquicontinuous (Multiplicative ℤ) (ℤ → Bool) _ instMul.toSMul := by
    intro heq
    exact hinf (@PaperLib.MulAction.IsEquicontinuous.finite_range_smul_clopen (Multiplicative ℤ)
      (ℤ → Bool) _ _ _ instMul heq U)
  exact ⟨Multiplicative ℤ, ℤ → Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, instMul, hcont, ⟨U, hinf⟩, hnot⟩

end PaperLib.Dynamics
