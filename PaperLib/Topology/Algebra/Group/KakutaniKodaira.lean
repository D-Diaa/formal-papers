module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.OpenSubgroup

import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
import PaperLib.Topology.LocallyCompactGroupLie.Basic
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.Topology.Algebra.Group.OpenSubgroup.SigmaCompact

/-!
# The Kakutani–Kodaira Theorem, Open σ-Compact Subgroups, and Totally Disconnected Quotients

This module develops quotient permanence and open σ-compact subgroup reductions for locally compact
topological groups, proves the countable identity-intersection metrizability criterion and the
countable-sequence Kakutani–Kodaira theorem, establishes strictly decreasing compact-open subgroup
neighborhood bases in nondiscrete metrizable locally profinite groups, and introduces
compact-by-discrete topological groups together with connected and totally disconnected
counterexamples (`Multiplicative ℝ` and the $p$-adic affine dilation semidirect product
`TopologicalGroup.PadicDilationGroup p`).

## Main declarations

- `TopologicalGroup.locallyCompactSpace_quotient`,
  `TopologicalGroup.sigmaCompactSpace_quotient`,
  `TopologicalGroup.compactSpace_of_compactSpace_quotient`,
  `TopologicalGroup.discreteTopology_quotient_iff_isOpen`,
  `TopologicalGroup.totallyDisconnectedSpace_quotient`: permanence of local compactness,
  σ-compactness, compactness of extensions, discreteness, and total disconnectedness under
  passage to topological group quotients.
- `TopologicalGroup.exists_noncompact_sigmaCompact_openSubgroup`: every noncompact weakly locally
  compact topological group admits a noncompact σ-compact open subgroup.
- `TopologicalGroup.interior_singleton_one_eq_empty_iff`,
  `TopologicalGroup.firstCountableTopology_of_iInter_nhds_one_eq_singleton`,
  `TopologicalGroup.exists_seq_nhds_one_iInter_eq_singleton_iff_metrizableSpace`: countable
  identity-intersection characterizations of first-countability and metrizability on locally
  compact Hausdorff groups.
- `TopologicalGroup.exists_compact_normal_subgroup_subset_iInter_metrizable_quotient`,
  `TopologicalGroup.exists_compact_normal_subgroup_subset_metrizable_quotient`: the
  countable-sequence and single-neighborhood Kakutani–Kodaira theorems.
- `TopologicalGroup.exists_strictAnti_compact_openSubgroup_basis`: strictly decreasing compact-open
  subgroup basis of `𝓝 1` on nondiscrete first-countable locally compact Hausdorff totally
  disconnected groups.
- `TopologicalGroup.IsCompactByDiscrete`, `TopologicalGroup.PadicDilationGroup`,
  `TopologicalGroup.not_isCompactByDiscrete_multiplicative_real`,
  `TopologicalGroup.not_isCompactByDiscrete_padicDilationGroup`: compact-by-discrete groups and
  the $p$-adic dilation group $\mathbb{Q}_p \rtimes \mathbb{Z}$.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set TopologicalSpace Topology
open scoped Pointwise

namespace TopologicalGroup

/-! ### Quotient Permanence, Compact Extensions, and Van Dantzig Descent -/

section QuotientPermanence

/-- For any subgroup `N` of a locally compact topological group `G`, the left coset space `G ⧸ N`
is locally compact. -/
@[to_additive TopologicalAddGroup.locallyCompactSpace_quotient
  /-- For any additive subgroup `N` of a locally compact topological additive group `G`, the coset
  space `G ⧸ N` is locally compact. -/]
theorem locallyCompactSpace_quotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (N : Subgroup G) :
    LocallyCompactSpace (G ⧸ N) :=
  IsOpenQuotientMap.locallyCompactSpace
    ⟨QuotientGroup.mk_surjective, QuotientGroup.continuous_mk,
      fun _ ↦ QuotientGroup.isOpenMap_coe _⟩

/-- For any subgroup `N` of a group `G` equipped with a σ-compact topology, the left coset space
`G ⧸ N` is σ-compact. -/
@[to_additive TopologicalAddGroup.sigmaCompactSpace_quotient
  /-- For any additive subgroup `N` of an additive group `G` equipped with a σ-compact topology,
  the coset space `G ⧸ N` is σ-compact. -/]
theorem sigmaCompactSpace_quotient {G : Type*} [Group G] [TopologicalSpace G]
    [SigmaCompactSpace G] (N : Subgroup G) :
    SigmaCompactSpace (G ⧸ N) := by
  rw [← isSigmaCompact_univ_iff, ← QuotientGroup.mk_surjective.range_eq, ← image_univ]
  exact isSigmaCompact_univ.image QuotientGroup.continuous_mk

/-- In any topological group `G`, if a subgroup `N` is compact in the subspace topology and the
coset space `G ⧸ N` is compact, then `G` itself is compact. -/
@[to_additive TopologicalAddGroup.compactSpace_of_compactSpace_quotient
  /-- In any topological additive group `G`, if an additive subgroup `N` is compact in the subspace
  topology and `G ⧸ N` is compact, then `G` is compact. -/]
theorem compactSpace_of_compactSpace_quotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G)
    [CompactSpace N] [CompactSpace (G ⧸ N)] : CompactSpace G := by
  classical
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  intro ι U hU_open hU_cov
  let π : G → G ⧸ N := QuotientGroup.mk
  have hN_comp : IsCompact (N : Set G) := isCompact_iff_compactSpace.mpr inferInstance
  have hcoset : ∀ y : G ⧸ N, ∃ (g : G) (F : Finset ι) (W : Set G),
      π g = y ∧ IsOpen W ∧ g ∈ W ∧ W * (N : Set G) ⊆ ⋃ i ∈ F, U i := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    have hgN_comp : IsCompact ((g * ·) '' (N : Set G)) :=
      hN_comp.image (continuous_const_mul g)
    obtain ⟨F, hF⟩ := hgN_comp.elim_finite_subcover U hU_open
      (fun x _ ↦ hU_cov (mem_univ x))
    let V : Set G := ⋃ i ∈ F, U i
    have hV_open : IsOpen V := isOpen_biUnion fun i _ ↦ hU_open i
    have hprod : ({g} : Set G) ×ˢ (N : Set G) ⊆ (fun p : G × G ↦ p.1 * p.2) ⁻¹' V := by
      rintro ⟨a, b⟩ ⟨rfl, hb⟩
      exact hF ⟨b, hb, rfl⟩
    obtain ⟨W, _, hW_open, _, hgW, hNW, hWN⟩ :=
      generalized_tube_lemma isCompact_singleton hN_comp (hV_open.preimage continuous_mul) hprod
    refine ⟨g, F, W, rfl, hW_open, hgW (mem_singleton g), ?_⟩
    rintro _ ⟨w, hw, n, hn, rfl⟩
    exact @hWN (w, n) ⟨hw, hNW hn⟩
  choose g F W hg_eq hW_open hgW hWN using hcoset
  have hQ_cov : (univ : Set (G ⧸ N)) ⊆ ⋃ y : G ⧸ N, π '' W y := by
    intro y _
    exact mem_iUnion.mpr ⟨y, g y, hgW y, hg_eq y⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun y : G ⧸ N ↦ π '' W y)
    (fun y ↦ QuotientGroup.isOpenMap_coe _ (hW_open y)) hQ_cov
  refine ⟨S.biUnion F, fun x _ ↦ ?_⟩
  obtain ⟨y, hyS, w, hw, hwx⟩ := mem_iUnion₂.mp (hS (mem_univ (π x)))
  have hw_inv_x : w⁻¹ * x ∈ N := QuotientGroup.eq.mp hwx
  have hx_mem : x ∈ W y * (N : Set G) := ⟨w, hw, w⁻¹ * x, hw_inv_x, mul_inv_cancel_left w x⟩
  obtain ⟨i, hiF, hxi⟩ := mem_iUnion₂.mp (hWN y hx_mem)
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨y, hyS, hiF⟩, hxi⟩

/-- For any subgroup `N` of a topological group `G`, the coset space `G ⧸ N` has the discrete
topology if and only if `N` is open in `G`. -/
@[to_additive TopologicalAddGroup.discreteTopology_quotient_iff_isOpen
  /-- For any additive subgroup `N` of a topological additive group `G`, the coset space `G ⧸ N`
  has the discrete topology if and only if `N` is open in `G`. -/]
theorem discreteTopology_quotient_iff_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (N : Subgroup G) :
    DiscreteTopology (G ⧸ N) ↔ IsOpen (N : Set G) := by
  refine ⟨fun _ ↦ ?_, fun hopen ↦ QuotientGroup.discreteTopology hopen⟩
  have hpre : (QuotientGroup.mk : G → G ⧸ N) ⁻¹' {QuotientGroup.mk (1 : G)} = (N : Set G) := by
    ext g
    simp [QuotientGroup.eq]
  rw [← hpre]
  exact (isOpen_discrete {QuotientGroup.mk (1 : G)}).preimage QuotientGroup.continuous_mk

/-- The quotient of a locally compact Hausdorff totally disconnected topological group `G` by any
closed normal subgroup `N` is totally disconnected. -/
theorem totallyDisconnectedSpace_quotient {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (N : Subgroup G) [N.Normal] [IsClosed (N : Set G)] :
    TotallyDisconnectedSpace (G ⧸ N) := by
  have hlc : LocallyCompactSpace (G ⧸ N) := locallyCompactSpace_quotient N
  have ht2 : T2Space (G ⧸ N) := inferInstance
  apply IsLocallyProfinite.totallyDisconnectedSpace
  refine ⟨ht2, hlc, fun W hW ↦ ?_⟩
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  have hpre : π ⁻¹' W ∈ 𝓝 (1 : G) :=
    QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds (by simpa [π] using hW)
  obtain ⟨K, hK_comp, hK_sub⟩ :=
    exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace hpre
  let KQ : OpenSubgroup (G ⧸ N) :=
    { toSubgroup := K.toSubgroup.map π
      isOpen' := by
        change IsOpen (QuotientGroup.mk '' (K : Set G))
        exact QuotientGroup.isOpenMap_coe _ K.isOpen }
  have hKQ_comp : IsCompact (KQ : Set (G ⧸ N)) := by
    change IsCompact (QuotientGroup.mk '' (K : Set G))
    exact (isCompact_iff_compactSpace.mpr hK_comp).image QuotientGroup.continuous_mk
  refine ⟨KQ, isCompact_iff_compactSpace.mp hKQ_comp, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hK_sub hx

end QuotientPermanence

/-! ### Noncompact σ-Compact Open Subgroups -/

section NoncompactSigmaCompactOpen

/-- Every noncompact weakly locally compact topological group `G` contains an open subgroup `H`
that is σ-compact and noncompact in the subspace topology. -/
@[to_additive TopologicalAddGroup.exists_noncompact_sigmaCompact_openSubgroup
  /-- Every noncompact weakly locally compact topological additive group `G` contains an open
  additive subgroup `H` that is σ-compact and noncompact in the subspace topology. -/]
theorem exists_noncompact_sigmaCompact_openSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] (hnc : ¬ CompactSpace G) :
    ∃ H : OpenSubgroup G, ¬ CompactSpace H ∧ SigmaCompactSpace H := by
  classical
  by_cases hex : ∃ H : OpenSubgroup G, ¬ IsCompact (H : Set G) ∧ IsSigmaCompact (H : Set G)
  · obtain ⟨H, hH_nc, hH_sc⟩ := hex
    exact ⟨H, fun hc ↦ hH_nc (isCompact_iff_compactSpace.mpr hc),
      isSigmaCompact_iff_sigmaCompactSpace.mp hH_sc⟩
  · push Not at hex
    have hstep : ∀ L : OpenSubgroup G, IsSigmaCompact (L : Set G) →
        ∃ L' : OpenSubgroup G, L < L' ∧ IsSigmaCompact (L' : Set G) := by
      intro L hL_sc
      have hL_comp : IsCompact (L : Set G) := by
        by_contra hnc_L
        exact hex L hnc_L hL_sc
      have hL_ne : (L : Set G) ≠ univ := fun huniv ↦
        hnc (isCompact_univ_iff.mp (huniv ▸ hL_comp))
      have hx_ex : ∃ x : G, x ∉ (L : Set G) := by
        by_contra! hall
        exact hL_ne (eq_univ_of_forall hall)
      obtain ⟨x, hxL⟩ := hx_ex
      obtain ⟨C, hC_comp, hC_eq⟩ := hL_sc
      have hLx_sc : IsSigmaCompact ((L : Set G) ∪ {x}) :=
        ⟨fun n ↦ C n ∪ {x}, fun n ↦ (hC_comp n).union isCompact_singleton, by
          ext y
          simp only [mem_iUnion, mem_union, mem_singleton_iff, ← hC_eq]
          exact ⟨fun ⟨i, h⟩ ↦ h.elim (fun hy ↦ Or.inl ⟨i, hy⟩) Or.inr,
            fun h ↦ h.elim (fun ⟨i, hy⟩ ↦ ⟨i, Or.inl hy⟩) (fun hy ↦ ⟨0, Or.inr hy⟩)⟩⟩
      obtain ⟨L', hsub', hL'_sc⟩ := IsSigmaCompact.exists_openSubgroup hLx_sc
      have hle : L ≤ L' := subset_union_left.trans hsub'
      have hxL' : x ∈ L' := hsub' (Or.inr rfl)
      exact ⟨L', lt_of_le_not_ge hle fun hge ↦ hxL (hge hxL'), hL'_sc⟩
    let P := { L : OpenSubgroup G // IsSigmaCompact (L : Set G) }
    have h0 := IsSigmaCompact.exists_openSubgroup (isSigmaCompact_empty (X := G))
    let p0 : P := ⟨h0.choose, h0.choose_spec.2⟩
    let stepFn : P → P := fun q ↦
      let hs := hstep q.1 q.2
      ⟨hs.choose, hs.choose_spec.2⟩
    let chain : ℕ → P := fun n ↦ Nat.rec p0 (fun _ prev ↦ stepFn prev) n
    let K : ℕ → OpenSubgroup G := fun n ↦ (chain n).1
    have hK_lt : ∀ n, K n < K (n + 1) := fun n ↦ (hstep (chain n).1 (chain n).2).choose_spec.1
    have hK_mono : Monotone K :=
      monotone_nat_of_le_succ fun n ↦ (hK_lt n).le
    let H : OpenSubgroup G :=
      { carrier := ⋃ n : ℕ, (K n : Set G)
        mul_mem' := by
          intro a b ha hb
          obtain ⟨m, hm⟩ := mem_iUnion.mp ha
          obtain ⟨n, hn⟩ := mem_iUnion.mp hb
          exact mem_iUnion.mpr ⟨max m n,
            (K (max m n)).mul_mem (hK_mono (le_max_left m n) hm)
              (hK_mono (le_max_right m n) hn)⟩
        one_mem' := mem_iUnion.mpr ⟨0, (K 0).one_mem⟩
        inv_mem' := by
          intro a ha
          obtain ⟨n, hn⟩ := mem_iUnion.mp ha
          exact mem_iUnion.mpr ⟨n, (K n).inv_mem hn⟩
        isOpen' := isOpen_iUnion fun n ↦ (K n).isOpen }
    have hH_sc : IsSigmaCompact (H : Set G) :=
      isSigmaCompact_iUnion _ fun n ↦ (chain n).2
    have hH_nc : ¬ IsCompact (H : Set G) := by
      intro hcomp
      obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun n : ℕ ↦ (K n : Set G))
        (fun n ↦ (K n).isOpen) Subset.rfl
      let M : ℕ := s.sup fun n ↦ n
      have hsub_M : (H : Set G) ⊆ (K M : Set G) := by
        intro x hx
        obtain ⟨n, hns, hxn⟩ := mem_iUnion₂.mp (hs hx)
        exact hK_mono (Finset.le_sup (f := fun k : ℕ ↦ k) hns) hxn
      have hle_M : K (M + 1) ≤ K M :=
        (subset_iUnion (fun n ↦ (K n : Set G)) (M + 1)).trans hsub_M
      exact (hK_lt M).not_ge hle_M
    exact ⟨H, fun hc ↦ hH_nc (isCompact_iff_compactSpace.mpr hc),
      isSigmaCompact_iff_sigmaCompactSpace.mp hH_sc⟩

end NoncompactSigmaCompactOpen

/-! ### Countable Identity Intersections and Metrizability -/

section CountableIdentityIntersection

/-- In a topological group `G`, the interior of `{1}` is empty if and only if `G` does not carry
the discrete topology. -/
@[to_additive TopologicalAddGroup.interior_singleton_zero_eq_empty_iff
  /-- In a topological additive group `G`, the interior of `{0}` is empty if and only if `G` does
  not carry the discrete topology. -/]
theorem interior_singleton_one_eq_empty_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    interior ({(1 : G)} : Set G) = ∅ ↔ ¬ DiscreteTopology G := by
  rw [discreteTopology_iff_isOpen_singleton_one]
  refine ⟨fun hemp hopen ↦ ?_, fun hnot_open ↦ eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  · have h1 : (1 : G) ∈ interior ({(1 : G)} : Set G) := by
      rw [hopen.interior_eq]
      exact rfl
    rw [hemp] at h1
    exact h1
  · obtain rfl : x = 1 := interior_subset hx
    refine hnot_open ?_
    have hsub : ({(1 : G)} : Set G) ⊆ interior ({(1 : G)} : Set G) := singleton_subset_iff.mpr hx
    rw [← Subset.antisymm interior_subset hsub]
    exact isOpen_interior

/-- In a locally compact Hausdorff topological group `G`, if a countable family `U : ℕ → Set G`
of identity neighborhoods satisfies `(⋂ n, U n) = {1}`, then `G` is first-countable. -/
@[to_additive TopologicalAddGroup.firstCountableTopology_of_iInter_nhds_zero_eq_singleton
  /-- In a locally compact Hausdorff topological additive group `G`, if a countable family
  `U : ℕ → Set G` of neighborhoods of `0` satisfies `(⋂ n, U n) = {0}`, then `G` is
  first-countable. -/]
theorem firstCountableTopology_of_iInter_nhds_one_eq_singleton {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {U : ℕ → Set G} (hU : ∀ n, U n ∈ 𝓝 (1 : G))
    (hinter : (⋂ n, U n) = {(1 : G)}) : FirstCountableTopology G := by
  have hcpt : ∀ n : ℕ, ∃ C : Set G, IsCompact C ∧ C ∈ 𝓝 (1 : G) ∧ C ⊆ U n := by
    intro n
    obtain ⟨O, hOU, hO_open, h1O⟩ := mem_nhds_iff.mp (hU n)
    obtain ⟨C, hC_comp, h1_intC, hCO⟩ := exists_compact_subset hO_open h1O
    exact ⟨C, hC_comp, mem_interior_iff_mem_nhds.mp h1_intC, hCO.trans hOU⟩
  choose C hC_comp hC_nhds hCU using hcpt
  let B : ℕ → Set G := fun n ↦ ⋂ k ∈ Finset.range (n + 1), C k
  have hB_nhds : ∀ n, B n ∈ 𝓝 (1 : G) := fun n ↦
    (Filter.biInter_mem (Finset.range (n + 1)).finite_toSet).mpr fun k _ ↦ hC_nhds k
  have hB_closed : ∀ n, IsClosed (B n) := fun n ↦
    isClosed_biInter fun k _ ↦ (hC_comp k).isClosed
  have hB_comp : ∀ n, IsCompact (B n) := fun n ↦
    (hC_comp 0).of_isClosed_subset (hB_closed n) fun x hx ↦
      mem_iInter₂.mp hx 0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  have hB_anti : Antitone B := fun m n hmn x hx ↦
    mem_iInter₂.mpr fun k hk ↦ mem_iInter₂.mp hx k
      (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.add_le_add_right hmn 1)))
  have hB_inter : (⋂ n, B n) ⊆ {(1 : G)} := by
    rw [← hinter]
    refine iInter_mono fun n x hx ↦ hCU n ?_
    exact mem_iInter₂.mp hx n (Finset.mem_range.mpr (Nat.lt_succ_self n))
  have hbasis : (𝓝 (1 : G)).HasBasis (fun _ : ℕ ↦ True) B := by
    refine ⟨fun W ↦ ⟨fun hW ↦ ?_, fun ⟨n, _, hnW⟩ ↦ mem_of_superset (hB_nhds n) hnW⟩⟩
    obtain ⟨V, hVW, hV_open, h1V⟩ := mem_nhds_iff.mp hW
    let F : ℕ → Set G := fun n ↦ B n \ V
    have hF_closed : ∀ n, IsClosed (F n) := fun n ↦ (hB_closed n).sdiff hV_open
    have hF_anti : Antitone F := fun _ _ hle ↦ sdiff_subset_sdiff_left (hB_anti hle)
    have hF_empty : ∃ n, F n = ∅ := by
      by_contra hne
      push Not at hne
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F
        (fun a b ↦ ⟨max a b, hF_anti (le_max_left a b), hF_anti (le_max_right a b)⟩) hne
        (fun n ↦ (hB_comp n).of_isClosed_subset (hF_closed n) sdiff_subset) hF_closed
      have hx1 : x = 1 := hB_inter (mem_iInter.mpr fun n ↦ (mem_iInter.mp hx n).1)
      exact (mem_iInter.mp hx 0).2 (hx1 ▸ h1V)
    obtain ⟨n, hn⟩ := hF_empty
    refine ⟨n, trivial, fun x hx ↦ hVW ?_⟩
    by_contra hxV
    have hxF : x ∈ F n := ⟨hx, hxV⟩
    rw [hn] at hxF
    exact hxF
  have _ : (𝓝 (1 : G)).IsCountablyGenerated :=
    (Filter.HasCountableBasis.mk hbasis countable_univ).isCountablyGenerated
  refine ⟨fun x ↦ ?_⟩
  rw [← map_mul_left_nhds_one x]
  exact Filter.map.isCountablyGenerated _ _

/-- A locally compact Hausdorff topological group `G` is metrizable if and only if there exists a
sequence `U : ℕ → Set G` of identity neighborhoods whose intersection is `{1}`. -/
@[to_additive TopologicalAddGroup.exists_seq_nhds_zero_iInter_eq_singleton_iff_metrizableSpace
  /-- A locally compact Hausdorff topological additive group `G` is metrizable if and only if there
  exists a sequence `U : ℕ → Set G` of neighborhoods of `0` whose intersection is `{0}`. -/]
theorem exists_seq_nhds_one_iInter_eq_singleton_iff_metrizableSpace (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    (∃ U : ℕ → Set G, (∀ n, U n ∈ 𝓝 (1 : G)) ∧ (⋂ n, U n) = {(1 : G)}) ↔
      MetrizableSpace G := by
  refine ⟨fun ⟨U, hU, hinter⟩ ↦ ?_, fun hmet ↦ ?_⟩
  · have _ : FirstCountableTopology G :=
      firstCountableTopology_of_iInter_nhds_one_eq_singleton hU hinter
    exact metrizableSpace_of_firstCountableTopology
  · have _ : FirstCountableTopology G := hmet.firstCountableTopology
    obtain ⟨U, hU_basis, -⟩ := (𝓝 (1 : G)).exists_antitone_basis
    refine ⟨U, fun n ↦ hU_basis.mem_of_mem trivial, Subset.antisymm (fun x hx ↦ ?_) ?_⟩
    · by_contra hx1
      have hcompl : ({x}ᶜ : Set G) ∈ 𝓝 (1 : G) :=
        isClosed_singleton.isOpen_compl.mem_nhds fun h1x ↦ hx1 h1x.symm
      obtain ⟨n, -, hn⟩ := hU_basis.mem_iff.mp hcompl
      exact hn (mem_iInter.mp hx n) rfl
    · refine singleton_subset_iff.mpr (mem_iInter.mpr fun n ↦ ?_)
      exact mem_of_mem_nhds (hU_basis.mem_of_mem trivial)

end CountableIdentityIntersection

/-! ### The Countable-Sequence Kakutani–Kodaira Theorem -/

section KakutaniKodaira

private lemma exists_compact_symm_nhds_one_conj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    {C S T : Set G} (hC : IsCompact C) (hS : S ∈ 𝓝 (1 : G)) (hT : T ∈ 𝓝 (1 : G)) :
    ∃ W : Set G, IsCompact W ∧ W ∈ 𝓝 (1 : G) ∧ W⁻¹ = W ∧ W ⊆ S ∩ T ∧ W * W ⊆ S ∧
      ∀ c ∈ C, ∀ x ∈ W, c * x * c⁻¹ ∈ S := by
  obtain ⟨S₁, hS₁_nhds, hS₁_mul⟩ := exists_nhds_one_split hS
  have hS₁_sub : S₁ ⊆ S := fun x hx ↦ by
    simpa using hS₁_mul x hx 1 (mem_of_mem_nhds hS₁_nhds)
  have hconj : ∃ W₀ ∈ 𝓝 (1 : G), ∀ c ∈ C, ∀ x ∈ W₀, c * x * c⁻¹ ∈ S := by
    have hpt : ∀ c ∈ C, ∃ (A B : Set G), IsOpen A ∧ c ∈ A ∧ IsOpen B ∧ (1 : G) ∈ B ∧
        ∀ a ∈ A, ∀ b ∈ B, a * b * a⁻¹ ∈ S := by
      intro c _
      have hcont : ContinuousAt (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) (c, 1) :=
        ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).continuousAt
      have hpre : (fun p : G × G ↦ p.1 * p.2 * p.1⁻¹) ⁻¹' S ∈ 𝓝 (c, (1 : G)) :=
        hcont.preimage_mem_nhds (by simpa using hS)
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
      obtain ⟨A₀, hA₀, B₀, hB₀, hAB⟩ := hpre
      obtain ⟨A, hAA₀, hA_open, hcA⟩ := mem_nhds_iff.mp hA₀
      obtain ⟨B, hBB₀, hB_open, h1B⟩ := mem_nhds_iff.mp hB₀
      exact ⟨A, B, hA_open, hcA, hB_open, h1B, fun a ha b hb ↦
        hAB (mk_mem_prod (hAA₀ ha) (hBB₀ hb))⟩
    choose A B hA_open hcA hB_open h1B hAB using hpt
    obtain ⟨F, hF⟩ := hC.elim_finite_subcover (fun c : C ↦ A c.1 c.2)
      (fun c ↦ hA_open c.1 c.2) fun c hc ↦ mem_iUnion.mpr ⟨⟨c, hc⟩, hcA c hc⟩
    refine ⟨⋂ c ∈ F, B c.1 c.2,
      (Filter.biInter_mem F.finite_toSet).mpr fun c _ ↦ (hB_open c.1 c.2).mem_nhds (h1B c.1 c.2),
      fun c hc x hx ↦ ?_⟩
    obtain ⟨d, hdF, hcd⟩ := mem_iUnion₂.mp (hF hc)
    exact hAB d.1 d.2 c hcd x (mem_iInter₂.mp hx d hdF)
  obtain ⟨W₀, hW₀_nhds, hW₀_conj⟩ := hconj
  obtain ⟨K₀, _, hK₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have htarget : K₀ ∩ S₁ ∩ T ∩ W₀ ∈ 𝓝 (1 : G) :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hK₀_nhds hS₁_nhds) hT) hW₀_nhds
  obtain ⟨O, hO_sub, hO_open, h1O⟩ := mem_nhds_iff.mp htarget
  obtain ⟨K₁, hK₁_comp, hK₁_int, hK₁_sub⟩ := exists_compact_subset hO_open h1O
  have hK₁_nhds : K₁ ∈ 𝓝 (1 : G) := mem_interior_iff_mem_nhds.mp hK₁_int
  let W : Set G := K₁ ∩ K₁⁻¹
  have hW_sub_O : W ⊆ O := inter_subset_left.trans hK₁_sub
  refine ⟨W, hK₁_comp.inter hK₁_comp.inv,
    Filter.inter_mem hK₁_nhds (inv_mem_nhds_one G hK₁_nhds),
    by ext x; simp [W, and_comm],
    fun x hx ↦ ⟨hS₁_sub (hO_sub (hW_sub_O hx)).1.1.2, (hO_sub (hW_sub_O hx)).1.2⟩,
    ?_, fun c hc x hx ↦ hW₀_conj c hc x (hO_sub (hW_sub_O hx)).2⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact hS₁_mul a (hO_sub (hW_sub_O ha)).1.1.2 b (hO_sub (hW_sub_O hb)).1.1.2

/-- **Kakutani–Kodaira theorem for countable neighborhood sequences**: in any σ-compact locally
compact Hausdorff topological group `G`, for every sequence `U : ℕ → Set G` of identity
neighborhoods there exists a compact normal subgroup `N` contained in `⋂ n, U n` such that `G ⧸ N`
is first-countable, metrizable, second-countable, locally compact, σ-compact, and Hausdorff. -/
theorem exists_compact_normal_subgroup_subset_iInter_metrizable_quotient
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    (U : ℕ → Set G) (hU : ∀ n, U n ∈ 𝓝 (1 : G)) :
    ∃ N : Subgroup G, CompactSpace N ∧ N.Normal ∧ (N : Set G) ⊆ (⋂ n, U n) ∧
      FirstCountableTopology (G ⧸ N) ∧ MetrizableSpace (G ⧸ N) ∧
      SecondCountableTopology (G ⧸ N) ∧ LocallyCompactSpace (G ⧸ N) ∧
      SigmaCompactSpace (G ⧸ N) ∧ T2Space (G ⧸ N) := by
  let C : ℕ → Set G := fun n ↦ ⋃ k ∈ Finset.range (n + 1), compactCovering G k
  have hC_comp : ∀ n, IsCompact (C n) := fun n ↦
    (Finset.range (n + 1)).isCompact_biUnion fun k _ ↦ isCompact_compactCovering G k
  have hC_mono : Monotone C := fun m n hmn x hx ↦ by
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.add_le_add_right hmn 1)), hxk⟩
  have hC_univ : ∀ g : G, ∃ m, g ∈ C m := fun g ↦ by
    obtain ⟨m, hm⟩ := mem_iUnion.mp (iUnion_compactCovering G ▸ mem_univ g)
    exact ⟨m, mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), hm⟩⟩
  let P := { W : Set G // IsCompact W ∧ W ∈ 𝓝 (1 : G) ∧ W⁻¹ = W }
  have h0 := exists_compact_symm_nhds_one_conj isCompact_empty (hU 0) (hU 0)
  let p0 : P := ⟨h0.choose, h0.choose_spec.1, h0.choose_spec.2.1, h0.choose_spec.2.2.1⟩
  let stepFn : ℕ → P → P := fun n prev ↦
    let hs := exists_compact_symm_nhds_one_conj (hC_comp n) prev.2.2.1 (hU (n + 1))
    ⟨hs.choose, hs.choose_spec.1, hs.choose_spec.2.1, hs.choose_spec.2.2.1⟩
  let build : ℕ → P := Nat.rec p0 stepFn
  let V : ℕ → Set G := fun n ↦ (build n).1
  have hV_comp : ∀ n, IsCompact (V n) := fun n ↦ (build n).2.1
  have hV_nhds : ∀ n, V n ∈ 𝓝 (1 : G) := fun n ↦ (build n).2.2.1
  have hV_symm : ∀ n, (V n)⁻¹ = V n := fun n ↦ (build n).2.2.2
  have hV_succ_inter : ∀ n, V (n + 1) ⊆ V n ∩ U (n + 1) := fun n ↦
    (exists_compact_symm_nhds_one_conj (hC_comp n) (build n).2.2.1
      (hU (n + 1))).choose_spec.2.2.2.1
  have hV_succ_mul : ∀ n, V (n + 1) * V (n + 1) ⊆ V n := fun n ↦
    (exists_compact_symm_nhds_one_conj (hC_comp n) (build n).2.2.1
      (hU (n + 1))).choose_spec.2.2.2.2.1
  have hV_succ_conj : ∀ n, ∀ c ∈ C n, ∀ x ∈ V (n + 1), c * x * c⁻¹ ∈ V n := fun n ↦
    (exists_compact_symm_nhds_one_conj (hC_comp n) (build n).2.2.1
      (hU (n + 1))).choose_spec.2.2.2.2.2
  have hV_anti : Antitone V :=
    antitone_nat_of_succ_le fun n ↦ (hV_succ_inter n).trans inter_subset_left
  have hV_sub_U : ∀ n, V n ⊆ U n := by
    intro n
    cases n with
    | zero => exact h0.choose_spec.2.2.2.1.trans inter_subset_left
    | succ n => exact (hV_succ_inter n).trans inter_subset_right
  let N : Subgroup G :=
    { carrier := ⋂ n : ℕ, V n
      mul_mem' := fun {a b} ha hb ↦ mem_iInter.mpr fun n ↦
        hV_succ_mul n (mul_mem_mul (mem_iInter.mp ha (n + 1)) (mem_iInter.mp hb (n + 1)))
      one_mem' := mem_iInter.mpr fun n ↦ mem_of_mem_nhds (hV_nhds n)
      inv_mem' := fun {a} ha ↦ mem_iInter.mpr fun n ↦ by
        rw [← hV_symm n]
        exact inv_mem_inv.mpr (mem_iInter.mp ha n) }
  have hN_norm : N.Normal := ⟨fun x hx g ↦ mem_iInter.mpr fun n ↦ by
    obtain ⟨m, hm⟩ := hC_univ g
    let k := max m n
    exact hV_anti (le_max_right m n)
      (hV_succ_conj k g (hC_mono (le_max_left m n) hm) x (mem_iInter.mp hx (k + 1)))⟩
  have _ : N.Normal := hN_norm
  have hN_closed : IsClosed (N : Set G) := isClosed_iInter fun n ↦ (hV_comp n).isClosed
  have _ : IsClosed (N : Set G) := hN_closed
  have hN_comp : CompactSpace N :=
    isCompact_iff_compactSpace.mp ((hV_comp 0).of_isClosed_subset hN_closed (iInter_subset V 0))
  have hN_sub : (N : Set G) ⊆ ⋂ n, U n := iInter_mono hV_sub_U
  have hlc : LocallyCompactSpace (G ⧸ N) := locallyCompactSpace_quotient N
  have hsc : SigmaCompactSpace (G ⧸ N) := sigmaCompactSpace_quotient N
  have ht2 : T2Space (G ⧸ N) := inferInstance
  let π : G → G ⧸ N := QuotientGroup.mk
  have hW_nhds : ∀ n, π '' V n ∈ 𝓝 (1 : G ⧸ N) := fun n ↦ by
    have h1 : π 1 = 1 := rfl
    rw [← h1]
    exact QuotientGroup.isOpenMap_coe.image_mem_nhds (hV_nhds n)
  have hW_inter : (⋂ n, π '' V n) = {(1 : G ⧸ N)} := by
    refine Subset.antisymm (fun q hq ↦ ?_) (singleton_subset_iff.mpr (mem_iInter.mpr fun n ↦
      ⟨1, mem_of_mem_nhds (hV_nhds n), rfl⟩))
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hgN : g ∈ N := mem_iInter.mpr fun n ↦ by
      obtain ⟨v, hv, hvg⟩ := mem_iInter.mp hq (n + 1)
      have hvn : v⁻¹ * g ∈ (N : Set G) := QuotientGroup.eq.mp hvg
      have hvn' : v⁻¹ * g ∈ V (n + 1) := iInter_subset V (n + 1) hvn
      have hprod : v * (v⁻¹ * g) ∈ V n := hV_succ_mul n (mul_mem_mul hv hvn')
      simpa using hprod
    exact mem_singleton_iff.mpr ((QuotientGroup.eq_one_iff g).mpr hgN)
  have hfc : FirstCountableTopology (G ⧸ N) :=
    firstCountableTopology_of_iInter_nhds_one_eq_singleton hW_nhds hW_inter
  have hmet : MetrizableSpace (G ⧸ N) := metrizableSpace_of_firstCountableTopology
  have hsec : SecondCountableTopology (G ⧸ N) := inferInstance
  exact ⟨N, hN_comp, hN_norm, hN_sub, hfc, hmet, hsec, hlc, hsc, ht2⟩

/-- **Single-neighborhood Kakutani–Kodaira theorem**: in any σ-compact locally compact Hausdorff
topological group `G`, every identity neighborhood `U ∈ 𝓝 1` contains a compact normal subgroup
`N` such that `G ⧸ N` is first-countable, metrizable, second-countable, locally compact,
σ-compact, and Hausdorff. -/
theorem exists_compact_normal_subgroup_subset_metrizable_quotient
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ N : Subgroup G, CompactSpace N ∧ N.Normal ∧ (N : Set G) ⊆ U ∧
      FirstCountableTopology (G ⧸ N) ∧ MetrizableSpace (G ⧸ N) ∧
      SecondCountableTopology (G ⧸ N) ∧ LocallyCompactSpace (G ⧸ N) ∧
      SigmaCompactSpace (G ⧸ N) ∧ T2Space (G ⧸ N) := by
  obtain ⟨N, hNc, hNn, hNsub, hfc, hmet, hsec, hlc, hsc, ht2⟩ :=
    exists_compact_normal_subgroup_subset_iInter_metrizable_quotient (fun _ ↦ U) (fun _ ↦ hU)
  exact ⟨N, hNc, hNn, fun x hx ↦ mem_iInter.mp (hNsub hx) 0, hfc, hmet, hsec, hlc, hsc, ht2⟩

end KakutaniKodaira

/-! ### Descending Compact-Open Bases and Compact-By-Discrete Groups -/

section CompactByDiscrete

/-- Every nondiscrete first-countable locally compact Hausdorff totally disconnected topological
group `G` admits a strictly decreasing sequence `C : ℕ → OpenSubgroup G` of compact open subgroups
forming a neighborhood basis of `𝓝 1`. -/
theorem exists_strictAnti_compact_openSubgroup_basis {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [FirstCountableTopology G] (hnd : ¬ DiscreteTopology G) :
    ∃ C : ℕ → OpenSubgroup G, (∀ n, CompactSpace (C n)) ∧ StrictAnti C ∧
      (𝓝 (1 : G)).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ (C n : Set G)) := by
  classical
  obtain ⟨B, hB_basis, -⟩ := (𝓝 (1 : G)).exists_antitone_basis
  have hstep : ∀ (n : ℕ) (L : OpenSubgroup G), CompactSpace L →
      ∃ L' : OpenSubgroup G, CompactSpace L' ∧ L' < L ∧ (L' : Set G) ⊆ B (n + 1) := by
    intro n L _
    have hne_one : (L : Set G) ≠ {(1 : G)} := fun heq ↦
      hnd (discreteTopology_of_isOpen_singleton_one (heq ▸ L.isOpen))
    have hg_ex : ∃ g ∈ (L : Set G), g ≠ 1 := by
      by_contra! hall
      exact hne_one (Subset.antisymm hall (singleton_subset_iff.mpr L.one_mem))
    obtain ⟨g, hgL, hg1⟩ := hg_ex
    have hg_ne : (1 : G) ≠ g := fun h ↦ hg1 h.symm
    have htarget : (L : Set G) ∩ B (n + 1) ∩ {g}ᶜ ∈ 𝓝 (1 : G) :=
      Filter.inter_mem (Filter.inter_mem L.mem_nhds_one (hB_basis.mem_of_mem trivial))
        (isClosed_singleton.isOpen_compl.mem_nhds hg_ne)
    obtain ⟨L', hL'_comp, hL'_sub⟩ :=
      exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace htarget
    have hle : L' ≤ L := fun x hx ↦ (hL'_sub hx).1.1
    have hlt : L' < L := lt_of_le_not_ge hle fun hge ↦ (hL'_sub (hge hgL)).2 rfl
    exact ⟨L', hL'_comp, hlt, fun x hx ↦ (hL'_sub hx).1.2⟩
  let P := { L : OpenSubgroup G // CompactSpace L }
  have h0 := exists_compact_openSubgroup_subset_of_totallyDisconnectedSpace
    (hB_basis.mem_of_mem (i := 0) trivial)
  let p0 : P := ⟨h0.choose, h0.choose_spec.1⟩
  let stepFn : ℕ → P → P := fun n prev ↦
    let hs := hstep n prev.1 prev.2
    ⟨hs.choose, hs.choose_spec.1⟩
  let build : ℕ → P := Nat.rec p0 stepFn
  let C : ℕ → OpenSubgroup G := fun n ↦ (build n).1
  have hC_lt : ∀ n, C (n + 1) < C n := fun n ↦ (hstep n (build n).1 (build n).2).choose_spec.2.1
  have hC_sub : ∀ n, (C n : Set G) ⊆ B n := by
    intro n
    cases n with
    | zero => exact h0.choose_spec.2
    | succ n => exact (hstep n (build n).1 (build n).2).choose_spec.2.2
  refine ⟨C, fun n ↦ (build n).2, strictAnti_nat_of_succ_lt hC_lt, ?_⟩
  refine ⟨fun S ↦ ⟨fun hS ↦ ?_, fun ⟨n, _, hnS⟩ ↦ mem_of_superset (C n).mem_nhds_one hnS⟩⟩
  obtain ⟨n, -, hnS⟩ := hB_basis.mem_iff.mp hS
  exact ⟨n, trivial, (hC_sub n).trans hnS⟩

/-- A group `G` equipped with a topology is **compact-by-discrete** if it admits an open subgroup
`N` that is compact in the subspace topology and normal in `G`. -/
@[to_additive TopologicalAddGroup.IsCompactByDiscrete
  /-- An additive group `G` equipped with a topology is **compact-by-discrete** if it admits an
  open additive subgroup `N` that is compact in the subspace topology and normal in `G`. -/]
def IsCompactByDiscrete (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∃ N : OpenSubgroup G, CompactSpace N ∧ N.toSubgroup.Normal

/-- Definitional unfolding of `TopologicalGroup.IsCompactByDiscrete`. -/
@[to_additive TopologicalAddGroup.isCompactByDiscrete_def]
lemma isCompactByDiscrete_def (G : Type*) [Group G] [TopologicalSpace G] :
    IsCompactByDiscrete G ↔ ∃ N : OpenSubgroup G, CompactSpace N ∧ N.toSubgroup.Normal :=
  Iff.rfl

@[to_additive (attr := simp, grind =) TopologicalAddGroup.isCompactByDiscrete_iff]
theorem isCompactByDiscrete_iff {G : Type*} [Group G] [TopologicalSpace G] :
    IsCompactByDiscrete G ↔ ∃ N : OpenSubgroup G, CompactSpace N ∧ N.toSubgroup.Normal :=
  Iff.rfl

/-- A topological group `G` is compact-by-discrete if and only if it admits a compact normal
subgroup `N` such that `G ⧸ N` carries the discrete topology. -/
@[to_additive TopologicalAddGroup.isCompactByDiscrete_iff_exists_discreteTopology_quotient
  /-- A topological additive group `G` is compact-by-discrete if and only if it admits a compact
  normal additive subgroup `N` such that `G ⧸ N` carries the discrete topology. -/]
theorem isCompactByDiscrete_iff_exists_discreteTopology_quotient {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] :
    IsCompactByDiscrete G ↔
      ∃ N : Subgroup G, CompactSpace N ∧ N.Normal ∧ DiscreteTopology (G ⧸ N) := by
  refine ⟨fun ⟨N, hNc, hNn⟩ ↦ ⟨N.toSubgroup, hNc, hNn,
      (discreteTopology_quotient_iff_isOpen N.toSubgroup).mpr N.isOpen⟩,
    fun ⟨N, hNc, hNn, hdisc⟩ ↦ ?_⟩
  exact ⟨⟨N, (discreteTopology_quotient_iff_isOpen N).mp hdisc⟩, hNc, hNn⟩

/-- Every compact group equipped with a topology is compact-by-discrete. -/
@[to_additive /-- Every compact additive group equipped with a topology is compact-by-discrete. -/]
theorem IsCompactByDiscrete.of_compactSpace (G : Type*) [Group G] [TopologicalSpace G]
    [CompactSpace G] : IsCompactByDiscrete G :=
  ⟨⊤, isCompact_iff_compactSpace.mp isCompact_univ, Subgroup.normal_top⟩

/-- Every discrete group is compact-by-discrete. -/
@[to_additive /-- Every discrete additive group is compact-by-discrete. -/]
theorem IsCompactByDiscrete.of_discreteTopology (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : IsCompactByDiscrete G := by
  let N : OpenSubgroup G := ⟨⊥, isOpen_discrete _⟩
  have _ : Subsingleton N := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
  exact ⟨N, Finite.compactSpace, Subgroup.normal_bot⟩

/-- Transporting `IsCompactByDiscrete` along a continuous multiplicative equivalence
`e : H ≃ₜ* G`. -/
@[to_additive /-- Transporting `TopologicalAddGroup.IsCompactByDiscrete` along a continuous
additive equivalence `e : H ≃ₜ+ G`. -/]
theorem IsCompactByDiscrete.of_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (hG : IsCompactByDiscrete G) (e : H ≃ₜ* G) :
    IsCompactByDiscrete H := by
  obtain ⟨N, hNc, hNn⟩ := hG
  let M : OpenSubgroup H := N.comap e.toMonoidHom e.continuous
  let φ : N → M := fun x ↦ ⟨e.symm x.1, by change e (e.symm x.1) ∈ N; simp [x.2]⟩
  have hφ_cont : Continuous φ :=
    Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _
  have hφ_surj : Surjective φ := fun y ↦
    ⟨⟨e y.1, y.2⟩, Subtype.ext (e.symm_apply_apply y.1)⟩
  exact ⟨M, hφ_surj.compactSpace hφ_cont, hNn.comap e.toMonoidHom⟩

/-- Invariance of `IsCompactByDiscrete` under continuous multiplicative equivalences. -/
@[to_additive TopologicalAddGroup.isCompactByDiscrete_congr
  /-- Invariance of `TopologicalAddGroup.IsCompactByDiscrete` under continuous additive
  equivalences. -/]
theorem isCompactByDiscrete_congr {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (e : H ≃ₜ* G) :
    IsCompactByDiscrete H ↔ IsCompactByDiscrete G :=
  ⟨fun h ↦ h.of_continuousMulEquiv e.symm, fun h ↦ h.of_continuousMulEquiv e⟩

/-- Negative witness: the connected locally compact Lie group `Multiplicative ℝ` is not
compact-by-discrete. -/
theorem not_isCompactByDiscrete_multiplicative_real :
    ¬ IsCompactByDiscrete (Multiplicative ℝ) := by
  rintro ⟨N, hNc, -⟩
  have hhomeo : ℝ ≃ₜ Multiplicative ℝ :=
    { toFun := Multiplicative.ofAdd
      invFun := Multiplicative.toAdd
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_id
      continuous_invFun := continuous_id }
  have _ : PreconnectedSpace (Multiplicative ℝ) :=
    ⟨hhomeo.surjective.range_eq ▸ isPreconnected_range hhomeo.continuous⟩
  rcases isClopen_iff.mp ⟨N.isClosed, N.isOpen⟩ with hemp | huniv
  · exact notMem_empty (1 : Multiplicative ℝ) (hemp ▸ N.one_mem)
  · have _ : CompactSpace (Multiplicative ℝ) :=
      isCompact_univ_iff.mp (huniv ▸ isCompact_iff_compactSpace.mpr hNc)
    have _ : CompactSpace ℝ := hhomeo.symm.compactSpace
    obtain ⟨B, hB⟩ := (isCompact_univ (X := ℝ)).bddAbove
    exact not_lt_of_ge (hB (mem_univ (B + 1))) (lt_add_one B)

end CompactByDiscrete

/-! ### The $p$-adic Affine Dilation Group $\mathbb{Q}_p \rtimes \mathbb{Z}$ -/

/-- The **$p$-adic affine dilation group** $\mathbb{Q}_p \rtimes \mathbb{Z}$ for a prime $p$,
with underlying carrier $\mathbb{Q}_p \times \mathbb{Z}$, product topology, and semidirect group
law $(x_1, m_1) \cdot (x_2, m_2) = (x_1 + p^{m_1} x_2, m_1 + m_2)$. -/
@[ext]
structure PadicDilationGroup (p : ℕ) [Fact (Nat.Prime p)] where
  /-- The $p$-adic translation coordinate in $\mathbb{Q}_p$. -/
  fst : ℚ_[p]
  /-- The integer dilation exponent in $\mathbb{Z}$. -/
  snd : ℤ

namespace PadicDilationGroup

/-- Coordinate equivalence between `PadicDilationGroup p` and `ℚ_[p] × ℤ`. -/
def equivProd (p : ℕ) [Fact (Nat.Prime p)] : PadicDilationGroup p ≃ ℚ_[p] × ℤ where
  toFun x := (x.fst, x.snd)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section GroupStructure

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Definitional forward evaluation of `PadicDilationGroup.equivProd`. -/
lemma equivProd_def (x : PadicDilationGroup p) : equivProd p x = (x.fst, x.snd) := rfl

@[simp, grind =]
theorem equivProd_apply (x : PadicDilationGroup p) : equivProd p x = (x.fst, x.snd) := rfl

@[simp, grind =]
theorem equivProd_symm_apply (q : ℚ_[p] × ℤ) : (equivProd p).symm q = ⟨q.1, q.2⟩ := rfl

/-- Semidirect product group structure on `PadicDilationGroup p`. -/
instance instGroup : Group (PadicDilationGroup p) where
  one := ⟨0, 0⟩
  mul a b := ⟨a.fst + (p : ℚ_[p]) ^ a.snd * b.fst, a.snd + b.snd⟩
  inv a := ⟨-((p : ℚ_[p]) ^ (-a.snd) * a.fst), -a.snd⟩
  one_mul a := by
    ext
    · change (0 : ℚ_[p]) + (p : ℚ_[p]) ^ (0 : ℤ) * a.fst = a.fst; simp
    · exact zero_add a.snd
  mul_one a := by
    ext
    · change a.fst + (p : ℚ_[p]) ^ a.snd * 0 = a.fst; simp
    · exact add_zero a.snd
  mul_assoc a b c := by
    have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)
    ext
    · change (a.fst + (p : ℚ_[p]) ^ a.snd * b.fst) + (p : ℚ_[p]) ^ (a.snd + b.snd) * c.fst =
        a.fst + (p : ℚ_[p]) ^ a.snd * (b.fst + (p : ℚ_[p]) ^ b.snd * c.fst)
      rw [zpow_add₀ hp]; ring
    · exact add_assoc a.snd b.snd c.snd
  inv_mul_cancel a := by
    ext
    · change -((p : ℚ_[p]) ^ (-a.snd) * a.fst) + (p : ℚ_[p]) ^ (-a.snd) * a.fst = 0
      exact neg_add_cancel _
    · exact neg_add_cancel a.snd

@[simp, grind =]
theorem fst_one : (1 : PadicDilationGroup p).fst = 0 := rfl

@[simp, grind =]
theorem snd_one : (1 : PadicDilationGroup p).snd = 0 := rfl

@[simp, grind =]
theorem fst_mul (a b : PadicDilationGroup p) :
    (a * b).fst = a.fst + (p : ℚ_[p]) ^ a.snd * b.fst := rfl

@[simp, grind =]
theorem snd_mul (a b : PadicDilationGroup p) : (a * b).snd = a.snd + b.snd := rfl

@[simp, grind =]
theorem fst_inv (a : PadicDilationGroup p) :
    a⁻¹.fst = -((p : ℚ_[p]) ^ (-a.snd) * a.fst) := rfl

@[simp, grind =]
theorem snd_inv (a : PadicDilationGroup p) : a⁻¹.snd = -a.snd := rfl

/-- Product topology on `PadicDilationGroup p` induced along `x ↦ (x.fst, x.snd)`. -/
instance instTopologicalSpace : TopologicalSpace (PadicDilationGroup p) :=
  TopologicalSpace.induced (equivProd p) inferInstance

end GroupStructure

/-- Homeomorphism between `PadicDilationGroup p` and `ℚ_[p] × ℤ`. -/
def homeomorphProd (p : ℕ) [Fact (Nat.Prime p)] : PadicDilationGroup p ≃ₜ ℚ_[p] × ℤ where
  toEquiv := equivProd p
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

section TopologicalPermanence

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- Definitional forward evaluation of `PadicDilationGroup.homeomorphProd`. -/
lemma homeomorphProd_def (x : PadicDilationGroup p) : homeomorphProd p x = (x.fst, x.snd) := rfl

@[simp, grind =]
theorem homeomorphProd_apply (x : PadicDilationGroup p) :
    homeomorphProd p x = (x.fst, x.snd) := rfl

@[simp, grind =]
theorem homeomorphProd_symm_apply (q : ℚ_[p] × ℤ) :
    (homeomorphProd p).symm q = ⟨q.1, q.2⟩ := rfl

/-- Continuity of the first coordinate projection `fst : PadicDilationGroup p → ℚ_[p]`. -/
theorem continuous_fst : Continuous (fst : PadicDilationGroup p → ℚ_[p]) :=
  _root_.continuous_fst.comp (homeomorphProd p).continuous

/-- Continuity of the second coordinate projection `snd : PadicDilationGroup p → ℤ`. -/
theorem continuous_snd : Continuous (snd : PadicDilationGroup p → ℤ) :=
  _root_.continuous_snd.comp (homeomorphProd p).continuous

/-- Topological group structure on `PadicDilationGroup p`. -/
instance instIsTopologicalGroup : IsTopologicalGroup (PadicDilationGroup p) where
  continuous_mul := by
    refine continuous_induced_rng.mpr (Continuous.prodMk ?_ ?_)
    · have hp_pow : Continuous (fun q : PadicDilationGroup p × PadicDilationGroup p ↦
          (p : ℚ_[p]) ^ q.1.snd) :=
        continuous_of_discreteTopology.comp (continuous_snd.comp _root_.continuous_fst)
      exact (continuous_fst.comp _root_.continuous_fst).add
        (hp_pow.mul (continuous_fst.comp _root_.continuous_snd))
    · exact (continuous_snd.comp _root_.continuous_fst).add
        (continuous_snd.comp _root_.continuous_snd)
  continuous_inv := by
    refine continuous_induced_rng.mpr (Continuous.prodMk ?_ ?_)
    · have hp_pow : Continuous (fun a : PadicDilationGroup p ↦ (p : ℚ_[p]) ^ (-a.snd)) :=
        continuous_of_discreteTopology.comp continuous_snd.neg
      exact (hp_pow.mul continuous_fst).neg
    · exact continuous_snd.neg

/-- `PadicDilationGroup p` is Hausdorff. -/
instance instT2Space : T2Space (PadicDilationGroup p) :=
  (homeomorphProd p).symm.t2Space

/-- `PadicDilationGroup p` is locally compact. -/
instance instLocallyCompactSpace : LocallyCompactSpace (PadicDilationGroup p) :=
  (homeomorphProd p).isClosedEmbedding.locallyCompactSpace

/-- `PadicDilationGroup p` is totally disconnected. -/
instance instTotallyDisconnectedSpace : TotallyDisconnectedSpace (PadicDilationGroup p) :=
  ⟨fun _ _ hs x hx y hy ↦ (homeomorphProd p).injective <|
    TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (subset_univ _)
      (hs.image (homeomorphProd p) (homeomorphProd p).continuous.continuousOn)
      ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩⟩

/-- `PadicDilationGroup p` is first-countable. -/
instance instFirstCountableTopology : FirstCountableTopology (PadicDilationGroup p) :=
  (homeomorphProd p).isEmbedding.firstCountableTopology

/-- `PadicDilationGroup p` is σ-compact. -/
instance instSigmaCompactSpace : SigmaCompactSpace (PadicDilationGroup p) := by
  rw [← isSigmaCompact_univ_iff, ← (homeomorphProd p).symm.surjective.range_eq, ← image_univ]
  exact isSigmaCompact_univ.image (homeomorphProd p).symm.continuous

end TopologicalPermanence

end PadicDilationGroup

section PadicDilationWitnesses

/-- The $p$-adic affine dilation group `PadicDilationGroup p` is not compact. -/
theorem not_compactSpace_padicDilationGroup (p : ℕ) [Fact (Nat.Prime p)] :
    ¬ CompactSpace (PadicDilationGroup p) := by
  intro _
  have hsurj : Surjective (PadicDilationGroup.snd : PadicDilationGroup p → ℤ) :=
    fun m ↦ ⟨⟨0, m⟩, rfl⟩
  have _ : CompactSpace ℤ := hsurj.compactSpace PadicDilationGroup.continuous_snd
  exact Infinite.not_finite (finite_of_compact_of_discrete (X := ℤ))

/-- The $p$-adic affine dilation group `PadicDilationGroup p` is not discrete. -/
theorem not_discreteTopology_padicDilationGroup (p : ℕ) [Fact (Nat.Prime p)] :
    ¬ DiscreteTopology (PadicDilationGroup p) := by
  intro _
  let ι : ℚ_[p] → PadicDilationGroup p := fun x ↦ ⟨x, 0⟩
  have hι_cont : Continuous ι := continuous_induced_rng.mpr (continuous_id.prodMk continuous_const)
  have hopen0 : IsOpen ({(0 : ℚ_[p])} : Set ℚ_[p]) := by
    have hpre : ι ⁻¹' {(1 : PadicDilationGroup p)} = {(0 : ℚ_[p])} := by
      ext x; simp [ι, PadicDilationGroup.ext_iff]
    exact hpre ▸ (isOpen_discrete _).preimage hι_cont
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen0 0 rfl
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hr_pos
  have hmem : (p : ℚ_[p]) ^ k ∈ Metric.ball (0 : ℚ_[p]) r := by
    simpa only [Metric.mem_ball, dist_zero_right, Padic.norm_p_pow] using hk
  exact pow_ne_zero k (Nat.cast_ne_zero.mpr (Nat.Prime.ne_zero Fact.out)) (hr_sub hmem)

/-- **Totally disconnected counterexample to compact-by-discrete structure**: for every prime `p`,
the σ-compact, first-countable, locally compact, Hausdorff, totally disconnected topological group
`PadicDilationGroup p` is not compact-by-discrete. -/
theorem not_isCompactByDiscrete_padicDilationGroup (p : ℕ) [Fact (Nat.Prime p)] :
    ¬ IsCompactByDiscrete (PadicDilationGroup p) := by
  rintro ⟨N, hN_comp, hN_norm⟩
  let ι : ℚ_[p] → PadicDilationGroup p := fun x ↦ ⟨x, 0⟩
  have hι_cont : Continuous ι := continuous_induced_rng.mpr (continuous_id.prodMk continuous_const)
  have hnhds0 : ι ⁻¹' (N : Set (PadicDilationGroup p)) ∈ 𝓝 (0 : ℚ_[p]) :=
    hι_cont.continuousAt.preimage_mem_nhds (N.isOpen.mem_nhds N.one_mem)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hnhds0
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hr_pos
  let x₀ : PadicDilationGroup p := ⟨(p : ℚ_[p]) ^ k, 0⟩
  have hx₀_mem : x₀ ∈ N :=
    hr_ball (by simpa only [Metric.mem_ball, dist_zero_right, Padic.norm_p_pow] using hk)
  have hconj_mem : ∀ m : ℕ,
      (⟨(p : ℚ_[p]) ^ (-(m : ℤ)) * (p : ℚ_[p]) ^ k, 0⟩ : PadicDilationGroup p) ∈ N := fun m ↦ by
    let gm : PadicDilationGroup p := ⟨0, -(m : ℤ)⟩
    have heq : gm * x₀ * gm⁻¹ = ⟨(p : ℚ_[p]) ^ (-(m : ℤ)) * (p : ℚ_[p]) ^ k, 0⟩ := by
      ext <;> simp [gm, x₀]
    exact heq ▸ hN_norm.conj_mem x₀ hx₀_mem gm
  have hnorm_cont : Continuous (fun y : N ↦ ‖y.1.fst‖) :=
    (PadicDilationGroup.continuous_fst.comp continuous_subtype_val).norm
  have _ : CompactSpace N := hN_comp
  obtain ⟨B, hB⟩ := (isCompact_range hnorm_cont).bddAbove
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Nat.Prime.one_lt Fact.out)
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans hp_gt
  have hk_pos : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) := zpow_pos hp_pos _
  have htend : Tendsto (fun m : ℕ ↦ (p : ℝ) ^ m * (p : ℝ) ^ (-(k : ℤ))) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hp_gt).atTop_mul_const hk_pos
  obtain ⟨m, hm_gt⟩ := (htend.eventually_gt_atTop B).exists
  let ym : N := ⟨⟨(p : ℚ_[p]) ^ (-(m : ℤ)) * (p : ℚ_[p]) ^ k, 0⟩, hconj_mem m⟩
  have hle_B : ‖ym.1.fst‖ ≤ B := hB ⟨ym, rfl⟩
  have hnorm_ym : ‖ym.1.fst‖ = (p : ℝ) ^ m * (p : ℝ) ^ (-(k : ℤ)) := by
    change ‖(p : ℚ_[p]) ^ (-(m : ℤ)) * (p : ℚ_[p]) ^ k‖ = _
    rw [norm_mul, Padic.norm_p_zpow, neg_neg, zpow_natCast, Padic.norm_p_pow]
  linarith

/-- Concrete prime-$2$ specialization: `PadicDilationGroup 2` is not compact-by-discrete. -/
theorem not_isCompactByDiscrete_padicDilationGroup_two :
    ¬ IsCompactByDiscrete (PadicDilationGroup 2) :=
  not_isCompactByDiscrete_padicDilationGroup 2

end PadicDilationWitnesses

end TopologicalGroup
