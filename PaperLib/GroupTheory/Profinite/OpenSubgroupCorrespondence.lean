/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
public import PaperLib.GroupTheory.Profinite.AbelianFormation
public import PaperLib.GroupTheory.Profinite.RelativeCompletion

/-!
# Open-Subgroup Correspondence and Residual $\mathcal{C}$-Finiteness

This module establishes the abelian Ribes–Zalesskii open-subgroup correspondence for relative
profinite completions and full pro-$\mathcal{C}$ completions, inducing and topological embedding
theorems for `AddSubgroup.iotaHom` and `AddCommGroup.iotaProCHom`, index-preserving subquotient
isomorphisms, and residual $\mathcal{C}$-finiteness criteria together with positive and negative
benchmarks on `ℤ` and `ℚ`, all proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Open-subgroup correspondence (`AddSubgroup.openSubgroupOrderIso`)**:
   Establishes the inclusion-preserving bijection $H \mapsto \overline{\iota_{\mathcal{N}}(H)}$
   between open subgroups of `(G, profiniteTopology 𝒩)` and
   `OpenAddSubgroup (ProfiniteCompletion 𝒩)` with inverse $V \mapsto \iota_{\mathcal{N}}^{-1}(V)$,
   topological inducing and embedding theorems (`isInducing_iotaHom`, `isEmbedding_iotaHom`),
   subquotient additive equivalences (`quotientOpenSubgroupEquiv`, `quotientTopOpenSubgroupEquiv`),
   and preservation of relative and absolute indices (`relIndex_openSubgroupOrderIso`,
   `index_openSubgroupOrderIso`).
2. **Full pro-$\mathcal{C}$ completion and residual $\mathcal{C}$-finiteness (`AddCommGroup`)**:
   `AddCommGroup.ProCCompletion`, `AddCommGroup.iotaProCHom`, `AddCommGroup.IsResiduallyProC`,
   residual $\mathcal{C}$-finiteness of `ProCCompletion ℭ G` (`isResiduallyProC_proCCompletion`),
   cofinal and full topological embeddings (`isEmbedding_iotaHom_of_isCofinalIn`,
   `isEmbedding_iotaProCHom`), and full pro-$\mathcal{C}$ open-subgroup order isomorphisms
   (`proCOpenSubgroupOrderIso`, `proCSubgroupsOrderIso`, `proCQuotientOpenSubgroupEquiv`).
3. **Positive and negative residual finiteness benchmarks (`ℤ` vs `ℚ`)**:
   Proves that `ℤ` is residually finite (`isResiduallyProC_allFiniteClass_int`), whereas every
   finite-index subgroup of the divisible group `ℚ` equals `⊤` (`proCSubgroups_allFiniteClass_rat`),
   so `ℚ` is not residually finite (`not_isResiduallyProC_allFiniteClass_rat`).

## Main definitions

* `AddSubgroup.openSubgroupOrderIso`: inclusion-preserving bijection between open subgroups of
  `(G, profiniteTopology 𝒩)` and `OpenAddSubgroup (ProfiniteCompletion 𝒩)`.
* `AddSubgroup.quotientOpenSubgroupEquiv`, `AddSubgroup.quotientTopOpenSubgroupEquiv`: canonical
  subquotient and global quotient additive equivalences across `openSubgroupOrderIso`.
* `AddCommGroup.ProCCompletion`, `AddCommGroup.instCompactSpaceProCCompletion`,
  `AddCommGroup.iotaProCHom`: full pro-`ℭ` completion of an abelian group and its canonical map.
* `AddCommGroup.IsResiduallyProC`: residual `ℭ`-finiteness predicate
  `(⨅ N ∈ proCSubgroups ℭ G, N) = ⊥`.
* `AddCommGroup.proCOpenSubgroupOrderIso`, `AddCommGroup.proCSubgroupsOrderIso`,
  `AddCommGroup.proCQuotientOpenSubgroupEquiv`: full pro-`ℭ` open-subgroup order isomorphisms and
  subquotient equivalences.

## Main results

* `AddSubgroup.comap_iotaHom_ker_projHom`, `AddSubgroup.closure_inter_range_iotaHom`,
  `AddSubgroup.closure_openAddSubgroup_inter_range_iotaHom`,
  `AddSubgroup.closure_image_iotaHom_eq_ker_projHom`: dense-trace closure identities.
* `AddSubgroup.isOpen_topologicalClosure_map_iotaHom`,
  `AddSubgroup.comap_topologicalClosure_map_iotaHom`,
  `AddSubgroup.coe_openSubgroupOrderIso_inter_range`: openness and pullback recovery for
  closures of open subgroups.
* `AddSubgroup.isInducing_iotaHom`, `AddSubgroup.isEmbedding_iotaHom`: topological inducing and
  embedding theorems for `AddSubgroup.iotaHom`.
* `AddSubgroup.relIndex_openSubgroupOrderIso`, `AddSubgroup.index_openSubgroupOrderIso`:
  preservation of relative and absolute subgroup indices across `openSubgroupOrderIso`.
* `AddCommGroup.isResiduallyProC_iff_injective_iotaProCHom`,
  `AddCommGroup.isResiduallyProC_proCCompletion`,
  `AddCommGroup.isEmbedding_iotaHom_of_isCofinalIn`, `AddCommGroup.isEmbedding_iotaProCHom`:
  injectivity and topological embedding criteria for residual `ℭ`-finiteness.
* `AddCommGroup.isResiduallyProC_allFiniteClass_int`,
  `AddCommGroup.proCSubgroups_allFiniteClass_rat`,
  `AddCommGroup.not_isResiduallyProC_allFiniteClass_rat`: residual finiteness of `ℤ` and failure
  for the divisible group `ℚ`.

## References

* N. Bourbaki, *Elements of Mathematics: General Topology, Part 1*, Hermann, Paris;
  Addison-Wesley, 1966, Chapter III, §7.
* L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Springer-Verlag, Berlin, 2010, §§3.1–3.2,
  `doi:10.1007/978-3-642-01642-4`, `ISBN 978-3-642-01641-7`.

## Tags

profinite group, open subgroup, pro-C completion, residual finiteness
-/

public section

universe u

/-! ### 1. Open-Subgroup Correspondence for Relative Completions -/

namespace AddSubgroup

section OpenSubgroupCorrespondence

variable {G : Type u} [AddCommGroup G]

/-- Preimage of `(projHom hN).ker` along `iotaHom 𝒩` recovers `N`. -/
@[simp]
theorem comap_iotaHom_ker_projHom {𝒩 : Set (AddSubgroup G)} {N : AddSubgroup G} (hN : N ∈ 𝒩) :
    (projHom hN).ker.comap (iotaHom 𝒩) = N := by
  ext x; simp [AddSubgroup.mem_comap, AddMonoidHom.mem_ker, QuotientAddGroup.eq_zero_iff]

/-- For any open set `V` in `ProfiniteCompletion 𝒩` (`IsFilteredFiniteIndex 𝒩`), intersecting `V`
with `Set.range (iotaHom 𝒩)` preserves its closure. -/
theorem closure_inter_range_iotaHom {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) {V : Set (ProfiniteCompletion 𝒩)} (hV : IsOpen V) :
    _root_.closure (V ∩ Set.range (iotaHom 𝒩)) = _root_.closure V := by
  refine Set.Subset.antisymm (_root_.closure_mono Set.inter_subset_left)
    (_root_.closure_minimal (fun v hv ↦ mem_closure_iff.mpr fun U hU hvU ↦ ?_) isClosed_closure)
  obtain ⟨w, ⟨hwU, hwV⟩, hwR⟩ :=
    (denseRange_iotaHom h𝒩).inter_open_nonempty (U ∩ V) (hU.inter hV) ⟨v, hvU, hv⟩
  exact ⟨w, hwU, hwV, hwR⟩

/-- Every open subgroup `V` of `ProfiniteCompletion 𝒩` is the closure of
`V ∩ Set.range (iotaHom 𝒩)`. -/
theorem closure_openAddSubgroup_inter_range_iotaHom {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) (V : OpenAddSubgroup (ProfiniteCompletion 𝒩)) :
    _root_.closure ((V : Set (ProfiniteCompletion 𝒩)) ∩ Set.range (iotaHom 𝒩)) =
      (V : Set (ProfiniteCompletion 𝒩)) :=
  (closure_inter_range_iotaHom h𝒩 V.isOpen).trans V.isClosed.closure_eq

/-- For `N ∈ 𝒩`, `closure (iotaHom 𝒩 '' N)` equals `(projHom hN).ker`. -/
theorem closure_image_iotaHom_eq_ker_projHom {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) {N : AddSubgroup G} (hN : N ∈ 𝒩) :
    _root_.closure (iotaHom 𝒩 '' (N : Set G)) =
      ((projHom hN).ker : Set (ProfiniteCompletion 𝒩)) := by
  have himg : iotaHom 𝒩 '' (N : Set G) =
      ((projHom hN).ker : Set (ProfiniteCompletion 𝒩)) ∩ Set.range (iotaHom 𝒩) := by
    ext u
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range, SetLike.mem_coe]
    refine ⟨fun ⟨x, hx, hxu⟩ ↦ ⟨?_, x, hxu⟩, fun ⟨hu, x, hxu⟩ ↦ ⟨x, ?_, hxu⟩⟩
    · rw [← hxu, ← AddSubgroup.mem_comap, comap_iotaHom_ker_projHom hN]
      exact hx
    · rw [← comap_iotaHom_ker_projHom hN, AddSubgroup.mem_comap, hxu]
      exact hu
  rw [himg, closure_inter_range_iotaHom h𝒩 (isOpen_ker_projHom hN),
    (isClosed_ker_projHom hN).closure_eq]

private theorem topologicalClosure_map_iotaHom_eq_comap_projHom {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) {N H : AddSubgroup G} (hN : N ∈ 𝒩) (hle : N ≤ H) :
    (H.map (iotaHom 𝒩)).topologicalClosure =
      (H.map (QuotientAddGroup.mk' N)).comap (projHom hN) ∧
    ((H.map (QuotientAddGroup.mk' N)).comap (projHom hN)).comap (iotaHom 𝒩) = H := by
  let W : OpenAddSubgroup (ProfiniteCompletion 𝒩) :=
    ⟨(H.map (QuotientAddGroup.mk' N)).comap (projHom hN), isOpen_preimage_projHom hN _⟩
  have hcomap : W.toAddSubgroup.comap (iotaHom 𝒩) = H := by
    ext x
    simp only [W, AddSubgroup.mem_comap, projHom_iotaHom, AddSubgroup.mem_map]
    refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rintro ⟨h, hh, hmk⟩
    have hadd := add_mem hh (hle (QuotientAddGroup.eq.mp hmk))
    rwa [add_neg_cancel_left] at hadd
  have himg : ((H.map (iotaHom 𝒩) : AddSubgroup (ProfiniteCompletion 𝒩)) :
      Set (ProfiniteCompletion 𝒩)) =
      (W : Set (ProfiniteCompletion 𝒩)) ∩ Set.range (iotaHom 𝒩) := by
    ext u
    simp only [SetLike.mem_coe, AddSubgroup.mem_map, Set.mem_inter_iff, Set.mem_range]
    constructor
    · rintro ⟨h, hh, rfl⟩
      exact ⟨(hcomap.symm ▸ hh : h ∈ W.toAddSubgroup.comap (iotaHom 𝒩)), h, rfl⟩
    · rintro ⟨huW, x, rfl⟩
      exact ⟨x, hcomap ▸ huW, rfl⟩
  refine ⟨SetLike.ext' ?_, hcomap⟩
  change ((H.map (iotaHom 𝒩)).topologicalClosure : Set (ProfiniteCompletion 𝒩)) =
    (W : Set (ProfiniteCompletion 𝒩))
  rw [AddSubgroup.topologicalClosure_coe, himg, closure_openAddSubgroup_inter_range_iotaHom h𝒩 W]

/-- For any open subgroup `H` of `(G, profiniteTopology 𝒩)`, the closure
`(H.map (iotaHom 𝒩)).topologicalClosure` is an open subgroup of `ProfiniteCompletion 𝒩`. -/
theorem isOpen_topologicalClosure_map_iotaHom {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) {H : AddSubgroup G}
    (hH : @IsOpen G (profiniteTopology 𝒩) (H : Set G)) :
    IsOpen (((H.map (iotaHom 𝒩)).topologicalClosure : AddSubgroup (ProfiniteCompletion 𝒩)) :
      Set (ProfiniteCompletion 𝒩)) := by
  obtain ⟨N, hN, hle⟩ := (isOpen_addSubgroup_profiniteTopology_iff h𝒩).mp hH
  rw [(topologicalClosure_map_iotaHom_eq_comap_projHom h𝒩 hN hle).1]
  exact isOpen_preimage_projHom hN _

/-- Pulling back `(H.map (iotaHom 𝒩)).topologicalClosure` along `iotaHom 𝒩` recovers any open
subgroup `H` of `(G, profiniteTopology 𝒩)`. -/
theorem comap_topologicalClosure_map_iotaHom {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩) {H : AddSubgroup G}
    (hH : @IsOpen G (profiniteTopology 𝒩) (H : Set G)) :
    (H.map (iotaHom 𝒩)).topologicalClosure.comap (iotaHom 𝒩) = H := by
  obtain ⟨N, hN, hle⟩ := (isOpen_addSubgroup_profiniteTopology_iff h𝒩).mp hH
  obtain ⟨heq, hcomap⟩ := topologicalClosure_map_iotaHom_eq_comap_projHom h𝒩 hN hle
  rwa [heq]

/-- Order isomorphism $\Upsilon : H \mapsto \overline{\iota_{\mathcal{N}}(H)}$ between open
subgroups of `(G, profiniteTopology 𝒩)` and `OpenAddSubgroup (ProfiniteCompletion 𝒩)` with inverse
$V \mapsto \iota_{\mathcal{N}}^{-1}(V)$. -/
@[expose] def openSubgroupOrderIso {𝒩 : Set (AddSubgroup G)} (h𝒩 : IsFilteredFiniteIndex 𝒩) :
    { H : AddSubgroup G // @IsOpen G (profiniteTopology 𝒩) (H : Set G) } ≃o
      OpenAddSubgroup (ProfiniteCompletion 𝒩) where
  toFun H :=
    ⟨(H.1.map (iotaHom 𝒩)).topologicalClosure, isOpen_topologicalClosure_map_iotaHom h𝒩 H.2⟩
  invFun V := ⟨V.toAddSubgroup.comap (iotaHom 𝒩),
    @IsOpen.preimage G (ProfiniteCompletion 𝒩) (profiniteTopology 𝒩) _ (iotaHom 𝒩)
      (continuous_iotaHom 𝒩) _ V.isOpen⟩
  left_inv H := Subtype.ext (comap_topologicalClosure_map_iotaHom h𝒩 H.2)
  right_inv V := by
    apply OpenAddSubgroup.toAddSubgroup_injective
    apply SetLike.ext'
    change (((V.toAddSubgroup.comap (iotaHom 𝒩)).map (iotaHom 𝒩)).topologicalClosure :
      Set (ProfiniteCompletion 𝒩)) = (V : Set (ProfiniteCompletion 𝒩))
    rw [AddSubgroup.topologicalClosure_coe]
    have himg : (((V.toAddSubgroup.comap (iotaHom 𝒩)).map (iotaHom 𝒩) :
        AddSubgroup (ProfiniteCompletion 𝒩)) : Set (ProfiniteCompletion 𝒩)) =
        (V : Set (ProfiniteCompletion 𝒩)) ∩ Set.range (iotaHom 𝒩) := by
      ext u
      simp only [SetLike.mem_coe, AddSubgroup.mem_map, AddSubgroup.mem_comap, Set.mem_inter_iff,
        Set.mem_range]
      exact ⟨fun ⟨x, hx, hxu⟩ ↦ ⟨hxu ▸ hx, x, hxu⟩, fun ⟨hu, x, hxu⟩ ↦ ⟨x, hxu ▸ hu, hxu⟩⟩
    rw [himg, closure_openAddSubgroup_inter_range_iotaHom h𝒩 V]
  map_rel_iff' {H₁ H₂} := by
    refine ⟨fun hle ↦ ?_, fun hle ↦ AddSubgroup.topologicalClosure_mono (AddSubgroup.map_mono hle)⟩
    change H₁.1 ≤ H₂.1
    rw [← comap_topologicalClosure_map_iotaHom h𝒩 H₁.2,
      ← comap_topologicalClosure_map_iotaHom h𝒩 H₂.2]
    exact AddSubgroup.comap_mono hle

/-- Underlying `AddSubgroup` of `openSubgroupOrderIso h𝒩 H`. -/
@[simp]
theorem toAddSubgroup_openSubgroupOrderIso {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩)
    (H : { H : AddSubgroup G // @IsOpen G (profiniteTopology 𝒩) (H : Set G) }) :
    (openSubgroupOrderIso h𝒩 H).toAddSubgroup = (H.1.map (iotaHom 𝒩)).topologicalClosure := by
  rfl

/-- Underlying `AddSubgroup` of `(openSubgroupOrderIso h𝒩).symm V`. -/
@[simp]
theorem coe_openSubgroupOrderIso_symm {𝒩 : Set (AddSubgroup G)} (h𝒩 : IsFilteredFiniteIndex 𝒩)
    (V : OpenAddSubgroup (ProfiniteCompletion 𝒩)) :
    ((openSubgroupOrderIso h𝒩).symm V).1 = V.toAddSubgroup.comap (iotaHom 𝒩) := by
  rfl

/-- Intersecting `openSubgroupOrderIso h𝒩 H` with `Set.range (iotaHom 𝒩)` recovers
`iotaHom 𝒩 '' H`. -/
theorem coe_openSubgroupOrderIso_inter_range {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩)
    (H : { H : AddSubgroup G // @IsOpen G (profiniteTopology 𝒩) (H : Set G) }) :
    ((openSubgroupOrderIso h𝒩 H : Set (ProfiniteCompletion 𝒩)) ∩ Set.range (iotaHom 𝒩)) =
      iotaHom 𝒩 '' (H.1 : Set G) := by
  ext u
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_image, SetLike.mem_coe]
  refine ⟨?_, fun ⟨x, hx, hxu⟩ ↦ ⟨?_, x, hxu⟩⟩
  · rintro ⟨hu, x, rfl⟩
    have hxH : x ∈ (openSubgroupOrderIso h𝒩 H).toAddSubgroup.comap (iotaHom 𝒩) := hu
    rw [toAddSubgroup_openSubgroupOrderIso, comap_topologicalClosure_map_iotaHom h𝒩 H.2] at hxH
    exact ⟨x, hxH, rfl⟩
  · rw [← hxu]
    change iotaHom 𝒩 x ∈ (openSubgroupOrderIso h𝒩 H).toAddSubgroup
    rw [toAddSubgroup_openSubgroupOrderIso]
    exact AddSubgroup.le_topologicalClosure _ ⟨x, hx, rfl⟩

/-- `iotaHom 𝒩` induces `profiniteTopology 𝒩` on `G` whenever `IsFilteredFiniteIndex 𝒩`. -/
theorem isInducing_iotaHom {𝒩 : Set (AddSubgroup G)} (h𝒩 : IsFilteredFiniteIndex 𝒩) :
    @Topology.IsInducing G (ProfiniteCompletion 𝒩) (profiniteTopology 𝒩) _ (iotaHom 𝒩) := by
  let _ : TopologicalSpace G := profiniteTopology 𝒩
  refine ⟨TopologicalSpace.ext_iff.mpr fun U ↦ ⟨fun hU ↦ ?_, fun ⟨W, hW, hWU⟩ ↦
    hWU ▸ hW.preimage (continuous_iotaHom 𝒩)⟩⟩
  choose N hN hNU using fun x : U ↦ (isOpen_profiniteTopology_iff h𝒩).mp hU x.1 x.2
  let W : Set (ProfiniteCompletion 𝒩) :=
    ⋃ x : U, (iotaHom 𝒩 x.1 + ·) '' ((projHom (hN x)).ker : Set (ProfiniteCompletion 𝒩))
  have hWopen : IsOpen W := isOpen_iUnion fun x ↦
    (Homeomorph.addLeft (iotaHom 𝒩 x.1)).isOpenMap _ (isOpen_ker_projHom (hN x))
  refine ⟨W, hWopen, Set.ext fun z ↦ ⟨fun hzW ↦ ?_, fun hzU ↦
    Set.mem_iUnion.mpr ⟨⟨z, hzU⟩, 0, zero_mem _, add_zero _⟩⟩⟩
  rcases Set.mem_iUnion.mp hzW with ⟨x, u, hu, hzu⟩
  have hzN : z - x.1 ∈ N x := by
    rw [← comap_iotaHom_ker_projHom (hN x), AddSubgroup.mem_comap, map_sub, ← hzu,
      add_sub_cancel_left]
    exact hu
  exact hNU x ⟨z - x.1, hzN, add_sub_cancel x.1 z⟩

/-- When `IsFilteredFiniteIndex 𝒩` and `iotaHom 𝒩` is injective, `iotaHom 𝒩` is a topological
embedding of `(G, profiniteTopology 𝒩)` into `ProfiniteCompletion 𝒩`. -/
theorem isEmbedding_iotaHom {𝒩 : Set (AddSubgroup G)} (h𝒩 : IsFilteredFiniteIndex 𝒩)
    (hinj : Function.Injective (iotaHom 𝒩)) :
    @Topology.IsEmbedding G (ProfiniteCompletion 𝒩) (profiniteTopology 𝒩) _ (iotaHom 𝒩) := by
  let _ : TopologicalSpace G := profiniteTopology 𝒩
  exact ⟨isInducing_iotaHom h𝒩, hinj⟩

private lemma exists_sub_mem_of_mem_closure {G : Type u} [AddCommGroup G]
    {𝒩 : Set (AddSubgroup G)} (h𝒩 : IsFilteredFiniteIndex 𝒩)
    (H : { H : AddSubgroup G // @IsOpen G (profiniteTopology 𝒩) (H : Set G) })
    {S : Set G} {u : ProfiniteCompletion 𝒩} (hu : u ∈ _root_.closure (iotaHom 𝒩 '' S)) :
    ∃ x ∈ S, -(iotaHom 𝒩 x) + u ∈ (openSubgroupOrderIso h𝒩 H).toAddSubgroup := by
  let VH := (openSubgroupOrderIso h𝒩 H).toAddSubgroup
  have hUopen : IsOpen ((u + ·) '' (VH : Set (ProfiniteCompletion 𝒩))) := by
    simpa using (Homeomorph.addLeft u).isOpenMap (VH : Set (ProfiniteCompletion 𝒩))
      (openSubgroupOrderIso h𝒩 H).isOpen
  obtain ⟨w, ⟨⟨v, hvVH, hv_eq⟩, x, hxS, rfl⟩⟩ :=
    mem_closure_iff.mp hu _ hUopen ⟨0, SetLike.mem_coe.mpr (zero_mem VH), add_zero u⟩
  refine ⟨x, hxS, ?_⟩
  have hneg : -(iotaHom 𝒩 x) + u = -v := by
    dsimp only at hv_eq
    rw [← hv_eq, neg_add_rev, neg_add_cancel_right]
  exact hneg ▸ neg_mem (SetLike.mem_coe.mp hvVH)

/-- Subquotient additive isomorphism
$(K \mathbin{/} (H \cap K)) \xrightarrow{\sim} (\overline{\iota_{\mathcal{N}}(K)} \mathbin{/}
(\overline{\iota_{\mathcal{N}}(H)} \cap \overline{\iota_{\mathcal{N}}(K)}))$ for open subgroups
`H, K` of `(G, profiniteTopology 𝒩)`. -/
noncomputable def quotientOpenSubgroupEquiv {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩)
    (H K : { H : AddSubgroup G // @IsOpen G (profiniteTopology 𝒩) (H : Set G) }) :
    (K.1 ⧸ H.1.addSubgroupOf K.1) ≃+
      ((openSubgroupOrderIso h𝒩 K).toAddSubgroup ⧸
        (openSubgroupOrderIso h𝒩 H).toAddSubgroup.addSubgroupOf
          (openSubgroupOrderIso h𝒩 K).toAddSubgroup) := by
  let VK := (openSubgroupOrderIso h𝒩 K).toAddSubgroup
  let VH := (openSubgroupOrderIso h𝒩 H).toAddSubgroup
  let ιK : K.1 →+ VK :=
    { toFun := fun k ↦ ⟨iotaHom 𝒩 k.1, by
        change iotaHom 𝒩 k.1 ∈ (openSubgroupOrderIso h𝒩 K).toAddSubgroup
        rw [toAddSubgroup_openSubgroupOrderIso]
        exact AddSubgroup.le_topologicalClosure _ ⟨k.1, k.2, rfl⟩⟩
      map_zero' := Subtype.ext (map_zero (iotaHom 𝒩))
      map_add' := fun a b ↦ Subtype.ext (map_add (iotaHom 𝒩) a.1 b.1) }
  let ψ : K.1 →+ (VK ⧸ VH.addSubgroupOf VK) :=
    (QuotientAddGroup.mk' (VH.addSubgroupOf VK)).comp ιK
  have hker : ψ.ker = H.1.addSubgroupOf K.1 := by
    ext k
    rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
      AddSubgroup.mem_addSubgroupOf]
    change iotaHom 𝒩 k.1 ∈ (openSubgroupOrderIso h𝒩 H).toAddSubgroup ↔ k.1 ∈ H.1
    rw [toAddSubgroup_openSubgroupOrderIso, ← AddSubgroup.mem_comap,
      comap_topologicalClosure_map_iotaHom h𝒩 H.2]
  have hsurj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective (VH.addSubgroupOf VK) q
    have hu_clos : u.1 ∈ _root_.closure (iotaHom 𝒩 '' (K.1 : Set G)) := by
      have hmem : u.1 ∈ ((openSubgroupOrderIso h𝒩 K).toAddSubgroup :
          Set (ProfiniteCompletion 𝒩)) := u.2
      rwa [toAddSubgroup_openSubgroupOrderIso, AddSubgroup.topologicalClosure_coe,
        AddSubgroup.coe_map] at hmem
    obtain ⟨k, hkK, hk_mem⟩ := exists_sub_mem_of_mem_closure h𝒩 H hu_clos
    exact ⟨⟨k, hkK⟩, QuotientAddGroup.eq.mpr hk_mem⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)

/-- Global quotient additive isomorphism $G / H \xrightarrow{\sim} \mathcal{K}_{\mathcal{N}}(G) /
\overline{\iota_{\mathcal{N}}(H)}$ for any open subgroup `H` of `(G, profiniteTopology 𝒩)`. -/
noncomputable def quotientTopOpenSubgroupEquiv {𝒩 : Set (AddSubgroup G)}
    (h𝒩 : IsFilteredFiniteIndex 𝒩)
    (H : { H : AddSubgroup G // @IsOpen G (profiniteTopology 𝒩) (H : Set G) }) :
    (G ⧸ H.1) ≃+ (ProfiniteCompletion 𝒩 ⧸ (openSubgroupOrderIso h𝒩 H).toAddSubgroup) := by
  let VH := (openSubgroupOrderIso h𝒩 H).toAddSubgroup
  let ψ : G →+ (ProfiniteCompletion 𝒩 ⧸ VH) := (QuotientAddGroup.mk' VH).comp (iotaHom 𝒩)
  have hker : ψ.ker = H.1 := by
    ext x
    rw [AddMonoidHom.mem_ker, AddMonoidHom.coe_comp, Function.comp_apply,
      QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    change iotaHom 𝒩 x ∈ (openSubgroupOrderIso h𝒩 H).toAddSubgroup ↔ x ∈ H.1
    rw [toAddSubgroup_openSubgroupOrderIso, ← AddSubgroup.mem_comap,
      comap_topologicalClosure_map_iotaHom h𝒩 H.2]
  have hsurj : Function.Surjective ψ := fun q ↦ by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk'_surjective VH q
    have hu_clos : u ∈ _root_.closure (iotaHom 𝒩 '' Set.univ) := by
      rw [Set.image_univ, (denseRange_iotaHom h𝒩).closure_range]
      exact Set.mem_univ u
    obtain ⟨x, -, hx_mem⟩ := exists_sub_mem_of_mem_closure h𝒩 H hu_clos
    exact ⟨x, QuotientAddGroup.eq.mpr hx_mem⟩
  exact (QuotientAddGroup.quotientAddEquivOfEq hker).symm.trans
    (QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj)

/-- Preservation of relative subgroup indices `[K : H]` across `openSubgroupOrderIso`. -/
theorem relIndex_openSubgroupOrderIso {𝒩 : Set (AddSubgroup G)} (h𝒩 : IsFilteredFiniteIndex 𝒩)
    (H K : { H : AddSubgroup G // @IsOpen G (profiniteTopology 𝒩) (H : Set G) }) :
    H.1.relIndex K.1 =
      (openSubgroupOrderIso h𝒩 H).toAddSubgroup.relIndex
        (openSubgroupOrderIso h𝒩 K).toAddSubgroup :=
  Nat.card_congr (quotientOpenSubgroupEquiv h𝒩 H K).toEquiv

/-- Preservation of absolute subgroup indices `[G : H]` across `openSubgroupOrderIso`. -/
theorem index_openSubgroupOrderIso {𝒩 : Set (AddSubgroup G)} (h𝒩 : IsFilteredFiniteIndex 𝒩)
    (H : { H : AddSubgroup G // @IsOpen G (profiniteTopology 𝒩) (H : Set G) }) :
    H.1.index = (openSubgroupOrderIso h𝒩 H).toAddSubgroup.index :=
  Nat.card_congr (quotientTopOpenSubgroupEquiv h𝒩 H).toEquiv

end OpenSubgroupCorrespondence

end AddSubgroup

/-! ### 2. Full Pro-$\mathcal{C}$ Completion and Residual $\mathcal{C}$-Finiteness -/

namespace AddCommGroup

section ProCCompletionAndResidual

/-- The full pro-`ℭ` completion $\mathcal{K}_{\mathcal{C}}(G)$ of an abelian group `G`, defined as
`AddSubgroup.ProfiniteCompletion (proCSubgroups ℭ G)`. -/
abbrev ProCCompletion (ℭ : GroupClass.{u}) (G : Type u) [AddCommGroup G] : Type u :=
  AddSubgroup.ProfiniteCompletion (proCSubgroups ℭ G)

/-- `AddCommGroup.ProCCompletion ℭ G` is compact for every group class `ℭ`. -/
instance instCompactSpaceProCCompletion (ℭ : GroupClass.{u}) (G : Type u) [AddCommGroup G] :
    CompactSpace (ProCCompletion ℭ G) :=
  AddSubgroup.compactSpace_profiniteCompletion_of_forall_finiteIndex fun _ hN ↦
    (mem_proCSubgroups_iff.mp hN).1

/-- Canonical homomorphism $\iota_{\mathcal{C}} : G \to \mathcal{K}_{\mathcal{C}}(G)$ into the full
pro-`ℭ` completion. -/
abbrev iotaProCHom (ℭ : GroupClass.{u}) (G : Type u) [AddCommGroup G] :
    G →+ ProCCompletion ℭ G :=
  AddSubgroup.iotaHom (proCSubgroups ℭ G)

/-- An abelian group `G` is *residually `ℭ`* if `⨅ N ∈ proCSubgroups ℭ G, N = ⊥`. -/
def IsResiduallyProC (ℭ : GroupClass.{u}) (G : Type u) [AddCommGroup G] : Prop :=
  (⨅ N ∈ proCSubgroups ℭ G, N : AddSubgroup G) = ⊥

/-- Definitional unfolding of `AddCommGroup.IsResiduallyProC`. -/
theorem isResiduallyProC_def (ℭ : GroupClass.{u}) (G : Type u) [AddCommGroup G] :
    IsResiduallyProC ℭ G = ((⨅ N ∈ proCSubgroups ℭ G, N : AddSubgroup G) = ⊥) := by rfl

/-- Characterization of `AddCommGroup.IsResiduallyProC`. -/
@[simp, grind =]
theorem isResiduallyProC_iff {ℭ : GroupClass.{u}} {G : Type u} [AddCommGroup G] :
    IsResiduallyProC ℭ G ↔ (⨅ N ∈ proCSubgroups ℭ G, N : AddSubgroup G) = ⊥ := Iff.rfl

/-- `G` is residually `ℭ` iff `iotaProCHom ℭ G : G →+ ProCCompletion ℭ G` is injective. -/
theorem isResiduallyProC_iff_injective_iotaProCHom {ℭ : GroupClass.{u}} {G : Type u}
    [AddCommGroup G] : IsResiduallyProC ℭ G ↔ Function.Injective (iotaProCHom ℭ G) :=
  AddSubgroup.injective_iotaHom_iff.symm

/-- For every formation `ℭ` of finite abelian groups, `ProCCompletion ℭ G` is residually `ℭ`. -/
theorem isResiduallyProC_proCCompletion (ℭ : GroupClass.{u}) [IsFiniteFormation ℭ]
    (G : Type u) [AddCommGroup G] : IsResiduallyProC ℭ (ProCCompletion ℭ G) := by
  rw [isResiduallyProC_iff, eq_bot_iff]
  intro u hu
  ext N hN
  rw [map_zero]
  have hmem : (AddSubgroup.projHom hN).ker ∈ proCSubgroups ℭ (ProCCompletion ℭ G) :=
    mem_proCSubgroups_iff_quotient.mpr <| IsFiniteFormation.of_addEquiv
      (QuotientAddGroup.quotientKerEquivOfSurjective (AddSubgroup.projHom hN)
        (AddSubgroup.projHom_surjective hN)).symm (mem_proCSubgroups_iff.mp hN).2
  exact AddMonoidHom.mem_ker.mp
    ((AddSubgroup.mem_iInf.mp ((AddSubgroup.mem_iInf.mp hu) (AddSubgroup.projHom hN).ker)) hmem)

/-- For a formation `ℭ`, residually `ℭ` group `G`, and `𝒩` cofinal in `proCSubgroups ℭ G`,
`iotaHom 𝒩` is a topological embedding of `(G, profiniteTopology 𝒩)` into
`ProfiniteCompletion 𝒩`. -/
theorem isEmbedding_iotaHom_of_isCofinalIn {ℭ : GroupClass.{u}} [IsFiniteFormation ℭ]
    {G : Type u} [AddCommGroup G] {𝒩 : Set (AddSubgroup G)}
    (hcof : AddSubgroup.IsCofinalIn 𝒩 (proCSubgroups ℭ G)) (hRes : IsResiduallyProC ℭ G) :
    @Topology.IsEmbedding G (AddSubgroup.ProfiniteCompletion 𝒩)
      (AddSubgroup.profiniteTopology 𝒩) _ (AddSubgroup.iotaHom 𝒩) :=
  AddSubgroup.isEmbedding_iotaHom
    (hcof.isFilteredFiniteIndex (isFilteredFiniteIndex_proCSubgroups ℭ G))
    ((AddSubgroup.injective_iotaHom_iff_of_isCofinalIn hcof).mpr
      (isResiduallyProC_iff_injective_iotaProCHom.mp hRes))

/-- For a formation `ℭ` and residually `ℭ` group `G`, `iotaProCHom ℭ G` is a topological embedding
of `(G, fullProCTopology ℭ G)` into `ProCCompletion ℭ G`. -/
theorem isEmbedding_iotaProCHom {ℭ : GroupClass.{u}} [IsFiniteFormation ℭ]
    {G : Type u} [AddCommGroup G] (hRes : IsResiduallyProC ℭ G) :
    @Topology.IsEmbedding G (ProCCompletion ℭ G) (fullProCTopology ℭ G) _ (iotaProCHom ℭ G) := by
  rw [fullProCTopology_def]
  exact isEmbedding_iotaHom_of_isCofinalIn (AddSubgroup.IsCofinalIn.refl _) hRes

/-- Order isomorphism between open subgroups of `(G, fullProCTopology ℭ G)` and open subgroups of
`ProCCompletion ℭ G` for a formation `ℭ` of finite abelian groups. -/
@[expose] def proCOpenSubgroupOrderIso (ℭ : GroupClass.{u}) [IsFiniteFormation ℭ]
    (G : Type u) [AddCommGroup G] :
    { H : AddSubgroup G // @IsOpen G (fullProCTopology ℭ G) (H : Set G) } ≃o
      OpenAddSubgroup (ProCCompletion ℭ G) where
  toFun H := AddSubgroup.openSubgroupOrderIso (isFilteredFiniteIndex_proCSubgroups ℭ G)
    ⟨H.1, fullProCTopology_def ℭ G ▸ H.2⟩
  invFun V :=
    let H₀ := (AddSubgroup.openSubgroupOrderIso (isFilteredFiniteIndex_proCSubgroups ℭ G)).symm V
    ⟨H₀.1, (fullProCTopology_def ℭ G).symm ▸ H₀.2⟩
  left_inv H := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val
      ((AddSubgroup.openSubgroupOrderIso
        (isFilteredFiniteIndex_proCSubgroups ℭ G)).symm_apply_apply
        ⟨H.1, fullProCTopology_def ℭ G ▸ H.2⟩)
  right_inv V :=
    (AddSubgroup.openSubgroupOrderIso (isFilteredFiniteIndex_proCSubgroups ℭ G)).apply_symm_apply V
  map_rel_iff' {H₁ H₂} :=
    (AddSubgroup.openSubgroupOrderIso (isFilteredFiniteIndex_proCSubgroups ℭ G)).map_rel_iff'
      (a := ⟨H₁.1, fullProCTopology_def ℭ G ▸ H₁.2⟩)
      (b := ⟨H₂.1, fullProCTopology_def ℭ G ▸ H₂.2⟩)

/-- Order isomorphism identifying `proCSubgroups ℭ G` directly with
`OpenAddSubgroup (ProCCompletion ℭ G)` for a formation `ℭ` of finite abelian groups. -/
@[expose] def proCSubgroupsOrderIso (ℭ : GroupClass.{u}) [IsFiniteFormation ℭ]
    (G : Type u) [AddCommGroup G] :
    proCSubgroups ℭ G ≃o OpenAddSubgroup (ProCCompletion ℭ G) where
  toFun H := proCOpenSubgroupOrderIso ℭ G ⟨H.1, isOpen_addSubgroup_fullProCTopology_iff.mpr H.2⟩
  invFun V := ⟨((proCOpenSubgroupOrderIso ℭ G).symm V).1,
    isOpen_addSubgroup_fullProCTopology_iff.mp ((proCOpenSubgroupOrderIso ℭ G).symm V).2⟩
  left_inv H := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val ((proCOpenSubgroupOrderIso ℭ G).symm_apply_apply
      ⟨H.1, isOpen_addSubgroup_fullProCTopology_iff.mpr H.2⟩)
  right_inv V := (proCOpenSubgroupOrderIso ℭ G).apply_symm_apply V
  map_rel_iff' {H₁ H₂} := (proCOpenSubgroupOrderIso ℭ G).map_rel_iff'
    (a := ⟨H₁.1, isOpen_addSubgroup_fullProCTopology_iff.mpr H₁.2⟩)
    (b := ⟨H₂.1, isOpen_addSubgroup_fullProCTopology_iff.mpr H₂.2⟩)

/-- Subquotient additive isomorphism for open subgroups in `fullProCTopology ℭ G` and their
closures in `ProCCompletion ℭ G`. -/
noncomputable def proCQuotientOpenSubgroupEquiv {ℭ : GroupClass.{u}} [IsFiniteFormation ℭ]
    {G : Type u} [AddCommGroup G]
    (H K : { H : AddSubgroup G // @IsOpen G (fullProCTopology ℭ G) (H : Set G) }) :
    (K.1 ⧸ H.1.addSubgroupOf K.1) ≃+
      ((proCOpenSubgroupOrderIso ℭ G K).toAddSubgroup ⧸
        (proCOpenSubgroupOrderIso ℭ G H).toAddSubgroup.addSubgroupOf
          (proCOpenSubgroupOrderIso ℭ G K).toAddSubgroup) :=
  AddSubgroup.quotientOpenSubgroupEquiv (isFilteredFiniteIndex_proCSubgroups ℭ G)
    ⟨H.1, fullProCTopology_def ℭ G ▸ H.2⟩ ⟨K.1, fullProCTopology_def ℭ G ▸ K.2⟩

end ProCCompletionAndResidual

/-! ### 3. Residual Finiteness Benchmarks on `ℤ` and `ℚ` -/

section IntegerAndRationalBenchmarks

open scoped Pointwise

private lemma finiteIndex_nsmul_top_int {d : ℕ} (hd : 0 < d) :
    (d • (⊤ : AddSubgroup ℤ)).FiniteIndex := by
  let f : Fin d → ℤ ⧸ (d • (⊤ : AddSubgroup ℤ)) :=
    fun k ↦ QuotientAddGroup.mk' _ (k.1 : ℤ)
  have hsurj : Function.Surjective f := fun q ↦ by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    have hd0 : (0 : ℤ) < d := Nat.cast_pos.mpr hd
    have hnonneg : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z hd0.ne'
    have hlt : z % (d : ℤ) < d := Int.emod_lt_of_pos z hd0
    have hdiv : (d : ℤ) * (z / (d : ℤ)) + z % (d : ℤ) = z := Int.mul_ediv_add_emod z d
    have hr_lt : (z % (d : ℤ)).toNat < d := by omega
    refine ⟨⟨(z % (d : ℤ)).toNat, hr_lt⟩, QuotientAddGroup.eq.mpr ?_⟩
    rw [AddSubgroup.mem_smul_pointwise_iff_exists]
    refine ⟨z / (d : ℤ), trivial, ?_⟩
    rw [nsmul_eq_mul]
    dsimp only
    omega
  have : Finite (ℤ ⧸ (d • (⊤ : AddSubgroup ℤ))) := Finite.of_surjective f hsurj
  exact AddSubgroup.finiteIndex_of_finite_quotient

/-- Positive benchmark: the additive group `ℤ` of integers is residually finite. -/
theorem isResiduallyProC_allFiniteClass_int : IsResiduallyProC allFiniteClass ℤ := by
  rw [isResiduallyProC_iff, eq_bot_iff]
  intro x hx
  rw [AddSubgroup.mem_bot]
  by_contra hx0
  let d : ℕ := x.natAbs + 1
  have hmem : x ∈ d • (⊤ : AddSubgroup ℤ) := by
    have hd_mem : d • (⊤ : AddSubgroup ℤ) ∈ proCSubgroups allFiniteClass ℤ :=
      mem_proCSubgroups_allFiniteClass_iff.mpr (finiteIndex_nsmul_top_int (Nat.succ_pos _))
    exact (AddSubgroup.mem_iInf.mp ((AddSubgroup.mem_iInf.mp hx) (d • ⊤))) hd_mem
  rcases (AddSubgroup.mem_smul_pointwise_iff_exists x d ⊤).mp hmem with ⟨y, -, hy⟩
  have hdvd : d ∣ x.natAbs := Int.natCast_dvd.mp ⟨y, by rw [← hy, nsmul_eq_mul]⟩
  have hle : d ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hdvd
  omega

/-- Because `ℚ` is divisible, the only finite-index additive subgroup of `ℚ` is `⊤`. -/
theorem proCSubgroups_allFiniteClass_rat : proCSubgroups allFiniteClass ℚ = {⊤} := by
  ext N
  rw [mem_proCSubgroups_allFiniteClass_iff, Set.mem_singleton_iff]
  refine ⟨fun hN ↦ ?_, fun h ↦ h ▸ inferInstance⟩
  ext q
  simp only [AddSubgroup.mem_top, iff_true]
  have hm : (N.index : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.index_ne_zero
  have hmem : N.index • (q / (N.index : ℚ)) ∈ N := N.nsmul_index_mem (q / (N.index : ℚ))
  rwa [nsmul_eq_mul, mul_div_cancel₀ q hm] at hmem

/-- Negative benchmark: the divisible additive group `ℚ` is *not* residually finite. -/
theorem not_isResiduallyProC_allFiniteClass_rat : ¬ IsResiduallyProC allFiniteClass ℚ := by
  rw [isResiduallyProC_iff, proCSubgroups_allFiniteClass_rat]
  intro h
  have h1 : (1 : ℚ) ∈ (⨅ N ∈ ({⊤} : Set (AddSubgroup ℚ)), N : AddSubgroup ℚ) := by simp
  rw [h, AddSubgroup.mem_bot] at h1
  exact one_ne_zero h1

end IntegerAndRationalBenchmarks

end AddCommGroup
