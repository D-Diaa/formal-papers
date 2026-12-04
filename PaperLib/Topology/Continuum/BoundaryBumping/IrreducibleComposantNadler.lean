/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.UnitInterval

import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Continuum

/-!
# Continua, Boundary Bumping, Irreducible Subcontinua, and Composants

This module develops foundational continuum theory for compact connected Hausdorff subspaces
(`IsCompact K ∧ IsConnected K ∧ T2Space K`) under standard Lean axioms, reusing
`TauCeti.isConnected_iInter_of_directed` (`TauCeti.Topology.Continuum`) as well as clopen
separation and closed-set component tools from `TauCeti.Topology.ConnectedComponents`.

## Main definitions

* `PaperLib.Topology.Continuum.IsContinuum`: a subset `K` of a topological space `X` is a
  continuum if it is compact, connected, and Hausdorff in the subspace topology.
* `PaperLib.Topology.Continuum.IsIrreducibleBetween`: a continuum `K` containing `a` and `b` is
  irreducible between `a` and `b` if no proper subcontinuum of `K` contains both `a` and `b`.
* `PaperLib.Topology.Continuum.composant`: the composant of a point `p` in `X`, defined as the
  union of all proper subcontinua of `X` containing `p`.

## Main results

* `PaperLib.Topology.Continuum.connectedComponent_eq_sInter_isClopen` and
  `PaperLib.Topology.Continuum.exists_isClopen_sep_of_disjoint_connectedComponent`: the Šura-Bura
  clopen separation theorem in compact Hausdorff spaces.
* `PaperLib.Topology.Continuum.descendingChain_continua_isContinuum`: the intersection of any
  downward-directed family of continua in a Hausdorff space is a continuum (proved via
  `TauCeti.isConnected_iInter_of_directed`), with corollaries for chains
  (`isContinuum_sInter_of_isChain`) and antitone sequences (`isContinuum_iInter_antitone`).
* `PaperLib.Topology.Continuum.boundaryBumping_closed_componentMeetsFrontier` and
  `PaperLib.Topology.Continuum.boundaryBumping_componentMeetsFrontier`: the
  Kuratowski–Janiszewski–Nadler boundary-bumping theorem for proper closed and open subsets of a
  continuum.
* `PaperLib.Topology.Continuum.infinite_nondegenerate_proper_subcontinua`: every nondegenerate
  continuum contains infinitely many nondegenerate proper subcontinua.
* `PaperLib.Topology.Continuum.exists_irreducibleSubcontinuum`: every continuum containing two
  points contains a subcontinuum irreducible between them (via Zorn's lemma).
* `PaperLib.Topology.Continuum.composant_dense_in_continuum`: every composant in a nondegenerate
  continuum is dense.
* Concrete witnesses on the unit interval `unitInterval` and `ℝ`.

## References

* S. B. Nadler, Jr., *Continuum Theory: An Introduction*, Marcel Dekker, 1992.
* K. Kuratowski, *Topology*, Vol. II, Academic Press, 1968.
* R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics 6, Heldermann
  Verlag, Berlin, 1989, Chapter 6, ISBN 3-88538-006-4, MR1039321.

## Tags

continuum, boundary bumping, irreducible subcontinuum, composant, Sura-Bura
-/

public section

namespace PaperLib.Topology.Continuum

/-! ### Compact Connected Hausdorff Continua -/

section ContinuaBasics

variable {X : Type*} [TopologicalSpace X]

/-- A subset `K` of a topological space `X` is a continuum if it is compact, connected, and
Hausdorff in its subspace topology. -/
def IsContinuum (K : Set X) : Prop :=
  IsCompact K ∧ IsConnected K ∧ T2Space K

/-- Definitional unfolding of `IsContinuum`. -/
theorem isContinuum_def (K : Set X) :
    IsContinuum K = (IsCompact K ∧ IsConnected K ∧ T2Space K) := by
  rw [IsContinuum]

/-- Characterization of `IsContinuum` in terms of compactness, connectedness, and the Hausdorff
property on the subspace. -/
@[grind =]
theorem isContinuum_iff {K : Set X} :
    IsContinuum K ↔ IsCompact K ∧ IsConnected K ∧ T2Space K :=
  Iff.rfl

/-- In a Hausdorff ambient space, a subset is a continuum if and only if it is compact and
connected. -/
theorem isContinuum_iff_of_t2 [T2Space X] {K : Set X} :
    IsContinuum K ↔ IsCompact K ∧ IsConnected K :=
  ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, inferInstance⟩⟩

/-- Every continuum is compact. -/
theorem IsContinuum.isCompact {K : Set X} (hK : IsContinuum K) : IsCompact K :=
  hK.1

/-- Every continuum is connected. -/
theorem IsContinuum.isConnected {K : Set X} (hK : IsContinuum K) : IsConnected K :=
  hK.2.1

/-- Every continuum is preconnected. -/
theorem IsContinuum.isPreconnected {K : Set X} (hK : IsContinuum K) : IsPreconnected K :=
  hK.2.1.isPreconnected

/-- Every continuum is nonempty. -/
theorem IsContinuum.nonempty {K : Set X} (hK : IsContinuum K) : K.Nonempty :=
  hK.2.1.nonempty

/-- Every continuum is Hausdorff in the subspace topology. -/
theorem IsContinuum.t2Space {K : Set X} (hK : IsContinuum K) : T2Space K :=
  hK.2.2

/-- Every continuum in a Hausdorff space is closed. -/
theorem IsContinuum.isClosed [T2Space X] {K : Set X} (hK : IsContinuum K) : IsClosed K :=
  hK.isCompact.isClosed

/-- The whole space is a continuum whenever it is compact, connected, and Hausdorff. -/
theorem isContinuum_univ [CompactSpace X] [ConnectedSpace X] [T2Space X] :
    IsContinuum (Set.univ : Set X) :=
  ⟨isCompact_univ, isConnected_univ, inferInstance⟩

/-- Every singleton is a continuum in any topological space. -/
theorem isContinuum_singleton (x : X) : IsContinuum ({x} : Set X) :=
  ⟨isCompact_singleton, isConnected_singleton, inferInstance⟩

end ContinuaBasics

section ContinuaMaps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image of a continuum under a continuous map into a Hausdorff space is a continuum. -/
theorem IsContinuum.image [T2Space Y] {K : Set X} {f : X → Y}
    (hK : IsContinuum K) (hf : Continuous f) : IsContinuum (f '' K) :=
  ⟨hK.isCompact.image hf, hK.isConnected.image f hf.continuousOn, inferInstance⟩

/-- The image of a continuum under a map continuous on it into a Hausdorff space is a continuum. -/
theorem IsContinuum.image_of_continuousOn [T2Space Y]
    {K : Set X} {f : X → Y} (hK : IsContinuum K) (hf : ContinuousOn f K) :
    IsContinuum (f '' K) :=
  ⟨hK.isCompact.image_of_continuousOn hf, hK.isConnected.image f hf, inferInstance⟩

private lemma isContinuum_image_homeomorph (e : X ≃ₜ Y)
    {K : Set X} (hK : IsContinuum K) : IsContinuum (e '' K) := by
  refine ⟨hK.isCompact.image e.continuous, hK.isConnected.image e e.continuous.continuousOn, ?_⟩
  have : T2Space K := hK.t2Space
  let g : e '' K → K := fun y ↦ ⟨e.symm y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩
    simpa [← hxy] using hx⟩
  have hg_inj : Function.Injective g := fun a b hab ↦
    Subtype.ext (e.symm.injective (congrArg Subtype.val hab))
  have hg_cont : Continuous g :=
    (e.symm.continuous.comp continuous_subtype_val).subtype_mk _
  exact T2Space.of_injective_continuous hg_inj hg_cont

/-- Being a continuum is invariant under homeomorphisms. -/
theorem isContinuum_homeomorph_iff (e : X ≃ₜ Y) (K : Set X) :
    IsContinuum (e '' K) ↔ IsContinuum K := by
  refine ⟨fun h ↦ ?_, isContinuum_image_homeomorph e⟩
  have hsymm := isContinuum_image_homeomorph e.symm h
  rwa [Set.image_image, Set.image_congr (fun x _ ↦ e.symm_apply_apply x), Set.image_id'] at hsymm

end ContinuaMaps

section ContinuaOperations

variable {X : Type*} [TopologicalSpace X]

/-- The union of two intersecting continua in a Hausdorff space is a continuum. -/
theorem IsContinuum.union_of_nonempty_inter [T2Space X] {K L : Set X}
    (hK : IsContinuum K) (hL : IsContinuum L) (hKL : (K ∩ L).Nonempty) :
    IsContinuum (K ∪ L) :=
  ⟨hK.isCompact.union hL.isCompact, hK.isConnected.union hKL hL.isConnected, inferInstance⟩

/-- In a compact Hausdorff space, the closure of a connected subset is a continuum. -/
theorem IsContinuum.closure_of_isConnected [CompactSpace X] [T2Space X] {S : Set X}
    (hS : IsConnected S) : IsContinuum (closure S) :=
  ⟨isClosed_closure.isCompact, hS.closure, inferInstance⟩

end ContinuaOperations

/-! ### Šura-Bura Clopen Separation and Downward-Directed Intersections -/

section SuraBuraAndDirected

variable {X : Type*} [TopologicalSpace X]

/-- In a compact Hausdorff space, the connected component of a point equals the `Set.sInter`
intersection of all clopen sets containing it (the quasicomponent). -/
theorem connectedComponent_eq_sInter_isClopen [CompactSpace X] [T2Space X] (x : X) :
    connectedComponent x = ⋂₀ {U : Set X | IsClopen U ∧ x ∈ U} := by
  rw [connectedComponent_eq_iInter_isClopen x]
  ext y
  simp

/-- Šura-Bura separation lemma: in a compact Hausdorff space, any closed set disjoint from the
connected component of `x` can be separated from `connectedComponent x` by a clopen set. -/
theorem exists_isClopen_sep_of_disjoint_connectedComponent [CompactSpace X] [T2Space X]
    {x : X} {F : Set X} (hF : IsClosed F) (hdisj : Disjoint (connectedComponent x) F) :
    ∃ U : Set X, IsClopen U ∧ connectedComponent x ⊆ U ∧ Disjoint U F := by
  obtain ⟨U, hUclopen, hcompU, hUF⟩ := TauCeti.exists_isClopen_between_connectedComponent x
    hF.isOpen_compl hdisj.subset_compl_right
  exact ⟨U, hUclopen, hcompU, Set.disjoint_right.mpr fun _ hzF hzU ↦ hUF hzU hzF⟩

end SuraBuraAndDirected

section DirectedContinua

/-- The intersection of a downward-directed nonempty family of continua in a Hausdorff space is a
continuum. -/
theorem descendingChain_continua_isContinuum {X ι : Type*} [TopologicalSpace X] [T2Space X]
    [Nonempty ι] {C : ι → Set X} (hC : ∀ i, IsContinuum (C i)) (hdir : Directed (· ⊇ ·) C) :
    IsContinuum (⋂ i, C i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hIcompact : IsCompact (⋂ i, C i) :=
    (hC i₀).isCompact.of_isClosed_subset
      (isClosed_iInter fun i ↦ (hC i).isClosed) (Set.iInter_subset C i₀)
  have hIconn : IsConnected (⋂ i, C i) :=
    TauCeti.isConnected_iInter_of_directed hdir
      (fun i ↦ (hC i).nonempty) (fun i ↦ (hC i).isCompact) (fun i ↦ (hC i).isPreconnected)
  exact ⟨hIcompact, hIconn, inferInstance⟩

end DirectedContinua

section ChainContinua

variable {X : Type*} [TopologicalSpace X]

/-- The intersection of any nonempty descending chain of continua in a Hausdorff space is a
continuum. -/
theorem isContinuum_sInter_of_isChain [T2Space X] {𝒞 : Set (Set X)} (h𝒞ne : 𝒞.Nonempty)
    (hchain : IsChain (· ⊇ ·) 𝒞) (hC : ∀ K ∈ 𝒞, IsContinuum K) :
    IsContinuum (⋂₀ 𝒞) := by
  have : Nonempty 𝒞 := h𝒞ne.to_subtype
  have h := descendingChain_continua_isContinuum
    (fun K : 𝒞 ↦ hC K.1 K.2) (directedOn_iff_directed.mp hchain.directedOn)
  rwa [← Set.sInter_eq_iInter] at h

/-- The intersection of an antitone sequence of continua in a Hausdorff space is a continuum. -/
theorem isContinuum_iInter_antitone [T2Space X] {C : ℕ → Set X}
    (hC : ∀ n, IsContinuum (C n)) (hanti : Antitone C) : IsContinuum (⋂ n, C n) :=
  descendingChain_continua_isContinuum hC
    fun m n ↦ ⟨max m n, hanti (le_max_left m n), hanti (le_max_right m n)⟩

end ChainContinua

/-! ### Boundary-Bumping Theorem and Infinitely Many Proper Subcontinua -/

section BoundaryBumping

variable {X : Type*} [TopologicalSpace X]

/-- Boundary-bumping theorem for proper closed subsets of a continuum: every connected component
of a proper nonempty closed subset `F` meets `frontier F`. -/
theorem boundaryBumping_closed_componentMeetsFrontier [CompactSpace X] [ConnectedSpace X]
    [T2Space X] {F : Set X} (hF : IsClosed F) (hFproper : F ≠ Set.univ) {x : X}
    (hx : x ∈ F) : (connectedComponentIn F x ∩ frontier F).Nonempty := by
  by_contra hnot
  rw [Set.not_nonempty_iff_eq_empty] at hnot
  -- Step 1: Separate `connectedComponent x'` from `frontier F` inside the compact space `F`.
  have : CompactSpace F := isCompact_iff_compactSpace.mp hF.isCompact
  set x' : F := ⟨x, hx⟩
  set B : Set F := Subtype.val ⁻¹' frontier F
  have hBclosed : IsClosed B := isClosed_frontier.preimage continuous_subtype_val
  have hdisj : Disjoint (connectedComponent x') B := by
    rw [Set.disjoint_left]
    intro z hz hzB
    have hzC : (z : X) ∈ connectedComponentIn F x := by
      rw [connectedComponentIn_eq_image hx]
      exact ⟨z, hz, rfl⟩
    have hmem : (z : X) ∈ connectedComponentIn F x ∩ frontier F := ⟨hzC, hzB⟩
    rw [hnot] at hmem
    exact hmem
  obtain ⟨V, hVclopen, hcompV, hVB⟩ :=
    exists_isClopen_sep_of_disjoint_connectedComponent hBclosed hdisj
  -- Step 2: Push `V` to `W ⊆ F`, which is closed in `X` and avoids `frontier F`, hence `W ⊆ int F`.
  set W : Set X := Subtype.val '' V
  have hWclosed : IsClosed W := hF.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
    hVclopen.isClosed
  have hWsubF : W ⊆ F := by
    rintro z ⟨⟨z, hzF⟩, _, rfl⟩
    exact hzF
  have hWsubInt : W ⊆ interior F := by
    rintro z ⟨z', hz'V, rfl⟩
    by_contra hznot
    have hzfr : (z' : X) ∈ frontier F := by
      rw [frontier_eq_closure_inter_closure, hF.closure_eq, closure_compl]
      exact ⟨z'.2, hznot⟩
    exact Set.disjoint_left.mp hVB hz'V hzfr
  -- Step 3: Show `W` is open (`W = interior F ∩ U`), contradicting connectedness of `X`.
  obtain ⟨U, hUo, hVU⟩ := isOpen_induced_iff.mp hVclopen.isOpen
  have hWeq : W = interior F ∩ U := by
    ext z
    constructor
    · intro hzW
      refine ⟨hWsubInt hzW, ?_⟩
      rcases hzW with ⟨z', hz'V, rfl⟩
      rw [← hVU] at hz'V
      exact hz'V
    · rintro ⟨hzInt, hzU⟩
      refine ⟨⟨z, interior_subset hzInt⟩, ?_, rfl⟩
      rw [← hVU]
      exact hzU
  have hWopen : IsOpen W := hWeq ▸ isOpen_interior.inter hUo
  have hxW : x ∈ W := ⟨x', hcompV mem_connectedComponent, rfl⟩
  rcases (preconnectedSpace_iff_clopen.mp inferInstance) W ⟨hWclosed, hWopen⟩ with hWempty | hWuniv
  · rw [hWempty] at hxW
    exact hxW
  · exact hFproper (Set.eq_univ_of_univ_subset (hWuniv ▸ hWsubF))

/-- Kuratowski–Janiszewski–Nadler boundary-bumping theorem: in a continuum `X`, for every proper
nonempty open subset `U` and every `x ∈ closure U`, the connected component of `x` in `closure U`
meets `frontier U`. -/
theorem boundaryBumping_componentMeetsFrontier [CompactSpace X] [ConnectedSpace X] [T2Space X]
    {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) (hUproper : U ≠ Set.univ)
    {x : X} (hx : x ∈ closure U) :
    (connectedComponentIn (closure U) x ∩ frontier U).Nonempty := by
  by_cases hcl : closure U = Set.univ
  · have hcomp : connectedComponentIn (closure U) x = Set.univ := by
      rw [hcl, connectedComponentIn_univ]
      exact PreconnectedSpace.connectedComponent_eq_univ x
    rw [hcomp, Set.univ_inter]
    exact nonempty_frontier_iff.mpr ⟨hUne, hUproper⟩
  · obtain ⟨y, hyC, hyfr⟩ :=
      boundaryBumping_closed_componentMeetsFrontier isClosed_closure hcl hx
    refine ⟨y, hyC, ?_⟩
    rw [frontier_eq_closure_inter_closure, closure_closure, closure_compl] at hyfr
    rw [frontier_eq_closure_inter_closure, closure_compl, hUo.interior_eq]
    exact ⟨hyfr.1, fun hzU ↦ hyfr.2 (hUo.subset_interior_iff.mpr subset_closure hzU)⟩

/-- Every connected component of a closed subset of a compact Hausdorff space is a continuum. -/
theorem isContinuum_connectedComponentIn_of_isClosed [CompactSpace X] [T2Space X]
    {F : Set X} (hF : IsClosed F) {x : X} (hx : x ∈ F) :
    IsContinuum (connectedComponentIn F x) :=
  ⟨(hF.connectedComponentIn).isCompact, isConnected_connectedComponentIn_iff.mpr hx, inferInstance⟩

/-- Every connected component of the closure of a subset of a compact Hausdorff space is a
continuum. -/
theorem isContinuum_connectedComponentIn_closure [CompactSpace X] [T2Space X]
    {U : Set X} {x : X} (hx : x ∈ closure U) :
    IsContinuum (connectedComponentIn (closure U) x) :=
  isContinuum_connectedComponentIn_of_isClosed isClosed_closure hx

/-- For a proper open subset `U` of a continuum and `x ∈ U`, the connected component of `x` in
`closure U` is a nondegenerate subcontinuum meeting `frontier U` and contained in `closure U`. -/
theorem connectedComponentIn_closure_nontrivial_meets_frontier [CompactSpace X] [ConnectedSpace X]
    [T2Space X] {U : Set X} (hUo : IsOpen U) (hUproper : U ≠ Set.univ) {x : X} (hx : x ∈ U) :
    IsContinuum (connectedComponentIn (closure U) x) ∧
      (connectedComponentIn (closure U) x).Nontrivial ∧
      (connectedComponentIn (closure U) x ∩ frontier U).Nonempty ∧
      connectedComponentIn (closure U) x ⊆ closure U := by
  have hxcl : x ∈ closure U := subset_closure hx
  have hcont := isContinuum_connectedComponentIn_closure hxcl
  obtain ⟨y, hyC, hyfr⟩ := boundaryBumping_componentMeetsFrontier hUo ⟨x, hx⟩ hUproper hxcl
  have hxy : x ≠ y := by
    intro heq
    subst heq
    rw [frontier_eq_closure_inter_closure, closure_compl] at hyfr
    exact hyfr.2 (hUo.interior_eq.symm ▸ hx)
  have hnt : (connectedComponentIn (closure U) x).Nontrivial :=
    ⟨x, mem_connectedComponentIn hxcl, y, hyC, hxy⟩
  exact ⟨hcont, hnt, ⟨y, hyC, hyfr⟩, connectedComponentIn_subset (closure U) x⟩

/-- In a continuum, every proper open neighborhood `U` of a point `x` contains a nondegenerate
proper subcontinuum containing `x` (and meeting the frontier of a smaller neighborhood). -/
theorem exists_nondegenerate_proper_subcontinuum_of_mem [CompactSpace X] [ConnectedSpace X]
    [T2Space X] {U : Set X} (hUo : IsOpen U) (hUproper : U ≠ Set.univ) {x : X} (hx : x ∈ U) :
    ∃ K : Set X, IsContinuum K ∧ K.Nontrivial ∧ K ≠ Set.univ ∧ x ∈ K ∧ K ⊆ U := by
  obtain ⟨V, ⟨hxV, hVo⟩, hclVU⟩ := (hasBasis_opens_closure x).mem_iff.mp (hUo.mem_nhds hx)
  have hVproper : V ≠ Set.univ := fun h ↦
    hUproper (Set.eq_univ_of_univ_subset (h ▸ subset_closure.trans hclVU))
  obtain ⟨hcont, hnt, _, hsub⟩ :=
    connectedComponentIn_closure_nontrivial_meets_frontier hVo hVproper hxV
  have hKU : connectedComponentIn (closure V) x ⊆ U := hsub.trans hclVU
  refine ⟨connectedComponentIn (closure V) x, hcont, hnt, ?_,
    mem_connectedComponentIn (subset_closure hxV), hKU⟩
  exact fun h ↦ hUproper (Set.eq_univ_of_univ_subset (h ▸ hKU))

private theorem exists_strict_subcontinuum_of_nontrivial [T2Space X] {K : Set X} {x : X}
    (hK : IsContinuum K) (hKnt : K.Nontrivial) (hx : x ∈ K) :
    ∃ L : Set X, IsContinuum L ∧ L.Nontrivial ∧ x ∈ L ∧ L ⊂ K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hK.isConnected
  obtain ⟨y, hyK, hyx⟩ := hKnt.exists_ne x
  set U : Set K := ({⟨y, hyK⟩} : Set K)ᶜ
  have hUo : IsOpen U := isClosed_singleton.isOpen_compl
  have hUproper : U ≠ Set.univ := fun h ↦ (h ▸ Set.mem_univ (⟨y, hyK⟩ : K)) rfl
  have hxU : (⟨x, hx⟩ : K) ∈ U := fun h ↦ hyx (congrArg Subtype.val h).symm
  obtain ⟨M, hMcont, hMnt, _, hxM, hMU⟩ :=
    exists_nondegenerate_proper_subcontinuum_of_mem hUo hUproper hxU
  refine ⟨Subtype.val '' M, hMcont.image continuous_subtype_val,
    hMnt.image Subtype.val_injective, ⟨⟨x, hx⟩, hxM, rfl⟩, ?_, ?_⟩
  · rintro z ⟨⟨z, hzK⟩, _, rfl⟩
    exact hzK
  · intro hKM
    rcases hKM hyK with ⟨⟨z, hzK⟩, hzM, hzy⟩
    exact hMU hzM (Subtype.ext hzy)

/-- Every nondegenerate continuum contains infinitely many nondegenerate proper subcontinua. -/
theorem infinite_nondegenerate_proper_subcontinua [CompactSpace X] [ConnectedSpace X]
    [T2Space X] [Nontrivial X] :
    {K : Set X | IsContinuum K ∧ K.Nontrivial ∧ K ≠ Set.univ}.Infinite := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hU0o : IsOpen ({y}ᶜ : Set X) := isClosed_singleton.isOpen_compl
  have hU0proper : ({y}ᶜ : Set X) ≠ Set.univ := fun h ↦ (h ▸ Set.mem_univ y) rfl
  obtain ⟨K0, hK0cont, hK0nt, hK0proper, hxK0, _⟩ :=
    exists_nondegenerate_proper_subcontinuum_of_mem hU0o hU0proper hxy
  let P (K : Set X) : Prop := IsContinuum K ∧ K.Nontrivial ∧ K ≠ Set.univ ∧ x ∈ K
  let step : {K : Set X // P K} → {K : Set X // P K} := fun ⟨K, hKc, hKnt, hKp, hxK⟩ ↦
    let h := exists_strict_subcontinuum_of_nontrivial hKc hKnt hxK
    ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1,
      fun hu ↦ hKp (Set.eq_univ_of_univ_subset (hu.ge.trans h.choose_spec.2.2.2.subset)),
      h.choose_spec.2.2.1⟩
  have hstep_ss : ∀ s : {K : Set X // P K}, (step s).1 ⊂ s.1 := fun ⟨K, hKc, hKnt, _, hxK⟩ ↦
    (exists_strict_subcontinuum_of_nontrivial hKc hKnt hxK).choose_spec.2.2.2
  let seq : ℕ → {K : Set X // P K} :=
    Nat.rec ⟨K0, hK0cont, hK0nt, hK0proper, hxK0⟩ (fun _ prev ↦ step prev)
  have hanti : StrictAnti (fun n ↦ (seq n).1) :=
    strictAnti_nat_of_succ_lt (fun n ↦ hstep_ss (seq n))
  refine (Set.infinite_range_of_injective hanti.injective).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨(seq n).2.1, (seq n).2.2.1, (seq n).2.2.2.1⟩

end BoundaryBumping

/-! ### Irreducible Subcontinua -/

section IrreducibleSubcontinua

variable {X : Type*} [TopologicalSpace X]

/-- A continuum `K` is irreducible between `a` and `b` if `a, b ∈ K` and no proper subcontinuum
of `K` contains both `a` and `b`. -/
def IsIrreducibleBetween (K : Set X) (a b : X) : Prop :=
  IsContinuum K ∧ a ∈ K ∧ b ∈ K ∧
    ∀ L : Set X, IsContinuum L → a ∈ L → b ∈ L → L ⊆ K → L = K

/-- Definitional unfolding of `IsIrreducibleBetween`. -/
theorem isIrreducibleBetween_def (K : Set X) (a b : X) :
    IsIrreducibleBetween K a b =
      (IsContinuum K ∧ a ∈ K ∧ b ∈ K ∧
        ∀ L : Set X, IsContinuum L → a ∈ L → b ∈ L → L ⊆ K → L = K) := by
  rw [IsIrreducibleBetween]

/-- Characterization of `IsIrreducibleBetween`. -/
@[grind =]
theorem isIrreducibleBetween_iff {K : Set X} {a b : X} :
    IsIrreducibleBetween K a b ↔
      IsContinuum K ∧ a ∈ K ∧ b ∈ K ∧
        ∀ L : Set X, IsContinuum L → a ∈ L → b ∈ L → L ⊆ K → L = K :=
  Iff.rfl

/-- An irreducible continuum between `a` and `b` is a continuum. -/
theorem IsIrreducibleBetween.isContinuum {K : Set X} {a b : X}
    (h : IsIrreducibleBetween K a b) : IsContinuum K :=
  h.1

/-- If `K` is irreducible between `a` and `b`, then `a ∈ K`. -/
theorem IsIrreducibleBetween.left_mem {K : Set X} {a b : X}
    (h : IsIrreducibleBetween K a b) : a ∈ K :=
  h.2.1

/-- If `K` is irreducible between `a` and `b`, then `b ∈ K`. -/
theorem IsIrreducibleBetween.right_mem {K : Set X} {a b : X}
    (h : IsIrreducibleBetween K a b) : b ∈ K :=
  h.2.2.1

/-- Irreducibility between two points is symmetric in the endpoints. -/
theorem IsIrreducibleBetween.symm {K : Set X} {a b : X}
    (h : IsIrreducibleBetween K a b) : IsIrreducibleBetween K b a :=
  ⟨h.1, h.2.2.1, h.2.1, fun L hL hb ha hLK ↦ h.2.2.2 L hL ha hb hLK⟩

/-- A continuum is irreducible between `a` and itself if and only if it is the singleton `{a}`. -/
theorem isIrreducibleBetween_self_iff {K : Set X} {a : X} :
    IsIrreducibleBetween K a a ↔ K = {a} := by
  constructor
  · intro h
    have hsub : ({a} : Set X) ⊆ K := Set.singleton_subset_iff.mpr h.2.1
    exact (h.2.2.2 {a} (isContinuum_singleton a) rfl rfl hsub).symm
  · rintro rfl
    refine ⟨isContinuum_singleton a, rfl, rfl, fun L _ ha _ hL ↦ ?_⟩
    exact Set.Subset.antisymm hL (Set.singleton_subset_iff.mpr ha)

end IrreducibleSubcontinua

section IrreducibleSubcontinuaMaps

/-- Irreducibility between two points is invariant under homeomorphisms. -/
theorem isIrreducibleBetween_homeomorph_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (K : Set X) (a b : X) :
    IsIrreducibleBetween (e '' K) (e a) (e b) ↔ IsIrreducibleBetween K a b := by
  constructor
  · rintro ⟨hK, ha, hb, hmin⟩
    refine ⟨(isContinuum_homeomorph_iff e K).mp hK,
      (e.injective.mem_set_image).mp ha, (e.injective.mem_set_image).mp hb, ?_⟩
    intro L hL haL hbL hLK
    have heq := hmin (e '' L) ((isContinuum_homeomorph_iff e L).mpr hL)
      (Set.mem_image_of_mem e haL) (Set.mem_image_of_mem e hbL) (Set.image_mono hLK)
    exact e.injective.image_injective heq
  · rintro ⟨hK, ha, hb, hmin⟩
    refine ⟨(isContinuum_homeomorph_iff e K).mpr hK,
      Set.mem_image_of_mem e ha, Set.mem_image_of_mem e hb, ?_⟩
    intro L hL haL hbL hLK
    have hL' : IsContinuum (e.symm '' L) :=
      (isContinuum_homeomorph_iff e.symm L).mpr hL
    have heL : e '' (e.symm '' L) = L := by
      ext y
      simp
    have haL' : a ∈ e.symm '' L := ⟨e a, haL, e.symm_apply_apply a⟩
    have hbL' : b ∈ e.symm '' L := ⟨e b, hbL, e.symm_apply_apply b⟩
    have hLK' : e.symm '' L ⊆ K := by
      rintro _ ⟨y, hyL, rfl⟩
      rcases hLK hyL with ⟨x, hxK, rfl⟩
      simpa using hxK
    have heq := hmin (e.symm '' L) hL' haL' hbL' hLK'
    rw [← heL, heq]

end IrreducibleSubcontinuaMaps

section IrreducibleSubcontinuaExistence

variable {X : Type*} [TopologicalSpace X]

/-- Every continuum in a Hausdorff space containing two points `a` and `b` contains a subcontinuum
irreducible between `a` and `b`. -/
theorem exists_irreducibleSubcontinuum [T2Space X] {K : Set X} (hK : IsContinuum K)
    {a b : X} (ha : a ∈ K) (hb : b ∈ K) :
    ∃ M : Set X, M ⊆ K ∧ IsIrreducibleBetween M a b := by
  let S : Set (Set X) := {L : Set X | IsContinuum L ∧ a ∈ L ∧ b ∈ L}
  have hKS : K ∈ S := ⟨hK, ha, hb⟩
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ L ∈ c, lb ⊆ L := by
    intro c hcS hc hne
    refine ⟨⋂₀ c, ⟨isContinuum_sInter_of_isChain hne hc.symm (fun L hL ↦ (hcS hL).1),
      Set.mem_sInter.mpr (fun L hL ↦ (hcS hL).2.1),
      Set.mem_sInter.mpr (fun L hL ↦ (hcS hL).2.2)⟩,
      fun L hL ↦ Set.sInter_subset_of_mem hL⟩
  obtain ⟨M, hMK, hMmin⟩ := zorn_superset_nonempty S hchain K hKS
  refine ⟨M, hMK, hMmin.prop.1, hMmin.prop.2.1, hMmin.prop.2.2, ?_⟩
  intro L hL haL hbL hLM
  exact Set.Subset.antisymm hLM (hMmin.2 ⟨hL, haL, hbL⟩ hLM)

/-- Every two points in a continuum are joined by an irreducible subcontinuum. -/
theorem exists_irreducibleSubcontinuum_univ [CompactSpace X] [ConnectedSpace X] [T2Space X]
    (a b : X) : ∃ M : Set X, IsIrreducibleBetween M a b := by
  obtain ⟨M, _, hM⟩ :=
    exists_irreducibleSubcontinuum (isContinuum_univ (X := X)) (Set.mem_univ a) (Set.mem_univ b)
  exact ⟨M, hM⟩

end IrreducibleSubcontinuaExistence

/-! ### Composants and Their Density -/

section Composants

variable {X : Type*} [TopologicalSpace X]

/-- The composant of a point `p` in a topological space `X` is the set of points lying together
with `p` in some proper subcontinuum of `X`. -/
def composant (p : X) : Set X :=
  {x : X | ∃ K : Set X, IsContinuum K ∧ K ≠ Set.univ ∧ p ∈ K ∧ x ∈ K}

/-- Definitional unfolding of `composant`. -/
theorem composant_def (p : X) :
    composant p = {x : X | ∃ K : Set X, IsContinuum K ∧ K ≠ Set.univ ∧ p ∈ K ∧ x ∈ K} := by
  rw [composant]

/-- Membership characterization for `composant`. -/
@[grind =]
theorem mem_composant_iff {p x : X} :
    x ∈ composant p ↔ ∃ K : Set X, IsContinuum K ∧ K ≠ Set.univ ∧ p ∈ K ∧ x ∈ K :=
  Iff.rfl

/-- In a nontrivial topological space, every point belongs to its own composant. -/
theorem mem_composant_self [Nontrivial X] (p : X) : p ∈ composant p := by
  obtain ⟨q, hqp⟩ := exists_ne p
  refine ⟨{p}, isContinuum_singleton p, ?_, rfl, rfl⟩
  intro h
  exact hqp (Set.mem_singleton_iff.mp (h.symm ▸ Set.mem_univ q))

/-- The composant relation is symmetric. -/
theorem composant_symm {p x : X} (h : x ∈ composant p) : p ∈ composant x := by
  rcases h with ⟨K, hK, hKproper, hp, hx⟩
  exact ⟨K, hK, hKproper, hx, hp⟩

/-- In a subsingleton space, every composant is empty since there are no proper nonempty subsets. -/
theorem composant_eq_empty_of_subsingleton [Subsingleton X] (p : X) : composant p = ∅ := by
  ext x
  simp only [mem_composant_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro K hK hKproper _ _
  apply hKproper
  ext y
  simp only [Set.mem_univ, iff_true]
  obtain ⟨z, hz⟩ := hK.nonempty
  rwa [Subsingleton.elim y z]

private lemma image_ne_univ_of_ne_univ {α β : Type*} (e : α ≃ β) {K : Set α}
    (hK : K ≠ Set.univ) : e '' K ≠ Set.univ := by
  intro h
  apply hK
  ext z
  simp only [Set.mem_univ, iff_true]
  exact (e.injective.mem_set_image).mp (h ▸ Set.mem_univ (e z))

end Composants

section ComposantsMaps

/-- Homeomorphisms preserve composants. -/
theorem homeomorph_image_composant {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (p : X) :
    e '' composant p = composant (e p) := by
  ext y
  constructor
  · rintro ⟨x, ⟨K, hK, hKproper, hpK, hxK⟩, rfl⟩
    exact ⟨e '' K, (isContinuum_homeomorph_iff e K).mpr hK,
      image_ne_univ_of_ne_univ e.toEquiv hKproper,
      Set.mem_image_of_mem e hpK, Set.mem_image_of_mem e hxK⟩
  · rintro ⟨L, hL, hLproper, hepL, hyL⟩
    exact ⟨e.symm y, ⟨e.symm '' L, (isContinuum_homeomorph_iff e.symm L).mpr hL,
      image_ne_univ_of_ne_univ e.symm.toEquiv hLproper,
      ⟨e p, hepL, e.symm_apply_apply p⟩, ⟨y, hyL, rfl⟩⟩, e.apply_symm_apply y⟩

end ComposantsMaps

section Composants

variable {X : Type*} [TopologicalSpace X]

/-- The composant of `p` is the union of all proper subcontinua containing `p`. -/
theorem composant_eq_iUnion_proper_subcontinua (p : X) :
    composant p = ⋃ K ∈ {K : Set X | IsContinuum K ∧ K ≠ Set.univ ∧ p ∈ K}, K := by
  ext x
  simp only [mem_composant_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  tauto

/-- A point `q` lies in the composant of `p` if and only if there is a proper subcontinuum
irreducible between `p` and `q`. -/
theorem mem_composant_iff_exists_isIrreducibleBetween [T2Space X] {p q : X} :
    q ∈ composant p ↔ ∃ M : Set X, IsIrreducibleBetween M p q ∧ M ≠ Set.univ := by
  constructor
  · rintro ⟨K, hK, hKproper, hpK, hqK⟩
    obtain ⟨M, hMK, hMirr⟩ := exists_irreducibleSubcontinuum hK hpK hqK
    exact ⟨M, hMirr, fun h ↦ hKproper (Set.eq_univ_of_univ_subset (h ▸ hMK))⟩
  · rintro ⟨M, hMirr, hMproper⟩
    exact ⟨M, hMirr.1, hMproper, hMirr.2.1, hMirr.2.2.1⟩

/-- Every composant in a nondegenerate continuum is dense. -/
theorem composant_dense_in_continuum [CompactSpace X] [ConnectedSpace X] [T2Space X]
    [Nontrivial X] (p : X) : Dense (composant p) := by
  rw [dense_iff_inter_open]
  intro V hVo hVne
  by_cases hpV : p ∈ V
  · exact ⟨p, hpV, mem_composant_self p⟩
  · -- Step 1: Shrink `W` around `v ∈ V` with `closure W ⊆ V` and set `U = (closure W)ᶜ`.
    obtain ⟨v, hvV⟩ := hVne
    obtain ⟨W, ⟨hvW, hWo⟩, hclWV⟩ := (hasBasis_opens_closure v).mem_iff.mp (hVo.mem_nhds hvV)
    set U : Set X := (closure W)ᶜ
    have hUo : IsOpen U := isClosed_closure.isOpen_compl
    have hpU : p ∈ U := fun hpcl ↦ hpV (hclWV hpcl)
    have hUproper : U ≠ Set.univ := fun h ↦ (h ▸ Set.mem_univ v) (subset_closure hvW)
    have hWU : Disjoint W U := Set.disjoint_left.mpr fun _ hzW hzU ↦ hzU (subset_closure hzW)
    have hWdisj : Disjoint W (closure U) := hWU.closure_right hWo
    have hclUproper : closure U ≠ Set.univ :=
      fun h ↦ Set.disjoint_left.mp hWdisj hvW (h ▸ Set.mem_univ v)
    -- Step 2: Bump `connectedComponentIn (closure U) p` into `frontier U ⊆ closure W ⊆ V`.
    set K : Set X := connectedComponentIn (closure U) p
    have hKcont : IsContinuum K := isContinuum_connectedComponentIn_closure (subset_closure hpU)
    have hKproper : K ≠ Set.univ := fun h ↦
      hclUproper (Set.eq_univ_of_univ_subset (h ▸ connectedComponentIn_subset (closure U) p))
    obtain ⟨z, hzK, hzfr⟩ :=
      boundaryBumping_componentMeetsFrontier hUo ⟨p, hpU⟩ hUproper (subset_closure hpU)
    have hzV : z ∈ V := by
      rw [frontier_compl (closure W)] at hzfr
      have hfr2 : frontier (closure W) ⊆ closure W := by
        have hsub := frontier_subset_closure (s := closure W)
        rwa [closure_closure] at hsub
      exact hclWV (hfr2 hzfr)
    exact ⟨z, hzV, ⟨K, hKcont, hKproper, mem_connectedComponentIn (subset_closure hpU), hzK⟩⟩

end Composants

/-! ### Unit Interval and Real Line Examples -/

section IntervalWitnesses

/-- Every nonempty closed interval `[a, b]` in `ℝ` is a continuum. -/
theorem isContinuum_Icc {a b : ℝ} (hab : a ≤ b) : IsContinuum (Set.Icc a b) :=
  ⟨isCompact_Icc, isConnected_Icc hab, inferInstance⟩

/-- The unit interval `unitInterval` is irreducible between `0` and `1`. -/
theorem isIrreducibleBetween_unitInterval_zero_one :
    IsIrreducibleBetween (Set.univ : Set unitInterval) 0 1 := by
  refine ⟨isContinuum_univ, Set.mem_univ 0, Set.mem_univ 1, ?_⟩
  intro L hL h0 h1 _
  apply Set.Subset.antisymm (Set.subset_univ L)
  rw [unitInterval.univ_eq_Icc]
  exact hL.isPreconnected.Icc_subset h0 h1

/-- Sharpness witness: `unitInterval` is not irreducible between `0` and `1 / 2`. -/
theorem not_isIrreducibleBetween_unitInterval_zero_half :
    ¬ IsIrreducibleBetween (Set.univ : Set unitInterval) 0
      ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩ := by
  intro h
  set half : unitInterval := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  have hIcc : IsContinuum (Set.Icc (0 : unitInterval) half) :=
    ⟨isCompact_Icc, isConnected_Icc unitInterval.nonneg', inferInstance⟩
  have heq := h.2.2.2 (Set.Icc (0 : unitInterval) half) hIcc
    ⟨le_rfl, unitInterval.nonneg'⟩ ⟨unitInterval.nonneg', le_rfl⟩ (Set.subset_univ _)
  have h1 : (1 : unitInterval) ∈ Set.Icc (0 : unitInterval) half := heq.symm ▸ Set.mem_univ 1
  have hle : (1 : ℝ) ≤ (1 : ℝ) / 2 := h1.2
  linarith

/-- The composant of `1 / 2` in `unitInterval` is the entire unit interval. -/
theorem composant_half_unitInterval_eq_univ :
    composant (⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩ : unitInterval) = Set.univ := by
  set h : unitInterval := ⟨(1 : ℝ) / 2, by norm_num, by norm_num⟩
  ext x
  simp only [mem_composant_iff, Set.mem_univ, iff_true]
  rcases le_total x h with hxh | hhx
  · refine ⟨Set.Icc (0 : unitInterval) h,
      ⟨isCompact_Icc, isConnected_Icc unitInterval.nonneg', inferInstance⟩, ?_,
      ⟨unitInterval.nonneg', le_rfl⟩, ⟨unitInterval.nonneg', hxh⟩⟩
    intro huniv
    have h1 : (1 : unitInterval) ∈ Set.Icc (0 : unitInterval) h := huniv ▸ Set.mem_univ 1
    have hle : (1 : ℝ) ≤ (1 : ℝ) / 2 := h1.2
    linarith
  · refine ⟨Set.Icc h (1 : unitInterval),
      ⟨isCompact_Icc, isConnected_Icc unitInterval.le_one', inferInstance⟩, ?_,
      ⟨le_rfl, unitInterval.le_one'⟩, ⟨hhx, unitInterval.le_one'⟩⟩
    intro huniv
    have h0 : (0 : unitInterval) ∈ Set.Icc h (1 : unitInterval) := huniv ▸ Set.mem_univ 0
    have hle : (1 : ℝ) / 2 ≤ (0 : ℝ) := h0.1
    linarith

/-- The endpoint `1` does not belong to the composant of `0` in `unitInterval`. -/
theorem one_notMem_composant_zero_unitInterval :
    (1 : unitInterval) ∉ composant (0 : unitInterval) := by
  rintro ⟨K, hK, hKproper, h0, h1⟩
  exact hKproper (isIrreducibleBetween_unitInterval_zero_one.2.2.2 K hK h0 h1 (Set.subset_univ K))

/-- The two-point subset `{0, 1}` of `ℝ` is not a continuum (it is disconnected). -/
theorem not_isContinuum_pair_zero_one : ¬ IsContinuum ({(0 : ℝ), 1} : Set ℝ) := by
  intro h
  have hpre := h.isPreconnected
  have hsub : ({(0 : ℝ), 1} : Set ℝ) ⊆ Set.Iio (1 / 2 : ℝ) ∪ Set.Ioi (1 / 2 : ℝ) := by
    rintro x (rfl | rfl)
    · left; norm_num
    · right; norm_num
  have hdisj : ({(0 : ℝ), 1} : Set ℝ) ∩ (Set.Iio (1 / 2 : ℝ) ∩ Set.Ioi (1 / 2 : ℝ)) = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioi, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hlt, hgt⟩
    linarith
  rcases (isPreconnected_iff_subset_of_disjoint.mp hpre)
      (Set.Iio (1 / 2 : ℝ)) (Set.Ioi (1 / 2 : ℝ)) isOpen_Iio isOpen_Ioi hsub hdisj with hL | hR
  · have : (1 : ℝ) < 1 / 2 := hL (Set.mem_insert_of_mem 0 rfl)
    linarith
  · have : (1 / 2 : ℝ) < 0 := hR (Set.mem_insert 0 {1})
    linarith

/-- The empty set is not a continuum in any topological space. -/
theorem not_isContinuum_empty {X : Type*} [TopologicalSpace X] :
    ¬ IsContinuum (∅ : Set X) :=
  fun h ↦ Set.not_nonempty_empty h.nonempty

end IntervalWitnesses

end PaperLib.Topology.Continuum
