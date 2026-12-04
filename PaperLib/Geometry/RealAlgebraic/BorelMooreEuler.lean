/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.SingularityTheory.Family
public import PaperLib.Geometry.RealAlgebraic.CyclicOrbitQuotient
public import PaperLib.Geometry.RealAlgebraic.Stereographic

import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Subcomplex
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex

/-!
# Borel–Moore Euler Characteristic and Compact Semialgebraic CW Inclusion–Exclusion

This module defines the constant-coefficient Borel–Moore Euler characteristic
`RealAlgebraic.borelMooreEulerChar` and establishes the foundational locally closed/locally compact
bridge, homeomorphism invariance, CW agreement on compact spaces, and CW inclusion–exclusion for
compact semialgebraic sets:

1. **Locally compact and locally closed subspaces**: equivalence between `IsLocallyClosed s` and
   `LocallyCompactSpace s` inside a locally compact Hausdorff space, plus preservation under
   relatively closed subsets and their complements.
2. **Borel–Moore Euler characteristic**: `RealAlgebraic.borelMooreEulerChar k X` as the alternating
   sum of dimensions of constant-coefficient Borel–Moore homology over a division ring `k`, with
   homeomorphism invariance (`RealAlgebraic.constBorelMooreHomologyIso`,
   `RealAlgebraic.borelMooreEulerChar_eq_of_homeomorph`), empty-space vanishing, and agreement with
   `TauCeti.eulerChar` on compact spaces of finite CW type.
3. **CW inclusion–exclusion for compact semialgebraic sets**: active-vertex restriction
   `RealAlgebraic.activeRestrict` of a precomplex, realization Euler characteristic as an
   alternating face sum, and
   `RealAlgebraic.eulerChar_union_add_inter_of_isCompact_isSemialgebraic`.

## Main declarations

- `RealAlgebraic.isLocallyClosed_iff_locallyCompactSpace`,
  `RealAlgebraic.isLocallyClosed_of_isClosed_preimage_val`,
  `RealAlgebraic.isLocallyClosed_sdiff_of_isClosed_preimage_val`.
- `RealAlgebraic.borelMooreEulerChar`, `RealAlgebraic.borelMooreEulerChar_def`,
  `RealAlgebraic.constBorelMooreHomologyIso`, `RealAlgebraic.constBorelMooreHomologyIso_hom`,
  `RealAlgebraic.constBorelMooreHomologyIso_inv`,
  `RealAlgebraic.borelMooreEulerChar_eq_of_homeomorph`,
  `RealAlgebraic.borelMooreEulerChar_eq_eulerChar`,
  `RealAlgebraic.borelMooreEulerChar_eq_zero_of_isEmpty`.
- `RealAlgebraic.activeRestrict`, `RealAlgebraic.activeRestrict_def`,
  `RealAlgebraic.mem_activeRestrict_iff`, `RealAlgebraic.activeRestrictRealizationHomeomorph`,
  `RealAlgebraic.finite_face_activeRestrict`, `RealAlgebraic.finiteCWType_setOf_support_mem`,
  `RealAlgebraic.eulerChar_setOf_support_mem`,
  `RealAlgebraic.eulerChar_union_add_inter_of_isCompact_isSemialgebraic`.
-/

public section

noncomputable section

open CategoryTheory Limits Set TauCeti TauCeti.SetLike Topology

universe u w

namespace RealAlgebraic

/-! ## 1. Locally Compact and Locally Closed Subspaces -/

section LocallyClosed

/-- In a locally compact Hausdorff space, a subset is locally closed if and only if its
subspace topology is locally compact. -/
theorem isLocallyClosed_iff_locallyCompactSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {s : Set X} :
    IsLocallyClosed s ↔ LocallyCompactSpace s := by
  refine ⟨fun hs ↦ hs.locallyCompactSpace, fun _ ↦ ?_⟩
  rw [isLocallyClosed_iff_isLocallyClosedAt]
  intro x hx
  rw [isLocallyClosedAt_iff_exists_inter_closure_subset]
  obtain ⟨K, hKc, hKnhds⟩ := exists_compact_mem_nhds (⟨x, hx⟩ : s)
  rw [nhds_subtype, Filter.mem_comap] at hKnhds
  obtain ⟨t, ht, htsub⟩ := hKnhds
  obtain ⟨U, hUt, hUopen, hxU⟩ := mem_nhds_iff.mp ht
  have hK'closed : IsClosed (Subtype.val '' K) := (hKc.image continuous_subtype_val).isClosed
  have hUK : U ∩ s ⊆ Subtype.val '' K := fun z ⟨hzU, hzs⟩ ↦ ⟨⟨z, hzs⟩, htsub (hUt hzU), rfl⟩
  refine ⟨U, hUopen.mem_nhds hxU, fun y ⟨hyU, hycl⟩ ↦ ?_⟩
  have hycl' : y ∈ closure (U ∩ s) := by
    rw [mem_closure_iff]
    intro V hVopen hyV
    obtain ⟨w, ⟨hwU, hwV⟩, hws⟩ :=
      mem_closure_iff.mp hycl (U ∩ V) (hUopen.inter hVopen) ⟨hyU, hyV⟩
    exact ⟨w, hwV, hwU, hws⟩
  obtain ⟨z, _, rfl⟩ := hK'closed.closure_subset ((closure_mono hUK) hycl')
  exact z.2

/-- A subset `Z ⊆ A` of a locally closed set `A` that is closed in the subspace topology of `A`
is itself locally closed in the ambient space. -/
theorem isLocallyClosed_of_isClosed_preimage_val {X : Type*} [TopologicalSpace X] {A Z : Set X}
    (hA : IsLocallyClosed A) (hZA : Z ⊆ A) (hZ : IsClosed ((Subtype.val : A → X) ⁻¹' Z)) :
    IsLocallyClosed Z := by
  obtain ⟨F, hF, hFeq⟩ := isClosed_induced_iff.mp hZ
  have hZeq : Z = A ∩ F := by
    ext x
    refine ⟨fun hxZ ↦ ⟨hZA hxZ, ?_⟩, fun ⟨hxA, hxF⟩ ↦ ?_⟩
    · have hmem : (⟨x, hZA hxZ⟩ : A) ∈ (Subtype.val : A → X) ⁻¹' Z := hxZ
      rwa [← hFeq] at hmem
    · have hmem : (⟨x, hxA⟩ : A) ∈ (Subtype.val : A → X) ⁻¹' F := hxF
      rwa [hFeq] at hmem
  rw [hZeq]; exact hA.inter hF.isLocallyClosed

/-- Removing a relatively closed subset from a locally closed set `A` yields a locally closed
set. -/
theorem isLocallyClosed_sdiff_of_isClosed_preimage_val {X : Type*} [TopologicalSpace X]
    {A Z : Set X} (hA : IsLocallyClosed A) (hZ : IsClosed ((Subtype.val : A → X) ⁻¹' Z)) :
    IsLocallyClosed (A \ Z) := by
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp hZ.isOpen_compl
  have hdiff : A \ Z = A ∩ V := by
    ext x
    refine ⟨fun ⟨hxA, hxZ⟩ ↦ ⟨hxA, ?_⟩, fun ⟨hxA, hxV⟩ ↦ ⟨hxA, ?_⟩⟩
    · have hmem : (⟨x, hxA⟩ : A) ∈ ((Subtype.val : A → X) ⁻¹' Z)ᶜ := hxZ
      rwa [← hVeq] at hmem
    · have hmem : (⟨x, hxA⟩ : A) ∈ (Subtype.val : A → X) ⁻¹' V := hxV
      rwa [hVeq] at hmem
  rw [hdiff]; exact hA.inter hV.isLocallyClosed

end LocallyClosed

/-! ## 2. Borel–Moore Euler Characteristic and Basic Invariants -/

section BorelMooreEulerChar

/-- The **Borel–Moore Euler characteristic** of a topological space `X` over a division ring `k`,
defined as the alternating sum $\sum_{i \ge 0} (-1)^i \dim_k H^{\mathrm{BM}}_i(X; k)$ (computed
after lifting `k` and `X` to a common universe). -/
@[expose] noncomputable def borelMooreEulerChar (k : Type u) [DivisionRing k] (X : Type w)
    [TopologicalSpace X] : ℤ :=
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i *
    Module.finrank (ULift.{w, u} k)
      (SingularityTheory.constBorelMooreHomology
        (ModuleCat.of (ULift.{w, u} k) (ULift.{w, u} k))
        (TopCat.of (ULift.{u, w} X)) i)

/-- Definitional unfolding of `RealAlgebraic.borelMooreEulerChar`. -/
theorem borelMooreEulerChar_def (k : Type u) [DivisionRing k] (X : Type w) [TopologicalSpace X] :
    borelMooreEulerChar k X =
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i *
        Module.finrank (ULift.{w, u} k)
          (SingularityTheory.constBorelMooreHomology
            (ModuleCat.of (ULift.{w, u} k) (ULift.{w, u} k))
            (TopCat.of (ULift.{u, w} X)) i) :=
  rfl

private theorem constBorelMooreHomologyMap_congr {R : Type u} [Ring R] (M : ModuleCat.{w} R)
    {X Y : TopCat.{w}} {f g : X ⟶ Y} (hfg : f = g) (hf : IsProperMap f.hom)
    (hg : IsProperMap g.hom) (i : ℕ) :
    SingularityTheory.constBorelMooreHomologyMap M f hf i =
      SingularityTheory.constBorelMooreHomologyMap M g hg i := by
  subst hfg
  rfl

/-- A homeomorphism `e : X ≃ₜ Y` induces an isomorphism on constant-coefficient Borel–Moore
homology in every degree `i`. -/
@[expose] noncomputable def constBorelMooreHomologyIso {R : Type u} [Ring R]
    (M : ModuleCat.{w} R) {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (i : ℕ) :
    SingularityTheory.constBorelMooreHomology M (TopCat.of X) i ≅
      SingularityTheory.constBorelMooreHomology M (TopCat.of Y) i :=
  let f : TopCat.of X ⟶ TopCat.of Y := TopCat.ofHom ⟨e, e.continuous⟩
  let g : TopCat.of Y ⟶ TopCat.of X := TopCat.ofHom ⟨e.symm, e.symm.continuous⟩
  { hom := SingularityTheory.constBorelMooreHomologyMap M f e.isProperMap i
    inv := SingularityTheory.constBorelMooreHomologyMap M g e.symm.isProperMap i
    hom_inv_id := by
      have hcomp : f ≫ g = 𝟙 (TopCat.of X) := by ext x; exact e.symm_apply_apply x
      have hprop : IsProperMap (f ≫ g).hom := by
        rw [TopCat.hom_comp, ContinuousMap.coe_comp]; exact e.symm.isProperMap.comp e.isProperMap
      rw [← SingularityTheory.constBorelMooreHomologyMap_comp M f g e.isProperMap
        e.symm.isProperMap hprop i,
        constBorelMooreHomologyMap_congr M hcomp hprop isProperMap_id i,
        SingularityTheory.constBorelMooreHomologyMap_id]
    inv_hom_id := by
      have hcomp : g ≫ f = 𝟙 (TopCat.of Y) := by ext y; exact e.apply_symm_apply y
      have hprop : IsProperMap (g ≫ f).hom := by
        rw [TopCat.hom_comp, ContinuousMap.coe_comp]; exact e.isProperMap.comp e.symm.isProperMap
      rw [← SingularityTheory.constBorelMooreHomologyMap_comp M g f e.symm.isProperMap
        e.isProperMap hprop i,
        constBorelMooreHomologyMap_congr M hcomp hprop isProperMap_id i,
        SingularityTheory.constBorelMooreHomologyMap_id] }

/-- Forward map of `RealAlgebraic.constBorelMooreHomologyIso`. -/
@[simp]
theorem constBorelMooreHomologyIso_hom {R : Type u} [Ring R]
    (M : ModuleCat.{w} R) {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (i : ℕ) :
    (constBorelMooreHomologyIso M e i).hom =
      SingularityTheory.constBorelMooreHomologyMap M (TopCat.ofHom ⟨e, e.continuous⟩)
        e.isProperMap i :=
  rfl

/-- Inverse map of `RealAlgebraic.constBorelMooreHomologyIso`. -/
@[simp]
theorem constBorelMooreHomologyIso_inv {R : Type u} [Ring R]
    (M : ModuleCat.{w} R) {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (i : ℕ) :
    (constBorelMooreHomologyIso M e i).inv =
      SingularityTheory.constBorelMooreHomologyMap M (TopCat.ofHom ⟨e.symm, e.symm.continuous⟩)
        e.symm.isProperMap i :=
  rfl

/-- Homeomorphic topological spaces have the same Borel–Moore Euler characteristic. -/
theorem borelMooreEulerChar_eq_of_homeomorph (k : Type u) [DivisionRing k]
    {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    borelMooreEulerChar k X = borelMooreEulerChar k Y := by
  rw [borelMooreEulerChar_def, borelMooreEulerChar_def]
  let eLift : ULift.{u, w} X ≃ₜ ULift.{u, w} Y :=
    (Homeomorph.ulift.trans e).trans Homeomorph.ulift.symm
  refine finsum_congr fun i ↦ ?_
  rw [(constBorelMooreHomologyIso (ModuleCat.of (ULift.{w, u} k) (ULift.{w, u} k))
    eLift i).toLinearEquiv.finrank_eq]

private lemma eulerChar_ulift (X : Type w) [TopologicalSpace X] [FiniteCWType X] :
    ∃ _ : FiniteCWType (ULift.{u, w} X), eulerChar (ULift.{u, w} X) = eulerChar X := by
  obtain ⟨Y, _, _, C, _, _, ⟨e⟩⟩ := ‹FiniteCWType X›.exists_homotopyEquiv
  let _ : CWComplex (ULift.up '' C : Set (ULift.{u, w} Y)) :=
    { cell := fun n ↦ ULift.{u, w} (Topology.CWComplex.cell C n)
      map := fun n i ↦
        (Topology.CWComplex.map (C := C) n i.down).trans Equiv.ulift.symm.toPartialEquiv
      source_eq := fun n i ↦ by
        simp [PartialEquiv.trans_source, Topology.CWComplex.source_eq]
      continuousOn := fun n i ↦
        Homeomorph.ulift.symm.continuous.comp_continuousOn
          (Topology.CWComplex.continuousOn (C := C) n i.down)
      continuousOn_symm := fun n i ↦ by
        rw [PartialEquiv.coe_trans_symm, PartialEquiv.trans_target]
        exact (Topology.CWComplex.continuousOn_symm (C := C) n i.down).comp
          Homeomorph.ulift.continuous.continuousOn fun _ hy ↦ hy.2
      pairwiseDisjoint' := by
        rintro ⟨n, ⟨i⟩⟩ - ⟨m, ⟨j⟩⟩ - hne
        simp only [Function.onFun, PartialEquiv.coe_trans, Equiv.toPartialEquiv_apply,
          Equiv.ulift_symm_apply, image_comp]
        have hdisj := Topology.CWComplex.pairwiseDisjoint' (C := C)
          (mem_univ (⟨n, i⟩ : Σ n, Topology.CWComplex.cell C n))
          (mem_univ (⟨m, j⟩ : Σ n, Topology.CWComplex.cell C n)) fun heq ↦ by
            apply hne; cases heq; rfl
        dsimp only [Function.onFun] at hdisj
        exact (disjoint_image_iff ULift.up_injective).2 hdisj
      mapsTo' := fun n i ↦ by
        classical
        obtain ⟨I, hI⟩ := Topology.CWComplex.mapsTo (C := C) n i.down
        refine ⟨fun m ↦ (I m).map Equiv.ulift.symm.toEmbedding, ?_⟩
        simp only [PartialEquiv.coe_trans, Equiv.toPartialEquiv_apply,
          Equiv.ulift_symm_apply, Function.comp_apply]
        intro x hx
        have hxu := hI hx
        simp only [mem_iUnion, mem_image, exists_prop] at hxu ⊢
        obtain ⟨m, hm, j, hj, y, hy, hyx⟩ := hxu
        exact ⟨m, hm, ULift.up j, Finset.mem_map.mpr ⟨j, hj, rfl⟩, y, hy, congrArg ULift.up hyx⟩
      closed' := fun A hAC hA ↦ by
        have hAC' : ULift.up ⁻¹' A ⊆ C := fun x hx ↦ by
          obtain ⟨y, hy, hyx⟩ := hAC hx
          exact ULift.up_injective hyx ▸ hy
        have hcl : IsClosed (ULift.up ⁻¹' A) := by
          refine Topology.CWComplex.closed' (C := C) (ULift.up ⁻¹' A) hAC' fun n j ↦ ?_
          have hpre : ULift.up ⁻¹' A ∩ Topology.CWComplex.map (C := C) n j ''
                Metric.closedBall 0 1 =
              ULift.up ⁻¹' (A ∩
                ((Topology.CWComplex.map (C := C) n j).trans
                  Equiv.ulift.symm.toPartialEquiv) '' Metric.closedBall 0 1) := by
            rw [preimage_inter]
            simp only [PartialEquiv.coe_trans, Equiv.toPartialEquiv_apply,
              Equiv.ulift_symm_apply, image_comp, preimage_image_eq _ ULift.up_injective]
          rw [hpre]
          exact (hA n (ULift.up j)).preimage Homeomorph.ulift.symm.continuous
        exact (Homeomorph.ulift.{u, w} (X := Y)).symm.isClosed_preimage.mp hcl
      union' := by
        ext ⟨z⟩
        simp only [mem_iUnion, mem_image, PartialEquiv.coe_trans, Equiv.toPartialEquiv_apply,
          Equiv.ulift_symm_apply, Function.comp_apply]
        constructor
        · rintro ⟨n, ⟨j⟩, y, hy, hzy⟩
          rw [← Topology.CWComplex.union' (C := C)]
          exact ⟨z, mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨j, y, hy, ULift.up_injective hzy⟩⟩, rfl⟩
        · rintro ⟨w, hw, hzw⟩
          rw [← Topology.CWComplex.union' (C := C)] at hw
          obtain ⟨n, hn⟩ := mem_iUnion.mp hw
          obtain ⟨j, y, hy, hyw⟩ := mem_iUnion.mp hn
          exact ⟨n, ⟨j⟩, y, hy, hzw ▸ congrArg ULift.up hyw⟩ }
  have _ : RelCWComplex.Finite (ULift.up '' C : Set (ULift.{u, w} Y)) :=
    { eventually_isEmpty_cell :=
        (RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C)).mono
          fun _ h ↦ @Equiv.isEmpty _ _ Equiv.ulift h
      finite_cell := fun n ↦
        Equiv.ulift.finite_iff.mpr (RelCWComplex.FiniteType.finite_cell (C := C) n) }
  have _ : T2Space (ULift.{u, w} Y) := Homeomorph.ulift.isEmbedding.t2Space
  let eC : C ≃ₜ (ULift.up '' C : Set (ULift.{u, w} Y)) :=
    { toFun := fun y ↦ ⟨ULift.up y.1, y.1, y.2, rfl⟩
      invFun := fun z ↦ ⟨z.1.down, by
        obtain ⟨y, hy, hyz⟩ := z.2
        exact hyz ▸ hy⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun ⟨⟨_⟩, _⟩ ↦ rfl
      continuous_toFun :=
        (Homeomorph.ulift.symm.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        (Homeomorph.ulift.continuous.comp continuous_subtype_val).subtype_mk fun z ↦ by
          obtain ⟨y, hy, hyz⟩ := z.2
          exact (show y = (Homeomorph.ulift ∘ Subtype.val) z from congrArg ULift.down hyz) ▸ hy }
  let eLift : ContinuousMap.HomotopyEquiv (ULift.{u, w} X) (ULift.up '' C : Set (ULift.{u, w} Y)) :=
    Homeomorph.ulift.toHomotopyEquiv.trans (e.trans eC.toHomotopyEquiv)
  let hfin : FiniteCWType (ULift.{u, w} X) := eLift.finiteCWType
  have h1 : @eulerChar (ULift.{u, w} X) _ hfin =
      cwEulerChar (ULift.up '' C : Set (ULift.{u, w} Y)) :=
    @eulerChar_eq_cwEulerChar (ULift.{u, w} X) _ hfin (ULift.{u, w} Y) _ _
      (ULift.up '' C) _ _ eLift
  have h2 : eulerChar X = cwEulerChar C := eulerChar_eq_cwEulerChar e
  refine ⟨hfin, ?_⟩
  rw [h1, h2, cwEulerChar_def, cwEulerChar_def]
  refine finsum_congr fun n ↦ ?_
  change (-1 : ℤ) ^ n * ↑(Nat.card (ULift.{u, w} (Topology.CWComplex.cell C n))) =
    (-1 : ℤ) ^ n * ↑(Nat.card (Topology.CWComplex.cell C n))
  rw [Nat.card_congr (Equiv.ulift : ULift.{u, w} (Topology.CWComplex.cell C n) ≃ _)]

/-- On a compact space of finite CW type, `borelMooreEulerChar k X` agrees with the CW Euler
characteristic `TauCeti.eulerChar X`. -/
theorem borelMooreEulerChar_eq_eulerChar (k : Type u) [DivisionRing k] (X : Type w)
    [TopologicalSpace X] [CompactSpace X] [FiniteCWType X] :
    borelMooreEulerChar k X = eulerChar X := by
  obtain ⟨hfin, heq⟩ := eulerChar_ulift.{u, w} X
  let _ : FiniteCWType (ULift.{u, w} X) := hfin
  have _ : CompactSpace (ULift.{u, w} X) := Homeomorph.ulift.symm.compactSpace
  rw [borelMooreEulerChar_def, ← heq,
    eulerChar_eq_finsum_finrank_singularHomology (ULift.{u, w} X) (ULift.{w, u} k)]
  refine finsum_congr fun i ↦ ?_
  rw [(SingularityTheory.singularHomologyIsoConstBorelMooreHomology
    (ModuleCat.of (ULift.{w, u} k) (ULift.{w, u} k))
    (TopCat.of (ULift.{u, w} X)) i).toLinearEquiv.finrank_eq]

/-- An empty topological space has Borel–Moore Euler characteristic `0`. -/
theorem borelMooreEulerChar_eq_zero_of_isEmpty (k : Type u) [DivisionRing k] (X : Type w)
    [TopologicalSpace X] [IsEmpty X] :
    borelMooreEulerChar k X = 0 := by
  have _ : Finite X := Finite.of_subsingleton
  rw [borelMooreEulerChar_eq_eulerChar k X, eulerChar_of_discreteTopology, Nat.card_of_isEmpty,
    Nat.cast_zero]

end BorelMooreEulerChar

/-! ## 3. Precomplex Restriction and Compact Semialgebraic Inclusion–Exclusion -/

section CWInclusionExclusion

/-- Restriction of a precomplex `P : PreAbstractSimplicialComplex ι` to an
`AbstractSimplicialComplex` on the active vertices `{v : ι // ({v} : Finset ι) ∈ P}`. -/
@[expose] def activeRestrict {ι : Type*} (P : PreAbstractSimplicialComplex ι) :
    AbstractSimplicialComplex {v : ι // ({v} : Finset ι) ∈ P} where
  faces := {σ | σ.map (Function.Embedding.subtype _) ∈ P}
  isRelLowerSet_faces := by
    intro σ hσ
    refine ⟨?_, fun τ hτσ hτne ↦ ?_⟩
    · obtain ⟨y, hy⟩ := (P.isRelLowerSet_faces hσ).1
      obtain ⟨v, hv, _⟩ := Finset.mem_map.mp hy
      exact ⟨v, hv⟩
    · exact (P.isRelLowerSet_faces hσ).2 (Finset.map_subset_map.mpr hτσ)
        (Finset.Nonempty.map hτne)
  singleton_mem v := by
    change ({v} : Finset {v : ι // ({v} : Finset ι) ∈ P}).map
      (Function.Embedding.subtype _) ∈ P
    rw [Finset.map_singleton, Function.Embedding.coe_subtype]
    exact v.2

/-- Explicit defining set of faces of `RealAlgebraic.activeRestrict`. -/
theorem activeRestrict_def {ι : Type*} (P : PreAbstractSimplicialComplex ι) :
    (activeRestrict P).faces =
      {σ : Finset {v : ι // ({v} : Finset ι) ∈ P} |
        σ.map (Function.Embedding.subtype _) ∈ P} :=
  rfl

/-- Membership characterization for `RealAlgebraic.activeRestrict P`. -/
@[simp]
theorem mem_activeRestrict_iff {ι : Type*} (P : PreAbstractSimplicialComplex ι)
    (σ : Finset {v : ι // ({v} : Finset ι) ∈ P}) :
    σ ∈ activeRestrict P ↔ σ.map (Function.Embedding.subtype _) ∈ P :=
  Iff.rfl

private theorem map_activeRestrict_eq {ι : Type*} [DecidableEq ι]
    (P : PreAbstractSimplicialComplex ι) :
    (activeRestrict P).toPreAbstractSimplicialComplex.map
      (Function.Embedding.subtype (fun v : ι ↦ ({v} : Finset ι) ∈ P)) = P := by
  classical
  refine SetLike.ext fun τ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  refine ⟨fun ⟨σ, hσ, hστ⟩ ↦ ?_, fun hτ ↦ ?_⟩
  · have hσ' : σ.map (Function.Embedding.subtype _) ∈ P := hσ
    rw [Finset.map_eq_image] at hσ'
    exact hστ ▸ hσ'
  · have hmem : ∀ v ∈ τ, ({v} : Finset ι) ∈ P := fun v hv ↦
      PreAbstractSimplicialComplex.singleton_mem_of_mem hτ hv
    refine ⟨τ.subtype (fun v ↦ ({v} : Finset ι) ∈ P), ?_, ?_⟩
    · change (τ.subtype _).map (Function.Embedding.subtype _) ∈ P
      simpa only [Finset.subtype_map_of_mem hmem] using hτ
    · simpa [Finset.map_eq_image] using Finset.subtype_map_of_mem hmem

/-- The geometric realization of the active restriction `activeRestrict P` is canonically
homeomorphic to the polyhedron `{x : Realization K | x.1.support ∈ P}` whenever
`P ≤ K.toPreAbstractSimplicialComplex`. -/
noncomputable def activeRestrictRealizationHomeomorph {ι : Type*}
    (K : AbstractSimplicialComplex ι) {P : PreAbstractSimplicialComplex ι}
    (hP : P ≤ K.toPreAbstractSimplicialComplex) :
    AbstractSimplicialComplex.Realization (activeRestrict P) ≃ₜ
      {x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P} := by
  classical
  exact (activeRestrict P).toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph
    (Function.Embedding.subtype (fun v : ι ↦ ({v} : Finset ι) ∈ P))
    (map_activeRestrict_eq P) rfl hP

/-- When `K` has finitely many faces and `P ≤ K.toPreAbstractSimplicialComplex`,
`activeRestrict P` also has finitely many faces. -/
theorem finite_face_activeRestrict {ι : Type*} {K : AbstractSimplicialComplex ι}
    [Finite (Face K)] {P : PreAbstractSimplicialComplex ι}
    (hP : P ≤ K.toPreAbstractSimplicialComplex) :
    Finite (Face (activeRestrict P)) := by
  refine Finite.of_injective
    (fun τ : Face (activeRestrict P) ↦
      (⟨τ.1.map (Function.Embedding.subtype _), hP τ.2⟩ : Face K))
    fun τ₁ τ₂ h ↦ Subtype.ext (Finset.map_injective (Function.Embedding.subtype _)
      (congrArg Subtype.val h))

/-- When `K` has finitely many faces and `P ≤ K.toPreAbstractSimplicialComplex`, the polyhedron
`{x : Realization K | x.1.support ∈ P}` has `FiniteCWType`. -/
theorem finiteCWType_setOf_support_mem {ι : Type w} (K : AbstractSimplicialComplex ι)
    [Finite (Face K)] {P : PreAbstractSimplicialComplex ι}
    (hP : P ≤ K.toPreAbstractSimplicialComplex) :
    FiniteCWType ↥{x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P} := by
  have _ : Finite (Face (activeRestrict P)) :=
    finite_face_activeRestrict hP
  let e := activeRestrictRealizationHomeomorph K hP
  have _ : FiniteCWType (AbstractSimplicialComplex.Realization (activeRestrict P)) :=
    inferInstance
  exact e.symm.finiteCWType

private def faceActiveRestrictEquiv {ι : Type*} (K : AbstractSimplicialComplex ι)
    {P : PreAbstractSimplicialComplex ι} (hP : P ≤ K.toPreAbstractSimplicialComplex) :
    Face (activeRestrict P) ≃
      {σ : Face K // σ.1 ∈ P} := by
  classical
  let f : Face (activeRestrict P) →
      {σ : Face K // σ.1 ∈ P} :=
    fun τ ↦ ⟨⟨τ.1.map (Function.Embedding.subtype _), hP τ.2⟩, τ.2⟩
  refine Equiv.ofBijective f ⟨fun τ₁ τ₂ h ↦ Subtype.ext ?_, fun σ ↦ ?_⟩
  · exact Finset.map_injective (Function.Embedding.subtype _)
      (congrArg (fun z : {σ : Face K // σ.1 ∈ P} ↦ z.1.1) h)
  · have hmem : ∀ v ∈ σ.1.1, ({v} : Finset ι) ∈ P := fun v hv ↦
      PreAbstractSimplicialComplex.singleton_mem_of_mem σ.2 hv
    let τ : Finset {v : ι // ({v} : Finset ι) ∈ P} :=
      σ.1.1.subtype (fun v ↦ ({v} : Finset ι) ∈ P)
    have hmap : τ.map (Function.Embedding.subtype _) = σ.1.1 :=
      Finset.subtype_map_of_mem hmem
    refine ⟨⟨τ, ?_⟩, Subtype.ext (Subtype.ext hmap)⟩
    rw [mem_activeRestrict_iff, hmap]
    exact σ.2

/-- The CW Euler characteristic of the polyhedron `{x : Realization K | x.1.support ∈ P}` equals
the alternating face sum $\sum_{\sigma \in P} (-1)^{|\sigma| + 1}$. -/
theorem eulerChar_setOf_support_mem {ι : Type w} (K : AbstractSimplicialComplex ι)
    [Finite (Face K)] {P : PreAbstractSimplicialComplex ι}
    (hP : P ≤ K.toPreAbstractSimplicialComplex) :
    let _ : FiniteCWType ↥{x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P} :=
      finiteCWType_setOf_support_mem K hP
    eulerChar ↥{x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P} =
      ∑ᶠ σ : {σ : Face K // σ.1 ∈ P}, (-1 : ℤ) ^ (σ.1.1.card + 1) := by
  classical
  intro _
  have _ : Finite (Face (activeRestrict P)) :=
    finite_face_activeRestrict hP
  have _ := Fintype.ofFinite (Face (activeRestrict P))
  have _ := Fintype.ofFinite {σ : Face K // σ.1 ∈ P}
  rw [AbstractSimplicialComplex.eulerChar_eq_finsum_of_homeomorph (activeRestrict P)
    (activeRestrictRealizationHomeomorph K hP), finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine Fintype.sum_equiv (faceActiveRestrictEquiv K hP) _ _ fun τ ↦ ?_
  change (-1 : ℤ) ^ (τ.1.card + 1) =
    (-1 : ℤ) ^ ((τ.1.map (Function.Embedding.subtype _)).card + 1)
  rw [Finset.card_map]

private lemma exists_realization_support_eq {ι : Type*} (K : AbstractSimplicialComplex ι)
    (σ : Face K) :
    ∃ x : AbstractSimplicialComplex.Realization K, x.1.support = σ.1 := by
  classical
  have hne : σ.1.Nonempty := K.isRelLowerSet_faces.prop_of_mem σ.2
  have hcard_pos : (0 : ℝ) < σ.1.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  let x : ι →₀ ℝ := Finsupp.onFinset σ.1 (fun v ↦ if v ∈ σ.1 then (σ.1.card : ℝ)⁻¹ else 0)
    fun v hv ↦ by by_cases hvs : v ∈ σ.1 <;> [exact hvs; simp [hvs] at hv]
  have hx_supp : x.support = σ.1 := by
    ext v
    simp only [x, Finsupp.mem_support_iff, Finsupp.onFinset_apply, ne_eq, ite_eq_right_iff,
      inv_eq_zero]
    exact ⟨fun h ↦ by_contra fun hn ↦ h (by simp [hn]), fun hv h0 ↦ hcard_pos.ne' (h0 hv)⟩
  have hx_nonneg : ∀ v, 0 ≤ x v := fun v ↦ by
    simp only [x, Finsupp.onFinset_apply]; split_ifs <;> positivity
  have hx_sum : x.sum (fun _ r ↦ r) = 1 := by
    rw [Finsupp.sum_of_support_subset x hx_supp.subset _ fun _ _ ↦ rfl]
    calc ∑ v ∈ σ.1, x v = ∑ _v ∈ σ.1, (σ.1.card : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun v hv ↦ by simp [x, hv]
      _ = (σ.1.card : ℝ) * (σ.1.card : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := mul_inv_cancel₀ hcard_pos.ne'
  have hx_mem : x ∈ (AbstractSimplicialComplex.standardGeometricComplex K).space := by
    rw [AbstractSimplicialComplex.mem_realization_iff]
    refine ⟨σ.1, σ.2, ?_⟩
    rw [Finset.coe_image, AbstractSimplicialComplex.mem_standardSimplex_iff]
    exact ⟨hx_nonneg, hx_sum, hx_supp.subset⟩
  exact ⟨⟨x, hx_mem⟩, hx_supp⟩

private def homeoSubtypePreimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set Y} (Φ : X ≃ₜ S) (A : Set X) {U : Set Y} (hUS : U ⊆ S)
    (hiff : ∀ x : X, (Φ x : Y) ∈ U ↔ x ∈ A) :
    ↥A ≃ₜ ↥U where
  toFun x := ⟨(Φ x.1 : Y), (hiff x.1).mpr x.2⟩
  invFun y := ⟨Φ.symm ⟨y.1, hUS y.2⟩, (hiff _).mp <| by
    have heq : (Φ (Φ.symm ⟨y.1, hUS y.2⟩) : Y) = y.1 :=
      congrArg Subtype.val (Φ.apply_symm_apply ⟨y.1, hUS y.2⟩)
    rw [heq]; exact y.2⟩
  left_inv x := Subtype.ext (Φ.symm_apply_apply x.1)
  right_inv y := Subtype.ext
    (congrArg (Subtype.val : ↥S → Y) (Φ.apply_symm_apply ⟨y.1, hUS y.2⟩))
  continuous_toFun :=
    (continuous_subtype_val.comp (Φ.continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (Φ.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

private lemma sum_filter_face_eq {ι : Type*} {K : AbstractSimplicialComplex ι}
    [Fintype (Face K)]
    (p : Face K → Prop) [DecidablePred p] :
    (∑ᶠ σ : {σ : Face K // p σ}, (-1 : ℤ) ^ (σ.1.1.card + 1)) =
      ∑ σ ∈ Finset.univ.filter p, (-1 : ℤ) ^ (σ.1.card + 1) := by
  rw [finsum_eq_sum_of_fintype]
  exact (Finset.sum_subtype (Finset.univ.filter p) (fun _ ↦ by simp)
    (fun σ ↦ (-1 : ℤ) ^ (σ.1.card + 1))).symm

/-- **Inclusion–exclusion for the CW Euler characteristic of compact semialgebraic sets**:
for compact semialgebraic `S₁, S₂ ⊆ Fin n → ℝ`,
`eulerChar ↥(S₁ ∪ S₂) + eulerChar ↥(S₁ ∩ S₂) = eulerChar S₁ + eulerChar S₂`. -/
theorem eulerChar_union_add_inter_of_isCompact_isSemialgebraic {n : ℕ}
    {S₁ S₂ : Set (Fin n → ℝ)} (h1comp : IsCompact S₁) (h1sa : IsSemialgebraic S₁)
    (h2comp : IsCompact S₂) (h2sa : IsSemialgebraic S₂) :
    let _ : FiniteCWType ↥(S₁ ∪ S₂) :=
      finiteCWType_of_isCompact_isSemialgebraic (h1comp.union h2comp) (h1sa.union h2sa)
    let _ : FiniteCWType ↥(S₁ ∩ S₂) :=
      finiteCWType_of_isCompact_isSemialgebraic
        (h1comp.of_isClosed_subset (h1comp.isClosed.inter h2comp.isClosed) inter_subset_left)
        (h1sa.inter h2sa)
    let _ : FiniteCWType S₁ := finiteCWType_of_isCompact_isSemialgebraic h1comp h1sa
    let _ : FiniteCWType S₂ := finiteCWType_of_isCompact_isSemialgebraic h2comp h2sa
    eulerChar ↥(S₁ ∪ S₂) + eulerChar ↥(S₁ ∩ S₂) = eulerChar S₁ + eulerChar S₂ := by
  classical
  intro _ _ _ _
  let S : Set (Fin n → ℝ) := S₁ ∪ S₂
  let T : Fin 2 → Set (Fin n → ℝ) := ![S₁, S₂]
  have hTsub : ∀ j, T j ⊆ S := Fin.cases subset_union_left fun j ↦ by
    have hj : j = 0 := Fin.eq_zero j; subst hj; exact subset_union_right
  have hTclosed : ∀ j, IsClosed (T j) := Fin.cases h1comp.isClosed fun j ↦ by
    have hj : j = 0 := Fin.eq_zero j; subst hj; exact h2comp.isClosed
  have hTsa : ∀ j, IsSemialgebraic (T j) := Fin.cases h1sa fun j ↦ by
    have hj : j = 0 := Fin.eq_zero j; subst hj; exact h2sa
  obtain ⟨m, K, Φ, P, hPle, hPiff⟩ :=
    AlgebraicGeometry.exists_triangulation_compact_semialgebraic
      (h1comp.union h2comp) (h1sa.union h2sa) hTsub hTclosed hTsa
  let P₀ := P 0
  let P₁ := P 1
  have hP01 : P₀ ⊓ P₁ ≤ K.toPreAbstractSimplicialComplex :=
    (inf_le_left : P₀ ⊓ P₁ ≤ P₀).trans (hPle 0)
  let e₁ := homeoSubtypePreimage Φ {x | x.1.support ∈ P₀} subset_union_left (fun x ↦ hPiff 0 x)
  let e₂ := homeoSubtypePreimage Φ {x | x.1.support ∈ P₁} subset_union_right (fun x ↦ hPiff 1 x)
  let e12 := homeoSubtypePreimage Φ {x | x.1.support ∈ P₀ ⊓ P₁} (U := S₁ ∩ S₂)
    (inter_subset_left.trans subset_union_left) fun x ↦ by
    simp only [mem_inter_iff, mem_ofPred_eq, PreAbstractSimplicialComplex.mem_inf, P₀, P₁]
    exact and_congr (hPiff 0 x) (hPiff 1 x)
  have _ : FiniteCWType ↥{x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P₀} :=
    finiteCWType_setOf_support_mem K (hPle 0)
  have _ : FiniteCWType ↥{x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P₁} :=
    finiteCWType_setOf_support_mem K (hPle 1)
  have _ : FiniteCWType ↥{x : AbstractSimplicialComplex.Realization K | x.1.support ∈ P₀ ⊓ P₁} :=
    finiteCWType_setOf_support_mem K hP01
  have hS : eulerChar S = ∑ᶠ σ : Face K, (-1 : ℤ) ^ (σ.1.card + 1) :=
    AbstractSimplicialComplex.eulerChar_eq_finsum_of_homeomorph K Φ
  have hS₁ : eulerChar S₁ =
      ∑ᶠ σ : {σ : Face K // σ.1 ∈ P₀}, (-1 : ℤ) ^ (σ.1.1.card + 1) := by
    rw [e₁.symm.eulerChar_eq, eulerChar_setOf_support_mem K (hPle 0)]
  have hS₂ : eulerChar S₂ =
      ∑ᶠ σ : {σ : Face K // σ.1 ∈ P₁}, (-1 : ℤ) ^ (σ.1.1.card + 1) := by
    rw [e₂.symm.eulerChar_eq, eulerChar_setOf_support_mem K (hPle 1)]
  have hS12 : eulerChar ↥(S₁ ∩ S₂) =
      ∑ᶠ σ : {σ : Face K // σ.1 ∈ P₀ ⊓ P₁},
        (-1 : ℤ) ^ (σ.1.1.card + 1) := by
    rw [e12.symm.eulerChar_eq, eulerChar_setOf_support_mem K hP01]
  have hcover : ∀ σ : Face K, σ.1 ∈ P₀ ∨ σ.1 ∈ P₁ := fun σ ↦ by
    obtain ⟨x, hx⟩ := exists_realization_support_eq K σ
    rcases (Φ x).2 with hx1 | hx2
    · exact Or.inl (hx ▸ (hPiff 0 x).mp hx1)
    · exact Or.inr (hx ▸ (hPiff 1 x).mp hx2)
  let s₀ : Finset (Face K) :=
    Finset.univ.filter (fun σ : Face K ↦ σ.1 ∈ P₀)
  let s₁ : Finset (Face K) :=
    Finset.univ.filter (fun σ : Face K ↦ σ.1 ∈ P₁)
  have hunion : s₀ ∪ s₁ = Finset.univ := by ext σ; simpa [s₀, s₁] using hcover σ
  have hinter : s₀ ∩ s₁ =
      Finset.univ.filter (fun σ : Face K ↦ σ.1 ∈ P₀ ⊓ P₁) := by
    ext σ; simp [s₀, s₁, PreAbstractSimplicialComplex.mem_inf]
  have h_ie_fin := Finset.sum_union_inter (s₁ := s₀) (s₂ := s₁)
    (f := fun σ : Face K ↦ (-1 : ℤ) ^ (σ.1.card + 1))
  rw [hunion, hinter] at h_ie_fin
  rw [show eulerChar ↥(S₁ ∪ S₂) = eulerChar S from rfl, hS, hS12, hS₁, hS₂,
    finsum_eq_sum_of_fintype,
    sum_filter_face_eq (fun σ : Face K ↦ σ.1 ∈ P₀),
    sum_filter_face_eq (fun σ : Face K ↦ σ.1 ∈ P₁),
    sum_filter_face_eq (fun σ : Face K ↦ σ.1 ∈ P₀ ⊓ P₁)]
  exact h_ie_fin

end CWInclusionExclusion

end RealAlgebraic

end
