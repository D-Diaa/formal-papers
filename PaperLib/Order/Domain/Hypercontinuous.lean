/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Domain.Quasicontinuous
public import PaperLib.Order.Frame.Point
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Order.ScottTopology

import PaperLib.Order.Domain.Quasialgebraic
import PaperLib.Topology.Order.SoberMonotoneConvergence
import Mathlib.Data.Finset.Image
import Mathlib.Order.Zorn

/-!
# Hypercontinuous Lattices and Stone Duality for Quasicontinuous Spectra

This module develops the theory of hypercontinuous complete lattices in the sense of Gierz,
Hofmann, Keimel, Lawson, Mislove, and Scott, together with Stone duality characterizing
hypercontinuous spatial frames via quasicontinuous localic spectra and spatiality of algebraic
frames. All results are proved unconditionally under standard Lean axioms.

Specifically, we formalize:
- the upper-topology way-below relation `Order.UpperWayBelow` ($x \ll_{\mathrm{up}} y$, defined by
  $y \in \mathrm{int}_{\upsilon}({\uparrow}x)$), its finite-lower-closure complement
  characterization (`Order.upperWayBelow_iff_exists_finset`), order and Scott-way-below bridges
  (`Order.UpperWayBelow.le`, `Order.UpperWayBelow.wayBelow`), monotonicity, join stability, and
  order-isomorphism invariance (`OrderIso.upperWayBelow_iff`);
- the typeclass `Order.IsHypercontinuousLattice` of hypercontinuous complete lattices, its
  unfolding characterization (`Order.isHypercontinuousLattice_iff`), order-isomorphism invariance
  (`OrderIso.isHypercontinuousLattice_iff`), and continuity bridge
  (`Order.IsHypercontinuousLattice.toIsContinuousPreorder`);
- the finite-upper-set sandwiching characterization of `Order.UpperWayBelow` in the open-set
  frame `TopologicalSpace.Opens X` of a $T_0$ space (`TopologicalSpace.Opens.upperWayBelow_iff`);
- the sober-space and Stone-duality theorems
  (`Order.isHypercontinuousLattice_opens_iff_of_quasiSober`,
  `Order.IsHypercontinuousLattice.isQuasicontinuousPreorder_pt`,
  `Order.isHypercontinuousLattice_iff_isQuasicontinuousPreorder_pt`) characterizing hypercontinuous
  spatial frames via quasicontinuity of `Locale.PT L` and coincidence of the hull-kernel and
  Scott topologies;
- spatiality of algebraic frames (`Order.isSpatial_of_isCompactlyGenerated`);
- hypercontinuity of finite complete lattices (`Order.isHypercontinuousLattice_of_finite`) and
  examples on `Bool`, `Fin 3`, `Locale.PT Bool`, and `Locale.PT (Fin 3)`.

## Main definitions

- `Order.UpperWayBelow`: the upper-topology way-below relation `y ∈ interior[upper L] (Ici x)`.
- `Order.IsHypercontinuousLattice`: typeclass of complete lattices in which every element is the
  supremum of all elements upper-topology way-below it.

## Main results

- `Order.upperWayBelow_iff_exists_finset`, `Order.UpperWayBelow.le`,
  `Order.UpperWayBelow.wayBelow`, `Order.UpperWayBelow.mono`, `Order.bot_upperWayBelow`,
  `Order.UpperWayBelow.sup_left`, `OrderIso.upperWayBelow_iff`: finite-lower-closure
  characterization and basic API for `Order.UpperWayBelow`.
- `Order.isHypercontinuousLattice_iff`, `Order.IsHypercontinuousLattice.toIsContinuousPreorder`,
  `OrderIso.isHypercontinuousLattice_iff`: characterization, continuity, and order-isomorphism
  invariance for hypercontinuous complete lattices.
- `TopologicalSpace.Opens.upperWayBelow_iff`,
  `Order.isHypercontinuousLattice_opens_iff_of_quasiSober`,
  `Order.IsHypercontinuousLattice.isQuasicontinuousPreorder_pt`,
  `Order.isHypercontinuousLattice_iff_isQuasicontinuousPreorder_pt`: open-set frame
  characterization and Stone duality with quasicontinuous spectra.
- `Order.isSpatial_of_isCompactlyGenerated`: spatiality of compactly generated frames.
- `Order.isHypercontinuousLattice_of_finite`, `Order.isHypercontinuousLattice_bool`,
  `Order.isHypercontinuousLattice_fin_three`, `Order.isQuasicontinuousPreorder_pt_bool`,
  `Order.isQuasicontinuousPreorder_pt_fin_three`: hypercontinuity of finite complete lattices and
  examples on finite frames and their localic spectra.

## References

* [G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove, and D. S. Scott,
  *A Compendium of Continuous Lattices*][GierzEtAl1980] (1980), Springer-Verlag,
  DOI 10.1007/978-3-642-67678-9, ISBN 3-540-10111-X, MR614752.
* [G. Gierz and J. D. Lawson, *Generalized continuous and hypercontinuous lattices*][gierz1981],
  Rocky Mountain J. Math. 11 (1981), no. 2, 271–296, DOI 10.1216/rmj-1981-11-2-271.
* [J. Goubault-Larrecq, *Non-Hausdorff Topology and Domain Theory*][goubault_larrecq_2013]
  (2013), Cambridge University Press, DOI 10.1017/cbo9781139524438.
* [J. Picado and A. Pultr, *Frames and Locales*][picado2011frames] (2011), Birkhäuser Basel,
  DOI 10.1007/978-3-0348-0154-6, ISBN 978-3-0348-0153-9.

## Tags

domain theory, hypercontinuous lattice, upper topology, quasicontinuous poset, Stone duality,
algebraic frame
-/

public section

open Filter Set TopologicalSpace Topology

namespace Order

section UpperWayBelow

variable {L : Type*} [Preorder L]

/-- The *upper-topology way-below* relation `UpperWayBelow x y` ($x \ll_{\mathrm{up}} y$) on a
preorder `L`: `y` lies in the interior of `Set.Ici x` with respect to the upper topology
`Topology.upper L`. -/
@[expose] def UpperWayBelow (x y : L) : Prop :=
  y ∈ @interior L (Topology.upper L) (Set.Ici x)

/-- Unfolding equation for `Order.UpperWayBelow`. -/
theorem upperWayBelow_def (x y : L) :
    UpperWayBelow x y = (y ∈ @interior L (Topology.upper L) (Set.Ici x)) :=
  rfl

/-- Characterization of `Order.UpperWayBelow`. -/
theorem upperWayBelow_iff {x y : L} :
    UpperWayBelow x y ↔ y ∈ @interior L (Topology.upper L) (Set.Ici x) :=
  Iff.rfl

/-- `UpperWayBelow x y` holds if and only if there is a finite subset `F : Finset L` such that
`y ∉ lowerClosure (F : Set L)` and `(lowerClosure (F : Set L))ᶜ ⊆ Set.Ici x`. -/
theorem upperWayBelow_iff_exists_finset {x y : L} :
    UpperWayBelow x y ↔
      ∃ F : Finset L,
        y ∉ (lowerClosure (F : Set L) : Set L) ∧
          (lowerClosure (F : Set L) : Set L)ᶜ ⊆ Set.Ici x := by
  let : TopologicalSpace L := Topology.upper L
  have : Topology.IsUpper L := ⟨rfl⟩
  rw [upperWayBelow_iff, mem_interior_iff_mem_nhds,
    (Topology.IsUpper.isTopologicalBasis (α := L)).mem_nhds_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨U, ⟨t, htfin, rfl⟩, hyU, hUsub⟩
    exact ⟨htfin.toFinset, by simpa [htfin.coe_toFinset] using hyU,
      by simpa [htfin.coe_toFinset] using hUsub⟩
  · rintro ⟨F, hyF, hFsub⟩
    exact ⟨(lowerClosure (F : Set L) : Set L)ᶜ, ⟨(F : Set L), F.finite_toSet, rfl⟩, hyF, hFsub⟩

/-- If `UpperWayBelow x y`, then `x ≤ y`. -/
theorem UpperWayBelow.le {x y : L} (h : UpperWayBelow x y) : x ≤ y :=
  @interior_subset L (Topology.upper L) (Set.Ici x) y h

private lemma exists_mem_finset_upperBounds_of_subset_lowerClosure {D : Set L} (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) (F : Finset L)
    (hDsub : D ⊆ (lowerClosure (F : Set L) : Set L)) :
    ∃ f ∈ F, ∀ d ∈ D, d ≤ f := by
  classical
  by_contra! hall
  have hall' : ∀ f : F, ∃ d ∈ D, ¬ (d ≤ f.1) := fun f ↦ hall f.1 f.2
  choose g hgD hgf using hall'
  have hex : ∀ S : Finset F, ∃ d ∈ D, ∀ f ∈ S, ¬ (d ≤ f.1) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨d₀, hd₀⟩ := hDne
      exact ⟨d₀, hd₀, by simp⟩
    | @insert a S' _ ih =>
      obtain ⟨d₁, hd₁D, hd₁S'⟩ := ih
      obtain ⟨d₂, hd₂D, h12, h22⟩ := hDdir d₁ hd₁D (g a) (hgD a)
      refine ⟨d₂, hd₂D, fun f hf ↦ ?_⟩
      rw [Finset.mem_insert] at hf
      rcases hf with rfl | hfS'
      · exact fun hle ↦ hgf f (h22.trans hle)
      · exact fun hle ↦ hd₁S' f hfS' (h12.trans hle)
  obtain ⟨d, hdD, hdnot⟩ := hex F.attach
  obtain ⟨f, hfF, hdf⟩ := mem_lowerClosure.mp (hDsub hdD)
  exact hdnot ⟨f, hfF⟩ (Finset.mem_attach F ⟨f, hfF⟩) hdf

/-- Every upper-topology way-below relation implies the ordinary Scott way-below relation:
`UpperWayBelow x y → WayBelow x y`. -/
theorem UpperWayBelow.wayBelow {x y : L} (h : UpperWayBelow x y) : WayBelow x y := by
  obtain ⟨F, hyF, hFsub⟩ := upperWayBelow_iff_exists_finset.mp h
  rw [wayBelow_iff]
  intro D u hDne hDdir hlub hyu
  by_contra! hno
  have hDsub : D ⊆ (lowerClosure (F : Set L) : Set L) := fun d hdD ↦ by
    by_contra hdF
    exact hno d hdD (hFsub hdF)
  obtain ⟨f, hfF, hfb⟩ := exists_mem_finset_upperBounds_of_subset_lowerClosure hDne hDdir F hDsub
  exact hyF (mem_lowerClosure.mpr ⟨f, hfF, hyu.trans (hlub.2 hfb)⟩)

/-- `UpperWayBelow` is antitone in its first argument and monotone in its second argument. -/
theorem UpperWayBelow.mono {x' x y y' : L} (hx : x' ≤ x) (hxy : UpperWayBelow x y) (hy : y ≤ y') :
    UpperWayBelow x' y' := by
  obtain ⟨F, hyF, hFsub⟩ := upperWayBelow_iff_exists_finset.mp hxy
  exact upperWayBelow_iff_exists_finset.mpr
    ⟨F, fun hy'F ↦ hyF ((lowerClosure (F : Set L)).lower hy hy'F),
      hFsub.trans (Set.Ici_subset_Ici.mpr hx)⟩

/-- In a preorder with bottom `⊥`, `UpperWayBelow ⊥ x` holds for every `x`. -/
theorem bot_upperWayBelow [OrderBot L] (x : L) : UpperWayBelow ⊥ x := by
  rw [upperWayBelow_iff, Set.Ici_bot]
  let : TopologicalSpace L := Topology.upper L
  simp

/-- In a join-semilattice, `UpperWayBelow` is preserved under binary joins in the left argument. -/
theorem UpperWayBelow.sup_left {L : Type*} [SemilatticeSup L] {x₁ x₂ y : L}
    (h₁ : UpperWayBelow x₁ y) (h₂ : UpperWayBelow x₂ y) : UpperWayBelow (x₁ ⊔ x₂) y := by
  rw [upperWayBelow_iff, ← Set.Ici_inter_Ici]
  let : TopologicalSpace L := Topology.upper L
  rw [interior_inter]
  exact ⟨h₁, h₂⟩

private lemma lowerClosure_orderIso_image {M : Type*} [Preorder M] (e : L ≃o M) (s : Set L) :
    (lowerClosure (e '' s) : Set M) = e '' (lowerClosure s : Set L) := by
  ext y
  simp only [SetLike.mem_coe, mem_lowerClosure, mem_image]
  constructor
  · rintro ⟨_, ⟨a, has, rfl⟩, hya⟩
    exact ⟨e.symm y, ⟨a, has, e.symm_apply_le.mpr hya⟩, e.apply_symm_apply y⟩
  · rintro ⟨x, ⟨a, has, hxa⟩, rfl⟩
    exact ⟨e a, ⟨a, has, rfl⟩, e.monotone hxa⟩

private lemma upperWayBelow_map {M : Type*} [Preorder M] (e : L ≃o M) {x y : L}
    (h : UpperWayBelow x y) : UpperWayBelow (e x) (e y) := by
  classical
  obtain ⟨F, hyF, hFsub⟩ := upperWayBelow_iff_exists_finset.mp h
  let G : Finset M := F.image e
  have hGcoe : (G : Set M) = e '' (F : Set L) := by ext; simp [G]
  refine upperWayBelow_iff_exists_finset.mpr ⟨G, ?_, ?_⟩
  · rw [hGcoe, lowerClosure_orderIso_image]
    rintro ⟨z, hzF, hezy⟩
    exact hyF (e.injective hezy ▸ hzF)
  · rw [hGcoe, lowerClosure_orderIso_image]
    intro w hw
    exact e.le_symm_apply.mp (hFsub fun hmem ↦ hw ⟨e.symm w, hmem, e.apply_symm_apply w⟩)

/-- Order isomorphisms preserve and reflect `Order.UpperWayBelow`. -/
theorem _root_.OrderIso.upperWayBelow_iff {M : Type*} [Preorder M] (e : L ≃o M) {x y : L} :
    UpperWayBelow (e x) (e y) ↔ UpperWayBelow x y :=
  ⟨fun h ↦ by simpa using upperWayBelow_map e.symm h, upperWayBelow_map e⟩

/-- In a finite preorder, every element is upper-way-below itself. -/
theorem upperWayBelow_self_of_finite [Finite L] (y : L) : UpperWayBelow y y := by
  have hfin : ({x : L | ¬ y ≤ x}).Finite := Set.toFinite _
  refine upperWayBelow_iff_exists_finset.mpr ⟨hfin.toFinset, ?_, ?_⟩
  · rw [hfin.coe_toFinset]
    intro hy
    obtain ⟨x, hx, hyx⟩ := mem_lowerClosure.mp hy
    exact absurd hyx hx
  · rw [hfin.coe_toFinset]
    intro z hz
    by_contra hyz
    exact hz (mem_lowerClosure.mpr ⟨z, hyz, le_rfl⟩)

end UpperWayBelow

section HypercontinuousLattice

/-- A complete lattice `L` is *hypercontinuous* if every element `y : L` is the supremum of all
elements `x : L` with `UpperWayBelow x y`. -/
class IsHypercontinuousLattice (L : Type*) [CompleteLattice L] : Prop where
  /-- Every element equals the supremum of all elements upper-way-below it. -/
  eq_sSup_upperWayBelow : ∀ y : L, y = sSup {x : L | UpperWayBelow x y}

/-- Unfolding characterization of `Order.IsHypercontinuousLattice`. -/
theorem isHypercontinuousLattice_iff {L : Type*} [CompleteLattice L] :
    IsHypercontinuousLattice L ↔ ∀ y : L, y = sSup {x : L | UpperWayBelow x y} :=
  ⟨fun h ↦ h.eq_sSup_upperWayBelow, fun h ↦ ⟨h⟩⟩

/-- Every hypercontinuous complete lattice is a continuous complete lattice. -/
theorem IsHypercontinuousLattice.toIsContinuousPreorder {L : Type*} [CompleteLattice L]
    (h : IsHypercontinuousLattice L) : IsContinuousPreorder L where
  nonempty_wayBelow x := ⟨⊥, (bot_upperWayBelow x).wayBelow⟩
  directedOn_wayBelow x _ hy₁ _ hy₂ := ⟨_, hy₁.sup_left hy₂, le_sup_left, le_sup_right⟩
  isLUB_wayBelow x := by
    refine ⟨fun _ hyx ↦ hyx.le, fun b hb ↦ ?_⟩
    rw [h.eq_sSup_upperWayBelow x]
    exact sSup_le fun y hyx ↦ hb hyx.wayBelow

private lemma isHypercontinuousLattice_of_orderIso {L M : Type*} [CompleteLattice L]
    [CompleteLattice M] (e : L ≃o M) (h : IsHypercontinuousLattice L) :
    IsHypercontinuousLattice M where
  eq_sSup_upperWayBelow y := by
    have hmap := congrArg e (h.eq_sSup_upperWayBelow (e.symm y))
    rw [e.apply_symm_apply, map_sSup] at hmap
    refine hmap.trans (congrArg sSup (Set.ext fun z ↦ ?_))
    simp only [mem_image, mem_ofPred_eq]
    refine ⟨?_, fun hz ↦ ⟨e.symm z, e.symm.upperWayBelow_iff.mpr hz, e.apply_symm_apply z⟩⟩
    rintro ⟨x, hx, rfl⟩
    rwa [← e.upperWayBelow_iff, e.apply_symm_apply] at hx

/-- Hypercontinuity of complete lattices is invariant under order isomorphism. -/
theorem _root_.OrderIso.isHypercontinuousLattice_iff {L M : Type*} [CompleteLattice L]
    [CompleteLattice M] (e : L ≃o M) :
    IsHypercontinuousLattice L ↔ IsHypercontinuousLattice M :=
  ⟨isHypercontinuousLattice_of_orderIso e, isHypercontinuousLattice_of_orderIso e.symm⟩

/-- Every finite complete lattice is hypercontinuous. -/
theorem isHypercontinuousLattice_of_finite {L : Type*} [CompleteLattice L] [Finite L] :
    IsHypercontinuousLattice L where
  eq_sSup_upperWayBelow y :=
    le_antisymm (le_sSup (upperWayBelow_self_of_finite y)) (sSup_le fun _ hx ↦ hx.le)

end HypercontinuousLattice

section StoneDuality

private lemma isUpperSet_scott_univ {P : Type*} [Preorder P] {U : Set P}
    (hU : IsOpen[Topology.scott P Set.univ] U) : IsUpperSet U := by
  let : TopologicalSpace P := Topology.scott P Set.univ
  have : Topology.IsScott P Set.univ := ⟨rfl⟩
  exact Topology.IsScott.isUpperSet_of_isOpen (D := Set.univ) hU

private lemma dirSupInacc_scott_univ {P : Type*} [Preorder P] {U : Set P}
    (hU : IsOpen[Topology.scott P Set.univ] U) : DirSupInacc U := by
  let : TopologicalSpace P := Topology.scott P Set.univ
  have : Topology.IsScott P Set.univ := ⟨rfl⟩
  exact dirSupInaccOn_univ.mp
    ((Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)).mp hU).2

private lemma mem_interior_scott_upperClosure {P : Type*} [PartialOrder P]
    [IsDirectedComplete P] [IsQuasicontinuous P] {F : Finset P} {x : P}
    (hFx : SetWayBelow (F : Set P) {x}) :
    x ∈ @interior P (Topology.scott P Set.univ) (upperClosure (F : Set P) : Set P) := by
  let : TopologicalSpace P := Topology.scott P Set.univ
  have : Topology.IsScott P Set.univ := ⟨rfl⟩
  exact Topology.IsScott.mem_interior_upperClosure_of_setWayBelow hFx

/-- In the open-set frame `TopologicalSpace.Opens X` of a $T_0$ topological space `X`,
`UpperWayBelow U V` holds if and only if there exists a finite subset `F : Finset X` such that
`(F : Set X) ⊆ (V : Set X)` and `(U : Set X)` is contained in the upper closure of `F` with
respect to `specializationOrder X`. -/
theorem _root_.TopologicalSpace.Opens.upperWayBelow_iff {X : Type*} [TopologicalSpace X] [T0Space X]
    {U V : TopologicalSpace.Opens X} :
    UpperWayBelow U V ↔
      ∃ F : Finset X,
        (F : Set X) ⊆ (V : Set X) ∧
          (U : Set X) ⊆
            (@upperClosure X (specializationOrder X).toPreorder (F : Set X) : Set X) := by
  classical
  let : Preorder X := (specializationOrder X).toPreorder
  rw [upperWayBelow_iff_exists_finset]
  constructor
  · rintro ⟨ℱ, hVℱ, hℱsub⟩
    have hex : ∀ W : ℱ, ∃ x : X, x ∈ (V : Set X) ∧ x ∉ (W.1 : Set X) := fun W ↦ by
      have hnotle : ¬ (V ≤ W.1) := fun hVW ↦ hVℱ (mem_lowerClosure.mpr ⟨W.1, W.2, hVW⟩)
      rw [← SetLike.coe_subset_coe, Set.not_subset] at hnotle
      exact hnotle
    choose f hfV hfW using hex
    let F : Finset X := ℱ.attach.image f
    refine ⟨F, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨W, _, rfl⟩ := hx
      exact hfV W
    · intro u huU
      by_contra huF
      have hex_open : ∀ x : F, ∃ O : TopologicalSpace.Opens X,
          x.1 ∈ (O : Set X) ∧ u ∉ (O : Set X) := by
        rintro ⟨x, hxF⟩
        have hx_not_le : ¬ (x ≤ u) := fun hxu ↦ huF (mem_upperClosure.mpr ⟨x, hxF, hxu⟩)
        change ¬ (u ⤳ x) at hx_not_le
        rw [specializes_iff_forall_open] at hx_not_le
        push Not at hx_not_le
        obtain ⟨G, hGo, hxG, huG⟩ := hx_not_le
        exact ⟨⟨G, hGo⟩, hxG, huG⟩
      choose g hg_mem hg_not using hex_open
      let O : TopologicalSpace.Opens X := ⨆ x : F, g x
      have huO : u ∉ (O : Set X) := by
        simp only [O, TopologicalSpace.Opens.coe_iSup, mem_iUnion, not_exists]
        exact fun x ↦ hg_not x
      have hOℱ : O ∉ (lowerClosure (ℱ : Set (TopologicalSpace.Opens X)) :
          Set (TopologicalSpace.Opens X)) := by
        intro hOmem
        obtain ⟨W, hWℱ, hOW⟩ := mem_lowerClosure.mp hOmem
        have hfmemF : f ⟨W, hWℱ⟩ ∈ F :=
          Finset.mem_image.mpr ⟨⟨W, hWℱ⟩, Finset.mem_attach _ _, rfl⟩
        have hfinO : f ⟨W, hWℱ⟩ ∈ (O : Set X) := by
          simp only [O, TopologicalSpace.Opens.coe_iSup, mem_iUnion]
          exact ⟨⟨f ⟨W, hWℱ⟩, hfmemF⟩, hg_mem _⟩
        exact hfW ⟨W, hWℱ⟩ (hOW hfinO)
      exact huO ((hℱsub hOℱ) huU)
  · rintro ⟨F, hFV, hUF⟩
    let ℱ : Finset (TopologicalSpace.Opens X) :=
      F.image fun x ↦ ⟨(closure ({x} : Set X))ᶜ, isClosed_closure.isOpen_compl⟩
    refine ⟨ℱ, ?_, ?_⟩
    · intro hVmem
      obtain ⟨W, hWℱ, hVW⟩ := mem_lowerClosure.mp hVmem
      rw [Finset.mem_coe, Finset.mem_image] at hWℱ
      obtain ⟨x, hxF, rfl⟩ := hWℱ
      exact hVW (hFV hxF) (subset_closure (mem_singleton x))
    · intro O hOℱ u huU
      obtain ⟨x, hxF, hxu⟩ := mem_upperClosure.mp (hUF huU)
      have hnotle : ¬ (O ≤ ⟨(closure ({x} : Set X))ᶜ, isClosed_closure.isOpen_compl⟩) := fun hle ↦
        hOℱ (mem_lowerClosure.mpr ⟨⟨(closure ({x} : Set X))ᶜ, isClosed_closure.isOpen_compl⟩,
          Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hxF, rfl⟩), hle⟩)
      rw [← SetLike.coe_subset_coe, TopologicalSpace.Opens.coe_mk, Set.not_subset] at hnotle
      obtain ⟨z, hzO, hzcl⟩ := hnotle
      dsimp only [TopologicalSpace.Opens.coe_mk] at hzcl
      rw [mem_compl_iff, Classical.not_not, closure_singleton_eq_Iic] at hzcl
      exact O.isOpen.stableUnderGeneralization ((mem_Iic.mp hzcl).trans hxu) hzO

private lemma exists_mem_subset_isScottOpen_of_filtered_finite
    {P : Type*} [PartialOrder P] [IsDirectedComplete P]
    {𝒲 : Set (Set P)} (h𝒲ne : 𝒲.Nonempty) (h𝒲fin : ∀ F ∈ 𝒲, F.Finite)
    (h𝒲filt : ∀ F₁ ∈ 𝒲, ∀ F₂ ∈ 𝒲, ∃ F₃ ∈ 𝒲,
      F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P))
    {x : P} (h𝒲inter : (⋂ F ∈ 𝒲, (upperClosure F : Set P)) ⊆ Set.Ici x)
    {W : Set P} (hW : IsOpen[Topology.scott P Set.univ] W) (hxW : x ∈ W) :
    ∃ F ∈ 𝒲, F ⊆ W := by
  classical
  by_contra! hall
  let ℱ : Set (Set P) := (fun F : Set P ↦ F \ W) '' 𝒲
  have hℱne : ℱ.Nonempty := h𝒲ne.image _
  have hℱfin : ∀ G ∈ ℱ, G.Finite := by
    rintro _ ⟨F, hF, rfl⟩
    exact (h𝒲fin F hF).sdiff
  have hℱelem : ∀ G ∈ ℱ, G.Nonempty := by
    rintro _ ⟨F, hF, rfl⟩
    exact sdiff_nonempty.mpr (hall F hF)
  have hℱfilt : ∀ G₁ ∈ ℱ, ∀ G₂ ∈ ℱ, ∃ G₃ ∈ ℱ,
      G₃ ⊆ (upperClosure G₁ : Set P) ∩ (upperClosure G₂ : Set P) := by
    rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
    obtain ⟨F₃, hF₃, h₁₂⟩ := h𝒲filt F₁ hF₁ F₂ hF₂
    refine ⟨F₃ \ W, ⟨F₃, hF₃, rfl⟩, fun z hz ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨b, hbF₁, hba⟩ := mem_upperClosure.mp (h₁₂ hz.1).1
      exact mem_upperClosure.mpr
        ⟨b, ⟨hbF₁, fun hbW ↦ hz.2 (isUpperSet_scott_univ hW hba hbW)⟩, hba⟩
    · obtain ⟨b, hbF₂, hba⟩ := mem_upperClosure.mp (h₁₂ hz.1).2
      exact mem_upperClosure.mpr
        ⟨b, ⟨hbF₂, fun hbW ↦ hz.2 (isUpperSet_scott_univ hW hba hbW)⟩, hba⟩
  obtain ⟨D, hDne, hDdir, hDsub, hDinter⟩ :=
    exists_directedOn_of_filtered_finite hℱne hℱfin hℱfilt hℱelem
  let u := directedSup D hDne hDdir
  have hlub := isLUB_directedSup hDne hDdir
  have huIci : u ∈ Set.Ici x := by
    refine h𝒲inter (mem_iInter₂.mpr fun F hF ↦ ?_)
    obtain ⟨d, hdD, hdG⟩ := hDinter (F \ W) ⟨F, hF, rfl⟩
    obtain ⟨w, hw, hwd⟩ := mem_upperClosure.mp hdG
    exact mem_upperClosure.mpr ⟨w, hw.1, hwd.trans (hlub.1 hdD)⟩
  obtain ⟨d, hdD, hdW⟩ :=
    dirSupInacc_scott_univ hW hDne hDdir hlub (isUpperSet_scott_univ hW huIci hxW)
  have hmem := hDsub hdD
  rw [mem_sUnion] at hmem
  obtain ⟨_, ⟨F, _, rfl⟩, hdG⟩ := hmem
  exact hdG.2 hdW

private lemma exists_finset_subset_isScottOpen_of_isQuasicontinuous
    {P : Type*} [PartialOrder P] [IsDirectedComplete P] [IsQuasicontinuous P]
    {W : Set P} (hW : IsOpen[Topology.scott P Set.univ] W) {x : P} (hxW : x ∈ W) :
    ∃ F : Finset P, F.Nonempty ∧ SetWayBelow (F : Set P) {x} ∧
      (upperClosure (F : Set P) : Set P) ⊆ W := by
  classical
  obtain ⟨𝒲, h𝒲ne, h𝒲prop, h𝒲filt, h𝒲inter⟩ := IsQuasicontinuous.exists_filtered_finite x
  obtain ⟨F, hF𝒲, hFW⟩ := exists_mem_subset_isScottOpen_of_filtered_finite
    h𝒲ne (fun F hF ↦ (h𝒲prop F hF).2.1) h𝒲filt h𝒲inter hW hxW
  obtain ⟨hFne, hFfin, hFx⟩ := h𝒲prop F hF𝒲
  exact ⟨hFfin.toFinset, by simpa [hFfin.coe_toFinset] using hFne,
    by simpa [hFfin.coe_toFinset] using hFx,
    upperClosure_min (by simpa [hFfin.coe_toFinset] using hFW) (isUpperSet_scott_univ hW)⟩

/-- For a sober topological space `X` (`[QuasiSober X] [T0Space X]`), the open-set frame
`TopologicalSpace.Opens X` is hypercontinuous if and only if `X` is a quasicontinuous dcpo in
its specialization order and carries the Scott topology. -/
theorem isHypercontinuousLattice_opens_iff_of_quasiSober {X : Type*}
    [instTop : TopologicalSpace X] [QuasiSober X] [T0Space X] :
    IsHypercontinuousLattice (TopologicalSpace.Opens X) ↔
      @IsQuasicontinuous X (specializationOrder X).toPreorder ∧
        instTop = @Topology.scott X Set.univ (specializationOrder X).toPreorder := by
  classical
  let poX : PartialOrder X := specializationOrder X
  have hdc : @Order.IsDirectedComplete X poX.toPreorder := Topology.quasiSober_isDirectedComplete
  rw [isHypercontinuousLattice_iff]
  constructor
  · intro hhyp
    -- Step 1: Build the approximating family `ℱ p` of finite sets sandwiched by opens.
    let ℱ : X → Set (Finset X) := fun p ↦
      {F : Finset X | ∃ U U' : TopologicalSpace.Opens X,
        p ∈ (U' : Set X) ∧ (F : Set X) ⊆ (U : Set X) ∧
          (U' : Set X) ⊆ (@upperClosure X poX.toPreorder (F : Set X) : Set X)}
    have hℱ_swb : ∀ {p : X} {F : Finset X}, F ∈ ℱ p →
        F.Nonempty ∧ @SetWayBelow X poX.toPreorder (F : Set X) {p} := by
      rintro p F ⟨_, U', hpU', _, hU'F⟩
      obtain ⟨f, hfF, _⟩ := mem_upperClosure.mp (hU'F hpU')
      refine ⟨⟨f, hfF⟩, ?_⟩
      rw [@setWayBelow_iff X poX.toPreorder]
      intro D u hDne hDdir hlub hpu
      have hU'scott := U'.isOpen.isScottOpen_of_quasiSober
      have huU' : u ∈ (U' : Set X) := by
        obtain ⟨_, hmem, hpu'⟩ := mem_upperClosure.mp hpu
        rw [mem_singleton_iff] at hmem
        subst hmem
        exact isUpperSet_scott_univ hU'scott hpu' hpU'
      have hU'inacc : @DirSupInacc X poX.toPreorder (U' : Set X) :=
        @dirSupInacc_scott_univ X poX.toPreorder (U' : Set X) hU'scott
      obtain ⟨d, hdD, hdU'⟩ := hU'inacc hDne hDdir hlub huU'
      exact ⟨d, hdD, hU'F hdU'⟩
    -- Step 2: Verify `ℱ p` is nonempty, filtered, and intersects to `Ici p`.
    have hℱ_ne : ∀ p : X, (ℱ p).Nonempty := fun p ↦ by
      have hpTop : p ∈ (⊤ : TopologicalSpace.Opens X) := trivial
      rw [hhyp ⊤, TopologicalSpace.Opens.mem_sSup] at hpTop
      obtain ⟨U', hU'Top, hpU'⟩ := hpTop
      obtain ⟨F, hFTop, hU'F⟩ := TopologicalSpace.Opens.upperWayBelow_iff.mp hU'Top
      exact ⟨F, ⊤, U', hpU', hFTop, hU'F⟩
    have hℱ_dir : ∀ p : X, DirectedOn
        (fun F G : Finset X ↦ (G : Set X) ⊆ (@upperClosure X poX.toPreorder (F : Set X) : Set X))
        (ℱ p) := by
      rintro p F₁ ⟨_, U₁', hpU₁', _, hU₁'F₁⟩ F₂ ⟨_, U₂', hpU₂', _, hU₂'F₂⟩
      let U₃ : TopologicalSpace.Opens X := U₁' ⊓ U₂'
      have hpU₃ : p ∈ U₃ := ⟨hpU₁', hpU₂'⟩
      rw [hhyp U₃, TopologicalSpace.Opens.mem_sSup] at hpU₃
      obtain ⟨U₃', hU₃'wb, hpU₃'⟩ := hpU₃
      obtain ⟨F₃, hF₃U₃, hU₃'F₃⟩ := TopologicalSpace.Opens.upperWayBelow_iff.mp hU₃'wb
      exact ⟨F₃, ⟨U₃, U₃', hpU₃', hF₃U₃, hU₃'F₃⟩,
        fun z hzF₃ ↦ hU₁'F₁ (hF₃U₃ hzF₃).1, fun z hzF₃ ↦ hU₂'F₂ (hF₃U₃ hzF₃).2⟩
    have hℱ_inter : ∀ p : X,
        (⋂ F ∈ ℱ p, (@upperClosure X poX.toPreorder (F : Set X) : Set X)) =
          @Set.Ici X poX.toPreorder p := by
      intro p
      refine Subset.antisymm (fun z hz ↦ ?_) (fun z hpz ↦ ?_)
      · rw [mem_iInter₂] at hz
        change z ⤳ p
        rw [specializes_iff_forall_open]
        intro W hWo hpW
        let V : TopologicalSpace.Opens X := ⟨W, hWo⟩
        have hpV : p ∈ V := hpW
        rw [hhyp V, TopologicalSpace.Opens.mem_sSup] at hpV
        obtain ⟨U', hU'V, hpU'⟩ := hpV
        obtain ⟨F, hFV, hU'F⟩ := TopologicalSpace.Opens.upperWayBelow_iff.mp hU'V
        obtain ⟨f, hfF, hfz⟩ := mem_upperClosure.mp (hz F ⟨V, U', hpU', hFV, hU'F⟩)
        exact hWo.stableUnderGeneralization hfz (hFV hfF)
      · rw [mem_iInter₂]
        rintro F ⟨_, U', hpU', _, hU'F⟩
        exact (@upperClosure X poX.toPreorder (F : Set X)).upper hpz (hU'F hpU')
    let 𝒲 : X → Set (Set X) := fun p ↦ (fun F : Finset X ↦ (F : Set X)) '' ℱ p
    have h𝒲_filt : ∀ p : X, ∀ G₁ ∈ 𝒲 p, ∀ G₂ ∈ 𝒲 p, ∃ G₃ ∈ 𝒲 p,
        G₃ ⊆ (@upperClosure X poX.toPreorder G₁ : Set X) ∩
          (@upperClosure X poX.toPreorder G₂ : Set X) := by
      rintro p _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
      obtain ⟨F₃, hF₃, h₁₃, h₂₃⟩ := hℱ_dir p F₁ hF₁ F₂ hF₂
      exact ⟨(F₃ : Set X), ⟨F₃, hF₃, rfl⟩, fun z hz ↦ ⟨h₁₃ hz, h₂₃ hz⟩⟩
    have h𝒲_inter : ∀ p : X,
        (⋂ G ∈ 𝒲 p, (@upperClosure X poX.toPreorder G : Set X)) ⊆ @Set.Ici X poX.toPreorder p := by
      intro p z hz
      simp only [𝒲, mem_iInter, forall_mem_image] at hz
      rw [← hℱ_inter p, mem_iInter₂]
      exact hz
    -- Step 3: Show every Scott-open set is open via Rudin's lemma, and establish quasicontinuity.
    have hscott : instTop = @Topology.scott X Set.univ (specializationOrder X).toPreorder := by
      refine TopologicalSpace.ext_iff.mpr fun W ↦
        ⟨fun hW ↦ hW.isScottOpen_of_quasiSober, fun hW ↦ ?_⟩
      rw [@isOpen_iff_mem_nhds X instTop]
      intro p hpW
      obtain ⟨_, ⟨F, hF, rfl⟩, hFW⟩ :=
        @exists_mem_subset_isScottOpen_of_filtered_finite X poX hdc (𝒲 p)
          ((hℱ_ne p).image _) (by rintro _ ⟨F, _, rfl⟩; exact F.finite_toSet)
          (h𝒲_filt p) p (h𝒲_inter p) W hW hpW
      obtain ⟨_, U', hpU', _, hU'F⟩ := hF
      exact (@mem_nhds_iff X instTop p W).mpr
        ⟨(U' : Set X), hU'F.trans (@upperClosure_min X poX.toPreorder _ _ hFW
          (isUpperSet_scott_univ hW)), U'.isOpen, hpU'⟩
    have hqc : @IsQuasicontinuous X poX.toPreorder :=
      @IsQuasicontinuous.mk X poX.toPreorder fun p ↦ by
        refine ⟨𝒲 p, (hℱ_ne p).image _, ?_, h𝒲_filt p, h𝒲_inter p⟩
        rintro _ ⟨F, hF, rfl⟩
        obtain ⟨hFne, hFwb⟩ := hℱ_swb hF
        exact ⟨Finset.coe_nonempty.mpr hFne, F.finite_toSet, hFwb⟩
    exact ⟨hqc, hscott⟩
  · -- Step 4: Conversely, quasicontinuity plus the Scott topology implies hypercontinuity.
    rintro ⟨hqc, hscott⟩ V
    refine le_antisymm ?_ (sSup_le fun _ hU ↦ hU.le)
    intro p hpV
    obtain ⟨G, _, hGp, hGV⟩ :=
      @exists_finset_subset_isScottOpen_of_isQuasicontinuous X poX hdc hqc (V : Set X)
        V.isOpen.isScottOpen_of_quasiSober p hpV
    have hopen_sc := @isOpen_interior X
      (@Topology.scott X Set.univ (specializationOrder X).toPreorder)
      (@upperClosure X poX.toPreorder (G : Set X) : Set X)
    let U : TopologicalSpace.Opens X :=
      ⟨@interior X (@Topology.scott X Set.univ (specializationOrder X).toPreorder)
        (@upperClosure X poX.toPreorder (G : Set X) : Set X),
        (TopologicalSpace.ext_iff.mp hscott _).mpr hopen_sc⟩
    have hUV : UpperWayBelow U V :=
      TopologicalSpace.Opens.upperWayBelow_iff.mpr
        ⟨G, (@subset_upperClosure X poX.toPreorder (G : Set X)).trans hGV,
          @interior_subset X (@Topology.scott X Set.univ (specializationOrder X).toPreorder) _⟩
    exact TopologicalSpace.Opens.mem_sSup.mpr
      ⟨U, hUV, @mem_interior_scott_upperClosure X poX hdc hqc G p hGp⟩

/-- If `L` is a hypercontinuous spatial frame, then its localic spectrum `Locale.PT L` is a
quasicontinuous dcpo in its specialization order. -/
theorem IsHypercontinuousLattice.isQuasicontinuousPreorder_pt {L : Type*} [Order.Frame L]
    [Order.IsSpatial L] (h : IsHypercontinuousLattice L) :
    @IsQuasicontinuous (Locale.PT L) (specializationOrder (Locale.PT L)).toPreorder :=
  (isHypercontinuousLattice_opens_iff_of_quasiSober.mp
    ((Locale.spatialOpenOrderIso L).isHypercontinuousLattice_iff.mp h)).1

/-- **Stone Duality for Hypercontinuous Frames**: a spatial frame `L` is hypercontinuous if and
only if its localic spectrum `Locale.PT L` is a quasicontinuous dcpo in its specialization order
and carries the Scott topology. -/
theorem isHypercontinuousLattice_iff_isQuasicontinuousPreorder_pt {L : Type*} [Order.Frame L]
    [Order.IsSpatial L] :
    IsHypercontinuousLattice L ↔
      @IsQuasicontinuous (Locale.PT L) (specializationOrder (Locale.PT L)).toPreorder ∧
        (inferInstance : TopologicalSpace (Locale.PT L)) =
          @Topology.scott (Locale.PT L) Set.univ
            (specializationOrder (Locale.PT L)).toPreorder := by
  rw [(Locale.spatialOpenOrderIso L).isHypercontinuousLattice_iff]
  exact isHypercontinuousLattice_opens_iff_of_quasiSober

end StoneDuality

section AlgebraicFrameSpectrum

/-- Every compactly generated (algebraic) frame is spatial. -/
theorem isSpatial_of_isCompactlyGenerated {L : Type*} [Order.Frame L] [IsCompactlyGenerated L] :
    Order.IsSpatial L where
  exists_pt_of_not_le {u v} huv := by
    -- Step 1: Isolate a compact element `k ≤ u` with `¬ k ≤ v`.
    have hex_k : ∃ k : L, IsCompactElement k ∧ k ≤ u ∧ ¬ (k ≤ v) := by
      by_contra! hall
      exact huv (sSup_compact_le_eq u ▸ sSup_le fun k ⟨hkc, hku⟩ ↦ hall k hkc hku)
    obtain ⟨k, hkc, hku, hkv⟩ := hex_k
    -- Step 2: Apply Zorn's lemma to `{a | v ≤ a ∧ ¬ k ≤ a}` to obtain a maximal element `p`.
    let S : Set L := {a : L | v ≤ a ∧ ¬ (k ≤ a)}
    have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ ub ∈ S, ∀ z ∈ C, z ≤ ub := by
      intro C hCS hCchain y hyC
      refine ⟨sSup C, ⟨(hCS hyC).1.trans (le_sSup hyC), fun hkC ↦ ?_⟩, fun _ hzC ↦ le_sSup hzC⟩
      obtain ⟨z, hzC, hkz⟩ :=
        (isCompactElement_iff_le_of_directed_sSup_le k).mp hkc C ⟨y, hyC⟩ hCchain.directedOn hkC
      exact (hCS hzC).2 hkz
    obtain ⟨p, _, hpmax⟩ := zorn_le_nonempty₀ S hchain v ⟨le_rfl, hkv⟩
    -- Step 3: Show `p` is meet-prime via frame distributivity, yielding a separating point.
    have hp_prime : InfPrime p := by
      refine ⟨fun htop ↦ hpmax.prop.2 (le_top.trans (htop le_top)), fun x y hxy ↦ ?_⟩
      by_contra! hnot
      have hkx : k ≤ p ⊔ x := by
        by_contra hkx
        exact hnot.1 (le_sup_right.trans
          (hpmax.le_of_ge ⟨hpmax.prop.1.trans le_sup_left, hkx⟩ le_sup_left))
      have hky : k ≤ p ⊔ y := by
        by_contra hky
        exact hnot.2 (le_sup_right.trans
          (hpmax.le_of_ge ⟨hpmax.prop.1.trans le_sup_left, hky⟩ le_sup_left))
      exact hpmax.prop.2
        ((le_inf hkx hky).trans ((sup_inf_left p x y).symm.trans (sup_eq_left.mpr hxy)).le)
    exact ⟨Locale.PT.ofInfPrime hp_prime,
      (Locale.PT.ofInfPrime_apply hp_prime u).mpr fun hup ↦ hpmax.prop.2 (hku.trans hup),
      fun hvp ↦ (Locale.PT.ofInfPrime_apply hp_prime v).mp hvp hpmax.prop.1⟩

end AlgebraicFrameSpectrum

section Witnesses

/-- Non-vacuity witness: `Bool` is a hypercontinuous complete lattice. -/
theorem isHypercontinuousLattice_bool : IsHypercontinuousLattice Bool where
  eq_sSup_upperWayBelow y := by
    cases y
    · exact le_antisymm (le_sSup (bot_upperWayBelow false)) (sSup_le fun _ hx ↦ hx.le)
    · have htrue : UpperWayBelow true true := by
        refine upperWayBelow_iff_exists_finset.mpr ⟨{false}, by simp, fun x hx ↦ ?_⟩
        cases x
        · exact absurd (mem_lowerClosure.mpr
            ⟨false, Finset.mem_coe.mpr (Finset.mem_singleton_self false),
              (le_rfl : false ≤ false)⟩) hx
        · exact (le_rfl : true ≤ true)
      exact le_antisymm (le_sSup htrue) (sSup_le fun _ _ ↦ le_top)

/-- Non-vacuity witness: the three-element chain `Fin 3` is a hypercontinuous complete lattice. -/
theorem isHypercontinuousLattice_fin_three : IsHypercontinuousLattice (Fin 3) where
  eq_sSup_upperWayBelow y := by
    have hyy : UpperWayBelow y y := by
      fin_cases y
      · exact bot_upperWayBelow (0 : Fin 3)
      · refine upperWayBelow_iff_exists_finset.mpr ⟨{0}, by simp [lowerClosure], fun x hx ↦ ?_⟩
        simp only [Finset.coe_singleton, lowerClosure_singleton, mem_compl_iff] at hx
        change ¬ (x.1 ≤ 0) at hx
        change 1 ≤ x.1
        omega
      · refine upperWayBelow_iff_exists_finset.mpr ⟨{1}, by simp [lowerClosure], fun x hx ↦ ?_⟩
        simp only [Finset.coe_singleton, lowerClosure_singleton, mem_compl_iff] at hx
        change ¬ (x.1 ≤ 1) at hx
        change 2 ≤ x.1
        omega
    exact le_antisymm (le_sSup hyy) (sSup_le fun _ hx ↦ hx.le)

/-- Non-vacuity witness: the localic spectrum `Locale.PT Bool` is a quasicontinuous preorder. -/
theorem isQuasicontinuousPreorder_pt_bool :
    @IsQuasicontinuous (Locale.PT Bool) (specializationOrder (Locale.PT Bool)).toPreorder :=
  have : Order.IsSpatial Bool := isSpatial_of_isCompactlyGenerated
  isHypercontinuousLattice_bool.isQuasicontinuousPreorder_pt

/-- Non-vacuity witness: the localic spectrum `Locale.PT (Fin 3)` is a quasicontinuous preorder. -/
theorem isQuasicontinuousPreorder_pt_fin_three :
    @IsQuasicontinuous (Locale.PT (Fin 3))
      (specializationOrder (Locale.PT (Fin 3))).toPreorder :=
  have : Order.IsSpatial (Fin 3) := isSpatial_of_isCompactlyGenerated
  isHypercontinuousLattice_fin_three.isQuasicontinuousPreorder_pt

end Witnesses

end Order
