/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import TauCeti.Topology.OpenPartialHomeomorph.MulAction

import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Equivariant Open Partial Homeomorphisms, Box Extensions, and Coordinate Zero-Slices

This module develops the equivariance, invariant-restriction maximality, box-target extension,
open-and-closed ball cover, and zero-slice subtype chart APIs for `OpenPartialHomeomorph` under
standard Lean axioms, extending the topological chart foundations in
`TauCeti.Topology.OpenPartialHomeomorph.MulAction`, `TauCeti.Topology.OpenPartialHomeomorph.Box`,
`TauCeti.Topology.OpenPartialHomeomorph.ClosedBall`, and
`TauCeti.Topology.OpenPartialHomeomorph.Constructions`.

First, `PaperLib.OpenPartialHomeomorph.IsEquivariant` packages source invariance together with
scalar intertwining on `source` for any scalar carrier `M`, closed under identity, open-set
restrictions, homeomorphism embeddings, inversion, composition, and `EqOnSource` equivalence. For
a finite monoid `G` acting continuously, we establish the universal maximality, fixed-point
characterization, idempotence, source monotonicity, and equivariance of
`OpenPartialHomeomorph.restrInvariant`.

Second, we provide geometric chart operations: openness of the tangential factor of a box target
`u ×ˢ ball 0 r`, radial postcomposition `PaperLib.OpenPartialHomeomorph.boxExtend` stretching
`u ×ˢ ball 0 r` onto `u ×ˢ univ` while fixing the zero slice, simultaneous open-ball covering and
closed-ball neighbourhood refinement for compact subsets of a chart source, and
`PaperLib.OpenPartialHomeomorph.subtypeZeroSlice` specializing
`OpenPartialHomeomorph.subtypeCoord` to subsets cut out by vanishing second coordinate.

## Main definitions

* `PaperLib.OpenPartialHomeomorph.IsEquivariant`: source invariance and scalar intertwining on
  `source`.
* `PaperLib.OpenPartialHomeomorph.boxExtend`: radial extension of a chart into `F × G` onto the
  full-fiber cylinder `u ×ˢ univ` while fixing the zero slice.
* `PaperLib.OpenPartialHomeomorph.subtypeZeroSlice`: zero-slice subtype chart specialization of
  `OpenPartialHomeomorph.subtypeCoord`.

## Main results

* `PaperLib.OpenPartialHomeomorph.isEquivariant_iff`,
  `PaperLib.OpenPartialHomeomorph.IsEquivariant.smul_mem_source`,
  `PaperLib.OpenPartialHomeomorph.IsEquivariant.map_smul`,
  `PaperLib.OpenPartialHomeomorph.IsEquivariant.smul_mem_target`,
  `PaperLib.OpenPartialHomeomorph.IsEquivariant.symm_map_smul`: characterizations and forward and
  inverse projections for `IsEquivariant`.
* `PaperLib.OpenPartialHomeomorph.isEquivariant_refl`,
  `PaperLib.OpenPartialHomeomorph.isEquivariant_ofSet_iff`,
  `PaperLib.OpenPartialHomeomorph.isEquivariant_toOpenPartialHomeomorph_iff`,
  `PaperLib.OpenPartialHomeomorph.IsEquivariant.restrOpen`,
  `PaperLib.OpenPartialHomeomorph.IsEquivariant.symm`,
  `PaperLib.OpenPartialHomeomorph.isEquivariant_symm_iff`,
  `PaperLib.OpenPartialHomeomorph.IsEquivariant.trans`,
  `PaperLib.OpenPartialHomeomorph.IsEquivariant.eqOnSource_iff`: closure and invariance properties
  of `IsEquivariant`.
* `PaperLib.OpenPartialHomeomorph.restrInvariant_source_eq_iInter`,
  `PaperLib.OpenPartialHomeomorph.subset_restrInvariant_source_iff`,
  `PaperLib.OpenPartialHomeomorph.subset_restrInvariant_source_iff_forall_mapsTo`,
  `PaperLib.OpenPartialHomeomorph.restrInvariant_eq_self_iff`,
  `PaperLib.OpenPartialHomeomorph.IsEquivariant.restrInvariant_eq_self`,
  `PaperLib.OpenPartialHomeomorph.restrInvariant_idem`,
  `PaperLib.OpenPartialHomeomorph.restrInvariant_mono_source`,
  `PaperLib.OpenPartialHomeomorph.isEquivariant_restrInvariant`: intersection formula, largest
  invariant subset characterization, fixed-point criteria, idempotence, source monotonicity, and
  equivariance of `OpenPartialHomeomorph.restrInvariant`.
* `PaperLib.OpenPartialHomeomorph.isOpen_of_target_eq_prod`,
  `PaperLib.OpenPartialHomeomorph.isOpen_of_target_eq_prod_ball`,
  `PaperLib.OpenPartialHomeomorph.boxExtend_source_subset`,
  `PaperLib.OpenPartialHomeomorph.boxExtend_source`,
  `PaperLib.OpenPartialHomeomorph.boxExtend_target`,
  `PaperLib.OpenPartialHomeomorph.boxExtend_apply`,
  `PaperLib.OpenPartialHomeomorph.boxExtend_symm_apply`,
  `PaperLib.OpenPartialHomeomorph.boxExtend_symm_apply_zero`,
  `PaperLib.OpenPartialHomeomorph.boxExtend_apply_of_snd_eq_zero`: tangential openness and
  whole-fiber radial extension API for `boxExtend`.
* `PaperLib.OpenPartialHomeomorph.exists_finset_ball_and_closedBall_cover`: finite chart ball
  cover of a compact set by open balls whose closed balls stay inside the target and pull back into
  a given neighbourhood.
* `PaperLib.OpenPartialHomeomorph.subtypeZeroSlice_source`,
  `PaperLib.OpenPartialHomeomorph.subtypeZeroSlice_target`,
  `PaperLib.OpenPartialHomeomorph.subtypeZeroSlice_apply`,
  `PaperLib.OpenPartialHomeomorph.subtypeZeroSlice_apply_pair`,
  `PaperLib.OpenPartialHomeomorph.coe_subtypeZeroSlice_symm_apply`: source, target, forward, and
  inverse API for `subtypeZeroSlice`.

## References

* [R. Engelking, *General Topology*][engelking1989] (1989), Heldermann Verlag, Berlin, Chapters 1
  and 3, ISBN 3-88538-006-4, MR1039321.
* [J. R. Munkres, *Topology*][Munkres2000] (2000), Prentice Hall, Inc., Upper Saddle River, NJ,
  Chapters 2 and 3, ISBN 0-13-181629-2.
* [J. M. Lee, *Introduction to Smooth Manifolds*][lee2012] (2012), Graduate Texts in Mathematics
  218, Chapters 1, 5, and 7, doi:10.1007/978-1-4419-9982-5.

## Tags

open partial homeomorphism, equivariant chart, invariant restriction, box extension, slice chart
-/

public section

open Metric Set Topology
open _root_.OpenPartialHomeomorph (ball_subset_univBall_target coe_restrInvariant
  coe_restrInvariant_symm coe_subtypeCoord_symm_apply coe_trans mem_restrInvariant_source_iff ofSet
  prod_apply prod_source prod_symm prod_target refl_apply refl_source refl_symm refl_target
  restrInvariant restrInvariant_map_smul restrInvariant_source_subset restrOpen_source
  smul_mem_restrInvariant_source subtypeCoord subtypeCoord_apply subtypeCoord_source
  subtypeCoord_target symm_map_smul_of_map_smul symm_source symm_symm symm_target trans_source
  trans_target univBall univBall_source univBall_symm_apply_center univBall_target)

namespace PaperLib.OpenPartialHomeomorph

section Equivariant

variable {M X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An open partial homeomorphism `e : OpenPartialHomeomorph X Y` is equivariant with respect to
scalar actions of `M` on `X` and `Y` if `e.source` is `M`-invariant and `e` intertwines the scalar
action of every `g : M` on `e.source`. -/
def IsEquivariant (M : Type*) [SMul M X] [SMul M Y]
    (e : _root_.OpenPartialHomeomorph X Y) : Prop :=
  ∀ (g : M) ⦃x : X⦄, x ∈ e.source → g • x ∈ e.source ∧ e (g • x) = g • e x

/-- Pointwise characterization of `PaperLib.OpenPartialHomeomorph.IsEquivariant`. -/
theorem isEquivariant_iff [SMul M X] [SMul M Y] {e : _root_.OpenPartialHomeomorph X Y} :
    IsEquivariant M e ↔
      ∀ (g : M) ⦃x : X⦄, x ∈ e.source → g • x ∈ e.source ∧ e (g • x) = g • e x :=
  Iff.rfl

/-- The source of an `M`-equivariant open partial homeomorphism is preserved by scalar
multiplication by every `g : M`. -/
theorem IsEquivariant.smul_mem_source [SMul M X] [SMul M Y]
    {e : _root_.OpenPartialHomeomorph X Y} (he : IsEquivariant M e) (g : M) {x : X}
    (hx : x ∈ e.source) : g • x ∈ e.source :=
  (he g hx).1

/-- An `M`-equivariant open partial homeomorphism commutes with scalar multiplication on its
source. -/
theorem IsEquivariant.map_smul [SMul M X] [SMul M Y] {e : _root_.OpenPartialHomeomorph X Y}
    (he : IsEquivariant M e) (g : M) {x : X} (hx : x ∈ e.source) : e (g • x) = g • e x :=
  (he g hx).2

/-- The identity open partial homeomorphism on `X` is `M`-equivariant for any scalar action of `M`
on `X`. -/
@[simp]
theorem isEquivariant_refl [SMul M X] :
    IsEquivariant M (_root_.OpenPartialHomeomorph.refl X) :=
  fun _ _ _ ↦ ⟨trivial, rfl⟩

/-- The identity open partial homeomorphism restricted to an open set `U` is `M`-equivariant if and
only if `U` is mapped into itself by every scalar `g : M`. -/
theorem isEquivariant_ofSet_iff [SMul M X] {U : Set X} (hU : IsOpen U) :
    IsEquivariant M (ofSet U hU) ↔ ∀ g : M, MapsTo (g • ·) U U := by
  simp [isEquivariant_iff, MapsTo]

/-- A homeomorphism `h : X ≃ₜ Y` defines an `M`-equivariant open partial homeomorphism if and only
if `h` intertwines the scalar action of `M` everywhere on `X`. -/
theorem isEquivariant_toOpenPartialHomeomorph_iff [SMul M X] [SMul M Y] (h : X ≃ₜ Y) :
    IsEquivariant M h.toOpenPartialHomeomorph ↔ ∀ (g : M) (x : X), h (g • x) = g • h x := by
  simp [isEquivariant_iff]

/-- Restricting an `M`-equivariant open partial homeomorphism to an `M`-invariant open subset `U`
preserves `M`-equivariance. -/
theorem IsEquivariant.restrOpen [SMul M X] [SMul M Y]
    {e : _root_.OpenPartialHomeomorph X Y} (he : IsEquivariant M e) {U : Set X}
    (hUo : IsOpen U) (hU : ∀ g : M, MapsTo (g • ·) U U) :
    IsEquivariant M (e.restrOpen U hUo) := by
  intro g x hx
  rw [restrOpen_source, mem_inter_iff] at hx ⊢
  exact ⟨⟨he.smul_mem_source g hx.1, hU g hx.2⟩, he.map_smul g hx.1⟩

/-- The inverse of an `M`-equivariant open partial homeomorphism is `M`-equivariant. -/
theorem IsEquivariant.symm [SMul M X] [SMul M Y] {e : _root_.OpenPartialHomeomorph X Y}
    (he : IsEquivariant M e) : IsEquivariant M e.symm :=
  fun g z hz ↦ symm_map_smul_of_map_smul e (fun h _ hx ↦ he h hx) g z hz

/-- The inverse `e.symm` is `M`-equivariant if and only if `e` is `M`-equivariant. -/
@[simp]
theorem isEquivariant_symm_iff [SMul M X] [SMul M Y] {e : _root_.OpenPartialHomeomorph X Y} :
    IsEquivariant M e.symm ↔ IsEquivariant M e :=
  ⟨fun h ↦ by simpa using h.symm, IsEquivariant.symm⟩

/-- The target of an `M`-equivariant open partial homeomorphism is preserved by scalar
multiplication by every `g : M`. -/
theorem IsEquivariant.smul_mem_target [SMul M X] [SMul M Y]
    {e : _root_.OpenPartialHomeomorph X Y} (he : IsEquivariant M e) (g : M) {y : Y}
    (hy : y ∈ e.target) : g • y ∈ e.target :=
  he.symm.smul_mem_source g hy

/-- The inverse of an `M`-equivariant open partial homeomorphism commutes with scalar
multiplication on the target. -/
theorem IsEquivariant.symm_map_smul [SMul M X] [SMul M Y]
    {e : _root_.OpenPartialHomeomorph X Y} (he : IsEquivariant M e) (g : M) {y : Y}
    (hy : y ∈ e.target) : e.symm (g • y) = g • e.symm y :=
  he.symm.map_smul g hy

/-- Composition of `M`-equivariant open partial homeomorphisms is `M`-equivariant. -/
theorem IsEquivariant.trans {Z : Type*} [TopologicalSpace Z] [SMul M X] [SMul M Y] [SMul M Z]
    {e : _root_.OpenPartialHomeomorph X Y} {e' : _root_.OpenPartialHomeomorph Y Z}
    (he : IsEquivariant M e) (he' : IsEquivariant M e') : IsEquivariant M (e.trans e') := by
  intro g x hx
  rw [trans_source, mem_inter_iff, mem_preimage] at hx
  rcases hx with ⟨hx₁, hx₂⟩
  refine ⟨?_, ?_⟩
  · rw [trans_source, mem_inter_iff, mem_preimage, he.map_smul g hx₁]
    exact ⟨he.smul_mem_source g hx₁, he'.smul_mem_source g hx₂⟩
  · simp only [coe_trans, Function.comp_apply, he.map_smul g hx₁, he'.map_smul g hx₂]

/-- `PaperLib.OpenPartialHomeomorph.IsEquivariant` is invariant under `EqOnSource` equivalence
`≈`. -/
theorem IsEquivariant.eqOnSource_iff [SMul M X] [SMul M Y]
    {e e' : _root_.OpenPartialHomeomorph X Y} (h : e ≈ e') :
    IsEquivariant M e ↔ IsEquivariant M e' := by
  have aux : ∀ {a b : _root_.OpenPartialHomeomorph X Y},
      a ≈ b → IsEquivariant M a → IsEquivariant M b := by
    intro a b hab ha g x hxb
    obtain ⟨hs, heq⟩ := hab
    have hxa : x ∈ a.source := hs.symm ▸ hxb
    have hgxa : g • x ∈ a.source := ha.smul_mem_source g hxa
    refine ⟨hs ▸ hgxa, ?_⟩
    rw [← heq hgxa, ← heq hxa]
    exact ha.map_smul g hxa
  exact ⟨aux h, aux (Setoid.symm h)⟩

end Equivariant

section RestrInvariant

variable {G X Y : Type*} [Monoid G] [Finite G] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction G X] [ContinuousConstSMul G X]

/-- The source of `e.restrInvariant G` equals the intersection of the preimages of `e.source`
under all elements of `G` (the outer `e.source` conjunct in `restrInvariant_source` is absorbed
at `g = 1`). -/
theorem restrInvariant_source_eq_iInter (e : _root_.OpenPartialHomeomorph X Y) :
    (e.restrInvariant G).source = ⋂ g : G, (g • ·) ⁻¹' e.source := by
  ext x
  simp

/-- Pointwise `MapsTo` characterization of inclusion into `(e.restrInvariant G).source`: a subset
`s` lies in `(e.restrInvariant G).source` if and only if every `g : G` maps `s` into `e.source`. -/
theorem subset_restrInvariant_source_iff_forall_mapsTo
    {e : _root_.OpenPartialHomeomorph X Y} {s : Set X} :
    s ⊆ (e.restrInvariant G).source ↔ ∀ g : G, MapsTo (g • ·) s e.source :=
  ⟨fun hs _ _ hx ↦ (mem_restrInvariant_source_iff e |>.1 (hs hx)) _,
   fun hs _ hx ↦ mem_restrInvariant_source_iff e |>.2 fun g ↦ hs g hx⟩

/-- Universal characterization of `(e.restrInvariant G).source` as the largest `G`-invariant
subset of `e.source`: a `G`-invariant subset `s` of `X` is contained in
`(e.restrInvariant G).source` if and only if `s ⊆ e.source`. -/
theorem subset_restrInvariant_source_iff {e : _root_.OpenPartialHomeomorph X Y} {s : Set X}
    (hs : ∀ g : G, MapsTo (g • ·) s s) :
    s ⊆ (e.restrInvariant G).source ↔ s ⊆ e.source :=
  ⟨fun h ↦ h.trans (restrInvariant_source_subset e),
   fun h ↦ subset_restrInvariant_source_iff_forall_mapsTo.2 fun g _ hx ↦ h (hs g hx)⟩

/-- `e.restrInvariant G` equals `e` if and only if `e.source` is already `G`-invariant. -/
theorem restrInvariant_eq_self_iff {e : _root_.OpenPartialHomeomorph X Y} :
    e.restrInvariant G = e ↔ ∀ g : G, MapsTo (g • ·) e.source e.source := by
  rw [_root_.OpenPartialHomeomorph.ext_iff]
  simp only [coe_restrInvariant, coe_restrInvariant_symm, implies_true, true_and]
  exact ⟨fun h g x hx ↦ h ▸ smul_mem_restrInvariant_source e (h.symm ▸ hx) g,
    fun h ↦ Subset.antisymm (restrInvariant_source_subset e)
      ((subset_restrInvariant_source_iff h).2 Subset.rfl)⟩

/-- The invariant restriction of a `G`-equivariant open partial homeomorphism equals itself. -/
theorem IsEquivariant.restrInvariant_eq_self [SMul G Y]
    {e : _root_.OpenPartialHomeomorph X Y} (he : IsEquivariant G e) :
    e.restrInvariant G = e :=
  restrInvariant_eq_self_iff.2 fun g _ hx ↦ he.smul_mem_source g hx

/-- Invariant restriction is idempotent. -/
@[scoped simp]
theorem restrInvariant_idem (e : _root_.OpenPartialHomeomorph X Y) :
    (e.restrInvariant G).restrInvariant G = e.restrInvariant G :=
  restrInvariant_eq_self_iff.2 fun g _ hx ↦ smul_mem_restrInvariant_source e hx g

/-- Invariant restriction is monotone with respect to chart sources. -/
theorem restrInvariant_mono_source {Z : Type*} [TopologicalSpace Z]
    {e₁ : _root_.OpenPartialHomeomorph X Y} {e₂ : _root_.OpenPartialHomeomorph X Z}
    (h : e₁.source ⊆ e₂.source) :
    (e₁.restrInvariant G).source ⊆ (e₂.restrInvariant G).source := by
  intro x hx
  rw [mem_restrInvariant_source_iff] at hx ⊢
  exact fun g ↦ h (hx g)

/-- If `e` intertwines the scalar action of `G` at every point of `e.source`, then
`e.restrInvariant G` is `G`-equivariant. -/
theorem isEquivariant_restrInvariant [SMul G Y] {e : _root_.OpenPartialHomeomorph X Y}
    (hf : ∀ (g : G), ∀ x ∈ e.source, e (g • x) = g • e x) :
    IsEquivariant G (e.restrInvariant G) :=
  fun g _ hx ↦ restrInvariant_map_smul hf hx g

end RestrInvariant

section Witnesses

/-- Witness on `ℝ` for the sign action of `ℤˣ`: multiplication by `2` restricted to `(-1, 2)` is
not `ℤˣ`-equivariant, while its invariant restriction has source `(-1, 1)` and is
`ℤˣ`-equivariant. -/
theorem exists_restrInvariant_isEquivariant_intUnits_real :
    ∃ e : _root_.OpenPartialHomeomorph ℝ ℝ,
      e.source = Ioo (-1 : ℝ) 2 ∧
      (∀ x : ℝ, e x = 2 * x) ∧
      ¬ IsEquivariant ℤˣ e ∧
      (e.restrInvariant ℤˣ).source = Ioo (-1 : ℝ) 1 ∧
      IsEquivariant ℤˣ (e.restrInvariant ℤˣ) := by
  let e : _root_.OpenPartialHomeomorph ℝ ℝ :=
    ((Homeomorph.mulLeft₀ (2 : ℝ) (by norm_num)).toOpenPartialHomeomorph).restrOpen
      (Ioo (-1 : ℝ) 2) isOpen_Ioo
  have hsource : e.source = Ioo (-1 : ℝ) 2 := by
    simp [e]
  have happly : ∀ x : ℝ, e x = 2 * x := fun _ ↦ rfl
  have hnot : ¬ IsEquivariant ℤˣ e := by
    intro he
    have hmem : (3 / 2 : ℝ) ∈ e.source := by
      rw [hsource]
      constructor <;> norm_num
    have hsmul := (he (-1) hmem).1
    rw [hsource, Units.neg_smul, one_smul, mem_Ioo] at hsmul
    linarith
  have hrestr : (e.restrInvariant ℤˣ).source = Ioo (-1 : ℝ) 1 := by
    ext x
    rw [mem_restrInvariant_source_iff, hsource]
    constructor
    · intro hx
      have h1 := hx 1
      have hm1 := hx (-1)
      rw [one_smul, mem_Ioo] at h1
      rw [Units.neg_smul, one_smul, mem_Ioo] at hm1
      exact ⟨h1.1, by linarith⟩
    · intro hx g
      rcases mem_Ioo.1 hx with ⟨hx1, hx2⟩
      rcases Int.units_eq_one_or g with rfl | rfl
      · rw [one_smul, mem_Ioo]
        exact ⟨hx1, by linarith⟩
      · rw [Units.neg_smul, one_smul, mem_Ioo]
        exact ⟨by linarith, by linarith⟩
  have hequiv : IsEquivariant ℤˣ (e.restrInvariant ℤˣ) := by
    refine isEquivariant_restrInvariant fun g x _ ↦ ?_
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp [happly]
  exact ⟨e, hsource, happly, hnot, hrestr, hequiv⟩

/-- Translation by `1` on `ℝ` is not equivariant for the sign action of `ℤˣ`. -/
theorem not_isEquivariant_addRight_one_real :
    ¬ IsEquivariant ℤˣ (Homeomorph.addRight (1 : ℝ)).toOpenPartialHomeomorph := by
  intro h
  have heq := (isEquivariant_toOpenPartialHomeomorph_iff _).mp h (-1 : ℤˣ) (0 : ℝ)
  simp only [Homeomorph.coe_addRight, Units.neg_smul, one_smul, neg_zero, zero_add] at heq
  norm_num at heq

end Witnesses

section BoxBall

/-- If an open partial homeomorphism `ψ : OpenPartialHomeomorph M (F × G)` has product target
`u ×ˢ v` with `v` nonempty, then the first factor `u` is open in `F`. -/
theorem isOpen_of_target_eq_prod {M F G : Type*} [TopologicalSpace M] [TopologicalSpace F]
    [TopologicalSpace G] {ψ : _root_.OpenPartialHomeomorph M (F × G)} {u : Set F} {v : Set G}
    (hv : v.Nonempty) (hψt : ψ.target = u ×ˢ v) : IsOpen u := by
  rw [← Set.fst_image_prod u hv]
  exact isOpenMap_fst _ (hψt ▸ ψ.open_target)

/-- If an open partial homeomorphism `ψ : OpenPartialHomeomorph M (F × G)` into a product with a
seminormed group `G` has box target `u ×ˢ ball 0 r` of positive radius `0 < r`, then the tangential
base set `u` is open in `F`. -/
theorem isOpen_of_target_eq_prod_ball {M F G : Type*} [TopologicalSpace M] [TopologicalSpace F]
    [SeminormedAddCommGroup G] {ψ : _root_.OpenPartialHomeomorph M (F × G)} {u : Set F} {r : ℝ}
    (hr : 0 < r) (hψt : ψ.target = u ×ˢ ball (0 : G) r) : IsOpen u :=
  isOpen_of_target_eq_prod (nonempty_ball.2 hr : (ball (0 : G) r).Nonempty) hψt

end BoxBall

section BoxExtend

variable {M F G : Type*} [TopologicalSpace M] [TopologicalSpace F] [SeminormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- Postcompose an open partial homeomorphism `ψ : OpenPartialHomeomorph M (F × G)` with the
product of `OpenPartialHomeomorph.refl F` and `(OpenPartialHomeomorph.univBall 0 r).symm`,
radially stretching a box target `u ×ˢ ball 0 r` (`0 < r`) onto the full cylinder `u ×ˢ univ`
while keeping the zero slice `(v, 0)` fixed on the inverse. -/
noncomputable def boxExtend (ψ : _root_.OpenPartialHomeomorph M (F × G)) (r : ℝ) :
    _root_.OpenPartialHomeomorph M (F × G) :=
  ψ.trans ((_root_.OpenPartialHomeomorph.refl F).prod (univBall (0 : G) r).symm)

/-- The source of `boxExtend ψ r` is always contained in `ψ.source`. -/
theorem boxExtend_source_subset (ψ : _root_.OpenPartialHomeomorph M (F × G)) (r : ℝ) :
    (boxExtend ψ r).source ⊆ ψ.source := by
  rw [boxExtend, trans_source]
  exact inter_subset_left

/-- When `ψ.target = u ×ˢ ball 0 r`, `boxExtend ψ r` preserves the full source `ψ.source`. -/
theorem boxExtend_source (ψ : _root_.OpenPartialHomeomorph M (F × G)) {u : Set F} {r : ℝ}
    (hψt : ψ.target = u ×ˢ ball (0 : G) r) :
    (boxExtend ψ r).source = ψ.source := by
  rw [boxExtend, trans_source, inter_eq_left]
  intro x hx
  have hxt : ψ x ∈ u ×ˢ ball (0 : G) r := hψt ▸ ψ.map_source hx
  simp only [mem_preimage, prod_source, refl_source, symm_source, mem_prod, mem_univ, true_and]
  exact ball_subset_univBall_target (0 : G) r hxt.2

/-- When `0 < r` and `ψ.target = u ×ˢ ball 0 r`, `boxExtend ψ r` has cylinder target
`u ×ˢ univ`. -/
theorem boxExtend_target (ψ : _root_.OpenPartialHomeomorph M (F × G)) {u : Set F} {r : ℝ}
    (hr : 0 < r) (hψt : ψ.target = u ×ˢ ball (0 : G) r) :
    (boxExtend ψ r).target = u ×ˢ univ := by
  rw [boxExtend, trans_target]
  ext ⟨v, w⟩
  simp only [prod_target, refl_target, symm_target, univBall_source, univ_prod_univ, mem_inter_iff,
    mem_univ, true_and, mem_preimage, prod_symm, refl_symm, symm_symm,
    _root_.OpenPartialHomeomorph.prod_apply, refl_apply, hψt, mem_prod]
  exact ⟨fun h ↦ ⟨h.1, trivial⟩, fun hv ↦ ⟨hv.1, by
    have hw : w ∈ (univBall (0 : G) r).source := by simp
    simpa only [univBall_target (0 : G) hr] using (univBall (0 : G) r).map_source hw⟩⟩

/-- Forward map of `PaperLib.OpenPartialHomeomorph.boxExtend`. -/
@[simp, grind =]
theorem boxExtend_apply (ψ : _root_.OpenPartialHomeomorph M (F × G)) (r : ℝ) (x : M) :
    boxExtend ψ r x = ((ψ x).1, (univBall (0 : G) r).symm (ψ x).2) := by
  simp [boxExtend]

/-- Inverse map of `PaperLib.OpenPartialHomeomorph.boxExtend`. -/
@[simp, grind =]
theorem boxExtend_symm_apply (ψ : _root_.OpenPartialHomeomorph M (F × G)) (r : ℝ) (p : F × G) :
    (boxExtend ψ r).symm p = ψ.symm (p.1, univBall (0 : G) r p.2) := by
  simp [boxExtend]

/-- On the zero slice `(v, 0)`, the inverse of `boxExtend ψ r` agrees with `ψ.symm`. -/
theorem boxExtend_symm_apply_zero (ψ : _root_.OpenPartialHomeomorph M (F × G)) (r : ℝ) (v : F) :
    (boxExtend ψ r).symm (v, 0) = ψ.symm (v, 0) := by
  simp

/-- At points mapped into the zero slice `(ψ x).2 = 0`, `boxExtend ψ r` agrees with `ψ`. -/
theorem boxExtend_apply_of_snd_eq_zero (ψ : _root_.OpenPartialHomeomorph M (F × G)) (r : ℝ)
    {x : M} (hx : (ψ x).2 = 0) :
    boxExtend ψ r x = ψ x := by
  simp only [boxExtend_apply, hx, univBall_symm_apply_center]
  ext <;> simp [hx]

end BoxExtend

section ClosedBall

variable {M E : Type*} [TopologicalSpace M] [PseudoMetricSpace E]

/-- Strengthening of `OpenPartialHomeomorph.exists_finset_closedBall_cover`: a compact subset
`A ⊆ φ.source` with neighbourhood `U ∈ 𝓝ˢ A` is already covered by the pullbacks of finitely many
open balls `ball (φ a) (r a)` centred at points `a ∈ A` whose closed balls
`closedBall (φ a) (r a)` lie in `φ.target` and pull back into `U`. -/
theorem exists_finset_ball_and_closedBall_cover (φ : _root_.OpenPartialHomeomorph M E)
    {A U : Set M} (hA : IsCompact A) (hAφ : A ⊆ φ.source) (hU : U ∈ 𝓝ˢ A) :
    ∃ (t : Finset M) (r : M → ℝ),
      (∀ a ∈ t, a ∈ A ∧ 0 < r a ∧
        closedBall (φ a) (r a) ⊆ φ.target ∧ φ.symm '' closedBall (φ a) (r a) ⊆ U) ∧
      A ⊆ φ.symm '' ⋃ a ∈ t, ball (φ a) (r a) := by
  have h (a : M) (ha : a ∈ A) : ∃ r > 0, closedBall (φ a) r ⊆ φ.target ∩ φ.symm ⁻¹' U := by
    have ha' := φ.map_source (hAφ ha)
    refine nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem (φ.open_target.mem_nhds ha') ?_)
    refine (φ.continuousAt_symm ha').preimage_mem_nhds ?_
    rw [φ.left_inv (hAφ ha)]
    exact mem_nhdsSet_iff_forall.1 hU a ha
  choose! r hr hrU using h
  obtain ⟨t, htA, hAt⟩ := hA.elim_nhds_subcover (fun a ↦ φ.source ∩ φ ⁻¹' ball (φ a) (r a))
    fun a ha ↦ Filter.inter_mem (φ.open_source.mem_nhds (hAφ ha))
      ((φ.continuousAt (hAφ ha)).preimage_mem_nhds (ball_mem_nhds _ (hr a ha)))
  refine ⟨t, r, fun a ha ↦ ⟨htA a ha, hr a (htA a ha), fun z hz ↦ (hrU a (htA a ha) hz).1,
    image_subset_iff.2 fun z hz ↦ (hrU a (htA a ha) hz).2⟩, fun x hx ↦ ?_⟩
  obtain ⟨hxs, a, ha, hxb⟩ : x ∈ φ.source ∧ ∃ a ∈ t, φ x ∈ ball (φ a) (r a) := by
    simpa using hAt hx
  exact ⟨φ x, mem_biUnion ha hxb, φ.left_inv hxs⟩

end ClosedBall

section ZeroSlice

variable {X F G : Type*} [TopologicalSpace X] [TopologicalSpace F] [TopologicalSpace G] [Zero G]

private lemma zeroSlice_eq {e : _root_.OpenPartialHomeomorph X (F × G)} {s : Set X}
    (hslice : ∀ {x : X}, x ∈ e.source → x ∈ s → (e x).2 = 0)
    {x : X} (hx : x ∈ e.source) (hxs : x ∈ s) :
    ((e x).1, (0 : G)) = e x :=
  Prod.ext rfl (hslice hx hxs).symm

/-- Zero-slice specialization of `OpenPartialHomeomorph.subtypeCoord`: restrict an ambient chart
`e : OpenPartialHomeomorph X (F × G)` to a nonempty subset `s : Set X` cut out inside `e` by the
vanishing of the second coordinate `(e x).2 = 0`. -/
noncomputable def subtypeZeroSlice (e : _root_.OpenPartialHomeomorph X (F × G)) (s : Set X)
    (hs : Nonempty s)
    (h0 : ∀ {z : F}, (z, (0 : G)) ∈ e.target → e.symm (z, (0 : G)) ∈ s)
    (hslice : ∀ {x : X}, x ∈ e.source → x ∈ s → (e x).2 = 0) :
    _root_.OpenPartialHomeomorph s F :=
  subtypeCoord e s hs (fun z ↦ (z, 0)) Prod.fst h0 (zeroSlice_eq hslice)
    (show Set.LeftInvOn Prod.fst (fun z : F ↦ (z, (0 : G)))
      ((fun z : F ↦ (z, (0 : G))) ⁻¹' e.target) from fun _ _ ↦ rfl)
    (continuous_id.prodMk continuous_const)
    continuous_fst.continuousOn

/-- Source of `PaperLib.OpenPartialHomeomorph.subtypeZeroSlice`. -/
@[simp, grind =]
theorem subtypeZeroSlice_source (e : _root_.OpenPartialHomeomorph X (F × G)) (s : Set X)
    (hs : Nonempty s)
    (h0 : ∀ {z : F}, (z, (0 : G)) ∈ e.target → e.symm (z, (0 : G)) ∈ s)
    (hslice : ∀ {x : X}, x ∈ e.source → x ∈ s → (e x).2 = 0) :
    (subtypeZeroSlice e s hs h0 hslice).source = Subtype.val ⁻¹' e.source :=
  subtypeCoord_source e s hs _ _ h0 (zeroSlice_eq hslice) _ _ _

/-- Target of `PaperLib.OpenPartialHomeomorph.subtypeZeroSlice`. -/
@[simp, grind =]
theorem subtypeZeroSlice_target (e : _root_.OpenPartialHomeomorph X (F × G)) (s : Set X)
    (hs : Nonempty s)
    (h0 : ∀ {z : F}, (z, (0 : G)) ∈ e.target → e.symm (z, (0 : G)) ∈ s)
    (hslice : ∀ {x : X}, x ∈ e.source → x ∈ s → (e x).2 = 0) :
    (subtypeZeroSlice e s hs h0 hslice).target = (fun z : F ↦ (z, (0 : G))) ⁻¹' e.target :=
  subtypeCoord_target e s hs _ _ h0 (zeroSlice_eq hslice) _ _ _

/-- Forward map of `PaperLib.OpenPartialHomeomorph.subtypeZeroSlice`. -/
@[simp, grind =]
theorem subtypeZeroSlice_apply (e : _root_.OpenPartialHomeomorph X (F × G)) (s : Set X)
    (hs : Nonempty s)
    (h0 : ∀ {z : F}, (z, (0 : G)) ∈ e.target → e.symm (z, (0 : G)) ∈ s)
    (hslice : ∀ {x : X}, x ∈ e.source → x ∈ s → (e x).2 = 0) (x : s) :
    subtypeZeroSlice e s hs h0 hslice x = (e x.1).1 :=
  subtypeCoord_apply e s hs _ _ h0 (zeroSlice_eq hslice) _ _ _ x

/-- On its source, `PaperLib.OpenPartialHomeomorph.subtypeZeroSlice` recovers `e x.1` when paired
with `0 : G`. -/
theorem subtypeZeroSlice_apply_pair (e : _root_.OpenPartialHomeomorph X (F × G)) (s : Set X)
    (hs : Nonempty s)
    (h0 : ∀ {z : F}, (z, (0 : G)) ∈ e.target → e.symm (z, (0 : G)) ∈ s)
    (hslice : ∀ {x : X}, x ∈ e.source → x ∈ s → (e x).2 = 0)
    {x : s} (hx : x ∈ (subtypeZeroSlice e s hs h0 hslice).source) :
    (subtypeZeroSlice e s hs h0 hslice x, (0 : G)) = e x.1 := by
  rw [subtypeZeroSlice_apply]
  exact zeroSlice_eq hslice (by simpa only [subtypeZeroSlice_source, mem_preimage] using hx) x.2

/-- Inverse map of `PaperLib.OpenPartialHomeomorph.subtypeZeroSlice` on points of its target. -/
@[simp, grind =]
theorem coe_subtypeZeroSlice_symm_apply (e : _root_.OpenPartialHomeomorph X (F × G)) (s : Set X)
    (hs : Nonempty s)
    (h0 : ∀ {z : F}, (z, (0 : G)) ∈ e.target → e.symm (z, (0 : G)) ∈ s)
    (hslice : ∀ {x : X}, x ∈ e.source → x ∈ s → (e x).2 = 0)
    {z : F} (hz : (z, (0 : G)) ∈ e.target) :
    ((subtypeZeroSlice e s hs h0 hslice).symm z : X) = e.symm (z, 0) :=
  coe_subtypeCoord_symm_apply e s hs _ _ h0 (zeroSlice_eq hslice) _ _ _ hz

end ZeroSlice

end PaperLib.OpenPartialHomeomorph
