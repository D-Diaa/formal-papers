module

public import PaperLib.AlgebraicGeometry.RationalPoint.Basic
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import PaperLib.RingTheory.Spectrum.Maximal

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Basic

/-!
# Jacobson $k$-Schemes and $k$-Rational Closed-Point Geometry

This module develops **Jacobson $k$-schemes** (`PaperLib.AlgebraicGeometry.Scheme.IsJacobsonOver`),
schemes `Y` over a ground field `k` in which every closed subset equals the Zariski closure of
its `k`-rational points (`PaperLib.AlgebraicGeometry.Scheme.kPointSet`). Unlike the purely
topological `JacobsonSpace` condition, `IsJacobsonOver k Y` requires both that `Y` be a Jacobson
space and that every closed point of `Y` be `k`-rational (`closedPoints Y = kPointSet k Y`).

## Main declarations

- `PaperLib.AlgebraicGeometry.Scheme.kPointSet`, `kPointSet_def`, `mem_kPointSet_iff`,
  `mem_kPointSet_iff_bijective_algebraMap`, `kPointSet_subset_closedPoints`,
  `kPointSet_eq_closedPoints_of_locallyOfFiniteType`, `IsOpenImmersion.preimage_kPointSet`,
  `kPointSet_preimage_opens`, `Hom.kPointSet_mapsTo`: the `k`-rational point locus of a
  `k`-scheme, residue-field characterization, closedness, coincidence with `closedPoints` under
  `[IsAlgClosed k] [LocallyOfFiniteType (Y ↘ Spec (.of k))]`, open-immersion preimage
  compatibility, and functoriality.
- `PaperLib.AlgebraicGeometry.Scheme.IsJacobsonOver`, `isJacobsonOver_def`, `isJacobsonOver_iff`,
  `isJacobsonOver_iff_jacobsonSpace_and_closedPoints_subset`, `IsJacobsonOver.jacobsonSpace`,
  `IsJacobsonOver.closedPoints_eq_kPointSet`, `isJacobsonOver_iff_locallyClosed`:
  Jacobson `k`-schemes and their topological/locally-closed characterizations.
- `IsJacobsonOver.of_isOpenImmersion`, `IsJacobsonOver.opens`, `instIsJacobsonOverOpens`,
  `isJacobsonOver_iff_of_openCover`: open-immersion permanence and Zariski open-cover locality.
- `IsJacobsonOver.isClosed_subset_of_inter_kPointSet_subset`,
  `IsJacobsonOver.isClosed_eq_of_inter_kPointSet_eq`,
  `IsJacobsonOver.isOpen_eq_of_inter_kPointSet_eq`: determination of closed and open subsets by
  intersections with `kPointSet k Y`.
- `PaperLib.Ideal.sInf_le_of_maximal_subset`,
  `PaperLib.PrimeSpectrum.zeroLocus_subset_of_kPointSet_subset`,
  `PaperLib.AlgebraicGeometry.Scheme.isJacobsonOver_spec_iff`,
  `PaperLib.AlgebraicGeometry.Scheme.dense_kPointSet_spec`,
  `PaperLib.AlgebraicGeometry.Scheme.dense_inter_kPointSet_of_isDomain`,
  `PaperLib.AlgebraicGeometry.Scheme.isIrreducible_inter_kPointSet_of_isClosed`,
  `PaperLib.AlgebraicGeometry.LocallyOfFiniteType.isJacobsonOver`,
  `PaperLib.AlgebraicGeometry.Scheme.IsVarietyOver.isJacobsonOver`: affine Jacobson `k`-scheme
  characterization, density and irreducibility of `k`-rational point intersections, and varieties
  over algebraically closed fields.
- `PaperLib.AlgebraicGeometry.Scheme.Hom.surjective_of_isNoetherian_of_isJacobsonOver`,
  `Hom.surjective_and_image_kPointSet_eq_of_isNoetherian_of_isJacobsonOver`:
  surjectivity on all scheme points of morphisms with Noetherian source and Jacobson `k`-scheme
  target covering `kPointSet k Y`.
- `PaperLib.AlgebraicGeometry.Scheme.isJacobsonOver_spec_polynomial`,
  `jacobsonSpace_and_not_isJacobsonOver_real_polynomial`,
  `not_isJacobsonOver_spec_localization_atPrime_rat_polynomial`:
  positive and separating witnesses (under standard Lean axioms) on `k[X]`, `ℝ[X]`, and
  `ℚ[X]_{(X)}`.
-/

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped Polynomial

universe u

namespace PaperLib.AlgebraicGeometry.Scheme

/-! ### 1. The $k$-rational point locus `kPointSet` -/

section KPointSet

/-- The subset of underlying points of a `k`-scheme `Y` realized as images of `k`-rational
points `(Y ↘ Spec (.of k)).RationalPoint k`. -/
noncomputable def kPointSet (k : Type u) [Field k] (Y : Scheme.{u})
    [Y.Over (Spec (.of k))] : Set Y :=
  Set.range fun p : (Y ↘ Spec (.of k)).RationalPoint k ↦
    p.hom (IsLocalRing.closedPoint k)

/-- Unfolded definition of `PaperLib.AlgebraicGeometry.Scheme.kPointSet`. -/
theorem kPointSet_def (k : Type u) [Field k] (Y : Scheme.{u})
    [Y.Over (Spec (.of k))] :
    kPointSet k Y =
      Set.range fun p : (Y ↘ Spec (.of k)).RationalPoint k ↦
        p.hom (IsLocalRing.closedPoint k) := by
  rfl

/-- A point `y : Y` lies in `kPointSet k Y` iff it is the image of some `k`-rational
point of `Y`. -/
@[grind =]
theorem mem_kPointSet_iff {k : Type u} [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] {y : Y} :
    y ∈ kPointSet k Y ↔
      ∃ p : (Y ↘ Spec (.of k)).RationalPoint k,
        p.hom (IsLocalRing.closedPoint k) = y := by
  rfl

/-- A point `y : Y` belongs to `kPointSet k Y` iff `algebraMap k (Y.residueField y)` is
bijective. -/
theorem mem_kPointSet_iff_bijective_algebraMap {k : Type u} [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] {y : Y} :
    y ∈ kPointSet k Y ↔ Function.Bijective (algebraMap k (Y.residueField y)) := by
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨RingHom.injective _, fun z ↦ ⟨p.residueFieldAlgHom z, ?_⟩⟩
    exact p.residueFieldAlgHom.toRingHom.injective (p.residueFieldAlgHom.commutes _)
  · intro hbij
    let e : k ≃ₐ[k] Y.residueField y := AlgEquiv.ofBijective (Algebra.ofId k _) hbij
    let pk : Spec (.of k) := IsLocalRing.closedPoint k
    refine ⟨_root_.AlgebraicGeometry.Scheme.rationalPointEquivSigmaAlgHom.symm
      ⟨y, e.symm.toAlgHom⟩, ?_⟩
    change (_root_.AlgebraicGeometry.Scheme.rationalPointEquivSigmaAlgHom.symm
      ⟨y, e.symm.toAlgHom⟩).hom pk = y
    rw [_root_.AlgebraicGeometry.Scheme.rationalPointEquivSigmaAlgHom_symm_apply_hom,
      _root_.AlgebraicGeometry.Scheme.Hom.comp_apply,
      _root_.AlgebraicGeometry.Scheme.fromSpecResidueField_apply]

/-- Every `k`-rational point image in `Y` is a closed point of `Y`. -/
theorem kPointSet_subset_closedPoints (k : Type u) [Field k] (Y : Scheme.{u})
    [Y.Over (Spec (.of k))] :
    kPointSet k Y ⊆ closedPoints Y := by
  rintro _ ⟨p, rfl⟩
  have hid : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := by
    have hring : CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k) := rfl
    rw [hring, Spec.map_id]
  exact mem_closedPoints_iff.mpr <|
    TauCeti.AlgebraicGeometry.isClosed_singleton_of_section (p.comp_eq.trans hid)

/-- Over an algebraically closed field `k`, for a scheme `Y` locally of finite type over `k`,
the `k`-rational point locus `kPointSet k Y` coincides with `closedPoints Y`. -/
theorem kPointSet_eq_closedPoints_of_locallyOfFiniteType (k : Type u) [Field k] [IsAlgClosed k]
    (Y : Scheme.{u}) [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))] :
    kPointSet k Y = closedPoints Y := by
  refine Set.Subset.antisymm (kPointSet_subset_closedPoints k Y) fun y hy ↦ ?_
  have hid : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (.of k)) := by
    have hring : CommRingCat.ofHom (algebraMap k k) = 𝟙 (CommRingCat.of k) := rfl
    rw [hring, Spec.map_id]
  let q := (pointEquivClosedPoint (Y ↘ Spec (.of k))).symm
    ⟨y, mem_closedPoints_iff.mp hy⟩
  refine ⟨_root_.AlgebraicGeometry.Scheme.Hom.RationalPoint.mk q.1 (q.2.trans hid.symm), ?_⟩
  exact congrArg Subtype.val
    ((pointEquivClosedPoint (Y ↘ Spec (.of k))).apply_symm_apply ⟨y, hy⟩)

/-- Pulling `kPointSet k Y` back along an open immersion `j : U ⟶ Y` over `Spec (.of k)`
recovers `kPointSet k U`. -/
theorem IsOpenImmersion.preimage_kPointSet {k : Type u} [Field k] {U Y : Scheme.{u}}
    [Scheme.Over U (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] (j : U ⟶ Y)
    [IsOpenImmersion j] [j.IsOver (Spec (.of k))] :
    j ⁻¹' kPointSet k Y = kPointSet k U := by
  ext u
  let pk : Spec (.of k) := IsLocalRing.closedPoint k
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq⟩
    have hrange : q.hom (IsLocalRing.closedPoint k) ∈ Set.range j := ⟨u, hq.symm⟩
    obtain ⟨p, hp⟩ :=
      (_root_.AlgebraicGeometry.Scheme.Hom.exists_lift_of_isPreimmersion j q.hom).mpr hrange
    have hp_over : p ≫ U ↘ Spec (.of k) = Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
      rw [← comp_over j (Spec (.of k)), ← Category.assoc, hp, q.comp_eq]
    refine ⟨_root_.AlgebraicGeometry.Scheme.Hom.RationalPoint.mk p hp_over,
      j.isOpenEmbedding.injective ?_⟩
    change j.base (p pk) = j.base u
    rw [← _root_.AlgebraicGeometry.Scheme.Hom.comp_apply, hp]
    exact hq
  · rintro ⟨p, rfl⟩
    refine ⟨_root_.AlgebraicGeometry.Scheme.Hom.RationalPoint.map
      (comp_over j (Spec (.of k))) p, ?_⟩
    exact (congrArg (fun φ : Spec (.of k) ⟶ Y ↦ φ pk)
      (_root_.AlgebraicGeometry.Scheme.Hom.RationalPoint.map_hom
        (comp_over j (Spec (.of k))) p)).trans
      (_root_.AlgebraicGeometry.Scheme.Hom.comp_apply p.hom j pk)

/-- For any open `U : Y.Opens`, the preimage of `kPointSet k Y` along `U.ι` equals
`kPointSet k U.toScheme`. -/
@[simp]
theorem kPointSet_preimage_opens (k : Type u) [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] (U : Y.Opens) :
    U.ι ⁻¹' kPointSet k Y = kPointSet k U.toScheme :=
  have : U.ι.IsOver (Spec (.of k)) := ⟨U.ι_comp_over (Spec (.of k))⟩
  IsOpenImmersion.preimage_kPointSet U.ι

/-- Any morphism of `k`-schemes maps `kPointSet k X` into `kPointSet k Y`. -/
theorem Hom.kPointSet_mapsTo {k : Type u} [Field k] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of k))] :
    Set.MapsTo f.base (kPointSet k X) (kPointSet k Y) := by
  let pk : Spec (.of k) := IsLocalRing.closedPoint k
  rintro _ ⟨p, rfl⟩
  refine ⟨_root_.AlgebraicGeometry.Scheme.Hom.RationalPoint.map
    (comp_over f (Spec (.of k))) p, ?_⟩
  exact (congrArg (fun φ : Spec (.of k) ⟶ Y ↦ φ pk)
    (_root_.AlgebraicGeometry.Scheme.Hom.RationalPoint.map_hom
      (comp_over f (Spec (.of k))) p)).trans
    (_root_.AlgebraicGeometry.Scheme.Hom.comp_apply p.hom f pk)

end KPointSet

/-! ### 2. The class `IsJacobsonOver` and basic characterizations -/

section IsJacobsonOverClass

/-- A `k`-scheme `Y` is a **Jacobson `k`-scheme** if every closed subset `A ⊆ Y` equals the
Zariski closure of `A ∩ kPointSet k Y`. -/
class IsJacobsonOver (k : Type u) [Field k] (Y : Scheme.{u})
    [Y.Over (Spec (.of k))] : Prop where
  /-- Every closed subset of `Y` is the closure of its `k`-rational points. -/
  closure_inter_kPointSet :
    ∀ {A : Set Y}, IsClosed A → closure (A ∩ kPointSet k Y) = A

/-- Logical unfolding of `PaperLib.AlgebraicGeometry.Scheme.IsJacobsonOver`. -/
@[grind =]
theorem isJacobsonOver_iff (k : Type u) [Field k] (Y : Scheme.{u})
    [Y.Over (Spec (.of k))] :
    IsJacobsonOver k Y ↔
      ∀ {A : Set Y}, IsClosed A → closure (A ∩ kPointSet k Y) = A :=
  ⟨fun h ↦ h.closure_inter_kPointSet, fun h ↦ ⟨h⟩⟩

/-- Equational unfolding of `PaperLib.AlgebraicGeometry.Scheme.IsJacobsonOver`. -/
theorem isJacobsonOver_def (k : Type u) [Field k] (Y : Scheme.{u})
    [Y.Over (Spec (.of k))] :
    IsJacobsonOver k Y =
      ∀ {A : Set Y}, IsClosed A → closure (A ∩ kPointSet k Y) = A :=
  propext (isJacobsonOver_iff k Y)

/-- Every Jacobson `k`-scheme has a Jacobson underlying topological space. -/
theorem IsJacobsonOver.jacobsonSpace (k : Type u) [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [IsJacobsonOver k Y] : JacobsonSpace Y := by
  refine ⟨fun {A} hA ↦ subset_antisymm (hA.closure_subset_iff.mpr Set.inter_subset_left) ?_⟩
  calc A = closure (A ∩ kPointSet k Y) :=
        (IsJacobsonOver.closure_inter_kPointSet (k := k) hA).symm
    _ ⊆ closure (A ∩ closedPoints Y) :=
        closure_mono (Set.inter_subset_inter_right A (kPointSet_subset_closedPoints k Y))

/-- On a Jacobson `k`-scheme `Y`, every closed point is `k`-rational:
`closedPoints Y = kPointSet k Y`. -/
theorem IsJacobsonOver.closedPoints_eq_kPointSet {k : Type u} [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [IsJacobsonOver k Y] :
    closedPoints Y = kPointSet k Y := by
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (kPointSet_subset_closedPoints k Y)
  have hcl : closure ({y} ∩ kPointSet k Y) = {y} :=
    IsJacobsonOver.closure_inter_kPointSet (k := k) (mem_closedPoints_iff.mp hy)
  have hne : ({y} ∩ kPointSet k Y).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, closure_empty] at hcl
    exact Set.singleton_ne_empty y hcl.symm
  obtain ⟨z, hzy, hzk⟩ := hne
  rwa [Set.mem_singleton_iff.mp hzy] at hzk

/-- A `k`-scheme `Y` is a Jacobson `k`-scheme iff `JacobsonSpace Y` holds and every closed point
of `Y` belongs to `kPointSet k Y`. -/
theorem isJacobsonOver_iff_jacobsonSpace_and_closedPoints_subset (k : Type u) [Field k]
    (Y : Scheme.{u}) [Y.Over (Spec (.of k))] :
    IsJacobsonOver k Y ↔ JacobsonSpace Y ∧ closedPoints Y ⊆ kPointSet k Y := by
  refine ⟨fun _ ↦ ⟨IsJacobsonOver.jacobsonSpace k,
    IsJacobsonOver.closedPoints_eq_kPointSet.subset⟩, fun ⟨hJ, hsub⟩ ↦ ⟨fun {A} hA ↦ ?_⟩⟩
  refine Set.Subset.antisymm (hA.closure_subset_iff.mpr Set.inter_subset_left) ?_
  calc A = closure (A ∩ closedPoints Y) := (hJ.closure_inter_closedPoints hA).symm
    _ ⊆ closure (A ∩ kPointSet k Y) :=
        closure_mono (Set.inter_subset_inter_right A hsub)

/-- A `k`-scheme `Y` is a Jacobson `k`-scheme iff every nonempty locally closed subset of `Y`
contains a `k`-rational point. -/
theorem isJacobsonOver_iff_locallyClosed (k : Type u) [Field k] (Y : Scheme.{u})
    [Y.Over (Spec (.of k))] :
    IsJacobsonOver k Y ↔
      ∀ A : Set Y, A.Nonempty → IsLocallyClosed A → (A ∩ kPointSet k Y).Nonempty := by
  rw [isJacobsonOver_iff_jacobsonSpace_and_closedPoints_subset, jacobsonSpace_iff_locallyClosed]
  constructor
  · rintro ⟨hJ, hsub⟩ A hne hlc
    obtain ⟨y, hyA, hycl⟩ := hJ A hne hlc
    exact ⟨y, hyA, hsub hycl⟩
  · intro h
    refine ⟨fun A hne hlc ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨y, hyA, hyk⟩ := h A hne hlc
      exact ⟨y, hyA, kPointSet_subset_closedPoints k Y hyk⟩
    · obtain ⟨z, hz, hzk⟩ := h {y} (Set.singleton_nonempty y)
        (mem_closedPoints_iff.mp hy).isLocallyClosed
      rwa [Set.mem_singleton_iff.mp hz] at hzk

end IsJacobsonOverClass

/-! ### 3. Open-immersion permanence and Zariski open-cover locality -/

section Locality

/-- Any open subscheme `j : U ⟶ Y` over `Spec (.of k)` of a Jacobson `k`-scheme `Y` is again a
Jacobson `k`-scheme. -/
theorem IsJacobsonOver.of_isOpenImmersion (k : Type u) [Field k] {U Y : Scheme.{u}}
    [Scheme.Over U (Spec (.of k))] [Scheme.Over Y (Spec (.of k))] [IsJacobsonOver k Y]
    (j : U ⟶ Y) [IsOpenImmersion j] [j.IsOver (Spec (.of k))] :
    IsJacobsonOver k U := by
  have : JacobsonSpace Y := IsJacobsonOver.jacobsonSpace k
  have : JacobsonSpace U := JacobsonSpace.of_isOpenEmbedding j.isOpenEmbedding
  rw [isJacobsonOver_iff_jacobsonSpace_and_closedPoints_subset]
  refine ⟨this, ?_⟩
  rw [← j.isOpenEmbedding.preimage_closedPoints, ← IsOpenImmersion.preimage_kPointSet j]
  exact Set.preimage_mono (IsJacobsonOver.closedPoints_eq_kPointSet (k := k)).subset

/-- Every open subscheme `U : Y.Opens` of a Jacobson `k`-scheme `Y` is a Jacobson `k`-scheme. -/
theorem IsJacobsonOver.opens (k : Type u) [Field k] {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [IsJacobsonOver k Y] (U : Y.Opens) : IsJacobsonOver k U.toScheme :=
  have : U.ι.IsOver (Spec (.of k)) := ⟨U.ι_comp_over (Spec (.of k))⟩
  IsJacobsonOver.of_isOpenImmersion k U.ι

/-- Typeclass propagation of `IsJacobsonOver` to open subschemes `U : Y.Opens`. -/
instance instIsJacobsonOverOpens (k : Type u) [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] [IsJacobsonOver k Y] (U : Y.Opens) :
    IsJacobsonOver k U.toScheme :=
  IsJacobsonOver.opens k U

/-- Being a Jacobson `k`-scheme is local on any open cover `(U i)ᵢ` of `Y`. -/
theorem isJacobsonOver_iff_of_openCover (k : Type u) [Field k] {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] {ι : Type*} {U : ι → Y.Opens}
    (hU : TopologicalSpace.IsOpenCover U) :
    IsJacobsonOver k Y ↔ ∀ i, IsJacobsonOver k (U i).toScheme := by
  refine ⟨fun _ i ↦ IsJacobsonOver.opens k (U i), fun hcov ↦ ?_⟩
  have hJ : JacobsonSpace Y := by
    rw [hU.jacobsonSpace_iff]
    intro i
    exact IsJacobsonOver.jacobsonSpace k (Y := (U i).toScheme)
  rw [isJacobsonOver_iff_jacobsonSpace_and_closedPoints_subset]
  refine ⟨hJ, fun y hy ↦ ?_⟩
  obtain ⟨i, hyi⟩ := hU.exists_mem y
  let yi : (U i).toScheme := ⟨y, hyi⟩
  have hy_u : yi ∈ closedPoints (U i).toScheme := by
    change IsClosed ({yi} : Set (U i).toScheme)
    have hpre : (U i).ι ⁻¹' ({y} : Set Y) = {yi} := by
      ext z
      change z.1 = y ↔ z = yi
      exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    rw [← hpre]
    exact (mem_closedPoints_iff.mp hy).preimage (U i).ι.continuous
  have hy_k : yi ∈ kPointSet k (U i).toScheme :=
    (IsJacobsonOver.closedPoints_eq_kPointSet (k := k) (Y := (U i).toScheme)).subset hy_u
  rw [← kPointSet_preimage_opens k (U i)] at hy_k
  exact hy_k

end Locality

/-! ### 4. Determination of closed and open subsets by `kPointSet` -/

section TopologyDetermination

/-- On a Jacobson `k`-scheme `Y`, a closed subset `A` is contained in a closed subset `B`
whenever `A ∩ kPointSet k Y ⊆ B ∩ kPointSet k Y`. -/
theorem IsJacobsonOver.isClosed_subset_of_inter_kPointSet_subset {k : Type u} [Field k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsJacobsonOver k Y] {A B : Set Y}
    (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∩ kPointSet k Y ⊆ B ∩ kPointSet k Y) :
    A ⊆ B := by
  rw [← IsJacobsonOver.closure_inter_kPointSet (k := k) hA,
    ← IsJacobsonOver.closure_inter_kPointSet (k := k) hB]
  exact closure_mono h

/-- On a Jacobson `k`-scheme `Y`, two closed subsets `A, B` coincide whenever they have the same
`k`-rational points. -/
theorem IsJacobsonOver.isClosed_eq_of_inter_kPointSet_eq {k : Type u} [Field k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsJacobsonOver k Y] {A B : Set Y}
    (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∩ kPointSet k Y = B ∩ kPointSet k Y) :
    A = B :=
  Set.Subset.antisymm
    (IsJacobsonOver.isClosed_subset_of_inter_kPointSet_subset hA hB h.subset)
    (IsJacobsonOver.isClosed_subset_of_inter_kPointSet_subset hB hA h.symm.subset)

/-- On a Jacobson `k`-scheme `Y`, two open subsets `U₁, U₂ : Y.Opens` coincide whenever they
contain the same `k`-rational points. -/
theorem IsJacobsonOver.isOpen_eq_of_inter_kPointSet_eq {k : Type u} [Field k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [IsJacobsonOver k Y] {U₁ U₂ : Y.Opens}
    (h : (U₁ : Set Y) ∩ kPointSet k Y = (U₂ : Set Y) ∩ kPointSet k Y) :
    U₁ = U₂ := by
  have hc : (U₁ : Set Y)ᶜ ∩ kPointSet k Y = (U₂ : Set Y)ᶜ ∩ kPointSet k Y := by
    ext y
    constructor <;> rintro ⟨hyU, hyk⟩
    · refine ⟨fun hy₂ ↦ hyU ?_, hyk⟩
      have hmem : y ∈ (U₂ : Set Y) ∩ kPointSet k Y := ⟨hy₂, hyk⟩
      rw [← h] at hmem
      exact hmem.1
    · refine ⟨fun hy₁ ↦ hyU ?_, hyk⟩
      have hmem : y ∈ (U₁ : Set Y) ∩ kPointSet k Y := ⟨hy₁, hyk⟩
      rw [h] at hmem
      exact hmem.1
  exact Opens.ext <| compl_injective <|
    IsJacobsonOver.isClosed_eq_of_inter_kPointSet_eq U₁.isOpen.isClosed_compl
      U₂.isOpen.isClosed_compl hc

end TopologyDetermination

end PaperLib.AlgebraicGeometry.Scheme

/-! ### 5. Affine Jacobson `k`-schemes and varieties over algebraically closed fields -/

namespace PaperLib.Ideal

/-- In a Jacobson ring `R`, if `I` is radical and every maximal ideal containing `I` also
contains `J`, then `J ≤ I`. -/
theorem sInf_le_of_maximal_subset {R : Type*} [CommRing R] [IsJacobsonRing R]
    {I J : _root_.Ideal R} (hI : I.IsRadical)
    (h : {M : _root_.Ideal R | M.IsMaximal ∧ I ≤ M} ⊆
      {M : _root_.Ideal R | M.IsMaximal ∧ J ≤ M}) :
    J ≤ I := by
  calc J ≤ J.jacobson := _root_.Ideal.le_jacobson
    _ ≤ sInf {M : _root_.Ideal R | M.IsMaximal ∧ I ≤ M} :=
        le_sInf fun M hM ↦ sInf_le ⟨(h hM).2, (h hM).1⟩
    _ = I.jacobson := by
        congr 1; ext M; exact and_comm
    _ = I := IsJacobsonRing.out inferInstance hI

end PaperLib.Ideal

namespace PaperLib.PrimeSpectrum

private lemma mem_kPointSet_spec_of_bijective {k R : Type u} [Field k] [CommRing R]
    [Algebra k R] (m : MaximalSpectrum R)
    (hm : Function.Bijective (algebraMap k (R ⧸ m.asIdeal))) :
    m.toPrimeSpectrum ∈
      PaperLib.AlgebraicGeometry.Scheme.kPointSet k (Spec (.of R)) := by
  let e : k ≃ₐ[k] R ⧸ m.asIdeal := AlgEquiv.ofBijective (Algebra.ofId k (R ⧸ m.asIdeal)) hm
  let φ : R →ₐ[k] k := e.symm.toAlgHom.comp (_root_.Ideal.Quotient.mkₐ k m.asIdeal)
  let p :=
    (_root_.AlgebraicGeometry.Scheme.Hom.rationalPointSpecEquivAlgHom
      (k := k) (A := R) (L := k)).symm φ
  let pk : Spec (.of k) := IsLocalRing.closedPoint k
  have hpk : pk.asIdeal = (⊥ : _root_.Ideal k) := IsLocalRing.maximalIdeal_eq_bot
  refine ⟨p, _root_.PrimeSpectrum.ext ?_⟩
  change (p.hom pk).asIdeal = m.asIdeal
  rw [_root_.AlgebraicGeometry.Scheme.Hom.rationalPointSpecEquivAlgHom_symm_apply_hom,
    _root_.AlgebraicGeometry.Spec.map_apply, _root_.PrimeSpectrum.comap_asIdeal,
    CommRingCat.hom_ofHom, hpk]
  ext r
  rw [_root_.Ideal.mem_comap, _root_.Ideal.mem_bot]
  change e.symm (_root_.Ideal.Quotient.mk m.asIdeal r) = 0 ↔ r ∈ m.asIdeal
  rw [map_eq_zero_iff e.symm e.symm.injective, _root_.Ideal.Quotient.eq_zero_iff_mem]

/-- On `Spec (.of R)` for a Jacobson ring `R` whose maximal residue fields are all `k`-rational,
any closed subset `A` meeting `B` on `kPointSet k (Spec (.of R))` satisfies `A ⊆ B`. -/
theorem zeroLocus_subset_of_kPointSet_subset {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsJacobsonRing R]
    (hbij : ∀ m : MaximalSpectrum R, Function.Bijective (algebraMap k (R ⧸ m.asIdeal)))
    {A B : Set (Spec (.of R))} (hA : IsClosed A) (hB : IsClosed B)
    (h : A ∩ PaperLib.AlgebraicGeometry.Scheme.kPointSet k (Spec (.of R)) ⊆
      B ∩ PaperLib.AlgebraicGeometry.Scheme.kPointSet k (Spec (.of R))) :
    A ⊆ B := by
  obtain ⟨I, hIrad, rfl⟩ := (_root_.PrimeSpectrum.isClosed_iff_zeroLocus_radical_ideal A).mp hA
  obtain ⟨J, rfl⟩ := (_root_.PrimeSpectrum.isClosed_iff_zeroLocus_ideal B).mp hB
  refine _root_.PrimeSpectrum.zeroLocus_anti_mono_ideal
    (PaperLib.Ideal.sInf_le_of_maximal_subset hIrad fun M ⟨hM, hIM⟩ ↦ ?_)
  let m : MaximalSpectrum R := ⟨M, hM⟩
  have hmA : m.toPrimeSpectrum ∈ _root_.PrimeSpectrum.zeroLocus (I : Set R) := hIM
  have hmk : m.toPrimeSpectrum ∈
      PaperLib.AlgebraicGeometry.Scheme.kPointSet k (Spec (.of R)) :=
    mem_kPointSet_spec_of_bijective m (hbij m)
  exact ⟨hM, (h ⟨hmA, hmk⟩).1⟩

end PaperLib.PrimeSpectrum

namespace PaperLib.AlgebraicGeometry.Scheme

section AffineJacobson

/-- An affine `k`-scheme `Spec (.of R)` is a Jacobson `k`-scheme iff `R` is a Jacobson ring and
for every maximal ideal `m` of `R`, `algebraMap k (R ⧸ m.asIdeal)` is bijective. -/
theorem isJacobsonOver_spec_iff (k R : Type u) [Field k] [CommRing R] [Algebra k R] :
    IsJacobsonOver k (Spec (.of R)) ↔
      IsJacobsonRing R ∧
        ∀ m : MaximalSpectrum R, Function.Bijective (algebraMap k (R ⧸ m.asIdeal)) := by
  constructor
  · intro hJ
    refine ⟨PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mpr
      (IsJacobsonOver.jacobsonSpace k (Y := Spec (.of R))), fun m ↦ ?_⟩
    have hm_cl : m.toPrimeSpectrum ∈ closedPoints (Spec (.of R)) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal m.toPrimeSpectrum).mpr m.isMaximal
    obtain ⟨p, hp⟩ := (IsJacobsonOver.closedPoints_eq_kPointSet (k := k)).subset hm_cl
    let p' : (Spec.map (CommRingCat.ofHom (algebraMap k R))).RationalPoint k :=
      ⟨p.hom, by rw [← specOverSpec_over]; exact p.comp_eq⟩
    let φ : R →ₐ[k] k :=
      _root_.AlgebraicGeometry.Scheme.Hom.rationalPointSpecEquivAlgHom
        (k := k) (A := R) (L := k) p'
    have hker : RingHom.ker φ.toRingHom = m.asIdeal := by
      let pk : Spec (.of k) := IsLocalRing.closedPoint k
      have hpk : pk.asIdeal = (⊥ : _root_.Ideal k) := IsLocalRing.maximalIdeal_eq_bot
      have hp' : Spec.map (CommRingCat.ofHom (φ : R →+* k)) pk = m.toPrimeSpectrum := by
        rw [_root_.AlgebraicGeometry.Scheme.Hom.specMap_rationalPointSpecEquivAlgHom p']
        exact hp
      have hid := congrArg PrimeSpectrum.asIdeal hp'
      rw [Spec.map_apply, PrimeSpectrum.comap_asIdeal, CommRingCat.hom_ofHom, hpk,
        ← RingHom.ker_eq_comap_bot] at hid
      exact hid
    let _ : Field (R ⧸ m.asIdeal) := _root_.Ideal.Quotient.field m.asIdeal
    let ψ : (R ⧸ m.asIdeal) →ₐ[k] k :=
      _root_.Ideal.Quotient.liftₐ m.asIdeal φ fun r hr ↦ by
        rw [← hker, RingHom.mem_ker] at hr
        exact hr
    refine ⟨RingHom.injective _, fun z ↦ ⟨ψ z, ?_⟩⟩
    apply ψ.toRingHom.injective
    exact AlgHom.commutes ψ (ψ z)
  · rintro ⟨_, hbij⟩
    refine ⟨fun {A} hA ↦ Set.Subset.antisymm (hA.closure_subset_iff.mpr Set.inter_subset_left) ?_⟩
    exact PaperLib.PrimeSpectrum.zeroLocus_subset_of_kPointSet_subset hbij hA isClosed_closure
      (Set.subset_inter (subset_closure) Set.inter_subset_right)

/-- On an affine Jacobson `k`-scheme `Spec (.of R)`, `kPointSet k (Spec (.of R))` is
Zariski dense. -/
theorem dense_kPointSet_spec (k R : Type u) [Field k] [CommRing R] [Algebra k R]
    [IsJacobsonRing R]
    (hbij : ∀ m : MaximalSpectrum R, Function.Bijective (algebraMap k (R ⧸ m.asIdeal))) :
    Dense (kPointSet k (Spec (.of R))) := by
  have hJ : IsJacobsonOver k (Spec (.of R)) :=
    (isJacobsonOver_spec_iff k R).mpr ⟨inferInstance, hbij⟩
  rw [dense_iff_closure_eq]
  simpa using IsJacobsonOver.closure_inter_kPointSet (k := k) (isClosed_univ (X := Spec (.of R)))

/-- On an integral affine Jacobson `k`-scheme `Spec (.of R)`, the `k`-rational points in any
nonempty open subset `U` are Zariski dense. -/
theorem dense_inter_kPointSet_of_isDomain (k R : Type u) [Field k] [CommRing R] [IsDomain R]
    [Algebra k R] [IsJacobsonRing R]
    (hbij : ∀ m : MaximalSpectrum R, Function.Bijective (algebraMap k (R ⧸ m.asIdeal)))
    {U : Set (Spec (.of R))} (hU : IsOpen U) (hne : U.Nonempty) :
    Dense (U ∩ kPointSet k (Spec (.of R))) := by
  have hJ : IsJacobsonOver k (Spec (.of R)) :=
    (isJacobsonOver_spec_iff k R).mpr ⟨inferInstance, hbij⟩
  have hcl : closure (U ∩ kPointSet k (Spec (.of R))) = closure U := by
    rw [← IsJacobsonOver.closedPoints_eq_kPointSet (k := k)]
    exact JacobsonSpace.closure_inter_closedPoints_eq_closure hU.isLocallyClosed
  rw [dense_iff_closure_eq, hcl]
  exact (hU.dense hne).closure_eq

/-- On an affine Jacobson `k`-scheme `Spec (.of R)`, intersecting a closed irreducible subset `A`
with `kPointSet k (Spec (.of R))` yields an irreducible set. -/
theorem isIrreducible_inter_kPointSet_of_isClosed (k R : Type u) [Field k] [CommRing R]
    [Algebra k R] [IsJacobsonRing R]
    (hbij : ∀ m : MaximalSpectrum R, Function.Bijective (algebraMap k (R ⧸ m.asIdeal)))
    {A : Set (Spec (.of R))} (hA : IsClosed A) (hAirr : IsIrreducible A) :
    IsIrreducible (A ∩ kPointSet k (Spec (.of R))) := by
  have hJ : IsJacobsonOver k (Spec (.of R)) :=
    (isJacobsonOver_spec_iff k R).mpr ⟨inferInstance, hbij⟩
  rwa [← isIrreducible_iff_closure, IsJacobsonOver.closure_inter_kPointSet (k := k) hA]

end AffineJacobson

end PaperLib.AlgebraicGeometry.Scheme

namespace PaperLib.AlgebraicGeometry

/-- Over an algebraically closed field `k`, every `k`-scheme locally of finite type is a Jacobson
`k`-scheme. -/
theorem LocallyOfFiniteType.isJacobsonOver (k : Type u) [Field k] [IsAlgClosed k]
    (Y : _root_.AlgebraicGeometry.Scheme.{u}) [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] :
    PaperLib.AlgebraicGeometry.Scheme.IsJacobsonOver k Y := by
  rw [PaperLib.AlgebraicGeometry.Scheme.isJacobsonOver_iff_jacobsonSpace_and_closedPoints_subset]
  exact ⟨_root_.AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace (Y ↘ Spec (.of k)),
    (PaperLib.AlgebraicGeometry.Scheme.kPointSet_eq_closedPoints_of_locallyOfFiniteType k
      Y).superset⟩

end PaperLib.AlgebraicGeometry

namespace PaperLib.AlgebraicGeometry.Scheme

/-- Over an algebraically closed field `k`, every algebraic variety over `k` is a Jacobson
`k`-scheme. -/
theorem IsVarietyOver.isJacobsonOver (k : Type u) [Field k] [IsAlgClosed k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [hX : X.IsVarietyOver k] :
    IsJacobsonOver k X :=
  have : LocallyOfFiniteType (X ↘ Spec (.of k)) := hX.toLocallyOfFiniteType
  PaperLib.AlgebraicGeometry.LocallyOfFiniteType.isJacobsonOver k X

/-! ### 6. Surjectivity from `k`-rational points -/

section Surjectivity

/-- **Surjectivity from `k`-rational points**: if `π : X ⟶ Y` is a morphism from a Noetherian
`k`-scheme `X` into a Jacobson `k`-scheme `Y` whose image of `kPointSet k X` covers
`kPointSet k Y`, then `π.base` is surjective on all scheme points of `Y`. -/
theorem Hom.surjective_of_isNoetherian_of_isJacobsonOver {k : Type u} [Field k]
    {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    (π : X ⟶ Y) [IsNoetherian X] [IsJacobsonOver k Y]
    (hcov : kPointSet k Y ⊆ π.base '' kPointSet k X) :
    Function.Surjective π.base := by
  intro y
  let C : Set Y := closure ({y} : Set Y)
  let Z : Set X := π.base ⁻¹' C
  have hZcl : IsClosed Z := isClosed_closure.preimage π.continuous
  obtain ⟨S, hSf, hScl, hSirr, hSZ⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZcl
  have hC_sub : C ⊆ ⋃ T ∈ S, closure (π.base '' T) := by
    have hCk : C ∩ kPointSet k Y ⊆ π.base '' Z := by
      rintro q ⟨hqC, hqk⟩
      obtain ⟨x, _, rfl⟩ := hcov hqk
      exact ⟨x, hqC, rfl⟩
    have hcl_sub : C ⊆ closure (π.base '' Z) := by
      calc C = closure (C ∩ kPointSet k Y) :=
            (IsJacobsonOver.closure_inter_kPointSet (k := k) isClosed_closure).symm
        _ ⊆ closure (π.base '' Z) := closure_mono hCk
    have himg : π.base '' Z = ⋃ T ∈ S, π.base '' T := by
      rw [hSZ, Set.image_sUnion]
      simp [Set.sUnion_eq_biUnion]
    rwa [himg, hSf.closure_biUnion] at hcl_sub
  obtain ⟨T, hTS, hyT⟩ := Set.mem_iUnion₂.mp (hC_sub (subset_closure (Set.mem_singleton y)))
  obtain ⟨x₀, hx₀_gen⟩ := QuasiSober.sober (hSirr T hTS) (hScl T hTS)
  have hx₀T : x₀ ∈ T := hx₀_gen.mem
  have hx₀Z : x₀ ∈ Z := hSZ ▸ Set.mem_sUnion_of_mem hx₀T hTS
  have hspec₁ : y ⤳ π.base x₀ := specializes_iff_mem_closure.mpr hx₀Z
  have hsub_cl : closure (π.base '' T) ⊆ closure ({π.base x₀} : Set Y) := by
    refine closure_minimal ?_ isClosed_closure
    calc π.base '' T = π.base '' closure ({x₀} : Set X) := by rw [← hx₀_gen]
      _ ⊆ closure (π.base '' ({x₀} : Set X)) := image_closure_subset_closure_image π.continuous
      _ = closure ({π.base x₀} : Set Y) := by rw [Set.image_singleton]
  have hspec₂ : π.base x₀ ⤳ y := specializes_iff_mem_closure.mpr (hsub_cl hyT)
  exact ⟨x₀, (hspec₂.antisymm hspec₁).eq⟩

/-- For a `k`-morphism `π : X ⟶ Y` (`[π.IsOver (Spec (.of k))]`) with `[IsNoetherian X]` and
`[IsJacobsonOver k Y]`, if `kPointSet k Y ⊆ π.base '' kPointSet k X`, then
`π.base` is surjective and `π.base '' kPointSet k X = kPointSet k Y`. -/
theorem Hom.surjective_and_image_kPointSet_eq_of_isNoetherian_of_isJacobsonOver
    {k : Type u} [Field k] {X Y : Scheme.{u}}
    [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
    (π : X ⟶ Y) [π.IsOver (Spec (.of k))] [IsNoetherian X] [IsJacobsonOver k Y]
    (hcov : kPointSet k Y ⊆ π.base '' kPointSet k X) :
    Function.Surjective π.base ∧ π.base '' kPointSet k X = kPointSet k Y :=
  ⟨Hom.surjective_of_isNoetherian_of_isJacobsonOver π hcov,
    Set.Subset.antisymm (Hom.kPointSet_mapsTo π).image_subset hcov⟩

end Surjectivity

/-! ### 7. Concrete positive and separating witnesses (under standard Lean axioms) -/

section Witnesses

/-- Positive witness: over any algebraically closed field `k`, the affine line `Spec (.of k[X])`
is a Jacobson `k`-scheme. -/
theorem isJacobsonOver_spec_polynomial (k : Type u) [Field k] [IsAlgClosed k] :
    IsJacobsonOver k (Spec (.of k[X])) := by
  have : LocallyOfFiniteType (Spec (.of k[X]) ↘ Spec (.of k)) := by
    rw [specOverSpec_over, HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType),
      CommRingCat.hom_ofHom, RingHom.finiteType_algebraMap]
    infer_instance
  exact PaperLib.AlgebraicGeometry.LocallyOfFiniteType.isJacobsonOver k (Spec (.of k[X]))

/-- Separation witness (1): `Spec (.of ℝ[X])` has a Jacobson underlying topological space, yet
fails to be a Jacobson `ℝ`-scheme due to the non-rational closed point `(X^2 + 1)`. -/
theorem jacobsonSpace_and_not_isJacobsonOver_real_polynomial :
    JacobsonSpace (Spec (.of ℝ[X])) ∧ ¬ IsJacobsonOver ℝ (Spec (.of ℝ[X])) := by
  refine ⟨inferInstance, fun hJ ↦ ?_⟩
  have hbij := ((isJacobsonOver_spec_iff ℝ ℝ[X]).mp hJ).2
  have hirr : Irreducible (Polynomial.X ^ 2 + 1 : ℝ[X]) := by
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun r hr ↦ ?_
    · have hdeg : (Polynomial.X ^ 2 + 1 : ℝ[X]).natDegree = 2 := by compute_degree!
      rw [hdeg]
      decide
    · have hr' : r ^ 2 + 1 = 0 := by simpa [Polynomial.IsRoot] using hr
      nlinarith [sq_nonneg r]
  let M : _root_.Ideal ℝ[X] := _root_.Ideal.span {(Polynomial.X ^ 2 + 1 : ℝ[X])}
  have hM : M.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  obtain ⟨r, hr⟩ := (hbij ⟨M, hM⟩).2 (_root_.Ideal.Quotient.mk M Polynomial.X)
  have hzero : algebraMap ℝ (ℝ[X] ⧸ M) (r ^ 2 + 1) = 0 := by
    rw [map_add, map_pow, map_one, hr, ← map_pow, ← map_one (_root_.Ideal.Quotient.mk M),
      ← map_add, _root_.Ideal.Quotient.eq_zero_iff_mem]
    exact _root_.Ideal.subset_span rfl
  let _ : Nontrivial (ℝ[X] ⧸ M) := _root_.Ideal.Quotient.nontrivial_iff.mpr hM.ne_top
  have hr0 : r ^ 2 + 1 = 0 := (RingHom.injective (algebraMap ℝ (ℝ[X] ⧸ M)))
    (hzero.trans (map_zero _).symm)
  nlinarith [sq_nonneg r]

/-- The principal ideal `(X) ⊂ ℚ[X]` is prime. -/
local instance instIsPrimeSpanXRat : (_root_.Ideal.span {(Polynomial.X : ℚ[X])}).IsPrime :=
  (_root_.Ideal.span_singleton_prime (Polynomial.X_ne_zero (R := ℚ))).mpr Polynomial.prime_X

/-- Separation witness (2): the spectrum of the discrete valuation ring `ℚ[X]_{(X)}` fails to be
a Jacobson `ℚ`-scheme because its underlying topological space is not Jacobson. -/
theorem not_isJacobsonOver_spec_localization_atPrime_rat_polynomial :
    ¬ IsJacobsonOver ℚ (Spec (.of (Localization.AtPrime
      (_root_.Ideal.span {(Polynomial.X : ℚ[X])})))) := by
  let p : _root_.Ideal ℚ[X] := _root_.Ideal.span {(Polynomial.X : ℚ[X])}
  let R := Localization.AtPrime p
  have : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R p
  have : IsDomain R := IsLocalization.isDomain_of_local_atPrime (P := p) inferInstance
  intro hJ
  have hJR : IsJacobsonRing R := PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mpr
    (IsJacobsonOver.jacobsonSpace ℚ (Y := Spec (.of R)))
  have hbot_jac : (⊥ : _root_.Ideal R).jacobson = ⊥ :=
    isJacobsonRing_iff_prime_eq.mp hJR ⊥ _root_.Ideal.isPrime_bot
  have hjac_max : (⊥ : _root_.Ideal R).jacobson = IsLocalRing.maximalIdeal R := by
    refine le_antisymm (sInf_le ⟨bot_le, IsLocalRing.maximalIdeal.isMaximal R⟩)
      (le_sInf fun M ⟨_, hM⟩ ↦ ?_)
    exact (IsLocalRing.eq_maximalIdeal hM).ge
  have hx_mem : algebraMap ℚ[X] R Polynomial.X ∈ IsLocalRing.maximalIdeal R :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff R p Polynomial.X).mpr
      (_root_.Ideal.mem_span_singleton_self _)
  rw [← hjac_max, hbot_jac, _root_.Ideal.mem_bot] at hx_mem
  have hinj : Function.Injective (algebraMap ℚ[X] R) :=
    IsLocalization.injective R p.primeCompl_le_nonZeroDivisors
  exact Polynomial.X_ne_zero (R := ℚ) (hinj (hx_mem.trans (map_zero _).symm))

end Witnesses

end PaperLib.AlgebraicGeometry.Scheme
