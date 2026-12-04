/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Sphere.ThricePuncturedSphere.Morphism.Basic
public import TauCeti.AlgebraicTopology.ThricePuncturedSphere.FilledCover.AnalyticBelyiPair

/-!
# Analytic Belyi Pair Morphism Equivalence, Rigidity, and Equal-Degree Invertibility

This module establishes the full and faithful equivalence between morphisms of analytic Belyi pairs
in arbitrary universes and covering morphisms of their monodromy permutation triples, deducing
unique lifting rigidity on unbranched points, finiteness and degree-boundedness of morphism sets,
degree divisibility, and automatic invertibility of endomorphisms and equal-degree morphisms. All
results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.AnalyticBelyiPair.Hom.toTripleHom`: induced permutation-triple morphism over `basePt`,
  with functoriality (`toTripleHom_id`, `toTripleHom_comp`).
* `PaperLib.AnalyticBelyiPair.Hom.eq_of_apply_eq`,
  `PaperLib.AnalyticBelyiPair.Hom.toTripleHom_injective`: unique lifting rigidity for Belyi
  morphisms.
* `PaperLib.AnalyticBelyiPair.homEquivTripleHom`: full and faithful equivalence between Belyi
  morphisms in arbitrary universes and monodromy permutation-triple morphisms, constructed via
  universe shrinking to a small covering model and branched-cover extension.
* `PaperLib.AnalyticBelyiPair.Hom.instFinite`, `PaperLib.AnalyticBelyiPair.Hom.natCard_le_degree`,
  `PaperLib.AnalyticBelyiPair.degree_β_dvd_of_nonempty_hom`: scoped finiteness, morphism count
  bound, and degree divisibility for Belyi morphisms.
* `PaperLib.AnalyticBelyiPair.Iso.toHomEquiv`,
  `PaperLib.AnalyticBelyiPair.Iso.toHomEquivOfDegreeEq`: automatic invertibility of Belyi
  endomorphisms and equal-degree morphisms.

## References

* E. Girondo and G. González-Diez, *Introduction to Compact Riemann Surfaces and Dessins
  d'Enfants* (2011), Cambridge University Press, DOI 10.1017/cbo9781139048910.
* G. V. Belyi, *On Galois extensions of a maximal cyclotomic field* (1980), Mathematics of the
  USSR-Izvestiya 14, DOI 10.1070/im1980v014n02abeh001096.
-/

public section
noncomputable section

open CategoryTheory Equiv Function OnePoint Set
open TauCeti TauCeti.RiemannSurface TauCeti.ThricePuncturedSphere

namespace PaperLib

namespace AnalyticBelyiPair.Hom

universe u v w

variable {P : TauCeti.AnalyticBelyiPair.{u}} {Q : TauCeti.AnalyticBelyiPair.{v}}
  {R : TauCeti.AnalyticBelyiPair.{w}} {k m n : ℕ}

/-- The covering morphism of monodromy triples induced by `f : P.Hom Q` over `basePt`. -/
@[expose] def toTripleHom (f : P.Hom Q) (ν : P.restrict ⁻¹' {basePt} ≃ Fin m)
    (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin n) :
    PermutationTriple.Hom (P.isCoveringMap_restrict.monodromyTriple ν)
      (Q.isCoveringMap_restrict.monodromyTriple ν') :=
  PaperLib.IsCoveringMap.monodromyTripleHom P.isCoveringMap_restrict ν Q.isCoveringMap_restrict ν'
    f.restrict f.restrict_comp_restrict

/-- Defining equation for `PaperLib.AnalyticBelyiPair.Hom.toTripleHom`. -/
theorem toTripleHom_def (f : P.Hom Q) (ν : P.restrict ⁻¹' {basePt} ≃ Fin m)
    (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin n) :
    (toTripleHom f ν ν' : Fin m → Fin n) =
      fun i ↦ ν' (fiberMap f.restrict f.restrict_comp_restrict basePt (ν.symm i)) := rfl

/-- Pointwise evaluation of `PaperLib.AnalyticBelyiPair.Hom.toTripleHom` on a sheet index
`i : Fin m`. -/
@[simp, grind =] theorem toTripleHom_apply (f : P.Hom Q) (ν : P.restrict ⁻¹' {basePt} ≃ Fin m)
    (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin n) (i : Fin m) :
    toTripleHom f ν ν' i =
      ν' (fiberMap f.restrict f.restrict_comp_restrict basePt (ν.symm i)) := rfl

/-- Mapping the `i`-th sheet point of `P.X` over `basePt` under `f` recovers the
`(toTripleHom f ν ν' i)`-th sheet point of `Q.X`. -/
theorem coe_symm_toTripleHom_apply (f : P.Hom Q) (ν : P.restrict ⁻¹' {basePt} ≃ Fin m)
    (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin n) (i : Fin m) :
    ((ν'.symm (toTripleHom f ν ν' i) : Q.restrict ⁻¹' {basePt}).1 : Q.X) = f (ν.symm i).1.1 := by
  rw [toTripleHom_apply, symm_apply_apply, fiberMap_apply_coe,
    TauCeti.AnalyticBelyiPair.Hom.coe_restrict_apply]

/-- The identity morphism on an analytic Belyi pair induces the identity triple morphism. -/
@[simp] theorem toTripleHom_id (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    toTripleHom (TauCeti.AnalyticBelyiPair.Hom.id P) ν ν =
      PermutationTriple.Hom.id (P.isCoveringMap_restrict.monodromyTriple ν) := by
  refine PermutationTriple.Hom.ext fun i ↦ ν.symm.injective (Subtype.ext (Subtype.ext ?_))
  rw [coe_symm_toTripleHom_apply, TauCeti.AnalyticBelyiPair.Hom.coe_id, id_eq,
    PermutationTriple.Hom.id_apply]

/-- Composition of Belyi morphisms induces composition of permutation-triple morphisms. -/
theorem toTripleHom_comp (g : Q.Hom R) (f : P.Hom Q) (ν : P.restrict ⁻¹' {basePt} ≃ Fin m)
    (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin n) (ν'' : R.restrict ⁻¹' {basePt} ≃ Fin k) :
    toTripleHom (g.comp f) ν ν'' = (toTripleHom g ν' ν'').comp (toTripleHom f ν ν') := by
  refine PermutationTriple.Hom.ext fun i ↦ ν''.symm.injective (Subtype.ext (Subtype.ext ?_))
  rw [coe_symm_toTripleHom_apply, PermutationTriple.Hom.comp_apply, coe_symm_toTripleHom_apply,
    coe_symm_toTripleHom_apply, TauCeti.AnalyticBelyiPair.Hom.comp_apply]

end AnalyticBelyiPair.Hom

section BelyiEquivalence

universe u v

namespace AnalyticBelyiPair

section Rigidity

variable {P : TauCeti.AnalyticBelyiPair.{u}} {Q : TauCeti.AnalyticBelyiPair.{v}}

/-- **Unique lifting rigidity for Belyi morphisms.** Two morphisms `f g : P.Hom Q` agreeing at a
single unbranched point `x ∈ P.β ⁻¹' Set.range toOnePoint` are equal everywhere on `P.X`. -/
theorem Hom.eq_of_apply_eq {f g : P.Hom Q} {x : P.X}
    (hx : x ∈ P.β ⁻¹' Set.range toOnePoint) (h : f x = g x) : f = g := by
  have hres : ⇑f.restrict = ⇑g.restrict :=
    Q.isCoveringMap_restrict.eq_of_comp_eq f.restrict.continuous g.restrict.continuous
      (f.restrict_comp_restrict.trans g.restrict_comp_restrict.symm) ⟨x, hx⟩
      (Subtype.ext (by
        rw [TauCeti.AnalyticBelyiPair.Hom.coe_restrict_apply,
          TauCeti.AnalyticBelyiPair.Hom.coe_restrict_apply, h]))
  refine TauCeti.AnalyticBelyiPair.Hom.ext (congrFun <| Continuous.ext_on
    (P.toTopBranchedCover rfl).dense_preimage_range f.continuous g.continuous fun z hz ↦ ?_)
  simpa only [TauCeti.AnalyticBelyiPair.Hom.coe_restrict_apply] using
    congrArg Subtype.val (congrFun hres ⟨z, hz⟩)

/-- `PaperLib.AnalyticBelyiPair.Hom.toTripleHom` is injective for any fiber numberings
`ν` and `ν'`. -/
theorem Hom.toTripleHom_injective {m n : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m)
    (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin n) :
    Injective fun f : P.Hom Q ↦ Hom.toTripleHom f ν ν' := fun f g hfg ↦ by
  let i₀ : Fin m := ⟨0, P.degree_β_eq_of_restrict_preimage_singleton_equiv ν ▸ degree_pos P.β⟩
  have hi := congrArg (fun k ↦ ((ν'.symm k : Q.restrict ⁻¹' {basePt}).1 : Q.X))
    (DFunLike.congr_fun hfg i₀)
  rw [Hom.coe_symm_toTripleHom_apply, Hom.coe_symm_toTripleHom_apply] at hi
  exact Hom.eq_of_apply_eq (ν.symm i₀).1.2 hi

end Rigidity

section ShrinkModel

private theorem small_restrict_domain (P : TauCeti.AnalyticBelyiPair.{u}) {m : ℕ}
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) : Small.{0} (P.β ⁻¹' range toOnePoint) := by
  have (z : ThricePuncturedSphere) : Small.{0} {e // P.restrict e = z} :=
    small_of_injective (f := fun e : {e // P.restrict e = z} ↦
      ν (P.isCoveringMap_restrict.monodromy (.mk (PathConnectedSpace.somePath z basePt))
        ⟨e.1, e.2⟩)) fun _ _ h ↦ Subtype.ext <| congrArg Subtype.val
        ((P.isCoveringMap_restrict.monodromy_bijective _).1 (ν.injective h))
  exact small_of_surjective (Equiv.sigmaFiberEquiv P.restrict).surjective

private def shrinkSpace (P : TauCeti.AnalyticBelyiPair.{u}) {m : ℕ}
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) : TopCat.{0} :=
  have := small_restrict_domain P ν
  @TopCat.of (Shrink.{0} (P.β ⁻¹' range toOnePoint))
    (.induced (equivShrink (P.β ⁻¹' range toOnePoint)).symm inferInstance)

private def shrinkHomeomorph (P : TauCeti.AnalyticBelyiPair.{u}) {m : ℕ}
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) : shrinkSpace P ν ≃ₜ P.β ⁻¹' range toOnePoint :=
  have := small_restrict_domain P ν
  @Equiv.toHomeomorphOfIsInducing (shrinkSpace P ν) (P.β ⁻¹' range toOnePoint) _ _
    (equivShrink (P.β ⁻¹' range toOnePoint)).symm ⟨rfl⟩

private def shrinkNumberedCover (P : TauCeti.AnalyticBelyiPair.{u}) {m : ℕ}
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    TauCeti.ConnectedFiberNumberedCover (X := TopCat.of ThricePuncturedSphere) basePt m :=
  have : ConnectedSpace (shrinkSpace P ν) :=
    (shrinkHomeomorph P ν).symm.surjective.connectedSpace (shrinkHomeomorph P ν).symm.continuous
  ⟨TauCeti.ConnectedCoveringSpace.mk
      (TopCat.ofHom ⟨P.restrict ∘ shrinkHomeomorph P ν,
        P.isCoveringMap_restrict.continuous.comp (shrinkHomeomorph P ν).continuous⟩)
      (P.isCoveringMap_restrict.comp_homeomorph (shrinkHomeomorph P ν)),
    (Deck.fiberMap (shrinkHomeomorph P ν) (fun _ ↦ rfl) basePt).toEquiv.trans ν⟩

private theorem connectedTriple_shrinkNumberedCover (P : TauCeti.AnalyticBelyiPair.{u}) {m : ℕ}
    (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) :
    ((shrinkNumberedCover P ν).connectedTriple : PermutationTriple m) =
      P.isCoveringMap_restrict.monodromyTriple ν := by
  rw [TauCeti.ConnectedFiberNumberedCover.coe_connectedTriple]
  exact ((shrinkNumberedCover P ν).cover.isCoveringMap_proj.monodromyTriple_eq_of_comp_eq
    (shrinkNumberedCover P ν).ν P.isCoveringMap_restrict ν
    ⟨shrinkHomeomorph P ν, (shrinkHomeomorph P ν).continuous⟩ rfl
    fun e ↦ congrArg ν (Subtype.ext (fiberMap_apply_coe (shrinkHomeomorph P ν) rfl basePt e))).symm

private def shrinkCoverHom {P : TauCeti.AnalyticBelyiPair.{u}} {Q : TauCeti.AnalyticBelyiPair.{v}}
    {m n : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin n)
    (φ : PermutationTriple.Hom (P.isCoveringMap_restrict.monodromyTriple ν)
      (Q.isCoveringMap_restrict.monodromyTriple ν')) :
    (shrinkNumberedCover P ν).cover ⟶ (shrinkNumberedCover Q ν').cover :=
  (PaperLib.ConnectedFiberNumberedCover.homEquivTripleHom
    (shrinkNumberedCover P ν) (shrinkNumberedCover Q ν')).symm
    ⟨φ, fun i ↦ by
        rw [connectedTriple_shrinkNumberedCover, connectedTriple_shrinkNumberedCover]
        exact φ.map_σ0 i,
      fun i ↦ by
        rw [connectedTriple_shrinkNumberedCover, connectedTriple_shrinkNumberedCover]
        exact φ.map_σ1 i⟩

private def unbranchedMapOfTripleHom {P : TauCeti.AnalyticBelyiPair.{u}}
    {Q : TauCeti.AnalyticBelyiPair.{v}} {m n : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m)
    (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin n)
    (φ : PermutationTriple.Hom (P.isCoveringMap_restrict.monodromyTriple ν)
      (Q.isCoveringMap_restrict.monodromyTriple ν')) :
    C(P.β ⁻¹' range toOnePoint, Q.β ⁻¹' range toOnePoint) :=
  (⟨shrinkHomeomorph Q ν', (shrinkHomeomorph Q ν').continuous⟩ :
      C(((shrinkNumberedCover Q ν').cover : TopCat), Q.β ⁻¹' range toOnePoint)).comp
    ((shrinkCoverHom ν ν' φ).hom.left.hom.comp
      ⟨(shrinkHomeomorph P ν).symm, (shrinkHomeomorph P ν).symm.continuous⟩)

private theorem π_unbranchedMapOfTripleHom {P : TauCeti.AnalyticBelyiPair.{u}}
    {Q : TauCeti.AnalyticBelyiPair.{v}} {m n : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m)
    (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin n)
    (φ : PermutationTriple.Hom (P.isCoveringMap_restrict.monodromyTriple ν)
      (Q.isCoveringMap_restrict.monodromyTriple ν')) (z : P.β ⁻¹' range toOnePoint) :
    (Q.toTopBranchedCover rfl).π (unbranchedMapOfTripleHom ν ν' φ z).1 =
      (P.toTopBranchedCover rfl).π z.1 := by
  let g₀ := shrinkCoverHom ν ν' φ
  let hP := shrinkHomeomorph P ν
  have h1 : Q.restrict (unbranchedMapOfTripleHom ν ν' φ z) =
      (shrinkNumberedCover Q ν').cover.proj (g₀.hom.left (hP.symm z)) := rfl
  have hproj : (shrinkNumberedCover Q ν').cover.proj (g₀.hom.left (hP.symm z)) =
      (shrinkNumberedCover P ν).cover.proj (hP.symm z) :=
    (TopCat.comp_app g₀.hom.left (shrinkNumberedCover Q ν').cover.proj (hP.symm z)).symm.trans
      (ConcreteCategory.congr_hom (CoveringSpace.FullSubcategory.w g₀) (hP.symm z))
  rw [TauCeti.AnalyticBelyiPair.toTopBranchedCover_π_apply,
    TauCeti.AnalyticBelyiPair.toTopBranchedCover_π_apply, ← Q.coe_restrict_apply,
    ← P.coe_restrict_apply, h1.trans (hproj.trans (congrArg P.restrict (hP.apply_symm_apply z)))]

private theorem unbranchedMapOfTripleHom_apply_symm
    {P : TauCeti.AnalyticBelyiPair.{u}} {Q : TauCeti.AnalyticBelyiPair.{v}}
    {m n : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin n)
    (φ : PermutationTriple.Hom (P.isCoveringMap_restrict.monodromyTriple ν)
      (Q.isCoveringMap_restrict.monodromyTriple ν')) (i : Fin m) :
    (unbranchedMapOfTripleHom ν ν' φ (ν.symm i).1).1 = (ν'.symm (φ i)).1.1 := by
  have hsymmP : (shrinkHomeomorph P ν).symm (ν.symm i).1 = ((shrinkNumberedCover P ν).ν.symm i).1 :=
    rfl
  change (shrinkHomeomorph Q ν' ((shrinkCoverHom ν ν' φ).hom.left
    ((shrinkHomeomorph P ν).symm (ν.symm i).1))).1 = (ν'.symm (φ i)).1.1
  rw [hsymmP, shrinkCoverHom, PaperLib.ConnectedFiberNumberedCover.homEquivTripleHom_symm_apply_coe]
  exact congrArg Subtype.val ((shrinkHomeomorph Q ν').apply_symm_apply (ν'.symm (φ i)).1)

private def homOfTripleHom {P : TauCeti.AnalyticBelyiPair.{u}} {Q : TauCeti.AnalyticBelyiPair.{v}}
    {m n : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m) (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin n)
    (φ : PermutationTriple.Hom (P.isCoveringMap_restrict.monodromyTriple ν)
      (Q.isCoveringMap_restrict.monodromyTriple ν')) : P.Hom Q :=
  TauCeti.AnalyticBelyiPair.Hom.ofContinuous
    ((P.toTopBranchedCover rfl).extend (Y := Q.toTopBranchedCover rfl)
      (unbranchedMapOfTripleHom ν ν' φ) (π_unbranchedMapOfTripleHom ν ν' φ)).continuous
    fun x ↦ TopBranchedCover.π_extend_apply
      (X := P.toTopBranchedCover rfl) (Y := Q.toTopBranchedCover rfl)
      (unbranchedMapOfTripleHom ν ν' φ) (π_unbranchedMapOfTripleHom ν ν' φ) x

private theorem homOfTripleHom_apply_symm {P : TauCeti.AnalyticBelyiPair.{u}}
    {Q : TauCeti.AnalyticBelyiPair.{v}} {m n : ℕ} (ν : P.restrict ⁻¹' {basePt} ≃ Fin m)
    (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin n)
    (φ : PermutationTriple.Hom (P.isCoveringMap_restrict.monodromyTriple ν)
      (Q.isCoveringMap_restrict.monodromyTriple ν')) (i : Fin m) :
    homOfTripleHom ν ν' φ (ν.symm i).1.1 = (ν'.symm (φ i)).1.1 :=
  (congrFun (TauCeti.AnalyticBelyiPair.Hom.coe_ofContinuous _ _) (ν.symm i).1.1).trans <|
    (TopBranchedCover.extend_apply_val
      (X := P.toTopBranchedCover rfl) (Y := Q.toTopBranchedCover rfl)
      (unbranchedMapOfTripleHom ν ν' φ) (π_unbranchedMapOfTripleHom ν ν' φ)
      (ν.symm i).1).trans (unbranchedMapOfTripleHom_apply_symm ν ν' φ i)

end ShrinkModel

section EquivalenceAPI

variable {P : TauCeti.AnalyticBelyiPair.{u}} {Q : TauCeti.AnalyticBelyiPair.{v}} {m n : ℕ}

/-- **Full and faithful equivalence for analytic Belyi pairs.** Morphisms `P.Hom Q` in arbitrary
universes correspond bijectively to covering morphisms between their monodromy triples. -/
def homEquivTripleHom (ν : P.restrict ⁻¹' {basePt} ≃ Fin m)
    (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin n) :
    P.Hom Q ≃
      PermutationTriple.Hom (P.isCoveringMap_restrict.monodromyTriple ν)
        (Q.isCoveringMap_restrict.monodromyTriple ν') :=
  ⟨fun f ↦ Hom.toTripleHom f ν ν', homOfTripleHom ν ν',
    fun f ↦ Hom.toTripleHom_injective ν ν' <| PermutationTriple.Hom.ext fun i ↦
      ν'.symm.injective <| Subtype.ext <| Subtype.ext <| by
        rw [Hom.coe_symm_toTripleHom_apply, homOfTripleHom_apply_symm,
          Hom.coe_symm_toTripleHom_apply],
    fun φ ↦ PermutationTriple.Hom.ext fun i ↦
      ν'.symm.injective <| Subtype.ext <| Subtype.ext <| by
        rw [Hom.coe_symm_toTripleHom_apply, homOfTripleHom_apply_symm]⟩

/-- Forward map of `homEquivTripleHom` coincides with
`PaperLib.AnalyticBelyiPair.Hom.toTripleHom`. -/
@[simp] theorem homEquivTripleHom_apply (ν : P.restrict ⁻¹' {basePt} ≃ Fin m)
    (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin n) (f : P.Hom Q) :
    homEquivTripleHom ν ν' f = Hom.toTripleHom f ν ν' := (rfl)

/-- Applying `toTripleHom` to `(homEquivTripleHom ν ν').symm φ` recovers `φ`. -/
@[simp] theorem toTripleHom_homEquivTripleHom_symm (ν : P.restrict ⁻¹' {basePt} ≃ Fin m)
    (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin n)
    (φ : PermutationTriple.Hom (P.isCoveringMap_restrict.monodromyTriple ν)
      (Q.isCoveringMap_restrict.monodromyTriple ν')) :
    Hom.toTripleHom ((homEquivTripleHom ν ν').symm φ) ν ν' = φ :=
  (homEquivTripleHom ν ν').apply_symm_apply φ

/-- Action of `(homEquivTripleHom ν ν').symm φ` on the `i`-th sheet point of `P.X` over
`basePt`. -/
@[simp] theorem homEquivTripleHom_symm_apply (ν : P.restrict ⁻¹' {basePt} ≃ Fin m)
    (ν' : Q.restrict ⁻¹' {basePt} ≃ Fin n)
    (φ : PermutationTriple.Hom (P.isCoveringMap_restrict.monodromyTriple ν)
      (Q.isCoveringMap_restrict.monodromyTriple ν')) (i : Fin m) :
    (homEquivTripleHom ν ν').symm φ (ν.symm i).1.1 = (ν'.symm (φ i)).1.1 :=
  homOfTripleHom_apply_symm ν ν' φ i

namespace Hom

/-- Morphisms `P.Hom Q` between any two analytic Belyi pairs form a finite type. -/
scoped instance instFinite : Finite (P.Hom Q) :=
  let ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  let ⟨ν'⟩ := Q.nonempty_restrict_preimage_singleton_equiv basePt
  Finite.of_equiv _ (homEquivTripleHom ν ν').symm

/-- **Morphism count bound.** `Nat.card (P.Hom Q) ≤ RiemannSurface.degree Q.β`. -/
theorem natCard_le_degree : Nat.card (P.Hom Q) ≤ degree Q.β := by
  obtain ⟨ν⟩ := P.nonempty_restrict_preimage_singleton_equiv basePt
  obtain ⟨ν'⟩ := Q.nonempty_restrict_preimage_singleton_equiv basePt
  rw [Nat.card_congr (homEquivTripleHom ν ν'), Nat.card_eq_fintype_card]
  exact PermutationTriple.card_hom_le_of_isConnected
    (P.isCoveringMap_restrict.isConnected_monodromyTriple ν)

end Hom

/-- If `P.Hom Q` is nonempty, the degree of `Q.β` divides the degree of `P.β`. -/
theorem degree_β_dvd_of_nonempty_hom (h : Nonempty (P.Hom Q)) : degree Q.β ∣ degree P.β :=
  let ⟨f⟩ := h; f.degree_β_dvd

end EquivalenceAPI

/-- Every endomorphism `P.Hom P` of an analytic Belyi pair is an automorphism `P.Iso P`. -/
@[expose] def Iso.toHomEquiv (P : TauCeti.AnalyticBelyiPair.{u}) : P.Iso P ≃ P.Hom P :=
  ⟨fun e ↦ e.toHom, fun f ↦ f.toIso rfl, fun e ↦ e.toIso_toHom rfl, fun f ↦ f.toHom_toIso rfl⟩

/-- Forward map of `Iso.toHomEquiv` sends an automorphism `e` to `e.toHom`. -/
@[simp] theorem Iso.toHomEquiv_apply (P : TauCeti.AnalyticBelyiPair.{u}) (e : P.Iso P) :
    Iso.toHomEquiv P e = e.toHom := rfl

/-- Inverse map of `Iso.toHomEquiv` upgrades an endomorphism `f` to `f.toIso rfl`. -/
@[simp] theorem Iso.toHomEquiv_symm_apply (P : TauCeti.AnalyticBelyiPair.{u}) (f : P.Hom P) :
    (Iso.toHomEquiv P).symm f = f.toIso rfl := rfl

/-- Between analytic Belyi pairs of equal degree, every morphism is an isomorphism. -/
@[expose] def Iso.toHomEquivOfDegreeEq {P Q : TauCeti.AnalyticBelyiPair.{u}}
    (h : degree P.β = degree Q.β) : P.Iso Q ≃ P.Hom Q :=
  ⟨fun e ↦ e.toHom, fun f ↦ f.toIso h, fun e ↦ e.toIso_toHom h, fun f ↦ f.toHom_toIso h⟩

/-- Forward map of `Iso.toHomEquivOfDegreeEq` sends an isomorphism `e` to `e.toHom`. -/
@[simp] theorem Iso.toHomEquivOfDegreeEq_apply {P Q : TauCeti.AnalyticBelyiPair.{u}}
    (h : degree P.β = degree Q.β) (e : P.Iso Q) : Iso.toHomEquivOfDegreeEq h e = e.toHom := rfl

/-- Inverse map of `Iso.toHomEquivOfDegreeEq` upgrades an equal-degree morphism `f` to
`f.toIso h`. -/
@[simp] theorem Iso.toHomEquivOfDegreeEq_symm_apply {P Q : TauCeti.AnalyticBelyiPair.{u}}
    (h : degree P.β = degree Q.β) (f : P.Hom Q) :
    (Iso.toHomEquivOfDegreeEq h).symm f = f.toIso h := rfl

end AnalyticBelyiPair

end BelyiEquivalence

end PaperLib
