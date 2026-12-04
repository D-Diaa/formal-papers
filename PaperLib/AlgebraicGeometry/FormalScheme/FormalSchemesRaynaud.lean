/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.FormalScheme.Basic
public import PaperLib.AlgebraicGeometry.FormalScheme.Thickening
public import PaperLib.AlgebraicGeometry.Rigid.Space
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Composition

import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

/-!
# Adic Formal Schemes, Admissible Ideals, Zariski–Riemann Limits, and Raynaud Generic Fibers

Develops the foundational algebraic-geometric interface linking adic formal schemes over valuation
and adic base rings, admissible formal blow-up ideals, generic-locus multiplicative systems,
Zariski–Riemann projective limits of dominated model spaces, and Raynaud's affine generic-fiber
functor into classical rigid-analytic spaces, proved under standard Lean axioms:

1. **Affine formal spectra in `FormalScheme`, special-fiber immersions, and formal fibers**
   (`PaperLib.AlgebraicGeometry.FormalScheme.spfObj`,
   `PaperLib.AlgebraicGeometry.FormalScheme.spfMap`,
   `PaperLib.AlgebraicGeometry.FormalScheme.affineSpecialFiber`,
   `PaperLib.AlgebraicGeometry.FormalScheme.fromAffineSpecialFiber`,
   `PaperLib.AlgebraicGeometry.FormalScheme.formalFiber`): lifts `TauCeti.FormalScheme`
   affine spectra `Spf A` and continuous ring homomorphisms functorially into the bundled category
   `AlgebraicGeometry.FormalScheme`, embeds special fibers `Spec (A ⧸ I)` via
   `Scheme.toFormalSchemeFunctor`, and establishes the algebra of point-set formal fibers
   `formalFiber π s` (functoriality, pairwise disjointness, partition of the source, and open
   neighborhood localization).
2. **Admissible formal blow-up ideals (`PaperLib.AlgebraicGeometry.IsAdmissibleFormalIdeal`)**:
   characterizes finitely generated ideals open for an ideal of definition `I`
   (`J.FG ∧ ∃ n, I ^ n ≤ J`), proving closure under top, finite suprema, ideal products, powers,
   and ring-homomorphism extensions, together with non-admissibility of the zero ideal whenever
   `I` is non-nilpotent.
3. **Generic-open isomorphism systems on models over a base
   (`PaperLib.AlgebraicGeometry.modelGenericOpen`,
   `PaperLib.AlgebraicGeometry.modelGenericScheme`,
   `PaperLib.AlgebraicGeometry.modelGenericFunctor`,
   `PaperLib.AlgebraicGeometry.IsGenericLocusIso`,
   `PaperLib.AlgebraicGeometry.genericLocusIsoProp`)**:
   defines the preimage open subscheme over a distinguished open `U ⊆ S` of a base scheme, proves
   functoriality via `Scheme.Hom.resLE`, and establishes that morphisms inducing isomorphisms over
   `U` form a multiplicative `MorphismProperty` satisfying two-out-of-three and localization
   inversion.
4. **Zariski–Riemann projective limits (`PaperLib.AlgebraicGeometry.ZariskiRiemannSpace`,
   `PaperLib.AlgebraicGeometry.zrProj`, `PaperLib.AlgebraicGeometry.zrContinuousMapEquiv`)**:
   realizes the projective limit of any diagram `D : J ⥤ TopCat` of model spaces with its universal
   mapping equivalence for continuous maps, specialization characterization, closedness in Tychonoff
   products of Hausdorff models, and compactness/Hausdorffness for compact Hausdorff model towers.
5. **Raynaud affine generic fiber & `p`-adic separation examples
   (`PaperLib.AlgebraicGeometry.raynaudAffineGenericFiber`,
   `PaperLib.AlgebraicGeometry.raynaudAffineGenericFiberMap`,
   `PaperLib.AlgebraicGeometry.raynaudAffineGenericFiberHomEquiv`)**: bridges affinoid
   algebras over a complete ultrametric field `K` to `TauCeti.affinoidSpace K A` with contravariant
   full faithfulness and non-degenerate `ℤ_[p]` / `ℚ_[p]` formal-scheme and admissibility checks.

## Main definitions

* `PaperLib.AlgebraicGeometry.FormalScheme.spfObj`,
  `PaperLib.AlgebraicGeometry.FormalScheme.spfMap`,
  `PaperLib.AlgebraicGeometry.FormalScheme.affineSpecialFiber`,
  `PaperLib.AlgebraicGeometry.FormalScheme.fromAffineSpecialFiber`,
  `PaperLib.AlgebraicGeometry.FormalScheme.formalFiber`:
  bundled formal spectra, affine special fibers, and point-set formal fibers.
* `PaperLib.AlgebraicGeometry.IsAdmissibleFormalIdeal`:
  finitely generated ideals open for an ideal of definition.
* `PaperLib.AlgebraicGeometry.modelGenericOpen`,
  `PaperLib.AlgebraicGeometry.modelGenericScheme`,
  `PaperLib.AlgebraicGeometry.modelGenericMap`,
  `PaperLib.AlgebraicGeometry.modelGenericFunctor`,
  `PaperLib.AlgebraicGeometry.IsGenericLocusIso`,
  `PaperLib.AlgebraicGeometry.genericLocusIsoProp`:
  generic-open restriction functor and multiplicative system of generic-locus isomorphisms.
* `PaperLib.AlgebraicGeometry.zariskiRiemannSet`,
  `PaperLib.AlgebraicGeometry.ZariskiRiemannSpace`,
  `PaperLib.AlgebraicGeometry.zrProj`,
  `PaperLib.AlgebraicGeometry.zrContinuousMapEquiv`:
  Zariski–Riemann projective limit space and its universal cone equivalence.
* `PaperLib.AlgebraicGeometry.raynaudAffineGenericFiber`,
  `PaperLib.AlgebraicGeometry.raynaudAffineGenericFiberMap`,
  `PaperLib.AlgebraicGeometry.raynaudAffineGenericFiberHomEquiv`:
  Raynaud's affine generic-fiber functor and full-faithfulness equivalence.

## Main results

* `PaperLib.AlgebraicGeometry.FormalScheme.spfMap_id`,
  `PaperLib.AlgebraicGeometry.FormalScheme.spfMap_comp`,
  `PaperLib.AlgebraicGeometry.FormalScheme.formalFiber_id`,
  `PaperLib.AlgebraicGeometry.FormalScheme.formalFiber_comp`,
  `PaperLib.AlgebraicGeometry.FormalScheme.disjoint_formalFiber_of_ne`,
  `PaperLib.AlgebraicGeometry.FormalScheme.iUnion_formalFiber_eq_univ`,
  `PaperLib.AlgebraicGeometry.FormalScheme.isClosed_formalFiber_of_isClosed_singleton`,
  `PaperLib.AlgebraicGeometry.FormalScheme.formalFiber_subset_preimage_open`:
  functoriality of `spfMap` and point-set partition and closure laws for formal fibers.
* `PaperLib.AlgebraicGeometry.isAdmissibleFormalIdeal_top`,
  `PaperLib.AlgebraicGeometry.isAdmissibleFormalIdeal_self_of_fg`,
  `PaperLib.AlgebraicGeometry.IsAdmissibleFormalIdeal.mono`,
  `PaperLib.AlgebraicGeometry.IsAdmissibleFormalIdeal.sup`,
  `PaperLib.AlgebraicGeometry.IsAdmissibleFormalIdeal.mul`,
  `PaperLib.AlgebraicGeometry.IsAdmissibleFormalIdeal.pow`,
  `PaperLib.AlgebraicGeometry.IsAdmissibleFormalIdeal.map`,
  `PaperLib.AlgebraicGeometry.not_isAdmissibleFormalIdeal_bot_of_pow_ne_zero`:
  permanence and non-nilpotence sharpness for admissible formal ideals.
* `PaperLib.AlgebraicGeometry.IsGenericLocusIso.id`,
  `PaperLib.AlgebraicGeometry.IsGenericLocusIso.comp`,
  `PaperLib.AlgebraicGeometry.instContainsIdentitiesGenericLocusIsoProp`,
  `PaperLib.AlgebraicGeometry.instIsMultiplicativeGenericLocusIsoProp`,
  `PaperLib.AlgebraicGeometry.instHasTwoOutOfThreeGenericLocusIsoProp`,
  `PaperLib.AlgebraicGeometry.inverts_modelGenericFunctor`:
  multiplicativity, two-out-of-three, and localization inversion for `genericLocusIsoProp`.
* `PaperLib.AlgebraicGeometry.zariskiRiemann_specializes_iff`,
  `PaperLib.AlgebraicGeometry.isClosed_zariskiRiemannSet`,
  `PaperLib.AlgebraicGeometry.instT0SpaceZariskiRiemannSpace`,
  `PaperLib.AlgebraicGeometry.instT2SpaceZariskiRiemannSpace`,
  `PaperLib.AlgebraicGeometry.instCompactSpaceZariskiRiemannSpace`:
  coordinatewise specialization, closedness, and compactness/Hausdorffness of
  `ZariskiRiemannSpace`.
* `PaperLib.AlgebraicGeometry.isRigidAnalyticSpace_raynaudAffineGenericFiber`,
  `PaperLib.AlgebraicGeometry.raynaudAffineGenericFiberMap_id`,
  `PaperLib.AlgebraicGeometry.raynaudAffineGenericFiberMap_comp`,
  `PaperLib.AlgebraicGeometry.nonempty_spfObj_padicInt`,
  `PaperLib.AlgebraicGeometry.isAdmissibleFormalIdeal_padicInt_span_pow`,
  `PaperLib.AlgebraicGeometry.not_isAdmissibleFormalIdeal_padicInt_bot`:
  Raynaud affine functoriality and `ℤ_[p]` separation checks.

## References

* A. Grothendieck and J. Dieudonné, *Éléments de géométrie algébrique. I: Le langage des
  schémas*, Springer-Verlag, Berlin, 1971, `ISBN 978-3-540-05113-8`.
* M. Raynaud, *Géométrie analytique rigide d'après Tate, Kiehl*, Mém. Soc. Math. France **1**
  (1974), 319–327, `doi:10.24033/msmf.170`.
* S. Bosch and W. Lütkebohmert, *Formal and rigid geometry. I. Rigid spaces*, Math. Ann. **295**
  (1993), 291–317, `doi:10.1007/bf01444889`.
* S. Bosch and W. Lütkebohmert, *Formal and rigid geometry. II. Flattening techniques*, Math.
  Ann. **296** (1993), 403–429, `doi:10.1007/bf01445112`.
* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. **217**
  (1994), 513–551, `doi:10.1007/bf02571959`.
* R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*, Vieweg,
  Braunschweig, 1996, `doi:10.1007/978-3-663-09991-8`.
* J. Fresnel and M. van der Put, *Rigid Analytic Geometry and Its Applications*, Birkhäuser,
  Boston, 2004, `doi:10.1007/978-1-4612-0041-3`.
* S. Bosch, *Lectures on Formal and Rigid Geometry*, Springer, Cham, 2014,
  `doi:10.1007/978-3-319-04417-0`.

## Tags

formal scheme, admissible ideal, generic locus, Zariski-Riemann space, Raynaud generic fiber
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace PaperLib.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u v

/-! ### 1. Affine Formal Spectra in `FormalScheme`, Special Fibers, and Formal Fibers -/

namespace FormalScheme

section AffineSpfAndFibers

/-- Bundled formal scheme `Spf A` attached to an adic topological commutative ring `A`. -/
@[expose] noncomputable def spfObj (A : Type u) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [TauCeti.IsAdicRing A] : FormalScheme.{u} :=
  FormalScheme.of (TauCeti.FormalScheme.Spf A)

/-- Explicit unfolding of `FormalScheme.spfObj`. -/
theorem spfObj_def (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [TauCeti.IsAdicRing A] :
    spfObj A = FormalScheme.of (TauCeti.FormalScheme.Spf A) :=
  rfl

/-- Underlying locally ringed space of `FormalScheme.spfObj A`. -/
@[simp, grind =]
theorem spfObj_obj (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [TauCeti.IsAdicRing A] :
    (spfObj A).obj = TauCeti.FormalScheme.Spf A :=
  rfl

/-- Contravariant morphism `spfObj A ⟶ spfObj B` in `FormalScheme` induced by a continuous ring
homomorphism `φ : B →+* A` between adic rings. -/
@[expose] noncomputable def spfMap {A B : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [TauCeti.IsAdicRing A] [CommRing B] [TopologicalSpace B]
    [IsTopologicalRing B] [TauCeti.IsAdicRing B] (φ : B →+* A) (hφ : Continuous φ) :
    spfObj A ⟶ spfObj B :=
  ObjectProperty.homMk (TauCeti.FormalScheme.Spf.map φ hφ)

/-- Explicit unfolding of `FormalScheme.spfMap`. -/
theorem spfMap_def {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [TauCeti.IsAdicRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [TauCeti.IsAdicRing B] (φ : B →+* A) (hφ : Continuous φ) :
    spfMap φ hφ = ObjectProperty.homMk (TauCeti.FormalScheme.Spf.map φ hφ) :=
  rfl

/-- Underlying locally ringed space morphism of `FormalScheme.spfMap`. -/
@[simp, grind =]
theorem spfMap_hom {A B : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [TauCeti.IsAdicRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [TauCeti.IsAdicRing B] (φ : B →+* A) (hφ : Continuous φ) :
    (spfMap φ hφ).hom = TauCeti.FormalScheme.Spf.map φ hφ :=
  rfl

/-- `FormalScheme.spfMap` sends the identity ring homomorphism to the identity morphism. -/
@[simp, grind =]
theorem spfMap_id (A : Type u) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [TauCeti.IsAdicRing A] :
    spfMap (RingHom.id A) continuous_id = 𝟙 (spfObj A) :=
  ObjectProperty.hom_ext _ (TauCeti.FormalScheme.Spf.map_id (A := A))

/-- `FormalScheme.spfMap` reverses composition of continuous ring homomorphisms. -/
@[simp, grind =]
theorem spfMap_comp {A B C : Type u} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [TauCeti.IsAdicRing A] [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [TauCeti.IsAdicRing B] [CommRing C] [TopologicalSpace C] [IsTopologicalRing C]
    [TauCeti.IsAdicRing C] (φ : C →+* B) (hφ : Continuous φ) (ψ : B →+* A) (hψ : Continuous ψ) :
    spfMap (ψ.comp φ) (hψ.comp hφ) = spfMap ψ hψ ≫ spfMap φ hφ :=
  ObjectProperty.hom_ext _ (TauCeti.FormalScheme.Spf.map_comp ψ hψ φ hφ)

/-- The affine scheme `Spec (A ⧸ I)` cutting out the reduction of `A` modulo an ideal `I`. -/
@[expose] noncomputable def affineSpecialFiber (A : Type u) [CommRing A] (I : Ideal A) :
    Scheme.{u} :=
  Spec (CommRingCat.of (A ⧸ I))

/-- Explicit definition of `FormalScheme.affineSpecialFiber`. -/
theorem affineSpecialFiber_def (A : Type u) [CommRing A] (I : Ideal A) :
    affineSpecialFiber A I = Spec (CommRingCat.of (A ⧸ I)) :=
  rfl

/-- Canonical morphism in `FormalScheme` from the embedded special fiber `Spec (A ⧸ I)` into
`spfObj A` associated to an ideal of definition `I` (`IsAdic I`). -/
@[expose] noncomputable def fromAffineSpecialFiber {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [TauCeti.IsAdicRing A] {I : Ideal A} (hI : IsAdic I) :
    Scheme.toFormalSchemeFunctor.obj (affineSpecialFiber A I) ⟶ spfObj A :=
  ObjectProperty.homMk (TauCeti.FormalScheme.Spf.fromSpecQuotient hI)

/-- Explicit definition of `FormalScheme.fromAffineSpecialFiber`. -/
theorem fromAffineSpecialFiber_def {A : Type u} [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [TauCeti.IsAdicRing A] {I : Ideal A} (hI : IsAdic I) :
    fromAffineSpecialFiber hI =
      ObjectProperty.homMk (TauCeti.FormalScheme.Spf.fromSpecQuotient hI) :=
  rfl

/-- The formal fiber `π⁻¹({s})` of a morphism of formal schemes `π : X ⟶ S` over `s ∈ S`. -/
@[expose] def formalFiber {X S : FormalScheme.{u}} (π : X ⟶ S) (s : S.obj.toTopCat) :
    Set X.obj.toTopCat :=
  π.hom.base ⁻¹' {s}

/-- Explicit set-builder formula for `FormalScheme.formalFiber`. -/
theorem formalFiber_def {X S : FormalScheme.{u}} (π : X ⟶ S) (s : S.obj.toTopCat) :
    formalFiber π s = π.hom.base ⁻¹' {s} :=
  rfl

/-- A point `x ∈ X` belongs to `formalFiber π s` if and only if `π` maps `x` to `s`. -/
@[simp, grind =]
theorem mem_formalFiber_iff {X S : FormalScheme.{u}} (π : X ⟶ S) (s : S.obj.toTopCat)
    (x : X.obj.toTopCat) :
    x ∈ formalFiber π s ↔ π.hom.base x = s :=
  Set.mem_preimage.trans Set.mem_singleton_iff

/-- The formal fiber of the identity morphism `𝟙 X` at `x` is the singleton `{x}`. -/
@[simp, grind =]
theorem formalFiber_id (X : FormalScheme.{u}) (x : X.obj.toTopCat) :
    formalFiber (𝟙 X) x = {x} := by
  ext y
  simp [mem_formalFiber_iff]

/-- Functoriality of formal fibers under composition:
`(π ≫ ρ)⁻¹({t}) = ⋃_{s ∈ ρ⁻¹({t})} π⁻¹({s})`. -/
theorem formalFiber_comp {X Y Z : FormalScheme.{u}} (π : X ⟶ Y) (ρ : Y ⟶ Z) (t : Z.obj.toTopCat) :
    formalFiber (π ≫ ρ) t = ⋃ s ∈ formalFiber ρ t, formalFiber π s := by
  ext x
  have hcomp : (π ≫ ρ).hom.base x = ρ.hom.base (π.hom.base x) := rfl
  simp only [mem_formalFiber_iff, Set.mem_iUnion, exists_prop, hcomp]
  exact ⟨fun h ↦ ⟨π.hom.base x, h, rfl⟩, fun ⟨s, hs, hx⟩ ↦ hx.symm ▸ hs⟩

/-- Formal fibers over distinct base points are pairwise disjoint. -/
theorem disjoint_formalFiber_of_ne {X S : FormalScheme.{u}} (π : X ⟶ S) {s₁ s₂ : S.obj.toTopCat}
    (hne : s₁ ≠ s₂) :
    Disjoint (formalFiber π s₁) (formalFiber π s₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne (((mem_formalFiber_iff π s₁ _).mp hx₁).symm.trans ((mem_formalFiber_iff π s₂ _).mp hx₂))

/-- The formal fibers of `π : X ⟶ S` partition the underlying topological space of `X`. -/
theorem iUnion_formalFiber_eq_univ {X S : FormalScheme.{u}} (π : X ⟶ S) :
    (⋃ s : S.obj.toTopCat, formalFiber π s) = Set.univ := by
  ext x
  simp [mem_formalFiber_iff]

/-- Every formal fiber over a closed point of `S` is a closed subset of `X`. -/
theorem isClosed_formalFiber_of_isClosed_singleton {X S : FormalScheme.{u}} (π : X ⟶ S)
    {s : S.obj.toTopCat} (hs : IsClosed ({s} : Set S.obj.toTopCat)) :
    IsClosed (formalFiber π s) :=
  hs.preimage π.hom.base.hom.continuous

/-- For any open neighborhood `U` of `s` in `S`, `formalFiber π s` lies inside the open preimage
`((Opens.map π.hom.base).obj U).1`. -/
theorem formalFiber_subset_preimage_open {X S : FormalScheme.{u}} (π : X ⟶ S)
    {U : Opens S.obj.toTopCat} {s : S.obj.toTopCat} (hs : s ∈ U) :
    formalFiber π s ⊆ ((Opens.map π.hom.base).obj U).1 := by
  intro x hx
  have heq : π.hom.base x = s := (mem_formalFiber_iff π s x).mp hx
  change π.hom.base x ∈ U
  rwa [heq]

end AffineSpfAndFibers

end FormalScheme

/-! ### 2. Admissible Formal Blow-Up Ideals and Permanence Properties -/

section AdmissibleFormalIdeal

variable {A : Type u} [CommRing A]

/-- An ideal `J ⊆ A` is an *admissible formal blow-up ideal* relative to an ideal of definition
`I ⊆ A` (Bosch–Lütkebohmert) if `J` is finitely generated and open for the `I`-adic topology, i.e.,
`J` contains some power `I ^ n`. -/
@[expose] def IsAdmissibleFormalIdeal (I J : Ideal A) : Prop :=
  J.FG ∧ ∃ n : ℕ, I ^ n ≤ J

/-- Explicit definition of `IsAdmissibleFormalIdeal`. -/
theorem isAdmissibleFormalIdeal_def (I J : Ideal A) :
    IsAdmissibleFormalIdeal I J ↔ J.FG ∧ ∃ n : ℕ, I ^ n ≤ J :=
  Iff.rfl

/-- Unfolding equivalence for `IsAdmissibleFormalIdeal`. -/
@[grind =]
theorem isAdmissibleFormalIdeal_iff {I J : Ideal A} :
    IsAdmissibleFormalIdeal I J ↔ J.FG ∧ ∃ n : ℕ, I ^ n ≤ J :=
  Iff.rfl

/-- Finite generation of `J` from `IsAdmissibleFormalIdeal I J`. -/
theorem IsAdmissibleFormalIdeal.fg {I J : Ideal A} (h : IsAdmissibleFormalIdeal I J) : J.FG :=
  h.1

/-- Existence of a bounding power `I ^ n ≤ J` from `IsAdmissibleFormalIdeal I J`. -/
theorem IsAdmissibleFormalIdeal.exists_pow_le {I J : Ideal A} (h : IsAdmissibleFormalIdeal I J) :
    ∃ n : ℕ, I ^ n ≤ J :=
  h.2

/-- The unit ideal `⊤` is always admissible with respect to any ideal `I`. -/
theorem isAdmissibleFormalIdeal_top (I : Ideal A) : IsAdmissibleFormalIdeal I ⊤ :=
  ⟨⟨{1}, by simp⟩, 0, by simp⟩

/-- Any finitely generated ideal of definition `I` is admissible with respect to itself. -/
theorem isAdmissibleFormalIdeal_self_of_fg {I : Ideal A} (hI : I.FG) :
    IsAdmissibleFormalIdeal I I :=
  ⟨hI, 1, by simp⟩

/-- Enlarging an admissible ideal to any finitely generated over-ideal preserves admissibility. -/
theorem IsAdmissibleFormalIdeal.mono {I J₁ J₂ : Ideal A} (h₁ : IsAdmissibleFormalIdeal I J₁)
    (hle : J₁ ≤ J₂) (hfg : J₂.FG) :
    IsAdmissibleFormalIdeal I J₂ :=
  let ⟨n, hn⟩ := h₁.2
  ⟨hfg, n, hn.trans hle⟩

/-- The sum `J₁ ⊔ J₂` of two admissible formal ideals is admissible. -/
theorem IsAdmissibleFormalIdeal.sup {I J₁ J₂ : Ideal A} (h₁ : IsAdmissibleFormalIdeal I J₁)
    (h₂ : IsAdmissibleFormalIdeal I J₂) :
    IsAdmissibleFormalIdeal I (J₁ ⊔ J₂) :=
  let ⟨n, hn⟩ := h₁.2
  ⟨Submodule.FG.sup h₁.1 h₂.1, n, hn.trans le_sup_left⟩

/-- The product `J₁ * J₂` of two admissible formal ideals is admissible, corresponding to the
composition/domination of admissible formal blow-ups. -/
theorem IsAdmissibleFormalIdeal.mul {I J₁ J₂ : Ideal A} (h₁ : IsAdmissibleFormalIdeal I J₁)
    (h₂ : IsAdmissibleFormalIdeal I J₂) :
    IsAdmissibleFormalIdeal I (J₁ * J₂) := by
  obtain ⟨n₁, hn₁⟩ := h₁.2
  obtain ⟨n₂, hn₂⟩ := h₂.2
  refine ⟨Submodule.FG.mul h₁.1 h₂.1, n₁ + n₂, ?_⟩
  rw [pow_add]
  exact Ideal.mul_mono hn₁ hn₂

/-- Every power `J ^ m` of an admissible formal ideal `J` is admissible. -/
theorem IsAdmissibleFormalIdeal.pow {I J : Ideal A} (h : IsAdmissibleFormalIdeal I J) (m : ℕ) :
    IsAdmissibleFormalIdeal I (J ^ m) := by
  induction m with
  | zero => simpa using isAdmissibleFormalIdeal_top I
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul h

/-- Extension of an admissible formal ideal along a ring homomorphism `φ : A →+* B` when the target
ideal of definition satisfies `I_B ≤ Ideal.map φ I_A`. -/
theorem IsAdmissibleFormalIdeal.map {B : Type v} [CommRing B] (φ : A →+* B)
    {IA J : Ideal A} {IB : Ideal B} (hJ : IsAdmissibleFormalIdeal IA J)
    (hIB : IB ≤ Ideal.map φ IA) :
    IsAdmissibleFormalIdeal IB (Ideal.map φ J) := by
  classical
  obtain ⟨s, hs⟩ := hJ.1
  obtain ⟨n, hn⟩ := hJ.2
  have hfg : (Ideal.map φ J).FG := by
    refine ⟨s.image φ, ?_⟩
    rw [Finset.coe_image, ← Ideal.map_span, hs]
  refine ⟨hfg, n, ?_⟩
  calc IB ^ n ≤ (Ideal.map φ IA) ^ n := Ideal.pow_right_mono hIB n
    _ = Ideal.map φ (IA ^ n) := (Ideal.map_pow φ IA n).symm
    _ ≤ Ideal.map φ J := Ideal.map_mono hn

/-- If an element `ϖ ∈ I` has all powers `ϖ ^ n ≠ 0`, then the zero ideal `⊥` is not `I`-admissible
(sharpness check separating open blow-up centers from closed subschemes meeting the generic locus).
-/
theorem not_isAdmissibleFormalIdeal_bot_of_pow_ne_zero {I : Ideal A} {ϖ : A} (hϖ : ϖ ∈ I)
    (hne : ∀ n : ℕ, ϖ ^ n ≠ 0) :
    ¬ IsAdmissibleFormalIdeal I ⊥ := by
  rintro ⟨-, n, hn⟩
  exact hne n (Ideal.mem_bot.mp (hn (Ideal.pow_mem_pow hϖ n)))

end AdmissibleFormalIdeal

/-! ### 3. Generic-Open Isomorphism Systems on Base-Over Models -/

section GenericLocusMultiplicativeSystem

variable {S : Scheme.{u}} (U : S.Opens)

/-- For an `S`-scheme `X : Over S`, the open preimage `X_U = X.hom ⁻¹ᵁ U` of a distinguished
generic open `U ⊆ S` (such as `Spec K ⊆ Spec O_K`). -/
@[expose] def modelGenericOpen (X : Over S) : X.left.Opens :=
  X.hom ⁻¹ᵁ U

/-- Explicit definition of `modelGenericOpen`. -/
theorem modelGenericOpen_def (X : Over S) :
    modelGenericOpen U X = X.hom ⁻¹ᵁ U :=
  rfl

/-- Membership in `modelGenericOpen U X`. -/
@[simp, grind =]
theorem mem_modelGenericOpen_iff (X : Over S) (x : X.left) :
    x ∈ modelGenericOpen U X ↔ X.hom.base x ∈ U :=
  Iff.rfl

/-- The open subscheme `(modelGenericOpen U X).toScheme` representing the generic fiber of
`X : Over S` over `U ⊆ S`. -/
noncomputable abbrev modelGenericScheme (X : Over S) : Scheme.{u} :=
  (modelGenericOpen U X).toScheme

/-- Explicit definition of `modelGenericScheme`. -/
theorem modelGenericScheme_def (X : Over S) :
    modelGenericScheme U X = (modelGenericOpen U X).toScheme :=
  rfl

/-- Induced morphism `modelGenericScheme U X ⟶ modelGenericScheme U Y` from an `S`-morphism
`f : X ⟶ Y`, constructed via `Scheme.Hom.resLE`. -/
noncomputable def modelGenericMap {X Y : Over S} (f : X ⟶ Y) :
    modelGenericScheme U X ⟶ modelGenericScheme U Y :=
  f.left.resLE (modelGenericOpen U Y) (modelGenericOpen U X) <|
    le_of_eq (by rw [modelGenericOpen_def, modelGenericOpen_def, ← Over.w f]; rfl)

/-- `modelGenericMap U f` commutes with the canonical open immersions into `X.left` and `Y.left`. -/
@[reassoc (attr := simp), grind =]
theorem modelGenericMap_ι {X Y : Over S} (f : X ⟶ Y) :
    modelGenericMap U f ≫ (modelGenericOpen U Y).ι = (modelGenericOpen U X).ι ≫ f.left :=
  Scheme.Hom.resLE_comp_ι _ _

/-- `modelGenericMap U` preserves identities. -/
@[simp, grind =]
theorem modelGenericMap_id (X : Over S) :
    modelGenericMap U (𝟙 X) = 𝟙 (modelGenericScheme U X) := by
  apply (cancel_mono (modelGenericOpen U X).ι).mp
  calc modelGenericMap U (𝟙 X) ≫ (modelGenericOpen U X).ι
      = (modelGenericOpen U X).ι ≫ Over.Hom.left (𝟙 X) := modelGenericMap_ι U (𝟙 X)
    _ = (modelGenericOpen U X).ι := by rw [Over.id_left, Category.comp_id]
    _ = 𝟙 (modelGenericScheme U X) ≫ (modelGenericOpen U X).ι := (Category.id_comp _).symm

/-- `modelGenericMap U` preserves composition. -/
@[simp, grind =]
theorem modelGenericMap_comp {X Y Z : Over S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    modelGenericMap U (f ≫ g) = modelGenericMap U f ≫ modelGenericMap U g := by
  apply (cancel_mono (modelGenericOpen U Z).ι).mp
  calc modelGenericMap U (f ≫ g) ≫ (modelGenericOpen U Z).ι
      = (modelGenericOpen U X).ι ≫ Over.Hom.left (f ≫ g) := modelGenericMap_ι U (f ≫ g)
    _ = ((modelGenericOpen U X).ι ≫ f.left) ≫ g.left := by rw [Over.comp_left, Category.assoc]
    _ = (modelGenericMap U f ≫ (modelGenericOpen U Y).ι) ≫ g.left := by rw [modelGenericMap_ι]
    _ = modelGenericMap U f ≫ ((modelGenericOpen U Y).ι ≫ g.left) := Category.assoc _ _ _
    _ = modelGenericMap U f ≫ (modelGenericMap U g ≫ (modelGenericOpen U Z).ι) := by
          rw [modelGenericMap_ι]
    _ = (modelGenericMap U f ≫ modelGenericMap U g) ≫ (modelGenericOpen U Z).ι :=
          (Category.assoc _ _ _).symm

/-- Functor `Over S ⥤ Scheme.{u}` restricting `S`-models to `U ⊆ S`. -/
@[expose] noncomputable def modelGenericFunctor : Over S ⥤ Scheme.{u} where
  obj := modelGenericScheme U
  map := modelGenericMap U
  map_id := modelGenericMap_id U
  map_comp := modelGenericMap_comp U

/-- Object evaluation of `modelGenericFunctor U`. -/
@[simp, grind =]
theorem modelGenericFunctor_obj (X : Over S) :
    (modelGenericFunctor U).obj X = modelGenericScheme U X :=
  rfl

/-- Morphism evaluation of `modelGenericFunctor U`. -/
@[simp, grind =]
theorem modelGenericFunctor_map {X Y : Over S} (f : X ⟶ Y) :
    (modelGenericFunctor U).map f = modelGenericMap U f :=
  rfl

/-- A morphism `f : X ⟶ Y` in `Over S` is an isomorphism over `U ⊆ S` (the scheme-theoretic
counterpart of an admissible formal modification) if `modelGenericFunctor U` maps `f` to an
isomorphism in `Scheme`. -/
@[expose] def IsGenericLocusIso {X Y : Over S} (f : X ⟶ Y) : Prop :=
  IsIso ((modelGenericFunctor U).map f)

/-- Unfolding equivalence for `IsGenericLocusIso`. -/
@[simp, grind =]
theorem isGenericLocusIso_iff {X Y : Over S} (f : X ⟶ Y) :
    IsGenericLocusIso U f ↔ IsIso ((modelGenericFunctor U).map f) :=
  Iff.rfl

/-- Identity morphisms in `Over S` are `U`-generic isomorphisms. -/
theorem IsGenericLocusIso.id (X : Over S) : IsGenericLocusIso U (𝟙 X) := by
  rw [isGenericLocusIso_iff, CategoryTheory.Functor.map_id]
  infer_instance

/-- `U`-generic isomorphisms are closed under composition. -/
theorem IsGenericLocusIso.comp {X Y Z : Over S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsGenericLocusIso U f) (hg : IsGenericLocusIso U g) :
    IsGenericLocusIso U (f ≫ g) := by
  rw [isGenericLocusIso_iff] at hf hg ⊢
  rw [CategoryTheory.Functor.map_comp]
  exact IsIso.comp_isIso

/-- Bundled `MorphismProperty (Over S)` of morphisms inducing isomorphisms over `U ⊆ S`. -/
def genericLocusIsoProp : MorphismProperty (Over S) :=
  (MorphismProperty.isomorphisms Scheme.{u}).inverseImage (modelGenericFunctor U)

/-- Membership in `genericLocusIsoProp U` agrees with `IsGenericLocusIso U`. -/
@[simp, grind =]
theorem genericLocusIsoProp_iff {X Y : Over S} (f : X ⟶ Y) :
    genericLocusIsoProp U f ↔ IsGenericLocusIso U f :=
  MorphismProperty.isomorphisms.iff _

/-- `genericLocusIsoProp U` contains all identity morphisms. -/
instance instContainsIdentitiesGenericLocusIsoProp :
    (genericLocusIsoProp U).ContainsIdentities :=
  inferInstanceAs
    ((MorphismProperty.isomorphisms Scheme.{u}).inverseImage
      (modelGenericFunctor U)).ContainsIdentities

/-- `genericLocusIsoProp U` is a multiplicative morphism system. -/
instance instIsMultiplicativeGenericLocusIsoProp :
    (genericLocusIsoProp U).IsMultiplicative :=
  inferInstanceAs
    ((MorphismProperty.isomorphisms Scheme.{u}).inverseImage
      (modelGenericFunctor U)).IsMultiplicative

/-- `genericLocusIsoProp U` satisfies the two-out-of-three property. -/
instance instHasTwoOutOfThreeGenericLocusIsoProp :
    (genericLocusIsoProp U).HasTwoOutOfThreeProperty :=
  inferInstanceAs
    ((MorphismProperty.isomorphisms Scheme.{u}).inverseImage
      (modelGenericFunctor U)).HasTwoOutOfThreeProperty

/-- `modelGenericFunctor U` inverts every morphism in `genericLocusIsoProp U`, so it descends
uniquely through categorical localization of `Over S` at `genericLocusIsoProp U`. -/
theorem inverts_modelGenericFunctor :
    (genericLocusIsoProp U).IsInvertedBy (modelGenericFunctor U) :=
  fun _ _ _ hf ↦ (MorphismProperty.isomorphisms.iff _).mp hf

end GenericLocusMultiplicativeSystem

/-! ### 4. Zariski–Riemann Projective Limits of Model Towers -/

section ZariskiRiemannSpace

variable {J : Type v} [Category.{v} J] (D : J ⥤ TopCat.{u})

/-- Underlying subset of compatible threads in the product `∀ j : J, D.obj j` of a topological
diagram `D : J ⥤ TopCat` (the Zariski–Riemann limit set when `D` indexes dominated models). -/
@[expose] def zariskiRiemannSet : Set (∀ j : J, D.obj j) :=
  {x | ∀ ⦃i j : J⦄ (f : i ⟶ j), D.map f (x i) = x j}

/-- Explicit definition of `zariskiRiemannSet`. -/
theorem zariskiRiemannSet_def :
    zariskiRiemannSet D = {x | ∀ ⦃i j : J⦄ (f : i ⟶ j), D.map f (x i) = x j} :=
  rfl

/-- Membership criterion for `zariskiRiemannSet D`. -/
@[grind =]
theorem mem_zariskiRiemannSet_iff (x : ∀ j : J, D.obj j) :
    x ∈ zariskiRiemannSet D ↔ ∀ ⦃i j : J⦄ (f : i ⟶ j), D.map f (x i) = x j :=
  Iff.rfl

/-- The *Zariski–Riemann projective limit space* of a diagram `D : J ⥤ TopCat`, equipped with the
subspace topology inherited from the product space `∀ j : J, D.obj j`. -/
@[expose] def ZariskiRiemannSpace : Type (max u v) :=
  ↥(zariskiRiemannSet D)

instance instTopologicalSpaceZariskiRiemannSpace :
    TopologicalSpace (ZariskiRiemannSpace D) :=
  inferInstanceAs (TopologicalSpace ↥(zariskiRiemannSet D))

/-- Extensionality of threads in `ZariskiRiemannSpace D`. -/
@[ext]
theorem ZariskiRiemannSpace.ext {x y : ZariskiRiemannSpace D} (h : ∀ j : J, x.1 j = y.1 j) :
    x = y :=
  Subtype.ext (funext h)

/-- Canonical continuous projection `ZariskiRiemannSpace D → D.obj j` onto level `j`. -/
@[expose] def zrProj (j : J) : C(ZariskiRiemannSpace D, D.obj j) where
  toFun x := x.1 j
  continuous_toFun := (continuous_apply j).comp continuous_subtype_val

/-- Evaluation of `zrProj D j` at a compatible thread `x`. -/
@[simp, grind =]
theorem zrProj_apply (j : J) (x : ZariskiRiemannSpace D) :
    zrProj D j x = x.1 j :=
  rfl

/-- Transition compatibility `D.map f (zrProj D i x) = zrProj D j x` across the tower. -/
@[grind =]
theorem zrProj_naturality {i j : J} (f : i ⟶ j) (x : ZariskiRiemannSpace D) :
    D.map f (zrProj D i x) = zrProj D j x :=
  x.2 f

/-- Universal projective-cone equivalence identifying continuous maps `C(T, ZariskiRiemannSpace D)`
with compatible families of continuous maps into the levels `D.obj j`. -/
@[expose] def zrContinuousMapEquiv (T : Type*) [TopologicalSpace T] :
    C(T, ZariskiRiemannSpace D) ≃
      {g : ∀ j : J, C(T, D.obj j) // ∀ ⦃i j : J⦄ (f : i ⟶ j) (t : T), D.map f (g i t) = g j t} where
  toFun φ := ⟨fun j ↦ (zrProj D j).comp φ, fun _ _ f t ↦ zrProj_naturality D f (φ t)⟩
  invFun g :=
    { toFun := fun t ↦ ⟨fun j ↦ g.1 j t, fun _ _ f ↦ g.2 f t⟩
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun j ↦ (g.1 j).continuous) _ }
  left_inv φ := by ext t j; rfl
  right_inv g := by ext j t; rfl

/-- Evaluation formula for `zrContinuousMapEquiv`. -/
@[simp, grind =]
theorem zrContinuousMapEquiv_apply (T : Type*) [TopologicalSpace T]
    (φ : C(T, ZariskiRiemannSpace D)) (j : J) (t : T) :
    ((zrContinuousMapEquiv D T φ).1 j) t = zrProj D j (φ t) :=
  rfl

/-- Specialization in `ZariskiRiemannSpace D` holds if and only if specialization holds at every
level `j : J` of the model diagram. -/
theorem zariskiRiemann_specializes_iff {x y : ZariskiRiemannSpace D} :
    x ⤳ y ↔ ∀ j : J, zrProj D j x ⤳ zrProj D j y :=
  (@Topology.IsInducing.subtypeVal _ _ (zariskiRiemannSet D)).specializes_iff.symm.trans
    specializes_pi

/-- When every model space `D.obj j` is Hausdorff (`T2Space`), `zariskiRiemannSet D` is closed in
the product space `∀ j : J, D.obj j`. -/
theorem isClosed_zariskiRiemannSet [∀ j : J, T2Space (D.obj j)] :
    IsClosed (zariskiRiemannSet D) := by
  have heq : zariskiRiemannSet D =
      ⋂ (i : J) (j : J) (f : i ⟶ j),
        {x : ∀ k : J, D.obj k | D.map f (x i) = x j} := by
    ext x
    simp [mem_zariskiRiemannSet_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun f ↦
    isClosed_eq ((D.map f).hom.continuous.comp (continuous_apply i)) (continuous_apply j)

/-- When every model space `D.obj j` is `T0Space`, `ZariskiRiemannSpace D` is `T0Space`. -/
instance instT0SpaceZariskiRiemannSpace [∀ j : J, T0Space (D.obj j)] :
    T0Space (ZariskiRiemannSpace D) :=
  inferInstanceAs (T0Space ↥(zariskiRiemannSet D))

/-- When every model space `D.obj j` is Hausdorff (`T2Space`), `ZariskiRiemannSpace D` is
Hausdorff (`T2Space`). -/
instance instT2SpaceZariskiRiemannSpace [∀ j : J, T2Space (D.obj j)] :
    T2Space (ZariskiRiemannSpace D) :=
  inferInstanceAs (T2Space ↥(zariskiRiemannSet D))

/-- When every model space `D.obj j` is compact and Hausdorff, `ZariskiRiemannSpace D` is compact
by Tychonoff's theorem and closedness of compatible threads. -/
instance instCompactSpaceZariskiRiemannSpace [∀ j : J, T2Space (D.obj j)]
    [∀ j : J, CompactSpace (D.obj j)] :
    CompactSpace (ZariskiRiemannSpace D) :=
  isCompact_iff_compactSpace.mp (isClosed_zariskiRiemannSet D).isCompact

end ZariskiRiemannSpace

/-! ### 5. Raynaud Affine Generic Fiber and Concrete `p`-Adic Separation Checks -/

section RaynaudAffineAndPadicChecks

section RaynaudAffine

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Raynaud's classical rigid-analytic generic fiber attached to the generic-fiber affinoid
`K`-algebra `A` of a topologically finite-type formal `O_K`-algebra (`A = A₀ ⊗_{O_K} K`), realized
canonically inside `TauCeti.LocallyGRingedSpace K` as `TauCeti.affinoidSpace K A`. -/
noncomputable abbrev raynaudAffineGenericFiber (A : Type u) [CommRing A] [Algebra K A]
    [Fact (TauCeti.IsAffinoidAlgebra K A)] :
    TauCeti.LocallyGRingedSpace.{u, u} K :=
  TauCeti.affinoidSpace K A

/-- Every affine Raynaud generic fiber is a rigid-analytic space over `K`. -/
theorem isRigidAnalyticSpace_raynaudAffineGenericFiber (A : Type u) [CommRing A] [Algebra K A]
    [Fact (TauCeti.IsAffinoidAlgebra K A)] :
    TauCeti.IsRigidAnalyticSpace (raynaudAffineGenericFiber K A) :=
  TauCeti.isRigidAnalyticSpace_affinoidSpace (K := K) A

variable {K} in
/-- Contravariant morphism on affine Raynaud generic fibers induced by a `K`-algebra homomorphism
`φ : A →ₐ[K] B`. -/
noncomputable def raynaudAffineGenericFiberMap {A B : Type u} [CommRing A] [Algebra K A]
    [Fact (TauCeti.IsAffinoidAlgebra K A)] [CommRing B] [Algebra K B]
    [Fact (TauCeti.IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B) :
    raynaudAffineGenericFiber K B ⟶ raynaudAffineGenericFiber K A :=
  TauCeti.affinoidSpaceMap φ

variable {K} in
/-- `raynaudAffineGenericFiberMap` sends `AlgHom.id K A` to the identity morphism. -/
@[simp, grind =]
theorem raynaudAffineGenericFiberMap_id (A : Type u) [CommRing A] [Algebra K A]
    [Fact (TauCeti.IsAffinoidAlgebra K A)] :
    raynaudAffineGenericFiberMap (AlgHom.id K A) = 𝟙 (raynaudAffineGenericFiber K A) :=
  TauCeti.affinoidSpaceMap_id (K := K) (A := A)

variable {K} in
/-- `raynaudAffineGenericFiberMap` reverses composition of `K`-algebra homomorphisms. -/
@[simp, grind =]
theorem raynaudAffineGenericFiberMap_comp {A B C : Type u} [CommRing A] [Algebra K A]
    [Fact (TauCeti.IsAffinoidAlgebra K A)] [CommRing B] [Algebra K B]
    [Fact (TauCeti.IsAffinoidAlgebra K B)] [CommRing C] [Algebra K C]
    [Fact (TauCeti.IsAffinoidAlgebra K C)] (φ : A →ₐ[K] B) (ψ : B →ₐ[K] C) :
    raynaudAffineGenericFiberMap (ψ.comp φ) =
      raynaudAffineGenericFiberMap ψ ≫ raynaudAffineGenericFiberMap φ :=
  TauCeti.affinoidSpaceMap_comp φ ψ

/-- Full-faithfulness equivalence for morphisms between affine Raynaud generic fibers:
`(raynaudAffineGenericFiber K B ⟶ raynaudAffineGenericFiber K A) ≃ (A →ₐ[K] B)`. -/
noncomputable def raynaudAffineGenericFiberHomEquiv (A B : Type u) [CommRing A] [Algebra K A]
    [Fact (TauCeti.IsAffinoidAlgebra K A)] [CommRing B] [Algebra K B]
    [Fact (TauCeti.IsAffinoidAlgebra K B)] :
    (raynaudAffineGenericFiber K B ⟶ raynaudAffineGenericFiber K A) ≃ (A →ₐ[K] B) :=
  TauCeti.affinoidSpaceHomEquiv (K := K) (A := A) (B := B)

/-- Applying `raynaudAffineGenericFiberHomEquiv.symm` recovers `raynaudAffineGenericFiberMap`. -/
@[simp, grind =]
theorem raynaudAffineGenericFiberHomEquiv_symm_apply {A B : Type u} [CommRing A] [Algebra K A]
    [Fact (TauCeti.IsAffinoidAlgebra K A)] [CommRing B] [Algebra K B]
    [Fact (TauCeti.IsAffinoidAlgebra K B)] (φ : A →ₐ[K] B) :
    (raynaudAffineGenericFiberHomEquiv K A B).symm φ = raynaudAffineGenericFiberMap φ :=
  TauCeti.affinoidSpaceHomEquiv_symm_apply φ

end RaynaudAffine

section PadicChecks

open scoped PaperLib.FormalScheme.Spf

/-- For every prime `p`, the formal spectrum `FormalScheme.spfObj ℤ_[p]` of the complete discrete
valuation ring `ℤ_[p]` has a nonempty underlying space. -/
theorem nonempty_spfObj_padicInt (p : ℕ) [Fact p.Prime] :
    Nonempty (FormalScheme.spfObj ℤ_[p]).obj.toTopCat := by
  have hI : IsAdic (IsLocalRing.maximalIdeal ℤ_[p]) := TauCeti.Huber.PadicInt.isAdic_maximalIdeal
  have hnt : Nontrivial (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) :=
    Ideal.Quotient.nontrivial_iff.mpr (IsLocalRing.maximalIdeal.isMaximal ℤ_[p]).ne_top
  obtain ⟨m, hm⟩ := @Ideal.exists_maximal (ℤ_[p] ⧸ IsLocalRing.maximalIdeal ℤ_[p]) _ hnt
  exact ⟨(TauCeti.FormalScheme.Spf.homeomorphSpecQuotient hI).symm ⟨m, hm.isPrime⟩⟩

/-- For every prime `p` and exponent `k : ℕ`, the principal ideal `((p : ℤ_[p]) ^ k)` is an
admissible formal blow-up ideal of `ℤ_[p]` with respect to the maximal ideal `(p)`. -/
theorem isAdmissibleFormalIdeal_padicInt_span_pow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    IsAdmissibleFormalIdeal (IsLocalRing.maximalIdeal ℤ_[p])
      (Ideal.span {(p : ℤ_[p]) ^ k}) := by
  rw [PadicInt.maximalIdeal_eq_span_p, ← Ideal.span_singleton_pow]
  exact (isAdmissibleFormalIdeal_self_of_fg (Submodule.fg_span_singleton (p : ℤ_[p]))).pow k

/-- Over `ℤ_[p]`, the zero ideal `⊥` is *not* an admissible formal blow-up ideal with respect to
`(p)`, because `p` is non-nilpotent in the integral domain `ℤ_[p]`. -/
theorem not_isAdmissibleFormalIdeal_padicInt_bot (p : ℕ) [Fact p.Prime] :
    ¬ IsAdmissibleFormalIdeal (IsLocalRing.maximalIdeal ℤ_[p]) (⊥ : Ideal ℤ_[p]) := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  refine not_isAdmissibleFormalIdeal_bot_of_pow_ne_zero (Ideal.mem_span_singleton_self (p : ℤ_[p]))
    fun n ↦ pow_ne_zero n ?_
  exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

end PadicChecks

end RaynaudAffineAndPadicChecks

end PaperLib.AlgebraicGeometry
