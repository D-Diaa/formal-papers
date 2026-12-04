/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicTopology.Spectra.BimonoidalKTheory.SymmetricSpectrum
public import PaperLib.AlgebraicTopology.Spectra.StableEquivalence
public import PaperLib.AlgebraicTopology.Spectra.Stable.OrthogonalGroupAction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import TauCeti.Topology.MappingSpace.Based

import TauCeti.Topology.Homotopy.Cube.Sphere
import TauCeti.Topology.MappingSpace.Sphere.Basic

/-!
# Symmetric and Orthogonal Spectra, Ring and Module Spectra, Loop Adjunctions, and `SH` Cohomology

Under standard Lean axioms, this module develops universe-polymorphic stable homotopy carriers,
ring and module spectra, orthogonal spectra, and generalized cohomology representability extending
`PaperLib.AlgebraicTopology.Spectra.StableEquivalence` and
`PaperLib.AlgebraicTopology.Spectra.BimonoidalKTheory.SymmetricSpectrum`:

1. **Universe-polymorphic free spectra and the `Σ^∞_+ ⊣ Ω^∞` adjunction**:
   `freeSeqUniv`, `evaluationUniv`, `freeSpectrumUniv`, `freeSpectrumEvaluationAdjunctionUniv`,
   reduced suspension spectrum `suspensionSpectrumUniv` (`Σ^∞`), infinite loop space
   `infiniteLoopSpaceUniv` (`Ω^∞`), and unreduced suspension adjunction
   `unreducedSuspensionInfiniteLoopAdjunctionUniv`.
2. **Universe-polymorphic `ℤ`-graded stable homotopy groups `π_k(E)`**:
   `stableHomotopyGroupUniv`, functoriality `stableHomotopyGroupUnivFunctor`, loop degree shift
   `loopStableHomotopyGroupUnivAddEquiv`, vanishing in all degrees on the initial spectrum, and
   two-out-of-three / multiplicative closure for `stablePiEquivalencesUniv`.
3. **Associative (`A_∞`/monoid) ring spectra, commutative (`E_∞`/commutative monoid) ring spectra,
   and module spectra**: `RingSpectrumUniv`, `CommRingSpectrumUniv`, sphere ring spectra
   `sphereRingSpectrumUniv` and `commSphereRingSpectrumUniv`, `ModuleSpectrumUniv`, the
   free-forgetful module adjunction `freeForgetModuleSpectrumAdjunction`, and contravariant scalar
   restriction `restrictModuleSpectrum`.
4. **Orthogonal spectra and coordinate-permutation restriction**: `permToOrthogonal`,
   `permToOrthogonalGroup`, non-equivariant loop spaces `basedLoopN` and
   `basedLoopOneIsoLoopSpace`, Mandell–May–Schwede–Shipley `OrthogonalSpectrum` with jointly
   continuous `O(n)`-actions and associative equivariant iterated adjoint maps, forgetful functor
   `toTopSequentialSpectrum`, `OrthogonalSpectrum.IsOmegaSpectrum`, and nontrivial orthogonal
   spectrum witnesses `contractibleOrthogonalOmegaSpectrum` and `sphereOrthogonalSpectrum`.
5. **Stable homotopy category `SH`, generalized reduced cohomology, and Brown representability**:
   `StableHomotopyCat`, homotopy-invariance descent of `π₀ Map(Q-, E)^un` for `Ω`-spectra `E` to
   `shCohomologyZeroFunctor`, and the universal-element Yoneda–Brown representability equivalence
   on `StableHomotopyCat`.

## Main declarations

* `PaperLib.AlgebraicTopology.freeSeqUniv`, `PaperLib.AlgebraicTopology.evaluationUniv`,
  `PaperLib.AlgebraicTopology.freeSpectrumUniv`,
  `PaperLib.AlgebraicTopology.freeSpectrumEvaluationAdjunctionUniv`,
  `PaperLib.AlgebraicTopology.suspensionSpectrumUniv`,
  `PaperLib.AlgebraicTopology.unreducedSuspensionSpectrumUniv`,
  `PaperLib.AlgebraicTopology.infiniteLoopSpaceUniv`,
  `PaperLib.AlgebraicTopology.unreducedSuspensionInfiniteLoopAdjunctionUniv`.
* `PaperLib.AlgebraicTopology.stableHomotopyGroupUniv`,
  `PaperLib.AlgebraicTopology.stableHomotopyGroupUnivMap`,
  `PaperLib.AlgebraicTopology.stableHomotopyGroupUnivFunctor`,
  `PaperLib.AlgebraicTopology.loopStableHomotopyGroupUnivAddEquiv`,
  `PaperLib.AlgebraicTopology.subsingleton_stableHomotopyGroupUniv_initial`,
  `PaperLib.AlgebraicTopology.stablePiEquivalencesUniv`.
* `PaperLib.AlgebraicTopology.RingSpectrumUniv`,
  `PaperLib.AlgebraicTopology.CommRingSpectrumUniv`,
  `PaperLib.AlgebraicTopology.sphereRingSpectrumUniv`,
  `PaperLib.AlgebraicTopology.commSphereRingSpectrumUniv`,
  `PaperLib.AlgebraicTopology.commToRingSpectrumUniv`,
  `PaperLib.AlgebraicTopology.ModuleSpectrumUniv`,
  `PaperLib.AlgebraicTopology.freeModuleSpectrumFunctor`,
  `PaperLib.AlgebraicTopology.forgetModuleSpectrumFunctor`,
  `PaperLib.AlgebraicTopology.freeForgetModuleSpectrumAdjunction`,
  `PaperLib.AlgebraicTopology.restrictModuleSpectrum`.
* `PaperLib.AlgebraicTopology.permToOrthogonal`,
  `PaperLib.AlgebraicTopology.permToOrthogonalGroup`,
  `PaperLib.AlgebraicTopology.basedLoopN`,
  `PaperLib.AlgebraicTopology.basedLoopNMap`,
  `PaperLib.AlgebraicTopology.basedLoopOneIsoLoopSpace`,
  `PaperLib.AlgebraicTopology.OrthogonalSpectrum`,
  `PaperLib.AlgebraicTopology.OrthogonalSpectrum.adjointStructureMap`,
  `PaperLib.AlgebraicTopology.OrthogonalSpectrum.Hom`,
  `PaperLib.AlgebraicTopology.OrthogonalSpectrum.toTopSequentialSpectrum`,
  `PaperLib.AlgebraicTopology.OrthogonalSpectrum.IsOmegaSpectrum`,
  `PaperLib.AlgebraicTopology.contractibleOrthogonalOmegaSpectrum`,
  `PaperLib.AlgebraicTopology.sphereOrthogonalSpectrum`.
* `PaperLib.AlgebraicTopology.StableHomotopyCat`,
  `PaperLib.AlgebraicTopology.toStableHomotopyCat`,
  `PaperLib.AlgebraicTopology.shCohomologyZeroFunctor`,
  `PaperLib.AlgebraicTopology.IsBrownRepresentable`,
  `PaperLib.AlgebraicTopology.isBrownRepresentable_iff_universal_class`.

## References

* J. Frank Adams, *Stable homotopy and generalised homology*, Univ. Chicago Press, 1974.
* Edgar H. Brown, *Cohomology Theories*, Ann. of Math. 75 (1962), 467–484,
  doi:10.2307/1970209.
* Mark A. Hovey, Brooke E. Shipley, and Jeff Smith, *Symmetric spectra*, J. Amer. Math. Soc. 13
  (2000), 149–208, doi:10.1090/s0894-0347-99-00320-3.
* Michael A. Mandell, J. Peter May, Stefan Schwede, and Brooke Shipley, *Model Categories of
  Diagram Spectra*, Proc. London Math. Soc. 82 (2001), 441–512, doi:10.1112/s0024611501012692.
* Robert M. Switzer, *Algebraic Topology — Homotopy and Homology*, Springer-Verlag, 1975,
  doi:10.1007/978-3-642-61923-6.
-/

public section

open CategoryTheory MonoidalCategory Limits Opposite Simplicial TauCeti
open scoped DayFunctor OnePoint Topology

universe u v

namespace PaperLib.AlgebraicTopology

/-! ### 1. Universe-Polymorphic Free Spectra and `Σ^∞_+ ⊣ Ω^∞` -/

/-- Universe-polymorphic free symmetric sequence `G_n K` at level `n : ℕ` on `PointedSSet.{u}`. -/
noncomputable abbrev freeSeqUniv (n : ℕ) : PointedSSet.{u} ⥤ SymmetricSequence.{u} :=
  evaluationLeftAdjoint PointedSSet.{u} (FiniteBijection.mk n) ⋙
    (DayFunctor.equiv FiniteBijection PointedSSet.{u}).inverse

/-- Free-evaluation adjunction on universe-polymorphic symmetric sequences `SymmetricSequence.{u}`.
-/
noncomputable def freeSeqEvaluationAdjunctionUniv (n : ℕ) :
    freeSeqUniv.{u} n ⊣
      (DayFunctor.equiv FiniteBijection PointedSSet.{u}).functor ⋙
        (CategoryTheory.evaluation FiniteBijection PointedSSet.{u}).obj (FiniteBijection.mk n) :=
  (evaluationAdjunctionRight PointedSSet.{u} (FiniteBijection.mk n)).comp
    (DayFunctor.equiv FiniteBijection PointedSSet.{u}).symm.toAdjunction

/-- Exposed level-`n` evaluation functor `SymmetricSpectrumUniv.{u} ⥤ PointedSSet.{u}`. -/
noncomputable abbrev evaluationUniv (n : ℕ) : SymmetricSpectrumUniv.{u} ⥤ PointedSSet.{u} :=
  Mod.forget SymmetricSequence.sphereUniv.{u} ⋙
    (DayFunctor.equiv FiniteBijection PointedSSet.{u}).functor ⋙
    (CategoryTheory.evaluation FiniteBijection PointedSSet.{u}).obj (FiniteBijection.mk n)

/-- Universe-polymorphic free symmetric spectrum `F_n K` at level `n : ℕ` in
`SymmetricSpectrumUniv.{u}`. -/
noncomputable abbrev freeSpectrumUniv (n : ℕ) : PointedSSet.{u} ⥤ SymmetricSpectrumUniv.{u} :=
  freeSeqUniv.{u} n ⋙ TauCeti.freeMod SymmetricSequence.sphereUniv.{u}

/-- Level-`n` free-evaluation adjunction `F_n ⊣ Ev_n` on `SymmetricSpectrumUniv.{u}`. -/
noncomputable def freeSpectrumEvaluationAdjunctionUniv (n : ℕ) :
    freeSpectrumUniv.{u} n ⊣ evaluationUniv.{u} n :=
  (freeSeqEvaluationAdjunctionUniv.{u} n).comp
    (TauCeti.freeModAdjunction SymmetricSequence.sphereUniv.{u})

/-- Universal generator `K ⟶ (F_n K)_n` of `freeSpectrumUniv n`. -/
noncomputable def freeSpectrumUnivι (n : ℕ) (K : PointedSSet.{u}) :
    K ⟶ (evaluationUniv.{u} n).obj ((freeSpectrumUniv.{u} n).obj K) :=
  (freeSpectrumEvaluationAdjunctionUniv.{u} n).unit.app K

/-- Universal extension `(F_n K) ⟶ E` of a level-`n` morphism `K ⟶ E_n`. -/
noncomputable def freeSpectrumUnivDesc {n : ℕ} {K : PointedSSet.{u}}
    (E : SymmetricSpectrumUniv.{u}) (f : K ⟶ (evaluationUniv.{u} n).obj E) :
    (freeSpectrumUniv.{u} n).obj K ⟶ E :=
  ((freeSpectrumEvaluationAdjunctionUniv.{u} n).homEquiv K E).symm f

/-- `freeSpectrumUnivDesc` recovers `f` upon composing with the universal generator. -/
theorem freeSpectrumUnivι_desc {n : ℕ} {K : PointedSSet.{u}} (E : SymmetricSpectrumUniv.{u})
    (f : K ⟶ (evaluationUniv.{u} n).obj E) :
    freeSpectrumUnivι.{u} n K ≫ (evaluationUniv.{u} n).map (freeSpectrumUnivDesc E f) = f := by
  simpa only [freeSpectrumUnivι, freeSpectrumUnivDesc, Adjunction.homEquiv_unit] using
    ((freeSpectrumEvaluationAdjunctionUniv.{u} n).homEquiv K E).apply_symm_apply f

/-- Morphisms out of `freeSpectrumUniv n` are uniquely determined on `freeSpectrumUnivι`. -/
@[ext]
theorem freeSpectrumUniv_hom_ext {n : ℕ} {K : PointedSSet.{u}} {E : SymmetricSpectrumUniv.{u}}
    {f g : (freeSpectrumUniv.{u} n).obj K ⟶ E}
    (h : freeSpectrumUnivι.{u} n K ≫ (evaluationUniv.{u} n).map f =
      freeSpectrumUnivι.{u} n K ≫ (evaluationUniv.{u} n).map g) :
    f = g := by
  apply ((freeSpectrumEvaluationAdjunctionUniv.{u} n).homEquiv K E).injective
  simpa only [Adjunction.homEquiv_unit, freeSpectrumUnivι] using h

/-- Reduced suspension spectrum functor `Σ^∞ = F_0 : PointedSSet.{u} ⥤ SymmetricSpectrumUniv.{u}`.
-/
noncomputable abbrev suspensionSpectrumUniv : PointedSSet.{u} ⥤ SymmetricSpectrumUniv.{u} :=
  freeSpectrumUniv.{u} 0

/-- Unreduced suspension spectrum functor `Σ^∞_+ : SSet.{u} ⥤ SymmetricSpectrumUniv.{u}`. -/
noncomputable abbrev unreducedSuspensionSpectrumUniv : SSet.{u} ⥤ SymmetricSpectrumUniv.{u} :=
  PointedSSet.addBasepoint.{u} ⋙ suspensionSpectrumUniv.{u}

/-- Zero-space / infinite-loop-space functor `Ω^∞ : SymmetricSpectrumUniv.{u} ⥤ SSet.{u}`
evaluating the underlying simplicial set at level `0` (representing the infinite loop space on
`Ω`-spectra). -/
noncomputable abbrev infiniteLoopSpaceUniv : SymmetricSpectrumUniv.{u} ⥤ SSet.{u} :=
  evaluationUniv.{u} 0 ⋙ PointedSSet.forgetBasepoint.{u}

/-- Fundamental unreduced suspension / infinite loop space adjunction `Σ^∞_+ ⊣ Ω^∞`. -/
noncomputable def unreducedSuspensionInfiniteLoopAdjunctionUniv :
    unreducedSuspensionSpectrumUniv.{u} ⊣ infiniteLoopSpaceUniv.{u} :=
  PointedSSet.addBasepointForgetAdjunction.{u}.comp (freeSpectrumEvaluationAdjunctionUniv.{u} 0)

/-! ### 2. Universe-Polymorphic `ℤ`-Graded Stable Homotopy Groups `π_k(E)` -/

/-- `k`-th stable homotopy group `π_k^{\mathrm{st}}(E)` (`k ∈ ℤ`) of a universe-polymorphic
symmetric spectrum `E : SymmetricSpectrumUniv.{u}` via geometric realization. -/
@[expose]
def stableHomotopyGroupUniv (E : SymmetricSpectrumUniv.{u}) (k : ℤ) : Type u :=
  (SymmetricSpectrumUniv.realizeTop.obj E).stableHomotopyGroup k

/-- Canonical colimit abelian group structure on `stableHomotopyGroupUniv E k`. -/
noncomputable instance instAddCommGroupStableHomotopyGroupUniv
    (E : SymmetricSpectrumUniv.{u}) (k : ℤ) :
    AddCommGroup (stableHomotopyGroupUniv E k) :=
  inferInstanceAs (AddCommGroup ((SymmetricSpectrumUniv.realizeTop.obj E).stableHomotopyGroup k))

/-- Induced homomorphism `π_k(f) : π_k(E) →+ π_k(F)` of a morphism `f : E ⟶ F`. -/
@[expose]
noncomputable def stableHomotopyGroupUnivMap {E F : SymmetricSpectrumUniv.{u}} (f : E ⟶ F)
    (k : ℤ) : stableHomotopyGroupUniv E k →+ stableHomotopyGroupUniv F k :=
  TopSequentialSpectrum.stableHomotopyGroupMap (SymmetricSpectrumUniv.realizeTop.map f) k

/-- Identity functoriality of `stableHomotopyGroupUnivMap`. -/
@[simp]
theorem stableHomotopyGroupUnivMap_id (E : SymmetricSpectrumUniv.{u}) (k : ℤ) :
    stableHomotopyGroupUnivMap (𝟙 E) k = AddMonoidHom.id (stableHomotopyGroupUniv E k) := by
  unfold stableHomotopyGroupUniv stableHomotopyGroupUnivMap
  rw [CategoryTheory.Functor.map_id, TopSequentialSpectrum.stableHomotopyGroupMap_id]
  rfl

/-- Composition functoriality of `stableHomotopyGroupUnivMap`. -/
@[simp]
theorem stableHomotopyGroupUnivMap_comp {E F G : SymmetricSpectrumUniv.{u}}
    (f : E ⟶ F) (g : F ⟶ G) (k : ℤ) :
    stableHomotopyGroupUnivMap (f ≫ g) k =
      (stableHomotopyGroupUnivMap g k).comp (stableHomotopyGroupUnivMap f k) := by
  unfold stableHomotopyGroupUniv stableHomotopyGroupUnivMap
  rw [CategoryTheory.Functor.map_comp, TopSequentialSpectrum.stableHomotopyGroupMap_comp]
  rfl

/-- `k`-th stable homotopy group functor `π_k : SymmetricSpectrumUniv.{u} ⥤ AddCommGrpCat.{u}`. -/
noncomputable def stableHomotopyGroupUnivFunctor (k : ℤ) :
    SymmetricSpectrumUniv.{u} ⥤ AddCommGrpCat.{u} :=
  SymmetricSpectrumUniv.realizeTop.{u} ⋙ TopSequentialSpectrum.stableHomotopyGroupFunctor k

/-- Loop-shift isomorphism `π_k(Ω |E|) ≃+ π_{k+1}(E)` on `stableHomotopyGroupUniv`. -/
noncomputable def loopStableHomotopyGroupUnivAddEquiv (E : SymmetricSpectrumUniv.{u}) (k : ℤ) :
    (TopSequentialSpectrum.loopFunctor.obj
      (SymmetricSpectrumUniv.realizeTop.obj E)).stableHomotopyGroup k ≃+
      stableHomotopyGroupUniv E (k + 1) :=
  TopSequentialSpectrum.loopStableHomotopyGroupAddEquiv
    (SymmetricSpectrumUniv.realizeTop.obj E) k

private lemma subsingleton_realize_initial_level_univ (n : ℕ) :
    Subsingleton |(((⊥_ SymmetricSpectrumUniv.{u}).levelObj n).right)| := by
  have hInit : IsInitial ((evaluationUniv.{u} n).obj (⊥_ SymmetricSpectrumUniv.{u})) :=
    initialIsInitial.isInitialObj (evaluationUniv.{u} n) _
  let e : (⊥_ SymmetricSpectrumUniv.{u}).levelObj n ≅ Under.mk (𝟙 (Δ[0] : SSet.{u})) :=
    hInit.uniqueUpToIso Under.mkIdInitial
  let eTop : |(((⊥_ SymmetricSpectrumUniv.{u}).levelObj n).right)| ≅ |(Δ[0] : SSet.{u})| :=
    SSet.toTop.mapIso ((Under.forget (Δ[0] : SSet.{u})).mapIso e)
  exact (TopCat.homeoOfIso eTop).toEquiv.subsingleton

/-- All `ℤ`-graded stable homotopy groups of the initial spectrum `⊥_ SymmetricSpectrumUniv.{u}`
vanish. -/
theorem subsingleton_stableHomotopyGroupUniv_initial (k : ℤ) :
    Subsingleton (stableHomotopyGroupUniv (⊥_ SymmetricSpectrumUniv.{u}) k) := by
  refine ⟨fun a b ↦ ?_⟩
  have hzero : ∀ z : stableHomotopyGroupUniv (⊥_ SymmetricSpectrumUniv.{u}) k, z = 0 := fun z ↦ by
    obtain ⟨r, x, rfl⟩ := PaperLib.AddCommGroup.StepDirectLimit.exists_of z
    have : Subsingleton
        ((SymmetricSpectrumUniv.realizeTop.obj (⊥_ SymmetricSpectrumUniv.{u})).level
          (TopSequentialSpectrum.stemSpaceStart k + r)).carrier := by
      rw [SymmetricSpectrumUniv.realizeTop_obj_level_carrier]
      exact subsingleton_realize_initial_level_univ (TopSequentialSpectrum.stemSpaceStart k + r)
    rw [Subsingleton.elim x 0, map_zero]
    rfl
  exact (hzero a).trans (hzero b).symm

/-- Morphisms in `SymmetricSpectrumUniv.{u}` inducing isomorphisms on `π_k` for every `k : ℤ`. -/
@[expose]
def stablePiEquivalencesUniv : MorphismProperty SymmetricSpectrumUniv.{u} :=
  TopSequentialSpectrum.stablePiEquivalences.{u}.inverseImage SymmetricSpectrumUniv.realizeTop.{u}

/-- Explicit `∀ k : ℤ` bijectivity characterization of `stablePiEquivalencesUniv`. -/
@[grind =]
theorem mem_stablePiEquivalencesUniv_iff {E F : SymmetricSpectrumUniv.{u}} {f : E ⟶ F} :
    stablePiEquivalencesUniv f ↔ ∀ k : ℤ, Function.Bijective (stableHomotopyGroupUnivMap f k) :=
  TopSequentialSpectrum.mem_stablePiEquivalences_iff

/-- Multiplicative closure (identities and composition) of `stablePiEquivalencesUniv`. -/
instance instIsMultiplicativeStablePiEquivalencesUniv :
    stablePiEquivalencesUniv.{u}.IsMultiplicative where
  id_mem E := mem_stablePiEquivalencesUniv_iff.mpr fun k ↦ by
    rw [stableHomotopyGroupUnivMap_id]
    exact Function.bijective_id
  comp_mem f g hf hg := mem_stablePiEquivalencesUniv_iff.mpr fun k ↦ by
    rw [stableHomotopyGroupUnivMap_comp]
    exact (mem_stablePiEquivalencesUniv_iff.mp hg k).comp
      (mem_stablePiEquivalencesUniv_iff.mp hf k)

/-- Two-out-of-three property for `stablePiEquivalencesUniv`. -/
instance instHasTwoOutOfThreeStablePiEquivalencesUniv :
    stablePiEquivalencesUniv.{u}.HasTwoOutOfThreeProperty where
  of_postcomp f g hg hfg := mem_stablePiEquivalencesUniv_iff.mpr fun k ↦ by
    have hcomp := mem_stablePiEquivalencesUniv_iff.mp hfg k
    rw [stableHomotopyGroupUnivMap_comp] at hcomp
    have hgk := mem_stablePiEquivalencesUniv_iff.mp hg k
    refine ⟨fun a b hab ↦ hcomp.1 ?_, fun y ↦ ?_⟩
    · simp only [AddMonoidHom.comp_apply, hab]
    · obtain ⟨x, hx⟩ := hcomp.2 (stableHomotopyGroupUnivMap g k y)
      exact ⟨x, hgk.1 hx⟩
  of_precomp f g hf hfg := mem_stablePiEquivalencesUniv_iff.mpr fun k ↦ by
    have hcomp := mem_stablePiEquivalencesUniv_iff.mp hfg k
    rw [stableHomotopyGroupUnivMap_comp] at hcomp
    have hfk := mem_stablePiEquivalencesUniv_iff.mp hf k
    refine ⟨fun y₁ y₂ hy ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨x₁, rfl⟩ := hfk.2 y₁
      obtain ⟨x₂, rfl⟩ := hfk.2 y₂
      exact congrArg (stableHomotopyGroupUnivMap f k) (hcomp.1 hy)
    · obtain ⟨x, rfl⟩ := hcomp.2 z
      exact ⟨stableHomotopyGroupUnivMap f k x, rfl⟩

/-! ### 3. Associative (`A_∞`) and Commutative (`E_∞`) Ring Spectra and Module Spectra -/

/-- Universe-polymorphic associative unital ring spectra `Mon SymmetricSpectrumUniv.{u}` with
respect to the Day-convolution smash product. -/
noncomputable abbrev RingSpectrumUniv : Type (u + 1) :=
  Mon SymmetricSpectrumUniv.{u}

/-- Universe-polymorphic commutative (`E_∞`) ring spectra `CommMon SymmetricSpectrumUniv.{u}` with
respect to the Day-convolution smash product. -/
noncomputable abbrev CommRingSpectrumUniv : Type (u + 1) :=
  CommMon SymmetricSpectrumUniv.{u}

/-- The sphere ring spectrum `𝕊_u` as the trivial monoid on the monoidal unit of
`SymmetricSpectrumUniv.{u}`. -/
@[expose]
noncomputable def sphereRingSpectrumUniv : RingSpectrumUniv.{u} :=
  Mon.trivial SymmetricSpectrumUniv.{u}

/-- The commutative (`E_∞`) sphere ring spectrum `𝕊_u ∈ CommMon SymmetricSpectrumUniv.{u}`. -/
@[expose]
noncomputable def commSphereRingSpectrumUniv : CommRingSpectrumUniv.{u} :=
  CommMon.trivial SymmetricSpectrumUniv.{u}

/-- Forgetful functor from commutative symmetric ring spectra to associative symmetric ring
spectra. -/
noncomputable abbrev commToRingSpectrumUniv : CommRingSpectrumUniv.{u} ⥤ RingSpectrumUniv.{u} :=
  CommMon.forget₂Mon SymmetricSpectrumUniv.{u}

/-- Category of left module spectra `Mod SymmetricSpectrumUniv.{u} R.X` over an associative ring
spectrum `R : RingSpectrumUniv.{u}`. -/
noncomputable abbrev ModuleSpectrumUniv (R : RingSpectrumUniv.{u}) : Type (u + 1) :=
  Mod SymmetricSpectrumUniv.{u} R.X

/-- Free left `R`-module spectrum functor `E ↦ R ∧ E`. -/
noncomputable abbrev freeModuleSpectrumFunctor (R : RingSpectrumUniv.{u}) :
    SymmetricSpectrumUniv.{u} ⥤ ModuleSpectrumUniv R :=
  TauCeti.freeMod R.X

/-- Forgetful functor from left `R`-module spectra to underlying symmetric spectra. -/
noncomputable abbrev forgetModuleSpectrumFunctor (R : RingSpectrumUniv.{u}) :
    ModuleSpectrumUniv R ⥤ SymmetricSpectrumUniv.{u} :=
  Mod.forget R.X

/-- Free-forgetful adjunction `(R ∧ -) ⊣ U` between symmetric spectra and left `R`-module
spectra. -/
noncomputable def freeForgetModuleSpectrumAdjunction (R : RingSpectrumUniv.{u}) :
    freeModuleSpectrumFunctor R ⊣ forgetModuleSpectrumFunctor R :=
  TauCeti.freeModAdjunction R.X

/-- Contravariant restriction-of-scalars functor `ModuleSpectrumUniv S ⥤ ModuleSpectrumUniv R`
along a ring-spectrum morphism `f : R ⟶ S`. -/
@[expose]
noncomputable def restrictModuleSpectrum {R S : RingSpectrumUniv.{u}} (f : R ⟶ S) :
    ModuleSpectrumUniv S ⥤ ModuleSpectrumUniv R :=
  Mod.comap f.hom

/-- Restriction of scalars along the identity ring-spectrum morphism preserves underlying spectra.
-/
theorem restrictModuleSpectrum_id (R : RingSpectrumUniv.{u}) (M : ModuleSpectrumUniv R) :
    ((restrictModuleSpectrum (𝟙 R)).obj M).X = M.X := rfl

/-- Restriction of scalars along a composite `f ≫ g` preserves underlying spectra. -/
theorem restrictModuleSpectrum_comp {R S T : RingSpectrumUniv.{u}} (f : R ⟶ S) (g : S ⟶ T)
    (M : ModuleSpectrumUniv T) :
    ((restrictModuleSpectrum (f ≫ g)).obj M).X =
      ((restrictModuleSpectrum f).obj ((restrictModuleSpectrum g).obj M)).X := rfl

/-! ### 4. Orthogonal Spectra and Coordinate-Permutation Embedding -/

/-- Group homomorphism embedding the symmetric group `Equiv.Perm (Fin n)` into the orthogonal group
`EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)` via coordinate permutation. -/
@[expose]
noncomputable def permToOrthogonal (n : ℕ) :
    Equiv.Perm (Fin n) →* (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) where
  toFun σ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
  map_one' := by ext v i; rfl
  map_mul' _ _ := by ext v i; rfl

/-- Action of `permToOrthogonal n σ` on standard basis vectors `EuclideanSpace.single j c`. -/
@[simp]
theorem permToOrthogonal_apply_single (n : ℕ) (σ : Equiv.Perm (Fin n)) (j : Fin n) (c : ℝ) :
    permToOrthogonal n σ (EuclideanSpace.single j c) = EuclideanSpace.single (σ j) c :=
  EuclideanSpace.piLpCongrLeft_single σ j c

/-- Group homomorphism embedding `Equiv.Perm (Fin n)` into the orthogonal matrix group
`Matrix.orthogonalGroup (Fin n) ℝ` via coordinate permutation. -/
@[expose]
noncomputable def permToOrthogonalGroup (n : ℕ) :
    Equiv.Perm (Fin n) →* ↥(Matrix.orthogonalGroup (Fin n) ℝ) :=
  linearIsometryEquivToOrthGroup.comp (permToOrthogonal n)

/-- Recovering `permToOrthogonal n σ` from `permToOrthogonalGroup n σ`. -/
@[simp]
theorem orthGroupToLinearIsometryEquiv_permToOrthogonalGroup (n : ℕ)
    (σ : Equiv.Perm (Fin n)) :
    orthGroupToLinearIsometryEquiv (permToOrthogonalGroup n σ) = permToOrthogonal n σ :=
  orthGroupToLinearIsometryEquiv_linearIsometryEquivToOrthGroup (permToOrthogonal n σ)

/-- Matrix-entry evaluation of `permToOrthogonalGroup n σ`. -/
theorem permToOrthogonalGroup_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (permToOrthogonalGroup n σ).1 i j = if i = σ j then 1 else 0 := by
  change ((permToOrthogonal n σ) (PiLp.single 2 j (1 : ℝ))).ofLp i = _
  have hs : PiLp.single 2 j (1 : ℝ) = EuclideanSpace.single j (1 : ℝ) := rfl
  rw [hs, permToOrthogonal_apply_single]
  simp [EuclideanSpace.single, PiLp.single_apply]

/-- Pointed space of based maps `Map_*(S^m, X)` out of `S^m = OnePoint (ℝ^m)`. -/
@[expose]
def basedLoopN (m : ℕ) (X : BasedTopologicalSpace.{u}) : BasedTopologicalSpace.{u} where
  carrier := BasedMap (OnePoint (EuclideanSpace ℝ (Fin m))) X.carrier ∞ X.basepoint
  basepoint := ⟨ContinuousMap.const _ X.basepoint, ContinuousMap.const_apply _ _⟩

/-- Functorial action of `basedLoopN m` on pointed continuous maps `X ⟶ Y`. -/
@[expose]
def basedLoopNMap (m : ℕ) {X Y : BasedTopologicalSpace.{u}} (f : X ⟶ Y) :
    basedLoopN m X ⟶ basedLoopN m Y where
  toContinuousMap := ⟨BasedMap.map f.toContinuousMap f.map_basepoint, BasedMap.continuous_map _ _⟩
  map_basepoint := Subtype.ext <| ContinuousMap.ext fun _ ↦
    (BasedMap.map_apply f.toContinuousMap f.map_basepoint _ _).trans f.map_basepoint

/-- Pointwise evaluation of `basedLoopNMap m f`. -/
theorem basedLoopNMap_apply (m : ℕ) {X Y : BasedTopologicalSpace.{u}} (f : X ⟶ Y)
    (γ : (basedLoopN m X).carrier) (v : OnePoint (EuclideanSpace ℝ (Fin m))) :
    ((basedLoopNMap m f).toContinuousMap γ).1 v = f.toContinuousMap (γ.1 v) :=
  BasedMap.map_apply f.toContinuousMap f.map_basepoint γ v

/-- Identity law for `basedLoopNMap m`. -/
theorem basedLoopNMap_id (m : ℕ) (X : BasedTopologicalSpace.{u}) :
    basedLoopNMap m (𝟙 X) = 𝟙 (basedLoopN m X) := by
  refine BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun γ ↦
    Subtype.ext <| ContinuousMap.ext fun v ↦ ?_
  have hL : ((basedLoopNMap m (𝟙 X)).toContinuousMap γ).1 v =
      (𝟙 X : X ⟶ X).toContinuousMap (γ.1 v) :=
    basedLoopNMap_apply m (𝟙 X) γ v
  have h1 : (𝟙 X : X ⟶ X).toContinuousMap (γ.1 v) = γ.1 v :=
    BasedTopologicalSpace.Hom.id_apply (γ.1 v)
  have hR : ((𝟙 (basedLoopN m X) : basedLoopN m X ⟶ basedLoopN m X).toContinuousMap γ).1 v =
      γ.1 v :=
    congrArg (fun φ : (basedLoopN m X).carrier ↦ φ.1 v) (BasedTopologicalSpace.Hom.id_apply γ)
  exact hL.trans (h1.trans hR.symm)

/-- Composition law for `basedLoopNMap m`. -/
theorem basedLoopNMap_comp (m : ℕ) {X Y Z : BasedTopologicalSpace.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    basedLoopNMap m (f ≫ g) = basedLoopNMap m f ≫ basedLoopNMap m g := by
  refine BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun γ ↦
    Subtype.ext <| ContinuousMap.ext fun v ↦ ?_
  have hL : ((basedLoopNMap m (f ≫ g)).toContinuousMap γ).1 v =
      (f ≫ g).toContinuousMap (γ.1 v) :=
    basedLoopNMap_apply m (f ≫ g) γ v
  have hcomp : (f ≫ g : X ⟶ Z).toContinuousMap (γ.1 v) =
      g.toContinuousMap (f.toContinuousMap (γ.1 v)) :=
    BasedTopologicalSpace.Hom.comp_apply g f (γ.1 v)
  have hR : ((basedLoopNMap m f ≫ basedLoopNMap m g :
      basedLoopN m X ⟶ basedLoopN m Z).toContinuousMap γ).1 v =
      g.toContinuousMap (f.toContinuousMap (γ.1 v)) := by
    have h1 : ((basedLoopNMap m f ≫ basedLoopNMap m g :
          basedLoopN m X ⟶ basedLoopN m Z).toContinuousMap γ).1 v =
        ((basedLoopNMap m g).toContinuousMap ((basedLoopNMap m f).toContinuousMap γ)).1 v :=
      congrArg (fun φ : (basedLoopN m Z).carrier ↦ φ.1 v)
        (BasedTopologicalSpace.Hom.comp_apply (basedLoopNMap m g) (basedLoopNMap m f) γ)
    rw [h1, basedLoopNMap_apply, basedLoopNMap_apply]
  exact hL.trans (hcomp.trans hR.symm)

private noncomputable def euclideanOneHomeomorph : EuclideanSpace ℝ (Fin 1) ≃ₜ (Fin 1 → ℝ) where
  toFun := WithLp.ofLp
  invFun := WithLp.toLp 2
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (PiLp.lipschitzWith_ofLp 2 (fun _ : Fin 1 ↦ ℝ)).continuous
  continuous_invFun := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 1 ↦ ℝ)).continuous

private noncomputable def sphereOneBasepoint : ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by
    rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single]
    norm_num⟩

private noncomputable def onePointEuclideanOneEquivSphereOne :
    OnePoint (EuclideanSpace ℝ (Fin 1)) ≃ₜ ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (Homeomorph.onePointCongr euclideanOneHomeomorph).trans
    (TauCeti.onePointHomeomorphSphere 1 sphereOneBasepoint)

private lemma onePointEuclideanOneEquivSphereOne_infty :
    onePointEuclideanOneEquivSphereOne (∞ : OnePoint (EuclideanSpace ℝ (Fin 1))) =
      sphereOneBasepoint :=
  TauCeti.onePointHomeomorphSphere_infty 1 sphereOneBasepoint

private lemma onePointEuclideanOneEquivSphereOne_symm_basepoint :
    onePointEuclideanOneEquivSphereOne.symm sphereOneBasepoint = ∞ :=
  onePointEuclideanOneEquivSphereOne.symm_apply_eq.mpr
    onePointEuclideanOneEquivSphereOne_infty.symm

private noncomputable def onePointToSphereOneMap :
    C(OnePoint (EuclideanSpace ℝ (Fin 1)), ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :=
  ⟨onePointEuclideanOneEquivSphereOne, onePointEuclideanOneEquivSphereOne.continuous⟩

private noncomputable def sphereOneToOnePointMap :
    C(↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1), OnePoint (EuclideanSpace ℝ (Fin 1))) :=
  ⟨onePointEuclideanOneEquivSphereOne.symm, onePointEuclideanOneEquivSphereOne.symm.continuous⟩

/-- Canonical isomorphism `basedLoopN 1 X ≅ loopFunctor.obj X` identifying based maps out of
`OnePoint (ℝ^1)` with based loops `Path X.basepoint X.basepoint`. -/
noncomputable def basedLoopOneIsoLoopSpace (X : BasedTopologicalSpace.{u}) :
    basedLoopN 1 X ≅ PaperLib.BasedTopologicalSpace.loopFunctor.obj X :=
  let s₀ := sphereOneBasepoint
  let e := BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace 1 X s₀
  let homB : basedLoopN 1 X ⟶ PaperLib.BasedTopologicalSpace.loopFunctor.obj X :=
    { toContinuousMap :=
        ⟨fun φ ↦ e ⟨φ.1.comp sphereOneToOnePointMap, by
            change φ.1 (onePointEuclideanOneEquivSphereOne.symm s₀) = X.basepoint
            rw [onePointEuclideanOneEquivSphereOne_symm_basepoint]; exact φ.2⟩,
          e.continuous.comp (Continuous.subtype_mk
            ((ContinuousMap.continuous_precomp sphereOneToOnePointMap).comp
              continuous_subtype_val) fun φ ↦ by
              change φ.1 (onePointEuclideanOneEquivSphereOne.symm s₀) = X.basepoint
              rw [onePointEuclideanOneEquivSphereOne_symm_basepoint]; exact φ.2)⟩
      map_basepoint :=
        BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace_const 1 X s₀ }
  let invB : PaperLib.BasedTopologicalSpace.loopFunctor.obj X ⟶ basedLoopN 1 X :=
    { toContinuousMap :=
        ⟨fun γ ↦ ⟨(e.symm γ).1.comp onePointToSphereOneMap, by
            change (e.symm γ).1 (onePointEuclideanOneEquivSphereOne ∞) = X.basepoint
            rw [onePointEuclideanOneEquivSphereOne_infty]; exact (e.symm γ).2⟩,
          Continuous.subtype_mk ((ContinuousMap.continuous_precomp onePointToSphereOneMap).comp
            ((@continuous_subtype_val C(↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
              X.carrier) _ _).comp e.symm.continuous)) fun γ ↦ by
              change (e.symm γ).1 (onePointEuclideanOneEquivSphereOne ∞) = X.basepoint
              rw [onePointEuclideanOneEquivSphereOne_infty]; exact (e.symm γ).2⟩
      map_basepoint := by
        apply Subtype.ext; apply ContinuousMap.ext; intro z
        have hconst : e.symm (X.iteratedLoopSpace 1).basepoint =
            ⟨ContinuousMap.const _ X.basepoint, ContinuousMap.const_apply _ _⟩ :=
          e.symm_apply_eq.mpr
            (BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace_const 1 X s₀).symm
        change ((e.symm (X.iteratedLoopSpace 1).basepoint).1
          (onePointEuclideanOneEquivSphereOne z)) = X.basepoint
        rw [hconst]; rfl }
  { hom := homB
    inv := invB
    hom_inv_id := BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun φ ↦ by
      have hL : (homB ≫ invB).toContinuousMap φ = invB.toContinuousMap (homB.toContinuousMap φ) :=
        congrArg (fun k : C(_, _) ↦ k φ)
          (BasedTopologicalSpace.Hom.toContinuousMap_comp invB homB)
      have hR : (𝟙 (basedLoopN 1 X) : basedLoopN 1 X ⟶ basedLoopN 1 X).toContinuousMap φ = φ :=
        congrArg (fun k : C(_, _) ↦ k φ) (BasedTopologicalSpace.Hom.toContinuousMap_id _)
      refine hL.trans (Subtype.ext <| ContinuousMap.ext fun z ↦ ?_) |>.trans hR.symm
      change ((e.symm (e _)).1 (onePointEuclideanOneEquivSphereOne z)) = φ.1 z
      rw [e.symm_apply_apply]
      exact congrArg φ.1 (onePointEuclideanOneEquivSphereOne.symm_apply_apply z)
    inv_hom_id := BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun γ ↦ by
      have hL : (invB ≫ homB).toContinuousMap γ = homB.toContinuousMap (invB.toContinuousMap γ) :=
        congrArg (fun k : C(_, _) ↦ k γ)
          (BasedTopologicalSpace.Hom.toContinuousMap_comp homB invB)
      have hR : (BasedTopologicalSpace.Hom.id
          (PaperLib.BasedTopologicalSpace.loopFunctor.obj X)).toContinuousMap γ = γ :=
        BasedTopologicalSpace.Hom.id_apply γ
      refine hL.trans ((congrArg e ?_).trans (e.apply_symm_apply γ)) |>.trans hR.symm
      apply Subtype.ext; apply ContinuousMap.ext; intro w
      exact congrArg (e.symm γ).1 (onePointEuclideanOneEquivSphereOne.apply_symm_apply w) }

/-- Naturality of `basedLoopOneIsoLoopSpace` with respect to pointed continuous maps. -/
theorem basedLoopOneIsoLoopSpace_naturality {X Y : BasedTopologicalSpace.{u}} (f : X ⟶ Y) :
    (basedLoopOneIsoLoopSpace X).hom ≫ PaperLib.BasedTopologicalSpace.loopFunctor.map f =
      basedLoopNMap 1 f ≫ (basedLoopOneIsoLoopSpace Y).hom := by
  refine BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun φ ↦ ?_
  change (BasedTopologicalSpace.Hom.comp (PaperLib.BasedTopologicalSpace.loopFunctor.map f)
      (basedLoopOneIsoLoopSpace X).hom).toContinuousMap φ =
    (BasedTopologicalSpace.Hom.comp (basedLoopOneIsoLoopSpace Y).hom
      (basedLoopNMap 1 f)).toContinuousMap φ
  rw [BasedTopologicalSpace.Hom.toContinuousMap_comp,
    BasedTopologicalSpace.Hom.toContinuousMap_comp,
    ContinuousMap.comp_apply, ContinuousMap.comp_apply]
  let s₀ := sphereOneBasepoint
  let eX := BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace 1 X s₀
  let eY := BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace 1 Y s₀
  let φ' : BasedMap ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      X.carrier s₀ X.basepoint :=
    ⟨φ.1.comp sphereOneToOnePointMap, by
      change φ.1 (onePointEuclideanOneEquivSphereOne.symm s₀) = X.basepoint
      rw [onePointEuclideanOneEquivSphereOne_symm_basepoint]; exact φ.2⟩
  let φ'' : BasedMap ↑(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
      Y.carrier s₀ Y.basepoint :=
    ⟨((basedLoopNMap 1 f).toContinuousMap φ).1.comp sphereOneToOnePointMap, by
      change ((basedLoopNMap 1 f).toContinuousMap φ).1
        (onePointEuclideanOneEquivSphereOne.symm s₀) = Y.basepoint
      rw [onePointEuclideanOneEquivSphereOne_symm_basepoint]
      exact ((basedLoopNMap 1 f).toContinuousMap φ).2⟩
  have hmap : φ'' = BasedMap.map f.toContinuousMap f.map_basepoint φ' := by
    apply Subtype.ext; apply ContinuousMap.ext; intro s
    have h1 := BasedMap.map_apply f.toContinuousMap f.map_basepoint φ
      (onePointEuclideanOneEquivSphereOne.symm s)
    have h2 := BasedMap.map_apply f.toContinuousMap f.map_basepoint φ' s
    exact h1.trans h2.symm
  have hiter : f.iteratedLoopSpace 1 = f.loopSpace :=
    (BasedTopologicalSpace.Hom.iteratedLoopSpace_succ f 0).trans
      (BasedTopologicalSpace.Hom.iteratedLoopSpace_zero f.loopSpace)
  have hnat := BasedTopologicalSpace.basedMapSphereHomeomorphIteratedLoopSpace_map 1 f s₀ φ'
  have hlhs : (PaperLib.BasedTopologicalSpace.loopFunctor.map f).toContinuousMap
      ((basedLoopOneIsoLoopSpace X).hom.toContinuousMap φ) = f.iteratedLoopSpace 1 (eX φ') := by
    have hloop : (PaperLib.BasedTopologicalSpace.loopFunctor.map f).toContinuousMap
        ((basedLoopOneIsoLoopSpace X).hom.toContinuousMap φ) = f.loopSpace (eX φ') := by
      dsimp only [basedLoopOneIsoLoopSpace]
      exact congrArg f.loopSpace (congrArg eX (Subtype.ext rfl))
    exact hloop.trans (congrArg (fun ψ ↦ ψ (eX φ')) hiter.symm)
  have hrhs : (basedLoopOneIsoLoopSpace Y).hom.toContinuousMap
      ((basedLoopNMap 1 f).toContinuousMap φ) = eY φ'' := by
    dsimp only [basedLoopOneIsoLoopSpace]; exact congrArg eY (Subtype.ext rfl)
  exact hlhs.trans (hnat.symm.trans (congrArg eY hmap.symm)) |>.trans hrhs.symm

/-- An **orthogonal spectrum** (`OrthogonalSpectrum.{u}`, Mandell–May–Schwede–Shipley 2001,
Definition 2.2) consists of pointed topological spaces `level n` equipped with jointly continuous
orthogonal `O(n)`-automorphism actions and `(O(n) × O(m))`-equivariant iterated adjoint structure
maps `E_n ⟶ Map_*(S^m, E_{n+m})` satisfying unitality and associativity. -/
structure OrthogonalSpectrum where
  /-- Level-`n` pointed topological space. -/
  level : ℕ → BasedTopologicalSpace.{u}
  /-- Orthogonal `O(n)`-action on `level n` by pointed automorphisms. -/
  orthAct : ∀ n : ℕ, ↥(Matrix.orthogonalGroup (Fin n) ℝ) →* Aut (level n)
  /-- Joint continuity of the `O(n)`-action on `level n`. -/
  continuous_orthAct : ∀ n : ℕ, Continuous (fun p :
      ↥(Matrix.orthogonalGroup (Fin n) ℝ) × (level n).carrier ↦
    ((orthAct n p.1).asIso.hom : level n ⟶ level n).toContinuousMap p.2)
  /-- Iterated adjoint structure map `E_n ⟶ Map_*(S^m, E_{n+m})`. -/
  iteratedAdjointMap : ∀ n m : ℕ, level n ⟶ basedLoopN m (level (n + m))
  /-- Unitality at `m = 0`: evaluating `iteratedAdjointMap n 0 x` at `0 ∈ S^0` returns `x`. -/
  iteratedAdjointMap_unit : ∀ (n : ℕ) (x : (level n).carrier),
    ((iteratedAdjointMap n 0).toContinuousMap x).1 (OnePoint.some 0) = x
  /-- `(O(n) × O(m))`-equivariance of `iteratedAdjointMap n m`. -/
  iteratedAdjointMap_orth : ∀ (n m : ℕ)
    (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ)) (B : ↥(Matrix.orthogonalGroup (Fin m) ℝ))
    (x : (level n).carrier) (v : OnePoint (EuclideanSpace ℝ (Fin m))),
    ((iteratedAdjointMap n m).toContinuousMap ((orthAct n A).asIso.hom.toContinuousMap x)).1
        (OnePoint.map (orthGroupToLinearIsometryEquiv B) v) =
      (orthAct (n + m) (orthBlockDiag A B)).asIso.hom.toContinuousMap
        (((iteratedAdjointMap n m).toContinuousMap x).1 v)
  /-- Associativity of iterated adjoint structure maps with `smashOnePoint`. -/
  iteratedAdjointMap_assoc : ∀ (n m₁ m₂ : ℕ) (x : (level n).carrier)
    (v₁ : OnePoint (EuclideanSpace ℝ (Fin m₁))) (v₂ : OnePoint (EuclideanSpace ℝ (Fin m₂))),
    cast (congrArg (fun k ↦ (level k).carrier) (Nat.add_assoc n m₁ m₂))
      (((iteratedAdjointMap (n + m₁) m₂).toContinuousMap
        (((iteratedAdjointMap n m₁).toContinuousMap x).1 v₁)).1 v₂) =
      ((iteratedAdjointMap n (m₁ + m₂)).toContinuousMap x).1 (smashOnePoint v₁ v₂)

namespace OrthogonalSpectrum

/-- Derived degree-`1` adjoint structure map `E_n ⟶ Ω(E_{n+1})`. -/
@[expose]
noncomputable def adjointStructureMap (E : OrthogonalSpectrum.{u}) (n : ℕ) :
    E.level n ⟶ PaperLib.BasedTopologicalSpace.loopFunctor.obj (E.level (n + 1)) :=
  E.iteratedAdjointMap n 1 ≫ (basedLoopOneIsoLoopSpace (E.level (n + 1))).hom

/-- Morphism of orthogonal spectra: levelwise pointed continuous maps intertwining both the
`O(n)`-actions and the iterated adjoint structure maps. -/
@[ext]
structure Hom (E F : OrthogonalSpectrum.{u}) where
  /-- Level-`n` pointed continuous map. -/
  app : ∀ n : ℕ, E.level n ⟶ F.level n
  /-- Equivariance under `O(n)`. -/
  comm_orth : ∀ (n : ℕ) (γ : ↥(Matrix.orthogonalGroup (Fin n) ℝ)),
    (E.orthAct n γ).asIso.hom ≫ app n = app n ≫ (F.orthAct n γ).asIso.hom
  /-- Compatibility with iterated adjoint structure maps. -/
  comm_iteratedAdjoint : ∀ n m : ℕ,
    E.iteratedAdjointMap n m ≫ basedLoopNMap m (app (n + m)) =
      app n ≫ F.iteratedAdjointMap n m

/-- Derived compatibility of `OrthogonalSpectrum.Hom` with the degree-`1` adjoint structure
maps. -/
theorem Hom.comm_adjoint {E F : OrthogonalSpectrum.{u}} (f : Hom E F) (n : ℕ) :
    E.adjointStructureMap n ≫ PaperLib.BasedTopologicalSpace.loopFunctor.map (f.app (n + 1)) =
      f.app n ≫ F.adjointStructureMap n := by
  dsimp only [adjointStructureMap]
  rw [Category.assoc, basedLoopOneIsoLoopSpace_naturality (f.app (n + 1)),
    ← Category.assoc, f.comm_iteratedAdjoint n 1, Category.assoc]

/-- Category structure on `OrthogonalSpectrum.{u}`. -/
instance instCategory : Category OrthogonalSpectrum.{u} where
  Hom := Hom
  id E :=
    { app := fun n ↦ 𝟙 (E.level n)
      comm_orth := fun _ _ ↦ by simp
      comm_iteratedAdjoint := fun n m ↦ by
        rw [basedLoopNMap_id, Category.comp_id, Category.id_comp] }
  comp f g :=
    { app := fun n ↦ f.app n ≫ g.app n
      comm_orth := fun n γ ↦ by
        rw [← Category.assoc, f.comm_orth n γ, Category.assoc, g.comm_orth n γ, Category.assoc]
      comm_iteratedAdjoint := fun n m ↦ by
        rw [basedLoopNMap_comp, ← Category.assoc, f.comm_iteratedAdjoint n m, Category.assoc,
          g.comm_iteratedAdjoint n m, Category.assoc] }
  id_comp f := Hom.ext <| funext fun n ↦ Category.id_comp (f.app n)
  comp_id f := Hom.ext <| funext fun n ↦ Category.comp_id (f.app n)
  assoc f g h := Hom.ext <| funext fun n ↦ Category.assoc (f.app n) (g.app n) (h.app n)

/-- Forgetful functor `OrthogonalSpectrum.{u} ⥤ TopSequentialSpectrum.{u}`. -/
@[expose]
noncomputable def toTopSequentialSpectrum : OrthogonalSpectrum.{u} ⥤ TopSequentialSpectrum.{u} where
  obj E := ⟨E.level, E.adjointStructureMap⟩
  map {E F} (f : Hom E F) := ⟨f.app, f.comm_adjoint⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An orthogonal spectrum `E` is an `Ω`-spectrum if its underlying sequential spectrum is an
`Ω`-spectrum. -/
class IsOmegaSpectrum (E : OrthogonalSpectrum.{u}) : Prop where
  /-- Every adjoint structure map is a weak homotopy equivalence. -/
  toSequential : (toTopSequentialSpectrum.obj E).IsOmegaSpectrum

/-- Characterization of `OrthogonalSpectrum.IsOmegaSpectrum`. -/
@[grind =]
theorem isOmegaSpectrum_iff (E : OrthogonalSpectrum.{u}) :
    E.IsOmegaSpectrum ↔ (toTopSequentialSpectrum.obj E).IsOmegaSpectrum :=
  ⟨fun h ↦ h.toSequential, fun h ↦ ⟨h⟩⟩

end OrthogonalSpectrum

private lemma isWeakHomotopyEquivalence_of_contractible {X : Type*} {Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (x₀ : X) (hx : (ContinuousMap.const X x₀).Homotopic (ContinuousMap.id X))
    (y₀ : Y) (hy : (ContinuousMap.const Y y₀).Homotopic (ContinuousMap.id Y)) :
    f.IsWeakHomotopyEquivalence := by
  let eX : ContinuousMap.HomotopyEquiv X PUnit.{1} :=
    { toFun := ContinuousMap.const X PUnit.unit, invFun := ContinuousMap.const PUnit.{1} x₀,
      left_inv := hx, right_inv := ContinuousMap.Homotopic.refl _ }
  let eY : ContinuousMap.HomotopyEquiv Y PUnit.{1} :=
    { toFun := ContinuousMap.const Y PUnit.unit, invFun := ContinuousMap.const PUnit.{1} y₀,
      left_inv := hy, right_inv := ContinuousMap.Homotopic.refl _ }
  have hcomp : eY.toFun.comp f = eX.toFun := ContinuousMap.ext fun _ ↦ rfl
  exact ContinuousMap.IsWeakHomotopyEquivalence.of_postcomp eY.isWeakHomotopyEquivalence
    (hcomp ▸ eX.isWeakHomotopyEquivalence)

/-- Non-degenerate contractible orthogonal `Ω`-spectrum `contractibleOrthogonalOmegaSpectrum.{u}`
whose `n`-th level is `ULift.{u} (ℝ × EuclideanSpace ℝ (Fin n))` with canonical `O(n)`-action on
`ℝ^n`. -/
@[expose]
noncomputable def contractibleOrthogonalOmegaSpectrum : OrthogonalSpectrum.{u} :=
  let lvl : ℕ → BasedTopologicalSpace.{u} := fun n ↦
    { carrier := ULift.{u} (ℝ × EuclideanSpace ℝ (Fin n))
      basepoint := ULift.up (0, 0) }
  let adj : ∀ n m : ℕ, lvl n ⟶ basedLoopN m (lvl (n + m)) := fun n m ↦
    match m with
    | 0 =>
        let X := ULift.{u} (ℝ × EuclideanSpace ℝ (Fin n))
        let f : X × OnePoint (EuclideanSpace ℝ (Fin 0)) → X := fun p ↦
          match p.2 with
          | ∞ => ULift.up (0, 0)
          | OnePoint.some _ => p.1
        have hfCont : Continuous f := by
          have hU : IsOpen ((Set.univ : Set X) ×ˢ
              ({∞} : Set (OnePoint (EuclideanSpace ℝ (Fin 0))))) := by
            refine (isOpen_univ (X := X)).prod ?_
            rw [show ({∞} : Set (OnePoint (EuclideanSpace ℝ (Fin 0)))) =
                (OnePoint.some '' Set.univ)ᶜ by ext z; rcases z with _ | _ <;> simp]
            exact OnePoint.isOpen_compl_image_coe.mpr
              ⟨isClosed_univ, Set.Subsingleton.isCompact fun a _ b _ ↦ Subsingleton.elim a b⟩
          have hV : IsOpen ((Set.univ : Set X) ×ˢ
              Set.range (OnePoint.some : EuclideanSpace ℝ (Fin 0) → _)) :=
            (isOpen_univ (X := X)).prod OnePoint.isOpen_range_coe
          refine continuous_iff_continuousAt.mpr fun ⟨a₀, z₀⟩ ↦ ?_
          induction z₀ using OnePoint.rec with
          | infty =>
            have hmem : (Set.univ : Set X) ×ˢ
                ({∞} : Set (OnePoint (EuclideanSpace ℝ (Fin 0)))) ∈ 𝓝 (a₀, ∞) :=
              hU.mem_nhds ⟨Set.mem_univ a₀, Set.mem_singleton ∞⟩
            refine (continuousAt_const (y := (ULift.up (0, 0) : X))).congr_of_eventuallyEq
              (Filter.mem_of_superset hmem fun ⟨_, z⟩ hz ↦ ?_)
            rw [show z = ∞ from Set.mem_singleton_iff.mp hz.2]; rfl
          | coe v₀ =>
            have hmem : (Set.univ : Set X) ×ˢ
                Set.range (OnePoint.some : EuclideanSpace ℝ (Fin 0) → _) ∈
                  𝓝 (a₀, OnePoint.some v₀) :=
              hV.mem_nhds ⟨Set.mem_univ a₀, ⟨v₀, rfl⟩⟩
            refine continuousAt_fst.congr_of_eventuallyEq
              (Filter.mem_of_superset hmem fun ⟨_, z⟩ hz ↦ ?_)
            rcases hz.2 with ⟨_, rfl⟩; rfl
        let zeroC : C(X × OnePoint (EuclideanSpace ℝ (Fin 0)), X) := ⟨f, hfCont⟩
        { toContinuousMap :=
            ⟨fun x ↦ ⟨zeroC.curry x, rfl⟩,
              Continuous.subtype_mk zeroC.curry.continuous fun _ ↦ rfl⟩
          map_basepoint := Subtype.ext <| ContinuousMap.ext fun v ↦ by
            rcases v with _ | _ <;> rfl }
    | _ + 1 =>
        { toContinuousMap :=
            ⟨fun _ ↦ ⟨ContinuousMap.const _ (lvl (n + (_ + 1))).basepoint, rfl⟩,
              continuous_const⟩
          map_basepoint := rfl }
  { level := lvl
    orthAct n :=
      { toFun := fun A ↦
          let L := lvl n
          let homB : L ⟶ L :=
            { toContinuousMap :=
                ⟨fun x ↦ ULift.up (x.down.1, orthGroupToLinearIsometryEquiv A x.down.2),
                  continuous_uliftUp.comp ((continuous_fst.prodMk
                    ((orthGroupToLinearIsometryEquiv A).continuous.comp continuous_snd)).comp
                      continuous_uliftDown)⟩
              map_basepoint := congrArg ULift.up (Prod.ext rfl (map_zero _)) }
          let invB : L ⟶ L :=
            { toContinuousMap :=
                ⟨fun x ↦ ULift.up (x.down.1, orthGroupToLinearIsometryEquiv A⁻¹ x.down.2),
                  continuous_uliftUp.comp ((continuous_fst.prodMk
                    ((orthGroupToLinearIsometryEquiv A⁻¹).continuous.comp continuous_snd)).comp
                      continuous_uliftDown)⟩
              map_basepoint := congrArg ULift.up (Prod.ext rfl (map_zero _)) }
          Aut.of
            { hom := homB
              inv := invB
              hom_inv_id := BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun x ↦ by
                have hL : (homB ≫ invB).toContinuousMap x =
                    invB.toContinuousMap (homB.toContinuousMap x) :=
                  BasedTopologicalSpace.Hom.comp_apply _ _ x
                have hR : (𝟙 L : L ⟶ L).toContinuousMap x = x :=
                  BasedTopologicalSpace.Hom.id_apply x
                rw [hL, hR]; rcases x with ⟨⟨r, v⟩⟩
                refine congrArg ULift.up (Prod.ext rfl ?_)
                change (orthGroupToLinearIsometryEquiv A⁻¹ *
                  orthGroupToLinearIsometryEquiv A) v = v
                rw [← map_mul, inv_mul_cancel, map_one]; rfl
              inv_hom_id := BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun x ↦ by
                have hL : (invB ≫ homB).toContinuousMap x =
                    homB.toContinuousMap (invB.toContinuousMap x) :=
                  BasedTopologicalSpace.Hom.comp_apply _ _ x
                have hR : (𝟙 L : L ⟶ L).toContinuousMap x = x :=
                  BasedTopologicalSpace.Hom.id_apply x
                rw [hL, hR]; rcases x with ⟨⟨r, v⟩⟩
                refine congrArg ULift.up (Prod.ext rfl ?_)
                change (orthGroupToLinearIsometryEquiv A *
                  orthGroupToLinearIsometryEquiv A⁻¹) v = v
                rw [← map_mul, mul_inv_cancel, map_one]; rfl }
        map_one' := by
          apply Aut.ext; apply Iso.ext; apply BasedTopologicalSpace.Hom.ext
          apply ContinuousMap.ext; intro ⟨⟨r, v⟩⟩
          have hR : ∀ {X : BasedTopologicalSpace.{u}} (y : X.carrier),
              ((1 : Aut X).asIso.hom).toContinuousMap y = y := fun y ↦ by
            rw [Aut.one_asIso, Iso.refl_hom]; exact BasedTopologicalSpace.Hom.id_apply y
          rw [hR]; refine congrArg ULift.up (Prod.ext rfl ?_)
          change orthGroupToLinearIsometryEquiv 1 v = v; rw [map_one]; rfl
        map_mul' A B := by
          apply Aut.ext; apply Iso.ext; apply BasedTopologicalSpace.Hom.ext
          apply ContinuousMap.ext; intro ⟨⟨r, v⟩⟩
          have hcomp : ∀ {X : BasedTopologicalSpace.{u}} (f g : Aut X) (y : X.carrier),
              ((f * g).asIso.hom).toContinuousMap y =
                f.asIso.hom.toContinuousMap (g.asIso.hom.toContinuousMap y) := fun f g y ↦ by
            rw [Aut.mul_asIso, Iso.trans_hom]; exact BasedTopologicalSpace.Hom.comp_apply _ _ y
          rw [hcomp]; refine congrArg ULift.up (Prod.ext rfl ?_)
          change orthGroupToLinearIsometryEquiv (A * B) v =
            (orthGroupToLinearIsometryEquiv A * orthGroupToLinearIsometryEquiv B) v
          rw [map_mul] }
    continuous_orthAct n :=
      continuous_uliftUp.comp
        ((continuous_fst.comp (continuous_uliftDown.comp continuous_snd)).prodMk
          ((continuous_orthEuclideanSmul n).comp
            (continuous_fst.prodMk
              (continuous_snd.comp (continuous_uliftDown.comp continuous_snd)))))
    iteratedAdjointMap := adj
    iteratedAdjointMap_unit _ _ := rfl
    iteratedAdjointMap_orth n m A B x v := by
      rcases m with _ | m'
      · rcases v with _ | u
        · exact congrArg ULift.up (Prod.ext rfl (map_zero _).symm)
        · refine congrArg ULift.up (Prod.ext rfl ?_)
          change orthGroupToLinearIsometryEquiv A x.down.2 =
            orthGroupToLinearIsometryEquiv (orthBlockDiag A B) x.down.2
          have hL := appendEuclidean_zero_right (orthGroupToLinearIsometryEquiv A x.down.2)
            (orthGroupToLinearIsometryEquiv B 0)
          have hR := appendEuclidean_orthBlockDiag A B x.down.2 (0 : EuclideanSpace ℝ (Fin 0))
          have hA : appendEuclidean x.down.2 (0 : EuclideanSpace ℝ (Fin 0)) = x.down.2 :=
            appendEuclidean_zero_right x.down.2 0
          rw [← hL, hR, hA]
      · exact congrArg ULift.up (Prod.ext rfl (map_zero _).symm)
    iteratedAdjointMap_assoc n m₁ m₂ x v₁ v₂ := by
      have hcast : ∀ {a b : ℕ} (h : a = b),
          cast (congrArg (fun k ↦ ULift.{u} (ℝ × EuclideanSpace ℝ (Fin k))) h)
            (ULift.up ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin a)))) =
          ULift.up ((0 : ℝ), (0 : EuclideanSpace ℝ (Fin b))) := fun h ↦ by subst h; rfl
      rcases m₁ with _ | m₁' <;> rcases m₂ with _ | m₂'
      · rw [cast_eq]; rcases v₁ with _ | u₁ <;> rcases v₂ with _ | u₂ <;> rfl
      · exact hcast (Nat.add_assoc n 0 (m₂' + 1))
      · rcases v₂ with _ | _ <;> exact hcast (Nat.add_assoc n (m₁' + 1) 0)
      · exact hcast (Nat.add_assoc n (m₁' + 1) (m₂' + 1)) }

/-- Evaluation of the `O(n)`-action on `contractibleOrthogonalOmegaSpectrum`. -/
@[simp]
theorem contractibleOrthogonalOmegaSpectrum_orthAct_apply (n : ℕ)
    (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ))
    (x : (contractibleOrthogonalOmegaSpectrum.{u}.level n).carrier) :
    DFunLike.coe (F := BasedTopologicalSpace.Hom _ _)
        (contractibleOrthogonalOmegaSpectrum.{u}.orthAct n A).asIso.hom x =
      ULift.up (x.down.1, orthGroupToLinearIsometryEquiv A x.down.2) := rfl

/-- Every level of `contractibleOrthogonalOmegaSpectrum` is `Nontrivial`. -/
theorem nontrivial_level_contractibleOrthogonalOmegaSpectrum (n : ℕ) :
    Nontrivial (contractibleOrthogonalOmegaSpectrum.{u}.level n).carrier :=
  ⟨⟨ULift.up (0, 0), ULift.up (1, 0), fun h ↦ zero_ne_one (congrArg (fun q ↦ q.down.1) h)⟩⟩

/-- `contractibleOrthogonalOmegaSpectrum` is an orthogonal `Ω`-spectrum. -/
instance isOmegaSpectrum_contractibleOrthogonalOmegaSpectrum :
    (contractibleOrthogonalOmegaSpectrum.{u}).IsOmegaSpectrum := by
  refine (OrthogonalSpectrum.isOmegaSpectrum_iff _).mpr ⟨fun n ↦ ?_⟩
  let E := contractibleOrthogonalOmegaSpectrum.{u}
  let x₀ : (E.level n).carrier := ULift.up (0, 0)
  let x₁ : (E.level (n + 1)).carrier := ULift.up (0, 0)
  have hx : (ContinuousMap.const (E.level n).carrier x₀).Homotopic
      (ContinuousMap.id (E.level n).carrier) :=
    ⟨{ toFun := fun p ↦ ULift.up ((p.1 : ℝ) • p.2.down)
       continuous_toFun := continuous_uliftUp.comp
         ((continuous_subtype_val.comp continuous_fst).smul
           (continuous_uliftDown.comp continuous_snd))
       map_zero_left := fun x ↦ congrArg ULift.up (zero_smul ℝ x.down)
       map_one_left := fun x ↦ congrArg ULift.up (one_smul ℝ x.down) }⟩
  have hy : (ContinuousMap.const (E.level (n + 1)).loopSpace.carrier (Path.refl x₁)).Homotopic
      (ContinuousMap.id (E.level (n + 1)).loopSpace.carrier) := by
    let Hfun : unitInterval × (E.level (n + 1)).loopSpace.carrier →
        (E.level (n + 1)).loopSpace.carrier := fun p ↦
      { toContinuousMap :=
          ⟨fun s ↦ ULift.up ((p.1 : ℝ) • (p.2 s).down),
            continuous_uliftUp.comp
              ((continuous_const (y := (p.1 : ℝ))).smul
                (continuous_uliftDown.comp p.2.continuous))⟩
        source' := (congrArg (fun y : (E.level (n + 1)).carrier ↦
          ULift.up ((p.1 : ℝ) • y.down)) p.2.source).trans
            (congrArg ULift.up (smul_zero (p.1 : ℝ)))
        target' := (congrArg (fun y : (E.level (n + 1)).carrier ↦
          ULift.up ((p.1 : ℝ) • y.down)) p.2.target).trans
            (congrArg ULift.up (smul_zero (p.1 : ℝ))) }
    exact ⟨{ toFun := Hfun
             continuous_toFun := continuous_induced_rng.2
               (ContinuousMap.continuous_of_continuous_uncurry _ (continuous_uliftUp.comp
                 ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).smul
                   (continuous_uliftDown.comp
                     ((continuous_eval (F := Path x₁ x₁)).comp
                       ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))))
             map_zero_left := fun γ ↦ Path.ext <| funext fun s ↦
               congrArg ULift.up (zero_smul ℝ (γ s).down)
             map_one_left := fun γ ↦ Path.ext <| funext fun s ↦
               congrArg ULift.up (one_smul ℝ (γ s).down) }⟩
  exact isWeakHomotopyEquivalence_of_contractible
    ((OrthogonalSpectrum.toTopSequentialSpectrum.obj E).adjointStructureMap n).toContinuousMap
    x₀ hx (Path.refl x₁) hy

/-- Non-triviality of the `O(1)`-action on `contractibleOrthogonalOmegaSpectrum` at `-1 ∈ O(1)`. -/
theorem contractibleOrthogonalOmegaSpectrum_orthAct_ne_one :
    contractibleOrthogonalOmegaSpectrum.{u}.orthAct 1
        (-1 : ↥(Matrix.orthogonalGroup (Fin 1) ℝ)) ≠ 1 := by
  intro h
  let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hv := congrArg
    (fun φ : Aut (contractibleOrthogonalOmegaSpectrum.{u}.level 1) ↦
      ((φ.asIso.hom.toContinuousMap (ULift.up ((0 : ℝ), v))).down.2).ofLp 0) h
  have hlhs : (((contractibleOrthogonalOmegaSpectrum.{u}.orthAct 1
      (-1 : ↥(Matrix.orthogonalGroup (Fin 1) ℝ))).asIso.hom.toContinuousMap
      (ULift.up ((0 : ℝ), v))).down.2).ofLp 0 = (-1 : ℝ) := by
    change ((-1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec v.ofLp) 0 = -1
    simp [Matrix.mulVec, dotProduct, v]
  have hrhs : (((1 : Aut
      (contractibleOrthogonalOmegaSpectrum.{u}.level 1)).asIso.hom.toContinuousMap
      (ULift.up ((0 : ℝ), v))).down.2).ofLp 0 = (1 : ℝ) := by
    have hId : (𝟙 (contractibleOrthogonalOmegaSpectrum.{u}.level 1) :
        contractibleOrthogonalOmegaSpectrum.{u}.level 1 ⟶
          contractibleOrthogonalOmegaSpectrum.{u}.level 1).toContinuousMap =
        ContinuousMap.id _ :=
      BasedTopologicalSpace.Hom.toContinuousMap_id _
    rw [Aut.one_asIso, Iso.refl_hom, hId]
    rfl
  rw [hlhs, hrhs] at hv
  norm_num at hv

/-- Non-degenerate **orthogonal sphere spectrum** `sphereOrthogonalSpectrum.{u}` whose `n`-th
level is `ULift.{u} (OnePoint (EuclideanSpace ℝ (Fin n)))` with canonical `O(n)`-action and iterated
adjoint structure maps induced by `smashOnePoint`. -/
@[expose]
noncomputable def sphereOrthogonalSpectrum : OrthogonalSpectrum.{u} :=
  let lvl : ℕ → BasedTopologicalSpace.{u} := fun n ↦
    { carrier := ULift.{u} (OnePoint (EuclideanSpace ℝ (Fin n)))
      basepoint := ULift.up ∞ }
  let adj : ∀ n m : ℕ, lvl n ⟶ basedLoopN m (lvl (n + m)) := fun n m ↦
    let f : C((lvl n).carrier × OnePoint (EuclideanSpace ℝ (Fin m)), (lvl (n + m)).carrier) :=
      ⟨fun p ↦ ULift.up (smashOnePoint p.1.down p.2),
        continuous_uliftUp.comp ((continuous_smashOnePoint n m).comp
          ((continuous_uliftDown.comp continuous_fst).prodMk continuous_snd))⟩
    { toContinuousMap :=
        ⟨fun x ↦ ⟨f.curry x, by
            change ULift.up (smashOnePoint x.down ∞) = ULift.up ∞
            rw [smashOnePoint_infty_right]⟩,
          Continuous.subtype_mk f.curry.continuous fun x ↦ by
            change ULift.up (smashOnePoint x.down ∞) = ULift.up ∞
            rw [smashOnePoint_infty_right]⟩
      map_basepoint := Subtype.ext <| ContinuousMap.ext fun v ↦ by
        change ULift.up (smashOnePoint ∞ v) = ULift.up ∞
        rw [smashOnePoint_infty_left] }
  { level := lvl
    orthAct n :=
      { toFun := fun A ↦
          let L := lvl n
          let homB : L ⟶ L :=
            { toContinuousMap :=
                ⟨fun x ↦ ULift.up (OnePoint.map (orthGroupToLinearIsometryEquiv A) x.down),
                  continuous_uliftUp.comp ((continuous_orthOnePointSmul n).comp
                    (continuous_const.prodMk continuous_uliftDown))⟩
              map_basepoint := congrArg ULift.up (OnePoint.map_infty _) }
          let invB : L ⟶ L :=
            { toContinuousMap :=
                ⟨fun x ↦ ULift.up (OnePoint.map (orthGroupToLinearIsometryEquiv A⁻¹) x.down),
                  continuous_uliftUp.comp ((continuous_orthOnePointSmul n).comp
                    (continuous_const.prodMk continuous_uliftDown))⟩
              map_basepoint := congrArg ULift.up (OnePoint.map_infty _) }
          Aut.of
            { hom := homB
              inv := invB
              hom_inv_id := BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun x ↦ by
                have hL : (homB ≫ invB).toContinuousMap x =
                    invB.toContinuousMap (homB.toContinuousMap x) :=
                  BasedTopologicalSpace.Hom.comp_apply _ _ x
                have hR : (𝟙 L : L ⟶ L).toContinuousMap x = x :=
                  BasedTopologicalSpace.Hom.id_apply x
                rw [hL, hR]; rcases x with ⟨z⟩
                refine congrArg ULift.up ?_
                change OnePoint.map (orthGroupToLinearIsometryEquiv A⁻¹)
                    (OnePoint.map (orthGroupToLinearIsometryEquiv A) z) = z
                rw [← Function.comp_apply (f := OnePoint.map (orthGroupToLinearIsometryEquiv A⁻¹)),
                  ← OnePoint.map_comp]
                have hcomp : ((orthGroupToLinearIsometryEquiv A⁻¹ :
                      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∘
                    (orthGroupToLinearIsometryEquiv A)) = id := by
                  funext w
                  change (orthGroupToLinearIsometryEquiv A⁻¹ *
                    orthGroupToLinearIsometryEquiv A) w = w
                  rw [← map_mul, inv_mul_cancel, map_one]; rfl
                rw [hcomp, OnePoint.map_id]; rfl
              inv_hom_id := BasedTopologicalSpace.Hom.ext <| ContinuousMap.ext fun x ↦ by
                have hL : (invB ≫ homB).toContinuousMap x =
                    homB.toContinuousMap (invB.toContinuousMap x) :=
                  BasedTopologicalSpace.Hom.comp_apply _ _ x
                have hR : (𝟙 L : L ⟶ L).toContinuousMap x = x :=
                  BasedTopologicalSpace.Hom.id_apply x
                rw [hL, hR]; rcases x with ⟨z⟩
                refine congrArg ULift.up ?_
                change OnePoint.map (orthGroupToLinearIsometryEquiv A)
                    (OnePoint.map (orthGroupToLinearIsometryEquiv A⁻¹) z) = z
                rw [← Function.comp_apply (f := OnePoint.map (orthGroupToLinearIsometryEquiv A)),
                  ← OnePoint.map_comp]
                have hcomp : ((orthGroupToLinearIsometryEquiv A :
                      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∘
                    (orthGroupToLinearIsometryEquiv A⁻¹)) = id := by
                  funext w
                  change (orthGroupToLinearIsometryEquiv A *
                    orthGroupToLinearIsometryEquiv A⁻¹) w = w
                  rw [← map_mul, mul_inv_cancel, map_one]; rfl
                rw [hcomp, OnePoint.map_id]; rfl }
        map_one' := by
          apply Aut.ext; apply Iso.ext; apply BasedTopologicalSpace.Hom.ext
          apply ContinuousMap.ext; intro ⟨z⟩
          have hR : ∀ {X : BasedTopologicalSpace.{u}} (y : X.carrier),
              ((1 : Aut X).asIso.hom).toContinuousMap y = y := fun y ↦ by
            rw [Aut.one_asIso, Iso.refl_hom]; exact BasedTopologicalSpace.Hom.id_apply y
          rw [hR]; refine congrArg ULift.up ?_
          change OnePoint.map (orthGroupToLinearIsometryEquiv 1) z = z
          have hid : (orthGroupToLinearIsometryEquiv
              (1 : ↥(Matrix.orthogonalGroup (Fin n) ℝ)) :
                EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = id := by
            funext w; rw [map_one]; rfl
          rw [hid, OnePoint.map_id]; rfl
        map_mul' A B := by
          apply Aut.ext; apply Iso.ext; apply BasedTopologicalSpace.Hom.ext
          apply ContinuousMap.ext; intro ⟨z⟩
          have hcomp : ∀ {X : BasedTopologicalSpace.{u}} (f g : Aut X) (y : X.carrier),
              ((f * g).asIso.hom).toContinuousMap y =
                f.asIso.hom.toContinuousMap (g.asIso.hom.toContinuousMap y) := fun f g y ↦ by
            rw [Aut.mul_asIso, Iso.trans_hom]; exact BasedTopologicalSpace.Hom.comp_apply _ _ y
          rw [hcomp]; refine congrArg ULift.up ?_
          change OnePoint.map (orthGroupToLinearIsometryEquiv (A * B)) z =
            OnePoint.map (orthGroupToLinearIsometryEquiv A)
              (OnePoint.map (orthGroupToLinearIsometryEquiv B) z)
          rw [← Function.comp_apply (f := OnePoint.map (orthGroupToLinearIsometryEquiv A)),
            ← OnePoint.map_comp]
          have hmul : (orthGroupToLinearIsometryEquiv (A * B) :
                EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
              (orthGroupToLinearIsometryEquiv A) ∘ (orthGroupToLinearIsometryEquiv B) := by
            funext w; rw [map_mul]; rfl
          rw [hmul] }
    continuous_orthAct n :=
      continuous_uliftUp.comp ((continuous_orthOnePointSmul n).comp
        (continuous_fst.prodMk (continuous_uliftDown.comp continuous_snd)))
    iteratedAdjointMap := adj
    iteratedAdjointMap_unit n x := by
      rcases x with ⟨z⟩
      induction z using OnePoint.rec with
      | infty => exact congrArg ULift.up (smashOnePoint_infty_left _)
      | coe u =>
          exact congrArg (fun q ↦ ULift.up (OnePoint.some q)) (appendEuclidean_zero_right u 0)
    iteratedAdjointMap_orth n m A B x v :=
      congrArg ULift.up (smashOnePoint_orthBlockDiag A B x.down v).symm
    iteratedAdjointMap_assoc n m₁ m₂ x v₁ v₂ :=
      cast_ulift_onePoint_assoc x.down v₁ v₂ }

/-- Evaluation of the `O(n)`-action on `sphereOrthogonalSpectrum`. -/
@[simp]
theorem sphereOrthogonalSpectrum_orthAct_apply (n : ℕ)
    (A : ↥(Matrix.orthogonalGroup (Fin n) ℝ))
    (x : (sphereOrthogonalSpectrum.{u}.level n).carrier) :
    DFunLike.coe (F := BasedTopologicalSpace.Hom _ _)
        (sphereOrthogonalSpectrum.{u}.orthAct n A).asIso.hom x =
      ULift.up (OnePoint.map (orthGroupToLinearIsometryEquiv A) x.down) := rfl

/-- Every level of `sphereOrthogonalSpectrum` is `Nontrivial`. -/
theorem nontrivial_level_sphereOrthogonalSpectrum (n : ℕ) :
    Nontrivial (sphereOrthogonalSpectrum.{u}.level n).carrier :=
  ⟨⟨ULift.up ∞, ULift.up (OnePoint.some (0 : EuclideanSpace ℝ (Fin n))),
    fun h ↦ absurd (congrArg ULift.down h) (OnePoint.infty_ne_coe _)⟩⟩

/-- Non-triviality of the `O(1)`-action on `sphereOrthogonalSpectrum` at `-1 ∈ O(1)`. -/
theorem sphereOrthogonalSpectrum_orthAct_ne_one :
    sphereOrthogonalSpectrum.{u}.orthAct 1
        (-1 : ↥(Matrix.orthogonalGroup (Fin 1) ℝ)) ≠ 1 := by
  intro h
  let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hv := congrArg
    (fun φ : Aut (sphereOrthogonalSpectrum.{u}.level 1) ↦
      (φ.asIso.hom.toContinuousMap (ULift.up (OnePoint.some v))).down) h
  have hlhs : ((sphereOrthogonalSpectrum.{u}.orthAct 1
      (-1 : ↥(Matrix.orthogonalGroup (Fin 1) ℝ))).asIso.hom.toContinuousMap
      (ULift.up (OnePoint.some v))).down =
      OnePoint.map (orthGroupToLinearIsometryEquiv (-1 : ↥(Matrix.orthogonalGroup (Fin 1) ℝ)))
        (OnePoint.some v) := rfl
  have hrhs : ((1 : Aut (sphereOrthogonalSpectrum.{u}.level 1)).asIso.hom.toContinuousMap
      (ULift.up (OnePoint.some v))).down = OnePoint.some v := by
    have hId : (𝟙 (sphereOrthogonalSpectrum.{u}.level 1) :
        sphereOrthogonalSpectrum.{u}.level 1 ⟶
          sphereOrthogonalSpectrum.{u}.level 1).toContinuousMap =
        ContinuousMap.id _ :=
      BasedTopologicalSpace.Hom.toContinuousMap_id _
    rw [Aut.one_asIso, Iso.refl_hom, hId]
    rfl
  rw [hlhs, hrhs] at hv
  change OnePoint.map (orthGroupToLinearIsometryEquiv (-1 : ↥(Matrix.orthogonalGroup (Fin 1) ℝ)))
      (OnePoint.some v) = OnePoint.some v at hv
  have hvec : orthGroupToLinearIsometryEquiv (-1 : ↥(Matrix.orthogonalGroup (Fin 1) ℝ)) v = v :=
    OnePoint.coe_eq_coe.mp hv
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) hvec
  change ((-1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec v.ofLp) 0 = v.ofLp 0 at h0
  simp [Matrix.mulVec, dotProduct, v] at h0
  norm_num at h0

/-! ### 5. Stable Homotopy Category `SH`, Generalized Cohomology, and Brown Representability -/

/-- Stable homotopy category `SH` of symmetric spectra obtained by localizing at
`SymmetricSpectrum.stableHomotopyEquivalences`. -/
abbrev StableHomotopyCat : Type 1 :=
  SymmetricSpectrum.stableHomotopyEquivalences.Localization

/-- Canonical localization functor `SymmetricSpectrum ⥤ StableHomotopyCat`. -/
noncomputable abbrev toStableHomotopyCat : SymmetricSpectrum ⥤ StableHomotopyCat :=
  SymmetricSpectrum.stableHomotopyEquivalences.Q

/-- Raw `0`-th generalized cohomology functor `SymmetricSpectrum ⥤ Typeᵒᵖ` sending `X` to
`op (π₀ Map(QX, E)^un)`. -/
@[expose]
noncomputable def rawSpectrumCohomologyZeroOp (E : SymmetricSpectrum) :
    SymmetricSpectrum ⥤ Typeᵒᵖ where
  obj X := op (((SymmetricSpectrum.mappingSpace
    (SymmetricSpectrum.cofibrantReplacement.obj X)).obj E).right.π₀)
  map f := (TypeCat.ofHom (SSet.mapπ₀
    (SymmetricSpectrum.mappingSpacePre
      (SymmetricSpectrum.cofibrantReplacement.map f) E).right)).op
  map_id X := by
    apply Quiver.Hom.unop_inj
    ext c
    simp [SymmetricSpectrum.cofibrantReplacement.map_id, SymmetricSpectrum.mappingSpacePre_id]
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    ext c
    simp [SymmetricSpectrum.cofibrantReplacement.map_comp,
      SymmetricSpectrum.mappingSpacePre_comp, SSet.mapπ₀_comp_apply]

/-- When `E` is a symmetric `Ω`-spectrum, `rawSpectrumCohomologyZeroOp E` inverts every stable
homotopy equivalence in `SymmetricSpectrum`. -/
theorem isInvertedBy_rawSpectrumCohomologyZeroOp (E : SymmetricSpectrum) [E.IsOmegaSpectrum] :
    SymmetricSpectrum.stableHomotopyEquivalences.IsInvertedBy
      (rawSpectrumCohomologyZeroOp E) := by
  intro X Y f hf
  rw [SymmetricSpectrum.stableHomotopyEquivalences_iff] at hf
  have hbij : Function.Bijective
      ((rawSpectrumCohomologyZeroOp E).map f).unop :=
    hf.bijective_mapπ₀_cofibrantReplacement E
  have hiso : IsIso ((rawSpectrumCohomologyZeroOp E).map f).unop :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  exact inferInstanceAs (IsIso ((rawSpectrumCohomologyZeroOp E).map f).unop.op)

/-- Localized cohomology functor `StableHomotopyCat ⥤ Typeᵒᵖ` for an `Ω`-spectrum `E`. -/
@[expose]
noncomputable def shCohomologyZeroOp (E : SymmetricSpectrum) [E.IsOmegaSpectrum] :
    StableHomotopyCat ⥤ Typeᵒᵖ :=
  Localization.Construction.lift (rawSpectrumCohomologyZeroOp E)
    (isInvertedBy_rawSpectrumCohomologyZeroOp E)

/-- Contravariant `0`-th generalized cohomology functor `StableHomotopyCatᵒᵖ ⥤ Type` on `SH`
represented homotopically by an `Ω`-spectrum `E`. -/
@[expose]
noncomputable def shCohomologyZeroFunctor (E : SymmetricSpectrum) [E.IsOmegaSpectrum] :
    StableHomotopyCatᵒᵖ ⥤ Type :=
  (shCohomologyZeroOp E).leftOp

/-- Factorization identity `Q ⋙ shCohomologyZeroOp E = rawSpectrumCohomologyZeroOp E`. -/
theorem shCohomologyZeroOp_fac (E : SymmetricSpectrum) [E.IsOmegaSpectrum] :
    toStableHomotopyCat ⋙ shCohomologyZeroOp E = rawSpectrumCohomologyZeroOp E :=
  Localization.Construction.fac (rawSpectrumCohomologyZeroOp E)
    (isInvertedBy_rawSpectrumCohomologyZeroOp E)

/-- Uniqueness of the localized cohomology functor `shCohomologyZeroOp E` on `StableHomotopyCat`. -/
theorem shCohomologyZeroOp_uniq (E : SymmetricSpectrum) [E.IsOmegaSpectrum]
    (G : StableHomotopyCat ⥤ Typeᵒᵖ)
    (h : toStableHomotopyCat ⋙ G = rawSpectrumCohomologyZeroOp E) :
    G = shCohomologyZeroOp E :=
  Localization.Construction.uniq G (shCohomologyZeroOp E)
    (h.trans (shCohomologyZeroOp_fac E).symm)

/-- A contravariant cohomology functor `F : StableHomotopyCatᵒᵖ ⥤ Type v` is **Brown-representable**
if it is representable as a presheaf on `StableHomotopyCat`. -/
@[expose]
def IsBrownRepresentable (F : StableHomotopyCatᵒᵖ ⥤ Type v) : Prop :=
  F.IsRepresentable

/-- Unfolding lemma for `IsBrownRepresentable`. -/
theorem isBrownRepresentable_def (F : StableHomotopyCatᵒᵖ ⥤ Type v) :
    IsBrownRepresentable F ↔ F.IsRepresentable := Iff.rfl

/-- **Yoneda–Brown Universal Class Criterion**: a contravariant functor
`F : StableHomotopyCatᵒᵖ ⥤ Type v` is Brown-representable if and only if there exist a representing
object `E : StableHomotopyCat` and a universal class `u : F.obj (op E)` such that pulling back `u`
induces a bijection `(X ⟶ E) → F.obj (op X)` for every `X : StableHomotopyCat`. -/
theorem isBrownRepresentable_iff_universal_class (F : StableHomotopyCatᵒᵖ ⥤ Type v) :
    IsBrownRepresentable F ↔
      ∃ (E : StableHomotopyCat) (u : F.obj (op E)),
        ∀ X : StableHomotopyCat, Function.Bijective (fun f : X ⟶ E ↦ F.map f.op u) := by
  rw [isBrownRepresentable_def]
  constructor
  · rintro ⟨E, ⟨r⟩⟩
    refine ⟨E, r.homEquiv (𝟙 E), fun X ↦ ?_⟩
    have hEq : (fun f : X ⟶ E ↦ F.map f.op (r.homEquiv (𝟙 E))) = @r.homEquiv X :=
      funext fun f ↦ (r.homEquiv_eq f).symm
    rw [hEq]
    exact r.homEquiv.bijective
  · rintro ⟨E, u, hbij⟩
    refine ⟨⟨E, ⟨{
      homEquiv := fun {X} ↦ Equiv.ofBijective (fun f : X ⟶ E ↦ F.map f.op u) (hbij X)
      homEquiv_comp := fun {X X'} f g ↦ ?_ }⟩⟩⟩
    dsimp
    rw [CategoryTheory.Functor.map_comp]
    rfl

/-- Every Yoneda cohomology presheaf `yoneda.obj E` on `StableHomotopyCat` is
Brown-representable. -/
theorem isBrownRepresentable_yoneda (E : StableHomotopyCat) :
    IsBrownRepresentable (yoneda.obj E) := by
  rw [isBrownRepresentable_def]
  infer_instance

end PaperLib.AlgebraicTopology
