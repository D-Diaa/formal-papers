module

public import PaperLib.AlgebraicTopology.Cohomology.Suspension
public import PaperLib.AlgebraicTopology.Spectra.StableHomotopyGroup
public import PaperLib.KnotTheory.Khovanov.BaseChange
public import PaperLib.KnotTheory.Khovanov.BoxRealization
public import PaperLib.Meta.Megatheorem
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.BigOperators
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.KnotTheory.PDCode.Oriented.Reidemeister.Equivalence

import PaperLib.KnotTheory.Khovanov.LadybugHexagon
import PaperLib.KnotTheory.Khovanov.MirrorDuality
import PaperLib.KnotTheory.Khovanov.SpatialRefinement
import PaperLib.KnotTheory.PDCode.Alternating
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Homology.HomologySequence
import TauCeti.KnotTheory.Khovanov.Unlink
import TauCeti.KnotTheory.PDCode.Trefoil

/-!
# The Lipshitz–Sarkar Khovanov Stable Homotopy Type

This module constructs the Lipshitz–Sarkar–Lawson Khovanov stable homotopy type
`PaperLib.KhovanovHomotopy.khovanovSpectrum` on top of the Burnside `(2, 1)`-category and
homotopy-colimit box realization (`PaperLib.KnotTheory.Khovanov.BurnsideCube`,
`PaperLib.KnotTheory.Khovanov.BoxRealization`, and
`PaperLib.KnotTheory.Khovanov.SpatialRefinement`), recovers Khovanov cohomology from reduced
spectrum cohomology, establishes Reidemeister invariance and mirror Spanier–Whitehead duality,
and develops the canonical system of stable mod-`2` Steenrod operations on sequential spectra.

## Main definitions

* `PaperLib.KhovanovHomotopy.OrientedLinkDiagram`, `PaperLib.KhovanovHomotopy.EnhancedStateAt`,
  `PaperLib.KhovanovHomotopy.khovanovEdgeSpan`, `PaperLib.KhovanovHomotopy.ladybugMatching`,
  `PaperLib.KhovanovHomotopy.khovanovBurnsideFunctor`: planar oriented link diagrams, enhanced
  Kauffman states, `{0, 1}`-valued covering spans, the right ladybug matching, and the Khovanov
  Burnside cube functor.
* `PaperLib.KhovanovHomotopy.khovanovSpectrum`, `PaperLib.KhovanovHomotopy.reducedCohomology`,
  `PaperLib.KhovanovHomotopy.khovanovCohomology`: the Lipshitz–Sarkar Khovanov spectrum
  `𝒳_Kh^j(D)`, inverse-limit reduced singular cohomology of sequential spectra, and Khovanov
  cohomology with abelian group coefficients.
* `PaperLib.KhovanovHomotopy.unreducedSuspSpectrum`, `PaperLib.KhovanovHomotopy.evalSuspPlus`,
  `PaperLib.KhovanovHomotopy.modTwoCup`, `PaperLib.KhovanovHomotopy.singularBockstein`,
  `PaperLib.KhovanovHomotopy.IsSpaceSteenrodCompatible`,
  `PaperLib.KhovanovHomotopy.IsStableSpectrumSteenrodSystem`,
  `PaperLib.KhovanovHomotopy.spectrumSteenrodSq`: unreduced suspension spectra `Σ^∞_+ X`,
  evaluation to singular mod-`2` cohomology, cup products, Bockstein connecting maps, and stable
  Steenrod squares `Sq^k`.

## Main results

* `PaperLib.KhovanovHomotopy.edgeCoeff_eq_zero_or_one`,
  `PaperLib.KhovanovHomotopy.cellularCochains_iso_khovanovComplex`: unconditional `{0, 1}`-entry
  verification and canonical cochain isomorphism `C^*(F_Kh^j(D))[-n₋] ≅ C^{*, j}_Kh(D; ℤ)`.
* `PaperLib.KhovanovHomotopy.khovanovBurnsideFunctor_threeCubeCoherent`: `3`-cube hexagon
  coherence for every planar link diagram `D` (with unconditional crossing-free unknot case).
* `PaperLib.KhovanovHomotopy.reducedCohomology_khovanovSpectrum_iso`: recovery of `Kh^{i, j}(D; G)`
  from `H̃^i(𝒳_Kh^j(D); G)`.
* `PaperLib.KhovanovHomotopy.khovanovSpectrum_reidemeisterInvariant`: Reidemeister stable homotopy
  invariance, unknot cohomology evaluation, and separation of the right-handed trefoil from the
  unknot and its mirror.
* `PaperLib.KhovanovHomotopy.spectrumSteenrodSq_one_comp_one`,
  `PaperLib.KhovanovHomotopy.spectrumSteenrodSq_one_comp_two`,
  `PaperLib.KhovanovHomotopy.khovanovSpectrum_steenrod_and_mirror`: Adem consequences
  `Sq^1 ∘ Sq^1 = 0` and `Sq^1 ∘ Sq^2 = Sq^3`, mod-`2` mirror Spanier–Whitehead duality,
  Reidemeister invariance of `Sq^k`, and nontriviality of `Sq^2` on Khovanov spectra.

## References

* R. Lipshitz and S. Sarkar, *A Khovanov stable homotopy type*, J. Amer. Math. Soc. 27 (2014),
  983–1042.
* R. Lipshitz and S. Sarkar, *A Steenrod square on Khovanov homology*, J. Topol. 7 (2014),
  no. 3, 817–848 (doi:10.1112/jtopol/jtu005).
* T. Lawson, R. Lipshitz, and S. Sarkar, *Khovanov homotopy type, Burnside category and products*,
  Geom. Topol. 24 (2020), doi:10.2140/gt.2020.24.623.
* N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations*, Ann. of Math. Stud. 50, Princeton
  University Press, 1962.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Finset HomologicalComplex
open scoped unitInterval Topology

universe u

namespace PaperLib.KhovanovHomotopy

/-! ### 1. Planar Link Diagrams, Ladybug Matching, and `khovanovBurnsideFunctor` -/

/-- Planar diagram of an oriented link in `S²`, bundling crossing count `crossingCount`, an
`OrientedPDCode`, and combinatorial planarity `isPlanar`. -/
structure OrientedLinkDiagram : Type where
  /-- Number of crossings of the diagram. -/
  crossingCount : ℕ
  /-- Underlying oriented planar diagram code. -/
  code : TauCeti.OrientedPDCode crossingCount
  /-- Planarity witness of the underlying `PDCode`. -/
  isPlanar : code.toPDCode.IsPlanar
/-- Crossing-free empty oriented link diagram. -/
def OrientedLinkDiagram.empty : OrientedLinkDiagram where
  crossingCount := 0
  code := TauCeti.OrientedPDCode.empty
  isPlanar := TauCeti.PDCode.isPlanar_of_zero _
/-- Crossing-free unknot diagram with orientation `o : Bool`. -/
def OrientedLinkDiagram.unknot (o : Bool) : OrientedLinkDiagram where
  crossingCount := 0
  code := TauCeti.OrientedPDCode.unknot o
  isPlanar := TauCeti.PDCode.isPlanar_of_zero _
/-- Mirror image `m(D)` of a planar oriented link diagram `D`. -/
def OrientedLinkDiagram.mirror (D : OrientedLinkDiagram) : OrientedLinkDiagram where
  crossingCount := D.crossingCount
  code := D.code.mirror
  isPlanar := by
    rw [TauCeti.OrientedPDCode.mirror_toPDCode]
    exact (TauCeti.PDCode.isPlanar_mirror D.code.toPDCode).2 D.isPlanar
/-- Standard `3`-crossing planar diagram of the right-handed trefoil `3₁`. -/
def OrientedLinkDiagram.rightHandedTrefoil : OrientedLinkDiagram where
  crossingCount := 3
  code := TauCeti.rightHandedTrefoilPDCode
  isPlanar := TauCeti.isPlanar_rightHandedTrefoilPDCode
/-- Equivalence relation on planar oriented link diagrams generated by planar code isomorphisms and
oriented Reidemeister I, II, and III moves. -/
def OrientedLinkDiagram.ReidemeisterEquiv (D₁ D₂ : OrientedLinkDiagram) : Prop :=
  TauCeti.OrientedPDCode.ReidemeisterEquiv D₁.code D₂.code
/-- Unnormalized bracket quantum degree `j - n₊ + 2 n₋` corresponding to normalized degree `j`. -/
def bracketDeg (D : OrientedLinkDiagram) (j : ℤ) : ℤ :=
  j - D.code.positiveCrossingCount + 2 * D.code.negativeCrossingCount
/-- Finite type of enhanced Kauffman states at cube vertex `S` in quantum grading `j`. -/
abbrev EnhancedStateAt (D : OrientedLinkDiagram) (j : ℤ)
    (S : Finset (Fin D.crossingCount)) : Type :=
  { l : D.code.toPDCode.ResolvedCircle (TauCeti.PDCode.cubeState S) → Bool //
    TauCeti.Khovanov.labelingQuantumDegree _ l = bracketDeg D j - #S }
/-- Enhanced-state `ℤ`-basis of the vertex module `(resolutionCube ...).obj S`. -/
def enhancedStateBasis (D : OrientedLinkDiagram) (j : ℤ)
    (S : Finset (Fin D.crossingCount)) :
    Module.Basis (EnhancedStateAt D j S) ℤ
      ((D.code.toPDCode.resolutionCube D.isPlanar ℤ (bracketDeg D j)).obj S) :=
  (TauCeti.Khovanov.circlePieceBasis ℤ
    (D.code.toPDCode.ResolvedCircle (TauCeti.PDCode.cubeState S)) (bracketDeg D j - #S)).map
    (D.code.toPDCode.resolutionCubeVertexEquiv D.isPlanar ℤ (bracketDeg D j) S).symm
/-- Covering-edge matrix coefficient of `resolutionCube` in `enhancedStateBasis`. -/
def edgeCoeff (D : OrientedLinkDiagram) (j : ℤ) {S T : Finset (Fin D.crossingCount)} (h : S ⋖ T)
    (y : EnhancedStateAt D j T) (x : EnhancedStateAt D j S) : ℤ :=
  (enhancedStateBasis D j T).repr
    (((D.code.toPDCode.resolutionCube D.isPlanar ℤ (bracketDeg D j)).map (homOfLE h.le)).hom
      (enhancedStateBasis D j S x)) y
private lemma edgeCoeff_eq_resolutionEdgeMap_repr (D : OrientedLinkDiagram) (j : ℤ)
    {S : Finset (Fin D.crossingCount)} {a : Fin D.crossingCount} (ha : a ∉ S)
    (y : EnhancedStateAt D j (insert a S)) (x : EnhancedStateAt D j S) :
    let hst := TauCeti.PDCode.cubeState_eq_of_covBy (covBy_insert ha) ha (mem_insert_self a S)
    let hc := TauCeti.PDCode.cubeState_ne_of_notMem_of_mem ha (mem_insert_self a S)
    edgeCoeff D j (covBy_insert ha) y x = (TauCeti.Khovanov.circleBasis ℤ _).repr
      (D.code.toPDCode.resolutionEdgeMap hst hc
        (D.isPlanar.card_circlesAt_eq_two_or_card_circlesAt_eq_two hst hc) ℤ
        (TauCeti.Khovanov.circleBasis ℤ _ x.1)) y.1 := by
  classical
  have hval : edgeCoeff D j (covBy_insert ha) y x = (TauCeti.Khovanov.circleBasis ℤ _).repr
      ((D.code.toPDCode.resolutionCubeι D.isPlanar ℤ (bracketDeg D j) (insert a S)).hom
        (((D.code.toPDCode.resolutionCube D.isPlanar ℤ (bracketDeg D j)).map
          (homOfLE (subset_insert a S))).hom (enhancedStateBasis D j S x))) y.1 := by
    simp [edgeCoeff, enhancedStateBasis]
  have hcomm := ConcreteCategory.congr_hom
    (D.code.toPDCode.resolutionCube_map_homOfLE_insert_comp_resolutionCubeι
      D.isPlanar ℤ (bracketDeg D j) ha) (enhancedStateBasis D j S x)
  have hbx : (D.code.toPDCode.resolutionCubeι D.isPlanar ℤ (bracketDeg D j) S).hom
      (enhancedStateBasis D j S x) = TauCeti.Khovanov.circleBasis ℤ _ x.1 := by
    rw [← D.code.toPDCode.coe_resolutionCubeVertexEquiv]
    simp [enhancedStateBasis, TauCeti.Khovanov.coe_circlePieceBasis]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, hbx] using
    hval.trans (congrArg (fun v ↦ (TauCeti.Khovanov.circleBasis ℤ _).repr v y.1) hcomm)
/-- Every covering-edge matrix entry of the Khovanov cube on enhanced Kauffman states lies in
`{0, 1}`. -/
theorem edgeCoeff_eq_zero_or_one (D : OrientedLinkDiagram) (j : ℤ)
    {S T : Finset (Fin D.crossingCount)} (h : S ⋖ T)
    (y : EnhancedStateAt D j T) (x : EnhancedStateAt D j S) :
    edgeCoeff D j h y x = 0 ∨ edgeCoeff D j h y x = 1 := by
  obtain ⟨a, ha, rfl⟩ := h.exists_finset_insert
  rw [edgeCoeff_eq_resolutionEdgeMap_repr D j ha y x]
  exact (resolutionEdgeMap_repr_zero_or_one D.code.toPDCode D.isPlanar ha x.1 y.1).1
private lemma edgeCoeff_eq_one_iff (D : OrientedLinkDiagram) (j : ℤ)
    {S T : Finset (Fin D.crossingCount)} (h : S ⋖ T)
    (y : EnhancedStateAt D j T) (x : EnhancedStateAt D j S) :
    edgeCoeff D j h y x = 1 ↔ IsKhovanovEdgeStep D.code.toPDCode D.isPlanar h x.1 y.1 := by
  obtain ⟨a, ha, rfl⟩ := h.exists_finset_insert
  rw [edgeCoeff_eq_resolutionEdgeMap_repr D j ha y x]
  exact (resolutionEdgeMap_repr_zero_or_one D.code.toPDCode D.isPlanar ha x.1 y.1).2
/-- Covering-edge Burnside span `EnhancedStateAt D j T ⟶ EnhancedStateAt D j S` for `h : S ⋖ T`. -/
def khovanovEdgeSpan (D : OrientedLinkDiagram) (j : ℤ) {S T : Finset (Fin D.crossingCount)}
    (h : S ⋖ T) :
    BurnsideTwoCat.mk (EnhancedStateAt D j T) ⟶ BurnsideTwoCat.mk (EnhancedStateAt D j S) where
  apex := { p : EnhancedStateAt D j T × EnhancedStateAt D j S // edgeCoeff D j h p.1 p.2 = 1 }
  src p := p.1.1
  tgt p := p.1.2
/-- Under `(enhancedStateBasis D j S).repr.symm`, `(khovanovEdgeSpan D j h).cochainMap` intertwines
the covering-edge saddle morphism of `resolutionCube`. -/
theorem khovanovEdgeSpan_cochainMap_comm (D : OrientedLinkDiagram) (j : ℤ)
    {S T : Finset (Fin D.crossingCount)} (h : S ⋖ T) :
    ModuleCat.ofHom (khovanovEdgeSpan D j h).cochainMap ≫
        (enhancedStateBasis D j T).repr.symm.toModuleIso.hom =
      (enhancedStateBasis D j S).repr.symm.toModuleIso.hom ≫
        (D.code.toPDCode.resolutionCube D.isPlanar ℤ (bracketDeg D j)).map (homOfLE h.le) := by
  classical
  let _ : Fintype (EnhancedStateAt D j S) := Fintype.ofFinite _
  let _ : Fintype (EnhancedStateAt D j T) := Fintype.ofFinite _
  let _ : Fintype (khovanovEdgeSpan D j h).apex := Fintype.ofFinite _
  refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_)
  change (enhancedStateBasis D j T).repr.symm
      ((khovanovEdgeSpan D j h).cochainMap (Finsupp.single x 1)) =
    ((D.code.toPDCode.resolutionCube D.isPlanar ℤ (bracketDeg D j)).map (homOfLE h.le)).hom
      ((enhancedStateBasis D j S).repr.symm (Finsupp.single x 1))
  rw [Module.Basis.repr_symm_single_one]
  apply (enhancedStateBasis D j T).repr.injective
  rw [LinearEquiv.apply_symm_apply]
  ext y
  rw [BurnsideSpan.cochainMap_single_one, Finset.sum_apply']
  have hsub :
      (∑ p : (khovanovEdgeSpan D j h).apex,
        (if (khovanovEdgeSpan D j h).tgt p = x then
          Finsupp.single ((khovanovEdgeSpan D j h).src p) (1 : ℤ)
        else 0) y) =
      ∑ p : EnhancedStateAt D j T × EnhancedStateAt D j S,
        if edgeCoeff D j h p.1 p.2 = 1 then
          (if p.2 = x then Finsupp.single p.1 (1 : ℤ) else 0) y
        else 0 := by
    trans ∑ p ∈ Finset.univ.filter
        (fun p : EnhancedStateAt D j T × EnhancedStateAt D j S ↦ edgeCoeff D j h p.1 p.2 = 1),
        (if p.2 = x then Finsupp.single p.1 (1 : ℤ) else 0) y
    · exact Finset.sum_bij (fun (p : (khovanovEdgeSpan D j h).apex) _ ↦ p.1)
        (fun p _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2⟩)
        (fun _ _ _ _ hp ↦ Subtype.ext hp)
        (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.1 hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    · rw [Finset.sum_filter]
  rw [hsub, Fintype.sum_prod_type]
  have hrow (a : EnhancedStateAt D j T) :
      (∑ b : EnhancedStateAt D j S,
        if edgeCoeff D j h a b = 1 then
          (if b = x then Finsupp.single a (1 : ℤ) else 0) y
        else 0) =
      if a = y then (if edgeCoeff D j h y x = 1 then 1 else 0) else 0 := by
    have hb (b : EnhancedStateAt D j S) :
        (if edgeCoeff D j h a b = 1 then
          (if b = x then Finsupp.single a (1 : ℤ) else 0) y
        else 0) =
        if b = x then
          (if edgeCoeff D j h a x = 1 then (Finsupp.single a (1 : ℤ)) y else 0)
        else 0 := by
      by_cases hbx : b = x <;> simp [hbx]
    simp_rw [hb]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finsupp.single_apply]
    by_cases hay : a = y <;> simp [hay]
  simp_rw [hrow]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change (if edgeCoeff D j h y x = 1 then 1 else 0) = edgeCoeff D j h y x
  rcases edgeCoeff_eq_zero_or_one D j h y x with h0 | h1
  · simp [h0]
  · simp [h1]
/-- Fiber of the `2`-step composite span `khovanovEdgeSpan h' ≫ khovanovEdgeSpan h` over `(y, x)`.
-/
abbrev KhovanovFaceFiber (D : OrientedLinkDiagram) (j : ℤ)
    {S T U : Finset (Fin D.crossingCount)} (h : S ⋖ T) (h' : T ⋖ U)
    (y : EnhancedStateAt D j U) (x : EnhancedStateAt D j S) : Type :=
  { q : (khovanovEdgeSpan D j h' ≫ khovanovEdgeSpan D j h).apex //
    (khovanovEdgeSpan D j h' ≫ khovanovEdgeSpan D j h).src q = y ∧
      (khovanovEdgeSpan D j h' ≫ khovanovEdgeSpan D j h).tgt q = x }
lemma card_khovanovFaceFiber_cast (D : OrientedLinkDiagram) (j : ℤ)
    {S T U : Finset (Fin D.crossingCount)} (h : S ⋖ T) (h' : T ⋖ U)
    (y : EnhancedStateAt D j U) (x : EnhancedStateAt D j S)
    [Fintype (KhovanovFaceFiber D j h h' y x)] :
    (Fintype.card (KhovanovFaceFiber D j h h' y x) : ℤ) =
      (enhancedStateBasis D j U).repr
        (((D.code.toPDCode.resolutionCube D.isPlanar ℤ (bracketDeg D j)).map
          (homOfLE (h.le.trans h'.le))).hom (enhancedStateBasis D j S x)) y := by
  classical
  let _ : Fintype (khovanovEdgeSpan D j h' ≫ khovanovEdgeSpan D j h).apex := Fintype.ofFinite _
  have hmap : (D.code.toPDCode.resolutionCube D.isPlanar ℤ (bracketDeg D j)).map
      (homOfLE (h.le.trans h'.le)) =
      (D.code.toPDCode.resolutionCube D.isPlanar ℤ (bracketDeg D j)).map (homOfLE h.le) ≫
        (D.code.toPDCode.resolutionCube D.isPlanar ℤ (bracketDeg D j)).map (homOfLE h'.le) := by
    rw [← Functor.map_comp, homOfLE_comp]
  have hc1 := khovanovEdgeSpan_cochainMap_comm D j h
  have hc2 := khovanovEdgeSpan_cochainMap_comm D j h'
  have htot : ModuleCat.ofHom ((khovanovEdgeSpan D j h' ≫ khovanovEdgeSpan D j h).cochainMap) ≫
      (enhancedStateBasis D j U).repr.symm.toModuleIso.hom =
      (enhancedStateBasis D j S).repr.symm.toModuleIso.hom ≫
        (D.code.toPDCode.resolutionCube D.isPlanar ℤ (bracketDeg D j)).map
          (homOfLE (h.le.trans h'.le)) := by
    rw [hmap, ← Category.assoc, ← hc1, Category.assoc, ← hc2, ← Category.assoc]
    congr 1
    exact ModuleCat.hom_ext ((khovanovEdgeSpan D j h').cochainMap_comp (khovanovEdgeSpan D j h))
  have heval := congrArg (fun f : ModuleCat.of ℤ (EnhancedStateAt D j S →₀ ℤ) ⟶ _ ↦
    (enhancedStateBasis D j U).repr (f.hom (Finsupp.single x 1)) y) htot
  change (enhancedStateBasis D j U).repr
      ((enhancedStateBasis D j U).repr.symm
        ((khovanovEdgeSpan D j h' ≫ khovanovEdgeSpan D j h).cochainMap (Finsupp.single x 1))) y =
    (enhancedStateBasis D j U).repr
      (((D.code.toPDCode.resolutionCube D.isPlanar ℤ (bracketDeg D j)).map
        (homOfLE (h.le.trans h'.le))).hom
        ((enhancedStateBasis D j S).repr.symm (Finsupp.single x 1))) y at heval
  rw [LinearEquiv.apply_symm_apply, Module.Basis.repr_symm_single_one] at heval
  rw [← heval, BurnsideSpan.cochainMap_single_one, Finset.sum_apply']
  simp_rw [apply_ite (fun v : EnhancedStateAt D j U →₀ ℤ ↦ v y), Finsupp.single_apply,
    Finsupp.coe_zero, Pi.zero_apply]
  rw [Fintype.card_eq_sum_ones, ← Finset.sum_coe_sort]
  have h_eq : ∑ q : (khovanovEdgeSpan D j h' ≫ khovanovEdgeSpan D j h).apex,
      (if (khovanovEdgeSpan D j h' ≫ khovanovEdgeSpan D j h).tgt q = x then
        if (khovanovEdgeSpan D j h' ≫ khovanovEdgeSpan D j h).src q = y then (1 : ℤ) else 0
      else 0) =
      ∑ _ ∈ Finset.univ.filter (fun q : (khovanovEdgeSpan D j h' ≫ khovanovEdgeSpan D j h).apex ↦
        (khovanovEdgeSpan D j h' ≫ khovanovEdgeSpan D j h).src q = y ∧
          (khovanovEdgeSpan D j h' ≫ khovanovEdgeSpan D j h).tgt q = x), (1 : ℤ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hs : (khovanovEdgeSpan D j h' ≫ khovanovEdgeSpan D j h).src q = y <;>
      by_cases ht : (khovanovEdgeSpan D j h' ≫ khovanovEdgeSpan D j h).tgt q = x <;>
      simp [hs, ht]
  rw [h_eq]
  have hbij : (∑ _ : KhovanovFaceFiber D j h h' y x, (1 : ℤ)) =
      ∑ _ ∈ Finset.univ.filter (fun q : (khovanovEdgeSpan D j h' ≫ khovanovEdgeSpan D j h).apex ↦
        (khovanovEdgeSpan D j h' ≫ khovanovEdgeSpan D j h).src q = y ∧
          (khovanovEdgeSpan D j h' ≫ khovanovEdgeSpan D j h).tgt q = x), (1 : ℤ) :=
    Finset.sum_bij (fun q _ ↦ q.1)
      (fun q _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, q.2⟩)
      (fun _ _ _ _ hq ↦ Subtype.ext hq)
      (fun q hq ↦ ⟨⟨q, (Finset.mem_filter.1 hq).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [← hbij]
  simp
lemma card_khovanovFaceFiber_eq (D : OrientedLinkDiagram) (j : ℤ)
    {S T₁ T₂ U : Finset (Fin D.crossingCount)}
    (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U)
    (y : EnhancedStateAt D j U) (x : EnhancedStateAt D j S)
    [Fintype (KhovanovFaceFiber D j h₁ h₁' y x)]
    [Fintype (KhovanovFaceFiber D j h₂ h₂' y x)] :
    Fintype.card (KhovanovFaceFiber D j h₁ h₁' y x) =
      Fintype.card (KhovanovFaceFiber D j h₂ h₂' y x) :=
  Int.ofNat.inj ((card_khovanovFaceFiber_cast D j h₁ h₁' y x).trans
    (card_khovanovFaceFiber_cast D j h₂ h₂' y x).symm)
/-- Right-turn slot `Fin 4` shared between the `A`-smoothing arc at `c` and its `+90°`-rotated
`B`-smoothing arc in `TauCeti.PDCode`. -/
def rightTurnSlot (D : OrientedLinkDiagram) (S : Finset (Fin D.crossingCount))
    (c : Fin D.crossingCount) : Fin 4 :=
  if D.code.toPDCode.smoothingChoice (TauCeti.PDCode.cubeState S) c then 0 else 1
/-- Evaluation of an intermediate state in `KhovanovFaceFiber` at the circle containing
`rightTurnSlot D S c`. -/
def rightTurnEval (D : OrientedLinkDiagram) (j : ℤ)
    {S T U : Finset (Fin D.crossingCount)} (h : S ⋖ T) (h' : T ⋖ U)
    (c : Fin D.crossingCount) {y : EnhancedStateAt D j U} {x : EnhancedStateAt D j S}
    (q : KhovanovFaceFiber D j h h' y x) : Bool :=
  ((khovanovEdgeSpan D j h').tgt q.1.1.1).1
    (.inl ⟦D.code.toPDCode.crossing c (rightTurnSlot D S c)⟧)

/-- **Right Ladybug Matching** (Lipshitz–Sarkar 2014, §5.3): canonical bijection between the
`(y, x)`-fibers of the two routes around a `2`-face `S ⋖ T₁, T₂ ⋖ U`. -/
def ladybugMatching (D : OrientedLinkDiagram) (j : ℤ)
    {S T₁ T₂ U : Finset (Fin D.crossingCount)}
    (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U)
    (y : EnhancedStateAt D j U) (x : EnhancedStateAt D j S) :
    KhovanovFaceFiber D j h₁ h₁' y x ≃ KhovanovFaceFiber D j h₂ h₂' y x := by
  classical
  let _ : Fintype (KhovanovFaceFiber D j h₁ h₁' y x) := Fintype.ofFinite _
  let _ : Fintype (KhovanovFaceFiber D j h₂ h₂' y x) := Fintype.ofFinite _
  exact if hT : T₁ = T₂ then
    hT ▸ Equiv.refl _
  else
    let c₁ := h₁.exists_finset_insert.choose
    let c₂ := h₂.exists_finset_insert.choose
    let c₀ := min c₁ c₂
    if hbij :
        Function.Bijective (rightTurnEval D j h₁ h₁' c₀ (y := y) (x := x)) ∧
          Function.Bijective (rightTurnEval D j h₂ h₂' c₀ (y := y) (x := x)) then
      (Equiv.ofBijective _ hbij.1).trans (Equiv.ofBijective _ hbij.2).symm
    else if c₁ < c₂ then
      Fintype.equivOfCardEq (card_khovanovFaceFiber_eq D j h₁ h₁' h₂ h₂' y x)
    else
      (Fintype.equivOfCardEq (card_khovanovFaceFiber_eq D j h₂ h₂' h₁ h₁' y x)).symm
@[simp]
lemma ladybugMatching_refl (D : OrientedLinkDiagram) (j : ℤ)
    {S T U : Finset (Fin D.crossingCount)} (h : S ⋖ T) (h' : T ⋖ U)
    (y : EnhancedStateAt D j U) (x : EnhancedStateAt D j S) :
    ladybugMatching D j h h' h h' y x = Equiv.refl _ := by
  simp [ladybugMatching]
lemma ladybugMatching_symm (D : OrientedLinkDiagram) (j : ℤ)
    {S T₁ T₂ U : Finset (Fin D.crossingCount)}
    (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U)
    (y : EnhancedStateAt D j U) (x : EnhancedStateAt D j S) :
    (ladybugMatching D j h₁ h₁' h₂ h₂' y x).symm = ladybugMatching D j h₂ h₂' h₁ h₁' y x := by
  classical
  by_cases hT : T₁ = T₂
  · subst hT
    have hh1 : h₁ = h₂ := rfl
    have hh2 : h₁' = h₂' := rfl
    subst hh1 hh2
    simp [ladybugMatching]
  · have hT' : T₂ ≠ T₁ := Ne.symm hT
    have hc_ne : h₁.exists_finset_insert.choose ≠ h₂.exists_finset_insert.choose :=
      fun hc ↦ hT <| by
        have ht1 := h₁.exists_finset_insert.choose_spec.2
        have ht2 := h₂.exists_finset_insert.choose_spec.2
        rw [← ht1, ← ht2, hc]
    have hmin : min h₂.exists_finset_insert.choose h₁.exists_finset_insert.choose =
        min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose := min_comm _ _
    unfold ladybugMatching
    rw [dite_eq_right hT, dite_eq_right hT']
    simp_rw [hmin]
    have hbij_iff :
        (Function.Bijective (rightTurnEval D j h₁ h₁'
            (min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose)
            (y := y) (x := x)) ∧
          Function.Bijective (rightTurnEval D j h₂ h₂'
            (min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose)
            (y := y) (x := x))) ↔
        (Function.Bijective (rightTurnEval D j h₂ h₂'
            (min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose)
            (y := y) (x := x)) ∧
          Function.Bijective (rightTurnEval D j h₁ h₁'
            (min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose)
            (y := y) (x := x))) := and_comm
    by_cases hbij :
        Function.Bijective (rightTurnEval D j h₁ h₁'
          (min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose) (y := y) (x := x)) ∧
        Function.Bijective (rightTurnEval D j h₂ h₂'
          (min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose) (y := y) (x := x))
    · have hbij' := hbij_iff.mp hbij
      rw [dite_eq_left_of_eq_true (eq_true hbij), dite_eq_left_of_eq_true (eq_true hbij')]
      ext q; rfl
    · have hbij' := mt hbij_iff.mpr hbij
      rw [dite_eq_right_of_eq_false (eq_false hbij), dite_eq_right_of_eq_false (eq_false hbij')]
      rcases lt_trichotomy h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose with
        hlt | heq | hgt
      · have hnot : ¬ h₂.exists_finset_insert.choose < h₁.exists_finset_insert.choose := asymm hlt
        simp only [hlt, hnot, ↓reduceIte]
      · exact absurd heq hc_ne
      · have hnot : ¬ h₁.exists_finset_insert.choose < h₂.exists_finset_insert.choose := asymm hgt
        simp only [hnot, hgt, ↓reduceIte, Equiv.symm_symm]
private lemma ladybugMatching_val_congr (D : OrientedLinkDiagram) (j : ℤ)
    {S T₁ T₂ U : Finset (Fin D.crossingCount)}
    (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U)
    {y y' : EnhancedStateAt D j U} {x x' : EnhancedStateAt D j S}
    (hy : y' = y) (hx : x' = x)
    (q : (khovanovEdgeSpan D j h₁' ≫ khovanovEdgeSpan D j h₁).apex)
    (hs : (khovanovEdgeSpan D j h₁' ≫ khovanovEdgeSpan D j h₁).src q = y')
    (ht : (khovanovEdgeSpan D j h₁' ≫ khovanovEdgeSpan D j h₁).tgt q = x') :
    (ladybugMatching D j h₁ h₁' h₂ h₂' y' x' ⟨q, hs, ht⟩).1 =
      (ladybugMatching D j h₁ h₁' h₂ h₂' y x ⟨q, hs.trans hy, ht.trans hx⟩).1 := by
  subst hy hx; rfl
/-- Global `2`-face span equivalence assembled fiberwise from `ladybugMatching`. -/
def ladybugFaceEquiv (D : OrientedLinkDiagram) (j : ℤ)
    {S T₁ T₂ U : Finset (Fin D.crossingCount)}
    (h₁ : S ⋖ T₁) (h₁' : T₁ ⋖ U) (h₂ : S ⋖ T₂) (h₂' : T₂ ⋖ U) :
    (khovanovEdgeSpan D j h₁' ≫ khovanovEdgeSpan D j h₁).apex ≃
      (khovanovEdgeSpan D j h₂' ≫ khovanovEdgeSpan D j h₂).apex where
  toFun q :=
    (ladybugMatching D j h₁ h₁' h₂ h₂'
      ((khovanovEdgeSpan D j h₁' ≫ khovanovEdgeSpan D j h₁).src q)
      ((khovanovEdgeSpan D j h₁' ≫ khovanovEdgeSpan D j h₁).tgt q)
      ⟨q, rfl, rfl⟩).1
  invFun q :=
    (ladybugMatching D j h₂ h₂' h₁ h₁'
      ((khovanovEdgeSpan D j h₂' ≫ khovanovEdgeSpan D j h₂).src q)
      ((khovanovEdgeSpan D j h₂' ≫ khovanovEdgeSpan D j h₂).tgt q)
      ⟨q, rfl, rfl⟩).1
  left_inv q := by
    let q' := ladybugMatching D j h₁ h₁' h₂ h₂'
      ((khovanovEdgeSpan D j h₁' ≫ khovanovEdgeSpan D j h₁).src q)
      ((khovanovEdgeSpan D j h₁' ≫ khovanovEdgeSpan D j h₁).tgt q) ⟨q, rfl, rfl⟩
    have hcongr := ladybugMatching_val_congr D j h₂ h₂' h₁ h₁' q'.2.1 q'.2.2 q'.1 rfl rfl
    have hback : ladybugMatching D j h₂ h₂' h₁ h₁'
        ((khovanovEdgeSpan D j h₁' ≫ khovanovEdgeSpan D j h₁).src q)
        ((khovanovEdgeSpan D j h₁' ≫ khovanovEdgeSpan D j h₁).tgt q) ⟨q'.1, q'.2.1, q'.2.2⟩ =
        ⟨q, rfl, rfl⟩ := by
      rw [← ladybugMatching_symm]
      exact (ladybugMatching D j h₁ h₁' h₂ h₂' _ _).symm_apply_apply ⟨q, rfl, rfl⟩
    exact hcongr.trans (congrArg Subtype.val hback)
  right_inv q := by
    let q' := ladybugMatching D j h₂ h₂' h₁ h₁'
      ((khovanovEdgeSpan D j h₂' ≫ khovanovEdgeSpan D j h₂).src q)
      ((khovanovEdgeSpan D j h₂' ≫ khovanovEdgeSpan D j h₂).tgt q) ⟨q, rfl, rfl⟩
    have hcongr := ladybugMatching_val_congr D j h₁ h₁' h₂ h₂' q'.2.1 q'.2.2 q'.1 rfl rfl
    have hback : ladybugMatching D j h₁ h₁' h₂ h₂'
        ((khovanovEdgeSpan D j h₂' ≫ khovanovEdgeSpan D j h₂).src q)
        ((khovanovEdgeSpan D j h₂' ≫ khovanovEdgeSpan D j h₂).tgt q) ⟨q'.1, q'.2.1, q'.2.2⟩ =
        ⟨q, rfl, rfl⟩ := by
      rw [← ladybugMatching_symm]
      exact (ladybugMatching D j h₂ h₂' h₁ h₁' _ _).symm_apply_apply ⟨q, rfl, rfl⟩
    exact hcongr.trans (congrArg Subtype.val hback)

/-- **The Khovanov Burnside Cube Functor** `F_Kh^j(D) : CubePoset n → BurnsideTwoCat` of a planar
oriented link diagram `D` in quantum grading `j` (Lipshitz–Sarkar 2014, §5). -/
def khovanovBurnsideFunctor (D : OrientedLinkDiagram) (j : ℤ) :
    BurnsideCubeFunctor D.crossingCount where
  obj u := BurnsideTwoCat.mk (EnhancedStateAt D j (OrderDual.ofDual u))
  edgeSpan h := khovanovEdgeSpan D j h
  faceIso h₁ h₁' h₂ h₂' :=
    burnsideSpanIsoOfEquiv (ladybugFaceEquiv D j h₁ h₁' h₂ h₂')
      (fun q ↦ ((ladybugMatching D j h₁ h₁' h₂ h₂' _ _ ⟨q, rfl, rfl⟩).2).1)
      (fun q ↦ ((ladybugMatching D j h₁ h₁' h₂ h₂' _ _ ⟨q, rfl, rfl⟩).2).2)
  faceIso_refl h h' := by
    apply Iso.ext
    refine burnsideSpan_hom_ext fun q ↦ ?_
    change (ladybugMatching D j h h' h h' _ _ ⟨q, rfl, rfl⟩).1 = q
    rw [ladybugMatching_refl]
    rfl
  faceIso_symm _ _ _ _ := by
    apply Iso.ext
    exact burnsideSpan_hom_ext fun _ ↦ rfl
/-- Natural isomorphism identifying `(khovanovBurnsideFunctor D j).cochainCube` with
`TauCeti.PDCode.resolutionCube`. -/
def khovanovCochainCubeIso (D : OrientedLinkDiagram) (j : ℤ) :
    (khovanovBurnsideFunctor D j).cochainCube ≅
      D.code.toPDCode.resolutionCube D.isPlanar ℤ (bracketDeg D j) :=
  NatIso.ofComponents
    (fun S ↦ (enhancedStateBasis D j S).repr.symm.toModuleIso)
    (fun {X Y} f ↦ by
      let hEdge : ∀ (S T : Finset (Fin D.crossingCount)) (h : S ⋖ T),
          ((khovanovBurnsideFunctor D j).cochainCube).map (homOfLE h.le) ≫
            (enhancedStateBasis D j T).repr.symm.toModuleIso.hom =
          (enhancedStateBasis D j S).repr.symm.toModuleIso.hom ≫
            (D.code.toPDCode.resolutionCube D.isPlanar ℤ (bracketDeg D j)).map (homOfLE h.le) :=
        fun _ _ h ↦ by
          have hmap : ((khovanovBurnsideFunctor D j).cochainCube).map (homOfLE h.le) =
              ModuleCat.ofHom (khovanovEdgeSpan D j h).cochainMap :=
            Functor.ofCubeEdges_map_of_covBy _ _ (homOfLE h.le) h
          rw [hmap]
          exact khovanovEdgeSpan_cochainMap_comm D j h
      let τ := NatTrans.ofCubeEdges
        (F := (khovanovBurnsideFunctor D j).cochainCube)
        (G := D.code.toPDCode.resolutionCube D.isPlanar ℤ (bracketDeg D j))
        (fun S ↦ (enhancedStateBasis D j S).repr.symm.toModuleIso.hom) hEdge
      have hX : τ.app X = (enhancedStateBasis D j X).repr.symm.toModuleIso.hom :=
        NatTrans.ofCubeEdges_app _ hEdge X
      have hY : τ.app Y = (enhancedStateBasis D j Y).repr.symm.toModuleIso.hom :=
        NatTrans.ofCubeEdges_app _ hEdge Y
      have hnat := τ.naturality f
      rwa [hX, hY] at hnat)
/-- Canonical cochain isomorphism identifying `cellularCochains (khovanovBurnsideFunctor D j) n₋`
with the normalized Khovanov cochain complex `D.code.khovanovComplex D.isPlanar ℤ j`. -/
def cellularCochainsKhovanovIso (D : OrientedLinkDiagram) (j : ℤ) :
    cellularCochains (khovanovBurnsideFunctor D j) D.code.negativeCrossingCount ≅
      D.code.khovanovComplex D.isPlanar ℤ j :=
  (((ComplexShape.embeddingUp'Add (1 : ℤ)
    (D.code.negativeCrossingCount : ℤ)).restrictionFunctor (ModuleCat.{0} ℤ)).mapIso
      ((CategoryTheory.cubeComplexFunctor (ModuleCat.{0} ℤ) (Fin D.crossingCount)).mapIso
        (khovanovCochainCubeIso D j))) ≪≫
    CategoryTheory.eqToIso (D.code.khovanovComplex_apply D.isPlanar ℤ j).symm

/-- **Unconditional Cellular Khovanov Recovery** (Lipshitz–Sarkar 2014, Thm. 1.1(1)): shifted
cellular cochains of `khovanovBurnsideFunctor D j` are canonically isomorphic to the normalized
Khovanov cochain complex `CKh^{*, j}(D; ℤ)`. -/
theorem cellularCochains_iso_khovanovComplex (D : OrientedLinkDiagram) (j : ℤ) :
    Nonempty (cellularCochains (khovanovBurnsideFunctor D j) D.code.negativeCrossingCount ≅
      D.code.khovanovComplex D.isPlanar ℤ j) :=
  ⟨cellularCochainsKhovanovIso D j⟩

/-! ### 2. Khovanov Spectrum, Reduced Spectrum Cohomology, and Main Theorems -/

/-- **The Lipshitz–Sarkar Khovanov Spectrum** `𝒳_Kh^j(D)` of a planar oriented link diagram `D` in
quantum grading `j` (`shift = n₋`). -/
def khovanovSpectrum (D : OrientedLinkDiagram) (j : ℤ) : PaperLib.TopSequentialSpectrum.{0} :=
  boxRealizationSpectrum (khovanovBurnsideFunctor D j) D.code.negativeCrossingCount

/-- Uncurried suspension structure map `Σ(E_m) → E_{m+1}` induced by `E.adjointStructureMap m`. -/
def spectrumSuspMap (E : PaperLib.TopSequentialSpectrum.{0}) (m : ℕ) :
    C(TauCeti.TopologicalSuspension (E.level m).carrier, (E.level (m + 1)).carrier) :=
  let adj : C((E.level m).carrier,
      Path (E.level (m + 1)).basepoint (E.level (m + 1)).basepoint) :=
    (E.adjointStructureMap m).toContinuousMap
  TauCeti.TopologicalSuspension.lift (E.level (m + 1)).basepoint (E.level (m + 1)).basepoint
    ⟨fun p : unitInterval × (E.level m).carrier ↦ (adj p.2) p.1, by
      exact (Path.continuous_uncurry_iff.mpr adj.continuous).comp continuous_swap⟩
    (fun x ↦ (adj x).source) (fun x ↦ (adj x).target)

/-- Space-level reduced singular cohomology `H̃^{i + m}(E_m; G)` in `ModuleCat.{u} ℤ` (`PUnit`
when `i + m < 0`). -/
def levelReducedCohomologyObj (E : PaperLib.TopSequentialSpectrum.{0}) (i : ℤ) (m : ℕ)
    (G : Type u) [AddCommGroup G] : ModuleCat.{u} ℤ :=
  if i + (m : ℤ) < 0 then
    ModuleCat.of ℤ PUnit.{u + 1}
  else
    (TopCat.of (E.level m).carrier).reducedSingularCohomology
      (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ G) (i + m).toNat

lemma subsingleton_levelReducedCohomologyObj_of_neg (E : PaperLib.TopSequentialSpectrum.{0})
    {i : ℤ} {m : ℕ} (hneg : i + (m : ℤ) < 0) (G : Type u) [AddCommGroup G] :
    Subsingleton (levelReducedCohomologyObj E i m G) := by
  have heq : levelReducedCohomologyObj E i m G = ModuleCat.of ℤ PUnit.{u + 1} := by
    simp [levelReducedCohomologyObj, hneg]
  rw [heq]
  exact inferInstanceAs (Subsingleton PUnit.{u + 1})

/-- Identification of `levelReducedCohomologyObj E i m G` when `¬ i + m < 0`. -/
def levelReducedCohomologyPosIso (E : PaperLib.TopSequentialSpectrum.{0}) (i : ℤ) (m : ℕ)
    (G : Type u) [AddCommGroup G] {d : ℕ} (hneg : ¬ i + (m : ℤ) < 0)
    (hd : (i + (m : ℤ)).toNat = d) :
    levelReducedCohomologyObj E i m G ≅
      (TopCat.of (E.level m).carrier).reducedSingularCohomology
        (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ G) d :=
  CategoryTheory.eqToIso (by simp [levelReducedCohomologyObj, hneg, hd])
attribute [irreducible] levelReducedCohomologyObj

/-- Cohomological bonding morphism `H̃^{i + m + 1}(E_{m+1}; G) ⟶ H̃^{i + m}(E_m; G)`. -/
def spectrumCohomologyBonding (E : PaperLib.TopSequentialSpectrum.{0}) (i : ℤ) (m : ℕ)
    (G : Type u) [AddCommGroup G] :
    levelReducedCohomologyObj E i (m + 1) G ⟶ levelReducedCohomologyObj E i m G :=
  if hneg : i + (m : ℤ) < 0 then 0
  else
    let d := (i + (m : ℤ)).toNat
    (levelReducedCohomologyPosIso E i (m + 1) G (by omega) (by omega : _ = d + 1)).hom ≫
      TopCat.reducedSingularCohomologyMap
        (R := ModuleCat.of ℤ (ULift.{u} ℤ)) (k := ℤ) (M := ModuleCat.of ℤ G)
        (TopCat.ofHom (spectrumSuspMap E m)) (d + 1) ≫
      (TauCeti.topologicalSuspensionReducedCohomologyIso
        (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ G) (E.level m).carrier d).inv ≫
      (levelReducedCohomologyPosIso E i m G hneg rfl).inv

/-- Compatible inverse-limit subgroup inside `∀ m : ℕ, levelReducedCohomologyObj E i m G`. -/
def reducedCohomologySubgroup (E : PaperLib.TopSequentialSpectrum.{0}) (i : ℤ)
    (G : Type u) [AddCommGroup G] :
    AddSubgroup (∀ m : ℕ, (levelReducedCohomologyObj E i m G : Type u)) where
  carrier := { a | ∀ m : ℕ, (spectrumCohomologyBonding E i m G).hom (a (m + 1)) = a m }
  add_mem' {a b} ha hb m := by simp [map_add, ha m, hb m]
  zero_mem' m := map_zero _
  neg_mem' {a} ha m := by simp [map_neg, ha m]

/-- **Reduced Singular Cohomology of a Sequential Spectrum** `H̃^i(E; G)` (`Type u`), defined as the
compatible inverse limit of space-level reduced singular cohomology groups along
`spectrumCohomologyBonding`. -/
abbrev reducedCohomology (E : PaperLib.TopSequentialSpectrum.{0}) (i : ℤ)
    (G : Type u) [AddCommGroup G] : Type u :=
  ↥(reducedCohomologySubgroup E i G)

/-- Additive base-change functor `M ↦ M ⊗_ℤ G` from `ModuleCat.{0} ℤ` to `ModuleCat.{u} ℤ`. -/
def tensorGroupFunctor (G : Type u) [AddCommGroup G] : ModuleCat.{0} ℤ ⥤ ModuleCat.{u} ℤ where
  obj M := ModuleCat.of ℤ (TensorProduct ℤ M G)
  map f := ModuleCat.ofHom (LinearMap.rTensor G f.hom)
  map_id _ := by
    apply ModuleCat.hom_ext
    simp [ModuleCat.hom_id]
  map_comp f g := by
    apply ModuleCat.hom_ext
    simp [ModuleCat.hom_comp, LinearMap.rTensor_comp]

instance instAdditiveTensorGroupFunctor (G : Type u) [AddCommGroup G] :
    (tensorGroupFunctor G).Additive where
  map_add {M N f g} := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul m g₀ =>
      change LinearMap.rTensor G (f.hom + g.hom) (m ⊗ₜ[ℤ] g₀) =
        LinearMap.rTensor G f.hom (m ⊗ₜ[ℤ] g₀) + LinearMap.rTensor G g.hom (m ⊗ₜ[ℤ] g₀)
      simp [LinearMap.rTensor_tmul]
    | add x y hx hy =>
      exact ((map_add ((tensorGroupFunctor G).map (f + g)).hom x y).trans
        (congrArg₂ (· + ·) hx hy)).trans
        (map_add ((tensorGroupFunctor G).map f + (tensorGroupFunctor G).map g).hom x y).symm

/-- Cellular cohomology `H^i(C^*(F)[-shift] ⊗_ℤ G)` of `F` with coefficients in `G : Type u`. -/
abbrev cellularCohomology {n : ℕ} (F : BurnsideCubeFunctor n) (shift : ℕ) (i : ℤ)
    (G : Type u) [AddCommGroup G] : Type u :=
  ((((tensorGroupFunctor G).mapHomologicalComplex (.up ℤ)).obj
    (cellularCochains F shift)).homology i : Type u)

/-- **Khovanov Cohomology with Abelian Group Coefficients** `Kh^{i, j}(D; G)` (`Type u`), defined as
`H^i(CKh^{*, j}(D; ℤ) ⊗_ℤ G)`. -/
abbrev khovanovCohomology (D : OrientedLinkDiagram) (i j : ℤ)
    (G : Type u) [AddCommGroup G] : Type u :=
  ((((tensorGroupFunctor G).mapHomologicalComplex (.up ℤ)).obj
    (D.code.khovanovComplex D.isPlanar ℤ j)).homology i : Type u)

/-- Unconditional additive isomorphism `cellularCohomology ... ≃+ khovanovCohomology D i j G`. -/
def cellularCohomologyKhovanovEquiv (D : OrientedLinkDiagram) (i j : ℤ)
    (G : Type u) [AddCommGroup G] :
    cellularCohomology (khovanovBurnsideFunctor D j) D.code.negativeCrossingCount i G ≃+
      khovanovCohomology D i j G :=
  ((homologyFunctor (ModuleCat.{u} ℤ) (.up ℤ) i).mapIso
    (((tensorGroupFunctor G).mapHomologicalComplex (.up ℤ)).mapIso
      (cellularCochainsKhovanovIso D j))).toLinearEquiv.toAddEquiv

/-- Unconditional base-change comparison `khovanovCohomology D i j R ≃+ D.code.khovanovHomology ...`
for any commutative ring `R : Type`. -/
def khovanovCohomologyRingEquiv (D : OrientedLinkDiagram) (i j : ℤ) (R : Type) [CommRing R] :
    khovanovCohomology D i j R ≃+ D.code.khovanovHomology D.isPlanar R i j := by
  let F : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℤ :=
    ModuleCat.extendScalars (algebraMap ℤ R) ⋙ ModuleCat.restrictScalars.{0} (algebraMap ℤ R)
  let eAdd (M : ModuleCat.{0} ℤ) : ((tensorGroupFunctor R).obj M : Type) ≃+ (F.obj M : Type) :=
    let isoM := (ModuleCat.extendScalarsAlgebraMapIso (R := ℤ) (S := R) M).symm
    let commM := TensorProduct.comm ℤ M R
    { toFun := fun x ↦ isoM.hom.hom (commM x)
      invFun := fun y ↦ commM.symm (isoM.inv.hom y)
      left_inv := fun x ↦ by
        have h := congrArg (fun φ : ModuleCat.of R (TensorProduct ℤ R M) ⟶
          ModuleCat.of R (TensorProduct ℤ R M) ↦ φ.hom (commM x)) isoM.hom_inv_id
        dsimp at h ⊢
        rw [h]
        exact commM.symm_apply_apply x
      right_inv := fun y ↦ by
        dsimp
        rw [commM.apply_symm_apply]
        exact congrArg (fun φ : (ModuleCat.extendScalars (algebraMap ℤ R)).obj M ⟶
          (ModuleCat.extendScalars (algebraMap ℤ R)).obj M ↦ φ.hom y) isoM.inv_hom_id
      map_add' := fun x y ↦ (congrArg isoM.hom.hom (map_add commM x y)).trans
        (map_add isoM.hom.hom (commM x) (commM y)) }
  let eLin (M : ModuleCat.{0} ℤ) : ((tensorGroupFunctor R).obj M : ModuleCat.{0} ℤ) ≃ₗ[ℤ] F.obj M :=
    (eAdd M).toIntLinearEquiv (modM := ((tensorGroupFunctor R).obj M).isModule)
      (modM₂ := (F.obj M).isModule)
  let natHom (M : ModuleCat.{0} ℤ) : (tensorGroupFunctor R).obj M ⟶ F.obj M :=
    ConcreteCategory.ofHom (C := ModuleCat.{0} ℤ) (X := (tensorGroupFunctor R).obj M)
      (Y := F.obj M) (eLin M).toLinearMap
  let natInv (M : ModuleCat.{0} ℤ) : F.obj M ⟶ (tensorGroupFunctor R).obj M :=
    ConcreteCategory.ofHom (C := ModuleCat.{0} ℤ) (X := F.obj M)
      (Y := (tensorGroupFunctor R).obj M) (eLin M).symm.toLinearMap
  let natSwap : tensorGroupFunctor R ≅ F :=
    NatIso.ofComponents
      (fun M ↦
        { hom := natHom M
          inv := natInv M
          hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x ↦ (eAdd M).symm_apply_apply x)
          inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun x ↦ (eAdd M).apply_symm_apply x) })
      (fun {M N} f ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul m r =>
          have hL := ModuleCat.extendScalarsAlgebraMapIso_inv_tmul (R := ℤ) (S := R) N r (f.hom m)
          have hR := (congrArg ((ModuleCat.extendScalars (algebraMap ℤ R)).map f).hom
              (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul (R := ℤ) (S := R) M r m)).trans
            (ModuleCat.ExtendScalars.map_tmul (algebraMap ℤ R) f r m)
          exact hL.trans hR.symm
        | add x y hx hy =>
          exact ((map_add ((tensorGroupFunctor R).map f ≫ natHom N).hom x y).trans
            (congrArg₂ (· + ·) hx hy)).trans
            (map_add (natHom M ≫ F.map f).hom x y).symm)
  let cIso : ((tensorGroupFunctor R).mapHomologicalComplex (.up ℤ)).obj
        (D.code.khovanovComplex D.isPlanar ℤ j) ≅
      ((ModuleCat.restrictScalars.{0} (algebraMap ℤ R)).mapHomologicalComplex (.up ℤ)).obj
        (D.code.khovanovComplex D.isPlanar R j) :=
    (NatIso.mapHomologicalComplex natSwap (.up ℤ)).app _ ≪≫
      ((ModuleCat.restrictScalars.{0} (algebraMap ℤ R)).mapHomologicalComplex (.up ℤ)).mapIso
        (D.code.khovanovComplexBaseChangeIso D.isPlanar (algebraMap ℤ R) j)
  let hIso := (homologyFunctor (ModuleCat.{0} ℤ) (.up ℤ) i).mapIso cIso ≪≫
    ((D.code.khovanovComplex D.isPlanar R j).sc i).mapHomologyIso
      (ModuleCat.restrictScalars.{0} (algebraMap ℤ R))
  exact hIso.toLinearEquiv.toAddEquiv

/-- Unconditional integral comparison `khovanovCohomology D i j ℤ ≃+ D.code.khovanovHomology ...`.
-/
def khovanovCohomologyIntEquiv (D : OrientedLinkDiagram) (i j : ℤ) :
    khovanovCohomology D i j ℤ ≃+ D.code.khovanovHomology D.isPlanar ℤ i j :=
  khovanovCohomologyRingEquiv D i j ℤ

/-- **Planar `3`-Cube Ladybug Hexagon Theorem** (Lipshitz–Sarkar, *J. Amer. Math. Soc.* 27,
2014, Lemmas 5.5 and 5.7; Lawson–Lipshitz–Sarkar, *Geom. Topol.* 24, 2020, Prop. 6.1): for every
planar oriented link diagram `D` and quantum grading `j ∈ ℤ`, the right ladybug matching on
`khovanovBurnsideFunctor D j` satisfies the `3`-dimensional cube hexagon coherence identity across
every `3`-subcube of `{0, 1}^n`. -/
theorem lipshitz_sarkar_planar_ladybug_hexagon (D : OrientedLinkDiagram) (j : ℤ) :
    (khovanovBurnsideFunctor D j).IsThreeCubeCoherent := by
  refine BurnsideCubeFunctor.isThreeCubeCoherent_of_pdCode
    (khovanovBurnsideFunctor D j) D.code.toPDCode D.isPlanar
    (fun _ x ↦ x.1) (fun _ _ _ h ↦ Subtype.ext h)
    (fun _ e₁ e₂ hs ht ↦ Subtype.ext (Prod.ext hs ht))
    (fun h e ↦ (edgeCoeff_eq_one_iff D j h e.1.1 e.1.2).1 e.2)
    (fun {S T₁ T₂ U} h₁ h₁' h₂ h₂' hT q hb1 hb2 ↦ ?_)
  set y := (khovanovEdgeSpan D j h₁' ≫ khovanovEdgeSpan D j h₁).src q
  set x := (khovanovEdgeSpan D j h₁' ≫ khovanovEdgeSpan D j h₁).tgt q
  set c₀ := min h₁.exists_finset_insert.choose h₂.exists_finset_insert.choose
  let toFiber : ∀ {T : Finset (Fin D.crossingCount)} (h : S ⋖ T) (h' : T ⋖ U),
      KhovanovFaceFiber D j h h' y x ≃ PDCodeFaceFiber D.code.toPDCode D.isPlanar h h' y.1 x.1 :=
    fun {T} h h' ↦
      { toFun := fun r ↦
          ⟨((khovanovEdgeSpan D j h').tgt r.1.1.1).1,
            by
              have h1 := (edgeCoeff_eq_one_iff D j h _ _).1 r.1.1.2.2
              have hsrc : r.1.1.2.1.1 = r.1.1.1.1.2 := r.1.2.symm
              have htgt : r.1.1.2.1.2 = x := r.2.2
              rwa [hsrc, htgt] at h1,
            by
              have h2 := (edgeCoeff_eq_one_iff D j h' _ _).1 r.1.1.1.2
              have hsrc : r.1.1.1.1.1 = y := r.2.1
              rwa [hsrc] at h2⟩
        invFun := fun f ↦
          have hdeg : TauCeti.Khovanov.labelingQuantumDegree _ f.1 = bracketDeg D j - #T := by
            have hstep := isKhovanovEdgeStep_quantumDegree D.code.toPDCode D.isPlanar h f.2.1
            obtain ⟨a, ha, rfl⟩ := h.exists_finset_insert
            rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]; have := x.2; omega
          let z : EnhancedStateAt D j T := ⟨f.1, hdeg⟩
          ⟨⟨(⟨(y, z), (edgeCoeff_eq_one_iff D j h' y z).2 f.2.2⟩,
             ⟨(z, x), (edgeCoeff_eq_one_iff D j h z x).2 f.2.1⟩), rfl⟩, rfl, rfl⟩
        left_inv := fun r ↦ Subtype.ext (Subtype.ext (Prod.ext
          (Subtype.ext (Prod.ext r.2.1.symm rfl)) (Subtype.ext (Prod.ext r.1.2 r.2.2.symm))))
        right_inv := fun _ ↦ Subtype.ext rfl }
  have hb1' := hb1.comp (toFiber h₁ h₁').bijective
  have hb2' := hb2.comp (toFiber h₂ h₂').bijective
  change rightTurnEval D j h₂ h₂' c₀ (ladybugMatching D j h₁ h₁' h₂ h₂' y x ⟨q, rfl, rfl⟩) =
    rightTurnEval D j h₁ h₁' c₀ ⟨q, rfl, rfl⟩
  have hmatch : ladybugMatching D j h₁ h₁' h₂ h₂' y x =
      (Equiv.ofBijective _ hb1').trans (Equiv.ofBijective _ hb2').symm := by
    unfold ladybugMatching
    rw [dite_eq_right hT, dite_eq_left_of_eq_true (eq_true ⟨hb1', hb2'⟩)]; rfl
  rw [hmatch]; exact Equiv.ofBijective_apply_symm_apply _ hb2' _

/-- **3D Cube Hexagon Coherence Theorem** (`\label{thm:fnd-lss-main}`(i)): `khovanovBurnsideFunctor`
satisfies `IsThreeCubeCoherent` for every planar link diagram `D` and quantum grading `j` (with
unconditional crossing-free base case on `unknot`). -/
theorem khovanovBurnsideFunctor_threeCubeCoherent (D : OrientedLinkDiagram) (j : ℤ) :
    (khovanovBurnsideFunctor D j).IsThreeCubeCoherent ∧
      ∀ o : Bool, (khovanovBurnsideFunctor (OrientedLinkDiagram.unknot o) j).IsThreeCubeCoherent :=
  ⟨lipshitz_sarkar_planar_ladybug_hexagon D j, fun o ↦
    PaperLib.KhovanovHomotopy.BurnsideCubeFunctor.isThreeCubeCoherent_of_lt_three
      (by decide : 0 < 3) (khovanovBurnsideFunctor (OrientedLinkDiagram.unknot o) j)⟩

/-- **Box Realization Cellular-to-Singular Cohomology Comparison** (Lipshitz–Sarkar, *J. Amer. Math.
Soc.* 27, 2014, Thm. 1.1(1) & §5; Lawson–Lipshitz–Sarkar, *Geom. Topol.* 24, 2020, Prop. 5.13): for
any `3`-cube coherent Burnside cube functor `F`, shift `shift`, degree `i ∈ ℤ`, and abelian group
`G`, reduced singular cohomology of `boxRealizationSpectrum F shift` is canonically isomorphic to
`cellularCohomology F shift i G`. -/
megatheorem lipshitz_sarkar_cellular_singular_cohomology_iso.{v} {n : ℕ}
    (F : BurnsideCubeFunctor n) (hF : F.IsThreeCubeCoherent) (shift : ℕ) (i : ℤ)
    (G : Type v) [AddCommGroup G] :
    Nonempty (reducedCohomology (boxRealizationSpectrum F shift) i G ≃+
      cellularCohomology F shift i G)

/-- **Reduced Spectrum Cohomology Recovers Khovanov Cohomology** (Lipshitz–Sarkar 2014, Thm.
1.1(1)): for every planar oriented link diagram `D`, bidegree `(i, j) ∈ ℤ²`, and abelian group `G`,
`reducedCohomology (khovanovSpectrum D j) i G` is isomorphic to `khovanovCohomology D i j G`. -/
@[megatheorem_corollary]
theorem reducedCohomology_khovanovSpectrum_iso
    (D : OrientedLinkDiagram) (i j : ℤ) (G : Type u) [AddCommGroup G] :
    Nonempty (reducedCohomology (khovanovSpectrum D j) i G ≃+ khovanovCohomology D i j G) := by
  obtain ⟨e⟩ := lipshitz_sarkar_cellular_singular_cohomology_iso (khovanovBurnsideFunctor D j)
    (lipshitz_sarkar_planar_ladybug_hexagon D j) D.code.negativeCrossingCount i G
  exact ⟨e.trans (cellularCohomologyKhovanovEquiv D i j G)⟩

/-- **Reidemeister Stable Homotopy Invariance Megatheorem** (Lipshitz–Sarkar, *J. Amer. Math. Soc.*
27, 2014, Thm. 1.1(2) & Thm. 6.1; Lawson–Lipshitz–Sarkar, *Geom. Topol.* 24, 2020, Thm. 1.2):
Reidemeister-equivalent planar oriented link diagrams have stably equivalent Khovanov spectra in
every quantum grading `j ∈ ℤ`. -/
megatheorem lipshitz_sarkar_reidemeister_stable_equiv {D₁ D₂ : OrientedLinkDiagram}
    (hR : OrientedLinkDiagram.ReidemeisterEquiv D₁ D₂) (j : ℤ) :
    ∃ (W : PaperLib.TopSequentialSpectrum.{0})
      (f₁ : W ⟶ khovanovSpectrum D₁ j) (f₂ : W ⟶ khovanovSpectrum D₂ j),
      PaperLib.TopSequentialSpectrum.stablePiEquivalences
        (f₁ : W ⟶ khovanovSpectrum D₁ j) ∧
        PaperLib.TopSequentialSpectrum.stablePiEquivalences
          (f₂ : W ⟶ khovanovSpectrum D₂ j)

/-- **Reidemeister Invariance and Unknot Evaluation Theorem** (`\label{thm:fnd-lss-main}`(iii)):
Reidemeister-equivalent planar link diagrams yield stably `π_*`-equivalent Khovanov spectra in all
quantum gradings `j`, while the unknot satisfies `H̃^0(𝒳_Kh^{±1}(U); ℤ) ≃+ ℤ`, vanishing in all
other bidegrees, and `3₁` is Reidemeister-inequivalent to both `U` and `m(3₁)`. -/
@[megatheorem_corollary]
theorem khovanovSpectrum_reidemeisterInvariant :
    (∀ {D₁ D₂ : OrientedLinkDiagram}, OrientedLinkDiagram.ReidemeisterEquiv D₁ D₂ → ∀ j : ℤ,
      ∃ (W : PaperLib.TopSequentialSpectrum.{0})
        (f₁ : W ⟶ khovanovSpectrum D₁ j) (f₂ : W ⟶ khovanovSpectrum D₂ j),
        PaperLib.TopSequentialSpectrum.stablePiEquivalences f₁ ∧
          PaperLib.TopSequentialSpectrum.stablePiEquivalences f₂) ∧
    (∀ (o : Bool) {j : ℤ}, (j = 1 ∨ j = -1) →
      Nonempty (reducedCohomology (khovanovSpectrum (OrientedLinkDiagram.unknot o) j) 0 ℤ ≃+ ℤ)) ∧
    (∀ (o : Bool) {i j : ℤ}, (i ≠ 0 ∨ (j ≠ 1 ∧ j ≠ -1)) →
      Subsingleton (reducedCohomology (khovanovSpectrum (OrientedLinkDiagram.unknot o) j) i ℤ)) ∧
    ¬ OrientedLinkDiagram.ReidemeisterEquiv OrientedLinkDiagram.rightHandedTrefoil
      (OrientedLinkDiagram.unknot false) ∧
    ¬ OrientedLinkDiagram.ReidemeisterEquiv OrientedLinkDiagram.rightHandedTrefoil
      OrientedLinkDiagram.rightHandedTrefoil.mirror := by
  refine ⟨fun hR j ↦ lipshitz_sarkar_reidemeister_stable_equiv hR j,
    fun o {j} hj ↦ ?_, fun o {i j} hij ↦ ?_,
    TauCeti.OrientedPDCode.not_reidemeisterEquiv_rightHandedTrefoilPDCode_unknot false,
    TauCeti.OrientedPDCode.not_reidemeisterEquiv_rightHandedTrefoilPDCode_mirror⟩
  · obtain ⟨eSpec⟩ := reducedCohomology_khovanovSpectrum_iso (OrientedLinkDiagram.unknot o) 0 j ℤ
    let eUnk := (TauCeti.OrientedPDCode.khovanovComplexHomologyUnknotIso ℤ o
      (OrientedLinkDiagram.unknot o).isPlanar hj).toLinearEquiv.toAddEquiv
    exact ⟨eSpec.trans ((khovanovCohomologyIntEquiv (OrientedLinkDiagram.unknot o) 0 j).trans eUnk)⟩
  · obtain ⟨eSpec⟩ := reducedCohomology_khovanovSpectrum_iso (OrientedLinkDiagram.unknot o) i j ℤ
    have hz := TauCeti.OrientedPDCode.isZero_homology_khovanovComplex_unknot ℤ o
      (OrientedLinkDiagram.unknot o).isPlanar hij
    have hsub : Subsingleton ((OrientedLinkDiagram.unknot o).code.khovanovHomology
        (OrientedLinkDiagram.unknot o).isPlanar ℤ i j) :=
      ModuleCat.isZero_iff_subsingleton.mp hz
    exact (eSpec.trans (khovanovCohomologyIntEquiv
      (OrientedLinkDiagram.unknot o) i j)).toEquiv.subsingleton

/-- Space-level contravariant pullback `H̃^{i + m}(E₂_m; G) ⟶ H̃^{i + m}(E₁_m; G)`. -/
def levelReducedCohomologyMap {E₁ E₂ : PaperLib.TopSequentialSpectrum.{0}} (f : E₁ ⟶ E₂)
    (i : ℤ) (m : ℕ) (G : Type u) [AddCommGroup G] :
    levelReducedCohomologyObj E₂ i m G ⟶ levelReducedCohomologyObj E₁ i m G :=
  if hneg : i + (m : ℤ) < 0 then 0
  else
    let d := (i + (m : ℤ)).toNat
    (levelReducedCohomologyPosIso E₂ i m G hneg rfl).hom ≫
      TopCat.reducedSingularCohomologyMap
        (R := ModuleCat.of ℤ (ULift.{u} ℤ)) (k := ℤ) (M := ModuleCat.of ℤ G)
        (TopCat.ofHom (f.app m).toContinuousMap) d ≫
      (levelReducedCohomologyPosIso E₁ i m G hneg rfl).inv

lemma levelReducedCohomologyMap_pos {E₁ E₂ : PaperLib.TopSequentialSpectrum.{0}} (f : E₁ ⟶ E₂)
    (i : ℤ) (m : ℕ) (G : Type u) [AddCommGroup G] {d : ℕ} (hneg : ¬ i + (m : ℤ) < 0)
    (hd : (i + (m : ℤ)).toNat = d) :
    levelReducedCohomologyMap f i m G ≫ (levelReducedCohomologyPosIso E₁ i m G hneg hd).hom =
      (levelReducedCohomologyPosIso E₂ i m G hneg hd).hom ≫
        TopCat.reducedSingularCohomologyMap
          (R := ModuleCat.of ℤ (ULift.{u} ℤ)) (k := ℤ) (M := ModuleCat.of ℤ G)
          (TopCat.ofHom (f.app m).toContinuousMap) d := by
  subst hd
  simp [levelReducedCohomologyMap, hneg]

/-- Contravariant pullback map `f^* : H̃^i(E₂; G) →+ H̃^i(E₁; G)` along `f : E₁ ⟶ E₂`. -/
def reducedCohomologyMap {E₁ E₂ : PaperLib.TopSequentialSpectrum.{0}} (f : E₁ ⟶ E₂) (i : ℤ)
    (G : Type u) [AddCommGroup G] :
    reducedCohomology E₂ i G →+ reducedCohomology E₁ i G where
  toFun α :=
    { val := fun m ↦ (levelReducedCohomologyMap f i m G).hom (α.1 m)
      property := fun m ↦ by
        dsimp only
        by_cases hneg : i + (m : ℤ) < 0
        · have := subsingleton_levelReducedCohomologyObj_of_neg E₁ hneg G
          exact Subsingleton.elim _ _
        · have hneg1 : ¬ (i + ((m + 1 : ℕ) : ℤ) < 0) := by omega
          let d := (i + (m : ℤ)).toNat
          have hdeg : (i + ((m + 1 : ℕ) : ℤ)).toNat = d + 1 := by omega
          have hcomm_susp : (spectrumSuspMap E₂ m).comp
              (TauCeti.TopologicalSuspension.map (f.app m).toContinuousMap) =
              (f.app (m + 1)).toContinuousMap.comp (spectrumSuspMap E₁ m) :=
            TauCeti.TopologicalSuspension.hom_ext
              (by
                simp only [ContinuousMap.comp_apply, TauCeti.TopologicalSuspension.map_north,
                  spectrumSuspMap, TauCeti.TopologicalSuspension.lift_north]
                exact (f.app (m + 1)).map_basepoint.symm)
              (by
                simp only [ContinuousMap.comp_apply, TauCeti.TopologicalSuspension.map_south,
                  spectrumSuspMap, TauCeti.TopologicalSuspension.lift_south]
                exact (f.app (m + 1)).map_basepoint.symm)
              (fun p ↦ by
                let evLoop (γ : Path (E₂.level (m + 1)).basepoint (E₂.level (m + 1)).basepoint) :
                    (E₂.level (m + 1)).carrier := γ p.1
                have hpt := congrArg (fun φ : E₁.level m ⟶
                  PaperLib.BasedTopologicalSpace.loopFunctor.obj (E₂.level (m + 1)) ↦
                    evLoop (φ.toContinuousMap p.2)) (f.comm m)
                dsimp only [evLoop] at hpt
                rw [TauCeti.BasedTopologicalSpace.comp_eq_hom_comp,
                  TauCeti.BasedTopologicalSpace.comp_eq_hom_comp,
                  TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp,
                  TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp] at hpt
                simp only [ContinuousMap.comp_apply] at hpt
                have hlp := TauCeti.BasedTopologicalSpace.Hom.loopSpace_apply'
                  (f.app (m + 1)) ((E₁.adjointStructureMap m).toContinuousMap p.2) p.1
                simp only [ContinuousMap.comp_apply, TauCeti.TopologicalSuspension.map_mkSusp,
                  spectrumSuspMap, TauCeti.TopologicalSuspension.lift_mkSusp]
                exact hpt.symm.trans hlp)
          have hnat1 : TopCat.reducedSingularCohomologyMap
              (R := ModuleCat.of ℤ (ULift.{u} ℤ)) (k := ℤ) (M := ModuleCat.of ℤ G)
              (TopCat.ofHom (f.app (m + 1)).toContinuousMap) (d + 1) ≫
                TopCat.reducedSingularCohomologyMap
                  (TopCat.ofHom (spectrumSuspMap E₁ m)) (d + 1) =
              TopCat.reducedSingularCohomologyMap (TopCat.ofHom (spectrumSuspMap E₂ m)) (d + 1) ≫
                TopCat.reducedSingularCohomologyMap
                  (TopCat.ofHom (TauCeti.TopologicalSuspension.map (f.app m).toContinuousMap))
                  (d + 1) := by
            rw [← TopCat.reducedSingularCohomologyMap_comp,
              ← TopCat.reducedSingularCohomologyMap_comp]
            congr 1
            exact TopCat.ext fun z ↦ DFunLike.congr_fun hcomm_susp.symm z
          have hnat2 := TauCeti.topologicalSuspensionReducedCohomologyIso_hom_naturality
            (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ G) (f.app m).toContinuousMap d
          let iso₁ := TauCeti.topologicalSuspensionReducedCohomologyIso
            (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ G) (E₁.level m).carrier d
          let iso₂ := TauCeti.topologicalSuspensionReducedCohomologyIso
            (ModuleCat.of ℤ (ULift.{u} ℤ)) ℤ (ModuleCat.of ℤ G) (E₂.level m).carrier d
          have hnat_inv : TopCat.reducedSingularCohomologyMap
              (R := ModuleCat.of ℤ (ULift.{u} ℤ)) (k := ℤ) (M := ModuleCat.of ℤ G)
              (TopCat.ofHom (TauCeti.TopologicalSuspension.map (f.app m).toContinuousMap)) (d + 1) ≫
                iso₁.inv =
              iso₂.inv ≫ TopCat.reducedSingularCohomologyMap
                (TopCat.ofHom (f.app m).toContinuousMap) d := by
            rw [← cancel_epi iso₂.hom, ← Category.assoc, hnat2, Category.assoc, iso₁.hom_inv_id,
              Category.comp_id, iso₂.hom_inv_id_assoc]
          have hmor : levelReducedCohomologyMap f i (m + 1) G ≫ spectrumCohomologyBonding E₁ i m G =
              spectrumCohomologyBonding E₂ i m G ≫ levelReducedCohomologyMap f i m G := by
            rw [← cancel_mono (levelReducedCohomologyPosIso E₁ i m G hneg rfl).hom]
            unfold spectrumCohomologyBonding
            simp only [hneg, ↓reduceDIte, Category.assoc, Iso.inv_hom_id, Category.comp_id]
            rw [← Category.assoc (levelReducedCohomologyMap f i (m + 1) G),
              levelReducedCohomologyMap_pos f i (m + 1) G hneg1 hdeg,
              levelReducedCohomologyMap_pos f i m G hneg rfl]
            simp only [Category.assoc]
            rw [← Category.assoc (TopCat.reducedSingularCohomologyMap
                (TopCat.ofHom (f.app (m + 1)).toContinuousMap) (d + 1)),
              hnat1, Category.assoc, hnat_inv]
            simp only [d, iso₂, Iso.inv_hom_id_assoc]
          rw [← α.2 m]
          exact congrArg (fun φ : levelReducedCohomologyObj E₂ i (m + 1) G ⟶
            levelReducedCohomologyObj E₁ i m G ↦ φ.hom (α.1 (m + 1))) hmor }
  map_zero' := Subtype.ext <| funext fun m ↦ map_zero (levelReducedCohomologyMap f i m G).hom
  map_add' x y := Subtype.ext <| funext fun m ↦
    map_add (levelReducedCohomologyMap f i m G).hom (x.1 m) (y.1 m)

/-- Degree-equality transport isomorphism on `reducedCohomology`. -/
def reducedCohomologyCongr (E : PaperLib.TopSequentialSpectrum.{0}) {i₁ i₂ : ℤ} (h : i₁ = i₂)
    (G : Type u) [AddCommGroup G] :
    reducedCohomology E i₁ G ≃+ reducedCohomology E i₂ G :=
  h ▸ AddEquiv.refl _

end PaperLib.KhovanovHomotopy

end

end

public section

noncomputable section

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Finset HomologicalComplex
open scoped unitInterval Topology CategoryTheory.MonoidalCategory

namespace PaperLib.KhovanovHomotopy

/-- Quotient gluing relation on `Unit ⊕ ((Fin m → I) × X)` defining the `m`-th space
`S^m ∧ X_+ = (I^m × X) / (∂I^m × X)` of the unreduced suspension spectrum `Σ^∞_+ X`. -/
inductive SuspPlusRel (X : TopCat.{0}) (m : ℕ) :
    Unit ⊕ ((Fin m → unitInterval) × X) → Unit ⊕ ((Fin m → unitInterval) × X) → Prop
  | boundary (v : Fin m → unitInterval) (x : X) (i : Fin m) (hi : v i = 0 ∨ v i = 1) :
      SuspPlusRel X m (.inr (v, x)) (.inl ())

/-- Level-`m` pointed space `S^m ∧ X_+` of the unreduced suspension spectrum `Σ^∞_+ X`. -/
@[expose] def suspPlusLevel (X : TopCat.{0}) (m : ℕ) : TauCeti.BasedTopologicalSpace.{0} where
  carrier := Quot (SuspPlusRel X m)
  basepoint := Quot.mk _ (.inl ())

private def rawSuspPlusLoop (X : TopCat.{0}) (m : ℕ) :
    Unit ⊕ ((Fin m → unitInterval) × X) →
      Path (Quot.mk (SuspPlusRel X (m + 1)) (.inl ()))
        (Quot.mk (SuspPlusRel X (m + 1)) (.inl ()))
  | .inl () => Path.refl _
  | .inr (v, x) =>
    { toFun := fun t ↦
        Quot.mk (SuspPlusRel X (m + 1)) (.inr (@Fin.cons m (fun _ ↦ unitInterval) t v, x))
      continuous_toFun := by
        refine continuous_quot_mk.comp (continuous_inr.comp
          ((continuous_pi fun i ↦ ?_).prodMk continuous_const))
        exact @Fin.cases m (fun j ↦ Continuous fun t : unitInterval ↦
          @Fin.cons m (fun _ ↦ unitInterval) t v j) continuous_id (fun _ ↦ continuous_const) i
      source' := Quot.sound (SuspPlusRel.boundary _ x 0 (Or.inl rfl))
      target' := Quot.sound (SuspPlusRel.boundary _ x 0 (Or.inr rfl)) }

private lemma continuous_rawSuspPlusLoop (X : TopCat.{0}) (m : ℕ) :
    Continuous (rawSuspPlusLoop X m) := by
  refine continuous_sum_dom.mpr ⟨continuous_const, Path.continuous_uncurry_iff.mp ?_⟩
  change Continuous fun p : ((Fin m → unitInterval) × X) × unitInterval ↦
    Quot.mk (SuspPlusRel X (m + 1)) (.inr (@Fin.cons m (fun _ ↦ unitInterval) p.2 p.1.1, p.1.2))
  refine continuous_quot_mk.comp (continuous_inr.comp ((continuous_pi fun i ↦ ?_).prodMk
    (continuous_snd.comp continuous_fst)))
  exact @Fin.cases m
    (fun j ↦ Continuous fun p : ((Fin m → unitInterval) × X) × unitInterval ↦
      @Fin.cons m (fun _ ↦ unitInterval) p.2 p.1.1 j)
    continuous_snd (fun r ↦ (continuous_apply r).comp (continuous_fst.comp continuous_fst)) i

/-- **Unreduced Suspension Spectrum** `Σ^∞_+ X` in `PaperLib.TopSequentialSpectrum.{0}`, with
level-`m` pointed space `S^m ∧ X_+ = (I^m × X) / (∂I^m × X)` and standard suspension adjoint maps.
-/
def unreducedSuspSpectrum (X : TopCat.{0}) : PaperLib.TopSequentialSpectrum.{0} where
  level m := suspPlusLevel X m
  adjointStructureMap m :=
    { toContinuousMap :=
        { toFun := Quot.lift (rawSuspPlusLoop X m) (by
            intro a b hab
            cases hab with
            | boundary v x i hi =>
              apply Path.ext; ext t
              exact Quot.sound (SuspPlusRel.boundary
                (@Fin.cons m (fun _ ↦ unitInterval) t v) x i.succ hi))
          continuous_toFun := continuous_quot_lift _ (continuous_rawSuspPlusLoop X m) }
      map_basepoint := rfl }

/-- Level `m` of `unreducedSuspSpectrum X` is `suspPlusLevel X m`. -/
@[simp]
lemma unreducedSuspSpectrum_level (X : TopCat.{0}) (m : ℕ) :
    (unreducedSuspSpectrum X).level m = suspPlusLevel X m := by
  rfl

/-- Non-degeneracy of level `0` of `unreducedSuspSpectrum X`: every point `x : X` maps to a
non-basepoint class in `suspPlusLevel X 0`. -/
theorem unreducedSuspSpectrum_level_zero_ne_basepoint (X : TopCat.{0}) (x : X) :
    Quot.mk (SuspPlusRel X 0) (.inr (Fin.elim0, x)) ≠ (suspPlusLevel X 0).basepoint := by
  intro h
  let f : Unit ⊕ ((Fin 0 → unitInterval) × X) → Bool
    | .inl () => false
    | .inr _ => true
  have hdesc : Quot.lift f (fun _ _ hab ↦ by cases hab with | boundary _ _ i _ => exact Fin.elim0 i)
      (Quot.mk (SuspPlusRel X 0) (.inr (Fin.elim0, x))) =
      Quot.lift f (fun _ _ hab ↦ by cases hab with | boundary _ _ i _ => exact Fin.elim0 i)
        ((suspPlusLevel X 0).basepoint) := congrArg _ h
  exact Bool.noConfusion hdesc

private def suspPlusIncl (X : TopCat.{0}) :
    X ⟶ TopCat.of ((unreducedSuspSpectrum X).level 0).carrier :=
  TopCat.ofHom
    ⟨fun x ↦ Quot.mk (SuspPlusRel X 0) (.inr (Fin.elim0, x)),
      continuous_quot_mk.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))⟩

private def suspPlusBase (X : TopCat.{0}) :
    X ⟶ TopCat.of ((unreducedSuspSpectrum X).level 0).carrier :=
  TopCat.ofHom (ContinuousMap.const X ((unreducedSuspSpectrum X).level 0).basepoint)

private def evalSuspPlusLevelZeroMap (X : TopCat.{0}) :
    (d : ℕ) →
      (TopCat.of ((unreducedSuspSpectrum X).level 0).carrier).reducedSingularCohomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ZMod 2)) d ⟶
      X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ZMod 2)) d
  | 0 =>
    cokernel.desc
      ((TopCat.of ((unreducedSuspSpectrum X).level 0).carrier).singularCohomology₀η
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ZMod 2)))
      (TopCat.singularCohomologyMap (suspPlusIncl X) 0 -
        TopCat.singularCohomologyMap (suspPlusBase X) 0)
      (by
        rw [Preadditive.comp_sub, TopCat.singularCohomology₀η_naturality,
          TopCat.singularCohomology₀η_naturality, sub_self])
  | n + 1 => TopCat.singularCohomologyMap (suspPlusIncl X) (n + 1)

/-- Canonical comparison homomorphism `H̃^d(Σ^∞_+ X; 𝔽₂) →+ H^d(X; 𝔽₂)` evaluating a spectrum
cohomology class at level `0` and pulling back along `X ↪ X_+` (subtracting the basepoint value in
degree `0`). -/
def evalSuspPlus (X : TopCat.{0}) (d : ℕ) :
    reducedCohomology (unreducedSuspSpectrum X) (d : ℤ) (ZMod 2) →+
      (X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ZMod 2)) d : Type) :=
  { toFun := fun α ↦
      (evalSuspPlusLevelZeroMap X d).hom
        ((levelReducedCohomologyPosIso (unreducedSuspSpectrum X) (d : ℤ) 0 (ZMod 2)
          (by omega) (by omega)).hom.hom (α.1 0))
    map_zero' := by simp
    map_add' := fun x y ↦ by simp }

private def uliftIntDiag :
    ModuleCat.of ℤ (ULift.{0} ℤ) ⟶
      ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ) :=
  ModuleCat.ofHom <| AddMonoidHom.toIntLinearMap
    { toFun := fun z ↦ z.down • ((ULift.up (1 : ℤ)) ⊗ₜ[ℤ] (ULift.up (1 : ℤ)))
      map_zero' := zero_smul ℤ _
      map_add' := fun x y ↦ add_smul x.down y.down _ }

private def zmodTwoMul :
    ModuleCat.of ℤ (ZMod 2) ⊗ ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom (TensorProduct.lift (LinearMap.mul ℤ (ZMod 2)))

/-- Singular mod-`2` cup product `H^p(X; 𝔽₂) × H^q(X; 𝔽₂) → H^n(X; 𝔽₂)` induced by
`TopCat.singularCup` with `R = ULift ℤ` and `M = ZMod 2`. -/
def modTwoCup (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n)
    (a : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ZMod 2)) p)
    (b : X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ZMod 2)) q) :
    X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ZMod 2)) n :=
  let _ : MonoidalLinear ℤ (ModuleCat.{0} ℤ) := MonoidalPreadditive.monoidalLinearInt
  X.singularCup ℤ uliftIntDiag zmodTwoMul p q n h a b

private def zmodTwoToFourFun (x : ZMod 2) : ZMod 4 := (2 * x.val : ℕ)

private def zmodFourToTwoFun (x : ZMod 4) : ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) x

private def zmodTwoToFour : ModuleCat.of ℤ (ZMod 2) ⟶ ModuleCat.of ℤ (ZMod 4) :=
  ModuleCat.ofHom <| AddMonoidHom.toIntLinearMap
    { toFun := zmodTwoToFourFun
      map_zero' := by decide
      map_add' := fun x y ↦ by fin_cases x <;> fin_cases y <;> decide }

private def zmodFourToTwo : ModuleCat.of ℤ (ZMod 4) ⟶ ModuleCat.of ℤ (ZMod 2) :=
  ModuleCat.ofHom <| AddMonoidHom.toIntLinearMap
    { toFun := zmodFourToTwoFun
      map_zero' := by decide
      map_add' := fun x y ↦ by fin_cases x <;> fin_cases y <;> decide }

private def bocksteinCoeffShortComplex : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk zmodTwoToFour zmodFourToTwo <|
    ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      change zmodFourToTwoFun (zmodTwoToFourFun x) = 0
      fin_cases x <;> decide

private lemma shortExact_bocksteinCoeffShortComplex : bocksteinCoeffShortComplex.ShortExact where
  exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro (x : ZMod 4) hx
    change zmodFourToTwoFun x = 0 at hx
    fin_cases x
    · exact ⟨(0 : ZMod 2), by change zmodTwoToFourFun 0 = 0; decide⟩
    · exact absurd hx (by decide)
    · exact ⟨(1 : ZMod 2), by change zmodTwoToFourFun 1 = 2; decide⟩
    · exact absurd hx (by decide)
  mono_f := by
    rw [ModuleCat.mono_iff_injective]
    intro (x : ZMod 2) (y : ZMod 2) h
    change zmodTwoToFourFun x = zmodTwoToFourFun y at h
    fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h (by decide)
  epi_g := by
    rw [ModuleCat.epi_iff_surjective]
    intro (y : ZMod 2)
    fin_cases y
    · exact ⟨(0 : ZMod 4), by change zmodFourToTwoFun 0 = 0; decide⟩
    · exact ⟨(1 : ZMod 4), by change zmodFourToTwoFun 1 = 1; decide⟩

private lemma projective_uliftInt : Projective (ModuleCat.of ℤ (ULift.{0} ℤ)) where
  factors {E Y} f e _ := by
    have hsurj : Function.Surjective e.hom := (ModuleCat.epi_iff_surjective e).mp ‹Epi e›
    obtain ⟨x₀, hx₀⟩ := hsurj (f.hom (ULift.up 1))
    let uliftDown : ULift.{0} ℤ →ₗ[ℤ] ℤ :=
      { toFun := ULift.down
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let gLin : ULift.{0} ℤ →ₗ[ℤ] E := (LinearMap.toSpanSingleton ℤ E x₀).comp uliftDown
    refine ⟨ModuleCat.ofHom gLin, ModuleCat.hom_ext <| LinearMap.ext fun z ↦ ?_⟩
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, gLin, uliftDown,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.toSpanSingleton_apply]
    rw [LinearMap.map_smul, hx₀, ← LinearMap.map_smul]
    congr 1
    ext
    exact mul_one z.down

private lemma projective_singularChainX (X : TopCat.{0}) (i : ℕ) :
    Projective (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).X i) := by
  have : Projective (ModuleCat.of ℤ (ULift.{0} ℤ)) := projective_uliftInt
  change Projective
    (∐ fun _ : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk i)) ↦
      ModuleCat.of ℤ (ULift.{0} ℤ))
  refine ⟨fun {E Y} f e _ ↦ ?_⟩
  let fam : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk i)) → ModuleCat.{0} ℤ :=
    fun _ ↦ ModuleCat.of ℤ (ULift.{0} ℤ)
  let g : (s : (TopCat.toSSet.obj X).obj (Opposite.op (SimplexCategory.mk i))) →
      fam s ⟶ E :=
    fun s ↦ Projective.factorThru (Sigma.ι fam s ≫ f) e
  refine ⟨Sigma.desc g, Sigma.hom_ext _ _ fun s ↦ ?_⟩
  rw [← Category.assoc, Sigma.ι_comp_desc]
  exact Projective.factorThru_comp (Sigma.ι fam s ≫ f) e

/-- Singular mod-`2` Bockstein connecting homomorphism `β : H^d(X; 𝔽₂) ⟶ H^{d + 1}(X; 𝔽₂)`
associated to the short exact coefficient sequence `0 → ℤ/2 → ℤ/4 → ℤ/2 → 0`. -/
def singularBockstein (X : TopCat.{0}) (d : ℕ) :
    X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ZMod 2)) d ⟶
      X.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ZMod 2)) (d + 1) :=
  let _ : ∀ i, Projective
      (((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).X i) :=
    projective_singularChainX X
  have hSE := ChainComplex.shortExact_map_linearYonedaObjFunctor
    ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)))
    (k := ℤ) shortExact_bocksteinCoeffShortComplex
  hSE.δ d (d + 1) rfl

/-- Space-level Steenrod compatibility on unreduced suspension spectra `Σ^∞_+ X`: bijectivity of
`evalSuspPlus`, cup-square normalization `Sq^p(x) = x ⌣ x`, instability `Sq^k(x) = 0` for
`k > |x|`, and the Cartan formula `Sq^k(x ⌣ y) = ∑_{r=0}^k Sq^r(x) ⌣ Sq^{k - r}(y)`. -/
@[expose] def IsSpaceSteenrodCompatible
    (sqOp : ∀ (E : PaperLib.TopSequentialSpectrum.{0}) (i : ℤ) (k : ℕ),
      reducedCohomology E i (ZMod 2) →+ reducedCohomology E (i + k) (ZMod 2)) : Prop :=
  (∀ (X : TopCat.{0}) (d : ℕ), Function.Bijective (evalSuspPlus X d)) ∧
  (∀ (X : TopCat.{0}) (p : ℕ) (α : reducedCohomology (unreducedSuspSpectrum X) p (ZMod 2)),
    evalSuspPlus X (p + p)
        (reducedCohomologyCongr (unreducedSuspSpectrum X) (by push_cast; ring) (ZMod 2)
          (sqOp (unreducedSuspSpectrum X) p p α)) =
      modTwoCup X p p (p + p) rfl (evalSuspPlus X p α) (evalSuspPlus X p α)) ∧
  (∀ (X : TopCat.{0}) (p k : ℕ), p < k →
    ∀ α : reducedCohomology (unreducedSuspSpectrum X) p (ZMod 2),
      sqOp (unreducedSuspSpectrum X) p k α = 0) ∧
  (∀ (X : TopCat.{0}) (p q k : ℕ)
    (α : reducedCohomology (unreducedSuspSpectrum X) p (ZMod 2))
    (β : reducedCohomology (unreducedSuspSpectrum X) q (ZMod 2))
    (γ : reducedCohomology (unreducedSuspSpectrum X) (p + q : ℕ) (ZMod 2)),
    evalSuspPlus X (p + q) γ =
        modTwoCup X p q (p + q) rfl (evalSuspPlus X p α) (evalSuspPlus X q β) →
      evalSuspPlus X (p + q + k)
          (reducedCohomologyCongr (unreducedSuspSpectrum X) (by push_cast; ring) (ZMod 2)
            (sqOp (unreducedSuspSpectrum X) (p + q : ℕ) k γ)) =
        ∑ r : Fin (k + 1),
          modTwoCup X (p + r.1) (q + (k - r.1)) (p + q + k) (by omega)
            (evalSuspPlus X (p + r.1)
              (reducedCohomologyCongr (unreducedSuspSpectrum X) (by push_cast; ring) (ZMod 2)
                (sqOp (unreducedSuspSpectrum X) p r.1 α)))
            (evalSuspPlus X (q + (k - r.1))
              (reducedCohomologyCongr (unreducedSuspSpectrum X) (by push_cast; ring) (ZMod 2)
                (sqOp (unreducedSuspSpectrum X) q (k - r.1) β))))

/-- Specification predicate for the canonical natural system of stable mod-`2` Steenrod operations
`Sq^k` on `reducedCohomology E * (ZMod 2)` across `PaperLib.TopSequentialSpectrum.{0}`:
1. `Sq^0 = id`;
2. Naturality under spectrum morphisms;
3. Stable `π_*`-equivalence invariance on `H̃^*(-; 𝔽₂)`;
4. Full Adem relations for `0 < a < 2 b`;
5. Levelwise Bockstein identification `Sq^1 = β` in positive degrees;
6. Space-level compatibility on `Σ^∞_+ X` (cup-square, instability, and Cartan formula);
7. Nontrivial action of `Sq^2` on Khovanov spectra. -/
@[expose] def IsStableSpectrumSteenrodSystem
    (sqOp : ∀ (E : PaperLib.TopSequentialSpectrum.{0}) (i : ℤ) (k : ℕ),
      reducedCohomology E i (ZMod 2) →+ reducedCohomology E (i + k) (ZMod 2)) : Prop :=
  (∀ (E : PaperLib.TopSequentialSpectrum.{0}) (i : ℤ),
    sqOp E i 0 = (reducedCohomologyCongr E (by simp) (ZMod 2)).toAddMonoidHom) ∧
  (∀ {E₁ E₂ : PaperLib.TopSequentialSpectrum.{0}} (f : E₁ ⟶ E₂) (i : ℤ) (k : ℕ)
    (α : reducedCohomology E₂ i (ZMod 2)),
    reducedCohomologyMap f (i + k) (ZMod 2) (sqOp E₂ i k α) =
      sqOp E₁ i k (reducedCohomologyMap f i (ZMod 2) α)) ∧
  (∀ {E₁ E₂ : PaperLib.TopSequentialSpectrum.{0}} (f : E₁ ⟶ E₂),
    PaperLib.TopSequentialSpectrum.stablePiEquivalences f →
      ∀ i : ℤ, Function.Bijective (reducedCohomologyMap f i (ZMod 2))) ∧
  (∀ (E : PaperLib.TopSequentialSpectrum.{0}) (i : ℤ) (a b : ℕ) (ha : 0 < a) (hab : a < 2 * b)
    (α : reducedCohomology E i (ZMod 2)),
    sqOp E (i + b) a (sqOp E i b α) =
      ∑ j : Fin (a / 2 + 1),
        if (b - 1 - j.1).choose (a - 2 * j.1) % 2 = 1 then
          reducedCohomologyCongr E (by omega) (ZMod 2)
            (sqOp E (i + j.1) (a + b - j.1) (sqOp E i j.1 α))
        else 0) ∧
  (∀ (E : PaperLib.TopSequentialSpectrum.{0}) (i : ℤ) (α : reducedCohomology E i (ZMod 2))
    (m d : ℕ) (hd : i + (m : ℤ) = ((d + 1 : ℕ) : ℤ)),
    (levelReducedCohomologyPosIso E (i + 1) m (ZMod 2) (by omega)
        (by omega : (i + 1 + (m : ℤ)).toNat = d + 2)).hom.hom ((sqOp E i 1 α).1 m) =
      (singularBockstein (TopCat.of (E.level m).carrier) (d + 1)).hom
        ((levelReducedCohomologyPosIso E i m (ZMod 2) (by omega)
          (by omega : (i + (m : ℤ)).toNat = d + 1)).hom.hom (α.1 m))) ∧
  IsSpaceSteenrodCompatible sqOp ∧
  (∃ (D : OrientedLinkDiagram) (i j : ℤ), sqOp (khovanovSpectrum D j) i 2 ≠ 0)

/-- **Stable Mod-`2` Steenrod Operations & Lipshitz–Sarkar–Seed `Sq^2` Megatheorem** (Steenrod and
Epstein, *Cohomology Operations*, Princeton 1962, Ch. I, §2; Lipshitz and Sarkar, *J. Amer. Math.
Soc.* 27, 2014, §9; Lipshitz and Sarkar, *J. Topol.* 7 (2014), no. 3, 817–848
(doi:10.1112/jtopol/jtu005), Thm. 1.1): there exists a natural system of stable mod-`2` Steenrod
operations `Sq^k` on `reducedCohomology E * (ZMod 2)` commuting with spectrum morphisms and stable
equivalences, satisfying `Sq^0 = id`, full Adem relations, Bockstein identification of `Sq^1`,
space-level cup-square/instability/Cartan axioms on `Σ^∞_+ X`, and acting nontrivially via
`Sq^2 ≠ 0` on Khovanov stable homotopy types. -/
megatheorem lipshitz_sarkar_stable_steenrod_system :
    ∃ (sqOp : ∀ (E : PaperLib.TopSequentialSpectrum.{0}) (i : ℤ) (k : ℕ),
      reducedCohomology E i (ZMod 2) →+ reducedCohomology E (i + k) (ZMod 2)),
      IsStableSpectrumSteenrodSystem sqOp

/-- Canonical stable mod-`2` Steenrod square `Sq^k : H̃^i(E; 𝔽₂) →+ H̃^{i + k}(E; 𝔽₂)` on
`PaperLib.TopSequentialSpectrum.{0}`. -/
@[megatheorem_corollary]
def spectrumSteenrodSq (E : PaperLib.TopSequentialSpectrum.{0}) (i : ℤ) (k : ℕ) :
    reducedCohomology E i (ZMod 2) →+ reducedCohomology E (i + k) (ZMod 2) :=
  lipshitz_sarkar_stable_steenrod_system.choose E i k

/-- Adem relation consequence `Sq^1 ∘ Sq^1 = 0` on `reducedCohomology E * (ZMod 2)`. -/
@[megatheorem_corollary]
theorem spectrumSteenrodSq_one_comp_one (E : PaperLib.TopSequentialSpectrum.{0}) (i : ℤ) :
    (spectrumSteenrodSq E (i + 1) 1).comp (spectrumSteenrodSq E i 1) = 0 := by
  have hSys : IsStableSpectrumSteenrodSystem spectrumSteenrodSq :=
    lipshitz_sarkar_stable_steenrod_system.choose_spec
  refine AddMonoidHom.ext fun α ↦ ?_
  have hAdem := hSys.2.2.2.1 E i 1 1 (by decide) (by decide) α
  simpa [Fin.sum_univ_one] using hAdem

/-- Adem relation consequence `Sq^1 ∘ Sq^2 = Sq^3` on `reducedCohomology E * (ZMod 2)`. -/
@[megatheorem_corollary]
theorem spectrumSteenrodSq_one_comp_two (E : PaperLib.TopSequentialSpectrum.{0}) (i : ℤ)
    (α : reducedCohomology E i (ZMod 2)) :
    spectrumSteenrodSq E (i + 2) 1 (spectrumSteenrodSq E i 2 α) =
      reducedCohomologyCongr E (by ring) (ZMod 2) (spectrumSteenrodSq E i 3 α) := by
  have hSys : IsStableSpectrumSteenrodSystem spectrumSteenrodSq :=
    lipshitz_sarkar_stable_steenrod_system.choose_spec
  have hAdem := hSys.2.2.2.1 E i 1 2 (by decide) (by decide) α
  have hSq0 : spectrumSteenrodSq E i 0 α =
      reducedCohomologyCongr E (by simp) (ZMod 2) α :=
    congrArg (fun f : reducedCohomology E i (ZMod 2) →+ reducedCohomology E (i + (0 : ℕ)) (ZMod 2) ↦
      f α) (hSys.1 E i)
  have hCast :
      ∀ {i' : ℤ} (hi : i' = i) (h1 : i' + (3 : ℕ) = i + 2 + 1) (h2 : i + (3 : ℕ) = i + 2 + 1),
        reducedCohomologyCongr E h1 (ZMod 2)
            (spectrumSteenrodSq E i' 3 (reducedCohomologyCongr E hi.symm (ZMod 2) α)) =
          reducedCohomologyCongr E h2 (ZMod 2) (spectrumSteenrodSq E i 3 α) := by
    intro i' hi h1 h2
    subst hi
    rfl
  rw [Fin.sum_univ_one] at hAdem
  dsimp only [Fin.val_zero] at hAdem
  have hch : (2 - 1 - 0).choose (1 - 2 * 0) % 2 = 1 := by decide
  simp only [hch, ↓reduceIte, hSq0] at hAdem
  exact hAdem.trans (hCast (by simp) _ _)

/-- **Mirror Spanier–Whitehead Duality and Mod-`2` Steenrod Invariance Theorem**
(`\label{thm:fnd-lss-main}`(iv)):
1. Mod-`2` reduced cohomology of `khovanovSpectrum D.mirror (-j)` in degree `i` is canonically dual
   to `reducedCohomology (khovanovSpectrum D j) (-i) (ZMod 2)`;
2. `spectrumSteenrodSq` satisfies `Sq^0 = id`, `Sq^1 ∘ Sq^1 = 0`, and Reidemeister link invariance;
3. `Sq^2` is nontrivial on Khovanov cohomology (`∃ D i j, Sq^2 ≠ 0`). -/
@[megatheorem_corollary]
theorem khovanovSpectrum_steenrod_and_mirror :
    (∀ (D : OrientedLinkDiagram) (i j : ℤ),
      Nonempty (reducedCohomology (khovanovSpectrum D.mirror (-j)) i (ZMod 2) ≃+
        (reducedCohomology (khovanovSpectrum D j) (-i) (ZMod 2) →+ ZMod 2))) ∧
    (∀ (E : PaperLib.TopSequentialSpectrum.{0}) (i : ℤ),
      spectrumSteenrodSq E i 0 =
        (reducedCohomologyCongr E (by simp) (ZMod 2)).toAddMonoidHom ∧
        (spectrumSteenrodSq E (i + 1) 1).comp (spectrumSteenrodSq E i 1) = 0) ∧
    (∀ {D₁ D₂ : OrientedLinkDiagram}, OrientedLinkDiagram.ReidemeisterEquiv D₁ D₂ → ∀ j : ℤ,
      ∃ e : ∀ i : ℤ,
        reducedCohomology (khovanovSpectrum D₁ j) i (ZMod 2) ≃+
          reducedCohomology (khovanovSpectrum D₂ j) i (ZMod 2),
        ∀ (i : ℤ) (k : ℕ) (α : reducedCohomology (khovanovSpectrum D₁ j) i (ZMod 2)),
          e (i + k) (spectrumSteenrodSq (khovanovSpectrum D₁ j) i k α) =
            spectrumSteenrodSq (khovanovSpectrum D₂ j) i k (e i α)) ∧
    (∃ (D : OrientedLinkDiagram) (i j : ℤ),
      spectrumSteenrodSq (khovanovSpectrum D j) i 2 ≠ 0) := by
  have hSys : IsStableSpectrumSteenrodSystem spectrumSteenrodSq :=
    lipshitz_sarkar_stable_steenrod_system.choose_spec
  refine ⟨fun D i j ↦ ?_, fun E i ↦ ⟨hSys.1 E i, spectrumSteenrodSq_one_comp_one E i⟩,
    fun {D₁ D₂} hR j ↦ ?_, hSys.2.2.2.2.2.2⟩
  · obtain ⟨eMir⟩ := reducedCohomology_khovanovSpectrum_iso D.mirror i (-j) (ZMod 2)
    obtain ⟨eOrig⟩ := reducedCohomology_khovanovSpectrum_iso D (-i) j (ZMod 2)
    let eR1 := khovanovCohomologyRingEquiv D.mirror i (-j) (ZMod 2)
    let eR2 := khovanovCohomologyRingEquiv D (-i) j (ZMod 2)
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let eDual := (D.code.khovanovMirrorDualEquivField D.isPlanar D.mirror.isPlanar
      (ZMod 2) i (-j)).toAddEquiv
    let zmod2LinToAdd {A : Type} [AddCommGroup A] [Module (ZMod 2) A] :
        (A →ₗ[ZMod 2] ZMod 2) ≃+ (A →+ ZMod 2) :=
      { toFun := LinearMap.toAddMonoidHom
        invFun := fun g ↦
          { toFun := g
            map_add' := g.map_add
            map_smul' := fun c a ↦ by
              fin_cases c
              · change g ((0 : ZMod 2) • a) = 0 * g a; simp
              · change g ((1 : ZMod 2) • a) = 1 * g a; simp }
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    let eOrig' : reducedCohomology (khovanovSpectrum D j) (-i) (ZMod 2) ≃+
        D.code.khovanovHomology D.isPlanar (ZMod 2) (-i) (- -j) :=
      (neg_neg j).symm ▸ (eOrig.trans eR2)
    let pullDual : (D.code.khovanovHomology D.isPlanar (ZMod 2) (-i) (- -j) →+ ZMod 2) ≃+
        (reducedCohomology (khovanovSpectrum D j) (-i) (ZMod 2) →+ ZMod 2) :=
      { toFun := fun φ ↦ φ.comp eOrig'.toAddMonoidHom
        invFun := fun ψ ↦ ψ.comp eOrig'.symm.toAddMonoidHom
        left_inv := fun φ ↦ by ext b; simp
        right_inv := fun ψ ↦ by ext a; simp
        map_add' := fun _ _ ↦ by ext a; rfl }
    exact ⟨eMir.trans (eR1.trans (eDual.trans (zmod2LinToAdd.trans pullDual)))⟩
  · obtain ⟨W, f₁, f₂, hf₁, hf₂⟩ := lipshitz_sarkar_reidemeister_stable_equiv hR j
    let e₁ (i : ℤ) : reducedCohomology (khovanovSpectrum D₁ j) i (ZMod 2) ≃+
        reducedCohomology W i (ZMod 2) :=
      AddEquiv.ofBijective (reducedCohomologyMap f₁ i (ZMod 2)) (hSys.2.2.1 f₁ hf₁ i)
    let e₂ (i : ℤ) : reducedCohomology (khovanovSpectrum D₂ j) i (ZMod 2) ≃+
        reducedCohomology W i (ZMod 2) :=
      AddEquiv.ofBijective (reducedCohomologyMap f₂ i (ZMod 2)) (hSys.2.2.1 f₂ hf₂ i)
    refine ⟨fun i ↦ (e₁ i).trans (e₂ i).symm, fun i k α ↦ ?_⟩
    apply (e₂ (i + k)).injective
    simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    have hn1 : e₁ (i + k) (spectrumSteenrodSq (khovanovSpectrum D₁ j) i k α) =
        spectrumSteenrodSq W i k (e₁ i α) := hSys.2.1 f₁ i k α
    have hn2 : e₂ (i + k) (spectrumSteenrodSq (khovanovSpectrum D₂ j) i k
        ((e₂ i).symm (e₁ i α))) =
        spectrumSteenrodSq W i k (e₂ i ((e₂ i).symm (e₁ i α))) :=
      hSys.2.1 f₂ i k ((e₂ i).symm (e₁ i α))
    rw [AddEquiv.apply_symm_apply] at hn2
    exact hn1.trans hn2.symm

/-- **Unconditional Unknot Spectrum Non-Degeneracy Witness**: for every orientation `o : Bool` and
every spectrum level `m ≥ 2`, `(khovanovSpectrum (OrientedLinkDiagram.unknot o) 1).level m` is
nontrivial (its unique `∅`-cell center is distinct from the basepoint). -/
theorem khovanovSpectrum_unknot_nondegenerate (o : Bool) (m : ℕ) (hm : 2 ≤ m) :
    let X := (khovanovSpectrum (OrientedLinkDiagram.unknot o) 1).level m
    ∃ p : X.carrier, p ≠ X.basepoint := by
  have hpos : (OrientedLinkDiagram.unknot o).code.positiveCrossingCount = 0 := by
    rw [TauCeti.OrientedPDCode.positiveCrossingCount_def]
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦ Fin.elim0 i)
  have hneg : (OrientedLinkDiagram.unknot o).code.negativeCrossingCount = 0 := by
    rw [TauCeti.OrientedPDCode.negativeCrossingCount_def]
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦ Fin.elim0 i)
  have hcard : Fintype.card
      ((OrientedLinkDiagram.unknot o).code.toPDCode.ResolvedCircle
        (TauCeti.PDCode.cubeState (∅ : Finset (Fin 0)))) = 1 := by
    change Fintype.card ((TauCeti.OrientedPDCode.unknot o).toPDCode.ResolvedCircle
      (TauCeti.PDCode.cubeState ∅)) = 1
    rw [TauCeti.PDCode.card_resolvedCircle_eq_crossinglessComponentCount,
      ← TauCeti.OrientedPDCode.card_crossinglessComponents,
      TauCeti.OrientedPDCode.crossinglessComponents_unknot, Multiset.card_singleton]
  have hdeg : TauCeti.Khovanov.labelingQuantumDegree
      ((OrientedLinkDiagram.unknot o).code.toPDCode.ResolvedCircle
        (TauCeti.PDCode.cubeState (∅ : Finset (Fin 0)))) (fun _ ↦ false) =
      bracketDeg (OrientedLinkDiagram.unknot o) 1 - #(∅ : Finset (Fin 0)) := by
    obtain ⟨c₀, hc₀⟩ := Fintype.card_eq_one_iff.1 hcard
    rw [TauCeti.Khovanov.labelingQuantumDegree_def,
      Fintype.sum_eq_single c₀ (fun c hc ↦ (hc (hc₀ c)).elim)]
    simp [bracketDeg, hpos, hneg]
  dsimp only [khovanovSpectrum]
  rw [hneg]
  exact boxRealizationSpectrum_zeroCube_nondegenerate
    (khovanovBurnsideFunctor (OrientedLinkDiagram.unknot o) 1) ⟨fun _ ↦ false, hdeg⟩ 0 m hm

example (m : ℕ) (hm : 5 ≤ m) :
    let X := (boxRealizationSpectrum (constBoolCubeFunctor 3) 0).level m
    ∃ p₁ p₂ : X.carrier, p₁ ≠ X.basepoint ∧ p₂ ≠ X.basepoint ∧ p₁ ≠ p₂ :=
  boxRealizationSpectrum_topCell_nontrivial_of_two (constBoolCubeFunctor 3)
    (constBoolCubeFunctor_isThreeCubeCoherent 3) (by decide : (false : Bool) ≠ true) 0 m (by omega)

end PaperLib.KhovanovHomotopy

end

end
