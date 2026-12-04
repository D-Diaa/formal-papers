/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.MetricComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Naturality
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
public import TauCeti.AlgebraicTopology.Singular.Reduced

import all TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.TotalComplexSymmetry
import Mathlib.Order.RelClasses
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.HomologicalComplex.QuasiIso
import TauCeti.Algebra.Homology.TotalComplex.Basic
import TauCeti.AlgebraicTopology.Cellular.Naturality
import TauCeti.AlgebraicTopology.Singular.Cech.Map
import TauCeti.AlgebraicTopology.Singular.Cech.OrderedQuasiIso
import TauCeti.AlgebraicTopology.Singular.Contractible

/-!
# The Natural Homological Nerve Theorem for Good Open Covers

This module proves the homological nerve theorem and its naturality under maps of covers for
acyclic (in particular, good/contractible) open covers over an arbitrary coefficient ring `R`.

Given an open cover `U : ι → TopologicalSpace.Opens X` of `X` by nonempty open sets whose nonempty
finite intersections `U_s = ⋂ i ∈ s, U i` have vanishing reduced singular homology with
`R`-coefficients (in particular, contractible), we construct a canonical isomorphism
`H_n(|openCoverNerve U hU|; R) ≅ H_n(X; R)` via the Čech–singular double complex zig-zag:
1. `TauCeti.cechTotalAugmentation` gives a quasi-isomorphism `Tot(C_*(U)) ⟶ C_*(X; R)`.
2. Degree-zero singular augmentation on each finite intersection induces a bicomplex morphism
   `C_*(U) ⟶ L` to the row-zero nerve bicomplex `L`, which is a columnwise quasi-isomorphism by
   acyclicity and AB4 exactness of coproducts in `ModuleCat R`, hence a quasi-isomorphism on total
   complexes by flipping and `HomologicalComplex₂.quasiIso_total_map_of_rows`.
3. `Tot(L)` is canonically isomorphic to `TauCeti.orderedSimplicialChainComplex`, whose homology
   identifies with the singular homology of the geometric realization via
   `TauCeti.orderedSimplicialHomologyIsoSingularHomology`.

Every arrow in the zig-zag is natural under continuous maps `f : X ⟶ Y` carrying `U i` into `V i`,
yielding exact naturality and order-free wrappers for `AbstractSimplicialComplex.nerve U hU` and
unions `⋃ i, U i` in an ambient space.

## Main declarations

- `AbstractSimplicialComplex.openCoverNerve`, `AbstractSimplicialComplex.openCoverNerveInclusion`:
  the nerve abstract simplicial complex of a family of nonempty open sets in `Opens X`.
- `AbstractSimplicialComplex.orderedSimplicialHomologyIsoSingularHomology_hom_naturality`:
  naturality of `TauCeti.orderedSimplicialHomologyIsoSingularHomology` under simplexwise strictly
  monotone simplicial maps.
- `AbstractSimplicialComplex.nerveHomologyIsoOfAcyclic`,
  `AbstractSimplicialComplex.nerveHomologyIsoOfAcyclic_hom_naturality`:
  the natural homological nerve theorem for acyclic open covers.
- `AbstractSimplicialComplex.nerveHomologyIso`,
  `AbstractSimplicialComplex.nerveHomologyIso_hom_naturality`:
  the natural homological nerve theorem for good (contractible-intersection) open covers.
- `AbstractSimplicialComplex.isIso_singularHomology_map_nerveInclusion_of_isIso`,
  `AbstractSimplicialComplex.isIso_singularHomology_map_nerveInclusion_of_homotopyEquiv`:
  functorial isomorphism criteria for nerve inclusions.
- `AbstractSimplicialComplex.nerveHomologyIsoUnion`,
  `AbstractSimplicialComplex.nerveHomologyIsoUnion_hom_naturality`,
  `AbstractSimplicialComplex.isZero_singularHomology_nerve_of_isZero_union`:
  order-free nerve theorem and naturality for `AbstractSimplicialComplex.nerve` and unions of good
  open families in an ambient space.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicTopology
open scoped Finset Simplicial

universe u

namespace AbstractSimplicialComplex

/-! ### Nerves of open covers -/

section NerveDefs

variable {X Y : TopCat.{u}} {ι : Type u}

private lemma opens_finset_inf_mono {U : ι → Opens X} {τ σ : Finset ι} (hτσ : τ ⊆ σ) :
    ((σ.inf U : Opens X) : Set X) ⊆ ((τ.inf U : Opens X) : Set X) :=
  Finset.inf_mono (f := U) hτσ

private lemma opens_finset_inf_mapsTo {U : ι → Opens X} {V : ι → Opens Y} {f : X ⟶ Y}
    (hf : ∀ i, Set.MapsTo f (U i) (V i)) (s : Finset ι) :
    Set.MapsTo f ((s.inf U : Opens X) : Set X) ((s.inf V : Opens Y) : Set Y) := fun x hx ↦ by
  rw [Opens.coe_finset_inf] at hx ⊢
  simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Function.comp_apply] at hx ⊢
  exact fun i hi ↦ hf i (hx i hi)

/-- The nerve of a family `U : ι → Opens X` of nonempty open subsets: a finite set `σ` of indices
is a face if and only if `σ` is nonempty and the intersection `⋂ i ∈ σ, U i` is nonempty. -/
def openCoverNerve (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty) :
    AbstractSimplicialComplex ι where
  faces := {σ | σ.Nonempty ∧ ((σ.inf U : Opens X) : Set X).Nonempty}
  isRelLowerSet_faces := fun _ ⟨hσ, hne⟩ ↦
    ⟨hσ, fun _ hτσ hτ ↦ ⟨hτ, hne.mono (opens_finset_inf_mono hτσ)⟩⟩
  singleton_mem i := ⟨Finset.singleton_nonempty i, by simpa using hU i⟩

/-- Definitional unfolding of `AbstractSimplicialComplex.openCoverNerve`. -/
theorem openCoverNerve_def (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty) :
    (openCoverNerve U hU).faces = {σ | σ.Nonempty ∧ ((σ.inf U : Opens X) : Set X).Nonempty} := by
  rfl

@[simp]
theorem mem_openCoverNerve {U : ι → Opens X} {hU : ∀ i, ((U i : Opens X) : Set X).Nonempty}
    {σ : Finset ι} :
    σ ∈ openCoverNerve U hU ↔ σ.Nonempty ∧ ((σ.inf U : Opens X) : Set X).Nonempty :=
  Iff.rfl

/-- A map of spaces carrying each `U i` into `V i` induces an inclusion of nerves. -/
theorem openCoverNerve_le (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (V : ι → Opens Y) (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty)
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    openCoverNerve U hU ≤ openCoverNerve V hV := fun σ hσ ↦
  let ⟨hneσ, x, hx⟩ := (mem_openCoverNerve (U := U) (hU := hU)).mp hσ
  (mem_openCoverNerve (U := V) (hU := hV)).mpr ⟨hneσ, f x, opens_finset_inf_mapsTo hf σ hx⟩

/-- The simplicial inclusion of nerves induced by a map of indexed open families. -/
def openCoverNerveInclusion [DecidableEq ι] (U : ι → Opens X)
    (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (V : ι → Opens Y) (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty)
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    PreAbstractSimplicialComplex.SimplicialMap
      (openCoverNerve U hU).toPreAbstractSimplicialComplex
      (openCoverNerve V hV).toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.inclusion (openCoverNerve_le U hU V hV f hf)

@[simp]
theorem coe_openCoverNerveInclusion [DecidableEq ι] (U : ι → Opens X)
    (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (V : ι → Opens Y) (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty)
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    ⇑(openCoverNerveInclusion U hU V hV f hf) = id :=
  PreAbstractSimplicialComplex.SimplicialMap.coe_inclusion _

end NerveDefs

/-! ### Naturality of ordered simplicial homology versus singular homology -/

section SimplicialNaturality

/-- **Naturality of ordered simplicial homology with singular homology.** For a simplicial map `g`
that is strictly increasing on every cell, `TauCeti.orderedSimplicialHomologyIsoSingularHomology`
intertwines the induced map on ordered simplicial homology with the singular homology map of
`g.realizationMap`. -/
@[reassoc]
theorem orderedSimplicialHomologyIsoSingularHomology_hom_naturality
    {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
    {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}
    (g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hg : ∀ n (c : RealizationCell K n), StrictMonoOn g (↑c.1.1 : Set ι))
    (R : Type u) [Ring R] (n : ℕ) :
    HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap R g) n ≫
        (TauCeti.orderedSimplicialHomologyIsoSingularHomology L R n).hom =
      (TauCeti.orderedSimplicialHomologyIsoSingularHomology K R n).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom g.realizationMap) := by
  let := realizationCWComplex K
  let := realizationCWComplex L
  have hcell :
      HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap R g) n ≫
          HomologicalComplex.homologyMap (TauCeti.cellularChainComplexRealizationIso L R).inv n =
        HomologicalComplex.homologyMap (TauCeti.cellularChainComplexRealizationIso K R).inv n ≫
          HomologicalComplex.homologyMap
            (TauCeti.cellularChainComplexMap (Set.univ : Set (Realization K))
              (Set.univ : Set (Realization L)) g.isCellular_realizationMap (ModuleCat.of R R))
            n := by
    rw [← cancel_epi (HomologicalComplex.homologyMap
        (TauCeti.cellularChainComplexRealizationIso K R).hom n),
      ← cancel_mono (HomologicalComplex.homologyMap
        (TauCeti.cellularChainComplexRealizationIso L R).hom n)]
    simp only [Category.assoc, ← HomologicalComplex.homologyMap_comp,
      g.cellularChainComplexRealizationIso_hom_naturality hg R, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hcw := TauCeti.cellularSingularHomologyIsoOfCWComplex_hom_naturality
    (Set.univ : Set (Realization K)) (Set.univ : Set (Realization L))
    g.isCellular_realizationMap (ModuleCat.of R R) n
  have huniv :
      (TopCat.ofHom (g.realizationMap.restrictPreimage Set.univ) :
          TopCat.of ↥(Set.univ : Set (Realization K)) ⟶
            TopCat.of ↥(Set.univ : Set (Realization L))) ≫
          (TopCat.isoOfHomeo (Homeomorph.Set.univ (Realization L))).hom =
        (TopCat.isoOfHomeo (Homeomorph.Set.univ (Realization K))).hom ≫
          TopCat.ofHom g.realizationMap := by
    ext x; rfl
  change HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap R g) n ≫
      HomologicalComplex.homologyMap (TauCeti.cellularChainComplexRealizationIso L R).inv n ≫
        (TauCeti.cellularSingularHomologyIsoUniv (ModuleCat.of R R) n).hom =
    (HomologicalComplex.homologyMap (TauCeti.cellularChainComplexRealizationIso K R).inv n ≫
      (TauCeti.cellularSingularHomologyIsoUniv (ModuleCat.of R R) n).hom) ≫
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
        (TopCat.ofHom g.realizationMap)
  rw [← Category.assoc, hcell, Category.assoc, TauCeti.cellularSingularHomologyIsoUniv_hom,
    TauCeti.cellularSingularHomologyIsoUniv_hom, reassoc_of% hcw, ← Functor.map_comp, huniv,
    Functor.map_comp, Category.assoc, Category.assoc]

end SimplicialNaturality

/-! ### The Čech–nerve double complex machinery -/

section NerveMachinery

variable {X Y : TopCat.{u}} {ι : Type u} (R : Type u) [Ring R]

private lemma isIso_homologyMap_of_quasiIso {K L : ChainComplex (ModuleCat.{u} R) ℕ}
    (φ : K ⟶ L) (h : QuasiIso φ) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap φ n) :=
  (quasiIsoAt_iff_isIso_homologyMap φ n).mp ((quasiIso_iff φ).mp h n)

/-- The indicator module functor on `(Finset ι)ᵒᵖ` sending `s` to `PLift (U_s ≠ ∅) →₀ R`. -/
private abbrev nerveConstFunctor (U : ι → Opens X) : (Finset ι)ᵒᵖ ⥤ ModuleCat.{u} R where
  obj s := ModuleCat.of R (PLift ((s.unop.inf U : Opens X) : Set X).Nonempty →₀ R)
  map f := ModuleCat.ofHom (Finsupp.lmapDomain R R
    fun h ↦ ⟨h.down.mono (opens_finset_inf_mono (leOfHom f.unop))⟩)
  map_id _ := ModuleCat.hom_ext (Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring (by simp))
  map_comp _ _ := ModuleCat.hom_ext (Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring (by simp))

/-- A cover map induces a natural transformation between indicator functors. -/
private def nerveConstMap (U : ι → Opens X) (V : ι → Opens Y) (f : X ⟶ Y)
    (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    nerveConstFunctor R U ⟶ nerveConstFunctor R V where
  app s := ModuleCat.ofHom (Finsupp.lmapDomain R R
    fun h : PLift ((s.unop.inf U : Opens X) : Set X).Nonempty ↦
      ⟨let ⟨x, hx⟩ := h.down; ⟨f x, opens_finset_inf_mapsTo hf s.unop hx⟩⟩)
  naturality _ _ _ := ModuleCat.hom_ext (Finsupp.lhom_ext' fun _ ↦ LinearMap.ext_ring (by simp))

/-- Degree-zero singular augmentation `C_0(U_s; R) ⟶ nerveConstFunctor R U (op s)`. -/
private def singularAugZero (U : ι → Opens X) (s : (Finset ι)ᵒᵖ) :
    ((TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U))).chainComplex
        (ModuleCat.of R R)).X 0 ⟶
      (nerveConstFunctor R U).obj s :=
  Sigma.desc fun τ ↦
    ModuleCat.ofHom (Finsupp.lsingle (α := PLift ((s.unop.inf U : Opens X) : Set X).Nonempty)
      ⟨(⟨(TopCat.toSSetObj₀Equiv τ).1, (TopCat.toSSetObj₀Equiv τ).2⟩ :
        ((s.unop.inf U : Opens X) : Set X).Nonempty)⟩)

private lemma ι_singularAugZero (U : ι → Opens X) (s : (Finset ι)ᵒᵖ)
    (τ : (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U))) _⦋0⦌) :
    (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U))).ιChainComplex τ ≫
        singularAugZero R U s =
      ModuleCat.ofHom (Finsupp.lsingle (α := PLift ((s.unop.inf U : Opens X) : Set X).Nonempty)
        ⟨(⟨(TopCat.toSSetObj₀Equiv τ).1, (TopCat.toSSetObj₀Equiv τ).2⟩ :
          ((s.unop.inf U : Opens X) : Set X).Nonempty)⟩) :=
  Sigma.ι_comp_desc _ τ

private lemma singularAugZero_d_eq_zero (U : ι → Opens X) (s : (Finset ι)ᵒᵖ) :
    ((TauCeti.cechSingularChains U (ModuleCat.of R R)).obj s).d 1 0 ≫
        singularAugZero R U s = 0 := by
  change ((TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U))).chainComplex
      (ModuleCat.of R R)).d 1 0 ≫ singularAugZero R U s = 0
  by_cases h : ((s.unop.inf U : Opens X) : Set X).Nonempty
  · have hfac : singularAugZero R U s =
        SSet.π₀.fromChainComplexXZero (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U)))
            (ModuleCat.of R R) ≫
        Sigma.desc (fun _ ↦ ModuleCat.ofHom
          (Finsupp.lsingle (α := PLift ((s.unop.inf U : Opens X) : Set X).Nonempty) ⟨h⟩)) := by
      apply SSet.chainComplex_hom_ext
      intro τ
      rw [ι_singularAugZero, SSet.π₀.comp_fromChainComplexXZero_assoc, Sigma.ι_comp_desc]
    rw [hfac, ← Category.assoc]
    exact (congrArg (· ≫ _) (SSet.π₀.d_fromChainComplexXZero _ (ModuleCat.of R R) 1)).trans
      zero_comp
  · have : IsEmpty (PLift ((s.unop.inf U : Opens X) : Set X).Nonempty) := ⟨fun p ↦ h p.down⟩
    exact (ModuleCat.isZero_iff_subsingleton.mpr inferInstance).eq_of_tgt _ _

/-- Natural transformation from `cechSingularChains` to the single-degree-zero indicator complex. -/
private def cechToNerveConst (U : ι → Opens X) :
    TauCeti.cechSingularChains U (ModuleCat.of R R) ⟶
      nerveConstFunctor R U ⋙ ChainComplex.single₀ (ModuleCat.{u} R) where
  app s := (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨singularAugZero R U s, singularAugZero_d_eq_zero R U s⟩
  naturality s t a := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
    rcases n with _ | n
    · simp only [HomologicalComplex.comp_f, Functor.comp_map, ChainComplex.single₀_map_f_zero]
      apply SSet.chainComplex_hom_ext
      intro τ
      let g : (Opens.toTopCat X).obj (s.unop.inf U) ⟶ (Opens.toTopCat X).obj (t.unop.inf U) :=
        (Opens.toTopCat X).map (homOfLE (Finset.inf_mono (leOfHom a.unop)))
      change (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U))).ιChainComplex τ ≫
          (SSet.chainComplexMap (TopCat.toSSet.map g) (ModuleCat.of R R)).f 0 ≫
            singularAugZero R U t =
        (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U))).ιChainComplex τ ≫
          singularAugZero R U s ≫ (nerveConstFunctor R U).map a
      rw [← Category.assoc, SSet.ι_chainComplexMap_f, ι_singularAugZero,
        ← Category.assoc, ι_singularAugZero]
      exact ModuleCat.hom_ext (LinearMap.ext_ring (by simp))
    · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
        ((nerveConstFunctor R U).obj t) (n + 1) (Nat.succ_ne_zero n)).eq_of_tgt _ _

private lemma cechSingularChainsMap_comp_cechToNerveConst (U : ι → Opens X) (V : ι → Opens Y)
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    TauCeti.cechSingularChainsMap U V f hf (ModuleCat.of R R) ≫ cechToNerveConst R V =
      cechToNerveConst R U ≫
        Functor.whiskerRight (nerveConstMap R U V f hf)
          (ChainComplex.single₀ (ModuleCat.{u} R)) := by
  apply NatTrans.ext
  funext s
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  rcases n with _ | n
  · simp only [NatTrans.comp_app, Functor.whiskerRight_app, HomologicalComplex.comp_f,
      cechToNerveConst, ChainComplex.single₀_map_f_zero]
    have hmaps := opens_finset_inf_mapsTo hf s.unop
    let g : (Opens.toTopCat X).obj (s.unop.inf U) ⟶ (Opens.toTopCat Y).obj (s.unop.inf V) :=
      TopCat.ofHom ⟨hmaps.restrict f _ _, f.hom.continuous.continuousOn.mapsToRestrict hmaps⟩
    rw [TauCeti.cechSingularChainsMap_app_eq U V f hf (ModuleCat.of R R) s.unop g (by ext x; rfl)]
    apply SSet.chainComplex_hom_ext
    intro τ
    change (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U))).ιChainComplex τ ≫
        (SSet.chainComplexMap (TopCat.toSSet.map g) (ModuleCat.of R R)).f 0 ≫
          singularAugZero R V s =
      (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.unop.inf U))).ιChainComplex τ ≫
        singularAugZero R U s ≫ (nerveConstMap R U V f hf).app s
    rw [← Category.assoc, SSet.ι_chainComplexMap_f, ι_singularAugZero,
      ← Category.assoc, ι_singularAugZero]
    exact ModuleCat.hom_ext (LinearMap.ext_ring (by simp [nerveConstMap]))
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
      ((nerveConstFunctor R V).obj s) (n + 1) (Nat.succ_ne_zero n)).eq_of_tgt _ _

private lemma quasiIso_cechToNerveConst_app (U : ι → Opens X) (s : Finset ι)
    (hacyc : ((s.inf U : Opens X) : Set X).Nonempty →
      ∀ q, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
        ((Opens.toTopCat X).obj (s.inf U)))) :
    QuasiIso ((cechToNerveConst R U).app (op s)) := by
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  by_cases hne : ((s.inf U : Opens X) : Set X).Nonempty
  · cases q with
    | zero =>
      let e : (nerveConstFunctor R U).obj (op s) ≅ ModuleCat.of R R :=
        (Finsupp.uniqueLinearEquiv R R (⟨hne⟩ : PLift _)).toModuleIso
      let φ : (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.inf U))).chainComplex
            (ModuleCat.of R R) ⟶
          (ChainComplex.single₀ (ModuleCat.{u} R)).obj ((nerveConstFunctor R U).obj (op s)) :=
        (cechToNerveConst R U).app (op s)
      have hcomp :
          HomologicalComplex.homologyMap φ 0 ≫
            (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _).hom ≫ e.hom =
          ((Opens.toTopCat X).obj (s.inf U)).singularHomology₀ε (ModuleCat.of R R) := by
        apply SSet.homology₀_hom_ext
        intro τ
        have hlift :
            SSet.ιHomology₀ (ModuleCat.of R R) τ ≫
              HomologicalComplex.homologyMap φ 0 ≫
              (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _).hom =
            (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.inf U))).ιChainComplex τ ≫
              φ.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 _).hom := by
          rw [SSet.ιHomology₀_def, Category.assoc,
            HomologicalComplex.homologyπ_naturality_assoc,
            HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
            HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
            HomologicalComplex.singleObjCyclesSelfIso_hom, HomologicalComplex.liftCycles_i_assoc]
          rfl
        have hf0 : φ.f 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 _).hom =
            singularAugZero R U (op s) := by
          simp only [φ, cechToNerveConst, ChainComplex.single₀ObjXSelf, Iso.refl_hom]
          exact Category.comp_id _
        have hstep : (TopCat.toSSet.obj ((Opens.toTopCat X).obj (s.inf U))).ιChainComplex τ ≫
              singularAugZero R U (op s) ≫ e.hom = 𝟙 (ModuleCat.of R R) := by
          rw [← Category.assoc, ι_singularAugZero]
          exact ModuleCat.hom_ext (LinearMap.ext_ring (by simp [e]))
        exact ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ e.hom) hlift).trans <| (Category.assoc _ _ _).trans <|
            (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ e.hom) hf0))).trans hstep))).trans
          (SSet.ιHomology₀_homology₀ε (ModuleCat.of R R) τ).symm
      have : Mono (((Opens.toTopCat X).obj (s.inf U)).singularHomology₀ε (ModuleCat.of R R)) :=
        Preadditive.mono_of_isZero_kernel _
          (by simpa only [TauCeti.reducedSingularHomologyFunctor_zero_obj] using hacyc hne 0)
      obtain ⟨x, hx⟩ := hne
      have : Epi (((Opens.toTopCat X).obj (s.inf U)).singularHomology₀ε (ModuleCat.of R R)) :=
        SplitEpi.epi ⟨TauCeti.singularHomology₀Section (ModuleCat.of R R)
          (⟨x, hx⟩ : (Opens.toTopCat X).obj (s.inf U)),
          TauCeti.singularHomology₀Section_singularHomology₀ε _ _⟩
      have hisoε :
          IsIso (((Opens.toTopCat X).obj (s.inf U)).singularHomology₀ε (ModuleCat.of R R)) :=
        isIso_of_mono_of_epi _
      have : IsIso (HomologicalComplex.homologyMap φ 0 ≫
          ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _).hom ≫
            e.hom)) := by
        rw [hcomp]; exact hisoε
      exact IsIso.of_isIso_comp_right (HomologicalComplex.homologyMap φ 0)
        ((HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℕ) 0 _).hom ≫ e.hom)
    | succ q =>
      have hsrc : IsZero (((TauCeti.cechSingularChains U (ModuleCat.of R R)).obj (op s)).homology
          (q + 1)) :=
        (hacyc hne (q + 1)).of_iso
          ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) q).app
            ((Opens.toTopCat X).obj (s.inf U))).symm
      have htgt : IsZero (((ChainComplex.single₀ (ModuleCat.{u} R)).obj
          ((nerveConstFunctor R U).obj (op s))).homology (q + 1)) :=
        HomologicalComplex.isZero_single_obj_homology _ 0 _ (q + 1) (Nat.succ_ne_zero q)
      exact ⟨0, hsrc.eq_of_src _ _, htgt.eq_of_src _ _⟩
  · have : IsEmpty ((Opens.toTopCat X).obj (s.inf U)) := ⟨fun x ↦ hne ⟨x.1, x.2⟩⟩
    have hsrc :
        IsZero (((TauCeti.cechSingularChains U (ModuleCat.of R R)).obj (op s)).homology q) := by
      cases q with
      | zero => exact TauCeti.isZero_singularHomologyFunctor_zero_of_isEmpty _ _
      | succ q =>
        exact (TauCeti.isZero_reducedSingularHomologyFunctor_of_isEmpty (ModuleCat.of R R)
          ((Opens.toTopCat X).obj (s.inf U)) (q + 1)).of_iso
          ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of R R) q).app _).symm
    have : IsEmpty (PLift ((s.inf U : Opens X) : Set X).Nonempty) := ⟨fun p ↦ hne p.down⟩
    have hz : IsZero ((nerveConstFunctor R U).obj (op s)) :=
      ModuleCat.isZero_iff_subsingleton.mpr inferInstance
    have htgt : IsZero (((ChainComplex.single₀ (ModuleCat.{u} R)).obj
        ((nerveConstFunctor R U).obj (op s))).homology q) :=
      (ChainComplex.single₀ (ModuleCat.{u} R) ⋙
        HomologicalComplex.homologyFunctor _ _ q).map_isZero hz
    exact ⟨0, hsrc.eq_of_src _ _, htgt.eq_of_src _ _⟩

/-! ### Bicomplex comparison and row-zero identification -/

section OrderedMachinery

variable [LinearOrder ι]

/-- The row-zero nerve bicomplex `L = (nerveConstFunctor R U ⋙ single₀).orderedCechComplex`. -/
private abbrev nerveBicomplex (U : ι → Opens X) :
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  (nerveConstFunctor R U ⋙ ChainComplex.single₀ (ModuleCat.{u} R)).orderedCechComplex

/-- The bicomplex morphism `cechDoubleComplex U R ⟶ nerveBicomplex R U`. -/
private def cechToNerveBicomplex (U : ι → Opens X) :
    TauCeti.cechDoubleComplex U (ModuleCat.of R R) ⟶ nerveBicomplex R U where
  f p := TauCeti.cechDoubleComplexDesc U (ModuleCat.of R R) fun s ↦
    (cechToNerveConst R U).app (op s.1) ≫
      (nerveConstFunctor R U ⋙ ChainComplex.single₀ (ModuleCat.{u} R)).orderedCechComplexι s
  comm' := by
    rintro _ p rfl
    apply TauCeti.cechDoubleComplex_hom_ext
    intro s
    rw [TauCeti.ι_cechDoubleComplexDesc_assoc, Category.assoc,
      Functor.ι_orderedCechComplex_d, TauCeti.ι_cechDoubleComplex_d_assoc, Preadditive.comp_sum,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc,
      TauCeti.ι_cechDoubleComplexDesc]
    have hnat := (cechToNerveConst R U).naturality (homOfLE (s.1.erase_subset i.1)).op
    rw [← Category.assoc, ← hnat, Category.assoc]

/-- The bicomplex morphism on `nerveBicomplex` induced by a map of covers. -/
private def nerveBicomplexMap (U : ι → Opens X) (V : ι → Opens Y) (f : X ⟶ Y)
    (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    nerveBicomplex R U ⟶ nerveBicomplex R V :=
  NatTrans.orderedCechComplexMap
    (Functor.whiskerRight (nerveConstMap R U V f hf) (ChainComplex.single₀ (ModuleCat.{u} R)))

private lemma cechDoubleComplexMap_comp_cechToNerveBicomplex (U : ι → Opens X) (V : ι → Opens Y)
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    TauCeti.cechDoubleComplexMap U V f hf (ModuleCat.of R R) ≫ cechToNerveBicomplex R V =
      cechToNerveBicomplex R U ≫ nerveBicomplexMap R U V f hf := by
  refine HomologicalComplex.hom_ext _ _ fun p ↦ TauCeti.cechDoubleComplex_hom_ext U _ fun s ↦ ?_
  simp only [HomologicalComplex.comp_f, TauCeti.ι_cechDoubleComplexMap_f_assoc,
    cechToNerveBicomplex, nerveBicomplexMap, TauCeti.ι_cechDoubleComplexDesc,
    TauCeti.ι_cechDoubleComplexDesc_assoc, Category.assoc, NatTrans.ι_orderedCechComplexMap_f]
  have h := congrArg (fun η ↦ η.app (op s.1))
    (cechSingularChainsMap_comp_cechToNerveConst R U V f hf)
  simp only [NatTrans.comp_app] at h
  rw [← Category.assoc, h, Category.assoc]

private lemma totalFlipIso_hom_comp_total_map
    {K L : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ)}
    (φ : K ⟶ L) :
    (K.totalFlipIso (ComplexShape.down ℕ)).hom ≫
        HomologicalComplex₂.total.map φ (ComplexShape.down ℕ) =
      HomologicalComplex₂.total.map
          (((HomologicalComplex₂.flipFunctor _ _ _).map φ) : K.flip ⟶ L.flip)
          (ComplexShape.down ℕ) ≫
        (L.totalFlipIso (ComplexShape.down ℕ)).hom := by
  let ψ : K.flip ⟶ L.flip := (HomologicalComplex₂.flipFunctor _ _ _).map φ
  change (K.totalFlipIso (ComplexShape.down ℕ)).hom ≫
      HomologicalComplex₂.total.map φ (ComplexShape.down ℕ) =
    HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ) ≫
      (L.totalFlipIso (ComplexShape.down ℕ)).hom
  refine HomologicalComplex.hom_ext _ _ fun n ↦ HomologicalComplex₂.total.hom_ext _ fun q p h ↦ ?_
  have h' : (ComplexShape.down ℕ).π (ComplexShape.down ℕ) (ComplexShape.down ℕ) (p, q) = n := by
    simpa [add_comm] using h
  have hl : K.flip.ιTotal (ComplexShape.down ℕ) q p n h ≫
      ((K.totalFlipIso (ComplexShape.down ℕ)).hom ≫
        HomologicalComplex₂.total.map φ (ComplexShape.down ℕ)).f n =
      (ComplexShape.down ℕ).σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) p q •
        (((φ.f p).f q ≫ L.ιTotal (ComplexShape.down ℕ) p q n h') :
          (K.X p).X q ⟶ (L.total (ComplexShape.down ℕ)).X n) := by
    rw [HomologicalComplex.comp_f, HomologicalComplex₂.ιTotal_totalFlipIso_f_hom_assoc]
    exact (Linear.units_smul_comp _ _ _).trans
      (congrArg (_ • ·) (HomologicalComplex₂.ιTotal_map K L φ (ComplexShape.down ℕ) p q n h'))
  have hr : K.flip.ιTotal (ComplexShape.down ℕ) q p n h ≫
      (HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ) ≫
        (L.totalFlipIso (ComplexShape.down ℕ)).hom).f n =
      (ComplexShape.down ℕ).σ (ComplexShape.down ℕ) (ComplexShape.down ℕ) p q •
        (((φ.f p).f q ≫ L.ιTotal (ComplexShape.down ℕ) p q n h') :
          (K.X p).X q ⟶ (L.total (ComplexShape.down ℕ)).X n) := by
    rw [HomologicalComplex.comp_f, HomologicalComplex₂.ιTotal_map_assoc,
      HomologicalComplex₂.ιTotal_totalFlipIso_f_hom]
    exact Linear.comp_units_smul _ _ _
  exact hl.trans hr.symm

private lemma quasiIso_total_map_cechToNerveBicomplex (U : ι → Opens X)
    (hacyc : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      ∀ q, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
        ((Opens.toTopCat X).obj (s.inf U)))) :
    QuasiIso (HomologicalComplex₂.total.map (cechToNerveBicomplex R U) (ComplexShape.down ℕ)) := by
  have hcol : ∀ p : ℕ, QuasiIso ((cechToNerveBicomplex R U).f p) := fun p ↦ by
    let J := {s : Finset ι // #s = p + 1}
    have : HasExactColimitsOfShape (Discrete J) (ModuleCat.{u} R) := inferInstance
    let F : Discrete J ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
      Discrete.functor fun s ↦ (TauCeti.cechSingularChains U (ModuleCat.of R R)).obj (op s.1)
    let G : Discrete J ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
      Discrete.functor fun s ↦
        (nerveConstFunctor R U ⋙ ChainComplex.single₀ (ModuleCat.{u} R)).obj (op s.1)
    let α : F ⟶ G := Discrete.natTrans fun s ↦ (cechToNerveConst R U).app (op s.as.1)
    have hα : ∀ j : Discrete J,
        HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.down ℕ) (α.app j) := fun j ↦ by
      rw [HomologicalComplex.mem_quasiIso_iff]
      exact quasiIso_cechToNerveConst_app R U j.as.1 (fun hne ↦
        hacyc j.as.1 (Finset.card_pos.mp (by rw [j.as.2]; omega)) hne)
    exact MorphismProperty.IsStableUnderColimitsOfShape.condition
      (W := HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.down ℕ)) F G
      (Cofan.mk _ (TauCeti.cechDoubleComplexι U (ModuleCat.of R R) (p := p)))
      (Cofan.mk _ ((nerveConstFunctor R U ⋙
        ChainComplex.single₀ (ModuleCat.{u} R)).orderedCechComplexι (p := p)))
      (TauCeti.isColimitCechDoubleComplexCofan U (ModuleCat.of R R) p)
      ((nerveConstFunctor R U ⋙
        ChainComplex.single₀ (ModuleCat.{u} R)).isColimitOrderedCechComplexCofan p)
      α hα ((cechToNerveBicomplex R U).f p) (fun j ↦
        TauCeti.ι_cechDoubleComplexDesc U (ModuleCat.of R R) _ j.as)
  let ψ : (TauCeti.cechDoubleComplex U (ModuleCat.of R R)).flip ⟶ (nerveBicomplex R U).flip :=
    (HomologicalComplex₂.flipFunctor _ _ _).map (cechToNerveBicomplex R U)
  have hflip : QuasiIso (HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ)) :=
    HomologicalComplex₂.quasiIso_total_map_of_rows ψ hcol
  have hsq : ((TauCeti.cechDoubleComplex U (ModuleCat.of R R)).totalFlipIso
      (ComplexShape.down ℕ)).hom ≫
      HomologicalComplex₂.total.map (cechToNerveBicomplex R U) (ComplexShape.down ℕ) =
    HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ) ≫
      ((nerveBicomplex R U).totalFlipIso (ComplexShape.down ℕ)).hom :=
    totalFlipIso_hom_comp_total_map R (cechToNerveBicomplex R U)
  have : QuasiIso (((TauCeti.cechDoubleComplex U (ModuleCat.of R R)).totalFlipIso
      (ComplexShape.down ℕ)).hom ≫
      HomologicalComplex₂.total.map (cechToNerveBicomplex R U) (ComplexShape.down ℕ)) := by
    rw [hsq]
    exact quasiIso_comp (HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ))
      ((nerveBicomplex R U).totalFlipIso (ComplexShape.down ℕ)).hom
  exact quasiIso_of_comp_left
    ((TauCeti.cechDoubleComplex U (ModuleCat.of R R)).totalFlipIso (ComplexShape.down ℕ)).hom _

private def nerveRowZeroIso (U : ι → Opens X) :
    (nerveConstFunctor R U).orderedCechComplex ≅
      ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) 0).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj (nerveBicomplex R U) :=
  let S := nerveConstFunctor R U ⋙ ChainComplex.single₀ (ModuleCat.{u} R)
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦
      let hc := isColimitCofanMkObjOfIsColimit
        (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) 0) _ _
        (S.isColimitOrderedCechComplexCofan p)
      let f_inv (s : {s : Finset ι // #s = p + 1}) :=
        (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
          ((nerveConstFunctor R U).obj (op s.1))).hom ≫
          (nerveConstFunctor R U).orderedCechComplexι s
      { hom := (nerveConstFunctor R U).orderedCechComplexDesc fun s ↦
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
            ((nerveConstFunctor R U).obj (op s.1))).inv ≫ (S.orderedCechComplexι s).f 0
        inv := Cofan.IsColimit.desc hc f_inv
        hom_inv_id := by
          refine Functor.orderedCechComplex_hom_ext _ fun s ↦ ?_
          have hfac := Cofan.IsColimit.fac hc f_inv s
          rw [cofan_mk_inj] at hfac
          rw [Functor.ι_orderedCechComplexDesc_assoc, Category.assoc]
          change _ ≫ ((HomologicalComplex.eval _ (ComplexShape.down ℕ) 0).map
            (S.orderedCechComplexι s) ≫ _) = _
          rw [hfac, Iso.inv_hom_id_assoc, Category.comp_id]
        inv_hom_id := by
          refine Cofan.IsColimit.hom_ext hc _ _ fun s ↦ ?_
          have hfac := Cofan.IsColimit.fac hc f_inv s
          rw [cofan_mk_inj] at hfac ⊢
          rw [reassoc_of% hfac]
          dsimp only [f_inv]
          rw [Category.assoc, Functor.ι_orderedCechComplexDesc, Iso.hom_inv_id_assoc]
          exact (Category.comp_id _).symm })
    (by
      rintro _ p rfl
      refine Functor.orderedCechComplex_hom_ext _ fun s ↦ ?_
      simp only [Functor.ι_orderedCechComplexDesc_assoc, Functor.ι_orderedCechComplex_d_assoc,
        Functor.mapHomologicalComplex_obj_d, HomologicalComplex.eval_map, Preadditive.sum_comp,
        Preadditive.zsmul_comp, Category.assoc]
      have hd : (S.orderedCechComplexι s).f 0 ≫ (S.orderedCechComplex.d (p + 1) p).f 0 =
          ∑ i : s.1, ((-1 : ℤ) ^ (s.1.filter (· < i.1)).card) •
            ((S.map (homOfLE (s.1.erase_subset i.1)).op).f 0 ≫
              (S.orderedCechComplexι
                ⟨s.1.erase i,
                  by rw [Finset.card_erase_of_mem i.2, s.2, Nat.add_sub_cancel]⟩).f 0) := by
        rw [← HomologicalComplex.comp_f, Functor.ι_orderedCechComplex_d]
        simp only [← HomologicalComplex.Hom.fAddMonoidHom_apply, map_sum, map_zsmul]
        simp only [HomologicalComplex.Hom.fAddMonoidHom_apply, HomologicalComplex.comp_f]
      rw [hd, Preadditive.comp_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Preadditive.comp_zsmul, Functor.ι_orderedCechComplexDesc]
      dsimp only [S, Functor.comp_map]
      rw [HomologicalComplex.single_map_f_self, Category.assoc, Category.assoc,
        Iso.inv_hom_id_assoc])

private instance isIso_rowZeroι_nerveBicomplex (U : ι → Opens X) :
    IsIso (HomologicalComplex₂.rowZeroι (nerveBicomplex R U)) := by
  have hzero (p q : ℕ) : IsZero (((nerveBicomplex R U).X p).X (q + 1)) := by
    let S := nerveConstFunctor R U ⋙ ChainComplex.single₀ (ModuleCat.{u} R)
    let hc := isColimitCofanMkObjOfIsColimit
      (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.down ℕ) (q + 1)) _ _
      (S.isColimitOrderedCechComplexCofan p)
    rw [IsZero.iff_id_eq_zero]
    refine Cofan.IsColimit.hom_ext hc _ _ fun s ↦ ?_
    exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℕ) 0
      ((nerveConstFunctor R U).obj (op s.1)) (q + 1) (Nat.succ_ne_zero q)).eq_of_src _ _
  have (n : ℕ) : IsIso ((HomologicalComplex₂.rowZeroι (nerveBicomplex R U)).f n) := by
    refine ⟨(nerveBicomplex R U).totalDesc fun p q h ↦ match q, h with
      | 0, h => ((nerveBicomplex R U).XXIsoOfEq _ _ _ (by simpa using h) rfl).hom
      | _ + 1, _ => 0, ?_, ?_⟩
    · simp
    · refine HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
      rcases q with _ | q
      · obtain rfl : p = n := by simpa using h
        simp [HomologicalComplex₂.rowZeroι_f]
      · exact (hzero p q).eq_of_src _ _
  exact HomologicalComplex.Hom.isIso_of_components _

private def nerveBicomplexTotalIso (U : ι → Opens X) :
    (nerveConstFunctor R U).orderedCechComplex ≅
      (nerveBicomplex R U).total (ComplexShape.down ℕ) :=
  nerveRowZeroIso R U ≪≫ asIso (HomologicalComplex₂.rowZeroι (nerveBicomplex R U))

private lemma nerveBicomplexTotalIso_hom_naturality (U : ι → Opens X) (V : ι → Opens Y)
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    NatTrans.orderedCechComplexMap (nerveConstMap R U V f hf) ≫
        (nerveBicomplexTotalIso R V).hom =
      (nerveBicomplexTotalIso R U).hom ≫
        HomologicalComplex₂.total.map (nerveBicomplexMap R U V f hf) (ComplexShape.down ℕ) := by
  refine HomologicalComplex.hom_ext _ _ fun p ↦ Functor.orderedCechComplex_hom_ext _ fun s ↦ ?_
  simp only [nerveBicomplexTotalIso, Iso.trans_hom, asIso_hom, HomologicalComplex.comp_f,
    Category.assoc, HomologicalComplex₂.rowZeroι_f, HomologicalComplex₂.ιTotal_map]
  dsimp only [nerveRowZeroIso, HomologicalComplex.Hom.isoOfComponents_hom_f]
  rw [NatTrans.ι_orderedCechComplexMap_f_assoc, Functor.ι_orderedCechComplexDesc_assoc,
    Functor.ι_orderedCechComplexDesc_assoc, Category.assoc, Category.assoc]
  have hmap :
      ((nerveConstFunctor R U ⋙ ChainComplex.single₀ (ModuleCat.{u} R)).orderedCechComplexι s).f 0 ≫
        ((nerveBicomplexMap R U V f hf).f p).f 0 =
      ((ChainComplex.single₀ (ModuleCat.{u} R)).map ((nerveConstMap R U V f hf).app (op s.1))).f 0 ≫
        ((nerveConstFunctor R V ⋙
          ChainComplex.single₀ (ModuleCat.{u} R)).orderedCechComplexι s).f 0 := by
    rw [← HomologicalComplex.comp_f, nerveBicomplexMap, NatTrans.ι_orderedCechComplexMap_f]; rfl
  rw [reassoc_of% hmap, HomologicalComplex.single_map_f_self, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc]

/-! ### Identification with ordered simplicial chains -/

private lemma card_filter_lt_vertexEmbedding {K : AbstractSimplicialComplex ι} {n : ℕ}
    (c : RealizationCell K n) (j : Fin (n + 1)) :
    (c.1.1.filter (· < c.vertexEmbedding j)).card = (j : ℕ) := by
  have himg : c.1.1.filter (· < c.vertexEmbedding j) = (Finset.Iio j).image c.vertexEmbedding := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    exact ⟨fun ⟨hk, hlt⟩ ↦
        let ⟨i, _, hi⟩ := Finset.mem_image.mp (c.image_vertexEmbedding.symm ▸ hk)
        ⟨i, c.strictMono_vertexEmbedding.lt_iff_lt.mp (hi ▸ hlt), hi⟩,
      fun ⟨i, hi, hk⟩ ↦ hk ▸ ⟨c.vertexEmbedding_mem i, c.strictMono_vertexEmbedding hi⟩⟩
  rw [himg, Finset.card_image_of_injective _ c.vertexEmbedding.injective, Fin.card_Iio]

private def nerveOrderedCechIso (U : ι → Opens X)
    (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty) :
    (nerveConstFunctor R U).orderedCechComplex ≅
      TauCeti.orderedSimplicialChainComplex (openCoverNerve U hU) R :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦
      let cellOf (s : {s : Finset ι // #s = p + 1})
          (h : PLift ((s.1.inf U : Opens X) : Set X).Nonempty) :
          RealizationCell (openCoverNerve U hU) p :=
        ⟨⟨s.1, (mem_openCoverNerve (U := U) (hU := hU)).mpr
          ⟨Finset.card_pos.mp (by rw [s.2]; omega), h.down⟩⟩, s.2⟩
      { hom := (nerveConstFunctor R U).orderedCechComplexDesc fun s ↦
          ModuleCat.ofHom (Finsupp.lmapDomain R R (cellOf s)) ≫
            eqToHom (TauCeti.orderedSimplicialChainComplex_X R p).symm
        inv := eqToHom (TauCeti.orderedSimplicialChainComplex_X R p) ≫
          ModuleCat.ofHom (Finsupp.linearCombination R fun c ↦
            ((nerveConstFunctor R U).orderedCechComplexι ⟨c.1.1, c.2⟩)
              (Finsupp.single (α := PLift ((c.1.1.inf U : Opens X) : Set X).Nonempty)
                ⟨((mem_openCoverNerve (U := U) (hU := hU)).mp c.1.2).2⟩ (1 : R)))
        hom_inv_id := by
          refine Functor.orderedCechComplex_hom_ext _ fun s ↦ ?_
          rw [Category.comp_id, Functor.ι_orderedCechComplexDesc_assoc, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          apply ModuleCat.hom_ext
          refine Finsupp.lhom_ext' fun h ↦ LinearMap.ext_ring ?_
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
            Finsupp.lsingle_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
            Finsupp.linearCombination_single, one_smul]
          rfl
        inv_hom_id := by
          rw [Category.assoc,
            ← cancel_epi (eqToHom (TauCeti.orderedSimplicialChainComplex_X R p).symm),
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id,
            ← cancel_mono (eqToHom (TauCeti.orderedSimplicialChainComplex_X R p))]
          simp only [Category.assoc, eqToHom_trans, eqToHom_refl]
          apply ModuleCat.hom_ext
          refine Finsupp.lhom_ext' fun c ↦ LinearMap.ext_ring ?_
          simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
            Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul,
            ModuleCat.hom_id, LinearMap.id_apply]
          have hcomp := Functor.ι_orderedCechComplexDesc_assoc (nerveConstFunctor R U)
            (fun s : {s : Finset ι // #s = p + 1} ↦
              ModuleCat.ofHom (Finsupp.lmapDomain R R (cellOf s)) ≫
                eqToHom (TauCeti.orderedSimplicialChainComplex_X R p).symm)
            ⟨c.1.1, c.2⟩ (eqToHom (TauCeti.orderedSimplicialChainComplex_X R p))
          rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hcomp
          exact (ConcreteCategory.congr_hom hcomp _).trans
            (by simp [Finsupp.lmapDomain_apply, cellOf]) })
    (by
      rintro _ p rfl
      refine Functor.orderedCechComplex_hom_ext _ fun s ↦ ?_
      rw [Functor.ι_orderedCechComplexDesc_assoc, Functor.ι_orderedCechComplex_d_assoc,
        TauCeti.orderedSimplicialChainComplex_d, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp, Preadditive.sum_comp,
        ← cancel_mono (eqToHom (TauCeti.orderedSimplicialChainComplex_X R p))]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        Preadditive.sum_comp, Preadditive.zsmul_comp, Functor.ι_orderedCechComplexDesc_assoc]
      apply ModuleCat.hom_ext
      refine Finsupp.lhom_ext' fun h ↦ LinearMap.ext_ring ?_
      let c : RealizationCell (openCoverNerve U hU) (p + 1) :=
        ⟨⟨s.1, (mem_openCoverNerve (U := U) (hU := hU)).mpr
          ⟨Finset.card_pos.mp (by rw [s.2]; omega), h.down⟩⟩, s.2⟩
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        Finsupp.lsingle_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
      change TauCeti.OrderedSimplicialChain.boundary R p (Finsupp.single c (1 : R)) = _
      rw [TauCeti.OrderedSimplicialChain.boundary_single]
      let e : Fin (p + 2) ≃ s.1 :=
        Equiv.ofBijective (fun j ↦ ⟨c.vertexEmbedding j, c.vertexEmbedding_mem j⟩)
          ⟨fun a b hab ↦ c.vertexEmbedding.injective (congrArg Subtype.val hab),
           fun ⟨k, hk⟩ ↦
             let ⟨j, _, hj⟩ := Finset.mem_image.mp (c.image_vertexEmbedding.symm ▸ hk)
             ⟨j, Subtype.ext hj⟩⟩
      symm
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcard : (s.1.filter (· < (e j).1)).card = (j : ℕ) :=
        card_filter_lt_vertexEmbedding c j
      rw [hcard, ← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]
      congr 1
      change Finsupp.single _ (1 : R) = Finsupp.single _ (1 : R)
      congr 1
      exact RealizationCell.ext (c.face_val j).symm)

private lemma nerveOrderedCechIso_hom_naturality (U : ι → Opens X)
    (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty) (V : ι → Opens Y)
    (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty) (f : X ⟶ Y)
    (hf : ∀ i, Set.MapsTo f (U i) (V i)) :
    NatTrans.orderedCechComplexMap (nerveConstMap R U V f hf) ≫
        (nerveOrderedCechIso R V hV).hom =
      (nerveOrderedCechIso R U hU).hom ≫
        TauCeti.orderedSimplicialChainComplexMap R (openCoverNerveInclusion U hU V hV f hf) := by
  refine HomologicalComplex.hom_ext _ _ fun p ↦ Functor.orderedCechComplex_hom_ext _ fun s ↦ ?_
  simp only [HomologicalComplex.comp_f, TauCeti.orderedSimplicialChainComplexMap_f]
  dsimp only [nerveOrderedCechIso, HomologicalComplex.Hom.isoOfComponents_hom_f]
  rw [NatTrans.ι_orderedCechComplexMap_f_assoc, Functor.ι_orderedCechComplexDesc,
    Functor.ι_orderedCechComplexDesc_assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, ← cancel_mono (eqToHom (TauCeti.orderedSimplicialChainComplex_X R p))]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  apply ModuleCat.hom_ext
  refine Finsupp.lhom_ext' fun h ↦ LinearMap.ext_ring ?_
  dsimp only [nerveConstMap]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    Finsupp.lsingle_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  let c : RealizationCell (openCoverNerve U hU) p :=
    ⟨⟨s.1, (mem_openCoverNerve (U := U) (hU := hU)).mpr
      ⟨Finset.card_pos.mp (by rw [s.2]; omega), h.down⟩⟩, s.2⟩
  have hmono : StrictMonoOn (openCoverNerveInclusion U hU V hV f hf) (↑c.1.1 : Set ι) :=
    fun _ _ _ _ hlt ↦ by simpa only [coe_openCoverNerveInclusion, id_eq] using hlt
  rw [TauCeti.OrderedSimplicialChain.map_single_of_strictMonoOn _ c hmono]
  congr 1
  refine RealizationCell.ext ?_
  rw [RealizationCell.map_face,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply,
    coe_openCoverNerveInclusion, Finset.image_id]

end OrderedMachinery

end NerveMachinery

/-! ### The Natural Homological Nerve Theorem -/

section NerveTheorem

variable {X Y : TopCat.{u}} {ι : Type u} [LinearOrder ι]

/-- **The Homological Nerve Theorem for acyclic open covers.** Let `U : ι → Opens X` be an open
cover of `X` by nonempty open sets such that every nonempty finite intersection `U_s` has vanishing
reduced singular homology with coefficients in a ring `R`. Then the singular homology of the
geometric realization `|openCoverNerve U hU|` is canonically isomorphic to `H_n(X; R)`. -/
def nerveHomologyIsoOfAcyclic (R : Type u) [Ring R] (U : ι → Opens X)
    (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hcover : ⋃ i, (U i : Set X) = Set.univ)
    (hacyc : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      ∀ q, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
        ((Opens.toTopCat X).obj (s.inf U))))
    (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (openCoverNerve U hU))) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj X :=
  let h1 := isIso_homologyMap_of_quasiIso R _ (quasiIso_total_map_cechToNerveBicomplex R U hacyc) n
  let h2 := isIso_homologyMap_of_quasiIso R _
    (TauCeti.quasiIso_cechTotalAugmentation U (ModuleCat.of R R) hcover) n
  (TauCeti.orderedSimplicialHomologyIsoSingularHomology (openCoverNerve U hU) R n).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (nerveOrderedCechIso R U hU).symm ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (nerveBicomplexTotalIso R U) ≪≫
    (@asIso _ _ _ _ _ h1).symm ≪≫
    @asIso _ _ _ _ _ h2

/-- **Naturality of the homological nerve theorem for acyclic open covers.** A continuous map
`f : X ⟶ Y` carrying each `U i` into `V i` induces a commuting square between the nerve inclusion
on singular homology and `H_n(f; R)`. -/
@[reassoc]
theorem nerveHomologyIsoOfAcyclic_hom_naturality (R : Type u) [Ring R]
    (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hU_cover : ⋃ i, (U i : Set X) = Set.univ)
    (hU_acyc : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      ∀ q, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
        ((Opens.toTopCat X).obj (s.inf U))))
    (V : ι → Opens Y) (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty)
    (hV_cover : ⋃ i, (V i : Set Y) = Set.univ)
    (hV_acyc : ∀ s : Finset ι, s.Nonempty → ((s.inf V : Opens Y) : Set Y).Nonempty →
      ∀ q, IsZero ((TauCeti.reducedSingularHomologyFunctor (ModuleCat.of R R) q).obj
        ((Opens.toTopCat Y).obj (s.inf V))))
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom (openCoverNerveInclusion U hU V hV f hf).realizationMap) ≫
        (nerveHomologyIsoOfAcyclic R V hV hV_cover hV_acyc n).hom =
      (nerveHomologyIsoOfAcyclic R U hU hU_cover hU_acyc n).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f := by
  have := isIso_homologyMap_of_quasiIso R _ (quasiIso_total_map_cechToNerveBicomplex R U hU_acyc) n
  have := isIso_homologyMap_of_quasiIso R _ (quasiIso_total_map_cechToNerveBicomplex R V hV_acyc) n
  have := isIso_homologyMap_of_quasiIso R _
    (TauCeti.quasiIso_cechTotalAugmentation U (ModuleCat.of R R) hU_cover) n
  have := isIso_homologyMap_of_quasiIso R _
    (TauCeti.quasiIso_cechTotalAugmentation V (ModuleCat.of R R) hV_cover) n
  have h1 :
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
            (TopCat.ofHom (openCoverNerveInclusion U hU V hV f hf).realizationMap) ≫
          (TauCeti.orderedSimplicialHomologyIsoSingularHomology (openCoverNerve V hV) R n).inv =
        (TauCeti.orderedSimplicialHomologyIsoSingularHomology (openCoverNerve U hU) R n).inv ≫
          HomologicalComplex.homologyMap
            (TauCeti.orderedSimplicialChainComplexMap R
              (openCoverNerveInclusion U hU V hV f hf)) n := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (orderedSimplicialHomologyIsoSingularHomology_hom_naturality
      (openCoverNerveInclusion U hU V hV f hf)
      (fun _ _ _ _ _ _ hlt ↦ by simpa only [coe_openCoverNerveInclusion, id_eq] using hlt) R n).symm
  have h2 :
      HomologicalComplex.homologyMap
            (TauCeti.orderedSimplicialChainComplexMap R
              (openCoverNerveInclusion U hU V hV f hf)) n ≫
          HomologicalComplex.homologyMap (nerveOrderedCechIso R V hV).inv n =
        HomologicalComplex.homologyMap (nerveOrderedCechIso R U hU).inv n ≫
          HomologicalComplex.homologyMap
            (NatTrans.orderedCechComplexMap (nerveConstMap R U V f hf)) n := by
    rw [← cancel_epi (HomologicalComplex.homologyMap (nerveOrderedCechIso R U hU).hom n),
      ← cancel_mono (HomologicalComplex.homologyMap (nerveOrderedCechIso R V hV).hom n)]
    simp only [Category.assoc, ← HomologicalComplex.homologyMap_comp,
      nerveOrderedCechIso_hom_naturality R U hU V hV f hf, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  have h3 :
      HomologicalComplex.homologyMap
            (NatTrans.orderedCechComplexMap (nerveConstMap R U V f hf)) n ≫
          HomologicalComplex.homologyMap (nerveBicomplexTotalIso R V).hom n =
        HomologicalComplex.homologyMap (nerveBicomplexTotalIso R U).hom n ≫
          HomologicalComplex.homologyMap
            (HomologicalComplex₂.total.map (nerveBicomplexMap R U V f hf)
              (ComplexShape.down ℕ)) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      nerveBicomplexTotalIso_hom_naturality R U V f hf]
  have htot :
      TauCeti.cechTotalMap U V f hf (ModuleCat.of R R) ≫
          HomologicalComplex₂.total.map (cechToNerveBicomplex R V) (ComplexShape.down ℕ) =
        HomologicalComplex₂.total.map (cechToNerveBicomplex R U) (ComplexShape.down ℕ) ≫
          HomologicalComplex₂.total.map (nerveBicomplexMap R U V f hf) (ComplexShape.down ℕ) := by
    refine HomologicalComplex.hom_ext _ _ fun m ↦ HomologicalComplex₂.total.hom_ext _ fun p q h ↦ ?_
    simp only [HomologicalComplex.comp_f, TauCeti.ιTotal_cechTotalMap_f_assoc,
      HomologicalComplex₂.ιTotal_map, HomologicalComplex₂.ιTotal_map_assoc]
    have hc := HomologicalComplex.congr_hom
      (HomologicalComplex.congr_hom (cechDoubleComplexMap_comp_cechToNerveBicomplex R U V f hf) p) q
    simp only [HomologicalComplex.comp_f] at hc
    rw [← Category.assoc, hc, Category.assoc]
  have h4 :
      HomologicalComplex.homologyMap
            (HomologicalComplex₂.total.map (nerveBicomplexMap R U V f hf)
              (ComplexShape.down ℕ)) n ≫
          (asIso (HomologicalComplex.homologyMap
            (HomologicalComplex₂.total.map (cechToNerveBicomplex R V)
              (ComplexShape.down ℕ)) n)).inv =
        (asIso (HomologicalComplex.homologyMap
            (HomologicalComplex₂.total.map (cechToNerveBicomplex R U)
              (ComplexShape.down ℕ)) n)).inv ≫
          HomologicalComplex.homologyMap (TauCeti.cechTotalMap U V f hf (ModuleCat.of R R)) n := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    simp only [asIso_hom, ← HomologicalComplex.homologyMap_comp, htot]
  have h5 := TauCeti.homologyMap_cechTotalMap_comp_cechTotalAugmentation U V f hf
    (ModuleCat.of R R) n
  change ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom (openCoverNerveInclusion U hU V hV f hf).realizationMap) ≫
        (TauCeti.orderedSimplicialHomologyIsoSingularHomology (openCoverNerve V hV) R n).inv ≫
        HomologicalComplex.homologyMap (nerveOrderedCechIso R V hV).inv n ≫
        HomologicalComplex.homologyMap (nerveBicomplexTotalIso R V).hom n ≫
        (asIso (HomologicalComplex.homologyMap
          (HomologicalComplex₂.total.map (cechToNerveBicomplex R V)
            (ComplexShape.down ℕ)) n)).inv ≫
        HomologicalComplex.homologyMap (TauCeti.cechTotalAugmentation V (ModuleCat.of R R)) n =
      (TauCeti.orderedSimplicialHomologyIsoSingularHomology (openCoverNerve U hU) R n).inv ≫
        HomologicalComplex.homologyMap (nerveOrderedCechIso R U hU).inv n ≫
        HomologicalComplex.homologyMap (nerveBicomplexTotalIso R U).hom n ≫
        (asIso (HomologicalComplex.homologyMap
          (HomologicalComplex₂.total.map (cechToNerveBicomplex R U)
            (ComplexShape.down ℕ)) n)).inv ≫
        HomologicalComplex.homologyMap (TauCeti.cechTotalAugmentation U (ModuleCat.of R R)) n ≫
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, h5]
  rfl

/-- **The Natural Homological Nerve Theorem for good open covers.** If `U : ι → Opens X` is an open
cover of `X` by nonempty open sets whose nonempty finite intersections are contractible, then for
every ring `R` and degree `n`, `H_n(|openCoverNerve U hU|; R) ≅ H_n(X; R)`. -/
def nerveHomologyIso (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hcover : ⋃ i, (U i : Set X) = Set.univ)
    (hgood : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      ContractibleSpace ↥((s.inf U : Opens X) : Set X))
    (R : Type u) [Ring R] (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (openCoverNerve U hU))) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj X :=
  nerveHomologyIsoOfAcyclic R U hU hcover (fun s hs hne q ↦ by
    have : ContractibleSpace ((Opens.toTopCat X).obj (s.inf U)) := hgood s hs hne
    exact TauCeti.isZero_reducedSingularHomologyFunctor_of_contractibleSpace _ _ q) n

/-- **Naturality of the homological nerve theorem for good open covers.** -/
@[reassoc]
theorem nerveHomologyIso_hom_naturality
    (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hU_cover : ⋃ i, (U i : Set X) = Set.univ)
    (hU_good : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      ContractibleSpace ↥((s.inf U : Opens X) : Set X))
    (V : ι → Opens Y) (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty)
    (hV_cover : ⋃ i, (V i : Set Y) = Set.univ)
    (hV_good : ∀ s : Finset ι, s.Nonempty → ((s.inf V : Opens Y) : Set Y).Nonempty →
      ContractibleSpace ↥((s.inf V : Opens Y) : Set Y))
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) (R : Type u) [Ring R] (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom (openCoverNerveInclusion U hU V hV f hf).realizationMap) ≫
        (nerveHomologyIso V hV hV_cover hV_good R n).hom =
      (nerveHomologyIso U hU hU_cover hU_good R n).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f :=
  nerveHomologyIsoOfAcyclic_hom_naturality R U hU hU_cover _ V hV hV_cover _ f hf n

/-- If a map of spaces carrying a good open cover `U` into a good open cover `V` induces an
isomorphism on `H_n(-; R)`, then the induced nerve inclusion also induces an isomorphism on
`H_n(-; R)`. -/
theorem isIso_singularHomology_map_nerveInclusion_of_isIso
    (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hU_cover : ⋃ i, (U i : Set X) = Set.univ)
    (hU_good : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      ContractibleSpace ↥((s.inf U : Opens X) : Set X))
    (V : ι → Opens Y) (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty)
    (hV_cover : ⋃ i, (V i : Set Y) = Set.univ)
    (hV_good : ∀ s : Finset ι, s.Nonempty → ((s.inf V : Opens Y) : Set Y).Nonempty →
      ContractibleSpace ↥((s.inf V : Opens Y) : Set Y))
    (f : X ⟶ Y) (hf : ∀ i, Set.MapsTo f (U i) (V i)) (R : Type u) [Ring R] (n : ℕ)
    [IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map f)] :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
      (TopCat.ofHom (openCoverNerveInclusion U hU V hV f hf).realizationMap)) := by
  have hsq := nerveHomologyIso_hom_naturality U hU hU_cover hU_good V hV hV_cover hV_good f hf R n
  have hcomp : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
        (TopCat.ofHom (openCoverNerveInclusion U hU V hV f hf).realizationMap) ≫
      (nerveHomologyIso V hV hV_cover hV_good R n).hom) := by
    rw [hsq]; infer_instance
  exact IsIso.of_isIso_comp_right _ (nerveHomologyIso V hV hV_cover hV_good R n).hom

/-- If a homotopy equivalence `e : X ≃ₕ Y` carries a good open cover `U` into a good open cover
`V`, then the induced nerve inclusion induces an isomorphism on `H_n(-; R)` in every degree `n`. -/
theorem isIso_singularHomology_map_nerveInclusion_of_homotopyEquiv
    (U : ι → Opens X) (hU : ∀ i, ((U i : Opens X) : Set X).Nonempty)
    (hU_cover : ⋃ i, (U i : Set X) = Set.univ)
    (hU_good : ∀ s : Finset ι, s.Nonempty → ((s.inf U : Opens X) : Set X).Nonempty →
      ContractibleSpace ↥((s.inf U : Opens X) : Set X))
    (V : ι → Opens Y) (hV : ∀ i, ((V i : Opens Y) : Set Y).Nonempty)
    (hV_cover : ⋃ i, (V i : Set Y) = Set.univ)
    (hV_good : ∀ s : Finset ι, s.Nonempty → ((s.inf V : Opens Y) : Set Y).Nonempty →
      ContractibleSpace ↥((s.inf V : Opens Y) : Set Y))
    (e : ContinuousMap.HomotopyEquiv X Y) (he : ∀ i, Set.MapsTo e (U i) (V i))
    (R : Type u) [Ring R] (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
      (TopCat.ofHom
        (openCoverNerveInclusion U hU V hV (TopCat.ofHom e.toFun) he).realizationMap)) := by
  have : IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
      (TopCat.ofHom e.toFun)) := by
    refine ⟨((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
        (TopCat.ofHom e.invFun), ?_, ?_⟩
    · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)) X]
      exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (f := TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (g := 𝟙 X)
        e.left_inv.some (ModuleCat.of R R) n
    · rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)) Y]
      exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
        (f := TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (g := 𝟙 Y)
        e.right_inv.some (ModuleCat.of R R) n
  exact isIso_singularHomology_map_nerveInclusion_of_isIso U hU hU_cover hU_good
    V hV hV_cover hV_good (TopCat.ofHom e.toFun) he R n

end NerveTheorem

/-! ### Order-free nerve theorem for open families in an ambient topological space -/

section OpenFamilyUnion

@[instance_reducible]
private def canonicalLinearOrder (ι : Type u) : LinearOrder ι :=
  let : DecidableRel (WellOrderingRel (α := ι)) := Classical.decRel _
  linearOrderOfSTO WellOrderingRel

private def familyOpens {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) : ι → Opens (TopCat.of ↥(⋃ i, U i)) :=
  fun i ↦ ⟨Subtype.val ⁻¹' U i, (hopen i).preimage continuous_subtype_val⟩

private lemma familyOpens_nonempty {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty) (i : ι) :
    ((familyOpens U hopen i : Opens (TopCat.of ↥(⋃ i, U i))) : Set ↥(⋃ i, U i)).Nonempty :=
  let ⟨x, hx⟩ := hU i
  ⟨⟨x, Set.mem_iUnion.mpr ⟨i, hx⟩⟩, hx⟩

private lemma familyOpens_cover {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) :
    ⋃ i, ((familyOpens U hopen i : Opens (TopCat.of ↥(⋃ i, U i))) : Set ↥(⋃ i, U i)) =
      Set.univ := by
  ext ⟨x, hx⟩
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact ⟨i, hi⟩

private lemma mem_familyOpens_finset_inf {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) (s : Finset ι) (y : ↥(⋃ i, U i)) :
    y ∈ ((s.inf (familyOpens U hopen) : Opens (TopCat.of ↥(⋃ i, U i))) : Set ↥(⋃ i, U i)) ↔
      y.1 ∈ ⋂ i ∈ s, U i := by
  rw [Opens.coe_finset_inf]
  simp only [Finset.inf_eq_iInf, Set.iInf_eq_iInter, Set.mem_iInter, Function.comp_apply,
    familyOpens, Opens.coe_mk, Set.mem_preimage]

private lemma nerve_eq_openCoverNerve {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty) :
    nerve U hU =
      openCoverNerve (familyOpens U hopen) (familyOpens_nonempty U hopen hU) := by
  ext σ
  change σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty ↔
    σ.Nonempty ∧ ((σ.inf (familyOpens U hopen) : Opens (TopCat.of ↥(⋃ i, U i))) :
      Set ↥(⋃ i, U i)).Nonempty
  constructor
  · rintro ⟨⟨i, hi⟩, x, hx⟩
    exact ⟨⟨i, hi⟩, ⟨x, Set.mem_iUnion.mpr ⟨i, (Set.mem_iInter₂.mp hx) i hi⟩⟩,
      (mem_familyOpens_finset_inf U hopen σ _).mpr hx⟩
  · rintro ⟨hσ, y, hy⟩
    exact ⟨hσ, y.1, (mem_familyOpens_finset_inf U hopen σ y).mp hy⟩

private lemma familyOpens_inf_contractible {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i))
    (hgood : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i))
    (s : Finset ι) (hs : s.Nonempty)
    (hne : ((s.inf (familyOpens U hopen) : Opens (TopCat.of ↥(⋃ i, U i))) :
      Set ↥(⋃ i, U i)).Nonempty) :
    ContractibleSpace ↥((s.inf (familyOpens U hopen) : Opens (TopCat.of ↥(⋃ i, U i))) :
      Set ↥(⋃ i, U i)) := by
  have hne' : (⋂ i ∈ s, U i).Nonempty :=
    let ⟨y, hy⟩ := hne; ⟨y.1, (mem_familyOpens_finset_inf U hopen s y).mp hy⟩
  have : ContractibleSpace ↥(⋂ i ∈ s, U i) := hgood s hs hne'
  obtain ⟨i₀, hi₀⟩ := hs
  let e : ↥(⋂ i ∈ s, U i) ≃ₜ
      ↥((s.inf (familyOpens U hopen) : Opens (TopCat.of ↥(⋃ i, U i))) : Set ↥(⋃ i, U i)) :=
    { toFun := fun x ↦
        ⟨⟨x.1, Set.mem_iUnion.mpr ⟨i₀, (Set.mem_iInter₂.mp x.2) i₀ hi₀⟩⟩,
          (mem_familyOpens_finset_inf U hopen s _).mpr x.2⟩
      invFun := fun y ↦ ⟨y.1.1, (mem_familyOpens_finset_inf U hopen s y.1).mp y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  exact e.symm.contractibleSpace

@[reassoc]
private lemma eqToHom_realizationMap_naturality {ι : Type u}
    {K₁ K₁' K₂ K₂' : AbstractSimplicialComplex ι}
    (h₁ : K₁ = K₁') (h₂ : K₂ = K₂') (h12 : K₁ ≤ K₂) (h12' : K₁' ≤ K₂')
    (R : Type u) [Ring R] (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap h12,
            AbstractSimplicialComplex.continuous_realizationMap h12⟩) ≫
        eqToHom (congrArg (fun K ↦
          ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
            (TopCat.of (Realization K))) h₂) =
      eqToHom (congrArg (fun K ↦
          ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
            (TopCat.of (Realization K))) h₁) ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap h12',
            AbstractSimplicialComplex.continuous_realizationMap h12'⟩) := by
  subst h₁; subst h₂; simp

/-- **The Homological Nerve Theorem for a union of open sets in an ambient space** (requiring no
`LinearOrder` on the index type `ι`). -/
def nerveHomologyIsoUnion {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty)
    (hgood : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i))
    (R : Type u) [Ring R] (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization (nerve U hU))) ≅
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (TopCat.of ↥(⋃ i, U i)) :=
  let : LinearOrder ι := canonicalLinearOrder ι
  eqToIso (congrArg (fun K ↦
      ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
        (TopCat.of (Realization K)))
      (nerve_eq_openCoverNerve U hopen hU)) ≪≫
    nerveHomologyIso (familyOpens U hopen) (familyOpens_nonempty U hopen hU)
      (familyOpens_cover U hopen) (familyOpens_inf_contractible U hopen hgood) R n

/-- **Naturality of the union nerve isomorphism under pointwise inclusions `U i ⊆ V i`** (requiring
no `LinearOrder` on `ι`). -/
@[reassoc]
theorem nerveHomologyIsoUnion_hom_naturality {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hU_open : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty)
    (hU_good : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i))
    (V : ι → Set Z) (hV_open : ∀ i, IsOpen (V i)) (hV : ∀ i, (V i).Nonempty)
    (hV_good : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, V i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, V i))
    (hUV : ∀ i, U i ⊆ V i) (R : Type u) [Ring R] (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap (nerve_mono hU hV hUV),
            AbstractSimplicialComplex.continuous_realizationMap _⟩) ≫
        (nerveHomologyIsoUnion V hV_open hV hV_good R n).hom =
      (nerveHomologyIsoUnion U hU_open hU hU_good R n).hom ≫
        ((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
          (TopCat.ofHom ⟨Set.inclusion (Set.iUnion_mono hUV),
            continuous_inclusion (Set.iUnion_mono hUV)⟩) := by
  let : LinearOrder ι := canonicalLinearOrder ι
  let incTop : TopCat.of ↥(⋃ i, U i) ⟶ TopCat.of ↥(⋃ i, V i) :=
    TopCat.ofHom ⟨Set.inclusion (Set.iUnion_mono hUV), continuous_inclusion (Set.iUnion_mono hUV)⟩
  have hmaps : ∀ i, Set.MapsTo incTop (familyOpens U hU_open i) (familyOpens V hV_open i) :=
    fun i _ hx ↦ hUV i hx
  have hnat := nerveHomologyIso_hom_naturality
    (familyOpens U hU_open) (familyOpens_nonempty U hU_open hU) (familyOpens_cover U hU_open)
    (familyOpens_inf_contractible U hU_open hU_good)
    (familyOpens V hV_open) (familyOpens_nonempty V hV_open hV) (familyOpens_cover V hV_open)
    (familyOpens_inf_contractible V hV_open hV_good) incTop hmaps R n
  have hmap_eq :
      TopCat.ofHom (openCoverNerveInclusion (familyOpens U hU_open)
          (familyOpens_nonempty U hU_open hU) (familyOpens V hV_open)
          (familyOpens_nonempty V hV_open hV) incTop hmaps).realizationMap =
        TopCat.ofHom ⟨AbstractSimplicialComplex.realizationMap
            (openCoverNerve_le (familyOpens U hU_open) (familyOpens_nonempty U hU_open hU)
              (familyOpens V hV_open) (familyOpens_nonempty V hV_open hV) incTop hmaps),
          AbstractSimplicialComplex.continuous_realizationMap _⟩ :=
    TopCat.hom_ext (ContinuousMap.ext fun x ↦
      congrFun (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_inclusion _) x)
  rw [hmap_eq] at hnat
  dsimp only [nerveHomologyIsoUnion, Iso.trans_hom, eqToIso.hom]
  rw [eqToHom_realizationMap_naturality_assoc
    (nerve_eq_openCoverNerve U hU_open hU)
    (nerve_eq_openCoverNerve V hV_open hV)
    (nerve_mono hU hV hUV)
    (openCoverNerve_le _ _ _ _ incTop hmaps) R n, hnat, Category.assoc]

/-- If the union `⋃ i, U i` of a good open family has vanishing `n`-th singular homology, then so
does the geometric realization of its nerve `|nerve U hU|`. -/
theorem isZero_singularHomology_nerve_of_isZero_union
    {Z : Type u} [TopologicalSpace Z] {ι : Type u}
    (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i)) (hU : ∀ i, (U i).Nonempty)
    (hgood : ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      ContractibleSpace ↥(⋂ i ∈ s, U i))
    (R : Type u) [Ring R] (n : ℕ)
    (hzero : IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of ↥(⋃ i, U i)))) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).obj
      (TopCat.of (Realization (nerve U hU)))) :=
  hzero.of_iso (nerveHomologyIsoUnion U hopen hU hgood R n)

end OpenFamilyUnion

end AbstractSimplicialComplex
