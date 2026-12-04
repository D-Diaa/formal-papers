/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.Geometry.Manifold.Orientation.Basic

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
import TauCeti.AlgebraicTopology.Singular.DirectedUnion
import TauCeti.AlgebraicTopology.Singular.Empty
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import TauCeti.AlgebraicTopology.Singular.LocalHomology.TopHomology
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Basic
import TauCeti.AlgebraicTopology.Singular.Reduced
import TauCeti.Geometry.Manifold.Instances.MappingTorus.Orientation
import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
import TauCeti.Geometry.Manifold.Orientation.LinearEquiv
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.Orientation.Sphere
import TauCeti.Geometry.Sphere.Connected

/-!
# Top Singular Homology of Topological and Smooth Manifolds

This module characterizes compactness and orientability of connected Hausdorff boundaryless
manifolds via their top-dimensional singular homology, completing the homological classification
beyond the compact oriented fundamental-class theory in `TauCeti`.

## Main definitions

* `PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.Manifold.Orientation.`
  `ofHomologicalOrientation` and `...Manifold.Orientation.toHomologicalOrientationEquiv`:
  bijection between smooth and homological orientations in positive dimension.
* `PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.homotopyEquivProdReal`: canonical
  homotopy equivalence `X ≃ₕ X × ℝ`.
* `PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.`
  `singularHomologyIsoOfProdRealHomotopyEquiv`:
  singular homology isomorphism induced by a homotopy equivalence `M × ℝ ≃ₕ N × ℝ`.

## Main results

* `PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.isZero_singularHomology_of_gt`:
  singular homology `Hₖ(M; N)` of a Hausdorff topological `n`-manifold vanishes for all `k > n`,
  without compactness or connectedness hypotheses.
* `PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.`
  `isZero_singularHomology_of_not_compactSpace`:
  top singular homology `Hₙ(M; N)` of a connected noncompact Hausdorff topological `n`-manifold
  vanishes for any module of coefficients.
* `PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.`
  `compactSpace_of_not_isZero_singularHomology`:
  a connected Hausdorff topological `n`-manifold with nonvanishing top singular homology is
  compact.
* `PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.`
  `nonempty_homologicalOrientation_of_not_isZero_singularHomology`:
  a compact connected Hausdorff topological `n`-manifold with `Hₙ(M; ℤ) ≠ 0` admits a homological
  orientation.
* `PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.orientable_of_homologicalOrientation`
  and `...orientable_iff_nonempty_homologicalOrientation`:
  equivalence between smooth and homological orientability for boundaryless `C¹` manifolds.
* `PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.`
  `compactSpace_and_orientable_iff_not_isZero_singularHomology` and
  `...compactSpace_and_orientable_iff_nonempty_singularHomologyIso`:
  a connected Hausdorff boundaryless `C¹` `n`-manifold `M` is compact and orientable iff
  `Hₙ(M; ℤ) ≠ 0` iff `Hₙ(M; ℤ) ≅ ℤ`.
* `PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology.`
  `compactSpace_and_orientable_of_prod_real_homotopyEquiv` and
  `...compactSpace_and_orientable_of_prod_real_homeomorph`:
  if `M × ℝ ≃ₕ N × ℝ` (or `M × ℝ ≃ₜ N × ℝ`) with `N` a closed orientable `n`-manifold, then `M` is
  also compact and orientable.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`.
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics, vol. 218,
  Springer, New York, 2012, `doi:10.1007/978-1-4419-9982-5`.
* G. E. Bredon, *Topology and Geometry*, Graduate Texts in Mathematics, vol. 139, Springer,
  New York, 1993, `doi:10.1007/978-1-4757-6848-0`.
* A. Dold, *Lectures on Algebraic Topology*, Classics in Mathematics, Springer, Berlin, 1995,
  `doi:10.1007/978-3-642-67821-9`.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Module Set Topology
open scoped Manifold

universe w u

namespace PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology

open TauCeti

section NoncompactVanishing

variable {Λ : Type w} [Ring Λ] (N : ModuleCat.{w} Λ)

/-- Singular homology of an empty topological space vanishes in every degree. -/
private lemma isZero_singularHomology_of_isEmpty {C : Type*} [Category C] [HasCoproducts.{w} C]
    [Abelian C] (R : C) (X : TopCat.{w}) [IsEmpty X] (k : ℕ) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor C k).obj R).obj X) := by
  cases k with
  | zero => exact isZero_singularHomologyFunctor_zero_of_isEmpty R X
  | succ k =>
    exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C (k + 1) R X
      k.succ_ne_zero

/-- Every singular homology class of a topological space with module coefficients is pushed forward
from some compact subspace. -/
private lemma exists_isCompact_singularHomology_mem_range {M : Type w} [TopologicalSpace M]
    (k : ℕ) (γ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj
      (TopCat.of M))) :
    ∃ (K : Set M), IsCompact K ∧
      ∃ γK : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj
        (TopCat.of K)),
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).map
          (TopCat.ofHom (ContinuousMap.subtypeVal K))) γK = γ := by
  have : IsDirected {K : Set M // IsCompact K} (· ≤ ·) :=
    ⟨fun K₁ K₂ ↦ ⟨⟨K₁.1 ∪ K₂.1, K₁.2.union K₂.2⟩, subset_union_left, subset_union_right⟩⟩
  have : Nonempty {K : Set M // IsCompact K} := ⟨⟨∅, isCompact_empty⟩⟩
  let F : {K : Set M // IsCompact K} ⥤ TopCat.{w} :=
    { obj K := TopCat.of K.1
      map {K₁ K₂} f := TopCat.ofHom (ContinuousMap.inclusion (show K₁.1 ⊆ K₂.1 from f.le)) }
  let c : Cocone F :=
    { pt := TopCat.of M
      ι := { app K := TopCat.ofHom (ContinuousMap.subtypeVal K.1) } }
  have hc : ∀ K : {K : Set M // IsCompact K}, IsEmbedding (c.ι.app K) :=
    fun _ ↦ IsEmbedding.subtypeVal
  have hK : ∀ K : Set c.pt, IsCompact K →
      ∃ j : {K : Set M // IsCompact K}, K ⊆ range (c.ι.app j) :=
    fun K hKc ↦ ⟨⟨K, hKc⟩, fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hcol := isColimitMapCoconeSingularHomology N k c hc hK
  obtain ⟨K, γK, hγK⟩ := Concrete.isColimit_exists_rep _ hcol γ
  exact ⟨K.1, K.2, γK, hγK⟩

/-- Unified vanishing step: on a Hausdorff topological `n`-manifold `M`, a class `γ ∈ Hₖ(M; N)`
in degree `k ≥ n` vanishes if, whenever `γ` is supported on a compact set `K` contained in an open
set `U` with compact closure `A = closure U`, the image of `γ` in `Hₖ(M, M ∖ A; N)` vanishes. -/
private lemma eq_zero_of_compact_closure_localHomology_eq_zero {M E : Type w} [TopologicalSpace M]
    [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] {n k : ℕ} (hn : finrank ℝ E = n) (hk : n ≤ k)
    (γ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj
      (TopCat.of M)))
    (hvanish : ∀ (K U : Set M), IsCompact K → IsOpen U → K ⊆ U → IsCompact (closure U) →
      (∃ γK : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj
          (TopCat.of K)),
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).map
          (TopCat.ofHom (ContinuousMap.subtypeVal K))) γK = γ) →
      ((TopPair.ofSubset ((closure U)ᶜ : Set (TopCat.of M))).singularHomologyπ N k).hom γ = 0) :
    γ = 0 := by
  have := ChartedSpace.locallyCompactSpace E M
  obtain ⟨K, hKc, γK, rfl⟩ := exists_isCompact_singularHomology_mem_range N k γ
  obtain ⟨L, hLc, hKL⟩ := exists_compact_superset hKc
  set U : Set M := interior L
  have hUo : IsOpen U := isOpen_interior
  have hKU : K ⊆ U := hKL
  set A : Set M := closure U
  have hAL : A ⊆ L := closure_minimal interior_subset hLc.isClosed
  have hAc : IsCompact A := hLc.of_isClosed_subset isClosed_closure hAL
  set F : Set M := A \ U
  have hFc : IsCompact F := hAc.inter_right hUo.isClosed_compl
  set γ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj
      (TopCat.of M)) :=
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).map
      (TopCat.ofHom (ContinuousMap.subtypeVal K))) γK
  have hγA : ((TopPair.ofSubset (Aᶜ : Set (TopCat.of M))).singularHomologyπ N k).hom γ = 0 :=
    hvanish K U hKc hUo hKU hAc ⟨γK, rfl⟩
  -- Step 1: By exactness of the pair `(M, M \ A)`, `γ` lifts to `γ' ∈ Hₖ(M \ A; N)`.
  have hexA := (TopPair.ofSubset (Aᶜ : Set (TopCat.of M))).singularHomology_exact_space N k
  rw [ShortComplex.moduleCat_exact_iff] at hexA
  obtain ⟨γ', hγ'⟩ := hexA γ hγA
  -- Step 2: `γ` also lifts to `γU ∈ Hₖ(U; N)` via `K ⊆ U`.
  let γU : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj
      (TopCat.of U)) :=
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).map
      (TopCat.ofHom (ContinuousMap.inclusion hKU))) γK
  -- Step 3: Push both `γU` and `γ'` into `Hₖ(M \ F; N)` using `U ⊆ M \ F` and `Aᶜ ⊆ M \ F`.
  have hUF : U ⊆ Fᶜ := fun x hx hxF ↦ hxF.2 hx
  have hAF : Aᶜ ⊆ Fᶜ := fun x hx hxF ↦ hx hxF.1
  let P_F := TopPair.ofSubset (Fᶜ : Set (TopCat.of M))
  have hFzero : IsZero (localHomology N F (k + 1)) :=
    isZero_localHomology_of_isCompact N hn hFc (by lia)
  have hmonoF : Mono (SSet.homologyMap (TopCat.toSSet.map P_F.map) N k) :=
    P_F.mono_homologyMap_map_of_isZero N hFzero
  -- Open cover of `M \ F` by the disjoint open subsets corresponding to `U` and `M \ A`.
  let U' : Set (Fᶜ : Set M) := Subtype.val ⁻¹' U
  let V' : Set (Fᶜ : Set M) := Subtype.val ⁻¹' Aᶜ
  have hU'o : IsOpen U' := hUo.preimage continuous_subtype_val
  have hV'o : IsOpen V' := isClosed_closure.isOpen_compl.preimage continuous_subtype_val
  have hU'V' : U' ∪ V' = univ :=
    eq_univ_iff_forall.2 fun ⟨x, hx⟩ ↦ by
      by_cases hxA : x ∈ A
      · left
        by_contra hxU
        exact hx ⟨hxA, hxU⟩
      · exact Or.inr hxA
  have hdisj : IsEmpty ↥(U' ∩ V') := ⟨fun y ↦ y.2.2 (subset_closure y.2.1)⟩
  -- Pull `γU` and `γ'` to `Hₖ(U')` and `Hₖ(V')`.
  let iU' : TopCat.of U ⟶ TopCat.of ↥U' :=
    TopCat.ofHom ⟨fun x ↦ ⟨⟨x.1, hUF x.2⟩, x.2⟩, by fun_prop⟩
  let iV' : TopCat.of ↥(Aᶜ : Set M) ⟶ TopCat.of ↥V' :=
    TopCat.ofHom ⟨fun x ↦ ⟨⟨x.1, hAF x.2⟩, x.2⟩, by fun_prop⟩
  let aU' : ((TopCat.toSSet.obj (TopCat.of ↥U')).homology N k : ModuleCat.{w} Λ) :=
    SSet.homologyMap (TopCat.toSSet.map iU') N k γU
  let aV' : ((TopCat.toSSet.obj (TopCat.of ↥V')).homology N k : ModuleCat.{w} Λ) :=
    SSet.homologyMap (TopCat.toSSet.map iV') N k γ'
  -- Check that the images of `aU'` and `aV'` in `Hₖ(M \ F)` map to `γ` in `Hₖ(M)`.
  have hU'map :
      SSet.homologyMap (TopCat.toSSet.map P_F.map) N k
        (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U'))) N k
          aU') = γ := by
    have hcomp :
        (TopCat.ofHom (ContinuousMap.inclusion hKU) ≫ iU' ≫
          TopCat.ofHom (ContinuousMap.subtypeVal U') ≫
          TopCat.ofHom (ContinuousMap.subtypeVal Fᶜ) : TopCat.of K ⟶ TopCat.of M) =
          TopCat.ofHom (ContinuousMap.subtypeVal K) := by
      ext x
      rfl
    have h1 := ConcreteCategory.congr_hom
      (show SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.inclusion hKU))) N k ≫
          SSet.homologyMap (TopCat.toSSet.map iU') N k ≫
          SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U'))) N k ≫
          SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal Fᶜ))) N k =
          SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal K))) N k by
        simp only [← SSet.homologyMap_comp, ← Functor.map_comp, hcomp]) γK
    exact h1
  have hV'map :
      SSet.homologyMap (TopCat.toSSet.map P_F.map) N k
        (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V'))) N k
          aV') = γ := by
    have hcomp :
        (iV' ≫ TopCat.ofHom (ContinuousMap.subtypeVal V') ≫
          TopCat.ofHom (ContinuousMap.subtypeVal Fᶜ) :
          TopCat.of ↥(Aᶜ : Set M) ⟶ TopCat.of M) =
          TopCat.ofHom (ContinuousMap.subtypeVal Aᶜ) := by
      ext x
      rfl
    have h1 := ConcreteCategory.congr_hom
      (show SSet.homologyMap (TopCat.toSSet.map iV') N k ≫
          SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V'))) N k ≫
          SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal Fᶜ))) N k =
          SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal Aᶜ))) N k by
        simp only [← SSet.homologyMap_comp, ← Functor.map_comp, hcomp]) γ'
    exact h1.trans hγ'
  -- Step 4: By injectivity of `Hₖ(M \ F) ⟶ Hₖ(M)`, the two classes agree in `Hₖ(M \ F)`.
  have heqF :
      SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U'))) N k aU' =
        SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V'))) N k aV' :=
    (ModuleCat.mono_iff_injective _).1 hmonoF (hU'map.trans hV'map.symm)
  -- Step 5: Mayer–Vietoris for the disjoint open cover `U' ∪ V' = M \ F` gives `aU' = 0`.
  have hexMV := TopCat.mayerVietoris_exact₂ (X := TopCat.of ↥(Fᶜ : Set M)) N hU'o hV'o hU'V' k
  have hzeroInter : IsZero ((TopCat.toSSet.obj (TopCat.of ↥(U' ∩ V'))).homology N k) :=
    isZero_singularHomology_of_isEmpty N (TopCat.of ↥(U' ∩ V')) k
  have hmonoMV : Mono (SSet.mayerVietorisFromBiprod N
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U')))
      (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V'))) k) :=
    hexMV.mono_g (hzeroInter.eq_of_src _ _)
  let HU' := (TopCat.toSSet.obj (TopCat.of ↥U')).homology N k
  let HV' := (TopCat.toSSet.obj (TopCat.of ↥V')).homology N k
  let w : (HU' ⊞ HV' : ModuleCat.{w} Λ) :=
    (biprod.inl : HU' ⟶ HU' ⊞ HV') aU' - (biprod.inr : HV' ⟶ HU' ⊞ HV') aV'
  have hw0 :
      SSet.mayerVietorisFromBiprod N
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal U')))
        (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal V'))) k w = 0 := by
    simp only [w, HU', HV', map_sub, ← ConcreteCategory.comp_apply,
      SSet.inl_mayerVietorisFromBiprod, SSet.inr_mayerVietorisFromBiprod, heqF, sub_self]
  have hw : w = 0 := (ModuleCat.mono_iff_injective _).1 hmonoMV (hw0.trans (map_zero _).symm)
  have haU' : aU' = 0 := by
    have hfst := congrArg (biprod.fst : HU' ⊞ HV' ⟶ HU') hw
    simpa [w, HU', HV', ← ConcreteCategory.comp_apply] using hfst
  rw [← hU'map, haU', map_zero]
  exact map_zero (SSet.homologyMap (TopCat.toSSet.map P_F.map) N k).hom

/-- **Singular homology of a topological manifold vanishes above its dimension.**
For any Hausdorff space `M` modelled on a real normed space `E` of finite dimension `n`
(not necessarily compact or connected) and any coefficient module `N`, `Hₖ(M; N) = 0` for
every `k > n`. -/
theorem isZero_singularHomology_of_gt {M E : Type w} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n k : ℕ} (hn : finrank ℝ E = n) (hk : n < k) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj
      (TopCat.of M)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun α β ↦ ?_⟩
  have hsub : ∀ γ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) k).obj N).obj
      (TopCat.of M)), γ = 0 := fun γ ↦
    eq_zero_of_compact_closure_localHomology_eq_zero N hn hk.le γ fun _ _ _ _ _ hAc _ ↦
      (ModuleCat.subsingleton_of_isZero (isZero_localHomology_of_isCompact N hn hAc hk)).elim _ _
  exact (hsub α).trans (hsub β).symm

/-- **Top singular homology vanishes on connected noncompact topological manifolds.**
For any connected noncompact Hausdorff space `M` modelled on a real normed space `E` of finite
dimension `n`, and any coefficient module `N`, `Hₙ(M; N) = 0`. -/
theorem isZero_singularHomology_of_not_compactSpace {M E : Type w} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ} (hn : finrank ℝ E = n)
    (hM : ¬ CompactSpace M) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) n).obj N).obj
      (TopCat.of M)) := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := M)
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun α β ↦ ?_⟩
  have hsub : ∀ γ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) n).obj N).obj
      (TopCat.of M)), γ = 0 := fun γ ↦ by
    refine eq_zero_of_compact_closure_localHomology_eq_zero N hn le_rfl γ
      fun K U _ _ hKU hAc ⟨γK, hγK⟩ ↦ ?_
    set A : Set M := closure U
    -- Since `M` is not compact and `A` is compact, there is a point `x₀ ∉ A`.
    have hAne : A ≠ univ := fun h ↦ hM (isCompact_univ_iff.1 (h ▸ hAc))
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : M, x₀ ∉ A := by
      by_contra hall
      push Not at hall
      exact hAne (eq_univ_of_forall hall)
    -- Since `K ⊆ U ⊆ A ⊆ {x₀}ᶜ`, the class `γ` maps to `0` in `Hₙ(M, M ∖ {x₀}; N)`.
    have hKx₀ : K ⊆ ({x₀}ᶜ : Set M) := fun x hx hxeq ↦
      hx₀ (subset_closure (hKU (hxeq ▸ hx)))
    have hγx₀ :
        ((TopPair.ofSubset ({x₀}ᶜ : Set (TopCat.of M))).singularHomologyπ N n).hom γ = 0 := by
      let P₀ := TopPair.ofSubset ({x₀}ᶜ : Set (TopCat.of M))
      let iKx₀ : TopCat.of K ⟶ P₀.snd := TopCat.ofHom (ContinuousMap.inclusion hKx₀)
      have hfac : (TopCat.ofHom (ContinuousMap.subtypeVal K) : TopCat.of K ⟶ P₀.fst) =
          iKx₀ ≫ P₀.map := by
        ext x
        rfl
      have hγ' : SSet.homologyMap (TopCat.toSSet.map P₀.map) N n
          (SSet.homologyMap (TopCat.toSSet.map iKx₀) N n γK) = γ := by
        have h1 := ConcreteCategory.congr_hom
          (show SSet.homologyMap (TopCat.toSSet.map iKx₀) N n ≫
              SSet.homologyMap (TopCat.toSSet.map P₀.map) N n =
              SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.subtypeVal K) :
                TopCat.of K ⟶ P₀.fst)) N n by
            simp only [← SSet.homologyMap_comp, ← Functor.map_comp, hfac]; rfl) γK
        exact h1.trans hγK
      rw [← hγ']
      exact (ConcreteCategory.comp_apply _ _ _).symm.trans
        (ConcreteCategory.congr_hom (P₀.homologyMap_comp_singularHomologyπ N n) _)
    -- Relate restrictions to `{x}` through the global class `γuniv ∈ Hₙ(M, M ∖ M; N)`.
    let γuniv : (localHomology N (univ : Set M) n : ModuleCat.{w} Λ) :=
      ((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ N n).hom γ
    have hrest (S : Set M) :
        localHomologyRestriction N (subset_univ S) n γuniv =
          ((TopPair.ofSubset (Sᶜ : Set (TopCat.of M))).singularHomologyπ N n).hom γ := by
      have h := TopPair.singularHomologyπ_comp_singularHomologyMap_ofSubsetMap_id N
        (X := TopCat.of M) (S := Sᶜ) (S' := (univ : Set M)ᶜ)
        (compl_subset_compl.2 (subset_univ S)) n
      rw [← localHomologyRestriction_def N (subset_univ S) n] at h
      exact (ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom h γ)
    -- By local homology detection on compact `A`, it suffices to check restriction to each `x ∈ A`.
    refine eq_zero_of_forall_localHomologyRestriction_eq_zero N hn hAc _ fun x hx ↦ ?_
    rw [← hrest A, localHomologyRestriction_comp_apply]
    let p : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x :=
      Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)
    have ht := localHomologyRestriction_univ_comp_localHomologyTransport N (E := E) n p
    rw [← ConcreteCategory.congr_hom ht γuniv, ConcreteCategory.comp_apply, hrest {x₀}, hγx₀,
      map_zero]
  exact (hsub α).trans (hsub β).symm

/-- A connected Hausdorff topological `n`-manifold with nonvanishing top singular homology is
compact. -/
theorem compactSpace_of_not_isZero_singularHomology {M E : Type w} [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ} (hn : finrank ℝ E = n)
    (hH : ¬ IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} Λ) n).obj N).obj
      (TopCat.of M))) :
    CompactSpace M := by
  by_contra hM
  exact hH (isZero_singularHomology_of_not_compactSpace N hn hM)

end NoncompactVanishing

section HomologicalOrientability

/-- For an equivalence `E : C ≌ D` of abelian categories with `Type w`-coproducts and a
coefficient object `R : C`, relative simplicial chain complexes commute naturally with
`E.functor`. -/
private def ssetPairChainComplexMapIso {C D : Type*} [Category* C] [Category* D]
    [HasCoproducts.{w} C] [HasCoproducts.{w} D] [Abelian C] [Abelian D]
    (E : C ≌ D) [E.functor.Additive] (R : C) (P : SSetPair.{w}) :
    (E.functor.mapHomologicalComplex (.down ℕ)).obj (P.chainComplex R) ≅
      P.chainComplex (E.functor.obj R) := by
  let F := E.functor
  let Fm := F.mapHomologicalComplex (.down ℕ)
  let α := SSet.chainComplexFunctorObjCompMapIso F R
  have hcF : IsColimit (CokernelCofork.ofπ (Fm.map (P.chainComplexπ R))
      (by rw [← Fm.map_comp, P.chainComplex_condition, Fm.map_zero])) :=
    CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplex R) Fm
  have hcD := P.isColimitCokernelCoforkChainComplex (F.obj R)
  have hcond₁ : Fm.map (SSet.chainComplexMap P.hom R) ≫
      (α.hom.app P.right ≫ P.chainComplexπ (F.obj R)) = 0 := by
    have hnat : Fm.map (SSet.chainComplexMap P.hom R) ≫ α.hom.app P.right =
        α.hom.app P.left ≫ SSet.chainComplexMap P.hom (F.obj R) :=
      α.hom.naturality P.hom
    rw [← Category.assoc, hnat, Category.assoc, P.chainComplex_condition, comp_zero]
  have hcond₂ : SSet.chainComplexMap P.hom (F.obj R) ≫
      (α.inv.app P.right ≫ Fm.map (P.chainComplexπ R)) = 0 := by
    have hnat : SSet.chainComplexMap P.hom (F.obj R) ≫ α.inv.app P.right =
        α.inv.app P.left ≫ Fm.map (SSet.chainComplexMap P.hom R) :=
      α.inv.naturality P.hom
    rw [← Category.assoc, hnat, Category.assoc, ← Fm.map_comp, P.chainComplex_condition,
      Fm.map_zero, comp_zero]
  let c₁ := CokernelCofork.ofπ (α.hom.app P.right ≫ P.chainComplexπ (F.obj R)) hcond₁
  let c₂ := CokernelCofork.ofπ (α.inv.app P.right ≫ Fm.map (P.chainComplexπ R)) hcond₂
  let h : Fm.obj (P.chainComplex R) ⟶ P.chainComplex (F.obj R) := hcF.desc c₁
  let g : P.chainComplex (F.obj R) ⟶ Fm.obj (P.chainComplex R) := hcD.desc c₂
  have h1 : Fm.map (P.chainComplexπ R) ≫ h = α.hom.app P.right ≫ P.chainComplexπ (F.obj R) :=
    hcF.fac c₁ WalkingParallelPair.one
  have h2 : P.chainComplexπ (F.obj R) ≫ g = α.inv.app P.right ≫ Fm.map (P.chainComplexπ R) :=
    hcD.fac c₂ WalkingParallelPair.one
  refine
    { hom := h
      inv := g
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · have : Epi (Fm.map (P.chainComplexπ R)) := Cofork.IsColimit.epi hcF
    have hid : α.hom.app P.right ≫ α.inv.app P.right = 𝟙 (Fm.obj (P.right.chainComplex R)) :=
      α.hom_inv_id_app P.right
    rw [← cancel_epi (Fm.map (P.chainComplexπ R)), Category.comp_id, ← Category.assoc, h1,
      Category.assoc, h2, ← Category.assoc, hid, Category.id_comp]
  · have hid : α.inv.app P.right ≫ α.hom.app P.right = 𝟙 (P.right.chainComplex (F.obj R)) :=
      α.inv_hom_id_app P.right
    rw [← cancel_epi (P.chainComplexπ (F.obj R)), Category.comp_id, ← Category.assoc, h2,
      Category.assoc, h1, ← Category.assoc, hid, Category.id_comp]

@[reassoc]
private lemma ssetPairChainComplexMapIso_π {C D : Type*} [Category* C] [Category* D]
    [HasCoproducts.{w} C] [HasCoproducts.{w} D] [Abelian C] [Abelian D]
    (E : C ≌ D) [E.functor.Additive] (R : C) (P : SSetPair.{w}) :
    (E.functor.mapHomologicalComplex (.down ℕ)).map (P.chainComplexπ R) ≫
        (ssetPairChainComplexMapIso E R P).hom =
      (SSet.chainComplexFunctorObjCompMapIso E.functor R).hom.app P.right ≫
        P.chainComplexπ (E.functor.obj R) := by
  exact IsColimit.fac
    (CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplex R)
      (E.functor.mapHomologicalComplex (.down ℕ))) _ WalkingParallelPair.one

private lemma ssetPairChainComplexMapIso_naturality {C D : Type*} [Category* C] [Category* D]
    [HasCoproducts.{w} C] [HasCoproducts.{w} D] [Abelian C] [Abelian D]
    (E : C ≌ D) [E.functor.Additive] (R : C) {P P' : SSetPair.{w}} (f : P ⟶ P') :
    (E.functor.mapHomologicalComplex (.down ℕ)).map (SSetPair.chainComplexMap f R) ≫
        (ssetPairChainComplexMapIso E R P').hom =
      (ssetPairChainComplexMapIso E R P).hom ≫ SSetPair.chainComplexMap f (E.functor.obj R) := by
  let Fm := E.functor.mapHomologicalComplex (.down ℕ)
  have hcF : IsColimit (CokernelCofork.ofπ (Fm.map (P.chainComplexπ R))
      (by rw [← Fm.map_comp, P.chainComplex_condition, Fm.map_zero])) :=
    CokernelCofork.mapIsColimit _ (P.isColimitCokernelCoforkChainComplex R) Fm
  have : Epi (Fm.map (P.chainComplexπ R)) := Cofork.IsColimit.epi hcF
  rw [← cancel_epi (Fm.map (P.chainComplexπ R)), ← Category.assoc, ← Category.assoc,
    ← Fm.map_comp]
  have hπ : P.chainComplexπ R ≫ SSetPair.chainComplexMap f R =
      SSet.chainComplexMap f.right R ≫ P'.chainComplexπ R :=
    (((SSetPair.chainComplexFunctorπ C).app R).naturality f).symm
  have hπD : P.chainComplexπ (E.functor.obj R) ≫ SSetPair.chainComplexMap f (E.functor.obj R) =
      SSet.chainComplexMap f.right (E.functor.obj R) ≫ P'.chainComplexπ (E.functor.obj R) :=
    (((SSetPair.chainComplexFunctorπ D).app (E.functor.obj R)).naturality f).symm
  have hnat : Fm.map (SSet.chainComplexMap f.right R) ≫
      (SSet.chainComplexFunctorObjCompMapIso E.functor R).hom.app P'.right =
        (SSet.chainComplexFunctorObjCompMapIso E.functor R).hom.app P.right ≫
          SSet.chainComplexMap f.right (E.functor.obj R) :=
    (SSet.chainComplexFunctorObjCompMapIso E.functor R).hom.naturality f.right
  rw [hπ, Fm.map_comp, Category.assoc, ssetPairChainComplexMapIso_π, ← Category.assoc, hnat,
    Category.assoc, ← hπD, ← Category.assoc, ← ssetPairChainComplexMapIso_π]

/-- For an equivalence `E : C ≌ D` of abelian categories with `Type w`-coproducts, relative
simplicial homology commutes naturally with `E.functor`. -/
private def ssetPairHomologyMapIso {C D : Type*} [Category* C] [Category* D]
    [HasCoproducts.{w} C] [HasCoproducts.{w} D] [Abelian C] [Abelian D]
    (E : C ≌ D) [E.functor.Additive] (R : C) (P : SSetPair.{w}) (k : ℕ) :
    E.functor.obj (P.homology R k) ≅ P.homology (E.functor.obj R) k :=
  (((P.chainComplex R).sc k).mapHomologyIso E.functor).symm ≪≫
    HomologicalComplex.homologyMapIso (ssetPairChainComplexMapIso E R P) k

private lemma ssetPairHomologyMapIso_naturality {C D : Type*} [Category* C] [Category* D]
    [HasCoproducts.{w} C] [HasCoproducts.{w} D] [Abelian C] [Abelian D]
    (E : C ≌ D) [E.functor.Additive] (R : C) {P P' : SSetPair.{w}} (f : P ⟶ P') (k : ℕ) :
    E.functor.map (SSetPair.homologyMap f R k) ≫ (ssetPairHomologyMapIso E R P' k).hom =
      (ssetPairHomologyMapIso E R P k).hom ≫ SSetPair.homologyMap f (E.functor.obj R) k := by
  have h1 : E.functor.map (SSetPair.homologyMap f R k) ≫
      (((P'.chainComplex R).sc k).mapHomologyIso E.functor).inv =
        (((P.chainComplex R).sc k).mapHomologyIso E.functor).inv ≫
          HomologicalComplex.homologyMap
            ((E.functor.mapHomologicalComplex (.down ℕ)).map (SSetPair.chainComplexMap f R)) k :=
    ShortComplex.mapHomologyIso_inv_naturality
      ((HomologicalComplex.shortComplexFunctor C (.down ℕ) k).map (SSetPair.chainComplexMap f R))
      E.functor
  have h2 : HomologicalComplex.homologyMap
      ((E.functor.mapHomologicalComplex (.down ℕ)).map (SSetPair.chainComplexMap f R)) k ≫
        HomologicalComplex.homologyMap (ssetPairChainComplexMapIso E R P').hom k =
      HomologicalComplex.homologyMap (ssetPairChainComplexMapIso E R P).hom k ≫
        HomologicalComplex.homologyMap (SSetPair.chainComplexMap f (E.functor.obj R)) k := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ssetPairChainComplexMapIso_naturality]
  exact (Category.assoc _ _ _).symm.trans
    (((h1 =≫ _).trans (Category.assoc _ _ _)).trans
      ((_ ≫= h2).trans (Category.assoc _ _ _).symm))

/-- Compatibility of `localHomologyTransport` with an equivalence of abelian categories and an
isomorphism of coefficient objects. -/
private lemma localHomologyTransport_equiv_naturality {C D : Type*} [Category* C] [Category* D]
    [HasCoproducts.{w} C] [HasCoproducts.{w} D] [Abelian C] [Abelian D]
    (E : C ≌ D) [E.functor.Additive] {R : C} {R' : D} (eR : E.functor.obj R ≅ R')
    {M E_M : Type w} [TopologicalSpace M] [T2Space M]
    [NormedAddCommGroup E_M] [NormedSpace ℝ E_M] [FiniteDimensional ℝ E_M] [ChartedSpace E_M M]
    (k : ℕ) {x y : FundamentalGroupoid M} (f : x ⟶ y) :
    let iso (S : Set M) : E.functor.obj (localHomology R S k) ≅ localHomology R' S k :=
      ssetPairHomologyMapIso E R
          (TopPair.toSSetPair.obj (TopPair.ofSubset (Sᶜ : Set (TopCat.of M)))) k ≪≫
        HomologicalComplex.homologyMapIso
          (((SSetPair.chainComplexFunctor.{w} D).flip.obj
            (TopPair.toSSetPair.obj (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))))).mapIso eR) k
    E.functor.map (localHomologyTransport R M E_M k f) ≫ (iso {y.as}).hom =
      (iso {x.as}).hom ≫ localHomologyTransport R' M E_M k f := by
  intro iso
  have hcoeff {P P' : SSetPair.{w}} (g : P ⟶ P') :
      SSetPair.homologyMap g (E.functor.obj R) k ≫
          (HomologicalComplex.homologyMapIso
            (((SSetPair.chainComplexFunctor.{w} D).flip.obj P').mapIso eR) k).hom =
        (HomologicalComplex.homologyMapIso
          (((SSetPair.chainComplexFunctor.{w} D).flip.obj P).mapIso eR) k).hom ≫
          SSetPair.homologyMap g R' k := by
    dsimp [SSetPair.homologyMap, HomologicalComplex.homologyMapIso]
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (HomologicalComplex.homologyMap · k)
      (((SSetPair.chainComplexFunctor.{w} D).map eR.hom).naturality g)
  have hiso_rest {S T : Set M} (h : S ⊆ T) :
      E.functor.map (localHomologyRestriction R h k) ≫ (iso S).hom =
        (iso T).hom ≫ localHomologyRestriction R' h k := by
    rw [localHomologyRestriction_def, localHomologyRestriction_def]
    dsimp [iso, TopPair.singularHomologyMap]
    rw [← Category.assoc, ssetPairHomologyMapIso_naturality, Category.assoc, hcoeff,
      ← Category.assoc]
  have ht := eq_localHomologyTransport R' (M := M) (E := E_M) k
    (fun {a b} g ↦ (iso {a.as}).inv ≫ E.functor.map (localHomologyTransport R M E_M k g) ≫
      (iso {b.as}).hom)
    (fun {a b c} g₁ g₂ ↦ by
      rw [localHomologyTransport_comp, E.functor.map_comp]
      simp only [Category.assoc, Iso.hom_inv_id_assoc])
    (fun φ K hK hKc hKφ {a b} γ hγ ↦ by
      have h1 : localHomologyRestriction R' (singleton_subset_iff.2 (γ.source ▸ hγ 0)) k ≫
          (iso {a}).inv =
            (iso (φ.symm '' K)).inv ≫
              E.functor.map (localHomologyRestriction R
                (singleton_subset_iff.2 (γ.source ▸ hγ 0)) k) := by
        rw [Iso.comp_inv_eq, Category.assoc, hiso_rest, Iso.inv_hom_id_assoc]
      calc
        localHomologyRestriction R' (singleton_subset_iff.2 (γ.source ▸ hγ 0)) k ≫
            (iso {a}).inv ≫
              E.functor.map (localHomologyTransport R M E_M k
                (Path.Homotopic.Quotient.mk γ :
                  FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b)) ≫
              (iso {b}).hom
          = ((iso (φ.symm '' K)).inv ≫
              E.functor.map (localHomologyRestriction R
                (singleton_subset_iff.2 (γ.source ▸ hγ 0)) k)) ≫
              E.functor.map (localHomologyTransport R M E_M k
                (Path.Homotopic.Quotient.mk γ :
                  FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b)) ≫
              (iso {b}).hom := by rw [← Category.assoc, h1]
        _ = (iso (φ.symm '' K)).inv ≫
              (E.functor.map (localHomologyRestriction R
                (singleton_subset_iff.2 (γ.source ▸ hγ 0)) k ≫
                localHomologyTransport R M E_M k
                  (Path.Homotopic.Quotient.mk γ :
                    FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b)) ≫
              (iso {b}).hom) := by simp only [E.functor.map_comp, Category.assoc]
        _ = (iso (φ.symm '' K)).inv ≫
              (E.functor.map (localHomologyRestriction R
                (singleton_subset_iff.2 (γ.target ▸ hγ 1)) k) ≫ (iso {b}).hom) := by
            rw [localHomologyRestriction_comp_localHomologyTransport R φ hK hKc hKφ γ hγ k]
        _ = localHomologyRestriction R' (singleton_subset_iff.2 (γ.target ▸ hγ 1)) k := by
            rw [hiso_rest, Iso.inv_hom_id_assoc])
    f
  rw [← ht]
  simp only [Iso.hom_inv_id_assoc]

/-- **Top integral homology characterizes homological orientability on closed manifolds.**
If `M` is a compact connected Hausdorff topological `n`-manifold whose top integral singular
homology `Hₙ(M; ℤ)` is nonzero, then `M` admits a homological orientation. -/
theorem nonempty_homologicalOrientation_of_not_isZero_singularHomology
    {M E : Type w} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
    {n : ℕ} (hn : finrank ℝ E = n)
    (hH : ¬ IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{w} ℤ))).obj (TopCat.of M))) :
    Nonempty (HomologicalOrientation M E n) := by
  have := ChartedSpace.locallyPathConnectedSpace E M
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := M)
  obtain ⟨x₀⟩ := ConnectedSpace.toNonempty (α := M)
  -- Pick a local orientation at `x₀`.
  obtain ⟨z₀⟩ : Nonempty (LocalOrientation M x₀ n) := by
    cases n with
    | zero => exact ⟨(exists_localOrientation_of_zero_dim_chart x₀ hn).some⟩
    | succ d => exact ⟨(exists_localOrientation_of_chart x₀ hn).some⟩
  -- Equivalence `ModuleCat.{w} (ULift.{w} ℤ) ≌ ModuleCat.{w} ℤ` to apply `TopHomology.lean`.
  let eRing : ℤ ≃+* ULift.{w} ℤ := ULift.ringEquiv.{0, w}.symm
  let Eqv : ModuleCat.{w} (ULift.{w} ℤ) ≌ ModuleCat.{w} ℤ :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv eRing
  let Zu : ModuleCat.{w} (ULift.{w} ℤ) := ModuleCat.of (ULift.{w} ℤ) (ULift.{w} ℤ)
  let Z0 : ModuleCat.{w} ℤ := ModuleCat.of ℤ (ULift.{w} ℤ)
  let eZ : Eqv.functor.obj Zu ≅ Z0 :=
    (LinearEquiv.refl ℤ (ULift.{w} ℤ)).toModuleIso
  let iso (S : Set M) : Eqv.functor.obj (localHomology Zu S n) ≅ localHomology Z0 S n :=
    ssetPairHomologyMapIso Eqv Zu
        (TopPair.toSSetPair.obj (TopPair.ofSubset (Sᶜ : Set (TopCat.of M)))) n ≪≫
      HomologicalComplex.homologyMapIso
        (((SSetPair.chainComplexFunctor.{w} (ModuleCat.{w} ℤ)).flip.obj
          (TopPair.toSSetPair.obj (TopPair.ofSubset (Sᶜ : Set (TopCat.of M))))).mapIso eZ) n
  -- Step 1: Every loop at `x₀` fixes `z₀`.
  have hloop : ∀ g : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x₀,
      localOrientationTransport M E n g z₀ = z₀ := by
    intro g
    by_contra hne
    -- Since `localOrientationTransport` carries `z₀` to a local orientation, it must be `-z₀`.
    have hneg : localHomologyTransport Z0 M E n g z₀.val = -z₀.val := by
      have hchart := singularHomologyComplSingletonFinrankIso Z0 (chartAt E x₀)
        (mem_chart_source E x₀)
      rw [hn] at hchart
      rcases IsLocalOrientation.eq_or_eq_neg hchart z₀.property
          (localOrientationTransport M E n g z₀).property with h | h
      · exact (hne (Subtype.ext h)).elim
      · rwa [coe_localOrientationTransport] at h
    -- Show `localHomology Zu univ n` is zero, contradicting `hH`.
    have hzeroU : IsZero (localHomology Zu (univ : Set M) n) := by
      rw [ModuleCat.isZero_iff_subsingleton]
      refine ⟨fun α β ↦ ?_⟩
      have hall : ∀ γ : (localHomology Zu (univ : Set M) n : ModuleCat.{w} (ULift.{w} ℤ)),
          γ = 0 := fun γ ↦ by
        let w₀ : (localHomology Z0 {x₀} n : ModuleCat.{w} ℤ) :=
          (iso {x₀}).hom (localHomologyRestriction Zu (subset_univ {x₀}) n γ)
        have hchart := singularHomologyComplSingletonFinrankIso Z0 (chartAt E x₀)
          (mem_chart_source E x₀)
        rw [hn] at hchart
        obtain ⟨c, hc⟩ := (isLocalOrientation_iff _ _ _).1 z₀.property w₀
        -- `w₀` is fixed by `localHomologyTransport Z0 M E n g`.
        have hfixU :
            localHomologyTransport Zu M E n g (localHomologyRestriction Zu (subset_univ {x₀}) n γ) =
              localHomologyRestriction Zu (subset_univ {x₀}) n γ :=
          (mem_range_localHomologySystemCone_π_app_iff Zu hn (.mk x₀) _).1 ⟨γ, rfl⟩ g
        have hfix0 : localHomologyTransport Z0 M E n g w₀ = w₀ := by
          have hnat := ConcreteCategory.congr_hom
            (localHomologyTransport_equiv_naturality Eqv eZ (M := M) (E_M := E) n g)
            (localHomologyRestriction Zu (subset_univ {x₀}) n γ)
          exact hnat.symm.trans (congrArg (iso {x₀}).hom hfixU)
        have h2c : (2 * c) • z₀.val = 0 := by
          have h1 : localHomologyTransport Z0 M E n g (c • z₀.val) = (-c) • z₀.val := by
            rw [map_zsmul, hneg, zsmul_neg, neg_zsmul]
          rw [← hc, h1] at hfix0
          have hsub : (c - -c) • z₀.val = 0 := by
            rw [sub_zsmul, ← hfix0]
            exact add_neg_cancel _
          rwa [sub_neg_eq_add, ← two_mul] at hsub
        have hc0 : c = 0 := by
          have hmul : 2 * c = 0 := (z₀.property.zsmul_eq_zero_iff hchart).1 h2c
          lia
        have hw₀ : w₀ = 0 := by rw [← hc, hc0, zero_zsmul]
        have hrest0 : localHomologyRestriction Zu (subset_univ {x₀}) n γ = 0 := by
          have h1 : (iso {x₀}).hom (localHomologyRestriction Zu (subset_univ {x₀}) n γ) =
              (iso {x₀}).hom 0 := hw₀.trans (map_zero _).symm
          exact ((ConcreteCategory.isIso_iff_bijective (iso {x₀}).hom).1 inferInstance).1 h1
        exact localHomologySystemCone_π_app_injective Zu hn (.mk x₀)
          (hrest0.trans (map_zero _).symm)
      exact (hall α).trans (hall β).symm
    have hzero0 : IsZero (localHomology Z0 (univ : Set M) n) :=
      (Eqv.functor.map_isZero hzeroU).of_iso (iso univ).symm
    have : IsEmpty (TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).snd := by
      simp only [compl_univ]
      exact inferInstanceAs (IsEmpty (∅ : Set M))
    have hπ : IsIso ((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularHomologyπ
        (C := ModuleCat.{w} ℤ) Z0 n) :=
      Functor.map_isIso (HomologicalComplex.homologyFunctor _ _ n)
        ((TopPair.ofSubset ((univ : Set (TopCat.of M))ᶜ)).singularChainComplexπ Z0)
    exact hH (hzero0.of_iso (@asIso _ _ _ _ _ hπ))
  -- Step 2: Transport `z₀` along paths from `x₀` to define a `HomologicalOrientation M E n`.
  let p (y : M) : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk y :=
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ y)
  refine ⟨⟨fun y ↦ localOrientationTransport M E n (p y) z₀, fun {x y} f ↦ ?_⟩⟩
  have hfac : p x.as ≫ f = (p x.as ≫ f ≫ inv (p y.as)) ≫ p y.as := by simp
  rw [← Equiv.trans_apply, ← localOrientationTransport_comp, hfac, localOrientationTransport_comp,
    Equiv.trans_apply, hloop]

end HomologicalOrientability

section SmoothOrientability

/-- Every zero-dimensional boundaryless `C¹` manifold is orientable. -/
private theorem orientable_of_finrank_zero {M E : Type w} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    (hE : finrank ℝ E = 0) : Orientable 𝓘(ℝ, E) M := by
  have : Subsingleton E := Module.finrank_zero_iff.1 hE
  refine ⟨⟨TauCeti.Manifold.Orientation.mk
    { modelOrientation := (Module.finBasis ℝ E).orientation
      card_eq := Fintype.card_fin _
      sign _ _ := 1
      locallyConstant_sign _ := IsLocallyConstant.const _
      compatible α β x _ _ := by
        have hsub :
            fderivWithin ℝ (extChartAt 𝓘(ℝ, E) β ∘ (extChartAt 𝓘(ℝ, E) α).symm)
              (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) α x) = ContinuousLinearMap.id ℝ E :=
          ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
        rw [hsub]
        simp [ContinuousLinearMap.det, hE] }⟩⟩

/-- Every zero-dimensional topological manifold admits a homological orientation. -/
private theorem nonempty_homologicalOrientation_of_finrank_zero {M E : Type w}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] (hE : finrank ℝ E = 0) :
    Nonempty (HomologicalOrientation M E 0) := by
  have hsubE : Subsingleton E := Module.finrank_zero_iff.1 hE
  have hdiscM : DiscreteTopology M := by
    rw [discreteTopology_iff_isOpen_singleton]
    intro x
    have hsing : (chartAt E x).source = {x} := by
      ext y
      refine ⟨fun hy ↦ (chartAt E x).injOn hy (mem_chart_source E x) (Subsingleton.elim _ _), ?_⟩
      rintro rfl
      exact mem_chart_source E y
    exact hsing ▸ (chartAt E x).open_source
  refine ⟨⟨fun x ↦ (exists_localOrientation_of_zero_dim_chart x hE).some, fun {x y} f ↦ ?_⟩⟩
  induction f using Path.Homotopic.Quotient.ind with | mk γ =>
  have hconst : ∀ t : unitInterval, γ t = x.as := fun t ↦ by
    have hpre : γ ⁻¹' {x.as} = univ :=
      ((isClopen_discrete ({x.as} : Set M)).preimage γ.continuous).eq_univ ⟨0, by simp⟩
    exact mem_singleton_iff.1 (by rw [← mem_preimage, hpre]; exact mem_univ t)
  have hxy : x = y := by
    cases x
    cases y
    congr 1
    exact (hconst 1).symm.trans γ.target
  subst hxy
  have hγrefl : γ = Path.refl x.as := Path.ext (funext hconst)
  rw [hγrefl]
  change localOrientationTransport M E 0 (𝟙 x) _ = _
  rw [localOrientationTransport_id, Equiv.refl_apply]

/-- **From a homological orientation to a smooth orientation** in positive dimension.
Given a homological orientation `o` of a boundaryless `C¹` manifold `M` modelled on a
finite-dimensional real inner product space `E` of dimension `d + 1`, comparing `o x` with the
oriented-chart local orientation of a fixed model orientation produces a smooth
`TauCeti.Manifold.Orientation 𝓘(ℝ, E) M (Fin (d + 1))`. -/
def Manifold.Orientation.ofHomologicalOrientation {M E : Type w}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    {d : ℕ} (hn : finrank ℝ E = d + 1) (o : HomologicalOrientation M E (d + 1)) :
    TauCeti.Manifold.Orientation 𝓘(ℝ, E) M (Fin (d + 1)) := by
  let ω : _root_.Orientation ℝ E (Fin (d + 1)) := (Module.finBasisOfFinrankEq ℝ E hn).orientation
  let sign (α : M) (x : (chartAt E α).source) : ℤˣ := by
    classical
    exact if o x.1 = (chartAt E α).localOrientationOfOrientedChart x.2 ω hn then 1 else -1
  have hcoe (α : M) (x : (chartAt E α).source) :
      (o x.1).val = (sign α x : ℤ) •
        ((chartAt E α).localOrientationOfOrientedChart x.2 ω hn).val := by
    set z := (chartAt E α).localOrientationOfOrientedChart x.2 ω hn
    by_cases h : o x.1 = z
    · simp [sign, h, z]
    · have hchart := singularHomologyComplSingletonIsoOfOrientation
        (ModuleCat.of ℤ (ULift.{w} ℤ)) (chartAt E α) x.2 ω hn
      rcases IsLocalOrientation.eq_or_eq_neg hchart z.property (o x.1).property with h' | h'
      · exact (h (Subtype.ext h')).elim
      · simp [sign, h, z, h']
  refine TauCeti.Manifold.Orientation.mk
    { modelOrientation := ω
      card_eq := (Fintype.card_fin (d + 1)).trans hn.symm
      sign := sign
      locallyConstant_sign α := by
        intro s
        refine isOpen_iff_mem_nhds.2 fun x hx ↦ ?_
        let φ := chartAt E α
        obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.1 φ.open_target (φ x.1) (φ.map_source x.2)
        have hKφ : closedBall (φ x.1) (ε / 2) ⊆ φ.target :=
          (closedBall_subset_ball (half_lt_self hε)).trans hεt
        let W : Set φ.source := {y | φ y.1 ∈ ball (φ x.1) (ε / 2)}
        have hWo : IsOpen W := isOpen_ball.preimage φ.continuousOn.domRestrict
        have hxW : x ∈ W := mem_ball_self (half_pos hε)
        refine Filter.mem_of_superset (hWo.mem_nhds hxW) fun y hy ↦ ?_
        have hseg : ∀ t : unitInterval,
            AffineMap.lineMap (φ x.1) (φ y.1) (t : ℝ) ∈ closedBall (φ x.1) (ε / 2) := fun t ↦
          (convex_closedBall (φ x.1) (ε / 2)).lineMap_mem (mem_closedBall_self (half_pos hε).le)
            (ball_subset_closedBall hy) ⟨t.2.1, t.2.2⟩
        let γ : Path x.1 y.1 :=
          { toFun t := φ.symm (AffineMap.lineMap (φ x.1) (φ y.1) (t : ℝ))
            continuous_toFun := φ.symm.continuousOn.comp_continuous (by fun_prop)
              fun t ↦ hKφ (hseg t)
            source' := by simp [AffineMap.lineMap_apply_zero, φ.left_inv x.2]
            target' := by simp [AffineMap.lineMap_apply_one, φ.left_inv y.2] }
        let f : FundamentalGroupoid.mk x.1 ⟶ FundamentalGroupoid.mk y.1 :=
          Path.Homotopic.Quotient.mk γ
        have h1 : localOrientationTransport M E (d + 1) f (o x.1) = o y.1 :=
          o.localOrientationTransport_apply f
        have h2 : localOrientationTransport M E (d + 1) f
            (φ.localOrientationOfOrientedChart x.2 ω hn) =
              φ.localOrientationOfOrientedChart y.2 ω hn :=
          φ.localOrientationTransport_localOrientationOfOrientedChart ω hn
            (convex_closedBall _ _) (isCompact_closedBall _ _) hKφ γ
            (fun t ↦ ⟨_, hseg t, rfl⟩) x.2 y.2
        have hiff : o y.1 = φ.localOrientationOfOrientedChart y.2 ω hn ↔
            o x.1 = φ.localOrientationOfOrientedChart x.2 ω hn := by
          rw [← h1, ← h2]
          exact (localOrientationTransport M E (d + 1) f).apply_eq_iff_eq
        have heq : sign α y = sign α x := by
          classical
          dsimp only [sign]
          exact if_congr hiff rfl rfl
        exact mem_preimage.2 (heq ▸ hx)
      compatible α β x hα hβ := by
        set φ := chartAt E α
        set χ := chartAt E β
        have hext : (extChartAt 𝓘(ℝ, E) β ∘ (extChartAt 𝓘(ℝ, E) α).symm) = χ ∘ φ.symm := rfl
        rw [hext, ModelWithCorners.range_eq_univ, fderivWithin_univ, extChartAt_coe,
          modelWithCornersSelf_coe, Function.id_comp]
        have hmem := StructureGroupoid.compatible (contDiffGroupoid 1 𝓘(ℝ, E))
          (chart_mem_atlas E α) (chart_mem_atlas E β)
        have hxφ : φ x ∈ (φ.symm ≫ₕ χ).source :=
          ⟨φ.map_source hα, by simpa [φ.left_inv hα] using hβ⟩
        have hxχ : χ x ∈ (χ.symm ≫ₕ φ).source :=
          ⟨χ.map_source hβ, by simpa [χ.left_inv hβ] using hα⟩
        have hdiff : DifferentiableAt ℝ (χ ∘ φ.symm) (φ x) :=
          (hmem.1.differentiableOn one_ne_zero).differentiableAt
            (by simpa using (φ.symm ≫ₕ χ).open_source.mem_nhds hxφ)
        have hdiff' : DifferentiableAt ℝ (φ ∘ χ.symm) (χ x) :=
          (hmem.2.differentiableOn one_ne_zero).differentiableAt
            (by simpa using (χ.symm ≫ₕ φ).open_source.mem_nhds hxχ)
        have hinv : (φ ∘ χ.symm) ∘ (χ ∘ φ.symm) =ᶠ[𝓝 (φ x)] id := by
          refine Filter.mem_of_superset ((φ.symm ≫ₕ χ).open_source.mem_nhds hxφ) fun v hv ↦ ?_
          have hv2 : φ.symm v ∈ χ.source := by simpa using hv.2
          change φ (χ.symm (χ (φ.symm v))) = v
          rw [χ.left_inv hv2, φ.right_inv hv.1]
        have hcomp : (fderiv ℝ (φ ∘ χ.symm) (χ x)).comp (fderiv ℝ (χ ∘ φ.symm) (φ x)) =
            ContinuousLinearMap.id ℝ E :=
          (((by simpa [φ.left_inv hα] using hdiff'.hasFDerivAt :
            HasFDerivAt (φ ∘ χ.symm) (fderiv ℝ (φ ∘ χ.symm) (χ x)) ((χ ∘ φ.symm) (φ x))).comp
              (φ x) hdiff.hasFDerivAt).congr_of_eventuallyEq
            hinv.symm).unique (hasFDerivAt_id (φ x))
        set f' := fderiv ℝ (χ ∘ φ.symm) (φ x)
        have hdet : f'.det ≠ 0 := by
          intro h0
          have hmul : (fderiv ℝ (φ ∘ χ.symm) (χ x)).det * f'.det = 1 := by
            simpa [ContinuousLinearMap.det] using congrArg LinearMap.det
              (congrArg ContinuousLinearMap.toLinearMap hcomp)
          rw [h0, mul_zero] at hmul
          exact zero_ne_one hmul
        have hch := OpenPartialHomeomorph.coe_localOrientationOfOrientedChart_eq_sign_det_smul
          ω hn φ χ hα hβ hdiff.hasFDerivAt hdet
        have heq : (sign α ⟨x, hα⟩ : ℤ) • (φ.localOrientationOfOrientedChart hα ω hn).val =
            ((sign β ⟨x, hβ⟩ : ℤ) * (SignType.sign f'.det : ℤ)) •
              (φ.localOrientationOfOrientedChart hα ω hn).val := by
          rw [← hcoe α ⟨x, hα⟩, hcoe β ⟨x, hβ⟩, hch, smul_smul]
        have hsub : ((sign α ⟨x, hα⟩ : ℤ) - (sign β ⟨x, hβ⟩ : ℤ) * (SignType.sign f'.det : ℤ)) •
            (φ.localOrientationOfOrientedChart hα ω hn).val = 0 := by
          rw [sub_zsmul, heq]
          exact add_neg_cancel _
        have hchart := singularHomologyComplSingletonIsoOfOrientation
          (ModuleCat.of ℤ (ULift.{w} ℤ)) φ hα ω hn
        have hsignZ : (sign α ⟨x, hα⟩ : ℤ) =
            (sign β ⟨x, hβ⟩ : ℤ) * (SignType.sign f'.det : ℤ) :=
          sub_eq_zero.1 (((φ.localOrientationOfOrientedChart hα ω hn).property.zsmul_eq_zero_iff
            hchart).1 hsub)
        have hprodZ : (sign α ⟨x, hα⟩ : ℤ) * (sign β ⟨x, hβ⟩ : ℤ) = (SignType.sign f'.det : ℤ) := by
          rw [hsignZ, mul_right_comm]
          have hsq : (sign β ⟨x, hβ⟩ : ℤ) * (sign β ⟨x, hβ⟩ : ℤ) = 1 :=
            Int.isUnit_mul_self (sign β ⟨x, hβ⟩).isUnit
          rw [hsq, one_mul]
        have hprodR : ((sign α ⟨x, hα⟩ : ℤ) : ℝ) * ((sign β ⟨x, hβ⟩ : ℤ) : ℝ) =
            (SignType.sign f'.det : ℝ) := by
          exact_mod_cast hprodZ
        rw [hprodR, sign_mul_self]
        exact abs_pos.2 hdet }

/-- Converting a homological orientation to a smooth orientation and back recovers the original
homological orientation. -/
@[simp]
theorem Manifold.Orientation.toHomologicalOrientation_ofHomologicalOrientation {M E : Type w}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    {d : ℕ} (hn : finrank ℝ E = d + 1) (o : HomologicalOrientation M E (d + 1)) :
    (Manifold.Orientation.ofHomologicalOrientation hn o).toHomologicalOrientation hn = o := by
  classical
  refine HomologicalOrientation.ext fun x ↦ Subtype.ext ?_
  rw [TauCeti.Manifold.Orientation.toHomologicalOrientation_apply]
  dsimp only [Manifold.Orientation.ofHomologicalOrientation]
  rw [localOrientationOfManifoldOrientation_mk]
  let ω := (Module.finBasisOfFinrankEq ℝ E hn).orientation
  let z := (chartAt E x).localOrientationOfOrientedChart (mem_chart_source E x) ω hn
  rw [TauCeti.Manifold.OrientationLift.chartOrientation_eq_ite]
  by_cases h : o x = z
  · change ((chartAt E x).localOrientationOfOrientedChart (mem_chart_source E x)
      (if (if o x = z then (1 : ℤˣ) else -1) = 1 then ω else -ω) hn).val = (o x).val
    simp [h, z]
  · have hchart := singularHomologyComplSingletonIsoOfOrientation
      (ModuleCat.of ℤ (ULift.{w} ℤ)) (chartAt E x) (mem_chart_source E x) ω hn
    rcases IsLocalOrientation.eq_or_eq_neg hchart z.property (o x).property with h' | h'
    · exact (h (Subtype.ext h')).elim
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      change ((chartAt E x).localOrientationOfOrientedChart (mem_chart_source E x)
        (if (if o x = z then (1 : ℤˣ) else -1) = 1 then ω else -ω) hn).val = (o x).val
      simp [h, hne, h', z, LocalOrientation.coe_neg]

/-- Converting a smooth orientation to a homological orientation and back recovers the original
smooth orientation. -/
@[simp]
theorem Manifold.Orientation.ofHomologicalOrientation_toHomologicalOrientation {M E : Type w}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    {d : ℕ} (hn : finrank ℝ E = d + 1)
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, E) M (Fin (d + 1))) :
    Manifold.Orientation.ofHomologicalOrientation hn (o.toHomologicalOrientation hn) = o :=
  TauCeti.Manifold.Orientation.toHomologicalOrientation_injective hn
    (Manifold.Orientation.toHomologicalOrientation_ofHomologicalOrientation hn _)

/-- **Equivalence between smooth and homological orientations** in positive dimension. -/
def Manifold.Orientation.toHomologicalOrientationEquiv {M E : Type w}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    {d : ℕ} (hn : finrank ℝ E = d + 1) :
    TauCeti.Manifold.Orientation 𝓘(ℝ, E) M (Fin (d + 1)) ≃ HomologicalOrientation M E (d + 1) where
  toFun := TauCeti.Manifold.Orientation.toHomologicalOrientation (M := M) hn
  invFun := Manifold.Orientation.ofHomologicalOrientation hn
  left_inv := Manifold.Orientation.ofHomologicalOrientation_toHomologicalOrientation hn
  right_inv := Manifold.Orientation.toHomologicalOrientation_ofHomologicalOrientation hn

/-- A boundaryless `C¹` manifold modelled on a finite-dimensional real inner product space that
admits a homological orientation is smoothly orientable. -/
theorem orientable_of_homologicalOrientation {M E : Type w}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    {n : ℕ} (hn : finrank ℝ E = n) (o : HomologicalOrientation M E n) :
    Orientable 𝓘(ℝ, E) M := by
  cases n with
  | zero => exact orientable_of_finrank_zero hn
  | succ d =>
    exact ⟨⟨(Manifold.Orientation.ofHomologicalOrientation hn o).reindex (finCongr hn.symm)⟩⟩

/-- **Smooth orientability is equivalent to homological orientability** for boundaryless `C¹`
manifolds modelled on a finite-dimensional real inner product space. -/
theorem orientable_iff_nonempty_homologicalOrientation {M E : Type w}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    {n : ℕ} (hn : finrank ℝ E = n) :
    Orientable 𝓘(ℝ, E) M ↔ Nonempty (HomologicalOrientation M E n) := by
  cases n with
  | zero =>
    exact ⟨fun _ ↦ nonempty_homologicalOrientation_of_finrank_zero hn,
      fun _ ↦ orientable_of_finrank_zero hn⟩
  | succ d =>
    refine ⟨fun ⟨⟨o⟩⟩ ↦ ⟨(o.reindex (finCongr hn)).toHomologicalOrientation hn⟩,
      fun ⟨o⟩ ↦ orientable_of_homologicalOrientation hn o⟩

end SmoothOrientability

section MasterEquivalence

/-- `ModuleCat.uliftFunctor.{u, 0} ℤ` preserves `Type 0`-indexed coproducts. -/
private instance preservesColimitsOfShape_discrete_uliftFunctor (T : Type) :
    PreservesColimitsOfShape (Discrete T) (ModuleCat.uliftFunctor.{u, 0} ℤ) where
  preservesColimit {K} := by
    classical
    let F := ModuleCat.uliftFunctor.{u, 0} ℤ
    let f : T → ModuleCat.{0} ℤ := fun t ↦ K.obj ⟨t⟩
    have hK : K ≅ Discrete.functor f := Discrete.natIso fun _ ↦ Iso.refl _
    let upLin (X : ModuleCat.{0} ℤ) : X →ₗ[ℤ] F.obj X :=
      { toFun := ULift.up
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    let downLin (X : ModuleCat.{0} ℤ) : F.obj X →ₗ[ℤ] X :=
      { toFun := ULift.down
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    have : PreservesColimit (Discrete.functor f) F :=
      preservesColimit_of_preserves_colimit_cocone (ModuleCat.coproductCoconeIsColimit f)
        { desc s := ModuleCat.ofHom (X := F.obj (ModuleCat.coproductCocone f).pt) (Y := s.pt) <|
            (DirectSum.toModule ℤ T s.pt fun t ↦
              (s.ι.app ⟨t⟩).hom.comp (upLin (f t))).comp
              (downLin (ModuleCat.coproductCocone f).pt)
          fac s j := by
            cases j with | mk t =>
            ext ⟨y⟩
            change DirectSum.toModule ℤ T s.pt (fun i ↦ (s.ι.app ⟨i⟩).hom.comp (upLin (f i)))
                (DirectSum.lof ℤ T (fun i ↦ f i) t y) = (s.ι.app ⟨t⟩).hom (ULift.up y)
            rw [DirectSum.toModule_lof]
            rfl
          uniq s m hm := by
            have hlin : m.hom.comp (upLin (ModuleCat.coproductCocone f).pt) =
                DirectSum.toModule ℤ T s.pt fun i ↦ (s.ι.app ⟨i⟩).hom.comp (upLin (f i)) := by
              refine DirectSum.linearMap_ext _ fun t ↦ LinearMap.ext fun z ↦ ?_
              have h1 := ConcreteCategory.congr_hom (hm ⟨t⟩) (ULift.up z)
              change m.hom (ULift.up (DirectSum.lof ℤ T (fun i ↦ f i) t z)) =
                DirectSum.toModule ℤ T s.pt (fun i ↦ (s.ι.app ⟨i⟩).hom.comp (upLin (f i)))
                  (DirectSum.lof ℤ T (fun i ↦ f i) t z)
              rw [DirectSum.toModule_lof]
              exact h1
            ext ⟨y⟩
            exact LinearMap.congr_fun hlin y }
    exact preservesColimit_of_iso_diagram F hK.symm

/-- Universe-lift invariance of integral singular homology for `X : TopCat.{0}`. -/
private def singularHomologyUliftIso (X : TopCat.{0}) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u, 0} ℤ).obj
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj X) ≅
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj X) := by
  let F := ModuleCat.uliftFunctor.{u, 0} ℤ
  let M₀ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let eM : F.obj M₀ ≅ ModuleCat.of ℤ (ULift.{u} ℤ) :=
    ((ULift.moduleEquiv.trans ULift.moduleEquiv).trans ULift.moduleEquiv.symm).toModuleIso
  let C := (TopCat.toSSet.obj X).chainComplex M₀
  let eH : F.obj (C.homology n) ≅ (TopCat.toSSet.obj X).homology (F.obj M₀) n :=
    ((C.sc n).mapHomologyIso F).symm ≪≫
      HomologicalComplex.homologyMapIso
        ((SSet.chainComplexFunctorObjCompMapIso F M₀).app (TopCat.toSSet.obj X)) n
  let eC : (TopCat.toSSet.obj X).homology (F.obj M₀) n ≅
      (TopCat.toSSet.obj X).homology (ModuleCat.of ℤ (ULift.{u} ℤ)) n :=
    HomologicalComplex.homologyMapIso
      (((SSet.chainComplexFunctor.{0} (ModuleCat.{u} ℤ)).flip.obj
        (TopCat.toSSet.obj X)).mapIso eM) n
  exact eH ≪≫ eC

/-- `ModuleCat.of ℤ (ULift.{u} ℤ)` is not a zero object. -/
private theorem not_isZero_int_ulift : ¬ IsZero (ModuleCat.of ℤ (ULift.{u} ℤ)) := fun h ↦ by
  have hsub := ModuleCat.isZero_iff_subsingleton.1 h
  have h01 : ULift.up (0 : ℤ) = ULift.up (1 : ℤ) := hsub.elim _ _
  exact zero_ne_one (congrArg ULift.down h01)

/-- Transport of `Orientable` across `BoundarylessModel.diffeomorph`. -/
private theorem orientable_boundarylessModel_iff {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] :
    Orientable 𝓘(ℝ, E) (BoundarylessModel I M) ↔ Orientable I M := by
  let d := BoundarylessModel.diffeomorph I (M := M) 1
  refine ⟨fun ⟨⟨o⟩⟩ ↦ ⟨⟨o.pullback d.contMDiff (fun _ ↦ d.isInvertible_mfderiv one_ne_zero)
      (Fintype.card_fin _)⟩⟩,
    fun ⟨⟨o⟩⟩ ↦ ⟨⟨o.pullback d.symm.contMDiff (fun _ ↦ d.symm.isInvertible_mfderiv one_ne_zero)
      (Fintype.card_fin _)⟩⟩⟩

/-- Transporting `𝓘(ℝ, E)` along a continuous linear equivalence remains boundaryless. -/
private theorem boundaryless_transContinuousLinearEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) :
    (𝓘(ℝ, E).transContinuousLinearEquiv e).Boundaryless :=
  ⟨by
    ext v
    exact ⟨fun _ ↦ trivial, fun _ ↦
      ⟨e.symm v, by simp [ModelWithCorners.transContinuousLinearEquiv]⟩⟩⟩

/-- Every connected Hausdorff boundaryless `C¹` `n`-manifold modelled on a finite-dimensional real
normed space `E` with `Hₙ(M; ℤ) ≠ 0` is compact and orientable. -/
private theorem compactSpace_and_orientable_of_not_isZero_singularHomology
    {M E : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {n : ℕ} (hn : finrank ℝ E = n)
    (hnotZeroU : ¬ IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))) :
    CompactSpace M ∧ Orientable 𝓘(ℝ, E) M := by
  have hnotZero0 : ¬ IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) := fun hz ↦
    hnotZeroU (((ModuleCat.uliftFunctor.{u, 0} ℤ).map_isZero hz).of_iso
      (singularHomologyUliftIso (TopCat.of M) n).symm)
  let eL : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Module.finBasisOfFinrankEq ℝ E hn).equivFunL.trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearEquiv
  let I' := 𝓘(ℝ, E).transContinuousLinearEquiv eL
  have : I'.Boundaryless := boundaryless_transContinuousLinearEquiv eL
  let M' := BoundarylessModel I' M
  let hHomeo : M ≃ₜ M' := BoundarylessModel.homeomorph I' M
  have : T2Space M' := hHomeo.t2Space
  have : ConnectedSpace M' := hHomeo.surjective.connectedSpace hHomeo.continuous
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hnotZero0' : ¬ IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M')) := fun hz ↦
    hnotZero0 (hz.of_iso
      (hHomeo.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℤ (ULift.{0} ℤ)) n))
  have hC' : CompactSpace M' :=
    compactSpace_of_not_isZero_singularHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) hfin hnotZero0'
  have hHO : Nonempty (HomologicalOrientation M' (EuclideanSpace ℝ (Fin n)) n) :=
    nonempty_homologicalOrientation_of_not_isZero_singularHomology hfin hnotZero0'
  have hO' : Orientable 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M' :=
    (orientable_iff_nonempty_homologicalOrientation hfin).2 hHO
  exact ⟨hHomeo.symm.compactSpace,
    (orientable_transContinuousLinearEquiv_iff 𝓘(ℝ, E) eL).1
      ((orientable_boundarylessModel_iff I').1 hO')⟩

/-- **Master homological characterization of closed orientable manifolds (isomorphism form).**
A connected Hausdorff boundaryless `C¹` `n`-manifold `M` modelled on a finite-dimensional real
normed space `E` is compact and orientable if and only if its top integral singular homology
`Hₙ(M; ℤ)` is isomorphic to `ℤ`. -/
theorem compactSpace_and_orientable_iff_nonempty_singularHomologyIso
    {M E : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {n : ℕ} (hn : finrank ℝ E = n) :
    CompactSpace M ∧ Orientable 𝓘(ℝ, E) M ↔
      Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) ≅
          ModuleCat.of ℤ (ULift.{u} ℤ)) := by
  constructor
  · rintro ⟨hC, hO⟩
    let eL : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (Module.finBasisOfFinrankEq ℝ E hn).equivFunL.trans
        (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearEquiv
    let I' := 𝓘(ℝ, E).transContinuousLinearEquiv eL
    have : I'.Boundaryless := boundaryless_transContinuousLinearEquiv eL
    let M' := BoundarylessModel I' M
    let hHomeo : M ≃ₜ M' := BoundarylessModel.homeomorph I' M
    have : T2Space M' := hHomeo.t2Space
    have : ConnectedSpace M' := hHomeo.surjective.connectedSpace hHomeo.continuous
    have : CompactSpace M' := hHomeo.compactSpace
    have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    have hO' : Orientable 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M' :=
      (orientable_boundarylessModel_iff I').2
        ((orientable_transContinuousLinearEquiv_iff 𝓘(ℝ, E) eL).2 hO)
    obtain ⟨o⟩ := (orientable_iff_nonempty_homologicalOrientation hfin).1 hO'
    let e₀ : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M')) ≅
        ModuleCat.of ℤ (ULift.{0} ℤ) :=
      ((o.fundamentalClassEquiv hfin).symm.trans ULift.moduleEquiv.symm).toModuleIso
    let eM : (ModuleCat.uliftFunctor.{u, 0} ℤ).obj (ModuleCat.of ℤ (ULift.{0} ℤ)) ≅
        ModuleCat.of ℤ (ULift.{u} ℤ) :=
      ((ULift.moduleEquiv.trans ULift.moduleEquiv).trans ULift.moduleEquiv.symm).toModuleIso
    exact ⟨hHomeo.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℤ (ULift.{u} ℤ)) n ≪≫
      (singularHomologyUliftIso (TopCat.of M') n).symm ≪≫
      (ModuleCat.uliftFunctor.{u, 0} ℤ).mapIso e₀ ≪≫ eM⟩
  · rintro ⟨eIso⟩
    exact compactSpace_and_orientable_of_not_isZero_singularHomology.{u} hn fun hz ↦
      not_isZero_int_ulift.{u} (hz.of_iso eIso.symm)

/-- **Master homological characterization of closed orientable manifolds (nonvanishing form).**
A connected Hausdorff boundaryless `C¹` `n`-manifold `M` modelled on a finite-dimensional real
normed space `E` is compact and orientable if and only if `Hₙ(M; ℤ) ≠ 0`. -/
theorem compactSpace_and_orientable_iff_not_isZero_singularHomology
    {M E : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] {n : ℕ} (hn : finrank ℝ E = n) :
    CompactSpace M ∧ Orientable 𝓘(ℝ, E) M ↔
      ¬ IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :=
  ⟨fun h ↦ by
    obtain ⟨e⟩ := (compactSpace_and_orientable_iff_nonempty_singularHomologyIso.{u} hn).1 h
    exact fun hz ↦ not_isZero_int_ulift.{u} (hz.of_iso e.symm),
   compactSpace_and_orientable_of_not_isZero_singularHomology.{u} hn⟩

end MasterEquivalence

section ProductReal

/-- The canonical homotopy equivalence `X ≃ₕ X × ℝ` given by `x ↦ (x, 0)` and `(x, t) ↦ x`. -/
def homotopyEquivProdReal (X : Type w) [TopologicalSpace X] :
    ContinuousMap.HomotopyEquiv X (X × ℝ) where
  toFun := ⟨fun x ↦ (x, 0), by fun_prop⟩
  invFun := ⟨Prod.fst, continuous_fst⟩
  left_inv := ContinuousMap.Homotopic.refl _
  right_inv :=
    ⟨{ toFun p := (p.2.1, (p.1 : ℝ) * p.2.2)
       continuous_toFun := by fun_prop
       map_zero_left p := by simp
       map_one_left p := by simp }⟩

@[simp]
theorem homotopyEquivProdReal_toFun (X : Type w) [TopologicalSpace X] (x : X) :
    (homotopyEquivProdReal X).toFun x = (x, 0) := (rfl)

@[simp]
theorem homotopyEquivProdReal_invFun (X : Type w) [TopologicalSpace X] (p : X × ℝ) :
    (homotopyEquivProdReal X).invFun p = p.1 := (rfl)

/-- A homotopy equivalence `M × ℝ ≃ₕ N × ℝ` induces an isomorphism on singular homology in every
degree. -/
def singularHomologyIsoOfProdRealHomotopyEquiv {C : Type*} [Category* C] [HasCoproducts.{w} C]
    [Abelian C] (R : C) {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]
    (e : ContinuousMap.HomotopyEquiv (M × ℝ) (N × ℝ)) (k : ℕ) :
    (((AlgebraicTopology.singularHomologyFunctor C k).obj R).obj (TopCat.of M)) ≅
      (((AlgebraicTopology.singularHomologyFunctor C k).obj R).obj (TopCat.of N)) :=
  ((homotopyEquivProdReal M).trans (e.trans (homotopyEquivProdReal N).symm)).singularHomologyIso R k

/-- **Stabilization by `ℝ` preserves being a closed orientable manifold (homotopy equivalence).**
If `M` and `N` are connected Hausdorff boundaryless `C¹` `n`-manifolds with `N` compact and
orientable, and `M × ℝ ≃ₕ N × ℝ`, then `M` is also compact and orientable. -/
theorem compactSpace_and_orientable_of_prod_real_homotopyEquiv
    {M N E F : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [TopologicalSpace N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) 1 N] [Orientable 𝓘(ℝ, F) N]
    {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (e : ContinuousMap.HomotopyEquiv (M × ℝ) (N × ℝ)) :
    CompactSpace M ∧ Orientable 𝓘(ℝ, E) M := by
  have hN : ¬ IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) :=
    (compactSpace_and_orientable_iff_not_isZero_singularHomology.{0} hF).1
      ⟨inferInstance, inferInstance⟩
  have hM : ¬ IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) := fun hz ↦
    hN (hz.of_iso
      (singularHomologyIsoOfProdRealHomotopyEquiv (ModuleCat.of ℤ (ULift.{0} ℤ)) e n).symm)
  exact (compactSpace_and_orientable_iff_not_isZero_singularHomology.{0} hE).2 hM

/-- **Stabilization by `ℝ` preserves being a closed orientable manifold (homeomorphism).**
If `M` and `N` are connected Hausdorff boundaryless `C¹` `n`-manifolds with `N` compact and
orientable, and `M × ℝ ≃ₜ N × ℝ`, then `M` is also compact and orientable. -/
theorem compactSpace_and_orientable_of_prod_real_homeomorph
    {M N E F : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    [TopologicalSpace N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) 1 N] [Orientable 𝓘(ℝ, F) N]
    {n : ℕ} (hE : finrank ℝ E = n) (hF : finrank ℝ F = n)
    (ψ : (M × ℝ) ≃ₜ (N × ℝ)) :
    CompactSpace M ∧ Orientable 𝓘(ℝ, E) M :=
  compactSpace_and_orientable_of_prod_real_homotopyEquiv hE hF ψ.toHomotopyEquiv

end ProductReal

section Witnesses

/-- Positive witness: the unit sphere `Sⁿ` (`n ≥ 1`) is compact, connected, and orientable, and
its top integral singular homology is isomorphic to `ℤ`. -/
theorem nonempty_singularHomologyIso_sphere (n : ℕ) [NeZero n] :
    Nonempty ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) n).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj
        (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))) ≅
          ModuleCat.of ℤ (ULift.{u} ℤ)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    connectedSpace_sphere (E := EuclideanSpace ℝ (Fin (n + 1))) (n := n)
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have : Orientable (𝓡 n) (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    orientable_sphere
  exact (compactSpace_and_orientable_iff_nonempty_singularHomologyIso.{u}
    finrank_euclideanSpace_fin).1 ⟨inferInstance, inferInstance⟩

/-- Negative witness (noncompact orientable): `ℝⁿ⁺¹` is connected, orientable, and noncompact,
so its top integral singular homology vanishes. -/
theorem isZero_singularHomology_euclideanSpace (n : ℕ) :
    IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) (n + 1)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of (EuclideanSpace ℝ (Fin (n + 1))))) := by
  have : PreconnectedSpace (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨convex_univ.isPreconnected⟩
  have : ConnectedSpace (EuclideanSpace ℝ (Fin (n + 1))) := inferInstance
  by_contra h
  have hC := ((compactSpace_and_orientable_iff_not_isZero_singularHomology.{u}
    (M := EuclideanSpace ℝ (Fin (n + 1))) finrank_euclideanSpace_fin).2 h).1
  obtain ⟨C, hCbound⟩ := isBounded_iff_forall_norm_le.1 (isCompact_univ (X :=
    EuclideanSpace ℝ (Fin (n + 1)))).isBounded
  have hle := hCbound ((|C| + 1) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) (mem_univ _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), PiLp.norm_single,
    norm_one, mul_one] at hle
  linarith [le_abs_self C]

/-- Negative witness (compact nonorientable): there exists a compact connected Hausdorff `C¹`
`2`-manifold modelled on `ℝ²` (the Klein bottle, realized as the smooth mapping torus of complex
conjugation on `S¹`) that is nonorientable and has vanishing top integral singular homology
`H₂`. -/
theorem exists_compact_connected_not_orientable_isZero_singularHomology :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ConnectedSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) M)
      (_ : IsManifold (𝓡 2) 1 M),
      ¬ Orientable (𝓡 2) M ∧
        IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 2).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) := by
  have : Fact (finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have : ConnectedSpace (sphere (0 : ℂ) 1) := connectedSpace_sphere (E := ℂ) (n := 1)
  have : CompactSpace (sphere (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let φ : Diffeomorph (𝓡 1) (𝓡 1) (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1)
      ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    { toFun := conjSphere
      invFun := conjSphere
      left_inv := conjSphere_conjSphere
      right_inv := conjSphere_conjSphere
      contMDiff_toFun := contMDiff_conjSphere
      contMDiff_invFun := contMDiff_conjSphere }
  let K := SmoothMappingTorus φ
  have hConnK : ConnectedSpace K :=
    (SmoothMappingTorus.uncurry_mk_surjective φ).connectedSpace
      (SmoothMappingTorus.continuous_uncurry_mk φ)
  have hCompK : CompactSpace K := by
    refine isCompact_univ_iff.1 <|
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod isCompact_univ).image
        (SmoothMappingTorus.continuous_uncurry_mk φ) |>.of_isClosed_subset isClosed_univ ?_
    intro z _
    obtain ⟨⟨t, x⟩, rfl⟩ := SmoothMappingTorus.uncurry_mk_surjective φ z
    refine ⟨(t - ⌊t⌋, (φ ^ ⌊t⌋) x),
      ⟨⟨sub_nonneg.2 (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩, mem_univ _⟩, ?_⟩
    change SmoothMappingTorus.mk φ (t - ⌊t⌋) ((φ ^ ⌊t⌋) x) = SmoothMappingTorus.mk φ t x
    rw [← SmoothMappingTorus.mk_add_intCast, sub_add_cancel]
  have hNotOrK : ¬ Orientable (𝓘(ℝ).prod (𝓡 1)) K :=
    SmoothMappingTorus.not_orientable_of_isOrientationReversingAt
      φ Complex.orientation.sphereOrientation (isOrientationReversingAt_conjSphere ⟨1, by simp⟩)
  have hfin : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 1)) = 2 := by simp [Module.finrank_prod]
  let eL : (ℝ × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Module.finBasisOfFinrankEq ℝ (ℝ × EuclideanSpace ℝ (Fin 1)) hfin).equivFunL.trans
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv
  let I' := (𝓘(ℝ).prod (𝓡 1)).transContinuousLinearEquiv eL
  have : I'.Boundaryless := ⟨by
    ext v
    exact ⟨fun _ ↦ trivial, fun _ ↦
      ⟨eL.symm v, by simp [I', ModelWithCorners.transContinuousLinearEquiv]⟩⟩⟩
  let M' := BoundarylessModel I' K
  let hHomeo : K ≃ₜ M' := BoundarylessModel.homeomorph I' K
  have hT2 : T2Space M' := hHomeo.t2Space
  have hComp : CompactSpace M' := hHomeo.compactSpace
  have hConn : ConnectedSpace M' := hHomeo.surjective.connectedSpace hHomeo.continuous
  have hNotOr : ¬ Orientable (𝓡 2) M' := fun hO ↦
    hNotOrK ((orientable_transContinuousLinearEquiv_iff (𝓘(ℝ).prod (𝓡 1)) eL).1
      ((orientable_boundarylessModel_iff I').1 hO))
  refine ⟨M', inferInstance, hT2, hComp, hConn, inferInstance, inferInstance, hNotOr, ?_⟩
  by_contra h
  exact hNotOr ((compactSpace_and_orientable_iff_not_isZero_singularHomology.{u}
    (M := M') finrank_euclideanSpace_fin).2 h).2

end Witnesses

end PaperLib.AlgebraicTopology.Singular.ManifoldTopHomology
