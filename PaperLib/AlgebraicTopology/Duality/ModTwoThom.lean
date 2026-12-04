/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Duality.ThomIsomorphism
public import PaperLib.AlgebraicTopology.Cohomology.ModTwoRing
public import TauCeti.Topology.VectorBundle.FiniteRank.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Biproduct
public import TauCeti.Topology.VectorBundle.FiniteRank.Pullback
public import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
public import TauCeti.Topology.VectorBundle.Thom.Homology
public import TauCeti.Topology.VectorBundle.Thom.Prod

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.AlgebraicTopology.Cohomology.CrossProduct
import TauCeti.AlgebraicTopology.Cohomology.Cup.Connecting
import TauCeti.AlgebraicTopology.Cohomology.Cup.Pullback
import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.AlgebraicTopology.Cohomology.Excision
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import TauCeti.AlgebraicTopology.Cohomology.Local.Basic
import TauCeti.AlgebraicTopology.Cohomology.Local.Cross
import TauCeti.AlgebraicTopology.Cohomology.MayerVietoris.PullbackCup
import TauCeti.AlgebraicTopology.Cohomology.Point
import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Basic
import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Isomorphism
import TauCeti.AlgebraicTopology.Cohomology.ProdThomPair.Line
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.Field
import TauCeti.AlgebraicTopology.Singular.DirectedUnion
import TauCeti.AlgebraicTopology.Sphere.Puncture
import TauCeti.Topology.VectorBundle.MayerVietoris.Basic
import TauCeti.Topology.VectorBundle.Thom.Class

/-!
# Arbitrary-Base Thom Isomorphism, Unique Mod-2 Thom Class, and Whitney Sum

Extends the Thom isomorphism theorem from compact bases and rank `≥ 2` to arbitrary topological
bases and all finite ranks over any field, and constructs the unique mod-`2` Thom class, Thom
isomorphism, naturality, and Whitney sum formula for `TauCeti.FiniteRankBundleCore ℝ B` under
standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.finiteRankThomPair`, `finiteRankThomClass`, `finiteRankThomEquiv`:
  Thom pair, unique mod-`2` Thom class, and mod-`2` Thom isomorphism for finite-rank real bundles.
- `PaperLib.AlgebraicTopology.finiteRankPullbackThomPairMap`, `finiteRankIsoThomPairIso`,
  `whitneySumThomPairIso`: induced Thom pair morphisms for pullbacks, isomorphisms, and `⊕`.

## Main results

- `PaperLib.AlgebraicTopology.isThomIsoClass_of_isThomClass`: arbitrary-base Thom isomorphism over
  any field and in all finite ranks.
- `PaperLib.AlgebraicTopology.finiteRankThomClass_pullback`, `finiteRankThomClass_iso`,
  `finiteRankThomClass_whitneySum`: pullback naturality, isomorphism invariance, and Whitney sum.

## References

- R. Thom, *Espaces fibrés en sphères et carrés de Steenrod*, Ann. Sci. École Norm. Sup. (3) 69
  (1952), 109–182.
- J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton University Press (1974), Chapters 8–10.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Limits MonoidalCategory Module Set TauCeti

universe w

namespace PaperLib.AlgebraicTopology

private abbrev RK (K : Type w) [CommRing K] : ModuleCat.{w} K := ModuleCat.of K K

private theorem isIso_singularCohomologyMap_of_iso {K : Type w} [CommRing K]
    (R M : ModuleCat.{w} K) {P Q : TopPair.{w}} (e : P ≅ Q) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := R) (k := K) (M := M) e.hom n) :=
  ⟨⟨TopPair.singularCohomologyMap e.inv n,
    by rw [← TopPair.singularCohomologyMap_comp, e.inv_hom_id, TopPair.singularCohomologyMap_id],
    by rw [← TopPair.singularCohomologyMap_comp, e.hom_inv_id, TopPair.singularCohomologyMap_id]⟩⟩

private theorem zsmul_neg_one_pow_sq (n : ℕ) {A : Type*} [AddCommGroup A] (x : A) :
    ((-1 : ℤ) ^ n) • (((-1 : ℤ) ^ n) • x) = x := by
  rw [smul_smul, ← pow_add, show n + n = 2 * n by ring, pow_mul, neg_one_sq, one_pow, one_smul]

/-! ### 1. Product Bundle and Trivializing-Subset Thom Isomorphism in All Ranks -/

section ProductThomAllRanks

private theorem prodThomPair_span_fiber_eq_top_iff {K : Type w} [CommRing K]
    {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [Subsingleton F]
    (u : (prodThomPair B F).singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) 0)
    (b : B) :
    Submodule.span K {(TopCat.singularCohomologyMap (TopPair.Hom.fst (prodThomPairFiberMap F b)) 0
        ((prodThomPair B F).singularCohomologyπ _ K _ 0 u))} = ⊤ ↔
      Submodule.span K {TopPair.singularCohomologyMap (prodThomPairFiberMap F b) 0 u} = ⊤ := by
  set Q := TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)
  have : IsEmpty Q.snd :=
    Set.isEmpty_coe_sort.2 (Set.eq_empty_of_forall_notMem fun x hx ↦ hx (Subsingleton.elim x 0))
  rw [← ConcreteCategory.comp_apply, TopPair.singularCohomologyπ_naturality,
    ConcreteCategory.comp_apply]
  let πQ := Q.singularCohomologyπ (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) 0
  constructor <;> intro hspan
  · have h1 := congrArg (Submodule.map (inv πQ).hom) hspan
    rw [Submodule.map_span, Set.image_singleton, Submodule.map_top,
      LinearMap.range_eq_top.2 (ConcreteCategory.bijective_of_isIso (inv πQ)).2,
      ← ConcreteCategory.comp_apply] at h1
    change Submodule.span K {(πQ ≫ inv πQ) _} = ⊤ at h1
    rwa [IsIso.hom_inv_id, ConcreteCategory.id_apply] at h1
  · have h1 := congrArg (Submodule.map πQ.hom) hspan
    rwa [Submodule.map_span, Set.image_singleton, Submodule.map_top,
      LinearMap.range_eq_top.2 (ConcreteCategory.bijective_of_isIso πQ).2] at h1

private theorem isUnit_singularCohomologyZeroEval_prodThomPair_of_subsingleton {K : Type w}
    [CommRing K] {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F]
    [Subsingleton F]
    {u : (prodThomPair B F).singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) 0}
    (hu : ∀ b, Submodule.span K {TopPair.singularCohomologyMap (prodThomPairFiberMap F b) 0 u} = ⊤)
    (b : B) (x : F) : IsUnit (singularCohomologyZeroEval (b, x)
      ((prodThomPair B F).singularCohomologyπ _ K _ 0 u)) := by
  set Q := TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    ((prodThomPair_span_fiber_eq_top_iff u b).2 (hu b) ▸ Submodule.mem_top :
      Q.fst.singularCohomologyZeroOne (k := K) ∈ _)
  let xQ : Q.fst := x; have h0 := congrArg (singularCohomologyZeroEval xQ) hc
  rw [map_smul, singularCohomologyZeroEval_singularCohomologyZeroOne,
    singularCohomologyZeroEval_naturality, smul_eq_mul] at h0
  change c * singularCohomologyZeroEval (TopPair.Hom.fst (prodThomPairFiberMap F b) x) _ = 1 at h0
  rw [prodThomPairFiberMap_fst_apply] at h0; exact IsUnit.of_mul_eq_one c (mul_comm c _ ▸ h0)

/-- **Product-bundle Thom isomorphism in rank zero.** Over any commutative ring `K` and
`K`-module `M`, if `F` is finite-dimensional with `finrank ℝ F = 0` and
`u ∈ H⁰(B × F, B × (F ∖ {0}); K)` restricts to a generator on every fiber, then `a ↦ π^*a ⌣ u` is
bijective in every degree. -/
theorem bijective_pullbackCup_prodThomPair_of_rank_zero {K : Type w} [CommRing K]
    (M : ModuleCat.{w} K) {B : Type w} [TopologicalSpace B] {F : Type w}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (hF : Module.finrank ℝ F = 0)
    (u : (TauCeti.prodThomPair B F).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) 0) (hu : ∀ b, Submodule.span K
      {TopPair.singularCohomologyMap (TauCeti.prodThomPairFiberMap F b) 0 u} = ⊤)
    {p m : ℕ} (h : p + 0 = m) : Function.Bijective
      ((TauCeti.prodThomPair B F).pullbackCup M (TauCeti.prodThomPairProj B F) 0 p m h u) := by
  have : Subsingleton F := finrank_zero_iff.1 hF; obtain rfl : p = m := by omega
  have : IsEmpty (TauCeti.prodThomPair B F).snd :=
    Set.isEmpty_coe_sort.2 (Set.eq_empty_of_forall_notMem fun v hv ↦ hv (Subsingleton.elim v.2 0))
  let homeo : (B × F) ≃ₜ B :=
    { toFun := Prod.fst, invFun := fun b ↦ (b, 0)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (Subsingleton.elim _ _), right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_fst
      continuous_invFun := continuous_id.prodMk continuous_const }
  have : IsIso (TauCeti.prodThomPairProj B F) := by
    rw [show TauCeti.prodThomPairProj B F = (TopCat.isoOfHomeo homeo).hom from
      TopCat.ext fun v ↦ TauCeti.prodThomPairProj_apply F v]; infer_instance
  have hcup := bijective_singularCup_left_of_forall_isUnit M
    ((TauCeti.prodThomPair B F).singularCohomologyπ _ K _ 0 u)
    (fun ⟨b, x⟩ ↦ isUnit_singularCohomologyZeroEval_prodThomPair_of_subsingleton hu b x) p
  have hπ := ConcreteCategory.bijective_of_isIso
    ((TauCeti.prodThomPair B F).singularCohomologyπ (ModuleCat.of K K) K M p)
  have hpull := ConcreteCategory.bijective_of_isIso ((TauCeti.singularCohomologyFunctor
    (ModuleCat.of K K) K M p).map (TauCeti.prodThomPairProj B F).op)
  have e : ⇑((TauCeti.prodThomPair B F).singularCohomologyπ (ModuleCat.of K K) K M p) ∘
      ⇑((TauCeti.prodThomPair B F).pullbackCup M (TauCeti.prodThomPairProj B F) 0 p p h u) =
      (fun a ↦ (TauCeti.prodThomPair B F).fst.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv
        (ρ_ M).hom p 0 p rfl a ((TauCeti.prodThomPair B F).singularCohomologyπ _ K _ 0 u)) ∘
      ⇑(TopCat.singularCohomologyMap (TauCeti.prodThomPairProj B F) p) := funext fun a ↦ by
    rw [Function.comp_apply, TopPair.pullbackCup_apply,
      TopPair.singularCohomologyπ_singularCup]; rfl
  rw [← Function.Bijective.of_comp_iff' hπ, e]; exact hcup.comp hpull

private theorem pullbackCup_prodThomPair_singularCohomologyδ_line {K : Type w} [CommRing K]
    (M : ModuleCat.{w} K) {B : Type w} [TopologicalSpace B] {F : Type w}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin 1))
    {p m : ℕ} (h : p + 1 = m) (a : (TopCat.of B).singularCohomology (ModuleCat.of K K) K M p) :
    (TauCeti.prodThomPair B F).pullbackCup M (TauCeti.prodThomPairProj B F) 1 p m h
        (((TauCeti.prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K
          (𝟙_ (ModuleCat.{w} K)) 0 1 (zero_add 1)) (TauCeti.prodThomPairPuncturedLineClass K B e))
          a =
      ((-1 : ℤ) ^ p) • TauCeti.prodThomPairSingularCohomologyLineEquiv M B e p m h a := by
  have hδ := TopPair.singularCohomologyδ_singularCup K (TauCeti.prodThomPair B F)
    (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom (add_zero p) rfl h h
    (TopCat.singularCohomologyMap (TauCeti.prodThomPairProj B F) p a)
    (TauCeti.prodThomPairPuncturedLineClass K B e)
  have hcomm := TopCat.singularCup_gradedComm (TauCeti.prodThomPair B F).snd K
    (u := (λ_ (𝟙_ (ModuleCat.{w} K))).inv) (u' := (λ_ (𝟙_ (ModuleCat.{w} K))).inv)
    (by rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, unitors_inv_equal])
    (μ := (ρ_ M).hom) (μ' := (λ_ M).hom) (braiding_leftUnitor M) (add_zero p)
    (TopCat.singularCohomologyMap (TauCeti.prodThomPairPuncturedProj B F) p a)
    (TauCeti.prodThomPairPuncturedLineClass K B e)
  simp only [mul_zero, pow_zero, one_zsmul] at hcomm
  rw [← TauCeti.map_comp_prodThomPairProj, TopCat.singularCohomologyMap_comp,
    ConcreteCategory.comp_apply] at hcomm
  rw [TauCeti.prodThomPairSingularCohomologyLineEquiv_apply, ← TauCeti.map_comp_prodThomPairProj,
    TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, hcomm, hδ,
    TopPair.pullbackCup_apply, zsmul_neg_one_pow_sq]

private theorem bijective_pullbackCup_prodThomPair_singularCohomologyδ_line {K : Type w}
    [CommRing K] (M : ModuleCat.{w} K) {B : Type w} [TopologicalSpace B] {F : Type w}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : F ≃L[ℝ] EuclideanSpace ℝ (Fin 1))
    {p m : ℕ} (h : p + 1 = m) :
    Function.Bijective ((TauCeti.prodThomPair B F).pullbackCup M (TauCeti.prodThomPairProj B F)
      1 p m h (((TauCeti.prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K
        (𝟙_ (ModuleCat.{w} K)) 0 1 (zero_add 1))
        (TauCeti.prodThomPairPuncturedLineClass K B e))) := by
  rw [show ⇑((TauCeti.prodThomPair B F).pullbackCup M (TauCeti.prodThomPairProj B F) 1 p m h
      (((TauCeti.prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K
        (𝟙_ (ModuleCat.{w} K)) 0 1 (zero_add 1))
          (TauCeti.prodThomPairPuncturedLineClass K B e))) =
      (((-1 : ℤ) ^ p) • ·) ∘ TauCeti.prodThomPairSingularCohomologyLineEquiv M B e p m h from
    funext (pullbackCup_prodThomPair_singularCohomologyδ_line M e h)]
  exact (Function.Involutive.bijective (zsmul_neg_one_pow_sq p)).comp (LinearEquiv.bijective _)

private theorem singularCohomologyMap_prodThomPairFiberMap_pullbackCup {K : Type w} [CommRing K]
    {B : Type w} [TopologicalSpace B] {F : Type w} [TopologicalSpace F] [Zero F] {r : ℕ} (b : B)
    (v : (TauCeti.prodThomPair B F).singularCohomology (RK K) K (RK K) r)
    (c : (TopCat.of B).singularCohomology (RK K) K (RK K) 0) :
    TopPair.singularCohomologyMap (TauCeti.prodThomPairFiberMap F b) r
        ((TauCeti.prodThomPair B F).pullbackCup (RK K) (TauCeti.prodThomPairProj B F) r 0 r
          (zero_add r) v c) = singularCohomologyZeroEval b c •
      TopPair.singularCohomologyMap (TauCeti.prodThomPairFiberMap F b) r v := by
  have hg : TopPair.Hom.fst (TauCeti.prodThomPairFiberMap F b) ≫ TauCeti.prodThomPairProj B F =
      TopCat.const (X := (TopPair.ofSubset (X := TopCat.of F) ({0}ᶜ : Set F)).fst)
        (Y := TopCat.of B) b ≫ 𝟙 _ := TopCat.ext fun x ↦
    (congrArg (TauCeti.prodThomPairProj B F) (TauCeti.prodThomPairFiberMap_fst_apply F b x)).trans
      (TauCeti.prodThomPairProj_apply F (b, x))
  rw [← TopPair.pullbackCup_naturality (TauCeti.prodThomPairFiberMap F b) _
      (TauCeti.prodThomPairProj B F) (𝟙 _) hg,
    TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply, TopPair.pullbackCup_apply,
    singularCohomologyMap_const_eq_singularCohomologyZeroEval_smul, map_smul,
    LinearMap.smul_apply, TopCat.singularCohomologyZeroOne_def,
    TopPair.singularCup_constSingularCocycle_left K _ (η := 𝟙 _) (by monoidal) (by monoidal)]

private theorem isUnit_of_span_prodThomPairFiber_eq_top {K : Type w} [CommRing K]
    {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {r : ℕ} (hr : Module.finrank ℝ F = r)
    (v : (TauCeti.prodThomPair B F).singularCohomology (RK K) K (RK K) r)
    (c : (TopCat.of B).singularCohomology (RK K) K (RK K) 0)
    (hgen : ∀ b, Submodule.span K {(TopPair.singularCohomologyMap
      (TauCeti.prodThomPairFiberMap F b) r ((TauCeti.prodThomPair B F).pullbackCup (RK K)
        (TauCeti.prodThomPairProj B F) r 0 r (zero_add r) v c))} = ⊤)
    (b : B) : IsUnit (singularCohomologyZeroEval b c) := by
  subst hr; have hb := congrArg (Submodule.map (singularCohomologyComplSingletonFinrankEquivSelf
    (RK K) (OpenPartialHomeomorph.refl F) (Set.mem_univ 0)).toLinearMap) (hgen b)
  rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap, Submodule.map_top,
    singularCohomologyMap_prodThomPairFiberMap_pullbackCup, map_smul, LinearEquiv.range] at hb
  exact isUnit_of_mul_isUnit_left (Ideal.span_singleton_eq_top.1 hb)

/-- **Product-bundle Thom isomorphism in rank one.** Over any commutative ring `K` and
`K`-module `M`, if `finrank ℝ F = 1` and `u ∈ H¹(B × F, B × (F ∖ {0}); K)` restricts to a
generator on every fiber, then `a ↦ π^*a ⌣ u` is bijective in every degree. -/
theorem bijective_pullbackCup_prodThomPair_of_rank_one {K : Type w} [CommRing K]
    (M : ModuleCat.{w} K) {B : Type w} [TopologicalSpace B] {F : Type w}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (hF : Module.finrank ℝ F = 1)
    (u : (TauCeti.prodThomPair B F).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) 1) (hu : ∀ b, Submodule.span K
      {TopPair.singularCohomologyMap (TauCeti.prodThomPairFiberMap F b) 1 u} = ⊤)
    {p m : ℕ} (h : p + 1 = m) : Function.Bijective
      ((TauCeti.prodThomPair B F).pullbackCup M (TauCeti.prodThomPairProj B F) 1 p m h u) := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  obtain ⟨e⟩ : Nonempty (F ≃L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
    ⟨ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hF])⟩
  set v := (TauCeti.prodThomPair B F).singularCohomologyδ (𝟙_ (ModuleCat.{w} K)) K
    (𝟙_ (ModuleCat.{w} K)) 0 1 (zero_add 1) (TauCeti.prodThomPairPuncturedLineClass K B e)
  have hv := fun (N : ModuleCat.{w} K) (q n : ℕ) (hq : q + 1 = n) ↦
    bijective_pullbackCup_prodThomPair_singularCohomologyδ_line (B := B) N e hq
  obtain ⟨c, hc_eq⟩ := (hv (RK K) 0 1 (zero_add 1)).2 u
  obtain ⟨c', hcc', hc'c⟩ := exists_singularCup_eq_one c fun b ↦
    isUnit_of_span_prodThomPairFiber_eq_top hF v c (fun b' ↦ hc_eq.symm ▸ hu b') b
  rw [show ⇑((TauCeti.prodThomPair B F).pullbackCup M (TauCeti.prodThomPairProj B F) 1 p m h u) =
      ⇑((TauCeti.prodThomPair B F).pullbackCup M (TauCeti.prodThomPairProj B F) 1 p m h v) ∘
        fun a ↦ (TopCat.of B).singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ M).hom
          p 0 p rfl a c from funext fun a ↦ hc_eq ▸
    TopPair.pullbackCup_pullbackCup _ _ (add_zero p) (zero_add 1) h h v c a]
  exact (hv M p m h).comp (bijective_singularCup_left_of_singularCup_eq_one hcc' hc'c M p)

/-- **Product-bundle Thom isomorphism in all finite ranks.** Over any commutative ring `K` and
`K`-module `M`, for any finite-dimensional real normed space `F` and class
`u ∈ Hʳ(B × F, B × (F ∖ {0}); K)` restricting to a generator on every fiber, `a ↦ π^*a ⌣ u` is
bijective in every degree. -/
theorem bijective_pullbackCup_prodThomPair_of_finiteDimensional {K : Type w} [CommRing K]
    (M : ModuleCat.{w} K) {B : Type w} [TopologicalSpace B] {F : Type w}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (u : (TauCeti.prodThomPair B F).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) (Module.finrank ℝ F)) (hu : ∀ b, Submodule.span K
      {TopPair.singularCohomologyMap (TauCeti.prodThomPairFiberMap F b)
        (Module.finrank ℝ F) u} = ⊤) {p m : ℕ} (h : p + Module.finrank ℝ F = m) :
    Function.Bijective
      ((TauCeti.prodThomPair B F).pullbackCup M (TauCeti.prodThomPairProj B F) _ p m h u) := by
  by_cases h0 : Module.finrank ℝ F = 0
  · generalize hr : Module.finrank ℝ F = r at u hu h; obtain rfl : r = 0 := hr.symm.trans h0
    exact bijective_pullbackCup_prodThomPair_of_rank_zero M h0 u hu h
  · by_cases h1 : Module.finrank ℝ F = 1
    · generalize hr : Module.finrank ℝ F = r at u hu h; obtain rfl : r = 1 := hr.symm.trans h1
      exact bijective_pullbackCup_prodThomPair_of_rank_one M h1 u hu h
    · exact TauCeti.bijective_pullbackCup_prodThomPair M (by omega) u hu h

private theorem span_prodThomPairFiber_thomPairOverIso_inv
    {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : B → Type w} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {K : Type w} [CommRing K]
    {u : (TauCeti.thomPair F E).singularCohomology (RK K) K (RK K) (Module.finrank ℝ F)}
    (hu : TauCeti.IsThomClass F E u) (e : Trivialization F (π F E)) [e.IsLinear ℝ]
    {W : Set B} (hW : W ⊆ e.baseSet) (b : W) : Submodule.span K
      {TopPair.singularCohomologyMap (TauCeti.prodThomPairFiberMap F b) (Module.finrank ℝ F) <|
        TopPair.singularCohomologyMap (e.thomPairOverIso ℝ hW).inv (Module.finrank ℝ F) <|
          TopPair.singularCohomologyMap (TopCat.restrictPreimagePairMap
            (X := TopCat.of (Bundle.TotalSpace F E)) (π F E) (TauCeti.zeroSectionCompl F E) W)
            (Module.finrank ℝ F) u} = ⊤ := by
  set ψ := (e.continuousLinearEquivAt ℝ b.1 (hW b.2)).complZeroPairIso
  have : IsIso (TopPair.singularCohomologyMap (R := RK K) (k := K) (M := RK K)
      ψ.inv (Module.finrank ℝ F)) := isIso_singularCohomologyMap_of_iso _ _ ψ.symm _
  have hb := congrArg (Submodule.map (TopPair.singularCohomologyMap (R := RK K) (k := K)
    (M := RK K) ψ.inv _).hom) ((TauCeti.isThomClass_iff.1 hu).2 b.1)
  rw [Submodule.map_span, Set.image_singleton, Submodule.map_top,
    LinearMap.range_eq_top.2 (ConcreteCategory.bijective_of_isIso _).2] at hb
  rwa [← TopPair.singularCohomologyMap_comp_apply,
    e.prodThomPairFiberMap_comp_thomPairOverIso_inv ℝ hW, TopPair.singularCohomologyMap_comp_apply,
    ← TopPair.singularCohomologyMap_comp_apply (TauCeti.fiberThomPairOverMap F E b.2),
    TauCeti.fiberThomPairOverMap_comp_restrictPreimagePairMap]

/-- **Trivializing-subset Thom isomorphism in all finite ranks.** Over any commutative ring `K`
and `K`-module `M`, for any finite-dimensional real vector bundle `E → B`, Thom class `u`, and
subset `W` contained in the base set of a linear trivialization, `TopCat.pullbackCupRestrict` over
`W` is bijective in every degree. -/
theorem isThomClass_bijective_pullbackCupRestrict_of_subset_baseSet
    {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] {K : Type w} [CommRing K] (M : ModuleCat.{w} K)
    {u : (TauCeti.thomPair F E).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) (Module.finrank ℝ F)} (hu : TauCeti.IsThomClass F E u)
    (e : Trivialization F (π F E)) [e.IsLinear ℝ] {W : Set B} (hW : W ⊆ e.baseSet) {p m : ℕ}
    (h : p + Module.finrank ℝ F = m) : Function.Bijective
      (TopCat.pullbackCupRestrict (TauCeti.thomPairProj F E) (TauCeti.zeroSectionCompl F E) M
        W _ p m h u) := by
  set φ := e.thomPairOverIso ℝ hW
  set g : (TauCeti.thomPairOver F E W).fst ⟶ TopCat.of W := TopCat.ofHom
    ((⟨π F E, FiberBundle.continuous_proj F E⟩ : C(Bundle.TotalSpace F E, B)).restrictPreimage W)
  have hg : TopPair.Hom.fst φ.hom ≫ TauCeti.prodThomPairProj W F = g ≫ 𝟙 _ :=
    TopCat.ext fun v ↦ (TauCeti.prodThomPairProj_apply F _).trans
      (congrArg Prod.fst (e.thomPairOverIso_hom_fst_apply ℝ hW v))
  set uW := TopPair.singularCohomologyMap (TopCat.restrictPreimagePairMap
    (X := TopCat.of (Bundle.TotalSpace F E)) (π F E) (TauCeti.zeroSectionCompl F E) W) _ u
  have key := (TopPair.bijective_pullbackCup_iff_of_isIso φ.hom (𝟙 _) hg h
    (TopPair.singularCohomologyMap φ.inv _ uW)).2
    (bijective_pullbackCup_prodThomPair_of_finiteDimensional M _
      (span_prodThomPairFiber_thomPairOverIso_inv hu e hW) h)
  rw [← TopPair.singularCohomologyMap_comp_apply, φ.hom_inv_id,
    TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply] at key
  suffices ∀ π' : TopCat.of (Bundle.TotalSpace F E) ⟶ TopCat.of B, π' = TauCeti.thomPairProj F E →
      Function.Bijective (TopCat.pullbackCupRestrict π' (TauCeti.zeroSectionCompl F E)
        M W _ p m h u) from this _ rfl
  intro π' hπ'; rw [TopCat.pullbackCupRestrict_apply]; rw [TauCeti.thomPairProj_def] at hπ'
  subst hπ'; exact key

end ProductThomAllRanks

/-! ### 2. Arbitrary-Base Thom Isomorphism over Any Field `K` -/

section ArbitraryBaseField

private abbrev bundleProj {B : Type w} [TopologicalSpace B] (F : Type*) [TopologicalSpace F]
    (E : B → Type w) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] : TopCat.of (Bundle.TotalSpace F E) ⟶ TopCat.of B :=
  TopCat.ofHom ⟨π F E, FiberBundle.continuous_proj F E⟩

private theorem bijective_pullbackCupRestrict_biUnion_allRanks {B : Type w} [TopologicalSpace B]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type w} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
    {K : Type w} [CommRing K] (M : ModuleCat.{w} K)
    {u : (TauCeti.thomPair F E).singularCohomology (RK K) K (RK K) (Module.finrank ℝ F)}
    (hu : TauCeti.IsThomClass F E u) {ι : Type*} (s : Finset ι) {W : ι → Set B}
    (hWo : ∀ i ∈ s, IsOpen (W i))
    (hWe : ∀ i ∈ s, ∃ (e : Trivialization F (π F E)) (_ : e.IsLinear ℝ), W i ⊆ e.baseSet)
    {p m : ℕ} (hm : p + Module.finrank ℝ F = m) :
    Function.Bijective (TopCat.pullbackCupRestrict (bundleProj F E)
      (TauCeti.zeroSectionCompl F E) M (⋃ i ∈ s, W i) (Module.finrank ℝ F) p m hm u) := by
  subst hm; classical
  have hbase : ∀ (e : Trivialization F (π F E)) [e.IsLinear ℝ] {V : Set B} (hV : V ⊆ e.baseSet)
      (q : ℕ), Function.Bijective (TopCat.pullbackCupRestrict (bundleProj F E)
        (TauCeti.zeroSectionCompl F E) M V (Module.finrank ℝ F) q (q + Module.finrank ℝ F) rfl
          u) := fun e _ V hV q ↦ by
    have h := isThomClass_bijective_pullbackCupRestrict_of_subset_baseSet M hu e hV (p := q) rfl
    exact (by rintro π' rfl; exact h : ∀ π' : TopCat.of (Bundle.TotalSpace F E) ⟶ TopCat.of B,
      π' = TauCeti.thomPairProj F E → Function.Bijective (TopCat.pullbackCupRestrict π'
        (TauCeti.zeroSectionCompl F E) M V (Module.finrank ℝ F) q
        (q + Module.finrank ℝ F) rfl u)) (bundleProj F E)
      (TauCeti.thomPairProj_def (F := F) (E := E)).symm
  induction s using Finset.induction_on generalizing W p with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset ι), W i) = ∅ by simp]
    have h₁ := ModuleCat.subsingleton_of_isZero (TauCeti.isZero_singularCohomology_of_isEmpty
      (R := RK K) (k := K) (M := M) (TopCat.of (∅ : Set B)) p)
    have h₂ := ModuleCat.subsingleton_of_isZero
      (TopPair.isZero_singularCohomology_of_isZero_singularHomology (k := K)
        (TauCeti.thomPairOver F E ∅) (RK K) M (p + Module.finrank ℝ F) fun j _ ↦
          TauCeti.isZero_singularHomology_thomPairOver_empty _ j)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    obtain ⟨e, _, he⟩ := hWe a (Finset.mem_insert_self a s)
    have hUV : W a ∩ ⋃ i ∈ s, W i ⊆ e.baseSet := inter_subset_left.trans he
    refine TopCat.bijective_pullbackCupRestrict_union _ _ M (hWo a (Finset.mem_insert_self a s))
      (isOpen_iUnion fun i ↦ isOpen_iUnion fun hi ↦ hWo i (Finset.mem_insert_of_mem hi)) u
      (fun q _ ↦ hbase e he q) (fun q _ ↦ ih (p := q)
        (fun i hi ↦ hWo i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hWe i (Finset.mem_insert_of_mem hi))) (fun q _ ↦ hbase e hUV q)
      (fun j hj ↦ (TauCeti.isZero_singularCohomology_prodThomPair (RK K) M _ F
        (by omega)).of_iso ((TopPair.singularCohomologyFunctor (RK K) K M j).mapIso
          (e.thomPairOverIso ℝ hUV).op).symm) rfl

private abbrev restrictBaseProj {B : Type w} [TopologicalSpace B] (F : Type*) [TopologicalSpace F]
    (E : B → Type w) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, Zero (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] (W : Set B) :
    (TauCeti.thomPairOver F E W).fst ⟶ TopCat.of W :=
  TopCat.ofHom ((TopCat.Hom.hom (bundleProj F E)).restrictPreimage W)

private def homologyThomMapOver {B : Type w} [TopologicalSpace B] (F : Type*) [TopologicalSpace F]
    (E : B → Type w) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, Zero (E b)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {K : Type w} [CommRing K]
    (A : ModuleCat.{w} K) (W : Set B) {n p m : ℕ} (h : n + p = m)
    (u : (TauCeti.thomPair F E).singularCohomology (RK K) K (RK K) n) :
    (TauCeti.thomPairOver F E W).singularHomology A m ⟶
      ((singularHomologyFunctor (ModuleCat.{w} K) p).obj A).obj (TopCat.of W) :=
  (TauCeti.thomPairOver F E W).singularCap K (λ_ A).inv (λ_ A).hom n p m h
      (TopPair.singularCohomologyMap (TopCat.restrictPreimagePairMap
        (X := TopCat.of (Bundle.TotalSpace F E)) (π F E) (TauCeti.zeroSectionCompl F E) W) n u) ≫
    ((singularHomologyFunctor (ModuleCat.{w} K) p).obj A).map (restrictBaseProj F E W)

private theorem homologyThomMapOver_comp_singularKronecker {B : Type w} [TopologicalSpace B]
    (F : Type*) [TopologicalSpace F] (E : B → Type w) [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, Zero (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {K : Type w} [CommRing K]
    (W : Set B) {n p m : ℕ} (h : n + p = m)
    (u : (TauCeti.thomPair F E).singularCohomology (𝟙_ (ModuleCat.{w} K)) K
      (𝟙_ (ModuleCat.{w} K)) n)
    (a : (TopCat.of W).singularCohomology (𝟙_ (ModuleCat.{w} K)) K
      (𝟙_ (ModuleCat.{w} K)) p) :
    homologyThomMapOver F E (RK K) W h u ≫ (TopCat.of W).singularKronecker K p a =
      ((-1 : ℤ) ^ (n * p)) • (TauCeti.thomPairOver F E W).singularKronecker K m
        (TopCat.pullbackCupRestrict (bundleProj F E) (TauCeti.zeroSectionCompl F E)
          (RK K) W n p m (by omega) u a) := by
  have hcap := TopPair.singularCap_comp_singularKronecker (TauCeti.thomPairOver F E W) K
    (λ_ (𝟙_ (ModuleCat.{w} K))).inv n p m h
    (TopPair.singularCohomologyMap (TopCat.restrictPreimagePairMap
      (X := TopCat.of (Bundle.TotalSpace F E)) (π F E) (TauCeti.zeroSectionCompl F E) W) n u)
    (TopCat.singularCohomologyMap (restrictBaseProj F E W) p a)
  have hcomm := TopPair.singularCup_gradedComm K (TauCeti.thomPairOver F E W)
    (u := (λ_ (𝟙_ (ModuleCat.{w} K))).inv) (u' := (λ_ (𝟙_ (ModuleCat.{w} K))).inv)
    (μ := (ρ_ (𝟙_ (ModuleCat.{w} K))).hom) (μ' := (λ_ (𝟙_ (ModuleCat.{w} K))).hom)
    (by rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, unitors_inv_equal])
    (braiding_leftUnitor _) (p := p) (q := n) (n := m) (by omega)
    (TopCat.singularCohomologyMap (restrictBaseProj F E W) p a)
    (TopPair.singularCohomologyMap (TopCat.restrictPreimagePairMap
      (X := TopCat.of (Bundle.TotalSpace F E)) (π F E) (TauCeti.zeroSectionCompl F E) W) n u)
  rw [homologyThomMapOver, Category.assoc, ← TopCat.singularKronecker_naturality]
  refine hcap.trans ?_; rw [hcomm, map_zsmul, mul_comm, TopCat.pullbackCupRestrict_apply]
  exact congrArg (fun x ↦ ((-1 : ℤ) ^ (n * p)) • (TauCeti.thomPairOver F E W).singularKronecker
    K m x) (TopPair.pullbackCup_apply (TauCeti.thomPairOver F E W) (restrictBaseProj F E W)
      (by omega) _ a).symm

private theorem bijective_homologyThomMapOver_iff {B : Type w} [TopologicalSpace B]
    (F : Type*) [TopologicalSpace F] (E : B → Type w) [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, Zero (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {K : Type w} [Field K]
    (W : Set B) {n p m : ℕ} (h : n + p = m)
    (u : (TauCeti.thomPair F E).singularCohomology (RK K) K (RK K) n) :
    Function.Bijective (homologyThomMapOver F E (RK K) W h u).hom ↔
      Function.Bijective (TopCat.pullbackCupRestrict (bundleProj F E)
        (TauCeti.zeroSectionCompl F E) (RK K) W n p m (by omega) u) := by
  set T := (homologyThomMapOver F E (RK K) W h u).hom
  have hc : ((-1 : K) ^ (n * p)) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have key : ∀ a, (TauCeti.thomPairOver F E W).singularCohomologyDualEquiv m
      (TopCat.pullbackCupRestrict (bundleProj F E) (TauCeti.zeroSectionCompl F E)
        (RK K) W n p m (by omega) u a) = LinearEquiv.smulOfNeZero K _ _ hc
        (T.dualMap ((TopCat.of W).singularCohomologyDualEquiv p a)) := fun a ↦
    LinearMap.ext fun x ↦ by
    have hx := congrArg (fun φ ↦ φ.hom x) (homologyThomMapOver_comp_singularKronecker F E W h u a)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zsmul,
      LinearMap.smul_apply] at hx
    rw [LinearEquiv.smulOfNeZero_apply, LinearMap.smul_apply, LinearMap.dualMap_apply,
      TopPair.singularCohomologyDualEquiv_apply, TopCat.singularCohomologyDualEquiv_apply, hx]
    simp [← Int.cast_smul_eq_zsmul K, ← mul_assoc, ← mul_pow]
  rw [show ⇑(TopCat.pullbackCupRestrict (bundleProj F E) (TauCeti.zeroSectionCompl F E) (RK K) W
      n p m (by omega) u) = ⇑((TauCeti.thomPairOver F E W).singularCohomologyDualEquiv m).symm ∘
      ⇑(LinearEquiv.smulOfNeZero K _ _ hc) ∘ ⇑T.dualMap ∘
        ⇑((TopCat.of W).singularCohomologyDualEquiv p) from
    funext fun a ↦ by simp only [Function.comp_apply, ← key, LinearEquiv.symm_apply_apply]]
  rw [EquivLike.comp_bijective, EquivLike.comp_bijective, EquivLike.bijective_comp,
    LinearMap.dualMap_bijective_iff]

private theorem homologyThomMapOver_naturality {B : Type w} [TopologicalSpace B]
    (F : Type*) [TopologicalSpace F] (E : B → Type w) [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, Zero (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {K : Type w} [CommRing K]
    (A : ModuleCat.{w} K) {W W' : Set B} (hWW' : W ⊆ W') {n p m : ℕ} (h : n + p = m)
    (u : (TauCeti.thomPair F E).singularCohomology (RK K) K (RK K) n) :
    homologyThomMapOver F E A W h u ≫ ((singularHomologyFunctor (ModuleCat.{w} K) p).obj A).map
        (TopCat.ofHom (ContinuousMap.inclusion hWW')) =
      TopPair.singularHomologyMap (TauCeti.thomPairOverMap F E hWW') A m ≫
        homologyThomMapOver F E A W' h u := by
  have hproj : restrictBaseProj F E W ≫ TopCat.ofHom (ContinuousMap.inclusion hWW') =
      TopPair.Hom.fst (TauCeti.thomPairOverMap F E hWW') ≫ restrictBaseProj F E W' := by
    rw [TauCeti.thomPairOverMap_fst]; exact TopCat.ext fun _ ↦ rfl
  rw [homologyThomMapOver, homologyThomMapOver, Category.assoc, ← Functor.map_comp, hproj,
    Functor.map_comp, ← Category.assoc,
    ← TauCeti.thomPairOverMap_comp_restrictPreimagePairMap F E hWW',
    TopPair.singularCohomologyMap_comp_apply, TopPair.singularCap_naturality, Category.assoc]

private theorem homologyThomMapOver_comp_subtypeVal {B : Type w} [TopologicalSpace B]
    (F : Type*) [TopologicalSpace F] (E : B → Type w) [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, Zero (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {K : Type w} [CommRing K]
    (A : ModuleCat.{w} K) (W : Set B) {n p m : ℕ} (h : n + p = m)
    (u : (TauCeti.thomPair F E).singularCohomology (RK K) K (RK K) n) :
    homologyThomMapOver F E A W h u ≫ ((singularHomologyFunctor (ModuleCat.{w} K) p).obj A).map
        (TopCat.ofHom (ContinuousMap.subtypeVal W)) =
      TopPair.singularHomologyMap (TauCeti.thomPairOverMap F E (subset_univ W) ≫
          (TauCeti.thomPairOverUnivIso F E).hom) A m ≫
        TauCeti.homologyThomMap F E A n p m h u := by
  have hpair : TauCeti.thomPairOverMap F E (subset_univ W) ≫
      (TauCeti.thomPairOverUnivIso F E).hom = TopCat.restrictPreimagePairMap
        (X := TopCat.of (Bundle.TotalSpace F E)) (π F E) (TauCeti.zeroSectionCompl F E) W := by
    rw [TauCeti.thomPairOverUnivIso_hom, TauCeti.thomPairOverMap_comp_restrictPreimagePairMap]
  have hproj : restrictBaseProj F E W ≫ TopCat.ofHom (ContinuousMap.subtypeVal W) =
      TopPair.Hom.fst (TopCat.restrictPreimagePairMap (X := TopCat.of (Bundle.TotalSpace F E))
        (π F E) (TauCeti.zeroSectionCompl F E) W) ≫ TauCeti.thomPairProj F E := by
    rw [TopCat.restrictPreimagePairMap_fst]
    exact TopCat.ext fun v ↦ (TauCeti.thomPairProj_apply F E v.1).symm
  rw [hpair, homologyThomMapOver, TauCeti.homologyThomMap_apply, Category.assoc, ← Functor.map_comp,
    hproj, Functor.map_comp, ← Category.assoc, TopPair.singularCap_naturality, Category.assoc]

private theorem isIso_homologyThomMap_of_isThomClass {B : Type w} [TopologicalSpace B]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {E : B → Type w} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] [VectorBundle ℝ F E]
    {K : Type w} [Field K]
    {u : (TauCeti.thomPair F E).singularCohomology (RK K) K (RK K) (Module.finrank ℝ F)}
    (hu : TauCeti.IsThomClass F E u) (p m : ℕ) (h : Module.finrank ℝ F + p = m) :
    IsIso (TauCeti.homologyThomMap F E (RK K) (Module.finrank ℝ F) p m h u) := by
  let W : Finset B → Set B := fun s ↦ ⋃ b ∈ s, (trivializationAt F E b).baseSet
  let Dbase : Finset B ⥤ TopCat.{w} :=
    { obj := fun s ↦ TopCat.of (W s)
      map := fun f ↦ TopCat.ofHom
        (ContinuousMap.inclusion (biUnion_subset_biUnion_left (Finset.coe_subset.2 f.le)))
      map_id := fun _ ↦ TopCat.ext fun _ ↦ by rw [TopCat.id_app]; exact Subtype.ext rfl
      map_comp := fun _ _ ↦ TopCat.ext fun _ ↦ by rw [TopCat.comp_app]; exact Subtype.ext rfl }
  let cbase : Cocone Dbase :=
    { pt := TopCat.of B
      ι := { app := fun s ↦ TopCat.ofHom (ContinuousMap.subtypeVal (W s))
             naturality := fun _ _ _ ↦ by ext; rfl } }
  have hK : ∀ Kset : Set cbase.pt, IsCompact Kset →
      ∃ s, Kset ⊆ Set.range (cbase.ι.app s) := fun _ hKset ↦ by
    obtain ⟨s, hs⟩ := hKset.elim_finite_subcover (fun b : B ↦ (trivializationAt F E b).baseSet)
      (fun b ↦ (trivializationAt F E b).open_baseSet)
      fun b _ ↦ mem_iUnion.2 ⟨b, mem_baseSet_trivializationAt F E b⟩
    exact ⟨s, fun x hx ↦ ⟨⟨x, hs hx⟩, rfl⟩⟩
  let hcbase := TauCeti.isColimitMapCoconeSingularHomology (RK K) p cbase
    (fun _ ↦ Topology.IsEmbedding.subtypeVal) hK
  let cpair := TauCeti.thomPairFiniteTrivializingUnionCocone (F := F) (E := E)
  let hcpair := TauCeti.isColimitMapCoconeSingularHomologyThomPairFiniteTrivializingUnion
    (F := F) (E := E) (RK K) m
  have hIsoOver (s : Finset B) : IsIso (homologyThomMapOver F E (RK K) (W s) h u) :=
    (LinearEquiv.ofBijective _ ((bijective_homologyThomMapOver_iff F E (W s) h u).2
      (bijective_pullbackCupRestrict_biUnion_allRanks (RK K) hu s
        (fun b _ ↦ (trivializationAt F E b).open_baseSet)
        (fun b _ ↦ ⟨trivializationAt F E b, inferInstance, subset_rfl⟩)
        (by omega)))).toModuleIso.isIso_hom
  let ι_pair (s : Finset B) := TopPair.singularHomologyMap
    (TauCeti.thomPairOverMap F E (subset_univ (W s)) ≫ (TauCeti.thomPairOverUnivIso F E).hom)
    (RK K) m
  let coconeInv : Cocone (Dbase ⋙ (singularHomologyFunctor (ModuleCat.{w} K) p).obj (RK K)) :=
    { pt := (TauCeti.thomPair F E).singularHomology (RK K) m
      ι := { app := fun s ↦ inv (homologyThomMapOver F E (RK K) (W s) h u) ≫ ι_pair s
             naturality := fun s t f ↦ by
               have hsub : W s ⊆ W t := biUnion_subset_biUnion_left (Finset.coe_subset.2 f.le)
               have hinv : ((singularHomologyFunctor (ModuleCat.{w} K) p).obj (RK K)).map
                   (TopCat.ofHom (ContinuousMap.inclusion hsub)) ≫
                   inv (homologyThomMapOver F E (RK K) (W t) h u) =
                   inv (homologyThomMapOver F E (RK K) (W s) h u) ≫
                     TopPair.singularHomologyMap (TauCeti.thomPairOverMap F E hsub) (RK K) m := by
                 rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
                 exact homologyThomMapOver_naturality F E (RK K) hsub h u
               have hι : TopPair.singularHomologyMap (TauCeti.thomPairOverMap F E hsub) (RK K) m ≫
                   ι_pair t = ι_pair s := by
                 simp only [ι_pair, ← TopPair.singularHomologyMap_comp,
                   TauCeti.thomPairOverMap_comp_thomPairOverMap_assoc]
               dsimp only [Dbase, Functor.comp_map, Functor.const_obj_obj, Functor.const_obj_map]
               rw [Category.comp_id, ← Category.assoc, hinv, Category.assoc, hι] } }
  let Φ := TauCeti.homologyThomMap F E (RK K) (Module.finrank ℝ F) p m h u
  let ψ := hcbase.desc coconeInv
  refine ⟨⟨ψ, ?_, hcbase.hom_ext fun s ↦ ?_⟩⟩
  · have hpt : ((TopPair.singularHomologyFunctor (RK K) m).mapCocone cpair).pt =
        (TauCeti.thomPair F E).singularHomology (RK K) m := by simp [cpair]
    rw [← cancel_epi (eqToHom hpt)]; refine hcpair.hom_ext fun s ↦ ?_
    have hleg :=
      TauCeti.singularHomologyFunctor_mapCocone_thomPairFiniteTrivializingUnionCocone_ι_app
        (F := F) (E := E) (RK K) m s
    have hfac := hcbase.fac coconeInv s
    have hsub := homologyThomMapOver_comp_subtypeVal F E (RK K) (W s) h u
    dsimp only [Functor.mapCocone_ι_app, Functor.mapCocone_pt, cpair] at hleg hfac ⊢
    rw [← Category.assoc, hleg, Category.assoc, ← Category.assoc (ι_pair s), ← hsub, Category.assoc]
    change eqToHom _ ≫ homologyThomMapOver F E (RK K) (W s) h u ≫
        (((singularHomologyFunctor (ModuleCat.{w} K) p).obj (RK K)).map (cbase.ι.app s) ≫ ψ) = _
    rw [hfac, ← Category.assoc (homologyThomMapOver _ _ _ _ _ _), IsIso.hom_inv_id,
      Category.id_comp, ← Category.assoc, ← hleg, Category.comp_id]
  · have hfac := hcbase.fac coconeInv s
    have hsub := homologyThomMapOver_comp_subtypeVal F E (RK K) (W s) h u
    dsimp only [Functor.mapCocone_ι_app, Functor.mapCocone_pt] at hfac ⊢
    rw [← Category.assoc, hfac, Category.assoc]
    change inv (homologyThomMapOver F E (RK K) (W s) h u) ≫ (ι_pair s ≫ Φ) = _
    rw [← hsub, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp, Category.comp_id]

private theorem thomMap_comp_singularKronecker_module {B : Type w} [TopologicalSpace B]
    (F : Type*) [TopologicalSpace F] (E : B → Type w) [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, Zero (E b)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E] {K : Type w} [CommRing K]
    (M : ModuleCat.{w} K) {r p m : ℕ} (h : r + p = m)
    (u : (TauCeti.thomPair F E).singularCohomology (𝟙_ (ModuleCat.{w} K)) K
      (𝟙_ (ModuleCat.{w} K)) r)
    (a : (TopCat.of B).singularCohomology (𝟙_ (ModuleCat.{w} K)) K M p) :
    TauCeti.homologyThomMap F E (RK K) r p m h u ≫ (TopCat.of B).singularKronecker K p a =
      ((-1 : ℤ) ^ (r * p)) • (TauCeti.thomPair F E).singularKronecker K m
        (TauCeti.thomMap F E M r p m (by omega) u a) := by
  have hcap := TopPair.singularCap_comp_singularKronecker (TauCeti.thomPair F E) K
    (λ_ (𝟙_ (ModuleCat.{w} K))).inv r p m h u
    (TopCat.singularCohomologyMap (TauCeti.thomPairProj F E) p a)
  have hcomm := TopPair.singularCup_gradedComm K (TauCeti.thomPair F E)
    (u := (λ_ (𝟙_ (ModuleCat.{w} K))).inv) (u' := (λ_ (𝟙_ (ModuleCat.{w} K))).inv)
    (μ := (ρ_ M).hom) (μ' := (λ_ M).hom)
    (by rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, unitors_inv_equal])
    (braiding_leftUnitor M) (p := p) (q := r) (n := m) (by omega)
    (TopCat.singularCohomologyMap (TauCeti.thomPairProj F E) p a) u
  rw [TauCeti.homologyThomMap_apply, Category.assoc, ← TopCat.singularKronecker_naturality]
  refine hcap.trans ?_; rw [hcomm, map_zsmul, mul_comm, TauCeti.thomMap_apply]

/-- **Arbitrary-base Thom isomorphism over any field.** For any finite-dimensional real vector
bundle `E → B` over an arbitrary topological base `B`, any field `K`, any `K`-module `M`, and any
Thom class `u ∈ Hʳ(E, E₀; K)`, the Thom map `a ↦ π^*a ⌣ u` is bijective in every degree. -/
theorem isThomIsoClass_of_isThomClass
    {B : Type w} [TopologicalSpace B] {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {E : B → Type w} [TopologicalSpace (Bundle.TotalSpace F E)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
    [FiberBundle F E] [VectorBundle ℝ F E] {K : Type w} [Field K] (M : ModuleCat.{w} K)
    {u : (TauCeti.thomPair F E).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) (Module.finrank ℝ F)}
    (hu : TauCeti.IsThomClass F E u) : TauCeti.IsThomIsoClass F E M u := by
  intro p m h
  have : IsIso (TauCeti.homologyThomMap F E (RK K) (Module.finrank ℝ F) p m (by omega) u) :=
    isIso_homologyThomMap_of_isThomClass hu p m (by omega)
  have h1 := TopCat.singularKronecker_bijective_of_projective_homology (TopCat.of B) (RK K) M p
  have hpre : Function.Bijective (fun f : (((singularHomologyFunctor (ModuleCat.{w} K) p).obj
      (RK K)).obj (TopCat.of B) ⟶ M) ↦
      TauCeti.homologyThomMap F E (RK K) (Module.finrank ℝ F) p m (by omega) u ≫ f) :=
    ⟨fun f g hfg ↦ (cancel_epi _).1 hfg, fun g ↦ ⟨inv _ ≫ g, IsIso.hom_inv_id_assoc _ g⟩⟩
  rw [show ⇑(TauCeti.thomMap F E M (Module.finrank ℝ F) p m h u) =
      ⇑(TopPair.singularKroneckerEquivOfProjectiveHomology (TauCeti.thomPair F E)
        (RK K) M m).symm ∘ (fun f ↦ ((-1 : ℤ) ^ (Module.finrank ℝ F * p)) • f) ∘
        (fun f ↦ TauCeti.homologyThomMap F E (RK K) (Module.finrank ℝ F) p m (by omega) u ≫ f) ∘
        ⇑((TopCat.of B).singularKronecker (R := RK K) (M := M) K p) from funext fun a ↦ by
    simp only [Function.comp_apply, LinearEquiv.eq_symm_apply,
      TopPair.singularKroneckerEquivOfProjectiveHomology_apply]
    rw [thomMap_comp_singularKronecker_module F E M (by omega) u a, zsmul_neg_one_pow_sq]]
  exact (LinearEquiv.bijective _).comp ((Function.Involutive.bijective
    (zsmul_neg_one_pow_sq (Module.finrank ℝ F * p))).comp (hpre.comp h1))

end ArbitraryBaseField

/-! ### 3. Unique Mod-2 Thom Class, Naturality, and Whitney Sum -/

section ModTwoThom

private abbrev M₂ : ModuleCat.{0} (ZMod 2) := ModuleCat.of (ZMod 2) (ZMod 2)

private def castCoh {P : TopPair.{w}} {K : Type w} [CommRing K] {d₁ d₂ : ℕ} (h : d₁ = d₂) :
    P.singularCohomology (RK K) K (RK K) d₁ ≃ₗ[K] P.singularCohomology (RK K) K (RK K) d₂ :=
  h ▸ LinearEquiv.refl K _

/-- The Thom pair `(E, E ∖ 0)` of a finite-rank real coordinate vector bundle `E`. -/
abbrev finiteRankThomPair {B : Type} [TopologicalSpace B] (E : TauCeti.FiniteRankBundleCore ℝ B) :
    TopPair.{0} := TauCeti.thomPair (Fin E.rank → ℝ) E.core.Fiber

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.finiteRankThomPair`. -/
theorem finiteRankThomPair_def {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) :
    finiteRankThomPair E = TauCeti.thomPair (Fin E.rank → ℝ) E.core.Fiber := rfl

/-- The unique mod-`2` Thom class `w_E ∈ H^{rank E}(E, E ∖ 0; ℤ/2ℤ)` of a finite-rank real
coordinate vector bundle `E`. -/
def finiteRankThomClass {B : Type} [TopologicalSpace B] (E : TauCeti.FiniteRankBundleCore ℝ B) :
    (finiteRankThomPair E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) E.rank := castCoh (Module.finrank_fin_fun ℝ (n := E.rank))
  (TauCeti.existsUnique_isThomClass_of_subsingleton_units (F := Fin E.rank → ℝ)
    (E := E.core.Fiber) (ZMod 2)).choose

private theorem finiteRankThomClass_spec {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) :
    TauCeti.IsThomClass (Fin E.rank → ℝ) E.core.Fiber
        ((Module.finrank_fin_fun ℝ (n := E.rank)).symm ▸ finiteRankThomClass E) ∧
      ∀ v : (finiteRankThomPair E).singularCohomology M₂ (ZMod 2) M₂ E.rank,
        TauCeti.IsThomClass (Fin E.rank → ℝ) E.core.Fiber
          ((Module.finrank_fin_fun ℝ (n := E.rank)).symm ▸ v) → v = finiteRankThomClass E := by
  obtain ⟨hT, huniq⟩ := (TauCeti.existsUnique_isThomClass_of_subsingleton_units
    (F := Fin E.rank → ℝ) (E := E.core.Fiber) (ZMod 2)).choose_spec
  refine ⟨?_, fun v hv ↦ ?_⟩
  · have hcast : ∀ {d : ℕ} (hd : Module.finrank ℝ (Fin E.rank → ℝ) = d)
        (w : (finiteRankThomPair E).singularCohomology M₂ (ZMod 2) M₂
          (Module.finrank ℝ (Fin E.rank → ℝ))),
        (hd.symm ▸ castCoh hd w) = w := by rintro d rfl w; rfl
    rw [finiteRankThomClass, hcast]; exact hT
  · have hcast : ∀ {d : ℕ} (hd : Module.finrank ℝ (Fin E.rank → ℝ) = d)
        (v : (finiteRankThomPair E).singularCohomology M₂ (ZMod 2) M₂ d)
        (w : (finiteRankThomPair E).singularCohomology M₂ (ZMod 2) M₂
          (Module.finrank ℝ (Fin E.rank → ℝ))),
        (hd.symm ▸ v) = w → v = castCoh hd w := by rintro d rfl v w rfl; rfl
    exact hcast _ v _ (huniq _ hv)

private theorem isThomClass_of_forall_span_finiteRank {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B)
    {u : (finiteRankThomPair E).singularCohomology M₂ (ZMod 2) M₂ E.rank}
    (hu : ∀ b, Submodule.span (ZMod 2) {(TopPair.singularCohomologyMap
      (TauCeti.fiberThomPairMap (Fin E.rank → ℝ) E.core.Fiber b) E.rank u)} = ⊤) :
    TauCeti.IsThomClass (Fin E.rank → ℝ) E.core.Fiber
      ((Module.finrank_fin_fun ℝ (n := E.rank)).symm ▸ u) :=
  (by rintro r rfl v hv; exact TauCeti.isThomClass_iff.2 ⟨inferInstance, hv⟩ :
    ∀ {r : ℕ} (hr : Module.finrank ℝ (Fin E.rank → ℝ) = r)
      (v : (finiteRankThomPair E).singularCohomology M₂ (ZMod 2) M₂ r),
      (∀ b, Submodule.span (ZMod 2) {(TopPair.singularCohomologyMap
        (TauCeti.fiberThomPairMap (Fin E.rank → ℝ) E.core.Fiber b) r v)} = ⊤) →
      TauCeti.IsThomClass (Fin E.rank → ℝ) E.core.Fiber (hr.symm ▸ v))
    (Module.finrank_fin_fun ℝ) u hu

/-- `finiteRankThomClass E` is a `TauCeti.IsThomClass` with `ℤ/2ℤ` coefficients. -/
theorem isThomClass_finiteRankThomClass {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) :
    TauCeti.IsThomClass (Fin E.rank → ℝ) E.core.Fiber
      ((Module.finrank_fin_fun ℝ (n := E.rank)).symm ▸ finiteRankThomClass E) :=
  (finiteRankThomClass_spec E).1

/-- `finiteRankThomClass E` is a Thom isomorphism class (`TauCeti.IsThomIsoClass`) for every
`(ZMod 2)`-module `M` over an arbitrary topological base `B`. -/
theorem isThomIsoClass_finiteRankThomClass {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) (M : ModuleCat.{0} (ZMod 2)) :
    TauCeti.IsThomIsoClass (Fin E.rank → ℝ) E.core.Fiber M (finiteRankThomClass E) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hiso := isThomIsoClass_of_isThomClass (B := B) (F := Fin E.rank → ℝ) (E := E.core.Fiber)
    (K := ZMod 2) M (isThomClass_finiteRankThomClass E)
  exact (by rintro r rfl u hu; exact hu : ∀ {r : ℕ} (hr : Module.finrank ℝ (Fin E.rank → ℝ) = r)
    (u : (finiteRankThomPair E).singularCohomology M₂ (ZMod 2) M₂ r),
    TauCeti.IsThomIsoClass (Fin E.rank → ℝ) E.core.Fiber M (hr.symm ▸ u) →
    TauCeti.IsThomIsoClass (Fin E.rank → ℝ) E.core.Fiber M u)
    (Module.finrank_fin_fun ℝ) (finiteRankThomClass E) hiso

/-- Uniqueness of the mod-`2` Thom class: any class satisfying `TauCeti.IsThomClass` with `ℤ/2ℤ`
coefficients equals `finiteRankThomClass E`. -/
theorem eq_finiteRankThomClass_of_isThomClass {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B)
    {u : (finiteRankThomPair E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ZMod 2)) E.rank}
    (hu : TauCeti.IsThomClass (Fin E.rank → ℝ) E.core.Fiber
      ((Module.finrank_fin_fun ℝ (n := E.rank)).symm ▸ u)) : u = finiteRankThomClass E :=
  (finiteRankThomClass_spec E).2 u hu

/-- The mod-`2` Thom isomorphism `Hᵖ(B; ℤ/2ℤ) ≃ₗ[ℤ/2ℤ] H^{p + rank E}(E, E ∖ 0; ℤ/2ℤ)` for a
finite-rank real coordinate vector bundle `E` over an arbitrary topological base `B`. -/
def finiteRankThomEquiv {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) (p : ℕ) : (TopCat.of B).modTwoCohomology p ≃ₗ[ZMod 2]
      (finiteRankThomPair E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
        (ModuleCat.of (ZMod 2) (ZMod 2)) (p + E.rank) :=
  (isThomIsoClass_finiteRankThomClass E (ModuleCat.of (ZMod 2) (ZMod 2))).thomLinearEquiv rfl

/-- Evaluating `finiteRankThomEquiv E p` applies `TauCeti.thomMap` with `finiteRankThomClass E`. -/
@[simp]
theorem finiteRankThomEquiv_apply {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) (p : ℕ) (a : (TopCat.of B).modTwoCohomology p) :
    finiteRankThomEquiv E p a =
      TauCeti.thomMap (Fin E.rank → ℝ) E.core.Fiber (ModuleCat.of (ZMod 2) (ZMod 2))
        E.rank p (p + E.rank) rfl (finiteRankThomClass E) a :=
  TauCeti.IsThomIsoClass.thomLinearEquiv_apply _ rfl a

/-- The mod-`2` Thom isomorphism sends `1 ∈ H⁰(B; ℤ/2ℤ)` to the mod-`2` Thom class
`finiteRankThomClass E`. -/
theorem finiteRankThomEquiv_zero_one {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) :
    finiteRankThomEquiv E 0 ((TopCat.of B).singularCohomologyOne (ZMod 2)) =
      (Nat.zero_add E.rank).symm ▸ finiteRankThomClass E := by
  rw [finiteRankThomEquiv_apply]
  exact (by rintro d rfl h0; rw [TopCat.singularCohomologyOne_def]
            exact TauCeti.thomMap_one (Fin E.rank → ℝ) E.core.Fiber h0 (finiteRankThomClass E) :
    ∀ (d : ℕ) (hd : E.rank = d) (h0 : 0 + E.rank = d), TauCeti.thomMap (Fin E.rank → ℝ)
      E.core.Fiber M₂ E.rank 0 d h0 (finiteRankThomClass E)
      ((TopCat.of B).singularCohomologyOne (ZMod 2)) = hd ▸ finiteRankThomClass E)
    (0 + E.rank) (Nat.zero_add E.rank).symm rfl

/-! #### Pullback Naturality -/

/-- The map of Thom pairs `(f*E, (f*E) ∖ 0) ⟶ (E, E ∖ 0)` induced by `pullbackLift`. -/
def finiteRankPullbackThomPairMap {B' B : Type} [TopologicalSpace B'] [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) (f : C(B', B)) :
    finiteRankThomPair (E.pullback f) ⟶ finiteRankThomPair E :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨E.pullbackLift f, E.continuous_pullbackLift f⟩) fun v hv ↦
    TauCeti.mem_zeroSectionCompl.2 <| by
      change (E.pullbackLift f v).2 ≠ 0; rw [E.pullbackLift_snd]
      exact TauCeti.mem_zeroSectionCompl.1 hv

/-- Evaluating `finiteRankPullbackThomPairMap` on the ambient total space is `E.pullbackLift f`. -/
@[simp]
theorem finiteRankPullbackThomPairMap_fst_apply {B' B : Type} [TopologicalSpace B']
    [TopologicalSpace B] (E : TauCeti.FiniteRankBundleCore ℝ B) (f : C(B', B))
    (v : (finiteRankThomPair (E.pullback f)).fst) :
    TopPair.Hom.fst (finiteRankPullbackThomPairMap E f) v = E.pullbackLift f v :=
  TopPair.ofSubsetMap_fst_apply _ _ v

/-- Pullback naturality of the unique mod-`2` Thom class: `(f*E)-lift^* (w_E) = w_{f*E}`. -/
theorem finiteRankThomClass_pullback {B' B : Type} [TopologicalSpace B'] [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) (f : C(B', B)) :
    TopPair.singularCohomologyMap (finiteRankPullbackThomPairMap E f) E.rank
        (finiteRankThomClass E) =
      finiteRankThomClass (E.pullback f) := by
  refine eq_finiteRankThomClass_of_isThomClass (E.pullback f) ?_
  refine (by rintro r rfl v hv; exact hv : ∀ {r : ℕ} (hr : Module.finrank ℝ (Fin E.rank → ℝ) = r)
      (v : (finiteRankThomPair E).singularCohomology M₂ (ZMod 2) M₂ r),
      TauCeti.IsThomClass (Fin E.rank → ℝ) (E.pullback f).core.Fiber
        (TopPair.singularCohomologyMap (finiteRankPullbackThomPairMap E f)
          (Module.finrank ℝ (Fin E.rank → ℝ)) (hr.symm ▸ v)) →
      TauCeti.IsThomClass (Fin E.rank → ℝ) (E.pullback f).core.Fiber
        (hr.symm ▸ TopPair.singularCohomologyMap (finiteRankPullbackThomPairMap E f) r v))
    (Module.finrank_fin_fun ℝ) (finiteRankThomClass E) ?_
  refine (isThomClass_finiteRankThomClass E).singularCohomologyMap
    (finiteRankPullbackThomPairMap E f) f (fun _ ↦ Iso.refl _) fun b' ↦
    TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ ?_)
  let v' : (E.pullback f).core.Fiber b' := v
  erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, Iso.refl_hom, TopPair.Hom.fst_id,
    Category.id_comp, TopCat.comp_app, TopCat.comp_app, TauCeti.fiberThomPairMap_fst_apply,
    TauCeti.fiberThomPairMap_fst_apply]
  exact (finiteRankPullbackThomPairMap_fst_apply E f _).trans (E.pullbackLift_mk f b' v')

/-- Naturality of `finiteRankThomEquiv` under pullback along `f : C(B', B)`. -/
theorem finiteRankThomEquiv_pullback {B' B : Type} [TopologicalSpace B'] [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) (f : C(B', B)) (p : ℕ)
    (a : (TopCat.of B).modTwoCohomology p) :
    finiteRankThomEquiv (E.pullback f) p (TopCat.singularCohomologyMap (TopCat.ofHom f) p a) =
      TopPair.singularCohomologyMap (finiteRankPullbackThomPairMap E f) (p + E.rank)
        (finiteRankThomEquiv E p a) := by
  rw [finiteRankThomEquiv_apply, finiteRankThomEquiv_apply, ← finiteRankThomClass_pullback E f]
  refine TauCeti.thomMap_naturality (Fin E.rank → ℝ) E.core.Fiber
    (finiteRankPullbackThomPairMap E f) (TopCat.ofHom f) (TopCat.ext fun v ↦ ?_) rfl
    (finiteRankThomClass E) a
  let v' : (E.pullback f).core.TotalSpace := v
  change (TauCeti.thomPairProj (Fin E.rank → ℝ) E.core.Fiber)
      (TopPair.Hom.fst (finiteRankPullbackThomPairMap E f) v') = (TopCat.ofHom f)
    ((TauCeti.thomPairProj (Fin (E.pullback f).rank → ℝ) (E.pullback f).core.Fiber) v')
  rw [finiteRankPullbackThomPairMap_fst_apply, TauCeti.thomPairProj_apply,
    TauCeti.thomPairProj_apply]; exact E.pullbackLift_proj f v'

/-! #### Isomorphism Invariance -/

/-- Isomorphic finite-rank bundles over a nonempty base have equal ranks. -/
theorem finiteRankRank_eq_of_iso {B : Type} [TopologicalSpace B]
    {E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B} (hn : Nonempty B) (e : E₁ ≅ E₂) :
    E₁.rank = E₂.rank := by
  obtain ⟨b₀⟩ := hn
  have h :=
    ((TauCeti.FiniteRankBundleCore.fiberFunctor (𝕜 := ℝ) b₀).mapIso e).toLinearEquiv.finrank_eq
  change Module.finrank ℝ (Fin E₁.rank → ℝ) = Module.finrank ℝ (Fin E₂.rank → ℝ) at h
  simpa only [Module.finrank_fin_fun] using h

private theorem totalSpaceMap_comp_cancel {B : Type} [TopologicalSpace B]
    {A D : TauCeti.FiniteRankBundleCore ℝ B} (f : A ⟶ D) (g : D ⟶ A) (hgf : f ≫ g = 𝟙 A)
    (v : A.core.TotalSpace) : g.totalSpaceMap (f.totalSpaceMap v) = v := by
  rw [← Function.comp_apply (f := g.totalSpaceMap),
    ← VectorBundleCore.CoordinateHom.totalSpaceMap_comp]
  change (f ≫ g).totalSpaceMap v = v
  rw [hgf]; exact congrFun (VectorBundleCore.CoordinateHom.totalSpaceMap_id A.core) v

private theorem totalSpaceMap_snd_eq_zero {B : Type} [TopologicalSpace B]
    {A D : TauCeti.FiniteRankBundleCore ℝ B} (f : A ⟶ D) (g : D ⟶ A) (hgf : f ≫ g = 𝟙 A)
    (v : A.core.TotalSpace) (h0 : (f.totalSpaceMap v).2 = 0) : v.2 = 0 := by
  have h1 : f.totalSpaceMap v = ⟨(f.totalSpaceMap v).proj, (0 : D.core.Fiber _)⟩ :=
    TotalSpace.ext rfl (heq_of_eq h0)
  have h2 := congrArg g.totalSpaceMap h1; rw [totalSpaceMap_comp_cancel f g hgf v] at h2
  have h3 : g.totalSpaceMap ⟨(f.totalSpaceMap v).proj, (0 : D.core.Fiber _)⟩ =
      ⟨(f.totalSpaceMap v).proj, g.fiberMap _ 0⟩ :=
    VectorBundleCore.CoordinateHom.totalSpaceMap_mk g (f.totalSpaceMap v).proj 0
  rw [h3, map_zero] at h2; exact eq_of_heq (TotalSpace.ext_iff.1 h2).2

/-- An isomorphism `e : E₁ ≅ E₂` over a nonempty base induces an isomorphism of Thom pairs
`finiteRankThomPair E₁ ≅ finiteRankThomPair E₂`. -/
def finiteRankIsoThomPairIso {B : Type} [TopologicalSpace B]
    {E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B} (_ : Nonempty B) (e : E₁ ≅ E₂) :
    finiteRankThomPair E₁ ≅ finiteRankThomPair E₂ where
  hom := TopPair.ofSubsetMap (TopCat.ofHom ⟨e.hom.totalSpaceMap, e.hom.continuous_totalSpaceMap⟩)
    fun v hv ↦ TauCeti.mem_zeroSectionCompl.2 fun h0 ↦ TauCeti.mem_zeroSectionCompl.1 hv
      (totalSpaceMap_snd_eq_zero e.hom e.inv e.hom_inv_id v h0)
  inv := TopPair.ofSubsetMap (TopCat.ofHom ⟨e.inv.totalSpaceMap, e.inv.continuous_totalSpaceMap⟩)
    fun v hv ↦ TauCeti.mem_zeroSectionCompl.2 fun h0 ↦ TauCeti.mem_zeroSectionCompl.1 hv
      (totalSpaceMap_snd_eq_zero e.inv e.hom e.inv_hom_id v h0)
  hom_inv_id := (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (Set.mapsTo_id _)
    (TopCat.ext fun v ↦ totalSpaceMap_comp_cancel e.hom e.inv e.hom_inv_id v)).trans
    (TopPair.ofSubsetMap_id _)
  inv_hom_id := (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (Set.mapsTo_id _)
    (TopCat.ext fun v ↦ totalSpaceMap_comp_cancel e.inv e.hom e.inv_hom_id v)).trans
    (TopPair.ofSubsetMap_id _)

/-- Evaluating `(finiteRankIsoThomPairIso hn e).hom` on the ambient total space. -/
@[simp]
theorem finiteRankIsoThomPairIso_hom_fst_apply {B : Type} [TopologicalSpace B]
    {E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B} (hn : Nonempty B) (e : E₁ ≅ E₂)
    (v : (finiteRankThomPair E₁).fst) :
    TopPair.Hom.fst (finiteRankIsoThomPairIso hn e).hom v = e.hom.totalSpaceMap v :=
  TopPair.ofSubsetMap_fst_apply _ _ v

/-- Evaluating `(finiteRankIsoThomPairIso hn e).inv` on the ambient total space. -/
@[simp]
theorem finiteRankIsoThomPairIso_inv_fst_apply {B : Type} [TopologicalSpace B]
    {E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B} (hn : Nonempty B) (e : E₁ ≅ E₂)
    (v : (finiteRankThomPair E₂).fst) :
    TopPair.Hom.fst (finiteRankIsoThomPairIso hn e).inv v = e.inv.totalSpaceMap v :=
  TopPair.ofSubsetMap_fst_apply _ _ v

private def fiberIsoOfCoreIso {B : Type} [TopologicalSpace B]
    {E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B} (e : E₁ ≅ E₂) (b : B) :
    E₁.core.Fiber b ≃L[ℝ] E₂.core.Fiber b :=
  { toFun := e.hom.fiberMap b, map_add' := map_add _, map_smul' := map_smul _,
    invFun := e.inv.fiberMap b,
    left_inv := fun v ↦ by
      let v' : Fin E₁.rank → ℝ := v
      have h : (e.inv.fiberMap b).comp (e.hom.fiberMap b) =
          ContinuousLinearMap.id ℝ (Fin E₁.rank → ℝ) := by
        rw [← TauCeti.FiniteRankBundleCore.fiberMap_comp, e.hom_inv_id,
          TauCeti.FiniteRankBundleCore.fiberMap_id]
      exact (ContinuousLinearMap.comp_apply (e.inv.fiberMap b) (e.hom.fiberMap b) v').symm.trans
        ((DFunLike.congr_fun h v').trans (ContinuousLinearMap.id_apply v'))
    right_inv := fun v ↦ by
      let v' : Fin E₂.rank → ℝ := v
      have h : (e.hom.fiberMap b).comp (e.inv.fiberMap b) =
          ContinuousLinearMap.id ℝ (Fin E₂.rank → ℝ) := by
        rw [← TauCeti.FiniteRankBundleCore.fiberMap_comp, e.inv_hom_id,
          TauCeti.FiniteRankBundleCore.fiberMap_id]
      exact (ContinuousLinearMap.comp_apply (e.hom.fiberMap b) (e.inv.fiberMap b) v').symm.trans
        ((DFunLike.congr_fun h v').trans (ContinuousLinearMap.id_apply v'))
    continuous_toFun := (e.hom.fiberMap b).continuous
    continuous_invFun := (e.inv.fiberMap b).continuous }

private theorem finiteRankThomClass_fiber_span {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) (b : B) :
    Submodule.span (ZMod 2) {(TopPair.singularCohomologyMap
      (TauCeti.fiberThomPairMap (Fin E.rank → ℝ) E.core.Fiber b) E.rank
      (finiteRankThomClass E))} = ⊤ :=
  (by rintro r rfl u hu; exact (TauCeti.isThomClass_iff.1 hu).2 b :
    ∀ {r : ℕ} (hr : Module.finrank ℝ (Fin E.rank → ℝ) = r)
      (u : (finiteRankThomPair E).singularCohomology M₂ (ZMod 2) M₂ r),
      TauCeti.IsThomClass (Fin E.rank → ℝ) E.core.Fiber (hr.symm ▸ u) →
      Submodule.span (ZMod 2) {(TopPair.singularCohomologyMap
        (TauCeti.fiberThomPairMap (Fin E.rank → ℝ) E.core.Fiber b) r u)} = ⊤)
    (Module.finrank_fin_fun ℝ) (finiteRankThomClass E) (isThomClass_finiteRankThomClass E)

private theorem span_fiberThomPairMap_cast {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) (b : B) {r : ℕ} (hr : r = E.rank)
    (u : (finiteRankThomPair E).singularCohomology M₂ (ZMod 2) M₂ E.rank)
    (hu : Submodule.span (ZMod 2) {(TopPair.singularCohomologyMap
      (TauCeti.fiberThomPairMap (Fin E.rank → ℝ) E.core.Fiber b) E.rank u)} = ⊤) :
    Submodule.span (ZMod 2) {(TopPair.singularCohomologyMap
      (TauCeti.fiberThomPairMap (Fin E.rank → ℝ) E.core.Fiber b) r (hr.symm ▸ u))} = ⊤ := by
  subst hr; exact hu

/-- Invariance of the unique mod-`2` Thom class under bundle isomorphism `e : E₁ ≅ E₂`. -/
theorem finiteRankThomClass_iso {B : Type} [TopologicalSpace B]
    {E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B} (hn : Nonempty B) (e : E₁ ≅ E₂) :
    TopPair.singularCohomologyMap (finiteRankIsoThomPairIso hn e).hom E₁.rank
        ((finiteRankRank_eq_of_iso hn e).symm ▸ finiteRankThomClass E₂) =
      finiteRankThomClass E₁ := by
  refine eq_finiteRankThomClass_of_isThomClass E₁ <|
    isThomClass_of_forall_span_finiteRank E₁ fun b ↦ ?_
  let ψ := (fiberIsoOfCoreIso e b).complZeroPairIso
  have hfib : TauCeti.fiberThomPairMap (Fin E₁.rank → ℝ) E₁.core.Fiber b ≫
      (finiteRankIsoThomPairIso hn e).hom =
      ψ.hom ≫ TauCeti.fiberThomPairMap (Fin E₂.rank → ℝ) E₂.core.Fiber b := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ ?_); let v' : E₁.core.Fiber b := v
    erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app, TopCat.comp_app,
      TauCeti.fiberThomPairMap_fst_apply, finiteRankIsoThomPairIso_hom_fst_apply,
      TauCeti.fiberThomPairMap_fst_apply, ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply]
    exact VectorBundleCore.CoordinateHom.totalSpaceMap_mk e.hom b v'
  have hgen₂ := span_fiberThomPairMap_cast E₂ b (finiteRankRank_eq_of_iso hn e)
    (finiteRankThomClass E₂) (finiteRankThomClass_fiber_span E₂ b)
  change Submodule.span (ZMod 2) {(TopPair.singularCohomologyMap (R := M₂) (k := ZMod 2) (M := M₂)
      (TauCeti.fiberThomPairMap (Fin E₁.rank → ℝ) E₁.core.Fiber b) E₁.rank
      (TopPair.singularCohomologyMap (R := M₂) (k := ZMod 2) (M := M₂)
        (finiteRankIsoThomPairIso hn e).hom E₁.rank
        ((finiteRankRank_eq_of_iso hn e).symm ▸ finiteRankThomClass E₂)))} = ⊤
  rw [← TopPair.singularCohomologyMap_comp_apply, hfib, TopPair.singularCohomologyMap_comp_apply]
  let mapψ := TopPair.singularCohomologyMap (R := M₂) (k := ZMod 2) (M := M₂) ψ.hom E₁.rank
  have : IsIso mapψ := isIso_singularCohomologyMap_of_iso _ _ ψ E₁.rank
  have hb := congrArg (Submodule.map mapψ.hom) hgen₂
  rwa [Submodule.map_span, Set.image_singleton, Submodule.map_top,
    LinearMap.range_eq_top.2 (ConcreteCategory.bijective_of_isIso mapψ).2] at hb

/-- Invariance of `finiteRankThomEquiv` under bundle isomorphism `e : E₁ ≅ E₂`. -/
theorem finiteRankThomEquiv_iso {B : Type} [TopologicalSpace B]
    {E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B} (hn : Nonempty B) (e : E₁ ≅ E₂) (p : ℕ)
    (a : (TopCat.of B).modTwoCohomology p) :
    finiteRankThomEquiv E₁ p a =
      TopPair.singularCohomologyMap (finiteRankIsoThomPairIso hn e).hom (p + E₁.rank)
        ((congrArg (p + ·) (finiteRankRank_eq_of_iso hn e)).symm ▸ finiteRankThomEquiv E₂ p a) := by
  rw [finiteRankThomEquiv_apply, ← finiteRankThomClass_iso hn e]
  have hproj : TopPair.Hom.fst (finiteRankIsoThomPairIso hn e).hom ≫
      TauCeti.thomPairProj (Fin E₂.rank → ℝ) E₂.core.Fiber =
      TauCeti.thomPairProj (Fin E₁.rank → ℝ) E₁.core.Fiber ≫ 𝟙 (TopCat.of B) := by
    refine TopCat.ext fun v ↦ ?_; let v' : E₁.core.TotalSpace := v
    change (TauCeti.thomPairProj (Fin E₂.rank → ℝ) E₂.core.Fiber)
        (TopPair.Hom.fst (finiteRankIsoThomPairIso hn e).hom v') =
      (𝟙 (TopCat.of B)) ((TauCeti.thomPairProj (Fin E₁.rank → ℝ) E₁.core.Fiber) v')
    rw [finiteRankIsoThomPairIso_hom_fst_apply, TauCeti.thomPairProj_apply,
      TauCeti.thomPairProj_apply, TopCat.id_app]
    exact VectorBundleCore.CoordinateHom.totalSpaceMap_proj _ v'
  exact (by
    rintro r₂ rfl w₂
    have hnat' := TauCeti.thomMap_naturality (F' := Fin E₁.rank → ℝ) (E' := E₁.core.Fiber)
      (F := Fin E₂.rank → ℝ) (E := E₂.core.Fiber) (finiteRankIsoThomPairIso hn e).hom
      (𝟙 (TopCat.of B)) hproj (p := p) (n := E₁.rank) (m := p + E₁.rank) rfl w₂ a
    rwa [TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply] at hnat' :
    ∀ {r₂ : ℕ} (hr : E₁.rank = r₂)
      (w₂ : (finiteRankThomPair E₂).singularCohomology M₂ (ZMod 2) M₂ r₂),
      TauCeti.thomMap (Fin E₁.rank → ℝ) E₁.core.Fiber M₂ E₁.rank p (p + E₁.rank) rfl
        (TopPair.singularCohomologyMap (finiteRankIsoThomPairIso hn e).hom E₁.rank
          (hr.symm ▸ w₂)) a =
      TopPair.singularCohomologyMap (finiteRankIsoThomPairIso hn e).hom (p + E₁.rank)
        ((congrArg (p + ·) hr).symm ▸
          TauCeti.thomMap (Fin E₂.rank → ℝ) E₂.core.Fiber M₂ r₂ p (p + r₂) rfl w₂ a))
    (finiteRankRank_eq_of_iso hn e) (finiteRankThomClass E₂)

/-! #### Whitney Sum Mod-2 Thom Class Formula -/

private abbrev sphereW (r : ℕ) : Type w :=
  ULift.{w} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1)

private theorem t1Space_sphereW (r : ℕ) : T1Space (sphereW.{w} r) := ⟨fun x ↦ by
  convert (isClosed_singleton (x := x.down)).preimage continuous_uliftDown
  ext y; simp only [Set.mem_preimage, Set.mem_singleton_iff, ULift.ext_iff]⟩

private def sphereComplULiftHomeo {r : ℕ}
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1) :
    ↥({x₀}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1)) ≃ₜ
      ↥({ULift.up x₀}ᶜ : Set (sphereW.{w} r)) where
  toFun y := ⟨ULift.up y.1, fun h ↦ y.2 (congrArg ULift.down h)⟩
  invFun y := ⟨y.1.down, fun h ↦ y.2 (ULift.ext h)⟩
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _

private theorem contractibleSpace_sphereW_compl {r : ℕ} (x₀ : sphereW.{w} (r + 1)) :
    ContractibleSpace ↥({x₀}ᶜ : Set (sphereW.{w} (r + 1))) :=
  have := TauCeti.contractibleSpace_sphere_compl_singleton x₀.down;
  (sphereComplULiftHomeo x₀.down).symm.contractibleSpace

private theorem injective_singularCohomologyπ_sphereW_compl {K : Type w} [CommRing K] {r : ℕ}
    (x₀ : sphereW.{w} r) :
    Function.Injective
      ((TopPair.ofSubset ({x₀}ᶜ : Set (TopCat.of (sphereW.{w} r)))).singularCohomologyπ
        (RK K) K (RK K) r) := by
  rcases r with _ | _ | k
  · exact (ModuleCat.mono_iff_injective _).1 inferInstance
  · rw [injective_iff_map_eq_zero]; intro w hw
    let P := TopPair.ofSubset ({x₀}ᶜ : Set (TopCat.of (sphereW.{w} 1)))
    have : ContractibleSpace ↥({x₀}ᶜ : Set (sphereW.{w} 1)) := contractibleSpace_sphereW_compl x₀
    have : PathConnectedSpace P.snd :=
      inferInstanceAs (PathConnectedSpace ↥({x₀}ᶜ : Set (sphereW.{w} 1)))
    obtain ⟨p₀⟩ := (inferInstanceAs (Nonempty ↥({x₀}ᶜ : Set (sphereW.{w} 1))) : Nonempty P.snd)
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (P.singularCohomology_exact_relative (RK K) K (RK K) 0 1 rfl) w hw
    change (P.singularCohomologyδ (RK K) K (RK K) 0 1 rfl) y = w at hy
    have hy' : TopCat.singularCohomologyMap P.map 0 (TauCeti.singularCohomologyZeroEval p₀ y •
        P.fst.singularCohomologyZeroOne (k := K)) = y := by
      rw [map_smul, TauCeti.singularCohomologyMap_singularCohomologyZeroOne]
      exact (TauCeti.eq_singularCohomologyZeroEval_smul_singularCohomologyZeroOne p₀ y).symm
    rw [← hy, ← hy', ← ConcreteCategory.comp_apply,
      TopPair.singularCohomologyMap_comp_singularCohomologyδ P _ _ _ 0 1 rfl]; simp
  · rw [injective_iff_map_eq_zero]; intro w hw
    let P := TopPair.ofSubset ({x₀}ᶜ : Set (TopCat.of (sphereW.{w} (k + 2))))
    have : ContractibleSpace P.snd := contractibleSpace_sphereW_compl x₀
    have hzero : IsZero (P.snd.singularCohomology (RK K) K (RK K) (k + 1)) :=
      TauCeti.isZero_singularCohomology_of_contractibleSpace _ K _ _ (by omega)
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1
      (P.singularCohomology_exact_relative (RK K) K (RK K) (k + 1) (k + 2) rfl) w hw
    rw [← hy, (ModuleCat.subsingleton_of_isZero hzero).elim y 0, map_zero]

private def sphereNorthPoint (r : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 :=
  ⟨EuclideanSpace.single 0 1,
    mem_sphere_zero_iff_norm.2 ((EuclideanSpace.orthonormal_single (𝕜 := ℝ)).1 0)⟩

private def sphereChartStd (r : ℕ) :
    EuclideanSpace ℝ (Fin r) ≃ₜ ↥({ULift.up (sphereNorthPoint r)}ᶜ : Set (sphereW.{w} r)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (r + 1))) = r + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set v₀ := sphereNorthPoint r; set ch := stereographic' r v₀
  have hm : ∀ x : EuclideanSpace ℝ (Fin r), ch.symm x ∈ ({v₀}ᶜ : Set _) := fun x ↦ by
    rw [← stereographic'_source (n := r) v₀]
    exact ch.map_target (by rw [stereographic'_target]; exact Set.mem_univ _)
  have hc₁ : Continuous fun x : EuclideanSpace ℝ (Fin r) ↦ ch.symm x :=
    ch.continuousOn_invFun.comp_continuous continuous_id
      fun _ ↦ by rw [stereographic'_target]; exact Set.mem_univ _
  have hc₂ : Continuous fun y : ↥({v₀}ᶜ : Set _) ↦ ch y.1 :=
    ch.continuousOn_toFun.comp_continuous continuous_subtype_val
      fun y ↦ by rw [stereographic'_source]; exact y.2
  exact ((show EuclideanSpace ℝ (Fin r) ≃ₜ
      ↥({v₀}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1)) from
    { toFun := fun x ↦ ⟨ch.symm x, hm x⟩, invFun := fun y ↦ ch y.1
      left_inv := fun x ↦ ch.right_inv (by rw [stereographic'_target]; exact Set.mem_univ _)
      right_inv := fun y ↦ Subtype.ext (ch.left_inv (by rw [stereographic'_source]; exact y.2))
      continuous_toFun := hc₁.subtype_mk hm, continuous_invFun := hc₂ }).trans
    (sphereComplULiftHomeo v₀))

private def sphereChart (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    V ≃ₜ ↥({ULift.up (sphereNorthPoint (Module.finrank ℝ V))}ᶜ :
      Set (sphereW.{w} (Module.finrank ℝ V))) :=
  (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm).toHomeomorph.trans
    (sphereChartStd _)

private abbrev chartMap {V S : Type w} [TopologicalSpace V] [TopologicalSpace S] {U : Set S}
    (hV : V ≃ₜ ↥U) : TopCat.of V ⟶ TopCat.of S :=
  TopCat.ofHom ⟨fun x ↦ (hV x).1, continuous_subtype_val.comp hV.continuous⟩

private theorem chartMap_mapsTo {V S : Type w} [TopologicalSpace V] [TopologicalSpace S]
    [Zero V] {U : Set S} (hV : V ≃ₜ ↥U) :
    Set.MapsTo (chartMap hV) ({0}ᶜ : Set (TopCat.of V)) ({(hV 0).1}ᶜ : Set (TopCat.of S)) :=
  fun _ hx hfx ↦ hx (hV.injective (Subtype.ext hfx))

private theorem isIso_singularCohomologyMap_chartMap {K : Type w} [CommRing K]
    {V S : Type w} [TopologicalSpace V] [TopologicalSpace S] [Zero V] [T1Space S] {U : Set S}
    (hV : V ≃ₜ ↥U) (hU : IsOpen U) (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := RK K) (k := K) (M := RK K)
      (TopPair.ofSubsetMap (chartMap hV) (chartMap_mapsTo hV)) n) := by
  have hiff : ∀ x : V,
      x ∈ ({0}ᶜ : Set (TopCat.of V)) ↔ hV x ∈ Subtype.val ⁻¹' ({(hV 0).1}ᶜ : Set (TopCat.of S)) :=
    fun x ↦ ⟨fun hx hfx ↦ hx (hV.injective (Subtype.ext hfx)),
      fun hfx hx ↦ hfx (by rw [Set.mem_singleton_iff.1 hx]; rfl)⟩
  let e := TopPair.ofSubsetIso (X := TopCat.of V) (Y := TopCat.of ↥U) hV hiff
  have hfac : TopPair.ofSubsetMap (chartMap hV) (chartMap_mapsTo hV) =
      e.hom ≫ TopPair.excisionMap (X := TopCat.of S) U {(hV 0).1}ᶜ := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun x ↦ ?_); let x' : V := x
    erw [TopPair.Hom.fst_comp, TopPair.ofSubsetIso_hom, TopCat.comp_app,
      TopPair.ofSubsetMap_fst_apply, TopPair.ofSubsetMap_fst_apply, TopPair.excisionMap_fst_apply]
    rfl
  have h1 : IsIso (TopPair.singularCohomologyMap (R := RK K) (k := K) (M := RK K)
      (TopPair.excisionMap (X := TopCat.of S) U {(hV 0).1}ᶜ) n) :=
    TopPair.isIso_singularCohomologyMap_excisionMap_of_isClosed_subset
      (RK K) K (RK K) hU isClosed_singleton (Set.singleton_subset_iff.2 (hV 0).2) n
  have h2 := isIso_singularCohomologyMap_of_iso (RK K) (RK K) e n
  rw [hfac, TopPair.singularCohomologyMap_comp]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

private theorem finrank_eq_of_complSingleton_ne_zero {K : Type w} [CommRing K]
    {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {r : ℕ}
    {u : (TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)).singularCohomology
      (RK K) K (RK K) r} (hu : u ≠ 0) : r = Module.finrank ℝ V := by
  by_contra hne
  exact hu ((ModuleCat.subsingleton_of_isZero
    (TauCeti.isZero_singularCohomology_complSingleton_of_ne (RK K) (RK K)
      (OpenPartialHomeomorph.refl V) (Set.mem_univ (0 : V)) rfl hne)).elim u 0)

private abbrev sphereChartPair (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : TopPair.{w} :=
  TopPair.ofSubset ({(sphereChart V 0).1}ᶜ : Set (TopCat.of (sphereW.{w} (Module.finrank ℝ V))))

private theorem singularCohomologyπ_sphereChart_ne_zero {K : Type w} [Field K]
    {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {u : (TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)).singularCohomology
      (RK K) K (RK K) (Module.finrank ℝ V)} (hu : u ≠ 0) :
    ∃ (w : (sphereChartPair V).singularCohomology (RK K) K (RK K) (Module.finrank ℝ V))
      (x : ((singularHomologyFunctor (ModuleCat.{w} K) (Module.finrank ℝ V)).obj (RK K)).obj
        (TopCat.of (sphereW.{w} (Module.finrank ℝ V)))),
      TopPair.singularCohomologyMap (TopPair.ofSubsetMap (chartMap (sphereChart V))
        (chartMap_mapsTo (sphereChart V))) (Module.finrank ℝ V) w = u ∧
      ((TopCat.of (sphereW.{w} (Module.finrank ℝ V))).singularKronecker K (Module.finrank ℝ V)
        ((sphereChartPair V).singularCohomologyπ (RK K) K (RK K) (Module.finrank ℝ V) w)) x ≠
        0 := by
  have : T1Space (sphereW.{w} (Module.finrank ℝ V)) := t1Space_sphereW _
  let f := TopPair.ofSubsetMap (chartMap (sphereChart V)) (chartMap_mapsTo (sphereChart V))
  have : IsIso (TopPair.singularCohomologyMap (R := RK K) (k := K) (M := RK K)
      f (Module.finrank ℝ V)) :=
    isIso_singularCohomologyMap_chartMap (sphereChart V) isOpen_compl_singleton _
  obtain ⟨w, hw⟩ := (ConcreteCategory.bijective_of_isIso (TopPair.singularCohomologyMap
    (R := RK K) (k := K) (M := RK K) f (Module.finrank ℝ V))).2 u
  let S := (sphereChartPair V).fst
  let πw := (sphereChartPair V).singularCohomologyπ (RK K) K (RK K) (Module.finrank ℝ V) w
  have hπ_ne : πw ≠ 0 := fun h0 ↦ hu (by
    rw [← hw, (injective_singularCohomologyπ_sphereW_compl (sphereChart V 0).1)
      (h0.trans (map_zero _).symm), map_zero])
  have hkr_ne : (S.singularKronecker K (Module.finrank ℝ V) πw).hom ≠ 0 := by
    rw [← TopCat.singularCohomologyDualEquiv_apply]; exact (LinearEquiv.map_ne_zero_iff _).2 hπ_ne
  obtain ⟨x, hx⟩ : ∃ x : ((singularHomologyFunctor (ModuleCat.{w} K)
      (Module.finrank ℝ V)).obj (RK K)).obj S,
      (S.singularKronecker K (Module.finrank ℝ V) πw) x ≠ 0 := by
    by_contra hforall; exact hkr_ne (LinearMap.ext fun x ↦ by_contra fun hx ↦ hforall ⟨x, hx⟩)
  exact ⟨w, x, hw, hx⟩

/-- **Nonvanishing of local cross products over any field.** For finite-dimensional real normed
spaces `V₁, V₂ : Type w` and nonzero classes `u₁ ∈ H^{r₁}(V₁, V₁ ∖ {0}; K)` and
`u₂ ∈ H^{r₂}(V₂, V₂ ∖ {0}; K)` over a field `K : Type w`, their relative cross product is
nonzero. -/
theorem complZeroPairCross_ne_zero_of_field {K : Type w} [Field K]
    {V₁ V₂ : Type w} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] {r₁ r₂ : ℕ}
    {u₁ : (TopPair.ofSubset (X := TopCat.of V₁) ({0}ᶜ : Set V₁)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) r₁}
    {u₂ : (TopPair.ofSubset (X := TopCat.of V₂) ({0}ᶜ : Set V₂)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) r₂}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) :
    TauCeti.complZeroPairCross K V₁ V₂ (λ_ (𝟙_ (ModuleCat.{w} K))).inv
      (λ_ (𝟙_ (ModuleCat.{w} K))).hom r₁ r₂ (r₁ + r₂) rfl u₁ u₂ ≠ 0 := by
  obtain rfl : r₁ = Module.finrank ℝ V₁ := finrank_eq_of_complSingleton_ne_zero hu₁
  obtain rfl : r₂ = Module.finrank ℝ V₂ := finrank_eq_of_complSingleton_ne_zero hu₂
  obtain ⟨w₁, x₁, hw₁, hx₁⟩ := singularCohomologyπ_sphereChart_ne_zero hu₁
  obtain ⟨w₂, x₂, hw₂, hx₂⟩ := singularCohomologyπ_sphereChart_ne_zero hu₂
  let r₁ := Module.finrank ℝ V₁; let r₂ := Module.finrank ℝ V₂
  have := t1Space_sphereW.{w} r₁; have := t1Space_sphereW.{w} r₂
  let M₁ := TopCat.of (sphereW.{w} r₁); let M₂ := TopCat.of (sphereW.{w} r₂)
  let S₁₂ := TopCat.of (sphereW.{w} r₁ × sphereW.{w} r₂)
  let pr₁ : S₁₂ ⟶ M₁ := TopCat.ofHom ContinuousMap.fst
  let pr₂ : S₁₂ ⟶ M₂ := TopCat.ofHom ContinuousMap.snd
  let hV₁₂ : (V₁ × V₂) ≃ₜ ↥(({ULift.up (sphereNorthPoint r₁)}ᶜ : Set (sphereW.{w} r₁)) ×ˢ
      ({ULift.up (sphereNorthPoint r₂)}ᶜ : Set (sphereW.{w} r₂))) :=
    ((sphereChart V₁).prodCongr (sphereChart V₂)).trans
      { toFun := fun y ↦ ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
        invFun := fun y ↦ (⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2⟩)
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        continuous_toFun := ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)).subtype_mk _
        continuous_invFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _) }
  let f₁₂ := TopPair.ofSubsetMap (chartMap hV₁₂) (chartMap_mapsTo hV₁₂)
  have : IsIso (TopPair.singularCohomologyMap (R := RK K) (k := K) (M := RK K) f₁₂ (r₁ + r₂)) :=
    isIso_singularCohomologyMap_chartMap hV₁₂ (isOpen_compl_singleton.prod isOpen_compl_singleton) _
  let x₁₂ : S₁₂ := (hV₁₂ 0).1
  have hx₁₂_sub : ({x₁₂}ᶜ : Set S₁₂) ⊆
      pr₁ ⁻¹' {(sphereChart V₁ 0).1}ᶜ ∪ pr₂ ⁻¹' {(sphereChart V₂ 0).1}ᶜ := fun y hy ↦ by
    by_contra hc; simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_singleton_iff,
      not_or, not_not] at hc
    exact hy (Prod.ext hc.1 hc.2)
  let c := TopCat.singularRelativeCupPullback K (λ_ (𝟙_ (ModuleCat.{w} K))).inv
    (λ_ (𝟙_ (ModuleCat.{w} K))).hom pr₁ pr₂ isOpen_compl_singleton isOpen_compl_singleton
    hx₁₂_sub r₁ r₂ (r₁ + r₂) rfl w₁ w₂
  have hc_pull : TopPair.singularCohomologyMap f₁₂ (r₁ + r₂) c =
      TauCeti.complZeroPairCross K V₁ V₂ (λ_ (𝟙_ (ModuleCat.{w} K))).inv
        (λ_ (𝟙_ (ModuleCat.{w} K))).hom r₁ r₂ (r₁ + r₂) rfl u₁ u₂ := by
    have hZ : ({0}ᶜ : Set (TopCat.of (V₁ × V₂))) ⊆
        (chartMap hV₁₂ ≫ pr₁) ⁻¹' {(sphereChart V₁ 0).1}ᶜ ∪
          (chartMap hV₁₂ ≫ pr₂) ⁻¹' {(sphereChart V₂ 0).1}ᶜ := fun x hx ↦
      (TauCeti.compl_zero_prod_subset V₁ V₂ hx).imp
        (fun h ↦ chartMap_mapsTo (sphereChart V₁) h) (fun h ↦ chartMap_mapsTo (sphereChart V₂) h)
    rw [TauCeti.complZeroPairCross_def, ← hw₁, ← hw₂]
    refine (TopCat.singularCohomologyMap_singularRelativeCupPullback K _ _ _ _
      isOpen_compl_singleton isOpen_compl_singleton hx₁₂_sub (chartMap hV₁₂) (chartMap_mapsTo hV₁₂)
      hZ _ _ _ rfl w₁ w₂).trans ?_
    refine Eq.trans ?_ (TopCat.singularRelativeCupPullback_singularCohomologyMap K _ _
      (TopCat.ofHom (ContinuousMap.fst : C(V₁ × V₂, V₁)))
      (TopCat.ofHom (ContinuousMap.snd : C(V₁ × V₂, V₂)))
      (chartMap (sphereChart V₁)) (chartMap (sphereChart V₂))
      isOpen_compl_singleton isOpen_compl_singleton isOpen_compl_singleton isOpen_compl_singleton
      (chartMap_mapsTo _) (chartMap_mapsTo _) _ hZ r₁ r₂ (r₁ + r₂) rfl w₁ w₂).symm
    exact DFunLike.congr_fun (DFunLike.congr_fun (TopCat.singularRelativeCupPullback_congr K _ _
      (TopCat.ext fun _ ↦ rfl) (TopCat.ext fun _ ↦ rfl)
      isOpen_compl_singleton isOpen_compl_singleton hZ hZ r₁ r₂ (r₁ + r₂) rfl) w₁) w₂
  rw [← hc_pull]; intro hc0
  have hc_eq0 : c = 0 := (ConcreteCategory.bijective_of_isIso (TopPair.singularCohomologyMap
    (R := RK K) (k := K) (M := RK K) f₁₂ _)).1 (hc0.trans (map_zero _).symm)
  let πw₁ : M₁.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) r₁ :=
    (sphereChartPair V₁).singularCohomologyπ (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) r₁ w₁
  let πw₂ : M₂.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) r₂ :=
    (sphereChartPair V₂).singularCohomologyπ (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) r₂ w₂
  have hπc0 : S₁₂.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ (𝟙_ (ModuleCat.{w} K))).hom
      r₁ r₂ (r₁ + r₂) rfl (TopCat.singularCohomologyMap pr₁ r₁ πw₁)
        (TopCat.singularCohomologyMap pr₂ r₂ πw₂) = 0 := by
    have h0 : (TopPair.ofSubset ({x₁₂}ᶜ : Set S₁₂)).singularCohomologyπ
        (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) _ c = 0 := by rw [hc_eq0, map_zero]
    rw [TopCat.singularCohomologyπ_singularRelativeCupPullback] at h0; exact h0
  let e_hom : M₁ ⊗ M₂ ⟶ S₁₂ := TopCat.ofHom
    (ContinuousMap.prodMk (TopCat.Hom.hom (CartesianMonoidalCategory.fst M₁ M₂))
      (TopCat.Hom.hom (CartesianMonoidalCategory.snd M₁ M₂)))
  have hcup0 := congrArg (TopCat.singularCohomologyMap (R := 𝟙_ (ModuleCat.{w} K)) (k := K)
    (M := 𝟙_ (ModuleCat.{w} K)) e_hom (r₁ + r₂)) hπc0
  rw [← TopCat.singularCup_naturality, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
    ← TopCat.singularCohomologyMap_comp, map_zero,
    show e_hom ≫ pr₁ = CartesianMonoidalCategory.fst M₁ M₂ from TopCat.ext fun _ ↦ rfl,
    show e_hom ≫ pr₂ = CartesianMonoidalCategory.snd M₁ M₂ from TopCat.ext fun _ ↦ rfl] at hcup0
  obtain ⟨z, hz⟩ :=
    TopCat.exists_singularKronecker_singularCup_fst_snd_eq_mul M₁ M₂ rfl πw₁ πw₂ x₁ x₂
  rw [hcup0, map_zero] at hz; simp only [ModuleCat.hom_zero, LinearMap.zero_apply] at hz
  exact mul_ne_zero (hx₁ : (M₁.singularKronecker K r₁ πw₁) x₁ ≠ 0)
    (hx₂ : (M₂.singularKronecker K r₂ πw₂) x₂ ≠ 0) hz.symm

/-- **Nonvanishing of mod-`2` local cross products.** For finite-dimensional real normed spaces
`V₁, V₂ : Type` and nonzero classes `u₁ ∈ H^{r₁}(V₁, V₁ ∖ {0}; ℤ/2ℤ)` and
`u₂ ∈ H^{r₂}(V₂, V₂ ∖ {0}; ℤ/2ℤ)`, their relative cross product in
`H^{r₁ + r₂}(V₁ × V₂, (V₁ × V₂) ∖ {0}; ℤ/2ℤ)` is nonzero. -/
theorem complZeroPairCross_ne_zero {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
    {r₁ r₂ : ℕ}
    {u₁ : (TopPair.ofSubset (X := TopCat.of V₁) ({0}ᶜ : Set V₁)).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) r₁}
    {u₂ : (TopPair.ofSubset (X := TopCat.of V₂) ({0}ᶜ : Set V₂)).singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) r₂}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) :
    TauCeti.complZeroPairCross (ZMod 2) V₁ V₂ (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
      (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom r₁ r₂ (r₁ + r₂) rfl u₁ u₂ ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact complZeroPairCross_ne_zero_of_field hu₁ hu₂

/-- Isomorphism of Thom pairs identifying `finiteRankThomPair (E₁.whitneySum E₂)` with the Thom
pair of Mathlib's native direct-sum bundle `E₁.core.Fiber ×ᵇ E₂.core.Fiber`. -/
def whitneySumThomPairIso {B : Type} [TopologicalSpace B]
    (E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B) :
    finiteRankThomPair (E₁.whitneySum E₂) ≅
      TauCeti.thomPair ((Fin E₁.rank → ℝ) × (Fin E₂.rank → ℝ)) (E₁.core.Fiber ×ᵇ E₂.core.Fiber) :=
  TopPair.ofSubsetIso (E₁.whitneySumTotalSpaceHomeomorph E₂) fun v ↦ by
    simp only [TauCeti.mem_zeroSectionCompl, ne_eq,
      TauCeti.FiniteRankBundleCore.whitneySumTotalSpaceHomeomorph_apply]
    exact (map_ne_zero_iff (E₁.whitneySumFiberEquiv E₂ v.proj)
      (E₁.whitneySumFiberEquiv E₂ v.proj).injective).symm

/-- Evaluating `(whitneySumThomPairIso E₁ E₂).hom` on the ambient total space. -/
@[simp]
theorem whitneySumThomPairIso_hom_fst_apply {B : Type} [TopologicalSpace B]
    (E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B) (v : (finiteRankThomPair (E₁.whitneySum E₂)).fst) :
    TopPair.Hom.fst (whitneySumThomPairIso E₁ E₂).hom v =
      E₁.whitneySumTotalSpaceHomeomorph E₂ v := by
  rw [whitneySumThomPairIso]
  exact (congrArg (fun φ ↦ TopPair.Hom.fst φ v) (TopPair.ofSubsetIso_hom _ _)).trans
    (TopPair.ofSubsetMap_fst_apply _ _ v)

private def fiberCohomology_finiteRank_equiv {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) (b : B) :
    ((TopPair.ofSubset (X := TopCat.of (E.core.Fiber b))
        ({0}ᶜ : Set (E.core.Fiber b))).singularCohomology M₂ (ZMod 2) M₂ E.rank) ≃ₗ[ZMod 2]
      ZMod 2 :=
  (castCoh (Module.finrank_fin_fun ℝ (n := E.rank)).symm).trans <|
    (((TopPair.singularCohomologyFunctor M₂ (ZMod 2) M₂ (Module.finrank ℝ (Fin E.rank → ℝ))).mapIso
      (E.core.localTriv b |>.continuousLinearEquivAt ℝ b
        (E.mem_baseSet_self b) |>.complZeroPairIso).op).toLinearEquiv.symm.trans
      (TauCeti.singularCohomologyComplSingletonFinrankEquivSelf M₂
        (OpenPartialHomeomorph.refl (Fin E.rank → ℝ)) (Set.mem_univ 0)))

private theorem span_eq_top_of_ne_zero_of_equiv_zmod2 {A : Type*} [AddCommGroup A]
    [Module (ZMod 2) A] (eqv : A ≃ₗ[ZMod 2] ZMod 2) {x : A} (hx : x ≠ 0) :
    Submodule.span (ZMod 2) {x} = ⊤ := by
  have h1 : eqv x = 1 := (by decide : ∀ z : ZMod 2, z ≠ 0 → z = 1) _ fun h0 ↦
    hx (eqv.injective (h0.trans (map_zero _).symm))
  refine Submodule.eq_top_iff'.2 fun y ↦ Submodule.mem_span_singleton.2 ⟨eqv y, ?_⟩
  apply eqv.injective; rw [map_smul, h1, smul_eq_mul, mul_one]

private theorem map_complZeroPairIso_ne_zero {B : Type} [TopologicalSpace B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) (b : B) :
    TopPair.singularCohomologyMap ((E.core.localTriv b).continuousLinearEquivAt ℝ b
      (E.mem_baseSet_self b)).symm.complZeroPairIso.hom E.rank
      (TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap (Fin E.rank → ℝ) E.core.Fiber b)
        E.rank (finiteRankThomClass E)) ≠ 0 := by
  let e := (E.core.localTriv b).continuousLinearEquivAt ℝ b (E.mem_baseSet_self b)
  have : IsIso (TopPair.singularCohomologyMap (R := M₂) (k := ZMod 2) (M := M₂)
      e.symm.complZeroPairIso.hom E.rank) :=
    isIso_singularCohomologyMap_of_iso _ _ e.symm.complZeroPairIso E.rank
  have hne : TopPair.singularCohomologyMap (TauCeti.fiberThomPairMap (Fin E.rank → ℝ)
      E.core.Fiber b) E.rank (finiteRankThomClass E) ≠ 0 := fun h0 ↦ by
    have hgen := finiteRankThomClass_fiber_span E b
    rw [h0, Set.singleton_zero, Submodule.span_zero_singleton] at hgen
    have hzero : (fiberCohomology_finiteRank_equiv E b).symm 1 = 0 := by
      rw [← Submodule.mem_bot (ZMod 2), hgen]; trivial
    have h1 := congrArg (fiberCohomology_finiteRank_equiv E b) hzero
    rw [LinearEquiv.apply_symm_apply, map_zero] at h1; exact one_ne_zero h1
  exact fun h0 ↦ hne ((ConcreteCategory.bijective_of_isIso _).1 (h0.trans (map_zero _).symm))

private theorem whitneySum_fiber_span {B : Type} [TopologicalSpace B]
    (E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B) (b : B) :
    Submodule.span (ZMod 2) {(TopPair.singularCohomologyMap
      (TauCeti.fiberThomPairMap (Fin (E₁.whitneySum E₂).rank → ℝ) (E₁.whitneySum E₂).core.Fiber b)
      (E₁.whitneySum E₂).rank
      (TopPair.singularCohomologyMap (whitneySumThomPairIso E₁ E₂).hom (E₁.rank + E₂.rank)
        (TauCeti.thomPairCup (ZMod 2) (Fin E₁.rank → ℝ) E₁.core.Fiber (Fin E₂.rank → ℝ)
          E₂.core.Fiber (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom E₁.rank E₂.rank (E₁.rank + E₂.rank) rfl
          (finiteRankThomClass E₁) (finiteRankThomClass E₂))))} = ⊤ := by
  have : T1Space (E₁.core.Fiber b) := inferInstanceAs (T1Space (Fin E₁.rank → ℝ))
  have : T1Space (E₂.core.Fiber b) := inferInstanceAs (T1Space (Fin E₂.rank → ℝ))
  have hcross_std := complZeroPairCross_ne_zero
    (map_complZeroPairIso_ne_zero E₁ b) (map_complZeroPairIso_ne_zero E₂ b)
  rw [TauCeti.complZeroPairCross_singularCohomologyMap_complZeroPairIso_hom] at hcross_std
  have hcross_ne : TauCeti.complZeroPairCross (ZMod 2) (E₁.core.Fiber b) (E₂.core.Fiber b)
      (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
      E₁.rank E₂.rank (E₁.rank + E₂.rank) rfl _ _ ≠ 0 :=
    fun h0 ↦ hcross_std (by rw [h0, map_zero])
  have hfib_comm : TauCeti.fiberThomPairMap (Fin (E₁.whitneySum E₂).rank → ℝ)
      (E₁.whitneySum E₂).core.Fiber b ≫ (whitneySumThomPairIso E₁ E₂).hom =
      (E₁.whitneySumFiberEquiv E₂ b).complZeroPairIso.hom ≫
        TauCeti.fiberThomPairMap ((Fin E₁.rank → ℝ) × (Fin E₂.rank → ℝ))
          (E₁.core.Fiber ×ᵇ E₂.core.Fiber) b := by
    refine TopPair.hom_ext_of_fst _ (TopCat.ext fun v ↦ ?_)
    let v' : (E₁.whitneySum E₂).core.Fiber b := v
    erw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app, TopCat.comp_app,
      TauCeti.fiberThomPairMap_fst_apply, whitneySumThomPairIso_hom_fst_apply,
      TauCeti.fiberThomPairMap_fst_apply, ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply]
    exact E₁.whitneySumTotalSpaceHomeomorph_apply E₂ ⟨b, v'⟩
  let u₁₂ := TauCeti.thomPairCup (ZMod 2) (Fin E₁.rank → ℝ) E₁.core.Fiber (Fin E₂.rank → ℝ)
    E₂.core.Fiber (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom
    E₁.rank E₂.rank (E₁.rank + E₂.rank) rfl (finiteRankThomClass E₁) (finiteRankThomClass E₂)
  refine span_eq_top_of_ne_zero_of_equiv_zmod2
    (fiberCohomology_finiteRank_equiv (E₁.whitneySum E₂) b) ?_
  change TopPair.singularCohomologyMap (R := M₂) (k := ZMod 2) (M := M₂)
    (TauCeti.fiberThomPairMap (Fin (E₁.whitneySum E₂).rank → ℝ) (E₁.whitneySum E₂).core.Fiber b)
    (E₁.rank + E₂.rank)
    (TopPair.singularCohomologyMap (whitneySumThomPairIso E₁ E₂).hom (E₁.rank + E₂.rank) u₁₂) ≠ 0
  rw [← TopPair.singularCohomologyMap_comp_apply, hfib_comm,
    TopPair.singularCohomologyMap_comp_apply,
    TauCeti.singularCohomologyMap_fiberThomPairMap_thomPairCup_eq_complZeroPairCross]
  let mapψ := TopPair.singularCohomologyMap (R := M₂) (k := ZMod 2) (M := M₂)
    (E₁.whitneySumFiberEquiv E₂ b).complZeroPairIso.hom (E₁.rank + E₂.rank)
  have : IsIso mapψ :=
    isIso_singularCohomologyMap_of_iso _ _ (E₁.whitneySumFiberEquiv E₂ b).complZeroPairIso _
  exact fun h0 ↦
    hcross_ne ((ConcreteCategory.bijective_of_isIso mapψ).1 (h0.trans (map_zero mapψ.hom).symm))

/-- **Whitney sum mod-`2` Thom class formula.** The unique mod-`2` Thom class of the Whitney sum
`E₁ ⊕ E₂` is the pullback along `whitneySumThomPairIso` of the relative cup product
`TauCeti.thomPairCup` of the mod-`2` Thom classes of `E₁` and `E₂`. -/
theorem finiteRankThomClass_whitneySum {B : Type} [TopologicalSpace B]
    (E₁ E₂ : TauCeti.FiniteRankBundleCore ℝ B) :
    finiteRankThomClass (E₁.whitneySum E₂) =
      TopPair.singularCohomologyMap (whitneySumThomPairIso E₁ E₂).hom (E₁.rank + E₂.rank)
        (TauCeti.thomPairCup (ZMod 2) (Fin E₁.rank → ℝ) E₁.core.Fiber (Fin E₂.rank → ℝ)
          E₂.core.Fiber (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).inv
          (λ_ (𝟙_ (ModuleCat.{0} (ZMod 2)))).hom E₁.rank E₂.rank (E₁.rank + E₂.rank) rfl
          (finiteRankThomClass E₁) (finiteRankThomClass E₂)) :=
  (eq_finiteRankThomClass_of_isThomClass (E₁.whitneySum E₂) <|
    isThomClass_of_forall_span_finiteRank (E₁.whitneySum E₂)
      (whitneySum_fiber_span E₁ E₂)).symm

/-! #### Concrete Positive and Sharpness Witnesses -/

/-- Over any nonempty base `B`, the mod-`2` Thom class of any finite-rank real coordinate bundle
`E` is nonzero. -/
theorem finiteRankThomClass_ne_zero_of_nonempty {B : Type} [TopologicalSpace B] [Nonempty B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) : finiteRankThomClass E ≠ 0 := by
  intro h0; have h1 := finiteRankThomEquiv_zero_one E; rw [h0] at h1
  have hone : (TopCat.of B).singularCohomologyOne (ZMod 2) = 0 := by
    apply (finiteRankThomEquiv E 0).injective; rw [h1, map_zero]
    exact (by rintro d rfl; rfl : ∀ {d : ℕ} (hd : E.rank = d),
      (hd ▸ (0 : (finiteRankThomPair E).singularCohomology M₂ (ZMod 2) M₂ E.rank)) =
        (0 : (finiteRankThomPair E).singularCohomology M₂ (ZMod 2) M₂ d))
      (Nat.zero_add E.rank).symm
  have : Nontrivial (TopCat.of B).ModTwoCohomologyRing :=
    TopCat.nontrivial_modTwoCohomologyRing_of_nonempty (TopCat.of B)
  exact one_ne_zero (by rw [TopCat.modTwoCohomologyRing_one, hone, map_zero])

/-- Positive witness: on the rank-`0` trivial bundle over `PUnit`, the unique mod-`2` Thom class
is nonzero. -/
theorem finiteRankThomClass_trivial_zero_ne_zero :
    finiteRankThomClass (TauCeti.FiniteRankBundleCore.trivial ℝ PUnit.{1} 0) ≠ 0 :=
  finiteRankThomClass_ne_zero_of_nonempty _

/-- Positive witness: on the rank-`1` trivial bundle over `PUnit`, the mod-`2` Thom isomorphism
sends `1 ∈ H⁰(PUnit; ℤ/2ℤ)` to a nonzero class in `H¹(E, E ∖ 0; ℤ/2ℤ)`. -/
theorem finiteRankThomEquiv_trivial_one_punit_ne_zero :
    finiteRankThomEquiv (TauCeti.FiniteRankBundleCore.trivial ℝ PUnit.{1} 1) 0
      ((TopCat.of PUnit.{1}).singularCohomologyOne (ZMod 2)) ≠ 0 := by
  let E := TauCeti.FiniteRankBundleCore.trivial ℝ PUnit.{1} 1
  rw [finiteRankThomEquiv_zero_one E]; intro h0; apply finiteRankThomClass_ne_zero_of_nonempty E
  exact (by rintro d rfl h; exact h : ∀ {d : ℕ} (hd : E.rank = d)
      (h : (hd ▸ finiteRankThomClass E) =
        (0 : (finiteRankThomPair E).singularCohomology M₂ (ZMod 2) M₂ d)),
      finiteRankThomClass E = 0) (Nat.zero_add E.rank).symm h0

/-- Sharpness witness: over any nonempty base `B` (such as `PUnit`), `0` is never a mod-`2` Thom
class of any finite-rank real coordinate bundle `E`. -/
theorem not_isThomClass_zero_of_nonempty {B : Type} [TopologicalSpace B] [Nonempty B]
    (E : TauCeti.FiniteRankBundleCore ℝ B) :
    ¬ TauCeti.IsThomClass (Fin E.rank → ℝ) E.core.Fiber
      ((Module.finrank_fin_fun ℝ (n := E.rank)).symm ▸
        (0 : (finiteRankThomPair E).singularCohomology (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2)
          (ModuleCat.of (ZMod 2) (ZMod 2)) E.rank)) := fun hu ↦
  finiteRankThomClass_ne_zero_of_nonempty E (eq_finiteRankThomClass_of_isThomClass E hu).symm

end ModTwoThom

end PaperLib.AlgebraicTopology
