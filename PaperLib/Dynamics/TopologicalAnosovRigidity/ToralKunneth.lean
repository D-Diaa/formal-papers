/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.AlgebraicTopology.Singular.Cubical.Kunneth.Relative
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact
public import TauCeti.AlgebraicTopology.Singular.Triple
public import PaperLib.Dynamics.TopologicalAnosovRigidity.ToralDegree

/-!
# Relative Künneth, rational local homology, and compact connected restriction

This module supplies the algebraic-topology toolkit needed to orient unstable plaques of a
toral topological Anosov homeomorphism and compute fixed-point indices:

1. **Two-pair relative cubical Eilenberg–Zilber and Künneth over `ℚ`**: for open subspaces
   `A ⊆ X` and `B ⊆ Y`, a natural isomorphism
   `⨁_{p+q=n} H_p(X, A; ℚ) ⊗_ℚ H_q(Y, B; ℚ) ≅ H_n(X × Y, A × Y ∪ X × B; ℚ)`.
2. **Algebraic Künneth concentration**: if `⨁_{p+q=k} V_p ⊗_ℚ W_q` vanishes for `k ≠ n` and
   is 1-dimensional for `k = n`, then there exist unique `d_u + d_s = n` with `V_{d_u}` and
   `W_{d_s}` 1-dimensional and all other degrees zero; moreover tensoring with `W_{d_s}` reflects
   isomorphisms and preserves scalar endomorphisms.
3. **Integral-to-rational change of coefficients**: natural isomorphism
   `ℚ ⊗_ℤ H_n(X, A; ℤ) ≅ H_n(X, A; ℚ)` via exact extension of scalars, showing that a
   local self-map of Euclidean space acts on `H_n(U, U \ {x}; ℚ)` by its integer local index.
4. **Compact connected local homology on `ℝ^n`**: for any nonempty compact connected subset
   `K ⊆ ℝ^n` and `x ∈ K`, the restriction
   `H_n(ℝ^n, ℝ^n \ K; ℚ) ⟶ H_n(ℝ^n, ℝ^n \ {x}; ℚ)` is an isomorphism.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex
open Topology Metric TauCeti

namespace Dynamics

/-! ### 1. Left-factor relative cubical Eilenberg–Zilber -/

section ProdRightCubical

variable (k : Type) [CommRing k]

/-- The product `(X, A) × Y = (X × Y, A × Y)` of a topological pair `P = (X, A)` on the left
with a topological space `Y` on the right. -/
abbrev topPairProdRight (P : TopPair.{0}) (Y : TopCat.{0}) : TopPair.{0} :=
  TopPair.of (P.map ▷ Y) (P.isEmbedding_map.prodMap Topology.IsEmbedding.id)

/-- The map of products `(X, A) × Y ⟶ (X', A') × Y'` induced by a map of pairs `f : P ⟶ P'`
and a map of spaces `g : Y ⟶ Y'`. -/
abbrev topPairProdRightMap {P P' : TopPair.{0}} {Y Y' : TopCat.{0}} (f : P ⟶ P') (g : Y ⟶ Y') :
    topPairProdRight P Y ⟶ topPairProdRight P' Y' :=
  TopPair.ofHom (TopPair.Hom.fst f ⊗ₘ g) (TopPair.Hom.snd f ⊗ₘ g) (by
    ext x
    exact Prod.ext (TopPair.Hom.w_apply f x.1) rfl)

@[simp]
lemma topPairProdRightMap_id (P : TopPair.{0}) (Y : TopCat.{0}) :
    topPairProdRightMap (𝟙 P) (𝟙 Y) = 𝟙 (topPairProdRight P Y) :=
  TopPair.hom_ext_of_fst _ (by ext; rfl)

@[simp]
lemma topPairProdRightMap_comp {P P' P'' : TopPair.{0}} {Y Y' Y'' : TopCat.{0}}
    (f : P ⟶ P') (f' : P' ⟶ P'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    topPairProdRightMap (f ≫ f') (g ≫ g') =
      topPairProdRightMap f g ≫ topPairProdRightMap f' g' :=
  TopPair.hom_ext_of_fst _ (by ext; rfl)

/-- In each degree, the inclusion of subspace cubical chains into ambient cubical chains is a
split monomorphism. -/
private instance isSplitMono_normalizedCubicalChainComplex_map_f (P : TopPair.{0}) (n : ℕ) :
    IsSplitMono (((P.cubicalChainComplexShortComplex k).f).f n) := by
  obtain ⟨r, hr⟩ := NormalizedCubicalChain.exists_comp_map_eq_id k P.isEmbedding_map.injective n
  exact IsSplitMono.mk' ⟨ModuleCat.ofHom r, ModuleCat.hom_ext hr⟩

/-- Tensoring the cubical chain short exact sequence of `P` on the right with `N(Y)` remains
short exact. -/
theorem shortExact_tensorRightShortComplex_cubicalChainComplexShortComplex
    (P : TopPair.{0}) (Y : TopCat.{0}) :
    (tensorRightShortComplex ((normalizedCubicalChainComplex k).obj Y)
      (P.cubicalChainComplexShortComplex k)).ShortExact :=
  shortExact_tensorRightShortComplex ((normalizedCubicalChainComplex k).obj Y)
    (P.cubicalChainComplexShortComplex k) (P.shortExact_cubicalChainComplexShortComplex k)

private lemma cubicalCrossProduct_cokernel_condition_left (P : TopPair.{0}) (Y : TopCat.{0}) :
    ((normalizedCubicalChainComplex k).map P.map ▷ (normalizedCubicalChainComplex k).obj Y) ≫
        cubicalCrossProduct k P.fst Y ≫
          cokernel.π ((normalizedCubicalChainComplex k).map (topPairProdRight P Y).map) = 0 := by
  have h := cubicalCrossProduct_naturality (R := k) P.map (𝟙 Y)
  rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h
  have hc := cokernel.condition ((normalizedCubicalChainComplex k).map (topPairProdRight P Y).map)
  exact ((reassoc_of% h) _).trans
    ((congrArg (cubicalCrossProduct k P.snd Y ≫ ·) hc).trans Limits.comp_zero)

/-- The left-relative cubical cross product `N(X, A) ⊗ N(Y) ⟶ N(X × Y, A × Y)`. -/
def cubicalCrossProductRelLeft (P : TopPair.{0}) (Y : TopCat.{0}) :
    P.cubicalChainComplex k ⊗ (normalizedCubicalChainComplex k).obj Y ⟶
      (topPairProdRight P Y).cubicalChainComplex k :=
  have hS := shortExact_tensorRightShortComplex_cubicalChainComplexShortComplex k P Y
  have := hS.epi_g
  hS.exact.gIsCokernel.desc (CokernelCofork.ofπ _
    (cubicalCrossProduct_cokernel_condition_left k P Y))

/-- Characterization of `cubicalCrossProductRelLeft` on ambient chains. -/
@[reassoc (attr := simp)]
theorem whiskerRight_π_cubicalCrossProductRelLeft (P : TopPair.{0}) (Y : TopCat.{0}) :
    (cokernel.π ((normalizedCubicalChainComplex k).map P.map) ▷
        (normalizedCubicalChainComplex k).obj Y) ≫ cubicalCrossProductRelLeft k P Y =
      cubicalCrossProduct k P.fst Y ≫
        cokernel.π ((normalizedCubicalChainComplex k).map (topPairProdRight P Y).map) :=
  have hS := shortExact_tensorRightShortComplex_cubicalChainComplexShortComplex k P Y
  have := hS.epi_g
  hS.exact.gIsCokernel.fac _ WalkingParallelPair.one

/-- Morphism of short exact sequences comparing `N(P) ⊗ N(Y)` with `N(P × Y)`. -/
private def cubicalCrossProductLeftShortComplexMap (P : TopPair.{0}) (Y : TopCat.{0}) :
    tensorRightShortComplex ((normalizedCubicalChainComplex k).obj Y)
        (P.cubicalChainComplexShortComplex k) ⟶
      (topPairProdRight P Y).cubicalChainComplexShortComplex k where
  τ₁ := cubicalCrossProduct k P.snd Y
  τ₂ := cubicalCrossProduct k P.fst Y
  τ₃ := cubicalCrossProductRelLeft k P Y
  comm₁₂ := by
    have h := cubicalCrossProduct_naturality (R := k) P.map (𝟙 Y)
    rw [CategoryTheory.Functor.map_id, tensorHom_id, tensorHom_id] at h
    exact h.symm
  comm₂₃ := (whiskerRight_π_cubicalCrossProductRelLeft k P Y).symm

/-- Naturality of `cubicalCrossProductRelLeft` in maps of pairs and spaces. -/
@[reassoc]
theorem cubicalCrossProductRelLeft_naturality {P P' : TopPair.{0}} {Y Y' : TopCat.{0}}
    (f : P ⟶ P') (g : Y ⟶ Y') :
    (TopPair.cubicalChainComplexMap k f ⊗ₘ (normalizedCubicalChainComplex k).map g) ≫
        cubicalCrossProductRelLeft k P' Y' =
      cubicalCrossProductRelLeft k P Y ≫
        TopPair.cubicalChainComplexMap k (topPairProdRightMap f g) := by
  have hS := shortExact_tensorRightShortComplex_cubicalChainComplexShortComplex k P Y
  have : Epi (cokernel.π ((normalizedCubicalChainComplex k).map P.map) ▷
      (normalizedCubicalChainComplex k).obj Y) := by
    have h : Epi (cokernel.π ((normalizedCubicalChainComplex k).map P.map) ⊗ₘ
        𝟙 ((normalizedCubicalChainComplex k).obj Y)) := hS.epi_g
    rwa [tensorHom_id] at h
  refine (cancel_epi (cokernel.π ((normalizedCubicalChainComplex k).map P.map) ▷
      (normalizedCubicalChainComplex k).obj Y)).1 ?_
  have h₁ : (cokernel.π ((normalizedCubicalChainComplex k).map P.map) ▷
        (normalizedCubicalChainComplex k).obj Y) ≫
          (TopPair.cubicalChainComplexMap k f ⊗ₘ (normalizedCubicalChainComplex k).map g) =
      ((normalizedCubicalChainComplex k).map (TopPair.Hom.fst f) ⊗ₘ
        (normalizedCubicalChainComplex k).map g) ≫
          (cokernel.π ((normalizedCubicalChainComplex k).map P'.map) ▷
            (normalizedCubicalChainComplex k).obj Y') := by
    simp [whiskerRight_comp_tensorHom, tensorHom_comp_whiskerRight]
  calc _ = ((normalizedCubicalChainComplex k).map (TopPair.Hom.fst f) ⊗ₘ
        (normalizedCubicalChainComplex k).map g) ≫
          cubicalCrossProduct k P'.fst Y' ≫
            cokernel.π ((normalizedCubicalChainComplex k).map (topPairProdRight P' Y').map) := by
        rw [reassoc_of% h₁, whiskerRight_π_cubicalCrossProductRelLeft]
    _ = cubicalCrossProduct k P.fst Y ≫
          (normalizedCubicalChainComplex k).map (TopPair.Hom.fst f ⊗ₘ g) ≫
            cokernel.π ((normalizedCubicalChainComplex k).map (topPairProdRight P' Y').map) :=
        cubicalCrossProduct_naturality_assoc _ _ _
    _ = cubicalCrossProduct k P.fst Y ≫
          cokernel.π ((normalizedCubicalChainComplex k).map (topPairProdRight P Y).map) ≫
            TopPair.cubicalChainComplexMap k (topPairProdRightMap f g) :=
        congrArg (cubicalCrossProduct k P.fst Y ≫ ·)
          (TopPair.π_cubicalChainComplexMap k (topPairProdRightMap f g)).symm
    _ = _ := (whiskerRight_π_cubicalCrossProductRelLeft_assoc k P Y _).symm

/-- **Left-relative cubical Eilenberg–Zilber**: `N(X, A) ⊗ N(Y) ⟶ N(X × Y, A × Y)` is a
quasi-isomorphism. -/
instance quasiIso_cubicalCrossProductRelLeft (P : TopPair.{0}) (Y : TopCat.{0}) :
    QuasiIso (cubicalCrossProductRelLeft k P Y) :=
  HomologySequence.quasiIso_τ₃ (cubicalCrossProductLeftShortComplexMap k P Y)
    (shortExact_tensorRightShortComplex_cubicalChainComplexShortComplex k P Y)
    ((topPairProdRight P Y).shortExact_cubicalChainComplexShortComplex k)
    (inferInstanceAs (QuasiIso (cubicalCrossProduct k P.snd Y)))
    (inferInstanceAs (QuasiIso (cubicalCrossProduct k P.fst Y)))

end ProdRightCubical

/-! ### 2. Two-pair relative cubical Eilenberg–Zilber and singular Künneth over `ℚ` -/

section RelPairKunneth

/-- The composition `N(A, B) ⟶ N(X, B) ⟶ N(X, A)` for a topological triple vanishes. -/
private lemma cubicalChainComplexMap_innerToTotal_comp_totalToOuter (k : Type) [CommRing k]
    (T : TopTriple.{0}) :
    TopPair.cubicalChainComplexMap k (TopTriple.innerToTotal.app T) ≫
      TopPair.cubicalChainComplexMap k (TopTriple.totalToOuter.app T) = 0 := by
  rw [← TopPair.cubicalChainComplexMap_comp]
  have h := cokernel.condition ((normalizedCubicalChainComplex k).map
    (TopTriple.outerPair.obj T).map)
  refine (cancel_epi (cokernel.π ((normalizedCubicalChainComplex k).map
    (TopTriple.innerPair.obj T).map))).1 ?_
  rw [comp_zero, TopPair.π_cubicalChainComplexMap]
  have hcomp :
      (normalizedCubicalChainComplex k).map
        (TopPair.Hom.fst (TopTriple.innerToTotal.app T ≫ TopTriple.totalToOuter.app T)) =
      (normalizedCubicalChainComplex k).map (TopTriple.outerPair.obj T).map := by
    congr 1
  rw [hcomp, h]

/-- The short exact sequence of relative cubical chain complexes of a topological triple
`(X, A, B)`: `0 ⟶ N(A, B) ⟶ N(X, B) ⟶ N(X, A) ⟶ 0`. -/
private lemma shortExact_topTriple_cubicalChainComplex (k : Type) [CommRing k]
    (T : TopTriple.{0}) :
    (ShortComplex.mk
      (TopPair.cubicalChainComplexMap k (TopTriple.innerToTotal.app T))
      (TopPair.cubicalChainComplexMap k (TopTriple.totalToOuter.app T))
      (cubicalChainComplexMap_innerToTotal_comp_totalToOuter k T)).ShortExact := by
  have hk : (normalizedCubicalChainComplex k).map T.innerMap ≫
      (normalizedCubicalChainComplex k).map T.outerMap =
      (normalizedCubicalChainComplex k).map T.totalMap := by
    rw [← Functor.map_comp, T.innerMap_comp_outerMap]
  have hg : Mono ((normalizedCubicalChainComplex k).map T.outerMap) :=
    TopPair.mono_normalizedCubicalChainComplex_map k (TopTriple.outerPair.obj T)
  have hu : cokernel.π ((normalizedCubicalChainComplex k).map (TopTriple.innerPair.obj T).map) ≫
      TopPair.cubicalChainComplexMap k (TopTriple.innerToTotal.app T) =
      (normalizedCubicalChainComplex k).map T.outerMap ≫
        cokernel.π ((normalizedCubicalChainComplex k).map (TopTriple.totalPair.obj T).map) :=
    TopPair.π_cubicalChainComplexMap k (TopTriple.innerToTotal.app T)
  have hv : cokernel.π ((normalizedCubicalChainComplex k).map (TopTriple.totalPair.obj T).map) ≫
      TopPair.cubicalChainComplexMap k (TopTriple.totalToOuter.app T) =
      cokernel.π ((normalizedCubicalChainComplex k).map (TopTriple.outerPair.obj T).map) := by
    have h := TopPair.π_cubicalChainComplexMap k (TopTriple.totalToOuter.app T)
    have hid : (normalizedCubicalChainComplex k).map
        (TopPair.Hom.fst (TopTriple.totalToOuter.app T)) = 𝟙 _ := by
      change (normalizedCubicalChainComplex k).map (𝟙 T.fst) = 𝟙 _
      exact CategoryTheory.Functor.map_id _ _
    rw [hid, Category.id_comp] at h
    exact h
  exact shortExact_of_isColimit_cokernelCofork hk hg
    (cokernelIsCokernel _) (cokernelIsCokernel _) (cokernelIsCokernel _) hu hv

/-- Product pair `(X × Y, A × Y ∪ X × B)` for subspaces `A ⊆ X` and `B ⊆ Y`. -/
abbrev prodOpenPair {X Y : TopCat.{0}} (A : Set X) (B : Set Y) : TopPair.{0} :=
  TopPair.ofSubset (X := X ⊗ Y) (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)

/-- Functorial map of product pairs
`(X × Y, A × Y ∪ X × B) ⟶ (X' × Y', A' × Y' ∪ X' × B')`. -/
abbrev prodOpenPairMap {X Y X' Y' : TopCat.{0}} {A : Set X} {B : Set Y}
    {A' : Set X'} {B' : Set Y'} (f : X ⟶ X') (g : Y ⟶ Y')
    (hf : Set.MapsTo f A A') (hg : Set.MapsTo g B B') :
    prodOpenPair A B ⟶ prodOpenPair A' B' :=
  TopPair.ofSubsetMap (f ⊗ₘ g)
    ((TopCat.mapsTo_tensorHom_preimage_fst f g hf).union_union
      (TopCat.mapsTo_tensorHom_preimage_snd f g hg))

@[simp]
lemma prodOpenPairMap_fst {X Y X' Y' : TopCat.{0}} {A : Set X} {B : Set Y}
    {A' : Set X'} {B' : Set Y'} (f : X ⟶ X') (g : Y ⟶ Y')
    (hf : Set.MapsTo f A A') (hg : Set.MapsTo g B B') :
    TopPair.Hom.fst (prodOpenPairMap f g hf hg) = f ⊗ₘ g :=
  TopPair.ofSubsetMap_fst _ _

/-- The canonical topological triple `(X × Y, A × Y ∪ X × B, A × Y)`. -/
private abbrev prodOpenTriple {X Y : TopCat.{0}} (A : Set X) (B : Set Y) : TopTriple.{0} :=
  TopTriple.ofSubset (X := X ⊗ Y) (A := fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)
    (B := fst X Y ⁻¹' A) Set.subset_union_left

/-- Canonical morphism `(X, A) × Y ⟶ (X × Y, A × Y)` in `TopPair`. -/
private def prodRightToTotalPair {X Y : TopCat.{0}} (A : Set X) (B : Set Y) :
    topPairProdRight (TopPair.ofSubset A) (TopPair.ofSubset B).fst ⟶
      TopTriple.totalPair.obj (prodOpenTriple A B) :=
  TopPair.ofHom (𝟙 (X ⊗ Y))
    (TopCat.ofHom ⟨fun p ↦ ⟨(p.1.1, p.2), p.1.2⟩,
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _⟩)
    (by ext p; rfl)

/-- Canonical isomorphism `(X, A) × Y ≅ (X × Y, A × Y)` in `TopPair`. -/
private def prodRightIsoTotalPair {X Y : TopCat.{0}} (A : Set X) (B : Set Y) :
    topPairProdRight (TopPair.ofSubset A) (TopPair.ofSubset B).fst ≅
      TopTriple.totalPair.obj (prodOpenTriple A B) :=
  have : IsIso (TopPair.Hom.fst (prodRightToTotalPair A B)) :=
    inferInstanceAs (IsIso (𝟙 (X ⊗ Y)))
  have : IsIso (prodRightToTotalPair A B) :=
    TopPair.isIso_of_isIso_fst_of_surjective_snd _ fun q ↦
      ⟨(⟨q.1.1, q.2⟩, q.1.2), Subtype.ext rfl⟩
  asIso (prodRightToTotalPair A B)

/-- Map of pairs `(X, A) × B ⟶ (A × Y ∪ X × B, A × Y)` factoring through excision. -/
private def prodRightToInnerPair {X Y : TopCat.{0}} (A : Set X) (B : Set Y) :
    topPairProdRight (TopPair.ofSubset A) (TopPair.ofSubset B).snd ⟶
      TopTriple.innerPair.obj (prodOpenTriple A B) :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun p ↦ ⟨(p.1, p.2.1), Or.inr p.2.2⟩,
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩)
    (TopCat.ofHom ⟨fun p ↦ ⟨(p.1.1, p.2.1), p.1.2⟩,
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩)
    (by ext p; rfl)

/-- When `A ⊆ X` and `B ⊆ Y` are open, `(X, A) × B ⟶ (A × Y ∪ X × B, A × Y)` induces a
quasi-isomorphism on relative cubical chains (by excision). -/
private lemma quasiIso_prodRightToInnerPair (k : Type) [CommRing k]
    {X Y : TopCat.{0}} {A : Set X} {B : Set Y} (hA : IsOpen A) (hB : IsOpen B) :
    QuasiIso (TopPair.cubicalChainComplexMap k (prodRightToInnerPair A B)) := by
  let P_U : TopCat.{0} := (prodOpenPair A B).snd
  let U_B : Set P_U := (prodOpenPair A B).map ⁻¹' (snd X Y ⁻¹' B)
  let U_A : Set P_U := (prodOpenPair A B).map ⁻¹' (fst X Y ⁻¹' A)
  have hU_Bo : IsOpen U_B :=
    hB.preimage ((prodOpenPair A B).map ≫ snd X Y).hom.continuous
  have hU_Ao : IsOpen U_A :=
    hA.preimage ((prodOpenPair A B).map ≫ fst X Y).hom.continuous
  have hcover : interior U_B ∪ interior U_A = Set.univ := by
    rw [hU_Bo.interior_eq, hU_Ao.interior_eq]
    ext ⟨p, hp⟩
    exact iff_of_true hp.symm trivial
  -- Isomorphisms identifying source and target of `excisionMap U_B U_A` with our pairs.
  have htoP_U_cont :
      Continuous (fun p : ((TopPair.ofSubset A).fst ⊗ (TopPair.ofSubset B).snd : TopCat.{0}) ↦
        (⟨(p.1, p.2.1), Or.inr p.2.2⟩ : P_U)) :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  let eSrcFst : ((TopPair.ofSubset A).fst ⊗ (TopPair.ofSubset B).snd : TopCat.{0}) ≃ₜ
      (TopCat.of U_B) :=
    { toFun := fun p ↦ ⟨⟨(p.1, p.2.1), Or.inr p.2.2⟩, p.2.2⟩
      invFun := fun q ↦ (fst X Y ((prodOpenPair A B).map q.1),
        ⟨snd X Y ((prodOpenPair A B).map q.1), q.2⟩)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := htoP_U_cont.subtype_mk _
      continuous_invFun :=
        ((fst X Y).hom.continuous.comp
          ((prodOpenPair A B).map.hom.continuous.comp continuous_subtype_val)).prodMk
          (((snd X Y).hom.continuous.comp
            ((prodOpenPair A B).map.hom.continuous.comp continuous_subtype_val)).subtype_mk _) }
  have htoP_U_snd_cont :
      Continuous (fun p : ((TopPair.ofSubset A).snd ⊗ (TopPair.ofSubset B).snd : TopCat.{0}) ↦
        (⟨(p.1.1, p.2.1), Or.inr p.2.2⟩ : P_U)) :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  let eSrcHom : topPairProdRight (TopPair.ofSubset A) (TopPair.ofSubset B).snd ⟶
      TopPair.interPair (X := P_U) U_B U_A :=
    TopPair.ofHom (TopCat.isoOfHomeo eSrcFst).hom
      (TopCat.ofHom ⟨fun p ↦ ⟨⟨⟨(p.1.1, p.2.1), Or.inr p.2.2⟩, p.2.2⟩, p.1.2⟩,
        (htoP_U_snd_cont.subtype_mk _).subtype_mk _⟩)
      (by ext p; rfl)
  have heSrcIso : IsIso eSrcHom := by
    have : IsIso (TopPair.Hom.fst eSrcHom) :=
      inferInstanceAs (IsIso (TopCat.isoOfHomeo eSrcFst).hom)
    exact TopPair.isIso_of_isIso_fst_of_surjective_snd eSrcHom fun q ↦
      ⟨(⟨fst X Y ((prodOpenPair A B).map q.1.1), q.2⟩,
        ⟨snd X Y ((prodOpenPair A B).map q.1.1), q.1.2⟩), Subtype.ext (Subtype.ext rfl)⟩
  let eSrc := asIso eSrcHom
  let eTgtHom : TopPair.ofSubset (X := P_U) U_A ⟶
      TopTriple.innerPair.obj (prodOpenTriple A B) :=
    TopPair.ofHom (𝟙 P_U)
      (TopCat.ofHom ⟨fun q ↦ ⟨(prodOpenPair A B).map q.1, q.2⟩,
        ((prodOpenPair A B).map.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩)
      (by ext q; rfl)
  have heTgtIso : IsIso eTgtHom := by
    have : IsIso (TopPair.Hom.fst eTgtHom) := inferInstanceAs (IsIso (𝟙 P_U))
    exact TopPair.isIso_of_isIso_fst_of_surjective_snd eTgtHom fun r ↦
      ⟨⟨⟨r.1, Or.inl r.2⟩, r.2⟩, Subtype.ext rfl⟩
  let eTgt := asIso eTgtHom
  have hfac : prodRightToInnerPair A B = eSrc.hom ≫ TopPair.excisionMap U_B U_A ≫ eTgt.hom :=
    TopPair.hom_ext_of_fst _ (by
      ext p; simp [eSrc, eSrcHom, eSrcFst, eTgt, eTgtHom, prodRightToInnerPair]; rfl)
  rw [hfac, TopPair.cubicalChainComplexMap_comp, TopPair.cubicalChainComplexMap_comp]
  have : IsIso (TopPair.cubicalChainComplexMap k eSrc.hom) :=
    ⟨TopPair.cubicalChainComplexMap k eSrc.inv,
      by rw [← TopPair.cubicalChainComplexMap_comp, eSrc.hom_inv_id,
        TopPair.cubicalChainComplexMap_id],
      by rw [← TopPair.cubicalChainComplexMap_comp, eSrc.inv_hom_id,
        TopPair.cubicalChainComplexMap_id]⟩
  have : QuasiIso (TopPair.cubicalChainComplexMap k (TopPair.excisionMap U_B U_A)) :=
    ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).2
      (TopPair.isIso_homologyMap_cubicalChainComplexMap_excisionMap U_B U_A hcover n)⟩
  have : IsIso (TopPair.cubicalChainComplexMap k eTgt.hom) :=
    ⟨TopPair.cubicalChainComplexMap k eTgt.inv,
      by rw [← TopPair.cubicalChainComplexMap_comp, eTgt.hom_inv_id,
        TopPair.cubicalChainComplexMap_id],
      by rw [← TopPair.cubicalChainComplexMap_comp, eTgt.inv_hom_id,
        TopPair.cubicalChainComplexMap_id]⟩
  have : QuasiIso (TopPair.cubicalChainComplexMap k (TopPair.excisionMap U_B U_A) ≫
      TopPair.cubicalChainComplexMap k eTgt.hom) :=
    quasiIso_comp _ _
  exact quasiIso_comp _ _

/-- Tensoring on the left with `N(X, A)` preserves the short exact sequence
`N(B) → N(Y) → N(Y, B)` because `N(X, A)` has projective (hence flat) terms. -/
private lemma shortExact_tensorLeft_relPair (k : Type) [CommRing k]
    (P Q : TopPair.{0}) :
    (tensorLeftShortComplex (P.cubicalChainComplex k)
      (Q.cubicalChainComplexShortComplex k)).ShortExact :=
  shortExact_tensorLeftShortComplex_of_preservesFiniteLimits _
    (Q.shortExact_cubicalChainComplexShortComplex k) fun n ↦
      (Finset.antidiagonal n).finite_toSet.subset fun x hx ↦ by simpa using hx

private lemma cubicalCrossProductRelPair_cokernel_condition (k : Type) [CommRing k]
    {X Y : TopCat.{0}} (A : Set X) (B : Set Y) :
    ((TopPair.ofSubset A).cubicalChainComplex k ◁
        (normalizedCubicalChainComplex k).map (TopPair.ofSubset B).map) ≫
      (cubicalCrossProductRelLeft k (TopPair.ofSubset A) (TopPair.ofSubset B).fst ≫
        TopPair.cubicalChainComplexMap k (prodRightIsoTotalPair A B).hom ≫
        TopPair.cubicalChainComplexMap k
          (TopTriple.totalToOuter.app (prodOpenTriple A B))) = 0 := by
  have hcomm :
      ((TopPair.ofSubset A).cubicalChainComplex k ◁
          (normalizedCubicalChainComplex k).map (TopPair.ofSubset B).map) ≫
        cubicalCrossProductRelLeft k (TopPair.ofSubset A) (TopPair.ofSubset B).fst =
      cubicalCrossProductRelLeft k (TopPair.ofSubset A) (TopPair.ofSubset B).snd ≫
        TopPair.cubicalChainComplexMap k
          (topPairProdRightMap (𝟙 (TopPair.ofSubset A)) (TopPair.ofSubset B).map) := by
    have h := cubicalCrossProductRelLeft_naturality k (𝟙 (TopPair.ofSubset A))
      (TopPair.ofSubset B).map
    rw [TopPair.cubicalChainComplexMap_id, id_tensorHom] at h
    exact h
  have hsq :
      topPairProdRightMap (𝟙 (TopPair.ofSubset A)) (TopPair.ofSubset B).map ≫
        (prodRightIsoTotalPair A B).hom =
      prodRightToInnerPair A B ≫ TopTriple.innerToTotal.app (prodOpenTriple A B) :=
    TopPair.hom_ext_of_fst _ (by ext p; rfl)
  have hzero := cubicalChainComplexMap_innerToTotal_comp_totalToOuter k (prodOpenTriple A B)
  calc ((TopPair.ofSubset A).cubicalChainComplex k ◁
          (normalizedCubicalChainComplex k).map (TopPair.ofSubset B).map) ≫
        cubicalCrossProductRelLeft k (TopPair.ofSubset A) (TopPair.ofSubset B).fst ≫
        TopPair.cubicalChainComplexMap k (prodRightIsoTotalPair A B).hom ≫
        TopPair.cubicalChainComplexMap k (TopTriple.totalToOuter.app (prodOpenTriple A B))
      = cubicalCrossProductRelLeft k (TopPair.ofSubset A) (TopPair.ofSubset B).snd ≫
        (TopPair.cubicalChainComplexMap k
            (topPairProdRightMap (𝟙 (TopPair.ofSubset A)) (TopPair.ofSubset B).map) ≫
          TopPair.cubicalChainComplexMap k (prodRightIsoTotalPair A B).hom) ≫
        TopPair.cubicalChainComplexMap k (TopTriple.totalToOuter.app (prodOpenTriple A B)) := by
        simp only [← Category.assoc, hcomm]
    _ = cubicalCrossProductRelLeft k (TopPair.ofSubset A) (TopPair.ofSubset B).snd ≫
        TopPair.cubicalChainComplexMap k (prodRightToInnerPair A B) ≫
        (TopPair.cubicalChainComplexMap k (TopTriple.innerToTotal.app (prodOpenTriple A B)) ≫
          TopPair.cubicalChainComplexMap k (TopTriple.totalToOuter.app (prodOpenTriple A B))) := by
        rw [← TopPair.cubicalChainComplexMap_comp, hsq, TopPair.cubicalChainComplexMap_comp,
          Category.assoc]
    _ = 0 := by rw [hzero, Limits.comp_zero, Limits.comp_zero]

/-- **Two-pair relative cubical cross product**
`N(X, A) ⊗ N(Y, B) ⟶ N(X × Y, A × Y ∪ X × B)`. -/
def cubicalCrossProductRelPair (k : Type) [CommRing k]
    {X Y : TopCat.{0}} (A : Set X) (B : Set Y) :
    (TopPair.ofSubset A).cubicalChainComplex k ⊗ (TopPair.ofSubset B).cubicalChainComplex k ⟶
      (prodOpenPair A B).cubicalChainComplex k :=
  have hS := shortExact_tensorLeft_relPair k (TopPair.ofSubset A) (TopPair.ofSubset B)
  have := hS.epi_g
  hS.exact.gIsCokernel.desc (CokernelCofork.ofπ _
    (cubicalCrossProductRelPair_cokernel_condition k A B))

/-- Characterization of `cubicalCrossProductRelPair` on `N(X, A) ⊗ N(Y)`. -/
private lemma whiskerLeft_π_cubicalCrossProductRelPair (k : Type) [CommRing k]
    {X Y : TopCat.{0}} (A : Set X) (B : Set Y) :
    ((TopPair.ofSubset A).cubicalChainComplex k ◁
        cokernel.π ((normalizedCubicalChainComplex k).map (TopPair.ofSubset B).map)) ≫
      cubicalCrossProductRelPair k A B =
    cubicalCrossProductRelLeft k (TopPair.ofSubset A) (TopPair.ofSubset B).fst ≫
      TopPair.cubicalChainComplexMap k (prodRightIsoTotalPair A B).hom ≫
      TopPair.cubicalChainComplexMap k
        (TopTriple.totalToOuter.app (prodOpenTriple A B)) :=
  have hS := shortExact_tensorLeft_relPair k (TopPair.ofSubset A) (TopPair.ofSubset B)
  have := hS.epi_g
  hS.exact.gIsCokernel.fac _ WalkingParallelPair.one

/-- Naturality of the two-pair relative cubical cross product under maps of pairs. -/
@[reassoc]
theorem cubicalCrossProductRelPair_naturality (k : Type) [CommRing k]
    {X Y X' Y' : TopCat.{0}} {A : Set X} {B : Set Y} {A' : Set X'} {B' : Set Y'}
    (f : X ⟶ X') (g : Y ⟶ Y') (hf : Set.MapsTo f A A') (hg : Set.MapsTo g B B') :
    (TopPair.cubicalChainComplexMap k (TopPair.ofSubsetMap f hf) ⊗ₘ
        TopPair.cubicalChainComplexMap k (TopPair.ofSubsetMap g hg)) ≫
      cubicalCrossProductRelPair k A' B' =
    cubicalCrossProductRelPair k A B ≫
      TopPair.cubicalChainComplexMap k (prodOpenPairMap f g hf hg) := by
  have hS := shortExact_tensorLeft_relPair k (TopPair.ofSubset A) (TopPair.ofSubset B)
  have : Epi ((TopPair.ofSubset A).cubicalChainComplex k ◁
      cokernel.π ((normalizedCubicalChainComplex k).map (TopPair.ofSubset B).map)) := hS.epi_g
  refine (cancel_epi ((TopPair.ofSubset A).cubicalChainComplex k ◁
      cokernel.π ((normalizedCubicalChainComplex k).map (TopPair.ofSubset B).map))).1 ?_
  have h₁ : ((TopPair.ofSubset A).cubicalChainComplex k ◁
        cokernel.π ((normalizedCubicalChainComplex k).map (TopPair.ofSubset B).map)) ≫
      (TopPair.cubicalChainComplexMap k (TopPair.ofSubsetMap f hf) ⊗ₘ
        TopPair.cubicalChainComplexMap k (TopPair.ofSubsetMap g hg)) =
      (TopPair.cubicalChainComplexMap k (TopPair.ofSubsetMap f hf) ⊗ₘ
        (normalizedCubicalChainComplex k).map (TopPair.Hom.fst (TopPair.ofSubsetMap g hg))) ≫
      ((TopPair.ofSubset A').cubicalChainComplex k ◁
        cokernel.π ((normalizedCubicalChainComplex k).map (TopPair.ofSubset B').map)) := by
    rw [whiskerLeft_comp_tensorHom, TopPair.π_cubicalChainComplexMap,
      ← tensorHom_comp_whiskerLeft]
  let m : TopTriple.outerPair.obj (prodOpenTriple A B) ⟶
      TopTriple.outerPair.obj (prodOpenTriple A' B') := prodOpenPairMap f g hf hg
  have hpair_comm :
      topPairProdRightMap (TopPair.ofSubsetMap f hf)
          (TopPair.Hom.fst (TopPair.ofSubsetMap g hg)) ≫
        (prodRightIsoTotalPair A' B').hom ≫
        TopTriple.totalToOuter.app (prodOpenTriple A' B') =
      (prodRightIsoTotalPair A B).hom ≫
        TopTriple.totalToOuter.app (prodOpenTriple A B) ≫ m :=
    TopPair.hom_ext_of_fst _ (by
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]
      simp only [m, prodRightIsoTotalPair, prodRightToTotalPair, prodOpenPairMap,
        topPairProdRightMap, TopTriple.totalToOuter_app_fst, TopPair.ofSubsetMap_fst, asIso_hom]
      ext p
      rfl)
  have hnat := cubicalCrossProductRelLeft_naturality k (TopPair.ofSubsetMap f hf)
    (TopPair.Hom.fst (TopPair.ofSubsetMap g hg))
  have hL := whiskerLeft_π_cubicalCrossProductRelPair k A B
  have hR := whiskerLeft_π_cubicalCrossProductRelPair k A' B'
  have hs1 :
      ((TopPair.ofSubset A).cubicalChainComplex k ◁
          cokernel.π ((normalizedCubicalChainComplex k).map (TopPair.ofSubset B).map)) ≫
        (TopPair.cubicalChainComplexMap k (TopPair.ofSubsetMap f hf) ⊗ₘ
          TopPair.cubicalChainComplexMap k (TopPair.ofSubsetMap g hg)) ≫
        cubicalCrossProductRelPair k A' B' =
      (TopPair.cubicalChainComplexMap k (TopPair.ofSubsetMap f hf) ⊗ₘ
          (normalizedCubicalChainComplex k).map (TopPair.Hom.fst (TopPair.ofSubsetMap g hg))) ≫
        cubicalCrossProductRelLeft k (TopPair.ofSubset A') (TopPair.ofSubset B').fst ≫
        TopPair.cubicalChainComplexMap k (prodRightIsoTotalPair A' B').hom ≫
        TopPair.cubicalChainComplexMap k (TopTriple.totalToOuter.app (prodOpenTriple A' B')) := by
    rw [← Category.assoc, h₁, Category.assoc, hR]; rfl
  have hs2 :
      (TopPair.cubicalChainComplexMap k (TopPair.ofSubsetMap f hf) ⊗ₘ
          (normalizedCubicalChainComplex k).map (TopPair.Hom.fst (TopPair.ofSubsetMap g hg))) ≫
        cubicalCrossProductRelLeft k (TopPair.ofSubset A') (TopPair.ofSubset B').fst ≫
        TopPair.cubicalChainComplexMap k (prodRightIsoTotalPair A' B').hom ≫
        TopPair.cubicalChainComplexMap k (TopTriple.totalToOuter.app (prodOpenTriple A' B')) =
      cubicalCrossProductRelLeft k (TopPair.ofSubset A) (TopPair.ofSubset B).fst ≫
        TopPair.cubicalChainComplexMap k
          (topPairProdRightMap (TopPair.ofSubsetMap f hf)
              (TopPair.Hom.fst (TopPair.ofSubsetMap g hg)) ≫
            (prodRightIsoTotalPair A' B').hom ≫
            TopTriple.totalToOuter.app (prodOpenTriple A' B')) := by
    rw [← Category.assoc, hnat, Category.assoc, ← TopPair.cubicalChainComplexMap_comp,
      ← TopPair.cubicalChainComplexMap_comp]
  have hs3 :
      cubicalCrossProductRelLeft k (TopPair.ofSubset A) (TopPair.ofSubset B).fst ≫
        TopPair.cubicalChainComplexMap k
          (topPairProdRightMap (TopPair.ofSubsetMap f hf)
              (TopPair.Hom.fst (TopPair.ofSubsetMap g hg)) ≫
            (prodRightIsoTotalPair A' B').hom ≫
            TopTriple.totalToOuter.app (prodOpenTriple A' B')) =
      ((TopPair.ofSubset A).cubicalChainComplex k ◁
          cokernel.π ((normalizedCubicalChainComplex k).map (TopPair.ofSubset B).map)) ≫
        cubicalCrossProductRelPair k A B ≫
        TopPair.cubicalChainComplexMap k m := by
    rw [hpair_comm, TopPair.cubicalChainComplexMap_comp, TopPair.cubicalChainComplexMap_comp,
      ← Category.assoc, ← Category.assoc, Category.assoc (cubicalCrossProductRelLeft _ _ _),
      ← hL]
    exact Category.assoc _ _ _
  exact hs1.trans (hs2.trans hs3)

/-- **Two-pair relative cubical Eilenberg–Zilber**: for open subspaces `A ⊆ X` and `B ⊆ Y`,
`N(X, A) ⊗ N(Y, B) ⟶ N(X × Y, A × Y ∪ X × B)` is a quasi-isomorphism. -/
theorem quasiIso_cubicalCrossProductRelPair (k : Type) [CommRing k]
    {X Y : TopCat.{0}} {A : Set X} {B : Set Y} (hA : IsOpen A) (hB : IsOpen B) :
    QuasiIso (cubicalCrossProductRelPair k A B) := by
  have hS₁ := shortExact_tensorLeft_relPair k (TopPair.ofSubset A) (TopPair.ofSubset B)
  have hS₂ := shortExact_topTriple_cubicalChainComplex k (prodOpenTriple A B)
  let φ : tensorLeftShortComplex ((TopPair.ofSubset A).cubicalChainComplex k)
      ((TopPair.ofSubset B).cubicalChainComplexShortComplex k) ⟶
      ShortComplex.mk
        (TopPair.cubicalChainComplexMap k (TopTriple.innerToTotal.app (prodOpenTriple A B)))
        (TopPair.cubicalChainComplexMap k (TopTriple.totalToOuter.app (prodOpenTriple A B)))
        (cubicalChainComplexMap_innerToTotal_comp_totalToOuter k (prodOpenTriple A B)) :=
    { τ₁ := cubicalCrossProductRelLeft k (TopPair.ofSubset A) (TopPair.ofSubset B).snd ≫
          TopPair.cubicalChainComplexMap k (prodRightToInnerPair A B)
      τ₂ := cubicalCrossProductRelLeft k (TopPair.ofSubset A) (TopPair.ofSubset B).fst ≫
          TopPair.cubicalChainComplexMap k (prodRightIsoTotalPair A B).hom
      τ₃ := cubicalCrossProductRelPair k A B
      comm₁₂ := by
        have hnat := cubicalCrossProductRelLeft_naturality k (𝟙 (TopPair.ofSubset A))
          (TopPair.ofSubset B).map
        rw [TopPair.cubicalChainComplexMap_id] at hnat
        have hsq :
            topPairProdRightMap (𝟙 (TopPair.ofSubset A)) (TopPair.ofSubset B).map ≫
              (prodRightIsoTotalPair A B).hom =
            prodRightToInnerPair A B ≫ TopTriple.innerToTotal.app (prodOpenTriple A B) :=
          TopPair.hom_ext_of_fst _ (by ext p; rfl)
        dsimp only [tensorLeftShortComplex, TopPair.cubicalChainComplexShortComplex]
        rw [Category.assoc, ← TopPair.cubicalChainComplexMap_comp, ← hsq,
          TopPair.cubicalChainComplexMap_comp, ← Category.assoc, ← hnat, Category.assoc]
        rfl
      comm₂₃ := by
        dsimp only [tensorLeftShortComplex, TopPair.cubicalChainComplexShortComplex]
        rw [Category.assoc]
        exact (whiskerLeft_π_cubicalCrossProductRelPair k A B).symm }
  have hq₁ : QuasiIso φ.τ₁ := by
    have := quasiIso_prodRightToInnerPair k hA hB
    exact quasiIso_comp _ _
  have hq₂ : QuasiIso φ.τ₂ := by
    have : IsIso (TopPair.cubicalChainComplexMap k (prodRightIsoTotalPair A B).hom) :=
      ⟨TopPair.cubicalChainComplexMap k (prodRightIsoTotalPair A B).inv,
        by rw [← TopPair.cubicalChainComplexMap_comp, (prodRightIsoTotalPair A B).hom_inv_id,
          TopPair.cubicalChainComplexMap_id],
        by rw [← TopPair.cubicalChainComplexMap_comp, (prodRightIsoTotalPair A B).inv_hom_id,
          TopPair.cubicalChainComplexMap_id]⟩
    exact quasiIso_comp _ _
  exact HomologySequence.quasiIso_τ₃ φ hS₁ hS₂ hq₁ hq₂

/-- **Two-pair relative singular Künneth isomorphism over `ℚ`** for open subspaces `A ⊆ X`
and `B ⊆ Y`:
`⨁_{p+q=n} H_p(X, A; ℚ) ⊗_ℚ H_q(Y, B; ℚ) ≅ H_n(X × Y, A × Y ∪ X × B; ℚ)`. -/
def singularHomologyKunnethRelPair {X Y : TopCat.{0}} {A : Set X} {B : Set Y}
    (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    GradedObject.Monoidal.tensorObj
        (fun p ↦ (TopPair.ofSubset A).singularHomology (ModuleCat.of ℚ ℚ) p)
        (fun q ↦ (TopPair.ofSubset B).singularHomology (ModuleCat.of ℚ ℚ) q) n ≅
      (prodOpenPair A B).singularHomology (ModuleCat.of ℚ ℚ) n :=
  have := quasiIso_cubicalCrossProductRelPair ℚ hA hB
  let eTensorN :
      GradedObject.Monoidal.tensorObj
          (fun p ↦ (TopPair.ofSubset A).singularHomology (ModuleCat.of ℚ ℚ) p)
          (fun q ↦ (TopPair.ofSubset B).singularHomology (ModuleCat.of ℚ ℚ) q) n ≅
        GradedObject.Monoidal.tensorObj
          (fun p ↦ homology ((TopPair.ofSubset A).cubicalChainComplex ℚ) p)
          (fun q ↦ homology ((TopPair.ofSubset B).cubicalChainComplex ℚ) q) n :=
    { hom := GradedObject.Monoidal.tensorHom
        (fun p ↦ (TopPair.singularCubicalHomologyIso ℚ (TopPair.ofSubset A) p).hom)
        (fun q ↦ (TopPair.singularCubicalHomologyIso ℚ (TopPair.ofSubset B) q).hom) n
      inv := GradedObject.Monoidal.tensorHom
        (fun p ↦ (TopPair.singularCubicalHomologyIso ℚ (TopPair.ofSubset A) p).inv)
        (fun q ↦ (TopPair.singularCubicalHomologyIso ℚ (TopPair.ofSubset B) q).inv) n
      hom_inv_id := by
        refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
        simp only [GradedObject.Monoidal.ι_tensorHom_assoc, GradedObject.Monoidal.ι_tensorHom,
          Category.comp_id]
        rw [← Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
          tensorHom_id, id_whiskerRight, Category.id_comp]
      inv_hom_id := by
        refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
        simp only [GradedObject.Monoidal.ι_tensorHom_assoc, GradedObject.Monoidal.ι_tensorHom,
          Category.comp_id]
        rw [← Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id,
          tensorHom_id, id_whiskerRight, Category.id_comp] }
  have : IsIso (homologyKunneth ((TopPair.ofSubset A).cubicalChainComplex ℚ)
      ((TopPair.ofSubset B).cubicalChainComplex ℚ) n) :=
    isIso_homologyKunneth_of_isSplitMono_of_isSplitEpi _ _ n
  eTensorN ≪≫
    asIso (homologyKunneth ((TopPair.ofSubset A).cubicalChainComplex ℚ)
      ((TopPair.ofSubset B).cubicalChainComplex ℚ) n) ≪≫
    asIso (homologyMap (cubicalCrossProductRelPair ℚ A B) n) ≪≫
    (TopPair.singularCubicalHomologyIso ℚ (prodOpenPair A B) n).symm

/-- Naturality of the two-pair relative singular Künneth isomorphism over `ℚ`. -/
@[reassoc]
theorem singularHomologyKunnethRelPair_hom_naturality {X Y X' Y' : TopCat.{0}}
    {A : Set X} {B : Set Y} {A' : Set X'} {B' : Set Y'}
    (hA : IsOpen A) (hB : IsOpen B) (hA' : IsOpen A') (hB' : IsOpen B')
    (f : X ⟶ X') (g : Y ⟶ Y') (hf : Set.MapsTo f A A') (hg : Set.MapsTo g B B') (n : ℕ) :
    GradedObject.Monoidal.tensorHom
        (fun p ↦ (TopPair.ofSubset A).singularHomologyMap (TopPair.ofSubsetMap f hf)
          (ModuleCat.of ℚ ℚ) p)
        (fun q ↦ (TopPair.ofSubset B).singularHomologyMap (TopPair.ofSubsetMap g hg)
          (ModuleCat.of ℚ ℚ) q) n ≫
      (singularHomologyKunnethRelPair hA' hB' n).hom =
    (singularHomologyKunnethRelPair hA hB n).hom ≫
      (prodOpenPair A B).singularHomologyMap (prodOpenPairMap f g hf hg)
        (ModuleCat.of ℚ ℚ) n := by
  have hcomp_iso :
      GradedObject.Monoidal.tensorHom
          (fun p ↦ (TopPair.ofSubset A).singularHomologyMap (TopPair.ofSubsetMap f hf)
            (ModuleCat.of ℚ ℚ) p)
          (fun q ↦ (TopPair.ofSubset B).singularHomologyMap (TopPair.ofSubsetMap g hg)
            (ModuleCat.of ℚ ℚ) q) n ≫
        GradedObject.Monoidal.tensorHom
          (fun p ↦ (TopPair.singularCubicalHomologyIso ℚ (TopPair.ofSubset A') p).hom)
          (fun q ↦ (TopPair.singularCubicalHomologyIso ℚ (TopPair.ofSubset B') q).hom) n =
      GradedObject.Monoidal.tensorHom
          (fun p ↦ (TopPair.singularCubicalHomologyIso ℚ (TopPair.ofSubset A) p).hom)
          (fun q ↦ (TopPair.singularCubicalHomologyIso ℚ (TopPair.ofSubset B) q).hom) n ≫
        GradedObject.Monoidal.tensorHom
          (fun p ↦ homologyMap (TopPair.cubicalChainComplexMap ℚ (TopPair.ofSubsetMap f hf)) p)
          (fun q ↦ homologyMap (TopPair.cubicalChainComplexMap ℚ (TopPair.ofSubsetMap g hg)) q)
          n := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
    simp only [GradedObject.Monoidal.ι_tensorHom_assoc, GradedObject.Monoidal.ι_tensorHom]
    rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      TopPair.singularCubicalHomologyIso_hom_naturality,
      TopPair.singularCubicalHomologyIso_hom_naturality]
  have hcross :
      homologyMap (HomologicalComplex.tensorHom
          (TopPair.cubicalChainComplexMap ℚ (TopPair.ofSubsetMap f hf))
          (TopPair.cubicalChainComplexMap ℚ (TopPair.ofSubsetMap g hg))) n ≫
        homologyMap (cubicalCrossProductRelPair ℚ A' B') n =
      homologyMap (cubicalCrossProductRelPair ℚ A B) n ≫
        homologyMap (TopPair.cubicalChainComplexMap ℚ (prodOpenPairMap f g hf hg)) n := by
    have h := congrArg (homologyMap · n) (cubicalCrossProductRelPair_naturality ℚ f g hf hg)
    simp only [homologyMap_comp, HomologicalComplex.tensorHom_eq_mapBifunctorMap] at h
    exact h
  have hkunn := homologyKunneth_naturality
    (TopPair.cubicalChainComplexMap ℚ (TopPair.ofSubsetMap f hf))
    (TopPair.cubicalChainComplexMap ℚ (TopPair.ofSubsetMap g hg)) n
  have hinv := TopPair.singularCubicalHomologyIso_inv_naturality ℚ (prodOpenPairMap f g hf hg) n
  dsimp only [singularHomologyKunnethRelPair, Iso.trans_hom, asIso_hom, Iso.symm_hom]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hcomp_iso, Category.assoc,
    Category.assoc, Category.assoc, reassoc_of% hkunn, reassoc_of% hcross, hinv]
  simp only [Category.assoc]

end RelPairKunneth

/-! ### 3. Algebraic Künneth concentration over `ℚ` -/

section KunnethAlgebra

/-- Every nonzero vector in a `ℚ`-vector space admits a `ℚ`-linear functional taking value `1`
on it. -/
private lemma exists_linearMap_rat_eq_one {V : Type*} [AddCommGroup V] [Module ℚ V]
    {v : V} (hv : v ≠ 0) : ∃ φ : V →ₗ[ℚ] ℚ, φ v = 1 := by
  let b := Module.Basis.ofVectorSpace ℚ V
  have hrepr : b.repr v ≠ 0 := fun h0 ↦ hv (b.repr.injective (h0.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrepr
  refine ⟨(b.repr v i)⁻¹ • b.coord i, ?_⟩
  simp [inv_mul_cancel₀ hi]

/-- Every summand inclusion into a graded tensor product over `ℕ` is a split monomorphism. -/
private lemma isSplitMono_ιTensorObj (V W : GradedObject ℕ (ModuleCat.{0} ℚ))
    (p q n : ℕ) (h : p + q = n) :
    IsSplitMono (GradedObject.Monoidal.ιTensorObj V W p q n h) := by
  refine IsSplitMono.mk' ⟨GradedObject.Monoidal.tensorObjDesc fun p' q' _ ↦
    if hpq : p' = p ∧ q' = q then
      eqToHom (by rcases hpq with ⟨rfl, rfl⟩; rfl)
    else 0, ?_⟩
  simp

/-- If `V_p ⊗ W_q` is zero, then either `V_p` is zero or `W_q` is zero (over `ℚ`). -/
private lemma isZero_or_isZero_of_isZero_tensor {V W : ModuleCat.{0} ℚ}
    (h : IsZero (V ⊗ W)) : IsZero V ∨ IsZero W := by
  by_contra hne
  push Not at hne
  obtain ⟨hV, hW⟩ := hne
  have hVnontriv : Nontrivial V := by
    rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial] at hV
    exact hV
  have hWnontriv : Nontrivial W := by
    rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial] at hW
    exact hW
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨φ, hφ⟩ := exists_linearMap_rat_eq_one hv
  obtain ⟨ψ, hψ⟩ := exists_linearMap_rat_eq_one hw
  let bil : V →ₗ[ℚ] W →ₗ[ℚ] ℚ := LinearMap.mk₂ ℚ (fun a b ↦ φ a * ψ b)
    (fun a₁ a₂ b ↦ by simp [add_mul]) (fun r a b ↦ by simp [mul_assoc])
    (fun a b₁ b₂ ↦ by simp [mul_add]) (fun r a b ↦ by simp [mul_left_comm])
  let eval : TensorProduct ℚ V W →ₗ[ℚ] ℚ := TensorProduct.lift bil
  have hzero : (v ⊗ₜ[ℚ] w : (V ⊗ W : ModuleCat.{0} ℚ)) = 0 :=
    (ModuleCat.subsingleton_of_isZero h).elim _ _
  have h1 : eval (v ⊗ₜ[ℚ] w) = 1 := by
    simp [eval, bil, hφ, hψ]
  have h0 : eval (v ⊗ₜ[ℚ] w) = 0 := by
    change eval (v ⊗ₜ[ℚ] w : (V ⊗ W : ModuleCat.{0} ℚ)) = 0
    rw [hzero, map_zero]
  exact one_ne_zero (h1.symm.trans h0)

/-- When `W` is concentrated in degree `d_s`, the summand inclusion
`V d_u ⊗ W d_s ⟶ (V ⊗ W)_n` (`d_u + d_s = n`) is an isomorphism. -/
@[expose]
def tensorObjConcentratedIso (V W : GradedObject ℕ (ModuleCat.{0} ℚ))
    {d_u d_s n : ℕ} (h : d_u + d_s = n) (hW : ∀ q ≠ d_s, IsZero (W q)) :
    V d_u ⊗ W d_s ≅ GradedObject.Monoidal.tensorObj V W n where
  hom := GradedObject.Monoidal.ιTensorObj V W d_u d_s n h
  inv := GradedObject.Monoidal.tensorObjDesc fun p q hpq ↦
    if hq : q = d_s then eqToHom (by have hp : p = d_u := (by omega); rw [hp, hq])
    else 0
  hom_inv_id := by simp
  inv_hom_id := by
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
    by_cases hq : q = d_s
    · subst hq
      have hp : p = d_u := by omega
      subst hp
      simp
    · exact ((MonoidalCategory.tensorLeft (V p)).map_isZero (hW q hq)).eq_of_src _ _

@[simp]
lemma tensorObjConcentratedIso_hom (V W : GradedObject ℕ (ModuleCat.{0} ℚ))
    {d_u d_s n : ℕ} (h : d_u + d_s = n) (hW : ∀ q ≠ d_s, IsZero (W q)) :
    (tensorObjConcentratedIso V W h hW).hom = GradedObject.Monoidal.ιTensorObj V W d_u d_s n h :=
  rfl

/-- If `V ⊗ W` vanishes outside degree `n` and is 1-dimensional in degree `n`, then `V` and `W`
are each concentrated in unique degrees `d_u, d_s` with `d_u + d_s = n` and are 1-dimensional
there. -/
theorem existsUnique_dims_of_kunneth_concentrated
    (V W : GradedObject ℕ (ModuleCat.{0} ℚ)) (n : ℕ)
    (hzero : ∀ k ≠ n, IsZero (GradedObject.Monoidal.tensorObj V W k))
    (hone : Module.finrank ℚ (GradedObject.Monoidal.tensorObj V W n : ModuleCat.{0} ℚ) = 1) :
    ∃ d_u d_s : ℕ, d_u + d_s = n ∧
      Module.finrank ℚ (V d_u) = 1 ∧ Module.finrank ℚ (W d_s) = 1 ∧
      (∀ p ≠ d_u, IsZero (V p)) ∧ (∀ q ≠ d_s, IsZero (W q)) := by
  have hne_n : ¬ IsZero (GradedObject.Monoidal.tensorObj V W n) := by
    intro hz
    have hsub := ModuleCat.subsingleton_of_isZero hz
    have h0 : Module.finrank ℚ (GradedObject.Monoidal.tensorObj V W n : ModuleCat.{0} ℚ) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  have hex : ∃ p q : ℕ, p + q = n ∧ ¬ IsZero (V p ⊗ W q) := by
    by_contra hall
    push Not at hall
    apply hne_n
    rw [IsZero.iff_id_eq_zero]
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
    exact (hall p q hpq).eq_of_src _ _
  obtain ⟨d_u, d_s, hsum, hne_tens⟩ := hex
  have hVu : ¬ IsZero (V d_u) := fun h ↦
    hne_tens ((MonoidalCategory.tensorRight (W d_s)).map_isZero h)
  have hWs : ¬ IsZero (W d_s) := fun h ↦
    hne_tens ((MonoidalCategory.tensorLeft (V d_u)).map_isZero h)
  have hV_zero : ∀ p ≠ d_u, IsZero (V p) := fun p hp ↦ by
    have hk : p + d_s ≠ n := by omega
    have hz := hzero (p + d_s) hk
    have := isSplitMono_ιTensorObj V W p d_s (p + d_s) rfl
    have ht0 : IsZero (V p ⊗ W d_s) := by
      rw [IsZero.iff_id_eq_zero]
      have h0 : GradedObject.Monoidal.ιTensorObj V W p d_s (p + d_s) rfl = 0 :=
        hz.eq_of_tgt _ 0
      calc 𝟙 (V p ⊗ W d_s)
          = GradedObject.Monoidal.ιTensorObj V W p d_s (p + d_s) rfl ≫
              retraction (GradedObject.Monoidal.ιTensorObj V W p d_s (p + d_s) rfl) :=
            (IsSplitMono.id _).symm
        _ = 0 ≫ retraction _ := congrArg (· ≫ _) h0
        _ = 0 := zero_comp
    exact (isZero_or_isZero_of_isZero_tensor ht0).resolve_right hWs
  have hW_zero : ∀ q ≠ d_s, IsZero (W q) := fun q hq ↦ by
    have hk : d_u + q ≠ n := by omega
    have hz := hzero (d_u + q) hk
    have := isSplitMono_ιTensorObj V W d_u q (d_u + q) rfl
    have ht0 : IsZero (V d_u ⊗ W q) := by
      rw [IsZero.iff_id_eq_zero]
      have h0 : GradedObject.Monoidal.ιTensorObj V W d_u q (d_u + q) rfl = 0 :=
        hz.eq_of_tgt _ 0
      calc 𝟙 (V d_u ⊗ W q)
          = GradedObject.Monoidal.ιTensorObj V W d_u q (d_u + q) rfl ≫
              retraction (GradedObject.Monoidal.ιTensorObj V W d_u q (d_u + q) rfl) :=
            (IsSplitMono.id _).symm
        _ = 0 ≫ retraction _ := congrArg (· ≫ _) h0
        _ = 0 := zero_comp
    exact (isZero_or_isZero_of_isZero_tensor ht0).resolve_left hVu
  have hiso := tensorObjConcentratedIso V W hsum hW_zero
  have hfin_tens : Module.finrank ℚ (TensorProduct ℚ (V d_u) (W d_s)) = 1 := by
    have heq : Module.finrank ℚ (V d_u ⊗ W d_s : ModuleCat.{0} ℚ) =
        Module.finrank ℚ (GradedObject.Monoidal.tensorObj V W n : ModuleCat.{0} ℚ) :=
      LinearEquiv.finrank_eq hiso.toLinearEquiv
    exact heq.trans hone
  -- Both `V d_u` and `W d_s` are finite-dimensional of dimension 1.
  have hfin_V_W : Module.Finite ℚ (V d_u) ∧ Module.Finite ℚ (W d_s) := by
    have hVnontriv : Nontrivial (V d_u) := by
      rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial] at hVu
      exact hVu
    have hWnontriv : Nontrivial (W d_s) := by
      rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial] at hWs
      exact hWs
    have hfinT : Module.Finite ℚ (TensorProduct ℚ (V d_u) (W d_s)) :=
      Module.finite_of_finrank_pos (by omega)
    obtain ⟨w, hw⟩ := exists_ne (0 : W d_s)
    obtain ⟨ψ, hψ⟩ := exists_linearMap_rat_eq_one hw
    have hinjV : Function.Injective (TensorProduct.mk ℚ (V d_u) (W d_s) |>.flip w) := by
      intro a b hab
      have h1 := congrArg (TensorProduct.lift (LinearMap.mk₂ ℚ
        (fun (x : V d_u) (y : W d_s) ↦ ψ y • x)
        (fun x₁ x₂ y ↦ smul_add (ψ y) x₁ x₂)
        (fun r x y ↦ smul_comm (ψ y) r x)
        (fun x y₁ y₂ ↦ by rw [map_add, add_smul])
        (fun r x y ↦ by rw [map_smul, smul_eq_mul, mul_smul]))) hab
      simpa [hψ] using h1
    obtain ⟨v, hv⟩ := exists_ne (0 : V d_u)
    obtain ⟨φ, hφ⟩ := exists_linearMap_rat_eq_one hv
    have hinjW : Function.Injective (TensorProduct.mk ℚ (V d_u) (W d_s) v) := by
      intro a b hab
      have h1 := congrArg (TensorProduct.lift (LinearMap.mk₂ ℚ
        (fun (x : V d_u) (y : W d_s) ↦ φ x • y)
        (fun x₁ x₂ y ↦ by rw [map_add, add_smul])
        (fun r x y ↦ by rw [map_smul, smul_eq_mul, mul_smul])
        (fun x y₁ y₂ ↦ smul_add (φ x) y₁ y₂)
        (fun r x y ↦ smul_comm (φ x) r y))) hab
      simpa [hφ] using h1
    exact ⟨Module.Finite.of_injective _ hinjV, Module.Finite.of_injective _ hinjW⟩
  have hmul : Module.finrank ℚ (V d_u) * Module.finrank ℚ (W d_s) = 1 := by
    rw [← Module.finrank_tensorProduct]
    exact hfin_tens
  exact ⟨d_u, d_s, hsum, (mul_eq_one.mp hmul).1, (mul_eq_one.mp hmul).2,
    hV_zero, hW_zero⟩

/-- Every 1-dimensional `ℚ`-vector space is isomorphic to `𝟙_ (ModuleCat.{0} ℚ)`. -/
def isoRatOfFinrankOne {W : ModuleCat.{0} ℚ} (hW : Module.finrank ℚ W = 1) :
    W ≅ 𝟙_ (ModuleCat.{0} ℚ) :=
  have : Module.Finite ℚ W := Module.finite_of_finrank_pos (by omega)
  let e : W ≃ₗ[ℚ] (Fin 1 → ℚ) := (Module.finBasisOfFinrankEq ℚ W hW).equivFun
  let e1 : (Fin 1 → ℚ) ≃ₗ[ℚ] ℚ := LinearEquiv.funUnique (Fin 1) ℚ ℚ
  (e.trans e1).toModuleIso

lemma isoRatOfFinrankOne_hom_inv_id {W : ModuleCat.{0} ℚ} (hW : Module.finrank ℚ W = 1) :
    (isoRatOfFinrankOne hW).hom ≫ (isoRatOfFinrankOne hW).inv = 𝟙 W :=
  (isoRatOfFinrankOne hW).hom_inv_id

/-- Tensoring on the right with a 1-dimensional `ℚ`-vector space reflects isomorphisms. -/
theorem isIso_of_isIso_whiskerRight_finrank_one {V₁ V₂ W : ModuleCat.{0} ℚ}
    (hW : Module.finrank ℚ W = 1) (f : V₁ ⟶ V₂) (hf : IsIso (f ▷ W)) : IsIso f := by
  let e := isoRatOfFinrankOne hW
  have h1 :
      f = (ρ_ V₁).inv ≫ (V₁ ◁ e.inv) ≫ (f ▷ W) ≫
        (V₂ ◁ e.hom) ≫ (ρ_ V₂).hom := by
    rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, e.inv_hom_id, whiskerLeft_id,
      Category.id_comp, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h1]; infer_instance

/-- Every endomorphism of a 1-dimensional `ℚ`-vector space is scalar multiplication by a
unique rational number. -/
theorem existsUnique_scalar_of_finrank_one {V : ModuleCat.{0} ℚ} (hV : Module.finrank ℚ V = 1)
    (φ : V ⟶ V) : ∃! c : ℚ, φ = c • 𝟙 V := by
  let e := isoRatOfFinrankOne hV
  let ψ : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) := e.inv ≫ φ ≫ e.hom
  let c : ℚ := ψ (1 : ℚ)
  have hψ : ψ = c • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : ℚ) ↦ ?_)
    change ψ x = c * x
    conv_lhs => rw [show x = x • (1 : ℚ) by simp]
    rw [map_smul, smul_eq_mul, mul_comm]
  have hφ : φ = c • 𝟙 V := by
    calc φ = e.hom ≫ ψ ≫ e.inv := by simp [ψ]
      _ = c • 𝟙 V := by rw [hψ]; simp
  refine ⟨c, hφ, fun c' hc' ↦ ?_⟩
  have h2 : e.inv ≫ (c' • 𝟙 V) ≫ e.hom = e.inv ≫ (c • 𝟙 V) ≫ e.hom := by
    rw [← hc', ← hφ]
  have h3 : c' • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) = c • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
    simpa using h2
  simpa using ConcreteCategory.congr_hom h3 (1 : ℚ)

/-- If `W` is 1-dimensional over `ℚ`, then `φ : V ⟶ V` is `c • 𝟙 V` iff
`φ ▷ W = c • 𝟙 (V ⊗ W)`. -/
theorem eq_smul_id_iff_whiskerRight {V W : ModuleCat.{0} ℚ} (hW : Module.finrank ℚ W = 1)
    (φ : V ⟶ V) (c : ℚ) :
    φ = c • 𝟙 V ↔ φ ▷ W = c • 𝟙 (V ⊗ W) := by
  refine ⟨by rintro rfl; simp, fun h ↦ ?_⟩
  let e := isoRatOfFinrankOne hW
  calc φ = (ρ_ V).inv ≫ (V ◁ e.inv) ≫ (φ ▷ W) ≫ (V ◁ e.hom) ≫ (ρ_ V).hom := by
        rw [whisker_exchange_assoc, ← whiskerLeft_comp_assoc, e.inv_hom_id, whiskerLeft_id,
          Category.id_comp, ← rightUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
    _ = c • ((ρ_ V).inv ≫ (V ◁ e.inv) ≫ 𝟙 (V ⊗ W) ≫
          (V ◁ e.hom) ≫ (ρ_ V).hom) := by
        rw [h]; simp
    _ = c • 𝟙 V := by
        rw [Category.id_comp, ← whiskerLeft_comp_assoc, e.inv_hom_id, whiskerLeft_id,
          Category.id_comp, Iso.inv_hom_id]

end KunnethAlgebra

/-! ### 4. Integral-to-rational change of coefficients for local homology -/

section IntToRatLocalHomology

open Simplicial

/-- Extension of scalars `ModuleCat ℤ ⥤ ModuleCat ℚ` along `ℤ →+* ℚ`. -/
abbrev extendIntRat : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} ℚ :=
  ModuleCat.extendScalars (Int.castRingHom ℚ)

private instance : extendIntRat.Additive where
  map_add {X Y f g} := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    induction x using TensorProduct.inductionOn with
    | tmul q m => exact TensorProduct.tmul_add q (f m) (g m)
    | add x y ihx ihy =>
      let x' : extendIntRat.obj X := x
      let y' : extendIntRat.obj X := y
      change (extendIntRat.map (f + g)).hom (x' + y') =
        (extendIntRat.map f).hom (x' + y') + (extendIntRat.map g).hom (x' + y')
      rw [map_add, map_add, map_add]
      change (extendIntRat.map (f + g)).hom x + (extendIntRat.map (f + g)).hom y =
        ((extendIntRat.map f).hom x + (extendIntRat.map f).hom y) +
          ((extendIntRat.map g).hom x + (extendIntRat.map g).hom y)
      rw [ihx, ihy]
      change ((extendIntRat.map f).hom x + (extendIntRat.map g).hom x) +
          ((extendIntRat.map f).hom y + (extendIntRat.map g).hom y) = _
      abel

private lemma flat_intCastRingHom_rat : (Int.castRingHom ℚ).Flat := by
  rw [RingHom.Flat]
  change Module.Flat ℤ ℚ
  exact IsLocalization.flat ℚ (nonZeroDivisors ℤ)

private lemma preservesFiniteLimits_extendIntRat : PreservesFiniteLimits extendIntRat :=
  ModuleCat.preservesFiniteLimits_extendScalars_of_flat flat_intCastRingHom_rat

private lemma preservesHomology_extendIntRat : extendIntRat.PreservesHomology := by
  have h := (Functor.exact_tfae extendIntRat).out 4 3
  exact h.mp ⟨preservesFiniteLimits_extendIntRat, inferInstance⟩

/-- Component isomorphism `extendIntRat ((X.chainComplex R).X n) ≅ (X.chainComplex _).X n`. -/
private def ssetChainComplexExtendObjIso (R : ModuleCat.{0} ℤ) (X : SSet.{0}) (n : ℕ) :
    extendIntRat.obj ((X.chainComplex R).X n) ≅
      (X.chainComplex (extendIntRat.obj R)).X n :=
  let hc1 := isColimitOfPreserves extendIntRat (X.isColimitChainComplexXCofan R n)
  let hc2 := X.isColimitChainComplexXCofan (extendIntRat.obj R) n
  let cTo : Cocone (Discrete.functor (fun (_ : X _⦋n⦌) ↦ R) ⋙ extendIntRat) :=
    Cocone.mk ((X.chainComplex (extendIntRat.obj R)).X n)
      { app := fun ⟨x⟩ ↦ X.ιChainComplex (R := extendIntRat.obj R) x
        naturality := fun ⟨x⟩ ⟨y⟩ f ↦ by
          cases Discrete.eq_of_hom f
          simp }
  let hom : extendIntRat.obj ((X.chainComplex R).X n) ⟶
      (X.chainComplex (extendIntRat.obj R)).X n := hc1.desc cTo
  let inv : (X.chainComplex (extendIntRat.obj R)).X n ⟶
      extendIntRat.obj ((X.chainComplex R).X n) :=
    Cofan.IsColimit.desc hc2 fun x ↦ extendIntRat.map (X.ιChainComplex (R := R) x)
  have hfac1 : ∀ x : X _⦋n⦌,
      extendIntRat.map (X.ιChainComplex (R := R) x) ≫ hom =
        X.ιChainComplex (R := extendIntRat.obj R) x :=
    fun x ↦ hc1.fac cTo ⟨x⟩
  have hfac2 : ∀ x : X _⦋n⦌,
      X.ιChainComplex (R := extendIntRat.obj R) x ≫ inv =
        extendIntRat.map (X.ιChainComplex (R := R) x) :=
    fun x ↦ Cofan.IsColimit.fac hc2 _ x
  { hom := hom
    inv := inv
    hom_inv_id := hc1.hom_ext fun ⟨x⟩ ↦ by
      dsimp only [Functor.mapCocone_ι_app, SSet.chainComplexXCofan, Cofan.mk_ι_app]
      rw [← Category.assoc, hfac1, hfac2]
      exact (Category.comp_id _).symm
    inv_hom_id := X.chainComplex_hom_ext fun x ↦ by
      rw [← Category.assoc, hfac2, hfac1]
      exact (Category.comp_id _).symm }

private lemma ι_ssetChainComplexExtendObjIso_hom (R : ModuleCat.{0} ℤ) (X : SSet.{0})
    (n : ℕ) (x : X _⦋n⦌) :
    extendIntRat.map (X.ιChainComplex (R := R) x) ≫
        (ssetChainComplexExtendObjIso R X n).hom =
      X.ιChainComplex (R := extendIntRat.obj R) x :=
  (isColimitOfPreserves extendIntRat (X.isColimitChainComplexXCofan R n)).fac _ ⟨x⟩

/-- Natural isomorphism `extendIntRat (X.chainComplex R) ≅ X.chainComplex (extendIntRat R)` for
simplicial sets. -/
private def ssetChainComplexExtendIso (R : ModuleCat.{0} ℤ) (X : SSet.{0}) :
    (extendIntRat.mapHomologicalComplex (ComplexShape.down ℕ)).obj (X.chainComplex R) ≅
      X.chainComplex (extendIntRat.obj R) := by
  refine HomologicalComplex.Hom.isoOfComponents (ssetChainComplexExtendObjIso R X)
    fun i j hij ↦ ?_
  subst hij
  refine (isColimitOfPreserves extendIntRat (X.isColimitChainComplexXCofan R (j + 1))).hom_ext
    fun ⟨x⟩ ↦ ?_
  change extendIntRat.map (X.ιChainComplex (R := R) x) ≫
      (ssetChainComplexExtendObjIso R X (j + 1)).hom ≫
        (X.chainComplex (extendIntRat.obj R)).d (j + 1) j =
    extendIntRat.map (X.ιChainComplex (R := R) x) ≫
      extendIntRat.map ((X.chainComplex R).d (j + 1) j) ≫
        (ssetChainComplexExtendObjIso R X j).hom
  rw [← Category.assoc, ι_ssetChainComplexExtendObjIso_hom, SSet.ιChainComplex_d,
    ← Functor.map_comp_assoc, SSet.ιChainComplex_d, Functor.map_sum, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Functor.map_zsmul, Preadditive.zsmul_comp, ι_ssetChainComplexExtendObjIso_hom]

private lemma ssetChainComplexExtendIso_hom_naturality (R : ModuleCat.{0} ℤ)
    {X Y : SSet.{0}} (f : X ⟶ Y) :
    (extendIntRat.mapHomologicalComplex (ComplexShape.down ℕ)).map (SSet.chainComplexMap f R) ≫
        (ssetChainComplexExtendIso R Y).hom =
      (ssetChainComplexExtendIso R X).hom ≫ SSet.chainComplexMap f (extendIntRat.obj R) := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ?_
  dsimp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    ssetChainComplexExtendIso, HomologicalComplex.Hom.isoOfComponents_hom_f]
  refine (isColimitOfPreserves extendIntRat (X.isColimitChainComplexXCofan R n)).hom_ext
    fun ⟨x⟩ ↦ ?_
  change extendIntRat.map (X.ιChainComplex (R := R) x) ≫
      extendIntRat.map ((SSet.chainComplexMap f R).f n) ≫
        (ssetChainComplexExtendObjIso R Y n).hom =
    extendIntRat.map (X.ιChainComplex (R := R) x) ≫
      (ssetChainComplexExtendObjIso R X n).hom ≫
        (SSet.chainComplexMap f (extendIntRat.obj R)).f n
  rw [← Functor.map_comp_assoc, SSet.ι_chainComplexMap_f X Y f R x,
    ι_ssetChainComplexExtendObjIso_hom, ← Category.assoc, ι_ssetChainComplexExtendObjIso_hom,
    SSet.ι_chainComplexMap_f X Y f (extendIntRat.obj R) x]

/-- Natural isomorphism on relative singular chain complexes under `extendIntRat`. -/
private def topPairSingularChainComplexExtendIso (R : ModuleCat.{0} ℤ) (P : TopPair.{0}) :
    (extendIntRat.mapHomologicalComplex (ComplexShape.down ℕ)).obj (P.singularChainComplex R) ≅
      P.singularChainComplex (extendIntRat.obj R) :=
  let F := extendIntRat.mapHomologicalComplex (ComplexShape.down ℕ)
  let hc1 : IsColimit ((P.cokernelCoforkSingularChainComplex R).map F) :=
    CokernelCofork.isColimitMapCoconeEquiv _ F
      (isColimitOfPreserves F (P.isColimitCokernelCoforkSingularChainComplex R))
  let hc2 := P.isColimitCokernelCoforkSingularChainComplex (extendIntRat.obj R)
  let eL := ssetChainComplexExtendIso R (TopPair.toSSetPair.obj P).left
  let eR := ssetChainComplexExtendIso R (TopPair.toSSetPair.obj P).right
  have hcomm : F.map (SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom R) ≫ eR.hom =
      eL.hom ≫ SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom (extendIntRat.obj R) :=
    ssetChainComplexExtendIso_hom_naturality R (TopPair.toSSetPair.obj P).hom
  have hcond1 :
      F.map (SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom R) ≫
        (eR.hom ≫ P.singularChainComplexπ (extendIntRat.obj R)) = 0 := by
    rw [reassoc_of% hcomm, (TopPair.toSSetPair.obj P).chainComplex_condition (extendIntRat.obj R),
      Limits.comp_zero]
  have hcond2 :
      SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom (extendIntRat.obj R) ≫
        (eR.inv ≫ F.map (P.singularChainComplexπ R)) = 0 := by
    have hcomm_inv :
        SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom (extendIntRat.obj R) ≫ eR.inv =
          eL.inv ≫ F.map (SSet.chainComplexMap (TopPair.toSSetPair.obj P).hom R) := by
      rw [Iso.comp_inv_eq, Category.assoc, hcomm, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hcomm_inv, ← F.map_comp,
      (TopPair.toSSetPair.obj P).chainComplex_condition R, F.map_zero, Limits.comp_zero]
  let descHom : F.obj (P.singularChainComplex R) ⟶ P.singularChainComplex (extendIntRat.obj R) :=
    hc1.desc (CokernelCofork.ofπ (eR.hom ≫ P.singularChainComplexπ (extendIntRat.obj R)) hcond1)
  let descInv : P.singularChainComplex (extendIntRat.obj R) ⟶ F.obj (P.singularChainComplex R) :=
    hc2.desc (CokernelCofork.ofπ (eR.inv ≫ F.map (P.singularChainComplexπ R)) hcond2)
  have h1 : F.map (P.singularChainComplexπ R) ≫ descHom =
      eR.hom ≫ P.singularChainComplexπ (extendIntRat.obj R) :=
    hc1.fac _ WalkingParallelPair.one
  have h2 : P.singularChainComplexπ (extendIntRat.obj R) ≫ descInv =
      eR.inv ≫ F.map (P.singularChainComplexπ R) :=
    hc2.fac _ WalkingParallelPair.one
  { hom := descHom
    inv := descInv
    hom_inv_id := Cofork.IsColimit.hom_ext hc1 <| by
      change F.map (P.singularChainComplexπ R) ≫ descHom ≫ descInv =
        F.map (P.singularChainComplexπ R) ≫ 𝟙 _
      rw [← Category.assoc, h1, Category.assoc, h2, Iso.hom_inv_id_assoc, Category.comp_id]
    inv_hom_id := Cofork.IsColimit.hom_ext hc2 <| by
      change P.singularChainComplexπ (extendIntRat.obj R) ≫ descInv ≫ descHom =
        P.singularChainComplexπ (extendIntRat.obj R) ≫ 𝟙 _
      rw [← Category.assoc, h2, Category.assoc, h1, Iso.inv_hom_id_assoc, Category.comp_id] }

private lemma π_topPairSingularChainComplexExtendIso_hom
    (R : ModuleCat.{0} ℤ) (P : TopPair.{0}) :
    (extendIntRat.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (P.singularChainComplexπ R) ≫
        (topPairSingularChainComplexExtendIso R P).hom =
      (ssetChainComplexExtendIso R (TopPair.toSSetPair.obj P).right).hom ≫
        P.singularChainComplexπ (extendIntRat.obj R) := by
  let F := extendIntRat.mapHomologicalComplex (ComplexShape.down ℕ)
  exact (CokernelCofork.isColimitMapCoconeEquiv _ F
    (isColimitOfPreserves F (P.isColimitCokernelCoforkSingularChainComplex R))).fac _
      WalkingParallelPair.one

private lemma topPairSingularChainComplexExtendIso_hom_naturality (R : ModuleCat.{0} ℤ)
    {P P' : TopPair.{0}} (f : P ⟶ P') :
    (extendIntRat.mapHomologicalComplex (ComplexShape.down ℕ)).map
          (P.singularChainComplexMap f R) ≫
        (topPairSingularChainComplexExtendIso R P').hom =
      (topPairSingularChainComplexExtendIso R P).hom ≫
        P.singularChainComplexMap f (extendIntRat.obj R) := by
  let F := extendIntRat.mapHomologicalComplex (ComplexShape.down ℕ)
  have hc1 : IsColimit ((P.cokernelCoforkSingularChainComplex R).map F) :=
    CokernelCofork.isColimitMapCoconeEquiv _ F
      (isColimitOfPreserves F (P.isColimitCokernelCoforkSingularChainComplex R))
  refine Cofork.IsColimit.hom_ext hc1 ?_
  change F.map (P.singularChainComplexπ R) ≫
      F.map (P.singularChainComplexMap f R) ≫ (topPairSingularChainComplexExtendIso R P').hom =
    F.map (P.singularChainComplexπ R) ≫
      (topPairSingularChainComplexExtendIso R P).hom ≫
        P.singularChainComplexMap f (extendIntRat.obj R)
  have hnatR : SSet.chainComplexMap (TopPair.toSSetPair.map f).right R ≫
      P'.singularChainComplexπ R =
      P.singularChainComplexπ R ≫ P.singularChainComplexMap f R :=
    ((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℤ)).app R).naturality
      (TopPair.toSSetPair.map f)
  have hnatQ : SSet.chainComplexMap (TopPair.toSSetPair.map f).right (extendIntRat.obj R) ≫
      P'.singularChainComplexπ (extendIntRat.obj R) =
      P.singularChainComplexπ (extendIntRat.obj R) ≫
        P.singularChainComplexMap f (extendIntRat.obj R) :=
    ((SSetPair.chainComplexFunctorπ (ModuleCat.{0} ℚ)).app (extendIntRat.obj R)).naturality
      (TopPair.toSSetPair.map f)
  rw [← Category.assoc, ← F.map_comp, ← hnatR, F.map_comp, Category.assoc,
    π_topPairSingularChainComplexExtendIso_hom, ← Category.assoc,
    ssetChainComplexExtendIso_hom_naturality, Category.assoc, hnatQ, ← Category.assoc,
    ← π_topPairSingularChainComplexExtendIso_hom, Category.assoc]

/-- Canonical isomorphism `ℚ ⊗_ℤ ULift ℤ ≅ ℚ` in `ModuleCat ℚ`. -/
private def extendIntRatULiftIntIso :
    extendIntRat.obj (ModuleCat.of ℤ (ULift.{0} ℤ)) ≅ ModuleCat.of ℚ ℚ :=
  let e1 : ModuleCat.of ℤ (ULift.{0} ℤ) ≅ ModuleCat.of ℤ ℤ :=
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
  let e2 : extendIntRat.obj (ModuleCat.of ℤ ℤ) ≅ ModuleCat.of ℚ ℚ :=
    (TensorProduct.AlgebraTensorModule.rid ℤ ℚ ℚ).toModuleIso
  (extendIntRat.mapIso e1) ≪≫ e2

/-- **Integral-to-rational change of coefficients for relative singular homology**:
for every pair `P`, `ℚ ⊗_ℤ H_n(P; ULift ℤ) ≅ H_n(P; ℚ)`, naturally in `P`. -/
def topPairSingularHomologyExtendIntRatIso (P : TopPair.{0}) (n : ℕ) :
    extendIntRat.obj (P.singularHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) n) ≅
      P.singularHomology (ModuleCat.of ℚ ℚ) n :=
  have := preservesHomology_extendIntRat
  let eHom := ((ShortComplex.homologyFunctorIso extendIntRat).app
    ((P.singularChainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).sc n)).symm
  let eChain := HomologicalComplex.homologyMapIso
    (topPairSingularChainComplexExtendIso (ModuleCat.of ℤ (ULift.{0} ℤ)) P) n
  let eCoeff := HomologicalComplex.homologyMapIso
    (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℚ)).mapIso extendIntRatULiftIntIso).app
      (TopPair.toSSetPair.obj P)) n
  eHom ≪≫ eChain ≪≫ eCoeff

/-- Naturality of `topPairSingularHomologyExtendIntRatIso` under maps of pairs. -/
@[reassoc]
theorem topPairSingularHomologyExtendIntRatIso_hom_naturality
    {P P' : TopPair.{0}} (f : P ⟶ P') (n : ℕ) :
    extendIntRat.map (P.singularHomologyMap f (ModuleCat.of ℤ (ULift.{0} ℤ)) n) ≫
        (topPairSingularHomologyExtendIntRatIso P' n).hom =
      (topPairSingularHomologyExtendIntRatIso P n).hom ≫
        P.singularHomologyMap f (ModuleCat.of ℚ ℚ) n := by
  have := preservesHomology_extendIntRat
  let Rℤ := ModuleCat.of ℤ (ULift.{0} ℤ)
  let eHomP : extendIntRat.obj (P.singularHomology Rℤ n) ≅
      ((extendIntRat.mapHomologicalComplex _).obj (P.singularChainComplex Rℤ)).homology n :=
    ((ShortComplex.homologyFunctorIso extendIntRat).app ((P.singularChainComplex Rℤ).sc n)).symm
  let eHomP' : extendIntRat.obj (P'.singularHomology Rℤ n) ≅
      ((extendIntRat.mapHomologicalComplex _).obj (P'.singularChainComplex Rℤ)).homology n :=
    ((ShortComplex.homologyFunctorIso extendIntRat).app ((P'.singularChainComplex Rℤ).sc n)).symm
  let eChainP := HomologicalComplex.homologyMapIso (topPairSingularChainComplexExtendIso Rℤ P) n
  let eChainP' := HomologicalComplex.homologyMapIso (topPairSingularChainComplexExtendIso Rℤ P') n
  let eCoeffP := HomologicalComplex.homologyMapIso
    (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℚ)).mapIso extendIntRatULiftIntIso).app
      (TopPair.toSSetPair.obj P)) n
  let eCoeffP' := HomologicalComplex.homologyMapIso
    (((SSetPair.chainComplexFunctor (ModuleCat.{0} ℚ)).mapIso extendIntRatULiftIntIso).app
      (TopPair.toSSetPair.obj P')) n
  have h1 :
      extendIntRat.map (P.singularHomologyMap f Rℤ n) ≫ eHomP'.hom =
        eHomP.hom ≫ homologyMap ((extendIntRat.mapHomologicalComplex _).map
          (P.singularChainComplexMap f Rℤ)) n :=
    (ShortComplex.homologyFunctorIso extendIntRat).inv.naturality
      ((HomologicalComplex.shortComplexFunctor _ _ n).map (P.singularChainComplexMap f Rℤ))
  have h2 :
      homologyMap ((extendIntRat.mapHomologicalComplex _).map
          (P.singularChainComplexMap f Rℤ)) n ≫ eChainP'.hom =
      eChainP.hom ≫ P.singularHomologyMap f (extendIntRat.obj Rℤ) n := by
    dsimp only [eChainP, eChainP', HomologicalComplex.homologyMapIso, Functor.mapIso_hom,
      HomologicalComplex.homologyFunctor_map]
    rw [← homologyMap_comp, ← homologyMap_comp,
      topPairSingularChainComplexExtendIso_hom_naturality]
  have h3 :
      P.singularHomologyMap f (extendIntRat.obj Rℤ) n ≫ eCoeffP'.hom =
      eCoeffP.hom ≫ P.singularHomologyMap f (ModuleCat.of ℚ ℚ) n := by
    dsimp only [eCoeffP, eCoeffP', HomologicalComplex.homologyMapIso, Functor.mapIso_hom,
      HomologicalComplex.homologyFunctor_map]
    rw [← homologyMap_comp, ← homologyMap_comp]
    congr 1
    exact ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℚ)).map
      extendIntRatULiftIntIso.hom).naturality (TopPair.toSSetPair.map f)
  change extendIntRat.map (P.singularHomologyMap f Rℤ n) ≫
      eHomP'.hom ≫ eChainP'.hom ≫ eCoeffP'.hom =
    (eHomP.hom ≫ eChainP.hom ≫ eCoeffP.hom) ≫ P.singularHomologyMap f (ModuleCat.of ℚ ℚ) n
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (f := homologyMap _ n), h2,
    Category.assoc, h3, Category.assoc, Category.assoc]

/-- **Integer local index agrees with rational local homology action**: if `U ⊆ ℝ^n` is an open
neighborhood of `xU` and `f : C(U, ℝ^n)` satisfies `f xU = xU.1` with isolated preimage
`f ⁻¹' {xU.1} ⊆ {xU}`, then on rational local homology
`H_n(U, U \ {xU}; ℚ) ⟶ H_n(ℝ^n, ℝ^n \ {xU.1}; ℚ)`, `f` acts as multiplication by
`(localIndex f xU : ℚ)` times the excision isomorphism. -/
theorem localHomologyMap_rat_eq_localIndex_smul {n : ℕ} (hn : 1 ≤ n)
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))
    (f : C(U, EuclideanSpace ℝ (Fin n))) (xU : U)
    (hfx : f xU = xU.1) (hf_pre : f ⁻¹' {xU.1} ⊆ {xU}) :
    let hj : IsOpenEmbedding (Subtype.val : U → EuclideanSpace ℝ (Fin n)) :=
      U.isOpen.isOpenEmbedding_subtypeVal
    let oE := euclideanOrientation n hn
    let oU := oE.comap hj
    localHomologyMap (A := ModuleCat.{0} ℚ) (ModuleCat.of ℚ ℚ) f hf_pre n =
      ((oU.localIndex oE f xU : ℚ)) •
        (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℚ)
          (ModuleCat.of ℚ ℚ) hj xU n).hom := by
  intro hj oE oU
  -- First establish the analogous identity over `ULift ℤ`.
  have hint :
      localHomologyMap (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) f hf_pre n =
        (oU.localIndex oE f xU) •
          (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ)
            (ModuleCat.of ℤ (ULift.{0} ℤ)) hj xU n).hom := by
    let gen : (localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) {xU} n :
        ModuleCat.{0} ℤ) :=
      ((hj.localOrientationEquiv xU n).symm (oE xU.1)).val
    have hgen_act :
        localHomologyMap (A := ModuleCat.{0} ℤ)
          (ModuleCat.of ℤ (ULift.{0} ℤ)) f hf_pre n gen =
        ((oU.localIndex oE f xU) •
          (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ)
            (ModuleCat.of ℤ (ULift.{0} ℤ)) hj xU n).hom) gen := by
      have hLHS :
          localHomologyMap (A := ModuleCat.{0} ℤ)
              (ModuleCat.of ℤ (ULift.{0} ℤ)) f hf_pre n gen =
            (oU.localIndex oE f xU) • (oE xU.1).val := by
        have hloc := oU.localHomologyMap_restrict_localOrientationEquiv_symm oE f hfx
          isOpen_univ trivial (fun z _ hz ↦ Set.mem_singleton_iff.mp (hf_pre hz))
        have htriv : (ContinuousMap.restrict Set.univ f) =
            f.comp ⟨Subtype.val, isOpen_univ.isOpenEmbedding_subtypeVal.continuous⟩ := rfl
        have hpreU :
            (⟨Subtype.val, isOpen_univ.isOpenEmbedding_subtypeVal.continuous⟩ : C(Set.univ, U))
              ⁻¹' {xU} ⊆ {⟨xU, trivial⟩} := fun _ hz ↦ Subtype.ext hz
        have hcongr := ConcreteCategory.congr_hom
          (localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ)) htriv
            (fun z hz ↦ Subtype.ext (Set.mem_singleton_iff.mp (hf_pre hz))) n)
          ((isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv
            ⟨xU, trivial⟩ n).symm (oU xU)).val
        have hcomp := ConcreteCategory.congr_hom
          (localHomologyMap_comp (ModuleCat.of ℤ (ULift.{0} ℤ))
            ⟨Subtype.val, isOpen_univ.isOpenEmbedding_subtypeVal.continuous⟩ f hpreU hf_pre n)
          ((isOpen_univ.isOpenEmbedding_subtypeVal.localOrientationEquiv
            ⟨xU, trivial⟩ n).symm (oU xU)).val
        simp only [ConcreteCategory.comp_apply] at hcomp
        have hstep :=
          isOpen_univ.isOpenEmbedding_subtypeVal.localHomologyMap_localOrientationEquiv_symm
            ⟨xU, trivial⟩ (oU xU) hpreU
        have hcomap : (oU xU).val = gen :=
          congrArg Subtype.val (HomologicalOrientation.comap_apply oE hj xU)
        rw [hstep, hcomap] at hcomp
        exact hcomp.trans (hcongr.symm.trans hloc)
      have hRHS :
          (localHomologyIsoOfIsOpenEmbedding (A := ModuleCat.{0} ℤ)
            (ModuleCat.of ℤ (ULift.{0} ℤ)) hj xU n).hom gen = (oE xU.1).val := by
        rw [localHomologyIsoOfIsOpenEmbedding_hom]
        exact hj.localHomologyMap_localOrientationEquiv_symm xU (oE xU.1)
          (fun _ hz ↦ Subtype.ext hz)
      rw [hLHS, ← hRHS]
      rfl
    -- `gen` generates `H_n(U, U \ {xU}; ULift ℤ)` over `ℤ`.
    refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    obtain ⟨c, hc⟩ := ((isLocalOrientation_iff _ _ _).1
      ((hj.localOrientationEquiv xU n).symm (oE xU.1)).property) v
    rw [← hc, map_zsmul, map_zsmul]
    exact congrArg (c • ·) hgen_act
  -- Apply `extendIntRat` and conjugate by `topPairSingularHomologyExtendIntRatIso`.
  let PU : TopPair.{0} := TopPair.ofSubset ({xU}ᶜ : Set (TopCat.of U))
  let PE : TopPair.{0} :=
    TopPair.ofSubset ({xU.1}ᶜ : Set (TopCat.of (EuclideanSpace ℝ (Fin n))))
  let eU := topPairSingularHomologyExtendIntRatIso PU n
  let fPair : PU ⟶ PE := TopPair.ofSubsetMap (TopCat.ofHom f)
    (fun z hz hfz ↦ hz (hf_pre hfz))
  let jPair : PU ⟶ PE := TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val, hj.continuous⟩)
    (fun z hz hfz ↦ hz (Subtype.ext hfz))
  have hf_nat := topPairSingularHomologyExtendIntRatIso_hom_naturality fPair n
  have hj_nat := topPairSingularHomologyExtendIntRatIso_hom_naturality jPair n
  have hint' :
      PU.singularHomologyMap fPair (ModuleCat.of ℤ (ULift.{0} ℤ)) n =
        (oU.localIndex oE f xU) •
          PU.singularHomologyMap jPair (ModuleCat.of ℤ (ULift.{0} ℤ)) n := by
    simpa [localHomologyMap_def, localHomologyIsoOfIsOpenEmbedding_hom, fPair, jPair] using hint
  have hrat :
      PU.singularHomologyMap fPair (ModuleCat.of ℚ ℚ) n =
        ((oU.localIndex oE f xU : ℚ)) •
          PU.singularHomologyMap jPair (ModuleCat.of ℚ ℚ) n := by
    rw [← cancel_epi eU.hom, ← hf_nat, hint', Functor.map_zsmul, Preadditive.zsmul_comp, hj_nat]
    refine ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_)
    let c := oU.localIndex oE f xU
    let y := PU.singularHomologyMap jPair (ModuleCat.of ℚ ℚ) n (eU.hom v)
    change c • y = (c : ℚ) • y
    exact (Int.cast_smul_eq_zsmul ℚ c y).symm
  simpa [localHomologyMap_def, localHomologyIsoOfIsOpenEmbedding_hom, fPair, jPair] using hrat

end IntToRatLocalHomology

/-! ### 5. Compact connected local homology on `ℝ^n` -/

section CompactConnectedLocalHomology

/-- **Compact connected restriction isomorphism on `ℝ^n`**: for any compact connected subset
`K ⊆ ℝ^n` and any point `x ∈ K`, the restriction map
`H_n(ℝ^n, ℝ^n \ K; ℚ) ⟶ H_n(ℝ^n, ℝ^n \ {x}; ℚ)` is an isomorphism. -/
theorem isIso_localHomologyRestriction_of_isCompact_isConnected {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K) (hKconn : _root_.IsConnected K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) :
    IsIso (localHomologyRestriction (ModuleCat.of ℚ ℚ)
      (Set.singleton_subset_iff.2 hx) n) := by
  let E := EuclideanSpace ℝ (Fin n)
  let N := ModuleCat.of ℚ ℚ
  have hbi : Function.Bijective
      (localHomologyRestriction N (Set.singleton_subset_iff.2 hx) n) := by
    constructor
    · -- Injectivity: the vanishing locus of `α` in `K` is clopen in `K` and contains `x`.
      intro α₁ α₂ hαeq
      suffices hzero : ∀ α : (localHomology N K n : ModuleCat.{0} ℚ),
          localHomologyRestriction N (Set.singleton_subset_iff.2 hx) n α = 0 → α = 0 by
        exact sub_eq_zero.mp (hzero (α₁ - α₂) (by rw [map_sub, hαeq, sub_self]))
      intro α hαx
      let S : Set E :=
        {y : E | ∃ hy : y ∈ K,
          localHomologyRestriction N (Set.singleton_subset_iff.2 hy) n α = 0}
      obtain ⟨U, hU, β, hβα⟩ := exists_mem_nhdsSet_localHomologyRestriction_eq N n α
      -- Every `y ∈ K` has an open ball `B(y, r)` on which `α`'s point restrictions either all
      -- vanish or are all nonzero.
      have hloc : ∀ y : E, ∀ hy : y ∈ K, ∃ r > 0, ∀ z : E, ∀ hz : z ∈ K,
          z ∈ Metric.ball y r →
            (localHomologyRestriction N (Set.singleton_subset_iff.2 hz) n α = 0 ↔
              localHomologyRestriction N (Set.singleton_subset_iff.2 hy) n α = 0) := by
        intro y hy
        have hUy : U ∈ 𝓝 y := nhds_le_nhdsSet hy hU
        obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hUy
        refine ⟨r / 2, half_pos hr_pos, fun z hz hzr ↦ ?_⟩
        let B : Set E := Metric.closedBall y (r / 2)
        have hBU : B ⊆ U := (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hrU
        have hyB : y ∈ B := Metric.mem_closedBall_self (half_pos hr_pos).le
        have hzB : z ∈ B := Metric.ball_subset_closedBall hzr
        have hiso_y : IsIso (localHomologyRestriction N (Set.singleton_subset_iff.2 hyB) n) := by
          rw [localHomologyRestriction_def]
          exact isIso_singularHomologyMap_compl_of_starConvex N
            ((convex_closedBall y (r / 2)).starConvex hyB) hyB (Metric.isBounded_closedBall) n
        have hiso_z : IsIso (localHomologyRestriction N (Set.singleton_subset_iff.2 hzB) n) := by
          rw [localHomologyRestriction_def]
          exact isIso_singularHomologyMap_compl_of_starConvex N
            ((convex_closedBall y (r / 2)).starConvex hzB) hzB (Metric.isBounded_closedBall) n
        have hres_y : localHomologyRestriction N (Set.singleton_subset_iff.2 hy) n α =
            localHomologyRestriction N (Set.singleton_subset_iff.2 hyB) n
              (localHomologyRestriction N hBU n β) := by
          rw [← hβα, localHomologyRestriction_comp_apply, localHomologyRestriction_comp_apply]
        have hres_z : localHomologyRestriction N (Set.singleton_subset_iff.2 hz) n α =
            localHomologyRestriction N (Set.singleton_subset_iff.2 hzB) n
              (localHomologyRestriction N hBU n β) := by
          rw [← hβα, localHomologyRestriction_comp_apply, localHomologyRestriction_comp_apply]
        have hinj_y := (ConcreteCategory.bijective_of_isIso
          (localHomologyRestriction N (Set.singleton_subset_iff.2 hyB) n)).1
        have hinj_z := (ConcreteCategory.bijective_of_isIso
          (localHomologyRestriction N (Set.singleton_subset_iff.2 hzB) n)).1
        rw [hres_z, hres_y]
        constructor
        · intro hz0
          have hβB : localHomologyRestriction N hBU n β = 0 :=
            hinj_z (hz0.trans (map_zero _).symm)
          rw [hβB, map_zero]
        · intro hy0
          have hβB : localHomologyRestriction N hBU n β = 0 :=
            hinj_y (hy0.trans (map_zero _).symm)
          rw [hβB, map_zero]
      -- Form open sets `U₀` (covering `S`) and `U₁` (covering `K \ S`) in `E`.
      let U₀ : Set E := ⋃ (y : E) (hy : y ∈ S), Metric.ball y (Classical.choose (hloc y hy.1))
      let U₁ : Set E :=
        ⋃ (y : E) (hy : y ∈ K \ S), Metric.ball y (Classical.choose (hloc y hy.1))
      have hU₀o : IsOpen U₀ :=
        isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
      have hU₁o : IsOpen U₁ :=
        isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball
      have hcover : K ⊆ U₀ ∪ U₁ := fun y hy ↦ by
        by_cases hyS : y ∈ S
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨y, hyS,
            Metric.mem_ball_self (Classical.choose_spec (hloc y hy)).1⟩)
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨y, ⟨hy, hyS⟩,
            Metric.mem_ball_self (Classical.choose_spec (hloc y hy)).1⟩)
      have hdisj : K ∩ (U₀ ∩ U₁) = ∅ := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hzK hz₀ hz₁
        obtain ⟨y₀, hy₀S, hzy₀⟩ := Set.mem_iUnion₂.mp hz₀
        obtain ⟨y₁, ⟨hy₁K, hy₁nS⟩, hzy₁⟩ := Set.mem_iUnion₂.mp hz₁
        have hz0 : localHomologyRestriction N (Set.singleton_subset_iff.2 hzK) n α = 0 :=
          ((Classical.choose_spec (hloc y₀ hy₀S.1)).2 z hzK hzy₀).mpr hy₀S.2
        have hy10 : localHomologyRestriction N (Set.singleton_subset_iff.2 hy₁K) n α = 0 :=
          ((Classical.choose_spec (hloc y₁ hy₁K)).2 z hzK hzy₁).mp hz0
        exact hy₁nS ⟨hy₁K, hy10⟩
      have hxS : x ∈ S := ⟨hx, hαx⟩
      have hne₀ : (K ∩ U₀).Nonempty :=
        ⟨x, hx, Set.mem_iUnion₂.mpr ⟨x, hxS,
          Metric.mem_ball_self (Classical.choose_spec (hloc x hx)).1⟩⟩
      have hKsubU₀ : K ⊆ U₀ := by
        by_contra hnot
        have hne₁ : (K ∩ U₁).Nonempty := by
          obtain ⟨y, hyK, hyU₀⟩ := Set.not_subset.mp hnot
          exact ⟨y, hyK, (hcover hyK).resolve_left hyU₀⟩
        have hconn_false := hKconn.isPreconnected U₀ U₁ hU₀o hU₁o hcover hne₀ hne₁
        rw [hdisj] at hconn_false
        exact hconn_false.ne_empty rfl
      refine eq_zero_of_forall_localHomologyRestriction_eq_zero N (finrank_euclidean n) hKc α
        fun y hy ↦ ?_
      obtain ⟨y₀, hy₀S, hyy₀⟩ := Set.mem_iUnion₂.mp (hKsubU₀ hy)
      exact ((Classical.choose_spec (hloc y₀ hy₀S.1)).2 y hy hyy₀).mpr hy₀S.2
    · -- Surjectivity: enclose `K` in a closed ball `closedBall x R` about `x`, whose restriction
      -- to `{x}` is an isomorphism and factors through `K`.
      intro γ
      obtain ⟨R, hKR⟩ := hKc.isBounded.subset_closedBall x
      let R' : ℝ := max R 1
      have hKR' : K ⊆ Metric.closedBall x R' :=
        hKR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
      have hxB : x ∈ Metric.closedBall x R' :=
        Metric.mem_closedBall_self ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_right R 1))
      have hisoB : IsIso (localHomologyRestriction N (Set.singleton_subset_iff.2 hxB) n) := by
        rw [localHomologyRestriction_def]
        exact isIso_singularHomologyMap_compl_of_starConvex N
          ((convex_closedBall x R').starConvex hxB) hxB Metric.isBounded_closedBall n
      obtain ⟨β, hβ⟩ := (ConcreteCategory.bijective_of_isIso
        (localHomologyRestriction N (Set.singleton_subset_iff.2 hxB) n)).2 γ
      refine ⟨localHomologyRestriction N hKR' n β, ?_⟩
      rw [localHomologyRestriction_comp_apply]
      exact hβ
  exact (ConcreteCategory.isIso_iff_bijective _).mpr hbi

end CompactConnectedLocalHomology

end Dynamics
