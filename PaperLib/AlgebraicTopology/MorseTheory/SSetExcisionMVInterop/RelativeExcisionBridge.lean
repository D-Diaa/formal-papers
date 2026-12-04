/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
public import TauCeti.Algebra.Homology.EulerCharacteristic.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Excision
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.MayerVietoris

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.ExactSequence
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Homology.ShortComplex.Abelian
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.Preadditive
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.AlgebraicTopology.SimplicialSet.Dimension
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import Mathlib.AlgebraicTopology.SimplicialSet.SSetPair
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Homology.ShortComplex.Splitting
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic

/-!
# Simplicial Relative Homology, Excision, and Mayer–Vietoris Bridge

This module bridges TauCeti's simplicial homology excision
(`TauCeti.AlgebraicTopology.SimplicialSet.Homology.Excision`), relative pair long exact
sequences (`TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic`), absolute and
relative Mayer–Vietoris sequences
(`TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris`,
`TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.MayerVietoris`), and the
Euler–Poincaré characteristic of finite simplicial sets
(`TauCeti.Algebra.Homology.EulerCharacteristic.ChainComplex`).

## Main declarations

- `AlgebraicTopology.SSetExcisionMVInterop.subcomplexUnionPair`,
  `AlgebraicTopology.SSetExcisionMVInterop.subcomplexUnionExcisionMap`,
  `AlgebraicTopology.SSetExcisionMVInterop.excisionUnionIso`: unconditional excision
  isomorphism `(A, A ∩ B) ⟶ (A ∪ B, B)` for arbitrary subcomplexes `A, B : X.Subcomplex`,
  together with comparison `excisionShortComplexMap` when `A ⊔ B = ⊤`.
- `AlgebraicTopology.SSetExcisionMVInterop.excisionMap_connectingNatTrans_comm`: naturality
  commutativity of the relative connecting transformation `SSetPair.homologyδNatTrans` along
  `SSet.Subcomplex.excisionMap A B`, plus the inverse form under `A ⊔ B = ⊤`.
- `AlgebraicTopology.SSetExcisionMVInterop.mayerVietoris_relativeHomology_factor`,
  `AlgebraicTopology.SSetExcisionMVInterop.mayerVietorisδ_eq_excision`: exact factorization of
  the Mayer–Vietoris connecting morphism `SSet.mayerVietorisδ` through relative homology and
  excision, unconditionally for `(A ⊓ B, A, B, A ⊔ B)` and against `B.pair` when `A ⊔ B = ⊤`.
- `AlgebraicTopology.SSetExcisionMVInterop.retractPairRelativeChainSplitting`,
  `AlgebraicTopology.SSetExcisionMVInterop.retractPair_relativeHomology_splits`: chain-level
  and homology-level splittings of `0 ⟶ Hₙ(P.left) ⟶ Hₙ(P.right) ⟶ Hₙ(P) ⟶ 0` whenever
  `P : SSetPair.{w}` admits a simplicial retraction `r : P.right ⟶ P.left`.
- `AlgebraicTopology.SSetExcisionMVInterop.subcomplexUnion_eulerCharacteristic_add`,
  `AlgebraicTopology.SSetExcisionMVInterop.mayerVietoris_eulerCharacteristic_add`: inclusion–
  exclusion additivity `χ(A ∪ B) + χ(A ∩ B) = χ(A) + χ(B)` for homology Euler
  characteristics of finite simplicial subcomplexes with finite-dimensional division-ring
  coefficients, and `deltaTwoBoundaryPair_witness` on `∂Δ[2]`.
-/

public section

noncomputable section

open CategoryTheory Category Limits Opposite Simplicial
open scoped Simplicial

universe w v u

namespace AlgebraicTopology.SSetExcisionMVInterop

section SubcomplexPairs

variable {X : SSet.{w}} (A B : X.Subcomplex)

/-- Pushout square in `SSet` formed by two subcomplexes, their intersection, and their union. -/
lemma subcomplexUnion_isPushout :
    IsPushout
      (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
      (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
      (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
      (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) :=
  let hsq : SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  hsq.isPushout

/-- Pushout square in `SSet` formed by two covering subcomplexes `A ⊔ B = ⊤` and `X`. -/
lemma subcomplexCover_isPushout {A B : X.Subcomplex} (hcov : A ⊔ B = ⊤) :
    IsPushout
      (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
      (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
      A.ι B.ι := by
  have hsq : SSet.Subcomplex.BicartSq (A ⊓ B) A B ⊤ := ⟨hcov, rfl⟩
  refine IsPushout.of_iso hsq.isPushout (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (SSet.Subcomplex.topIso X) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp [SSet.Subcomplex.topIso_hom]
  · simp [SSet.Subcomplex.topIso_hom]

/-- The relative pair `(A ∪ B, B)` of simplicial sets for two subcomplexes `A, B : X.Subcomplex`. -/
abbrev subcomplexUnionPair : SSetPair.{w} :=
  SSetPair.of (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B))

/-- Canonical inclusion of pairs `(A, A ∩ B) ⟶ (A ∪ B, B)`. -/
def subcomplexUnionExcisionMap :
    SSet.Subcomplex.interPair A B ⟶ subcomplexUnionPair A B :=
  SSetPair.homMk
    (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B))
    (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))

@[simp, grind =]
lemma subcomplexUnionExcisionMap_left :
    (subcomplexUnionExcisionMap A B).left =
      SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B) := by
  rw [subcomplexUnionExcisionMap.eq_def]
  rfl

@[simp, grind =]
lemma subcomplexUnionExcisionMap_right :
    (subcomplexUnionExcisionMap A B).right =
      SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B) := by
  rw [subcomplexUnionExcisionMap.eq_def]
  rfl

/-- Unconditional relative-simplex bijection for `(A, A ∩ B) ⟶ (A ∪ B, B)`. -/
def subcomplexUnionRelativeSimplexEquiv (n : ℕ) :
    (SSet.Subcomplex.interPair A B).RelativeSimplex n ≃
      (subcomplexUnionPair A B).RelativeSimplex n where
  toFun (x : (SSet.Subcomplex.interPair A B).RelativeSimplex n) :=
    ⟨⟨x.1.1, (le_sup_left : A ≤ A ⊔ B) _ x.1.2⟩, by
      rintro ⟨b, hb⟩
      apply x.2
      refine ⟨⟨x.1.1, x.1.2, ?_⟩, ?_⟩
      · exact (congrArg Subtype.val hb) ▸ b.2
      · exact Subtype.ext rfl⟩
  invFun (x : (subcomplexUnionPair A B).RelativeSimplex n) :=
    ⟨⟨x.1.1, by
      rcases x.1.2 with hxA | hxB
      · exact hxA
      · exact (x.2 ⟨⟨x.1.1, hxB⟩, Subtype.ext rfl⟩).elim⟩, by
      rintro ⟨z, hz⟩
      apply x.2
      refine ⟨⟨x.1.1, ?_⟩, Subtype.ext rfl⟩
      exact (congrArg Subtype.val hz) ▸ z.2.2⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv x := Subtype.ext (Subtype.ext rfl)

@[simp, grind =]
lemma subcomplexUnionRelativeSimplexEquiv_apply_val (n : ℕ)
    (x : (SSet.Subcomplex.interPair A B).RelativeSimplex n) :
    (subcomplexUnionRelativeSimplexEquiv A B n x).1 =
      (subcomplexUnionExcisionMap A B).right.app (op ⦋n⦌) x.1 := by
  rw [subcomplexUnionRelativeSimplexEquiv.eq_def, subcomplexUnionExcisionMap_right]
  rfl

@[simp, grind =]
lemma subcomplexUnionRelativeSimplexEquiv_symm_apply_val (n : ℕ)
    (x : (subcomplexUnionPair A B).RelativeSimplex n) :
    ((subcomplexUnionRelativeSimplexEquiv A B n).symm x).1.1 = x.1.1 := by
  rw [subcomplexUnionRelativeSimplexEquiv.eq_def]
  rfl

section ChainHomology

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C] (R : C)

/-- Unconditional excision isomorphism on relative chains `(A, A ∩ B) ⟶ (A ∪ B, B)`. -/
theorem isIso_chainComplexMap_subcomplexUnionExcisionMap :
    IsIso (SSetPair.chainComplexMap (subcomplexUnionExcisionMap A B) R) :=
  SSetPair.isIso_chainComplexMap_of_relativeSimplex_equiv
    (subcomplexUnionExcisionMap A B) R
    (subcomplexUnionRelativeSimplexEquiv A B)
    (fun n x ↦ by
      rw [subcomplexUnionRelativeSimplexEquiv_apply_val])

/-- Canonical chain-complex excision isomorphism `C(A, A ∩ B; R) ≅ C(X, B; R)` when
`A ⊔ B = ⊤`. -/
def excisionChainIso {A B : X.Subcomplex} (hcov : A ⊔ B = ⊤) :
    (SSet.Subcomplex.interPair A B).chainComplex R ≅ B.pair.chainComplex R :=
  let _ := SSet.Subcomplex.isIso_chainComplexMap_excisionMap R hcov
  asIso (SSetPair.chainComplexMap (SSet.Subcomplex.excisionMap A B) R)

@[simp, grind =]
lemma excisionChainIso_hom {A B : X.Subcomplex} (hcov : A ⊔ B = ⊤) :
    (excisionChainIso R hcov).hom =
      SSetPair.chainComplexMap (SSet.Subcomplex.excisionMap A B) R := by
  rw [excisionChainIso.eq_def]
  rfl

/-- Morphism of chain-complex short complexes connecting `(A, A ∩ B)` and `(X, B)` via
`SSet.Subcomplex.excisionMap A B` in the rightmost term and subcomplex inclusions in the first
two terms. -/
def excisionShortComplexMap (A B : X.Subcomplex) :
    (SSet.Subcomplex.interPair A B).chainComplexShortComplex R ⟶
      B.pair.chainComplexShortComplex R :=
  SSetPair.chainComplexShortComplexMap (SSet.Subcomplex.excisionMap A B) R

@[simp, grind =]
lemma excisionShortComplexMap_τ₁ (A B : X.Subcomplex) :
    (excisionShortComplexMap R A B).τ₁ =
      SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) R := by
  rw [excisionShortComplexMap.eq_def, SSetPair.chainComplexShortComplexMap_τ₁,
    SSet.Subcomplex.excisionMap_left]
  rfl

@[simp, grind =]
lemma excisionShortComplexMap_τ₂ (A B : X.Subcomplex) :
    (excisionShortComplexMap R A B).τ₂ = SSet.chainComplexMap A.ι R := by
  rw [excisionShortComplexMap.eq_def, SSetPair.chainComplexShortComplexMap_τ₂,
    SSet.Subcomplex.excisionMap_right]
  rfl

@[simp, grind =]
lemma excisionShortComplexMap_τ₃ (A B : X.Subcomplex) :
    (excisionShortComplexMap R A B).τ₃ =
      SSetPair.chainComplexMap (SSet.Subcomplex.excisionMap A B) R := by
  rw [excisionShortComplexMap.eq_def]
  exact SSetPair.chainComplexShortComplexMap_τ₃ (SSet.Subcomplex.excisionMap A B) R

/-- Unconditional chain-complex excision isomorphism `C(A, A ∩ B; R) ≅ C(A ∪ B, B; R)`. -/
def excisionUnionChainIso :
    (SSet.Subcomplex.interPair A B).chainComplex R ≅ (subcomplexUnionPair A B).chainComplex R :=
  let _ := isIso_chainComplexMap_subcomplexUnionExcisionMap A B R
  asIso (SSetPair.chainComplexMap (subcomplexUnionExcisionMap A B) R)

@[simp, grind =]
lemma excisionUnionChainIso_hom :
    (excisionUnionChainIso A B R).hom =
      SSetPair.chainComplexMap (subcomplexUnionExcisionMap A B) R := by
  rw [excisionUnionChainIso.eq_def]
  rfl

variable [CategoryWithHomology C]

/-- Unconditional excision isomorphism on relative homology `Hₙ(A, A ∩ B) ⟶ Hₙ(A ∪ B, B)`. -/
theorem isIso_homologyMap_subcomplexUnionExcisionMap (n : ℕ) :
    IsIso (SSetPair.homologyMap (subcomplexUnionExcisionMap A B) R n) := by
  let _ := isIso_chainComplexMap_subcomplexUnionExcisionMap A B R
  infer_instance

/-- Canonical homology excision isomorphism `Hₙ(A, A ∩ B) ≅ Hₙ(A ∪ B, B)`. -/
def excisionUnionIso (n : ℕ) :
    (SSet.Subcomplex.interPair A B).homology R n ≅ (subcomplexUnionPair A B).homology R n :=
  let _ := isIso_homologyMap_subcomplexUnionExcisionMap A B R n
  asIso (SSetPair.homologyMap (subcomplexUnionExcisionMap A B) R n)

@[simp, grind =]
lemma excisionUnionIso_hom (n : ℕ) :
    (excisionUnionIso A B R n).hom =
      SSetPair.homologyMap (subcomplexUnionExcisionMap A B) R n := by
  rw [excisionUnionIso.eq_def]
  rfl

end ChainHomology

end SubcomplexPairs

section ConnectingAndMayerVietoris

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- **Naturality of the connecting transformation under simplicial excision.**
Along `SSet.Subcomplex.excisionMap A B : interPair A B ⟶ B.pair`, the relative homology
connecting transformation `SSetPair.homologyδNatTrans` commutes with the induced maps on
relative homology `Hₙ(A, A ∩ B) ⟶ Hₙ(X, B)` and subcomplex homology `Hₘ(A ∩ B) ⟶ Hₘ(B)`. -/
@[reassoc]
theorem excisionMap_connectingNatTrans_comm {X : SSet.{w}} (A B : X.Subcomplex)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    SSetPair.homologyMap (SSet.Subcomplex.excisionMap A B) R n ≫
        (SSetPair.homologyδNatTrans R n m h).app B.pair =
      (SSetPair.homologyδNatTrans R n m h).app (SSet.Subcomplex.interPair A B) ≫
        SSet.homologyMap (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) R m := by
  rw [SSetPair.homologyδNatTrans_app, SSetPair.homologyδNatTrans_app]
  have hnat := (SSetPair.homologyδ_naturality (SSet.Subcomplex.excisionMap A B) R n m h).symm
  rwa [SSet.Subcomplex.excisionMap_left] at hnat

/-- Inverse-excision form of `excisionMap_connectingNatTrans_comm` when `A ⊔ B = ⊤`. -/
@[reassoc]
theorem inv_excisionMap_connectingNatTrans_comm {X : SSet.{w}} {A B : X.Subcomplex}
    (hcov : A ⊔ B = ⊤) (n m : ℕ) (h : m + 1 = n := by lia) :
    let _ := SSet.Subcomplex.isIso_homologyMap_excisionMap R hcov n
    inv (SSetPair.homologyMap (SSet.Subcomplex.excisionMap A B) R n) ≫
        (SSetPair.homologyδNatTrans R n m h).app (SSet.Subcomplex.interPair A B) ≫
          SSet.homologyMap (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) R m =
      (SSetPair.homologyδNatTrans R n m h).app B.pair := by
  dsimp only
  let _ := SSet.Subcomplex.isIso_homologyMap_excisionMap R hcov n
  simp only [SSetPair.homologyδNatTrans_app]
  erw [IsIso.inv_comp_eq]
  have hc := (excisionMap_connectingNatTrans_comm R A B n m h).symm
  simp only [SSetPair.homologyδNatTrans_app] at hc
  exact hc

/-- Morphism from the absolute Mayer–Vietoris short exact sequence of `(A ⊓ B, A, B, A ⊔ B)`
to the relative short exact sequence of `(A, A ∩ B)`, inverting excision on `A ∪ B`. -/
def mayerVietorisToExcisionShortComplex {X : SSet.{w}} (A B : X.Subcomplex) :
    ((subcomplexUnion_isPushout A B).map ((SSet.chainComplexFunctor C).obj R)).shortComplex ⟶
      (SSet.Subcomplex.interPair A B).chainComplexShortComplex R where
  τ₁ := 𝟙 _
  τ₂ := biprod.fst
  τ₃ := (subcomplexUnionPair A B).chainComplexπ R ≫ (excisionUnionChainIso A B R).inv
  comm₁₂ := by
    erw [biprod.lift_fst, Category.id_comp]
    rfl
  comm₂₃ := by
    have hg₁ : ((subcomplexUnion_isPushout A B).map
        ((SSet.chainComplexFunctor C).obj R)).shortComplex.g =
        biprod.desc
          (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)) R)
          (SSet.chainComplexMap (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) R) :=
      rfl
    have hg₂ : ((SSet.Subcomplex.interPair A B).chainComplexShortComplex R).g =
        (SSet.Subcomplex.interPair A B).chainComplexπ R := rfl
    rw [hg₁, hg₂]
    apply biprod.hom_ext'
    · erw [biprod.inl_fst_assoc, biprod.inl_desc_assoc, ← Category.assoc]
      have hπ := SSetPair.chainComplexπ_naturality R (subcomplexUnionExcisionMap A B)
      rw [subcomplexUnionExcisionMap_right, ← excisionUnionChainIso_hom] at hπ
      erw [Iso.eq_comp_inv]
      exact hπ.symm
    · erw [biprod.inr_fst_assoc, zero_comp, biprod.inr_desc_assoc]
      have hz : SSet.chainComplexMap
          (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) R ≫
            (subcomplexUnionPair A B).chainComplexπ R = 0 :=
        (subcomplexUnionPair A B).chainComplex_condition R
      erw [← Category.assoc, hz, zero_comp]

@[simp, grind =]
lemma mayerVietorisToExcisionShortComplex_τ₁ {X : SSet.{w}} (A B : X.Subcomplex) :
    (mayerVietorisToExcisionShortComplex R A B).τ₁ = 𝟙 _ := by
  rw [mayerVietorisToExcisionShortComplex.eq_def]

@[simp, grind =]
lemma mayerVietorisToExcisionShortComplex_τ₂ {X : SSet.{w}} (A B : X.Subcomplex) :
    (mayerVietorisToExcisionShortComplex R A B).τ₂ = biprod.fst := by
  rw [mayerVietorisToExcisionShortComplex.eq_def]

@[simp, grind =]
lemma mayerVietorisToExcisionShortComplex_τ₃ {X : SSet.{w}} (A B : X.Subcomplex) :
    (mayerVietorisToExcisionShortComplex R A B).τ₃ =
      (subcomplexUnionPair A B).chainComplexπ R ≫ (excisionUnionChainIso A B R).inv := by
  rw [mayerVietorisToExcisionShortComplex.eq_def]
  rfl

/-- **Factorization of the Mayer–Vietoris connecting morphism through relative homology.**
For arbitrary subcomplexes `A, B : X.Subcomplex`, the Mayer–Vietoris connecting map
`Hₙ(A ∪ B) ⟶ Hₘ(A ∩ B)` factors through `(A ∪ B, B)`, inverse excision to `(A, A ∩ B)`,
and the pair connecting map `(A, A ∩ B).homologyδ`. -/
theorem mayerVietoris_relativeHomology_factor {X : SSet.{w}} (A B : X.Subcomplex)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    SSet.mayerVietorisδ R (subcomplexUnion_isPushout A B) n m h =
      (subcomplexUnionPair A B).homologyπ R n ≫
        (excisionUnionIso A B R n).inv ≫
          (SSet.Subcomplex.interPair A B).homologyδ R n m h := by
  let _ := isIso_chainComplexMap_subcomplexUnionExcisionMap A B R
  let _ := isIso_homologyMap_subcomplexUnionExcisionMap A B R n
  have hnat := HomologicalComplex.HomologySequence.δ_naturality
    (mayerVietorisToExcisionShortComplex R A B)
    (SSet.shortExact_mayerVietorisShortComplex R (subcomplexUnion_isPushout A B))
    ((SSet.Subcomplex.interPair A B).shortExact_chainComplexShortComplex R) n m (by simpa)
  have hτ₁ : HomologicalComplex.homologyMap
      (mayerVietorisToExcisionShortComplex R A B).τ₁ m = 𝟙 _ := by
    rw [mayerVietorisToExcisionShortComplex_τ₁]
    exact HomologicalComplex.homologyMap_id _ m
  have hτ₃ : HomologicalComplex.homologyMap
      (mayerVietorisToExcisionShortComplex R A B).τ₃ n =
      (subcomplexUnionPair A B).homologyπ R n ≫ (excisionUnionIso A B R n).inv := by
    rw [mayerVietorisToExcisionShortComplex_τ₃]
    erw [HomologicalComplex.homologyMap_comp]
    congr 1
    rw [excisionUnionIso.eq_def, excisionUnionChainIso.eq_def]
    exact (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n).map_inv _
  rw [← SSet.mayerVietorisδ_def R (subcomplexUnion_isPushout A B) n m h] at hnat
  erw [hτ₁, Category.comp_id] at hnat
  erw [hnat, hτ₃, Category.assoc]
  rfl

/-- Morphism from the Mayer–Vietoris short exact sequence of a cover `A ⊔ B = ⊤` directly to
`(SSet.Subcomplex.interPair A B).chainComplexShortComplex R`. -/
private def mayerVietorisCoverToExcisionShortComplex {X : SSet.{w}} {A B : X.Subcomplex}
    (hcov : A ⊔ B = ⊤) :
    ((subcomplexCover_isPushout hcov).map
        ((SSet.chainComplexFunctor C).obj R)).shortComplex ⟶
      (SSet.Subcomplex.interPair A B).chainComplexShortComplex R :=
  let _ := SSet.Subcomplex.isIso_chainComplexMap_excisionMap R hcov
  { τ₁ := 𝟙 _
    τ₂ := biprod.fst
    τ₃ := B.pair.chainComplexπ R ≫
      inv (SSetPair.chainComplexMap (SSet.Subcomplex.excisionMap A B) R)
    comm₁₂ := by
      erw [biprod.lift_fst, Category.id_comp]
      rfl
    comm₂₃ := by
      have hg₁ : ((subcomplexCover_isPushout hcov).map
          ((SSet.chainComplexFunctor C).obj R)).shortComplex.g =
          biprod.desc (SSet.chainComplexMap A.ι R) (SSet.chainComplexMap B.ι R) := rfl
      have hg₂ : ((SSet.Subcomplex.interPair A B).chainComplexShortComplex R).g =
          (SSet.Subcomplex.interPair A B).chainComplexπ R := rfl
      rw [hg₁, hg₂]
      apply biprod.hom_ext'
      · erw [biprod.inl_fst_assoc, biprod.inl_desc_assoc, ← Category.assoc]
        have hπ := SSetPair.chainComplexπ_naturality R (SSet.Subcomplex.excisionMap A B)
        rw [SSet.Subcomplex.excisionMap_right] at hπ
        erw [IsIso.eq_comp_inv]
        exact hπ.symm
      · erw [biprod.inr_fst_assoc, zero_comp, biprod.inr_desc_assoc]
        have hz : SSet.chainComplexMap B.ι R ≫ B.pair.chainComplexπ R = 0 :=
          B.pair.chainComplex_condition R
        erw [← Category.assoc, hz, zero_comp] }

/-- **Mayer–Vietoris connecting morphism via excision for a cover `A ⊔ B = ⊤`.**
In any degree `m + 1 = n`, `SSet.mayerVietorisδ` agrees with projection to `Hₙ(X, B)`,
inverse excision to `Hₙ(A, A ∩ B)`, and the relative connecting map `Hₙ(A, A ∩ B) ⟶ Hₘ(A ∩ B)`. -/
theorem mayerVietorisδ_eq_excision {X : SSet.{w}} {A B : X.Subcomplex} (hcov : A ⊔ B = ⊤)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    let _ := SSet.Subcomplex.isIso_homologyMap_excisionMap R hcov n
    SSet.mayerVietorisδ R (subcomplexCover_isPushout hcov) n m h =
      B.pair.homologyπ R n ≫
        inv (SSetPair.homologyMap (SSet.Subcomplex.excisionMap A B) R n) ≫
          (SSet.Subcomplex.interPair A B).homologyδ R n m h := by
  dsimp only
  let _ := SSet.Subcomplex.isIso_chainComplexMap_excisionMap R hcov
  let _ := SSet.Subcomplex.isIso_homologyMap_excisionMap R hcov n
  have hnat := HomologicalComplex.HomologySequence.δ_naturality
    (mayerVietorisCoverToExcisionShortComplex R hcov)
    (SSet.shortExact_mayerVietorisShortComplex R (subcomplexCover_isPushout hcov))
    ((SSet.Subcomplex.interPair A B).shortExact_chainComplexShortComplex R) n m (by simpa)
  have hτ₁ : HomologicalComplex.homologyMap
      (mayerVietorisCoverToExcisionShortComplex R hcov).τ₁ m = 𝟙 _ := by
    rw [mayerVietorisCoverToExcisionShortComplex.eq_def]
    exact HomologicalComplex.homologyMap_id _ m
  have hτ₃ : HomologicalComplex.homologyMap
      (mayerVietorisCoverToExcisionShortComplex R hcov).τ₃ n =
      B.pair.homologyπ R n ≫
        inv (SSetPair.homologyMap (SSet.Subcomplex.excisionMap A B) R n) := by
    rw [mayerVietorisCoverToExcisionShortComplex.eq_def]
    dsimp only
    erw [HomologicalComplex.homologyMap_comp]
    congr 1
    exact (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) n).map_inv _
  rw [← SSet.mayerVietorisδ_def R (subcomplexCover_isPushout hcov) n m h] at hnat
  erw [hτ₁, Category.comp_id] at hnat
  erw [hnat, hτ₃, Category.assoc]
  rfl

/-- Right-side relative pair factorization of the Mayer–Vietoris connecting morphism without
excision: `δ_MV ≫ (i_B)_* = π_{X, B} ≫ δ_{X, B}`. -/
@[reassoc]
theorem mayerVietorisδ_comp_right_eq_homologyπ_δ {X : SSet.{w}} {A B : X.Subcomplex}
    (hcov : A ⊔ B = ⊤) (n m : ℕ) (h : m + 1 = n := by lia) :
    SSet.mayerVietorisδ R (subcomplexCover_isPushout hcov) n m h ≫
        SSet.homologyMap (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) R m =
      B.pair.homologyπ R n ≫ B.pair.homologyδ R n m h := by
  let _ := SSet.Subcomplex.isIso_homologyMap_excisionMap R hcov n
  erw [mayerVietorisδ_eq_excision R hcov n m h, Category.assoc, Category.assoc]
  congr 1
  have hi := inv_excisionMap_connectingNatTrans_comm R hcov n m h
  simp only [SSetPair.homologyδNatTrans_app] at hi
  exact hi

/-- Left-side relative pair factorization of the Mayer–Vietoris connecting morphism:
`δ_MV ≫ (i_A)_* = - (π_{X, A} ≫ δ_{X, A})`. -/
@[reassoc]
theorem mayerVietorisδ_comp_left_eq_neg_homologyπ_δ {X : SSet.{w}} {A B : X.Subcomplex}
    (hcov : A ⊔ B = ⊤) (n m : ℕ) (h : m + 1 = n := by lia) :
    SSet.mayerVietorisδ R (subcomplexCover_isPushout hcov) n m h ≫
        SSet.homologyMap (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)) R m =
      -(A.pair.homologyπ R n ≫ A.pair.homologyδ R n m h) := by
  let ψ :
      ((subcomplexCover_isPushout hcov).map
          ((SSet.chainComplexFunctor C).obj R)).shortComplex ⟶
        A.pair.chainComplexShortComplex R :=
    { τ₁ := -SSet.chainComplexMap (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)) R
      τ₂ := biprod.snd ≫ SSet.chainComplexMap B.ι R
      τ₃ := A.pair.chainComplexπ R
      comm₁₂ := by
        erw [biprod.lift_snd_assoc, Preadditive.neg_comp, Preadditive.neg_comp]
        congr 1
        erw [← ((SSet.chainComplexFunctor C).obj R).map_comp,
          ← ((SSet.chainComplexFunctor C).obj R).map_comp]
        rfl
      comm₂₃ := by
        have hg₁ : ((subcomplexCover_isPushout hcov).map
            ((SSet.chainComplexFunctor C).obj R)).shortComplex.g =
            biprod.desc (SSet.chainComplexMap A.ι R) (SSet.chainComplexMap B.ι R) := rfl
        have hg₂ : (A.pair.chainComplexShortComplex R).g = A.pair.chainComplexπ R := rfl
        rw [hg₁, hg₂]
        erw [Category.assoc]
        apply biprod.hom_ext'
        · erw [biprod.inl_snd_assoc, zero_comp, biprod.inl_desc_assoc]
          exact (A.pair.chainComplex_condition R).symm
        · erw [biprod.inr_snd_assoc, biprod.inr_desc_assoc]
          rfl }
  have hnat := HomologicalComplex.HomologySequence.δ_naturality ψ
    (SSet.shortExact_mayerVietorisShortComplex R (subcomplexCover_isPushout hcov))
    (A.pair.shortExact_chainComplexShortComplex R) n m (by simpa)
  have hτ₁ : HomologicalComplex.homologyMap ψ.τ₁ m =
      -SSet.homologyMap (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)) R m :=
    HomologicalComplex.homologyMap_neg _ m
  have hτ₃ : HomologicalComplex.homologyMap ψ.τ₃ n = A.pair.homologyπ R n := rfl
  rw [← SSet.mayerVietorisδ_def R (subcomplexCover_isPushout hcov) n m h] at hnat
  erw [hτ₁, hτ₃, Preadditive.comp_neg] at hnat
  exact neg_eq_iff_eq_neg.mp hnat

/-- Relative Mayer–Vietoris biproduct isomorphism for a cover `A ⊔ B = ⊤`:
`Hₙ(X, A ∩ B) ≅ Hₙ(X, A) ⊞ Hₙ(X, B)` induced by the pair inclusions. -/
theorem mayerVietorisCover_relativeBiprodIso {X : SSet.{w}} {A B : X.Subcomplex}
    (hcov : A ⊔ B = ⊤) (n : ℕ) :
    IsIso (SSetPair.mayerVietorisToBiprod R
      (SSetPair.homMk (X := (A ⊓ B).pair) (Y := A.pair)
        (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)) (𝟙 X) rfl)
      (SSetPair.homMk (X := (A ⊓ B).pair) (Y := B.pair)
        (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) (𝟙 X) rfl) n) := by
  let t : (A ⊓ B).pair ⟶ A.pair :=
    SSetPair.homMk (SSet.Subcomplex.homOfLE inf_le_left) (𝟙 X) rfl
  let l : (A ⊓ B).pair ⟶ B.pair :=
    SSetPair.homMk (SSet.Subcomplex.homOfLE inf_le_right) (𝟙 X) rfl
  let r : A.pair ⟶ (A ⊔ B).pair :=
    SSetPair.homMk (SSet.Subcomplex.homOfLE le_sup_left) (𝟙 X) rfl
  let b : B.pair ⟶ (A ⊔ B).pair :=
    SSetPair.homMk (SSet.Subcomplex.homOfLE le_sup_right) (𝟙 X) rfl
  have _ : Mono t.left := inferInstanceAs (Mono (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A)))
  have _ : Mono t.right := inferInstanceAs (Mono (𝟙 X))
  have sqL : IsPushout t.left l.left r.left b.left := subcomplexUnion_isPushout A B
  have sqR : IsPushout t.right l.right r.right b.right := IsPushout.id_horiz (𝟙 X)
  have htop : IsIso (A ⊔ B).pair.hom := by
    change IsIso (A ⊔ B).ι
    rw [hcov]
    infer_instance
  have hzP₄ : ∀ k : ℕ, IsZero ((A ⊔ B).pair.homology R k) := fun k ↦ by
    have hzc : IsZero ((A ⊔ B).pair.chainComplex R) := SSetPair.isZero_chainComplex (A ⊔ B).pair R
    change IsZero ((HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) k).obj
      ((A ⊔ B).pair.chainComplex R))
    exact (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) k).map_isZero hzc
  have hmono : Mono (SSetPair.mayerVietorisToBiprod R t l n) := by
    have hex1 := SSetPair.mayerVietoris_exact₁ R sqL sqR (n + 1) n rfl
    exact hex1.mono_g ((hzP₄ (n + 1)).eq_of_src _ _)
  have hepi : Epi (SSetPair.mayerVietorisToBiprod R t l n) := by
    have hex2 := SSetPair.mayerVietoris_exact₂ R sqL sqR n
    exact hex2.epi_f ((hzP₄ n).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Compatibility of `SSet.mayerVietorisFromBiprod` with projection to `(A ∪ B, B)` and
unconditional excision `(A, A ∩ B) ≅ (A ∪ B, B)`. -/
theorem mayerVietorisFromBiprod_union_comp_homologyπ {X : SSet.{w}} (A B : X.Subcomplex)
    (n : ℕ) :
    SSet.mayerVietorisFromBiprod R
        (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
        (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) n ≫
      (subcomplexUnionPair A B).homologyπ R n =
      biprod.desc
        ((SSet.Subcomplex.interPair A B).homologyπ R n ≫ (excisionUnionIso A B R n).hom)
        0 := by
  apply biprod.hom_ext'
  · erw [biprod.inl_desc, SSet.inl_mayerVietorisFromBiprod_assoc, excisionUnionIso_hom]
    have hnat := SSetPair.homologyπ_naturality (subcomplexUnionExcisionMap A B) R n
    rwa [subcomplexUnionExcisionMap_right] at hnat
  · erw [biprod.inr_desc, SSet.inr_mayerVietorisFromBiprod_assoc]
    exact (subcomplexUnionPair A B).homologyMap_hom_homologyπ R n

/-- Compatibility of `SSet.mayerVietorisFromBiprod` for a cover `(A, B)` with relative projection
to `(X, B)` and `SSet.Subcomplex.excisionMap A B`. -/
theorem mayerVietorisFromBiprod_cover_comp_homologyπ {X : SSet.{w}} (A B : X.Subcomplex)
    (n : ℕ) :
    SSet.mayerVietorisFromBiprod R A.ι B.ι n ≫ B.pair.homologyπ R n =
      biprod.desc
        ((SSet.Subcomplex.interPair A B).homologyπ R n ≫
          SSetPair.homologyMap (SSet.Subcomplex.excisionMap A B) R n)
        0 := by
  apply biprod.hom_ext'
  · erw [biprod.inl_desc, SSet.inl_mayerVietorisFromBiprod_assoc]
    have hnat := SSetPair.homologyπ_naturality (SSet.Subcomplex.excisionMap A B) R n
    rwa [SSet.Subcomplex.excisionMap_right] at hnat
  · erw [biprod.inr_desc, SSet.inr_mayerVietorisFromBiprod_assoc]
    exact B.pair.homologyMap_hom_homologyπ R n

/-- Composition of `SSet.mayerVietorisFromBiprod` with the excision factorization of the
Mayer–Vietoris connecting morphism vanishes and forms an exact sequence. -/
theorem mayerVietoris_fromBiprod_comp_relativeHomology_factor {X : SSet.{w}}
    (A B : X.Subcomplex) (n m : ℕ) (h : m + 1 = n := by lia) :
    SSet.mayerVietorisFromBiprod R
        (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
        (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) n ≫
      ((subcomplexUnionPair A B).homologyπ R n ≫
        (excisionUnionIso A B R n).inv ≫
          (SSet.Subcomplex.interPair A B).homologyδ R n m h) = 0 := by
  erw [← mayerVietoris_relativeHomology_factor R A B n m h]
  exact SSet.mayerVietorisFromBiprod_δ R (subcomplexUnion_isPushout A B) n m h

/-- Exactness at `Hₙ(A ∪ B)` of the Mayer–Vietoris sequence expressed via relative homology and
excision `(A, A ∩ B) ≅ (A ∪ B, B)`. -/
theorem mayerVietoris_relativeHomology_factor_exact₃ {X : SSet.{w}} (A B : X.Subcomplex)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk
      (SSet.mayerVietorisFromBiprod R
        (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
        (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) n)
      ((subcomplexUnionPair A B).homologyπ R n ≫
        (excisionUnionIso A B R n).inv ≫
          (SSet.Subcomplex.interPair A B).homologyδ R n m h)
      (mayerVietoris_fromBiprod_comp_relativeHomology_factor R A B n m h)).Exact := by
  let S₁ : ShortComplex C := ShortComplex.mk
    (SSet.mayerVietorisFromBiprod R
      (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
      (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) n)
    (SSet.mayerVietorisδ R (subcomplexUnion_isPushout A B) n m h)
    (SSet.mayerVietorisFromBiprod_δ R (subcomplexUnion_isPushout A B) n m h)
  have e : S₁ ≅ ShortComplex.mk
      (SSet.mayerVietorisFromBiprod R
        (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B))
        (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)) n)
      ((subcomplexUnionPair A B).homologyπ R n ≫
        (excisionUnionIso A B R n).inv ≫
          (SSet.Subcomplex.interPair A B).homologyδ R n m h)
      (mayerVietoris_fromBiprod_comp_relativeHomology_factor R A B n m h) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [S₁])
      (by
        dsimp [S₁]
        erw [Category.id_comp, Category.comp_id]
        exact (mayerVietoris_relativeHomology_factor R A B n m h).symm)
  exact ShortComplex.exact_of_iso e
    (SSet.mayerVietoris_exact₃ R (subcomplexUnion_isPushout A B) n m h)

/-- Composition of the excision factorization of `SSet.mayerVietorisδ` with
`SSet.mayerVietorisToBiprod` vanishes. -/
theorem mayerVietoris_relativeHomology_factor_comp_toBiprod {X : SSet.{w}}
    (A B : X.Subcomplex) (n m : ℕ) (h : m + 1 = n := by lia) :
    ((subcomplexUnionPair A B).homologyπ R n ≫
        (excisionUnionIso A B R n).inv ≫
          (SSet.Subcomplex.interPair A B).homologyδ R n m h) ≫
      SSet.mayerVietorisToBiprod R
        (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
        (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) m = 0 := by
  erw [← mayerVietoris_relativeHomology_factor R A B n m h]
  exact SSet.mayerVietorisδ_toBiprod R (subcomplexUnion_isPushout A B) n m h

/-- Exactness at `Hₘ(A ∩ B)` of the Mayer–Vietoris sequence expressed via relative homology and
excision `(A, A ∩ B) ≅ (A ∪ B, B)`. -/
theorem mayerVietoris_relativeHomology_factor_exact₁ {X : SSet.{w}} (A B : X.Subcomplex)
    (n m : ℕ) (h : m + 1 = n := by lia) :
    (ShortComplex.mk
      ((subcomplexUnionPair A B).homologyπ R n ≫
        (excisionUnionIso A B R n).inv ≫
          (SSet.Subcomplex.interPair A B).homologyδ R n m h)
      (SSet.mayerVietorisToBiprod R
        (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
        (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) m)
      (mayerVietoris_relativeHomology_factor_comp_toBiprod R A B n m h)).Exact := by
  let S₁ : ShortComplex C := ShortComplex.mk
    (SSet.mayerVietorisδ R (subcomplexUnion_isPushout A B) n m h)
    (SSet.mayerVietorisToBiprod R
      (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
      (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) m)
    (SSet.mayerVietorisδ_toBiprod R (subcomplexUnion_isPushout A B) n m h)
  have e : S₁ ≅ ShortComplex.mk
      ((subcomplexUnionPair A B).homologyπ R n ≫
        (excisionUnionIso A B R n).inv ≫
          (SSet.Subcomplex.interPair A B).homologyδ R n m h)
      (SSet.mayerVietorisToBiprod R
        (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
        (SSet.Subcomplex.homOfLE (inf_le_right : A ⊓ B ≤ B)) m)
      (mayerVietoris_relativeHomology_factor_comp_toBiprod R A B n m h) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        dsimp [S₁]
        erw [Category.id_comp, Category.comp_id]
        exact (mayerVietoris_relativeHomology_factor R A B n m h).symm)
      (by
        dsimp [S₁]
        erw [Category.id_comp, Category.comp_id])
  exact ShortComplex.exact_of_iso e
    (SSet.mayerVietoris_exact₁ R (subcomplexUnion_isPushout A B) n m h)

end ConnectingAndMayerVietoris

section RetractSplitting

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] (R : C)

/-- A simplicial retraction `r : P.right ⟶ P.left` (`P.hom ≫ r = 𝟙 P.left`) induces a splitting
of the short exact sequence `0 ⟶ C(P.left; R) ⟶ C(P.right; R) ⟶ C(P; R) ⟶ 0` of chain
complexes. -/
def retractPairRelativeChainSplitting {P : SSetPair.{w}} (r : P.right ⟶ P.left)
    (hr : P.hom ≫ r = 𝟙 P.left) :
    (P.chainComplexShortComplex R).Splitting :=
  ShortComplex.Splitting.ofExactOfRetraction
    (P.chainComplexShortComplex R)
    (P.shortExact_chainComplexShortComplex R).exact
    (SSet.chainComplexMap r R)
    (by
      change SSet.chainComplexMap P.hom R ≫ SSet.chainComplexMap r R = _
      erw [← ((SSet.chainComplexFunctor C).obj R).map_comp, hr,
        ((SSet.chainComplexFunctor C).obj R).map_id])
    (P.shortExact_chainComplexShortComplex R).epi_g

@[simp, grind =]
lemma retractPairRelativeChainSplitting_r {P : SSetPair.{w}} (r : P.right ⟶ P.left)
    (hr : P.hom ≫ r = 𝟙 P.left) :
    (retractPairRelativeChainSplitting R r hr).r = SSet.chainComplexMap r R := by
  rw [retractPairRelativeChainSplitting.eq_def]
  rfl

/-- For a retract pair `P.hom ≫ r = 𝟙 P.left`, every connecting morphism `P.homologyδ R n m h`
vanishes. -/
theorem retractPair_homologyδ_eq_zero {P : SSetPair.{w}} (r : P.right ⟶ P.left)
    (hr : P.hom ≫ r = 𝟙 P.left) (n m : ℕ) (h : m + 1 = n := by lia) :
    P.homologyδ R n m h = 0 := by
  have : IsSplitMono (SSet.homologyMap P.hom R m) := IsSplitMono.mk'
    { retraction := SSet.homologyMap r R m
      id := by
        rw [← SSet.homologyMap_comp, hr]
        exact SSet.homologyMap_id P.left R m }
  rw [← cancel_mono (SSet.homologyMap P.hom R m), zero_comp]
  exact P.homologyδ_comp R n m h

/-- The homology short complex of a retract pair in degree `n`. -/
abbrev retractPairHomologyShortComplex (P : SSetPair.{w}) (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (SSet.homologyMap P.hom R n) (P.homologyπ R n)
    (P.homologyMap_hom_homologyπ R n)

/-- Canonical splitting of `0 ⟶ Hₙ(P.left; R) ⟶ Hₙ(P.right; R) ⟶ Hₙ(P; R) ⟶ 0` induced by
a simplicial retraction `r : P.right ⟶ P.left`. -/
def retractPairRelativeHomologySplitting {P : SSetPair.{w}} (r : P.right ⟶ P.left)
    (hr : P.hom ≫ r = 𝟙 P.left) (n : ℕ) :
    (retractPairHomologyShortComplex R P n).Splitting where
  r := SSet.homologyMap r R n
  s := HomologicalComplex.homologyMap (retractPairRelativeChainSplitting R r hr).s n
  id := by
    have hid := (retractPairRelativeChainSplitting R r hr).id
    have hcomp := congrArg (fun f ↦ HomologicalComplex.homologyMap f n) hid
    rw [HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at hcomp
    exact hcomp
  f_r := by
    change SSet.homologyMap P.hom R n ≫ SSet.homologyMap r R n = 𝟙 _
    rw [← SSet.homologyMap_comp, hr]
    exact SSet.homologyMap_id P.left R n
  s_g := by
    have hsg := (retractPairRelativeChainSplitting R r hr).s_g
    rw [← HomologicalComplex.homologyMap_comp, hsg, HomologicalComplex.homologyMap_id]

@[simp, grind =]
lemma retractPairRelativeHomologySplitting_r {P : SSetPair.{w}} (r : P.right ⟶ P.left)
    (hr : P.hom ≫ r = 𝟙 P.left) (n : ℕ) :
    (retractPairRelativeHomologySplitting R r hr n).r = SSet.homologyMap r R n := by
  rw [retractPairRelativeHomologySplitting.eq_def]

/-- **Splitting of relative homology for a retract pair.**
If `r : P.right ⟶ P.left` is a simplicial retraction (`P.hom ≫ r = 𝟙 P.left`), then for every
degree `n`, the homology sequence `0 ⟶ Hₙ(P.left; R) ⟶ Hₙ(P.right; R) ⟶ Hₙ(P; R) ⟶ 0` is short
exact and admits a splitting with retraction `SSet.homologyMap r R n`. -/
theorem retractPair_relativeHomology_splits {P : SSetPair.{w}} (r : P.right ⟶ P.left)
    (hr : P.hom ≫ r = 𝟙 P.left) (n : ℕ) :
    (retractPairHomologyShortComplex R P n).ShortExact ∧
      ∃ s : (retractPairHomologyShortComplex R P n).Splitting,
        s.r = SSet.homologyMap r R n :=
  let s := retractPairRelativeHomologySplitting R r hr n
  ⟨s.shortExact, s, retractPairRelativeHomologySplitting_r R r hr n⟩

/-- Canonical direct-sum decomposition `Hₙ(P.right; R) ≅ Hₙ(P.left; R) ⊞ Hₙ(P; R)` for a
retract pair `P.hom ≫ r = 𝟙 P.left`. -/
def retractPairRelativeHomologyIsoBiprod {P : SSetPair.{w}} (r : P.right ⟶ P.left)
    (hr : P.hom ≫ r = 𝟙 P.left) (n : ℕ) :
    P.right.homology R n ≅ P.left.homology R n ⊞ P.homology R n :=
  (retractPairRelativeHomologySplitting R r hr n).isoBinaryBiproduct

/-- Global chain-complex retract presenting `C(P; R)` as a chain-level retract of `C(P.right;
R)` whenever `r : P.right ⟶ P.left` is a simplicial retraction of `P`. -/
def retractPairChainComplexRetract {P : SSetPair.{w}} (r : P.right ⟶ P.left)
    (hr : P.hom ≫ r = 𝟙 P.left) :
    Retract (P.chainComplex R) (P.right.chainComplex R) where
  i := (retractPairRelativeChainSplitting R r hr).s
  r := P.chainComplexπ R
  retract := (retractPairRelativeChainSplitting R r hr).s_g

@[simp, grind =]
lemma retractPairChainComplexRetract_i {P : SSetPair.{w}} (r : P.right ⟶ P.left)
    (hr : P.hom ≫ r = 𝟙 P.left) :
    (retractPairChainComplexRetract R r hr).i =
      (retractPairRelativeChainSplitting R r hr).s := by
  rw [retractPairChainComplexRetract.eq_def]

@[simp, grind =]
lemma retractPairChainComplexRetract_r {P : SSetPair.{w}} (r : P.right ⟶ P.left)
    (hr : P.hom ≫ r = 𝟙 P.left) :
    (retractPairChainComplexRetract R r hr).r = P.chainComplexπ R := by
  rw [retractPairChainComplexRetract.eq_def]

/-- Compatibility between `SSetPair.chainComplexXRetract` (the degreewise chain splitting of any
pair) and the global chain splitting `retractPairRelativeChainSplitting` induced by a simplicial
retraction `r : P.right ⟶ P.left`: both witness retracts of `(P.chainComplex R).X n`, and
`(SSetPair.chainComplexXRetract R P n).i` decomposes along `r` and
`retractPairChainComplexRetract`. -/
theorem retractPair_chainComplexXRetract_compat {P : SSetPair.{w}} (r : P.right ⟶ P.left)
    (hr : P.hom ≫ r = 𝟙 P.left) (n : ℕ) :
    (SSetPair.chainComplexXRetract R P n).i ≫ (SSetPair.chainComplexXRetract R P n).r =
        𝟙 ((P.chainComplex R).X n) ∧
      (retractPairChainComplexRetract R r hr).i.f n ≫
          (retractPairChainComplexRetract R r hr).r.f n =
        𝟙 ((P.chainComplex R).X n) ∧
      (SSetPair.chainComplexXRetract R P n).i =
        ((SSetPair.chainComplexXRetract R P n).i ≫ (SSet.chainComplexMap r R).f n) ≫
            (SSet.chainComplexMap P.hom R).f n +
          ((SSetPair.chainComplexXRetract R P n).i ≫ (P.chainComplexπ R).f n) ≫
            (retractPairRelativeChainSplitting R r hr).s.f n := by
  refine ⟨(SSetPair.chainComplexXRetract R P n).retract, ?_, ?_⟩
  · simpa [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      congrArg (fun f ↦ HomologicalComplex.Hom.f f n)
        (retractPairChainComplexRetract R r hr).retract
  · have hid :
        ((retractPairRelativeChainSplitting R r hr).r ≫
            (P.chainComplexShortComplex R).f).f n +
          ((P.chainComplexShortComplex R).g ≫
            (retractPairRelativeChainSplitting R r hr).s).f n =
          𝟙 ((P.chainComplexShortComplex R).X₂.X n) := by
      simpa [HomologicalComplex.id_f] using
        congrArg (fun f ↦ HomologicalComplex.Hom.f f n)
          (retractPairRelativeChainSplitting R r hr).id
    have hcomp := congrArg ((SSetPair.chainComplexXRetract R P n).i ≫ ·) hid
    erw [Category.comp_id, Preadditive.comp_add] at hcomp
    have h1 :
        (SSetPair.chainComplexXRetract R P n).i ≫
            ((retractPairRelativeChainSplitting R r hr).r ≫
              (P.chainComplexShortComplex R).f).f n =
          ((SSetPair.chainComplexXRetract R P n).i ≫ (SSet.chainComplexMap r R).f n) ≫
            (SSet.chainComplexMap P.hom R).f n := by
      rw [HomologicalComplex.comp_f, retractPairRelativeChainSplitting_r, Category.assoc]
    have h2 :
        (SSetPair.chainComplexXRetract R P n).i ≫
            ((P.chainComplexShortComplex R).g ≫
              (retractPairRelativeChainSplitting R r hr).s).f n =
          ((SSetPair.chainComplexXRetract R P n).i ≫ (P.chainComplexπ R).f n) ≫
            (retractPairRelativeChainSplitting R r hr).s.f n := by
      rw [HomologicalComplex.comp_f, Category.assoc]
    rw [h1, h2] at hcomp
    exact hcomp.symm

/-- Split short-exact homology decomposition for a subcomplex filtration step `A ≤ B` admitting a
simplicial retraction `r : B ⟶ A`. -/
theorem subcomplexFiltration_relativeHomology_splits {X : SSet.{w}} {A B : X.Subcomplex}
    (hAB : A ≤ B) (r : (B : SSet.{w}) ⟶ (A : SSet.{w}))
    (hr : SSet.Subcomplex.homOfLE hAB ≫ r = 𝟙 (A : SSet.{w})) (n : ℕ) :
    let P := SSetPair.of (SSet.Subcomplex.homOfLE hAB)
    (retractPairHomologyShortComplex R P n).ShortExact ∧
      (∀ m (hm : m + 1 = n), P.homologyδ R n m hm = 0) ∧
      Nonempty (P.right.homology R n ≅ P.left.homology R n ⊞ P.homology R n) := by
  let P := SSetPair.of (SSet.Subcomplex.homOfLE hAB)
  exact ⟨(retractPair_relativeHomology_splits R (P := P) r hr n).1,
    fun m hm ↦ retractPair_homologyδ_eq_zero R (P := P) r hr n m hm,
    ⟨retractPairRelativeHomologyIsoBiprod R (P := P) r hr n⟩⟩

end RetractSplitting

section ModuleCatEuler

variable {k : Type*} [DivisionRing k]

private lemma homologyEulerChar_eq_of_quasiIso
    {K L : ChainComplex (ModuleCat.{v} k) ℕ} (f : K ⟶ L) [QuasiIso f] :
    K.homologyEulerChar = L.homologyEulerChar := by
  simp only [HomologicalComplex.homologyEulerChar, GradedObject.eulerChar]
  congr 1
  ext n
  have e : K.homology n ≅ L.homology n := asIso (HomologicalComplex.homologyMap f n)
  rw [e.toLinearEquiv.finrank_eq]

/-- Additive functor isomorphism on binary biproducts `(K ⊞ L).homology n ≅ K.homology n ⊞
L.homology n`. -/
private def homologyBiprodIso (K L : ChainComplex (ModuleCat.{v} k) ℕ) (n : ℕ) :
    (K ⊞ L).homology n ≅ K.homology n ⊞ L.homology n where
  hom := biprod.lift (HomologicalComplex.homologyMap biprod.fst n)
    (HomologicalComplex.homologyMap biprod.snd n)
  inv := biprod.desc (HomologicalComplex.homologyMap biprod.inl n)
    (HomologicalComplex.homologyMap biprod.inr n)
  hom_inv_id := by
    rw [biprod.lift_desc, ← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_add,
      biprod.total, HomologicalComplex.homologyMap_id]
  inv_hom_id := by
    apply biprod.hom_ext
    · apply biprod.hom_ext'
      · simp [← HomologicalComplex.homologyMap_comp]
      · simp [← HomologicalComplex.homologyMap_comp]
    · apply biprod.hom_ext'
      · simp [← HomologicalComplex.homologyMap_comp]
      · simp [← HomologicalComplex.homologyMap_comp]

/-- Homology Euler characteristic of a biproduct of two finite chain complexes of homology is the
sum of their homology Euler characteristics. -/
private theorem homologyEulerChar_biprod_of_eventually_isZero
    (K L : ChainComplex (ModuleCat.{v} k) ℕ)
    (hKf : ∀ n, Module.Finite k (K.homology n))
    (hLf : ∀ n, Module.Finite k (L.homology n))
    {N : ℕ} (hKN : ∀ n ≥ N, IsZero (K.homology n))
    (hLN : ∀ n ≥ N, IsZero (L.homology n)) :
    (K ⊞ L).homologyEulerChar = K.homologyEulerChar + L.homologyEulerChar := by
  let he := homologyBiprodIso K L
  have hKLf : ∀ n, Module.Finite k ((K ⊞ L).homology n) := fun n ↦ by
    let _ := hKf n
    let _ := hLf n
    have _ : Module.Finite k (K.homology n × L.homology n) := inferInstance
    exact Module.Finite.equiv
      ((he n ≪≫ ModuleCat.biprodIsoProd (K.homology n) (L.homology n)).toLinearEquiv.symm)
  have hKLN : ∀ n ≥ N, IsZero ((K ⊞ L).homology n) := fun n hn ↦ by
    refine IsZero.of_iso ?_ (he n)
    rw [IsZero.iff_id_eq_zero]
    apply biprod.hom_ext'
    · exact (hKN n hn).eq_of_src _ _
    · exact (hLN n hn).eq_of_src _ _
  rw [HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset K
      (Finset.range N) ((GradedObject.finrankSupport_subset_iff _ _).2 fun n hn ↦
        ModuleCat.finrank_eq_zero_of_isZero (hKN n (by simpa using hn))),
    HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset L
      (Finset.range N) ((GradedObject.finrankSupport_subset_iff _ _).2 fun n hn ↦
        ModuleCat.finrank_eq_zero_of_isZero (hLN n (by simpa using hn))),
    HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset (K ⊞ L)
      (Finset.range N) ((GradedObject.finrankSupport_subset_iff _ _).2 fun n hn ↦
        ModuleCat.finrank_eq_zero_of_isZero (hKLN n (by simpa using hn)))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hrank : Module.finrank k ((K ⊞ L).homology n) =
      Module.finrank k (K.homology n) + Module.finrank k (L.homology n) := by
    let _ := hKf n
    let _ := hLf n
    have hsplit : (ShortComplex.mk (biprod.inl : K.homology n ⟶ K.homology n ⊞ L.homology n)
        biprod.snd biprod.inl_snd).Splitting :=
      { r := biprod.fst
        s := biprod.inr
        id := biprod.total
        f_r := biprod.inl_fst
        s_g := biprod.inr_snd }
    have _ : Module.Finite k (K.homology n × L.homology n) := inferInstance
    have _ : Module.Finite k ↑(K.homology n ⊞ L.homology n) :=
      Module.Finite.equiv (ModuleCat.biprodIsoProd (K.homology n) (L.homology n)).toLinearEquiv.symm
    have hadd := hsplit.shortExact.moduleCat_finrank_eq_add
    rw [(he n).toLinearEquiv.finrank_eq]
    exact hadd
  rw [hrank]
  push_cast
  ring

/-- Alternating-sum rank-nullity telescope on the homology long exact sequence of a short exact
sequence of `ℕ`-indexed chain complexes over a division ring `k`. -/
private theorem sum_range_finrank_homology_add_of_shortExact
    {S : ShortComplex (ChainComplex (ModuleCat.{v} k) ℕ)} (hS : S.ShortExact)
    (h₁ : ∀ n, Module.Finite k (S.X₁.homology n))
    (h₂ : ∀ n, Module.Finite k (S.X₂.homology n))
    (h₃ : ∀ n, Module.Finite k (S.X₃.homology n)) (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * Module.finrank k (S.X₁.homology i)) -
        (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * Module.finrank k (S.X₂.homology i)) +
        (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * Module.finrank k (S.X₃.homology i)) =
      (-1 : ℤ) ^ n *
        Module.finrank k (LinearMap.range (hS.δ (n + 1) n rfl).hom) := by
  let d : ℕ → ℤ := fun i ↦ Module.finrank k (LinearMap.range (hS.δ (i + 1) i rfl).hom)
  have step : ∀ i : ℕ,
      (Module.finrank k (S.X₁.homology i) : ℤ) - Module.finrank k (S.X₂.homology i) +
          Module.finrank k (S.X₃.homology i) =
        d i + if hi : 0 < i then d (i - 1) else 0 := by
    intro i
    let fᵢ := HomologicalComplex.homologyMap S.f i
    let gᵢ := HomologicalComplex.homologyMap S.g i
    let _ := h₁ i
    let _ := h₂ i
    let _ := h₃ i
    have hex1 := (hS.homology_exact₁ (i + 1) i rfl).moduleCat_range_eq_ker
    have hex2 := (hS.homology_exact₂ i).moduleCat_range_eq_ker
    dsimp only at hex1 hex2
    have hr1 : Module.finrank k (S.X₁.homology i) =
        Module.finrank k (LinearMap.range (hS.δ (i + 1) i rfl).hom) +
          Module.finrank k (LinearMap.range fᵢ.hom) := by
      have hk := LinearMap.finrank_range_add_finrank_ker fᵢ.hom
      rw [← hex1] at hk
      exact hk.symm.trans (add_comm _ _)
    have hr2 : Module.finrank k (S.X₂.homology i) =
        Module.finrank k (LinearMap.range fᵢ.hom) +
          Module.finrank k (LinearMap.range gᵢ.hom) := by
      have hk := LinearMap.finrank_range_add_finrank_ker gᵢ.hom
      rw [← hex2] at hk
      exact hk.symm.trans (add_comm _ _)
    cases i with
    | zero =>
      have _ : Epi S.g := hS.epi_g
      have _ : Epi (S.g.f 0) := inferInstance
      have hepi : Epi (HomologicalComplex.homologyMap S.g 0) :=
        HomologicalComplex.epi_homologyMap_of_epi_of_not_rel S.g 0 (by simp)
      have hsurj : Function.Surjective gᵢ.hom := (ModuleCat.epi_iff_surjective _).1 hepi
      have hrange : LinearMap.range gᵢ.hom = ⊤ := LinearMap.range_eq_top.2 hsurj
      have hr3 : Module.finrank k (S.X₃.homology 0) =
          Module.finrank k (LinearMap.range gᵢ.hom) := by
        rw [hrange, finrank_top]
      simp only [d, lt_self_iff_false, ↓reduceDIte] at hr1 hr2 hr3 ⊢
      omega
    | succ j =>
      have hex3 := (hS.homology_exact₃ (j + 1) j rfl).moduleCat_range_eq_ker
      dsimp only at hex3
      have hr3 : Module.finrank k (S.X₃.homology (j + 1)) =
          Module.finrank k (LinearMap.range gᵢ.hom) +
            Module.finrank k (LinearMap.range (hS.δ (j + 1) j rfl).hom) := by
        have hk := LinearMap.finrank_range_add_finrank_ker (hS.δ (j + 1) j rfl).hom
        rw [← hex3] at hk
        exact hk.symm.trans (add_comm _ _)
      simp only [d, Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at hr1 hr2 hr3 ⊢
      omega
  change (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * Module.finrank k (S.X₁.homology i)) -
      (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * Module.finrank k (S.X₂.homology i)) +
      (∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * Module.finrank k (S.X₃.homology i)) =
    (-1 : ℤ) ^ n * d n
  induction n with
  | zero =>
    have s0 := step 0
    simp only [lt_self_iff_false, ↓reduceDIte] at s0
    simpa using s0
  | succ m ih =>
    rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1),
      Finset.sum_range_succ _ (m + 1)]
    have sm := step (m + 1)
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at sm
    have hpow : (-1 : ℤ) ^ (m + 1) = -(-1 : ℤ) ^ m := by ring
    calc
      (∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * Module.finrank k (S.X₁.homology i) +
            (-1 : ℤ) ^ (m + 1) * Module.finrank k (S.X₁.homology (m + 1))) -
          (∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * Module.finrank k (S.X₂.homology i) +
            (-1 : ℤ) ^ (m + 1) * Module.finrank k (S.X₂.homology (m + 1))) +
          (∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * Module.finrank k (S.X₃.homology i) +
            (-1 : ℤ) ^ (m + 1) * Module.finrank k (S.X₃.homology (m + 1)))
        = ((∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * Module.finrank k (S.X₁.homology i)) -
            (∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * Module.finrank k (S.X₂.homology i)) +
            (∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * Module.finrank k (S.X₃.homology i))) +
          (-1 : ℤ) ^ (m + 1) *
            ((Module.finrank k (S.X₁.homology (m + 1)) : ℤ) -
              Module.finrank k (S.X₂.homology (m + 1)) +
              Module.finrank k (S.X₃.homology (m + 1))) := by ring
      _ = (-1 : ℤ) ^ m * d m + (-1 : ℤ) ^ (m + 1) * (d (m + 1) + d m) := by rw [ih, sm]
      _ = (-1 : ℤ) ^ (m + 1) * d (m + 1) := by
          rw [hpow]
          ring

/-- Additivity of homology Euler characteristic along a short exact sequence of chain complexes
whose homology groups are finite-dimensional and vanish in large degrees. -/
private theorem homologyEulerChar_add_of_shortExact
    {S : ShortComplex (ChainComplex (ModuleCat.{v} k) ℕ)} (hS : S.ShortExact)
    (h₁ : ∀ n, Module.Finite k (S.X₁.homology n))
    (h₂ : ∀ n, Module.Finite k (S.X₂.homology n))
    (h₃ : ∀ n, Module.Finite k (S.X₃.homology n))
    {N : ℕ} (hz₁ : ∀ n ≥ N, IsZero (S.X₁.homology n))
    (hz₂ : ∀ n ≥ N, IsZero (S.X₂.homology n))
    (hz₃ : ∀ n ≥ N, IsZero (S.X₃.homology n)) :
    S.X₂.homologyEulerChar = S.X₁.homologyEulerChar + S.X₃.homologyEulerChar := by
  have ht := sum_range_finrank_homology_add_of_shortExact hS h₁ h₂ h₃ N
  have hδ0 : hS.δ (N + 1) N rfl = 0 := (hz₃ (N + 1) (Nat.le_succ N)).eq_of_src _ _
  rw [hδ0, ModuleCat.hom_zero, LinearMap.range_zero, finrank_bot, Nat.cast_zero, mul_zero] at ht
  rw [HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset S.X₁
      (Finset.range (N + 1)) ((GradedObject.finrankSupport_subset_iff _ _).2 fun n hn ↦
        ModuleCat.finrank_eq_zero_of_isZero (hz₁ n (by simp at hn; omega))),
    HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset S.X₂
      (Finset.range (N + 1)) ((GradedObject.finrankSupport_subset_iff _ _).2 fun n hn ↦
        ModuleCat.finrank_eq_zero_of_isZero (hz₂ n (by simp at hn; omega))),
    HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset S.X₃
      (Finset.range (N + 1)) ((GradedObject.finrankSupport_subset_iff _ _).2 fun n hn ↦
        ModuleCat.finrank_eq_zero_of_isZero (hz₃ n (by simp at hn; omega)))]
  simp only [ComplexShape.eulerCharSignsDownNat_χ, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one]
  linarith

end ModuleCatEuler

section EulerCharacteristic

variable {k : Type*} [DivisionRing k]
  {R : ModuleCat.{v} k} [HasCoproducts.{w} (ModuleCat.{v} k)]

/-- For a finite simplicial set `Z` and a finite-dimensional coefficient module `R` over a
division ring `k`, the normalized `n`-chains are finite-dimensional over `k`. -/
private theorem moduleFinite_normalizedChainComplex_X (Z : SSet.{w}) [Z.Finite]
    [Module.Finite k R] (n : ℕ) :
    Module.Finite k ((Z.normalizedChainComplex R).X n) := by
  classical
  have _ : Finite (Z.nonDegenerate n) := inferInstance
  let _ : Fintype (Z.nonDegenerate n) := Fintype.ofFinite (Z.nonDegenerate n)
  let m := Fintype.card (Z.nonDegenerate n)
  let eqv := Fintype.equivFin (Z.nonDegenerate n)
  let c₀ := Z.isColimitCofanNormalizedChainComplex R n
  let sink : Cofan (fun (_ : Z.nonDegenerate n) ↦ R) :=
    Cofan.mk (⨁ fun (_ : Fin m) ↦ R) fun x ↦ biproduct.ι (fun (_ : Fin m) ↦ R) (eqv x)
  have e₁ : (Z.normalizedChainComplex R).X n ≅ ⨁ fun (_ : Fin m) ↦ R :=
    { hom := c₀.desc sink
      inv := biproduct.desc fun i ↦ Z.ιNormalizedChainComplex (eqv.symm i).1
      hom_inv_id := by
        apply SSet.normalizedChainComplex_hom_ext
        intro x hx
        have hfac : Z.ιNormalizedChainComplex x ≫ c₀.desc sink =
            sink.inj ⟨x, hx⟩ :=
          c₀.fac sink ⟨⟨x, hx⟩⟩
        rw [← Category.assoc, hfac]
        change biproduct.ι (fun (_ : Fin m) ↦ R) (eqv ⟨x, hx⟩) ≫
            biproduct.desc (fun i ↦ Z.ιNormalizedChainComplex (eqv.symm i).1) =
          Z.ιNormalizedChainComplex x ≫ 𝟙 _
        rw [biproduct.ι_desc, Equiv.symm_apply_apply, Category.comp_id]
      inv_hom_id := by
        apply biproduct.hom_ext'
        intro i
        have hfac : (Z.cofanNormalizedChainComplex R n).inj (eqv.symm i) ≫
            c₀.desc sink = sink.inj (eqv.symm i) :=
          c₀.fac sink ⟨eqv.symm i⟩
        rw [← Category.assoc, biproduct.ι_desc]
        change (Z.cofanNormalizedChainComplex R n).inj (eqv.symm i) ≫
            c₀.desc sink = biproduct.ι (fun (_ : Fin m) ↦ R) i ≫ 𝟙 _
        rw [hfac]
        change biproduct.ι (fun (_ : Fin m) ↦ R) (eqv (eqv.symm i)) =
          biproduct.ι (fun (_ : Fin m) ↦ R) i ≫ 𝟙 _
        rw [Equiv.apply_symm_apply, Category.comp_id] }
  have e : (Z.normalizedChainComplex R).X n ≃ₗ[k] (Fin m → R) :=
    (e₁ ≪≫ ModuleCat.biproductIsoPi (fun (_ : Fin m) ↦ R)).toLinearEquiv
  exact Module.Finite.equiv e.symm

/-- For a finite simplicial set `Z` and a finite-dimensional coefficient module `R` over a
division ring `k`, every simplicial homology group `Hₙ(Z; R)` is finite-dimensional over `k`. -/
theorem moduleFinite_sSet_homology (Z : SSet.{w}) [Z.Finite] [Module.Finite k R] (n : ℕ) :
    Module.Finite k (Z.homology (C := ModuleCat.{v} k) R n) := by
  have hfn : Module.Finite k ((Z.normalizedChainComplex R).X n) :=
    moduleFinite_normalizedChainComplex_X (R := R) Z n
  have _ : Module.Finite k ((Z.normalizedChainComplex R).sc n).X₂ := hfn
  have _ : IsNoetherianRing k := inferInstance
  have _ : IsNoetherian k ((Z.normalizedChainComplex R).sc n).X₂ :=
    (Submodule.topEquiv.isNoetherian_iff).1
      (isNoetherian_of_fg_of_noetherian (⊤ : Submodule k _) Module.Finite.fg_top)
  have _ : Module.Finite k ((Z.normalizedChainComplex R).homology n) :=
    ((Z.normalizedChainComplex R).sc n).finite_homology
  have e : Z.homology (C := ModuleCat.{v} k) R n ≅ (Z.normalizedChainComplex R).homology n :=
    asIso (HomologicalComplex.homologyMap (Z.toNormalizedChainComplex R) n)
  exact Module.Finite.equiv e.toLinearEquiv.symm

/-- Every subcomplex union of two finite subcomplexes is finite. -/
theorem finite_sup_of_finite {X : SSet.{w}} {A B : X.Subcomplex}
    [SSet.Finite (A : SSet.{w})] [SSet.Finite (B : SSet.{w})] :
    SSet.Finite ((A ⊔ B : X.Subcomplex) : SSet.{w}) := by
  let f : Bool → X.Subcomplex := fun b ↦ if b then A else B
  have hsup : (⨆ b : Bool, f b) = A ⊔ B := by
    rw [iSup_bool_eq]
    rfl
  rw [← hsup, SSet.finite_iSup_iff]
  rintro (_ | _)
  · simp only [f, Bool.false_eq_true, ↓reduceIte]
    infer_instance
  · simp only [f, ↓reduceIte]
    infer_instance

/-- **Euler characteristic via normalized chains**: for a finite subcomplex `A` and a
finite-dimensional coefficient module `R` over a division ring `k`, the homological Euler
characteristic of `A` equals the Euler characteristic of its normalized chain complex. -/
theorem subcomplex_homologyEulerChar {X : SSet.{w}} (A : X.Subcomplex)
    [SSet.Finite (A : SSet.{w})] [Module.Finite k R] :
    ((A : SSet.{w}).chainComplex R).homologyEulerChar =
      (SSet.normalizedChainComplex (A : SSet.{w}) R).eulerChar := by
  have hquasi : ((A : SSet.{w}).chainComplex R).homologyEulerChar =
      (SSet.normalizedChainComplex (A : SSet.{w}) R).homologyEulerChar :=
    homologyEulerChar_eq_of_quasiIso ((A : SSet.{w}).toNormalizedChainComplex R)
  have _ : ∀ n, Module.Finite k ((SSet.normalizedChainComplex (A : SSet.{w}) R).X n) :=
    fun n ↦ moduleFinite_normalizedChainComplex_X (R := R) (A : SSet.{w}) n
  obtain ⟨d, hd⟩ := SSet.hasDimensionLT_of_finite (A : SSet.{w})
  have hzero : ∀ᶠ n in Filter.atTop,
      IsZero ((SSet.normalizedChainComplex (A : SSet.{w}) R).X n) := by
    rw [Filter.eventually_atTop]
    exact ⟨d, fun n hn ↦
      SSet.isZero_normalizedChainComplex_X_of_hasDimensionLT (A : SSet.{w}) R n d hn⟩
  rw [hquasi, ← ChainComplex.eulerChar_eq_homologyEulerChar _ hzero]

/-- **Mayer–Vietoris additivity of homology Euler characteristic.**
For any pushout square of finite simplicial sets with monomorphic top map `t` and a
finite-dimensional coefficient module `R` over a division ring `k`,
`χ(X₁) + χ(X₄) = χ(X₂) + χ(X₃)`. -/
theorem mayerVietoris_eulerCharacteristic_add
    {X₁ X₂ X₃ X₄ : SSet.{w}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄}
    (sq : IsPushout t l r b) [Mono t]
    [X₁.Finite] [X₂.Finite] [X₃.Finite] [X₄.Finite] [Module.Finite k R] :
    (X₁.chainComplex R).homologyEulerChar + (X₄.chainComplex R).homologyEulerChar =
      (X₂.chainComplex R).homologyEulerChar + (X₃.chainComplex R).homologyEulerChar := by
  obtain ⟨d₁, _⟩ := SSet.hasDimensionLT_of_finite X₁
  obtain ⟨d₂, _⟩ := SSet.hasDimensionLT_of_finite X₂
  obtain ⟨d₃, _⟩ := SSet.hasDimensionLT_of_finite X₃
  obtain ⟨d₄, _⟩ := SSet.hasDimensionLT_of_finite X₄
  let N := max (max d₁ d₂) (max d₃ d₄)
  have hz₁ : ∀ n ≥ N, IsZero (X₁.homology (C := ModuleCat.{v} k) R n) := fun n hn ↦
    X₁.isZero_homology_of_hasDimensionLT R n d₁ (le_trans (le_trans (le_max_left _ _)
      (le_max_left _ _)) hn)
  have hz₂ : ∀ n ≥ N, IsZero (X₂.homology (C := ModuleCat.{v} k) R n) := fun n hn ↦
    X₂.isZero_homology_of_hasDimensionLT R n d₂ (le_trans (le_trans (le_max_right _ _)
      (le_max_left _ _)) hn)
  have hz₃ : ∀ n ≥ N, IsZero (X₃.homology (C := ModuleCat.{v} k) R n) := fun n hn ↦
    X₃.isZero_homology_of_hasDimensionLT R n d₃ (le_trans (le_trans (le_max_left _ _)
      (le_max_right _ _)) hn)
  have hz₄ : ∀ n ≥ N, IsZero (X₄.homology (C := ModuleCat.{v} k) R n) := fun n hn ↦
    X₄.isZero_homology_of_hasDimensionLT R n d₄ (le_trans (le_trans (le_max_right _ _)
      (le_max_right _ _)) hn)
  have hf₁ : ∀ n, Module.Finite k (X₁.homology (C := ModuleCat.{v} k) R n) :=
    fun n ↦ moduleFinite_sSet_homology (R := R) X₁ n
  have hf₂ : ∀ n, Module.Finite k (X₂.homology (C := ModuleCat.{v} k) R n) :=
    fun n ↦ moduleFinite_sSet_homology (R := R) X₂ n
  have hf₃ : ∀ n, Module.Finite k (X₃.homology (C := ModuleCat.{v} k) R n) :=
    fun n ↦ moduleFinite_sSet_homology (R := R) X₃ n
  have hf₄ : ∀ n, Module.Finite k (X₄.homology (C := ModuleCat.{v} k) R n) :=
    fun n ↦ moduleFinite_sSet_homology (R := R) X₄ n
  let hemid := homologyBiprodIso (X₂.chainComplex R) (X₃.chainComplex R)
  have hfmid : ∀ n, Module.Finite k ((X₂.chainComplex R ⊞ X₃.chainComplex R).homology n) :=
    fun n ↦ by
      let _ := hf₂ n
      let _ := hf₃ n
      have _ : Module.Finite k
          (X₂.homology (C := ModuleCat.{v} k) R n × X₃.homology (C := ModuleCat.{v} k) R n) :=
        inferInstance
      exact Module.Finite.equiv
        ((hemid n ≪≫ ModuleCat.biprodIsoProd (X₂.homology (C := ModuleCat.{v} k) R n)
          (X₃.homology (C := ModuleCat.{v} k) R n)).toLinearEquiv.symm)
  have hzmid : ∀ n ≥ N, IsZero ((X₂.chainComplex R ⊞ X₃.chainComplex R).homology n) :=
    fun n hn ↦ by
      refine IsZero.of_iso ?_ (hemid n)
      rw [IsZero.iff_id_eq_zero]
      apply biprod.hom_ext'
      · exact (hz₂ n hn).eq_of_src _ _
      · exact (hz₃ n hn).eq_of_src _ _
  have hadd := homologyEulerChar_add_of_shortExact
    (SSet.shortExact_mayerVietoris R sq) hf₁ hfmid hf₄ hz₁ hzmid hz₄
  have hmid := homologyEulerChar_biprod_of_eventually_isZero
    (X₂.chainComplex R) (X₃.chainComplex R) hf₂ hf₃ hz₂ hz₃
  rw [hmid] at hadd
  exact hadd.symm

/-- **Inclusion–exclusion for Euler characteristic of finite subcomplexes.**
For finite subcomplexes `A, B : X.Subcomplex` and a finite-dimensional coefficient module `R` over
a division ring `k`, `χ(A ∪ B) + χ(A ∩ B) = χ(A) + χ(B)`. -/
theorem subcomplexUnion_eulerCharacteristic_add {X : SSet.{w}} (A B : X.Subcomplex)
    [SSet.Finite (A : SSet.{w})] [SSet.Finite (B : SSet.{w})] [Module.Finite k R] :
    (((A ⊔ B : X.Subcomplex) : SSet.{w}).chainComplex R).homologyEulerChar +
        (((A ⊓ B : X.Subcomplex) : SSet.{w}).chainComplex R).homologyEulerChar =
      ((A : SSet.{w}).chainComplex R).homologyEulerChar +
        ((B : SSet.{w}).chainComplex R).homologyEulerChar := by
  have _ : SSet.Finite ((A ⊓ B : X.Subcomplex) : SSet.{w}) :=
    SSet.finite_of_mono (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ B ≤ A))
  have _ : SSet.Finite ((A ⊔ B : X.Subcomplex) : SSet.{w}) := finite_sup_of_finite
  have hmv := mayerVietoris_eulerCharacteristic_add (R := R) (subcomplexUnion_isPushout A B)
  linarith

end EulerCharacteristic

section Witness

/-- Concrete witness subcomplexes on `Δ[2] : SSet.{0}`: `U` is the union of the edges `{0, 1}`
and `{1, 2}`. -/
def deltaTwoUnionWitnessLeft : (Δ[2] : SSet.{0}).Subcomplex :=
  SSet.stdSimplex.face ({0, 1} : Finset (Fin 3)) ⊔
    SSet.stdSimplex.face ({1, 2} : Finset (Fin 3))

/-- Concrete witness edge `{0, 2}` inside `Δ[2] : SSet.{0}`. -/
def deltaTwoUnionWitnessRight : (Δ[2] : SSet.{0}).Subcomplex :=
  SSet.stdSimplex.face ({0, 2} : Finset (Fin 3))

/-- The union `U ⊔ V` in `Δ[2]` equals the boundary `∂Δ[2]`. -/
theorem deltaTwoWitness_sup_eq_boundary :
    deltaTwoUnionWitnessLeft ⊔ deltaTwoUnionWitnessRight = SSet.boundary.{0} 2 := by
  rw [deltaTwoUnionWitnessLeft, deltaTwoUnionWitnessRight, SSet.boundary_eq_iSup]
  apply le_antisymm
  · refine sup_le (sup_le ?_ ?_) ?_
    · refine le_iSup_of_le (2 : Fin 3) ?_
      rw [SSet.stdSimplex.face_le_face_iff]
      decide
    · refine le_iSup_of_le (0 : Fin 3) ?_
      rw [SSet.stdSimplex.face_le_face_iff]
      decide
    · refine le_iSup_of_le (1 : Fin 3) ?_
      rw [SSet.stdSimplex.face_le_face_iff]
      decide
  · refine iSup_le fun i ↦ ?_
    fin_cases i
    · refine le_sup_of_le_left (le_sup_of_le_right ?_)
      rw [SSet.stdSimplex.face_le_face_iff]
      decide
    · refine le_sup_of_le_right ?_
      rw [SSet.stdSimplex.face_le_face_iff]
      decide
    · refine le_sup_of_le_left (le_sup_of_le_left ?_)
      rw [SSet.stdSimplex.face_le_face_iff]
      decide

/-- Non-degenerate inclusion–exclusion and retraction witness on `Δ[2]` over `ℚ`:
1. `U ⊔ V = ∂Δ[2]` and `U ⊓ V` is nonempty (contains vertex `0`);
2. Inclusion–exclusion `χ(∂Δ[2]) + χ(U ⊓ V) = χ(U) + χ(V)` holds;
3. The constant simplicial retraction `Δ[2] ⟶ {0}` splits the homology sequence of
   `({0} ⟶ Δ[2])`. -/
theorem deltaTwoBoundaryPair_witness :
    let U := deltaTwoUnionWitnessLeft
    let V := deltaTwoUnionWitnessRight
    let R := ModuleCat.of ℚ ℚ
    (U ⊔ V = SSet.boundary.{0} 2) ∧
      Nonempty (((U ⊓ V : (Δ[2] : SSet.{0}).Subcomplex) : SSet.{0}) _⦋0⦌) ∧
      (((SSet.boundary.{0} 2 : SSet.{0}).chainComplex R).homologyEulerChar +
        (((U ⊓ V : (Δ[2] : SSet.{0}).Subcomplex) : SSet.{0}).chainComplex R).homologyEulerChar =
        ((U : SSet.{0}).chainComplex R).homologyEulerChar +
          ((V : SSet.{0}).chainComplex R).homologyEulerChar) ∧
      (∀ n, ∃ s : (retractPairHomologyShortComplex R
          ((SSet.stdSimplex.face ({0} : Finset (Fin 3))).pair) n).Splitting,
          s.r = SSet.homologyMap
            (SSet.Subcomplex.lift
              (SSet.const (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 3)))
              (by
                rintro m _ ⟨_, rfl⟩
                rw [SSet.stdSimplex.mem_face_iff]
                intro i
                rw [Finset.mem_singleton]
                rfl)) R n) := by
  let U := deltaTwoUnionWitnessLeft
  let V := deltaTwoUnionWitnessRight
  let R := ModuleCat.of ℚ ℚ
  have hsup : U ⊔ V = SSet.boundary.{0} 2 := deltaTwoWitness_sup_eq_boundary
  have hne : Nonempty (((U ⊓ V : (Δ[2] : SSet.{0}).Subcomplex) : SSet.{0}) _⦋0⦌) := by
    refine ⟨⟨SSet.stdSimplex.obj₀Equiv.{0}.symm 0, ⟨?_, ?_⟩⟩⟩
    · apply Or.inl
      rw [SSet.stdSimplex.obj₀Equiv_symm_mem_face_iff]
      decide
    · dsimp only [V, deltaTwoUnionWitnessRight]
      rw [SSet.stdSimplex.obj₀Equiv_symm_mem_face_iff]
      decide
  have heuler := subcomplexUnion_eulerCharacteristic_add (R := R) U V
  have hrew :
      (((U ⊔ V : (Δ[2] : SSet.{0}).Subcomplex) : SSet.{0}).chainComplex R).homologyEulerChar =
      ((SSet.boundary.{0} 2 : SSet.{0}).chainComplex R).homologyEulerChar := by
    rw [hsup]
  rw [hrew] at heuler
  let P := (SSet.stdSimplex.face ({0} : Finset (Fin 3))).pair
  let r : P.right ⟶ P.left := SSet.Subcomplex.lift
    (SSet.const (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 3)))
    (by
      rintro m _ ⟨_, rfl⟩
      rw [SSet.stdSimplex.mem_face_iff]
      intro i
      rw [Finset.mem_singleton]
      rfl)
  have hr : P.hom ≫ r = 𝟙 P.left := by
    dsimp only [P, SSet.Subcomplex.pair]
    ext m x
    obtain ⟨⟨d⟩⟩ := m
    obtain ⟨x, hx⟩ := x
    rw [SSet.stdSimplex.mem_face_iff] at hx
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro i
    change ((SSet.const (SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 3))).app (op ⦋d⦌) x) i =
      x i
    rw [SSet.const_app]
    exact (Finset.mem_singleton.1 (hx i)).symm
  refine ⟨hsup, hne, heuler, fun n ↦ (retractPair_relativeHomology_splits R r hr n).2⟩

end Witness

end AlgebraicTopology.SSetExcisionMVInterop

end
