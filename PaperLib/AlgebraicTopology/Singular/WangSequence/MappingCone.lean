/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.MappingTorus.Basic

import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import TauCeti.AlgebraicTopology.Singular.Additivity
import TauCeti.AlgebraicTopology.Singular.MappingTorus.FiberPair

/-!
# Wang Chain Mapping-Cone Quasi-Isomorphism

This module proves that the canonical chain morphism `TauCeti.MappingTorus.wangMappingConeMap φ R`
from the algebraic mapping cone of `𝟙 - φ_*` on `C_•(F; R)` to the singular chain complex
`C_•(TauCeti.MappingTorus φ; R)` is a quasi-isomorphism for every topological space `F`,
homeomorphism `φ : F ≃ₜ F`, and coefficient object `R` in an abelian category `A` with small
coproducts.

## Main results

* `PaperLib.MappingTorus.quasiIso_wangMappingConeMap`:
  `TauCeti.MappingTorus.wangMappingConeMap φ R` is a quasi-isomorphism.
* `PaperLib.MappingTorus.instQuasiIsoWangMappingConeMap`: scoped typeclass instance registering
  `TauCeti.MappingTorus.wangMappingConeMap φ R` as a quasi-isomorphism.
* `PaperLib.MappingTorus.isIso_homologyMap_wangMappingConeMap`: in every degree `n : ℕ`,
  `TauCeti.MappingTorus.wangMappingConeMap φ R` induces an isomorphism on homology.

## References

* C. A. Weibel, *An Introduction to Homological Algebra* (1994), Cambridge University Press, Section
  1.5 (Mapping Cones), ISBN 0-521-55987-1.
* [A. Hatcher, *Algebraic topology*][hatcher02] (2002), Cambridge University Press, Sections
  2.1--2.2 (Theorem 2.20, Proposition 2.22, Wang sequence), ISBN 0-521-79540-0, Zbl 1044.55001.

## Tags

algebraic topology, singular homology, mapping torus, Wang sequence, mapping cone,
quasi-isomorphism
-/

public section

open AlgebraicTopology CategoryTheory Limits HomologicalComplex MonoidalCategory ZeroObject
open scoped Simplicial unitInterval

universe w v u

namespace PaperLib.MappingTorus

open TauCeti (cylinderBoundaryPair cylinderBoundaryι₀ cylinderBoundaryι₁ cylinderBoundaryι₀_apply
  cylinderBoundaryι₁_apply mem_cylinderBoundary)
open TauCeti.MappingTorus

section ConeQuasiIso

variable {F : Type w} [TopologicalSpace F] (φ : F ≃ₜ F)
  {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

private lemma hc_down_nat : ∀ j : ℕ, ∃ i : ℕ, (ComplexShape.down ℕ).Rel i j :=
  fun j ↦ ⟨j + 1, by simp⟩

private noncomputable abbrev pairShortComplex (P : TopPair.{w}) :
    ShortComplex (ChainComplex A ℕ) :=
  ShortComplex.mk (((singularChainComplexFunctor A).obj R).map P.map)
    (P.singularChainComplexπ R :
      ((singularChainComplexFunctor A).obj R).obj P.fst ⟶ P.singularChainComplex R)
    (TopPair.chainComplexMap_comp_singularChainComplexπ P R)

private noncomputable def zeroConeToRelMap {X : TopCat.{w}} {G M Q : ChainComplex A ℕ}
    {α : G ⟶ M} {p_rel : M ⟶ Q} {e : ((singularChainComplexFunctor A).obj R).obj X ⟶ G}
    (H : _root_.Homotopy (e ≫ α) 0) (hα : α ≫ p_rel = 0) :
    homotopyCofiber (0 : ((singularChainComplexFunctor A).obj R).obj X ⟶ 0) ⟶ Q :=
  homotopyCofiber.desc (0 : ((singularChainComplexFunctor A).obj R).obj X ⟶ 0) 0
    { hom i j := H.hom i j ≫ p_rel.f j
      zero i j hij := by rw [H.zero i j hij, zero_comp]
      comm i := by
        have hc := H.comm i =≫ p_rel.f i
        have h0 : α.f i ≫ p_rel.f i = 0 := by
          simpa only [HomologicalComplex.comp_f, zero_f] using congrArg (fun g ↦ g.f i) hα
        rw [HomologicalComplex.comp_f, Category.assoc, h0, comp_zero] at hc
        simpa only [zero_f, add_zero, zero_comp, Preadditive.add_comp, dNext_comp_right,
          prevD_comp_right] using hc }

private lemma inlX_zeroConeToRelMap_f {X : TopCat.{w}} {G M Q : ChainComplex A ℕ}
    {α : G ⟶ M} {p_rel : M ⟶ Q} {e : ((singularChainComplexFunctor A).obj R).obj X ⟶ G}
    (H : _root_.Homotopy (e ≫ α) 0) (hα : α ≫ p_rel = 0)
    (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel j i) :
    homotopyCofiber.inlX (0 : ((singularChainComplexFunctor A).obj R).obj X ⟶ 0) i j hij ≫
        (zeroConeToRelMap R H hα).f j = H.hom i j ≫ p_rel.f j :=
  homotopyCofiber.inlX_desc_f _ _ _ i j hij

private noncomputable def coneShortComplexComparison {X : TopCat.{w}} {G : ChainComplex A ℕ}
    {S₂ : ShortComplex (ChainComplex A ℕ)} {u : G ⟶ S₂.X₁} {α : G ⟶ S₂.X₂}
    {e : ((singularChainComplexFunctor A).obj R).obj X ⟶ G} (hu : u ≫ S₂.f = α)
    (ψ : homotopyCofiber e ⟶ S₂.X₂) (H : _root_.Homotopy (e ≫ α) 0)
    (hψ_inr : homotopyCofiber.inr e ≫ ψ = α)
    (hψ_inl : ∀ i j hij, homotopyCofiber.inlX e i j hij ≫ ψ.f j = H.hom i j) :
    homotopyCofiber.coneShortComplex e hc_down_nat ⟶ S₂ := by
  have hα : α ≫ S₂.g = 0 := by rw [← hu, Category.assoc, S₂.zero, comp_zero]
  refine
    { τ₁ := u
      τ₂ := ψ
      τ₃ := zeroConeToRelMap R H hα
      comm₁₂ := by change u ≫ S₂.f = homotopyCofiber.inr e ≫ ψ; rw [hψ_inr, hu]
      comm₂₃ := ?_ }
  change ψ ≫ S₂.g = (homotopyCofiber.coneShortComplex e hc_down_nat).g ≫ zeroConeToRelMap R H hα
  apply HomologicalComplex.Hom.ext; funext n
  have h_inr (k : ℕ) : homotopyCofiber.inrX e k ≫ (ψ ≫ S₂.g).f k =
      homotopyCofiber.inrX e k ≫
        ((homotopyCofiber.coneShortComplex e hc_down_nat).g ≫ zeroConeToRelMap R H hα).f k := by
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc, ← Category.assoc]
    have hz : homotopyCofiber.inrX e k ≫
        ((homotopyCofiber.coneShortComplex e hc_down_nat).g).f k = 0 := by simp
    have hd : homotopyCofiber.inrX e k ≫ ψ.f k = α.f k := by
      simpa only [HomologicalComplex.comp_f, homotopyCofiber.inr_f] using
        congrArg (fun g ↦ g.f k) hψ_inr
    rw [hz, zero_comp, hd]
    simpa only [HomologicalComplex.comp_f, zero_f] using congrArg (fun g ↦ g.f k) hα
  cases n with
  | zero => exact homotopyCofiber.ext_from_X' e 0 (by simp) (h_inr 0)
  | succ n =>
    refine homotopyCofiber.ext_from_X e n (n + 1) (by simp) ?_ (h_inr (n + 1))
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ← Category.assoc, ← Category.assoc,
      hψ_inl n (n + 1) (by simp)]
    let arr : Arrow.mk e ⟶ Arrow.mk (0 : ((singularChainComplexFunctor A).obj R).obj X ⟶ 0) :=
      Arrow.homMk (𝟙 _) 0
    have hd2 := homotopyCofiber.inlX_mapArrowHom_f e
      (0 : ((singularChainComplexFunctor A).obj R).obj X ⟶ 0) hc_down_nat arr n (n + 1) (by simp)
    have hl : arr.left = 𝟙 _ := rfl
    rw [hl, HomologicalComplex.id_f, Category.id_comp] at hd2
    change H.hom n (n + 1) ≫ S₂.g.f (n + 1) =
      (homotopyCofiber.inlX e n (n + 1) (by simp) ≫
        (homotopyCofiber.mapArrowHom e _ hc_down_nat arr).f (n + 1)) ≫ _
    rw [hd2]
    exact (inlX_zeroConeToRelMap_f R H hα n (n + 1) (by simp)).symm

private lemma inlX_coneShortComplexComparison_τ₃_f {X : TopCat.{w}} {G : ChainComplex A ℕ}
    {S₂ : ShortComplex (ChainComplex A ℕ)} {u : G ⟶ S₂.X₁} {α : G ⟶ S₂.X₂}
    {e : ((singularChainComplexFunctor A).obj R).obj X ⟶ G} (hu : u ≫ S₂.f = α)
    (ψ : homotopyCofiber e ⟶ S₂.X₂) (H : _root_.Homotopy (e ≫ α) 0)
    (hψ_inr : homotopyCofiber.inr e ≫ ψ = α)
    (hψ_inl : ∀ i j hij, homotopyCofiber.inlX e i j hij ≫ ψ.f j = H.hom i j)
    (i j : ℕ) (hij : (ComplexShape.down ℕ).Rel j i) :
    homotopyCofiber.inlX (0 : ((singularChainComplexFunctor A).obj R).obj X ⟶ 0) i j hij ≫
        ((coneShortComplexComparison R hu ψ H hψ_inr hψ_inl).τ₃).f j =
      H.hom i j ≫ S₂.g.f j :=
  inlX_zeroConeToRelMap_f R H (by rw [← hu, Category.assoc, S₂.zero, comp_zero]) i j hij

private def cylIdHomotopy (X : TopCat.{w}) :
    TopCat.Homotopy (cylinderBoundaryι₀ X ≫ (cylinderBoundaryPair X).map)
      (cylinderBoundaryι₁ X ≫ (cylinderBoundaryPair X).map) :=
  show ContinuousMap.Homotopy (((cylinderBoundaryPair X).map).hom.comp (cylinderBoundaryι₀ X).hom)
      (((cylinderBoundaryPair X).map).hom.comp (cylinderBoundaryι₁ X).hom) from
    { toFun q := (q.2, q.1)
      continuous_toFun := continuous_snd.prodMk continuous_fst
      map_zero_left x := (cylinderBoundaryι₀_apply X x).symm
      map_one_left x := (cylinderBoundaryι₁_apply X x).symm }

private lemma singularChainComplexFunctorObjMap_hom_comp_right
    {X Y Y' : TopCat.{w}} {f₀ f₁ : X ⟶ Y} {g₀ g₁ : X ⟶ Y'}
    (H : TopCat.Homotopy f₀ f₁) (H' : TopCat.Homotopy g₀ g₁) {v : Y ⟶ Y'}
    (hv : 𝟙 X ▷ TopCat.I ≫ H'.h = H.h ≫ v) (i j : ℕ) :
    (H.singularChainComplexFunctorObjMap R).hom i j ≫
        (((singularChainComplexFunctor A).obj R).map v).f j =
      (H'.singularChainComplexFunctorObjMap R).hom i j := by
  have hu : TopCat.toSSet.map (𝟙 X) ▷ Δ[1] ≫ H'.toSSet.h =
      H.toSSet.h ≫ TopCat.toSSet.map v := by
    simp only [TopCat.Homotopy.toSSet, Category.assoc]
    rw [← whisker_exchange_assoc (TopCat.toSSet.map (𝟙 X)) SSet.stdSimplex.toSSetObjI,
      Functor.LaxMonoidal.μ_natural_left_assoc]
    simp only [← Functor.map_comp, hv]
  have hc := H.toSSet.chainComplexMap_hom_comm H'.toSSet hu R i j
  have hid : (SSet.chainComplexMap (TopCat.toSSet.map (𝟙 X)) R).f i = 𝟙 _ := by
    change (((singularChainComplexFunctor A).obj R).map (𝟙 X)).f i = 𝟙 _
    rw [CategoryTheory.Functor.map_id, HomologicalComplex.id_f]
  rw [hid, Category.id_comp] at hc
  exact hc.symm

private lemma cylIdHomotopy_chainHomotopy_comm (i j : ℕ) :
    ((cylIdHomotopy (TopCat.of F)).singularChainComplexFunctorObjMap R).hom i j ≫
        (((singularChainComplexFunctor A).obj R).map (TopPair.Hom.fst (cylinderPairMap φ))).f j =
      (singularChainHomotopy φ R).hom i j := by
  let hφ : TopCat.Homotopy (TopCat.ofHom (⟨φ, φ.continuous⟩ : C(F, F)) ≫ TopCat.ofHom (incl φ))
      (TopCat.ofHom (incl φ)) := monodromyHomotopy φ
  have ht : 𝟙 (TopCat.of F) ▷ TopCat.I ≫ hφ.h =
      (cylIdHomotopy (TopCat.of F)).h ≫ TopPair.Hom.fst (cylinderPairMap φ) := by
    ext p
    change monodromyHomotopy φ (TopCat.I.homeomorph p.2, p.1) =
      TopPair.Hom.fst (cylinderPairMap φ) (p.1, TopCat.I.homeomorph p.2)
    rw [cylinderPairMap_fst_apply, monodromyHomotopy_apply]
  have hc := singularChainComplexFunctorObjMap_hom_comp_right R (cylIdHomotopy (TopCat.of F))
    hφ ht i j
  rw [singularChainHomotopy_hom]
  exact hc

private noncomputable def cylDiffChainMap (X : TopCat.{w}) :
    ((singularChainComplexFunctor A).obj R).obj X ⟶
      ((singularChainComplexFunctor A).obj R).obj (cylinderBoundaryPair X).snd :=
  ((singularChainComplexFunctor A).obj R).map (cylinderBoundaryι₁ X) -
    ((singularChainComplexFunctor A).obj R).map (cylinderBoundaryι₀ X)

private noncomputable def cylConeNullHomotopy (X : TopCat.{w}) :
    _root_.Homotopy (cylDiffChainMap R X ≫ (pairShortComplex R (cylinderBoundaryPair X)).f) 0 :=
  (_root_.Homotopy.ofEq (Preadditive.sub_comp _ _ _)).trans <|
    _root_.Homotopy.equivSubZero <|
      ((_root_.Homotopy.ofEq (Functor.map_comp _ _ _).symm).trans <|
        ((cylIdHomotopy X).singularChainComplexFunctorObjMap R).trans
          (_root_.Homotopy.ofEq (Functor.map_comp _ _ _))).symm

private lemma cylConeNullHomotopy_hom (X : TopCat.{w}) (i j : ℕ) :
    (cylConeNullHomotopy R X).hom i j =
      -((cylIdHomotopy X).singularChainComplexFunctorObjMap R).hom i j := by
  dsimp only [cylConeNullHomotopy, _root_.Homotopy.equivSubZero, Equiv.coe_fn_mk]
  simp only [_root_.Homotopy.trans_hom, _root_.Homotopy.ofEq_hom, Pi.zero_apply, zero_add,
    add_zero, _root_.Homotopy.symm_hom]

private noncomputable def cylShortComplexMap (X : TopCat.{w}) :
    homotopyCofiber.coneShortComplex (cylDiffChainMap R X) hc_down_nat ⟶
      pairShortComplex R (cylinderBoundaryPair X) :=
  coneShortComplexComparison R (S₂ := pairShortComplex R (cylinderBoundaryPair X))
    (u := 𝟙 _) (α := (pairShortComplex R (cylinderBoundaryPair X)).f) (Category.id_comp _)
    (homotopyCofiber.desc (cylDiffChainMap R X)
      (pairShortComplex R (cylinderBoundaryPair X)).f (cylConeNullHomotopy R X))
    (cylConeNullHomotopy R X) (homotopyCofiber.inr_desc _ _ _)
    (fun i j hij ↦ homotopyCofiber.inlX_desc_f _ _ _ i j hij)

private noncomputable def fiberShortComplexMap :
    homotopyCofiber.coneShortComplex (wangEndomorphism φ R) hc_down_nat ⟶
      pairShortComplex R (fiberPair φ) :=
  coneShortComplexComparison R (S₂ := pairShortComplex R (fiberPair φ))
    (u := ((singularChainComplexFunctor A).obj R).map (fiberPairIncl φ))
    (α := (fibreInclusionChainMap φ R :
      ((singularChainComplexFunctor A).obj R).obj (TopCat.of F) ⟶
        (pairShortComplex R (fiberPair φ)).X₂))
    (by
      rw [fibreInclusionChainMap_def, ← Functor.map_comp]
      exact congrArg _ (fiberPairIncl_comp_map φ))
    (wangMappingConeMap φ R) (wangNullHomotopy φ R)
    (homotopyCofiber_inr_comp_wangMappingConeMap φ R)
    (fun i j hij ↦ by
      change homotopyCofiber.inlX (wangEndomorphism φ R) i j hij ≫
          (wangMappingConeMap φ R).f j = (wangNullHomotopy φ R).hom i j
      rw [homotopyCofiber_inlX_comp_wangMappingConeMap_f, wangNullHomotopy_hom])

private lemma cylShortComplexMap_τ₃_comp_cylinderPairMap :
    (cylShortComplexMap R (TopCat.of F)).τ₃ ≫
        TopPair.singularChainComplexMap (cylinderPairMap φ) R =
      (fiberShortComplexMap φ R).τ₃ := by
  apply HomologicalComplex.Hom.ext; funext n
  cases n with
  | zero =>
    apply homotopyCofiber.ext_from_X'
      (0 : ((singularChainComplexFunctor A).obj R).obj (TopCat.of F) ⟶ 0) 0 (by simp)
    exact ((eval A (ComplexShape.down ℕ) 0).map_isZero (Limits.isZero_zero _)).eq_of_src _ _
  | succ n =>
    apply homotopyCofiber.ext_from_X
      (0 : ((singularChainComplexFunctor A).obj R).obj (TopCat.of F) ⟶ 0) n (n + 1) (by simp)
    · rw [HomologicalComplex.comp_f, ← Category.assoc]
      have hc1 : homotopyCofiber.inlX
          (0 : ((singularChainComplexFunctor A).obj R).obj (TopCat.of F) ⟶ 0) n (n + 1) (by simp) ≫
          ((cylShortComplexMap R (TopCat.of F)).τ₃).f (n + 1) =
          (cylConeNullHomotopy R (TopCat.of F)).hom n (n + 1) ≫
            (pairShortComplex R (cylinderBoundaryPair (TopCat.of F))).g.f (n + 1) :=
        inlX_coneShortComplexComparison_τ₃_f R _ _ _ _ _ n (n + 1) (by simp)
      have hc2 : homotopyCofiber.inlX
          (0 : ((singularChainComplexFunctor A).obj R).obj (TopCat.of F) ⟶ 0) n (n + 1) (by simp) ≫
          ((fiberShortComplexMap φ R).τ₃).f (n + 1) =
          (wangNullHomotopy φ R).hom n (n + 1) ≫
            (pairShortComplex R (fiberPair φ)).g.f (n + 1) :=
        inlX_coneShortComplexComparison_τ₃_f R _ _ _ _ _ n (n + 1) (by simp)
      have hneg1 : (cylConeNullHomotopy R (TopCat.of F)).hom n (n + 1) ≫
            (pairShortComplex R (cylinderBoundaryPair (TopCat.of F))).g.f (n + 1) =
          -(((cylIdHomotopy (TopCat.of F)).singularChainComplexFunctorObjMap R).hom n (n + 1) ≫
            (pairShortComplex R (cylinderBoundaryPair (TopCat.of F))).g.f (n + 1)) := by
        rw [cylConeNullHomotopy_hom, Preadditive.neg_comp]
      have hneg2 : (wangNullHomotopy φ R).hom n (n + 1) ≫
            (pairShortComplex R (fiberPair φ)).g.f (n + 1) =
          -((singularChainHomotopy φ R).hom n (n + 1) ≫
            (pairShortComplex R (fiberPair φ)).g.f (n + 1)) := by
        rw [wangNullHomotopy_hom]; exact Preadditive.neg_comp _ _
      have hπ : (pairShortComplex R (cylinderBoundaryPair (TopCat.of F))).g.f (n + 1) ≫
          (TopPair.singularChainComplexMap (cylinderPairMap φ) R).f (n + 1) =
          (((singularChainComplexFunctor A).obj R).map (TopPair.Hom.fst (cylinderPairMap φ))).f
            (n + 1) ≫ (pairShortComplex R (fiberPair φ)).g.f (n + 1) :=
        congrArg (fun g ↦ g.f (n + 1))
          (TopPair.singularChainComplexπ_pair_naturality (cylinderPairMap φ) R).symm
      rw [hc1, hc2, hneg1, hneg2, Preadditive.neg_comp, neg_inj, Category.assoc, hπ,
        ← Category.assoc, cylIdHomotopy_chainHomotopy_comm]; rfl
    · exact ((eval A (ComplexShape.down ℕ) (n + 1)).map_isZero (Limits.isZero_zero _)).eq_of_src _ _

private lemma refl_chainHomotopy_toNormalized_eq_zero (X : TopCat.{w}) (n : ℕ) :
    let h_refl : TopCat.Homotopy (𝟙 X) (𝟙 X) := TopCat.Homotopy.refl (𝟙 X)
    ((h_refl.toSSet.chainComplexMap R).hom n (n + 1) :
      (((TopCat.toSSet.obj X).chainComplex R).X n ⟶
        ((TopCat.toSSet.obj X).chainComplex R).X (n + 1))) ≫
      ((TopCat.toSSet.obj X).toNormalizedChainComplex R).f (n + 1) = 0 := by
  intro h_refl
  let S : SSet.{w} := TopCat.toSSet.obj X
  let H_comb := h_refl.toSSet.toSimplicialObjectHomotopy
  apply (S.isColimitChainComplexXCofan R n).hom_ext; intro j
  let s₀ : S _⦋n⦌ := j.as
  change S.ιChainComplex s₀ ≫ ((h_refl.toSSet.chainComplexMap R).hom n (n + 1) ≫
    (S.toNormalizedChainComplex R).f (n + 1)) = S.ιChainComplex s₀ ≫ 0
  rw [comp_zero]
  dsimp only [SSet.Homotopy.chainComplexMap, SimplicialObject.Homotopy.sSetChainComplexMap,
    SimplicialObject.Homotopy.toChainHomotopy]
  rw [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq, Preadditive.neg_comp,
    Preadditive.comp_neg, neg_eq_zero, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  have h_ι : S.ιChainComplex s₀ ≫ (H_comb.whiskerRight (sigmaConst.obj R)).h i =
      S.ιChainComplex (H_comb.h i s₀) := by
    dsimp only [SSet.ιChainComplex, SimplicialObject.Homotopy.whiskerRight_h]
    simp only [sigmaConst, Functor.whiskeringRight_obj_obj, Functor.comp_obj,
      Functor.whiskeringRight_obj_map, SimplicialObject.Homotopy.whiskerRight_h,
      Sigma.ι_comp_map', Category.id_comp]
    rfl
  have hdeg : H_comb.h i s₀ = S.σ i s₀ := by
    change h_refl.toSSet.toSimplicialObjectHomotopy.h i s₀ = S.σ i s₀
    rw [SSet.Homotopy.toSimplicialObjectHomotopy_h_apply]
    have h_fst : h_refl.toSSet.h = SemiCartesianMonoidalCategory.fst S Δ[1] := by
      dsimp only [TopCat.Homotopy.toSSet, S]
      have h_top : h_refl.h = SemiCartesianMonoidalCategory.fst X TopCat.I := by ext p; rfl
      rw [h_top]; simp only [Functor.Monoidal.μ_fst, CartesianMonoidalCategory.whiskerLeft_fst]
    rw [h_fst]; rfl
  rw [reassoc_of% h_ι, SSet.ιChainComplex_toNormalizedChainComplex_f, hdeg,
    S.ιNormalizedChainComplex_eq_zero _ (S.σ_mem_degenerate i s₀), smul_zero]

private noncomputable def sigmaULiftBoolHomeomorphCylBoundary (X : TopCat.{w}) :
    (Σ _ : ULift.{w} Bool, X) ≃ₜ ((cylinderBoundaryPair X).snd : Type w) where
  toFun s := if s.1.down then cylinderBoundaryι₁ X s.2 else cylinderBoundaryι₀ X s.2
  invFun p := if ((p.1 : X × I).2 : ℝ) ≤ 1 / 2 then ⟨ULift.up false, (p.1 : X × I).1⟩
    else ⟨ULift.up true, (p.1 : X × I).1⟩
  left_inv := fun ⟨⟨b⟩, x⟩ ↦ by
    cases b
    · have h0 : (((cylinderBoundaryι₀ X x).1 : X × I).2 : ℝ) ≤ 1 / 2 := by
        rw [cylinderBoundaryι₀_apply]; norm_num
      have hx : ((cylinderBoundaryι₀ X x).1 : X × I).1 = x := by rw [cylinderBoundaryι₀_apply]
      dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, h0, hx]
    · have h1 : ¬ (((cylinderBoundaryι₁ X x).1 : X × I).2 : ℝ) ≤ 1 / 2 := by
        rw [cylinderBoundaryι₁_apply]; norm_num
      have hx : ((cylinderBoundaryι₁ X x).1 : X × I).1 = x := by rw [cylinderBoundaryι₁_apply]
      dsimp only; simp only [↓reduceIte, h1, hx]
  right_inv p := by
    rcases (mem_cylinderBoundary X).1 p.2 with h0 | h1
    · have hle : ((p.1 : X × I).2 : ℝ) ≤ 1 / 2 := by rw [h0]; norm_num
      simp only [hle, ↓reduceIte]
      exact Subtype.ext ((cylinderBoundaryι₀_apply X _).trans (Prod.ext rfl h0.symm))
    · have hle : ¬ ((p.1 : X × I).2 : ℝ) ≤ 1 / 2 := by rw [h1]; norm_num
      simp only [hle, ↓reduceIte]
      exact Subtype.ext ((cylinderBoundaryι₁_apply X _).trans (Prod.ext rfl h1.symm))
  continuous_toFun := continuous_sigma fun ⟨b⟩ ↦ by
    cases b; exacts [(cylinderBoundaryι₀ X).hom.continuous, (cylinderBoundaryι₁ X).hom.continuous]
  continuous_invFun :=
    Continuous.if_le ((continuous_sigmaMk (i := ULift.up false)).comp (by fun_prop))
      ((continuous_sigmaMk (i := ULift.up true)).comp (by fun_prop))
      (by fun_prop) continuous_const fun p hp ↦ by
        rcases (mem_cylinderBoundary X).1 p.2 with h0 | h1 <;> [rw [h0] at hp; rw [h1] at hp] <;>
          norm_num at hp

private noncomputable def cylProjMap (X : TopCat.{w}) : (cylinderBoundaryPair X).fst ⟶ X :=
  TopCat.ofHom ⟨Prod.fst, continuous_fst⟩

private noncomputable def cylBProjMap (X : TopCat.{w}) : (cylinderBoundaryPair X).snd ⟶ X :=
  (cylinderBoundaryPair X).map ≫ cylProjMap X

private lemma cylinderBoundaryι₀_comp_cylBProjMap (X : TopCat.{w}) :
    cylinderBoundaryι₀ X ≫ cylBProjMap X = 𝟙 X := by
  ext x; exact congrArg Prod.fst (cylinderBoundaryι₀_apply X x)

private lemma cylinderBoundaryι₁_comp_cylBProjMap (X : TopCat.{w}) :
    cylinderBoundaryι₁ X ≫ cylBProjMap X = 𝟙 X := by
  ext x; exact congrArg Prod.fst (cylinderBoundaryι₁_apply X x)

private lemma cylDiffChainMap_comp_bProj (X : TopCat.{w}) :
    cylDiffChainMap R X ≫ ((singularChainComplexFunctor A).obj R).map (cylBProjMap X) = 0 := by
  let C := (singularChainComplexFunctor A).obj R
  change (C.map (cylinderBoundaryι₁ X) - C.map (cylinderBoundaryι₀ X)) ≫
      C.map (cylBProjMap X) = 0
  rw [Preadditive.sub_comp, ← C.map_comp, ← C.map_comp,
    cylinderBoundaryι₀_comp_cylBProjMap, cylinderBoundaryι₁_comp_cylBProjMap, sub_self]

private noncomputable def cylBoundarySplitting (X : TopCat.{w}) :
    (ShortComplex.mk (cylDiffChainMap R X)
      (((singularChainComplexFunctor A).obj R).map (cylBProjMap X))
      (cylDiffChainMap_comp_bProj R X)).Splitting := by
  let C := (singularChainComplexFunctor A).obj R
  let e_iso : TopCat.of (Σ _ : ULift.{w} Bool, X) ≅ (cylinderBoundaryPair X).snd :=
    TopCat.isoOfHomeo (sigmaULiftBoolHomeomorphCylBoundary X)
  have h_colim := TauCeti.isColimitCofanSingularChainComplex (fun _ : ULift.{w} Bool ↦ X) A R
  -- Step 1: Retract the cylinder boundary onto the `t = 1` summand via singular-chain additivity.
  let ret : C.obj (cylinderBoundaryPair X).snd ⟶ C.obj X :=
    C.map e_iso.inv ≫ Cofan.IsColimit.desc h_colim (fun b ↦ if b.down then 𝟙 (C.obj X) else 0)
  have hι₀_e : cylinderBoundaryι₀ X ≫ e_iso.inv =
      TopCat.sigmaι (fun _ : ULift.{w} Bool ↦ X) (ULift.up false) :=
    TopCat.ext fun x ↦ (sigmaULiftBoolHomeomorphCylBoundary X).symm_apply_apply ⟨ULift.up false, x⟩
  have hι₁_e : cylinderBoundaryι₁ X ≫ e_iso.inv =
      TopCat.sigmaι (fun _ : ULift.{w} Bool ↦ X) (ULift.up true) :=
    TopCat.ext fun x ↦ (sigmaULiftBoolHomeomorphCylBoundary X).symm_apply_apply ⟨ULift.up true, x⟩
  have hret_ι₀ : C.map (cylinderBoundaryι₀ X) ≫ ret = 0 := by
    dsimp [ret]; rw [← Category.assoc, ← C.map_comp, hι₀_e]
    exact Cofan.IsColimit.fac h_colim _ (ULift.up false)
  have hret_ι₁ : C.map (cylinderBoundaryι₁ X) ≫ ret = 𝟙 (C.obj X) := by
    dsimp [ret]; rw [← Category.assoc, ← C.map_comp, hι₁_e]
    exact Cofan.IsColimit.fac h_colim _ (ULift.up true)
  refine
    { r := ret
      s := C.map (cylinderBoundaryι₀ X)
      f_r := by
        change (C.map (cylinderBoundaryι₁ X) - C.map (cylinderBoundaryι₀ X)) ≫ ret = 𝟙 (C.obj X)
        rw [Preadditive.sub_comp, hret_ι₁, hret_ι₀, sub_zero]
      s_g := by
        change C.map (cylinderBoundaryι₀ X) ≫ C.map (cylBProjMap X) = 𝟙 (C.obj X)
        rw [← C.map_comp, cylinderBoundaryι₀_comp_cylBProjMap, C.map_id]
      id := ?_ }
  -- Step 2: Check `ret ∘ (ι₁ - ι₀) + ι₀ ∘ bProj = id` on the two Bool coproduct summands.
  change ret ≫ (C.map (cylinderBoundaryι₁ X) - C.map (cylinderBoundaryι₀ X)) +
      C.map (cylBProjMap X) ≫ C.map (cylinderBoundaryι₀ X) = 𝟙 _
  rw [← cancel_epi (C.map e_iso.hom)]
  apply h_colim.hom_ext; intro j
  have hj : j = Discrete.mk (ULift.up j.as.down) := rfl
  rw [hj]; cases j.as.down
  · have h_false : TopCat.sigmaι (fun _ : ULift.{w} Bool ↦ X) (ULift.up false) ≫ e_iso.hom =
        cylinderBoundaryι₀ X := by rw [← hι₀_e, Category.assoc, e_iso.inv_hom_id, Category.comp_id]
    change C.map (TopCat.sigmaι (fun _ : ULift.{w} Bool ↦ X) (ULift.up false)) ≫
      (C.map e_iso.hom ≫ (ret ≫ (C.map (cylinderBoundaryι₁ X) - C.map (cylinderBoundaryι₀ X)) +
        C.map (cylBProjMap X) ≫ C.map (cylinderBoundaryι₀ X))) =
      C.map (TopCat.sigmaι (fun _ : ULift.{w} Bool ↦ X) (ULift.up false)) ≫ (C.map e_iso.hom ≫ 𝟙 _)
    rw [Category.comp_id, ← Category.assoc (C.map _) (C.map e_iso.hom), ← C.map_comp, h_false,
      Preadditive.comp_add, ← Category.assoc, hret_ι₀, zero_comp, zero_add,
      ← Category.assoc, ← C.map_comp, cylinderBoundaryι₀_comp_cylBProjMap, C.map_id,
      Category.id_comp]
  · have h_true : TopCat.sigmaι (fun _ : ULift.{w} Bool ↦ X) (ULift.up true) ≫ e_iso.hom =
        cylinderBoundaryι₁ X := by rw [← hι₁_e, Category.assoc, e_iso.inv_hom_id, Category.comp_id]
    change C.map (TopCat.sigmaι (fun _ : ULift.{w} Bool ↦ X) (ULift.up true)) ≫
      (C.map e_iso.hom ≫ (ret ≫ (C.map (cylinderBoundaryι₁ X) - C.map (cylinderBoundaryι₀ X)) +
        C.map (cylBProjMap X) ≫ C.map (cylinderBoundaryι₀ X))) =
      C.map (TopCat.sigmaι (fun _ : ULift.{w} Bool ↦ X) (ULift.up true)) ≫ (C.map e_iso.hom ≫ 𝟙 _)
    rw [Category.comp_id, ← Category.assoc (C.map _) (C.map e_iso.hom), ← C.map_comp, h_true,
      Preadditive.comp_add, ← Category.assoc, hret_ι₁, Category.id_comp,
      ← Category.assoc, ← C.map_comp, cylinderBoundaryι₁_comp_cylBProjMap, C.map_id,
      Category.id_comp, sub_add_cancel]

private lemma quasiIso_cylProjMap (X : TopCat.{w}) :
    QuasiIso (((singularChainComplexFunctor A).obj R).map (cylProjMap X)) := by
  let C := (singularChainComplexFunctor A).obj R
  let ι₀ : X ⟶ (cylinderBoundaryPair X).fst := cylinderBoundaryι₀ X ≫ (cylinderBoundaryPair X).map
  have h1 : ι₀ ≫ cylProjMap X = 𝟙 X := by
    ext x; exact congrArg Prod.fst (cylinderBoundaryι₀_apply X x)
  have h2 : TopCat.Homotopy (cylProjMap X ≫ ι₀) (𝟙 (cylinderBoundaryPair X).fst) :=
    show ContinuousMap.Homotopy
        (ι₀.hom.comp (cylProjMap X).hom) (TopCat.Hom.hom (𝟙 (cylinderBoundaryPair X).fst)) from
      { toFun q := (q.2.1, ⟨(q.1 : ℝ) * (q.2.2 : ℝ),
          mul_nonneg q.1.2.1 q.2.2.2.1, by nlinarith [q.1.2.1, q.1.2.2, q.2.2.2.1, q.2.2.2.2]⟩)
        continuous_toFun := by fun_prop
        map_zero_left p := by
          refine Eq.trans ?_ (cylinderBoundaryι₀_apply X p.1).symm
          exact Prod.ext rfl (Subtype.ext (zero_mul _))
        map_one_left p := Prod.ext rfl (Subtype.ext (one_mul _)) }
  rw [quasiIso_iff]; intro n; rw [quasiIsoAt_iff_isIso_homologyMap]
  refine ⟨homologyMap (C.map ι₀) n, ?_, ?_⟩
  · rw [← homologyMap_comp, ← C.map_comp, h2.congr_homologyMap_singularChainComplexFunctor R n,
      C.map_id, homologyMap_id]
  · rw [← homologyMap_comp, ← C.map_comp, h1, C.map_id, homologyMap_id]

private lemma cylShortComplexMap_τ₂_comp_proj_toNormalized (X : TopCat.{w}) :
    let C := (singularChainComplexFunctor A).obj R
    let S : SSet.{w} := TopCat.toSSet.obj X
    let P_X : C.obj (cylinderBoundaryPair X).fst ⟶ C.obj X := C.map (cylProjMap X)
    let N_X : C.obj X ⟶ S.normalizedChainComplex R := S.toNormalizedChainComplex R
    let ψ_split : homotopyCofiber (cylDiffChainMap R X) ⟶ C.obj X :=
      homotopyCofiber.desc (cylDiffChainMap R X) (C.map (cylBProjMap X))
        (_root_.Homotopy.ofEq (cylDiffChainMap_comp_bProj R X))
    (cylShortComplexMap R X).τ₂ ≫ P_X ≫ N_X = ψ_split ≫ N_X := by
  intro C S P_X N_X ψ_split
  apply HomologicalComplex.Hom.ext; funext n
  -- Step 1: On the unsuspended summand, both sides restrict to `bProj_* ≫ N_X`.
  have h_inr (k : ℕ) : homotopyCofiber.inrX (cylDiffChainMap R X) k ≫
      ((cylShortComplexMap R X).τ₂ ≫ P_X ≫ N_X).f k =
      homotopyCofiber.inrX (cylDiffChainMap R X) k ≫ (ψ_split ≫ N_X).f k := by
    have hd1 : homotopyCofiber.inr (cylDiffChainMap R X) ≫ (cylShortComplexMap R X).τ₂ =
        C.map (cylinderBoundaryPair X).map := homotopyCofiber.inr_desc _ _ _
    have hd2 : homotopyCofiber.inr (cylDiffChainMap R X) ≫ ψ_split =
        C.map (cylBProjMap X) := homotopyCofiber.inr_desc _ _ _
    have hd1_f : homotopyCofiber.inrX (cylDiffChainMap R X) k ≫
        ((cylShortComplexMap R X).τ₂).f k = (C.map (cylinderBoundaryPair X).map).f k := by
      simpa only [HomologicalComplex.comp_f, homotopyCofiber.inr_f] using
        congrArg (fun g ↦ g.f k) hd1
    have hd2_f : homotopyCofiber.inrX (cylDiffChainMap R X) k ≫ ψ_split.f k =
        (C.map (cylBProjMap X)).f k := by
      simpa only [HomologicalComplex.comp_f, homotopyCofiber.inr_f] using
        congrArg (fun g ↦ g.f k) hd2
    have hb : C.map (cylinderBoundaryPair X).map ≫ P_X = C.map (cylBProjMap X) :=
      (C.map_comp _ _).symm
    have hb_f : (C.map (cylinderBoundaryPair X).map).f k ≫ P_X.f k =
        (C.map (cylBProjMap X)).f k := by
      simpa only [HomologicalComplex.comp_f] using congrArg (fun g ↦ g.f k) hb
    simp only [HomologicalComplex.comp_f]
    rw [← Category.assoc, hd1_f, ← Category.assoc, hb_f, ← Category.assoc, hd2_f]
  -- Step 2: On the suspended summand, `ψ_split` vanishes while `P_X` sends the cylinder
  -- homotopy to the constant homotopy `refl (𝟙 X)`, which is annihilated by `N_X`.
  cases n with
  | zero => exact homotopyCofiber.ext_from_X' (cylDiffChainMap R X) 0 (by simp) (h_inr 0)
  | succ n =>
    refine homotopyCofiber.ext_from_X (cylDiffChainMap R X) n (n + 1) (by simp) ?_ (h_inr (n + 1))
    simp only [HomologicalComplex.comp_f]
    have hd_rhs : homotopyCofiber.inlX (cylDiffChainMap R X) n (n + 1) (by simp) ≫
        ψ_split.f (n + 1) = 0 := homotopyCofiber.inlX_desc_f _ _ _ n (n + 1) (by simp)
    rw [← Category.assoc (homotopyCofiber.inlX _ _ _ _) (ψ_split.f _), hd_rhs, zero_comp]
    have hd_lhs : homotopyCofiber.inlX (cylDiffChainMap R X) n (n + 1) (by simp) ≫
        ((cylShortComplexMap R X).τ₂).f (n + 1) =
        -((cylIdHomotopy X).singularChainComplexFunctorObjMap R).hom n (n + 1) := by
      change homotopyCofiber.inlX (cylDiffChainMap R X) n (n + 1) (by simp) ≫
          (homotopyCofiber.desc _ _ (cylConeNullHomotopy R X)).f (n + 1) = _
      rw [homotopyCofiber.inlX_desc_f, cylConeNullHomotopy_hom]
    rw [← Category.assoc, ← Category.assoc, hd_lhs, Preadditive.neg_comp, Preadditive.neg_comp,
      neg_eq_zero]
    let h_refl : TopCat.Homotopy (𝟙 X) (𝟙 X) := TopCat.Homotopy.refl (𝟙 X)
    have ht : 𝟙 X ▷ TopCat.I ≫ h_refl.h = (cylIdHomotopy X).h ≫ cylProjMap X := by ext p; rfl
    have hc := singularChainComplexFunctorObjMap_hom_comp_right R (cylIdHomotopy X) h_refl ht
      n (n + 1)
    change (((cylIdHomotopy X).singularChainComplexFunctorObjMap R).hom n (n + 1) ≫
        (C.map (cylProjMap X)).f (n + 1)) ≫ N_X.f (n + 1) = 0
    rw [hc]
    exact refl_chainHomotopy_toNormalized_eq_zero R X n

private lemma quasiIso_cylShortComplexMap_τ₂ (X : TopCat.{w}) :
    QuasiIso (cylShortComplexMap R X).τ₂ := by
  let C := (singularChainComplexFunctor A).obj R
  let S : SSet.{w} := TopCat.toSSet.obj X
  let P_X : C.obj (cylinderBoundaryPair X).fst ⟶ C.obj X := C.map (cylProjMap X)
  let N_X : C.obj X ⟶ S.normalizedChainComplex R := S.toNormalizedChainComplex R
  let ψ_split : homotopyCofiber (cylDiffChainMap R X) ⟶ C.obj X :=
    homotopyCofiber.desc (cylDiffChainMap R X) (C.map (cylBProjMap X))
      (_root_.Homotopy.ofEq (cylDiffChainMap_comp_bProj R X))
  have h_eq : (cylShortComplexMap R X).τ₂ ≫ P_X ≫ N_X = ψ_split ≫ N_X :=
    cylShortComplexMap_τ₂_comp_proj_toNormalized R X
  have hq_split : QuasiIso ψ_split :=
    (cylBoundarySplitting R X).quasiIso_homotopyCofiberDesc hc_down_nat
  have hq_P : QuasiIso P_X := quasiIso_cylProjMap R X
  have hq_N : QuasiIso N_X := (S.homotopyEquivNormalizedChainComplex R).quasiIso_hom
  rw [quasiIso_iff]; intro n; rw [quasiIsoAt_iff_isIso_homologyMap]
  have hmap := congrArg (fun g ↦ homologyMap g n) h_eq
  rw [homologyMap_comp, homologyMap_comp, homologyMap_comp] at hmap
  have hiso_lhs : IsIso (homologyMap (cylShortComplexMap R X).τ₂ n ≫
      (homologyMap P_X n ≫ homologyMap N_X n)) := by rw [hmap]; infer_instance
  exact IsIso.of_isIso_comp_right _ (homologyMap P_X n ≫ homologyMap N_X n)

private lemma quasiIso_fiberShortComplexMap_τ₃ :
    QuasiIso (fiberShortComplexMap φ R).τ₃ := by
  rw [← cylShortComplexMap_τ₃_comp_cylinderPairMap φ R]
  have hq₁ : QuasiIso (cylShortComplexMap R (TopCat.of F)).τ₃ :=
    HomologySequence.quasiIso_τ₃ (cylShortComplexMap R (TopCat.of F))
      (homotopyCofiber.coneShortComplex_shortExact (cylDiffChainMap R (TopCat.of F)) hc_down_nat)
      ((cylinderBoundaryPair (TopCat.of F)).shortExact_singularChainComplexShortComplex R)
      (show QuasiIso (𝟙 _) from inferInstance)
      (quasiIso_cylShortComplexMap_τ₂ R (TopCat.of F))
  have hq₂ : QuasiIso (TopPair.singularChainComplexMap (cylinderPairMap φ) R) := by
    rw [quasiIso_iff]; intro n; rw [quasiIsoAt_iff_isIso_homologyMap]
    exact isIso_singularHomologyMap_cylinderPairMap φ R n
  exact quasiIso_comp _ _

/-- **Quasi-isomorphism of the Wang chain mapping cone.** For any topological space `F`,
homeomorphism `φ : F ≃ₜ F`, and coefficient object `R` in an abelian category `A` with small
coproducts, the canonical chain morphism `TauCeti.MappingTorus.wangMappingConeMap φ R` from the
algebraic mapping cone of `𝟙 - φ_*` on `C_•(F; R)` to the singular chain complex
`C_•(TauCeti.MappingTorus φ; R)` is a quasi-isomorphism. -/
theorem quasiIso_wangMappingConeMap : QuasiIso (wangMappingConeMap φ R) :=
  HomologySequence.quasiIso_τ₂ (fiberShortComplexMap φ R)
    (homotopyCofiber.coneShortComplex_shortExact (wangEndomorphism φ R) hc_down_nat)
    ((fiberPair φ).shortExact_singularChainComplexShortComplex R)
    (show QuasiIso (((singularChainComplexFunctor A).obj R).map (fiberPairIncl φ)) from
      inferInstance)
    (quasiIso_fiberShortComplexMap_τ₃ φ R)

/-- Scoped typeclass instance registering `TauCeti.MappingTorus.wangMappingConeMap φ R` as a
quasi-isomorphism within `namespace PaperLib.MappingTorus`. -/
scoped instance instQuasiIsoWangMappingConeMap : QuasiIso (wangMappingConeMap φ R) :=
  quasiIso_wangMappingConeMap φ R

/-- In every degree `n : ℕ`, `TauCeti.MappingTorus.wangMappingConeMap φ R` induces an isomorphism
on homology. -/
theorem isIso_homologyMap_wangMappingConeMap (n : ℕ) :
    IsIso (homologyMap (wangMappingConeMap φ R) n) := inferInstance

end ConeQuasiIso

end PaperLib.MappingTorus

end
