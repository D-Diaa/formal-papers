/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.Homotopy
public import TauCeti.AlgebraicTopology.SimplicialObject.Bisimplicial

import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Additive
import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
import TauCeti.AlgebraicTopology.SimplicialSet.EilenbergZilber
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Generalized Eilenberg–Zilber Theorem for Bisimplicial Modules

Let `X` be a bisimplicial object in `ModuleCat R` for a commutative ring `R`. This module proves
the generalized Eilenberg–Zilber theorem (Dold–Puppe, Goerss–Jardine Section IV.2) by pushing
forward the natural Eilenberg–Zilber chain homotopies on the model products `Δ[p] × Δ[q]` along
the universal classifying chain maps `C_•(Δ[p] × Δ[q], R) ⟶ C_•(diag X)` and
`C_•(Δ[p], R) ⊗ C_•(Δ[q], R) ⟶ Tot(doubleComplex X)`.

Although the `bar` prefix in the declaration names reflects the motivating bar-construction
application, every construction and theorem here holds for an arbitrary bisimplicial `R`-module.

## Main definitions

* `barDiagShuffle`: the diagonal shuffle chain map `Tot(doubleComplex X) ⟶ C_•(diag X)` defined via
  `SSet.shuffleChain`.
* `barDiagEilenbergZilberHomotopyEquiv`: the chain homotopy equivalence between `C_•(diag X)` and
  `Tot(doubleComplex X)` whose forward map is `SimplicialObject.diagAlexanderWhitney X` and whose
  homotopy inverse is `barDiagShuffle X`.

## Main results

* `isIso_homologyMap_barDiagAlexanderWhitney`:
  `SimplicialObject.diagAlexanderWhitney X` induces an isomorphism on homology in every degree.

## References

* A. Dold and D. Puppe, *Homologie nicht-additiver Funktoren. Anwendungen*, Ann. Inst. Fourier
  **11** (1961), 201–312.
* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Birkhäuser, 2009, Section IV.2.
-/

public section
noncomputable section
open CategoryTheory Limits MonoidalCategory Opposite AlgebraicTopology HomologicalComplex
open scoped Simplicial
universe u
namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarEilenbergZilber
attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts
variable {R : Type u} [CommRing R]

private theorem eps1_down_nat (a b : ℕ) :
    ComplexShape.ε₁ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (a, b) = 1 :=
  rfl

private theorem eps2_down_nat (a b : ℕ) :
    ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) (a, b) =
      (-1 : ℤˣ) ^ a := rfl

private def bisimpBimap (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {n m p q : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋m⦌) : (X _⦋n⦌) _⦋m⦌ ⟶ (X _⦋p⦌) _⦋q⦌ :=
  (X.map f.op).app _ ≫ (X _⦋p⦌).map g.op

private theorem bisimpBimap_comp (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {n m p q p' q' : ℕ} (f : ⦋p⦌ ⟶ ⦋n⦌) (g : ⦋q⦌ ⟶ ⦋m⦌) (f' : ⦋p'⦌ ⟶ ⦋p⦌) (g' : ⦋q'⦌ ⟶ ⦋q⦌) :
    bisimpBimap X f g ≫ bisimpBimap X f' g' = bisimpBimap X (f' ≫ f) (g' ≫ g) := by
  simp only [bisimpBimap, Category.assoc, ← NatTrans.naturality_assoc, op_comp, Functor.map_comp,
    NatTrans.comp_app]

private theorem bisimpBimap_id (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    (p q : ℕ) : bisimpBimap X (𝟙 ⦋p⦌) (𝟙 ⦋q⦌) = 𝟙 ((X _⦋p⦌) _⦋q⦌) := by simp [bisimpBimap]

private theorem sum_tensorHom_left' {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {ι : Type*} (s : Finset ι) {W X Y Z : C} (f : ι → (W ⟶ X))
    (g : Y ⟶ Z) : (∑ i ∈ s, f i) ⊗ₘ g = ∑ i ∈ s, (f i ⊗ₘ g) := by
  classical
  induction s using Finset.induction with
  | empty => simp [MonoidalPreadditive.zero_tensor]
  | @insert a s ha ih => simp [Finset.sum_insert ha, MonoidalPreadditive.add_tensor, ih]

private theorem sum_tensorHom_right' {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {ι : Type*} (s : Finset ι) {W X Y Z : C} (f : W ⟶ X)
    (g : ι → (Y ⟶ Z)) : f ⊗ₘ (∑ i ∈ s, g i) = ∑ i ∈ s, (f ⊗ₘ g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [MonoidalPreadditive.tensor_zero]
  | @insert a s ha ih => simp [Finset.sum_insert ha, MonoidalPreadditive.tensor_add, ih]

private theorem homologicalComplex_sum_f {C : Type*} [Category* C] [Preadditive C]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex C c}
    {α : Type*} (s : Finset α) (f : α → (K ⟶ L)) (n : ι) :
    (∑ a ∈ s, f a).f n = ∑ a ∈ s, (f a).f n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, HomologicalComplex.add_f_apply, ih]

private def classifyDiagVal (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q n : ℕ} (x : (X _⦋p⦌) _⦋q⦌) (σ : ((Δ[p] : SSet.{u}) ⊗ Δ[q]) _⦋n⦌) :
    ((alternatingFaceMapComplex (ModuleCat.{u} R)).obj ((SimplicialObject.diag _).obj X)).X n :=
  bisimpBimap X (SSet.stdSimplex.objEquiv σ.1) (SSet.stdSimplex.objEquiv σ.2) x

private theorem classifyDiagVal_delta (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q m : ℕ} (x : (X _⦋p⦌) _⦋q⦌) (σ : ((Δ[p] : SSet.{u}) ⊗ Δ[q]) _⦋m + 1⦌)
    (i : Fin (m + 2)) :
    classifyDiagVal X x (((Δ[p] : SSet.{u}) ⊗ Δ[q]).δ i σ) =
      (((SimplicialObject.diag _).obj X).δ i) (classifyDiagVal X x σ) :=
  ConcreteCategory.congr_hom (bisimpBimap_comp X (SSet.stdSimplex.objEquiv σ.1)
    (SSet.stdSimplex.objEquiv σ.2) (SimplexCategory.δ i) (SimplexCategory.δ i)).symm x

private def toSpanDiag (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q n : ℕ} (x : (X _⦋p⦌) _⦋q⦌) (σ : ((Δ[p] : SSet.{u}) ⊗ Δ[q]) _⦋n⦌) :
    𝟙_ (ModuleCat.{u} R) ⟶
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).obj ((SimplicialObject.diag _).obj X)).X n :=
  ModuleCat.ofHom
    (Y := ((alternatingFaceMapComplex (ModuleCat.{u} R)).obj
      ((SimplicialObject.diag _).obj X)).X n)
    (LinearMap.toSpanSingleton R _ (classifyDiagVal X x σ))

private theorem toSpanDiag_apply (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q n : ℕ} (x : (X _⦋p⦌) _⦋q⦌) (σ : ((Δ[p] : SSet.{u}) ⊗ Δ[q]) _⦋n⦌)
    (r : R) : toSpanDiag X x σ r = r • classifyDiagVal X x σ := rfl

private theorem toSpanDiag_one (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q n : ℕ} (x : (X _⦋p⦌) _⦋q⦌) (σ : ((Δ[p] : SSet.{u}) ⊗ Δ[q]) _⦋n⦌) :
    toSpanDiag X x σ (1 : 𝟙_ (ModuleCat.{u} R)) = classifyDiagVal X x σ := one_smul R _

private def classifyDiagF (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q : ℕ} (x : (X _⦋p⦌) _⦋q⦌) (n : ℕ) :
    (((Δ[p] : SSet.{u}) ⊗ Δ[q]).chainComplex (𝟙_ (ModuleCat.{u} R))).X n ⟶
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).obj ((SimplicialObject.diag _).obj X)).X n :=
  Cofan.IsColimit.desc (((Δ[p] : SSet.{u}) ⊗ Δ[q]).isColimitChainComplexXCofan _ n)
    (toSpanDiag X x)

@[reassoc]
private theorem iota_classifyDiagF (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q n : ℕ} (x : (X _⦋p⦌) _⦋q⦌) (σ : ((Δ[p] : SSet.{u}) ⊗ Δ[q]) _⦋n⦌) :
    ((Δ[p] : SSet.{u}) ⊗ Δ[q]).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R)) σ ≫
        classifyDiagF X x n = toSpanDiag X x σ :=
  Cofan.IsColimit.fac _ _ σ

private def classifyDiag (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q : ℕ} (x : (X _⦋p⦌) _⦋q⦌) :
    ((Δ[p] : SSet.{u}) ⊗ Δ[q]).chainComplex (𝟙_ (ModuleCat.{u} R)) ⟶
      (alternatingFaceMapComplex (ModuleCat.{u} R)).obj ((SimplicialObject.diag _).obj X) where
  f := classifyDiagF X x
  comm' n m hnm := by
    have hmn : m + 1 = n := by simpa using hnm
    subst hmn
    refine SSet.chainComplex_hom_ext fun σ ↦ ?_
    rw [iota_classifyDiagF_assoc, SSet.ιChainComplex_d_assoc]
    simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, iota_classifyDiagF,
      alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, Preadditive.comp_sum,
      Preadditive.comp_zsmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change (((SimplicialObject.diag _).obj X).δ i)
        (toSpanDiag X x σ (1 : 𝟙_ (ModuleCat.{u} R))) =
      toSpanDiag X x (((Δ[p] : SSet.{u}) ⊗ Δ[q]).δ i σ) (1 : 𝟙_ (ModuleCat.{u} R))
    rw [toSpanDiag_one, toSpanDiag_one]
    exact (classifyDiagVal_delta X x σ i).symm

@[reassoc]
private theorem iota_classifyDiag_f (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q n : ℕ} (x : (X _⦋p⦌) _⦋q⦌) (σ : ((Δ[p] : SSet.{u}) ⊗ Δ[q]) _⦋n⦌) :
    ((Δ[p] : SSet.{u}) ⊗ Δ[q]).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R)) σ ≫
        (classifyDiag X x).f n = toSpanDiag X x σ := iota_classifyDiagF X x σ

private theorem classifyDiag_add (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q : ℕ} (x y : (X _⦋p⦌) _⦋q⦌) :
    classifyDiag X (x + y) = classifyDiag X x + classifyDiag X y := by
  ext m : 1
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  rw [HomologicalComplex.add_f_apply, Preadditive.comp_add, iota_classifyDiag_f,
    iota_classifyDiag_f, iota_classifyDiag_f]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change toSpanDiag X (x + y) σ (1 : 𝟙_ (ModuleCat.{u} R)) =
    toSpanDiag X x σ (1 : 𝟙_ (ModuleCat.{u} R)) + toSpanDiag X y σ (1 : 𝟙_ (ModuleCat.{u} R))
  rw [toSpanDiag_one, toSpanDiag_one, toSpanDiag_one]
  exact map_add (bisimpBimap X _ _).hom x y

private theorem classifyDiag_smul (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q : ℕ} (r : R) (x : (X _⦋p⦌) _⦋q⦌) :
    classifyDiag X (r • x) = r • classifyDiag X x := by
  ext m : 1
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  rw [HomologicalComplex.smul_f_apply, Linear.comp_smul, iota_classifyDiag_f, iota_classifyDiag_f]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change toSpanDiag X (r • x) σ (1 : 𝟙_ (ModuleCat.{u} R)) =
    r • toSpanDiag X x σ (1 : 𝟙_ (ModuleCat.{u} R))
  rw [toSpanDiag_one, toSpanDiag_one]
  exact map_smul (bisimpBimap X _ _).hom r x

private theorem classifyDiag_zsmul (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q : ℕ} (c : ℤ) (x : (X _⦋p⦌) _⦋q⦌) :
    classifyDiag X (c • x) = c • classifyDiag X x := by
  ext m : 1
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  rw [HomologicalComplex.zsmul_f_apply, Preadditive.comp_zsmul,
    iota_classifyDiag_f, iota_classifyDiag_f]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change toSpanDiag X (c • x) σ (1 : 𝟙_ (ModuleCat.{u} R)) =
    c • toSpanDiag X x σ (1 : 𝟙_ (ModuleCat.{u} R))
  rw [toSpanDiag_one, toSpanDiag_one]
  exact map_zsmul (bisimpBimap X _ _).hom c x

private theorem classifyDiag_sum (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {ι : Type*} (s : Finset ι) {p q : ℕ} (f : ι → (X _⦋p⦌) _⦋q⦌) :
    classifyDiag X (∑ i ∈ s, f i) = ∑ i ∈ s, classifyDiag X (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext m : 1
    refine SSet.chainComplex_hom_ext fun σ ↦ ?_
    rw [Finset.sum_empty, Finset.sum_empty, HomologicalComplex.zero_f, comp_zero,
      iota_classifyDiag_f]
    refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    change toSpanDiag X 0 σ (1 : 𝟙_ (ModuleCat.{u} R)) = 0
    rw [toSpanDiag_one]
    exact map_zero (bisimpBimap X _ _).hom
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, classifyDiag_add, ih]

private theorem chainComplexMap_comp_classifyDiag
    (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R))) {p q p' q' : ℕ}
    (f : ⦋p'⦌ ⟶ ⦋p⦌) (g : ⦋q'⦌ ⟶ ⦋q⦌) (x : (X _⦋p⦌) _⦋q⦌) :
    SSet.chainComplexMap (SSet.stdSimplex.map f ⊗ₘ SSet.stdSimplex.map g)
        (𝟙_ (ModuleCat.{u} R)) ≫ classifyDiag X x = classifyDiag X (bisimpBimap X f g x) := by
  ext n : 1
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  rw [HomologicalComplex.comp_f, SSet.ι_chainComplexMap_f_assoc,
    iota_classifyDiag_f, iota_classifyDiag_f]
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change toSpanDiag X x ((SSet.stdSimplex.map f ⊗ₘ SSet.stdSimplex.map g).app _ σ)
      (1 : 𝟙_ (ModuleCat.{u} R)) = toSpanDiag X (bisimpBimap X f g x) σ (1 : 𝟙_ (ModuleCat.{u} R))
  rw [toSpanDiag_one, toSpanDiag_one]
  change bisimpBimap X (SSet.stdSimplex.objEquiv σ.1 ≫ f) (SSet.stdSimplex.objEquiv σ.2 ≫ g) x =
    bisimpBimap X (SSet.stdSimplex.objEquiv σ.1) (SSet.stdSimplex.objEquiv σ.2)
      (bisimpBimap X f g x)
  rw [← bisimpBimap_comp]
  rfl

private def bisimpDoubleVal (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q a b : ℕ} (x : (X _⦋p⦌) _⦋q⦌) (σ : (Δ[p] : SSet.{u}) _⦋a⦌)
    (τ : (Δ[q] : SSet.{u}) _⦋b⦌) :
    (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).X a).X b :=
  bisimpBimap X (SSet.stdSimplex.objEquiv σ) (SSet.stdSimplex.objEquiv τ) x

private def classifyTotComp (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q : ℕ} (x : (X _⦋p⦌) _⦋q⦌) (a b n : ℕ) (hab : a + b = n) :
    ((Δ[p] : SSet.{u}).chainComplex (𝟙_ (ModuleCat.{u} R))).X a ⊗
        ((Δ[q] : SSet.{u}).chainComplex (𝟙_ (ModuleCat.{u} R))).X b ⟶
      (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).total
        (ComplexShape.down ℕ)).X n :=
  ModuleCat.ofHom <| TensorProduct.lift <|
    (Finsupp.linearCombination R fun σ : (Δ[p] : SSet.{u}) _⦋a⦌ ↦
      (Finsupp.linearCombination R fun τ : (Δ[q] : SSet.{u}) _⦋b⦌ ↦
        ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).ιTotal
          (ComplexShape.down ℕ) a b n hab (bisimpDoubleVal X x σ τ)).comp
        ((Δ[q] : SSet.{u}).chainsLinearEquivFinsupp R b).toLinearMap).comp
      ((Δ[p] : SSet.{u}).chainsLinearEquivFinsupp R a).toLinearMap

private theorem iota_classifyTotComp (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q a b n : ℕ} (hab : a + b = n) (x : (X _⦋p⦌) _⦋q⦌)
    (σ : (Δ[p] : SSet.{u}) _⦋a⦌) (τ : (Δ[q] : SSet.{u}) _⦋b⦌) (r₁ r₂ : R) :
    (((Δ[p] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R)) σ ⊗ₘ
        (Δ[q] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R)) τ) ≫
      classifyTotComp X x a b n hab) (r₁ ⊗ₜ r₂) =
    (r₁ * r₂) • ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).ιTotal
      (ComplexShape.down ℕ) a b n hab (bisimpDoubleVal X x σ τ) := by
  change (TensorProduct.lift
      ((Finsupp.linearCombination R fun σ' : (Δ[p] : SSet.{u}) _⦋a⦌ ↦
        (Finsupp.linearCombination R fun τ' : (Δ[q] : SSet.{u}) _⦋b⦌ ↦
          ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).ιTotal
            (ComplexShape.down ℕ) a b n hab (bisimpDoubleVal X x σ' τ')).comp
          ((Δ[q] : SSet.{u}).chainsLinearEquivFinsupp R b).toLinearMap).comp
        ((Δ[p] : SSet.{u}).chainsLinearEquivFinsupp R a).toLinearMap))
      (((Δ[p] : SSet.{u}).ιChainComplex (R := ModuleCat.of R R) σ r₁) ⊗ₜ[R]
        ((Δ[q] : SSet.{u}).ιChainComplex (R := ModuleCat.of R R) τ r₂)) = _
  rw [TensorProduct.lift.tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    SSet.chainsLinearEquivFinsupp_ιChainComplex, Finsupp.linearCombination_single,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    SSet.chainsLinearEquivFinsupp_ιChainComplex, Finsupp.linearCombination_single, smul_smul]

private def doubleD1 (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    (a b : ℕ) (i : Fin (a + 2)) :
    (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).X (a + 1)).X b ⟶
      (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).X a).X b :=
  (X.δ i).app (op ⦋b⦌)

private def doubleD2 (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    (a b : ℕ) (j : Fin (b + 2)) :
    (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).X a).X (b + 1) ⟶
      (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).X a).X b :=
  (X _⦋a⦌).δ j

@[reassoc]
private theorem doubleComplex_d1_iotaTotal
    (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    (a b m : ℕ) (h : a + b = m) :
    (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).d (a + 1) a).f b ≫
        ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).ιTotal
          (ComplexShape.down ℕ) a b m h =
      ∑ i : Fin (a + 2), (-1 : ℤ) ^ (i : ℕ) •
        (doubleD1 X a b i ≫ ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).ιTotal
          (ComplexShape.down ℕ) a b m h) := by
  have hd : (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).d (a + 1) a).f b =
      ∑ i : Fin (a + 2), (-1 : ℤ) ^ (i : ℕ) • doubleD1 X a b i :=
    SimplicialObject.doubleComplex_obj_d_f X a b
  rw [hd, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ Preadditive.zsmul_comp _ _ _

@[reassoc]
private theorem doubleComplex_d2_iotaTotal
    (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    (a b m : ℕ) (h : a + b = m) :
    (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).X a).d (b + 1) b ≫
        ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).ιTotal
          (ComplexShape.down ℕ) a b m h =
      ∑ j : Fin (b + 2), (-1 : ℤ) ^ (j : ℕ) •
        (doubleD2 X a b j ≫ ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).ιTotal
          (ComplexShape.down ℕ) a b m h) := by
  have hd : (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).X a).d (b + 1) b =
      ∑ j : Fin (b + 2), (-1 : ℤ) ^ (j : ℕ) • doubleD2 X a b j :=
    SimplicialObject.doubleComplex_obj_X_d X a b
  rw [hd, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ Preadditive.zsmul_comp _ _ _

private def classifyTot (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q : ℕ} (x : (X _⦋p⦌) _⦋q⦌) :
    (Δ[p] : SSet.{u}).chainComplex (𝟙_ (ModuleCat.{u} R)) ⊗
        (Δ[q] : SSet.{u}).chainComplex (𝟙_ (ModuleCat.{u} R)) ⟶
      ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).total (ComplexShape.down ℕ) where
  f n := HomologicalComplex.mapBifunctorDesc fun a b hab ↦
    classifyTotComp X x a b n (by simpa using hab)
  comm' n m hnm := by
    have hmn : m + 1 = n := by simpa using hnm
    subst hmn
    refine HomologicalComplex.mapBifunctor.hom_ext fun a b hab ↦ ?_
    have hab' : a + b = m + 1 := by simpa using hab
    refine SSet.tensorChainComplexX_hom_ext fun σ τ ↦ ?_
    refine ModuleCat.hom_ext (TensorProduct.ext' fun r₁ r₂ ↦ ?_)
    let R₁ := 𝟙_ (ModuleCat.{u} R)
    let DC := (SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X
    let DT := DC.total (ComplexShape.down ℕ)
    have hLHS_D : (((Δ[p] : SSet.{u}).chainComplex R₁ ⊗ (Δ[q] : SSet.{u}).chainComplex R₁).d
          (m + 1) m) =
        HomologicalComplex.mapBifunctor.D₁ _ _ (curriedTensor (ModuleCat.{u} R))
            (ComplexShape.down ℕ) (m + 1) m +
          HomologicalComplex.mapBifunctor.D₂ _ _ (curriedTensor (ModuleCat.{u} R))
            (ComplexShape.down ℕ) (m + 1) m :=
      HomologicalComplex.mapBifunctor.d_eq _ _ _ _ (m + 1) m
    let y := bisimpDoubleVal X x σ τ
    have hRHS_val : ((((Δ[p] : SSet.{u}).ιChainComplex (R := R₁) σ ⊗ₘ
          (Δ[q] : SSet.{u}).ιChainComplex (R := R₁) τ) ≫ ιTensorObj _ _ a b (m + 1) hab' ≫
        HomologicalComplex.mapBifunctorDesc (fun a b hab ↦
          classifyTotComp X x a b (m + 1) (by simpa using hab)) ≫ DT.d (m + 1) m)) (r₁ ⊗ₜ r₂) =
        (r₁ * r₂) • (DC.ιTotal (ComplexShape.down ℕ) a b (m + 1) hab' ≫ DT.d (m + 1) m) y := by
      rw [HomologicalComplex.ι_mapBifunctorDesc_assoc]
      change DT.d (m + 1) m ((((Δ[p] : SSet.{u}).ιChainComplex (R := R₁) σ ⊗ₘ
        (Δ[q] : SSet.{u}).ιChainComplex (R := R₁) τ) ≫
        classifyTotComp X x a b (m + 1) hab') (r₁ ⊗ₜ r₂)) = _
      rw [iota_classifyTotComp, map_smul]
      rfl
    have hLHS_val : ((((Δ[p] : SSet.{u}).ιChainComplex (R := R₁) σ ⊗ₘ
          (Δ[q] : SSet.{u}).ιChainComplex (R := R₁) τ) ≫ ιTensorObj _ _ a b (m + 1) hab' ≫
        (((Δ[p] : SSet.{u}).chainComplex R₁ ⊗ (Δ[q] : SSet.{u}).chainComplex R₁).d (m + 1) m) ≫
        HomologicalComplex.mapBifunctorDesc (fun a b hab ↦
          classifyTotComp X x a b m (by simpa using hab)))) (r₁ ⊗ₜ r₂) =
        (r₁ * r₂) • (DC.ιTotal (ComplexShape.down ℕ) a b (m + 1) hab' ≫ DT.d (m + 1) m) y := by
      rw [hLHS_D, HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add,
        Preadditive.comp_add, Preadditive.comp_add]
      simp only [ModuleCat.hom_add, LinearMap.add_apply, smul_add]
      congr 1
      · rcases a with _ | a
        · obtain rfl : b = m + 1 := by omega
          rw [ChainComplex.ιTensorObj_D₁_zero_assoc, zero_comp, comp_zero,
            HomologicalComplex₂.ι_D₁, HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp)]
          simp
        · rw [ChainComplex.ιTensorObj_D₁_succ_assoc _ _ a b m hab',
            HomologicalComplex.ι_mapBifunctorDesc, tensorHom_comp_whiskerRight_assoc,
            SSet.ιChainComplex_d, sum_tensorHom_left', Preadditive.sum_comp,
            HomologicalComplex₂.ι_D₁, HomologicalComplex₂.d₁_eq _ _
              (ComplexShape.down_mk (a + 1) a rfl) _ _ (by
              simp
              omega),
            eps1_down_nat, one_smul, doubleComplex_d1_iotaTotal]
          simp only [zsmul_tensorHom, Preadditive.zsmul_comp, ModuleCat.hom_sum,
            LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [iota_classifyTotComp, smul_comm]
          congr 2
          have hδ :
              bisimpDoubleVal X x ((Δ[p] : SSet.{u}).δ i σ) τ = doubleD1 X a b i y := by
            have h1 : bisimpDoubleVal X x ((Δ[p] : SSet.{u}).δ i σ) τ =
                bisimpBimap X (SimplexCategory.δ i ≫ SSet.stdSimplex.objEquiv σ)
                  (𝟙 ⦋b⦌ ≫ SSet.stdSimplex.objEquiv τ) x := by
              simp only [bisimpDoubleVal, Category.id_comp]
              rfl
            rw [h1, ← bisimpBimap_comp]
            change bisimpBimap X (SimplexCategory.δ i) (𝟙 ⦋b⦌) y = doubleD1 X a b i y
            simp [bisimpBimap, doubleD1, SimplicialObject.δ]
            rfl
          exact congrArg _ hδ
      · rcases b with _ | b
        · obtain rfl : a = m + 1 := by omega
          rw [ChainComplex.ιTensorObj_D₂_zero_assoc, zero_comp, comp_zero,
            HomologicalComplex₂.ι_D₂, HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp)]
          simp
        · rw [ChainComplex.ιTensorObj_D₂_succ_assoc _ _ a b m hab',
            Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
            HomologicalComplex.ι_mapBifunctorDesc, tensorHom_comp_whiskerLeft_assoc,
            SSet.ιChainComplex_d, sum_tensorHom_right', Preadditive.sum_comp,
            HomologicalComplex₂.ι_D₂, HomologicalComplex₂.d₂_eq _ _ _
              (ComplexShape.down_mk (b + 1) b rfl) _ (by
              simp
              omega),
            eps2_down_nat, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
            doubleComplex_d2_iotaTotal]
          simp only [tensorHom_zsmul, Preadditive.zsmul_comp, ModuleCat.hom_sum,
            LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [iota_classifyTotComp, smul_comm (r₁ * r₂), smul_comm (r₁ * r₂)]
          congr 3
          have hδ :
              bisimpDoubleVal X x σ ((Δ[q] : SSet.{u}).δ j τ) = doubleD2 X a b j y := by
            have h1 : bisimpDoubleVal X x σ ((Δ[q] : SSet.{u}).δ j τ) =
                bisimpBimap X (𝟙 ⦋a⦌ ≫ SSet.stdSimplex.objEquiv σ)
                  (SimplexCategory.δ j ≫ SSet.stdSimplex.objEquiv τ) x := by
              simp only [bisimpDoubleVal, Category.id_comp]
              rfl
            rw [h1, ← bisimpBimap_comp]
            change bisimpBimap X (𝟙 ⦋a⦌) (SimplexCategory.δ j) y = doubleD2 X a b j y
            simp [bisimpBimap, doubleD2, SimplicialObject.δ]
            rfl
          exact congrArg _ hδ
    exact hRHS_val.trans hLHS_val.symm

private theorem iota_classifyTot_f (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q a b n : ℕ} (h : a + b = n) (x : (X _⦋p⦌) _⦋q⦌)
    (σ : (Δ[p] : SSet.{u}) _⦋a⦌) (τ : (Δ[q] : SSet.{u}) _⦋b⦌) (r₁ r₂ : R) :
    (((Δ[p] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R)) σ ⊗ₘ
        (Δ[q] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R)) τ) ≫
      ιTensorObj _ _ a b n h ≫ (classifyTot X x).f n) (r₁ ⊗ₜ r₂) =
    (r₁ * r₂) • ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).ιTotal
      (ComplexShape.down ℕ) a b n h (bisimpDoubleVal X x σ τ) := by
  dsimp only [classifyTot]
  rw [HomologicalComplex.ι_mapBifunctorDesc]
  exact iota_classifyTotComp X h x σ τ r₁ r₂

private theorem classifyTot_add (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q : ℕ} (x y : (X _⦋p⦌) _⦋q⦌) :
    classifyTot X (x + y) = classifyTot X x + classifyTot X y := by
  ext m : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun a b hab ↦ ?_
  have hab' : a + b = m := by simpa using hab
  refine SSet.tensorChainComplexX_hom_ext fun σ τ ↦ ?_
  refine ModuleCat.hom_ext (TensorProduct.ext' fun r₁ r₂ ↦ ?_)
  rw [HomologicalComplex.add_f_apply, Preadditive.comp_add, Preadditive.comp_add]
  simp only [ModuleCat.hom_add, LinearMap.add_apply, iota_classifyTot_f X hab']
  have hbm : bisimpDoubleVal X (x + y) σ τ =
      bisimpDoubleVal X x σ τ + bisimpDoubleVal X y σ τ :=
    map_add (bisimpBimap X (SSet.stdSimplex.objEquiv σ) (SSet.stdSimplex.objEquiv τ)).hom x y
  rw [hbm, map_add, smul_add]

private theorem classifyTot_smul (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    {p q : ℕ} (r : R) (x : (X _⦋p⦌) _⦋q⦌) :
    classifyTot X (r • x) = r • classifyTot X x := by
  ext m : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun a b hab ↦ ?_
  have hab' : a + b = m := by simpa using hab
  refine SSet.tensorChainComplexX_hom_ext fun σ τ ↦ ?_
  refine ModuleCat.hom_ext (TensorProduct.ext' fun r₁ r₂ ↦ ?_)
  rw [HomologicalComplex.smul_f_apply, Linear.comp_smul, Linear.comp_smul]
  simp only [ModuleCat.hom_smul, LinearMap.smul_apply, iota_classifyTot_f X hab']
  have hbm : bisimpDoubleVal X (r • x) σ τ = r • bisimpDoubleVal X x σ τ :=
    map_smul (bisimpBimap X (SSet.stdSimplex.objEquiv σ) (SSet.stdSimplex.objEquiv τ)).hom r x
  rw [hbm, map_smul, smul_comm]

private theorem tensorMap_comp_classifyTot
    (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R))) {p q p' q' : ℕ}
    (f : ⦋p'⦌ ⟶ ⦋p⦌) (g : ⦋q'⦌ ⟶ ⦋q⦌) (x : (X _⦋p⦌) _⦋q⦌) :
    (SSet.chainComplexMap (SSet.stdSimplex.map f) (𝟙_ (ModuleCat.{u} R)) ⊗ₘ
        SSet.chainComplexMap (SSet.stdSimplex.map g) (𝟙_ (ModuleCat.{u} R))) ≫
      classifyTot X x = classifyTot X (bisimpBimap X f g x) := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun a b hab ↦ ?_
  have hab' : a + b = n := by simpa using hab
  refine SSet.tensorChainComplexX_hom_ext fun σ τ ↦ ?_
  refine ModuleCat.hom_ext (TensorProduct.ext' fun r₁ r₂ ↦ ?_)
  rw [HomologicalComplex.comp_f, HomologicalComplex.tensorHom_eq_mapBifunctorMap,
    HomologicalComplex.ι_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f,
    iota_classifyTot_f X hab' x, iota_classifyTot_f X hab' (bisimpBimap X f g x)]
  congr 2
  change bisimpBimap X (SSet.stdSimplex.objEquiv σ ≫ f) (SSet.stdSimplex.objEquiv τ ≫ g) x =
    bisimpBimap X (SSet.stdSimplex.objEquiv σ) (SSet.stdSimplex.objEquiv τ)
      (bisimpBimap X f g x)
  rw [← bisimpBimap_comp]
  rfl

private def diagAWTerm (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    (n : ℕ) (i : Fin (n + 1)) :
    ((alternatingFaceMapComplex (ModuleCat.{u} R)).obj ((SimplicialObject.diag _).obj X)).X n ⟶
      (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).total
        (ComplexShape.down ℕ)).X n :=
  (X.map (SimplexCategory.subinterval (n := n) 0 i (by omega)).op).app (op ⦋n⦌) ≫
    (X _⦋i⦌).map (SimplexCategory.subinterval (n := n) i (n - i) (by omega)).op ≫
    ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).ιTotal (ComplexShape.down ℕ)
      i (n - i) n (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt))

private theorem classifyDiag_comp_diagAlexanderWhitney
    (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R))) {p q : ℕ}
    (x : (X _⦋p⦌) _⦋q⦌) :
    ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map (λ_ (𝟙_ (ModuleCat.{u} R))).hom).app
        ((Δ[p] : SSet.{u}) ⊗ Δ[q]) ≫
      classifyDiag X x ≫ SimplicialObject.diagAlexanderWhitney X =
    SSet.alexanderWhitney (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u})
        (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R)) ≫ classifyTot X x := by
  ext n : 1
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  refine ModuleCat.hom_ext (TensorProduct.ext' fun r₁ r₂ ↦ ?_)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc, iota_classifyDiag_f_assoc,
    SSet.ιChainComplex_alexanderWhitney_f_assoc, Preadditive.sum_comp]
  have hAWf : (SimplicialObject.diagAlexanderWhitney X).f n =
      ∑ i : Fin (n + 1), diagAWTerm X n i := SimplicialObject.diagAlexanderWhitney_f X n
  rw [hAWf, Preadditive.comp_sum, Preadditive.comp_sum, ModuleCat.hom_sum, ModuleCat.hom_sum,
    LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hhi : (i : ℕ) + (n - i) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)
  rw [Category.assoc, iota_classifyTot_f X hhi x]
  have hlam : ((λ_ (𝟙_ (ModuleCat.{u} R))).hom) (r₁ ⊗ₜ r₂) = r₁ * r₂ := by
    simp [smul_eq_mul]
  change (diagAWTerm X n i)
      (toSpanDiag X x σ (((λ_ (𝟙_ (ModuleCat.{u} R))).hom) (r₁ ⊗ₜ r₂))) = _
  rw [hlam, toSpanDiag_apply, map_smul]
  congr 1
  let σ₁ : (Δ[p] : SSet.{u}) _⦋n⦌ := σ.1
  let σ₂ : (Δ[q] : SSet.{u}) _⦋n⦌ := σ.2
  have hbm :
      ((X _⦋i⦌).map (SimplexCategory.subinterval (n := n) i (n - i) (by omega)).op)
        (((X.map (SimplexCategory.subinterval (n := n) 0 i (by omega)).op).app (op ⦋n⦌))
          (bisimpBimap X (SSet.stdSimplex.objEquiv σ₁) (SSet.stdSimplex.objEquiv σ₂) x)) =
        bisimpBimap X
          (SimplexCategory.subinterval (n := n) 0 i (by omega) ≫ SSet.stdSimplex.objEquiv σ₁)
          (SimplexCategory.subinterval (n := n) i (n - i) (by omega) ≫
            SSet.stdSimplex.objEquiv σ₂) x := by
    rw [← bisimpBimap_comp]
    rfl
  exact congrArg (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).ιTotal
    (ComplexShape.down ℕ) i (n - i) n hhi) hbm

private def barDiagShuffleComp (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    (p q n : ℕ) (hpq : p + q = n) :
    (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).X p).X q ⟶
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).obj ((SimplicialObject.diag _).obj X)).X n :=
  ModuleCat.ofHom
    { toFun (x : (X _⦋p⦌) _⦋q⦌) :=
        (SSet.shuffleChain (𝟙_ (ModuleCat.{u} R)) p q n hpq ≫ (classifyDiag X x).f n) (1 : R)
      map_add' (x y : (X _⦋p⦌) _⦋q⦌) := by
        rw [classifyDiag_add, HomologicalComplex.add_f_apply, Preadditive.comp_add]
        rfl
      map_smul' r (x : (X _⦋p⦌) _⦋q⦌) := by
        rw [classifyDiag_smul, HomologicalComplex.smul_f_apply, Linear.comp_smul]
        rfl }

private theorem classifyDiag_whiskerLeft_delta
    (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R))) {p q : ℕ}
    (x : (X _⦋p⦌) _⦋q + 1⦌) (j : Fin (q + 2)) :
    SSet.chainComplexMap ((Δ[p] : SSet.{u}) ◁ SSet.stdSimplex.δ j) (𝟙_ (ModuleCat.{u} R)) ≫
        classifyDiag X x = classifyDiag X ((X _⦋p⦌).δ j x) := by
  have h := chainComplexMap_comp_classifyDiag X (𝟙 ⦋p⦌) (SimplexCategory.δ j) x
  have hδ : SSet.stdSimplex.map (SimplexCategory.δ j) = (SSet.stdSimplex.δ j : Δ[q] ⟶ Δ[q + 1]) :=
    rfl
  rw [hδ] at h
  simpa [SimplicialObject.δ, bisimpBimap] using h

private theorem classifyDiag_whiskerRight_delta
    (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R))) {p q : ℕ}
    (x : (X _⦋p + 1⦌) _⦋q⦌) (i : Fin (p + 2)) :
    SSet.chainComplexMap (SSet.stdSimplex.δ i ▷ (Δ[q] : SSet.{u})) (𝟙_ (ModuleCat.{u} R)) ≫
        classifyDiag X x = classifyDiag X ((X.δ i).app (op ⦋q⦌) x) := by
  have h := chainComplexMap_comp_classifyDiag X (SimplexCategory.δ i) (𝟙 ⦋q⦌) x
  have hδ : SSet.stdSimplex.map (SimplexCategory.δ i) = (SSet.stdSimplex.δ i : Δ[p] ⟶ Δ[p + 1]) :=
    rfl
  rw [hδ] at h
  simpa [SimplicialObject.δ, bisimpBimap] using h

/-- The **diagonal shuffle chain map** `Tot(doubleComplex X) ⟶ C_•(diag X)` for a bisimplicial
`R`-module `X`, defined on bidegree `(p, q)` by pushing forward the universal shuffle chain
`SSet.shuffleChain (𝟙_ (ModuleCat R)) p q (p + q)` along the classifying chain map
`C_•(Δ[p] × Δ[q], R) ⟶ C_•(diag X)`. -/
def barDiagShuffle (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R))) :
    ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).total (ComplexShape.down ℕ) ⟶
      (alternatingFaceMapComplex (ModuleCat.{u} R)).obj ((SimplicialObject.diag _).obj X) where
  f n := ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).totalDesc
    fun p q hpq ↦ barDiagShuffleComp X p q n (by simpa using hpq)
  comm' n m hnm := by
    have hmn : m + 1 = n := by simpa using hnm
    subst hmn
    refine HomologicalComplex₂.total.hom_ext _ fun p q hpq ↦ ?_
    have hpq' : p + q = m + 1 := by simpa using hpq
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    let x' : (X _⦋p⦌) _⦋q⦌ := x
    let R₁ := 𝟙_ (ModuleCat.{u} R)
    rw [HomologicalComplex₂.ι_totalDesc_assoc]
    have hcomm_cd : ((SSet.shuffleChain R₁ p q (m + 1) hpq' ≫
        (((Δ[p] : SSet.{u}) ⊗ Δ[q]).chainComplex R₁).d (m + 1) m) ≫ (classifyDiag X x').f m)
        (1 : R) = (((alternatingFaceMapComplex (ModuleCat.{u} R)).obj
          ((SimplicialObject.diag _).obj X)).d (m + 1) m)
        ((SSet.shuffleChain R₁ p q (m + 1) hpq' ≫ (classifyDiag X x').f (m + 1)) (1 : R)) := by
      rw [Category.assoc, ← (classifyDiag X x').comm (m + 1) m]
      rfl
    change (((alternatingFaceMapComplex (ModuleCat.{u} R)).obj
        ((SimplicialObject.diag _).obj X)).d (m + 1) m)
        ((SSet.shuffleChain R₁ p q (m + 1) hpq' ≫ (classifyDiag X x').f (m + 1)) (1 : R)) = _
    rw [← hcomm_cd, HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.comp_add]
    rcases p with _ | p
    · rcases q with _ | q
      · omega
      · obtain rfl : q = m := by omega
        rw [SSet.shuffleChain_d_zero_succ, Category.assoc, Preadditive.sum_comp,
          Preadditive.comp_sum, HomologicalComplex₂.ι_D₁_assoc,
          HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp), zero_comp, zero_add,
          HomologicalComplex₂.ι_D₂_assoc, HomologicalComplex₂.d₂_eq _ _ _
            (ComplexShape.down_mk (q + 1) q rfl) _ (by simp),
          eps2_down_nat, pow_zero, one_smul, doubleComplex_d2_iotaTotal, Preadditive.sum_comp]
        simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
          HomologicalComplex₂.ι_totalDesc, ModuleCat.hom_sum, LinearMap.sum_apply,
          ModuleCat.hom_zsmul, LinearMap.smul_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        rw [← HomologicalComplex.comp_f, classifyDiag_whiskerLeft_delta X x' j]
        rfl
    · rcases q with _ | q
      · obtain rfl : p = m := by omega
        rw [SSet.shuffleChain_d_succ_zero, Category.assoc, Preadditive.sum_comp,
          Preadditive.comp_sum, HomologicalComplex₂.ι_D₂_assoc,
          HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp), zero_comp, add_zero,
          HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.d₁_eq _ _
            (ComplexShape.down_mk (p + 1) p rfl) _ _ (by simp),
          eps1_down_nat, one_smul, doubleComplex_d1_iotaTotal, Preadditive.sum_comp]
        simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
          HomologicalComplex₂.ι_totalDesc, ModuleCat.hom_sum, LinearMap.sum_apply,
          ModuleCat.hom_zsmul, LinearMap.smul_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        rw [← HomologicalComplex.comp_f, classifyDiag_whiskerRight_delta X x' i]
        rfl
      · rw [SSet.shuffleChain_d_succ_succ _ _ _ _ (by omega), Preadditive.add_comp,
          Preadditive.zsmul_comp, Category.assoc, Category.assoc, Preadditive.sum_comp,
          Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.comp_sum,
          HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.d₁_eq _ _
            (ComplexShape.down_mk (p + 1) p rfl) _ _ (by
              simp
              omega),
          HomologicalComplex₂.ι_D₂_assoc, HomologicalComplex₂.d₂_eq _ _ _
            (ComplexShape.down_mk (q + 1) q rfl) _ (by
              simp
              omega),
          eps1_down_nat, one_smul, eps2_down_nat, Units.smul_def, Units.val_pow_eq_pow_val,
          Units.val_neg, Units.val_one, doubleComplex_d1_iotaTotal, Preadditive.sum_comp,
          Preadditive.zsmul_comp, doubleComplex_d2_iotaTotal, Preadditive.sum_comp]
        simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
          HomologicalComplex₂.ι_totalDesc, ModuleCat.hom_add, LinearMap.add_apply,
          ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 1
          rw [← HomologicalComplex.comp_f, classifyDiag_whiskerRight_delta X x' i]
          rfl
        · congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          rw [← HomologicalComplex.comp_f, classifyDiag_whiskerLeft_delta X x' j]
          rfl

private theorem classifyTot_comp_barDiagShuffle
    (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R))) {p q : ℕ}
    (x : (X _⦋p⦌) _⦋q⦌) :
    classifyTot X x ≫ barDiagShuffle X =
      SSet.shuffle (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u})
          (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R)) ≫
        ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map (λ_ (𝟙_ (ModuleCat.{u} R))).hom).app
          ((Δ[p] : SSet.{u}) ⊗ Δ[q]) ≫ classifyDiag X x := by
  ext n : 1
  refine HomologicalComplex.mapBifunctor.hom_ext fun a b hab ↦ ?_
  have hab' : a + b = n := by simpa using hab
  refine SSet.tensorChainComplexX_hom_ext fun σ τ ↦ ?_
  refine ModuleCat.hom_ext (TensorProduct.ext' fun r₁ r₂ ↦ ?_)
  let R₁ := 𝟙_ (ModuleCat.{u} R)
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    SSet.ιChainComplex_tensorHom_ιChainComplex_shuffle_f_assoc]
  have hLHS : ((((Δ[p] : SSet.{u}).ιChainComplex (R := R₁) σ ⊗ₘ
        (Δ[q] : SSet.{u}).ιChainComplex (R := R₁) τ) ≫ ιTensorObj _ _ a b n hab' ≫
      (classifyTot X x).f n ≫ (barDiagShuffle X).f n)) (r₁ ⊗ₜ r₂) =
      (r₁ * r₂) • (SSet.shuffleChain R₁ a b n hab' ≫ (classifyDiag X
        (bisimpBimap X (SSet.stdSimplex.objEquiv σ) (SSet.stdSimplex.objEquiv τ) x)).f n)
        (1 : R) := by
    have h1 := iota_classifyTot_f X hab' x σ τ r₁ r₂
    change ((barDiagShuffle X).f n) ((((Δ[p] : SSet.{u}).ιChainComplex (R := R₁) σ ⊗ₘ
      (Δ[q] : SSet.{u}).ιChainComplex (R := R₁) τ) ≫
      ιTensorObj _ _ a b n hab' ≫ (classifyTot X x).f n) (r₁ ⊗ₜ r₂)) = _
    rw [h1, map_smul]
    congr 1
    exact ConcreteCategory.congr_hom
      (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).ι_totalDesc _ a b hab') _
  rw [hLHS]
  have hmap : SSet.chainComplexMap (SSet.yonedaEquiv.symm σ ⊗ₘ SSet.yonedaEquiv.symm τ)
        (R₁ ⊗ R₁) ≫ ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map (λ_ R₁).hom).app
        ((Δ[p] : SSet.{u}) ⊗ Δ[q]) ≫ classifyDiag X x =
      ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map (λ_ R₁).hom).app
        ((Δ[a] : SSet.{u}) ⊗ Δ[b]) ≫ classifyDiag X (bisimpBimap X (SSet.stdSimplex.objEquiv σ)
          (SSet.stdSimplex.objEquiv τ) x) := by
    have hnat := ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map (λ_ R₁).hom).naturality
      (SSet.yonedaEquiv.symm σ ⊗ₘ SSet.yonedaEquiv.symm τ)
    rw [← Category.assoc, hnat, Category.assoc]
    exact congrArg _ (chainComplexMap_comp_classifyDiag X (SSet.stdSimplex.objEquiv σ)
      (SSet.stdSimplex.objEquiv τ) x)
  have hf := HomologicalComplex.congr_hom hmap n
  simp only [HomologicalComplex.comp_f] at hf
  rw [hf, SSet.shuffleChain_chainComplexFunctor_map_app_f_assoc]
  have hlam : ((λ_ R₁).hom) (r₁ ⊗ₜ r₂) = r₁ * r₂ := by simp [smul_eq_mul]
  change _ = (SSet.shuffleChain R₁ a b n hab' ≫ (classifyDiag X (bisimpBimap X
    (SSet.stdSimplex.objEquiv σ) (SSet.stdSimplex.objEquiv τ) x)).f n)
    (((λ_ R₁).hom) (r₁ ⊗ₜ r₂))
  rw [hlam]
  simpa using (map_smul (SSet.shuffleChain R₁ a b n hab' ≫ (classifyDiag X (bisimpBimap X
    (SSet.stdSimplex.objEquiv σ) (SSet.stdSimplex.objEquiv τ) x)).f n).hom (r₁ * r₂) (1 : R)).symm

private def awShuffleH (n : ℕ) :
    Homotopy
      (SSet.alexanderWhitney (Δ[n] : SSet.{u}) (Δ[n] : SSet.{u})
          (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R)) ≫
        SSet.shuffle (Δ[n] : SSet.{u}) (Δ[n] : SSet.{u})
          (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R)))
      (𝟙 (((Δ[n] : SSet.{u}) ⊗ Δ[n]).chainComplex
        (𝟙_ (ModuleCat.{u} R) ⊗ 𝟙_ (ModuleCat.{u} R)))) :=
  let R₁ := 𝟙_ (ModuleCat.{u} R)
  SSet.prodChainComplexHomotopy
    (fun K L ↦ SSet.alexanderWhitney K L R₁ R₁ ≫ SSet.shuffle K L R₁ R₁)
    (fun _ _ ↦ 𝟙 _)
    (fun _ _ _ _ f g ↦ by
      rw [SSet.alexanderWhitney_naturality_assoc, SSet.shuffle_naturality, Category.assoc])
    (fun _ _ _ _ _ _ ↦ by rw [Category.comp_id, Category.id_comp])
    (fun _ _ ↦ by simp) (Δ[n] : SSet.{u}) (Δ[n] : SSet.{u})

private def diagAWShuffleStep (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    (i : ℕ) :
    ((alternatingFaceMapComplex (ModuleCat.{u} R)).obj ((SimplicialObject.diag _).obj X)).X i ⟶
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).obj
        ((SimplicialObject.diag _).obj X)).X (i + 1) :=
  let lam := ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map
    (λ_ (𝟙_ (ModuleCat.{u} R))).hom).app ((Δ[i] : SSet.{u}) ⊗ Δ[i])
  let dS : ((Δ[i] : SSet.{u}) ⊗ Δ[i]) _⦋i⦌ :=
    (SSet.yonedaEquiv (𝟙 _), SSet.yonedaEquiv (𝟙 _))
  ModuleCat.ofHom
    { toFun (x : (X _⦋i⦌) _⦋i⦌) :=
        ((((Δ[i] : SSet.{u}) ⊗ Δ[i]).ιChainComplex
            (R := 𝟙_ (ModuleCat.{u} R) ⊗ 𝟙_ (ModuleCat.{u} R)) dS ≫
          (awShuffleH (R := R) i).hom i (i + 1) ≫ lam.f (i + 1) ≫ (classifyDiag X x).f (i + 1)))
          ((1 : R) ⊗ₜ 1)
      map_add' (x y : (X _⦋i⦌) _⦋i⦌) := by
        rw [classifyDiag_add, HomologicalComplex.add_f_apply, Preadditive.comp_add,
          Preadditive.comp_add, Preadditive.comp_add]
        rfl
      map_smul' r (x : (X _⦋i⦌) _⦋i⦌) := by
        rw [classifyDiag_smul, HomologicalComplex.smul_f_apply, Linear.comp_smul,
          Linear.comp_smul, Linear.comp_smul]
        rfl }

private theorem diagAWShuffleHomotopy_hdNext
    (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R))) (n : ℕ)
    (x : ((alternatingFaceMapComplex (ModuleCat.{u} R)).obj
      ((SimplicialObject.diag _).obj X)).X (n + 1)) :
    let R₁ := 𝟙_ (ModuleCat.{u} R)
    let lam (K L : SSet.{u}) :=
      ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map (λ_ R₁).hom).app (K ⊗ L)
    let dS (m : ℕ) : ((Δ[m] : SSet.{u}) ⊗ Δ[m]) _⦋m⦌ :=
      (SSet.yonedaEquiv (𝟙 _), SSet.yonedaEquiv (𝟙 _))
    let x' : (X _⦋n + 1⦌) _⦋n + 1⦌ := x
    ((((Δ[n + 1] : SSet.{u}) ⊗ Δ[n + 1]).ιChainComplex (R := R₁ ⊗ R₁) (dS (n + 1)) ≫
      (((Δ[n + 1] : SSet.{u}) ⊗ Δ[n + 1]).chainComplex (R₁ ⊗ R₁)).d (n + 1) n ≫
      (awShuffleH (R := R) (n + 1)).hom n (n + 1) ≫
      (lam Δ[n + 1] Δ[n + 1]).f (n + 1) ≫ (classifyDiag X x').f (n + 1))) ((1 : R) ⊗ₜ 1) =
    (diagAWShuffleStep X n)
      ((((alternatingFaceMapComplex (ModuleCat.{u} R)).obj
        ((SimplicialObject.diag _).obj X)).d (n + 1) n) x) := by
  intro R₁ lam dS x'
  rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, alternatingFaceMapComplex_obj_d,
    AlternatingFaceMapComplex.objD, ModuleCat.hom_sum, LinearMap.sum_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply]
  let gᵢ : Fin (n + 2) → (X _⦋n⦌) _⦋n⦌ :=
    fun i ↦ ((SimplicialObject.diag _).obj X).δ i x
  let g : Fin (n + 2) → (X _⦋n⦌) _⦋n⦌ :=
    fun i ↦ (-1 : ℤ) ^ (i : ℕ) • gᵢ i
  change _ = ((((Δ[n] : SSet.{u}) ⊗ Δ[n]).ιChainComplex (R := R₁ ⊗ R₁) (dS n) ≫
    (awShuffleH (R := R) n).hom n (n + 1) ≫ (lam Δ[n] Δ[n]).f (n + 1) ≫
    (classifyDiag X (∑ i : Fin (n + 2), g i)).f (n + 1))) ((1 : R) ⊗ₜ 1)
  rw [classifyDiag_sum, homologicalComplex_sum_f, Preadditive.comp_sum,
    Preadditive.comp_sum, Preadditive.comp_sum]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [g]
  rw [classifyDiag_zsmul X ((-1 : ℤ) ^ (i : ℕ)) (gᵢ i),
    HomologicalComplex.zsmul_f_apply, Preadditive.comp_zsmul, Preadditive.comp_zsmul,
    Preadditive.comp_zsmul]
  simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply]
  congr 1
  have hface :
      ((Δ[n + 1] : SSet.{u}) ⊗ Δ[n + 1]).ιChainComplex (R := R₁ ⊗ R₁)
          (((Δ[n + 1] : SSet.{u}) ⊗ Δ[n + 1]).δ i (dS (n + 1))) =
        ((Δ[n] : SSet.{u}) ⊗ Δ[n]).ιChainComplex (dS n) ≫
          (SSet.chainComplexMap (SSet.stdSimplex.δ i ⊗ₘ SSet.stdSimplex.δ i)
            (R₁ ⊗ R₁)).f n := by
    rw [SSet.ι_chainComplexMap_f]
    rfl
  rw [hface, Category.assoc]
  have hnatH :
      (SSet.chainComplexMap (SSet.stdSimplex.δ i ⊗ₘ SSet.stdSimplex.δ i)
          (R₁ ⊗ R₁)).f n ≫ (awShuffleH (R := R) (n + 1)).hom n (n + 1) =
      (awShuffleH (R := R) n).hom n (n + 1) ≫
        (SSet.chainComplexMap (SSet.stdSimplex.δ i ⊗ₘ SSet.stdSimplex.δ i)
          (R₁ ⊗ R₁)).f (n + 1) :=
    SSet.prodChainComplexHomotopy_hom_naturality _ _ _ _ _
      (SSet.stdSimplex.δ i) (SSet.stdSimplex.δ i) n (n + 1)
  change (((Δ[n] : SSet.{u}) ⊗ Δ[n]).ιChainComplex (dS n) ≫
      ((SSet.chainComplexMap (SSet.stdSimplex.δ i ⊗ₘ SSet.stdSimplex.δ i) _).f n ≫
        (awShuffleH (R := R) (n + 1)).hom n (n + 1)) ≫
      (lam Δ[n + 1] Δ[n + 1]).f (n + 1) ≫ (classifyDiag X x').f (n + 1)) _ = _
  rw [hnatH, Category.assoc]
  have hnatL := HomologicalComplex.congr_hom
    (((SSet.chainComplexFunctor (ModuleCat.{u} R)).map (λ_ R₁).hom).naturality
      (SSet.stdSimplex.δ i ⊗ₘ SSet.stdSimplex.δ i)) (n + 1)
  have hcd : (((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj R₁).map
        (SSet.stdSimplex.δ i ⊗ₘ SSet.stdSimplex.δ i)).f (n + 1) ≫
      (classifyDiag X x').f (n + 1) = (classifyDiag X (gᵢ i)).f (n + 1) := by
    have h := HomologicalComplex.congr_hom
      (chainComplexMap_comp_classifyDiag X (SimplexCategory.δ i)
        (SimplexCategory.δ i) x') (n + 1)
    rw [HomologicalComplex.comp_f, show SSet.stdSimplex.map (SimplexCategory.δ i) =
      (SSet.stdSimplex.δ i : Δ[n] ⟶ Δ[n + 1]) from rfl] at h
    exact h
  simp only [HomologicalComplex.comp_f] at hnatL
  dsimp only [lam]
  rw [reassoc_of% hnatL, hcd]

private def diagAWShuffleHomotopy (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R))) :
    Homotopy (SimplicialObject.diagAlexanderWhitney X ≫ barDiagShuffle X)
      (𝟙 ((alternatingFaceMapComplex (ModuleCat.{u} R)).obj
        ((SimplicialObject.diag _).obj X))) :=
  let R₁ := 𝟙_ (ModuleCat.{u} R)
  let lam (K L : SSet.{u}) :=
    ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map (λ_ R₁).hom).app (K ⊗ L)
  let dS (n : ℕ) : ((Δ[n] : SSet.{u}) ⊗ Δ[n]) _⦋n⦌ :=
    (SSet.yonedaEquiv (𝟙 _), SSet.yonedaEquiv (𝟙 _))
  let H (n : ℕ) := awShuffleH (R := R) n
  { hom i j := if h : i + 1 = j then diagAWShuffleStep X i ≫ eqToHom (congrArg _ h) else 0
    zero _ _ h := dite_eq_right_iff.2 fun h' ↦ absurd h' h
    comm n := by
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      let x' : (X _⦋n⦌) _⦋n⦌ := x
      have hval : ((((Δ[n] : SSet.{u}) ⊗ Δ[n]).ιChainComplex (R := R₁ ⊗ R₁) (dS n) ≫
            (lam Δ[n] Δ[n]).f n ≫ (classifyDiag X x').f n)) ((1 : R) ⊗ₜ 1) = x := by
        rw [SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc, iota_classifyDiag_f]
        change toSpanDiag X x' (dS n) (((λ_ R₁).hom) ((1 : R) ⊗ₜ 1)) = x
        rw [toSpanDiag_apply]
        change (((λ_ R₁).hom) ((1 : R) ⊗ₜ (1 : R))) • bisimpBimap X (𝟙 ⦋n⦌) (𝟙 ⦋n⦌) x' = x
        rw [bisimpBimap_id]
        simp [x']
        rfl
      have hid : x = ((((Δ[n] : SSet.{u}) ⊗ Δ[n]).ιChainComplex (R := R₁ ⊗ R₁) (dS n) ≫
            𝟙 _ ≫ (lam Δ[n] Δ[n]).f n ≫ (classifyDiag X x').f n)) ((1 : R) ⊗ₜ 1) := by
        rw [Category.id_comp]
        exact hval.symm
      have hAW : ((SimplicialObject.diagAlexanderWhitney X ≫ barDiagShuffle X).f n) x =
            ((((Δ[n] : SSet.{u}) ⊗ Δ[n]).ιChainComplex (R := R₁ ⊗ R₁) (dS n) ≫
              (SSet.alexanderWhitney (Δ[n] : SSet.{u}) (Δ[n] : SSet.{u}) R₁ R₁ ≫
                SSet.shuffle (Δ[n] : SSet.{u}) (Δ[n] : SSet.{u}) R₁ R₁).f n ≫
              (lam Δ[n] Δ[n]).f n ≫ (classifyDiag X x').f n)) ((1 : R) ⊗ₜ 1) := by
        have h1 := HomologicalComplex.congr_hom (classifyDiag_comp_diagAlexanderWhitney X x') n
        have h2 := HomologicalComplex.congr_hom (classifyTot_comp_barDiagShuffle X x') n
        have h3 : (lam Δ[n] Δ[n]).f n ≫ (classifyDiag X x').f n ≫
              (SimplicialObject.diagAlexanderWhitney X ≫ barDiagShuffle X).f n =
            (SSet.alexanderWhitney (Δ[n] : SSet.{u}) (Δ[n] : SSet.{u}) R₁ R₁ ≫
              SSet.shuffle (Δ[n] : SSet.{u}) (Δ[n] : SSet.{u}) R₁ R₁).f n ≫
              (lam Δ[n] Δ[n]).f n ≫ (classifyDiag X x').f n := by
          simp only [lam, HomologicalComplex.comp_f, Category.assoc] at h1 h2 ⊢
          rw [reassoc_of% h1, h2]
        conv_lhs => rw [← hval]
        exact ConcreteCategory.congr_hom
          (congrArg (((Δ[n] : SSet.{u}) ⊗ Δ[n]).ιChainComplex (dS n) ≫ ·) h3)
          ((1 : R) ⊗ₜ 1)
      have hcomm := (H n).comm n
      have hprev : (H n).hom n (n + 1) ≫
            (((Δ[n] : SSet.{u}) ⊗ Δ[n]).chainComplex (R₁ ⊗ R₁)).d (n + 1) n ≫
            (lam Δ[n] Δ[n]).f n ≫ (classifyDiag X x').f n =
          (H n).hom n (n + 1) ≫ (lam Δ[n] Δ[n]).f (n + 1) ≫
            (classifyDiag X x').f (n + 1) ≫
            (((alternatingFaceMapComplex (ModuleCat.{u} R)).obj
              ((SimplicialObject.diag _).obj X)).d (n + 1) n) := by
        dsimp only [lam]
        rw [← (((SSet.chainComplexFunctor (ModuleCat.{u} R)).map
          (λ_ R₁).hom).app _).comm_assoc, ← (classifyDiag X x').comm]
      cases n with
      | zero =>
        simp only [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex,
          ↓reduceDIte, eqToHom_refl, Category.comp_id, HomologicalComplex.id_f] at hcomm ⊢
        rw [zero_add] at hcomm
        change ((SimplicialObject.diagAlexanderWhitney X ≫ barDiagShuffle X).f 0) x = _
        rw [hAW, hcomm, Preadditive.add_comp, Preadditive.comp_add, Category.assoc, hprev]
        simp only [ModuleCat.hom_add, LinearMap.add_apply, zero_add]
        rw [← hid]
        rfl
      | succ n =>
        simp only [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
          ↓reduceDIte, eqToHom_refl, Category.comp_id, HomologicalComplex.id_f] at hcomm ⊢
        have hdNext := diagAWShuffleHomotopy_hdNext X n x
        change ((SimplicialObject.diagAlexanderWhitney X ≫ barDiagShuffle X).f (n + 1)) x = _
        rw [hAW, hcomm]
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
          ModuleCat.hom_add, LinearMap.add_apply]
        rw [hprev, hdNext, ← hid]
        rfl }

private theorem iota_top_eq_comp_id' (a : ℕ) :
    (Δ[a] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R))
        (SSet.yonedaEquiv (𝟙 (Δ[a] : SSet.{u}))) =
      (Δ[a] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R))
          (SSet.yonedaEquiv (𝟙 (Δ[a] : SSet.{u}))) ≫
        (SSet.chainComplexMap (𝟙 (Δ[a] : SSet.{u})) (𝟙_ (ModuleCat.{u} R))).f a := by
  change _ = _ ≫ (((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj _).map _).f a
  rw [CategoryTheory.Functor.map_id, HomologicalComplex.id_f, Category.comp_id]

private theorem iota_delta_top_tensor_top (p q : ℕ) (i : Fin (p + 2)) :
    (Δ[p + 1] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R))
          ((Δ[p + 1] : SSet.{u}).δ i (SSet.yonedaEquiv (𝟙 (Δ[p + 1] : SSet.{u})))) ⊗ₘ
        (Δ[q] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R))
          (SSet.yonedaEquiv (𝟙 (Δ[q] : SSet.{u}))) =
      ((Δ[p] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R))
            (SSet.yonedaEquiv (𝟙 (Δ[p] : SSet.{u}))) ⊗ₘ
          (Δ[q] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R))
            (SSet.yonedaEquiv (𝟙 (Δ[q] : SSet.{u})))) ≫
        ((SSet.chainComplexMap (SSet.stdSimplex.δ i) (𝟙_ (ModuleCat.{u} R))).f p ⊗ₘ
          (SSet.chainComplexMap (𝟙 (Δ[q] : SSet.{u})) (𝟙_ (ModuleCat.{u} R))).f q) := by
  rw [tensorHom_comp_tensorHom, SSet.ι_chainComplexMap_f, ← iota_top_eq_comp_id' q]
  rfl

private theorem iota_top_tensor_delta_top (p q : ℕ) (j : Fin (q + 2)) :
    (Δ[p] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R))
          (SSet.yonedaEquiv (𝟙 (Δ[p] : SSet.{u}))) ⊗ₘ
        (Δ[q + 1] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R))
          ((Δ[q + 1] : SSet.{u}).δ j (SSet.yonedaEquiv (𝟙 (Δ[q + 1] : SSet.{u})))) =
      ((Δ[p] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R))
            (SSet.yonedaEquiv (𝟙 (Δ[p] : SSet.{u}))) ⊗ₘ
          (Δ[q] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R))
            (SSet.yonedaEquiv (𝟙 (Δ[q] : SSet.{u})))) ≫
        ((SSet.chainComplexMap (𝟙 (Δ[p] : SSet.{u})) (𝟙_ (ModuleCat.{u} R))).f p ⊗ₘ
          (SSet.chainComplexMap (SSet.stdSimplex.δ j) (𝟙_ (ModuleCat.{u} R))).f q) := by
  rw [tensorHom_comp_tensorHom]
  congr 1
  · exact iota_top_eq_comp_id' p
  · rw [SSet.ι_chainComplexMap_f]
    rfl

private def barDiagShuffleAWStep (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    (i : ℕ) :
    (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).total
        (ComplexShape.down ℕ)).X i ⟶
      (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).total
        (ComplexShape.down ℕ)).X (i + 1) :=
  let R₁ := 𝟙_ (ModuleCat.{u} R)
  let top (a : ℕ) : (Δ[a] : SSet.{u}) _⦋a⦌ := SSet.yonedaEquiv (𝟙 _)
  let H (p q : ℕ) :=
    SSet.shuffleAlexanderWhitneyHomotopy (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) R₁ R₁
  ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).totalDesc fun p q hpq ↦
    ModuleCat.ofHom
      { toFun (x : (X _⦋p⦌) _⦋q⦌) :=
          ((((Δ[p] : SSet.{u}).ιChainComplex (R := R₁) (top p) ⊗ₘ
              (Δ[q] : SSet.{u}).ιChainComplex (R := R₁) (top q)) ≫
            ιTensorObj _ _ p q i (by simpa using hpq) ≫
            (H p q).hom i (i + 1) ≫ (classifyTot X x).f (i + 1))) ((1 : R) ⊗ₜ 1)
        map_add' (x y : (X _⦋p⦌) _⦋q⦌) := by
          rw [classifyTot_add, HomologicalComplex.add_f_apply, Preadditive.comp_add,
            Preadditive.comp_add, Preadditive.comp_add]
          rfl
        map_smul' r (x : (X _⦋p⦌) _⦋q⦌) := by
          rw [classifyTot_smul, HomologicalComplex.smul_f_apply, Linear.comp_smul,
            Linear.comp_smul, Linear.comp_smul]
          rfl }

private theorem iotaTotal_barDiagShuffleAWStep
    (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    (p q i : ℕ) (hpq : p + q = i)
    (x : (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).X p).X q) :
    (barDiagShuffleAWStep X i)
        (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).ιTotal
          (ComplexShape.down ℕ) p q i hpq x) =
      ((((Δ[p] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R))
            (SSet.yonedaEquiv (𝟙 (Δ[p] : SSet.{u}))) ⊗ₘ
          (Δ[q] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R))
            (SSet.yonedaEquiv (𝟙 (Δ[q] : SSet.{u})))) ≫
        ιTensorObj _ _ p q i hpq ≫
        (SSet.shuffleAlexanderWhitneyHomotopy (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u})
          (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R))).hom i (i + 1) ≫
        (classifyTot X x).f (i + 1))) ((1 : R) ⊗ₜ 1) :=
  ConcreteCategory.congr_hom
    (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).ι_totalDesc _ p q hpq) x

private theorem barDiagShuffleAW_D1_step (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    (p q n : ℕ) (hpq' : p + 1 + q = n + 1) (x : (X _⦋p + 1⦌) _⦋q⦌) (i : Fin (p + 2)) :
    ((((Δ[p + 1] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R))
          ((Δ[p + 1] : SSet.{u}).δ i (SSet.yonedaEquiv (𝟙 (Δ[p + 1] : SSet.{u})))) ⊗ₘ
        (Δ[q] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R))
          (SSet.yonedaEquiv (𝟙 (Δ[q] : SSet.{u})))) ≫ ιTensorObj _ _ p q n (by omega) ≫
      (SSet.shuffleAlexanderWhitneyHomotopy (Δ[p + 1] : SSet.{u}) (Δ[q] : SSet.{u})
        (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R))).hom n (n + 1) ≫
      (classifyTot X x).f (n + 1))) ((1 : R) ⊗ₜ 1) =
    (doubleD1 X p q i ≫ ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).ιTotal
      (ComplexShape.down ℕ) p q n (show p + q = n by omega) ≫ barDiagShuffleAWStep X n) x := by
  let R₁ := 𝟙_ (ModuleCat.{u} R)
  rw [iota_delta_top_tensor_top (R := R) p q i, Category.assoc,
    ← HomologicalComplex.ι_tensorHom_assoc]
  have hnat := SSet.shuffleAlexanderWhitneyHomotopy_hom_naturality
    (R := R₁) (S := R₁) (SSet.stdSimplex.δ i) (𝟙 (Δ[q] : SSet.{u})) n (n + 1)
  have hct : (SSet.chainComplexMap (SSet.stdSimplex.δ i) R₁ ⊗ₘ
        SSet.chainComplexMap (𝟙 (Δ[q] : SSet.{u})) R₁).f (n + 1) ≫
      (classifyTot X x).f (n + 1) = (classifyTot X (doubleD1 X p q i x)).f (n + 1) := by
    have h := HomologicalComplex.congr_hom
      (tensorMap_comp_classifyTot X (SimplexCategory.δ i) (𝟙 ⦋q⦌) x) (n + 1)
    rw [HomologicalComplex.comp_f, show SSet.stdSimplex.map (SimplexCategory.δ i) =
      (SSet.stdSimplex.δ i : Δ[p] ⟶ Δ[p + 1]) from rfl, CategoryTheory.Functor.map_id,
      show bisimpBimap X (SimplexCategory.δ i) (𝟙 ⦋q⦌) x = doubleD1 X p q i x by
        simp [bisimpBimap, doubleD1, SimplicialObject.δ]
        rfl] at h
    exact h
  change (((Δ[p] : SSet.{u}).ιChainComplex (SSet.yonedaEquiv (𝟙 _)) ⊗ₘ
      (Δ[q] : SSet.{u}).ιChainComplex (SSet.yonedaEquiv (𝟙 _))) ≫
    ιTensorObj _ _ p q n (by omega) ≫ ((SSet.chainComplexMap (SSet.stdSimplex.δ i) R₁ ⊗ₘ
        SSet.chainComplexMap (𝟙 (Δ[q] : SSet.{u})) R₁).f n ≫
      (SSet.shuffleAlexanderWhitneyHomotopy (Δ[p + 1] : SSet.{u}) (Δ[q] : SSet.{u}) R₁ R₁).hom
        n (n + 1)) ≫ (classifyTot X x).f (n + 1)) _ = _
  rw [hnat, Category.assoc, hct]
  exact (iotaTotal_barDiagShuffleAWStep X p q n (by omega) (doubleD1 X p q i x)).symm

private theorem barDiagShuffleAW_D2_step (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    (p q n : ℕ) (hpq' : p + (q + 1) = n + 1) (x : (X _⦋p⦌) _⦋q + 1⦌) (j : Fin (q + 2)) :
    ((((Δ[p] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R))
          (SSet.yonedaEquiv (𝟙 (Δ[p] : SSet.{u}))) ⊗ₘ
        (Δ[q + 1] : SSet.{u}).ιChainComplex (R := 𝟙_ (ModuleCat.{u} R))
          ((Δ[q + 1] : SSet.{u}).δ j (SSet.yonedaEquiv (𝟙 (Δ[q + 1] : SSet.{u}))))) ≫
      ιTensorObj _ _ p q n (by omega) ≫
      (SSet.shuffleAlexanderWhitneyHomotopy (Δ[p] : SSet.{u}) (Δ[q + 1] : SSet.{u})
        (𝟙_ (ModuleCat.{u} R)) (𝟙_ (ModuleCat.{u} R))).hom n (n + 1) ≫
      (classifyTot X x).f (n + 1))) ((1 : R) ⊗ₜ 1) =
    (doubleD2 X p q j ≫ ((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).ιTotal
      (ComplexShape.down ℕ) p q n (show p + q = n by omega) ≫ barDiagShuffleAWStep X n) x := by
  let R₁ := 𝟙_ (ModuleCat.{u} R)
  rw [iota_top_tensor_delta_top (R := R) p q j, Category.assoc,
    ← HomologicalComplex.ι_tensorHom_assoc]
  have hnat := SSet.shuffleAlexanderWhitneyHomotopy_hom_naturality
    (R := R₁) (S := R₁) (𝟙 (Δ[p] : SSet.{u})) (SSet.stdSimplex.δ j) n (n + 1)
  have hct : (SSet.chainComplexMap (𝟙 (Δ[p] : SSet.{u})) R₁ ⊗ₘ
        SSet.chainComplexMap (SSet.stdSimplex.δ j) R₁).f (n + 1) ≫
      (classifyTot X x).f (n + 1) = (classifyTot X (doubleD2 X p q j x)).f (n + 1) := by
    have h := HomologicalComplex.congr_hom
      (tensorMap_comp_classifyTot X (𝟙 ⦋p⦌) (SimplexCategory.δ j) x) (n + 1)
    rw [HomologicalComplex.comp_f, show SSet.stdSimplex.map (SimplexCategory.δ j) =
      (SSet.stdSimplex.δ j : Δ[q] ⟶ Δ[q + 1]) from rfl, CategoryTheory.Functor.map_id,
      show bisimpBimap X (𝟙 ⦋p⦌) (SimplexCategory.δ j) x = doubleD2 X p q j x by
        simp [bisimpBimap, doubleD2, SimplicialObject.δ]
        rfl] at h
    exact h
  change (((Δ[p] : SSet.{u}).ιChainComplex (SSet.yonedaEquiv (𝟙 _)) ⊗ₘ
      (Δ[q] : SSet.{u}).ιChainComplex (SSet.yonedaEquiv (𝟙 _))) ≫
    ιTensorObj _ _ p q n (by omega) ≫ ((SSet.chainComplexMap (𝟙 (Δ[p] : SSet.{u})) R₁ ⊗ₘ
        SSet.chainComplexMap (SSet.stdSimplex.δ j) R₁).f n ≫
      (SSet.shuffleAlexanderWhitneyHomotopy (Δ[p] : SSet.{u}) (Δ[q + 1] : SSet.{u}) R₁ R₁).hom
        n (n + 1)) ≫ (classifyTot X x).f (n + 1)) _ = _
  rw [hnat, Category.assoc, hct]
  exact (iotaTotal_barDiagShuffleAWStep X p q n (by omega) (doubleD2 X p q j x)).symm

private theorem barDiagShuffleAWHomotopy_hdNext
    (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R)))
    (p q n : ℕ) (hpq' : p + q = n + 1)
    (x : (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).X p).X q) :
    let R₁ := 𝟙_ (ModuleCat.{u} R)
    let DC := (SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X
    let DT := DC.total (ComplexShape.down ℕ)
    let top (a : ℕ) : (Δ[a] : SSet.{u}) _⦋a⦌ := SSet.yonedaEquiv (𝟙 _)
    let x' : (X _⦋p⦌) _⦋q⦌ := x
    let ιpq := (Δ[p] : SSet.{u}).ιChainComplex (R := R₁) (top p) ⊗ₘ
      (Δ[q] : SSet.{u}).ιChainComplex (R := R₁) (top q)
    (ιpq ≫ ιTensorObj _ _ p q (n + 1) hpq' ≫
      (((Δ[p] : SSet.{u}).chainComplex R₁ ⊗ (Δ[q] : SSet.{u}).chainComplex R₁).d
        (n + 1) n) ≫
      (SSet.shuffleAlexanderWhitneyHomotopy (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) R₁ R₁).hom
        n (n + 1) ≫ (classifyTot X x').f (n + 1)) ((1 : R) ⊗ₜ 1) =
    ((DC.ιTotal (ComplexShape.down ℕ) p q (n + 1) hpq' ≫
      DT.d (n + 1) n ≫ barDiagShuffleAWStep X n)) x := by
  intro R₁ DC DT top x' ιpq
  have hD : (((Δ[p] : SSet.{u}).chainComplex R₁ ⊗
        (Δ[q] : SSet.{u}).chainComplex R₁).d (n + 1) n) =
      HomologicalComplex.mapBifunctor.D₁ _ _ (curriedTensor (ModuleCat.{u} R))
          (ComplexShape.down ℕ) (n + 1) n +
        HomologicalComplex.mapBifunctor.D₂ _ _ (curriedTensor (ModuleCat.{u} R))
          (ComplexShape.down ℕ) (n + 1) n :=
    HomologicalComplex.mapBifunctor.d_eq _ _ _ _ (n + 1) n
  rw [hD, HomologicalComplex₂.total_d, Preadditive.add_comp, Preadditive.add_comp,
    Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_add]
  simp only [ModuleCat.hom_add, LinearMap.add_apply]
  congr 1
  · rcases p with _ | p
    · obtain rfl : q = n + 1 := by omega
      rw [ChainComplex.ιTensorObj_D₁_zero_assoc, zero_comp, comp_zero,
        HomologicalComplex₂.ι_D₁_assoc,
        HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by simp), zero_comp]
      simp
    · rw [ChainComplex.ιTensorObj_D₁_succ_assoc _ _ p q n hpq',
        tensorHom_comp_whiskerRight_assoc, SSet.ιChainComplex_d, sum_tensorHom_left',
        Preadditive.sum_comp, HomologicalComplex₂.ι_D₁_assoc, HomologicalComplex₂.d₁_eq _ _
          (ComplexShape.down_mk (p + 1) p rfl) _ _ (by
              simp
              omega),
        eps1_down_nat, one_smul, doubleComplex_d1_iotaTotal, Preadditive.sum_comp]
      simp only [Category.assoc, zsmul_tensorHom, Preadditive.zsmul_comp,
        ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
      refine Finset.sum_congr rfl fun i _ ↦
        congrArg _ (barDiagShuffleAW_D1_step X p q n hpq' x' i)
  · rcases q with _ | q
    · obtain rfl : p = n + 1 := by omega
      rw [ChainComplex.ιTensorObj_D₂_zero_assoc, zero_comp, comp_zero,
        HomologicalComplex₂.ι_D₂_assoc,
        HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by simp), zero_comp]
      simp
    · rw [ChainComplex.ιTensorObj_D₂_succ_assoc _ _ p q n hpq',
        Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc,
        tensorHom_comp_whiskerLeft_assoc, SSet.ιChainComplex_d, sum_tensorHom_right',
        Preadditive.sum_comp, HomologicalComplex₂.ι_D₂_assoc, HomologicalComplex₂.d₂_eq _ _
          _ (ComplexShape.down_mk (q + 1) q rfl) _ (by
              simp
              omega),
        eps2_down_nat, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg,
        Units.val_one, Preadditive.zsmul_comp, doubleComplex_d2_iotaTotal,
        Preadditive.sum_comp]
      simp only [Category.assoc, tensorHom_zsmul, Preadditive.zsmul_comp,
        ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦
        congrArg _ (barDiagShuffleAW_D2_step X p q n hpq' x' j)

private def barDiagShuffleAWHomotopy (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R))) :
    Homotopy (barDiagShuffle X ≫ SimplicialObject.diagAlexanderWhitney X)
      (𝟙 (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).total
        (ComplexShape.down ℕ))) :=
  let R₁ := 𝟙_ (ModuleCat.{u} R)
  let DC := (SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X
  let DT := DC.total (ComplexShape.down ℕ)
  let top (a : ℕ) : (Δ[a] : SSet.{u}) _⦋a⦌ := SSet.yonedaEquiv (𝟙 _)
  let H (p q : ℕ) :=
    SSet.shuffleAlexanderWhitneyHomotopy (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) R₁ R₁
  { hom i j := if h : i + 1 = j then barDiagShuffleAWStep X i ≫ eqToHom (congrArg _ h) else 0
    zero _ _ h := dite_eq_right_iff.2 fun h' ↦ absurd h' h
    comm n := by
      refine HomologicalComplex₂.total.hom_ext _ fun p q hpq ↦ ?_
      have hpq' : p + q = n := by simpa using hpq
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      let x' : (X _⦋p⦌) _⦋q⦌ := x
      let ιpq := (Δ[p] : SSet.{u}).ιChainComplex (R := R₁) (top p) ⊗ₘ
        (Δ[q] : SSet.{u}).ιChainComplex (R := R₁) (top q)
      have hval : (ιpq ≫ ιTensorObj _ _ p q n hpq' ≫ (classifyTot X x').f n) ((1 : R) ⊗ₜ 1) =
          DC.ιTotal (ComplexShape.down ℕ) p q n hpq' x := by
        rw [iota_classifyTot_f X hpq' x']
        change (1 * 1 : R) • DC.ιTotal (ComplexShape.down ℕ) p q n hpq'
          (bisimpBimap X (𝟙 ⦋p⦌) (𝟙 ⦋q⦌) x') = _
        rw [bisimpBimap_id]
        simp [x']
        rfl
      have hid : DC.ιTotal (ComplexShape.down ℕ) p q n hpq' x =
            (ιpq ≫ ιTensorObj _ _ p q n hpq' ≫ 𝟙 (((Δ[p] : SSet.{u}).chainComplex R₁ ⊗
              (Δ[q] : SSet.{u}).chainComplex R₁).X n) ≫ (classifyTot X x').f n)
              ((1 : R) ⊗ₜ 1) := by
        have h1 : 𝟙 (((Δ[p] : SSet.{u}).chainComplex R₁ ⊗
            (Δ[q] : SSet.{u}).chainComplex R₁).X n) ≫ (classifyTot X x').f n =
            (classifyTot X x').f n := Category.id_comp _
        rw [h1]
        exact hval.symm
      have hSA : ((DC.ιTotal (ComplexShape.down ℕ) p q n hpq' ≫
            (barDiagShuffle X ≫ SimplicialObject.diagAlexanderWhitney X).f n)) x =
          (ιpq ≫ ιTensorObj _ _ p q n hpq' ≫
          (SSet.shuffle (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) R₁ R₁ ≫
            SSet.alexanderWhitney (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) R₁ R₁).f n ≫
          (classifyTot X x').f n) ((1 : R) ⊗ₜ 1) := by
        have h1 := HomologicalComplex.congr_hom (classifyTot_comp_barDiagShuffle X x') n
        have h2 := HomologicalComplex.congr_hom (classifyDiag_comp_diagAlexanderWhitney X x') n
        have h3 : (classifyTot X x').f n ≫
              (barDiagShuffle X ≫ SimplicialObject.diagAlexanderWhitney X).f n =
            (SSet.shuffle (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) R₁ R₁ ≫
              SSet.alexanderWhitney (Δ[p] : SSet.{u}) (Δ[q] : SSet.{u}) R₁ R₁).f n ≫
              (classifyTot X x').f n := by
          simp only [HomologicalComplex.comp_f, Category.assoc] at h1 h2 ⊢
          rw [reassoc_of% h1, h2]
        change ((barDiagShuffle X ≫ SimplicialObject.diagAlexanderWhitney X).f n)
          (DC.ιTotal (ComplexShape.down ℕ) p q n hpq' x) = _
        conv_lhs => rw [← hval]
        exact ConcreteCategory.congr_hom
          (congrArg (ιpq ≫ ιTensorObj _ _ p q n hpq' ≫ ·) h3) ((1 : R) ⊗ₜ 1)
      have hcomm := (H p q).comm n
      have hprev : (H p q).hom n (n + 1) ≫ (((Δ[p] : SSet.{u}).chainComplex R₁ ⊗
            (Δ[q] : SSet.{u}).chainComplex R₁).d (n + 1) n) ≫ (classifyTot X x').f n =
          (H p q).hom n (n + 1) ≫ (classifyTot X x').f (n + 1) ≫ DT.d (n + 1) n := by
        rw [← (classifyTot X x').comm]
      have hprevTerm : (ιpq ≫ ιTensorObj _ _ p q n hpq' ≫ (H p q).hom n (n + 1) ≫
            (classifyTot X x').f (n + 1) ≫ DT.d (n + 1) n) ((1 : R) ⊗ₜ 1) =
          ((DC.ιTotal (ComplexShape.down ℕ) p q n hpq' ≫ barDiagShuffleAWStep X n ≫
            DT.d (n + 1) n)) x := by
        change DT.d (n + 1) n _ = _
        exact congrArg _ (iotaTotal_barDiagShuffleAWStep X p q n hpq' x).symm
      cases n with
      | zero =>
        simp only [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex,
          ↓reduceDIte, eqToHom_refl, Category.comp_id, HomologicalComplex.id_f,
          Preadditive.comp_add] at hcomm ⊢
        rw [zero_add] at hcomm
        change ((DC.ιTotal (ComplexShape.down ℕ) p q 0 hpq' ≫
          (barDiagShuffle X ≫ SimplicialObject.diagAlexanderWhitney X).f 0)) x = _
        rw [hSA, hcomm, Preadditive.add_comp, Preadditive.comp_add, Preadditive.comp_add,
          Category.assoc, hprev]
        simp only [ModuleCat.hom_add, LinearMap.add_apply, comp_zero, zero_add]
        rw [hprevTerm, ← hid]
      | succ n =>
        simp only [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex,
          ↓reduceDIte, eqToHom_refl, Category.comp_id, HomologicalComplex.id_f,
          Preadditive.comp_add] at hcomm ⊢
        have hdNext := barDiagShuffleAWHomotopy_hdNext X p q n hpq' x
        change ((DC.ιTotal (ComplexShape.down ℕ) p q (n + 1) hpq' ≫
          (barDiagShuffle X ≫ SimplicialObject.diagAlexanderWhitney X).f (n + 1))) x = _
        rw [hSA, hcomm]
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
          ModuleCat.hom_add, LinearMap.add_apply]
        rw [hprev, hdNext, hprevTerm, ← hid] }

/-- **Generalized Eilenberg–Zilber theorem for bisimplicial `R`-modules**:
`SimplicialObject.diagAlexanderWhitney X` is a chain homotopy equivalence with homotopy inverse
`barDiagShuffle X`. -/
def barDiagEilenbergZilberHomotopyEquiv
    (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R))) :
    HomotopyEquiv
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).obj ((SimplicialObject.diag _).obj X))
      (((SimplicialObject.doubleComplex (ModuleCat.{u} R)).obj X).total
        (ComplexShape.down ℕ)) where
  hom := SimplicialObject.diagAlexanderWhitney X
  inv := barDiagShuffle X
  homotopyHomInvId := diagAWShuffleHomotopy X
  homotopyInvHomId := barDiagShuffleAWHomotopy X

/-- The Alexander–Whitney map `diagAlexanderWhitney X` of a bisimplicial `R`-module induces an
isomorphism in homology in every degree. -/
theorem isIso_homologyMap_barDiagAlexanderWhitney
    (X : SimplicialObject (SimplicialObject (ModuleCat.{u} R))) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (SimplicialObject.diagAlexanderWhitney X) n) := by
  have h : HomologicalComplex.homologyMap (SimplicialObject.diagAlexanderWhitney X) n =
      ((barDiagEilenbergZilberHomotopyEquiv X).toHomologyIso n).hom := rfl
  rw [h]
  infer_instance

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BarEilenbergZilber
