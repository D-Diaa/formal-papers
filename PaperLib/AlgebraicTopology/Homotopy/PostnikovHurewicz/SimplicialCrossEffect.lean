/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerWeightAlgebra
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.Homotopy
import TauCeti.Algebra.Homology.Monoidal.Tensor.Differential
import TauCeti.AlgebraicTopology.SimplicialSet.EilenbergZilber
import TauCeti.CategoryTheory.Monoidal.Preadditive

/-!
# Simplicial Cross-Effect Degree Bounds for Power Maps

Let `S` be a simplicial `ℤ`-module whose simplices in degrees `< m` (`m ≥ 1`) are subsingletons,
and let `ψ_k : S ⟶ S` be multiplication by `k : ℤ`. Using iterated Eilenberg–Zilber chain
homotopy equivalences on Cartesian powers `S^{n+1}`, this module shows that the `(⌊q / m⌋ + 1)`-st
forward difference of `k ↦ (ψ_k)_*` vanishes on `H_q(S, R)` for every commutative ring `R`, and
that `(ψ_0)_* = 0` on `H_q(S, R)` for all `q ≥ 1`.

## Main definitions

* `simplicialPowerMap`: multiplication-by-`k`
  endomorphism on the underlying simplicial set of a simplicial `ℤ`-module `S`.

## Main results

* `finiteDiff_homologyMap_simplicialPowerMap_eq_zero`:
  vanishing of the `(q / m + 1)`-st forward difference of `k ↦ (ψ_k)_*` on `H_q(S, R)`.
* `homologyMap_simplicialPowerMap_zero`:
  vanishing of `(ψ_0)_*` on `H_q(S, R)` for `q ≥ 1`.

## References

* A. Dold and D. Puppe, *Homologie nicht-additiver Funktoren. Anwendungen*, Ann. Inst. Fourier
  **11** (1961), 201–312.
* S. Eilenberg and J. A. Zilber, *On products of complexes*, Amer. J. Math. **75** (1953),
  200–204.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicTopology HomologicalComplex
open scoped Simplicial

universe u

open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PowerWeightAlgebra

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SimplicialCrossEffect

section CrossEffect

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

/-- Multiplication-by-`k` endomorphism on the underlying simplicial set of a simplicial
`ℤ`-module `S`. -/
@[expose]
def simplicialPowerMap (S : SimplicialObject (ModuleCat.{u} ℤ)) (k : ℤ) :
    (S ⋙ forget (ModuleCat.{u} ℤ)) ⟶ (S ⋙ forget (ModuleCat.{u} ℤ)) :=
  Functor.whiskerRight (k • 𝟙 S) (forget (ModuleCat.{u} ℤ))

theorem simplicialPowerMap_app (S : SimplicialObject (ModuleCat.{u} ℤ)) (k : ℤ)
    (n : SimplexCategoryᵒᵖ) (x : S.obj n) :
    (simplicialPowerMap S k).app n x = k • x := rfl

@[simp]
theorem simplicialPowerMap_one (S : SimplicialObject (ModuleCat.{u} ℤ)) :
    simplicialPowerMap S 1 = 𝟙 _ := by
  ext n x
  exact one_smul ℤ x

theorem simplicialPowerMap_mul (S : SimplicialObject (ModuleCat.{u} ℤ)) (k l : ℤ) :
    simplicialPowerMap S (k * l) = simplicialPowerMap S l ≫ simplicialPowerMap S k := by
  ext n x
  exact mul_smul k l x

/-- Pointwise addition on a simplicial `ℤ`-module `S` as a morphism of simplicial sets. -/
private def simplicialAddMap (S : SimplicialObject (ModuleCat.{u} ℤ)) :
    (S ⋙ forget (ModuleCat.{u} ℤ)) ⊗ (S ⋙ forget (ModuleCat.{u} ℤ)) ⟶
      (S ⋙ forget (ModuleCat.{u} ℤ)) where
  app n := TypeCat.ofHom fun p ↦ p.1 + p.2
  naturality n m f := by
    ext ⟨x, y⟩
    exact (map_add (S.map f).hom x y).symm

/-- Iterated Cartesian power `X^{⊗ (n + 1)}` of a simplicial set `X`. -/
private def ssetProdPow (X : SSet.{u}) : ℕ → SSet.{u}
  | 0 => X
  | n + 1 => ssetProdPow X n ⊗ X

/-- Diagonal embedding `X ⟶ X^{⊗ (n + 1)}`. -/
private def ssetDiagPow (X : SSet.{u}) : (n : ℕ) → (X ⟶ ssetProdPow X n)
  | 0 => 𝟙 X
  | n + 1 =>
      { app m := TypeCat.ofHom fun x ↦ ((ssetDiagPow X n).app m x, x)
        naturality m m' f := by
          ext x
          have h := ConcreteCategory.congr_hom ((ssetDiagPow X n).naturality f) x
          exact Prod.ext h rfl }

/-- Iterated addition `X^{⊗ (n + 1)} ⟶ X` on the underlying simplicial set of a simplicial
`ℤ`-module. -/
private def simplicialAddPow (S : SimplicialObject (ModuleCat.{u} ℤ)) :
    (n : ℕ) → (ssetProdPow (S ⋙ forget (ModuleCat.{u} ℤ)) n ⟶ (S ⋙ forget (ModuleCat.{u} ℤ)))
  | 0 => 𝟙 _
  | n + 1 => (simplicialAddPow S n ▷ _) ≫ simplicialAddMap S

/-- Coordinate-wise mask endomorphism on `X^{⊗ (n + 1)}`: applies `ψ_k` on coordinate `0`,
and on coordinate `i + 1` applies `𝟙` if `i ∈ s` and `ψ_0` otherwise. -/
private def simplicialMaskPow (S : SimplicialObject (ModuleCat.{u} ℤ)) (k : ℤ) :
    (n : ℕ) → Finset (Fin n) →
      (ssetProdPow (S ⋙ forget (ModuleCat.{u} ℤ)) n ⟶
        ssetProdPow (S ⋙ forget (ModuleCat.{u} ℤ)) n)
  | 0, _ => simplicialPowerMap S k
  | n + 1, s =>
      simplicialMaskPow S k n (s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn) ⊗ₘ
        (if Fin.last n ∈ s then 𝟙 _ else simplicialPowerMap S 0)

private theorem diag_mask_add_eq (S : SimplicialObject (ModuleCat.{u} ℤ)) (k : ℤ)
    (n : ℕ) (s : Finset (Fin n)) :
    ssetDiagPow (S ⋙ forget (ModuleCat.{u} ℤ)) n ≫ simplicialMaskPow S k n s ≫
        simplicialAddPow S n =
      simplicialPowerMap S (k + (s.card : ℤ)) := by
  induction n with
  | zero =>
    have hs : s = ∅ := Finset.eq_empty_of_isEmpty s
    subst hs
    change 𝟙 _ ≫ simplicialPowerMap S k ≫ 𝟙 _ = simplicialPowerMap S (k + 0)
    simp
  | succ n ih =>
    let s' : Finset (Fin n) := s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
    have hcard : (s.card : ℤ) = (s'.card : ℤ) + if Fin.last n ∈ s then 1 else 0 := by
      have hcard_nat : s.card = s'.card + if Fin.last n ∈ s then 1 else 0 := by
        by_cases h : Fin.last n ∈ s
        · simp only [h, ↓reduceIte]
          have heq : s = insert (Fin.last n) (s'.map Fin.castSuccEmb) := by
            ext i
            simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage,
              Fin.castSuccEmb_apply, s']
            refine i.lastCases (by simp [h]) fun j ↦ by simp [Fin.castSucc_ne_last]
          have hnot : Fin.last n ∉ s'.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
          conv_lhs => rw [heq]
          rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
        · simp only [h, ↓reduceIte, add_zero]
          have heq : s = s'.map Fin.castSuccEmb := by
            ext i
            simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply, s']
            refine i.lastCases (by simp [h, Fin.castSucc_ne_last]) fun j ↦ by simp
          conv_lhs => rw [heq]
          rw [Finset.card_map]
      exact_mod_cast hcard_nat
    ext m x
    have hstep :
        (ssetDiagPow (S ⋙ forget (ModuleCat.{u} ℤ)) (n + 1) ≫
            simplicialMaskPow S k (n + 1) s ≫ simplicialAddPow S (n + 1)).app m x =
          (ssetDiagPow (S ⋙ forget (ModuleCat.{u} ℤ)) n ≫ simplicialMaskPow S k n s' ≫
            simplicialAddPow S n).app m x +
            (if Fin.last n ∈ s then 𝟙 (S ⋙ forget (ModuleCat.{u} ℤ)) else
              simplicialPowerMap S 0).app m x := rfl
    change (ssetDiagPow (S ⋙ forget (ModuleCat.{u} ℤ)) (n + 1) ≫
        simplicialMaskPow S k (n + 1) s ≫ simplicialAddPow S (n + 1)).app m x =
      (simplicialPowerMap S (k + (s.card : ℤ))).app m x
    rw [hstep, ih s']
    change (k + (s'.card : ℤ)) • x + _ = (k + (s.card : ℤ)) • x
    rw [hcard]
    split_ifs with h
    · change (k + (s'.card : ℤ)) • x + x = (k + ((s'.card : ℤ) + 1)) • x
      rw [add_smul, add_smul, add_smul, one_smul, add_assoc]
    · change (k + (s'.card : ℤ)) • x + (0 : ℤ) • x = (k + ((s'.card : ℤ) + 0)) • x
      simp

/-- Iterated tensor power `K^{⊗ (n + 1)}` of a chain complex `K` of `R`-modules. -/
private def chainTensorPow {R : Type u} [CommRing R] (K : ChainComplex (ModuleCat.{u} R) ℕ) :
    ℕ → ChainComplex (ModuleCat.{u} R) ℕ
  | 0 => K
  | n + 1 => chainTensorPow K n ⊗ K

/-- Iterated tensor product of chain maps `f₀ ⊗ₘ g₁ ⊗ₘ … ⊗ₘ g_n`. -/
private def chainTensorPowMask {R : Type u} [CommRing R] {K : ChainComplex (ModuleCat.{u} R) ℕ}
    (f₀ g₁ g₀ : K ⟶ K) : (n : ℕ) → Finset (Fin n) → (chainTensorPow K n ⟶ chainTensorPow K n)
  | 0, _ => f₀
  | n + 1, s =>
      chainTensorPowMask f₀ g₁ g₀ n (s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn) ⊗ₘ
        (if Fin.last n ∈ s then g₁ else g₀)

/-- Iterated tensor product `f₀ ⊗ₘ p^{⊗ n}` of chain maps. -/
private def chainTensorPowConst {R : Type u} [CommRing R] {K : ChainComplex (ModuleCat.{u} R) ℕ}
    (f₀ p : K ⟶ K) : (n : ℕ) → (chainTensorPow K n ⟶ chainTensorPow K n)
  | 0 => f₀
  | n + 1 => chainTensorPowConst f₀ p n ⊗ₘ p

private instance instMonoidalPreadditiveChainComplex {R : Type u} [CommRing R] :
    MonoidalPreadditive (ChainComplex (ModuleCat.{u} R) ℕ) where
  whiskerLeft_zero := by
    intro X Y Z
    ext n : 1
    refine HomologicalComplex.mapBifunctor.hom_ext fun a b hab ↦ ?_
    change ιTensorObj _ _ a b n hab ≫ (HomologicalComplex.tensorHom (𝟙 _) 0).f n =
      ιTensorObj _ _ a b n hab ≫ 0
    rw [HomologicalComplex.ι_tensorHom, HomologicalComplex.zero_f,
      MonoidalPreadditive.tensor_zero, zero_comp, comp_zero]
  zero_whiskerRight := by
    intro X Y Z
    ext n : 1
    refine HomologicalComplex.mapBifunctor.hom_ext fun a b hab ↦ ?_
    change ιTensorObj _ _ a b n hab ≫ (HomologicalComplex.tensorHom 0 (𝟙 _)).f n =
      ιTensorObj _ _ a b n hab ≫ 0
    rw [HomologicalComplex.ι_tensorHom, HomologicalComplex.zero_f,
      MonoidalPreadditive.zero_tensor, zero_comp, comp_zero]
  whiskerLeft_add f g := by
    ext n : 1
    refine HomologicalComplex.mapBifunctor.hom_ext fun a b hab ↦ ?_
    change ιTensorObj _ _ a b n hab ≫ (HomologicalComplex.tensorHom (𝟙 _) (f + g)).f n =
      ιTensorObj _ _ a b n hab ≫
        (HomologicalComplex.tensorHom (𝟙 _) f + HomologicalComplex.tensorHom (𝟙 _) g).f n
    simp only [HomologicalComplex.add_f_apply, Preadditive.comp_add,
      HomologicalComplex.ι_tensorHom, MonoidalPreadditive.tensor_add, Preadditive.add_comp]
  add_whiskerRight f g := by
    ext n : 1
    refine HomologicalComplex.mapBifunctor.hom_ext fun a b hab ↦ ?_
    change ιTensorObj _ _ a b n hab ≫ (HomologicalComplex.tensorHom (f + g) (𝟙 _)).f n =
      ιTensorObj _ _ a b n hab ≫
        (HomologicalComplex.tensorHom f (𝟙 _) + HomologicalComplex.tensorHom g (𝟙 _)).f n
    simp only [HomologicalComplex.add_f_apply, Preadditive.comp_add,
      HomologicalComplex.ι_tensorHom, MonoidalPreadditive.add_tensor, Preadditive.add_comp]

private theorem sum_tensorHom_left {C : Type*} [Category* C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] {ι : Type*} (s : Finset ι) {W X Y Z : C}
    (f : ι → (W ⟶ X)) (g : Y ⟶ Z) :
    (∑ i ∈ s, f i) ⊗ₘ g = ∑ i ∈ s, (f i ⊗ₘ g) := by
  classical
  induction s using Finset.induction with
  | empty => simp [MonoidalPreadditive.zero_tensor]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidalPreadditive.add_tensor, ih]

private theorem sum_chainTensorPowMask_eq {R : Type u} [CommRing R]
    {K : ChainComplex (ModuleCat.{u} R) ℕ} (f₀ g₁ g₀ : K ⟶ K) (n : ℕ) :
    ∑ s : Finset (Fin n), (-1 : ℤ) ^ (n - s.card) • chainTensorPowMask f₀ g₁ g₀ n s =
      chainTensorPowConst f₀ (g₁ - g₀) n := by
  induction n with
  | zero =>
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext s
      rw [Finset.mem_singleton]
      exact ⟨fun _ ↦ Finset.eq_empty_of_isEmpty s, fun _ ↦ Finset.mem_univ s⟩
    rw [huniv, Finset.sum_singleton]
    simp only [Finset.card_empty, tsub_zero, pow_zero, one_zsmul]
    rfl
  | succ n ih =>
    let e := finsetSuccSplit n
    have hsum :
        (∑ s : Finset (Fin (n + 1)),
            (-1 : ℤ) ^ (n + 1 - s.card) • chainTensorPowMask f₀ g₁ g₀ (n + 1) s) =
          ∑ x : Finset (Fin n) ⊕ Finset (Fin n),
            (-1 : ℤ) ^ (n + 1 - (e.symm x).card) •
              chainTensorPowMask f₀ g₁ g₀ (n + 1) (e.symm x) :=
      (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
    rw [hsum, Fintype.sum_sum_type]
    have hL :
        (∑ s : Finset (Fin n),
            (-1 : ℤ) ^ (n + 1 - (e.symm (Sum.inl s)).card) •
              chainTensorPowMask f₀ g₁ g₀ (n + 1) (e.symm (Sum.inl s))) =
          chainTensorPowConst f₀ (g₁ - g₀) n ⊗ₘ g₁ := by
      rw [← ih, sum_tensorHom_left]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hnot : Fin.last n ∉ s.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
      have hcard : (e.symm (Sum.inl s)).card = s.card + 1 := by
        simp [e, Finset.card_insert_of_notMem hnot]
      have hpre : (e.symm (Sum.inl s)).preimage Fin.castSucc (Fin.castSucc_injective n).injOn = s :=
        by
          ext j
          simp [e, Fin.castSucc_ne_last]
      have hlast : Fin.last n ∈ e.symm (Sum.inl s) := by simp [e]
      dsimp only [chainTensorPow]
      simp only [hcard, Nat.add_sub_add_right, chainTensorPowMask, hpre, hlast, ↓reduceIte]
      exact (zsmul_tensorHom _ _ _).symm
    have hR :
        (∑ s : Finset (Fin n),
            (-1 : ℤ) ^ (n + 1 - (e.symm (Sum.inr s)).card) •
              chainTensorPowMask f₀ g₁ g₀ (n + 1) (e.symm (Sum.inr s))) =
          -(chainTensorPowConst f₀ (g₁ - g₀) n ⊗ₘ g₀) := by
      rw [← ih, sum_tensorHom_left, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hcard : (e.symm (Sum.inr s)).card = s.card := by simp [e]
      have hle : s.card ≤ n := by simpa using s.card_le_univ
      have hpre : (e.symm (Sum.inr s)).preimage Fin.castSucc (Fin.castSucc_injective n).injOn = s :=
        by
          ext j
          simp [e]
      have hlast : Fin.last n ∉ e.symm (Sum.inr s) := by simp [e, Fin.castSucc_ne_last]
      simp only [hcard, Nat.sub_add_comm hle, pow_succ, mul_neg_one,
        chainTensorPowMask, hpre, hlast, ↓reduceIte]
      change (-((-1 : ℤ) ^ (n - s.card))) • (chainTensorPowMask f₀ g₁ g₀ n s ⊗ₘ g₀) =
        -(((-1 : ℤ) ^ (n - s.card)) • chainTensorPowMask f₀ g₁ g₀ n s ⊗ₘ g₀)
      rw [neg_smul, ← zsmul_tensorHom]
    rw [hL, hR]
    change (chainTensorPowConst f₀ (g₁ - g₀) n ⊗ₘ g₁) +
        -(chainTensorPowConst f₀ (g₁ - g₀) n ⊗ₘ g₀) =
      chainTensorPowConst f₀ (g₁ - g₀) n ⊗ₘ (g₁ - g₀)
    rw [← sub_eq_add_neg, tensorHom_def', tensorHom_def', tensorHom_def', ← Preadditive.sub_comp,
      ← whiskerLeft_sub]

private theorem chainTensorPowConst_f_eq_zero {R : Type u} [CommRing R]
    {K : ChainComplex (ModuleCat.{u} R) ℕ} (f₀ p : K ⟶ K) {m : ℕ}
    (hp : ∀ j < m, p.f j = 0) :
    ∀ (n q : ℕ), q < n * m → (chainTensorPowConst f₀ p n).f q = 0 := by
  intro n
  induction n with
  | zero =>
    intro q hq
    omega
  | succ n ih =>
    intro q hq
    change (chainTensorPowConst f₀ p n ⊗ₘ p).f q = 0
    refine HomologicalComplex.mapBifunctor.hom_ext fun a b hab ↦ ?_
    have hab' : a + b = q := by simpa using hab
    rw [HomologicalComplex.tensorHom_eq_mapBifunctorMap, HomologicalComplex.ι_tensorHom,
      comp_zero]
    by_cases ha : a < n * m
    · rw [ih a ha, MonoidalPreadditive.zero_tensor, zero_comp]
    · have hb : b < m := by
        rw [Nat.succ_mul] at hq
        omega
      rw [hp b hb, MonoidalPreadditive.tensor_zero, zero_comp]

private def whiskerRightHomotopy {R : Type u} [CommRing R]
    {K L M : ChainComplex (ModuleCat.{u} R) ℕ} {f g : K ⟶ L} (H : Homotopy f g) :
    Homotopy (f ▷ M) (g ▷ M) where
  hom i j :=
    if h : i + 1 = j then
      HomologicalComplex.mapBifunctorDesc fun a b hab ↦
        (H.hom a (a + 1) ▷ M.X b) ≫
          ιTensorObj L M (a + 1) b j (by
            simp at hab
            omega)
    else 0
  zero _ _ h := dite_eq_right_iff.2 fun h' ↦ absurd h' h
  comm i := by
    refine HomologicalComplex.mapBifunctor.hom_ext fun a b hab ↦ ?_
    have hab' : a + b = i := by simpa using hab
    have hH := H.comm a
    have hD₁ : ∀ n, (K ⊗ M).d (n + 1) n =
        HomologicalComplex.mapBifunctor.D₁ K M (curriedTensor (ModuleCat.{u} R))
            (ComplexShape.down ℕ) (n + 1) n +
          HomologicalComplex.mapBifunctor.D₂ K M (curriedTensor (ModuleCat.{u} R))
            (ComplexShape.down ℕ) (n + 1) n :=
      fun n ↦ HomologicalComplex.mapBifunctor.d_eq _ _ _ _ (n + 1) n
    have hD₂ : ∀ n, (L ⊗ M).d (n + 1) n =
        HomologicalComplex.mapBifunctor.D₁ L M (curriedTensor (ModuleCat.{u} R))
            (ComplexShape.down ℕ) (n + 1) n +
          HomologicalComplex.mapBifunctor.D₂ L M (curriedTensor (ModuleCat.{u} R))
            (ComplexShape.down ℕ) (n + 1) n :=
      fun n ↦ HomologicalComplex.mapBifunctor.d_eq _ _ _ _ (n + 1) n
    have hwr : ∀ (h : K ⟶ L) (p q m : ℕ) (hpq : p + q = m),
        ιTensorObj K M p q m hpq ≫ (h ▷ M).f m = (h.f p ▷ M.X q) ≫ ιTensorObj L M p q m hpq := by
      intro h p q m hpq
      change ιTensorObj K M p q m hpq ≫ (HomologicalComplex.tensorHom h (𝟙 M)).f m = _
      rw [HomologicalComplex.ι_tensorHom, HomologicalComplex.id_f, tensorHom_id]
    cases i with
    | zero =>
      obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      simp only [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, ↓reduceDIte,
        Preadditive.comp_add] at hH ⊢
      rw [zero_add] at hH
      rw [comp_zero, zero_add, HomologicalComplex.ι_mapBifunctorDesc_assoc, hD₂ 0,
        Preadditive.comp_add, Category.assoc, Category.assoc, ChainComplex.ιTensorObj_D₁_succ,
        ChainComplex.ιTensorObj_D₂_zero, comp_zero, add_zero, ← comp_whiskerRight_assoc,
        hwr f 0 0 0 rfl, hwr g 0 0 0 rfl, ← Preadditive.add_comp,
        ← MonoidalPreadditive.add_whiskerRight, ← hH]
    | succ n =>
      simp only [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, ↓reduceDIte,
        Preadditive.comp_add]
      rw [HomologicalComplex.ι_mapBifunctorDesc_assoc, hD₁ n, hD₂ (n + 1),
        Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_add,
        Category.assoc, Category.assoc,
        ChainComplex.ιTensorObj_D₁_succ _ _ a b (n + 1) (by omega),
        ← comp_whiskerRight_assoc]
      have hterm2 :
          ιTensorObj K M a b (n + 1) hab' ≫
              HomologicalComplex.mapBifunctor.D₂ K M (curriedTensor (ModuleCat.{u} R))
                (ComplexShape.down ℕ) (n + 1) n ≫
              HomologicalComplex.mapBifunctorDesc (fun p q hpq ↦
                (H.hom p (p + 1) ▷ M.X q) ≫
                  ιTensorObj L M (p + 1) q (n + 1) (by
                    simp at hpq
                    omega)) +
          (H.hom a (a + 1) ▷ M.X b) ≫
              ιTensorObj L M (a + 1) b (n + 1 + 1) (by omega) ≫
              HomologicalComplex.mapBifunctor.D₂ L M (curriedTensor (ModuleCat.{u} R))
                (ComplexShape.down ℕ) (n + 1 + 1) (n + 1) = 0 := by
        rcases b with _ | b
        · obtain rfl : a = n + 1 := by omega
          rw [ChainComplex.ιTensorObj_D₂_zero_assoc, zero_comp, ChainComplex.ιTensorObj_D₂_zero,
            comp_zero, add_zero]
        · rw [ChainComplex.ιTensorObj_D₂_succ_assoc _ _ a b n hab',
            Preadditive.zsmul_comp, Category.assoc,
            HomologicalComplex.ι_mapBifunctorDesc,
            ChainComplex.ιTensorObj_D₂_succ _ _ (a + 1) b (n + 1) (by omega),
            Preadditive.comp_zsmul, whisker_exchange_assoc, pow_succ, mul_neg_one, neg_smul,
            add_neg_cancel]
      have hterm1 :
          ιTensorObj K M a b (n + 1) hab' ≫
              HomologicalComplex.mapBifunctor.D₁ K M (curriedTensor (ModuleCat.{u} R))
                (ComplexShape.down ℕ) (n + 1) n ≫
              HomologicalComplex.mapBifunctorDesc (fun p q hpq ↦
                (H.hom p (p + 1) ▷ M.X q) ≫
                  ιTensorObj L M (p + 1) q (n + 1) (by
                    simp at hpq
                    omega)) +
          ((H.hom a (a + 1) ≫ L.d (a + 1) a) ▷ M.X b) ≫ ιTensorObj L M a b (n + 1) hab' +
            ιTensorObj K M a b (n + 1) hab' ≫ (g ▷ M).f (n + 1) =
          ιTensorObj K M a b (n + 1) hab' ≫ (f ▷ M).f (n + 1) := by
        rcases a with _ | a
        · obtain rfl : b = n + 1 := by omega
          rw [ChainComplex.ιTensorObj_D₁_zero_assoc, zero_comp, zero_add]
          simp only [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add] at hH
          rw [hwr g 0 (n + 1) (n + 1) hab', hwr f 0 (n + 1) (n + 1) hab',
            ← Preadditive.add_comp, ← MonoidalPreadditive.add_whiskerRight, ← hH]
        · rw [ChainComplex.ιTensorObj_D₁_succ_assoc _ _ a b n hab',
            HomologicalComplex.ι_mapBifunctorDesc, ← comp_whiskerRight_assoc]
          simp only [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at hH
          rw [hwr g (a + 1) b (n + 1) hab', hwr f (a + 1) b (n + 1) hab',
            ← Preadditive.add_comp, ← Preadditive.add_comp,
            ← MonoidalPreadditive.add_whiskerRight, ← MonoidalPreadditive.add_whiskerRight, ← hH]
      have hgoal :
          ιTensorObj K M a b (n + 1) hab' ≫ (f ▷ M).f (n + 1) =
            (ιTensorObj K M a b (n + 1) hab' ≫
                HomologicalComplex.mapBifunctor.D₁ K M (curriedTensor (ModuleCat.{u} R))
                  (ComplexShape.down ℕ) (n + 1) n ≫
                HomologicalComplex.mapBifunctorDesc (fun p q hpq ↦
                  (H.hom p (p + 1) ▷ M.X q) ≫
                    ιTensorObj L M (p + 1) q (n + 1) (by
                    simp at hpq
                    omega)) +
              ((H.hom a (a + 1) ≫ L.d (a + 1) a) ▷ M.X b) ≫ ιTensorObj L M a b (n + 1) hab' +
              ιTensorObj K M a b (n + 1) hab' ≫ (g ▷ M).f (n + 1)) +
            (ιTensorObj K M a b (n + 1) hab' ≫
                HomologicalComplex.mapBifunctor.D₂ K M (curriedTensor (ModuleCat.{u} R))
                  (ComplexShape.down ℕ) (n + 1) n ≫
                HomologicalComplex.mapBifunctorDesc (fun p q hpq ↦
                  (H.hom p (p + 1) ▷ M.X q) ≫
                    ιTensorObj L M (p + 1) q (n + 1) (by
                    simp at hpq
                    omega)) +
              (H.hom a (a + 1) ▷ M.X b) ≫
                ιTensorObj L M (a + 1) b (n + 1 + 1) (by omega) ≫
                HomologicalComplex.mapBifunctor.D₂ L M (curriedTensor (ModuleCat.{u} R))
                  (ComplexShape.down ℕ) (n + 1 + 1) (n + 1)) := by
        rw [hterm1, hterm2, add_zero]
      rw [hgoal]
      abel

/-- Iterated Eilenberg–Zilber chain homotopy equivalence
`C(X^{⊗ (n + 1)}, R) ≃ C(X, R)^{⊗ (n + 1)}`. -/
private def iterEilenbergZilberHomotopyEquiv {R : Type u} [CommRing R] (X : SSet.{u}) :
    (n : ℕ) →
      HomotopyEquiv ((ssetProdPow X n).chainComplex (𝟙_ (ModuleCat.{u} R)))
        (chainTensorPow (X.chainComplex (𝟙_ (ModuleCat.{u} R))) n)
  | 0 => HomotopyEquiv.refl _
  | n + 1 =>
      let eUnit : (ssetProdPow X (n + 1)).chainComplex (𝟙_ (ModuleCat.{u} R)) ≅
          (ssetProdPow X (n + 1)).chainComplex (𝟙_ (ModuleCat.{u} R) ⊗ 𝟙_ (ModuleCat.{u} R)) :=
        ((SSet.chainComplexFunctor (ModuleCat.{u} R)).mapIso (λ_ (𝟙_ (ModuleCat.{u} R))).symm).app
          (ssetProdPow X (n + 1))
      (HomotopyEquiv.ofIso eUnit).trans <|
        (SSet.eilenbergZilberHomotopyEquiv (ssetProdPow X n) X (𝟙_ (ModuleCat.{u} R))
          (𝟙_ (ModuleCat.{u} R))).trans <|
          { hom := (iterEilenbergZilberHomotopyEquiv X n).hom ▷ _
            inv := (iterEilenbergZilberHomotopyEquiv X n).inv ▷ _
            homotopyHomInvId :=
              (Homotopy.ofEq (MonoidalCategory.comp_whiskerRight _ _ _).symm).trans <|
                (whiskerRightHomotopy (iterEilenbergZilberHomotopyEquiv X n).homotopyHomInvId).trans
                (Homotopy.ofEq (MonoidalCategory.id_whiskerRight _ _))
            homotopyInvHomId :=
              (Homotopy.ofEq (MonoidalCategory.comp_whiskerRight _ _ _).symm).trans <|
                (whiskerRightHomotopy (iterEilenbergZilberHomotopyEquiv X n).homotopyInvHomId).trans
                (Homotopy.ofEq (MonoidalCategory.id_whiskerRight _ _)) }

private theorem iterEilenbergZilber_hom_naturality {R : Type u} [CommRing R]
    (S : SimplicialObject (ModuleCat.{u} ℤ)) (k : ℤ) (n : ℕ) (s : Finset (Fin n)) :
    SSet.chainComplexMap (simplicialMaskPow S k n s) (𝟙_ (ModuleCat.{u} R)) ≫
        (iterEilenbergZilberHomotopyEquiv (R := R) (S ⋙ forget (ModuleCat.{u} ℤ)) n).hom =
      (iterEilenbergZilberHomotopyEquiv (R := R) (S ⋙ forget (ModuleCat.{u} ℤ)) n).hom ≫
        chainTensorPowMask
          (SSet.chainComplexMap (simplicialPowerMap S k) (𝟙_ (ModuleCat.{u} R)))
          (𝟙 _)
          (SSet.chainComplexMap (simplicialPowerMap S 0) (𝟙_ (ModuleCat.{u} R))) n s := by
  induction n with
  | zero =>
    change SSet.chainComplexMap (simplicialPowerMap S k) (𝟙_ (ModuleCat.{u} R)) ≫ 𝟙 _ =
      𝟙 _ ≫ SSet.chainComplexMap (simplicialPowerMap S k) (𝟙_ (ModuleCat.{u} R))
    rw [Category.comp_id, Category.id_comp]
  | succ n ih =>
    let X : SSet.{u} := S ⋙ forget (ModuleCat.{u} ℤ)
    let fL := simplicialMaskPow S k n (s.preimage Fin.castSucc (Fin.castSucc_injective n).injOn)
    let fR := if Fin.last n ∈ s then 𝟙 X else simplicialPowerMap S 0
    have hR : SSet.chainComplexMap fR (𝟙_ (ModuleCat.{u} R)) =
        if Fin.last n ∈ s then 𝟙 (X.chainComplex (𝟙_ (ModuleCat.{u} R)))
        else SSet.chainComplexMap (simplicialPowerMap S 0) (𝟙_ (ModuleCat.{u} R)) := by
      dsimp only [fR]
      split_ifs with h
      · exact ((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (𝟙_ (ModuleCat.{u} R))).map_id X
      · rfl
    have hnat1 :
        SSet.chainComplexMap (fL ⊗ₘ fR) (𝟙_ (ModuleCat.{u} R)) ≫
          ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map
            (λ_ (𝟙_ (ModuleCat.{u} R))).inv).app (ssetProdPow X n ⊗ X) =
        ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map
          (λ_ (𝟙_ (ModuleCat.{u} R))).inv).app (ssetProdPow X n ⊗ X) ≫
          SSet.chainComplexMap (fL ⊗ₘ fR) (𝟙_ (ModuleCat.{u} R) ⊗ 𝟙_ (ModuleCat.{u} R)) :=
      ((SSet.chainComplexFunctor (ModuleCat.{u} R)).map
        (λ_ (𝟙_ (ModuleCat.{u} R))).inv).naturality (fL ⊗ₘ fR)
    dsimp only [ssetProdPow, chainTensorPow, simplicialMaskPow, iterEilenbergZilberHomotopyEquiv,
      chainTensorPowMask, HomotopyEquiv.trans, HomotopyEquiv.ofIso]
    rw [SSet.eilenbergZilberHomotopyEquiv_hom]
    simp only [Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom]
    rw [← Category.assoc, hnat1, Category.assoc, SSet.alexanderWhitney_naturality_assoc,
      Category.assoc, Category.assoc]
    congr 2
    rw [tensorHom_comp_whiskerRight, ih, ← hR, whiskerRight_comp_tensorHom]

private theorem homologyMap_eq_zero_of_f_eq_zero {R : Type u} [CommRing R]
    {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L) (q : ℕ) (hf : f.f q = 0) :
    HomologicalComplex.homologyMap f q = 0 := by
  apply (cancel_epi (K.homologyπ q)).1
  rw [HomologicalComplex.homologyπ_naturality, comp_zero]
  have hc : HomologicalComplex.cyclesMap f q = 0 := by
    apply (cancel_mono (L.iCycles q)).1
    rw [HomologicalComplex.cyclesMap_i, hf, comp_zero, zero_comp]
  rw [hc, zero_comp]

/-- **Simplicial cross-effect degree bound**: for any simplicial `ℤ`-module `S` whose simplices in
degrees `< m` (`m ≥ 1`) are subsingletons, the `(q / m + 1)`-st forward difference of
`k ↦ (ψ_k)_*` vanishes on `H_q(S, R)` for every commutative ring `R`. -/
theorem finiteDiff_homologyMap_simplicialPowerMap_eq_zero {R : Type u} [CommRing R]
    (S : SimplicialObject (ModuleCat.{u} ℤ)) {m : ℕ} (hm : 1 ≤ m)
    (hS : ∀ j < m, Subsingleton (S _⦋j⦌)) (q : ℕ) (k : ℤ) :
    finiteDiff (q / m + 1)
      (fun a : ℤ ↦
        (HomologicalComplex.homologyMap
          (SSet.chainComplexMap (simplicialPowerMap S a) (ModuleCat.of R R)) q).hom) k = 0 := by
  let X : SSet.{u} := S ⋙ forget (ModuleCat.{u} ℤ)
  let K := X.chainComplex (𝟙_ (ModuleCat.{u} R))
  let n : ℕ := q / m + 1
  have hm0 : 0 < m := by omega
  have hqn : q < n * m := by simpa [n, mul_comm] using Nat.lt_mul_div_succ q hm0
  let e := iterEilenbergZilberHomotopyEquiv (R := R) X n
  have hp : ∀ j < m,
      (𝟙 K - SSet.chainComplexMap (simplicialPowerMap S 0) (𝟙_ (ModuleCat.{u} R))).f j = 0 := by
    intro j hj
    have : Subsingleton (X _⦋j⦌) := hS j hj
    rw [HomologicalComplex.sub_f_apply, sub_eq_zero]
    have h0 : (SSet.chainComplexMap (simplicialPowerMap S 0) (𝟙_ (ModuleCat.{u} R))).f j =
        𝟙 (K.X j) := by
      refine SSet.chainComplex_hom_ext fun x ↦ ?_
      rw [SSet.ι_chainComplexMap_f, Category.comp_id]
      exact congrArg X.ιChainComplex (Subsingleton.elim _ _)
    rw [HomologicalComplex.id_f, h0]
  have hzero_f :
      (chainTensorPowConst
        (SSet.chainComplexMap (simplicialPowerMap S k) (𝟙_ (ModuleCat.{u} R)))
        (𝟙 K - SSet.chainComplexMap (simplicialPowerMap S 0) (𝟙_ (ModuleCat.{u} R))) n).f q = 0 :=
    chainTensorPowConst_f_eq_zero _ _ hp n q hqn
  have hzero_hom :
      HomologicalComplex.homologyMap
        (chainTensorPowConst
          (SSet.chainComplexMap (simplicialPowerMap S k) (𝟙_ (ModuleCat.{u} R)))
          (𝟙 K - SSet.chainComplexMap (simplicialPowerMap S 0) (𝟙_ (ModuleCat.{u} R))) n) q = 0 :=
    homologyMap_eq_zero_of_f_eq_zero _ q hzero_f
  have hchain :
      (∑ s : Finset (Fin n),
          (-1 : ℤ) ^ (n - s.card) •
            SSet.chainComplexMap (simplicialMaskPow S k n s) (𝟙_ (ModuleCat.{u} R))) ≫ e.hom =
        e.hom ≫ chainTensorPowConst
          (SSet.chainComplexMap (simplicialPowerMap S k) (𝟙_ (ModuleCat.{u} R)))
          (𝟙 K - SSet.chainComplexMap (simplicialPowerMap S 0) (𝟙_ (ModuleCat.{u} R))) n := by
    rw [Preadditive.sum_comp, ← sum_chainTensorPowMask_eq, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, iterEilenbergZilber_hom_naturality]
  have hH_mask :
      HomologicalComplex.homologyMap
        (∑ s : Finset (Fin n),
          (-1 : ℤ) ^ (n - s.card) •
            SSet.chainComplexMap (simplicialMaskPow S k n s) (𝟙_ (ModuleCat.{u} R))) q = 0 := by
    have hcomp := congrArg (fun f ↦ HomologicalComplex.homologyMap f q) hchain
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
      hzero_hom, comp_zero] at hcomp
    have _ : IsIso (HomologicalComplex.homologyMap e.hom q) := (e.toHomologyIso q).isIso_hom
    exact (cancel_mono (HomologicalComplex.homologyMap e.hom q)).1 (by simpa using hcomp)
  rw [finiteDiff_eq_sum_finset]
  have hdiag :
      (∑ s : Finset (Fin n),
        (-1 : ℤ) ^ (n - s.card) •
          SSet.chainComplexMap (simplicialPowerMap S (k + (s.card : ℤ)))
            (𝟙_ (ModuleCat.{u} R))) =
      SSet.chainComplexMap (ssetDiagPow X n) (𝟙_ (ModuleCat.{u} R)) ≫
        (∑ s : Finset (Fin n),
          (-1 : ℤ) ^ (n - s.card) •
            SSet.chainComplexMap (simplicialMaskPow S k n s) (𝟙_ (ModuleCat.{u} R))) ≫
        SSet.chainComplexMap (simplicialAddPow S n) (𝟙_ (ModuleCat.{u} R)) := by
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
    congr 1
    change ((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (𝟙_ (ModuleCat.{u} R))).map _ =
      ((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (𝟙_ (ModuleCat.{u} R))).map _ ≫
      ((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (𝟙_ (ModuleCat.{u} R))).map _ ≫
      ((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (𝟙_ (ModuleCat.{u} R))).map _
    rw [← Functor.map_comp, ← Functor.map_comp, diag_mask_add_eq]
  have hH_sum :
      HomologicalComplex.homologyMap
        (∑ s : Finset (Fin n),
          (-1 : ℤ) ^ (n - s.card) •
            SSet.chainComplexMap (simplicialPowerMap S (k + (s.card : ℤ)))
              (𝟙_ (ModuleCat.{u} R))) q = 0 := by
    rw [hdiag, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
      hH_mask, zero_comp, comp_zero]
  have hadd :
      (HomologicalComplex.homologyMap
        (∑ s : Finset (Fin n),
          (-1 : ℤ) ^ (n - s.card) •
            SSet.chainComplexMap (simplicialPowerMap S (k + (s.card : ℤ)))
              (𝟙_ (ModuleCat.{u} R))) q).hom =
      ∑ s : Finset (Fin n),
        (-1 : ℤ) ^ (n - s.card) •
          (HomologicalComplex.homologyMap
            (SSet.chainComplexMap (simplicialPowerMap S (k + (s.card : ℤ)))
              (𝟙_ (ModuleCat.{u} R))) q).hom := by
    change ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) q).map
      (∑ s : Finset (Fin n),
        (-1 : ℤ) ^ (n - s.card) •
          SSet.chainComplexMap (simplicialPowerMap S (k + (s.card : ℤ)))
            (𝟙_ (ModuleCat.{u} R)))).hom = _
    rw [Functor.map_sum]
    simp only [ModuleCat.hom_sum, Functor.map_zsmul, ModuleCat.hom_zsmul]
    rfl
  change ∑ s : Finset (Fin n),
      (-1 : ℤ) ^ (n - s.card) •
        (HomologicalComplex.homologyMap
          (SSet.chainComplexMap (simplicialPowerMap S (k + (s.card : ℤ)))
            (𝟙_ (ModuleCat.{u} R))) q).hom = 0
  rw [← hadd, hH_sum]
  rfl

end CrossEffect

/-- Degree-zero projection chain map on `C_•(Δ[0], R)` collapsing to degree `0`. -/
private def stdSimplexZeroProj {R : Type u} [CommRing R] :
    (Δ[0] : SSet.{u}).chainComplex (ModuleCat.of R R) ⟶
      (Δ[0] : SSet.{u}).chainComplex (ModuleCat.of R R) where
  f
    | 0 => SSet.stdSimplex.constZeroChain 0 (ModuleCat.of R R)
    | _ + 1 => 0
  comm' i j hij := by
    have hji : j + 1 = i := by simpa using hij
    subst hji
    rcases j with _ | j
    · simp [SSet.stdSimplex.d_constZeroChain]
    · simp

/-- The identity on `C_•(Δ[0], R)` is chain homotopic to `stdSimplexZeroProj`, which vanishes in
all positive degrees. -/
private def stdSimplexZeroHomotopy {R : Type u} [CommRing R] :
    Homotopy (𝟙 ((Δ[0] : SSet.{u}).chainComplex (ModuleCat.of R R))) (stdSimplexZeroProj (R := R))
    where
  hom i j :=
    if h : i + 1 = j then
      SSet.stdSimplex.coneChain 0 (ModuleCat.of R R) i ≫ eqToHom (congrArg _ h)
    else 0
  zero _ _ h := dite_eq_right_iff.2 fun h' ↦ absurd h' h
  comm i := by
    cases i with
    | zero =>
      simp only [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, ↓reduceDIte,
        eqToHom_refl, Category.comp_id, HomologicalComplex.id_f, stdSimplexZeroProj]
      rw [SSet.stdSimplex.coneChain_zero_d]
      abel
    | succ n =>
      simp only [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, ↓reduceDIte,
        eqToHom_refl, Category.comp_id, HomologicalComplex.id_f, stdSimplexZeroProj,
        SSet.stdSimplex.coneChain_d]
      abel

/-- On any simplicial `ℤ`-module `S`, the zero power map `simplicialPowerMap S 0` induces `0` on
`H_q(S, R)` for every `q ≥ 1`. -/
theorem homologyMap_simplicialPowerMap_zero {R : Type u} [CommRing R]
    (S : SimplicialObject (ModuleCat.{u} ℤ)) {q : ℕ} (hq : 1 ≤ q) :
    HomologicalComplex.homologyMap
      (SSet.chainComplexMap (simplicialPowerMap S 0) (ModuleCat.of R R)) q = 0 := by
  let X : SSet.{u} := S ⋙ forget (ModuleCat.{u} ℤ)
  let x₀ : X _⦋0⦌ := (0 : S _⦋0⦌)
  let p : X ⟶ (Δ[0] : SSet.{u}) := SSet.stdSimplex.isTerminalObj₀.from X
  let c : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x₀
  have hfac : simplicialPowerMap S 0 = p ≫ c := by
    ext n x
    change (0 : ℤ) • x = (S.map (n.unop.const ⦋0⦌ 0).op) (0 : S _⦋0⦌)
    rw [zero_smul]
    exact (map_zero (S.map _).hom).symm
  have hcomp : SSet.chainComplexMap (simplicialPowerMap S 0) (ModuleCat.of R R) =
      SSet.chainComplexMap p (ModuleCat.of R R) ≫ SSet.chainComplexMap c (ModuleCat.of R R) := by
    rw [hfac]
    exact ((SSet.chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)).map_comp p c
  rw [hcomp, HomologicalComplex.homologyMap_comp]
  rcases q with _ | q
  · omega
  · have hid : 𝟙 (((Δ[0] : SSet.{u}).chainComplex (ModuleCat.of R R)).homology (q + 1)) = 0 := by
      have h1 := (stdSimplexZeroHomotopy (R := R)).homologyMap_eq (q + 1)
      have h2 : HomologicalComplex.homologyMap (stdSimplexZeroProj (R := R)) (q + 1) = 0 :=
        homologyMap_eq_zero_of_f_eq_zero _ (q + 1) rfl
      simpa [h2] using h1
    have hzero : IsZero (((Δ[0] : SSet.{u}).chainComplex (ModuleCat.of R R)).homology (q + 1)) :=
      Limits.IsZero.iff_id_eq_zero _ |>.2 hid
    rw [hzero.eq_of_src
      (HomologicalComplex.homologyMap (SSet.chainComplexMap c (ModuleCat.of R R)) (q + 1)) 0,
      comp_zero]

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.SimplicialCrossEffect
