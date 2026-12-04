/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.SimplexCategory.Subinterval
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Cochain Prism Operator, Exact Product Prism–Cup Identity, and Path-Space Laws

Establishes the integral singular cochain prism calculus needed for canonical Adams–Chern
transgression classes:

1. **Cochain Prism Operator `prismCochain`**:
   evaluates `P_H(φ)` explicitly on singular simplices via
   `SSet.Homotopy.toSimplicialObjectHomotopy`, proves the fundamental cochain homotopy identity
   `d (P_H φ) + P_H (d φ) = f^* φ - g^* φ`, and proves strict left/right whiskering naturality
   and cast invariance.
2. **Exact One-Step Product Prism–Cup Identity**:
   for `H_Y : f₀ ≃ f₁`, `H_Z : g₀ ≃ g₁`, and integral cochains `u` on `Y`, `v` on `Z`, proves
   on the nose (with zero error terms and zero concatenation steps)
   `P_{H_Y × H_Z}(pr₁^* u ⌣ pr₂^* v) = P_{H_Y}(u) ⌣ g₁^* v + (-1)^p f₀^* u ⌣ P_{H_Z}(v)`
   in all positive degrees (`p ≥ 1, q ≥ 1`) as well as the `p = 0` and `q = 0` boundary cases.
3. **Universal Path-Space Concatenation and Symmetry Coboundary Laws**:
   for ANY target space `Y` with `IsZero (H^{n+1}(Y; ℤ))` (in particular `Y = complexBU` or
   `buStage d₁ × buStage d₂` in odd degrees), pulls back from the contractible-fiber path spaces
   `P₂(Y) ≃ Y` and `C(I, Y) ≃ Y` to show that `P_{H₁.trans H₂}(ζ) - P_{H₁}(ζ) - P_{H₂}(ζ)` and
   `P_{H.symm}(ζ) + P_H(ζ)` are exact coboundaries for every `(n + 2)`-cocycle `ζ` on `Y`.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Limits Module MonoidalCategory CartesianMonoidalCategory
open Opposite Set Topology TauCeti
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBottSpace
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.ComplexBuCohom
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.GrassmannLineChern
open scoped BigOperators Simplicial Topology Topology.Homotopy

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.PrismCupHomotopy

local notation "mZ" => intUnitMod

attribute [local instance high] ModuleCat.instLinear

/-! ### 1. Cochain Prism Operator `prismCochain` and Simplicial Evaluation -/

section PrismOperator

/-- Integral cochain prism operator `P_H : C^{n+1}(Y; ℤ) →ₗ[ℤ] C^n(X; ℤ)` induced by a homotopy
`H : TopCat.Homotopy f g` (`\label{def:sct-pch-prism}`). -/
def prismCochain {X Y : TopCat.{0}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g) (n : ℕ) :
    (Y.singularCochainComplex mZ ℤ mZ).X (n + 1) →ₗ[ℤ]
      (X.singularCochainComplex mZ ℤ mZ).X n :=
  ((H.singularCochainComplexMap mZ ℤ mZ).hom (n + 1) n).hom

/-- Fundamental cochain homotopy identity:
`d (P_H φ) + P_H (d φ) = f^* φ - g^* φ` (`\label{lem:sct-pch-prism-comm}`). -/
theorem d_prismCochain_add_prismCochain_d {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (n : ℕ) (φ : (Y.singularCochainComplex mZ ℤ mZ).X (n + 1)) :
    (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) (prismCochain H n φ) +
        prismCochain H (n + 1) ((Y.singularCochainComplex mZ ℤ mZ).d (n + 1) (n + 2) φ) =
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f (n + 1) φ -
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) g).f (n + 1) φ := by
  have hcomm := congrArg (fun k ↦ k φ) ((H.singularCochainComplexMap mZ ℤ mZ).comm (n + 1))
  rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel (n + 1) (n + 2) from rfl),
    prevD_eq _ (show (ComplexShape.up ℕ).Rel n (n + 1) from rfl)] at hcomm
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp,
    LinearMap.comp_apply] at hcomm
  change (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) (prismCochain H n φ) +
      prismCochain H (n + 1) ((Y.singularCochainComplex mZ ℤ mZ).d (n + 1) (n + 2) φ) = _
  have hcomm' :
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f (n + 1) φ =
      prismCochain H (n + 1) ((Y.singularCochainComplex mZ ℤ mZ).d (n + 1) (n + 2) φ) +
      (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) (prismCochain H n φ) +
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) g).f (n + 1) φ := hcomm
  rw [hcomm']
  abel

/-- On a cocycle `ζ` (`d ζ = 0`), `d (P_H ζ) = f^* ζ - g^* ζ`
(`\label{lem:sct-pch-prism-cocycle}`). -/
theorem d_prismCochain_of_cocycle {X Y : TopCat.{0}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g)
    (n : ℕ) (ζ : (Y.singularCochainComplex mZ ℤ mZ).X (n + 1))
    (hζ : (Y.singularCochainComplex mZ ℤ mZ).d (n + 1) (n + 2) ζ = 0) :
    (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) (prismCochain H n ζ) =
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f (n + 1) ζ -
        (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) g).f (n + 1) ζ := by
  have h := d_prismCochain_add_prismCochain_d H n ζ
  rw [hζ, map_zero, add_zero] at h
  exact h

/-- Explicit evaluation of `prismCochain H n φ` on a singular `n`-simplex `s`
(`\label{lem:sct-pch-prism-eval}`). -/
theorem cochainValuesEquiv_prismCochain {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (n : ℕ)
    (φ : (Y.singularCochainComplex mZ ℤ mZ).X (n + 1))
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj X) n (prismCochain H n φ) s =
      - ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) *
        TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj Y) (n + 1) φ
          (H.toSSet.toSimplicialObjectHomotopy.h k s) := by
  have h1 : prismCochain H n φ = (H.toSSet.chainComplexMap mZ).hom n (n + 1) ≫ φ :=
    TopCat.Homotopy.singularCochainComplexMap_hom_apply H mZ ℤ mZ (n + 1) n φ
  rw [h1, TauCeti.cochainValuesEquiv_apply, ← ModuleCat.comp_apply]
  have hhom : (TopCat.toSSet.obj X).ιChainComplex (R := mZ) s ≫
        (H.toSSet.chainComplexMap mZ).hom n (n + 1) =
      - ∑ k : Fin (n + 1), ((-1 : ℤ) ^ (k : ℕ)) •
        (TopCat.toSSet.obj Y).ιChainComplex (R := mZ)
          (H.toSSet.toSimplicialObjectHomotopy.h k s) := by
    let F := (sigmaConst (C := ModuleCat.{0} ℤ)).obj mZ
    change (TopCat.toSSet.obj X).ιChainComplex (R := mZ) s ≫
        (SimplicialObject.Homotopy.ToChainHomotopy.hom
          (H.toSSet.toSimplicialObjectHomotopy.whiskerRight F) n (n + 1)) = _
    rw [SimplicialObject.Homotopy.ToChainHomotopy.hom_eq, Preadditive.comp_neg,
      Preadditive.comp_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Preadditive.comp_zsmul]
    congr 1
    exact Sigma.ι_comp_desc _ _
  let φ' : ((TopCat.toSSet.obj Y).chainComplex mZ).X (n + 1) ⟶ mZ := φ
  change ((TopCat.toSSet.obj X).ιChainComplex (R := mZ) s ≫
    ((H.toSSet.chainComplexMap mZ).hom n (n + 1) ≫ φ')) (1 : ℤ) = _
  rw [← Category.assoc, hhom, Preadditive.neg_comp, Preadditive.sum_comp]
  simp only [ModuleCat.hom_neg, ModuleCat.hom_sum, LinearMap.neg_apply, LinearMap.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Preadditive.zsmul_comp, ModuleCat.hom_zsmul, LinearMap.smul_apply, zsmul_eq_mul,
    Int.cast_id]
  congr 1
  exact (TauCeti.cochainValuesEquiv_apply ℤ mZ (TopCat.toSSet.obj Y) (n + 1) φ' _).symm

/-- Precomposition (left whiskering) of a `TopCat.Homotopy` along `u : W ⟶ X`. -/
def homotopyWhiskerLeft {W X Y : TopCat.{0}} (u : W ⟶ X) {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) : TopCat.Homotopy (u ≫ f) (u ≫ g) :=
  H.comp (TopCat.Homotopy.refl u)

/-- Postcomposition (right whiskering) of a `TopCat.Homotopy` along `v : Y ⟶ Z`. -/
def homotopyWhiskerRight {X Y Z : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (v : Y ⟶ Z) : TopCat.Homotopy (f ≫ v) (g ≫ v) :=
  (TopCat.Homotopy.refl v).comp H

@[simp] theorem homotopyWhiskerLeft_apply {W X Y : TopCat.{0}} (u : W ⟶ X) {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (t : unitInterval) (w : W) :
    homotopyWhiskerLeft u H (t, w) = H (t, u w) := by
  unfold homotopyWhiskerLeft; rfl

@[simp] theorem homotopyWhiskerRight_apply {X Y Z : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (v : Y ⟶ Z) (t : unitInterval) (x : X) :
    homotopyWhiskerRight H v (t, x) = v (H (t, x)) := by
  unfold homotopyWhiskerRight; rfl

private lemma toSSet_h_whiskerLeft {W X Y : TopCat.{0}} (u : W ⟶ X) {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) :
    (TopCat.toSSet.map u) ▷ Δ[1] ≫ H.toSSet.h = (homotopyWhiskerLeft u H).toSSet.h := by
  have h1 : (homotopyWhiskerLeft u H).h = (u ▷ TopCat.I) ≫ H.h := by
    ext ⟨w, t⟩; rfl
  simp only [TopCat.Homotopy.toSSet, h1, Functor.map_comp, ← Category.assoc]
  have hnat := Functor.LaxMonoidal.μ_natural TopCat.toSSet u (𝟙 TopCat.I)
  simp only [CategoryTheory.Functor.map_id, tensorHom_id] at hnat
  calc (TopCat.toSSet.map u ▷ Δ[1] ≫ TopCat.toSSet.obj X ◁ SSet.stdSimplex.toSSetObjI) ≫
        Functor.LaxMonoidal.μ TopCat.toSSet X TopCat.I ≫ TopCat.toSSet.map H.h
      = (TopCat.toSSet.obj W ◁ SSet.stdSimplex.toSSetObjI ≫
          TopCat.toSSet.map u ▷ TopCat.toSSet.obj TopCat.I) ≫
        Functor.LaxMonoidal.μ TopCat.toSSet X TopCat.I ≫ TopCat.toSSet.map H.h := by
        rw [whisker_exchange]
    _ = TopCat.toSSet.obj W ◁ SSet.stdSimplex.toSSetObjI ≫
        (TopCat.toSSet.map u ▷ TopCat.toSSet.obj TopCat.I ≫
          Functor.LaxMonoidal.μ TopCat.toSSet X TopCat.I) ≫ TopCat.toSSet.map H.h := by
        simp only [Category.assoc]
    _ = TopCat.toSSet.obj W ◁ SSet.stdSimplex.toSSetObjI ≫
        Functor.LaxMonoidal.μ TopCat.toSSet W TopCat.I ≫
        TopCat.toSSet.map (u ▷ TopCat.I) ≫ TopCat.toSSet.map H.h := by
        rw [hnat]; simp only [Category.assoc]
    _ = _ := by simp only [Category.assoc]

private lemma toSSet_h_whiskerRight {X Y Z : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (v : Y ⟶ Z) :
    H.toSSet.h ≫ TopCat.toSSet.map v = (homotopyWhiskerRight H v).toSSet.h := by
  have h1 : (homotopyWhiskerRight H v).h = H.h ≫ v := by
    ext ⟨x, t⟩; rfl
  simp only [TopCat.Homotopy.toSSet, h1, Functor.map_comp, Category.assoc]

/-- **Strict precomposition naturality of `prismCochain`**:
`P_{u ◁ H}(φ) = u^*(P_H(φ))` (`\label{lem:sct-pch-prism-nat}`). -/
theorem prismCochain_whiskerLeft {W X Y : TopCat.{0}} (u : W ⟶ X) {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (n : ℕ) (φ : (Y.singularCochainComplex mZ ℤ mZ).X (n + 1)) :
    prismCochain (homotopyWhiskerLeft u H) n φ =
      (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) u).f n
        (prismCochain H n φ) := by
  apply (TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj W) n).injective
  funext s
  rw [cochainValuesEquiv_prismCochain]
  have hpull : TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj W) n
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) u).f n
          (prismCochain H n φ)) s =
      TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj X) n
        (prismCochain H n φ) ((TopCat.toSSet.map u).app _ s) :=
    TauCeti.cochainValuesEquiv_chainComplexMap ℤ mZ (TopCat.toSSet.obj W)
      (TopCat.toSSet.map u) n (prismCochain H n φ) s
  rw [hpull, cochainValuesEquiv_prismCochain]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcomm := SSet.Homotopy.toSimplicialObjectHomotopy_h_comm (homotopyWhiskerLeft u H).toSSet
    H.toSSet (u := TopCat.toSSet.map u) (v := 𝟙 (TopCat.toSSet.obj Y))
    (by rw [Category.comp_id, toSSet_h_whiskerLeft]) n k
  have hpt : (homotopyWhiskerLeft u H).toSSet.toSimplicialObjectHomotopy.h k s =
      H.toSSet.toSimplicialObjectHomotopy.h k ((TopCat.toSSet.map u).app (op ⦋n⦌) s) := by
    have h0 := ConcreteCategory.congr_hom hcomm s
    simp only [NatTrans.id_app, ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h0
    exact h0.symm
  rw [hpt]

/-- **Strict postcomposition naturality of `prismCochain`**:
`P_{H ▷ v}(ψ) = P_H(v^*(ψ))` (`\label{lem:sct-pch-prism-nat}`). -/
theorem prismCochain_whiskerRight {X Y Z : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (v : Y ⟶ Z) (n : ℕ)
    (ψ : (Z.singularCochainComplex mZ ℤ mZ).X (n + 1)) :
    prismCochain (homotopyWhiskerRight H v) n ψ =
      prismCochain H n
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) v).f (n + 1) ψ) := by
  apply (TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj X) n).injective
  funext s
  rw [cochainValuesEquiv_prismCochain, cochainValuesEquiv_prismCochain]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpull : TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj Y) (n + 1)
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) v).f (n + 1) ψ)
        (H.toSSet.toSimplicialObjectHomotopy.h k s) =
      TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj Z) (n + 1) ψ
        ((TopCat.toSSet.map v).app _ (H.toSSet.toSimplicialObjectHomotopy.h k s)) :=
    TauCeti.cochainValuesEquiv_chainComplexMap ℤ mZ (TopCat.toSSet.obj Y)
      (TopCat.toSSet.map v) (n + 1) ψ (H.toSSet.toSimplicialObjectHomotopy.h k s)
  rw [hpull]
  have hcomm := SSet.Homotopy.toSimplicialObjectHomotopy_h_comm H.toSSet
    (homotopyWhiskerRight H v).toSSet (u := 𝟙 (TopCat.toSSet.obj X)) (v := TopCat.toSSet.map v)
    (by rw [id_whiskerRight, Category.id_comp, toSSet_h_whiskerRight]) n k
  have hpt : (homotopyWhiskerRight H v).toSSet.toSimplicialObjectHomotopy.h k s =
      (TopCat.toSSet.map v).app (op ⦋n + 1⦌) (H.toSSet.toSimplicialObjectHomotopy.h k s) := by
    have h0 := ConcreteCategory.congr_hom hcomm s
    simp only [NatTrans.id_app, ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h0
    exact h0
  rw [hpt]

/-- Casting endpoint equalities of a `TopCat.Homotopy` leaves `prismCochain` strictly unchanged
(`\label{lem:sct-pch-prism-cast}`). -/
theorem prismCochain_cast {X Y : TopCat.{0}} {f₀ f₁ g₀ g₁ : X ⟶ Y}
    (H : TopCat.Homotopy f₀ g₀) (hf : f₀ = f₁) (hg : g₀ = g₁) (n : ℕ)
    (φ : (Y.singularCochainComplex mZ ℤ mZ).X (n + 1)) :
    prismCochain (H.cast (congrArg TopCat.Hom.hom hf) (congrArg TopCat.Hom.hom hg)) n φ =
      prismCochain H n φ := by
  subst hf hg
  apply (TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj X) n).injective
  funext s
  rw [cochainValuesEquiv_prismCochain, cochainValuesEquiv_prismCochain]
  rfl

end PrismOperator

/-! ### 2. Exact One-Step Product Prism–Cup Identity -/

section ProductPrismCup

/-- Product homotopy `lift f₀ g₀ ≃ lift f₁ g₁` built from `H_Y : f₀ ≃ f₁` and `H_Z : g₀ ≃ g₁`. -/
def homotopyProdMk {X Y Z : TopCat.{0}} {f₀ f₁ : X ⟶ Y} {g₀ g₁ : X ⟶ Z}
    (H_Y : TopCat.Homotopy f₀ f₁) (H_Z : TopCat.Homotopy g₀ g₁) :
    TopCat.Homotopy (CartesianMonoidalCategory.lift f₀ g₀)
      (CartesianMonoidalCategory.lift f₁ g₁) :=
  { toFun := fun p ↦ (H_Y p, H_Z p)
    continuous_toFun := H_Y.continuous.prodMk H_Z.continuous
    map_zero_left := fun x ↦ Prod.ext (H_Y.apply_zero x) (H_Z.apply_zero x)
    map_one_left := fun x ↦ Prod.ext (H_Y.apply_one x) (H_Z.apply_one x) }

private lemma subinterval_front_comp_σ_of_lt {n p' : ℕ} (hp : p' + 1 ≤ n + 1)
    (i : Fin (n + 1)) (hi : (i : ℕ) < p' + 1) :
    SimplexCategory.subinterval (n := n + 1) 0 (p' + 1) (by omega) ≫ SimplexCategory.σ i =
      SimplexCategory.σ (⟨i.1, hi⟩ : Fin (p' + 1)) ≫
        SimplexCategory.subinterval (n := n) 0 p' (by omega) := by
  ext k : 3
  rw [Fin.ext_iff]
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    SimplexCategory.val_subinterval_toOrderHom_apply, SimplexCategory.σ, SimplexCategory.mkHom,
    SimplexCategory.Hom.toOrderHom_mk, Fin.predAboveOrderHom_coe, Fin.predAbove]
  split_ifs with h1 h2 h3
  · simp only [Fin.val_pred, SimplexCategory.val_subinterval_toOrderHom_apply, add_zero]
  · exfalso
    have hgt1 : i.1 < k.1 := by simpa [Fin.lt_def] using h1
    have hle2 : k.1 ≤ i.1 := by simpa [Fin.lt_def] using h2
    omega
  · exfalso
    have hle1 : k.1 ≤ i.1 := by simpa [Fin.lt_def] using h1
    have hgt3 : i.1 < k.1 := by simpa [Fin.lt_def] using h3
    omega
  · simp only [Fin.coe_castPred, SimplexCategory.val_subinterval_toOrderHom_apply, add_zero]

private lemma subinterval_back_comp_σ_of_lt {n p' q : ℕ} (hpq : p' + 1 + q = n + 1)
    (i : Fin (n + 1)) (hi : (i : ℕ) < p' + 1) :
    SimplexCategory.subinterval (n := n + 1) (p' + 1) q (by omega) ≫ SimplexCategory.σ i =
      SimplexCategory.subinterval (n := n) p' q (by omega) := by
  ext k : 3
  rw [Fin.ext_iff]
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    SimplexCategory.val_subinterval_toOrderHom_apply, SimplexCategory.σ, SimplexCategory.mkHom,
    SimplexCategory.Hom.toOrderHom_mk, Fin.predAboveOrderHom_coe, Fin.predAbove]
  split_ifs with h1
  · simp only [Fin.val_pred, SimplexCategory.val_subinterval_toOrderHom_apply]
    omega
  · exfalso
    have hle1 : k.1 + (p' + 1) ≤ i.1 := by simpa [Fin.lt_def] using h1
    omega

private lemma subinterval_front_comp_σ_of_le {n p : ℕ} (hp : p ≤ n)
    (i : Fin (n + 1)) (hi : p ≤ (i : ℕ)) :
    SimplexCategory.subinterval (n := n + 1) 0 p (by omega) ≫ SimplexCategory.σ i =
      SimplexCategory.subinterval (n := n) 0 p (by omega) := by
  ext k : 3
  rw [Fin.ext_iff]
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    SimplexCategory.val_subinterval_toOrderHom_apply, SimplexCategory.σ, SimplexCategory.mkHom,
    SimplexCategory.Hom.toOrderHom_mk, Fin.predAboveOrderHom_coe, Fin.predAbove]
  split_ifs with h1
  · exfalso
    have hgt1 : i.1 < k.1 := by simpa [Fin.lt_def] using h1
    have hk : k.1 ≤ p := Nat.le_of_lt_succ k.2
    omega
  · simp only [Fin.coe_castPred, SimplexCategory.val_subinterval_toOrderHom_apply, add_zero]

private lemma subinterval_back_comp_σ_of_le {n p q' : ℕ} (hpq : p + (q' + 1) = n + 1)
    (i : Fin (n + 1)) (hi : p ≤ (i : ℕ)) :
    SimplexCategory.subinterval (n := n + 1) p (q' + 1) (by omega) ≫ SimplexCategory.σ i =
      SimplexCategory.σ (⟨i.1 - p, by omega⟩ : Fin (q' + 1)) ≫
        SimplexCategory.subinterval (n := n) p q' (by omega) := by
  ext k : 3
  rw [Fin.ext_iff]
  simp only [SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
    SimplexCategory.val_subinterval_toOrderHom_apply, SimplexCategory.σ, SimplexCategory.mkHom,
    SimplexCategory.Hom.toOrderHom_mk, Fin.predAboveOrderHom_coe, Fin.predAbove]
  split_ifs with h1 h2 h3
  · simp only [Fin.val_pred, SimplexCategory.val_subinterval_toOrderHom_apply]
    have hgt2 : i.1 - p < k.1 := by simpa [Fin.lt_def] using h2
    omega
  · exfalso
    have hgt1 : i.1 < k.1 + p := by simpa [Fin.lt_def] using h1
    have hle2 : k.1 ≤ i.1 - p := by simpa [Fin.lt_def] using h2
    omega
  · exfalso
    have hle1 : k.1 + p ≤ i.1 := by simpa [Fin.lt_def] using h1
    have hgt3 : i.1 - p < k.1 := by simpa [Fin.lt_def] using h3
    omega
  · simp only [Fin.coe_castPred, SimplexCategory.val_subinterval_toOrderHom_apply]

private lemma map_subinterval_front_h_of_lt {X Y : TopCat.{0}} {f₀ f₁ : X ⟶ Y}
    (H : TopCat.Homotopy f₀ f₁) {n p' : ℕ} (hp : p' + 1 ≤ n + 1)
    (i : Fin (n + 1)) (hi : (i : ℕ) < p' + 1) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj Y).map
        (SimplexCategory.subinterval (n := n + 1) 0 (p' + 1) (by omega)).op
        (H.toSSet.toSimplicialObjectHomotopy.h i s) =
      H.toSSet.toSimplicialObjectHomotopy.h (⟨i.1, hi⟩ : Fin (p' + 1))
        ((TopCat.toSSet.obj X).map
          (SimplexCategory.subinterval (n := n) 0 p' (by omega)).op s) := by
  let H' : SSet.Homotopy (TopCat.toSSet.map f₀) (TopCat.toSSet.map f₁) := H.toSSet
  let φ := (SimplexCategory.subinterval (n := n + 1) 0 (p' + 1) (by omega)).op
  rw [SSet.Homotopy.toSimplicialObjectHomotopy_h_apply,
    SSet.Homotopy.toSimplicialObjectHomotopy_h_apply]
  refine (NatTrans.naturality_apply H'.h φ _).symm.trans (congrArg (H'.h.app _) ?_)
  apply Prod.ext
  · change (TopCat.toSSet.obj X).map φ ((TopCat.toSSet.obj X).map (SimplexCategory.σ i).op s) = _
    rw [← Functor.map_comp_apply, ← op_comp, ← Functor.map_comp_apply, ← op_comp,
      subinterval_front_comp_σ_of_lt hp i hi]
  · ext k : 1
    by_cases hk : k.1 < i.1 + 1
    · exact (SSet.stdSimplex.objMk₁_of_castSucc_lt.{0} i.succ.castSucc
        ((SimplexCategory.subinterval (n := n + 1) 0 (p' + 1) (by omega)).toOrderHom k)
        (by simp [Fin.lt_def]; omega)).trans
        (SSet.stdSimplex.objMk₁_of_castSucc_lt.{0} (⟨i.1, hi⟩ : Fin (p' + 1)).succ.castSucc k
          (by simp [Fin.lt_def]; omega)).symm
    · exact (SSet.stdSimplex.objMk₁_of_le_castSucc.{0} i.succ.castSucc
        ((SimplexCategory.subinterval (n := n + 1) 0 (p' + 1) (by omega)).toOrderHom k)
        (by simp [Fin.le_def]; omega)).trans
        (SSet.stdSimplex.objMk₁_of_le_castSucc.{0} (⟨i.1, hi⟩ : Fin (p' + 1)).succ.castSucc k
          (by simp [Fin.le_def]; omega)).symm

private lemma map_subinterval_back_h_of_lt {X Y : TopCat.{0}} {f₀ f₁ : X ⟶ Y}
    (H : TopCat.Homotopy f₀ f₁) {n p' q : ℕ} (hpq : p' + 1 + q = n + 1)
    (i : Fin (n + 1)) (hi : (i : ℕ) < p' + 1) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj Y).map
        (SimplexCategory.subinterval (n := n + 1) (p' + 1) q (by omega)).op
        (H.toSSet.toSimplicialObjectHomotopy.h i s) =
      (TopCat.toSSet.map f₁).app (op ⦋q⦌)
        ((TopCat.toSSet.obj X).map
          (SimplexCategory.subinterval (n := n) p' q (by omega)).op s) := by
  let H' : SSet.Homotopy (TopCat.toSSet.map f₀) (TopCat.toSSet.map f₁) := H.toSSet
  let φ := (SimplexCategory.subinterval (n := n + 1) (p' + 1) q (by omega)).op
  let y := (TopCat.toSSet.obj X).map (SimplexCategory.subinterval (n := n) p' q (by omega)).op s
  rw [SSet.Homotopy.toSimplicialObjectHomotopy_h_apply]
  have e : ((TopCat.toSSet.obj X ⊗ Δ[1]).map φ
        ⟨(TopCat.toSSet.obj X).map (SimplexCategory.σ i).op s,
          SSet.stdSimplex.objMk₁ i.succ.castSucc⟩ :
        (TopCat.toSSet.obj X) _⦋q⦌ × (Δ[1] : SSet.{0}) _⦋q⦌) =
      SSet.ι₁.app (op ⦋q⦌) y := by
    apply Prod.ext
    · change (TopCat.toSSet.obj X).map φ ((TopCat.toSSet.obj X).map (SimplexCategory.σ i).op s) = y
      rw [← Functor.map_comp_apply, ← op_comp, subinterval_back_comp_σ_of_lt hpq i hi]
    · ext k : 1
      exact SSet.stdSimplex.objMk₁_of_le_castSucc.{0} i.succ.castSucc
        ((SimplexCategory.subinterval (n := n + 1) (p' + 1) q (by omega)).toOrderHom k)
        (by simp [Fin.le_def]; omega)
  exact (NatTrans.naturality_apply H'.h φ _).symm.trans
    ((congrArg (H'.h.app (op ⦋q⦌)) e).trans (congrArg (fun k ↦ k.app (op ⦋q⦌) y) H'.h₁))

private lemma map_subinterval_front_h_of_le {X Y : TopCat.{0}} {f₀ f₁ : X ⟶ Y}
    (H : TopCat.Homotopy f₀ f₁) {n p : ℕ} (hp : p ≤ n)
    (i : Fin (n + 1)) (hi : p ≤ (i : ℕ)) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj Y).map
        (SimplexCategory.subinterval (n := n + 1) 0 p (by omega)).op
        (H.toSSet.toSimplicialObjectHomotopy.h i s) =
      (TopCat.toSSet.map f₀).app (op ⦋p⦌)
        ((TopCat.toSSet.obj X).map
          (SimplexCategory.subinterval (n := n) 0 p (by omega)).op s) := by
  let H' : SSet.Homotopy (TopCat.toSSet.map f₀) (TopCat.toSSet.map f₁) := H.toSSet
  let φ := (SimplexCategory.subinterval (n := n + 1) 0 p (by omega)).op
  let y := (TopCat.toSSet.obj X).map (SimplexCategory.subinterval (n := n) 0 p (by omega)).op s
  rw [SSet.Homotopy.toSimplicialObjectHomotopy_h_apply]
  have e : ((TopCat.toSSet.obj X ⊗ Δ[1]).map φ
        ⟨(TopCat.toSSet.obj X).map (SimplexCategory.σ i).op s,
          SSet.stdSimplex.objMk₁ i.succ.castSucc⟩ :
        (TopCat.toSSet.obj X) _⦋p⦌ × (Δ[1] : SSet.{0}) _⦋p⦌) =
      SSet.ι₀.app (op ⦋p⦌) y := by
    apply Prod.ext
    · change (TopCat.toSSet.obj X).map φ ((TopCat.toSSet.obj X).map (SimplexCategory.σ i).op s) = y
      rw [← Functor.map_comp_apply, ← op_comp, subinterval_front_comp_σ_of_le hp i hi]
    · ext k : 1
      exact SSet.stdSimplex.objMk₁_of_castSucc_lt.{0} i.succ.castSucc
        ((SimplexCategory.subinterval (n := n + 1) 0 p (by omega)).toOrderHom k)
        (by simp [Fin.lt_def]; omega)
  exact (NatTrans.naturality_apply H'.h φ _).symm.trans
    ((congrArg (H'.h.app (op ⦋p⦌)) e).trans (congrArg (fun k ↦ k.app (op ⦋p⦌) y) H'.h₀))

private lemma map_subinterval_back_h_of_le {X Y : TopCat.{0}} {f₀ f₁ : X ⟶ Y}
    (H : TopCat.Homotopy f₀ f₁) {n p q' : ℕ} (hpq : p + (q' + 1) = n + 1)
    (i : Fin (n + 1)) (hi : p ≤ (i : ℕ)) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj Y).map
        (SimplexCategory.subinterval (n := n + 1) p (q' + 1) (by omega)).op
        (H.toSSet.toSimplicialObjectHomotopy.h i s) =
      H.toSSet.toSimplicialObjectHomotopy.h (⟨i.1 - p, by omega⟩ : Fin (q' + 1))
        ((TopCat.toSSet.obj X).map
          (SimplexCategory.subinterval (n := n) p q' (by omega)).op s) := by
  let H' : SSet.Homotopy (TopCat.toSSet.map f₀) (TopCat.toSSet.map f₁) := H.toSSet
  let φ := (SimplexCategory.subinterval (n := n + 1) p (q' + 1) (by omega)).op
  rw [SSet.Homotopy.toSimplicialObjectHomotopy_h_apply,
    SSet.Homotopy.toSimplicialObjectHomotopy_h_apply]
  refine (NatTrans.naturality_apply H'.h φ _).symm.trans (congrArg (H'.h.app _) ?_)
  apply Prod.ext
  · change (TopCat.toSSet.obj X).map φ ((TopCat.toSSet.obj X).map (SimplexCategory.σ i).op s) = _
    rw [← Functor.map_comp_apply, ← op_comp, ← Functor.map_comp_apply, ← op_comp,
      subinterval_back_comp_σ_of_le hpq i hi]
  · ext k : 1
    by_cases hk : k.1 + p < i.1 + 1
    · exact (SSet.stdSimplex.objMk₁_of_castSucc_lt.{0} i.succ.castSucc
        ((SimplexCategory.subinterval (n := n + 1) p (q' + 1) (by omega)).toOrderHom k)
        (by simp [Fin.lt_def]; omega)).trans
        (SSet.stdSimplex.objMk₁_of_castSucc_lt.{0}
          (⟨i.1 - p, by omega⟩ : Fin (q' + 1)).succ.castSucc k (by simp [Fin.lt_def]; omega)).symm
    · exact (SSet.stdSimplex.objMk₁_of_le_castSucc.{0} i.succ.castSucc
        ((SimplexCategory.subinterval (n := n + 1) p (q' + 1) (by omega)).toOrderHom k)
        (by simp [Fin.le_def]; omega)).trans
        (SSet.stdSimplex.objMk₁_of_le_castSucc.{0}
          (⟨i.1 - p, by omega⟩ : Fin (q' + 1)).succ.castSucc k (by simp [Fin.le_def]; omega)).symm

private lemma fst_comp_homotopyProdMk_h {X Y Z : TopCat.{0}} {f₀ f₁ : X ⟶ Y} {g₀ g₁ : X ⟶ Z}
    (H_Y : TopCat.Homotopy f₀ f₁) (H_Z : TopCat.Homotopy g₀ g₁) {n : ℕ} (k : Fin (n + 1))
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.map (CartesianMonoidalCategory.fst Y Z)).app (op ⦋n + 1⦌)
        ((homotopyProdMk H_Y H_Z).toSSet.toSimplicialObjectHomotopy.h k s) =
      H_Y.toSSet.toSimplicialObjectHomotopy.h k s := by
  have hcomm := SSet.Homotopy.toSimplicialObjectHomotopy_h_comm (homotopyProdMk H_Y H_Z).toSSet
    H_Y.toSSet (u := 𝟙 (TopCat.toSSet.obj X))
    (v := TopCat.toSSet.map (CartesianMonoidalCategory.fst Y Z))
    (by
      rw [id_whiskerRight, Category.id_comp]
      have h1 : (homotopyProdMk H_Y H_Z).h ≫ CartesianMonoidalCategory.fst Y Z = H_Y.h :=
        TopCat.ext fun _ ↦ rfl
      simp only [TopCat.Homotopy.toSSet, ← h1, Functor.map_comp, Category.assoc]) n k
  have h0 := ConcreteCategory.congr_hom hcomm s
  simp only [NatTrans.id_app, ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h0
  exact h0.symm

private lemma snd_comp_homotopyProdMk_h {X Y Z : TopCat.{0}} {f₀ f₁ : X ⟶ Y} {g₀ g₁ : X ⟶ Z}
    (H_Y : TopCat.Homotopy f₀ f₁) (H_Z : TopCat.Homotopy g₀ g₁) {n : ℕ} (k : Fin (n + 1))
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.map (CartesianMonoidalCategory.snd Y Z)).app (op ⦋n + 1⦌)
        ((homotopyProdMk H_Y H_Z).toSSet.toSimplicialObjectHomotopy.h k s) =
      H_Z.toSSet.toSimplicialObjectHomotopy.h k s := by
  have hcomm := SSet.Homotopy.toSimplicialObjectHomotopy_h_comm (homotopyProdMk H_Y H_Z).toSSet
    H_Z.toSSet (u := 𝟙 (TopCat.toSSet.obj X))
    (v := TopCat.toSSet.map (CartesianMonoidalCategory.snd Y Z))
    (by
      rw [id_whiskerRight, Category.id_comp]
      have h1 : (homotopyProdMk H_Y H_Z).h ≫ CartesianMonoidalCategory.snd Y Z = H_Z.h :=
        TopCat.ext fun _ ↦ rfl
      simp only [TopCat.Homotopy.toSSet, ← h1, Functor.map_comp, Category.assoc]) n k
  have h0 := ConcreteCategory.congr_hom hcomm s
  simp only [NatTrans.id_app, ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h0
  exact h0.symm

/-- Integral singular cochain cup product shorthand on `X : TopCat.{0}`. -/
def intCupCochain (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n) :
    (X.singularCochainComplex mZ ℤ mZ).X p →ₗ[ℤ]
      (X.singularCochainComplex mZ ℤ mZ).X q →ₗ[ℤ]
        (X.singularCochainComplex mZ ℤ mZ).X n :=
  TauCeti.ChainComplex.cupCochain ℤ (X.alexanderWhitneyDiagonal (λ_ mZ).inv) (λ_ mZ).hom p q n h

/-- Simplex-level evaluation of `intCupCochain`. -/
theorem cochainValuesEquiv_intCupCochain (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n)
    (u : (X.singularCochainComplex mZ ℤ mZ).X p) (v : (X.singularCochainComplex mZ ℤ mZ).X q)
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj X) n (intCupCochain X p q n h u v) s =
      TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj X) p u
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op s) *
        TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj X) q v
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op s) :=
  TopCat.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal X ℤ p q n h u v s

private def cochainEval (X : TopCat.{0}) (n : ℕ) :
    (X.singularCochainComplex mZ ℤ mZ).X n ≃ₗ[ℤ] ((TopCat.toSSet.obj X) _⦋n⦌ → ℤ) :=
  TauCeti.cochainValuesEquiv ℤ mZ (TopCat.toSSet.obj X) n

private lemma cochainEval_prismCochain {X Y : TopCat.{0}} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (n : ℕ) (φ : (Y.singularCochainComplex mZ ℤ mZ).X (n + 1))
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainEval X n (prismCochain H n φ) s =
      - ∑ k : Fin (n + 1), (-1 : ℤ) ^ (k : ℕ) *
        cochainEval Y (n + 1) φ (H.toSSet.toSimplicialObjectHomotopy.h k s) :=
  cochainValuesEquiv_prismCochain H n φ s

private lemma cochainEval_intCupCochain (X : TopCat.{0}) (p q n : ℕ) (h : p + q = n)
    (u : (X.singularCochainComplex mZ ℤ mZ).X p) (v : (X.singularCochainComplex mZ ℤ mZ).X q)
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainEval X n (intCupCochain X p q n h u v) s =
      cochainEval X p u
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p (by omega)).op s) *
        cochainEval X q v
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval p q (by omega)).op s) :=
  cochainValuesEquiv_intCupCochain X p q n h u v s

private lemma cochainEval_map {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (φ : (Y.singularCochainComplex mZ ℤ mZ).X n) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    cochainEval X n
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f).f n φ) s =
      cochainEval Y n φ ((TopCat.toSSet.map f).app _ s) :=
  TauCeti.cochainValuesEquiv_chainComplexMap ℤ mZ (TopCat.toSSet.obj X) (TopCat.toSSet.map f) n φ s

/-- **Exact One-Step Product Prism–Cup Identity (Positive Degrees)**:
for `H_Y : f₀ ≃ f₁`, `H_Z : g₀ ≃ g₁`, `u ∈ C^{p'+1}(Y; ℤ)`, `v ∈ C^{q'+1}(Z; ℤ)` with
`(p' + 1) + (q' + 1) = n + 1`:
`P_{H_Y × H_Z}(pr₁^* u ⌣ pr₂^* v) = P_{H_Y}(u) ⌣ g₁^* v + (-1)^{p'+1} • (f₀^* u ⌣ P_{H_Z}(v))`
on the nose as integral singular cochains (`\label{thm:sct-pch-prism-cup}`). -/
theorem prismCochain_homotopyProdMk_cupCochain {X Y Z : TopCat.{0}} {f₀ f₁ : X ⟶ Y}
    {g₀ g₁ : X ⟶ Z} (H_Y : TopCat.Homotopy f₀ f₁) (H_Z : TopCat.Homotopy g₀ g₁)
    {p' q' n : ℕ} (hpq : (p' + 1) + (q' + 1) = n + 1)
    (u : (Y.singularCochainComplex mZ ℤ mZ).X (p' + 1))
    (v : (Z.singularCochainComplex mZ ℤ mZ).X (q' + 1)) :
    prismCochain (homotopyProdMk H_Y H_Z) n
        (intCupCochain (Y ⊗ Z) (p' + 1) (q' + 1) (n + 1) hpq
          ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
            (CartesianMonoidalCategory.fst Y Z)).f (p' + 1) u)
          ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
            (CartesianMonoidalCategory.snd Y Z)).f (q' + 1) v)) =
      intCupCochain X p' (q' + 1) n (by omega) (prismCochain H_Y p' u)
          ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) g₁).f (q' + 1) v) +
        ((-1 : ℤ) ^ (p' + 1)) •
          intCupCochain X (p' + 1) q' n (by omega)
            ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f₀).f (p' + 1) u)
            (prismCochain H_Z q' v) := by
  apply (cochainEval X n).injective
  funext s
  rw [cochainEval_prismCochain, map_add, map_zsmul, Pi.add_apply, Pi.smul_apply]
  simp only [cochainEval_intCupCochain, cochainEval_prismCochain, cochainEval_map]
  have hSplit : ∀ F : Fin (n + 1) → ℤ,
      ∑ i : Fin (n + 1), F i =
        (∑ a : Fin (p' + 1), F ⟨a.1, by omega⟩) +
        (∑ b : Fin (q' + 1), F ⟨p' + 1 + b.1, by omega⟩) := by
    intro F
    have hEq : (Finset.univ : Finset (Fin (n + 1))) =
        Finset.image (fun a : Fin (p' + 1) ↦ (⟨a.1, by omega⟩ : Fin (n + 1))) Finset.univ ∪
        Finset.image (fun b : Fin (q' + 1) ↦ (⟨p' + 1 + b.1, by omega⟩ : Fin (n + 1)))
          Finset.univ := by
      ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      by_cases hi : i.1 < p' + 1
      · exact Or.inl ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
      · exact Or.inr ⟨⟨i.1 - (p' + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩
    have hDisj : Disjoint
        (Finset.image (fun a : Fin (p' + 1) ↦ (⟨a.1, by omega⟩ : Fin (n + 1))) Finset.univ)
        (Finset.image (fun b : Fin (q' + 1) ↦ (⟨p' + 1 + b.1, by omega⟩ : Fin (n + 1)))
          Finset.univ) := by
      rw [Finset.disjoint_left]
      rintro x hx1 hx2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx2
      have := congrArg Fin.val hb; dsimp at this; omega
    rw [hEq, Finset.sum_union hDisj,
      Finset.sum_image (g := fun a : Fin (p' + 1) ↦ (⟨a.1, by omega⟩ : Fin (n + 1)))
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; simpa using this)),
      Finset.sum_image (g := fun b : Fin (q' + 1) ↦ (⟨p' + 1 + b.1, by omega⟩ : Fin (n + 1)))
        (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))]
  rw [hSplit, neg_add, neg_mul, mul_neg, smul_neg, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 : (TopCat.toSSet.map (CartesianMonoidalCategory.fst Y Z)).app _
          ((TopCat.toSSet.obj (Y ⊗ Z)).map
            (SimplexCategory.subinterval 0 (p' + 1) (by omega)).op
            ((homotopyProdMk H_Y H_Z).toSSet.toSimplicialObjectHomotopy.h ⟨a.1, by omega⟩ s)) =
        H_Y.toSSet.toSimplicialObjectHomotopy.h a
          ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 p' (by omega)).op s) := by
      rw [NatTrans.naturality_apply, fst_comp_homotopyProdMk_h,
        map_subinterval_front_h_of_lt H_Y (n := n) (p' := p') (by omega) ⟨a.1, by omega⟩ a.2 s]
    have h2 : (TopCat.toSSet.map (CartesianMonoidalCategory.snd Y Z)).app _
          ((TopCat.toSSet.obj (Y ⊗ Z)).map
            (SimplexCategory.subinterval (p' + 1) (q' + 1) (by omega)).op
            ((homotopyProdMk H_Y H_Z).toSSet.toSimplicialObjectHomotopy.h ⟨a.1, by omega⟩ s)) =
        (TopCat.toSSet.map g₁).app _
          ((TopCat.toSSet.obj X).map
            (SimplexCategory.subinterval p' (q' + 1) (by omega)).op s) := by
      rw [NatTrans.naturality_apply, snd_comp_homotopyProdMk_h,
        map_subinterval_back_h_of_lt H_Z hpq ⟨a.1, by omega⟩ a.2 s]
    rw [h1, h2, mul_assoc]
  · congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have h1 : (TopCat.toSSet.map (CartesianMonoidalCategory.fst Y Z)).app _
          ((TopCat.toSSet.obj (Y ⊗ Z)).map
            (SimplexCategory.subinterval 0 (p' + 1) (by omega)).op
            ((homotopyProdMk H_Y H_Z).toSSet.toSimplicialObjectHomotopy.h
              ⟨p' + 1 + b.1, by omega⟩ s)) =
        (TopCat.toSSet.map f₀).app _
          ((TopCat.toSSet.obj X).map
            (SimplexCategory.subinterval 0 (p' + 1) (by omega)).op s) := by
      rw [NatTrans.naturality_apply, fst_comp_homotopyProdMk_h,
        map_subinterval_front_h_of_le H_Y (by omega) ⟨p' + 1 + b.1, by omega⟩ (by simp) s]
    have h2 : (TopCat.toSSet.map (CartesianMonoidalCategory.snd Y Z)).app _
          ((TopCat.toSSet.obj (Y ⊗ Z)).map
            (SimplexCategory.subinterval (p' + 1) (q' + 1) (by omega)).op
            ((homotopyProdMk H_Y H_Z).toSSet.toSimplicialObjectHomotopy.h
              ⟨p' + 1 + b.1, by omega⟩ s)) =
        H_Z.toSSet.toSimplicialObjectHomotopy.h b
          ((TopCat.toSSet.obj X).map
            (SimplexCategory.subinterval (p' + 1) q' (by omega)).op s) := by
      rw [NatTrans.naturality_apply, snd_comp_homotopyProdMk_h]
      have hsub := map_subinterval_back_h_of_le H_Z hpq ⟨p' + 1 + b.1, by omega⟩ (by simp) s
      have hidx : (⟨p' + 1 + b.1 - (p' + 1), by omega⟩ : Fin (q' + 1)) = b :=
        Fin.ext (by dsimp; omega)
      simpa only [hidx] using hsub
    rw [h1, h2, zsmul_eq_mul, Int.cast_id, pow_add]
    ring

/-- **Exact One-Step Product Prism–Cup Identity (`p = 0` case)**:
when `u` has degree `0` and `v` has degree `n + 1`,
`P_{H_Y × H_Z}(pr₁^* u ⌣ pr₂^* v) = f₀^* u ⌣ P_{H_Z}(v)` (`\label{thm:sct-pch-prism-cup-zero}`). -/
theorem prismCochain_homotopyProdMk_cupCochain_zero_left {X Y Z : TopCat.{0}} {f₀ f₁ : X ⟶ Y}
    {g₀ g₁ : X ⟶ Z} (H_Y : TopCat.Homotopy f₀ f₁) (H_Z : TopCat.Homotopy g₀ g₁) (n : ℕ)
    (u : (Y.singularCochainComplex mZ ℤ mZ).X 0)
    (v : (Z.singularCochainComplex mZ ℤ mZ).X (n + 1)) :
    prismCochain (homotopyProdMk H_Y H_Z) n
        (intCupCochain (Y ⊗ Z) 0 (n + 1) (n + 1) (zero_add _)
          ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
            (CartesianMonoidalCategory.fst Y Z)).f 0 u)
          ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
            (CartesianMonoidalCategory.snd Y Z)).f (n + 1) v)) =
      intCupCochain X 0 n n (zero_add _)
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) f₀).f 0 u)
        (prismCochain H_Z n v) := by
  apply (cochainEval X n).injective
  funext s
  simp only [cochainEval_prismCochain, cochainEval_intCupCochain, cochainEval_map]
  rw [mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have h1 : (TopCat.toSSet.map (CartesianMonoidalCategory.fst Y Z)).app _
        ((TopCat.toSSet.obj (Y ⊗ Z)).map (SimplexCategory.subinterval 0 0 (by omega)).op
          ((homotopyProdMk H_Y H_Z).toSSet.toSimplicialObjectHomotopy.h b s)) =
      (TopCat.toSSet.map f₀).app _
        ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 0 (by omega)).op s) := by
    rw [NatTrans.naturality_apply, fst_comp_homotopyProdMk_h,
      map_subinterval_front_h_of_le H_Y (Nat.zero_le n) b (Nat.zero_le _) s]
  have h2 : (TopCat.toSSet.map (CartesianMonoidalCategory.snd Y Z)).app _
        ((TopCat.toSSet.obj (Y ⊗ Z)).map (SimplexCategory.subinterval 0 (n + 1) (by omega)).op
          ((homotopyProdMk H_Y H_Z).toSSet.toSimplicialObjectHomotopy.h b s)) =
      H_Z.toSSet.toSimplicialObjectHomotopy.h b
        ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 n (by omega)).op s) := by
    rw [NatTrans.naturality_apply, snd_comp_homotopyProdMk_h]
    have hsub := map_subinterval_back_h_of_le H_Z (zero_add (n + 1)) b (Nat.zero_le _) s
    have hidx : (⟨b.1 - 0, by omega⟩ : Fin (n + 1)) = b := Fin.ext (by simp)
    simpa only [hidx] using hsub
  rw [h1, h2]
  ring

/-- **Exact One-Step Product Prism–Cup Identity (`q = 0` case)**:
when `u` has degree `n + 1` and `v` has degree `0`,
`P_{H_Y × H_Z}(pr₁^* u ⌣ pr₂^* v) = P_{H_Y}(u) ⌣ g₁^* v` (`\label{thm:sct-pch-prism-cup-zero}`). -/
theorem prismCochain_homotopyProdMk_cupCochain_zero_right {X Y Z : TopCat.{0}} {f₀ f₁ : X ⟶ Y}
    {g₀ g₁ : X ⟶ Z} (H_Y : TopCat.Homotopy f₀ f₁) (H_Z : TopCat.Homotopy g₀ g₁) (n : ℕ)
    (u : (Y.singularCochainComplex mZ ℤ mZ).X (n + 1))
    (v : (Z.singularCochainComplex mZ ℤ mZ).X 0) :
    prismCochain (homotopyProdMk H_Y H_Z) n
        (intCupCochain (Y ⊗ Z) (n + 1) 0 (n + 1) (add_zero _)
          ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
            (CartesianMonoidalCategory.fst Y Z)).f (n + 1) u)
          ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ)
            (CartesianMonoidalCategory.snd Y Z)).f 0 v)) =
      intCupCochain X n 0 n (add_zero _)
        (prismCochain H_Y n u)
        ((TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) g₁).f 0 v) := by
  apply (cochainEval X n).injective
  funext s
  simp only [cochainEval_prismCochain, cochainEval_intCupCochain, cochainEval_map]
  rw [neg_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h1 : (TopCat.toSSet.map (CartesianMonoidalCategory.fst Y Z)).app _
        ((TopCat.toSSet.obj (Y ⊗ Z)).map (SimplexCategory.subinterval 0 (n + 1) (by omega)).op
          ((homotopyProdMk H_Y H_Z).toSSet.toSimplicialObjectHomotopy.h a s)) =
      H_Y.toSSet.toSimplicialObjectHomotopy.h a
        ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval 0 n (by omega)).op s) := by
    rw [NatTrans.naturality_apply, fst_comp_homotopyProdMk_h,
      map_subinterval_front_h_of_lt H_Y le_rfl a a.2 s]
  have h2 : (TopCat.toSSet.map (CartesianMonoidalCategory.snd Y Z)).app _
        ((TopCat.toSSet.obj (Y ⊗ Z)).map (SimplexCategory.subinterval (n + 1) 0 (by omega)).op
          ((homotopyProdMk H_Y H_Z).toSSet.toSimplicialObjectHomotopy.h a s)) =
      (TopCat.toSSet.map g₁).app _
        ((TopCat.toSSet.obj X).map (SimplexCategory.subinterval n 0 (by omega)).op s) := by
    rw [NatTrans.naturality_apply, snd_comp_homotopyProdMk_h,
      map_subinterval_back_h_of_lt H_Z (add_zero _) a a.2 s]
  rw [h1, h2, mul_assoc]

end ProductPrismCup

/-! ### 3. Universal Path-Space Concatenation and Symmetry Coboundary Laws -/

section UniversalPathLaws

/-- Every integral cocycle in an `IsZero` cohomology degree is an exact coboundary. -/
theorem exists_d_eq_of_isZero_cohomology {X : TopCat.{0}} {n : ℕ}
    (h0 : IsZero (X.singularCohomology mZ ℤ mZ (n + 1)))
    (z : (X.singularCochainComplex mZ ℤ mZ).X (n + 1))
    (hz : (X.singularCochainComplex mZ ℤ mZ).d (n + 1) (n + 2) z = 0) :
    ∃ β : (X.singularCochainComplex mZ ℤ mZ).X n,
      (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) β = z := by
  let C := X.singularCochainComplex mZ ℤ mZ
  let zc : C.cycles (n + 1) := C.moduleCatCyclesMk z (n + 2) (by simp) hz
  have hπ0 : C.homologyπ (n + 1) zc = 0 :=
    ConcreteCategory.congr_hom (h0.eq_of_tgt (C.homologyπ (n + 1)) 0) zc
  obtain ⟨β, hβ⟩ := (C.moduleCat_homologyπ_eq_zero_iff (m := n) (by simp) zc).mp hπ0
  refine ⟨β, ?_⟩
  have h1 := congrArg (C.iCycles (n + 1)) hβ
  simpa only [zc, C.iCycles_moduleCatCyclesMk, C.moduleCat_iCycles_toCycles_apply] using h1

/-- Universal composable-pair path space `P₂(Y) = {(γ₁, γ₂) ∈ C(I, Y)² | γ₁ 1 = γ₂ 0}`. -/
private abbrev ComposablePaths (Y : TopCat.{0}) : Type :=
  {p : C(unitInterval, Y) × C(unitInterval, Y) // p.1 1 = p.2 0}

private lemma unitInterval_one_sub_mul_mem (t s : unitInterval) :
    1 - (1 - (t : ℝ)) * (1 - (s : ℝ)) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [t.2.1, t.2.2, s.2.1, s.2.2], by nlinarith [t.2.1, t.2.2, s.2.1, s.2.2]⟩

private lemma unitInterval_mul_mem (t s : unitInterval) :
    (1 - (t : ℝ)) * (s : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [t.2.1, t.2.2, s.2.1, s.2.2], by nlinarith [t.2.1, t.2.2, s.2.1, s.2.2]⟩

private def composablePathsHomotopyEquiv (Y : TopCat.{0}) :
    ContinuousMap.HomotopyEquiv (ComposablePaths Y) Y where
  toFun := ⟨fun p ↦ p.1.1 1, (continuous_eval_const (1 : unitInterval)).comp
    (continuous_fst.comp continuous_subtype_val)⟩
  invFun := ⟨fun y ↦ ⟨(ContinuousMap.const unitInterval y,
      ContinuousMap.const unitInterval y), rfl⟩,
    (ContinuousMap.continuous_const'.prodMk ContinuousMap.continuous_const').subtype_mk _⟩
  left_inv := ⟨({
    toFun := fun q ↦
      ⟨(⟨fun s ↦ q.2.1.1 ⟨_, unitInterval_one_sub_mul_mem q.1 s⟩,
          q.2.1.1.continuous.comp <| Continuous.subtype_mk
            (continuous_const.sub (continuous_const.mul
              (continuous_const.sub continuous_subtype_val))) _⟩,
        ⟨fun s ↦ q.2.1.2 ⟨_, unitInterval_mul_mem q.1 s⟩,
          q.2.1.2.continuous.comp <| Continuous.subtype_mk
            (continuous_const.mul continuous_subtype_val) _⟩),
        by
          have h1 : (⟨_, unitInterval_one_sub_mul_mem q.1 1⟩ : unitInterval) = 1 :=
            Subtype.ext (by change 1 - (1 - (q.1 : ℝ)) * (1 - 1) = 1; ring)
          have h0 : (⟨_, unitInterval_mul_mem q.1 0⟩ : unitInterval) = 0 :=
            Subtype.ext (by change (1 - (q.1 : ℝ)) * 0 = 0; ring)
          change q.2.1.1 ⟨_, unitInterval_one_sub_mul_mem q.1 1⟩ =
            q.2.1.2 ⟨_, unitInterval_mul_mem q.1 0⟩
          rw [h1, h0]
          exact q.2.2⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
      · apply ContinuousMap.continuous_of_continuous_uncurry
        have hT : Continuous fun z : (unitInterval × ComposablePaths Y) × unitInterval ↦
            (z.1.1 : ℝ) := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
        have hS : Continuous fun z : (unitInterval × ComposablePaths Y) × unitInterval ↦
            (z.2 : ℝ) := continuous_subtype_val.comp continuous_snd
        have hG : Continuous fun z : (unitInterval × ComposablePaths Y) × unitInterval ↦
            z.1.2.1.1 :=
          continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
        have hev : Continuous fun z : (unitInterval × ComposablePaths Y) × unitInterval ↦
            (z.1.2.1.1, (⟨_, unitInterval_one_sub_mul_mem z.1.1 z.2⟩ : unitInterval)) :=
          hG.prodMk (Continuous.subtype_mk
            (continuous_const.sub ((continuous_const.sub hT).mul (continuous_const.sub hS))) _)
        exact continuous_eval.comp hev
      · apply ContinuousMap.continuous_of_continuous_uncurry
        have hT : Continuous fun z : (unitInterval × ComposablePaths Y) × unitInterval ↦
            (z.1.1 : ℝ) := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
        have hS : Continuous fun z : (unitInterval × ComposablePaths Y) × unitInterval ↦
            (z.2 : ℝ) := continuous_subtype_val.comp continuous_snd
        have hG : Continuous fun z : (unitInterval × ComposablePaths Y) × unitInterval ↦
            z.1.2.1.2 :=
          continuous_snd.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
        have hev : Continuous fun z : (unitInterval × ComposablePaths Y) × unitInterval ↦
            (z.1.2.1.2, (⟨_, unitInterval_mul_mem z.1.1 z.2⟩ : unitInterval)) :=
          hG.prodMk (Continuous.subtype_mk ((continuous_const.sub hT).mul hS) _)
        exact continuous_eval.comp hev
    map_zero_left := fun p ↦ Subtype.ext <| Prod.ext
      (ContinuousMap.ext fun s ↦ congrArg p.1.1
        (Subtype.ext (by change 1 - (1 - 0) * (1 - (s : ℝ)) = s; ring)))
      (ContinuousMap.ext fun s ↦ congrArg p.1.2
        (Subtype.ext (by change (1 - 0) * (s : ℝ) = s; ring)))
    map_one_left := fun p ↦ Subtype.ext <| Prod.ext
      (ContinuousMap.ext fun s ↦ by
        have h1 : (⟨_, unitInterval_one_sub_mul_mem 1 s⟩ : unitInterval) = 1 :=
          Subtype.ext (by change 1 - (1 - 1) * (1 - (s : ℝ)) = 1; ring)
        exact congrArg p.1.1 h1)
      (ContinuousMap.ext fun s ↦ by
        have h0 : (⟨_, unitInterval_mul_mem 1 s⟩ : unitInterval) = 0 :=
          Subtype.ext (by change (1 - 1) * (s : ℝ) = 0; ring)
        exact (congrArg p.1.2 h0).trans p.2.symm) } :
    ContinuousMap.Homotopy (ContinuousMap.id (ComposablePaths Y)) _).symm⟩
  right_inv := ContinuousMap.Homotopic.refl _

/-- **Universal Concatenation Coboundary Law**: for any target `Y` with
`IsZero (H^{n+1}(Y; ℤ))`, homotopies `H₁ : f₀ ≃ f₁`, `H₂ : f₁ ≃ f₂` into `Y`, and `(n + 2)`-cocycle
`ζ` on `Y`, `P_{H₁.trans H₂}(ζ) - P_{H₁}(ζ) - P_{H₂}(ζ)` is an exact coboundary on `X`
(`\label{thm:sct-pch-trans}`). -/
theorem exists_d_eq_prismCochain_trans_sub {X Y : TopCat.{0}} {f₀ f₁ f₂ : X ⟶ Y}
    (H₁ : TopCat.Homotopy f₀ f₁) (H₂ : TopCat.Homotopy f₁ f₂) {n : ℕ}
    (hZero : IsZero (Y.singularCohomology mZ ℤ mZ (n + 1)))
    (ζ : (Y.singularCochainComplex mZ ℤ mZ).X (n + 2))
    (hζ : (Y.singularCochainComplex mZ ℤ mZ).d (n + 2) (n + 3) ζ = 0) :
    ∃ β : (X.singularCochainComplex mZ ℤ mZ).X n,
      (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) β =
        prismCochain (H₁.trans H₂) (n + 1) ζ -
          prismCochain H₁ (n + 1) ζ - prismCochain H₂ (n + 1) ζ := by
  let P₂ : TopCat.{0} := TopCat.of (ComposablePaths Y)
  let ev0 : P₂ ⟶ Y := TopCat.ofHom ⟨fun p ↦ p.1.1 0,
    (continuous_eval_const (0 : unitInterval)).comp (continuous_fst.comp continuous_subtype_val)⟩
  let evMid : P₂ ⟶ Y := TopCat.ofHom ⟨fun p ↦ p.1.1 1,
    (continuous_eval_const (1 : unitInterval)).comp (continuous_fst.comp continuous_subtype_val)⟩
  let ev1 : P₂ ⟶ Y := TopCat.ofHom ⟨fun p ↦ p.1.2 1,
    (continuous_eval_const (1 : unitInterval)).comp (continuous_snd.comp continuous_subtype_val)⟩
  let U₁ : TopCat.Homotopy ev0 evMid :=
    { toFun := fun q ↦ q.2.1.1 q.1
      continuous_toFun := continuous_eval.comp
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  let U₂ : TopCat.Homotopy evMid ev1 :=
    { toFun := fun q ↦ q.2.1.2 q.1
      continuous_toFun := continuous_eval.comp
        ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)
      map_zero_left := fun p ↦ p.2.symm
      map_one_left := fun _ ↦ rfl }
  let δ : (P₂.singularCochainComplex mZ ℤ mZ).X (n + 1) :=
    prismCochain (U₁.trans U₂) (n + 1) ζ - prismCochain U₁ (n + 1) ζ - prismCochain U₂ (n + 1) ζ
  have hδ : (P₂.singularCochainComplex mZ ℤ mZ).d (n + 1) (n + 2) δ = 0 := by
    simp only [δ, map_sub]
    rw [d_prismCochain_of_cocycle (U₁.trans U₂) (n + 1) ζ hζ,
      d_prismCochain_of_cocycle U₁ (n + 1) ζ hζ,
      d_prismCochain_of_cocycle U₂ (n + 1) ζ hζ]
    abel
  have hZeroP₂ : IsZero (P₂.singularCohomology mZ ℤ mZ (n + 1)) :=
    hZero.of_iso ((composablePathsHomotopyEquiv Y).singularCohomologyIso mZ ℤ mZ (n + 1)).symm
  obtain ⟨β₀, hβ₀⟩ := exists_d_eq_of_isZero_cohomology hZeroP₂ δ hδ
  let Φ : X ⟶ P₂ := TopCat.ofHom ⟨fun x ↦
    ⟨(⟨fun t ↦ H₁ (t, x), H₁.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      ⟨fun t ↦ H₂ (t, x), H₂.continuous.comp (continuous_id.prodMk continuous_const)⟩),
      (H₁.apply_one x).trans (H₂.apply_zero x).symm⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact ContinuousMap.continuous_of_continuous_uncurry _
        (H₁.continuous.comp (continuous_snd.prodMk continuous_fst))
    · exact ContinuousMap.continuous_of_continuous_uncurry _
        (H₂.continuous.comp (continuous_snd.prodMk continuous_fst))⟩
  have hΦU₁ : homotopyWhiskerLeft Φ U₁ =
      H₁.cast (by ext x; exact (H₁.apply_zero x).symm) (by ext x; exact (H₁.apply_one x).symm) := by
    ext ⟨t, x⟩; rfl
  have hΦU₂ : homotopyWhiskerLeft Φ U₂ =
      H₂.cast (by ext x; exact (H₁.apply_one x).symm) (by ext x; exact (H₂.apply_one x).symm) := by
    ext ⟨t, x⟩; rfl
  have hΦU₁₂ : homotopyWhiskerLeft Φ (U₁.trans U₂) =
      (H₁.trans H₂).cast (by ext x; exact (H₁.apply_zero x).symm)
        (by ext x; exact (H₂.apply_one x).symm) := by
    ext ⟨t, x⟩
    change (U₁.trans U₂) (t, Φ x) = (H₁.trans H₂) (t, x)
    simp only [ContinuousMap.Homotopy.trans_apply]
    split_ifs <;> rfl
  refine ⟨(TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) Φ).f n β₀, ?_⟩
  have hcomm := HomologicalComplex.Hom.comm_apply
    (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) Φ) n (n + 1) β₀
  rw [hcomm, hβ₀]
  simp only [δ, map_sub, ← prismCochain_whiskerLeft, hΦU₁, hΦU₂, hΦU₁₂]
  rw [prismCochain_cast H₁ (by ext x; exact (H₁.apply_zero x).symm)
        (by ext x; exact (H₁.apply_one x).symm),
      prismCochain_cast H₂ (by ext x; exact (H₁.apply_one x).symm)
        (by ext x; exact (H₂.apply_one x).symm),
      prismCochain_cast (H₁.trans H₂) (by ext x; exact (H₁.apply_zero x).symm)
        (by ext x; exact (H₂.apply_one x).symm)]

/-- **Universal Symmetry Coboundary Law**: for any target `Y` with
`IsZero (H^{n+1}(Y; ℤ))`, homotopy `H : f₀ ≃ f₁` into `Y`, and `(n + 2)`-cocycle `ζ` on `Y`,
`P_{H.symm}(ζ) + P_H(ζ)` is an exact coboundary on `X` (`\label{thm:sct-pch-symm}`). -/
theorem exists_d_eq_prismCochain_symm_add {X Y : TopCat.{0}} {f₀ f₁ : X ⟶ Y}
    (H : TopCat.Homotopy f₀ f₁) {n : ℕ}
    (hZero : IsZero (Y.singularCohomology mZ ℤ mZ (n + 1)))
    (ζ : (Y.singularCochainComplex mZ ℤ mZ).X (n + 2))
    (hζ : (Y.singularCochainComplex mZ ℤ mZ).d (n + 2) (n + 3) ζ = 0) :
    ∃ β : (X.singularCochainComplex mZ ℤ mZ).X n,
      (X.singularCochainComplex mZ ℤ mZ).d n (n + 1) β =
        prismCochain H.symm (n + 1) ζ + prismCochain H (n + 1) ζ := by
  let P₁ : TopCat.{0} := TopCat.of C(unitInterval, Y)
  let ev0 : P₁ ⟶ Y := TopCat.ofHom ⟨fun γ ↦ γ 0, continuous_eval_const (0 : unitInterval)⟩
  let ev1 : P₁ ⟶ Y := TopCat.ofHom ⟨fun γ ↦ γ 1, continuous_eval_const (1 : unitInterval)⟩
  let U : TopCat.Homotopy ev0 ev1 :=
    { toFun := fun q ↦ q.2 q.1
      continuous_toFun := continuous_eval.comp (continuous_snd.prodMk continuous_fst)
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl }
  let δ : (P₁.singularCochainComplex mZ ℤ mZ).X (n + 1) :=
    prismCochain U.symm (n + 1) ζ + prismCochain U (n + 1) ζ
  have hδ : (P₁.singularCochainComplex mZ ℤ mZ).d (n + 1) (n + 2) δ = 0 := by
    simp only [δ, map_add]
    rw [d_prismCochain_of_cocycle U.symm (n + 1) ζ hζ, d_prismCochain_of_cocycle U (n + 1) ζ hζ]
    abel
  let heP₁ : ContinuousMap.HomotopyEquiv C(unitInterval, Y) Y :=
    { toFun := ⟨fun γ ↦ γ 0, continuous_eval_const (0 : unitInterval)⟩
      invFun := ⟨fun y ↦ ContinuousMap.const unitInterval y, ContinuousMap.continuous_const'⟩
      left_inv := ⟨({
        toFun := fun q ↦ ⟨fun s ↦ q.2 ⟨_, unitInterval_mul_mem q.1 s⟩,
          q.2.continuous.comp
            (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _)⟩
        continuous_toFun := by
          apply ContinuousMap.continuous_of_continuous_uncurry
          have hT : Continuous fun z : (unitInterval × C(unitInterval, Y)) × unitInterval ↦
              (z.1.1 : ℝ) := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
          have hS : Continuous fun z : (unitInterval × C(unitInterval, Y)) × unitInterval ↦
              (z.2 : ℝ) := continuous_subtype_val.comp continuous_snd
          exact continuous_eval.comp <| (continuous_snd.comp continuous_fst).prodMk <|
            Continuous.subtype_mk ((continuous_const.sub hT).mul hS) _
        map_zero_left := fun γ ↦ ContinuousMap.ext fun s ↦ congrArg γ
          (Subtype.ext (by change (1 - 0) * (s : ℝ) = s; ring))
        map_one_left := fun γ ↦ ContinuousMap.ext fun s ↦ by
          have h0 : (⟨_, unitInterval_mul_mem 1 s⟩ : unitInterval) = 0 :=
            Subtype.ext (by change (1 - 1) * (s : ℝ) = 0; ring)
          exact congrArg γ h0 } :
        ContinuousMap.Homotopy (ContinuousMap.id C(unitInterval, Y)) _).symm⟩
      right_inv := ContinuousMap.Homotopic.refl _ }
  have hZeroP₁ : IsZero (P₁.singularCohomology mZ ℤ mZ (n + 1)) :=
    hZero.of_iso (heP₁.singularCohomologyIso mZ ℤ mZ (n + 1)).symm
  obtain ⟨β₀, hβ₀⟩ := exists_d_eq_of_isZero_cohomology hZeroP₁ δ hδ
  let Φ : X ⟶ P₁ := TopCat.ofHom ⟨fun x ↦
    ⟨fun t ↦ H (t, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    ContinuousMap.continuous_of_continuous_uncurry _
      (H.continuous.comp (continuous_snd.prodMk continuous_fst))⟩
  have hΦU : homotopyWhiskerLeft Φ U =
      H.cast (by ext x; exact (H.apply_zero x).symm) (by ext x; exact (H.apply_one x).symm) := by
    ext ⟨t, x⟩; rfl
  have hΦUs : homotopyWhiskerLeft Φ U.symm =
      H.symm.cast (by ext x; exact (H.apply_one x).symm)
        (by ext x; exact (H.apply_zero x).symm) := by
    ext ⟨t, x⟩; rfl
  refine ⟨(TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) Φ).f n β₀, ?_⟩
  have hcomm := HomologicalComplex.Hom.comm_apply
    (TopCat.singularCochainComplexMap (R := mZ) (k := ℤ) (M := mZ) Φ) n (n + 1) β₀
  rw [hcomm, hβ₀]
  simp only [δ, map_add, ← prismCochain_whiskerLeft, hΦU, hΦUs]
  rw [prismCochain_cast H (by ext x; exact (H.apply_zero x).symm)
        (by ext x; exact (H.apply_one x).symm),
      prismCochain_cast H.symm (by ext x; exact (H.apply_one x).symm)
        (by ext x; exact (H.apply_zero x).symm)]

/-- Specialization of `exists_d_eq_prismCochain_trans_sub` to `Y = complexBU` in even degree
`2 * (m + 1)`. -/
theorem exists_d_eq_prismCochain_trans_sub_bu {X : TopCat.{0}} {f₀ f₁ f₂ : X ⟶ complexBU}
    (H₁ : TopCat.Homotopy f₀ f₁) (H₂ : TopCat.Homotopy f₁ f₂) (m : ℕ)
    (ζ : (complexBU.singularCochainComplex mZ ℤ mZ).X (2 * (m + 1)))
    (hζ : (complexBU.singularCochainComplex mZ ℤ mZ).d (2 * (m + 1)) (2 * (m + 1) + 1) ζ = 0) :
    ∃ β : (X.singularCochainComplex mZ ℤ mZ).X (2 * m),
      (X.singularCochainComplex mZ ℤ mZ).d (2 * m) (2 * m + 1) β =
        prismCochain (H₁.trans H₂) (2 * m + 1) ζ -
          prismCochain H₁ (2 * m + 1) ζ - prismCochain H₂ (2 * m + 1) ζ :=
  exists_d_eq_prismCochain_trans_sub H₁ H₂
    (isZero_singularCohomology_complexBU_of_odd mZ ⟨m, rfl⟩) ζ hζ

/-- Specialization of `exists_d_eq_prismCochain_symm_add` to `Y = complexBU` in even degree
`2 * (m + 1)`. -/
theorem exists_d_eq_prismCochain_symm_add_bu {X : TopCat.{0}} {f₀ f₁ : X ⟶ complexBU}
    (H : TopCat.Homotopy f₀ f₁) (m : ℕ)
    (ζ : (complexBU.singularCochainComplex mZ ℤ mZ).X (2 * (m + 1)))
    (hζ : (complexBU.singularCochainComplex mZ ℤ mZ).d (2 * (m + 1)) (2 * (m + 1) + 1) ζ = 0) :
    ∃ β : (X.singularCochainComplex mZ ℤ mZ).X (2 * m),
      (X.singularCochainComplex mZ ℤ mZ).d (2 * m) (2 * m + 1) β =
        prismCochain H.symm (2 * m + 1) ζ + prismCochain H (2 * m + 1) ζ :=
  exists_d_eq_prismCochain_symm_add H
    (isZero_singularCohomology_complexBU_of_odd mZ ⟨m, rfl⟩) ζ hζ

end UniversalPathLaws

/-! ### 4. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witness and sharpness for `PrismCupHomotopy`:
1. `prismCochain` sends `0` to `0` on the reflexive homotopy of `complexBU`;
2. the Koszul sign `(-1 : ℤ) ^ 1 = -1 ≠ 1` in the one-step product prism–cup identity.
(`\label{prop:sct-pch-ground}`). -/
theorem ground_and_sharpness_prismCupHomotopy :
    prismCochain (TopCat.Homotopy.refl (𝟙 complexBU)) 1 0 = 0 ∧ (-1 : ℤ) ^ 1 ≠ 1 :=
  ⟨map_zero _, by decide⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.PrismCupHomotopy
