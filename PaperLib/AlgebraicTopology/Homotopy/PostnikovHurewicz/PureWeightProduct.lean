/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution

import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.LinearAlgebra.TensorProduct.Basic
import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BoxResolution
import PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.ExternalTensorRep
import TauCeti.RepresentationTheory.Rep.CoinvariantsTensor

/-!
# Box Tensor Product of Pure-Weight Projective Resolutions

Given pure-weight projective resolutions `W₁ : PureWeightRes R G` and `W₂ : PureWeightRes R H`
for commutative groups `G` and `H`, this module constructs the box tensor product resolution
`pureWeightResProd W₁ W₂ : PureWeightRes R (G × H)`.

Its coinvariant complex is canonically isomorphic via `boxCoinvIso` to the box tensor product of
`(R ⊗ P)_G` and `(R ⊗ Q)_H`, the chain-level weight projectors decompose by convolution
`π_{G×H}(w) = ∑_{u=0}^w π_G(u) ⊠ π_H(w - u)`, and the weight-`1` projector factors through
`π_G(1)` and `π_H(1)` on the nose so its homology vanishes in every degree `q ≥ 2` without any
flatness or Künneth assumptions on `R`.

## Main definitions

* `pureWeightResProd`: box tensor product of two
  `PureWeightRes` instances, preserving `IsPureDeg`.

## References

* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer, 1982, Chapter V, §1.
-/

public section

noncomputable section

open CategoryTheory Limits ZeroObject Representation
open scoped TensorProduct

universe u

open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightResolution
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.BoxResolution
open PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.ExternalTensorRep

namespace PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightProduct

private theorem fin_zero_eq' (a : Fin (0 + 1)) : a = ⟨0, Nat.zero_lt_one⟩ :=
  Fin.ext (by omega)

/-! ### 1. Coinvariant weight projectors and degree-`0` splitting -/

private def boxProjCell {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (w n : ℕ) :
    ModuleCat.of R (∀ a : Fin (n + 1),
        ((W₁.P.complex.coinvariantsTensorObj (Rep.trivial R G R)).X a.1) ⊗[R]
          ((W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R)).X (n - a.1))) ⟶
      ModuleCat.of R (∀ a : Fin (n + 1),
        ((W₁.P.complex.coinvariantsTensorObj (Rep.trivial R G R)).X a.1) ⊗[R]
          ((W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R)).X (n - a.1))) :=
  ModuleCat.ofHom
    { toFun v a := ∑ u ∈ Finset.range (w + 1),
        TensorProduct.map ((W₁.π u).f a.1).hom ((W₂.π (w - u)).f (n - a.1)).hom (v a)
      map_add' x y := by
        funext a
        simp [Finset.sum_add_distrib]
      map_smul' r x := by
        funext a
        simp [Finset.smul_sum] }

private theorem boxProjCell_apply {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (w n : ℕ)
    (v : ∀ a : Fin (n + 1),
      ((W₁.P.complex.coinvariantsTensorObj (Rep.trivial R G R)).X a.1) ⊗[R]
        ((W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R)).X (n - a.1)))
    (a : Fin (n + 1)) :
    (boxProjCell W₁ W₂ w n).hom v a = ∑ u ∈ Finset.range (w + 1),
      TensorProduct.map ((W₁.π u).f a.1).hom ((W₂.π (w - u)).f (n - a.1)).hom (v a) :=
  rfl

private def boxProj {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (w : ℕ) :
    (boxComplex W₁.P.complex W₂.P.complex).coinvariantsTensorObj (Rep.trivial R (G × H) R) ⟶
      (boxComplex W₁.P.complex W₂.P.complex).coinvariantsTensorObj (Rep.trivial R (G × H) R) where
  f n := (boxCoinvIso W₁.P.complex W₂.P.complex n).hom ≫ boxProjCell W₁ W₂ w n ≫
    (boxCoinvIso W₁.P.complex W₂.P.complex n).inv
  comm' i j h := by
    obtain rfl : j + 1 = i := by simpa using h
    let C₁ := W₁.P.complex.coinvariantsTensorObj (Rep.trivial R G R)
    let C₂ := W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R)
    rw [← cancel_mono (boxCoinvIso W₁.P.complex W₂.P.complex j).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [boxCoinvIso_d W₁.P.complex W₂.P.complex j, Iso.inv_hom_id_assoc,
      ← Category.assoc ((boxComplex W₁.P.complex W₂.P.complex).coinvariantsTensorObj
        (Rep.trivial R (G × H) R) |>.d (j + 1) j),
      boxCoinvIso_d W₁.P.complex W₂.P.complex j, Category.assoc]
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ funext fun a ↦ ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    let v := (boxCoinvIso W₁.P.complex W₂.P.complex (j + 1)).hom z
    change (boxDC W₁.P.complex W₂.P.complex j).hom ((boxProjCell W₁ W₂ w (j + 1)).hom v) a =
      (boxProjCell W₁ W₂ w j).hom ((boxDC W₁.P.complex W₂.P.complex j).hom v) a
    rw [boxDC_apply, boxProjCell_apply, boxProjCell_apply, boxProjCell_apply, boxDC_apply]
    simp only [map_sum, map_add, map_smul, Finset.smul_sum, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      dsimp only [Fin.val_succ]
      rw [tensorProduct_map_comp_apply, tensorProduct_map_comp_apply]
      have hc : (C₁.d (a.1 + 1) a.1).hom.comp ((W₁.π u).f (a.1 + 1)).hom =
          ((W₁.π u).f a.1).hom.comp (C₁.d (a.1 + 1) a.1).hom :=
        (ModuleCat.hom_comp _ _).symm.trans
          ((congrArg ModuleCat.Hom.hom ((W₁.π u).comm (a.1 + 1) a.1)).trans
            (ModuleCat.hom_comp _ _))
      rw [hc, modCast_comp_chainMap (W₂.π (w - u)) (Nat.succ_sub_succ j a.1)]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1
      dsimp only [Fin.val_castSucc]
      rw [tensorProduct_map_comp_apply, tensorProduct_map_comp_apply, LinearMap.id_comp,
        LinearMap.comp_id]
      have hc : (C₂.d (j + 1 - a.1) (j - a.1)).hom.comp
            ((W₂.π (w - u)).f (j + 1 - a.1)).hom =
          ((W₂.π (w - u)).f (j - a.1)).hom.comp (C₂.d (j + 1 - a.1) (j - a.1)).hom :=
        (ModuleCat.hom_comp _ _).symm.trans
          ((congrArg ModuleCat.Hom.hom ((W₂.π (w - u)).comm (j + 1 - a.1) (j - a.1))).trans
            (ModuleCat.hom_comp _ _))
      rw [hc]

private theorem pureWeightRes_r0_comp_d1 {R G : Type u} [CommRing R] [CommGroup G]
    (W : PureWeightRes R G) :
    (W.r₀.f 0).hom.comp
      ((W.P.complex.coinvariantsTensorObj (Rep.trivial R G R)).d 1 0).hom = 0 := by
  have h0 : (W.P.complex.coinvariantsTensorObj (Rep.trivial R G R)).d 1 0 ≫ W.r₀.f 0 = 0 := by
    have hc := (W.r₀.comm 1 0).symm
    have hd : ((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R)).d 1 0 = 0 :=
      (HomologicalComplex.isZero_single_obj_X _ 0 _ 1 (by omega)).eq_of_src _ _
    rw [hd, comp_zero] at hc
    exact hc
  exact (ModuleCat.hom_comp _ _).symm.trans (congrArg ModuleCat.Hom.hom h0)

private def boxR0 {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) :
    (boxComplex W₁.P.complex W₂.P.complex).coinvariantsTensorObj (Rep.trivial R (G × H) R) ⟶
      (ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R) :=
  let mulR : ModuleCat.of R (R ⊗[R] R) ⟶
      ((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R)).X 0 :=
    ModuleCat.ofHom
      ((singleModZeroEquiv R).symm.toLinearMap.comp (TensorProduct.lid R R).toLinearMap)
  { f n := match n with
      | 0 => (boxCoinvIso W₁.P.complex W₂.P.complex 0).hom ≫
          ModuleCat.ofHom (LinearMap.proj (0 : Fin 1)) ≫
          ModuleCat.ofHom (TensorProduct.map
            ((singleModZeroEquiv R).toLinearMap.comp (W₁.r₀.f 0).hom)
            ((singleModZeroEquiv R).toLinearMap.comp (W₂.r₀.f 0).hom)) ≫ mulR
      | _ + 1 => 0
    comm' i j h := by
      obtain rfl : j + 1 = i := by simpa using h
      cases j with
      | zero =>
        simp only [zero_comp]
        symm
        rw [← Category.assoc, boxCoinvIso_d W₁.P.complex W₂.P.complex 0]
        refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
          LinearMap.zero_apply]
        let C₁ := W₁.P.complex.coinvariantsTensorObj (Rep.trivial R G R)
        let C₂ := W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R)
        have hr₁ : ((singleModZeroEquiv R).toLinearMap.comp (W₁.r₀.f 0).hom).comp
            (C₁.d 1 0).hom = 0 := by
          rw [LinearMap.comp_assoc, pureWeightRes_r0_comp_d1 W₁, LinearMap.comp_zero]
        have hr₂ : ((singleModZeroEquiv R).toLinearMap.comp (W₂.r₀.f 0).hom).comp
            (C₂.d 1 0).hom = 0 := by
          rw [LinearMap.comp_assoc, pureWeightRes_r0_comp_d1 W₂, LinearMap.comp_zero]
        change mulR.hom (TensorProduct.map
          ((singleModZeroEquiv R).toLinearMap.comp (W₁.r₀.f 0).hom)
          ((singleModZeroEquiv R).toLinearMap.comp (W₂.r₀.f 0).hom)
          ((boxDC W₁.P.complex W₂.P.complex 0).hom
            ((boxCoinvIso W₁.P.complex W₂.P.complex 1).hom z) 0)) = 0
        rw [boxDC_apply]
        dsimp only [Fin.val_zero]
        rw [pow_zero, one_smul, map_add,
          tensorProduct_map_comp_apply, tensorProduct_map_comp_apply, hr₁, hr₂,
          TensorProduct.map_zero_left, TensorProduct.map_zero_right, LinearMap.zero_apply,
          LinearMap.zero_apply, add_zero, map_zero]
      | succ j => simp }

private def boxI0Cell {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) :
    ((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R)).X 0 ⟶
      ModuleCat.of R (∀ a : Fin 1,
        ((W₁.P.complex.coinvariantsTensorObj (Rep.trivial R G R)).X a.1) ⊗[R]
          ((W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R)).X (0 - a.1))) :=
  ModuleCat.ofHom
    { toFun r a := match a with
        | ⟨0, _⟩ => (W₁.i₀.f 0).hom r ⊗ₜ[R] (W₂.i₀.f 0).hom ((singleModZeroEquiv R).symm 1)
      map_add' a b := by
        funext x
        rw [fin_zero_eq' x]
        exact (map_add (W₁.i₀.f 0).hom a b ▸ TensorProduct.add_tmul _ _ _)
      map_smul' c a := by
        funext x
        rw [fin_zero_eq' x]
        exact (map_smul (W₁.i₀.f 0).hom c a ▸ TensorProduct.smul_tmul' _ _ _) }

private def boxI0 {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) :
    (ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R) ⟶
      (boxComplex W₁.P.complex W₂.P.complex).coinvariantsTensorObj (Rep.trivial R (G × H) R) where
  f n := match n with
    | 0 => boxI0Cell W₁ W₂ ≫ (boxCoinvIso W₁.P.complex W₂.P.complex 0).inv
    | _ + 1 => 0
  comm' i j h := by
    obtain rfl : j + 1 = i := by simpa using h
    cases j with
    | zero => exact (HomologicalComplex.isZero_single_obj_X _ 0 _ 1 (by omega)).eq_of_src _ _
    | succ j => simp

/-! ### 2. Factorization of the weight-`1` projector -/

private def boxProjL {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) :
    (boxComplex W₁.P.complex W₂.P.complex).coinvariantsTensorObj (Rep.trivial R (G × H) R) ⟶
      W₁.P.complex.coinvariantsTensorObj (Rep.trivial R G R) :=
  let P₁ := W₁.P.complex
  let P₂ := W₂.P.complex
  let C₁ := P₁.coinvariantsTensorObj (Rep.trivial R G R)
  let C₂ := P₂.coinvariantsTensorObj (Rep.trivial R H R)
  let r₂₀ : C₂.X 0 →ₗ[R] R := (singleModZeroEquiv R).toLinearMap.comp (W₂.r₀.f 0).hom
  { f n := (boxCoinvIso P₁ P₂ n).hom ≫ ModuleCat.ofHom
      ((TensorProduct.rid R (C₁.X n)).toLinearMap.comp
        ((TensorProduct.map (LinearMap.id (R := R) (M := C₁.X n))
            (r₂₀.comp (modCast C₂ (Nat.sub_self n)).hom)).comp
          (LinearMap.proj (Fin.last n))))
    comm' i j h := by
      obtain rfl : j + 1 = i := by simpa using h
      rw [← Category.assoc, boxCoinvIso_d P₁ P₂ j]
      refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
      have hr₂ : r₂₀.comp (C₂.d 1 0).hom = 0 := by
        rw [LinearMap.comp_assoc, pureWeightRes_r0_comp_d1 W₂, LinearMap.comp_zero]
      have hcast1 : (modCast C₂ (Nat.sub_self j)).hom.comp
            (modCast C₂ (Nat.succ_sub_succ j j)).hom =
          (modCast C₂ (Nat.sub_self (j + 1))).hom :=
        modCast_comp C₂ (Nat.succ_sub_succ j j) (Nat.sub_self j)
      have hcast2 : (r₂₀.comp (modCast C₂ (Nat.sub_self j)).hom).comp
            (C₂.d (j + 1 - j) (j - j)).hom = 0 := by
        rw [LinearMap.comp_assoc,
          ← modCast_comp_d C₂ (show j + 1 - j = 1 by omega) (Nat.sub_self j),
          ← LinearMap.comp_assoc, hr₂, LinearMap.zero_comp]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      change (C₁.d (j + 1) j).hom ((TensorProduct.rid R (C₁.X (j + 1)))
          (TensorProduct.map LinearMap.id (r₂₀.comp (modCast C₂ (Nat.sub_self (j + 1))).hom)
            ((boxCoinvIso P₁ P₂ (j + 1)).hom z (Fin.last (j + 1))))) =
        (TensorProduct.rid R (C₁.X j))
          (TensorProduct.map LinearMap.id (r₂₀.comp (modCast C₂ (Nat.sub_self j)).hom)
            ((boxDC P₁ P₂ j).hom ((boxCoinvIso P₁ P₂ (j + 1)).hom z) (Fin.last j)))
      rw [boxDC_apply]
      dsimp only [Fin.val_last]
      rw [map_add, map_smul, tensorProduct_map_comp_apply,
        tensorProduct_map_comp_apply, hcast2, TensorProduct.map_zero_right, LinearMap.zero_apply,
        smul_zero, add_zero, LinearMap.id_comp, LinearMap.comp_assoc]
      change _ = (TensorProduct.rid R (C₁.X j))
        (TensorProduct.map (C₁.d (j + 1) j).hom
          (r₂₀.comp ((modCast C₂ (Nat.sub_self j)).hom.comp
            (modCast C₂ (Nat.succ_sub_succ j j)).hom))
          ((boxCoinvIso P₁ P₂ (j + 1)).hom z (Fin.last (j + 1))))
      rw [hcast1]
      suffices h0 : ∀ t : C₁.X (j + 1) ⊗[R] C₂.X (j + 1 - (j + 1)),
          (C₁.d (j + 1) j).hom ((TensorProduct.rid R (C₁.X (j + 1)))
            (TensorProduct.map LinearMap.id (r₂₀.comp (modCast C₂ (Nat.sub_self (j + 1))).hom) t)) =
          (TensorProduct.rid R (C₁.X j)) (TensorProduct.map (C₁.d (j + 1) j).hom
            (r₂₀.comp (modCast C₂ (Nat.sub_self (j + 1))).hom) t) from
        h0 ((boxCoinvIso P₁ P₂ (j + 1)).hom z (Fin.last (j + 1)))
      intro t
      induction t using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul x y =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul, map_smul] }

private def boxInclL {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) :
    W₁.P.complex.coinvariantsTensorObj (Rep.trivial R G R) ⟶
      (boxComplex W₁.P.complex W₂.P.complex).coinvariantsTensorObj (Rep.trivial R (G × H) R) :=
  let P₁ := W₁.P.complex
  let P₂ := W₂.P.complex
  let C₁ := P₁.coinvariantsTensorObj (Rep.trivial R G R)
  let C₂ := P₂.coinvariantsTensorObj (Rep.trivial R H R)
  let one₀ := (singleModZeroEquiv R).symm 1
  { f n := ModuleCat.ofHom
      { toFun x a := if h : a = Fin.last n then
            cast (congrArg (fun b : Fin (n + 1) ↦ C₁.X b.1 ⊗[R] C₂.X (n - b.1)) h.symm)
              (x ⊗ₜ[R] (modCast C₂ (Nat.sub_self n).symm).hom ((W₂.i₀.f 0).hom one₀))
          else 0
        map_add' x y := by
          funext a
          by_cases h : a = Fin.last n
          · subst h
            simp only [↓reduceDIte, cast_eq, Pi.add_apply]
            exact TensorProduct.add_tmul ..
          · simp [h]
        map_smul' r x := by
          funext a
          by_cases h : a = Fin.last n
          · subst h
            simp only [↓reduceDIte, cast_eq, Pi.smul_apply, RingHom.id_apply]
            exact TensorProduct.smul_tmul' ..
          · simp [h] } ≫
      (boxCoinvIso P₁ P₂ n).inv
    comm' i j h := by
      obtain rfl : j + 1 = i := by simpa using h
      rw [← cancel_mono (boxCoinvIso P₁ P₂ j).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [boxCoinvIso_d P₁ P₂ j, Iso.inv_hom_id_assoc]
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun a ↦ ?_)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      by_cases ha : a = Fin.last j
      · subst ha
        have h1 : (Fin.last j).succ = Fin.last (j + 1) := rfl
        have h2 : (Fin.last j).castSucc ≠ Fin.last (j + 1) := Fin.castSucc_ne_last _
        rw [boxDC_apply]
        simp only [ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk,
          ↓reduceDIte, cast_eq, h1, h2, map_zero, smul_zero, add_zero, TensorProduct.map_tmul]
        congr 1
        exact LinearMap.congr_fun
          (modCast_comp C₂ (Nat.sub_self (j + 1)).symm (Nat.succ_sub_succ j j)) _
      · have h1 : a.succ ≠ Fin.last (j + 1) := fun h ↦ ha (Fin.succ_injective _ h)
        have h2 : a.castSucc ≠ Fin.last (j + 1) := Fin.castSucc_ne_last _
        rw [boxDC_apply]
        simp only [ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk, ha, h1, h2, ↓reduceDIte,
          map_zero, smul_zero, add_zero] }

private def boxProjR {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) :
    (boxComplex W₁.P.complex W₂.P.complex).coinvariantsTensorObj (Rep.trivial R (G × H) R) ⟶
      W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R) :=
  let P₁ := W₁.P.complex
  let P₂ := W₂.P.complex
  let C₁ := P₁.coinvariantsTensorObj (Rep.trivial R G R)
  let C₂ := P₂.coinvariantsTensorObj (Rep.trivial R H R)
  let r₁₀ : C₁.X 0 →ₗ[R] R := (singleModZeroEquiv R).toLinearMap.comp (W₁.r₀.f 0).hom
  { f n := (boxCoinvIso P₁ P₂ n).hom ≫ ModuleCat.ofHom
      ((TensorProduct.lid R (C₂.X n)).toLinearMap.comp
        ((TensorProduct.map r₁₀ (LinearMap.id (R := R) (M := C₂.X n))).comp
          (LinearMap.proj (0 : Fin (n + 1)))))
    comm' i j h := by
      obtain rfl : j + 1 = i := by simpa using h
      rw [← Category.assoc, boxCoinvIso_d P₁ P₂ j]
      refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
      have hr₁ : r₁₀.comp (C₁.d 1 0).hom = 0 := by
        rw [LinearMap.comp_assoc, pureWeightRes_r0_comp_d1 W₁, LinearMap.comp_zero]
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      let t0 : C₁.X 0 ⊗[R] C₂.X (j + 1) := (boxCoinvIso P₁ P₂ (j + 1)).hom z 0
      let t1 : C₁.X 1 ⊗[R] C₂.X j := (boxCoinvIso P₁ P₂ (j + 1)).hom z (0 : Fin (j + 1)).succ
      change (C₂.d (j + 1) j).hom ((TensorProduct.lid R (C₂.X (j + 1)))
          (TensorProduct.map r₁₀ LinearMap.id t0)) =
        (TensorProduct.lid R (C₂.X j)) (TensorProduct.map r₁₀ LinearMap.id
          ((boxDC P₁ P₂ j).hom ((boxCoinvIso P₁ P₂ (j + 1)).hom z) 0))
      rw [boxDC_apply, show (-1 : R) ^ (0 : Fin (j + 1)).1 = 1 by simp, one_smul]
      change (C₂.d (j + 1) j).hom ((TensorProduct.lid R (C₂.X (j + 1)))
          (TensorProduct.map r₁₀ LinearMap.id t0)) =
        (TensorProduct.lid R (C₂.X j)) (TensorProduct.map r₁₀ LinearMap.id
          (TensorProduct.map (C₁.d 1 0).hom (modCast C₂ (Nat.succ_sub_succ j 0)).hom t1 +
            TensorProduct.map LinearMap.id (C₂.d (j + 1) j).hom t0))
      rw [map_add, tensorProduct_map_comp_apply, hr₁, TensorProduct.map_zero_left,
        LinearMap.zero_apply, zero_add]
      induction t0 using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul x y =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul, map_smul] }

private def boxInclRCell {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (n : ℕ) :
    (W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R)).X n ⟶
      ModuleCat.of R ((a : Fin (n + 1)) →
        ((W₁.P.complex.coinvariantsTensorObj (Rep.trivial R G R)).X a.1) ⊗[R]
          ((W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R)).X (n - a.1))) :=
  let C₁ := W₁.P.complex.coinvariantsTensorObj (Rep.trivial R G R)
  let C₂ := W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R)
  let one₀ := (singleModZeroEquiv R).symm 1
  ModuleCat.ofHom
    { toFun y a := if h : a = 0 then
          cast (congrArg (fun b : Fin (n + 1) ↦ C₁.X b.1 ⊗[R] C₂.X (n - b.1)) h.symm)
            ((W₁.i₀.f 0).hom one₀ ⊗ₜ[R] y)
        else 0
      map_add' x y := by
        funext a
        by_cases h : a = 0
        · subst h
          simp only [↓reduceDIte, cast_eq, Pi.add_apply]
          exact TensorProduct.tmul_add ..
        · simp [h]
      map_smul' r x := by
        funext a
        by_cases h : a = 0
        · subst h
          simp only [↓reduceDIte, cast_eq, Pi.smul_apply, RingHom.id_apply]
          exact ((TensorProduct.mk R (C₁.X 0) (C₂.X n)) ((W₁.i₀.f 0).hom one₀)).map_smul r x
        · simp only [h, ↓reduceDIte, Pi.smul_apply, smul_zero] }

private theorem boxInclRCell_apply_zero {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (n : ℕ)
    (y : (W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R)).X n) :
    (boxInclRCell W₁ W₂ n).hom y 0 =
      (W₁.i₀.f 0).hom ((singleModZeroEquiv R).symm 1) ⊗ₜ[R] y := by
  dsimp only [boxInclRCell, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [↓reduceDIte, cast_eq]
  rfl

private theorem boxInclRCell_apply_ne {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (n : ℕ)
    (y : (W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R)).X n)
    {a : Fin (n + 1)} (ha : a ≠ 0) :
    (boxInclRCell W₁ W₂ n).hom y a = 0 := by
  dsimp only [boxInclRCell, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [ha, ↓reduceDIte]

private def boxInclR {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) :
    W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R) ⟶
      (boxComplex W₁.P.complex W₂.P.complex).coinvariantsTensorObj (Rep.trivial R (G × H) R) :=
  let P₁ := W₁.P.complex
  let P₂ := W₂.P.complex
  let C₁ := P₁.coinvariantsTensorObj (Rep.trivial R G R)
  let C₂ := P₂.coinvariantsTensorObj (Rep.trivial R H R)
  { f n := boxInclRCell W₁ W₂ n ≫ (boxCoinvIso P₁ P₂ n).inv
    comm' i j h := by
      obtain rfl : j + 1 = i := by simpa using h
      rw [← cancel_mono (boxCoinvIso P₁ P₂ j).hom]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [boxCoinvIso_d P₁ P₂ j, Iso.inv_hom_id_assoc]
      refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ funext fun a ↦ ?_)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
      by_cases ha : a = 0
      · subst ha
        rw [boxDC_apply, show (-1 : R) ^ (0 : Fin (j + 1)).1 = 1 by simp, one_smul,
          boxInclRCell_apply_zero,
          boxInclRCell_apply_ne W₁ W₂ (j + 1) y (Fin.succ_ne_zero _),
          map_zero, zero_add]
        change _ = TensorProduct.map (LinearMap.id (R := R) (M := C₁.X 0)) (C₂.d (j + 1) j).hom
          ((boxInclRCell W₁ W₂ (j + 1)).hom y 0)
        rw [boxInclRCell_apply_zero]
        exact (TensorProduct.map_tmul (LinearMap.id (R := R) (M := C₁.X 0))
          (C₂.d (j + 1) j).hom ((W₁.i₀.f 0).hom ((singleModZeroEquiv R).symm 1)) y).symm
      · have h2 : a.castSucc ≠ 0 := fun h ↦ ha (Fin.ext (by simpa using congrArg Fin.val h))
        rw [boxDC_apply, boxInclRCell_apply_ne W₁ W₂ j _ ha,
          boxInclRCell_apply_ne W₁ W₂ (j + 1) y (Fin.succ_ne_zero _),
          boxInclRCell_apply_ne W₁ W₂ (j + 1) y h2, map_zero, map_zero, smul_zero, add_zero] }

private theorem boxProj_one_homology {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) {q : ℕ} (hq : 2 ≤ q) :
    HomologicalComplex.homologyMap (boxProj W₁ W₂ 1) q = 0 := by
  let C₁ := W₁.P.complex.coinvariantsTensorObj (Rep.trivial R G R)
  let C₂ := W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R)
  let r₁₀ : C₁.X 0 →ₗ[R] R := (singleModZeroEquiv R).toLinearMap.comp (W₁.r₀.f 0).hom
  let r₂₀ : C₂.X 0 →ₗ[R] R := (singleModZeroEquiv R).toLinearMap.comp (W₂.r₀.f 0).hom
  let one₀ := (singleModZeroEquiv R).symm 1
  have hsplit : boxProj W₁ W₂ 1 =
      boxProjL W₁ W₂ ≫ W₁.π 1 ≫ boxInclL W₁ W₂ +
        boxProjR W₁ W₂ ≫ W₂.π 1 ≫ boxInclR W₁ W₂ := by
    ext n : 1
    rw [← cancel_mono (boxCoinvIso W₁.P.complex W₂.P.complex n).hom]
    simp only [HomologicalComplex.add_f_apply, Preadditive.add_comp, HomologicalComplex.comp_f,
      boxProj, boxInclL, boxInclR, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ funext fun a ↦ ?_)
    simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      Pi.add_apply]
    rw [boxProjCell_apply, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      Nat.sub_zero, Nat.sub_self]
    have hL_eq : (if h : a = Fin.last n then
          cast (congrArg (fun b : Fin (n + 1) ↦ C₁.X b.1 ⊗[R] C₂.X (n - b.1)) h.symm)
            (((W₁.π 1).f n).hom ((TensorProduct.rid R (C₁.X n))
              (TensorProduct.map LinearMap.id (r₂₀.comp (modCast C₂ (Nat.sub_self n)).hom)
                ((boxCoinvIso W₁.P.complex W₂.P.complex n).hom z (Fin.last n)))) ⊗ₜ[R]
                (modCast C₂ (Nat.sub_self n).symm).hom ((W₂.i₀.f 0).hom one₀)) else 0) =
        TensorProduct.map ((W₁.π 1).f a.1).hom ((W₂.π 0).f (n - a.1)).hom
          ((boxCoinvIso W₁.P.complex W₂.P.complex n).hom z a) := by
      by_cases ha : a = Fin.last n
      · subst ha
        simp only [↓reduceDIte, cast_eq, Fin.val_last]
        have hπ0 : ((W₂.π 0).f (n - n)).hom =
            (modCast C₂ (Nat.sub_self n).symm).hom.comp
              (((W₂.i₀.f 0).hom.comp (W₂.r₀.f 0).hom).comp
                (modCast C₂ (Nat.sub_self n)).hom) := by
          have h1 := modCast_comp_chainMap (W₂.π 0) (Nat.sub_self n)
          have h0 : ((W₂.π 0).f 0).hom = (W₂.i₀.f 0).hom.comp (W₂.r₀.f 0).hom := by
            rw [← W₂.r₀_comp_i₀, HomologicalComplex.comp_f, ModuleCat.hom_comp]
          apply LinearMap.ext
          intro y
          have hcomp' : (modCast C₂ (Nat.sub_self n).symm).hom
              ((modCast C₂ (Nat.sub_self n)).hom (((W₂.π 0).f (n - n)).hom y)) =
              ((W₂.π 0).f (n - n)).hom y := by
            change ((modCast C₂ (Nat.sub_self n).symm).hom.comp
              (modCast C₂ (Nat.sub_self n)).hom) _ = _
            rw [modCast_comp, modCast_refl]
            rfl
          rw [← hcomp']
          have hy := LinearMap.congr_fun h1 y
          simp only [LinearMap.comp_apply] at hy ⊢
          rw [← hy, h0]
          rfl
        rw [hπ0]
        suffices h0 : ∀ t : C₁.X n ⊗[R] C₂.X (n - n),
            ((W₁.π 1).f n).hom ((TensorProduct.rid R (C₁.X n))
                (TensorProduct.map LinearMap.id
                  (r₂₀.comp (modCast C₂ (Nat.sub_self n)).hom) t)) ⊗ₜ[R]
              (modCast C₂ (Nat.sub_self n).symm).hom ((W₂.i₀.f 0).hom one₀) =
            TensorProduct.map ((W₁.π 1).f n).hom
              ((modCast C₂ (Nat.sub_self n).symm).hom.comp
                (((W₂.i₀.f 0).hom.comp (W₂.r₀.f 0).hom).comp
                  (modCast C₂ (Nat.sub_self n)).hom)) t from
          h0 ((boxCoinvIso W₁.P.complex W₂.P.complex n).hom z (Fin.last n))
        intro t
        induction t using TensorProduct.inductionOn with
        | add u v hu hv =>
          rw [map_add, map_add, map_add, map_add, TensorProduct.add_tmul, hu, hv]
        | tmul x y =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul,
            LinearMap.comp_apply, map_smul, TensorProduct.smul_tmul, r₂₀, one₀,
            LinearEquiv.coe_coe]
          rw [← map_smul (modCast C₂ (Nat.sub_self n).symm).hom, ← map_smul (W₂.i₀.f 0).hom,
            ← map_smul (singleModZeroEquiv R).symm, smul_eq_mul, mul_one,
            LinearEquiv.symm_apply_apply]
      · simp only [ha, ↓reduceDIte]
        have hlt : a.1 < n :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 a.2) (fun h ↦ ha (Fin.ext h))
        have h2 : (W₂.π 0).f (n - a.1) = 0 := by
          rw [← W₂.r₀_comp_i₀, HomologicalComplex.comp_f]
          have hz : IsZero (((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R)).X
              (n - a.1)) := HomologicalComplex.isZero_single_obj_X _ 0 _ _ (by omega)
          rw [hz.eq_of_tgt (W₂.r₀.f (n - a.1)) 0, zero_comp]
        rw [h2, ModuleCat.hom_zero, TensorProduct.map_zero_right, LinearMap.zero_apply]
    have hR_eq : (if h : a = 0 then
          cast (congrArg (fun b : Fin (n + 1) ↦ C₁.X b.1 ⊗[R] C₂.X (n - b.1)) h.symm)
            ((W₁.i₀.f 0).hom one₀ ⊗ₜ[R] ((W₂.π 1).f n).hom ((TensorProduct.lid R (C₂.X n))
              (TensorProduct.map r₁₀ LinearMap.id
                ((boxCoinvIso W₁.P.complex W₂.P.complex n).hom z 0)))) else 0) =
        TensorProduct.map ((W₁.π 0).f a.1).hom ((W₂.π 1).f (n - a.1)).hom
          ((boxCoinvIso W₁.P.complex W₂.P.complex n).hom z a) := by
      by_cases ha : a = 0
      · subst ha
        simp only [↓reduceDIte, Fin.val_zero, Nat.sub_zero, ← W₁.r₀_comp_i₀,
          HomologicalComplex.comp_f, ModuleCat.hom_comp]
        suffices h0 : ∀ t : C₁.X 0 ⊗[R] C₂.X n,
            (W₁.i₀.f 0).hom one₀ ⊗ₜ[R] ((W₂.π 1).f n).hom ((TensorProduct.lid R (C₂.X n))
                (TensorProduct.map r₁₀ LinearMap.id t)) =
            TensorProduct.map ((W₁.i₀.f 0).hom.comp (W₁.r₀.f 0).hom) ((W₂.π 1).f n).hom t from
          h0 ((boxCoinvIso W₁.P.complex W₂.P.complex n).hom z 0)
        intro t
        induction t using TensorProduct.inductionOn with
        | add u v hu hv =>
          rw [map_add, map_add, map_add, map_add, TensorProduct.tmul_add, hu, hv]
        | tmul x y =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
            LinearMap.comp_apply, map_smul, ← TensorProduct.smul_tmul, r₁₀, one₀,
            LinearEquiv.coe_coe]
          rw [← map_smul (W₁.i₀.f 0).hom, ← map_smul (singleModZeroEquiv R).symm, smul_eq_mul,
            mul_one, LinearEquiv.symm_apply_apply]
      · simp only [ha, ↓reduceDIte]
        have hne : a.1 ≠ 0 := fun h ↦ ha (Fin.ext h)
        have h1 : (W₁.π 0).f a.1 = 0 := by
          rw [← W₁.r₀_comp_i₀, HomologicalComplex.comp_f]
          have hz : IsZero (((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R)).X
              a.1) := HomologicalComplex.isZero_single_obj_X _ 0 _ _ hne
          rw [hz.eq_of_tgt (W₁.r₀.f a.1) 0, zero_comp]
        rw [h1, ModuleCat.hom_zero, TensorProduct.map_zero_left, LinearMap.zero_apply]
    dsimp only [boxInclRCell, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
    exact (add_comm _ _).trans (congrArg₂ (· + ·) hL_eq.symm hR_eq.symm)
  rw [hsplit, HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.homologyMap_comp, W₁.π_one_homology q hq, W₂.π_one_homology q hq]
  simp

/-! ### 3. Projector identities -/

private theorem boxProj_sum {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (n : ℕ) :
    ∑ w ∈ Finset.range (n + 1), (boxProj W₁ W₂ w).f n = 𝟙 _ := by
  let C₁ := W₁.P.complex.coinvariantsTensorObj (Rep.trivial R G R)
  let C₂ := W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R)
  rw [← cancel_mono (boxCoinvIso W₁.P.complex W₂.P.complex n).hom]
  refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ funext fun a ↦ ?_)
  simp only [Preadditive.sum_comp, boxProj, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.id_comp, ModuleCat.hom_sum, LinearMap.sum_apply, Finset.sum_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  change ∑ w ∈ Finset.range (n + 1),
      (boxProjCell W₁ W₂ w n).hom ((boxCoinvIso W₁.P.complex W₂.P.complex n).hom z) a = _
  dsimp only [boxProjCell, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
  have hsum : ∀ t : C₁.X a.1 ⊗[R] C₂.X (n - a.1),
      ∑ w ∈ Finset.range (n + 1), ∑ u ∈ Finset.range (w + 1),
        TensorProduct.map ((W₁.π u).f a.1).hom ((W₂.π (w - u)).f (n - a.1)).hom t = t :=
    fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
    | tmul x y =>
      have hx : ∑ u ∈ Finset.range (a.1 + 1), ((W₁.π u).f a.1).hom x = x := by
        have := congrArg (fun f : C₁.X a.1 ⟶ C₁.X a.1 ↦ f.hom x) (W₁.π_sum a.1)
        simp only [ModuleCat.hom_sum, LinearMap.sum_apply] at this
        exact this.trans rfl
      have hy : ∑ v ∈ Finset.range (n - a.1 + 1), ((W₂.π v).f (n - a.1)).hom y = y := by
        have := congrArg (fun f : C₂.X (n - a.1) ⟶ C₂.X (n - a.1) ↦ f.hom y)
          (W₂.π_sum (n - a.1))
        simp only [ModuleCat.hom_sum, LinearMap.sum_apply] at this
        exact this.trans rfl
      conv_rhs => rw [← hx, ← hy, TensorProduct.sum_tmul]
      simp only [TensorProduct.tmul_sum, TensorProduct.map_tmul]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij_ne_zero (fun p _ _ ↦ ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨w, u⟩ hp hne
        simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
        refine ⟨?_, ?_⟩
        · by_contra hge
          exact hne (by
            rw [W₁.π_eq_zero_of_lt u a.1 (by omega)]
            simp)
        · by_contra hge
          exact hne (by
            rw [W₂.π_eq_zero_of_lt (w - u) (n - a.1) (by omega)]
            simp)
      · rintro ⟨w₁, u₁⟩ hp₁ _ ⟨w₂, u₂⟩ hp₂ _ heq
        simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
        obtain ⟨rfl, hsub⟩ : u₁ = u₂ ∧ w₁ - u₁ = w₂ - u₂ := by simpa using heq
        congr 1
        omega
      · rintro ⟨u, v⟩ hp hne
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        refine ⟨⟨u + v, u⟩, by
            simp only [Finset.mem_sigma, Finset.mem_range]
            omega,
          by simpa [Nat.add_sub_cancel_left] using hne,
          Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left u v))⟩
      · intro _ _ _
        rfl
  exact hsum ((boxCoinvIso W₁.P.complex W₂.P.complex n).hom z a)

private theorem boxProj_mul {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (u v : ℕ) :
    boxProj W₁ W₂ u ≫ boxProj W₁ W₂ v = if u = v then boxProj W₁ W₂ u else 0 := by
  let C₁ := W₁.P.complex.coinvariantsTensorObj (Rep.trivial R G R)
  let C₂ := W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R)
  ext n : 1
  rw [← cancel_mono (boxCoinvIso W₁.P.complex W₂.P.complex n).hom]
  have hmul : ∀ (a : Fin (n + 1)) (t : C₁.X a.1 ⊗[R] C₂.X (n - a.1)),
      ∑ v₁ ∈ Finset.range (v + 1), TensorProduct.map ((W₁.π v₁).f a.1).hom
          ((W₂.π (v - v₁)).f (n - a.1)).hom
          (∑ u₁ ∈ Finset.range (u + 1), TensorProduct.map ((W₁.π u₁).f a.1).hom
            ((W₂.π (u - u₁)).f (n - a.1)).hom t) =
        if u = v then ∑ u₁ ∈ Finset.range (u + 1), TensorProduct.map ((W₁.π u₁).f a.1).hom
          ((W₂.π (u - u₁)).f (n - a.1)).hom t else 0 := fun a t ↦ by
    simp only [map_sum, tensorProduct_map_comp_apply]
    have hstep : ∀ v₁ u₁,
        TensorProduct.map (((W₁.π v₁).f a.1).hom.comp ((W₁.π u₁).f a.1).hom)
          (((W₂.π (v - v₁)).f (n - a.1)).hom.comp ((W₂.π (u - u₁)).f (n - a.1)).hom) t =
        if u₁ = v₁ ∧ u - u₁ = v - v₁ then
          TensorProduct.map ((W₁.π u₁).f a.1).hom ((W₂.π (u - u₁)).f (n - a.1)).hom t
        else 0 := fun v₁ u₁ ↦ by
      have h1 := congrArg (fun φ : C₁ ⟶ C₁ ↦ (φ.f a.1).hom) (W₁.π_mul u₁ v₁)
      have h2 := congrArg (fun φ : C₂ ⟶ C₂ ↦ (φ.f (n - a.1)).hom)
        (W₂.π_mul (u - u₁) (v - v₁))
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp] at h1 h2
      by_cases h1e : u₁ = v₁
      · subst h1e
        simp only [↓reduceIte] at h1
        by_cases h2e : u - u₁ = v - u₁
        · simp only [h2e, ↓reduceIte, true_and] at h2 ⊢
          rw [h1, h2]
        · simp only [h2e, ↓reduceIte, and_false, HomologicalComplex.zero_f_apply,
            ModuleCat.hom_zero] at h2 ⊢
          rw [h2, TensorProduct.map_zero_right, LinearMap.zero_apply]
      · simp only [h1e, ↓reduceIte, false_and, HomologicalComplex.zero_f_apply,
          ModuleCat.hom_zero] at h1 ⊢
        rw [h1, TensorProduct.map_zero_left, LinearMap.zero_apply]
    simp_rw [hstep]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun u₁ hu₁ ↦ ?_
      rw [Finset.sum_eq_single u₁]
      · simp
      · intro u₂ _ hne
        exact ite_eq_right fun h ↦ absurd h.1 hne
      · intro h
        exact absurd hu₁ h
    · simp only [huv, ↓reduceIte]
      refine Finset.sum_eq_zero fun v₁ hv₁ ↦ Finset.sum_eq_zero fun u₁ hu₁ ↦ ?_
      have hv₁' : v₁ ≤ v := Nat.lt_succ_iff.1 (Finset.mem_range.1 hv₁)
      have hu₁' : u₁ ≤ u := Nat.lt_succ_iff.1 (Finset.mem_range.1 hu₁)
      exact ite_eq_right fun ⟨_, _⟩ ↦ absurd (by omega) huv
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, HomologicalComplex.comp_f, boxProj, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ funext fun a ↦ ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [boxProjCell_apply, boxProjCell_apply]
    have h0 := hmul a ((boxCoinvIso W₁.P.complex W₂.P.complex n).hom z a)
    simp only [↓reduceIte] at h0
    exact h0
  · simp only [huv, ↓reduceIte, HomologicalComplex.comp_f, HomologicalComplex.zero_f_apply,
      zero_comp, boxProj, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ funext fun a ↦ ?_)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
    rw [boxProjCell_apply, boxProjCell_apply]
    exact (hmul a ((boxCoinvIso W₁.P.complex W₂.P.complex n).hom z a)).trans
      (by
        simp [huv]
        rfl)

private theorem boxProj_zpow {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) (k : ℤ) (n : ℕ) :
    (MonoidHom.coinvariantsTensorChainMap (zpowGroupHom (G × H) k)
        (trivialResHom R (zpowGroupHom (G × H) k)) (boxZpowLift W₁ W₂ k)).f n =
      ∑ w ∈ Finset.range (n + 1), (k : R) ^ w • (boxProj W₁ W₂ w).f n := by
  let C₁ := W₁.P.complex.coinvariantsTensorObj (Rep.trivial R G R)
  let C₂ := W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R)
  rw [← cancel_mono (boxCoinvIso W₁.P.complex W₂.P.complex n).hom, Preadditive.sum_comp]
  simp only [Linear.smul_comp, boxProj, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine Rep.coinvariantsTensor_hom_ext (LinearMap.ext₂ fun r
    (f : ((boxComplex W₁.P.complex W₂.P.complex).X n).V) ↦ ?_)
  let f' : (boxObj W₁.P.complex W₂.P.complex n).V := f
  let g : (boxObj W₁.P.complex W₂.P.complex n).V := ((boxZpowLift W₁ W₂ k).f n).hom f
  simp only [LinearMap.compr₂_apply, ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
    LinearMap.sum_apply, ModuleCat.hom_smul, LinearMap.smul_apply]
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply]
  change (boxCoinvIso W₁.P.complex W₂.P.complex n).hom.hom
      ((((zpowGroupHom (G × H) k).coinvariantsTensorChainMap
          (trivialResHom R (zpowGroupHom (G × H) k)) (boxZpowLift W₁ W₂ k)).f n).hom
        (Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R)
          ((boxComplex W₁.P.complex W₂.P.complex).X n) r f)) a =
    ∑ w ∈ Finset.range (n + 1), (k : R) ^ w • (boxProjCell W₁ W₂ w n).hom
      ((boxCoinvIso W₁.P.complex W₂.P.complex n).hom.hom
        (Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R)
          (boxObj W₁.P.complex W₂.P.complex n) r f')) a
  rw [MonoidHom.coinvariantsTensorChainMap_f_mk, trivialResHom_apply]
  change (boxCoinvIso W₁.P.complex W₂.P.complex n).hom.hom
      (Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R)
        (boxObj W₁.P.complex W₂.P.complex n) r g) a = _
  rw [boxCoinvIso_hom_mk]
  have hga : g a = TensorProduct.map ((W₁.α k).f a.1).hom.toLinearMap
      ((W₂.α k).f (n - a.1)).hom.toLinearMap (f' a) :=
    boxZpowLift_f_apply W₁ W₂ k n f a
  rw [hga]
  dsimp only [boxProjCell, ModuleCat.hom_ofHom, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.smul_sum]
  have hmk : (boxCoinvIso W₁.P.complex W₂.P.complex n).hom.hom
        (Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R)
          (boxObj W₁.P.complex W₂.P.complex n) r f') a =
      (coinvariantsExtTensorEquiv (W₁.P.complex.X a.1) (W₂.P.complex.X (n - a.1))).hom.hom
        (Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R)
          (extTensorRep (W₁.P.complex.X a.1) (W₂.P.complex.X (n - a.1))) r (f' a)) :=
    boxCoinvIso_hom_mk W₁.P.complex W₂.P.complex n r f' a
  have hrhs : ∑ w ∈ Finset.range (n + 1), ∑ u ∈ Finset.range (w + 1), (k : R) ^ w •
        TensorProduct.map ((W₁.π u).f a.1).hom ((W₂.π (w - u)).f (n - a.1)).hom
          ((boxCoinvIso W₁.P.complex W₂.P.complex n).hom.hom
            (Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R)
              (boxObj W₁.P.complex W₂.P.complex n) r f') a) =
      ∑ w ∈ Finset.range (n + 1), ∑ u ∈ Finset.range (w + 1), (k : R) ^ w •
        TensorProduct.map ((W₁.π u).f a.1).hom ((W₂.π (w - u)).f (n - a.1)).hom
          ((coinvariantsExtTensorEquiv (W₁.P.complex.X a.1) (W₂.P.complex.X (n - a.1))).hom.hom
            (Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R)
              (extTensorRep (W₁.P.complex.X a.1) (W₂.P.complex.X (n - a.1))) r (f' a))) := by
    refine Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    exact congrArg (fun v ↦ (k : R) ^ w •
      TensorProduct.map ((W₁.π u).f a.1).hom ((W₂.π (w - u)).f (n - a.1)).hom v) hmk
  rw [hrhs]
  have hcell : ∀ t : (W₁.P.complex.X a.1).V ⊗[R] (W₂.P.complex.X (n - a.1)).V,
      (coinvariantsExtTensorEquiv (W₁.P.complex.X a.1) (W₂.P.complex.X (n - a.1))).hom.hom
          (Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R)
            (extTensorRep (W₁.P.complex.X a.1) (W₂.P.complex.X (n - a.1))) r
            (TensorProduct.map ((W₁.α k).f a.1).hom.toLinearMap
              ((W₂.α k).f (n - a.1)).hom.toLinearMap t)) =
        ∑ w ∈ Finset.range (n + 1), ∑ u ∈ Finset.range (w + 1), (k : R) ^ w •
          TensorProduct.map ((W₁.π u).f a.1).hom ((W₂.π (w - u)).f (n - a.1)).hom
            ((coinvariantsExtTensorEquiv (W₁.P.complex.X a.1) (W₂.P.complex.X (n - a.1))).hom.hom
              (Rep.coinvariantsTensorMk (Rep.trivial R (G × H) R)
                (extTensorRep (W₁.P.complex.X a.1) (W₂.P.complex.X (n - a.1))) r t)) := fun t ↦ by
    induction t using TensorProduct.inductionOn with
    | add u v hu hv =>
      simp only [map_add, Finset.sum_add_distrib, smul_add, hu, hv]
    | tmul x y =>
      rw [TensorProduct.map_tmul, coinvariantsExtTensorEquiv_hom_mk,
        coinvariantsExtTensorEquiv_hom_mk]
      have h1 : Rep.coinvariantsTensorMk (Rep.trivial R G R) (W₁.P.complex.X a.1) r
            (((W₁.α k).f a.1).hom x) =
          ∑ u ∈ Finset.range (a.1 + 1), (k : R) ^ u •
            ((W₁.π u).f a.1).hom
              (Rep.coinvariantsTensorMk (Rep.trivial R G R) (W₁.P.complex.X a.1) r x) := by
        have hz := congrArg (fun φ : C₁.X a.1 ⟶ C₁.X a.1 ↦
          φ.hom (Rep.coinvariantsTensorMk (Rep.trivial R G R) (W₁.P.complex.X a.1) r x))
            (W₁.π_zpow k a.1)
        rw [MonoidHom.coinvariantsTensorChainMap_f_mk, trivialResHom_apply] at hz
        simpa [ModuleCat.hom_sum, ModuleCat.hom_smul] using hz
      have h2 : Rep.coinvariantsTensorMk (Rep.trivial R H R) (W₂.P.complex.X (n - a.1)) 1
            (((W₂.α k).f (n - a.1)).hom y) =
          ∑ v ∈ Finset.range (n - a.1 + 1), (k : R) ^ v •
            ((W₂.π v).f (n - a.1)).hom
              (Rep.coinvariantsTensorMk (Rep.trivial R H R) (W₂.P.complex.X (n - a.1)) 1 y) := by
        have hz := congrArg (fun φ : C₂.X (n - a.1) ⟶ C₂.X (n - a.1) ↦
          φ.hom (Rep.coinvariantsTensorMk (Rep.trivial R H R) (W₂.P.complex.X (n - a.1)) 1 y))
            (W₂.π_zpow k (n - a.1))
        rw [MonoidHom.coinvariantsTensorChainMap_f_mk, trivialResHom_apply] at hz
        simpa [ModuleCat.hom_sum, ModuleCat.hom_smul] using hz
      change Rep.coinvariantsTensorMk (Rep.trivial R G R) (W₁.P.complex.X a.1) r
          (((W₁.α k).f a.1).hom x) ⊗ₜ[R]
        Rep.coinvariantsTensorMk (Rep.trivial R H R) (W₂.P.complex.X (n - a.1)) 1
          (((W₂.α k).f (n - a.1)).hom y) = _
      rw [h1, h2, TensorProduct.sum_tmul]
      simp only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
        smul_smul, ← pow_add, TensorProduct.map_tmul]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij_ne_zero (fun p _ _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨u, v⟩ hp _
        simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
        omega
      · rintro ⟨u₁, v₁⟩ _ _ ⟨u₂, v₂⟩ _ _ heq
        obtain ⟨hadd, rfl⟩ : u₁ + v₁ = u₂ + v₂ ∧ u₁ = u₂ := by simpa using heq
        congr 1
        omega
      · rintro ⟨w, u⟩ hp hne
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        refine ⟨⟨u, w - u⟩, ?_, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]
          refine ⟨?_, ?_⟩
          · by_contra hge
            exact hne (by
              dsimp only
              rw [W₁.π_eq_zero_of_lt u a.1 (by omega), ModuleCat.hom_zero, LinearMap.zero_apply,
                TensorProduct.zero_tmul, smul_zero])
          · by_contra hge
            exact hne (by
              dsimp only
              rw [W₂.π_eq_zero_of_lt (w - u) (n - a.1) (by omega), ModuleCat.hom_zero,
                LinearMap.zero_apply, TensorProduct.tmul_zero, smul_zero])
        · intro hz
          apply hne
          dsimp only at hz
          rw [show w - u + u = w by omega] at hz
          exact hz
        · exact Sigma.ext (by
            dsimp
            omega) (heq_of_eq rfl)
      · rintro ⟨u, v⟩ _ _
        simp only [Nat.add_sub_cancel_left, add_comm v u]
  exact hcell (f a)

private theorem boxR0_comp_boxI0 {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) :
    boxR0 W₁ W₂ ≫ boxI0 W₁ W₂ = boxProj W₁ W₂ 0 := by
  let C₁ := W₁.P.complex.coinvariantsTensorObj (Rep.trivial R G R)
  let C₂ := W₂.P.complex.coinvariantsTensorObj (Rep.trivial R H R)
  ext n : 1
  cases n with
  | zero =>
    rw [← cancel_mono (boxCoinvIso W₁.P.complex W₂.P.complex 0).hom, HomologicalComplex.comp_f]
    have hI0 : (boxI0 W₁ W₂).f 0 ≫ (boxCoinvIso W₁.P.complex W₂.P.complex 0).hom =
        boxI0Cell W₁ W₂ := by
      change (boxI0Cell W₁ W₂ ≫ (boxCoinvIso W₁.P.complex W₂.P.complex 0).inv) ≫
        (boxCoinvIso W₁.P.complex W₂.P.complex 0).hom = boxI0Cell W₁ W₂
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [Category.assoc, hI0]
    dsimp only [boxProj]
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ funext fun a ↦ ?_)
    rw [fin_zero_eq' a]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [boxProjCell_apply, Finset.range_one, Finset.sum_singleton]
    let t : C₁.X 0 ⊗[R] C₂.X 0 := (boxCoinvIso W₁.P.complex W₂.P.complex 0).hom z 0
    change (W₁.i₀.f 0).hom ((singleModZeroEquiv R).symm
        ((TensorProduct.lid R R) (TensorProduct.map
          ((singleModZeroEquiv R).toLinearMap.comp (W₁.r₀.f 0).hom)
          ((singleModZeroEquiv R).toLinearMap.comp (W₂.r₀.f 0).hom) t))) ⊗ₜ[R]
        (W₂.i₀.f 0).hom ((singleModZeroEquiv R).symm 1) =
      TensorProduct.map ((W₁.π 0).f 0).hom ((W₂.π 0).f 0).hom t
    rw [← W₁.r₀_comp_i₀, ← W₂.r₀_comp_i₀]
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp]
    induction t using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, TensorProduct.add_tmul, hu, hv]
    | tmul x y =>
      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, TensorProduct.lid_tmul,
        LinearEquiv.coe_coe, smul_eq_mul]
      rw [show singleModZeroEquiv R ((W₁.r₀.f 0).hom x) *
            singleModZeroEquiv R ((W₂.r₀.f 0).hom y) =
          singleModZeroEquiv R ((W₂.r₀.f 0).hom y) •
            singleModZeroEquiv R ((W₁.r₀.f 0).hom x) by simp [mul_comm],
        map_smul, map_smul, TensorProduct.smul_tmul, ← map_smul, ← map_smul, smul_eq_mul,
        mul_one, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  | succ n =>
    rw [← cancel_mono (boxCoinvIso W₁.P.complex W₂.P.complex (n + 1)).hom]
    refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ funext fun a ↦ ?_)
    simp only [HomologicalComplex.comp_f, boxR0, boxI0, zero_comp, ModuleCat.hom_zero,
      LinearMap.zero_apply, boxProj, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [boxProjCell_apply, Finset.range_one, Finset.sum_singleton, Nat.sub_zero]
    change 0 = TensorProduct.map ((W₁.π 0).f a.1).hom ((W₂.π 0).f (n + 1 - a.1)).hom _
    by_cases ha : a.1 = 0
    · have h2 : (W₂.π 0).f (n + 1 - a.1) = 0 := by
        rw [← W₂.r₀_comp_i₀, HomologicalComplex.comp_f]
        have hz : IsZero (((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R)).X
            (n + 1 - a.1)) := HomologicalComplex.isZero_single_obj_X _ 0 _ _ (by omega)
        rw [hz.eq_of_tgt (W₂.r₀.f (n + 1 - a.1)) 0, zero_comp]
      rw [h2, ModuleCat.hom_zero, TensorProduct.map_zero_right, LinearMap.zero_apply]
    · have h1 : (W₁.π 0).f a.1 = 0 := by
        rw [← W₁.r₀_comp_i₀, HomologicalComplex.comp_f]
        have hz : IsZero (((ChainComplex.single₀ (ModuleCat.{u} R)).obj (ModuleCat.of R R)).X
            a.1) := HomologicalComplex.isZero_single_obj_X _ 0 _ _ (by omega)
        rw [hz.eq_of_tgt (W₁.r₀.f a.1) 0, zero_comp]
      rw [h1, ModuleCat.hom_zero, TensorProduct.map_zero_left, LinearMap.zero_apply]

/-! ### 4. Main construction: `pureWeightResProd` -/

/-- Box tensor product of two `PureWeightRes` instances, preserving `IsPureDeg`. -/
def pureWeightResProd {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    (W₁ : PureWeightRes R G) (W₂ : PureWeightRes R H) : PureWeightRes R (G × H) :=
  { P :=
      { complex := boxComplex W₁.P.complex W₂.P.complex
        projective n := Projective.of_iso (boxFreeIso W₁ W₂ n).symm inferInstance
        π := boxAug W₁ W₂
        quasiIso := quasiIso_of_contractingHomotopy (boxComplex W₁.P.complex W₂.P.complex)
          (boxAug W₁ W₂) (boxContractionS W₁ W₂) (boxContractionH W₁ W₂)
          (boxAug_boxContractionS W₁ W₂) (box_dh_zero W₁ W₂) (box_dh_succ W₁ W₂) }
    idx := boxIdx W₁ W₂
    fintypeIdx := boxFintypeIdx W₁ W₂
    freeIso := boxFreeIso W₁ W₂
    s := boxContractionS W₁ W₂
    h := boxContractionH W₁ W₂
    ε_s := boxAug_boxContractionS W₁ W₂
    dh_zero := box_dh_zero W₁ W₂
    dh_succ := box_dh_succ W₁ W₂
    α := boxZpowLift W₁ W₂
    α_zero := boxZpowLift_aug W₁ W₂
    π := boxProj W₁ W₂
    π_eq_zero_of_lt w n h := by
      rw [← cancel_mono (boxCoinvIso W₁.P.complex W₂.P.complex n).hom]
      refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ funext fun a ↦ ?_)
      simp only [boxProj, Category.assoc, Iso.inv_hom_id, Category.comp_id, zero_comp,
        ModuleCat.hom_zero, LinearMap.zero_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [boxProjCell_apply]
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have huw : u ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 hu)
      by_cases h1 : a.1 < u
      · rw [W₁.π_eq_zero_of_lt u a.1 h1, ModuleCat.hom_zero, TensorProduct.map_zero_left,
          LinearMap.zero_apply]
      · have h2 : n - a.1 < w - u := by omega
        rw [W₂.π_eq_zero_of_lt (w - u) (n - a.1) h2, ModuleCat.hom_zero,
          TensorProduct.map_zero_right, LinearMap.zero_apply]
    π_sum := boxProj_sum W₁ W₂
    π_mul := boxProj_mul W₁ W₂
    π_zpow := boxProj_zpow W₁ W₂
    r₀ := boxR0 W₁ W₂
    i₀ := boxI0 W₁ W₂
    r₀_comp_i₀ := boxR0_comp_boxI0 W₁ W₂
    π_one_homology q hq := boxProj_one_homology W₁ W₂ hq }

/-- The box tensor product of two pure-degree resolutions has pure degree. -/
theorem pureWeightResProd_isPureDeg {R G H : Type u} [CommRing R] [CommGroup G] [CommGroup H]
    {W₁ : PureWeightRes R G} {W₂ : PureWeightRes R H} (h₁ : W₁.IsPureDeg) (h₂ : W₂.IsPureDeg) :
    (pureWeightResProd W₁ W₂).IsPureDeg := by
  intro w n hwn
  change (boxProj W₁ W₂ w).f n = 0
  rw [← cancel_mono (boxCoinvIso W₁.P.complex W₂.P.complex n).hom]
  refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ funext fun a ↦ ?_)
  simp only [boxProj, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    zero_comp, ModuleCat.hom_zero, LinearMap.zero_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [boxProjCell_apply]
  refine Finset.sum_eq_zero fun u hu ↦ ?_
  have huw : u ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 hu)
  by_cases h1 : u = a.1
  · have h2 : w - u ≠ n - a.1 := by omega
    rw [h₂ (w - u) (n - a.1) h2, ModuleCat.hom_zero,
      TensorProduct.map_zero_right, LinearMap.zero_apply]
  · rw [h₁ u a.1 h1, ModuleCat.hom_zero, TensorProduct.map_zero_left,
      LinearMap.zero_apply]

end PaperLib.AlgebraicTopology.Homotopy.PostnikovHurewicz.PureWeightProduct
