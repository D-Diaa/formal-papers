/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.ElemHom
public import Mathlib.Analysis.InnerProductSpace.Dual
public import TauCeti.Analysis.Fourier.Pontryagin.Torus

import Mathlib.RingTheory.RootsOfUnity.Basic
import TauCeti.Topology.Algebra.PontryaginDual

/-!
# Pontryagin Duality for Elementary Abelian Lie Models

This module constructs the canonical topological group isomorphism
`elemPontryaginDualEquiv : PontryaginDual (Multiplicative (ElemLieModel n m r F)) ≃ₜ*
Multiplicative (ElemLieModel n r m (ElemDualFinite F))`, along with the canonical Haar
measures `elemDualHaarMeasure`, `elemMulHaarMeasure`, and `elemMulDualHaarMeasure`.

## Main declarations

- `SchwartzBruhat.ElemDualFinite`: finite discrete Pontryagin dual $\widehat{F}$.
- `SchwartzBruhat.elemDualChar`, `SchwartzBruhat.elemPontryaginDualEquiv`: explicit pairing
  characters and topological group isomorphism for the Pontryagin dual.
- `SchwartzBruhat.elemDualHaarMeasure`, `SchwartzBruhat.elemMulHaarMeasure`,
  `SchwartzBruhat.elemMulDualHaarMeasure`: normalized dual and multiplicative Haar measures.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Complex
open scoped BigOperators ENNReal NNReal Real RealInnerProductSpace

namespace SchwartzBruhat

/-- The dual finite discrete abelian group $\widehat{F}$ of a finite discrete abelian group $F$. -/
abbrev ElemDualFinite (F : Type*) [AddCommGroup F] [TopologicalSpace F] : Type _ :=
  Additive (PontryaginDual (Multiplicative F))

section

variable {n m r : ℕ} {F : Type*}
  [AddCommGroup F] [TopologicalSpace F] [DiscreteTopology F]

/-- The explicit pairing character on `Multiplicative (ElemLieModel n m r F)` indexed by
`w : ElemLieModel n r m (ElemDualFinite F)`. -/
def elemDualChar (w : ElemLieModel n r m (ElemDualFinite F)) :
    PontryaginDual (Multiplicative (ElemLieModel n m r F)) where
  toFun g :=
    let x := g.toAdd.1
    let t := g.toAdd.2.1
    let z := g.toAdd.2.2.1
    let a := g.toAdd.2.2.2
    Circle.exp (2 * π * ⟪x, w.1⟫) *
      (∏ j : Fin m, AddCircle.toCircle (t j) ^ w.2.2.1 j) *
      (∏ l : Fin r, AddCircle.toCircle (w.2.1 l) ^ z l) *
      w.2.2.2.toMul (Multiplicative.ofAdd a)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Pi.add_apply, inner_add_left,
      mul_add, Circle.exp_add, AddCircle.toCircle_add, mul_zpow, zpow_add,
      Finset.prod_mul_distrib, ofAdd_add, map_mul]
    ac_rfl
  continuous_toFun := by
    have hcontC : Continuous (AddCircle.toCircle (T := (1 : ℝ))) := by
      have heq : (AddCircle.toCircle (T := (1 : ℝ))) = AddCircle.homeomorphCircle one_ne_zero :=
        funext fun u ↦ (AddCircle.homeomorphCircle_apply one_ne_zero u).symm
      rw [heq]; exact (AddCircle.homeomorphCircle one_ne_zero).continuous
    have hx : Continuous fun g : Multiplicative (ElemLieModel n m r F) ↦
        Circle.exp (2 * π * ⟪g.toAdd.1, w.1⟫) :=
      Circle.exp.continuous.comp (continuous_const.mul
        ((continuous_fst.comp continuous_toAdd).inner continuous_const))
    have ht : Continuous fun g : Multiplicative (ElemLieModel n m r F) ↦
        ∏ j : Fin m, AddCircle.toCircle (g.toAdd.2.1 j) ^ w.2.2.1 j :=
      continuous_finsetProd _ fun j _ ↦
        (hcontC.comp ((continuous_apply j).comp
          (continuous_fst.comp (continuous_snd.comp continuous_toAdd)))).zpow _
    have hz : Continuous fun g : Multiplicative (ElemLieModel n m r F) ↦
        ∏ l : Fin r, AddCircle.toCircle (w.2.1 l) ^ g.toAdd.2.2.1 l :=
      continuous_finsetProd _ fun l _ ↦
        (continuous_of_discreteTopology (f := fun k : ℤ ↦ AddCircle.toCircle (w.2.1 l) ^ k)).comp
          ((continuous_apply l).comp (continuous_fst.comp (continuous_snd.comp
            (continuous_snd.comp continuous_toAdd))))
    have ha : Continuous fun g : Multiplicative (ElemLieModel n m r F) ↦
        w.2.2.2.toMul (Multiplicative.ofAdd g.toAdd.2.2.2) :=
      w.2.2.2.toMul.continuous.comp (continuous_ofAdd.comp
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_toAdd))))
    exact ((hx.mul ht).mul hz).mul ha

omit [DiscreteTopology F] in
theorem elemDualChar_coe_apply (w : ElemLieModel n r m (ElemDualFinite F))
    (g : ElemLieModel n m r F) :
    (elemDualChar w (Multiplicative.ofAdd g) : ℂ) =
      (Real.fourierChar ⟪g.1, w.1⟫ : ℂ) *
        UnitAddTorus.mFourier w.2.2.1 g.2.1 *
        UnitAddTorus.mFourier g.2.2.1 w.2.1 *
        (w.2.2.2.toMul (Multiplicative.ofAdd g.2.2.2) : ℂ) := by
  have h1 : (Circle.exp (2 * π * ⟪g.1, w.1⟫) : ℂ) = (Real.fourierChar ⟪g.1, w.1⟫ : ℂ) := by
    rw [Circle.coe_exp, Real.fourierChar_apply]
  have h2 : ((∏ j : Fin m, AddCircle.toCircle (g.2.1 j) ^ w.2.2.1 j : Circle) : ℂ) =
      UnitAddTorus.mFourier w.2.2.1 g.2.1 := by
    change Circle.coeHom (∏ j : Fin m, AddCircle.toCircle (g.2.1 j) ^ w.2.2.1 j) =
      ∏ j : Fin m, fourier (w.2.2.1 j) (g.2.1 j)
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [fourier_apply]
    change ((AddCircle.toCircle (g.2.1 j) ^ w.2.2.1 j : Circle) : ℂ) =
      (AddCircle.toCircle (w.2.2.1 j • g.2.1 j) : ℂ)
    rw [AddCircle.toCircle_zsmul]
  have h3 : ((∏ l : Fin r, AddCircle.toCircle (w.2.1 l) ^ g.2.2.1 l : Circle) : ℂ) =
      UnitAddTorus.mFourier g.2.2.1 w.2.1 := by
    change Circle.coeHom (∏ l : Fin r, AddCircle.toCircle (w.2.1 l) ^ g.2.2.1 l) =
      ∏ l : Fin r, fourier (g.2.2.1 l) (w.2.1 l)
    rw [map_prod]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [fourier_apply]
    change ((AddCircle.toCircle (w.2.1 l) ^ g.2.2.1 l : Circle) : ℂ) =
      (AddCircle.toCircle (g.2.2.1 l • w.2.1 l) : ℂ)
    rw [AddCircle.toCircle_zsmul]
  change ((Circle.exp (2 * π * ⟪g.1, w.1⟫) *
      (∏ j : Fin m, AddCircle.toCircle (g.2.1 j) ^ w.2.2.1 j) *
      (∏ l : Fin r, AddCircle.toCircle (w.2.1 l) ^ g.2.2.1 l) *
      w.2.2.2.toMul (Multiplicative.ofAdd g.2.2.2) : Circle) : ℂ) = _
  rw [Circle.coe_mul, Circle.coe_mul, Circle.coe_mul, h1, h2, h3]

omit [DiscreteTopology F] in
theorem elemDualChar_star_coe_apply (w : ElemLieModel n r m (ElemDualFinite F))
    (g : ElemLieModel n m r F) :
    star (elemDualChar w (Multiplicative.ofAdd g) : ℂ) =
      (Real.fourierChar (-⟪g.1, w.1⟫) : ℂ) *
        UnitAddTorus.mFourier (-w.2.2.1) g.2.1 *
        UnitAddTorus.mFourier (-g.2.2.1) w.2.1 *
        star (w.2.2.2.toMul (Multiplicative.ofAdd g.2.2.2) : ℂ) := by
  rw [elemDualChar_coe_apply, star_mul', star_mul', star_mul',
    show star (Real.fourierChar ⟪g.1, w.1⟫ : ℂ) = (Real.fourierChar (-⟪g.1, w.1⟫) : ℂ) by
      change (starRingEnd ℂ) (Real.fourierChar ⟪g.1, w.1⟫ : ℂ) = _
      rw [← Circle.coe_inv_eq_conj, Circle.coe_inj, ← AddChar.map_neg_eq_inv],
    show star (UnitAddTorus.mFourier w.2.2.1 g.2.1) = UnitAddTorus.mFourier (-w.2.2.1) g.2.1 from
      (UnitAddTorus.mFourier_neg (n := w.2.2.1) (x := g.2.1)).symm,
    show star (UnitAddTorus.mFourier g.2.2.1 w.2.1) = UnitAddTorus.mFourier (-g.2.2.1) w.2.1 from
      (UnitAddTorus.mFourier_neg (n := g.2.2.1) (x := w.2.1)).symm]

private lemma continuous_toCircle_unit : Continuous (AddCircle.toCircle (T := (1 : ℝ))) := by
  have heq : (AddCircle.toCircle (T := (1 : ℝ))) = AddCircle.homeomorphCircle one_ne_zero :=
    funext fun u ↦ (AddCircle.homeomorphCircle_apply one_ne_zero u).symm
  rw [heq]; exact (AddCircle.homeomorphCircle one_ne_zero).continuous

private lemma toCircle_homeomorphCircle_symm (z : Circle) :
    AddCircle.toCircle ((AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm z) = z := by
  have h := (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).apply_symm_apply z
  rwa [AddCircle.homeomorphCircle_apply] at h

/-- Lift of a character restricted to the `ℝ^n` factor of `ElemLieModel n m r F`. -/
def invR (ψ : PontryaginDual (Multiplicative (ElemLieModel n m r F))) :
    EuclideanSpace ℝ (Fin n) :=
  let ψR : EuclideanSpace ℝ (Fin n) →ₜ+ UnitAddCircle :=
    { toFun := fun x ↦
        (AddCircle.homeomorphCircle one_ne_zero).symm (ψ (Multiplicative.ofAdd (x, 0, 0, 0)))
      map_zero' := by
        change (AddCircle.homeomorphCircle one_ne_zero).symm
          (ψ (1 : Multiplicative (ElemLieModel n m r F))) = 0
        simp
      map_add' := fun x y ↦ by
        apply AddCircle.injective_toCircle one_ne_zero
        rw [AddCircle.toCircle_add, toCircle_homeomorphCircle_symm,
          toCircle_homeomorphCircle_symm, toCircle_homeomorphCircle_symm, ← map_mul]
        congr 1; apply Multiplicative.toAdd.injective; simp
      continuous_toFun := (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
        (ψ.continuous.comp (continuous_ofAdd.comp (continuous_id.prodMk continuous_const))) }
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (existsUnique_linear_lift_addCircle ψR).exists.choose

omit [DiscreteTopology F] in
private lemma invR_spec (ψ : PontryaginDual (Multiplicative (ElemLieModel n m r F)))
    (x : EuclideanSpace ℝ (Fin n)) :
    ψ (Multiplicative.ofAdd (x, 0, 0, 0)) = Circle.exp (2 * π * ⟪x, invR ψ⟫) := by
  let ψR : EuclideanSpace ℝ (Fin n) →ₜ+ UnitAddCircle :=
    { toFun := fun x ↦
        (AddCircle.homeomorphCircle one_ne_zero).symm (ψ (Multiplicative.ofAdd (x, 0, 0, 0)))
      map_zero' := by
        change (AddCircle.homeomorphCircle one_ne_zero).symm
          (ψ (1 : Multiplicative (ElemLieModel n m r F))) = 0
        simp
      map_add' := fun x y ↦ by
        apply AddCircle.injective_toCircle one_ne_zero
        rw [AddCircle.toCircle_add, toCircle_homeomorphCircle_symm,
          toCircle_homeomorphCircle_symm, toCircle_homeomorphCircle_symm, ← map_mul]
        congr 1; apply Multiplicative.toAdd.injective; simp
      continuous_toFun := (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
        (ψ.continuous.comp (continuous_ofAdd.comp (continuous_id.prodMk continuous_const))) }
  have hL := (existsUnique_linear_lift_addCircle ψR).exists.choose_spec x
  have htoC := congrArg AddCircle.toCircle hL
  have hsymm : AddCircle.toCircle (ψR x) = ψ (Multiplicative.ofAdd (x, 0, 0, 0)) :=
    toCircle_homeomorphCircle_symm _
  rw [hsymm, AddCircle.toCircle_apply_mk, div_one] at htoC
  rw [htoC, real_inner_comm]
  congr 2
  exact (InnerProductSpace.toDual_symm_apply (x := x)).symm

/-- Restriction of a character on `Multiplicative (ElemLieModel n m r F)` to the torus factor
`(Fin m → Circle)`. -/
def restrictTorus (ψ : PontryaginDual (Multiplicative (ElemLieModel n m r F))) :
    PontryaginDual (Fin m → Circle) where
  toFun z := ψ (Multiplicative.ofAdd
    (0, TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul z), 0, 0))
  map_one' := by
    have : TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul (1 : Fin m → Circle)) = 0 :=
      map_zero _
    rw [this]; exact map_one ψ
  map_mul' z₁ z₂ := by
    rw [← map_mul]; congr 1; apply Multiplicative.toAdd.injective
    change (0, TauCeti.unitAddTorusEquivPiCircle.symm
      (Additive.ofMul z₁ + Additive.ofMul z₂), 0, 0) = _
    rw [map_add]; simp
  continuous_toFun := ψ.continuous.comp (continuous_ofAdd.comp
    (continuous_const.prodMk ((TauCeti.unitAddTorusEquivPiCircle.symm.continuous.comp
      continuous_ofMul).prodMk continuous_const)))

omit [DiscreteTopology F] in
theorem continuous_invR :
    Continuous (invR (n := n) (m := m) (r := r) (F := F)) := by
  let invRHom : PontryaginDual (Multiplicative (ElemLieModel n m r F)) →*
      Multiplicative (EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun ψ ↦ Multiplicative.ofAdd (invR ψ)
      map_one' := by
        apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd, toAdd_one]
        apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
        ext x
        have heq : ∀ y : EuclideanSpace ℝ (Fin n),
            (⟪y, invR (1 : PontryaginDual (Multiplicative (ElemLieModel n m r F)))⟫ :
              UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := fun y ↦ by
          apply AddCircle.injective_toCircle one_ne_zero
          rw [AddCircle.toCircle_apply_mk, div_one, ← invR_spec 1 y]
          simp
        have hL := (existsUnique_linear_lift_addCircle
          (0 : EuclideanSpace ℝ (Fin n) →ₜ+ UnitAddCircle)).unique
          (y₁ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (invR (1 : PontryaginDual (Multiplicative (ElemLieModel n m r F)))))
          (y₂ := 0)
          (fun y ↦ by
            have h0 : (0 : EuclideanSpace ℝ (Fin n) →ₜ+ UnitAddCircle) y = 0 := rfl
            rw [h0, InnerProductSpace.toDual_apply_apply, real_inner_comm]
            simpa using (heq y).symm)
          (fun _ ↦ by simp)
        simpa [InnerProductSpace.toDual_apply_apply] using congrArg (fun T ↦ T x) hL
      map_mul' := fun ψ₁ ψ₂ ↦ by
        apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd, toAdd_mul]
        have heq : ∀ y : EuclideanSpace ℝ (Fin n),
            (⟪y, invR (ψ₁ * ψ₂)⟫ : UnitAddCircle) = (⟪y, invR ψ₁ + invR ψ₂⟫ : UnitAddCircle) :=
          fun y ↦ by
            apply AddCircle.injective_toCircle one_ne_zero
            rw [AddCircle.toCircle_apply_mk, AddCircle.toCircle_apply_mk]
            simp only [div_one]
            rw [inner_add_right, mul_add, Circle.exp_add, ← invR_spec ψ₁ y, ← invR_spec ψ₂ y,
              ← invR_spec (ψ₁ * ψ₂) y, PontryaginDual.mul_apply]
        have hL := (existsUnique_linear_lift_addCircle
          ({ toFun := fun y ↦ (⟪y, invR ψ₁ + invR ψ₂⟫ : UnitAddCircle)
             map_zero' := by simp
             map_add' := fun y₁ y₂ ↦ by simp [inner_add_left]
             continuous_toFun := (AddCircle.continuous_mk' (1 : ℝ)).comp
               (continuous_id.inner continuous_const) } :
            EuclideanSpace ℝ (Fin n) →ₜ+ UnitAddCircle)).unique
          (y₁ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (invR (ψ₁ * ψ₂)))
          (y₂ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (invR ψ₁ + invR ψ₂))
          (fun y ↦ by
            have h1 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
                (invR (ψ₁ * ψ₂)) y : UnitAddCircle) =
                (⟪y, invR (ψ₁ * ψ₂)⟫ : UnitAddCircle) := by
              rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
            exact (heq y).symm.trans h1.symm)
          (fun y ↦ by
            have h1 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
                (invR ψ₁ + invR ψ₂) y : UnitAddCircle) =
                (⟪y, invR ψ₁ + invR ψ₂⟫ : UnitAddCircle) := by
              rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
            exact h1.symm)
        exact (InnerProductSpace.toDual ℝ _).injective hL }
  refine continuous_toAdd.comp (continuous_of_continuousAt_one invRHom ?_)
  rw [ContinuousAt, map_one, Metric.tendsto_nhds]
  intro ε hε
  have hcoord : ∀ i : Fin n,
      ∀ᶠ ψ in 𝓝 (1 : PontryaginDual (Multiplicative (ElemLieModel n m r F))),
        |invR ψ i| < ε / (n + 1 : ℝ) := by
    intro i
    let R : ℝ := max 1 ((n + 1 : ℝ) / (4 * ε))
    let γ : ℝ → Multiplicative (ElemLieModel n m r F) := fun t ↦
      Multiplicative.ofAdd (t • EuclideanSpace.single i (1 : ℝ), 0, 0, 0)
    have hγ : Continuous γ :=
      continuous_ofAdd.comp ((continuous_id.smul continuous_const).prodMk continuous_const)
    let K : Set (Multiplicative (ElemLieModel n m r F)) := γ '' Icc 0 R
    let U : Set (PontryaginDual (Multiplicative (ElemLieModel n m r F))) :=
      {ψ | Set.MapsTo ψ K (Circle.centeredArc (π / 2))}
    have hUopen : IsOpen U :=
      isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo (isCompact_Icc.image hγ)
        (Circle.isOpen_centeredArc (π / 2)))
    have h1U : (1 : PontryaginDual _) ∈ U := fun _ _ ↦ by
      rw [PontryaginDual.one_apply, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
      simp [Real.pi_pos]
    filter_upwards [hUopen.mem_nhds h1U] with ψ hψ
    by_contra hge
    push Not at hge
    have hpos : 0 < |invR ψ i| := lt_of_lt_of_le (by positivity) hge
    let t₀ : ℝ := (4 * |invR ψ i|)⁻¹
    have ht₀_mem : t₀ ∈ Icc 0 R := by
      refine ⟨by positivity, le_trans ?_ (le_max_right _ _)⟩
      dsimp [t₀]
      rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, one_le_div (by positivity)]
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).1 hge
      nlinarith
    have hmem := hψ ⟨t₀, ht₀_mem, rfl⟩
    rw [Circle.mem_centeredArc (by linarith [Real.pi_pos])] at hmem
    have hval : ψ (γ t₀) = Circle.exp (2 * π * (t₀ * invR ψ i)) := by
      dsimp [γ]
      rw [invR_spec, inner_smul_left]
      simp [EuclideanSpace.inner_single_left]
    rw [hval] at hmem
    have harg : 2 * π * (t₀ * invR ψ i) = if 0 ≤ invR ψ i then π / 2 else -(π / 2) := by
      dsimp [t₀]
      split_ifs with hs
      · rw [abs_of_nonneg hs]
        have hne0 : invR ψ i ≠ 0 := fun h0 ↦ by simp [h0] at hpos
        field_simp [hne0]; ring
      · push Not at hs; rw [abs_of_neg hs]; field_simp [ne_of_lt hs]; ring
    rw [harg] at hmem
    split_ifs at hmem
    · rw [Circle.coe_exp, show (↑(π / 2) : ℂ) * I = (π / 2 : ℝ) * I from rfl,
        Complex.arg_exp_mul_I] at hmem
      have htoIoc : toIocMod Real.two_pi_pos (-π) (π / 2) = π / 2 :=
        (toIocMod_eq_self Real.two_pi_pos).2
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [htoIoc, abs_of_pos (by positivity)] at hmem
      linarith [Real.pi_pos]
    · rw [Circle.coe_exp, show (↑(-(π / 2)) : ℂ) * I = (-(π / 2) : ℝ) * I from rfl,
        Complex.arg_exp_mul_I] at hmem
      have htoIoc : toIocMod Real.two_pi_pos (-π) (-(π / 2)) = -(π / 2) :=
        (toIocMod_eq_self Real.two_pi_pos).2
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      rw [htoIoc, abs_neg, abs_of_pos (by positivity)] at hmem
      linarith [Real.pi_pos]
  filter_upwards [Filter.eventually_all.2 hcoord] with ψ hψ
  change dist (invR ψ) 0 < ε
  rw [dist_zero_right, EuclideanSpace.norm_eq]
  calc √(∑ i : Fin n, ‖invR ψ i‖ ^ 2)
      ≤ ∑ i : Fin n, ‖invR ψ i‖ :=
        Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
          Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _⟩
    _ ≤ ∑ _i : Fin n, (ε / (n + 1 : ℝ)) :=
        Finset.sum_le_sum fun i _ ↦ (by simpa [Real.norm_eq_abs] using (hψ i).le)
    _ = (n : ℝ) * (ε / (n + 1 : ℝ)) := by simp
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-- Forward map of `elemPontryaginDualEquiv`. -/
def elemDualFwd :
    Multiplicative (ElemLieModel n r m (ElemDualFinite F)) →ₜ*
      PontryaginDual (Multiplicative (ElemLieModel n m r F)) where
  toFun w := elemDualChar w.toAdd
  map_one' := PontryaginDual.ext fun g ↦ by
    change Circle.exp (2 * π * ⟪g.toAdd.1, 0⟫) *
      (∏ j : Fin m, AddCircle.toCircle (g.toAdd.2.1 j) ^ (0 : ℤ)) *
      (∏ l : Fin r, AddCircle.toCircle (0 : UnitAddCircle) ^ g.toAdd.2.2.1 l) *
      (1 : PontryaginDual (Multiplicative F)) (Multiplicative.ofAdd g.toAdd.2.2.2) = 1
    simp
  map_mul' w₁ w₂ := PontryaginDual.ext fun g ↦ by
    change Circle.exp (2 * π * ⟪g.toAdd.1, w₁.toAdd.1 + w₂.toAdd.1⟫) *
        (∏ j : Fin m, AddCircle.toCircle (g.toAdd.2.1 j) ^
          (w₁.toAdd.2.2.1 j + w₂.toAdd.2.2.1 j)) *
        (∏ l : Fin r, AddCircle.toCircle (w₁.toAdd.2.1 l + w₂.toAdd.2.1 l) ^
          g.toAdd.2.2.1 l) *
        (w₁.toAdd.2.2.2.toMul * w₂.toAdd.2.2.2.toMul) (Multiplicative.ofAdd g.toAdd.2.2.2) =
      (Circle.exp (2 * π * ⟪g.toAdd.1, w₁.toAdd.1⟫) *
        (∏ j : Fin m, AddCircle.toCircle (g.toAdd.2.1 j) ^ w₁.toAdd.2.2.1 j) *
        (∏ l : Fin r, AddCircle.toCircle (w₁.toAdd.2.1 l) ^ g.toAdd.2.2.1 l) *
        w₁.toAdd.2.2.2.toMul (Multiplicative.ofAdd g.toAdd.2.2.2)) *
      (Circle.exp (2 * π * ⟪g.toAdd.1, w₂.toAdd.1⟫) *
        (∏ j : Fin m, AddCircle.toCircle (g.toAdd.2.1 j) ^ w₂.toAdd.2.2.1 j) *
        (∏ l : Fin r, AddCircle.toCircle (w₂.toAdd.2.1 l) ^ g.toAdd.2.2.1 l) *
        w₂.toAdd.2.2.2.toMul (Multiplicative.ofAdd g.toAdd.2.2.2))
    simp only [inner_add_right, mul_add, Circle.exp_add, zpow_add, AddCircle.toCircle_add,
      mul_zpow, Finset.prod_mul_distrib, PontryaginDual.mul_apply]
    ac_rfl
  continuous_toFun := by
    refine ContinuousMonoidHom.continuous_of_continuous_uncurry _ ?_
    have h1 : Continuous fun p : Multiplicative (ElemLieModel n r m (ElemDualFinite F)) ×
        Multiplicative (ElemLieModel n m r F) ↦
        Circle.exp (2 * π * ⟪p.2.toAdd.1, p.1.toAdd.1⟫) :=
      Circle.exp.continuous.comp (continuous_const.mul
        ((continuous_fst.comp (continuous_toAdd.comp continuous_snd)).inner
          (continuous_fst.comp (continuous_toAdd.comp continuous_fst))))
    have h2 : Continuous fun p : Multiplicative (ElemLieModel n r m (ElemDualFinite F)) ×
        Multiplicative (ElemLieModel n m r F) ↦
        ∏ j : Fin m, AddCircle.toCircle (p.2.toAdd.2.1 j) ^ p.1.toAdd.2.2.1 j :=
      continuous_finsetProd _ fun j _ ↦ by
        have hdisc : Continuous fun p :
            Multiplicative (ElemLieModel n r m (ElemDualFinite F)) ×
              Multiplicative (ElemLieModel n m r F) ↦
            (AddCircle.toCircle (p.2.toAdd.2.1 j), p.1.toAdd.2.2.1 j) :=
          (continuous_toCircle_unit.comp
            ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp
              (continuous_toAdd.comp continuous_snd))))).prodMk
            ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp
              (continuous_snd.comp (continuous_toAdd.comp continuous_fst)))))
        exact ((continuous_prod_of_discrete_right (f := fun q : Circle × ℤ ↦ q.1 ^ q.2)).2
          fun k ↦ (continuous_zpow k : Continuous (fun z : Circle ↦ z ^ k))).comp hdisc
    have h3 : Continuous fun p : Multiplicative (ElemLieModel n r m (ElemDualFinite F)) ×
        Multiplicative (ElemLieModel n m r F) ↦
        ∏ l : Fin r, AddCircle.toCircle (p.1.toAdd.2.1 l) ^ p.2.toAdd.2.2.1 l :=
      continuous_finsetProd _ fun l _ ↦ by
        have hdisc : Continuous fun p :
            Multiplicative (ElemLieModel n r m (ElemDualFinite F)) ×
              Multiplicative (ElemLieModel n m r F) ↦
            (AddCircle.toCircle (p.1.toAdd.2.1 l), p.2.toAdd.2.2.1 l) :=
          (continuous_toCircle_unit.comp
            ((continuous_apply l).comp (continuous_fst.comp (continuous_snd.comp
              (continuous_toAdd.comp continuous_fst))))).prodMk
            ((continuous_apply l).comp (continuous_fst.comp (continuous_snd.comp
              (continuous_snd.comp (continuous_toAdd.comp continuous_snd)))))
        exact ((continuous_prod_of_discrete_right (f := fun q : Circle × ℤ ↦ q.1 ^ q.2)).2
          fun k ↦ (continuous_zpow k : Continuous (fun z : Circle ↦ z ^ k))).comp hdisc
    have h4 : Continuous fun p : Multiplicative (ElemLieModel n r m (ElemDualFinite F)) ×
        Multiplicative (ElemLieModel n m r F) ↦
        p.1.toAdd.2.2.2.toMul (Multiplicative.ofAdd p.2.toAdd.2.2.2) := by
      have hpair : Continuous fun p :
          Multiplicative (ElemLieModel n r m (ElemDualFinite F)) ×
            Multiplicative (ElemLieModel n m r F) ↦
          (p.1.toAdd.2.2.2, p.2.toAdd.2.2.2) :=
        (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
          (continuous_toAdd.comp continuous_fst)))).prodMk
          (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
            (continuous_toAdd.comp continuous_snd))))
      have hcur : Continuous
          (fun q : ElemDualFinite F × F ↦ q.1.toMul (Multiplicative.ofAdd q.2)) :=
        continuous_prod_of_discrete_right.2 fun a ↦
          (continuous_eval_const (F := Multiplicative F →ₜ* Circle)
            (Multiplicative.ofAdd a)).comp continuous_toMul
      exact hcur.comp hpair
    exact ((h1.mul h2).mul h3).mul h4

omit [DiscreteTopology F] in
private lemma elemDualChar_apply_ofAdd (w : ElemLieModel n r m (ElemDualFinite F))
    (g : ElemLieModel n m r F) :
    elemDualChar w (Multiplicative.ofAdd g) =
      Circle.exp (2 * π * ⟪g.1, w.1⟫) *
        (∏ j : Fin m, AddCircle.toCircle (g.2.1 j) ^ w.2.2.1 j) *
        (∏ l : Fin r, AddCircle.toCircle (w.2.1 l) ^ g.2.2.1 l) *
        w.2.2.2.toMul (Multiplicative.ofAdd g.2.2.2) := rfl

/-- Torus coordinate of the inverse Pontryagin duality map on `ElemLieModel n m r F`. -/
def invT (ψ : PontryaginDual (Multiplicative (ElemLieModel n m r F))) :
    UnitAddTorus (Fin r) :=
  fun l ↦ (AddCircle.homeomorphCircle one_ne_zero).symm
    (ψ (Multiplicative.ofAdd (0, 0, Pi.single l 1, 0)))

/-- Integer lattice coordinate of the inverse Pontryagin duality map on
`ElemLieModel n m r F`. -/
def invZ (ψ : PontryaginDual (Multiplicative (ElemLieModel n m r F))) : Fin m → ℤ :=
  (TauCeti.finiteProductCircleCharacters.symm (restrictTorus ψ)).toAdd

/-- Finite-group coordinate of the inverse Pontryagin duality map on `ElemLieModel n m r F`. -/
def invF (ψ : PontryaginDual (Multiplicative (ElemLieModel n m r F))) :
    ElemDualFinite F :=
  Additive.ofMul
    { toFun := fun a ↦ ψ (Multiplicative.ofAdd (0, 0, 0, a.toAdd))
      map_one' := by change ψ (1 : Multiplicative (ElemLieModel n m r F)) = 1; simp
      map_mul' := fun a₁ a₂ ↦ by
        rw [← map_mul]; congr 1; apply Multiplicative.toAdd.injective; simp
      continuous_toFun := continuous_of_discreteTopology }

/-- Underlying function of `elemPontryaginDualEquiv` mapping a character to its dual coordinates. -/
def elemDualInvFun (ψ : PontryaginDual (Multiplicative (ElemLieModel n m r F))) :
    Multiplicative (ElemLieModel n r m (ElemDualFinite F)) :=
  Multiplicative.ofAdd (invR ψ, invT ψ, invZ ψ, invF ψ)

theorem elemDualInv_rightInverse :
    Function.RightInverse (elemDualInvFun (n := n) (m := m) (r := r) (F := F)) elemDualFwd := by
  intro ψ
  apply PontryaginDual.ext
  intro g
  rcases hg_eq : g.toAdd with ⟨x, t, z, a⟩
  have hg : g = Multiplicative.ofAdd (x, 0, 0, 0) *
      Multiplicative.ofAdd (0, t, 0, 0) *
      Multiplicative.ofAdd (0, 0, z, 0) *
      Multiplicative.ofAdd (0, 0, 0, a) := by
    apply Multiplicative.toAdd.injective; simp [hg_eq]
  conv_rhs => rw [hg, map_mul, map_mul, map_mul]
  change Circle.exp (2 * π * ⟪g.toAdd.1, invR ψ⟫) *
      (∏ j : Fin m, AddCircle.toCircle (g.toAdd.2.1 j) ^ invZ ψ j) *
      (∏ l : Fin r, AddCircle.toCircle (invT ψ l) ^ g.toAdd.2.2.1 l) *
      (invF ψ).toMul (Multiplicative.ofAdd g.toAdd.2.2.2) = _
  rw [hg_eq]
  dsimp only
  have h1 : Circle.exp (2 * π * ⟪x, invR ψ⟫) = ψ (Multiplicative.ofAdd (x, 0, 0, 0)) :=
    (invR_spec ψ x).symm
  have h2 : (∏ j : Fin m, AddCircle.toCircle (t j) ^ invZ ψ j) =
      ψ (Multiplicative.ofAdd (0, t, 0, 0)) := by
    have ht := DFunLike.congr_fun
      (TauCeti.circleProductCharacter_finiteProductCircleCharacters_symm (restrictTorus ψ))
      (TauCeti.unitAddTorusEquivPiCircle t).toMul
    have hrt : restrictTorus ψ (TauCeti.unitAddTorusEquivPiCircle t).toMul =
        ψ (Multiplicative.ofAdd (0, t, 0, 0)) := by
      change ψ (Multiplicative.ofAdd
        (0, TauCeti.unitAddTorusEquivPiCircle.symm
          (Additive.ofMul (TauCeti.unitAddTorusEquivPiCircle t).toMul), 0, 0)) = _
      have hmul : Additive.ofMul (TauCeti.unitAddTorusEquivPiCircle t).toMul =
          TauCeti.unitAddTorusEquivPiCircle t := rfl
      rw [hmul, TauCeti.unitAddTorusEquivPiCircle.symm_apply_apply]
    rw [← hrt, ← ht, TauCeti.circleProductCharacter_apply]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [TauCeti.toMul_unitAddTorusEquivPiCircle_apply]
    rfl
  have h3 : (∏ l : Fin r, AddCircle.toCircle (invT ψ l) ^ z l) =
      ψ (Multiplicative.ofAdd (0, 0, z, 0)) := by
    have hz : ((0, 0, z, (0 : F)) : ElemLieModel n m r F) =
        ∑ l : Fin r, z l • ((0, 0, Pi.single l (1 : ℤ), (0 : F)) : ElemLieModel n m r F) := by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
      · simp [Prod.fst_sum]
      · simp [Prod.fst_sum, Prod.snd_sum]
      · ext l; simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    have hmul : Multiplicative.ofAdd ((0, 0, z, (0 : F)) : ElemLieModel n m r F) =
        ∏ l : Fin r,
          (Multiplicative.ofAdd ((0, 0, Pi.single l (1 : ℤ), (0 : F)) :
            ElemLieModel n m r F)) ^ z l := by
      apply Multiplicative.toAdd.injective
      simpa [toAdd_prod, toAdd_zpow] using hz
    rw [hmul, map_prod]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    rw [map_zpow]; congr 1
    exact toCircle_homeomorphCircle_symm _
  have h4 : (invF ψ).toMul (Multiplicative.ofAdd a) = ψ (Multiplicative.ofAdd (0, 0, 0, a)) := rfl
  rw [h1, h2, h3, h4]

theorem elemDualInv_leftInverse :
    Function.LeftInverse (elemDualInvFun (n := n) (m := m) (r := r) (F := F)) elemDualFwd := by
  intro w
  let ξ := w.toAdd.1
  let s := w.toAdd.2.1
  let k := w.toAdd.2.2.1
  let chiHat := w.toAdd.2.2.2
  have hw : w = Multiplicative.ofAdd (ξ, s, k, chiHat) := by
    apply Multiplicative.toAdd.injective; rfl
  rw [hw]
  apply Multiplicative.toAdd.injective
  simp only [elemDualInvFun, toAdd_ofAdd]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · have hspec := invR_spec (elemDualFwd (Multiplicative.ofAdd (ξ, s, k, chiHat)))
    have heq : ∀ x : EuclideanSpace ℝ (Fin n),
        (⟪x, invR (elemDualFwd (Multiplicative.ofAdd (ξ, s, k, chiHat)))⟫ : UnitAddCircle) =
          (⟪x, ξ⟫ : UnitAddCircle) := fun x ↦ by
      apply AddCircle.injective_toCircle one_ne_zero
      have hx := (hspec x).symm
      have hval : elemDualFwd (Multiplicative.ofAdd (ξ, s, k, chiHat))
          (Multiplicative.ofAdd (x, 0, 0, 0)) = Circle.exp (2 * π * ⟪x, ξ⟫) := by
        change elemDualChar (ξ, s, k, chiHat) (Multiplicative.ofAdd (x, 0, 0, 0)) = _
        rw [elemDualChar_apply_ofAdd]
        simp
      rw [hval] at hx
      simpa [AddCircle.toCircle_apply_mk, div_one] using hx
    have hL := (existsUnique_linear_lift_addCircle
      ({ toFun := fun x ↦ (⟪x, ξ⟫ : UnitAddCircle)
         map_zero' := by simp
         map_add' := fun x y ↦ by simp [inner_add_left]
         continuous_toFun := (AddCircle.continuous_mk' (1 : ℝ)).comp
           (continuous_id.inner continuous_const) } :
        EuclideanSpace ℝ (Fin n) →ₜ+ UnitAddCircle)).unique
      (y₁ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (invR (elemDualFwd (Multiplicative.ofAdd (ξ, s, k, chiHat)))))
      (y₂ := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ξ)
      (fun x ↦ by
        have h1 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (invR (elemDualFwd (Multiplicative.ofAdd (ξ, s, k, chiHat)))) x :
            UnitAddCircle) =
            (⟪x, invR (elemDualFwd (Multiplicative.ofAdd (ξ, s, k, chiHat)))⟫ :
              UnitAddCircle) := by
          rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
        exact (heq x).symm.trans h1.symm)
      (fun x ↦ by
        have h1 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ξ x :
            UnitAddCircle) = (⟪x, ξ⟫ : UnitAddCircle) := by
          rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
        exact h1.symm)
    exact (InnerProductSpace.toDual ℝ _).injective hL
  · ext l
    apply AddCircle.injective_toCircle one_ne_zero
    change AddCircle.toCircle ((AddCircle.homeomorphCircle one_ne_zero).symm
      (elemDualChar (ξ, s, k, chiHat)
        (Multiplicative.ofAdd (0, 0, Pi.single l (1 : ℤ), 0)))) = AddCircle.toCircle (s l)
    rw [toCircle_homeomorphCircle_symm, elemDualChar_apply_ofAdd]
    dsimp only
    have h1 : Circle.exp (2 * π * ⟪(0 : EuclideanSpace ℝ (Fin n)), ξ⟫) = 1 := by simp
    have h2 : (∏ j : Fin m, AddCircle.toCircle ((0 : UnitAddTorus (Fin m)) j) ^ k j) = 1 := by
      simp
    have h4 : chiHat.toMul (Multiplicative.ofAdd (0 : F)) = 1 := by
      change chiHat.toMul 1 = 1; exact map_one _
    have h3 : (∏ l' : Fin r, AddCircle.toCircle (s l') ^ ((Pi.single l (1 : ℤ) : Fin r → ℤ) l')) =
        AddCircle.toCircle (s l) := by
      rw [Finset.prod_eq_single l
        (fun b _ hb ↦ by rw [Pi.single_eq_of_ne (M := fun _ : Fin r ↦ ℤ) hb (1 : ℤ), zpow_zero])
        (fun h ↦ absurd (Finset.mem_univ l) h)]
      rw [Pi.single_eq_same (M := fun _ : Fin r ↦ ℤ) l (1 : ℤ), zpow_one]
    rw [h1, h2, h3, h4, one_mul, one_mul, mul_one]
  · have hrt : restrictTorus (elemDualFwd (Multiplicative.ofAdd (ξ, s, k, chiHat))) =
        TauCeti.circleProductCharacter k := by
      ext z
      have hval : restrictTorus (elemDualFwd (Multiplicative.ofAdd (ξ, s, k, chiHat))) z =
          elemDualChar (ξ, s, k, chiHat)
            (Multiplicative.ofAdd
              (0, TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul z), 0, 0)) := rfl
      have hlhs : ((restrictTorus (elemDualFwd (Multiplicative.ofAdd (ξ, s, k, chiHat))) z :
          Circle) : ℂ) =
          ((elemDualChar (ξ, s, k, chiHat) (Multiplicative.ofAdd
            (0, TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul z), 0, 0)) : Circle) : ℂ) :=
        congrArg Circle.coeHom hval
      rw [hlhs, elemDualChar_apply_ofAdd]
      dsimp only
      have h1 : Circle.exp (2 * π * ⟪(0 : EuclideanSpace ℝ (Fin n)), ξ⟫) = 1 := by simp
      have h3 : (∏ l : Fin r, AddCircle.toCircle (s l) ^ (0 : Fin r → ℤ) l) = 1 := by simp
      have h4 : chiHat.toMul (Multiplicative.ofAdd (0 : F)) = 1 := by
        change chiHat.toMul 1 = 1; exact map_one _
      rw [h1, h3, h4, one_mul, mul_one, mul_one, TauCeti.circleProductCharacter_apply]
      have hcoeL : ∀ (f : Fin m → Circle),
          ((∏ j : Fin m, f j : Circle) : ℂ) = ∏ j : Fin m, (f j : ℂ) :=
        fun f ↦ map_prod Circle.coeHom f Finset.univ
      rw [hcoeL, hcoeL]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      congr 2
      rw [TauCeti.unitAddTorusEquivPiCircle_symm_apply]
      exact toCircle_homeomorphCircle_symm (z j)
    change (TauCeti.finiteProductCircleCharacters.symm
      (restrictTorus (elemDualFwd (Multiplicative.ofAdd (ξ, s, k, chiHat))))).toAdd = k
    rw [hrt, TauCeti.finiteProductCircleCharacters_symm_circleProductCharacter]
  · apply Additive.toMul.injective
    apply PontryaginDual.ext
    intro a
    change (elemDualChar (ξ, s, k, chiHat)) (Multiplicative.ofAdd (0, 0, 0, a.toAdd)) =
      chiHat.toMul a
    rw [elemDualChar_apply_ofAdd]
    simp

omit [DiscreteTopology F] in
theorem continuous_invZ :
    Continuous (invZ (n := n) (m := m) (r := r) (F := F)) := by
  have hcont_rt : Continuous (restrictTorus (n := n) (m := m) (r := r) (F := F)) := by
    let incl : (Fin m → Circle) →ₜ* Multiplicative (ElemLieModel n m r F) :=
      { toFun := fun z ↦ Multiplicative.ofAdd
          (0, TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul z), 0, 0)
        map_one' := by
          have : TauCeti.unitAddTorusEquivPiCircle.symm (Additive.ofMul (1 : Fin m → Circle)) = 0 :=
            map_zero _
          rw [this]; rfl
        map_mul' := fun z₁ z₂ ↦ by
          apply Multiplicative.toAdd.injective
          change (0, TauCeti.unitAddTorusEquivPiCircle.symm
            (Additive.ofMul z₁ + Additive.ofMul z₂), 0, 0) = _
          rw [map_add]; simp
        continuous_toFun := continuous_ofAdd.comp
          (continuous_const.prodMk ((TauCeti.unitAddTorusEquivPiCircle.symm.continuous.comp
            continuous_ofMul).prodMk continuous_const)) }
    exact (PontryaginDual.map incl).continuous
  have hdisc_T : Continuous (fun χ : PontryaginDual (Fin m → Circle) ↦
      (TauCeti.finiteProductCircleCharacters.symm χ).toAdd) := by
    let hom : PontryaginDual (Fin m → Circle) →* Multiplicative (Fin m → ℤ) :=
      TauCeti.finiteProductCircleCharacters.symm.toMonoidHom
    refine continuous_toAdd.comp (continuous_of_continuousAt_one hom ?_)
    rw [ContinuousAt, map_one]
    intro S hS
    have h1S : (1 : Multiplicative (Fin m → ℤ)) ∈ S := mem_of_mem_nhds hS
    rw [Filter.mem_map]
    have h1 : ∀ᶠ χ in 𝓝 (1 : PontryaginDual (Fin m → Circle)), hom χ = 1 := by
      let U : Set (PontryaginDual (Fin m → Circle)) :=
        {χ | Set.MapsTo χ Set.univ (Circle.centeredArc (π / 2))}
      have hUopen : IsOpen U :=
        isOpen_induced (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ
          (Circle.isOpen_centeredArc (π / 2)))
      have h1U : (1 : PontryaginDual (Fin m → Circle)) ∈ U := fun _ _ ↦ by
        rw [PontryaginDual.one_apply, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
        simp [Real.pi_pos]
      refine Filter.mem_of_superset (hUopen.mem_nhds h1U) fun χ hχ ↦ ?_
      change TauCeti.finiteProductCircleCharacters.symm χ = 1
      apply TauCeti.finiteProductCircleCharacters.injective
      rw [map_one, TauCeti.finiteProductCircleCharacters.apply_symm_apply]
      ext z
      rw [PontryaginDual.one_apply]
      by_contra hne
      have hzpow : ∀ k : ℕ, χ (z ^ k) ∈ Circle.centeredArc (π / 2) := fun k ↦ hχ (Set.mem_univ _)
      have hnot : ∃ k : ℕ, χ z ^ k ∉ Circle.centeredArc (π / 2) := by
        have harg : Complex.arg (χ z : ℂ) ≠ 0 := by
          intro h0
          apply hne
          exact congrArg Circle.coeHom.toFun ((Circle.arg_eq_zero (z := χ z)).1 h0)
        have habs : 0 < |Complex.arg (χ z : ℂ)| := abs_pos.2 harg
        have hlepi : |Complex.arg (χ z : ℂ)| ≤ π :=
          abs_le.2 ⟨(Complex.neg_pi_lt_arg (χ z : ℂ)).le, Complex.arg_le_pi (χ z : ℂ)⟩
        obtain ⟨k, hk⟩ := exists_nat_gt ((π / 2) / |Complex.arg (χ z : ℂ)|)
        have hmem_one := hzpow 1
        rw [pow_one, Circle.mem_centeredArc (by linarith [Real.pi_pos])] at hmem_one
        have hex_m : ∃ n : ℕ, π / 2 < (n : ℝ) * |Complex.arg (χ z : ℂ)| :=
          ⟨k, (div_lt_iff₀ habs).1 hk⟩
        let m₀ := Nat.find hex_m
        have hm₀_spec : π / 2 < (m₀ : ℝ) * |Complex.arg (χ z : ℂ)| := Nat.find_spec hex_m
        have hm₀_pos : 0 < m₀ := Nat.pos_of_ne_zero fun h0 ↦ by
          rw [h0, Nat.cast_zero, zero_mul] at hm₀_spec; linarith [Real.pi_pos]
        have hm₀_prev : ((m₀ - 1 : ℕ) : ℝ) * |Complex.arg (χ z : ℂ)| ≤ π / 2 :=
          not_lt.1 (Nat.find_min _ (Nat.sub_lt hm₀_pos Nat.one_pos))
        have hm₀_cast : (m₀ : ℝ) = ((m₀ - 1 : ℕ) : ℝ) + 1 := by
          norm_cast; exact (Nat.sub_add_cancel hm₀_pos).symm
        have hm₀_lt : (m₀ : ℝ) * |Complex.arg (χ z : ℂ)| < π := by
          rw [hm₀_cast, add_mul, one_mul]
          linarith [Real.pi_pos]
        refine ⟨m₀, ?_⟩
        rw [← Circle.exp_arg (χ z), ← Circle.exp_nsmul, nsmul_eq_mul,
          Circle.mem_centeredArc (by linarith [Real.pi_pos]),
          Circle.arg_exp (by
            have : -(m₀ : ℝ) * |Complex.arg (χ z : ℂ)| ≤ (m₀ : ℝ) * Complex.arg (χ z : ℂ) := by
              nlinarith [neg_abs_le (Complex.arg (χ z : ℂ))]
            linarith) (by
            have : (m₀ : ℝ) * Complex.arg (χ z : ℂ) ≤ (m₀ : ℝ) * |Complex.arg (χ z : ℂ)| := by
              nlinarith [le_abs_self (Complex.arg (χ z : ℂ))]
            linarith), abs_mul, Nat.abs_cast]
        exact not_lt.2 hm₀_spec.le
      obtain ⟨k, hk⟩ := hnot
      have := hzpow k
      rw [map_pow] at this
      exact hk this
    exact h1.mono fun χ hχ ↦ by rw [hχ]; exact h1S
  exact hdisc_T.comp hcont_rt

/-- Canonical topological group isomorphism identifying the Pontryagin dual of
`Multiplicative (ElemLieModel n m r F)` with
`Multiplicative (ElemLieModel n r m (ElemDualFinite F))`. -/
def elemPontryaginDualEquiv :
    PontryaginDual (Multiplicative (ElemLieModel n m r F)) ≃ₜ*
      Multiplicative (ElemLieModel n r m (ElemDualFinite F)) :=
  have hinv_mul : ∀ ψ₁ ψ₂,
      (elemDualInvFun (n := n) (m := m) (r := r) (F := F)) (ψ₁ * ψ₂) =
        elemDualInvFun ψ₁ * elemDualInvFun ψ₂ := fun ψ₁ ψ₂ ↦ by
    have := elemDualInv_leftInverse (elemDualInvFun ψ₁ * elemDualInvFun ψ₂)
    rw [map_mul, elemDualInv_rightInverse ψ₁, elemDualInv_rightInverse ψ₂] at this
    exact this
  have hcont_invT : Continuous (invT (n := n) (m := m) (r := r) (F := F)) :=
    continuous_pi fun l ↦ (AddCircle.homeomorphCircle one_ne_zero).symm.continuous.comp
      (continuous_eval_const (F := Multiplicative (ElemLieModel n m r F) →ₜ* Circle) _)
  have hcont_invF : Continuous (invF (n := n) (m := m) (r := r) (F := F)) := by
    let incl : Multiplicative F →ₜ* Multiplicative (ElemLieModel n m r F) :=
      { toFun := fun a ↦ Multiplicative.ofAdd (0, 0, 0, a.toAdd)
        map_one' := rfl
        map_mul' := fun a₁ a₂ ↦ by apply Multiplicative.toAdd.injective; simp
        continuous_toFun := continuous_of_discreteTopology }
    exact continuous_ofMul.comp (PontryaginDual.map incl).continuous
  { toFun := elemDualInvFun
    invFun := elemDualFwd
    left_inv := elemDualInv_rightInverse
    right_inv := elemDualInv_leftInverse
    map_mul' := hinv_mul
    continuous_toFun := continuous_ofAdd.comp
      (continuous_invR.prodMk (hcont_invT.prodMk (continuous_invZ.prodMk hcont_invF)))
    continuous_invFun := elemDualFwd.continuous }

@[simp]
theorem elemPontryaginDualEquiv_symm_apply
    (w : Multiplicative (ElemLieModel n r m (ElemDualFinite F))) :
    (elemPontryaginDualEquiv (n := n) (m := m) (r := r) (F := F)).symm w =
      elemDualChar w.toAdd := rfl

end

/-- The dual Haar measure on `ElemLieModel n r m (ElemDualFinite F)` normalized for pointwise
Fourier inversion against `elemHaarMeasure n m r F`. -/
def elemDualHaarMeasure (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [Fintype F] [TopologicalSpace F]
    [MeasurableSpace (ElemDualFinite F)] :
    Measure (ElemLieModel n r m (ElemDualFinite F)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).prod
    ((volume : Measure (UnitAddTorus (Fin r))).prod
      ((Measure.count : Measure (Fin m → ℤ)).prod
        (((Fintype.card F : ℝ≥0∞)⁻¹) • (Measure.count : Measure (ElemDualFinite F)))))

theorem elemDualHaarMeasure_def (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [Fintype F] [TopologicalSpace F]
    [MeasurableSpace (ElemDualFinite F)] :
    elemDualHaarMeasure n m r F =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).prod
        ((volume : Measure (UnitAddTorus (Fin r))).prod
          ((Measure.count : Measure (Fin m → ℤ)).prod
            (((Fintype.card F : ℝ≥0∞)⁻¹) • (Measure.count : Measure (ElemDualFinite F))))) := rfl

/-- The normalized dual Haar measure `elemDualHaarMeasure n m r F` is `σ`-finite. -/
theorem sigmaFinite_elemDualHaarMeasure (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [Fintype F] [TopologicalSpace F]
    [MeasurableSpace (ElemDualFinite F)] :
    SigmaFinite (elemDualHaarMeasure n m r F) := by
  have _ : Finite (ElemDualFinite F) := by
    let k : ℕ+ := ⟨Fintype.card F, Fintype.card_pos⟩
    refine Finite.of_injective
      (fun (χ : ElemDualFinite F) (a : F) ↦
        (⟨Units.mk0 (χ.toMul (Multiplicative.ofAdd a) : ℂ) (Circle.coe_ne_zero _), by
          ext
          have hpow : Multiplicative.ofAdd a ^ Fintype.card (Multiplicative F) = 1 :=
            pow_card_eq_one
          rw [Fintype.card_multiplicative] at hpow
          change (χ.toMul (Multiplicative.ofAdd a) : ℂ) ^ Fintype.card F = 1
          norm_cast
          rw [← map_pow, hpow, map_one, Circle.coe_one]⟩ :
          rootsOfUnity k ℂ))
      fun χ₁ χ₂ h ↦ Additive.toMul.injective (PontryaginDual.ext fun x ↦ Circle.coe_injective <| by
        simpa using congrArg (fun f ↦ ((f x.toAdd : ℂˣ) : ℂ)) h)
  dsimp [elemDualHaarMeasure]
  have : IsFiniteMeasure
      (((Fintype.card F : ℝ≥0∞)⁻¹) • (Measure.count : Measure (ElemDualFinite F))) :=
    Measure.smul_finite _ (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
  have : SigmaFinite
      (((Fintype.card F : ℝ≥0∞)⁻¹) • (Measure.count : Measure (ElemDualFinite F))) :=
    inferInstance
  infer_instance

/-- Canonical multiplicative Haar measure on `Multiplicative (ElemLieModel n m r F)`. -/
def elemMulHaarMeasure (n m r : ℕ) (F : Type*)
    [MeasurableSpace F]
    [MeasurableSpace (Multiplicative (ElemLieModel n m r F))] :
    Measure (Multiplicative (ElemLieModel n m r F)) :=
  Measure.map Multiplicative.ofAdd (elemHaarMeasure n m r F)

theorem elemMulHaarMeasure_def (n m r : ℕ) (F : Type*)
    [MeasurableSpace F]
    [MeasurableSpace (Multiplicative (ElemLieModel n m r F))] :
    elemMulHaarMeasure n m r F =
      Measure.map Multiplicative.ofAdd (elemHaarMeasure n m r F) := rfl

/-- Canonical dual Haar measure on `PontryaginDual (Multiplicative (ElemLieModel n m r F))`. -/
def elemMulDualHaarMeasure (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace (ElemDualFinite F)]
    [MeasurableSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))] :
    Measure (PontryaginDual (Multiplicative (ElemLieModel n m r F))) :=
  Measure.map (fun w : ElemLieModel n r m (ElemDualFinite F) ↦
    (elemPontryaginDualEquiv (n := n) (m := m) (r := r) (F := F)).symm (Multiplicative.ofAdd w))
    (elemDualHaarMeasure n m r F)

theorem elemMulDualHaarMeasure_def (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace (ElemDualFinite F)]
    [MeasurableSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))] :
    elemMulDualHaarMeasure n m r F =
      Measure.map (fun w : ElemLieModel n r m (ElemDualFinite F) ↦
        (elemPontryaginDualEquiv (n := n) (m := m) (r := r) (F := F)).symm
          (Multiplicative.ofAdd w))
        (elemDualHaarMeasure n m r F) := rfl

end SchwartzBruhat
