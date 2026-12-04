/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.FieldTheory.Transcendence.RationalFunctionField
public import PaperLib.NumberTheory.Height.FunctionField
public import Mathlib.Order.Northcott

import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.Place.Equiv

/-!
# Coordinate Function-Field Heights and Northcott's Property

Coordinate-wise one-variable function-field structures and Weil heights on multivariate rational
function fields `FractionRing (MvPolynomial (Fin t) k)` and their finite extensions, together with
transcendence-basis extraction and Northcott finiteness for finitely generated fields of positive
transcendence degree over a finite field.

For each coordinate `i : Fin t`, adjoining the remaining `t - 1` coordinate generators over `k`
yields the complementary base subfield `Height.coordBaseField k t i`. The full rational function
field `FractionRing (MvPolynomial (Fin t) k)` is canonically isomorphic over `coordBaseField k t i`
to `RatFunc (coordBaseField k t i)` (`Height.coordRatFuncEquiv`), hence is an algebraic function
field of one variable over `coordBaseField k t i` (`Height.isFunctionField_coordBaseField`).
Summing the induced coordinate logarithmic Weil heights (`Height.coordLogHeight₁`) defines the
total coordinate height `Height.totalLogHeight₁`, which bounds the coordinate-wise degrees of a
coprime polynomial representative `P / Q`
(`Height.exists_coprime_mvPolynomial_deg_le_of_totalLogHeight₁_le`) and therefore satisfies
Northcott's finiteness property whenever `k` is finite (`Height.northcott_totalLogHeight₁`).

Extending places and Weil heights across a finite extension `F' / F` of an algebraic function
field `F / E` multiplies heights by `[F' : F]`
(`TauCeti.IsFunctionField.logHeight1_algebraMap_finite`) and bounds the heights of all
coefficients of `minpoly F x` in terms of `deg(minpoly F x)` and the height of `x`
(`TauCeti.IsFunctionField.logHeight1_minpoly_coeff_le_of_finite`). Consequently, for every finite
extension `K` of `FractionRing (MvPolynomial (Fin t) k)` over a finite field `k`, the sum of the
induced coordinate heights on `K` satisfies Northcott's property
(`Height.northcott_sum_logHeight₁_of_finiteDimensional_mvRatFunc`), and combining this with
transcendence-basis extraction (`Height.exists_algIndep_finiteDimensional_of_fg`) yields a
Northcott height on every finitely generated transcendental field extension of a finite field
(`Height.exists_northcott_sum_logHeight₁_of_fg`).

## Main declarations

* `TauCeti.IsFunctionField.logHeight1_algEquiv`,
  `TauCeti.IsFunctionField.logHeight1_equivOfRingEquiv`,
  `TauCeti.IsFunctionField.logHeight1_algebraMap_finite`,
  `TauCeti.IsFunctionField.logHeight1_minpoly_coeff_le_of_finite`: transport, degree scaling, and
  minimal-polynomial coefficient height bounds for finite extensions of function fields.
* `Height.coordBaseField`, `Height.isFunctionField_coordBaseField`,
  `Height.coordRatFuncEquiv`: complementary coordinate base subfields and univariate rational
  function field identifications of `FractionRing (MvPolynomial (Fin t) k)`.
* `Height.coordLogHeight₁`, `Height.totalLogHeight₁`, `Height.totalLogHeight₁_def`,
  `Height.totalLogHeight₁_nonneg`, `Height.coordLogHeight₁_le_totalLogHeight₁`,
  `Height.coordLogHeight₁_div_eq_max_degreeOf`,
  `Height.exists_coprime_mvPolynomial_deg_le_of_totalLogHeight₁_le`,
  `Height.northcott_totalLogHeight₁`: coordinate Weil heights, coprime degree bounds, and Northcott
  finiteness over finite fields.
* `Height.exists_algIndep_finiteDimensional_of_fg`,
  `Height.northcott_sum_logHeight₁_of_finiteDimensional_mvRatFunc`,
  `Height.exists_northcott_sum_logHeight₁_of_fg`: finite transcendence-basis extraction and
  Northcott's property for finite extensions of multivariate rational function fields and arbitrary
  finitely generated transcendental extensions of finite fields.
-/

@[expose] public section

noncomputable section

open IntermediateField Polynomial

/-! ### Function-Field Height Transport and Extension Bounds -/

namespace TauCeti.IsFunctionField

section Transport

/-- Transporting along a `k`-algebra isomorphism preserves `Height.logHeight₁` on function fields.
-/
theorem logHeight1_algEquiv {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] (hF : IsFunctionField k F) (hF' : IsFunctionField k F') (e : F ≃ₐ[k] F')
    (x : F) :
    (let _ := hF'.admissibleAbsValues; Height.logHeight₁ (e x)) =
      (let _ := hF.admissibleAbsValues; Height.logHeight₁ x) := by
  have h1 := hF.logHeight₁_eq_finsum x
  have h2 := hF'.logHeight₁_eq_finsum (e x)
  dsimp only at h1 h2 ⊢
  rw [h1, h2, ← finsum_comp_equiv (Place.mapEquiv e)]
  refine finsum_congr fun P ↦ ?_
  simp only [Place.mapEquiv_apply, Place.degree_map, Place.ord_map_apply]

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for `TauCeti.IsFunctionField.logHeight1_algEquiv`. -/
theorem logHeight₁_algEquiv {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F]
    [Algebra k F'] (hF : IsFunctionField k F) (hF' : IsFunctionField k F') (e : F ≃ₐ[k] F')
    (x : F) :
    (let _ := hF'.admissibleAbsValues; Height.logHeight₁ (e x)) =
      (let _ := hF.admissibleAbsValues; Height.logHeight₁ x) :=
  hF.logHeight1_algEquiv hF' e x

/-- Transporting along a semilinear field isomorphism `τ : F ≃+* F'` compatible with a
constant-field isomorphism `σ : k ≃+* k'` preserves `Height.logHeight₁`. -/
theorem logHeight1_equivOfRingEquiv {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
    [Algebra k F] [Algebra k' F'] (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    (σ : k ≃+* k') (τ : F ≃+* F')
    (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c)) (x : F) :
    (let _ := hF'.admissibleAbsValues; Height.logHeight₁ (τ x)) =
      (let _ := hF.admissibleAbsValues; Height.logHeight₁ x) := by
  have h1 := hF.logHeight₁_eq_finsum x
  have h2 := hF'.logHeight₁_eq_finsum (τ x)
  dsimp only at h1 h2 ⊢
  rw [h1, h2, ← finsum_comp_equiv (Place.equivOfRingEquiv σ τ h)]
  refine finsum_congr fun P ↦ ?_
  simp only [Place.degree_equivOfRingEquiv, Place.ord_equivOfRingEquiv, RingEquiv.symm_apply_apply]

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for `TauCeti.IsFunctionField.logHeight1_equivOfRingEquiv`. -/
theorem logHeight₁_equivOfRingEquiv {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
    [Algebra k F] [Algebra k' F'] (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    (σ : k ≃+* k') (τ : F ≃+* F')
    (h : ∀ c, τ (algebraMap k F c) = algebraMap k' F' (σ c)) (x : F) :
    (let _ := hF'.admissibleAbsValues; Height.logHeight₁ (τ x)) =
      (let _ := hF.admissibleAbsValues; Height.logHeight₁ x) :=
  hF.logHeight1_equivOfRingEquiv hF' σ τ h x

end Transport

section FiniteExtension

/-- In a finite extension `F' / F` of an algebraic function field `F / E` with the same constant
field `E`, `Height.logHeight₁` scales by `[F' : F]`. -/
theorem logHeight1_algebraMap_finite {E F F' : Type*} [Field E] [Field F] [Field F']
    [Algebra E F] [Algebra F F'] [Algebra E F'] [IsScalarTower E F F']
    (hF : IsFunctionField E F) [FiniteDimensional F F'] (x : F) :
    (let _ := (hF.finite_extension (E := F')).admissibleAbsValues;
      Height.logHeight₁ (algebraMap F F' x)) =
      Module.finrank F F' * (let _ := hF.admissibleAbsValues; Height.logHeight₁ x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  let hF' : IsFunctionField E F' := hF.finite_extension
  let z : Fˣ := Units.mk0 x hx
  have h1 := hF.logHeight₁_eq_degree_poles z
  have h2 := hF'.logHeight₁_eq_degree_poles (Units.map (algebraMap F F' : F →* F') z)
  dsimp only at h1 h2 ⊢
  have hcon : Divisor.conorm E F' (Divisor.poles hF z) =
      Divisor.poles hF' (Units.map (algebraMap F F' : F →* F') z) := by
    have : Algebra.IsIntegral F F' := Algebra.IsIntegral.of_finite F F'
    exact Divisor.conorm_poles E F' hF hF' z
  have hdeg : Divisor.degree (Divisor.conorm E F' (Divisor.poles hF z)) =
      Module.finrank F F' * Divisor.degree (Divisor.poles hF z) := by
    have : Algebra.IsIntegral E E := Algebra.IsIntegral.of_finite E E
    have : Algebra.IsIntegral F F' := Algebra.IsIntegral.of_finite F F'
    exact Divisor.degree_conorm_of_finrank_eq_one E F' hF (Module.finrank_self E)
      (Divisor.poles hF z)
  have hdeg' : (Divisor.degree (Divisor.poles hF'
        (Units.map (algebraMap F F' : F →* F') z)) : ℝ) =
      Module.finrank F F' * (Divisor.degree (Divisor.poles hF z) : ℝ) := by
    rw [← hcon, hdeg]
    push_cast
    rfl
  simpa only [z, Units.val_mk0, Units.coe_map, MonoidHom.coe_ofClass] using
    h2.trans (hdeg'.trans (congrArg (fun r ↦ (Module.finrank F F' : ℝ) * r) h1.symm))

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for `TauCeti.IsFunctionField.logHeight1_algebraMap_finite`. -/
theorem logHeight₁_algebraMap_finite {E F F' : Type*} [Field E] [Field F] [Field F']
    [Algebra E F] [Algebra F F'] [Algebra E F'] [IsScalarTower E F F']
    (hF : IsFunctionField E F) [FiniteDimensional F F'] (x : F) :
    (let _ := (hF.finite_extension (E := F')).admissibleAbsValues;
      Height.logHeight₁ (algebraMap F F' x)) =
      Module.finrank F F' * (let _ := hF.admissibleAbsValues; Height.logHeight₁ x) :=
  hF.logHeight1_algebraMap_finite x

private lemma posLog_absVal_finsum_eq_logHeight₁ {E K : Type*} [Field E] [Field K] [Algebra E K]
    (hK : IsFunctionField E K) (y : K) :
    ∑ᶠ Q : Place E K, Real.posLog (Q.absVal y) =
      (let _ := hK.admissibleAbsValues; Height.logHeight₁ y) := by
  have h := hK.logHeight₁_eq_finsum y
  dsimp only at h ⊢
  rw [h]
  exact finsum_congr fun Q ↦ Q.posLog_absVal y

private lemma hasFiniteSupport_posLog_absVal {E K : Type*} [Field E] [Field K] [Algebra E K]
    (hK : IsFunctionField E K) (y : K) :
    Function.HasFiniteSupport (fun Q : Place E K ↦ Real.posLog (Q.absVal y)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp [Function.HasFiniteSupport]
  · refine (hK.finite_setOf_absVal_ne_one hy).subset fun Q hQ ↦ ?_
    simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq] at hQ ⊢
    intro h1
    apply hQ
    rw [h1, Real.posLog_one]

private lemma adjoin_simple_logHeight₁_eq {E F F₁ F₂ : Type*} [Field E] [Field F] [Field F₁]
    [Field F₂] [Algebra E F] [Algebra F F₁] [Algebra E F₁] [IsScalarTower E F F₁]
    [Algebra F F₂] [Algebra E F₂] [IsScalarTower E F F₂] (hF₁ : IsFunctionField E F₁)
    (hF₂ : IsFunctionField E F₂) [FiniteDimensional F F₁] [FiniteDimensional F F₂]
    {x : F₁} {r : F₂} (hmp : minpoly F x = minpoly F r) :
    (let _ := hF₂.admissibleAbsValues; Height.logHeight₁ r) ≤
      Module.finrank F F₂ * (let _ := hF₁.admissibleAbsValues; Height.logHeight₁ x) := by
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hr : IsIntegral F r := Algebra.IsIntegral.isIntegral r
  let e : F⟮x⟯ ≃ₐ[F] F⟮r⟯ :=
    (adjoinRootEquivAdjoin F hx).symm.trans
      ((AdjoinRoot.algEquivOfEq F (minpoly F x) (minpoly F r) hmp).trans
        (adjoinRootEquivAdjoin F hr))
  have he_gen : e (AdjoinSimple.gen F x) = AdjoinSimple.gen F r := by
    simp only [e, AlgEquiv.trans_apply, adjoinRootEquivAdjoin_symm_apply_gen,
      AdjoinRoot.algEquivOfEq_root, adjoinRootEquivAdjoin_apply_root]
  have : IsScalarTower E F⟮x⟯ F₁ := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower E F⟮r⟯ F₂ := .of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional F⟮x⟯ F₁ := FiniteDimensional.right F F⟮x⟯ F₁
  have : FiniteDimensional F⟮r⟯ F₂ := FiniteDimensional.right F F⟮r⟯ F₂
  have : Algebra.IsAlgebraic F⟮x⟯ F₁ := Algebra.IsAlgebraic.of_finite F⟮x⟯ F₁
  have : Algebra.IsAlgebraic F⟮r⟯ F₂ := Algebra.IsAlgebraic.of_finite F⟮r⟯ F₂
  have hFx : IsFunctionField E F⟮x⟯ := hF₁.of_isAlgebraic_top
  have hFr : IsFunctionField E F⟮r⟯ := hF₂.of_isAlgebraic_top
  have hx_scale := hFx.logHeight1_algebraMap_finite (F' := F₁) (AdjoinSimple.gen F x)
  have hr_scale := hFr.logHeight1_algebraMap_finite (F' := F₂) (AdjoinSimple.gen F r)
  have he_eq := hFx.logHeight1_algEquiv hFr (e.restrictScalars E) (AdjoinSimple.gen F x)
  dsimp only at hx_scale hr_scale he_eq ⊢
  rw [AdjoinSimple.algebraMap_gen] at hx_scale hr_scale
  have he_gen' : (e.restrictScalars E) (AdjoinSimple.gen F x) = AdjoinSimple.gen F r := he_gen
  rw [he_gen'] at he_eq
  have h_fin_pos1 : 1 ≤ Module.finrank F⟮x⟯ F₁ := Module.finrank_pos
  have h_fin_le2 : Module.finrank F⟮r⟯ F₂ ≤ Module.finrank F F₂ := by
    have hmul : Module.finrank F F⟮r⟯ * Module.finrank F⟮r⟯ F₂ = Module.finrank F F₂ :=
      Module.finrank_mul_finrank F F⟮r⟯ F₂
    have hpos : 0 < Module.finrank F F⟮r⟯ := Module.finrank_pos
    calc
      Module.finrank F⟮r⟯ F₂ = 1 * Module.finrank F⟮r⟯ F₂ := (one_mul _).symm
      _ ≤ Module.finrank F F⟮r⟯ * Module.finrank F⟮r⟯ F₂ :=
        Nat.mul_le_mul_right _ hpos
      _ = Module.finrank F F₂ := hmul
  have hnn : 0 ≤ (let _ := hFx.admissibleAbsValues; Height.logHeight₁ (AdjoinSimple.gen F x)) :=
    @Height.zero_le_logHeight₁ _ _ hFx.admissibleAbsValues _
  have h1 : (let _ := hFr.admissibleAbsValues; Height.logHeight₁ (AdjoinSimple.gen F r)) ≤
      (let _ := hF₁.admissibleAbsValues; Height.logHeight₁ x) := by
    rw [he_eq, hx_scale]
    calc
      (let _ := hFx.admissibleAbsValues; Height.logHeight₁ (AdjoinSimple.gen F x)) =
          1 * (let _ := hFx.admissibleAbsValues; Height.logHeight₁ (AdjoinSimple.gen F x)) :=
        (one_mul _).symm
      _ ≤ Module.finrank F⟮x⟯ F₁ *
          (let _ := hFx.admissibleAbsValues; Height.logHeight₁ (AdjoinSimple.gen F x)) :=
        mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr h_fin_pos1) hnn
  calc
    (let _ := hF₂.admissibleAbsValues; Height.logHeight₁ r) =
        Module.finrank F⟮r⟯ F₂ *
          (let _ := hFr.admissibleAbsValues; Height.logHeight₁ (AdjoinSimple.gen F r)) :=
      hr_scale
    _ ≤ Module.finrank F F₂ *
          (let _ := hF₁.admissibleAbsValues; Height.logHeight₁ x) := by
      gcongr

private lemma multiset_prod_map_le {α : Type*} (m : Multiset α) (f g : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hfg : ∀ a, f a ≤ g a) :
    (m.map f).prod ≤ (m.map g).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul (hfg a) ih (Multiset.prod_nonneg fun x hx ↦ by
      obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp hx
      exact hf b) ((hf a).trans (hfg a))

private lemma one_le_multiset_prod_map {α : Type*} (m : Multiset α) (g : α → ℝ)
    (hg : ∀ a, 1 ≤ g a) : 1 ≤ (m.map g).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hg a) ih

private lemma posLog_absVal_esymm_le {E K : Type*} [Field E] [Field K] [Algebra E K]
    (Q : Place E K) (s : Multiset K) (k : ℕ) :
    Real.posLog (Q.absVal (Multiset.esymm s k)) ≤
      (s.map fun r ↦ Real.posLog (Q.absVal r)).sum := by
  by_cases hne : s.powersetCard k = 0
  · simp only [Multiset.esymm, hne, Multiset.map_zero, Multiset.sum_zero, map_zero,
      Real.posLog_zero]
    exact Multiset.sum_nonneg fun x hx ↦ by
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
      exact Real.posLog_nonneg
  · obtain ⟨b, hb_mem, hb_le⟩ :=
      Q.isNonarchimedean_absVal.multiset_image_add_of_nonempty Multiset.prod hne
    have hble : b ≤ s := (Multiset.mem_powersetCard.mp hb_mem).1
    obtain ⟨u, rfl⟩ := Multiset.le_iff_exists_add.mp hble
    have hprod_le : Q.absVal b.prod ≤ ((b + u).map fun r ↦ max (Q.absVal r) 1).prod := by
      rw [map_multiset_prod, Multiset.map_add, Multiset.prod_add]
      have h1 : (b.map Q.absVal).prod ≤ (b.map fun r ↦ max (Q.absVal r) 1).prod :=
        multiset_prod_map_le b Q.absVal (fun r ↦ max (Q.absVal r) 1)
          (fun r ↦ Q.absVal.nonneg r) (fun r ↦ le_max_left _ _)
      have h2 : 1 ≤ (u.map fun r ↦ max (Q.absVal r) 1).prod :=
        one_le_multiset_prod_map u (fun r ↦ max (Q.absVal r) 1) (fun r ↦ le_max_right _ _)
      have hb_nn : 0 ≤ (b.map fun r ↦ max (Q.absVal r) 1).prod :=
        le_trans zero_le_one (one_le_multiset_prod_map b _ (fun r ↦ le_max_right _ _))
      calc
        (b.map Q.absVal).prod ≤ (b.map fun r ↦ max (Q.absVal r) 1).prod := h1
        _ = (b.map fun r ↦ max (Q.absVal r) 1).prod * 1 := (mul_one _).symm
        _ ≤ (b.map fun r ↦ max (Q.absVal r) 1).prod *
            (u.map fun r ↦ max (Q.absVal r) 1).prod :=
          mul_le_mul_of_nonneg_left h2 hb_nn
    have hes : Q.absVal (Multiset.esymm (b + u) k) ≤
        ((b + u).map fun r ↦ max (Q.absVal r) 1).prod :=
      hb_le.trans hprod_le
    have hone : 1 ≤ ((b + u).map fun r ↦ max (Q.absVal r) 1).prod :=
      one_le_multiset_prod_map (b + u) _ (fun r ↦ le_max_right _ _)
    calc
      Real.posLog (Q.absVal (Multiset.esymm (b + u) k)) =
          Real.log (max 1 (Q.absVal (Multiset.esymm (b + u) k))) :=
        Real.posLog_eq_log_max_one (Q.absVal.nonneg _)
      _ ≤ Real.log (((b + u).map fun r ↦ max (Q.absVal r) 1).prod) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le hone hes)
      _ = ((b + u).map fun r ↦ Real.log (max (Q.absVal r) 1)).sum := by
        rw [Real.log_multiset_prod, Multiset.map_map]
        · rfl
        · intro x hx
          obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
          exact (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
      _ = ((b + u).map fun r ↦ Real.posLog (Q.absVal r)).sum := by
        refine congrArg Multiset.sum (Multiset.map_congr rfl fun r _ ↦ ?_)
        rw [max_comm]
        exact (Real.posLog_eq_log_max_one (Q.absVal.nonneg r)).symm

/-- **Minimal-polynomial coefficient height bound**: in a finite extension `F' / F` of an
algebraic function field `F / E`, every coefficient of `minpoly F x` (`x : F'`) has logarithmic
height at most `(minpoly F x).natDegree * h_{F'/E}(x)`. -/
theorem logHeight1_minpoly_coeff_le_of_finite
    {E F F' : Type*} [Field E] [Field F] [Field F']
    [Algebra E F] [Algebra F F'] [Algebra E F'] [IsScalarTower E F F']
    (hF : IsFunctionField E F) [FiniteDimensional F F'] (x : F') (j : ℕ) :
    (let _ := hF.admissibleAbsValues; Height.logHeight₁ ((minpoly F x).coeff j)) ≤
      (minpoly F x).natDegree *
        (let _ := (hF.finite_extension (E := F')).admissibleAbsValues; Height.logHeight₁ x) := by
  let hF' : IsFunctionField E F' := hF.finite_extension
  rcases le_or_gt (minpoly F x).natDegree j with hj | hj
  · rcases eq_or_lt_of_le hj with rfl | hlt
    · have hmon : (minpoly F x).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
      rw [Polynomial.coeff_natDegree, hmon.leadingCoeff, ← map_one (algebraMap E F)]
      rw [hF.logHeight₁_algebraMap]
      dsimp only
      exact mul_nonneg (Nat.cast_nonneg _)
        (@Height.zero_le_logHeight₁ _ _ hF'.admissibleAbsValues _)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      dsimp only
      rw [@Height.logHeight₁_zero _ _ hF.admissibleAbsValues]
      exact mul_nonneg (Nat.cast_nonneg _)
        (@Height.zero_le_logHeight₁ _ _ hF'.admissibleAbsValues _)
  let p := minpoly F x
  have hp_mon : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hp_irr : Irreducible p := minpoly.irreducible (Algebra.IsIntegral.isIntegral x)
  let K_s := p.SplittingField
  have hKs : IsFunctionField E K_s := hF.finite_extension
  let s : Multiset K_s := (p.map (algebraMap F K_s)).roots
  have hs_split : (p.map (algebraMap F K_s)).Splits := Polynomial.SplittingField.splits p
  have hs_card : s.card = p.natDegree := by
    rw [← Polynomial.natDegree_map (algebraMap F K_s)]
    exact Polynomial.splits_iff_card_roots.mp hs_split
  have hcoeff_eq : algebraMap F K_s (p.coeff j) =
      (-1) ^ (p.natDegree - j) * Multiset.esymm s (p.natDegree - j) := by
    have hvieta := Polynomial.coeff_eq_esymm_roots_of_splits hs_split
      (k := j) (by rw [Polynomial.natDegree_map]; exact hj.le)
    rw [Polynomial.coeff_map, Polynomial.natDegree_map,
      (hp_mon.map (algebraMap F K_s)).leadingCoeff, one_mul] at hvieta
    exact hvieta
  have list_sum_eq_fin : ∀ (l : List K_s) (g : K_s → ℝ),
      (l.map g).sum = ∑ i : Fin l.length, g l[i] := by
    intro l g
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.sum_cons, ih]
      exact (Fin.sum_univ_succ fun i : Fin (l.length + 1) ↦ g (a :: l)[i]).symm
  have hlocal : ∀ Q : Place E K_s,
      Real.posLog (Q.absVal (algebraMap F K_s (p.coeff j))) ≤
        ∑ i : Fin s.toList.length, Real.posLog (Q.absVal s.toList[i]) := by
    intro Q
    rw [hcoeff_eq, map_mul, map_pow, Q.absVal.map_neg, Q.absVal.map_one, one_pow, one_mul]
    have hsum : (s.map fun r ↦ Real.posLog (Q.absVal r)).sum =
        ∑ i : Fin s.toList.length, Real.posLog (Q.absVal s.toList[i]) := by
      have h1 : (s.map fun r ↦ Real.posLog (Q.absVal r)).sum =
          (s.toList.map fun r ↦ Real.posLog (Q.absVal r)).sum := by
        conv_lhs => rw [← Multiset.coe_toList s]
        rw [Multiset.map_coe, Multiset.sum_coe]
      rw [h1, list_sum_eq_fin]
    rw [← hsum]
    exact posLog_absVal_esymm_le Q s (p.natDegree - j)
  have hsupp_lhs : Function.HasFiniteSupport
      (fun Q : Place E K_s ↦ Real.posLog (Q.absVal (algebraMap F K_s (p.coeff j)))) :=
    hasFiniteSupport_posLog_absVal hKs _
  have hsupp_term : ∀ i : Fin s.toList.length,
      Function.HasFiniteSupport (fun Q : Place E K_s ↦ Real.posLog (Q.absVal s.toList[i])) :=
    fun i ↦ hasFiniteSupport_posLog_absVal hKs _
  have hsupp_rhs : Function.HasFiniteSupport
      (fun Q : Place E K_s ↦ ∑ i : Fin s.toList.length, Real.posLog (Q.absVal s.toList[i])) := by
    refine ((Finset.univ : Finset (Fin s.toList.length)).finite_toSet.biUnion
        fun i _ ↦ hsupp_term i).subset fun Q hQ ↦ ?_
    rw [Function.mem_support] at hQ
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hQ
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_univ i)) hi
  have hglobal :
      (let _ := hKs.admissibleAbsValues; Height.logHeight₁ (algebraMap F K_s (p.coeff j))) ≤
      ∑ i : Fin s.toList.length,
        (let _ := hKs.admissibleAbsValues; Height.logHeight₁ s.toList[i]) := by
    have hle := finsum_le_finsum hsupp_lhs hsupp_rhs hlocal
    rw [posLog_absVal_finsum_eq_logHeight₁ hKs] at hle
    rw [finsum_sum_comm Finset.univ _ (fun i _ ↦ hsupp_term i)] at hle
    refine hle.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact posLog_absVal_finsum_eq_logHeight₁ hKs _
  have hroots : ∀ i : Fin s.toList.length,
      (let _ := hKs.admissibleAbsValues; Height.logHeight₁ s.toList[i]) ≤
        Module.finrank F K_s *
          (let _ := hF'.admissibleAbsValues; Height.logHeight₁ x) := by
    intro i
    have hmem : s.toList[i] ∈ s := Multiset.mem_toList.mp (List.getElem_mem _)
    have hroot : Polynomial.aeval s.toList[i] p = 0 := by
      have hm := (Polynomial.mem_roots (hp_mon.map (algebraMap F K_s)).ne_zero).mp hmem
      rwa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hm
    have hmp : minpoly F x = minpoly F s.toList[i] :=
      minpoly.eq_of_irreducible_of_monic hp_irr hroot hp_mon
    exact adjoin_simple_logHeight₁_eq hF' hKs hmp
  have hscale :
      (let _ := hKs.admissibleAbsValues; Height.logHeight₁ (algebraMap F K_s (p.coeff j))) =
      Module.finrank F K_s * (let _ := hF.admissibleAbsValues; Height.logHeight₁ (p.coeff j)) :=
    hF.logHeight1_algebraMap_finite (p.coeff j)
  have hfin_pos : (0 : ℝ) < Module.finrank F K_s := Nat.cast_pos.mpr Module.finrank_pos
  have hbound : (Module.finrank F K_s : ℝ) *
        (let _ := hF.admissibleAbsValues; Height.logHeight₁ (p.coeff j)) ≤
      (Module.finrank F K_s : ℝ) * ((p.natDegree : ℝ) *
        (let _ := hF'.admissibleAbsValues; Height.logHeight₁ x)) := by
    calc
      (Module.finrank F K_s : ℝ) *
            (let _ := hF.admissibleAbsValues; Height.logHeight₁ (p.coeff j)) =
          (let _ := hKs.admissibleAbsValues;
            Height.logHeight₁ (algebraMap F K_s (p.coeff j))) := hscale.symm
      _ ≤ ∑ i : Fin s.toList.length,
            (let _ := hKs.admissibleAbsValues; Height.logHeight₁ s.toList[i]) := hglobal
      _ ≤ ∑ _i : Fin s.toList.length,
            (Module.finrank F K_s : ℝ) *
              (let _ := hF'.admissibleAbsValues; Height.logHeight₁ x) :=
        Finset.sum_le_sum fun i _ ↦ hroots i
      _ = s.toList.length * ((Module.finrank F K_s : ℝ) *
            (let _ := hF'.admissibleAbsValues; Height.logHeight₁ x)) := by
        simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = (Module.finrank F K_s : ℝ) * ((p.natDegree : ℝ) *
            (let _ := hF'.admissibleAbsValues; Height.logHeight₁ x)) := by
        rw [Multiset.length_toList, hs_card]
        ring
  exact le_of_mul_le_mul_left hbound hfin_pos

-- Compat shim (since := "2026-11-23")
/-- Backward-compatible alias for
`TauCeti.IsFunctionField.logHeight1_minpoly_coeff_le_of_finite`. -/
theorem logHeight₁_minpoly_coeff_le_of_finite
    {E F F' : Type*} [Field E] [Field F] [Field F']
    [Algebra E F] [Algebra F F'] [Algebra E F'] [IsScalarTower E F F']
    (hF : IsFunctionField E F) [FiniteDimensional F F'] (x : F') (j : ℕ) :
    (let _ := hF.admissibleAbsValues; Height.logHeight₁ ((minpoly F x).coeff j)) ≤
      (minpoly F x).natDegree *
        (let _ := (hF.finite_extension (E := F')).admissibleAbsValues; Height.logHeight₁ x) :=
  hF.logHeight1_minpoly_coeff_le_of_finite x j

end FiniteExtension

end TauCeti.IsFunctionField

open TauCeti PaperLib

namespace Height

/-! ### Coordinate Subfields and Rational Function Field Structure -/

section CoordinateFunctionField

variable (k : Type*) [Field k] (t : ℕ)

/-- For coordinate `i : Fin t`, the complementary base subfield of
`FractionRing (MvPolynomial (Fin t) k)` generated over `k` by the remaining `t - 1` canonical
coordinate generators `MvPolynomial.fractionRingX k (Fin t) j` (`j ≠ i`). -/
def coordBaseField (i : Fin t) :
    IntermediateField k (FractionRing (MvPolynomial (Fin t) k)) :=
  IntermediateField.adjoin k
    (Set.range (fun j : {j : Fin t // j ≠ i} ↦ MvPolynomial.fractionRingX k (Fin t) j.1))

lemma coordBaseField_def (i : Fin t) :
    coordBaseField k t i = IntermediateField.adjoin k
      (Set.range (fun j : {j : Fin t // j ≠ i} ↦ MvPolynomial.fractionRingX k (Fin t) j.1)) :=
  rfl

private lemma algebraicIndependent_compl (i : Fin t) :
    AlgebraicIndependent k
      (fun j : {j : Fin t // j ≠ i} ↦ MvPolynomial.fractionRingX k (Fin t) j.1) :=
  (MvPolynomial.algebraicIndependent_fractionRingX k (Fin t)).comp Subtype.val Subtype.val_injective

private lemma range_compl_eq_image (i : Fin t) :
    Set.range (fun j : {j : Fin t // j ≠ i} ↦ MvPolynomial.fractionRingX k (Fin t) j.1) =
      MvPolynomial.fractionRingX k (Fin t) '' {j : Fin t | j ≠ i} := by
  ext x
  simp [Set.mem_range, Set.mem_image]

/-- The `i`-th canonical coordinate generator `MvPolynomial.fractionRingX k (Fin t) i` is
transcendental over `TauCeti.coordBaseField k t i`. -/
theorem transcendental_fractionRingX_coordBaseField (i : Fin t) :
    Transcendental (coordBaseField k t i) (MvPolynomial.fractionRingX k (Fin t) i) := by
  let s : Set (Fin t) := {j : Fin t | j ≠ i}
  have hcomp := MvPolynomial.algebraicIndependent_fractionRingX_compl k s
  have heq : IntermediateField.adjoin k (MvPolynomial.fractionRingX k (Fin t) '' s) =
      coordBaseField k t i := by
    rw [coordBaseField_def, range_compl_eq_image]
  have htr : Transcendental
      (IntermediateField.adjoin k (MvPolynomial.fractionRingX k (Fin t) '' s))
      (MvPolynomial.fractionRingX k (Fin t) i) :=
    hcomp.transcendental ⟨i, by simp [s]⟩
  rwa [← heq]

/-- Adjoining the `i`-th coordinate generator to `TauCeti.coordBaseField k t i` recovers the
entire multivariate rational function field `FractionRing (MvPolynomial (Fin t) k)`. -/
theorem adjoin_fractionRingX_coordBaseField_eq_top (i : Fin t) :
    (coordBaseField k t i)⟮MvPolynomial.fractionRingX k (Fin t) i⟯ = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : y ∈ (IntermediateField.adjoin k
      (Set.range (MvPolynomial.fractionRingX k (Fin t))) : Set _) := by
    rw [MvPolynomial.adjoin_range_fractionRingX_eq_top]
    trivial
  have hsub : Set.range (MvPolynomial.fractionRingX k (Fin t)) ⊆
      ((coordBaseField k t i)⟮MvPolynomial.fractionRingX k (Fin t) i⟯ : Set _) := by
    rintro _ ⟨m, rfl⟩
    by_cases hm : m = i
    · subst hm
      exact IntermediateField.mem_adjoin_simple_self _ _
    · have hmem : MvPolynomial.fractionRingX k (Fin t) m ∈ coordBaseField k t i :=
        IntermediateField.subset_adjoin k _ ⟨⟨m, hm⟩, rfl⟩
      exact IntermediateField.algebraMap_mem _ (⟨_, hmem⟩ : coordBaseField k t i)
  have hadj : IntermediateField.adjoin k (Set.range (MvPolynomial.fractionRingX k (Fin t))) ≤
      ((coordBaseField k t i)⟮MvPolynomial.fractionRingX k (Fin t) i⟯).restrictScalars k :=
    IntermediateField.adjoin_le_iff.mpr hsub
  exact hadj hy

private lemma finiteDimensional_of_ringEquiv {R S : Type*} [Field R] [Field S] [Algebra R S]
    (e : R ≃+* S) (he : ∀ r : R, algebraMap R S r = e r) : FiniteDimensional R S := by
  let f : R →ₗ[R] S :=
    { toFun := e
      map_add' := e.map_add
      map_smul' := fun r x ↦ by
        rw [RingHom.id_apply, smul_eq_mul, Algebra.smul_def, he, e.map_mul] }
  exact Module.Finite.of_surjective f e.surjective

/-- `FractionRing (MvPolynomial (Fin t) k)` is an algebraic function field of one variable over the
complementary coordinate base subfield `TauCeti.coordBaseField k t i`. -/
theorem isFunctionField_coordBaseField (i : Fin t) :
    IsFunctionField (coordBaseField k t i) (FractionRing (MvPolynomial (Fin t) k)) := by
  let e : (coordBaseField k t i)⟮MvPolynomial.fractionRingX k (Fin t) i⟯ ≃ₐ[coordBaseField k t i]
      FractionRing (MvPolynomial (Fin t) k) :=
    (IntermediateField.equivOfEq
      (adjoin_fractionRingX_coordBaseField_eq_top k t i)).trans IntermediateField.topEquiv
  have : FiniteDimensional
      (coordBaseField k t i)⟮MvPolynomial.fractionRingX k (Fin t) i⟯
      (FractionRing (MvPolynomial (Fin t) k)) :=
    finiteDimensional_of_ringEquiv e.toRingEquiv fun _ ↦ rfl
  exact IsFunctionField.of_finiteDimensional_adjoin
    (transcendental_fractionRingX_coordBaseField k t i)

/-- Canonical `coordBaseField k t i`-algebra equivalence between the univariate rational function
field `RatFunc (coordBaseField k t i)` and `FractionRing (MvPolynomial (Fin t) k)`, sending
`RatFunc.X` to the `i`-th canonical coordinate generator `MvPolynomial.fractionRingX k (Fin t) i`.
-/
def coordRatFuncEquiv (i : Fin t) :
    RatFunc (coordBaseField k t i) ≃ₐ[coordBaseField k t i]
      FractionRing (MvPolynomial (Fin t) k) :=
  (RatFunc.algEquivOfTranscendental (MvPolynomial.fractionRingX k (Fin t) i)
    (transcendental_fractionRingX_coordBaseField k t i)).trans
    ((IntermediateField.equivOfEq
      (adjoin_fractionRingX_coordBaseField_eq_top k t i)).trans IntermediateField.topEquiv)

lemma coordRatFuncEquiv_def (i : Fin t) :
    coordRatFuncEquiv k t i =
      (RatFunc.algEquivOfTranscendental (MvPolynomial.fractionRingX k (Fin t) i)
        (transcendental_fractionRingX_coordBaseField k t i)).trans
        ((IntermediateField.equivOfEq
          (adjoin_fractionRingX_coordBaseField_eq_top k t i)).trans IntermediateField.topEquiv) :=
  rfl

@[simp]
theorem coordRatFuncEquiv_X (i : Fin t) :
    coordRatFuncEquiv k t i RatFunc.X = MvPolynomial.fractionRingX k (Fin t) i := by
  rw [coordRatFuncEquiv_def]
  change ((RatFunc.algEquivOfTranscendental (MvPolynomial.fractionRingX k (Fin t) i)
      (transcendental_fractionRingX_coordBaseField k t i) RatFunc.X :
      (coordBaseField k t i)⟮MvPolynomial.fractionRingX k (Fin t) i⟯) :
      FractionRing (MvPolynomial (Fin t) k)) = MvPolynomial.fractionRingX k (Fin t) i
  exact RatFunc.algEquivOfTranscendental_X (MvPolynomial.fractionRingX k (Fin t) i)
    (transcendental_fractionRingX_coordBaseField k t i)

end CoordinateFunctionField

/-! ### Coordinate Weil Heights, Degree Bounds, and Northcott over Finite Fields -/

section CoordinateHeights

variable (k : Type*) [Field k] (t : ℕ)

/-- Logarithmic Weil height of `y : FractionRing (MvPolynomial (Fin t) k)` with respect to the
`i`-th coordinate function-field structure over `TauCeti.coordBaseField k t i`. -/
def coordLogHeight₁ (i : Fin t) (y : FractionRing (MvPolynomial (Fin t) k)) : ℝ :=
  let _ := (isFunctionField_coordBaseField k t i).admissibleAbsValues
  Height.logHeight₁ y

lemma coordLogHeight₁_def (i : Fin t) (y : FractionRing (MvPolynomial (Fin t) k)) :
    coordLogHeight₁ k t i y =
      (let _ := (isFunctionField_coordBaseField k t i).admissibleAbsValues; Height.logHeight₁ y) :=
  rfl

theorem coordLogHeight₁_nonneg (i : Fin t) (y : FractionRing (MvPolynomial (Fin t) k)) :
    0 ≤ coordLogHeight₁ k t i y := by
  rw [coordLogHeight₁_def]
  exact @Height.zero_le_logHeight₁ _ _ (isFunctionField_coordBaseField k t i).admissibleAbsValues y

@[simp]
theorem coordLogHeight₁_zero (i : Fin t) : coordLogHeight₁ k t i 0 = 0 := by
  rw [coordLogHeight₁_def]
  change @Height.logHeight₁ _ _ (isFunctionField_coordBaseField k t i).admissibleAbsValues 0 = 0
  exact @Height.logHeight₁_zero _ _ (isFunctionField_coordBaseField k t i).admissibleAbsValues

@[simp]
theorem coordLogHeight₁_algebraMap (i : Fin t) (c : k) :
    coordLogHeight₁ k t i (algebraMap k (FractionRing (MvPolynomial (Fin t) k)) c) = 0 := by
  rw [IsScalarTower.algebraMap_apply k (coordBaseField k t i)
      (FractionRing (MvPolynomial (Fin t) k)) c, coordLogHeight₁_def]
  exact (isFunctionField_coordBaseField k t i).logHeight₁_algebraMap _

/-- Total coordinate logarithmic height on `FractionRing (MvPolynomial (Fin t) k)`, defined as the
sum of `TauCeti.coordLogHeight₁ k t i` over all coordinates `i : Fin t`. -/
def totalLogHeight₁ (y : FractionRing (MvPolynomial (Fin t) k)) : ℝ :=
  ∑ i : Fin t, coordLogHeight₁ k t i y

lemma totalLogHeight₁_def (y : FractionRing (MvPolynomial (Fin t) k)) :
    totalLogHeight₁ k t y = ∑ i : Fin t, coordLogHeight₁ k t i y :=
  rfl

theorem totalLogHeight₁_nonneg (y : FractionRing (MvPolynomial (Fin t) k)) :
    0 ≤ totalLogHeight₁ k t y :=
  Finset.sum_nonneg fun i _ ↦ coordLogHeight₁_nonneg k t i y

@[simp]
theorem totalLogHeight₁_zero : totalLogHeight₁ k t 0 = 0 := by
  simp [totalLogHeight₁_def]

@[simp]
theorem totalLogHeight₁_algebraMap (c : k) :
    totalLogHeight₁ k t (algebraMap k (FractionRing (MvPolynomial (Fin t) k)) c) = 0 := by
  simp [totalLogHeight₁_def]

theorem coordLogHeight₁_le_totalLogHeight₁ (i : Fin t)
    (y : FractionRing (MvPolynomial (Fin t) k)) :
    coordLogHeight₁ k t i y ≤ totalLogHeight₁ k t y :=
  Finset.single_le_sum (fun j _ ↦ coordLogHeight₁_nonneg k t j y) (Finset.mem_univ i)

private def coordPolyEquiv (i : Fin t) :
    MvPolynomial (Fin t) k ≃ₐ[k] (MvPolynomial {j : Fin t // j ≠ i} k)[X] :=
  (MvPolynomial.renameEquiv k (Equiv.optionSubtypeNe i).symm).trans
    (MvPolynomial.optionEquivLeft k {j : Fin t // j ≠ i})

private lemma coordPolyEquiv_X_self (i : Fin t) :
    coordPolyEquiv k t i (MvPolynomial.X i) = Polynomial.X := by
  simp only [coordPolyEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, Equiv.optionSubtypeNe_symm_self, MvPolynomial.optionEquivLeft_X_none]

private lemma coordPolyEquiv_X_ne (i : Fin t) (j : {j : Fin t // j ≠ i}) :
    coordPolyEquiv k t i (MvPolynomial.X j.1) = Polynomial.C (MvPolynomial.X j) := by
  simp only [coordPolyEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    MvPolynomial.rename_X, Equiv.optionSubtypeNe_symm_of_ne j.2,
    MvPolynomial.optionEquivLeft_X_some]

private lemma natDegree_coordPolyEquiv (i : Fin t) (P : MvPolynomial (Fin t) k) :
    (coordPolyEquiv k t i P).natDegree = P.degreeOf i :=
  (MvPolynomial.degreeOf_eq_natDegree i P).symm

private def coordBasePolyHom (i : Fin t) :
    MvPolynomial {j : Fin t // j ≠ i} k →ₐ[k] coordBaseField k t i :=
  MvPolynomial.aeval fun j ↦
    ⟨MvPolynomial.fractionRingX k (Fin t) j.1, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩

private lemma val_coordBasePolyHom (i : Fin t) (p : MvPolynomial {j : Fin t // j ≠ i} k) :
    (coordBasePolyHom k t i p : FractionRing (MvPolynomial (Fin t) k)) =
      MvPolynomial.aeval (fun j : {j : Fin t // j ≠ i} ↦ MvPolynomial.fractionRingX k (Fin t) j.1)
        p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [coordBasePolyHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, IntermediateField.coe_mul, hp]
    simp [coordBasePolyHom]

private lemma coordBasePolyHom_injective (i : Fin t) :
    Function.Injective (coordBasePolyHom k t i) := by
  intro p q hpq
  have hval := congrArg Subtype.val hpq
  rw [val_coordBasePolyHom, val_coordBasePolyHom] at hval
  exact algebraicIndependent_iff_injective_aeval.mp (algebraicIndependent_compl k t i) hval

private lemma isFractionRing_coordBasePolyHom (i : Fin t) :
    let _ := (coordBasePolyHom k t i).toRingHom.toAlgebra
    IsFractionRing (MvPolynomial {j : Fin t // j ≠ i} k) (coordBaseField k t i) := by
  let _ := (coordBasePolyHom k t i).toRingHom.toAlgebra
  have halg : ∀ a, algebraMap (MvPolynomial {j : Fin t // j ≠ i} k) (coordBaseField k t i) a =
      coordBasePolyHom k t i a := fun _ ↦ rfl
  refine
    { map_units := by
        rintro ⟨a, ha⟩
        rw [halg]
        exact (map_ne_zero_of_mem_nonZeroDivisors _ (coordBasePolyHom_injective k t i) ha).isUnit
      surj := by
        intro z
        let h_ind := algebraicIndependent_compl k t i
        have hz : z.1 ∈ IntermediateField.adjoin k
            (Set.range (fun j : {j : Fin t // j ≠ i} ↦ MvPolynomial.fractionRingX k (Fin t) j.1)) :=
          z.2
        let z' : IntermediateField.adjoin k
            (Set.range (fun j : {j : Fin t // j ≠ i} ↦ MvPolynomial.fractionRingX k (Fin t) j.1)) :=
          ⟨z.1, hz⟩
        obtain ⟨P, Q, hQ, hw⟩ := IsFractionRing.div_surjective
          (A := MvPolynomial {j : Fin t // j ≠ i} k) (h_ind.aevalEquivField.symm z')
        have hQne0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
        refine ⟨⟨P, ⟨Q, hQ⟩⟩, ?_⟩
        apply Subtype.ext
        have h_app := congrArg Subtype.val (congrArg h_ind.aevalEquivField hw)
        rw [AlgEquiv.apply_symm_apply, map_div₀, IntermediateField.coe_div] at h_app
        have hP : (h_ind.aevalEquivField (algebraMap _ _ P) :
            FractionRing (MvPolynomial (Fin t) k)) = coordBasePolyHom k t i P := by
          rw [h_ind.aevalEquivField_algebraMap_apply_coe, val_coordBasePolyHom]
        have hQ' : (h_ind.aevalEquivField (algebraMap _ _ Q) :
            FractionRing (MvPolynomial (Fin t) k)) = coordBasePolyHom k t i Q := by
          rw [h_ind.aevalEquivField_algebraMap_apply_coe, val_coordBasePolyHom]
        have hQne : (coordBasePolyHom k t i Q : FractionRing (MvPolynomial (Fin t) k)) ≠ 0 := by
          rw [ne_eq, ZeroMemClass.coe_eq_zero]
          exact (map_ne_zero_iff _ (coordBasePolyHom_injective k t i)).mpr hQne0
        rw [hP, hQ'] at h_app
        change (z : FractionRing (MvPolynomial (Fin t) k)) * coordBasePolyHom k t i Q =
          coordBasePolyHom k t i P
        rw [← h_app, div_mul_cancel₀ _ hQne]
      exists_of_eq := by
        intro x y h
        exact ⟨1, by simp [coordBasePolyHom_injective k t i (by simpa [halg] using h)]⟩ }

private lemma isRelPrime_map_fractionRing {A E : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [Field E] [Algebra A E] [IsFractionRing A E]
    {p q : A[X]} (hq : q ≠ 0) (hpq : IsRelPrime p q) :
    IsRelPrime (p.map (algebraMap A E)) (q.map (algebraMap A E)) := by
  intro d hdp hdq
  have hqmap : q.map (algebraMap A E) ≠ 0 :=
    Polynomial.map_ne_zero_iff (IsFractionRing.injective A E) |>.mpr hq
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hqmap hdq
  let _ : NormalizedGCDMonoid A := Classical.arbitrary _
  let d' := IsLocalization.integerNormalization (nonZeroDivisors A) d
  obtain ⟨a, ha, hd'⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) d
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  have hd'_ne : d' ≠ 0 := by
    intro h0
    have h0' : IsLocalization.integerNormalization (nonZeroDivisors A) d = 0 := h0
    rw [h0', Polynomial.map_zero, Algebra.smul_def] at hd'
    have hd'' : (algebraMap A E a) • d = 0 := by
      simpa [Algebra.smul_def] using hd'.symm
    rcases smul_eq_zero.mp hd'' with h | h
    · exact ha0 (IsFractionRing.injective A E (by simpa using h))
    · exact hd0 h
  let f := d'.primPart
  have hf_prim : f.IsPrimitive := Polynomial.isPrimitive_primPart d'
  have hc0 : d'.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hd'_ne
  have hassoc : Associated (f.map (algebraMap A E)) d := by
    have hmul : Polynomial.C (algebraMap A E d'.content) * f.map (algebraMap A E) =
        Polynomial.C (algebraMap A E a) * d := by
      rw [← Polynomial.map_C, ← Polynomial.map_mul, ← Polynomial.eq_C_content_mul_primPart]
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A E E[X],
        Polynomial.algebraMap_eq] at hd'
      exact hd'
    have hu1 : IsUnit (Polynomial.C (algebraMap A E d'.content)) :=
      Polynomial.isUnit_C.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A E)).mpr hc0).isUnit
    have hu2 : IsUnit (Polynomial.C (algebraMap A E a)) :=
      Polynomial.isUnit_C.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A E)).mpr ha0).isUnit
    exact (associated_unit_mul_left _ _ hu1).symm.trans
      ((Associated.of_eq hmul).trans (associated_unit_mul_left _ _ hu2))
  have hfp : f ∣ p :=
    hf_prim.dvd_of_fraction_map_dvd_fraction_map (hassoc.dvd.trans hdp)
  have hfq : f ∣ q :=
    hf_prim.dvd_of_fraction_map_dvd_fraction_map (hassoc.dvd.trans hdq)
  exact hassoc.isUnit_iff.mp (hf_prim.isUnit_iff_isUnit_map.mp (hpq hfp hfq))

private lemma coordRatFuncEquiv_map_coordPolyEquiv (i : Fin t) (P : MvPolynomial (Fin t) k) :
    coordRatFuncEquiv k t i
        (algebraMap (coordBaseField k t i)[X] (RatFunc (coordBaseField k t i))
          ((coordPolyEquiv k t i P).map (coordBasePolyHom k t i).toRingHom)) =
      algebraMap (MvPolynomial (Fin t) k) (FractionRing (MvPolynomial (Fin t) k)) P := by
  let ψ : MvPolynomial (Fin t) k →ₐ[k] FractionRing (MvPolynomial (Fin t) k) :=
    ((coordRatFuncEquiv k t i).restrictScalars k).toAlgHom.comp
      ((IsScalarTower.toAlgHom k (coordBaseField k t i)[X]
          (RatFunc (coordBaseField k t i))).comp
        ((Polynomial.mapAlgHom (coordBasePolyHom k t i)).comp
          (coordPolyEquiv k t i).toAlgHom))
  change ψ P = algebraMap (MvPolynomial (Fin t) k) (FractionRing (MvPolynomial (Fin t) k)) P
  have heq : ψ = IsScalarTower.toAlgHom k (MvPolynomial (Fin t) k)
      (FractionRing (MvPolynomial (Fin t) k)) := by
    apply MvPolynomial.algHom_ext
    intro m
    by_cases hm : m = i
    · subst hm
      simp only [ψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgEquiv.restrictScalars_apply, IsScalarTower.coe_toAlgHom',
        Polynomial.coe_mapAlgHom, coordPolyEquiv_X_self, Polynomial.map_X,
        RatFunc.algebraMap_X, coordRatFuncEquiv_X, MvPolynomial.fractionRingX_apply]
    · simp only [ψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgEquiv.restrictScalars_apply, IsScalarTower.coe_toAlgHom',
        Polynomial.coe_mapAlgHom, coordPolyEquiv_X_ne k t i ⟨m, hm⟩,
        Polynomial.map_C, RingHom.coe_coe, RatFunc.algebraMap_C]
      rw [← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
      simp [coordBasePolyHom, MvPolynomial.fractionRingX_apply]
  exact DFunLike.congr_fun heq P

/-- For any coprime polynomial representation `y = algebraMap P / algebraMap Q` (`Q ≠ 0`), the
`i`-th coordinate logarithmic height of `y` equals `max (P.degreeOf i) (Q.degreeOf i)`. -/
theorem coordLogHeight₁_div_eq_max_degreeOf (i : Fin t) {P Q : MvPolynomial (Fin t) k}
    (hQ : Q ≠ 0) (hpq : IsRelPrime P Q) :
    coordLogHeight₁ k t i
        (algebraMap (MvPolynomial (Fin t) k) (FractionRing (MvPolynomial (Fin t) k)) P /
          algebraMap (MvPolynomial (Fin t) k) (FractionRing (MvPolynomial (Fin t) k)) Q) =
      (max (P.degreeOf i) (Q.degreeOf i) : ℕ) := by
  let L := FractionRing (MvPolynomial (Fin t) k)
  let y : L := algebraMap _ L P / algebraMap _ L Q
  rcases eq_or_ne P 0 with rfl | hP
  · have hQu : IsUnit Q := hpq (dvd_zero Q) dvd_rfl
    have hQdeg : Q.degreeOf i = 0 := by
      rw [← natDegree_coordPolyEquiv k t i Q]
      exact Polynomial.natDegree_eq_zero_of_isUnit (hQu.map (coordPolyEquiv k t i))
    simp only [map_zero, zero_div, coordLogHeight₁_zero, MvPolynomial.degreeOf_zero,
      hQdeg, Nat.max_self, Nat.cast_zero]
  have hy_ne : y ≠ 0 := by
    simp only [y, ne_eq, div_eq_zero_iff]
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _),
      map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact not_or.mpr ⟨hP, hQ⟩
  let E := coordBaseField k t i
  let e := coordRatFuncEquiv k t i
  let f : RatFunc E := e.symm y
  have hf_ne : f ≠ 0 := by simp [f, hy_ne]
  have hlog : coordLogHeight₁ k t i y = Height.logHeight₁ f := by
    rw [coordLogHeight₁_def]
    have heq := (IsFunctionField.ratFunc E).logHeight1_algEquiv
      (isFunctionField_coordBaseField k t i) e f
    dsimp only at heq
    rw [← heq]
    simp [f]
  let P' : E[X] := (coordPolyEquiv k t i P).map (coordBasePolyHom k t i).toRingHom
  let Q' : E[X] := (coordPolyEquiv k t i Q).map (coordBasePolyHom k t i).toRingHom
  have hP'_ne : P' ≠ 0 := by
    rw [ne_eq, Polynomial.map_eq_zero_iff (coordBasePolyHom_injective k t i),
      EmbeddingLike.map_eq_zero_iff]
    exact hP
  have hQ'_ne : Q' ≠ 0 := by
    rw [ne_eq, Polynomial.map_eq_zero_iff (coordBasePolyHom_injective k t i),
      EmbeddingLike.map_eq_zero_iff]
    exact hQ
  have hf_eq : f = algebraMap E[X] (RatFunc E) P' / algebraMap E[X] (RatFunc E) Q' := by
    apply e.injective
    simp only [f, AlgEquiv.apply_symm_apply, map_div₀]
    rw [coordRatFuncEquiv_map_coordPolyEquiv, coordRatFuncEquiv_map_coordPolyEquiv]
  have hrel : IsRelPrime P' Q' := by
    let _ := (coordBasePolyHom k t i).toRingHom.toAlgebra
    have : IsFractionRing (MvPolynomial {j : Fin t // j ≠ i} k) E :=
      isFractionRing_coordBasePolyHom k t i
    have hq_ne' : coordPolyEquiv k t i Q ≠ 0 := by simp [hQ]
    have hpq' : IsRelPrime (coordPolyEquiv k t i P) (coordPolyEquiv k t i Q) := by
      intro d hdP hdQ
      have h1 : (coordPolyEquiv k t i).symm d ∣ P := by
        simpa using map_dvd (coordPolyEquiv k t i).symm.toRingHom hdP
      have h2 : (coordPolyEquiv k t i).symm d ∣ Q := by
        simpa using map_dvd (coordPolyEquiv k t i).symm.toRingHom hdQ
      have hu := hpq h1 h2
      simpa using RingHom.isUnit_map (coordPolyEquiv k t i).toRingHom hu
    exact isRelPrime_map_fractionRing hq_ne' hpq'
  have hnum_eq : f.num.natDegree = P'.natDegree := by
    have hdvd1 : f.num ∣ P' := by
      rw [hf_eq]
      exact RatFunc.num_div_dvd P' hQ'_ne
    have hm : f.num * Q' = P' * f.denom :=
      (RatFunc.num_mul_eq_mul_denom_iff hQ'_ne).mpr hf_eq
    have hdvd2 : P' ∣ f.num :=
      hrel.dvd_of_dvd_mul_right ⟨f.denom, hm⟩
    exact le_antisymm (Polynomial.natDegree_le_of_dvd hdvd1 hP'_ne)
      (Polynomial.natDegree_le_of_dvd hdvd2 (RatFunc.num_ne_zero hf_ne))
  have hdenom_eq : f.denom.natDegree = Q'.natDegree := by
    have hdvd1 : f.denom ∣ Q' := by
      rw [hf_eq]
      exact RatFunc.denom_div_dvd P' Q'
    have hm : f.num * Q' = P' * f.denom :=
      (RatFunc.num_mul_eq_mul_denom_iff hQ'_ne).mpr hf_eq
    have hdvd2 : Q' ∣ f.denom :=
      hrel.symm.dvd_of_dvd_mul_right ⟨f.num, by rw [mul_comm f.denom P', ← hm, mul_comm]⟩
    exact le_antisymm (Polynomial.natDegree_le_of_dvd hdvd1 hQ'_ne)
      (Polynomial.natDegree_le_of_dvd hdvd2 (RatFunc.denom_ne_zero f))
  have hP'_deg : P'.natDegree = P.degreeOf i := by
    rw [← natDegree_coordPolyEquiv k t i P]
    exact Polynomial.natDegree_map_eq_of_injective (coordBasePolyHom_injective k t i) _
  have hQ'_deg : Q'.natDegree = Q.degreeOf i := by
    rw [← natDegree_coordPolyEquiv k t i Q]
    exact Polynomial.natDegree_map_eq_of_injective (coordBasePolyHom_injective k t i) _
  rw [hlog, RatFunc.logHeight₁_eq_max_natDegree hf_ne, hnum_eq, hdenom_eq, hP'_deg, hQ'_deg]

variable {k t}

/-- **Coordinate degree bound**: if `y : FractionRing (MvPolynomial (Fin t) k)` has total
coordinate height `totalLogHeight₁ k t y ≤ B`, then `y` admits a coprime polynomial representation
`y = algebraMap P / algebraMap Q` (`Q ≠ 0`) with `P.degreeOf i ≤ ⌊B⌋₊` and `Q.degreeOf i ≤ ⌊B⌋₊`
for every coordinate `i : Fin t`. -/
theorem exists_coprime_mvPolynomial_deg_le_of_totalLogHeight₁_le
    {y : FractionRing (MvPolynomial (Fin t) k)} {B : ℝ} (hy : totalLogHeight₁ k t y ≤ B) :
    ∃ P Q : MvPolynomial (Fin t) k, Q ≠ 0 ∧ IsRelPrime P Q ∧
      y = algebraMap (MvPolynomial (Fin t) k) (FractionRing (MvPolynomial (Fin t) k)) P /
        algebraMap (MvPolynomial (Fin t) k) (FractionRing (MvPolynomial (Fin t) k)) Q ∧
      ∀ i : Fin t, P.degreeOf i ≤ ⌊B⌋₊ ∧ Q.degreeOf i ≤ ⌊B⌋₊ := by
  let A := MvPolynomial (Fin t) k
  refine ⟨IsFractionRing.num A y, (IsFractionRing.den A y : A),
    nonZeroDivisors.ne_zero (IsFractionRing.den A y).2,
    IsFractionRing.num_den_reduced A y, (IsFractionRing.mk'_num_den' A y).symm, fun i ↦ ?_⟩
  have hcoord : coordLogHeight₁ k t i y ≤ B :=
    (coordLogHeight₁_le_totalLogHeight₁ k t i y).trans hy
  have heq := coordLogHeight₁_div_eq_max_degreeOf k t i
    (P := IsFractionRing.num A y) (Q := (IsFractionRing.den A y : A))
    (nonZeroDivisors.ne_zero (IsFractionRing.den A y).2)
    (IsFractionRing.num_den_reduced A y)
  rw [IsFractionRing.mk'_num_den' A y] at heq
  rw [heq] at hcoord
  have hfloor : max ((IsFractionRing.num A y).degreeOf i)
      ((IsFractionRing.den A y : A).degreeOf i) ≤ ⌊B⌋₊ :=
    Nat.le_floor hcoord
  exact ⟨(le_max_left _ _).trans hfloor, (le_max_right _ _).trans hfloor⟩

end CoordinateHeights

/-! ### Northcott Finiteness for Multivariate Rational Function Fields -/

section NorthcottMvRatFunc

private theorem finite_setOf_mvPolynomial_degreeOf_le (k : Type*) [Field k] [Finite k]
    (t d : ℕ) :
    {R : MvPolynomial (Fin t) k | ∀ i : Fin t, R.degreeOf i ≤ d}.Finite := by
  classical
  let M : Set (Fin t →₀ ℕ) := {s : Fin t →₀ ℕ | ∀ i : Fin t, s i ≤ d}
  have hM : M.Finite := by
    let φ : M → (Fin t → Fin (d + 1)) := fun s i ↦ ⟨s.1 i, Nat.lt_succ_of_le (s.2 i)⟩
    have hφ : Function.Injective φ := by
      intro s₁ s₂ h
      ext i
      exact congrArg Fin.val (congrFun h i)
    exact Finite.of_injective φ hφ
  let Rbox : Set (MvPolynomial (Fin t) k) := {R | R.support ⊆ hM.toFinset}
  have hRbox : Rbox.Finite := by
    let ψ : Rbox → (hM.toFinset → k) := fun R s ↦ R.1.coeff s.1
    have hψ : Function.Injective ψ := by
      intro R₁ R₂ h
      ext s
      by_cases hs : s ∈ hM.toFinset
      · exact congrFun h ⟨s, hs⟩
      · have hs₁ : s ∉ R₁.1.support := fun hmem ↦ hs (R₁.2 hmem)
        have hs₂ : s ∉ R₂.1.support := fun hmem ↦ hs (R₂.2 hmem)
        rw [MvPolynomial.notMem_support_iff.mp hs₁, MvPolynomial.notMem_support_iff.mp hs₂]
    exact Finite.of_injective ψ hψ
  refine hRbox.subset fun R hR s hs ↦ ?_
  rw [Set.Finite.mem_toFinset]
  intro i
  exact (MvPolynomial.le_degreeOf_of_mem_support i hs).trans (hR i)

/-- **Northcott's theorem for `FractionRing (MvPolynomial (Fin t) k)` over a finite field**:
when `k` is finite, there are only finitely many elements of bounded `TauCeti.totalLogHeight₁`. -/
theorem northcott_totalLogHeight₁ (k : Type*) [Field k] [Finite k] (t : ℕ) :
    Northcott (totalLogHeight₁ k t) := by
  refine ⟨fun B ↦ ?_⟩
  let S : Set (MvPolynomial (Fin t) k) :=
    {R : MvPolynomial (Fin t) k | ∀ i : Fin t, R.degreeOf i ≤ ⌊B⌋₊}
  have hS : S.Finite := finite_setOf_mvPolynomial_degreeOf_le k t ⌊B⌋₊
  have hprod : (S ×ˢ S).Finite := hS.prod hS
  refine (hprod.image fun PQ : MvPolynomial (Fin t) k × MvPolynomial (Fin t) k ↦
      algebraMap (MvPolynomial (Fin t) k) (FractionRing (MvPolynomial (Fin t) k)) PQ.1 /
        algebraMap (MvPolynomial (Fin t) k) (FractionRing (MvPolynomial (Fin t) k)) PQ.2).subset
    fun y hy ↦ ?_
  obtain ⟨P, Q, -, -, hy_eq, hdeg⟩ := exists_coprime_mvPolynomial_deg_le_of_totalLogHeight₁_le hy
  exact ⟨(P, Q), ⟨fun i ↦ (hdeg i).1, fun i ↦ (hdeg i).2⟩, hy_eq.symm⟩

/-- Typeclass instance for `TauCeti.northcott_totalLogHeight₁`. -/
instance instNorthcottTotalLogHeight₁ (k : Type*) [Field k] [Finite k] (t : ℕ) :
    Northcott (totalLogHeight₁ k t) :=
  northcott_totalLogHeight₁ k t

end NorthcottMvRatFunc

/-! ### Finitely Generated Extensions and Finite-Extension Northcott Transfer -/

section FinitelyGeneratedExtensions

/-- **Transcendence basis extraction for finitely generated field extensions**: if `K / k` is
finitely generated and not algebraic, then `K` is a finite extension of a purely transcendental
subfield `L = k(b₀, …, b_{t-1})` (`1 ≤ t`, `b : Fin t → K` algebraically independent), and for
each coordinate `i : Fin t`, both `L` and `K` are algebraic function fields of one variable over the
complementary subfield `Eᵢ = k(bⱼ : j ≠ i)`. -/
theorem exists_algIndep_finiteDimensional_of_fg
    {k K : Type*} [Field k] [Field K] [Algebra k K]
    (hfg : (⊤ : IntermediateField k K).FG) (htr : ¬ Algebra.IsAlgebraic k K) :
    ∃ (t : ℕ) (b : Fin t → K),
      1 ≤ t ∧ AlgebraicIndependent k b ∧
      let L := IntermediateField.adjoin k (Set.range b)
      FiniteDimensional L K ∧
      (∃ e : L ≃ₐ[k] FractionRing (MvPolynomial (Fin t) k),
        ∀ i : Fin t, e ⟨b i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ =
          MvPolynomial.fractionRingX k (Fin t) i) ∧
      ∀ i : Fin t,
        let E := IntermediateField.adjoin k
          (Set.range (fun j : {j : Fin t // j ≠ i} ↦ b j.1))
        ∃ hEL : E ≤ L,
          let _ : Algebra E L := (IntermediateField.inclusion hEL).toRingHom.toAlgebra
          IsFunctionField E L ∧ IsFunctionField E K := by
  classical
  obtain ⟨S, hS⟩ := hfg
  have halg_top : Algebra.IsAlgebraic (⊤ : IntermediateField k K) K :=
    ⟨fun x ↦ isAlgebraic_algebraMap (⟨x, trivial⟩ : (⊤ : IntermediateField k K))⟩
  have halg_adj : Algebra.IsAlgebraic (IntermediateField.adjoin k (S : Set K)) K := by
    rwa [hS]
  have halg_sub : Algebra.IsAlgebraic (Algebra.adjoin k (S : Set K)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp halg_adj
  obtain ⟨T, hTS, hT⟩ := exists_isTranscendenceBasis_subset (R := k) (A := K) (S : Set K)
  have hTfin : T.Finite := S.finite_toSet.subset hTS
  let _ : Fintype T := hTfin.fintype
  let t : ℕ := Fintype.card T
  let eqv : Fin t ≃ T := (Fintype.equivFin T).symm
  let b : Fin t → K := fun i ↦ (eqv i : K)
  have hb_basis : IsTranscendenceBasis k b :=
    hT.comp_equiv eqv
  have hb : AlgebraicIndependent k b := hb_basis.1
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have hzero : t = 0 := by omega
    have hemp : IsEmpty (Fin t) := hzero ▸ inferInstance
    exact htr ((hb_basis.isEmpty_iff_isAlgebraic).mp hemp)
  let L := IntermediateField.adjoin k (Set.range b)
  have hLK_alg : Algebra.IsAlgebraic L K := hb_basis.isAlgebraic_field
  have hEss_kK : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp ⟨S, hS⟩
  have hEss_LK : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp k L K
  have hLK_fin : FiniteDimensional L K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  let e : L ≃ₐ[k] FractionRing (MvPolynomial (Fin t) k) := hb.aevalEquivField.symm
  have he_apply : ∀ i : Fin t,
      e ⟨b i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ =
        MvPolynomial.fractionRingX k (Fin t) i := by
    intro i
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    change b i = (hb.aevalEquivField (MvPolynomial.fractionRingX k (Fin t) i) : K)
    rw [MvPolynomial.fractionRingX_apply, hb.aevalEquivField_algebraMap_apply_coe,
      MvPolynomial.aeval_X]
  refine ⟨t, b, ht_pos, hb, hLK_fin, ⟨e, he_apply⟩, fun i ↦ ?_⟩
  let E := IntermediateField.adjoin k (Set.range (fun j : {j : Fin t // j ≠ i} ↦ b j.1))
  have hEL : E ≤ L := IntermediateField.adjoin_le_iff.mpr fun _ ⟨j, hj⟩ ↦
    hj ▸ IntermediateField.subset_adjoin k _ ⟨j.1, rfl⟩
  have h_compl : Transcendental E (b i) := by
    let s : Set (Fin t) := {j : Fin t | j ≠ i}
    have himg : b '' s = Set.range (fun j : {j : Fin t // j ≠ i} ↦ b j.1) := by
      ext x
      simp [s, Set.mem_image, Set.mem_range]
    have hcomp := IntermediateField.algebraicIndependent_adjoin_iff.mpr
      ((AlgebraicIndependent.iff_adjoin_image s).mp hb).2
    have htr' : Transcendental (IntermediateField.adjoin k (b '' s)) (b i) :=
      hcomp.transcendental ⟨i, by simp [s]⟩
    have hEeq : IntermediateField.adjoin k (b '' s) = E := by
      dsimp only [E]
      rw [himg]
    let eqvE : E ≃ₐ[k] IntermediateField.adjoin k (b '' s) :=
      IntermediateField.equivOfEq hEeq.symm
    intro halg
    apply htr'
    rw [isAlgebraic_iff_isIntegral] at halg ⊢
    obtain ⟨p, hp_mon, hp_eval⟩ := halg
    refine ⟨p.map eqvE.toRingHom, hp_mon.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hp_eval
  have hL_le_Ebi : ∀ c : L, (c : K) ∈ E⟮b i⟯ := by
    rintro ⟨y, hy⟩
    change y ∈ E⟮b i⟯
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨m, rfl⟩ := hz
      by_cases hm : m = i
      · subst hm
        exact IntermediateField.mem_adjoin_simple_self _ _
      · have hmem : b m ∈ E := IntermediateField.subset_adjoin k _ ⟨⟨m, hm⟩, rfl⟩
        exact IntermediateField.algebraMap_mem _ (⟨_, hmem⟩ : E)
    | algebraMap r =>
      have hr : algebraMap k K r = (algebraMap k E r : K) := rfl
      rw [hr]
      exact IntermediateField.algebraMap_mem _ (algebraMap k E r)
    | add y z _ _ hy hz => exact (E⟮b i⟯).add_mem hy hz
    | mul y z _ _ hy hz => exact (E⟮b i⟯).mul_mem hy hz
    | inv y _ hy => exact (E⟮b i⟯).inv_mem hy
  have hEbi_fin : FiniteDimensional E⟮b i⟯ K := by
    obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := L) (M := K))
    refine Module.Finite.of_fg_top ⟨s, eq_top_iff.mpr fun y _ ↦ ?_⟩
    have hy : y ∈ Submodule.span L (s : Set K) := hs ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun z _ ↦ z ∈ Submodule.span E⟮b i⟯ (s : Set K))
      (fun z hz ↦ Submodule.subset_span hz) (Submodule.zero_mem _)
      (fun _ _ _ _ hz₁ hz₂ ↦ Submodule.add_mem _ hz₁ hz₂) (fun c z _ hz ↦ ?_) hy
    let c' : E⟮b i⟯ := ⟨c.1, hL_le_Ebi c⟩
    change (c : K) * z ∈ Submodule.span E⟮b i⟯ (s : Set K)
    change c' • z ∈ Submodule.span E⟮b i⟯ (s : Set K)
    exact Submodule.smul_mem _ c' hz
  have hEK : IsFunctionField E K := IsFunctionField.of_finiteDimensional_adjoin h_compl
  let _ : Algebra E L := (IntermediateField.inclusion hEL).toRingHom.toAlgebra
  have : IsScalarTower E L K := .of_algebraMap_eq fun _ ↦ rfl
  have hEL_ff : IsFunctionField E L := hEK.of_isAlgebraic_top
  exact ⟨hEL, hEL_ff, hEK⟩

/-- **Northcott's property for finite extensions of multivariate rational function fields**:
if `k` is a finite field and `K` is a finite extension of `FractionRing (MvPolynomial (Fin t) k)`,
then the sum of the coordinate logarithmic heights `Height.logHeight₁` induced by
`TauCeti.isFunctionField_coordBaseField k t i` satisfies Northcott's finiteness property on `K`.
-/
theorem northcott_sum_logHeight₁_of_finiteDimensional_mvRatFunc
    (k : Type*) [Field k] [Finite k] (t : ℕ)
    {K : Type*} [Field K]
    [Algebra (FractionRing (MvPolynomial (Fin t) k)) K]
    [FiniteDimensional (FractionRing (MvPolynomial (Fin t) k)) K] :
    Northcott (fun x : K ↦ ∑ i : Fin t,
      let _ :=
        ((isFunctionField_coordBaseField k t i).finite_extension (E := K)).admissibleAbsValues;
      Height.logHeight₁ x) := by
  classical
  let L := FractionRing (MvPolynomial (Fin t) k)
  let H : K → ℝ := fun x ↦ ∑ i : Fin t,
    let _ :=
      ((isFunctionField_coordBaseField k t i).finite_extension (E := K)).admissibleAbsValues;
    Height.logHeight₁ x
  refine ⟨fun B ↦ ?_⟩
  let D : ℕ := Module.finrank L K
  let C : Set L := {c : L | totalLogHeight₁ k t c ≤ (D : ℝ) * max B 0}
  have hC : C.Finite := (northcott_totalLogHeight₁ k t).finite_le _
  let Fvecs : Set (Fin (D + 1) → L) := {f | ∀ j, f j ∈ C}
  have hFvecs : Fvecs.Finite := Set.Finite.pi' fun _ ↦ hC
  let polyOfVec : (Fin (D + 1) → L) → L[X] := fun f ↦
    ∑ j : Fin (D + 1), Polynomial.C (f j) * Polynomial.X ^ (j : ℕ)
  let Pset : Set L[X] := (polyOfVec '' Fvecs) ∩ {p | p ≠ 0}
  have hPset : Pset.Finite := (hFvecs.image polyOfVec).inter_of_left _
  refine (hPset.biUnion fun p _ ↦
      ((p.map (algebraMap L K)).roots.toFinset).finite_toSet).subset fun x hx ↦ ?_
  have hx' : H x ≤ B := hx
  let m := minpoly L x
  have hm_int : IsIntegral L x := Algebra.IsIntegral.isIntegral x
  have hm_ne : m ≠ 0 := minpoly.ne_zero hm_int
  have hm_deg : m.natDegree ≤ D := minpoly.natDegree_le x
  have hm_coeff : ∀ j : ℕ, m.coeff j ∈ C := by
    intro j
    have hcoord : ∀ i : Fin t, coordLogHeight₁ k t i (m.coeff j) ≤
        (m.natDegree : ℝ) *
          (let _ :=
            ((isFunctionField_coordBaseField k t i).finite_extension (E := K)).admissibleAbsValues;
            Height.logHeight₁ x) := fun i ↦
      (isFunctionField_coordBaseField k t i).logHeight1_minpoly_coeff_le_of_finite x j
    have hsum : totalLogHeight₁ k t (m.coeff j) ≤ (m.natDegree : ℝ) * H x := by
      rw [totalLogHeight₁_def]
      calc
        ∑ i : Fin t, coordLogHeight₁ k t i (m.coeff j) ≤
            ∑ i : Fin t, (m.natDegree : ℝ) *
              (let _ :=
                ((isFunctionField_coordBaseField k t i).finite_extension
                  (E := K)).admissibleAbsValues;
                Height.logHeight₁ x) := Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (m.natDegree : ℝ) * H x := by rw [← Finset.mul_sum]
    have hHx_nn : 0 ≤ H x :=
      Finset.sum_nonneg fun i _ ↦
        @Height.zero_le_logHeight₁ K _
          ((isFunctionField_coordBaseField k t i).finite_extension (E := K)).admissibleAbsValues x
    calc
      totalLogHeight₁ k t (m.coeff j) ≤ (m.natDegree : ℝ) * H x := hsum
      _ ≤ (D : ℝ) * H x :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_deg) hHx_nn
      _ ≤ (D : ℝ) * max B 0 :=
        mul_le_mul_of_nonneg_left (hx'.trans (le_max_left B 0)) (Nat.cast_nonneg D)
  have hm_mem : m ∈ Pset := by
    refine ⟨⟨fun j : Fin (D + 1) ↦ m.coeff j, fun j ↦ hm_coeff j, ?_⟩, hm_ne⟩
    have hsum := Polynomial.as_sum_range_C_mul_X_pow' m (Nat.lt_succ_of_le hm_deg)
    rw [← Fin.sum_univ_eq_sum_range] at hsum
    exact hsum.symm
  have hx_root : x ∈ ((m.map (algebraMap L K)).roots.toFinset : Set K) := by
    rw [Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots (Polynomial.map_ne_zero hm_ne)]
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap, minpoly.aeval]
  exact Set.mem_biUnion hm_mem hx_root

/-- **Northcott's property for arbitrary finitely generated transcendental extensions of finite
fields**: every finitely generated extension `K / k` over a finite field `k` that is not algebraic
admits a finite family of one-variable function-field subfields `Eᵢ ⊆ K` (`1 ≤ t`) whose sum of
logarithmic Weil heights satisfies Northcott's finiteness property on `K`. -/
theorem exists_northcott_sum_logHeight₁_of_fg
    {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]
    (hfg : (⊤ : IntermediateField k K).FG) (htr : ¬ Algebra.IsAlgebraic k K) :
    ∃ (t : ℕ) (b : Fin t → K) (hK : ∀ i : Fin t,
      IsFunctionField (IntermediateField.adjoin k
        (Set.range (fun j : {j : Fin t // j ≠ i} ↦ b j.1))) K),
      1 ≤ t ∧ AlgebraicIndependent k b ∧
        Northcott (fun x : K ↦ ∑ i : Fin t,
          let _ := (hK i).admissibleAbsValues;
          Height.logHeight₁ x) := by
  obtain ⟨t, b, ht_pos, hb, hLK_fin, ⟨e, he_apply⟩, h_coord⟩ :=
    exists_algIndep_finiteDimensional_of_fg hfg htr
  let L := IntermediateField.adjoin k (Set.range b)
  let L₀ := FractionRing (MvPolynomial (Fin t) k)
  let _ : Algebra L₀ K := (L.val.comp e.symm.toAlgHom).toRingHom.toAlgebra
  have h_fin_L₀K : FiniteDimensional L₀ K := by
    let _ : Algebra L₀ L := e.symm.toRingHom.toAlgebra
    have : IsScalarTower L₀ L K := .of_algebraMap_eq fun _ ↦ rfl
    have : FiniteDimensional L₀ L := finiteDimensional_of_ringEquiv e.symm.toRingEquiv fun _ ↦ rfl
    exact Module.Finite.trans L K
  have hN₀ : Northcott (fun x : K ↦ ∑ i : Fin t,
      @Height.logHeight₁ K _
        ((isFunctionField_coordBaseField k t i).finite_extension (E := K)).admissibleAbsValues x) :=
    northcott_sum_logHeight₁_of_finiteDimensional_mvRatFunc k t (K := K)
  let hK : ∀ i : Fin t, IsFunctionField (IntermediateField.adjoin k
      (Set.range (fun j : {j : Fin t // j ≠ i} ↦ b j.1))) K :=
    fun i ↦ (h_coord i).2.2
  refine ⟨t, b, hK, ht_pos, hb, ?_⟩
  have h_eq : (fun x : K ↦ ∑ i : Fin t,
        let _ := (hK i).admissibleAbsValues;
        Height.logHeight₁ x) =
      (fun x : K ↦ ∑ i : Fin t,
        @Height.logHeight₁ K _
          ((isFunctionField_coordBaseField k t i).finite_extension (E := K)).admissibleAbsValues
          x) := by
    ext x
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let E := IntermediateField.adjoin k (Set.range (fun j : {j : Fin t // j ≠ i} ↦ b j.1))
    let E₀ := coordBaseField k t i
    have he_mem : ∀ c : E₀, ((e.symm c.1 : L) : K) ∈ E := by
      rintro ⟨y, hy⟩
      change ((e.symm y : L) : K) ∈ E
      induction hy using IntermediateField.adjoin_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        have himg : e.symm (MvPolynomial.fractionRingX k (Fin t) j.1) =
            ⟨b j.1, IntermediateField.subset_adjoin k _ ⟨j.1, rfl⟩⟩ := by
          rw [← he_apply j.1, AlgEquiv.symm_apply_apply]
        change ((e.symm (MvPolynomial.fractionRingX k (Fin t) j.1) : L) : K) ∈ E
        rw [himg]
        exact IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
      | algebraMap r =>
        have hcomm : ((e.symm (algebraMap k L₀ r) : L) : K) = algebraMap k K r := by
          rw [AlgEquiv.commutes]
          rfl
        rw [hcomm]
        exact E.algebraMap_mem r
      | add y z _ _ hy hz =>
        change ((e.symm (y + z) : L) : K) ∈ E
        rw [map_add]
        exact E.add_mem hy hz
      | mul y z _ _ hy hz =>
        change ((e.symm (y * z) : L) : K) ∈ E
        rw [map_mul]
        exact E.mul_mem hy hz
      | inv y _ hy =>
        change ((e.symm y⁻¹ : L) : K) ∈ E
        rw [map_inv₀]
        exact E.inv_mem hy
    have he_mem_inv : ∀ c : E, e ⟨c.1, (h_coord i).1 c.2⟩ ∈ E₀ := by
      rintro ⟨y, hy⟩
      change e ⟨y, (h_coord i).1 hy⟩ ∈ E₀
      induction hy using IntermediateField.adjoin_induction with
      | mem z hz =>
        obtain ⟨j, rfl⟩ := hz
        change e ⟨b j.1, IntermediateField.subset_adjoin k _ ⟨j.1, rfl⟩⟩ ∈ E₀
        rw [he_apply j.1]
        exact IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
      | algebraMap r =>
        have hcomm : e ⟨algebraMap k K r, L.algebraMap_mem r⟩ = algebraMap k L₀ r := by
          have : (⟨algebraMap k K r, L.algebraMap_mem r⟩ : L) = algebraMap k L r := rfl
          rw [this, AlgEquiv.commutes]
        rw [hcomm]
        exact E₀.algebraMap_mem r
      | add y z _ _ hy hz =>
        have h1 : (⟨y + z, (h_coord i).1 (E.add_mem ‹_› ‹_›)⟩ : L) =
            ⟨y, (h_coord i).1 ‹_›⟩ + ⟨z, (h_coord i).1 ‹_›⟩ := rfl
        change e ⟨y + z, (h_coord i).1 (E.add_mem ‹_› ‹_›)⟩ ∈ E₀
        rw [h1, map_add]
        exact E₀.add_mem hy hz
      | mul y z _ _ hy hz =>
        have h1 : (⟨y * z, (h_coord i).1 (E.mul_mem ‹_› ‹_›)⟩ : L) =
            ⟨y, (h_coord i).1 ‹_›⟩ * ⟨z, (h_coord i).1 ‹_›⟩ := rfl
        change e ⟨y * z, (h_coord i).1 (E.mul_mem ‹_› ‹_›)⟩ ∈ E₀
        rw [h1, map_mul]
        exact E₀.mul_mem hy hz
      | inv y _ hy =>
        have h1 : (⟨y⁻¹, (h_coord i).1 (E.inv_mem ‹_›)⟩ : L) = (⟨y, (h_coord i).1 ‹_›⟩)⁻¹ := rfl
        change e ⟨y⁻¹, (h_coord i).1 (E.inv_mem ‹_›)⟩ ∈ E₀
        rw [h1, map_inv₀]
        exact E₀.inv_mem hy
    let σ : E₀ ≃+* E :=
      { toFun := fun c ↦ ⟨(e.symm c.1 : L), he_mem c⟩
        invFun := fun c ↦ ⟨e ⟨c.1, (h_coord i).1 c.2⟩, he_mem_inv c⟩
        left_inv := fun c ↦ Subtype.ext (by simp)
        right_inv := fun c ↦ Subtype.ext (by simp)
        map_mul' := fun x y ↦ Subtype.ext (by simp)
        map_add' := fun x y ↦ Subtype.ext (by simp) }
    have hcomm : ∀ c : E,
        RingEquiv.refl K (algebraMap E K c) = algebraMap E₀ K (σ.symm c) := by
      rintro ⟨y, hy⟩
      change y = ((e.symm (e ⟨y, (h_coord i).1 hy⟩) : L) : K)
      rw [AlgEquiv.symm_apply_apply]
    have hlog :=
      (hK i).logHeight1_equivOfRingEquiv
        ((isFunctionField_coordBaseField k t i).finite_extension (E := K))
        σ.symm (RingEquiv.refl K) hcomm x
    dsimp only [RingEquiv.refl_apply] at hlog ⊢
    exact hlog.symm
  rw [h_eq]
  exact hN₀

end FinitelyGeneratedExtensions

/-! ### Domain-Authentic Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma degreeOf_X_zero_add_X_one (i : Fin 2) :
    (MvPolynomial.X (0 : Fin 2) + MvPolynomial.X (1 : Fin 2) :
      MvPolynomial (Fin 2) (ZMod 2)).degreeOf i = 1 := by
  let P : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 + MvPolynomial.X 1
  rw [← natDegree_coordPolyEquiv (ZMod 2) 2 i P]
  change (coordPolyEquiv (ZMod 2) 2 i (MvPolynomial.X 0 + MvPolynomial.X 1)).natDegree = 1
  rw [map_add]
  fin_cases i
  · change (coordPolyEquiv (ZMod 2) 2 0 (MvPolynomial.X 0) +
      coordPolyEquiv (ZMod 2) 2 0 (MvPolynomial.X 1)).natDegree = 1
    have h1 : coordPolyEquiv (ZMod 2) 2 0 (MvPolynomial.X 1) =
        Polynomial.C (MvPolynomial.X ⟨1, by decide⟩) :=
      coordPolyEquiv_X_ne (ZMod 2) 2 0 ⟨1, by decide⟩
    rw [coordPolyEquiv_X_self, h1, Polynomial.natDegree_X_add_C]
  · change (coordPolyEquiv (ZMod 2) 2 1 (MvPolynomial.X 0) +
      coordPolyEquiv (ZMod 2) 2 1 (MvPolynomial.X 1)).natDegree = 1
    have h0 : coordPolyEquiv (ZMod 2) 2 1 (MvPolynomial.X 0) =
        Polynomial.C (MvPolynomial.X ⟨0, by decide⟩) :=
      coordPolyEquiv_X_ne (ZMod 2) 2 1 ⟨0, by decide⟩
    rw [h0, coordPolyEquiv_X_self, add_comm, Polynomial.natDegree_X_add_C]

/-- Positive Northcott witness on `FractionRing (MvPolynomial (Fin 2) (ZMod 2))` together with an
explicit nonzero height computation `totalLogHeight₁ (X₀ + X₁) = 2`. -/
theorem northcott_totalLogHeight₁_zmod_two_fin_two :
    Northcott (totalLogHeight₁ (ZMod 2) 2) ∧
      totalLogHeight₁ (ZMod 2) 2
        (MvPolynomial.fractionRingX (ZMod 2) (Fin 2) 0 +
          MvPolynomial.fractionRingX (ZMod 2) (Fin 2) 1) = 2 := by
  refine ⟨northcott_totalLogHeight₁ (ZMod 2) 2, ?_⟩
  let P : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0 + MvPolynomial.X 1
  have hrel : IsRelPrime P 1 := fun _ _ hd1 ↦ isUnit_of_dvd_one hd1
  have hxy : MvPolynomial.fractionRingX (ZMod 2) (Fin 2) 0 +
      MvPolynomial.fractionRingX (ZMod 2) (Fin 2) 1 =
      algebraMap (MvPolynomial (Fin 2) (ZMod 2))
        (FractionRing (MvPolynomial (Fin 2) (ZMod 2))) P /
      algebraMap (MvPolynomial (Fin 2) (ZMod 2))
        (FractionRing (MvPolynomial (Fin 2) (ZMod 2))) 1 := by
    rw [map_one, div_one]
    change MvPolynomial.fractionRingX (ZMod 2) (Fin 2) 0 +
        MvPolynomial.fractionRingX (ZMod 2) (Fin 2) 1 =
      algebraMap (MvPolynomial (Fin 2) (ZMod 2))
        (FractionRing (MvPolynomial (Fin 2) (ZMod 2)))
        (MvPolynomial.X 0 + MvPolynomial.X 1)
    rw [map_add, MvPolynomial.fractionRingX_apply, MvPolynomial.fractionRingX_apply]
  rw [hxy, totalLogHeight₁_def, Fin.sum_univ_two,
    coordLogHeight₁_div_eq_max_degreeOf (ZMod 2) 2 0 one_ne_zero hrel,
    coordLogHeight₁_div_eq_max_degreeOf (ZMod 2) 2 1 one_ne_zero hrel]
  have h0 : P.degreeOf 0 = 1 := degreeOf_X_zero_add_X_one 0
  have h1 : P.degreeOf 1 = 1 := degreeOf_X_zero_add_X_one 1
  rw [h0, h1]
  norm_num

/-- Sharpness witness: over an infinite constant field `ℚ`, `TauCeti.totalLogHeight₁` does not
satisfy Northcott's property. -/
theorem not_northcott_totalLogHeight₁_rat_fin_two : ¬ Northcott (totalLogHeight₁ ℚ 2) := by
  intro hN
  have hfin : (Set.range (fun c : ℚ ↦
      algebraMap ℚ (FractionRing (MvPolynomial (Fin 2) ℚ)) c)).Finite := by
    refine (hN.finite_le 0).subset ?_
    rintro _ ⟨c, rfl⟩
    simp only [Set.mem_ofPred_eq]
    have hc : (@algebraMap ℚ (FractionRing (MvPolynomial (Fin 2) ℚ)) _ _
          DivisionRing.toRatAlgebra c) =
        (@algebraMap ℚ (FractionRing (MvPolynomial (Fin 2) ℚ)) _ _
          OreLocalization.instAlgebra c) := by
      exact DFunLike.congr_fun (RingHom.ext_rat _ _) c
    rw [hc]
    exact (totalLogHeight₁_algebraMap ℚ 2 c).le
  exact Infinite.not_finite ((Set.finite_range_iff
    (FaithfulSMul.algebraMap_injective ℚ _)).mp hfin)

/-- Positive finite-extension witness in characteristic `2` (inseparable quadratic extension
`𝔽₂(X₀, X₁)(√X₀)`): `northcott_sum_logHeight₁_of_finiteDimensional_mvRatFunc` applies directly to
the degree-`2` purely inseparable extension `AdjoinRoot (X² - X₀)` over
`FractionRing (MvPolynomial (Fin 2) (ZMod 2))`. -/
theorem northcott_inseparable_quadratic_zmod_two :
    ∃ (p : (FractionRing (MvPolynomial (Fin 2) (ZMod 2)))[X])
      (_ : Fact (Irreducible p)) (_ : FiniteDimensional
        (FractionRing (MvPolynomial (Fin 2) (ZMod 2))) (AdjoinRoot p)),
      p.natDegree = 2 ∧
        Northcott (fun x : AdjoinRoot p ↦ ∑ i : Fin 2,
          let _ :=
            ((isFunctionField_coordBaseField (ZMod 2) 2 i).finite_extension
              (E := AdjoinRoot p)).admissibleAbsValues;
          Height.logHeight₁ x) := by
  let L := FractionRing (MvPolynomial (Fin 2) (ZMod 2))
  let x₀ : L := MvPolynomial.fractionRingX (ZMod 2) (Fin 2) 0
  let p : L[X] := Polynomial.X ^ 2 - Polynomial.C x₀
  have hirr : Irreducible p := by
    have hdeg2 : p.natDegree = 2 := Polynomial.natDegree_X_pow_sub_C (a := x₀) (n := 2)
    refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot
      (by rw [hdeg2]; simp) ?_
    rintro y hy
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hy
    obtain ⟨P, Q, hQ, -, hy_eq, -⟩ :=
      exists_coprime_mvPolynomial_deg_le_of_totalLogHeight₁_le
        (le_refl (totalLogHeight₁ (ZMod 2) 2 y))
    have hPQ : P ^ 2 = MvPolynomial.X 0 * Q ^ 2 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 2) (ZMod 2)) L
      rw [map_pow, map_mul, map_pow]
      have hy' : (algebraMap _ L P) ^ 2 = x₀ * (algebraMap _ L Q) ^ 2 := by
        have hQne : algebraMap (MvPolynomial (Fin 2) (ZMod 2)) L Q ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ
        calc
          (algebraMap _ L P) ^ 2 = (y * algebraMap _ L Q) ^ 2 := by
            rw [hy_eq, div_mul_cancel₀ _ hQne]
          _ = y ^ 2 * (algebraMap _ L Q) ^ 2 := mul_pow _ _ 2
          _ = x₀ * (algebraMap _ L Q) ^ 2 := by rw [hy]
      simpa [x₀, MvPolynomial.fractionRingX_apply] using hy'
    have hPQ_deg : (P ^ 2).degreeOf 0 = (MvPolynomial.X 0 * Q ^ 2).degreeOf 0 :=
      congrArg (MvPolynomial.degreeOf 0) hPQ
    have hP_deg : (P ^ 2).degreeOf 0 = 2 * P.degreeOf 0 := by
      rw [← natDegree_coordPolyEquiv (ZMod 2) 2 0 (P ^ 2), map_pow,
        Polynomial.natDegree_pow, natDegree_coordPolyEquiv]
    have hQ_deg : (MvPolynomial.X 0 * Q ^ 2).degreeOf 0 = 1 + 2 * Q.degreeOf 0 := by
      rw [← natDegree_coordPolyEquiv (ZMod 2) 2 0 (MvPolynomial.X 0 * Q ^ 2),
        map_mul, map_pow, coordPolyEquiv_X_self,
        Polynomial.natDegree_mul Polynomial.X_ne_zero
          (pow_ne_zero 2 (by simp [hQ])),
        Polynomial.natDegree_X, Polynomial.natDegree_pow, natDegree_coordPolyEquiv]
    omega
  have : Fact (Irreducible p) := ⟨hirr⟩
  have hmon : p.Monic := Polynomial.monic_X_pow_sub_C x₀ (by norm_num)
  have hfin : FiniteDimensional L (AdjoinRoot p) := hmon.finite_adjoinRoot
  exact ⟨p, ⟨hirr⟩, hfin, Polynomial.natDegree_X_pow_sub_C (a := x₀) (n := 2),
    northcott_sum_logHeight₁_of_finiteDimensional_mvRatFunc (ZMod 2) 2⟩

end Witnesses

end Height
