/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Continuous One-Parameter Subgroups of the Idele Group and the Archimedean Euler Derivation

Let `K` be a number field. This file classifies continuous one-parameter subgroups
`γ : ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K`, constructs the canonical radial idele section of the idele norm,
and studies the continuous Archimedean Euler derivation on `𝓢(mixedSpace K, ℂ)`.

## Main definitions

* `NumberField.AdelicTheta.Global.OneParamSubgroup`: continuous homomorphisms
  `ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K`.
* `NumberField.AdelicTheta.Global.posRealExp`, `NumberField.AdelicTheta.Global.posRealLog`:
  the exponential and logarithm between `ℝ` and `ℝ≥0ˣ`.
* `NumberField.AdelicTheta.Global.mixedExp`, `NumberField.AdelicTheta.Global.mixedTrace`:
  componentwise exponential and trace functional `∑_{w real} X_w + ∑_{w complex} 2 Re(X_w)` on
  `mixedSpace K`.
* `NumberField.AdelicTheta.Global.OneParamSubgroup.generator`: the unique infinitesimal generator
  `X ∈ mixedSpace K` of a continuous one-parameter subgroup.
* `NumberField.AdelicTheta.Global.radialIdele`,
  `NumberField.AdelicTheta.Global.radialIdeleClassSection`: the canonical radial section of
  `ideleNorm` and `ideleClassNorm`.
* `NumberField.AdelicTheta.Global.mixedSpaceEulerDeriv`: the continuous `ℂ`-linear Euler
  derivation `g ↦ (x ↦ fderiv ℝ g x (X * x))` on `𝓢(mixedSpace K, ℂ)`.

## Main results

* `NumberField.AdelicTheta.Global.OneParamSubgroup.toFiniteIdele_eq_one`: triviality of finite
  components.
* `NumberField.AdelicTheta.Global.OneParamSubgroup.ringEquiv_mixedSpace_posRealExp` and
  `NumberField.AdelicTheta.Global.OneParamSubgroup.generator_unique`: classification of continuous
  one-parameter subgroups via `mixedExp (u • γ.generator)`.
* `NumberField.AdelicTheta.Global.OneParamSubgroup.coe_ideleNorm_posRealExp`: the idele norm along
  `γ` is `exp (u * mixedTrace γ.generator)`.
* `NumberField.AdelicTheta.Global.ideleNorm_radialIdele`,
  `NumberField.AdelicTheta.Global.radialIdele_generator`,
  `NumberField.AdelicTheta.Global.mixedTrace_radialIdele_generator`: properties of the radial
  section.
* `NumberField.AdelicTheta.Global.iteratedDeriv_comp_mixedExp`: iterated derivatives along the
  exponential flow are given by iterates of `mixedSpaceEulerDeriv X`.
* `NumberField.AdelicTheta.Global.integral_mixedSpaceEulerDeriv` and
  `NumberField.AdelicTheta.Global.mixedFourier_mixedSpaceEulerDeriv_zero`: integration by parts
  identity for the Euler derivation on `mixedSpace K`.
-/

public section
noncomputable section

open IsDedekindDomain MeasureTheory Module NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped ComplexConjugate NNReal SchwartzMap Topology

namespace NumberField.AdelicTheta.Global

/-- Local `Fintype` instance on real infinite places via classical decidability. -/
noncomputable local instance instFintypeIsRealOneParam {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // w.IsReal} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-- Local `Fintype` instance on complex infinite places via classical decidability. -/
noncomputable local instance instFintypeIsComplexOneParam {K : Type*} [Field K] [NumberField K] :
    Fintype {w : InfinitePlace K // w.IsComplex} :=
  @Subtype.fintype _ _ (fun _ ↦ Classical.propDecidable _) inferInstance

/-! ### Exponential and logarithm on `ℝ≥0ˣ` -/

/-- The exponential map `ℝ → ℝ≥0ˣ`, sending `u` to `exp u` as a positive real unit. -/
def posRealExp (u : ℝ) : ℝ≥0ˣ :=
  Units.mk0 (Real.toNNReal (Real.exp u)) (fun h ↦
    (Real.exp_pos u).ne' <| by
      simpa [Real.coe_toNNReal _ (Real.exp_pos u).le] using congrArg NNReal.toReal h)

/-- The logarithm map `ℝ≥0ˣ → ℝ`, sending a positive real unit `t` to `Real.log t`. -/
def posRealLog (t : ℝ≥0ˣ) : ℝ :=
  Real.log ((t : ℝ≥0) : ℝ)

/-- Coercion of `posRealExp u` to `ℝ` equals `Real.exp u`. -/
@[simp]
theorem coe_posRealExp (u : ℝ) : ((posRealExp u : ℝ≥0) : ℝ) = Real.exp u := by
  simp [posRealExp, Real.coe_toNNReal _ (Real.exp_pos u).le]

/-- `posRealExp` maps `0` to `1`. -/
@[simp]
theorem posRealExp_zero : posRealExp 0 = 1 :=
  Units.ext <| NNReal.eq <| by simp

/-- `posRealExp` converts addition in `ℝ` into multiplication in `ℝ≥0ˣ`. -/
theorem posRealExp_add (u v : ℝ) : posRealExp (u + v) = posRealExp u * posRealExp v :=
  Units.ext <| NNReal.eq <| by simp [Real.exp_add]

/-- `posRealExp` maps negation in `ℝ` to multiplicative inversion in `ℝ≥0ˣ`. -/
theorem posRealExp_neg (u : ℝ) : posRealExp (-u) = (posRealExp u)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by rw [← posRealExp_add, neg_add_cancel, posRealExp_zero]

/-- The positive real exponential `posRealExp` is continuous. -/
@[continuity, fun_prop]
theorem continuous_posRealExp : Continuous posRealExp := by
  have hval : Continuous fun u : ℝ ↦ (posRealExp u : ℝ≥0) := by
    have heq : (fun u : ℝ ↦ (posRealExp u : ℝ≥0)) = fun u ↦ Real.toNNReal (Real.exp u) :=
      funext fun u ↦ by simp [posRealExp]
    rw [heq]
    exact continuous_real_toNNReal.comp Real.continuous_exp
  refine Units.continuous_iff.mpr ⟨hval, ?_⟩
  have hinv : (fun u : ℝ ↦ (((posRealExp u)⁻¹ : ℝ≥0ˣ) : ℝ≥0)) =
      fun u ↦ (posRealExp (-u) : ℝ≥0) :=
    funext fun u ↦ congrArg Units.val (posRealExp_neg u).symm
  change Continuous fun u : ℝ ↦ (((posRealExp u)⁻¹ : ℝ≥0ˣ) : ℝ≥0)
  rw [hinv]
  exact hval.comp continuous_neg

/-- The positive real logarithm `posRealLog` is continuous. -/
@[continuity, fun_prop]
theorem continuous_posRealLog : Continuous posRealLog := by
  have h : posRealLog = fun t : ℝ≥0ˣ ↦
      Real.log (⟨((t : ℝ≥0) : ℝ), (NNReal.coe_pos.mpr t.ne_zero.bot_lt).ne'⟩ :
        {x : ℝ // x ≠ 0}) := rfl
  rw [h]
  exact Real.continuous_log.comp
    ((NNReal.continuous_coe.comp Units.continuous_val).subtype_mk fun t ↦
      (NNReal.coe_pos.mpr t.ne_zero.bot_lt).ne')

/-- `posRealExp` is a left inverse to `posRealLog`. -/
@[simp]
theorem posRealExp_posRealLog (t : ℝ≥0ˣ) : posRealExp (posRealLog t) = t :=
  Units.ext <| NNReal.eq <| by
    rw [coe_posRealExp, posRealLog, Real.exp_log (NNReal.coe_pos.mpr t.ne_zero.bot_lt)]

/-- `posRealLog` is a left inverse to `posRealExp`. -/
@[simp]
theorem posRealLog_posRealExp (u : ℝ) : posRealLog (posRealExp u) = u := by
  rw [posRealLog, coe_posRealExp, Real.log_exp]

/-- Explicit formula for `posRealLog` in terms of `Real.log`. -/
theorem posRealLog_eq_realLog (t : ℝ≥0ˣ) : posRealLog t = Real.log ((t : ℝ≥0) : ℝ) := by
  rw [posRealLog]

/-- `posRealLog` maps multiplicative inversion in `ℝ≥0ˣ` to negation in `ℝ`. -/
@[simp]
theorem posRealLog_inv (t : ℝ≥0ˣ) : posRealLog t⁻¹ = -posRealLog t := by
  rw [posRealLog_eq_realLog, posRealLog_eq_realLog, Units.val_inv_eq_inv_val, NNReal.coe_inv,
    Real.log_inv]

/-! ### Continuous one-parameter subgroups of `IdeleGroup (𝓞 K) K` -/

/-- A continuous one-parameter subgroup of the idele group of a number field `K`. -/
abbrev OneParamSubgroup (K : Type*) [Field K] [NumberField K] :=
  ContinuousMonoidHom ℝ≥0ˣ (IdeleGroup (𝓞 K) K)

section OneParamFinite

variable {K : Type*} [Field K] [NumberField K]

/-- Every continuous map from `ℝ` to `(v.adicCompletion K)ˣ` sending `0` to `1` is identically
`1`. -/
private lemma continuous_real_to_adicCompletion_units_eq_one (v : HeightOneSpectrum (𝓞 K))
    (φ : ℝ → (v.adicCompletion K)ˣ) (hφ_cont : Continuous φ) (hφ_zero : φ 0 = 1) (u : ℝ) :
    φ u = 1 := by
  have hval_cont : Continuous fun t : ℝ ↦
      ((φ t : (v.adicCompletion K)ˣ) : v.adicCompletion K) :=
    Units.continuous_val.comp hφ_cont
  have hlt (r : (Valued.v (R := v.adicCompletion K)).ValueGroup₀) (hr : r ≠ 0) :
      (Valued.v (R := v.adicCompletion K)).restrict
        (((φ u : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) < r := by
    let S : Set ℝ :=
      {t : ℝ | (Valued.v (R := v.adicCompletion K)).restrict
        (((φ t : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) < r}
    have hS_clopen : IsClopen S :=
      (Valued.isClopen_ball (v.adicCompletion K) r).preimage (hval_cont.sub continuous_const)
    have h0 : (0 : ℝ) ∈ S := by
      change (Valued.v (R := v.adicCompletion K)).restrict
        (((φ 0 : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1) < r
      rw [hφ_zero, Units.val_one, sub_self, map_zero]
      exact zero_lt_iff.mpr hr
    have huniv := (isClopen_iff.mp hS_clopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, h0⟩)
    have hu : u ∈ S := by rw [huniv]; trivial
    exact hu
  refine Units.ext <| sub_eq_zero.mp <| by_contra fun hne ↦ ?_
  exact lt_irrefl _ (hlt _ ((Valuation.ne_zero_iff _).mpr hne))

/-- **Every continuous one-parameter subgroup of the idele group has trivial finite component.** -/
theorem OneParamSubgroup.toFiniteIdele_eq_one (γ : OneParamSubgroup K) (t : ℝ≥0ˣ) :
    IdeleGroup.toFiniteIdele (𝓞 K) K (γ t) = 1 := by
  refine Units.ext <| FiniteAdeleRing.ext K fun v ↦ ?_
  rw [IdeleGroup.coe_toFiniteIdele, Units.val_one, ← HeightOneSpectrum.coe_ideleFiniteCoord]
  have hcoord_cont : Continuous (fun x : IdeleGroup (𝓞 K) K ↦ v.ideleFiniteCoord x) := by
    have heq : (fun x : IdeleGroup (𝓞 K) K ↦ v.ideleFiniteCoord x) =
        fun x ↦ (IdeleGroup.localUnitsEquiv (𝓞 K) K x).2 v :=
      funext fun x ↦ (IdeleGroup.localUnitsEquiv_apply_snd x v).symm
    rw [heq]
    exact (RestrictedProduct.continuous_eval v).comp
      (continuous_snd.comp (IdeleGroup.localUnitsEquiv (𝓞 K) K).continuous)
  let φ : ℝ → (v.adicCompletion K)ˣ := fun u ↦ v.ideleFiniteCoord (γ (posRealExp u))
  have ht : v.ideleFiniteCoord (γ t) = 1 := by
    simpa [φ] using continuous_real_to_adicCompletion_units_eq_one v φ
      (hcoord_cont.comp (γ.continuous.comp continuous_posRealExp)) (by simp [φ]) (posRealLog t)
  rw [ht, Units.val_one]; rfl

end OneParamFinite

/-! ### Mixed-space exponential and trace -/

section MixedExp

variable {K : Type*} [Field K]

/-- The componentwise exponential map on `mixedSpace K`, applying `Real.exp` at real places and
`Complex.exp` at complex places. -/
def mixedExp (x : mixedSpace K) : mixedSpace K :=
  (fun w ↦ Real.exp (x.1 w), fun w ↦ Complex.exp (x.2 w))

/-- Real-place coordinate of `mixedExp x`. -/
@[simp]
theorem mixedExp_fst (x : mixedSpace K) (w : {w : InfinitePlace K // w.IsReal}) :
    (mixedExp x).1 w = Real.exp (x.1 w) := by
  rw [mixedExp]

/-- Complex-place coordinate of `mixedExp x`. -/
@[simp]
theorem mixedExp_snd (x : mixedSpace K) (w : {w : InfinitePlace K // w.IsComplex}) :
    (mixedExp x).2 w = Complex.exp (x.2 w) := by
  rw [mixedExp]

/-- `mixedExp` maps `0` to `1`. -/
@[simp]
theorem mixedExp_zero : mixedExp (0 : mixedSpace K) = 1 := by
  ext w <;> simp [mixedExp]

/-- `mixedExp` converts addition into multiplication on `mixedSpace K`. -/
theorem mixedExp_add (x y : mixedSpace K) :
    mixedExp (x + y) = mixedExp x * mixedExp y := by
  ext w
  · rw [mixedExp_fst, Prod.fst_add, Pi.add_apply, Real.exp_add, Prod.fst_mul, Pi.mul_apply,
      mixedExp_fst, mixedExp_fst]
  · rw [mixedExp_snd, Prod.snd_add, Pi.add_apply, Complex.exp_add, Prod.snd_mul, Pi.mul_apply,
      mixedExp_snd, mixedExp_snd]

/-- Right inverse identity `mixedExp x * mixedExp (-x) = 1`. -/
theorem mixedExp_mul_neg (x : mixedSpace K) : mixedExp x * mixedExp (-x) = 1 := by
  rw [← mixedExp_add, add_neg_cancel, mixedExp_zero]

/-- Left inverse identity `mixedExp (-x) * mixedExp x = 1`. -/
theorem mixedExp_neg_mul (x : mixedSpace K) : mixedExp (-x) * mixedExp x = 1 := by
  rw [← mixedExp_add, neg_add_cancel, mixedExp_zero]

/-- `mixedExp x` as a unit of `mixedSpace K`, with inverse `mixedExp (-x)`. -/
def mixedExpUnit (x : mixedSpace K) : (mixedSpace K)ˣ where
  val := mixedExp x
  inv := mixedExp (-x)
  val_inv := mixedExp_mul_neg x
  inv_val := mixedExp_neg_mul x

/-- Coercion of `mixedExpUnit x` to `mixedSpace K` is `mixedExp x`. -/
@[simp]
theorem coe_mixedExpUnit (x : mixedSpace K) :
    (mixedExpUnit x : mixedSpace K) = mixedExp x := by
  rw [mixedExpUnit]

/-- `mixedExp (-x)` equals the inverse of `mixedExpUnit x`. -/
@[simp]
theorem mixedExp_neg (x : mixedSpace K) : mixedExp (-x) = (mixedExpUnit x)⁻¹ := by
  rw [mixedExpUnit]; rfl

/-- The componentwise exponential `mixedExp` is continuous. -/
@[continuity, fun_prop]
theorem continuous_mixedExp : Continuous (mixedExp (K := K)) :=
  (continuous_pi fun w ↦ Real.continuous_exp.comp ((continuous_apply w).comp continuous_fst)).prodMk
    (continuous_pi fun w ↦ Complex.continuous_exp.comp ((continuous_apply w).comp continuous_snd))

/-- Derivative of `t ↦ mixedExp (t • X)` at `u : ℝ`. -/
theorem hasDerivAt_mixedExp_smul [NumberField K] (X : mixedSpace K) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ mixedExp (t • X)) (X * mixedExp (u • X)) u := by
  classical
  have h1 : HasDerivAt (fun t : ℝ ↦ (mixedExp (t • X)).1) (X.1 * (mixedExp (u • X)).1) u := by
    refine hasDerivAt_pi.mpr fun w ↦ ?_
    simpa [mixedExp, smul_eq_mul, mul_comm] using ((hasDerivAt_id u).mul_const (X.1 w)).exp
  have h2 : HasDerivAt (fun t : ℝ ↦ (mixedExp (t • X)).2) (X.2 * (mixedExp (u • X)).2) u := by
    refine hasDerivAt_pi.mpr fun w ↦ ?_
    have ha : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * X.2 w) (X.2 w) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (X.2 w)
    simpa [mixedExp, Complex.real_smul, mul_comm] using ha.cexp
  exact h1.prodMk h2

/-- The mixed trace functional `∑_{w real} X_w + ∑_{w complex} 2 Re(X_w)` on `mixedSpace K`. -/
def mixedTrace [NumberField K] (X : mixedSpace K) : ℝ :=
  ∑ w : {w : InfinitePlace K // w.IsReal}, X.1 w +
    ∑ w : {w : InfinitePlace K // w.IsComplex}, 2 * (X.2 w).re

/-- `mixedTrace X` equals the canonical mixed inner product with `traceToEuclidean K 1`. -/
theorem mixedTrace_eq_mixedInner [NumberField K] (X : mixedSpace K) :
    mixedTrace X = mixedInner K X (traceToEuclidean K 1) := by
  rw [mixedTrace, mixedInner_def]
  congr 1
  · exact Finset.sum_congr rfl fun w _ ↦ by simp
  · exact Finset.sum_congr rfl fun w _ ↦ by simp [mul_comm]

/-- The Archimedean norm of `mixedExp X` is `Real.exp (mixedTrace X)`. -/
theorem mixedEmbedding_norm_mixedExp [NumberField K] (X : mixedSpace K) :
    mixedEmbedding.norm (mixedExp X) = Real.exp (mixedTrace X) := by
  classical
  rw [mixedEmbedding.norm_apply, InfinitePlace.prod_eq_prod_mul_prod, mixedTrace, Real.exp_add,
    Real.exp_sum, Real.exp_sum]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [normAtPlace_apply_of_isReal w.2, mixedExp_fst, mult_isReal, pow_one,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [normAtPlace_apply_of_isComplex w.2, mixedExp_snd, mult_isComplex, Complex.norm_exp,
      ← Real.exp_nat_mul]
    norm_cast

/-- The Archimedean norm of `mixedExp X` is nonzero. -/
theorem mixedEmbedding_norm_mixedExp_ne_zero [NumberField K] (X : mixedSpace K) :
    mixedEmbedding.norm (mixedExp X) ≠ 0 := by
  rw [mixedEmbedding_norm_mixedExp]
  exact (Real.exp_pos _).ne'

/-- Real linearity of `mixedTrace` under scalar multiplication. -/
theorem mixedTrace_smul [NumberField K] (c : ℝ) (X : mixedSpace K) :
    mixedTrace (c • X) = c * mixedTrace X := by
  classical
  simp only [mixedTrace, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `mixedTrace 1` equals the degree `[K : ℚ]`. -/
theorem mixedTrace_one [NumberField K] :
    mixedTrace (1 : mixedSpace K) = (finrank ℚ K : ℝ) := by
  classical
  have h : (finrank ℚ K : ℝ) =
      ∑ w : {w : InfinitePlace K // w.IsReal}, (1 : ℝ) +
        ∑ w : {w : InfinitePlace K // w.IsComplex}, (2 : ℝ) := by
    rw [← InfinitePlace.sum_mult_eq (K := K), InfinitePlace.sum_eq_sum_add_sum, Nat.cast_add,
      Nat.cast_sum, Nat.cast_sum]
    congr 1
    · exact Finset.sum_congr rfl fun w _ ↦ by simp [mult_isReal]
    · exact Finset.sum_congr rfl fun w _ ↦ by simp [mult_isComplex]
  rw [h, mixedTrace]
  simp

end MixedExp

/-! ### Classification of continuous one-parameter subgroups of `ℝˣ` and `ℂˣ` -/

section RealComplexClassification

/-- Every continuous group homomorphism `(ℝ, +) → (ℝˣ, *)` is `u ↦ exp (u * a)` for a unique
`a : ℝ`. -/
private lemma existsUnique_real_exp_of_continuous_hom (f : ℝ → ℝ) (hf_cont : Continuous f)
    (hf_zero : f 0 = 1) (hf_add : ∀ u v, f (u + v) = f u * f v) :
    ∃! a : ℝ, ∀ u : ℝ, f u = Real.exp (u * a) := by
  have hpos (u : ℝ) : 0 < f u := by
    have hsq : f u = f (u / 2) * f (u / 2) := by rw [← hf_add, add_halves]
    have hne : f (u / 2) ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) <| by
      simpa [add_neg_cancel, hf_zero, h0] using hf_add (u / 2) (-(u / 2))
    exact hsq ▸ mul_self_pos.mpr hne
  let g : ℝ →+ ℝ :=
    { toFun u := Real.log (f u)
      map_zero' := by simp [hf_zero]
      map_add' u v := by rw [hf_add]; exact Real.log_mul (hpos u).ne' (hpos v).ne' }
  have hg_cont : Continuous g :=
    Real.continuous_log.comp (hf_cont.subtype_mk fun u ↦ (hpos u).ne')
  refine ⟨g 1, fun u ↦ ?_, fun a ha ↦ ?_⟩
  · have hlin : g u = u * g 1 := by simpa using map_real_smul g hg_cont u 1
    rw [← Real.exp_log (hpos u), ← hlin]; rfl
  · simp [g, ha 1]

/-- Every continuous group homomorphism `(ℝ, +) → (ℂˣ, *)` is `u ↦ exp (u * z)` for a unique
`z : ℂ`. -/
private lemma existsUnique_complex_exp_of_continuous_hom (f : ℝ → ℂ) (hf_cont : Continuous f)
    (hf_zero : f 0 = 1) (hf_add : ∀ u v, f (u + v) = f u * f v) :
    ∃! z : ℂ, ∀ u : ℝ, f u = Complex.exp ((u : ℂ) * z) := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (1 / 2) (by norm_num)
  set δ : ℝ := r / 2 with hδ_def
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hball : ∀ s ∈ Set.uIoc (0 : ℝ) δ, ‖f s - 1‖ ≤ 1 / 2 := by
    intro s hs
    rw [Set.uIoc_of_le hδ_pos.le] at hs
    have hlt := hr (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2, hδ_def])
    rw [hf_zero, dist_eq_norm] at hlt
    exact hlt.le
  set c : ℂ := ∫ s in (0 : ℝ)..δ, f s
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hsub : c - (δ : ℂ) = ∫ s in (0 : ℝ)..δ, (f s - 1) := by
      rw [intervalIntegral.integral_sub (hf_cont.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)]
      simp [c]
    have hnorm_le : ‖c - (δ : ℂ)‖ ≤ (1 / 2 : ℝ) * |δ - 0| :=
      hsub ▸ intervalIntegral.norm_integral_le_of_norm_le_const hball
    rw [hc0, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, sub_zero,
      abs_of_pos hδ_pos] at hnorm_le
    linarith
  have hmul_eq (u : ℝ) : f u * c = ∫ s in u..(u + δ), f s := by
    have hcomp : ∫ s in (0 : ℝ)..δ, f (u + s) = ∫ s in u..(u + δ), f s := by
      simp [intervalIntegral.integral_comp_add_left]
    rw [← hcomp, show (fun s : ℝ ↦ f (u + s)) = fun s ↦ f u * f s from funext (hf_add u),
      intervalIntegral.integral_const_mul]
  have hderiv_mul (u : ℝ) : HasDerivAt (fun t : ℝ ↦ f t * c) (f (u + δ) - f u) u := by
    have hfun : (fun t : ℝ ↦ f t * c) =
        fun t ↦ (∫ s in (0 : ℝ)..(t + δ), f s) - ∫ s in (0 : ℝ)..t, f s := funext fun t ↦ by
      rw [hmul_eq t]
      exact eq_sub_of_add_eq' <| intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) 0 t)
        (hf_cont.intervalIntegrable (μ := volume) t (t + δ))
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, f s) (f u) u :=
      intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable (μ := volume) 0 u)
        (hf_cont.stronglyMeasurableAtFilter (μ := (volume : Measure ℝ)) (l := 𝓝 u))
        hf_cont.continuousAt
    have h2 : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..(t + δ), f s) (f (u + δ)) u := by
      have h2' : HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, f s) (f (u + δ)) (u + δ) :=
        intervalIntegral.integral_hasDerivAt_right
          (hf_cont.intervalIntegrable (μ := volume) 0 (u + δ))
          (hf_cont.stronglyMeasurableAtFilter (μ := (volume : Measure ℝ)) (l := 𝓝 (u + δ)))
          hf_cont.continuousAt
      have hcomp := HasDerivAt.scomp u h2' ((hasDerivAt_id u).add_const δ)
      rwa [one_smul] at hcomp
    exact h2.sub h1
  set z : ℂ := (f δ - 1) * c⁻¹
  have hderiv_f (u : ℝ) : HasDerivAt f (f u * z) u := by
    have h := (hderiv_mul u).mul_const c⁻¹
    rw [show (fun t : ℝ ↦ f t * c * c⁻¹) = f from
      funext fun t ↦ by rw [mul_assoc, mul_inv_cancel₀ hc_ne, mul_one]] at h
    convert h using 1
    rw [hf_add u δ]; ring
  have hderiv_prod (u : ℝ) :
      HasDerivAt (fun t : ℝ ↦ f t * Complex.exp (-((t : ℂ) * z))) 0 u := by
    have harg : HasDerivAt (fun t : ℝ ↦ -((t : ℂ) * z)) (-z) u := by
      have hmul : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * (-z)) (-z) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).mul_const (-z)
      rwa [show (fun t : ℝ ↦ (t : ℂ) * (-z)) = fun t : ℝ ↦ -((t : ℂ) * z) from
        funext fun _ ↦ by ring] at hmul
    convert (hderiv_f u).mul harg.cexp using 1; ring
  have hconst (u : ℝ) : f u * Complex.exp (-((u : ℂ) * z)) = 1 := by
    simpa [hf_zero] using is_const_of_deriv_eq_zero
      (fun t ↦ (hderiv_prod t).differentiableAt) (fun t ↦ (hderiv_prod t).deriv) u 0
  refine ⟨z, fun u ↦ ?_, fun w hw ↦ ?_⟩
  · simpa [mul_assoc, ← Complex.exp_add] using congrArg (· * Complex.exp ((u : ℂ) * z)) (hconst u)
  · have hd2 : HasDerivAt f w 0 := by
      rw [show f = fun t : ℝ ↦ Complex.exp ((t : ℂ) * w) from funext hw]
      have harg : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * w) w 0 := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w
      simpa using harg.cexp
    simpa [hf_zero] using hd2.unique (hderiv_f 0)

end RealComplexClassification

/-! ### Infinitesimal generator of a continuous one-parameter subgroup -/

section Generator

variable {K : Type*} [Field K] [NumberField K]

/-- Existence and uniqueness of the infinitesimal generator of a continuous one-parameter
subgroup of `IdeleGroup (𝓞 K) K`. -/
private lemma existsUnique_generator (γ : OneParamSubgroup K) :
    ∃! X : mixedSpace K, ∀ u : ℝ,
      InfiniteAdeleRing.ringEquiv_mixedSpace K ((γ (posRealExp u) : AdeleRing (𝓞 K) K).1) =
        mixedExp (u • X) := by
  let F : ℝ → mixedSpace K := fun u ↦
    InfiniteAdeleRing.ringEquiv_mixedSpace K ((γ (posRealExp u) : AdeleRing (𝓞 K) K).1)
  have hF_cont : Continuous F :=
    (InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp
      (continuous_fst.comp (Units.continuous_val.comp (γ.continuous.comp continuous_posRealExp)))
  have hF_zero : F 0 = 1 := by
    change InfiniteAdeleRing.ringEquiv_mixedSpace K ((γ (posRealExp 0) : AdeleRing (𝓞 K) K).1) = 1
    rw [posRealExp_zero, map_one, Units.val_one]
    exact map_one (InfiniteAdeleRing.ringEquiv_mixedSpace K)
  have hF_add (u v : ℝ) : F (u + v) = F u * F v := by
    change InfiniteAdeleRing.ringEquiv_mixedSpace K
        ((γ (posRealExp (u + v)) : AdeleRing (𝓞 K) K).1) =
      InfiniteAdeleRing.ringEquiv_mixedSpace K ((γ (posRealExp u) : AdeleRing (𝓞 K) K).1) *
        InfiniteAdeleRing.ringEquiv_mixedSpace K ((γ (posRealExp v) : AdeleRing (𝓞 K) K).1)
    rw [posRealExp_add, map_mul, Units.val_mul, AdeleRing.fst_mul, map_mul]
  have hreal (w : {w : InfinitePlace K // w.IsReal}) :
      ∃! a : ℝ, ∀ u : ℝ, (F u).1 w = Real.exp (u * a) :=
    existsUnique_real_exp_of_continuous_hom (fun u ↦ (F u).1 w)
      ((continuous_apply w).comp (continuous_fst.comp hF_cont))
      (by simp [hF_zero]) (fun u v ↦ by simp [hF_add u v])
  have hcomplex (w : {w : InfinitePlace K // w.IsComplex}) :
      ∃! z : ℂ, ∀ u : ℝ, (F u).2 w = Complex.exp ((u : ℂ) * z) :=
    existsUnique_complex_exp_of_continuous_hom (fun u ↦ (F u).2 w)
      ((continuous_apply w).comp (continuous_snd.comp hF_cont))
      (by simp [hF_zero]) (fun u v ↦ by simp [hF_add u v])
  let X : mixedSpace K := (fun w ↦ (hreal w).choose, fun w ↦ (hcomplex w).choose)
  refine ⟨X, fun u ↦ ?_, fun Y hY ↦ ?_⟩
  · change F u = mixedExp (u • X)
    ext w
    · rw [mixedExp_fst, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      exact (hreal w).choose_spec.1 u
    · rw [mixedExp_snd, Prod.smul_snd, Pi.smul_apply, Complex.real_smul]
      exact (hcomplex w).choose_spec.1 u
  · ext w
    · refine (hreal w).choose_spec.2 (Y.1 w) fun u ↦ ?_
      have h : (F u).1 w = (mixedExp (u • Y)).1 w := congrArg (fun p : mixedSpace K ↦ p.1 w) (hY u)
      simpa [mixedExp_fst, smul_eq_mul] using h
    · refine (hcomplex w).choose_spec.2 (Y.2 w) fun u ↦ ?_
      have h : (F u).2 w = (mixedExp (u • Y)).2 w := congrArg (fun p : mixedSpace K ↦ p.2 w) (hY u)
      simpa [mixedExp_snd, Complex.real_smul] using h

/-- **The infinitesimal generator** of a continuous one-parameter subgroup `γ` of
`IdeleGroup (𝓞 K) K`: the unique `X : mixedSpace K` such that the infinite component of
`γ (posRealExp u)` maps to `mixedExp (u • X)`. -/
def OneParamSubgroup.generator (γ : OneParamSubgroup K) : mixedSpace K :=
  (existsUnique_generator γ).choose

/-- The infinite component of `γ (posRealExp u)` corresponds to `mixedExp (u • γ.generator)`. -/
theorem OneParamSubgroup.ringEquiv_mixedSpace_posRealExp (γ : OneParamSubgroup K) (u : ℝ) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K ((γ (posRealExp u) : AdeleRing (𝓞 K) K).1) =
      mixedExp (u • γ.generator) :=
  (existsUnique_generator γ).choose_spec.1 u

/-- Uniqueness of the infinitesimal generator of a continuous one-parameter subgroup. -/
theorem OneParamSubgroup.generator_unique (γ : OneParamSubgroup K) {X : mixedSpace K}
    (hX : ∀ u : ℝ, InfiniteAdeleRing.ringEquiv_mixedSpace K
      ((γ (posRealExp u) : AdeleRing (𝓞 K) K).1) = mixedExp (u • X)) :
    X = γ.generator :=
  (existsUnique_generator γ).choose_spec.2 X hX

/-- The global idele norm along `γ (posRealExp u)` equals
`Real.exp (u * mixedTrace γ.generator)`. -/
theorem OneParamSubgroup.coe_ideleNorm_posRealExp (γ : OneParamSubgroup K) (u : ℝ) :
    ((ideleNorm (γ (posRealExp u)) : ℝ≥0) : ℝ) = Real.exp (u * mixedTrace γ.generator) := by
  have hfin : IdeleGroup.toFiniteIdele (𝓞 K) K (γ (posRealExp u)) ∈
      FiniteAdeleRing.integralUnits (𝓞 K) K := by
    rw [γ.toFiniteIdele_eq_one]; exact one_mem _
  rw [← mixedEmbedding_norm_eq_ideleNorm hfin, γ.ringEquiv_mixedSpace_posRealExp u,
    mixedEmbedding_norm_mixedExp, mixedTrace_smul]

/-- The logarithm of the idele norm of `γ (posRealExp 1)` equals `mixedTrace γ.generator`. -/
theorem OneParamSubgroup.posRealLog_ideleNorm_exp_one (γ : OneParamSubgroup K) :
    posRealLog (ideleNorm (γ (posRealExp 1))) = mixedTrace γ.generator := by
  rw [posRealLog, γ.coe_ideleNorm_posRealExp 1, one_mul, Real.log_exp]

end Generator

/-! ### The canonical radial idele section -/

section RadialIdele

variable (K : Type*) [Field K] [NumberField K]

/-- The radial vector in `mixedSpace K` associated to `t : ℝ≥0ˣ`, whose coordinate at every
infinite place is `t ^ ([K : ℚ]⁻¹)`. -/
private def radialMixedSpace (t : ℝ≥0ˣ) : mixedSpace K :=
  mixedSpaceOfRealSpace (fun _ ↦ ((t : ℝ≥0) : ℝ) ^ ((finrank ℚ K : ℝ)⁻¹))

private lemma radialMixedSpace_one : radialMixedSpace K 1 = 1 := by
  ext w <;> simp [radialMixedSpace, mixedSpaceOfRealSpace_apply]

private lemma radialMixedSpace_mul (t s : ℝ≥0ˣ) :
    radialMixedSpace K (t * s) = radialMixedSpace K t * radialMixedSpace K s := by
  ext w
  · simp only [radialMixedSpace, mixedSpaceOfRealSpace_apply, Prod.fst_mul, Pi.mul_apply,
      Units.val_mul, NNReal.coe_mul]
    exact Real.mul_rpow (t : ℝ≥0).coe_nonneg (s : ℝ≥0).coe_nonneg
  · simp only [radialMixedSpace, mixedSpaceOfRealSpace_apply, Prod.snd_mul, Pi.mul_apply,
      Units.val_mul, NNReal.coe_mul]
    rw [Real.mul_rpow (t : ℝ≥0).coe_nonneg (s : ℝ≥0).coe_nonneg, Complex.ofReal_mul]

private lemma continuous_radialMixedSpace : Continuous (radialMixedSpace K) :=
  mixedSpaceOfRealSpace.continuous.comp <| continuous_pi fun _ ↦
    (NNReal.continuous_coe.comp Units.continuous_val).rpow continuous_const fun t ↦
      Or.inl (NNReal.coe_pos.mpr t.ne_zero.bot_lt).ne'

/-- The radial mixed-space vector as a unit of `mixedSpace K`. -/
private def radialMixedSpaceUnit (t : ℝ≥0ˣ) : (mixedSpace K)ˣ where
  val := radialMixedSpace K t
  inv := radialMixedSpace K t⁻¹
  val_inv := by rw [← radialMixedSpace_mul, mul_inv_cancel, radialMixedSpace_one]
  inv_val := by rw [← radialMixedSpace_mul, inv_mul_cancel, radialMixedSpace_one]

/-- The canonical radial idele section `ℝ≥0ˣ →ₜ* IdeleGroup (𝓞 K) K`, sending `t` to the idele
with finite component `1` and infinite component `t ^ ([K : ℚ]⁻¹)` at every infinite place. -/
def radialIdele : OneParamSubgroup K where
  toFun t :=
    IdeleGroup.ofInfiniteIdele (𝓞 K) K
      (Units.map (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toMonoidHom
        (radialMixedSpaceUnit K t))
  map_one' := by
    rw [show radialMixedSpaceUnit K 1 = 1 from Units.ext (radialMixedSpace_one K), map_one, map_one]
  map_mul' t s := by
    rw [show radialMixedSpaceUnit K (t * s) = radialMixedSpaceUnit K t * radialMixedSpaceUnit K s
      from Units.ext (radialMixedSpace_mul K t s), map_mul, map_mul]
  continuous_toFun := by
    let f : ℝ≥0ˣ → IdeleGroup (𝓞 K) K := fun t ↦
      IdeleGroup.ofInfiniteIdele (𝓞 K) K
        (Units.map (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm.toMonoidHom
          (radialMixedSpaceUnit K t))
    have hval : Continuous fun t : ℝ≥0ˣ ↦ (f t : AdeleRing (𝓞 K) K) := by
      have heq : (fun t : ℝ≥0ˣ ↦ (f t : AdeleRing (𝓞 K) K)) =
          fun t ↦
            ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (radialMixedSpace K t), 1) :=
        funext fun t ↦ by simp [f, IdeleGroup.coe_ofInfiniteIdele, radialMixedSpaceUnit]
      rw [heq]
      exact ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace_symm K).comp
        (continuous_radialMixedSpace K)).prodMk continuous_const
    refine Units.continuous_iff.mpr ⟨hval, ?_⟩
    have hf_inv (t : ℝ≥0ˣ) : (f t)⁻¹ = f t⁻¹ := by
      have h : (radialMixedSpaceUnit K t)⁻¹ = radialMixedSpaceUnit K t⁻¹ := rfl
      simp [f, ← map_inv, h]
    change Continuous fun t : ℝ≥0ˣ ↦ (((f t)⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)
    rw [show (fun t : ℝ≥0ˣ ↦ (((f t)⁻¹ : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K)) =
      fun t ↦ (f t⁻¹ : AdeleRing (𝓞 K) K) from funext fun t ↦ by rw [hf_inv t]]
    exact hval.comp continuous_inv

/-- The finite-adele component of `radialIdele K t` is `1`. -/
@[simp]
theorem toFiniteIdele_radialIdele (t : ℝ≥0ˣ) :
    IdeleGroup.toFiniteIdele (𝓞 K) K (radialIdele K t) = 1 :=
  IdeleGroup.toFiniteIdele_ofInfiniteIdele _ _ _

/-- Explicit coordinates of `radialIdele K t` in `mixedSpace K`. -/
theorem ringEquiv_mixedSpace_radialIdele (t : ℝ≥0ˣ) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K ((radialIdele K t : AdeleRing (𝓞 K) K).1) =
      mixedSpaceOfRealSpace (fun _ ↦ ((t : ℝ≥0) : ℝ) ^ ((finrank ℚ K : ℝ)⁻¹)) := by
  have h : ((radialIdele K t : IdeleGroup (𝓞 K) K) : AdeleRing (𝓞 K) K) =
      ((InfiniteAdeleRing.ringEquiv_mixedSpace K).symm (radialMixedSpace K t), 1) := by
    simp [radialIdele, IdeleGroup.coe_ofInfiniteIdele, radialMixedSpaceUnit]
  rw [h, RingEquiv.apply_symm_apply]; rfl

/-- `radialIdele K` is a right inverse to `ideleNorm`. -/
@[simp]
theorem ideleNorm_radialIdele (t : ℝ≥0ˣ) : ideleNorm (radialIdele K t) = t := by
  refine Units.ext <| NNReal.eq ?_
  have hfin : IdeleGroup.toFiniteIdele (𝓞 K) K (radialIdele K t) ∈
      FiniteAdeleRing.integralUnits (𝓞 K) K := by
    rw [toFiniteIdele_radialIdele]; exact one_mem _
  rw [← mixedEmbedding_norm_eq_ideleNorm hfin, ringEquiv_mixedSpace_radialIdele]
  have ht_pos : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := NNReal.coe_pos.mpr t.ne_zero.bot_lt
  have hnonneg : (0 : ℝ) ≤ ((t : ℝ≥0) : ℝ) ^ ((finrank ℚ K : ℝ)⁻¹) :=
    Real.rpow_nonneg ht_pos.le _
  rw [mixedEmbedding.norm_apply]
  have hprod : ∏ w : InfinitePlace K,
      normAtPlace w (mixedSpaceOfRealSpace fun _ ↦ ((t : ℝ≥0) : ℝ) ^ ((finrank ℚ K : ℝ)⁻¹)) ^
        w.mult =
      ∏ w : InfinitePlace K, (((t : ℝ≥0) : ℝ) ^ ((finrank ℚ K : ℝ)⁻¹)) ^ w.mult :=
    Finset.prod_congr rfl fun w _ ↦ by rw [normAtPlace_mixedSpaceOfRealSpace hnonneg]
  rw [hprod, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.rpow_natCast,
    ← Real.rpow_mul ht_pos.le, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr finrank_pos.ne'),
    Real.rpow_one]

/-- The infinitesimal generator of `radialIdele K` is `([K : ℚ]⁻¹) • 1`. -/
theorem radialIdele_generator :
    (radialIdele K).generator = ((finrank ℚ K : ℝ)⁻¹ : ℝ) • (1 : mixedSpace K) := by
  symm
  refine (radialIdele K).generator_unique fun u ↦ ?_
  rw [ringEquiv_mixedSpace_radialIdele, coe_posRealExp]
  ext w
  · simp [mixedSpaceOfRealSpace_apply, mixedExp, Real.exp_mul]
  · simp only [mixedSpaceOfRealSpace_apply, mixedExp_snd, Prod.smul_snd, Pi.smul_apply,
      Prod.snd_one, Pi.one_apply, Complex.real_smul, mul_one]
    rw [← Real.exp_mul, Complex.ofReal_exp, Complex.ofReal_mul]

/-- The mixed trace of the generator of `radialIdele K` equals `1`. -/
theorem mixedTrace_radialIdele_generator : mixedTrace (radialIdele K).generator = 1 := by
  rw [radialIdele_generator, mixedTrace_smul, mixedTrace_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr finrank_pos.ne')]

/-- The canonical continuous radial section `ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 K) K` of the idele class
norm. -/
def radialIdeleClassSection : ℝ≥0ˣ →ₜ* IdeleClassGroup (𝓞 K) K :=
  (Subgroup.quotientMkContinuousMonoidHom (IdeleGroup.principalSubgroup (𝓞 K) K)).comp
    (radialIdele K)

/-- Pointwise evaluation of `radialIdeleClassSection K` as the class of `radialIdele K t`. -/
theorem radialIdeleClassSection_apply (t : ℝ≥0ˣ) :
    radialIdeleClassSection K t = (radialIdele K t : IdeleClassGroup (𝓞 K) K) := by
  rw [radialIdeleClassSection, ContinuousMonoidHom.coe_comp, Function.comp_apply,
    Subgroup.quotientMkContinuousMonoidHom_apply]

/-- `radialIdeleClassSection K` is a right inverse to `ideleClassNorm`. -/
@[simp]
theorem ideleClassNorm_radialIdeleClassSection (t : ℝ≥0ˣ) :
    ideleClassNorm (radialIdeleClassSection K t) = t := by
  rw [radialIdeleClassSection_apply, ideleClassNorm_mk, ideleNorm_radialIdele]

end RadialIdele

/-! ### Archimedean Euler derivation on `𝓢(mixedSpace K, ℂ)` -/

section EulerDeriv

variable {K : Type*} [Field K] [NumberField K]

/-- Multiplication by a fixed element `X : mixedSpace K` as a continuous `ℝ`-linear map. -/
private def mulLeftCLM (X : mixedSpace K) : mixedSpace K →L[ℝ] mixedSpace K :=
  LinearMap.toContinuousLinearMap (Algebra.lmul ℝ (mixedSpace K) X)

private lemma mulLeftCLM_apply (X x : mixedSpace K) : mulLeftCLM X x = X * x := by
  simp [mulLeftCLM]

/-- The continuous `ℂ`-linear Archimedean Euler derivation on `𝓢(mixedSpace K, ℂ)` in the direction
`X : mixedSpace K`, mapping `g` to `x ↦ fderiv ℝ g x (X * x)`. -/
def mixedSpaceEulerDeriv (X : mixedSpace K) : 𝓢(mixedSpace K, ℂ) →L[ℂ] 𝓢(mixedSpace K, ℂ) :=
  let b := Module.finBasis ℝ (mixedSpace K)
  ∑ i,
    (SchwartzMap.smulLeftCLM ℂ (fun x : mixedSpace K ↦ (b.repr (X * x) i : ℂ))).comp
      ((SchwartzMap.evalCLM ℂ (mixedSpace K) ℂ (b i)).comp
        (SchwartzMap.fderivCLM ℂ (mixedSpace K) ℂ))

/-- Explicit basis expansion of `mixedSpaceEulerDeriv X`. -/
theorem mixedSpaceEulerDeriv_def (X : mixedSpace K) :
    mixedSpaceEulerDeriv X =
      let b := Module.finBasis ℝ (mixedSpace K)
      ∑ i,
        (SchwartzMap.smulLeftCLM ℂ (fun x : mixedSpace K ↦ (b.repr (X * x) i : ℂ))).comp
          ((SchwartzMap.evalCLM ℂ (mixedSpace K) ℂ (b i)).comp
            (SchwartzMap.fderivCLM ℂ (mixedSpace K) ℂ)) := by
  rw [mixedSpaceEulerDeriv]

/-- Pointwise evaluation of `mixedSpaceEulerDeriv X g` as the directional derivative along
`X * x`. -/
@[simp]
theorem mixedSpaceEulerDeriv_apply (X : mixedSpace K) (g : 𝓢(mixedSpace K, ℂ))
    (x : mixedSpace K) :
    mixedSpaceEulerDeriv X g x = fderiv ℝ g x (X * x) := by
  set b := Module.finBasis ℝ (mixedSpace K)
  have htemp (i : Fin (finrank ℝ (mixedSpace K))) :
      (fun y : mixedSpace K ↦ (b.repr (X * y) i : ℂ)).HasTemperateGrowth := by
    let L : mixedSpace K →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp ((LinearMap.toContinuousLinearMap (b.coord i)).comp (mulLeftCLM X))
    rw [show (fun y : mixedSpace K ↦ (b.repr (X * y) i : ℂ)) = L from
      funext fun y ↦ by simp [L, mulLeftCLM_apply]]
    exact L.hasTemperateGrowth
  have hsum : mixedSpaceEulerDeriv X g x =
      ∑ i, (b.repr (X * x) i : ℂ) • fderiv ℝ g x (b i) := by
    rw [mixedSpaceEulerDeriv_def]
    dsimp only [b]
    simp only [sum_apply, ContinuousLinearMap.comp_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [SchwartzMap.smulLeftCLM_apply_apply (htemp i), SchwartzMap.evalCLM_apply_apply,
      SchwartzMap.fderivCLM_apply]
  rw [hsum]
  conv_rhs => rw [(b.sum_repr (X * x)).symm]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, Complex.real_smul, smul_eq_mul]

/-- The Archimedean Euler derivation vanishes at `0`. -/
theorem mixedSpaceEulerDeriv_apply_zero (X : mixedSpace K) (g : 𝓢(mixedSpace K, ℂ)) :
    mixedSpaceEulerDeriv X g 0 = 0 := by
  simp

/-- Derivative of `t ↦ g (mixedExp (t • X) * x)` at `u : ℝ` via `mixedSpaceEulerDeriv X`. -/
theorem hasDerivAt_comp_mixedExp (X : mixedSpace K) (g : 𝓢(mixedSpace K, ℂ))
    (x : mixedSpace K) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ g (mixedExp (t • X) * x))
      (mixedSpaceEulerDeriv X g (mixedExp (u • X) * x)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ mixedExp (t • X) * x) ((X * mixedExp (u • X)) * x) u := by
    have hmul : HasDerivAt (fun t : ℝ ↦ mulLeftCLM x (mixedExp (t • X)))
        (mulLeftCLM x (X * mixedExp (u • X))) u :=
      (mulLeftCLM x).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_mixedExp_smul X u)
    simpa [mulLeftCLM_apply, mul_comm] using hmul
  have h3 : HasDerivAt (fun t : ℝ ↦ g (mixedExp (t • X) * x))
      (fderiv ℝ g (mixedExp (u • X) * x) ((X * mixedExp (u • X)) * x)) u :=
    g.differentiableAt.hasFDerivAt.comp_hasDerivAt u h1
  rwa [mul_assoc, ← mixedSpaceEulerDeriv_apply] at h3

/-- Smoothness (`C^∞`) of the flow orbit `t ↦ g (mixedExp (t • X) * x)`. -/
theorem contDiff_comp_mixedExp (X : mixedSpace K) (g : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ g (mixedExp (t • X) * x)) := by
  have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ mixedExp (t • X)) := by
    refine ContDiff.prodMk
      (contDiff_pi.mpr fun w ↦ Real.contDiff_exp.comp (contDiff_id.mul contDiff_const))
      (contDiff_pi.mpr fun w ↦ ?_)
    rw [show (fun t : ℝ ↦ Complex.exp ((t • X).2 w)) =
      fun t : ℝ ↦ Complex.exp ((t : ℂ) * X.2 w) from funext fun _ ↦ by simp [Complex.real_smul]]
    have hcexp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp := Complex.contDiff_exp
    exact (hcexp.restrict_scalars ℝ).comp
      ((Complex.ofRealCLM.contDiff (n := (⊤ : ℕ∞))).mul contDiff_const)
  have hmul : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ mixedExp (t • X) * x) := by
    rw [show (fun t : ℝ ↦ mixedExp (t • X) * x) = fun t ↦ mulLeftCLM x (mixedExp (t • X)) from
      funext fun t ↦ by rw [mulLeftCLM_apply, mul_comm]]
    exact ((mulLeftCLM x).contDiff (n := (⊤ : ℕ∞))).comp hexp
  exact (g.smooth ⊤).comp hmul

/-- Iterated derivatives along the exponential flow equal iterates of `mixedSpaceEulerDeriv X`. -/
theorem iteratedDeriv_comp_mixedExp (X : mixedSpace K) (g : 𝓢(mixedSpace K, ℂ))
    (x : mixedSpace K) (k : ℕ) (u : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ g (mixedExp (t • X) * x)) u =
      ((mixedSpaceEulerDeriv X) ^ k) g (mixedExp (u • X) * x) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ',
      show deriv (fun t : ℝ ↦ g (mixedExp (t • X) * x)) =
        fun t : ℝ ↦ mixedSpaceEulerDeriv X g (mixedExp (t • X) * x) from
        funext fun t ↦ (hasDerivAt_comp_mixedExp X g x t).deriv,
      ih (mixedSpaceEulerDeriv X g), pow_succ]
    rfl

/-- Submultiplicativity of the sup norm on `mixedSpace K`. -/
private lemma norm_mul_le_mixedSpace (a b : mixedSpace K) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg b))]
    intro w
    rw [Prod.fst_mul, Pi.mul_apply, norm_mul]
    exact mul_le_mul ((norm_le_pi_norm a.1 w).trans (le_max_left _ _))
      ((norm_le_pi_norm b.1 w).trans (le_max_left _ _)) (norm_nonneg _) (norm_nonneg _)
  · rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg a) (norm_nonneg b))]
    intro w
    rw [Prod.snd_mul, Pi.mul_apply, norm_mul]
    exact mul_le_mul ((norm_le_pi_norm a.2 w).trans (le_max_right _ _))
      ((norm_le_pi_norm b.2 w).trans (le_max_right _ _)) (norm_nonneg _) (norm_nonneg _)

/-- Norm bound on `mixedExp (-(t • X))` for `|t| < 1`. -/
private lemma norm_mixedExp_neg_smul_le (X : mixedSpace K) {t : ℝ}
    (ht : t ∈ Metric.ball (0 : ℝ) 1) :
    ‖mixedExp (-(t • X))‖ ≤ Real.exp ‖X‖ := by
  have ht1 : |t| < 1 := by simpa [Real.dist_eq] using ht
  have hle : ‖-(t • X)‖ ≤ ‖X‖ := by
    rw [norm_neg, _root_.norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg X) ht1.le
  rw [Prod.norm_def, max_le_iff]
  constructor
  · rw [pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
    intro w
    rw [mixedExp_fst, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr <|
      (le_abs_self _).trans ((norm_le_pi_norm _ w).trans ((le_max_left _ _).trans hle))
  · rw [pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
    intro w
    rw [mixedExp_snd, Complex.norm_exp]
    exact Real.exp_le_exp.mpr <|
      (Complex.re_le_norm _).trans ((norm_le_pi_norm _ w).trans ((le_max_right _ _).trans hle))

/-- **Integration by parts for the Archimedean Euler derivation on `mixedSpace K`**:
`∫ x, mixedSpaceEulerDeriv X g x = -(mixedTrace X : ℂ) * ∫ x, g x`. -/
theorem integral_mixedSpaceEulerDeriv (X : mixedSpace K) (g : 𝓢(mixedSpace K, ℂ)) :
    ∫ x : mixedSpace K, mixedSpaceEulerDeriv X g x =
      -(mixedTrace X : ℂ) * ∫ x : mixedSpace K, g x := by
  let F : ℝ → mixedSpace K → ℂ := fun t x ↦ g (mixedExp (t • X) * x)
  let F' : ℝ → mixedSpace K → ℂ := fun t x ↦ mixedSpaceEulerDeriv X g (mixedExp (t • X) * x)
  let h := mixedSpaceEulerDeriv X g
  let p : ℕ := (volume : Measure (mixedSpace K)).integrablePower
  let C₁ : ℝ := SchwartzMap.seminorm ℂ 0 0 h
  let C₂ : ℝ := (Real.exp ‖X‖) ^ p * SchwartzMap.seminorm ℂ p 0 h
  let C : ℝ := 2 ^ p * (C₁ + C₂)
  let bound : mixedSpace K → ℝ := fun x ↦ C * (1 + ‖x‖) ^ (-(p : ℝ))
  have hbound_int : Integrable bound volume :=
    (Measure.integrable_pow_neg_integrablePower (volume : Measure (mixedSpace K))).const_mul C
  have hbound_le (x : mixedSpace K) (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) 1) :
      ‖F' t x‖ ≤ bound x := by
    dsimp only [bound]
    have hlow : ‖x‖ ≤ Real.exp ‖X‖ * ‖mixedExp (t • X) * x‖ := by
      calc ‖x‖ = ‖mixedExp (-(t • X)) * (mixedExp (t • X) * x)‖ := by
            rw [← mul_assoc, mixedExp_neg_mul, one_mul]
        _ ≤ ‖mixedExp (-(t • X))‖ * ‖mixedExp (t • X) * x‖ := norm_mul_le_mixedSpace _ _
        _ ≤ Real.exp ‖X‖ * ‖mixedExp (t • X) * x‖ :=
            mul_le_mul_of_nonneg_right (norm_mixedExp_neg_smul_le X ht) (norm_nonneg _)
    have h1 : ‖F' t x‖ ≤ C₁ := SchwartzMap.norm_le_seminorm ℂ h _
    have h2 : ‖x‖ ^ p * ‖F' t x‖ ≤ C₂ := by
      calc ‖x‖ ^ p * ‖F' t x‖
          ≤ (Real.exp ‖X‖ * ‖mixedExp (t • X) * x‖) ^ p * ‖F' t x‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) hlow p) (norm_nonneg _)
        _ = (Real.exp ‖X‖) ^ p *
              (‖mixedExp (t • X) * x‖ ^ p * ‖h (mixedExp (t • X) * x)‖) := by
            rw [mul_pow]; ring
        _ ≤ (Real.exp ‖X‖) ^ p * SchwartzMap.seminorm ℂ p 0 h :=
            mul_le_mul_of_nonneg_left (SchwartzMap.norm_pow_mul_le_seminorm ℂ h p _) (by positivity)
    have hpos1 : (0 : ℝ) < 1 + ‖x‖ := by positivity
    rw [Real.rpow_neg hpos1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpos1 p)]
    have hpow : (1 + ‖x‖) ^ p ≤ 2 ^ p * (1 + ‖x‖ ^ p) := by
      by_cases hx : ‖x‖ ≤ 1
      · calc (1 + ‖x‖) ^ p ≤ (1 + 1) ^ p := pow_le_pow_left₀ hpos1.le (by linarith) p
          _ = 2 ^ p * 1 := by norm_num
          _ ≤ 2 ^ p * (1 + ‖x‖ ^ p) := by gcongr; linarith [pow_nonneg (norm_nonneg x) p]
      · push Not at hx
        calc (1 + ‖x‖) ^ p ≤ (‖x‖ + ‖x‖) ^ p := pow_le_pow_left₀ hpos1.le (by linarith) p
          _ = 2 ^ p * ‖x‖ ^ p := by rw [← two_mul, mul_pow]
          _ ≤ 2 ^ p * (1 + ‖x‖ ^ p) := by gcongr; linarith
    calc ‖F' t x‖ * (1 + ‖x‖) ^ p ≤ ‖F' t x‖ * (2 ^ p * (1 + ‖x‖ ^ p)) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = 2 ^ p * (‖F' t x‖ + ‖x‖ ^ p * ‖F' t x‖) := by ring
      _ ≤ 2 ^ p * (C₁ + C₂) := by gcongr
  have hderiv_int :
      HasDerivAt (fun t : ℝ ↦ ∫ x : mixedSpace K, F t x) (∫ x : mixedSpace K, F' 0 x) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · exact Filter.Eventually.of_forall fun t ↦
        (g.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · simpa [F] using g.integrable
    · exact ((mixedSpaceEulerDeriv X g).continuous.comp
        (continuous_const.mul continuous_id)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall hbound_le
    · exact Filter.Eventually.of_forall fun x t _ ↦ hasDerivAt_comp_mixedExp X g x t
  have hformula (t : ℝ) :
      ∫ x : mixedSpace K, F t x =
        (Real.exp (-(t * mixedTrace X)) : ℂ) * ∫ x : mixedSpace K, g x := by
    rw [integral_comp_mul_left g (mixedEmbedding_norm_mixedExp_ne_zero (t • X)),
      mixedEmbedding_norm_mixedExp, mixedTrace_smul, ← Real.exp_neg, Complex.real_smul]
  have hderiv_rhs :
      HasDerivAt (fun t : ℝ ↦ ∫ x : mixedSpace K, F t x)
        (-(mixedTrace X : ℂ) * ∫ x : mixedSpace K, g x) 0 := by
    rw [show (fun t : ℝ ↦ ∫ x : mixedSpace K, F t x) =
      fun t : ℝ ↦ (Real.exp (-(t * mixedTrace X)) : ℂ) * ∫ x : mixedSpace K, g x from
      funext hformula]
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t * mixedTrace X))) (-mixedTrace X) 0 := by
      have harg : HasDerivAt (fun t : ℝ ↦ t * (-mixedTrace X)) (-mixedTrace X) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (-mixedTrace X)
      rw [show (fun t : ℝ ↦ t * (-mixedTrace X)) = fun t ↦ -(t * mixedTrace X) from
        funext fun _ ↦ by ring] at harg
      simpa using harg.exp
    have h2 : HasDerivAt (fun t : ℝ ↦ (Real.exp (-(t * mixedTrace X)) : ℂ))
        (-(mixedTrace X : ℂ)) 0 := by simpa using h1.ofReal_comp
    exact h2.mul_const (∫ x : mixedSpace K, g x)
  simpa [F'] using hderiv_int.unique hderiv_rhs

/-- **The Fourier transform at zero of the Archimedean Euler derivation**:
`mixedFourier K (mixedSpaceEulerDeriv X g) 0 = -(mixedTrace X : ℂ) * mixedFourier K g 0`. -/
theorem mixedFourier_mixedSpaceEulerDeriv_zero (X : mixedSpace K) (g : 𝓢(mixedSpace K, ℂ)) :
    mixedFourier K (mixedSpaceEulerDeriv X g) 0 =
      -(mixedTrace X : ℂ) * mixedFourier K g 0 := by
  have hzero (f : mixedSpace K → ℂ) : mixedFourier K f 0 = ∫ x : mixedSpace K, f x := by
    rw [mixedFourier_apply]
    simp [mixedInner_def]
  rw [hzero, hzero]
  exact integral_mixedSpaceEulerDeriv X g

end EulerDeriv

end NumberField.AdelicTheta.Global
