/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.ElemFourier

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Metrizable.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Smooth

/-!
# Pointwise Pontryagin Fourier Inversion on Elementary Abelian Lie Models

This module proves pointwise Fourier inversion for elementary Schwartz–Bruhat functions on
`ElemLieModel n m r F` and `Multiplicative (ElemLieModel n m r F)` in both conventions
(`elemFourierTransform_inversion`, `elemPontryagin_fourier_inversion`,
`elemPontryagin_fourierPos_inversion`), and deduces existence and uniqueness of the dual Haar
measure (`elemPontryagin_fourier_inversion_of_haar`,
`elemPontryagin_fourierPos_inversion_of_haar`).

## Main declarations

- `SchwartzBruhat.elemFourierTransform_inversion`
- `SchwartzBruhat.isHaarMeasure_elemMulHaarMeasure`, `SchwartzBruhat.regular_elemMulHaarMeasure`
- `SchwartzBruhat.isHaarMeasure_elemMulDualHaarMeasure`,
  `SchwartzBruhat.regular_elemMulDualHaarMeasure`
- `SchwartzBruhat.elemPontryagin_fourier_inversion`,
  `SchwartzBruhat.elemPontryagin_fourierPos_inversion`
- `SchwartzBruhat.elemPontryagin_fourier_inversion_of_haar`
- `SchwartzBruhat.elemPontryagin_fourierPos_inversion_of_haar`
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology Complex
open scoped BigOperators ComplexConjugate ContDiff ENNReal NNReal Real RealInnerProductSpace
  FourierTransform SchwartzMap

namespace SchwartzBruhat

section AdditiveInversion

variable {n m r : ℕ} {F : Type*}
  [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]

/-! ### Pointwise Fourier inversion on `ElemLieModel n m r F` -/

private lemma borelSpace_elemAbelianModel' (n' m' r' : ℕ) (F' : Type*)
    [TopologicalSpace F'] [MeasurableSpace F'] [BorelSpace F'] :
    BorelSpace (ElemLieModel n' m' r' F') := by
  let _ : BorelSpace (UnitAddTorus (Fin m') × (Fin r' → ℤ) × F') := inferInstance
  let _ : BorelSpace (EuclideanSpace ℝ (Fin n')) := inferInstance
  exact Prod.borelSpace

private lemma elemDualHaarMeasure_eq_smul [MeasurableSpace (ElemDualFinite F)] :
    elemDualHaarMeasure n m r F =
      ((Fintype.card F : ℝ≥0∞)⁻¹) • elemHaarMeasure n r m (ElemDualFinite F) := by
  rw [elemDualHaarMeasure_def, elemHaarMeasure_def]
  rw [Measure.prod_smul_right, Measure.prod_smul_right, Measure.prod_smul_right]

private def ofAddHomeomorph (α : Type*) [TopologicalSpace α] : α ≃ₜ Multiplicative α :=
  ⟨Multiplicative.ofAdd, continuous_ofAdd, continuous_toAdd⟩

private lemma elemDualFinite_sum_char_eq (a b : F) :
    ((Fintype.card F : ℂ)⁻¹) * ∑ chiHat : ElemDualFinite F,
      star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) *
        (chiHat.toMul (Multiplicative.ofAdd b) : ℂ) =
      @ite ℂ (b = a) (Classical.propDecidable _) 1 0 := by
  classical
  let e : ElemDualFinite F ≃ AddChar F ℂ :=
    { toFun := fun chiHat ↦
        AddChar.circleEquivComplex
          { toFun := fun x ↦ chiHat.toMul (Multiplicative.ofAdd x)
            map_zero_eq_one' := by change chiHat.toMul 1 = 1; exact map_one _
            map_add_eq_mul' := fun x y ↦ by rw [ofAdd_add, map_mul] }
      invFun := fun ψ ↦
        Additive.ofMul
          { toFun := fun x ↦ (AddChar.circleEquivComplex.symm ψ) x.toAdd
            map_one' := AddChar.map_zero_eq_one _
            map_mul' := fun x y ↦ AddChar.map_add_eq_mul _ x.toAdd y.toAdd
            continuous_toFun := continuous_of_discreteTopology }
      left_inv := fun chiHat ↦ by
        apply Additive.toMul.injective; apply PontryaginDual.ext; intro x
        change ((AddChar.circleEquivComplex.symm (AddChar.circleEquivComplex _)) x.toAdd) = _
        rw [AddEquiv.symm_apply_apply]; rfl
      right_inv := fun ψ ↦ by
        ext x
        exact congrFun (congrArg DFunLike.coe (AddEquiv.apply_symm_apply _ ψ)) x }
  have hsum : ∑ chiHat : ElemDualFinite F,
      star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) *
        (chiHat.toMul (Multiplicative.ofAdd b) : ℂ) =
      ∑ ψ : AddChar F ℂ, ψ (b - a) := by
    refine Fintype.sum_equiv e _ _ fun chiHat ↦ ?_
    have hstar : star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) =
        (chiHat.toMul (Multiplicative.ofAdd (-a)) : ℂ) := by
      change (starRingEnd ℂ) (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) = _
      rw [← Circle.coe_inv_eq_conj, Circle.coe_inj, ← map_inv, ← ofAdd_neg]
    rw [hstar, ← Circle.coe_mul, ← map_mul, ← ofAdd_add, add_comm (-a) b, ← sub_eq_add_neg]
    rfl
  rw [hsum, AddChar.sum_apply_eq_ite, sub_eq_zero]
  split_ifs with h
  · exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero : (Fintype.card F : ℂ) ≠ 0)
  · simp

private lemma torus_slice_mem_smoothFunctions (ϕ : ElemLieSchwartz n m r F)
    (x : EuclideanSpace ℝ (Fin n)) (z : Fin r → ℤ) (a : F) :
    (fun t : UnitAddTorus (Fin m) ↦ ϕ (x, t, z, a)) ∈
      TauCeti.UnitAddTorus.smoothFunctions (Fin m) := by
  rw [TauCeti.UnitAddTorus.mem_smoothFunctions]
  exact (ϕ.smooth_lift z a).comp (contDiff_const.prodMk
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toContinuousLinearMap.contDiff)

/-- Pointwise Fourier inversion on `ElemLieModel n m r F`. -/
theorem elemFourierTransform_inversion (ϕ : ElemLieSchwartz n m r F) (g : ElemLieModel n m r F)
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (ElemDualFinite F)] [BorelSpace (ElemDualFinite F)] :
    ∫ w, elemFourierTransform ϕ w * (elemDualChar w (Multiplicative.ofAdd g) : ℂ)
      ∂elemDualHaarMeasure n m r F = ϕ g := by
  rcases g with ⟨x, t, z₀, a₀⟩
  let _ : BorelSpace (ElemLieModel n r m (ElemDualFinite F)) :=
    borelSpace_elemAbelianModel' n r m (ElemDualFinite F)
  let ψ : ElemLieSchwartz n r m (ElemDualFinite F) := elemFourierTransformCLM ϕ
  have hchar_cont : Continuous (fun w : ElemLieModel n r m (ElemDualFinite F) ↦
      (elemDualChar w (Multiplicative.ofAdd (x, t, z₀, a₀)) : ℂ)) :=
    continuous_subtype_val.comp ((continuous_eval_const
      (F := Multiplicative (ElemLieModel n m r F) →ₜ* Circle) _).comp
        (elemDualFwd.continuous.comp continuous_ofAdd))
  have hint_haar : Integrable (fun w : ElemLieModel n r m (ElemDualFinite F) ↦
      elemFourierTransform ϕ w * (elemDualChar w (Multiplicative.ofAdd (x, t, z₀, a₀)) : ℂ))
      (elemHaarMeasure n r m (ElemDualFinite F)) := by
    have hmul := ψ.integrable.bdd_mul (c := 1) hchar_cont.aestronglyMeasurable
      (.of_forall fun w ↦ by simp [Circle.norm_coe])
    simpa only [mul_comm, ψ, elemFourierTransformCLM_apply] using hmul
  rw [elemDualHaarMeasure_eq_smul, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    ElemLieSchwartz.integral_elemHaarMeasure hint_haar]
  have hS_eval : ∀ (ξ : EuclideanSpace ℝ (Fin n)) (k : Fin m → ℤ) (chiHat : ElemDualFinite F),
      ∫ s : UnitAddTorus (Fin r),
        elemFourierTransform ϕ (ξ, s, k, chiHat) *
          (elemDualChar (ξ, s, k, chiHat) (Multiplicative.ofAdd (x, t, z₀, a₀)) : ℂ) =
      (Real.fourierChar ⟪x, ξ⟫ : ℂ) * UnitAddTorus.mFourier k t *
        (chiHat.toMul (Multiplicative.ofAdd a₀) : ℂ) *
        𝓕 (torusCharSlice ϕ k z₀ chiHat) ξ := fun ξ k chiHat ↦ by
    let cz : (Fin r → ℤ) → ℂ := fun z ↦
      (Real.fourierChar ⟪x, ξ⟫ : ℂ) * UnitAddTorus.mFourier k t *
        (chiHat.toMul (Multiplicative.ofAdd a₀) : ℂ) * 𝓕 (torusCharSlice ϕ k z chiHat) ξ
    have hterm_eq : ∀ s : UnitAddTorus (Fin r),
        elemFourierTransform ϕ (ξ, s, k, chiHat) *
          (elemDualChar (ξ, s, k, chiHat) (Multiplicative.ofAdd (x, t, z₀, a₀)) : ℂ) =
        ∑' z : Fin r → ℤ, cz z * UnitAddTorus.mFourier (z₀ - z) s := fun s ↦ by
      rw [elemFourierTransform_eq_tsum, ← tsum_mul_right]
      refine tsum_congr fun z ↦ ?_
      dsimp [cz]; rw [elemDualChar_coe_apply, sub_eq_add_neg, UnitAddTorus.mFourier_add]; ring
    simp_rw [hterm_eq]
    have hnorm_cz : ∀ z : Fin r → ℤ,
        (∫ s : UnitAddTorus (Fin r), ‖cz z * UnitAddTorus.mFourier (z₀ - z) s‖) =
          ‖𝓕 (torusCharSlice ϕ k z chiHat) ξ‖ := fun z ↦ by
      have hconst : (fun s : UnitAddTorus (Fin r) ↦ ‖cz z * UnitAddTorus.mFourier (z₀ - z) s‖) =
          fun _ ↦ ‖cz z‖ :=
        funext fun s ↦ by rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one]
      rw [hconst, integral_const, MeasureTheory.probReal_univ, one_smul]
      dsimp [cz]
      rw [norm_mul, norm_mul, norm_mul, Circle.norm_coe, UnitAddTorus.norm_mFourier_apply,
        Circle.norm_coe, one_mul, one_mul, one_mul]
    have hsum_norm : Summable fun z : Fin r → ℤ ↦
        ∫ s : UnitAddTorus (Fin r), ‖cz z * UnitAddTorus.mFourier (z₀ - z) s‖ :=
      (summable_norm_fourier_torusCharSlice ϕ k chiHat ξ).congr fun z ↦ (hnorm_cz z).symm
    rw [← integral_tsum_of_summable_integral_norm
      (F := fun z s ↦ cz z * UnitAddTorus.mFourier (z₀ - z) s)
      (fun z ↦ (continuous_const.mul (UnitAddTorus.mFourier (z₀ - z)).continuous
        ).integrable_of_hasCompactSupport (.of_compactSpace _)) hsum_norm]
    have hterm_int : ∀ z : Fin r → ℤ,
        ∫ s : UnitAddTorus (Fin r), cz z * UnitAddTorus.mFourier (z₀ - z) s =
        if z = z₀ then cz z₀ else 0 := fun z ↦ by
      rw [integral_const_mul, TauCeti.UnitAddTorus.integral_mFourier]
      by_cases h : z = z₀
      · subst h; simp
      · simp [h, sub_ne_zero.2 (Ne.symm h)]
    simp_rw [hterm_int, tsum_ite_eq]; rfl
  let Gfn : (Fin m → ℤ) → EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin r) → ℂ := fun k p ↦
    ∑ chiHat : ElemDualFinite F, elemFourierTransform ϕ (p.1, p.2, k, chiHat) *
      (elemDualChar (p.1, p.2, k, chiHat) (Multiplicative.ofAdd (x, t, z₀, a₀)) : ℂ)
  have hswap_ks :
      ∫ ξ : EuclideanSpace ℝ (Fin n), ∫ s : UnitAddTorus (Fin r),
        ∑' k : Fin m → ℤ, Gfn k (ξ, s) =
      ∑' k : Fin m → ℤ, ∑ chiHat : ElemDualFinite F,
        ∫ ξ : EuclideanSpace ℝ (Fin n), ∫ s : UnitAddTorus (Fin r),
          elemFourierTransform ϕ (ξ, s, k, chiHat) *
            (elemDualChar (ξ, s, k, chiHat) (Multiplicative.ofAdd (x, t, z₀, a₀)) : ℂ) := by
    have hRn : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖ξ‖) ^ (-(n + 1 : ℝ))) volume :=
      integrable_one_add_norm (r := (n + 1 : ℝ)) (by simp)
    have hTr : Integrable (fun _ : UnitAddTorus (Fin r) ↦ (1 : ℝ)) volume := integrable_const 1
    let I_Rn := ∫ ξ : EuclideanSpace ℝ (Fin n), (1 + ‖ξ‖) ^ (-(n + 1 : ℝ))
    have hpt_bd : ∀ (k : Fin m → ℤ) (chiHat : ElemDualFinite F)
        (ξ : EuclideanSpace ℝ (Fin n)) (s : UnitAddTorus (Fin r)),
        ‖elemFourierTransform ϕ (ξ, s, k, chiHat) *
          (elemDualChar (ξ, s, k, chiHat) (Multiplicative.ofAdd (x, t, z₀, a₀)) : ℂ)‖ ≤
        (ElemLieSchwartz.cSeminorm (n + m + 2) 0 ψ *
          ((1 + ∑ i : Fin m, |(k i : ℝ)|) ^ (m + 1))⁻¹) *
          (1 + ‖ξ‖) ^ (-(n + 1 : ℝ)) := fun k chiHat ξ s ↦ by
      rw [norm_mul, Circle.norm_coe, mul_one]
      have hle := ψ.norm_apply_le_seminorm (n + m + 2) (ξ, s, k, chiHat)
      have hsum0 : 0 ≤ ∑ i : Fin m, |(k i : ℝ)| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hw1 : 1 + ‖ξ‖ ≤ elemWeight ξ k := by rw [elemWeight_def]; linarith
      have hw2 : 1 + ∑ i : Fin m, |(k i : ℝ)| ≤ elemWeight ξ k := by
        rw [elemWeight_def]; linarith [norm_nonneg ξ]
      have hpow : (1 + ‖ξ‖) ^ (n + 1) * (1 + ∑ i : Fin m, |(k i : ℝ)|) ^ (m + 1) ≤
          elemWeight ξ k ^ (n + m + 2) :=
        (mul_le_mul (pow_le_pow_left₀ (by linarith [norm_nonneg ξ]) hw1 _)
          (pow_le_pow_left₀ (by linarith) hw2 _)
          (by positivity) (pow_nonneg (elemWeight_nonneg ξ k) _)).trans_eq
            (by rw [← pow_add]; congr 1; omega)
      have hpos1 : 0 < (1 + ‖ξ‖) ^ (n + 1) := pow_pos (by linarith [norm_nonneg ξ]) _
      have hpos2 : 0 < (1 + ∑ i : Fin m, |(k i : ℝ)|) ^ (m + 1) := pow_pos (by linarith) _
      have hrpow : (1 + ‖ξ‖) ^ (-(n + 1 : ℝ)) = ((1 + ‖ξ‖) ^ (n + 1))⁻¹ := by
        rw [Real.rpow_neg (by linarith [norm_nonneg ξ]), ← Real.rpow_natCast]; norm_cast
      rw [hrpow, show ElemLieSchwartz.cSeminorm (n + m + 2) 0 ψ *
            ((1 + ∑ i : Fin m, |(k i : ℝ)|) ^ (m + 1))⁻¹ * ((1 + ‖ξ‖) ^ (n + 1))⁻¹ =
          ElemLieSchwartz.cSeminorm (n + m + 2) 0 ψ /
            ((1 + ‖ξ‖) ^ (n + 1) * (1 + ∑ i : Fin m, |(k i : ℝ)|) ^ (m + 1)) by field_simp,
        le_div_iff₀ (mul_pos hpos1 hpos2), mul_comm]
      exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans hle
    have hint_k : ∀ (k : Fin m → ℤ) (chiHat : ElemDualFinite F),
        Integrable (fun p : EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin r) ↦
          elemFourierTransform ϕ (p.1, p.2, k, chiHat) *
            (elemDualChar (p.1, p.2, k, chiHat) (Multiplicative.ofAdd (x, t, z₀, a₀)) : ℂ))
          (volume.prod volume) := fun k chiHat ↦ by
      have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin r) ↦
          elemFourierTransform ϕ (p.1, p.2, k, chiHat) *
            (elemDualChar (p.1, p.2, k, chiHat) (Multiplicative.ofAdd (x, t, z₀, a₀)) : ℂ)) :=
        (ψ.continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))).mul
          (hchar_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
      exact ((hRn.mul_prod hTr).const_mul (ElemLieSchwartz.cSeminorm (n + m + 2) 0 ψ *
          ((1 + ∑ i : Fin m, |(k i : ℝ)|) ^ (m + 1))⁻¹)).mono'
        hcont.aestronglyMeasurable (.of_forall fun ⟨ξ, s⟩ ↦ by
          simpa only [mul_one] using hpt_bd k chiHat ξ s)
    have hdom_k : ∀ (k : Fin m → ℤ) (p : EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin r)),
        ‖Gfn k p‖ ≤ (Fintype.card (ElemDualFinite F) * ElemLieSchwartz.cSeminorm (n + m + 2) 0 ψ *
          ((1 + ∑ i : Fin m, |(k i : ℝ)|) ^ (m + 1))⁻¹) * (1 + ‖p.1‖) ^ (-(n + 1 : ℝ)) :=
      fun k ⟨ξ, s⟩ ↦ (norm_sum_le _ _).trans <| by
        calc _ ≤ ∑ _chiHat : ElemDualFinite F,
              (ElemLieSchwartz.cSeminorm (n + m + 2) 0 ψ *
                ((1 + ∑ i : Fin m, |(k i : ℝ)|) ^ (m + 1))⁻¹) * (1 + ‖ξ‖) ^ (-(n + 1 : ℝ)) :=
              Finset.sum_le_sum fun chiHat _ ↦ hpt_bd k chiHat ξ s
          _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hsum_prod : Summable fun k : Fin m → ℤ ↦
        ∫ p : EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin r), ‖Gfn k p‖ ∂(volume.prod volume) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((summable_inv_one_add_sum_abs_pow (Nat.lt_succ_self m)).mul_left
          (Fintype.card (ElemDualFinite F) * ElemLieSchwartz.cSeminorm (n + m + 2) 0 ψ * I_Rn))
      refine (integral_mono (integrable_finsetSum _ fun chiHat _ ↦ hint_k k chiHat).norm
        ((hRn.mul_prod hTr).const_mul _) (fun p ↦ by simpa only [mul_one] using hdom_k k p)
        ).trans_eq ?_
      have hprod_mul : ∫ p : EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin r),
          (1 + ‖p.1‖) ^ (-(n + 1 : ℝ)) * (1 : ℝ) ∂(volume.prod volume) = I_Rn := by
        have h1 : (fun p : EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin r) ↦
            (1 + ‖p.1‖) ^ (-(n + 1 : ℝ)) * (1 : ℝ)) =
            fun p ↦ (fun ξ ↦ (1 + ‖ξ‖) ^ (-(n + 1 : ℝ))) p.1 * (fun _ ↦ (1 : ℝ)) p.2 := rfl
        rw [h1, integral_prod_mul (f := fun ξ ↦ (1 + ‖ξ‖) ^ (-(n + 1 : ℝ))) (g := fun _ ↦ (1 : ℝ))]
        simp [I_Rn, MeasureTheory.probReal_univ]
      rw [integral_const_mul, hprod_mul]
      change (Fintype.card (ElemDualFinite F) * ElemLieSchwartz.cSeminorm (n + m + 2) 0 ψ *
          ((1 + ∑ i : Fin m, |(k i : ℝ)|) ^ (m + 1))⁻¹) * I_Rn =
        Fintype.card (ElemDualFinite F) * ElemLieSchwartz.cSeminorm (n + m + 2) 0 ψ * I_Rn *
          ((1 + ∑ i : Fin m, |(k i : ℝ)|) ^ (m + 1))⁻¹
      ring
    have hint_prod : Integrable (fun p : EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin r) ↦
        ∑' k : Fin m → ℤ, Gfn k p) (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin n) × UnitAddTorus (Fin r) ↦
          ∑' k : Fin m → ℤ, Gfn k p) (volume.prod volume) :=
        AEStronglyMeasurable.tsum fun k ↦
          (integrable_finsetSum _ fun chiHat _ ↦ hint_k k chiHat).aestronglyMeasurable
      let C_sum : ℝ := ∑' k : Fin m → ℤ,
          Fintype.card (ElemDualFinite F) * ElemLieSchwartz.cSeminorm (n + m + 2) 0 ψ *
            ((1 + ∑ i : Fin m, |(k i : ℝ)|) ^ (m + 1))⁻¹
      refine ((hRn.mul_prod hTr).const_mul C_sum).mono' hmeas (.of_forall fun ⟨ξ, s⟩ ↦ ?_)
      have hsum_k : Summable fun k : Fin m → ℤ ↦
          (Fintype.card (ElemDualFinite F) * ElemLieSchwartz.cSeminorm (n + m + 2) 0 ψ *
            ((1 + ∑ i : Fin m, |(k i : ℝ)|) ^ (m + 1))⁻¹) * (1 + ‖ξ‖) ^ (-(n + 1 : ℝ)) :=
        ((summable_inv_one_add_sum_abs_pow (Nat.lt_succ_self m)).mul_left _).mul_right _
      have hsum_n : Summable fun k : Fin m → ℤ ↦ ‖Gfn k (ξ, s)‖ :=
        hsum_k.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hdom_k k (ξ, s))
      refine (norm_tsum_le_tsum_norm hsum_n).trans ?_
      exact (hsum_n.tsum_le_tsum (fun k ↦ hdom_k k (ξ, s)) hsum_k).trans_eq
        (by rw [tsum_mul_right, mul_one])
    rw [← integral_prod _ hint_prod,
      ← integral_tsum_of_summable_integral_norm
        (fun k ↦ integrable_finsetSum _ fun chiHat _ ↦ hint_k k chiHat) hsum_prod]
    refine tsum_congr fun k ↦ ?_
    change ∫ p, ∑ chiHat : ElemDualFinite F, elemFourierTransform ϕ (p.1, p.2, k, chiHat) *
        (elemDualChar (p.1, p.2, k, chiHat) (Multiplicative.ofAdd (x, t, z₀, a₀)) : ℂ)
        ∂(volume.prod volume) = _
    rw [integral_finsetSum _ fun chiHat _ ↦ hint_k k chiHat]
    exact Finset.sum_congr rfl fun chiHat _ ↦ integral_prod _ (hint_k k chiHat)
  change ((Fintype.card F : ℂ)⁻¹) * ∫ ξ : EuclideanSpace ℝ (Fin n),
      ∫ s : UnitAddTorus (Fin r), ∑' k : Fin m → ℤ, Gfn k (ξ, s) = ϕ (x, t, z₀, a₀)
  rw [hswap_ks]
  simp_rw [hS_eval]
  have hRn_inv : ∀ (k : Fin m → ℤ) (chiHat : ElemDualFinite F),
      ∫ ξ : EuclideanSpace ℝ (Fin n),
        (Real.fourierChar ⟪x, ξ⟫ : ℂ) * UnitAddTorus.mFourier k t *
          (chiHat.toMul (Multiplicative.ofAdd a₀) : ℂ) *
          𝓕 (torusCharSlice ϕ k z₀ chiHat) ξ =
      UnitAddTorus.mFourier k t * (chiHat.toMul (Multiplicative.ofAdd a₀) : ℂ) *
        torusCharSlice ϕ k z₀ chiHat x := fun k chiHat ↦ by
    have hrearr : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        (Real.fourierChar ⟪x, ξ⟫ : ℂ) * UnitAddTorus.mFourier k t *
          (chiHat.toMul (Multiplicative.ofAdd a₀) : ℂ) *
          𝓕 (torusCharSlice ϕ k z₀ chiHat) ξ) =
        fun ξ ↦ (UnitAddTorus.mFourier k t * (chiHat.toMul (Multiplicative.ofAdd a₀) : ℂ)) *
          (Real.fourierChar ⟪ξ, x⟫ • 𝓕 (torusCharSlice ϕ k z₀ chiHat) ξ) :=
      funext fun ξ ↦ by rw [real_inner_comm, Circle.smul_def, smul_eq_mul]; ring
    rw [hrearr, integral_const_mul]
    congr 1
    have hinv := (torusCharSlice ϕ k z₀ chiHat).continuous.fourierInv_fourier_eq
      (torusCharSlice ϕ k z₀ chiHat).integrable (𝓕 (torusCharSlice ϕ k z₀ chiHat)).integrable
    have hinv_x := congrFun hinv x
    rw [← SchwartzMap.fourier_coe] at hinv_x
    rwa [← Real.fourierInv_eq]
  simp_rw [hRn_inv]
  have hsum_k_eval : ∀ k : Fin m → ℤ,
      ((Fintype.card F : ℂ)⁻¹) * ∑ chiHat : ElemDualFinite F,
        UnitAddTorus.mFourier k t * (chiHat.toMul (Multiplicative.ofAdd a₀) : ℂ) *
          torusCharSlice ϕ k z₀ chiHat x =
      UnitAddTorus.mFourierCoeff (fun t' : UnitAddTorus (Fin m) ↦ ϕ (x, t', z₀, a₀)) k •
        UnitAddTorus.mFourier k t := fun k ↦ by
    have hslice_val : ∀ chiHat : ElemDualFinite F,
        torusCharSlice ϕ k z₀ chiHat x =
        ∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) *
          ∫ t' : UnitAddTorus (Fin m),
            UnitAddTorus.mFourier (-k) t' * ϕ (x, t', z₀, a) := fun chiHat ↦ by
      rw [torusCharSlice_apply]
      simp only [smul_eq_mul]
    simp_rw [hslice_val]
    have hswap_F : ∑ chiHat : ElemDualFinite F,
        UnitAddTorus.mFourier k t * (chiHat.toMul (Multiplicative.ofAdd a₀) : ℂ) *
          ∑ a : F, star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) *
            ∫ t' : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t' * ϕ (x, t', z₀, a) =
        ∑ a : F, (∑ chiHat : ElemDualFinite F,
          star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) *
            (chiHat.toMul (Multiplicative.ofAdd a₀) : ℂ)) *
          (UnitAddTorus.mFourier k t *
            ∫ t' : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t' * ϕ (x, t', z₀, a)) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hswap_F, Finset.mul_sum]
    classical
    have hterm_F : ∀ a : F,
        ((Fintype.card F : ℂ)⁻¹) *
          ((∑ chiHat : ElemDualFinite F,
            star (chiHat.toMul (Multiplicative.ofAdd a) : ℂ) *
              (chiHat.toMul (Multiplicative.ofAdd a₀) : ℂ)) *
            (UnitAddTorus.mFourier k t *
              ∫ t' : UnitAddTorus (Fin m), UnitAddTorus.mFourier (-k) t' * ϕ (x, t', z₀, a))) =
        if a = a₀ then
          UnitAddTorus.mFourierCoeff (fun t' : UnitAddTorus (Fin m) ↦ ϕ (x, t', z₀, a₀)) k •
            UnitAddTorus.mFourier k t
        else 0 := fun a ↦ by
      rw [← mul_assoc]
      have hchar := elemDualFinite_sum_char_eq a a₀
      have hite : @ite ℂ (a₀ = a) (Classical.propDecidable _) 1 0 =
          if a = a₀ then (1 : ℂ) else 0 := by
        by_cases h' : a = a₀
        · subst h'; simp
        · rw [ite_eq_right (Ne.symm h'), ite_eq_right h']
      rw [hite] at hchar
      rw [hchar]
      by_cases h : a = a₀
      · subst h
        simp only [↓reduceIte, one_mul, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
          smul_eq_mul, mul_comm]
      · simp [h]
    simp_rw [hterm_F]; simp
  rw [← tsum_mul_left]
  simp_rw [hsum_k_eval]
  exact ((Pi.hasSum.1 (TauCeti.UnitAddTorus.hasSum_mFourierCoeff_smul_mFourier
    (torus_slice_mem_smoothFunctions ϕ x z₀ a₀))) t).tsum_eq

end AdditiveInversion

/-! ### Haar properties and Pontryagin-dual Fourier inversion -/

/-- `elemMulHaarMeasure` is a Haar measure on `Multiplicative (ElemLieModel n m r F)`. -/
theorem isHaarMeasure_elemMulHaarMeasure (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (Multiplicative (ElemLieModel n m r F))]
    [BorelSpace (Multiplicative (ElemLieModel n m r F))] :
    Measure.IsHaarMeasure (elemMulHaarMeasure n m r F) := by
  let _ : BorelSpace (ElemLieModel n m r F) := borelSpace_elemAbelianModel' n m r F
  have : T2Space (Multiplicative (ElemLieModel n m r F)) :=
    T2Space.of_injective_continuous Multiplicative.toAdd.injective continuous_toAdd
  have : Measure.IsAddHaarMeasure (elemHaarMeasure n m r F) := inferInstance
  have hL : Measure.IsMulLeftInvariant (elemMulHaarMeasure n m r F) := ⟨fun g ↦ by
    rw [elemMulHaarMeasure_def]
    rw [Measure.map_map (measurable_const_mul g) continuous_ofAdd.measurable]
    have hcomp : ((g * ·) ∘ Multiplicative.ofAdd) =
        Multiplicative.ofAdd ∘ (g.toAdd + ·) := by
      funext x; apply Multiplicative.toAdd.injective; simp
    rw [hcomp, ← Measure.map_map continuous_ofAdd.measurable (measurable_const_add g.toAdd),
      map_add_left_eq_self]⟩
  have hO : Measure.IsOpenPosMeasure (elemMulHaarMeasure n m r F) := ⟨fun U hU ⟨y, hy⟩ ↦ by
    rw [elemMulHaarMeasure_def, Measure.map_apply continuous_ofAdd.measurable hU.measurableSet]
    exact ((hU.preimage continuous_ofAdd).measure_pos _ ⟨y.toAdd, by simpa using hy⟩).ne'⟩
  have hK : IsFiniteMeasureOnCompacts (elemMulHaarMeasure n m r F) := ⟨fun K hK ↦ by
    rw [elemMulHaarMeasure_def,
      Measure.map_apply continuous_ofAdd.measurable hK.isClosed.measurableSet]
    exact ((ofAddHomeomorph (ElemLieModel n m r F)).isCompact_preimage.2 hK).measure_lt_top⟩
  exact { toIsFiniteMeasureOnCompacts := hK, toIsMulLeftInvariant := hL, toIsOpenPosMeasure := hO }

/-- `elemMulHaarMeasure` is a regular measure on `Multiplicative (ElemLieModel n m r F)`. -/
theorem regular_elemMulHaarMeasure (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [Finite F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (Multiplicative (ElemLieModel n m r F))]
    [BorelSpace (Multiplicative (ElemLieModel n m r F))] :
    Measure.Regular (elemMulHaarMeasure n m r F) := by
  let _ : BorelSpace (ElemLieModel n m r F) := borelSpace_elemAbelianModel' n m r F
  have : Measure.Regular (elemHaarMeasure n m r F) := by
    have : TopologicalSpace.PseudoMetrizableSpace (ElemLieModel n m r F) := inferInstance
    have : SecondCountableTopology (ElemLieModel n m r F) := inferInstance
    have : SigmaCompactSpace (ElemLieModel n m r F) := inferInstance
    exact Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  exact Measure.Regular.map (ofAddHomeomorph (ElemLieModel n m r F))

private lemma isHaarMeasure_elemMulDualHaarMeasure_aux {n m r : ℕ} {F : Type*}
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace (ElemDualFinite F)] [BorelSpace (ElemDualFinite F)]
    [MeasurableSpace (Multiplicative (ElemLieModel n r m (ElemDualFinite F)))]
    [BorelSpace (Multiplicative (ElemLieModel n r m (ElemDualFinite F)))]
    [MeasurableSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))]
    [BorelSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))] :
    Measure.IsHaarMeasure (elemMulDualHaarMeasure n m r F) ∧
      Measure.Regular (elemMulDualHaarMeasure n m r F) := by
  let _ : BorelSpace (ElemLieModel n r m (ElemDualFinite F)) :=
    borelSpace_elemAbelianModel' n r m (ElemDualFinite F)
  have hHaar : Measure.IsHaarMeasure (elemMulHaarMeasure n r m (ElemDualFinite F)) :=
    isHaarMeasure_elemMulHaarMeasure n r m (ElemDualFinite F)
  have hReg : Measure.Regular (elemMulHaarMeasure n r m (ElemDualFinite F)) :=
    regular_elemMulHaarMeasure n r m (ElemDualFinite F)
  have hSmulH : Measure.IsHaarMeasure
      (((Fintype.card F : ℝ≥0∞)⁻¹) • elemMulHaarMeasure n r m (ElemDualFinite F)) :=
    Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
  have hSmulR : Measure.Regular
      (((Fintype.card F : ℝ≥0∞)⁻¹) • elemMulHaarMeasure n r m (ElemDualFinite F)) :=
    Measure.Regular.smul (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
  have hEq : elemMulDualHaarMeasure n m r F =
      Measure.map (elemPontryaginDualEquiv (n := n) (m := m) (r := r) (F := F)).symm
        (((Fintype.card F : ℝ≥0∞)⁻¹) • elemMulHaarMeasure n r m (ElemDualFinite F)) := by
    rw [elemMulDualHaarMeasure_def, elemMulHaarMeasure_def, elemDualHaarMeasure_eq_smul,
      Measure.map_smul, Measure.map_smul]
    · have h1 : Measure.map
          ((elemPontryaginDualEquiv (n := n) (m := m) (r := r) (F := F)).symm :
            Multiplicative (ElemLieModel n r m (ElemDualFinite F)) →
              PontryaginDual (Multiplicative (ElemLieModel n m r F)))
          (Measure.map (Multiplicative.ofAdd) (elemHaarMeasure n r m (ElemDualFinite F))) =
          Measure.map (fun w : ElemLieModel n r m (ElemDualFinite F) ↦
            (elemPontryaginDualEquiv (n := n) (m := m) (r := r) (F := F)).symm
              (Multiplicative.ofAdd w)) (elemHaarMeasure n r m (ElemDualFinite F)) :=
        Measure.map_map elemPontryaginDualEquiv.symm.continuous.measurable
          continuous_ofAdd.measurable
      exact congrArg (((Fintype.card F : ℝ≥0∞)⁻¹) • ·) h1.symm
    · exact elemPontryaginDualEquiv.symm.continuous.aemeasurable
    · exact (elemPontryaginDualEquiv.symm.continuous.comp continuous_ofAdd).aemeasurable
  rw [hEq]
  exact ⟨(elemPontryaginDualEquiv (n := n) (m := m) (r := r) (F := F)).symm.isHaarMeasure_map _,
    Measure.Regular.map (elemPontryaginDualEquiv (n := n) (m := m) (r := r)
      (F := F)).symm.toHomeomorph⟩

/-- `elemMulDualHaarMeasure` is a Haar measure on
`PontryaginDual (Multiplicative (ElemLieModel n m r F))`. -/
theorem isHaarMeasure_elemMulDualHaarMeasure (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace (ElemDualFinite F)] [BorelSpace (ElemDualFinite F)]
    [MeasurableSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))]
    [BorelSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))] :
    Measure.IsHaarMeasure (elemMulDualHaarMeasure n m r F) := by
  let _ : MeasurableSpace (Multiplicative (ElemLieModel n r m (ElemDualFinite F))) := borel _
  have _ : BorelSpace (Multiplicative (ElemLieModel n r m (ElemDualFinite F))) := ⟨rfl⟩
  exact (isHaarMeasure_elemMulDualHaarMeasure_aux (n := n) (m := m) (r := r) (F := F)).1

/-- `elemMulDualHaarMeasure` is a regular measure on
`PontryaginDual (Multiplicative (ElemLieModel n m r F))`. -/
theorem regular_elemMulDualHaarMeasure (n m r : ℕ) (F : Type*)
    [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]
    [MeasurableSpace (ElemDualFinite F)] [BorelSpace (ElemDualFinite F)]
    [MeasurableSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))]
    [BorelSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))] :
    Measure.Regular (elemMulDualHaarMeasure n m r F) := by
  let _ : MeasurableSpace (Multiplicative (ElemLieModel n r m (ElemDualFinite F))) := borel _
  have _ : BorelSpace (Multiplicative (ElemLieModel n r m (ElemDualFinite F))) := ⟨rfl⟩
  exact (isHaarMeasure_elemMulDualHaarMeasure_aux (n := n) (m := m) (r := r) (F := F)).2

section PontryaginInversion

variable {n m r : ℕ} {F : Type*}
  [AddCommGroup F] [Fintype F] [TopologicalSpace F] [DiscreteTopology F]

/-- Pointwise Fourier inversion on `Multiplicative (ElemLieModel n m r F)` in the conjugate
convention. -/
theorem elemPontryagin_fourier_inversion
    (ϕ : ElemLieSchwartz n m r F) (g : Multiplicative (ElemLieModel n m r F))
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (ElemDualFinite F)] [BorelSpace (ElemDualFinite F)]
    [MeasurableSpace (Multiplicative (ElemLieModel n m r F))]
    [BorelSpace (Multiplicative (ElemLieModel n m r F))]
    [MeasurableSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))]
    [BorelSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))] :
    ∫ χ, (∫ y, ϕ y.toAdd * star (χ y : ℂ) ∂elemMulHaarMeasure n m r F) * (χ g : ℂ)
      ∂elemMulDualHaarMeasure n m r F = ϕ g.toAdd := by
  let _ : BorelSpace (ElemLieModel n m r F) := borelSpace_elemAbelianModel' n m r F
  let _ : BorelSpace (ElemLieModel n r m (ElemDualFinite F)) :=
    borelSpace_elemAbelianModel' n r m (ElemDualFinite F)
  let eG : ElemLieModel n m r F ≃ᵐ Multiplicative (ElemLieModel n m r F) :=
    (ofAddHomeomorph _).toMeasurableEquiv
  let eD : ElemLieModel n r m (ElemDualFinite F) ≃ᵐ
      PontryaginDual (Multiplicative (ElemLieModel n m r F)) :=
    ((ofAddHomeomorph _).trans
      (elemPontryaginDualEquiv (n := n) (m := m) (r := r) (F := F)).symm.toHomeomorph
    ).toMeasurableEquiv
  have hinner : ∀ χ : PontryaginDual (Multiplicative (ElemLieModel n m r F)),
      ∫ y, ϕ y.toAdd * star (χ y : ℂ) ∂elemMulHaarMeasure n m r F =
        ∫ y, ϕ y * star (χ (Multiplicative.ofAdd y) : ℂ) ∂elemHaarMeasure n m r F := fun χ ↦ by
    change ∫ y, ϕ y.toAdd * star (χ y : ℂ) ∂(Measure.map eG (elemHaarMeasure n m r F)) = _
    rw [integral_map_equiv eG]; rfl
  simp_rw [hinner]
  change ∫ χ, (∫ y, ϕ y * star (χ (Multiplicative.ofAdd y) : ℂ) ∂elemHaarMeasure n m r F) *
      (χ g : ℂ) ∂(Measure.map eD (elemDualHaarMeasure n m r F)) = _
  rw [integral_map_equiv eD]
  exact elemFourierTransform_inversion ϕ g.toAdd

omit [Fintype F] in
private lemma locallyCompactSpace_pontryaginDual :
    LocallyCompactSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F))) :=
  ((ofAddHomeomorph _).trans
    (elemPontryaginDualEquiv (n := n) (m := m) (r := r) (F := F)).symm.toHomeomorph
  ).locallyCompactSpace_iff.1 inferInstance

private lemma integral_fourierPos_eq_fourier
    [MeasurableSpace (Multiplicative (ElemLieModel n m r F))]
    [MeasurableSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))]
    [BorelSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))]
    (μ : Measure (Multiplicative (ElemLieModel n m r F)))
    (μDual : Measure (PontryaginDual (Multiplicative (ElemLieModel n m r F))))
    [Measure.IsHaarMeasure μDual] [Measure.Regular μDual]
    (ϕ : ElemLieSchwartz n m r F) (g : Multiplicative (ElemLieModel n m r F)) :
    ∫ χ, (∫ y, ϕ y.toAdd * (χ y : ℂ) ∂μ) * star (χ g : ℂ) ∂μDual =
      ∫ χ, (∫ y, ϕ y.toAdd * star (χ y : ℂ) ∂μ) * (χ g : ℂ) ∂μDual := by
  have : LocallyCompactSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F))) :=
    locallyCompactSpace_pontryaginDual
  have : Measure.IsInvInvariant μDual := inferInstance
  rw [← integral_inv_eq_self _ μDual]
  refine integral_congr_ae (.of_forall fun χ ↦ ?_)
  have hstar : ∀ y, (χ⁻¹ y : ℂ) = star (χ y : ℂ) := fun y ↦ Circle.coe_inv_eq_conj (χ y)
  simp_rw [hstar, star_star]

/-- Pointwise Fourier inversion on `Multiplicative (ElemLieModel n m r F)` in the positive
convention. -/
theorem elemPontryagin_fourierPos_inversion
    (ϕ : ElemLieSchwartz n m r F) (g : Multiplicative (ElemLieModel n m r F))
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (ElemDualFinite F)] [BorelSpace (ElemDualFinite F)]
    [MeasurableSpace (Multiplicative (ElemLieModel n m r F))]
    [BorelSpace (Multiplicative (ElemLieModel n m r F))]
    [MeasurableSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))]
    [BorelSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))] :
    ∫ χ, (∫ y, ϕ y.toAdd * (χ y : ℂ) ∂elemMulHaarMeasure n m r F) * star (χ g : ℂ)
      ∂elemMulDualHaarMeasure n m r F = ϕ g.toAdd := by
  have : Measure.IsHaarMeasure (elemMulDualHaarMeasure n m r F) :=
    isHaarMeasure_elemMulDualHaarMeasure n m r F
  have : Measure.Regular (elemMulDualHaarMeasure n m r F) :=
    regular_elemMulDualHaarMeasure n m r F
  rw [integral_fourierPos_eq_fourier]
  exact elemPontryagin_fourier_inversion ϕ g

/-- Canonical unit-normalized Gaussian Schwartz–Bruhat function on `ElemLieModel n m r F`,
equal to `exp(-‖x‖²)` on the `(0, 0)` discrete slice and `0` elsewhere. -/
def elemGaussianSchwartz : ElemLieSchwartz n m r F := by
  classical
  exact
    { toFun := fun g ↦ if g.2.2.1 = 0 ∧ g.2.2.2 = 0 then Complex.exp (-‖g.1‖ ^ 2) else 0
      smooth' := fun z a ↦ by
        by_cases h : z = 0 ∧ a = 0
        · simp only [toContElem_def, h, and_self, ↓reduceIte]
          let L₁ : ContPart n m →L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.fst ℝ _ _
          have heq : (fun p : ContPart n m ↦ Complex.exp (-(‖p.1‖ : ℂ) ^ 2)) =
              (fun x : EuclideanSpace ℝ (Fin n) ↦
                SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := (1 : ℂ)) (by simp) x) ∘
                L₁ := funext fun p ↦ by simp [L₁, SchwartzMap.gaussian_apply]
          rw [heq]
          exact ((SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := (1 : ℂ))
            (by simp)).smooth ⊤).comp L₁.contDiff
        · simp only [toContElem_def, h, ↓reduceIte]; exact contDiff_const
      decay' := fun k p ↦ by
        let g₀ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
          SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := (1 : ℂ)) (by simp)
        refine ⟨2 ^ k * (SchwartzMap.seminorm ℂ 0 p g₀ + SchwartzMap.seminorm ℂ k p g₀),
          fun x θ z a ↦ ?_⟩
        by_cases h : z = 0 ∧ a = 0
        · rcases h with ⟨rfl, rfl⟩
          let L₁ : ContPart n m →L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearMap.fst ℝ _ _
          have hL₁ : ‖L₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
            fun v ↦ by simpa [L₁] using norm_fst_le v
          have hlift : (fun q : ContPart n m ↦
              if (toContElem q (0 : Fin r → ℤ) (0 : F)).2.2.1 = 0 ∧
                  (toContElem q (0 : Fin r → ℤ) (0 : F)).2.2.2 = 0 then
                Complex.exp (-‖(toContElem q (0 : Fin r → ℤ) (0 : F)).1‖ ^ 2) else 0) =
              (g₀ : EuclideanSpace ℝ (Fin n) → ℂ) ∘ L₁ :=
            funext fun q ↦ by simp [toContElem_def, g₀, L₁, SchwartzMap.gaussian_apply]
          rw [hlift]
          have hcomp : ‖iteratedFDeriv ℝ p ((g₀ : EuclideanSpace ℝ (Fin n) → ℂ) ∘ L₁) (x, θ)‖ ≤
              ‖iteratedFDeriv ℝ p (g₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖ :=
            (L₁.norm_iteratedFDeriv_comp_right_le (g₀.smooth ⊤) (x, θ) (i := p)
              (mod_cast le_top)).trans
                (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL₁))
          have hw : elemWeight x (0 : Fin r → ℤ) = 1 + ‖x‖ := by
            rw [elemWeight_def]; simp
          have hpow : (1 + ‖x‖) ^ k ≤ 2 ^ k * (1 + ‖x‖ ^ k) :=
            (add_pow_le zero_le_one (norm_nonneg x) k).trans (by
              rw [one_pow]; gcongr; exacts [one_le_two, Nat.sub_le k 1])
          have h0 : ‖iteratedFDeriv ℝ p (g₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖ ≤
              SchwartzMap.seminorm ℂ 0 p g₀ := by simpa using g₀.le_seminorm ℂ 0 p x
          have hk := g₀.le_seminorm ℂ k p x
          rw [hw]
          calc _ ≤ (2 ^ k * (1 + ‖x‖ ^ k)) *
                  ‖iteratedFDeriv ℝ p (g₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖ :=
                mul_le_mul hpow hcomp (norm_nonneg _) (by positivity)
            _ = 2 ^ k * (‖iteratedFDeriv ℝ p (g₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖ +
                  ‖x‖ ^ k * ‖iteratedFDeriv ℝ p (g₀ : EuclideanSpace ℝ (Fin n) → ℂ) x‖) := by ring
            _ ≤ 2 ^ k * (SchwartzMap.seminorm ℂ 0 p g₀ + SchwartzMap.seminorm ℂ k p g₀) := by gcongr
        · have hzero : (fun q : ContPart n m ↦
              if (toContElem q z a).2.2.1 = 0 ∧ (toContElem q z a).2.2.2 = 0 then
                Complex.exp (-‖(toContElem q z a).1‖ ^ 2) else 0) = fun _ ↦ (0 : ℂ) :=
            funext fun q ↦ by simp [toContElem_def, h]
          rw [hzero]
          have hd0 : iteratedFDeriv ℝ p (fun _ : ContPart n m ↦ (0 : ℂ)) (x, θ) = 0 := by
            cases p with
            | zero => ext; simp
            | succ p' =>
              exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := ContPart n m)
                (Nat.succ_ne_zero p') (0 : ℂ)) (x, θ)
          rw [hd0, norm_zero, mul_zero]
          exact mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) }

/-- Pointwise formula for `elemGaussianSchwartz`. -/
theorem elemGaussianSchwartz_apply (g : ElemLieModel n m r F) :
    (elemGaussianSchwartz (n := n) (m := m) (r := r) (F := F)) g =
      by classical exact if g.2.2.1 = 0 ∧ g.2.2.2 = 0 then Complex.exp (-‖g.1‖ ^ 2) else 0 := by
  change (by classical exact
    if g.2.2.1 = 0 ∧ g.2.2.2 = 0 then Complex.exp (-‖g.1‖ ^ 2) else 0) = _
  rfl

/-- Evaluation of `elemGaussianSchwartz` at the origin equals `1`. -/
@[simp, grind =]
theorem elemGaussianSchwartz_apply_zero :
    (elemGaussianSchwartz (n := n) (m := m) (r := r) (F := F)) (0, 0, 0, 0) = 1 := by
  rw [elemGaussianSchwartz_apply]
  simp

/-- For any regular Haar measure `μ` on `Multiplicative (ElemLieModel n m r F)`, there exists
a unique regular Haar measure `μDual` on its Pontryagin dual such that pointwise Fourier inversion
holds in the conjugate convention. -/
theorem elemPontryagin_fourier_inversion_of_haar
    [MeasurableSpace (Multiplicative (ElemLieModel n m r F))]
    [BorelSpace (Multiplicative (ElemLieModel n m r F))]
    (μ : Measure (Multiplicative (ElemLieModel n m r F)))
    [Measure.IsHaarMeasure μ] [Measure.Regular μ]
    [MeasurableSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))]
    [BorelSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))] :
    ∃! μDual : Measure (PontryaginDual (Multiplicative (ElemLieModel n m r F))),
      Measure.IsHaarMeasure μDual ∧ Measure.Regular μDual ∧
        ∀ (ϕ : ElemLieSchwartz n m r F) (g : Multiplicative (ElemLieModel n m r F)),
          ∫ χ, (∫ y, ϕ y.toAdd * star (χ y : ℂ) ∂μ) * (χ g : ℂ) ∂μDual = ϕ g.toAdd := by
  let _ : MeasurableSpace F := borel F
  have _ : BorelSpace F := ⟨rfl⟩
  let _ : MeasurableSpace (ElemDualFinite F) := borel (ElemDualFinite F)
  have _ : BorelSpace (ElemDualFinite F) := ⟨rfl⟩
  have : Measure.IsHaarMeasure (elemMulHaarMeasure n m r F) :=
    isHaarMeasure_elemMulHaarMeasure n m r F
  have : Measure.Regular (elemMulHaarMeasure n m r F) :=
    regular_elemMulHaarMeasure n m r F
  have : Measure.IsHaarMeasure (elemMulDualHaarMeasure n m r F) :=
    isHaarMeasure_elemMulDualHaarMeasure n m r F
  have : Measure.Regular (elemMulDualHaarMeasure n m r F) :=
    regular_elemMulDualHaarMeasure n m r F
  have : LocallyCompactSpace (Multiplicative (ElemLieModel n m r F)) :=
    (ofAddHomeomorph _).locallyCompactSpace_iff.1 inferInstance
  have : LocallyCompactSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F))) :=
    locallyCompactSpace_pontryaginDual
  let c : ℝ≥0 := Measure.haarScalarFactor μ (elemMulHaarMeasure n m r F)
  have hc_ne : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne'
  have hμ : μ = (c : ℝ≥0∞) • elemMulHaarMeasure n m r F :=
    Measure.isMulLeftInvariant_eq_smul_of_regular μ (elemMulHaarMeasure n m r F)
  have hscale : ∀ (d : ℝ≥0) (ϕ : ElemLieSchwartz n m r F)
      (g : Multiplicative (ElemLieModel n m r F)),
      ∫ χ, (∫ y, ϕ y.toAdd * star (χ y : ℂ) ∂((c : ℝ≥0∞) • elemMulHaarMeasure n m r F)) *
          (χ g : ℂ) ∂((d : ℝ≥0∞) • elemMulDualHaarMeasure n m r F) =
        (d * c : ℂ) * ϕ g.toAdd := fun d ϕ g ↦ by
    rw [integral_smul_measure]
    have hinner : (fun χ : PontryaginDual (Multiplicative (ElemLieModel n m r F)) ↦
        (∫ y, ϕ y.toAdd * star (χ y : ℂ) ∂((c : ℝ≥0∞) • elemMulHaarMeasure n m r F)) * (χ g : ℂ)) =
        fun χ ↦ (c : ℂ) * ((∫ y, ϕ y.toAdd * star (χ y : ℂ) ∂elemMulHaarMeasure n m r F) *
          (χ g : ℂ)) := funext fun χ ↦ by
      rw [integral_smul_measure]
      change ((((c : ℝ≥0∞).toReal) • ∫ y, ϕ y.toAdd * star (χ y : ℂ) ∂elemMulHaarMeasure n m r F) *
        (χ g : ℂ)) = _
      simp only [ENNReal.coe_toReal, Complex.real_smul]; ring
    rw [hinner, integral_const_mul]
    change (((d : ℝ≥0∞).toReal) • ((c : ℂ) * ∫ χ,
      (∫ y, ϕ y.toAdd * star (χ y : ℂ) ∂elemMulHaarMeasure n m r F) * (χ g : ℂ)
      ∂elemMulDualHaarMeasure n m r F)) = _
    rw [elemPontryagin_fourier_inversion]
    simp only [ENNReal.coe_toReal, Complex.real_smul]; ring
  refine ⟨(c⁻¹ : ℝ≥0) • elemMulDualHaarMeasure n m r F, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact Measure.IsHaarMeasure.nnreal_smul _ (inv_ne_zero hc_ne)
  · infer_instance
  · intro ϕ g
    change ∫ χ, (∫ y, ϕ y.toAdd * star (χ y : ℂ) ∂μ) * (χ g : ℂ)
      ∂(((c⁻¹ : ℝ≥0) : ℝ≥0∞) • elemMulDualHaarMeasure n m r F) = _
    rw [hμ, hscale c⁻¹ ϕ g, NNReal.coe_inv]
    have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc_ne
    rw [Complex.ofReal_inv, inv_mul_cancel₀ hcC, one_mul]
  · rintro ν ⟨hHaar, hReg, hinv⟩
    let d : ℝ≥0 := Measure.haarScalarFactor ν (elemMulDualHaarMeasure n m r F)
    have hν : ν = (d : ℝ≥0∞) • elemMulDualHaarMeasure n m r F :=
      Measure.isMulLeftInvariant_eq_smul_of_regular ν (elemMulDualHaarMeasure n m r F)
    have hval := hinv (elemGaussianSchwartz (n := n) (m := m) (r := r) (F := F))
      (Multiplicative.ofAdd (0, 0, 0, 0))
    rw [hμ, hν, hscale d, toAdd_ofAdd, elemGaussianSchwartz_apply_zero, mul_one] at hval
    have hdcR : d * c = 1 := by
      have : ((d * c : ℝ≥0) : ℂ) = (1 : ℂ) := by simpa using hval
      exact_mod_cast this
    rw [hν, eq_inv_of_mul_eq_one_left hdcR]; rfl

/-- For any regular Haar measure `μ` on `Multiplicative (ElemLieModel n m r F)`, there exists
a unique regular Haar measure `μDual` on its Pontryagin dual such that pointwise Fourier inversion
holds in the positive convention; it coincides with the conjugate-convention dual Haar measure. -/
theorem elemPontryagin_fourierPos_inversion_of_haar
    [MeasurableSpace (Multiplicative (ElemLieModel n m r F))]
    [BorelSpace (Multiplicative (ElemLieModel n m r F))]
    (μ : Measure (Multiplicative (ElemLieModel n m r F)))
    [Measure.IsHaarMeasure μ] [Measure.Regular μ]
    [MeasurableSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))]
    [BorelSpace (PontryaginDual (Multiplicative (ElemLieModel n m r F)))] :
    ∃! μDual : Measure (PontryaginDual (Multiplicative (ElemLieModel n m r F))),
      Measure.IsHaarMeasure μDual ∧ Measure.Regular μDual ∧
        ∀ (ϕ : ElemLieSchwartz n m r F) (g : Multiplicative (ElemLieModel n m r F)),
          ∫ χ, (∫ y, ϕ y.toAdd * (χ y : ℂ) ∂μ) * star (χ g : ℂ) ∂μDual = ϕ g.toAdd := by
  obtain ⟨μDual, ⟨hHaar, hReg, hinv⟩, huniq⟩ :=
    elemPontryagin_fourier_inversion_of_haar μ
  refine ⟨μDual, ⟨hHaar, hReg, fun ϕ g ↦ ?_⟩, fun ν ⟨hH, hR, hi⟩ ↦
    huniq ν ⟨hH, hR, fun ϕ g ↦ ?_⟩⟩
  · rw [integral_fourierPos_eq_fourier]; exact hinv ϕ g
  · rw [← integral_fourierPos_eq_fourier]; exact hi ϕ g

end PontryaginInversion

end SchwartzBruhat
