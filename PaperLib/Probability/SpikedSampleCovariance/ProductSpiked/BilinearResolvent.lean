/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SilversteinApprox

/-!
# Bilinear-Form Deterministic Equivalent for Anisotropic Sample Covariance Resolvents

This file proves quantitative `O(n⁻¹/²)` bias and `O(n⁻¹)` `L²` concentration bounds comparing
bilinear forms `uᴴ R(z) v` of the anisotropic sample covariance resolvent against the
finite-sample deterministic equivalent `detResolvent P A W z`.

## Main results

* `ProbabilityTheory.norm_integral_bilinear_sub_detResolvent_le`:
  quantitative `O(n⁻¹/²)` bound on `‖𝔼[uᴴ (R(z) - D(z)) v]‖`.
* `ProbabilityTheory.integral_norm_bilinear_sub_detResolvent_sq_le`:
  quantitative `O(n⁻¹)` `L²` bound on `𝔼[‖uᴴ (R(z) - D(z)) v‖²]`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix MatrixOrder ComplexConjugate BigOperators Matrix.Norms.L2Operator
open scoped InnerProductSpace

namespace ProbabilityTheory

section BilinearDeterministicEquivalent

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Quantitative `O(n⁻¹/²)` bilinear-form bias bound against `detResolvent`**:
for PSD `A`, bounded standardized array `W`, deterministic `u v : Fin p → ℂ`, and `0 < z.im`,
`‖𝔼[uᴴ (R(z) - D(z)) v]‖ = O((n⁻¹ + √(betaErrSq)) * ‖u‖₂ ‖v‖₂)`. -/
theorem norm_integral_bilinear_sub_detResolvent_le {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (u v : Fin p → ℂ) {z : ℂ} (hz : 0 < z.im) :
    ‖∫ ω, star u ⬝ᵥ ((anisotropicResolvent A (W ω) z - detResolvent P A W z) *ᵥ v) ∂P‖ ≤
      ((‖z‖ / z.im) ^ 2 * ‖A‖ ^ 2 / ((n : ℝ) * z.im ^ 3) +
        √(betaErrSq p n M₄ ‖A‖ z) * √(M₄ + 3) * ‖A‖ / z.im ^ 2) *
        √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) := by
  by_cases hp : p = 0
  · subst hp; simp [dotProduct]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM4_nn : 0 ≤ M₄ :=
    (integral_nonneg fun ω ↦ by positivity).trans
      (hW.1.integral_pow_four_entry_le ⟨0, Nat.pos_of_ne_zero hp⟩ ⟨0, hn⟩)
  set b := detBeta P A W z
  set D := detResolvent P A W z
  have hb_spec := detBeta_spec hA hW.1.aemeasurable hz
  have hb_norm : ‖b‖ ≤ ‖z‖ / z.im := hb_spec.2.1
  have hb_im : b.im ≤ 0 := hb_spec.2.2.1
  have hD_norm : ‖D‖ ≤ z.im⁻¹ := l2_opNorm_detResolvent_le hA hW.1.aemeasurable hz
  let S := ofRealMat (CFC.sqrt A)
  have hS_sq : S * S = ofRealMat A := by
    rw [← ofRealMat_mul, CFC.sqrt_mul_sqrt_self A hA.nonneg]
  have hS_sym : Sᵀ = S := by
    rw [← ofRealMat_transpose]
    exact congrArg ofRealMat (by
      simpa [Matrix.IsHermitian] using
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq)
  have hS_sq_le : ‖S‖ ^ 2 ≤ ‖A‖ := l2_opNorm_ofRealMat_sqrt_sq_le hA
  have hD_sym : Dᵀ = D := by
    have hA_sym : (ofRealMat A)ᵀ = ofRealMat A := by
      rw [← ofRealMat_transpose]
      exact congrArg ofRealMat (by simpa [Matrix.IsHermitian] using hA.isHermitian.eq)
    have hsym : (b • ofRealMat A - z • 1)ᵀ = b • ofRealMat A - z • 1 := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
        hA_sym]
    rw [show D = (b • ofRealMat A - z • 1)⁻¹ from rfl, Matrix.transpose_nonsing_inv, hsym]
  have hR_sym : ∀ M : Matrix (Fin p) (Fin n) ℝ,
      (anisotropicResolvent A M z)ᵀ = anisotropicResolvent A M z := fun M ↦ by
    have hsym : (ofRealMat (Matrix.anisotropicSampleCovariance A M) - z • 1)ᵀ =
        ofRealMat (Matrix.anisotropicSampleCovariance A M) - z • 1 := by
      have hM_sym : (Matrix.anisotropicSampleCovariance A M)ᵀ =
          Matrix.anisotropicSampleCovariance A M := by
        simpa [Matrix.IsHermitian] using (Matrix.isHermitian_anisotropicSampleCovariance A M).eq
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one,
        ← ofRealMat_transpose, hM_sym]
    rw [anisotropicResolvent_def, Matrix.transpose_nonsing_inv, hsym]
  let ξ0 : Fin p → ℂ := S *ᵥ (D *ᵥ star u)
  have hξ0_sq : ∑ i : Fin p, ‖ξ0 i‖ ^ 2 ≤ ‖A‖ * (∑ i : Fin p, ‖u i‖ ^ 2) / z.im ^ 2 := by
    have hstar_u : ∑ i : Fin p, ‖star u i‖ ^ 2 = ∑ i : Fin p, ‖u i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp
    calc ∑ i : Fin p, ‖ξ0 i‖ ^ 2
        ≤ ‖S‖ ^ 2 * ∑ k : Fin p, ‖(D *ᵥ star u) k‖ ^ 2 := sum_norm_mulVec_sq_le S (D *ᵥ star u)
      _ ≤ ‖A‖ * (z.im⁻¹ ^ 2 * ∑ i : Fin p, ‖u i‖ ^ 2) := by
          gcongr
          rw [← hstar_u]
          exact (sum_norm_mulVec_sq_le D (star u)).trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) hD_norm 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ = ‖A‖ * (∑ i : Fin p, ‖u i‖ ^ 2) / z.im ^ 2 := by rw [div_eq_mul_inv, inv_pow]; ring
  have hbilin_pt : ∀ ω,
      star u ⬝ᵥ ((anisotropicResolvent A (W ω) z - D) *ᵥ v) =
        ((n : ℂ)⁻¹) * ∑ j : Fin n,
          (b * (star u ⬝ᵥ ((D * ofRealMat A * anisotropicResolvent A (W ω) z) *ᵥ v)) -
           anisotropicBeta A (W ω) j z *
             ((star u ⬝ᵥ (D *ᵥ anisotropicColVec A (W ω) j)) *
              ((star (anisotropicColVec A (W ω) j) ᵥ*
                anisotropicLeaveOneOutResolvent A (W ω) j z) ⬝ᵥ v))) := fun ω ↦ by
    have hsub := anisotropicResolvent_sub_det hA (W ω) hz hb_im
    rw [show (b • ofRealMat A - z • 1)⁻¹ = D from rfl] at hsub
    rw [hsub, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul, Matrix.sum_mulVec,
      dotProduct_sum]
    have havg : b * (star u ⬝ᵥ ((D * ofRealMat A * anisotropicResolvent A (W ω) z) *ᵥ v)) =
        ((n : ℂ)⁻¹) * ∑ _j : Fin n,
          b * (star u ⬝ᵥ ((D * ofRealMat A * anisotropicResolvent A (W ω) z) *ᵥ v)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
    rw [havg, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set vj := anisotropicColVec A (W ω) j
    set Rj := anisotropicLeaveOneOutResolvent A (W ω) j z
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    have h1 : star u ⬝ᵥ ((D * Matrix.vecMulVec vj (star vj) * Rj) *ᵥ v) =
        (star u ⬝ᵥ (D *ᵥ vj)) * ((star vj ᵥ* Rj) ⬝ᵥ v) := by
      rw [Matrix.mul_assoc D, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, vecMulVec_mulVec,
        dotProduct_smul, smul_eq_mul, mul_comm]
    rw [h1]
  have hterm_bd : ∀ j : Fin n,
      Integrable (fun ω ↦
        b * (star u ⬝ᵥ ((D * ofRealMat A * anisotropicResolvent A (W ω) z) *ᵥ v)) -
        anisotropicBeta A (W ω) j z *
          ((star u ⬝ᵥ (D *ᵥ anisotropicColVec A (W ω) j)) *
           ((star (anisotropicColVec A (W ω) j) ᵥ*
             anisotropicLeaveOneOutResolvent A (W ω) j z) ⬝ᵥ v))) P ∧
      ‖∫ ω, (b * (star u ⬝ᵥ ((D * ofRealMat A * anisotropicResolvent A (W ω) z) *ᵥ v)) -
        anisotropicBeta A (W ω) j z *
          ((star u ⬝ᵥ (D *ᵥ anisotropicColVec A (W ω) j)) *
           ((star (anisotropicColVec A (W ω) j) ᵥ*
             anisotropicLeaveOneOutResolvent A (W ω) j z) ⬝ᵥ v))) ∂P‖ ≤
        ((‖z‖ / z.im) ^ 2 * ‖A‖ ^ 2 / ((n : ℝ) * z.im ^ 3) +
          √(betaErrSq p n M₄ ‖A‖ z) * √(M₄ + 3) * ‖A‖ / z.im ^ 2) *
          √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) := fun j ↦ by
    let ζFn : Matrix (Fin p) (Fin n) ℝ → Fin p → ℂ := fun M ↦
      S *ᵥ (anisotropicResolvent A M z *ᵥ v)
    let ηFn : Matrix (Fin p) (Fin n) ℝ → Fin p → ℂ := fun M ↦
      S *ᵥ (anisotropicResolvent A M z *ᵥ (ofRealMat A *ᵥ (D *ᵥ star u)))
    let ζ : Ω → Fin p → ℂ := fun ω ↦ ζFn (zeroColP (W ω) j)
    let η : Ω → Fin p → ℂ := fun ω ↦ ηFn (zeroColP (W ω) j)
    have hζ_fn_meas : Measurable ζFn :=
      measurable_pi_iff.2 fun i ↦ Finset.measurable_fun_sum Finset.univ fun k _ ↦
        measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun l _ ↦
          ((Matrix.measurable_apply (i := k) (j := l)).comp
            (measurable_anisotropicResolvent (n := n) A z)).mul measurable_const)
    have hη_fn_meas : Measurable ηFn :=
      measurable_pi_iff.2 fun i ↦ Finset.measurable_fun_sum Finset.univ fun k _ ↦
        measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun l _ ↦
          ((Matrix.measurable_apply (i := k) (j := l)).comp
            (measurable_anisotropicResolvent (n := n) A z)).mul measurable_const)
    have hζ_meas : AEMeasurable ζ P :=
      hζ_fn_meas.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
    have hη_meas : AEMeasurable η P :=
      hη_fn_meas.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
    have hX_col_indep : iIndepFun (fun (i : Fin p) ω ↦ W ω i j) P :=
      hW.1.iIndepFun.precomp (g := fun i : Fin p ↦ (i, j)) (fun _ _ h ↦ (Prod.mk.inj h).1)
    have hζ_sq : ∀ ω, ∑ i : Fin p, ‖ζ ω i‖ ^ 2 ≤ ‖A‖ * (∑ i : Fin p, ‖v i‖ ^ 2) / z.im ^ 2 :=
      fun ω ↦ by
      set Rj := anisotropicLeaveOneOutResolvent A (W ω) j z
      have hRj : ‖Rj‖ ≤ z.im⁻¹ := l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz
      calc ∑ i : Fin p, ‖ζ ω i‖ ^ 2
          ≤ ‖S‖ ^ 2 * ∑ k : Fin p, ‖(Rj *ᵥ v) k‖ ^ 2 := sum_norm_mulVec_sq_le S (Rj *ᵥ v)
        _ ≤ ‖A‖ * (z.im⁻¹ ^ 2 * ∑ i : Fin p, ‖v i‖ ^ 2) := by
            gcongr
            exact (sum_norm_mulVec_sq_le Rj v).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hRj 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        _ = ‖A‖ * (∑ i : Fin p, ‖v i‖ ^ 2) / z.im ^ 2 := by rw [div_eq_mul_inv, inv_pow]; ring
    have hη_sq : ∀ ω, ∑ i : Fin p, ‖η ω i‖ ^ 2 ≤ ‖A‖ ^ 3 * (∑ i : Fin p, ‖u i‖ ^ 2) / z.im ^ 4 :=
      fun ω ↦ by
      set Rj := anisotropicLeaveOneOutResolvent A (W ω) j z
      have hRj : ‖Rj‖ ≤ z.im⁻¹ := l2_opNorm_anisotropicResolvent_le A (zeroColP (W ω) j) hz
      have hA_op : ‖ofRealMat A‖ ≤ ‖A‖ := l2_opNorm_ofRealMat_le A
      have hstar_u : ∑ i : Fin p, ‖star u i‖ ^ 2 = ∑ i : Fin p, ‖u i‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by simp
      calc ∑ i : Fin p, ‖η ω i‖ ^ 2
          ≤ ‖S‖ ^ 2 * ∑ k : Fin p, ‖(Rj *ᵥ (ofRealMat A *ᵥ (D *ᵥ star u))) k‖ ^ 2 :=
            sum_norm_mulVec_sq_le S _
        _ ≤ ‖A‖ * (z.im⁻¹ ^ 2 * ∑ k : Fin p, ‖(ofRealMat A *ᵥ (D *ᵥ star u)) k‖ ^ 2) := by
            gcongr
            exact (sum_norm_mulVec_sq_le Rj _).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hRj 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        _ ≤ ‖A‖ * (z.im⁻¹ ^ 2 * (‖A‖ ^ 2 * ∑ k : Fin p, ‖(D *ᵥ star u) k‖ ^ 2)) := by
            gcongr
            exact (sum_norm_mulVec_sq_le (ofRealMat A) _).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hA_op 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        _ ≤ ‖A‖ * (z.im⁻¹ ^ 2 * (‖A‖ ^ 2 * (z.im⁻¹ ^ 2 * ∑ i : Fin p, ‖u i‖ ^ 2))) := by
            gcongr
            rw [← hstar_u]
            exact (sum_norm_mulVec_sq_le D (star u)).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hD_norm 2)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        _ = ‖A‖ ^ 3 * (∑ i : Fin p, ‖u i‖ ^ 2) / z.im ^ 4 := by
            rw [div_eq_mul_inv, inv_pow]; ring
    have hdot_u : ∀ ω, star u ⬝ᵥ (D *ᵥ anisotropicColVec A (W ω) j) =
        (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ0 := fun ω ↦ by
      rw [anisotropicColVec_eq_mulVec A (W ω) j]
      calc star u ⬝ᵥ (D *ᵥ (S *ᵥ fun i ↦ (W ω i j : ℂ)))
          = (star u ᵥ* (D * S)) ⬝ᵥ (fun i ↦ (W ω i j : ℂ)) := by
            rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ((D * S)ᵀ *ᵥ star u) := by
            rw [dotProduct_comm, Matrix.mulVec_transpose]
        _ = (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ0 := by
            rw [Matrix.transpose_mul, hS_sym, hD_sym, ← Matrix.mulVec_mulVec]
    have hdot_v : ∀ ω, (star (anisotropicColVec A (W ω) j) ᵥ*
        anisotropicLeaveOneOutResolvent A (W ω) j z) ⬝ᵥ v =
        (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω := fun ω ↦ by
      set Rj := anisotropicLeaveOneOutResolvent A (W ω) j z
      have hsv : star (anisotropicColVec A (W ω) j) = S *ᵥ fun i ↦ (W ω i j : ℂ) := by
        rw [star_anisotropicColVec, anisotropicColVec_eq_mulVec]
      rw [hsv]
      calc (S *ᵥ fun i ↦ (W ω i j : ℂ)) ᵥ* Rj ⬝ᵥ v
          = (S *ᵥ fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (Rj *ᵥ v) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = (Rj *ᵥ v) ⬝ᵥ (S *ᵥ fun i ↦ (W ω i j : ℂ)) := dotProduct_comm _ _
        _ = ((Rj *ᵥ v) ᵥ* S) ⬝ᵥ (fun i ↦ (W ω i j : ℂ)) := Matrix.dotProduct_mulVec _ _ _
        _ = (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (Sᵀ *ᵥ (Rj *ᵥ v)) := by
            rw [dotProduct_comm, Matrix.mulVec_transpose]
        _ = (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω := by rw [hS_sym]; rfl
    have hdot_uDAR : ∀ ω, star u ⬝ᵥ ((D * ofRealMat A *
        anisotropicLeaveOneOutResolvent A (W ω) j z) *ᵥ anisotropicColVec A (W ω) j) =
        (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ η ω := fun ω ↦ by
      set Rj := anisotropicLeaveOneOutResolvent A (W ω) j z
      have hA_sym : (ofRealMat A)ᵀ = ofRealMat A := by
        rw [← ofRealMat_transpose]
        exact congrArg ofRealMat (by simpa [Matrix.IsHermitian] using hA.isHermitian.eq)
      rw [anisotropicColVec_eq_mulVec A (W ω) j]
      calc star u ⬝ᵥ ((D * ofRealMat A * Rj) *ᵥ (S *ᵥ fun i ↦ (W ω i j : ℂ)))
          = (star u ᵥ* (D * ofRealMat A * Rj * S)) ⬝ᵥ (fun i ↦ (W ω i j : ℂ)) := by
            rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ((D * ofRealMat A * Rj * S)ᵀ *ᵥ star u) := by
            rw [dotProduct_comm, Matrix.mulVec_transpose]
        _ = (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ η ω := by
            have hRj_sym : Rjᵀ = Rj := hR_sym (zeroColP (W ω) j)
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hS_sym,
              hD_sym, hA_sym, hRj_sym, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              ← Matrix.mulVec_mulVec]
            rfl
    have hξ0_ζ_dot : ∀ ω, ξ0 ⬝ᵥ ζ ω =
        star u ⬝ᵥ ((D * ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z) *ᵥ v) :=
      fun ω ↦ by
      set Rj := anisotropicLeaveOneOutResolvent A (W ω) j z
      calc ξ0 ⬝ᵥ ζ ω
          = (S *ᵥ (D *ᵥ star u)) ⬝ᵥ (S *ᵥ (Rj *ᵥ v)) := rfl
        _ = ((D *ᵥ star u) ᵥ* Sᵀ) ⬝ᵥ (S *ᵥ (Rj *ᵥ v)) := by
            rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
        _ = (D *ᵥ star u) ⬝ᵥ (S *ᵥ (S *ᵥ (Rj *ᵥ v))) := by rw [hS_sym, ← Matrix.dotProduct_mulVec]
        _ = (star u ᵥ* Dᵀ) ⬝ᵥ ((ofRealMat A * Rj) *ᵥ v) := by
            rw [Matrix.mulVec_mulVec, hS_sq, Matrix.mulVec_mulVec, ← Matrix.mulVec_transpose,
              Matrix.transpose_transpose]
        _ = star u ⬝ᵥ ((D * ofRealMat A * Rj) *ᵥ v) := by
            rw [hD_sym, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hEq_bilin : ∫ ω, ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ0) *
        ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω) ∂P =
        ∫ ω, star u ⬝ᵥ ((D * ofRealMat A *
          anisotropicLeaveOneOutResolvent A (W ω) j z) *ᵥ v) ∂P := by
      have hind_p : IndepFun (fun ω ↦ (ξ0, ζ ω)) (fun ω i ↦ W ω i j) P :=
        (indepFun_zeroCol_col hW.1 j).comp (measurable_const.prodMk hζ_fn_meas) measurable_id
      have hξ0_e : ∀ (_ : Ω) (i : Fin p), ‖ξ0 i‖ ≤ √(‖A‖ * (∑ k : Fin p, ‖u k‖ ^ 2) / z.im ^ 2) :=
        fun _ i ↦ Real.le_sqrt_of_sq_le <|
          (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖ξ0 k‖) (Finset.mem_univ i)).trans hξ0_sq
      have hζ_e : ∀ ω i, ‖ζ ω i‖ ≤ √(‖A‖ * (∑ k : Fin p, ‖v k‖ ^ 2) / z.im ^ 2) := fun ω i ↦
        Real.le_sqrt_of_sq_le <|
          (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖ζ ω k‖) (Finset.mem_univ i)).trans (hζ_sq ω)
      have h1 := integral_dotProduct_mul_dotProduct_eq_integral_dotProduct hX_col_indep
        (fun i ↦ hW.1.aemeasurable_entry i j) (fun ω i ↦ hW.2 ω i j)
        (fun i ↦ hW.1.integral_entry i j) (fun i ↦ hW.1.integral_sq_entry i j)
        aemeasurable_const hζ_meas hind_p hξ0_e hζ_e
      simpa only [hξ0_ζ_dot] using h1
    have hbilin_meas : ∀ (B : Matrix (Fin p) (Fin p) ℂ),
        Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
          star u ⬝ᵥ ((B * anisotropicResolvent A M z) *ᵥ v)) := fun B ↦
      Finset.measurable_fun_sum Finset.univ fun i _ ↦ measurable_const.mul <|
        Finset.measurable_fun_sum Finset.univ fun k _ ↦
          (Finset.measurable_fun_sum Finset.univ fun l _ ↦
            measurable_const.mul ((Matrix.measurable_apply (i := l) (j := k)).comp
              (measurable_anisotropicResolvent (n := n) A z))).mul measurable_const
    have hbilin_bd_mat : ∀ (B : Matrix (Fin p) (Fin p) ℂ) (M : Matrix (Fin p) (Fin n) ℝ),
        ‖star u ⬝ᵥ ((B * anisotropicResolvent A M z) *ᵥ v)‖ ≤
          ‖B‖ * z.im⁻¹ * √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) := fun B M ↦ by
      let uE : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 u
      let vE : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 v
      have hinner : ⟪uE, (B * anisotropicResolvent A M z).toEuclideanLin vE⟫_ℂ =
          star u ⬝ᵥ ((B * anisotropicResolvent A M z) *ᵥ v) := by
        simp [uE, vE, PiLp.inner_apply, dotProduct, RCLike.star_def, mul_comm]
      have huE : ‖uE‖ = √(∑ i : Fin p, ‖u i‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg uE), EuclideanSpace.norm_sq_eq]
      have hvE : ‖vE‖ = √(∑ i : Fin p, ‖v i‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg vE), EuclideanSpace.norm_sq_eq]
      calc ‖star u ⬝ᵥ ((B * anisotropicResolvent A M z) *ᵥ v)‖
          = ‖⟪uE, (B * anisotropicResolvent A M z).toEuclideanLin vE⟫_ℂ‖ := by rw [hinner]
        _ ≤ ‖uE‖ * ‖(B * anisotropicResolvent A M z).toEuclideanLin vE‖ := norm_inner_le_norm _ _
        _ ≤ ‖uE‖ * (‖B * anisotropicResolvent A M z‖ * ‖vE‖) := by
            gcongr; exact (B * anisotropicResolvent A M z).l2_opNorm_mulVec vE
        _ ≤ ‖uE‖ * ((‖B‖ * z.im⁻¹) * ‖vE‖) := by
            gcongr
            exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
              (l2_opNorm_anisotropicResolvent_le A M hz) (norm_nonneg B))
        _ = ‖B‖ * z.im⁻¹ * √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) := by
            rw [huE, hvE]; ring
    have hint1 : Integrable (fun ω ↦
        b * (star u ⬝ᵥ ((D * ofRealMat A * anisotropicResolvent A (W ω) z) *ᵥ v))) P :=
      (Integrable.of_bound ((hbilin_meas (D * ofRealMat A)).comp_aemeasurable
        hW.1.aemeasurable).aestronglyMeasurable _
        (.of_forall fun ω ↦ hbilin_bd_mat (D * ofRealMat A) (W ω))).const_mul b
    have hint_Rj : Integrable (fun ω ↦
        b * (star u ⬝ᵥ ((D * ofRealMat A * anisotropicLeaveOneOutResolvent A (W ω) j z) *ᵥ v))) P :=
      (Integrable.of_bound ((hbilin_meas (D * ofRealMat A)).comp_aemeasurable
        ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)).aestronglyMeasurable _
        (.of_forall fun ω ↦ hbilin_bd_mat (D * ofRealMat A) (zeroColP (W ω) j))).const_mul b
    have hdot₁_meas : AEMeasurable (fun ω ↦ (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ0) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        (Complex.continuous_ofReal.measurable.comp_aemeasurable
          (hW.1.aemeasurable_entry i j)).mul aemeasurable_const
    have hdot₂_meas : AEMeasurable (fun ω ↦ (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        (Complex.continuous_ofReal.measurable.comp_aemeasurable
          (hW.1.aemeasurable_entry i j)).mul ((measurable_pi_apply i).comp_aemeasurable hζ_meas)
    have hdot₃_meas : AEMeasurable (fun ω ↦ (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ η ω) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        (Complex.continuous_ofReal.measurable.comp_aemeasurable
          (hW.1.aemeasurable_entry i j)).mul ((measurable_pi_apply i).comp_aemeasurable hη_meas)
    have hβ_meas : AEMeasurable (fun ω ↦ anisotropicBeta A (W ω) j z) P := by
      have hm : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦ anisotropicQuadForm A M j z) := by
        have hv_meas : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦ anisotropicColVec A M j) :=
          measurable_pi_iff.2 fun i ↦ Complex.continuous_ofReal.measurable.comp <|
            Finset.measurable_fun_sum Finset.univ fun k _ ↦
              measurable_const.mul (Matrix.measurable_apply (i := k) (j := j))
        have hRj := measurable_anisotropicLeaveOneOutResolvent (n := n) A j z
        refine measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_)
        refine (Complex.continuous_conj.measurable.comp ((measurable_pi_apply i).comp hv_meas)).mul
          (Finset.measurable_fun_sum Finset.univ fun k _ ↦
            ((Matrix.measurable_apply (i := i) (j := k)).comp hRj).mul
              ((measurable_pi_apply k).comp hv_meas))
      exact (measurable_inv.comp (measurable_const.add hm)).comp_aemeasurable hW.1.aemeasurable
    have hprod_bd : ∀ ω, ‖((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ0) *
        ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω)‖ ≤
        √((p : ℝ) * K ^ 2 * (‖A‖ * (∑ i : Fin p, ‖u i‖ ^ 2) / z.im ^ 2)) *
        √((p : ℝ) * K ^ 2 * (‖A‖ * (∑ i : Fin p, ‖v i‖ ^ 2) / z.im ^ 2)) := fun ω ↦ by
      rw [norm_mul]
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (Real.sqrt_nonneg _)
      · exact Real.le_sqrt_of_sq_le <|
          (norm_dotProduct_real_sq_le (fun i ↦ W ω i j) (fun i ↦ hW.2 ω i j) ξ0).trans
            (mul_le_mul_of_nonneg_left hξ0_sq (by positivity))
      · exact Real.le_sqrt_of_sq_le <|
          (norm_dotProduct_real_sq_le (fun i ↦ W ω i j) (fun i ↦ hW.2 ω i j) (ζ ω)).trans
            (mul_le_mul_of_nonneg_left (hζ_sq ω) (by positivity))
    have hint_bprod : Integrable (fun ω ↦
        b * (((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ0) * ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω))) P :=
      (Integrable.of_bound (hdot₁_meas.mul hdot₂_meas).aestronglyMeasurable _
        (.of_forall hprod_bd)).const_mul b
    have hint2 : Integrable (fun ω ↦
        anisotropicBeta A (W ω) j z *
          ((star u ⬝ᵥ (D *ᵥ anisotropicColVec A (W ω) j)) *
           ((star (anisotropicColVec A (W ω) j) ᵥ*
             anisotropicLeaveOneOutResolvent A (W ω) j z) ⬝ᵥ v))) P := by
      simp_rw [hdot_u, hdot_v]
      refine Integrable.of_bound
        (hβ_meas.mul (hdot₁_meas.mul hdot₂_meas)).aestronglyMeasurable
        ((‖z‖ / z.im) *
          (√((p : ℝ) * K ^ 2 * (‖A‖ * (∑ i : Fin p, ‖u i‖ ^ 2) / z.im ^ 2)) *
           √((p : ℝ) * K ^ 2 * (‖A‖ * (∑ i : Fin p, ‖v i‖ ^ 2) / z.im ^ 2))))
        (.of_forall fun ω ↦ ?_)
      rw [norm_mul]
      exact mul_le_mul (norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1 (hprod_bd ω)
        (norm_nonneg _) (by positivity)
    refine ⟨hint1.sub hint2, ?_⟩
    have hsplit :
        ∫ ω, (b * (star u ⬝ᵥ ((D * ofRealMat A * anisotropicResolvent A (W ω) z) *ᵥ v)) -
          anisotropicBeta A (W ω) j z *
            ((star u ⬝ᵥ (D *ᵥ anisotropicColVec A (W ω) j)) *
             ((star (anisotropicColVec A (W ω) j) ᵥ*
               anisotropicLeaveOneOutResolvent A (W ω) j z) ⬝ᵥ v))) ∂P =
        (∫ ω, b * (star u ⬝ᵥ ((D * ofRealMat A * (anisotropicResolvent A (W ω) z -
            anisotropicLeaveOneOutResolvent A (W ω) j z)) *ᵥ v)) ∂P) -
        (∫ ω, (anisotropicBeta A (W ω) j z - b) *
            (((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ0) * ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω)) ∂P) := by
      rw [integral_sub hint1 hint2]
      have h1 : ∫ ω, b * (star u ⬝ᵥ ((D * ofRealMat A * (anisotropicResolvent A (W ω) z -
            anisotropicLeaveOneOutResolvent A (W ω) j z)) *ᵥ v)) ∂P =
          (∫ ω, b * (star u ⬝ᵥ ((D * ofRealMat A * anisotropicResolvent A (W ω) z) *ᵥ v)) ∂P) -
          (∫ ω, b * (star u ⬝ᵥ ((D * ofRealMat A *
            anisotropicLeaveOneOutResolvent A (W ω) j z) *ᵥ v)) ∂P) := by
        rw [← integral_sub hint1 hint_Rj]
        refine integral_congr_ae (.of_forall fun ω ↦ by
          dsimp only
          rw [Matrix.mul_sub, Matrix.sub_mulVec, dotProduct_sub, mul_sub])
      have h2 : ∫ ω, (anisotropicBeta A (W ω) j z - b) *
            (((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ0) * ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω)) ∂P =
          (∫ ω, anisotropicBeta A (W ω) j z *
            ((star u ⬝ᵥ (D *ᵥ anisotropicColVec A (W ω) j)) *
             ((star (anisotropicColVec A (W ω) j) ᵥ*
               anisotropicLeaveOneOutResolvent A (W ω) j z) ⬝ᵥ v)) ∂P) -
          (∫ ω, b * (((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ0) *
            ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω)) ∂P) := by
        rw [← integral_sub hint2 hint_bprod]
        refine integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [hdot_u ω, hdot_v ω]; ring)
      have h3 : ∫ ω, b * (star u ⬝ᵥ ((D * ofRealMat A *
            anisotropicLeaveOneOutResolvent A (W ω) j z) *ᵥ v)) ∂P =
          ∫ ω, b * (((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ0) *
            ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω)) ∂P := by
        rw [integral_const_mul, integral_const_mul, hEq_bilin]
      rw [h1, h2, h3]; ring
    rw [hsplit]
    have hnorm_sum :
        ‖(∫ ω, b * (star u ⬝ᵥ ((D * ofRealMat A * (anisotropicResolvent A (W ω) z -
            anisotropicLeaveOneOutResolvent A (W ω) j z)) *ᵥ v)) ∂P) -
         (∫ ω, (anisotropicBeta A (W ω) j z - b) *
            (((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ0) * ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω)) ∂P)‖ ≤
        (‖z‖ / z.im) ^ 2 * ‖A‖ ^ 2 / ((n : ℝ) * z.im ^ 3) *
          √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) +
        √(betaErrSq p n M₄ ‖A‖ z) * √(M₄ + 3) * ‖A‖ / z.im ^ 2 *
          √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_integral_le_integral_norm _).trans ?_
        have hupd_eq : ∀ ω, b * (star u ⬝ᵥ ((D * ofRealMat A * (anisotropicResolvent A (W ω) z -
            anisotropicLeaveOneOutResolvent A (W ω) j z)) *ᵥ v)) =
            -(b * ((n : ℂ)⁻¹) * anisotropicBeta A (W ω) j z) *
              (((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ η ω) * ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω)) := fun ω ↦ by
          have hupd := anisotropicResolvent_eq_leaveOneOut_sub A (W ω) j hz.ne'
          set Rj := anisotropicLeaveOneOutResolvent A (W ω) j z
          set vj := anisotropicColVec A (W ω) j
          have hdiff : anisotropicResolvent A (W ω) z - Rj =
              -(((n : ℂ)⁻¹ * anisotropicBeta A (W ω) j z) •
                Matrix.vecMulVec (Rj *ᵥ vj) (star vj ᵥ* Rj)) := by
            rw [hupd]; abel
          rw [hdiff, Matrix.mul_neg, Matrix.neg_mulVec, dotProduct_neg, mul_neg,
            Matrix.mul_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
            Matrix.mul_vecMulVec, vecMulVec_mulVec, dotProduct_smul, smul_eq_mul,
            Matrix.mulVec_mulVec, hdot_uDAR ω, hdot_v ω]
          ring
        simp_rw [hupd_eq]
        have hint_lhs : Integrable (fun ω ↦
            ‖-(b * ((n : ℂ)⁻¹) * anisotropicBeta A (W ω) j z) *
              (((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ η ω) * ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω))‖) P := by
          have hrew : (fun ω ↦
              ‖-(b * ((n : ℂ)⁻¹) * anisotropicBeta A (W ω) j z) *
                (((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ η ω) * ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω))‖) =
              fun ω ↦ ‖b * (star u ⬝ᵥ ((D * ofRealMat A * (anisotropicResolvent A (W ω) z -
                anisotropicLeaveOneOutResolvent A (W ω) j z)) *ᵥ v))‖ :=
            funext fun ω ↦ by rw [← hupd_eq ω]
          rw [hrew]
          exact (hint1.sub hint_Rj).norm.congr (.of_forall fun ω ↦ by
            dsimp only [Pi.sub_apply]
            rw [Matrix.mul_sub, Matrix.sub_mulVec, dotProduct_sub, mul_sub])
        have hL2_η : MemLp (fun ω ↦ ‖(fun i ↦ (W ω i j : ℂ)) ⬝ᵥ η ω‖) 2 P :=
          MemLp.of_bound hdot₃_meas.norm.aestronglyMeasurable
            (√((p : ℝ) * K ^ 2 * (‖A‖ ^ 3 * (∑ i : Fin p, ‖u i‖ ^ 2) / z.im ^ 4)))
            (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact Real.le_sqrt_of_sq_le <|
                (norm_dotProduct_real_sq_le (fun i ↦ W ω i j) (fun i ↦ hW.2 ω i j) (η ω)).trans
                  (mul_le_mul_of_nonneg_left (hη_sq ω) (by positivity)))
        have hL2_ζ : MemLp (fun ω ↦ ‖(fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω‖) 2 P :=
          MemLp.of_bound hdot₂_meas.norm.aestronglyMeasurable
            (√((p : ℝ) * K ^ 2 * (‖A‖ * (∑ i : Fin p, ‖v i‖ ^ 2) / z.im ^ 2)))
            (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact Real.le_sqrt_of_sq_le <|
                (norm_dotProduct_real_sq_le (fun i ↦ W ω i j) (fun i ↦ hW.2 ω i j) (ζ ω)).trans
                  (mul_le_mul_of_nonneg_left (hζ_sq ω) (by positivity)))
        have hη_L2_bd : ∫ ω, ‖(fun i ↦ (W ω i j : ℂ)) ⬝ᵥ η ω‖ ^ 2 ∂P ≤
            ‖A‖ ^ 3 * (∑ i : Fin p, ‖u i‖ ^ 2) / z.im ^ 4 :=
          integral_norm_dotProduct_sq_le_of_indepFun hX_col_indep
            (fun i ↦ hW.1.aemeasurable_entry i j) (fun ω i ↦ hW.2 ω i j)
            (fun i ↦ hW.1.integral_entry i j) (fun i ↦ hW.1.integral_sq_entry i j)
            hη_meas ((indepFun_zeroCol_col hW.1 j).comp hη_fn_meas measurable_id) hη_sq
        have hζ_L2_bd : ∫ ω, ‖(fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω‖ ^ 2 ∂P ≤
            ‖A‖ * (∑ i : Fin p, ‖v i‖ ^ 2) / z.im ^ 2 :=
          integral_norm_dotProduct_sq_le_of_indepFun hX_col_indep
            (fun i ↦ hW.1.aemeasurable_entry i j) (fun ω i ↦ hW.2 ω i j)
            (fun i ↦ hW.1.integral_entry i j) (fun i ↦ hW.1.integral_sq_entry i j)
            hζ_meas ((indepFun_zeroCol_col hW.1 j).comp hζ_fn_meas measurable_id) hζ_sq
        have hpt_le : ∀ ω,
            ‖-(b * ((n : ℂ)⁻¹) * anisotropicBeta A (W ω) j z) *
              (((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ η ω) * ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω))‖ ≤
            (‖z‖ / z.im) ^ 2 * (n : ℝ)⁻¹ *
              (‖(fun i ↦ (W ω i j : ℂ)) ⬝ᵥ η ω‖ * ‖(fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω‖) := fun ω ↦ by
          rw [norm_mul, norm_neg, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_mul]
          have hβ1 := (norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1
          have hfac : ‖b‖ * (n : ℝ)⁻¹ * ‖anisotropicBeta A (W ω) j z‖ ≤
              (‖z‖ / z.im) ^ 2 * (n : ℝ)⁻¹ := by
            calc ‖b‖ * (n : ℝ)⁻¹ * ‖anisotropicBeta A (W ω) j z‖
                ≤ (‖z‖ / z.im) * (n : ℝ)⁻¹ * (‖z‖ / z.im) := by gcongr
              _ = (‖z‖ / z.im) ^ 2 * (n : ℝ)⁻¹ := by ring
          exact mul_le_mul_of_nonneg_right hfac (by positivity)
        calc ∫ ω, ‖-(b * ((n : ℂ)⁻¹) * anisotropicBeta A (W ω) j z) *
                (((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ η ω) * ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω))‖ ∂P
            ≤ ∫ ω, (‖z‖ / z.im) ^ 2 * (n : ℝ)⁻¹ *
                (‖(fun i ↦ (W ω i j : ℂ)) ⬝ᵥ η ω‖ * ‖(fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω‖) ∂P :=
              integral_mono hint_lhs ((hL2_η.integrable_mul hL2_ζ).const_mul _) hpt_le
          _ = (‖z‖ / z.im) ^ 2 * (n : ℝ)⁻¹ *
                ∫ ω, ‖(fun i ↦ (W ω i j : ℂ)) ⬝ᵥ η ω‖ * ‖(fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω‖ ∂P :=
              integral_const_mul _ _
          _ ≤ (‖z‖ / z.im) ^ 2 * (n : ℝ)⁻¹ *
                (√(∫ ω, ‖(fun i ↦ (W ω i j : ℂ)) ⬝ᵥ η ω‖ ^ 2 ∂P) *
                 √(∫ ω, ‖(fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω‖ ^ 2 ∂P)) := by
              gcongr
              exact integral_mul_le_sqrt_mul_sqrt hL2_η hL2_ζ (fun _ ↦ norm_nonneg _)
                (fun _ ↦ norm_nonneg _)
          _ ≤ (‖z‖ / z.im) ^ 2 * (n : ℝ)⁻¹ *
                (√(‖A‖ ^ 3 * (∑ i : Fin p, ‖u i‖ ^ 2) / z.im ^ 4) *
                 √(‖A‖ * (∑ i : Fin p, ‖v i‖ ^ 2) / z.im ^ 2)) := by gcongr
          _ = (‖z‖ / z.im) ^ 2 * ‖A‖ ^ 2 / ((n : ℝ) * z.im ^ 3) *
                √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) := by
              have hsq1 : √(‖A‖ ^ 3 * (∑ i : Fin p, ‖u i‖ ^ 2) / z.im ^ 4) *
                  √(‖A‖ * (∑ i : Fin p, ‖v i‖ ^ 2) / z.im ^ 2) =
                  ‖A‖ ^ 2 / z.im ^ 3 * √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) := by
                have hsu : 0 ≤ ∑ i : Fin p, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
                have hsv : 0 ≤ ∑ i : Fin p, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
                rw [← Real.sqrt_mul (by positivity)]
                have heq : ‖A‖ ^ 3 * (∑ i : Fin p, ‖u i‖ ^ 2) / z.im ^ 4 *
                    (‖A‖ * (∑ i : Fin p, ‖v i‖ ^ 2) / z.im ^ 2) =
                    (‖A‖ ^ 2 / z.im ^ 3) ^ 2 *
                      ((∑ i : Fin p, ‖u i‖ ^ 2) * (∑ i : Fin p, ‖v i‖ ^ 2)) := by
                  field_simp [hz.ne']
                rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
                  Real.sqrt_mul hsu]
                ring
              rw [hsq1]; ring
      · refine (norm_integral_le_integral_norm _).trans ?_
        simp_rw [norm_mul]
        have hL2_β : MemLp (fun ω ↦ ‖anisotropicBeta A (W ω) j z - b‖) 2 P :=
          MemLp.of_bound ((hβ_meas.sub aemeasurable_const).norm).aestronglyMeasurable
            (2 * (‖z‖ / z.im)) (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]
              exact (norm_sub_le _ _).trans (by
                linarith [(norm_anisotropicBeta_le_and_im_nonpos A (W ω) j hz).1, hb_norm]))
        have hL2_p : MemLp (fun ω ↦
            ‖((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ0) * ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω)‖) 2 P :=
          MemLp.of_bound ((hdot₁_meas.mul hdot₂_meas).norm).aestronglyMeasurable _
            (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hprod_bd ω)
        have h4bd := integral_norm_dotProduct_mul_dotProduct_sq_le_of_indepFun
          hX_col_indep (fun i ↦ hW.1.aemeasurable_entry i j)
          (fun ω i ↦ hW.2 ω i j) (fun i ↦ hW.1.integral_entry i j)
          (fun i ↦ hW.1.integral_sq_entry i j) (fun i ↦ hW.1.integral_pow_four_entry_le i j)
          hM4_nn aemeasurable_const hζ_meas
          ((indepFun_zeroCol_col hW.1 j).comp (measurable_const.prodMk hζ_fn_meas) measurable_id)
          (by positivity) (by positivity) (fun _ ↦ hξ0_sq) hζ_sq
        have hβ_bd := integral_norm_anisotropicBeta_sub_detBeta_sq_le hn hA hW j hz
        calc ∫ ω, ‖anisotropicBeta A (W ω) j z - b‖ *
              (‖(fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ0‖ * ‖(fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω‖) ∂P
            = ∫ ω, ‖anisotropicBeta A (W ω) j z - b‖ *
                ‖((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ0) * ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω)‖ ∂P := by
              simp only [norm_mul]
          _ ≤ √(∫ ω, ‖anisotropicBeta A (W ω) j z - b‖ ^ 2 ∂P) *
                √(∫ ω, ‖((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ξ0) *
                  ((fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ζ ω)‖ ^ 2 ∂P) :=
              integral_mul_le_sqrt_mul_sqrt hL2_β hL2_p (fun _ ↦ norm_nonneg _)
                (fun _ ↦ norm_nonneg _)
          _ ≤ √(betaErrSq p n M₄ ‖A‖ z) *
                √((M₄ + 3) * (‖A‖ * (∑ i : Fin p, ‖u i‖ ^ 2) / z.im ^ 2) *
                  (‖A‖ * (∑ i : Fin p, ‖v i‖ ^ 2) / z.im ^ 2)) := by gcongr
          _ = √(betaErrSq p n M₄ ‖A‖ z) * √(M₄ + 3) * ‖A‖ / z.im ^ 2 *
                √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) := by
              have hsu : 0 ≤ ∑ i : Fin p, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              have hsv : 0 ≤ ∑ i : Fin p, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
              have heq : (M₄ + 3) * (‖A‖ * (∑ i : Fin p, ‖u i‖ ^ 2) / z.im ^ 2) *
                  (‖A‖ * (∑ i : Fin p, ‖v i‖ ^ 2) / z.im ^ 2) =
                  (M₄ + 3) * ((‖A‖ / z.im ^ 2) ^ 2 *
                    ((∑ i : Fin p, ‖u i‖ ^ 2) * (∑ i : Fin p, ‖v i‖ ^ 2))) := by
                field_simp [hz.ne']
              rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
                Real.sqrt_sq (by positivity), Real.sqrt_mul hsu]
              ring
    exact hnorm_sum.trans_eq (by ring)
  simp_rw [hbilin_pt]
  rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (hterm_bd j).1, norm_mul, norm_inv,
    Complex.norm_natCast]
  calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, ∫ ω, (b * (star u ⬝ᵥ
          ((D * ofRealMat A * anisotropicResolvent A (W ω) z) *ᵥ v)) -
        anisotropicBeta A (W ω) j z *
          ((star u ⬝ᵥ (D *ᵥ anisotropicColVec A (W ω) j)) *
           ((star (anisotropicColVec A (W ω) j) ᵥ*
             anisotropicLeaveOneOutResolvent A (W ω) j z) ⬝ᵥ v))) ∂P‖
      ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖∫ ω, (b * (star u ⬝ᵥ
          ((D * ofRealMat A * anisotropicResolvent A (W ω) z) *ᵥ v)) -
        anisotropicBeta A (W ω) j z *
          ((star u ⬝ᵥ (D *ᵥ anisotropicColVec A (W ω) j)) *
           ((star (anisotropicColVec A (W ω) j) ᵥ*
             anisotropicLeaveOneOutResolvent A (W ω) j z) ⬝ᵥ v))) ∂P‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ ≤ (n : ℝ)⁻¹ * ∑ _j : Fin n, (((‖z‖ / z.im) ^ 2 * ‖A‖ ^ 2 / ((n : ℝ) * z.im ^ 3) +
          √(betaErrSq p n M₄ ‖A‖ z) * √(M₄ + 3) * ‖A‖ / z.im ^ 2) *
          √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ (hterm_bd j).2)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = ((‖z‖ / z.im) ^ 2 * ‖A‖ ^ 2 / ((n : ℝ) * z.im ^ 3) +
          √(betaErrSq p n M₄ ‖A‖ z) * √(M₄ + 3) * ‖A‖ / z.im ^ 2) *
          √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

/-- **`L²` concentration of `uᴴ (R(z) - detResolvent) v`**: combines bilinear variance and
bilinear bias to bound `𝔼[‖uᴴ (R(z) - D(z)) v‖²]` by `O(n⁻¹) * (∑ ‖u_i‖²) * (∑ ‖v_i‖²)`. -/
theorem integral_norm_bilinear_sub_detResolvent_sq_le {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (u v : Fin p → ℂ) {z : ℂ} (hz : 0 < z.im) :
    ∫ ω, ‖star u ⬝ᵥ ((anisotropicResolvent A (W ω) z - detResolvent P A W z) *ᵥ v)‖ ^ 2 ∂P ≤
      (2 * (M₄ + 3) * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / ((n : ℝ) * z.im ^ 4) +
        2 * ((‖z‖ / z.im) ^ 2 * ‖A‖ ^ 2 / ((n : ℝ) * z.im ^ 3) +
          √(betaErrSq p n M₄ ‖A‖ z) * √(M₄ + 3) * ‖A‖ / z.im ^ 2) ^ 2) *
        (∑ i : Fin p, ‖u i‖ ^ 2) * (∑ i : Fin p, ‖v i‖ ^ 2) := by
  by_cases hp : p = 0
  · subst hp; simp [dotProduct]
  set D := detResolvent P A W z
  set μ := ∫ ω', star u ⬝ᵥ (anisotropicResolvent A (W ω') z *ᵥ v) ∂P
  set c := star u ⬝ᵥ (D *ᵥ v)
  have hvar := integral_norm_bilinear_anisotropicResolvent_sub_integral_sq_le hn hA hW u v hz
  have hbias := norm_integral_bilinear_sub_detResolvent_le hn hA hW u v hz
  have hbilin_meas : Measurable (fun B : Matrix (Fin p) (Fin p) ℂ ↦ star u ⬝ᵥ (B *ᵥ v)) :=
    Finset.measurable_fun_sum Finset.univ fun i _ ↦ measurable_const.mul <|
      Finset.measurable_fun_sum Finset.univ fun k _ ↦
        (Matrix.measurable_apply (i := i) (j := k)).mul measurable_const
  have hR_meas : AEMeasurable (fun ω ↦ star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v)) P :=
    (hbilin_meas.comp (measurable_anisotropicResolvent (n := n) A z)).comp_aemeasurable
      hW.1.aemeasurable
  have hR_bd : ∀ B : Matrix (Fin p) (Fin p) ℂ, ‖B‖ ≤ z.im⁻¹ →
      ‖star u ⬝ᵥ (B *ᵥ v)‖ ≤ z.im⁻¹ * √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) :=
    fun B hB ↦ by
      let uE : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 u
      let vE : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 v
      have hinner : ⟪uE, B.toEuclideanLin vE⟫_ℂ = star u ⬝ᵥ (B *ᵥ v) := by
        simp [uE, vE, PiLp.inner_apply, dotProduct, RCLike.star_def, mul_comm]
      have huE : ‖uE‖ = √(∑ i : Fin p, ‖u i‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg uE), EuclideanSpace.norm_sq_eq]
      have hvE : ‖vE‖ = √(∑ i : Fin p, ‖v i‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg vE), EuclideanSpace.norm_sq_eq]
      calc ‖star u ⬝ᵥ (B *ᵥ v)‖ = ‖⟪uE, B.toEuclideanLin vE⟫_ℂ‖ := by rw [hinner]
        _ ≤ ‖uE‖ * ‖B.toEuclideanLin vE‖ := norm_inner_le_norm _ _
        _ ≤ ‖uE‖ * (‖B‖ * ‖vE‖) := by gcongr; exact B.l2_opNorm_mulVec vE
        _ ≤ ‖uE‖ * (z.im⁻¹ * ‖vE‖) := by gcongr
        _ = z.im⁻¹ * √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) := by
            rw [huE, hvE]; ring
  have hR_int : Integrable (fun ω ↦ star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v)) P :=
    Integrable.of_bound hR_meas.aestronglyMeasurable _
      (.of_forall fun ω ↦ hR_bd _ (l2_opNorm_anisotropicResolvent_le A (W ω) hz))
  have hμ_sub_c : μ - c =
      ∫ ω, star u ⬝ᵥ ((anisotropicResolvent A (W ω) z - D) *ᵥ v) ∂P := by
    have h1 : (fun ω ↦ star u ⬝ᵥ ((anisotropicResolvent A (W ω) z - D) *ᵥ v)) =
        fun ω ↦ star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) - c := funext fun ω ↦ by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    rw [h1, integral_sub hR_int (integrable_const c), integral_const, probReal_univ, one_smul]
  have hL2_c : Integrable
      (fun ω ↦ ‖star u ⬝ᵥ ((anisotropicResolvent A (W ω) z - D) *ᵥ v)‖ ^ 2) P := by
    have hrew : (fun ω ↦ ‖star u ⬝ᵥ ((anisotropicResolvent A (W ω) z - D) *ᵥ v)‖ ^ 2) =
        fun ω ↦ ‖star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) - c‖ ^ 2 := funext fun ω ↦ by
      rw [Matrix.sub_mulVec, dotProduct_sub]
    rw [hrew]
    refine Integrable.of_bound
      (((hR_meas.sub aemeasurable_const).norm).pow_const 2).aestronglyMeasurable
      ((z.im⁻¹ * √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) + ‖c‖) ^ 2)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hR_bd _ (l2_opNorm_anisotropicResolvent_le A (W ω) hz)) le_rfl)) 2
  have hL2_μ : Integrable
      (fun ω ↦ ‖star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) - μ‖ ^ 2) P := by
    refine Integrable.of_bound
      (((hR_meas.sub aemeasurable_const).norm).pow_const 2).aestronglyMeasurable
      ((z.im⁻¹ * √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2) + ‖μ‖) ^ 2)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (hR_bd _ (l2_opNorm_anisotropicResolvent_le A (W ω) hz)) le_rfl)) 2
  have hpt : ∀ ω, ‖star u ⬝ᵥ ((anisotropicResolvent A (W ω) z - D) *ᵥ v)‖ ^ 2 ≤
      2 * ‖star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) - μ‖ ^ 2 + 2 * ‖μ - c‖ ^ 2 :=
    fun ω ↦ by
    have heq : star u ⬝ᵥ ((anisotropicResolvent A (W ω) z - D) *ᵥ v) =
        (star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) - μ) + (μ - c) := by
      rw [Matrix.sub_mulVec, dotProduct_sub]; ring
    rw [heq]
    have htri := norm_add_le (star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) - μ) (μ - c)
    have hsq : (‖star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) - μ‖ + ‖μ - c‖) ^ 2 ≤
        2 * ‖star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) - μ‖ ^ 2 + 2 * ‖μ - c‖ ^ 2 := by
      nlinarith [sq_nonneg (‖star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) - μ‖ - ‖μ - c‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hsu : 0 ≤ ∑ i : Fin p, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsv : 0 ≤ ∑ i : Fin p, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc ∫ ω, ‖star u ⬝ᵥ ((anisotropicResolvent A (W ω) z - D) *ᵥ v)‖ ^ 2 ∂P
      ≤ ∫ ω, (2 * ‖star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) - μ‖ ^ 2 +
          2 * ‖μ - c‖ ^ 2) ∂P :=
        integral_mono hL2_c ((hL2_μ.const_mul 2).add (integrable_const _)) hpt
    _ = 2 * (∫ ω, ‖star u ⬝ᵥ (anisotropicResolvent A (W ω) z *ᵥ v) - μ‖ ^ 2 ∂P) +
          2 * ‖μ - c‖ ^ 2 := by
        rw [integral_add (hL2_μ.const_mul 2) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ 2 * ((M₄ + 3) * ‖A‖ ^ 2 * (∑ i : Fin p, ‖u i‖ ^ 2) * (∑ i : Fin p, ‖v i‖ ^ 2) *
          (‖z‖ / z.im) ^ 2 / ((n : ℝ) * z.im ^ 4)) +
        2 * (((‖z‖ / z.im) ^ 2 * ‖A‖ ^ 2 / ((n : ℝ) * z.im ^ 3) +
          √(betaErrSq p n M₄ ‖A‖ z) * √(M₄ + 3) * ‖A‖ / z.im ^ 2) *
          √(∑ i : Fin p, ‖u i‖ ^ 2) * √(∑ i : Fin p, ‖v i‖ ^ 2)) ^ 2 := by
        gcongr
        rw [hμ_sub_c]; exact hbias
    _ = (2 * (M₄ + 3) * ‖A‖ ^ 2 * (‖z‖ / z.im) ^ 2 / ((n : ℝ) * z.im ^ 4) +
          2 * ((‖z‖ / z.im) ^ 2 * ‖A‖ ^ 2 / ((n : ℝ) * z.im ^ 3) +
            √(betaErrSq p n M₄ ‖A‖ z) * √(M₄ + 3) * ‖A‖ / z.im ^ 2) ^ 2) *
          (∑ i : Fin p, ‖u i‖ ^ 2) * (∑ i : Fin p, ‖v i‖ ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hsu, Real.sq_sqrt hsv]
        ring

end BilinearDeterministicEquivalent

end ProbabilityTheory
