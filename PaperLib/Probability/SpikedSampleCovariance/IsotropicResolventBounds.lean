/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.IsotropicResolventCore

import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SilversteinApprox
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Pointwise Bounded-Array Bounds for Isotropic Sample-Covariance Resolvents

Building on `IsotropicResolventCore`, this module establishes sharp `O(‖Θ‖_F / √n)` pointwise `L¹`
deterministic equivalent bounds on all of `slitRight` for bounded standardized arrays
(`integral_norm_trace_isotropicSampleResolvent_sub_le`), via a second-order leave-one-out expansion
of `β_j - b_n` combined with quadratic fixed-point stability.

## Main declarations

* `ProbabilityTheory.isotropicPointwiseConst`
* `ProbabilityTheory.isotropicPointwiseConst_def`
* `ProbabilityTheory.continuousOn_isotropicPointwiseConst`
* `ProbabilityTheory.integral_norm_trace_isotropicSampleResolvent_sub_le`
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix MatrixOrder
open scoped NNReal Real

namespace ProbabilityTheory

/-! ### Section 1: Pointwise `L¹` Deterministic Equivalent for Bounded Standardized Arrays -/

section PointwiseL1Bound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem integral_norm_mul_le_sqrt_mul_sqrt {f g : Ω → ℂ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, ‖f ω‖ * ‖g ω‖ ∂P ≤
      Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P) := by
  have hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hfg : Integrable (fun ω ↦ ‖f ω‖ * ‖g ω‖) P := by
    refine (hf2.add hg2).mono' (hf.aestronglyMeasurable.norm.mul hg.aestronglyMeasurable.norm)
      (.of_forall fun ω ↦ ?_)
    change ‖‖f ω‖ * ‖g ω‖‖ ≤ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    nlinarith [sq_nonneg (‖f ω‖ - ‖g ω‖)]
  set A := ∫ ω, ‖f ω‖ ^ 2 ∂P; set B := ∫ ω, ‖g ω‖ ^ 2 ∂P; set C := ∫ ω, ‖f ω‖ * ‖g ω‖ ∂P
  have hA : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have hnn : 0 ≤ ∫ ω, (t * ‖f ω‖ - ‖g ω‖) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : ∫ ω, (t * ‖f ω‖ - ‖g ω‖) ^ 2 ∂P =
        ∫ ω, ((t ^ 2 * ‖f ω‖ ^ 2 - 2 * t * (‖f ω‖ * ‖g ω‖)) + ‖g ω‖ ^ 2) ∂P :=
      integral_congr_ae (.of_forall fun _ ↦ by ring)
    rwa [h1, integral_add (f := fun ω ↦ t ^ 2 * ‖f ω‖ ^ 2 - 2 * t * (‖f ω‖ * ‖g ω‖))
      ((hf2.const_mul _).sub (hfg.const_mul _)) hg2,
      integral_sub (f := fun ω ↦ t ^ 2 * ‖f ω‖ ^ 2) (hf2.const_mul _) (hfg.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
  have hsq : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · have hC0 : C = 0 := by
        by_contra hne; have hpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hne)
        have h := hquad ((B + 1) / (2 * C)); rw [hA0, mul_zero, zero_sub] at h
        linarith [show 2 * ((B + 1) / (2 * C)) * C = B + 1 by field_simp [hpos.ne']]
      rw [hC0, hA0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h := hquad (C / A)
      rw [show (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A by
        field_simp [hApos.ne']; ring] at h
      linarith [((div_nonneg_iff.mp h).resolve_right (fun hc ↦ by linarith [hc.2])).1]
  rw [← Real.sqrt_mul hA]; exact Real.le_sqrt_of_sq_le hsq

private theorem integral_norm_le_sqrt_integral_sq {f : Ω → ℂ} (hf : MemLp f 2 P) :
    ∫ ω, ‖f ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  simpa [probReal_univ] using integral_norm_mul_le_sqrt_mul_sqrt hf (memLp_const (1 : ℂ))

omit [IsProbabilityMeasure P] in
private theorem iIndepFun_col_real {p n : ℕ} {M₄ : ℝ} {W : Ω → Matrix (Fin p) (Fin n) ℝ}
    (hW : IsStandardizedFourthMomentMatrix W P M₄) (j : Fin n) :
    iIndepFun (fun (i : Fin p) ω ↦ W ω i j) P :=
  hW.iIndepFun.precomp (g := fun i : Fin p ↦ (i, j)) (fun _ _ h ↦ (Prod.mk.inj h).1)

private theorem norm_entry_le_sqrt_card_mul_l2_opNorm {p : ℕ} (M : Matrix (Fin p) (Fin p) ℂ)
    (i k : Fin p) :
    ‖M i k‖ ≤ Real.sqrt p * (by open scoped Matrix.Norms.L2Operator in exact ‖M‖) := by
  open scoped Matrix.Norms.L2Operator in
  have h1a : ‖M i k‖ ^ 2 ≤ ∑ b : Fin p, ‖M i b‖ ^ 2 :=
    Finset.single_le_sum (f := fun b ↦ ‖M i b‖ ^ 2) (fun b _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have h1b : ∑ b : Fin p, ‖M i b‖ ^ 2 ≤ ∑ a : Fin p, ∑ b : Fin p, ‖M a b‖ ^ 2 :=
    Finset.single_le_sum (f := fun a ↦ ∑ b : Fin p, ‖M a b‖ ^ 2)
      (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have h2 := sum_norm_sq_le_card_mul_l2_opNorm_sq M
  simp only [Fintype.card_fin] at h2
  refine le_of_sq_le_sq (((h1a.trans h1b).trans h2).trans_eq ?_) (by positivity)
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]

private theorem norm_star_dotProduct_mulVec_le_of_bdd {p : ℕ} {K : ℝ}
    (x : Fin p → ℝ) (hx : ∀ i, |x i| ≤ K) (M : Matrix (Fin p) (Fin p) ℂ) :
    ‖star (fun i ↦ (x i : ℂ)) ⬝ᵥ (M *ᵥ fun i ↦ (x i : ℂ))‖ ≤
      (p : ℝ) * K ^ 2 * (by open scoped Matrix.Norms.L2Operator in exact ‖M‖) := by
  open scoped Matrix.Norms.L2Operator in
  have hst : star (fun i ↦ (x i : ℂ)) = fun i ↦ (x i : ℂ) := by ext i; simp [RCLike.star_def]
  rw [hst]
  have hsq : ‖(fun i ↦ (x i : ℂ)) ⬝ᵥ (M *ᵥ fun i ↦ (x i : ℂ))‖ ^ 2 ≤
      ((p : ℝ) * K ^ 2 * ‖M‖) ^ 2 := by
    have hsum : ∑ k : Fin p, ‖(x k : ℂ)‖ ^ 2 ≤ (p : ℝ) * K ^ 2 := by
      calc ∑ k : Fin p, ‖(x k : ℂ)‖ ^ 2
          ≤ ∑ _k : Fin p, K ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            rw [Complex.norm_real, Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hx k) 2
        _ = (p : ℝ) * K ^ 2 := by simp
    calc ‖(fun i ↦ (x i : ℂ)) ⬝ᵥ (M *ᵥ fun i ↦ (x i : ℂ))‖ ^ 2
        ≤ (p : ℝ) * K ^ 2 * ∑ i : Fin p, ‖(M *ᵥ fun k ↦ (x k : ℂ)) i‖ ^ 2 :=
          norm_dotProduct_real_sq_le x hx _
      _ ≤ (p : ℝ) * K ^ 2 * (‖M‖ ^ 2 * ∑ k : Fin p, ‖(x k : ℂ)‖ ^ 2) := by
          gcongr; exact sum_norm_mulVec_sq_le M _
      _ ≤ (p : ℝ) * K ^ 2 * (‖M‖ ^ 2 * ((p : ℝ) * K ^ 2)) := by gcongr
      _ = ((p : ℝ) * K ^ 2 * ‖M‖) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

private theorem l2_opNorm_isotropicSampleResolvent_le {p n : ℕ} (Z : Matrix (Fin p) (Fin n) ℝ)
    {ζ : ℂ} (hζ : ζ ∈ slitRight) :
    (by open scoped Matrix.Norms.L2Operator in exact ‖isotropicSampleResolvent Z ζ‖) ≤
      (slitDist ζ)⁻¹ := by
  rw [isotropicSampleResolvent_def]
  exact l2_opNorm_inv_sub_smul_one_le_of_posSemidef_slitRight
    (posSemidef_ofRealMat (Matrix.posSemidef_sampleCovariance Z)) hζ

private theorem measurable_matrix_mul' {p : ℕ} :
    Measurable (fun q : Matrix (Fin p) (Fin p) ℂ × Matrix (Fin p) (Fin p) ℂ ↦ q.1 * q.2) :=
  Measurable.of_eval_matrix _ fun _ _ ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_fun_sum _ fun _ _ ↦
      (Matrix.measurable_apply.comp measurable_fst).mul
        (Matrix.measurable_apply.comp measurable_snd)

private theorem measurable_matrix_trace' {p : ℕ} :
    Measurable (fun M : Matrix (Fin p) (Fin p) ℂ ↦ M.trace) :=
  Finset.measurable_fun_sum _ fun _ _ ↦ Matrix.measurable_apply

omit [IsProbabilityMeasure P] in
private theorem aemeasurable_quadform_col {p n : ℕ} {K M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄) (j : Fin n)
    {M : Ω → Matrix (Fin p) (Fin p) ℂ} (hM : AEMeasurable M P) :
    AEMeasurable (fun ω ↦
      star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (M ω *ᵥ fun i ↦ (W ω i j : ℂ))) P := by
  have hcomp : ∀ ω, star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (M ω *ᵥ fun i ↦ (W ω i j : ℂ)) =
      ∑ i : Fin p, ∑ k : Fin p, (W ω i j : ℂ) * (M ω i k * (W ω k j : ℂ)) := fun ω ↦ by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal,
      Finset.mul_sum]
  simp_rw [hcomp]
  exact Finset.aemeasurable_fun_sum _ fun i _ ↦ Finset.aemeasurable_fun_sum _ fun k _ ↦
    (Complex.continuous_ofReal.measurable.comp_aemeasurable (hW.1.aemeasurable_entry i j)).mul
      (((Matrix.measurable_apply (i := i) (j := k)).comp_aemeasurable hM).mul
        (Complex.continuous_ofReal.measurable.comp_aemeasurable (hW.1.aemeasurable_entry k j)))

private theorem one_le_m4_of_bsa {p n : ℕ} (hp : 0 < p) (hn : 0 < n) {K M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄) :
    1 ≤ M₄ := by
  let i0 : Fin p := ⟨0, hp⟩; let j0 : Fin n := ⟨0, hn⟩
  have h4 := hW.1.integrable_pow_four_entry i0 j0
  have h2 : Integrable (fun ω ↦ W ω i0 j0 ^ 2) P :=
    Integrable.of_bound ((hW.1.aemeasurable_entry i0 j0).pow_const 2).aestronglyMeasurable
      (K ^ 2) (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hW.2 ω i0 j0) 2)
  have hnn : 0 ≤ ∫ ω, (W ω i0 j0 ^ 2 - 1) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : ∫ ω, (W ω i0 j0 ^ 2 - 1) ^ 2 ∂P =
      ∫ ω, ((W ω i0 j0 ^ 4 - 2 * W ω i0 j0 ^ 2) + 1) ∂P :=
    integral_congr_ae (.of_forall fun _ ↦ by ring)
  rw [h1, integral_add (f := fun ω ↦ W ω i0 j0 ^ 4 - 2 * W ω i0 j0 ^ 2)
      (h4.sub (h2.const_mul 2)) (integrable_const 1),
    integral_sub (f := fun ω ↦ W ω i0 j0 ^ 4) h4 (h2.const_mul 2), integral_const_mul,
    integral_const, probReal_univ, one_smul, hW.1.integral_sq_entry i0 j0] at hnn
  linarith [hW.1.integral_pow_four_entry_le i0 j0]

private theorem isotropic_gamma_spec {p n : ℕ} (hn : 0 < n) {K M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    {ζ : ℂ} (hζ : ζ ∈ slitRight) :
    let γ : ℂ := ((n : ℂ)⁻¹) * ∫ ω, (isotropicSampleResolvent (W ω) ζ).trace ∂P
    IsPSDResQuad ζ γ ∧ 1 + γ ≠ 0 ∧ ‖(1 + γ)⁻¹‖ ≤ betaBound ζ ∧
      ‖((1 + γ)⁻¹ - ζ)⁻¹‖ ≤ (slitDist ζ)⁻¹ ∧
      ‖γ‖ ≤ ((p : ℝ) / (n : ℝ)) * (slitDist ζ)⁻¹ := by
  intro γ
  have hd_pos : 0 < slitDist ζ := slitDist_pos hζ
  have hint : Integrable (fun ω ↦ (isotropicSampleResolvent (W ω) ζ).trace) P := by
    simpa [Matrix.one_mul] using
      integrable_trace_mul_isotropicSampleResolvent hW.1.aemeasurable 1 hζ
  have hq : IsPSDResQuad ζ γ := by
    dsimp only [γ]; rw [show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by simp]
    exact isPSDResQuad_ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg n))
      (isPSDResQuad_integral hint (.of_forall fun ω ↦ by
        rw [isotropicSampleResolvent_def]
        exact isPSDResQuad_trace_inv_sub
          (posSemidef_ofRealMat (Matrix.posSemidef_sampleCovariance (W ω))) hζ))
  obtain ⟨h1γ, hbn_le, hbn_sub⟩ := isPSDResQuad_inv_one_add_spec hζ hq
  have hdn_le : ‖((1 + γ)⁻¹ - ζ)⁻¹‖ ≤ (slitDist ζ)⁻¹ := by
    rw [norm_inv]; exact inv_anti₀ hd_pos hbn_sub
  have hγ_le : ‖γ‖ ≤ ((p : ℝ) / (n : ℝ)) * (slitDist ζ)⁻¹ := by
    open scoped Matrix.Norms.L2Operator in
    have htr_le : ∀ ω, ‖(isotropicSampleResolvent (W ω) ζ).trace‖ ≤
        (p : ℝ) * (slitDist ζ)⁻¹ := fun ω ↦ by
      have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm (isotropicSampleResolvent (W ω) ζ)
      simp only [Fintype.card_fin] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (l2_opNorm_isotropicSampleResolvent_le (W ω) hζ) (Nat.cast_nonneg p))
    have hint_le : ‖∫ ω, (isotropicSampleResolvent (W ω) ζ).trace ∂P‖ ≤
        (p : ℝ) * (slitDist ζ)⁻¹ :=
      (norm_integral_le_integral_norm _).trans <|
        (integral_mono hint.norm (integrable_const _) htr_le).trans_eq (by simp)
    rw [show γ = ((n : ℂ)⁻¹) * ∫ ω, (isotropicSampleResolvent (W ω) ζ).trace ∂P from rfl,
      norm_mul, norm_inv, Complex.norm_natCast]
    calc (n : ℝ)⁻¹ * ‖∫ ω, (isotropicSampleResolvent (W ω) ζ).trace ∂P‖
        ≤ (n : ℝ)⁻¹ * ((p : ℝ) * (slitDist ζ)⁻¹) := by gcongr
      _ = ((p : ℝ) / (n : ℝ)) * (slitDist ζ)⁻¹ := by ring
  exact ⟨hq, h1γ, hbn_le, hdn_le, hγ_le⟩

private theorem isotropic_rankOne_diff_sq_bound {p n : ℕ} (hp : 0 < p) (hn : 0 < n) {K M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (Θ : Matrix (Fin p) (Fin p) ℂ) {ζ : ℂ} (hζ : ζ ∈ slitRight) (j : Fin n) :
    let s := 1 + (slitDist ζ)⁻¹
    let B := betaBound ζ
    let c := 1 + (p : ℝ) / (n : ℝ)
    let frobΘ : ℝ := by open scoped Matrix.Norms.Frobenius in exact ‖Θ‖
    MemLp (fun ω ↦ (Θ * (isotropicSampleResolvent (W ω) ζ -
        isotropicSampleResolvent (zeroColP (W ω) j) ζ)).trace) 2 P ∧
      ∫ ω, ‖(Θ * (isotropicSampleResolvent (W ω) ζ -
          isotropicSampleResolvent (zeroColP (W ω) j) ζ)).trace‖ ^ 2 ∂P ≤
        6 * M₄ * B ^ 2 * c * s ^ 4 * frobΘ ^ 2 / (n : ℝ) := by
  intro s B c frobΘ
  set d := slitDist ζ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd_pos : 0 < d := slitDist_pos hζ
  have hM4_1 : 1 ≤ M₄ := one_le_m4_of_bsa hp hn hW
  have hM4 : 0 ≤ M₄ := by linarith
  have hd_le_s : d⁻¹ ≤ s := by dsimp only [s]; linarith
  have hc1 : 1 ≤ c := by dsimp only [c]; linarith [show (0 : ℝ) ≤ (p : ℝ) / (n : ℝ) by positivity]
  have hκ_le_c : (p : ℝ) / (n : ℝ) ≤ c := by dsimp only [c]; linarith
  have hfrobΘ_nn : 0 ≤ frobΘ := by open scoped Matrix.Norms.Frobenius in exact norm_nonneg Θ
  have hfrobΘ_sq : ∑ i : Fin p, ∑ k : Fin p, ‖Θ i k‖ ^ 2 = frobΘ ^ 2 := by
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp_rw [Complex.normSq_eq_norm_sq]
  let R : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ isotropicSampleResolvent (W ω) ζ
  let Rj : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ isotropicSampleResolvent (zeroColP (W ω) j) ζ
  let Aj : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ Rj ω * Θ * Rj ω
  have hR_m := measurable_isotropicSampleResolvent (p := p) (n := n) ζ
  have hAj_fn : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦
      isotropicSampleResolvent M ζ * Θ * isotropicSampleResolvent M ζ) :=
    measurable_matrix_mul'.comp
      ((measurable_matrix_mul'.comp (hR_m.prodMk measurable_const)).prodMk hR_m)
  have hRj_op : ∀ ω, (by open scoped Matrix.Norms.L2Operator in exact ‖Rj ω‖) ≤ d⁻¹ := fun ω ↦
    l2_opNorm_isotropicSampleResolvent_le (zeroColP (W ω) j) hζ
  have hR_op : ∀ ω, (by open scoped Matrix.Norms.L2Operator in exact ‖R ω‖) ≤ d⁻¹ := fun ω ↦
    l2_opNorm_isotropicSampleResolvent_le (W ω) hζ
  have hdiff_L2 : MemLp (fun ω ↦ (Θ * (R ω - Rj ω)).trace) 2 P := by
    open scoped Matrix.Norms.L2Operator in
    have hm : AEMeasurable (fun ω ↦ (Θ * (R ω - Rj ω)).trace) P :=
      measurable_matrix_trace'.comp_aemeasurable <|
        measurable_matrix_mul'.comp_aemeasurable <| aemeasurable_const.prodMk <|
          (hR_m.comp_aemeasurable hW.1.aemeasurable).sub
            (hR_m.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable))
    refine MemLp.of_bound hm.aestronglyMeasurable ((p : ℝ) * (‖Θ‖ * (d⁻¹ + d⁻¹)))
      (.of_forall fun ω ↦ ?_)
    have htr := Matrix.norm_trace_le_card_mul_l2_opNorm (Θ * (R ω - Rj ω))
    simp only [Fintype.card_fin] at htr
    exact htr.trans (mul_le_mul_of_nonneg_left
      ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hR_op ω) (hRj_op ω))) (norm_nonneg Θ)))
      (Nat.cast_nonneg p))
  obtain ⟨hqA_int, hqA_bd⟩ := quadform_sub_trace_sq_le_of_sum_iso (M := Aj) (C := frobΘ ^ 2 / d ^ 4)
    hW j (hAj_fn.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable))
    ((indepFun_zeroCol_col hW.1 j).comp hAj_fn measurable_id) hM4 (by positivity) fun ω ↦ by
      open scoped Matrix.Norms.L2Operator in
      have hRo := hRj_op ω
      calc ∑ i : Fin p, ∑ k : Fin p, ‖(Rj ω * Θ * Rj ω) i k‖ ^ 2
          ≤ (‖Rj ω‖ ^ 2 * ∑ i : Fin p, ∑ k : Fin p, ‖Θ i k‖ ^ 2) * ‖Rj ω‖ ^ 2 :=
            (sum_norm_sq_mul_right_le _ _).trans
              (mul_le_mul_of_nonneg_right (sum_norm_sq_mul_left_le _ _) (sq_nonneg _))
        _ ≤ ((d⁻¹) ^ 2 * frobΘ ^ 2) * (d⁻¹) ^ 2 := by rw [hfrobΘ_sq]; gcongr
        _ = frobΘ ^ 2 / d ^ 4 := by field_simp [hd_pos.ne']
  refine ⟨hdiff_L2, ?_⟩
  have hlhs_int : Integrable (fun ω ↦ ‖(Θ * (R ω - Rj ω)).trace‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hdiff_L2.aestronglyMeasurable).1 hdiff_L2
  have hpt : ∀ ω, ‖(Θ * (R ω - Rj ω)).trace‖ ^ 2 ≤
      2 * (n : ℝ)⁻¹ ^ 2 * B ^ 2 *
        ‖star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (Aj ω *ᵥ fun i ↦ (W ω i j : ℂ)) - (Aj ω).trace‖ ^ 2 +
      2 * (n : ℝ)⁻¹ ^ 2 * B ^ 2 * ((p : ℝ) * frobΘ ^ 2 / d ^ 4) := fun ω ↦ by
    set w : Fin p → ℂ := fun i ↦ (W ω i j : ℂ)
    obtain ⟨_, hβ_bd, hupd⟩ := isotropicSampleResolvent_eq_leaveOneOut_sub (W ω) j hζ
    set β := (1 + ((n : ℂ)⁻¹) * (star w ⬝ᵥ (Rj ω *ᵥ w)))⁻¹
    have htr_eq : (Θ * (R ω - Rj ω)).trace = -((n : ℂ)⁻¹) * β * (star w ⬝ᵥ (Aj ω *ᵥ w)) := by
      rw [Matrix.mul_sub, Matrix.trace_sub]; dsimp only [R, Rj]
      rw [hupd, Matrix.mul_sub, Matrix.trace_sub, sub_sub_cancel_left, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec,
        dotProduct_comm (Θ *ᵥ (Rj ω *ᵥ w)) (star w ᵥ* Rj ω), ← Matrix.dotProduct_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, smul_eq_mul]
      simp only [Aj, Rj, Matrix.mul_assoc]; ring
    have htrA_sq : ‖(Aj ω).trace‖ ^ 2 ≤ (p : ℝ) * frobΘ ^ 2 / d ^ 4 := by
      open scoped Matrix.Norms.L2Operator in
      have htrA : (Aj ω).trace = (Θ * (Rj ω * Rj ω)).trace := by
        simp only [Aj]; rw [Matrix.trace_mul_comm (Rj ω * Θ) (Rj ω), ← Matrix.mul_assoc,
          Matrix.trace_mul_comm (Rj ω * Rj ω) Θ]
      have hop : ‖Rj ω * Rj ω‖ ≤ d⁻¹ * d⁻¹ :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul (hRj_op ω) (hRj_op ω) (norm_nonneg _) (by positivity))
      have h1 : ‖(Aj ω).trace‖ ≤ Real.sqrt p * (d⁻¹ * d⁻¹) * frobΘ := htrA ▸
        (norm_trace_mul_le_sqrt_card_mul Θ (Rj ω * Rj ω)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _))
            hfrobΘ_nn)
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]; field_simp [hd_pos.ne'])
    have hq_sq : ‖star w ⬝ᵥ (Aj ω *ᵥ w)‖ ^ 2 ≤
        2 * ‖star w ⬝ᵥ (Aj ω *ᵥ w) - (Aj ω).trace‖ ^ 2 + 2 * ‖(Aj ω).trace‖ ^ 2 := by
      have h := norm_add_le (star w ⬝ᵥ (Aj ω *ᵥ w) - (Aj ω).trace) (Aj ω).trace
      rw [sub_add_cancel] at h
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
        (by nlinarith [sq_nonneg (‖star w ⬝ᵥ (Aj ω *ᵥ w) - (Aj ω).trace‖ - ‖(Aj ω).trace‖)])
    rw [htr_eq, norm_mul, norm_mul, norm_neg, norm_inv, Complex.norm_natCast, mul_pow, mul_pow]
    have hβ2 : ‖β‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hβ_bd 2
    calc (n : ℝ)⁻¹ ^ 2 * ‖β‖ ^ 2 * ‖star w ⬝ᵥ (Aj ω *ᵥ w)‖ ^ 2
        ≤ (n : ℝ)⁻¹ ^ 2 * B ^ 2 *
            (2 * ‖star w ⬝ᵥ (Aj ω *ᵥ w) - (Aj ω).trace‖ ^ 2 +
              2 * ((p : ℝ) * frobΘ ^ 2 / d ^ 4)) := by
          gcongr; exact hq_sq.trans (by gcongr)
      _ = _ := by ring
  have hd4_le : d⁻¹ ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by positivity) hd_le_s 4
  have h1n_le : (n : ℝ)⁻¹ ^ 2 ≤ (n : ℝ)⁻¹ := by
    rw [sq]; exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hn1)
  calc ∫ ω, ‖(Θ * (R ω - Rj ω)).trace‖ ^ 2 ∂P
      ≤ ∫ ω, (2 * (n : ℝ)⁻¹ ^ 2 * B ^ 2 *
            ‖star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (Aj ω *ᵥ fun i ↦ (W ω i j : ℂ)) - (Aj ω).trace‖ ^ 2 +
          2 * (n : ℝ)⁻¹ ^ 2 * B ^ 2 * ((p : ℝ) * frobΘ ^ 2 / d ^ 4)) ∂P :=
        integral_mono hlhs_int ((hqA_int.const_mul _).add (integrable_const _)) hpt
    _ = 2 * (n : ℝ)⁻¹ ^ 2 * B ^ 2 *
          (∫ ω, ‖star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (Aj ω *ᵥ fun i ↦ (W ω i j : ℂ)) -
            (Aj ω).trace‖ ^ 2 ∂P) +
        2 * (n : ℝ)⁻¹ ^ 2 * B ^ 2 * ((p : ℝ) * frobΘ ^ 2 / d ^ 4) := by
        rw [integral_add (hqA_int.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, one_smul]
    _ ≤ 2 * (n : ℝ)⁻¹ ^ 2 * B ^ 2 * (2 * M₄ * (frobΘ ^ 2 / d ^ 4)) +
        2 * (n : ℝ)⁻¹ ^ 2 * B ^ 2 * ((p : ℝ) * frobΘ ^ 2 / d ^ 4) := by gcongr
    _ = B ^ 2 * (d⁻¹ ^ 4) * frobΘ ^ 2 * (4 * M₄ * (n : ℝ)⁻¹ ^ 2 +
          2 * ((p : ℝ) / (n : ℝ)) * (n : ℝ)⁻¹) := by field_simp [hn_pos.ne', hd_pos.ne']; ring
    _ ≤ B ^ 2 * s ^ 4 * frobΘ ^ 2 * (4 * M₄ * c * (n : ℝ)⁻¹ + 2 * M₄ * c * (n : ℝ)⁻¹) := by
        have ht1 : 4 * M₄ * (n : ℝ)⁻¹ ^ 2 ≤ 4 * M₄ * c * (n : ℝ)⁻¹ :=
          calc 4 * M₄ * (n : ℝ)⁻¹ ^ 2 ≤ 4 * M₄ * 1 * (n : ℝ)⁻¹ := by rw [mul_one]; gcongr
            _ ≤ 4 * M₄ * c * (n : ℝ)⁻¹ := by gcongr
        have ht2 : 2 * ((p : ℝ) / (n : ℝ)) * (n : ℝ)⁻¹ ≤ 2 * M₄ * c * (n : ℝ)⁻¹ :=
          calc 2 * ((p : ℝ) / (n : ℝ)) * (n : ℝ)⁻¹
              ≤ 2 * 1 * c * (n : ℝ)⁻¹ := by rw [mul_one]; gcongr
            _ ≤ 2 * M₄ * c * (n : ℝ)⁻¹ := by gcongr
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd4_le (sq_nonneg _))
            (sq_nonneg _))
          (add_le_add ht1 ht2) (by positivity) (by positivity)
    _ = 6 * M₄ * B ^ 2 * c * s ^ 4 * frobΘ ^ 2 / (n : ℝ) := by rw [div_eq_mul_inv]; ring

private theorem isotropic_variance_simplified {p n : ℕ} (hp : 0 < p) (hn : 0 < n) {K M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (Θ : Matrix (Fin p) (Fin p) ℂ) {ζ : ℂ} (hζ : ζ ∈ slitRight) :
    let s := 1 + (slitDist ζ)⁻¹
    let B := betaBound ζ
    let c := 1 + (p : ℝ) / (n : ℝ)
    let frobΘ : ℝ := by open scoped Matrix.Norms.Frobenius in exact ‖Θ‖
    ∫ ω, ‖(Θ * isotropicSampleResolvent (W ω) ζ).trace -
        ∫ ω', (Θ * isotropicSampleResolvent (W ω') ζ).trace ∂P‖ ^ 2 ∂P ≤
      8 * M₄ * B ^ 4 * c ^ 2 * s ^ 6 * frobΘ ^ 2 / (n : ℝ) := by
  intro s B c frobΘ
  have hd_pos : 0 < slitDist ζ := slitDist_pos hζ
  have hM4 : 0 ≤ M₄ := by linarith [one_le_m4_of_bsa hp hn hW]
  have hB1 : 1 ≤ B := one_le_betaBound hζ
  have hs1 : 1 ≤ s := by dsimp only [s]; linarith [inv_pos.mpr hd_pos]
  have hd_le_s : (slitDist ζ)⁻¹ ≤ s := by dsimp only [s]; linarith
  have hc1 : 1 ≤ c := by dsimp only [c]; linarith [show (0 : ℝ) ≤ (p : ℝ) / (n : ℝ) by positivity]
  have hκ_le_c : (p : ℝ) / (n : ℝ) ≤ c := by dsimp only [c]; linarith
  have h1 : (slitDist ζ)⁻¹ ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by positivity) hd_le_s 4
  have h2 : 1 + B ^ 2 * ((p : ℝ) / (n : ℝ)) ^ 2 / (slitDist ζ) ^ 2 ≤ 2 * B ^ 2 * c ^ 2 * s ^ 2 := by
    have hB2 : 1 ≤ B ^ 2 := one_le_pow₀ hB1
    have hc2 : 1 ≤ c ^ 2 := one_le_pow₀ hc1
    have hs2 : 1 ≤ s ^ 2 := one_le_pow₀ hs1
    have h1le : 1 ≤ B ^ 2 * c ^ 2 * s ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB2 hc2) hs2
    have h2le : B ^ 2 * ((p : ℝ) / (n : ℝ)) ^ 2 / (slitDist ζ) ^ 2 ≤ B ^ 2 * c ^ 2 * s ^ 2 := by
      rw [div_eq_mul_inv, ← inv_pow]
      have hκ2 : ((p : ℝ) / (n : ℝ)) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) hκ_le_c 2
      have hd2 : (slitDist ζ)⁻¹ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hd_le_s 2
      gcongr
    linarith
  refine (isotropic_variance_bound hn hW Θ hζ).trans ?_
  calc (4 * M₄ * B ^ 2 / ((n : ℝ) * (slitDist ζ) ^ 4)) *
          (1 + B ^ 2 * ((p : ℝ) / (n : ℝ)) ^ 2 / (slitDist ζ) ^ 2) * frobΘ ^ 2
      = 4 * M₄ * B ^ 2 * (slitDist ζ)⁻¹ ^ 4 *
          (1 + B ^ 2 * ((p : ℝ) / (n : ℝ)) ^ 2 / (slitDist ζ) ^ 2) * frobΘ ^ 2 / (n : ℝ) := by
        rw [inv_pow]; ring
    _ ≤ 4 * M₄ * B ^ 2 * s ^ 4 * (2 * B ^ 2 * c ^ 2 * s ^ 2) * frobΘ ^ 2 / (n : ℝ) := by gcongr
    _ = 8 * M₄ * B ^ 4 * c ^ 2 * s ^ 6 * frobΘ ^ 2 / (n : ℝ) := by ring

private theorem memLp_trace_mul_isotropicSampleResolvent_sub {p n : ℕ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : AEMeasurable W P) (Θ : Matrix (Fin p) (Fin p) ℂ)
    {ζ : ℂ} (hζ : ζ ∈ slitRight) (c : ℂ) :
    MemLp (fun ω ↦ (Θ * isotropicSampleResolvent (W ω) ζ).trace - c) 2 P := by
  open scoped Matrix.Norms.L2Operator in
  have hm := measurable_matrix_trace'.comp_aemeasurable
    (measurable_matrix_mul'.comp_aemeasurable
      ((aemeasurable_const (b := Θ)).prodMk
        ((measurable_isotropicSampleResolvent ζ).comp_aemeasurable hW)))
  refine (MemLp.of_bound hm.aestronglyMeasurable ((p : ℝ) * (‖Θ‖ * (slitDist ζ)⁻¹))
    (.of_forall fun ω ↦ ?_)).sub (memLp_const c)
  have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm (Θ * isotropicSampleResolvent (W ω) ζ)
  simp only [Fintype.card_fin] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left
      (l2_opNorm_isotropicSampleResolvent_le (W ω) hζ) (norm_nonneg Θ)))
    (Nat.cast_nonneg p))

private theorem isotropic_delta_sq_bound {p n : ℕ} (hp : 0 < p) (hn : 0 < n) {K M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    {ζ : ℂ} (hζ : ζ ∈ slitRight) (j : Fin n) :
    let s := 1 + (slitDist ζ)⁻¹
    let B := betaBound ζ
    let c := 1 + (p : ℝ) / (n : ℝ)
    let γ : ℂ := ((n : ℂ)⁻¹) * ∫ ω, (isotropicSampleResolvent (W ω) ζ).trace ∂P
    let Rj : Ω → Matrix (Fin p) (Fin p) ℂ := fun ω ↦ isotropicSampleResolvent (zeroColP (W ω) j) ζ
    let Δj : Ω → ℂ := fun ω ↦
      ((n : ℂ)⁻¹) * (star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (Rj ω *ᵥ fun i ↦ (W ω i j : ℂ))) - γ
    MemLp Δj 2 P ∧ ∫ ω, ‖Δj ω‖ ^ 2 ∂P ≤ 48 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 / (n : ℝ) := by
  intro s B c γ Rj Δj
  set d := slitDist ζ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd_pos : 0 < d := slitDist_pos hζ
  have hM4 : 0 ≤ M₄ := by linarith [one_le_m4_of_bsa hp hn hW]
  have hB1 : 1 ≤ B := one_le_betaBound hζ
  have hs1 : 1 ≤ s := by dsimp only [s]; linarith [inv_pos.mpr hd_pos]
  have hd_le_s : d⁻¹ ≤ s := by dsimp only [s]; linarith
  have hc1 : 1 ≤ c := by dsimp only [c]; linarith [show (0 : ℝ) ≤ (p : ℝ) / (n : ℝ) by positivity]
  have hκ_le_c : (p : ℝ) / (n : ℝ) ≤ c := by dsimp only [c]; linarith
  have hR_m := measurable_isotropicSampleResolvent (p := p) (n := n) ζ
  have hRj_m : AEMeasurable Rj P :=
    hR_m.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
  have hRj_op : ∀ ω, (by open scoped Matrix.Norms.L2Operator in exact ‖Rj ω‖) ≤ d⁻¹ := fun ω ↦
    l2_opNorm_isotropicSampleResolvent_le (zeroColP (W ω) j) hζ
  have hΔ_L2 : MemLp Δj 2 P := by
    open scoped Matrix.Norms.L2Operator in
    refine MemLp.of_bound ((aemeasurable_const.mul (aemeasurable_quadform_col hW j hRj_m)).sub
      aemeasurable_const).aestronglyMeasurable
      ((n : ℝ)⁻¹ * ((p : ℝ) * K ^ 2 * d⁻¹) + ‖γ‖) (.of_forall fun ω ↦ ?_)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left
      ((norm_star_dotProduct_mulVec_le_of_bdd (fun i ↦ W ω i j) (fun i ↦ hW.2 ω i j) (Rj ω)).trans
        (mul_le_mul_of_nonneg_left (hRj_op ω) (by positivity))) (by positivity)
  refine ⟨hΔ_L2, ?_⟩
  obtain ⟨hqR_int, hqR_bd⟩ := quadform_sub_trace_sq_le_of_sum_iso (M := Rj) (C := (p : ℝ) / d ^ 2)
    hW j hRj_m ((indepFun_zeroCol_col hW.1 j).comp hR_m measurable_id) hM4 (by positivity)
    fun ω ↦ by
      open scoped Matrix.Norms.L2Operator in
      have h1 := sum_norm_sq_le_card_mul_l2_opNorm_sq (Rj ω); simp only [Fintype.card_fin] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hRj_op ω) 2)
        (Nat.cast_nonneg p)).trans_eq (by rw [inv_pow, div_eq_mul_inv]))
  have h1_frob : (by open scoped Matrix.Norms.Frobenius in
      exact ‖(1 : Matrix (Fin p) (Fin p) ℂ)‖ ^ 2) = (p : ℝ) := by
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp [Matrix.one_apply]
  obtain ⟨hdiff_L2, hdiff_bd⟩ := isotropic_rankOne_diff_sq_bound hp hn hW 1 hζ j
  simp only [Matrix.one_mul, h1_frob] at hdiff_L2 hdiff_bd
  have hvar_bd := isotropic_variance_simplified hp hn hW 1 hζ
  simp only [Matrix.one_mul, h1_frob] at hvar_bd
  have htr_L2 : MemLp (fun ω ↦ (isotropicSampleResolvent (W ω) ζ).trace -
      ∫ ω', (isotropicSampleResolvent (W ω') ζ).trace ∂P) 2 P := by
    simpa [Matrix.one_mul] using
      memLp_trace_mul_isotropicSampleResolvent_sub hW.1.aemeasurable 1 hζ _
  have hvar_int := (memLp_two_iff_integrable_sq_norm htr_L2.aestronglyMeasurable).1 htr_L2
  have hdiff_int := (memLp_two_iff_integrable_sq_norm hdiff_L2.aestronglyMeasurable).1 hdiff_L2
  have hlhs_int := (memLp_two_iff_integrable_sq_norm hΔ_L2.aestronglyMeasurable).1 hΔ_L2
  let f1 : Ω → ℝ := fun ω ↦ 3 * (n : ℝ)⁻¹ ^ 2 *
    ‖star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ (Rj ω *ᵥ fun i ↦ (W ω i j : ℂ)) - (Rj ω).trace‖ ^ 2
  let f2 : Ω → ℝ := fun ω ↦
    3 * (n : ℝ)⁻¹ ^ 2 * ‖(isotropicSampleResolvent (W ω) ζ - Rj ω).trace‖ ^ 2
  let f3 : Ω → ℝ := fun ω ↦ 3 * (n : ℝ)⁻¹ ^ 2 *
    ‖(isotropicSampleResolvent (W ω) ζ).trace -
      ∫ ω', (isotropicSampleResolvent (W ω') ζ).trace ∂P‖ ^ 2
  have hpt : ∀ ω, ‖Δj ω‖ ^ 2 ≤ (f1 ω + f2 ω) + f3 ω := fun ω ↦ by
    set w : Fin p → ℂ := fun i ↦ (W ω i j : ℂ)
    set a := star w ⬝ᵥ (Rj ω *ᵥ w) - (Rj ω).trace
    set b := -(isotropicSampleResolvent (W ω) ζ - Rj ω).trace
    set e := (isotropicSampleResolvent (W ω) ζ).trace -
      ∫ ω', (isotropicSampleResolvent (W ω') ζ).trace ∂P
    have hsplit : Δj ω = ((n : ℂ)⁻¹) * (a + b + e) := by
      dsimp only [Δj, γ, a, b, e]; rw [Matrix.trace_sub]; ring
    rw [hsplit, norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
    have h3 : ‖a + b + e‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖e‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) 2).trans
        (by nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖e‖), sq_nonneg (‖e‖ - ‖a‖)])
    rw [show ‖b‖ = ‖(isotropicSampleResolvent (W ω) ζ - Rj ω).trace‖ from norm_neg _] at h3
    dsimp only [f1, f2, f3]
    exact (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans_eq (by ring)
  have hB4 : 1 ≤ B ^ 4 := one_le_pow₀ hB1
  have hB24 : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ hB1 (by norm_num)
  have hs26 : s ^ 2 ≤ s ^ 6 := pow_le_pow_right₀ hs1 (by norm_num)
  have hs46 : s ^ 4 ≤ s ^ 6 := pow_le_pow_right₀ hs1 (by norm_num)
  have hc13 : c ≤ c ^ 3 := le_self_pow₀ hc1 (by norm_num)
  have hc23 : c ^ 2 ≤ c ^ 3 := pow_le_pow_right₀ hc1 (by norm_num)
  have h1n_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
  have ht1 : 3 * (n : ℝ)⁻¹ ^ 2 * (2 * M₄ * ((p : ℝ) / d ^ 2)) ≤
      6 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 / (n : ℝ) := by
    have hd2s6 : d⁻¹ ^ 2 ≤ s ^ 6 := (pow_le_pow_left₀ (by positivity) hd_le_s 2).trans hs26
    have hκc3 : (p : ℝ) / (n : ℝ) ≤ c ^ 3 := hκ_le_c.trans hc13
    calc 3 * (n : ℝ)⁻¹ ^ 2 * (2 * M₄ * ((p : ℝ) / d ^ 2))
        = 6 * M₄ * 1 * ((p : ℝ) / (n : ℝ)) * d⁻¹ ^ 2 / (n : ℝ) := by
          field_simp [hn_pos.ne', hd_pos.ne']; ring
      _ ≤ 6 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 / (n : ℝ) := by gcongr
  have ht2 : 3 * (n : ℝ)⁻¹ ^ 2 * (6 * M₄ * B ^ 2 * c * s ^ 4 * (p : ℝ) / (n : ℝ)) ≤
      18 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 / (n : ℝ) := by
    have hc2 : c * ((p : ℝ) / (n : ℝ)) ≤ c ^ 3 :=
      (mul_le_mul_of_nonneg_left hκ_le_c (by positivity)).trans ((sq c).symm.le.trans hc23)
    calc 3 * (n : ℝ)⁻¹ ^ 2 * (6 * M₄ * B ^ 2 * c * s ^ 4 * (p : ℝ) / (n : ℝ))
        = 18 * M₄ * B ^ 2 * (c * ((p : ℝ) / (n : ℝ))) * s ^ 4 * (n : ℝ)⁻¹ / (n : ℝ) := by
          field_simp [hn_pos.ne']; ring
      _ ≤ 18 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 * 1 / (n : ℝ) := by gcongr
      _ = 18 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 / (n : ℝ) := by rw [mul_one]
  have ht3 : 3 * (n : ℝ)⁻¹ ^ 2 * (8 * M₄ * B ^ 4 * c ^ 2 * s ^ 6 * (p : ℝ) / (n : ℝ)) ≤
      24 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 / (n : ℝ) := by
    have hc3 : c ^ 2 * ((p : ℝ) / (n : ℝ)) ≤ c ^ 3 :=
      (mul_le_mul_of_nonneg_left hκ_le_c (by positivity)).trans_eq (by ring)
    calc 3 * (n : ℝ)⁻¹ ^ 2 * (8 * M₄ * B ^ 4 * c ^ 2 * s ^ 6 * (p : ℝ) / (n : ℝ))
        = 24 * M₄ * B ^ 4 * (c ^ 2 * ((p : ℝ) / (n : ℝ))) * s ^ 6 * (n : ℝ)⁻¹ / (n : ℝ) := by
          field_simp [hn_pos.ne']; ring
      _ ≤ 24 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 * 1 / (n : ℝ) := by gcongr
      _ = 24 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 / (n : ℝ) := by rw [mul_one]
  have hf1 : Integrable f1 P := hqR_int.const_mul _
  have hf2 : Integrable f2 P := hdiff_int.const_mul _
  have hf3 : Integrable f3 P := hvar_int.const_mul _
  calc ∫ ω, ‖Δj ω‖ ^ 2 ∂P
      ≤ ∫ ω, ((f1 ω + f2 ω) + f3 ω) ∂P := integral_mono hlhs_int ((hf1.add hf2).add hf3) hpt
    _ = (∫ ω, f1 ω ∂P) + (∫ ω, f2 ω ∂P) + (∫ ω, f3 ω ∂P) := by
        rw [integral_add (f := fun ω ↦ f1 ω + f2 ω) (hf1.add hf2) hf3, integral_add hf1 hf2]
    _ = 3 * (n : ℝ)⁻¹ ^ 2 * (∫ ω, ‖star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ
            (Rj ω *ᵥ fun i ↦ (W ω i j : ℂ)) - (Rj ω).trace‖ ^ 2 ∂P) +
        3 * (n : ℝ)⁻¹ ^ 2 * (∫ ω, ‖(isotropicSampleResolvent (W ω) ζ - Rj ω).trace‖ ^ 2 ∂P) +
        3 * (n : ℝ)⁻¹ ^ 2 * (∫ ω, ‖(isotropicSampleResolvent (W ω) ζ).trace -
            ∫ ω', (isotropicSampleResolvent (W ω') ζ).trace ∂P‖ ^ 2 ∂P) := by
        dsimp only [f1, f2, f3]; rw [integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ 3 * (n : ℝ)⁻¹ ^ 2 * (2 * M₄ * ((p : ℝ) / d ^ 2)) +
        3 * (n : ℝ)⁻¹ ^ 2 * (6 * M₄ * B ^ 2 * c * s ^ 4 * (p : ℝ) / (n : ℝ)) +
        3 * (n : ℝ)⁻¹ ^ 2 * (8 * M₄ * B ^ 4 * c ^ 2 * s ^ 6 * (p : ℝ) / (n : ℝ)) := by gcongr
    _ ≤ 6 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 / (n : ℝ) +
        18 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 / (n : ℝ) +
        24 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 / (n : ℝ) := add_le_add (add_le_add ht1 ht2) ht3
    _ = 48 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 / (n : ℝ) := by ring

omit [IsProbabilityMeasure P] in
private theorem norm_integral_bn_sq_inv_mul_le {n : ℕ} {bn : ℂ} {B : ℝ}
    (hbn_bd : ‖bn‖ ≤ B) {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ‖∫ ω, bn ^ 2 * ((n : ℂ)⁻¹) * f ω * g ω ∂P‖ ≤
      B ^ 2 * (n : ℝ)⁻¹ * (Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖g ω‖ ^ 2 ∂P)) := by
  have hB_nn : 0 ≤ B := (norm_nonneg bn).trans hbn_bd
  have hbn2 : ‖bn‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbn_bd 2
  have hint : Integrable (fun ω ↦ bn ^ 2 * ((n : ℂ)⁻¹) * f ω * g ω) P :=
    (hf.const_mul (bn ^ 2 * ((n : ℂ)⁻¹))).integrable_mul hg
  have hprod_int : Integrable (fun ω ↦ ‖f ω‖ * ‖g ω‖) P :=
    (hf.integrable_mul hg).norm.congr (.of_forall fun ω ↦ norm_mul (f ω) (g ω))
  refine (norm_integral_le_integral_norm _).trans <|
    ((integral_mono hint.norm (hprod_int.const_mul _) fun ω ↦ ?_).trans_eq
      (integral_const_mul _ _)).trans
      (mul_le_mul_of_nonneg_left (integral_norm_mul_le_sqrt_mul_sqrt hf hg) (by positivity))
  change ‖bn ^ 2 * ((n : ℂ)⁻¹) * f ω * g ω‖ ≤ B ^ 2 * (n : ℝ)⁻¹ * (‖f ω‖ * ‖g ω‖)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, show ‖((n : ℂ)⁻¹)‖ = (n : ℝ)⁻¹ by simp]
  calc ‖bn‖ ^ 2 * (n : ℝ)⁻¹ * ‖f ω‖ * ‖g ω‖
      ≤ B ^ 2 * (n : ℝ)⁻¹ * ‖f ω‖ * ‖g ω‖ := by gcongr
    _ = _ := by ring

private theorem isotropic_col_bias_t67_bound {p n : ℕ} (hp : 0 < p) (hn : 0 < n) {K M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (Θ : Matrix (Fin p) (Fin p) ℂ) {ζ : ℂ} (hζ : ζ ∈ slitRight) (j : Fin n) :
    let s := 1 + (slitDist ζ)⁻¹; let B := betaBound ζ; let c := 1 + (p : ℝ) / (n : ℝ)
    let frobΘ : ℝ := by open scoped Matrix.Norms.Frobenius in exact ‖Θ‖
    let γ : ℂ := ((n : ℂ)⁻¹) * ∫ ω, (isotropicSampleResolvent (W ω) ζ).trace ∂P
    let bn : ℂ := (1 + γ)⁻¹; let R := fun ω ↦ isotropicSampleResolvent (W ω) ζ
    let Rj := fun ω ↦ isotropicSampleResolvent (zeroColP (W ω) j) ζ
    let Tj : Ω → ℂ := fun ω ↦ (Rj ω * Θ).trace
    let eR : ℂ := ∫ ω', (R ω').trace ∂P; let eΘR : ℂ := ∫ ω', (Θ * R ω').trace ∂P
    ‖∫ ω, bn ^ 2 * ((n : ℂ)⁻¹) * ((Rj ω).trace - (R ω).trace) * Tj ω ∂P‖ +
      ‖∫ ω, bn ^ 2 * ((n : ℂ)⁻¹) * ((R ω).trace - eR) * ((Θ * R ω).trace - eΘR) ∂P‖ +
      ‖∫ ω, bn ^ 2 * ((n : ℂ)⁻¹) * ((R ω).trace - eR) * (Θ * (Rj ω - R ω)).trace ∂P‖ ≤
      19 * M₄ * B ^ 7 * c ^ 4 * s ^ 7 * frobΘ / Real.sqrt n := by
  intro s B c frobΘ γ bn R Rj Tj eR eΘR; set d := slitDist ζ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1n : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have hd_pos : 0 < d := slitDist_pos hζ
  have hM4_1 : 1 ≤ M₄ := one_le_m4_of_bsa hp hn hW
  have hM4 : 0 ≤ M₄ := by linarith
  have hB1 : 1 ≤ B := one_le_betaBound hζ
  have hs1 : 1 ≤ s := by dsimp only [s]; linarith [inv_pos.mpr hd_pos]
  have hd_le_s : d⁻¹ ≤ s := by dsimp only [s]; linarith
  have hc1 : 1 ≤ c := by dsimp only [c]; linarith [show (0 : ℝ) ≤ (p : ℝ) / (n : ℝ) by positivity]
  have hκ_le_c : (p : ℝ) / (n : ℝ) ≤ c := by dsimp only [c]; linarith
  have hsqκ_le_c : Real.sqrt ((p : ℝ) / (n : ℝ)) ≤ c :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [hc1, hκ_le_c]⟩
  have hfrobΘ_nn : 0 ≤ frobΘ := by open scoped Matrix.Norms.Frobenius in exact norm_nonneg Θ
  obtain ⟨_, _, hbn_bd, _, _⟩ := isotropic_gamma_spec hn hW hζ
  have hRj_m : AEMeasurable Rj P := (measurable_isotropicSampleResolvent ζ).comp_aemeasurable
    ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
  have hTj_le : ∀ ω, ‖Tj ω‖ ≤ Real.sqrt p * s * frobΘ := fun ω ↦ by
    open scoped Matrix.Norms.L2Operator in
    have hRo : ‖Rj ω‖ ≤ s := (l2_opNorm_isotropicSampleResolvent_le _ hζ).trans hd_le_s
    rw [show Tj ω = (Θ * Rj ω).trace from Matrix.trace_mul_comm _ _]
    exact (norm_trace_mul_le_sqrt_card_mul Θ (Rj ω)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRo (Real.sqrt_nonneg _)) hfrobΘ_nn)
  have h1_frob : (by open scoped Matrix.Norms.Frobenius in
      exact ‖(1 : Matrix (Fin p) (Fin p) ℂ)‖ ^ 2) = (p : ℝ) := by
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp [Matrix.one_apply]
  obtain ⟨hdiffΘ_L2, hdiffΘ_bd⟩ := isotropic_rankOne_diff_sq_bound hp hn hW Θ hζ j
  obtain ⟨hdiff1_L2, hdiff1_bd⟩ := isotropic_rankOne_diff_sq_bound hp hn hW 1 hζ j
  simp only [Matrix.one_mul, h1_frob] at hdiff1_L2 hdiff1_bd
  have hvar1_bd := isotropic_variance_simplified hp hn hW 1 hζ
  simp only [Matrix.one_mul, h1_frob] at hvar1_bd
  have hvarΘ_bd := isotropic_variance_simplified hp hn hW Θ hζ
  have htrR_L2 : MemLp (fun ω ↦ (R ω).trace - eR) 2 P := by
    simpa [Matrix.one_mul] using
      memLp_trace_mul_isotropicSampleResolvent_sub hW.1.aemeasurable 1 hζ eR
  have htrΘR_L2 : MemLp (fun ω ↦ (Θ * R ω).trace - eΘR) 2 P :=
    memLp_trace_mul_isotropicSampleResolvent_sub hW.1.aemeasurable Θ hζ eΘR
  have hTj_m : AEMeasurable Tj P := measurable_matrix_trace'.comp_aemeasurable
    (measurable_matrix_mul'.comp_aemeasurable (hRj_m.prodMk (aemeasurable_const (b := Θ))))
  have hdiffΘ_neg : MemLp (fun ω ↦ (Θ * (Rj ω - R ω)).trace) 2 P :=
    hdiffΘ_L2.neg.ae_eq (.of_forall fun ω ↦ by
      change -(Θ * (R ω - Rj ω)).trace = (Θ * (Rj ω - R ω)).trace
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]; ring)
  have hB37 : B ^ 3 ≤ B ^ 7 := pow_le_pow_right₀ hB1 (by norm_num)
  have hB57 : B ^ 5 ≤ B ^ 7 := pow_le_pow_right₀ hB1 (by norm_num)
  have hB67 : B ^ 6 ≤ B ^ 7 := pow_le_pow_right₀ hB1 (by norm_num)
  have hc24 : c ^ 2 ≤ c ^ 4 := pow_le_pow_right₀ hc1 (by norm_num)
  have hc34 : c ^ 3 ≤ c ^ 4 := pow_le_pow_right₀ hc1 (by norm_num)
  have hs37 : s ^ 3 ≤ s ^ 7 := pow_le_pow_right₀ hs1 (by norm_num)
  have hs57 : s ^ 5 ≤ s ^ 7 := pow_le_pow_right₀ hs1 (by norm_num)
  have hs67 : s ^ 6 ≤ s ^ 7 := pow_le_pow_right₀ hs1 (by norm_num)
  have hN6 : ‖∫ ω, bn ^ 2 * ((n : ℂ)⁻¹) * ((Rj ω).trace - (R ω).trace) * Tj ω ∂P‖ ≤
      3 * M₄ * B ^ 7 * c ^ 4 * s ^ 7 * frobΘ / Real.sqrt n := by
    have hTj_L2 : MemLp Tj 2 P :=
      MemLp.of_bound hTj_m.aestronglyMeasurable (Real.sqrt p * s * frobΘ) (.of_forall hTj_le)
    have hdiff1_neg : MemLp (fun ω ↦ (Rj ω).trace - (R ω).trace) 2 P :=
      hdiff1_L2.neg.ae_eq (.of_forall fun ω ↦ by
        change -(R ω - Rj ω).trace = (Rj ω).trace - (R ω).trace; rw [Matrix.trace_sub]; ring)
    have hT6_int : Integrable (fun ω ↦
        bn ^ 2 * ((n : ℂ)⁻¹) * ((Rj ω).trace - (R ω).trace) * Tj ω) P :=
      (hdiff1_neg.const_mul (bn ^ 2 * ((n : ℂ)⁻¹))).integrable_mul hTj_L2
    have h1 : ‖∫ ω, bn ^ 2 * ((n : ℂ)⁻¹) * ((Rj ω).trace - (R ω).trace) * Tj ω ∂P‖ ≤
        B ^ 2 * (n : ℝ)⁻¹ * (Real.sqrt p * s * frobΘ) *
          ∫ ω, ‖(isotropicSampleResolvent (W ω) ζ - Rj ω).trace‖ ∂P := by
      refine (norm_integral_le_integral_norm _).trans <|
        (integral_mono hT6_int.norm ((hdiff1_L2.integrable one_le_two).norm.const_mul _)
          fun ω ↦ ?_).trans_eq (integral_const_mul _ _)
      change ‖bn ^ 2 * ((n : ℂ)⁻¹) * ((Rj ω).trace - (R ω).trace) * Tj ω‖ ≤
        B ^ 2 * (n : ℝ)⁻¹ * (Real.sqrt p * s * frobΘ) *
          ‖(isotropicSampleResolvent (W ω) ζ - Rj ω).trace‖
      rw [norm_mul, norm_mul, norm_mul, norm_pow, show ‖((n : ℂ)⁻¹)‖ = (n : ℝ)⁻¹ by simp]
      have hbn2 : ‖bn‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbn_bd 2
      have hTj := hTj_le ω
      rw [show ‖(Rj ω).trace - (R ω).trace‖ =
        ‖(isotropicSampleResolvent (W ω) ζ - Rj ω).trace‖ by rw [Matrix.trace_sub, norm_sub_rev]]
      calc ‖bn‖ ^ 2 * (n : ℝ)⁻¹ * ‖(isotropicSampleResolvent (W ω) ζ - Rj ω).trace‖ * ‖Tj ω‖
          ≤ B ^ 2 * (n : ℝ)⁻¹ * ‖(isotropicSampleResolvent (W ω) ζ - Rj ω).trace‖ *
            (Real.sqrt p * s * frobΘ) := by gcongr
        _ = _ := by ring
    have hL1 : ∫ ω, ‖(isotropicSampleResolvent (W ω) ζ - Rj ω).trace‖ ∂P ≤
        3 * M₄ * B * c * s ^ 2 := by
      refine (integral_norm_le_sqrt_integral_sq hdiff1_L2).trans
        ((Real.sqrt_le_sqrt hdiff1_bd).trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩))
      have hM42 : M₄ ≤ M₄ ^ 2 := le_self_pow₀ hM4_1 (by norm_num)
      calc 6 * M₄ * B ^ 2 * c * s ^ 4 * (p : ℝ) / (n : ℝ)
          = 6 * M₄ * B ^ 2 * (c * ((p : ℝ) / (n : ℝ))) * s ^ 4 := by ring
        _ ≤ 9 * M₄ ^ 2 * B ^ 2 * (c * c) * s ^ 4 := by gcongr; norm_num
        _ = (3 * M₄ * B * c * s ^ 2) ^ 2 := by ring
    have hsq : (n : ℝ)⁻¹ * Real.sqrt p = Real.sqrt ((p : ℝ) / (n : ℝ)) / Real.sqrt n := by
      rw [Real.sqrt_div (Nat.cast_nonneg p), div_div, Real.mul_self_sqrt hn_pos.le, div_eq_inv_mul]
    refine h1.trans ?_
    calc B ^ 2 * (n : ℝ)⁻¹ * (Real.sqrt p * s * frobΘ) *
          ∫ ω, ‖(isotropicSampleResolvent (W ω) ζ - Rj ω).trace‖ ∂P
        ≤ B ^ 2 * (n : ℝ)⁻¹ * (Real.sqrt p * s * frobΘ) * (3 * M₄ * B * c * s ^ 2) := by gcongr
      _ = 3 * M₄ * B ^ 3 * (c * Real.sqrt ((p : ℝ) / (n : ℝ))) * s ^ 3 * frobΘ / Real.sqrt n := by
          rw [show B ^ 2 * (n : ℝ)⁻¹ * (Real.sqrt p * s * frobΘ) * (3 * M₄ * B * c * s ^ 2) =
            3 * M₄ * B ^ 3 * c * s ^ 3 * frobΘ * ((n : ℝ)⁻¹ * Real.sqrt p) by ring, hsq]; ring
      _ ≤ 3 * M₄ * B ^ 7 * (c * c) * s ^ 7 * frobΘ / Real.sqrt n := by gcongr
      _ ≤ 3 * M₄ * B ^ 7 * c ^ 4 * s ^ 7 * frobΘ / Real.sqrt n := by
          have : c * c ≤ c ^ 4 := by rw [← sq]; exact hc24
          gcongr
  have hN7a : ‖∫ ω, bn ^ 2 * ((n : ℂ)⁻¹) * ((R ω).trace - eR) * ((Θ * R ω).trace - eΘR) ∂P‖ ≤
      8 * M₄ * B ^ 7 * c ^ 4 * s ^ 7 * frobΘ / Real.sqrt n := by
    have hsq_prod : Real.sqrt (∫ ω, ‖(R ω).trace - eR‖ ^ 2 ∂P) *
          Real.sqrt (∫ ω, ‖(Θ * R ω).trace - eΘR‖ ^ 2 ∂P) ≤
        8 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 * frobΘ / Real.sqrt n := by
      refine (mul_le_mul (Real.sqrt_le_sqrt hvar1_bd) (Real.sqrt_le_sqrt hvarΘ_bd)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
      rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      rw [div_pow, Real.sq_sqrt hn_pos.le]
      have hc56 : c ^ 4 * ((p : ℝ) / (n : ℝ)) ≤ c ^ 6 :=
        (mul_le_mul_of_nonneg_left hκ_le_c (by positivity)).trans
          ((show c ^ 4 * c = c ^ 5 by ring).le.trans (pow_le_pow_right₀ hc1 (by norm_num)))
      calc (8 * M₄ * B ^ 4 * c ^ 2 * s ^ 6 * (p : ℝ) / (n : ℝ)) *
            (8 * M₄ * B ^ 4 * c ^ 2 * s ^ 6 * frobΘ ^ 2 / (n : ℝ))
          = 64 * M₄ ^ 2 * B ^ 8 * (c ^ 4 * ((p : ℝ) / (n : ℝ))) * s ^ 12 * frobΘ ^ 2 / (n : ℝ) := by
            field_simp [hn_pos.ne']; ring
        _ ≤ 64 * M₄ ^ 2 * B ^ 8 * c ^ 6 * s ^ 12 * frobΘ ^ 2 / (n : ℝ) := by gcongr
        _ = (8 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 * frobΘ) ^ 2 / (n : ℝ) := by ring
    refine (norm_integral_bn_sq_inv_mul_le hbn_bd htrR_L2 htrΘR_L2).trans ?_
    calc B ^ 2 * (n : ℝ)⁻¹ * (Real.sqrt (∫ ω, ‖(R ω).trace - eR‖ ^ 2 ∂P) *
            Real.sqrt (∫ ω, ‖(Θ * R ω).trace - eΘR‖ ^ 2 ∂P))
        ≤ B ^ 2 * (n : ℝ)⁻¹ * (8 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 * frobΘ / Real.sqrt n) := by gcongr
      _ = 8 * M₄ * B ^ 6 * c ^ 3 * s ^ 6 * (n : ℝ)⁻¹ * frobΘ / Real.sqrt n := by ring
      _ ≤ 8 * M₄ * B ^ 7 * c ^ 4 * s ^ 7 * 1 * frobΘ / Real.sqrt n := by gcongr
      _ = 8 * M₄ * B ^ 7 * c ^ 4 * s ^ 7 * frobΘ / Real.sqrt n := by rw [mul_one]
  have hN7b : ‖∫ ω, bn ^ 2 * ((n : ℂ)⁻¹) * ((R ω).trace - eR) * (Θ * (Rj ω - R ω)).trace ∂P‖ ≤
      8 * M₄ * B ^ 7 * c ^ 4 * s ^ 7 * frobΘ / Real.sqrt n := by
    have hdiff_eq_norm : ∫ ω, ‖(Θ * (Rj ω - R ω)).trace‖ ^ 2 ∂P =
        ∫ ω, ‖(Θ * (R ω - Rj ω)).trace‖ ^ 2 ∂P :=
      integral_congr_ae (.of_forall fun ω ↦ by
        change ‖(Θ * (Rj ω - R ω)).trace‖ ^ 2 = ‖(Θ * (R ω - Rj ω)).trace‖ ^ 2
        rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, norm_sub_rev])
    have hsq_prod : Real.sqrt (∫ ω, ‖(R ω).trace - eR‖ ^ 2 ∂P) *
          Real.sqrt (∫ ω, ‖(Θ * (Rj ω - R ω)).trace‖ ^ 2 ∂P) ≤
        8 * M₄ * B ^ 3 * c ^ 2 * s ^ 5 * frobΘ / Real.sqrt n := by
      rw [hdiff_eq_norm]
      refine (mul_le_mul (Real.sqrt_le_sqrt hvar1_bd) (Real.sqrt_le_sqrt hdiffΘ_bd)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_
      rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      rw [div_pow, Real.sq_sqrt hn_pos.le]
      have hc4 : c ^ 3 * ((p : ℝ) / (n : ℝ)) ≤ c ^ 4 :=
        (mul_le_mul_of_nonneg_left hκ_le_c (by positivity)).trans_eq (by ring)
      calc (8 * M₄ * B ^ 4 * c ^ 2 * s ^ 6 * (p : ℝ) / (n : ℝ)) *
            (6 * M₄ * B ^ 2 * c * s ^ 4 * frobΘ ^ 2 / (n : ℝ))
          = 48 * M₄ ^ 2 * B ^ 6 * (c ^ 3 * ((p : ℝ) / (n : ℝ))) * s ^ 10 * frobΘ ^ 2 / (n : ℝ) := by
            field_simp [hn_pos.ne']; ring
        _ ≤ 64 * M₄ ^ 2 * B ^ 6 * c ^ 4 * s ^ 10 * frobΘ ^ 2 / (n : ℝ) := by gcongr; norm_num
        _ = (8 * M₄ * B ^ 3 * c ^ 2 * s ^ 5 * frobΘ) ^ 2 / (n : ℝ) := by ring
    refine (norm_integral_bn_sq_inv_mul_le hbn_bd htrR_L2 hdiffΘ_neg).trans ?_
    calc B ^ 2 * (n : ℝ)⁻¹ * (Real.sqrt (∫ ω, ‖(R ω).trace - eR‖ ^ 2 ∂P) *
            Real.sqrt (∫ ω, ‖(Θ * (Rj ω - R ω)).trace‖ ^ 2 ∂P))
        ≤ B ^ 2 * (n : ℝ)⁻¹ * (8 * M₄ * B ^ 3 * c ^ 2 * s ^ 5 * frobΘ / Real.sqrt n) := by gcongr
      _ = 8 * M₄ * B ^ 5 * c ^ 2 * s ^ 5 * (n : ℝ)⁻¹ * frobΘ / Real.sqrt n := by ring
      _ ≤ 8 * M₄ * B ^ 7 * c ^ 4 * s ^ 7 * 1 * frobΘ / Real.sqrt n := by gcongr
      _ = 8 * M₄ * B ^ 7 * c ^ 4 * s ^ 7 * frobΘ / Real.sqrt n := by rw [mul_one]
  exact (add_le_add (add_le_add hN6 hN7a) hN7b).trans_eq (by ring)

/-- Per-column second-order leave-one-out expectation bound on `slitRight`. -/
private theorem isotropic_col_bias_bound {p n : ℕ} (hp : 0 < p) (hn : 0 < n) {K M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (Θ : Matrix (Fin p) (Fin p) ℂ) {ζ : ℂ} (hζ : ζ ∈ slitRight) (j : Fin n) :
    let s := 1 + (slitDist ζ)⁻¹; let B := betaBound ζ; let c := 1 + (p : ℝ) / (n : ℝ)
    let frobΘ : ℝ := by open scoped Matrix.Norms.Frobenius in exact ‖Θ‖
    let γ : ℂ := ((n : ℂ)⁻¹) * ∫ ω, (isotropicSampleResolvent (W ω) ζ).trace ∂P
    let bn : ℂ := (1 + γ)⁻¹; let Rj := fun ω ↦ isotropicSampleResolvent (zeroColP (W ω) j) ζ
    let wv : Ω → Fin p → ℂ := fun ω i ↦ (W ω i j : ℂ)
    let βj : Ω → ℂ := fun ω ↦ (1 + ((n : ℂ)⁻¹) * (star (wv ω) ⬝ᵥ (Rj ω *ᵥ wv ω)))⁻¹
    let Qj : Ω → ℂ := fun ω ↦ star (wv ω) ⬝ᵥ ((Rj ω * Θ) *ᵥ wv ω)
    ‖∫ ω, (bn * (Θ * isotropicSampleResolvent (W ω) ζ).trace - βj ω * Qj ω) ∂P‖ ≤
      80 * M₄ * B ^ 7 * c ^ 4 * s ^ 7 * frobΘ / Real.sqrt n := by
  intro s B c frobΘ γ bn Rj wv βj Qj; set d := slitDist ζ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : 0 < d := slitDist_pos hζ
  have hM4_1 : 1 ≤ M₄ := one_le_m4_of_bsa hp hn hW
  have hM4 : 0 ≤ M₄ := by linarith
  have hB1 : 1 ≤ B := one_le_betaBound hζ
  have hB_nn : 0 ≤ B := zero_le_one.trans hB1
  have hs1 : 1 ≤ s := by dsimp only [s]; linarith [inv_pos.mpr hd_pos]
  have hd_le_s : d⁻¹ ≤ s := by dsimp only [s]; linarith
  have hc1 : 1 ≤ c := by dsimp only [c]; linarith [show (0 : ℝ) ≤ (p : ℝ) / (n : ℝ) by positivity]
  have hκ_le_c : (p : ℝ) / (n : ℝ) ≤ c := by dsimp only [c]; linarith
  have hsqκ_le_c : Real.sqrt ((p : ℝ) / (n : ℝ)) ≤ c :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [hc1, hκ_le_c]⟩
  have hfrobΘ_nn : 0 ≤ frobΘ := by open scoped Matrix.Norms.Frobenius in exact norm_nonneg Θ
  obtain ⟨_, h1γ, hbn_bd, _, _⟩ := isotropic_gamma_spec hn hW hζ
  let R := fun ω ↦ isotropicSampleResolvent (W ω) ζ
  let Δj : Ω → ℂ := fun ω ↦ ((n : ℂ)⁻¹) * (star (wv ω) ⬝ᵥ (Rj ω *ᵥ wv ω)) - γ
  let Tj : Ω → ℂ := fun ω ↦ (Rj ω * Θ).trace
  let eR : ℂ := ∫ ω', (R ω').trace ∂P; let eΘR : ℂ := ∫ ω', (Θ * R ω').trace ∂P
  have hR_m := measurable_isotropicSampleResolvent (p := p) (n := n) ζ
  have hRj_m : AEMeasurable Rj P :=
    hR_m.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
  have hRjΘ_fn : Measurable (fun M : Matrix (Fin p) (Fin n) ℝ ↦ isotropicSampleResolvent M ζ * Θ) :=
    measurable_matrix_mul'.comp (hR_m.prodMk measurable_const)
  have hRj_op : ∀ ω, (by open scoped Matrix.Norms.L2Operator in exact ‖Rj ω‖) ≤ d⁻¹ := fun ω ↦
    l2_opNorm_isotropicSampleResolvent_le (zeroColP (W ω) j) hζ
  have hTj_le : ∀ ω, ‖Tj ω‖ ≤ Real.sqrt p * s * frobΘ := fun ω ↦ by
    open scoped Matrix.Norms.L2Operator in
    have hRo : ‖Rj ω‖ ≤ s := (hRj_op ω).trans hd_le_s
    rw [show Tj ω = (Θ * Rj ω).trace from Matrix.trace_mul_comm _ _]
    exact (norm_trace_mul_le_sqrt_card_mul Θ (Rj ω)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRo (Real.sqrt_nonneg _)) hfrobΘ_nn)
  obtain ⟨hΔ_L2, hΔ_bd⟩ := isotropic_delta_sq_bound hp hn hW hζ j
  obtain ⟨hdiffΘ_L2, hdiffΘ_bd⟩ := isotropic_rankOne_diff_sq_bound hp hn hW Θ hζ j
  obtain ⟨hdiff1_L2, _⟩ := isotropic_rankOne_diff_sq_bound hp hn hW 1 hζ j
  simp only [Matrix.one_mul] at hdiff1_L2
  obtain ⟨hqΘ_int, hqΘ_bd⟩ := quadform_sub_trace_sq_le_of_sum_iso (M := fun ω ↦ Rj ω * Θ)
    (C := frobΘ ^ 2 / d ^ 2) hW j
    (hRjΘ_fn.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable))
    ((indepFun_zeroCol_col hW.1 j).comp hRjΘ_fn measurable_id) hM4 (by positivity) fun ω ↦ by
      open scoped Matrix.Norms.L2Operator in
      have hsqΘ : ∑ i : Fin p, ∑ k : Fin p, ‖Θ i k‖ ^ 2 = frobΘ ^ 2 := by
        open scoped Matrix.Norms.Frobenius in
        rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp_rw [Complex.normSq_eq_norm_sq]
      calc ∑ i : Fin p, ∑ k : Fin p, ‖(Rj ω * Θ) i k‖ ^ 2
          ≤ ‖Rj ω‖ ^ 2 * ∑ i : Fin p, ∑ k : Fin p, ‖Θ i k‖ ^ 2 := sum_norm_sq_mul_left_le (Rj ω) Θ
        _ ≤ (d⁻¹) ^ 2 * frobΘ ^ 2 := by rw [hsqΘ]; gcongr; exact hRj_op ω
        _ = frobΘ ^ 2 / d ^ 2 := by field_simp [hd_pos.ne']
  have htrR_L2 : MemLp (fun ω ↦ (R ω).trace - eR) 2 P := by
    simpa [Matrix.one_mul] using
      memLp_trace_mul_isotropicSampleResolvent_sub hW.1.aemeasurable 1 hζ eR
  have htrΘR_L2 : MemLp (fun ω ↦ (Θ * R ω).trace - eΘR) 2 P :=
    memLp_trace_mul_isotropicSampleResolvent_sub hW.1.aemeasurable Θ hζ eΘR
  have hTj_m : AEMeasurable Tj P := measurable_matrix_trace'.comp_aemeasurable
    (measurable_matrix_mul'.comp_aemeasurable (hRj_m.prodMk (aemeasurable_const (b := Θ))))
  have hQsubT_L2 : MemLp (fun ω ↦ Qj ω - Tj ω) 2 P :=
    (memLp_two_iff_integrable_sq_norm ((aemeasurable_quadform_col hW j
      (measurable_matrix_mul'.comp_aemeasurable (hRj_m.prodMk (aemeasurable_const (b := Θ))))).sub
      hTj_m).aestronglyMeasurable).2 hqΘ_int
  have hβ_m : AEMeasurable βj P :=
    (aemeasurable_const.add (aemeasurable_const.mul (aemeasurable_quadform_col hW j hRj_m))).inv
  have hβsub_L2 : MemLp (fun ω ↦ βj ω - bn) 2 P :=
    MemLp.of_bound (hβ_m.sub aemeasurable_const).aestronglyMeasurable (B + B) (.of_forall fun ω ↦
      (norm_sub_le _ _).trans (add_le_add
        (isotropicSampleResolvent_eq_leaveOneOut_sub (W ω) j hζ).2.1 hbn_bd))
  have hdiffΘ_neg : MemLp (fun ω ↦ (Θ * (Rj ω - R ω)).trace) 2 P :=
    hdiffΘ_L2.neg.ae_eq (.of_forall fun ω ↦ by
      change -(Θ * (R ω - Rj ω)).trace = (Θ * (Rj ω - R ω)).trace
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]; ring)
  let T1 : Ω → ℂ := fun ω ↦ bn * (Θ * (R ω - Rj ω)).trace
  let T2 : Ω → ℂ := fun ω ↦ bn * (Tj ω - Qj ω)
  let T3 : Ω → ℂ := fun ω ↦ -((βj ω - bn) * (Qj ω - Tj ω))
  let T4 : Ω → ℂ := fun ω ↦ -(bn ^ 2 * βj ω * (Δj ω) ^ 2 * Tj ω)
  let T5 : Ω → ℂ := fun ω ↦ bn ^ 2 * ((n : ℂ)⁻¹) *
    (star (wv ω) ⬝ᵥ (Rj ω *ᵥ wv ω) - (Rj ω).trace) * Tj ω
  let T6 : Ω → ℂ := fun ω ↦ bn ^ 2 * ((n : ℂ)⁻¹) * ((Rj ω).trace - (R ω).trace) * Tj ω
  let T7a : Ω → ℂ := fun ω ↦ bn ^ 2 * ((n : ℂ)⁻¹) * ((R ω).trace - eR) * ((Θ * R ω).trace - eΘR)
  let T7b : Ω → ℂ := fun ω ↦ bn ^ 2 * ((n : ℂ)⁻¹) * ((R ω).trace - eR) * (Θ * (Rj ω - R ω)).trace
  let T7c : Ω → ℂ := fun ω ↦ bn ^ 2 * ((n : ℂ)⁻¹) * ((R ω).trace - eR) * eΘR
  have hβ1_eq : ∀ ω, βj ω - bn = -bn * βj ω * Δj ω := fun ω ↦ by
    obtain ⟨hden, _, _⟩ := isotropicSampleResolvent_eq_leaveOneOut_sub (W ω) j hζ
    have h1 : βj ω * (1 + ((n : ℂ)⁻¹) * (star (wv ω) ⬝ᵥ (Rj ω *ᵥ wv ω))) = 1 := inv_mul_cancel₀ hden
    have h2 : bn * (1 + γ) = 1 := inv_mul_cancel₀ h1γ
    exact mul_right_cancel₀ (mul_ne_zero hden h1γ) (by
      dsimp only [Δj]
      linear_combination ((1 + γ) + bn * (((n : ℂ)⁻¹) *
        (star (wv ω) ⬝ᵥ (Rj ω *ᵥ wv ω)) - γ) * (1 + γ)) * h1 -
        ((1 + ((n : ℂ)⁻¹) * (star (wv ω) ⬝ᵥ (Rj ω *ᵥ wv ω))) -
        (((n : ℂ)⁻¹) * (star (wv ω) ⬝ᵥ (Rj ω *ᵥ wv ω)) - γ)) * h2)
  have hΔ2_int := (memLp_two_iff_integrable_sq_norm hΔ_L2.aestronglyMeasurable).1 hΔ_L2
  have hpt4 : ∀ ω, ‖T4 ω‖ ≤ (B ^ 3 * (Real.sqrt p * s * frobΘ)) * ‖Δj ω‖ ^ 2 := fun ω ↦ by
    obtain ⟨_, hβ_bd, _⟩ := isotropicSampleResolvent_eq_leaveOneOut_sub (W ω) j hζ
    dsimp only [T4]; rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have hbn2 : ‖bn‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbn_bd 2
    have hTj := hTj_le ω
    calc ‖bn‖ ^ 2 * ‖βj ω‖ * ‖Δj ω‖ ^ 2 * ‖Tj ω‖
        ≤ B ^ 2 * B * ‖Δj ω‖ ^ 2 * (Real.sqrt p * s * frobΘ) := by gcongr
      _ = _ := by ring
  have hT4_int : Integrable T4 P :=
    (hΔ2_int.const_mul _).mono'
      ((((aemeasurable_const.mul hβ_m).mul (hΔ_L2.aemeasurable.pow_const 2)).mul
        hTj_m).neg).aestronglyMeasurable (.of_forall hpt4)
  have hsplit_eq : ∫ ω, (bn * (Θ * R ω).trace - βj ω * Qj ω) ∂P =
      (∫ ω, T1 ω ∂P) + (∫ ω, T3 ω ∂P) + (∫ ω, T4 ω ∂P) +
      (∫ ω, T6 ω ∂P) + (∫ ω, T7a ω ∂P) + (∫ ω, T7b ω ∂P) := by
    have hdecomp : ∀ ω, bn * (Θ * R ω).trace - βj ω * Qj ω =
        T1 ω + T2 ω + T3 ω + T4 ω + T5 ω + T6 ω + T7a ω + T7b ω + T7c ω := fun ω ↦ by
      have hβ_sub : βj ω - bn = -bn ^ 2 * Δj ω + bn ^ 2 * βj ω * (Δj ω) ^ 2 := by
        have h := hβ1_eq ω; linear_combination h - bn * Δj ω * h
      have hT_comm : (Θ * Rj ω).trace = Tj ω := Matrix.trace_mul_comm _ _
      have htr1 : (Θ * (R ω - Rj ω)).trace = (Θ * R ω).trace - Tj ω := by
        rw [Matrix.mul_sub, Matrix.trace_sub, hT_comm]
      have htr2 : (Θ * (Rj ω - R ω)).trace = Tj ω - (Θ * R ω).trace := by
        rw [Matrix.mul_sub, Matrix.trace_sub, hT_comm]
      dsimp only [T1, T2, T3, T4, T5, T6, T7a, T7b, T7c]; rw [htr1, htr2]
      have hΔ_eq : Δj ω = ((n : ℂ)⁻¹) * (star (wv ω) ⬝ᵥ (Rj ω *ᵥ wv ω) - (Rj ω).trace) +
          ((n : ℂ)⁻¹) * ((Rj ω).trace - (R ω).trace) + ((n : ℂ)⁻¹) * ((R ω).trace - eR) := by
        dsimp only [Δj, γ, eR]; ring
      linear_combination -Tj ω * hβ_sub + bn ^ 2 * Tj ω * hΔ_eq
    have hT1_int : Integrable T1 P := (hdiffΘ_L2.integrable one_le_two).const_mul bn
    have hT2_int : Integrable T2 P :=
      ((hQsubT_L2.integrable one_le_two).neg.const_mul bn).congr (.of_forall fun ω ↦ by
        change bn * -(Qj ω - Tj ω) = bn * (Tj ω - Qj ω); ring)
    have hT3_int : Integrable T3 P := (hβsub_L2.integrable_mul hQsubT_L2).neg
    have hT5_int : Integrable T5 P := by
      open scoped Matrix.Norms.L2Operator in
      have hqR_m := (aemeasurable_quadform_col hW j hRj_m).sub
        (measurable_matrix_trace'.comp_aemeasurable hRj_m)
      refine Integrable.of_bound (((aemeasurable_const.mul hqR_m).mul hTj_m).aestronglyMeasurable)
        (B ^ 2 * (n : ℝ)⁻¹ * ((p : ℝ) * K ^ 2 * d⁻¹ + (p : ℝ) * d⁻¹) * (Real.sqrt p * s * frobΘ))
        (.of_forall fun ω ↦ ?_)
      dsimp only [T5]
      rw [norm_mul, norm_mul, norm_mul, norm_pow, show ‖((n : ℂ)⁻¹)‖ = (n : ℝ)⁻¹ by simp]
      have hbn2 : ‖bn‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbn_bd 2
      have hq_le : ‖star (wv ω) ⬝ᵥ (Rj ω *ᵥ wv ω) - (Rj ω).trace‖ ≤
          (p : ℝ) * K ^ 2 * d⁻¹ + (p : ℝ) * d⁻¹ := by
        refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
        · exact (norm_star_dotProduct_mulVec_le_of_bdd (fun i ↦ W ω i j) (fun i ↦ hW.2 ω i j)
            (Rj ω)).trans (mul_le_mul_of_nonneg_left (hRj_op ω) (by positivity))
        · have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm (Rj ω)
          simp only [Fintype.card_fin] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left (hRj_op ω) (Nat.cast_nonneg p))
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hbn2 (by positivity)) hq_le
        (norm_nonneg _) (by positivity)) (hTj_le ω) (norm_nonneg _) (by positivity)
    have hTj_L2 : MemLp Tj 2 P :=
      MemLp.of_bound hTj_m.aestronglyMeasurable (Real.sqrt p * s * frobΘ) (.of_forall hTj_le)
    have hT6_int : Integrable T6 P :=
      ((hdiff1_L2.neg.ae_eq (.of_forall fun ω ↦ by
        change -(R ω - Rj ω).trace = (Rj ω).trace - (R ω).trace; rw [Matrix.trace_sub]; ring)
        ).const_mul (bn ^ 2 * ((n : ℂ)⁻¹))).integrable_mul hTj_L2
    have hT7a_int : Integrable T7a P :=
      (htrR_L2.const_mul (bn ^ 2 * ((n : ℂ)⁻¹))).integrable_mul htrΘR_L2
    have hT7b_int : Integrable T7b P :=
      (htrR_L2.const_mul (bn ^ 2 * ((n : ℂ)⁻¹))).integrable_mul hdiffΘ_neg
    have hT7c_int : Integrable T7c P :=
      (((htrR_L2.integrable one_le_two).mul_const eΘR).const_mul (bn ^ 2 * ((n : ℂ)⁻¹))).congr
        (.of_forall fun ω ↦ by dsimp only [T7c]; ring)
    have hE2 : ∫ ω, T2 ω ∂P = 0 := by
      have heq := integral_star_dotProduct_mulVec_eq_integral_trace
        (X := fun i ω ↦ W ω i j) (M := fun ω ↦ Rj ω * Θ)
        (iIndepFun_col_real hW.1 j) (fun i ↦ hW.1.aemeasurable_entry i j)
        (fun ω i ↦ hW.2 ω i j) (fun i ↦ hW.1.integral_entry i j)
        (fun i ↦ hW.1.integral_sq_entry i j)
        (hRjΘ_fn.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable))
        ((indepFun_zeroCol_col hW.1 j).comp hRjΘ_fn measurable_id)
        (C := Real.sqrt p * (by open scoped Matrix.Norms.L2Operator in exact d⁻¹ * ‖Θ‖))
        fun ω i k ↦ by
          open scoped Matrix.Norms.L2Operator in
          exact (norm_entry_le_sqrt_card_mul_l2_opNorm (Rj ω * Θ) i k).trans
            (mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (hRj_op ω) (norm_nonneg Θ))) (Real.sqrt_nonneg _))
      have hTj_int : Integrable Tj P :=
        Integrable.of_bound hTj_m.aestronglyMeasurable (Real.sqrt p * s * frobΘ) (.of_forall hTj_le)
      have hQj_int : Integrable Qj P :=
        ((hQsubT_L2.integrable one_le_two).add hTj_int).congr (.of_forall fun ω ↦ by simp)
      dsimp only [T2]; rw [integral_const_mul, integral_sub hTj_int hQj_int]
      change bn * ((∫ ω, (Rj ω * Θ).trace ∂P) -
        ∫ ω, star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ((Rj ω * Θ) *ᵥ fun i ↦ (W ω i j : ℂ)) ∂P) = 0
      rw [heq, sub_self, mul_zero]
    have hE5 : ∫ ω, T5 ω ∂P = 0 := by
      let M5fn : Matrix (Fin p) (Fin n) ℝ → Matrix (Fin p) (Fin p) ℂ :=
        fun Z ↦ ((isotropicSampleResolvent Z ζ * Θ).trace) • isotropicSampleResolvent Z ζ
      have hM5_fn : Measurable M5fn := (measurable_matrix_trace'.comp hRjΘ_fn).smul hR_m
      have heq := integral_star_dotProduct_mulVec_eq_integral_trace
        (X := fun i ω ↦ W ω i j) (M := fun ω ↦ Tj ω • Rj ω)
        (iIndepFun_col_real hW.1 j) (fun i ↦ hW.1.aemeasurable_entry i j)
        (fun ω i ↦ hW.2 ω i j) (fun i ↦ hW.1.integral_entry i j)
        (fun i ↦ hW.1.integral_sq_entry i j)
        (hM5_fn.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable))
        ((indepFun_zeroCol_col hW.1 j).comp hM5_fn measurable_id)
        (C := (Real.sqrt p * s * frobΘ) * (Real.sqrt p * d⁻¹)) fun ω i k ↦ by
          open scoped Matrix.Norms.L2Operator in
          rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
          exact mul_le_mul (hTj_le ω)
            ((norm_entry_le_sqrt_card_mul_l2_opNorm (Rj ω) i k).trans
              (mul_le_mul_of_nonneg_left (hRj_op ω) (Real.sqrt_nonneg _)))
            (norm_nonneg _) (by positivity)
      have htr_smul_int : Integrable (fun ω ↦ (Tj ω • Rj ω).trace) P := by
        open scoped Matrix.Norms.L2Operator in
        have hm := measurable_matrix_trace'.comp_aemeasurable
          (hM5_fn.comp_aemeasurable ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable))
        refine Integrable.of_bound hm.aestronglyMeasurable
          ((Real.sqrt p * s * frobΘ) * ((p : ℝ) * d⁻¹)) (.of_forall fun ω ↦ ?_)
        rw [Matrix.trace_smul, smul_eq_mul, norm_mul]
        have h1 := Matrix.norm_trace_le_card_mul_l2_opNorm (Rj ω)
        simp only [Fintype.card_fin] at h1
        exact mul_le_mul (hTj_le ω) (h1.trans (mul_le_mul_of_nonneg_left (hRj_op ω)
          (Nat.cast_nonneg p))) (norm_nonneg _) (by positivity)
      have hT5_rew : T5 = fun ω ↦ (bn ^ 2 * ((n : ℂ)⁻¹)) *
          (star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ((Tj ω • Rj ω) *ᵥ fun i ↦ (W ω i j : ℂ)) -
            (Tj ω • Rj ω).trace) := funext fun ω ↦ by
        dsimp only [T5, wv]
        rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]; ring
      have hquad_int : Integrable (fun ω ↦
          star (fun i ↦ (W ω i j : ℂ)) ⬝ᵥ ((Tj ω • Rj ω) *ᵥ fun i ↦ (W ω i j : ℂ))) P := by
        have hne : bn ^ 2 * ((n : ℂ)⁻¹) ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h1γ)) (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
        exact ((hT5_int.const_mul (bn ^ 2 * ((n : ℂ)⁻¹))⁻¹).add htr_smul_int).congr
          (.of_forall fun ω ↦ by
            rw [Pi.add_apply, hT5_rew]; dsimp only
            rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, sub_add_cancel])
      rw [hT5_rew, integral_const_mul, integral_sub hquad_int htr_smul_int, heq, sub_self, mul_zero]
    have hE7c : ∫ ω, T7c ω ∂P = 0 := by
      have hR_int : Integrable (fun ω ↦ (R ω).trace) P := by
        simpa [Matrix.one_mul] using
          integrable_trace_mul_isotropicSampleResolvent hW.1.aemeasurable 1 hζ
      have hrew : T7c = fun ω ↦ (bn ^ 2 * ((n : ℂ)⁻¹) * eΘR) * ((R ω).trace - eR) :=
        funext fun ω ↦ by dsimp only [T7c]; ring
      rw [hrew, integral_const_mul, integral_sub hR_int (integrable_const eR), integral_const,
        probReal_univ, one_smul]
      simp [eR]
    have h12 := integral_add hT1_int hT2_int
    have h13 := integral_add (hT1_int.add hT2_int) hT3_int
    have h14 := integral_add ((hT1_int.add hT2_int).add hT3_int) hT4_int
    have h15 := integral_add (((hT1_int.add hT2_int).add hT3_int).add hT4_int) hT5_int
    have h16 := integral_add ((((hT1_int.add hT2_int).add hT3_int).add hT4_int).add hT5_int) hT6_int
    have h17a := integral_add (((((hT1_int.add hT2_int).add hT3_int).add hT4_int).add hT5_int).add
      hT6_int) hT7a_int
    have h17b := integral_add ((((((hT1_int.add hT2_int).add hT3_int).add hT4_int).add hT5_int).add
      hT6_int).add hT7a_int) hT7b_int
    have h17c := integral_add (((((((hT1_int.add hT2_int).add hT3_int).add hT4_int).add hT5_int).add
      hT6_int).add hT7a_int).add hT7b_int) hT7c_int
    simp only [Pi.add_apply] at h12 h13 h14 h15 h16 h17a h17b h17c
    rw [integral_congr_ae (.of_forall hdecomp), h17c, h17b, h17a, h16, h15, h14, h13, h12,
      hE2, hE5, hE7c, add_zero, add_zero, add_zero]
  have hB27 : B ^ 2 ≤ B ^ 7 := pow_le_pow_right₀ hB1 (by norm_num)
  have hB47 : B ^ 4 ≤ B ^ 7 := pow_le_pow_right₀ hB1 (by norm_num)
  have hc14 : c ≤ c ^ 4 := le_self_pow₀ hc1 (by norm_num)
  have hc24 : c ^ 2 ≤ c ^ 4 := pow_le_pow_right₀ hc1 (by norm_num)
  have hs27 : s ^ 2 ≤ s ^ 7 := pow_le_pow_right₀ hs1 (by norm_num)
  have hs47 : s ^ 4 ≤ s ^ 7 := pow_le_pow_right₀ hs1 (by norm_num)
  have hN1 : ‖∫ ω, T1 ω ∂P‖ ≤ 3 * M₄ * B ^ 7 * c ^ 4 * s ^ 7 * frobΘ / Real.sqrt n := by
    have h1 : ‖∫ ω, T1 ω ∂P‖ ≤
        B * Real.sqrt (6 * M₄ * B ^ 2 * c * s ^ 4 * frobΘ ^ 2 / (n : ℝ)) := by
      dsimp only [T1]; rw [integral_const_mul, norm_mul]
      exact mul_le_mul hbn_bd ((norm_integral_le_integral_norm _).trans
        ((integral_norm_le_sqrt_integral_sq hdiffΘ_L2).trans (Real.sqrt_le_sqrt hdiffΘ_bd)))
        (norm_nonneg _) (by positivity)
    have h2 : Real.sqrt (6 * M₄ * B ^ 2 * c * s ^ 4 * frobΘ ^ 2 / (n : ℝ)) ≤
        3 * M₄ * B * c * s ^ 2 * frobΘ / Real.sqrt n := by
      rw [Real.sqrt_div (by positivity)]
      refine div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
        (Real.sqrt_nonneg _)
      have hM42 : M₄ ≤ M₄ ^ 2 := le_self_pow₀ hM4_1 (by norm_num)
      have hc2 : c ≤ c ^ 2 := le_self_pow₀ hc1 (by norm_num)
      calc 6 * M₄ * B ^ 2 * c * s ^ 4 * frobΘ ^ 2
          ≤ 9 * M₄ ^ 2 * B ^ 2 * c ^ 2 * s ^ 4 * frobΘ ^ 2 := by gcongr; norm_num
        _ = (3 * M₄ * B * c * s ^ 2 * frobΘ) ^ 2 := by ring
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
    calc B * (3 * M₄ * B * c * s ^ 2 * frobΘ / Real.sqrt n)
        = 3 * M₄ * B ^ 2 * c * s ^ 2 * frobΘ / Real.sqrt n := by ring
      _ ≤ 3 * M₄ * B ^ 7 * c ^ 4 * s ^ 7 * frobΘ / Real.sqrt n := by gcongr
  have hN3 : ‖∫ ω, T3 ω ∂P‖ ≤ 10 * M₄ * B ^ 7 * c ^ 4 * s ^ 7 * frobΘ / Real.sqrt n := by
    have hβ_sq : ∫ ω, ‖βj ω - bn‖ ^ 2 ∂P ≤ 48 * M₄ * B ^ 8 * c ^ 3 * s ^ 6 / (n : ℝ) := by
      have hβ2_int := (memLp_two_iff_integrable_sq_norm hβsub_L2.aestronglyMeasurable).1 hβsub_L2
      have hpt : ∀ ω, ‖βj ω - bn‖ ^ 2 ≤ B ^ 4 * ‖Δj ω‖ ^ 2 := fun ω ↦ by
        obtain ⟨_, hβ_bd, _⟩ := isotropicSampleResolvent_eq_leaveOneOut_sub (W ω) j hζ
        rw [hβ1_eq ω, norm_mul, norm_mul, norm_neg, mul_pow, mul_pow]
        have hbn2 : ‖bn‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbn_bd 2
        have hβ2 : ‖βj ω‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hβ_bd 2
        calc ‖bn‖ ^ 2 * ‖βj ω‖ ^ 2 * ‖Δj ω‖ ^ 2 ≤ B ^ 2 * B ^ 2 * ‖Δj ω‖ ^ 2 := by gcongr
          _ = B ^ 4 * ‖Δj ω‖ ^ 2 := by ring
      calc ∫ ω, ‖βj ω - bn‖ ^ 2 ∂P
          ≤ ∫ ω, B ^ 4 * ‖Δj ω‖ ^ 2 ∂P := integral_mono hβ2_int (hΔ2_int.const_mul _) hpt
        _ = B ^ 4 * ∫ ω, ‖Δj ω‖ ^ 2 ∂P := integral_const_mul _ _
        _ ≤ B ^ 4 * (48 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 / (n : ℝ)) := by gcongr
        _ = 48 * M₄ * B ^ 8 * c ^ 3 * s ^ 6 / (n : ℝ) := by ring
    have hcs : ‖∫ ω, T3 ω ∂P‖ ≤
        Real.sqrt (∫ ω, ‖βj ω - bn‖ ^ 2 ∂P) * Real.sqrt (∫ ω, ‖Qj ω - Tj ω‖ ^ 2 ∂P) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [show (fun ω ↦ ‖T3 ω‖) = fun ω ↦ ‖βj ω - bn‖ * ‖Qj ω - Tj ω‖ from
        funext fun ω ↦ by dsimp [T3]; rw [norm_neg, norm_mul]]
      exact integral_norm_mul_le_sqrt_mul_sqrt hβsub_L2 hQsubT_L2
    refine hcs.trans ((mul_le_mul (Real.sqrt_le_sqrt hβ_sq) (Real.sqrt_le_sqrt hqΘ_bd)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_)
    rw [← Real.sqrt_mul (by positivity)]
    have hprod : (48 * M₄ * B ^ 8 * c ^ 3 * s ^ 6 / (n : ℝ)) * (2 * M₄ * (frobΘ ^ 2 / d ^ 2)) ≤
        (10 * M₄ * B ^ 4 * c ^ 2 * s ^ 4 * frobΘ / Real.sqrt n) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hn_pos.le]
      have hd2 : d⁻¹ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hd_le_s 2
      have hc34 : c ^ 3 ≤ c ^ 4 := pow_le_pow_right₀ hc1 (by norm_num)
      calc (48 * M₄ * B ^ 8 * c ^ 3 * s ^ 6 / (n : ℝ)) * (2 * M₄ * (frobΘ ^ 2 / d ^ 2))
          = 96 * M₄ ^ 2 * B ^ 8 * c ^ 3 * (s ^ 6 * d⁻¹ ^ 2) * frobΘ ^ 2 / (n : ℝ) := by
            field_simp [hn_pos.ne', hd_pos.ne']; ring
        _ ≤ 100 * M₄ ^ 2 * B ^ 8 * c ^ 4 * (s ^ 6 * s ^ 2) * frobΘ ^ 2 / (n : ℝ) := by
            gcongr; norm_num
        _ = (10 * M₄ * B ^ 4 * c ^ 2 * s ^ 4 * frobΘ) ^ 2 / (n : ℝ) := by ring
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, hprod⟩).trans (by gcongr)
  have hN4 : ‖∫ ω, T4 ω ∂P‖ ≤ 48 * M₄ * B ^ 7 * c ^ 4 * s ^ 7 * frobΘ / Real.sqrt n := by
    have h1 : ‖∫ ω, T4 ω ∂P‖ ≤ B ^ 3 * (Real.sqrt p * s * frobΘ) * ∫ ω, ‖Δj ω‖ ^ 2 ∂P :=
      (norm_integral_le_integral_norm _).trans <|
        (integral_mono hT4_int.norm (hΔ2_int.const_mul _) hpt4).trans_eq (integral_const_mul _ _)
    have hsq : Real.sqrt p / (n : ℝ) = Real.sqrt ((p : ℝ) / (n : ℝ)) / Real.sqrt n := by
      rw [Real.sqrt_div (Nat.cast_nonneg p), div_div, Real.mul_self_sqrt hn_pos.le]
    refine h1.trans ?_
    calc B ^ 3 * (Real.sqrt p * s * frobΘ) * ∫ ω, ‖Δj ω‖ ^ 2 ∂P
        ≤ B ^ 3 * (Real.sqrt p * s * frobΘ) * (48 * M₄ * B ^ 4 * c ^ 3 * s ^ 6 / (n : ℝ)) := by
          gcongr
      _ = 48 * M₄ * B ^ 7 * c ^ 3 * s ^ 7 * frobΘ * (Real.sqrt p / (n : ℝ)) := by ring
      _ = 48 * M₄ * B ^ 7 * (c ^ 3 * Real.sqrt ((p : ℝ) / (n : ℝ))) * s ^ 7 * frobΘ /
            Real.sqrt n := by rw [hsq]; ring
      _ ≤ 48 * M₄ * B ^ 7 * (c ^ 3 * c) * s ^ 7 * frobΘ / Real.sqrt n := by gcongr
      _ = 48 * M₄ * B ^ 7 * c ^ 4 * s ^ 7 * frobΘ / Real.sqrt n := by ring
  have hN67 := isotropic_col_bias_t67_bound hp hn hW Θ hζ j
  rw [show (∫ ω, (bn * (Θ * isotropicSampleResolvent (W ω) ζ).trace - βj ω * Qj ω) ∂P) =
      ∫ ω, (bn * (Θ * R ω).trace - βj ω * Qj ω) ∂P from rfl, hsplit_eq]
  have htri : ∀ x1 x3 x4 x6 x7a x7b : ℂ, ‖x1 + x3 + x4 + x6 + x7a + x7b‖ ≤
      ‖x1‖ + ‖x3‖ + ‖x4‖ + (‖x6‖ + ‖x7a‖ + ‖x7b‖) := fun x1 x3 x4 x6 x7a x7b ↦ by
    have := norm_add_le (x1 + x3 + x4 + x6 + x7a) x7b
    have := norm_add_le (x1 + x3 + x4 + x6) x7a; have := norm_add_le (x1 + x3 + x4) x6
    have := norm_add_le (x1 + x3) x4; have := norm_add_le x1 x3; linarith
  exact (htri _ _ _ _ _ _).trans <|
    (add_le_add (add_le_add (add_le_add hN1 hN3) hN4) hN67).trans_eq (by ring)

/-- Second-order trace-bias bound against the finite-sample deterministic scalar `dn = (bn - ζ)⁻¹`.
-/
private theorem isotropic_trace_bias_dn_bound {p n : ℕ} (hp : 0 < p) (hn : 0 < n) {K M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (Θ : Matrix (Fin p) (Fin p) ℂ) {ζ : ℂ} (hζ : ζ ∈ slitRight) :
    let s := 1 + (slitDist ζ)⁻¹; let B := betaBound ζ; let c := 1 + (p : ℝ) / (n : ℝ)
    let frobΘ : ℝ := by open scoped Matrix.Norms.Frobenius in exact ‖Θ‖
    let γ : ℂ := ((n : ℂ)⁻¹) * ∫ ω, (isotropicSampleResolvent (W ω) ζ).trace ∂P
    let dn : ℂ := ((1 + γ)⁻¹ - ζ)⁻¹
    ‖∫ ω, (Θ * (isotropicSampleResolvent (W ω) ζ - dn • 1)).trace ∂P‖ ≤
      80 * M₄ * B ^ 7 * c ^ 4 * s ^ 8 * frobΘ / Real.sqrt n := by
  intro s B c frobΘ γ dn; set d := slitDist ζ; set bn : ℂ := (1 + γ)⁻¹
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : 0 < d := slitDist_pos hζ
  have hd_le_s : d⁻¹ ≤ s := by dsimp only [s]; linarith
  obtain ⟨hqγ, _, _, hdn_bd, _⟩ := isotropic_gamma_spec hn hW hζ
  have hbn_sub : d ≤ ‖bn - ζ‖ := (isPSDResQuad_inv_one_add_spec hζ hqγ).2.2
  have hbn_sub_ne : bn - ζ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hbn_sub; linarith
  let R := fun ω ↦ isotropicSampleResolvent (W ω) ζ
  let Rj := fun j ω ↦ isotropicSampleResolvent (zeroColP (W ω) j) ζ
  let wv : Fin n → Ω → Fin p → ℂ := fun j ω i ↦ (W ω i j : ℂ)
  let βj : Fin n → Ω → ℂ := fun j ω ↦ (1 + ((n : ℂ)⁻¹) * (star (wv j ω) ⬝ᵥ (Rj j ω *ᵥ wv j ω)))⁻¹
  let Qj : Fin n → Ω → ℂ := fun j ω ↦ star (wv j ω) ⬝ᵥ ((Rj j ω * Θ) *ᵥ wv j ω)
  let F : Fin n → Ω → ℂ := fun j ω ↦ bn * (Θ * R ω).trace - βj j ω * Qj j ω
  have hpw_sum : ∀ ω, (Θ * (R ω - dn • 1)).trace = dn * ((n : ℂ)⁻¹) * ∑ j : Fin n, F j ω := by
    intro ω
    set S : Matrix (Fin p) (Fin p) ℂ := ofRealMat (Matrix.sampleCovariance (W ω))
    have hunit : IsUnit (S - ζ • 1) :=
      (notMem_spectrum_and_isUnit_of_posSemidef_slitRight
        (posSemidef_ofRealMat (Matrix.posSemidef_sampleCovariance (W ω))) hζ).2
    have hSR_id : (S - ζ • 1) * R ω = 1 := by
      dsimp only [R]; rw [isotropicSampleResolvent_def]
      exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    have hR_sub : R ω - dn • 1 = dn • (bn • R ω - S * R ω) := by
      have hdn1 : dn * (bn - ζ) = 1 := inv_mul_cancel₀ hbn_sub_ne
      calc R ω - dn • 1
          = (dn * (bn - ζ)) • R ω - dn • ((S - ζ • 1) * R ω) := by rw [hdn1, one_smul, hSR_id]
        _ = dn • ((bn - ζ) • R ω - (S - ζ • 1) * R ω) := by rw [smul_sub, mul_smul]
        _ = dn • (bn • R ω - S * R ω) := by
            congr 1; rw [sub_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]; abel
    have htr_SR : (Θ * (S * R ω)).trace = ((n : ℂ)⁻¹) * ∑ j : Fin n, βj j ω * Qj j ω := by
      rw [sampleCovariance_mul_isotropicSampleResolvent_eq_sum (W ω) hζ, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum, smul_eq_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_vecMulVec,
        Matrix.trace_vecMulVec, dotProduct_comm (Θ *ᵥ wv j ω) (star (wv j ω) ᵥ* Rj j ω),
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    have htr_sum_const : bn * (Θ * R ω).trace =
        ((n : ℂ)⁻¹) * ∑ _j : Fin n, bn * (Θ * R ω).trace := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn0]
    rw [hR_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htr_SR, htr_sum_const, ← mul_sub,
      ← Finset.sum_sub_distrib, mul_assoc]
  have hF_int : ∀ j, Integrable (F j) P := fun j ↦ by
    open scoped Matrix.Norms.L2Operator in
    have hRj_m := (measurable_isotropicSampleResolvent (p := p) (n := n) ζ).comp_aemeasurable
      ((measurable_zeroCol j).comp_aemeasurable hW.1.aemeasurable)
    have hQ_m := aemeasurable_quadform_col hW j
      (measurable_matrix_mul'.comp_aemeasurable (hRj_m.prodMk (aemeasurable_const (b := Θ))))
    have hβ_m : AEMeasurable (βj j) P :=
      (aemeasurable_const.add (aemeasurable_const.mul (aemeasurable_quadform_col hW j hRj_m))).inv
    refine ((integrable_trace_mul_isotropicSampleResolvent hW.1.aemeasurable Θ hζ).const_mul bn).sub
      (Integrable.of_bound (hβ_m.mul hQ_m).aestronglyMeasurable
        (B * ((p : ℝ) * K ^ 2 * (d⁻¹ * ‖Θ‖))) (.of_forall fun ω ↦ ?_))
    obtain ⟨_, hβ_bd, _⟩ := isotropicSampleResolvent_eq_leaveOneOut_sub (W ω) j hζ
    have hRj_op : ‖Rj j ω‖ ≤ d⁻¹ := l2_opNorm_isotropicSampleResolvent_le (zeroColP (W ω) j) hζ
    rw [norm_mul]
    exact mul_le_mul hβ_bd
      ((norm_star_dotProduct_mulVec_le_of_bdd (fun i ↦ W ω i j) (fun i ↦ hW.2 ω i j)
        (Rj j ω * Θ)).trans (mul_le_mul_of_nonneg_left
          ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right hRj_op (norm_nonneg Θ)))
          (by positivity))) (norm_nonneg _) (zero_le_one.trans (one_le_betaBound hζ))
  have hint_eq : ∫ ω, (Θ * (R ω - dn • 1)).trace ∂P =
      dn * ((n : ℂ)⁻¹) * ∑ j : Fin n, ∫ ω, F j ω ∂P := by
    simp_rw [hpw_sum]; rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ hF_int j]
  rw [show (∫ ω, (Θ * (isotropicSampleResolvent (W ω) ζ - dn • 1)).trace ∂P) =
      ∫ ω, (Θ * (R ω - dn • 1)).trace ∂P from rfl, hint_eq, norm_mul, norm_mul,
    show ‖((n : ℂ)⁻¹)‖ = (n : ℝ)⁻¹ by simp]
  calc ‖dn‖ * (n : ℝ)⁻¹ * ‖∑ j : Fin n, ∫ ω, F j ω ∂P‖
      ≤ s * (n : ℝ)⁻¹ * ∑ j : Fin n, ‖∫ ω, F j ω ∂P‖ := by
        gcongr
        · exact hdn_bd.trans hd_le_s
        · exact norm_sum_le _ _
    _ ≤ s * (n : ℝ)⁻¹ * ∑ _j : Fin n, (80 * M₄ * B ^ 7 * c ^ 4 * s ^ 7 * frobΘ / Real.sqrt n) := by
        gcongr with j _; exact isotropic_col_bias_bound hp hn hW Θ hζ j
    _ = 80 * M₄ * B ^ 7 * c ^ 4 * s ^ 8 * frobΘ / Real.sqrt n := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_pos.ne']

/-- Explicit continuous pointwise `L¹` constant on `slitRight`, monotone in `(M₄, κ_hi)`. -/
def isotropicPointwiseConst (M₄ κ_hi : ℝ) (ζ : ℂ) : ℝ :=
  83 * (1 + ‖ζ‖) * (1 + M₄) * (betaBound ζ) ^ 7 * (1 + κ_hi) ^ 7 * (1 + (slitDist ζ)⁻¹) ^ 11

/-- Definitional unfolding of `isotropicPointwiseConst`. -/
theorem isotropicPointwiseConst_def (M₄ κ_hi : ℝ) (ζ : ℂ) :
    isotropicPointwiseConst M₄ κ_hi ζ =
      83 * (1 + ‖ζ‖) * (1 + M₄) * (betaBound ζ) ^ 7 * (1 + κ_hi) ^ 7 *
        (1 + (slitDist ζ)⁻¹) ^ 11 := by rfl

/-- Continuity of `isotropicPointwiseConst M₄ κ_hi` on `slitRight`. -/
theorem continuousOn_isotropicPointwiseConst (M₄ κ_hi : ℝ) :
    ContinuousOn (isotropicPointwiseConst M₄ κ_hi) slitRight := by
  unfold isotropicPointwiseConst
  have h1 : ContinuousOn (fun ζ : ℂ ↦ 83 * (1 + ‖ζ‖) * (1 + M₄)) slitRight :=
    ((continuous_const.mul (continuous_const.add continuous_norm)).mul
      continuous_const).continuousOn
  have h2 : ContinuousOn (fun ζ : ℂ ↦ (betaBound ζ) ^ 7) slitRight := continuousOn_betaBound.pow 7
  have h3 : ContinuousOn (fun ζ : ℂ ↦ (1 + (slitDist ζ)⁻¹) ^ 11) slitRight :=
    (continuousOn_const.add (continuous_slitDist.continuousOn.inv₀
      fun ζ hζ ↦ (slitDist_pos hζ).ne')).pow 11
  exact ((h1.mul h2).mul continuousOn_const).mul h3

private theorem isotropic_dn_sub_detScalar_bound {p n : ℕ} (hp : 0 < p) (hn : 0 < n) {K M₄ : ℝ}
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    {ζ : ℂ} (hζ : ζ ∈ slitRight) :
    let s := 1 + (slitDist ζ)⁻¹; let B := betaBound ζ; let c := 1 + (p : ℝ) / (n : ℝ)
    let γ : ℂ := ((n : ℂ)⁻¹) * ∫ ω, (isotropicSampleResolvent (W ω) ζ).trace ∂P
    let dn : ℂ := ((1 + γ)⁻¹ - ζ)⁻¹
    ‖dn - isotropicDetScalar ((p : ℝ) / (n : ℝ)) ζ‖ ≤
      80 * ‖ζ‖ * M₄ * B ^ 7 * c ^ 6 * s ^ 11 / (n : ℝ) := by
  intro s B c γ dn; set d := slitDist ζ; set κn := (p : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : 0 < d := slitDist_pos hζ
  have hM4 : 0 ≤ M₄ := by linarith [one_le_m4_of_bsa hp hn hW]
  have hB1 : 1 ≤ B := one_le_betaBound hζ
  have hB_nn : 0 ≤ B := zero_le_one.trans hB1
  have hs1 : 1 ≤ s := by dsimp only [s]; linarith [inv_pos.mpr hd_pos]
  have hd_le_s : d⁻¹ ≤ s := by dsimp only [s]; linarith
  have hκ_pos : 0 < κn := div_pos (Nat.cast_pos.mpr hp) hn_pos
  have hc1 : 1 ≤ c := by dsimp only [c]; linarith
  have hsqκ_le_c : Real.sqrt κn ≤ c :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by dsimp only [c]; nlinarith [hκ_pos.le]⟩
  obtain ⟨hqγ, _, _, _, hγ_le⟩ := isotropic_gamma_spec hn hW hζ
  have h1_frob : (by open scoped Matrix.Norms.Frobenius in
      exact ‖(1 : Matrix (Fin p) (Fin p) ℂ)‖) = Real.sqrt p := by
    open scoped Matrix.Norms.Frobenius in
    have hsq : ‖(1 : Matrix (Fin p) (Fin p) ℂ)‖ ^ 2 = Real.sqrt p ^ 2 := by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Real.sq_sqrt (Nat.cast_nonneg p)]
      simp [Matrix.one_apply]
    exact le_antisymm (le_of_sq_le_sq hsq.le (Real.sqrt_nonneg _))
      (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
  have hbias_1 := isotropic_trace_bias_dn_bound hp hn hW 1 hζ
  simp only [h1_frob] at hbias_1
  have hres : ‖γ - (κn : ℂ) * dn‖ ≤ 80 * M₄ * B ^ 7 * c ^ 5 * s ^ 8 / (n : ℝ) := by
    have hR_int : Integrable (fun ω ↦ (isotropicSampleResolvent (W ω) ζ).trace) P := by
      simpa [Matrix.one_mul] using
        integrable_trace_mul_isotropicSampleResolvent hW.1.aemeasurable 1 hζ
    have heq : γ - (κn : ℂ) * dn =
        ((n : ℂ)⁻¹) * ∫ ω, (1 * (isotropicSampleResolvent (W ω) ζ - dn • 1)).trace ∂P := by
      have h1 : ∀ ω, (1 * (isotropicSampleResolvent (W ω) ζ - dn • 1)).trace =
          (isotropicSampleResolvent (W ω) ζ).trace - (p : ℂ) * dn := fun ω ↦ by
        rw [Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin, smul_eq_mul, mul_comm]
      simp_rw [h1]
      rw [integral_sub hR_int (integrable_const _), integral_const, probReal_univ, one_smul]
      dsimp only [γ, κn]; push_cast; ring
    rw [heq, norm_mul, norm_inv, Complex.norm_natCast]
    have hsqrt_div : (n : ℝ)⁻¹ * (Real.sqrt p / Real.sqrt n) = Real.sqrt κn / (n : ℝ) := by
      dsimp only [κn]; rw [Real.sqrt_div (Nat.cast_nonneg p)]; ring
    calc (n : ℝ)⁻¹ * ‖∫ ω, (1 * (isotropicSampleResolvent (W ω) ζ - dn • 1)).trace ∂P‖
        ≤ (n : ℝ)⁻¹ * (80 * M₄ * B ^ 7 * c ^ 4 * s ^ 8 * Real.sqrt p / Real.sqrt n) := by gcongr
      _ = 80 * M₄ * B ^ 7 * c ^ 4 * s ^ 8 * ((n : ℝ)⁻¹ * (Real.sqrt p / Real.sqrt n)) := by ring
      _ = 80 * M₄ * B ^ 7 * (c ^ 4 * Real.sqrt κn) * s ^ 8 / (n : ℝ) := by rw [hsqrt_div]; ring
      _ ≤ 80 * M₄ * B ^ 7 * (c ^ 4 * c) * s ^ 8 / (n : ℝ) := by gcongr
      _ = 80 * M₄ * B ^ 7 * c ^ 5 * s ^ 8 / (n : ℝ) := by ring
  have h1γ_le : ‖1 + γ‖ ≤ c * s := by
    have h1 : ‖1 + γ‖ ≤ 1 + κn * d⁻¹ := (norm_add_le 1 γ).trans (by rw [norm_one]; linarith)
    have h2 : 1 + κn * d⁻¹ ≤ s + κn * s :=
      add_le_add hs1 (mul_le_mul_of_nonneg_left hd_le_s hκ_pos.le)
    exact (h1.trans h2).trans_eq (by dsimp only [c, κn]; ring)
  have hd2 : d⁻¹ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hd_le_s 2
  refine (isotropic_fixed_point_stability hκ_pos hζ hqγ).trans ?_
  calc ‖ζ‖ * ‖1 + γ‖ * d⁻¹ ^ 2 * ‖γ - (κn : ℂ) * dn‖
      ≤ ‖ζ‖ * (c * s) * s ^ 2 * (80 * M₄ * B ^ 7 * c ^ 5 * s ^ 8 / (n : ℝ)) := by gcongr
    _ = 80 * ‖ζ‖ * M₄ * B ^ 7 * c ^ 6 * s ^ 11 / (n : ℝ) := by ring

/-- **Pointwise `L¹` deterministic equivalent for bounded standardized arrays on `slitRight`**:
for every `ζ ∈ slitRight`, bounded standardized array `W` (`0 < n`, `p / n ≤ κ_hi`), and
deterministic weight matrix `Θ`,
`∫ ω, ‖(Θ * (isotropicSampleResolvent (W ω) ζ - isotropicDetScalar (p / n) ζ • 1)).trace‖ ∂P ≤
  isotropicPointwiseConst M₄ κ_hi ζ * ‖Θ‖_F / √n`. -/
theorem integral_norm_trace_isotropicSampleResolvent_sub_le {p n : ℕ} (hn : 0 < n)
    {K M₄ κ_hi : ℝ} (hκ_hi : (p : ℝ) / (n : ℝ) ≤ κ_hi)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} (hW : IsBoundedStandardizedArray W P K M₄)
    (Θ : Matrix (Fin p) (Fin p) ℂ) {ζ : ℂ} (hζ : ζ ∈ slitRight) :
    ∫ ω, ‖(Θ * (isotropicSampleResolvent (W ω) ζ -
        isotropicDetScalar ((p : ℝ) / (n : ℝ)) ζ • 1)).trace‖ ∂P ≤
      isotropicPointwiseConst M₄ κ_hi ζ *
        (by open scoped Matrix.Norms.Frobenius in exact ‖Θ‖) / Real.sqrt n := by
  by_cases hp0 : p = 0
  · subst hp0
    open scoped Matrix.Norms.Frobenius in
    have hΘ0 : ‖Θ‖ = 0 := sq_eq_zero_iff.mp (by rw [Matrix.frobenius_norm_sq_eq_sum_normSq]; simp)
    simp [Matrix.trace_eq_zero_of_isEmpty, hΘ0]
  have hp : 0 < p := Nat.pos_of_ne_zero hp0
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_pos : 0 < slitDist ζ := slitDist_pos hζ
  have hM4_1 : 1 ≤ M₄ := one_le_m4_of_bsa hp hn hW
  have hM4 : 0 ≤ M₄ := by linarith
  have hB1 : 1 ≤ betaBound ζ := one_le_betaBound hζ
  set d := slitDist ζ; set s := 1 + d⁻¹; set B := betaBound ζ; set κn := (p : ℝ) / (n : ℝ)
  set c := 1 + κn; set frobΘ : ℝ := by open scoped Matrix.Norms.Frobenius in exact ‖Θ‖
  set γ : ℂ := ((n : ℂ)⁻¹) * ∫ ω, (isotropicSampleResolvent (W ω) ζ).trace ∂P
  set dn : ℂ := ((1 + γ)⁻¹ - ζ)⁻¹; set D : ℂ := isotropicDetScalar κn ζ
  have hs1 : 1 ≤ s := by dsimp only [s]; linarith [inv_pos.mpr hd_pos]
  have hκ_pos : 0 < κn := div_pos (Nat.cast_pos.mpr hp) hn_pos
  have hc1 : 1 ≤ c := by dsimp only [c]; linarith
  have hsqκ_le_c : Real.sqrt κn ≤ c :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by dsimp only [c]; nlinarith [hκ_pos.le]⟩
  have hfrobΘ_nn : 0 ≤ frobΘ := by open scoped Matrix.Norms.Frobenius in exact norm_nonneg Θ
  have hbias_Θ := isotropic_trace_bias_dn_bound hp hn hW Θ hζ
  have hdn_D := isotropic_dn_sub_detScalar_bound hp hn hW hζ
  have hsq_id : Real.sqrt p / (n : ℝ) = Real.sqrt κn / Real.sqrt n := by
    dsimp only [κn]; rw [Real.sqrt_div (Nat.cast_nonneg p), div_div, Real.mul_self_sqrt hn_pos.le]
  have htrΘ_le : ‖Θ.trace‖ ≤ Real.sqrt p * frobΘ := by
    open scoped Matrix.Norms.L2Operator in
    have h1 := norm_trace_mul_le_sqrt_card_mul Θ (1 : Matrix (Fin p) (Fin p) ℂ)
    rw [Matrix.mul_one] at h1
    exact h1.trans (by
      calc Real.sqrt p * ‖(1 : Matrix (Fin p) (Fin p) ℂ)‖ * frobΘ
          ≤ Real.sqrt p * 1 * frobΘ := by gcongr; exact Matrix.l2_opNorm_one_le
        _ = Real.sqrt p * frobΘ := by rw [mul_one])
  have hΘR_int := integrable_trace_mul_isotropicSampleResolvent hW.1.aemeasurable Θ hζ
  have hbias_D : ‖∫ ω, (Θ * (isotropicSampleResolvent (W ω) ζ - D • 1)).trace ∂P‖ ≤
      80 * (1 + ‖ζ‖) * M₄ * B ^ 7 * c ^ 7 * s ^ 11 * frobΘ / Real.sqrt n := by
    have hsplit : ∫ ω, (Θ * (isotropicSampleResolvent (W ω) ζ - D • 1)).trace ∂P =
        (∫ ω, (Θ * (isotropicSampleResolvent (W ω) ζ - dn • 1)).trace ∂P) +
        (dn - D) * Θ.trace := by
      have h1 : ∀ ω, (Θ * (isotropicSampleResolvent (W ω) ζ - D • 1)).trace =
          (Θ * (isotropicSampleResolvent (W ω) ζ - dn • 1)).trace + (dn - D) * Θ.trace := fun ω ↦ by
        simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_smul, smul_eq_mul]; ring
      have hdn_int :
          Integrable (fun ω ↦ (Θ * (isotropicSampleResolvent (W ω) ζ - dn • 1)).trace) P := by
        have h2 : ∀ ω, (Θ * (isotropicSampleResolvent (W ω) ζ - dn • 1)).trace =
            (Θ * isotropicSampleResolvent (W ω) ζ).trace - dn * Θ.trace := fun ω ↦ by
          simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
            Matrix.trace_smul, smul_eq_mul]
        simp_rw [h2]; exact hΘR_int.sub (integrable_const _)
      simp_rw [h1]
      rw [integral_add hdn_int (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [hsplit]; refine (norm_add_le _ _).trans ?_; rw [norm_mul]
    have h2nd : ‖dn - D‖ * ‖Θ.trace‖ ≤
        80 * ‖ζ‖ * M₄ * B ^ 7 * c ^ 7 * s ^ 11 * frobΘ / Real.sqrt n := by
      calc ‖dn - D‖ * ‖Θ.trace‖
          ≤ (80 * ‖ζ‖ * M₄ * B ^ 7 * c ^ 6 * s ^ 11 / (n : ℝ)) * (Real.sqrt p * frobΘ) :=
            mul_le_mul hdn_D htrΘ_le (norm_nonneg _) (by positivity)
        _ = 80 * ‖ζ‖ * M₄ * B ^ 7 * c ^ 6 * s ^ 11 * frobΘ * (Real.sqrt p / (n : ℝ)) := by ring
        _ = 80 * ‖ζ‖ * M₄ * B ^ 7 * (c ^ 6 * Real.sqrt κn) * s ^ 11 * frobΘ / Real.sqrt n := by
            rw [hsq_id]; ring
        _ ≤ 80 * ‖ζ‖ * M₄ * B ^ 7 * (c ^ 6 * c) * s ^ 11 * frobΘ / Real.sqrt n := by gcongr
        _ = 80 * ‖ζ‖ * M₄ * B ^ 7 * c ^ 7 * s ^ 11 * frobΘ / Real.sqrt n := by ring
    have hc47 : c ^ 4 ≤ c ^ 7 := pow_le_pow_right₀ hc1 (by norm_num)
    have hs811 : s ^ 8 ≤ s ^ 11 := pow_le_pow_right₀ hs1 (by norm_num)
    have h1st : 80 * M₄ * B ^ 7 * c ^ 4 * s ^ 8 * frobΘ / Real.sqrt n ≤
        80 * M₄ * B ^ 7 * c ^ 7 * s ^ 11 * frobΘ / Real.sqrt n := by gcongr
    exact (add_le_add (hbias_Θ.trans h1st) h2nd).trans_eq (by ring)
  have hΘR_L2 := memLp_trace_mul_isotropicSampleResolvent_sub hW.1.aemeasurable Θ hζ
    (∫ ω', (Θ * isotropicSampleResolvent (W ω') ζ).trace ∂P)
  have hvar_L1 : ∫ ω, ‖(Θ * isotropicSampleResolvent (W ω) ζ).trace -
        ∫ ω', (Θ * isotropicSampleResolvent (W ω') ζ).trace ∂P‖ ∂P ≤
      3 * M₄ * B ^ 2 * c * s ^ 3 * frobΘ / Real.sqrt n := by
    refine (integral_norm_le_sqrt_integral_sq hΘR_L2).trans
      ((Real.sqrt_le_sqrt (isotropic_variance_simplified hp hn hW Θ hζ)).trans ?_)
    rw [Real.sqrt_div (by positivity)]
    refine div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
      (Real.sqrt_nonneg _)
    have hM42 : M₄ ≤ M₄ ^ 2 := le_self_pow₀ hM4_1 (by norm_num)
    calc 8 * M₄ * B ^ 4 * c ^ 2 * s ^ 6 * frobΘ ^ 2
        ≤ 9 * M₄ ^ 2 * B ^ 4 * c ^ 2 * s ^ 6 * frobΘ ^ 2 := by gcongr; norm_num
      _ = (3 * M₄ * B ^ 2 * c * s ^ 3 * frobΘ) ^ 2 := by ring
  have hD_int : Integrable (fun ω ↦ (Θ * (isotropicSampleResolvent (W ω) ζ - D • 1)).trace) P := by
    have hrew : ∀ ω, (Θ * (isotropicSampleResolvent (W ω) ζ - D • 1)).trace =
        (Θ * isotropicSampleResolvent (W ω) ζ).trace - D * Θ.trace := fun ω ↦ by
      simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul]
    simp_rw [hrew]; exact hΘR_int.sub (integrable_const _)
  have hpt_tri : ∀ ω, ‖(Θ * (isotropicSampleResolvent (W ω) ζ - D • 1)).trace‖ ≤
      ‖(Θ * isotropicSampleResolvent (W ω) ζ).trace -
        ∫ ω', (Θ * isotropicSampleResolvent (W ω') ζ).trace ∂P‖ +
      ‖∫ ω', (Θ * (isotropicSampleResolvent (W ω') ζ - D • 1)).trace ∂P‖ := fun ω ↦ by
    have hmean_eq : ∫ ω', (Θ * (isotropicSampleResolvent (W ω') ζ - D • 1)).trace ∂P =
        (∫ ω', (Θ * isotropicSampleResolvent (W ω') ζ).trace ∂P) - D * Θ.trace := by
      have hrew : ∀ ω', (Θ * (isotropicSampleResolvent (W ω') ζ - D • 1)).trace =
          (Θ * isotropicSampleResolvent (W ω') ζ).trace - D * Θ.trace := fun ω' ↦ by
        simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
          Matrix.trace_smul, smul_eq_mul]
      simp_rw [hrew]
      rw [integral_sub hΘR_int (integrable_const _), integral_const, probReal_univ, one_smul]
    have hsplit : (Θ * (isotropicSampleResolvent (W ω) ζ - D • 1)).trace =
        ((Θ * isotropicSampleResolvent (W ω) ζ).trace -
          ∫ ω', (Θ * isotropicSampleResolvent (W ω') ζ).trace ∂P) +
        ∫ ω', (Θ * (isotropicSampleResolvent (W ω') ζ - D • 1)).trace ∂P := by
      rw [hmean_eq, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, smul_eq_mul]; ring
    rw [hsplit]; exact norm_add_le _ _
  have hvar_mono : 3 * M₄ * B ^ 2 * c * s ^ 3 * frobΘ / Real.sqrt n ≤
      3 * (1 + ‖ζ‖) * M₄ * B ^ 7 * c ^ 7 * s ^ 11 * frobΘ / Real.sqrt n := by
    have h1z : (1 : ℝ) ≤ 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
    have hB27 : B ^ 2 ≤ B ^ 7 := pow_le_pow_right₀ hB1 (by norm_num)
    have hc17 : c ≤ c ^ 7 := le_self_pow₀ hc1 (by norm_num)
    have hs311 : s ^ 3 ≤ s ^ 11 := pow_le_pow_right₀ hs1 (by norm_num)
    calc 3 * M₄ * B ^ 2 * c * s ^ 3 * frobΘ / Real.sqrt n
        = 3 * 1 * M₄ * B ^ 2 * c * s ^ 3 * frobΘ / Real.sqrt n := by ring
      _ ≤ 3 * (1 + ‖ζ‖) * M₄ * B ^ 7 * c ^ 7 * s ^ 11 * frobΘ / Real.sqrt n := by gcongr
  calc ∫ ω, ‖(Θ * (isotropicSampleResolvent (W ω) ζ - D • 1)).trace‖ ∂P
      ≤ ∫ ω, (‖(Θ * isotropicSampleResolvent (W ω) ζ).trace -
            ∫ ω', (Θ * isotropicSampleResolvent (W ω') ζ).trace ∂P‖ +
          ‖∫ ω', (Θ * (isotropicSampleResolvent (W ω') ζ - D • 1)).trace ∂P‖) ∂P :=
        integral_mono hD_int.norm ((hΘR_L2.integrable one_le_two).norm.add (integrable_const _))
          hpt_tri
    _ = (∫ ω, ‖(Θ * isotropicSampleResolvent (W ω) ζ).trace -
            ∫ ω', (Θ * isotropicSampleResolvent (W ω') ζ).trace ∂P‖ ∂P) +
        ‖∫ ω', (Θ * (isotropicSampleResolvent (W ω') ζ - D • 1)).trace ∂P‖ := by
        rw [integral_add (hΘR_L2.integrable one_le_two).norm (integrable_const _), integral_const,
          probReal_univ, one_smul]
    _ ≤ 3 * (1 + ‖ζ‖) * M₄ * B ^ 7 * c ^ 7 * s ^ 11 * frobΘ / Real.sqrt n +
        80 * (1 + ‖ζ‖) * M₄ * B ^ 7 * c ^ 7 * s ^ 11 * frobΘ / Real.sqrt n :=
        add_le_add (hvar_L1.trans hvar_mono) hbias_D
    _ = 83 * (1 + ‖ζ‖) * M₄ * B ^ 7 * c ^ 7 * s ^ 11 * frobΘ / Real.sqrt n := by ring
    _ ≤ isotropicPointwiseConst M₄ κ_hi ζ * frobΘ / Real.sqrt n := by
        unfold isotropicPointwiseConst
        have hM4_le : M₄ ≤ 1 + M₄ := by linarith
        have hc_le : c ≤ 1 + κ_hi := by dsimp only [c, κn]; linarith [hκ_hi]
        gcongr

end PointwiseL1Bound

end ProbabilityTheory
