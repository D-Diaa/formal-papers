module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.HalfSpaceTools

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Boundary-Layer Calculus: Divergence Elimination and Curl-Free Criterion

Provides the divergence-elimination and curl-free operator lemmas on `halfSpace3`:
1. `blDir`, `blCoef`, and their Mihlin bounds `exists_mihlin_blDir`, `exists_mihlin_blCoef`.
2. `blOp3_div_elim_weakDeriv` (Master Lemma 3): weak derivatives of
   $\sum_{m=0}^2 \mathrm{blOp3}(d_m M)(U_m - G_m)$ eliminate the divergence potential $G$ when
   `HasDivWithZeroNormalTraceOnHalfSpace G (divOfGrad DU)`.
3. `blOp3_curlFree_of_symbols` (Master Lemma 4): curl-free criterion for boundary-layer pressure
   gradients.
-/

public section

noncomputable section

namespace TauCeti.PDE

open _root_.MeasureTheory Metric Set Filter TopologicalSpace ContinuousLinearMap
open PaperLib.Analysis.StokesOseenExterior.TruncatedStokes
open scoped ContDiff Distributions ENNReal NNReal Topology InnerProductSpace SchwartzMap
open scoped FourierTransform

private lemma q_conj_gt_one_hc {q : ℝ} (hq : 1 < q) : 1 < q / (q - 1) := by
  have h1 : 0 < q - 1 := by linarith
  rw [one_lt_div h1]; linarith

private lemma blTau_neg_hc (k : Fin 2) (ξ' : Euc2) : blTau k (-ξ') = -blTau k ξ' := by
  rw [blTau_apply, blTau_apply]; simp

private lemma blA_neg_hc (ξ' : Euc2) : blA (-ξ') = blA ξ' := by
  rw [blA_apply, blA_apply, norm_neg]

private lemma norm_exp_two_pi_I_inner_hc (x' ξ' : Euc2) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I * (⟪x', ξ'⟫_ℝ : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  rw [hre, Real.exp_zero]

private lemma blTest_transpose_zero_hc (ψ : 𝓓(halfProdOpen Euc2, ℂ)) (z : ℝ × Euc2) :
    blTest (blTranspose (fun _ _ _ ↦ (0 : ℂ))) ψ z = 0 := by
  rw [blTest_apply]
  simp [blTranspose_apply]

/-! ### Section 1: Direction Symbols & Master Lemma 3 (Divergence Elimination) -/

section MasterLemma3

/-- Direction multipliers $d_0 = \tau_0/A$, $d_1 = \tau_1/A$, $d_2 = 1$. -/
@[expose] def blDir (m : Fin 3) (ξ' : Euc2) : ℂ :=
  match m with
  | ⟨0, _⟩ => blTau 0 ξ' / blA ξ'
  | ⟨1, _⟩ => blTau 1 ξ' / blA ξ'
  | ⟨2, _⟩ => 1

/-- Boundary-layer gradient coefficients $c_0 = \tau_0/A$, $c_1 = \tau_1/A$, $c_2 = -1$. -/
@[expose] def blCoef (k : Fin 3) (ξ' : Euc2) : ℂ :=
  match k with
  | ⟨0, _⟩ => blTau 0 ξ' / blA ξ'
  | ⟨1, _⟩ => blTau 1 ξ' / blA ξ'
  | ⟨2, _⟩ => -1

@[simp] lemma blDir_zero (ξ' : Euc2) : blDir 0 ξ' = blTau 0 ξ' / blA ξ' := rfl

@[simp] lemma blDir_one (ξ' : Euc2) : blDir 1 ξ' = blTau 1 ξ' / blA ξ' := rfl

@[simp] lemma blDir_two (ξ' : Euc2) : blDir 2 ξ' = 1 := rfl

@[simp] lemma blCoef_zero (ξ' : Euc2) : blCoef 0 ξ' = blTau 0 ξ' / blA ξ' := rfl

@[simp] lemma blCoef_one (ξ' : Euc2) : blCoef 1 ξ' = blTau 1 ξ' / blA ξ' := rfl

@[simp] lemma blCoef_two (ξ' : Euc2) : blCoef 2 ξ' = -1 := rfl

lemma blDir_neg_tang (k : Fin 2) (ξ' : Euc2) :
    blDir k.castSucc (-ξ') = -blDir k.castSucc ξ' := by
  fin_cases k <;> simp [blTau_neg_hc, blA_neg_hc, neg_div]

lemma blCoef_neg_tang (k : Fin 2) (ξ' : Euc2) :
    blCoef k.castSucc (-ξ') = -blCoef k.castSucc ξ' := by
  fin_cases k <;> simp [blTau_neg_hc, blA_neg_hc, neg_div]

lemma exists_mihlin_blDir : ∃ C : ℝ≥0, ∀ m : Fin 3, IsOrder2MihlinEuclid2 (blDir m) C := by
  obtain ⟨C₀, hC₀⟩ := exists_mihlin_blTau_div_blA
  refine ⟨max C₀ 1, fun m ↦ ?_⟩
  fin_cases m
  · exact (hC₀ 0).mono (le_max_left _ _)
  · exact (hC₀ 1).mono (le_max_left _ _)
  · exact (isOrder2MihlinEuclid2_const 1).mono (by simp)

lemma exists_mihlin_blCoef : ∃ C : ℝ≥0, ∀ k : Fin 3, IsOrder2MihlinEuclid2 (blCoef k) C := by
  obtain ⟨C₀, hC₀⟩ := exists_mihlin_blTau_div_blA
  refine ⟨max C₀ 1, fun k ↦ ?_⟩
  fin_cases k
  · exact (hC₀ 0).mono (le_max_left _ _)
  · exact (hC₀ 1).mono (le_max_left _ _)
  · exact (isOrder2MihlinEuclid2_const (-1)).mono (by simp)

private lemma hasWeakGradScalarOn_testOfReal3 {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn halfSpace3 φ) :
    HasWeakGradScalarOn halfSpace3 (fun x ↦ testOfReal3 hφ (half3ToProd x))
      (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (partialDerivReal k φ x : ℂ)) := by
  intro k
  have hmem_u : MemLp (fun x ↦ testOfReal3 hφ (half3ToProd x)) (pQ3 2) μHs3 := by
    have heq : (fun x ↦ testOfReal3 hφ (half3ToProd x)) = fun x ↦ (φ x : ℂ) :=
      funext fun x ↦ by rw [testOfReal3_apply, prodToHalf3_half3ToProd]
    rw [heq]
    exact ((Complex.ofRealCLM.continuous.comp hφ.2.1.continuous).memLp_of_hasCompactSupport
      (hφ.1.comp_left Complex.ofReal_zero)).restrict halfSpace3
  have hmem_w : MemLp (fun x ↦ (partialDerivReal k φ x : ℂ)) (pQ3 2) μHs3 :=
    ((Complex.ofRealCLM.continuous.comp
      (hφ.partialDerivReal k).2.1.continuous).memLp_of_hasCompactSupport
        ((hφ.partialDerivReal k).1.comp_left Complex.ofReal_zero)).restrict halfSpace3
  refine hasComplexWeakDeriv_of_setIntegral_bt (q := 2) (by norm_num) hmem_u hmem_w fun ψ hψ ↦ ?_
  have heq : (fun x ↦ testOfReal3 hφ (half3ToProd x) * (partialDerivReal k ψ x : ℂ)) =
      fun x ↦ ((φ x * partialDerivReal k ψ x : ℝ) : ℂ) :=
    funext fun x ↦ by rw [testOfReal3_apply, prodToHalf3_half3ToProd, Complex.ofReal_mul]
  have heq2 : (fun x ↦ (partialDerivReal k φ x : ℂ) * (ψ x : ℂ)) =
      fun x ↦ ((partialDerivReal k φ x * ψ x : ℝ) : ℂ) :=
    funext fun x ↦ by rw [Complex.ofReal_mul]
  have hI (g : Euclid3 → ℝ) :
      ∫ x in halfSpace3, (g x : ℂ) = ((∫ x in halfSpace3, g x : ℝ) : ℂ) := by
    simpa using integral_ofReal (𝕜 := ℂ) (f := g) (μ := μHs3)
  rw [heq, heq2, hI, hI]
  have hreal : ∫ x in halfSpace3, φ x * partialDerivReal k ψ x =
      -∫ x in halfSpace3, partialDerivReal k φ x * ψ x := by
    have h1 := hasMultiIndexWeakDeriv_of_contDiff (Ω := halfSpace3) (unitMultiIndex k) hφ.2.1
    have h2 := h1.2.2 ψ hψ
    rw [multiIndexPartialDeriv_unitMultiIndex, multiIndexPartialDeriv_unitMultiIndex,
      multiIndexAbs_unitMultiIndex, pow_one] at h2
    linarith
  rw [hreal, Complex.ofReal_neg]

private lemma blTest_congr_of_fourier_eq {m₁ m₂ : ℝ → ℝ → Euc2 → ℂ}
    {ψ₁ ψ₂ : 𝓓(halfProdOpen Euc2, ℂ)} {z : ℝ × Euc2}
    (h : ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      m₁ z.1 y ξ' * 𝓕 (sliceTest ψ₁ y) ξ' = m₂ z.1 y ξ' * 𝓕 (sliceTest ψ₂ y) ξ') :
    blTest m₁ ψ₁ z = blTest m₂ ψ₂ z := by
  rw [blTest_apply, blTest_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
  rw [mul_assoc, h y hy ξ' hξ', ← mul_assoc]

private lemma blTest_add_two_of_fourier_eq {m m₁ m₂ : ℝ → ℝ → Euc2 → ℂ} {A₁ A₂ : ℝ≥0}
    (hm₁ : IsHardyMihlinSymbol m₁ A₁) (hm₂ : IsHardyMihlinSymbol m₂ A₂)
    {ψ ψ₁ ψ₂ : 𝓓(halfProdOpen Euc2, ℂ)} {z : ℝ × Euc2} (hz : 0 < z.1)
    (h : ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      m z.1 y ξ' * 𝓕 (sliceTest ψ y) ξ' =
        m₁ z.1 y ξ' * 𝓕 (sliceTest ψ₁ y) ξ' + m₂ z.1 y ξ' * 𝓕 (sliceTest ψ₂ y) ξ') :
    blTest m ψ z = blTest m₁ ψ₁ z + blTest m₂ ψ₂ z := by
  have hint_slice : ∀ {n : ℝ → ℝ → Euc2 → ℂ} {B : ℝ≥0}, IsHardyMihlinSymbol n B →
      ∀ (χ : 𝓓(halfProdOpen Euc2, ℂ)) (y : ℝ), 0 < y →
      Integrable (fun ξ' : Euc2 ↦
        Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
          n z.1 y ξ' * 𝓕 (sliceTest χ y) ξ') volume := fun {n} {B} hn χ y hy ↦ by
    obtain ⟨_, _, Cχ, _, _, hCχ0, _, _, hdec⟩ := sliceTest_fourier_decay 2 χ
    refine ((integrable_inv_one_add_norm_sq_pow (V := Euc2) (m := 2)
      (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul
      ((B : ℝ) / (z.1 + y) * Cχ)).mono' ?_ ?_
    · have hS : ∀ᵐ ξ' : Euc2 ∂volume, ξ' ∈ ({0}ᶜ : Set Euc2) := Measure.ae_ne volume 0
      rw [← Measure.restrict_eq_self_of_ae_mem hS]
      have hn_c : ContinuousOn (fun ξ' : Euc2 ↦ n z.1 y ξ') ({0}ᶜ : Set Euc2) :=
        hn.2.2.comp ((continuousOn_const.prodMk continuousOn_const).prodMk continuousOn_id)
          fun ξ' hξ' ↦ ⟨⟨hz, hy⟩, hξ'⟩
      have hexp_c : Continuous (fun ξ' : Euc2 ↦
          Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ))) := by fun_prop
      exact ((hexp_c.continuousOn.mul hn_c).mul
        ((continuous_fourier_sliceTest χ).comp
          (continuous_const.prodMk continuous_id)).continuousOn).aestronglyMeasurable
            isOpen_compl_singleton.measurableSet
    · filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
      rw [norm_mul, norm_mul, norm_exp_two_pi_I_inner_hc, one_mul]
      have hn0 : ‖n z.1 y ξ'‖ ≤ (B : ℝ) / (z.1 + y) := by
        simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
          hn.2.1 z.1 hz y hy 0 (by omega) ξ' hξ'
      calc ‖n z.1 y ξ'‖ * ‖𝓕 (sliceTest χ y) ξ'‖
          ≤ ((B : ℝ) / (z.1 + y)) * (Cχ / (1 + ‖ξ'‖ ^ 2) ^ 2) :=
            mul_le_mul hn0 (hdec y ξ') (norm_nonneg _) (by positivity)
        _ = ((B : ℝ) / (z.1 + y) * Cχ) * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹ := by ring
  have hint_y : ∀ {n : ℝ → ℝ → Euc2 → ℂ} {B : ℝ≥0}, IsHardyMihlinSymbol n B →
      ∀ χ : 𝓓(halfProdOpen Euc2, ℂ),
      IntegrableOn (fun y : ℝ ↦ ∫ ξ' : Euc2,
        Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
          n z.1 y ξ' * 𝓕 (sliceTest χ y) ξ') (Ioi (0 : ℝ)) volume := fun {n} {B} hn χ ↦ by
    obtain ⟨δ, R, Cχ, hδ, hδR, hCχ0, _, hzero, hdec⟩ := sliceTest_fourier_decay 2 χ
    let I2 : ℝ := ∫ ξ' : Euc2, ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹
    refine ((integrableOn_const (C := (B : ℝ) / z.1 * Cχ * I2)
      (hs := (measure_Icc_lt_top (a := δ) (b := R)).ne)).integrable_indicator
        measurableSet_Icc).integrableOn.mono' ?_ ?_
    · have h_ind : ∀ y : ℝ, y ∉ Icc δ R → (∫ ξ' : Euc2,
          Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
            n z.1 y ξ' * 𝓕 (sliceTest χ y) ξ') = 0 := fun y hy ↦ by
        simp [hzero y hy]
      have hS : ∀ᵐ p ∂((volume.restrict (Icc δ R)).prod (volume : Measure Euc2)),
          p ∈ Icc δ R ×ˢ ({0}ᶜ : Set Euc2) :=
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
          (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume 0))
      have hmeas_prod : AEStronglyMeasurable (Function.uncurry fun (y : ℝ) (ξ' : Euc2) ↦
          Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
            n z.1 y ξ' * 𝓕 (sliceTest χ y) ξ')
          ((volume.restrict (Icc δ R)).prod (volume : Measure Euc2)) := by
        rw [← Measure.restrict_eq_self_of_ae_mem hS]
        have hn_c : ContinuousOn (fun p : ℝ × Euc2 ↦ n z.1 p.1 p.2)
            (Icc δ R ×ˢ ({0}ᶜ : Set Euc2)) :=
          hn.2.2.comp ((continuousOn_const.prodMk continuousOn_fst).prodMk continuousOn_snd)
            fun p hp ↦ ⟨⟨hz, lt_of_lt_of_le hδ hp.1.1⟩, hp.2⟩
        have hexp_c : Continuous (fun p : ℝ × Euc2 ↦
            Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, p.2⟫_ℝ : ℂ))) := by fun_prop
        exact ((hexp_c.continuousOn.mul hn_c).mul
          (continuous_fourier_sliceTest χ).continuousOn).aestronglyMeasurable
            (measurableSet_Icc.prod isOpen_compl_singleton.measurableSet)
      have hmeas_Icc : AEStronglyMeasurable (fun y : ℝ ↦ ∫ ξ' : Euc2,
          Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
            n z.1 y ξ' * 𝓕 (sliceTest χ y) ξ') (volume.restrict (Icc δ R)) :=
        hmeas_prod.integral_prod_right'
      refine ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr hmeas_Icc).restrict.congr
        ?_
      filter_upwards with y
      by_cases hy : y ∈ Icc δ R
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy, h_ind y hy]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      by_cases hyI : y ∈ Icc δ R
      · rw [indicator_of_mem hyI]
        calc ‖∫ ξ' : Euc2, Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
              n z.1 y ξ' * 𝓕 (sliceTest χ y) ξ'‖
            ≤ ∫ ξ' : Euc2, ‖Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
              n z.1 y ξ' * 𝓕 (sliceTest χ y) ξ'‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ ξ' : Euc2, ((B : ℝ) / z.1 * Cχ) * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹ := by
              refine integral_mono_ae (hint_slice hn χ y hy).norm
                ((integrable_inv_one_add_norm_sq_pow (V := Euc2) (m := 2)
                  (by rw [finrank_euclideanSpace_fin]; norm_num)).const_mul _) ?_
              filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
              rw [norm_mul, norm_mul, norm_exp_two_pi_I_inner_hc, one_mul]
              have hn0 : ‖n z.1 y ξ'‖ ≤ (B : ℝ) / z.1 := by
                have h1 : ‖n z.1 y ξ'‖ ≤ (B : ℝ) / (z.1 + y) := by
                  simpa only [norm_iteratedFDeriv_zero, pow_zero, div_one] using
                    hn.2.1 z.1 hz y hy 0 (by omega) ξ' hξ'
                have hy0 : 0 < y := hy
                exact h1.trans (div_le_div_of_nonneg_left B.coe_nonneg hz (by linarith))
              calc ‖n z.1 y ξ'‖ * ‖𝓕 (sliceTest χ y) ξ'‖
                  ≤ ((B : ℝ) / z.1) * (Cχ / (1 + ‖ξ'‖ ^ 2) ^ 2) :=
                    mul_le_mul hn0 (hdec y ξ') (norm_nonneg _) (by positivity)
                _ = ((B : ℝ) / z.1 * Cχ) * ((1 + ‖ξ'‖ ^ 2) ^ 2)⁻¹ := by ring
          _ = (B : ℝ) / z.1 * Cχ * I2 := by rw [integral_const_mul]
      · rw [indicator_of_notMem hyI]; simp [hzero y hyI]
  rw [blTest_apply, blTest_apply, blTest_apply, ← integral_add (hint_y hm₁ ψ₁) (hint_y hm₂ ψ₂)]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  rw [← integral_add (hint_slice hm₁ ψ₁ y hy) (hint_slice hm₂ ψ₂ y hy)]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne (volume : Measure Euc2) 0] with ξ' hξ'
  have hmul := h y hy ξ' hξ'
  calc Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
        m z.1 y ξ' * 𝓕 (sliceTest ψ y) ξ'
      = Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
          (m z.1 y ξ' * 𝓕 (sliceTest ψ y) ξ') := by ring
    _ = Complex.exp (2 * Real.pi * Complex.I * (⟪z.2, ξ'⟫_ℝ : ℂ)) *
          (m₁ z.1 y ξ' * 𝓕 (sliceTest ψ₁ y) ξ' + m₂ z.1 y ξ' * 𝓕 (sliceTest ψ₂ y) ξ') := by
        rw [hmul]
    _ = _ := by ring

/-- **Master Lemma 3 (Divergence Elimination)**: for any order-2 Mihlin symbol $a(\xi')$ and
$M(x,y,\xi') = a(\xi') A(\xi') e^{-(x+y) A(\xi')}$, the weak partial derivatives of
$H = \sum_{m=0}^2 \mathrm{blOp3}(d_m M)(U_m - G_m)$ eliminate the divergence potential $G$ when
$\mathrm{div}\, G = \mathrm{div}\, U$ with zero normal trace on $\{x_3 = 0\}$. -/
theorem blOp3_div_elim_weakDeriv {q : ℝ} (hq : 1 < q)
    {a : Euc2 → ℂ} {M : ℝ → ℝ → Euc2 → ℂ}
    (hMeq : ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      M x y ξ' = a ξ' * blA ξ' * Complex.exp (-((x + y : ℝ) : ℂ) * blA ξ'))
    {dmM : Fin 3 → ℝ → ℝ → Euc2 → ℂ} {Adm : Fin 3 → ℝ≥0}
    (hdmM : ∀ m : Fin 3, IsHardyMihlinSymbol (dmM m) (Adm m))
    (hdmMeq : ∀ m : Fin 3, ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      dmM m x y ξ' = blDir m ξ' * M x y ξ')
    {K : Fin 3 → ℝ → ℝ → Euc2 → ℂ} {AK : Fin 3 → ℝ≥0}
    (hK : ∀ k : Fin 3, IsHardyMihlinSymbol (K k) (AK k))
    (hKeq : ∀ k : Fin 3, ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      K k x y ξ' = blCoef k ξ' * M x y ξ')
    {Kt : Fin 3 → Fin 2 → ℝ → ℝ → Euc2 → ℂ} {AKt : Fin 3 → Fin 2 → ℝ≥0}
    (hKt : ∀ k : Fin 3, ∀ r : Fin 2, IsHardyMihlinSymbol (Kt k r) (AKt k r))
    (hKteq : ∀ k : Fin 3, ∀ r : Fin 2, ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      Kt k r x y ξ' = (blTau r ξ' / blA ξ') * K k x y ξ')
    {U : Euclid3 → Vec3C} {DU : Euclid3 → Mat3C} {G : Euclid3 → Vec3C}
    (hU : MemLp U (pQ3 q) μHs3) (hDU : MemLp DU (pQ3 q) μHs3) (hG : MemLp G (pQ3 q) μHs3)
    (hgradU : HasWeakSpatialGradVec halfSpace3 U DU)
    (hdivG : HasDivWithZeroNormalTraceOnHalfSpace G (fun x ↦ divOfGrad (DU x)))
    (k : Fin 3) :
    HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex k)
      (fun x ↦ ∑ m : Fin 3, blOp3 hq (hdmM m)
        (((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hU).sub
          ((EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hG)) x)
      (fun x ↦ -(blOp3 hq (hK k) ((EuclideanSpace.proj (𝕜 := ℂ) (2, 2)).comp_memLp' hDU) x +
        blOp3 hq (hKt k 0) ((EuclideanSpace.proj (𝕜 := ℂ) (2, 0)).comp_memLp' hDU) x +
        blOp3 hq (hKt k 1) ((EuclideanSpace.proj (𝕜 := ℂ) (2, 1)).comp_memLp' hDU) x)) := by
  have hq' : 1 < q / (q - 1) := q_conj_gt_one_hc hq
  have hUm (m : Fin 3) : MemLp (fun x ↦ U x m) (pQ3 q) μHs3 :=
    (EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hU
  have hGm (m : Fin 3) : MemLp (fun x ↦ G x m) (pQ3 q) μHs3 :=
    (EuclideanSpace.proj (𝕜 := ℂ) m).comp_memLp' hG
  have hDUm (j l : Fin 3) : MemLp (fun x ↦ DU x (j, l)) (pQ3 q) μHs3 :=
    (EuclideanSpace.proj (𝕜 := ℂ) (j, l)).comp_memLp' hDU
  have hH_mem : MemLp (fun x ↦ ∑ m : Fin 3, blOp3 hq (hdmM m) ((hUm m).sub (hGm m)) x)
      (pQ3 q) μHs3 := by
    have heq : (fun x ↦ ∑ m : Fin 3, blOp3 hq (hdmM m) ((hUm m).sub (hGm m)) x) =
        fun x ↦ blOp3 hq (hdmM 0) ((hUm 0).sub (hGm 0)) x +
          blOp3 hq (hdmM 1) ((hUm 1).sub (hGm 1)) x +
          blOp3 hq (hdmM 2) ((hUm 2).sub (hGm 2)) x := funext fun x ↦ Fin.sum_univ_three _
    rw [heq]
    exact ((blOp3_memLp hq (hdmM 0) _).add (blOp3_memLp hq (hdmM 1) _)).add
      (blOp3_memLp hq (hdmM 2) _)
  have hW_mem : MemLp (fun x ↦ -(blOp3 hq (hK k) (hDUm 2 2) x +
      blOp3 hq (hKt k 0) (hDUm 2 0) x + blOp3 hq (hKt k 1) (hDUm 2 1) x)) (pQ3 q) μHs3 :=
    (((blOp3_memLp hq (hK k) (hDUm 2 2)).add (blOp3_memLp hq (hKt k 0) (hDUm 2 0))).add
      (blOp3_memLp hq (hKt k 1) (hDUm 2 1))).neg
  refine hasComplexWeakDeriv_of_setIntegral_bt hq hH_mem hW_mem fun φ hφ ↦ ?_
  have hφu : IsSmoothCompactSupportedOn Set.univ φ := ⟨hφ.1, hφ.2.1, subset_univ _⟩
  let ψ : 𝓓(halfProdOpen Euc2, ℂ) := testOfReal3 hφ
  let ψk : 𝓓(halfProdOpen Euc2, ℂ) := testOfReal3 (hφ.partialDerivReal k)
  have hψk_eq : ∀ j : Fin 2, k = j.castSucc → ψk = partialTestTang j ψ := fun j hk ↦ by
    subst hk; ext z; rw [testOfReal3_apply, partialTestTang_testOfReal3]
  have hψk_norm : k = 2 → ψk = partialTestNorm ψ := fun hk ↦ by
    subst hk; ext z; rw [testOfReal3_apply, partialTestNorm_testOfReal3]
  have hKt_neg_hm (r : Fin 2) :
      IsHardyMihlinSymbol (fun x y ξ' ↦ -Kt k r x y ξ') (AKt k r) := (hKt k r).neg
  have hderiv_M : ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → ∀ x > 0,
      HasDerivAt (fun t : ℝ ↦ M t y ξ') (-blA ξ' * M x y ξ') x := fun y hy ξ' hξ' x hx ↦ by
    have hev : (fun t : ℝ ↦ M t y ξ') =ᶠ[𝓝 x]
        fun t ↦ a ξ' * blA ξ' * Complex.exp (-((t + y : ℝ) : ℂ) * blA ξ') :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ hMeq t ht y hy ξ' hξ'
    have h1 : HasDerivAt (fun t : ℝ ↦ -((t + y : ℝ) : ℂ) * blA ξ') (-blA ξ') x := by
      have ht : HasDerivAt (fun t : ℝ ↦ ((t + y : ℝ) : ℂ)) (1 : ℂ) x := by
        simpa using ((hasDerivAt_id' x).add_const y).ofReal_comp
      simpa using ht.neg.mul_const (blA ξ')
    refine (((h1.cexp).const_mul (a ξ' * blA ξ')).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hMeq x hx y hy ξ' hξ']; ring
  have hDΦ_tang : ∀ (j : Fin 2) {z : ℝ × Euc2}, 0 < z.1 →
      blTest (blTranspose (dmM j.castSucc)) ψk z =
        blTest (blTranspose (K k)) (partialTestTang j ψ) z := fun j {z} hz ↦ by
    fin_cases k
    · rw [hψk_eq 0 rfl]
      refine blTest_congr_of_fourier_eq fun y hy ξ' hξ' ↦ ?_
      change dmM j.castSucc y z.1 (-ξ') * 𝓕 (sliceTest (partialTestTang 0 ψ) y) ξ' =
        K 0 y z.1 (-ξ') * 𝓕 (sliceTest (partialTestTang j ψ) y) ξ'
      rw [hdmMeq j.castSucc y hy z.1 hz (-ξ') (neg_ne_zero.mpr hξ'),
        hKeq 0 y hy z.1 hz (-ξ') (neg_ne_zero.mpr hξ'),
        fourier_sliceTest_partialTestTang_bt 0, fourier_sliceTest_partialTestTang_bt j,
        blDir_neg_tang j]
      fin_cases j <;> simp [blTau_neg_hc, blA_neg_hc, neg_div]
      ring
    · rw [hψk_eq 1 rfl]
      refine blTest_congr_of_fourier_eq fun y hy ξ' hξ' ↦ ?_
      change dmM j.castSucc y z.1 (-ξ') * 𝓕 (sliceTest (partialTestTang 1 ψ) y) ξ' =
        K 1 y z.1 (-ξ') * 𝓕 (sliceTest (partialTestTang j ψ) y) ξ'
      rw [hdmMeq j.castSucc y hy z.1 hz (-ξ') (neg_ne_zero.mpr hξ'),
        hKeq 1 y hy z.1 hz (-ξ') (neg_ne_zero.mpr hξ'),
        fourier_sliceTest_partialTestTang_bt 1, fourier_sliceTest_partialTestTang_bt j,
        blDir_neg_tang j]
      fin_cases j <;> simp [blTau_neg_hc, blA_neg_hc, neg_div]
      ring
    · rw [hψk_norm rfl]
      fin_cases j
      · have hdm_deriv : ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → ∀ x > 0,
            HasDerivAt (fun t : ℝ ↦ dmM 0 t y ξ')
              ((0 : ℂ) + blTau 0 ξ' * K 2 x y ξ' + blTau 1 ξ' * (0 : ℂ)) x :=
          fun y hy ξ' hξ' x hx ↦ by
            have hev : (fun t : ℝ ↦ dmM 0 t y ξ') =ᶠ[𝓝 x] fun t ↦ blDir 0 ξ' * M t y ξ' :=
              Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ hdmMeq 0 t ht y hy ξ' hξ'
            refine (((hderiv_M y hy ξ' hξ' x hx).const_mul (blDir 0 ξ')).congr_of_eventuallyEq
              hev).congr_deriv ?_
            rw [hKeq 2 x hx y hy ξ' hξ', blCoef_two, blDir_zero]
            have hA0 : blA ξ' ≠ 0 := blA_ne_zero hξ'
            field_simp [hA0]; ring
        have hibp := blTest_transpose_ibp_norm (hdmM 0) isHardyMihlinSymbol_zero (hK 2)
          isHardyMihlinSymbol_zero hdm_deriv ψ hz
        change blTest (blTranspose (dmM 0)) (partialTestNorm ψ) z =
          blTest (blTranspose (K 2)) (partialTestTang 0 ψ) z
        rw [hibp, blTest_transpose_zero_hc ψ z,
          blTest_transpose_zero_hc (partialTestTang 1 ψ) z]; ring
      · have hdm_deriv : ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → ∀ x > 0,
            HasDerivAt (fun t : ℝ ↦ dmM 1 t y ξ')
              ((0 : ℂ) + blTau 0 ξ' * (0 : ℂ) + blTau 1 ξ' * K 2 x y ξ') x :=
          fun y hy ξ' hξ' x hx ↦ by
            have hev : (fun t : ℝ ↦ dmM 1 t y ξ') =ᶠ[𝓝 x] fun t ↦ blDir 1 ξ' * M t y ξ' :=
              Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ hdmMeq 1 t ht y hy ξ' hξ'
            refine (((hderiv_M y hy ξ' hξ' x hx).const_mul (blDir 1 ξ')).congr_of_eventuallyEq
              hev).congr_deriv ?_
            rw [hKeq 2 x hx y hy ξ' hξ', blCoef_two, blDir_one]
            have hA0 : blA ξ' ≠ 0 := blA_ne_zero hξ'
            field_simp [hA0]; ring
        have hibp := blTest_transpose_ibp_norm (hdmM 1) isHardyMihlinSymbol_zero
          isHardyMihlinSymbol_zero (hK 2) hdm_deriv ψ hz
        change blTest (blTranspose (dmM 1)) (partialTestNorm ψ) z =
          blTest (blTranspose (K 2)) (partialTestTang 1 ψ) z
        rw [hibp, blTest_transpose_zero_hc ψ z,
          blTest_transpose_zero_hc (partialTestTang 0 ψ) z]; ring
  have hDΦ_norm : ∀ {z : ℝ × Euc2}, 0 < z.1 →
      blTest (blTranspose (dmM 2)) ψk z =
        blTest (blTranspose (fun x y ξ' ↦ -Kt k 0 x y ξ')) (partialTestTang 0 ψ) z +
        blTest (blTranspose (fun x y ξ' ↦ -Kt k 1 x y ξ')) (partialTestTang 1 ψ) z :=
      fun {z} hz ↦ by
    fin_cases k
    · rw [hψk_eq 0 rfl]
      refine blTest_add_two_of_fourier_eq (hKt_neg_hm 0).transpose (hKt_neg_hm 1).transpose hz
        fun y hy ξ' hξ' ↦ ?_
      change dmM 2 y z.1 (-ξ') * 𝓕 (sliceTest (partialTestTang 0 ψ) y) ξ' =
        (-Kt 0 0 y z.1 (-ξ')) * 𝓕 (sliceTest (partialTestTang 0 ψ) y) ξ' +
        (-Kt 0 1 y z.1 (-ξ')) * 𝓕 (sliceTest (partialTestTang 1 ψ) y) ξ'
      have hneg := neg_ne_zero.mpr hξ'
      rw [hdmMeq 2 y hy z.1 hz (-ξ') hneg, blDir_two, one_mul,
        hKteq 0 0 y hy z.1 hz (-ξ') hneg, hKteq 0 1 y hy z.1 hz (-ξ') hneg,
        hKeq 0 y hy z.1 hz (-ξ') hneg, blCoef_zero,
        fourier_sliceTest_partialTestTang_bt 0, fourier_sliceTest_partialTestTang_bt 1,
        blTau_neg_hc 0, blTau_neg_hc 1, blA_neg_hc]
      have hA0 : blA ξ' ≠ 0 := blA_ne_zero hξ'
      have hsum := blTau_sq_sum ξ'
      field_simp [hA0]
      linear_combination (blTau 0 ξ' * M y z.1 (-ξ') * 𝓕 (sliceTest ψ y) ξ') * hsum
    · rw [hψk_eq 1 rfl]
      refine blTest_add_two_of_fourier_eq (hKt_neg_hm 0).transpose (hKt_neg_hm 1).transpose hz
        fun y hy ξ' hξ' ↦ ?_
      change dmM 2 y z.1 (-ξ') * 𝓕 (sliceTest (partialTestTang 1 ψ) y) ξ' =
        (-Kt 1 0 y z.1 (-ξ')) * 𝓕 (sliceTest (partialTestTang 0 ψ) y) ξ' +
        (-Kt 1 1 y z.1 (-ξ')) * 𝓕 (sliceTest (partialTestTang 1 ψ) y) ξ'
      have hneg := neg_ne_zero.mpr hξ'
      rw [hdmMeq 2 y hy z.1 hz (-ξ') hneg, blDir_two, one_mul,
        hKteq 1 0 y hy z.1 hz (-ξ') hneg, hKteq 1 1 y hy z.1 hz (-ξ') hneg,
        hKeq 1 y hy z.1 hz (-ξ') hneg, blCoef_one,
        fourier_sliceTest_partialTestTang_bt 0, fourier_sliceTest_partialTestTang_bt 1,
        blTau_neg_hc 0, blTau_neg_hc 1, blA_neg_hc]
      have hA0 : blA ξ' ≠ 0 := blA_ne_zero hξ'
      have hsum := blTau_sq_sum ξ'
      field_simp [hA0]
      linear_combination (blTau 1 ξ' * M y z.1 (-ξ') * 𝓕 (sliceTest ψ y) ξ') * hsum
    · rw [hψk_norm rfl]
      have hdm2_deriv : ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → ∀ x > 0,
          HasDerivAt (fun t : ℝ ↦ dmM 2 t y ξ')
            ((0 : ℂ) + blTau 0 ξ' * (-Kt 2 0 x y ξ') + blTau 1 ξ' * (-Kt 2 1 x y ξ')) x :=
        fun y hy ξ' hξ' x hx ↦ by
          have hev : (fun t : ℝ ↦ dmM 2 t y ξ') =ᶠ[𝓝 x] fun t ↦ M t y ξ' :=
            Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
              dsimp only; rw [hdmMeq 2 t ht y hy ξ' hξ', blDir_two, one_mul]
          refine ((hderiv_M y hy ξ' hξ' x hx).congr_of_eventuallyEq hev).congr_deriv ?_
          rw [hKteq 2 0 x hx y hy ξ' hξ', hKteq 2 1 x hx y hy ξ' hξ',
            hKeq 2 x hx y hy ξ' hξ', blCoef_two]
          have hA0 : blA ξ' ≠ 0 := blA_ne_zero hξ'
          have hsum := blTau_sq_sum ξ'
          field_simp [hA0]
          linear_combination -(M x y ξ') * hsum
      have hibp := blTest_transpose_ibp_norm (hdmM 2) isHardyMihlinSymbol_zero
        (hKt_neg_hm 0) (hKt_neg_hm 1) hdm2_deriv ψ hz
      rw [hibp, blTest_transpose_zero_hc ψ z]; ring
  let Φ : Euclid3 → ℂ := fun x ↦ blTest (blTranspose (K k)) ψ (half3ToProd x)
  let DΦ : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun m : Fin 3 ↦
    blTest (blTranspose (dmM m)) ψk (half3ToProd x)
  have hΦ_mem : MemLp Φ (pQ3 (q / (q - 1))) μHs3 := blTest_transpose_memLp_hs3 hq (hK k) ψ
  have hDΦ_mem : MemLp DΦ (pQ3 (q / (q - 1))) μHs3 := by
    have hsum : DΦ = fun x ↦
        (toSpanSingleton ℂ (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)))
          (blTest (blTranspose (dmM 0)) ψk (half3ToProd x)) +
        (toSpanSingleton ℂ (EuclideanSpace.single (1 : Fin 3) (1 : ℂ)))
          (blTest (blTranspose (dmM 1)) ψk (half3ToProd x)) +
        (toSpanSingleton ℂ (EuclideanSpace.single (2 : Fin 3) (1 : ℂ)))
          (blTest (blTranspose (dmM 2)) ψk (half3ToProd x)) := by
      ext x m; fin_cases m <;> simp [DΦ]
    rw [hsum]
    exact (((toSpanSingleton ℂ _).comp_memLp' (blTest_transpose_memLp_hs3 hq (hdmM 0) ψk)).add
      ((toSpanSingleton ℂ _).comp_memLp' (blTest_transpose_memLp_hs3 hq (hdmM 1) ψk))).add
        ((toSpanSingleton ℂ _).comp_memLp' (blTest_transpose_memLp_hs3 hq (hdmM 2) ψk))
  have hψ_mem : MemLp (fun x ↦ ψ (half3ToProd x)) (pQ3 (q / (q - 1))) μHs3 :=
    (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport).comp_measurePreserving
      measurePreserving_half3ToProd_hs
  have hDψ_mem : MemLp (fun x : Euclid3 ↦ WithLp.toLp 2 fun m : Fin 3 ↦
      (partialDerivReal m φ x : ℂ)) (pQ3 (q / (q - 1))) μHs3 := by
    have hm_c (m : Fin 3) : MemLp (fun x ↦ (partialDerivReal m φ x : ℂ))
        (pQ3 (q / (q - 1))) μHs3 :=
      ((Complex.ofRealCLM.continuous.comp
        (hφ.partialDerivReal m).2.1.continuous).memLp_of_hasCompactSupport
          ((hφ.partialDerivReal m).1.comp_left Complex.ofReal_zero)).restrict halfSpace3
    have hsum : (fun x : Euclid3 ↦ WithLp.toLp 2 fun m : Fin 3 ↦ (partialDerivReal m φ x : ℂ)) =
        fun x ↦ (toSpanSingleton ℂ (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)))
            (partialDerivReal 0 φ x : ℂ) +
          (toSpanSingleton ℂ (EuclideanSpace.single (1 : Fin 3) (1 : ℂ)))
            (partialDerivReal 1 φ x : ℂ) +
          (toSpanSingleton ℂ (EuclideanSpace.single (2 : Fin 3) (1 : ℂ)))
            (partialDerivReal 2 φ x : ℂ) := by
      ext x m; fin_cases m <;> simp
    rw [hsum]
    exact (((toSpanSingleton ℂ _).comp_memLp' (hm_c 0)).add
      ((toSpanSingleton ℂ _).comp_memLp' (hm_c 1))).add
        ((toSpanSingleton ℂ _).comp_memLp' (hm_c 2))
  have hgradψ : HasWeakGradScalarOn halfSpace3 (fun x ↦ ψ (half3ToProd x))
      (fun x ↦ WithLp.toLp 2 fun m : Fin 3 ↦ (partialDerivReal m φ x : ℂ)) :=
    hasWeakGradScalarOn_testOfReal3 hφ
  have hΦ_ae : blOp3 hq' (hK k).transpose hψ_mem =ᵐ[μHs3] Φ :=
    blOp3_eq_blTest_of_test hq' (hK k).transpose ψ
  have hgradΦ : HasWeakGradScalarOn halfSpace3 Φ DΦ := fun m ↦ by
    fin_cases m
    · have hw := blOp3_hasWeakDeriv_tang_of_mem_w1q hq' (hK k).transpose 0 hψ_mem hDψ_mem hgradψ
      have hrhs : blOp3 hq' (hK k).transpose
            ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hDψ_mem) =ᵐ[μHs3]
          fun x ↦ DΦ x 0 := by
        have h1 := blOp3_congr_fun hq' (hK k).transpose
          ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hDψ_mem)
          (((partialTestTang 0 ψ).continuous.memLp_of_hasCompactSupport
            (partialTestTang 0 ψ).hasCompactSupport).comp_measurePreserving
              measurePreserving_half3ToProd_hs)
          (Eventually.of_forall fun x ↦ by
            change (partialDerivReal 0 φ x : ℂ) = (partialTestTang 0 ψ) (half3ToProd x)
            rw [partialTestTang_testOfReal3, prodToHalf3_half3ToProd]; rfl)
        have h2 := blOp3_eq_blTest_of_test hq' (hK k).transpose (partialTestTang 0 ψ)
        filter_upwards [h1, h2, ae_restrict_mem measurableSet_halfSpace3] with x hx1 hx2 hx
        rw [hx1, hx2]
        have hz : 0 < (half3ToProd x).1 := by
          rw [half3ToProd_fst]; exact (mem_halfSpace3_iff x).mp hx
        exact (hDΦ_tang 0 hz).symm
      exact hw.congr_ae hΦ_ae hrhs
    · have hw := blOp3_hasWeakDeriv_tang_of_mem_w1q hq' (hK k).transpose 1 hψ_mem hDψ_mem hgradψ
      have hrhs : blOp3 hq' (hK k).transpose
            ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hDψ_mem) =ᵐ[μHs3]
          fun x ↦ DΦ x 1 := by
        have h1 := blOp3_congr_fun hq' (hK k).transpose
          ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hDψ_mem)
          (((partialTestTang 1 ψ).continuous.memLp_of_hasCompactSupport
            (partialTestTang 1 ψ).hasCompactSupport).comp_measurePreserving
              measurePreserving_half3ToProd_hs)
          (Eventually.of_forall fun x ↦ by
            change (partialDerivReal 1 φ x : ℂ) = (partialTestTang 1 ψ) (half3ToProd x)
            rw [partialTestTang_testOfReal3, prodToHalf3_half3ToProd]; rfl)
        have h2 := blOp3_eq_blTest_of_test hq' (hK k).transpose (partialTestTang 1 ψ)
        filter_upwards [h1, h2, ae_restrict_mem measurableSet_halfSpace3] with x hx1 hx2 hx
        rw [hx1, hx2]
        have hz : 0 < (half3ToProd x).1 := by
          rw [half3ToProd_fst]; exact (mem_halfSpace3_iff x).mp hx
        exact (hDΦ_tang 1 hz).symm
      exact hw.congr_ae hΦ_ae hrhs
    · have hKtT_deriv : ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → ∀ x > 0,
          HasDerivAt (fun t : ℝ ↦ blTranspose (K k) t y ξ')
            ((0 : ℂ) + blTau 0 ξ' * blTranspose (fun u v η ↦ -Kt k 0 u v η) x y ξ' +
              blTau 1 ξ' * blTranspose (fun u v η ↦ -Kt k 1 u v η) x y ξ') x :=
        fun y hy ξ' hξ' x hx ↦ by
          have hneg := neg_ne_zero.mpr hξ'
          have hev : (fun t : ℝ ↦ blTranspose (K k) t y ξ') =ᶠ[𝓝 x]
              fun t ↦ blCoef k (-ξ') * a (-ξ') * blA (-ξ') *
                Complex.exp (-((y + t : ℝ) : ℂ) * blA (-ξ')) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht ↦ by
              change K k y t (-ξ') = _
              rw [hKeq k y hy t ht (-ξ') hneg, hMeq y hy t ht (-ξ') hneg]; ring
          have h1 : HasDerivAt (fun t : ℝ ↦ -((y + t : ℝ) : ℂ) * blA (-ξ')) (-blA (-ξ')) x := by
            have ht : HasDerivAt (fun t : ℝ ↦ ((y + t : ℝ) : ℂ)) (1 : ℂ) x := by
              simpa using ((hasDerivAt_id' x).const_add y).ofReal_comp
            simpa using ht.neg.mul_const (blA (-ξ'))
          refine (((h1.cexp).const_mul
            (blCoef k (-ξ') * a (-ξ') * blA (-ξ'))).congr_of_eventuallyEq hev).congr_deriv ?_
          change _ = 0 + blTau 0 ξ' * (-Kt k 0 y x (-ξ')) + blTau 1 ξ' * (-Kt k 1 y x (-ξ'))
          rw [hKteq k 0 y hy x hx (-ξ') hneg, hKteq k 1 y hy x hx (-ξ') hneg,
            hKeq k y hy x hx (-ξ') hneg, hMeq y hy x hx (-ξ') hneg,
            blTau_neg_hc 0, blTau_neg_hc 1, blA_neg_hc]
          have hA0 : blA ξ' ≠ 0 := blA_ne_zero hξ'
          have hsum := blTau_sq_sum ξ'
          have hcancel (c : ℂ) : c / blA ξ' * (blCoef k (-ξ') * (a (-ξ') * blA ξ' *
              Complex.exp (-((y + x : ℝ) : ℂ) * blA ξ'))) =
              c * blCoef k (-ξ') * a (-ξ') * Complex.exp (-((y + x : ℝ) : ℂ) * blA ξ') := by
            field_simp [hA0]
          rw [hcancel, hcancel]
          linear_combination -(blCoef k (-ξ') * a (-ξ') *
            Complex.exp (-((y + x : ℝ) : ℂ) * blA ξ')) * hsum
      have hw := blOp3_hasWeakDeriv_norm_split hq' (hK k).transpose isHardyMihlinSymbol_zero
        (hKt_neg_hm 0).transpose (hKt_neg_hm 1).transpose hKtT_deriv hψ_mem hDψ_mem hgradψ
      have hterm : ∀ r : Fin 2,
          blOp3 hq' (hKt_neg_hm r).transpose
            ((EuclideanSpace.proj (𝕜 := ℂ) r.castSucc).comp_memLp' hDψ_mem) =ᵐ[μHs3]
          fun x ↦ blTest (blTranspose (fun u v η ↦ -Kt k r u v η))
            (partialTestTang r ψ) (half3ToProd x) := fun r ↦ by
        have h1 := blOp3_congr_fun hq' (hKt_neg_hm r).transpose
          ((EuclideanSpace.proj (𝕜 := ℂ) r.castSucc).comp_memLp' hDψ_mem)
          (((partialTestTang r ψ).continuous.memLp_of_hasCompactSupport
            (partialTestTang r ψ).hasCompactSupport).comp_measurePreserving
              measurePreserving_half3ToProd_hs)
          (Eventually.of_forall fun x ↦ by
            change (partialDerivReal r.castSucc φ x : ℂ) = (partialTestTang r ψ) (half3ToProd x)
            rw [partialTestTang_testOfReal3, prodToHalf3_half3ToProd])
        exact h1.trans (blOp3_eq_blTest_of_test hq' (hKt_neg_hm r).transpose (partialTestTang r ψ))
      have hrhs : (fun x ↦ blOp3 hq' isHardyMihlinSymbol_zero hψ_mem x +
            blOp3 hq' (hKt_neg_hm 0).transpose
              ((EuclideanSpace.proj (𝕜 := ℂ) 0).comp_memLp' hDψ_mem) x +
            blOp3 hq' (hKt_neg_hm 1).transpose
              ((EuclideanSpace.proj (𝕜 := ℂ) 1).comp_memLp' hDψ_mem) x) =ᵐ[μHs3]
          fun x ↦ DΦ x 2 := by
        filter_upwards [blOp3_zero_sym hq' hψ_mem, hterm 0, hterm 1,
          ae_restrict_mem measurableSet_halfSpace3] with x h0 ht0 ht1 hx
        have h0' : blOp3 hq' isHardyMihlinSymbol_zero hψ_mem x = 0 := h0
        rw [h0', zero_add, ht0, ht1]
        have hz : 0 < (half3ToProd x).1 := by
          rw [half3ToProd_fst]; exact (mem_halfSpace3_iff x).mp hx
        exact (hDΦ_norm hz).symm
      exact hw.congr_ae hΦ_ae hrhs
  have hL_sum : ∫ x in halfSpace3,
      (∑ m : Fin 3, blOp3 hq (hdmM m) ((hUm m).sub (hGm m)) x) * (partialDerivReal k φ x : ℂ) =
      ∑ m : Fin 3, ∫ x in halfSpace3,
        (U x m - G x m) * blTest (blTranspose (dmM m)) ψk (half3ToProd x) := by
    have hi (m : Fin 3) := integrableOn_mul_cc_hs_ht hq (blOp3_memLp hq (hdmM m)
      ((hUm m).sub (hGm m))) (hφu.partialDerivReal k)
    have hi01 : Integrable (fun x ↦
        blOp3 hq (hdmM 0) ((hUm 0).sub (hGm 0)) x * (partialDerivReal k φ x : ℂ) +
        blOp3 hq (hdmM 1) ((hUm 1).sub (hGm 1)) x * (partialDerivReal k φ x : ℂ)) μHs3 :=
      (hi 0).add (hi 1)
    have hrew : (fun x ↦ (∑ m : Fin 3, blOp3 hq (hdmM m) ((hUm m).sub (hGm m)) x) *
          (partialDerivReal k φ x : ℂ)) =
        fun x ↦ blOp3 hq (hdmM 0) ((hUm 0).sub (hGm 0)) x * (partialDerivReal k φ x : ℂ) +
          blOp3 hq (hdmM 1) ((hUm 1).sub (hGm 1)) x * (partialDerivReal k φ x : ℂ) +
          blOp3 hq (hdmM 2) ((hUm 2).sub (hGm 2)) x * (partialDerivReal k φ x : ℂ) :=
      funext fun x ↦ by rw [Fin.sum_univ_three]; ring
    rw [hrew, integral_add hi01 (hi 2), integral_add (hi 0) (hi 1), Fin.sum_univ_three,
      blOp3_duality hq (hdmM 0) ((hUm 0).sub (hGm 0)) (hφ.partialDerivReal k),
      blOp3_duality hq (hdmM 1) ((hUm 1).sub (hGm 1)) (hφ.partialDerivReal k),
      blOp3_duality hq (hdmM 2) ((hUm 2).sub (hGm 2)) (hφ.partialDerivReal k)]
    rfl
  have hsplit_UG : (∑ m : Fin 3, ∫ x in halfSpace3,
        (U x m - G x m) * blTest (blTranspose (dmM m)) ψk (half3ToProd x)) =
      (∑ m : Fin 3, ∫ x in halfSpace3, U x m * DΦ x m) -
        ∫ x in halfSpace3, ∑ m : Fin 3, G x m * DΦ x m := by
    have hiG (m : Fin 3) := integrableOn_mul_halfSpace3_ht hq (hGm m)
      (blTest_transpose_memLp_hs3 hq (hdmM m) ψk)
    have hterm_sub (m : Fin 3) : ∫ x in halfSpace3,
        (U x m - G x m) * blTest (blTranspose (dmM m)) ψk (half3ToProd x) =
        (∫ x in halfSpace3, U x m * DΦ x m) - (∫ x in halfSpace3, G x m * DΦ x m) := by
      have hiU := integrableOn_mul_halfSpace3_ht hq (hUm m)
        (blTest_transpose_memLp_hs3 hq (hdmM m) ψk)
      have hrew : (fun x ↦ (U x m - G x m) * blTest (blTranspose (dmM m)) ψk (half3ToProd x)) =
          fun x ↦ U x m * DΦ x m - G x m * DΦ x m := funext fun x ↦ by simp [DΦ]; ring
      rw [hrew, integral_sub hiU (hiG m)]
    simp_rw [hterm_sub, Finset.sum_sub_distrib]
    congr 1
    have hrewG : (fun x ↦ ∑ m : Fin 3, G x m * DΦ x m) =
        fun x ↦ G x 0 * DΦ x 0 + G x 1 * DΦ x 1 + G x 2 * DΦ x 2 :=
      funext fun x ↦ Fin.sum_univ_three _
    have hiG01 : Integrable (fun x ↦ G x 0 * DΦ x 0 + G x 1 * DΦ x 1) μHs3 :=
      (hiG 0).add (hiG 1)
    rw [hrewG, integral_add hiG01 (hiG 2), integral_add (hiG 0) (hiG 1), Fin.sum_univ_three]
  have hdiv_mem : MemLp (fun x ↦ divOfGrad (DU x)) (pQ3 q) μHs3 := by
    have heq : (fun x ↦ divOfGrad (DU x)) = fun x ↦ DU x (0, 0) + DU x (1, 1) + DU x (2, 2) :=
      funext fun x ↦ by rw [divOfGrad_def, Fin.sum_univ_three]
    rw [heq]
    exact ((hDUm 0 0).add (hDUm 1 1)).add (hDUm 2 2)
  have hdiv_pair := halfSpace3_div_duality_of_w1q hq hG hdiv_mem hdivG hΦ_mem hDΦ_mem hgradΦ
  have hU_grad (j : Fin 3) : HasWeakGradScalarOn halfSpace3 (fun x ↦ U x j)
      (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ DU x (j, l)) := fun l ↦ hgradU j l
  have hDU_row_mem (j : Fin 3) : MemLp (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ DU x (j, l))
      (pQ3 q) μHs3 := by
    have hsum : (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ DU x (j, l)) =
        fun x ↦ (toSpanSingleton ℂ (EuclideanSpace.single (0 : Fin 3) (1 : ℂ))) (DU x (j, 0)) +
          (toSpanSingleton ℂ (EuclideanSpace.single (1 : Fin 3) (1 : ℂ))) (DU x (j, 1)) +
          (toSpanSingleton ℂ (EuclideanSpace.single (2 : Fin 3) (1 : ℂ))) (DU x (j, 2)) := by
      ext x l; fin_cases l <;> simp
    rw [hsum]
    exact (((toSpanSingleton ℂ _).comp_memLp' (hDUm j 0)).add
      ((toSpanSingleton ℂ _).comp_memLp' (hDUm j 1))).add
        ((toSpanSingleton ℂ _).comp_memLp' (hDUm j 2))
  have hU0 : ∫ x in halfSpace3, U x 0 * DΦ x 0 = -∫ x in halfSpace3, DU x (0, 0) * Φ x := by
    rw [setIntegral_congr_fun measurableSet_halfSpace3 fun x hx ↦ by
      have hz : 0 < (half3ToProd x).1 := by
        rw [half3ToProd_fst]; exact (mem_halfSpace3_iff x).mp hx
      change U x 0 * blTest (blTranspose (dmM 0)) ψk (half3ToProd x) =
        U x 0 * blTest (blTranspose (K k)) (partialTestTang 0 ψ) (half3ToProd x)
      exact congrArg (U x 0 * ·) (hDΦ_tang 0 hz)]
    exact blOp3_tang_ibp_test hq (hK k) 0 (hUm 0) (hDU_row_mem 0) (hU_grad 0) ψ
  have hU1 : ∫ x in halfSpace3, U x 1 * DΦ x 1 = -∫ x in halfSpace3, DU x (1, 1) * Φ x := by
    rw [setIntegral_congr_fun measurableSet_halfSpace3 fun x hx ↦ by
      have hz : 0 < (half3ToProd x).1 := by
        rw [half3ToProd_fst]; exact (mem_halfSpace3_iff x).mp hx
      change U x 1 * blTest (blTranspose (dmM 1)) ψk (half3ToProd x) =
        U x 1 * blTest (blTranspose (K k)) (partialTestTang 1 ψ) (half3ToProd x)
      exact congrArg (U x 1 * ·) (hDΦ_tang 1 hz)]
    exact blOp3_tang_ibp_test hq (hK k) 1 (hUm 1) (hDU_row_mem 1) (hU_grad 1) ψ
  have hU2 : ∫ x in halfSpace3, U x 2 * DΦ x 2 =
      (∫ x in halfSpace3, blOp3 hq (hKt k 0) (hDUm 2 0) x * (φ x : ℂ)) +
      (∫ x in halfSpace3, blOp3 hq (hKt k 1) (hDUm 2 1) x * (φ x : ℂ)) := by
    rw [setIntegral_congr_fun measurableSet_halfSpace3 fun x hx ↦ by
      have hz : 0 < (half3ToProd x).1 := by
        rw [half3ToProd_fst]; exact (mem_halfSpace3_iff x).mp hx
      change U x 2 * blTest (blTranspose (dmM 2)) ψk (half3ToProd x) =
        U x 2 * blTest (blTranspose (fun u v η ↦ -Kt k 0 u v η))
          (partialTestTang 0 ψ) (half3ToProd x) +
        U x 2 * blTest (blTranspose (fun u v η ↦ -Kt k 1 u v η))
          (partialTestTang 1 ψ) (half3ToProd x)
      rw [hDΦ_norm hz]; ring]
    have hi0 := integrableOn_mul_halfSpace3_ht hq (hUm 2)
      (blTest_transpose_memLp_hs3 hq (hKt_neg_hm 0) (partialTestTang 0 ψ))
    have hi1 := integrableOn_mul_halfSpace3_ht hq (hUm 2)
      (blTest_transpose_memLp_hs3 hq (hKt_neg_hm 1) (partialTestTang 1 ψ))
    rw [integral_add hi0 hi1,
      blOp3_tang_ibp_test hq (hKt_neg_hm 0) 0 (hUm 2) (hDU_row_mem 2) (hU_grad 2) ψ,
      blOp3_tang_ibp_test hq (hKt_neg_hm 1) 1 (hUm 2) (hDU_row_mem 2) (hU_grad 2) ψ]
    have hneg_bl (r : Fin 2) :
        -∫ x in halfSpace3, DU x (2, r.castSucc) *
          blTest (blTranspose (fun u v η ↦ -Kt k r u v η)) ψ (half3ToProd x) =
        ∫ x in halfSpace3, blOp3 hq (hKt k r) (hDUm 2 r.castSucc) x * (φ x : ℂ) := by
      rw [blOp3_duality hq (hKt k r) (hDUm 2 r.castSucc) hφ, ← integral_neg]
      refine setIntegral_congr_fun measurableSet_halfSpace3 fun x _ ↦ ?_
      have hbl : blTest (blTranspose (fun u v η ↦ -Kt k r u v η)) ψ (half3ToProd x) =
          -blTest (blTranspose (Kt k r)) ψ (half3ToProd x) := by
        rw [blTest_apply, blTest_apply, ← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun ξ' ↦ ?_)
        change Complex.exp _ * (-Kt k r y (half3ToProd x).1 (-ξ')) * 𝓕 (sliceTest ψ y) ξ' =
          -(Complex.exp _ * Kt k r y (half3ToProd x).1 (-ξ') * 𝓕 (sliceTest ψ y) ξ')
        ring
      rw [hbl]; ring
    rw [hneg_bl 0, hneg_bl 1]
  have hdiv_sum : ∫ x in halfSpace3, divOfGrad (DU x) * Φ x =
      (∫ x in halfSpace3, DU x (0, 0) * Φ x) +
      (∫ x in halfSpace3, DU x (1, 1) * Φ x) +
      (∫ x in halfSpace3, blOp3 hq (hK k) (hDUm 2 2) x * (φ x : ℂ)) := by
    have hi0 := integrableOn_mul_halfSpace3_ht hq (hDUm 0 0) hΦ_mem
    have hi1 := integrableOn_mul_halfSpace3_ht hq (hDUm 1 1) hΦ_mem
    have hi2 := integrableOn_mul_halfSpace3_ht hq (hDUm 2 2) hΦ_mem
    have hi01 : Integrable (fun x ↦ DU x (0, 0) * Φ x + DU x (1, 1) * Φ x) μHs3 := hi0.add hi1
    have hrew : (fun x ↦ divOfGrad (DU x) * Φ x) =
        fun x ↦ DU x (0, 0) * Φ x + DU x (1, 1) * Φ x + DU x (2, 2) * Φ x := funext fun x ↦ by
      rw [divOfGrad_def, Fin.sum_univ_three]; ring
    rw [hrew, integral_add hi01 hi2, integral_add hi0 hi1,
      blOp3_duality hq (hK k) (hDUm 2 2) hφ]
  have hR_sum : -∫ x in halfSpace3,
      -(blOp3 hq (hK k) (hDUm 2 2) x + blOp3 hq (hKt k 0) (hDUm 2 0) x +
        blOp3 hq (hKt k 1) (hDUm 2 1) x) * (φ x : ℂ) =
      (∫ x in halfSpace3, blOp3 hq (hK k) (hDUm 2 2) x * (φ x : ℂ)) +
      (∫ x in halfSpace3, blOp3 hq (hKt k 0) (hDUm 2 0) x * (φ x : ℂ)) +
      (∫ x in halfSpace3, blOp3 hq (hKt k 1) (hDUm 2 1) x * (φ x : ℂ)) := by
    have hiK := integrableOn_mul_cc_hs_ht hq (blOp3_memLp hq (hK k) (hDUm 2 2)) hφu
    have hi0 := integrableOn_mul_cc_hs_ht hq (blOp3_memLp hq (hKt k 0) (hDUm 2 0)) hφu
    have hi1 := integrableOn_mul_cc_hs_ht hq (blOp3_memLp hq (hKt k 1) (hDUm 2 1)) hφu
    have hiK0 : Integrable (fun x ↦
        blOp3 hq (hK k) (hDUm 2 2) x * (φ x : ℂ) +
        blOp3 hq (hKt k 0) (hDUm 2 0) x * (φ x : ℂ)) μHs3 := hiK.add hi0
    have hrew : (fun x ↦ -(blOp3 hq (hK k) (hDUm 2 2) x + blOp3 hq (hKt k 0) (hDUm 2 0) x +
          blOp3 hq (hKt k 1) (hDUm 2 1) x) * (φ x : ℂ)) =
        fun x ↦ -(blOp3 hq (hK k) (hDUm 2 2) x * (φ x : ℂ) +
          blOp3 hq (hKt k 0) (hDUm 2 0) x * (φ x : ℂ) +
          blOp3 hq (hKt k 1) (hDUm 2 1) x * (φ x : ℂ)) := funext fun x ↦ by ring
    rw [hrew, integral_neg, neg_neg, integral_add hiK0 hi1, integral_add hiK hi0]
  change ∫ x in halfSpace3,
      (∑ m : Fin 3, blOp3 hq (hdmM m) ((hUm m).sub (hGm m)) x) * (partialDerivReal k φ x : ℂ) =
    -∫ x in halfSpace3,
      -(blOp3 hq (hK k) (hDUm 2 2) x + blOp3 hq (hKt k 0) (hDUm 2 0) x +
        blOp3 hq (hKt k 1) (hDUm 2 1) x) * (φ x : ℂ)
  rw [hL_sum, hsplit_UG, hdiv_pair, Fin.sum_univ_three, hU0, hU1, hU2, hdiv_sum, hR_sum]
  ring

end MasterLemma3

/-! ### Section 2: Master Lemma 4 (Curl-Free Criterion) -/

section MasterLemma4

/-- **Master Lemma 4**: if symbols $m_0, m_1, m_2$ satisfy $\tau_1 m_0 = \tau_0 m_1$ and
$\partial_x m_k = \tau_k m_2$ ($k \in \{0, 1\}$), then the vector field
$x \mapsto (\mathrm{blOp3}(m_k) f(x))_{k=0}^2$ is distributionally curl-free on `halfSpace3`. -/
theorem blOp3_curlFree_of_symbols {q : ℝ} (hq : 1 < q)
    {m : Fin 3 → ℝ → ℝ → Euc2 → ℂ} {A : Fin 3 → ℝ≥0}
    (hm : ∀ k : Fin 3, IsHardyMihlinSymbol (m k) (A k))
    (htang : ∀ x > 0, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 →
      blTau 1 ξ' * m 0 x y ξ' = blTau 0 ξ' * m 1 x y ξ')
    (hnorm : ∀ k : Fin 2, ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → ∀ x > 0,
      HasDerivAt (fun t : ℝ ↦ m k.castSucc t y ξ') (blTau k ξ' * m 2 x y ξ') x)
    {f : Euclid3 → ℂ} (hf : MemLp f (pQ3 q) μHs3) :
    IsCurlFreeOn halfSpace3 (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ blOp3 hq (hm k) hf x) := by
  rw [isCurlFreeOn_iff]
  intro k l φ hφ
  change ∫ x in halfSpace3, blOp3 hq (hm k) hf x * (partialDerivReal l φ x : ℂ) =
    ∫ x in halfSpace3, blOp3 hq (hm l) hf x * (partialDerivReal k φ x : ℂ)
  rw [blOp3_duality hq (hm k) hf (hφ.partialDerivReal l),
    blOp3_duality hq (hm l) hf (hφ.partialDerivReal k)]
  refine setIntegral_congr_fun measurableSet_halfSpace3 fun x hx ↦ ?_
  congr 1
  have hz : 0 < (half3ToProd x).1 := by
    rw [half3ToProd_fst]; exact (mem_halfSpace3_iff x).mp hx
  let ψ : 𝓓(halfProdOpen Euc2, ℂ) := testOfReal3 hφ
  have hdt (j : Fin 2) : testOfReal3 (hφ.partialDerivReal j.castSucc) = partialTestTang j ψ := by
    ext z; rw [testOfReal3_apply, partialTestTang_testOfReal3]
  have hdn : testOfReal3 (hφ.partialDerivReal 2) = partialTestNorm ψ := by
    ext z; rw [testOfReal3_apply, partialTestNorm_testOfReal3]
  have h01 : blTest (blTranspose (m 0)) (partialTestTang 1 ψ) (half3ToProd x) =
      blTest (blTranspose (m 1)) (partialTestTang 0 ψ) (half3ToProd x) := by
    refine blTest_congr_of_fourier_eq fun y hy ξ' hξ' ↦ ?_
    change m 0 y (half3ToProd x).1 (-ξ') * 𝓕 (sliceTest (partialTestTang 1 ψ) y) ξ' =
      m 1 y (half3ToProd x).1 (-ξ') * 𝓕 (sliceTest (partialTestTang 0 ψ) y) ξ'
    rw [fourier_sliceTest_partialTestTang_bt 1, fourier_sliceTest_partialTestTang_bt 0]
    have h := htang y hy (half3ToProd x).1 hz (-ξ') (neg_ne_zero.mpr hξ')
    rw [blTau_neg_hc 0, blTau_neg_hc 1] at h
    linear_combination -(𝓕 (sliceTest ψ y) ξ') * h
  have h02 : blTest (blTranspose (m 0)) (partialTestNorm ψ) (half3ToProd x) =
      blTest (blTranspose (m 2)) (partialTestTang 0 ψ) (half3ToProd x) := by
    have hd : ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → ∀ t > 0,
        HasDerivAt (fun s : ℝ ↦ m 0 s y ξ')
          ((0 : ℂ) + blTau 0 ξ' * m 2 t y ξ' + blTau 1 ξ' * (0 : ℂ)) t :=
      fun y hy ξ' hξ' t ht ↦ (hnorm 0 y hy ξ' hξ' t ht).congr_deriv (by ring)
    have hibp := blTest_transpose_ibp_norm (hm 0) isHardyMihlinSymbol_zero (hm 2)
      isHardyMihlinSymbol_zero hd ψ hz
    rw [hibp, blTest_transpose_zero_hc ψ (half3ToProd x),
      blTest_transpose_zero_hc (partialTestTang 1 ψ) (half3ToProd x)]; ring
  have h12 : blTest (blTranspose (m 1)) (partialTestNorm ψ) (half3ToProd x) =
      blTest (blTranspose (m 2)) (partialTestTang 1 ψ) (half3ToProd x) := by
    have hd : ∀ y > 0, ∀ ξ' : Euc2, ξ' ≠ 0 → ∀ t > 0,
        HasDerivAt (fun s : ℝ ↦ m 1 s y ξ')
          ((0 : ℂ) + blTau 0 ξ' * (0 : ℂ) + blTau 1 ξ' * m 2 t y ξ') t :=
      fun y hy ξ' hξ' t ht ↦ (hnorm 1 y hy ξ' hξ' t ht).congr_deriv (by ring)
    have hibp := blTest_transpose_ibp_norm (hm 1) isHardyMihlinSymbol_zero
      isHardyMihlinSymbol_zero (hm 2) hd ψ hz
    rw [hibp, blTest_transpose_zero_hc ψ (half3ToProd x),
      blTest_transpose_zero_hc (partialTestTang 0 ψ) (half3ToProd x)]; ring
  fin_cases k <;> fin_cases l
  · rfl
  · rw [hdt 1, hdt 0]; exact h01
  · rw [hdn, hdt 0]; exact h02
  · rw [hdt 0, hdt 1]; exact h01.symm
  · rfl
  · rw [hdn, hdt 1]; exact h12
  · rw [hdt 0, hdn]; exact h02.symm
  · rw [hdt 1, hdn]; exact h12.symm
  · rfl

end MasterLemma4

/-! ### Normal Boundary Cutoff and $L^2$ Normal IBP Limit -/

section NormalCutoff

lemma integrable_mul_of_memLp_two_hl {f g : Euclid3 → ℂ}
    (hf : MemLp f (pQ3 2) μHs3) (hg : MemLp g (pQ3 2) μHs3) :
    Integrable (fun x ↦ f x * g x) μHs3 := by
  have h2 : pQ3 2 = 2 := pQ3_two
  rw [h2] at hf hg
  exact (hf.integrable_mul hg).congr (Eventually.of_forall fun _ ↦ rfl)

/-- Smooth normal cutoff vanishing on $\{x_3 \le \varepsilon/2\}$ and equal to $1$ on
$\{x_3 \ge \varepsilon\}$. -/
@[expose] def normalCutoff (ε : ℝ) (x : Euclid3) : ℝ :=
  Real.smoothTransition (2 * x 2 / ε - 1)

@[simp] lemma normalCutoff_apply (ε : ℝ) (x : Euclid3) :
    normalCutoff ε x = Real.smoothTransition (2 * x 2 / ε - 1) := rfl

/-- 1D normal derivative of `normalCutoff ε`, supported in $[\varepsilon/2, \varepsilon]$ with
total integral $1$. -/
@[expose] def normalCutoffDeriv1D (ε t : ℝ) : ℝ :=
  (2 / ε) * deriv Real.smoothTransition (2 * t / ε - 1)

@[simp] lemma normalCutoffDeriv1D_apply (ε t : ℝ) :
    normalCutoffDeriv1D ε t = (2 / ε) * deriv Real.smoothTransition (2 * t / ε - 1) := rfl

lemma normalCutoff_eq_zero_of_le_half {ε : ℝ} (hε : 0 < ε) {x : Euclid3} (hx : x 2 ≤ ε / 2) :
    normalCutoff ε x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 * x 2 / ε ≤ 1 := (div_le_one hε).mpr (by linarith)
  linarith

lemma normalCutoff_eq_one_of_ge {ε : ℝ} (hε : 0 < ε) {x : Euclid3} (hx : ε ≤ x 2) :
    normalCutoff ε x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : 2 ≤ 2 * x 2 / ε := (le_div_iff₀ hε).mpr (by linarith)
  linarith

lemma abs_normalCutoff_le_one (ε : ℝ) (x : Euclid3) : |normalCutoff ε x| ≤ 1 := by
  rw [normalCutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma normalCutoff_contDiff (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (normalCutoff ε) := by
  unfold normalCutoff
  exact Real.smoothTransition.contDiff.comp
    ((((contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).div_const ε).sub
      contDiff_const))

lemma normalCutoffDeriv1D_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ normalCutoffDeriv1D ε t :=
  mul_nonneg (by positivity) Real.smoothTransition.monotone.deriv_nonneg

lemma normalCutoffDeriv1D_eq_zero_of_lt_half {ε t : ℝ} (hε : 0 < ε) (ht : t < ε / 2) :
    normalCutoffDeriv1D ε t = 0 := by
  unfold normalCutoffDeriv1D
  have hlt : 2 * t / ε - 1 < 0 := by
    have : 2 * t / ε < 1 := (div_lt_one hε).mpr (by linarith)
    linarith
  rw [Real.smoothTransition.deriv_of_neg hlt, mul_zero]

lemma normalCutoffDeriv1D_eq_zero_of_gt {ε t : ℝ} (hε : 0 < ε) (ht : ε < t) :
    normalCutoffDeriv1D ε t = 0 := by
  unfold normalCutoffDeriv1D
  have hgt : 1 < 2 * t / ε - 1 := by
    have : 2 < 2 * t / ε := (lt_div_iff₀ hε).mpr (by linarith)
    linarith
  rw [Real.smoothTransition.deriv_of_one_lt hgt, mul_zero]

lemma norm_normalCutoffDeriv1D_le {ε L : ℝ} (hε : 0 < ε)
    (hL : ∀ s : ℝ, ‖deriv Real.smoothTransition s‖ ≤ L) (t : ℝ) :
    normalCutoffDeriv1D ε t ≤ (2 / ε) * L := by
  rw [normalCutoffDeriv1D_apply]
  have h1 : deriv Real.smoothTransition (2 * t / ε - 1) ≤ L :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hL (2 * t / ε - 1))
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma normalCutoffDeriv1D_contDiff (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (normalCutoffDeriv1D ε) := by
  unfold normalCutoffDeriv1D
  have hd : ContDiff ℝ (⊤ : ℕ∞) (deriv Real.smoothTransition) := by
    simpa using (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).iterate_deriv 1
  exact contDiff_const.mul (hd.comp (((contDiff_const.mul contDiff_id).div_const ε).sub
    contDiff_const))

lemma integrableOn_normalCutoffDeriv1D {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (normalCutoffDeriv1D ε) (Ioi (0 : ℝ)) volume := by
  have hcs : HasCompactSupport (normalCutoffDeriv1D ε) :=
    HasCompactSupport.intro (isCompact_Icc (a := ε / 2) (b := ε)) fun t ht ↦ by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h
      · exact normalCutoffDeriv1D_eq_zero_of_lt_half hε h
      · exact normalCutoffDeriv1D_eq_zero_of_gt hε h
  exact ((normalCutoffDeriv1D_contDiff ε).continuous.integrable_of_hasCompactSupport
    hcs).integrableOn

lemma integral_Ioi_normalCutoffDeriv1D {ε : ℝ} (hε : 0 < ε) :
    ∫ t in Ioi (0 : ℝ), normalCutoffDeriv1D ε t = 1 := by
  have hfull : ∫ t : ℝ, normalCutoffDeriv1D ε t = 1 := by
    have heq : (fun t : ℝ ↦ normalCutoffDeriv1D ε t) =
        fun t : ℝ ↦ (2 / ε) * deriv Real.smoothTransition ((2 / ε) * (t - ε / 2)) := by
      ext t; unfold normalCutoffDeriv1D; congr 2; field_simp [hε.ne']
    rw [heq]
    exact Real.smoothTransition.integral_mul_deriv_mul_sub (ε / 2) (by positivity)
  rw [← hfull]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
  have hle : t ≤ 0 := not_lt.mp (by simpa [mem_Ioi] using ht)
  exact normalCutoffDeriv1D_eq_zero_of_lt_half hε (by linarith)

lemma partialDerivReal_normalCutoff (ε : ℝ) (k : Fin 3) (x : Euclid3) :
    partialDerivReal k (normalCutoff ε) x =
      if k = 2 then normalCutoffDeriv1D ε (x 2) else 0 := by
  let p2 : Euclid3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hlin : HasFDerivAt (fun y : Euclid3 ↦ 2 * y 2 / ε - 1) ((2 / ε) • p2) x := by
    have heq : (fun y : Euclid3 ↦ 2 * y 2 / ε - 1) =
        fun y : Euclid3 ↦ (2 / ε) * (p2 y) - 1 := by
      ext y; change 2 * y 2 / ε - 1 = (2 / ε) * y 2 - 1; ring
    rw [heq]
    exact (p2.hasFDerivAt.const_mul (2 / ε)).sub_const 1
  have hf : HasFDerivAt (normalCutoff ε)
      (deriv Real.smoothTransition (2 * x 2 / ε - 1) • ((2 / ε) • p2)) x :=
    hlin.smoothTransition
  change fderiv ℝ (normalCutoff ε) x (EuclideanSpace.single k (1 : ℝ)) = _
  rw [hf.fderiv]
  simp only [smul_apply, smul_eq_mul]
  have hp2 : p2 (EuclideanSpace.single k (1 : ℝ)) = if 2 = k then 1 else 0 := by
    change (EuclideanSpace.single k (1 : ℝ) : Euclid3) 2 = _
    simp [PiLp.single_apply, eq_comm]
  rw [hp2]
  fin_cases k <;> simp [normalCutoffDeriv1D, mul_comm]

lemma normalCutoff_mul_isSmoothCompactSupportedOn {ε : ℝ} (hε : 0 < ε)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    IsSmoothCompactSupportedOn halfSpace3 (fun x ↦ normalCutoff ε x * φ x) := by
  refine ⟨hφ.1.mul_left, (normalCutoff_contDiff ε).mul hφ.2.1, ?_⟩
  have hsub : Function.support (fun x ↦ normalCutoff ε x * φ x) ⊆ {x : Euclid3 | ε / 2 ≤ x 2} :=
    fun x hx ↦ by
      by_contra hlt
      exact hx (by dsimp only; rw [normalCutoff_eq_zero_of_le_half hε (le_of_not_ge hlt), zero_mul])
  have hcl : IsClosed {x : Euclid3 | ε / 2 ≤ x 2} :=
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  refine (closure_minimal hsub hcl).trans fun x hx ↦ ?_
  exact (mem_halfSpace3_iff x).mpr (by linarith [show ε / 2 ≤ x 2 from hx])

lemma normalCutoffDeriv1D_mul_isSmoothCompactSupportedOn {ε : ℝ} (hε : 0 < ε)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    IsSmoothCompactSupportedOn halfSpace3 (fun x ↦ normalCutoffDeriv1D ε (x 2) * φ x) := by
  refine ⟨hφ.1.mul_left,
    ((normalCutoffDeriv1D_contDiff ε).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).mul hφ.2.1, ?_⟩
  have hsub : Function.support (fun x ↦ normalCutoffDeriv1D ε (x 2) * φ x) ⊆
      {x : Euclid3 | ε / 2 ≤ x 2} := fun x hx ↦ by
    by_contra hlt
    exact hx (by
      dsimp only
      rw [normalCutoffDeriv1D_eq_zero_of_lt_half hε (lt_of_not_ge hlt), zero_mul])
  have hcl : IsClosed {x : Euclid3 | ε / 2 ≤ x 2} :=
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
  refine (closure_minimal hsub hcl).trans fun x hx ↦ ?_
  exact (mem_halfSpace3_iff x).mpr (by linarith [show ε / 2 ≤ x 2 from hx])

/-- Expressing the normal boundary-layer pairing `∫ v * (∂₂ η_ε) φ` in the $\varepsilon \to 0^+$
limit as `-(∫ v ∂₂ φ + ∫ Dv₂ φ)` for $v, Dv_2 \in L^2(\mathbb{R}^3_+)$ with $\partial_2 v = Dv_2$.
-/
theorem normal_ibp_limit_halfSpace3 {v Dv2 : Euclid3 → ℂ}
    (hv : MemLp v (pQ3 2) μHs3) (hDv2 : MemLp Dv2 (pQ3 2) μHs3)
    (hweak : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex 2) v Dv2)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    Tendsto (fun ε : ℝ ↦
      ∫ x in halfSpace3, v x * ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ))
      (𝓝[>] 0)
      (𝓝 (-((∫ x in halfSpace3, v x * (partialDerivReal 2 φ x : ℂ)) +
        (∫ x in halfSpace3, Dv2 x * (φ x : ℂ))))) := by
  have hφ_mem : MemLp (fun x ↦ (φ x : ℂ)) (pQ3 2) μHs3 :=
    ((Complex.continuous_ofReal.comp hφ.2.1.continuous).memLp_of_hasCompactSupport
      (hφ.1.comp_left Complex.ofReal_zero)).restrict halfSpace3
  have hdφ_mem : MemLp (fun x ↦ (partialDerivReal 2 φ x : ℂ)) (pQ3 2) μHs3 :=
    ((Complex.continuous_ofReal.comp
      (hφ.partialDerivReal 2).2.1.continuous).memLp_of_hasCompactSupport
      ((hφ.partialDerivReal 2).1.comp_left Complex.ofReal_zero)).restrict halfSpace3
  have hint_v : Integrable (fun x ↦ v x * (partialDerivReal 2 φ x : ℂ)) μHs3 :=
    integrable_mul_of_memLp_two_hl hv hdφ_mem
  have hint_Dv : Integrable (fun x ↦ Dv2 x * (φ x : ℂ)) μHs3 :=
    integrable_mul_of_memLp_two_hl hDv2 hφ_mem
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ x in halfSpace3, v x * ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) =
        -((∫ x in halfSpace3, v x * ((normalCutoff ε x * partialDerivReal 2 φ x : ℝ) : ℂ)) +
          (∫ x in halfSpace3, Dv2 x * ((normalCutoff ε x * φ x : ℝ) : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hηφ := normalCutoff_mul_isSmoothCompactSupportedOn hε hφ
    have hibp : ∫ x in halfSpace3,
        v x * (partialDerivReal 2 (fun y ↦ normalCutoff ε y * φ y) x : ℂ) =
        -∫ x in halfSpace3, Dv2 x * ((normalCutoff ε x * φ x : ℝ) : ℂ) := by
      simpa [multiIndexPartialDeriv_unitMultiIndex, multiIndexAbs_unitMultiIndex] using
        hweak.setIntegral_mul_eq hηφ
    have hprod : ∀ x, partialDerivReal 2 (fun y ↦ normalCutoff ε y * φ y) x =
        normalCutoffDeriv1D ε (x 2) * φ x + normalCutoff ε x * partialDerivReal 2 φ x := fun x ↦ by
      have h1 : HasFDerivAt (normalCutoff ε) (fderiv ℝ (normalCutoff ε) x) x :=
        ((normalCutoff_contDiff ε).differentiable (by simp) x).hasFDerivAt
      have h2 : HasFDerivAt φ (fderiv ℝ φ x) x :=
        (hφ.2.1.differentiable (by simp) x).hasFDerivAt
      change fderiv ℝ (normalCutoff ε * φ) x (EuclideanSpace.single 2 1) = _
      rw [(h1.mul h2).fderiv]
      simp only [add_apply, smul_apply, smul_eq_mul]
      have hnc := partialDerivReal_normalCutoff ε 2 x
      simp only [↓reduceIte] at hnc
      change normalCutoff ε x * partialDerivReal 2 φ x +
          φ x * partialDerivReal 2 (normalCutoff ε) x = _
      rw [hnc]; ring
    have hηdφ := normalCutoffDeriv1D_mul_isSmoothCompactSupportedOn hε hφ
    have hηdφ_mem : MemLp (fun x ↦ ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) (pQ3 2) μHs3 :=
      ((Complex.continuous_ofReal.comp hηdφ.2.1.continuous).memLp_of_hasCompactSupport
        (hηdφ.1.comp_left Complex.ofReal_zero)).restrict halfSpace3
    have hint1 : Integrable (fun x ↦ v x * ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) μHs3 :=
      integrable_mul_of_memLp_two_hl hv hηdφ_mem
    have hint2 : Integrable
        (fun x ↦ v x * ((normalCutoff ε x * partialDerivReal 2 φ x : ℝ) : ℂ)) μHs3 := by
      refine hint_v.norm.mono'
        (hv.aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp
            ((normalCutoff_contDiff ε).continuous.mul
              (hφ.partialDerivReal 2).2.1.continuous)).aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖v x‖ * (|normalCutoff ε x| * |partialDerivReal 2 φ x|)
          ≤ ‖v x‖ * (1 * |partialDerivReal 2 φ x|) := by
            gcongr; exact abs_normalCutoff_le_one ε x
        _ = ‖v x‖ * |partialDerivReal 2 φ x| := by ring
    have hsplit : ∫ x in halfSpace3,
        v x * (partialDerivReal 2 (fun y ↦ normalCutoff ε y * φ y) x : ℂ) =
        (∫ x in halfSpace3, v x * ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ)) +
        ∫ x in halfSpace3, v x * ((normalCutoff ε x * partialDerivReal 2 φ x : ℝ) : ℂ) := by
      rw [← integral_add hint1 hint2]
      refine setIntegral_congr_fun isOpen_halfSpace3.measurableSet fun x _ ↦ ?_
      rw [hprod x]; push_cast; ring
    rw [hsplit] at hibp
    linear_combination hibp
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  refine Tendsto.neg (Tendsto.add ?_ ?_)
  · refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖v x * (partialDerivReal 2 φ x : ℂ)‖)
      (Eventually.of_forall fun ε ↦ hv.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp
          ((normalCutoff_contDiff ε).continuous.mul
            (hφ.partialDerivReal 2).2.1.continuous)).aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun x ↦ ?_)
      hint_v.norm ?_
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖v x‖ * (|normalCutoff ε x| * |partialDerivReal 2 φ x|)
          ≤ ‖v x‖ * (1 * |partialDerivReal 2 φ x|) := by
            gcongr; exact abs_normalCutoff_le_one ε x
        _ = ‖v x‖ * |partialDerivReal 2 φ x| := by ring
    · filter_upwards [ae_restrict_mem isOpen_halfSpace3.measurableSet] with x hx
      have hx2 : 0 < x 2 := (mem_halfSpace3_iff x).mp hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx2] with ε hε
      rw [normalCutoff_eq_one_of_ge hε.1 hε.2.le, one_mul]
  · refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖Dv2 x * (φ x : ℂ)‖)
      (Eventually.of_forall fun ε ↦ hDv2.aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp
          ((normalCutoff_contDiff ε).continuous.mul hφ.2.1.continuous)).aestronglyMeasurable)
      (Eventually.of_forall fun ε ↦ Eventually.of_forall fun x ↦ ?_)
      hint_Dv.norm ?_
    · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖Dv2 x‖ * (|normalCutoff ε x| * |φ x|)
          ≤ ‖Dv2 x‖ * (1 * |φ x|) := by gcongr; exact abs_normalCutoff_le_one ε x
        _ = ‖Dv2 x‖ * |φ x| := by ring
    · filter_upwards [ae_restrict_mem isOpen_halfSpace3.measurableSet] with x hx
      have hx2 : 0 < x 2 := (mem_halfSpace3_iff x).mp hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hx2] with ε hε
      rw [normalCutoff_eq_one_of_ge hε.1 hε.2.le, one_mul]

/-- If the boundary-layer pairing `∫ v * (∂₂ η_ε) φ` tends to $0$ as $\varepsilon \to 0^+$,
then `v` satisfies the zero-extension normal integration-by-parts identity against `φ`. -/
theorem normal_ibp_eq_of_boundary_limit_zero {v Dv2 : Euclid3 → ℂ}
    (hv : MemLp v (pQ3 2) μHs3) (hDv2 : MemLp Dv2 (pQ3 2) μHs3)
    (hweak : HasComplexMultiIndexWeakDeriv halfSpace3 (unitMultiIndex 2) v Dv2)
    {φ : Euclid3 → ℝ} (hφ : IsSmoothCompactSupportedOn Set.univ φ)
    (hlim : Tendsto (fun ε : ℝ ↦
      ∫ x in halfSpace3, v x * ((normalCutoffDeriv1D ε (x 2) * φ x : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0)) :
    ∫ x in halfSpace3, v x * (partialDerivReal 2 φ x : ℂ) =
      -∫ x in halfSpace3, Dv2 x * (φ x : ℂ) := by
  have huniq := tendsto_nhds_unique (normal_ibp_limit_halfSpace3 hv hDv2 hweak hφ) hlim
  linear_combination -huniq

end NormalCutoff

end TauCeti.PDE

