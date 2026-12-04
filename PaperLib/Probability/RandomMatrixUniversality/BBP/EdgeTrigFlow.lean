module

public import PaperLib.Probability.RandomMatrixUniversality.BBP.EdgeSteinCancel
public import PaperLib.Probability.RandomMatrixUniversality.BBP.WishartGaussian

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Edge Green Function Trigonometric Interpolation Flow

This module provides the Gaussian higher-moment identities, exact trigonometric interpolation
derivative `d/dθ E[bbpECutoff (resolventEdgeIntegral (trigInterpMatrix θ X G))]`, and product-space
coordinate independence lemmas used by `EdgeGreenDerivative`.

The module is organized in three sections:
1. Standard Gaussian third and fourth moments (`0` and `3`) and entry moments of
   `realGaussianDataMatrix` and `complexGaussianDataMatrix`.
2. Exact matrix-directional derivative `d/dθ resolventEdgeIntegral (trigInterpMatrix θ X G)` and
   dominated differentiation under the product expectation `E[bbpECutoff (Y (A θ))]`.
3. Product-space four-variable independence (`indepFun_prod_pair_two`) and zero-entry commutation
   with `trigInterpMatrix`.
-/

public section

noncomputable section

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Standard Gaussian 3rd and 4th moments -/

section GaussianHigherMoments

/-- The third moment of the standard real Gaussian `N(0, 1)` vanishes. -/
theorem integral_pow_three_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 = 0 := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have h1 : ∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1 = ∫ x : ℝ, (-x) ^ 3 ∂gaussianReal 0 1 := by
    conv_lhs => rw [← hmap]
    rw [integral_map measurable_neg.aemeasurable
      ((continuous_pow 3).measurable.aestronglyMeasurable)]
  have h2 : ∫ x : ℝ, (-x) ^ 3 ∂gaussianReal 0 1 = -(∫ x : ℝ, x ^ 3 ∂gaussianReal 0 1) := by
    have hfun : (fun x : ℝ ↦ (-x) ^ 3) = fun x : ℝ ↦ -(x ^ 3) := funext fun x ↦ by ring
    rw [hfun, integral_neg]
  linarith

/-- The fourth moment of the standard real Gaussian `N(0, 1)` equals `3`. -/
theorem integral_pow_four_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hsq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id.aemeasurable] at h
    simpa [integral_id_gaussianReal] using h
  have hpdf_eq : ∀ x : ℝ,
      gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
    intro x
    rw [gaussianPDFReal_def]
    simp
  have hderiv_pdf : ∀ x : ℝ,
      HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
    intro x
    have hfun : gaussianPDFReal 0 1 =
        fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2) / 2) := funext hpdf_eq
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2) / 2) (-x) x := by
      have hp := ((hasDerivAt_pow 2 x).neg).div_const (2 : ℝ)
      convert hp using 1; ring
    have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
    convert h2 using 1; ring
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ -(t ^ 3) * gaussianPDFReal 0 1 t)
        ((x ^ 4 - 3 * x ^ 2) * gaussianPDFReal 0 1 x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 3)) (-3 * x ^ 2) x := by
      convert (hasDerivAt_pow 3 x).neg using 1; ring
    have h2 := h1.mul (hderiv_pdf x)
    convert h2 using 1; ring
  have hint_g : ∀ k : ℕ, Integrable (fun x : ℝ ↦ gaussianPDFReal 0 1 x * x ^ k) volume := by
    intro k
    have hm : Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp
      · have hlp := (memLp_id_gaussianReal' (k : ℝ≥0∞) (ENNReal.natCast_ne_top k)
          (μ := 0) (v := 1)).integrable_norm_pow (Nat.cast_ne_zero.mpr hk)
        refine hlp.mono' ((continuous_pow k).measurable.aestronglyMeasurable) ?_
        exact Eventually.of_forall fun x ↦ by simp
    rw [gaussianReal_of_var_ne_zero 0 hv] at hm
    have hw := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)).mp hm
    refine hw.congr (Eventually.of_forall fun x ↦ ?_)
    change x ^ k * (ENNReal.ofReal (gaussianPDFReal 0 1 x)).toReal = gaussianPDFReal 0 1 x * x ^ k
    rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x), mul_comm]
  have hf_int : Integrable (fun x : ℝ ↦ -(x ^ 3) * gaussianPDFReal 0 1 x) volume := by
    refine ((hint_g 3).neg).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.neg_apply]; ring
  have hf'_int : Integrable (fun x : ℝ ↦ (x ^ 4 - 3 * x ^ 2) * gaussianPDFReal 0 1 x) volume := by
    refine ((hint_g 4).sub ((hint_g 2).const_mul 3)).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]; ring
  have hzero : ∫ x : ℝ, (x ^ 4 - 3 * x ^ 2) * gaussianPDFReal 0 1 x = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf'_int hf_int
  have h4_eq : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 =
      ∫ x : ℝ, gaussianPDFReal 0 1 x * x ^ 4 := by
    simpa [smul_eq_mul] using integral_gaussianReal_eq_integral_smul (f := fun x : ℝ ↦ x ^ 4) hv
  have h2_eq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 =
      ∫ x : ℝ, gaussianPDFReal 0 1 x * x ^ 2 := by
    simpa [smul_eq_mul] using integral_gaussianReal_eq_integral_smul (f := fun x : ℝ ↦ x ^ 2) hv
  have hrew : (fun x : ℝ ↦ (x ^ 4 - 3 * x ^ 2) * gaussianPDFReal 0 1 x) =
      fun x : ℝ ↦ gaussianPDFReal 0 1 x * x ^ 4 - 3 * (gaussianPDFReal 0 1 x * x ^ 2) :=
    funext fun x ↦ by ring
  rw [hrew, integral_sub (hint_g 4) ((hint_g 2).const_mul 3), integral_const_mul,
    ← h4_eq, ← h2_eq, hsq] at hzero
  linarith

/-- Pushforward integral change-of-variables along a measure-preserving map. -/
theorem integral_comp_mp' {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → E} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable hg]

private lemma measurePreserving_realGaussian_entry {p n : ℕ} (i : Fin p) (j : Fin n) :
    MeasurePreserving (fun G : Matrix (Fin p) (Fin n) ℝ ↦ G i j)
      (stdRealMatrixMeasure p n) (gaussianReal 0 1) := by
  simp only [stdRealMatrixMeasure_def, stdRealVecMeasure_def]
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).comp
    (MeasureTheory.measurePreserving_eval
      (fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) i)

private lemma measurePreserving_complexGaussian_entry {p n : ℕ} (i : Fin p) (j : Fin n) :
    MeasurePreserving (fun G : Matrix (Fin p) (Fin n) ℂ ↦ G i j)
      (stdComplexMatrixMeasure p n) stdComplexGaussian := by
  simp only [stdComplexMatrixMeasure_def, stdComplexVecMeasure_def]
  exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ stdComplexGaussian) j).comp
    (MeasureTheory.measurePreserving_eval
      (fun _ : Fin p ↦ Measure.pi fun _ : Fin n ↦ stdComplexGaussian) i)

/-- Higher real entry moments of `realGaussianDataMatrix p n` under `stdRealMatrixMeasure p n`:
3rd moment `0` and 4th moment `3 * (n⁻¹)²`. -/
theorem realGaussianDataMatrix_entry_moments34 {p n : ℕ} (hn : 1 ≤ n) (i : Fin p) (j : Fin n) :
    (∫ G, (realGaussianDataMatrix p n G i j).re ^ 3 ∂stdRealMatrixMeasure p n = 0) ∧
    (∫ G, (realGaussianDataMatrix p n G i j).re ^ 4 ∂stdRealMatrixMeasure p n =
      3 * ((n : ℝ)⁻¹) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmp := measurePreserving_realGaussian_entry (p := p) (n := n) i j
  have hre : ∀ G : Matrix (Fin p) (Fin n) ℝ,
      (realGaussianDataMatrix p n G i j).re = (Real.sqrt (n : ℝ))⁻¹ * G i j := fun G ↦ by
    simp only [realGaussianDataMatrix_def, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.ofReal_re]
  constructor
  · have h3 : ∀ G : Matrix (Fin p) (Fin n) ℝ,
        (realGaussianDataMatrix p n G i j).re ^ 3 =
          ((Real.sqrt (n : ℝ))⁻¹) ^ 3 * (G i j) ^ 3 := fun G ↦ by rw [hre, mul_pow]
    simp_rw [h3]
    rw [integral_const_mul,
      integral_comp_mp' hmp (g := fun x : ℝ ↦ x ^ 3)
        (continuous_pow 3).measurable.aestronglyMeasurable,
      integral_pow_three_gaussianReal_zero_one, mul_zero]
  · have h4 : ∀ G : Matrix (Fin p) (Fin n) ℝ,
        (realGaussianDataMatrix p n G i j).re ^ 4 =
          ((n : ℝ)⁻¹) ^ 2 * (G i j) ^ 4 := fun G ↦ by
      rw [hre, mul_pow, inv_pow,
        show (Real.sqrt (n : ℝ)) ^ 4 = ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 by ring,
        Real.sq_sqrt hn0.le, ← inv_pow]
    simp_rw [h4]
    rw [integral_const_mul,
      integral_comp_mp' hmp (g := fun x : ℝ ↦ x ^ 4)
        (continuous_pow 4).measurable.aestronglyMeasurable,
      integral_pow_four_gaussianReal_zero_one]
    ring

/-- Higher real and imaginary entry moments of `complexGaussianDataMatrix p n` under
`stdComplexMatrixMeasure p n`: 3rd moments `0` and 4th moments `3 * ((2 * n)⁻¹)²`. -/
theorem complexGaussianDataMatrix_entry_moments34 {p n : ℕ} (hn : 1 ≤ n) (i : Fin p) (j : Fin n) :
    (∫ G, (complexGaussianDataMatrix p n G i j).re ^ 3 ∂stdComplexMatrixMeasure p n = 0) ∧
    (∫ G, (complexGaussianDataMatrix p n G i j).re ^ 4 ∂stdComplexMatrixMeasure p n =
      3 * ((2 * (n : ℝ))⁻¹) ^ 2) ∧
    (∫ G, (complexGaussianDataMatrix p n G i j).im ^ 3 ∂stdComplexMatrixMeasure p n = 0) ∧
    (∫ G, (complexGaussianDataMatrix p n G i j).im ^ 4 ∂stdComplexMatrixMeasure p n =
      3 * ((2 * (n : ℝ))⁻¹) ^ 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmp_e := measurePreserving_complexGaussian_entry (p := p) (n := n) i j
  have hmp_pair : MeasurePreserving (fun q : ℝ × ℝ ↦ (⟨q.1, q.2⟩ : ℂ))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) stdComplexGaussian := by
    have hm : Measurable (fun q : ℝ × ℝ ↦ (⟨q.1, q.2⟩ : ℂ)) := by
      have heq : (fun q : ℝ × ℝ ↦ (⟨q.1, q.2⟩ : ℂ)) =
          fun q ↦ (q.1 : ℂ) + (q.2 : ℂ) * I := by
        ext ⟨a, b⟩; simp [Complex.ext_iff]
      rw [heq]; fun_prop
    exact ⟨hm, by rw [stdComplexGaussian_def]⟩
  have hmp_re : MeasurePreserving (fun G : Matrix (Fin p) (Fin n) ℂ ↦ (G i j).re)
      (stdComplexMatrixMeasure p n) (gaussianReal 0 1) := by
    have hre_mp : MeasurePreserving Complex.re stdComplexGaussian (gaussianReal 0 1) := by
      refine ⟨Complex.continuous_re.measurable, ?_⟩
      rw [← hmp_pair.map_eq, Measure.map_map Complex.continuous_re.measurable hmp_pair.measurable]
      exact MeasureTheory.measurePreserving_fst.map_eq
    exact hre_mp.comp hmp_e
  have hmp_im : MeasurePreserving (fun G : Matrix (Fin p) (Fin n) ℂ ↦ (G i j).im)
      (stdComplexMatrixMeasure p n) (gaussianReal 0 1) := by
    have him_mp : MeasurePreserving Complex.im stdComplexGaussian (gaussianReal 0 1) := by
      refine ⟨Complex.continuous_im.measurable, ?_⟩
      rw [← hmp_pair.map_eq, Measure.map_map Complex.continuous_im.measurable hmp_pair.measurable]
      exact MeasureTheory.measurePreserving_snd.map_eq
    exact him_mp.comp hmp_e
  have hre : ∀ G : Matrix (Fin p) (Fin n) ℂ,
      (complexGaussianDataMatrix p n G i j).re = (Real.sqrt (2 * (n : ℝ)))⁻¹ * (G i j).re :=
    fun G ↦ by
      simp only [complexGaussianDataMatrix_def, Matrix.smul_apply, smul_eq_mul,
        Complex.re_ofReal_mul]
  have him : ∀ G : Matrix (Fin p) (Fin n) ℂ,
      (complexGaussianDataMatrix p n G i j).im = (Real.sqrt (2 * (n : ℝ)))⁻¹ * (G i j).im :=
    fun G ↦ by
      simp only [complexGaussianDataMatrix_def, Matrix.smul_apply, smul_eq_mul,
        Complex.im_ofReal_mul]
  have hsq4 : ((Real.sqrt (2 * (n : ℝ)))⁻¹) ^ 4 = ((2 * (n : ℝ))⁻¹) ^ 2 := by
    rw [inv_pow, show (Real.sqrt (2 * (n : ℝ))) ^ 4 = ((Real.sqrt (2 * (n : ℝ))) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by positivity), ← inv_pow]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [hre, mul_pow]
    rw [integral_const_mul,
      integral_comp_mp' hmp_re (g := fun x : ℝ ↦ x ^ 3)
        (continuous_pow 3).measurable.aestronglyMeasurable,
      integral_pow_three_gaussianReal_zero_one, mul_zero]
  · simp_rw [hre, mul_pow, hsq4]
    rw [integral_const_mul,
      integral_comp_mp' hmp_re (g := fun x : ℝ ↦ x ^ 4)
        (continuous_pow 4).measurable.aestronglyMeasurable,
      integral_pow_four_gaussianReal_zero_one]
    ring
  · simp_rw [him, mul_pow]
    rw [integral_const_mul,
      integral_comp_mp' hmp_im (g := fun x : ℝ ↦ x ^ 3)
        (continuous_pow 3).measurable.aestronglyMeasurable,
      integral_pow_three_gaussianReal_zero_one, mul_zero]
  · simp_rw [him, mul_pow, hsq4]
    rw [integral_const_mul,
      integral_comp_mp' hmp_im (g := fun x : ℝ ↦ x ^ 4)
        (continuous_pow 4).measurable.aestronglyMeasurable,
      integral_pow_four_gaussianReal_zero_one]
    ring

end GaussianHigherMoments

/-! ### Section 2: Trigonometric interpolation derivative under expectation -/

section TrigInterpDerivative

private lemma linearizedMatrix_sub_eq_fromBlocks {p n : ℕ}
    (M₁ M₂ : Matrix (Fin p) (Fin n) ℂ) (w : ℂ) :
    Matrix.linearizedMatrix M₁ w - Matrix.linearizedMatrix M₂ w =
      Matrix.fromBlocks 0 (M₁ - M₂) (M₁ - M₂)ᴴ 0 := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.linearizedMatrix_def, Matrix.conjTranspose_sub]

private lemma continuous_linearizedResolvent_param {p n : ℕ} (X : Matrix (Fin p) (Fin n) ℂ)
    {η : ℝ} (hη : 0 < η) :
    Continuous fun E : ℝ ↦ Matrix.linearizedResolvent X ((E : ℂ) + (η : ℂ) * I) := by
  refine continuous_pi fun a ↦ continuous_pi fun b ↦ continuous_iff_continuousAt.mpr fun E₀ ↦ ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  set M := (2 + |E₀| + η) / η
  have hM_nn : 0 ≤ M := by positivity
  have hbd : ∀ᶠ E : ℝ in nhds E₀,
      ‖Matrix.linearizedResolvent X ((E : ℂ) + (η : ℂ) * I) a b -
        Matrix.linearizedResolvent X ((E₀ : ℂ) + (η : ℂ) * I) a b‖ ≤
        (p : ℝ) * M ^ 2 * |E - E₀| := by
    filter_upwards [Metric.ball_mem_nhds E₀ zero_lt_one] with E hE
    rw [Metric.mem_ball, Real.dist_eq] at hE
    set w := (E : ℂ) + (η : ℂ) * I
    set w₀ := (E₀ : ℂ) + (η : ℂ) * I
    have hw : 0 < w.im := by simp [w, hη]
    have hw₀ : 0 < w₀.im := by simp [w₀, hη]
    have hG_le : ∀ x y, ‖Matrix.linearizedResolvent X w x y‖ ≤ M ∧
        ‖Matrix.linearizedResolvent X w₀ x y‖ ≤ M := fun x y ↦ by
      have hnw : ‖w‖ ≤ |E₀| + 1 + η := by
        have h1 := norm_add_le (E : ℂ) ((η : ℂ) * I)
        have h2 : |E| ≤ |E₀| + 1 := by linarith [abs_sub_abs_le_abs_sub E E₀]
        simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
          abs_of_pos hη] at h1
        linarith
      have hnw₀ : ‖w₀‖ ≤ |E₀| + η := by
        have h1 := norm_add_le (E₀ : ℂ) ((η : ℂ) * I)
        simp only [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
          abs_of_pos hη] at h1
        linarith
      refine ⟨(Matrix.norm_linearizedResolvent_apply_le X hw x y).trans ?_,
        (Matrix.norm_linearizedResolvent_apply_le X hw₀ x y).trans ?_⟩
      · rw [show w.im = η from by simp [w]]
        exact div_le_div_of_nonneg_right (max_le (by linarith [abs_nonneg E₀]) (by linarith)) hη.le
      · rw [show w₀.im = η from by simp [w₀]]
        exact div_le_div_of_nonneg_right (max_le (by linarith [abs_nonneg E₀]) (by linarith)) hη.le
    have hsub := congr_fun (congr_fun
      (Matrix.linearizedResolvent_sub_linearizedResolvent X X hw.ne' hw₀.ne') a) b
    have hmat_sub : Matrix.linearizedMatrix X w₀ - Matrix.linearizedMatrix X w =
        ((E - E₀ : ℝ) : ℂ) • Matrix.topLeftProj p n := by
      ext c d; cases c <;> cases d <;>
        simp [Matrix.linearizedMatrix_def, Matrix.topLeftProj_def, w, w₀]
      ring
    rw [Matrix.sub_apply, hmat_sub, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul] at hsub
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm |E - E₀|]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hexp : (Matrix.linearizedResolvent X w * Matrix.topLeftProj p n *
        Matrix.linearizedResolvent X w₀) a b =
        ∑ j : Fin p, Matrix.linearizedResolvent X w a (Sum.inl j) *
          Matrix.linearizedResolvent X w₀ (Sum.inl j) b := by
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.topLeftProj_def,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, Matrix.one_apply, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hexp]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin p, ‖Matrix.linearizedResolvent X w a (Sum.inl j) *
            Matrix.linearizedResolvent X w₀ (Sum.inl j) b‖
        ≤ ∑ _j : Fin p, M ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul, sq]
            exact mul_le_mul (hG_le _ _).1 (hG_le _ _).2 (norm_nonneg _) hM_nn
      _ = (p : ℝ) * M ^ 2 := by simp
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd ?_
  have ht : Tendsto (fun E : ℝ ↦ (p : ℝ) * M ^ 2 * |E - E₀|) (nhds E₀) (nhds 0) := by
    simpa using
      ((continuous_id.sub (continuous_const (y := E₀))).abs.tendsto E₀).const_mul ((p : ℝ) * M ^ 2)
  exact ht

private lemma fromBlocks_eq_sum_singleEntryBlock {p n : ℕ} (H : Matrix (Fin p) (Fin n) ℂ) :
    Matrix.fromBlocks 0 H Hᴴ 0 =
      ∑ i₀ : Fin p, ∑ μ₀ : Fin n,
        (((H i₀ μ₀).re : ℂ) • Matrix.singleEntryBlock i₀ μ₀ 1 +
          ((H i₀ μ₀).im : ℂ) • Matrix.singleEntryBlock i₀ μ₀ I) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      simp [Matrix.singleEntryBlock_apply_inl_inl]
    | inr μ =>
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.singleEntryBlock_apply_inl_inr]
      have hinner : ∀ i₀ : Fin p,
          (∑ μ₀ : Fin n, (((H i₀ μ₀).re : ℂ) * (if i = i₀ ∧ μ = μ₀ then (1 : ℂ) else 0) +
            ((H i₀ μ₀).im : ℂ) * (if i = i₀ ∧ μ = μ₀ then I else 0))) =
          if i = i₀ then H i₀ μ else 0 := fun i₀ ↦ by
        by_cases hi : i = i₀
        · subst hi
          simp only [true_and, ↓reduceIte]
          rw [Finset.sum_eq_single μ]
          · simp [Complex.re_add_im]
          · intro μ₀ _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ μ) h
        · simp only [hi, false_and, ↓reduceIte, mul_zero, add_zero, Finset.sum_const_zero]
      simp_rw [hinner]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i₀ _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
  | inr μ =>
    cases b with
    | inl i =>
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply,
        Matrix.singleEntryBlock_apply_inr_inl, Complex.star_def, map_one, Complex.conj_I]
      have hinner : ∀ i₀ : Fin p,
          (∑ μ₀ : Fin n, (((H i₀ μ₀).re : ℂ) * (if μ = μ₀ ∧ i = i₀ then (1 : ℂ) else 0) +
            ((H i₀ μ₀).im : ℂ) * (if μ = μ₀ ∧ i = i₀ then -I else 0))) =
          if i = i₀ then conj (H i₀ μ) else 0 := fun i₀ ↦ by
        by_cases hi : i = i₀
        · subst hi
          simp only [and_true, ↓reduceIte]
          rw [Finset.sum_eq_single μ]
          · simp only [↓reduceIte, mul_one]
            rw [Complex.ext_iff]; simp
          · intro μ₀ _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ μ) h
        · simp only [hi, and_false, ↓reduceIte, mul_zero, add_zero, Finset.sum_const_zero]
      simp_rw [hinner]
      rw [Finset.sum_eq_single i]
      · simp
      · intro i₀ _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    | inr ν =>
      simp [Matrix.singleEntryBlock_apply_inr_inr]

private lemma intervalIntegral_im_trace_singleEntryBlock {p n : ℕ}
    (M : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) (μ₀ : Fin n) (u : ℂ)
    {E₁ E₂ η : ℝ} (hη : 0 < η) :
    -(1 / Real.pi) * ∫ E in E₁..E₂,
        ((Matrix.topLeftProj p n * Matrix.linearizedResolvent M ((E : ℂ) + (η : ℂ) * I) *
            Matrix.singleEntryBlock i₀ μ₀ u *
            Matrix.linearizedResolvent M ((E : ℂ) + (η : ℂ) * I)).trace).im =
      iteratedDeriv 1 (fun t : ℝ ↦
        Matrix.resolventEdgeIntegral (Matrix.singleEntryUpdate M i₀ μ₀ u t) E₁ E₂ η) 0 := by
  set w : ℝ → ℂ := fun x ↦ (x : ℂ) + (η : ℂ) * I
  have hw : ∀ x : ℝ, 0 < (w x).im := fun x ↦ by simp [w, hη]
  have hG_cont : Continuous fun x : ℝ ↦ Matrix.linearizedResolvent M (w x) := by
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    have hc := continuous_linearizedResolvent_param M hη
    exact (continuous_apply b).comp ((continuous_apply a).comp hc)
  have hderiv : ∀ E ∈ Set.uIcc E₁ E₂,
      HasDerivAt (fun x : ℝ ↦
          ((Matrix.singleEntryBlock i₀ μ₀ u * Matrix.linearizedResolvent M (w x)).trace).im)
        (((Matrix.topLeftProj p n * Matrix.linearizedResolvent M (w E) *
            Matrix.singleEntryBlock i₀ μ₀ u * Matrix.linearizedResolvent M (w E)).trace).im) E := by
    intro E _
    refine Complex.imCLM.hasFDerivAt.comp_hasDerivAt E ?_
    rw [hasDerivAt_iff_tendsto_slope]
    have hcont_rhs : ContinuousAt (fun x : ℝ ↦
        (Matrix.singleEntryBlock i₀ μ₀ u * Matrix.linearizedResolvent M (w x) *
          Matrix.topLeftProj p n * Matrix.linearizedResolvent M (w E)).trace) E := by
      have hm : Continuous fun x : ℝ ↦
          (Matrix.singleEntryBlock i₀ μ₀ u * Matrix.linearizedResolvent M (w x) *
            Matrix.topLeftProj p n * Matrix.linearizedResolvent M (w E)).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        refine continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
          (continuous_finsetSum _ fun c _ ↦
            (continuous_finsetSum _ fun d _ ↦
              continuous_const.mul ((continuous_apply c).comp
                ((continuous_apply d).comp hG_cont))).mul continuous_const).mul continuous_const
      exact hm.continuousAt
    have hcyc : (Matrix.singleEntryBlock i₀ μ₀ u * Matrix.linearizedResolvent M (w E) *
        Matrix.topLeftProj p n * Matrix.linearizedResolvent M (w E)).trace =
        (Matrix.topLeftProj p n * Matrix.linearizedResolvent M (w E) *
          Matrix.singleEntryBlock i₀ μ₀ u * Matrix.linearizedResolvent M (w E)).trace := by
      calc (Matrix.singleEntryBlock i₀ μ₀ u * Matrix.linearizedResolvent M (w E) *
              Matrix.topLeftProj p n * Matrix.linearizedResolvent M (w E)).trace
          = ((Matrix.singleEntryBlock i₀ μ₀ u * Matrix.linearizedResolvent M (w E)) *
              (Matrix.topLeftProj p n * Matrix.linearizedResolvent M (w E))).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((Matrix.topLeftProj p n * Matrix.linearizedResolvent M (w E)) *
              (Matrix.singleEntryBlock i₀ μ₀ u * Matrix.linearizedResolvent M (w E))).trace :=
              Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [← hcyc]
    refine (hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxEC : ((x - E : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hx)
    have hsub := Matrix.linearizedResolvent_sub_linearizedResolvent M M (hw x).ne' (hw E).ne'
    rw [Matrix.linearizedMatrix_sub_param] at hsub
    have hdw : w E - w x = -((x - E : ℝ) : ℂ) := by simp only [w]; push_cast; ring
    rw [hdw, neg_neg, Matrix.mul_smul, Matrix.smul_mul] at hsub
    rw [slope_def_module, Complex.real_smul, Complex.ofReal_inv, ← Matrix.trace_sub,
      ← Matrix.mul_sub, hsub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    field_simp [hxEC]
  have hcont_int : Continuous fun E : ℝ ↦
      ((Matrix.topLeftProj p n * Matrix.linearizedResolvent M (w E) *
        Matrix.singleEntryBlock i₀ μ₀ u * Matrix.linearizedResolvent M (w E)).trace).im := by
    refine Complex.continuous_im.comp ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
      (continuous_finsetSum _ fun c _ ↦
        (continuous_finsetSum _ fun d _ ↦
          continuous_const.mul ((continuous_apply c).comp
            ((continuous_apply d).comp hG_cont))).mul continuous_const).mul
        ((continuous_apply a).comp ((continuous_apply b).comp hG_cont))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_int.intervalIntegrable E₁ E₂)
  rw [hftc, Matrix.trace_singleEntryBlock_mul_linearizedResolvent,
    Matrix.trace_singleEntryBlock_mul_linearizedResolvent, ← Complex.sub_im]
  have hd0 := Matrix.hasDerivAt_resolventEdgeIntegral (E₁ := E₁) (E₂ := E₂) M i₀ μ₀ u hη 0
  rw [Matrix.singleEntryUpdate_zero] at hd0
  rw [iteratedDeriv_one, hd0.deriv]

/-- Exact derivative of `θ ↦ resolventEdgeIntegral (trigInterpMatrix θ X G) E₁ E₂ η` expressed as
a sum of single-entry coordinate derivatives along `A'(θ) = -sin θ • X + cos θ • G`. -/
theorem hasDerivAt_resolventEdgeIntegral_trigInterp {p n : ℕ}
    (X G : Matrix (Fin p) (Fin n) ℂ) {E₁ E₂ η : ℝ} (hη : 0 < η) (θ₀ : ℝ) :
    let A : ℝ → Matrix (Fin p) (Fin n) ℂ := fun θ ↦ trigInterpMatrix θ X G
    let dA : Matrix (Fin p) (Fin n) ℂ :=
      ((-Real.sin θ₀ : ℝ) : ℂ) • X + ((Real.cos θ₀ : ℝ) : ℂ) • G
    HasDerivAt (fun θ : ℝ ↦ Matrix.resolventEdgeIntegral (A θ) E₁ E₂ η)
      (∑ i₀ : Fin p, ∑ μ₀ : Fin n,
        ((dA i₀ μ₀).re *
            iteratedDeriv 1 (fun t : ℝ ↦ Matrix.resolventEdgeIntegral
              (Matrix.singleEntryUpdate (A θ₀) i₀ μ₀ 1 t) E₁ E₂ η) 0 +
          (dA i₀ μ₀).im *
            iteratedDeriv 1 (fun t : ℝ ↦ Matrix.resolventEdgeIntegral
              (Matrix.singleEntryUpdate (A θ₀) i₀ μ₀ I t) E₁ E₂ η) 0))
      θ₀ := by
  intro A dA
  set w : ℝ → ℂ := fun E ↦ (E : ℂ) + (η : ℂ) * I
  have hw : ∀ E : ℝ, 0 < (w E).im := fun E ↦ by simp [w, hη]
  have hcont_G : ∀ M : Matrix (Fin p) (Fin n) ℂ,
      Continuous fun E : ℝ ↦ Matrix.linearizedResolvent M (w E) := fun M ↦
    continuous_linearizedResolvent_param M hη
  have hcont_tr : ∀ (M₁ M₂ : Matrix (Fin p) (Fin n) ℂ)
      (B : Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℂ),
      Continuous fun E : ℝ ↦
        ((Matrix.topLeftProj p n * Matrix.linearizedResolvent M₁ (w E) *
          B * Matrix.linearizedResolvent M₂ (w E)).trace).im := fun M₁ M₂ B ↦ by
    refine Complex.continuous_im.comp ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
      (continuous_finsetSum _ fun c _ ↦
        (continuous_finsetSum _ fun d _ ↦
          continuous_const.mul ((continuous_apply c).comp
            ((continuous_apply d).comp (hcont_G M₁)))).mul continuous_const).mul
        ((continuous_apply a).comp ((continuous_apply b).comp (hcont_G M₂)))
  -- Express the target derivative as a single interval integral.
  have hrhs_eq :
      ∑ i₀ : Fin p, ∑ μ₀ : Fin n,
        ((dA i₀ μ₀).re *
            iteratedDeriv 1 (fun t : ℝ ↦ Matrix.resolventEdgeIntegral
              (Matrix.singleEntryUpdate (A θ₀) i₀ μ₀ 1 t) E₁ E₂ η) 0 +
          (dA i₀ μ₀).im *
            iteratedDeriv 1 (fun t : ℝ ↦ Matrix.resolventEdgeIntegral
              (Matrix.singleEntryUpdate (A θ₀) i₀ μ₀ I t) E₁ E₂ η) 0) =
      -(1 / Real.pi) * ∫ E in E₁..E₂,
        ((Matrix.topLeftProj p n * Matrix.linearizedResolvent (A θ₀) (w E) *
          Matrix.fromBlocks 0 dA dAᴴ 0 * Matrix.linearizedResolvent (A θ₀) (w E)).trace).im := by
    have hint_eq : (fun E : ℝ ↦
        ((Matrix.topLeftProj p n * Matrix.linearizedResolvent (A θ₀) (w E) *
          Matrix.fromBlocks 0 dA dAᴴ 0 * Matrix.linearizedResolvent (A θ₀) (w E)).trace).im) =
        fun E : ℝ ↦ ∑ i₀ : Fin p, ∑ μ₀ : Fin n,
          ((dA i₀ μ₀).re *
              ((Matrix.topLeftProj p n * Matrix.linearizedResolvent (A θ₀) (w E) *
                Matrix.singleEntryBlock i₀ μ₀ 1 *
                Matrix.linearizedResolvent (A θ₀) (w E)).trace).im +
            (dA i₀ μ₀).im *
              ((Matrix.topLeftProj p n * Matrix.linearizedResolvent (A θ₀) (w E) *
                Matrix.singleEntryBlock i₀ μ₀ I *
                Matrix.linearizedResolvent (A θ₀) (w E)).trace).im) := by
      funext E
      rw [fromBlocks_eq_sum_singleEntryBlock dA, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum,
        Complex.im_sum]
      refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.im_sum]
      refine Finset.sum_congr rfl fun μ₀ _ ↦ ?_
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Complex.add_im,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.im_ofReal_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.im_ofReal_mul]
    rw [hint_eq, intervalIntegral.integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ₀ _ ↦ ?_
        rw [intervalIntegral.integral_add
            (((hcont_tr _ _ _).const_mul _).intervalIntegrable E₁ E₂)
            (((hcont_tr _ _ _).const_mul _).intervalIntegrable E₁ E₂),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, mul_add]
        rw [← intervalIntegral_im_trace_singleEntryBlock (A θ₀) i₀ μ₀ 1 hη,
          ← intervalIntegral_im_trace_singleEntryBlock (A θ₀) i₀ μ₀ I hη]
        dsimp only [w]; ring
      · intro μ₀ _
        exact (((hcont_tr _ _ _).const_mul _).add
          ((hcont_tr _ _ _).const_mul _)).intervalIntegrable E₁ E₂
    · intro i₀ _
      exact (continuous_finsetSum _ fun μ₀ _ ↦
        ((hcont_tr _ _ _).const_mul _).add
          ((hcont_tr _ _ _).const_mul _)).intervalIntegrable E₁ E₂
  rw [hrhs_eq, hasDerivAt_iff_tendsto_slope]
  -- Uniform bound `M` on resolvent entries along `E ∈ uIcc E₁ E₂` for any matrix.
  set M : ℝ := (1 + max |E₁| |E₂| + η) / η
  have hM_nn : 0 ≤ M := by positivity
  have hM_unif : ∀ (R : Matrix (Fin p) (Fin n) ℂ) (E : ℝ), E ∈ Set.uIcc E₁ E₂ →
      ∀ a b : Fin p ⊕ Fin n, ‖Matrix.linearizedResolvent R (w E) a b‖ ≤ M := by
    intro R E hE a b
    refine (Matrix.norm_linearizedResolvent_apply_le R (hw E) a b).trans ?_
    rw [show (w E).im = η from by simp [w]]
    have hEabs : |E| ≤ max |E₁| |E₂| := by
      have hm1 : |E₁| ≤ max |E₁| |E₂| := le_max_left _ _
      have hm2 : |E₂| ≤ max |E₁| |E₂| := le_max_right _ _
      rcases Set.mem_uIcc.mp hE with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact abs_le.mpr ⟨by linarith [neg_abs_le E₁, neg_abs_le E₂, hm1, hm2],
          by linarith [le_abs_self E₁, le_abs_self E₂, hm1, hm2]⟩
    have hnw : ‖w E‖ ≤ max |E₁| |E₂| + η := by
      calc ‖(E : ℂ) + (η : ℂ) * I‖ ≤ ‖(E : ℂ)‖ + ‖(η : ℂ) * I‖ := norm_add_le _ _
        _ = |E| + η := by
              rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, Complex.norm_I, mul_one, abs_of_pos hη]
        _ ≤ max |E₁| |E₂| + η := by linarith
    exact div_le_div_of_nonneg_right
      (max_le (by linarith [le_max_left |E₁| |E₂|, abs_nonneg E₁]) (by linarith)) hη.le
  -- Bound the matrix entry norms of `X`, `G`, and `fromBlocks 0 H Hᴴ 0`.
  set NX : ℝ := ∑ i₀ : Fin p, ∑ μ₀ : Fin n, (‖X i₀ μ₀‖ + ‖G i₀ μ₀‖)
  have hNX_nn : 0 ≤ NX := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  have hfrom_norm : ∀ (H : Matrix (Fin p) (Fin n) ℂ) (s : ℝ),
      (∀ i₀ μ₀, ‖H i₀ μ₀‖ ≤ s * (‖X i₀ μ₀‖ + ‖G i₀ μ₀‖)) →
      0 ≤ s →
      ∀ (M₁ M₂ : Matrix (Fin p) (Fin n) ℂ) (E : ℝ), E ∈ Set.uIcc E₁ E₂ →
        ‖(Matrix.topLeftProj p n * Matrix.linearizedResolvent M₁ (w E) *
            Matrix.fromBlocks 0 H Hᴴ 0 * Matrix.linearizedResolvent M₂ (w E)).trace‖ ≤
          2 * (p : ℝ) * M ^ 2 * s * NX := by
    intro H s hH hs M₁ M₂ E hE
    rw [Matrix.trace]
    have hdiag : ∀ x : Fin p ⊕ Fin n,
        ‖(Matrix.topLeftProj p n * Matrix.linearizedResolvent M₁ (w E) *
            Matrix.fromBlocks 0 H Hᴴ 0 * Matrix.linearizedResolvent M₂ (w E)) x x‖ ≤
          if ∃ i, x = Sum.inl i then 2 * M ^ 2 * s * NX else 0 := by
      intro x
      cases x with
      | inr μ =>
        have h0 : (Matrix.topLeftProj p n * Matrix.linearizedResolvent M₁ (w E) *
            Matrix.fromBlocks 0 H Hᴴ 0 * Matrix.linearizedResolvent M₂ (w E))
            (Sum.inr μ) (Sum.inr μ) = 0 := by
          simp [Matrix.mul_apply, Matrix.topLeftProj_def]
        simp [h0]
      | inl i =>
        simp only [Sum.inl.injEq, exists_eq', ↓reduceIte]
        have hexp : (Matrix.topLeftProj p n * Matrix.linearizedResolvent M₁ (w E) *
            Matrix.fromBlocks 0 H Hᴴ 0 * Matrix.linearizedResolvent M₂ (w E))
            (Sum.inl i) (Sum.inl i) =
            ∑ i₀ : Fin p, ∑ μ₀ : Fin n,
              (Matrix.linearizedResolvent M₁ (w E) (Sum.inl i) (Sum.inl i₀) *
                  H i₀ μ₀ * Matrix.linearizedResolvent M₂ (w E) (Sum.inr μ₀) (Sum.inl i) +
                Matrix.linearizedResolvent M₁ (w E) (Sum.inl i) (Sum.inr μ₀) *
                  conj (H i₀ μ₀) *
                    Matrix.linearizedResolvent M₂ (w E) (Sum.inl i₀) (Sum.inl i)) := by
          have hP : ∀ b, (Matrix.topLeftProj p n * Matrix.linearizedResolvent M₁ (w E))
              (Sum.inl i) b = Matrix.linearizedResolvent M₁ (w E) (Sum.inl i) b := fun b ↦ by
            simp [Matrix.mul_apply, Matrix.topLeftProj_def, Matrix.one_apply]
          rw [Matrix.mul_apply]
          simp_rw [Matrix.mul_apply (M := Matrix.topLeftProj p n *
            Matrix.linearizedResolvent M₁ (w E)), hP]
          simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
            Finset.sum_const_zero, zero_add, add_zero, Matrix.conjTranspose_apply,
            Complex.star_def, Finset.sum_mul, Finset.sum_add_distrib]
          rw [add_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun μ₀ i₀ ↦ Matrix.linearizedResolvent M₁ (w E) (Sum.inl i) (Sum.inl i₀) *
              H i₀ μ₀ * Matrix.linearizedResolvent M₂ (w E) (Sum.inr μ₀) (Sum.inl i))]
        rw [hexp]
        refine (norm_sum_le _ _).trans ?_
        have hsum_le : ∑ i₀ : Fin p, ‖∑ μ₀ : Fin n,
            (Matrix.linearizedResolvent M₁ (w E) (Sum.inl i) (Sum.inl i₀) *
                H i₀ μ₀ * Matrix.linearizedResolvent M₂ (w E) (Sum.inr μ₀) (Sum.inl i) +
              Matrix.linearizedResolvent M₁ (w E) (Sum.inl i) (Sum.inr μ₀) *
                conj (H i₀ μ₀) * Matrix.linearizedResolvent M₂ (w E) (Sum.inl i₀) (Sum.inl i))‖ ≤
            ∑ i₀ : Fin p, ∑ μ₀ : Fin n, (2 * M ^ 2 * s * (‖X i₀ μ₀‖ + ‖G i₀ μ₀‖)) := by
          refine Finset.sum_le_sum fun i₀ _ ↦ (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun μ₀ _ ↦ ?_)
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
          have h1 := mul_le_mul (hM_unif M₁ E hE (Sum.inl i) (Sum.inl i₀)) (hH i₀ μ₀)
            (norm_nonneg _) hM_nn
          have h2 := mul_le_mul h1 (hM_unif M₂ E hE (Sum.inr μ₀) (Sum.inl i))
            (norm_nonneg _) (by positivity)
          have h3 := mul_le_mul (hM_unif M₁ E hE (Sum.inl i) (Sum.inr μ₀)) (hH i₀ μ₀)
            (norm_nonneg _) hM_nn
          have h4 := mul_le_mul h3 (hM_unif M₂ E hE (Sum.inl i₀) (Sum.inl i))
            (norm_nonneg _) (by positivity)
          have hr : M * (s * (‖X i₀ μ₀‖ + ‖G i₀ μ₀‖)) * M =
              M ^ 2 * s * (‖X i₀ μ₀‖ + ‖G i₀ μ₀‖) := by ring
          linarith only [h2, h4, hr]
        refine hsum_le.trans (le_of_eq ?_)
        simp_rw [← Finset.mul_sum]; rfl
    calc ‖∑ x : Fin p ⊕ Fin n, (Matrix.topLeftProj p n * Matrix.linearizedResolvent M₁ (w E) *
            Matrix.fromBlocks 0 H Hᴴ 0 * Matrix.linearizedResolvent M₂ (w E)) x x‖
        ≤ ∑ x : Fin p ⊕ Fin n, if ∃ i, x = Sum.inl i then 2 * M ^ 2 * s * NX else 0 :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ hdiag x)
      _ = 2 * (p : ℝ) * M ^ 2 * s * NX := by
          rw [Fintype.sum_sum_type]; simp [Finset.sum_const]; ring
  -- Also bound the second-order difference when replacing `G(A θ)` by `G(A θ₀)`.
  have hdiff_G_norm : ∀ (θ : ℝ) (E : ℝ), E ∈ Set.uIcc E₁ E₂ → ∀ a b : Fin p ⊕ Fin n,
      ‖Matrix.linearizedResolvent (A θ) (w E) a b -
        Matrix.linearizedResolvent (A θ₀) (w E) a b‖ ≤
        2 * M ^ 2 * (|Real.cos θ - Real.cos θ₀| + |Real.sin θ - Real.sin θ₀|) * NX := by
    intro θ E hE a b
    have hsub := Matrix.linearizedResolvent_sub_linearizedResolvent
      (A θ) (A θ₀) (hw E).ne' (hw E).ne'
    rw [linearizedMatrix_sub_eq_fromBlocks] at hsub
    have hent : ∀ i₀ μ₀, ‖(A θ₀ - A θ) i₀ μ₀‖ ≤
        (|Real.cos θ - Real.cos θ₀| + |Real.sin θ - Real.sin θ₀|) *
          (‖X i₀ μ₀‖ + ‖G i₀ μ₀‖) := fun i₀ μ₀ ↦ by
      have heq : (A θ₀ - A θ) i₀ μ₀ =
          ((Real.cos θ₀ - Real.cos θ : ℝ) : ℂ) * X i₀ μ₀ +
          ((Real.sin θ₀ - Real.sin θ : ℝ) : ℂ) * G i₀ μ₀ := by
        simp only [A, trigInterpMatrix_def, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_sub_comm (Real.cos θ₀), abs_sub_comm (Real.sin θ₀)]
      nlinarith [norm_nonneg (X i₀ μ₀), norm_nonneg (G i₀ μ₀),
        abs_nonneg (Real.cos θ - Real.cos θ₀), abs_nonneg (Real.sin θ - Real.sin θ₀)]
    have hmat : (Matrix.linearizedResolvent (A θ) (w E) -
        Matrix.linearizedResolvent (A θ₀) (w E)) a b =
        ∑ i₀ : Fin p, ∑ μ₀ : Fin n,
          (Matrix.linearizedResolvent (A θ) (w E) a (Sum.inl i₀) *
              (A θ₀ - A θ) i₀ μ₀ * Matrix.linearizedResolvent (A θ₀) (w E) (Sum.inr μ₀) b +
            Matrix.linearizedResolvent (A θ) (w E) a (Sum.inr μ₀) *
              conj ((A θ₀ - A θ) i₀ μ₀) *
                Matrix.linearizedResolvent (A θ₀) (w E) (Sum.inl i₀) b) := by
      rw [hsub, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply]
      simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add, add_zero, Matrix.conjTranspose_apply,
        Complex.star_def, Finset.sum_mul, Finset.sum_add_distrib]
      rw [add_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun μ₀ i₀ ↦ Matrix.linearizedResolvent (A θ) (w E) a (Sum.inl i₀) *
          (A θ₀ - A θ) i₀ μ₀ * Matrix.linearizedResolvent (A θ₀) (w E) (Sum.inr μ₀) b)]
    rw [← Matrix.sub_apply, hmat]
    refine (norm_sum_le _ _).trans ?_
    have hsum : ∑ i₀ : Fin p, ‖∑ μ₀ : Fin n,
        (Matrix.linearizedResolvent (A θ) (w E) a (Sum.inl i₀) *
            (A θ₀ - A θ) i₀ μ₀ * Matrix.linearizedResolvent (A θ₀) (w E) (Sum.inr μ₀) b +
          Matrix.linearizedResolvent (A θ) (w E) a (Sum.inr μ₀) *
            conj ((A θ₀ - A θ) i₀ μ₀) * Matrix.linearizedResolvent (A θ₀) (w E) (Sum.inl i₀) b)‖ ≤
        ∑ i₀ : Fin p, ∑ μ₀ : Fin n,
          (2 * M ^ 2 * (|Real.cos θ - Real.cos θ₀| + |Real.sin θ - Real.sin θ₀|) *
            (‖X i₀ μ₀‖ + ‖G i₀ μ₀‖)) := by
      refine Finset.sum_le_sum fun i₀ _ ↦ (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun μ₀ _ ↦ ?_)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
      set δ := |Real.cos θ - Real.cos θ₀| + |Real.sin θ - Real.sin θ₀|
      have hδ_nn : 0 ≤ δ := by positivity
      have h1 := mul_le_mul (hM_unif (A θ) E hE a (Sum.inl i₀)) (hent i₀ μ₀)
        (norm_nonneg _) hM_nn
      have h2 := mul_le_mul h1 (hM_unif (A θ₀) E hE (Sum.inr μ₀) b)
        (norm_nonneg _) (by positivity)
      have h3 := mul_le_mul (hM_unif (A θ) E hE a (Sum.inr μ₀)) (hent i₀ μ₀)
        (norm_nonneg _) hM_nn
      have h4 := mul_le_mul h3 (hM_unif (A θ₀) E hE (Sum.inl i₀) b)
        (norm_nonneg _) (by positivity)
      have hr : M * (δ * (‖X i₀ μ₀‖ + ‖G i₀ μ₀‖)) * M = M ^ 2 * δ * (‖X i₀ μ₀‖ + ‖G i₀ μ₀‖) := by
        ring
      linarith only [h2, h4, hr]
    refine hsum.trans (le_of_eq ?_)
    simp_rw [← Finset.mul_sum]; rfl
  -- Combine the two error sources (`H_slope θ - dA` and `G(A θ) - G(A θ₀)`) to show slope → deriv.
  set K : ℝ := (1 / Real.pi) * |E₂ - E₁| * (2 * (p : ℝ) * M ^ 2 * NX + 4 * (p : ℝ) * M ^ 3 * NX ^ 2)
  have hK_nn : 0 ≤ K := by positivity
  have ht_cos_sl : Tendsto (fun θ : ℝ ↦ |slope Real.cos θ₀ θ - (-Real.sin θ₀)|)
      (nhdsWithin θ₀ {θ₀}ᶜ) (nhds 0) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_cos θ₀)).sub_const (-Real.sin θ₀)
    simpa using h.abs
  have ht_sin_sl : Tendsto (fun θ : ℝ ↦ |slope Real.sin θ₀ θ - Real.cos θ₀|)
      (nhdsWithin θ₀ {θ₀}ᶜ) (nhds 0) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin θ₀)).sub_const (Real.cos θ₀)
    simpa using h.abs
  have ht_cos : Tendsto (fun θ : ℝ ↦ |Real.cos θ - Real.cos θ₀|)
      (nhdsWithin θ₀ {θ₀}ᶜ) (nhds 0) := by
    have h := (((Real.continuous_cos.tendsto θ₀).mono_left
      (nhdsWithin_le_nhds (s := {θ₀}ᶜ))).sub_const (Real.cos θ₀)).abs
    simpa using h
  have ht_sin : Tendsto (fun θ : ℝ ↦ |Real.sin θ - Real.sin θ₀|)
      (nhdsWithin θ₀ {θ₀}ᶜ) (nhds 0) := by
    have h := (((Real.continuous_sin.tendsto θ₀).mono_left
      (nhdsWithin_le_nhds (s := {θ₀}ᶜ))).sub_const (Real.sin θ₀)).abs
    simpa using h
  have ht_err : Tendsto (fun θ : ℝ ↦ K *
      (|slope Real.cos θ₀ θ - (-Real.sin θ₀)| + |slope Real.sin θ₀ θ - Real.cos θ₀| +
        |Real.cos θ - Real.cos θ₀| + |Real.sin θ - Real.sin θ₀|))
      (nhdsWithin θ₀ {θ₀}ᶜ) (nhds 0) := by
    simpa using ((((ht_cos_sl.add ht_sin_sl).add ht_cos).add ht_sin).const_mul K)
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.tendsto_nhds] at ht_err
  filter_upwards [self_mem_nhdsWithin, ht_err ε hε] with θ hθ hθε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hK_nn (by positivity))] at hθε
  rw [Real.dist_eq]
  have hθne : θ - θ₀ ≠ 0 := sub_ne_zero.mpr hθ
  set Hsl : Matrix (Fin p) (Fin n) ℂ :=
    ((slope Real.cos θ₀ θ : ℝ) : ℂ) • X + ((slope Real.sin θ₀ θ : ℝ) : ℂ) • G
  have hY_slope : slope (fun r : ℝ ↦ Matrix.resolventEdgeIntegral (A r) E₁ E₂ η) θ₀ θ =
      -(1 / Real.pi) * ∫ E in E₁..E₂,
        ((Matrix.topLeftProj p n * Matrix.linearizedResolvent (A θ) (w E) *
          Matrix.fromBlocks 0 Hsl Hslᴴ 0 * Matrix.linearizedResolvent (A θ₀) (w E)).trace).im := by
    have hc_tr : ∀ r : ℝ, Continuous fun E : ℝ ↦
        ((Matrix.sampleCovResolvent (A r) (w E)).trace).im := fun r ↦ by
      have hfeq : (fun E : ℝ ↦ ((Matrix.sampleCovResolvent (A r) (w E)).trace).im) =
          fun E : ℝ ↦ ((Matrix.topLeftProj p n *
            Matrix.linearizedResolvent (A r) (w E)).trace).im :=
        funext fun E ↦ by rw [Matrix.trace_topLeftProj_mul_linearizedResolvent _ (hw E).ne']
      rw [hfeq]
      refine Complex.continuous_im.comp ?_
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
        continuous_const.mul ((continuous_apply a).comp
          ((continuous_apply b).comp (hcont_G (A r))))
    have hA_diff : A θ₀ - A θ = -(((θ - θ₀ : ℝ) : ℂ) • Hsl) := by
      have hcs : Real.cos θ₀ - Real.cos θ = -(θ - θ₀) * slope Real.cos θ₀ θ := by
        rw [slope_def_field]; field_simp [hθne]; ring
      have hsn : Real.sin θ₀ - Real.sin θ = -(θ - θ₀) * slope Real.sin θ₀ θ := by
        rw [slope_def_field]; field_simp [hθne]; ring
      have hcsC : ((Real.cos θ₀ : ℝ) : ℂ) - ((Real.cos θ : ℝ) : ℂ) =
          -((θ - θ₀ : ℝ) : ℂ) * ((slope Real.cos θ₀ θ : ℝ) : ℂ) := by
        exact_mod_cast hcs
      have hsnC : ((Real.sin θ₀ : ℝ) : ℂ) - ((Real.sin θ : ℝ) : ℂ) =
          -((θ - θ₀ : ℝ) : ℂ) * ((slope Real.sin θ₀ θ : ℝ) : ℂ) := by
        exact_mod_cast hsn
      ext i₀ μ₀
      simp only [A, Hsl, trigInterpMatrix_def, Matrix.sub_apply, Matrix.add_apply,
        Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
      linear_combination hcsC * X i₀ μ₀ + hsnC * G i₀ μ₀
    rw [slope_def_field, Matrix.resolventEdgeIntegral_def, Matrix.resolventEdgeIntegral_def,
      ← mul_sub, ← intervalIntegral.integral_sub ((hc_tr θ).intervalIntegrable E₁ E₂)
        ((hc_tr θ₀).intervalIntegrable E₁ E₂)]
    have hint_f : (fun E : ℝ ↦
        ((Matrix.sampleCovResolvent (A θ) (w E)).trace).im -
          ((Matrix.sampleCovResolvent (A θ₀) (w E)).trace).im) =
        fun E : ℝ ↦ -(θ - θ₀) *
          ((Matrix.topLeftProj p n * Matrix.linearizedResolvent (A θ) (w E) *
            Matrix.fromBlocks 0 Hsl Hslᴴ 0 *
            Matrix.linearizedResolvent (A θ₀) (w E)).trace).im := by
      funext E
      rw [← Matrix.trace_topLeftProj_mul_linearizedResolvent _ (hw E).ne',
        ← Matrix.trace_topLeftProj_mul_linearizedResolvent _ (hw E).ne',
        ← Complex.sub_im, ← Matrix.trace_sub, ← Matrix.mul_sub,
        Matrix.linearizedResolvent_sub_linearizedResolvent (A θ) (A θ₀) (hw E).ne' (hw E).ne',
        linearizedMatrix_sub_eq_fromBlocks, hA_diff, Matrix.conjTranspose_neg,
        Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
      have hfb : Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) (-(((θ - θ₀ : ℝ) : ℂ) • Hsl))
          (-(((θ - θ₀ : ℝ) : ℂ) • Hslᴴ)) (0 : Matrix (Fin n) (Fin n) ℂ) =
          (-((θ - θ₀ : ℝ) : ℂ)) • Matrix.fromBlocks 0 Hsl Hslᴴ 0 := by
        ext a b; cases a <;> cases b <;> simp <;> ring
      rw [hfb, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        show (-((θ - θ₀ : ℝ) : ℂ)) = ((-(θ - θ₀) : ℝ) : ℂ) by push_cast; ring,
        Complex.im_ofReal_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [hint_f, intervalIntegral.integral_const_mul]
    field_simp [hθne]
  rw [hY_slope, ← mul_sub, ← intervalIntegral.integral_sub
    ((hcont_tr _ _ _).intervalIntegrable E₁ E₂) ((hcont_tr _ _ _).intervalIntegrable E₁ E₂),
    abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  set e₁ : ℝ := |slope Real.cos θ₀ θ - (-Real.sin θ₀)| + |slope Real.sin θ₀ θ - Real.cos θ₀|
  set e₂ : ℝ := |Real.cos θ - Real.cos θ₀| + |Real.sin θ - Real.sin θ₀|
  have hpt : ∀ E ∈ Set.uIcc E₁ E₂,
      |((Matrix.topLeftProj p n * Matrix.linearizedResolvent (A θ) (w E) *
            Matrix.fromBlocks 0 Hsl Hslᴴ 0 *
            Matrix.linearizedResolvent (A θ₀) (w E)).trace).im -
        ((Matrix.topLeftProj p n * Matrix.linearizedResolvent (A θ₀) (w E) *
            Matrix.fromBlocks 0 dA dAᴴ 0 *
            Matrix.linearizedResolvent (A θ₀) (w E)).trace).im| ≤
        (2 * (p : ℝ) * M ^ 2 * NX + 4 * (p : ℝ) * M ^ 3 * NX ^ 2) * (e₁ + e₂) := by
    intro E hE
    rw [← Complex.sub_im, ← Matrix.trace_sub]
    refine (Complex.abs_im_le_norm _).trans ?_
    have hsplit_tr :
        Matrix.topLeftProj p n * Matrix.linearizedResolvent (A θ) (w E) *
            Matrix.fromBlocks 0 Hsl Hslᴴ 0 * Matrix.linearizedResolvent (A θ₀) (w E) -
          Matrix.topLeftProj p n * Matrix.linearizedResolvent (A θ₀) (w E) *
            Matrix.fromBlocks 0 dA dAᴴ 0 * Matrix.linearizedResolvent (A θ₀) (w E) =
        Matrix.topLeftProj p n * Matrix.linearizedResolvent (A θ) (w E) *
            Matrix.fromBlocks 0 (Hsl - dA) (Hsl - dA)ᴴ 0 *
            Matrix.linearizedResolvent (A θ₀) (w E) +
          Matrix.topLeftProj p n *
            (Matrix.linearizedResolvent (A θ) (w E) - Matrix.linearizedResolvent (A θ₀) (w E)) *
            Matrix.fromBlocks 0 dA dAᴴ 0 * Matrix.linearizedResolvent (A θ₀) (w E) := by
      have hfb : Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) ℂ) (Hsl - dA) (Hsl - dA)ᴴ
          (0 : Matrix (Fin n) (Fin n) ℂ) =
          Matrix.fromBlocks 0 Hsl Hslᴴ 0 - Matrix.fromBlocks 0 dA dAᴴ 0 := by
        ext a b; cases a <;> cases b <;> simp [Matrix.conjTranspose_sub]
      rw [hfb]; noncomm_ring
    rw [hsplit_tr, Matrix.trace_add]
    refine (norm_add_le _ _).trans ?_
    have ht1 : ‖(Matrix.topLeftProj p n * Matrix.linearizedResolvent (A θ) (w E) *
          Matrix.fromBlocks 0 (Hsl - dA) (Hsl - dA)ᴴ 0 *
          Matrix.linearizedResolvent (A θ₀) (w E)).trace‖ ≤
        2 * (p : ℝ) * M ^ 2 * e₁ * NX := by
      refine hfrom_norm (Hsl - dA) e₁ (fun i₀ μ₀ ↦ ?_) (by positivity) (A θ) (A θ₀) E hE
      have heq : (Hsl - dA) i₀ μ₀ =
          ((slope Real.cos θ₀ θ - (-Real.sin θ₀) : ℝ) : ℂ) * X i₀ μ₀ +
          ((slope Real.sin θ₀ θ - Real.cos θ₀ : ℝ) : ℂ) * G i₀ μ₀ := by
        simp only [Hsl, dA, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast; ring
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [norm_nonneg (X i₀ μ₀), norm_nonneg (G i₀ μ₀),
        abs_nonneg (slope Real.cos θ₀ θ - (-Real.sin θ₀)),
        abs_nonneg (slope Real.sin θ₀ θ - Real.cos θ₀)]
    have ht2 : ‖(Matrix.topLeftProj p n *
          (Matrix.linearizedResolvent (A θ) (w E) - Matrix.linearizedResolvent (A θ₀) (w E)) *
          Matrix.fromBlocks 0 dA dAᴴ 0 *
          Matrix.linearizedResolvent (A θ₀) (w E)).trace‖ ≤
        4 * (p : ℝ) * M ^ 3 * NX ^ 2 * e₂ := by
      have hdA_bd : ∀ i₀ μ₀, ‖dA i₀ μ₀‖ ≤ ‖X i₀ μ₀‖ + ‖G i₀ μ₀‖ := fun i₀ μ₀ ↦ by
        simp only [dA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one θ₀)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one θ₀)
      rw [Matrix.trace]
      set Δ := Matrix.linearizedResolvent (A θ) (w E) - Matrix.linearizedResolvent (A θ₀) (w E)
      have hdiag2 : ∀ x : Fin p ⊕ Fin n,
          ‖(Matrix.topLeftProj p n * Δ * Matrix.fromBlocks 0 dA dAᴴ 0 *
              Matrix.linearizedResolvent (A θ₀) (w E)) x x‖ ≤
            if ∃ i, x = Sum.inl i then 4 * M ^ 3 * NX ^ 2 * e₂ else 0 := by
        intro x
        cases x with
        | inr μ =>
          have h0 : (Matrix.topLeftProj p n * Δ * Matrix.fromBlocks 0 dA dAᴴ 0 *
              Matrix.linearizedResolvent (A θ₀) (w E)) (Sum.inr μ) (Sum.inr μ) = 0 := by
            simp [Matrix.mul_apply, Matrix.topLeftProj_def]
          simp [h0]
        | inl i =>
          simp only [Sum.inl.injEq, exists_eq', ↓reduceIte]
          have hP : ∀ b, (Matrix.topLeftProj p n * Δ) (Sum.inl i) b = Δ (Sum.inl i) b :=
            fun b ↦ by simp [Matrix.mul_apply, Matrix.topLeftProj_def, Matrix.one_apply]
          have hexp : (Matrix.topLeftProj p n * Δ * Matrix.fromBlocks 0 dA dAᴴ 0 *
              Matrix.linearizedResolvent (A θ₀) (w E)) (Sum.inl i) (Sum.inl i) =
              ∑ i₀ : Fin p, ∑ μ₀ : Fin n,
                (Δ (Sum.inl i) (Sum.inl i₀) * dA i₀ μ₀ *
                    Matrix.linearizedResolvent (A θ₀) (w E) (Sum.inr μ₀) (Sum.inl i) +
                  Δ (Sum.inl i) (Sum.inr μ₀) * conj (dA i₀ μ₀) *
                    Matrix.linearizedResolvent (A θ₀) (w E) (Sum.inl i₀) (Sum.inl i)) := by
            rw [Matrix.mul_apply]
            simp_rw [Matrix.mul_apply (M := Matrix.topLeftProj p n * Δ), hP]
            simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
              Finset.sum_const_zero, zero_add, add_zero, Matrix.conjTranspose_apply,
              Complex.star_def, Finset.sum_mul, Finset.sum_add_distrib]
            rw [add_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
              (f := fun μ₀ i₀ ↦ Δ (Sum.inl i) (Sum.inl i₀) * dA i₀ μ₀ *
                Matrix.linearizedResolvent (A θ₀) (w E) (Sum.inr μ₀) (Sum.inl i))]
          rw [hexp]
          refine (norm_sum_le _ _).trans ?_
          have hsum2 : ∑ i₀ : Fin p, ‖∑ μ₀ : Fin n,
              (Δ (Sum.inl i) (Sum.inl i₀) * dA i₀ μ₀ *
                  Matrix.linearizedResolvent (A θ₀) (w E) (Sum.inr μ₀) (Sum.inl i) +
                Δ (Sum.inl i) (Sum.inr μ₀) * conj (dA i₀ μ₀) *
                  Matrix.linearizedResolvent (A θ₀) (w E) (Sum.inl i₀) (Sum.inl i))‖ ≤
              ∑ i₀ : Fin p, ∑ μ₀ : Fin n,
                (4 * M ^ 3 * NX * e₂ * (‖X i₀ μ₀‖ + ‖G i₀ μ₀‖)) := by
            refine Finset.sum_le_sum fun i₀ _ ↦ (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun μ₀ _ ↦ ?_)
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, norm_mul, norm_mul, RCLike.norm_conj]
            have h1 := mul_le_mul (hdiff_G_norm θ E hE (Sum.inl i) (Sum.inl i₀)) (hdA_bd i₀ μ₀)
              (norm_nonneg _) (by positivity)
            have h2 := mul_le_mul h1 (hM_unif (A θ₀) E hE (Sum.inr μ₀) (Sum.inl i))
              (norm_nonneg _) (by positivity)
            have h3 := mul_le_mul (hdiff_G_norm θ E hE (Sum.inl i) (Sum.inr μ₀)) (hdA_bd i₀ μ₀)
              (norm_nonneg _) (by positivity)
            have h4 := mul_le_mul h3 (hM_unif (A θ₀) E hE (Sum.inl i₀) (Sum.inl i))
              (norm_nonneg _) (by positivity)
            have hr : 2 * M ^ 2 * e₂ * NX * (‖X i₀ μ₀‖ + ‖G i₀ μ₀‖) * M =
                2 * M ^ 3 * NX * e₂ * (‖X i₀ μ₀‖ + ‖G i₀ μ₀‖) := by ring
            dsimp only [Δ, Matrix.sub_apply]
            dsimp only [e₂] at hr ⊢
            linarith only [h2, h4, hr]
          refine hsum2.trans (le_of_eq ?_)
          simp_rw [← Finset.mul_sum]; ring
      calc ‖∑ x : Fin p ⊕ Fin n, (Matrix.topLeftProj p n * Δ * Matrix.fromBlocks 0 dA dAᴴ 0 *
              Matrix.linearizedResolvent (A θ₀) (w E)) x x‖
          ≤ ∑ x : Fin p ⊕ Fin n, if ∃ i, x = Sum.inl i then 4 * M ^ 3 * NX ^ 2 * e₂ else 0 :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ hdiag2 x)
        _ = 4 * (p : ℝ) * M ^ 3 * NX ^ 2 * e₂ := by
            rw [Fintype.sum_sum_type]; simp [Finset.sum_const]; ring
    have he1_nn : 0 ≤ e₁ := by positivity
    have he2_nn : 0 ≤ e₂ := by positivity
    have hA_nn : 0 ≤ 2 * (p : ℝ) * M ^ 2 * NX := by positivity
    have hB_nn : 0 ≤ 4 * (p : ℝ) * M ^ 3 * NX ^ 2 := by positivity
    nlinarith only [ht1, ht2, he1_nn, he2_nn, hA_nn, hB_nn]
  have hint_bd : |∫ E in E₁..E₂,
      (((Matrix.topLeftProj p n * Matrix.linearizedResolvent (A θ) (w E) *
          Matrix.fromBlocks 0 Hsl Hslᴴ 0 *
          Matrix.linearizedResolvent (A θ₀) (w E)).trace).im -
        ((Matrix.topLeftProj p n * Matrix.linearizedResolvent (A θ₀) (w E) *
          Matrix.fromBlocks 0 dA dAᴴ 0 *
          Matrix.linearizedResolvent (A θ₀) (w E)).trace).im)| ≤
      (2 * (p : ℝ) * M ^ 2 * NX + 4 * (p : ℝ) * M ^ 3 * NX ^ 2) * (e₁ + e₂) * |E₂ - E₁| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun E hE ↦ by
      rw [Real.norm_eq_abs]; exact hpt E (Set.uIoc_subset_uIcc hE)
  have hfinal : 1 / Real.pi * |∫ E in E₁..E₂,
      (((Matrix.topLeftProj p n * Matrix.linearizedResolvent (A θ) (w E) *
          Matrix.fromBlocks 0 Hsl Hslᴴ 0 *
          Matrix.linearizedResolvent (A θ₀) (w E)).trace).im -
        ((Matrix.topLeftProj p n * Matrix.linearizedResolvent (A θ₀) (w E) *
          Matrix.fromBlocks 0 dA dAᴴ 0 *
          Matrix.linearizedResolvent (A θ₀) (w E)).trace).im)| ≤ K * (e₁ + e₂) := by
    have h1 := mul_le_mul_of_nonneg_left hint_bd (one_div_nonneg.mpr Real.pi_pos.le)
    refine h1.trans (le_of_eq ?_)
    dsimp only [K]; ring
  have he_eq : e₁ + e₂ =
      |slope Real.cos θ₀ θ - (-Real.sin θ₀)| + |slope Real.sin θ₀ θ - Real.cos θ₀| +
        |Real.cos θ - Real.cos θ₀| + |Real.sin θ - Real.sin θ₀| := by
    dsimp only [e₁, e₂]; ring
  rw [← he_eq] at hθε
  exact hfinal.trans_lt hθε

/-- Differentiating `θ ↦ ∫ bbpECutoff (Y (trigInterpMatrix θ (X ω₁) (G ω₂))) ∂(P.prod PG)`
under the product integral yields the exact sum over coordinates `(i₀, μ₀)` of `E[W * F]`. -/
theorem hasDerivAt_integral_edgeCutoff_trigInterp
    {Ω ΩG : Type*} [MeasurableSpace Ω] [MeasurableSpace ΩG]
    {P : Measure Ω} {PG : Measure ΩG} [IsProbabilityMeasure P] [IsProbabilityMeasure PG]
    {p n : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℂ} {G : ΩG → Matrix (Fin p) (Fin n) ℂ}
    (hX_m : ∀ i j, AEMeasurable (fun ω ↦ X ω i j) P)
    (hG_m : ∀ i j, AEMeasurable (fun g ↦ G g i j) PG)
    (hX_int : ∀ i j, Integrable (fun ω ↦ ‖X ω i j‖) P)
    (hG_int : ∀ i j, Integrable (fun g ↦ ‖G g i j‖) PG)
    {E₁ E₂ η CF : ℝ} (hη : 0 < η) (hCF : 1 ≤ CF)
    (hF : ∀ k ≤ 5, ∀ x : ℝ, |iteratedDeriv k bbpECutoff x| ≤ CF) (θ₀ : ℝ) :
    let Pprod := P.prod PG
    let A : ℝ → Ω × ΩG → Matrix (Fin p) (Fin n) ℂ :=
      fun θ q ↦ trigInterpMatrix θ (X q.1) (G q.2)
    let Y : Matrix (Fin p) (Fin n) ℂ → ℝ := fun M ↦ Matrix.resolventEdgeIntegral M E₁ E₂ η
    let W_re : Fin p → Fin n → Ω × ΩG → ℝ := fun i₀ μ₀ q ↦
      -Real.sin θ₀ * (X q.1 i₀ μ₀).re + Real.cos θ₀ * (G q.2 i₀ μ₀).re
    let W_im : Fin p → Fin n → Ω × ΩG → ℝ := fun i₀ μ₀ q ↦
      -Real.sin θ₀ * (X q.1 i₀ μ₀).im + Real.cos θ₀ * (G q.2 i₀ μ₀).im
    let F_re : Fin p → Fin n → Matrix (Fin p) (Fin n) ℂ → ℝ := fun i₀ μ₀ M ↦
      deriv bbpECutoff (Y M) *
        iteratedDeriv 1 (fun t : ℝ ↦ Y (Matrix.singleEntryUpdate M i₀ μ₀ 1 t)) 0
    let F_im : Fin p → Fin n → Matrix (Fin p) (Fin n) ℂ → ℝ := fun i₀ μ₀ M ↦
      deriv bbpECutoff (Y M) *
        iteratedDeriv 1 (fun t : ℝ ↦ Y (Matrix.singleEntryUpdate M i₀ μ₀ I t)) 0
    HasDerivAt (fun θ : ℝ ↦ ∫ q, bbpECutoff (Y (A θ q)) ∂Pprod)
      (∑ i₀ : Fin p, ∑ μ₀ : Fin n,
        ((∫ q, W_re i₀ μ₀ q * F_re i₀ μ₀ (A θ₀ q) ∂Pprod) +
          (∫ q, W_im i₀ μ₀ q * F_im i₀ μ₀ (A θ₀ q) ∂Pprod)))
      θ₀ := by
  intro Pprod A Y W_re W_im F_re F_im
  set w₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * I
  set w₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * I
  set M : ℝ := max 1 (max 1 (max ‖w₁‖ ‖w₂‖) / η)
  have hM1 : 1 ≤ M := le_max_left _ _
  have hw₁ : 0 < w₁.im := by simp [w₁, hη]
  have hw₂ : 0 < w₂.im := by simp [w₂, hη]
  have hY'_bd : ∀ (R : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) (μ₀ : Fin n) {u : ℂ}, ‖u‖ = 1 →
      |iteratedDeriv 1 (fun t : ℝ ↦ Y (Matrix.singleEntryUpdate R i₀ μ₀ u t)) 0| ≤ 4 * M := by
    intro R i₀ μ₀ u hu
    have hM_le : ∀ x y : Fin p ⊕ Fin n,
        ‖Matrix.linearizedResolvent R w₁ x y‖ ≤ M ∧ ‖Matrix.linearizedResolvent R w₂ x y‖ ≤ M := by
      intro x y
      constructor
      · refine (Matrix.norm_linearizedResolvent_apply_le R hw₁ x y).trans ?_
        rw [show w₁.im = η from by simp [w₁]]
        exact (div_le_div_of_nonneg_right
          (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))) hη.le).trans
          (le_max_right _ _)
      · refine (Matrix.norm_linearizedResolvent_apply_le R hw₂ x y).trans ?_
        rw [show w₂.im = η from by simp [w₂]]
        exact (div_le_div_of_nonneg_right
          (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))) hη.le).trans
          (le_max_right _ _)
    have h1 := abs_iteratedDeriv_one_resolventEdgeIntegral_le (E₁ := E₁) (E₂ := E₂)
      R i₀ μ₀ hu hη (by linarith : (0 : ℝ) ≤ M) 0
      ⟨by simpa only [Matrix.singleEntryUpdate_zero] using (hM_le _ _).1,
        by simpa only [Matrix.singleEntryUpdate_zero] using (hM_le _ _).1⟩
      ⟨by simpa only [Matrix.singleEntryUpdate_zero] using (hM_le _ _).2,
        by simpa only [Matrix.singleEntryUpdate_zero] using (hM_le _ _).2⟩
    exact h1.trans (by linarith)
  have hX_aem : AEMeasurable X P :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hX_m i j
  have hG_aem : AEMeasurable G PG :=
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ hG_m i j
  have hA_aem : ∀ θ : ℝ, AEMeasurable (A θ) Pprod := fun θ ↦
    aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_pi_iff.mpr fun j ↦ by
      simp only [A, trigInterpMatrix_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact (((hX_m i j).comp_quasiMeasurePreserving
          MeasureTheory.measurePreserving_fst.quasiMeasurePreserving).const_mul _).add
        (((hG_m i j).comp_quasiMeasurePreserving
          MeasureTheory.measurePreserving_snd.quasiMeasurePreserving).const_mul _)
  have hY_cont : Continuous Y := Matrix.continuous_resolventEdgeIntegral_matrix hη
  have hF0_cont : Continuous bbpECutoff := (bbp_cd_eCut (k := (⊤ : ℕ∞))).continuous
  have hF1_cont : Continuous (deriv bbpECutoff) := continuous_deriv_edgeCutoff
  have hF1_bd : ∀ x : ℝ, |deriv bbpECutoff x| ≤ CF := fun x ↦ by
    rw [← iteratedDeriv_one]; exact hF 1 (by omega) x
  have hF0_bd : ∀ x : ℝ, |bbpECutoff x| ≤ CF := fun x ↦ by
    simpa only [iteratedDeriv_zero] using hF 0 (by omega) x
  let dFun : ℝ → Ω × ΩG → ℝ := fun θ q ↦
    ∑ i₀ : Fin p, ∑ μ₀ : Fin n,
      ((-Real.sin θ * (X q.1 i₀ μ₀).re + Real.cos θ * (G q.2 i₀ μ₀).re) *
          F_re i₀ μ₀ (A θ q) +
        (-Real.sin θ * (X q.1 i₀ μ₀).im + Real.cos θ * (G q.2 i₀ μ₀).im) *
          F_im i₀ μ₀ (A θ q))
  let bound : Ω × ΩG → ℝ := fun q ↦
    8 * CF * M * ∑ i₀ : Fin p, ∑ μ₀ : Fin n, (‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖)
  have hbound_int : Integrable bound Pprod := by
    have hterm : ∀ (i₀ : Fin p) (μ₀ : Fin n),
        Integrable (fun q : Ω × ΩG ↦ ‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖) Pprod := fun i₀ μ₀ ↦
      (MeasureTheory.measurePreserving_fst.integrable_comp_of_integrable (hX_int i₀ μ₀)).add
        (MeasureTheory.measurePreserving_snd.integrable_comp_of_integrable (hG_int i₀ μ₀))
    have hsum : Integrable (fun q : Ω × ΩG ↦
        ∑ i₀ : Fin p, ∑ μ₀ : Fin n, (‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖)) Pprod :=
      integrable_finsetSum _ fun i₀ _ ↦ integrable_finsetSum _ fun μ₀ _ ↦ hterm i₀ μ₀
    exact hsum.const_mul _
  have hterm_meas : ∀ (θ : ℝ) (i₀ : Fin p) (μ₀ : Fin n),
      AEStronglyMeasurable (fun q : Ω × ΩG ↦
        (-Real.sin θ * (X q.1 i₀ μ₀).re + Real.cos θ * (G q.2 i₀ μ₀).re) *
          F_re i₀ μ₀ (A θ q)) Pprod ∧
      AEStronglyMeasurable (fun q : Ω × ΩG ↦
        (-Real.sin θ * (X q.1 i₀ μ₀).im + Real.cos θ * (G q.2 i₀ μ₀).im) *
          F_im i₀ μ₀ (A θ q)) Pprod := fun θ i₀ μ₀ ↦ by
    have hre_m : AEMeasurable (fun q : Ω × ΩG ↦
        -Real.sin θ * (X q.1 i₀ μ₀).re + Real.cos θ * (G q.2 i₀ μ₀).re) Pprod :=
      ((Complex.continuous_re.measurable.comp_aemeasurable
          ((hX_m i₀ μ₀).comp_quasiMeasurePreserving
            MeasureTheory.measurePreserving_fst.quasiMeasurePreserving)).const_mul _).add
        ((Complex.continuous_re.measurable.comp_aemeasurable
          ((hG_m i₀ μ₀).comp_quasiMeasurePreserving
            MeasureTheory.measurePreserving_snd.quasiMeasurePreserving)).const_mul _)
    have him_m : AEMeasurable (fun q : Ω × ΩG ↦
        -Real.sin θ * (X q.1 i₀ μ₀).im + Real.cos θ * (G q.2 i₀ μ₀).im) Pprod :=
      ((Complex.continuous_im.measurable.comp_aemeasurable
          ((hX_m i₀ μ₀).comp_quasiMeasurePreserving
            MeasureTheory.measurePreserving_fst.quasiMeasurePreserving)).const_mul _).add
        ((Complex.continuous_im.measurable.comp_aemeasurable
          ((hG_m i₀ μ₀).comp_quasiMeasurePreserving
            MeasureTheory.measurePreserving_snd.quasiMeasurePreserving)).const_mul _)
    have hFre_c : Continuous (F_re i₀ μ₀) :=
      (hF1_cont.comp hY_cont).mul (continuous_iteratedDeriv_one_resolventEdgeIntegral i₀ μ₀ 1 hη)
    have hFim_c : Continuous (F_im i₀ μ₀) :=
      (hF1_cont.comp hY_cont).mul (continuous_iteratedDeriv_one_resolventEdgeIntegral i₀ μ₀ I hη)
    exact ⟨(hre_m.mul (hFre_c.measurable.comp_aemeasurable (hA_aem θ))).aestronglyMeasurable,
      (him_m.mul (hFim_c.measurable.comp_aemeasurable (hA_aem θ))).aestronglyMeasurable⟩
  have hF_meas_all : ∀ θ : ℝ, AEStronglyMeasurable (fun q ↦ bbpECutoff (Y (A θ q))) Pprod :=
    fun θ ↦ ((hF0_cont.comp hY_cont).measurable.comp_aemeasurable (hA_aem θ)).aestronglyMeasurable
  have hF_int : Integrable (fun q ↦ bbpECutoff (Y (A θ₀ q))) Pprod :=
    Integrable.of_bound (hF_meas_all θ₀) CF (Eventually.of_forall fun q ↦ by
      rw [Real.norm_eq_abs]; exact hF0_bd _)
  have hdFun_meas : AEStronglyMeasurable (dFun θ₀) Pprod :=
    Finset.aestronglyMeasurable_fun_sum _ fun i₀ _ ↦
      Finset.aestronglyMeasurable_fun_sum _ fun μ₀ _ ↦
        (hterm_meas θ₀ i₀ μ₀).1.add (hterm_meas θ₀ i₀ μ₀).2
  have hpt_bd : ∀ (q : Ω × ΩG) (θ : ℝ), ‖dFun θ q‖ ≤ bound q := by
    intro q θ
    rw [Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsum : ∑ i₀ : Fin p, |∑ μ₀ : Fin n,
        ((-Real.sin θ * (X q.1 i₀ μ₀).re + Real.cos θ * (G q.2 i₀ μ₀).re) *
            F_re i₀ μ₀ (A θ q) +
          (-Real.sin θ * (X q.1 i₀ μ₀).im + Real.cos θ * (G q.2 i₀ μ₀).im) *
            F_im i₀ μ₀ (A θ q))| ≤
        ∑ i₀ : Fin p, ∑ μ₀ : Fin n, (8 * CF * M * (‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖)) := by
      refine Finset.sum_le_sum fun i₀ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun μ₀ _ ↦ ?_)
      have hWre : |-Real.sin θ * (X q.1 i₀ μ₀).re + Real.cos θ * (G q.2 i₀ μ₀).re| ≤
          ‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖ := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_neg]
          exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)).trans
            (Complex.abs_re_le_norm _)
        · rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans
            (Complex.abs_re_le_norm _)
      have hWim : |-Real.sin θ * (X q.1 i₀ μ₀).im + Real.cos θ * (G q.2 i₀ μ₀).im| ≤
          ‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖ := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_neg]
          exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)).trans
            (Complex.abs_im_le_norm _)
        · rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans
            (Complex.abs_im_le_norm _)
      have hFre : |F_re i₀ μ₀ (A θ q)| ≤ 4 * CF * M := by
        dsimp only [F_re]; rw [abs_mul]
        have hm := mul_le_mul (hF1_bd (Y (A θ q))) (hY'_bd (A θ q) i₀ μ₀ norm_one)
          (abs_nonneg _) (by linarith)
        linarith only [hm, show CF * (4 * M) = 4 * CF * M by ring]
      have hFim : |F_im i₀ μ₀ (A θ q)| ≤ 4 * CF * M := by
        dsimp only [F_im]; rw [abs_mul]
        have hm := mul_le_mul (hF1_bd (Y (A θ q))) (hY'_bd (A θ q) i₀ μ₀ Complex.norm_I)
          (abs_nonneg _) (by linarith)
        linarith only [hm, show CF * (4 * M) = 4 * CF * M by ring]
      have m1 : |(-Real.sin θ * (X q.1 i₀ μ₀).re + Real.cos θ * (G q.2 i₀ μ₀).re) *
          F_re i₀ μ₀ (A θ q)| ≤ (‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖) * (4 * CF * M) := by
        rw [abs_mul]; exact mul_le_mul hWre hFre (abs_nonneg _) (by positivity)
      have m2 : |(-Real.sin θ * (X q.1 i₀ μ₀).im + Real.cos θ * (G q.2 i₀ μ₀).im) *
          F_im i₀ μ₀ (A θ q)| ≤ (‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖) * (4 * CF * M) := by
        rw [abs_mul]; exact mul_le_mul hWim hFim (abs_nonneg _) (by positivity)
      have heq : (‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖) * (4 * CF * M) +
          (‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖) * (4 * CF * M) =
          8 * CF * M * (‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖) := by ring
      exact (abs_add_le _ _).trans (by linarith only [m1, m2, heq])
    refine hsum.trans (le_of_eq ?_)
    dsimp only [bound]; simp_rw [← Finset.mul_sum]
  have hdiff : ∀ (q : Ω × ΩG) (θ : ℝ),
      HasDerivAt (fun r : ℝ ↦ bbpECutoff (Y (A r q))) (dFun θ q) θ := by
    intro q θ
    have hY_d := hasDerivAt_resolventEdgeIntegral_trigInterp (X q.1) (G q.2)
      (E₁ := E₁) (E₂ := E₂) hη θ
    have hF_d : HasDerivAt bbpECutoff (deriv bbpECutoff (Y (A θ q))) (Y (A θ q)) :=
      ((bbp_cd_eCut (k := (⊤ : ℕ∞))).differentiable (by decide) (Y (A θ q))).hasDerivAt
    have hcomp' : HasDerivAt (fun r : ℝ ↦ bbpECutoff (Y (A r q))) _ θ := hF_d.comp θ hY_d
    convert hcomp' using 1
    dsimp only [dFun, F_re, F_im]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ₀ _ ↦ ?_
    have hre_dA : ((((-Real.sin θ : ℝ) : ℂ) • X q.1 + ((Real.cos θ : ℝ) : ℂ) • G q.2) i₀ μ₀).re =
        -Real.sin θ * (X q.1 i₀ μ₀).re + Real.cos θ * (G q.2 i₀ μ₀).re := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_re,
        Complex.re_ofReal_mul]
    have him_dA : ((((-Real.sin θ : ℝ) : ℂ) • X q.1 + ((Real.cos θ : ℝ) : ℂ) • G q.2) i₀ μ₀).im =
        -Real.sin θ * (X q.1 i₀ μ₀).im + Real.cos θ * (G q.2 i₀ μ₀).im := by
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_im,
        Complex.im_ofReal_mul]
    rw [hre_dA, him_dA]; ring
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Set.univ)
    Filter.univ_mem (Eventually.of_forall hF_meas_all) hF_int hdFun_meas
    (Eventually.of_forall fun q θ _ ↦ hpt_bd q θ) hbound_int
    (Eventually.of_forall fun q θ _ ↦ hdiff q θ)).2
  -- Push the finite sums outside the integral.
  have hterm_int : ∀ (i₀ : Fin p) (μ₀ : Fin n),
      Integrable (fun q ↦ W_re i₀ μ₀ q * F_re i₀ μ₀ (A θ₀ q)) Pprod ∧
      Integrable (fun q ↦ W_im i₀ μ₀ q * F_im i₀ μ₀ (A θ₀ q)) Pprod := by
    intro i₀ μ₀
    have hdom : Integrable (fun q : Ω × ΩG ↦ 4 * CF * M * (‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖))
        Pprod :=
      ((MeasureTheory.measurePreserving_fst.integrable_comp_of_integrable (hX_int i₀ μ₀)).add
        (MeasureTheory.measurePreserving_snd.integrable_comp_of_integrable
          (hG_int i₀ μ₀))).const_mul _
    constructor
    · refine hdom.mono' (hterm_meas θ₀ i₀ μ₀).1 (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hW : |W_re i₀ μ₀ q| ≤ ‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖ := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_neg]
          exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ₀)).trans
            (Complex.abs_re_le_norm _)
        · rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ₀)).trans
            (Complex.abs_re_le_norm _)
      have hF' : |F_re i₀ μ₀ (A θ₀ q)| ≤ 4 * CF * M := by
        dsimp only [F_re]; rw [abs_mul]
        have hm := mul_le_mul (hF1_bd (Y (A θ₀ q))) (hY'_bd (A θ₀ q) i₀ μ₀ norm_one)
          (abs_nonneg _) (by linarith)
        linarith only [hm, show CF * (4 * M) = 4 * CF * M by ring]
      have hm := mul_le_mul hW hF' (abs_nonneg _) (by positivity)
      linarith only [hm, show (‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖) * (4 * CF * M) =
        4 * CF * M * (‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖) by ring]
    · refine hdom.mono' (hterm_meas θ₀ i₀ μ₀).2 (Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have hW : |W_im i₀ μ₀ q| ≤ ‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖ := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_neg]
          exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ₀)).trans
            (Complex.abs_im_le_norm _)
        · rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ₀)).trans
            (Complex.abs_im_le_norm _)
      have hF' : |F_im i₀ μ₀ (A θ₀ q)| ≤ 4 * CF * M := by
        dsimp only [F_im]; rw [abs_mul]
        have hm := mul_le_mul (hF1_bd (Y (A θ₀ q))) (hY'_bd (A θ₀ q) i₀ μ₀ Complex.norm_I)
          (abs_nonneg _) (by linarith)
        linarith only [hm, show CF * (4 * M) = 4 * CF * M by ring]
      have hm := mul_le_mul hW hF' (abs_nonneg _) (by positivity)
      linarith only [hm, show (‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖) * (4 * CF * M) =
        4 * CF * M * (‖X q.1 i₀ μ₀‖ + ‖G q.2 i₀ μ₀‖) by ring]
  have hint_eq : ∫ q, dFun θ₀ q ∂Pprod =
      ∑ i₀ : Fin p, ∑ μ₀ : Fin n,
        ((∫ q, W_re i₀ μ₀ q * F_re i₀ μ₀ (A θ₀ q) ∂Pprod) +
          (∫ q, W_im i₀ μ₀ q * F_im i₀ μ₀ (A θ₀ q) ∂Pprod)) := by
    have hpair_int : ∀ (i₀ : Fin p) (μ₀ : Fin n),
        Integrable (fun q ↦ W_re i₀ μ₀ q * F_re i₀ μ₀ (A θ₀ q) +
          W_im i₀ μ₀ q * F_im i₀ μ₀ (A θ₀ q)) Pprod :=
      fun i₀ μ₀ ↦ (hterm_int i₀ μ₀).1.add (hterm_int i₀ μ₀).2
    have hrow_int : ∀ i₀ : Fin p,
        Integrable (fun q ↦ ∑ μ₀ : Fin n, (W_re i₀ μ₀ q * F_re i₀ μ₀ (A θ₀ q) +
          W_im i₀ μ₀ q * F_im i₀ μ₀ (A θ₀ q))) Pprod :=
      fun i₀ ↦ integrable_finsetSum _ fun μ₀ _ ↦ hpair_int i₀ μ₀
    change ∫ q, ∑ i₀ : Fin p, ∑ μ₀ : Fin n,
      (W_re i₀ μ₀ q * F_re i₀ μ₀ (A θ₀ q) + W_im i₀ μ₀ q * F_im i₀ μ₀ (A θ₀ q)) ∂Pprod = _
    rw [integral_finsetSum _ fun i₀ _ ↦ hrow_int i₀]
    refine Finset.sum_congr rfl fun i₀ _ ↦ ?_
    rw [integral_finsetSum _ fun μ₀ _ ↦ hpair_int i₀ μ₀]
    refine Finset.sum_congr rfl fun μ₀ _ ↦ ?_
    exact integral_add (hterm_int i₀ μ₀).1 (hterm_int i₀ μ₀).2
  rwa [hint_eq] at hmain

end TrigInterpDerivative

/-! ### Section 3: Product-space coordinate independence and higher-derivative regularity -/

section ProductIndepAndRegularity

private lemma map_comp_fst {Ω₁ Ω₂ γ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace γ] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {f : Ω₁ → γ} (hf : AEMeasurable f P₁) :
    (P₁.prod P₂).map (fun p : Ω₁ × Ω₂ ↦ f p.1) = P₁.map f := by
  have hf_mp := MeasureTheory.measurePreserving_fst (μ := P₁) (ν := P₂)
  have hf' : AEMeasurable f ((P₁.prod P₂).map Prod.fst) := hf_mp.map_eq.symm ▸ hf
  calc (P₁.prod P₂).map (fun p : Ω₁ × Ω₂ ↦ f p.1)
      = ((P₁.prod P₂).map Prod.fst).map f :=
          (AEMeasurable.map_map_of_aemeasurable hf' measurable_fst.aemeasurable).symm
    _ = P₁.map f := by rw [hf_mp.map_eq]

private lemma map_comp_snd {Ω₁ Ω₂ γ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace γ] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {f : Ω₂ → γ} (hf : AEMeasurable f P₂) :
    (P₁.prod P₂).map (fun p : Ω₁ × Ω₂ ↦ f p.2) = P₂.map f := by
  have hs_mp := MeasureTheory.measurePreserving_snd (μ := P₁) (ν := P₂)
  have hf' : AEMeasurable f ((P₁.prod P₂).map Prod.snd) := hs_mp.map_eq.symm ▸ hf
  calc (P₁.prod P₂).map (fun p : Ω₁ × Ω₂ ↦ f p.2)
      = ((P₁.prod P₂).map Prod.snd).map f :=
          (AEMeasurable.map_map_of_aemeasurable hf' measurable_snd.aemeasurable).symm
    _ = P₂.map f := by rw [hs_mp.map_eq]

/-- Four-variable product independence: if `A₁ ⊥ B₁` under `P₁` and `A₂ ⊥ B₂` under `P₂`, then
`(A₁, A₂) ⊥ (B₁, B₂)` under `P₁.prod P₂`. -/
theorem indepFun_prod_pair_two {Ω₁ Ω₂ α₁ β₁ α₂ β₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace α₁] [MeasurableSpace β₁]
    [MeasurableSpace α₂] [MeasurableSpace β₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {A₁ : Ω₁ → α₁} {B₁ : Ω₁ → β₁} {A₂ : Ω₂ → α₂} {B₂ : Ω₂ → β₂}
    (hA₁ : AEMeasurable A₁ P₁) (hB₁ : AEMeasurable B₁ P₁)
    (hA₂ : AEMeasurable A₂ P₂) (hB₂ : AEMeasurable B₂ P₂)
    (h1 : IndepFun A₁ B₁ P₁) (h2 : IndepFun A₂ B₂ P₂) :
    IndepFun (fun p : Ω₁ × Ω₂ ↦ (A₁ p.1, A₂ p.2))
      (fun p : Ω₁ × Ω₂ ↦ (B₁ p.1, B₂ p.2)) (P₁.prod P₂) := by
  set P := P₁.prod P₂
  have hf_mp := MeasureTheory.measurePreserving_fst (μ := P₁) (ν := P₂)
  have hs_mp := MeasureTheory.measurePreserving_snd (μ := P₁) (ν := P₂)
  have hA1 : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ A₁ p.1) P :=
    hA₁.comp_quasiMeasurePreserving hf_mp.quasiMeasurePreserving
  have hB1 : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ B₁ p.1) P :=
    hB₁.comp_quasiMeasurePreserving hf_mp.quasiMeasurePreserving
  have hA2 : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ A₂ p.2) P :=
    hA₂.comp_quasiMeasurePreserving hs_mp.quasiMeasurePreserving
  have hB2 : AEMeasurable (fun p : Ω₁ × Ω₂ ↦ B₂ p.2) P :=
    hB₂.comp_quasiMeasurePreserving hs_mp.quasiMeasurePreserving
  have h12 : IndepFun (fun p : Ω₁ × Ω₂ ↦ (A₂ p.2, B₂ p.2))
      (fun p : Ω₁ × Ω₂ ↦ (A₁ p.1, B₁ p.1)) P := by
    have hmap : P.map (fun p : Ω₁ × Ω₂ ↦ ((A₂ p.2, B₂ p.2), (A₁ p.1, B₁ p.1))) =
        (P.map (fun p ↦ (A₂ p.2, B₂ p.2))).prod (P.map (fun p ↦ (A₁ p.1, B₁ p.1))) := by
      have hlhs : P.map (fun p : Ω₁ × Ω₂ ↦ ((A₂ p.2, B₂ p.2), (A₁ p.1, B₁ p.1))) =
          ((P₁.map (fun ω₁ ↦ (A₁ ω₁, B₁ ω₁))).prod (P₂.map (fun ω₂ ↦ (A₂ ω₂, B₂ ω₂)))).map
            Prod.swap := by
        dsimp only [P]
        rw [Measure.map_prod_map_of_aemeasurable P₁ P₂ (hA₁.prodMk hB₁) (hA₂.prodMk hB₂),
          AEMeasurable.map_map_of_aemeasurable measurable_swap.aemeasurable
            ((hA₁.prodMk hB₁).prodMap (hA₂.prodMk hB₂))]
        rfl
      have : IsProbabilityMeasure (P₁.map (fun ω₁ ↦ (A₁ ω₁, B₁ ω₁))) :=
        (Measure.isProbabilityMeasure_map_iff (hA₁.prodMk hB₁)).mpr inferInstance
      have : IsProbabilityMeasure (P₂.map (fun ω₂ ↦ (A₂ ω₂, B₂ ω₂))) :=
        (Measure.isProbabilityMeasure_map_iff (hA₂.prodMk hB₂)).mpr inferInstance
      rw [hlhs, Measure.prod_swap, map_comp_fst (hA₁.prodMk hB₁), map_comp_snd (hA₂.prodMk hB₂)]
    exact (indepFun_iff_map_prod_eq_prod_map_map (hA2.prodMk hB2) (hA1.prodMk hB1)).mpr hmap
  have hA1_B1 : IndepFun (fun p : Ω₁ × Ω₂ ↦ A₁ p.1) (fun p : Ω₁ × Ω₂ ↦ B₁ p.1) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hA1 hB1,
      map_comp_fst (hA₁.prodMk hB₁), map_comp_fst hA₁, map_comp_fst hB₁]
    exact (indepFun_iff_map_prod_eq_prod_map_map hA₁ hB₁).mp h1
  have hA2_B2 : IndepFun (fun p : Ω₁ × Ω₂ ↦ A₂ p.2) (fun p : Ω₁ × Ω₂ ↦ B₂ p.2) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hA2 hB2,
      map_comp_snd (hA₂.prodMk hB₂), map_comp_snd hA₂, map_comp_snd hB₂]
    exact (indepFun_iff_map_prod_eq_prod_map_map hA₂ hB₂).mp h2
  -- Step 1: `((A₂, B₂), A₁) ⊥ B₁` -> reorder to `((A₁, A₂), B₂) ⊥ B₁`.
  have hstep1 := (indepFun_pair_of_indepFun_prod (hA2.prodMk hB2) hA1 hB1 h12 hA1_B1).2
  have hreorder : Measurable (fun q : (α₂ × β₂) × α₁ ↦ ((q.2, q.1.1), q.1.2)) :=
    (measurable_snd.prodMk (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)
  have hX_Y_Z : IndepFun (fun p : Ω₁ × Ω₂ ↦ ((A₁ p.1, A₂ p.2), B₂ p.2))
      (fun p : Ω₁ × Ω₂ ↦ B₁ p.1) P := hstep1.comp hreorder measurable_id
  -- Step 2: `A₁ ⊥ (A₂, B₂)` and `A₂ ⊥ B₂` -> `(A₁, A₂) ⊥ B₂`.
  have hA1_2 : IndepFun (fun p : Ω₁ × Ω₂ ↦ A₁ p.1) (fun p : Ω₁ × Ω₂ ↦ (A₂ p.2, B₂ p.2)) P :=
    h12.symm.comp measurable_fst measurable_id
  have hX_Y : IndepFun (fun p : Ω₁ × Ω₂ ↦ (A₁ p.1, A₂ p.2)) (fun p : Ω₁ × Ω₂ ↦ B₂ p.2) P :=
    (indepFun_pair_of_indepFun_prod hA1 hA2 hB2 hA1_2 hA2_B2).2
  -- Step 3: `((A₁, A₂), B₂) ⊥ B₁` and `(A₁, A₂) ⊥ B₂` -> `(A₁, A₂) ⊥ (B₁, B₂)`.
  set Xf : Ω₁ × Ω₂ → α₁ × α₂ := fun p ↦ (A₁ p.1, A₂ p.2)
  set Yf : Ω₁ × Ω₂ → β₂ := fun p ↦ B₂ p.2
  set Zf : Ω₁ × Ω₂ → β₁ := fun p ↦ B₁ p.1
  have hXf : AEMeasurable Xf P := hA1.prodMk hA2
  have hXYZ_map : P.map (fun p ↦ ((Xf p, Yf p), Zf p)) =
      ((P.map Xf).prod (P.map Yf)).prod (P.map Zf) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hXf.prodMk hB2) hB1).mp hX_Y_Z,
      (indepFun_iff_map_prod_eq_prod_map_map hXf hB2).mp hX_Y]
  have : IsProbabilityMeasure (P.map Xf) :=
    (Measure.isProbabilityMeasure_map_iff hXf).mpr inferInstance
  have : IsProbabilityMeasure (P.map Yf) :=
    (Measure.isProbabilityMeasure_map_iff hB2).mpr inferInstance
  have : IsProbabilityMeasure (P.map Zf) :=
    (Measure.isProbabilityMeasure_map_iff hB1).mpr inferInstance
  have hX_YZ : IndepFun Xf (fun p ↦ (Yf p, Zf p)) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hXf (hB2.prodMk hB1)]
    have hlhs : P.map (fun p ↦ (Xf p, (Yf p, Zf p))) =
        (P.map (fun p ↦ ((Xf p, Yf p), Zf p))).map MeasurableEquiv.prodAssoc := by
      rw [AEMeasurable.map_map_of_aemeasurable
        MeasurableEquiv.prodAssoc.measurable.aemeasurable ((hXf.prodMk hB2).prodMk hB1)]
      rfl
    have hYZ : P.map (fun p ↦ (Yf p, Zf p)) = (P.map Yf).prod (P.map Zf) := by
      have hproj : (fun p ↦ (Yf p, Zf p)) = Prod.snd ∘ (fun p ↦ (Xf p, (Yf p, Zf p))) := rfl
      rw [hproj, ← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable
        (hXf.prodMk (hB2.prodMk hB1)), hlhs, hXYZ_map, Measure.prodAssoc_prod, Measure.map_snd_prod]
      simp
    rw [hlhs, hXYZ_map, Measure.prodAssoc_prod, hYZ]
  exact hX_YZ.comp measurable_id measurable_swap

/-- Commutation of `zeroEntryRe` with trigonometric matrix interpolation. -/
theorem zeroEntryRe_trigInterpMatrix {p n : ℕ} (θ : ℝ)
    (M₁ M₂ : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) (μ₀ : Fin n) :
    Matrix.zeroEntryRe (trigInterpMatrix θ M₁ M₂) i₀ μ₀ =
      trigInterpMatrix θ (Matrix.zeroEntryRe M₁ i₀ μ₀) (Matrix.zeroEntryRe M₂ i₀ μ₀) := by
  rw [trigInterpMatrix_def, trigInterpMatrix_def]
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [Matrix.zeroEntryRe_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rw [Complex.ext_iff]; simp
  · rfl

/-- Commutation of `zeroEntryIm` with trigonometric matrix interpolation. -/
theorem zeroEntryIm_trigInterpMatrix {p n : ℕ} (θ : ℝ)
    (M₁ M₂ : Matrix (Fin p) (Fin n) ℂ) (i₀ : Fin p) (μ₀ : Fin n) :
    Matrix.zeroEntryIm (trigInterpMatrix θ M₁ M₂) i₀ μ₀ =
      trigInterpMatrix θ (Matrix.zeroEntryIm M₁ i₀ μ₀) (Matrix.zeroEntryIm M₂ i₀ μ₀) := by
  rw [trigInterpMatrix_def, trigInterpMatrix_def]
  ext i j
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  simp only [Matrix.zeroEntryIm_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rw [Complex.ext_iff]; simp
  · rfl

end ProductIndepAndRegularity

end ProbabilityTheory
