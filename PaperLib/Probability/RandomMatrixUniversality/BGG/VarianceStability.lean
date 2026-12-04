module

public import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleLaw
public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent
public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Semicircle.LocationScale

/-!
# Semicircle Spectral Stability, IVT Continuity, and Generalized Wigner Vector Stability

Under standard Lean axioms, deterministic stability engine for the entrywise local semicircle law,
the optimal
averaged local semicircle law, and the exterior operator-norm bound:

1. **Quantitative semicircle transform and discriminant bounds**: lower bound
   `(1 + ‖z‖)⁻¹ ≤ ‖m_sc(z)‖`, exact imaginary-part identity
   `(1 - ‖m_sc(z)‖²) Im m_sc(z) = Im z · ‖m_sc(z)‖²`, discriminant lower bounds
   `2 Im m_sc(z) + Im z ≤ ‖D(z)‖` and `√(2 Im z) ≤ ‖D(z)‖`, and exterior contraction
   `2.1 ≤ |Re z| → Im m_sc(z) ≤ 100 Im z ∧ ‖m_sc(z)‖² ≤ 100 / 101`.
2. **Vertical monotonicity and IVT branch selection**: `η ↦ ‖D(E + i η)‖` is strictly increasing
   and `η ↦ Ψ_N(E + i η)` is antitone on `(0, ∞)`, yielding a direct intermediate-value branch
   selection lemma and a universal two-case `O(1 / (N η))` quadratic stability dichotomy valid
   uniformly across the bulk, spectral edges, and exterior.
3. **Inner-product `1^⊥` stability for generalized Wigner variance profiles**: Dirichlet-form
   spectral-gap estimate `‖⟨u, S u⟩‖ ≤ (1 - c₁ / 2) ‖u‖₂²` on `∑ u_i = 0`, giving the explicit
   `L^∞` inversion bound `‖u‖_∞ ≤ (1 + 4 c₂ / c₁) ‖u - m² P_⊥(S u)‖_∞` without matrix inversion.
4. **Generalized Wigner self-consistent vector stability**: exact algebraic perturbation identity
   yielding both exterior diagonal-dominance stability and general interior/edge fluctuation and
   semicircle-residual bounds.
-/

public section
noncomputable section

open Complex MeasureTheory Set TauCeti.Probability
open scoped ComplexConjugate NNReal

namespace ProbabilityTheory

/-! ### 1. Quantitative semicircle Stieltjes transform and discriminant bounds -/

section SemicircleBounds

/-- Lower bound `(1 + ‖z‖)⁻¹ ≤ ‖m_sc(z)‖` for `0 < z.im`. -/
theorem bgg_norm_resTrans_semi_ge {z : ℂ} (hz : 0 < z.im) :
    (1 + ‖z‖)⁻¹ ≤ ‖resolventTransform (semicircleReal 0 1) z‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_eq := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at hm_eq
  have hm1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  have h1 : (1 : ℝ) ≤ ‖m‖ * (1 + ‖z‖) := by
    have hneg : -(m * (m + z)) = (1 : ℂ) := by
      simp only [NNReal.coe_one, ofReal_one, ofReal_zero, sub_zero, one_mul] at hm_eq
      linear_combination -hm_eq
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
      _ = ‖-(m * (m + z))‖ := by rw [hneg]
      _ = ‖m‖ * ‖m + z‖ := by rw [norm_neg, norm_mul]
      _ ≤ ‖m‖ * (‖m‖ + ‖z‖) := mul_le_mul_of_nonneg_left (norm_add_le m z) (norm_nonneg m)
      _ ≤ ‖m‖ * (1 + ‖z‖) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg m)
  rw [inv_le_iff_one_le_mul₀' (by positivity : 0 < 1 + ‖z‖), mul_comm]
  exact h1

/-- Exact identity `(1 - ‖m_sc(z)‖²) * Im m_sc(z) = Im z * ‖m_sc(z)‖²` for `0 < z.im`. -/
theorem one_sub_norm_sq_mul_im_resolventTransform {z : ℂ} (hz : 0 < z.im) :
    (1 - ‖resolventTransform (semicircleReal 0 1) z‖ ^ 2) *
        (resolventTransform (semicircleReal 0 1) z).im =
      z.im * ‖resolventTransform (semicircleReal 0 1) z‖ ^ 2 := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hm_eq := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at hm_eq
  simp only [NNReal.coe_one, ofReal_one, ofReal_zero, sub_zero, one_mul] at hm_eq
  have hz_eq : z = -(m + m⁻¹) := mul_right_cancel₀ hm_ne <| by
    rw [neg_mul, add_mul, inv_mul_cancel₀ hm_ne]; linear_combination hm_eq
  have him : z.im = m.im * ((Complex.normSq m)⁻¹ - 1) := by
    have h1 := congr_arg Complex.im hz_eq
    rw [neg_im, add_im, Complex.inv_im] at h1; rw [h1]; ring
  have hnsq_pos : 0 < Complex.normSq m := Complex.normSq_pos.mpr hm_ne
  rw [← Complex.normSq_eq_norm_sq, him]
  field_simp [hnsq_pos.ne']

/-- Lower bound `2 * Im m_sc(z) + Im z ≤ ‖semicircleStabilityDenom 0 1 z‖`. -/
theorem two_mul_im_add_im_le_norm_semicircleStabilityDenom (z : ℂ) :
    2 * (resolventTransform (semicircleReal 0 1) z).im + z.im ≤
      ‖semicircleStabilityDenom 0 1 z‖ := by
  have him : (semicircleStabilityDenom 0 1 z).im =
      2 * (resolventTransform (semicircleReal 0 1) z).im + z.im := by
    rw [semicircleStabilityDenom_def]
    simp only [NNReal.coe_one, ofReal_one, mul_one, ofReal_zero, sub_zero, add_im, mul_im,
      re_ofNat, im_ofNat, zero_mul, add_zero]
  rw [← him]
  exact (le_abs_self _).trans (Complex.abs_im_le_norm _)

/-- Explicit squared modulus formula
`‖z ^ 2 - 4‖ ^ 2 = (z.re ^ 2 - 4) ^ 2 + 2 * (z.re ^ 2 + 4) * z.im ^ 2 + z.im ^ 4`. -/
theorem norm_sq_sub_four_eq (z : ℂ) :
    ‖z ^ 2 - 4‖ ^ 2 = (z.re ^ 2 - 4) ^ 2 + 2 * (z.re ^ 2 + 4) * z.im ^ 2 + z.im ^ 4 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : (z ^ 2 - 4).re = z.re ^ 2 - z.im ^ 2 - 4 := by
    simp [sq, Complex.mul_re]
  have him : (z ^ 2 - 4).im = 2 * z.re * z.im := by
    simp [sq, Complex.mul_im]; ring
  rw [hre, him]; ring

/-- Universal square-root lower bound `√(2 * z.im) ≤ ‖semicircleStabilityDenom 0 1 z‖`. -/
theorem bgg_sqrt2_im_le_norm_semiDenom {z : ℂ} (hz : 0 < z.im) :
    Real.sqrt (2 * z.im) ≤ ‖semicircleStabilityDenom 0 1 z‖ := by
  have hsq : ‖semicircleStabilityDenom 0 1 z‖ ^ 2 = ‖z ^ 2 - 4‖ := by
    rw [← norm_pow, semicircleStabilityDenom_sq hz]
    simp
  have h4 : (2 * z.im) ^ 2 ≤ ‖z ^ 2 - 4‖ ^ 2 := by
    rw [norm_sq_sub_four_eq]
    nlinarith [sq_nonneg (z.re ^ 2 - 4), sq_nonneg (z.re * z.im), sq_nonneg (z.im ^ 2)]
  have h2 : 2 * z.im ≤ ‖z ^ 2 - 4‖ :=
    (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h4
  exact (Real.sqrt_le_iff).mpr ⟨norm_nonneg _, by rwa [hsq]⟩

/-- Exact distance between the two roots of the standard semicircle quadratic equation:
`m_sc(z) - semicircleUnstableRoot 0 1 z = semicircleStabilityDenom 0 1 z`. -/
theorem resolventTransform_sub_unstableRoot_eq_denom {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (semicircleReal 0 1) z - semicircleUnstableRoot 0 1 z =
      semicircleStabilityDenom 0 1 z := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_ne : m ≠ 0 := resolventTransform_semicircleReal_ne_zero hz
  have hm_eq := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at hm_eq
  rw [semicircleUnstableRoot_def, semicircleStabilityDenom_def]
  simp only [NNReal.coe_one, ofReal_one, one_mul, mul_one, ofReal_zero, sub_zero] at hm_eq ⊢
  apply mul_right_cancel₀ hm_ne
  rw [sub_mul, inv_mul_cancel₀ hm_ne]
  linear_combination -hm_eq

/-- Exterior imaginary-part contraction: when `21 / 10 ≤ |z.re|` and `0 < z.im`,
`Im m_sc(z) ≤ 100 * z.im`. -/
theorem im_resolventTransform_le_of_abs_re_ge {z : ℂ} (hz : 0 < z.im)
    (hre : (21 / 10 : ℝ) ≤ |z.re|) :
    (resolventTransform (semicircleReal 0 1) z).im ≤ 100 * z.im := by
  rw [im_resolventTransform]
  have hint : Integrable (fun x : ℝ ↦ z.im / ((x - z.re) ^ 2 + z.im ^ 2)) (semicircleReal 0 1) := by
    simpa only [RCLike.im_eq_complex_im, Complex.im_resolvent_real] using
      (integrable_resolvent_of_im_ne_zero (μ := semicircleReal 0 1) hz.ne').im
  have hae : ∀ᵐ x ∂semicircleReal 0 1,
      z.im / ((x - z.re) ^ 2 + z.im ^ 2) ≤ 100 * z.im := by
    filter_upwards [ae_mem_Icc_semicircleReal 0 1] with x hx
    simp only [NNReal.coe_one, Real.sqrt_one, mul_one, zero_sub, zero_add, mem_Icc] at hx
    have habs_x : |x| ≤ 2 := abs_le.mpr hx
    have hdiff : (1 / 10 : ℝ) ≤ |x - z.re| := by
      have htri : |z.re| - |x| ≤ |z.re - x| := abs_sub_abs_le_abs_sub z.re x
      rw [abs_sub_comm] at htri; linarith
    have hden : (1 / 100 : ℝ) ≤ (x - z.re) ^ 2 + z.im ^ 2 := by
      have hsq : (1 / 100 : ℝ) ≤ (x - z.re) ^ 2 := by
        rw [← sq_abs]
        calc (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 := by norm_num
          _ ≤ |x - z.re| ^ 2 := pow_le_pow_left₀ (by norm_num) hdiff 2
      linarith [sq_nonneg z.im]
    rw [div_le_iff₀ (by positivity : 0 < (x - z.re) ^ 2 + z.im ^ 2)]
    nlinarith
  calc ∫ x, z.im / ((x - z.re) ^ 2 + z.im ^ 2) ∂semicircleReal 0 1
      ≤ ∫ _x, (100 * z.im) ∂semicircleReal 0 1 :=
        integral_mono_ae hint (integrable_const _) hae
    _ = 100 * z.im := by simp

/-- Exterior modulus contraction: when `21 / 10 ≤ |z.re|` and `0 < z.im`,
`‖m_sc(z)‖² ≤ 100 / 101`. -/
theorem norm_sq_resolventTransform_le_of_abs_re_ge {z : ℂ} (hz : 0 < z.im)
    (hre : (21 / 10 : ℝ) ≤ |z.re|) :
    ‖resolventTransform (semicircleReal 0 1) z‖ ^ 2 ≤ 100 / 101 := by
  have hid := one_sub_norm_sq_mul_im_resolventTransform hz
  have him := im_resolventTransform_le_of_abs_re_ge hz hre
  have h1 : 0 ≤ 1 - ‖resolventTransform (semicircleReal 0 1) z‖ ^ 2 := by
    have hlt := norm_resolventTransform_semicircleReal_zero_one_le_one hz
    nlinarith [norm_nonneg (resolventTransform (semicircleReal 0 1) z)]
  have hineq : z.im * ‖resolventTransform (semicircleReal 0 1) z‖ ^ 2 ≤
      (1 - ‖resolventTransform (semicircleReal 0 1) z‖ ^ 2) * (100 * z.im) := by
    rw [← hid]; exact mul_le_mul_of_nonneg_left him h1
  nlinarith

end SemicircleBounds

/-! ### 2. Vertical continuity, monotonicity, IVT branch selection, and quadratic dichotomy -/

section VerticalMonotonicity

/-- For fixed `E : ℝ`, `η ↦ m_sc(E + i η)` is continuous on `(0, ∞)`. -/
theorem continuousOn_resolventTransform_semicircleReal_vert (E : ℝ) :
    ContinuousOn (fun η : ℝ ↦ resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * I))
      (Ioi (0 : ℝ)) := by
  intro η₀ hη₀
  have hη₀_pos : 0 < η₀ := hη₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min (η₀ / 2) (ε * (η₀ ^ 2 / 2)), by positivity, fun η hη hdist ↦ ?_⟩
  have hη_pos : 0 < η := hη
  have hη_lo : η₀ / 2 < η := by
    have h1 : |η - η₀| < η₀ / 2 := (lt_of_lt_of_le hdist (min_le_left _ _))
    linarith [(abs_lt.mp h1).1]
  have hlip := norm_resolventTransform_sub_le (μ := semicircleReal 0 1)
    (z := (E : ℂ) + (η : ℂ) * I) (w := (E : ℂ) + (η₀ : ℂ) * I)
    (by simp [hη_pos.ne']) (by simp [hη₀_pos.ne'])
  rw [probReal_univ, mul_one] at hlip
  have hzd : ‖((E : ℂ) + (η : ℂ) * I) - ((E : ℂ) + (η₀ : ℂ) * I)‖ = |η - η₀| := by
    rw [show ((E : ℂ) + (η : ℂ) * I) - ((E : ℂ) + (η₀ : ℂ) * I) = ((η - η₀ : ℝ) : ℂ) * I by
      push_cast; ring, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [dist_eq_norm]
  refine hlip.trans_lt ?_
  rw [hzd]; simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
    add_zero, zero_add, abs_of_pos hη_pos, abs_of_pos hη₀_pos]
  have h2 : |η - η₀| < ε * (η₀ ^ 2 / 2) := lt_of_lt_of_le hdist (min_le_right _ _)
  have h3 : η₀ ^ 2 / 2 < η * η₀ := by nlinarith
  have h4 : ε * (η₀ ^ 2 / 2) < ε * (η * η₀) := mul_lt_mul_of_pos_left h3 hε
  rw [div_lt_iff₀ (mul_pos hη_pos hη₀_pos)]
  linarith

/-- For fixed `E : ℝ`, `η ↦ ‖semicircleStabilityDenom 0 1 (E + i η)‖` is continuous on `(0, ∞)`. -/
theorem continuousOn_norm_semicircleStabilityDenom_vert (E : ℝ) :
    ContinuousOn (fun η : ℝ ↦ ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η : ℂ) * I)‖)
      (Ioi (0 : ℝ)) := by
  have h1 : ContinuousOn (fun η : ℝ ↦ semicircleStabilityDenom 0 1 ((E : ℂ) + (η : ℂ) * I))
      (Ioi (0 : ℝ)) := by
    simp_rw [semicircleStabilityDenom_def]
    refine (continuousOn_const.mul (continuousOn_resolventTransform_semicircleReal_vert E)).add ?_
    exact ((continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const).continuousOn
  exact h1.norm

/-- For fixed `E : ℝ`, `η ↦ ‖semicircleStabilityDenom 0 1 (E + i η)‖` is strictly increasing on
`(0, ∞)`. -/
theorem strictMonoOn_norm_semicircleStabilityDenom_vert (E : ℝ) :
    StrictMonoOn (fun η : ℝ ↦ ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η : ℂ) * I)‖)
      (Ioi (0 : ℝ)) := by
  intro η₁ hη₁ η₂ hη₂ hlt
  have h1 : 0 < η₁ := hη₁
  have h2 : 0 < η₂ := hη₂
  have hsq (η : ℝ) (hη : 0 < η) :
      ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η : ℂ) * I)‖ ^ 4 =
        (E ^ 2 - 4) ^ 2 + 2 * (E ^ 2 + 4) * η ^ 2 + η ^ 4 := by
    have hz : 0 < ((E : ℂ) + (η : ℂ) * I).im := by simp [hη]
    have hD2 : ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η : ℂ) * I)‖ ^ 2 =
        ‖((E : ℂ) + (η : ℂ) * I) ^ 2 - 4‖ := by
      rw [← norm_pow, semicircleStabilityDenom_sq hz]; simp
    calc ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η : ℂ) * I)‖ ^ 4
        = (‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η : ℂ) * I)‖ ^ 2) ^ 2 := by ring
      _ = ‖((E : ℂ) + (η : ℂ) * I) ^ 2 - 4‖ ^ 2 := by rw [hD2]
      _ = (E ^ 2 - 4) ^ 2 + 2 * (E ^ 2 + 4) * η ^ 2 + η ^ 4 := by
          rw [norm_sq_sub_four_eq]; simp
  have hlt4 : ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η₁ : ℂ) * I)‖ ^ 4 <
      ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η₂ : ℂ) * I)‖ ^ 4 := by
    rw [hsq η₁ h1, hsq η₂ h2]
    have hsq_lt : η₁ ^ 2 < η₂ ^ 2 := pow_lt_pow_left₀ hlt h1.le two_ne_zero
    have h4_lt : η₁ ^ 4 < η₂ ^ 4 := pow_lt_pow_left₀ hlt h1.le (by norm_num)
    nlinarith [sq_nonneg E]
  by_contra hge
  push Not at hge
  exact not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) hge 4) hlt4

/-- For fixed `E : ℝ`, `η ↦ Im m_sc(E + i η) / η` is antitone on `(0, ∞)`. -/
theorem antitoneOn_im_resolventTransform_div_vert (E : ℝ) :
    AntitoneOn (fun η : ℝ ↦
        (resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * I)).im / η)
      (Ioi (0 : ℝ)) := by
  intro η₁ hη₁ η₂ hη₂ hle
  have h1 : 0 < η₁ := hη₁
  have h2 : 0 < η₂ := hη₂
  have hform (η : ℝ) (hη : 0 < η) :
      (resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * I)).im / η =
        ∫ x, ((x - E) ^ 2 + η ^ 2)⁻¹ ∂semicircleReal 0 1 := by
    rw [im_resolventTransform, div_eq_inv_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      add_zero, add_im, mul_im, zero_add]
    field_simp [hη.ne']
  dsimp only
  rw [hform η₁ h1, hform η₂ h2]
  have hint (η : ℝ) (hη : 0 < η) :
      Integrable (fun x : ℝ ↦ ((x - E) ^ 2 + η ^ 2)⁻¹) (semicircleReal 0 1) :=
    Integrable.of_bound (by fun_prop) (η ^ 2)⁻¹ (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (by linarith [sq_nonneg (x - E)]))
  refine integral_mono (hint η₂ h2) (hint η₁ h1) fun x ↦ ?_
  exact inv_anti₀ (by positivity) (by nlinarith)

/-- For fixed `N > 0` and `E : ℝ`, `η ↦ localLawControl N (E + i η)` is antitone on `(0, ∞)`. -/
theorem antitoneOn_localLawControl_vert {N : ℕ} (hN : 0 < N) (E : ℝ) :
    AntitoneOn (fun η : ℝ ↦ localLawControl N ((E : ℂ) + (η : ℂ) * I)) (Ioi (0 : ℝ)) := by
  intro η₁ hη₁ η₂ hη₂ hle
  have h1 : 0 < η₁ := hη₁
  have h2 : 0 < η₂ := hη₂
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  dsimp only
  rw [localLawControl_def, localLawControl_def]
  simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
    add_zero, zero_add]
  refine add_le_add ?_ (inv_anti₀ (mul_pos hN_pos h1) (mul_le_mul_of_nonneg_left hle hN_pos.le))
  refine Real.sqrt_le_sqrt ?_
  rw [show (resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η₂ : ℂ) * I)).im / ((N : ℝ) * η₂) =
      ((resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η₂ : ℂ) * I)).im / η₂) / (N : ℝ) by
        field_simp [hN_pos.ne', h2.ne'],
    show (resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η₁ : ℂ) * I)).im / ((N : ℝ) * η₁) =
      ((resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η₁ : ℂ) * I)).im / η₁) / (N : ℝ) by
        field_simp [hN_pos.ne', h1.ne']]
  exact div_le_div_of_nonneg_right (antitoneOn_im_resolventTransform_div_vert E hη₁ hη₂ hle)
    hN_pos.le

/-- **IVT branch-selection principle**: if `w` is continuous on `[η₀, η₁] ⊂ (0, ∞)`, starts inside
the stable disk `‖w η₁ - m_sc(E + i η₁)‖ < ‖D(E + i η₁)‖ / 2`, and satisfies the strict residual
barrier `4 ‖semicircleResidual 0 1 (E + i η) (w η)‖ < ‖D(E + i η)‖²` on `[η₀, η₁]`, then
`w η` remains strictly inside the stable disk for all `η ∈ [η₀, η₁]`. -/
theorem norm_sub_m_sc_lt_half_denom_of_ivt {E η₀ η₁ : ℝ} (hη₀ : 0 < η₀)
    {w : ℝ → ℂ} (hw_cont : ContinuousOn w (Icc η₀ η₁))
    (hinit : ‖w η₁ - resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η₁ : ℂ) * I)‖ <
      ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η₁ : ℂ) * I)‖ / 2)
    (hbarrier : ∀ η ∈ Icc η₀ η₁,
      4 * ‖semicircleResidual 0 1 ((E : ℂ) + (η : ℂ) * I) (w η)‖ <
        ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η : ℂ) * I)‖ ^ 2) :
    ∀ η ∈ Icc η₀ η₁,
      ‖w η - resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * I)‖ <
        ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η : ℂ) * I)‖ / 2 := by
  let h : ℝ → ℝ := fun η ↦
    ‖w η - resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * I)‖ -
      ‖semicircleStabilityDenom 0 1 ((E : ℂ) + (η : ℂ) * I)‖ / 2
  have hsub_ioi : Icc η₀ η₁ ⊆ Ioi (0 : ℝ) := fun x hx ↦ lt_of_lt_of_le hη₀ hx.1
  have hh_cont : ContinuousOn h (Icc η₀ η₁) :=
    (hw_cont.sub ((continuousOn_resolventTransform_semicircleReal_vert E).mono hsub_ioi)).norm.sub
      (((continuousOn_norm_semicircleStabilityDenom_vert E).mono hsub_ioi).div_const 2)
  intro η hη_mem
  by_contra hnot
  have hη_ge : 0 ≤ h η := by simp only [h]; linarith
  have hη₁_lt : h η₁ < 0 := by simp only [h]; linarith
  have h0_mem : (0 : ℝ) ∈ Icc (h η₁) (h η) := ⟨hη₁_lt.le, hη_ge⟩
  have hivt := intermediate_value_Icc' hη_mem.2
    (hh_cont.mono (Icc_subset_Icc hη_mem.1 le_rfl)) h0_mem
  obtain ⟨ηs, hηs_mem, hηs_eq⟩ := hivt
  have hηs_icc : ηs ∈ Icc η₀ η₁ := ⟨hη_mem.1.trans hηs_mem.1, hηs_mem.2⟩
  have hz_pos : 0 < ((E : ℂ) + (ηs : ℂ) * I).im := by
    simp [lt_of_lt_of_le hη₀ hηs_icc.1]
  set z := (E : ℂ) + (ηs : ℂ) * I
  set m := resolventTransform (semicircleReal 0 1) z
  set D := semicircleStabilityDenom 0 1 z
  have hdist_eq : ‖w ηs - m‖ = ‖D‖ / 2 := by
    have : ‖w ηs - m‖ - ‖D‖ / 2 = 0 := hηs_eq
    linarith
  have hrev : ‖D‖ / 2 ≤ ‖D + (w ηs - m)‖ := by
    have htri := norm_sub_norm_le D (-(w ηs - m))
    simp only [sub_neg_eq_add, norm_neg] at htri
    linarith
  have hres_ge : ‖D‖ ^ 2 / 4 ≤ ‖semicircleResidual 0 1 z (w ηs)‖ := by
    rw [semicircleResidual_eq_sub_mul hz_pos (w ηs)]
    simp only [NNReal.coe_one, ofReal_one, one_mul, norm_mul]
    change ‖D‖ ^ 2 / 4 ≤ ‖w ηs - m‖ * ‖D + (w ηs - m)‖
    rw [hdist_eq]
    nlinarith [norm_nonneg D]
  linarith [hbarrier ηs hηs_icc]

/-- Barrier verification helper: if `4 √A Ψ_N(z) ≤ ‖D(z)‖` and `4 B < N · Im z`, then
`‖semicircleResidual 0 1 z w‖ ≤ A Ψ_N(z)² + B / N` strictly implies
`4 ‖semicircleResidual 0 1 z w‖ < ‖D(z)‖²`. -/
theorem four_mul_residual_lt_denom_sq_of_le {N : ℕ} (hN : 0 < N) {z w : ℂ} (hz : 0 < z.im)
    {A B : ℝ} (hA : 0 ≤ A)
    (hres : ‖semicircleResidual 0 1 z w‖ ≤ A * localLawControl N z ^ 2 + B / (N : ℝ))
    (hD : 4 * Real.sqrt A * localLawControl N z ≤ ‖semicircleStabilityDenom 0 1 z‖)
    (hNη : 4 * B < (N : ℝ) * z.im) :
    4 * ‖semicircleResidual 0 1 z w‖ < ‖semicircleStabilityDenom 0 1 z‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΨ_nn : 0 ≤ localLawControl N z := localLawControl_nonneg hz.le
  have h1 : 16 * A * localLawControl N z ^ 2 ≤ ‖semicircleStabilityDenom 0 1 z‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 4 * Real.sqrt A * localLawControl N z) hD 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hA] at hsq
    linarith
  have h2 : 2 * z.im ≤ ‖semicircleStabilityDenom 0 1 z‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (bgg_sqrt2_im_le_norm_semiDenom hz) 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have h3 : 4 * (B / (N : ℝ)) < z.im := by
    rw [mul_div_assoc', div_lt_iff₀ hN_pos]; linarith
  nlinarith [sq_nonneg (localLawControl N z), hres]

/-- **Universal two-case quadratic stability dichotomy**: valid uniformly across bulk, edge, and
exterior (`0 < Im z ≤ 10`, `1 ≤ N · Im z`). If `‖semicircleResidual 0 1 z w‖ ≤ A Ψ² + B / N`
(`A ≥ 1`, `B ≥ 0`) and branch selection holds whenever `4 √A Ψ ≤ ‖D(z)‖`, then
`‖w - m_sc(z)‖ ≤ (30 A + 6 √(A B) + 5 B) / (N · Im z)`. -/
theorem norm_sub_m_sc_le_of_quadratic_dichotomy {N : ℕ} (hN : 0 < N) {z w : ℂ}
    (hz : 0 < z.im) (hz_le : z.im ≤ 10) (hNη : 1 ≤ (N : ℝ) * z.im)
    {A B : ℝ} (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hres : ‖semicircleResidual 0 1 z w‖ ≤ A * localLawControl N z ^ 2 + B / (N : ℝ))
    (hbranch : 4 * Real.sqrt A * localLawControl N z ≤ ‖semicircleStabilityDenom 0 1 z‖ →
      ‖w - resolventTransform (semicircleReal 0 1) z‖ ≤
        ‖semicircleStabilityDenom 0 1 z‖ / 2) :
    ‖w - resolventTransform (semicircleReal 0 1) z‖ ≤
      (30 * A + 6 * Real.sqrt (A * B) + 5 * B) / ((N : ℝ) * z.im) := by
  set m := resolventTransform (semicircleReal 0 1) z
  set D := semicircleStabilityDenom 0 1 z
  set Ψ := localLawControl N z
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNη_pos : 0 < (N : ℝ) * z.im := mul_pos hN_pos hz
  have hΨ_pos : 0 < Ψ := localLawControl_pos hN hz
  have hD_pos : 0 < ‖D‖ := norm_semicircleStabilityDenom_pos hz
  have h2im : 2 * m.im ≤ ‖D‖ := by
    linarith [two_mul_im_add_im_le_norm_semicircleStabilityDenom z]
  have hsqrt_im : Real.sqrt (2 * z.im) ≤ ‖D‖ :=
    bgg_sqrt2_im_le_norm_semiDenom hz
  have hA_pos : 0 < A := by linarith
  have hsqrtA_ge : 1 ≤ Real.sqrt A := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hA
  by_cases hcase : 4 * Real.sqrt A * Ψ ≤ ‖D‖
  · have hstab := norm_sub_resolventTransform_semicircleReal_le_two_mul_div (a := 0) (v := 1) hz
      (by simpa only [NNReal.coe_one, one_mul] using hbranch hcase)
    have hΨ_sq : Ψ ^ 2 ≤ 2 * (m.im / ((N : ℝ) * z.im)) + 2 * ((N : ℝ) * z.im)⁻¹ ^ 2 := by
      have h0 : (Real.sqrt (m.im / ((N : ℝ) * z.im)) - ((N : ℝ) * z.im)⁻¹) ^ 2 ≥ 0 := sq_nonneg _
      have him_nn : 0 ≤ m.im / ((N : ℝ) * z.im) :=
        div_nonneg (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le hNη_pos.le
      have hsq : Real.sqrt (m.im / ((N : ℝ) * z.im)) ^ 2 = m.im / ((N : ℝ) * z.im) :=
        Real.sq_sqrt him_nn
      rw [show Ψ = Real.sqrt (m.im / ((N : ℝ) * z.im)) + ((N : ℝ) * z.im)⁻¹ from
        localLawControl_def N z]
      nlinarith
    have hterm1 : 2 * A * (2 * (m.im / ((N : ℝ) * z.im))) / ‖D‖ ≤ 2 * A / ((N : ℝ) * z.im) := by
      rw [div_le_iff₀ hD_pos]
      have h1 : 2 * A * (2 * (m.im / ((N : ℝ) * z.im))) =
          (2 * A / ((N : ℝ) * z.im)) * (2 * m.im) := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left h2im (by positivity)
    have hterm2 : 2 * A * (2 * ((N : ℝ) * z.im)⁻¹ ^ 2) / ‖D‖ ≤ A / ((N : ℝ) * z.im) := by
      have hD_inv : 4 * Real.sqrt A * ((N : ℝ) * z.im)⁻¹ ≤ ‖D‖ :=
        (mul_le_mul_of_nonneg_left (by
          dsimp only [Ψ]; rw [localLawControl_def]
          linarith [Real.sqrt_nonneg (m.im / ((N : ℝ) * z.im))])
          (by positivity)).trans hcase
      rw [div_le_iff₀ hD_pos]
      have hsqA : Real.sqrt A ≤ A := by nlinarith [Real.sq_sqrt hA_pos.le]
      calc 2 * A * (2 * ((N : ℝ) * z.im)⁻¹ ^ 2)
          = (Real.sqrt A / ((N : ℝ) * z.im)) * (4 * Real.sqrt A * ((N : ℝ) * z.im)⁻¹) := by
            rw [inv_eq_one_div]; field_simp [hNη_pos.ne']
            rw [Real.sq_sqrt hA_pos.le]; ring
        _ ≤ (A / ((N : ℝ) * z.im)) * ‖D‖ :=
            mul_le_mul (div_le_div_of_nonneg_right hsqA hNη_pos.le) hD_inv
              (by positivity) (by positivity)
    have hterm3 : 2 * (B / (N : ℝ)) / ‖D‖ ≤ 5 * B / ((N : ℝ) * z.im) := by
      have hsq20 : Real.sqrt (2 * z.im) ≤ 5 := by
        calc Real.sqrt (2 * z.im) ≤ Real.sqrt 25 := Real.sqrt_le_sqrt (by linarith)
          _ = 5 := by rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [div_le_iff₀ hD_pos]
      calc 2 * (B / (N : ℝ))
          = (B * Real.sqrt (2 * z.im) / ((N : ℝ) * z.im)) * Real.sqrt (2 * z.im) := by
            have h2z : 0 < 2 * z.im := by positivity
            have hmul : Real.sqrt (2 * z.im) * Real.sqrt (2 * z.im) = 2 * z.im :=
              Real.mul_self_sqrt h2z.le
            field_simp [hN_pos.ne', hz.ne']
            linarith [congrArg (B * ·) hmul]
        _ ≤ (5 * B / ((N : ℝ) * z.im)) * ‖D‖ :=
            mul_le_mul (div_le_div_of_nonneg_right (by nlinarith) hNη_pos.le)
              hsqrt_im (Real.sqrt_nonneg _) (by positivity)
    calc ‖w - m‖ ≤ 2 * ‖semicircleResidual 0 1 z w‖ / ‖D‖ := hstab
      _ ≤ 2 * (A * Ψ ^ 2 + B / (N : ℝ)) / ‖D‖ :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hres zero_le_two) hD_pos.le
      _ ≤ (2 * A * (2 * (m.im / ((N : ℝ) * z.im))) / ‖D‖ +
            2 * A * (2 * ((N : ℝ) * z.im)⁻¹ ^ 2) / ‖D‖) + 2 * (B / (N : ℝ)) / ‖D‖ := by
          have hsplit : 2 * (A * (2 * (m.im / ((N : ℝ) * z.im)) +
              2 * ((N : ℝ) * z.im)⁻¹ ^ 2) + B / (N : ℝ)) / ‖D‖ =
              (2 * A * (2 * (m.im / ((N : ℝ) * z.im))) / ‖D‖ +
                2 * A * (2 * ((N : ℝ) * z.im)⁻¹ ^ 2) / ‖D‖) + 2 * (B / (N : ℝ)) / ‖D‖ := by ring
          rw [← hsplit]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left hΨ_sq hA_pos.le) le_rfl) zero_le_two) hD_pos.le
      _ ≤ (2 * A / ((N : ℝ) * z.im) + A / ((N : ℝ) * z.im)) + 5 * B / ((N : ℝ) * z.im) :=
          add_le_add (add_le_add hterm1 hterm2) hterm3
      _ ≤ (30 * A + 6 * Real.sqrt (A * B) + 5 * B) / ((N : ℝ) * z.im) := by
          rw [← add_div, ← add_div]
          exact div_le_div_of_nonneg_right (by linarith [Real.sqrt_nonneg (A * B)]) hNη_pos.le
  · push Not at hcase
    have him_lt : m.im ≤ 2 * Real.sqrt A * Ψ := by linarith
    have hΨ_le : Ψ ≤ 6 * Real.sqrt A / ((N : ℝ) * z.im) := by
      have hsq_le : Real.sqrt (m.im / ((N : ℝ) * z.im)) ≤
          Ψ / 2 + 2 * Real.sqrt A / ((N : ℝ) * z.im) := by
        have h1 : m.im / ((N : ℝ) * z.im) ≤ Ψ * (2 * Real.sqrt A / ((N : ℝ) * z.im)) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) hNη_pos.le
        have hamgm : Ψ * (2 * Real.sqrt A / ((N : ℝ) * z.im)) ≤
            (Ψ / 2 + 2 * Real.sqrt A / ((N : ℝ) * z.im)) ^ 2 := by
          nlinarith [sq_nonneg (Ψ / 2 - 2 * Real.sqrt A / ((N : ℝ) * z.im))]
        exact (Real.sqrt_le_iff).mpr ⟨by positivity, h1.trans hamgm⟩
      have hΨ_eq : Ψ = Real.sqrt (m.im / ((N : ℝ) * z.im)) + 1 / ((N : ℝ) * z.im) := by
        dsimp only [Ψ]; rw [localLawControl_def, one_div]
      have hhalf : Ψ / 2 ≤ (2 * Real.sqrt A + 1) / ((N : ℝ) * z.im) := by
        rw [add_div]; linarith
      have hle2 : (2 * Real.sqrt A + 1) / ((N : ℝ) * z.im) ≤
          3 * Real.sqrt A / ((N : ℝ) * z.im) :=
        div_le_div_of_nonneg_right (by linarith) hNη_pos.le
      have hmul2 : Ψ ≤ 2 * (3 * Real.sqrt A / ((N : ℝ) * z.im)) := by linarith
      linarith [show 2 * (3 * Real.sqrt A / ((N : ℝ) * z.im)) =
        6 * Real.sqrt A / ((N : ℝ) * z.im) by ring]
    have hD_le : ‖D‖ ≤ 24 * A / ((N : ℝ) * z.im) := by
      calc ‖D‖ ≤ 4 * Real.sqrt A * Ψ := hcase.le
        _ ≤ 4 * Real.sqrt A * (6 * Real.sqrt A / ((N : ℝ) * z.im)) :=
            mul_le_mul_of_nonneg_left hΨ_le (by positivity)
        _ = 24 * (Real.sqrt A ^ 2) / ((N : ℝ) * z.im) := by ring
        _ = 24 * A / ((N : ℝ) * z.im) := by rw [Real.sq_sqrt hA_pos.le]
    have hΨ_coarse : Ψ ≤ 2 / Real.sqrt ((N : ℝ) * z.im) := by
      have h1 : Ψ ≤ Real.sqrt (((N : ℝ) * z.im)⁻¹) + ((N : ℝ) * z.im)⁻¹ :=
        localLawControl_le_of_im_pos hN hz
      have hinv_le : ((N : ℝ) * z.im)⁻¹ ≤ Real.sqrt (((N : ℝ) * z.im)⁻¹) := by
        have hle1 : ((N : ℝ) * z.im)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNη
        exact Real.le_sqrt_of_sq_le (by nlinarith [inv_nonneg.mpr hNη_pos.le])
      rw [Real.sqrt_inv] at h1 hinv_le
      have hdiv : (Real.sqrt ((N : ℝ) * z.im))⁻¹ = 1 / Real.sqrt ((N : ℝ) * z.im) :=
        inv_eq_one_div _
      have hdiv2 : 2 * (1 / Real.sqrt ((N : ℝ) * z.im)) = 2 / Real.sqrt ((N : ℝ) * z.im) := by
        ring
      linarith
    have hN_inv_sqrt : 1 / Real.sqrt (N : ℝ) ≤ 6 * Real.sqrt A / ((N : ℝ) * z.im) := by
      have h1 : Real.sqrt (2 * z.im) ≤ 8 * Real.sqrt A / Real.sqrt ((N : ℝ) * z.im) := by
        calc Real.sqrt (2 * z.im) ≤ ‖D‖ := hsqrt_im
          _ ≤ 4 * Real.sqrt A * Ψ := hcase.le
          _ ≤ 4 * Real.sqrt A * (2 / Real.sqrt ((N : ℝ) * z.im)) :=
              mul_le_mul_of_nonneg_left hΨ_coarse (by positivity)
          _ = 8 * Real.sqrt A / Real.sqrt ((N : ℝ) * z.im) := by ring
      have hsq1 : 2 * z.im ≤ 64 * A / ((N : ℝ) * z.im) := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, Real.sq_sqrt hA_pos.le,
          Real.sq_sqrt hNη_pos.le] at hsq
        linarith
      have hNη2 : (N : ℝ) * z.im ^ 2 ≤ 32 * A := by
        rw [le_div_iff₀ hNη_pos] at hsq1; nlinarith
      have hsq2 : ((N : ℝ) * z.im) ^ 2 ≤ 36 * A * (N : ℝ) := by
        calc ((N : ℝ) * z.im) ^ 2 = (N : ℝ) * ((N : ℝ) * z.im ^ 2) := by ring
          _ ≤ (N : ℝ) * (32 * A) := mul_le_mul_of_nonneg_left hNη2 hN_pos.le
          _ ≤ 36 * A * (N : ℝ) := by nlinarith
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hN_pos) hNη_pos, one_mul]
      refine (sq_le_sq₀ hNη_pos.le (by positivity)).mp ?_
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hA_pos.le, Real.sq_sqrt hN_pos.le]
      linarith
    have hsqrt_res : Real.sqrt ‖semicircleResidual 0 1 z w‖ ≤
        (6 * A + 6 * Real.sqrt (A * B)) / ((N : ℝ) * z.im) := by
      have hsub : Real.sqrt ‖semicircleResidual 0 1 z w‖ ≤
          Real.sqrt (A * Ψ ^ 2) + Real.sqrt (B / (N : ℝ)) := by
        calc Real.sqrt ‖semicircleResidual 0 1 z w‖
            ≤ Real.sqrt (A * Ψ ^ 2 + B / (N : ℝ)) := Real.sqrt_le_sqrt hres
          _ ≤ Real.sqrt (A * Ψ ^ 2) + Real.sqrt (B / (N : ℝ)) := by
              refine (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
              have h1 := Real.sq_sqrt (show 0 ≤ A * Ψ ^ 2 by positivity)
              have h2 := Real.sq_sqrt (show 0 ≤ B / (N : ℝ) by positivity)
              nlinarith [Real.sqrt_nonneg (A * Ψ ^ 2), Real.sqrt_nonneg (B / (N : ℝ))]
      have hp1 : Real.sqrt (A * Ψ ^ 2) ≤ 6 * A / ((N : ℝ) * z.im) := by
        rw [Real.sqrt_mul hA_pos.le, Real.sqrt_sq hΨ_pos.le]
        calc Real.sqrt A * Ψ ≤ Real.sqrt A * (6 * Real.sqrt A / ((N : ℝ) * z.im)) :=
              mul_le_mul_of_nonneg_left hΨ_le (Real.sqrt_nonneg _)
          _ = 6 * Real.sqrt A ^ 2 / ((N : ℝ) * z.im) := by ring
          _ = 6 * A / ((N : ℝ) * z.im) := by rw [Real.sq_sqrt hA_pos.le]
      have hp2 : Real.sqrt (B / (N : ℝ)) ≤ 6 * Real.sqrt (A * B) / ((N : ℝ) * z.im) := by
        rw [Real.sqrt_div hB, Real.sqrt_mul hA_pos.le]
        calc Real.sqrt B / Real.sqrt (N : ℝ)
            = Real.sqrt B * (1 / Real.sqrt (N : ℝ)) := by ring
          _ ≤ Real.sqrt B * (6 * Real.sqrt A / ((N : ℝ) * z.im)) :=
              mul_le_mul_of_nonneg_left hN_inv_sqrt (Real.sqrt_nonneg _)
          _ = 6 * (Real.sqrt A * Real.sqrt B) / ((N : ℝ) * z.im) := by ring
      rw [add_div]; linarith
    have hmin := min_norm_sub_semicircleReal_roots_le_sqrt (a := 0) (v := 1) zero_lt_one hz w
    simp only [NNReal.coe_one, div_one] at hmin
    have htri : ‖w - m‖ ≤ ‖D‖ + Real.sqrt ‖semicircleResidual 0 1 z w‖ := by
      rcases le_total ‖w - m‖ ‖w - semicircleUnstableRoot 0 1 z‖ with hle | hle
      · rw [min_eq_left hle] at hmin; linarith [norm_nonneg D]
      · rw [min_eq_right hle] at hmin
        have hdiff : w - m = (w - semicircleUnstableRoot 0 1 z) - D := by
          dsimp only [m, D]
          rw [← resolventTransform_sub_unstableRoot_eq_denom hz]; ring
        calc ‖w - m‖ ≤ ‖w - semicircleUnstableRoot 0 1 z‖ + ‖D‖ := by
              rw [hdiff]; exact norm_sub_le _ _
          _ ≤ ‖D‖ + Real.sqrt ‖semicircleResidual 0 1 z w‖ := by linarith
    calc ‖w - m‖ ≤ ‖D‖ + Real.sqrt ‖semicircleResidual 0 1 z w‖ := htri
      _ ≤ 24 * A / ((N : ℝ) * z.im) + (6 * A + 6 * Real.sqrt (A * B)) / ((N : ℝ) * z.im) :=
          add_le_add hD_le hsqrt_res
      _ ≤ (30 * A + 6 * Real.sqrt (A * B) + 5 * B) / ((N : ℝ) * z.im) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by linarith) hNη_pos.le

end VerticalMonotonicity

/-! ### 3. Inner-product `1^⊥` stability for generalized Wigner variance matrices -/

section VarianceSpectralGap

private lemma sum_sq_norm_add_sub {N : ℕ} (S : Fin N → Fin N → ℝ)
    (hsym : ∀ i j, S i j = S j i) (u : Fin N → ℂ) :
    (∑ i : Fin N, ∑ j : Fin N, S i j * ‖u i + u j‖ ^ 2 =
      2 * (∑ i : Fin N, (∑ j : Fin N, S i j) * ‖u i‖ ^ 2) +
        2 * (∑ i : Fin N, ∑ j : Fin N, (S i j : ℂ) * conj (u i) * u j).re) ∧
    (∑ i : Fin N, ∑ j : Fin N, S i j * ‖u i - u j‖ ^ 2 =
      2 * (∑ i : Fin N, (∑ j : Fin N, S i j) * ‖u i‖ ^ 2) -
        2 * (∑ i : Fin N, ∑ j : Fin N, (S i j : ℂ) * conj (u i) * u j).re) := by
  have hswap : ∑ i : Fin N, ∑ j : Fin N, S i j * ‖u j‖ ^ 2 =
      ∑ i : Fin N, (∑ j : Fin N, S i j) * ‖u i‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hsym i j]
  have hrow : ∑ i : Fin N, ∑ j : Fin N, S i j * ‖u i‖ ^ 2 =
      ∑ i : Fin N, (∑ j : Fin N, S i j) * ‖u i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
  have hcross (i j : Fin N) :
      ((S i j : ℂ) * conj (u i) * u j).re = S i j * (conj (u i) * u j).re := by
    rw [mul_assoc, Complex.re_ofReal_mul]
  have hre_sum : (∑ i : Fin N, ∑ j : Fin N, (S i j : ℂ) * conj (u i) * u j).re =
      ∑ i : Fin N, ∑ j : Fin N, S i j * (conj (u i) * u j).re := by
    simp_rw [Complex.re_sum, hcross]
  have hexp_add (a b : ℂ) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (conj a * b).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp [Complex.mul_re]; ring
  have hexp_sub (a b : ℂ) : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (conj a * b).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp [Complex.mul_re]; ring
  have h2cross : ∑ i : Fin N, ∑ j : Fin N, S i j * (2 * (conj (u i) * u j).re) =
      2 * ∑ i : Fin N, ∑ j : Fin N, S i j * (conj (u i) * u j).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  constructor
  · simp_rw [hexp_add, mul_add, Finset.sum_add_distrib]
    rw [hrow, hswap, h2cross, hre_sum]; ring
  · simp_rw [hexp_sub, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hrow, hswap, h2cross, hre_sum]; ring

/-- **Dirichlet-form spectral gap on `1^⊥`**: for any symmetric nonnegative variance profile `S`
with off-diagonal lower bound `c₁ / N`, row-sum defect `≤ c₃ / N`, and `2 c₃ / c₁ + 4 ≤ N`,
every mean-zero vector `u : Fin N → ℂ` satisfies
`‖∑_i conj(u_i) (S u)_i‖ ≤ (1 - c₁ / 2) ∑_i ‖u_i‖²`. -/
theorem norm_inner_variance_le_of_sum_eq_zero {N : ℕ} (hN : 1 ≤ N) {c₁ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hN_ge : 2 * c₃ / c₁ + 4 ≤ (N : ℝ))
    (S : Fin N → Fin N → ℝ) (hsym : ∀ i j, S i j = S j i) (hnn : ∀ i j, 0 ≤ S i j)
    (hlo : ∀ i j, i ≠ j → c₁ / (N : ℝ) ≤ S i j)
    (hrow : ∀ i, |∑ j : Fin N, S i j - 1| ≤ c₃ / (N : ℝ))
    {u : Fin N → ℂ} (hsum0 : ∑ i : Fin N, u i = 0) :
    ‖∑ i : Fin N, conj (u i) * ∑ j : Fin N, (S i j : ℂ) * u j‖ ≤
      (1 - c₁ / 2) * ∑ i : Fin N, ‖u i‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set Q : ℂ := ∑ i : Fin N, ∑ j : Fin N, (S i j : ℂ) * conj (u i) * u j
  have hQ_eq : ∑ i : Fin N, conj (u i) * ∑ j : Fin N, (S i j : ℂ) * u j = Q := by
    simp only [Q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hQ_im : Q.im = 0 := by
    have hconj : conj Q = Q := by
      simp only [Q, map_sum, map_mul, Complex.conj_ofReal, Complex.conj_conj]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hsym i j]; ring
    exact Complex.conj_eq_iff_im.mp hconj
  have hQ_norm : ‖Q‖ = |Q.re| := by
    have hQ_re : Q = (Q.re : ℂ) := Complex.ext rfl (by simp [hQ_im])
    conv_lhs => rw [hQ_re]
    rw [Complex.norm_real, Real.norm_eq_abs]
  have ⟨hAp, hAm⟩ := sum_sq_norm_add_sub S hsym u
  have hR_le : ∑ i : Fin N, (∑ j : Fin N, S i j) * ‖u i‖ ^ 2 ≤
      (1 + c₃ / (N : ℝ)) * ∑ i : Fin N, ‖u i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith [(abs_le.mp (hrow i)).2]
  have hsum_cross0 : (∑ i : Fin N, ∑ j : Fin N, conj (u i) * u j).re = 0 := by
    have h0 : ∑ i : Fin N, ∑ j : Fin N, conj (u i) * u j = 0 := by
      simp_rw [← Finset.mul_sum, hsum0, mul_zero, Finset.sum_const_zero]
    rw [h0, Complex.zero_re]
  have hconst_id := sum_sq_norm_add_sub (fun (_ _ : Fin N) ↦ (1 : ℝ)) (fun _ _ ↦ rfl) u
  have hsum_one_sub : ∑ i : Fin N, ∑ j : Fin N, ‖u i - u j‖ ^ 2 =
      2 * (N : ℝ) * ∑ i : Fin N, ‖u i‖ ^ 2 := by
    have h1 := hconst_id.2
    simp only [one_mul, ofReal_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum_cross0, mul_zero, sub_zero] at h1
    rw [h1, ← Finset.mul_sum]; ring
  have hsum_one_add : ∑ i : Fin N, ∑ j : Fin N, ‖u i + u j‖ ^ 2 =
      2 * (N : ℝ) * ∑ i : Fin N, ‖u i‖ ^ 2 := by
    have h1 := hconst_id.1
    simp only [one_mul, ofReal_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum_cross0, mul_zero, add_zero] at h1
    rw [h1, ← Finset.mul_sum]; ring
  have hAm_ge : 2 * c₁ * ∑ i : Fin N, ‖u i‖ ^ 2 ≤
      ∑ i : Fin N, ∑ j : Fin N, S i j * ‖u i - u j‖ ^ 2 := by
    calc 2 * c₁ * ∑ i : Fin N, ‖u i‖ ^ 2
        = (c₁ / (N : ℝ)) * (2 * (N : ℝ) * ∑ i : Fin N, ‖u i‖ ^ 2) := by
          field_simp [hN_pos.ne']
      _ = ∑ i : Fin N, ∑ j : Fin N, (c₁ / (N : ℝ)) * ‖u i - u j‖ ^ 2 := by
          rw [← hsum_one_sub, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, S i j * ‖u i - u j‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            by_cases hij : i = j
            · subst hij; simp
            · exact mul_le_mul_of_nonneg_right (hlo i j hij) (sq_nonneg _)
  have hAp_ge : 2 * c₁ * (1 - 2 / (N : ℝ)) * ∑ i : Fin N, ‖u i‖ ^ 2 ≤
      ∑ i : Fin N, ∑ j : Fin N, S i j * ‖u i + u j‖ ^ 2 := by
    have hdiag_sub : ∑ i : Fin N, ∑ j : Fin N,
        ((c₁ / (N : ℝ)) * ‖u i + u j‖ ^ 2 -
          if i = j then (c₁ / (N : ℝ)) * ‖u i + u j‖ ^ 2 else 0) ≤
        ∑ i : Fin N, ∑ j : Fin N, S i j * ‖u i + u j‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        by_cases hij : i = j
        · subst hij; simp only [ite_true, sub_self]
          exact mul_nonneg (hnn _ _) (sq_nonneg _)
        · simp only [hij, ite_false, sub_zero]
          exact mul_le_mul_of_nonneg_right (hlo i j hij) (sq_nonneg _)
    have hlhs : ∑ i : Fin N, ∑ j : Fin N,
        ((c₁ / (N : ℝ)) * ‖u i + u j‖ ^ 2 -
          if i = j then (c₁ / (N : ℝ)) * ‖u i + u j‖ ^ 2 else 0) =
        2 * c₁ * (1 - 2 / (N : ℝ)) * ∑ i : Fin N, ‖u i‖ ^ 2 := by
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_one_add, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      have h4 : ∑ i : Fin N, (c₁ / (N : ℝ)) * ‖u i + u i‖ ^ 2 =
          (4 * c₁ / (N : ℝ)) * ∑ i : Fin N, ‖u i‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show u i + u i = (2 : ℂ) * u i by ring, norm_mul, Complex.norm_ofNat, mul_pow]
        ring
      rw [h4]; field_simp [hN_pos.ne']; ring
    linarith
  have hmargin : c₃ / (N : ℝ) + 2 * c₁ / (N : ℝ) ≤ c₁ / 2 := by
    rw [← add_div, div_le_iff₀ hN_pos]
    have h1 : 2 * c₃ + 4 * c₁ ≤ c₁ * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hN_ge hc₁.le
      rw [mul_add, mul_div_cancel₀ _ hc₁.ne'] at this
      linarith
    linarith
  have hsum_nn : 0 ≤ ∑ i : Fin N, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ_upper : Q.re ≤ (1 - c₁ / 2) * ∑ i : Fin N, ‖u i‖ ^ 2 := by
    have h1 : Q.re ≤ (1 + c₃ / (N : ℝ) - c₁) * ∑ i : Fin N, ‖u i‖ ^ 2 := by nlinarith
    have h2 : 1 + c₃ / (N : ℝ) - c₁ ≤ 1 - c₁ / 2 := by
      have : 0 ≤ 2 * c₁ / (N : ℝ) := by positivity
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hsum_nn)
  have hQ_lower : -(1 - c₁ / 2) * ∑ i : Fin N, ‖u i‖ ^ 2 ≤ Q.re := by
    have h1 : -(1 + c₃ / (N : ℝ) - c₁ * (1 - 2 / (N : ℝ))) * ∑ i : Fin N, ‖u i‖ ^ 2 ≤ Q.re := by
      nlinarith
    have h2 : 1 + c₃ / (N : ℝ) - c₁ * (1 - 2 / (N : ℝ)) ≤ 1 - c₁ / 2 := by
      have hring : c₁ * (1 - 2 / (N : ℝ)) = c₁ - 2 * c₁ / (N : ℝ) := by ring
      linarith
    have h3 : -(1 - c₁ / 2) ≤ -(1 + c₃ / (N : ℝ) - c₁ * (1 - 2 / (N : ℝ))) := by linarith
    exact (mul_le_mul_of_nonneg_right h3 hsum_nn).trans h1
  rw [hQ_eq, hQ_norm, abs_le]
  exact ⟨by linarith, hQ_upper⟩

/-- **`L^∞` inversion on `1^⊥` without matrix inversion**: if `∑ u_i = 0`, `‖m‖ ≤ 1`, and
`‖u_i - m² ((S u)_i - avg(S u))‖ ≤ M` for all `i`, then `‖u_i‖ ≤ (1 + 4 c₂ / c₁) M`. -/
theorem norm_le_of_sub_sq_mul_proj_le {N : ℕ} (hN : 1 ≤ N) {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hN_ge : 2 * c₃ / c₁ + 4 ≤ (N : ℝ))
    (S : Fin N → Fin N → ℝ) (hsym : ∀ i j, S i j = S j i) (hnn : ∀ i j, 0 ≤ S i j)
    (hlo : ∀ i j, i ≠ j → c₁ / (N : ℝ) ≤ S i j) (hhi : ∀ i j, S i j ≤ c₂ / (N : ℝ))
    (hrow : ∀ i, |∑ j : Fin N, S i j - 1| ≤ c₃ / (N : ℝ))
    {m : ℂ} (hm : ‖m‖ ≤ 1) {u : Fin N → ℂ} (hsum0 : ∑ i : Fin N, u i = 0)
    {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i : Fin N,
      ‖u i - m ^ 2 * ((∑ j : Fin N, (S i j : ℂ) * u j) -
        ((N : ℂ)⁻¹ * ∑ k : Fin N, ∑ j : Fin N, (S k j : ℂ) * u j))‖ ≤ M) :
    ∀ i : Fin N, ‖u i‖ ≤ (1 + 4 * c₂ / c₁) * M := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set avgSu : ℂ := (N : ℂ)⁻¹ * ∑ k : Fin N, ∑ j : Fin N, (S k j : ℂ) * u j
  let f : Fin N → ℂ := fun i ↦ u i - m ^ 2 * ((∑ j : Fin N, (S i j : ℂ) * u j) - avgSu)
  have hconj0 : ∑ i : Fin N, conj (u i) = 0 := by
    rw [← map_sum, hsum0, map_zero]
  have hinner_eq : ∑ i : Fin N, conj (u i) * f i =
      ((∑ i : Fin N, ‖u i‖ ^ 2 : ℝ) : ℂ) -
        m ^ 2 * ∑ i : Fin N, conj (u i) * ∑ j : Fin N, (S i j : ℂ) * u j := by
    have h1 (i : Fin N) : conj (u i) * f i =
        ((‖u i‖ ^ 2 : ℝ) : ℂ) - m ^ 2 * (conj (u i) * ∑ j : Fin N, (S i j : ℂ) * u j) +
          (m ^ 2 * avgSu) * conj (u i) := by
      dsimp only [f]
      have hcu : conj (u i) * u i = ((‖u i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul', Complex.ofReal_pow]
      linear_combination hcu
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hconj0, mul_zero, add_zero, Complex.ofReal_sum]
  have hgap := norm_inner_variance_le_of_sum_eq_zero hN hc₁ hN_ge S hsym hnn hlo hrow hsum0
  have hnorm_u2 : 0 ≤ ∑ i : Fin N, ‖u i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hlower : (c₁ / 2) * ∑ i : Fin N, ‖u i‖ ^ 2 ≤ ‖∑ i : Fin N, conj (u i) * f i‖ := by
    rw [hinner_eq]
    have htri := norm_sub_norm_le ((∑ i : Fin N, ‖u i‖ ^ 2 : ℝ) : ℂ)
      (m ^ 2 * ∑ i : Fin N, conj (u i) * ∑ j : Fin N, (S i j : ℂ) * u j)
    rw [Complex.norm_real, Real.norm_of_nonneg hnorm_u2, norm_mul, norm_pow] at htri
    have hm2 : ‖m‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg m]
    have hprod : ‖m‖ ^ 2 * ‖∑ i : Fin N, conj (u i) * ∑ j : Fin N, (S i j : ℂ) * u j‖ ≤
        (1 - c₁ / 2) * ∑ i : Fin N, ‖u i‖ ^ 2 := by
      calc ‖m‖ ^ 2 * ‖∑ i : Fin N, conj (u i) * ∑ j : Fin N, (S i j : ℂ) * u j‖
          ≤ 1 * ((1 - c₁ / 2) * ∑ i : Fin N, ‖u i‖ ^ 2) :=
            mul_le_mul hm2 hgap (norm_nonneg _) zero_le_one
        _ = (1 - c₁ / 2) * ∑ i : Fin N, ‖u i‖ ^ 2 := one_mul _
    linarith
  have hcs : ‖∑ i : Fin N, conj (u i) * f i‖ ≤
      Real.sqrt (∑ i : Fin N, ‖u i‖ ^ 2) * (Real.sqrt (N : ℝ) * M) := by
    have h1 : ‖∑ i : Fin N, conj (u i) * f i‖ ≤ ∑ i : Fin N, ‖u i‖ * ‖f i‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [norm_mul, RCLike.norm_conj])
    have h2 : (∑ i : Fin N, ‖u i‖ * ‖f i‖) ^ 2 ≤
        (∑ i : Fin N, ‖u i‖ ^ 2) * (∑ i : Fin N, ‖f i‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖u i‖) (fun i ↦ ‖f i‖)
    have h3 : ∑ i : Fin N, ‖f i‖ ^ 2 ≤ (N : ℝ) * M ^ 2 := by
      calc ∑ i : Fin N, ‖f i‖ ^ 2 ≤ ∑ _i : Fin N, M ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hf i) 2
        _ = (N : ℝ) * M ^ 2 := by simp
    have h4 : (∑ i : Fin N, ‖u i‖ * ‖f i‖) ^ 2 ≤
        (Real.sqrt (∑ i : Fin N, ‖u i‖ ^ 2) * (Real.sqrt (N : ℝ) * M)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hnorm_u2, Real.sq_sqrt hN_pos.le]
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hnorm_u2)
    exact h1.trans ((sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
      (by positivity)).mp h4)
  have hu_l2 : Real.sqrt (∑ i : Fin N, ‖u i‖ ^ 2) ≤ (2 / c₁) * (Real.sqrt (N : ℝ) * M) := by
    have hsq_u : ∑ i : Fin N, ‖u i‖ ^ 2 =
        Real.sqrt (∑ i : Fin N, ‖u i‖ ^ 2) * Real.sqrt (∑ i : Fin N, ‖u i‖ ^ 2) :=
      (Real.mul_self_sqrt hnorm_u2).symm
    by_cases h0 : Real.sqrt (∑ i : Fin N, ‖u i‖ ^ 2) = 0
    · rw [h0]; positivity
    · have hpos : 0 < Real.sqrt (∑ i : Fin N, ‖u i‖ ^ 2) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      have hmul : (c₁ / 2) * Real.sqrt (∑ i : Fin N, ‖u i‖ ^ 2) ≤ Real.sqrt (N : ℝ) * M := by
        nlinarith [hlower.trans hcs, hsq_u]
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]; linarith
  have hSu_le (k : Fin N) : ‖∑ j : Fin N, (S k j : ℂ) * u j‖ ≤ (2 * c₂ / c₁) * M := by
    have hsum_u : ∑ j : Fin N, ‖u j‖ ≤ Real.sqrt (N : ℝ) * Real.sqrt (∑ j : Fin N, ‖u j‖ ^ 2) := by
      have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin N ↦ (1 : ℝ)) (fun j ↦ ‖u j‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hcs1
      refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).mp ?_
      rwa [mul_pow, Real.sq_sqrt hN_pos.le, Real.sq_sqrt hnorm_u2]
    calc ‖∑ j : Fin N, (S k j : ℂ) * u j‖
        ≤ ∑ j : Fin N, ‖(S k j : ℂ) * u j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin N, (c₂ / (N : ℝ)) * ‖u j‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn k j)]
          exact mul_le_mul_of_nonneg_right (hhi k j) (norm_nonneg _)
      _ = (c₂ / (N : ℝ)) * ∑ j : Fin N, ‖u j‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ (c₂ / (N : ℝ)) * (Real.sqrt (N : ℝ) * ((2 / c₁) * (Real.sqrt (N : ℝ) * M))) :=
          mul_le_mul_of_nonneg_left
            (hsum_u.trans (mul_le_mul_of_nonneg_left hu_l2 (Real.sqrt_nonneg _)))
            (div_nonneg (lt_of_lt_of_le hc₁ hc₂).le hN_pos.le)
      _ = (2 * c₂ / c₁) * M := by
          have hsqN : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
          field_simp [hN_pos.ne', hc₁.ne']; rw [hsqN]
  have havg_le : ‖avgSu‖ ≤ (2 * c₂ / c₁) * M := by
    simp only [avgSu, norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, ∑ j : Fin N, (S k j : ℂ) * u j‖
        ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖∑ j : Fin N, (S k j : ℂ) * u j‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, ((2 * c₂ / c₁) * M) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hSu_le k) (by positivity)
      _ = (2 * c₂ / c₁) * M := by simp [inv_mul_cancel_left₀ hN_pos.ne']
  intro i
  have hui : u i = f i + m ^ 2 * ((∑ j : Fin N, (S i j : ℂ) * u j) - avgSu) := by
    dsimp only [f]; ring
  have hm2 : ‖m ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg m]
  calc ‖u i‖ ≤ ‖f i‖ + ‖m ^ 2 * ((∑ j : Fin N, (S i j : ℂ) * u j) - avgSu)‖ := by
        rw [hui]; exact norm_add_le _ _
    _ ≤ M + 1 * (‖∑ j : Fin N, (S i j : ℂ) * u j‖ + ‖avgSu‖) := by
        rw [norm_mul]
        exact add_le_add (hf i) (mul_le_mul hm2 (norm_sub_le _ _) (norm_nonneg _) zero_le_one)
    _ ≤ M + ((2 * c₂ / c₁) * M + (2 * c₂ / c₁) * M) := by linarith [hSu_le i, havg_le]
    _ = (1 + 4 * c₂ / c₁) * M := by ring

end VarianceSpectralGap

/-! ### 4. Generalized Wigner self-consistent vector stability -/

section VectorStability

/-- Exact algebraic perturbation identity for the generalized Wigner self-consistent equation. -/
theorem selfConsistent_perturbation_identity {N : ℕ} {z m : ℂ} (hm : m * (z + m) = -1)
    (S : Fin N → Fin N → ℝ) (g r : Fin N → ℂ)
    (hself : ∀ i : Fin N, g i * (z + (∑ j : Fin N, (S i j : ℂ) * g j) - r i) = -1) (i : Fin N) :
    (g i - m) - m ^ 2 * ∑ j : Fin N, (S i j : ℂ) * (g j - m) =
      m ^ 2 * ((((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m - r i) +
        m * (g i - m) * ((((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m +
          (∑ j : Fin N, (S i j : ℂ) * (g j - m)) - r i) := by
  have hsum : ∑ j : Fin N, (S i j : ℂ) * g j =
      m + (((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m + ∑ j : Fin N, (S i j : ℂ) * (g j - m) := by
    have hsplit : ∑ j : Fin N, (S i j : ℂ) * g j =
        (∑ j : Fin N, (S i j : ℂ)) * m + ∑ j : Fin N, (S i j : ℂ) * (g j - m) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_one]; ring
  have hgi := hself i
  rw [hsum] at hgi
  linear_combination g i * hm - m * hgi

/-- **Exterior diagonal-dominance stability** (`2.1 ≤ |Re z|`): when `202 c₃ ≤ N` and
`∀ i, ‖g i - m_sc(z)‖ ≤ 1 / 1000`, the self-consistent equation yields both an `L^∞` bound
`‖g i - m_sc(z)‖ ≤ 800 (c₃ / N + ρ)` and an averaged bound controlled by `‖(1/N) ∑ r_i‖`. -/
theorem selfConsistent_exterior_stability {N : ℕ} (hN : 1 ≤ N) {c₃ : ℝ} (hc₃ : 0 ≤ c₃)
    (hN_ge : 202 * c₃ ≤ (N : ℝ)) {z : ℂ} (hz : 0 < z.im) (hre : (21 / 10 : ℝ) ≤ |z.re|)
    (S : Fin N → Fin N → ℝ) (hsym : ∀ i j, S i j = S j i) (hnn : ∀ i j, 0 ≤ S i j)
    (hrow : ∀ i, |∑ j : Fin N, S i j - 1| ≤ c₃ / (N : ℝ))
    (g r : Fin N → ℂ)
    (hself : ∀ i : Fin N, g i * (z + (∑ j : Fin N, (S i j : ℂ) * g j) - r i) = -1)
    {Λ ρ : ℝ} (hΛ_nn : 0 ≤ Λ) (hΛ_small : Λ ≤ 1 / 1000) (hρ_nn : 0 ≤ ρ)
    (hv_le : ∀ i : Fin N, ‖g i - resolventTransform (semicircleReal 0 1) z‖ ≤ Λ)
    (hr_le : ∀ i : Fin N, ‖r i‖ ≤ ρ) :
    (∀ i : Fin N, ‖g i - resolventTransform (semicircleReal 0 1) z‖ ≤
      800 * (c₃ / (N : ℝ) + ρ)) ∧
    ‖((N : ℂ)⁻¹ * ∑ i : Fin N, g i) - resolventTransform (semicircleReal 0 1) z‖ ≤
      101 * (‖(N : ℂ)⁻¹ * ∑ i : Fin N, r i‖ + (c₃ / (N : ℝ)) * (1 + 2 * Λ) +
        2 * Λ ^ 2 + Λ * ρ) := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
  have hm_eq : m * (z + m) = -1 := by
    have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at h
    simp only [NNReal.coe_one, ofReal_one, ofReal_zero, sub_zero, one_mul] at h
    linear_combination h
  have hm_le : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  have hm2_le : ‖m‖ ^ 2 ≤ 100 / 101 := norm_sq_resolventTransform_le_of_abs_re_ge hz hre
  have hδ_le : c₃ / (N : ℝ) ≤ 1 / 202 := by rw [div_le_iff₀ hN_pos]; linarith
  have hSrow_le (i : Fin N) : ∑ j : Fin N, S i j ≤ 1 + c₃ / (N : ℝ) := by
    linarith [(abs_le.mp (hrow i)).2]
  have hd_le (i : Fin N) : ‖(((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ)‖ ≤ c₃ / (N : ℝ) := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hrow i
  have hSv_le (i : Fin N) {B : ℝ} (hB : 0 ≤ B) (hvb : ∀ j, ‖g j - m‖ ≤ B) :
      ‖∑ j : Fin N, (S i j : ℂ) * (g j - m)‖ ≤ (1 + c₃ / (N : ℝ)) * B := by
    calc ‖∑ j : Fin N, (S i j : ℂ) * (g j - m)‖
        ≤ ∑ j : Fin N, ‖(S i j : ℂ) * (g j - m)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin N, S i j * B := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn i j)]
          exact mul_le_mul_of_nonneg_left (hvb j) (hnn i j)
      _ = (∑ j : Fin N, S i j) * B := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + c₃ / (N : ℝ)) * B := mul_le_mul_of_nonneg_right (hSrow_le i) hB
  let M_v : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦ ‖g i - m‖
  have hMv_ge (i : Fin N) : ‖g i - m‖ ≤ M_v :=
    Finset.le_sup' (fun k ↦ ‖g k - m‖) (Finset.mem_univ i)
  have hMv_nn : 0 ≤ M_v := (norm_nonneg _).trans (hMv_ge ⟨0, hN⟩)
  have hMv_le_Λ : M_v ≤ Λ := Finset.sup'_le _ _ fun i _ ↦ hv_le i
  have hstep (i : Fin N) : ‖g i - m‖ ≤ (201 / 202 + 2 / 1000) * M_v + 2 * (c₃ / (N : ℝ) + ρ) := by
    have hid := selfConsistent_perturbation_identity hm_eq S g r hself i
    have hvi : g i - m = m ^ 2 * ∑ j : Fin N, (S i j : ℂ) * (g j - m) +
        (m ^ 2 * ((((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m - r i) +
        m * (g i - m) * ((((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m +
          (∑ j : Fin N, (S i j : ℂ) * (g j - m)) - r i)) := by linear_combination hid
    have hdm : ‖(((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m‖ ≤ c₃ / (N : ℝ) := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hm_le).trans (hd_le i)
    have ht1 : ‖m ^ 2 * ∑ j : Fin N, (S i j : ℂ) * (g j - m)‖ ≤ (201 / 202 : ℝ) * M_v := by
      rw [norm_mul, norm_pow]
      calc ‖m‖ ^ 2 * ‖∑ j : Fin N, (S i j : ℂ) * (g j - m)‖
          ≤ (100 / 101 : ℝ) * ((1 + c₃ / (N : ℝ)) * M_v) :=
            mul_le_mul hm2_le (hSv_le i hMv_nn hMv_ge) (norm_nonneg _) (by positivity)
        _ ≤ (201 / 202 : ℝ) * M_v := by nlinarith
    have ht2 : ‖m ^ 2 * ((((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m - r i)‖ ≤
        c₃ / (N : ℝ) + ρ := by
      rw [norm_mul, norm_pow]
      have h1 : ‖((((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m - r i)‖ ≤ c₃ / (N : ℝ) + ρ :=
        (norm_sub_le _ _).trans (add_le_add hdm (hr_le i))
      exact (mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [norm_nonneg m])).trans h1
    have ht3 : ‖m * (g i - m) * ((((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m +
        (∑ j : Fin N, (S i j : ℂ) * (g j - m)) - r i)‖ ≤
        (2 / 1000 : ℝ) * M_v + (c₃ / (N : ℝ) + ρ) := by
      rw [norm_mul, norm_mul]
      have h1 : ‖((((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m +
          (∑ j : Fin N, (S i j : ℂ) * (g j - m)) - r i)‖ ≤
          (c₃ / (N : ℝ) + ρ) + (1 + c₃ / (N : ℝ)) * M_v := by
        have ha : ‖(((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m +
            (∑ j : Fin N, (S i j : ℂ) * (g j - m))‖ ≤
            c₃ / (N : ℝ) + (1 + c₃ / (N : ℝ)) * M_v :=
          (norm_add_le _ _).trans (add_le_add hdm (hSv_le i hMv_nn hMv_ge))
        linarith [norm_sub_le ((((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m +
          ∑ j : Fin N, (S i j : ℂ) * (g j - m)) (r i), hr_le i]
      have hmg : ‖m‖ * ‖g i - m‖ ≤ 1 / 1000 :=
        (mul_le_of_le_one_left (norm_nonneg _) hm_le).trans ((hv_le i).trans hΛ_small)
      have hmg2 : ‖m‖ * ‖g i - m‖ ≤ 1 := by linarith
      calc ‖m‖ * ‖g i - m‖ * ‖((((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m +
              (∑ j : Fin N, (S i j : ℂ) * (g j - m)) - r i)‖
          ≤ ‖m‖ * ‖g i - m‖ * ((c₃ / (N : ℝ) + ρ) + (1 + c₃ / (N : ℝ)) * M_v) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (‖m‖ * ‖g i - m‖) * (c₃ / (N : ℝ) + ρ) +
            (‖m‖ * ‖g i - m‖) * (1 + c₃ / (N : ℝ)) * M_v := by ring
        _ ≤ 1 * (c₃ / (N : ℝ) + ρ) + (1 / 1000) * (1 + 1 / 202) * M_v := by
            refine add_le_add (mul_le_mul_of_nonneg_right hmg2 (by positivity)) ?_
            exact mul_le_mul_of_nonneg_right (mul_le_mul hmg (by linarith) (by positivity)
              (by norm_num)) hMv_nn
        _ ≤ (2 / 1000 : ℝ) * M_v + (c₃ / (N : ℝ) + ρ) := by nlinarith
    calc ‖g i - m‖
        ≤ ‖m ^ 2 * ∑ j : Fin N, (S i j : ℂ) * (g j - m)‖ +
            (‖m ^ 2 * ((((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m - r i)‖ +
              ‖m * (g i - m) * ((((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m +
                (∑ j : Fin N, (S i j : ℂ) * (g j - m)) - r i)‖) := by
          conv_lhs => rw [hvi]
          exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ (201 / 202 + 2 / 1000) * M_v + 2 * (c₃ / (N : ℝ) + ρ) := by linarith
  have hMv_bound : M_v ≤ 800 * (c₃ / (N : ℝ) + ρ) := by
    have h1 : M_v ≤ (201 / 202 + 2 / 1000) * M_v + 2 * (c₃ / (N : ℝ) + ρ) :=
      Finset.sup'_le _ _ fun i _ ↦ hstep i
    linarith
  refine ⟨fun i ↦ (hMv_ge i).trans hMv_bound, ?_⟩
  set vavg : ℂ := ((N : ℂ)⁻¹ * ∑ i : Fin N, g i) - m
  have hvavg_eq : vavg = (N : ℂ)⁻¹ * ∑ i : Fin N, (g i - m) := by
    simp only [vavg, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hN_ne]
  have hsum_Sv : ∑ i : Fin N, ∑ j : Fin N, (S i j : ℂ) * (g j - m) =
      (∑ j : Fin N, (g j - m)) +
        ∑ j : Fin N, (((∑ i : Fin N, S j i) - 1 : ℝ) : ℂ) * (g j - m) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_one]
    have h1 : ∑ i : Fin N, (S i j : ℂ) = ∑ i : Fin N, (S j i : ℂ) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hsym i j]
    rw [h1]; ring
  have havg_id : (1 - m ^ 2) * vavg =
      m ^ 2 * ((N : ℂ)⁻¹ * ∑ j : Fin N, (((∑ i : Fin N, S j i) - 1 : ℝ) : ℂ) * (g j - m)) +
      m ^ 2 * ((N : ℂ)⁻¹ * ∑ i : Fin N, (((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m) -
      m ^ 2 * ((N : ℂ)⁻¹ * ∑ i : Fin N, r i) +
      (N : ℂ)⁻¹ * ∑ i : Fin N, m * (g i - m) * ((((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m +
        (∑ j : Fin N, (S i j : ℂ) * (g j - m)) - r i) := by
    have hsum_all := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
      selfConsistent_perturbation_identity hm_eq S g r hself i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
    rw [hsum_Sv] at hsum_all
    have hscaled := congrArg ((N : ℂ)⁻¹ * ·) hsum_all
    have hsub_sum : ∑ j : Fin N, (g j - m) = ∑ i : Fin N, g i - ∑ _i : Fin N, m :=
      Finset.sum_sub_distrib g (fun _ ↦ m)
    rw [hsub_sum] at hscaled
    rw [hvavg_eq, hsub_sum]
    linear_combination hscaled
  have h1m2 : (1 / 101 : ℝ) ≤ ‖1 - m ^ 2‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (m ^ 2)
    rw [norm_one, norm_pow] at htri; linarith
  have havg_bound (f : Fin N → ℂ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C) :
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N, f i‖ ≤ C := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, f i‖ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖f i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hf i) (by positivity)
      _ = C := by simp [inv_mul_cancel_left₀ hN_pos.ne']
  have hm2_le1 : ‖m ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg m]
  have hb1 : ‖m ^ 2 * ((N : ℂ)⁻¹ *
      ∑ j : Fin N, (((∑ i : Fin N, S j i) - 1 : ℝ) : ℂ) * (g j - m))‖ ≤ (c₃ / (N : ℝ)) * Λ := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hm2_le1).trans
      (havg_bound _ (by positivity) fun j ↦ ?_)
    rw [norm_mul]; exact mul_le_mul (hd_le j) (hv_le j) (norm_nonneg _) (by positivity)
  have hb2 : ‖m ^ 2 * ((N : ℂ)⁻¹ *
      ∑ i : Fin N, (((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m)‖ ≤ c₃ / (N : ℝ) := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hm2_le1).trans
      (havg_bound _ (by positivity) fun i ↦ ?_)
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hm_le).trans (hd_le i)
  have hb3 : ‖m ^ 2 * ((N : ℂ)⁻¹ * ∑ i : Fin N, r i)‖ ≤ ‖(N : ℂ)⁻¹ * ∑ i : Fin N, r i‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hm2_le1
  have hb4 : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, m * (g i - m) *
      ((((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m +
        (∑ j : Fin N, (S i j : ℂ) * (g j - m)) - r i)‖ ≤
      (c₃ / (N : ℝ)) * Λ + 2 * Λ ^ 2 + Λ * ρ := by
    refine havg_bound _ (by positivity) fun i ↦ ?_
    rw [norm_mul, norm_mul]
    have hdm : ‖(((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m‖ ≤ c₃ / (N : ℝ) := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hm_le).trans (hd_le i)
    have h1 : ‖((((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m +
        (∑ j : Fin N, (S i j : ℂ) * (g j - m)) - r i)‖ ≤
        c₃ / (N : ℝ) + (1 + c₃ / (N : ℝ)) * Λ + ρ := by
      have ha : ‖(((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m +
          (∑ j : Fin N, (S i j : ℂ) * (g j - m))‖ ≤
          c₃ / (N : ℝ) + (1 + c₃ / (N : ℝ)) * Λ :=
        (norm_add_le _ _).trans (add_le_add hdm (hSv_le i hΛ_nn hv_le))
      linarith [norm_sub_le ((((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m +
        ∑ j : Fin N, (S i j : ℂ) * (g j - m)) (r i), hr_le i]
    calc ‖m‖ * ‖g i - m‖ * ‖((((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ) * m +
            (∑ j : Fin N, (S i j : ℂ) * (g j - m)) - r i)‖
        ≤ Λ * (c₃ / (N : ℝ) + (1 + c₃ / (N : ℝ)) * Λ + ρ) :=
          mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hm_le).trans (hv_le i)) h1
            (norm_nonneg _) hΛ_nn
      _ ≤ (c₃ / (N : ℝ)) * Λ + 2 * Λ ^ 2 + Λ * ρ := by nlinarith [sq_nonneg Λ]
  have hprod_le : (1 / 101 : ℝ) * ‖vavg‖ ≤
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N, r i‖ + (c₃ / (N : ℝ)) * (1 + 2 * Λ) + 2 * Λ ^ 2 + Λ * ρ := by
    have htri : ‖(1 - m ^ 2) * vavg‖ ≤
        ‖(N : ℂ)⁻¹ * ∑ i : Fin N, r i‖ + (c₃ / (N : ℝ)) * (1 + 2 * Λ) + 2 * Λ ^ 2 + Λ * ρ := by
      rw [havg_id]
      have h1 := (norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hb1 hb2)) hb3))
        hb4)
      linarith
    rw [norm_mul] at htri
    nlinarith [norm_nonneg vavg]
  linarith

/-- **General interior/edge vector stability**: for any `z` with `0 < z.im`, symmetric variance
profile `S` satisfying `(c₁, c₂, c₃)` (`2 c₃ / c₁ + 4 ≤ N`, `c₃ ≤ N`), and `C_⊥ = 1 + 4 c₂ / c₁`,
whenever `∀ i, ‖g i - m_sc(z)‖ ≤ (28 C_⊥)⁻¹` and `∀ i, ‖r i‖ ≤ ρ`, the centered vector
`u_i = g_i - m_N` satisfies `‖u_i‖ ≤ 20 C_⊥ (c₃ / N) + 8 C_⊥ ρ` (independent of `‖m_N - m_sc‖`),
and `semicircleResidual 0 1 z m_N` obeys a sharp quadratic bound controlled by `‖(1/N) ∑ r_i‖`. -/
theorem selfConsistent_interior_stability {N : ℕ} (hN : 1 ≤ N) {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hN_ge : 2 * c₃ / c₁ + 4 ≤ (N : ℝ)) (hc₃_le : c₃ ≤ (N : ℝ))
    {z : ℂ} (hz : 0 < z.im)
    (S : Fin N → Fin N → ℝ) (hsym : ∀ i j, S i j = S j i) (hnn : ∀ i j, 0 ≤ S i j)
    (hlo : ∀ i j, i ≠ j → c₁ / (N : ℝ) ≤ S i j) (hhi : ∀ i j, S i j ≤ c₂ / (N : ℝ))
    (hrow : ∀ i, |∑ j : Fin N, S i j - 1| ≤ c₃ / (N : ℝ))
    (g r : Fin N → ℂ)
    (hself : ∀ i : Fin N, g i * (z + (∑ j : Fin N, (S i j : ℂ) * g j) - r i) = -1)
    {ρ : ℝ} (hρ_nn : 0 ≤ ρ)
    (hv_small : ∀ i : Fin N,
      ‖g i - resolventTransform (semicircleReal 0 1) z‖ ≤ (28 * (1 + 4 * c₂ / c₁))⁻¹)
    (hr_le : ∀ i : Fin N, ‖r i‖ ≤ ρ) :
    let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, g i
    let Cperp : ℝ := 1 + 4 * c₂ / c₁
    let U : ℝ := 20 * Cperp * (c₃ / (N : ℝ)) + 8 * Cperp * ρ
    (∀ i : Fin N, ‖g i - mN‖ ≤ U) ∧
    ‖semicircleResidual 0 1 z mN‖ ≤
      2 * ‖(N : ℂ)⁻¹ * ∑ i : Fin N, r i‖ + ρ * U + 6 * (c₃ / (N : ℝ)) + 2 * U ^ 2 := by
  set m := resolventTransform (semicircleReal 0 1) z
  set mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, g i
  set Cperp : ℝ := 1 + 4 * c₂ / c₁
  set δN : ℝ := c₃ / (N : ℝ)
  set U : ℝ := 20 * Cperp * δN + 8 * Cperp * ρ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hN)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₂
  have hCperp_ge : 1 ≤ Cperp := by
    have : 0 ≤ 4 * c₂ / c₁ := by positivity
    linarith
  have hδN_nn : 0 ≤ δN := by positivity
  have hδN_le1 : δN ≤ 1 := (div_le_one hN_pos).mpr hc₃_le
  have hm_eq : m * (z + m) = -1 := by
    have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
    rw [semicircleResidual_def] at h
    simp only [NNReal.coe_one, ofReal_one, ofReal_zero, sub_zero, one_mul] at h
    linear_combination h
  have hm_le : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  set Λ : ℝ := (28 * Cperp)⁻¹
  have hΛ_pos : 0 < Λ := by positivity
  have hΛ_le1 : Λ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set vavg : ℂ := mN - m
  let u : Fin N → ℂ := fun i ↦ g i - mN
  have hu_sum0 : ∑ i : Fin N, u i = 0 := by
    simp only [u, mN, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel_left₀ hN_ne, sub_self]
  have havg_bound (f : Fin N → ℂ) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i, ‖f i‖ ≤ C) :
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N, f i‖ ≤ C := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, f i‖ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖f i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hf i) (by positivity)
      _ = C := by simp [inv_mul_cancel_left₀ hN_pos.ne']
  have hvavg_le : ‖vavg‖ ≤ Λ := by
    have h1 : vavg = (N : ℂ)⁻¹ * ∑ i : Fin N, (g i - m) := by
      simp only [vavg, mN, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hN_ne]
    rw [h1]; exact havg_bound _ hΛ_pos.le hv_small
  let Lu : ℝ := Finset.univ.sup' ⟨⟨0, hN⟩, Finset.mem_univ _⟩ fun i ↦ ‖u i‖
  have hLu_ge (i : Fin N) : ‖u i‖ ≤ Lu := Finset.le_sup' (fun k ↦ ‖u k‖) (Finset.mem_univ i)
  have hLu_nn : 0 ≤ Lu := (norm_nonneg _).trans (hLu_ge ⟨0, hN⟩)
  have hLu_le2Λ : Lu ≤ 2 * Λ := Finset.sup'_le _ _ fun i _ ↦ by
    have h1 : u i = (g i - m) - vavg := by simp only [u, vavg]; ring
    rw [h1]; exact (norm_sub_le _ _).trans (by linarith [hv_small i, hvavg_le])
  let d : Fin N → ℂ := fun i ↦ (((∑ j : Fin N, S i j) - 1 : ℝ) : ℂ)
  have hd_le (i : Fin N) : ‖d i‖ ≤ δN := by
    simp only [d, Complex.norm_real, Real.norm_eq_abs]; exact hrow i
  have hSrow_le (i : Fin N) : ∑ j : Fin N, S i j ≤ 1 + δN := by linarith [(abs_le.mp (hrow i)).2]
  have hSu_le (i : Fin N) : ‖∑ j : Fin N, (S i j : ℂ) * u j‖ ≤ (1 + δN) * Lu := by
    calc ‖∑ j : Fin N, (S i j : ℂ) * u j‖
        ≤ ∑ j : Fin N, ‖(S i j : ℂ) * u j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin N, S i j * Lu := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn i j)]
          exact mul_le_mul_of_nonneg_left (hLu_ge j) (hnn i j)
      _ = (∑ j : Fin N, S i j) * Lu := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 + δN) * Lu := mul_le_mul_of_nonneg_right (hSrow_le i) hLu_nn
  let F : Fin N → ℂ := fun i ↦
    m ^ 2 * (d i * m - r i) + m * (g i - m) * (d i * m - r i) +
      m * (vavg ^ 2 * d i + vavg * ((∑ j : Fin N, (S i j : ℂ) * u j) + u i) +
        vavg * d i * u i + u i * ∑ j : Fin N, (S i j : ℂ) * u j)
  have hE_eq (i : Fin N) :
      (g i - m) - m ^ 2 * ∑ j : Fin N, (S i j : ℂ) * (g j - m) = m * vavg ^ 2 + F i := by
    have hid := selfConsistent_perturbation_identity hm_eq S g r hself i
    have hSv : ∑ j : Fin N, (S i j : ℂ) * (g j - m) =
        vavg + d i * vavg + ∑ j : Fin N, (S i j : ℂ) * u j := by
      have h1 : ∑ j : Fin N, (S i j : ℂ) * (g j - m) =
          (∑ j : Fin N, (S i j : ℂ)) * vavg + ∑ j : Fin N, (S i j : ℂ) * u j := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [u, vavg]; ring
      rw [h1]; simp only [d, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_one]; ring
    have hvi : g i - m = vavg + u i := by simp only [u, vavg]; ring
    dsimp only [F]
    rw [hid]
    have hstep : m * (g i - m) * (d i * m + (∑ j : Fin N, (S i j : ℂ) * (g j - m)) - r i) =
        m * (g i - m) * (d i * m - r i) + m * (vavg + u i) *
          (vavg + d i * vavg + ∑ j : Fin N, (S i j : ℂ) * u j) := by
      rw [← hSv]
      conv_rhs => rw [← hvi]
      ring
    change m ^ 2 * (d i * m - r i) + m * (g i - m) * (d i * m +
      (∑ j : Fin N, (S i j : ℂ) * (g j - m)) - r i) = _
    rw [hstep]; ring
  have hproj_eq (i : Fin N) :
      u i - m ^ 2 * ((∑ j : Fin N, (S i j : ℂ) * u j) -
          ((N : ℂ)⁻¹ * ∑ k : Fin N, ∑ j : Fin N, (S k j : ℂ) * u j)) =
        (F i - (N : ℂ)⁻¹ * ∑ k : Fin N, F k) +
          m ^ 2 * vavg * (d i - (N : ℂ)⁻¹ * ∑ k : Fin N, d k) := by
    have hSv (k : Fin N) : ∑ j : Fin N, (S k j : ℂ) * (g j - m) =
        (1 + d k) * vavg + ∑ j : Fin N, (S k j : ℂ) * u j := by
      have h1 : ∑ j : Fin N, (S k j : ℂ) * (g j - m) =
          (∑ j : Fin N, (S k j : ℂ)) * vavg + ∑ j : Fin N, (S k j : ℂ) * u j := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [u, vavg]; ring
      rw [h1]; simp only [d, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_one]; ring
    have havgE : vavg - m ^ 2 * ((N : ℂ)⁻¹ * ∑ k : Fin N,
        ∑ j : Fin N, (S k j : ℂ) * (g j - m)) = m * vavg ^ 2 + (N : ℂ)⁻¹ * ∑ k : Fin N, F k := by
      have hsum := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ hE_eq k
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hscaled := congrArg ((N : ℂ)⁻¹ * ·) hsum
      have hv1 : (N : ℂ)⁻¹ * ∑ k : Fin N, (g k - m) = vavg := by
        simp only [vavg, mN, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hN_ne]
      have hNinv : (N : ℂ)⁻¹ * (N : ℂ) = 1 := inv_mul_cancel₀ hN_ne
      linear_combination hscaled - hv1 + (m * vavg ^ 2) * hNinv
    have havgSv : (N : ℂ)⁻¹ * ∑ k : Fin N, ∑ j : Fin N, (S k j : ℂ) * (g j - m) =
        (1 + (N : ℂ)⁻¹ * ∑ k : Fin N, d k) * vavg +
          (N : ℂ)⁻¹ * ∑ k : Fin N, ∑ j : Fin N, (S k j : ℂ) * u j := by
      simp_rw [hSv, add_mul, one_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul]
      rw [mul_add, mul_add, inv_mul_cancel_left₀ hN_ne]; ring
    have hi := hE_eq i
    rw [hSv i] at hi
    rw [havgSv] at havgE
    have hui : g i - m - vavg = u i := by simp only [u, vavg]; ring
    linear_combination hi - havgE - hui
  have hF_le (i : Fin N) : ‖F i‖ ≤ 4 * δN + 2 * ρ + 7 * Λ * Lu := by
    have hm2_le : ‖m ^ 2‖ ≤ 1 := by rw [norm_pow]; nlinarith [norm_nonneg m]
    have hdmr : ‖d i * m - r i‖ ≤ δN + ρ :=
      (norm_sub_le _ _).trans (add_le_add (by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hm_le).trans (hd_le i))
        (hr_le i))
    have ht1 : ‖m ^ 2 * (d i * m - r i)‖ ≤ δN + ρ := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hm2_le).trans hdmr
    have ht2 : ‖m * (g i - m) * (d i * m - r i)‖ ≤ δN + ρ := by
      rw [norm_mul, norm_mul]
      have h1 : ‖m‖ * ‖g i - m‖ ≤ 1 :=
        (mul_le_of_le_one_left (norm_nonneg _) hm_le).trans ((hv_small i).trans hΛ_le1)
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hdmr
    have ht3 : ‖m * (vavg ^ 2 * d i + vavg * ((∑ j : Fin N, (S i j : ℂ) * u j) + u i) +
        vavg * d i * u i + u i * ∑ j : Fin N, (S i j : ℂ) * u j)‖ ≤
        2 * δN + 7 * Λ * Lu := by
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hm_le).trans ?_
      have ha : ‖vavg ^ 2 * d i‖ ≤ δN := by
        rw [norm_mul, norm_pow]
        have h1 : ‖vavg‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg vavg, hvavg_le, hΛ_le1]
        exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hd_le i)
      have hb : ‖vavg * ((∑ j : Fin N, (S i j : ℂ) * u j) + u i)‖ ≤ 3 * Λ * Lu := by
        rw [norm_mul]
        have h1 : ‖(∑ j : Fin N, (S i j : ℂ) * u j) + u i‖ ≤ 3 * Lu := by
          have htri := norm_add_le (∑ j : Fin N, (S i j : ℂ) * u j) (u i)
          nlinarith [hSu_le i, hLu_ge i]
        exact (mul_le_mul hvavg_le h1 (norm_nonneg _) hΛ_pos.le).trans_eq (by ring)
      have hc : ‖vavg * d i * u i‖ ≤ δN := by
        rw [norm_mul, norm_mul]
        have h1 : ‖vavg‖ * ‖d i‖ ≤ Λ * δN := mul_le_mul hvavg_le (hd_le i) (norm_nonneg _) hΛ_pos.le
        have h2 : ‖u i‖ ≤ 2 * Λ := (hLu_ge i).trans hLu_le2Λ
        have hΛ_le28 : Λ ≤ 1 / 28 := by
          rw [one_div]; exact inv_anti₀ (by norm_num : (0 : ℝ) < 28) (by linarith)
        have h3 : 2 * Λ ^ 2 ≤ 1 := by nlinarith [hΛ_pos, hΛ_le28]
        calc ‖vavg‖ * ‖d i‖ * ‖u i‖ ≤ (Λ * δN) * (2 * Λ) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = (2 * Λ ^ 2) * δN := by ring
          _ ≤ 1 * δN := mul_le_mul_of_nonneg_right h3 hδN_nn
          _ = δN := one_mul _
      have hd : ‖u i * ∑ j : Fin N, (S i j : ℂ) * u j‖ ≤ 4 * Λ * Lu := by
        rw [norm_mul]
        calc ‖u i‖ * ‖∑ j : Fin N, (S i j : ℂ) * u j‖
            ≤ (2 * Λ) * ((1 + δN) * Lu) :=
              mul_le_mul ((hLu_ge i).trans hLu_le2Λ) (hSu_le i) (norm_nonneg _) (by positivity)
          _ ≤ (2 * Λ) * (2 * Lu) :=
              mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          _ = 4 * Λ * Lu := by ring
      have htri := (norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)) hd)
      linarith
    dsimp only [F]
    have htri := (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2)) ht3)
    linarith
  have hrhs_le (i : Fin N) :
      ‖u i - m ^ 2 * ((∑ j : Fin N, (S i j : ℂ) * u j) -
        ((N : ℂ)⁻¹ * ∑ k : Fin N, ∑ j : Fin N, (S k j : ℂ) * u j))‖ ≤
      10 * δN + 4 * ρ + 14 * Λ * Lu := by
    rw [hproj_eq i]
    have hF_avg : ‖(N : ℂ)⁻¹ * ∑ k : Fin N, F k‖ ≤ 4 * δN + 2 * ρ + 7 * Λ * Lu :=
      havg_bound F (by positivity) hF_le
    have hd_avg : ‖(N : ℂ)⁻¹ * ∑ k : Fin N, d k‖ ≤ δN := havg_bound d hδN_nn hd_le
    have hm2v : ‖m ^ 2 * vavg‖ ≤ 1 := by
      rw [norm_mul, norm_pow]; nlinarith [norm_nonneg m, norm_nonneg vavg, hvavg_le, hΛ_le1]
    have h1 : ‖F i - (N : ℂ)⁻¹ * ∑ k : Fin N, F k‖ ≤ 8 * δN + 4 * ρ + 14 * Λ * Lu := by
      linarith [norm_sub_le (F i) ((N : ℂ)⁻¹ * ∑ k : Fin N, F k), hF_le i, hF_avg]
    have h2 : ‖m ^ 2 * vavg * (d i - (N : ℂ)⁻¹ * ∑ k : Fin N, d k)‖ ≤ 2 * δN := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hm2v).trans
        ((norm_sub_le _ _).trans (by linarith [hd_le i, hd_avg]))
    linarith [norm_add_le (F i - (N : ℂ)⁻¹ * ∑ k : Fin N, F k)
      (m ^ 2 * vavg * (d i - (N : ℂ)⁻¹ * ∑ k : Fin N, d k))]
  have hLu_rec : Lu ≤ Cperp * (10 * δN + 4 * ρ + 14 * Λ * Lu) :=
    Finset.sup'_le _ _ fun i _ ↦
      norm_le_of_sub_sq_mul_proj_le hN hc₁ hc₂ hN_ge S hsym hnn hlo hhi hrow hm_le hu_sum0
        (by positivity) hrhs_le i
  have h14 : Cperp * (14 * Λ * Lu) = Lu / 2 := by
    have hCp_ne : Cperp ≠ 0 := by linarith
    simp only [Λ]; field_simp [hCp_ne]; ring
  have hLu_le_U : Lu ≤ U := by
    have h1 : Lu ≤ Cperp * (10 * δN + 4 * ρ) + Lu / 2 := by
      have hexp : Cperp * (10 * δN + 4 * ρ + 14 * Λ * Lu) =
          Cperp * (10 * δN + 4 * ρ) + Cperp * (14 * Λ * Lu) := by ring
      linarith [hLu_rec, hexp, h14]
    simp only [U]; linarith
  refine ⟨fun i ↦ (hLu_ge i).trans hLu_le_U, ?_⟩
  have hres_id : semicircleResidual 0 1 z mN =
      mN * ((N : ℂ)⁻¹ * ∑ i : Fin N, r i) + (N : ℂ)⁻¹ * ∑ i : Fin N, r i * u i -
        (N : ℂ)⁻¹ * ∑ i : Fin N, d i * mN * g i -
        mN * ((N : ℂ)⁻¹ * ∑ j : Fin N, d j * u j) -
        (N : ℂ)⁻¹ * ∑ i : Fin N, (∑ j : Fin N, (S i j : ℂ) * u j) * u i := by
    have hrow_eq (i : Fin N) :
        mN * g i + z * g i + 1 =
          r i * g i - d i * mN * g i - (∑ j : Fin N, (S i j : ℂ) * u j) * g i := by
      have hSg : ∑ j : Fin N, (S i j : ℂ) * g j =
          (1 + d i) * mN + ∑ j : Fin N, (S i j : ℂ) * u j := by
        have h1 : ∑ j : Fin N, (S i j : ℂ) * g j =
            (∑ j : Fin N, (S i j : ℂ)) * mN + ∑ j : Fin N, (S i j : ℂ) * u j := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [u]; ring
        rw [h1]; simp only [d, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_one]; ring
      have hgi := hself i
      rw [hSg] at hgi
      linear_combination hgi
    have hsum_rows := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hrow_eq i
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_rows
    have hrg : ∑ i : Fin N, r i * g i = mN * ∑ i : Fin N, r i + ∑ i : Fin N, r i * u i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [u]; ring
    have hSug : ∑ i : Fin N, (∑ j : Fin N, (S i j : ℂ) * u j) * g i =
        mN * ∑ j : Fin N, d j * u j + ∑ i : Fin N, (∑ j : Fin N, (S i j : ℂ) * u j) * u i := by
      have h1 : ∑ i : Fin N, (∑ j : Fin N, (S i j : ℂ) * u j) * g i =
          mN * ∑ i : Fin N, ∑ j : Fin N, (S i j : ℂ) * u j +
            ∑ i : Fin N, (∑ j : Fin N, (S i j : ℂ) * u j) * u i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [u]; ring
      have h2 : ∑ i : Fin N, ∑ j : Fin N, (S i j : ℂ) * u j = ∑ j : Fin N, d j * u j := by
        rw [Finset.sum_comm]
        have h3 : ∑ j : Fin N, ∑ i : Fin N, (S i j : ℂ) * u j =
            (∑ j : Fin N, u j) + ∑ j : Fin N, d j * u j := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul]
          have hs : ∑ i : Fin N, (S i j : ℂ) = ∑ i : Fin N, (S j i : ℂ) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hsym i j]
          rw [hs]; simp only [d, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_one]; ring
        rw [h3, hu_sum0, zero_add]
      rw [h1, h2]
    rw [hrg, hSug] at hsum_rows
    have hscaled := congrArg ((N : ℂ)⁻¹ * ·) hsum_rows
    rw [semicircleResidual_def]
    simp only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero]
    have hmN_def : (N : ℂ)⁻¹ * ∑ i : Fin N, g i = mN := rfl
    have hNinv : (N : ℂ)⁻¹ * (N : ℂ) = 1 := inv_mul_cancel₀ hN_ne
    linear_combination hscaled - (mN + z) * hmN_def - hNinv
  have hmN_le2 : ‖mN‖ ≤ 2 := by
    have h1 : mN = m + vavg := by simp only [vavg]; ring
    rw [h1]; exact (norm_add_le _ _).trans (by linarith [hm_le, hvavg_le, hΛ_le1])
  have hgi_le2 (i : Fin N) : ‖g i‖ ≤ 2 := by
    have h1 : g i = m + (g i - m) := by ring
    rw [h1]; exact (norm_add_le _ _).trans (by linarith [hm_le, hv_small i, hΛ_le1])
  have hLu_le1 : Lu ≤ 1 := hLu_le2Λ.trans (by
    have h1 : Λ ≤ 1 / 28 := by
      rw [one_div]; exact inv_anti₀ (by norm_num : (0 : ℝ) < 28) (by linarith)
    linarith)
  have hb1 : ‖mN * ((N : ℂ)⁻¹ * ∑ i : Fin N, r i)‖ ≤ 2 * ‖(N : ℂ)⁻¹ * ∑ i : Fin N, r i‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right hmN_le2 (norm_nonneg _)
  have hb2 : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, r i * u i‖ ≤ ρ * U := by
    refine havg_bound _ (mul_nonneg hρ_nn (hLu_nn.trans hLu_le_U)) fun i ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (hr_le i) ((hLu_ge i).trans hLu_le_U) (norm_nonneg _) hρ_nn
  have hb3 : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, d i * mN * g i‖ ≤ 4 * δN := by
    refine havg_bound _ (by positivity) fun i ↦ ?_
    rw [norm_mul, norm_mul]
    calc ‖d i‖ * ‖mN‖ * ‖g i‖ ≤ δN * 2 * 2 :=
          mul_le_mul (mul_le_mul (hd_le i) hmN_le2 (norm_nonneg _) hδN_nn) (hgi_le2 i)
            (norm_nonneg _) (by positivity)
      _ = 4 * δN := by ring
  have hb4 : ‖mN * ((N : ℂ)⁻¹ * ∑ j : Fin N, d j * u j)‖ ≤ 2 * δN := by
    rw [norm_mul]
    have h1 : ‖(N : ℂ)⁻¹ * ∑ j : Fin N, d j * u j‖ ≤ δN := by
      refine havg_bound _ hδN_nn fun j ↦ ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((hLu_ge j).trans hLu_le1)).trans (hd_le j)
    exact (mul_le_mul hmN_le2 h1 (norm_nonneg _) zero_le_two).trans_eq (by ring)
  have hb5 : ‖(N : ℂ)⁻¹ * ∑ i : Fin N, (∑ j : Fin N, (S i j : ℂ) * u j) * u i‖ ≤ 2 * U ^ 2 := by
    refine havg_bound _ (by positivity) fun i ↦ ?_
    rw [norm_mul]
    calc ‖∑ j : Fin N, (S i j : ℂ) * u j‖ * ‖u i‖
        ≤ ((1 + δN) * Lu) * Lu := mul_le_mul (hSu_le i) (hLu_ge i) (norm_nonneg _) (by positivity)
      _ ≤ (2 * U) * U := mul_le_mul (by nlinarith) hLu_le_U hLu_nn (by positivity)
      _ = 2 * U ^ 2 := by ring
  rw [hres_id]
  have htri := (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hb1 hb2)) hb3)) hb4)) hb5)
  linarith

end VectorStability

end ProbabilityTheory
