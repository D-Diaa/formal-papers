module

public import PaperLib.Probability.RandomMatrixUniversality.SemicircleStabilityGrid
public import PaperLib.Probability.RandomMatrixUniversality.ResidualDerivatives
public import PaperLib.Probability.RandomMatrixUniversality.EdgeIndicatorBridge

import all PaperLib.Probability.RandomMatrixUniversality.EdgeIndicatorBridge
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Edge Semicircle Bounds, Resolvent Extraction, and `η`-Drop Bridges

Under standard Lean axioms, deterministic and probabilistic helper bounds for local semicircle
edge analysis:

1. **Exact semicircle imaginary-part identity and edge bounds** (`semicircle_im_exact_eq`,
   `im_semicircle_le_div_two_sqrt`, `im_semicircle_le_sqrt_im`,
   `norm_stabilityDenom_ge_two_sqrt_max`, `norm_stabilityDenom_ge_half_of_three_le`,
   `norm_stabilityDenom_le_three_sqrt_edge`, `im_semicircle_le_two_sqrt_edge`,
   `norm_semicircle_add_one_le_two_sqrt_edge`).
2. **Deterministic resolvent extraction** from `entryResidual` and
   `‖normTrace A z - m_sc(z)‖ ≤ 1 / 2`, plus large-`η` initialization
   (`resolvent_bounds_of_ten_le_im`).
3. **Markov inequality, finite union bound, and square-root fixed-point iteration**.
4. **Deterministic `η`-drop bridges** to edge resolvent bounds and `EdgeSandwichGoodEvent`.
-/

public section
noncomputable section

open Complex Finset Filter MeasureTheory PaperLib.Probability Set TauCeti.Probability
open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator NNReal

namespace ProbabilityTheory

/-! ### Part 1: Exact Semicircle Imaginary-Part Identity & Edge Bounds -/
section SemicircleEdgeBounds

private lemma semicircle_quad_eq {z : ℂ} (hz : 0 < z.im) :
    resolventTransform (semicircleReal 0 1) z * resolventTransform (semicircleReal 0 1) z +
      z * resolventTransform (semicircleReal 0 1) z + 1 = 0 := by
  have h := semicircleResidual_at_resolventTransform (a := 0) (v := 1) hz
  rw [semicircleResidual_def] at h
  simpa only [NNReal.coe_one, ofReal_one, one_mul, ofReal_zero, sub_zero] using h

private lemma stabilityDenom_sq_eq {z : ℂ} (hz : 0 < z.im) :
    semicircleStabilityDenom 0 1 z ^ 2 = z ^ 2 - 4 := by
  have h := semicircleStabilityDenom_sq (a := 0) (v := 1) hz
  simpa only [ofReal_zero, sub_zero, NNReal.coe_one, ofReal_one, mul_one] using h

private lemma norm_stabilityDenom_sq_eq {z : ℂ} (hz : 0 < z.im) :
    ‖semicircleStabilityDenom 0 1 z‖ ^ 2 = ‖z - 2‖ * ‖z + 2‖ := by
  rw [← norm_pow, stabilityDenom_sq_eq hz, ← norm_mul]
  congr 1; ring

private lemma norm_sub_two_le_abs_add {E η : ℝ} (hη : 0 ≤ η) :
    ‖((E : ℂ) + Complex.I * (η : ℂ)) - 2‖ ≤ |E - 2| + η := by
  have heq : ((E : ℂ) + Complex.I * (η : ℂ)) - 2 =
      ((E - 2 : ℝ) : ℂ) + Complex.I * (η : ℂ) := by
    push_cast; ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη]

/-- Exact quartic identity for the imaginary part of the standard semicircle Stieltjes transform
`m(E + i η)` (`0 < η`). -/
theorem semicircle_im_exact_eq {E η : ℝ} (hη : 0 < η) :
    let m := resolventTransform (semicircleReal 0 1) ((E : ℂ) + Complex.I * (η : ℂ))
    m.im * (m.im + η) * ((2 * m.im + η) ^ 2 + (E ^ 2 - 4)) = η ^ 2 := by
  intro m
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  have hz : 0 < z.im := by simp [z, hη]
  set β : ℂ := semicircleStabilityDenom 0 1 z
  have hβ_im : β.im = 2 * m.im + η := by
    dsimp only [β]
    rw [semicircleStabilityDenom_def]
    simp [z, m]
  have hsq : β ^ 2 = z ^ 2 - 4 := stabilityDenom_sq_eq hz
  have hz_re : z.re = E := by simp [z]
  have hz_im : z.im = η := by simp [z]
  have hre : β.re ^ 2 - β.im ^ 2 = E ^ 2 - η ^ 2 - 4 := by
    have h := congrArg Complex.re hsq
    simp only [sq, Complex.mul_re, Complex.sub_re, Complex.re_ofNat, hz_re, hz_im] at h
    linarith
  have him : β.re * β.im = E * η := by
    have h := congrArg Complex.im hsq
    simp only [sq, Complex.mul_im, Complex.sub_im, Complex.im_ofNat, hz_re, hz_im] at h
    linarith
  have hcomb : (β.im ^ 2 + E ^ 2 - η ^ 2 - 4) * β.im ^ 2 = E ^ 2 * η ^ 2 := by
    have h1 : β.re ^ 2 = β.im ^ 2 + E ^ 2 - η ^ 2 - 4 := by linarith
    calc (β.im ^ 2 + E ^ 2 - η ^ 2 - 4) * β.im ^ 2
        = β.re ^ 2 * β.im ^ 2 := by rw [h1]
      _ = (β.re * β.im) ^ 2 := by ring
      _ = (E * η) ^ 2 := by rw [him]
      _ = E ^ 2 * η ^ 2 := by ring
  have halg : 4 * (m.im * (m.im + η) * ((2 * m.im + η) ^ 2 + (E ^ 2 - 4)) - η ^ 2) =
      (β.im ^ 2 + E ^ 2 - η ^ 2 - 4) * β.im ^ 2 - E ^ 2 * η ^ 2 := by
    rw [hβ_im]; ring
  linarith

/-- Outside-edge imaginary-part decay `Im m_sc(E + i η) ≤ η / (2 * √(E - 2))` for `E > 2`,
`η > 0`. -/
theorem im_semicircle_le_div_two_sqrt {E η : ℝ} (hE : 2 < E) (hη : 0 < η) :
    (resolventTransform (semicircleReal 0 1) ((E : ℂ) + Complex.I * (η : ℂ))).im ≤
      η / (2 * Real.sqrt (E - 2)) := by
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  set m := resolventTransform (semicircleReal 0 1) z
  have hz : 0 < z.im := by simp [z, hη]
  have hm_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hex := semicircle_im_exact_eq (E := E) hη
  have hE2 : 0 < E - 2 := by linarith
  have hEsq : 4 * (E - 2) ≤ (2 * m.im + η) ^ 2 + (E ^ 2 - 4) := by
    nlinarith [sq_nonneg (2 * m.im + η)]
  have hmul : m.im ^ 2 * (4 * (E - 2)) ≤ η ^ 2 := by
    have h1 : m.im ^ 2 ≤ m.im * (m.im + η) := by nlinarith
    have h2 : m.im ^ 2 * (4 * (E - 2)) ≤
        m.im * (m.im + η) * ((2 * m.im + η) ^ 2 + (E ^ 2 - 4)) :=
      mul_le_mul h1 hEsq (by positivity) (by positivity)
    exact h2.trans_eq hex
  have hsq : (m.im * (2 * Real.sqrt (E - 2))) ^ 2 ≤ η ^ 2 := by
    calc (m.im * (2 * Real.sqrt (E - 2))) ^ 2
        = m.im ^ 2 * (4 * Real.sqrt (E - 2) ^ 2) := by ring
      _ = m.im ^ 2 * (4 * (E - 2)) := by rw [Real.sq_sqrt hE2.le]
      _ ≤ η ^ 2 := hmul
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (m.im * (2 * Real.sqrt (E - 2)) - η), Real.sqrt_nonneg (E - 2)]

/-- Edge imaginary-part bound `Im m_sc(E + i η) ≤ √η` for `E ≥ 2`, `η > 0`. -/
theorem im_semicircle_le_sqrt_im {E η : ℝ} (hE : 2 ≤ E) (hη : 0 < η) :
    (resolventTransform (semicircleReal 0 1) ((E : ℂ) + Complex.I * (η : ℂ))).im ≤
      Real.sqrt η := by
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  set m := resolventTransform (semicircleReal 0 1) z
  have hz : 0 < z.im := by simp [z, hη]
  have hm_pos : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hex := semicircle_im_exact_eq (E := E) hη
  have h1 : m.im ^ 2 ≤ m.im * (m.im + η) := by nlinarith
  have h2 : 4 * m.im ^ 2 ≤ (2 * m.im + η) ^ 2 + (E ^ 2 - 4) := by nlinarith
  have h4 : 4 * (m.im ^ 2) ^ 2 ≤ η ^ 2 := by
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [hmul.trans_eq hex]
  have hsq : m.im ^ 2 ≤ η := by
    nlinarith [sq_nonneg (m.im ^ 2 - η), sq_nonneg (m.im ^ 2)]
  exact Real.le_sqrt_of_sq_le hsq

/-- Lower bound `2 * √(max (E - 2) η) ≤ ‖semicircleStabilityDenom 0 1 (E + i η)‖`
for `E ≥ 2`, `η > 0`. -/
theorem norm_stabilityDenom_ge_two_sqrt_max {E η : ℝ} (hE : 2 ≤ E) (hη : 0 < η) :
    2 * Real.sqrt (max (E - 2) η) ≤
      ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η : ℂ))‖ := by
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  have hz : 0 < z.im := by simp [z, hη]
  have hre_sub : E - 2 ≤ ‖z - 2‖ := by
    have h := (le_abs_self (z - 2).re).trans (Complex.abs_re_le_norm (z - 2))
    simpa [z] using h
  have him_sub : η ≤ ‖z - 2‖ := by
    have h := (le_abs_self (z - 2).im).trans (Complex.abs_im_le_norm (z - 2))
    simpa [z] using h
  have hmax : max (E - 2) η ≤ ‖z - 2‖ := max_le hre_sub him_sub
  have hadd : (4 : ℝ) ≤ ‖z + 2‖ := by
    have h := (le_abs_self (z + 2).re).trans (Complex.abs_re_le_norm (z + 2))
    have hre : (z + 2).re = E + 2 := by simp [z]
    linarith
  have hmax_nn : 0 ≤ max (E - 2) η := le_max_of_le_right hη.le
  have hsq : (2 * Real.sqrt (max (E - 2) η)) ^ 2 ≤
      ‖semicircleStabilityDenom 0 1 z‖ ^ 2 := by
    rw [norm_stabilityDenom_sq_eq hz]
    calc (2 * Real.sqrt (max (E - 2) η)) ^ 2
        = max (E - 2) η * 4 := by
          rw [mul_pow, Real.sq_sqrt hmax_nn]; ring
      _ ≤ ‖z - 2‖ * ‖z + 2‖ := mul_le_mul hmax hadd (by norm_num) (norm_nonneg _)
  nlinarith [sq_nonneg (2 * Real.sqrt (max (E - 2) η) - ‖semicircleStabilityDenom 0 1 z‖),
    norm_nonneg (semicircleStabilityDenom 0 1 z), Real.sqrt_nonneg (max (E - 2) η)]

/-- Far-edge lower bound `E / 2 ≤ ‖semicircleStabilityDenom 0 1 (E + i η)‖` for `3 ≤ E`,
`η > 0`. -/
theorem norm_stabilityDenom_ge_half_of_three_le {E η : ℝ} (hE : 3 ≤ E) (hη : 0 < η) :
    E / 2 ≤ ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η : ℂ))‖ := by
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  have hz : 0 < z.im := by simp [z, hη]
  have h1 : E - 2 ≤ ‖z - 2‖ := by
    have h := (le_abs_self (z - 2).re).trans (Complex.abs_re_le_norm (z - 2))
    simpa [z] using h
  have h2 : E + 2 ≤ ‖z + 2‖ := by
    have h := (le_abs_self (z + 2).re).trans (Complex.abs_re_le_norm (z + 2))
    simpa [z] using h
  have hsq : (E / 2) ^ 2 ≤ ‖semicircleStabilityDenom 0 1 z‖ ^ 2 := by
    rw [norm_stabilityDenom_sq_eq hz]
    have hmul : (E - 2) * (E + 2) ≤ ‖z - 2‖ * ‖z + 2‖ :=
      mul_le_mul h1 h2 (by linarith) (norm_nonneg _)
    nlinarith
  nlinarith [sq_nonneg (E / 2 - ‖semicircleStabilityDenom 0 1 z‖),
    norm_nonneg (semicircleStabilityDenom 0 1 z)]

/-- Edge-window upper bound `‖β(E + i η)‖ ≤ 3 * √(|E - 2| + η)` for `|E - 2| ≤ 1`,
`0 < η ≤ 1`. -/
theorem norm_stabilityDenom_le_three_sqrt_edge {E η : ℝ} (hE : |E - 2| ≤ 1) (hη : 0 < η)
    (hη1 : η ≤ 1) :
    ‖semicircleStabilityDenom 0 1 ((E : ℂ) + Complex.I * (η : ℂ))‖ ≤
      3 * Real.sqrt (|E - 2| + η) := by
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  have hz : 0 < z.im := by simp [z, hη]
  have h1 : ‖z - 2‖ ≤ |E - 2| + η := norm_sub_two_le_abs_add hη.le
  have h2 : ‖z + 2‖ ≤ 9 := by
    have heq : z + 2 = ((E + 2 : ℝ) : ℂ) + Complex.I * (η : ℂ) := by
      simp only [z]; push_cast; ring
    rw [heq]
    have htri := norm_add_le ((E + 2 : ℝ) : ℂ) (Complex.I * (η : ℂ))
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη.le] at htri
    have habs : |E + 2| ≤ 5 := by
      rw [abs_le] at hE ⊢; constructor <;> linarith
    linarith
  have hsum_nn : 0 ≤ |E - 2| + η := add_nonneg (abs_nonneg _) hη.le
  have hsq : ‖semicircleStabilityDenom 0 1 z‖ ^ 2 ≤ (3 * Real.sqrt (|E - 2| + η)) ^ 2 := by
    rw [norm_stabilityDenom_sq_eq hz]
    calc ‖z - 2‖ * ‖z + 2‖
        ≤ (|E - 2| + η) * 9 := mul_le_mul h1 h2 (norm_nonneg _) hsum_nn
      _ = (3 * Real.sqrt (|E - 2| + η)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hsum_nn]; ring
  nlinarith [sq_nonneg (‖semicircleStabilityDenom 0 1 z‖ - 3 * Real.sqrt (|E - 2| + η)),
    norm_nonneg (semicircleStabilityDenom 0 1 z), Real.sqrt_nonneg (|E - 2| + η)]

/-- Edge-window imaginary-part bound `Im m_sc(E + i η) ≤ 2 * √(|E - 2| + η)` for
`|E - 2| ≤ 1`, `0 < η ≤ 1`. -/
theorem im_semicircle_le_two_sqrt_edge {E η : ℝ} (hE : |E - 2| ≤ 1) (hη : 0 < η)
    (hη1 : η ≤ 1) :
    (resolventTransform (semicircleReal 0 1) ((E : ℂ) + Complex.I * (η : ℂ))).im ≤
      2 * Real.sqrt (|E - 2| + η) := by
  have hz : 0 < ((E : ℂ) + Complex.I * (η : ℂ)).im := by simp [hη]
  have h1 := im_resolventTransform_semicircleReal_le_half_stabilityDenom (a := 0) hz
  have h2 := norm_stabilityDenom_le_three_sqrt_edge hE hη hη1
  linarith [Real.sqrt_nonneg (|E - 2| + η)]

/-- Edge-window proximity bound `‖m_sc(E + i η) + 1‖ ≤ 2 * √(|E - 2| + η)` for
`|E - 2| ≤ 1`, `0 < η`, `|E - 2| + η ≤ 1`. -/
theorem norm_semicircle_add_one_le_two_sqrt_edge {E η : ℝ} (hE : |E - 2| ≤ 1) (hη : 0 < η)
    (hsum : |E - 2| + η ≤ 1) :
    ‖resolventTransform (semicircleReal 0 1) ((E : ℂ) + Complex.I * (η : ℂ)) + 1‖ ≤
      2 * Real.sqrt (|E - 2| + η) := by
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  set m := resolventTransform (semicircleReal 0 1) z
  have hη1 : η ≤ 1 := by linarith [abs_nonneg (E - 2)]
  have hsum_nn : 0 ≤ |E - 2| + η := add_nonneg (abs_nonneg _) hη.le
  have h2m : 2 * (m + 1) = semicircleStabilityDenom 0 1 z - (z - 2) := by
    rw [semicircleStabilityDenom_def]
    simp only [NNReal.coe_one, ofReal_one, mul_one, ofReal_zero, sub_zero, m]
    ring
  have hβ := norm_stabilityDenom_le_three_sqrt_edge hE hη hη1
  have hz2 : ‖z - 2‖ ≤ Real.sqrt (|E - 2| + η) := by
    refine (norm_sub_two_le_abs_add hη.le).trans ?_
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hnorm : 2 * ‖m + 1‖ ≤ 4 * Real.sqrt (|E - 2| + η) := by
    have hmul : 2 * ‖m + 1‖ = ‖2 * (m + 1)‖ := by rw [norm_mul]; norm_num
    rw [hmul, h2m]
    exact (norm_sub_le _ _).trans (by linarith)
  linarith

end SemicircleEdgeBounds

/-! ### Part 2: Deterministic Resolvent Extraction from `entryResidual` -/
section ResolventExtraction

variable {N : ℕ}

/-- Lower bound `1 / 2 ≤ ‖z + normTrace A z‖` under `‖m_N - m_sc‖ ≤ 1 / 2`. -/
theorem norm_add_normTrace_ge_half_of_sub_semicircle {A : Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hz : 0 < z.im)
    (hm : ‖normTrace A z - resolventTransform (semicircleReal 0 1) z‖ ≤ 1 / 2) :
    1 / 2 ≤ ‖z + normTrace A z‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have h1 : 1 ≤ ‖z + m‖ := one_le_norm_add_resolventTransform_semicircleReal hz
  have htri := norm_sub_norm_le (z + m) (z + normTrace A z)
  rw [show (z + m) - (z + normTrace A z) = -(normTrace A z - m) by ring, norm_neg] at htri
  linarith

/-- Upper bound `‖z + normTrace A z‖ ≤ ‖z‖ + 2` under `‖m_N - m_sc‖ ≤ 1 / 2`. -/
theorem norm_add_normTrace_le_norm_add_two {A : Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hz : 0 < z.im)
    (hm : ‖normTrace A z - resolventTransform (semicircleReal 0 1) z‖ ≤ 1 / 2) :
    ‖z + normTrace A z‖ ≤ ‖z‖ + 2 := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hm1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_le_one hz
  have hmN : ‖normTrace A z‖ ≤ 2 := by
    have htri : ‖normTrace A z‖ ≤ ‖normTrace A z - m‖ + ‖m‖ := by
      simpa only [sub_add_cancel] using norm_add_le (normTrace A z - m) m
    linarith
  exact (norm_add_le z (normTrace A z)).trans (by linarith)

/-- Off-diagonal resolvent extraction `‖G(z)_{ab}‖ ≤ 2 * ‖R_{ab}‖` (`a ≠ b`)
under `‖normTrace A z - m_sc(z)‖ ≤ 1 / 2`. -/
theorem norm_resolvent_offDiag_le_two_mul_entryResidual {A : Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hz : 0 < z.im)
    (hm : ‖normTrace A z - resolventTransform (semicircleReal 0 1) z‖ ≤ 1 / 2)
    {a b : Fin N} (hab : a ≠ b) :
    ‖(A - z • 1)⁻¹ a b‖ ≤ 2 * ‖entryResidual A z a b‖ := by
  have hge := norm_add_normTrace_ge_half_of_sub_semicircle hz hm
  have hres : entryResidual A z a b = (z + normTrace A z) * (A - z • 1)⁻¹ a b := by
    rw [entryResidual_def, Matrix.one_apply_ne hab, add_zero]
  have hnorm : ‖entryResidual A z a b‖ =
      ‖z + normTrace A z‖ * ‖(A - z • 1)⁻¹ a b‖ := by
    rw [hres, norm_mul]
  have hmul : (1 / 2 : ℝ) * ‖(A - z • 1)⁻¹ a b‖ ≤
      ‖z + normTrace A z‖ * ‖(A - z • 1)⁻¹ a b‖ :=
    mul_le_mul_of_nonneg_right hge (norm_nonneg _)
  linarith

/-- Diagonal extraction `‖G(z)_{aa} - m_sc(z)‖ ≤ 2 * ‖R_{aa}‖ + 2 * ‖m_N - m_sc‖`. -/
theorem norm_resolvent_diag_sub_semicircle_le {A : Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hz : 0 < z.im)
    (hm : ‖normTrace A z - resolventTransform (semicircleReal 0 1) z‖ ≤ 1 / 2)
    (a : Fin N) :
    ‖(A - z • 1)⁻¹ a a - resolventTransform (semicircleReal 0 1) z‖ ≤
      2 * ‖entryResidual A z a a‖ +
        2 * ‖normTrace A z - resolventTransform (semicircleReal 0 1) z‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have hge := norm_add_normTrace_ge_half_of_sub_semicircle hz hm
  have hq := semicircle_quad_eq hz
  have hid : (z + normTrace A z) * ((A - z • 1)⁻¹ a a - m) =
      entryResidual A z a a - (normTrace A z - m) * m := by
    rw [entryResidual_def, Matrix.one_apply_eq]
    linear_combination -hq
  have hle : ‖(z + normTrace A z) * ((A - z • 1)⁻¹ a a - m)‖ ≤
      ‖entryResidual A z a a‖ + ‖normTrace A z - m‖ := by
    rw [hid]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have hm1 := norm_resolventTransform_semicircleReal_le_one hz
    have hmul : ‖normTrace A z - m‖ * ‖m‖ ≤ ‖normTrace A z - m‖ :=
      mul_le_of_le_one_right (norm_nonneg _) hm1
    linarith
  rw [norm_mul] at hle
  have hmul : (1 / 2 : ℝ) * ‖(A - z • 1)⁻¹ a a - m‖ ≤
      ‖z + normTrace A z‖ * ‖(A - z • 1)⁻¹ a a - m‖ :=
    mul_le_mul_of_nonneg_right hge (norm_nonneg _)
  linarith

/-- Uniform entrywise resolvent bound `‖G(z)_{ab}‖ ≤ 3` when `‖m_N - m_sc‖ ≤ 1 / 2` and
`‖entryResidual A z a b‖ ≤ 1 / 2`. -/
theorem norm_resolvent_apply_le_three_of_entryResidual {A : Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hz : 0 < z.im)
    (hm : ‖normTrace A z - resolventTransform (semicircleReal 0 1) z‖ ≤ 1 / 2)
    {a b : Fin N} (hR : ‖entryResidual A z a b‖ ≤ 1 / 2) :
    ‖(A - z • 1)⁻¹ a b‖ ≤ 3 := by
  by_cases hab : a = b
  · subst hab
    set m := resolventTransform (semicircleReal 0 1) z
    have hdiag := norm_resolvent_diag_sub_semicircle_le hz hm a
    have hm1 := norm_resolventTransform_semicircleReal_le_one hz
    have htri : ‖(A - z • 1)⁻¹ a a‖ ≤ ‖(A - z • 1)⁻¹ a a - m‖ + ‖m‖ := by
      simpa only [sub_add_cancel] using norm_add_le ((A - z • 1)⁻¹ a a - m) m
    linarith
  · linarith [norm_resolvent_offDiag_le_two_mul_entryResidual hz hm hab]

/-- Diagonal imaginary-part bound from `entryResidual` and `‖m_N - m_sc‖ ≤ 1 / 2`. -/
theorem im_resolvent_diag_le_of_entryResidual {A : Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hz : 0 < z.im)
    (hm : ‖normTrace A z - resolventTransform (semicircleReal 0 1) z‖ ≤ 1 / 2)
    (a : Fin N) :
    ((A - z • 1)⁻¹ a a).im ≤
      (resolventTransform (semicircleReal 0 1) z).im +
        2 * ‖entryResidual A z a a‖ +
        2 * ‖normTrace A z - resolventTransform (semicircleReal 0 1) z‖ := by
  set m := resolventTransform (semicircleReal 0 1) z
  have him : ((A - z • 1)⁻¹ a a - m).im ≤ ‖(A - z • 1)⁻¹ a a - m‖ :=
    (le_abs_self _).trans (Complex.abs_im_le_norm _)
  rw [Complex.sub_im] at him
  linarith [norm_resolvent_diag_sub_semicircle_le hz hm a]

/-- Large-`η` initialization (`10 ≤ z.im`): deterministic bounds on `‖m_N - m_sc‖`, entrywise
resolvent norms, and diagonal imaginary parts. -/
theorem resolvent_bounds_of_ten_le_im {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {z : ℂ} (hz : 10 ≤ z.im) :
    ‖normTrace A z - resolventTransform (semicircleReal 0 1) z‖ ≤ 1 / 5 ∧
      (∀ u v, ‖(A - z • 1)⁻¹ u v‖ ≤ 1 / 10) ∧
      (∀ u, ((A - z • 1)⁻¹ u u).im ≤ 1 / 10) := by
  have hz_pos : 0 < z.im := by linarith
  have hinv : z.im⁻¹ ≤ 1 / 10 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hz
  have hentry (u v : Fin N) : ‖(A - z • 1)⁻¹ u v‖ ≤ 1 / 10 :=
    (norm_resolvent_apply_le_inv_im hA hz_pos u v).trans hinv
  have hdiag (u : Fin N) : ((A - z • 1)⁻¹ u u).im ≤ 1 / 10 :=
    ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hentry u u)
  have hmN : ‖normTrace A z‖ ≤ 1 / 10 :=
    (norm_normTrace_le_inv_im hA hz_pos).trans hinv
  set m := resolventTransform (semicircleReal 0 1) z
  have hm_im : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz_pos
  have hzm_ge : 10 ≤ ‖z + m‖ := by
    have h := (le_abs_self (z + m).im).trans (Complex.abs_im_le_norm (z + m))
    rw [Complex.add_im] at h; linarith
  have hm_le : ‖m‖ ≤ 1 / 10 := by
    have hq := semicircle_quad_eq hz_pos
    have hmul : ‖m‖ * ‖z + m‖ = 1 := by
      have h1 : m * (z + m) = -1 := by linear_combination hq
      simpa [norm_mul] using congrArg norm h1
    nlinarith [norm_nonneg m]
  refine ⟨(norm_sub_le _ _).trans (by linarith), hentry, hdiag⟩

end ResolventExtraction

/-! ### Part 3: Markov, Finite Union Bound, and Sqrt Fixed-Point Iteration -/
section ProbabilisticAndIterationHelpers

/-- Order-`2p` Markov tail bound in terms of `P.real`. -/
theorem measureReal_norm_ge_le_of_integral_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℂ} {p : ℕ} {t : ℝ} (ht : 0 < t)
    (hint : Integrable (fun ω ↦ ‖f ω‖ ^ (2 * p)) P) :
    P.real {ω | t ≤ ‖f ω‖} ≤ t⁻¹ ^ (2 * p) * ∫ ω, ‖f ω‖ ^ (2 * p) ∂P := by
  have hsub : {ω | t ≤ ‖f ω‖} ⊆ {ω | t ^ (2 * p) ≤ ‖f ω‖ ^ (2 * p)} :=
    fun ω hω ↦ pow_le_pow_left₀ ht.le hω (2 * p)
  have hmono : P.real {ω | t ≤ ‖f ω‖} ≤
      P.real {ω | t ^ (2 * p) ≤ ‖f ω‖ ^ (2 * p)} :=
    measureReal_mono hsub
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun ω ↦ pow_nonneg (norm_nonneg (f ω)) (2 * p)) hint (t ^ (2 * p))
  have htpow : 0 < t ^ (2 * p) := pow_pos ht (2 * p)
  calc P.real {ω | t ≤ ‖f ω‖}
      ≤ P.real {ω | t ^ (2 * p) ≤ ‖f ω‖ ^ (2 * p)} := hmono
    _ = t⁻¹ ^ (2 * p) * (t ^ (2 * p) * P.real {ω | t ^ (2 * p) ≤ ‖f ω‖ ^ (2 * p)}) := by
        rw [inv_pow]; field_simp [htpow.ne']
    _ ≤ t⁻¹ ^ (2 * p) * ∫ ω, ‖f ω‖ ^ (2 * p) ∂P :=
        mul_le_mul_of_nonneg_left hmarkov (by positivity)

/-- Finite union bound for `P.real` over a `Finset`. -/
theorem measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (s : Finset ι) (S : ι → Set Ω) :
    P.real (⋃ i ∈ s, S i) ≤ ∑ i ∈ s, P.real (S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

/-- Square-root fixed-point iteration bound: if `u 0 ≤ K * T` (`4 ≤ T`) and
`u (m + 1) ≤ a + b * √(u m)` with `a ≤ K`, `b ^ 2 ≤ K`, then
`u r ≤ 4 * K * (T / 4) ^ ((1 / 2) ^ r)` for all `r : ℕ`. -/
theorem iter_sqrt_fixedPoint_le {u : ℕ → ℝ} {a b K T : ℝ} (hK : 0 < K) (ha : a ≤ K)
    (hb : 0 ≤ b) (hbK : b ^ 2 ≤ K) (hT : 4 ≤ T)
    (hu_nn : ∀ m, 0 ≤ u m) (hu0 : u 0 ≤ K * T)
    (hstep : ∀ m, u (m + 1) ≤ a + b * Real.sqrt (u m)) (r : ℕ) :
    u r ≤ 4 * K * (T / 4) ^ ((1 / 2 : ℝ) ^ r) := by
  have hT4 : 1 ≤ T / 4 := by linarith
  have hb_le : b ≤ Real.sqrt K := Real.le_sqrt_of_sq_le hbK
  induction r with
  | zero =>
    simp only [pow_zero, Real.rpow_one]
    linarith [hu_nn 0]
  | succ r ih =>
    set q : ℝ := (T / 4) ^ ((1 / 2 : ℝ) ^ (r + 1))
    have hq1 : 1 ≤ q := Real.one_le_rpow hT4 (by positivity)
    have hq_sq : q ^ 2 = (T / 4) ^ ((1 / 2 : ℝ) ^ r) := by
      dsimp only [q]
      rw [← Real.rpow_natCast ((T / 4) ^ ((1 / 2 : ℝ) ^ (r + 1))) 2,
        ← Real.rpow_mul (by linarith)]
      congr 1; push_cast; ring
    have hur : u r ≤ 4 * K * q ^ 2 := hq_sq.symm ▸ ih
    have hsqrt : Real.sqrt (u r) ≤ 2 * Real.sqrt K * q := by
      have hsq : Real.sqrt (u r) ^ 2 ≤ (2 * Real.sqrt K * q) ^ 2 := by
        rw [Real.sq_sqrt (hu_nn r)]
        calc u r ≤ 4 * K * q ^ 2 := hur
          _ = 4 * Real.sqrt K ^ 2 * q ^ 2 := by rw [Real.sq_sqrt hK.le]
          _ = (2 * Real.sqrt K * q) ^ 2 := by ring
      have hpos : 0 ≤ 2 * Real.sqrt K * q := by positivity
      nlinarith [Real.sqrt_nonneg (u r)]
    have hmul : b * Real.sqrt (u r) ≤ 2 * K * q := by
      calc b * Real.sqrt (u r)
          ≤ Real.sqrt K * (2 * Real.sqrt K * q) :=
            mul_le_mul hb_le hsqrt (Real.sqrt_nonneg _) (hb.trans hb_le)
        _ = 2 * (Real.sqrt K ^ 2) * q := by ring
        _ = 2 * K * q := by rw [Real.sq_sqrt hK.le]
    have hstep_r := hstep r
    nlinarith

end ProbabilisticAndIterationHelpers

/-! ### Part 4: Deterministic `η`-Drop Bridges to Edge Resolvent & `EdgeSandwichGoodEvent` -/
section EtaDropBridges

private lemma im_resolvent_diag_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {z : ℂ} (hz : 0 < z.im) (u : Fin N) :
    0 ≤ ((A - z • 1)⁻¹ u u).im := by
  have h := sum_norm_sq_resolvent_apply_col_eq hA hz u
  have hsum_nn : 0 ≤ ∑ j : Fin N, ‖(A - z • 1)⁻¹ j u‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [h, div_nonneg_iff] at hsum_nn
  rcases hsum_nn with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1
  · linarith

/-- Deterministic `η`-drop bridge to edge resolvent bounds at `E + i η` from upper-level
bounds at `E + i η₀` (`0 < η ≤ η₀`). -/
theorem edge_resolvent_bounds_of_upper_eta {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {E η₀ η d₀ d₁ I₀ : ℝ} (hη : 0 < η) (hle : η ≤ η₀)
    (hdiag : ∀ u, ‖(A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹ u u -
      resolventTransform (semicircleReal 0 1) ((E : ℂ) + Complex.I * (η₀ : ℂ))‖ ≤ d₀)
    (hoff : ∀ u v, u ≠ v →
      ‖(A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹ u v‖ ≤ d₀)
    (hmsc : ‖resolventTransform (semicircleReal 0 1)
      ((E : ℂ) + Complex.I * (η₀ : ℂ)) + 1‖ ≤ d₁)
    (hI₀ : ∀ u, ((A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹ u u).im ≤ I₀) :
    (∀ u, ‖(A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ u u + 1‖ ≤
        d₀ + d₁ + (η₀ / η) * I₀) ∧
      (∀ u v, u ≠ v → ‖(A - ((E : ℂ) + Complex.I * (η : ℂ)) • 1)⁻¹ u v‖ ≤
        d₀ + (η₀ / η) * I₀) := by
  have hη₀ : 0 < η₀ := hη.trans_le hle
  set z₀ : ℂ := (E : ℂ) + Complex.I * (η₀ : ℂ)
  set z : ℂ := (E : ℂ) + Complex.I * (η : ℂ)
  have hz₀ : 0 < z₀.im := by simp [z₀, hη₀]
  have hstep (u v : Fin N) :
      ‖(A - z • 1)⁻¹ u v - (A - z₀ • 1)⁻¹ u v‖ ≤ (η₀ / η) * I₀ := by
    have hu_nn : 0 ≤ ((A - z₀ • 1)⁻¹ u u).im := im_resolvent_diag_nonneg hA hz₀ u
    have hv_nn : 0 ≤ ((A - z₀ • 1)⁻¹ v v).im := im_resolvent_diag_nonneg hA hz₀ v
    have hI₀_nn : 0 ≤ I₀ := hu_nn.trans (hI₀ u)
    have hdiff := norm_resolvent_apply_sub_mono_im hA (E := E) hη hle u v
    have hsqrt :
        Real.sqrt (((A - z₀ • 1)⁻¹ u u).im * ((A - z₀ • 1)⁻¹ v v).im) ≤ I₀ :=
      (Real.sqrt_le_sqrt (mul_le_mul (hI₀ u) (hI₀ v) hv_nn hI₀_nn)).trans_eq
        (Real.sqrt_mul_self hI₀_nn)
    exact hdiff.trans <|
      (mul_le_mul_of_nonneg_left hsqrt (div_nonneg (sub_nonneg.mpr hle) hη.le)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hη.le) hI₀_nn)
  refine ⟨fun u ↦ ?_, fun u v huv ↦ ?_⟩
  · set m₀ := resolventTransform (semicircleReal 0 1) z₀
    have heq : (A - z • 1)⁻¹ u u + 1 =
        ((A - z • 1)⁻¹ u u - (A - z₀ • 1)⁻¹ u u) +
          ((A - z₀ • 1)⁻¹ u u - m₀) + (m₀ + 1) := by
      ring
    rw [heq]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    linarith [hstep u u, hdiag u]
  · have heq : (A - z • 1)⁻¹ u v =
        ((A - z • 1)⁻¹ u v - (A - z₀ • 1)⁻¹ u v) + (A - z₀ • 1)⁻¹ u v := by ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    linarith [hstep u v, hoff u v huv]

/-- Deterministic `η`-drop bridge establishing `EdgeSandwichGoodEvent` from upper-level
`normTrace` imaginary-part bounds at `E₁ r + i η₀` and `E₂ + i η₀` (`0 < l ≤ η₀`). -/
theorem edgeSandwichGoodEvent_of_upper_eta {N k : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {E₁ : Fin k → ℝ}
    {E₂ η l η₀ I₀ : ℝ} (hη : 0 < η) (hl : 0 < l)
    (hle : l ≤ η₀) (_hI₀ : 0 ≤ I₀)
    (hlam : hA.eigenvalues₀ ⟨0, by simp; omega⟩ ≤ E₂ - l)
    (hIm1 : ∀ r : Fin k, (normTrace A ((E₁ r : ℂ) + Complex.I * (η₀ : ℂ))).im ≤ I₀)
    (hIm2 : (normTrace A ((E₂ : ℂ) + Complex.I * (η₀ : ℂ))).im ≤ I₀)
    (htail : ∀ r : Fin k,
      (4 * η * (E₂ - E₁ r) * (N : ℝ) * η₀ * I₀) / (Real.pi * l ^ 2) ≤ 1 / 4) :
    EdgeSandwichGoodEvent A hA hN E₁ E₂ η l := by
  have hη₀ : 0 < η₀ := hl.trans_le hle
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htr_im (E : ℝ)
      (hE_im : (normTrace A ((E : ℂ) + Complex.I * (η₀ : ℂ))).im ≤ I₀) :
      0 ≤ ((A - ((E : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹.trace).im ∧
      ((A - ((E : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹.trace).im ≤
        (η₀ / l) * (N : ℝ) * I₀ := by
    have hzl : 0 < ((E : ℂ) + Complex.I * (l : ℂ)).im := by simp [hl]
    have hsum_l : ((A - ((E : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹.trace).im =
        ∑ u : Fin N, ((A - ((E : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹ u u).im := by
      rw [Matrix.trace, Complex.im_sum]; rfl
    have hsum_0 : ((A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹.trace).im =
        (N : ℝ) * (normTrace A ((E : ℂ) + Complex.I * (η₀ : ℂ))).im := by
      have hnt : (normTrace A ((E : ℂ) + Complex.I * (η₀ : ℂ))).im =
          (N : ℝ)⁻¹ * ((A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹.trace).im := by
        rw [normTrace_def, show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by simp,
          Complex.im_ofReal_mul]
      rw [hnt]; field_simp [hNpos.ne']
    refine ⟨?_, ?_⟩
    · rw [hsum_l]
      exact Finset.sum_nonneg fun u _ ↦ im_resolvent_diag_nonneg hA hzl u
    · calc ((A - ((E : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹.trace).im
          = ∑ u : Fin N, ((A - ((E : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹ u u).im := hsum_l
        _ ≤ ∑ u : Fin N, (η₀ / l) *
              ((A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹ u u).im :=
            Finset.sum_le_sum fun u _ ↦ im_resolvent_diag_mono_im hA (E := E) hl hle u
        _ = (η₀ / l) * ((A - ((E : ℂ) + Complex.I * (η₀ : ℂ)) • 1)⁻¹.trace).im := by
            rw [← Finset.mul_sum, Matrix.trace, Complex.im_sum]; rfl
        _ = (η₀ / l) *
              ((N : ℝ) * (normTrace A ((E : ℂ) + Complex.I * (η₀ : ℂ))).im) := by
            rw [hsum_0]
        _ ≤ (η₀ / l) * ((N : ℝ) * I₀) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_im hNpos.le)
              (div_nonneg hη₀.le hl.le)
        _ = (η₀ / l) * (N : ℝ) * I₀ := by ring
  refine And.intro hlam fun r ↦ ?_
  obtain ⟨h1_nn, h1_le⟩ := htr_im (E₁ r) (hIm1 r)
  obtain ⟨h2_nn, h2_le⟩ := htr_im E₂ hIm2
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases hdiff : 0 ≤ E₂ - E₁ r
  · calc (2 * η * (E₂ - E₁ r) / (Real.pi * l)) *
          (((A - ((E₁ r : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹.trace).im +
            ((A - ((E₂ : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹.trace).im)
        ≤ (2 * η * (E₂ - E₁ r) / (Real.pi * l)) * (2 * ((η₀ / l) * (N : ℝ) * I₀)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (4 * η * (E₂ - E₁ r) * (N : ℝ) * η₀ * I₀) / (Real.pi * l ^ 2) := by
          field_simp [hpi.ne', hl.ne']; ring
      _ ≤ 1 / 4 := htail r
  · have hneg : 2 * η * (E₂ - E₁ r) / (Real.pi * l) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    have hprod : (2 * η * (E₂ - E₁ r) / (Real.pi * l)) *
        (((A - ((E₁ r : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹.trace).im +
          ((A - ((E₂ : ℂ) + Complex.I * (l : ℂ)) • 1)⁻¹.trace).im) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (add_nonneg h1_nn h2_nn)
    linarith

end EtaDropBridges

end ProbabilityTheory
