module

public import PaperLib.Algebra.ContinuedFractions.Hurwitz.Convergent
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.Jacobian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Complex.Determinant

/-!
# Möbius Inverse Branches and Jacobian Distortion for Hurwitz Continued Fractions

Holomorphic inverse branches, partial-fraction decomposition, complex derivatives, real Jacobian
determinants, diameter estimates, exact change-of-variables formulas, and uniform planar Lebesgue
area distortion for Hurwitz complex continued fractions (`HurwitzContFract`).

1. **Inverse branch map (`invBranch`)**: Möbius transformation
   $t_{\mathbf{a}, n}(z) = (p_{n-1} z + p_n) / (q_{n-1} z + q_n)$ built from the prefix continuants
   in `HurwitzContFract`, with base cases `invBranch_zero`, `invBranch_one`, step composition
   `invBranch_snoc`, and bridge `invBranch_rem_eq_self` back to `HurwitzContFract.rem`.
2. **Denominator bounds and injectivity**: non-vanishing on the closed unit disk whenever
   $\|q_{n-1}\| < \|q_n\|$, two-sided denominator bounds on `‖z‖ ≤ 1 / √2` (covering
   `closure square` and `square`), repaired partial-fraction decomposition
   `invBranch_eq_prev_div_add`, difference identity `invBranch_sub_invBranch`, injectivity,
   bi-Lipschitz estimates, and diameter bound `diam_invBranch_image_le`.
3. **Complex derivative and real Jacobian**: `hasDerivAt_invBranch`, `deriv_invBranch`, real
   Fréchet derivative `hasFDerivAt_invBranch_real`, and real Jacobian determinant
   `det_fderiv_invBranch_real` via `ContinuousLinearMap.det_restrictScalars_smulRight_one`
   (`TauCeti.Analysis.Complex.Determinant`).
4. **Distortion constants and change of variables**: explicit constants `distortionLowerConst`
   ($\alpha_- = (1 + 1/\sqrt{2})^{-4} = (2 - \sqrt{2})^4 = 68 - 48\sqrt{2} > 1/16$) and
   `distortionUpperConst` ($\alpha_+ = (1 - 1/\sqrt{2})^{-4} = (2 + \sqrt{2})^4 = 68 + 48\sqrt{2}$),
   image measurability, exact `lintegral`, `volume`, and Bochner `integral` change-of-variable
   formulas via `Mathlib.MeasureTheory.Function.Jacobian`, and two-sided area distortion in both
   `ℝ≥0∞` (`volume`) and `ℝ` (`volume.real`).
5. **Concrete witnesses and sign checks**: explicit checks at `a = ![3]`,
   `a = ![3, -2]`, and `a = ![]` verifying the exact signs.

## Main declarations

- `HurwitzContFract.invBranch`, `HurwitzContFract.invBranch_zero`,
  `HurwitzContFract.invBranch_one`, `HurwitzContFract.invBranch_snoc`,
  `HurwitzContFract.invBranch_rem_eq_self`.
- `HurwitzContFract.prefixDen_ne_zero_of_norm_lt`,
  `HurwitzContFract.denom_ne_zero_of_norm_le_one`,
  `HurwitzContFract.denom_ne_zero_of_norm_lt_one`,
  `HurwitzContFract.one_sub_inv_sqrt_two_mul_le_norm_denom`,
  `HurwitzContFract.norm_denom_le_one_add_inv_sqrt_two_mul`,
  `HurwitzContFract.norm_denom_lt_two_mul`.
- `HurwitzContFract.invBranch_eq_prev_div_add`, `HurwitzContFract.invBranch_sub_invBranch`,
  `HurwitzContFract.injOn_invBranch_ball`, `HurwitzContFract.injOn_invBranch_square`,
  `HurwitzContFract.lipschitz_invBranch_diff`, `HurwitzContFract.diam_invBranch_image_le`.
- `HurwitzContFract.hasDerivAt_invBranch`, `HurwitzContFract.deriv_invBranch`,
  `HurwitzContFract.hasFDerivAt_invBranch_real`, `HurwitzContFract.det_fderiv_invBranch_real`,
  `HurwitzContFract.det_fderiv_invBranch_real_zpow`.
- `HurwitzContFract.distortionLowerConst`, `HurwitzContFract.distortionUpperConst`,
  `HurwitzContFract.distortionLowerConst_pos`, `HurwitzContFract.distortionUpperConst_pos`,
  `HurwitzContFract.measurableSet_image_invBranch`, `HurwitzContFract.lintegral_image_invBranch`,
  `HurwitzContFract.volume_image_invBranch`, `HurwitzContFract.integral_image_invBranch`,
  `HurwitzContFract.distortionLowerConst_mul_volume_le_volume_image_invBranch`,
  `HurwitzContFract.volume_image_invBranch_le_distortionUpperConst_mul_volume`,
  `HurwitzContFract.distortionLowerConst_mul_volume_real_le_volume_real_image_invBranch`,
  `HurwitzContFract.volume_real_image_invBranch_le_distortionUpperConst_mul_volume_real`.
- `HurwitzContFract.invBranch_one_three_zero`, `HurwitzContFract.deriv_invBranch_one_three_zero`,
  `HurwitzContFract.erratum_partial_fraction_sign_witness`,
  `HurwitzContFract.erratum_deriv_sign_witness`.
-/

@[expose] public section

namespace HurwitzContFract

open Complex MeasureTheory Set
open scoped ENNReal

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_two_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)

private lemma inv_sqrt_two_lt_one : 1 / Real.sqrt 2 < 1 :=
  (div_lt_one sqrt_two_pos).mpr one_lt_sqrt_two

private lemma one_sub_inv_sqrt_two_pos : 0 < 1 - 1 / Real.sqrt 2 := sub_pos.mpr inv_sqrt_two_lt_one

private lemma one_add_inv_sqrt_two_pos : 0 < 1 + 1 / Real.sqrt 2 := by positivity

private lemma one_add_inv_sqrt_two_lt_two : 1 + 1 / Real.sqrt 2 < 2 := by
  linarith [inv_sqrt_two_lt_one]

private lemma inv_one_add_inv_sqrt_two : (1 + 1 / Real.sqrt 2)⁻¹ = 2 - Real.sqrt 2 := by
  refine inv_eq_of_mul_eq_one_right ?_
  field_simp [sqrt_two_pos.ne']; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma inv_one_sub_inv_sqrt_two : (1 - 1 / Real.sqrt 2)⁻¹ = 2 + Real.sqrt 2 := by
  refine inv_eq_of_mul_eq_one_right ?_
  field_simp [sqrt_two_pos.ne']; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma cassini_toComplex (n : ℕ) (a : Fin n → GaussianInt) :
    (prefixDen n a : ℂ) * (prefixPrevNum n a : ℂ) -
      (prefixPrevDen n a : ℂ) * (prefixNum n a : ℂ) = (-1 : ℂ) ^ n := by
  simpa [map_sub, map_mul, map_pow, map_neg, map_one] using
    congrArg GaussianInt.toComplex (prefixDen_mul_prefixPrevNum_sub n a)

/-! ### Norm and disk inclusions for `square` and `closure square` -/

/-- Every point of `closure square` satisfies `‖z‖ ≤ 1 / √2`. -/
theorem norm_le_inv_sqrt_two_of_mem_closure_square {z : ℂ} (hz : z ∈ closure square) :
    ‖z‖ ≤ 1 / Real.sqrt 2 := by
  rw [closure_square, Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hz
  have hre : z.re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hz.1.1], hz.1.2⟩) 2
  have him : z.im ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hz.2.1], hz.2.2⟩) 2
  have hsq : ‖z‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    linarith [sq z.re, sq z.im]
  nlinarith [norm_nonneg z, div_nonneg zero_le_one (Real.sqrt_nonneg 2)]

/-- Every point of `closure square` has norm strictly less than `1`. -/
theorem norm_lt_one_of_mem_closure_square {z : ℂ} (hz : z ∈ closure square) : ‖z‖ < 1 :=
  (norm_le_inv_sqrt_two_of_mem_closure_square hz).trans_lt inv_sqrt_two_lt_one

/-- `closure square` is contained in the open unit disk `Metric.ball 0 1`. -/
theorem closure_square_subset_ball : closure square ⊆ Metric.ball (0 : ℂ) 1 := fun _ hz ↦ by
  rw [Metric.mem_ball, dist_zero_right]; exact norm_lt_one_of_mem_closure_square hz

/-- `square` is contained in the open unit disk `Metric.ball 0 1`. -/
theorem square_subset_ball : square ⊆ Metric.ball (0 : ℂ) 1 :=
  subset_closure.trans closure_square_subset_ball

/-! ### Inverse branch Möbius map and algebraic identities -/

/-- The Möbius inverse branch map $t_{\mathbf{a}, n}(z) = (p_{n-1} z + p_n) / (q_{n-1} z + q_n)$
associated to a finite prefix of Hurwitz continued-fraction digits `a : Fin n → GaussianInt`. -/
noncomputable def invBranch (n : ℕ) (a : Fin n → GaussianInt) (z : ℂ) : ℂ :=
  ((prefixPrevNum n a : ℂ) * z + (prefixNum n a : ℂ)) /
    ((prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ))

theorem invBranch_def (n : ℕ) (a : Fin n → GaussianInt) (z : ℂ) :
    invBranch n a z =
      ((prefixPrevNum n a : ℂ) * z + (prefixNum n a : ℂ)) /
        ((prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)) := rfl

@[simp, grind =] theorem invBranch_zero (a : Fin 0 → GaussianInt) (z : ℂ) :
    invBranch 0 a z = z := by
  rw [invBranch_def, prefixPrevNum_zero, prefixNum_zero, prefixPrevDen_zero, prefixDen_zero]
  simp [GaussianInt.toComplex_zero, GaussianInt.toComplex_one]

/-- Single-digit inverse branch evaluation `invBranch 1 a z = (z + a 0)⁻¹`. -/
theorem invBranch_one_apply (a : Fin 1 → GaussianInt) (z : ℂ) :
    invBranch 1 a z = (z + (a 0 : ℂ))⁻¹ := by
  rw [invBranch_def, prefixPrevNum_one, prefixNum_one, prefixPrevDen_one, prefixDen_one]
  simp [GaussianInt.toComplex_zero, GaussianInt.toComplex_one]

@[simp, grind =] theorem invBranch_one (b : GaussianInt) (z : ℂ) :
    invBranch 1 ![b] z = (z + (b : ℂ))⁻¹ := by simpa using invBranch_one_apply ![b] z

/-- Evaluating `invBranch n a` at `0` recovers the convergent ratio `pₙ(a) / qₙ(a)`. -/
theorem invBranch_apply_zero (n : ℕ) (a : Fin n → GaussianInt) :
    invBranch n a 0 = (prefixNum n a : ℂ) / (prefixDen n a : ℂ) := by
  rw [invBranch_def, mul_zero, zero_add, mul_zero, zero_add]

/-- Composition recurrence for appending a digit `b`: whenever `z + b ≠ 0`,
`invBranch (n + 1) (Fin.snoc a b) z = invBranch n a (z + b)⁻¹`. -/
theorem invBranch_snoc {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) {z : ℂ}
    (hz : z + (b : ℂ) ≠ 0) :
    invBranch (n + 1) (Fin.snoc a b) z = invBranch n a ((z + (b : ℂ))⁻¹) := by
  rw [invBranch_def, invBranch_def, prefixPrevNum_snoc, prefixNum_snoc, prefixPrevDen_snoc,
    prefixDen_snoc, GaussianInt.toComplex_add, GaussianInt.toComplex_mul,
    GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
  have hnum : (prefixNum n a : ℂ) * z + ((b : ℂ) * (prefixNum n a : ℂ) + (prefixPrevNum n a : ℂ)) =
      (z + (b : ℂ)) * ((prefixPrevNum n a : ℂ) * (z + (b : ℂ))⁻¹ + (prefixNum n a : ℂ)) := by
    field_simp [hz]; ring
  have hden : (prefixDen n a : ℂ) * z + ((b : ℂ) * (prefixDen n a : ℂ) + (prefixPrevDen n a : ℂ)) =
      (z + (b : ℂ)) * ((prefixPrevDen n a : ℂ) * (z + (b : ℂ))⁻¹ + (prefixDen n a : ℂ)) := by
    field_simp [hz]; ring
  rw [hnum, hden, mul_div_mul_left _ _ hz]

/-- Reconstruction bridge: for `z ∈ square` with `∀ k < n, rem z k ≠ 0`, applying `invBranch n`
of the positive-index digits of `z` to `rem z n` recovers `z`. -/
theorem invBranch_rem_eq_self {z : ℂ} (hz : z ∈ square) {n : ℕ} (h : ∀ k < n, rem z k ≠ 0) :
    invBranch n (fun i : Fin n ↦ digit z (i.1 + 1)) (rem z n) = z := by
  rw [invBranch_def, ← convPrevNum_eq_prefixPrevNum hz, ← convNum_eq_prefixNum hz,
    ← convPrevDen_eq_prefixPrevDen hz, ← convDen_eq_prefixDen hz,
    add_comm ((convPrevNum z n : ℂ) * rem z n), add_comm ((convPrevDen z n : ℂ) * rem z n)]
  exact (eq_convNum_add_convPrevNum_mul_rem_div h).symm

/-! ### Denominator non-vanishing and two-sided distortion bounds -/

/-- Strict denominator growth `‖qₙ₋₁‖ < ‖qₙ‖` implies `qₙ ≠ 0`. -/
theorem prefixDen_ne_zero_of_norm_lt {n : ℕ} {a : Fin n → GaussianInt}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) : prefixDen n a ≠ 0 := by
  intro h0; rw [h0, GaussianInt.toComplex_zero, norm_zero] at hq
  exact hq.not_ge (norm_nonneg _)

/-- Strict denominator growth `‖qₙ₋₁‖ < ‖qₙ‖` implies `0 < ‖(qₙ : ℂ)‖`. -/
theorem norm_prefixDen_pos_of_norm_lt {n : ℕ} {a : Fin n → GaussianInt}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) : 0 < ‖(prefixDen n a : ℂ)‖ :=
  lt_of_le_of_lt (norm_nonneg _) hq

/-- Whenever `‖qₙ₋₁‖ < ‖qₙ‖`, `qₙ₋₁ * z + qₙ ≠ 0` on the closed unit disk `‖z‖ ≤ 1`. -/
theorem denom_ne_zero_of_norm_le_one {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) (hz : ‖z‖ ≤ 1) :
    (prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ) ≠ 0 := by
  have hlt : ‖(prefixPrevDen n a : ℂ) * z‖ < ‖(prefixDen n a : ℂ)‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_lt (by rwa [mul_one])
  intro h0; rw [eq_neg_of_add_eq_zero_left h0, norm_neg] at hlt; exact lt_irrefl _ hlt

/-- Whenever `‖qₙ₋₁‖ < ‖qₙ‖` and `‖z‖ < 1`, `qₙ₋₁ * z + qₙ ≠ 0`. -/
theorem denom_ne_zero_of_norm_lt_one {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) (hz : ‖z‖ < 1) :
    (prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ) ≠ 0 :=
  denom_ne_zero_of_norm_le_one hq hz.le

/-- Whenever `‖qₙ₋₁‖ < ‖qₙ‖` and `z ∈ Metric.ball 0 1`, `qₙ₋₁ * z + qₙ ≠ 0`. -/
theorem denom_ne_zero_of_mem_ball {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ) ≠ 0 :=
  denom_ne_zero_of_norm_lt_one hq (by simpa [Metric.mem_ball] using hz)

/-- Whenever `‖qₙ₋₁‖ < ‖qₙ‖` and `z ∈ closure square`, `qₙ₋₁ * z + qₙ ≠ 0`. -/
theorem denom_ne_zero_of_mem_closure_square {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) (hz : z ∈ closure square) :
    (prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ) ≠ 0 :=
  denom_ne_zero_of_norm_lt_one hq (norm_lt_one_of_mem_closure_square hz)

/-- Whenever `‖qₙ₋₁‖ < ‖qₙ‖` and `z ∈ square`, `qₙ₋₁ * z + qₙ ≠ 0`. -/
theorem denom_ne_zero_of_mem_square {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) (hz : z ∈ square) :
    (prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ) ≠ 0 :=
  denom_ne_zero_of_mem_closure_square hq (subset_closure hz)

/-- General lower norm bound `(1 - ‖z‖) * ‖qₙ‖ ≤ ‖qₙ₋₁ * z + qₙ‖` whenever `‖qₙ₋₁‖ ≤ ‖qₙ‖`. -/
theorem one_sub_norm_mul_le_norm_denom {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ ≤ ‖(prefixDen n a : ℂ)‖) :
    (1 - ‖z‖) * ‖(prefixDen n a : ℂ)‖ ≤ ‖(prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)‖ := by
  have htri := norm_sub_le ((prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ))
    ((prefixPrevDen n a : ℂ) * z)
  rw [add_sub_cancel_left, norm_mul] at htri
  have := mul_le_mul_of_nonneg_right hq (norm_nonneg z); linarith

/-- General upper norm bound `‖qₙ₋₁ * z + qₙ‖ ≤ (1 + ‖z‖) * ‖qₙ‖` whenever `‖qₙ₋₁‖ ≤ ‖qₙ‖`. -/
theorem norm_denom_le_one_add_norm_mul {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ ≤ ‖(prefixDen n a : ℂ)‖) :
    ‖(prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)‖ ≤ (1 + ‖z‖) * ‖(prefixDen n a : ℂ)‖ := by
  have htri := norm_add_le ((prefixPrevDen n a : ℂ) * z) (prefixDen n a : ℂ)
  rw [norm_mul] at htri
  have := mul_le_mul_of_nonneg_right hq (norm_nonneg z); linarith

/-- Lower denominator bound `(1 - 1 / √2) * ‖qₙ‖ ≤ ‖qₙ₋₁ * z + qₙ‖` on `‖z‖ ≤ 1 / √2`. -/
theorem one_sub_inv_sqrt_two_mul_le_norm_denom {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ ≤ ‖(prefixDen n a : ℂ)‖) (hz : ‖z‖ ≤ 1 / Real.sqrt 2) :
    (1 - 1 / Real.sqrt 2) * ‖(prefixDen n a : ℂ)‖ ≤
      ‖(prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)‖ :=
  (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans
    (one_sub_norm_mul_le_norm_denom hq)

/-- Upper denominator bound `‖qₙ₋₁ * z + qₙ‖ ≤ (1 + 1 / √2) * ‖qₙ‖` on `‖z‖ ≤ 1 / √2`. -/
theorem norm_denom_le_one_add_inv_sqrt_two_mul {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ ≤ ‖(prefixDen n a : ℂ)‖) (hz : ‖z‖ ≤ 1 / Real.sqrt 2) :
    ‖(prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)‖ ≤
      (1 + 1 / Real.sqrt 2) * ‖(prefixDen n a : ℂ)‖ :=
  (norm_denom_le_one_add_norm_mul hq).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Strict upper denominator bound `‖qₙ₋₁ * z + qₙ‖ < 2 * ‖qₙ‖` on `‖z‖ ≤ 1 / √2`. -/
theorem norm_denom_lt_two_mul {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) (hz : ‖z‖ ≤ 1 / Real.sqrt 2) :
    ‖(prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)‖ < 2 * ‖(prefixDen n a : ℂ)‖ :=
  (norm_denom_le_one_add_inv_sqrt_two_mul hq.le hz).trans_lt
    (mul_lt_mul_of_pos_right one_add_inv_sqrt_two_lt_two (norm_prefixDen_pos_of_norm_lt hq))

/-- Two-sided normalized ratio bounds `1 - 1/√2 ≤ ‖(qₙ₋₁ / qₙ) * z + 1‖ ≤ 1 + 1/√2 < 2` on
`‖z‖ ≤ 1 / √2`. -/
theorem norm_denRatio_mul_add_one_bounds {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) (hz : ‖z‖ ≤ 1 / Real.sqrt 2) :
    1 - 1 / Real.sqrt 2 ≤ ‖(prefixPrevDen n a : ℂ) / (prefixDen n a : ℂ) * z + 1‖ ∧
      ‖(prefixPrevDen n a : ℂ) / (prefixDen n a : ℂ) * z + 1‖ ≤ 1 + 1 / Real.sqrt 2 := by
  have hqpos := norm_prefixDen_pos_of_norm_lt hq
  have heq : (prefixPrevDen n a : ℂ) / (prefixDen n a : ℂ) * z + 1 =
      ((prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)) / (prefixDen n a : ℂ) := by
    field_simp [norm_pos_iff.mp hqpos]
  rw [heq, norm_div, le_div_iff₀ hqpos, div_le_iff₀ hqpos]
  exact ⟨one_sub_inv_sqrt_two_mul_le_norm_denom hq.le hz,
    norm_denom_le_one_add_inv_sqrt_two_mul hq.le hz⟩

/-! ### Partial fraction, difference identity, injectivity, and diameter bounds -/

/-- **Partial-fraction decomposition** (with corrected sign `(-1) ^ (n + 1)`): whenever
`qₙ₋₁ ≠ 0` and `qₙ₋₁ * z + qₙ ≠ 0`,
`invBranch n a z = pₙ₋₁ / qₙ₋₁ + (-1) ^ (n + 1) / (qₙ₋₁ * (qₙ₋₁ * z + qₙ))`. -/
theorem invBranch_eq_prev_div_add {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hqprev : prefixPrevDen n a ≠ 0)
    (hden : (prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ) ≠ 0) :
    invBranch n a z =
      (prefixPrevNum n a : ℂ) / (prefixPrevDen n a : ℂ) +
        ((-1 : ℂ) ^ (n + 1)) /
          ((prefixPrevDen n a : ℂ) * ((prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ))) := by
  have hqpC : (prefixPrevDen n a : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hqprev
  refine sub_eq_iff_eq_add'.mp ?_
  rw [invBranch_def, div_sub_div _ _ hden hqpC, pow_succ]
  congr 1
  · linear_combination -cassini_toComplex n a
  · exact mul_comm _ _

/-- **Difference identity**: whenever the denominators at `z₁` and `z₂` are nonzero,
`invBranch n a z₁ - invBranch n a z₂ = ((-1) ^ n * (z₁ - z₂)) / ((qₙ₋₁ z₁ + qₙ)(qₙ₋₁ z₂ + qₙ))`. -/
theorem invBranch_sub_invBranch {n : ℕ} {a : Fin n → GaussianInt} {z₁ z₂ : ℂ}
    (h₁ : (prefixPrevDen n a : ℂ) * z₁ + (prefixDen n a : ℂ) ≠ 0)
    (h₂ : (prefixPrevDen n a : ℂ) * z₂ + (prefixDen n a : ℂ) ≠ 0) :
    invBranch n a z₁ - invBranch n a z₂ =
      ((-1 : ℂ) ^ n * (z₁ - z₂)) /
        (((prefixPrevDen n a : ℂ) * z₁ + (prefixDen n a : ℂ)) *
          ((prefixPrevDen n a : ℂ) * z₂ + (prefixDen n a : ℂ))) := by
  rw [invBranch_def, invBranch_def, div_sub_div _ _ h₁ h₂]
  congr 1; linear_combination (z₁ - z₂) * cassini_toComplex n a

/-- Norm of the difference `invBranch n a z₁ - invBranch n a z₂`. -/
theorem norm_invBranch_sub_invBranch {n : ℕ} {a : Fin n → GaussianInt} {z₁ z₂ : ℂ}
    (h₁ : (prefixPrevDen n a : ℂ) * z₁ + (prefixDen n a : ℂ) ≠ 0)
    (h₂ : (prefixPrevDen n a : ℂ) * z₂ + (prefixDen n a : ℂ) ≠ 0) :
    ‖invBranch n a z₁ - invBranch n a z₂‖ =
      ‖z₁ - z₂‖ /
        (‖(prefixPrevDen n a : ℂ) * z₁ + (prefixDen n a : ℂ)‖ *
          ‖(prefixPrevDen n a : ℂ) * z₂ + (prefixDen n a : ℂ)‖) := by
  rw [invBranch_sub_invBranch h₁ h₂, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, norm_mul]

/-- `invBranch n a` is injective on any set where its denominator never vanishes. -/
theorem injOn_invBranch_of_denom_ne_zero {n : ℕ} {a : Fin n → GaussianInt} {S : Set ℂ}
    (hS : ∀ z ∈ S, (prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ) ≠ 0) :
    Set.InjOn (invBranch n a) S := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hsub := invBranch_sub_invBranch (hS z₁ hz₁) (hS z₂ hz₂)
  rw [heq, sub_self, eq_comm, div_eq_zero_iff] at hsub
  rcases hsub with hnum | hden
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left (pow_ne_zero n (by norm_num)))
  · exact absurd hden (mul_ne_zero (hS z₁ hz₁) (hS z₂ hz₂))

/-- `invBranch n a` is injective on the closed unit disk `Metric.closedBall 0 1`. -/
theorem injOn_invBranch_closedBall {n : ℕ} {a : Fin n → GaussianInt}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) :
    Set.InjOn (invBranch n a) (Metric.closedBall (0 : ℂ) 1) :=
  injOn_invBranch_of_denom_ne_zero fun _ hz ↦
    denom_ne_zero_of_norm_le_one hq (by simpa [Metric.mem_closedBall] using hz)

/-- `invBranch n a` is injective on the open unit disk `Metric.ball 0 1`. -/
theorem injOn_invBranch_ball {n : ℕ} {a : Fin n → GaussianInt}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) :
    Set.InjOn (invBranch n a) (Metric.ball (0 : ℂ) 1) :=
  (injOn_invBranch_closedBall hq).mono Metric.ball_subset_closedBall

/-- `invBranch n a` is injective on `square`. -/
theorem injOn_invBranch_square {n : ℕ} {a : Fin n → GaussianInt}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) :
    Set.InjOn (invBranch n a) square :=
  (injOn_invBranch_ball hq).mono square_subset_ball

/-- Upper Lipschitz bound for `invBranch n a` on `‖z‖ ≤ 1 / √2`. -/
theorem norm_invBranch_sub_invBranch_le {n : ℕ} {a : Fin n → GaussianInt} {z₁ z₂ : ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖)
    (hz₁ : ‖z₁‖ ≤ 1 / Real.sqrt 2) (hz₂ : ‖z₂‖ ≤ 1 / Real.sqrt 2) :
    ‖invBranch n a z₁ - invBranch n a z₂‖ ≤
      (1 - 1 / Real.sqrt 2)⁻¹ ^ 2 * ‖z₁ - z₂‖ / ‖(prefixDen n a : ℂ)‖ ^ 2 := by
  have h₁ := denom_ne_zero_of_norm_lt_one hq (hz₁.trans_lt inv_sqrt_two_lt_one)
  have h₂ := denom_ne_zero_of_norm_lt_one hq (hz₂.trans_lt inv_sqrt_two_lt_one)
  have hqpos := norm_prefixDen_pos_of_norm_lt hq; have hcpos := one_sub_inv_sqrt_two_pos
  have hprod : ((1 - 1 / Real.sqrt 2) * ‖(prefixDen n a : ℂ)‖) ^ 2 ≤
      ‖(prefixPrevDen n a : ℂ) * z₁ + (prefixDen n a : ℂ)‖ *
        ‖(prefixPrevDen n a : ℂ) * z₂ + (prefixDen n a : ℂ)‖ := by
    rw [sq]; exact mul_le_mul (one_sub_inv_sqrt_two_mul_le_norm_denom hq.le hz₁)
      (one_sub_inv_sqrt_two_mul_le_norm_denom hq.le hz₂) (by positivity) (norm_nonneg _)
  rw [norm_invBranch_sub_invBranch h₁ h₂]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hprod).trans_eq ?_
  rw [mul_pow, inv_pow]; field_simp [hcpos.ne', hqpos.ne']

/-- Lower bi-Lipschitz bound for `invBranch n a` on `‖z‖ ≤ 1 / √2`. -/
theorem le_norm_invBranch_sub_invBranch {n : ℕ} {a : Fin n → GaussianInt} {z₁ z₂ : ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖)
    (hz₁ : ‖z₁‖ ≤ 1 / Real.sqrt 2) (hz₂ : ‖z₂‖ ≤ 1 / Real.sqrt 2) :
    (1 + 1 / Real.sqrt 2)⁻¹ ^ 2 * ‖z₁ - z₂‖ / ‖(prefixDen n a : ℂ)‖ ^ 2 ≤
      ‖invBranch n a z₁ - invBranch n a z₂‖ := by
  have h₁ := denom_ne_zero_of_norm_lt_one hq (hz₁.trans_lt inv_sqrt_two_lt_one)
  have h₂ := denom_ne_zero_of_norm_lt_one hq (hz₂.trans_lt inv_sqrt_two_lt_one)
  have hqpos := norm_prefixDen_pos_of_norm_lt hq; have hcpos := one_add_inv_sqrt_two_pos
  have hprod : ‖(prefixPrevDen n a : ℂ) * z₁ + (prefixDen n a : ℂ)‖ *
        ‖(prefixPrevDen n a : ℂ) * z₂ + (prefixDen n a : ℂ)‖ ≤
      ((1 + 1 / Real.sqrt 2) * ‖(prefixDen n a : ℂ)‖) ^ 2 := by
    rw [sq]; exact mul_le_mul (norm_denom_le_one_add_inv_sqrt_two_mul hq.le hz₁)
      (norm_denom_le_one_add_inv_sqrt_two_mul hq.le hz₂) (norm_nonneg _) (by positivity)
  rw [norm_invBranch_sub_invBranch h₁ h₂]
  refine (show (1 + 1 / Real.sqrt 2)⁻¹ ^ 2 * ‖z₁ - z₂‖ / ‖(prefixDen n a : ℂ)‖ ^ 2 =
    ‖z₁ - z₂‖ / ((1 + 1 / Real.sqrt 2) * ‖(prefixDen n a : ℂ)‖) ^ 2 by
      rw [mul_pow, inv_pow]; field_simp [hcpos.ne', hqpos.ne']).trans_le ?_
  exact div_le_div_of_nonneg_left (norm_nonneg _)
    (mul_pos (norm_pos_iff.mpr h₁) (norm_pos_iff.mpr h₂)) hprod

/-- Lipschitz difference bound on `square`: for `z₁, z₂ ∈ square`,
`‖invBranch n a z₁ - invBranch n a z₂‖ ≤ (1 - 1 / √2)⁻¹ ^ 2 * ‖z₁ - z₂‖ / ‖qₙ‖ ^ 2`. -/
theorem lipschitz_invBranch_diff {n : ℕ} {a : Fin n → GaussianInt} {z₁ z₂ : ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖)
    (hz₁ : z₁ ∈ square) (hz₂ : z₂ ∈ square) :
    ‖invBranch n a z₁ - invBranch n a z₂‖ ≤
      (1 - 1 / Real.sqrt 2)⁻¹ ^ 2 * ‖z₁ - z₂‖ / ‖(prefixDen n a : ℂ)‖ ^ 2 :=
  norm_invBranch_sub_invBranch_le hq
    (by simpa [one_div] using norm_le_inv_sqrt_two_of_mem_square hz₁)
    (by simpa [one_div] using norm_le_inv_sqrt_two_of_mem_square hz₂)

/-- Diameter bound for any subset `S ⊆ square` under `invBranch n a`. -/
theorem diam_invBranch_image_le {n : ℕ} {a : Fin n → GaussianInt} {S : Set ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) (hS : S ⊆ square) :
    Metric.diam (invBranch n a '' S) ≤
      Real.sqrt 2 * (1 - 1 / Real.sqrt 2)⁻¹ ^ 2 / ‖(prefixDen n a : ℂ)‖ ^ 2 := by
  have hcpos := one_sub_inv_sqrt_two_pos
  refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
  have h1 : ‖z₁‖ ≤ 1 / Real.sqrt 2 := by
    simpa [one_div] using norm_le_inv_sqrt_two_of_mem_square (hS hz₁)
  have h2 : ‖z₂‖ ≤ 1 / Real.sqrt 2 := by
    simpa [one_div] using norm_le_inv_sqrt_two_of_mem_square (hS hz₂)
  have hdiff : ‖z₁ - z₂‖ ≤ Real.sqrt 2 :=
    (norm_sub_le z₁ z₂).trans <| (add_le_add h1 h2).trans_eq <| by
      field_simp [sqrt_two_pos.ne']; linarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [dist_eq_norm]
  exact (norm_invBranch_sub_invBranch_le hq h1 h2).trans <|
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff (by positivity))
      (by positivity)).trans_eq (by ring)

/-- Explicit simplified diameter bound `Metric.diam (invBranch n a '' S) ≤ √2 (2 + √2)² / ‖qₙ‖²`. -/
theorem diam_invBranch_image_le_two_add_sqrt_two {n : ℕ} {a : Fin n → GaussianInt} {S : Set ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) (hS : S ⊆ square) :
    Metric.diam (invBranch n a '' S) ≤
      Real.sqrt 2 * (2 + Real.sqrt 2) ^ 2 / ‖(prefixDen n a : ℂ)‖ ^ 2 := by
  rw [← inv_one_sub_inv_sqrt_two]; exact diam_invBranch_image_le hq hS

/-! ### Complex derivative, real Fréchet derivative, and real Jacobian determinant -/

/-- **Complex derivative** of `invBranch n a` (with corrected sign `(-1) ^ n`):
whenever `qₙ₋₁ * z + qₙ ≠ 0`, `invBranch n a` has complex derivative
`(-1) ^ n / (qₙ₋₁ * z + qₙ) ^ 2` at `z`. -/
theorem hasDerivAt_invBranch {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hden : (prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ) ≠ 0) :
    HasDerivAt (invBranch n a)
      ((-1 : ℂ) ^ n / ((prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)) ^ 2) z := by
  have hnum : HasDerivAt (fun w : ℂ ↦ (prefixPrevNum n a : ℂ) * w + (prefixNum n a : ℂ))
      (prefixPrevNum n a : ℂ) z := by
    simpa [mul_one] using HasDerivAt.add_const (prefixNum n a : ℂ)
      (HasDerivAt.const_mul (prefixPrevNum n a : ℂ) (hasDerivAt_id z))
  have hden' : HasDerivAt (fun w : ℂ ↦ (prefixPrevDen n a : ℂ) * w + (prefixDen n a : ℂ))
      (prefixPrevDen n a : ℂ) z := by
    simpa [mul_one] using HasDerivAt.add_const (prefixDen n a : ℂ)
      (HasDerivAt.const_mul (prefixPrevDen n a : ℂ) (hasDerivAt_id z))
  have heq : (prefixPrevNum n a : ℂ) * ((prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)) -
      ((prefixPrevNum n a : ℂ) * z + (prefixNum n a : ℂ)) * (prefixPrevDen n a : ℂ) =
      (-1 : ℂ) ^ n := by linear_combination cassini_toComplex n a
  have hdiv : HasDerivAt (invBranch n a) _ z := hnum.div hden' hden
  rwa [heq] at hdiv

/-- Formula for `deriv (invBranch n a) z` whenever `qₙ₋₁ * z + qₙ ≠ 0`. -/
theorem deriv_invBranch {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hden : (prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ) ≠ 0) :
    deriv (invBranch n a) z =
      (-1 : ℂ) ^ n / ((prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)) ^ 2 :=
  (hasDerivAt_invBranch hden).deriv

/-- Complex differentiability of `invBranch n a` at any point where the denominator is nonzero. -/
theorem differentiableAt_invBranch {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hden : (prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ) ≠ 0) :
    DifferentiableAt ℂ (invBranch n a) z := (hasDerivAt_invBranch hden).differentiableAt

/-- `invBranch n a` is holomorphic on `Metric.ball 0 1` whenever `‖qₙ₋₁‖ < ‖qₙ‖`. -/
theorem differentiableOn_invBranch_ball {n : ℕ} {a : Fin n → GaussianInt}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) :
    DifferentiableOn ℂ (invBranch n a) (Metric.ball (0 : ℂ) 1) :=
  fun _ hz ↦ (differentiableAt_invBranch (denom_ne_zero_of_mem_ball hq hz)).differentiableWithinAt

/-- `invBranch n a` is continuous on the closed unit disk `Metric.closedBall 0 1`. -/
theorem continuousOn_invBranch_closedBall {n : ℕ} {a : Fin n → GaussianInt}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) :
    ContinuousOn (invBranch n a) (Metric.closedBall (0 : ℂ) 1) :=
  fun _ hz ↦ (differentiableAt_invBranch
    (denom_ne_zero_of_norm_le_one hq (by simpa [Metric.mem_closedBall] using hz))).continuousAt
      |>.continuousWithinAt

/-- `invBranch n a` is continuous on `square`. -/
theorem continuousOn_invBranch_square {n : ℕ} {a : Fin n → GaussianInt}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) :
    ContinuousOn (invBranch n a) square :=
  (continuousOn_invBranch_closedBall hq).mono
    (square_subset_ball.trans Metric.ball_subset_closedBall)

/-- Real Fréchet derivative of `invBranch n a` at any point where `qₙ₋₁ * z + qₙ ≠ 0`. -/
theorem hasFDerivAt_invBranch_real {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hden : (prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ) ≠ 0) :
    HasFDerivAt (invBranch n a)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        ((-1 : ℂ) ^ n / ((prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)) ^ 2)).restrictScalars
          ℝ) z :=
  (hasDerivAt_invBranch hden).hasFDerivAt.restrictScalars ℝ

/-- Formula for `fderiv ℝ (invBranch n a) z` whenever `qₙ₋₁ * z + qₙ ≠ 0`. -/
theorem fderiv_invBranch_real {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hden : (prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ) ≠ 0) :
    fderiv ℝ (invBranch n a) z =
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        ((-1 : ℂ) ^ n / ((prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)) ^ 2)).restrictScalars
          ℝ :=
  (hasFDerivAt_invBranch_real hden).fderiv

private lemma det_smulRight_invBranch_deriv (n : ℕ) (d : ℂ) :
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      ((-1 : ℂ) ^ n / d ^ 2)).restrictScalars ℝ).det = (‖d‖ ^ 4)⁻¹ := by
  rw [ContinuousLinearMap.det_restrictScalars_smulRight_one, norm_div, norm_pow, norm_neg,
    norm_one, one_pow, norm_pow, one_div, inv_pow, ← pow_mul]

/-- The real Jacobian determinant of `invBranch n a` equals `(‖qₙ₋₁ * z + qₙ‖ ^ 4)⁻¹`. -/
theorem det_fderiv_invBranch_real_eq {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hden : (prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ) ≠ 0) :
    (fderiv ℝ (invBranch n a) z).det =
      (‖(prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)‖ ^ 4)⁻¹ := by
  rw [fderiv_invBranch_real hden, det_smulRight_invBranch_deriv]

/-- The real Jacobian determinant of `invBranch n a` equals `‖deriv (invBranch n a) z‖ ^ 2`. -/
theorem det_fderiv_invBranch_real_eq_norm_deriv_sq {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hden : (prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ) ≠ 0) :
    (fderiv ℝ (invBranch n a) z).det = ‖deriv (invBranch n a) z‖ ^ 2 := by
  rw [fderiv_invBranch_real hden, ContinuousLinearMap.det_restrictScalars_smulRight_one,
    deriv_invBranch hden]

/-- **Absolute real Jacobian determinant** of `invBranch n a`:
`|(fderiv ℝ (invBranch n a) z).det| = (‖qₙ₋₁ * z + qₙ‖ ^ 4)⁻¹`. -/
theorem det_fderiv_invBranch_real {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hden : (prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ) ≠ 0) :
    |(fderiv ℝ (invBranch n a) z).det| =
      (‖(prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)‖ ^ 4)⁻¹ := by
  rw [det_fderiv_invBranch_real_eq hden, abs_of_nonneg (by positivity)]

/-- Integer-power form of the absolute real Jacobian determinant:
`|(fderiv ℝ (invBranch n a) z).det| = ‖qₙ₋₁ * z + qₙ‖ ^ (-4 : ℤ)`. -/
theorem det_fderiv_invBranch_real_zpow {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hden : (prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ) ≠ 0) :
    |(fderiv ℝ (invBranch n a) z).det| =
      ‖(prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)‖ ^ (-4 : ℤ) := by
  rw [det_fderiv_invBranch_real hden, show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast]

/-! ### Distortion constants and pointwise Jacobian distortion bounds -/

/-- Lower area-distortion constant $\alpha_- = (1 + 1/\sqrt{2})^{-4} = (2 - \sqrt{2})^4
= 68 - 48\sqrt{2} > 1/16$. -/
noncomputable def distortionLowerConst : ℝ := ((1 + 1 / Real.sqrt 2) ^ 4)⁻¹

/-- Upper area-distortion constant $\alpha_+ = (1 - 1/\sqrt{2})^{-4} = (2 + \sqrt{2})^4
= 68 + 48\sqrt{2}$. -/
noncomputable def distortionUpperConst : ℝ := ((1 - 1 / Real.sqrt 2) ^ 4)⁻¹

theorem distortionLowerConst_def : distortionLowerConst = ((1 + 1 / Real.sqrt 2) ^ 4)⁻¹ := rfl

theorem distortionUpperConst_def : distortionUpperConst = ((1 - 1 / Real.sqrt 2) ^ 4)⁻¹ := rfl

/-- Closed form `distortionLowerConst = (2 - √2) ^ 4`. -/
theorem distortionLowerConst_eq_pow : distortionLowerConst = (2 - Real.sqrt 2) ^ 4 := by
  rw [distortionLowerConst_def, ← inv_pow, inv_one_add_inv_sqrt_two]

/-- Closed form `distortionUpperConst = (2 + √2) ^ 4`. -/
theorem distortionUpperConst_eq_pow : distortionUpperConst = (2 + Real.sqrt 2) ^ 4 := by
  rw [distortionUpperConst_def, ← inv_pow, inv_one_sub_inv_sqrt_two]

/-- Expanded radical form `distortionLowerConst = 68 - 48 * √2`. -/
theorem distortionLowerConst_eq_sub : distortionLowerConst = 68 - 48 * Real.sqrt 2 := by
  rw [distortionLowerConst_eq_pow]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc (2 - Real.sqrt 2) ^ 4 = ((2 - Real.sqrt 2) ^ 2) ^ 2 := by ring
    _ = (6 - 4 * Real.sqrt 2) ^ 2 := by congr 1; nlinarith [hsq]
    _ = 68 - 48 * Real.sqrt 2 := by nlinarith [hsq]

/-- Expanded radical form `distortionUpperConst = 68 + 48 * √2`. -/
theorem distortionUpperConst_eq_add : distortionUpperConst = 68 + 48 * Real.sqrt 2 := by
  rw [distortionUpperConst_eq_pow]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc (2 + Real.sqrt 2) ^ 4 = ((2 + Real.sqrt 2) ^ 2) ^ 2 := by ring
    _ = (6 + 4 * Real.sqrt 2) ^ 2 := by congr 1; nlinarith [hsq]
    _ = 68 + 48 * Real.sqrt 2 := by nlinarith [hsq]

/-- Positivity of `distortionLowerConst`. -/
theorem distortionLowerConst_pos : 0 < distortionLowerConst := by
  rw [distortionLowerConst_def]; exact inv_pos.mpr (pow_pos one_add_inv_sqrt_two_pos 4)

/-- Positivity of `distortionUpperConst`. -/
theorem distortionUpperConst_pos : 0 < distortionUpperConst := by
  rw [distortionUpperConst_def]; exact inv_pos.mpr (pow_pos one_sub_inv_sqrt_two_pos 4)

/-- Comparison with the coarser constant $2^{-4} = 1/16$: `1 / 16 < distortionLowerConst`. -/
theorem inv_sixteen_lt_distortionLowerConst : (1 / 16 : ℝ) < distortionLowerConst := by
  rw [distortionLowerConst_def, show (1 / 16 : ℝ) = ((2 : ℝ) ^ 4)⁻¹ by norm_num]
  exact inv_strictAnti₀ (pow_pos one_add_inv_sqrt_two_pos 4)
    (pow_lt_pow_left₀ one_add_inv_sqrt_two_lt_two one_add_inv_sqrt_two_pos.le (by decide))

/-- `distortionLowerConst < 1`. -/
theorem distortionLowerConst_lt_one : distortionLowerConst < 1 := by
  rw [distortionLowerConst_def, inv_lt_one_iff₀]
  exact Or.inr (one_lt_pow₀ (by linarith [div_pos zero_lt_one sqrt_two_pos]) (by decide))

/-- `1 < distortionUpperConst`. -/
theorem one_lt_distortionUpperConst : 1 < distortionUpperConst := by
  rw [distortionUpperConst_def, one_lt_inv_iff₀]
  exact ⟨pow_pos one_sub_inv_sqrt_two_pos 4,
    pow_lt_one₀ one_sub_inv_sqrt_two_pos.le (by linarith [div_pos zero_lt_one sqrt_two_pos])
      (by decide)⟩

/-- Pointwise lower Jacobian distortion bound on `‖z‖ ≤ 1 / √2`. -/
theorem distortionLowerConst_div_le_inv_norm_denom_pow_four {n : ℕ} {a : Fin n → GaussianInt}
    {z : ℂ} (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖)
    (hz : ‖z‖ ≤ 1 / Real.sqrt 2) :
    distortionLowerConst / ‖(prefixDen n a : ℂ)‖ ^ 4 ≤
      (‖(prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)‖ ^ 4)⁻¹ := by
  have hden_pos : 0 < ‖(prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)‖ :=
    norm_pos_iff.mpr (denom_ne_zero_of_norm_lt_one hq (hz.trans_lt inv_sqrt_two_lt_one))
  rw [distortionLowerConst_def, div_eq_mul_inv, ← mul_inv, ← mul_pow]
  exact inv_anti₀ (pow_pos hden_pos 4)
    (pow_le_pow_left₀ hden_pos.le (norm_denom_le_one_add_inv_sqrt_two_mul hq.le hz) 4)

/-- Pointwise upper Jacobian distortion bound on `‖z‖ ≤ 1 / √2`. -/
theorem inv_norm_denom_pow_four_le_distortionUpperConst_div {n : ℕ} {a : Fin n → GaussianInt}
    {z : ℂ} (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖)
    (hz : ‖z‖ ≤ 1 / Real.sqrt 2) :
    (‖(prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)‖ ^ 4)⁻¹ ≤
      distortionUpperConst / ‖(prefixDen n a : ℂ)‖ ^ 4 := by
  have hcpos : 0 < (1 - 1 / Real.sqrt 2) * ‖(prefixDen n a : ℂ)‖ :=
    mul_pos one_sub_inv_sqrt_two_pos (norm_prefixDen_pos_of_norm_lt hq)
  rw [distortionUpperConst_def, div_eq_mul_inv, ← mul_inv, ← mul_pow]
  exact inv_anti₀ (pow_pos hcpos 4)
    (pow_le_pow_left₀ hcpos.le (one_sub_inv_sqrt_two_mul_le_norm_denom hq.le hz) 4)

/-- Pointwise two-sided bound on `|(fderiv ℝ (invBranch n a) z).det|` for `‖z‖ ≤ 1 / √2`. -/
theorem abs_det_fderiv_invBranch_bounds {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖) (hz : ‖z‖ ≤ 1 / Real.sqrt 2) :
    distortionLowerConst / ‖(prefixDen n a : ℂ)‖ ^ 4 ≤ |(fderiv ℝ (invBranch n a) z).det| ∧
      |(fderiv ℝ (invBranch n a) z).det| ≤ distortionUpperConst / ‖(prefixDen n a : ℂ)‖ ^ 4 := by
  rw [det_fderiv_invBranch_real
    (denom_ne_zero_of_norm_lt_one hq (hz.trans_lt inv_sqrt_two_lt_one))]
  exact ⟨distortionLowerConst_div_le_inv_norm_denom_pow_four hq hz,
    inv_norm_denom_pow_four_le_distortionUpperConst_div hq hz⟩

/-! ### Measurability, exact change of variables, and uniform area distortion -/

private noncomputable def invBranchFDerivReal (n : ℕ) (a : Fin n → GaussianInt) (z : ℂ) :
    ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
    ((-1 : ℂ) ^ n / ((prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)) ^ 2)).restrictScalars ℝ

private lemma abs_det_invBranchFDerivReal (n : ℕ) (a : Fin n → GaussianInt) (z : ℂ) :
    |(invBranchFDerivReal n a z).det| =
      (‖(prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)‖ ^ 4)⁻¹ := by
  rw [invBranchFDerivReal, det_smulRight_invBranch_deriv, abs_of_nonneg (by positivity)]

private lemma hasFDerivWithinAt_invBranch_of_subset_closedBall {n : ℕ} {a : Fin n → GaussianInt}
    {S : Set ℂ} (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖)
    (hS : S ⊆ Metric.closedBall (0 : ℂ) 1) :
    ∀ z ∈ S, HasFDerivWithinAt (invBranch n a) (invBranchFDerivReal n a z) S z := fun z hz ↦
  (hasFDerivAt_invBranch_real
    (denom_ne_zero_of_norm_le_one hq (by simpa [Metric.mem_closedBall] using hS hz)))
      |>.hasFDerivWithinAt

private lemma square_subset_closedBall_one : square ⊆ Metric.closedBall (0 : ℂ) 1 :=
  square_subset_ball.trans Metric.ball_subset_closedBall

private lemma volume_lt_top_of_subset_square {S : Set ℂ} (hS : S ⊆ square) :
    MeasureTheory.volume S < ⊤ :=
  (measure_mono hS).trans_lt (by rw [volume_square]; exact ENNReal.one_lt_top)

/-- Any measurable subset `S ⊆ Metric.closedBall 0 1` has measurable image under `invBranch n a`. -/
theorem measurableSet_image_invBranch_of_subset_closedBall {n : ℕ} {a : Fin n → GaussianInt}
    {S : Set ℂ} (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖)
    (hS_meas : MeasurableSet S) (hS : S ⊆ Metric.closedBall (0 : ℂ) 1) :
    MeasurableSet (invBranch n a '' S) :=
  MeasureTheory.measurable_image_of_fderivWithin hS_meas
    (hasFDerivWithinAt_invBranch_of_subset_closedBall hq hS)
    ((injOn_invBranch_closedBall hq).mono hS)

/-- Any measurable subset `S ⊆ square` has measurable image `invBranch n a '' S`. -/
theorem measurableSet_image_invBranch {n : ℕ} {a : Fin n → GaussianInt} {S : Set ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖)
    (hS_meas : MeasurableSet S) (hS : S ⊆ square) : MeasurableSet (invBranch n a '' S) :=
  measurableSet_image_invBranch_of_subset_closedBall hq hS_meas
    (hS.trans square_subset_closedBall_one)

/-- **Exact `lintegral` change-of-variables formula** on any measurable subset `S ⊆ square` for
an arbitrary `g : ℂ → ℝ≥0∞`. -/
theorem lintegral_image_invBranch {n : ℕ} {a : Fin n → GaussianInt} {S : Set ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖)
    (hS_meas : MeasurableSet S) (hS : S ⊆ square) (g : ℂ → ℝ≥0∞) :
    ∫⁻ w in invBranch n a '' S, g w =
      ∫⁻ z in S,
        ENNReal.ofReal ((‖(prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)‖ ^ 4)⁻¹) *
          g (invBranch n a z) := by
  have hS1 := hS.trans square_subset_closedBall_one
  simpa only [abs_det_invBranchFDerivReal] using
    MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas
      (hasFDerivWithinAt_invBranch_of_subset_closedBall hq hS1)
      ((injOn_invBranch_closedBall hq).mono hS1) g

/-- **Exact Lebesgue measure formula** on any measurable subset `S ⊆ square`:
`volume (invBranch n a '' S) = ∫⁻ z in S, ENNReal.ofReal ((‖qₙ₋₁ z + qₙ‖ ^ 4)⁻¹)`. -/
theorem volume_image_invBranch {n : ℕ} {a : Fin n → GaussianInt} {S : Set ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖)
    (hS_meas : MeasurableSet S) (hS : S ⊆ square) :
    MeasureTheory.volume (invBranch n a '' S) =
      ∫⁻ z in S, ENNReal.ofReal ((‖(prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)‖ ^ 4)⁻¹) := by
  have hS1 := hS.trans square_subset_closedBall_one
  simpa only [abs_det_invBranchFDerivReal] using
    (MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume hS_meas
      (hasFDerivWithinAt_invBranch_of_subset_closedBall hq hS1)
      ((injOn_invBranch_closedBall hq).mono hS1)).symm

/-- **Exact Bochner integral change-of-variables formula** on any measurable subset `S ⊆ square`. -/
theorem integral_image_invBranch {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {a : Fin n → GaussianInt} {S : Set ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖)
    (hS_meas : MeasurableSet S) (hS : S ⊆ square) (g : ℂ → F) :
    ∫ w in invBranch n a '' S, g w =
      ∫ z in S, ((‖(prefixPrevDen n a : ℂ) * z + (prefixDen n a : ℂ)‖ ^ 4)⁻¹) •
        g (invBranch n a z) := by
  have hS1 := hS.trans square_subset_closedBall_one
  simpa only [abs_det_invBranchFDerivReal] using
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hS_meas
      (hasFDerivWithinAt_invBranch_of_subset_closedBall hq hS1)
      ((injOn_invBranch_closedBall hq).mono hS1) g

/-- **Lower uniform area distortion** on any measurable subset `S ⊆ square`. -/
theorem distortionLowerConst_mul_volume_le_volume_image_invBranch
    {n : ℕ} {a : Fin n → GaussianInt} {S : Set ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖)
    (hS_meas : MeasurableSet S) (hS : S ⊆ square) :
    ENNReal.ofReal (distortionLowerConst / ‖(prefixDen n a : ℂ)‖ ^ 4) * MeasureTheory.volume S ≤
      MeasureTheory.volume (invBranch n a '' S) := by
  rw [volume_image_invBranch hq hS_meas hS, ← setLIntegral_const]
  exact setLIntegral_mono' hS_meas fun z hz ↦
    ENNReal.ofReal_le_ofReal (distortionLowerConst_div_le_inv_norm_denom_pow_four hq
      (by simpa [one_div] using norm_le_inv_sqrt_two_of_mem_square (hS hz)))

/-- **Upper uniform area distortion** on any measurable subset `S ⊆ square`. -/
theorem volume_image_invBranch_le_distortionUpperConst_mul_volume
    {n : ℕ} {a : Fin n → GaussianInt} {S : Set ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖)
    (hS_meas : MeasurableSet S) (hS : S ⊆ square) :
    MeasureTheory.volume (invBranch n a '' S) ≤
      ENNReal.ofReal (distortionUpperConst / ‖(prefixDen n a : ℂ)‖ ^ 4) *
        MeasureTheory.volume S := by
  rw [volume_image_invBranch hq hS_meas hS, ← setLIntegral_const]
  exact setLIntegral_mono' hS_meas fun z hz ↦
    ENNReal.ofReal_le_ofReal (inv_norm_denom_pow_four_le_distortionUpperConst_div hq
      (by simpa [one_div] using norm_le_inv_sqrt_two_of_mem_square (hS hz)))

/-- Finiteness guard: for any measurable `S ⊆ square`, `volume (invBranch n a '' S) < ⊤`. -/
theorem volume_image_invBranch_lt_top {n : ℕ} {a : Fin n → GaussianInt} {S : Set ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖)
    (hS_meas : MeasurableSet S) (hS : S ⊆ square) :
    MeasureTheory.volume (invBranch n a '' S) < ⊤ :=
  (volume_image_invBranch_le_distortionUpperConst_mul_volume hq hS_meas hS).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_lt_top_of_subset_square hS))

/-- **Real-valued lower uniform area distortion** on any measurable subset `S ⊆ square`. -/
theorem distortionLowerConst_mul_volume_real_le_volume_real_image_invBranch
    {n : ℕ} {a : Fin n → GaussianInt} {S : Set ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖)
    (hS_meas : MeasurableSet S) (hS : S ⊆ square) :
    distortionLowerConst * MeasureTheory.volume.real S / ‖(prefixDen n a : ℂ)‖ ^ 4 ≤
      MeasureTheory.volume.real (invBranch n a '' S) := by
  have hle := ENNReal.toReal_mono (volume_image_invBranch_lt_top hq hS_meas hS).ne
    (distortionLowerConst_mul_volume_le_volume_image_invBranch hq hS_meas hS)
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg distortionLowerConst_pos.le (by positivity))] at hle
  simpa [Measure.real, mul_div_right_comm] using hle

/-- **Real-valued upper uniform area distortion** on any measurable subset `S ⊆ square`. -/
theorem volume_real_image_invBranch_le_distortionUpperConst_mul_volume_real
    {n : ℕ} {a : Fin n → GaussianInt} {S : Set ℂ}
    (hq : ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖)
    (hS_meas : MeasurableSet S) (hS : S ⊆ square) :
    MeasureTheory.volume.real (invBranch n a '' S) ≤
      distortionUpperConst * MeasureTheory.volume.real S / ‖(prefixDen n a : ℂ)‖ ^ 4 := by
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_lt_top_of_subset_square hS)).ne
    (volume_image_invBranch_le_distortionUpperConst_mul_volume hq hS_meas hS)
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg distortionUpperConst_pos.le (by positivity))] at hle
  simpa [Measure.real, mul_div_right_comm] using hle

/-! ### Concrete witnesses and Erratum 6 refutations -/

/-- Concrete evaluation witness: `invBranch 1 ![⟨3, 0⟩] 0 = 1 / 3`. -/
theorem invBranch_one_three_zero : invBranch 1 ![⟨3, 0⟩] 0 = (1 : ℂ) / 3 := by
  rw [invBranch_one, zero_add]; norm_num [GaussianInt.toComplex_def]

/-- Concrete derivative witness: `deriv (invBranch 1 ![⟨3, 0⟩]) 0 = -(1 / 9)`. -/
theorem deriv_invBranch_one_three_zero : deriv (invBranch 1 ![⟨3, 0⟩]) 0 = -((1 : ℂ) / 9) := by
  have hden : (prefixPrevDen 1 ![⟨3, 0⟩] : ℂ) * 0 + (prefixDen 1 ![⟨3, 0⟩] : ℂ) ≠ 0 := by
    rw [prefixPrevDen_one, prefixDen_one, mul_zero, zero_add]; norm_num [GaussianInt.toComplex_def]
  rw [deriv_invBranch hden, prefixPrevDen_one, prefixDen_one]
  norm_num [GaussianInt.toComplex_def]

/-- Concrete real Jacobian determinant witness: at `a = ![3]`, `z = 0`,
`|(fderiv ℝ (invBranch 1 ![⟨3, 0⟩]) 0).det| = 1 / 81`. -/
theorem det_fderiv_invBranch_one_three_zero :
    |(fderiv ℝ (invBranch 1 ![⟨3, 0⟩]) 0).det| = (1 : ℝ) / 81 := by
  have hden : (prefixPrevDen 1 ![⟨3, 0⟩] : ℂ) * 0 + (prefixDen 1 ![⟨3, 0⟩] : ℂ) ≠ 0 := by
    rw [prefixPrevDen_one, prefixDen_one, mul_zero, zero_add]; norm_num [GaussianInt.toComplex_def]
  rw [det_fderiv_invBranch_real hden, prefixPrevDen_one, prefixDen_one, mul_zero,
    zero_add]
  have h3 : ((⟨3, 0⟩ : GaussianInt) : ℂ) = (3 : ℂ) := by norm_num [GaussianInt.toComplex_def]
  change (‖((⟨3, 0⟩ : GaussianInt) : ℂ)‖ ^ 4)⁻¹ = (1 : ℝ) / 81; rw [h3]; norm_num

/-- Sign-sharpness witness for the partial-fraction decomposition: replacing `(-1)^(n + 1)` by
`(-1)^n` gives `-1 / 3 ≠ 1 / 3` at `n = 1`, `a = ![⟨3, 0⟩]`, `z = 0`. -/
theorem erratum_partial_fraction_sign_witness :
    let a : Fin 1 → GaussianInt := ![⟨3, 0⟩]
    invBranch 1 a 0 ≠
      (prefixPrevNum 1 a : ℂ) / (prefixPrevDen 1 a : ℂ) +
        ((-1 : ℂ) ^ 1) /
          ((prefixPrevDen 1 a : ℂ) * ((prefixPrevDen 1 a : ℂ) * 0 + (prefixDen 1 a : ℂ))) := by
  intro a; rw [invBranch_one_three_zero, prefixPrevNum_one, prefixPrevDen_one, prefixDen_one]
  norm_num [a, GaussianInt.toComplex_def]

/-- Sign-sharpness witness for the complex derivative: replacing `(-1)^n` by `(-1)^(n + 1)` gives
`+1 / 9 ≠ -1 / 9` at `n = 1`, `a = ![⟨3, 0⟩]`, `z = 0`. -/
theorem erratum_deriv_sign_witness :
    let a : Fin 1 → GaussianInt := ![⟨3, 0⟩]
    deriv (invBranch 1 a) 0 ≠
      (-1 : ℂ) ^ (1 + 1) / ((prefixPrevDen 1 a : ℂ) * 0 + (prefixDen 1 a : ℂ)) ^ 2 := by
  intro a; rw [deriv_invBranch_one_three_zero, prefixPrevDen_one, prefixDen_one]
  norm_num [a, GaussianInt.toComplex_def]

/-- Two-step witness at `a = ![⟨3, 0⟩, ⟨-2, 0⟩]`, `z = 0`: `invBranch 2 a 0 = 2 / 5`,
`deriv (invBranch 2 a) 0 = 1 / 25`, and `‖q₁‖ < ‖q₂‖`. -/
theorem invBranch_two_witness :
    let a : Fin 2 → GaussianInt := ![⟨3, 0⟩, ⟨-2, 0⟩]
    invBranch 2 a 0 = (2 : ℂ) / 5 ∧
      deriv (invBranch 2 a) 0 = (1 : ℂ) / 25 ∧
      ‖(prefixPrevDen 2 a : ℂ)‖ < ‖(prefixDen 2 a : ℂ)‖ := by
  intro a
  have ha_snoc : a = Fin.snoc ![⟨3, 0⟩] ⟨-2, 0⟩ := funext fun i ↦ by fin_cases i <;> rfl
  have hqprev : prefixPrevDen 2 a = ⟨3, 0⟩ := by
    rw [ha_snoc, prefixPrevDen_snoc, prefixDen_one]; rfl
  have hq : prefixDen 2 a = ⟨-5, 0⟩ := by
    rw [ha_snoc, prefixDen_snoc, prefixDen_one, prefixPrevDen_one]; decide
  have hden : (prefixPrevDen 2 a : ℂ) * 0 + (prefixDen 2 a : ℂ) ≠ 0 := by
    rw [hq, mul_zero, zero_add]; norm_num [GaussianInt.toComplex_def]
  have hz_ne : (0 : ℂ) + ((⟨-2, 0⟩ : GaussianInt) : ℂ) ≠ 0 := by
    norm_num [GaussianInt.toComplex_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [ha_snoc, invBranch_snoc _ _ hz_ne, invBranch_one]; norm_num [GaussianInt.toComplex_def]
  · rw [deriv_invBranch hden, hq]; norm_num [GaussianInt.toComplex_def]
  · rw [hqprev, hq]
    have h3 : ((⟨3, 0⟩ : GaussianInt) : ℂ) = (3 : ℂ) := by norm_num [GaussianInt.toComplex_def]
    have hm5 : ((⟨-5, 0⟩ : GaussianInt) : ℂ) = (-5 : ℂ) := by norm_num [GaussianInt.toComplex_def]
    rw [h3, hm5]; norm_num

/-- Non-vacuity witness for area distortion: at `n = 0`, `invBranch 0 ![]` is the identity and
preserves `volume square = 1`. -/
theorem volume_image_invBranch_zero_square :
    MeasureTheory.volume (invBranch 0 ![] '' square) = 1 := by
  have heq : invBranch 0 ![] '' square = square := by ext z; simp [invBranch_zero]
  rw [heq, volume_square]

end HurwitzContFract
