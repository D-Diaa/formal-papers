module

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.AnalyticContinuation

import PaperLib.Algebra.ContinuedFractions.Pincherle
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Algebra.ContinuedFractions.Translations
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Gauss's Continued Fraction for the Ratio of Contiguous Hypergeometric Functions

This module develops the algebraic and analytic foundation for Gauss's continued fraction expansion
of the contiguous ratio `₂F₁(a, b + 1; c + 1; z) / ₂F₁(a, b; c; z)` on `z < 1`:

1. **Contiguous difference identity**: `ordinaryHypergeometric_sub_contiguous` (`‖z‖ < 1`) and
   its real analytic continuation `Real.hypergeometricAnalytic_sub_contiguous` (`z < 1`).
2. **Gauss continued fraction and contiguous sequence**: `Hypergeometric.gaussContFractCoeff`,
   `Hypergeometric.gaussRatioGCF`, `Hypergeometric.gaussCFSeq`, and
   `Hypergeometric.gaussCFSeq_sub_succ`.
3. **Exact Pincherle remainder identity**: `Hypergeometric.gaussRatioGCF_sub_convs`.
4. **Euler-integral `[0, 1]` bound**:
   `Hypergeometric.hypergeometricAnalytic_nonneg_le_one_of_nonneg_of_nonpos` and
   `Hypergeometric.gaussCFSeq_nonneg_le_one_of_nonpos`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set Topology
open scoped Nat

/-! ### 1. Contiguous Difference Identity for `₂F₁` and Its Analytic Continuation -/

private lemma eval_ascPochhammer_succ_left' {R : Type*} [CommSemiring R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]
  simp

private lemma ascPochhammer_eval_ne_zero_of_forall {𝕂 : Type*} [Field 𝕂] {c : 𝕂}
    (hc : ∀ n : ℕ, c + n ≠ 0) (n : ℕ) : (ascPochhammer 𝕂 n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩
  exact hc k (by linear_combination hkc)

/-- Contiguous difference identity for Gauss's ordinary hypergeometric function `₂F₁` on the open
unit disk `‖z‖ < 1` whenever `c + n ≠ 0` for all `n : ℕ`. -/
theorem ordinaryHypergeometric_sub_contiguous {𝕂 : Type*} [RCLike 𝕂]
    (a b : 𝕂) {c z : 𝕂} (hc : ∀ n : ℕ, c + n ≠ 0) (hz : ‖z‖ < 1) :
    ₂F₁ a b c z - ₂F₁ a (b + 1) (c + 1) z =
      -(a * (c - b) / (c * (c + 1))) * z * ₂F₁ (a + 1) (b + 1) (c + 2) z := by
  have h1 := hasSum_ordinaryHypergeometric a b c hz
  have h2 := hasSum_ordinaryHypergeometric a (b + 1) (c + 1) hz
  have h3 := hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 2) hz
  have hdiff := h1.sub h2
  rw [← hasSum_nat_add_iff' 1] at hdiff
  have h0 : ∑ i ∈ Finset.range 1,
      (ordinaryHypergeometricCoefficient a b c i * z ^ i -
        ordinaryHypergeometricCoefficient a (b + 1) (c + 1) i * z ^ i) = 0 := by
    simp [ordinaryHypergeometricCoefficient]
  rw [h0, sub_zero] at hdiff
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1 : c + 1 ≠ 0 := by simpa using hc 1
  have hc1_all : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : 𝕂)] using hc (n + 1)
  have hc2_all : ∀ n : ℕ, (c + 2) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, add_comm (2 : 𝕂)] using hc (n + 2)
  have hrhs : HasSum
      (fun m : ℕ ↦
        ordinaryHypergeometricCoefficient a b c (m + 1) * z ^ (m + 1) -
          ordinaryHypergeometricCoefficient a (b + 1) (c + 1) (m + 1) * z ^ (m + 1))
      (-(a * (c - b) / (c * (c + 1))) * z * ₂F₁ (a + 1) (b + 1) (c + 2) z) := by
    refine (h3.mul_left (-(a * (c - b) / (c * (c + 1))) * z)).congr_fun fun m ↦ ?_
    have hm1 : ((m : 𝕂) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hm_fac : (m ! : 𝕂) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hc1m : (ascPochhammer 𝕂 m).eval (c + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall hc1_all m
    have hc2m : (ascPochhammer 𝕂 m).eval (c + 2) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall hc2_all m
    have hcm1 : c + 1 + (m : 𝕂) ≠ 0 := by
      simpa [add_assoc, add_comm (1 : 𝕂)] using hc (m + 1)
    have ha_succ : (ascPochhammer 𝕂 (m + 1)).eval a = a * (ascPochhammer 𝕂 m).eval (a + 1) :=
      eval_ascPochhammer_succ_left' m a
    have hb_succ : (ascPochhammer 𝕂 (m + 1)).eval b = b * (ascPochhammer 𝕂 m).eval (b + 1) :=
      eval_ascPochhammer_succ_left' m b
    have hc_succ : (ascPochhammer 𝕂 (m + 1)).eval c = c * (ascPochhammer 𝕂 m).eval (c + 1) :=
      eval_ascPochhammer_succ_left' m c
    have hc1_succL : (ascPochhammer 𝕂 (m + 1)).eval (c + 1) =
        (c + 1) * (ascPochhammer 𝕂 m).eval (c + 2) := by
      rw [eval_ascPochhammer_succ_left', show c + 1 + 1 = c + 2 by ring]
    have hc1_succR : (ascPochhammer 𝕂 (m + 1)).eval (c + 1) =
        (ascPochhammer 𝕂 m).eval (c + 1) * (c + 1 + m) :=
      ascPochhammer_succ_eval m (c + 1)
    have hinv_c2 : ((ascPochhammer 𝕂 m).eval (c + 2))⁻¹ =
        (c + 1) * ((ascPochhammer 𝕂 m).eval (c + 1))⁻¹ * (c + 1 + m)⁻¹ := by
      field_simp [hc1, hc1m, hc2m, hcm1]
      exact hc1_succR.symm.trans (hc1_succL.trans (mul_comm _ _))
    have hb1_succ : (ascPochhammer 𝕂 (m + 1)).eval (b + 1) =
        (ascPochhammer 𝕂 m).eval (b + 1) * (b + 1 + m) :=
      ascPochhammer_succ_eval m (b + 1)
    simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ]
    rw [ha_succ, hb_succ, hc_succ, hc1_succR, hb1_succ, hinv_c2]
    field_simp [hm1, hm_fac, hc0, hc1, hc1m, hcm1]
    ring
  exact hdiff.unique hrhs

/-- Analytic continuation of the contiguous difference identity
`Real.hypergeometricAnalytic a b c z - Real.hypergeometricAnalytic a (b + 1) (c + 1) z =`
`-(a * (c - b) / (c * (c + 1))) * z * Real.hypergeometricAnalytic (a + 1) (b + 1) (c + 2) z`
to the half-line `z < 1` whenever `c + n ≠ 0` for all `n : ℕ`. -/
theorem Real.hypergeometricAnalytic_sub_contiguous (a b : ℝ) {c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {z : ℝ} (hz : z < 1) :
    Real.hypergeometricAnalytic a b c z -
        Real.hypergeometricAnalytic a (b + 1) (c + 1) z =
      -(a * (c - b) / (c * (c + 1))) * z *
        Real.hypergeometricAnalytic (a + 1) (b + 1) (c + 2) z := by
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hc (n + 1)
  have hc2 : ∀ n : ℕ, (c + 2) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, add_comm (2 : ℝ)] using hc (n + 2)
  have hLHS : AnalyticOnNhd ℝ
      (fun y : ℝ ↦ Real.hypergeometricAnalytic a b c y -
        Real.hypergeometricAnalytic a (b + 1) (c + 1) y) (Set.Iio 1) :=
    (Real.analyticOnNhd_hypergeometricAnalytic a b hc).sub
      (Real.analyticOnNhd_hypergeometricAnalytic a (b + 1) hc1)
  have hRHS : AnalyticOnNhd ℝ
      (fun y : ℝ ↦ -(a * (c - b) / (c * (c + 1))) * y *
        Real.hypergeometricAnalytic (a + 1) (b + 1) (c + 2) y) (Set.Iio 1) :=
    (analyticOnNhd_const.mul analyticOnNhd_id).mul
      (Real.analyticOnNhd_hypergeometricAnalytic (a + 1) (b + 1) hc2)
  have hev : (fun y : ℝ ↦ Real.hypergeometricAnalytic a b c y -
        Real.hypergeometricAnalytic a (b + 1) (c + 1) y) =ᶠ[𝓝 (0 : ℝ)]
      (fun y : ℝ ↦ -(a * (c - b) / (c * (c + 1))) * y *
        Real.hypergeometricAnalytic (a + 1) (b + 1) (c + 2) y) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hy_abs : |y| < 1 := by simpa [Real.norm_eq_abs] using hy
    rw [Real.hypergeometricAnalytic_eq_ordinaryHypergeometric a b hc hy_abs,
      Real.hypergeometricAnalytic_eq_ordinaryHypergeometric a (b + 1) hc1 hy_abs,
      Real.hypergeometricAnalytic_eq_ordinaryHypergeometric (a + 1) (b + 1) hc2 hy_abs]
    exact ordinaryHypergeometric_sub_contiguous a b hc hy
  exact hLHS.eqOn_of_preconnected_of_eventuallyEq hRHS isPreconnected_Iio
    (show (0 : ℝ) ∈ Set.Iio 1 by norm_num) hev hz

/-! ### 2. Gauss's Continued Fraction Coefficients and Contiguous Sequence -/

namespace Hypergeometric

/-- The `n`-th coefficient `d_n` in Gauss's continued fraction for
`₂F₁(a, b + 1; c + 1; z) / ₂F₁(a, b; c; z)`. -/
def gaussContFractCoeff (a b c : ℝ) (n : ℕ) : ℝ :=
  if Even n then
    let k : ℝ := (n / 2 : ℕ)
    ((b + k) * (c - a + k)) / ((c + 2 * k - 1) * (c + 2 * k))
  else
    let k : ℝ := (n / 2 : ℕ)
    ((a + k) * (c - b + k)) / ((c + 2 * k) * (c + 2 * k + 1))

/-- Definitional unfolding of `Hypergeometric.gaussContFractCoeff`. -/
theorem gaussContFractCoeff_def (a b c : ℝ) (n : ℕ) :
    gaussContFractCoeff a b c n =
      if Even n then
        let k : ℝ := (n / 2 : ℕ)
        ((b + k) * (c - a + k)) / ((c + 2 * k - 1) * (c + 2 * k))
      else
        let k : ℝ := (n / 2 : ℕ)
        ((a + k) * (c - b + k)) / ((c + 2 * k) * (c + 2 * k + 1)) := by
  rw [gaussContFractCoeff]

/-- Evaluation of `Hypergeometric.gaussContFractCoeff` at even indices `2 * k`. -/
@[simp]
theorem gaussContFractCoeff_two_mul (a b c : ℝ) (k : ℕ) :
    gaussContFractCoeff a b c (2 * k) =
      ((b + k) * (c - a + k)) / ((c + 2 * k - 1) * (c + 2 * k)) := by
  rw [gaussContFractCoeff_def]
  split_ifs with h
  · simp [Nat.mul_div_right k zero_lt_two]
  · exact absurd (even_two_mul k) h

/-- Evaluation of `Hypergeometric.gaussContFractCoeff` at odd indices `2 * k + 1`. -/
@[simp]
theorem gaussContFractCoeff_two_mul_add_one (a b c : ℝ) (k : ℕ) :
    gaussContFractCoeff a b c (2 * k + 1) =
      ((a + k) * (c - b + k)) / ((c + 2 * k) * (c + 2 * k + 1)) := by
  rw [gaussContFractCoeff_def]
  split_ifs with h
  · exact absurd h (Nat.not_even_two_mul_add_one k)
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    simp [hdiv]

/-- Gauss's generalized continued fraction representing the contiguous ratio
`₂F₁(a, b + 1; c + 1; z) / ₂F₁(a, b; c; z)`. -/
def gaussRatioGCF (a b c z : ℝ) : GenContFract ℝ :=
  ⟨0, Stream'.Seq.ofStream fun k ↦
    ⟨if k = 0 then 1 else -gaussContFractCoeff a b c k * z, 1⟩⟩

/-- Definitional unfolding of `Hypergeometric.gaussRatioGCF`. -/
theorem gaussRatioGCF_def (a b c z : ℝ) :
    gaussRatioGCF a b c z =
      ⟨0, Stream'.Seq.ofStream fun k ↦
        ⟨if k = 0 then 1 else -gaussContFractCoeff a b c k * z, 1⟩⟩ := by
  rw [gaussRatioGCF]

/-- The head term of `Hypergeometric.gaussRatioGCF` is `0`. -/
@[simp]
theorem gaussRatioGCF_h (a b c z : ℝ) : (gaussRatioGCF a b c z).h = 0 := by
  rw [gaussRatioGCF_def]

/-- Stream pair lookup for `Hypergeometric.gaussRatioGCF`. -/
@[simp]
theorem gaussRatioGCF_s_get? (a b c z : ℝ) (k : ℕ) :
    (gaussRatioGCF a b c z).s.get? k =
      some ⟨if k = 0 then 1 else -gaussContFractCoeff a b c k * z, 1⟩ := by
  rw [gaussRatioGCF_def]
  rfl

/-- Partial numerator lookup for `Hypergeometric.gaussRatioGCF`. -/
@[simp]
theorem gaussRatioGCF_partNums_get? (a b c z : ℝ) (k : ℕ) :
    (gaussRatioGCF a b c z).partNums.get? k =
      some (if k = 0 then 1 else -gaussContFractCoeff a b c k * z) := by
  rw [gaussRatioGCF_def]
  rfl

/-- Partial denominator lookup for `Hypergeometric.gaussRatioGCF`. -/
@[simp]
theorem gaussRatioGCF_partDens_get? (a b c z : ℝ) (k : ℕ) :
    (gaussRatioGCF a b c z).partDens.get? k = some 1 := by
  rw [gaussRatioGCF_def]
  rfl

/-- `Hypergeometric.gaussRatioGCF` never terminates. -/
@[simp]
theorem not_terminatedAt_gaussRatioGCF (a b c z : ℝ) (k : ℕ) :
    ¬(gaussRatioGCF a b c z).TerminatedAt k := by
  rw [GenContFract.terminatedAt_iff_s_none, gaussRatioGCF_s_get?]
  simp

/-- Alternating contiguous hypergeometric sequence
`m ↦ Real.hypergeometricAnalytic (a + ⌊m/2⌋) (b + ⌊(m+1)/2⌋) (c + m) z`. -/
def gaussCFSeq (a b c z : ℝ) (m : ℕ) : ℝ :=
  Real.hypergeometricAnalytic (a + (m / 2 : ℕ)) (b + ((m + 1) / 2 : ℕ)) (c + m) z

/-- Definitional unfolding of `Hypergeometric.gaussCFSeq`. -/
theorem gaussCFSeq_def (a b c z : ℝ) (m : ℕ) :
    gaussCFSeq a b c z m =
      Real.hypergeometricAnalytic (a + (m / 2 : ℕ)) (b + ((m + 1) / 2 : ℕ)) (c + m) z := by
  rw [gaussCFSeq]

/-- Zeroth entry of `Hypergeometric.gaussCFSeq`. -/
@[simp]
theorem gaussCFSeq_zero (a b c z : ℝ) :
    gaussCFSeq a b c z 0 = Real.hypergeometricAnalytic a b c z := by
  simp [gaussCFSeq_def]

/-- First entry of `Hypergeometric.gaussCFSeq`. -/
@[simp]
theorem gaussCFSeq_one (a b c z : ℝ) :
    gaussCFSeq a b c z 1 = Real.hypergeometricAnalytic a (b + 1) (c + 1) z := by
  simp [gaussCFSeq_def]

/-- Contiguous three-term difference relation satisfied by `Hypergeometric.gaussCFSeq` for
`z < 1` whenever `c + n ≠ 0` for all `n : ℕ`. -/
theorem gaussCFSeq_sub_succ (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {z : ℝ} (hz : z < 1) (m : ℕ) :
    gaussCFSeq a b c z m - gaussCFSeq a b c z (m + 1) =
      -gaussContFractCoeff a b c (m + 1) * z * gaussCFSeq a b c z (m + 2) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hc_k : ∀ n : ℕ, (c + 2 * (k : ℝ)) + n ≠ 0 := fun n ↦ by
      have h := hc (2 * k + n)
      push_cast at h
      simpa [add_assoc] using h
    have hsub := Real.hypergeometricAnalytic_sub_contiguous (a + k) (b + k) hc_k hz
    have hdiv0 : (2 * k) / 2 = k := by omega
    have hdiv1 : (2 * k + 1) / 2 = k := by omega
    have hdiv2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hdiv3 : (2 * k + 2 + 1) / 2 = k + 1 := by omega
    simp only [gaussCFSeq_def, hdiv0, hdiv1, hdiv2, hdiv3, gaussContFractCoeff_two_mul_add_one]
    push_cast
    rw [show c + (2 * (k : ℝ) + 1) = c + 2 * k + 1 by ring,
      show c + (2 * (k : ℝ) + 2) = c + 2 * k + 2 by ring,
      show b + ((k : ℝ) + 1) = b + k + 1 by ring,
      show a + ((k : ℝ) + 1) = a + k + 1 by ring]
    rw [show (c + 2 * (k : ℝ)) + 1 = c + 2 * k + 1 by ring,
      show (c + 2 * (k : ℝ)) + 2 = c + 2 * k + 2 by ring] at hsub
    rw [hsub]
    ring
  · have hc_k1 : ∀ n : ℕ, (c + 2 * (k : ℝ) + 1) + n ≠ 0 := fun n ↦ by
      have h := hc (2 * k + 1 + n)
      push_cast at h
      simpa [add_assoc] using h
    have hc_k2 : ∀ n : ℕ, (c + 2 * (k : ℝ) + 2) + n ≠ 0 := fun n ↦ by
      have h := hc (2 * k + 2 + n)
      push_cast at h
      simpa [add_assoc] using h
    have hc_k3 : ∀ n : ℕ, (c + 2 * (k : ℝ) + 3) + n ≠ 0 := fun n ↦ by
      have h := hc (2 * k + 3 + n)
      push_cast at h
      simpa [add_assoc] using h
    have hsub := Real.hypergeometricAnalytic_sub_contiguous (b + k + 1) (a + k) hc_k1 hz
    have hdiv1 : (2 * k + 1) / 2 = k := by omega
    have hdiv2 : (2 * (k + 1)) / 2 = k + 1 := by omega
    have hdiv2b : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    have hdiv3 : (2 * (k + 1) + 1) / 2 = k + 1 := by omega
    have hdiv4 : (2 * k + 1 + 2 + 1) / 2 = k + 2 := by omega
    simp only [gaussCFSeq_def, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, hdiv1, hdiv2, hdiv2b,
      hdiv3, hdiv4, gaussContFractCoeff_two_mul]
    push_cast
    rw [show c + (2 * (k : ℝ) + 1) = c + 2 * k + 1 by ring,
      show c + (2 * ((k : ℝ) + 1)) = c + 2 * k + 2 by ring,
      show c + (2 * (k : ℝ) + 1 + 2) = c + 2 * k + 3 by ring,
      show b + ((k : ℝ) + 1) = b + k + 1 by ring,
      show a + ((k : ℝ) + 1) = a + k + 1 by ring,
      show b + ((k : ℝ) + 2) = b + k + 2 by ring]
    rw [Real.hypergeometricAnalytic_symm (a + k) (b + k + 1) hc_k1 hz,
      Real.hypergeometricAnalytic_symm (a + k + 1) (b + k + 1) hc_k2 hz,
      Real.hypergeometricAnalytic_symm (a + k + 1) (b + k + 2) hc_k3 hz]
    rw [show (c + 2 * (k : ℝ) + 1) + 1 = c + 2 * k + 2 by ring,
      show (c + 2 * (k : ℝ) + 1) + 2 = c + 2 * k + 3 by ring,
      show (b + (k : ℝ) + 1) + 1 = b + k + 2 by ring] at hsub
    rw [hsub]
    ring

/-! ### 3. Exact Pincherle Remainder Identity -/

private def gaussPincherleSol (a b c z : ℝ) : ℤ → ℝ
  | Int.ofNat n =>
      -(∏ j ∈ Finset.range (n + 1), gaussContFractCoeff a b c (j + 1) * z) *
        gaussCFSeq a b c z (n + 2)
  | Int.negSucc 0 => -gaussCFSeq a b c z 1
  | Int.negSucc 1 => gaussCFSeq a b c z 0
  | Int.negSucc (_ + 2) => 0

private lemma gaussPincherleSol_neg_two (a b c z : ℝ) :
    gaussPincherleSol a b c z (-2) = gaussCFSeq a b c z 0 :=
  rfl

private lemma gaussPincherleSol_neg_one (a b c z : ℝ) :
    gaussPincherleSol a b c z (-1) = -gaussCFSeq a b c z 1 :=
  rfl

private lemma gaussPincherleSol_nat (a b c z : ℝ) (n : ℕ) :
    gaussPincherleSol a b c z (n : ℤ) =
      -(∏ j ∈ Finset.range (n + 1), gaussContFractCoeff a b c (j + 1) * z) *
        gaussCFSeq a b c z (n + 2) :=
  rfl

private lemma isThreeTermRec_gaussPincherleSol (a b : ℝ) {c : ℝ} (hc : ∀ k : ℕ, c + k ≠ 0)
    {z : ℝ} (hz : z < 1) :
    LinearRecurrence.IsThreeTermRec
      (fun k ↦ if k = 0 then (1 : ℝ) else -gaussContFractCoeff a b c k * z)
      (fun _ ↦ (1 : ℝ)) (gaussPincherleSol a b c z) := by
  rw [LinearRecurrence.isThreeTermRec_iff]
  intro m hm
  rcases m with _ | _ | p
  · omega
  · have h10 : ((1 : ℕ) : ℤ) - 1 = (0 : ℕ) := rfl
    have h11 : ((1 : ℕ) : ℤ) - 2 = -1 := rfl
    rw [h10, h11, gaussPincherleSol_nat, gaussPincherleSol_nat, gaussPincherleSol_neg_one]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty, one_mul]
    have hsub := gaussCFSeq_sub_succ a b hc hz 1
    rw [show (1 : ℕ) + 1 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl] at hsub
    rw [show (0 : ℕ) + 1 = 1 by rfl, show (0 : ℕ) + 2 = 2 by rfl, show (1 : ℕ) + 2 = 3 by rfl]
    calc -(gaussContFractCoeff a b c 1 * z * (gaussContFractCoeff a b c 2 * z)) *
          gaussCFSeq a b c z 3
        = (gaussContFractCoeff a b c 1 * z) *
            (-gaussContFractCoeff a b c 2 * z * gaussCFSeq a b c z 3) := by ring
      _ = (gaussContFractCoeff a b c 1 * z) *
            (gaussCFSeq a b c z 1 - gaussCFSeq a b c z 2) := by rw [← hsub]
      _ = -(gaussContFractCoeff a b c 1 * z) * gaussCFSeq a b c z 2 +
            -gaussContFractCoeff a b c 1 * z * -gaussCFSeq a b c z 1 := by ring
  · have hm_ne : p + 2 ≠ 0 := by omega
    have hp1 : ((p + 2 : ℕ) : ℤ) - 1 = ((p + 1 : ℕ) : ℤ) := by omega
    have hp2 : ((p + 2 : ℕ) : ℤ) - 2 = (p : ℤ) := by omega
    rw [hp1, hp2, gaussPincherleSol_nat, gaussPincherleSol_nat, gaussPincherleSol_nat]
    have hprod1 : ∏ j ∈ Finset.range (p + 1 + 1), gaussContFractCoeff a b c (j + 1) * z =
        (∏ j ∈ Finset.range (p + 1), gaussContFractCoeff a b c (j + 1) * z) *
          (gaussContFractCoeff a b c (p + 1 + 1) * z) :=
      Finset.prod_range_succ _ (p + 1)
    have hprod2 : ∏ j ∈ Finset.range (p + 2 + 1), gaussContFractCoeff a b c (j + 1) * z =
        (∏ j ∈ Finset.range (p + 1), gaussContFractCoeff a b c (j + 1) * z) *
          (gaussContFractCoeff a b c (p + 1 + 1) * z) *
          (gaussContFractCoeff a b c (p + 2 + 1) * z) := by
      rw [Finset.prod_range_succ, hprod1]
    simp only [hm_ne, ↓reduceIte]
    rw [hprod1, hprod2]
    have hsub := gaussCFSeq_sub_succ a b hc hz (p + 2)
    set P : ℝ := ∏ j ∈ Finset.range (p + 1), gaussContFractCoeff a b c (j + 1) * z
    calc -(P * (gaussContFractCoeff a b c (p + 1 + 1) * z) *
          (gaussContFractCoeff a b c (p + 2 + 1) * z)) * gaussCFSeq a b c z (p + 2 + 2)
        = (P * (gaussContFractCoeff a b c (p + 1 + 1) * z)) *
            (-gaussContFractCoeff a b c (p + 2 + 1) * z * gaussCFSeq a b c z (p + 2 + 2)) := by
          ring
      _ = (P * (gaussContFractCoeff a b c (p + 1 + 1) * z)) *
            (gaussCFSeq a b c z (p + 2) - gaussCFSeq a b c z (p + 2 + 1)) := by rw [← hsub]
      _ = 1 * (-(P * (gaussContFractCoeff a b c (p + 1 + 1) * z)) *
            gaussCFSeq a b c z (p + 1 + 2)) +
            -gaussContFractCoeff a b c (p + 1 + 1) * z * (-P * gaussCFSeq a b c z (p + 2)) := by
          rw [show p + 1 + 2 = p + 2 + 1 by rfl]
          ring

/-- Exact Pincherle remainder identity for Gauss's continued fraction `gaussRatioGCF`:
for `z < 1`, `c + k ≠ 0` (`∀ k : ℕ`), `Real.hypergeometricAnalytic a b c z ≠ 0`, and
`(gaussRatioGCF a b c z).dens n ≠ 0`, the approximation error equals the scaled Pincherle tail
divided by `F(a, b; c; z) * dens n`. -/
theorem gaussRatioGCF_sub_convs (a b : ℝ) {c : ℝ} (hc : ∀ k : ℕ, c + k ≠ 0)
    {z : ℝ} (hz : z < 1) (hF0 : Real.hypergeometricAnalytic a b c z ≠ 0)
    (n : ℕ) (hdens : (gaussRatioGCF a b c z).dens n ≠ 0) :
    Real.hypergeometricAnalytic a (b + 1) (c + 1) z /
        Real.hypergeometricAnalytic a b c z -
        (gaussRatioGCF a b c z).convs n =
      (∏ j ∈ Finset.range n, gaussContFractCoeff a b c (j + 1) * z) *
        gaussCFSeq a b c z (n + 1) /
        (Real.hypergeometricAnalytic a b c z * (gaussRatioGCF a b c z).dens n) := by
  let aSeq : ℕ → ℝ := fun k ↦ if k = 0 then 1 else -gaussContFractCoeff a b c k * z
  let bSeq : ℕ → ℝ := fun _ ↦ 1
  let y := gaussPincherleSol a b c z
  have hy : LinearRecurrence.IsThreeTermRec aSeq bSeq y :=
    isThreeTermRec_gaussPincherleSol a b hc hz
  have hy0 : y 0 = bSeq 0 * y (-1) + aSeq 0 * y (-2) := by
    dsimp only [y, aSeq, bSeq]
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, gaussPincherleSol_nat, gaussPincherleSol_neg_one,
      gaussPincherleSol_neg_two]
    simp only [↓reduceIte, Finset.range_one, Finset.prod_singleton, zero_add, one_mul]
    linarith [gaussCFSeq_sub_succ a b hc hz 0]
  have hy2 : y (-2) ≠ 0 := by
    dsimp only [y]
    rw [gaussPincherleSol_neg_two, gaussCFSeq_zero]
    exact hF0
  have ha0 : aSeq 0 ≠ 0 := by simp [aSeq]
  have hden : y 0 - bSeq 0 * y (-1) ≠ 0 := by
    rw [hy0]
    have hsub : bSeq 0 * y (-1) + aSeq 0 * y (-2) - bSeq 0 * y (-1) = aSeq 0 * y (-2) := by ring
    rw [hsub]
    exact mul_ne_zero ha0 hy2
  have hL : -(aSeq 0 * y (-1)) / (y 0 - bSeq 0 * y (-1)) =
      Real.hypergeometricAnalytic a (b + 1) (c + 1) z /
        Real.hypergeometricAnalytic a b c z := by
    rw [GenContFract.neg_mul_partNum_zero_div_eq aSeq bSeq y ha0 hy0 hy2]
    dsimp only [y]
    rw [gaussPincherleSol_neg_one, gaussPincherleSol_neg_two, gaussCFSeq_one, gaussCFSeq_zero]
    ring
  have hpinch := GenContFract.pincherle_sub_convs_eq aSeq bSeq y hy hden n (by
    simpa only [gaussRatioGCF_def, aSeq, bSeq] using hdens)
  rw [hL] at hpinch
  have hden_eq : y 0 - bSeq 0 * y (-1) = Real.hypergeometricAnalytic a b c z := by
    rw [hy0]
    simp [aSeq, y, gaussPincherleSol_neg_two]
  have hnum_eq : -(aSeq 0 * y ((n : ℤ) - 1)) =
      (∏ j ∈ Finset.range n, gaussContFractCoeff a b c (j + 1) * z) *
        gaussCFSeq a b c z (n + 1) := by
    cases n with
    | zero =>
      simp [aSeq, y, gaussPincherleSol_neg_one]
    | succ k =>
      rw [show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega]
      dsimp only [y]
      rw [gaussPincherleSol_nat]
      simp [aSeq]
  change _ - (gaussRatioGCF a b c z).convs n = _
  rw [gaussRatioGCF_def]
  dsimp only [aSeq, bSeq] at hpinch
  rw [hpinch, hnum_eq, hden_eq]

/-! ### 4. Euler-Integral `[0, 1]` Bound on `z ≤ 0` -/

/-- Uniform `[0, 1]` bound on `Real.hypergeometricAnalytic a b c z` for `0 ≤ a`, `0 < b < c`,
and `z ≤ 0`, derived from Euler's Beta integral representation. -/
theorem hypergeometricAnalytic_nonneg_le_one_of_nonneg_of_nonpos {a b c z : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (hbc : b < c) (hz : z ≤ 0) :
    0 ≤ Real.hypergeometricAnalytic a b c z ∧ Real.hypergeometricAnalytic a b c z ≤ 1 := by
  have hc_pos : 0 < c := hb.trans hbc
  have hc : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by positivity
  have hz1 : z < 1 := by linarith
  have hsymm : Real.hypergeometricAnalytic a b c z = Real.hypergeometricAnalytic b a c z :=
    Real.hypergeometricAnalytic_symm a b hc hz1
  rw [hsymm, Real.hypergeometricAnalytic_eq_euler_integral a hb hbc hz1]
  have hpref_pos : 0 < Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) :=
    div_pos (Real.Gamma_pos_of_pos hc_pos)
      (mul_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos (sub_pos.mpr hbc)))
  have hone : Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) *
      ∫ t in (0 : ℝ)..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - 0 * t) ^ (-a) = 1 := by
    rw [← Real.hypergeometricAnalytic_eq_euler_integral a hb hbc (by norm_num : (0 : ℝ) < 1),
      Real.hypergeometricAnalytic_zero]
  have hInt_f := Real.intervalIntegrable_euler_hypergeometricAnalytic a hb hbc hz1
  have hInt_1 := Real.intervalIntegrable_euler_hypergeometricAnalytic a hb hbc
    (by norm_num : (0 : ℝ) < 1)
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1,
      t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - z * t) ^ (-a) := by
    refine intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1zt : 0 ≤ 1 - z * t := by nlinarith
    positivity
  have hle_int : ∫ t in (0 : ℝ)..1,
        t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - z * t) ^ (-a) ≤
      ∫ t in (0 : ℝ)..1,
        t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - (0 : ℝ) * t) ^ (-a) := by
    refine intervalIntegral.integral_mono_on zero_le_one hInt_f hInt_1 fun t ht ↦ ?_
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [zero_mul, sub_zero, Real.one_rpow]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (neg_nonpos.mpr ha)
  refine ⟨mul_nonneg hpref_pos.le hnonneg, ?_⟩
  exact (mul_le_mul_of_nonneg_left hle_int hpref_pos.le).trans_eq hone

/-- Uniform `[0, 1]` bound on `Hypergeometric.gaussCFSeq a b c z m` for `z ≤ 0`, `0 < b < c`,
and `m` sufficiently large. -/
theorem gaussCFSeq_nonneg_le_one_of_nonpos (a : ℝ) {b c z : ℝ} (hb : 0 < b) (hbc : b < c)
    (hz : z ≤ 0) :
    ∃ M : ℕ, ∀ m ≥ M, 0 ≤ gaussCFSeq a b c z m ∧ gaussCFSeq a b c z m ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (-a)
  refine ⟨2 * N, fun m hm ↦ ?_⟩
  have hdiv : N ≤ m / 2 := by omega
  have ha_nonneg : 0 ≤ a + (m / 2 : ℕ) := by
    have : (N : ℝ) ≤ (m / 2 : ℕ) := Nat.cast_le.mpr hdiv
    linarith
  have hb_pos : 0 < b + ((m + 1) / 2 : ℕ) := by positivity
  have hsplit : (m / 2 : ℕ) + ((m + 1) / 2 : ℕ) = m := by omega
  have hbc_lt : b + ((m + 1) / 2 : ℕ) < c + m := by
    have hm_eq : ((m / 2 : ℕ) : ℝ) + ((m + 1) / 2 : ℕ) = m := by exact_mod_cast hsplit
    linarith [show (0 : ℝ) ≤ (m / 2 : ℕ) from Nat.cast_nonneg _]
  exact hypergeometricAnalytic_nonneg_le_one_of_nonneg_of_nonpos ha_nonneg hb_pos hbc_lt hz

end Hypergeometric

end
