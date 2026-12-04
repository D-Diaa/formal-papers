module

public import PaperLib.NumberTheory.DiophantineApproximation.KaufmanMeasure.Frostman
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Polynomial Fourier Decay of Kaufman's Measure and Rajchman–Frostman Existence

This module proves Kaufman's (1980) polynomial Fourier decay theorem for the random
continued-fraction block probability measure `kaufmanMeasure ℓ`, packages the resulting
simultaneous Rajchman–Frostman probability measure supported on a compact subset of `[0, 1] ∩ Bad`
at every Frostman exponent `ϱ ∈ (0, 1)`, and establishes that Dirac point masses on `ℝ` fail both
positive-exponent Frostman regularity and polynomial Fourier decay.

For block half-length `ℓ ≥ 2` and Frostman parameter `ϱ' ∈ (9 / 10, 1)` satisfying
`kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ')`, self-similar disintegration at scale
`R = |x| ^ (1 / 4)` reduces `∫ e(-x ξ) dμ(ξ)` to `∫ F(y) dμ(y)` for a smooth finite exponential
sum `F` on `[0, 1]`. Euclidean continuant-pair injectivity (`kaufman_wordDen_pair_ne_of_ne`)
combined with a monotone-second-derivative oscillatory integral bound controls the Lebesgue `L²`
norm `∫_0^1 ‖F(y)‖^2 dy`, and discretization onto `⌈|x| ^ (5 / 8)⌉₊` subintervals against the
Frostman interval bound (`toReal_kaufmanMeasure_Icc_le`) yields uniform `(1 + |x|) ^ (-1 / 64)`
Fourier decay.

## Main results

- `PaperLib.DiophantineApproximation.setIntegral_Icc_kaufmanMeasure`: agreement of set integrals
  over `Set.Icc (0 : ℝ) 1` with full-line integrals against `kaufmanMeasure ℓ`.
- `PaperLib.DiophantineApproximation.exists_fourierDecay_kaufmanMeasure`,
  `PaperLib.DiophantineApproximation.exists_fourierDecay_univ_kaufmanMeasure`: uniform
  `(1 + |x|) ^ (-1 / 64)` Fourier decay for `kaufmanMeasure ℓ` whenever `ℓ ≥ 2`,
  `ϱ' ∈ Set.Ioo (9 / 10 : ℝ) 1`, and `kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ')`.
- `PaperLib.DiophantineApproximation.exists_kaufmanRajchmanFrostmanMeasure`: existence of a
  Rajchman–Frostman Borel probability measure on a compact subset of `[0, 1] ∩ Bad` for every
  `ϱ ∈ Set.Ioo (0 : ℝ) 1` with Frostman exponent `ϱ` and `(1 + |x|) ^ (-1 / 64)` Fourier decay.
- `PaperLib.DiophantineApproximation.kaufmanEval_default_mem_Icc_inter_badlyApproximable`:
  explicit witness in `[0, 1] ∩ Bad`.
- `PaperLib.DiophantineApproximation.not_isFrostmanMeasure_dirac`,
  `PaperLib.DiophantineApproximation.not_fourierDecay_dirac`: every Dirac point mass on `ℝ` fails
  both positive-exponent Frostman regularity and polynomial Fourier decay.

## References

- R. Kaufman, *Continued fractions and Fourier transforms*, Mathematika **27** (1980), no. 2,
  262–267. DOI: `10.1112/s0025579300010147`.
- W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987.
-/

public section

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.DiophantineApproximation

/-! ### Support Restriction and Exponential Character Estimates -/

/-- Because `kaufmanMeasure ℓ` assigns mass `0` to `(Set.Icc 0 1)ᶜ`, integrating any function
over `Set.Icc (0 : ℝ) 1` against `kaufmanMeasure ℓ` agrees with its integral over `ℝ`. -/
theorem setIntegral_Icc_kaufmanMeasure {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    ∫ ξ in Set.Icc (0 : ℝ) 1, f ξ ∂(kaufmanMeasure ℓ) = ∫ ξ, f ξ ∂(kaufmanMeasure ℓ) := by
  have hae : ∀ᵐ ξ ∂(kaufmanMeasure ℓ), ξ ∈ Set.Icc (0 : ℝ) 1 :=
    ae_iff.mpr (kaufmanMeasure_compl_Icc hℓ)
  rw [Measure.restrict_eq_self_of_ae_mem hae]

private noncomputable def eChar (x ξ : ℝ) : ℂ :=
  Complex.exp (-(((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I))

private lemma eChar_zero_right (x : ℝ) : eChar x 0 = 1 := by
  simp [eChar]

private lemma norm_eChar (x ξ : ℝ) : ‖eChar x ξ‖ = 1 := by
  dsimp only [eChar]
  have heq : -(((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) =
      ((-(2 * Real.pi * x * ξ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma eChar_mul_star (x ξ₁ ξ₂ : ℝ) :
    eChar x ξ₁ * star (eChar x ξ₂) = eChar x (ξ₁ - ξ₂) := by
  dsimp only [eChar]
  rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma hasDerivAt_ofReal_complex {ψ : ℝ → ℝ} {ψ' y : ℝ} (h : HasDerivAt ψ ψ' y) :
    HasDerivAt (fun t ↦ ((ψ t : ℝ) : ℂ)) (ψ' : ℂ) y :=
  h.ofReal_comp

private lemma hasDerivAt_eChar_comp {Φ : ℝ → ℝ} {Φ' : ℝ} {y : ℝ} (x : ℝ) (hΦ : HasDerivAt Φ Φ' y) :
    HasDerivAt (fun t ↦ eChar x (Φ t))
      ((-(((2 * Real.pi * x * Φ' : ℝ) : ℂ) * Complex.I)) * eChar x (Φ y)) y := by
  have hlin : HasDerivAt (fun t ↦ -(2 * Real.pi * x * Φ t)) (-(2 * Real.pi * x * Φ')) y := by
    convert (hΦ.const_mul (2 * Real.pi * x)).neg using 1
  have hmul : HasDerivAt (fun t ↦ ((-(2 * Real.pi * x * Φ t) : ℝ) : ℂ) * Complex.I)
      (((-(2 * Real.pi * x * Φ') : ℝ) : ℂ) * Complex.I) y :=
    (hasDerivAt_ofReal_complex hlin).mul_const Complex.I
  have hexp := hmul.cexp
  convert hexp using 1
  · ext t
    dsimp only [eChar]
    congr 1
    push_cast; ring
  · dsimp only [eChar]
    have h1 : ((-(2 * Real.pi * x * Φ y) : ℝ) : ℂ) * Complex.I =
        -(((2 * Real.pi * x * Φ y : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    have h2 : ((-(2 * Real.pi * x * Φ') : ℝ) : ℂ) * Complex.I =
        -(((2 * Real.pi * x * Φ' : ℝ) : ℂ) * Complex.I) := by push_cast; ring
    rw [h1, h2, mul_comm]

private lemma norm_eChar_sub_le (x ξ₁ ξ₂ : ℝ) :
    ‖eChar x ξ₁ - eChar x ξ₂‖ ≤ 2 * Real.pi * |x| * |ξ₁ - ξ₂| := by
  have hd : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (eChar x)
        ((-(((2 * Real.pi * x * 1 : ℝ) : ℂ) * Complex.I)) * eChar x t) Set.univ t :=
    fun t _ ↦ (hasDerivAt_eChar_comp x (hasDerivAt_id t)).hasDerivWithinAt
  have hb : ∀ t ∈ (Set.univ : Set ℝ),
      ‖(-(((2 * Real.pi * x * 1 : ℝ) : ℂ) * Complex.I)) * eChar x t‖ ≤ 2 * Real.pi * |x| := by
    intro t _
    rw [norm_mul, norm_eChar, mul_one, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, mul_one, abs_mul, abs_of_pos Real.two_pi_pos]
  have hmvt := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (Set.mem_univ ξ₂) (Set.mem_univ ξ₁)
  rwa [Real.norm_eq_abs] at hmvt

/-! ### Step A: Stopping-Cut Exponential Sum and Uniform/Lipschitz Bounds -/

private noncomputable def kaufmanFourierSum (ℓ : ℕ) (R x y : ℝ) : ℂ :=
  ∑ u ∈ kaufmanStoppingCut ℓ R, (kaufmanWordProb u : ℂ) * eChar x (kaufmanWordParam u y)

private lemma integrable_kaufmanFourierSum_term {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : ℝ)
    (u : List (CFBlock ℓ)) :
    Integrable (fun y ↦ (kaufmanWordProb u : ℂ) * eChar x (kaufmanWordParam u y))
      (kaufmanMeasure ℓ) := by
  have hprob_μ : IsProbabilityMeasure (kaufmanMeasure ℓ) := isProbabilityMeasure_kaufmanMeasure hℓ
  have he_cont : Continuous (eChar x) := by unfold eChar; fun_prop
  have hmeas : Measurable (fun y ↦ eChar x (kaufmanWordParam u y)) := by
    rw [funext (kaufmanWordParam_def u)]
    refine he_cont.measurable.comp ?_
    rw [funext (GenContFract.cylinderParamEval_def _ _)]
    fun_prop
  exact (Integrable.of_bound hmeas.aestronglyMeasurable 1
    (Eventually.of_forall fun _ ↦ (norm_eChar x _).le)).const_mul _

private lemma integrable_kaufmanFourierSum {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (R x : ℝ) :
    Integrable (kaufmanFourierSum ℓ R x) (kaufmanMeasure ℓ) := by
  unfold kaufmanFourierSum
  exact integrable_finsetSum _ fun u _ ↦ integrable_kaufmanFourierSum_term hℓ x u

private lemma integral_eChar_kaufmanMeasure_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R : ℝ} (hR : 1 ≤ R) (x : ℝ) :
    ∫ ξ, eChar x ξ ∂(kaufmanMeasure ℓ) =
      ∫ y in Set.Icc (0 : ℝ) 1, kaufmanFourierSum ℓ R x y ∂(kaufmanMeasure ℓ) := by
  have he_cont : Continuous (eChar x) := by unfold eChar; fun_prop
  rw [setIntegral_Icc_kaufmanMeasure hℓ,
    integral_kaufmanMeasure_eq_sum_stoppingCut hℓ hR he_cont (fun ξ ↦ (norm_eChar x ξ).le)]
  simp only [kaufmanFourierSum]
  rw [integral_finsetSum _ fun u _ ↦ integrable_kaufmanFourierSum_term hℓ x u]
  exact Finset.sum_congr rfl fun u _ ↦ (integral_const_mul _ _).symm

private lemma norm_kaufmanFourierSum_le_one {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {R : ℝ} (hR : 1 ≤ R)
    (x y : ℝ) : ‖kaufmanFourierSum ℓ R x y‖ ≤ 1 := by
  calc ‖kaufmanFourierSum ℓ R x y‖
      ≤ ∑ u ∈ kaufmanStoppingCut ℓ R,
          ‖(kaufmanWordProb u : ℂ) * eChar x (kaufmanWordParam u y)‖ := norm_sum_le _ _
    _ = ∑ u ∈ kaufmanStoppingCut ℓ R, kaufmanWordProb u := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [norm_mul, norm_eChar, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (kaufmanWordProb_nonneg u)]
    _ = 1 := sum_kaufmanWordProb_stoppingCut hℓ hR

private lemma norm_kaufmanFourierSum_sub_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R : ℝ} (hR : 1 ≤ R)
    (x : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    ‖kaufmanFourierSum ℓ R x y₁ - kaufmanFourierSum ℓ R x y₂‖ ≤
      (2 * Real.pi * |x| / R ^ 2) * |y₁ - y₂| := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hR_pos : 0 < R := by linarith
  rw [kaufmanFourierSum, kaufmanFourierSum, ← Finset.sum_sub_distrib]
  calc ‖∑ u ∈ kaufmanStoppingCut ℓ R,
          ((kaufmanWordProb u : ℂ) * eChar x (kaufmanWordParam u y₁) -
            (kaufmanWordProb u : ℂ) * eChar x (kaufmanWordParam u y₂))‖
      ≤ ∑ u ∈ kaufmanStoppingCut ℓ R,
          ‖(kaufmanWordProb u : ℂ) *
            (eChar x (kaufmanWordParam u y₁) - eChar x (kaufmanWordParam u y₂))‖ := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun u _ ↦ ?_)
        rw [mul_sub]
    _ ≤ ∑ u ∈ kaufmanStoppingCut ℓ R,
          kaufmanWordProb u * ((2 * Real.pi * |x| / R ^ 2) * |y₁ - y₂|) := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (kaufmanWordProb_nonneg u)]
        refine mul_le_mul_of_nonneg_left ?_ (kaufmanWordProb_nonneg u)
        have hden_ge : R ≤ (kaufmanWordDen u : ℝ) :=
          (mem_kaufmanStoppingCut_bounds hℓ hR hu).2.2.1
        have : (0 : ℝ) ≤ kaufmanWordDenPrev u := Nat.cast_nonneg _
        have hd₁ : R ≤ (kaufmanWordDen u : ℝ) + y₁ * (kaufmanWordDenPrev u : ℝ) := by
          nlinarith
        have hd₂ : R ≤ (kaufmanWordDen u : ℝ) + y₂ * (kaufmanWordDenPrev u : ℝ) := by
          nlinarith
        have hparam_le : |kaufmanWordParam u y₁ - kaufmanWordParam u y₂| ≤ |y₁ - y₂| / R ^ 2 := by
          rw [abs_kaufmanWordParam_sub u hy₁ hy₂]
          refine div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hR_pos 2) ?_
          calc R ^ 2 = R * R := sq R
            _ ≤ ((kaufmanWordDen u : ℝ) + y₁ * (kaufmanWordDenPrev u : ℝ)) *
                  ((kaufmanWordDen u : ℝ) + y₂ * (kaufmanWordDenPrev u : ℝ)) :=
                mul_le_mul hd₁ hd₂ hR_pos.le (by linarith)
        calc ‖eChar x (kaufmanWordParam u y₁) - eChar x (kaufmanWordParam u y₂)‖
            ≤ 2 * Real.pi * |x| * |kaufmanWordParam u y₁ - kaufmanWordParam u y₂| :=
              norm_eChar_sub_le x _ _
          _ ≤ 2 * Real.pi * |x| * (|y₁ - y₂| / R ^ 2) :=
              mul_le_mul_of_nonneg_left hparam_le (by positivity)
          _ = (2 * Real.pi * |x| / R ^ 2) * |y₁ - y₂| := by ring
    _ = (∑ u ∈ kaufmanStoppingCut ℓ R, kaufmanWordProb u) *
          ((2 * Real.pi * |x| / R ^ 2) * |y₁ - y₂|) := (Finset.sum_mul _ _ _).symm
    _ = (2 * Real.pi * |x| / R ^ 2) * |y₁ - y₂| := by
        rw [sum_kaufmanWordProb_stoppingCut hℓ1 hR, one_mul]

private lemma continuousOn_kaufmanFourierSum {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R : ℝ} (hR : 1 ≤ R) (x : ℝ) :
    ContinuousOn (kaufmanFourierSum ℓ R x) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro y hy ε hε
  set L : ℝ := 2 * Real.pi * |x| / R ^ 2 + 1
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  refine ⟨ε / L, div_pos hε hL_pos, fun z hz hdist ↦ ?_⟩
  rw [Complex.dist_eq]
  rw [Real.dist_eq] at hdist
  calc ‖kaufmanFourierSum ℓ R x z - kaufmanFourierSum ℓ R x y‖
      ≤ (2 * Real.pi * |x| / R ^ 2) * |z - y| := norm_kaufmanFourierSum_sub_le hℓ hR x hz hy
    _ ≤ L * |z - y| := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (abs_nonneg _)
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hdist hL_pos
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

/-! ### Step B1: Monotone-Second-Derivative Oscillatory Integral Bound -/

private lemma norm_oscillatory_integral_le_of_monotone_deriv2 {Φ Φ' Φ'' : ℝ → ℝ} {a b m x : ℝ}
    (hab : a ≤ b) (hm_pos : 0 < m) (hx : x ≠ 0)
    (hΦ : ∀ y ∈ Set.Icc a b, HasDerivAt Φ (Φ' y) y)
    (hΦ' : ∀ y ∈ Set.Icc a b, HasDerivAt Φ' (Φ'' y) y)
    (hΦ''_cont : ContinuousOn Φ'' (Set.Icc a b))
    (hm : ∀ y ∈ Set.Icc a b, m ≤ |Φ' y|)
    (hsign : (∀ y ∈ Set.Icc a b, 0 ≤ Φ'' y) ∨ (∀ y ∈ Set.Icc a b, Φ'' y ≤ 0)) :
    ‖∫ y in a..b, eChar x (Φ y)‖ ≤ 2 / (Real.pi * |x| * m) := by
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hΦ_cont : ContinuousOn Φ (Set.Icc a b) :=
    fun y hy ↦ (hΦ y hy).continuousAt.continuousWithinAt
  have hΦ'_cont : ContinuousOn Φ' (Set.Icc a b) :=
    fun y hy ↦ (hΦ' y hy).continuousAt.continuousWithinAt
  have hΦ'_ne : ∀ y ∈ Set.Icc a b, Φ' y ≠ 0 := by
    intro y hy h0
    have := hm y hy
    rw [h0, abs_zero] at this
    linarith
  set c : ℝ := -(2 * Real.pi * x)
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (mul_ne_zero Real.two_pi_pos.ne' hx)
  set κ : ℂ := ((c : ℂ) * Complex.I)⁻¹
  have hκ_norm : ‖κ‖ = (2 * Real.pi * |x|)⁻¹ := by
    dsimp only [κ, c]
    rw [norm_inv, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_neg, abs_mul, abs_of_pos Real.two_pi_pos]
  let g : ℝ → ℝ := fun y ↦ (Φ' y)⁻¹
  let g' : ℝ → ℝ := fun y ↦ -Φ'' y / (Φ' y) ^ 2
  have hg_deriv : ∀ y ∈ Set.Icc a b, HasDerivAt g (g' y) y :=
    fun y hy ↦ (hΦ' y hy).inv (hΦ'_ne y hy)
  have hg'_cont : ContinuousOn g' (Set.Icc a b) :=
    hΦ''_cont.neg.div (hΦ'_cont.pow 2) fun y hy ↦ pow_ne_zero 2 (hΦ'_ne y hy)
  let W : ℝ → ℂ := fun y ↦ κ * (g y : ℂ)
  let W' : ℝ → ℂ := fun y ↦ κ * (g' y : ℂ)
  let E : ℝ → ℂ := fun y ↦ eChar x (Φ y)
  let E' : ℝ → ℂ := fun y ↦ (-(((2 * Real.pi * x * Φ' y : ℝ) : ℂ) * Complex.I)) * E y
  have hW_deriv : ∀ y ∈ Set.uIcc a b, HasDerivAt W (W' y) y := by
    rw [huIcc]
    intro y hy
    exact (hasDerivAt_ofReal_complex (hg_deriv y hy)).const_mul κ
  have hE_deriv : ∀ y ∈ Set.uIcc a b, HasDerivAt E (E' y) y := by
    rw [huIcc]
    intro y hy
    exact hasDerivAt_eChar_comp x (hΦ y hy)
  have hW'_int : IntervalIntegrable W' volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    exact continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hg'_cont)
  have hE'_int : IntervalIntegrable E' volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [huIcc]
    have h1 : ContinuousOn (fun y ↦ -(((2 * Real.pi * x * Φ' y : ℝ) : ℂ) * Complex.I))
        (Set.Icc a b) :=
      ((Complex.continuous_ofReal.comp_continuousOn
        (continuousOn_const.mul hΦ'_cont)).mul continuousOn_const).neg
    have h2 : ContinuousOn E (Set.Icc a b) := by
      have he_cont : Continuous (eChar x) := by unfold eChar; fun_prop
      exact he_cont.comp_continuousOn hΦ_cont
    exact h1.mul h2
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hW_deriv hE_deriv hW'_int hE'_int
  have hlhs : (∫ y in a..b, W y * E' y) = ∫ y in a..b, E y := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [huIcc] at hy
    dsimp only [W, E', κ, g]
    have h1 : -(((2 * Real.pi * x * Φ' y : ℝ) : ℂ) * Complex.I) =
        ((c : ℂ) * Complex.I) * (Φ' y : ℂ) := by
      dsimp only [c]
      push_cast; ring
    rw [h1, Complex.ofReal_inv]
    have hκ_ne : (c : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hc_ne) Complex.I_ne_zero
    have hφ_ne : (Φ' y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hΦ'_ne y hy)
    calc ((c : ℂ) * Complex.I)⁻¹ * (Φ' y : ℂ)⁻¹ * (((c : ℂ) * Complex.I * (Φ' y : ℂ)) * E y)
        = (((c : ℂ) * Complex.I)⁻¹ * ((c : ℂ) * Complex.I)) *
            ((Φ' y : ℂ)⁻¹ * (Φ' y : ℂ)) * E y := by ring
      _ = E y := by rw [inv_mul_cancel₀ hκ_ne, inv_mul_cancel₀ hφ_ne, one_mul, one_mul]
  rw [hlhs] at hibp
  have hga_le : |g a| ≤ m⁻¹ := by
    dsimp only [g]
    rw [abs_inv]
    exact inv_anti₀ hm_pos (hm a ⟨le_rfl, hab⟩)
  have hgb_le : |g b| ≤ m⁻¹ := by
    dsimp only [g]
    rw [abs_inv]
    exact inv_anti₀ hm_pos (hm b ⟨hab, le_rfl⟩)
  have hint_g'_le : ∫ y in a..b, |g' y| ≤ |g b - g a| := by
    have hg'_real_int : IntervalIntegrable g' volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rwa [huIcc]
    rcases hsign with hpos | hneg
    · have heq : ∫ y in a..b, |g' y| = ∫ y in a..b, -g' y := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [huIcc] at hy
        exact abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpos y hy))
          (sq_nonneg _))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y ↦ -g y) (f' := fun y ↦ -g' y)
        (fun y hy ↦ (hg_deriv y (huIcc ▸ hy)).neg) hg'_real_int.neg
      rw [heq, hftc, neg_sub_neg]
      exact (le_abs_self (g a - g b)).trans_eq (abs_sub_comm (g a) (g b))
    · have heq : ∫ y in a..b, |g' y| = ∫ y in a..b, g' y := by
        refine intervalIntegral.integral_congr fun y hy ↦ ?_
        rw [huIcc] at hy
        exact abs_of_nonneg (div_nonneg (neg_nonneg.mpr (hneg y hy)) (sq_nonneg _))
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := g) (f' := g') (fun y hy ↦ hg_deriv y (huIcc ▸ hy)) hg'_real_int
      rw [heq, hftc]
      exact le_abs_self (g b - g a)
  have hnorm_int_W' : ‖∫ y in a..b, W' y * E y‖ ≤ ‖κ‖ * |g b - g a| := by
    calc ‖∫ y in a..b, W' y * E y‖
        ≤ ∫ y in a..b, ‖W' y * E y‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ y in a..b, ‖κ‖ * |g' y| := by
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          dsimp only [W', E]
          rw [norm_mul, norm_eChar, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖κ‖ * ∫ y in a..b, |g' y| := intervalIntegral.integral_const_mul _ _
      _ ≤ ‖κ‖ * |g b - g a| := mul_le_mul_of_nonneg_left hint_g'_le (norm_nonneg κ)
  have hnorm_Wb : ‖W b * E b‖ = ‖κ‖ * |g b| := by
    dsimp only [W, E]
    rw [norm_mul, norm_eChar, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hnorm_Wa : ‖W a * E a‖ = ‖κ‖ * |g a| := by
    dsimp only [W, E]
    rw [norm_mul, norm_eChar, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [hibp]
  calc ‖W b * E b - W a * E a - ∫ y in a..b, W' y * E y‖
      ≤ ‖W b * E b - W a * E a‖ + ‖∫ y in a..b, W' y * E y‖ := norm_sub_le _ _
    _ ≤ ‖W b * E b‖ + ‖W a * E a‖ + ‖∫ y in a..b, W' y * E y‖ := by
        linarith [norm_sub_le (W b * E b) (W a * E a)]
    _ ≤ ‖κ‖ * |g b| + ‖κ‖ * |g a| + ‖κ‖ * |g b - g a| := by
        rw [hnorm_Wb, hnorm_Wa]; linarith
    _ = ‖κ‖ * (|g b| + |g a| + |g b - g a|) := by ring
    _ ≤ ‖κ‖ * (4 * m⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg κ)
        have hsub : |g b - g a| ≤ |g b| + |g a| := abs_sub _ _
        linarith
    _ = 2 / (Real.pi * |x| * m) := by
        rw [hκ_norm]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hx_abs : |x| ≠ 0 := abs_ne_zero.mpr hx
        have hm_ne : m ≠ 0 := hm_pos.ne'
        field_simp
        ring

/-! ### Step B2: Lebesgue `L²` Bound via Euclidean Continuant-Pair Injectivity -/

private lemma norm_oscillatory_integral_wordParam_sub_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {u v : List (CFBlock ℓ)} (hu : 1 ≤ u.length) (hv : 1 ≤ v.length)
    {a b m x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hm_pos : 0 < m) (hx : x ≠ 0)
    (hm : ∀ y ∈ Set.Icc a b,
      m ≤ |1 / ((kaufmanWordDen u : ℝ) + y * (kaufmanWordDenPrev u : ℝ)) ^ 2 -
            1 / ((kaufmanWordDen v : ℝ) + y * (kaufmanWordDenPrev v : ℝ)) ^ 2|) :
    ‖∫ y in a..b, eChar x (kaufmanWordParam u y - kaufmanWordParam v y)‖ ≤
      4 / (Real.pi * |x| * m) := by
  set qu : ℝ := (kaufmanWordDen u : ℝ)
  set qpu : ℝ := (kaufmanWordDenPrev u : ℝ)
  set qv : ℝ := (kaufmanWordDen v : ℝ)
  set qpv : ℝ := (kaufmanWordDenPrev v : ℝ)
  have hqu_pos : 0 < qu := Nat.cast_pos.mpr (kaufmanWordDen_pos u)
  have hqv_pos : 0 < qv := Nat.cast_pos.mpr (kaufmanWordDen_pos v)
  have hqpu_nn : 0 ≤ qpu := Nat.cast_nonneg _
  have hqpv_nn : 0 ≤ qpv := Nat.cast_nonneg _
  let Φ : ℝ → ℝ := fun y ↦ kaufmanWordParam u y - kaufmanWordParam v y
  let Φ'' : ℝ → ℝ := fun y ↦
    -2 * qpu / (qu + y * qpu) ^ 3 - (-2 * qpv / (qv + y * qpv) ^ 3)
  set γu : ℝ := qpu ^ (1 / 3 : ℝ)
  set γv : ℝ := qpv ^ (1 / 3 : ℝ)
  have : 0 ≤ γu := Real.rpow_nonneg hqpu_nn _
  have : 0 ≤ γv := Real.rpow_nonneg hqpv_nn _
  have hγu_cube : γu ^ 3 = qpu := by
    dsimp only [γu]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hqpu_nn]
    norm_num [Real.rpow_one]
  have hγv_cube : γv ^ 3 = qpv := by
    dsimp only [γv]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hqpv_nn]
    norm_num [Real.rpow_one]
  set α : ℝ := γv * qu - γu * qv
  set β : ℝ := γv * qpu - γu * qpv
  let L : ℝ → ℝ := fun y ↦ α + y * β
  have hsign_of_L : ∀ {y : ℝ}, 0 ≤ y →
      (0 ≤ L y → 0 ≤ Φ'' y) ∧ (L y ≤ 0 → Φ'' y ≤ 0) := fun {y} hy ↦ by
    have hdu : 0 < qu + y * qpu := by positivity
    have hdv : 0 < qv + y * qpv := by positivity
    have hL_eq : L y = γv * (qu + y * qpu) - γu * (qv + y * qpv) := by
      dsimp only [L, α, β]; ring
    have hΦ''_eq : Φ'' y = 2 * (qpv * (qu + y * qpu) ^ 3 - qpu * (qv + y * qpv) ^ 3) /
        ((qu + y * qpu) ^ 3 * (qv + y * qpv) ^ 3) := by
      dsimp only [Φ'']
      have : (qu + y * qpu) ^ 3 ≠ 0 := pow_ne_zero 3 hdu.ne'
      have : (qv + y * qpv) ^ 3 ≠ 0 := pow_ne_zero 3 hdv.ne'
      field_simp; ring
    refine ⟨fun hL_nn ↦ ?_, fun hL_np ↦ ?_⟩
    · have hcube := pow_le_pow_left₀ (by positivity) (by linarith [hL_eq] :
        γu * (qv + y * qpv) ≤ γv * (qu + y * qpu)) 3
      rw [mul_pow, mul_pow, hγu_cube, hγv_cube] at hcube
      rw [hΦ''_eq]; exact div_nonneg (by linarith) (by positivity)
    · have hcube := pow_le_pow_left₀ (by positivity) (by linarith [hL_eq] :
        γv * (qu + y * qpu) ≤ γu * (qv + y * qpv)) 3
      rw [mul_pow, mul_pow, hγu_cube, hγv_cube] at hcube
      rw [hΦ''_eq]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hsub_bound : ∀ {a₀ b₀ : ℝ}, a ≤ a₀ → a₀ ≤ b₀ → b₀ ≤ b →
      ((∀ y ∈ Set.Icc a₀ b₀, 0 ≤ L y) ∨ (∀ y ∈ Set.Icc a₀ b₀, L y ≤ 0)) →
      ‖∫ y in a₀..b₀, eChar x (Φ y)‖ ≤ 2 / (Real.pi * |x| * m) := by
    intro a₀ b₀ ha₀ ha₀b₀ hb₀ hLsign
    refine norm_oscillatory_integral_le_of_monotone_deriv2 ha₀b₀ hm_pos hx
      (fun y hy ↦ (hasDerivAt_kaufmanWordParam hℓ hu (ha.trans (ha₀.trans hy.1))).sub
        (hasDerivAt_kaufmanWordParam hℓ hv (ha.trans (ha₀.trans hy.1))))
      (fun y hy ↦ (hasDerivAt_kaufmanWordParam_deriv u (ha.trans (ha₀.trans hy.1))).sub
        (hasDerivAt_kaufmanWordParam_deriv v (ha.trans (ha₀.trans hy.1))))
      ?_ (fun y hy ↦ hm y ⟨ha₀.trans hy.1, hy.2.trans hb₀⟩) ?_
    · have hcont_u : ContinuousOn (fun y ↦ -2 * qpu / (qu + y * qpu) ^ 3) (Set.Icc a₀ b₀) :=
        continuousOn_const.div
          ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).pow 3)
          fun y hy ↦ pow_ne_zero 3 (by have := ha.trans (ha₀.trans hy.1); positivity)
      have hcont_v : ContinuousOn (fun y ↦ -2 * qpv / (qv + y * qpv) ^ 3) (Set.Icc a₀ b₀) :=
        continuousOn_const.div
          ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).pow 3)
          fun y hy ↦ pow_ne_zero 3 (by have := ha.trans (ha₀.trans hy.1); positivity)
      exact hcont_u.sub hcont_v
    · rcases hLsign with hpos | hneg
      · exact Or.inl fun y hy ↦ (hsign_of_L (ha.trans (ha₀.trans hy.1))).1 (hpos y hy)
      · exact Or.inr fun y hy ↦ (hsign_of_L (ha.trans (ha₀.trans hy.1))).2 (hneg y hy)
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp only [intervalIntegral.integral_same, norm_zero]; positivity
  · by_cases hsame : (0 ≤ L a ∧ 0 ≤ L b) ∨ (L a ≤ 0 ∧ L b ≤ 0)
    · have hL_sign : (∀ y ∈ Set.Icc a b, 0 ≤ L y) ∨ (∀ y ∈ Set.Icc a b, L y ≤ 0) := by
        rcases hsame with ⟨hLa, hLb⟩ | ⟨hLa, hLb⟩
        · refine Or.inl fun y hy ↦ ?_
          have : (b - a) * L y = (b - y) * L a + (y - a) * L b := by dsimp only [L]; ring
          have hnn := add_nonneg (mul_nonneg (sub_nonneg.mpr hy.2) hLa)
            (mul_nonneg (sub_nonneg.mpr hy.1) hLb)
          nlinarith
        · refine Or.inr fun y hy ↦ ?_
          have : (b - a) * L y = (b - y) * L a + (y - a) * L b := by dsimp only [L]; ring
          have hnp := add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.2) hLa)
            (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1) hLb)
          nlinarith
      have hpos_den : 0 < Real.pi * |x| * m := by have := abs_pos.mpr hx; positivity
      exact (hsub_bound le_rfl hab le_rfl hL_sign).trans
        (div_le_div_of_nonneg_right (by norm_num) hpos_den.le)
    · have hβ_ne : β ≠ 0 := by
        intro hβ0
        have heq : L a = L b := by dsimp only [L]; rw [hβ0]; ring
        rcases le_total 0 (L a) with h0 | h0
        · exact hsame (Or.inl ⟨h0, heq ▸ h0⟩)
        · exact hsame (Or.inr ⟨h0, heq ▸ h0⟩)
      set c : ℝ := -α / β
      have hLy : ∀ y, L y = β * (y - c) := fun y ↦ by dsimp only [L, c]; field_simp; ring
      have hac_cb : a ≤ c ∧ c ≤ b := by
        have := hLy a; have := hLy b
        rcases lt_trichotomy β 0 with hβ_neg | hβ0 | hβ_pos
        · by_contra hnot
          rcases le_or_gt a c with hac | hca
          · have hbc : b < c := lt_of_not_ge fun hcb ↦ hnot ⟨hac, hcb⟩
            exact hsame (Or.inl ⟨by nlinarith, by nlinarith⟩)
          · exact hsame (Or.inr ⟨by nlinarith, by nlinarith⟩)
        · exact absurd hβ0 hβ_ne
        · by_contra hnot
          rcases le_or_gt a c with hac | hca
          · have hbc : b < c := lt_of_not_ge fun hcb ↦ hnot ⟨hac, hcb⟩
            exact hsame (Or.inr ⟨by nlinarith, by nlinarith⟩)
          · exact hsame (Or.inl ⟨by nlinarith, by nlinarith⟩)
      have hsign_ac : (∀ y ∈ Set.Icc a c, 0 ≤ L y) ∨ (∀ y ∈ Set.Icc a c, L y ≤ 0) := by
        rcases le_total 0 β with hβ | hβ
        · exact Or.inr fun y hy ↦ by
            rw [hLy y]; exact mul_nonpos_of_nonneg_of_nonpos hβ (by linarith [hy.2])
        · exact Or.inl fun y hy ↦ by
            rw [hLy y]; exact mul_nonneg_of_nonpos_of_nonpos hβ (by linarith [hy.2])
      have hsign_cb : (∀ y ∈ Set.Icc c b, 0 ≤ L y) ∨ (∀ y ∈ Set.Icc c b, L y ≤ 0) := by
        rcases le_total 0 β with hβ | hβ
        · exact Or.inl fun y hy ↦ by rw [hLy y]; exact mul_nonneg hβ (by linarith [hy.1])
        · exact Or.inr fun y hy ↦ by
            rw [hLy y]; exact mul_nonpos_of_nonpos_of_nonneg hβ (by linarith [hy.1])
      have hE_cont : ContinuousOn (fun y ↦ eChar x (Φ y)) (Set.Icc a b) := by
        have he_cont : Continuous (eChar x) := by unfold eChar; fun_prop
        have hΦ_cont : ContinuousOn Φ (Set.Icc a b) := fun y hy ↦
          ((hasDerivAt_kaufmanWordParam hℓ hu (ha.trans hy.1)).sub
            (hasDerivAt_kaufmanWordParam hℓ hv (ha.trans hy.1))).continuousAt.continuousWithinAt
        exact he_cont.comp_continuousOn hΦ_cont
      have hint_ac : IntervalIntegrable (fun y ↦ eChar x (Φ y)) volume a c :=
        (hE_cont.mono (by
          rw [Set.uIcc_of_le hac_cb.1]
          exact Set.Icc_subset_Icc_right hac_cb.2)).intervalIntegrable
      have hint_cb : IntervalIntegrable (fun y ↦ eChar x (Φ y)) volume c b :=
        (hE_cont.mono (by
          rw [Set.uIcc_of_le hac_cb.2]
          exact Set.Icc_subset_Icc_left hac_cb.1)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_ac hint_cb]
      calc ‖(∫ y in a..c, eChar x (Φ y)) + ∫ y in c..b, eChar x (Φ y)‖
          ≤ ‖∫ y in a..c, eChar x (Φ y)‖ + ‖∫ y in c..b, eChar x (Φ y)‖ := norm_add_le _ _
        _ ≤ 2 / (Real.pi * |x| * m) + 2 / (Real.pi * |x| * m) :=
            add_le_add (hsub_bound le_rfl hac_cb.1 hac_cb.2 hsign_ac)
              (hsub_bound hac_cb.1 hac_cb.2 le_rfl hsign_cb)
        _ = 4 / (Real.pi * |x| * m) := by ring

private lemma wordParam_deriv_sub_lower_bound {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R : ℝ} (hR : 1 ≤ R)
    {u v : List (CFBlock ℓ)} (hu : u ∈ kaufmanStoppingCut ℓ R)
    (hv : v ∈ kaufmanStoppingCut ℓ R) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |((kaufmanWordDen v : ℝ) - kaufmanWordDen u) +
        y * ((kaufmanWordDenPrev v : ℝ) - kaufmanWordDenPrev u)| /
      (8 * (kaufmanScaleFactor ℓ : ℝ) ^ 4 * R ^ 3) ≤
      |1 / ((kaufmanWordDen u : ℝ) + y * (kaufmanWordDenPrev u : ℝ)) ^ 2 -
        1 / ((kaufmanWordDen v : ℝ) + y * (kaufmanWordDenPrev v : ℝ)) ^ 2| := by
  have : 0 < R := by linarith
  obtain ⟨_, _, hqu_ge, hqu_le, _, hqpu_lt⟩ := mem_kaufmanStoppingCut_bounds hℓ hR hu
  obtain ⟨_, _, hqv_ge, hqv_le, _, hqpv_lt⟩ := mem_kaufmanStoppingCut_bounds hℓ hR hv
  set B : ℝ := (kaufmanScaleFactor ℓ : ℝ)
  have hB_pos : 0 < B := by have := two_le_kaufmanScaleFactor ℓ; dsimp only [B]; positivity
  set qu : ℝ := (kaufmanWordDen u : ℝ)
  set qpu : ℝ := (kaufmanWordDenPrev u : ℝ)
  set qv : ℝ := (kaufmanWordDen v : ℝ)
  set qpv : ℝ := (kaufmanWordDenPrev v : ℝ)
  have hqpu_le : qpu ≤ B * R := le_trans (Nat.cast_le.mpr hqpu_lt.le) hqu_le
  have hqpv_le : qpv ≤ B * R := le_trans (Nat.cast_le.mpr hqpv_lt.le) hqv_le
  have hqpu_nn : 0 ≤ qpu := Nat.cast_nonneg _
  have hqpv_nn : 0 ≤ qpv := Nat.cast_nonneg _
  have hdu_ge : R ≤ qu + y * qpu := by nlinarith [hy.1]
  have hdv_ge : R ≤ qv + y * qpv := by nlinarith [hy.1]
  have hdu_le : qu + y * qpu ≤ 2 * B * R := by nlinarith [hy.2]
  have hdv_le : qv + y * qpv ≤ 2 * B * R := by nlinarith [hy.2]
  have hsum_ge : 2 * R ≤ (qv + qu) + y * (qpv + qpu) := by nlinarith [hy.1]
  have hprod_le : (qu + y * qpu) ^ 2 * (qv + y * qpv) ^ 2 ≤ 16 * B ^ 4 * R ^ 4 := by
    calc (qu + y * qpu) ^ 2 * (qv + y * qpv) ^ 2
        ≤ (2 * B * R) ^ 2 * (2 * B * R) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) hdu_le 2)
            (pow_le_pow_left₀ (by linarith) hdv_le 2) (by positivity) (by positivity)
      _ = 16 * B ^ 4 * R ^ 4 := by ring
  have hid : 1 / (qu + y * qpu) ^ 2 - 1 / (qv + y * qpv) ^ 2 =
      (((qv - qu) + y * (qpv - qpu)) * ((qv + qu) + y * (qpv + qpu))) /
        ((qu + y * qpu) ^ 2 * (qv + y * qpv) ^ 2) := by
    have h1 : qu + y * qpu ≠ 0 := by linarith
    have h2 : qv + y * qpv ≠ 0 := by linarith
    field_simp [h1, h2]; ring
  have hsum_pos : 0 < (qv + qu) + y * (qpv + qpu) := by linarith
  have hprod_pos : 0 < (qu + y * qpu) ^ 2 * (qv + y * qpv) ^ 2 := by
    have : 0 < qu + y * qpu := by linarith
    have : 0 < qv + y * qpv := by linarith
    positivity
  rw [hid, abs_div, abs_mul, abs_of_pos hsum_pos, abs_of_pos hprod_pos]
  calc |(qv - qu) + y * (qpv - qpu)| / (8 * B ^ 4 * R ^ 3)
      = (|(qv - qu) + y * (qpv - qpu)| * (2 * R)) / (16 * B ^ 4 * R ^ 4) := by
        field_simp; ring
    _ ≤ (|(qv - qu) + y * (qpv - qpu)| * ((qv + qu) + y * (qpv + qpu))) /
          ((qu + y * qpu) ^ 2 * (qv + y * qpv) ^ 2) :=
        div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)) hprod_pos hprod_le

private lemma one_le_abs_cast_sub_of_ne {m n : ℕ} (h : m ≠ n) :
    (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hle : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [abs_of_nonpos (by linarith)]; linarith
  · have hle : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    rw [abs_of_nonneg (by linarith)]; linarith

private lemma clamp_unit_diff_le (y₀ : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    min 1 (max 0 (y₀ + η)) - min 1 (max 0 (y₀ - η)) ≤ 2 * η := by
  rcases le_total (y₀ + η) 0 with h1 | h1
  · rw [max_eq_left h1, min_eq_right zero_le_one]
    linarith [le_min zero_le_one (le_max_left 0 (y₀ - η))]
  · rw [max_eq_right h1]
    rcases le_total (y₀ - η) 0 with h2 | h2
    · rw [max_eq_left h2, min_eq_right zero_le_one]; linarith [min_le_right 1 (y₀ + η)]
    · rw [max_eq_right h2]
      rcases le_total 1 (y₀ - η) with h3 | h3
      · rw [min_eq_left h3, min_eq_left (by linarith)]; linarith
      · rw [min_eq_right h3]; linarith [min_le_right 1 (y₀ + η)]

private lemma norm_offDiag_wordParam_integral_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {R : ℝ} (hR : 1 ≤ R)
    {x : ℝ} (hx : x ≠ 0) {u v : List (CFBlock ℓ)}
    (hu : u ∈ kaufmanStoppingCut ℓ R) (hv : v ∈ kaufmanStoppingCut ℓ R) (hne : u ≠ v) :
    ‖∫ y in (0 : ℝ)..1, eChar x (kaufmanWordParam u y - kaufmanWordParam v y)‖ ≤
      24 * (kaufmanScaleFactor ℓ : ℝ) ^ 2 * (R ^ 3 / |x|) ^ (1 / 2 : ℝ) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have : 0 < R := by linarith
  have : 0 < |x| := abs_pos.mpr hx
  have hu1 : 1 ≤ u.length := (mem_kaufmanStoppingCut_bounds hℓ hR hu).1
  have hv1 : 1 ≤ v.length := (mem_kaufmanStoppingCut_bounds hℓ hR hv).1
  set B : ℝ := (kaufmanScaleFactor ℓ : ℝ)
  have hB_pos : 0 < B := by have := two_le_kaufmanScaleFactor ℓ; dsimp only [B]; positivity
  set η : ℝ := B ^ 2 * (R ^ 3 / |x|) ^ (1 / 2 : ℝ)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_sq : η ^ 2 = B ^ 4 * R ^ 3 / |x| := by
    dsimp only [η]
    rw [mul_pow, ← pow_mul, ← Real.rpow_natCast ((R ^ 3 / |x|) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_one]; ring
  have h24_eq : 24 * η = 24 * B ^ 2 * (R ^ 3 / |x|) ^ (1 / 2 : ℝ) := by dsimp only [η]; ring
  rw [← h24_eq]
  by_cases hη_ge1 : 1 ≤ η
  · calc ‖∫ y in (0 : ℝ)..1, eChar x (kaufmanWordParam u y - kaufmanWordParam v y)‖
        ≤ ∫ y in (0 : ℝ)..1, ‖eChar x (kaufmanWordParam u y - kaufmanWordParam v y)‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = 1 := by simp [norm_eChar]
      _ ≤ 24 * η := by linarith
  · push Not at hη_ge1
    set qu : ℝ := (kaufmanWordDen u : ℝ)
    set qpu : ℝ := (kaufmanWordDenPrev u : ℝ)
    set qv : ℝ := (kaufmanWordDen v : ℝ)
    set qpv : ℝ := (kaufmanWordDenPrev v : ℝ)
    by_cases hqp_eq : kaufmanWordDenPrev u = kaufmanWordDenPrev v
    · have hq_ne : kaufmanWordDen u ≠ kaufmanWordDen v := fun hq_eq ↦
        kaufman_wordDen_pair_ne_of_ne hℓ1 hu1 hv1 hne (Prod.ext hq_eq hqp_eq)
      have hdiff_ge1 : (1 : ℝ) ≤ |qv - qu| := one_le_abs_cast_sub_of_ne hq_ne.symm
      have hm : ∀ y ∈ Set.Icc (0 : ℝ) 1,
          1 / (8 * B ^ 4 * R ^ 3) ≤ |1 / (qu + y * qpu) ^ 2 - 1 / (qv + y * qpv) ^ 2| := by
        intro y hy
        have hqp_r : qpv = qpu := congrArg Nat.cast hqp_eq.symm
        have hnum : (1 : ℝ) ≤ |(qv - qu) + y * (qpv - qpu)| := by
          rw [hqp_r, sub_self, mul_zero, add_zero]; exact hdiff_ge1
        exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (wordParam_deriv_sub_lower_bound hℓ hR hu hv hy)
      have hosc := norm_oscillatory_integral_wordParam_sub_le hℓ1 hu1 hv1 le_rfl zero_le_one
        (by positivity) hx hm
      calc ‖∫ y in (0 : ℝ)..1, eChar x (kaufmanWordParam u y - kaufmanWordParam v y)‖
          ≤ 4 / (Real.pi * |x| * (1 / (8 * B ^ 4 * R ^ 3))) := hosc
        _ = (32 / Real.pi) * η ^ 2 := by
            have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
            rw [hη_sq]; field_simp; ring
        _ ≤ 11 * η ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg η)
            rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
        _ ≤ 24 * η := by nlinarith
    · have hqpv_sub_ge1 : (1 : ℝ) ≤ |qpv - qpu| := one_le_abs_cast_sub_of_ne (Ne.symm hqp_eq)
      have hqpv_ne : qpv - qpu ≠ 0 := by intro h0; rw [h0, abs_zero] at hqpv_sub_ge1; linarith
      set y₀ : ℝ := -(qv - qu) / (qpv - qpu)
      have hlin_ge : ∀ y : ℝ, |y - y₀| ≤ |(qv - qu) + y * (qpv - qpu)| := fun y ↦ by
        have hid : (qv - qu) + y * (qpv - qpu) = (qpv - qpu) * (y - y₀) := by
          dsimp only [y₀]; field_simp; ring
        rw [hid, abs_mul]
        simpa using mul_le_mul_of_nonneg_right hqpv_sub_ge1 (abs_nonneg (y - y₀))
      set t₁ : ℝ := min 1 (max 0 (y₀ - η))
      set t₂ : ℝ := min 1 (max 0 (y₀ + η))
      have ht₁_0 : 0 ≤ t₁ := le_min zero_le_one (le_max_left _ _)
      have ht₁_t₂ : t₁ ≤ t₂ := min_le_min le_rfl (max_le_max le_rfl (by linarith))
      have ht₂_1 : t₂ ≤ 1 := min_le_left _ _
      let G : ℝ → ℂ := fun y ↦ eChar x (kaufmanWordParam u y - kaufmanWordParam v y)
      have hG_cont : ContinuousOn G (Set.Icc 0 1) := by
        have he_cont : Continuous (eChar x) := by unfold eChar; fun_prop
        exact he_cont.comp_continuousOn fun y hy ↦
          ((hasDerivAt_kaufmanWordParam hℓ1 hu1 hy.1).sub
            (hasDerivAt_kaufmanWordParam hℓ1 hv1 hy.1)).continuousAt.continuousWithinAt
      have hint_01 : IntervalIntegrable G volume 0 t₁ :=
        (hG_cont.mono (by
          rw [Set.uIcc_of_le ht₁_0]
          exact Set.Icc_subset_Icc_right (ht₁_t₂.trans ht₂_1))).intervalIntegrable
      have hint_12 : IntervalIntegrable G volume t₁ t₂ :=
        (hG_cont.mono (by
          rw [Set.uIcc_of_le ht₁_t₂]
          exact Set.Icc_subset_Icc ht₁_0 ht₂_1)).intervalIntegrable
      have hint_21 : IntervalIntegrable G volume t₂ 1 :=
        (hG_cont.mono (by
          rw [Set.uIcc_of_le ht₂_1]
          exact Set.Icc_subset_Icc_left (ht₁_0.trans ht₁_t₂))).intervalIntegrable
      have hmid : ‖∫ y in t₁..t₂, G y‖ ≤ 2 * η := by
        calc ‖∫ y in t₁..t₂, G y‖
            ≤ ∫ y in t₁..t₂, ‖G y‖ := intervalIntegral.norm_integral_le_integral_norm ht₁_t₂
          _ = t₂ - t₁ := by simp [G, norm_eChar]
          _ ≤ 2 * η := clamp_unit_diff_le y₀ hη_pos.le
      have houter : ∀ {a₀ b₀ : ℝ}, 0 ≤ a₀ → a₀ ≤ b₀ → b₀ ≤ 1 →
          (∀ y ∈ Set.Icc a₀ b₀, η ≤ |y - y₀|) → ‖∫ y in a₀..b₀, G y‖ ≤ 11 * η := by
        intro a₀ b₀ ha₀ hab₀ hb₀ hdist
        have hm : ∀ y ∈ Set.Icc a₀ b₀,
            η / (8 * B ^ 4 * R ^ 3) ≤ |1 / (qu + y * qpu) ^ 2 - 1 / (qv + y * qpv) ^ 2| :=
          fun y hy ↦ (div_le_div_of_nonneg_right
            ((hdist y hy).trans (hlin_ge y)) (by positivity)).trans
            (wordParam_deriv_sub_lower_bound hℓ hR hu hv ⟨ha₀.trans hy.1, hy.2.trans hb₀⟩)
        have hosc := norm_oscillatory_integral_wordParam_sub_le hℓ1 hu1 hv1 ha₀ hab₀
          (by positivity) hx hm
        calc ‖∫ y in a₀..b₀, G y‖
            ≤ 4 / (Real.pi * |x| * (η / (8 * B ^ 4 * R ^ 3))) := hosc
          _ = (32 / Real.pi) * η := by
              have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
              have hη_ne : η ≠ 0 := hη_pos.ne'
              have hBR : B ^ 4 * R ^ 3 = η ^ 2 * |x| := by rw [hη_sq]; field_simp
              field_simp; linear_combination 32 * hBR
          _ ≤ 11 * η := by
              refine mul_le_mul_of_nonneg_right ?_ hη_pos.le
              rw [div_le_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
      have hleft : ‖∫ y in (0 : ℝ)..t₁, G y‖ ≤ 11 * η := by
        rcases eq_or_lt_of_le ht₁_0 with h0 | hpos
        · rw [← h0, intervalIntegral.integral_same, norm_zero]; positivity
        · have ht₁_ub : t₁ ≤ y₀ - η := by
            have hmax_pos : 0 < max 0 (y₀ - η) := lt_of_lt_of_le hpos (min_le_right _ _)
            have hy₀_pos : 0 < y₀ - η := by
              by_contra hle; push Not at hle
              rw [max_eq_left hle] at hmax_pos; exact lt_irrefl 0 hmax_pos
            exact (min_le_right _ _).trans (by rw [max_eq_right hy₀_pos.le])
          exact houter le_rfl ht₁_0 (ht₁_t₂.trans ht₂_1) fun y hy ↦ by
            rw [abs_sub_comm]
            exact (by linarith [hy.2, ht₁_ub] : η ≤ y₀ - y).trans (le_abs_self _)
      have hright : ‖∫ y in t₂..1, G y‖ ≤ 11 * η := by
        rcases eq_or_lt_of_le ht₂_1 with h1 | hlt
        · rw [h1, intervalIntegral.integral_same, norm_zero]; positivity
        · have ht₂_lb : y₀ + η ≤ t₂ := by
            dsimp only [t₂] at hlt ⊢
            have hmax_lt1 : max 0 (y₀ + η) < 1 := by
              by_contra hge; push Not at hge
              rw [min_eq_left hge] at hlt; exact lt_irrefl 1 hlt
            rw [min_eq_right hmax_lt1.le]; exact le_max_right _ _
          exact houter (ht₁_0.trans ht₁_t₂) ht₂_1 le_rfl fun y hy ↦
            (by linarith [hy.1, ht₂_lb] : η ≤ y - y₀).trans (le_abs_self _)
      have hsplit : ∫ y in (0 : ℝ)..1, G y =
          ((∫ y in (0 : ℝ)..t₁, G y) + ∫ y in t₁..t₂, G y) + ∫ y in t₂..1, G y := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint_01.trans hint_12) hint_21,
          ← intervalIntegral.integral_add_adjacent_intervals hint_01 hint_12]
      change ‖∫ y in (0 : ℝ)..1, G y‖ ≤ 24 * η
      rw [hsplit]
      linarith [norm_add_le ((∫ y in (0 : ℝ)..t₁, G y) + ∫ y in t₁..t₂, G y) (∫ y in t₂..1, G y),
        norm_add_le (∫ y in (0 : ℝ)..t₁, G y) (∫ y in t₁..t₂, G y)]

private lemma integral_norm_sq_kaufmanFourierSum_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {ϱ' : ℝ}
    (hϱ' : ϱ' ∈ Set.Ioo (0 : ℝ) 1)
    (hprob : ∀ u : List (CFBlock ℓ), kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ'))
    {R : ℝ} (hR : 1 ≤ R) {x : ℝ} (hx : x ≠ 0) :
    ∫ y in (0 : ℝ)..1, ‖kaufmanFourierSum ℓ R x y‖ ^ 2 ≤
      R ^ (-2 * ϱ') + 24 * (kaufmanScaleFactor ℓ : ℝ) ^ 2 * (R ^ 3 / |x|) ^ (1 / 2 : ℝ) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hR_pos : 0 < R := by linarith
  let U : Finset (List (CFBlock ℓ)) := kaufmanStoppingCut ℓ R
  set K_off : ℝ := 24 * (kaufmanScaleFactor ℓ : ℝ) ^ 2 * (R ^ 3 / |x|) ^ (1 / 2 : ℝ)
  have hK_nn : 0 ≤ K_off := by dsimp only [K_off]; positivity
  have hsq_eq : ∀ y : ℝ, ‖kaufmanFourierSum ℓ R x y‖ ^ 2 =
      ∑ u ∈ U, ∑ v ∈ U, kaufmanWordProb u * kaufmanWordProb v *
        (eChar x (kaufmanWordParam u y - kaufmanWordParam v y)).re := fun y ↦ by
    have h1 : ((‖kaufmanFourierSum ℓ R x y‖ ^ 2 : ℝ) : ℂ) =
        kaufmanFourierSum ℓ R x y * star (kaufmanFourierSum ℓ R x y) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have h2 : kaufmanFourierSum ℓ R x y * star (kaufmanFourierSum ℓ R x y) =
        ∑ u ∈ U, ∑ v ∈ U, ((kaufmanWordProb u * kaufmanWordProb v : ℝ) : ℂ) *
          eChar x (kaufmanWordParam u y - kaufmanWordParam v y) := by
      simp only [kaufmanFourierSum, U, star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      rw [star_mul', RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def]
      calc ((kaufmanWordProb u : ℂ) * eChar x (kaufmanWordParam u y)) *
              ((kaufmanWordProb v : ℂ) * star (eChar x (kaufmanWordParam v y)))
          = ((kaufmanWordProb u : ℂ) * (kaufmanWordProb v : ℂ)) *
              (eChar x (kaufmanWordParam u y) * star (eChar x (kaufmanWordParam v y))) := by ring
        _ = ((kaufmanWordProb u * kaufmanWordProb v : ℝ) : ℂ) *
              eChar x (kaufmanWordParam u y - kaufmanWordParam v y) := by
              rw [eChar_mul_star]; push_cast; ring
    have hre := congrArg Complex.re (h1.trans h2)
    simpa only [Complex.ofReal_re, Complex.re_sum, Complex.re_ofReal_mul] using hre
  have he_cont : Continuous (eChar x) := by unfold eChar; fun_prop
  have hparam_cont : ∀ u ∈ U, ContinuousOn (kaufmanWordParam u) (Set.Icc 0 1) := fun u hu ↦
    fun y hy ↦ (hasDerivAt_kaufmanWordParam hℓ1
      (mem_kaufmanStoppingCut_bounds hℓ hR hu).1 hy.1).continuousAt.continuousWithinAt
  have hpair_int : ∀ u ∈ U, ∀ v ∈ U, IntervalIntegrable
      (fun y ↦ eChar x (kaufmanWordParam u y - kaufmanWordParam v y)) volume 0 1 := by
    intro u hu v hv
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact he_cont.comp_continuousOn ((hparam_cont u hu).sub (hparam_cont v hv))
  have hre_int : ∀ u ∈ U, ∀ v ∈ U, IntervalIntegrable
      (fun y ↦ kaufmanWordProb u * kaufmanWordProb v *
        (eChar x (kaufmanWordParam u y - kaufmanWordParam v y)).re) volume 0 1 := by
    intro u hu v hv
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn
      (he_cont.comp_continuousOn ((hparam_cont u hu).sub (hparam_cont v hv))))
  have hrow_int : ∀ u ∈ U, IntervalIntegrable
      (fun y ↦ ∑ v ∈ U, kaufmanWordProb u * kaufmanWordProb v *
        (eChar x (kaufmanWordParam u y - kaufmanWordParam v y)).re) volume 0 1 := by
    intro u hu
    convert IntervalIntegrable.sum U (fun v hv ↦ hre_int u hu v hv) using 1
    ext y; simp
  have hint_expand : ∫ y in (0 : ℝ)..1, ‖kaufmanFourierSum ℓ R x y‖ ^ 2 =
      ∑ u ∈ U, ∑ v ∈ U, kaufmanWordProb u * kaufmanWordProb v *
        (∫ y in (0 : ℝ)..1, eChar x (kaufmanWordParam u y - kaufmanWordParam v y)).re := by
    rw [intervalIntegral.integral_congr (fun y _ ↦ hsq_eq y),
      intervalIntegral.integral_finsetSum hrow_int]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [intervalIntegral.integral_finsetSum (fun v hv ↦ hre_int u hu v hv)]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.intervalIntegral_re (hpair_int u hu v hv)
  rw [hint_expand]
  have hrow_le : ∀ u ∈ U,
      (∑ v ∈ U, kaufmanWordProb u * kaufmanWordProb v *
        (∫ y in (0 : ℝ)..1, eChar x (kaufmanWordParam u y - kaufmanWordParam v y)).re) ≤
        kaufmanWordProb u * (R ^ (-2 * ϱ') + K_off) := by
    intro u hu
    have hnorm_le :
        (∑ v ∈ U, kaufmanWordProb u * kaufmanWordProb v *
          (∫ y in (0 : ℝ)..1, eChar x (kaufmanWordParam u y - kaufmanWordParam v y)).re) ≤
        ∑ v ∈ U, kaufmanWordProb u * kaufmanWordProb v *
          ‖∫ y in (0 : ℝ)..1, eChar x (kaufmanWordParam u y - kaufmanWordParam v y)‖ :=
      Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
        (mul_nonneg (kaufmanWordProb_nonneg u) (kaufmanWordProb_nonneg v))
    refine hnorm_le.trans ?_
    rw [← Finset.add_sum_erase U _ hu]
    have hdiag : kaufmanWordProb u * kaufmanWordProb u *
        ‖∫ y in (0 : ℝ)..1, eChar x (kaufmanWordParam u y - kaufmanWordParam u y)‖ ≤
        kaufmanWordProb u * R ^ (-2 * ϱ') := by
      simp only [sub_self, eChar_zero_right, intervalIntegral.integral_const, sub_zero, one_smul,
        norm_one, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (kaufmanWordProb_nonneg u)
      calc kaufmanWordProb u
          ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ') := hprob u
        _ ≤ R ^ (-2 * ϱ') :=
            Real.rpow_le_rpow_of_nonpos hR_pos
              (mem_kaufmanStoppingCut_bounds hℓ hR hu).2.2.1 (by linarith [hϱ'.1])
    have hoff : (∑ v ∈ U.erase u, kaufmanWordProb u * kaufmanWordProb v *
          ‖∫ y in (0 : ℝ)..1, eChar x (kaufmanWordParam u y - kaufmanWordParam v y)‖) ≤
        kaufmanWordProb u * K_off := by
      calc (∑ v ∈ U.erase u, kaufmanWordProb u * kaufmanWordProb v *
            ‖∫ y in (0 : ℝ)..1, eChar x (kaufmanWordParam u y - kaufmanWordParam v y)‖)
          ≤ ∑ v ∈ U.erase u, kaufmanWordProb u * kaufmanWordProb v * K_off :=
            Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left
              (norm_offDiag_wordParam_integral_le hℓ hR hx hu (Finset.mem_of_mem_erase hv)
                (Finset.ne_of_mem_erase hv).symm)
              (mul_nonneg (kaufmanWordProb_nonneg u) (kaufmanWordProb_nonneg v))
        _ ≤ ∑ v ∈ U, kaufmanWordProb u * kaufmanWordProb v * K_off :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset u U) fun v _ _ ↦
              mul_nonneg (mul_nonneg (kaufmanWordProb_nonneg u) (kaufmanWordProb_nonneg v)) hK_nn
        _ = kaufmanWordProb u * (∑ v ∈ U, kaufmanWordProb v) * K_off := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = kaufmanWordProb u * K_off := by
            rw [sum_kaufmanWordProb_stoppingCut hℓ1 hR, mul_one]
    linarith
  calc (∑ u ∈ U, ∑ v ∈ U, kaufmanWordProb u * kaufmanWordProb v *
          (∫ y in (0 : ℝ)..1, eChar x (kaufmanWordParam u y - kaufmanWordParam v y)).re)
      ≤ ∑ u ∈ U, kaufmanWordProb u * (R ^ (-2 * ϱ') + K_off) := Finset.sum_le_sum hrow_le
    _ = (∑ u ∈ U, kaufmanWordProb u) * (R ^ (-2 * ϱ') + K_off) := (Finset.sum_mul _ _ _).symm
    _ = R ^ (-2 * ϱ') + K_off := by rw [sum_kaufmanWordProb_stoppingCut hℓ1 hR, one_mul]

/-! ### Step C: Discretization and Frostman Interval Bound -/

private lemma kaufmanMeasure_singleton_eq_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {ϱ' : ℝ}
    (hϱ' : ϱ' ∈ Set.Ioo (0 : ℝ) 1)
    (hprob : ∀ u : List (CFBlock ℓ), kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ'))
    (y : ℝ) : kaufmanMeasure ℓ {y} = 0 := by
  have hprob_μ : IsProbabilityMeasure (kaufmanMeasure ℓ) :=
    isProbabilityMeasure_kaufmanMeasure (by omega)
  have hle := toReal_kaufmanMeasure_Icc_le hℓ hϱ' hprob (le_refl y)
  rw [sub_self, Real.zero_rpow hϱ'.1.ne', mul_zero, Set.Icc_self] at hle
  have h0 : (kaufmanMeasure ℓ {y}).toReal = 0 := le_antisymm hle ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top _ _)

private lemma biUnion_Ioc_div_eq {M : ℕ} (hM : 1 ≤ M) :
    (⋃ k ∈ Finset.range M, Set.Ioc ((k : ℝ) / M) (((k : ℝ) + 1) / M)) = Set.Ioc (0 : ℝ) 1 ∧
      (Finset.range M : Set ℕ).PairwiseDisjoint
        (fun k : ℕ ↦ Set.Ioc ((k : ℝ) / M) (((k : ℝ) + 1) / M)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hunion : ∀ n : ℕ,
      (⋃ k ∈ Finset.range n, Set.Ioc ((k : ℝ) / M) (((k : ℝ) + 1) / M)) =
        Set.Ioc (0 : ℝ) ((n : ℝ) / M) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm, ih,
        Set.Ioc_union_Ioc_eq_Ioc (by positivity)
          (div_le_div_of_nonneg_right (by linarith) hM_pos.le)]
      push_cast; rfl
  refine ⟨by rw [hunion M, div_self hM_pos.ne'], fun j _ k _ hne ↦ ?_⟩
  rw [Function.onFun, Set.disjoint_left]
  intro y hyj hyk
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((j : ℝ) + 1) / M ≤ (k : ℝ) / M :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hM_pos.le
    linarith [hyj.2, hyk.1]
  · have hle : ((k : ℝ) + 1) / M ≤ (j : ℝ) / M :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hM_pos.le
    linarith [hyk.2, hyj.1]

private lemma interval_average_bounds {F : ℝ → ℂ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn F (Set.Icc a b))
    (hnorm : ∀ y ∈ Set.Icc a b, ‖F y‖ ≤ 1)
    (hlip : ∀ y₁ ∈ Set.Icc a b, ∀ y₂ ∈ Set.Icc a b, ‖F y₁ - F y₂‖ ≤ L * |y₁ - y₂|) :
    let δ := b - a
    let A : ℂ := ((δ⁻¹ : ℝ) : ℂ) * ∫ t in a..b, F t
    ‖A‖ ≤ 1 ∧
      (∀ y ∈ Set.Icc a b, ‖F y - A‖ ≤ L * δ) ∧
      δ * ‖A‖ ^ 2 ≤ ∫ t in a..b, ‖F t‖ ^ 2 := by
  intro δ A
  have hδ_pos : 0 < δ := sub_pos.mpr hab
  have huIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
  have hintF : IntervalIntegrable F volume a b := (huIcc ▸ hcont).intervalIntegrable
  let g : ℝ → ℝ := fun t ↦ ‖F t‖
  set m : ℝ := δ⁻¹ * ∫ t in a..b, g t
  have hint_g : IntervalIntegrable g volume a b := (huIcc ▸ hcont.norm).intervalIntegrable
  have hnorm_A_le_m : ‖A‖ ≤ m := by
    dsimp only [A, m, g]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ_pos)]
    exact mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm hab.le) (inv_nonneg.mpr hδ_pos.le)
  have hm_le_one : m ≤ 1 := by
    dsimp only [m]
    have hle : ∫ t in a..b, g t ≤ ∫ _t in a..b, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hab.le hint_g intervalIntegrable_const hnorm
    have hconst : ∫ _t in a..b, (1 : ℝ) = δ := by simp [δ]
    rw [hconst] at hle
    calc δ⁻¹ * ∫ t in a..b, g t
        ≤ δ⁻¹ * δ := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hδ_pos.le)
      _ = 1 := inv_mul_cancel₀ hδ_pos.ne'
  refine ⟨hnorm_A_le_m.trans hm_le_one, fun y hy ↦ ?_, ?_⟩
  · have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
    have hsub_eq : F y - A = ((δ⁻¹ : ℝ) : ℂ) * ∫ t in a..b, (F y - F t) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hintF,
        intervalIntegral.integral_const, Complex.real_smul, Complex.ofReal_inv, mul_sub]
      have hc : (δ : ℂ)⁻¹ * (((b - a : ℝ) : ℂ) * F y) = F y := by
        dsimp only [δ] at hδc
        rw [← mul_assoc, inv_mul_cancel₀ hδc, one_mul]
      rw [hc, ← Complex.ofReal_inv]
    rw [hsub_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ_pos)]
    have hint_diff : IntervalIntegrable (fun t ↦ ‖F y - F t‖) volume a b :=
      (huIcc ▸ (continuousOn_const.sub hcont).norm).intervalIntegrable
    have hle_int : ∫ t in a..b, ‖F y - F t‖ ≤ ∫ _t in a..b, (L * δ) := by
      refine intervalIntegral.integral_mono_on hab.le hint_diff intervalIntegrable_const
        fun t ht ↦ (hlip y hy t ht).trans ?_
      have hL0 : 0 ≤ L := by
        have := (norm_nonneg (F a - F a)).trans (hlip a ⟨le_rfl, hab.le⟩ a ⟨le_rfl, hab.le⟩)
        have h2 := (norm_nonneg (F b - F a)).trans (hlip b ⟨hab.le, le_rfl⟩ a ⟨le_rfl, hab.le⟩)
        rw [abs_of_pos hδ_pos] at h2
        nlinarith
      refine mul_le_mul_of_nonneg_left ?_ hL0
      exact abs_sub_le_iff.mpr ⟨by linarith [hy.2, ht.1], by linarith [ht.2, hy.1]⟩
    have hconst : ∫ _t in a..b, (L * δ) = δ * (L * δ) := by simp [δ]; ring
    calc δ⁻¹ * ‖∫ t in a..b, (F y - F t)‖
        ≤ δ⁻¹ * ∫ t in a..b, ‖F y - F t‖ :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.norm_integral_le_integral_norm hab.le) (inv_nonneg.mpr hδ_pos.le)
      _ ≤ δ⁻¹ * (δ * (L * δ)) :=
          mul_le_mul_of_nonneg_left (hle_int.trans_eq hconst) (inv_nonneg.mpr hδ_pos.le)
      _ = L * δ := by rw [← mul_assoc, inv_mul_cancel₀ hδ_pos.ne', one_mul]
  · have hint_g2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b :=
      (huIcc ▸ (hcont.norm.pow 2)).intervalIntegrable
    have hint_lin : IntervalIntegrable (fun t ↦ (-2 * m) * g t) volume a b :=
      hint_g.const_mul (-2 * m)
    have hsq_nonneg : 0 ≤ ∫ t in a..b, (g t - m) ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun t _ ↦ sq_nonneg _
    have hexp : ∫ t in a..b, (g t - m) ^ 2 = (∫ t in a..b, g t ^ 2) - δ * m ^ 2 := by
      have hcongr : (fun t ↦ (g t - m) ^ 2) = fun t ↦ (g t ^ 2 + (-2 * m) * g t) + m ^ 2 := by
        ext t; ring
      have hint_gm : ∫ t in a..b, g t = δ * m := by
        dsimp only [m]; rw [← mul_assoc, mul_inv_cancel₀ hδ_pos.ne', one_mul]
      rw [hcongr, intervalIntegral.integral_add (hint_g2.add hint_lin) intervalIntegrable_const,
        intervalIntegral.integral_add hint_g2 hint_lin, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, hint_gm]
      simp only [smul_eq_mul]; dsimp only [δ]; ring
    have hAm : ‖A‖ ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (norm_nonneg A) hnorm_A_le_m 2
    nlinarith

private lemma kaufman_discretization_rpow_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {ϱ' : ℝ}
    (hϱ' : ϱ' ∈ Set.Ioo (9 / 10 : ℝ) 1)
    (hprob : ∀ u : List (CFBlock ℓ), kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ'))
    {x : ℝ} (hx16 : 16 ≤ |x|) :
    let X := |x|
    let R := X ^ (1 / 4 : ℝ)
    let M : ℕ := ⌈X ^ (5 / 8 : ℝ)⌉₊
    let δ := (M : ℝ)⁻¹
    let B := (kaufmanScaleFactor ℓ : ℝ)
    let lam := X ^ (-(1 / 64 : ℝ))
    (2 * Real.pi * X / R ^ 2) * δ ≤ 2 * Real.pi * lam ∧
      (8 * B ^ 2 * δ ^ ϱ') *
          (lam ^ (-2 : ℝ) * (M : ℝ) * ∫ t in (0 : ℝ)..1, ‖kaufmanFourierSum ℓ R x t‖ ^ 2) ≤
        16 * B ^ 2 * (1 + 24 * B ^ 2) * lam := by
  intro X R M δ B lam
  have hϱ'01 : ϱ' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hϱ'.1], hϱ'.2⟩
  have hX_pos : 0 < X := by dsimp only [X]; linarith
  have hX_ge1 : 1 ≤ X := by dsimp only [X]; linarith
  have hx_ne : x ≠ 0 := abs_ne_zero.mp hX_pos.ne'
  have hR_ge1 : 1 ≤ R := Real.one_le_rpow hX_ge1 (by norm_num)
  have hX58_ge1 : 1 ≤ X ^ (5 / 8 : ℝ) := Real.one_le_rpow hX_ge1 (by norm_num)
  have hM_ge1_r : 1 ≤ (M : ℝ) := hX58_ge1.trans (Nat.le_ceil _)
  have hM_pos : 0 < (M : ℝ) := by linarith
  have hM_ub : (M : ℝ) ≤ 2 * X ^ (5 / 8 : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ X ^ (5 / 8 : ℝ) by positivity)
    dsimp only [M]; linarith
  refine ⟨?_, ?_⟩
  · have hR2 : R ^ 2 = X ^ (1 / 2 : ℝ) := by
      dsimp only [R]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hX_pos.le]; norm_num
    have hX_div_R2 : X / R ^ 2 = X ^ (1 / 2 : ℝ) := by
      rw [hR2]
      refine (div_eq_iff (by positivity)).mpr ?_
      rw [← Real.rpow_add hX_pos]; norm_num [Real.rpow_one]
    have hδ_le : δ ≤ X ^ (-(5 / 8 : ℝ)) := by
      dsimp only [δ]; rw [Real.rpow_neg hX_pos.le]; exact inv_anti₀ (by positivity) (Nat.le_ceil _)
    calc (2 * Real.pi * X / R ^ 2) * δ
        = 2 * Real.pi * ((X / R ^ 2) * δ) := by ring
      _ ≤ 2 * Real.pi * (X ^ (1 / 2 : ℝ) * X ^ (-(5 / 8 : ℝ))) := by
          rw [hX_div_R2]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hδ_le (by positivity)) Real.two_pi_pos.le
      _ = 2 * Real.pi * X ^ (-(1 / 8 : ℝ)) := by rw [← Real.rpow_add hX_pos]; norm_num
      _ ≤ 2 * Real.pi * lam :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)) Real.two_pi_pos.le
  · have hL2_le : ∫ t in (0 : ℝ)..1, ‖kaufmanFourierSum ℓ R x t‖ ^ 2 ≤
        (1 + 24 * B ^ 2) * X ^ (-(1 / 8 : ℝ)) := by
      have hb2 := integral_norm_sq_kaufmanFourierSum_le hℓ hϱ'01 hprob hR_ge1 hx_ne
      have h1 : R ^ (-2 * ϱ') ≤ X ^ (-(1 / 8 : ℝ)) := by
        dsimp only [R]; rw [← Real.rpow_mul hX_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith [hϱ'.1])
      have h2 : (R ^ 3 / X) ^ (1 / 2 : ℝ) = X ^ (-(1 / 8 : ℝ)) := by
        have hR3 : R ^ 3 = X ^ (3 / 4 : ℝ) := by
          dsimp only [R]; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hX_pos.le]; norm_num
        have hdiv : R ^ 3 / X = X ^ (-(1 / 4 : ℝ)) := by
          rw [hR3, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hX_pos]; norm_num
        rw [hdiv, ← Real.rpow_mul hX_pos.le]; norm_num
      rw [show |x| = X from rfl, h2] at hb2
      linarith
    have hδM : δ ^ ϱ' * (M : ℝ) = (M : ℝ) ^ (1 - ϱ') := by
      calc δ ^ ϱ' * (M : ℝ)
          = (M : ℝ) ^ (-ϱ') * (M : ℝ) ^ (1 : ℝ) := by
            dsimp only [δ]
            rw [Real.inv_rpow hM_pos.le, ← Real.rpow_neg hM_pos.le, Real.rpow_one]
        _ = (M : ℝ) ^ (1 - ϱ') := by rw [← Real.rpow_add hM_pos]; congr 1; ring
    have hM_rpow : (M : ℝ) ^ (1 - ϱ') ≤ 2 * X ^ (1 / 16 : ℝ) := by
      calc (M : ℝ) ^ (1 - ϱ')
          ≤ (M : ℝ) ^ (1 / 10 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hM_ge1_r (by linarith [hϱ'.1])
        _ ≤ (2 * X ^ (5 / 8 : ℝ)) ^ (1 / 10 : ℝ) :=
            Real.rpow_le_rpow hM_pos.le hM_ub (by norm_num)
        _ = (2 : ℝ) ^ (1 / 10 : ℝ) * (X ^ (5 / 8 : ℝ)) ^ (1 / 10 : ℝ) :=
            Real.mul_rpow zero_le_two (by positivity)
        _ = (2 : ℝ) ^ (1 / 10 : ℝ) * X ^ (1 / 16 : ℝ) := by
            rw [← Real.rpow_mul hX_pos.le]; norm_num
        _ ≤ 2 * X ^ (1 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq
                (Real.rpow_one 2))
              (by positivity)
    have hlam_m2 : lam ^ (-2 : ℝ) = X ^ (1 / 32 : ℝ) := by
      dsimp only [lam]; rw [← Real.rpow_mul hX_pos.le]; norm_num
    have hexp_comb : X ^ (1 / 16 : ℝ) * X ^ (1 / 32 : ℝ) * X ^ (-(1 / 8 : ℝ)) ≤ lam := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
      exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num)
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖kaufmanFourierSum ℓ R x t‖ ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    calc (8 * B ^ 2 * δ ^ ϱ') *
            (lam ^ (-2 : ℝ) * (M : ℝ) * ∫ t in (0 : ℝ)..1, ‖kaufmanFourierSum ℓ R x t‖ ^ 2)
        = 8 * B ^ 2 * (δ ^ ϱ' * (M : ℝ)) * lam ^ (-2 : ℝ) *
            ∫ t in (0 : ℝ)..1, ‖kaufmanFourierSum ℓ R x t‖ ^ 2 := by ring
      _ = 8 * B ^ 2 * (M : ℝ) ^ (1 - ϱ') * X ^ (1 / 32 : ℝ) *
            ∫ t in (0 : ℝ)..1, ‖kaufmanFourierSum ℓ R x t‖ ^ 2 := by rw [hδM, hlam_m2]
      _ ≤ 8 * B ^ 2 * (2 * X ^ (1 / 16 : ℝ)) * X ^ (1 / 32 : ℝ) *
            ((1 + 24 * B ^ 2) * X ^ (-(1 / 8 : ℝ))) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hM_rpow (by positivity)) (by positivity))
            hL2_le hint_nn (by positivity)
      _ = 16 * B ^ 2 * (1 + 24 * B ^ 2) *
            (X ^ (1 / 16 : ℝ) * X ^ (1 / 32 : ℝ) * X ^ (-(1 / 8 : ℝ))) := by ring
      _ ≤ 16 * B ^ 2 * (1 + 24 * B ^ 2) * lam :=
          mul_le_mul_of_nonneg_left hexp_comb (by positivity)

private lemma norm_fourier_kaufmanMeasure_le_of_sixteen_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {ϱ' : ℝ}
    (hϱ' : ϱ' ∈ Set.Ioo (9 / 10 : ℝ) 1)
    (hprob : ∀ u : List (CFBlock ℓ), kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ'))
    {x : ℝ} (hx16 : 16 ≤ |x|) :
    ‖∫ ξ in Set.Icc (0 : ℝ) 1, eChar x ξ ∂(kaufmanMeasure ℓ)‖ ≤
      (2 * Real.pi + 1 +
        16 * (kaufmanScaleFactor ℓ : ℝ) ^ 2 * (1 + 24 * (kaufmanScaleFactor ℓ : ℝ) ^ 2)) *
        |x| ^ (-(1 / 64 : ℝ)) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hϱ'01 : ϱ' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hϱ'.1], hϱ'.2⟩
  set μ : Measure ℝ := kaufmanMeasure ℓ
  have hprob_μ : IsProbabilityMeasure μ := isProbabilityMeasure_kaufmanMeasure hℓ1
  set B : ℝ := (kaufmanScaleFactor ℓ : ℝ)
  set X : ℝ := |x|
  have hX_ge1 : 1 ≤ X := by linarith
  set R : ℝ := X ^ (1 / 4 : ℝ)
  have hR_ge1 : 1 ≤ R := Real.one_le_rpow hX_ge1 (by norm_num)
  let M : ℕ := ⌈X ^ (5 / 8 : ℝ)⌉₊
  have hM_ge1_r : 1 ≤ (M : ℝ) := (Real.one_le_rpow hX_ge1 (by norm_num)).trans (Nat.le_ceil _)
  have hM_ge1 : 1 ≤ M := by exact_mod_cast hM_ge1_r
  have hM_pos : 0 < (M : ℝ) := by linarith
  set δ : ℝ := (M : ℝ)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hM_pos
  set L : ℝ := 2 * Real.pi * X / R ^ 2
  set lam : ℝ := X ^ (-(1 / 64 : ℝ))
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  let F : ℝ → ℂ := kaufmanFourierSum ℓ R x
  have hF_int : Integrable F μ := integrable_kaufmanFourierSum hℓ1 R x
  have hF_cont : ContinuousOn F (Set.Ici 0) := continuousOn_kaufmanFourierSum hℓ hR_ge1 x
  let aPt : ℕ → ℝ := fun k ↦ (k : ℝ) / M
  let I : ℕ → Set ℝ := fun k ↦ Set.Ioc (aPt k) (aPt (k + 1))
  let A : ℕ → ℂ := fun k ↦ ((δ⁻¹ : ℝ) : ℂ) * ∫ t in aPt k..aPt (k + 1), F t
  have haPt_sub : ∀ k : ℕ, aPt (k + 1) - aPt k = δ := fun k ↦ by
    dsimp only [aPt, δ]; push_cast; ring
  have haPt_lt : ∀ k : ℕ, aPt k < aPt (k + 1) := fun k ↦ by linarith [haPt_sub k]
  obtain ⟨hunion_Ioc, hpdisj_Ioc⟩ := biUnion_Ioc_div_eq hM_ge1
  have hI_eq : ∀ k : ℕ, I k = Set.Ioc ((k : ℝ) / M) (((k : ℝ) + 1) / M) := fun k ↦ by
    dsimp only [I, aPt]; push_cast; rfl
  have hunion_I : (⋃ k ∈ Finset.range M, I k) = Set.Ioc (0 : ℝ) 1 := by
    simpa only [← hI_eq] using hunion_Ioc
  have hpdisj_I : (Finset.range M : Set ℕ).PairwiseDisjoint I := by
    simpa only [← hI_eq] using hpdisj_Ioc
  have hIcc_split : Set.Icc (0 : ℝ) 1 = {0} ∪ Set.Ioc (0 : ℝ) 1 := by
    ext y
    simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun ⟨h0, h1⟩ ↦ (eq_or_lt_of_le h0).imp Eq.symm fun hp ↦ ⟨hp, h1⟩,
      fun h ↦ h.elim (fun hy ↦ ⟨hy.ge, hy.le.trans zero_le_one⟩) fun ⟨h0, h1⟩ ↦ ⟨h0.le, h1⟩⟩
  have hint_decomp : ∫ ξ in Set.Icc (0 : ℝ) 1, eChar x ξ ∂μ =
      ∑ k ∈ Finset.range M, ∫ y in I k, F y ∂μ := by
    rw [setIntegral_Icc_kaufmanMeasure hℓ1, integral_eChar_kaufmanMeasure_eq hℓ1 hR_ge1 x,
      hIcc_split, setIntegral_union (by simp) measurableSet_Ioc
        hF_int.integrableOn hF_int.integrableOn,
      setIntegral_measure_zero _ (kaufmanMeasure_singleton_eq_zero hℓ hϱ'01 hprob 0), zero_add,
      ← hunion_I, integral_biUnion_finset (Finset.range M) (fun _ _ ↦ measurableSet_Ioc)
        hpdisj_I (fun _ _ ↦ hF_int.integrableOn)]
  have hsum_μ_le1 : ∑ k ∈ Finset.range M, μ.real (I k) ≤ 1 := by
    rw [← measureReal_biUnion_finset hpdisj_I (fun _ _ ↦ measurableSet_Ioc), hunion_I]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])
  have hterm_le : ∀ k ∈ Finset.range M,
      ‖∫ y in I k, F y ∂μ‖ ≤ L * δ * μ.real (I k) + μ.real (I k) * lam +
        (8 * B ^ 2 * δ ^ ϱ') *
          (lam ^ (-2 : ℝ) * (M : ℝ) * ∫ t in aPt k..aPt (k + 1), ‖F t‖ ^ 2) := by
    intro k _
    have hk0 : 0 ≤ aPt k := by dsimp only [aPt]; positivity
    have hcont_k : ContinuousOn F (Set.Icc (aPt k) (aPt (k + 1))) :=
      hF_cont.mono fun y hy ↦ hk0.trans hy.1
    have havg := interval_average_bounds (L := L) (hab := haPt_lt k) hcont_k
      (fun y _ ↦ norm_kaufmanFourierSum_le_one hℓ1 hR_ge1 x y)
      (fun y₁ hy₁ y₂ hy₂ ↦ norm_kaufmanFourierSum_sub_le hℓ hR_ge1 x
        (hk0.trans hy₁.1) (hk0.trans hy₂.1))
    simp only [haPt_sub k] at havg
    obtain ⟨hA_le1, hlip_A, hcs_A⟩ := havg
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ A k) (I k) μ :=
      integrableOn_const (hs := measure_ne_top μ _)
    have hF_split : ∫ y in I k, F y ∂μ =
        (∫ y in I k, (F y - A k) ∂μ) + ∫ _ in I k, A k ∂μ := by
      calc ∫ y in I k, F y ∂μ
          = ∫ y in I k, (F y - A k + A k) ∂μ := by simp only [sub_add_cancel]
        _ = (∫ y in I k, (F y - A k) ∂μ) + ∫ _ in I k, A k ∂μ :=
            integral_add (hF_int.integrableOn.sub hconst_int) hconst_int
    have herr_lip : ‖∫ y in I k, (F y - A k) ∂μ‖ ≤ L * δ * μ.real (I k) :=
      norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _)
        fun y hy ↦ hlip_A y ⟨hy.1.le, hy.2⟩
    have herr_avg : ‖∫ _ in I k, A k ∂μ‖ = μ.real (I k) * ‖A k‖ := by
      rw [setIntegral_const, norm_smul, Real.norm_of_nonneg measureReal_nonneg]
    have hμ_Ik_le : μ.real (I k) ≤ 8 * B ^ 2 * δ ^ ϱ' := by
      calc μ.real (I k)
          ≤ μ.real (Set.Icc (aPt k) (aPt (k + 1))) := measureReal_mono Set.Ioc_subset_Icc_self
        _ = (μ (Set.Icc (aPt k) (aPt (k + 1)))).toReal := measureReal_def _ _
        _ ≤ 8 * B ^ 2 * δ ^ ϱ' := by
            simpa only [haPt_sub k] using toReal_kaufmanMeasure_Icc_le hℓ hϱ'01 hprob (haPt_lt k).le
    have hint_sq_nn : 0 ≤ ∫ t in aPt k..aPt (k + 1), ‖F t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (haPt_lt k).le fun _ _ ↦ sq_nonneg _
    have hA_cases : μ.real (I k) * ‖A k‖ ≤ μ.real (I k) * lam +
        (8 * B ^ 2 * δ ^ ϱ') *
          (lam ^ (-2 : ℝ) * (M : ℝ) * ∫ t in aPt k..aPt (k + 1), ‖F t‖ ^ 2) := by
      by_cases hle_lam : ‖A k‖ ≤ lam
      · have h1 := mul_le_mul_of_nonneg_left hle_lam (measureReal_nonneg (μ := μ) (s := I k))
        have h2 : 0 ≤ (8 * B ^ 2 * δ ^ ϱ') *
            (lam ^ (-2 : ℝ) * (M : ℝ) * ∫ t in aPt k..aPt (k + 1), ‖F t‖ ^ 2) := by positivity
        linarith
      · push Not at hle_lam
        have h1_le_sq : 1 ≤ lam ^ (-2 : ℝ) * ‖A k‖ ^ 2 := by
          have hsq : lam ^ 2 ≤ ‖A k‖ ^ 2 := pow_le_pow_left₀ hlam_pos.le hle_lam.le 2
          rw [Real.rpow_neg hlam_pos.le, Real.rpow_two]
          exact (le_inv_mul_iff₀ (pow_pos hlam_pos 2)).mpr (by linarith)
        have hsq_le_int : ‖A k‖ ^ 2 ≤ (M : ℝ) * ∫ t in aPt k..aPt (k + 1), ‖F t‖ ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hcs_A hM_pos.le
          have hcancel : (M : ℝ) * (δ * ‖A k‖ ^ 2) = ‖A k‖ ^ 2 := by
            dsimp only [δ]; rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
          rwa [hcancel] at hmul
        have h1_le_rhs : 1 ≤ lam ^ (-2 : ℝ) * (M : ℝ) * ∫ t in aPt k..aPt (k + 1), ‖F t‖ ^ 2 :=
          h1_le_sq.trans (by
            simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_left hsq_le_int (show 0 ≤ lam ^ (-2 : ℝ) by positivity))
        have hprod : μ.real (I k) * ‖A k‖ ≤ (8 * B ^ 2 * δ ^ ϱ') *
            (lam ^ (-2 : ℝ) * (M : ℝ) * ∫ t in aPt k..aPt (k + 1), ‖F t‖ ^ 2) :=
          (mul_le_mul_of_nonneg_left hA_le1 measureReal_nonneg).trans <|
            (mul_one (μ.real (I k))).le.trans <| hμ_Ik_le.trans <|
              (mul_one (8 * B ^ 2 * δ ^ ϱ')).symm.le.trans
                (mul_le_mul_of_nonneg_left h1_le_rhs (by positivity))
        have h0_nn : 0 ≤ μ.real (I k) * lam := by positivity
        linarith
    rw [hF_split]
    linarith [norm_add_le (∫ y in I k, (F y - A k) ∂μ) (∫ _ in I k, A k ∂μ), herr_lip, herr_avg]
  have hadj_sum : (∑ k ∈ Finset.range M, ∫ t in aPt k..aPt (k + 1), ‖F t‖ ^ 2) =
      ∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2 := by
    have hint_seg : ∀ k < M, IntervalIntegrable (fun t ↦ ‖F t‖ ^ 2) volume (aPt k) (aPt (k + 1)) :=
      fun k _ ↦ ContinuousOn.intervalIntegrable (by
        rw [Set.uIcc_of_le (haPt_lt k).le]
        have hsub_k : Set.Icc (aPt k) (aPt (k + 1)) ⊆ Set.Ici 0 :=
          fun y hy ↦ (show 0 ≤ aPt k by dsimp only [aPt]; positivity).trans hy.1
        exact (hF_cont.mono hsub_k).norm.pow 2)
    have hsum := intervalIntegral.sum_integral_adjacent_intervals hint_seg
    have ha0 : aPt 0 = 0 := by simp [aPt]
    have haM : aPt M = 1 := by dsimp only [aPt]; exact div_self hM_pos.ne'
    rwa [ha0, haM] at hsum
  obtain ⟨hLδ_le, hlarge_le⟩ := kaufman_discretization_rpow_bounds hℓ hϱ' hprob hx16
  rw [hint_decomp]
  calc ‖∑ k ∈ Finset.range M, ∫ y in I k, F y ∂μ‖
      ≤ ∑ k ∈ Finset.range M, ‖∫ y in I k, F y ∂μ‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range M,
          (L * δ * μ.real (I k) + μ.real (I k) * lam +
            (8 * B ^ 2 * δ ^ ϱ') *
              (lam ^ (-2 : ℝ) * (M : ℝ) * ∫ t in aPt k..aPt (k + 1), ‖F t‖ ^ 2)) :=
        Finset.sum_le_sum hterm_le
    _ = L * δ * (∑ k ∈ Finset.range M, μ.real (I k)) +
          (∑ k ∈ Finset.range M, μ.real (I k)) * lam +
          (8 * B ^ 2 * δ ^ ϱ') * (lam ^ (-2 : ℝ) * (M : ℝ) *
            ∑ k ∈ Finset.range M, ∫ t in aPt k..aPt (k + 1), ‖F t‖ ^ 2) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ L * δ * 1 + 1 * lam +
          (8 * B ^ 2 * δ ^ ϱ') * (lam ^ (-2 : ℝ) * (M : ℝ) * ∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2) := by
        rw [hadj_sum]
        have hL_nn : 0 ≤ L * δ := by dsimp only [L]; positivity
        linarith [mul_le_mul_of_nonneg_left hsum_μ_le1 hL_nn,
          mul_le_mul_of_nonneg_right hsum_μ_le1 hlam_pos.le]
    _ ≤ 2 * Real.pi * lam + lam + 16 * B ^ 2 * (1 + 24 * B ^ 2) * lam := by linarith
    _ = (2 * Real.pi + 1 + 16 * B ^ 2 * (1 + 24 * B ^ 2)) * lam := by ring

/-! ### Step D: Packaged Fourier Decay, Rajchman–Frostman Existence, and Sharpness Witnesses -/

/-- **Kaufman's polynomial Fourier decay theorem** (unit-interval form): for `ℓ ≥ 2` and
`ϱ' ∈ (9 / 10, 1)` satisfying `kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ')` on all
finite block words, `kaufmanMeasure ℓ` exhibits uniform `(1 + |x|) ^ (-1 / 64)` Fourier decay. -/
theorem exists_fourierDecay_kaufmanMeasure {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {ϱ' : ℝ}
    (hϱ' : ϱ' ∈ Set.Ioo (9 / 10 : ℝ) 1)
    (hprob : ∀ u : List (CFBlock ℓ), kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ')) :
    ∃ C_F > (0 : ℝ), ∀ x : ℝ,
      ‖∫ ξ in Set.Icc (0 : ℝ) 1,
        Complex.exp (-(((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I)) ∂(kaufmanMeasure ℓ)‖ ≤
        C_F * (1 + |x|) ^ (-(1 / 64 : ℝ)) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hprob_μ : IsProbabilityMeasure (kaufmanMeasure ℓ) := isProbabilityMeasure_kaufmanMeasure hℓ1
  set B : ℝ := (kaufmanScaleFactor ℓ : ℝ)
  set C₀ : ℝ := 2 * Real.pi + 1 + 16 * B ^ 2 * (1 + 24 * B ^ 2)
  have hC₀_ge1 : 1 ≤ C₀ := by
    have hnn : 0 ≤ 2 * Real.pi + 16 * B ^ 2 * (1 + 24 * B ^ 2) := by positivity
    dsimp only [C₀]; linarith
  refine ⟨2 * C₀, by linarith, fun x ↦ ?_⟩
  change ‖∫ ξ in Set.Icc (0 : ℝ) 1, eChar x ξ ∂(kaufmanMeasure ℓ)‖ ≤
    (2 * C₀) * (1 + |x|) ^ (-(1 / 64 : ℝ))
  rcases lt_or_ge |x| 16 with hx_lt | hx_ge
  · have h17 : 1 + |x| ≤ (2 : ℝ) ^ (64 : ℕ) := by
      linarith [show (17 : ℝ) ≤ (2 : ℝ) ^ 64 by norm_num]
    have hrpow_le2 : (1 + |x|) ^ (1 / 64 : ℝ) ≤ 2 := by
      calc (1 + |x|) ^ (1 / 64 : ℝ)
          ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ (1 / 64 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h17 (by norm_num)
        _ = 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num [Real.rpow_one]
    have h1_le : 1 ≤ 2 * (1 + |x|) ^ (-(1 / 64 : ℝ)) := by
      have hpos : 0 < (1 + |x|) ^ (-(1 / 64 : ℝ)) := by positivity
      calc (1 : ℝ)
          = (1 + |x|) ^ (1 / 64 : ℝ) * (1 + |x|) ^ (-(1 / 64 : ℝ)) := by
            rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
        _ ≤ 2 * (1 + |x|) ^ (-(1 / 64 : ℝ)) := mul_le_mul_of_nonneg_right hrpow_le2 hpos.le
    calc ‖∫ ξ in Set.Icc (0 : ℝ) 1, eChar x ξ ∂(kaufmanMeasure ℓ)‖
        ≤ 1 * (kaufmanMeasure ℓ).real (Set.Icc (0 : ℝ) 1) :=
          norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun ξ _ ↦ (norm_eChar x ξ).le
      _ ≤ 1 := by
          rw [one_mul]
          exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])
      _ ≤ 2 * (1 + |x|) ^ (-(1 / 64 : ℝ)) := h1_le
      _ ≤ (2 * C₀) * (1 + |x|) ^ (-(1 / 64 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hdecay := norm_fourier_kaufmanMeasure_le_of_sixteen_le hℓ hϱ' hprob hx_ge
    have hx_pos : 0 < |x| := by linarith
    have hcmp : |x| ^ (-(1 / 64 : ℝ)) ≤ 2 * (1 + |x|) ^ (-(1 / 64 : ℝ)) := by
      have h1 : (2 * |x|) ^ (-(1 / 64 : ℝ)) ≤ (1 + |x|) ^ (-(1 / 64 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      rw [Real.mul_rpow zero_le_two hx_pos.le] at h1
      have h2 : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 64 : ℝ)) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num [Real.rpow_neg_one]]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
      linarith [mul_le_mul_of_nonneg_right h2 (show 0 ≤ |x| ^ (-(1 / 64 : ℝ)) by positivity)]
    calc ‖∫ ξ in Set.Icc (0 : ℝ) 1, eChar x ξ ∂(kaufmanMeasure ℓ)‖
        ≤ C₀ * |x| ^ (-(1 / 64 : ℝ)) := hdecay
      _ ≤ C₀ * (2 * (1 + |x|) ^ (-(1 / 64 : ℝ))) :=
          mul_le_mul_of_nonneg_left hcmp (by linarith)
      _ = (2 * C₀) * (1 + |x|) ^ (-(1 / 64 : ℝ)) := by ring

/-- **Kaufman's polynomial Fourier decay theorem** (full-line form): under the hypotheses of
`exists_fourierDecay_kaufmanMeasure`, the full-line Fourier transform of `kaufmanMeasure ℓ`
satisfies the same `(1 + |x|) ^ (-1 / 64)` bound. -/
theorem exists_fourierDecay_univ_kaufmanMeasure {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {ϱ' : ℝ}
    (hϱ' : ϱ' ∈ Set.Ioo (9 / 10 : ℝ) 1)
    (hprob : ∀ u : List (CFBlock ℓ), kaufmanWordProb u ≤ (kaufmanWordDen u : ℝ) ^ (-2 * ϱ')) :
    ∃ C_F > (0 : ℝ), ∀ x : ℝ,
      ‖∫ ξ, Complex.exp (-(((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I)) ∂(kaufmanMeasure ℓ)‖ ≤
        C_F * (1 + |x|) ^ (-(1 / 64 : ℝ)) := by
  obtain ⟨C_F, hC_F, hbound⟩ := exists_fourierDecay_kaufmanMeasure hℓ hϱ' hprob
  exact ⟨C_F, hC_F, fun x ↦ by
    rw [← setIntegral_Icc_kaufmanMeasure (by omega)]
    exact hbound x⟩

/-- **Existence of Kaufman's Rajchman–Frostman measure on `[0, 1] ∩ Bad`**: for every Frostman
exponent `ϱ ∈ (0, 1)`, there exist a Borel probability measure `μ` on `ℝ` and a compact subset
`K ⊆ [0, 1] ∩ Bad` carrying full mass (`μ K = 1`) such that `μ` satisfies Frostman closed-ball
and interval bounds at exponent `ϱ` together with polynomial Fourier decay at exponent `1 / 64`. -/
theorem exists_kaufmanRajchmanFrostmanMeasure {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (μ : Measure ℝ) (K : Set ℝ),
      IsProbabilityMeasure μ ∧
      IsCompact K ∧
      K ⊆ Set.Icc (0 : ℝ) 1 ∩ {α : ℝ | TauCeti.BadlyApproximable α} ∧
      μ K = 1 ∧
      (∃ C_ball : ℝ≥0, 0 < C_ball ∧ IsFrostmanMeasure μ ϱ C_ball 1) ∧
      (∃ C_Icc > (0 : ℝ), ∀ a b : ℝ, a ≤ b → μ.real (Set.Icc a b) ≤ C_Icc * (b - a) ^ ϱ) ∧
      (∃ C_F > (0 : ℝ), ∀ x : ℝ,
        ‖∫ ξ, Complex.exp (-(((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I)) ∂μ‖ ≤
          C_F * (1 + |x|) ^ (-(1 / 64 : ℝ))) := by
  set ϱ' : ℝ := max ϱ (19 / 20)
  have hϱ'_910 : ϱ' ∈ Set.Ioo (9 / 10 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_right ϱ (19 / 20)), max_lt hϱ.2 (by norm_num)⟩
  have hϱ'_01 : ϱ' ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hϱ'_910.1], hϱ'_910.2⟩
  have hϱ_le : ϱ ≤ ϱ' := le_max_left _ _
  obtain ⟨ℓ, hℓ, hprob⟩ := exists_halfLen_kaufmanWordProb_le hϱ'_01
  have hℓ1 : 1 ≤ ℓ := by omega
  set μ : Measure ℝ := kaufmanMeasure ℓ
  set K : Set ℝ := kaufmanSupport ℓ
  have hprob_μ : IsProbabilityMeasure μ := isProbabilityMeasure_kaufmanMeasure hℓ1
  have hK_comp : IsCompact K := isCompact_kaufmanSupport hℓ1
  have hK_compl : μ Kᶜ = 0 := kaufmanMeasure_compl_kaufmanSupport hℓ1
  have hK_one : μ K = 1 := by
    have hadd := measure_add_measure_compl hK_comp.isClosed.measurableSet (μ := μ)
    rwa [hK_compl, add_zero, measure_univ] at hadd
  set B : ℝ := (kaufmanScaleFactor ℓ : ℝ)
  have hB_ge2 : (2 : ℝ) ≤ B := by dsimp only [B]; exact_mod_cast two_le_kaufmanScaleFactor ℓ
  let C_ball : ℝ≥0 := ⟨8 * B ^ 2, by positivity⟩
  have hC_ball_pos : 0 < C_ball := by change (0 : ℝ) < 8 * B ^ 2; positivity
  have hFrost' := isFrostmanMeasure_kaufmanMeasure hℓ hϱ'_01 hprob
  have hFrost : IsFrostmanMeasure μ ϱ C_ball 1 := by
    refine isFrostmanMeasure_of_closedBall_le zero_lt_one ENNReal.coe_ne_top fun x r hr ↦ ?_
    have hle' := hFrost'.measure_closedEBall_le x (ENNReal.coe_le_coe.mpr hr)
    rw [Metric.closedEBall_coe] at hle'
    have hC_eq : ENNReal.ofReal (8 * B ^ 2) = (C_ball : ℝ≥0∞) :=
      ENNReal.ofReal_eq_coe_nnreal (by positivity)
    have hr_le : (r : ℝ≥0∞) ^ ϱ' ≤ (r : ℝ≥0∞) ^ ϱ := by
      rw [← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_rpow_of_nonneg r.coe_nonneg hϱ'_01.1.le,
        ENNReal.ofReal_rpow_of_nonneg r.coe_nonneg hϱ.1.le]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_exponent_ge' r.coe_nonneg (by exact_mod_cast hr) hϱ.1.le hϱ_le)
    exact hle'.trans (by rw [hC_eq]; exact mul_le_mul_right hr_le _)
  have hIcc_bound : ∀ a b : ℝ, a ≤ b → μ.real (Set.Icc a b) ≤ (8 * B ^ 2) * (b - a) ^ ϱ := by
    intro a b hab
    set d : ℝ := b - a
    have hd0 : 0 ≤ d := sub_nonneg.mpr hab
    by_cases hd1 : d ≤ 1
    · calc μ.real (Set.Icc a b)
          = (μ (Set.Icc a b)).toReal := measureReal_def _ _
        _ ≤ (8 * B ^ 2) * d ^ ϱ' := toReal_kaufmanMeasure_Icc_le hℓ hϱ'_01 hprob hab
        _ ≤ (8 * B ^ 2) * d ^ ϱ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge' hd0 hd1 hϱ.1.le hϱ_le) (by positivity)
    · push Not at hd1
      have hμ_le1 : μ.real (Set.Icc a b) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq (by simp [measureReal_def])
      exact hμ_le1.trans
        (one_le_mul_of_one_le_of_one_le (by nlinarith) (Real.one_le_rpow hd1.le hϱ.1.le))
  obtain ⟨C_F, hC_F, hdecay64⟩ := exists_fourierDecay_univ_kaufmanMeasure hℓ hϱ'_910 hprob
  exact ⟨μ, K, hprob_μ, hK_comp, kaufmanSupport_subset_Icc_inter_badlyApproximable hℓ1,
    hK_one, ⟨C_ball, hC_ball_pos, hFrost⟩,
    ⟨8 * B ^ 2, by positivity, hIcc_bound⟩, ⟨C_F, hC_F, hdecay64⟩⟩

/-- Every evaluation point `kaufmanEval ℓ ω` with `ℓ ≥ 1` lies in `[0, 1] ∩ Bad`; in particular,
at `ℓ = 2` the constant path `fun _ ↦ default` gives a concrete point in `[0, 1] ∩ Bad`. -/
theorem kaufmanEval_default_mem_Icc_inter_badlyApproximable :
    kaufmanEval 2 (fun _ ↦ default) ∈
      Set.Icc (0 : ℝ) 1 ∩ {α : ℝ | TauCeti.BadlyApproximable α} :=
  kaufmanSupport_subset_Icc_inter_badlyApproximable (ℓ := 2) (by decide)
    (by rw [kaufmanSupport_def]; exact ⟨fun _ ↦ default, rfl⟩)

/-- **Dirac obstruction (Frostman failure)**: for any point `α : ℝ` and any positive exponent
`ϱ > 0`, the Dirac probability measure `Measure.dirac α` fails `IsFrostmanMeasure` for all
constants `C, r₀ : ℝ≥0∞`. -/
theorem not_isFrostmanMeasure_dirac (α : ℝ) {ϱ : ℝ} (hϱ : 0 < ϱ) (C r₀ : ℝ≥0∞) :
    ¬ IsFrostmanMeasure (Measure.dirac α) ϱ C r₀ := by
  rintro ⟨_, _, hball⟩
  have hle := hball α 0 zero_le
  rw [Metric.closedEBall_zero, Measure.dirac_apply' _ (MeasurableSet.singleton _),
    ENNReal.zero_rpow_of_pos hϱ, mul_zero] at hle
  simp at hle

/-- **Dirac obstruction (Fourier decay failure)**: for any point `α : ℝ` and any positive decay
exponent `Υ > 0`, the Dirac probability measure `Measure.dirac α` admits no polynomial Fourier
decay bound `C * (1 + |x|) ^ (-Υ)`. -/
theorem not_fourierDecay_dirac (α : ℝ) {Υ : ℝ} (hΥ : 0 < Υ) :
    ¬ ∃ C > (0 : ℝ), ∀ x : ℝ,
      ‖∫ ξ, Complex.exp (-(((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I))
        ∂(Measure.dirac α)‖ ≤ C * (1 + |x|) ^ (-Υ) := by
  rintro ⟨C, hC, hbound⟩
  let x : ℝ := (C + 1) ^ (1 / Υ)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (by positivity) _
  have hnorm_one : ‖∫ ξ, Complex.exp (-(((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I))
      ∂(Measure.dirac α)‖ = 1 := by
    rw [MeasureTheory.integral_dirac]
    exact norm_eChar x α
  have hrpow_gt : C + 1 < (1 + |x|) ^ Υ := by
    calc C + 1 = ((C + 1) ^ (1 / Υ)) ^ Υ := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hΥ.ne', Real.rpow_one]
      _ < (1 + |x|) ^ Υ :=
          Real.rpow_lt_rpow hx_pos.le (by rw [abs_of_pos hx_pos]; linarith) hΥ
  have hneg_pos : 0 < (1 + |x|) ^ (-Υ) := by positivity
  have hlt1 : C * (1 + |x|) ^ (-Υ) < 1 := by
    calc C * (1 + |x|) ^ (-Υ)
        < (C + 1) * (1 + |x|) ^ (-Υ) := mul_lt_mul_of_pos_right (by linarith) hneg_pos
      _ < (1 + |x|) ^ Υ * (1 + |x|) ^ (-Υ) := mul_lt_mul_of_pos_right hrpow_gt hneg_pos
      _ = 1 := by rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
  linarith [hnorm_one ▸ hbound x]

end PaperLib.DiophantineApproximation
