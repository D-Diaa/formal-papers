/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.Moments.OrliczPsiNorm

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Geometric

/-!
# Truncated Sub-Gaussian Orlicz Norms

This module develops the truncated sub-Gaussian Orlicz profile and Luxemburg norm theory of finite
moment order `r ≥ 2`,
`Ψ_r(x) = ∑ j ∈ Finset.Icc 1 ⌊r / 2⌋₊, x ^ (2 * j) / j!`,
all proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Truncated profile**: symmetry, nonnegativity, argument and order monotonicity, continuity,
   measurability, single-term lower bounds, domination by the full sub-Gaussian profile
   `psiOrlicz 2`, and the `r = 2` reduction `psiTrunc 2 x = x ^ 2`.
2. **Truncated Orlicz gauge and modular attainment**: extended and real-valued gauges
   `ePsiTruncNorm` and `psiTruncNorm`, membership predicate `MemPsiTrunc`, almost-everywhere
   congruence and monotonicity, order monotonicity, positive homogeneity, domination by
   `eOrliczPsiNorm 2`, and unit-ball modular attainment via monotone convergence.
3. **Polynomial `L^p` moment bounds and mixture tail inequalities**: even integer moments,
   `L^p`-norm and `MemLp` bounds for `2 ≤ p ≤ 2 * ⌊r / 2⌋₊`, and two-regime
   sub-Gaussian/sub-exponential mixture tail inequalities.
4. **Non-vacuity and separation witnesses**: boundedness of the symmetric Rademacher law and a
   geometric law separating `MemPsiTrunc 2` from `MemOrliczPsi 2`.

## Main definitions

* `ProbabilityTheory.psiTrunc`: the degree-truncated sub-Gaussian Orlicz profile `Ψ_r`.
* `ProbabilityTheory.ePsiTruncNorm`: the `ℝ≥0∞`-valued Luxemburg gauge associated with `psiTrunc`.
* `ProbabilityTheory.psiTruncNorm`: the `ℝ`-valued truncated Orlicz norm
  `(ePsiTruncNorm r X μ).toReal`.
* `ProbabilityTheory.MemPsiTrunc`: membership in the truncated Orlicz space
  (`ePsiTruncNorm r X μ ≠ ⊤`).

## Main results

* `ProbabilityTheory.psiTrunc_zero`, `ProbabilityTheory.psiTrunc_nonneg`,
  `ProbabilityTheory.psiTrunc_neg`, `ProbabilityTheory.psiTrunc_abs`,
  `ProbabilityTheory.psiTrunc_mono`, `ProbabilityTheory.psiTrunc_mono_order`,
  `ProbabilityTheory.continuous_psiTrunc`, `ProbabilityTheory.measurable_psiTrunc`,
  `ProbabilityTheory.div_factorial_le_psiTrunc`, `ProbabilityTheory.psiTrunc_le_psiOrlicz_two`,
  `ProbabilityTheory.psiTrunc_two`: basic properties of `psiTrunc`.
* `ProbabilityTheory.ePsiTruncNorm_le_eOrliczPsiNorm_two`,
  `ProbabilityTheory.memPsiTrunc_of_memOrliczPsi_two`,
  `ProbabilityTheory.lintegral_psiTrunc_div_le_one_of_le`,
  `ProbabilityTheory.ePsiTruncNorm_le_coe_iff`,
  `ProbabilityTheory.lintegral_psiTrunc_div_psiTruncNorm_le_one`,
  `ProbabilityTheory.ePsiTruncNorm_le_ofReal_iff`,
  `ProbabilityTheory.ePsiTruncNorm_const_mul`, `ProbabilityTheory.psiTruncNorm_const_mul`,
  `ProbabilityTheory.memPsiTrunc_const_mul`: gauge properties, positive homogeneity, and modular
  attainment.
* `ProbabilityTheory.lintegral_abs_pow_two_mul_le_of_ePsiTruncNorm_le`,
  `ProbabilityTheory.lintegral_abs_pow_two_mul_le_pow_of_ePsiTruncNorm_le`,
  `ProbabilityTheory.integral_abs_rpow_le_of_ePsiTruncNorm_le`,
  `ProbabilityTheory.rpow_integral_abs_rpow_le_of_ePsiTruncNorm_le`,
  `ProbabilityTheory.memLp_of_ePsiTruncNorm_le`,
  `ProbabilityTheory.exists_rpow_integral_abs_rpow_le_of_ePsiTruncNorm_le`: polynomial `L^p` moment
  bounds up to order `2 * ⌊r / 2⌋₊`.
* `ProbabilityTheory.measureReal_abs_ge_le_of_ePsiTruncNorm_le`,
  `ProbabilityTheory.exists_measureReal_abs_ge_le_of_ePsiTruncNorm_le`: two-regime
  sub-Gaussian/sub-exponential mixture tail inequalities.
* `ProbabilityTheory.ePsiTruncNorm_rademacherMeasure_le`,
  `ProbabilityTheory.exists_memPsiTrunc_two_not_memOrliczPsi_two`: Rademacher non-vacuity and
  geometric separation from `L^{ψ_2}`.

## References

* G. Pisier, *Some applications of the metric entropy condition to harmonic analysis*, in: Banach
  Spaces, Harmonic Analysis, and Probability Theory, Lecture Notes in Mathematics **995**,
  Springer, Berlin, 1983, pp. 123–154, doi:10.1007/bfb0061891.
* M. M. Rao and Z. D. Ren, *Theory of Orlicz Spaces*, Monographs and Textbooks in Pure and Applied
  Mathematics **146**, Marcel Dekker, New York, 1991.
* A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes: With
  Applications to Statistics*, Springer Series in Statistics, Springer, New York, 1996,
  doi:10.1007/978-1-4757-2545-2, ISBN 0-387-94640-3.
* R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data Science*,
  Cambridge Series in Statistical and Probabilistic Mathematics **47**, Cambridge University Press,
  Cambridge, 2018, doi:10.1017/9781108231596, ISBN 9781108415194.
* A. K. Kuchibhotla and A. Chakrabortty, *Moving beyond sub-Gaussianity in high-dimensional
  statistics: applications in covariance estimation and linear regression*, Information and
  Inference **11** (2022), no. 4, 1389–1456, doi:10.1093/imaiai/iaac012.

## Tags

Orlicz norm, sub-Gaussian, truncated exponential profile, moment inequality, mixture tail bound
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Truncated sub-Gaussian Orlicz profile `psiTrunc` -/

section PsiTruncProfile

/-- The truncated sub-Gaussian Orlicz profile
$\Psi_r(x) = \sum_{j=1}^{\lfloor r/2 \rfloor_+} x^{2j}/j!$. -/
@[expose]
def psiTrunc (r x : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 ⌊r / 2⌋₊, x ^ (2 * j) / (j.factorial : ℝ)

/-- Definitional expansion of `ProbabilityTheory.psiTrunc`. -/
lemma psiTrunc_def (r x : ℝ) :
    psiTrunc r x = ∑ j ∈ Finset.Icc 1 ⌊r / 2⌋₊, x ^ (2 * j) / (j.factorial : ℝ) := rfl

/-- For every order $r \in \mathbb{R}$, $\Psi_r(0) = 0$. -/
@[simp, grind =] theorem psiTrunc_zero (r : ℝ) : psiTrunc r 0 = 0 := by
  rw [psiTrunc_def]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  rw [zero_pow (by omega), zero_div]

/-- Nonnegativity of $\Psi_r(x)$ for all $r, x \in \mathbb{R}$. -/
theorem psiTrunc_nonneg (r x : ℝ) : 0 ≤ psiTrunc r x := by
  rw [psiTrunc_def]
  refine Finset.sum_nonneg fun j _ ↦ div_nonneg ?_ (Nat.cast_nonneg _)
  rw [pow_mul']
  exact sq_nonneg (x ^ j)

/-- Evenness of $\Psi_r$: $\Psi_r(-x) = \Psi_r(x)$. -/
@[simp, grind =] theorem psiTrunc_neg (r x : ℝ) : psiTrunc r (-x) = psiTrunc r x := by
  simp only [psiTrunc_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_mul, pow_mul, neg_sq]

/-- Absolute-value invariance of $\Psi_r$: $\Psi_r(|x|) = \Psi_r(x)$. -/
@[simp] theorem psiTrunc_abs (r x : ℝ) : psiTrunc r |x| = psiTrunc r x := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, psiTrunc_neg]

/-- Monotonicity of $\Psi_r$ in its argument on $[0, \infty)$. -/
theorem psiTrunc_mono {r x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : psiTrunc r x ≤ psiTrunc r y := by
  rw [psiTrunc_def, psiTrunc_def]
  refine Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact pow_le_pow_left₀ hx hxy (2 * j)

/-- Monotonicity of $\Psi_r(x)$ in the truncation order $r$. -/
theorem psiTrunc_mono_order {r₁ r₂ x : ℝ} (hr : r₁ ≤ r₂) : psiTrunc r₁ x ≤ psiTrunc r₂ x := by
  rw [psiTrunc_def, psiTrunc_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.floor_mono (div_le_div_of_nonneg_right hr zero_le_two)))
    fun j _ _ ↦ div_nonneg ?_ (Nat.cast_nonneg _)
  rw [pow_mul']
  exact sq_nonneg (x ^ j)

/-- Continuity of $x \mapsto \Psi_r(x)$ on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_psiTrunc (r : ℝ) : Continuous (psiTrunc r) := by
  have h : psiTrunc r = fun x ↦ ∑ j ∈ Finset.Icc 1 ⌊r / 2⌋₊, x ^ (2 * j) / (j.factorial : ℝ) :=
    rfl
  rw [h]
  fun_prop

/-- Borel measurability of $x \mapsto \Psi_r(x)$. -/
@[fun_prop] theorem measurable_psiTrunc (r : ℝ) : Measurable (psiTrunc r) :=
  (continuous_psiTrunc r).measurable

/-- Single-term lower bound $x^{2j} / j! \le \Psi_r(x)$ for $1 \le j \le \lfloor r/2 \rfloor_+$. -/
theorem div_factorial_le_psiTrunc {r x : ℝ} {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ ⌊r / 2⌋₊) :
    x ^ (2 * j) / (j.factorial : ℝ) ≤ psiTrunc r x := by
  rw [psiTrunc_def]
  refine Finset.single_le_sum (f := fun k ↦ x ^ (2 * k) / (k.factorial : ℝ))
    (fun k _ ↦ div_nonneg ?_ (Nat.cast_nonneg _)) (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)
  rw [pow_mul']
  exact sq_nonneg (x ^ k)

/-- Domination of $\Psi_r(x)$ by the full sub-Gaussian profile $\psi_2(|x|) = \exp(x^2) - 1$. -/
theorem psiTrunc_le_psiOrlicz_two (r x : ℝ) : psiTrunc r x ≤ psiOrlicz 2 |x| := by
  have hsum : ∑ j ∈ Finset.range (⌊r / 2⌋₊ + 1), (x ^ 2) ^ j / (j.factorial : ℝ) ≤
      Real.exp (x ^ 2) := Real.sum_le_exp_of_nonneg (sq_nonneg x) (⌊r / 2⌋₊ + 1)
  have hsplit : ∑ j ∈ Finset.range (⌊r / 2⌋₊ + 1), (x ^ 2) ^ j / (j.factorial : ℝ) =
      1 + psiTrunc r x := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _),
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, psiTrunc_def]
    congr 1
    refine Finset.sum_congr (by ext j; simp) fun j _ ↦ ?_
    rw [← pow_mul, mul_comm 2 j]
  rw [psiOrlicz_def, Real.rpow_two, sq_abs]
  linarith

/-- At order $r = 2$, $\Psi_2(x) = x^2$. -/
@[simp] theorem psiTrunc_two (x : ℝ) : psiTrunc 2 x = x ^ 2 := by
  have hfl : ⌊(2 : ℝ) / 2⌋₊ = 1 := by norm_num
  rw [psiTrunc_def, hfl]
  simp

end PsiTruncProfile

/-! ### Extended and real truncated $\Psi_r$ Orlicz norms -/

section PsiTruncNormAPI

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The extended truncated $\Psi_r$ Orlicz norm of $X$ under $\mu$. -/
@[expose]
def ePsiTruncNorm (r : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ≥0∞ :=
  ⨅ (K : ℝ≥0) (_ : 0 < K) (_ : ∫⁻ ω, ENNReal.ofReal (psiTrunc r (|X ω| / (K : ℝ))) ∂μ ≤ 1),
    (K : ℝ≥0∞)

/-- Definitional expansion of `ProbabilityTheory.ePsiTruncNorm`. -/
lemma ePsiTruncNorm_def (r : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : ePsiTruncNorm r X μ =
    ⨅ (K : ℝ≥0) (_ : 0 < K) (_ : ∫⁻ ω, ENNReal.ofReal (psiTrunc r (|X ω| / (K : ℝ))) ∂μ ≤ 1),
      (K : ℝ≥0∞) := rfl

/-- The real-valued truncated $\Psi_r$ Orlicz norm of $X$ under $\mu$. -/
@[expose]
def psiTruncNorm (r : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : ℝ := (ePsiTruncNorm r X μ).toReal

/-- Definitional expansion of `ProbabilityTheory.psiTruncNorm`. -/
lemma psiTruncNorm_def (r : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    psiTruncNorm r X μ = (ePsiTruncNorm r X μ).toReal := rfl

/-- Membership in the truncated Orlicz space $L^{\Psi_r}(\mu)$. -/
@[expose]
def MemPsiTrunc (r : ℝ) (X : Ω → ℝ) (μ : Measure Ω) : Prop := ePsiTruncNorm r X μ ≠ ⊤

/-- Definitional expansion of `ProbabilityTheory.MemPsiTrunc`. -/
lemma memPsiTrunc_def (r : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    MemPsiTrunc r X μ = (ePsiTruncNorm r X μ ≠ ⊤) := rfl

/-- Simp/grind characterization of `ProbabilityTheory.MemPsiTrunc`. -/
@[simp, grind =] theorem memPsiTrunc_iff {r : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    MemPsiTrunc r X μ ↔ ePsiTruncNorm r X μ ≠ ⊤ := Iff.rfl

/-- `MemPsiTrunc` is equivalent to `ePsiTruncNorm r X μ < ⊤`. -/
theorem memPsiTrunc_iff_lt_top {r : ℝ} {X : Ω → ℝ} {μ : Measure Ω} :
    MemPsiTrunc r X μ ↔ ePsiTruncNorm r X μ < ⊤ := lt_top_iff_ne_top.symm

/-- Nonnegativity of `psiTruncNorm`. -/
theorem psiTruncNorm_nonneg (r : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    0 ≤ psiTruncNorm r X μ := ENNReal.toReal_nonneg

/-- The zero variable has extended $\Psi_r$ norm $0$. -/
@[simp, grind =] theorem ePsiTruncNorm_zero (r : ℝ) (μ : Measure Ω) :
    ePsiTruncNorm r (0 : Ω → ℝ) μ = 0 := by
  refine nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun K hK _ ↦ ?_
  rw [zero_add, ePsiTruncNorm_def]
  exact iInf₂_le_of_le K hK (iInf_le _ (by simp))

/-- The zero variable has real $\Psi_r$ norm $0$. -/
@[simp, grind =] theorem psiTruncNorm_zero (r : ℝ) (μ : Measure Ω) :
    psiTruncNorm r (0 : Ω → ℝ) μ = 0 := by simp [psiTruncNorm_def]

/-- Negation invariance of `ePsiTruncNorm`. -/
@[simp, grind =] theorem ePsiTruncNorm_neg (r : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    ePsiTruncNorm r (-X) μ = ePsiTruncNorm r X μ := by simp [ePsiTruncNorm_def]

/-- Negation invariance of `psiTruncNorm`. -/
@[simp, grind =] theorem psiTruncNorm_neg (r : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    psiTruncNorm r (-X) μ = psiTruncNorm r X μ := by simp [psiTruncNorm_def]

/-- Absolute-value invariance of `ePsiTruncNorm`. -/
@[simp] theorem ePsiTruncNorm_abs (r : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    ePsiTruncNorm r (fun ω ↦ |X ω|) μ = ePsiTruncNorm r X μ := by simp [ePsiTruncNorm_def]

/-- Absolute-value invariance of `psiTruncNorm`. -/
@[simp] theorem psiTruncNorm_abs (r : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    psiTruncNorm r (fun ω ↦ |X ω|) μ = psiTruncNorm r X μ := by simp [psiTruncNorm_def]

/-- Almost-everywhere congruence invariance of `ePsiTruncNorm`. -/
theorem ePsiTruncNorm_congr_ae {r : ℝ} {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    ePsiTruncNorm r X μ = ePsiTruncNorm r Y μ := by
  simp_rw [ePsiTruncNorm_def, show ∀ K : ℝ≥0,
    ∫⁻ ω, ENNReal.ofReal (psiTrunc r (|X ω| / K)) ∂μ =
      ∫⁻ ω, ENNReal.ofReal (psiTrunc r (|Y ω| / K)) ∂μ from fun K ↦
    lintegral_congr_ae (hXY.mono fun _ hω ↦ by dsimp only; rw [hω])]

/-- Almost-everywhere congruence invariance of `psiTruncNorm`. -/
theorem psiTruncNorm_congr_ae {r : ℝ} {X Y : Ω → ℝ} {μ : Measure Ω} (hXY : X =ᵐ[μ] Y) :
    psiTruncNorm r X μ = psiTruncNorm r Y μ := by
  rw [psiTruncNorm_def, psiTruncNorm_def, ePsiTruncNorm_congr_ae hXY]

/-- Almost-everywhere monotonicity of `ePsiTruncNorm`. -/
theorem ePsiTruncNorm_mono_ae {r : ℝ} {X Y : Ω → ℝ} {μ : Measure Ω}
    (hXY : ∀ᵐ ω ∂μ, |X ω| ≤ |Y ω|) : ePsiTruncNorm r X μ ≤ ePsiTruncNorm r Y μ :=
  le_iInf₂ fun K hK ↦ le_iInf fun hY ↦ iInf₂_le_of_le K hK <| iInf_le _ <|
    (lintegral_mono_ae (hXY.mono fun _ hω ↦ ENNReal.ofReal_le_ofReal
      (psiTrunc_mono (div_nonneg (abs_nonneg _) K.coe_nonneg)
        (div_le_div_of_nonneg_right hω K.coe_nonneg)))).trans hY

/-- Almost-everywhere monotonicity of `psiTruncNorm` for $Y \in L^{\Psi_r}(\mu)$. -/
theorem psiTruncNorm_mono_ae {r : ℝ} {X Y : Ω → ℝ} {μ : Measure Ω} (hY : MemPsiTrunc r Y μ)
    (hXY : ∀ᵐ ω ∂μ, |X ω| ≤ |Y ω|) : psiTruncNorm r X μ ≤ psiTruncNorm r Y μ :=
  ENNReal.toReal_mono hY (ePsiTruncNorm_mono_ae hXY)

/-- Monotonicity of `ePsiTruncNorm` in the truncation order $r$. -/
theorem ePsiTruncNorm_mono_order {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (X : Ω → ℝ) (μ : Measure Ω) :
    ePsiTruncNorm r₁ X μ ≤ ePsiTruncNorm r₂ X μ :=
  le_iInf₂ fun K hK ↦ le_iInf fun h2 ↦ iInf₂_le_of_le K hK <| iInf_le _ <|
    (lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (psiTrunc_mono_order hr)).trans h2

/-- Monotonicity of `psiTruncNorm` in the truncation order $r$ when $X \in L^{\Psi_{r_2}}(\mu)$. -/
theorem psiTruncNorm_mono_order {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) {X : Ω → ℝ} {μ : Measure Ω}
    (h2 : MemPsiTrunc r₂ X μ) : psiTruncNorm r₁ X μ ≤ psiTruncNorm r₂ X μ :=
  ENNReal.toReal_mono h2 (ePsiTruncNorm_mono_order hr X μ)

/-- Domination of `ePsiTruncNorm` by the sub-Gaussian Orlicz norm `eOrliczPsiNorm 2`. -/
theorem ePsiTruncNorm_le_eOrliczPsiNorm_two (r : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    ePsiTruncNorm r X μ ≤ eOrliczPsiNorm 2 X μ := by
  refine le_iInf₂ fun K hK ↦ le_iInf fun h2 ↦ iInf₂_le_of_le K hK <| iInf_le _ <|
    (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_).trans h2
  simpa [abs_div, abs_of_nonneg K.coe_nonneg] using psiTrunc_le_psiOrlicz_two r (|X ω| / (K : ℝ))

/-- Every sub-Gaussian random variable $X \in L^{\psi_2}(\mu)$ belongs to $L^{\Psi_r}(\mu)$. -/
theorem memPsiTrunc_of_memOrliczPsi_two {r : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    (h : MemOrliczPsi 2 X μ) : MemPsiTrunc r X μ :=
  ne_top_of_le_ne_top h (ePsiTruncNorm_le_eOrliczPsiNorm_two r X μ)

/-- **Modular attainment**: for a.e.-measurable $X$, $K > 0$, and
`ePsiTruncNorm r X μ ≤ ENNReal.ofReal K`, the modular integral at scale $K$ is at most $1$. -/
theorem lintegral_psiTrunc_div_le_one_of_le {r K : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    (hX : AEMeasurable X μ) (hK : 0 < K) (hle : ePsiTruncNorm r X μ ≤ ENNReal.ofReal K) :
    ∫⁻ ω, ENNReal.ofReal (psiTrunc r (|X ω| / K)) ∂μ ≤ 1 := by
  -- Step 1: replace `X` with a measurable representative `Y` and approximate `K` from above.
  set Y : Ω → ℝ := hX.mk X
  have hXY : X =ᵐ[μ] Y := hX.ae_eq_mk
  have hYm : Measurable Y := hX.measurable_mk
  have hleY : ePsiTruncNorm r Y μ ≤ ENNReal.ofReal K :=
    (ePsiTruncNorm_congr_ae hXY.symm).trans_le hle
  set Kseq : ℕ → ℝ := fun n ↦ K + 1 / ((n : ℝ) + 1)
  have hKseq_pos : ∀ n, 0 < Kseq n := fun n ↦ by positivity
  have hK_lt : ∀ n, K < Kseq n := fun n ↦ lt_add_of_pos_right K (by positivity)
  have hKseq_anti : Antitone Kseq := fun m n hmn ↦ by
    have hle_den : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
    exact add_le_add le_rfl (one_div_le_one_div_of_le (by positivity) hle_den)
  have hKseq_tendsto : Tendsto Kseq atTop (𝓝 K) := by
    simpa [Kseq, one_div] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  -- Step 2: verify monotone convergence hypotheses and the uniform modular bound at `Kseq n`.
  have hf_meas : ∀ n, AEMeasurable (fun ω ↦ ENNReal.ofReal (psiTrunc r (|Y ω| / Kseq n))) μ :=
    fun n ↦
      (((measurable_psiTrunc r).comp (hYm.norm.div_const (Kseq n))).ennreal_ofReal).aemeasurable
  have hf_mono : ∀ᵐ ω ∂μ, Monotone (fun n ↦ ENNReal.ofReal (psiTrunc r (|Y ω| / Kseq n))) :=
    ae_of_all _ fun ω m n hmn ↦ ENNReal.ofReal_le_ofReal <|
      psiTrunc_mono (div_nonneg (abs_nonneg _) (hKseq_pos m).le)
        (div_le_div_of_nonneg_left (abs_nonneg _) (hKseq_pos n) (hKseq_anti hmn))
  have hf_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ENNReal.ofReal (psiTrunc r (|Y ω| / Kseq n)))
      atTop (𝓝 (ENNReal.ofReal (psiTrunc r (|Y ω| / K)))) :=
    ae_of_all _ fun ω ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp <|
      (continuous_psiTrunc r).continuousAt.tendsto.comp
        (tendsto_const_nhds.div hKseq_tendsto hK.ne')
  have hseq_le : ∀ n, ∫⁻ ω, ENNReal.ofReal (psiTrunc r (|Y ω| / Kseq n)) ∂μ ≤ 1 := fun n ↦ by
    set KnNN : ℝ≥0 := ⟨Kseq n, (hKseq_pos n).le⟩
    have hlt : ePsiTruncNorm r Y μ < (KnNN : ℝ≥0∞) := by
      refine hleY.trans_lt ?_
      rw [← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff (hKseq_pos n)).mpr (hK_lt n)
    simp only [ePsiTruncNorm_def, iInf_lt_iff, exists_prop] at hlt
    obtain ⟨c, hc0, hc_int, hcn⟩ := hlt
    have hc_lt : (c : ℝ) < Kseq n := ENNReal.coe_lt_coe.mp hcn
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal ?_).trans hc_int
    exact psiTrunc_mono (div_nonneg (abs_nonneg _) (hKseq_pos n).le)
      (div_le_div_of_nonneg_left (abs_nonneg _) hc0 hc_lt.le)
  -- Step 3: pass to the limit via monotone convergence and transfer back to `X`.
  have htend := lintegral_tendsto_of_tendsto_of_monotone hf_meas hf_mono hf_tendsto
  have hY_le : ∫⁻ ω, ENNReal.ofReal (psiTrunc r (|Y ω| / K)) ∂μ ≤ 1 :=
    le_of_tendsto htend (Eventually.of_forall hseq_le)
  exact (lintegral_congr_ae
    (hXY.mono fun _ hω ↦ congrArg (fun z ↦ ENNReal.ofReal (psiTrunc r (|z| / K))) hω)).trans_le
    hY_le

/-- **Threshold characterization for `ePsiTruncNorm`**: for a.e.-measurable $X$ and $K > 0$,
`ePsiTruncNorm r X μ ≤ K ↔ ∫⁻ ω, ENNReal.ofReal (psiTrunc r (|X ω| / K)) ∂μ ≤ 1`. -/
theorem ePsiTruncNorm_le_coe_iff {r : ℝ} {X : Ω → ℝ} {μ : Measure Ω} (hX : AEMeasurable X μ)
    {K : ℝ≥0} (hK : 0 < K) :
    ePsiTruncNorm r X μ ≤ (K : ℝ≥0∞) ↔
      ∫⁻ ω, ENNReal.ofReal (psiTrunc r (|X ω| / (K : ℝ))) ∂μ ≤ 1 :=
  ⟨fun hle ↦ lintegral_psiTrunc_div_le_one_of_le
      hX hK (hle.trans_eq ENNReal.ofReal_coe_nnreal.symm),
    fun hint ↦ iInf₂_le_of_le K hK (iInf_le _ hint)⟩

/-- **Infimum attainment at `psiTruncNorm`**: for a.e.-measurable $X \in L^{\Psi_r}(\mu)$ with
`psiTruncNorm r X μ > 0`, the modular integral at scale `psiTruncNorm r X μ` is at most $1$. -/
theorem lintegral_psiTrunc_div_psiTruncNorm_le_one {r : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    (hX : AEMeasurable X μ) (hmem : MemPsiTrunc r X μ) (hpos : 0 < psiTruncNorm r X μ) :
    ∫⁻ ω, ENNReal.ofReal (psiTrunc r (|X ω| / psiTruncNorm r X μ)) ∂μ ≤ 1 := by
  have hne0 : ePsiTruncNorm r X μ ≠ 0 := fun h0 ↦ by
    rw [psiTruncNorm_def, h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  exact (ePsiTruncNorm_le_coe_iff hX (ENNReal.toNNReal_pos hne0 hmem)).mp
    (ENNReal.coe_toNNReal hmem).symm.le

/-- Real-scale threshold characterization for `ePsiTruncNorm`. -/
theorem ePsiTruncNorm_le_ofReal_iff {r K : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    (hX : AEMeasurable X μ) (hK : 0 < K) :
    ePsiTruncNorm r X μ ≤ ENNReal.ofReal K ↔
      ∫⁻ ω, ENNReal.ofReal (psiTrunc r (|X ω| / K)) ∂μ ≤ 1 := by
  set p : ℝ≥0 := K.toNNReal
  have hp : (p : ℝ) = K := Real.coe_toNNReal K hK.le
  rw [← hp, ENNReal.ofReal_coe_nnreal]
  exact ePsiTruncNorm_le_coe_iff hX (Real.toNNReal_pos.mpr hK)

private lemma ePsiTruncNorm_const_mul_le (r c : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    ePsiTruncNorm r (fun ω ↦ c * X ω) μ ≤ ENNReal.ofReal |c| * ePsiTruncNorm r X μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : (fun ω : Ω ↦ (0 : ℝ) * X ω) = 0 := by ext ω; simp
    rw [h0]
    simp
  · set a : ℝ≥0 := |c|.toNNReal
    have ha : 0 < a := Real.toNNReal_pos.mpr (abs_pos.mpr hc)
    have ha_coe : (a : ℝ) = |c| := Real.coe_toNNReal |c| (abs_nonneg c)
    have ha0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ha.ne'
    rw [← ha_coe, ENNReal.ofReal_coe_nnreal,
      ← ENNReal.inv_mul_le_iff ha0 ENNReal.coe_ne_top, ePsiTruncNorm_def, ePsiTruncNorm_def]
    refine le_iInf₂ fun K hK ↦ le_iInf fun hmod ↦ ?_
    have haK : 0 < a * K := mul_pos ha hK
    have hint' : ∫⁻ ω, ENNReal.ofReal (psiTrunc r (|c * X ω| / ((a * K : ℝ≥0) : ℝ))) ∂μ ≤ 1 := by
      refine (lintegral_congr fun ω ↦ ?_).trans_le hmod
      congr 2
      rw [abs_mul, NNReal.coe_mul, ha_coe, mul_div_mul_left _ _ (abs_pos.mpr hc).ne']
    exact (mul_le_mul_of_nonneg_left (iInf₂_le_of_le (a * K) haK (iInf_le _ hint'))
      zero_le).trans_eq (by
        rw [ENNReal.coe_mul, ← mul_assoc, ENNReal.inv_mul_cancel ha0 ENNReal.coe_ne_top, one_mul])

/-- Positive homogeneity of `ePsiTruncNorm`:
`ePsiTruncNorm r (fun ω ↦ c * X ω) μ = ENNReal.ofReal |c| * ePsiTruncNorm r X μ`. -/
theorem ePsiTruncNorm_const_mul (r c : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    ePsiTruncNorm r (fun ω ↦ c * X ω) μ = ENNReal.ofReal |c| * ePsiTruncNorm r X μ := by
  refine le_antisymm (ePsiTruncNorm_const_mul_le r c X μ) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : (fun ω : Ω ↦ (0 : ℝ) * X ω) = 0 := by ext ω; simp
    rw [h0]
    simp
  · have hinv := ePsiTruncNorm_const_mul_le r c⁻¹ (fun ω ↦ c * X ω) μ
    have hcomp : (fun ω ↦ c⁻¹ * (c * X ω)) = X := by
      ext ω
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    rw [hcomp] at hinv
    have hmul := mul_le_mul_of_nonneg_left hinv (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal |c|)
    have hcancel : ENNReal.ofReal |c| * ENNReal.ofReal |c⁻¹| = 1 := by
      rw [← ENNReal.ofReal_mul (abs_nonneg c), abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr hc),
        ENNReal.ofReal_one]
    rwa [← mul_assoc, hcancel, one_mul] at hmul

/-- Positive homogeneity of `psiTruncNorm`:
`psiTruncNorm r (fun ω ↦ c * X ω) μ = |c| * psiTruncNorm r X μ`. -/
theorem psiTruncNorm_const_mul (r c : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    psiTruncNorm r (fun ω ↦ c * X ω) μ = |c| * psiTruncNorm r X μ := by
  rw [psiTruncNorm_def, ePsiTruncNorm_const_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), psiTruncNorm_def]

/-- Scaling stability of `MemPsiTrunc`: `MemPsiTrunc r X μ → MemPsiTrunc r (fun ω ↦ c * X ω) μ`. -/
theorem memPsiTrunc_const_mul {r : ℝ} (c : ℝ) {X : Ω → ℝ} {μ : Measure Ω}
    (hX : MemPsiTrunc r X μ) : MemPsiTrunc r (fun ω ↦ c * X ω) μ := by
  rw [memPsiTrunc_iff, ePsiTruncNorm_const_mul]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX

end PsiTruncNormAPI

/-! ### Polynomial $L^p$ moment bounds up to $2 \lfloor r/2 \rfloor_+$ -/

section MomentBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Even integer moment bound in terms of $j! \, K^{2j}$ for $1 \le j \le \lfloor r/2 \rfloor_+$. -/
theorem lintegral_abs_pow_two_mul_le_of_ePsiTruncNorm_le {r K : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    {j : ℕ} (hK : 0 < K) (hX : AEMeasurable X μ) (hle : ePsiTruncNorm r X μ ≤ ENNReal.ofReal K)
    (hj1 : 1 ≤ j) (hj2 : j ≤ ⌊r / 2⌋₊) :
    ∫⁻ ω, ENNReal.ofReal (|X ω| ^ (2 * j)) ∂μ ≤
      ENNReal.ofReal ((j.factorial : ℝ) * K ^ (2 * j)) := by
  have hmod := lintegral_psiTrunc_div_le_one_of_le hX hK hle
  have hfac : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
  have hpt : ∀ ω, ENNReal.ofReal (|X ω| ^ (2 * j)) ≤
      ENNReal.ofReal ((j.factorial : ℝ) * K ^ (2 * j)) *
        ENNReal.ofReal (psiTrunc r (|X ω| / K)) := fun ω ↦ by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiv := div_factorial_le_psiTrunc (x := |X ω| / K) hj1 hj2
    have hnn : 0 ≤ (j.factorial : ℝ) * K ^ (2 * j) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hdiv hnn
    refine le_trans ?_ hmul
    rw [div_pow]
    field_simp
    rfl
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (mul_le_mul_of_nonneg_left hmod zero_le).trans_eq (mul_one _)

/-- Even integer moment bound in terms of $(j K^2)^j$ for $1 \le j \le \lfloor r/2 \rfloor_+$. -/
theorem lintegral_abs_pow_two_mul_le_pow_of_ePsiTruncNorm_le {r K : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    {j : ℕ} (hK : 0 < K) (hX : AEMeasurable X μ) (hle : ePsiTruncNorm r X μ ≤ ENNReal.ofReal K)
    (hj1 : 1 ≤ j) (hj2 : j ≤ ⌊r / 2⌋₊) :
    ∫⁻ ω, ENNReal.ofReal (|X ω| ^ (2 * j)) ∂μ ≤
      ENNReal.ofReal (((j : ℝ) * K ^ 2) ^ j) := by
  refine (lintegral_abs_pow_two_mul_le_of_ePsiTruncNorm_le hK hX hle hj1 hj2).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hfac : (j.factorial : ℝ) ≤ (j : ℝ) ^ j := by exact_mod_cast Nat.factorial_le_pow j
  calc (j.factorial : ℝ) * K ^ (2 * j)
      ≤ (j : ℝ) ^ j * K ^ (2 * j) := mul_le_mul_of_nonneg_right hfac (by positivity)
    _ = ((j : ℝ) * K ^ 2) ^ j := by rw [pow_mul, ← mul_pow]

private lemma eLpNorm_ofReal_le_of_ePsiTruncNorm_le {r K p : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hr : 2 ≤ r) (hK : 0 < K) (hX : AEMeasurable X μ)
    (hle : ePsiTruncNorm r X μ ≤ ENNReal.ofReal K) (hp1 : 2 ≤ p)
    (hp2 : p ≤ 2 * (⌊r / 2⌋₊ : ℝ)) :
    eLpNorm X (ENNReal.ofReal p) μ ≤ ENNReal.ofReal (K * Real.sqrt p) := by
  set j : ℕ := ⌈p / 2⌉₊
  have hp_pos : 0 < p := by linarith
  have hj1 : 1 ≤ j := Nat.one_le_ceil_iff.mpr (by linarith)
  have hj2 : j ≤ ⌊r / 2⌋₊ := Nat.ceil_le.mpr (by linarith)
  have hp_le_2j : p ≤ 2 * (j : ℝ) := by have := Nat.le_ceil (p / 2); linarith
  have hj_le_p : (j : ℝ) ≤ p := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ p / 2)
    linarith
  have hfl_pos : 1 ≤ ⌊r / 2⌋₊ := (Nat.one_le_floor_iff (r / 2)).mpr (by linarith)
  have hp_le_q : ENNReal.ofReal p ≤ ((2 * j : ℕ) : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (by push_cast; exact hp_le_2j)
  have h2j_ne0 : ((2 * j : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2j_ne_top : ((2 * j : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine (eLpNorm_le_eLpNorm_of_exponent_le hp_le_q).trans ?_
  rw [eLpNorm_eq_eLpNorm' h2j_ne0 h2j_ne_top hX.aestronglyMeasurable, eLpNorm']
  have htoReal : ((2 * j : ℕ) : ℝ≥0∞).toReal = 2 * (j : ℝ) := by simp
  rw [htoReal]
  have hcongr : ∫⁻ ω, ‖X ω‖ₑ ^ (2 * (j : ℝ)) ∂μ = ∫⁻ ω, ENNReal.ofReal (|X ω| ^ (2 * j)) ∂μ :=
    lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by positivity : 0 ≤ 2 * (j : ℝ)),
        show (2 : ℝ) * (j : ℝ) = ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hcongr]
  have hpow := ENNReal.rpow_le_rpow
    (lintegral_abs_pow_two_mul_le_pow_of_ePsiTruncNorm_le hK hX hle hj1 hj2)
    (by positivity : 0 ≤ 1 / (2 * (j : ℝ)))
  have hbase_nn : 0 ≤ ((j : ℝ) * K ^ 2) ^ j := by positivity
  rw [ENNReal.ofReal_rpow_of_nonneg hbase_nn (by positivity : 0 ≤ 1 / (2 * (j : ℝ)))] at hpow
  refine hpow.trans (ENNReal.ofReal_le_ofReal ?_)
  have hj_ne0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrpow_eq : (((j : ℝ) * K ^ 2) ^ j) ^ (1 / (2 * (j : ℝ))) = K * Real.sqrt (j : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (j : ℝ) * (1 / (2 * (j : ℝ))) = 1 / 2 by field_simp,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hK.le, mul_comm]
  rw [hrpow_eq]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hj_le_p) hK.le

/-- **$L^p$ moment bound**: on a probability space, if $r \ge 2$ and
`ePsiTruncNorm r X μ ≤ ENNReal.ofReal K` ($K > 0$), then for $2 \le p \le 2\lfloor r/2 \rfloor_+$,
`∫ ω, |X ω| ^ p ∂μ ≤ (K * Real.sqrt p) ^ p`. -/
theorem integral_abs_rpow_le_of_ePsiTruncNorm_le {r K p : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hr : 2 ≤ r) (hK : 0 < K) (hX : AEMeasurable X μ)
    (hle : ePsiTruncNorm r X μ ≤ ENNReal.ofReal K) (hp1 : 2 ≤ p)
    (hp2 : p ≤ 2 * (⌊r / 2⌋₊ : ℝ)) :
    ∫ ω, |X ω| ^ p ∂μ ≤ (K * Real.sqrt p) ^ p := by
  have hp_pos : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have hlp := eLpNorm_ofReal_le_of_ePsiTruncNorm_le hr hK hX hle hp1 hp2
  rw [eLpNorm_eq_eLpNorm' hp_ne0 hp_ne_top hX.aestronglyMeasurable, eLpNorm',
    ENNReal.toReal_ofReal hp_pos.le] at hlp
  have hcongr : ∫⁻ ω, ‖X ω‖ₑ ^ p ∂μ = ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ :=
    lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
  rw [hcongr] at hlp
  have hlint : ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ ≤ ENNReal.ofReal ((K * Real.sqrt p) ^ p) := by
    have hpow := ENNReal.rpow_le_rpow hlp hp_pos.le
    have hnn : 0 ≤ K * Real.sqrt p := by positivity
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hnn hp_pos.le] at hpow
    exact hpow
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (hX.norm.pow_const p).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint

/-- **$L^p$-norm bound**: on a probability space, if $r \ge 2$ and
`ePsiTruncNorm r X μ ≤ ENNReal.ofReal K` ($K > 0$), then for $2 \le p \le 2\lfloor r/2 \rfloor_+$,
`(∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K * Real.sqrt p`. -/
theorem rpow_integral_abs_rpow_le_of_ePsiTruncNorm_le {r K p : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hr : 2 ≤ r) (hK : 0 < K) (hX : AEMeasurable X μ)
    (hle : ePsiTruncNorm r X μ ≤ ENNReal.ofReal K) (hp1 : 2 ≤ p)
    (hp2 : p ≤ 2 * (⌊r / 2⌋₊ : ℝ)) :
    (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ K * Real.sqrt p := by
  have hp_pos : 0 < p := by linarith
  have hint := integral_abs_rpow_le_of_ePsiTruncNorm_le hr hK hX hle hp1 hp2
  have hpow := Real.rpow_le_rpow
    (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hint (by positivity : 0 ≤ 1 / p)
  refine hpow.trans_eq ?_
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]

/-- **$L^p$ space membership** up to order $2\lfloor r/2 \rfloor_+$: on a probability space, if
$r \ge 2$ and `ePsiTruncNorm r X μ ≤ ENNReal.ofReal K` ($K > 0$), then
`MemLp X (ENNReal.ofReal p) μ` for every $p \le 2\lfloor r/2 \rfloor_+$. -/
theorem memLp_of_ePsiTruncNorm_le {r K p : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hr : 2 ≤ r) (hK : 0 < K) (hX : AEStronglyMeasurable X μ)
    (hle : ePsiTruncNorm r X μ ≤ ENNReal.ofReal K)
    (hp2 : p ≤ 2 * (⌊r / 2⌋₊ : ℝ)) :
    MemLp X (ENNReal.ofReal p) μ := by
  rw [memLp_iff]
  rcases le_total 2 p with hp2_ge | hp2_le
  · exact (eLpNorm_ofReal_le_of_ePsiTruncNorm_le hr hK hX.aemeasurable hle hp2_ge hp2).trans_lt
      ENNReal.ofReal_lt_top
  · have hfl_pos : 1 ≤ ⌊r / 2⌋₊ := (Nat.one_le_floor_iff (r / 2)).mpr (by linarith)
    have h2_le : (2 : ℝ) ≤ 2 * (⌊r / 2⌋₊ : ℝ) := by exact_mod_cast Nat.mul_le_mul_left 2 hfl_pos
    exact ((eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal hp2_le)).trans
      (eLpNorm_ofReal_le_of_ePsiTruncNorm_le hr hK hX.aemeasurable hle le_rfl h2_le)).trans_lt
      ENNReal.ofReal_lt_top

/-- **Existential-constant $L^p$ moment bound**: there exists an absolute constant $C_1 > 0$ such
that on any probability space, for $r \ge 2$ and `ePsiTruncNorm r X μ ≤ ENNReal.ofReal K` ($K > 0$),
`(∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ C₁ * K * Real.sqrt p` for all $2 \le p \le 2\lfloor r/2 \rfloor_+$.
-/
theorem exists_rpow_integral_abs_rpow_le_of_ePsiTruncNorm_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {r K p : ℝ} {X : Ω → ℝ},
      2 ≤ r → 0 < K → AEMeasurable X μ → ePsiTruncNorm r X μ ≤ ENNReal.ofReal K →
      2 ≤ p → p ≤ 2 * (⌊r / 2⌋₊ : ℝ) →
      (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) ≤ C₁ * K * Real.sqrt p :=
  ⟨1, zero_lt_one, fun hr hK hX hle hp1 hp2 ↦ by
    simpa only [one_mul] using rpow_integral_abs_rpow_le_of_ePsiTruncNorm_le hr hK hX hle hp1 hp2⟩

end MomentBounds

/-! ### Sub-Gaussian / sub-exponential mixture tail bounds -/

section TailBounds

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **High-threshold tail inequality**: on a probability space, if $r \ge 2$ and
`ePsiTruncNorm r X μ ≤ ENNReal.ofReal K` ($K > 0$), then for all $t \ge 2K$,
`μ.real {ω | t ≤ |X ω|} ≤ Real.exp (-(Real.log 2 / 4 * min (t ^ 2 / K ^ 2) (⌊r / 2⌋₊ : ℝ)))`. -/
theorem measureReal_abs_ge_le_of_ePsiTruncNorm_le {r K t : ℝ} {X : Ω → ℝ} {μ : Measure Ω}
    (hr : 2 ≤ r) (hK : 0 < K) (hX : AEMeasurable X μ)
    (hle : ePsiTruncNorm r X μ ≤ ENNReal.ofReal K) (ht : 2 * K ≤ t) :
    μ.real {ω | t ≤ |X ω|} ≤
      Real.exp (-(Real.log 2 / 4 * min (t ^ 2 / K ^ 2) (⌊r / 2⌋₊ : ℝ))) := by
  -- Step 1: choose the optimal even moment order `j = ⌊min (t^2 / (2 K^2)) ⌊r/2⌋₊⌋₊`.
  have ht_pos : 0 < t := by linarith
  have hfl_pos : 1 ≤ ⌊r / 2⌋₊ := (Nat.one_le_floor_iff (r / 2)).mpr (by linarith)
  have hfl_ge1 : (1 : ℝ) ≤ (⌊r / 2⌋₊ : ℝ) := by exact_mod_cast hfl_pos
  have ht2K : 1 ≤ t ^ 2 / (2 * K ^ 2) := by
    rw [one_le_div (by positivity)]
    nlinarith
  set u : ℝ := min (t ^ 2 / (2 * K ^ 2)) (⌊r / 2⌋₊ : ℝ)
  have hu1 : 1 ≤ u := le_min ht2K hfl_ge1
  set j : ℕ := ⌊u⌋₊
  have hj1 : 1 ≤ j := (Nat.one_le_floor_iff u).mpr hu1
  have hj2 : j ≤ ⌊r / 2⌋₊ := Nat.floor_le_of_le (min_le_right _ _)
  have hj_le_u : (j : ℝ) ≤ u := Nat.floor_le (by linarith)
  have hu_le_2j : u ≤ 2 * (j : ℝ) := by
    have hlt := Nat.lt_floor_add_one u
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    linarith
  have hmin_le_j : 1 / 4 * min (t ^ 2 / K ^ 2) (⌊r / 2⌋₊ : ℝ) ≤ (j : ℝ) := by
    have h1 : 1 / 2 * min (t ^ 2 / K ^ 2) (⌊r / 2⌋₊ : ℝ) ≤ u := by
      rw [mul_min_of_nonneg _ _ (by norm_num)]
      refine min_le_min ?_ ?_
      · rw [show (1 / 2 : ℝ) * (t ^ 2 / K ^ 2) = t ^ 2 / (2 * K ^ 2) by ring]
      · linarith
    linarith
  -- Step 2: apply Markov's inequality to `|X| ^ (2 * j)` and bound by `(j * K^2 / t^2) ^ j`.
  have hsub : {ω | t ≤ |X ω|} ⊆
      {ω | ENNReal.ofReal (t ^ (2 * j)) ≤ ENNReal.ofReal (|X ω| ^ (2 * j))} :=
    fun ω (hω : t ≤ |X ω|) ↦ ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht_pos.le hω (2 * j))
  have hmarkov := (mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans
    (mul_meas_ge_le_lintegral₀ (hX.norm.pow_const (2 * j)).ennreal_ofReal
      (ENNReal.ofReal (t ^ (2 * j))))
  have hmom := hmarkov.trans
    (lintegral_abs_pow_two_mul_le_pow_of_ePsiTruncNorm_le hK hX hle hj1 hj2)
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmom
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hto
  have hdiv : μ.real {ω | t ≤ |X ω|} ≤ ((j : ℝ) * K ^ 2 / t ^ 2) ^ j := by
    rw [div_pow, ← pow_mul]
    exact (le_div_iff₀' (by positivity : 0 < t ^ (2 * j))).mpr hto
  -- Step 3: conclude using `(j * K^2 / t^2) ≤ 1 / 2` and `j ≥ (1 / 4) * min (t^2 / K^2) ⌊r/2⌋₊`.
  have hbase : (j : ℝ) * K ^ 2 / t ^ 2 ≤ 1 / 2 := by
    have hju : (j : ℝ) ≤ t ^ 2 / (2 * K ^ 2) := hj_le_u.trans (min_le_left _ _)
    rw [div_le_div_iff₀ (by positivity) two_pos]
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * K ^ 2)).mp hju
    linarith
  have hpow2 : ((j : ℝ) * K ^ 2 / t ^ 2) ^ j ≤ (1 / 2 : ℝ) ^ j :=
    pow_le_pow_left₀ (by positivity) hbase j
  have hexp_eq : (1 / 2 : ℝ) ^ j = Real.exp (-((j : ℝ) * Real.log 2)) := by
    have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    rw [hhalf, ← Real.exp_nat_mul]
    congr 1
    ring
  refine (hdiv.trans hpow2).trans (hexp_eq.symm ▸ Real.exp_le_exp.mpr ?_)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

/-- **Uniform mixture tail bound**: there exist universal constants $c_0, c_1 > 0$ such that on
any probability space, for $r \ge 2$ and `ePsiTruncNorm r X μ ≤ ENNReal.ofReal K` ($K > 0$),
`μ.real {ω | t ≤ |X ω|} ≤ c₀ * Real.exp (-(c₁ * min (t ^ 2 / K ^ 2) (⌊r / 2⌋₊ : ℝ)))` for all
$t \ge 0$. -/
theorem exists_measureReal_abs_ge_le_of_ePsiTruncNorm_le :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {r K : ℝ} {X : Ω → ℝ}, 2 ≤ r → 0 < K → AEMeasurable X μ →
        ePsiTruncNorm r X μ ≤ ENNReal.ofReal K → ∀ t : ℝ, 0 ≤ t →
          μ.real {ω | t ≤ |X ω|} ≤
            c₀ * Real.exp (-(c₁ * min (t ^ 2 / K ^ 2) (⌊r / 2⌋₊ : ℝ))) := by
  refine ⟨2, two_pos, Real.log 2 / 4, div_pos (Real.log_pos one_lt_two) (by norm_num), ?_⟩
  intro Ω _ μ _ r K X hr hK hX hle t ht
  rcases le_total (2 * K) t with ht_ge | ht_le
  · exact (measureReal_abs_ge_le_of_ePsiTruncNorm_le hr hK hX hle ht_ge).trans
      (le_mul_of_one_le_left (Real.exp_nonneg _) one_le_two)
  · have hsq : t ^ 2 / K ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (sq_pos_of_pos hK)]
      nlinarith
    have hmin : min (t ^ 2 / K ^ 2) (⌊r / 2⌋₊ : ℝ) ≤ 4 := (min_le_left _ _).trans hsq
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hmul : Real.log 2 / 4 * min (t ^ 2 / K ^ 2) (⌊r / 2⌋₊ : ℝ) ≤ Real.log 2 := by nlinarith
    have hexp : 1 / 2 ≤ Real.exp (-(Real.log 2 / 4 * min (t ^ 2 / K ^ 2) (⌊r / 2⌋₊ : ℝ))) := by
      rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
        rw [Real.exp_neg, Real.exp_log two_pos, one_div]]
      exact Real.exp_le_exp.mpr (by linarith)
    exact (measureReal_le_one (μ := μ) (s := {ω | t ≤ |X ω|})).trans (by linarith)

end TailBounds

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive witness: `id` under `TauCeti.Probability.rademacherMeasure` has truncated $\Psi_r$
extended norm at most `ENNReal.ofReal 2` for every $r \ge 2$. -/
theorem ePsiTruncNorm_rademacherMeasure_le {r : ℝ} (hr : 2 ≤ r) :
    ePsiTruncNorm r id TauCeti.Probability.rademacherMeasure ≤ ENNReal.ofReal 2 := by
  have hae : (fun x : ℝ ↦ |x|) =ᵐ[TauCeti.Probability.rademacherMeasure] fun _ ↦ (1 : ℝ) := by
    rw [Filter.EventuallyEq, ae_iff, TauCeti.Probability.rademacherMeasure_eq, add_apply,
      smul_apply, smul_apply, Measure.dirac_apply' _ (by measurability),
      Measure.dirac_apply' _ (by measurability)]
    simp
  have hfl : 1 ≤ ⌊r / 2⌋₊ := (Nat.one_le_floor_iff (r / 2)).mpr (by linarith)
  have hgeom : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, (1 / 4 : ℝ) ^ j = (1 - (1 / 4 : ℝ) ^ n) / 3 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.succ_pos k), ih]
      ring
  have hpsi_le : psiTrunc r (1 / 2) ≤ 1 := by
    rw [psiTrunc_def]
    have hterm : ∀ j ∈ Finset.Icc 1 ⌊r / 2⌋₊,
        (1 / 2 : ℝ) ^ (2 * j) / (j.factorial : ℝ) ≤ (1 / 4 : ℝ) ^ j := fun j _ ↦ by
      have hfac1 : (1 : ℝ) ≤ (j.factorial : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos j)
      refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
      rw [pow_mul, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
      exact le_mul_of_one_le_right (by positivity) hfac1
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [hgeom]
    have hpow_nonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ ⌊r / 2⌋₊ := by positivity
    linarith
  have hmod : ∫⁻ x, ENNReal.ofReal (psiTrunc r (|id x| / ((2 : ℝ≥0) : ℝ)))
      ∂TauCeti.Probability.rademacherMeasure ≤ 1 := by
    have hcongr : (fun x : ℝ ↦ ENNReal.ofReal (psiTrunc r (|id x| / ((2 : ℝ≥0) : ℝ)))) =ᵐ[
        TauCeti.Probability.rademacherMeasure]
        fun _ ↦ ENNReal.ofReal (psiTrunc r (1 / 2)) :=
      hae.mono fun x hx ↦ by
        dsimp only at hx ⊢
        rw [id_eq, hx]
        norm_num
    rw [lintegral_congr_ae hcongr, lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hpsi_le
  rw [show ENNReal.ofReal 2 = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num]
  exact iInf₂_le_of_le (2 : ℝ≥0) two_pos (iInf_le _ hmod)

private lemma memPsiTrunc_two_map_geometricMeasure {p : unitInterval}
    (hp : (p : ℝ) = 1 / 2) (hp0 : p ≠ 0) :
    MemPsiTrunc 2 id ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) := by
  have hquad : ∀ n : ℕ, (n : ℝ) ^ 2 ≤ 4 * (3 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rcases lt_or_ge n 5 with hn | hn
      · interval_cases n <;> norm_num
      · have hn' : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hstep : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (3 / 2 : ℝ) * (n : ℝ) ^ 2 := by
          push_cast
          nlinarith
        calc ((n + 1 : ℕ) : ℝ) ^ 2
            ≤ (3 / 2 : ℝ) * (n : ℝ) ^ 2 := hstep
          _ ≤ (3 / 2 : ℝ) * (4 * (3 / 2 : ℝ) ^ n) :=
              mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = 4 * (3 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have hmeas1 :
      Measurable (fun x : ℝ ↦ ENNReal.ofReal (psiTrunc 2 (|id x| / ((4 : ℝ≥0) : ℝ)))) :=
    ENNReal.measurable_ofReal.comp ((measurable_psiTrunc 2).comp (measurable_norm.div_const _))
  have hmod :
      ∫⁻ x, ENNReal.ofReal (psiTrunc 2 (|id x| / ((4 : ℝ≥0) : ℝ)))
        ∂((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) ≤ 1 := by
    rw [lintegral_map hmeas1 (measurable_of_countable (Nat.cast : ℕ → ℝ))]
    have hcongr : (fun n : ℕ ↦ ENNReal.ofReal (psiTrunc 2 (|id (n : ℝ)| / ((4 : ℝ≥0) : ℝ)))) =
        fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ 2 / 16) := by
      ext n
      rw [id_eq, abs_of_nonneg (Nat.cast_nonneg n), psiTrunc_two]
      congr 1
      norm_num
      ring
    rw [hcongr, geometricMeasure_eq hp0, lintegral_sum_measure]
    have hterm : ∀ n : ℕ,
        ∫⁻ m : ℕ, ENNReal.ofReal ((m : ℝ) ^ 2 / 16)
          ∂(ENNReal.ofReal ((1 - (p : ℝ)) ^ n * (p : ℝ)) • Measure.dirac n) ≤
        ENNReal.ofReal ((1 / 8 : ℝ) * (3 / 4 : ℝ) ^ n) := fun n ↦ by
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
        ← ENNReal.ofReal_mul (geometricMeasure_nonneg p n)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hp_val : (1 - (p : ℝ)) ^ n * (p : ℝ) = (1 / 2 : ℝ) ^ (n + 1) := by
        rw [hp, pow_succ]
        ring
      rw [hp_val]
      calc (1 / 2 : ℝ) ^ (n + 1) * ((n : ℝ) ^ 2 / 16)
          ≤ (1 / 2 : ℝ) ^ (n + 1) * (4 * (3 / 2 : ℝ) ^ n / 16) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_right (hquad n) (by norm_num)
        _ = (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ n := by
            rw [pow_succ, show (3 / 4 : ℝ) = (1 / 2 : ℝ) * (3 / 2 : ℝ) by norm_num, mul_pow]
            ring
    refine (tsum_le_tsum hterm).trans ?_
    have hsum_nonneg : ∀ n : ℕ, 0 ≤ (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ n := fun _ ↦ by positivity
    have hsummable : Summable (fun n : ℕ ↦ (1 / 8 : ℝ) * (3 / 4 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg hsum_nonneg hsummable, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [memPsiTrunc_iff_lt_top]
  exact lt_of_le_of_lt (iInf₂_le_of_le (4 : ℝ≥0) (by norm_num) (iInf_le _ hmod))
    ENNReal.coe_lt_top

private lemma not_memOrliczPsi_two_map_geometricMeasure {p : unitInterval}
    (hp : (p : ℝ) = 1 / 2) (hp0 : p ≠ 0) :
    ¬ MemOrliczPsi 2 id ((geometricMeasure p).map (Nat.cast : ℕ → ℝ)) := by
  set ν : Measure ℕ := geometricMeasure p
  set μ : Measure ℝ := ν.map (Nat.cast : ℕ → ℝ)
  intro hmem
  rw [memOrliczPsi_iff] at hmem
  set c : ℝ≥0 := (eOrliczPsiNorm 2 (id : ℝ → ℝ) μ).toNNReal + 1
  have hc_pos : 0 < c := by positivity
  have hle_c : eOrliczPsiNorm 2 (id : ℝ → ℝ) μ ≤ (c : ℝ≥0∞) := by
    calc eOrliczPsiNorm 2 (id : ℝ → ℝ) μ
        = ((eOrliczPsiNorm 2 (id : ℝ → ℝ) μ).toNNReal : ℝ≥0∞) :=
          (ENNReal.coe_toNNReal hmem).symm
      _ ≤ (c : ℝ≥0∞) := ENNReal.coe_le_coe.mpr le_self_add
  have hint := (eOrliczPsiNorm_le_coe_iff two_pos aestronglyMeasurable_id hc_pos).mp hle_c
  have hmeas2 : Measurable (fun x : ℝ ↦ ENNReal.ofReal (psiOrlicz 2 (|id x| / (c : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      ((Real.continuous_exp.measurable.comp
        ((measurable_norm.div_const _).pow_const 2)).sub measurable_const)
  rw [lintegral_map hmeas2 (measurable_of_countable (Nat.cast : ℕ → ℝ))] at hint
  set N : ℕ := ⌈2 * (c : ℝ) ^ 2⌉₊ + 2
  have hN_ge2 : 2 ≤ N := Nat.le_add_left 2 _
  have hc_real_pos : (0 : ℝ) < (c : ℝ) := hc_pos
  have hN_sq : 2 * (N : ℝ) ≤ ((N : ℝ) / (c : ℝ)) ^ (2 : ℝ) := by
    have h1 : 2 * (c : ℝ) ^ 2 ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_add_right _ 2)
    rw [Real.rpow_two, div_pow, le_div_iff₀ (sq_pos_of_pos hc_real_pos)]
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith
  have hexp_ge4 : (4 : ℝ) ^ N ≤ Real.exp (((N : ℝ) / (c : ℝ)) ^ (2 : ℝ)) := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ zero_le_two hexp1.le 2
        _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    calc (4 : ℝ) ^ N ≤ (Real.exp 2) ^ N := pow_le_pow_left₀ (by norm_num) hexp2 N
      _ = Real.exp (2 * (N : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (((N : ℝ) / (c : ℝ)) ^ (2 : ℝ)) := Real.exp_le_exp.mpr hN_sq
  have hpow_gt : ∀ M : ℕ, 2 ≤ M → (2 : ℝ) ^ (M + 1) < (4 : ℝ) ^ M - 1 := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
      rw [pow_succ (4 : ℝ) k, pow_succ (2 : ℝ) (k + 1)]
      linarith
  have hsingle : ENNReal.ofReal (psiOrlicz 2 (|id (N : ℝ)| / (c : ℝ))) * ν {N} ≤ 1 := by
    have hset := (setLIntegral_le_lintegral ({N} : Set ℕ)
      (fun n : ℕ ↦ ENNReal.ofReal (psiOrlicz 2 (|id (n : ℝ)| / (c : ℝ))))).trans hint
    rwa [lintegral_singleton] at hset
  have hνN : ν {N} = ENNReal.ofReal ((1 / 2 : ℝ) ^ (N + 1)) := by
    dsimp [ν]
    rw [geometricMeasure_singleton hp0]
    congr 1
    rw [hp, pow_succ]
    ring
  rw [hνN, psiOrlicz_def, id_eq, abs_of_nonneg (Nat.cast_nonneg N),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr (Real.one_le_exp (by positivity))),
    ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hsingle
  have hcontra : 1 < (Real.exp (((N : ℝ) / (c : ℝ)) ^ (2 : ℝ)) - 1) * (1 / 2 : ℝ) ^ (N + 1) := by
    have hpos_pow : (0 : ℝ) < (1 / 2 : ℝ) ^ (N + 1) := by positivity
    calc (1 : ℝ) = (2 : ℝ) ^ (N + 1) * (1 / 2 : ℝ) ^ (N + 1) := by
          rw [← mul_pow]; norm_num
      _ < ((4 : ℝ) ^ N - 1) * (1 / 2 : ℝ) ^ (N + 1) :=
          mul_lt_mul_of_pos_right (hpow_gt N hN_ge2) hpos_pow
      _ ≤ (Real.exp (((N : ℝ) / (c : ℝ)) ^ (2 : ℝ)) - 1) * (1 / 2 : ℝ) ^ (N + 1) :=
          mul_le_mul_of_nonneg_right (sub_le_sub_right hexp_ge4 1) hpos_pow.le
  linarith

/-- Separation witness: the geometric law with parameter $1/2$ pushed forward to $\mathbb{R}$
belongs to $L^{\Psi_2}$ (`MemPsiTrunc 2 id μ`) while failing sub-Gaussianity
(`¬ MemOrliczPsi 2 id μ`). -/
theorem exists_memPsiTrunc_two_not_memOrliczPsi_two :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      MemPsiTrunc 2 id μ ∧ ¬ MemOrliczPsi 2 id μ := by
  set p : unitInterval := ⟨1 / 2, by norm_num⟩
  have hp : (p : ℝ) = 1 / 2 := rfl
  have hp0 : p ≠ 0 := by
    intro h
    have h1 : (p : ℝ) = 0 := congrArg Subtype.val h
    norm_num [p] at h1
  set μ : Measure ℝ := (geometricMeasure p).map (Nat.cast : ℕ → ℝ)
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable).mpr inferInstance
  exact ⟨μ, hprob, memPsiTrunc_two_map_geometricMeasure hp hp0,
    not_memOrliczPsi_two_map_geometricMeasure hp hp0⟩

end Witnesses

end ProbabilityTheory

end
