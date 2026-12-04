module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import TauCeti.Probability.Distributions.FoldedNormal.Moments

/-!
# Folded Normal Exponential Moments and Quadratic Difference Bounds

This module defines the centered exponential moment of the folded standard normal distribution,
`ProbabilityTheory.foldedNormalExpTail`, given explicitly for $\delta \in \mathbb{R}$ by
$\omega(\delta) = 2 e^{\delta^2 / 2} \Phi(\delta) - 1$, where
$\Phi = \mathrm{cdf}(\mathcal{N}(0, 1))$ is the standard normal cumulative distribution function.

Using the moment-generating function of the folded standard normal distribution, we
identify $\omega(\delta) = \int_{\mathbb{R}} (e^{\delta |r|} - 1)\,\mathrm{d}\mathcal{N}(0, 1)(r)$,
prove strict monotonicity and sign characterizations, derive the exact dyadic squared-deviation
identity
$\omega(2\delta) - 2\omega(\delta) =
\int_{\mathbb{R}} (e^{\delta |r|} - 1)^2\,\mathrm{d}\mathcal{N}(0, 1)(r)$,
establish the quantitative $O(\delta^2)$ upper bound on bounded intervals $|\delta| \le R$, and
prove that no global quadratic constant exists on $[0, \infty)$ or $\mathbb{R}$.

## Main declarations

- `ProbabilityTheory.foldedNormalExpTail`, `ProbabilityTheory.foldedNormalExpTail_def`,
  `ProbabilityTheory.foldedNormalExpTail_zero`: definition of $\omega(\delta)$, definitional
  unfolding, and vanishing at $\delta = 0$.
- `ProbabilityTheory.integrable_exp_mul_abs_sub_one_gaussianReal`,
  `ProbabilityTheory.foldedNormalExpTail_eq_integral`: integrability of
  $r \mapsto e^{\delta |r|} - 1$ and integral identity
  $\omega(\delta) = \int (e^{\delta |r|} - 1)\,\mathrm{d}\mathcal{N}(0, 1)$.
- `ProbabilityTheory.strictMono_foldedNormalExpTail`,
  `ProbabilityTheory.monotone_foldedNormalExpTail`,
  `ProbabilityTheory.foldedNormalExpTail_nonneg_iff`,
  `ProbabilityTheory.foldedNormalExpTail_nonneg`,
  `ProbabilityTheory.foldedNormalExpTail_pos_iff`,
  `ProbabilityTheory.foldedNormalExpTail_pos`,
  `ProbabilityTheory.foldedNormalExpTail_neg_iff`,
  `ProbabilityTheory.foldedNormalExpTail_neg_of_neg`,
  `ProbabilityTheory.foldedNormalExpTail_nonpos_iff`,
  `ProbabilityTheory.foldedNormalExpTail_nonpos`:
  strict monotonicity and exact sign characterizations across $\mathbb{R}$.
- `ProbabilityTheory.integrable_exp_mul_abs_sub_one_sq_gaussianReal`,
  `ProbabilityTheory.foldedNormalExpTail_two_mul_sub_two_mul`,
  `ProbabilityTheory.foldedNormalExpTail_two_mul_sub_two_mul_nonneg`,
  `ProbabilityTheory.foldedNormalExpTail_two_mul_sub_two_mul_pos`: exact dyadic difference identity
  and nonnegativity / strict positivity for $\delta \ne 0$.
- `ProbabilityTheory.foldedNormalExpTail_two_mul_sub_two_mul_le`: bounded-interval $O(\delta^2)$
  upper bound $\omega(2\delta) - 2\omega(\delta) \le
  2(2 e^{(2R+1)^2/2}\Phi(2R+1))\delta^2$ for $|\delta| \le R$.
- `ProbabilityTheory.foldedNormalExpTail_two_mul_sub_two_mul_le_one`,
  `ProbabilityTheory.foldedNormalExpTail_two_sub_two_mul_one_pos`,
  `ProbabilityTheory.foldedNormalExpTail_two_sub_two_mul_one_le`,
  `ProbabilityTheory.foldedNormalExpTail_neg_one_lt_zero`,
  `ProbabilityTheory.not_exists_const_foldedNormalExpTail_two_mul_sub_two_mul_le_of_nonneg`,
  `ProbabilityTheory.not_exists_const_foldedNormalExpTail_two_mul_sub_two_mul_le_univ`: explicit
  $R = 1$ bounds, negative-axis evaluation, and non-existence of a global quadratic constant on
  $[0, \infty)$ or $\mathbb{R}$.
-/

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace ProbabilityTheory

/-! ### Definition and Integral Representation -/

/-- Centered exponential moment $\omega(\delta) = 2 e^{\delta^2 / 2} \Phi(\delta) - 1$ of the
folded standard normal distribution $|Z|$ for $Z \sim \mathcal{N}(0, 1)$, where
$\Phi = \mathrm{cdf}(\mathcal{N}(0, 1))$. -/
@[expose] public def foldedNormalExpTail (δ : ℝ) : ℝ :=
  2 * Real.exp (δ ^ 2 / 2) * cdf (gaussianReal 0 1) δ - 1

/-- Definitional unfolding of `ProbabilityTheory.foldedNormalExpTail`. -/
public theorem foldedNormalExpTail_def (δ : ℝ) :
    foldedNormalExpTail δ = 2 * Real.exp (δ ^ 2 / 2) * cdf (gaussianReal 0 1) δ - 1 :=
  rfl

/-- At $\delta = 0$, the centered folded-normal exponential moment vanishes. -/
@[simp, grind =]
public theorem foldedNormalExpTail_zero : foldedNormalExpTail 0 = 0 := by
  rw [foldedNormalExpTail_def, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  norm_num

private lemma foldedNormalMeasure_zero_one :
    TauCeti.Probability.foldedNormalMeasure 0 1 = (gaussianReal 0 1).map (|·|) := by
  rw [TauCeti.Probability.foldedNormalMeasure_of_scale_pos one_pos]
  simp

private lemma integrable_exp_mul_abs_gaussianReal (δ : ℝ) :
    Integrable (fun r : ℝ ↦ Real.exp (δ * |r|)) (gaussianReal 0 1) := by
  have hint : Integrable (fun x : ℝ ↦ Real.exp (δ * x))
      ((gaussianReal 0 1).map (|·|)) := by
    rw [← foldedNormalMeasure_zero_one]
    exact TauCeti.Probability.integrable_exp_mul_id_foldedNormalMeasure 0 1 δ
  exact (integrable_map_measure (by fun_prop)
    continuous_abs.measurable.aemeasurable).mp hint

private lemma integral_exp_mul_abs_gaussianReal (δ : ℝ) :
    (∫ r : ℝ, Real.exp (δ * |r|) ∂(gaussianReal 0 1)) =
      2 * Real.exp (δ ^ 2 / 2) * cdf (gaussianReal 0 1) δ := by
  have hmgf := TauCeti.Probability.mgf_id_foldedNormalMeasure 0 one_pos δ
  simp only [zero_mul, one_pow, one_mul, zero_div, neg_zero, zero_add] at hmgf
  rw [mgf, foldedNormalMeasure_zero_one,
    integral_map continuous_abs.measurable.aemeasurable (by fun_prop)] at hmgf
  simp only [id_eq] at hmgf
  linarith

/-- For every $\delta \in \mathbb{R}$, the integrand $r \mapsto e^{\delta |r|} - 1$ is integrable
with respect to the standard normal measure `gaussianReal 0 1`. -/
public theorem integrable_exp_mul_abs_sub_one_gaussianReal (δ : ℝ) :
    Integrable (fun r : ℝ ↦ Real.exp (δ * |r|) - 1) (gaussianReal 0 1) :=
  (integrable_exp_mul_abs_gaussianReal δ).sub (integrable_const 1)

/-- Integral representation
$\omega(\delta) = \int_{\mathbb{R}} (e^{\delta |r|} - 1)\,\mathrm{d}\mathcal{N}(0, 1)(r)$ for every
$\delta \in \mathbb{R}$. -/
public theorem foldedNormalExpTail_eq_integral (δ : ℝ) :
    foldedNormalExpTail δ = ∫ r : ℝ, (Real.exp (δ * |r|) - 1) ∂(gaussianReal 0 1) := by
  rw [foldedNormalExpTail_def, integral_sub (integrable_exp_mul_abs_gaussianReal δ)
    (integrable_const 1), integral_const, integral_exp_mul_abs_gaussianReal]
  simp [measureReal_def]

/-! ### Monotonicity and Sign Characterizations -/

/-- `ProbabilityTheory.foldedNormalExpTail` is strictly increasing on $\mathbb{R}$. -/
public theorem strictMono_foldedNormalExpTail : StrictMono foldedNormalExpTail := by
  intro δ₁ δ₂ hlt
  rw [foldedNormalExpTail_eq_integral, foldedNormalExpTail_eq_integral, ← sub_pos,
    ← integral_sub (integrable_exp_mul_abs_sub_one_gaussianReal δ₂)
      (integrable_exp_mul_abs_sub_one_gaussianReal δ₁)]
  have hsub_eq : (fun r : ℝ ↦ (Real.exp (δ₂ * |r|) - 1) - (Real.exp (δ₁ * |r|) - 1)) =
      fun r : ℝ ↦ Real.exp (δ₂ * |r|) - Real.exp (δ₁ * |r|) := by
    ext r
    ring
  rw [hsub_eq]
  have hint : Integrable (fun r : ℝ ↦ Real.exp (δ₂ * |r|) - Real.exp (δ₁ * |r|))
      (gaussianReal 0 1) :=
    (integrable_exp_mul_abs_gaussianReal δ₂).sub (integrable_exp_mul_abs_gaussianReal δ₁)
  have hnonneg : ∀ r : ℝ, 0 ≤ Real.exp (δ₂ * |r|) - Real.exp (δ₁ * |r|) := by
    intro r
    exact sub_nonneg.mpr (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlt.le (abs_nonneg r)))
  set c : ℝ := Real.exp (min 0 (2 * δ₁)) * (Real.exp (δ₂ - δ₁) - 1)
  have hc_pos : 0 < c :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (sub_pos.mpr hlt)))
  have hmeas_pos : 0 < (gaussianReal 0 1).real (Ioo 1 2) :=
    TauCeti.Probability.measureReal_gaussianReal_pos 0 one_ne_zero
      (l := ((1 : ℝ) : EReal)) (r := ((2 : ℝ) : EReal)) (EReal.coe_lt_coe_iff.2 one_lt_two)
      (by rw [EReal.preimage_coe_Ioo])
  have hc_le : c * (gaussianReal 0 1).real (Ioo 1 2) ≤
      ∫ r in Ioo 1 2, (Real.exp (δ₂ * |r|) - Real.exp (δ₁ * |r|)) ∂(gaussianReal 0 1) := by
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ c) (Ioo 1 2) (gaussianReal 0 1) :=
      integrableOn_const
    have hle_on : ∀ r ∈ Ioo (1 : ℝ) 2, c ≤ Real.exp (δ₂ * |r|) - Real.exp (δ₁ * |r|) := by
      intro r hr
      have hr1 : 1 < |r| := (hr.1).trans_le (le_abs_self r)
      have hr2 : |r| < 2 := by
        rw [abs_of_pos (zero_lt_one.trans hr.1)]
        exact hr.2
      have hexp1 : Real.exp (min 0 (2 * δ₁)) ≤ Real.exp (δ₁ * |r|) := by
        refine Real.exp_le_exp.mpr ?_
        rcases le_or_gt 0 δ₁ with hδ₁ | hδ₁
        · exact (min_le_left _ _).trans (mul_nonneg hδ₁ (abs_nonneg r))
        · refine (min_le_right _ _).trans ?_
          nlinarith
      have hexp2 : Real.exp (δ₂ - δ₁) - 1 ≤ Real.exp ((δ₂ - δ₁) * |r|) - 1 := by
        refine sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1
        nlinarith [sub_pos.mpr hlt]
      have hfac : Real.exp (δ₂ * |r|) - Real.exp (δ₁ * |r|) =
          Real.exp (δ₁ * |r|) * (Real.exp ((δ₂ - δ₁) * |r|) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        ring_nf
      rw [hfac]
      exact mul_le_mul hexp1 hexp2 (sub_nonneg.mpr (Real.one_le_exp (sub_pos.mpr hlt).le))
        (Real.exp_pos _).le
    calc
      c * (gaussianReal 0 1).real (Ioo 1 2)
          = ∫ _ in Ioo 1 2, c ∂(gaussianReal 0 1) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ r in Ioo 1 2, (Real.exp (δ₂ * |r|) - Real.exp (δ₁ * |r|)) ∂(gaussianReal 0 1) :=
          setIntegral_mono_on hconst_int hint.integrableOn measurableSet_Ioo hle_on
  have hset_le : (∫ r in Ioo 1 2, (Real.exp (δ₂ * |r|) - Real.exp (δ₁ * |r|)) ∂(gaussianReal 0 1)) ≤
      ∫ r : ℝ, (Real.exp (δ₂ * |r|) - Real.exp (δ₁ * |r|)) ∂(gaussianReal 0 1) :=
    setIntegral_le_integral hint (ae_of_all _ hnonneg)
  exact (mul_pos hc_pos hmeas_pos).trans_le (hc_le.trans hset_le)

/-- `ProbabilityTheory.foldedNormalExpTail` is monotone nondecreasing on $\mathbb{R}$. -/
public theorem monotone_foldedNormalExpTail : Monotone foldedNormalExpTail :=
  strictMono_foldedNormalExpTail.monotone

/-- Exact sign equivalence: `0 ≤ foldedNormalExpTail δ` if and only if `0 ≤ δ`. -/
public theorem foldedNormalExpTail_nonneg_iff {δ : ℝ} : 0 ≤ foldedNormalExpTail δ ↔ 0 ≤ δ := by
  conv_lhs => rw [← foldedNormalExpTail_zero]
  exact strictMono_foldedNormalExpTail.le_iff_le

/-- Nonnegativity of `ProbabilityTheory.foldedNormalExpTail` on $[0, \infty)$. -/
public theorem foldedNormalExpTail_nonneg {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ foldedNormalExpTail δ :=
  foldedNormalExpTail_nonneg_iff.mpr hδ

/-- Exact strict positivity equivalence: `0 < foldedNormalExpTail δ` if and only if `0 < δ`. -/
public theorem foldedNormalExpTail_pos_iff {δ : ℝ} : 0 < foldedNormalExpTail δ ↔ 0 < δ := by
  conv_lhs => rw [← foldedNormalExpTail_zero]
  exact strictMono_foldedNormalExpTail.lt_iff_lt

/-- Strict positivity of `ProbabilityTheory.foldedNormalExpTail` on $(0, \infty)$. -/
public theorem foldedNormalExpTail_pos {δ : ℝ} (hδ : 0 < δ) : 0 < foldedNormalExpTail δ :=
  foldedNormalExpTail_pos_iff.mpr hδ

/-- Exact strict negativity equivalence: `foldedNormalExpTail δ < 0` if and only if `δ < 0`. -/
public theorem foldedNormalExpTail_neg_iff {δ : ℝ} : foldedNormalExpTail δ < 0 ↔ δ < 0 := by
  conv_lhs => rw [← foldedNormalExpTail_zero]
  exact strictMono_foldedNormalExpTail.lt_iff_lt

/-- Strict negativity of `ProbabilityTheory.foldedNormalExpTail` on $(-\infty, 0)$. -/
public theorem foldedNormalExpTail_neg_of_neg {δ : ℝ} (hδ : δ < 0) : foldedNormalExpTail δ < 0 :=
  foldedNormalExpTail_neg_iff.mpr hδ

/-- Exact nonpositivity equivalence: `foldedNormalExpTail δ ≤ 0` if and only if `δ ≤ 0`. -/
public theorem foldedNormalExpTail_nonpos_iff {δ : ℝ} : foldedNormalExpTail δ ≤ 0 ↔ δ ≤ 0 := by
  conv_lhs => rw [← foldedNormalExpTail_zero]
  exact strictMono_foldedNormalExpTail.le_iff_le

/-- Nonpositivity of `ProbabilityTheory.foldedNormalExpTail` on $(-\infty, 0]$. -/
public theorem foldedNormalExpTail_nonpos {δ : ℝ} (hδ : δ ≤ 0) : foldedNormalExpTail δ ≤ 0 :=
  foldedNormalExpTail_nonpos_iff.mpr hδ

/-- Negative-axis evaluation: `foldedNormalExpTail (-1) < 0`. -/
public theorem foldedNormalExpTail_neg_one_lt_zero : foldedNormalExpTail (-1) < 0 :=
  foldedNormalExpTail_neg_of_neg (by norm_num)

/-! ### Exact Dyadic Difference Identity and Bounded-Interval Quadratic Bounds -/

/-- For every $\delta \in \mathbb{R}$, the squared deviation $r \mapsto (e^{\delta |r|} - 1)^2$ is
integrable with respect to `gaussianReal 0 1`. -/
public theorem integrable_exp_mul_abs_sub_one_sq_gaussianReal (δ : ℝ) :
    Integrable (fun r : ℝ ↦ (Real.exp (δ * |r|) - 1) ^ 2) (gaussianReal 0 1) := by
  have hfun : (fun r : ℝ ↦ (Real.exp (δ * |r|) - 1) ^ 2) =
      fun r : ℝ ↦ (Real.exp ((2 * δ) * |r|) - 1) - 2 * (Real.exp (δ * |r|) - 1) := by
    ext r
    have hexp : Real.exp ((2 * δ) * |r|) = Real.exp (δ * |r|) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [hexp]
    ring
  rw [hfun]
  exact (integrable_exp_mul_abs_sub_one_gaussianReal (2 * δ)).sub
    ((integrable_exp_mul_abs_sub_one_gaussianReal δ).const_mul 2)

/-- Exact squared-deviation identity for the dyadic difference of
`ProbabilityTheory.foldedNormalExpTail`:
$\omega(2\delta) - 2\omega(\delta) =
\int_{\mathbb{R}} (e^{\delta |r|} - 1)^2\,\mathrm{d}\mathcal{N}(0, 1)(r)$. -/
public theorem foldedNormalExpTail_two_mul_sub_two_mul (δ : ℝ) :
    foldedNormalExpTail (2 * δ) - 2 * foldedNormalExpTail δ =
      ∫ r : ℝ, (Real.exp (δ * |r|) - 1) ^ 2 ∂(gaussianReal 0 1) := by
  rw [foldedNormalExpTail_eq_integral (2 * δ), foldedNormalExpTail_eq_integral δ,
    ← integral_const_mul 2, ← integral_sub (integrable_exp_mul_abs_sub_one_gaussianReal (2 * δ))
      ((integrable_exp_mul_abs_sub_one_gaussianReal δ).const_mul 2)]
  refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  dsimp only
  have hexp : Real.exp ((2 * δ) * |r|) = Real.exp (δ * |r|) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp]
  ring

/-- Global nonnegativity of the dyadic difference
`0 ≤ foldedNormalExpTail (2 * δ) - 2 * foldedNormalExpTail δ` for all $\delta \in \mathbb{R}$. -/
public theorem foldedNormalExpTail_two_mul_sub_two_mul_nonneg (δ : ℝ) :
    0 ≤ foldedNormalExpTail (2 * δ) - 2 * foldedNormalExpTail δ := by
  rw [foldedNormalExpTail_two_mul_sub_two_mul]
  exact integral_nonneg fun r ↦ sq_nonneg _

/-- Strict positivity of the dyadic difference
`0 < foldedNormalExpTail (2 * δ) - 2 * foldedNormalExpTail δ` for every nonzero $\delta \ne 0$. -/
public theorem foldedNormalExpTail_two_mul_sub_two_mul_pos {δ : ℝ} (hδ : δ ≠ 0) :
    0 < foldedNormalExpTail (2 * δ) - 2 * foldedNormalExpTail δ := by
  rw [foldedNormalExpTail_two_mul_sub_two_mul]
  have hint := integrable_exp_mul_abs_sub_one_sq_gaussianReal δ
  set c : ℝ := (1 - Real.exp (-|δ|)) ^ 2
  have hexp_lt : Real.exp (-|δ|) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (abs_pos.mpr hδ))
  have hc_pos : 0 < c := sq_pos_of_pos (sub_pos.mpr hexp_lt)
  have hmeas_pos : 0 < (gaussianReal 0 1).real (Ioi 1) := by
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 1]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  have hmono_one_sub : ∀ {x : ℝ}, 0 ≤ x → 1 - Real.exp (-x) ≤ Real.exp x - 1 := by
    intro x hx
    have hmul : (1 - Real.exp (-x)) * Real.exp x ≤ (Real.exp x - 1) * Real.exp x := by
      have h1 : (1 - Real.exp (-x)) * Real.exp x = Real.exp x - 1 := by
        rw [sub_mul, one_mul, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero x)]
      rw [h1]
      exact le_mul_of_one_le_right (sub_nonneg.mpr (Real.one_le_exp hx)) (Real.one_le_exp hx)
    exact le_of_mul_le_mul_right hmul (Real.exp_pos x)
  have hle_on : ∀ r ∈ Ioi (1 : ℝ), c ≤ (Real.exp (δ * |r|) - 1) ^ 2 := by
    intro r hr
    have hr1 : 1 < |r| := hr.trans_le (le_abs_self r)
    have h1 : 1 - Real.exp (-|δ|) ≤ |Real.exp (δ * |r|) - 1| := by
      rcases le_or_gt 0 δ with hδ0 | hδ0
      · have hle : |δ| ≤ δ * |r| := by
          rw [abs_of_nonneg hδ0]
          exact le_mul_of_one_le_right hδ0 hr1.le
        have hpos : 0 ≤ Real.exp (δ * |r|) - 1 :=
          sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hδ0 (abs_nonneg r)))
        rw [abs_of_nonneg hpos]
        exact (hmono_one_sub (abs_nonneg δ)).trans (sub_le_sub_right (Real.exp_le_exp.mpr hle) 1)
      · have hle : δ * |r| ≤ -|δ| := by
          rw [abs_of_neg hδ0, neg_neg]
          nlinarith
        have hneg : Real.exp (δ * |r|) - 1 ≤ 0 :=
          sub_nonpos.mpr
            (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hδ0.le (abs_nonneg r)))
        rw [abs_of_nonpos hneg, neg_sub]
        exact sub_le_sub_left (Real.exp_le_exp.mpr hle) 1
    rw [← sq_abs (Real.exp (δ * |r|) - 1)]
    exact sq_le_sq' (by linarith [sub_pos.mpr hexp_lt]) h1
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c) (Ioi 1) (gaussianReal 0 1) :=
    integrableOn_const
  have hset_le : c * (gaussianReal 0 1).real (Ioi 1) ≤
      ∫ r in Ioi 1, (Real.exp (δ * |r|) - 1) ^ 2 ∂(gaussianReal 0 1) := by
    calc
      c * (gaussianReal 0 1).real (Ioi 1)
          = ∫ _ in Ioi 1, c ∂(gaussianReal 0 1) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ r in Ioi 1, (Real.exp (δ * |r|) - 1) ^ 2 ∂(gaussianReal 0 1) :=
          setIntegral_mono_on hconst_int hint.integrableOn measurableSet_Ioi hle_on
  exact (mul_pos hc_pos hmeas_pos).trans_le
    (hset_le.trans (setIntegral_le_integral hint (ae_of_all _ fun r ↦ sq_nonneg _)))

private lemma abs_exp_sub_one_le_abs_mul_exp_abs (u : ℝ) :
    |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hu)), abs_of_nonneg hu]
    have hle : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
    have hmul : (-u + 1) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
      mul_le_mul_of_nonneg_right hle (Real.exp_pos u).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hu.le)), neg_sub, abs_of_neg hu]
    have h1 : 1 - Real.exp u ≤ -u := by linarith [Real.add_one_le_exp u]
    exact h1.trans
      (le_mul_of_one_le_right (neg_nonneg.mpr hu.le) (Real.one_le_exp (neg_nonneg.mpr hu.le)))

private lemma sq_le_two_mul_exp_abs (r : ℝ) : r ^ 2 ≤ 2 * Real.exp |r| := by
  have h := Real.pow_div_factorial_le_exp (x := |r|) (abs_nonneg r) 2
  rw [sq_abs] at h
  norm_num [Nat.factorial] at h
  linarith

/-- Quadratic $O(\delta^2)$ upper bound for the dyadic difference
`foldedNormalExpTail (2 * δ) - 2 * foldedNormalExpTail δ` on bounded intervals $|\delta| \le R$. -/
public theorem foldedNormalExpTail_two_mul_sub_two_mul_le {R δ : ℝ} (hδ : |δ| ≤ R) :
    foldedNormalExpTail (2 * δ) - 2 * foldedNormalExpTail δ ≤
      2 * (2 * Real.exp ((2 * R + 1) ^ 2 / 2) * cdf (gaussianReal 0 1) (2 * R + 1)) * δ ^ 2 := by
  rw [foldedNormalExpTail_two_mul_sub_two_mul]
  have hint_sq := integrable_exp_mul_abs_sub_one_sq_gaussianReal δ
  have hint_rhs : Integrable (fun r : ℝ ↦ 2 * δ ^ 2 * Real.exp ((2 * R + 1) * |r|))
      (gaussianReal 0 1) :=
    (integrable_exp_mul_abs_gaussianReal (2 * R + 1)).const_mul (2 * δ ^ 2)
  have hpt : ∀ r : ℝ, (Real.exp (δ * |r|) - 1) ^ 2 ≤
      2 * δ ^ 2 * Real.exp ((2 * R + 1) * |r|) := by
    intro r
    have h1 : |Real.exp (δ * |r|) - 1| ≤ |δ| * |r| * Real.exp (|δ| * |r|) := by
      simpa only [abs_mul, abs_abs] using abs_exp_sub_one_le_abs_mul_exp_abs (δ * |r|)
    have hsq : (Real.exp (δ * |r|) - 1) ^ 2 ≤ δ ^ 2 * r ^ 2 * Real.exp (2 * |δ| * |r|) := by
      calc
        (Real.exp (δ * |r|) - 1) ^ 2
            = |Real.exp (δ * |r|) - 1| ^ 2 := (sq_abs _).symm
        _ ≤ (|δ| * |r| * Real.exp (|δ| * |r|)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = δ ^ 2 * r ^ 2 * Real.exp (2 * |δ| * |r|) := by
            rw [mul_pow, mul_pow, sq_abs, sq_abs, ← Real.exp_nat_mul]
            congr 2
            ring
    have hexp_mono : Real.exp (2 * |δ| * |r|) ≤ Real.exp (2 * R * |r|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hδ zero_le_two) (abs_nonneg r))
    calc
      (Real.exp (δ * |r|) - 1) ^ 2
          ≤ δ ^ 2 * r ^ 2 * Real.exp (2 * |δ| * |r|) := hsq
      _ ≤ δ ^ 2 * (2 * Real.exp |r|) * Real.exp (2 * R * |r|) := by
          gcongr
          exact sq_le_two_mul_exp_abs r
      _ = 2 * δ ^ 2 * (Real.exp (2 * R * |r|) * Real.exp |r|) := by ring
      _ = 2 * δ ^ 2 * Real.exp ((2 * R + 1) * |r|) := by
          rw [← Real.exp_add]
          congr 2
          ring
  calc
    ∫ r : ℝ, (Real.exp (δ * |r|) - 1) ^ 2 ∂(gaussianReal 0 1)
        ≤ ∫ r : ℝ, (2 * δ ^ 2 * Real.exp ((2 * R + 1) * |r|)) ∂(gaussianReal 0 1) :=
          integral_mono hint_sq hint_rhs hpt
    _ = 2 * δ ^ 2 * ∫ r : ℝ, Real.exp ((2 * R + 1) * |r|) ∂(gaussianReal 0 1) :=
          integral_const_mul (2 * δ ^ 2) _
    _ = 2 * (2 * Real.exp ((2 * R + 1) ^ 2 / 2) * cdf (gaussianReal 0 1) (2 * R + 1)) * δ ^ 2 := by
          rw [integral_exp_mul_abs_gaussianReal (2 * R + 1)]
          ring

/-! ### Concrete Positive and Sharpness Witnesses -/

/-- Bounded-interval witness specialized at $R = 1$: for all $|\delta| \le 1$,
$\omega(2\delta) - 2\omega(\delta) \le 2(2 e^{9/2} \Phi(3))\delta^2$. -/
theorem foldedNormalExpTail_two_mul_sub_two_mul_le_one {δ : ℝ} (hδ : |δ| ≤ 1) :
    foldedNormalExpTail (2 * δ) - 2 * foldedNormalExpTail δ ≤
      2 * (2 * Real.exp (9 / 2) * cdf (gaussianReal 0 1) 3) * δ ^ 2 := by
  have h := foldedNormalExpTail_two_mul_sub_two_mul_le hδ
  rwa [show (2 : ℝ) * 1 + 1 = 3 by norm_num, show (3 : ℝ) ^ 2 / 2 = 9 / 2 by norm_num] at h

/-- Concrete positive witness at $\delta = 1$:
`0 < foldedNormalExpTail 2 - 2 * foldedNormalExpTail 1`. -/
theorem foldedNormalExpTail_two_sub_two_mul_one_pos :
    0 < foldedNormalExpTail 2 - 2 * foldedNormalExpTail 1 := by
  simpa only [mul_one] using foldedNormalExpTail_two_mul_sub_two_mul_pos one_ne_zero

/-- Concrete explicit upper bound at $\delta = 1$:
`foldedNormalExpTail 2 - 2 * foldedNormalExpTail 1 ≤ 4 * Real.exp (9 / 2)`. -/
theorem foldedNormalExpTail_two_sub_two_mul_one_le :
    foldedNormalExpTail 2 - 2 * foldedNormalExpTail 1 ≤ 4 * Real.exp (9 / 2) := by
  have h := foldedNormalExpTail_two_mul_sub_two_mul_le_one (δ := 1) (by norm_num)
  have hcdf : cdf (gaussianReal 0 1) 3 ≤ 1 := cdf_le_one (gaussianReal 0 1) 3
  have hmul : 2 * (2 * Real.exp (9 / 2) * cdf (gaussianReal 0 1) 3) * (1 : ℝ) ^ 2 ≤
      4 * Real.exp (9 / 2) := by
    calc
      2 * (2 * Real.exp (9 / 2) * cdf (gaussianReal 0 1) 3) * (1 : ℝ) ^ 2
          = 4 * Real.exp (9 / 2) * cdf (gaussianReal 0 1) 3 := by ring
      _ ≤ 4 * Real.exp (9 / 2) * 1 := by gcongr
      _ = 4 * Real.exp (9 / 2) := mul_one _
  simpa only [mul_one] using h.trans hmul

/-- Sharpness on $[0, \infty)$: no global constant $C \in \mathbb{R}$ satisfies
$\omega(2\delta) - 2\omega(\delta) \le C \delta^2$ for all $\delta \ge 0$. -/
theorem not_exists_const_foldedNormalExpTail_two_mul_sub_two_mul_le_of_nonneg :
    ¬ ∃ C : ℝ, ∀ δ : ℝ, 0 ≤ δ →
      foldedNormalExpTail (2 * δ) - 2 * foldedNormalExpTail δ ≤ C * δ ^ 2 := by
  rintro ⟨C, hC⟩
  set p₁ : ℝ := (gaussianReal 0 1).real (Ioi 1)
  have hp₁ : 0 < p₁ := by
    dsimp [p₁]
    rw [TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 one_ne_zero 1]
    exact TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero _
  have hlower : ∀ δ : ℝ, 0 ≤ δ →
      p₁ / 4 * δ ^ 4 ≤ foldedNormalExpTail (2 * δ) - 2 * foldedNormalExpTail δ := by
    intro δ hδ
    rw [foldedNormalExpTail_two_mul_sub_two_mul]
    have hint := integrable_exp_mul_abs_sub_one_sq_gaussianReal δ
    have hquad : δ ^ 2 / 2 ≤ Real.exp δ - 1 := by
      linarith [Real.quadratic_le_exp_of_nonneg hδ]
    have hle_on : ∀ r ∈ Ioi (1 : ℝ), δ ^ 4 / 4 ≤ (Real.exp (δ * |r|) - 1) ^ 2 := by
      intro r hr
      have hr1 : 1 ≤ |r| := hr.le.trans (le_abs_self r)
      have hsub : δ ^ 2 / 2 ≤ Real.exp (δ * |r|) - 1 :=
        hquad.trans (sub_le_sub_right (Real.exp_le_exp.mpr (le_mul_of_one_le_right hδ hr1)) 1)
      have hsq := sq_le_sq' (by linarith [sq_nonneg δ]) hsub
      nlinarith [sq_nonneg (δ ^ 2)]
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ δ ^ 4 / 4) (Ioi 1) (gaussianReal 0 1) :=
      integrableOn_const
    have hset_le : δ ^ 4 / 4 * p₁ ≤
        ∫ r in Ioi 1, (Real.exp (δ * |r|) - 1) ^ 2 ∂(gaussianReal 0 1) := by
      calc
        δ ^ 4 / 4 * p₁
            = ∫ _ in Ioi 1, (δ ^ 4 / 4) ∂(gaussianReal 0 1) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ r in Ioi 1, (Real.exp (δ * |r|) - 1) ^ 2 ∂(gaussianReal 0 1) :=
            setIntegral_mono_on hconst_int hint.integrableOn measurableSet_Ioi hle_on
    have hfinal : p₁ / 4 * δ ^ 4 ≤
        ∫ r : ℝ, (Real.exp (δ * |r|) - 1) ^ 2 ∂(gaussianReal 0 1) := by
      calc
        p₁ / 4 * δ ^ 4 = δ ^ 4 / 4 * p₁ := by ring
        _ ≤ ∫ r in Ioi 1, (Real.exp (δ * |r|) - 1) ^ 2 ∂(gaussianReal 0 1) := hset_le
        _ ≤ ∫ r : ℝ, (Real.exp (δ * |r|) - 1) ^ 2 ∂(gaussianReal 0 1) :=
            setIntegral_le_integral hint (ae_of_all _ fun r ↦ sq_nonneg _)
    exact hfinal
  set δ : ℝ := 1 + 4 * max C 0 / p₁
  have hδ1 : 1 ≤ δ := by
    have hdiv : 0 ≤ 4 * max C 0 / p₁ :=
      div_nonneg (mul_nonneg (by norm_num) (le_max_right C 0)) hp₁.le
    linarith
  have hδ_pos : 0 < δ := zero_lt_one.trans_le hδ1
  have hbound : p₁ / 4 * δ ^ 4 ≤ C * δ ^ 2 :=
    (hlower δ hδ_pos.le).trans (hC δ hδ_pos.le)
  have hsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
  have hred : p₁ / 4 * δ ^ 2 ≤ C := by
    have hmul : p₁ / 4 * δ ^ 2 * δ ^ 2 ≤ C * δ ^ 2 := by
      calc
        p₁ / 4 * δ ^ 2 * δ ^ 2 = p₁ / 4 * δ ^ 4 := by ring
        _ ≤ C * δ ^ 2 := hbound
    exact le_of_mul_le_mul_right hmul hsq_pos
  have hcontra : max C 0 < p₁ / 4 * δ ^ 2 := by
    have hδ_sq : δ ≤ δ ^ 2 := by nlinarith
    have h1 : max C 0 < p₁ / 4 * δ := by
      have hp : p₁ / 4 * δ = p₁ / 4 + max C 0 := by
        dsimp [δ]
        field_simp [hp₁.ne']
      linarith
    exact h1.trans_le (mul_le_mul_of_nonneg_left hδ_sq (by positivity))
  linarith [le_max_left C 0]

/-- Global sharpness on $\mathbb{R}$: no constant $C \in \mathbb{R}$ satisfies
$\omega(2\delta) - 2\omega(\delta) \le C \delta^2$ for every $\delta \in \mathbb{R}$. -/
theorem not_exists_const_foldedNormalExpTail_two_mul_sub_two_mul_le_univ :
    ¬ ∃ C : ℝ, ∀ δ : ℝ,
      foldedNormalExpTail (2 * δ) - 2 * foldedNormalExpTail δ ≤ C * δ ^ 2 := by
  rintro ⟨C, hC⟩
  exact not_exists_const_foldedNormalExpTail_two_mul_sub_two_mul_le_of_nonneg
    ⟨C, fun δ _ ↦ hC δ⟩

end ProbabilityTheory

end
