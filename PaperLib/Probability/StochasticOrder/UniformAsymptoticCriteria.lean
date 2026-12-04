/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.StochasticOrder.UniformAsymptotic

import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.Chebyshev

/-!
# Uniform Stochastic Order: Moment Criteria and Gaussian Separation

This module establishes uniform $L^p$ Markov and $L^2$ Chebyshev moment criteria for
`ProbabilityTheory.IsUniformStochasticLittleO` and `ProbabilityTheory.IsUniformStochasticBigO`,
together with concrete `ProbabilityTheory.gaussianReal` separation examples over
$\mathcal{R} = [1, 2]$ separating pointwise stochastic little-oh, uniform stochastic big-oh, and
uniform stochastic little-oh. All results are proved unconditionally under standard Lean axioms:

1. **Uniform moment criteria**: general $L^p$ ($p > 0$) Lebesgue-integral Markov criteria and
   Bochner $L^2$ Chebyshev criteria (reusing `TauCeti.meas_ge_le_integral_norm_sq_div_sq`) for both
   $o_{\mathcal{R}}(a)$ and $O_{\mathcal{R}}(a)$.
2. **Gaussian separation**: concrete centered Gaussian families over $\mathcal{R} = [1, 2]$
   demonstrating uniform $o_{\mathcal{R}}(1)$, uniform $O_{\mathcal{R}}(1)$ failing
   $o_{\mathcal{R}}(1)$, pointwise $o_{P_r}(1)$ plus uniform $O_{\mathcal{R}}(1)$ failing uniform
   $o_{\mathcal{R}}(1)$, and failure of $O_{\mathcal{R}}(1)$.

## Main results

- `PaperLib.ProbabilityTheory.isUniformStochasticLittleO_of_tendsto_lintegral_rpow`,
  `PaperLib.ProbabilityTheory.isUniformStochasticBigO_of_bounded_lintegral_rpow`,
  `PaperLib.ProbabilityTheory.isUniformStochasticLittleO_of_tendsto_integral_sq`,
  `PaperLib.ProbabilityTheory.isUniformStochasticLittleO_of_integral_sq_le`,
  `PaperLib.ProbabilityTheory.isUniformStochasticBigO_of_bounded_integral_sq`: uniform $L^p$ Markov
  and $L^2$ Chebyshev criteria for uniform stochastic orders.
- `PaperLib.ProbabilityTheory.uniformStochastic_gaussian_separation`: centered Gaussian separation
  examples over $\mathcal{R} = [1, 2]$ distinguishing pointwise $o_P(1)$, uniform
  $O_{\mathcal{R}}(1)$, and uniform $o_{\mathcal{R}}(1)$.

## References

- [O. Kallenberg, *Foundations of Modern Probability*][kallenberg2021] (2021), 3rd ed., Springer
  Nature Switzerland, Ch. 4 & Ch. 5, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61871-1.
- [P. Billingsley, *Convergence of Probability Measures*][billingsley1999] (1999), 2nd ed., John
  Wiley & Sons, Inc., New York, Ch. 1, Sections 3–5, doi:10.1002/9780470316962,
  ISBN 0-471-19745-9, MR1700749.
- [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][vershynin2018high] (2018), Cambridge University Press, Section 1.2, ISBN 9781108415194.
- A. W. van der Vaart and J. A. Wellner, *Weak Convergence and Empirical Processes: With
  Applications to Statistics*, Springer-Verlag, New York, 1996, Ch. 1.2 & Ch. 2.1.

## Tags

uniform stochastic order, Markov inequality, Chebyshev inequality, outer probability, Gaussian
-/

public section

namespace PaperLib.ProbabilityTheory

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology
open _root_.ProbabilityTheory

section MomentCriteria

variable {ι R : Type*} {Ω : ι → R → Type*} [∀ i r, MeasurableSpace (Ω i r)]
  {E : Type*} [SeminormedAddCommGroup E]

private theorem tendsto_iSup_of_le_const {l : Filter ι} (ℛ : Set R)
    {f : ι → ℛ → ℝ≥0∞} {g : ι → ℝ≥0∞} (hle : ∀ᶠ i in l, ∀ r : ℛ, f i r ≤ g i)
    (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun i ↦ ⨆ r : ℛ, f i r) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun _ ↦ zero_le) (hle.mono fun _ hi ↦ iSup_le hi)

private theorem measure_norm_gt_le_lintegral_rpow_div
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {F : Type*} [SeminormedAddCommGroup F]
    {μ : Measure Ω₀} {X : Ω₀ → F} (hm : AEMeasurable (fun ω ↦ ‖X ω‖ₑ) μ)
    {p c a : ℝ} (hp : 0 < p) (hc : 0 < c) (ha : a ≠ 0) :
    μ {ω | c * |a| < ‖X ω‖} ≤
      (ENNReal.ofReal c)⁻¹ ^ p * ((∫⁻ ω, ‖X ω‖ₑ ^ p ∂μ) / (ENNReal.ofReal |a|) ^ p) := by
  have har : 0 < |a| := abs_pos.mpr ha
  let t : ℝ≥0∞ := (ENNReal.ofReal (c * |a|)) ^ p
  have ht0 : t ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (mul_pos hc har)) ENNReal.ofReal_ne_top).ne'
  have httop : t ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hcp0 : (ENNReal.ofReal c) ^ p ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hc) ENNReal.ofReal_ne_top).ne'
  have hcptop : (ENNReal.ofReal c) ^ p ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
  have hsub : {ω | c * |a| < ‖X ω‖} ⊆ {ω | t ≤ ‖X ω‖ₑ ^ p} := fun ω hω ↦
    ENNReal.rpow_le_rpow (by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hω.le) hp.le
  have hteq : t = (ENNReal.ofReal c) ^ p * (ENNReal.ofReal |a|) ^ p := by
    dsimp [t]
    rw [ENNReal.ofReal_mul hc.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  calc
    μ {ω | c * |a| < ‖X ω‖} ≤ μ {ω | t ≤ ‖X ω‖ₑ ^ p} := measure_mono hsub
    _ ≤ (∫⁻ ω, ‖X ω‖ₑ ^ p ∂μ) / t := meas_ge_le_lintegral_div (hm.pow_const p) ht0 httop
    _ = (ENNReal.ofReal c)⁻¹ ^ p * ((∫⁻ ω, ‖X ω‖ₑ ^ p ∂μ) / (ENNReal.ofReal |a|) ^ p) := by
      rw [hteq, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hcp0) (Or.inl hcptop),
        ← ENNReal.inv_rpow, ← mul_assoc, mul_comm _ ((ENNReal.ofReal c)⁻¹ ^ p),
        mul_assoc, ← div_eq_mul_inv]

private theorem measure_norm_gt_le_integral_sq_div
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {F : Type*} [SeminormedAddCommGroup F]
    {μ : Measure Ω₀} {X : Ω₀ → F} (hint : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ)
    {c : ℝ} (hc : 0 < c) :
    μ {ω | c < ‖X ω‖} ≤ ENNReal.ofReal ((∫ ω, ‖X ω‖ ^ 2 ∂μ) / c ^ 2) := by
  calc
    μ {ω | c < ‖X ω‖} ≤ μ {ω | c ≤ ‖X ω‖} :=
      measure_mono fun _ hω ↦ mem_ofPred_eq.mpr (mem_ofPred_eq.mp hω).le
    _ ≤ ENNReal.ofReal ((∫ ω, ‖X ω‖ ^ 2 ∂μ) / c ^ 2) :=
      TauCeti.meas_ge_le_integral_norm_sq_div_sq hint hc

private theorem measure_norm_gt_of_integral_sq_le
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {F : Type*} [SeminormedAddCommGroup F]
    {μ : Measure Ω₀} {X : Ω₀ → F} {a c M : ℝ} (hM : 0 < M)
    (hint : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) (hbd : ∫ ω, ‖X ω‖ ^ 2 ∂μ ≤ c * a ^ 2) :
    μ {ω | M * |a| < ‖X ω‖} ≤ ENNReal.ofReal (c / M ^ 2) := by
  by_cases ha0 : a = 0
  · have hzero : ∫ ω, ‖X ω‖ ^ 2 ∂μ = 0 := by
      rw [ha0, zero_pow two_ne_zero, mul_zero] at hbd
      exact le_antisymm hbd (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae : (fun ω ↦ ‖X ω‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp hzero
    have hsub : {ω | M * |a| < ‖X ω‖} ⊆ {ω | ‖X ω‖ ^ 2 ≠ 0} := fun ω hω ↦ by
      rw [ha0, abs_zero, mul_zero] at hω
      exact (sq_pos_of_pos hω).ne'
    rw [measure_mono_null hsub (ae_iff.mp hae)]
    exact zero_le
  · have hpos : 0 < M * |a| := mul_pos hM (abs_pos.mpr ha0)
    have hdiv : (∫ ω, ‖X ω‖ ^ 2 ∂μ) / (M * |a|) ^ 2 ≤ c / M ^ 2 := by
      rw [mul_pow, sq_abs]
      exact (div_le_div_of_nonneg_right hbd (by positivity)).trans_eq
        (by field_simp [hM.ne', ha0])
    exact (measure_norm_gt_le_integral_sq_div hint hpos).trans (ENNReal.ofReal_le_ofReal hdiv)

/-- General $L^p$ ($p > 0$) Markov criterion for `ProbabilityTheory.IsUniformStochasticLittleO`.
-/
theorem isUniformStochasticLittleO_of_tendsto_lintegral_rpow
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ} {p : ℝ} (hp : 0 < p)
    (hm : ∀ᶠ i in l, ∀ r ∈ ℛ, AEMeasurable (fun ω ↦ ‖X i r ω‖ₑ) (P i r))
    (ha : ∀ᶠ i in l, ∀ r ∈ ℛ, a i r ≠ 0)
    (hlim : Tendsto
      (fun i ↦ ⨆ r : ℛ,
        (∫⁻ ω, ‖X i r.1 ω‖ₑ ^ p ∂(P i r.1)) / (ENNReal.ofReal |a i r.1|) ^ p) l (𝓝 0)) :
    IsUniformStochasticLittleO l ℛ P X a := by
  rw [isUniformStochasticLittleO_iff]
  intro ε hε
  let d : ℝ≥0∞ := (ENNReal.ofReal ε)⁻¹ ^ p
  have hdtop : d ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg hp.le (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hε).ne')
  have hscaled : Tendsto
      (fun i ↦ d * ⨆ r : ℛ,
        (∫⁻ ω, ‖X i r.1 ω‖ₑ ^ p ∂(P i r.1)) / (ENNReal.ofReal |a i r.1|) ^ p) l (𝓝 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr hdtop)
  refine tendsto_iSup_of_le_const ℛ ((hm.and ha).mono fun i ⟨hmi, hai⟩ r ↦ ?_) hscaled
  exact (measure_norm_gt_le_lintegral_rpow_div (hmi r.1 r.2) hp hε (hai r.1 r.2)).trans
    (mul_le_mul_right (le_iSup (fun s : ℛ ↦
      (∫⁻ ω, ‖X i s.1 ω‖ₑ ^ p ∂(P i s.1)) / (ENNReal.ofReal |a i s.1|) ^ p) r) d)

/-- General $L^p$ ($p > 0$) Markov criterion for `ProbabilityTheory.IsUniformStochasticBigO`. -/
theorem isUniformStochasticBigO_of_bounded_lintegral_rpow
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ} {p C : ℝ} (hp : 0 < p)
    (hle : ∀ᶠ i in l, ∀ r ∈ ℛ,
      AEMeasurable (fun ω ↦ ‖X i r ω‖ₑ) (P i r) ∧
        ∫⁻ ω, ‖X i r ω‖ₑ ^ p ∂(P i r) ≤ ENNReal.ofReal C * (ENNReal.ofReal |a i r|) ^ p) :
    IsUniformStochasticBigO l ℛ P X a := by
  rw [isUniformStochasticBigO_iff]
  intro ε hε
  let K : ℝ := max C 1
  have hKpos : 0 < K := lt_of_lt_of_le one_pos (le_max_right C 1)
  let M : ℝ := (K / ε) ^ (1 / p)
  have hMpos : 0 < M := Real.rpow_pos_of_pos (div_pos hKpos hε) _
  refine ⟨M, hMpos, hle.mono fun i hi ↦ iSup_le fun r ↦ ?_⟩
  obtain ⟨hmr, hlint⟩ := hi r.1 r.2
  by_cases ha0 : a i r.1 = 0
  · have hzero : ∫⁻ ω, ‖X i r.1 ω‖ₑ ^ p ∂(P i r.1) = 0 := by
      have h0 : ENNReal.ofReal |a i r.1| ^ p = 0 := by simp [ha0, hp]
      rw [h0, mul_zero] at hlint
      exact le_antisymm hlint zero_le
    have hae : (fun ω ↦ ‖X i r.1 ω‖ₑ ^ p) =ᵐ[P i r.1] 0 :=
      (lintegral_eq_zero_iff' (hmr.pow_const p)).mp hzero
    have hsub : {ω | M * |a i r.1| < ‖X i r.1 ω‖} ⊆ {ω | ‖X i r.1 ω‖ₑ ^ p ≠ 0} := fun ω hω ↦ by
      rw [ha0, abs_zero, mul_zero] at hω
      exact (ENNReal.rpow_pos (by rw [← ofReal_norm]; exact ENNReal.ofReal_pos.mpr hω)
        eNorm_ne_top).ne'
    rw [measure_mono_null hsub (ae_iff.mp hae)]
    exact zero_le
  · have har_pos : 0 < |a i r.1| := abs_pos.mpr ha0
    have hap_ne0 : (ENNReal.ofReal |a i r.1|) ^ p ≠ 0 :=
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr har_pos) ENNReal.ofReal_ne_top).ne'
    have hap_netop : (ENNReal.ofReal |a i r.1|) ^ p ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
    have hMp : M ^ p = K / ε := by
      dsimp [M]
      rw [← Real.rpow_mul (div_pos hKpos hε).le, one_div_mul_cancel hp.ne', Real.rpow_one]
    have hinvMp : (ENNReal.ofReal M)⁻¹ ^ p = ENNReal.ofReal (ε / K) := by
      rw [ENNReal.inv_rpow, ENNReal.ofReal_rpow_of_pos hMpos, hMp,
        ← ENNReal.ofReal_inv_of_pos (div_pos hKpos hε), inv_div]
    have hKle : ENNReal.ofReal C ≤ ENNReal.ofReal K := ENNReal.ofReal_le_ofReal (le_max_left C 1)
    calc
      P i r.1 {ω | M * |a i r.1| < ‖X i r.1 ω‖}
          ≤ (ENNReal.ofReal M)⁻¹ ^ p *
              ((∫⁻ ω, ‖X i r.1 ω‖ₑ ^ p ∂(P i r.1)) / (ENNReal.ofReal |a i r.1|) ^ p) :=
        measure_norm_gt_le_lintegral_rpow_div hmr hp hMpos ha0
      _ ≤ ENNReal.ofReal (ε / K) *
            ((ENNReal.ofReal K * (ENNReal.ofReal |a i r.1|) ^ p) /
              (ENNReal.ofReal |a i r.1|) ^ p) := by
        rw [hinvMp]
        gcongr
        exact hlint.trans (by gcongr)
      _ = ENNReal.ofReal (ε / K) * ENNReal.ofReal K := by
        rw [ENNReal.mul_div_cancel_right hap_ne0 hap_netop]
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_mul (div_pos hε hKpos).le, div_mul_cancel₀ ε hKpos.ne']

/-- Chebyshev $L^2$ criterion for `ProbabilityTheory.IsUniformStochasticLittleO` via `ℝ≥0∞`
suprema of normalized second moments. -/
theorem isUniformStochasticLittleO_of_tendsto_integral_sq
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ}
    (hint : ∀ᶠ i in l, ∀ r ∈ ℛ, Integrable (fun ω ↦ ‖X i r ω‖ ^ 2) (P i r))
    (ha : ∀ᶠ i in l, ∀ r ∈ ℛ, a i r ≠ 0)
    (hlim : Tendsto
      (fun i ↦ ⨆ r : ℛ, ENNReal.ofReal ((∫ ω, ‖X i r.1 ω‖ ^ 2 ∂(P i r.1)) / (a i r.1) ^ 2))
      l (𝓝 0)) :
    IsUniformStochasticLittleO l ℛ P X a := by
  rw [isUniformStochasticLittleO_iff]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  let c : ℝ≥0∞ := ENNReal.ofReal (ε ^ 2)
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hε2).ne'
  have hscaled : Tendsto
      (fun i ↦ c⁻¹ *
        ⨆ r : ℛ, ENNReal.ofReal ((∫ ω, ‖X i r.1 ω‖ ^ 2 ∂(P i r.1)) / (a i r.1) ^ 2)) l (𝓝 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.inv_ne_top.mpr hc0))
  refine tendsto_iSup_of_le_const ℛ ((hint.and ha).mono fun i ⟨hinti, hai⟩ r ↦ ?_) hscaled
  have hle := measure_norm_gt_le_integral_sq_div (hinti r.1 r.2)
    (mul_pos hε (abs_pos.mpr (hai r.1 r.2)))
  have hdiv_eq : ENNReal.ofReal ((∫ ω, ‖X i r.1 ω‖ ^ 2 ∂(P i r.1)) / (ε * |a i r.1|) ^ 2) =
      c⁻¹ * ENNReal.ofReal ((∫ ω, ‖X i r.1 ω‖ ^ 2 ∂(P i r.1)) / (a i r.1) ^ 2) := by
    rw [show (∫ ω, ‖X i r.1 ω‖ ^ 2 ∂(P i r.1)) / (ε * |a i r.1|) ^ 2 =
        (ε ^ 2)⁻¹ * ((∫ ω, ‖X i r.1 ω‖ ^ 2 ∂(P i r.1)) / (a i r.1) ^ 2) by
      rw [mul_pow, sq_abs]
      ring]
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hε2.le), ← ENNReal.ofReal_inv_of_pos hε2]
  exact (hle.trans_eq hdiv_eq).trans (mul_le_mul_right (le_iSup (fun s : ℛ ↦
    ENNReal.ofReal ((∫ ω, ‖X i s.1 ω‖ ^ 2 ∂(P i s.1)) / (a i s.1) ^ 2)) r) c⁻¹)

/-- Chebyshev $L^2$ criterion for `ProbabilityTheory.IsUniformStochasticLittleO` from a uniform rate
bound $\int \|X_{i,r}\|^2\,dP_{i,r} \le c_i a_{i,r}^2$ with $c_i \to 0$ (does not require
$a_{i,r} \neq 0$). -/
theorem isUniformStochasticLittleO_of_integral_sq_le
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ} {c : ι → ℝ}
    (hc : Tendsto c l (𝓝 0))
    (hle : ∀ᶠ i in l, ∀ r ∈ ℛ,
      Integrable (fun ω ↦ ‖X i r ω‖ ^ 2) (P i r) ∧
        ∫ ω, ‖X i r ω‖ ^ 2 ∂(P i r) ≤ c i * (a i r) ^ 2) :
    IsUniformStochasticLittleO l ℛ P X a := by
  rw [isUniformStochasticLittleO_iff]
  intro ε hε
  have hlim : Tendsto (fun i ↦ ENNReal.ofReal (c i / ε ^ 2)) l (𝓝 0) := by
    have hdiv : Tendsto (fun i ↦ c i / ε ^ 2) l (𝓝 0) := by
      simpa only [zero_div] using hc.div_const (ε ^ 2)
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hdiv
  refine tendsto_iSup_of_le_const ℛ (hle.mono fun i hi r ↦ ?_) hlim
  exact measure_norm_gt_of_integral_sq_le hε (hi r.1 r.2).1 (hi r.1 r.2).2

/-- Chebyshev $L^2$ criterion for `ProbabilityTheory.IsUniformStochasticBigO`: if
$\int \|X_{i,r}\|^2\,dP_{i,r} \le C a_{i,r}^2$ uniformly on $\mathcal{R}$ eventually along $l$,
then $X = O_{\mathcal{R}}(a)$. -/
theorem isUniformStochasticBigO_of_bounded_integral_sq
    {l : Filter ι} {ℛ : Set R} {P : ∀ i r, Measure (Ω i r)}
    {X : ∀ i r, Ω i r → E} {a : ι → R → ℝ} {C : ℝ}
    (hle : ∀ᶠ i in l, ∀ r ∈ ℛ,
      Integrable (fun ω ↦ ‖X i r ω‖ ^ 2) (P i r) ∧
        ∫ ω, ‖X i r ω‖ ^ 2 ∂(P i r) ≤ C * (a i r) ^ 2) :
    IsUniformStochasticBigO l ℛ P X a := by
  rw [isUniformStochasticBigO_iff]
  intro ε hε
  let K : ℝ := max C 1
  have hKpos : 0 < K := lt_of_lt_of_le one_pos (le_max_right C 1)
  let M : ℝ := √(K / ε)
  have hMsq : M ^ 2 = K / ε := Real.sq_sqrt (div_pos hKpos hε).le
  have hMpos : 0 < M := Real.sqrt_pos.mpr (div_pos hKpos hε)
  refine ⟨M, hMpos, hle.mono fun i hi ↦ iSup_le fun r ↦ ?_⟩
  have hKbd : ∫ ω, ‖X i r.1 ω‖ ^ 2 ∂(P i r.1) ≤ K * (a i r.1) ^ 2 :=
    (hi r.1 r.2).2.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (sq_nonneg _))
  refine (measure_norm_gt_of_integral_sq_le hMpos (hi r.1 r.2).1 hKbd).trans_eq ?_
  rw [hMsq, div_div_cancel₀ hKpos.ne']

end MomentCriteria

section GaussianSeparation

private theorem gaussianReal_zero_integral_sq (v : ℝ≥0) :
    Integrable (fun ω : ℝ ↦ ω ^ 2) (gaussianReal 0 v) ∧
      ∫ ω : ℝ, ω ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) :=
  ⟨by simpa [pow_two] using (memLp_id_gaussianReal 2).integrable_sq,
    by simpa using TauCeti.Probability.integral_sq_gaussianReal 0 v⟩

private noncomputable def shrinkingSupportFamily (n : ℕ) (r ω : ℝ) : ℝ :=
  if 1 < r ∧ r ≤ 1 + 1 / ((n : ℝ) + 1) then |ω| + 1 else 0

private theorem shrinkingSupportFamily_eq_of_mem {n : ℕ} {r : ℝ}
    (hcond : 1 < r ∧ r ≤ 1 + 1 / ((n : ℝ) + 1)) :
    shrinkingSupportFamily n r = fun ω ↦ |ω| + 1 :=
  funext fun _ ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h hcond)

private theorem shrinkingSupportFamily_eq_zero_of_not {n : ℕ} {r : ℝ}
    (hnot : ¬ (1 < r ∧ r ≤ 1 + 1 / ((n : ℝ) + 1))) :
    shrinkingSupportFamily n r = 0 :=
  funext fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hnot

private theorem gaussianReal_div_succ_isUniformStochasticLittleO :
    IsUniformStochasticLittleO atTop (Set.Icc (1 : ℝ) 2)
      (fun (_ : ℕ) r ↦ gaussianReal 0 r.toNNReal)
      (fun n _ ω ↦ ω / ((n : ℝ) + 1)) (fun _ _ ↦ 1) := by
  let c : ℕ → ℝ := fun n ↦ 2 / ((n : ℝ) + 1) ^ 2
  have hc : Tendsto c atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  refine isUniformStochasticLittleO_of_integral_sq_le hc (Eventually.of_forall fun n r hr ↦ ?_)
  obtain ⟨hint2, heq2⟩ := gaussianReal_zero_integral_sq r.toNNReal
  refine ⟨by simpa [Real.norm_eq_abs, div_pow, sq_abs] using hint2.div_const (((n : ℝ) + 1) ^ 2),
    ?_⟩
  have hr0 : 0 ≤ r := le_trans zero_le_one hr.1
  calc
    ∫ ω : ℝ, ‖ω / ((n : ℝ) + 1)‖ ^ 2 ∂(gaussianReal 0 r.toNNReal)
        = (∫ ω : ℝ, ω ^ 2 ∂(gaussianReal 0 r.toNNReal)) / ((n : ℝ) + 1) ^ 2 := by
      simp only [Real.norm_eq_abs, div_pow, sq_abs, integral_div]
    _ = r / ((n : ℝ) + 1) ^ 2 := by rw [heq2, Real.coe_toNNReal r hr0]
    _ ≤ c n * (1 : ℝ) ^ 2 := by
      simpa [c] using div_le_div_of_nonneg_right hr.2 (sq_nonneg ((n : ℝ) + 1))

private theorem gaussianReal_id_isUniformStochasticBigO :
    IsUniformStochasticBigO atTop (Set.Icc (1 : ℝ) 2)
      (fun (_ : ℕ) r ↦ gaussianReal 0 r.toNNReal) (fun _ _ ω ↦ ω) (fun _ _ ↦ 1) := by
  refine isUniformStochasticBigO_of_bounded_integral_sq (C := 2)
    (Eventually.of_forall fun n r hr ↦ ?_)
  obtain ⟨hint2, heq2⟩ := gaussianReal_zero_integral_sq r.toNNReal
  refine ⟨by simpa [Real.norm_eq_abs, sq_abs] using hint2, ?_⟩
  have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (le_trans zero_le_one hr.1)
  simpa [Real.norm_eq_abs, sq_abs, heq2, hcoe] using hr.2

private theorem gaussianReal_id_not_isUniformStochasticLittleO :
    ¬ IsUniformStochasticLittleO atTop (Set.Icc (1 : ℝ) 2)
      (fun (_ : ℕ) r ↦ gaussianReal 0 r.toNNReal) (fun _ _ ω ↦ ω) (fun _ _ ↦ 1) := by
  intro h
  have hpt := h.isOuterLittleO ⟨le_rfl, by norm_num⟩
  rw [isOuterLittleO_iff] at hpt
  have hpos :
      (0 : ℝ≥0∞) < gaussianReal 0 (1 : ℝ).toNNReal {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < ‖ω‖} := by
    by_contra h0
    have hae : ∀ᵐ ω ∂(gaussianReal 0 (1 : ℝ).toNNReal), |ω| ≤ (1 / 2 : ℝ) := by
      rw [ae_iff]
      simpa [not_le, abs_one, mul_one, Real.norm_eq_abs] using
        le_antisymm (not_lt.mp h0) zero_le
    obtain ⟨hint2, heq2⟩ := gaussianReal_zero_integral_sq (1 : ℝ).toNNReal
    have hle : ∫ ω : ℝ, ω ^ 2 ∂(gaussianReal 0 (1 : ℝ).toNNReal) ≤ (1 / 4 : ℝ) := by
      have hle_ae :
          (fun ω : ℝ ↦ ω ^ 2) ≤ᵐ[gaussianReal 0 (1 : ℝ).toNNReal] (fun _ : ℝ ↦ (1 / 4 : ℝ)) :=
        hae.mono fun ω hω ↦ by
          have := abs_le.mp hω
          nlinarith [sq_le_sq' this.1 this.2]
      calc
        ∫ ω : ℝ, ω ^ 2 ∂(gaussianReal 0 (1 : ℝ).toNNReal)
            ≤ ∫ _ : ℝ, (1 / 4 : ℝ) ∂(gaussianReal 0 (1 : ℝ).toNNReal) :=
          integral_mono_ae hint2 (integrable_const _) hle_ae
        _ = 1 / 4 := by simp
    have heq1 : ∫ ω : ℝ, ω ^ 2 ∂(gaussianReal 0 (1 : ℝ).toNNReal) = 1 := by simpa using heq2
    linarith
  exact hpos.ne' (tendsto_nhds_unique tendsto_const_nhds (hpt (1 / 2) (by norm_num)))

private theorem gaussianReal_shrinkingSupport_isStochasticLittleO :
    ∀ r ∈ Set.Icc (1 : ℝ) 2,
      IsStochasticLittleO atTop (fun _ : ℕ ↦ gaussianReal 0 r.toNNReal)
        (fun n ↦ shrinkingSupportFamily n r) (fun _ ↦ 1) := by
  intro r _
  refine ⟨fun n ↦ ?_, ?_⟩
  · dsimp only
    by_cases hcond : 1 < r ∧ r ≤ 1 + 1 / ((n : ℝ) + 1)
    · rw [shrinkingSupportFamily_eq_of_mem hcond]
      exact continuous_abs.measurable.add measurable_const
    · rw [shrinkingSupportFamily_eq_zero_of_not hcond]
      exact measurable_const
  · rw [isOuterLittleO_iff]
    intro ε hε
    by_cases hr1 : 1 < r
    · have hinv : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add
            (tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa only [add_zero] using h0
      have hzero : ∀ᶠ n : ℕ in atTop,
          gaussianReal 0 r.toNNReal {ω | ε * |(1 : ℝ)| < ‖shrinkingSupportFamily n r ω‖} = 0 := by
        refine (hinv.eventually (gt_mem_nhds hr1)).mono fun n hn ↦ ?_
        have hnot : ¬ (1 < r ∧ r ≤ 1 + 1 / ((n : ℝ) + 1)) := fun h ↦ not_lt_of_ge h.2 hn
        rw [shrinkingSupportFamily_eq_zero_of_not hnot]
        simp [not_lt.mpr hε.le]
      exact tendsto_const_nhds.congr' (hzero.mono fun _ hi ↦ hi.symm)
    · have hzero : ∀ n : ℕ,
          gaussianReal 0 r.toNNReal {ω | ε * |(1 : ℝ)| < ‖shrinkingSupportFamily n r ω‖} = 0 :=
        fun n ↦ by
          have hnot : ¬ (1 < r ∧ r ≤ 1 + 1 / ((n : ℝ) + 1)) := fun h ↦ hr1 h.1
          rw [shrinkingSupportFamily_eq_zero_of_not hnot]
          simp [not_lt.mpr hε.le]
      simp_rw [hzero]
      exact tendsto_const_nhds

private theorem gaussianReal_shrinkingSupport_isUniformStochasticBigO :
    IsUniformStochasticBigO atTop (Set.Icc (1 : ℝ) 2)
      (fun (_ : ℕ) r ↦ gaussianReal 0 r.toNNReal) shrinkingSupportFamily (fun _ _ ↦ 1) := by
  refine isUniformStochasticBigO_of_bounded_integral_sq (C := 6)
    (Eventually.of_forall fun n r hr ↦ ?_)
  by_cases hcond : 1 < r ∧ r ≤ 1 + 1 / ((n : ℝ) + 1)
  · rw [shrinkingSupportFamily_eq_of_mem hcond]
    obtain ⟨hint2, heq2⟩ := gaussianReal_zero_integral_sq r.toNNReal
    have hbd : ∀ ω : ℝ, ‖(|ω| + 1) ^ 2‖ ≤ 2 * ω ^ 2 + 2 := fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_abs ω, sq_nonneg (|ω| - 1)]
    have hint_abs : Integrable (fun ω : ℝ ↦ (|ω| + 1) ^ 2) (gaussianReal 0 r.toNNReal) :=
      ((hint2.const_mul 2).add (integrable_const 2)).mono'
        (((continuous_abs.measurable.add measurable_const).pow_const 2).aestronglyMeasurable)
        (Eventually.of_forall hbd)
    have hint_norm : Integrable (fun ω : ℝ ↦ ‖|ω| + 1‖ ^ 2) (gaussianReal 0 r.toNNReal) := by
      simpa [fun ω : ℝ ↦ Real.norm_of_nonneg (add_nonneg (abs_nonneg ω) zero_le_one)]
        using hint_abs
    have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (le_trans zero_le_one hr.1)
    have hsq : ∫ ω : ℝ, ‖|ω| + 1‖ ^ 2 ∂(gaussianReal 0 r.toNNReal) ≤ 6 * (1 : ℝ) ^ 2 := by
      have hle_fn :
          (fun ω : ℝ ↦ ‖|ω| + 1‖ ^ 2) ≤ᵐ[gaussianReal 0 r.toNNReal]
            (fun ω : ℝ ↦ 2 * ω ^ 2 + 2) :=
        Eventually.of_forall fun ω ↦ by simpa only [← norm_pow] using hbd ω
      calc
        ∫ ω : ℝ, ‖|ω| + 1‖ ^ 2 ∂(gaussianReal 0 r.toNNReal)
            ≤ ∫ ω : ℝ, (2 * ω ^ 2 + 2 : ℝ) ∂(gaussianReal 0 r.toNNReal) :=
          integral_mono_ae hint_norm ((hint2.const_mul 2).add (integrable_const 2)) hle_fn
        _ = 2 * (∫ ω : ℝ, ω ^ 2 ∂(gaussianReal 0 r.toNNReal)) + 2 := by
          rw [integral_add (hint2.const_mul 2) (integrable_const 2), integral_const_mul]
          simp
        _ = 2 * r + 2 := by rw [heq2, hcoe]
        _ ≤ 6 * (1 : ℝ) ^ 2 := by linarith [hr.2]
    exact ⟨hint_norm, hsq⟩
  · rw [shrinkingSupportFamily_eq_zero_of_not hcond]
    simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, integral_zero]
    exact ⟨integrable_zero _ _ _, by norm_num⟩

private theorem gaussianReal_shrinkingSupport_not_isUniformStochasticLittleO :
    ¬ IsUniformStochasticLittleO atTop (Set.Icc (1 : ℝ) 2)
      (fun (_ : ℕ) r ↦ gaussianReal 0 r.toNNReal) shrinkingSupportFamily (fun _ _ ↦ 1) := by
  intro h
  rw [isUniformStochasticLittleO_iff] at h
  have hone : ∀ n : ℕ,
      (⨆ r : Set.Icc (1 : ℝ) 2,
        gaussianReal 0 r.1.toNNReal
          {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < ‖shrinkingSupportFamily n r.1 ω‖}) = 1 :=
    fun n ↦ by
      let rn : ℝ := 1 + 1 / ((n : ℝ) + 1)
      have hinv1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hrn_mem : rn ∈ Set.Icc (1 : ℝ) 2 :=
        ⟨by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity], by linarith⟩
      have hrn_cond : 1 < rn ∧ rn ≤ 1 + 1 / ((n : ℝ) + 1) :=
        ⟨by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity], le_rfl⟩
      have huniv :
          {ω : ℝ | (1 / 2 : ℝ) * |(1 : ℝ)| < ‖shrinkingSupportFamily n rn ω‖} = univ := by
        rw [shrinkingSupportFamily_eq_of_mem hrn_cond]
        ext ω
        simp only [abs_one, mul_one, mem_ofPred_eq, mem_univ, iff_true,
          Real.norm_of_nonneg (by positivity : 0 ≤ |ω| + 1)]
        linarith [abs_nonneg ω]
      have hge1 : (1 : ℝ≥0∞) ≤
          ⨆ r : Set.Icc (1 : ℝ) 2,
            gaussianReal 0 r.1.toNNReal
              {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < ‖shrinkingSupportFamily n r.1 ω‖} := by
        calc
          (1 : ℝ≥0∞) = gaussianReal 0 rn.toNNReal
              {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < ‖shrinkingSupportFamily n rn ω‖} := by
            rw [huniv, measure_univ]
          _ ≤ _ := le_iSup
            (fun s : Set.Icc (1 : ℝ) 2 ↦ gaussianReal 0 s.1.toNNReal
              {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < ‖shrinkingSupportFamily n s.1 ω‖}) ⟨rn, hrn_mem⟩
      exact le_antisymm (iSup_le fun _ ↦ prob_le_one) hge1
  have hlim := h (1 / 2) (by norm_num)
  simp_rw [hone] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

private theorem gaussianReal_mul_succ_not_isUniformStochasticBigO :
    ¬ IsUniformStochasticBigO atTop (Set.Icc (1 : ℝ) 2)
      (fun (_ : ℕ) r ↦ gaussianReal 0 r.toNNReal)
      (fun n _ ω ↦ ((n : ℝ) + 1) * (|ω| + 1)) (fun _ _ ↦ 1) := by
  intro h
  rw [isUniformStochasticBigO_iff] at h
  obtain ⟨M, _, hev⟩ := h (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let n : ℕ := max N (Nat.floor M + 1)
  have hMn : M < (n : ℝ) + 1 := by
    have h1 : M < ((Nat.floor M + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one M
    have h2 : ((Nat.floor M + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    linarith
  have huniv : {ω : ℝ | M * |(1 : ℝ)| < ‖((n : ℝ) + 1) * (|ω| + 1)‖} = univ := by
    ext ω
    simp only [abs_one, mul_one, Real.norm_of_nonneg
      (by positivity : 0 ≤ ((n : ℝ) + 1) * (|ω| + 1)), mem_ofPred_eq, mem_univ, iff_true]
    exact hMn.trans_le (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg ω]))
  have hle := (le_iSup (fun s : Set.Icc (1 : ℝ) 2 ↦
    gaussianReal 0 s.1.toNNReal {ω | M * |(1 : ℝ)| < ‖((n : ℝ) + 1) * (|ω| + 1)‖})
      ⟨1, ⟨le_rfl, by norm_num⟩⟩).trans (hN n (le_max_left _ _))
  rw [huniv, measure_univ] at hle
  norm_num at hle

/-- Concrete centered Gaussian separation theorem over $\mathcal{R} = [1, 2]$ and
$P_{n,r} = \mathcal{N}(0, r)$ (`gaussianReal 0 r.toNNReal`):
1. $\omega / (n + 1)$ is uniformly $o_{\mathcal{R}}(1)$;
2. $\omega$ is uniformly $O_{\mathcal{R}}(1)$ yet not uniformly $o_{\mathcal{R}}(1)$;
3. the shrinking-support family `if 1 < r ∧ r ≤ 1 + 1 / (n + 1) then |ω| + 1 else 0` is
   pointwise $o_{P_r}(1)$ (`ProbabilityTheory.IsStochasticLittleO`) for every $r \in \mathcal{R}$
   and uniformly $O_{\mathcal{R}}(1)$, yet not uniformly $o_{\mathcal{R}}(1)$;
4. $(n + 1)(|\omega| + 1)$ is not uniformly $O_{\mathcal{R}}(1)$. -/
theorem uniformStochastic_gaussian_separation :
    let ℛ : Set ℝ := Set.Icc (1 : ℝ) 2
    let P : ℕ → ℝ → Measure ℝ := fun _ r ↦ gaussianReal 0 r.toNNReal
    IsUniformStochasticLittleO atTop ℛ P (fun n _ ω ↦ ω / ((n : ℝ) + 1)) (fun _ _ ↦ 1) ∧
      IsUniformStochasticBigO atTop ℛ P (fun _ _ ω ↦ ω) (fun _ _ ↦ 1) ∧
      ¬ IsUniformStochasticLittleO atTop ℛ P (fun _ _ ω ↦ ω) (fun _ _ ↦ 1) ∧
      (∀ r ∈ ℛ, IsStochasticLittleO atTop (fun n ↦ P n r)
        (fun n ω ↦ if 1 < r ∧ r ≤ 1 + 1 / ((n : ℝ) + 1) then |ω| + 1 else 0) (fun _ ↦ 1)) ∧
      IsUniformStochasticBigO atTop ℛ P
        (fun n r ω ↦ if 1 < r ∧ r ≤ 1 + 1 / ((n : ℝ) + 1) then |ω| + 1 else 0) (fun _ _ ↦ 1) ∧
      ¬ IsUniformStochasticLittleO atTop ℛ P
        (fun n r ω ↦ if 1 < r ∧ r ≤ 1 + 1 / ((n : ℝ) + 1) then |ω| + 1 else 0) (fun _ _ ↦ 1) ∧
      ¬ IsUniformStochasticBigO atTop ℛ P
        (fun n _ ω ↦ ((n : ℝ) + 1) * (|ω| + 1)) (fun _ _ ↦ 1) :=
  ⟨gaussianReal_div_succ_isUniformStochasticLittleO,
    gaussianReal_id_isUniformStochasticBigO,
    gaussianReal_id_not_isUniformStochasticLittleO,
    gaussianReal_shrinkingSupport_isStochasticLittleO,
    gaussianReal_shrinkingSupport_isUniformStochasticBigO,
    gaussianReal_shrinkingSupport_not_isUniformStochasticLittleO,
    gaussianReal_mul_succ_not_isUniformStochasticBigO⟩

end GaussianSeparation

end PaperLib.ProbabilityTheory
