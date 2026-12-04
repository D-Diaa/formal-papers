module

public import PaperLib.Probability.BranchingProcess.HarrisSevastyanov

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Telescoping Bounds, Full Convergence, Schröder Equation, and Concavity for Kolmogorov's Constant

This module formalizes the two-sided telescoping bounds, positivity, full `[0, 1)` convergence,
Schröder functional equation, first-order asymptotic slope at $q$, and concavity on $[0, q)$
on top of `PaperLib.Probability.BranchingProcess.HarrisSevastyanov`:

1. **Two-sided telescoping bounds and full `[0, 1)` convergence**:
   `ProbabilityTheory.gwLowerDelta`, `ProbabilityTheory.gwUpperDelta`,
   `ProbabilityTheory.gwLowerDeltaSeries`, `ProbabilityTheory.gwUpperDeltaSeries`, two-sided
   telescoping inequalities for $1 / K_\mu(s) - 1 / (q_{\mathrm{ext}}(\mu) - s)$ (and shifted
   bounds starting at $k = 1$ for general $\mu(\{1\}) \ge 0$), positivity
   `ProbabilityTheory.kolmogorovConstant_pos`, and convergence
   `ProbabilityTheory.tendsto_gwResidual_div_pow` across the entire half-open interval $[0, 1)$.
2. **Schröder equation, first-order slope at $q$, and concavity**:
   `ProbabilityTheory.gwKolmogorovLimit_pgf` ($K_\mu(G_\mu(s)) = \gamma(\mu)\,K_\mu(s)$),
   `ProbabilityTheory.tendsto_gwKolmogorovLimit_div_sub` ($K_\mu(s)/(q - s) \to 1$ as
   $s \to q^-$), `ProbabilityTheory.convexOn_iterate_pgf_Icc_unit`, and
   `ProbabilityTheory.concaveOn_gwKolmogorovLimit`.

## Main declarations

- `ProbabilityTheory.gwLowerDelta`, `ProbabilityTheory.gwUpperDelta`,
  `ProbabilityTheory.gwLowerDeltaSeries`, `ProbabilityTheory.gwUpperDeltaSeries`: telescoping
  step terms and bound series for $1 / K_\mu(s) - 1 / (q - s)$.
- `ProbabilityTheory.le_one_div_gwKolmogorovLimit_sub_inv`,
  `ProbabilityTheory.one_div_gwKolmogorovLimit_sub_inv_le`,
  `ProbabilityTheory.le_one_div_gwKolmogorovLimit_sub_inv_shifted`,
  `ProbabilityTheory.one_div_gwKolmogorovLimit_sub_inv_shifted_le`: two-sided telescoping bounds.
- `ProbabilityTheory.tendsto_gwResidual_div_pow`, `ProbabilityTheory.gwKolmogorovLimit_pgf`,
  `ProbabilityTheory.gwKolmogorovLimit_gwExtinctionProb`,
  `ProbabilityTheory.gwKolmogorovLimit_pos_of_mem_Ico`,
  `ProbabilityTheory.kolmogorovConstant_pos`: full $[0, 1)$ convergence, Schröder equation, and
  positivity.
- `ProbabilityTheory.tendsto_gwKolmogorovLimit_div_sub`,
  `ProbabilityTheory.concaveOn_gwKolmogorovLimit`: first-order asymptotic slope at $q$ and
  concavity of $K_\mu$ on $[0, q)$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace ProbabilityTheory

/-! ### 1. Telescoping bounds, positivity, and full `[0, 1)` convergence -/

section TelescopingAndFullConvergence

/-- Second-order mean-value bounds on `(gwExtinctionSlope μ - deriv (pgf id μ) x) / (q - x)` for
`x ∈ Ico 0 (gwExtinctionProb μ)`. -/
lemma second_order_bounds_on_Ico (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hq : 0 < gwExtinctionProb μ)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ)
    {x : ℝ} (hx : x ∈ Ico 0 (gwExtinctionProb μ)) :
    iteratedDeriv 2 (TauCeti.Probability.pgf id μ) x ≤
        (gwExtinctionSlope μ - deriv (TauCeti.Probability.pgf id μ) x) /
          (gwExtinctionProb μ - x) ∧
      (gwExtinctionSlope μ - deriv (TauCeti.Probability.pgf id μ) x) /
          (gwExtinctionProb μ - x) ≤
        gwExtinctionSecondDeriv μ := by
  set q := gwExtinctionProb μ
  let d₁ : ℝ → ℝ := fun z ↦
    if z < q then deriv (TauCeti.Probability.pgf id μ) z else gwExtinctionSlope μ
  have hq1 : q ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope d₁
    (iteratedDeriv 2 (TauCeti.Probability.pgf id μ)) hx.2
    ((continuousOn_deriv_ext_on_q μ hq).mono (Icc_subset_Icc hx.1 le_rfl))
    fun z hz ↦ (deriv_pgf_hasDerivAt ⟨by linarith [hx.1, hz.1], hz.2.trans_le hq1⟩
      ).congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hz.2] with t ht
        exact ite_eq_left_iff.mpr fun h ↦ absurd ht h)
  have hd1_q : d₁ q = gwExtinctionSlope μ := by simp [d₁]
  have hd1_x : d₁ x = deriv (TauCeti.Probability.pgf id μ) x :=
    ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h
  rw [hd1_q, hd1_x] at hslope
  have hdiv : (gwExtinctionSlope μ - deriv (TauCeti.Probability.pgf id μ) x) /
      (gwExtinctionProb μ - x) = iteratedDeriv 2 (TauCeti.Probability.pgf id μ) c := by
    dsimp [q] at hslope ⊢
    exact hslope.symm
  rw [hdiv]
  refine ⟨monotoneOn_iteratedDeriv_two_pgf μ ⟨hx.1, hx.2.trans_le hq1⟩
    ⟨hx.1.trans hc.1.le, hc.2.trans_le hq1⟩ hc.1.le, ?_⟩
  rcases eq_or_lt_of_le hq1 with hqeq | hqlt
  · have h1 : gwExtinctionProb μ = 1 := hqeq
    have hlim : Tendsto (iteratedDeriv 2 (TauCeti.Probability.pgf id μ)) (𝓝[<] 1)
        (𝓝 (gwExtinctionSecondDeriv μ)) := by
      have ht := tendsto_iteratedDeriv_two_pgf_nhdsLT_gwExtinctionProb μ hfin
      rwa [h1] at ht
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ico_mem_nhdsLT (hc.2.trans_eq hqeq)] with z hz
    exact monotoneOn_iteratedDeriv_two_pgf μ ⟨hx.1.trans hc.1.le, hc.2.trans_le hqeq.le⟩
      ⟨(hx.1.trans hc.1.le).trans hz.1, hz.2⟩ hz.1
  · rw [gwExtinctionSecondDeriv_def, ite_eq_left_iff.mpr fun h ↦ absurd hqlt h]
    exact monotoneOn_iteratedDeriv_two_pgf μ ⟨hx.1.trans hc.1.le, hc.2.trans hqlt⟩
      ⟨(gwExtinctionProb_mem_Icc μ).1, hqlt⟩ hc.2.le

/-- Second-order Cauchy mean-value bounds on the residual gap
`γ * (q - x) - (q - pgf id μ x)` for `x ∈ Ico 0 (gwExtinctionProb μ)`. -/
lemma residual_second_order_bounds_on_Ico (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (hq : 0 < gwExtinctionProb μ)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ)
    {x : ℝ} (hx : x ∈ Ico 0 (gwExtinctionProb μ)) :
    (iteratedDeriv 2 (TauCeti.Probability.pgf id μ) x / 2) * (gwExtinctionProb μ - x) ^ 2 ≤
        gwExtinctionSlope μ * (gwExtinctionProb μ - x) -
          (gwExtinctionProb μ - TauCeti.Probability.pgf id μ x) ∧
      gwExtinctionSlope μ * (gwExtinctionProb μ - x) -
          (gwExtinctionProb μ - TauCeti.Probability.pgf id μ x) ≤
        (gwExtinctionSecondDeriv μ / 2) * (gwExtinctionProb μ - x) ^ 2 := by
  set q := gwExtinctionProb μ
  let γ := gwExtinctionSlope μ
  let f : ℝ → ℝ := fun t ↦ γ * (q - t) - (q - TauCeti.Probability.pgf id μ t)
  let g : ℝ → ℝ := fun t ↦ (q - t) ^ 2
  have hq1 : q ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  have hf_cont : ContinuousOn f (Icc x q) :=
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sub
      (continuousOn_const.sub ((continuousOn_pgf_Icc_unit μ).mono
        (Icc_subset_Icc (by linarith [hx.1]) hq1)))
  have hf_deriv : ∀ t ∈ Ioo x q, HasDerivAt f (deriv (TauCeti.Probability.pgf id μ) t - γ) t :=
    fun t ht ↦ by
      have hp := pgf_hasDerivAt (μ := μ) ⟨by linarith [hx.1, ht.1], ht.2.trans_le hq1⟩
      have h1 : HasDerivAt (fun u ↦ γ * (q - u)) (γ * (0 - 1)) t :=
        ((hasDerivAt_const t q).sub (hasDerivAt_id t)).const_mul γ
      have h2 : HasDerivAt (fun u ↦ q - TauCeti.Probability.pgf id μ u)
          (0 - deriv (TauCeti.Probability.pgf id μ) t) t :=
        (hasDerivAt_const t q).sub hp
      convert h1.sub h2 using 1
      ring
  have hg_cont : ContinuousOn g (Icc x q) := (continuousOn_const.sub continuousOn_id).pow 2
  have hg_deriv : ∀ t ∈ Ioo x q, HasDerivAt g (-2 * (q - t)) t := fun t _ ↦ by
    have h : HasDerivAt (fun u ↦ (q - u) ^ 2) ((2 : ℕ) * (q - t) ^ (2 - 1) * (0 - 1)) t :=
      ((hasDerivAt_const t q).sub (hasDerivAt_id t)).pow 2
    convert h using 1
    ring
  obtain ⟨c, hc, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
    (fun t ↦ deriv (TauCeti.Probability.pgf id μ) t - γ) hx.2 hf_cont hf_deriv g
    (fun t ↦ -2 * (q - t)) hg_cont hg_deriv
  have hfq : f q = 0 := by dsimp [f, q]; rw [pgf_gwExtinctionProb μ]; ring
  have hgq : g q = 0 := by simp [g]
  have hqc : 0 < q - c := sub_pos.mpr hc.2
  have hqx : 0 < q - x := sub_pos.mpr hx.2
  have hsq_pos : 0 < (q - x) ^ 2 := pow_pos hqx 2
  rw [hfq, zero_sub, hgq, zero_sub] at hcmvt
  have hratio : f x / (q - x) ^ 2 =
      ((γ - deriv (TauCeti.Probability.pgf id μ) c) / (q - c)) / 2 := by
    have h1 : (deriv (TauCeti.Probability.pgf id μ) c - γ) * (-(q - x) ^ 2) =
        (-f x) * (-2 * (q - c)) := by
      have h2 := hcmvt.symm
      dsimp [g] at h2
      linarith
    field_simp [hqc.ne', hqx.ne']
    linarith
  have h2 := second_order_bounds_on_Ico μ hq hfin ⟨hx.1.trans hc.1.le, hc.2⟩
  have hmono := monotoneOn_iteratedDeriv_two_pgf μ ⟨hx.1, hx.2.trans_le hq1⟩
    ⟨hx.1.trans hc.1.le, hc.2.trans_le hq1⟩ hc.1.le
  dsimp [q] at h2 hratio hsq_pos ⊢
  rw [← le_div_iff₀ hsq_pos, ← div_le_iff₀ hsq_pos, hratio]
  exact ⟨by linarith [h2.1, hmono], by linarith [h2.2]⟩

/-- Lower telescoping step
$\underline{\Delta}_\mu(x) = \frac{\gamma(\mu)(q - x) - (q - G_\mu(x))}{\gamma(\mu)(q - x)^2}$. -/
def gwLowerDelta (μ : Measure ℕ) (x : ℝ) : ℝ :=
  (gwExtinctionSlope μ * (gwExtinctionProb μ - x) -
      (gwExtinctionProb μ - TauCeti.Probability.pgf id μ x)) /
    (gwExtinctionSlope μ * (gwExtinctionProb μ - x) ^ 2)

/-- Definitional unfolding of `gwLowerDelta`. -/
theorem gwLowerDelta_def (μ : Measure ℕ) (x : ℝ) :
    gwLowerDelta μ x =
      (gwExtinctionSlope μ * (gwExtinctionProb μ - x) -
          (gwExtinctionProb μ - TauCeti.Probability.pgf id μ x)) /
        (gwExtinctionSlope μ * (gwExtinctionProb μ - x) ^ 2) := rfl

/-- Upper telescoping step
$\overline{\Delta}_\mu(x) = \frac{\gamma(\mu)(q - x) - (q - G_\mu(x))}{G_\mu'(x)(q - x)^2}$. -/
def gwUpperDelta (μ : Measure ℕ) (x : ℝ) : ℝ :=
  (gwExtinctionSlope μ * (gwExtinctionProb μ - x) -
      (gwExtinctionProb μ - TauCeti.Probability.pgf id μ x)) /
    (deriv (TauCeti.Probability.pgf id μ) x * (gwExtinctionProb μ - x) ^ 2)

/-- Definitional unfolding of `gwUpperDelta`. -/
theorem gwUpperDelta_def (μ : Measure ℕ) (x : ℝ) :
    gwUpperDelta μ x =
      (gwExtinctionSlope μ * (gwExtinctionProb μ - x) -
          (gwExtinctionProb μ - TauCeti.Probability.pgf id μ x)) /
        (deriv (TauCeti.Probability.pgf id μ) x * (gwExtinctionProb μ - x) ^ 2) := rfl

/-- Lower telescoping bound series $\sum_{n=0}^\infty \gamma(\mu)^n
\underline{\Delta}_\mu(G_\mu^{\circ n}(s))$ for $1 / K_\mu(s) - 1 / (q - s)$. -/
def gwLowerDeltaSeries (μ : Measure ℕ) (s : ℝ) : ℝ :=
  ∑' n : ℕ, (gwExtinctionSlope μ) ^ n * gwLowerDelta μ ((TauCeti.Probability.pgf id μ)^[n] s)

/-- Upper telescoping bound series $\sum_{n=0}^\infty \gamma(\mu)^n
\overline{\Delta}_\mu(G_\mu^{\circ n}(s))$ for $1 / K_\mu(s) - 1 / (q - s)$. -/
def gwUpperDeltaSeries (μ : Measure ℕ) (s : ℝ) : ℝ :=
  ∑' n : ℕ, (gwExtinctionSlope μ) ^ n * gwUpperDelta μ ((TauCeti.Probability.pgf id μ)^[n] s)

private def gwRecipStep (μ : Measure ℕ) (x : ℝ) : ℝ :=
  gwExtinctionSlope μ / (gwExtinctionProb μ - TauCeti.Probability.pgf id μ x) -
    1 / (gwExtinctionProb μ - x)

private lemma gwLowerDelta_le_gwRecipStep (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1)
    {x : ℝ} (hx : x ∈ Ico 0 (gwExtinctionProb μ)) :
    0 ≤ gwLowerDelta μ x ∧ gwLowerDelta μ x ≤ gwRecipStep μ x := by
  have hγ0 : 0 < gwExtinctionSlope μ := gwExtinctionSlope_pos μ h0 h01
  have hres1 : 0 < gwExtinctionProb μ - TauCeti.Probability.pgf id μ x := by
    simpa [Function.iterate_one] using sub_pos.mpr (iterate_pgf_mem_Ico μ h01 hx 1).2
  have hqx : 0 < gwExtinctionProb μ - x := sub_pos.mpr hx.2
  have hnum : 0 ≤ gwExtinctionSlope μ * (gwExtinctionProb μ - x) -
      (gwExtinctionProb μ - TauCeti.Probability.pgf id μ x) :=
    sub_nonneg.mpr (gwResidual_one_le_slope_mul μ hx)
  refine ⟨div_nonneg hnum (mul_nonneg hγ0.le (sq_nonneg _)), ?_⟩
  have hstep : gwRecipStep μ x =
      (gwExtinctionSlope μ * (gwExtinctionProb μ - x) -
          (gwExtinctionProb μ - TauCeti.Probability.pgf id μ x)) /
        ((gwExtinctionProb μ - TauCeti.Probability.pgf id μ x) * (gwExtinctionProb μ - x)) := by
    rw [gwRecipStep, div_sub_div _ _ hres1.ne' hqx.ne']; ring
  rw [gwLowerDelta, hstep]
  refine div_le_div_of_nonneg_left hnum (mul_pos hres1 hqx) ?_
  have hle := gwResidual_one_le_slope_mul μ hx
  nlinarith

private lemma gwRecipStep_le_gwUpperDelta (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h01 : μ.real {0} + μ.real {1} < 1)
    {x : ℝ} (hx : x ∈ Ico 0 (gwExtinctionProb μ))
    (hd : 0 < deriv (TauCeti.Probability.pgf id μ) x) :
    gwRecipStep μ x ≤ gwUpperDelta μ x := by
  have hres1 : 0 < gwExtinctionProb μ - TauCeti.Probability.pgf id μ x := by
    simpa [Function.iterate_one] using sub_pos.mpr (iterate_pgf_mem_Ico μ h01 hx 1).2
  have hqx : 0 < gwExtinctionProb μ - x := sub_pos.mpr hx.2
  have hnum : 0 ≤ gwExtinctionSlope μ * (gwExtinctionProb μ - x) -
      (gwExtinctionProb μ - TauCeti.Probability.pgf id μ x) :=
    sub_nonneg.mpr (gwResidual_one_le_slope_mul μ hx)
  have hstep : gwRecipStep μ x =
      (gwExtinctionSlope μ * (gwExtinctionProb μ - x) -
          (gwExtinctionProb μ - TauCeti.Probability.pgf id μ x)) /
        ((gwExtinctionProb μ - TauCeti.Probability.pgf id μ x) * (gwExtinctionProb μ - x)) := by
    rw [gwRecipStep, div_sub_div _ _ hres1.ne' hqx.ne']; ring
  rw [hstep, gwUpperDelta]
  refine div_le_div_of_nonneg_left hnum (mul_pos hd (pow_pos hqx 2)) ?_
  have hle := deriv_mul_le_gwResidual_one μ hx
  nlinarith

lemma gwUpperDelta_le_const (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0})
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ)
    {x : ℝ} (hx : x ∈ Ico 0 (gwExtinctionProb μ))
    {c : ℝ} (hc0 : 0 < c) (hcd : c ≤ deriv (TauCeti.Probability.pgf id μ) x) :
    gwUpperDelta μ x ≤ gwExtinctionSecondDeriv μ / (2 * c) := by
  have hq0 : 0 < gwExtinctionProb μ := gwExtinctionProb_pos_of_singleton_zero_pos μ h0
  have hqx : 0 < gwExtinctionProb μ - x := sub_pos.mpr hx.2
  have hsq : 0 < (gwExtinctionProb μ - x) ^ 2 := pow_pos hqx 2
  have hbd := (residual_second_order_bounds_on_Ico μ hq0 hfin hx).2
  rw [gwUpperDelta]
  calc
    (gwExtinctionSlope μ * (gwExtinctionProb μ - x) -
        (gwExtinctionProb μ - TauCeti.Probability.pgf id μ x)) /
        (deriv (TauCeti.Probability.pgf id μ) x * (gwExtinctionProb μ - x) ^ 2)
      ≤ ((gwExtinctionSecondDeriv μ / 2) * (gwExtinctionProb μ - x) ^ 2) /
          (c * (gwExtinctionProb μ - x) ^ 2) :=
        div_le_div₀ (mul_nonneg (div_nonneg (gwExtinctionSecondDeriv_nonneg μ) zero_le_two)
          hsq.le) hbd (mul_pos hc0 hsq) (mul_le_mul_of_nonneg_right hcd hsq.le)
    _ = gwExtinctionSecondDeriv μ / (2 * c) := by field_simp [hc0.ne', hsq.ne']

lemma iterate_pgf_monotone_nat (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h01 : μ.real {0} + μ.real {1} < 1) {s : ℝ} (hs : s ∈ Ico 0 (gwExtinctionProb μ)) :
    Monotone (fun n : ℕ ↦ (TauCeti.Probability.pgf id μ)^[n] s) := by
  have hq1 : gwExtinctionProb μ ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hsn := iterate_pgf_mem_Ico μ h01 hs n
  rw [Function.iterate_succ_apply']
  by_contra! hlt
  linarith [gwExtinctionProb_le_of_pgf_le μ ⟨hsn.1, hsn.2.le.trans hq1⟩ hlt.le, hsn.2]

lemma gwKolmogorovLimit_pos_and_bounds_of_deriv_pos (μ : Measure ℕ)
    [HasFiniteOffspringMean μ] (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1)
    (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ)
    {s : ℝ} (hs : s ∈ Ico 0 (gwExtinctionProb μ))
    (hds : 0 < deriv (TauCeti.Probability.pgf id μ) s) :
    0 < gwKolmogorovLimit μ s ∧
      Summable (fun n : ℕ ↦ (gwExtinctionSlope μ) ^ n *
        gwLowerDelta μ ((TauCeti.Probability.pgf id μ)^[n] s)) ∧
      Summable (fun n : ℕ ↦ (gwExtinctionSlope μ) ^ n *
        gwUpperDelta μ ((TauCeti.Probability.pgf id μ)^[n] s)) ∧
      gwLowerDeltaSeries μ s ≤ 1 / gwKolmogorovLimit μ s - 1 / (gwExtinctionProb μ - s) ∧
      1 / gwKolmogorovLimit μ s - 1 / (gwExtinctionProb μ - s) ≤ gwUpperDeltaSeries μ s := by
  have hq1 : gwExtinctionProb μ ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  have hγ0 : 0 < gwExtinctionSlope μ := gwExtinctionSlope_pos μ h0 h01
  have hγ1 : gwExtinctionSlope μ < 1 := gwExtinctionSlope_lt_one μ h01 hm
  let F : ℕ → ℝ := fun n ↦ (gwExtinctionSlope μ) ^ n / gwResidual μ n s
  have hF_step : ∀ n : ℕ, F (n + 1) - F n =
      (gwExtinctionSlope μ) ^ n * gwRecipStep μ ((TauCeti.Probability.pgf id μ)^[n] s) :=
    fun n ↦ by
      dsimp [F, gwRecipStep]
      rw [gwResidual_apply, Function.iterate_succ_apply', gwResidual_apply, pow_succ]
      ring
  have hd_ge : ∀ n : ℕ,
      deriv (TauCeti.Probability.pgf id μ) s ≤
        deriv (TauCeti.Probability.pgf id μ) ((TauCeti.Probability.pgf id μ)^[n] s) :=
    fun n ↦ monotoneOn_deriv_pgf μ ⟨hs.1, hs.2.trans_le hq1⟩
      ⟨(iterate_pgf_mem_Ico μ h01 hs n).1, (iterate_pgf_mem_Ico μ h01 hs n).2.trans_le hq1⟩
      (iterate_pgf_monotone_nat μ h01 hs (Nat.zero_le n))
  have hstep_nn : ∀ n : ℕ, 0 ≤ F (n + 1) - F n := fun n ↦ by
    rw [hF_step n]
    have hl := gwLowerDelta_le_gwRecipStep μ h0 h01 (iterate_pgf_mem_Ico μ h01 hs n)
    exact mul_nonneg (pow_nonneg hγ0.le n) (hl.1.trans hl.2)
  have hstep_le : ∀ n : ℕ,
      F (n + 1) - F n ≤ (gwExtinctionSlope μ) ^ n * (gwExtinctionSecondDeriv μ /
        (2 * deriv (TauCeti.Probability.pgf id μ) s)) := fun n ↦ by
    rw [hF_step n]
    have hmem := iterate_pgf_mem_Ico μ h01 hs n
    exact mul_le_mul_of_nonneg_left
      ((gwRecipStep_le_gwUpperDelta μ h01 hmem (hds.trans_le (hd_ge n))).trans
        (gwUpperDelta_le_const μ h0 hfin hmem hds (hd_ge n))) (pow_nonneg hγ0.le n)
  have hsum_bd : Summable (fun n : ℕ ↦ (gwExtinctionSlope μ) ^ n *
      (gwExtinctionSecondDeriv μ / (2 * deriv (TauCeti.Probability.pgf id μ) s))) :=
    (summable_geometric_of_lt_one hγ0.le hγ1).mul_right _
  have hsum_step : Summable (fun n : ℕ ↦ F (n + 1) - F n) :=
    Summable.of_nonneg_of_le hstep_nn hstep_le hsum_bd
  have hsum_lower : Summable (fun n : ℕ ↦ (gwExtinctionSlope μ) ^ n *
      gwLowerDelta μ ((TauCeti.Probability.pgf id μ)^[n] s)) :=
    Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (pow_nonneg hγ0.le n)
        (gwLowerDelta_le_gwRecipStep μ h0 h01 (iterate_pgf_mem_Ico μ h01 hs n)).1)
      (fun n ↦ by
        rw [hF_step n]
        exact mul_le_mul_of_nonneg_left
          (gwLowerDelta_le_gwRecipStep μ h0 h01 (iterate_pgf_mem_Ico μ h01 hs n)).2
          (pow_nonneg hγ0.le n)) hsum_step
  have hsum_upper : Summable (fun n : ℕ ↦ (gwExtinctionSlope μ) ^ n *
      gwUpperDelta μ ((TauCeti.Probability.pgf id μ)^[n] s)) :=
    Summable.of_nonneg_of_le
      (fun n ↦ by
        have hmem := iterate_pgf_mem_Ico μ h01 hs n
        have hl := gwLowerDelta_le_gwRecipStep μ h0 h01 hmem
        exact mul_nonneg (pow_nonneg hγ0.le n)
          ((hl.1.trans hl.2).trans (gwRecipStep_le_gwUpperDelta μ h01 hmem
            (hds.trans_le (hd_ge n)))))
      (fun n ↦ mul_le_mul_of_nonneg_left
        (gwUpperDelta_le_const μ h0 hfin (iterate_pgf_mem_Ico μ h01 hs n) hds (hd_ge n))
        (pow_nonneg hγ0.le n)) hsum_bd
  have hF_tend : Tendsto F atTop (𝓝 (F 0 + ∑' n : ℕ, (F (n + 1) - F n))) := by
    have ht : Tendsto (fun N : ℕ ↦ F 0 + ∑ n ∈ Finset.range N, (F (n + 1) - F n)) atTop
        (𝓝 (F 0 + ∑' n : ℕ, (F (n + 1) - F n))) :=
      tendsto_const_nhds.add hsum_step.hasSum.tendsto_sum_nat
    have heq : (fun N : ℕ ↦ F 0 + ∑ n ∈ Finset.range N, (F (n + 1) - F n)) = F := by
      funext N; rw [Finset.sum_range_sub (f := F) N]; ring
    rwa [heq] at ht
  set L := F 0 + ∑' n : ℕ, (F (n + 1) - F n)
  have hL_pos : 0 < L := add_pos_of_pos_of_nonneg
    (by simp only [F, pow_zero, gwResidual_zero]; exact div_pos one_pos (sub_pos.mpr hs.2))
    (tsum_nonneg hstep_nn)
  have hK_eq : gwKolmogorovLimit μ s = L⁻¹ := tendsto_nhds_unique
    (tendsto_gwResidual_div_pow_of_mem_Ico μ h0 h01 hs)
    (by
      have hcongr : (fun n : ℕ ↦ gwResidual μ n s / (gwExtinctionSlope μ) ^ n) =
          fun n ↦ (F n)⁻¹ := by funext n; simp [F]
      rw [hcongr]
      exact hF_tend.inv₀ hL_pos.ne')
  have hdiff_eq : 1 / gwKolmogorovLimit μ s - 1 / (gwExtinctionProb μ - s) =
      ∑' n : ℕ, (F (n + 1) - F n) := by
    rw [hK_eq, one_div, inv_inv]
    have hF0 : F 0 = 1 / (gwExtinctionProb μ - s) := by simp [F]
    linarith
  refine ⟨by rw [hK_eq]; exact inv_pos.mpr hL_pos, hsum_lower, hsum_upper, ?_, ?_⟩
  · rw [hdiff_eq, gwLowerDeltaSeries]
    exact hsum_lower.tsum_le_tsum (fun n ↦ by
      rw [hF_step n]
      exact mul_le_mul_of_nonneg_left
        (gwLowerDelta_le_gwRecipStep μ h0 h01 (iterate_pgf_mem_Ico μ h01 hs n)).2
        (pow_nonneg hγ0.le n)) hsum_step
  · rw [hdiff_eq, gwUpperDeltaSeries]
    exact hsum_step.tsum_le_tsum (fun n ↦ by
      rw [hF_step n]
      exact mul_le_mul_of_nonneg_left
        (gwRecipStep_le_gwUpperDelta μ h01 (iterate_pgf_mem_Ico μ h01 hs n)
          (hds.trans_le (hd_ge n)))
        (pow_nonneg hγ0.le n)) hsum_upper

/-- Lower telescoping bound: whenever `s ∈ Ico 0 (gwExtinctionProb μ)` and
`0 < deriv (TauCeti.Probability.pgf id μ) s`,
`gwLowerDeltaSeries μ s ≤ 1 / gwKolmogorovLimit μ s - 1 / (gwExtinctionProb μ - s)`. -/
theorem le_one_div_gwKolmogorovLimit_sub_inv (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ)
    {s : ℝ} (hs : s ∈ Ico 0 (gwExtinctionProb μ))
    (hds : 0 < deriv (TauCeti.Probability.pgf id μ) s) :
    gwLowerDeltaSeries μ s ≤ 1 / gwKolmogorovLimit μ s - 1 / (gwExtinctionProb μ - s) :=
  (gwKolmogorovLimit_pos_and_bounds_of_deriv_pos μ h0 h01 hm hfin hs hds).2.2.2.1

/-- Upper telescoping bound: whenever `s ∈ Ico 0 (gwExtinctionProb μ)` and
`0 < deriv (TauCeti.Probability.pgf id μ) s`,
`1 / gwKolmogorovLimit μ s - 1 / (gwExtinctionProb μ - s) ≤ gwUpperDeltaSeries μ s`. -/
theorem one_div_gwKolmogorovLimit_sub_inv_le (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ)
    {s : ℝ} (hs : s ∈ Ico 0 (gwExtinctionProb μ))
    (hds : 0 < deriv (TauCeti.Probability.pgf id μ) s) :
    1 / gwKolmogorovLimit μ s - 1 / (gwExtinctionProb μ - s) ≤ gwUpperDeltaSeries μ s :=
  (gwKolmogorovLimit_pos_and_bounds_of_deriv_pos μ h0 h01 hm hfin hs hds).2.2.2.2

private lemma tendsto_gwResidual_div_pow_of_mem_Ioo (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    (hq1 : gwExtinctionProb μ < 1) {s : ℝ} (hs : s ∈ Ioo (gwExtinctionProb μ) 1) :
    Tendsto (fun n : ℕ ↦ gwResidual μ n s / (gwExtinctionSlope μ) ^ n) atTop
      (𝓝 (gwKolmogorovLimit μ s)) := by
  set q := gwExtinctionProb μ
  set γ := gwExtinctionSlope μ
  have hq1' : q < 1 := hq1
  have hγ0 : 0 < γ := gwExtinctionSlope_pos μ h0 h01
  have hγ1 : γ < 1 := gwExtinctionSlope_lt_one μ h01 hm
  have hsupp := exists_two_le_singleton_ne_zero_of_add_lt_one μ h01
  have hq_mem := gwExtinctionProb_mem_Icc μ
  let s_n : ℕ → ℝ := fun n ↦ (TauCeti.Probability.pgf id μ)^[n] s
  have hmem : ∀ n : ℕ, s_n n ∈ Ioo q 1 := fun n ↦ by
    induction n with
    | zero => exact hs
    | succ n ih =>
      change (TauCeti.Probability.pgf id μ)^[n + 1] s ∈ Ioo q 1
      rw [Function.iterate_succ_apply']
      have hq_lt : q < TauCeti.Probability.pgf id μ (s_n n) := by
        conv_lhs => rw [show q = gwExtinctionProb μ from rfl, ← pgf_gwExtinctionProb μ]
        exact strictMonoOn_pgf_Icc_unit μ hsupp hq_mem ⟨hq_mem.1.trans ih.1.le, ih.2.le⟩ ih.1
      exact ⟨hq_lt, (pgf_lt_self_of_mem_Ioo μ hsupp hq1' ih).trans ih.2⟩
  let b : ℕ → ℝ := fun n ↦ (s_n n - q) / γ ^ n
  have hb_pos : ∀ n : ℕ, 0 < b n := fun n ↦ div_pos (sub_pos.mpr (hmem n).1) (pow_pos hγ0 n)
  have hmono_b : Monotone b := monotone_nat_of_le_succ fun n ↦ by
    change ((TauCeti.Probability.pgf id μ)^[n] s - q) / γ ^ n ≤
      ((TauCeti.Probability.pgf id μ)^[n + 1] s - q) / γ ^ (n + 1)
    rw [Function.iterate_succ_apply', pow_succ', ← div_div,
      div_le_div_iff_of_pos_right (pow_pos hγ0 n), le_div_iff₀ hγ0]
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (TauCeti.Probability.pgf id μ)
      (deriv (TauCeti.Probability.pgf id μ)) (hmem n).1
      ((continuousOn_pgf_Icc_unit μ).mono (Icc_subset_Icc (by linarith [hq_mem.1]) (hmem n).2.le))
      fun t ht ↦ pgf_hasDerivAt ⟨by linarith [hq_mem.1, ht.1], ht.2.trans (hmem n).2⟩
    have hγ_le : γ ≤ deriv (TauCeti.Probability.pgf id μ) c := by
      have hγ_eq : γ = deriv (TauCeti.Probability.pgf id μ) q :=
        ite_eq_left_iff.mpr fun h ↦ absurd hq1' h
      rw [hγ_eq]
      exact monotoneOn_deriv_pgf μ ⟨hq_mem.1, hq1'⟩ ⟨hq_mem.1.trans hc.1.le, hc.2.trans (hmem n).2⟩
        hc.1.le
    rw [pgf_gwExtinctionProb μ] at hslope
    have hmul : γ * (s_n n - q) ≤ TauCeti.Probability.pgf id μ (s_n n) - q := by
      rw [← le_div_iff₀ (sub_pos.mpr (hmem n).1), ← hslope]; exact hγ_le
    dsimp [s_n] at hmul
    linarith
  have htend_s : Tendsto s_n atTop (𝓝 q) :=
    tendsto_iterate_pgf_of_mem_Ico μ h01 ⟨hq_mem.1.trans hs.1.le, hs.2⟩
  let r₀ : ℝ := (q + 1) / 2
  have hr₀_mem : r₀ ∈ Ioo q 1 := ⟨by dsimp [r₀]; linarith [hq1'], by dsimp [r₀]; linarith [hq1']⟩
  let ρ : ℝ := (γ + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith [hγ0]
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith [hγ1]
  have hcont_d : ContinuousAt (deriv (TauCeti.Probability.pgf id μ)) q :=
    (TauCeti.Probability.analyticOnNhd_pgf μ).deriv.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds ⟨by linarith [hq_mem.1], hq1'⟩)
  have hγ_lt_ρ : deriv (TauCeti.Probability.pgf id μ) q < ρ := by
    have hγ_eq : γ = deriv (TauCeti.Probability.pgf id μ) q :=
      ite_eq_left_iff.mpr fun h ↦ absurd hq1' h
    dsimp [ρ]; linarith [hγ_eq, hγ1]
  obtain ⟨δ, hδ0, hball_d⟩ := Metric.eventually_nhds_iff.mp
    (hcont_d.tendsto.eventually (gt_mem_nhds hγ_lt_ρ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (htend_s.eventually (gt_mem_nhds (lt_min hr₀_mem.1 (by linarith : q < q + δ / 2))))
  have hsN_lt : ∀ n ≥ N, s_n n - q ≤ ρ ^ (n - N) * (s_n N - q) := by
    intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_sub_cancel_left]
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hmem (N + k)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (TauCeti.Probability.pgf id μ)
        (deriv (TauCeti.Probability.pgf id μ)) hk.1
        ((continuousOn_pgf_Icc_unit μ).mono (Icc_subset_Icc (by linarith [hq_mem.1]) hk.2.le))
        fun t ht ↦ pgf_hasDerivAt ⟨by linarith [hq_mem.1, ht.1], ht.2.trans hk.2⟩
      have hcd := hball_d (by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
        linarith [(hN (N + k) (Nat.le_add_right N k)).le.trans (min_le_right _ _), hc.2])
      rw [pgf_gwExtinctionProb μ] at hslope
      have hstep : s_n (N + (k + 1)) - q ≤ ρ * (s_n (N + k) - q) := by
        change (TauCeti.Probability.pgf id μ)^[N + k + 1] s - q ≤ ρ * (s_n (N + k) - q)
        rw [Function.iterate_succ_apply', ← div_le_iff₀ (sub_pos.mpr hk.1), ← hslope]
        exact hcd.le
      calc
        s_n (N + (k + 1)) - q ≤ ρ * (s_n (N + k) - q) := hstep
        _ ≤ ρ * (ρ ^ k * (s_n N - q)) :=
            mul_le_mul_of_nonneg_left (ih (Nat.le_add_right N k)) hρ0.le
        _ = ρ ^ (k + 1) * (s_n N - q) := by ring
  let M : ℝ := iteratedDeriv 2 (TauCeti.Probability.pgf id μ) r₀
  have hM_nn : 0 ≤ M := by
    rw [show M = iteratedDeriv 2 (TauCeti.Probability.pgf id μ) r₀ from rfl,
      ← (hasSum_iteratedDeriv_two_pgf μ (by
        rw [abs_of_pos (by linarith [hq_mem.1, hr₀_mem.1])]; exact hr₀_mem.2)).tsum_eq]
    exact tsum_nonneg fun k ↦ mul_nonneg (by positivity)
      (pow_nonneg (by linarith [hq_mem.1, hr₀_mem.1]) k)
  have hb_step : ∀ n ≥ N, b (n + 1) ≤ b n * Real.exp ((M / (2 * γ)) * (s_n n - q)) := by
    intro n hn
    have hsn := hmem n
    let f : ℝ → ℝ := fun t ↦ TauCeti.Probability.pgf id μ t - q - γ * (t - q)
    let g : ℝ → ℝ := fun t ↦ (t - q) ^ 2
    have hf_cont : ContinuousOn f (Icc q (s_n n)) :=
      (((continuousOn_pgf_Icc_unit μ).mono (Icc_subset_Icc (by linarith [hq_mem.1]) hsn.2.le)).sub
        continuousOn_const).sub (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
    have hf_deriv : ∀ t ∈ Ioo q (s_n n),
        HasDerivAt f (deriv (TauCeti.Probability.pgf id μ) t - γ) t := fun t ht ↦ by
      have hp := pgf_hasDerivAt (μ := μ) ⟨by linarith [hq_mem.1, ht.1], ht.2.trans hsn.2⟩
      have h1 : HasDerivAt (fun u ↦ TauCeti.Probability.pgf id μ u - q)
          (deriv (TauCeti.Probability.pgf id μ) t - 0) t := hp.sub (hasDerivAt_const t q)
      have h2 : HasDerivAt (fun u ↦ γ * (u - q)) (γ * (1 - 0)) t :=
        ((hasDerivAt_id t).sub (hasDerivAt_const t q)).const_mul γ
      convert h1.sub h2 using 1
      ring
    have hg_cont : ContinuousOn g (Icc q (s_n n)) := (continuousOn_id.sub continuousOn_const).pow 2
    have hg_deriv : ∀ t ∈ Ioo q (s_n n), HasDerivAt g (2 * (t - q)) t := fun t _ ↦ by
      have h : HasDerivAt (fun u ↦ (u - q) ^ 2) ((2 : ℕ) * (t - q) ^ (2 - 1) * (1 - 0)) t :=
        ((hasDerivAt_id t).sub (hasDerivAt_const t q)).pow 2
      convert h using 1
      ring
    obtain ⟨c, hc, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
      (fun t ↦ deriv (TauCeti.Probability.pgf id μ) t - γ) hsn.1 hf_cont hf_deriv g
      (fun t ↦ 2 * (t - q)) hg_cont hg_deriv
    obtain ⟨d, hd, hd_slope⟩ := exists_hasDerivAt_eq_slope (deriv (TauCeti.Probability.pgf id μ))
      (iteratedDeriv 2 (TauCeti.Probability.pgf id μ)) hc.1
      ((TauCeti.Probability.analyticOnNhd_pgf μ).deriv.continuousOn.mono fun t ht ↦
        ⟨by linarith [hq_mem.1, ht.1], ht.2.trans_lt (hc.2.trans hsn.2)⟩)
      fun t ht ↦ deriv_pgf_hasDerivAt ⟨by linarith [hq_mem.1, ht.1], ht.2.trans (hc.2.trans hsn.2)⟩
    have hd_le_M : iteratedDeriv 2 (TauCeti.Probability.pgf id μ) d ≤ M :=
      monotoneOn_iteratedDeriv_two_pgf μ ⟨hq_mem.1.trans hd.1.le, hd.2.trans (hc.2.trans hsn.2)⟩
        ⟨hq_mem.1.trans hr₀_mem.1.le, hr₀_mem.2⟩
        (hd.2.le.trans (hc.2.le.trans ((hN n hn).le.trans (min_le_left _ _))))
    have hcd_le : deriv (TauCeti.Probability.pgf id μ) c - γ ≤ M * (c - q) := by
      have hγ_eq : γ = deriv (TauCeti.Probability.pgf id μ) q :=
        ite_eq_left_iff.mpr fun h ↦ absurd hq1' h
      rw [hγ_eq, ← div_le_iff₀ (sub_pos.mpr hc.1), ← hd_slope]
      exact hd_le_M
    have hfq : f q = 0 := by dsimp [f, q]; rw [pgf_gwExtinctionProb μ]; ring
    have hgq : g q = 0 := by simp [g]
    rw [hfq, sub_zero, hgq, sub_zero] at hcmvt
    have hf_le : f (s_n n) ≤ (M / 2) * (s_n n - q) ^ 2 := by
      have h1 : (deriv (TauCeti.Probability.pgf id μ) c - γ) * (s_n n - q) ^ 2 =
          f (s_n n) * (2 * (c - q)) := by
        rw [← hcmvt]
        dsimp [g]
        ring
      have hsq : 0 < (s_n n - q) ^ 2 := pow_pos (sub_pos.mpr hsn.1) 2
      have hcq : 0 < c - q := sub_pos.mpr hc.1
      have h2 : f (s_n n) / (s_n n - q) ^ 2 =
          (deriv (TauCeti.Probability.pgf id μ) c - γ) / (2 * (c - q)) := by
        rw [div_eq_div_iff hsq.ne' (mul_ne_zero two_ne_zero hcq.ne')]
        exact h1.symm
      rw [← div_le_iff₀ hsq, h2, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hstep_b : b (n + 1) ≤ b n * (1 + (M / (2 * γ)) * (s_n n - q)) := by
      change ((TauCeti.Probability.pgf id μ)^[n + 1] s - q) / γ ^ (n + 1) ≤
        b n * (1 + (M / (2 * γ)) * (s_n n - q))
      rw [Function.iterate_succ_apply', pow_succ', div_le_iff₀ (mul_pos hγ0 (pow_pos hγ0 n))]
      have hf_eq : TauCeti.Probability.pgf id μ (s_n n) - q = γ * (s_n n - q) + f (s_n n) := by
        dsimp [f]; ring
      have hbn : b n * (γ * γ ^ n) = γ * (s_n n - q) := by
        dsimp [b]; field_simp [(pow_pos hγ0 n).ne']
      rw [hf_eq]
      calc
        γ * (s_n n - q) + f (s_n n) ≤ γ * (s_n n - q) + (M / 2) * (s_n n - q) ^ 2 := by linarith
        _ = γ * (s_n n - q) * (1 + (M / (2 * γ)) * (s_n n - q)) := by field_simp [hγ0.ne']
        _ = b n * (1 + (M / (2 * γ)) * (s_n n - q)) * (γ * γ ^ n) := by
            rw [← mul_assoc, ← hbn]; ring
    exact hstep_b.trans (mul_le_mul_of_nonneg_left
      ((add_comm 1 _).trans_le (Real.add_one_le_exp _)) (hb_pos n).le)
  have hb_bdd : BddAbove (range b) := by
    let C := Real.exp (((M / (2 * γ)) * (s_n N - q)) / (1 - ρ))
    have hk_bd : ∀ k : ℕ, b (N + k) ≤ b N * Real.exp
        (∑ j ∈ Finset.range k, (M / (2 * γ)) * (s_n (N + j) - q)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, Real.exp_add, ← mul_assoc]
        calc
          b (N + (k + 1)) = b ((N + k) + 1) := by ring_nf
          _ ≤ b (N + k) * Real.exp ((M / (2 * γ)) * (s_n (N + k) - q)) :=
              hb_step (N + k) (Nat.le_add_right N k)
          _ ≤ _ := mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
    refine ⟨b N * C, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases le_or_gt n N with hle | hlt
    · have h1 := hmono_b hle
      have hC : 1 ≤ C := Real.one_le_exp (div_nonneg (mul_nonneg (by positivity)
        (sub_nonneg.mpr (hmem N).1.le)) (sub_pos.mpr hρ_lt1).le)
      nlinarith [hb_pos N]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
      refine (hk_bd k).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hb_pos N).le)
      calc
        ∑ j ∈ Finset.range k, (M / (2 * γ)) * (s_n (N + j) - q)
          ≤ ∑ j ∈ Finset.range k, (M / (2 * γ)) * (ρ ^ j * (s_n N - q)) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by
              simpa [Nat.add_sub_cancel_left] using hsN_lt (N + j) (Nat.le_add_right N j))
              (by positivity)
        _ = ((M / (2 * γ)) * (s_n N - q)) * ∑ j ∈ Finset.range k, ρ ^ j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ ≤ ((M / (2 * γ)) * (s_n N - q)) / (1 - ρ) := by
            rw [div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (by positivity) (sub_nonneg.mpr (hmem N).1.le))
            exact ((summable_geometric_of_lt_one hρ0.le hρ_lt1).sum_le_tsum (Finset.range k)
              (fun j _ ↦ pow_nonneg hρ0.le j)).trans_eq
              (tsum_geometric_of_lt_one hρ0.le hρ_lt1)
  have htend_neg : Tendsto (fun n : ℕ ↦ gwResidual μ n s / γ ^ n) atTop (𝓝 (- ⨆ n, b n)) := by
    have heq : (fun n : ℕ ↦ gwResidual μ n s / γ ^ n) = fun n ↦ -b n := by
      funext n; rw [gwResidual_apply]; dsimp [b, s_n]; ring
    rw [heq]; exact (tendsto_atTop_ciSup hmono_b hb_bdd).neg
  rw [gwKolmogorovLimit_apply, htend_neg.limUnder_eq]
  exact htend_neg

/-- Convergence of `n ↦ gwResidual μ n s / (gwExtinctionSlope μ) ^ n` to `gwKolmogorovLimit μ s`
across the entire half-open interval `s ∈ Ico 0 1`. -/
theorem tendsto_gwResidual_div_pow (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    {s : ℝ} (hs : s ∈ Ico 0 1) :
    Tendsto (fun n : ℕ ↦ gwResidual μ n s / (gwExtinctionSlope μ) ^ n) atTop
      (𝓝 (gwKolmogorovLimit μ s)) := by
  rcases lt_trichotomy s (gwExtinctionProb μ) with hlt | rfl | hgt
  · exact tendsto_gwResidual_div_pow_of_mem_Ico μ h0 h01 ⟨hs.1, hlt⟩
  · have hfix : ∀ n : ℕ, gwResidual μ n (gwExtinctionProb μ) / (gwExtinctionSlope μ) ^ n = 0 :=
      fun n ↦ by
        have hit : (TauCeti.Probability.pgf id μ)^[n] (gwExtinctionProb μ) =
            gwExtinctionProb μ := by
          induction n with
          | zero => rfl
          | succ n ih => rw [Function.iterate_succ_apply', ih, pgf_gwExtinctionProb]
        simp [gwResidual_apply, hit]
    have htend : Tendsto (fun n : ℕ ↦ gwResidual μ n (gwExtinctionProb μ) /
        (gwExtinctionSlope μ) ^ n) atTop (𝓝 0) := by
      simp_rw [hfix]; exact tendsto_const_nhds
    rw [gwKolmogorovLimit_apply, htend.limUnder_eq]
    exact htend
  · exact tendsto_gwResidual_div_pow_of_mem_Ioo μ h0 h01 hm (hgt.trans hs.2) ⟨hgt, hs.2⟩

/-- Schröder's functional equation for `gwKolmogorovLimit`: for every `s ∈ Ico 0 1`,
`gwKolmogorovLimit μ (pgf id μ s) = gwExtinctionSlope μ * gwKolmogorovLimit μ s`. -/
theorem gwKolmogorovLimit_pgf (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    {s : ℝ} (hs : s ∈ Ico 0 1) :
    gwKolmogorovLimit μ (TauCeti.Probability.pgf id μ s) =
      gwExtinctionSlope μ * gwKolmogorovLimit μ s := by
  have hmem : TauCeti.Probability.pgf id μ s ∈ Ico (0 : ℝ) 1 := by
    have hp0 : 0 ≤ TauCeti.Probability.pgf id μ 0 := by simp [TauCeti.Probability.pgf_zero]
    refine ⟨hp0.trans (monotoneOn_pgf_Icc_unit μ ⟨le_rfl, zero_le_one⟩ ⟨hs.1, hs.2.le⟩ hs.1), ?_⟩
    simpa [TauCeti.Probability.pgf_one] using strictMonoOn_pgf_Icc_unit μ
      (exists_two_le_singleton_ne_zero_of_add_lt_one μ h01) ⟨hs.1, hs.2.le⟩
      ⟨zero_le_one, le_rfl⟩ hs.2
  have h1 := tendsto_gwResidual_div_pow μ h0 h01 hm hmem
  have h2 := ((tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_gwResidual_div_pow μ h0 h01 hm hs)).const_mul (gwExtinctionSlope μ)
  have hγ0 : 0 < gwExtinctionSlope μ := gwExtinctionSlope_pos μ h0 h01
  have hcongr : (fun n : ℕ ↦ gwExtinctionSlope μ *
      (gwResidual μ (n + 1) s / (gwExtinctionSlope μ) ^ (n + 1))) =
      fun n : ℕ ↦ gwResidual μ n (TauCeti.Probability.pgf id μ s) / (gwExtinctionSlope μ) ^ n := by
    funext n; rw [gwResidual_apply, Function.iterate_succ_apply, gwResidual_apply, pow_succ']
    field_simp [hγ0.ne']
  rw [hcongr] at h2
  exact tendsto_nhds_unique h1 h2

/-- At `gwExtinctionProb μ`, `gwKolmogorovLimit μ (gwExtinctionProb μ) = 0`. -/
@[simp, grind =]
theorem gwKolmogorovLimit_gwExtinctionProb (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    gwKolmogorovLimit μ (gwExtinctionProb μ) = 0 := by
  have hfix : ∀ n : ℕ, gwResidual μ n (gwExtinctionProb μ) / (gwExtinctionSlope μ) ^ n = 0 :=
    fun n ↦ by
      have hit : (TauCeti.Probability.pgf id μ)^[n] (gwExtinctionProb μ) =
          gwExtinctionProb μ := by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih, pgf_gwExtinctionProb]
      simp [gwResidual_apply, hit]
  rw [gwKolmogorovLimit_apply]; simp_rw [hfix]; exact tendsto_const_nhds.limUnder_eq

private lemma pgf_mem_and_deriv_pos_of_mem_Ico (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1)
    {s : ℝ} (hs : s ∈ Ico 0 (gwExtinctionProb μ)) :
    TauCeti.Probability.pgf id μ s ∈ Ico 0 (gwExtinctionProb μ) ∧
      0 < deriv (TauCeti.Probability.pgf id μ) (TauCeti.Probability.pgf id μ s) := by
  have hq1 : gwExtinctionProb μ ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  have hgs_mem : TauCeti.Probability.pgf id μ s ∈ Ico 0 (gwExtinctionProb μ) := by
    simpa [Function.iterate_one] using iterate_pgf_mem_Ico μ h01 hs 1
  have hp0 : 0 < TauCeti.Probability.pgf id μ 0 := by
    rw [TauCeti.Probability.pgf_zero, measureReal_def]
    exact ENNReal.toReal_pos h0.ne' (measure_ne_top μ _)
  have hgs_pos : 0 < TauCeti.Probability.pgf id μ s :=
    hp0.trans_le (monotoneOn_pgf_Icc_unit μ ⟨le_rfl, zero_le_one⟩ ⟨hs.1, hs.2.le.trans hq1⟩ hs.1)
  exact ⟨hgs_mem, deriv_pgf_pos_of_pos μ h01 ⟨hgs_pos, hgs_mem.2.trans_le hq1⟩⟩

/-- Strict positivity `0 < gwKolmogorovLimit μ s` for every `s ∈ Ico 0 (gwExtinctionProb μ)` when
`gwExtinctionProb μ < 1` or the second factorial moment is `μ`-integrable. -/
theorem gwKolmogorovLimit_pos_of_mem_Ico (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ)
    {s : ℝ} (hs : s ∈ Ico 0 (gwExtinctionProb μ)) :
    0 < gwKolmogorovLimit μ s := by
  have hq1 : gwExtinctionProb μ ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  have hγ0 : 0 < gwExtinctionSlope μ := gwExtinctionSlope_pos μ h0 h01
  obtain ⟨hgs_mem, hds⟩ := pgf_mem_and_deriv_pos_of_mem_Ico μ h0 h01 hs
  have hpos_gs := (gwKolmogorovLimit_pos_and_bounds_of_deriv_pos μ h0 h01 hm hfin hgs_mem hds).1
  rw [gwKolmogorovLimit_pgf μ h0 h01 hm ⟨hs.1, hs.2.trans_le hq1⟩] at hpos_gs
  exact (mul_pos_iff_of_pos_left hγ0).mp hpos_gs

/-- Strict positivity of Kolmogorov's constant: `0 < kolmogorovConstant μ` under `0 < μ {0}`,
`μ.real {0} + μ.real {1} < 1`, `[HasFiniteOffspringMean μ]`, `offspringMean μ ≠ 1`, and finite
second factorial moment at `q`. -/
theorem kolmogorovConstant_pos (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ) :
    0 < kolmogorovConstant μ := by
  rw [kolmogorovConstant_def]
  exact gwKolmogorovLimit_pos_of_mem_Ico μ h0 h01 hm hfin
    ⟨le_rfl, gwExtinctionProb_pos_of_singleton_zero_pos μ h0⟩

/-- Shifted lower telescoping bound (starting from `k = 1`, valid for general `μ {1} ≥ 0`):
`gwExtinctionSlope μ * gwLowerDeltaSeries μ (pgf id μ s) ≤ 1 / gwKolmogorovLimit μ s -
gwExtinctionSlope μ / (gwExtinctionProb μ - pgf id μ s)`. -/
theorem le_one_div_gwKolmogorovLimit_sub_inv_shifted (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ)
    {s : ℝ} (hs : s ∈ Ico 0 (gwExtinctionProb μ)) :
    gwExtinctionSlope μ * gwLowerDeltaSeries μ (TauCeti.Probability.pgf id μ s) ≤
      1 / gwKolmogorovLimit μ s -
        gwExtinctionSlope μ / (gwExtinctionProb μ - TauCeti.Probability.pgf id μ s) := by
  have hγ0 : 0 < gwExtinctionSlope μ := gwExtinctionSlope_pos μ h0 h01
  obtain ⟨hgs_mem, hds⟩ := pgf_mem_and_deriv_pos_of_mem_Ico μ h0 h01 hs
  have hmul := mul_le_mul_of_nonneg_left
    (le_one_div_gwKolmogorovLimit_sub_inv μ h0 h01 hm hfin hgs_mem hds) hγ0.le
  rw [mul_sub, gwKolmogorovLimit_pgf μ h0 h01 hm
    ⟨hs.1, hs.2.trans_le (gwExtinctionProb_mem_Icc μ).2⟩] at hmul
  convert hmul using 1; field_simp [hγ0.ne']

/-- Shifted upper telescoping bound (starting from `k = 1`, valid for general `μ {1} ≥ 0`):
`1 / gwKolmogorovLimit μ s - gwExtinctionSlope μ / (gwExtinctionProb μ - pgf id μ s) ≤
gwExtinctionSlope μ * gwUpperDeltaSeries μ (pgf id μ s)`. -/
theorem one_div_gwKolmogorovLimit_sub_inv_shifted_le (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ)
    {s : ℝ} (hs : s ∈ Ico 0 (gwExtinctionProb μ)) :
    1 / gwKolmogorovLimit μ s -
        gwExtinctionSlope μ / (gwExtinctionProb μ - TauCeti.Probability.pgf id μ s) ≤
      gwExtinctionSlope μ * gwUpperDeltaSeries μ (TauCeti.Probability.pgf id μ s) := by
  have hγ0 : 0 < gwExtinctionSlope μ := gwExtinctionSlope_pos μ h0 h01
  obtain ⟨hgs_mem, hds⟩ := pgf_mem_and_deriv_pos_of_mem_Ico μ h0 h01 hs
  have hmul := mul_le_mul_of_nonneg_left
    (one_div_gwKolmogorovLimit_sub_inv_le μ h0 h01 hm hfin hgs_mem hds) hγ0.le
  rw [mul_sub, gwKolmogorovLimit_pgf μ h0 h01 hm
    ⟨hs.1, hs.2.trans_le (gwExtinctionProb_mem_Icc μ).2⟩] at hmul
  convert hmul using 1; field_simp [hγ0.ne']

end TelescopingAndFullConvergence

/-! ### 2. Schröder equation, differentiability, and second-order slope at `q` -/

section SchroderAndCalculus

/-- Unit left-hand asymptotic slope at `gwExtinctionProb μ`:
`gwKolmogorovLimit μ s / (gwExtinctionProb μ - s) → 1` as `s → gwExtinctionProb μ` from below. -/
theorem tendsto_gwKolmogorovLimit_div_sub (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) (hm : offspringMean μ ≠ 1)
    (hfin : gwExtinctionProb μ < 1 ∨ Integrable (fun k : ℕ ↦ (k.descFactorial 2 : ℝ)) μ) :
    Tendsto (fun s : ℝ ↦ gwKolmogorovLimit μ s / (gwExtinctionProb μ - s))
      (𝓝[<] (gwExtinctionProb μ)) (𝓝 1) := by
  set q := gwExtinctionProb μ
  set γ := gwExtinctionSlope μ
  have hq0 : 0 < q := gwExtinctionProb_pos_of_singleton_zero_pos μ h0
  have hq1 : q ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  have hγ0 : 0 < γ := gwExtinctionSlope_pos μ h0 h01
  have hγ1 : γ < 1 := gwExtinctionSlope_lt_one μ h01 hm
  let s₀ : ℝ := q / 2
  have hs₀_mem : s₀ ∈ Ioo 0 q := ⟨by dsimp [s₀]; linarith, by dsimp [s₀]; linarith⟩
  have hd_s₀ : 0 < deriv (TauCeti.Probability.pgf id μ) s₀ :=
    deriv_pgf_pos_of_pos μ h01 ⟨hs₀_mem.1, hs₀_mem.2.trans_le hq1⟩
  let C : ℝ := (gwExtinctionSecondDeriv μ / (2 * deriv (TauCeti.Probability.pgf id μ) s₀)) / (1 - γ)
  have hinv_tend : Tendsto (fun s : ℝ ↦ (q - s) / gwKolmogorovLimit μ s) (𝓝[<] q) (𝓝 1) := by
    have hlow : ∀ᶠ s in 𝓝[<] q, 1 ≤ (q - s) / gwKolmogorovLimit μ s := by
      filter_upwards [Ioo_mem_nhdsLT hs₀_mem.2] with s hs
      have hs_mem : s ∈ Ico 0 q := ⟨hs₀_mem.1.le.trans hs.1.le, hs.2⟩
      exact (one_le_div (gwKolmogorovLimit_pos_of_mem_Ico μ h0 h01 hm hfin hs_mem)).mpr
        (gwKolmogorovLimit_le_sub μ h0 h01 hs_mem)
    have hupp : ∀ᶠ s in 𝓝[<] q, (q - s) / gwKolmogorovLimit μ s ≤ 1 + C * (q - s) := by
      filter_upwards [Ioo_mem_nhdsLT hs₀_mem.2] with s hs
      have hs_mem : s ∈ Ico 0 q := ⟨hs₀_mem.1.le.trans hs.1.le, hs.2⟩
      have hd_s := hd_s₀.trans_le (monotoneOn_deriv_pgf μ ⟨hs₀_mem.1.le, hs₀_mem.2.trans_le hq1⟩
        ⟨hs_mem.1, hs_mem.2.trans_le hq1⟩ hs.1.le)
      have hbd := gwKolmogorovLimit_pos_and_bounds_of_deriv_pos μ h0 h01 hm hfin hs_mem hd_s
      have hser_le : gwUpperDeltaSeries μ s ≤ C := by
        have hgeom : Summable (fun n : ℕ ↦ γ ^ n *
            (gwExtinctionSecondDeriv μ / (2 * deriv (TauCeti.Probability.pgf id μ) s₀))) :=
          (summable_geometric_of_lt_one hγ0.le hγ1).mul_right _
        have hsum_val : ∑' n : ℕ, γ ^ n *
            (gwExtinctionSecondDeriv μ / (2 * deriv (TauCeti.Probability.pgf id μ) s₀)) = C := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0.le hγ1, inv_eq_one_div]
          dsimp [C]; ring
        rw [← hsum_val]
        refine hbd.2.2.1.tsum_le_tsum (fun n ↦ ?_) hgeom
        have hsn := iterate_pgf_mem_Ico μ h01 hs_mem n
        have hdsn := monotoneOn_deriv_pgf μ ⟨hs₀_mem.1.le, hs₀_mem.2.trans_le hq1⟩
          ⟨hsn.1, hsn.2.trans_le hq1⟩
          (hs.1.le.trans (iterate_pgf_monotone_nat μ h01 hs_mem (Nat.zero_le n)))
        exact mul_le_mul_of_nonneg_left (gwUpperDelta_le_const μ h0 hfin hsn hd_s₀ hdsn)
          (pow_nonneg hγ0.le n)
      have hqx : 0 < q - s := sub_pos.mpr hs.2
      have hmul := mul_le_mul_of_nonneg_right (hbd.2.2.2.2.trans hser_le) hqx.le
      rw [sub_mul, one_div_mul_cancel hqx.ne', mul_comm (1 / gwKolmogorovLimit μ s) (q - s),
        mul_one_div] at hmul
      linarith
    have hright : Tendsto (fun s : ℝ ↦ 1 + C * (q - s)) (𝓝[<] q) (𝓝 1) := by
      simpa using ((tendsto_const_nhds.add (tendsto_const_nhds.mul
        (tendsto_const_nhds.sub tendsto_id))).mono_left nhdsWithin_le_nhds :
        Tendsto (fun s : ℝ ↦ 1 + C * (q - s)) (𝓝[<] q) (𝓝 (1 + C * (q - q))))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright hlow hupp
  simpa [inv_div, inv_one] using hinv_tend.inv₀ one_ne_zero

lemma convexOn_iterate_pgf_Icc_unit (μ : Measure ℕ) [IsProbabilityMeasure μ] (n : ℕ) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (TauCeti.Probability.pgf id μ)^[n] := by
  have hconv1 : ConvexOn ℝ (Icc (0 : ℝ) 1) (TauCeti.Probability.pgf id μ) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hax : a * x + b * y ∈ Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
    have hx_sum := TauCeti.Probability.hasSum_pgf μ (abs_le.mpr ⟨by linarith [hx.1], hx.2⟩)
    have hy_sum := TauCeti.Probability.hasSum_pgf μ (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
    have hxy_sum := TauCeti.Probability.hasSum_pgf μ (abs_le.mpr ⟨by linarith [hax.1], hax.2⟩)
    simp only [smul_eq_mul]
    rw [← hxy_sum.tsum_eq, ← hx_sum.tsum_eq, ← hy_sum.tsum_eq]
    have ha_sum := hx_sum.summable.mul_left a
    have hb_sum := hy_sum.summable.mul_left b
    rw [← tsum_mul_left, ← tsum_mul_left, ← ha_sum.tsum_add hb_sum]
    refine hxy_sum.summable.tsum_le_tsum (fun k ↦ ?_) (ha_sum.add hb_sum)
    have hpow := (convexOn_pow k).2 hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul] at hpow
    calc
      μ.real {k} * (a * x + b * y) ^ k
        ≤ μ.real {k} * (a * x ^ k + b * y ^ k) :=
          mul_le_mul_of_nonneg_left hpow measureReal_nonneg
      _ = a * (μ.real {k} * x ^ k) + b * (μ.real {k} * y ^ k) := by ring
  induction n with
  | zero => simpa using convexOn_id (convex_Icc (0 : ℝ) 1)
  | succ n ih =>
    have hcomp : ((TauCeti.Probability.pgf id μ)^[n + 1]) =
        TauCeti.Probability.pgf id μ ∘ (TauCeti.Probability.pgf id μ)^[n] := by
      funext x; rw [Function.iterate_succ_apply', Function.comp_apply]
    rw [hcomp]
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hax : a * x + b * y ∈ Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
    have hax_it := iterate_pgf_mem_Icc_unit μ hax n
    have hx_it := iterate_pgf_mem_Icc_unit μ hx n
    have hy_it := iterate_pgf_mem_Icc_unit μ hy n
    have hcomb_it : a * (TauCeti.Probability.pgf id μ)^[n] x +
        b * (TauCeti.Probability.pgf id μ)^[n] y ∈ Icc (0 : ℝ) 1 :=
      (convex_Icc (0 : ℝ) 1) hx_it hy_it ha hb hab
    simp only [Function.comp_apply, smul_eq_mul]
    have h1 := monotoneOn_pgf_Icc_unit μ hax_it hcomb_it
      (by simpa [smul_eq_mul] using ih.2 hx hy ha hb hab)
    have h2 := hconv1.2 hx_it hy_it ha hb hab
    exact h1.trans (by simpa [smul_eq_mul] using h2)

/-- Concavity of `gwKolmogorovLimit μ` on `Ico 0 (gwExtinctionProb μ)`. -/
theorem concaveOn_gwKolmogorovLimit (μ : Measure ℕ) [HasFiniteOffspringMean μ]
    (h0 : 0 < μ {0}) (h01 : μ.real {0} + μ.real {1} < 1) :
    ConcaveOn ℝ (Ico (0 : ℝ) (gwExtinctionProb μ)) (gwKolmogorovLimit μ) := by
  have hq1 : gwExtinctionProb μ ≤ 1 := (gwExtinctionProb_mem_Icc μ).2
  have hγ0 : 0 < gwExtinctionSlope μ := gwExtinctionSlope_pos μ h0 h01
  refine ⟨convex_Ico 0 (gwExtinctionProb μ), fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hax := (convex_Ico 0 (gwExtinctionProb μ)) hx hy ha hb hab
  have ht_comb := ((tendsto_gwResidual_div_pow_of_mem_Ico μ h0 h01 hx).const_smul a).add
    ((tendsto_gwResidual_div_pow_of_mem_Ico μ h0 h01 hy).const_smul b)
  refine le_of_tendsto_of_tendsto' ht_comb
    (tendsto_gwResidual_div_pow_of_mem_Ico μ h0 h01 hax) fun n ↦ ?_
  have hconv := (convexOn_iterate_pgf_Icc_unit μ n).2
    ⟨hx.1, hx.2.le.trans hq1⟩ ⟨hy.1, hy.2.le.trans hq1⟩ ha hb hab
  simp only [gwResidual_apply, smul_eq_mul] at hconv ⊢
  have hq_eq : gwExtinctionProb μ = a * gwExtinctionProb μ + b * gwExtinctionProb μ := by
    calc
      gwExtinctionProb μ = (a + b) * gwExtinctionProb μ := by rw [hab, one_mul]
      _ = a * gwExtinctionProb μ + b * gwExtinctionProb μ := add_mul a b _
  have hnum : a * (gwExtinctionProb μ - (TauCeti.Probability.pgf id μ)^[n] x) +
      b * (gwExtinctionProb μ - (TauCeti.Probability.pgf id μ)^[n] y) ≤
      gwExtinctionProb μ - (TauCeti.Probability.pgf id μ)^[n] (a * x + b * y) := by linarith
  have hdiv := div_le_div_of_nonneg_right hnum (pow_nonneg hγ0.le n)
  calc
    a * ((gwExtinctionProb μ - (TauCeti.Probability.pgf id μ)^[n] x) / gwExtinctionSlope μ ^ n) +
        b * ((gwExtinctionProb μ - (TauCeti.Probability.pgf id μ)^[n] y) / gwExtinctionSlope μ ^ n)
      = (a * (gwExtinctionProb μ - (TauCeti.Probability.pgf id μ)^[n] x) +
          b * (gwExtinctionProb μ - (TauCeti.Probability.pgf id μ)^[n] y)) /
          gwExtinctionSlope μ ^ n := by ring
    _ ≤ _ := hdiv

end SchroderAndCalculus

end ProbabilityTheory
