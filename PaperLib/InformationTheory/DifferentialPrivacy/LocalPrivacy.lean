module

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Mathlib.Analysis.Complex.Trigonometric

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Local Differential Privacy Bounds on Total Variation, Jeffreys Divergence, and Mutual Information

This module develops sharp information-theoretic bounds for pure
$(\varepsilon, 0)$-indistinguishable probability distributions and locally differentially private
Markov channels on arbitrary measurable spaces:

1. **Sharp hyperbolic-tangent total-variation bounds**: under pure
   $(\alpha, 0)$-indistinguishability between probability measures $P$ and $Q$, every measurable
   event $s$ satisfies
   $|P(s) - Q(s)| \le \frac{e^\alpha - 1}{e^\alpha + 1} = \tanh(\alpha / 2)$ and
   $\mathrm{tvDist}(P, Q) \le 2 \tanh(\alpha / 2)$.
2. **Analytic inequalities and Duchi--Jordan--Wainwright quadratic divergence bounds**:
   $2 \tanh(\alpha / 2) \le \alpha$ for $\alpha \ge 0$, whence
   $D_{\mathrm{J}}(P, Q) \le 2\alpha \frac{e^\alpha - 1}{e^\alpha + 1} \le \alpha^2$ and
   $D(P \Vert Q) \le \alpha^2$.
3. **Locally differentially private channel mutual information bounds**: without any countability or
   standard-Borel assumptions on the input or output measurable spaces $\alpha, \beta$, if a Markov
   kernel $\kappa : \alpha \leadsto \beta$ satisfies $\kappa(x) \approx_{\varepsilon, 0} \kappa(x')$
   for all $x, x' \in \alpha$, then $\mu \otimes_m \kappa$ is
   $(\varepsilon, 0)$-indistinguishable from $\mu \otimes \kappa(x_0)$ and hence
   $I(\mu, \kappa) \le 2\varepsilon \frac{e^\varepsilon - 1}{e^\varepsilon + 1} \le \varepsilon^2$,
   with the corresponding bound for random variables $(X, Z)$ whose joint law is $(P_X) \otimes_m
   \kappa$.
4. **Sharpness witness**: binary randomized response on `Bool` for any $\varepsilon > 0$ achieves
   exact equality in the event-difference, total-variation, and Jeffreys-divergence bounds while
   having strictly positive channel mutual information.

## Main declarations

* `InformationTheory.tanh_half_eq`,
  `InformationTheory.IsApproxIndistinguishable.abs_measureReal_sub_le_tanh_ratio`,
  `InformationTheory.IsApproxIndistinguishable.abs_measureReal_sub_le_tanh`,
  `InformationTheory.IsApproxIndistinguishable.tvDist_le_two_mul_tanh_ratio`,
  `InformationTheory.IsApproxIndistinguishable.tvDist_le_two_mul_tanh`: sharp
  hyperbolic-tangent bounds on event probabilities and `MeasureTheory.tvDist`.
* `InformationTheory.two_mul_tanh_ratio_le`, `InformationTheory.two_mul_tanh_half_le`,
  `InformationTheory.two_mul_mul_tanh_ratio_le_sq`: elementary hyperbolic-tangent comparison
  inequalities on $[0, \infty)$.
* `InformationTheory.IsApproxIndistinguishable.toReal_jeffreysDiv_le_two_mul_mul_tanh`,
  `InformationTheory.IsApproxIndistinguishable.jeffreysDiv_le_two_mul_mul_tanh`,
  `InformationTheory.IsApproxIndistinguishable.jeffreysDiv_le_sq`,
  `InformationTheory.IsApproxIndistinguishable.toReal_jeffreysDiv_le_sq`,
  `InformationTheory.IsApproxIndistinguishable.klDiv_le_two_mul_mul_tanh`,
  `InformationTheory.IsApproxIndistinguishable.klDiv_le_sq`,
  `InformationTheory.IsApproxIndistinguishable.toReal_klDiv_le_sq`: Duchi--Jordan--Wainwright
  linear-tanh and quadratic bounds on Jeffreys and Kullback--Leibler divergences.
* `InformationTheory.isApproxIndistinguishable_compProd`,
  `InformationTheory.isApproxIndistinguishable_compProd_prod`,
  `InformationTheory.channelMutualInfo_le_two_mul_mul_tanh`,
  `InformationTheory.channelMutualInfo_le_sq_of_isApproxIndistinguishable`,
  `InformationTheory.toReal_channelMutualInfo_le_sq_of_isApproxIndistinguishable`,
  `InformationTheory.mutualInfoRV_comp_kernel_le_two_mul_mul_tanh`,
  `InformationTheory.mutualInfoRV_comp_kernel_le_sq_of_isApproxIndistinguishable`,
  `InformationTheory.toReal_mutualInfoRV_comp_kernel_le_sq_of_isApproxIndistinguishable`,
  `InformationTheory.channelMutualInfo_eq_zero_of_isApproxIndistinguishable_zero`:
  indistinguishability of semi-direct products and unconditional mutual-information bounds for
  locally private Markov channels and random variables.
* `InformationTheory.exists_bool_isApproxIndistinguishable_tanh_sharp`: sharp randomized-response
  witness on `Bool`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InformationTheory

/-! ### Sharp hyperbolic-tangent total-variation bounds -/

section TotalVariationBounds

/-- Identity expressing $\tanh(\alpha / 2)$ as $(e^\alpha - 1) / (e^\alpha + 1)$. -/
theorem tanh_half_eq (α : ℝ) :
    Real.tanh (α / 2) = (Real.exp α - 1) / (Real.exp α + 1) := by
  rw [Real.tanh_eq]
  have hpos : 0 < Real.exp (α / 2) := Real.exp_pos (α / 2)
  have hmul : Real.exp (α / 2) * Real.exp (α / 2) = Real.exp α := by
    rw [← Real.exp_add, add_halves]
  have hneg : Real.exp (-(α / 2)) * Real.exp (α / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hden₁ : Real.exp (α / 2) + Real.exp (-(α / 2)) ≠ 0 := by positivity
  have hden₂ : Real.exp α + 1 ≠ 0 := by positivity
  rw [div_eq_div_iff hden₁ hden₂]
  calc (Real.exp (α / 2) - Real.exp (-(α / 2))) * (Real.exp α + 1)
      = (Real.exp (α / 2) - Real.exp (-(α / 2))) *
          (Real.exp (α / 2) * Real.exp (α / 2) + Real.exp (-(α / 2)) * Real.exp (α / 2)) := by
        rw [hmul, hneg]
    _ = (Real.exp α - 1) * (Real.exp (α / 2) + Real.exp (-(α / 2))) := by
        calc (Real.exp (α / 2) - Real.exp (-(α / 2))) *
              (Real.exp (α / 2) * Real.exp (α / 2) + Real.exp (-(α / 2)) * Real.exp (α / 2))
            = (Real.exp (α / 2) * Real.exp (α / 2) - Real.exp (-(α / 2)) * Real.exp (α / 2)) *
                (Real.exp (α / 2) + Real.exp (-(α / 2))) := by ring
          _ = (Real.exp α - 1) * (Real.exp (α / 2) + Real.exp (-(α / 2))) := by
              rw [hmul, hneg]

private lemma measureReal_sub_le_tanh_ratio {Y : Type*} [MeasurableSpace Y] {α : ℝ}
    {P Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable α 0 P Q) {s : Set Y} (hs : MeasurableSet s) :
    P.real s - Q.real s ≤ (Real.exp α - 1) / (Real.exp α + 1) := by
  have h1 : P.real s ≤ Real.exp α * Q.real s := by
    simpa only [add_zero] using (h.approxIndistinguishableReal hs).1
  have h2 : 1 - Q.real s ≤ Real.exp α * (1 - P.real s) := by
    have hc := (h.approxIndistinguishableReal hs.compl).2
    rwa [probReal_compl_eq_one_sub hs, probReal_compl_eq_one_sub hs, add_zero] at hc
  have hden : 0 < Real.exp α + 1 := by positivity
  rw [le_div_iff₀ hden]
  have hid : (P.real s - Q.real s) * (Real.exp α + 1) =
      (Real.exp α - 1) - (Real.exp α * Q.real s - P.real s) -
        (Real.exp α * (1 - P.real s) - (1 - Q.real s)) := by
    ring
  linarith

/-- Sharp event-difference bound under pure $(\alpha, 0)$-indistinguishability: for any two
probability measures $P, Q$ with $P \approx_{\alpha, 0} Q$ and any measurable set $s$,
$|P(s) - Q(s)| \le \frac{e^\alpha - 1}{e^\alpha + 1}$. -/
theorem IsApproxIndistinguishable.abs_measureReal_sub_le_tanh_ratio
    {Y : Type*} [MeasurableSpace Y] {α : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable α 0 P Q) {s : Set Y} (hs : MeasurableSet s) :
    |P.real s - Q.real s| ≤ (Real.exp α - 1) / (Real.exp α + 1) := by
  rw [abs_le]
  refine ⟨?_, measureReal_sub_le_tanh_ratio h hs⟩
  have hsym := measureReal_sub_le_tanh_ratio h.symm hs
  linarith

/-- Sharp hyperbolic-tangent event-difference bound under pure $(\alpha, 0)$-indistinguishability:
for any two probability measures $P, Q$ with $P \approx_{\alpha, 0} Q$ and any measurable set $s$,
$|P(s) - Q(s)| \le \tanh(\alpha / 2)$. -/
theorem IsApproxIndistinguishable.abs_measureReal_sub_le_tanh
    {Y : Type*} [MeasurableSpace Y] {α : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable α 0 P Q) {s : Set Y} (hs : MeasurableSet s) :
    |P.real s - Q.real s| ≤ Real.tanh (α / 2) := by
  rw [tanh_half_eq]
  exact h.abs_measureReal_sub_le_tanh_ratio hs

/-- Sharp total-variation bound under pure $(\alpha, 0)$-indistinguishability: for probability
measures $P, Q$ with $P \approx_{\alpha, 0} Q$,
$\mathrm{tvDist}(P, Q) \le 2 \frac{e^\alpha - 1}{e^\alpha + 1}$. -/
theorem IsApproxIndistinguishable.tvDist_le_two_mul_tanh_ratio
    {Y : Type*} [MeasurableSpace Y] {α : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable α 0 P Q) :
    MeasureTheory.tvDist P Q ≤ 2 * ((Real.exp α - 1) / (Real.exp α + 1)) := by
  set c : ℝ := (Real.exp α - 1) / (Real.exp α + 1)
  have hc : 0 ≤ c := by
    have hα : 0 ≤ α := h.nonneg_of_zero
    exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp hα)) (by positivity)
  have hetv : etvDist P Q ≤ 2 * ENNReal.ofReal c := by
    rw [etvDist_le_two_mul_iff (by simp)]
    intro A hA
    have hPA : P.real A ≤ Q.real A + c := by
      have hsub : P.real A - Q.real A ≤ c :=
        (le_abs_self _).trans (h.abs_measureReal_sub_le_tanh_ratio hA)
      linarith
    have hofReal := ENNReal.ofReal_le_ofReal hPA
    rwa [ofReal_measureReal, ENNReal.ofReal_add measureReal_nonneg hc, ofReal_measureReal]
      at hofReal
  have htop : (2 : ℝ≥0∞) * ENNReal.ofReal c ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
  calc MeasureTheory.tvDist P Q
      = (etvDist P Q).toReal := rfl
    _ ≤ (2 * ENNReal.ofReal c).toReal := ENNReal.toReal_mono htop hetv
    _ = 2 * c := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hc]

/-- Sharp hyperbolic-tangent total-variation bound under pure $(\alpha, 0)$-indistinguishability:
for probability measures $P, Q$ with $P \approx_{\alpha, 0} Q$,
$\mathrm{tvDist}(P, Q) \le 2 \tanh(\alpha / 2)$. -/
theorem IsApproxIndistinguishable.tvDist_le_two_mul_tanh
    {Y : Type*} [MeasurableSpace Y] {α : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable α 0 P Q) :
    MeasureTheory.tvDist P Q ≤ 2 * Real.tanh (α / 2) := by
  rw [tanh_half_eq]
  exact h.tvDist_le_two_mul_tanh_ratio

end TotalVariationBounds

/-! ### Analytic hyperbolic-tangent inequalities and Duchi--Jordan--Wainwright bounds -/

section DivergenceBounds

/-- Elementary comparison $2 \frac{e^\alpha - 1}{e^\alpha + 1} \le \alpha$ for $\alpha \ge 0$. -/
theorem two_mul_tanh_ratio_le {α : ℝ} (hα : 0 ≤ α) :
    2 * ((Real.exp α - 1) / (Real.exp α + 1)) ≤ α := by
  let f : ℝ → ℝ := fun x ↦ x * (Real.exp x + 1) - 2 * (Real.exp x - 1)
  have hf_diff : Differentiable ℝ f :=
    ((differentiable_id.mul (Real.differentiable_exp.add (differentiable_const 1))).sub
      ((differentiable_const 2).mul (Real.differentiable_exp.sub (differentiable_const 1))))
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (1 + (x - 1) * Real.exp x) x := by
    intro x
    have hd1 : HasDerivAt (fun t : ℝ ↦ t * (Real.exp t + 1))
        (1 * (Real.exp x + 1) + x * (Real.exp x + 0)) x :=
      (hasDerivAt_id x).mul ((Real.hasDerivAt_exp x).add (hasDerivAt_const x 1))
    have hd2 : HasDerivAt (fun t : ℝ ↦ 2 * (Real.exp t - 1)) (2 * (Real.exp x - 0)) x :=
      ((Real.hasDerivAt_exp x).sub (hasDerivAt_const x 1)).const_mul 2
    convert hd1.sub hd2 using 1
    ring
  have hf_nonneg : ∀ x : ℝ, 0 ≤ deriv f x := by
    intro x
    rw [(hf_deriv x).deriv]
    have hexp : -x + 1 ≤ Real.exp (-x) := Real.add_one_le_exp (-x)
    have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_nonneg x)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have hmono : Monotone f := monotone_of_deriv_nonneg hf_diff hf_nonneg
  have hf0 : f 0 = 0 := by simp [f]
  have hfα : 0 ≤ f α := hf0 ▸ hmono hα
  have hden : 0 < Real.exp α + 1 := by positivity
  rw [← mul_div_assoc, div_le_iff₀ hden]
  dsimp [f] at hfα
  linarith

/-- Elementary comparison $2 \tanh(\alpha / 2) \le \alpha$ for $\alpha \ge 0$. -/
theorem two_mul_tanh_half_le {α : ℝ} (hα : 0 ≤ α) :
    2 * Real.tanh (α / 2) ≤ α := by
  rw [tanh_half_eq]
  exact two_mul_tanh_ratio_le hα

/-- Quadratic comparison $2 \alpha \frac{e^\alpha - 1}{e^\alpha + 1} \le \alpha^2$ for
$\alpha \ge 0$. -/
theorem two_mul_mul_tanh_ratio_le_sq {α : ℝ} (hα : 0 ≤ α) :
    2 * α * ((Real.exp α - 1) / (Real.exp α + 1)) ≤ α ^ 2 := by
  calc 2 * α * ((Real.exp α - 1) / (Real.exp α + 1))
      = α * (2 * ((Real.exp α - 1) / (Real.exp α + 1))) := by ring
    _ ≤ α * α := mul_le_mul_of_nonneg_left (two_mul_tanh_ratio_le hα) hα
    _ = α ^ 2 := (sq α).symm

private lemma mul_log_le_mul_abs_sub_of_mem_Icc {α t : ℝ}
    (ht : t ∈ Set.Icc (Real.exp (-α)) (Real.exp α)) :
    (t - 1) * Real.log t ≤ α * |t - 1| := by
  have hpos : 0 < t := (Real.exp_pos (-α)).trans_le ht.1
  have hlog_low : -α ≤ Real.log t :=
    (Real.log_exp (-α)).symm.trans_le (Real.log_le_log (Real.exp_pos (-α)) ht.1)
  have hlog_high : Real.log t ≤ α :=
    (Real.log_le_log hpos ht.2).trans_eq (Real.log_exp α)
  rcases le_or_gt 1 t with h1t | ht1
  · rw [abs_of_nonneg (sub_nonneg.mpr h1t)]
    have hsub : 0 ≤ t - 1 := sub_nonneg.mpr h1t
    calc (t - 1) * Real.log t
        ≤ (t - 1) * α := mul_le_mul_of_nonneg_left hlog_high hsub
      _ = α * (t - 1) := mul_comm _ _
  · rw [abs_of_neg (sub_neg.mpr ht1)]
    have hsub : 0 ≤ -(t - 1) := neg_nonneg.mpr (sub_nonpos.mpr ht1.le)
    calc (t - 1) * Real.log t
        = -(t - 1) * (-Real.log t) := by ring
      _ ≤ -(t - 1) * α := mul_le_mul_of_nonneg_left (neg_le.mpr hlog_low) hsub
      _ = α * -(t - 1) := mul_comm _ _

/-- Duchi--Jordan--Wainwright real-valued Jeffreys divergence bound: for probability measures
$P, Q$ satisfying $P \approx_{\alpha, 0} Q$,
$(D_{\mathrm{J}}(P, Q)).\mathrm{toReal} \le 2 \alpha \frac{e^\alpha - 1}{e^\alpha + 1}$. -/
theorem IsApproxIndistinguishable.toReal_jeffreysDiv_le_two_mul_mul_tanh
    {Y : Type*} [MeasurableSpace Y] {α : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable α 0 P Q) :
    (jeffreysDiv P Q).toReal ≤ 2 * α * ((Real.exp α - 1) / (Real.exp α + 1)) := by
  have hPQ : P ≪ Q := h.absolutelyContinuous
  have hQP : Q ≪ P := h.symm.absolutelyContinuous
  have h1 : Integrable (llr P Q) P := h.integrable_llr
  have h2 : Integrable (llr Q P) Q := h.symm.integrable_llr
  have hα : 0 ≤ α := h.nonneg_of_zero
  let r : Y → ℝ := fun y ↦ (P.rnDeriv Q y).toReal
  have hr_mem : ∀ᵐ y ∂Q, r y ∈ Set.Icc (Real.exp (-α)) (Real.exp α) :=
    hQP h.ae_toReal_rnDeriv_mem_Icc
  have h_neg : llr Q P =ᵐ[Q] fun y ↦ -Real.log (r y) :=
    (neg_llr hQP).mono fun y hy ↦ by
      rw [Pi.neg_apply, neg_eq_iff_eq_neg] at hy
      rw [hy, llr_def]
  have hint_lhs : Integrable (fun y ↦ (r y - 1) * Real.log (r y)) Q := by
    have hmul : Integrable (fun y ↦ r y * Real.log (r y)) Q :=
      (integrable_rnDeriv_mul_log_iff hPQ).2 h1
    have hlog : Integrable (fun y ↦ -Real.log (r y)) Q :=
      (integrable_congr h_neg).1 h2
    have hsum : Integrable (fun y ↦ r y * Real.log (r y) + -Real.log (r y)) Q :=
      hmul.add hlog
    exact hsum.congr (Filter.Eventually.of_forall fun y ↦ by ring)
  have hint_rhs : Integrable (fun y ↦ α * |r y - 1|) Q :=
    ((Measure.integrable_toReal_rnDeriv.sub (integrable_const 1)).abs).const_mul α
  have hae_le : ∀ᵐ y ∂Q, (r y - 1) * Real.log (r y) ≤ α * |r y - 1| :=
    hr_mem.mono fun _ hy ↦ mul_log_le_mul_abs_sub_of_mem_Icc hy
  have htv : ∫ y, |r y - 1| ∂Q = MeasureTheory.tvDist P Q := by
    rw [MeasureTheory.tvDist_eq_integral_abs_rnDeriv_of_ac hPQ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    exact abs_sub_comm (r y) 1
  calc (jeffreysDiv P Q).toReal
      = ∫ y, (r y - 1) * Real.log (r y) ∂Q :=
          toReal_jeffreysDiv_of_ac hPQ hQP h1 h2
    _ ≤ ∫ y, α * |r y - 1| ∂Q := integral_mono_ae hint_lhs hint_rhs hae_le
    _ = α * ∫ y, |r y - 1| ∂Q := integral_const_mul α _
    _ = α * MeasureTheory.tvDist P Q := by rw [htv]
    _ ≤ α * (2 * ((Real.exp α - 1) / (Real.exp α + 1))) :=
          mul_le_mul_of_nonneg_left h.tvDist_le_two_mul_tanh_ratio hα
    _ = 2 * α * ((Real.exp α - 1) / (Real.exp α + 1)) := by ring

/-- Duchi--Jordan--Wainwright extended Jeffreys divergence bound: for probability measures
$P, Q$ satisfying $P \approx_{\alpha, 0} Q$,
$D_{\mathrm{J}}(P, Q) \le 2 \alpha \frac{e^\alpha - 1}{e^\alpha + 1}$ in $[0, \infty]$. -/
theorem IsApproxIndistinguishable.jeffreysDiv_le_two_mul_mul_tanh
    {Y : Type*} [MeasurableSpace Y] {α : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable α 0 P Q) :
    jeffreysDiv P Q ≤ ENNReal.ofReal (2 * α * ((Real.exp α - 1) / (Real.exp α + 1))) := by
  have hne : jeffreysDiv P Q ≠ ⊤ :=
    jeffreysDiv_ne_top h.absolutelyContinuous h.symm.absolutelyContinuous
      h.integrable_llr h.symm.integrable_llr
  rw [← ENNReal.ofReal_toReal hne]
  exact ENNReal.ofReal_le_ofReal h.toReal_jeffreysDiv_le_two_mul_mul_tanh

/-- Quadratic Duchi--Jordan--Wainwright Jeffreys divergence bound: for probability measures
$P, Q$ satisfying $P \approx_{\alpha, 0} Q$,
$D_{\mathrm{J}}(P, Q) \le \alpha^2$ in $[0, \infty]$. -/
theorem IsApproxIndistinguishable.jeffreysDiv_le_sq
    {Y : Type*} [MeasurableSpace Y] {α : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable α 0 P Q) :
    jeffreysDiv P Q ≤ ENNReal.ofReal (α ^ 2) :=
  h.jeffreysDiv_le_two_mul_mul_tanh.trans
    (ENNReal.ofReal_le_ofReal (two_mul_mul_tanh_ratio_le_sq h.nonneg_of_zero))

/-- Real-valued quadratic Duchi--Jordan--Wainwright Jeffreys divergence bound: for probability
measures $P, Q$ satisfying $P \approx_{\alpha, 0} Q$,
$(D_{\mathrm{J}}(P, Q)).\mathrm{toReal} \le \alpha^2$. -/
theorem IsApproxIndistinguishable.toReal_jeffreysDiv_le_sq
    {Y : Type*} [MeasurableSpace Y] {α : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable α 0 P Q) :
    (jeffreysDiv P Q).toReal ≤ α ^ 2 :=
  ENNReal.toReal_le_of_le_ofReal (sq_nonneg α) h.jeffreysDiv_le_sq

/-- Duchi--Jordan--Wainwright Kullback--Leibler divergence bound: for probability measures
$P, Q$ satisfying $P \approx_{\alpha, 0} Q$,
$D(P \Vert Q) \le 2 \alpha \frac{e^\alpha - 1}{e^\alpha + 1}$ in $[0, \infty]$. -/
theorem IsApproxIndistinguishable.klDiv_le_two_mul_mul_tanh
    {Y : Type*} [MeasurableSpace Y] {α : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable α 0 P Q) :
    klDiv P Q ≤ ENNReal.ofReal (2 * α * ((Real.exp α - 1) / (Real.exp α + 1))) :=
  (le_self_add.trans_eq (jeffreysDiv_def P Q).symm).trans h.jeffreysDiv_le_two_mul_mul_tanh

/-- Quadratic Duchi--Jordan--Wainwright Kullback--Leibler divergence bound: for probability
measures $P, Q$ satisfying $P \approx_{\alpha, 0} Q$, $D(P \Vert Q) \le \alpha^2$ in
$[0, \infty]$. -/
theorem IsApproxIndistinguishable.klDiv_le_sq
    {Y : Type*} [MeasurableSpace Y] {α : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable α 0 P Q) :
    klDiv P Q ≤ ENNReal.ofReal (α ^ 2) :=
  (le_self_add.trans_eq (jeffreysDiv_def P Q).symm).trans h.jeffreysDiv_le_sq

/-- Real-valued quadratic Duchi--Jordan--Wainwright Kullback--Leibler divergence bound: for
probability measures $P, Q$ satisfying $P \approx_{\alpha, 0} Q$,
$(D(P \Vert Q)).\mathrm{toReal} \le \alpha^2$. -/
theorem IsApproxIndistinguishable.toReal_klDiv_le_sq
    {Y : Type*} [MeasurableSpace Y] {α : ℝ} {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : IsApproxIndistinguishable α 0 P Q) :
    (klDiv P Q).toReal ≤ α ^ 2 :=
  ENNReal.toReal_le_of_le_ofReal (sq_nonneg α) h.klDiv_le_sq

end DivergenceBounds

/-! ### Locally differentially private Markov channel mutual information bounds -/

section ChannelMutualInfoBounds

private lemma compProd_real_le_exp_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {ε : ℝ} (h : ∀ x : α, IsApproxIndistinguishable ε 0 (κ x) (η x))
    {s : Set (α × β)} (hs : MeasurableSet s) :
    (μ ⊗ₘ κ).real s ≤ Real.exp ε * (μ ⊗ₘ η).real s := by
  have hle_enn : (μ ⊗ₘ κ) s ≤ ENNReal.ofReal (Real.exp ε) * (μ ⊗ₘ η) s := by
    rw [Measure.compProd_apply hs, Measure.compProd_apply hs,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun x ↦ ?_
    have hx := (h x).le_smul (Prod.mk x ⁻¹' s)
    simpa only [smul_apply, smul_eq_mul] using hx
  have hne : (μ ⊗ₘ η) s ≠ ⊤ := measure_ne_top (μ ⊗ₘ η) s
  have htop : ENNReal.ofReal (Real.exp ε) * (μ ⊗ₘ η) s ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne
  have hreal := ENNReal.toReal_mono htop hle_enn
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg ε)] at hreal
  exact hreal

/-- Pointwise $(\varepsilon, 0)$-indistinguishability of Markov kernels $\kappa, \eta$ lifts to
$(\varepsilon, 0)$-indistinguishability of the semi-direct product measures $\mu \otimes_m \kappa$
and $\mu \otimes_m \eta$ on arbitrary measurable spaces. -/
theorem isApproxIndistinguishable_compProd
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ]
    {κ η : Kernel α β} [IsMarkovKernel κ] [IsMarkovKernel η]
    {ε : ℝ} (h : ∀ x : α, IsApproxIndistinguishable ε 0 (κ x) (η x)) :
    IsApproxIndistinguishable ε 0 (μ ⊗ₘ κ) (μ ⊗ₘ η) := by
  rw [isApproxIndistinguishable_iff_forall]
  intro s hs
  rw [approxIndistinguishableReal_iff, add_zero, add_zero]
  exact ⟨compProd_real_le_exp_mul μ h hs,
    compProd_real_le_exp_mul μ (fun x ↦ (h x).symm) hs⟩

/-- Pointwise $(\varepsilon, 0)$-indistinguishability of a Markov kernel $\kappa$ from a reference
probability measure $\nu$ lifts to $(\varepsilon, 0)$-indistinguishability between $\mu \otimes_m
\kappa$ and the product measure $\mu \otimes \nu$ on arbitrary measurable spaces. -/
theorem isApproxIndistinguishable_compProd_prod
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsFiniteMeasure μ]
    {κ : Kernel α β} [IsMarkovKernel κ] {ν : Measure β} [IsProbabilityMeasure ν]
    {ε : ℝ} (h : ∀ x : α, IsApproxIndistinguishable ε 0 (κ x) ν) :
    IsApproxIndistinguishable ε 0 (μ ⊗ₘ κ) (μ.prod ν) := by
  rw [← Measure.compProd_const]
  exact isApproxIndistinguishable_compProd μ h

/-- Linear-tanh local differential privacy bound on Markov channel mutual information, holding on
arbitrary measurable spaces without countability or standard-Borel assumptions: if
$\kappa(x) \approx_{\varepsilon, 0} \kappa(x')$ for all $x, x' \in \alpha$, then
$I(\mu, \kappa) \le 2\varepsilon \frac{e^\varepsilon - 1}{e^\varepsilon + 1}$. -/
theorem channelMutualInfo_le_two_mul_mul_tanh
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (κ : Kernel α β) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    {ε : ℝ} (h : ∀ x x' : α, IsApproxIndistinguishable ε 0 (κ x) (κ x')) :
    channelMutualInfo μ κ ≤
      ENNReal.ofReal (2 * ε * ((Real.exp ε - 1) / (Real.exp ε + 1))) := by
  obtain ⟨x₀⟩ := Measure.nonempty_of_neZero (μ := μ)
  have hInd : IsApproxIndistinguishable ε 0 (μ ⊗ₘ κ) (μ.prod (κ x₀)) :=
    isApproxIndistinguishable_compProd_prod μ fun x ↦ h x x₀
  calc channelMutualInfo μ κ
      = mutualInfo (μ ⊗ₘ κ) := channelMutualInfo_def μ κ
    _ ≤ klDiv (μ ⊗ₘ κ) ((μ ⊗ₘ κ).fst.prod (κ x₀)) :=
        mutualInfo_le_klDiv_fst_prod (μ ⊗ₘ κ) (κ x₀)
    _ = klDiv (μ ⊗ₘ κ) (μ.prod (κ x₀)) := by rw [Measure.fst_compProd]
    _ ≤ ENNReal.ofReal (2 * ε * ((Real.exp ε - 1) / (Real.exp ε + 1))) :=
        hInd.klDiv_le_two_mul_mul_tanh

/-- Quadratic local differential privacy bound on Markov channel mutual information on arbitrary
measurable spaces: if $\kappa(x) \approx_{\varepsilon, 0} \kappa(x')$ for all $x, x' \in \alpha$,
then $I(\mu, \kappa) \le \varepsilon^2$ in $[0, \infty]$. -/
theorem channelMutualInfo_le_sq_of_isApproxIndistinguishable
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (κ : Kernel α β) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    {ε : ℝ} (h : ∀ x x' : α, IsApproxIndistinguishable ε 0 (κ x) (κ x')) :
    channelMutualInfo μ κ ≤ ENNReal.ofReal (ε ^ 2) := by
  obtain ⟨x₀⟩ := Measure.nonempty_of_neZero (μ := μ)
  have hε : 0 ≤ ε := (h x₀ x₀).nonneg_of_zero
  exact (channelMutualInfo_le_two_mul_mul_tanh μ κ h).trans
    (ENNReal.ofReal_le_ofReal (two_mul_mul_tanh_ratio_le_sq hε))

/-- Real-valued quadratic local differential privacy bound on Markov channel mutual information on
arbitrary measurable spaces: if $\kappa(x) \approx_{\varepsilon, 0} \kappa(x')$ for all
$x, x' \in \alpha$, then $(I(\mu, \kappa)).\mathrm{toReal} \le \varepsilon^2$. -/
theorem toReal_channelMutualInfo_le_sq_of_isApproxIndistinguishable
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (κ : Kernel α β) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    {ε : ℝ} (h : ∀ x x' : α, IsApproxIndistinguishable ε 0 (κ x) (κ x')) :
    (channelMutualInfo μ κ).toReal ≤ ε ^ 2 :=
  ENNReal.toReal_le_of_le_ofReal (sq_nonneg ε)
    (channelMutualInfo_le_sq_of_isApproxIndistinguishable μ κ h)

/-- Linear-tanh local differential privacy bound on the mutual information of random variables
$(X, Z)$ generated through a Markov kernel $\kappa$ on arbitrary measurable spaces. -/
theorem mutualInfoRV_comp_kernel_le_two_mul_mul_tanh
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Z : Ω → β}
    (hX : AEMeasurable X P) {κ : Kernel α β} [IsMarkovKernel κ]
    (hjoint : P.map (fun ω ↦ (X ω, Z ω)) = (P.map X) ⊗ₘ κ)
    {ε : ℝ} (h : ∀ x x' : α, IsApproxIndistinguishable ε 0 (κ x) (κ x')) :
    mutualInfoRV X Z P ≤
      ENNReal.ofReal (2 * ε * ((Real.exp ε - 1) / (Real.exp ε + 1))) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [mutualInfoRV_def, hjoint, ← channelMutualInfo_def]
  exact channelMutualInfo_le_two_mul_mul_tanh (P.map X) κ h

/-- Quadratic local differential privacy bound on the mutual information of random variables
$(X, Z)$ generated through a Markov kernel $\kappa$ on arbitrary measurable spaces:
$I_P(X; Z) \le \varepsilon^2$ in $[0, \infty]$. -/
theorem mutualInfoRV_comp_kernel_le_sq_of_isApproxIndistinguishable
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Z : Ω → β}
    (hX : AEMeasurable X P) {κ : Kernel α β} [IsMarkovKernel κ]
    (hjoint : P.map (fun ω ↦ (X ω, Z ω)) = (P.map X) ⊗ₘ κ)
    {ε : ℝ} (h : ∀ x x' : α, IsApproxIndistinguishable ε 0 (κ x) (κ x')) :
    mutualInfoRV X Z P ≤ ENNReal.ofReal (ε ^ 2) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [mutualInfoRV_def, hjoint, ← channelMutualInfo_def]
  exact channelMutualInfo_le_sq_of_isApproxIndistinguishable (P.map X) κ h

/-- Real-valued quadratic local differential privacy bound on the mutual information of random
variables $(X, Z)$ generated through a Markov kernel $\kappa$ on arbitrary measurable spaces:
$(I_P(X; Z)).\mathrm{toReal} \le \varepsilon^2$. -/
theorem toReal_mutualInfoRV_comp_kernel_le_sq_of_isApproxIndistinguishable
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Z : Ω → β}
    (hX : AEMeasurable X P) {κ : Kernel α β} [IsMarkovKernel κ]
    (hjoint : P.map (fun ω ↦ (X ω, Z ω)) = (P.map X) ⊗ₘ κ)
    {ε : ℝ} (h : ∀ x x' : α, IsApproxIndistinguishable ε 0 (κ x) (κ x')) :
    (mutualInfoRV X Z P).toReal ≤ ε ^ 2 :=
  ENNReal.toReal_le_of_le_ofReal (sq_nonneg ε)
    (mutualInfoRV_comp_kernel_le_sq_of_isApproxIndistinguishable hX hjoint h)

/-- Rigidity at $\varepsilon = 0$: if a Markov kernel $\kappa$ satisfies
$\kappa(x) \approx_{0, 0} \kappa(x')$ for all $x, x' \in \alpha$, then $I(\mu, \kappa) = 0$ for
every input probability measure $\mu$. -/
theorem channelMutualInfo_eq_zero_of_isApproxIndistinguishable_zero
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (κ : Kernel α β) [IsProbabilityMeasure μ] [IsMarkovKernel κ]
    (h : ∀ x x' : α, IsApproxIndistinguishable 0 0 (κ x) (κ x')) :
    channelMutualInfo μ κ = 0 := by
  have hle := channelMutualInfo_le_sq_of_isApproxIndistinguishable μ κ h
  simpa using hle

end ChannelMutualInfoBounds

/-! ### Sharpness witness via binary randomized response -/

section SharpnessWitness

private lemma isProbabilityMeasure_bool_mix {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal q • Measure.dirac false) where
  measure_univ := by
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply,
      mul_one]
    rw [← ENNReal.ofReal_add hp hq, hpq, ENNReal.ofReal_one]

private lemma bool_mix_apply_true {p q : ℝ} :
    (ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal q • Measure.dirac false) {true} =
      ENNReal.ofReal p := by
  simp [Measure.dirac_apply' _ (MeasurableSet.singleton _)]

private lemma bool_mix_apply_false {p q : ℝ} :
    (ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal q • Measure.dirac false) {false} =
      ENNReal.ofReal q := by
  simp [Measure.dirac_apply' _ (MeasurableSet.singleton _)]

private lemma bool_mix_real_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (E : Set Bool) :
    (ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal q • Measure.dirac false).real E =
      E.indicator (fun _ ↦ p) true + E.indicator (fun _ ↦ q) false := by
  classical
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  rw [measureReal_def, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' true hE, Measure.dirac_apply' false hE, smul_eq_mul, smul_eq_mul]
  by_cases ht : true ∈ E <;> by_cases hf : false ∈ E <;>
    simp [ht, hf, ENNReal.toReal_add, hp, hq]

/-- **Sharpness and non-vacuity witness on `Bool`**: for every $\varepsilon > 0$, binary
randomized response with $p = e^\varepsilon / (e^\varepsilon + 1)$ and
$q = 1 / (e^\varepsilon + 1)$ yields probability measures $P, Q$ and a uniform-input Markov channel
$(\mu, \kappa)$ that are $(\varepsilon, 0)$-indistinguishable, achieve exact equality in the
event-difference, total-variation, and Jeffreys-divergence $\tanh$ bounds, and carry strictly
positive finite channel mutual information $0 < I(\mu, \kappa) \le \varepsilon^2$. -/
theorem exists_bool_isApproxIndistinguishable_tanh_sharp {ε : ℝ} (hε : 0 < ε) :
    ∃ (P Q : Measure Bool) (κ : Kernel Bool Bool) (μ : Measure Bool),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
        IsMarkovKernel κ ∧ IsProbabilityMeasure μ ∧
        IsApproxIndistinguishable ε 0 P Q ∧
        (∀ b₁ b₂ : Bool, IsApproxIndistinguishable ε 0 (κ b₁) (κ b₂)) ∧
        |P.real {true} - Q.real {true}| = (Real.exp ε - 1) / (Real.exp ε + 1) ∧
        MeasureTheory.tvDist P Q = 2 * ((Real.exp ε - 1) / (Real.exp ε + 1)) ∧
        (jeffreysDiv P Q).toReal = 2 * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) ∧
        0 < channelMutualInfo μ κ ∧ channelMutualInfo μ κ ≤ ENNReal.ofReal (ε ^ 2) := by
  let p : ℝ := Real.exp ε / (Real.exp ε + 1)
  let q : ℝ := 1 / (Real.exp ε + 1)
  have hden_pos : 0 < Real.exp ε + 1 := by positivity
  have hexp_gt_one : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  have hp_pos : 0 < p := div_pos (Real.exp_pos ε) hden_pos
  have hq_pos : 0 < q := div_pos zero_lt_one hden_pos
  have hp_nonneg : 0 ≤ p := hp_pos.le
  have hq_nonneg : 0 ≤ q := hq_pos.le
  have hpq_sum : p + q = 1 := by
    dsimp [p, q]
    field_simp
  have hp_eq_mul : p = Real.exp ε * q := by
    dsimp [p, q]
    ring
  have hp_div_q : p / q = Real.exp ε := by
    rw [hp_eq_mul, mul_div_cancel_right₀ _ hq_pos.ne']
  have hq_div_p : q / p = Real.exp (-ε) := by
    rw [Real.exp_neg, hp_eq_mul, mul_comm (Real.exp ε) q, ← div_div, div_self hq_pos.ne',
      one_div]
  let P : Measure Bool :=
    ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal q • Measure.dirac false
  let Q : Measure Bool :=
    ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal p • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := isProbabilityMeasure_bool_mix hp_nonneg hq_nonneg hpq_sum
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_bool_mix hq_nonneg hp_nonneg (add_comm p q ▸ hpq_sum)
  have hPQ : IsApproxIndistinguishable ε 0 P Q := by
    rw [isApproxIndistinguishable_iff_forall]
    intro E _
    rw [approxIndistinguishableReal_iff, add_zero, add_zero,
      bool_mix_real_eq hp_nonneg hq_nonneg E, bool_mix_real_eq hq_nonneg hp_nonneg E]
    have hq_le_ep : q ≤ Real.exp ε * p := by
      have h1 : q ≤ p := by
        dsimp [p, q]
        exact div_le_div_of_nonneg_right hexp_gt_one.le hden_pos.le
      exact h1.trans (le_mul_of_one_le_left hp_nonneg hexp_gt_one.le)
    by_cases ht : true ∈ E <;> by_cases hf : false ∈ E <;>
      simp only [ht, hf, Set.indicator_of_mem, Set.indicator_of_notMem, not_false_eq_true,
        zero_add, add_zero]
    · exact ⟨by simpa [hpq_sum, add_comm q p] using hexp_gt_one.le,
        by simpa [hpq_sum, add_comm q p] using hexp_gt_one.le⟩
    · exact ⟨le_of_eq hp_eq_mul, hq_le_ep⟩
    · exact ⟨hq_le_ep, le_of_eq hp_eq_mul⟩
    · simp
  let κ : Kernel Bool Bool := ⟨fun b ↦ if b then P else Q, measurable_of_countable _⟩
  have hκ_apply_true : κ true = P := rfl
  have hκ_apply_false : κ false = Q := rfl
  have hκ_markov : IsMarkovKernel κ := ⟨fun b ↦ by cases b <;> assumption⟩
  have hκ_ind : ∀ b₁ b₂ : Bool, IsApproxIndistinguishable ε 0 (κ b₁) (κ b₂) := by
    intro b₁ b₂
    cases b₁ <;> cases b₂
    · exact isApproxIndistinguishable_refl Q hε.le le_rfl
    · exact hPQ.symm
    · exact hPQ
    · exact isApproxIndistinguishable_refl P hε.le le_rfl
  have h_abs_true : |P.real {true} - Q.real {true}| = (Real.exp ε - 1) / (Real.exp ε + 1) := by
    rw [bool_mix_real_eq hp_nonneg hq_nonneg {true}, bool_mix_real_eq hq_nonneg hp_nonneg {true}]
    simp only [Set.indicator_of_mem (Set.mem_singleton true),
      Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)), add_zero]
    have hpq_diff : p - q = (Real.exp ε - 1) / (Real.exp ε + 1) := by
      dsimp [p, q]
      ring
    rw [hpq_diff, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hexp_gt_one.le) hden_pos.le)]
  have h_tv : MeasureTheory.tvDist P Q = 2 * ((Real.exp ε - 1) / (Real.exp ε + 1)) := by
    refine le_antisymm hPQ.tvDist_le_two_mul_tanh_ratio ?_
    have hetv_ge : 2 * (P {true} - Q {true}) ≤ etvDist P Q := by
      rw [etvDist_eq_two_mul_iSup_sub (by simp only [measure_univ])]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      exact le_iSup₂ (f := fun A (_ : MeasurableSet A) ↦ P A - Q A) {true}
        (MeasurableSet.singleton true)
    have hPtrue : P {true} = ENNReal.ofReal p := bool_mix_apply_true
    have hQtrue : Q {true} = ENNReal.ofReal q := bool_mix_apply_true
    have hsub : P {true} - Q {true} = ENNReal.ofReal (p - q) := by
      rw [hPtrue, hQtrue, ← ENNReal.ofReal_sub _ hq_nonneg]
    rw [hsub] at hetv_ge
    have hne : etvDist P Q ≠ ⊤ := etvDist_ne_top P Q
    have hreal := ENNReal.toReal_mono hne hetv_ge
    have hpq_diff : p - q = (Real.exp ε - 1) / (Real.exp ε + 1) := by
      dsimp [p, q]
      ring
    have hpq_sub : 0 ≤ p - q :=
      hpq_diff ▸ div_nonneg (sub_nonneg.mpr hexp_gt_one.le) hden_pos.le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hpq_sub] at hreal
    change 2 * (p - q) ≤ MeasureTheory.tvDist P Q at hreal
    linarith
  have hP_real_true : P.real {true} = p := by
    rw [bool_mix_real_eq hp_nonneg hq_nonneg {true}]
    simp
  have hP_real_false : P.real {false} = q := by
    rw [bool_mix_real_eq hp_nonneg hq_nonneg {false}]
    simp
  have hQ_real_true : Q.real {true} = q := by
    rw [bool_mix_real_eq hq_nonneg hp_nonneg {true}]
    simp
  have hQ_real_false : Q.real {false} = p := by
    rw [bool_mix_real_eq hq_nonneg hp_nonneg {false}]
    simp
  have hkl_PQ : klDiv P Q = ENNReal.ofReal (ε * ((Real.exp ε - 1) / (Real.exp ε + 1))) := by
    have hQ_ne : ∀ b : Bool, Q {b} ≠ 0 := fun b ↦ by
      cases b
      · rw [bool_mix_apply_false]
        exact (ENNReal.ofReal_pos.mpr hp_pos).ne'
      · rw [bool_mix_apply_true]
        exact (ENNReal.ofReal_pos.mpr hq_pos).ne'
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ_ne]
    simp only [Fintype.sum_bool, probReal_univ, add_sub_cancel_right, hP_real_true, hP_real_false,
      hQ_real_true, hQ_real_false, hp_div_q, hq_div_p, Real.log_exp]
    congr 1
    dsimp [p, q]
    ring
  have hkl_QP : klDiv Q P = ENNReal.ofReal (ε * ((Real.exp ε - 1) / (Real.exp ε + 1))) := by
    have hP_ne : ∀ b : Bool, P {b} ≠ 0 := fun b ↦ by
      cases b
      · rw [bool_mix_apply_false]
        exact (ENNReal.ofReal_pos.mpr hq_pos).ne'
      · rw [bool_mix_apply_true]
        exact (ENNReal.ofReal_pos.mpr hp_pos).ne'
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hP_ne]
    simp only [Fintype.sum_bool, probReal_univ, add_sub_cancel_right, hP_real_true, hP_real_false,
      hQ_real_true, hQ_real_false, hp_div_q, hq_div_p, Real.log_exp]
    congr 1
    dsimp [p, q]
    ring
  have h_jef : (jeffreysDiv P Q).toReal = 2 * ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) := by
    have hterm : 0 ≤ ε * ((Real.exp ε - 1) / (Real.exp ε + 1)) :=
      mul_nonneg hε.le (div_nonneg (sub_nonneg.mpr hexp_gt_one.le) hden_pos.le)
    rw [jeffreysDiv_def, hkl_PQ, hkl_QP, ← ENNReal.ofReal_add hterm hterm,
      ENNReal.toReal_ofReal (add_nonneg hterm hterm)]
    ring
  have hmi_pos : 0 < channelMutualInfo uniformBoolMeasure κ := by
    rw [pos_iff_ne_zero]
    intro hzero
    rw [channelMutualInfo_eq_zero_iff] at hzero
    have heval := congrArg (fun m : Measure (Bool × Bool) ↦ m ({true} ×ˢ {true})) hzero
    have hlhs : (uniformBoolMeasure ⊗ₘ κ) ({true} ×ˢ {true}) =
        ENNReal.ofReal p * (2 : ℝ≥0∞)⁻¹ := by
      rw [Measure.compProd_apply_prod (MeasurableSet.singleton true) (MeasurableSet.singleton true)]
      have hcongr : Set.EqOn (fun a : Bool ↦ κ a {true}) (fun _ ↦ P {true}) {true} := by
        intro a ha
        rw [Set.mem_singleton_iff] at ha
        subst ha
        rfl
      rw [setLIntegral_congr_fun (MeasurableSet.singleton true) hcongr,
        setLIntegral_const, uniformBoolMeasure_singleton, bool_mix_apply_true]
    have hcomp : (κ ∘ₘ uniformBoolMeasure) {true} = (2 : ℝ≥0∞)⁻¹ := by
      rw [Measure.bind_apply (MeasurableSet.singleton true) κ.aemeasurable,
        uniformBoolMeasure_eq_smul_dirac, lintegral_add_measure,
        lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' true (Kernel.measurable_coe κ (MeasurableSet.singleton true)),
        lintegral_dirac' false (Kernel.measurable_coe κ (MeasurableSet.singleton true)),
        hκ_apply_true, hκ_apply_false,
        bool_mix_apply_true, bool_mix_apply_true,
        smul_eq_mul, smul_eq_mul, ← mul_add, ← ENNReal.ofReal_add hp_nonneg hq_nonneg, hpq_sum,
        ENNReal.ofReal_one, mul_one]
    have hrhs : (uniformBoolMeasure.prod (κ ∘ₘ uniformBoolMeasure)) ({true} ×ˢ {true}) =
        (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
      rw [Measure.prod_prod, uniformBoolMeasure_singleton, hcomp]
    rw [hlhs, hrhs] at heval
    have hp_enn : ENNReal.ofReal p = (2 : ℝ≥0∞)⁻¹ :=
      (ENNReal.mul_left_inj (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ 0)
        (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ⊤)).mp heval
    have hp_real : p = 1 / 2 := by
      have := congrArg ENNReal.toReal hp_enn
      simpa [ENNReal.toReal_ofReal hp_nonneg] using this
    have hp_gt : 1 / 2 < p := by
      dsimp [p]
      rw [div_lt_div_iff₀ zero_lt_two hden_pos]
      linarith
    linarith
  exact ⟨P, Q, κ, uniformBoolMeasure, hP_prob, hQ_prob, hκ_markov, inferInstance, hPQ, hκ_ind,
    h_abs_true, h_tv, h_jef, hmi_pos,
    channelMutualInfo_le_sq_of_isApproxIndistinguishable uniformBoolMeasure κ hκ_ind⟩

end SharpnessWitness

end InformationTheory
