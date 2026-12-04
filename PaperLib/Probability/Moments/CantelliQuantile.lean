/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Convex.Integral
import PaperLib.Probability.Concentration.Cantelli
import PaperLib.Probability.WassersteinCLT.Basic

/-!
# Quadratic Wasserstein Moment Inequalities and Cantelli Quantile Deviation Bounds

This module establishes two general bridges linking $2$-Wasserstein distances, second moments,
variances, and generalized quantiles for probability measures with finite second moments, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Quadratic Wasserstein moment and variance bounds** on $\mathbb{R}$ and on Euclidean spaces
   $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`):
   - Mean-difference lower bound $(\mu_P - \mu_Q)^2 \le W_2^2(P, Q)$ (and $\|\mu_P - \mu_Q\|_2^2
     \le W_2^2(P, Q)$ in $\mathbb{R}^d$) via Jensen's inequality across arbitrary couplings.
   - Product-coupling variance upper bound $W_2^2(P, Q) \le (\mu_P - \mu_Q)^2 + \sigma_P^2 +
     \sigma_Q^2$ on $\mathbb{R}$ (and $W_2^2(P, Q) \le \mathbb{E}_P[\|X\|_2^2] +
     \mathbb{E}_Q[\|Y\|_2^2] - 2\langle \mu_P, \mu_Q \rangle$ on $\mathbb{R}^d$) via the
     independent coupling $P \otimes Q$.
   - Second-moment transfer inequality $\mathbb{E}_Q[Y^2] \le 2 W_2^2(P, Q) + 2\mathbb{E}_P[X^2]$
     and finiteness of $W_2(P, Q)$ under finite second moments.
2. **Cantelli one-sided quantile-mean deviation bounds**: for any Borel probability measure $Q$ on
   $\mathbb{R}$ with finite second moment, mean $\mu$, variance $\sigma^2$, and level
   $\tau \in (0, 1)$, the generalized lower quantile $T_\tau = Q.\mathrm{quantile}\ \tau$ satisfies
   \[
     \mu - \sigma \sqrt{\frac{1 - \tau}{\tau}}
     \;\le\; T_\tau \;\le\;
     \mu + \sigma \sqrt{\frac{\tau}{1 - \tau}},
     \qquad
     |\mu - T_\tau|
     \;\le\;
     \sigma \sqrt{\max\Bigl\{\frac{\tau}{1 - \tau}, \frac{1 - \tau}{\tau}\Bigr\}},
   \]
   proved via strict-exceedance Cantelli tail bounds and the quantile Galois correspondence.

## Main results

- `ProbabilityTheory.sq_integral_sub_le_wassersteinEDist_two_sq`,
  `ProbabilityTheory.wassersteinEDist_two_sq_le_add_variance`,
  `ProbabilityTheory.wassersteinEDist_two_ne_top_of_hasFiniteMoment`,
  `ProbabilityTheory.sq_integral_sub_le_toReal_wassersteinEDist_sq`,
  `ProbabilityTheory.toReal_wassersteinEDist_sq_le_add_variance`,
  `ProbabilityTheory.integral_sq_le_two_mul_wassersteinEDist_sq_add`: univariate $W_2$ mean,
  variance, and second-moment bounds.
- `ProbabilityTheory.norm_integral_sub_le_toReal_wassersteinEDist`,
  `ProbabilityTheory.toReal_wassersteinEDist_sq_le_integral_norm_sq`: Euclidean $\mathbb{R}^d$ $W_2$
  mean and second-moment bounds.
- `ProbabilityTheory.measureReal_lt_variance_div_of_subset_gt`,
  `ProbabilityTheory.quantile_le_integral_add_sqrt_variance`,
  `ProbabilityTheory.integral_sub_sqrt_variance_le_quantile`,
  `ProbabilityTheory.abs_integral_sub_quantile_le`: strict Cantelli tail bound and two-sided
  quantile-mean deviation bounds.

## References

- F. P. Cantelli, *Sui confini della probabilità*, Atti del Congresso Internazionale dei Matematici
  **6** (1929), 47–60.
- C. Villani, *Topics in Optimal Transportation*, Graduate Studies in Mathematics **58**, American
  Mathematical Society, 2003, `doi:10.1090/gsm/058`, ISBN 978-0-8218-3312-4.
- C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer, Berlin, 2009, `doi:10.1007/978-3-540-71050-9`, ISBN 978-3-540-71049-3.
- O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, Cham, 2021,
  `doi:10.1007/978-3-030-61871-1`, ISBN 978-3-030-61871-1.
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities*, Oxford University Press,
  2013, `doi:10.1093/acprof:oso/9780199535255.001.0001`, ISBN 978-0-19-953525-5.

## Tags

Wasserstein distance, second moment, variance, Cantelli inequality, quantile bound
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### Shared Wasserstein coupling helpers -/

section WassersteinCouplingHelpers

private lemma integrable_coupling_fst_id {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {P Q : Measure E} {γ : Measure (E × E)} [IsFiniteMeasure γ]
    (hγ : TauCeti.IsCoupling γ P Q) (hP : TauCeti.HasFiniteMoment 2 P) :
    Integrable (fun z : E × E ↦ z.1) γ := by
  have hmem : MemLp (fun z : E × E ↦ z.1) 2 γ := by
    have hP' : TauCeti.HasFiniteMoment 2 (γ.map Prod.fst) := by
      rwa [hγ.measurePreserving_fst.map_eq]
    exact TauCeti.memLp_of_hasFiniteMoment_map measurable_fst.aemeasurable hP'
  exact hmem.integrable one_le_two

private lemma integrable_coupling_snd_id {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {P Q : Measure E} {γ : Measure (E × E)} [IsFiniteMeasure γ]
    (hγ : TauCeti.IsCoupling γ P Q) (hQ : TauCeti.HasFiniteMoment 2 Q) :
    Integrable (fun z : E × E ↦ z.2) γ := by
  have hmem : MemLp (fun z : E × E ↦ z.2) 2 γ := by
    have hQ' : TauCeti.HasFiniteMoment 2 (γ.map Prod.snd) := by
      rwa [hγ.measurePreserving_snd.map_eq]
    exact TauCeti.memLp_of_hasFiniteMoment_map measurable_snd.aemeasurable hQ'
  exact hmem.integrable one_le_two

private lemma integral_coupling_sub_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {P Q : Measure E} {γ : Measure (E × E)} [IsFiniteMeasure γ]
    (hγ : TauCeti.IsCoupling γ P Q) (hP : TauCeti.HasFiniteMoment 2 P)
    (hQ : TauCeti.HasFiniteMoment 2 Q) :
    ∫ z : E × E, (z.1 - z.2) ∂γ = ∫ x, x ∂P - ∫ y, y ∂Q := by
  rw [integral_sub (integrable_coupling_fst_id hγ hP) (integrable_coupling_snd_id hγ hQ),
    hγ.integral_comp_fst (f := fun x : E ↦ x) aestronglyMeasurable_id,
    hγ.integral_comp_snd (f := fun y : E ↦ y) aestronglyMeasurable_id]

private lemma integrable_coupling_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P Q : Measure E} [IsProbabilityMeasure P]
    {γ : Measure (E × E)} (hγ : TauCeti.IsCoupling γ P Q)
    (hP : TauCeti.HasFiniteMoment 2 P) (hQ : TauCeti.HasFiniteMoment 2 Q) :
    Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) γ := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hP' : TauCeti.HasFiniteMoment 2 γ.fst := by
    change TauCeti.HasFiniteMoment 2 (γ.map Prod.fst)
    rwa [hγ.measurePreserving_fst.map_eq]
  have hQ' : TauCeti.HasFiniteMoment 2 γ.snd := by
    change TauCeti.HasFiniteMoment 2 (γ.map Prod.snd)
    rwa [hγ.measurePreserving_snd.map_eq]
  exact TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment hP' hQ'

private lemma ofReal_le_wassersteinEDist_two_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P Q : Measure E} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P) (hQ : TauCeti.HasFiniteMoment 2 Q) {c : ℝ}
    (hbound : ∀ {γ : Measure (E × E)}, TauCeti.IsCoupling γ P Q →
      c ≤ ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂γ) :
    ENNReal.ofReal c ≤ TauCeti.wassersteinEDist 2 P Q ^ (2 : ℝ) := by
  rw [wassersteinEDist_two_sq_eq_transportCost]
  refine TauCeti.le_transportCost fun γ hγ ↦ ?_
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hsq_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) γ :=
    integrable_coupling_norm_sub_sq hγ hP hQ
  have hlin : ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂γ) =
      ∫⁻ z : E × E, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂γ :=
    ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)
  rw [← hlin]
  exact ENNReal.ofReal_le_ofReal (hbound hγ)

private lemma le_toReal_wassersteinEDist_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : TauCeti.HasFiniteMoment 2 P) (hQ : TauCeti.HasFiniteMoment 2 Q) {c : ℝ}
    (hc : 0 ≤ c) (hcost : ENNReal.ofReal c ≤ TauCeti.wassersteinEDist 2 P Q ^ (2 : ℝ)) :
    c ≤ (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 := by
  have hne : TauCeti.wassersteinEDist 2 P Q ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      (measurable_edist (α := E)) hP).mp hQ
  have hreal := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg zero_le_two hne) hcost
  rwa [ENNReal.toReal_ofReal hc, ENNReal.rpow_two, ENNReal.toReal_pow] at hreal

private lemma wassersteinEDist_two_sq_le_prod_integral {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {P Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : TauCeti.HasFiniteMoment 2 P) (hQ : TauCeti.HasFiniteMoment 2 Q) :
    TauCeti.wassersteinEDist 2 P Q ^ (2 : ℝ) ≤
      ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂(P.prod Q)) := by
  have hγ : TauCeti.IsCoupling (P.prod Q) P Q := TauCeti.isCoupling_prod P Q
  have : IsProbabilityMeasure (P.prod Q) := hγ.isProbabilityMeasure
  have hsq_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) (P.prod Q) :=
    integrable_coupling_norm_sub_sq hγ hP hQ
  have hlin : ∫⁻ z : E × E, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂(P.prod Q) =
      ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂(P.prod Q)) :=
    (ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)).symm
  exact (wassersteinEDist_two_sq_le_lintegral hγ).trans_eq hlin

end WassersteinCouplingHelpers

/-! ### Quadratic Wasserstein moment and variance bounds -/

section WassersteinMomentsReal

private lemma integrable_sq_id {P : Measure ℝ} [IsFiniteMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P) :
    Integrable (fun x : ℝ ↦ x ^ 2) P := by
  simpa only [id_eq, Real.norm_eq_abs, sq_abs] using hP.memLp_id.integrable_sq

private lemma integral_sub_mean_eq_zero {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P) :
    ∫ x, x - ∫ y, y ∂P ∂P = 0 := by
  have hPx : Integrable (fun x : ℝ ↦ x) P := hP.memLp_id.integrable one_le_two
  rw [integral_sub hPx (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

/-- Lower bound on `ENNReal.ofReal ((μ_P - μ_Q) ^ 2)` by the squared $2$-Wasserstein extended
distance for a probability law `P` and measure `Q` on `ℝ` with finite second moments. -/
theorem sq_integral_sub_le_wassersteinEDist_two_sq {P Q : Measure ℝ}
    [IsProbabilityMeasure P]
    (hP : TauCeti.HasFiniteMoment 2 P) (hQ : TauCeti.HasFiniteMoment 2 Q) :
    ENNReal.ofReal ((∫ x, x ∂P - ∫ y, y ∂Q) ^ 2) ≤
      TauCeti.wassersteinEDist 2 P Q ^ (2 : ℝ) := by
  refine ofReal_le_wassersteinEDist_two_sq hP hQ fun {γ} hγ ↦ ?_
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hsq_int : Integrable (fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2) γ :=
    integrable_coupling_norm_sub_sq hγ hP hQ
  have hsub_int : Integrable (fun z : ℝ × ℝ ↦ z.1 - z.2) γ :=
    (integrable_coupling_fst_id hγ hP).sub (integrable_coupling_snd_id hγ hQ)
  have hjensen := ConvexOn.map_integral_le (Even.convexOn_pow (by decide : Even 2))
    (continuousOn_pow 2) isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hsub_int
    (by simpa only [Function.comp_def, Real.norm_eq_abs, sq_abs] using hsq_int)
  simpa only [Function.comp_def, integral_coupling_sub_id hγ hP hQ, Real.norm_eq_abs,
    sq_abs] using hjensen

/-- Upper bound on the squared $2$-Wasserstein extended distance by
`ENNReal.ofReal ((μ_P - μ_Q) ^ 2 + variance id P + variance id Q)` via the independent coupling
`P.prod Q`. -/
theorem wassersteinEDist_two_sq_le_add_variance {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : TauCeti.HasFiniteMoment 2 P) (hQ : TauCeti.HasFiniteMoment 2 Q) :
    TauCeti.wassersteinEDist 2 P Q ^ (2 : ℝ) ≤
      ENNReal.ofReal ((∫ x, x ∂P - ∫ y, y ∂Q) ^ 2 + variance id P + variance id Q) := by
  refine (wassersteinEDist_two_sq_le_prod_integral hP hQ).trans_eq ?_
  congr 1
  let μP : ℝ := ∫ x, x ∂P
  let μQ : ℝ := ∫ y, y ∂Q
  have hγ : TauCeti.IsCoupling (P.prod Q) P Q := TauCeti.isCoupling_prod P Q
  have hPx_c : Integrable (fun x : ℝ ↦ x - μP) P :=
    (hP.memLp_id.integrable one_le_two).sub (integrable_const μP)
  have hQy_c : Integrable (fun y : ℝ ↦ y - μQ) Q :=
    (hQ.memLp_id.integrable one_le_two).sub (integrable_const μQ)
  have hPx2 : Integrable (fun x : ℝ ↦ (x - μP) ^ 2) P := by
    simpa only [id_eq, Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      (hP.memLp_id.sub (memLp_const μP)).integrable_sq
  have hQy2 : Integrable (fun y : ℝ ↦ (y - μQ) ^ 2) Q := by
    simpa only [id_eq, Pi.sub_apply, Real.norm_eq_abs, sq_abs] using
      (hQ.memLp_id.sub (memLp_const μQ)).integrable_sq
  let f1 : ℝ × ℝ → ℝ := fun z ↦ (z.1 - μP) ^ 2
  let f2 : ℝ × ℝ → ℝ := fun z ↦ (z.2 - μQ) ^ 2
  let f3 : ℝ × ℝ → ℝ := fun _ ↦ (μP - μQ) ^ 2
  let f4 : ℝ × ℝ → ℝ := fun z ↦ 2 * ((z.1 - μP) * (z.2 - μQ))
  let f5 : ℝ × ℝ → ℝ := fun z ↦ 2 * (μP - μQ) * (z.1 - μP)
  let f6 : ℝ × ℝ → ℝ := fun z ↦ 2 * (μP - μQ) * (z.2 - μQ)
  have h1 : Integrable f1 (P.prod Q) := hγ.measurePreserving_fst.integrable_comp_of_integrable hPx2
  have h2 : Integrable f2 (P.prod Q) := hγ.measurePreserving_snd.integrable_comp_of_integrable hQy2
  have h3 : Integrable f3 (P.prod Q) := integrable_const _
  have h4 : Integrable f4 (P.prod Q) := (hPx_c.mul_prod hQy_c).const_mul 2
  have h5 : Integrable f5 (P.prod Q) :=
    (hγ.measurePreserving_fst.integrable_comp_of_integrable hPx_c).const_mul (2 * (μP - μQ))
  have h6 : Integrable f6 (P.prod Q) :=
    (hγ.measurePreserving_snd.integrable_comp_of_integrable hQy_c).const_mul (2 * (μP - μQ))
  have h12 : Integrable (fun z : ℝ × ℝ ↦ f1 z + f2 z) (P.prod Q) := h1.add h2
  have h123 : Integrable (fun z : ℝ × ℝ ↦ (f1 z + f2 z) + f3 z) (P.prod Q) := h12.add h3
  have h1234 : Integrable (fun z : ℝ × ℝ ↦ ((f1 z + f2 z) + f3 z) - f4 z) (P.prod Q) :=
    h123.sub h4
  have h56 : Integrable (fun z : ℝ × ℝ ↦ f5 z - f6 z) (P.prod Q) := h5.sub h6
  have hexpand : (fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2) =
      fun z ↦ (((f1 z + f2 z) + f3 z) - f4 z) + (f5 z - f6 z) := by
    ext z
    simp only [f1, f2, f3, f4, f5, f6, Real.norm_eq_abs, sq_abs]
    ring
  rw [hexpand, integral_add h1234 h56, integral_sub h123 h4, integral_add h12 h3,
    integral_add h1 h2, integral_sub h5 h6]
  have hi1 : ∫ z : ℝ × ℝ, f1 z ∂(P.prod Q) = variance id P := by
    rw [hγ.integral_comp_fst (f := fun x : ℝ ↦ (x - μP) ^ 2) (by fun_prop),
      variance_eq_integral hP.memLp_id.aemeasurable]
    rfl
  have hi2 : ∫ z : ℝ × ℝ, f2 z ∂(P.prod Q) = variance id Q := by
    rw [hγ.integral_comp_snd (f := fun y : ℝ ↦ (y - μQ) ^ 2) (by fun_prop),
      variance_eq_integral hQ.memLp_id.aemeasurable]
    rfl
  have hi3 : ∫ z : ℝ × ℝ, f3 z ∂(P.prod Q) = (μP - μQ) ^ 2 := by
    rw [integral_const, probReal_univ, one_smul]
  have hi4 : ∫ z : ℝ × ℝ, f4 z ∂(P.prod Q) = 0 := by
    rw [integral_const_mul (μ := P.prod Q) 2 (fun z : ℝ × ℝ ↦ (z.1 - μP) * (z.2 - μQ)),
      integral_prod_mul (fun x : ℝ ↦ x - μP) (fun y : ℝ ↦ y - μQ),
      integral_sub_mean_eq_zero hP, zero_mul, mul_zero]
  have hi5 : ∫ z : ℝ × ℝ, f5 z ∂(P.prod Q) = 0 := by
    rw [integral_const_mul (μ := P.prod Q) (2 * (μP - μQ)) (fun z : ℝ × ℝ ↦ z.1 - μP),
      hγ.integral_comp_fst (f := fun x : ℝ ↦ x - μP) (by fun_prop),
      integral_sub_mean_eq_zero hP, mul_zero]
  have hi6 : ∫ z : ℝ × ℝ, f6 z ∂(P.prod Q) = 0 := by
    rw [integral_const_mul (μ := P.prod Q) (2 * (μP - μQ)) (fun z : ℝ × ℝ ↦ z.2 - μQ),
      hγ.integral_comp_snd (f := fun y : ℝ ↦ y - μQ) (by fun_prop),
      integral_sub_mean_eq_zero hQ, mul_zero]
  rw [hi1, hi2, hi3, hi4, hi5, hi6]
  ring

/-- For probability laws `P` and `Q` on `ℝ` with finite second moments, `wassersteinEDist 2 P Q`
is finite. -/
theorem wassersteinEDist_two_ne_top_of_hasFiniteMoment {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : TauCeti.HasFiniteMoment 2 P) (hQ : TauCeti.HasFiniteMoment 2 Q) :
    TauCeti.wassersteinEDist 2 P Q ≠ ∞ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
    (measurable_edist (α := ℝ)) hP).mp hQ

/-- Real-valued squared $2$-Wasserstein mean-difference lower bound:
`(μ_P - μ_Q) ^ 2 ≤ (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2`. -/
theorem sq_integral_sub_le_toReal_wassersteinEDist_sq {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : TauCeti.HasFiniteMoment 2 P) (hQ : TauCeti.HasFiniteMoment 2 Q) :
    (∫ x, x ∂P - ∫ y, y ∂Q) ^ 2 ≤ (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 :=
  le_toReal_wassersteinEDist_sq hP hQ (sq_nonneg _)
    (sq_integral_sub_le_wassersteinEDist_two_sq hP hQ)

/-- Real-valued squared $2$-Wasserstein variance upper bound:
`(TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 ≤ (μ_P - μ_Q) ^ 2 + variance id P + variance id Q`. -/
theorem toReal_wassersteinEDist_sq_le_add_variance {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : TauCeti.HasFiniteMoment 2 P) (hQ : TauCeti.HasFiniteMoment 2 Q) :
    (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 ≤
      (∫ x, x ∂P - ∫ y, y ∂Q) ^ 2 + variance id P + variance id Q := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (wassersteinEDist_two_sq_le_add_variance hP hQ)
  have hnn : 0 ≤ (∫ x, x ∂P - ∫ y, y ∂Q) ^ 2 + variance id P + variance id Q :=
    add_nonneg (add_nonneg (sq_nonneg _) (variance_nonneg _ _)) (variance_nonneg _ _)
  rwa [ENNReal.toReal_ofReal hnn, ENNReal.rpow_two, ENNReal.toReal_pow] at h

/-- Second-moment $2$-Wasserstein transfer inequality: for probability laws `P` and `Q` on `ℝ`
with finite second moments, `∫ y, y ^ 2 ∂Q ≤ 2 * (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 +
2 * ∫ x, x ^ 2 ∂P`. -/
theorem integral_sq_le_two_mul_wassersteinEDist_sq_add {P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : TauCeti.HasFiniteMoment 2 P) (hQ : TauCeti.HasFiniteMoment 2 Q) :
    ∫ y, y ^ 2 ∂Q ≤ 2 * (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 + 2 * ∫ x, x ^ 2 ∂P := by
  rcases le_total ((∫ y, y ^ 2 ∂Q - 2 * ∫ x, x ^ 2 ∂P) / 2) 0 with hnonpos | hnonneg
  · linarith [sq_nonneg (TauCeti.wassersteinEDist 2 P Q).toReal]
  · have hcost : ENNReal.ofReal ((∫ y, y ^ 2 ∂Q - 2 * ∫ x, x ^ 2 ∂P) / 2) ≤
        TauCeti.wassersteinEDist 2 P Q ^ (2 : ℝ) := by
      refine ofReal_le_wassersteinEDist_two_sq hP hQ fun {γ} hγ ↦ ?_
      have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
      have hsq_int : Integrable (fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2) γ :=
        integrable_coupling_norm_sub_sq hγ hP hQ
      have h1_sq : Integrable (fun z : ℝ × ℝ ↦ z.1 ^ 2) γ :=
        hγ.measurePreserving_fst.integrable_comp_of_integrable (integrable_sq_id hP)
      have h2_sq : Integrable (fun z : ℝ × ℝ ↦ z.2 ^ 2) γ :=
        hγ.measurePreserving_snd.integrable_comp_of_integrable (integrable_sq_id hQ)
      have h_eq : (∫ y, y ^ 2 ∂Q - 2 * ∫ x, x ^ 2 ∂P) / 2 =
          ∫ z : ℝ × ℝ, (z.2 ^ 2 - 2 * z.1 ^ 2) / 2 ∂γ := by
        rw [integral_div, integral_sub h2_sq (h1_sq.const_mul 2), integral_const_mul,
          hγ.integral_comp_fst (f := fun x : ℝ ↦ x ^ 2) (by fun_prop),
          hγ.integral_comp_snd (f := fun y : ℝ ↦ y ^ 2) (by fun_prop)]
      rw [h_eq]
      refine integral_mono_ae ((h2_sq.sub (h1_sq.const_mul 2)).div_const 2) hsq_int ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (2 * z.1 - z.2)]
    linarith [le_toReal_wassersteinEDist_sq hP hQ hnonneg hcost]

end WassersteinMomentsReal

/-! ### Multivariate Euclidean Wasserstein moment bounds -/

section WassersteinMomentsEuclidean

/-- Lower bound on `‖μ_P - μ_Q‖_2 ^ 2` by the squared $2$-Wasserstein distance for probability
laws `P` and `Q` on `EuclideanSpace ℝ (Fin d)` with finite second moments. -/
theorem norm_integral_sub_le_toReal_wassersteinEDist {d : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : TauCeti.HasFiniteMoment 2 P) (hQ : TauCeti.HasFiniteMoment 2 Q) :
    ‖∫ x, x ∂P - ∫ y, y ∂Q‖ ^ 2 ≤ (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 := by
  refine le_toReal_wassersteinEDist_sq hP hQ (sq_nonneg _) ?_
  refine ofReal_le_wassersteinEDist_two_sq hP hQ fun {γ} hγ ↦ ?_
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hsq_int : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖z.1 - z.2‖ ^ 2) γ :=
    integrable_coupling_norm_sub_sq hγ hP hQ
  have hnorm_int : Integrable
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖z.1 - z.2‖) γ :=
    ((integrable_coupling_fst_id hγ hP).sub (integrable_coupling_snd_id hγ hQ)).norm
  have h1 : ‖∫ x, x ∂P - ∫ y, y ∂Q‖ ≤
      ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), ‖z.1 - z.2‖ ∂γ := by
    rw [← integral_coupling_sub_id hγ hP hQ]
    exact norm_integral_le_integral_norm _
  have h2 := ConvexOn.map_integral_le (Even.convexOn_pow (by decide : Even 2))
    (continuousOn_pow 2) isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) hnorm_int
    (by simpa only [Function.comp_def, Real.norm_eq_abs, sq_abs] using hsq_int)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- Upper bound on the squared $2$-Wasserstein distance on `EuclideanSpace ℝ (Fin d)` by
`∫ x, ‖x‖ ^ 2 ∂P + ∫ y, ‖y‖ ^ 2 ∂Q - 2 * ⟪∫ x, x ∂P, ∫ y, y ∂Q⟫` via the independent coupling
`P.prod Q`. -/
theorem toReal_wassersteinEDist_sq_le_integral_norm_sq {d : ℕ}
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : TauCeti.HasFiniteMoment 2 P) (hQ : TauCeti.HasFiniteMoment 2 Q) :
    (TauCeti.wassersteinEDist 2 P Q).toReal ^ 2 ≤
      ∫ x, ‖x‖ ^ 2 ∂P + ∫ y, ‖y‖ ^ 2 ∂Q - 2 * ⟪∫ x, x ∂P, ∫ y, y ∂Q⟫ := by
  have hγ : TauCeti.IsCoupling (P.prod Q) P Q := TauCeti.isCoupling_prod P Q
  have hW := wassersteinEDist_two_sq_le_prod_integral hP hQ
  have hPx_sq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) P := by
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using hP.memLp_id.norm.integrable_sq
  have hQy_sq : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) Q := by
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using hQ.memLp_id.norm.integrable_sq
  have hPx_id : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x) P :=
    hP.memLp_id.integrable one_le_two
  have hQy_id : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y) Q :=
    hQ.memLp_id.integrable one_le_two
  have hcoordP (i : Fin d) : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) P :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hPx_id
  have hcoordQ (i : Fin d) : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) Q :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integrable_comp hQy_id
  let f1 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ‖z.1‖ ^ 2
  let f2 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ‖z.2‖ ^ 2
  let f3 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ 2 * ∑ i : Fin d, z.1 i * z.2 i
  have h1 : Integrable f1 (P.prod Q) :=
    hγ.measurePreserving_fst.integrable_comp_of_integrable hPx_sq
  have h2 : Integrable f2 (P.prod Q) :=
    hγ.measurePreserving_snd.integrable_comp_of_integrable hQy_sq
  have h3 : Integrable f3 (P.prod Q) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ (hcoordP i).mul_prod (hcoordQ i)).const_mul 2
  have h12 : Integrable (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      f1 z + f2 z) (P.prod Q) := h1.add h2
  have hexpand : (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖z.1 - z.2‖ ^ 2) =
      fun z ↦ (f1 z + f2 z) - f3 z := by
    ext z
    simp only [f1, f2, f3]
    rw [norm_sub_sq_real, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    ring
  have hint_eq : ∫ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖z.1 - z.2‖ ^ 2 ∂(P.prod Q) =
      ∫ x, ‖x‖ ^ 2 ∂P + ∫ y, ‖y‖ ^ 2 ∂Q - 2 * ⟪∫ x, x ∂P, ∫ y, y ∂Q⟫ := by
    rw [hexpand, integral_sub h12 h3, integral_add h1 h2,
      hγ.integral_comp_fst (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (by fun_prop),
      hγ.integral_comp_snd (f := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (by fun_prop)]
    congr 1
    rw [integral_const_mul (μ := P.prod Q) 2 (fun z : _ ↦ ∑ i : Fin d, z.1 i * z.2 i),
      integral_finsetSum Finset.univ fun i _ ↦ (hcoordP i).mul_prod (hcoordQ i),
      PiLp.inner_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_prod_mul (fun x : EuclideanSpace ℝ (Fin d) ↦ x i)
      (fun y : EuclideanSpace ℝ (Fin d) ↦ y i), RCLike.inner_apply, conj_trivial, mul_comm]
    have hp : (∫ x, x ∂P) i = ∫ x, x i ∂P :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm hPx_id).symm
    have hq : (∫ y, y ∂Q) i = ∫ y, y i ∂Q :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).integral_comp_comm hQy_id).symm
    rw [hp, hq]
  rw [hint_eq] at hW
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hW
  have hnn : 0 ≤ ∫ x, ‖x‖ ^ 2 ∂P + ∫ y, ‖y‖ ^ 2 ∂Q - 2 * ⟪∫ x, x ∂P, ∫ y, y ∂Q⟫ := by
    rw [← hint_eq]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  rwa [ENNReal.toReal_ofReal hnn, ENNReal.rpow_two, ENNReal.toReal_pow] at hreal

end WassersteinMomentsEuclidean

/-! ### Cantelli quantile-mean deviation bounds -/

section CantelliQuantile

private lemma one_sub_measureReal_Ioi_eq_cdf (Q : Measure ℝ) [IsProbabilityMeasure Q] (c : ℝ) :
    1 - Q.real (Ioi c) = cdf Q c := by
  have hcompl : Ioi c = (Iic c)ᶜ := by ext x; simp
  rw [hcompl, probReal_compl_eq_one_sub₀ measurableSet_Iic.nullMeasurableSet, cdf_eq_real]
  ring

/-- **Strict-exceedance Cantelli inequality**: if `X ∈ L^2(μ)` on a probability space, `0 < t`,
and the strict lower-tail event `s` with `s ⊆ {ω | t < μ[X] - X ω}` is measurable and has
positive measure, then `μ.real s < variance X μ / (variance X μ + t ^ 2)`. -/
theorem measureReal_lt_variance_div_of_subset_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t)
    {s : Set Ω} (hs_meas : MeasurableSet s) (hs_pos : 0 < μ s)
    (hs_sub : s ⊆ {ω | t < μ[X] - X ω}) :
    μ.real s < variance X μ / (variance X μ + t ^ 2) := by
  let Y : Ω → ℝ := fun ω ↦ μ[X] - X ω
  let u : ℝ := variance X μ / t
  have hu : 0 ≤ u := div_nonneg (variance_nonneg X μ) ht.le
  have htu_pos : 0 < t + u := by linarith
  have heq : (fun ω ↦ (Y ω + u) ^ 2) = fun ω ↦ (X ω - μ[X] + (-u)) ^ 2 := by
    ext ω
    dsimp only [Y]
    ring
  have h_int_shift : Integrable (fun ω ↦ (Y ω + u) ^ 2) μ := by
    simpa only [heq] using integrable_sub_integral_add_sq hX (-u)
  have h_expand : ∫ ω, (Y ω + u) ^ 2 ∂μ = variance X μ + u ^ 2 := by
    rw [heq, integral_sub_integral_add_sq hX (-u), neg_sq]
  have hpos_on : ∀ ω ∈ s, 0 < (Y ω + u) ^ 2 - (t + u) ^ 2 := by
    intro ω hω
    have hlt : t < Y ω := hs_sub hω
    have hsq : (t + u) ^ 2 < (Y ω + u) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) htu_pos.le two_ne_zero
    linarith
  have hdiff_pos : 0 < ∫ ω in s, ((Y ω + u) ^ 2 - (t + u) ^ 2) ∂μ := by
    rw [← integral_indicator hs_meas]
    refine (integral_pos_iff_support_of_nonneg_ae ?_
      ((h_int_shift.sub (integrable_const _)).indicator hs_meas)).mpr ?_
    · refine ae_of_all _ fun ω ↦ ?_
      rw [Pi.zero_apply]
      by_cases hω : ω ∈ s
      · rw [indicator_of_mem hω]
        exact (hpos_on ω hω).le
      · rw [indicator_of_notMem hω]
    · have hsub_supp :
          s ⊆ Function.support (s.indicator fun ω ↦ (Y ω + u) ^ 2 - (t + u) ^ 2) := by
        intro ω hω
        simp only [Function.mem_support, indicator_of_mem hω]
        exact (hpos_on ω hω).ne'
      exact hs_pos.trans_le (measure_mono hsub_supp)
  have hset_lt : (t + u) ^ 2 * μ.real s < ∫ ω in s, (Y ω + u) ^ 2 ∂μ := by
    rw [integral_sub h_int_shift.integrableOn (integrable_const _).integrableOn,
      setIntegral_const, smul_eq_mul, mul_comm (μ.real s)] at hdiff_pos
    linarith
  have hset_le : ∫ ω in s, (Y ω + u) ^ 2 ∂μ ≤ ∫ ω, (Y ω + u) ^ 2 ∂μ :=
    setIntegral_le_integral h_int_shift (ae_of_all _ fun ω ↦ sq_nonneg _)
  have hstrict : (t + u) ^ 2 * μ.real s < variance X μ + u ^ 2 := by linarith
  have h2 : (variance X μ + t ^ 2) ^ 2 * μ.real s < variance X μ * (variance X μ + t ^ 2) := by
    have hmul := mul_lt_mul_of_pos_left hstrict (sq_pos_of_pos ht)
    have hlhs : t ^ 2 * ((t + u) ^ 2 * μ.real s) =
        (variance X μ + t ^ 2) ^ 2 * μ.real s := by
      dsimp only [u]
      field_simp [ht.ne']
      ring
    have hrhs : t ^ 2 * (variance X μ + u ^ 2) =
        variance X μ * (variance X μ + t ^ 2) := by
      dsimp only [u]
      field_simp [ht.ne']
      ring
    linarith
  have hpos : 0 < variance X μ + t ^ 2 :=
    add_pos_of_nonneg_of_pos (variance_nonneg X μ) (sq_pos_of_pos ht)
  rw [lt_div_iff₀ hpos]
  exact lt_of_mul_lt_mul_left (by linarith : (variance X μ + t ^ 2) *
    (μ.real s * (variance X μ + t ^ 2)) < (variance X μ + t ^ 2) * variance X μ) hpos.le

/-- **Upper Cantelli quantile bound**: for any probability measure `Q` on `ℝ` with finite second
moment, mean `μ = ∫ x, x ∂Q`, variance `σ² = variance id Q`, and `τ ∈ Ioo 0 1`,
`Q.quantile τ ≤ ∫ x, x ∂Q + √(variance id Q) * √(τ / (1 - τ))`. -/
theorem quantile_le_integral_add_sqrt_variance {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ : TauCeti.HasFiniteMoment 2 Q) {τ : ℝ} (hτ : τ ∈ Ioo 0 1) :
    Q.quantile τ ≤ ∫ x, x ∂Q + √(variance id Q) * √(τ / (1 - τ)) := by
  let μ : ℝ := ∫ x, x ∂Q
  let σ : ℝ := √(variance id Q)
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  rcases eq_or_lt_of_le (variance_nonneg id Q) with hσ0 | hσpos
  · have hσ_zero : σ = 0 := by simp [σ, ← hσ0]
    change Q.quantile τ ≤ μ + σ * √(τ / (1 - τ))
    rw [hσ_zero, zero_mul, add_zero]
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    have hup := variance_add_sq_mul_measureReal_sub_integral_ge_le hQ.memLp_id hε2.le
    rw [← hσ0, zero_add] at hup
    change (ε / 2) ^ 2 * Q.real {x : ℝ | ε / 2 ≤ x - μ} ≤ 0 at hup
    have hmeas_zero : Q.real {x : ℝ | ε / 2 ≤ x - μ} = 0 :=
      le_antisymm (by nlinarith [sq_pos_of_pos hε2,
        measureReal_nonneg (μ := Q) (s := {x : ℝ | ε / 2 ≤ x - μ})]) measureReal_nonneg
    have hsub : Ioi (μ + ε / 2) ⊆ {x : ℝ | ε / 2 ≤ x - μ} := fun x (hx : μ + ε / 2 < x) ↦ by
      change ε / 2 ≤ x - μ; linarith
    have hIoi : Q.real (Ioi (μ + ε / 2)) = 0 :=
      le_antisymm ((measureReal_mono hsub (measure_ne_top Q _)).trans_eq hmeas_zero)
        measureReal_nonneg
    have hcdf : cdf Q (μ + ε / 2) = 1 := by
      rw [← one_sub_measureReal_Ioi_eq_cdf Q (μ + ε / 2), hIoi, sub_zero]
    have hqle : Q.quantile τ ≤ μ + ε / 2 :=
      (Measure.quantile_le_iff Q hτ.1 hτ.2).mpr (by linarith [hτ.2])
    linarith
  · let t : ℝ := σ * √(τ / (1 - τ))
    have ht_pos : 0 < t := mul_pos (Real.sqrt_pos.mpr hσpos) (Real.sqrt_pos.mpr (div_pos hτ.1 h1τ))
    have hup := variance_add_sq_mul_measureReal_sub_integral_ge_le hQ.memLp_id ht_pos.le
    have hpos : 0 < variance id Q + t ^ 2 :=
      add_pos_of_nonneg_of_pos (variance_nonneg id Q) (sq_pos_of_pos ht_pos)
    have hdiv : Q.real {x : ℝ | t ≤ x - μ} ≤ variance id Q / (variance id Q + t ^ 2) := by
      rw [le_div_iff₀ hpos, mul_comm]
      exact hup
    have hval : variance id Q / (variance id Q + t ^ 2) = 1 - τ := by
      have ht2 : t ^ 2 = variance id Q * (τ / (1 - τ)) := by
        dsimp only [t, σ]
        rw [mul_pow, Real.sq_sqrt hσpos.le, Real.sq_sqrt (div_pos hτ.1 h1τ).le]
      rw [ht2]
      field_simp [hσpos.ne', h1τ.ne']
      ring
    have hsub : Ioi (μ + t) ⊆ {x : ℝ | t ≤ x - μ} := fun x (hx : μ + t < x) ↦ by
      change t ≤ x - μ; linarith
    have hIoi : Q.real (Ioi (μ + t)) ≤ 1 - τ :=
      (measureReal_mono hsub (measure_ne_top Q _)).trans (hdiv.trans_eq hval)
    have hcdf : τ ≤ cdf Q (μ + t) := by
      rw [← one_sub_measureReal_Ioi_eq_cdf Q (μ + t)]
      linarith
    exact (Measure.quantile_le_iff Q hτ.1 hτ.2).mpr hcdf

/-- **Lower Cantelli quantile bound**: for any probability measure `Q` on `ℝ` with finite second
moment, mean `μ = ∫ x, x ∂Q`, variance `σ² = variance id Q`, and `τ ∈ Ioo 0 1`,
`∫ x, x ∂Q - √(variance id Q) * √((1 - τ) / τ) ≤ Q.quantile τ`. -/
theorem integral_sub_sqrt_variance_le_quantile {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ : TauCeti.HasFiniteMoment 2 Q) {τ : ℝ} (hτ : τ ∈ Ioo 0 1) :
    ∫ x, x ∂Q - √(variance id Q) * √((1 - τ) / τ) ≤ Q.quantile τ := by
  let μ : ℝ := ∫ x, x ∂Q
  let σ : ℝ := √(variance id Q)
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  by_contra! hlt
  change Q.quantile τ < μ - σ * √((1 - τ) / τ) at hlt
  let y : ℝ := Q.quantile τ
  have hcdf_le : τ ≤ Q.real (Iic y) := by
    have h1 := (Measure.quantile_le_iff Q hτ.1 hτ.2).mp le_rfl
    simpa [y, cdf_eq_real] using h1
  have hy_pos : 0 < Q (Iic y) := by
    by_contra! h0
    have hr0 : Q.real (Iic y) = 0 := by simp [Measure.real, le_antisymm h0 bot_le]
    linarith [hτ.1]
  rcases eq_or_lt_of_le (variance_nonneg id Q) with hσ0 | hσpos
  · have hσ_zero : σ = 0 := by simp [σ, ← hσ0]
    rw [hσ_zero, zero_mul, sub_zero] at hlt
    let s : ℝ := (μ - y) / 2
    have hs_pos : 0 < s := by dsimp only [s]; linarith
    have hsub : Iic y ⊆ {x : ℝ | s < μ - x} := fun x (hx : x ≤ y) ↦ by
      change s < μ - x; dsimp only [s]; linarith
    have hstrict := measureReal_lt_variance_div_of_subset_gt hQ.memLp_id hs_pos
      measurableSet_Iic hy_pos hsub
    rw [← hσ0, zero_div] at hstrict
    linarith [hτ.1]
  · let s : ℝ := σ * √((1 - τ) / τ)
    have hs_pos : 0 < s := mul_pos (Real.sqrt_pos.mpr hσpos) (Real.sqrt_pos.mpr (div_pos h1τ hτ.1))
    have hsub : Iic y ⊆ {x : ℝ | s < μ - x} := fun x (hx : x ≤ y) ↦ by
      change s < μ - x; linarith
    have hstrict := measureReal_lt_variance_div_of_subset_gt hQ.memLp_id hs_pos
      measurableSet_Iic hy_pos hsub
    have hval : variance id Q / (variance id Q + s ^ 2) = τ := by
      have hs2 : s ^ 2 = variance id Q * ((1 - τ) / τ) := by
        dsimp only [s, σ]
        rw [mul_pow, Real.sq_sqrt hσpos.le, Real.sq_sqrt (div_pos h1τ hτ.1).le]
      rw [hs2]
      field_simp [hσpos.ne', hτ.1.ne']
      ring
    linarith

/-- **Two-sided Cantelli quantile-mean deviation inequality**: for any probability measure `Q` on
`ℝ` with finite second moment and any `τ ∈ Ioo 0 1`,
`|∫ x, x ∂Q - Q.quantile τ| ≤ √(variance id Q) * √(max (τ / (1 - τ)) ((1 - τ) / τ))`. -/
theorem abs_integral_sub_quantile_le {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ : TauCeti.HasFiniteMoment 2 Q) {τ : ℝ} (hτ : τ ∈ Ioo 0 1) :
    |∫ x, x ∂Q - Q.quantile τ| ≤ √(variance id Q) * √(max (τ / (1 - τ)) ((1 - τ) / τ)) := by
  have hup := quantile_le_integral_add_sqrt_variance hQ hτ
  have hlo := integral_sub_sqrt_variance_le_quantile hQ hτ
  have hσ : 0 ≤ √(variance id Q) := Real.sqrt_nonneg _
  have hm1 : √(variance id Q) * √(τ / (1 - τ)) ≤
      √(variance id Q) * √(max (τ / (1 - τ)) ((1 - τ) / τ)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ _)) hσ
  have hm2 : √(variance id Q) * √((1 - τ) / τ) ≤
      √(variance id Q) * √(max (τ / (1 - τ)) ((1 - τ) / τ)) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right _ _)) hσ
  rw [abs_le]
  constructor <;> linarith

end CantelliQuantile

end ProbabilityTheory
