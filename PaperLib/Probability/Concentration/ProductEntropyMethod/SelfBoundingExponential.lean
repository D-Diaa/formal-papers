/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Concentration.ProductEntropyMethod.HerbstModifiedLSI

import PaperLib.Probability.Concentration.EntropyMethod
import PaperLib.Probability.Concentration.SelfBounding.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Boucheron--Lugosi--Massart Exponential Inequalities and Self-Bounding Tails

This module develops exponential Efron--Stein concentration inequalities and Bernstein-type
tail bounds for `(a, b)`-self-bounding functions on finite product probability spaces via the
entropy method and the Herbst differential inequality, proved unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.ProbabilityTheory.ProductEntropyMethod.IsSelfBounding`: `(a, b)`-self-bounding
  property for nonnegative functions on a finite product space equipped with leave-one-out
  approximations.

## Main results

* `PaperLib.ProbabilityTheory.ProductEntropyMethod.funcEntropy_exp_le_integral_vPlus`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.boucheron_lugosi_massart_exponential_upper`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.boucheron_lugosi_massart_exponential_lower`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.boucheron_lugosi_massart_upper_tail_of_vPlus_le`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod
    .boucheron_lugosi_massart_lower_tail_of_vMinus_le`:
  Boucheron--Lugosi--Massart exponential Efron--Stein inequalities and sub-Gaussian tails under
  bounded `V_+` / `V_-`.
* `PaperLib.ProbabilityTheory.ProductEntropyMethod.isSelfBounding_iff`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.IsSelfBounding.intro`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.IsSelfBounding.nonneg`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.IsSelfBounding.update_eq`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.IsSelfBounding.sub_nonneg`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.IsSelfBounding.sub_le_one`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.IsSelfBounding.sum_sub_le`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.IsSelfBounding.zero_le_mul_add`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.IsSelfBounding.mono`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.IsSelfBounding.mono_right`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.IsSelfBounding.add_const`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.isSelfBounding_const`:
  interface, projection, monotonicity, and shift API for `(a, b)`-self-bounding functions.
* `PaperLib.ProbabilityTheory.ProductEntropyMethod.selfBounding_upper_modifiedLSI`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.selfBounding_upper_tail`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.selfBounding_lower_tail`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.selfBounding_upper_lower_tail`,
  `PaperLib.ProbabilityTheory.ProductEntropyMethod.selfBounding_upper_lower_tail_of_one_le`:
  `(a, b)`-self-bounding modified logarithmic Sobolev inequality and unified upper and lower
  Bernstein-type tail bounds.

## References

* S. Boucheron, G. Lugosi, and P. Massart, *A sharp concentration inequality with applications*
  (2000), Random Structures & Algorithms 16(3), 277–292.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration inequalities using the entropy method*
  (2003), The Annals of Probability 31(3), 1583–1614, Theorems 2 and 5, Corollary 3.
* C. McDiarmid and B. Reed, *Concentration for self-bounding functions and an inequality of
  Talagrand* (2006), Random Structures & Algorithms 29(4), 549–557, Theorem 2.
* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence* (2013), Oxford University Press, Chapter 6 (§§6.6–6.11), ISBN 978-0-19-953525-5,
  doi:10.1093/acprof:oso/9780199535255.001.0001.

## Tags

concentration inequality, entropy method, Efron--Stein, Herbst argument, self-bounding
-/

universe u

public section

open Filter MeasureTheory Set
open ProbabilityTheory ProbabilityTheory.ProductEntropyMethod
open scoped BigOperators ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory.ProductEntropyMethod

/-! ### 0. Private Helpers -/

private lemma integrable_exp_and_mul_log_of_abs_le_sb {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → ℝ} {M : ℝ}
    (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) (lam : ℝ) :
    Integrable (fun x ↦ Real.exp (lam * f x)) P ∧
      Integrable (fun x ↦ Real.exp (lam * f x) * Real.log (Real.exp (lam * f x))) P := by
  have hE_int : Integrable (fun x ↦ Real.exp (lam * f x)) P :=
    integrable_exp_mul_of_mem_Icc hf.aemeasurable (ae_of_all _ fun x ↦ abs_le.mp (hM x))
  refine ⟨hE_int, ?_⟩
  rw [show (fun x ↦ Real.exp (lam * f x) * Real.log (Real.exp (lam * f x))) =
      fun x ↦ (lam * f x) * Real.exp (lam * f x) from
    funext fun x ↦ by rw [Real.log_exp, mul_comm]]
  exact hE_int.bdd_mul (hf.const_mul lam).aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg lam))

private lemma tendsto_const_mul_sq_div_self_sb (c : ℝ) :
    Tendsto (fun s : ℝ ↦ (c * s ^ 2) / s) (𝓝[>] 0) (𝓝 0) := by
  have hc : Tendsto (fun s : ℝ ↦ c * s) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun s : ℝ ↦ s) (𝓝 0) (𝓝 0)).const_mul c).mono_left
      nhdsWithin_le_nhds
  exact hc.congr' (eventually_of_mem self_mem_nhdsWithin fun s (hs : 0 < s) ↦ by
    dsimp; field_simp [hs.ne'])

private lemma integrable_posPart_sq_update {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} [∀ j, MeasurableSpace (α j)] (i : ι)
    (ν : Measure (α i)) [IsProbabilityMeasure ν]
    {f : (∀ j, α j) → ℝ} {M : ℝ} (hf : Measurable f) (hM : ∀ z, |f z| ≤ M) (x : ∀ j, α j) :
    Integrable (fun y : α i ↦ (max (f x - f (Function.update x i y)) 0) ^ 2) ν ∧
      ∫ y : α i, (max (f x - f (Function.update x i y)) 0) ^ 2 ∂ν ≤ (2 * M) ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  have hpt : ∀ y : α i, (max (f x - f (Function.update x i y)) 0) ^ 2 ≤ (2 * M) ^ 2 := fun y ↦
    pow_le_pow_left₀ (le_max_right _ _) (max_le
      (by linarith [(le_abs_self _).trans (hM x),
        (neg_le_abs _).trans (hM (Function.update x i y))])
      (by positivity)) 2
  have hint : Integrable (fun y : α i ↦ (max (f x - f (Function.update x i y)) 0) ^ 2) ν :=
    Integrable.of_bound
      (((measurable_const.sub (hf.comp (measurable_update x))).max
        measurable_const).pow_const 2).aestronglyMeasurable
      ((2 * M) ^ 2) (ae_of_all _ fun y ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt y)
  exact ⟨hint, by simpa using integral_mono hint (integrable_const _) hpt⟩

private lemma bennettPhi_neg_le_half_sq {u : ℝ} (hu : 0 ≤ u) :
    bennettPhi (-u) ≤ u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - bennettPhi (-t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (bennettPhi (-t)) t := fun t ↦ by
    have hfun : (fun x : ℝ ↦ bennettPhi (-x)) = fun x ↦ Real.exp (-x) - 1 + x :=
      funext fun x ↦ by rw [bennettPhi_def]; ring
    have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-x) - 1 + x) (-Real.exp (-t) + 1) t :=
      (((hasDerivAt_id t).neg.exp.sub_const 1).add (hasDerivAt_id t)).congr_deriv (by simp)
    exact (((hasDerivAt_pow 2 t).div_const 2).sub (hfun ▸ hd)).congr_deriv
      (by rw [bennettPhi_def]; ring)
  have hg_mono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by rw [(hg_deriv t).deriv]; exact bennettPhi_nonneg (-t))
  have h0 : g 0 ≤ g u := hg_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hu hu
  dsimp only [g] at h0; norm_num at h0; linarith

private lemma add_mul_bennettPhi_le_exp_sub_one_div {a s : ℝ} (ha : 1 ≤ a) (hs : 0 ≤ s) :
    s + a * bennettPhi s ≤ (Real.exp (a * s) - 1) / a := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  let δ : ℝ → ℝ := fun t ↦ (Real.exp (a * t) - 1) / a - t - a * bennettPhi t
  let δ' : ℝ → ℝ := fun t ↦ Real.exp (a * t) - 1 - a * (Real.exp t - 1)
  have hδ_deriv : ∀ t : ℝ, HasDerivAt δ (δ' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (Real.exp (a * x) - 1) / a) (Real.exp (a * t)) t :=
      ((((hasDerivAt_id t).const_mul a).exp.sub_const 1).div_const a).congr_deriv
        (by simp only [id_eq, mul_one]; field_simp [ha_pos.ne'])
    have h2 : HasDerivAt (fun x : ℝ ↦ a * bennettPhi x) (a * (Real.exp t - 1)) t := by
      rw [show bennettPhi = fun x ↦ Real.exp x - 1 - x from funext bennettPhi_def]
      exact (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)).const_mul a
    exact (h1.sub (hasDerivAt_id t)).sub h2
  have hδ'_deriv : ∀ t : ℝ, HasDerivAt δ' (a * (Real.exp (a * t) - Real.exp t)) t := fun t ↦
    (((((hasDerivAt_id t).const_mul a).exp).sub_const 1).sub
      (((Real.hasDerivAt_exp t).sub_const 1).const_mul a)).congr_deriv
      (by simp only [id_eq, mul_one]; ring)
  have hδ'_nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ δ' t := fun t ht ↦ by
    have hmono : MonotoneOn δ' (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hδ'_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hδ'_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hδ'_deriv x).deriv]
        exact mul_nonneg ha_pos.le
          (sub_nonneg.mpr (Real.exp_le_exp.mpr (le_mul_of_one_le_left (interior_subset hx) ha))))
    have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    have hδ'0 : δ' 0 = 0 := by simp [δ']
    linarith
  have hδ_mono : MonotoneOn δ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hδ_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hδ_deriv x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hδ_deriv x).deriv]; exact hδ'_nonneg x (interior_subset hx))
  have h0 := hδ_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hs hs
  have hδ0 : δ 0 = 0 := by simp [δ]
  dsimp only [δ] at h0; linarith

/-! ### 1. Boucheron--Lugosi--Massart `V_+` / `V_-` Exponential Inequalities -/

section BoucheronLugosiMassart

/-- **Modified log-Sobolev inequality for `efronSteinVPlus`**: for any bounded measurable
observable `f` on a finite product probability space and any `lam ≥ 0`,
`Ent_P(exp (lam * f)) ≤ lam ^ 2 * ∫ exp (lam * f x) * efronSteinVPlus μ f x dP(x)`. -/
theorem funcEntropy_exp_le_integral_vPlus {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {M lam : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M) (hlam : 0 ≤ lam) :
    funcEntropy (Measure.pi μ) (fun x ↦ Real.exp (lam * f x)) ≤
      lam ^ 2 * ∫ x, Real.exp (lam * f x) * efronSteinVPlus μ f x ∂Measure.pi μ := by
  set P := Measure.pi μ
  obtain ⟨hE_int, hElog_int⟩ := integrable_exp_and_mul_log_of_abs_le_sb P hf hM lam
  -- Step 1: Slicewise integrability of coordinate conditional entropies and `V_+` summands.
  have hslice_int : ∀ i : ι,
      Integrable (fun x ↦ funcEntropy (μ i)
        (fun y ↦ Real.exp (lam * f (Function.update x i y)))) P := fun i ↦ by
    simp only [funcEntropy_eq_measure_entropy]
    exact Measure.integrable_entropy_update_pi μ (fun _ ↦ (Real.exp_pos _).le) hE_int hElog_int i
  let hterm : ι → (∀ j, α j) → ℝ := fun i x ↦
    Real.exp (lam * f x) * ∫ y', (max (f x - f (Function.update x i y')) 0) ^ 2 ∂μ i
  have hterm_int : ∀ i : ι, Integrable (hterm i) P := fun i ↦ by
    have hmp := TauCeti.measurePreserving_update_prod_pi μ i
    have hinner_meas : Measurable (fun x : ∀ j, α j ↦
        ∫ y', (max (f x - f (Function.update x i y')) 0) ^ 2 ∂μ i) :=
      ((((hf.comp measurable_fst).sub (hf.comp hmp.measurable)).max
        measurable_const).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
    refine Integrable.of_bound
      (((hf.const_mul lam).exp.mul hinner_meas).aestronglyMeasurable)
      (Real.exp (lam * M) * (2 * M) ^ 2) (ae_of_all _ fun x ↦ ?_)
    have hinner_nn : 0 ≤ ∫ y', (max (f x - f (Function.update x i y')) 0) ^ 2 ∂μ i :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hinner_nn)]
    exact mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM x)) hlam))
      (integrable_posPart_sq_update i (μ i) hf hM x).2 hinner_nn (Real.exp_nonneg _)
  have hterm_upd_int : ∀ i : ι,
      Integrable (fun x ↦ lam ^ 2 * ∫ y, hterm i (Function.update x i y) ∂μ i) P := fun i ↦
    ((TauCeti.measurePreserving_update_prod_pi μ i).integrable_comp_of_integrable
      (hterm_int i)).integral_prod_left.const_mul (lam ^ 2)
  -- Step 2: Tensorize functional entropy, apply the 1D symmetric MLSI, and re-assemble `V_+`.
  calc funcEntropy P (fun x ↦ Real.exp (lam * f x))
      ≤ ∑ i : ι, ∫ x, funcEntropy (μ i)
          (fun y ↦ Real.exp (lam * f (Function.update x i y))) ∂P :=
        funcEntropy_exp_tensorization_le μ hf hM lam
    _ ≤ ∑ i : ι, ∫ x, lam ^ 2 * ∫ y, hterm i (Function.update x i y) ∂μ i ∂P :=
        Finset.sum_le_sum fun i _ ↦ integral_mono (hslice_int i) (hterm_upd_int i) fun x ↦ by
          rw [funcEntropy_eq_measure_entropy]
          exact (entropy_exp_le_sq_posPart_sub (μ := μ i) (hf.comp (measurable_update x))
            (fun y ↦ hM (Function.update x i y)) hlam).trans_eq (by
              congr 1; refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
              simp only [hterm, Function.comp_apply, Function.update_idem])
    _ = ∑ i : ι, lam ^ 2 * ∫ x, hterm i x ∂P :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_const_mul, TauCeti.integral_integral_update_pi μ i (hterm_int i)]
    _ = lam ^ 2 * ∫ x, Real.exp (lam * f x) * efronSteinVPlus μ f x ∂P := by
        rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
        congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [hterm, efronSteinVPlus_apply, Finset.mul_sum]

/-- **Boucheron--Lugosi--Massart upper exponential Efron--Stein inequality**: for any bounded
measurable observable `f` on a finite product probability space, `θ > 0`, and `0 ≤ lam` with
`lam * θ < 1`,
`log (∫ exp (lam * (f - E[f])) dP) ≤ (lam * θ / (1 - lam * θ)) * log (∫ exp ((lam / θ) * V_+) dP)`.
-/
theorem boucheron_lugosi_massart_exponential_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {M θ lam : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (hθ : 0 < θ) (hlam : 0 ≤ lam) (hlt : lam * θ < 1) :
    Real.log (∫ x, Real.exp (lam * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ) ≤
      (lam * θ / (1 - lam * θ)) *
        Real.log (∫ x, Real.exp ((lam / θ) * efronSteinVPlus μ f x) ∂Measure.pi μ) := by
  set P := Measure.pi μ
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · simp
  -- Step 1: Establish uniform bounds and exponential integrability for `V_+`.
  set V : (∀ i, α i) → ℝ := efronSteinVPlus μ f
  have hV_meas : Measurable V := measurable_efronSteinVPlus μ hf
  set MV : ℝ := (Fintype.card ι : ℝ) * (2 * M) ^ 2
  have hV_bdd : ∀ x, |V x| ≤ MV := fun x ↦ by
    rw [abs_of_nonneg (efronSteinVPlus_nonneg μ f x), efronSteinVPlus_apply]
    exact (Finset.sum_le_sum fun i _ ↦
      (integrable_posPart_sq_update i (μ i) hf hM x).2).trans (by simp [MV])
  have hV_exp_int : ∀ s : ℝ, Integrable (fun x ↦ Real.exp ((s / θ) * V x)) P := fun s ↦
    (integrable_exp_and_mul_log_of_abs_le_sb P hV_meas hV_bdd (s / θ)).1
  -- Step 2: Interpolate `log ∫ exp ((s / θ) * V_+) dP` on `(0, lam]` via Jensen's inequality.
  set K : ℝ := Real.log (∫ x, Real.exp ((lam / θ) * V x) ∂P)
  have hK_le : ∀ s : ℝ, 0 < s → s ≤ lam →
      Real.log (∫ x, Real.exp ((s / θ) * V x) ∂P) ≤ (s / lam) * K := fun s hs hslam ↦ by
    set p : ℝ := lam / s
    have hp1 : 1 ≤ p := (one_le_div hs).mpr hslam
    have hp_eq : ∀ x, ((s / θ) * V x) * p = (lam / θ) * V x := fun x ↦ by
      dsimp only [p]; field_simp [hs.ne', hθ.ne']
    have hjensen : (∫ x, Real.exp ((s / θ) * V x) ∂P) ^ p ≤
        ∫ x, Real.exp ((lam / θ) * V x) ∂P := by
      have hconv := (convexOn_rpow hp1).map_integral_le
        (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).continuousOn isClosed_Ici
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) (hV_exp_int s)
        ((hV_exp_int lam).congr (ae_of_all _ fun x ↦ by
          simp only [Function.comp_apply, ← Real.exp_mul, hp_eq x]))
      simpa only [Function.comp_apply,
        show (fun x ↦ (Real.exp ((s / θ) * V x)) ^ p) = fun x ↦ Real.exp ((lam / θ) * V x) from
          funext fun x ↦ by rw [← Real.exp_mul, hp_eq x]] using hconv
    have hpos_s : 0 < ∫ x, Real.exp ((s / θ) * V x) ∂P := integral_exp_pos (hV_exp_int s)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hpos_s p) hjensen
    rw [Real.log_rpow hpos_s] at hlog
    have h1 := mul_le_mul_of_nonneg_left hlog (div_nonneg hs.le hlam_pos.le)
    rwa [← mul_assoc, show (s / lam) * p = 1 from by
      dsimp only [p]; field_simp [hs.ne', hlam_pos.ne'], one_mul] at h1
  -- Step 3: Combine Donsker--Varadhan duality with `funcEntropy_exp_le_integral_vPlus`.
  set C_const : ℝ := θ * K / (lam * (1 - lam * θ))
  have h1lt : 0 < 1 - lam * θ := sub_pos.mpr hlt
  have hLSI_s : ∀ s : ℝ, 0 < s → s ≤ lam →
      funcEntropy P (fun x ↦ Real.exp (s * f x)) ≤
        (C_const * s ^ 2) * ∫ x, Real.exp (s * f x) ∂P := fun s hs hslam ↦ by
    obtain ⟨hE_int, hElog_int⟩ := integrable_exp_and_mul_log_of_abs_le_sb P hf hM s
    have hEV_int : Integrable (fun x ↦ Real.exp (s * f x) * ((s / θ) * V x)) P :=
      hE_int.mul_bdd (hV_meas.const_mul (s / θ)).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hs.le hθ.le)]
        exact mul_le_mul_of_nonneg_left (hV_bdd x) (div_nonneg hs.le hθ.le))
    have hdv := Measure.integral_mul_sub_mul_log_integral_exp_le_entropy
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hE_int hElog_int hEV_int (hV_exp_int s)
    rw [show ∫ x, Real.exp (s * f x) * ((s / θ) * V x) ∂P =
        (s / θ) * ∫ x, Real.exp (s * f x) * V x ∂P from by
      rw [← integral_const_mul]; congr 1; ext x; ring] at hdv
    have hvplus := funcEntropy_exp_le_integral_vPlus μ hf hM hs.le
    have hmul_dv := mul_le_mul_of_nonneg_left hdv (mul_nonneg hs.le hθ.le)
    have hsθ_eq : s * θ * ((s / θ) * ∫ x, Real.exp (s * f x) * V x ∂P) =
        s ^ 2 * ∫ x, Real.exp (s * f x) * V x ∂P := by field_simp [hθ.ne']
    have hent_nn : 0 ≤ funcEntropy P (fun x ↦ Real.exp (s * f x)) :=
      funcEntropy_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hE_int hElog_int
    have hE_nn : 0 ≤ ∫ x, Real.exp (s * f x) ∂P := integral_nonneg fun _ ↦ Real.exp_nonneg _
    have hstep1 : (1 - s * θ) * funcEntropy P (fun x ↦ Real.exp (s * f x)) ≤
        s * θ * ((∫ x, Real.exp (s * f x) ∂P) *
          Real.log (∫ x, Real.exp ((s / θ) * V x) ∂P)) := by
      rw [funcEntropy_eq_measure_entropy] at hvplus ⊢; nlinarith [hsθ_eq, hmul_dv, hvplus]
    have hstep2 : (1 - lam * θ) * funcEntropy P (fun x ↦ Real.exp (s * f x)) ≤
        (1 - s * θ) * funcEntropy P (fun x ↦ Real.exp (s * f x)) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hent_nn
    have hstep3 : s * θ * ((∫ x, Real.exp (s * f x) ∂P) *
          Real.log (∫ x, Real.exp ((s / θ) * V x) ∂P)) ≤
        s * θ * ((∫ x, Real.exp (s * f x) ∂P) * ((s / lam) * K)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK_le s hs hslam) hE_nn)
        (mul_nonneg hs.le hθ.le)
    refine ((le_div_iff₀' h1lt).mpr ((hstep2.trans hstep1).trans hstep3)).trans_eq ?_
    dsimp only [C_const]; field_simp [hlam_pos.ne', h1lt.ne']
  -- Step 4: Integrate the quadratic modified log-Sobolev inequality via Herbst's lemma.
  have hlog := herbst_log_mgf_le_of_entropy_le
    (fun s ↦ (integrable_exp_and_mul_log_of_abs_le_sb P hf hM s).1) hlam_pos
    (ψ := fun s ↦ C_const * s ^ 2) (ψ' := fun s ↦ 2 * C_const * s)
    (fun s _ ↦ by simpa [mul_assoc, mul_left_comm] using (hasDerivAt_pow 2 s).const_mul C_const)
    (tendsto_const_mul_sq_div_self_sb C_const)
    (fun s hs ↦ (hLSI_s s hs.1 hs.2.le).trans_eq (by congr 1; ring))
  refine hlog.trans_eq ?_; dsimp only [C_const]; field_simp [hlam_pos.ne', h1lt.ne']

/-- **Boucheron--Lugosi--Massart lower exponential Efron--Stein inequality**: for any bounded
measurable observable `f` on a finite product probability space, `θ > 0`, and `0 ≤ lam` with
`lam * θ < 1`,
`log (∫ exp (-lam * (f - E[f])) dP) ≤ (lam * θ / (1 - lam * θ)) * log (∫ exp ((lam / θ) * V_-) dP)`.
-/
theorem boucheron_lugosi_massart_exponential_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {M θ lam : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (hθ : 0 < θ) (hlam : 0 ≤ lam) (hlt : lam * θ < 1) :
    Real.log (∫ x, Real.exp (-lam * (f x - ∫ y, f y ∂Measure.pi μ)) ∂Measure.pi μ) ≤
      (lam * θ / (1 - lam * θ)) *
        Real.log (∫ x, Real.exp ((lam / θ) * efronSteinVMinus μ f x) ∂Measure.pi μ) := by
  have hup := boucheron_lugosi_massart_exponential_upper μ (f := fun x ↦ -f x) hf.neg
    (fun x ↦ by simpa using hM x) hθ hlam hlt
  rw [efronSteinVMinus_eq_vPlus_neg]
  refine (le_of_eq ?_).trans hup
  congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  rw [integral_neg, Real.exp_eq_exp]; ring

/-- **Upper sub-Gaussian tail under bounded `V_+`**: if `efronSteinVPlus μ f x ≤ v` everywhere
(`v ≥ 0`), then for every `t ≥ 0`,
`(Measure.pi μ).real {x | t ≤ f x - E[f]} ≤ exp (-t ^ 2 / (4 * v))`. -/
theorem boucheron_lugosi_massart_upper_tail_of_vPlus_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {M v t : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (hv : 0 ≤ v) (hV : ∀ x, efronSteinVPlus μ f x ≤ v) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤ Real.exp (-t ^ 2 / (4 * v)) := by
  set P := Measure.pi μ
  set μf : ℝ := ∫ y, f y ∂P
  have hE_all : ∀ s : ℝ, Integrable (fun x ↦ Real.exp (s * f x)) P := fun s ↦
    (integrable_exp_and_mul_log_of_abs_le_sb P hf hM s).1
  -- Step 1: Deduce a quadratic modified log-Sobolev inequality with variance proxy `2 * v`.
  have hlsi : ∀ s : ℝ, 0 < s →
      funcEntropy P (fun x ↦ Real.exp (s * f x)) ≤
        ((2 * v) * s ^ 2 / 2) * ∫ x, Real.exp (s * f x) ∂P := fun s hs ↦ by
    have hV_int : Integrable (fun x ↦ Real.exp (s * f x) * efronSteinVPlus μ f x) P :=
      ((hE_all s).const_mul v).mono'
        (((hf.const_mul s).exp.mul (measurable_efronSteinVPlus μ hf)).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (efronSteinVPlus_nonneg μ f x)),
            mul_comm v]
          exact mul_le_mul_of_nonneg_left (hV x) (Real.exp_nonneg _))
    have h2 : ∫ x, Real.exp (s * f x) * efronSteinVPlus μ f x ∂P ≤
        v * ∫ x, Real.exp (s * f x) ∂P := by
      rw [← integral_const_mul]
      exact integral_mono hV_int ((hE_all s).const_mul v) fun x ↦ by
        rw [mul_comm v]; exact mul_le_mul_of_nonneg_left (hV x) (Real.exp_nonneg _)
    calc funcEntropy P (fun x ↦ Real.exp (s * f x))
        ≤ s ^ 2 * ∫ x, Real.exp (s * f x) * efronSteinVPlus μ f x ∂P :=
          funcEntropy_exp_le_integral_vPlus μ hf hM hs.le
      _ ≤ s ^ 2 * (v * ∫ x, Real.exp (s * f x) ∂P) := mul_le_mul_of_nonneg_left h2 (sq_nonneg s)
      _ = ((2 * v) * s ^ 2 / 2) * ∫ x, Real.exp (s * f x) ∂P := by ring
  -- Step 2: Optimize the Chernoff bound at `lam = t / (2 * v)` when `v > 0`.
  rcases hv.eq_or_lt with rfl | hv_pos
  · simp only [mul_zero, div_zero, Real.exp_zero]; exact measureReal_le_one
  · set lam : ℝ := t / (2 * v)
    have hlam : 0 ≤ lam := div_nonneg ht (by positivity)
    have hshift_int : Integrable (fun x ↦ Real.exp (lam * (f x - μf))) P :=
      integrable_exp_mul_of_mem_Icc (a := -M - μf) (b := M - μf)
        (hf.sub measurable_const).aemeasurable
        (ae_of_all _ fun x ↦
          ⟨by linarith [(abs_le.mp (hM x)).1], by linarith [(abs_le.mp (hM x)).2]⟩)
    have hch := measure_ge_le_exp_mul_mgf (μ := P) (X := fun x ↦ f x - μf) t hlam hshift_int
    refine hch.trans ((mul_le_mul_of_nonneg_left
      (herbst_mgf_le_of_modifiedLSI_oneSided hf hE_all (by positivity) hlsi hlam)
      (Real.exp_nonneg _)).trans_eq ?_)
    rw [← Real.exp_add]; congr 1; dsimp only [lam]; field_simp [hv_pos.ne']; ring

/-- **Lower sub-Gaussian tail under bounded `V_-`**: if `efronSteinVMinus μ f x ≤ v` everywhere
(`v ≥ 0`), then for every `t ≥ 0`,
`(Measure.pi μ).real {x | f x - E[f] ≤ -t} ≤ exp (-t ^ 2 / (4 * v))`. -/
theorem boucheron_lugosi_massart_lower_tail_of_vMinus_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {M v t : ℝ} (hf : Measurable f) (hM : ∀ x, |f x| ≤ M)
    (hv : 0 ≤ v) (hV : ∀ x, efronSteinVMinus μ f x ≤ v) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -t} ≤
      Real.exp (-t ^ 2 / (4 * v)) := by
  have hup := boucheron_lugosi_massart_upper_tail_of_vPlus_le μ (f := fun x ↦ -f x) hf.neg
    (fun x ↦ by simpa using hM x) hv
    (fun x ↦ by simpa only [← efronSteinVMinus_eq_vPlus_neg] using hV x) ht
  rwa [show {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -t} =
      {x | t ≤ -f x - ∫ y, -f y ∂Measure.pi μ} from by
    ext x; simp only [Set.mem_ofPred_eq, integral_neg]; constructor <;> intro h <;> linarith]

end BoucheronLugosiMassart

/-! ### 2. `(a, b)`-Self-Bounding Functions — Sharp Upper & Lower Bernstein-Type Tails -/

section SelfBounding

/-- A nonnegative function `f` on a finite product space is **`(a, b)`-self-bounding** with
leave-one-out approximations `Z_loo` if each `Z_loo i` does not depend on coordinate `i`,
`0 ≤ f x - Z_loo i x ≤ 1`, and `∑ i, (f x - Z_loo i x) ≤ a * f x + b`. -/
def IsSelfBounding {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (f : (∀ i, α i) → ℝ) (Z_loo : ι → (∀ i, α i) → ℝ) (a b : ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧
  (∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x) ∧
  (∀ i x, 0 ≤ f x - Z_loo i x ∧ f x - Z_loo i x ≤ 1) ∧
  (∀ x, ∑ i : ι, (f x - Z_loo i x) ≤ a * f x + b)

/-- Characterization of `IsSelfBounding`. -/
theorem isSelfBounding_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (f : (∀ i, α i) → ℝ) (Z_loo : ι → (∀ i, α i) → ℝ) (a b : ℝ) :
    IsSelfBounding f Z_loo a b ↔
      (∀ x, 0 ≤ f x) ∧
      (∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x) ∧
      (∀ i x, 0 ≤ f x - Z_loo i x ∧ f x - Z_loo i x ≤ 1) ∧
      (∀ x, ∑ i : ι, (f x - Z_loo i x) ≤ a * f x + b) :=
  Iff.rfl

namespace IsSelfBounding

/-- Introduction rule for `IsSelfBounding`. -/
theorem intro {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {a b : ℝ}
    (hf_nn : ∀ x, 0 ≤ f x)
    (hupd : ∀ i x y, Z_loo i (Function.update x i y) = Z_loo i x)
    (hdiff : ∀ i x, 0 ≤ f x - Z_loo i x ∧ f x - Z_loo i x ≤ 1)
    (hsum : ∀ x, ∑ i : ι, (f x - Z_loo i x) ≤ a * f x + b) :
    IsSelfBounding f Z_loo a b :=
  ⟨hf_nn, hupd, hdiff, hsum⟩

/-- Every `(a, b)`-self-bounding function is pointwise nonnegative. -/
theorem nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {a b : ℝ}
    (hsb : IsSelfBounding f Z_loo a b) (x : ∀ i, α i) : 0 ≤ f x :=
  hsb.1 x

/-- Each leave-one-out approximation `Z_loo i` is invariant under resampling coordinate `i`. -/
theorem update_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {a b : ℝ}
    (hsb : IsSelfBounding f Z_loo a b) (i : ι) (x : ∀ j, α j) (y : α i) :
    Z_loo i (Function.update x i y) = Z_loo i x :=
  hsb.2.1 i x y

/-- The leave-one-out increment `f x - Z_loo i x` is everywhere nonnegative. -/
theorem sub_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {a b : ℝ}
    (hsb : IsSelfBounding f Z_loo a b) (i : ι) (x : ∀ j, α j) :
    0 ≤ f x - Z_loo i x :=
  (hsb.2.2.1 i x).1

/-- The leave-one-out increment `f x - Z_loo i x` is bounded above by `1`. -/
theorem sub_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {a b : ℝ}
    (hsb : IsSelfBounding f Z_loo a b) (i : ι) (x : ∀ j, α j) :
    f x - Z_loo i x ≤ 1 :=
  (hsb.2.2.1 i x).2

/-- The total leave-one-out increment sum is bounded above by `a * f x + b`. -/
theorem sum_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {a b : ℝ}
    (hsb : IsSelfBounding f Z_loo a b) (x : ∀ i, α i) :
    ∑ i : ι, (f x - Z_loo i x) ≤ a * f x + b :=
  hsb.2.2.2 x

/-- The affine self-bounding upper envelope `a * f x + b` is pointwise nonnegative. -/
theorem zero_le_mul_add {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {a b : ℝ}
    (hsb : IsSelfBounding f Z_loo a b) (x : ∀ i, α i) :
    0 ≤ a * f x + b :=
  (Finset.sum_nonneg fun i _ ↦ hsb.sub_nonneg i x).trans (hsb.sum_sub_le x)

/-- Monotonicity of `IsSelfBounding` in the offset parameter `b`. -/
theorem mono_right {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {a b b' : ℝ}
    (hsb : IsSelfBounding f Z_loo a b) (hb : b ≤ b') :
    IsSelfBounding f Z_loo a b' :=
  intro hsb.nonneg hsb.update_eq (fun i x ↦ ⟨hsb.sub_nonneg i x, hsb.sub_le_one i x⟩)
    fun x ↦ (hsb.sum_sub_le x).trans (by linarith)

/-- Monotonicity of `IsSelfBounding` in both parameters `(a, b)`. -/
theorem mono {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {a b a' b' : ℝ}
    (hsb : IsSelfBounding f Z_loo a b) (ha : a ≤ a') (hb : b ≤ b') :
    IsSelfBounding f Z_loo a' b' :=
  intro hsb.nonneg hsb.update_eq (fun i x ↦ ⟨hsb.sub_nonneg i x, hsb.sub_le_one i x⟩)
    fun x ↦ (hsb.sum_sub_le x).trans
      (add_le_add (mul_le_mul_of_nonneg_right ha (hsb.nonneg x)) hb)

/-- Shifting a nonnegative `(a, b)`-self-bounding pair with `0 ≤ a` by a nonnegative constant
`c ≥ 0` preserves `IsSelfBounding`. -/
theorem add_const {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    {f : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {a b : ℝ}
    (hsb : IsSelfBounding f Z_loo a b) {c : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) :
    IsSelfBounding (fun x ↦ f x + c) (fun i x ↦ Z_loo i x + c) a b :=
  intro (fun x ↦ add_nonneg (hsb.nonneg x) hc)
    (fun i x y ↦ by rw [hsb.update_eq])
    (fun i x ↦ by
      simp_rw [add_sub_add_right_eq_sub]
      exact ⟨hsb.sub_nonneg i x, hsb.sub_le_one i x⟩)
    fun x ↦ by
      simp_rw [add_sub_add_right_eq_sub]
      exact (hsb.sum_sub_le x).trans (by nlinarith)

end IsSelfBounding

/-- Any nonnegative constant function is `(a, b)`-self-bounding with constant leave-one-out
approximations whenever `0 ≤ a` and `0 ≤ b`. -/
theorem isSelfBounding_const {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (c : ℝ) (hc : 0 ≤ c) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsSelfBounding (fun _ : ∀ i, α i ↦ c) (fun _ _ ↦ c) a b :=
  IsSelfBounding.intro (fun _ ↦ hc) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ ⟨by simp, by simp⟩)
    fun _ ↦ by simp only [sub_self, Finset.sum_const_zero]; positivity

private lemma funcEntropy_exp_le_selfBounding_slice {β : Type*} [MeasurableSpace β]
    (ν : Measure β) [IsProbabilityMeasure ν] {g : β → ℝ} {M c lam : ℝ}
    (hg : Measurable g) (hM : ∀ y, |g y| ≤ M) (hlam : 0 ≤ lam)
    (hdiff : ∀ y, 0 ≤ g y - c ∧ g y - c ≤ 1) :
    funcEntropy ν (fun y ↦ Real.exp (lam * g y)) ≤
      (lam ^ 2 / 2) * ∫ y, Real.exp (lam * g y) * (g y - c) ∂ν := by
  have h1 := funcEntropy_exp_le_bennettPhi_const (ν := ν) hg hM lam c
  rw [← integral_const_mul]
  have hbp_meas : Measurable (fun y ↦ bennettPhi (-lam * (g y - c))) := by
    simp_rw [bennettPhi_def]; fun_prop
  have hbp : ∀ y, bennettPhi (-lam * (g y - c)) ≤ (lam ^ 2 / 2) * (g y - c) := fun y ↦ by
    rw [show -lam * (g y - c) = -(lam * (g y - c)) by ring]
    refine (bennettPhi_neg_le_half_sq (mul_nonneg hlam (hdiff y).1)).trans ?_
    have hsq : (g y - c) ^ 2 ≤ g y - c := by nlinarith [(hdiff y).1, (hdiff y).2]
    nlinarith [sq_nonneg lam]
  have hleft_int : Integrable (fun y ↦ Real.exp (lam * g y) *
      bennettPhi (-lam * (g y - c))) ν :=
    Integrable.of_bound ((hg.const_mul lam).exp.mul hbp_meas).aestronglyMeasurable
      (Real.exp (lam * M) * (lam ^ 2 / 2)) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (bennettPhi_nonneg _))]
        exact mul_le_mul
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM y)) hlam))
          ((hbp y).trans (by nlinarith [(hdiff y).2, sq_nonneg lam]))
          (bennettPhi_nonneg _) (Real.exp_nonneg _))
  have hright_int : Integrable (fun y ↦ (lam ^ 2 / 2) *
      (Real.exp (lam * g y) * (g y - c))) ν :=
    Integrable.of_bound
      ((measurable_const.mul ((hg.const_mul lam).exp.mul
        (hg.sub measurable_const))).aestronglyMeasurable)
      ((lam ^ 2 / 2) * Real.exp (lam * M)) (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
          (mul_nonneg (Real.exp_nonneg _) (hdiff y).1))]
        exact mul_le_mul_of_nonneg_left ((mul_le_mul
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hM y)) hlam))
          (hdiff y).2 (hdiff y).1 (Real.exp_nonneg _)).trans_eq (mul_one _)) (by positivity))
  refine h1.trans (integral_mono hleft_int hright_int fun y ↦
    (mul_le_mul_of_nonneg_left (hbp y) (Real.exp_nonneg _)).trans_eq (by ring))

/-- **Upper modified log-Sobolev inequality for `(a, b)`-self-bounding functions**: for bounded
measurable `f` with `IsSelfBounding f Z_loo a b`, measurable `Z_loo i`, and `lam ≥ 0`,
`Ent_P(exp (lam * f)) ≤ (lam ^ 2 / 2) * ∫ exp (lam * f x) * (a * f x + b) dP(x)`. -/
theorem selfBounding_upper_modifiedLSI {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a b lam : ℝ}
    (hf : Measurable f) (hM : ∀ x, f x ≤ M)
    (hsb : IsSelfBounding f Z_loo a b) (hloo : ∀ i, Measurable (Z_loo i)) (hlam : 0 ≤ lam) :
    funcEntropy (Measure.pi μ) (fun x ↦ Real.exp (lam * f x)) ≤
      (lam ^ 2 / 2) * ∫ x, Real.exp (lam * f x) * (a * f x + b) ∂Measure.pi μ := by
  set P := Measure.pi μ
  have hM_abs : ∀ x, |f x| ≤ M := fun x ↦ by rw [abs_of_nonneg (hsb.nonneg x)]; exact hM x
  obtain ⟨hE_int, hElog_int⟩ := integrable_exp_and_mul_log_of_abs_le_sb P hf hM_abs lam
  -- Step 1: Establish integrability of slice entropies, leave-one-out terms, and `a * f + b`.
  have hslice_int : ∀ i : ι, Integrable (fun x ↦ funcEntropy (μ i)
      (fun y ↦ Real.exp (lam * f (Function.update x i y)))) P := fun i ↦ by
    simp only [funcEntropy_eq_measure_entropy]
    exact Measure.integrable_entropy_update_pi μ (fun _ ↦ (Real.exp_pos _).le) hE_int hElog_int i
  have hterm_int : ∀ i : ι, Integrable (fun x ↦ Real.exp (lam * f x) * (f x - Z_loo i x)) P :=
    fun i ↦ Integrable.of_bound
      (((hf.const_mul lam).exp.mul (hf.sub (hloo i))).aestronglyMeasurable)
      (Real.exp (lam * M)) (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hsb.sub_nonneg i x))]
        exact (mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM x) hlam))
          (hsb.sub_le_one i x) (hsb.sub_nonneg i x) (Real.exp_nonneg _)).trans_eq (mul_one _))
  have hterm_upd_int : ∀ i : ι, Integrable (fun x ↦ (lam ^ 2 / 2) *
      ∫ y, Real.exp (lam * f (Function.update x i y)) *
        (f (Function.update x i y) - Z_loo i (Function.update x i y)) ∂μ i) P := fun i ↦
    ((TauCeti.measurePreserving_update_prod_pi μ i).integrable_comp_of_integrable
      (hterm_int i)).integral_prod_left.const_mul _
  have hrhs_int : Integrable (fun x ↦ Real.exp (lam * f x) * (a * f x + b)) P :=
    Integrable.of_bound
      (((hf.const_mul lam).exp.mul ((hf.const_mul a).add measurable_const)).aestronglyMeasurable)
      (Real.exp (lam * M) * (|a| * M + |b|)) (ae_of_all _ fun x ↦ by
        have hnn : 0 ≤ a * f x + b := hsb.zero_le_mul_add x
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hnn)]
        have ha_le : a * f x ≤ |a| * M := (le_abs_self _).trans (by
          rw [abs_mul, abs_of_nonneg (hsb.nonneg x)]
          exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _))
        exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM x) hlam))
          (by linarith [le_abs_self b]) hnn (Real.exp_nonneg _))
  -- Step 2: Tensorize, apply the one-coordinate slice bound, resample, and sum over `i`.
  calc funcEntropy P (fun x ↦ Real.exp (lam * f x))
      ≤ ∑ i : ι, ∫ x, funcEntropy (μ i) (fun y ↦ Real.exp (lam * f (Function.update x i y))) ∂P :=
        funcEntropy_exp_tensorization_le μ hf hM_abs lam
    _ ≤ ∑ i : ι, ∫ x, (lam ^ 2 / 2) * ∫ y, Real.exp (lam * f (Function.update x i y)) *
          (f (Function.update x i y) - Z_loo i (Function.update x i y)) ∂μ i ∂P :=
        Finset.sum_le_sum fun i _ ↦ integral_mono (hslice_int i) (hterm_upd_int i) fun x ↦
          (funcEntropy_exp_le_selfBounding_slice (μ i) (c := Z_loo i x)
            (hf.comp (measurable_update x))
            (fun y ↦ hM_abs (Function.update x i y)) hlam
            (fun y ↦ by
              rw [← hsb.update_eq i x y]
              exact ⟨hsb.sub_nonneg i (Function.update x i y),
                hsb.sub_le_one i (Function.update x i y)⟩)).trans_eq
            (by congr 2; ext y; simp only [Function.comp_apply]; rw [hsb.update_eq i x y])
    _ = ∑ i : ι, (lam ^ 2 / 2) * ∫ x, Real.exp (lam * f x) * (f x - Z_loo i x) ∂P :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_const_mul, TauCeti.integral_integral_update_pi μ i (hterm_int i)]
    _ = (lam ^ 2 / 2) * ∫ x, ∑ i : ι, Real.exp (lam * f x) * (f x - Z_loo i x) ∂P := by
        rw [← Finset.mul_sum, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    _ ≤ (lam ^ 2 / 2) * ∫ x, Real.exp (lam * f x) * (a * f x + b) ∂P :=
        mul_le_mul_of_nonneg_left (integral_mono
          (integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i) hrhs_int fun x ↦ by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (hsb.sum_sub_le x) (Real.exp_nonneg _))
          (by positivity)

/-- **Upper Bernstein-type tail bound for `(a, b)`-self-bounding functions**: for `a > 0`, `b ≥ 0`,
and `t ≥ 0`,
`(Measure.pi μ).real {x | t ≤ f x - E[f]} ≤ exp (-t ^ 2 / (2 * (a * E[f] + b + (a / 2) * t)))`. -/
theorem selfBounding_upper_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a b t : ℝ}
    (hf : Measurable f) (hM : ∀ x, f x ≤ M)
    (hsb : IsSelfBounding f Z_loo a b) (hloo : ∀ i, Measurable (Z_loo i))
    (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
      Real.exp (-t ^ 2 / (2 * (a * (∫ y, f y ∂Measure.pi μ) + b + (a / 2) * t))) := by
  have hM_abs : ∀ x, |f x| ≤ M := fun x ↦ by rw [abs_of_nonneg (hsb.nonneg x)]; exact hM x
  have hmean_nn : 0 ≤ ∫ y, f y ∂Measure.pi μ := integral_nonneg hsb.nonneg
  have hv_nn : 0 ≤ a * (∫ y, f y ∂Measure.pi μ) + b := by positivity
  have hsg := herbst_subGamma_of_linear_modifiedLSI (P := Measure.pi μ) hf hM_abs ha hv_nn
    (fun s hs _ ↦ selfBounding_upper_modifiedLSI μ hf hM hsb hloo hs.le)
  simpa [Real.coe_toNNReal _ hv_nn, Real.coe_toNNReal _ (half_pos ha).le] using
    hsg.measureReal_ge_le ht

private lemma log_integral_exp_neg_le_of_selfBounding_one_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ} {M a : ℝ}
    (hW : Measurable W) (hW_nn : ∀ ω, 0 ≤ W ω) (hW_le : ∀ ω, W ω ≤ M) (ha : 1 ≤ a)
    (hent : ∀ s : ℝ, 0 < s →
      funcEntropy P (fun ω ↦ Real.exp (-s * W ω)) ≤
        bennettPhi s * ∫ ω, (a * W ω) * Real.exp (-s * W ω) ∂P)
    {s : ℝ} (hs : 0 ≤ s) :
    Real.log (∫ ω, Real.exp (-s * W ω) ∂P) ≤
      -((1 - Real.exp (-a * s)) / a) * ∫ ω, W ω ∂P := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  rcases hs.eq_or_lt with rfl | hs_pos
  · simp
  -- Step 1: Differentiate `F u = log ∫ exp (-u * W) dP` via the MGF derivative.
  have hW_abs : ∀ ω, |W ω| ≤ M := fun ω ↦ by rw [abs_of_nonneg (hW_nn ω)]; exact hW_le ω
  have hE_all : ∀ u : ℝ, Integrable (fun ω ↦ Real.exp (u * (-W ω))) P := fun u ↦
    (integrable_exp_and_mul_log_of_abs_le_sb P hW.neg (fun ω ↦ by simpa using hW_abs ω) u).1
  let φ : ℝ → ℝ := fun u ↦ ∫ ω, Real.exp (-u * W ω) ∂P
  let F : ℝ → ℝ := fun u ↦ Real.log (φ u)
  have hφ_eq : ∀ u : ℝ, φ u = mgf (fun ω ↦ -W ω) P u := fun u ↦ by
    dsimp only [φ, mgf]; congr 1; ext ω; congr 1; ring
  have hφ_pos : ∀ u : ℝ, 0 < φ u := fun u ↦ by rw [hφ_eq]; exact integral_exp_pos (hE_all u)
  have hmem : ∀ u : ℝ, u ∈ interior (integrableExpSet (fun ω ↦ -W ω) P) := fun u ↦ by
    have huniv : integrableExpSet (fun ω ↦ -W ω) P = Set.univ := by
      ext t
      simpa [integrableExpSet, mul_neg] using hE_all t
    rw [huniv, interior_univ]; trivial
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (-(∫ ω, W ω * Real.exp (-u * W ω) ∂P) / φ u) u :=
    fun u ↦ by
      have hd := (hasDerivAt_mgf (hmem u)).log (by rw [← hφ_eq]; exact (hφ_pos u).ne')
      rw [show (fun t ↦ Real.log (mgf (fun ω ↦ -W ω) P t)) = F from
        funext fun t ↦ by dsimp only [F]; rw [hφ_eq], ← hφ_eq] at hd
      rwa [show ∫ ω, (-W ω) * Real.exp (u * (-W ω)) ∂P =
          -(∫ ω, W ω * Real.exp (-u * W ω) ∂P) from by
        rw [← integral_neg]; congr 1; ext ω; ring_nf] at hd
  -- Step 2: Set `h u = F u / α u` for `α u = (1 - exp (-a * u)) / a` and prove `h' ≤ 0`.
  let α : ℝ → ℝ := fun u ↦ (1 - Real.exp (-a * u)) / a
  have hα_pos : ∀ u : ℝ, 0 < u → 0 < α u := fun u hu ↦
    div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))) ha_pos
  have hα_deriv : ∀ u : ℝ, HasDerivAt α (Real.exp (-a * u)) u := fun u ↦
    ((((hasDerivAt_id u).const_mul (-a)).exp.const_sub 1).div_const a).congr_deriv
      (by simp only [id_eq, mul_one]; field_simp [ha_pos.ne'])
  let h : ℝ → ℝ := fun u ↦ F u / α u
  have hh_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt h
      (((-(∫ ω, W ω * Real.exp (-u * W ω) ∂P) / φ u) * α u -
        F u * Real.exp (-a * u)) / α u ^ 2) u := fun u hu ↦
    (hF_deriv u).div (hα_deriv u) (hα_pos u hu).ne'
  have hh_deriv_nonpos : ∀ u ∈ Ioi (0 : ℝ), deriv h u ≤ 0 := fun u hu ↦ by
    rw [(hh_deriv u hu).deriv]
    have hent_u := hent u hu
    rw [funcEntropy_def] at hent_u
    simp_rw [show ∀ ω, Real.exp (-u * W ω) * Real.log (Real.exp (-u * W ω)) =
      (-u) * (W ω * Real.exp (-u * W ω)) from fun ω ↦ by rw [Real.log_exp]; ring,
      integral_const_mul] at hent_u
    rw [show ∫ ω, (a * W ω) * Real.exp (-u * W ω) ∂P =
        a * ∫ ω, W ω * Real.exp (-u * W ω) ∂P from by
      rw [← integral_const_mul]; congr 1; ext ω; ring] at hent_u
    set I : ℝ := ∫ ω, W ω * Real.exp (-u * W ω) ∂P
    have hI_nn : 0 ≤ I := integral_nonneg fun ω ↦ mul_nonneg (hW_nn ω) (Real.exp_nonneg _)
    have hstep1 : -(u + a * bennettPhi u) * I - φ u * F u ≤ 0 := by
      dsimp only [F, φ] at hent_u ⊢; linarith
    have hstep2 : -((Real.exp (a * u) - 1) / a) * I - φ u * F u ≤ 0 := by
      nlinarith [hI_nn, add_mul_bennettPhi_le_exp_sub_one_div ha (le_of_lt hu), hstep1]
    have hα_eq : α u = Real.exp (-a * u) * ((Real.exp (a * u) - 1) / a) := by
      dsimp only [α]
      rw [← mul_div_assoc, mul_sub, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    have hnum_eq : -(I / φ u) * α u - F u * Real.exp (-a * u) =
        (Real.exp (-a * u) * (-((Real.exp (a * u) - 1) / a) * I - φ u * F u)) / φ u := by
      rw [neg_mul, div_mul_eq_mul_div,
        (mul_div_cancel_left₀ (F u * Real.exp (-a * u)) (hφ_pos u).ne').symm,
        ← neg_div, ← sub_div, hα_eq]; congr 1; ring
    rw [neg_div, show (-(I / φ u) * α u - F u * Real.exp (-a * u)) / α u ^ 2 =
        Real.exp (-a * u) * (-((Real.exp (a * u) - 1) / a) * I - φ u * F u) /
          (φ u * α u ^ 2) from by rw [hnum_eq, div_div]]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hstep2)
      (mul_nonneg (hφ_pos u).le (sq_nonneg _))
  -- Step 3: Deduce `h` is antitone on `(0, ∞)` and evaluate `lim_{u → 0⁺} h u = -E[W]`.
  have hh_anti : AntitoneOn h (Ioi 0) := antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun u hu ↦ (hh_deriv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hh_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ hh_deriv_nonpos u (interior_subset hu))
  have hF_div : Tendsto (fun u ↦ F u / u) (𝓝[>] 0) (𝓝 (-(∫ ω, W ω ∂P))) :=
    ((hasDerivAt_iff_tendsto_slope.mp (by simpa [φ] using hF_deriv 0)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hu ↦ ne_of_gt hu)).congr
      fun u ↦ by simp [slope_def_field, F, φ]
  have hα_div : Tendsto (fun u ↦ α u / u) (𝓝[>] 0) (𝓝 1) :=
    ((hasDerivAt_iff_tendsto_slope.mp (by simpa using hα_deriv 0)).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ hu ↦ ne_of_gt hu)).congr
      fun u ↦ by simp [slope_def_field, α]
  have hh_tend : Tendsto h (𝓝[>] 0) (𝓝 (-(∫ ω, W ω ∂P))) := by
    have hdiv := hF_div.div hα_div one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr' (eventually_of_mem self_mem_nhdsWithin fun u (hu : 0 < u) ↦ by
      dsimp only [h]; exact div_div_div_cancel_right₀ hu.ne' (F u) (α u))
  -- Step 4: Conclude `F s ≤ -α s * E[W]` by antitonicity from `0⁺` to `s`.
  have hh_le : h s ≤ -(∫ ω, W ω ∂P) := ge_of_tendsto hh_tend <|
    eventually_of_mem (Ioo_mem_nhdsGT hs_pos) fun u hu ↦ hh_anti hu.1 hs_pos hu.2.le
  have hmul := (div_le_iff₀ (hα_pos s hs_pos)).mp hh_le
  dsimp only [F, φ, α] at hmul; linarith

/-- **Lower Bernstein-type tail bound for `(a, b)`-self-bounding functions**: for `a > 0`, `b ≥ 0`,
and `t ≥ 0`,
`(Measure.pi μ).real {x | f x - E[f] ≤ -t} ≤ exp (-t ^ 2 / (2 * (max a 1 * E[f] + b)))`. -/
theorem selfBounding_lower_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a b t : ℝ}
    (hf : Measurable f) (hM : ∀ x, f x ≤ M)
    (hsb : IsSelfBounding f Z_loo a b) (hloo : ∀ i, Measurable (Z_loo i))
    (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -t} ≤
      Real.exp (-t ^ 2 / (2 * (max a 1 * (∫ y, f y ∂Measure.pi μ) + b))) := by
  set P := Measure.pi μ
  set a' : ℝ := max a 1
  have ha'1 : 1 ≤ a' := le_max_right a 1
  have ha'_pos : 0 < a' := lt_of_lt_of_le ha (le_max_left a 1)
  have hsb' : IsSelfBounding f Z_loo a' b := hsb.mono (le_max_left a 1) le_rfl
  -- Step 1: Absorb `b` into `W = f + b / a'` and establish its negative-tilt entropy bound.
  let W : (∀ i, α i) → ℝ := fun x ↦ f x + b / a'
  have hW_meas : Measurable W := hf.add measurable_const
  have hW_nn : ∀ x, 0 ≤ W x := fun x ↦ add_nonneg (hsb.nonneg x) (div_nonneg hb ha'_pos.le)
  have hW_abs : ∀ x, |W x| ≤ M + b / a' := fun x ↦ by
    rw [abs_of_nonneg (hW_nn x)]; dsimp only [W]; linarith [hM x]
  have hM_abs : ∀ x, |f x| ≤ M := fun x ↦ by rw [abs_of_nonneg (hsb.nonneg x)]; exact hM x
  have hW_ent : ∀ s : ℝ, 0 < s →
      funcEntropy P (fun x ↦ Real.exp (-s * W x)) ≤
        bennettPhi s * ∫ x, (a' * W x) * Real.exp (-s * W x) ∂P := fun s hs ↦ by
    have hbase := entropy_exp_neg_le_of_selfBounding μ hf hsb.nonneg hM
      hloo hsb'.update_eq (fun i x ↦ ⟨hsb'.sub_nonneg i x, hsb'.sub_le_one i x⟩)
      hsb'.sum_sub_le hs
    obtain ⟨hE, hElog⟩ := integrable_exp_and_mul_log_of_abs_le_sb P hf hM_abs (-s)
    rw [show (fun x ↦ Real.exp (-s * W x)) =
        fun x ↦ Real.exp (-s * (b / a')) * Real.exp (-s * f x) from
      funext fun x ↦ by dsimp only [W]; rw [← Real.exp_add]; congr 1; ring,
      funcEntropy_const_mul (Real.exp_nonneg _) hE hElog, funcEntropy_eq_measure_entropy]
    refine (mul_le_mul_of_nonneg_left hbase (Real.exp_nonneg (-s * (b / a')))).trans_eq ?_
    rw [← mul_assoc, mul_comm (Real.exp (-s * (b / a'))) (bennettPhi s), mul_assoc,
      ← integral_const_mul]
    congr 2; ext x; dsimp only [W]
    rw [show a' * (f x + b / a') = a' * f x + b from by field_simp [ha'_pos.ne'], mul_left_comm,
      show Real.exp (-s * (b / a')) * Real.exp (-s * f x) = Real.exp (-s * (f x + b / a')) from by
        rw [← Real.exp_add]; congr 1; ring]
  -- Step 2: Integrate the ODE for `W` to get the sub-Gaussian MGF bound with `v = a' * E[f] + b`.
  set v : ℝ := a' * (∫ y, f y ∂P) + b
  have hf_int : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable M
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hM_abs x)
  have hmean_W : ∫ y, W y ∂P = (∫ y, f y ∂P) + b / a' := by
    dsimp only [W]; rw [integral_add hf_int (integrable_const _)]; simp
  have hv_eq : a' * (∫ y, W y ∂P) = v := by rw [hmean_W]; dsimp only [v]; field_simp [ha'_pos.ne']
  have hv_nn : 0 ≤ v := add_nonneg (mul_nonneg ha'_pos.le (integral_nonneg hsb.nonneg)) hb
  rcases hv_nn.eq_or_lt with hv0 | hv_pos
  · rw [← hv0]; simp only [mul_zero, div_zero, Real.exp_zero]; exact measureReal_le_one
  · -- Step 3: Optimize Chernoff at `s = t / v`.
    set s : ℝ := t / v
    have hs : 0 ≤ s := div_nonneg ht hv_pos.le
    have hlogW := log_integral_exp_neg_le_of_selfBounding_one_le (M := M + b / a')
      hW_meas hW_nn (fun x ↦ by dsimp only [W]; linarith [hM x]) ha'1 hW_ent hs
    have hsub_le : s - (1 - Real.exp (-a' * s)) / a' ≤ a' * s ^ 2 / 2 := by
      rw [show s - (1 - Real.exp (-a' * s)) / a' = bennettPhi (-(a' * s)) / a' from by
        rw [bennettPhi_def]; field_simp [ha'_pos.ne']; ring]
      exact (div_le_div_of_nonneg_right (bennettPhi_neg_le_half_sq (mul_nonneg ha'_pos.le hs))
        ha'_pos.le).trans_eq (by field_simp [ha'_pos.ne'])
    have hmgf : ∫ x, Real.exp (s * ((∫ y, f y ∂P) - f x)) ∂P ≤ Real.exp (v * s ^ 2 / 2) := by
      rw [show (fun x ↦ Real.exp (s * ((∫ y, f y ∂P) - f x))) =
          fun x ↦ Real.exp (s * ∫ y, W y ∂P) * Real.exp (-s * W x) from
        funext fun x ↦ by rw [← Real.exp_add, hmean_W]; dsimp only [W]; congr 1; ring,
        integral_const_mul]
      have hpos : 0 < ∫ x, Real.exp (-s * W x) ∂P :=
        integral_exp_pos (integrable_exp_and_mul_log_of_abs_le_sb P hW_meas hW_abs (-s)).1
      calc Real.exp (s * ∫ y, W y ∂P) * ∫ x, Real.exp (-s * W x) ∂P
          = Real.exp (s * ∫ y, W y ∂P + Real.log (∫ x, Real.exp (-s * W x) ∂P)) := by
            rw [Real.exp_add, Real.exp_log hpos]
        _ ≤ Real.exp ((s - (1 - Real.exp (-a' * s)) / a') * ∫ y, W y ∂P) :=
            Real.exp_le_exp.mpr (by linarith)
        _ ≤ Real.exp ((a' * s ^ 2 / 2) * ∫ y, W y ∂P) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsub_le (integral_nonneg hW_nn))
        _ = Real.exp (v * s ^ 2 / 2) := by congr 1; rw [← hv_eq]; ring
    have hint_shift : Integrable (fun x ↦ Real.exp (s * ((∫ y, f y ∂P) - f x))) P := by
      rw [show (fun x ↦ Real.exp (s * ((∫ y, f y ∂P) - f x))) =
          fun x ↦ Real.exp (s * ∫ y, f y ∂P) * Real.exp ((-s) * f x) from
        funext fun x ↦ by rw [← Real.exp_add]; congr 1; ring]
      exact (integrable_exp_and_mul_log_of_abs_le_sb P hf hM_abs (-s)).1.const_mul _
    rw [show {x | f x - ∫ y, f y ∂P ≤ -t} = {x | t ≤ (∫ y, f y ∂P) - f x} from by
      ext x; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith]
    refine (measure_ge_le_exp_mul_mgf (μ := P) (X := fun x ↦ (∫ y, f y ∂P) - f x)
      t hs hint_shift).trans ((mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)).trans_eq ?_)
    rw [← Real.exp_add]; congr 1; dsimp only [s, v, a']; field_simp [hv_pos.ne']; ring

/-- **Unified upper and lower Bernstein-type concentration for `(a, b)`-self-bounding functions**:
for bounded measurable `f` with `IsSelfBounding f Z_loo a b`, measurable `Z_loo i`, `a > 0`,
`b ≥ 0`, and `t ≥ 0`, both upper and lower Bernstein-type tail inequalities hold simultaneously. -/
theorem selfBounding_upper_lower_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a b t : ℝ}
    (hf : Measurable f) (hM : ∀ x, f x ≤ M)
    (hsb : IsSelfBounding f Z_loo a b) (hloo : ∀ i, Measurable (Z_loo i))
    (ha : 0 < a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
        Real.exp (-t ^ 2 / (2 * (a * (∫ y, f y ∂Measure.pi μ) + b + (a / 2) * t))) ∧
      (Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -t} ≤
        Real.exp (-t ^ 2 / (2 * (max a 1 * (∫ y, f y ∂Measure.pi μ) + b))) :=
  ⟨selfBounding_upper_tail μ hf hM hsb hloo ha hb ht,
    selfBounding_lower_tail μ hf hM hsb hloo ha hb ht⟩

/-- **Unified upper and lower Bernstein-type concentration for `(a, b)`-self-bounding functions
with `a ≥ 1`**: when `1 ≤ a`, `max a 1 = a` in the lower-tail variance term. -/
theorem selfBounding_upper_lower_tail_of_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type u} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} {Z_loo : ι → (∀ i, α i) → ℝ} {M a b t : ℝ}
    (hf : Measurable f) (hM : ∀ x, f x ≤ M)
    (hsb : IsSelfBounding f Z_loo a b) (hloo : ∀ i, Measurable (Z_loo i))
    (ha : 1 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
        Real.exp (-t ^ 2 / (2 * (a * (∫ y, f y ∂Measure.pi μ) + b + (a / 2) * t))) ∧
      (Measure.pi μ).real {x | f x - ∫ y, f y ∂Measure.pi μ ≤ -t} ≤
        Real.exp (-t ^ 2 / (2 * (a * (∫ y, f y ∂Measure.pi μ) + b))) := by
  simpa [max_eq_left ha] using
    selfBounding_upper_lower_tail μ hf hM hsb hloo (lt_of_lt_of_le zero_lt_one ha) hb ht

end SelfBounding

/-! ### 3. Non-Vacuity & Sharpness Witnesses -/

section NonVacuity

private lemma integral_pi_fairCoinBool_fin2 (g : (Fin 2 → Bool) → ℝ) :
    ∫ x, g x ∂Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool) =
      (g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true]) / 4 := by
  have hpi_sing : ∀ x : Fin 2 → Bool,
      (Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool) {x}).toReal = (1 / 4 : ℝ) := fun x ↦ by
    rw [Measure.pi_singleton, ENNReal.toReal_prod, Fin.prod_univ_two]
    cases x 0 <;> cases x 1 <;> simp [Measure.fairCoinBool_apply] <;> norm_num
  let e : (Bool × Bool) ≃ (Fin 2 → Bool) :=
    { toFun := fun q ↦ ![q.1, q.2], invFun := fun x ↦ (x 0, x 1),
      left_inv := fun q ↦ by cases q; rfl,
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl }
  rw [integral_fintype Integrable.of_finite]
  simp only [Measure.real, smul_eq_mul, hpi_sing]
  rw [← Equiv.sum_comp e fun x ↦ (1 / 4 : ℝ) * g x, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_mk]; ring

-- Non-vacuity check on two independent fair coins (`Fin 2 → Bool`): the Hamming weight
-- `f x = 𝟙_{x 0} + 𝟙_{x 1}` has strictly positive exponential functional entropy, expectation `1`,
-- satisfies `IsSelfBounding f Z_loo 1 0`, and nontrivially inhabits the Boucheron--Lugosi--Massart
-- exponential inequalities and upper/lower self-bounding tail bounds.
example :
    ∃ (f : (Fin 2 → Bool) → ℝ) (Z_loo : Fin 2 → (Fin 2 → Bool) → ℝ),
      Measurable f ∧
      (∀ i, Measurable (Z_loo i)) ∧
      IsSelfBounding f Z_loo 1 0 ∧
      ∫ x, f x ∂Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool) = 1 ∧
      0 < funcEntropy (Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool))
            (fun x ↦ Real.exp (f x)) ∧
      (Real.log (∫ x, Real.exp ((1 / 2 : ℝ) * (f x - ∫ y, f y
            ∂Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool)))
            ∂Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool)) ≤
        ((1 / 2 : ℝ) * 1 / (1 - (1 / 2 : ℝ) * 1)) *
          Real.log (∫ x, Real.exp (((1 / 2 : ℝ) / 1) *
            efronSteinVPlus (fun _ : Fin 2 ↦ Measure.fairCoinBool) f x)
            ∂Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool))) ∧
      (Real.log (∫ x, Real.exp (-(1 / 2 : ℝ) * (f x - ∫ y, f y
            ∂Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool)))
            ∂Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool)) ≤
        ((1 / 2 : ℝ) * 1 / (1 - (1 / 2 : ℝ) * 1)) *
          Real.log (∫ x, Real.exp (((1 / 2 : ℝ) / 1) *
            efronSteinVMinus (fun _ : Fin 2 ↦ Measure.fairCoinBool) f x)
            ∂Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool))) ∧
      ((Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool)).real
          {x | (1 / 2 : ℝ) ≤ f x - ∫ y, f y
            ∂Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool)} ≤
          Real.exp (-(1 / 2 : ℝ) ^ 2 / (2 * (1 * (∫ y, f y
            ∂Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool)) + 0 + (1 / 2) * (1 / 2)))) ∧
        (Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool)).real
          {x | f x - ∫ y, f y
            ∂Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool) ≤ -(1 / 2 : ℝ)} ≤
          Real.exp (-(1 / 2 : ℝ) ^ 2 / (2 * (max (1 : ℝ) 1 * (∫ y, f y
            ∂Measure.pi (fun _ : Fin 2 ↦ Measure.fairCoinBool)) + 0)))) := by
  let μ : ∀ _ : Fin 2, Measure Bool := fun _ ↦ Measure.fairCoinBool
  let f : (Fin 2 → Bool) → ℝ := fun x ↦ (if x 0 then (1 : ℝ) else 0) + (if x 1 then 1 else 0)
  let Z_loo : Fin 2 → (Fin 2 → Bool) → ℝ := fun i x ↦ f (Function.update x i false)
  have hf_meas : Measurable f := Measurable.of_discrete
  have hM_le : ∀ x, f x ≤ 2 := fun x ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hM_abs : ∀ x, |f x| ≤ 2 := fun x ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hsb : IsSelfBounding f Z_loo 1 0 := IsSelfBounding.intro
    (fun x ↦ by dsimp only [f]; split_ifs <;> norm_num)
    (fun i x y ↦ by simp [Z_loo])
    (fun i x ↦ by fin_cases i <;> cases h0 : x 0 <;> cases h1 : x 1 <;> simp [Z_loo, f, h0, h1])
    (fun x ↦ by
      rw [Fin.sum_univ_two]
      cases h0 : x 0 <;> cases h1 : x 1 <;> simp [Z_loo, f, h0, h1])
  have hmean : ∫ x, f x ∂Measure.pi μ = 1 := by
    rw [integral_pi_fairCoinBool_fin2]; dsimp only [f]; norm_num
  have hent_pos : 0 < funcEntropy (Measure.pi μ) (fun x ↦ Real.exp (f x)) := by
    obtain ⟨hE, hElog⟩ := integrable_exp_and_mul_log_of_abs_le_sb (Measure.pi μ) hf_meas hM_abs 1
    simp only [one_mul] at hE hElog
    refine lt_of_le_of_ne
      (funcEntropy_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hE hElog) fun hzero ↦ ?_
    have hae := (funcEntropy_eq_zero_iff (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hE hElog).mp hzero.symm
    have hall : ∀ x : Fin 2 → Bool, Real.exp (f x) = ∫ y, Real.exp (f y) ∂Measure.pi μ := fun x ↦ by
      by_contra hx
      have hpos : Measure.pi μ {x} ≠ 0 := by
        rw [Measure.pi_singleton, Fin.prod_univ_two]
        cases x 0 <;> cases x 1 <;> simp [μ, Measure.fairCoinBool_apply]
      have hle : Measure.pi μ {x} ≤
          Measure.pi μ {z | Real.exp (f z) ≠ ∫ y, Real.exp (f y) ∂Measure.pi μ} :=
        measure_mono fun z hz ↦ by simpa [Set.mem_singleton_iff.mp hz] using hx
      exact hpos (le_antisymm (hle.trans_eq (ae_iff.mp hae)) bot_le)
    have hne : Real.exp (f ![true, true]) ≠ Real.exp (f ![false, false]) := by
      dsimp only [f]; norm_num
    exact hne ((hall ![true, true]).trans (hall ![false, false]).symm)
  exact ⟨f, Z_loo, hf_meas, fun _ ↦ Measurable.of_discrete, hsb, hmean, hent_pos,
    boucheron_lugosi_massart_exponential_upper μ hf_meas hM_abs zero_lt_one (by norm_num)
      (by norm_num),
    boucheron_lugosi_massart_exponential_lower μ hf_meas hM_abs zero_lt_one (by norm_num)
      (by norm_num),
    selfBounding_upper_lower_tail μ hf_meas hM_le hsb (fun _ ↦ Measurable.of_discrete) zero_lt_one
      le_rfl (by norm_num)⟩

end NonVacuity

end PaperLib.ProbabilityTheory.ProductEntropyMethod
