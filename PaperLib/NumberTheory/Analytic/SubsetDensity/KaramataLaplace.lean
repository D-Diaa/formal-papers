module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Stieltjes

import PaperLib.Analysis.Asymptotics.Tauberian.PolynomialSqueeze
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Karamata's Laplace–Stieltjes Tauberian Theorem

This module establishes Karamata's Laplace–Stieltjes Tauberian theorem on right-continuous
`StieltjesFunction ℝ` carriers and general `Monotone` real functions, together with the
positive ramp base case `A(t) = max 0 t` and the non-monotone sharpness counterexample
`A(t) = t (1 + sin t)` on `[0, ∞)`, and a discrete-atom `stepDiracStieltjes` helper for
Laplace–Stieltjes applications in subset density theory.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.rampStieltjes`: the unit positive ramp `t ↦ max 0 t` bundled as a
  `StieltjesFunction ℝ`.
* `PaperLib.MeasureTheory.stepDiracStieltjes`: discrete-atom `StieltjesFunction ℝ` supported
  on nonnegative atom locations `φ k` (`k ≥ 1`) with weights `w k ≥ 0`.

## Main results

* `PaperLib.MeasureTheory.tendsto_stieltjes_div_rpow_of_tendsto_laplace`: Karamata's Tauberian
  theorem for `A : StieltjesFunction ℝ`.
* `PaperLib.MeasureTheory.tendsto_monotone_div_rpow_of_tendsto_laplace`: Karamata's Tauberian
  theorem for any `Monotone` function `A : ℝ → ℝ` via its Stieltjes regularization.
* `PaperLib.MeasureTheory.rampStieltjes_measure_eq`,
  `PaperLib.MeasureTheory.integrableOn_exp_neg_mul_rampStieltjes`,
  `PaperLib.MeasureTheory.integral_exp_neg_mul_rampStieltjes`,
  `PaperLib.MeasureTheory.tendsto_rampStieltjes_div_atTop`: measure identification, Laplace
  evaluation, and Tauberian base-case evaluation for `rampStieltjes`.
* `PaperLib.MeasureTheory.exists_nonmonotone_laplace_tendsto_and_not_tendsto_div`: non-monotone
  sharpness counterexample `A(t) = t (1 + sin t)` on `[0, ∞)`.
* `PaperLib.MeasureTheory.stepDiracStieltjes_laplace_eq`: integrability and Laplace–Stieltjes
  evaluation for `stepDiracStieltjes`.

## References

* J. Karamata, *Neuer Beweis und Verallgemeinerung der Tauberschen Sätze, welche die
  Laplacesche und Stieltjessche Transformation betreffen*, J. Reine Angew. Math. **164** (1931),
  27–39, doi:10.1515/crll.1931.164.27.
* J. Korevaar, *Tauberian Theory*, Springer (2004), doi:10.1007/978-3-662-10225-1.
* N. H. Bingham, C. M. Goldie, and J. L. Teugels, *Regular Variation*, Cambridge University
  Press (1987), doi:10.1017/cbo9780511721434.
-/

public section

open Filter MeasureTheory Set Polynomial
open scoped Topology

namespace PaperLib.MeasureTheory

private lemma exp_neg_mul_polynomial_eval_eq_sum (P : ℝ[X]) (σ t : ℝ) :
    Real.exp (-σ * t) * P.eval (Real.exp (-σ * t)) =
      ∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * Real.exp (-(((j + 1 : ℕ) : ℝ) * σ) * t) := by
  rw [P.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Real.exp_nat_mul]
  have hexp : Real.exp (-σ * t) * Real.exp ((j : ℝ) * (-σ * t)) =
      Real.exp (-(((j + 1 : ℕ) : ℝ) * σ) * t) := by rw [← Real.exp_add]; congr 1; push_cast; ring
  calc Real.exp (-σ * t) * (P.coeff j * Real.exp ((j : ℝ) * (-σ * t)))
      = P.coeff j * (Real.exp (-σ * t) * Real.exp ((j : ℝ) * (-σ * t))) := by ring
    _ = P.coeff j * Real.exp (-(((j + 1 : ℕ) : ℝ) * σ) * t) := by rw [hexp]

private lemma integrableOn_stieltjes_exp_polynomial (A : StieltjesFunction ℝ)
    (hint : ∀ σ > 0, IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t)) (Set.Ici 0) A.measure)
    {σ : ℝ} (hσ : 0 < σ) (P : ℝ[X]) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * P.eval (Real.exp (-σ * t)))
      (Set.Ici 0) A.measure := by
  have hsum : IntegrableOn (fun t : ℝ ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
      P.coeff j * Real.exp (-(((j + 1 : ℕ) : ℝ) * σ) * t)) (Set.Ici 0) A.measure :=
    integrable_finsetSum _ fun j _ ↦
      (hint (((j + 1 : ℕ) : ℝ) * σ) (by positivity)).const_mul (P.coeff j)
  exact hsum.congr_fun (fun t _ ↦ (exp_neg_mul_polynomial_eval_eq_sum P σ t).symm)
    measurableSet_Ici

/-- **Karamata's Laplace–Stieltjes Tauberian theorem** for a right-continuous monotone function
`A : StieltjesFunction ℝ`: if `0 ≤ c`, `0 < ω`, `t ↦ exp (-σ * t)` is integrable on `[0, ∞)` with
respect to `A.measure` for every `σ > 0`, and
`σ ^ ω * ∫ t in [0, ∞), exp (-σ * t) ∂A.measure → c` as `σ → 0⁺`, then
`A x / x ^ ω → c / Γ(ω + 1)` as `x → +∞`. -/
theorem tendsto_stieltjes_div_rpow_of_tendsto_laplace (A : StieltjesFunction ℝ) {c ω : ℝ}
    (hc : 0 ≤ c) (hω : 0 < ω)
    (hint : ∀ σ > 0, IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t)) (Set.Ici 0) A.measure)
    (hlim : Tendsto (fun σ : ℝ ↦ σ ^ ω * ∫ t in Set.Ici 0, Real.exp (-σ * t) ∂A.measure)
      (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun x : ℝ ↦ A x / x ^ ω) atTop (𝓝 (c / Real.Gamma (ω + 1))) := by
  have hP_lim (P : ℝ[X]) : Tendsto (fun σ : ℝ ↦ σ ^ ω *
      ∫ t in Set.Ici 0, Real.exp (-σ * t) * P.eval (Real.exp (-σ * t)) ∂A.measure)
      (𝓝[>] 0) (𝓝 (c * P.sum (fun j a ↦ a * ((j + 1 : ℕ) : ℝ) ^ (-ω)))) := by
    have hmon (j : ℕ) : Tendsto
        (fun σ : ℝ ↦
          σ ^ ω * ∫ t in Set.Ici 0, Real.exp (-(((j + 1 : ℕ) : ℝ) * σ) * t) ∂A.measure)
        (𝓝[>] 0) (𝓝 (c * ((j + 1 : ℕ) : ℝ) ^ (-ω))) := by
      set k : ℝ := ((j + 1 : ℕ) : ℝ); have hk : 0 < k := by positivity
      have hmul : Tendsto (fun σ : ℝ ↦ k * σ) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by
            have hc0 : Continuous (fun σ : ℝ ↦ k * σ) := continuous_const_mul k
            simpa [mul_zero] using (hc0.tendsto 0).mono_left nhdsWithin_le_nhds)
          (eventually_mem_nhdsWithin.mono fun _ (hσ : 0 < _) ↦ mul_pos hk hσ)
      refine ((hlim.comp hmul).mul_const (k ^ (-ω))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ); dsimp only [Function.comp_apply]
      rw [Real.mul_rpow hk.le hσ.le]
      have h_mul : k ^ ω * k ^ (-ω) = 1 := by
        rw [← Real.rpow_add hk, add_neg_cancel, Real.rpow_zero]
      linear_combination
        (σ ^ ω * ∫ t in Set.Ici 0, Real.exp (-(k * σ) * t) ∂A.measure) * h_mul
    rw [P.sum_over_range (fun j ↦ zero_mul (((j + 1 : ℕ) : ℝ) ^ (-ω))), Finset.mul_sum,
      show ∑ j ∈ Finset.range (P.natDegree + 1), c * (P.coeff j * ((j + 1 : ℕ) : ℝ) ^ (-ω)) =
        ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (c * ((j + 1 : ℕ) : ℝ) ^ (-ω)) from
        Finset.sum_congr rfl fun _ _ ↦ by ring]
    refine (tendsto_finsetSum (Finset.range (P.natDegree + 1)) fun j _ ↦
      (hmon j).const_mul (P.coeff j)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    have heq := setIntegral_congr_fun (μ := A.measure) measurableSet_Ici
      fun t (_ : t ∈ Set.Ici 0) ↦ exp_neg_mul_polynomial_eval_eq_sum P σ t
    rw [heq, integral_finsetSum _ (fun j _ ↦
      (hint (((j + 1 : ℕ) : ℝ) * σ) (by positivity)).const_mul (P.coeff j)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul]; ring
  have hP_top (P : ℝ[X]) : Tendsto (fun x : ℝ ↦
      (x ^ ω)⁻¹ *
        ∫ t in Set.Ici 0, Real.exp (-x⁻¹ * t) * P.eval (Real.exp (-x⁻¹ * t)) ∂A.measure)
      atTop (𝓝 (c * P.sum (fun j a ↦ a * ((j + 1 : ℕ) : ℝ) ^ (-ω)))) := by
    have hinv_gt : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv_atTop_zero
        (eventually_gt_atTop 0 |>.mono fun _ hx ↦ inv_pos.mpr hx)
    refine ((hP_lim P).comp hinv_gt).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    dsimp only [Function.comp_apply]; rw [Real.inv_rpow hx.le]
  have hind_int (x : ℝ) :
      IntegrableOn ((Set.Icc 0 x).indicator (fun _ : ℝ ↦ (1 : ℝ))) (Set.Ici 0) A.measure := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    change IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 x) (A.measure.restrict (Set.Ici 0))
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr Icc_subset_Ici_self]
    exact integrableOn_const (hs := (by simp [A.measure_Icc] : A.measure (Set.Icc 0 x) < ⊤).ne)
  have hind_val {x : ℝ} (hx : 0 ≤ x) :
      ∫ t in Set.Ici 0, (Set.Icc 0 x).indicator (fun _ : ℝ ↦ (1 : ℝ)) t ∂A.measure =
        A x - Function.leftLim A 0 := by
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr Icc_subset_Ici_self,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, A.measure_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (A.mono.leftLim_le hx))]
  have hind_step {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) :
      (Set.Icc 0 x).indicator (fun _ : ℝ ↦ (1 : ℝ)) t =
        if Real.exp (-1) ≤ Real.exp (-x⁻¹ * t) then (1 : ℝ) else 0 := by
    have hiff : t ≤ x ↔ Real.exp (-1) ≤ Real.exp (-x⁻¹ * t) := by
      rw [Real.exp_le_exp, neg_mul, neg_le_neg_iff, inv_mul_eq_div, div_le_one hx]
    by_cases htx : t ≤ x
    · rw [indicator_of_mem (s := Set.Icc (0 : ℝ) x) ⟨ht, htx⟩, ite_eq_left (hiff.mp htx)]
    · rw [indicator_of_notMem (s := Set.Icc (0 : ℝ) x) (fun h ↦ htx h.2),
        ite_eq_right (mt hiff.mpr htx)]
  have hsub : Tendsto (fun x : ℝ ↦ (A x - Function.leftLim A 0) / x ^ ω) atTop
      (𝓝 (c / Real.Gamma (ω + 1))) := by
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · set η : ℝ := (c / Real.Gamma (ω + 1) - a) / (2 * (c + 1))
      have hη : 0 < η := div_pos (sub_pos.mpr ha) (by positivity)
      obtain ⟨P, hP_le, hP_sum⟩ := Asymptotics.exists_polynomial_le_exp_step_div hω.le hη
      have hcη : c * η ≤ (c / Real.Gamma (ω + 1) - a) / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
      have h_mul := mul_le_mul_of_nonneg_left hP_sum hc; rw [mul_sub, ← div_eq_mul_inv] at h_mul
      have ha_lt : a < c * P.sum (fun j d ↦ d * ((j + 1 : ℕ) : ℝ) ^ (-ω)) := by linarith
      filter_upwards [eventually_gt_atTop 0, (hP_top P).eventually (lt_mem_nhds ha_lt)]
        with x hx hlt
      refine hlt.trans_le ?_; rw [div_eq_inv_mul, ← hind_val hx.le]
      refine mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (integrableOn_stieltjes_exp_polynomial A hint (inv_pos.mpr hx) P)
          (hind_int x) measurableSet_Ici fun t ht ↦ ?_)
        (inv_nonneg.mpr (Real.rpow_nonneg hx.le ω))
      rw [hind_step hx ht]
      exact hP_le _ ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by
        rw [neg_mul, neg_nonpos]; exact mul_nonneg (inv_nonneg.mpr hx.le) ht)⟩
    · set η : ℝ := (b - c / Real.Gamma (ω + 1)) / (2 * (c + 1))
      have hη : 0 < η := div_pos (sub_pos.mpr hb) (by positivity)
      obtain ⟨P, hP_ge, hP_sum⟩ := Asymptotics.exists_polynomial_ge_exp_step_div hω.le hη
      have hcη : c * η ≤ (b - c / Real.Gamma (ω + 1)) / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
      have h_mul := mul_le_mul_of_nonneg_left hP_sum hc
      rw [mul_add, ← div_eq_mul_inv] at h_mul
      have hb_gt : c * P.sum (fun j d ↦ d * ((j + 1 : ℕ) : ℝ) ^ (-ω)) < b := by linarith
      filter_upwards [eventually_gt_atTop 0, (hP_top P).eventually (gt_mem_nhds hb_gt)]
        with x hx hgt
      refine lt_of_le_of_lt ?_ hgt; rw [div_eq_inv_mul, ← hind_val hx.le]
      refine mul_le_mul_of_nonneg_left
        (setIntegral_mono_on (hind_int x)
          (integrableOn_stieltjes_exp_polynomial A hint (inv_pos.mpr hx) P)
          measurableSet_Ici fun t ht ↦ ?_)
        (inv_nonneg.mpr (Real.rpow_nonneg hx.le ω))
      rw [hind_step hx ht]
      exact hP_ge _ ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (by
        rw [neg_mul, neg_nonpos]; exact mul_nonneg (inv_nonneg.mpr hx.le) ht)⟩
  have hadd := hsub.add ((tendsto_const_nhds (x := Function.leftLim A 0)).div_atTop
    (tendsto_rpow_atTop hω))
  rw [add_zero] at hadd; exact hadd.congr fun x ↦ by rw [← add_div, sub_add_cancel]

/-- **Karamata's Laplace–Stieltjes Tauberian theorem** for an arbitrary `Monotone` real function
`A : ℝ → ℝ`: if `0 ≤ c`, `0 < ω`, `t ↦ exp (-σ * t)` is integrable on `[0, ∞)` with respect to the
Stieltjes measure `hA.stieltjesFunction.measure` for every `σ > 0`, and
`σ ^ ω * ∫ t in [0, ∞), exp (-σ * t) ∂hA.stieltjesFunction.measure → c` as `σ → 0⁺`, then
`A x / x ^ ω → c / Γ(ω + 1)` as `x → +∞`. -/
theorem tendsto_monotone_div_rpow_of_tendsto_laplace {A : ℝ → ℝ} (hA : Monotone A) {c ω : ℝ}
    (hc : 0 ≤ c) (hω : 0 < ω)
    (hint : ∀ σ > 0, IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t)) (Set.Ici 0)
      hA.stieltjesFunction.measure)
    (hlim : Tendsto (fun σ : ℝ ↦
      σ ^ ω * ∫ t in Set.Ici 0, Real.exp (-σ * t) ∂hA.stieltjesFunction.measure)
      (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun x : ℝ ↦ A x / x ^ ω) atTop (𝓝 (c / Real.Gamma (ω + 1))) := by
  have hS := tendsto_stieltjes_div_rpow_of_tendsto_laplace hA.stieltjesFunction hc hω hint hlim
  have hrat_one : Tendsto (fun x : ℝ ↦ (x - 1 / 2) / x) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ ↦ 1 - (1 / 2 : ℝ) * x⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.const_mul (1 / 2 : ℝ))
    refine h0.congr' ?_; filter_upwards [eventually_gt_atTop 0] with x hx; field_simp [hx.ne']
  have hlow_lim : Tendsto (fun x : ℝ ↦ hA.stieltjesFunction (x - 1 / 2) / x ^ ω) atTop
      (𝓝 (c / Real.Gamma (ω + 1))) := by
    have hshift : Tendsto (fun x : ℝ ↦ x - 1 / 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-(1 / 2 : ℝ)) tendsto_id
    have hrpow : Tendsto (fun x : ℝ ↦ ((x - 1 / 2) / x) ^ ω) atTop (𝓝 1) := by
      simpa [Real.one_rpow] using hrat_one.rpow_const (Or.inr hω.le)
    have hprod := (hS.comp hshift).mul hrpow; rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx; dsimp only [Function.comp_apply]
    have hx0 : 0 < x := zero_lt_one.trans hx; have hx1 : 0 < x - 1 / 2 := by linarith
    rw [Real.div_rpow hx1.le hx0.le, div_mul_div_cancel₀ (Real.rpow_pos_of_pos hx1 ω).ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hS ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_le_div_of_nonneg_right (hA.rightLim_le (by linarith : x - 1 / 2 < x))
      (Real.rpow_nonneg (zero_lt_one.trans hx).le ω)
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact div_le_div_of_nonneg_right (hA.le_rightLim le_rfl) (Real.rpow_nonneg hx.le ω)

/-- The unit positive ramp `t ↦ max 0 t` bundled as a `StieltjesFunction ℝ`. -/
noncomputable def rampStieltjes : StieltjesFunction ℝ where
  toFun t := max 0 t
  mono' := monotone_const.max monotone_id
  right_continuous' _ := (continuous_const.max continuous_id).continuousWithinAt

/-- Evaluation of `rampStieltjes` at `t : ℝ`. -/
@[grind =]
lemma rampStieltjes_apply (t : ℝ) : rampStieltjes t = max 0 t := by rfl

/-- The Stieltjes measure of `rampStieltjes` equals Lebesgue measure restricted to `[0, ∞)`. -/
theorem rampStieltjes_measure_eq : rampStieltjes.measure = volume.restrict (Set.Ici 0) := by
  refine Measure.ext_of_Icc _ _ fun a b _ ↦ ?_
  have hleft : Function.leftLim rampStieltjes a = max 0 a :=
    (continuous_const.max continuous_id).continuousWithinAt.leftLim_eq
  have hinter : Set.Icc a b ∩ Set.Ici (0 : ℝ) = Set.Icc (max 0 a) b := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici, max_le_iff]; tauto
  rw [StieltjesFunction.measure_Icc, rampStieltjes_apply, hleft,
    Measure.restrict_apply measurableSet_Icc, hinter, Real.volume_Icc]
  by_cases hb : 0 ≤ b
  · rw [max_eq_right hb]
  · rw [max_eq_left (not_le.mp hb).le,
      ENNReal.ofReal_eq_zero.mpr (by linarith [le_max_left (0 : ℝ) a]),
      ENNReal.ofReal_eq_zero.mpr (by linarith [le_max_left (0 : ℝ) a])]

private lemma hasDerivAt_neg_inv_exp_neg_mul {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -σ⁻¹ * Real.exp (-σ * s)) (Real.exp (-σ * t)) t :=
  (((by simpa using (hasDerivAt_id' t).const_mul (-σ) :
    HasDerivAt (fun s : ℝ ↦ -σ * s) (-σ) t).exp).const_mul (-σ⁻¹)).congr_deriv
    (by field_simp [hσ.ne'])

private lemma tendsto_exp_neg_mul_atTop {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-σ * t)) atTop (𝓝 0) :=
  (Real.tendsto_exp_neg_atTop_nhds_zero.comp (Filter.tendsto_atTop_atTop_of_monotone
    (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hσ.le)
    fun B ↦ ⟨B / σ, by rw [mul_div_cancel₀ _ hσ.ne']⟩)).congr fun t ↦ by
      simp only [Function.comp_apply, neg_mul]

/-- For every `σ > 0`, `t ↦ exp (-σ * t)` is integrable on `[0, ∞)` against
`rampStieltjes.measure`. -/
theorem integrableOn_exp_neg_mul_rampStieltjes {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t)) (Set.Ici 0) rampStieltjes.measure := by
  rw [rampStieltjes_measure_eq, IntegrableOn, Measure.restrict_restrict measurableSet_Ici,
    inter_self, ← IntegrableOn, integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_deriv_of_nonneg'
    (g := fun t : ℝ ↦ -σ⁻¹ * Real.exp (-σ * t)) (l := 0)
    (fun t _ ↦ hasDerivAt_neg_inv_exp_neg_mul hσ t) (fun _ _ ↦ Real.exp_nonneg _)
    (by simpa using (tendsto_exp_neg_mul_atTop hσ).const_mul (-σ⁻¹))

/-- Positive Laplace–Stieltjes base evaluation: for `σ > 0`,
`∫ t in [0, ∞), exp (-σ * t) ∂rampStieltjes.measure = σ⁻¹`. -/
theorem integral_exp_neg_mul_rampStieltjes {σ : ℝ} (hσ : 0 < σ) :
    ∫ t in Set.Ici 0, Real.exp (-σ * t) ∂rampStieltjes.measure = σ⁻¹ := by
  rw [rampStieltjes_measure_eq, Measure.restrict_restrict measurableSet_Ici, inter_self,
    integral_Ici_eq_integral_Ioi, integral_Ioi_of_hasDerivAt_of_nonneg'
      (g := fun t : ℝ ↦ -σ⁻¹ * Real.exp (-σ * t)) (l := 0)
      (fun t _ ↦ hasDerivAt_neg_inv_exp_neg_mul hσ t) (fun _ _ ↦ Real.exp_nonneg _)
      (by simpa using (tendsto_exp_neg_mul_atTop hσ).const_mul (-σ⁻¹))]
  simp

/-- Positive base-case witness for Karamata's Laplace–Stieltjes Tauberian theorem: applying
`tendsto_stieltjes_div_rpow_of_tendsto_laplace` to `rampStieltjes` (`A(t) = max 0 t`) with `c = 1`
and `ω = 1` recovers `max 0 x / x → 1` as `x → +∞`. -/
theorem tendsto_rampStieltjes_div_atTop :
    Tendsto (fun x : ℝ ↦ max 0 x / x) atTop (𝓝 1) := by
  have hlim : Tendsto
      (fun σ : ℝ ↦ σ ^ (1 : ℝ) * ∫ t in Set.Ici 0, Real.exp (-σ * t) ∂rampStieltjes.measure)
      (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    rw [Real.rpow_one, integral_exp_neg_mul_rampStieltjes hσ, mul_inv_cancel₀ hσ.ne']
  have hkar := tendsto_stieltjes_div_rpow_of_tendsto_laplace
    rampStieltjes zero_le_one zero_lt_one
    (fun _ hσ ↦ integrableOn_exp_neg_mul_rampStieltjes hσ) hlim
  rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one] at hkar
  refine hkar.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x _; rw [rampStieltjes_apply, Real.rpow_one]

/-- **Monotonicity sharpness for Karamata's Laplace–Stieltjes Tauberian theorem**: there exist a
nonnegative non-monotone function `A : ℝ → ℝ` (`A(t) = t (1 + sin t)` for `t ≥ 0`, `0` for `t < 0`)
and its continuous derivative density `a : ℝ → ℝ` on `[0, ∞)` such that `A x = ∫ t in 0..x, a t`
for all `x ≥ 0`, `t ↦ exp (-σ * t) * a t` is Lebesgue integrable on `[0, ∞)` for all `σ > 0`, and
`σ ^ 1 * ∫ t in [0, ∞), exp (-σ * t) * a t → 1` as `σ → 0⁺`, yet `A x / x ^ 1` fails to converge
to any finite limit as `x → +∞`. -/
theorem exists_nonmonotone_laplace_tendsto_and_not_tendsto_div :
    ∃ (A a : ℝ → ℝ),
      (∀ t : ℝ, 0 ≤ A t) ∧ ¬ Monotone A ∧
      (∀ x : ℝ, 0 ≤ x → ∫ t in (0 : ℝ)..x, a t = A x) ∧
      (∀ σ > 0, IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * a t) (Set.Ici 0) volume) ∧
      Tendsto (fun σ : ℝ ↦ σ ^ (1 : ℝ) * ∫ t in Set.Ici 0, Real.exp (-σ * t) * a t)
        (𝓝[>] 0) (𝓝 1) ∧
      ∀ L : ℝ, ¬ Tendsto (fun x : ℝ ↦ A x / x ^ (1 : ℝ)) atTop (𝓝 L) := by
  let A : ℝ → ℝ := fun t ↦ if 0 ≤ t then t * (1 + Real.sin t) else 0
  let a : ℝ → ℝ := fun t ↦ 1 + Real.sin t + t * Real.cos t
  have hmul_lim {σ : ℝ} (hσ : 0 < σ) :
      Tendsto (fun t : ℝ ↦ t * Real.exp (-σ * t)) atTop (𝓝 0) := by
    have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ mul_le_mul_of_nonneg_left h hσ.le)
        fun B ↦ ⟨B / σ, by rw [mul_div_cancel₀ _ hσ.ne']⟩)).const_mul σ⁻¹
    rw [mul_zero] at h1
    exact h1.congr fun t ↦ by simp only [Function.comp_apply, pow_one, neg_mul]; field_simp [hσ.ne']
  have hint_a {σ : ℝ} (hσ : 0 < σ) :
      IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t) * a t) (Set.Ioi 0) volume := by
    have hmul : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-σ * t)) (Set.Ioi 0) volume := by
      refine integrableOn_Ioi_deriv_of_nonneg'
        (g := fun t : ℝ ↦ -(σ⁻¹ * t + (σ ^ 2)⁻¹) * Real.exp (-σ * t)) (l := 0)
        (fun t _ ↦ ?_) (fun t (ht : 0 < t) ↦ mul_nonneg ht.le (Real.exp_nonneg _)) ?_
      · have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-σ * s)) (Real.exp (-σ * t) * (-σ)) t :=
          ((hasDerivAt_id' t).const_mul (-σ)).exp.congr_deriv (by ring)
        have hpoly : HasDerivAt (fun s : ℝ ↦ -(σ⁻¹ * s + (σ ^ 2)⁻¹)) (-σ⁻¹) t :=
          (((hasDerivAt_id' t).const_mul σ⁻¹).add_const (σ ^ 2)⁻¹).fun_neg.congr_deriv (by ring)
        exact (hpoly.fun_mul hexp).congr_deriv (by field_simp [hσ.ne']; ring)
      · have hsum := ((hmul_lim hσ).const_mul (-σ⁻¹)).add
          ((tendsto_exp_neg_mul_atTop hσ).const_mul (-(σ ^ 2)⁻¹))
        simp only [mul_zero, add_zero] at hsum; exact hsum.congr fun t ↦ by ring
    have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t)) (Set.Ioi 0) volume :=
      integrableOn_Ioi_deriv_of_nonneg' (g := fun t : ℝ ↦ -σ⁻¹ * Real.exp (-σ * t)) (l := 0)
        (fun t _ ↦ hasDerivAt_neg_inv_exp_neg_mul hσ t) (fun _ _ ↦ Real.exp_nonneg _)
        (by simpa using (tendsto_exp_neg_mul_atTop hσ).const_mul (-σ⁻¹))
    refine ((hexp_int.const_mul 2).add hmul).mono'
      (by dsimp only [a]; fun_prop : Continuous _).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Eventually.of_forall fun t (ht : 0 < t) ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have h1 : |1 + Real.sin t| ≤ 2 := (abs_add_le (1 : ℝ) (Real.sin t)).trans
      (by linarith [Real.abs_sin_le_one t, abs_of_pos (zero_lt_one (α := ℝ))])
    have h2 : |t * Real.cos t| ≤ t := by
      rw [abs_mul, abs_of_pos ht]
      exact mul_le_of_le_one_right ht.le (Real.abs_cos_le_one t)
    have htrig : |a t| ≤ 2 + t :=
      (abs_add_le (1 + Real.sin t) (t * Real.cos t)).trans (add_le_add h1 h2)
    have hmul_le := mul_le_mul_of_nonneg_left htrig (Real.exp_nonneg (-σ * t))
    dsimp only [Pi.add_apply]; linarith
  refine ⟨A, a, fun t ↦ ?_, fun hmono ↦ ?_, fun x hx ↦ ?_, fun σ hσ ↦ ?_, ?_, fun L hL ↦ ?_⟩
  · dsimp only [A]; split_ifs with ht
    · exact mul_nonneg ht (by linarith [Real.neg_one_le_sin t])
    · exact le_rfl
  · have h1 : A (Real.pi / 2) = Real.pi := by
      dsimp only [A]
      rw [ite_eq_left (by positivity), Real.sin_pi_div_two]
      ring
    have h2 : A (Real.pi / 2 + Real.pi) = 0 := by
      dsimp only [A]
      rw [ite_eq_left (by positivity), Real.sin_add_pi, Real.sin_pi_div_two]
      ring
    linarith [hmono (by linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi / 2 + Real.pi), Real.pi_pos]
  · have hderiv :
        ∀ t ∈ Set.uIcc 0 x, HasDerivAt (fun s : ℝ ↦ s * (1 + Real.sin s)) (a t) t :=
      fun t _ ↦ ((hasDerivAt_id' t).fun_mul ((hasDerivAt_const t (1 : ℝ)).fun_add
        (Real.hasDerivAt_sin t))).congr_deriv (by dsimp only [a]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by dsimp only [a]; fun_prop : Continuous a).intervalIntegrable 0 x)]
    dsimp only [A]; rw [ite_eq_left hx]; ring
  · rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact hint_a hσ
  · have hlim0 :
        Tendsto (fun σ : ℝ ↦ 1 + 2 * σ ^ 3 / (σ ^ 2 + 1) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have hc : Continuous (fun σ : ℝ ↦ 1 + 2 * σ ^ 3 / (σ ^ 2 + 1) ^ 2) :=
        continuous_const.add ((continuous_const.mul (continuous_pow 3)).div
          ((continuous_pow 2 |>.add continuous_const).pow 2) fun σ ↦ by positivity)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine hlim0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
    let H : ℝ → ℝ := fun t ↦ Real.exp (-σ * t) * (-σ⁻¹ +
      ((1 / (σ ^ 2 + 1)) * t + σ * (1 - σ ^ 2) / (σ ^ 2 + 1) ^ 2) * Real.sin t +
      ((-σ / (σ ^ 2 + 1)) * t - 2 * σ ^ 2 / (σ ^ 2 + 1) ^ 2) * Real.cos t)
    have hH_deriv (t : ℝ) : HasDerivAt H (Real.exp (-σ * t) * a t) t := by
      have h1 : σ ^ 2 + 1 ≠ 0 := by positivity
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-σ * s)) (Real.exp (-σ * t) * (-σ)) t :=
        ((hasDerivAt_id' t).const_mul (-σ)).exp.congr_deriv (by ring)
      have hlin1 : HasDerivAt
          (fun s : ℝ ↦ (1 / (σ ^ 2 + 1)) * s + σ * (1 - σ ^ 2) / (σ ^ 2 + 1) ^ 2)
          (1 / (σ ^ 2 + 1)) t :=
        (((hasDerivAt_id' t).const_mul (1 / (σ ^ 2 + 1))).add_const _).congr_deriv (mul_one _)
      have hlin2 : HasDerivAt
          (fun s : ℝ ↦ (-σ / (σ ^ 2 + 1)) * s - 2 * σ ^ 2 / (σ ^ 2 + 1) ^ 2)
          (-σ / (σ ^ 2 + 1)) t :=
        (((hasDerivAt_id' t).const_mul (-σ / (σ ^ 2 + 1))).sub_const _).congr_deriv (mul_one _)
      have hinner :=
        ((hasDerivAt_const t (-σ⁻¹)).fun_add (hlin1.fun_mul (Real.hasDerivAt_sin t))).fun_add
          (hlin2.fun_mul (Real.hasDerivAt_cos t))
      exact (hexp.fun_mul hinner).congr_deriv
        (by dsimp only [a]; field_simp [hσ.ne', h1]; ring)
    have hH_top : Tendsto H atTop (𝓝 0) := by
      set C₀ : ℝ :=
        σ⁻¹ + |σ * (1 - σ ^ 2) / (σ ^ 2 + 1) ^ 2| + 2 * σ ^ 2 / (σ ^ 2 + 1) ^ 2
      set C₁ : ℝ := 1 / (σ ^ 2 + 1) + σ / (σ ^ 2 + 1)
      have hmaj :
          Tendsto (fun t : ℝ ↦ C₀ * Real.exp (-σ * t) + C₁ * (t * Real.exp (-σ * t)))
            atTop (𝓝 0) := by
        simpa using
          ((tendsto_exp_neg_mul_atTop hσ).const_mul C₀).add ((hmul_lim hσ).const_mul C₁)
      refine squeeze_zero_norm' ?_ hmaj
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [Real.norm_eq_abs]; dsimp only [H]
      rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      have ha : |-σ⁻¹| = σ⁻¹ := by rw [abs_neg, abs_of_pos (inv_pos.mpr hσ)]
      have hb : |((1 / (σ ^ 2 + 1)) * t + σ * (1 - σ ^ 2) / (σ ^ 2 + 1) ^ 2) * Real.sin t| ≤
          (1 / (σ ^ 2 + 1)) * t + |σ * (1 - σ ^ 2) / (σ ^ 2 + 1) ^ 2| := by
        rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one t)).trans
          ((abs_add_le _ _).trans ?_)
        rw [abs_of_nonneg (by positivity : 0 ≤ (1 / (σ ^ 2 + 1)) * t)]
      have hc : |((-σ / (σ ^ 2 + 1)) * t - 2 * σ ^ 2 / (σ ^ 2 + 1) ^ 2) * Real.cos t| ≤
          (σ / (σ ^ 2 + 1)) * t + 2 * σ ^ 2 / (σ ^ 2 + 1) ^ 2 := by
        rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one t)).trans ?_
        rw [show (-σ / (σ ^ 2 + 1)) * t - 2 * σ ^ 2 / (σ ^ 2 + 1) ^ 2 =
          -((σ / (σ ^ 2 + 1)) * t + 2 * σ ^ 2 / (σ ^ 2 + 1) ^ 2) by ring,
          abs_neg, abs_of_nonneg (by positivity)]
      have htot : |-σ⁻¹ +
          ((1 / (σ ^ 2 + 1)) * t + σ * (1 - σ ^ 2) / (σ ^ 2 + 1) ^ 2) * Real.sin t +
          ((-σ / (σ ^ 2 + 1)) * t - 2 * σ ^ 2 / (σ ^ 2 + 1) ^ 2) * Real.cos t| ≤ C₀ + C₁ * t := by
        have h12 := abs_add_le (-σ⁻¹ +
          ((1 / (σ ^ 2 + 1)) * t + σ * (1 - σ ^ 2) / (σ ^ 2 + 1) ^ 2) * Real.sin t)
          (((-σ / (σ ^ 2 + 1)) * t - 2 * σ ^ 2 / (σ ^ 2 + 1) ^ 2) * Real.cos t)
        have h11 := abs_add_le (-σ⁻¹)
          (((1 / (σ ^ 2 + 1)) * t +
            σ * (1 - σ ^ 2) / (σ ^ 2 + 1) ^ 2) * Real.sin t)
        dsimp only [C₀, C₁]; linarith
      calc Real.exp (-σ * t) * |-σ⁻¹ +
              ((1 / (σ ^ 2 + 1)) * t + σ * (1 - σ ^ 2) / (σ ^ 2 + 1) ^ 2) * Real.sin t +
              ((-σ / (σ ^ 2 + 1)) * t - 2 * σ ^ 2 / (σ ^ 2 + 1) ^ 2) * Real.cos t|
          ≤ Real.exp (-σ * t) * (C₀ + C₁ * t) := mul_le_mul_of_nonneg_left htot (Real.exp_nonneg _)
        _ = C₀ * Real.exp (-σ * t) + C₁ * (t * Real.exp (-σ * t)) := by ring
    rw [Real.rpow_one, integral_Ici_eq_integral_Ioi,
      integral_Ioi_of_hasDerivAt_of_tendsto'
        (a := (0 : ℝ)) (fun t _ ↦ hH_deriv t) (hint_a hσ) hH_top]
    have h0 : H 0 = -σ⁻¹ - 2 * σ ^ 2 / (σ ^ 2 + 1) ^ 2 := by
      dsimp only [H]; rw [mul_zero, Real.exp_zero, Real.sin_zero, Real.cos_zero]; ring
    rw [h0]; have h1 : σ ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hσ.ne', h1]; ring
  · let u : ℕ → ℝ := fun k ↦ Real.pi / 2 + (k : ℝ) * (2 * Real.pi)
    let v : ℕ → ℝ := fun k ↦ (Real.pi / 2 + Real.pi) + (k : ℝ) * (2 * Real.pi)
    have hu_top : Tendsto u atTop atTop := tendsto_atTop_add_const_left atTop (Real.pi / 2)
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (by positivity))
    have hv_top : Tendsto v atTop atTop :=
      tendsto_atTop_add_const_left atTop (Real.pi / 2 + Real.pi)
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (by positivity))
    have hu_val : Tendsto (fun k : ℕ ↦ A (u k) / (u k) ^ (1 : ℝ)) atTop (𝓝 2) := by
      refine tendsto_const_nhds.congr fun k ↦ ?_
      have huk : 0 < u k := by dsimp only [u]; positivity
      dsimp only [A]
      rw [ite_eq_left huk.le,
        show Real.sin (u k) = 1 by
          dsimp only [u]; rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two],
        Real.rpow_one, mul_div_cancel_left₀ _ huk.ne']; norm_num
    have hv_val : Tendsto (fun k : ℕ ↦ A (v k) / (v k) ^ (1 : ℝ)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun k ↦ ?_
      have hvk : 0 < v k := by dsimp only [v]; positivity
      dsimp only [A]
      rw [ite_eq_left hvk.le,
        show Real.sin (v k) = -1 by
          dsimp only [v]; rw [Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two],
        Real.rpow_one]; ring
    linarith [tendsto_nhds_unique (hL.comp hu_top) hu_val,
      tendsto_nhds_unique (hL.comp hv_top) hv_val]

/-- Discrete-atom `StieltjesFunction ℝ` supported on nonnegative atom locations `φ k` (`k ≥ 1`)
with weights `w k ≥ 0`, characterized by a right-continuous threshold inverse `ψ` satisfying
`k ≤ ψ x ↔ φ k ≤ x`. -/
noncomputable def stepDiracStieltjes (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (φ : ℕ → ℝ)
    (h_inv : ∃ ψ : ℝ → ℕ, (∀ x ≥ 0, ∀ k ≥ 1, k ≤ ψ x ↔ φ k ≤ x) ∧
      (∀ x ≥ 0, ∃ y > x, ∀ t ∈ Set.Ico x y, ψ t = ψ x)) : StieltjesFunction ℝ := by
  classical
  have hψ1 := h_inv.choose_spec.1; have hψ2 := h_inv.choose_spec.2
  refine ⟨fun t ↦ if 0 ≤ t then ∑ k ∈ Finset.Icc 1 (h_inv.choose t), w k else 0, ?_, ?_⟩
  · intro a b hab; dsimp only
    by_cases ha : 0 ≤ a
    · rw [ite_eq_left ha, ite_eq_left (ha.trans hab)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right ?_)
        fun k _ _ ↦ hw k
      by_cases h0 : h_inv.choose a = 0
      · omega
      · exact (hψ1 b (ha.trans hab) (h_inv.choose a) (by omega)).mpr
          (((hψ1 a ha (h_inv.choose a) (by omega)).mp le_rfl).trans hab)
    · rw [ite_eq_right ha]; split_ifs <;> [exact Finset.sum_nonneg fun k _ ↦ hw k; exact le_rfl]
  · intro x
    by_cases hx : 0 ≤ x
    · obtain ⟨y, hxy, hy⟩ := hψ2 x hx
      refine (continuousWithinAt_const
        (b := ∑ k ∈ Finset.Icc 1 (h_inv.choose x), w k))
        |>.congr_of_eventuallyEq ?_ (by rw [ite_eq_left hx])
      filter_upwards [Ico_mem_nhdsGE hxy] with t ht; rw [ite_eq_left (hx.trans ht.1), hy t ht]
    · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_
        (by rw [ite_eq_right hx])
      filter_upwards [Ico_mem_nhdsGE (not_le.mp hx)] with t ht; rw [ite_eq_right (not_le.mpr ht.2)]

/-- Evaluation of `stepDiracStieltjes` at `t : ℝ`. -/
lemma stepDiracStieltjes_apply (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (φ : ℕ → ℝ)
    (h_inv : ∃ ψ : ℝ → ℕ, (∀ x ≥ 0, ∀ k ≥ 1, k ≤ ψ x ↔ φ k ≤ x) ∧
      (∀ x ≥ 0, ∃ y > x, ∀ t ∈ Set.Ico x y, ψ t = ψ x)) (t : ℝ) :
    stepDiracStieltjes w hw φ h_inv t =
      if 0 ≤ t then ∑ k ∈ Finset.Icc 1 (h_inv.choose t), w k else 0 := by rfl

/-- Laplace–Stieltjes integrability and evaluation for `stepDiracStieltjes`. -/
lemma stepDiracStieltjes_laplace_eq (w : ℕ → ℝ) (hw : ∀ k, 0 ≤ w k) (φ : ℕ → ℝ)
    (hφ_nn : ∀ k ≥ 1, 0 ≤ φ k) (hφ_top : Tendsto φ atTop atTop)
    (h_inv : ∃ ψ : ℝ → ℕ, (∀ x ≥ 0, ∀ k ≥ 1, k ≤ ψ x ↔ φ k ≤ x) ∧
      (∀ x ≥ 0, ∃ y > x, ∀ t ∈ Set.Ico x y, ψ t = ψ x))
    {σ : ℝ} (hsum : Summable (fun k : ℕ ↦ if 1 ≤ k then w k * Real.exp (-σ * φ k) else 0)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t)) (Set.Ici 0)
      (stepDiracStieltjes w hw φ h_inv).measure ∧
    ∫ t in Set.Ici 0, Real.exp (-σ * t) ∂(stepDiracStieltjes w hw φ h_inv).measure =
      ∑' k : ℕ, if 1 ≤ k then w k * Real.exp (-σ * φ k) else 0 := by
  classical
  let B := stepDiracStieltjes w hw φ h_inv
  have hψ1 := h_inv.choose_spec.1
  let w' : ℕ → ℝ := fun k ↦ if 1 ≤ k then w k else 0
  have hw' (k : ℕ) : 0 ≤ w' k := by dsimp only [w']; split_ifs <;> [exact hw k; exact le_rfl]
  let ν : Measure ℝ := Measure.sum (fun k : ℕ ↦ ENNReal.ofReal (w' k) • Measure.dirac (φ k))
  have h_Ioc (a b : ℝ) (hab : a ≤ b) : B.measure (Set.Ioc a b) = ν (Set.Ioc a b) := by
    rw [StieltjesFunction.measure_Ioc, Measure.sum_apply _ measurableSet_Ioc]
    have h_dirac (k : ℕ) :
        (ENNReal.ofReal (w' k) • Measure.dirac (φ k)) (Set.Ioc a b) =
        ENNReal.ofReal (if φ k ∈ Set.Ioc a b then w' k else 0) := by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Ioc, Set.indicator_apply]
      split_ifs <;> simp
    simp_rw [h_dirac]
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_atTop.mp hφ_top (max b 0 + 1))
    let N : ℕ := max N₀ 2
    have h_vanish (k : ℕ) (hkN : N ≤ k) : (if φ k ∈ Set.Ioc a b then w' k else 0) = 0 := by
      have hgt : b < φ k := lt_of_le_of_lt (le_max_left b 0)
        (lt_of_lt_of_le (by linarith) (hN₀ k ((le_max_left N₀ 2).trans hkN)))
      rw [ite_eq_right (fun h ↦ not_le.mpr hgt h.2)]
    rw [tsum_eq_sum (s := Finset.range N) (fun k hk ↦ by
      rw [h_vanish k (by simpa using hk), ENNReal.ofReal_zero]),
      ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by split_ifs <;> [exact hw' k; exact le_rfl])]
    congr 1
    have h_part (x : ℝ) (hx : x ≤ b) :
        B x = ∑ k ∈ Finset.range N, if 1 ≤ k ∧ φ k ≤ x then w' k else 0 := by
      by_cases hx0 : 0 ≤ x
      · have hBx : B x = ∑ k ∈ Finset.Icc 1 (h_inv.choose x), w k := by
          dsimp only [B, stepDiracStieltjes]; rw [ite_eq_left hx0]
        rw [hBx]
        have hset : (Finset.range N).filter (fun k : ℕ ↦ 1 ≤ k ∧ φ k ≤ x) =
            Finset.Icc 1 (h_inv.choose x) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
          constructor
          · rintro ⟨_, hk1, hkφ⟩; exact ⟨hk1, (hψ1 x hx0 k hk1).mpr hkφ⟩
          · rintro ⟨hk1, hkψ⟩
            have hkφ : φ k ≤ x := (hψ1 x hx0 k hk1).mp hkψ
            have hkN : k < N := by
              by_contra! hge
              have := hN₀ k ((le_max_left N₀ 2).trans hge); linarith [le_max_left b 0]
            exact ⟨hkN, hk1, hkφ⟩
        rw [← Finset.sum_filter, hset]
        exact Finset.sum_congr rfl fun k hk ↦ by
          dsimp only [w']; rw [ite_eq_left (Finset.mem_Icc.mp hk).1]
      · have hBx : B x = 0 := by dsimp only [B, stepDiracStieltjes]; rw [ite_eq_right hx0]
        rw [hBx]; symm; refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hk
        · exfalso; linarith [not_le.mp hx0, hφ_nn k hk.1, hk.2]
        · rfl
    rw [h_part b le_rfl, h_part a hab, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk1 : 1 ≤ k
    · by_cases hkb : φ k ≤ b
      · by_cases hka : φ k ≤ a
        · rw [ite_eq_left ⟨hk1, hkb⟩, ite_eq_left ⟨hk1, hka⟩, sub_self,
            ite_eq_right (fun h ↦ not_le.mpr h.1 hka)]
        · rw [ite_eq_left ⟨hk1, hkb⟩, ite_eq_right (fun h ↦ hka h.2), sub_zero,
            ite_eq_left ⟨not_le.mp hka, hkb⟩]
      · rw [ite_eq_right (fun h ↦ hkb h.2), ite_eq_right (fun h ↦ hkb (h.2.trans hab)),
          sub_zero, ite_eq_right (fun h ↦ hkb h.2)]
    · have hw0 : w' k = 0 := by dsimp only [w']; rw [ite_eq_right hk1]
      rw [ite_eq_right (fun h ↦ hk1 h.1), ite_eq_right (fun h ↦ hk1 h.1),
        sub_zero, hw0, ite_id]
  have hB_meas : B.measure = ν := by
    have h_inter (a : ℝ) : {a} = ⋂ n : ℕ, Set.Ioc (a - ((n + 1 : ℕ) : ℝ)⁻¹) a := by
      ext x; constructor
      · rintro rfl; simp only [Set.mem_iInter, Set.mem_Ioc]
        exact fun n ↦ ⟨by linarith [show (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ by positivity], le_rfl⟩
      · intro hx; simp only [Set.mem_iInter, Set.mem_Ioc] at hx
        have hlim : Tendsto (fun n : ℕ ↦ a - ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 a) := by
          simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
        exact le_antisymm (hx 0).2 (le_of_tendsto' hlim fun n ↦ (hx n).1.le)
    have h_anti (a : ℝ) : Antitone (fun n : ℕ ↦ Set.Ioc (a - ((n + 1 : ℕ) : ℝ)⁻¹) a) :=
      fun m n hmn ↦ Set.Ioc_subset_Ioc_left (sub_le_sub_left
        (inv_anti₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))
          (by exact_mod_cast Nat.add_le_add_right hmn 1)) a)
    refine Measure.ext_of_Icc _ _ fun a b hab ↦ ?_
    have hun : Set.Icc a b = {a} ∪ Set.Ioc a b := by
      rw [← Set.Icc_self, Set.Icc_union_Ioc_eq_Icc le_rfl hab]
    have h_sing : B.measure {a} = ν {a} := by
      have h1 := (h_anti a).measure_iInter (μ := B.measure)
        (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) ⟨0, by simp [StieltjesFunction.measure_Ioc]⟩
      have h2 := (h_anti a).measure_iInter (μ := ν)
        (fun _ ↦ measurableSet_Ioc.nullMeasurableSet)
        ⟨0, by
          rw [← h_Ioc _ _ (sub_le_self a (by positivity))]; simp [StieltjesFunction.measure_Ioc]⟩
      rw [h_inter a, h1, h2]
      exact iInf_congr fun n ↦ h_Ioc _ _ (sub_le_self a (by positivity))
    rw [hun, measure_union (by simp) measurableSet_Ioc,
      measure_union (by simp) measurableSet_Ioc, h_sing, h_Ioc a b hab]
  have hterm (k : ℕ) : (ENNReal.ofReal (w' k)).toReal *
      (Set.Ici (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-σ * t)) (φ k) =
      if 1 ≤ k then w k * Real.exp (-σ * φ k) else 0 := by
    rw [ENNReal.toReal_ofReal (hw' k)]; dsimp only [w']
    by_cases hk1 : 1 ≤ k
    · rw [ite_eq_left hk1, ite_eq_left hk1,
        Set.indicator_of_mem (s := Set.Ici (0 : ℝ)) (hφ_nn k hk1)]
    · rw [ite_eq_right hk1, ite_eq_right hk1, zero_mul]
  have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t)) (Set.Ici 0) B.measure := by
    rw [← integrable_indicator_iff measurableSet_Ici, hB_meas]
    refine integrable_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top) (hsum.congr fun k ↦ ?_)
    have hnn : 0 ≤ (Set.Ici (0 : ℝ)).indicator (fun t : ℝ ↦ Real.exp (-σ * t)) (φ k) :=
      Set.indicator_apply_nonneg fun _ ↦ Real.exp_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]; exact (hterm k).symm
  refine ⟨hint, ?_⟩
  have hh : Integrable ((Set.Ici 0).indicator fun t : ℝ ↦ Real.exp (-σ * t)) ν := by
    rw [← hB_meas, integrable_indicator_iff measurableSet_Ici]; exact hint
  rw [← integral_indicator measurableSet_Ici, hB_meas, integral_sum_measure hh]
  exact tsum_congr fun k ↦
    by rw [integral_smul_measure, integral_dirac, smul_eq_mul, hterm k]

end PaperLib.MeasureTheory
