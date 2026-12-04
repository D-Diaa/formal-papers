module

public import PaperLib.Probability.LogSobolev.OttoReznikoffConditional

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Compact-Support LSI Reduction and Otto–Reznikoff Fisher/Lipschitz Sweep Bounds

This module establishes the compactly-supported test-function reduction and the two core
single-site sweep contraction inequalities used in
`PaperLib.Probability.LogSobolev.OttoReznikoff`:

1. **Bregman entropy–variance comparison and compactly-supported LSI reduction**: proves the sharp
   quadratic upper bound `entropyDefect t x ≤ (2 * a)⁻¹ * (x - t)^2` on `[a, ∞)`, deduces
   `μ.entropy g ≤ (2 * a)⁻¹ * variance g μ` for bounded observables bounded below by `a > 0`,
   and extends `LogSobolevInequality` from compactly supported `C^∞` functions to all admissible
   test functions (`LogSobolevInequality.of_hasCompactSupport`).
2. **`L²` Fisher-information sweep contraction (`condExpectSite_grad_sweep_le`)**: for
   `Pg = condExpectSite ν β H i g` with `0 < a ≤ g ≤ M_g`, sets
   `u k := √(∫ ‖D_k g‖² / g dμN)` and `v j := √(∫ ‖D_j Pg‖² / Pg dμN)`, proving
   `v j ≤ Matrix.sweepStepVec (Matrix.ottoReznikoff |β| lam κ) i u j`.
3. **Coordinatewise Lipschitz sweep contraction (`condExpectSite_lipschitz_sweep`)**: if
   `‖D_k g(x)‖ ≤ α k` uniformly in `x`, then
   `‖D_j Pg(x)‖ ≤ Matrix.sweepStepVec (Matrix.ottoReznikoff |β| lam κ) i α j`.

## Main declarations

* `MeasureTheory.Measure.entropyDefect_le_of_ge`,
  `MeasureTheory.Measure.entropy_le_variance_of_mem_Icc`,
  `MeasureTheory.Measure.LogSobolevInequality.of_hasCompactSupport`.
* `MeasureTheory.Measure.condExpectSite_grad_sweep_le`,
  `MeasureTheory.Measure.condExpectSite_lipschitz_sweep`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ContDiff ENNReal Matrix MatrixOrder NNReal Topology

namespace MeasureTheory.Measure

/-! ### Part 1: Entropy–variance comparison and compactly supported LSI reduction -/

section EntropyVarianceAndCompactSupport

/-- Quadratic upper bound for the Bregman entropy defect on `[a, ∞)` (`0 < a`):
`entropyDefect t x ≤ (2 * a)⁻¹ * (x - t) ^ 2` for all `a ≤ t` and `a ≤ x`. -/
theorem entropyDefect_le_of_ge {a t x : ℝ} (ha : 0 < a) (ht : a ≤ t) (hx : a ≤ x) :
    entropyDefect t x ≤ (2 * a)⁻¹ * (x - t) ^ 2 := by
  let f : ℝ → ℝ := fun u ↦ (2 * a)⁻¹ * (u - t) ^ 2 - entropyDefect t u
  have hderiv (u : ℝ) (hu : 0 < u) :
      HasDerivAt f ((u - t) / a - (Real.log u - Real.log t)) u := by
    have h1 : HasDerivAt (fun w ↦ (2 * a)⁻¹ * (w - t) ^ 2) ((u - t) / a) u := by
      have hp := ((hasDerivAt_id u).sub_const t).pow 2
      refine (hp.const_mul (2 * a)⁻¹).congr_deriv ?_
      simp only [Nat.cast_ofNat, id_eq, mul_one, Nat.add_one_sub_one, pow_one]
      field_simp [ha.ne']
    have h2 : HasDerivAt (fun w ↦ entropyDefect t w) (Real.log u - Real.log t) u := by
      have hmul : HasDerivAt (fun w ↦ w * Real.log w) (1 * Real.log u + u * u⁻¹) u :=
        (hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')
      have hlin := ((hasDerivAt_id u).mul_const (Real.log t)).add (hasDerivAt_id u)
      refine (((hmul.sub hlin).add_const t).congr_of_eventuallyEq (.of_forall fun w ↦ by
        simp [entropyDefect_apply]; ring)).congr_deriv ?_
      simp [mul_inv_cancel₀ hu.ne']
    exact (h1.sub h2).congr_of_eventuallyEq (.of_forall fun w ↦ by simp [f])
  have hft : f t = 0 := by simp [f]
  suffices 0 ≤ f x by dsimp [f] at this; linarith
  rcases le_total t x with htx | hxt
  · have hmono : MonotoneOn f (Ici t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici t) ?_ ?_ ?_
      · intro u hu
        exact (hderiv u (ha.trans_le (ht.trans hu))).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        exact (hderiv u (ha.trans_le (ht.trans hu.le))).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        have hu0 : 0 < u := ha.trans_le (ht.trans hu.le)
        have ht0 : 0 < t := ha.trans_le ht
        rw [(hderiv u hu0).deriv, sub_nonneg, ← Real.log_div hu0.ne' ht0.ne']
        have hlog := Real.log_le_sub_one_of_pos (div_pos hu0 ht0)
        have hsub : u / t - 1 = (u - t) / t := by field_simp [ht0.ne']
        rw [hsub] at hlog
        exact hlog.trans (div_le_div_of_nonneg_left (by linarith [mem_Ioi.mp hu]) ha ht)
    rw [← hft]; exact hmono (mem_Ici.mpr le_rfl) htx htx
  · have hanti : AntitoneOn f (Icc a t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a t) ?_ ?_ ?_
      · intro u hu
        exact (hderiv u (ha.trans_le hu.1)).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        exact (hderiv u (ha.trans hu.1)).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu0 : 0 < u := ha.trans hu.1
        have ht0 : 0 < t := ha.trans_le ht
        rw [(hderiv u hu0).deriv, sub_nonpos]
        have hlog := Real.log_le_sub_one_of_pos (div_pos ht0 hu0)
        have hsub : t / u - 1 = (t - u) / u := by field_simp [hu0.ne']
        rw [Real.log_div ht0.ne' hu0.ne', hsub] at hlog
        have hdiv : (t - u) / u ≤ (t - u) / a :=
          div_le_div_of_nonneg_left (by linarith [hu.2]) ha hu.1.le
        have hneg : (u - t) / a = -((t - u) / a) := by ring
        linarith
    rw [← hft]; exact hanti ⟨hx, hxt⟩ ⟨ht, le_rfl⟩ hxt

/-- **Uniformly positive bounded observable entropy–variance bound**: for any probability measure
`μ` and measurable function `g` with `a ≤ g x ≤ M` (`0 < a`),
`μ.entropy g ≤ (2 * a)⁻¹ * variance g μ`. -/
theorem entropy_le_variance_of_mem_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {g : α → ℝ} {a M : ℝ} (ha : 0 < a) (hg_meas : Measurable g)
    (hga : ∀ x, a ≤ g x) (hgM : ∀ x, g x ≤ M) :
    μ.entropy g ≤ (2 * a)⁻¹ * variance g μ := by
  have hbound : ∀ x, ‖g x‖ ≤ max |a| |M| := fun x ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have ha' := neg_abs_le a
    have hm' := le_abs_self M
    constructor <;> linarith [hga x, hgM x, le_max_left |a| |M|, le_max_right |a| |M|]
  have hg_int : Integrable g μ :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (max |a| |M|) (.of_forall hbound)
  have hg2 : MemLp g 2 μ :=
    MemLp.of_bound hg_meas.aestronglyMeasurable (max |a| |M|) (.of_forall hbound)
  have hglog : Integrable (fun x ↦ g x * Real.log (g x)) μ := by
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := a) (b := M)).exists_bound_of_continuousOn
      continuous_mul_log.continuousOn
    exact Integrable.of_bound (continuous_mul_log.measurable.comp hg_meas).aestronglyMeasurable K
      (.of_forall fun x ↦ hK _ ⟨hga x, hgM x⟩)
  set t : ℝ := ∫ x, g x ∂μ
  have ht_ge : a ≤ t := by
    have hconst : ∫ _, a ∂μ = a := by simp
    rw [← hconst]; exact integral_mono (integrable_const a) hg_int hga
  rw [entropy_eq_integral_entropyDefect hg_int hglog]
  have hvar_eq : variance g μ = ∫ x, (g x - t) ^ 2 ∂μ := by
    rw [variance_eq_sub hg2]
    have hsub_int : Integrable (fun x ↦ g x ^ 2 - 2 * t * g x) μ :=
      hg2.integrable_sq.sub (hg_int.const_mul (2 * t))
    have heq : ∫ x, (g x - t) ^ 2 ∂μ =
        ∫ x, g x ^ 2 ∂μ - ∫ x, (2 * t) * g x ∂μ + ∫ _, t ^ 2 ∂μ := by
      rw [← integral_sub hg2.integrable_sq (hg_int.const_mul (2 * t)),
        ← integral_add hsub_int (integrable_const _)]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
    rw [heq, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    change ∫ x, g x ^ 2 ∂μ - t ^ 2 = ∫ x, g x ^ 2 ∂μ - 2 * t * t + t ^ 2
    ring
  have hint_sq : Integrable (fun x ↦ (2 * a)⁻¹ * (g x - t) ^ 2) μ :=
    ((hg2.sub (memLp_const t)).integrable_sq).const_mul _
  calc ∫ x, entropyDefect t (g x) ∂μ
      ≤ ∫ x, (2 * a)⁻¹ * (g x - t) ^ 2 ∂μ :=
        integral_mono (integrable_entropyDefect hg_int hglog t) hint_sq
          fun x ↦ entropyDefect_le_of_ge ha ht_ge (hga x)
    _ = (2 * a)⁻¹ * ∫ x, (g x - t) ^ 2 ∂μ := integral_const_mul _ _
    _ = (2 * a)⁻¹ * variance g μ := by rw [hvar_eq]

private lemma tendsto_entropy_of_dominated_cond {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {g : ℕ → E → ℝ} {f b₁ b₂ : E → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (g n) μ)
    (hb₁ : Integrable b₁ μ) (hb₂ : Integrable b₂ μ)
    (h1 : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ b₁ x)
    (h2 : ∀ n, ∀ᵐ x ∂μ, ‖g n x * Real.log (g n x)‖ ≤ b₂ x)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ μ.entropy (g n)) atTop (𝓝 (μ.entropy f)) := by
  simp_rw [Measure.entropy_def]
  exact (tendsto_integral_of_dominated_convergence b₂
      (fun n ↦ continuous_mul_log.comp_aestronglyMeasurable (hm n)) hb₂ h2
      (ht.mono fun _ hx ↦ continuous_mul_log.continuousAt.tendsto.comp hx)).sub
    (continuous_mul_log.continuousAt.tendsto.comp
      (tendsto_integral_of_dominated_convergence b₁ hm hb₁ h1 ht))

private lemma abs_mul_log_le_of_le_cond {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    |a * Real.log a| ≤ |b * Real.log b| + 1 := by
  rcases le_or_gt a 1 with ha1 | ha1
  · have habs : |a * Real.log a| ≤ 1 := abs_le.mpr
      ⟨by linarith [Real.self_sub_one_le_mul_log ha],
       (mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos ha ha1)).trans zero_le_one⟩
    linarith [abs_nonneg (b * Real.log b)]
  · rw [abs_of_nonneg (mul_nonneg ha (Real.log_nonneg ha1.le)),
      abs_of_nonneg (mul_nonneg (ha.trans hab) (Real.log_nonneg (ha1.trans_le hab).le))]
    linarith [mul_le_mul hab (Real.log_le_log (zero_lt_one.trans ha1) hab)
      (Real.log_nonneg ha1.le) (ha.trans hab)]

private def satBumpCond (u : ℝ) : ℝ :=
  Real.smoothTransition (2 - u) * Real.smoothTransition (2 + u)

private def smoothSatCond (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, satBumpCond u

private lemma contDiff_satBumpCond : ContDiff ℝ ∞ satBumpCond :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private lemma hasDerivAt_smoothSatCond (t : ℝ) : HasDerivAt smoothSatCond (satBumpCond t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (contDiff_satBumpCond.continuous.intervalIntegrable 0 t)
    (contDiff_satBumpCond.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_satBumpCond.continuous.continuousAt

private lemma contDiff_smoothSatCond : ContDiff ℝ ∞ smoothSatCond :=
  contDiff_infty_iff_deriv.mpr ⟨fun t ↦ (hasDerivAt_smoothSatCond t).differentiableAt,
    by simpa [funext fun t ↦ (hasDerivAt_smoothSatCond t).deriv] using contDiff_satBumpCond⟩

private lemma satBumpCond_nonneg (u : ℝ) : 0 ≤ satBumpCond u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma satBumpCond_le_one (u : ℝ) : satBumpCond u ≤ 1 :=
  (mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma abs_smoothSatCond_le (t : ℝ) : |smoothSatCond t| ≤ min |t| 2 := by
  have hpos {s : ℝ} (hs : 0 ≤ s) : 0 ≤ smoothSatCond s ∧ smoothSatCond s ≤ min s 2 := by
    have hle {a : ℝ} (ha : 0 ≤ a) : smoothSatCond a ≤ a :=
      (intervalIntegral.integral_mono_on ha (contDiff_satBumpCond.continuous.intervalIntegrable 0 a)
        intervalIntegrable_const fun u _ ↦ satBumpCond_le_one u).trans_eq (by simp)
    refine ⟨intervalIntegral.integral_nonneg hs fun u _ ↦ satBumpCond_nonneg u,
      le_min (hle hs) ?_⟩
    rcases le_or_gt s 2 with hs2 | hs2
    · exact (hle hs).trans hs2
    · have hzero : ∫ u in (2 : ℝ)..s, satBumpCond u = 0 := by
        rw [intervalIntegral.integral_of_le hs2.le]
        exact setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ by
          simp [satBumpCond,
            Real.smoothTransition.zero_of_nonpos (by linarith [hu.1] : 2 - u ≤ 0)]
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (contDiff_satBumpCond.continuous.intervalIntegrable (μ := volume) 0 2)
        (contDiff_satBumpCond.continuous.intervalIntegrable (μ := volume) 2 s)
      change smoothSatCond 2 + ∫ u in (2 : ℝ)..s, satBumpCond u = smoothSatCond s at hsp
      rw [← hsp, hzero, add_zero]; exact hle zero_le_two
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg (hpos ht).1, abs_of_nonneg ht]; exact (hpos ht).2
  · have hev (u : ℝ) : satBumpCond (-u) = satBumpCond u := by
      simp [satBumpCond, sub_neg_eq_add, show 2 + -u = 2 - u by ring, mul_comm]
    have hodd : smoothSatCond t = -smoothSatCond (-t) := by
      have hc := intervalIntegral.integral_comp_neg (f := satBumpCond) (a := (0 : ℝ)) (b := t)
      simp only [neg_zero, hev] at hc
      rw [smoothSatCond, smoothSatCond, hc, intervalIntegral.integral_symm]
    rw [hodd, abs_neg, abs_of_nonneg (hpos (neg_nonneg.mpr ht)).1, abs_of_nonpos ht]
    exact (hpos (neg_nonneg.mpr ht)).2

private lemma smoothSatCond_eq_self {t : ℝ} (ht : |t| ≤ 1) : smoothSatCond t = t := by
  have h1 : ∀ u ∈ uIcc (0 : ℝ) t, satBumpCond u = 1 := fun u hu ↦ by
    have habs : |u| ≤ 1 := by
      rcases le_total 0 t with ht0 | ht0
      · rw [uIcc_of_le ht0] at hu
        exact abs_le.mpr ⟨by linarith [hu.1], hu.2.trans (abs_le.mp ht).2⟩
      · rw [uIcc_of_ge ht0] at hu
        exact abs_le.mpr ⟨(abs_le.mp ht).1.trans hu.1, by linarith [hu.2]⟩
    have hle := abs_le.mp habs
    simp [satBumpCond, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - u),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 + u)]
  rw [smoothSatCond, intervalIntegral.integral_congr h1]; simp

/-- **Compactly supported smooth test-function reduction for `LogSobolevInequality`**: on a
finite-dimensional real Borel normed space, if a probability measure `μ` satisfies the LSI with
constant `C ≥ 0` on all compactly supported `C^∞` functions, then `μ.LogSobolevInequality C`
holds globally. -/
theorem LogSobolevInequality.of_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C)
    (hcs : ∀ u : E → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      μ.entropy (fun x ↦ u x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂μ) :
    μ.LogSobolevInequality C := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbc : ContDiff ℝ ∞ (b : E → ℝ) := b.contDiff
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    (hbc.continuous_fderiv (by simp)).continuousOn
  let D₀ : ℝ := max D 0
  have hD₀_nn : 0 ≤ D₀ := le_max_right _ _
  have hD' (x : E) : ‖fderiv ℝ (b : E → ℝ) x‖ ≤ D₀ := by
    rcases le_or_gt ‖x‖ 2 with hx | hx
    · exact (hD x (Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hx))).trans
        (le_max_left _ _)
    · have hev : (b : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds
          (show x ∈ (Metric.closedBall (0 : E) 2)ᶜ by simpa [dist_zero_right] using hx))
          fun y hy ↦ b.zero_of_le_dist (by
            have hy' : 2 < ‖y‖ := by simpa [dist_zero_right] using hy
            simpa [dist_zero_right] using hy'.le)
      rw [hev.fderiv_eq]; simp [hD₀_nn]
  have hbdd_cutoff {g : E → ℝ} {M : ℝ} (hg : ContDiff ℝ ∞ g) (hM : ∀ x, |g x| ≤ M)
      (hdg : MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 μ) :
      μ.entropy (fun x ↦ g x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ := by
    have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
    let u : ℕ → E → ℝ := fun n x ↦ b (((n : ℝ) + 1)⁻¹ • x) * g x
    have hu_smooth (n : ℕ) : ContDiff ℝ ∞ (u n) :=
      (hbc.comp (contDiff_const.smul contDiff_id)).mul hg
    have hu_cs (n : ℕ) : HasCompactSupport (u n) :=
      (b.hasCompactSupport.comp_smul (by positivity : ((n : ℝ) + 1)⁻¹ ≠ 0)).mul_right
    have hu_bdd (n : ℕ) (x : E) : |u n x| ≤ M := by
      rw [abs_mul, abs_of_nonneg (b.nonneg' _)]
      exact (mul_le_mul b.le_one (hM x) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M ^ 2)).exists_bound_of_continuousOn
      continuous_mul_log.continuousOn
    have hlim_ent : Tendsto (fun n ↦ μ.entropy (fun x ↦ u n x ^ 2)) atTop
        (𝓝 (μ.entropy (fun x ↦ g x ^ 2))) :=
      tendsto_entropy_of_dominated_cond
        (fun n ↦ (show Continuous fun x ↦ u n x ^ 2 from
          (hu_smooth n).continuous.pow 2).aestronglyMeasurable)
        (integrable_const (M ^ 2)) (integrable_const K)
        (fun n ↦ .of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg hM_nn] using hu_bdd n x))
        (fun n ↦ .of_forall fun x ↦ hK _ ⟨sq_nonneg _,
          sq_le_sq.mpr (by simpa [abs_of_nonneg hM_nn] using hu_bdd n x)⟩)
        (.of_forall fun x ↦ by
          refine Tendsto.pow (tendsto_const_nhds.congr' ?_) 2
          have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 (0 : E)) := by
            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
          filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : E) one_pos)] with n hn
          simp [u, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hn)])
    have hdu_eq (n : ℕ) (x : E) : fderiv ℝ (u n) x =
        g x • (((n : ℝ) + 1)⁻¹ • fderiv ℝ (b : E → ℝ) (((n : ℝ) + 1)⁻¹ • x)) +
          b (((n : ℝ) + 1)⁻¹ • x) • fderiv ℝ g x := by
      have h1 : HasFDerivAt (fun z : E ↦ b (((n : ℝ) + 1)⁻¹ • z))
          (((n : ℝ) + 1)⁻¹ • fderiv ℝ (b : E → ℝ) (((n : ℝ) + 1)⁻¹ • x)) x :=
        ((hbc.differentiable (by simp) _).hasFDerivAt.comp x
          ((hasFDerivAt_id x).const_smul ((n : ℝ) + 1)⁻¹)).congr_fderiv (by ext v; simp)
      change fderiv ℝ ((fun z ↦ b (((n : ℝ) + 1)⁻¹ • z)) * g) x = _
      rw [(h1.mul (hg.differentiable (by simp) x).hasFDerivAt).fderiv, add_comm]
    have hlim_en : Tendsto (fun n ↦ 2 * C * ∫ x, ‖fderiv ℝ (u n) x‖ ^ 2 ∂μ) atTop
        (𝓝 (2 * C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ)) := by
      refine (tendsto_integral_of_dominated_convergence
        (fun x ↦ 2 * (D₀ * M) ^ 2 + 2 * ‖fderiv ℝ g x‖ ^ 2)
        (fun n ↦ (show Continuous fun x ↦ ‖fderiv ℝ (u n) x‖ ^ 2 from
          ((hu_smooth n).continuous_fderiv (by simp)).norm.pow 2).aestronglyMeasurable)
        ((integrable_const _).add (hdg.integrable_sq.const_mul 2))
        (fun n ↦ .of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hdu_eq n x]
          have hinv : |((n : ℝ) + 1)⁻¹| ≤ 1 := by
            rw [abs_of_pos (by positivity), inv_le_one₀ (by positivity)]
            linarith [Nat.cast_nonneg (α := ℝ) n]
          have ha :
              ‖g x • (((n : ℝ) + 1)⁻¹ •
                fderiv ℝ (b : E → ℝ) (((n : ℝ) + 1)⁻¹ • x))‖ ≤ D₀ * M := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
            calc |g x| *
                  (|((n : ℝ) + 1)⁻¹| *
                    ‖fderiv ℝ (b : E → ℝ) (((n : ℝ) + 1)⁻¹ • x)‖)
                ≤ M * (1 * D₀) := mul_le_mul (hM x)
                  (mul_le_mul hinv (hD' _) (norm_nonneg _) zero_le_one) (by positivity) hM_nn
              _ = D₀ * M := by ring
          have hb :
              ‖b (((n : ℝ) + 1)⁻¹ • x) • fderiv ℝ g x‖ ≤ ‖fderiv ℝ g x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (b.nonneg' _)]
            exact (mul_le_mul_of_nonneg_right b.le_one (norm_nonneg _)).trans_eq (one_mul _)
          calc ‖g x • (((n : ℝ) + 1)⁻¹ •
                  fderiv ℝ (b : E → ℝ) (((n : ℝ) + 1)⁻¹ • x)) +
                b (((n : ℝ) + 1)⁻¹ • x) • fderiv ℝ g x‖ ^ 2
              ≤ (D₀ * M + ‖fderiv ℝ g x‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add ha hb)) 2
            _ ≤ 2 * (D₀ * M) ^ 2 + 2 * ‖fderiv ℝ g x‖ ^ 2 := by
                nlinarith [sq_nonneg (D₀ * M - ‖fderiv ℝ g x‖)])
        (.of_forall fun x ↦ by
          refine Tendsto.pow (tendsto_const_nhds.congr' ?_) 2
          have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ • x) atTop (𝓝 (0 : E)) := by
            simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const x
          filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : E) one_pos)] with n hn
          have h1' : fderiv ℝ (b : E → ℝ) (((n : ℝ) + 1)⁻¹ • x) = 0 := by
            have hev :
                (b : E → ℝ) =ᶠ[𝓝 (((n : ℝ) + 1)⁻¹ • x)] fun _ ↦ (1 : ℝ) :=
              Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hn) fun y hy ↦
                b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
            rw [hev.fderiv_eq]; simp
          simp [hdu_eq n x, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hn),
            h1'])).const_mul (2 * C)
    exact le_of_tendsto_of_tendsto' hlim_ent hlim_en fun n ↦ hcs (u n) (hu_smooth n) (hu_cs n)
  rw [LogSobolevInequality_def]; intro f hf hdf hf2 hf2log
  let g : ℕ → E → ℝ := fun n x ↦ ((n : ℝ) + 1) * smoothSatCond (f x / ((n : ℝ) + 1))
  have hg_smooth (n : ℕ) : ContDiff ℝ ∞ (g n) :=
    contDiff_const.mul (contDiff_smoothSatCond.comp (hf.div_const _))
  have hg_bdd (n : ℕ) (x : E) : |g n x| ≤ 2 * ((n : ℝ) + 1) := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [g]; rw [abs_mul, abs_of_pos hn, mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_smoothSatCond_le _).trans (min_le_right _ _)) hn.le
  have hg_abs_le (n : ℕ) (x : E) : |g n x| ≤ |f x| := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [g]; rw [abs_mul, abs_of_pos hn]
    exact (mul_le_mul_of_nonneg_left ((abs_smoothSatCond_le _).trans (min_le_left _ _))
      hn.le).trans_eq (by rw [abs_div, abs_of_pos hn, mul_div_cancel₀ _ hn.ne'])
  have hg_deriv_le (n : ℕ) (x : E) : ‖fderiv ℝ (g n) x‖ ≤ ‖fderiv ℝ f x‖ := by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    let α : E → ℝ := (((n : ℝ) + 1)⁻¹ : ℝ) • f
    have hf_at : DifferentiableAt ℝ f x := hf.differentiable (by simp) x
    have hα_at : DifferentiableAt ℝ α x := hf_at.const_smul (((n : ℝ) + 1)⁻¹ : ℝ)
    have hsat_at : DifferentiableAt ℝ smoothSatCond (α x) :=
      contDiff_smoothSatCond.differentiable (by simp) (α x)
    have heq : g n = ((n : ℝ) + 1) • (smoothSatCond ∘ α) := by
      ext y; simp [g, α, div_eq_inv_mul]
    have hsat_fd : fderiv ℝ smoothSatCond (α x) =
        satBumpCond (α x) • ContinuousLinearMap.id ℝ ℝ := by
      rw [(hasDerivAt_smoothSatCond (α x)).hasFDerivAt.fderiv]
      exact ContinuousLinearMap.ext_ring (by simp)
    rw [heq, fderiv_const_smul (hsat_at.comp x hα_at), fderiv_comp x hsat_at hα_at, hsat_fd,
      show α = (((n : ℝ) + 1)⁻¹ : ℝ) • f from rfl, fderiv_const_smul hf_at,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp, norm_smul, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn,
      abs_of_pos (inv_pos.mpr hn), abs_of_nonneg (satBumpCond_nonneg _),
      show ((n : ℝ) + 1) * (satBumpCond (α x) * (((n : ℝ) + 1)⁻¹ * ‖fderiv ℝ f x‖)) =
        satBumpCond (α x) * ‖fderiv ℝ f x‖ by field_simp [hn.ne']]
    exact (mul_le_mul_of_nonneg_right (satBumpCond_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
  have hgn_tend (x : E) : Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|f x|⌉₊] with n hn
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have habs : |f x / ((n : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_of_pos hnpos, div_le_one hnpos]
      linarith [(Nat.le_ceil |f x|).trans (Nat.cast_le.mpr hn)]
    simp [g, smoothSatCond_eq_self habs, mul_div_cancel₀ _ hnpos.ne']
  have hstep (n : ℕ) :
      μ.entropy (fun x ↦ g n x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
    have hdg_n : MemLp (fun x ↦ ‖fderiv ℝ (g n) x‖) 2 μ :=
      hdf.mono' ((hg_smooth n).continuous_fderiv (by simp)).norm.aestronglyMeasurable (.of_forall
        fun x ↦ by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hg_deriv_le n x)
    calc μ.entropy (fun x ↦ g n x ^ 2)
        ≤ 2 * C * ∫ x, ‖fderiv ℝ (g n) x‖ ^ 2 ∂μ :=
          hbdd_cutoff (hg_smooth n) (hg_bdd n) hdg_n
      _ ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left (integral_mono hdg_n.integrable_sq hdf.integrable_sq fun x ↦
            pow_le_pow_left₀ (norm_nonneg _) (hg_deriv_le n x) 2) (by positivity)
  refine le_of_tendsto (tendsto_entropy_of_dominated_cond
    (show ∀ n, AEStronglyMeasurable (fun x ↦ g n x ^ 2) μ from
      fun n ↦ (show Continuous fun x ↦ g n x ^ 2 from
        (hg_smooth n).continuous.pow 2).aestronglyMeasurable)
    hf2 (hf2log.abs.add (integrable_const 1))
    (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (f x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le n x) 2)
    (fun n ↦ .of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_mul_log_le_of_le_cond (sq_nonneg _) (by
        rw [← sq_abs, ← sq_abs (f x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hg_abs_le n x) 2))
    (.of_forall fun x ↦ (hgn_tend x).pow 2)) (.of_forall hstep)

end EntropyVarianceAndCompactSupport

/-! ### Part 2: Fisher-information and Lipschitz sweep contraction bounds -/

section SweepContractions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def singleCLMSweep {N : ℕ} (i : Fin N) : E →L[ℝ] (Fin N → E) :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦ Function.update 0 i v
       map_add' := fun x y ↦ by ext k; by_cases hk : k = i <;> simp [hk]
       map_smul' := fun c v ↦ by ext k; by_cases hk : k = i <;> simp [hk] } :
      E →ₗ[ℝ] (Fin N → E))
    1 (fun v ↦ by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun k ↦ by
        by_cases hk : k = i <;> simp [hk])

private lemma singleCLMSweep_apply {N : ℕ} (i : Fin N) (v : E) :
    singleCLMSweep (E := E) i v = Pi.single i v := by
  ext k; by_cases hk : k = i <;> simp [singleCLMSweep, hk]

private lemma norm_singleCLMSweep_le {N : ℕ} (i : Fin N) :
    ‖singleCLMSweep (N := N) (E := E) i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma continuous_update_sweep {N : ℕ} (x : Fin N → E) (i : Fin N) :
    Continuous (fun y : E ↦ Function.update x i y) := by
  have heq : (fun y : E ↦ Function.update x i y) =
      fun y ↦ Function.update x i 0 + singleCLMSweep i y := by
    ext y k; by_cases hk : k = i <;> simp [hk, singleCLMSweep_apply]
  rw [heq]; exact continuous_const.add (singleCLMSweep i).continuous

private lemma contDiff_update_sweep {N : ℕ} (x : Fin N → E) (i : Fin N) :
    ContDiff ℝ 1 (fun y : E ↦ Function.update x i y) := by
  have heq : (fun y : E ↦ Function.update x i y) =
      fun y ↦ Function.update x i 0 + singleCLMSweep i y := by
    ext y k; by_cases hk : k = i <;> simp [hk, singleCLMSweep_apply]
  rw [heq]
  exact contDiff_const.add ((singleCLMSweep (N := N) (E := E) i).contDiff.of_le le_top)

private lemma hasFDerivAt_update_sweep {N : ℕ} (x : Fin N → E) (i : Fin N) (y : E) :
    HasFDerivAt (fun z ↦ Function.update x i z) (singleCLMSweep i) y := by
  have heq : (fun z ↦ Function.update x i z) =
      fun z ↦ Function.update x i 0 + singleCLMSweep i z := by
    ext z k; by_cases hk : k = i <;> simp [hk, singleCLMSweep_apply]
  rw [heq]
  exact ((singleCLMSweep i).hasFDerivAt.const_add (Function.update x i 0))

private lemma fderiv_update_sweep_eq {N : ℕ} {f : (Fin N → E) → ℝ}
    (hf : Differentiable ℝ f) (x : Fin N → E) (i : Fin N) (y : E) :
    fderiv ℝ (fun z ↦ f (Function.update x i z)) y =
      (fderiv ℝ f (Function.update x i y)).comp (singleCLMSweep i) :=
  ((hf (Function.update x i y)).hasFDerivAt.comp y (hasFDerivAt_update_sweep x i y)).fderiv

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma neZero_measurePi_sweep [MeasurableSpace E] {N : ℕ} (ν : Fin N → Measure E)
    [∀ i, SigmaFinite (ν i)] [∀ i, NeZero (ν i)] : NeZero (Measure.pi ν) :=
  ⟨fun h ↦ by
    have hu : (Measure.pi ν) univ = 0 := by simp [h]
    rw [Measure.pi_univ] at hu
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hu
    exact Measure.measure_univ_ne_zero.mpr (NeZero.ne (ν i)) hi⟩

private lemma l2_add_const_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X Y : α → ℝ} (hXm : AEStronglyMeasurable X μ) (hYm : AEStronglyMeasurable Y μ)
    (hX : Integrable (fun x ↦ X x ^ 2) μ) (hY : Integrable (fun x ↦ Y x ^ 2) μ)
    (hXY : Integrable (fun x ↦ X x * Y x) μ) (c : ℝ) (hc : 0 ≤ c) :
    Real.sqrt (∫ x, (X x + c * Y x) ^ 2 ∂μ) ≤
      Real.sqrt (∫ x, X x ^ 2 ∂μ) + c * Real.sqrt (∫ x, Y x ^ 2 ∂μ) := by
  have hX2 : MemLp X 2 μ := (memLp_two_iff_integrable_sq hXm).mpr hX
  have hY2 : MemLp Y 2 μ := (memLp_two_iff_integrable_sq hYm).mpr hY
  have hsq_cs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hX2 hY2
  have hcs : ∫ x, X x * Y x ∂μ ≤
      Real.sqrt (∫ x, X x ^ 2 ∂μ) * Real.sqrt (∫ x, Y x ^ 2 ∂μ) := by
    calc ∫ x, X x * Y x ∂μ ≤ |∫ x, X x * Y x ∂μ| := le_abs_self _
      _ = Real.sqrt ((∫ x, X x * Y x ∂μ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∫ x, X x ^ 2 ∂μ) * ∫ x, Y x ^ 2 ∂μ) := Real.sqrt_le_sqrt hsq_cs
      _ = Real.sqrt (∫ x, X x ^ 2 ∂μ) * Real.sqrt (∫ x, Y x ^ 2 ∂μ) :=
          Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _) _
  have hsq : ∫ x, (X x + c * Y x) ^ 2 ∂μ ≤
      (Real.sqrt (∫ x, X x ^ 2 ∂μ) + c * Real.sqrt (∫ x, Y x ^ 2 ∂μ)) ^ 2 := by
    have hsub1 : Integrable (fun x ↦ X x ^ 2 + 2 * c * (X x * Y x)) μ :=
      hX.add (hXY.const_mul (2 * c))
    have heq : ∫ x, (X x + c * Y x) ^ 2 ∂μ =
        ∫ x, X x ^ 2 ∂μ + ∫ x, (2 * c) * (X x * Y x) ∂μ +
          ∫ x, c ^ 2 * Y x ^ 2 ∂μ := by
      rw [← integral_add hX (hXY.const_mul (2 * c)),
        ← integral_add hsub1 (hY.const_mul (c ^ 2))]
      exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
    rw [heq, integral_const_mul, integral_const_mul, add_sq, mul_pow,
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * c)]
  calc Real.sqrt (∫ x, (X x + c * Y x) ^ 2 ∂μ)
      ≤ Real.sqrt
          ((Real.sqrt (∫ x, X x ^ 2 ∂μ) + c * Real.sqrt (∫ x, Y x ^ 2 ∂μ)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∫ x, X x ^ 2 ∂μ) + c * Real.sqrt (∫ x, Y x ^ 2 ∂μ) :=
        Real.sqrt_sq (by positivity)

/-- **`L²` Fisher-information sweep contraction bound**: for `Pg = condExpectSite ν β H i g`
with `0 < a ≤ g ≤ M_g`, `u k := √(∫ x, ‖D_k g(x)‖² / g(x) dμN)` and
`v j := √(∫ x, ‖D_j Pg(x)‖² / Pg(x) dμN)`, we have
`v j ≤ Matrix.sweepStepVec (Matrix.ottoReznikoff |β| lam κ) i u j` for every `j`. -/
theorem condExpectSite_grad_sweep_le [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} (ν : Fin N → Measure E)
    [∀ i, SigmaFinite (ν i)] [∀ i, NeZero (ν i)] (β : ℝ) {H : (Fin N → E) → ℝ}
    (hH : ContDiff ℝ 2 H)
    (hH_int : Integrable (fun x ↦ Real.exp (-β * H x)) (Measure.pi ν))
    (hcond_int : ∀ (i : Fin N) (x : Fin N → E),
      Integrable (fun y ↦ Real.exp (-β * H (Function.update x i y))) (ν i))
    {κ : Fin N → Fin N → ℝ}
    (hκ_nn : ∀ i j, 0 ≤ κ i j) (hκ_sym : ∀ i j, κ i j = κ j i)
    (hcross : ∀ (x : Fin N → E) (i j : Fin N), i ≠ j → ∀ u v : E,
      ‖fderiv ℝ (fderiv ℝ H) x (Pi.single i u) (Pi.single j v)‖ ≤
        κ i j * ‖u‖ * ‖v‖)
    {i : Fin N} {lam : Fin N → ℝ} (hlam : ∀ k, 0 < lam k)
    (hLSI : ∀ x : Fin N → E, (condGibbs ν β H i x).LogSobolevInequality (lam i)⁻¹)
    {g : (Fin N → E) → ℝ} (hg : ContDiff ℝ 1 g) {a M_g B_g : ℝ} (ha : 0 < a)
    (hga : ∀ x, a ≤ g x) (hgM : ∀ x, g x ≤ M_g)
    (hdg_bdd : ∀ x, ‖fderiv ℝ g x‖ ≤ B_g) (j : Fin N) :
    let μN := (Measure.pi ν).tilted (fun x ↦ -β * H x)
    let Pg := condExpectSite ν β H i g
    let u : Fin N → ℝ := fun k ↦
      Real.sqrt
        (∫ x, ‖fderiv ℝ (fun z ↦ g (Function.update x k z)) (x k)‖ ^ 2 / g x ∂μN)
    Real.sqrt
        (∫ x, ‖fderiv ℝ (fun z ↦ Pg (Function.update x j z)) (x j)‖ ^ 2 / Pg x ∂μN) ≤
      Matrix.sweepStepVec (Matrix.ottoReznikoff |β| lam κ) i u j := by
  intro μN Pg u
  have : NeZero (Measure.pi ν) := neZero_measurePi_sweep ν
  have : IsProbabilityMeasure μN := isProbabilityMeasure_tilted hH_int
  have hB_nn : 0 ≤ B_g := (norm_nonneg _).trans (hdg_bdd 0)
  obtain ⟨hPg_c1, hPg_fd⟩ :=
    condExpectSite_contDiff_one ν β hH hcond_int hκ_nn hκ_sym hcross
    (hlam i) hLSI hg (M_g := max |a| |M_g|) (fun x ↦ by
      rw [abs_of_pos (ha.trans_le (hga x))]
      exact (hgM x).trans ((le_abs_self M_g).trans (le_max_right _ _))) hdg_bdd
  have hPg_mem (x : Fin N → E) : Pg x ∈ Icc a M_g :=
    condExpectSite_mem_Icc (fun z ↦ isProbabilityMeasure_condGibbs ν β H i z (hcond_int i z))
      hg.continuous.measurable hga hgM x
  by_cases hji : j = i
  · subst j
    have hzero (x : Fin N → E) : fderiv ℝ (fun z ↦ Pg (Function.update x i z)) (x i) = 0 := by
      rw [fderiv_update_sweep_eq (hPg_c1.differentiable one_ne_zero) x i (x i),
        Function.update_eq_self]
      ext w
      have hupd0 : Function.update (Pi.single i w : Fin N → E) i 0 = 0 := by
        ext k; by_cases hk : k = i <;> simp [hk]
      rw [ContinuousLinearMap.comp_apply, singleCLMSweep_apply, hPg_fd x (Pi.single i w), hupd0]
      simp
    simp [hzero]
  · have hij : i ≠ j := Ne.symm hji
    have hPg_pos (x : Fin N → E) : 0 < Pg x := ha.trans_le (hPg_mem x).1
    let F : Fin N → (Fin N → E) → ℝ := fun k x ↦
      ‖fderiv ℝ (fun z ↦ g (Function.update x k z)) (x k)‖ ^ 2 / g x
    have hF_cont (k : Fin N) : Continuous (F k) := by
      have heq : F k = fun x ↦ ‖(fderiv ℝ g x).comp (singleCLMSweep k)‖ ^ 2 / g x := by
        ext x; dsimp only [F]
        rw [fderiv_update_sweep_eq (hg.differentiable one_ne_zero) x k (x k),
          Function.update_eq_self]
      rw [heq]
      exact (((hg.continuous_fderiv one_ne_zero).clm_comp continuous_const).norm.pow 2).div
        hg.continuous fun x ↦ (ha.trans_le (hga x)).ne'
    have hF_nn (k : Fin N) (x : Fin N → E) : 0 ≤ F k x :=
      div_nonneg (sq_nonneg _) (ha.trans_le (hga x)).le
    have hF_bdd (k : Fin N) (x : Fin N → E) : F k x ≤ B_g ^ 2 / a := by
      have hdn : ‖fderiv ℝ (fun z ↦ g (Function.update x k z)) (x k)‖ ≤ B_g := by
        rw [fderiv_update_sweep_eq (hg.differentiable one_ne_zero) x k (x k),
          Function.update_eq_self]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul_of_nonneg_left (norm_singleCLMSweep_le k) (norm_nonneg _)).trans_eq
            (mul_one _) |>.trans (hdg_bdd x))
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hdn 2) ha (hga x)
    let X : (Fin N → E) → ℝ := fun x ↦ Real.sqrt (condExpectSite ν β H i (F j) x)
    let Y : (Fin N → E) → ℝ := fun x ↦ Real.sqrt (condExpectSite ν β H i (F i) x)
    have hpt (x : Fin N → E) :
        Real.sqrt (‖fderiv ℝ (fun z ↦ Pg (Function.update x j z)) (x j)‖ ^ 2 / Pg x) ≤
          X x + (|β| * κ i j / lam i) * Y x := by
      have : IsProbabilityMeasure (condGibbs ν β H i x) :=
        isProbabilityMeasure_condGibbs ν β H i x (hcond_int i x)
      have hdn_le : ‖fderiv ℝ (fun z ↦ Pg (Function.update x j z)) (x j)‖ ≤
          Real.sqrt (Pg x) * (X x + (|β| * κ i j / lam i) * Y x) := by
        rw [fderiv_update_sweep_eq (hPg_c1.differentiable one_ne_zero) x j (x j),
          Function.update_eq_self]
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _)
          (add_nonneg (Real.sqrt_nonneg _)
            (mul_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (hκ_nn i j)) (hlam i).le)
              (Real.sqrt_nonneg _))))
          fun w ↦ ?_
        have hupd_single :
            Function.update (Pi.single j w : Fin N → E) i 0 = Pi.single j w := by
          ext k; by_cases hk : k = i <;> simp [hk, hji]
        rw [ContinuousLinearMap.comp_apply, singleCLMSweep_apply, hPg_fd x (Pi.single j w),
          hupd_single]
        have hg_c : Integrable (fun y ↦ g (Function.update x i y)) (condGibbs ν β H i x) :=
          Integrable.of_bound
            (hg.continuous.comp (continuous_update_sweep x i)).aestronglyMeasurable
            (max |a| |M_g|) (.of_forall fun y ↦ by
              rw [Real.norm_eq_abs, abs_of_pos (ha.trans_le (hga _))]
              exact (hgM _).trans ((le_abs_self M_g).trans (le_max_right _ _)))
        have hterm1 : |∫ y, fderiv ℝ g (Function.update x i y) (Pi.single j w)
            ∂condGibbs ν β H i x| ≤ Real.sqrt (Pg x) * X x * ‖w‖ := by
          have hFj_int :
              Integrable (fun y ↦ F j (Function.update x i y)) (condGibbs ν β H i x) :=
            Integrable.of_bound
              ((hF_cont j).comp (continuous_update_sweep x i)).aestronglyMeasurable
              (B_g ^ 2 / a) (.of_forall fun y ↦ by
                rw [Real.norm_of_nonneg (hF_nn j _)]; exact hF_bdd j _)
          have hfd_int : Integrable (fun y ↦
              ‖fderiv ℝ g (Function.update x i y) (Pi.single j w)‖) (condGibbs ν β H i x) :=
            Integrable.of_bound ((((hg.continuous_fderiv one_ne_zero).comp
              (continuous_update_sweep x i)).clm_apply continuous_const).norm).aestronglyMeasurable
              (B_g * ‖w‖) (.of_forall fun y ↦ by
                rw [Real.norm_of_nonneg (norm_nonneg _)]
                exact (fderiv ℝ g _).le_opNorm (Pi.single j w) |>.trans
                  (by simp only [Pi.norm_single]
                      exact mul_le_mul_of_nonneg_right (hdg_bdd _) (norm_nonneg _)))
          let A : E → ℝ := fun y ↦ Real.sqrt (g (Function.update x i y))
          let B : E → ℝ := fun y ↦
            ‖fderiv ℝ g (Function.update x i y) (Pi.single j w)‖ /
              Real.sqrt (g (Function.update x i y))
          have hA_sq : Integrable (fun y ↦ A y ^ 2) (condGibbs ν β H i x) :=
            hg_c.congr (.of_forall fun y ↦ (Real.sq_sqrt (ha.trans_le (hga _)).le).symm)
          have hle_j (y : E) : ‖fderiv ℝ g (Function.update x i y) (Pi.single j w)‖ ≤
              ‖fderiv ℝ (fun z ↦ g (Function.update (Function.update x i y) j z))
                (Function.update x i y j)‖ * ‖w‖ := by
            rw [fderiv_update_sweep_eq (hg.differentiable one_ne_zero)
              (Function.update x i y) j _, Function.update_eq_self]
            simpa [singleCLMSweep_apply] using
              ((fderiv ℝ g (Function.update x i y)).comp (singleCLMSweep j)).le_opNorm w
          have hB_sq : Integrable (fun y ↦ B y ^ 2) (condGibbs ν β H i x) :=
            (hFj_int.const_mul (‖w‖ ^ 2)).mono'
              (((((hg.continuous_fderiv one_ne_zero).comp (continuous_update_sweep x i)).clm_apply
                continuous_const).norm.div
                (Real.continuous_sqrt.comp (hg.continuous.comp (continuous_update_sweep x i)))
                fun y ↦ (Real.sqrt_pos.mpr (ha.trans_le (hga _))).ne').pow 2).aestronglyMeasurable
              (.of_forall fun y ↦ by
                rw [Real.norm_of_nonneg (sq_nonneg _), div_pow,
                  Real.sq_sqrt (ha.trans_le (hga _)).le]
                have hsq_le : ‖fderiv ℝ g (Function.update x i y) (Pi.single j w)‖ ^ 2 ≤
                    ‖w‖ ^ 2 *
                      ‖fderiv ℝ (fun z ↦ g (Function.update (Function.update x i y) j z))
                        (Function.update x i y j)‖ ^ 2 := by
                  rw [mul_comm (‖w‖ ^ 2)]
                  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hle_j y) 2
                calc ‖fderiv ℝ g (Function.update x i y) (Pi.single j w)‖ ^ 2 /
                        g (Function.update x i y)
                    ≤ (‖w‖ ^ 2 *
                        ‖fderiv ℝ (fun z ↦ g (Function.update (Function.update x i y) j z))
                          (Function.update x i y j)‖ ^ 2) / g (Function.update x i y) :=
                      div_le_div_of_nonneg_right hsq_le (ha.trans_le (hga _)).le
                  _ = ‖w‖ ^ 2 * F j (Function.update x i y) := by dsimp [F]; ring)
          have hAB : Integrable (fun y ↦ A y * B y) (condGibbs ν β H i x) :=
            hfd_int.congr (.of_forall fun y ↦ by
              dsimp [A, B]; rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (ha.trans_le (hga _))).ne'])
          have hA2 : MemLp A 2 (condGibbs ν β H i x) :=
            (memLp_two_iff_integrable_sq ((Real.continuous_sqrt.comp (hg.continuous.comp
              (continuous_update_sweep x i))).aestronglyMeasurable)).mpr hA_sq
          have hB2 : MemLp B 2 (condGibbs ν β H i x) :=
            (memLp_two_iff_integrable_sq (((((hg.continuous_fderiv one_ne_zero).comp
              (continuous_update_sweep x i)).clm_apply continuous_const).norm.div
              (Real.continuous_sqrt.comp (hg.continuous.comp (continuous_update_sweep x i)))
              fun y ↦ (Real.sqrt_pos.mpr
                (ha.trans_le (hga _))).ne')).aestronglyMeasurable).mpr hB_sq
          have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hA2 hB2
          have hAB_eq : ∫ y, A y * B y ∂condGibbs ν β H i x =
              ∫ y, ‖fderiv ℝ g (Function.update x i y) (Pi.single j w)‖
                ∂condGibbs ν β H i x :=
            integral_congr_ae (.of_forall fun y ↦ by
              dsimp [A, B]; rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr (ha.trans_le (hga _))).ne'])
          have hA_eq : ∫ y, A y ^ 2 ∂condGibbs ν β H i x = Pg x := by
            dsimp only [Pg]; rw [condExpectSite_def]
            exact integral_congr_ae (.of_forall fun y ↦ Real.sq_sqrt (ha.trans_le (hga _)).le)
          have hB_le : ∫ y, B y ^ 2 ∂condGibbs ν β H i x ≤ ‖w‖ ^ 2 * X x ^ 2 := by
            have heq : ‖w‖ ^ 2 * X x ^ 2 =
                ∫ y, ‖w‖ ^ 2 * F j (Function.update x i y) ∂condGibbs ν β H i x := by
              rw [integral_const_mul]; dsimp only [X]; rw [condExpectSite_def]
              rw [Real.sq_sqrt (integral_nonneg fun y ↦ hF_nn j _)]
            rw [heq]
            refine integral_mono hB_sq (hFj_int.const_mul _) fun y ↦ ?_
            dsimp [B, F]
            rw [div_pow, Real.sq_sqrt (ha.trans_le (hga _)).le, mul_div_assoc']
            refine div_le_div_of_nonneg_right ?_ (ha.trans_le (hga _)).le
            rw [mul_comm (‖w‖ ^ 2)]
            simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hle_j y) 2
          calc |∫ y, fderiv ℝ g (Function.update x i y) (Pi.single j w)
                  ∂condGibbs ν β H i x|
              ≤ ∫ y, ‖fderiv ℝ g (Function.update x i y) (Pi.single j w)‖
                  ∂condGibbs ν β H i x := by
                rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
            _ = Real.sqrt ((∫ y, A y * B y ∂condGibbs ν β H i x) ^ 2) := by
                rw [hAB_eq, Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)]
            _ ≤ Real.sqrt (Pg x * (‖w‖ ^ 2 * X x ^ 2)) := by
                refine Real.sqrt_le_sqrt (hcs.trans ?_); rw [hA_eq]
                exact mul_le_mul_of_nonneg_left hB_le (hPg_pos x).le
            _ = Real.sqrt (Pg x) * X x * ‖w‖ := by
                rw [Real.sqrt_mul (hPg_pos x).le, Real.sqrt_mul (sq_nonneg _),
                  Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (Real.sqrt_nonneg _)]; ring
        have hterm2 : |β * (∫ y, g (Function.update x i y) *
                fderiv ℝ H (Function.update x i y) (Pi.single j w) ∂condGibbs ν β H i x -
              Pg x * ∫ y, fderiv ℝ H (Function.update x i y) (Pi.single j w)
                ∂condGibbs ν β H i x)| ≤
            (|β| * κ i j / lam i) * Real.sqrt (Pg x) * Y x * ‖w‖ := by
          let φ : E → ℝ := fun y ↦ fderiv ℝ H (Function.update x i y) (Pi.single j w)
          let K : ℝ≥0 := ⟨κ i j * ‖w‖, mul_nonneg (hκ_nn i j) (norm_nonneg _)⟩
          have hφ_lip : LipschitzWith K φ := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
            rw [Real.dist_eq, dist_eq_norm]
            exact abs_fderiv_update_sub_le_of_crossHessian hH hκ_nn hcross hij x y₁ y₂ w
          obtain ⟨Klog, hKlog⟩ :=
            (isCompact_Icc (a := a) (b := M_g)).exists_bound_of_continuousOn
            continuous_mul_log.continuousOn
          have hglog_c : Integrable (fun y ↦ g (Function.update x i y) *
              Real.log (g (Function.update x i y))) (condGibbs ν β H i x) :=
            Integrable.of_bound (continuous_mul_log.comp
              (hg.continuous.comp (continuous_update_sweep x i))).aestronglyMeasurable
              Klog (.of_forall fun y ↦ hKlog _ ⟨hga _, hgM _⟩)
          have hcov := ((hLSI x).abs_integral_mul_sub_le (inv_nonneg.mpr (hlam i).le)
            (fun y ↦ (ha.trans_le (hga _)).le) hg_c hglog_c hφ_lip).2
          have hent_le : (condGibbs ν β H i x).entropy (fun y ↦ g (Function.update x i y)) ≤
              (2 * lam i)⁻¹ * (Y x ^ 2) := by
            let u_sq : E → ℝ := fun y ↦ Real.sqrt (g (Function.update x i y))
            have hu_c1 : ContDiff ℝ 1 u_sq := contDiff_iff_contDiffAt.mpr fun y ↦
              ((hg.comp (contDiff_update_sweep x i)).contDiffAt).sqrt (ha.trans_le (hga _)).ne'
            have hu_bdd (y : E) : |u_sq y| ≤ Real.sqrt M_g := by
              rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hgM _)
            have hdu_eq (y : E) : fderiv ℝ u_sq y =
                (2 * u_sq y)⁻¹ • fderiv ℝ (fun z ↦ g (Function.update x i z)) y := by
              have hupd_d := ((hg.differentiable one_ne_zero _).hasFDerivAt.comp y
                (hasFDerivAt_update_sweep x i y)).differentiableAt
              simpa [u_sq, one_div, Function.comp_def] using
                ((hasDerivAt_sqrt (ha.trans_le (hga _)).ne').comp_hasFDerivAt y
                  hupd_d.hasFDerivAt).fderiv
            have hdu_bdd (y : E) : ‖fderiv ℝ u_sq y‖ ≤ (2 * Real.sqrt a)⁻¹ * B_g := by
              rw [hdu_eq y, norm_smul, Real.norm_of_nonneg (by positivity)]
              have hinv : (2 * u_sq y)⁻¹ ≤ (2 * Real.sqrt a)⁻¹ :=
                inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hga _))
                  zero_le_two)
              have hfd_le : ‖fderiv ℝ (fun z ↦ g (Function.update x i z)) y‖ ≤ B_g := by
                rw [fderiv_update_sweep_eq (hg.differentiable one_ne_zero) x i y]
                exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  ((mul_le_mul_of_nonneg_left (norm_singleCLMSweep_le i) (norm_nonneg _)).trans_eq
                    (mul_one _) |>.trans (hdg_bdd _))
              exact mul_le_mul hinv hfd_le (norm_nonneg _) (by positivity)
            have hlsi := (hLSI x).apply_of_contDiff_one_of_bdd hu_c1 hu_bdd hdu_bdd
            rw [show (fun y ↦ u_sq y ^ 2) = fun y ↦ g (Function.update x i y) from
              funext fun y ↦ Real.sq_sqrt (ha.trans_le (hga _)).le] at hlsi
            refine hlsi.trans_eq ?_
            dsimp only [Y]; rw [condExpectSite_def]
            rw [Real.sq_sqrt (integral_nonneg fun y ↦ hF_nn i _),
              ← integral_const_mul, ← integral_const_mul]
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            dsimp only
            have heq_fd : fderiv ℝ (fun z ↦ g (Function.update x i z)) y =
                fderiv ℝ (fun z ↦ g (Function.update (Function.update x i y) i z))
                  (Function.update x i y i) := by
              simp_rw [Function.update_idem, Function.update_self]
            rw [hdu_eq y, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
              mul_pow, show u_sq y = Real.sqrt (g (Function.update x i y)) from rfl,
              Real.sq_sqrt (ha.trans_le (hga _)).le, heq_fd]
            dsimp only [F]; field_simp [(hlam i).ne']
          have hsqrt_le : Real.sqrt (2 * (lam i)⁻¹ * Pg x *
                (condGibbs ν β H i x).entropy (fun y ↦ g (Function.update x i y))) ≤
              (lam i)⁻¹ * Real.sqrt (Pg x) * Y x := by
            have hlam_nn : 0 ≤ lam i := (hlam i).le
            have hpg_nn : 0 ≤ Pg x := (hPg_pos x).le
            have hprod_le : 2 * (lam i)⁻¹ * Pg x *
                (condGibbs ν β H i x).entropy (fun y ↦ g (Function.update x i y)) ≤
                ((lam i)⁻¹ * Real.sqrt (Pg x) * Y x) ^ 2 := by
              calc 2 * (lam i)⁻¹ * Pg x *
                    (condGibbs ν β H i x).entropy (fun y ↦ g (Function.update x i y))
                  ≤ 2 * (lam i)⁻¹ * Pg x * ((2 * lam i)⁻¹ * (Y x ^ 2)) :=
                    mul_le_mul_of_nonneg_left hent_le
                      (mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr hlam_nn)) hpg_nn)
                _ = ((lam i)⁻¹ * Real.sqrt (Pg x) * Y x) ^ 2 := by
                    rw [mul_pow, mul_pow, Real.sq_sqrt hpg_nn]; field_simp [(hlam i).ne']
            exact (Real.sqrt_le_sqrt hprod_le).trans_eq
              (Real.sqrt_sq (mul_nonneg (mul_nonneg (inv_nonneg.mpr hlam_nn) (Real.sqrt_nonneg _))
                (Real.sqrt_nonneg _)))
          have hK_eq : (K : ℝ) = κ i j * ‖w‖ := rfl
          rw [abs_mul]
          calc |β| * |∫ y, g (Function.update x i y) * φ y ∂condGibbs ν β H i x -
                  Pg x * ∫ y, φ y ∂condGibbs ν β H i x|
              ≤ |β| * ((K : ℝ) * Real.sqrt (2 * (lam i)⁻¹ * Pg x *
                  (condGibbs ν β H i x).entropy (fun y ↦ g (Function.update x i y)))) :=
                mul_le_mul_of_nonneg_left hcov (abs_nonneg _)
            _ ≤ |β| * (κ i j * ‖w‖ * ((lam i)⁻¹ * Real.sqrt (Pg x) * Y x)) := by
                rw [hK_eq]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg (hκ_nn i j) (norm_nonneg _)))
                  (abs_nonneg _)
            _ = (|β| * κ i j / lam i) * Real.sqrt (Pg x) * Y x * ‖w‖ := by ring
        refine (abs_sub _ _).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
        ring
      have hsq : ‖fderiv ℝ (fun z ↦ Pg (Function.update x j z)) (x j)‖ ^ 2 / Pg x ≤
          (X x + (|β| * κ i j / lam i) * Y x) ^ 2 := by
        rw [div_le_iff₀ (hPg_pos x)]
        calc ‖fderiv ℝ (fun z ↦ Pg (Function.update x j z)) (x j)‖ ^ 2
            ≤ (Real.sqrt (Pg x) * (X x + (|β| * κ i j / lam i) * Y x)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hdn_le 2
          _ = (X x + (|β| * κ i j / lam i) * Y x) ^ 2 * Pg x := by
              rw [mul_pow, Real.sq_sqrt (hPg_pos x).le]; ring
      exact (Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _)
          (mul_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) (hκ_nn i j)) (hlam i).le)
            (Real.sqrt_nonneg _))))
    have hX_meas : Measurable X :=
      (measurable_condExpectSite ν β hH.continuous.measurable i (hF_cont j).measurable).sqrt
    have hY_meas : Measurable Y :=
      (measurable_condExpectSite ν β hH.continuous.measurable i (hF_cont i).measurable).sqrt
    have hX_mem (x : Fin N → E) : condExpectSite ν β H i (F j) x ∈ Icc 0 (B_g ^ 2 / a) :=
      condExpectSite_mem_Icc (fun z ↦ isProbabilityMeasure_condGibbs ν β H i z (hcond_int i z))
        (hF_cont j).measurable (hF_nn j) (hF_bdd j) x
    have hY_mem (x : Fin N → E) : condExpectSite ν β H i (F i) x ∈ Icc 0 (B_g ^ 2 / a) :=
      condExpectSite_mem_Icc (fun z ↦ isProbabilityMeasure_condGibbs ν β H i z (hcond_int i z))
        (hF_cont i).measurable (hF_nn i) (hF_bdd i) x
    have hX_sq_int : Integrable (fun x ↦ X x ^ 2) μN :=
      Integrable.of_bound (hX_meas.pow_const 2).aestronglyMeasurable
        (B_g ^ 2 / a) (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        calc X x ^ 2 ≤ Real.sqrt (B_g ^ 2 / a) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hX_mem x).2) 2
          _ = B_g ^ 2 / a := Real.sq_sqrt (div_nonneg (sq_nonneg _) ha.le))
    have hY_sq_int : Integrable (fun x ↦ Y x ^ 2) μN :=
      Integrable.of_bound (hY_meas.pow_const 2).aestronglyMeasurable
        (B_g ^ 2 / a) (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        calc Y x ^ 2 ≤ Real.sqrt (B_g ^ 2 / a) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (hY_mem x).2) 2
          _ = B_g ^ 2 / a := Real.sq_sqrt (div_nonneg (sq_nonneg _) ha.le))
    have hXY_int : Integrable (fun x ↦ X x * Y x) μN :=
      Integrable.of_bound (hX_meas.mul hY_meas).aestronglyMeasurable
        (B_g ^ 2 / a) (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
        calc X x * Y x ≤ Real.sqrt (B_g ^ 2 / a) * Real.sqrt (B_g ^ 2 / a) :=
              mul_le_mul (Real.sqrt_le_sqrt (hX_mem x).2) (Real.sqrt_le_sqrt (hY_mem x).2)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = B_g ^ 2 / a := Real.mul_self_sqrt (div_nonneg (sq_nonneg _) ha.le))
    have hFPg_cont : Continuous (fun x ↦
        ‖fderiv ℝ (fun z ↦ Pg (Function.update x j z)) (x j)‖ ^ 2 / Pg x) := by
      have heq :
          (fun x ↦ ‖fderiv ℝ (fun z ↦ Pg (Function.update x j z)) (x j)‖ ^ 2 / Pg x) =
          fun x ↦ ‖(fderiv ℝ Pg x).comp (singleCLMSweep j)‖ ^ 2 / Pg x := by
        ext x; rw [fderiv_update_sweep_eq (hPg_c1.differentiable one_ne_zero) x j (x j),
          Function.update_eq_self]
      rw [heq]
      exact (((hPg_c1.continuous_fderiv one_ne_zero).clm_comp continuous_const).norm.pow 2).div
        hPg_c1.continuous fun x ↦ (hPg_pos x).ne'
    have hdom_int : Integrable (fun x ↦ (X x + (|β| * κ i j / lam i) * Y x) ^ 2) μN := by
      have heq : (fun x ↦ (X x + (|β| * κ i j / lam i) * Y x) ^ 2) =
          fun x ↦ X x ^ 2 + 2 * (|β| * κ i j / lam i) * (X x * Y x) +
            (|β| * κ i j / lam i) ^ 2 * Y x ^ 2 := funext fun x ↦ by ring
      rw [heq]; exact (hX_sq_int.add (hXY_int.const_mul _)).add (hY_sq_int.const_mul _)
    have hFPg_int : Integrable (fun x ↦
        ‖fderiv ℝ (fun z ↦ Pg (Function.update x j z)) (x j)‖ ^ 2 / Pg x) μN :=
      hdom_int.mono' hFPg_cont.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hPg_pos x).le)]
        calc ‖fderiv ℝ (fun z ↦ Pg (Function.update x j z)) (x j)‖ ^ 2 / Pg x
            = Real.sqrt
                (‖fderiv ℝ (fun z ↦ Pg (Function.update x j z)) (x j)‖ ^ 2 / Pg x) ^ 2 :=
              (Real.sq_sqrt (div_nonneg (sq_nonneg _) (hPg_pos x).le)).symm
          _ ≤ (X x + (|β| * κ i j / lam i) * Y x) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) (hpt x) 2)
    have hX_eq : ∫ x, X x ^ 2 ∂μN = ∫ x, F j x ∂μN := by
      have hsq_x : (fun x ↦ X x ^ 2) = condExpectSite ν β H i (F j) :=
        funext fun x ↦ Real.sq_sqrt (hX_mem x).1
      rw [hsq_x]
      exact integral_condExpectSite ν β hH.continuous.measurable hH_int hcond_int i
        (hF_cont j).measurable (M := B_g ^ 2 / a) fun x ↦ by
          rw [abs_of_nonneg (hF_nn j x)]; exact hF_bdd j x
    have hY_eq : ∫ x, Y x ^ 2 ∂μN = ∫ x, F i x ∂μN := by
      have hsq_y : (fun x ↦ Y x ^ 2) = condExpectSite ν β H i (F i) :=
        funext fun x ↦ Real.sq_sqrt (hY_mem x).1
      rw [hsq_y]
      exact integral_condExpectSite ν β hH.continuous.measurable hH_int hcond_int i
        (hF_cont i).measurable (M := B_g ^ 2 / a) fun x ↦ by
          rw [abs_of_nonneg (hF_nn i x)]; exact hF_bdd i x
    have hmono :
        ∫ x, ‖fderiv ℝ (fun z ↦ Pg (Function.update x j z)) (x j)‖ ^ 2 / Pg x ∂μN ≤
        ∫ x, (X x + (|β| * κ i j / lam i) * Y x) ^ 2 ∂μN :=
      integral_mono hFPg_int hdom_int fun x ↦ by
        calc ‖fderiv ℝ (fun z ↦ Pg (Function.update x j z)) (x j)‖ ^ 2 / Pg x
            = Real.sqrt
                (‖fderiv ℝ (fun z ↦ Pg (Function.update x j z)) (x j)‖ ^ 2 / Pg x) ^ 2 :=
              (Real.sq_sqrt (div_nonneg (sq_nonneg _) (hPg_pos x).le)).symm
          _ ≤ (X x + (|β| * κ i j / lam i) * Y x) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) (hpt x) 2
    have hl2 := l2_add_const_mul_le hX_meas.aestronglyMeasurable hY_meas.aestronglyMeasurable
      hX_sq_int hY_sq_int hXY_int (|β| * κ i j / lam i)
      (div_nonneg (mul_nonneg (abs_nonneg _) (hκ_nn i j)) (hlam i).le)
    rw [hX_eq, hY_eq] at hl2
    rw [Matrix.sweepStepVec_apply_ne _ hji, Matrix.ottoReznikoff_apply_self,
      Matrix.ottoReznikoff_apply_ne _ _ _ hji, hκ_sym j i]
    calc Real.sqrt
          (∫ x, ‖fderiv ℝ (fun z ↦ Pg (Function.update x j z)) (x j)‖ ^ 2 / Pg x ∂μN)
        ≤ Real.sqrt (∫ x, (X x + (|β| * κ i j / lam i) * Y x) ^ 2 ∂μN) :=
          Real.sqrt_le_sqrt hmono
      _ ≤ u j + (|β| * κ i j / lam i) * u i := hl2
      _ = u j - -(|β| * κ i j) / lam i * u i := by ring

/-- **Coordinatewise Lipschitz sweep contraction bound**: for `Pg = condExpectSite ν β H i g`,
if `‖D_k g(x)‖ ≤ α k` uniformly in `x`, then
`‖D_j Pg(x)‖ ≤ Matrix.sweepStepVec (Matrix.ottoReznikoff |β| lam κ) i α j` for every `j`.
-/
theorem condExpectSite_lipschitz_sweep [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} (ν : Fin N → Measure E)
    [∀ i, NeZero (ν i)] (β : ℝ) {H : (Fin N → E) → ℝ}
    (hH : ContDiff ℝ 2 H)
    (hcond_int : ∀ (i : Fin N) (x : Fin N → E),
      Integrable (fun y ↦ Real.exp (-β * H (Function.update x i y))) (ν i))
    {κ : Fin N → Fin N → ℝ}
    (hκ_nn : ∀ i j, 0 ≤ κ i j) (hκ_sym : ∀ i j, κ i j = κ j i)
    (hcross : ∀ (x : Fin N → E) (i j : Fin N), i ≠ j → ∀ u v : E,
      ‖fderiv ℝ (fderiv ℝ H) x (Pi.single i u) (Pi.single j v)‖ ≤
        κ i j * ‖u‖ * ‖v‖)
    {i : Fin N} {lam : Fin N → ℝ} (hlam : ∀ k, 0 < lam k)
    (hLSI : ∀ x : Fin N → E, (condGibbs ν β H i x).LogSobolevInequality (lam i)⁻¹)
    {g : (Fin N → E) → ℝ} (hg : ContDiff ℝ 1 g) {M_g : ℝ} (hg_bdd : ∀ x, |g x| ≤ M_g)
    {α : Fin N → ℝ} (hα_nn : ∀ k, 0 ≤ α k)
    (hα : ∀ (k : Fin N) (x : Fin N → E),
      ‖fderiv ℝ (fun z ↦ g (Function.update x k z)) (x k)‖ ≤ α k)
    (j : Fin N) (x : Fin N → E) :
    ‖fderiv ℝ (fun z ↦ condExpectSite ν β H i g (Function.update x j z)) (x j)‖ ≤
      Matrix.sweepStepVec (Matrix.ottoReznikoff |β| lam κ) i α j := by
  have hdg_bdd : ∀ z : Fin N → E, ‖fderiv ℝ g z‖ ≤ ∑ k, α k := fun z ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun k _ ↦ hα_nn k) fun v ↦ ?_
    have hv : v = ∑ k, Pi.single k (v k) := by ext m; simp [Finset.sum_apply]
    nth_rw 1 [hv]
    rw [_root_.map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := hα k z
    rw [fderiv_update_sweep_eq (hg.differentiable one_ne_zero) z k (z k),
      Function.update_eq_self] at hk
    calc ‖(fderiv ℝ g z) (Pi.single k (v k))‖
        = ‖((fderiv ℝ g z).comp (singleCLMSweep k)) (v k)‖ := by
          simp [singleCLMSweep_apply]
      _ ≤ ‖(fderiv ℝ g z).comp (singleCLMSweep k)‖ * ‖v k‖ :=
          ((fderiv ℝ g z).comp (singleCLMSweep k)).le_opNorm (v k)
      _ ≤ α k * ‖v‖ := mul_le_mul hk (norm_le_pi_norm v k) (norm_nonneg _) (hα_nn k)
  obtain ⟨hPg_c1, hPg_fd⟩ :=
    condExpectSite_contDiff_one ν β hH hcond_int hκ_nn hκ_sym hcross
    (hlam i) hLSI hg hg_bdd hdg_bdd
  by_cases hji : j = i
  · subst j
    rw [fderiv_update_sweep_eq (hPg_c1.differentiable one_ne_zero) x i (x i),
      Function.update_eq_self]
    have hzero : (fderiv ℝ (condExpectSite ν β H i g) x).comp (singleCLMSweep i) = 0 := by
      ext w
      have hupd0 : Function.update (Pi.single i w : Fin N → E) i 0 = 0 := by
        ext k; by_cases hk : k = i <;> simp [hk]
      rw [ContinuousLinearMap.comp_apply, singleCLMSweep_apply, hPg_fd x (Pi.single i w), hupd0]
      simp
    simp [hzero]
  · have hij : i ≠ j := Ne.symm hji
    have : IsProbabilityMeasure (condGibbs ν β H i x) :=
      isProbabilityMeasure_condGibbs ν β H i x (hcond_int i x)
    rw [fderiv_update_sweep_eq (hPg_c1.differentiable one_ne_zero) x j (x j),
      Function.update_eq_self, Matrix.sweepStepVec_apply_ne _ hji,
      Matrix.ottoReznikoff_apply_self, Matrix.ottoReznikoff_apply_ne _ _ _ hji, hκ_sym j i]
    refine ContinuousLinearMap.opNorm_le_bound _ (by
      have hnn := mul_nonneg
        (div_nonneg (mul_nonneg (abs_nonneg β) (hκ_nn i j)) (hlam i).le) (hα_nn i)
      calc (0 : ℝ) ≤ α j + (|β| * κ i j / lam i) * α i := add_nonneg (hα_nn j) hnn
        _ = _ := by ring) fun w ↦ ?_
    have hupd_single : Function.update (Pi.single j w : Fin N → E) i 0 = Pi.single j w := by
      ext k; by_cases hk : k = i <;> simp [hk, hji]
    rw [ContinuousLinearMap.comp_apply, singleCLMSweep_apply, hPg_fd x (Pi.single j w), hupd_single]
    have hterm1 : |∫ y, fderiv ℝ g (Function.update x i y) (Pi.single j w)
        ∂condGibbs ν β H i x| ≤ α j * ‖w‖ := by
      have hfd_int : Integrable (fun y ↦ fderiv ℝ g (Function.update x i y) (Pi.single j w))
          (condGibbs ν β H i x) :=
        Integrable.of_bound (((hg.continuous_fderiv one_ne_zero).comp
          (continuous_update_sweep x i)).clm_apply continuous_const).aestronglyMeasurable
          ((∑ k, α k) * ‖w‖) (.of_forall fun y ↦ by
            rw [Real.norm_eq_abs]
            exact (fderiv ℝ g _).le_opNorm (Pi.single j w) |>.trans
              (by simp only [Pi.norm_single]
                  exact mul_le_mul_of_nonneg_right (hdg_bdd _) (norm_nonneg _)))
      calc |∫ y, fderiv ℝ g (Function.update x i y) (Pi.single j w) ∂condGibbs ν β H i x|
          ≤ ∫ y, ‖fderiv ℝ g (Function.update x i y) (Pi.single j w)‖
              ∂condGibbs ν β H i x := by
            rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
        _ ≤ ∫ _, α j * ‖w‖ ∂condGibbs ν β H i x := by
            refine integral_mono hfd_int.norm (integrable_const _) fun y ↦ ?_
            have hj := hα j (Function.update x i y)
            rw [fderiv_update_sweep_eq (hg.differentiable one_ne_zero)
              (Function.update x i y) j _, Function.update_eq_self] at hj
            calc ‖fderiv ℝ g (Function.update x i y) (Pi.single j w)‖
                = ‖((fderiv ℝ g (Function.update x i y)).comp (singleCLMSweep j)) w‖ := by
                  simp [singleCLMSweep_apply]
              _ ≤ ‖(fderiv ℝ g (Function.update x i y)).comp
                    (singleCLMSweep j)‖ * ‖w‖ :=
                  ((fderiv ℝ g (Function.update x i y)).comp (singleCLMSweep j)).le_opNorm w
              _ ≤ α j * ‖w‖ := mul_le_mul_of_nonneg_right hj (norm_nonneg _)
        _ = α j * ‖w‖ := by simp
    have hterm2 : |β * (∫ y, g (Function.update x i y) *
            fderiv ℝ H (Function.update x i y) (Pi.single j w) ∂condGibbs ν β H i x -
          condExpectSite ν β H i g x *
            ∫ y, fderiv ℝ H (Function.update x i y) (Pi.single j w)
              ∂condGibbs ν β H i x)| ≤
        (|β| * κ i j / lam i) * α i * ‖w‖ := by
      let gi : E → ℝ := fun y ↦ g (Function.update x i y)
      let φ : E → ℝ := fun y ↦ fderiv ℝ H (Function.update x i y) (Pi.single j w)
      let Ki : ℝ≥0 := ⟨α i, hα_nn i⟩
      let Kφ : ℝ≥0 := ⟨κ i j * ‖w‖, mul_nonneg (hκ_nn i j) (norm_nonneg _)⟩
      have hgi_lip : LipschitzWith Ki gi := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
        have hgi_diff : Differentiable ℝ gi := fun y ↦
          ((hg.differentiable one_ne_zero _).hasFDerivAt.comp y
            (hasFDerivAt_update_sweep x i y)).differentiableAt
        have hgi_bd (y : E) : ‖fderiv ℝ gi y‖ ≤ Ki := by
          have heq : fderiv ℝ gi y =
              fderiv ℝ (fun z ↦ g (Function.update (Function.update x i y) i z))
                (Function.update x i y i) := by
            simp_rw [Function.update_idem, Function.update_self]; rfl
          rw [heq]; exact hα i _
        simpa [Real.dist_eq, dist_eq_norm] using
          convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hgi_diff y)
            (fun y _ ↦ hgi_bd y) (mem_univ y₂) (mem_univ y₁)
      have hφ_lip : LipschitzWith Kφ φ := LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
        rw [Real.dist_eq, dist_eq_norm]
        exact abs_fderiv_update_sub_le_of_crossHessian hH hκ_nn hcross hij x y₁ y₂ w
      have hlam_nn : (0 : ℝ) ≤ (lam i)⁻¹ := inv_nonneg.mpr (hlam i).le
      have hvar_g := (hLSI x).variance_le_of_lipschitzWith hlam_nn hgi_lip
      have hvar_φ := (hLSI x).variance_le_of_lipschitzWith hlam_nn hφ_lip
      let lam' : ℝ≥0 := ⟨(lam i)⁻¹, hlam_nn⟩
      have hLSI' : (condGibbs ν β H i x).LogSobolevInequality lam' := hLSI x
      have hgi_int := hLSI'.integrable_of_lipschitzWith hgi_lip
      have hφ_int := hLSI'.integrable_of_lipschitzWith hφ_lip
      have hgi2 : MemLp gi 2 (condGibbs ν β H i x) :=
        MemLp.of_bound (hg.continuous.comp (continuous_update_sweep x i)).aestronglyMeasurable
          M_g (.of_forall fun y ↦ hg_bdd _)
      have hφ2 : MemLp φ 2 (condGibbs ν β H i x) := by
        have hexp_pos := hLSI'.integrable_exp_mul_of_lipschitzWith hφ_lip 1
        have hexp_neg := hLSI'.integrable_exp_mul_of_lipschitzWith hφ_lip (-1)
        refine (memLp_two_iff_integrable_sq hφ_lip.continuous.aestronglyMeasurable).mpr ?_
        refine ((hexp_pos.add hexp_neg).const_mul 2).mono'
          (hφ_lip.continuous.pow 2).aestronglyMeasurable (.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        have hpos : |φ y| ^ 2 / 2 ≤ Real.exp |φ y| := by
          have h := Real.sum_le_exp_of_nonneg (abs_nonneg (φ y)) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
            Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
            Nat.factorial_two, Nat.cast_ofNat] at h
          linarith [abs_nonneg (φ y)]
        have hexp_abs : Real.exp |φ y| ≤ Real.exp (1 * φ y) + Real.exp ((-1) * φ y) := by
          rcases abs_choice (φ y) with h | h <;> rw [h]
          · simp only [one_mul]; linarith [Real.exp_pos ((-1) * φ y)]
          · simp only [neg_one_mul]; linarith [Real.exp_pos (1 * φ y)]
        dsimp only [Pi.add_apply] at *
        linarith
      have hgiφ : Integrable (fun y ↦ gi y * φ y) (condGibbs ν β H i x) :=
        hgi2.integrable_mul hφ2
      let m_g := ∫ y, gi y ∂condGibbs ν β H i x
      let m_φ := ∫ y, φ y ∂condGibbs ν β H i x
      have hcov_eq : ∫ y, gi y * φ y ∂condGibbs ν β H i x - m_g * m_φ =
          ∫ y, (gi y - m_g) * (φ y - m_φ) ∂condGibbs ν β H i x := by
        have h1 : Integrable (fun y ↦ gi y * φ y - m_g * φ y) (condGibbs ν β H i x) :=
          hgiφ.sub (hφ_int.const_mul m_g)
        have h2 : Integrable (fun y ↦ gi y * m_φ - m_g * m_φ) (condGibbs ν β H i x) :=
          (hgi_int.mul_const m_φ).sub (integrable_const _)
        rw [show (fun y ↦ (gi y - m_g) * (φ y - m_φ)) =
            fun y ↦ (gi y * φ y - m_g * φ y) - (gi y * m_φ - m_g * m_φ) from
            funext fun y ↦ by ring,
          integral_sub h1 h2, integral_sub hgiφ (hφ_int.const_mul m_g),
          integral_sub (hgi_int.mul_const m_φ) (integrable_const _),
          integral_const_mul, integral_mul_const, integral_const, probReal_univ, smul_eq_mul,
          one_mul]
        change _ =
          ∫ y, gi y * φ y ∂condGibbs ν β H i x - m_g * m_φ - (m_g * m_φ - m_g * m_φ)
        ring
      have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        (hgi2.sub (memLp_const m_g)) (hφ2.sub (memLp_const m_φ))
      simp_rw [Pi.sub_apply] at hcs
      have hv_g_eq : ∫ y, (gi y - m_g) ^ 2 ∂condGibbs ν β H i x =
          variance gi (condGibbs ν β H i x) := by
        rw [variance_eq_sub hgi2]
        have hsub : Integrable (fun y ↦ gi y ^ 2 - 2 * m_g * gi y) (condGibbs ν β H i x) :=
          hgi2.integrable_sq.sub (hgi_int.const_mul (2 * m_g))
        have heq : ∫ y, (gi y - m_g) ^ 2 ∂condGibbs ν β H i x =
            ∫ y, gi y ^ 2 ∂condGibbs ν β H i x -
              ∫ y, (2 * m_g) * gi y ∂condGibbs ν β H i x +
              ∫ _, m_g ^ 2 ∂condGibbs ν β H i x := by
          rw [← integral_sub hgi2.integrable_sq (hgi_int.const_mul (2 * m_g)),
            ← integral_add hsub (integrable_const _)]
          exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)
        rw [heq, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
        change ∫ y, gi y ^ 2 ∂condGibbs ν β H i x - 2 * m_g * m_g + m_g ^ 2 =
          ∫ y, gi y ^ 2 ∂condGibbs ν β H i x - m_g ^ 2
        ring
      have hv_φ_eq : ∫ y, (φ y - m_φ) ^ 2 ∂condGibbs ν β H i x =
          variance φ (condGibbs ν β H i x) := by
        rw [variance_eq_sub hφ2]
        have hsub : Integrable (fun y ↦ φ y ^ 2 - 2 * m_φ * φ y) (condGibbs ν β H i x) :=
          hφ2.integrable_sq.sub (hφ_int.const_mul (2 * m_φ))
        have heq : ∫ y, (φ y - m_φ) ^ 2 ∂condGibbs ν β H i x =
            ∫ y, φ y ^ 2 ∂condGibbs ν β H i x -
              ∫ y, (2 * m_φ) * φ y ∂condGibbs ν β H i x +
              ∫ _, m_φ ^ 2 ∂condGibbs ν β H i x := by
          rw [← integral_sub hφ2.integrable_sq (hφ_int.const_mul (2 * m_φ)),
            ← integral_add hsub (integrable_const _)]
          exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)
        rw [heq, integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
        change ∫ y, φ y ^ 2 ∂condGibbs ν β H i x - 2 * m_φ * m_φ + m_φ ^ 2 =
          ∫ y, φ y ^ 2 ∂condGibbs ν β H i x - m_φ ^ 2
        ring
      rw [hv_g_eq, hv_φ_eq] at hcs
      have hKi_eq : (Ki : ℝ) = α i := rfl
      have hKφ_eq : (Kφ : ℝ) = κ i j * ‖w‖ := rfl
      have hαi_nn : 0 ≤ α i := hα_nn i
      have hκij_nn : 0 ≤ κ i j := hκ_nn i j
      have hcov_bd : |∫ y, gi y * φ y ∂condGibbs ν β H i x - m_g * m_φ| ≤
          (lam i)⁻¹ * α i * (κ i j * ‖w‖) := by
        have hsq : (∫ y, (gi y - m_g) * (φ y - m_φ) ∂condGibbs ν β H i x) ^ 2 ≤
            ((lam i)⁻¹ * α i * (κ i j * ‖w‖)) ^ 2 := by
          calc (∫ y, (gi y - m_g) * (φ y - m_φ) ∂condGibbs ν β H i x) ^ 2
              ≤ variance gi (condGibbs ν β H i x) * variance φ (condGibbs ν β H i x) := hcs
            _ ≤ ((lam i)⁻¹ * (Ki : ℝ) ^ 2) * ((lam i)⁻¹ * (Kφ : ℝ) ^ 2) :=
                mul_le_mul hvar_g hvar_φ (variance_nonneg _ _)
                  (mul_nonneg hlam_nn (sq_nonneg _))
            _ = ((lam i)⁻¹ * α i * (κ i j * ‖w‖)) ^ 2 := by rw [hKi_eq, hKφ_eq]; ring
        rw [hcov_eq, ← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq
          (mul_nonneg (mul_nonneg hlam_nn hαi_nn) (mul_nonneg hκij_nn (norm_nonneg w))))
      rw [abs_mul]
      calc |β| * |∫ y, gi y * φ y ∂condGibbs ν β H i x - m_g * m_φ|
          ≤ |β| * ((lam i)⁻¹ * α i * (κ i j * ‖w‖)) :=
            mul_le_mul_of_nonneg_left hcov_bd (abs_nonneg _)
        _ = (|β| * κ i j / lam i) * α i * ‖w‖ := by ring
    refine (abs_sub _ _).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
    ring

end SweepContractions

end MeasureTheory.Measure
