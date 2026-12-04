/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.PeriodicElliptic.Eigenvalue

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Large-Advection Concentration Limits for Periodic Elliptic Eigenvalues

Building on `PaperLib.Analysis.PDE.PeriodicElliptic.Eigenvalue`, this module establishes the
singular-drift asymptotic concentration principle for one-dimensional $T$-periodic elliptic
operators $u \mapsto u'' + s P' u' + R u$ with $P \in C^2_T(\mathbb{R})$ and
$R \in C^0_T(\mathbb{R})$:

1. **Existence and boundedness over local extrema**
   (`PeriodicElliptic.nonempty_localMax_of_nondegenerate`,
   `PeriodicElliptic.nonempty_localMin_of_nondegenerate`,
   `PeriodicElliptic.bddAbove_image_localMax`, `PeriodicElliptic.bddAbove_image_localMin`).
2. **Concentration limits as $|s| \to \infty$**
   (`PeriodicElliptic.tendsto_periodicEigenvalue_drift_atTop`,
   `PeriodicElliptic.tendsto_periodicEigenvalue_drift_atBot`):
   when every local extremum of $P$ is nondegenerate ($P'' \neq 0$), the principal eigenvalue
   converges to $\sup_{y \in \mathcal{M}_+} R(y)$ as $s \to +\infty$ and to
   $\sup_{y \in \mathcal{M}_-} R(y)$ as $s \to -\infty$.

## Main declarations

* `PeriodicElliptic.nonempty_localMax_of_nondegenerate`
* `PeriodicElliptic.nonempty_localMin_of_nondegenerate`
* `PeriodicElliptic.bddAbove_image_localMax`
* `PeriodicElliptic.bddAbove_image_localMin`
* `PeriodicElliptic.tendsto_periodicEigenvalue_drift_atTop`
* `PeriodicElliptic.tendsto_periodicEigenvalue_drift_atBot`
-/

public section

noncomputable section

namespace PeriodicElliptic

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

/-! ### 1. Private Calculus, Periodicity, and Picone Helpers -/

section Helpers

private lemma contDiff_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv.mp (by exact_mod_cast hf : ContDiff ℝ ((1 : ℕ) + 1) f)).2.2

private lemma differentiable_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (deriv f) :=
  (contDiff_deriv_of_two hf).differentiable one_ne_zero

private lemma hasDerivAt_exp_mul {f : ℝ → ℝ} (hf : Differentiable ℝ f) (s x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (s * f y)) (s * deriv f x * Real.exp (s * f x)) x := by
  convert ((hf x).hasDerivAt.const_mul s).exp using 1; ring

private lemma deriv_neg_fun (f : ℝ → ℝ) : deriv (fun x ↦ -f x) = fun x ↦ -deriv f x :=
  funext fun _ ↦ deriv.neg

private lemma periodic_neg_fun {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (fun x ↦ -f x) T := fun x ↦ by simp [hf x]

private lemma periodic_exists_Icc {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ∃ z ∈ Icc 0 T, ∃ m : ℤ, x = z + (m : ℝ) * T := by
  refine ⟨x - (⌊x / T⌋ : ℝ) * T, ?_, ⌊x / T⌋, by ring⟩
  exact ⟨by linarith [(le_div_iff₀ hT).mp (Int.floor_le (x / T))],
    by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (x / T))]⟩

private lemma exists_periodic_isMax {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f T) :
    ∃ xm ∈ Icc 0 T, ∀ y : ℝ, f y ≤ f xm := by
  obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT.le)
    hf_cont.continuousOn
  refine ⟨xm, hxm, fun y ↦ ?_⟩
  obtain ⟨z, hz, m, rfl⟩ := periodic_exists_Icc hT y
  rw [hf_per.int_mul m z]; exact hmax hz

private lemma exists_periodic_isMin {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f T) :
    ∃ xm ∈ Icc 0 T, ∀ y : ℝ, f xm ≤ f y := by
  obtain ⟨xm, hxm, hmax⟩ := exists_periodic_isMax hT hf_cont.neg (periodic_neg_fun hf_per)
  exact ⟨xm, hxm, fun y ↦ by simpa using hmax y⟩

private lemma deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x₀) : deriv (deriv f) x₀ ≤ 0 := by
  have hf1 := hf.differentiable two_ne_zero
  by_contra! hpos
  obtain ⟨δ₁, hδ₁, hslope⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((differentiable_deriv_of_two hf x₀).hasDerivAt.tendsto_slope_zero_right.eventually
      (Ioi_mem_nhds hpos)))
  obtain ⟨δ₂, hδ₂, hloc⟩ := Metric.eventually_nhds_iff.mp hmax
  let r : ℝ := min δ₁ δ₂ / 2
  have hr_pos : 0 < r := by positivity
  have hfx : f (x₀ + r) ≤ f x₀ := hloc (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr_pos]
    exact (half_lt_self (lt_min hδ₁ hδ₂)).trans_le (min_le_right _ _))
  obtain ⟨c, ⟨hc1, hc2⟩, hcmvt⟩ := exists_deriv_eq_slope f (by linarith : x₀ < x₀ + r)
    hf1.continuous.continuousOn hf1.differentiableOn
  have hdc_np : deriv f c ≤ 0 := by
    rw [hcmvt, add_sub_cancel_left]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfx) hr_pos.le
  have hgt := hslope (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hc1)]
    have hlt : r < δ₁ := (div_le_div_of_nonneg_right (min_le_left _ _)
      zero_le_two).trans_lt (half_lt_self hδ₁)
    linarith) (sub_pos.mpr hc1)
  rw [add_sub_cancel x₀ c, hmax.deriv_eq_zero, sub_zero, smul_eq_mul] at hgt
  linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sub_pos.mpr hc1).le) hdc_np]

private lemma periodicEigenvalue_adjoint_unit {T : ℝ} (hT : 0 < T) {b c : ℝ → ℝ}
    (hb_cd : ContDiff ℝ 1 b) (hc_cont : Continuous c)
    (hb_per : Function.Periodic b T) (hc_per : Function.Periodic c T) :
    periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ -b x) (fun x ↦ c x - deriv b x) =
      periodicEigenvalue T (fun _ ↦ 1) b c := by
  have hadj := periodicEigenvalue_adjoint_eq hT (contDiff_const : ContDiff ℝ 2 (fun _ ↦ (1 : ℝ)))
    hb_cd hc_cont (fun _ ↦ rfl) hb_per hc_per (fun _ ↦ zero_lt_one)
  convert hadj using 2 <;> ext x <;> simp [sub_eq_add_neg, add_comm]

private lemma divForm_hasDerivAt {T : ℝ} {P R : ℝ → ℝ} {s k : ℝ} {φ : ℝ → ℝ}
    (hP_cd : ContDiff ℝ 2 P)
    (hφ : IsPeriodicEllipticEigenpair T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R k φ) (x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (s * P y) * deriv φ y)
      ((k - R x) * Real.exp (s * P x) * φ x) x := by
  have hP1 := hP_cd.differentiable two_ne_zero
  have hφ2 := differentiable_deriv_of_two hφ.contDiff
  refine ((hasDerivAt_exp_mul hP1 s x).mul (hφ2 x).hasDerivAt).congr_deriv ?_
  have he := hφ.eigen_eq x; rw [periodicEllipticOp_apply] at he
  linear_combination Real.exp (s * P x) * he

private lemma rayleigh_lower_bound_divForm {T : ℝ} (hT : 0 < T) {P R : ℝ → ℝ}
    (hP_cd : ContDiff ℝ 2 P) (hR_cont : Continuous R)
    (hP_per : Function.Periodic P T) (hR_per : Function.Periodic R T) (s : ℝ)
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ 1 φ) (hφ_per : Function.Periodic φ T) :
    ∫ x in (0 : ℝ)..T, (R x * Real.exp (s * P x) * φ x ^ 2 -
        Real.exp (s * P x) * deriv φ x ^ 2) ≤
      periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R *
        ∫ x in (0 : ℝ)..T, Real.exp (s * P x) * φ x ^ 2 := by
  have hdP_cont : Continuous (deriv P) := (contDiff_deriv_of_two hP_cd).continuous
  have hv := isPeriodicEllipticEigenpair_periodicEigenvalue hT continuous_const
    (by fun_prop : Continuous fun x ↦ s * deriv P x) hR_cont (fun _ ↦ rfl)
    (fun x ↦ congrArg (s * ·) (hP_per.deriv x)) hR_per (fun _ ↦ zero_lt_one)
  let k := periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R
  let v := periodicEigenfunction T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R
  let p : ℝ → ℝ := fun x ↦ Real.exp (s * P x)
  have hP_cont := hP_cd.continuous; have hφ_cont := hφ_cd.continuous
  have hdφ_cont := (contDiff_one_iff_deriv.mp hφ_cd).2
  have hv_cont := hv.continuous; have hdv_cont := (contDiff_deriv_of_two hv.contDiff).continuous
  have hp_cont : Continuous p := by fun_prop
  let Q : ℝ → ℝ := fun x ↦ p x * deriv v x * (φ x ^ 2 / v x)
  have hQ_deriv : ∀ x, HasDerivAt Q
      ((k - R x) * p x * φ x ^ 2 + p x * deriv φ x ^ 2 -
        p x * (deriv φ x - φ x * (deriv v x / v x)) ^ 2) x := fun x ↦ by
    have hsq : HasDerivAt (fun y ↦ φ y ^ 2) (2 * φ x * deriv φ x) x :=
      ((hφ_cd.differentiable one_ne_zero x).hasDerivAt.pow 2).congr_deriv (by ring)
    have hD2 : HasDerivAt (fun y ↦ φ y ^ 2 / v y)
        ((2 * φ x * deriv φ x * v x - φ x ^ 2 * deriv v x) / v x ^ 2) x :=
      (hsq.div (hv.contDiff.differentiable two_ne_zero x).hasDerivAt (hv.pos x).ne').congr_deriv
        (by ring)
    refine ((divForm_hasDerivAt hP_cd hv x).mul hD2).congr_deriv ?_
    dsimp only [k, v, p]; field_simp [(hv.pos x).ne']; ring
  have hdiv_cont : Continuous (fun x ↦ deriv v x / v x) :=
    hdv_cont.div hv_cont fun x ↦ (hv.pos x).ne'
  have hi1 : IntervalIntegrable (fun x ↦ (k - R x) * p x * φ x ^ 2 + p x * deriv φ x ^ 2)
      volume 0 T := (by fun_prop : Continuous _).intervalIntegrable 0 T
  have hi2 : IntervalIntegrable (fun x ↦ p x * (deriv φ x - φ x * (deriv v x / v x)) ^ 2)
      volume 0 T := (by fun_prop : Continuous _).intervalIntegrable 0 T
  have hint_zero := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hQ_deriv x)
    (hi1.sub hi2)
  have hQT : Q T = Q 0 := by
    change p T * deriv v T * (φ T ^ 2 / v T) = p 0 * deriv v 0 * (φ 0 ^ 2 / v 0)
    have h1 := hP_per 0; have h2 := hv.periodic 0; have h3 := hv.periodic.deriv 0
    have h4 := hφ_per 0
    simp only [zero_add] at h1 h2 h3 h4; dsimp only [p, v]; rw [h1, h2, h3, h4]
  rw [hQT, sub_self, intervalIntegral.integral_sub hi1 hi2] at hint_zero
  have hp_rem : 0 ≤ ∫ x in (0 : ℝ)..T, p x * (deriv φ x - φ x * (deriv v x / v x)) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun x _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hiA : IntervalIntegrable (fun x ↦ k * (p x * φ x ^ 2)) volume 0 T :=
    (by fun_prop : Continuous _).intervalIntegrable 0 T
  have hiB : IntervalIntegrable (fun x ↦ R x * p x * φ x ^ 2 - p x * deriv φ x ^ 2) volume 0 T :=
    (by fun_prop : Continuous _).intervalIntegrable 0 T
  have hsplit : (fun x ↦ (k - R x) * p x * φ x ^ 2 + p x * deriv φ x ^ 2) =
      fun x ↦ k * (p x * φ x ^ 2) - (R x * p x * φ x ^ 2 - p x * deriv φ x ^ 2) := by
    ext x; ring
  rw [hsplit, intervalIntegral.integral_sub hiA hiB, intervalIntegral.integral_const_mul]
    at hint_zero
  dsimp only [k, p] at hint_zero ⊢; linarith

private lemma intervalIntegral_cauchySchwarz {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * ∫ x in a..b, g x ^ 2 := by
  let A : ℝ := ∫ x in a..b, f x ^ 2; let B : ℝ := ∫ x in a..b, f x * g x
  let C : ℝ := ∫ x in a..b, g x ^ 2
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg (f x)
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 + 2 * B * t + C := fun t ↦ by
    have hnn : 0 ≤ ∫ x in a..b, (t * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _
    have hexp : (fun x ↦ (t * f x + g x) ^ 2) =
        fun x ↦ t ^ 2 * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 := by ext x; ring
    have hi1 : IntervalIntegrable (fun x ↦ t ^ 2 * f x ^ 2) volume a b :=
      (by fun_prop : Continuous _).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun x ↦ 2 * t * (f x * g x)) volume a b :=
      (by fun_prop : Continuous _).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun x ↦ g x ^ 2) volume a b :=
      (by fun_prop : Continuous _).intervalIntegrable a b
    rw [hexp, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hnn
    linarith
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have hB0 : B = 0 := by
      by_contra hB
      have h := hquad (-(C + 1) / (2 * B))
      rw [← hA0, zero_mul, zero_add] at h
      have : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by
        field_simp [mul_ne_zero two_ne_zero hB]; ring
      linarith
    change B ^ 2 ≤ A * C; rw [← hA0, hB0]; norm_num
  · have hmul : 0 ≤ A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) :=
      mul_nonneg hA_pos.le (hquad (-B / A))
    have : A * (A * (-B / A) ^ 2 + 2 * B * (-B / A) + C) = A * C - B ^ 2 := by
      field_simp [hA_pos.ne']; ring
    change B ^ 2 ≤ A * C; linarith

private lemma intervalIntegral_le_period_of_nonneg {T a b : ℝ} {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f T) (hf_nn : ∀ x, 0 ≤ f x)
    (hbaT : b - a ≤ T) :
    ∫ x in a..b, f x ≤ ∫ x in (0 : ℝ)..T, f x := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf_cont.intervalIntegrable a b) (hf_cont.intervalIntegrable b (a + T))
  have hnn : 0 ≤ ∫ x in b..(a + T), f x :=
    intervalIntegral.integral_nonneg (by linarith) fun x _ ↦ hf_nn x
  have h2 : ∫ x in a..(a + T), f x = ∫ x in (0 : ℝ)..T, f x := by
    simpa [zero_add] using hf_per.intervalIntegral_add_eq a 0
  linarith

end Helpers

/-! ### 2. Large-Advection Concentration Limits -/

section ConcentrationLimits

/-- A continuous `T`-periodic function (`T > 0`) has at least one local maximum. -/
theorem nonempty_localMax_of_nondegenerate {T : ℝ} (hT : 0 < T) {P : ℝ → ℝ}
    (hP_cont : Continuous P) (hP_per : Function.Periodic P T) :
    {y | IsLocalMax P y}.Nonempty := by
  obtain ⟨xm, _, hmax⟩ := exists_periodic_isMax hT hP_cont hP_per
  exact ⟨xm, Filter.Eventually.of_forall hmax⟩

/-- A continuous `T`-periodic function (`T > 0`) has at least one local minimum. -/
theorem nonempty_localMin_of_nondegenerate {T : ℝ} (hT : 0 < T) {P : ℝ → ℝ}
    (hP_cont : Continuous P) (hP_per : Function.Periodic P T) :
    {y | IsLocalMin P y}.Nonempty := by
  obtain ⟨xm, _, hmin⟩ := exists_periodic_isMin hT hP_cont hP_per
  exact ⟨xm, Filter.Eventually.of_forall hmin⟩

/-- The image of `{y | IsLocalMax P y}` under a continuous `T`-periodic `R` (`T > 0`) is
bounded above. -/
theorem bddAbove_image_localMax {T : ℝ} (hT : 0 < T) (P : ℝ → ℝ) {R : ℝ → ℝ}
    (hR_cont : Continuous R) (hR_per : Function.Periodic R T) :
    BddAbove (R '' {y | IsLocalMax P y}) := by
  obtain ⟨xm, _, hmax⟩ := exists_periodic_isMax hT hR_cont hR_per
  exact ⟨R xm, by rintro _ ⟨y, _, rfl⟩; exact hmax y⟩

/-- The image of `{y | IsLocalMin P y}` under a continuous `T`-periodic `R` (`T > 0`) is
bounded above. -/
theorem bddAbove_image_localMin {T : ℝ} (hT : 0 < T) (P : ℝ → ℝ) {R : ℝ → ℝ}
    (hR_cont : Continuous R) (hR_per : Function.Periodic R T) :
    BddAbove (R '' {y | IsLocalMin P y}) := by
  obtain ⟨xm, _, hmax⟩ := exists_periodic_isMax hT hR_cont hR_per
  exact ⟨R xm, by rintro _ ⟨y, _, rfl⟩; exact hmax y⟩

private lemma unimodal_of_no_localMax {P : ℝ → ℝ} (hP_cont : Continuous P) (a b c₀ d₀ : ℝ)
    (hno : ∀ z ∈ Ioo a b, ¬ IsLocalMax P z) (hac : a < c₀) (hcd : c₀ ≤ d₀) (hdb : d₀ < b) :
    ∃ z₀ ∈ Icc c₀ d₀, StrictAntiOn P (Icc c₀ z₀) ∧ StrictMonoOn P (Icc z₀ d₀) := by
  have hqc : ∀ u v w, u ∈ Ioo a b → w ∈ Ioo a b → u < v → v < w → P v ≤ max (P u) (P w) := by
    intro u v w hu hw huv hvw; by_contra! hgt
    obtain ⟨z, hz, hz_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (huv.trans hvw).le) hP_cont.continuousOn
    have hPz : max (P u) (P w) < P z := hgt.trans_le (hz_max ⟨huv.le, hvw.le⟩)
    have hzu : z ≠ u := fun h ↦ by rw [h] at hPz; linarith [le_max_left (P u) (P w)]
    have hzw : z ≠ w := fun h ↦ by rw [h] at hPz; linarith [le_max_right (P u) (P w)]
    have hz_oo : z ∈ Ioo u w := ⟨lt_of_le_of_ne hz.1 hzu.symm, lt_of_le_of_ne hz.2 hzw⟩
    exact hno z ⟨hu.1.trans hz_oo.1, hz_oo.2.trans hw.2⟩
      (Filter.eventually_of_mem (Icc_mem_nhds hz_oo.1 hz_oo.2) fun t ht ↦ hz_max ht)
  have hno_const : ∀ u v, u ∈ Ioo a b → v ∈ Ioo a b → u < v →
      ¬ (∀ w ∈ Icc u v, P w = P u) := fun u v hu hv huv hc ↦ by
    have hm_oo : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
    exact hno ((u + v) / 2) ⟨hu.1.trans hm_oo.1, hm_oo.2.trans hv.2⟩
      (Filter.eventually_of_mem (Icc_mem_nhds hm_oo.1 hm_oo.2) fun t ht ↦ by
        rw [hc t ht, hc ((u + v) / 2) (Ioo_subset_Icc_self hm_oo)])
  obtain ⟨z₀, hz₀, hz₀_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hcd)
    hP_cont.continuousOn
  have sub_oo : ∀ t ∈ Icc c₀ d₀, t ∈ Ioo a b := fun t ht ↦ ⟨hac.trans_le ht.1, ht.2.trans_lt hdb⟩
  have hanti_w : AntitoneOn P (Icc c₀ z₀) := fun u hu v hv huv ↦ by
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · rfl
    · by_contra! hgt
      have hmin : P z₀ ≤ P u := hz₀_min ⟨hu.1, hu.2.trans hz₀.2⟩
      have hv_lt : v < z₀ := lt_of_le_of_ne hv.2 fun h ↦ by rw [h] at hgt; linarith
      linarith [hqc u v z₀ (sub_oo u ⟨hu.1, hu.2.trans hz₀.2⟩) (sub_oo z₀ hz₀) huv_lt hv_lt,
        max_eq_left hmin]
  have hmono_w : MonotoneOn P (Icc z₀ d₀) := fun u hu v hv huv ↦ by
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · rfl
    · by_contra! hgt
      have hmin : P z₀ ≤ P v := hz₀_min ⟨hz₀.1.trans hv.1, hv.2⟩
      have hz_lt : z₀ < u := lt_of_le_of_ne hu.1 fun h ↦ by rw [← h] at hgt; linarith
      linarith [hqc z₀ u v (sub_oo z₀ hz₀) (sub_oo v ⟨hz₀.1.trans hv.1, hv.2⟩) hz_lt huv_lt,
        max_eq_right hmin]
  refine ⟨z₀, hz₀, fun u hu v hv huv ↦ ?_, fun u hu v hv huv ↦ ?_⟩
  · refine lt_of_le_of_ne (hanti_w hu hv huv.le) fun heq ↦ hno_const u v
      (sub_oo u ⟨hu.1, hu.2.trans hz₀.2⟩) (sub_oo v ⟨hv.1, hv.2.trans hz₀.2⟩) huv fun w hw ↦ ?_
    linarith [hanti_w hu ⟨hu.1.trans hw.1, hw.2.trans hv.2⟩ hw.1,
      hanti_w ⟨hu.1.trans hw.1, hw.2.trans hv.2⟩ hv hw.2]
  · refine lt_of_le_of_ne (hmono_w hu hv huv.le) fun heq ↦ hno_const u v
      (sub_oo u ⟨hz₀.1.trans hu.1, hu.2⟩) (sub_oo v ⟨hz₀.1.trans hv.1, hv.2⟩) huv fun w hw ↦ ?_
    linarith [hmono_w hu ⟨hu.1.trans hw.1, hw.2.trans hv.2⟩ hw.1,
      hmono_w ⟨hu.1.trans hw.1, hw.2.trans hv.2⟩ hv hw.2]

private lemma normalized_eigenpair_energy_bound {T : ℝ} (hT : 0 < T) {P R : ℝ → ℝ}
    (hP_cd : ContDiff ℝ 2 P) (hR_cont : Continuous R)
    (hP_per : Function.Periodic P T) (hR_per : Function.Periodic R T)
    {R_min R_max : ℝ} (hR_lo : ∀ x, R_min ≤ R x) (hR_hi : ∀ x, R x ≤ R_max) (s : ℝ) :
    ∃ v : ℝ → ℝ, ContDiff ℝ 2 v ∧ Function.Periodic v T ∧ (∀ x, 0 < v x) ∧
      (∫ x in (0 : ℝ)..T, Real.exp (s * P x) * v x ^ 2 = 1) ∧
      (∫ x in (0 : ℝ)..T, Real.exp (s * P x) * deriv v x ^ 2 ≤ R_max - R_min) ∧
      periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R ≤
        ∫ x in (0 : ℝ)..T, R x * (Real.exp (s * P x) * v x ^ 2) := by
  have hdP_cont := (contDiff_deriv_of_two hP_cd).continuous
  have hb_cont : Continuous (fun x ↦ s * deriv P x) := continuous_const.mul hdP_cont
  have hb_per : Function.Periodic (fun x ↦ s * deriv P x) T := fun x ↦
    congrArg (s * ·) (hP_per.deriv x)
  have hw := isPeriodicEllipticEigenpair_periodicEigenvalue hT continuous_const hb_cont hR_cont
    (fun _ ↦ rfl) hb_per hR_per (fun _ ↦ zero_lt_one)
  let k := periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R
  let w := periodicEigenfunction T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R
  let p : ℝ → ℝ := fun x ↦ Real.exp (s * P x)
  have hP_cont := hP_cd.continuous; have hw_cont := hw.continuous
  have hp_cont : Continuous p := by fun_prop
  have hp_per : Function.Periodic p T := fun x ↦ by dsimp only [p]; rw [hP_per x]
  let I : ℝ := ∫ x in (0 : ℝ)..T, p x * w x ^ 2
  have hI_pos : 0 < I := intervalIntegral.intervalIntegral_pos_of_pos_on
    ((by fun_prop : Continuous _).intervalIntegrable 0 T)
    (fun x _ ↦ mul_pos (Real.exp_pos _) (sq_pos_of_pos (hw.pos x))) hT
  let v : ℝ → ℝ := fun x ↦ (Real.sqrt I)⁻¹ * w x
  have hv := hw.const_mul (inv_pos.mpr (Real.sqrt_pos.mpr hI_pos))
  change IsPeriodicEllipticEigenpair T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R k v at hv
  have hL2 : ∫ x in (0 : ℝ)..T, p x * v x ^ 2 = 1 := by
    have heq : (fun x ↦ p x * v x ^ 2) = fun x ↦ (Real.sqrt I)⁻¹ ^ 2 * (p x * w x ^ 2) := by
      ext x; dsimp only [v]; ring
    rw [heq, intervalIntegral.integral_const_mul, inv_pow, Real.sq_sqrt hI_pos.le]
    exact inv_mul_cancel₀ hI_pos.ne'
  have hv_cont := hv.continuous; have hdv_cont := (contDiff_deriv_of_two hv.contDiff).continuous
  let G : ℝ → ℝ := fun x ↦ p x * deriv v x * v x
  have hG_deriv : ∀ x, HasDerivAt G ((k - R x) * p x * v x ^ 2 + p x * deriv v x ^ 2) x :=
    fun x ↦ ((divForm_hasDerivAt hP_cd hv x).mul
      (hv.contDiff.differentiable two_ne_zero x).hasDerivAt).congr_deriv (by ring)
  have hi1 : IntervalIntegrable (fun x ↦ k * (p x * v x ^ 2)) volume 0 T :=
    (by fun_prop : Continuous _).intervalIntegrable 0 T
  have hi2 : IntervalIntegrable (fun x ↦ R x * (p x * v x ^ 2)) volume 0 T :=
    (by fun_prop : Continuous _).intervalIntegrable 0 T
  have hi3 : IntervalIntegrable (fun x ↦ p x * deriv v x ^ 2) volume 0 T :=
    (by fun_prop : Continuous _).intervalIntegrable 0 T
  have hint0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hG_deriv x)
    ((by fun_prop : Continuous _).intervalIntegrable 0 T)
  have hGT : G T = G 0 := by
    change p T * deriv v T * v T = p 0 * deriv v 0 * v 0
    have h1 := hp_per 0; have h2 := hv.periodic.deriv 0; have h3 := hv.periodic 0
    simp only [zero_add] at h1 h2 h3; rw [h1, h2, h3]
  have hsplit : (fun x ↦ (k - R x) * p x * v x ^ 2 + p x * deriv v x ^ 2) =
      fun x ↦ k * (p x * v x ^ 2) - R x * (p x * v x ^ 2) + p x * deriv v x ^ 2 := by
    ext x; ring
  rw [hGT, sub_self, hsplit, intervalIntegral.integral_add (hi1.sub hi2) hi3,
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul, hL2, mul_one]
    at hint0
  have hH1_nn : 0 ≤ ∫ x in (0 : ℝ)..T, p x * deriv v x ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun x _ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hk_ge := le_periodicEigenvalue_of_le hT continuous_const hb_cont hR_cont (fun _ ↦ rfl) hb_per
    hR_per (fun _ ↦ zero_lt_one) hR_lo
  have hint_R_le : ∫ x in (0 : ℝ)..T, R x * (p x * v x ^ 2) ≤ R_max := by
    calc ∫ x in (0 : ℝ)..T, R x * (p x * v x ^ 2)
        ≤ ∫ x in (0 : ℝ)..T, R_max * (p x * v x ^ 2) :=
          intervalIntegral.integral_mono_on hT.le hi2
            ((by fun_prop : Continuous _).intervalIntegrable 0 T) fun x _ ↦
            mul_le_mul_of_nonneg_right (hR_hi x) (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      _ = R_max := by rw [intervalIntegral.integral_const_mul, hL2, mul_one]
  exact ⟨v, hv.contDiff, hv.periodic, hv.pos, hL2, by linarith, by linarith⟩

private lemma integral_exp_sq_tendsto_zero_of_strictAntiOn {T : ℝ} {P : ℝ → ℝ}
    (hP_cd : ContDiff ℝ 2 P) (hP_per : Function.Periodic P T)
    {c d δ C_R : ℝ} (hcd : c ≤ d) (hδ : 0 < δ) (hδT : δ ≤ T) (hC_R : 0 ≤ C_R)
    (hanti : StrictAntiOn P (Icc (c - δ) d)) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ S₀ : ℝ, ∀ s ≥ S₀, ∀ v : ℝ → ℝ, ContDiff ℝ 2 v → Function.Periodic v T →
      (∫ x in (0 : ℝ)..T, Real.exp (s * P x) * v x ^ 2 = 1) →
      (∫ x in (0 : ℝ)..T, Real.exp (s * P x) * deriv v x ^ 2 ≤ C_R) →
      ∫ x in c..d, Real.exp (s * P x) * v x ^ 2 ≤ ε' := by
  let η : ℝ := min δ (ε' / (4 * (d - c + 1) * (C_R + 1)))
  have hη0 : 0 < η := lt_min hδ (by positivity)
  have hηδ : η ≤ δ := min_le_left _ _; have hηT : η ≤ T := hηδ.trans hδT
  have hη_bound : (d - c) * (2 * η * C_R) ≤ ε' / 2 := by
    have hdc0 : 0 ≤ d - c := sub_nonneg.mpr hcd
    have hp1 : 0 < d - c + 1 := by linarith
    have hp2 : 0 < C_R + 1 := by linarith
    have hfac : ((d - c) / (d - c + 1)) * (C_R / (C_R + 1)) ≤ 1 * 1 :=
      mul_le_mul ((div_le_one hp1).mpr (by linarith)) ((div_le_one hp2).mpr (by linarith))
        (div_nonneg hC_R hp2.le) zero_le_one
    have heq : (d - c) * (2 * (ε' / (4 * (d - c + 1) * (C_R + 1))) * C_R) =
        (ε' / 2) * (((d - c) / (d - c + 1)) * (C_R / (C_R + 1))) := by
      field_simp [hp1.ne', hp2.ne']; ring
    calc (d - c) * (2 * η * C_R) ≤ (d - c) * (2 * (ε' / (4 * (d - c + 1) * (C_R + 1))) * C_R) := by
          have := min_le_right δ (ε' / (4 * (d - c + 1) * (C_R + 1))); gcongr
      _ ≤ ε' / 2 := by rw [heq]; nlinarith
  have hP_cont := hP_cd.continuous
  obtain ⟨xm, hxm, hxm_min⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hcd)
    (Continuous.continuousOn (by fun_prop : Continuous (fun x ↦ P (x - η / 2) - P x)))
  let Δ : ℝ := P (xm - η / 2) - P xm
  have hΔ_pos : 0 < Δ := sub_pos.mpr (hanti ⟨by linarith [hxm.1], by linarith [hxm.2]⟩
    ⟨by linarith [hxm.1], hxm.2⟩ (by linarith))
  have htend : Tendsto (fun s ↦ (d - c) * ((4 / η) * Real.exp (-s * Δ))) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hΔ_pos)))
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.mp (htend.eventually (Iic_mem_nhds (half_pos hε')))
  refine ⟨max S₁ 0, fun s hs v hv_cd hv_per hL2 hH1 ↦ ?_⟩
  have hs0 : 0 ≤ s := (le_max_right S₁ 0).trans hs
  let p : ℝ → ℝ := fun x ↦ Real.exp (s * P x)
  have hv_cont := hv_cd.continuous; have hdv_cont := (contDiff_deriv_of_two hv_cd).continuous
  have hp_cont : Continuous p := by fun_prop
  have hp_per : Function.Periodic p T := fun x ↦ by dsimp only [p]; rw [hP_per x]
  have hpf_cont : Continuous (fun t ↦ p t * v t ^ 2) := by fun_prop
  have hpf_per : Function.Periodic (fun t ↦ p t * v t ^ 2) T := fun t ↦ by
    dsimp only; rw [hp_per t, hv_per t]
  have hpd_cont : Continuous (fun t ↦ p t * deriv v t ^ 2) := by fun_prop
  have hpd_per : Function.Periodic (fun t ↦ p t * deriv v t ^ 2) T := fun t ↦ by
    dsimp only; rw [hp_per t, hv_per.deriv t]
  have hpt : ∀ x ∈ Icc c d, p x * v x ^ 2 ≤ (4 / η) * Real.exp (-s * Δ) + 2 * η * C_R := by
    intro x hx
    have hxy_pt : ∀ y ∈ Icc (x - η) (x - η / 2),
        p x * v x ^ 2 ≤ 2 * Real.exp (-s * Δ) * (p y * v y ^ 2) + 2 * η * C_R := fun y hy ↦ by
      have hy_lt_x : y ≤ x := by linarith [hy.2]
      have hy_mem : y ∈ Icc (c - δ) d := ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
      have hx_mem : x ∈ Icc (c - δ) d := ⟨by linarith [hx.1], hx.2⟩
      have hftc : v x = v y + ∫ t in y..x, deriv v t := by
        linarith [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ (hv_cd.differentiable two_ne_zero t).hasDerivAt)
          (hdv_cont.intervalIntegrable y x)]
      have hsq : v x ^ 2 ≤ 2 * v y ^ 2 + 2 * (∫ t in y..x, deriv v t) ^ 2 := by
        rw [hftc]; nlinarith [sq_nonneg (v y - ∫ t in y..x, deriv v t)]
      have hcs : (∫ t in y..x, deriv v t) ^ 2 ≤ η * ∫ t in y..x, deriv v t ^ 2 := by
        have h1 := intervalIntegral_cauchySchwarz hy_lt_x
          (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ)) hdv_cont
        simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
        have hint_nn : 0 ≤ ∫ t in y..x, deriv v t ^ 2 :=
          intervalIntegral.integral_nonneg hy_lt_x fun _ _ ↦ sq_nonneg _
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [hy.1]) hint_nn)
      have hint_le : p x * ∫ t in y..x, deriv v t ^ 2 ≤ ∫ t in y..x, p t * deriv v t ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hy_lt_x
          ((by fun_prop : Continuous _).intervalIntegrable y x) (hpd_cont.intervalIntegrable y x)
          fun t ht ↦ mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (hanti.antitoneOn ⟨hy_mem.1.trans ht.1, ht.2.trans hx_mem.2⟩ hx_mem ht.2) hs0))
            (sq_nonneg _)
      have hterm2 : p x * (∫ t in y..x, deriv v t) ^ 2 ≤ η * C_R := by
        have hp1 := (intervalIntegral_le_period_of_nonneg (a := y) (b := x) hpd_cont hpd_per
          (fun t ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
          (by linarith [hy.1])).trans hH1
        calc p x * (∫ t in y..x, deriv v t) ^ 2 ≤ η * (p x * ∫ t in y..x, deriv v t ^ 2) := by
              nlinarith [mul_le_mul_of_nonneg_left hcs (Real.exp_pos (s * P x)).le]
          _ ≤ η * (∫ t in y..x, p t * deriv v t ^ 2) := mul_le_mul_of_nonneg_left hint_le hη0.le
          _ ≤ η * C_R := mul_le_mul_of_nonneg_left hp1 hη0.le
      have hterm1 : p x ≤ Real.exp (-s * Δ) * p y := by
        have hPy := hanti.antitoneOn hy_mem ⟨by linarith [hx.1], by linarith [hx.2]⟩ hy.2
        have hPΔ : Δ ≤ P y - P x := by linarith [show Δ ≤ P (x - η / 2) - P x from hxm_min hx]
        dsimp only [p]; rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hmul1 : p x * v y ^ 2 ≤ Real.exp (-s * Δ) * (p y * v y ^ 2) :=
        (mul_le_mul_of_nonneg_right hterm1 (sq_nonneg _)).trans_eq (by ring)
      have hmul2 := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (s * P x)).le
      linarith
    have hi_a : IntervalIntegrable (fun y ↦ 2 * Real.exp (-s * Δ) * (p y * v y ^ 2)) volume
        (x - η) (x - η / 2) := (by fun_prop : Continuous _).intervalIntegrable _ _
    have hi_b : IntervalIntegrable (fun _ ↦ 2 * η * C_R) volume (x - η) (x - η / 2) :=
      intervalIntegrable_const
    have hint_y := intervalIntegral.integral_mono_on (by linarith : x - η ≤ x - η / 2)
      intervalIntegrable_const (hi_a.add hi_b) hxy_pt
    have hL2_sub : ∫ y in (x - η)..(x - η / 2), p y * v y ^ 2 ≤ 1 :=
      (intervalIntegral_le_period_of_nonneg (a := x - η) (b := x - η / 2) hpf_cont hpf_per
        (fun t ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (by linarith)).trans hL2.le
    rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add hi_a hi_b,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hint_y
    have heq : (η / 2) * ((4 / η) * Real.exp (-s * Δ) + 2 * η * C_R) =
        2 * Real.exp (-s * Δ) + (η / 2) * (2 * η * C_R) := by field_simp [hη0.ne']; ring
    have hprod := mul_le_mul_of_nonneg_left hL2_sub
      (mul_nonneg zero_le_two (Real.exp_pos (-s * Δ)).le)
    have hcomb : (η / 2) * (p x * v x ^ 2) ≤
        (η / 2) * ((4 / η) * Real.exp (-s * Δ) + 2 * η * C_R) := by
      have : (x - η / 2) - (x - η) = η / 2 := by ring
      rw [this] at hint_y; linarith
    exact le_of_mul_le_mul_left hcomb (half_pos hη0)
  have hbd : ∫ x in c..d, p x * v x ^ 2 ≤ (d - c) * ((4 / η) * Real.exp (-s * Δ) + 2 * η * C_R) :=
    calc ∫ x in c..d, p x * v x ^ 2
        ≤ ∫ _ in c..d, ((4 / η) * Real.exp (-s * Δ) + 2 * η * C_R) :=
          intervalIntegral.integral_mono_on hcd (hpf_cont.intervalIntegrable c d)
            intervalIntegrable_const hpt
      _ = (d - c) * ((4 / η) * Real.exp (-s * Δ) + 2 * η * C_R) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
  have hexp_le := hS₁ s ((le_max_left S₁ 0).trans hs)
  change ∫ x in c..d, p x * v x ^ 2 ≤ ε'
  linarith

private lemma integral_exp_sq_tendsto_zero_of_strictMonoOn {T : ℝ} {P : ℝ → ℝ}
    (hP_cd : ContDiff ℝ 2 P) (hP_per : Function.Periodic P T)
    {c d δ C_R : ℝ} (hcd : c ≤ d) (hδ : 0 < δ) (hδT : δ ≤ T) (hC_R : 0 ≤ C_R)
    (hmono : StrictMonoOn P (Icc c (d + δ))) {ε' : ℝ} (hε' : 0 < ε') :
    ∃ S₀ : ℝ, ∀ s ≥ S₀, ∀ v : ℝ → ℝ, ContDiff ℝ 2 v → Function.Periodic v T →
      (∫ x in (0 : ℝ)..T, Real.exp (s * P x) * v x ^ 2 = 1) →
      (∫ x in (0 : ℝ)..T, Real.exp (s * P x) * deriv v x ^ 2 ≤ C_R) →
      ∫ x in c..d, Real.exp (s * P x) * v x ^ 2 ≤ ε' := by
  let Q : ℝ → ℝ := fun x ↦ P (-x)
  have hQ_per : Function.Periodic Q T := fun x ↦ by
    dsimp only [Q]; rw [neg_add, ← sub_eq_add_neg, hP_per.sub_eq (-x)]
  obtain ⟨S₀, hS₀⟩ := integral_exp_sq_tendsto_zero_of_strictAntiOn (hP_cd.comp contDiff_neg) hQ_per
    (neg_le_neg hcd) hδ hδT hC_R
    (fun x hx y hy hxy ↦ hmono ⟨by linarith [hy.2], by linarith [hy.1]⟩
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ (neg_lt_neg hxy)) hε'
  refine ⟨S₀, fun s hs v hv_cd hv_per hL2 hH1 ↦ ?_⟩
  let w : ℝ → ℝ := fun x ↦ v (-x)
  have hw_per : Function.Periodic w T := fun x ↦ by
    dsimp only [w]; rw [neg_add, ← sub_eq_add_neg, hv_per.sub_eq (-x)]
  have hflip : ∀ (g : ℝ → ℝ), Function.Periodic g T →
      ∫ x in (0 : ℝ)..T, g (-x) = ∫ x in (0 : ℝ)..T, g x := fun g hg ↦ by
    have hcomp := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := T)
    have hsh := hg.intervalIntegral_add_eq (-T) 0
    rw [neg_add_cancel, zero_add] at hsh; rw [neg_zero] at hcomp; linarith
  have hw_L2 : ∫ x in (0 : ℝ)..T, Real.exp (s * Q x) * w x ^ 2 = 1 := by
    rw [← hL2]
    exact hflip (fun x ↦ Real.exp (s * P x) * v x ^ 2)
      fun x ↦ by dsimp only; rw [hP_per x, hv_per x]
  have hw_H1 : ∫ x in (0 : ℝ)..T, Real.exp (s * Q x) * deriv w x ^ 2 ≤ C_R := by
    have hv1 := hv_cd.differentiable two_ne_zero
    have hdw : ∀ x, deriv w x = -deriv v (-x) := fun x ↦
      (by simpa [w, Function.comp_def, mul_neg_one] using
        (hv1 (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg :
        HasDerivAt w (-deriv v (-x)) x).deriv
    have heq : (fun x ↦ Real.exp (s * Q x) * deriv w x ^ 2) =
        fun x ↦ Real.exp (s * P (-x)) * deriv v (-x) ^ 2 := funext fun x ↦ by
      dsimp only [Q]; rw [hdw x, neg_sq]
    rw [heq, hflip (fun x ↦ Real.exp (s * P x) * deriv v x ^ 2)
      fun x ↦ by dsimp only; rw [hP_per x, hv_per.deriv x]]
    exact hH1
  have hmain := hS₀ s hs w (hv_cd.comp contDiff_neg) hw_per hw_L2 hw_H1
  have hcomp := intervalIntegral.integral_comp_neg (fun x ↦ Real.exp (s * P x) * v x ^ 2)
    (a := -d) (b := -c)
  rw [neg_neg, neg_neg] at hcomp; exact hcomp ▸ hmain

private lemma integral_exp_sq_small_on_unimodal {T : ℝ} {P : ℝ → ℝ}
    (hP_cd : ContDiff ℝ 2 P) (hP_per : Function.Periodic P T)
    {y δ z₀ C_R : ℝ} (hδ : 0 < δ) (hδT : δ ≤ T) (hC_R : 0 ≤ C_R)
    (hanti : StrictAntiOn P (Icc (y - 2 * δ) z₀))
    (hmono : StrictMonoOn P (Icc z₀ (y + 2 * δ)))
    {ε' : ℝ} (hε' : 0 < ε') :
    ∃ S₀ : ℝ, ∀ s ≥ S₀, ∀ v : ℝ → ℝ, ContDiff ℝ 2 v → Function.Periodic v T →
      (∫ x in (0 : ℝ)..T, Real.exp (s * P x) * v x ^ 2 = 1) →
      (∫ x in (0 : ℝ)..T, Real.exp (s * P x) * deriv v x ^ 2 ≤ C_R) →
      ∫ x in (y - δ)..(y + δ), Real.exp (s * P x) * v x ^ 2 ≤ ε' := by
  by_cases h1 : y + δ ≤ z₀
  · exact integral_exp_sq_tendsto_zero_of_strictAntiOn hP_cd hP_per (by linarith) hδ hδT hC_R
      (hanti.mono fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans h1⟩) hε'
  · by_cases h2 : z₀ ≤ y - δ
    · exact integral_exp_sq_tendsto_zero_of_strictMonoOn hP_cd hP_per (by linarith) hδ hδT hC_R
        (hmono.mono fun t ht ↦ ⟨h2.trans ht.1, by linarith [ht.2]⟩) hε'
    · push Not at h1 h2
      obtain ⟨S₁, hS₁⟩ := integral_exp_sq_tendsto_zero_of_strictAntiOn hP_cd hP_per h2.le hδ hδT
        hC_R (hanti.mono fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩) (half_pos hε')
      obtain ⟨S₂, hS₂⟩ := integral_exp_sq_tendsto_zero_of_strictMonoOn hP_cd hP_per h1.le hδ hδT
        hC_R (hmono.mono fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩) (half_pos hε')
      refine ⟨max S₁ S₂, fun s hs v hv_cd hv_per hL2 hH1 ↦ ?_⟩
      have hP_cont := hP_cd.continuous; have hv_cont := hv_cd.continuous
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((by fun_prop : Continuous fun x ↦ Real.exp (s * P x) * v x ^ 2).intervalIntegrable
          (y - δ) z₀)
        ((by fun_prop : Continuous fun x ↦ Real.exp (s * P x) * v x ^ 2).intervalIntegrable
          z₀ (y + δ))
      linarith [hS₁ s ((le_max_left S₁ S₂).trans hs) v hv_cd hv_per hL2 hH1,
        hS₂ s ((le_max_right S₁ S₂).trans hs) v hv_cd hv_per hL2 hH1]

private lemma periodic_smooth_bump_near {T y₀ δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδT : δ ≤ T / 4) :
    ∃ φ : ℝ → ℝ, ∃ δ₀ ∈ Ioo 0 δ, ContDiff ℝ 1 φ ∧ Function.Periodic φ T ∧
      (∀ y, |y - y₀| ≤ δ₀ → φ y = 1) ∧
      (∀ y ∈ Icc (y₀ - T / 2) (y₀ + T / 2), δ ≤ |y - y₀| → φ y = 0) ∧
      (∀ y, |y - y₀| < δ₀ → deriv φ y = 0) ∧
      (∀ y ∈ Icc (y₀ - T / 2) (y₀ + T / 2), δ < |y - y₀| → deriv φ y = 0) := by
  let d : ℝ → ℝ := fun y ↦ Real.sin (Real.pi * (y - y₀) / T) ^ 2
  have hd_cont : Continuous d := by fun_prop
  have hd_per : Function.Periodic d T := fun y ↦ by
    dsimp only [d]
    have harg : Real.pi * ((y + T) - y₀) / T = Real.pi * (y - y₀) / T + Real.pi := by
      field_simp [hT.ne']; ring
    rw [harg, Real.sin_add_pi, neg_sq]
  let r₂ : ℝ := Real.sin (Real.pi * δ / T) ^ 2; let r₁ : ℝ := r₂ / 2
  have hsin_pos : 0 < Real.sin (Real.pi * δ / T) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by have : Real.pi * δ / T ≤ Real.pi / 4 :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδT Real.pi_pos.le)
            hT.le).trans_eq (by field_simp [hT.ne'])
        linarith [Real.pi_pos])
  have hr₁_lt : r₁ < r₂ := half_lt_self (sq_pos_of_pos hsin_pos)
  let φ : ℝ → ℝ := fun y ↦ Real.smoothTransition ((r₂ - d y) / (r₂ - r₁))
  have hd_at : d y₀ < r₁ := by
    dsimp only [d]; simp [r₁, r₂, half_pos (sq_pos_of_pos hsin_pos)]
  obtain ⟨δ₀_raw, hδ₀_raw, hball₀⟩ := Metric.eventually_nhds_iff.mp
    ((hd_cont.continuousAt (x := y₀)).eventually (Iio_mem_nhds hd_at))
  let δ₀ : ℝ := min (δ / 2) (δ₀_raw / 2)
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_lt : δ₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hφ_one : ∀ y, |y - y₀| ≤ δ₀ → φ y = 1 := fun y hy ↦
    Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr hr₁_lt)).2 (by
      have hdy : d y < r₁ := hball₀ (by
        rw [Real.dist_eq]
        exact (hy.trans (min_le_right _ _)).trans_lt (half_lt_self hδ₀_raw))
      linarith))
  have hd_cmp : ∀ y ∈ Icc (y₀ - T / 2) (y₀ + T / 2),
      (δ ≤ |y - y₀| → r₂ ≤ d y) ∧ (δ < |y - y₀| → r₂ < d y) := fun y hy ↦ by
    let θ : ℝ := Real.pi * (y - y₀) / T
    have hθ_eq : |θ| = Real.pi * |y - y₀| / T := by
      dsimp only [θ]; rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hT]
    have hθ_bd : |θ| ≤ Real.pi / 2 := by
      have habs : |y - y₀| ≤ T / 2 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [hθ_eq]; calc Real.pi * |y - y₀| / T ≤ Real.pi * (T / 2) / T := by gcongr
        _ = Real.pi / 2 := by field_simp [hT.ne']
    have hsq_eq : Real.sin |θ| ^ 2 = d y := by
      dsimp only [d, θ]
      rcases le_total θ 0 with hθ | hθ
      · rw [abs_of_nonpos hθ, Real.sin_neg, neg_sq]
      · rw [abs_of_nonneg hθ]
    have hlo_mem : Real.pi * δ / T ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, div_nonneg (mul_nonneg Real.pi_pos.le hδ.le) hT.le],
       by have : Real.pi * δ / T ≤ Real.pi / 4 :=
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hδT Real.pi_pos.le)
              hT.le).trans_eq (by field_simp [hT.ne'])
          linarith [Real.pi_pos]⟩
    have hθ_mem : |θ| ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos, abs_nonneg θ], hθ_bd⟩
    refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
    · rw [← hsq_eq]; exact pow_le_pow_left₀ hsin_pos.le
        (Real.strictMonoOn_sin.monotoneOn hlo_mem hθ_mem (by rw [hθ_eq]; gcongr)) 2
    · rw [← hsq_eq]; exact pow_lt_pow_left₀
        (Real.strictMonoOn_sin hlo_mem hθ_mem (by rw [hθ_eq]; gcongr)) hsin_pos.le two_ne_zero
  have hd_cd : ContDiff ℝ 1 d := by dsimp only [d]; fun_prop
  refine ⟨φ, δ₀, ⟨hδ₀_pos, hδ₀_lt⟩,
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub hd_cd).div_const _),
    fun y ↦ by dsimp only [φ]; rw [hd_per y], hφ_one,
    fun y hy hdy ↦ Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg
        (by linarith [(hd_cmp y hy).1 hdy]) (sub_nonneg.mpr hr₁_lt.le)),
    fun y hy ↦ by
      have hev : φ =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := Filter.eventually_of_mem
        (Ioo_mem_nhds (by linarith [(abs_lt.mp hy).1] : y₀ - δ₀ < y)
          (by linarith [(abs_lt.mp hy).2] : y < y₀ + δ₀))
        fun z hz ↦ hφ_one z (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      simpa using hev.deriv_eq,
    fun y hy hdy ↦ by
      have hev : φ =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem
        (hd_cont.continuousAt.eventually (Ioi_mem_nhds ((hd_cmp y hy).2 hdy))) fun z hz ↦ by
          have hz' : r₂ < d z := hz
          exact Real.smoothTransition.zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hr₁_lt.le))
      simpa using hev.deriv_eq⟩

private lemma tendsto_periodicEigenvalue_drift_atTop_lower {T : ℝ} (hT : 0 < T) {P R : ℝ → ℝ}
    (hP_cd : ContDiff ℝ 2 P) (hR_cont : Continuous R)
    (hP_per : Function.Periodic P T) (hR_per : Function.Periodic R T)
    (hP_nd : ∀ y, (IsLocalMin P y ∨ IsLocalMax P y) → deriv (deriv P) y ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℝ, ∀ s ≥ S₀,
      sSup (R '' {y | IsLocalMax P y}) - ε ≤
        periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R := by
  let κ : ℝ := sSup (R '' {y | IsLocalMax P y})
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hy₀_gt⟩ := exists_lt_of_lt_csSup
    ((nonempty_localMax_of_nondegenerate hT hP_cd.continuous hP_per).image R)
    (by linarith : κ - ε / 2 < κ)
  have hddP_cont : Continuous (deriv (deriv P)) :=
    (contDiff_one_iff_deriv.mp (contDiff_deriv_of_two hP_cd)).2
  have hddy₀_lt : deriv (deriv P) y₀ < 0 :=
    lt_of_le_of_ne (deriv_deriv_nonpos_of_isLocalMax hP_cd hy₀) (hP_nd y₀ (Or.inr hy₀))
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
    (hddP_cont.continuousAt.eventually (Iio_mem_nhds hddy₀_lt))
  have hdP_anti : StrictAntiOn (deriv P) (ball y₀ δ₁) := strictAntiOn_of_deriv_neg
    (convex_ball y₀ δ₁) (contDiff_deriv_of_two hP_cd).continuous.continuousOn
    fun x hx ↦ hball₁ (interior_subset hx)
  have hP_mono_l : StrictMonoOn P (Icc (y₀ - δ₁ / 2) y₀) := strictMonoOn_of_deriv_pos
    (convex_Icc _ _) hP_cd.continuous.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; rw [← hy₀.deriv_eq_zero]
      have hx_ball : x ∈ ball y₀ δ₁ := by
        rw [mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hδ₁, hx.1], by linarith [hδ₁, hx.2]⟩
      exact hdP_anti hx_ball (mem_ball_self hδ₁) hx.2
  have hP_anti_r : StrictAntiOn P (Icc y₀ (y₀ + δ₁ / 2)) := strictAntiOn_of_deriv_neg
    (convex_Icc _ _) hP_cd.continuous.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx; rw [← hy₀.deriv_eq_zero]
      have hx_ball : x ∈ ball y₀ δ₁ := by
        rw [mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hδ₁, hx.1], by linarith [hδ₁, hx.2]⟩
      exact hdP_anti (mem_ball_self hδ₁) hx_ball hx.1
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp
    (hR_cont.continuousAt.eventually (Ioi_mem_nhds (by linarith : R y₀ - ε / 4 < R y₀)))
  let δ : ℝ := min (T / 4) (min (δ₁ / 2) (δ₂ / 2))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨φ, δ₀, ⟨hδ₀_pos, hδ₀_lt⟩, hφ_cd, hφ_per, hφ_one, hφ_zero, hdφ_small, hdφ_large⟩ :=
    periodic_smooth_bump_near hT hδ_pos (min_le_left _ _) (y₀ := y₀)
  have hδ1 : δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  let M_ann : ℝ := max (P (y₀ - δ₀)) (P (y₀ + δ₀))
  have hM_lt : M_ann < P y₀ := max_lt
    (hP_mono_l ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith))
    (hP_anti_r ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))
  let Δ : ℝ := (P y₀ - M_ann) / 2
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; linarith
  obtain ⟨δ₃_raw, hδ₃_raw, hball₃⟩ := Metric.eventually_nhds_iff.mp
    (hP_cd.continuous.continuousAt.eventually (Ioi_mem_nhds (by linarith : P y₀ - Δ < P y₀)))
  let δ₃ : ℝ := min δ₀ (δ₃_raw / 2)
  have hδ₃_pos : 0 < δ₃ := by positivity
  let C_φ : ℝ := ∫ y in (0 : ℝ)..T, deriv φ y ^ 2
  have hdφ_cont := (contDiff_one_iff_deriv.mp hφ_cd).2
  have hshift_fn : ∀ (g : ℝ → ℝ), Function.Periodic g T →
      ∫ y in (0 : ℝ)..T, g y = ∫ y in (y₀ - T / 2)..(y₀ + T / 2), g y := fun g hg ↦ by
    have hsh := hg.intervalIntegral_add_eq (y₀ - T / 2) 0
    rw [show y₀ - T / 2 + T = y₀ + T / 2 by ring, zero_add] at hsh; exact hsh.symm
  have hC_φ_eq : C_φ = ∫ y in (y₀ - T / 2)..(y₀ + T / 2), deriv φ y ^ 2 :=
    hshift_fn _ fun y ↦ congrArg (· ^ 2) (hφ_per.deriv y)
  have htend : Tendsto (fun s ↦ (C_φ / (2 * δ₃)) * Real.exp (-s * Δ)) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const hΔ_pos))
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.mp
    (htend.eventually (Iic_mem_nhds (by linarith : 0 < ε / 4)))
  refine ⟨max S₁ 0, fun s hs ↦ ?_⟩
  have hs0 : 0 ≤ s := (le_max_right S₁ 0).trans hs
  let p : ℝ → ℝ := fun y ↦ Real.exp (s * P y)
  have hP_cont := hP_cd.continuous; have hφ_cont := hφ_cd.continuous
  have hp_cont : Continuous p := by fun_prop
  have hp_per : Function.Periodic p T := fun y ↦ by dsimp only [p]; rw [hP_per y]
  have hD_lo : 2 * δ₃ * Real.exp (s * (P y₀ - Δ)) ≤ ∫ y in (0 : ℝ)..T, p y * φ y ^ 2 := by
    rw [hshift_fn _ fun y ↦ by rw [hp_per y, hφ_per y]]
    have hδ_T4 : δ ≤ T / 4 := min_le_left _ _
    have hsub : Ioc (y₀ - δ₃) (y₀ + δ₃) ⊆ Ioc (y₀ - T / 2) (y₀ + T / 2) :=
      Ioc_subset_Ioc (by linarith [min_le_left δ₀ (δ₃_raw / 2)])
        (by linarith [min_le_left δ₀ (δ₃_raw / 2)])
    have hset : ∫ y in (y₀ - δ₃)..(y₀ + δ₃), p y * φ y ^ 2 ≤
        ∫ y in (y₀ - T / 2)..(y₀ + T / 2), p y * φ y ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set ((by fun_prop : Continuous _).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self) (ae_of_all _ fun y ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        (Eventually.of_forall hsub)
    have hmid : 2 * δ₃ * Real.exp (s * (P y₀ - Δ)) ≤
        ∫ y in (y₀ - δ₃)..(y₀ + δ₃), p y * φ y ^ 2 := by
      calc 2 * δ₃ * Real.exp (s * (P y₀ - Δ))
          = ∫ _ in (y₀ - δ₃)..(y₀ + δ₃), Real.exp (s * (P y₀ - Δ)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ y in (y₀ - δ₃)..(y₀ + δ₃), p y * φ y ^ 2 :=
            intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              ((by fun_prop : Continuous _).intervalIntegrable _ _) fun y hy ↦ by
              rw [hφ_one y (le_trans (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
                (min_le_left _ _)), one_pow, mul_one]
              have hPy := hball₃ (y := y) (by
                rw [Real.dist_eq]
                exact (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩).trans_lt
                  ((min_le_right δ₀ (δ₃_raw / 2)).trans_lt (half_lt_self hδ₃_raw)))
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hPy.le hs0)
    linarith
  have hD_pos : 0 < ∫ y in (0 : ℝ)..T, p y * φ y ^ 2 :=
    lt_of_lt_of_le (mul_pos (mul_pos zero_lt_two hδ₃_pos) (Real.exp_pos _)) hD_lo
  have hN_hi : ∫ y in (0 : ℝ)..T, p y * deriv φ y ^ 2 ≤
      C_φ * Real.exp (s * (P y₀ - 2 * Δ)) := by
    rw [hshift_fn _ fun y ↦ by rw [hp_per y, hφ_per.deriv y],
      hC_φ_eq, ← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun y hy ↦ ?_
    by_cases h1 : |y - y₀| < δ₀
    · simp [hdφ_small y h1]
    · by_cases h2 : δ < |y - y₀|
      · simp [hdφ_large y hy h2]
      · push Not at h1 h2
        have hPy : P y ≤ P y₀ - 2 * Δ := by
          have hM_le : P y ≤ M_ann := by
            rcases le_total y y₀ with hyle | hyge
            · exact (hP_mono_l.monotoneOn ⟨by linarith [(abs_le.mp h2).1], hyle⟩
                ⟨by linarith, by linarith⟩
                (by linarith [abs_of_nonpos (sub_nonpos.mpr hyle)])).trans (le_max_left _ _)
            · exact (hP_anti_r.antitoneOn ⟨by linarith, by linarith⟩
                ⟨hyge, by linarith [(abs_le.mp h2).2]⟩
                (by linarith [abs_of_nonneg (sub_nonneg.mpr hyge)])).trans (le_max_right _ _)
          dsimp only [Δ]; linarith
        exact (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hPy hs0)) (sq_nonneg _)).trans_eq
          (mul_comm _ _)
  have hR_lo : (R y₀ - ε / 4) * ∫ y in (0 : ℝ)..T, p y * φ y ^ 2 ≤
      ∫ y in (0 : ℝ)..T, R y * p y * φ y ^ 2 := by
    rw [hshift_fn _ fun y ↦ by rw [hp_per y, hφ_per y],
      hshift_fn _ fun y ↦ by rw [hR_per y, hp_per y, hφ_per y],
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((by fun_prop : Continuous _).intervalIntegrable _ _)
      ((by fun_prop : Continuous _).intervalIntegrable _ _) fun y hy ↦ ?_
    by_cases hdy : δ ≤ |y - y₀|
    · simp [hφ_zero y hy hdy]
    · push Not at hdy
      have hRy := hball₂ (y := y) (by
        rw [Real.dist_eq]
        exact hdy.trans_le ((min_le_right _ _).trans ((min_le_right (δ₁ / 2) (δ₂ / 2)).trans
          (half_lt_self hδ₂).le)))
      calc (R y₀ - ε / 4) * (p y * φ y ^ 2) ≤ R y * (p y * φ y ^ 2) :=
            mul_le_mul_of_nonneg_right hRy.le (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        _ = R y * p y * φ y ^ 2 := by ring
  have hray := rayleigh_lower_bound_divForm hT hP_cd hR_cont hP_per hR_per s hφ_cd hφ_per
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 T)
    ((by fun_prop : Continuous _).intervalIntegrable 0 T)] at hray
  have hN_over_D : ∫ x in (0 : ℝ)..T, p x * deriv φ x ^ 2 ≤
      (ε / 4) * ∫ x in (0 : ℝ)..T, p x * φ x ^ 2 := by
    have hexp_eq : Real.exp (s * (P y₀ - 2 * Δ)) =
        Real.exp (-s * Δ) * Real.exp (s * (P y₀ - Δ)) := by rw [← Real.exp_add]; ring_nf
    calc ∫ x in (0 : ℝ)..T, p x * deriv φ x ^ 2 ≤ C_φ * Real.exp (s * (P y₀ - 2 * Δ)) := hN_hi
      _ = ((C_φ / (2 * δ₃)) * Real.exp (-s * Δ)) * (2 * δ₃ * Real.exp (s * (P y₀ - Δ))) := by
          rw [hexp_eq]; field_simp [hδ₃_pos.ne']
      _ ≤ (ε / 4) * (2 * δ₃ * Real.exp (s * (P y₀ - Δ))) :=
          mul_le_mul_of_nonneg_right (hS₁ s ((le_max_left S₁ 0).trans hs))
            (mul_nonneg (mul_nonneg zero_le_two hδ₃_pos.le) (Real.exp_pos _).le)
      _ ≤ (ε / 4) * ∫ x in (0 : ℝ)..T, p x * φ x ^ 2 :=
          mul_le_mul_of_nonneg_left hD_lo (by linarith)
  have hfinal_mul : (κ - ε) * ∫ x in (0 : ℝ)..T, p x * φ x ^ 2 ≤
      periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R *
        ∫ x in (0 : ℝ)..T, p x * φ x ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith : κ - ε ≤ (R y₀ - ε / 4) - ε / 4)
      hD_pos.le
    linarith
  exact le_of_mul_le_mul_right hfinal_mul hD_pos

private lemma setIntegral_le_sum_intervalIntegral_of_subset {ι : Type*} {A : Set ℝ} {s : Finset ι}
    {c d : ι → ℝ} {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    (hA_meas : MeasurableSet A) (hA_sub : A ⊆ ⋃ y ∈ s, Ioc (c y) (d y))
    (hcd : ∀ y ∈ s, c y ≤ d y) :
    ∫ x in A, f x ≤ ∑ y ∈ s, ∫ x in (c y)..(d y), f x := by
  classical
  have hint_A : IntegrableOn f A :=
    (integrableOn_finset_iUnion.2 fun y _ ↦
      hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono_set hA_sub
  have hint_y : ∀ y ∈ s, Integrable (Set.indicator (Ioc (c y) (d y)) f) := fun y _ ↦
    (integrable_indicator_iff measurableSet_Ioc).2
      (hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  rw [← integral_indicator hA_meas]
  have hpt : ∀ x, A.indicator f x ≤ ∑ y ∈ s, (Ioc (c y) (d y)).indicator f x := fun x ↦ by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      obtain ⟨y, hy_s, hy_mem⟩ := Set.mem_iUnion₂.mp (hA_sub hx)
      have hsingle : f x ≤ (Ioc (c y) (d y)).indicator f x := by rw [Set.indicator_of_mem hy_mem]
      exact hsingle.trans (Finset.single_le_sum (f := fun z ↦ (Ioc (c z) (d z)).indicator f x)
        (fun z _ ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn _) _) hy_s)
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg fun z _ ↦ Set.indicator_nonneg (fun _ _ ↦ hf_nn _) _
  calc ∫ x, A.indicator f x
      ≤ ∫ x, ∑ y ∈ s, (Ioc (c y) (d y)).indicator f x :=
        integral_mono ((integrable_indicator_iff hA_meas).2 hint_A)
          (integrable_finsetSum s hint_y) hpt
    _ = ∑ y ∈ s, ∫ x, (Ioc (c y) (d y)).indicator f x := integral_finsetSum s hint_y
    _ = ∑ y ∈ s, ∫ x in (c y)..(d y), f x := Finset.sum_congr rfl fun y hy ↦ by
        rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (hcd y hy)]

private lemma finset_exists_upper {α : Type*} (t : Finset α) (g : α → ℝ) :
    ∃ S₀ : ℝ, ∀ y ∈ t, g y ≤ S₀ := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨S, hS⟩ := ih
    refine ⟨max (g a) S, fun y hy ↦ ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hys
    · exact le_max_left _ _
    · exact (hS y hys).trans (le_max_right _ _)

private lemma tendsto_periodicEigenvalue_drift_atTop_upper {T : ℝ} (hT : 0 < T) {P R : ℝ → ℝ}
    (hP_cd : ContDiff ℝ 2 P) (hR_cont : Continuous R)
    (hP_per : Function.Periodic P T) (hR_per : Function.Periodic R T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℝ, ∀ s ≥ S₀,
      periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R ≤
        sSup (R '' {y | IsLocalMax P y}) + ε := by
  let κ : ℝ := sSup (R '' {y | IsLocalMax P y})
  have hκ_bdd := bddAbove_image_localMax hT P hR_cont hR_per
  obtain ⟨xm_max, _, hR_hi⟩ := exists_periodic_isMax hT hR_cont hR_per
  obtain ⟨xm_min, _, hR_lo⟩ := exists_periodic_isMin hT hR_cont hR_per
  let R_min : ℝ := R xm_min; let R_max : ℝ := R xm_max
  let C_R : ℝ := max (R_max - R_min) 0
  let K_bad : Set ℝ := {y ∈ Icc 0 T | κ + ε / 2 ≤ R y}
  have hK_closed : IsClosed K_bad := isClosed_Icc.inter (isClosed_le continuous_const hR_cont)
  have hK_cpt : IsCompact K_bad := isCompact_Icc.of_isClosed_subset hK_closed (fun _ h ↦ h.1)
  have hcov : ∀ y : K_bad, ∃ δ > 0, δ ≤ T / 2 ∧
      ∃ z₀ ∈ Icc (y.1 - 2 * δ) (y.1 + 2 * δ),
        StrictAntiOn P (Icc (y.1 - 2 * δ) z₀) ∧ StrictMonoOn P (Icc z₀ (y.1 + 2 * δ)) := by
    rintro ⟨y, hy⟩
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
      (hR_cont.continuousAt.eventually (Ioi_mem_nhds (by linarith [hy.2] : κ + ε / 4 < R y)))
    let δ : ℝ := min (r / 4) (T / 2)
    have hδ_pos : 0 < δ := by positivity
    have hno : ∀ z ∈ Ioo (y - 3 * δ) (y + 3 * δ), ¬ IsLocalMax P z := fun z hz hz_loc ↦ by
      have hdist : dist z y < r := by
        rw [Real.dist_eq, abs_lt]; have := min_le_left (r / 4) (T / 2)
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      linarith [hball hdist, le_csSup hκ_bdd ⟨z, hz_loc, rfl⟩]
    obtain ⟨z₀, hz₀, hanti, hmono⟩ := unimodal_of_no_localMax hP_cd.continuous
      (y - 3 * δ) (y + 3 * δ) (y - 2 * δ) (y + 2 * δ) hno
      (by linarith) (by linarith) (by linarith)
    exact ⟨δ, hδ_pos, min_le_right _ _, z₀, hz₀, hanti, hmono⟩
  choose δ hδ_pos hδ_T2 z₀ _ hanti hmono using hcov
  obtain ⟨t, ht⟩ := hK_cpt.elim_finite_subcover (fun y : K_bad ↦ Ioo (y.1 - δ y) (y.1 + δ y))
    (fun _ ↦ isOpen_Ioo) fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩,
      ⟨by linarith [hδ_pos ⟨y, hy⟩], by linarith [hδ_pos ⟨y, hy⟩]⟩⟩
  let M : ℝ := max (R_max - (κ + ε / 2)) 0 + 1; let N : ℝ := (t.card : ℝ) + 1
  let ε' : ℝ := ε / (2 * M * N)
  have hM_pos : 0 < M := by positivity
  have hN_pos : 0 < N := by positivity
  have hε' : 0 < ε' := by positivity
  have hS_each : ∀ y : K_bad, ∃ S_y : ℝ, ∀ s ≥ S_y, ∀ v : ℝ → ℝ, ContDiff ℝ 2 v →
      Function.Periodic v T →
      (∫ x in (0 : ℝ)..T, Real.exp (s * P x) * v x ^ 2 = 1) →
      (∫ x in (0 : ℝ)..T, Real.exp (s * P x) * deriv v x ^ 2 ≤ C_R) →
      ∫ x in (y.1 - δ y)..(y.1 + δ y), Real.exp (s * P x) * v x ^ 2 ≤ ε' := fun y ↦
    integral_exp_sq_small_on_unimodal hP_cd hP_per (hδ_pos y)
      ((hδ_T2 y).trans (half_le_self hT.le)) (le_max_right _ _) (hanti y) (hmono y) hε'
  choose S_y hS_y using hS_each
  obtain ⟨S₀, hS₀⟩ := finset_exists_upper t S_y
  refine ⟨S₀, fun s hs ↦ ?_⟩
  obtain ⟨v, hv_cd, hv_per, _, hv_L2, hv_H1, hlam_le⟩ :=
    normalized_eigenpair_energy_bound hT hP_cd hR_cont hP_per hR_per hR_lo hR_hi s
  let f : ℝ → ℝ := fun x ↦ Real.exp (s * P x) * v x ^ 2
  have hP_cont := hP_cd.continuous; have hv_cont := hv_cd.continuous
  have hf_cont : Continuous f := by fun_prop
  have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  let A : Set ℝ := Ioc 0 T ∩ K_bad
  have hA_meas : MeasurableSet A := measurableSet_Ioc.inter hK_closed.measurableSet
  have hA_sub : A ⊆ ⋃ y ∈ t, Ioc (y.1 - δ y) (y.1 + δ y) := fun x hx ↦ by
    obtain ⟨y, hy, hx_oo⟩ := Set.mem_iUnion₂.mp (ht hx.2)
    exact Set.mem_iUnion₂.mpr ⟨y, hy, Ioo_subset_Ioc_self hx_oo⟩
  have hsum_le := setIntegral_le_sum_intervalIntegral_of_subset hf_cont hf_nn hA_meas hA_sub
    fun y _ ↦ by linarith [hδ_pos y]
  have hsum_bd : ∑ y ∈ t, ∫ x in (y.1 - δ y)..(y.1 + δ y), f x ≤ (t.card : ℝ) * ε' :=
    (Finset.sum_le_sum fun y hy ↦ hS_y y s ((hS₀ y hy).trans hs) v hv_cd hv_per hv_L2
      (hv_H1.trans (le_max_left _ _))).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hA_bd : M * ∫ x in A, f x ≤ ε / 2 := by
    have hMN : M * (N * ε') = ε / 2 := by dsimp only [ε']; field_simp [hM_pos.ne', hN_pos.ne']
    calc M * ∫ x in A, f x ≤ M * ((t.card : ℝ) * ε') :=
          mul_le_mul_of_nonneg_left (hsum_le.trans hsum_bd) hM_pos.le
      _ ≤ M * (N * ε') := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by dsimp only [N]; linarith) hε'.le) hM_pos.le
      _ = ε / 2 := hMN
  have hsplit : ∫ x in (0 : ℝ)..T, R x * f x =
      (κ + ε / 2) + ∫ x in (0 : ℝ)..T, (R x - (κ + ε / 2)) * f x := by
    have heq : (fun x ↦ R x * f x) = fun x ↦ (κ + ε / 2) * f x + (R x - (κ + ε / 2)) * f x := by
      ext x; ring
    rw [heq, intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable 0 T)
        ((by fun_prop : Continuous _).intervalIntegrable 0 T),
      intervalIntegral.integral_const_mul, hv_L2, mul_one]
  have hdiff_le : ∫ x in (0 : ℝ)..T, (R x - (κ + ε / 2)) * f x ≤ M * ∫ x in A, f x := by
    rw [intervalIntegral.integral_of_le hT.le, ← integral_indicator measurableSet_Ioc]
    have hg_int : Integrable ((Ioc 0 T).indicator fun z ↦ (R z - (κ + ε / 2)) * f z) :=
      (integrable_indicator_iff measurableSet_Ioc).2
        (((hR_cont.sub continuous_const).mul hf_cont).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self)
    have hrhs_int : Integrable (A.indicator fun z ↦ M * f z) :=
      (integrable_indicator_iff hA_meas).2
        (((hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono_set
          inter_subset_left).const_mul M)
    have hpt : ∀ x, (Ioc 0 T).indicator (fun z ↦ (R z - (κ + ε / 2)) * f z) x ≤
        A.indicator (fun z ↦ M * f z) x := fun x ↦ by
      by_cases hx_ioc : x ∈ Ioc 0 T
      · rw [Set.indicator_of_mem hx_ioc]
        by_cases hxA : x ∈ A
        · rw [Set.indicator_of_mem hxA]
          exact mul_le_mul_of_nonneg_right
            (by dsimp only [M]; linarith [hR_hi x, le_max_left (R_max - (κ + ε / 2)) 0])
            (hf_nn x)
        · rw [Set.indicator_of_notMem hxA]
          have hlt : R x < κ + ε / 2 := by
            by_contra! hge; exact hxA ⟨hx_ioc, Ioc_subset_Icc_self hx_ioc, hge⟩
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hf_nn x)
      · rw [Set.indicator_of_notMem hx_ioc,
          Set.indicator_of_notMem (fun (h : x ∈ A) ↦ hx_ioc h.1)]
    calc ∫ x, (Ioc 0 T).indicator (fun z ↦ (R z - (κ + ε / 2)) * f z) x
        ≤ ∫ x, A.indicator (fun z ↦ M * f z) x := integral_mono hg_int hrhs_int hpt
      _ = M * ∫ x in A, f x := by rw [integral_indicator hA_meas, integral_const_mul]
  linarith

/-- **Large-advection concentration as `s → +∞`**: under extremal nondegeneracy of `P`,
`periodicEigenvalue T 1 (s P') R → sSup (R '' {y | IsLocalMax P y})` as `s → +∞`. -/
theorem tendsto_periodicEigenvalue_drift_atTop {T : ℝ} (hT : 0 < T) {P R : ℝ → ℝ}
    (hP_cd : ContDiff ℝ 2 P) (hR_cont : Continuous R)
    (hP_per : Function.Periodic P T) (hR_per : Function.Periodic R T)
    (hP_nd : ∀ y, (IsLocalMin P y ∨ IsLocalMax P y) → deriv (deriv P) y ≠ 0) :
    Tendsto (fun s ↦ periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R)
      atTop (𝓝 (sSup (R '' {y | IsLocalMax P y}))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S₁, hS₁⟩ := tendsto_periodicEigenvalue_drift_atTop_lower hT hP_cd hR_cont hP_per hR_per
    hP_nd (half_pos hε)
  obtain ⟨S₂, hS₂⟩ := tendsto_periodicEigenvalue_drift_atTop_upper hT hP_cd hR_cont hP_per hR_per
    (half_pos hε)
  refine ⟨max S₁ S₂, fun s hs ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hS₁ s ((le_max_left S₁ S₂).trans hs)],
    by linarith [hS₂ s ((le_max_right S₁ S₂).trans hs)]⟩

/-- **Large-advection concentration as `s → -∞`**: under extremal nondegeneracy of `P`,
`periodicEigenvalue T 1 (s P') R → sSup (R '' {y | IsLocalMin P y})` as `s → -∞`. -/
theorem tendsto_periodicEigenvalue_drift_atBot {T : ℝ} (hT : 0 < T) {P R : ℝ → ℝ}
    (hP_cd : ContDiff ℝ 2 P) (hR_cont : Continuous R)
    (hP_per : Function.Periodic P T) (hR_per : Function.Periodic R T)
    (hP_nd : ∀ y, (IsLocalMin P y ∨ IsLocalMax P y) → deriv (deriv P) y ≠ 0) :
    Tendsto (fun s ↦ periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R)
      atBot (𝓝 (sSup (R '' {y | IsLocalMin P y}))) := by
  have hnd_neg : ∀ y, (IsLocalMin (fun x ↦ -P x) y ∨ IsLocalMax (fun x ↦ -P x) y) →
      deriv (deriv (fun x ↦ -P x)) y ≠ 0 := fun y hy ↦ by
    have hy' : IsLocalMin P y ∨ IsLocalMax P y := hy.elim
      (fun h ↦ Or.inr (by simpa using h.neg)) (fun h ↦ Or.inl (by simpa using h.neg))
    rw [deriv_neg_fun, show deriv (fun x ↦ -deriv P x) y = -deriv (deriv P) y from deriv.neg]
    exact neg_ne_zero.mpr (hP_nd y hy')
  have ht := (tendsto_periodicEigenvalue_drift_atTop hT hP_cd.neg hR_cont
    (periodic_neg_fun hP_per) hR_per hnd_neg).comp tendsto_neg_atBot_atTop
  have hset : {y | IsLocalMax (fun x ↦ -P x) y} = {y | IsLocalMin P y} :=
    Set.ext fun y ↦ ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
  have hfun : (fun s ↦ periodicEigenvalue T (fun _ ↦ 1)
      (fun x ↦ (-s) * deriv (fun z ↦ -P z) x) R) =
      fun s ↦ periodicEigenvalue T (fun _ ↦ 1) (fun x ↦ s * deriv P x) R := funext fun s ↦ by
    congr 1; ext x; rw [deriv_neg_fun]; ring
  rw [hset] at ht
  simpa only [Function.comp_def, hfun] using ht

end ConcentrationLimits

/-! ### 3. Concrete Positive and Sharpness Witnesses -/

section Witnesses

private lemma cos_two_pi_periodic : Function.Periodic (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) 1 :=
  fun x ↦ by
    dsimp only; rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      Real.cos_add_two_pi]

private lemma sin_two_pi_periodic : Function.Periodic (fun x : ℝ ↦ Real.sin (2 * Real.pi * x)) 1 :=
  fun x ↦ by
    dsimp only; rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring,
      Real.sin_add_two_pi]

private lemma deriv_cos_two_pi (x : ℝ) :
    deriv (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) x =
      -(2 * Real.pi) * Real.sin (2 * Real.pi * x) :=
  ((hasDerivAt_id x |>.const_mul (2 * Real.pi)).cos.congr_deriv (by simp; ring)).deriv

private lemma deriv_deriv_cos_two_pi (x : ℝ) :
    deriv (deriv (fun y : ℝ ↦ Real.cos (2 * Real.pi * y))) x =
      -(2 * Real.pi) ^ 2 * Real.cos (2 * Real.pi * x) := by
  rw [show deriv (fun y : ℝ ↦ Real.cos (2 * Real.pi * y)) =
      fun y ↦ -(2 * Real.pi) * Real.sin (2 * Real.pi * y) from funext deriv_cos_two_pi]
  exact ((((hasDerivAt_id x).const_mul (2 * Real.pi)).sin.const_mul
    (-(2 * Real.pi))).congr_deriv (by simp; ring)).deriv

private lemma cos_two_pi_nondegenerate (y : ℝ)
    (hy : IsLocalMin (fun x ↦ Real.cos (2 * Real.pi * x)) y ∨
      IsLocalMax (fun x ↦ Real.cos (2 * Real.pi * x)) y) :
    deriv (deriv (fun x ↦ Real.cos (2 * Real.pi * x))) y ≠ 0 := by
  have hd0 := hy.elim (fun h ↦ h.deriv_eq_zero) (fun h ↦ h.deriv_eq_zero)
  rw [deriv_cos_two_pi] at hd0
  have hsin0 : Real.sin (2 * Real.pi * y) = 0 :=
    (mul_eq_zero.mp hd0).resolve_left (neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))
  have hcos_sq : Real.cos (2 * Real.pi * y) ^ 2 = 1 := by
    have h := Real.sin_sq_add_cos_sq (2 * Real.pi * y)
    rw [hsin0, zero_pow two_ne_zero, zero_add] at h; exact h
  have hcos_ne : Real.cos (2 * Real.pi * y) ≠ 0 := fun h ↦ by rw [h] at hcos_sq; norm_num at hcos_sq
  rw [deriv_deriv_cos_two_pi]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero two_ne_zero Real.pi_ne_zero)))
    hcos_ne

/-- Positive witness: for `P x = cos (2 * π * x)` (`T = 1`), the `1`-periodic principal
eigenvalue of `u ↦ u'' + s P' u' + P u` tends to `1` as `s → +∞` and to `-1` as `s → -∞`. -/
theorem periodicEigenvalue_cos_drift_witness :
    let P : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
    Tendsto (fun s ↦ periodicEigenvalue 1 (fun _ ↦ 1) (fun x ↦ s * deriv P x) P) atTop (𝓝 1) ∧
    Tendsto (fun s ↦ periodicEigenvalue 1 (fun _ ↦ 1) (fun x ↦ s * deriv P x) P)
      atBot (𝓝 (-1)) := by
  intro P
  have hP_cd : ContDiff ℝ 2 P := by dsimp only [P]; fun_prop
  have hmax_sup : sSup (P '' {y | IsLocalMax P y}) = 1 := le_antisymm
    (csSup_le ((nonempty_localMax_of_nondegenerate one_pos hP_cd.continuous
      cos_two_pi_periodic).image P) fun _ ⟨_, _, h⟩ ↦ h ▸ Real.cos_le_one _)
    (by
      have h0 : IsLocalMax P 0 := Filter.Eventually.of_forall fun x ↦ by
        simpa [P] using Real.cos_le_one (2 * Real.pi * x)
      rw [show (1 : ℝ) = P 0 by simp [P]]
      exact le_csSup (bddAbove_image_localMax one_pos P hP_cd.continuous cos_two_pi_periodic)
        ⟨0, h0, rfl⟩)
  have hmin_sup : sSup (P '' {y | IsLocalMin P y}) = -1 := le_antisymm
    (csSup_le ((nonempty_localMin_of_nondegenerate one_pos hP_cd.continuous
      cos_two_pi_periodic).image P) fun _ ⟨y, hy, h⟩ ↦ by
      rw [← h]
      have hd0 := hy.deriv_eq_zero; rw [deriv_cos_two_pi] at hd0
      have hsin0 : Real.sin (2 * Real.pi * y) = 0 := (mul_eq_zero.mp hd0).resolve_left
        (neg_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero))
      have hcos_sq : Real.cos (2 * Real.pi * y) ^ 2 = 1 := by
        have h' := Real.sin_sq_add_cos_sq (2 * Real.pi * y)
        rw [hsin0, zero_pow two_ne_zero, zero_add] at h'; exact h'
      have hdd : 0 ≤ deriv (deriv P) y := by
        have h' := deriv_deriv_nonpos_of_isLocalMax hP_cd.neg hy.neg
        rw [deriv_neg_fun,
          show deriv (fun x ↦ -deriv P x) y = -deriv (deriv P) y from deriv.neg] at h'
        linarith
      rw [deriv_deriv_cos_two_pi] at hdd
      have hcos_np : Real.cos (2 * Real.pi * y) ≤ 0 := by
        nlinarith [pow_pos (mul_pos two_pos Real.pi_pos) 2]
      rcases sq_eq_one_iff.mp hcos_sq with h1 | hm1
      · linarith
      · exact hm1.le)
    (by
      have hhalf : IsLocalMin P (1 / 2) := Filter.Eventually.of_forall fun x ↦ by
        dsimp only [P]; rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
        exact Real.neg_one_le_cos _
      rw [show (-1 : ℝ) = P (1 / 2) by
        dsimp only [P]; rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]]
      exact le_csSup (bddAbove_image_localMin one_pos P hP_cd.continuous cos_two_pi_periodic)
        ⟨1 / 2, hhalf, rfl⟩)
  exact ⟨hmax_sup ▸ tendsto_periodicEigenvalue_drift_atTop one_pos hP_cd hP_cd.continuous
      cos_two_pi_periodic cos_two_pi_periodic cos_two_pi_nondegenerate,
    hmin_sup ▸ tendsto_periodicEigenvalue_drift_atBot one_pos hP_cd hP_cd.continuous
      cos_two_pi_periodic cos_two_pi_periodic cos_two_pi_nondegenerate⟩

/-- Asymptotic sharpness witness: when `a x = cos (2 * π * x)` and
`b s x = s * sin (2 * π * x)` are not linearly related (`T = 1`), the principal eigenvalues of
`Φ ↦ Φ'' - (b Φ)' + a Φ` and `Ψ ↦ Ψ'' + (b Ψ)' + a Ψ` diverge to opposite signs and hence
differ for all sufficiently large `s`. -/
theorem periodicEigenvalue_advection_neg_sharpness_witness :
    ∃ S : ℝ, ∀ s ≥ S,
      let b : ℝ → ℝ := fun x ↦ s * Real.sin (2 * Real.pi * x)
      let a : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
      periodicEigenvalue 1 (fun _ ↦ 1) (fun x ↦ -b x) (fun x ↦ a x - deriv b x) ≠
        periodicEigenvalue 1 (fun _ ↦ 1) b (fun x ↦ a x + deriv b x) := by
  let P : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
  obtain ⟨htop, hbot⟩ := periodicEigenvalue_cos_drift_witness
  have hcomp1 : Tendsto (fun s : ℝ ↦ s / (2 * Real.pi)) atTop atTop :=
    tendsto_id.atTop_mul_const (inv_pos.mpr (mul_pos two_pos Real.pi_pos))
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    (((htop.comp hcomp1).eventually (Ioi_mem_nhds zero_lt_one)).and
      ((hbot.comp (tendsto_neg_atTop_atBot.comp hcomp1)).eventually
        (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0))))
  refine ⟨S, fun s hs ↦ ?_⟩
  dsimp only
  obtain ⟨hpos_r, hneg_l⟩ := hS s hs
  let b : ℝ → ℝ := fun x ↦ s * Real.sin (2 * Real.pi * x)
  let a : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
  have hb_cd : ContDiff ℝ 1 b := by dsimp only [b]; fun_prop
  have ha_cont : Continuous a := by dsimp only [a]; fun_prop
  have hb_per : Function.Periodic b 1 := fun x ↦ by
    dsimp only [b]; simpa using congr_arg (s * ·) (sin_two_pi_periodic x)
  have hadj1 := periodicEigenvalue_adjoint_unit one_pos hb_cd ha_cont hb_per cos_two_pi_periodic
  have hadj2 := periodicEigenvalue_adjoint_unit one_pos hb_cd.neg ha_cont (periodic_neg_fun hb_per)
    cos_two_pi_periodic
  have hrhs : periodicEigenvalue 1 (fun _ ↦ 1) b (fun x ↦ a x + deriv b x) =
      periodicEigenvalue 1 (fun _ ↦ 1) (fun x ↦ -b x) a := by
    convert hadj2 using 2
    · ext x; simp
    · ext x; rw [deriv_neg_fun]; ring
  have hb_eq : b = fun x ↦ (-(s / (2 * Real.pi))) * deriv P x := funext fun x ↦ by
    dsimp only [b, P]; rw [deriv_cos_two_pi]; field_simp [Real.pi_ne_zero]
  have hnb_eq : (fun x ↦ -b x) = fun x ↦ (s / (2 * Real.pi)) * deriv P x := funext fun x ↦ by
    dsimp only [b, P]; rw [deriv_cos_two_pi]; field_simp [Real.pi_ne_zero]
  change periodicEigenvalue 1 (fun _ ↦ 1) (fun x ↦ -b x) (fun x ↦ a x - deriv b x) ≠
    periodicEigenvalue 1 (fun _ ↦ 1) b (fun x ↦ a x + deriv b x)
  rw [hadj1, hrhs]
  have h1 : periodicEigenvalue 1 (fun _ ↦ 1) b a =
      periodicEigenvalue 1 (fun _ ↦ 1) (fun x ↦ (-(s / (2 * Real.pi))) * deriv P x) P := by
    rw [hb_eq]
  have h2 : periodicEigenvalue 1 (fun _ ↦ 1) (fun x ↦ -b x) a =
      periodicEigenvalue 1 (fun _ ↦ 1) (fun x ↦ (s / (2 * Real.pi)) * deriv P x) P := by
    rw [hnb_eq]
  rw [h1, h2]
  dsimp only [Function.comp_def] at hpos_r hneg_l
  linarith

end Witnesses

end PeriodicElliptic
