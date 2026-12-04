module

public import TauCeti.Analysis.Complex.Laurent.Series

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.Liouville

/-!
# Multiplicative Wiener–Hopf Factorization on Concentric Annuli

This module develops Cauchy-integral and Laurent-series multiplicative Wiener–Hopf factorization
for zero-free holomorphic functions on open concentric annuli
`Metric.ball 0 r₂ \ Metric.closedBall 0 r₁` (`0 < r₁ < r₂`) under standard Lean axioms:

1. **Holomorphic logarithms on open annuli**:
   - `PaperLib.WienerHopf.exists_differentiableOn_log_on_annulus`: a zero-free holomorphic
     function on `Metric.ball 0 r₂ \ Metric.closedBall 0 r₁` whose logarithmic winding integral
     `∮ ξ in C(0, ρ), deriv K ξ / K ξ` vanishes for some `ρ ∈ Set.Ioo r₁ r₂` admits a global
     holomorphic logarithm `L` on the annulus.
   - `PaperLib.WienerHopf.circleIntegral_logDeriv_eq_zero_of_inv_eq` and
     `PaperLib.WienerHopf.exists_differentiableOn_log_symm_annulus`: on a symmetric annulus
     `Metric.ball 0 R \ Metric.closedBall 0 R⁻¹` (`1 < R`), inversion invariance `K z⁻¹ = K z`
     forces the unit-circle logarithmic winding integral to vanish and yields an
     inversion-invariant holomorphic logarithm `L z⁻¹ = L z`.
2. **Symmetric multiplicative Wiener–Hopf factors**:
   - `PaperLib.WienerHopf.multLogPlus`, `PaperLib.WienerHopf.multLogMinus`,
     `PaperLib.WienerHopf.multPlus`, and `PaperLib.WienerHopf.multMinus`: splitting a holomorphic
     logarithm `L` via its circle Laurent coefficients at radius `ρ ∈ Set.Ioo r₁ r₂` with
     symmetric constant-term allocation `∓ (1 / 2) * circleLaurentCoeff L 0 ρ 0`, yielding
     zero-free holomorphic factors `multPlus L ρ` on `Metric.ball 0 r₂` and `multMinus L ρ` on
     `(Metric.closedBall 0 r₁)ᶜ` satisfying `multPlus L ρ z * multMinus L ρ z = exp (L z)` on
     the annulus and `multMinus L ρ z → multPlus L ρ 0` as `z → cocompact ℂ`.
   - Cauchy integral representations `PaperLib.WienerHopf.multLogMinus_eq_circleIntegral` and
     `PaperLib.WienerHopf.multLogPlus_eq_circleIntegral_of_inv_eq`, plus inversion symmetry
     `PaperLib.WienerHopf.circleLaurentCoeff_neg_eq_of_inv_eq`,
     `PaperLib.WienerHopf.multLogMinus_inv_eq_multLogPlus`, and
     `PaperLib.WienerHopf.multMinus_inv_eq_multPlus`.
3. **Inverse power series and Liouville uniqueness**:
   - `PaperLib.WienerHopf.invMultPlusCoeff`, `PaperLib.WienerHopf.hasSum_invMultPlus`,
     `PaperLib.WienerHopf.invMultPlusCoeff_eq_iteratedDeriv`, and
     `PaperLib.WienerHopf.hasSum_invMultMinus_of_inv_eq`: Taylor and Laurent expansions of
     `(multPlus L ρ z)⁻¹` and `(multMinus L 1 z)⁻¹`.
   - `PaperLib.WienerHopf.exists_sign_of_multFactorization_eq` and
     `PaperLib.WienerHopf.eq_of_multFactorization_eq`: Liouville uniqueness up to a global sign
     `±1`, and exact uniqueness when `Kp₁ 0 = Kp₂ 0`.

## Main declarations

* `PaperLib.WienerHopf.exists_differentiableOn_log_on_annulus`
* `PaperLib.WienerHopf.circleIntegral_logDeriv_eq_zero_of_inv_eq`
* `PaperLib.WienerHopf.exists_differentiableOn_log_symm_annulus`
* `PaperLib.WienerHopf.multLogPlus`, `PaperLib.WienerHopf.multLogMinus`,
  `PaperLib.WienerHopf.multPlus`, `PaperLib.WienerHopf.multMinus`
* `PaperLib.WienerHopf.multPlus_ne_zero`, `PaperLib.WienerHopf.multMinus_ne_zero`
* `PaperLib.WienerHopf.analyticOnNhd_multPlus`, `PaperLib.WienerHopf.differentiableOn_multPlus`
* `PaperLib.WienerHopf.analyticOnNhd_multMinus`,
  `PaperLib.WienerHopf.differentiableOn_multMinus`
* `PaperLib.WienerHopf.multLogPlus_zero`, `PaperLib.WienerHopf.multLogPlus_add_multLogMinus`,
  `PaperLib.WienerHopf.multPlus_mul_multMinus`, `PaperLib.WienerHopf.exists_multFactorization`,
  `PaperLib.WienerHopf.tendsto_multMinus_cocompact`
* `PaperLib.WienerHopf.multLogMinus_eq_circleIntegral`
* `PaperLib.WienerHopf.circleLaurentCoeff_neg_eq_of_inv_eq`,
  `PaperLib.WienerHopf.multLogMinus_inv_eq_multLogPlus`,
  `PaperLib.WienerHopf.multMinus_inv_eq_multPlus`,
  `PaperLib.WienerHopf.multPlus_inv_eq_multMinus`,
  `PaperLib.WienerHopf.multLogPlus_eq_circleIntegral_of_inv_eq`
* `PaperLib.WienerHopf.invMultPlusCoeff`, `PaperLib.WienerHopf.hasSum_invMultPlus`,
  `PaperLib.WienerHopf.invMultPlusCoeff_eq_iteratedDeriv`,
  `PaperLib.WienerHopf.hasSum_invMultMinus_of_inv_eq`
* `PaperLib.WienerHopf.exists_sign_of_multFactorization_eq`,
  `PaperLib.WienerHopf.eq_of_multFactorization_eq`

## References

* B. Noble, *Methods Based on the Wiener–Hopf Technique*, Pergamon Press, 1958.
* I. C. Gohberg and I. A. Feldman, *Convolution Equations and Projection Methods for Their
  Solution*, Translations of Mathematical Monographs 41, AMS, 1974.
* John B. Conway, *Functions of One Complex Variable I*, GTM 11, Springer, 1978, Chapter V.
-/

public section

open Complex Set Metric Filter
open scoped Real ENNReal Topology

namespace PaperLib.WienerHopf

/-! ### 1. Holomorphic logarithms on open concentric annuli -/

private lemma mem_annulus_iff_norm {r₁ r₂ : ℝ} {z : ℂ} :
    z ∈ Metric.ball (0 : ℂ) r₂ \ Metric.closedBall 0 r₁ ↔ r₁ < ‖z‖ ∧ ‖z‖ < r₂ := by
  simp only [Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le,
    and_comm]

private lemma mem_symm_annulus_inv {R : ℝ} (hR : 1 < R) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) R \ Metric.closedBall 0 R⁻¹) :
    z⁻¹ ∈ Metric.ball (0 : ℂ) R \ Metric.closedBall 0 R⁻¹ := by
  have hr₁ : 0 < R⁻¹ := inv_pos.2 (zero_lt_one.trans hR)
  have hR_pos : 0 < R := zero_lt_one.trans hR
  rw [mem_annulus_iff_norm] at hz ⊢
  have hz_pos : 0 < ‖z‖ := hr₁.trans hz.1
  rw [norm_inv]
  refine ⟨(inv_lt_inv₀ hR_pos hz_pos).mpr hz.2, ?_⟩
  have h := (inv_lt_inv₀ hz_pos hr₁).mpr hz.1
  rwa [inv_inv] at h

private lemma sphere_one_subset_symm_annulus {R : ℝ} (hR : 1 < R) :
    Metric.sphere (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) R \ Metric.closedBall 0 R⁻¹ := by
  intro z hz
  rw [mem_sphere_zero_iff_norm] at hz
  rw [mem_annulus_iff_norm, hz]
  exact ⟨inv_lt_one_of_one_lt₀ hR, hR⟩

/-- If `K` is complex-differentiable and zero-free on an open concentric annulus
`Metric.ball 0 r₂ \ Metric.closedBall 0 r₁` (`0 < r₁ < r₂`) and its logarithmic winding integral
`∮ ξ in C(0, ρ), deriv K ξ / K ξ` vanishes for some `ρ ∈ Set.Ioo r₁ r₂`, then `K` admits a
holomorphic logarithm `L` on the entire open annulus. -/
theorem exists_differentiableOn_log_on_annulus
    {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {K : ℂ → ℂ} (hK : DifferentiableOn ℂ K (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁))
    (hK₀ : ∀ z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁, K z ≠ 0)
    (hwind : (∮ ξ in C(0, ρ), deriv K ξ / K ξ) = 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁) ∧
      ∀ z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁, Complex.exp (L z) = K z := by
  let A : Set ℂ := Metric.ball 0 r₂ \ Metric.closedBall 0 r₁
  let S : Set ℂ := {w : ℂ | Real.log r₁ < w.re ∧ w.re < Real.log r₂}
  have hr₂ : 0 < r₂ := hr₁.trans hr
  have hρ_pos : 0 < ρ := hr₁.trans hρ.1
  have hA_open : IsOpen A := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hS_conv : Convex ℝ S :=
    (convex_halfSpace_re_gt (Real.log r₁)).inter (convex_halfSpace_re_lt (Real.log r₂))
  let w₀ : ℂ := (Real.log ρ : ℂ)
  have hw₀ : w₀ ∈ S :=
    ⟨Real.log_lt_log hr₁ hρ.1, Real.log_lt_log hρ_pos hρ.2⟩
  have hS_sc : IsSimplyConnected S := by
    have : ContractibleSpace S := hS_conv.contractibleSpace ⟨w₀, hw₀⟩
    exact SimplyConnectedSpace.ofContractible _
  have hexp_mem : ∀ {w : ℂ}, w ∈ S → Complex.exp w ∈ A := by
    intro w hw
    rw [mem_annulus_iff_norm, Complex.norm_exp]
    exact ⟨by simpa [Real.exp_log hr₁] using Real.exp_lt_exp.mpr hw.1,
      by simpa [Real.exp_log hr₂] using Real.exp_lt_exp.mpr hw.2⟩
  have hg_diff : DifferentiableOn ℂ (K ∘ Complex.exp) S :=
    hK.comp Complex.differentiable_exp.differentiableOn (fun _ hw ↦ hexp_mem hw)
  have hg₀ : (0 : ℂ) ∉ (K ∘ Complex.exp) '' S := by
    rintro ⟨w, hw, hw₀_eq⟩
    exact hK₀ _ (hexp_mem hw) hw₀_eq
  obtain ⟨ℓ, hℓ_diff, hℓ_exp⟩ :=
    TauCeti.exists_differentiableOn_eqOn_exp_comp hS_sc hS_open hg_diff hg₀
  have hS_shift : ∀ {w : ℂ}, w ∈ S → w + 2 * Real.pi * I ∈ S := by
    intro w hw
    simpa [S] using hw
  let φ : ℂ → ℂ := fun w ↦ ℓ (w + 2 * Real.pi * I) - ℓ w
  have hφ_diff : DifferentiableOn ℂ φ S :=
    (hℓ_diff.comp (differentiable_id.add_const _).differentiableOn
      (fun _ hw ↦ hS_shift hw)).sub hℓ_diff
  have hφ_exp : EqOn (Complex.exp ∘ φ) (fun _ ↦ 1) S := by
    intro w hw
    have h1 : Complex.exp (ℓ (w + 2 * Real.pi * I)) = K (Complex.exp (w + 2 * Real.pi * I)) :=
      hℓ_exp (hS_shift hw)
    have h2 : Complex.exp (ℓ w) = K (Complex.exp w) := hℓ_exp hw
    simp only [Function.comp_apply, φ, Complex.exp_sub]
    rw [h1, h2, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact div_self (hK₀ _ (hexp_mem hw))
  have hφ_const : EqOn φ (fun _ ↦ φ w₀) S := by
    refine hS_open.eqOn_of_deriv_eq hS_conv.isPreconnected hφ_diff (differentiableOn_const (φ w₀))
      (fun w hw ↦ ?_) hw₀ rfl
    rw [TauCeti.deriv_eq_logDeriv_of_eqOn_exp_comp hS_open hφ_diff hφ_exp hw, deriv_const]
    simp [logDeriv_apply]
  have hφ_w₀ : φ w₀ = 0 := by
    let γ : ℝ → ℂ := fun t ↦ w₀ + t * I
    have hγ_mem : ∀ t : ℝ, γ t ∈ S := fun t ↦ by simpa [γ, S] using hw₀
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ I t := fun t ↦ by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
        ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add w₀
    have hcomp_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ ℓ (γ s)) (deriv ℓ (γ t) * I) t :=
      fun t ↦ ((hℓ_diff (γ t) (hγ_mem t)).differentiableAt
        (hS_open.mem_nhds (hγ_mem t))).hasDerivAt.comp t (hγ_deriv t)
    have hint : IntervalIntegrable (fun t : ℝ ↦ deriv ℓ (γ t) * I)
        MeasureTheory.volume 0 (2 * Real.pi) := by
      have hcont_dℓ : ContinuousOn (deriv ℓ) S := (hℓ_diff.deriv hS_open).continuousOn
      have hcont_γ : Continuous γ := by fun_prop
      exact ((hcont_dℓ.comp_continuous hcont_γ hγ_mem).mul continuous_const).intervalIntegrable
        0 (2 * Real.pi)
    have hint_eq : (∫ t in (0 : ℝ)..(2 * Real.pi), deriv ℓ (γ t) * I) = φ w₀ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hcomp_deriv t) hint]
      simp [γ, φ]
    have hdℓ_eq : ∀ w ∈ S, deriv ℓ w = (deriv K (Complex.exp w) / K (Complex.exp w)) *
        Complex.exp w := by
      intro w hw
      have h1 : HasDerivAt (Complex.exp ∘ ℓ) (Complex.exp (ℓ w) * deriv ℓ w) w :=
        (Complex.hasDerivAt_exp (ℓ w)).comp w
          ((hℓ_diff w hw).differentiableAt (hS_open.mem_nhds hw)).hasDerivAt
      have h2 : HasDerivAt (K ∘ Complex.exp) (deriv K (Complex.exp w) * Complex.exp w) w :=
        ((hK (Complex.exp w) (hexp_mem hw)).differentiableAt
          (hA_open.mem_nhds (hexp_mem hw))).hasDerivAt.comp w (Complex.hasDerivAt_exp w)
      have hev : (Complex.exp ∘ ℓ) =ᶠ[nhds w] (K ∘ Complex.exp) :=
        Filter.eventuallyEq_of_mem (hS_open.mem_nhds hw) hℓ_exp
      have huniq := (h1.congr_of_eventuallyEq hev.symm).unique h2
      have hlw : Complex.exp (ℓ w) = K (Complex.exp w) := hℓ_exp hw
      have hexp_ℓ_ne : Complex.exp (ℓ w) ≠ 0 := Complex.exp_ne_zero _
      rw [← hlw]
      field_simp [hexp_ℓ_ne]
      rw [mul_comm]
      exact huniq
    have hexp_γ : ∀ t : ℝ, Complex.exp (γ t) = circleMap 0 ρ t := by
      intro t
      simp only [γ, w₀, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ_pos,
        circleMap, zero_add]
    have hint_wind : (∫ t in (0 : ℝ)..(2 * Real.pi), deriv ℓ (γ t) * I) =
        ∮ ξ in C(0, ρ), deriv K ξ / K ξ := by
      simp only [circleIntegral]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [hdℓ_eq (γ t) (hγ_mem t), hexp_γ t, deriv_circleMap]
      simp only [smul_eq_mul]
      ring
    rw [← hint_eq, hint_wind, hwind]
  have hℓ_per : ∀ w ∈ S, ℓ (w + 2 * Real.pi * I) = ℓ w := by
    intro w hw
    have hzw : φ w = 0 := (hφ_const hw).trans hφ_w₀
    exact sub_eq_zero.mp hzw
  let L : ℂ → ℂ := fun z ↦ ℓ (Complex.log z)
  have hlog_mem : ∀ z ∈ A, Complex.log z ∈ S := by
    intro z hz
    rw [mem_annulus_iff_norm] at hz
    have hz_pos : 0 < ‖z‖ := hr₁.trans hz.1
    simp only [S, Set.mem_ofPred_eq, Complex.log_re]
    exact ⟨Real.log_lt_log hr₁ hz.1, Real.log_lt_log hz_pos hz.2⟩
  refine ⟨L, fun z₀ hz₀A ↦ ?_, fun z hzA ↦ ?_⟩
  · refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hz₀ : z₀ ∈ Complex.slitPlane
    · exact ((hℓ_diff (Complex.log z₀) (hlog_mem z₀ hz₀A)).differentiableAt
        (hS_open.mem_nhds (hlog_mem z₀ hz₀A))).comp z₀ (Complex.differentiableAt_log hz₀)
    · have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (hr₁.trans (mem_annulus_iff_norm.mp hz₀A).1)
      have hre_le : z₀.re ≤ 0 := by
        by_contra! hpos
        exact hz₀ (Complex.mem_slitPlane_iff.mpr (Or.inl hpos))
      have him_eq : z₀.im = 0 := by
        by_contra him
        exact hz₀ (Complex.mem_slitPlane_iff.mpr (Or.inr him))
      have hre_lt : z₀.re < 0 := by
        refine lt_of_le_of_ne hre_le fun hre0 ↦ hz₀_ne ?_
        exact Complex.ext hre0 him_eq
      have hneg_slit : -z₀ ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hre_lt]))
      let L_neg : ℂ → ℂ := fun w ↦ ℓ (Complex.log (-w) + Real.pi * I)
      have hlog_neg_mem : Complex.log (-z₀) + Real.pi * I ∈ S := by
        simpa [S, Complex.log_re, norm_neg] using hlog_mem z₀ hz₀A
      have hL_neg_diff : DifferentiableAt ℂ L_neg z₀ :=
        ((hℓ_diff _ hlog_neg_mem).differentiableAt (hS_open.mem_nhds hlog_neg_mem)).comp z₀
          (((Complex.differentiableAt_log hneg_slit).comp z₀ differentiableAt_id.neg).add_const _)
      refine hL_neg_diff.congr_of_eventuallyEq ?_
      filter_upwards [hA_open.mem_nhds hz₀A] with w hwA
      have hw_ne : w ≠ 0 := norm_pos_iff.mp (hr₁.trans (mem_annulus_iff_norm.mp hwA).1)
      let u : ℂ := Complex.log (-w) + Real.pi * I
      have hexp_u : Complex.exp u = w := by
        simp [u, Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr hw_ne)]
      have hu_im : u.im = Complex.arg (-w) + Real.pi := by
        simp [u, Complex.log_im]
      have harg1 : -Real.pi < Complex.arg (-w) := Complex.neg_pi_lt_arg (-w)
      have harg2 : Complex.arg (-w) ≤ Real.pi := Complex.arg_le_pi (-w)
      rcases le_or_gt u.im Real.pi with hu_le | hu_gt
      · have hlog_w : Complex.log w = u := by
          rw [← hexp_u]
          exact Complex.log_exp (by linarith) hu_le
        simp [L, L_neg, u, hlog_w]
      · let v : ℂ := u - 2 * Real.pi * I
        have hexp_v : Complex.exp v = w := by
          simp [v, Complex.exp_sub, hexp_u, Complex.exp_two_pi_mul_I]
        have hv_im : v.im = u.im - 2 * Real.pi := by
          simp [v]
        have hlog_w : Complex.log w = v := by
          rw [← hexp_v]
          exact Complex.log_exp (by linarith) (by linarith)
        have hu_eq : u = Complex.log w + 2 * Real.pi * I := by
          rw [hlog_w]
          ring
        change ℓ (Complex.log w) = ℓ u
        rw [hu_eq, hℓ_per (Complex.log w) (hlog_mem w hwA)]
  · have hz_ne : z ≠ 0 := norm_pos_iff.mp (hr₁.trans (mem_annulus_iff_norm.mp hzA).1)
    exact (hℓ_exp (hlog_mem z hzA)).trans (congrArg K (Complex.exp_log hz_ne))

/-- If `K` is complex-differentiable, zero-free, and inversion-invariant (`K z⁻¹ = K z`) on a
symmetric open annulus `Metric.ball 0 R \ Metric.closedBall 0 R⁻¹` (`1 < R`), then its logarithmic
winding integral around the unit circle vanishes. -/
theorem circleIntegral_logDeriv_eq_zero_of_inv_eq
    {R : ℝ} (hR : 1 < R) {K : ℂ → ℂ}
    (hK : DifferentiableOn ℂ K (Metric.ball 0 R \ Metric.closedBall 0 R⁻¹))
    (hK₀ : ∀ z ∈ Metric.ball 0 R \ Metric.closedBall 0 R⁻¹, K z ≠ 0)
    (hinv : ∀ z ∈ Metric.ball 0 R \ Metric.closedBall 0 R⁻¹, K z⁻¹ = K z) :
    (∮ ξ in C(0, 1), deriv K ξ / K ξ) = 0 := by
  let A : Set ℂ := Metric.ball 0 R \ Metric.closedBall 0 R⁻¹
  have hA_open : IsOpen A := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hderiv_inv : ∀ ξ ∈ Metric.sphere (0 : ℂ) 1, deriv K ξ⁻¹ = -(ξ ^ 2) * deriv K ξ := by
    intro ξ hξ
    have hξA : ξ ∈ A := sphere_one_subset_symm_annulus hR hξ
    have hξ_invA : ξ⁻¹ ∈ A := mem_symm_annulus_inv hR hξA
    have hξ_ne : ξ ≠ 0 := ne_of_mem_sphere hξ one_ne_zero
    have h1 : HasDerivAt (fun w : ℂ ↦ K w⁻¹) (deriv K ξ⁻¹ * (-(ξ ^ 2)⁻¹)) ξ :=
      ((hK ξ⁻¹ hξ_invA).differentiableAt (hA_open.mem_nhds hξ_invA)).hasDerivAt.comp ξ
        (hasDerivAt_inv hξ_ne)
    have h2 : HasDerivAt K (deriv K ξ) ξ :=
      ((hK ξ hξA).differentiableAt (hA_open.mem_nhds hξA)).hasDerivAt
    have hev : (fun w : ℂ ↦ K w⁻¹) =ᶠ[nhds ξ] K :=
      Filter.eventuallyEq_of_mem (hA_open.mem_nhds hξA) hinv
    have huniq := (h1.congr_of_eventuallyEq hev.symm).unique h2
    have hξ_sq_ne : ξ ^ 2 ≠ 0 := pow_ne_zero 2 hξ_ne
    field_simp [hξ_sq_ne] at huniq ⊢
    linear_combination -huniq
  let f : ℝ → ℂ := fun θ ↦
    deriv (circleMap 0 1) θ • (deriv K (circleMap 0 1 θ) / K (circleMap 0 1 θ))
  have hf_symm : ∀ θ : ℝ, f (2 * Real.pi - θ) = -f θ := by
    intro θ
    let ξ : ℂ := circleMap 0 1 θ
    have hξ_mem : ξ ∈ Metric.sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
    have hξA : ξ ∈ A := sphere_one_subset_symm_annulus hR hξ_mem
    have hξ_ne : ξ ≠ 0 := circleMap_ne_center one_ne_zero
    have hKξ_ne : K ξ ≠ 0 := hK₀ ξ hξA
    have hcm : circleMap 0 1 (2 * Real.pi - θ) = ξ⁻¹ := by
      simp only [ξ, circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_sub,
        Complex.ofReal_mul, Complex.ofReal_ofNat, sub_mul, Complex.exp_sub,
        Complex.exp_two_pi_mul_I, one_div]
    have hξ_def : circleMap 0 1 θ = ξ := rfl
    simp only [f, deriv_circleMap, hcm, hξ_def, smul_eq_mul, hinv ξ hξA, hderiv_inv ξ hξ_mem]
    field_simp [hξ_ne, hKξ_ne]
  have hint_eq : (∮ ξ in C(0, 1), deriv K ξ / K ξ) = -(∮ ξ in C(0, 1), deriv K ξ / K ξ) := by
    change (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) = -(∫ θ in (0 : ℝ)..(2 * Real.pi), f θ)
    have hcomp :=
      intervalIntegral.integral_comp_sub_left f (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
    simp only [sub_zero, sub_self] at hcomp
    nth_rw 1 [← hcomp]
    simp_rw [hf_symm, intervalIntegral.integral_neg]
  have h2 : (2 : ℂ) * (∮ ξ in C(0, 1), deriv K ξ / K ξ) = 0 := by
    linear_combination hint_eq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- On a symmetric open annulus `Metric.ball 0 R \ Metric.closedBall 0 R⁻¹` (`1 < R`), any
zero-free holomorphic function satisfying `K z⁻¹ = K z` admits an inversion-invariant holomorphic
logarithm `L z⁻¹ = L z`. -/
theorem exists_differentiableOn_log_symm_annulus
    {R : ℝ} (hR : 1 < R) {K : ℂ → ℂ}
    (hK : DifferentiableOn ℂ K (Metric.ball 0 R \ Metric.closedBall 0 R⁻¹))
    (hK₀ : ∀ z ∈ Metric.ball 0 R \ Metric.closedBall 0 R⁻¹, K z ≠ 0)
    (hinv : ∀ z ∈ Metric.ball 0 R \ Metric.closedBall 0 R⁻¹, K z⁻¹ = K z) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 R \ Metric.closedBall 0 R⁻¹) ∧
      ∀ z ∈ Metric.ball 0 R \ Metric.closedBall 0 R⁻¹, Complex.exp (L z) = K z ∧ L z⁻¹ = L z := by
  let A : Set ℂ := Metric.ball 0 R \ Metric.closedBall 0 R⁻¹
  have hr₁ : 0 < R⁻¹ := inv_pos.2 (zero_lt_one.trans hR)
  have hRinv : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hwind := circleIntegral_logDeriv_eq_zero_of_inv_eq hR hK hK₀ hinv
  obtain ⟨L, hL, hLexp⟩ :=
    exists_differentiableOn_log_on_annulus hr₁ (hRinv.trans hR) ⟨hRinv, hR⟩ hK hK₀ hwind
  have hA_open : IsOpen A := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hA_conn : IsPreconnected A :=
    TauCeti.Complex.isPreconnected_ball_diff_closedBall hr₁.le R
  have hL_inv : DifferentiableOn ℂ (fun z ↦ L z⁻¹) A := by
    refine hL.comp (fun z hz ↦ ?_) (fun _ hz ↦ mem_symm_annulus_inv hR hz)
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hr₁.trans (mem_annulus_iff_norm.mp hz).1)
    exact (differentiableAt_inv hz_ne).differentiableWithinAt
  have hExp_inv : EqOn (Complex.exp ∘ fun z ↦ L z⁻¹) K A := by
    intro z hz
    simp only [Function.comp_apply]
    rw [hLexp z⁻¹ (mem_symm_annulus_inv hR hz), hinv z hz]
  have h1_mem : (1 : ℂ) ∈ A := sphere_one_subset_symm_annulus hR (by simp)
  have hEq : EqOn (fun z ↦ L z⁻¹) L A :=
    TauCeti.eqOn_of_eqOn_exp_comp hA_open hA_conn hL_inv hL hExp_inv hLexp h1_mem (by simp)
  exact ⟨L, hL, fun z hz ↦ ⟨hLexp z hz, hEq hz⟩⟩

/-! ### 2. Multiplicative Wiener–Hopf factors from a holomorphic logarithm -/

/-- The inner-disk (`+`) logarithmic Wiener–Hopf factor associated with `L` and circle radius `ρ`,
normalized by subtracting half the zero-mode coefficient. -/
@[expose] noncomputable def multLogPlus (L : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  TauCeti.laurentPosPart (TauCeti.circleLaurentCoeff L 0 ρ) 0 z -
    (1 / 2 : ℂ) * TauCeti.circleLaurentCoeff L 0 ρ 0

/-- Defining formula for `multLogPlus`. -/
theorem multLogPlus_def (L : ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    multLogPlus L ρ z =
      TauCeti.laurentPosPart (TauCeti.circleLaurentCoeff L 0 ρ) 0 z -
        (1 / 2 : ℂ) * TauCeti.circleLaurentCoeff L 0 ρ 0 := rfl

/-- The exterior (`-`) logarithmic Wiener–Hopf factor associated with `L` and circle radius `ρ`,
normalized by adding half the zero-mode coefficient so that
`multLogMinus L ρ ∞ = multLogPlus L ρ 0`. -/
@[expose] noncomputable def multLogMinus (L : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  TauCeti.laurentNegPart (TauCeti.circleLaurentCoeff L 0 ρ) 0 z +
    (1 / 2 : ℂ) * TauCeti.circleLaurentCoeff L 0 ρ 0

/-- Defining formula for `multLogMinus`. -/
theorem multLogMinus_def (L : ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    multLogMinus L ρ z =
      TauCeti.laurentNegPart (TauCeti.circleLaurentCoeff L 0 ρ) 0 z +
        (1 / 2 : ℂ) * TauCeti.circleLaurentCoeff L 0 ρ 0 := rfl

/-- The inner-disk (`+`) multiplicative Wiener–Hopf factor `exp (multLogPlus L ρ z)`. -/
@[expose] noncomputable def multPlus (L : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (multLogPlus L ρ z)

/-- Defining formula for `multPlus`. -/
theorem multPlus_def (L : ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    multPlus L ρ z = Complex.exp (multLogPlus L ρ z) := rfl

/-- The exterior (`-`) multiplicative Wiener–Hopf factor `exp (multLogMinus L ρ z)`. -/
@[expose] noncomputable def multMinus (L : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (multLogMinus L ρ z)

/-- Defining formula for `multMinus`. -/
theorem multMinus_def (L : ℂ → ℂ) (ρ : ℝ) (z : ℂ) :
    multMinus L ρ z = Complex.exp (multLogMinus L ρ z) := rfl

/-- The `+` Wiener–Hopf factor never vanishes. -/
@[simp]
theorem multPlus_ne_zero (L : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : multPlus L ρ z ≠ 0 :=
  Complex.exp_ne_zero _

/-- The `-` Wiener–Hopf factor never vanishes. -/
@[simp]
theorem multMinus_ne_zero (L : ℂ → ℂ) (ρ : ℝ) (z : ℂ) : multMinus L ρ z ≠ 0 :=
  Complex.exp_ne_zero _

/-- Value of `multLogPlus` at the origin as a half-normalized logarithmic circle integral. -/
theorem multLogPlus_zero (L : ℂ → ℂ) (ρ : ℝ) :
    multLogPlus L ρ 0 = (4 * Real.pi * I)⁻¹ * ∮ ξ in C(0, ρ), L ξ / ξ := by
  rw [multLogPlus_def, TauCeti.laurentPosPart_at_center]
  have hhalf : TauCeti.circleLaurentCoeff L 0 ρ 0 -
      (1 / 2 : ℂ) * TauCeti.circleLaurentCoeff L 0 ρ 0 =
      (1 / 2 : ℂ) * TauCeti.circleLaurentCoeff L 0 ρ 0 := by ring
  rw [hhalf, TauCeti.circleLaurentCoeff_def, smul_eq_mul, ← mul_assoc]
  have hconst : (1 / 2 : ℂ) * (2 * Real.pi * I : ℂ)⁻¹ = (4 * Real.pi * I : ℂ)⁻¹ := by
    rw [show (4 * Real.pi * I : ℂ) = 2 * (2 * Real.pi * I) by ring, mul_inv, one_div]
    ring
  rw [hconst]
  congr 1
  simp [sub_zero, inv_mul_eq_div]

private lemma hasLaurentSeriesOnAnnulus_of_ball_sdiff_closedBall
    {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁)) :
    TauCeti.HasLaurentSeriesOnAnnulus L (TauCeti.circleLaurentCoeff L 0 ρ)
      0 r₁ (ENNReal.ofReal r₂) := by
  have hr₂ : 0 < r₂ := hr₁.trans (hρ.1.trans hρ.2)
  have hsub : Metric.eball (0 : ℂ) (ENNReal.ofReal r₂) \ Metric.closedBall 0 r₁ ⊆
      Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ := by
    rw [Metric.eball_ofReal]
  exact DifferentiableOn.hasLaurentSeriesOnAnnulus (hL.mono hsub) hr₁.le hρ.1
    ((ENNReal.ofReal_lt_ofReal_iff hr₂).2 hρ.2)

/-- `multLogPlus L ρ` is complex-analytic on the entire inner disk `Metric.ball 0 r₂`. -/
theorem analyticOnNhd_multLogPlus {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁)) :
    AnalyticOnNhd ℂ (multLogPlus L ρ) (Metric.ball 0 r₂) := by
  have hser := hasLaurentSeriesOnAnnulus_of_ball_sdiff_closedBall hr₁ hρ hL
  have han : AnalyticOnNhd ℂ (TauCeti.laurentPosPart (TauCeti.circleLaurentCoeff L 0 ρ) 0)
      (Metric.ball 0 r₂) := by
    intro w hw
    refine hser.analyticOnNhd_laurentPosPart w ?_
    rwa [Metric.eball_ofReal]
  exact han.sub analyticOnNhd_const

/-- `multLogPlus L ρ` is complex-differentiable on `Metric.ball 0 r₂`. -/
theorem differentiableOn_multLogPlus {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁)) :
    DifferentiableOn ℂ (multLogPlus L ρ) (Metric.ball 0 r₂) :=
  (analyticOnNhd_multLogPlus hr₁ hρ hL).differentiableOn

/-- `multPlus L ρ` is complex-analytic on the entire inner disk `Metric.ball 0 r₂`. -/
theorem analyticOnNhd_multPlus {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁)) :
    AnalyticOnNhd ℂ (multPlus L ρ) (Metric.ball 0 r₂) :=
  (analyticOnNhd_multLogPlus hr₁ hρ hL).cexp

/-- `multPlus L ρ` is complex-differentiable on `Metric.ball 0 r₂`. -/
theorem differentiableOn_multPlus {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁)) :
    DifferentiableOn ℂ (multPlus L ρ) (Metric.ball 0 r₂) :=
  (analyticOnNhd_multPlus hr₁ hρ hL).differentiableOn

/-- `multLogMinus L ρ` is complex-analytic on the exterior `(Metric.closedBall 0 r₁)ᶜ`. -/
theorem analyticOnNhd_multLogMinus {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁)) :
    AnalyticOnNhd ℂ (multLogMinus L ρ) (Metric.closedBall 0 r₁)ᶜ :=
  (hasLaurentSeriesOnAnnulus_of_ball_sdiff_closedBall hr₁ hρ hL).analyticOnNhd_laurentNegPart.add
    analyticOnNhd_const

/-- `multLogMinus L ρ` is complex-differentiable on `(Metric.closedBall 0 r₁)ᶜ`. -/
theorem differentiableOn_multLogMinus {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁)) :
    DifferentiableOn ℂ (multLogMinus L ρ) (Metric.closedBall 0 r₁)ᶜ :=
  (analyticOnNhd_multLogMinus hr₁ hρ hL).differentiableOn

/-- `multMinus L ρ` is complex-analytic on the exterior `(Metric.closedBall 0 r₁)ᶜ`. -/
theorem analyticOnNhd_multMinus {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁)) :
    AnalyticOnNhd ℂ (multMinus L ρ) (Metric.closedBall 0 r₁)ᶜ :=
  (analyticOnNhd_multLogMinus hr₁ hρ hL).cexp

/-- `multMinus L ρ` is complex-differentiable on `(Metric.closedBall 0 r₁)ᶜ`. -/
theorem differentiableOn_multMinus {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁)) :
    DifferentiableOn ℂ (multMinus L ρ) (Metric.closedBall 0 r₁)ᶜ :=
  (analyticOnNhd_multMinus hr₁ hρ hL).differentiableOn

/-- Additive Wiener–Hopf decomposition `multLogPlus L ρ z + multLogMinus L ρ z = L z` on the open
annulus. -/
theorem multLogPlus_add_multLogMinus {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁))
    {z : ℂ} (hz : z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁) :
    multLogPlus L ρ z + multLogMinus L ρ z = L z := by
  have hser := hasLaurentSeriesOnAnnulus_of_ball_sdiff_closedBall hr₁ hρ hL
  have hz' : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r₂) \ Metric.closedBall 0 r₁ := by
    rwa [Metric.eball_ofReal]
  rw [multLogPlus_def, multLogMinus_def]
  have hsplit := hser.eq_laurentPosPart_add_laurentNegPart hz'
  linear_combination -hsplit

/-- Multiplicative Wiener–Hopf factorization `multPlus L ρ z * multMinus L ρ z = exp (L z)` on
the open annulus. -/
theorem multPlus_mul_multMinus {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁))
    {z : ℂ} (hz : z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁) :
    multPlus L ρ z * multMinus L ρ z = Complex.exp (L z) := by
  rw [multPlus_def, multMinus_def, ← Complex.exp_add,
    multLogPlus_add_multLogMinus hr₁ hρ hL hz]

/-- Multiplicative Wiener–Hopf factorization `multPlus L ρ z * multMinus L ρ z = K z` when
`Complex.exp (L z) = K z` on the open annulus. -/
theorem multPlus_mul_multMinus_of_exp_eq {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁)
    (hρ : ρ ∈ Set.Ioo r₁ r₂) {L K : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁))
    (hLK : ∀ w ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁, Complex.exp (L w) = K w)
    {z : ℂ} (hz : z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁) :
    multPlus L ρ z * multMinus L ρ z = K z :=
  (multPlus_mul_multMinus hr₁ hρ hL hz).trans (hLK z hz)

/-- As `z → cocompact ℂ`, `multMinus L ρ z` converges to `multPlus L ρ 0`. -/
theorem tendsto_multMinus_cocompact {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁)) :
    Filter.Tendsto (multMinus L ρ) (Filter.cocompact ℂ) (nhds (multPlus L ρ 0)) := by
  have hser := hasLaurentSeriesOnAnnulus_of_ball_sdiff_closedBall hr₁ hρ hL
  have hneg := hser.tendsto_laurentNegPart_cocompact
  have hlog : Filter.Tendsto (multLogMinus L ρ) (Filter.cocompact ℂ)
      (nhds (multLogPlus L ρ 0)) := by
    have hadd := hneg.add_const ((1 / 2 : ℂ) * TauCeti.circleLaurentCoeff L 0 ρ 0)
    have heq : (0 : ℂ) + (1 / 2 : ℂ) * TauCeti.circleLaurentCoeff L 0 ρ 0 =
        multLogPlus L ρ 0 := by
      rw [multLogPlus_def, TauCeti.laurentPosPart_at_center]
      ring
    rwa [heq] at hadd
  exact Complex.continuous_exp.continuousAt.tendsto.comp hlog

/-- Existence of a normalized multiplicative Wiener–Hopf factorization `K = KPlus * KMinus` on an
open concentric annulus `Metric.ball 0 r₂ \ Metric.closedBall 0 r₁` (`0 < r₁ < r₂`) when the
logarithmic winding integral around some circle `C(0, ρ)` (`ρ ∈ Set.Ioo r₁ r₂`) vanishes. -/
theorem exists_multFactorization {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂)
    (hρ : ρ ∈ Set.Ioo r₁ r₂) {K : ℂ → ℂ}
    (hK : DifferentiableOn ℂ K (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁))
    (hK₀ : ∀ z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁, K z ≠ 0)
    (hwind : (∮ ξ in C(0, ρ), deriv K ξ / K ξ) = 0) :
    ∃ KPlus KMinus : ℂ → ℂ,
      AnalyticOnNhd ℂ KPlus (Metric.ball 0 r₂) ∧
      (∀ z ∈ Metric.ball 0 r₂, KPlus z ≠ 0) ∧
      AnalyticOnNhd ℂ KMinus (Metric.closedBall 0 r₁)ᶜ ∧
      (∀ z ∈ (Metric.closedBall 0 r₁)ᶜ, KMinus z ≠ 0) ∧
      (∀ z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁, KPlus z * KMinus z = K z) ∧
      Filter.Tendsto KMinus (Filter.cocompact ℂ) (nhds (KPlus 0)) := by
  obtain ⟨L, hL, hLexp⟩ := exists_differentiableOn_log_on_annulus hr₁ hr hρ hK hK₀ hwind
  exact ⟨multPlus L ρ, multMinus L ρ,
    analyticOnNhd_multPlus hr₁ hρ hL, fun z _ ↦ multPlus_ne_zero L ρ z,
    analyticOnNhd_multMinus hr₁ hρ hL, fun z _ ↦ multMinus_ne_zero L ρ z,
    fun z hz ↦ multPlus_mul_multMinus_of_exp_eq hr₁ hρ hL (fun w hw ↦ hLexp w hw) hz,
    tendsto_multMinus_cocompact hr₁ hρ hL⟩

/-- Cauchy integral formula for `multLogMinus L ρ z` outside a circle of radius
`ρ' ∈ (r₁, r₂)`. -/
theorem multLogMinus_eq_circleIntegral {r₁ r₂ ρ ρ' : ℝ} (hr₁ : 0 < r₁)
    (hρ : ρ ∈ Set.Ioo r₁ r₂) (hr₁' : r₁ < ρ') (hρ'r₂ : ρ' < r₂)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁))
    {z : ℂ} (hz : ρ' < ‖z‖) :
    multLogMinus L ρ z =
      multLogPlus L ρ 0 - (2 * Real.pi * I)⁻¹ * ∮ ξ in C(0, ρ'), L ξ / (ξ - z) := by
  have hr₂ : 0 < r₂ := hr₁.trans (hρ.1.trans hρ.2)
  have hρ'_pos : 0 < ρ' := hr₁.trans hr₁'
  have hAnn_eq : Metric.eball (0 : ℂ) (ENNReal.ofReal r₂) \ Metric.closedBall 0 r₁ =
      Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ := by
    rw [Metric.eball_ofReal]
  have hL' : DifferentiableOn ℂ L
      (Metric.eball (0 : ℂ) (ENNReal.ofReal r₂) \ Metric.closedBall 0 r₁) :=
    hAnn_eq ▸ hL
  have hopen : IsOpen (Metric.eball (0 : ℂ) (ENNReal.ofReal r₂) \ Metric.closedBall 0 r₁) :=
    Metric.isOpen_eball.sdiff Metric.isClosed_closedBall
  have hcoeff : ∀ n : ℤ,
      TauCeti.circleLaurentCoeff L 0 ρ' n = TauCeti.circleLaurentCoeff L 0 ρ n := fun n ↦
    TauCeti.circleLaurentCoeff_eq_of_differentiable_on_open_annulus_off_countable hr₁.le hr₁'
      hρ.1 ((ENNReal.ofReal_lt_ofReal_iff hr₂).2 hρ'r₂)
      ((ENNReal.ofReal_lt_ofReal_iff hr₂).2 hρ.2) Set.countable_empty hL'.continuousOn
      (fun w hw ↦ (hL' w hw.1).differentiableAt (hopen.mem_nhds hw.1)) n
  have hsphere : Metric.sphere (0 : ℂ) ρ' ⊆ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁ := by
    intro ξ hξ
    rw [mem_sphere_zero_iff_norm] at hξ
    rw [mem_annulus_iff_norm, hξ]
    exact ⟨hr₁', hρ'r₂⟩
  have hint : CircleIntegrable L 0 ρ' :=
    (hL.continuousOn.mono hsphere).circleIntegrable hρ'_pos.le
  have hdist : ρ' < dist z 0 := by simpa [dist_zero_right] using hz
  have hsum := TauCeti.hasSum_circleLaurentCoeff_neg_add_one hρ'_pos hint hdist
  have hneg : TauCeti.laurentNegPart (TauCeti.circleLaurentCoeff L 0 ρ) 0 z =
      -((2 * Real.pi * I : ℂ)⁻¹ * ∮ ξ in C(0, ρ'), L ξ / (ξ - z)) := by
    rw [TauCeti.laurentNegPart_def]
    simp_rw [← hcoeff]
    rw [hsum.tsum_eq]
    simp [inv_mul_eq_div]
  rw [multLogMinus_def, hneg, multLogPlus_def, TauCeti.laurentPosPart_at_center]
  ring

/-- On the unit circle, inversion symmetry `L z⁻¹ = L z` implies evenness of circle Laurent
coefficients: `circleLaurentCoeff L 0 1 (-n) = circleLaurentCoeff L 0 1 n`. -/
theorem circleLaurentCoeff_neg_eq_of_inv_eq {L : ℂ → ℂ}
    (hinv : ∀ z ∈ Metric.sphere (0 : ℂ) 1, L z⁻¹ = L z) (n : ℤ) :
    TauCeti.circleLaurentCoeff L 0 1 (-n) = TauCeti.circleLaurentCoeff L 0 1 n := by
  rw [TauCeti.circleLaurentCoeff_def, TauCeti.circleLaurentCoeff_def]
  congr 1
  let f : ℝ → ℂ := fun θ ↦
    deriv (circleMap 0 1) θ • ((circleMap 0 1 θ - 0) ^ (-(-n) - 1) • L (circleMap 0 1 θ))
  let g : ℝ → ℂ := fun θ ↦
    deriv (circleMap 0 1) θ • ((circleMap 0 1 θ - 0) ^ (-n - 1) • L (circleMap 0 1 θ))
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) = ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ
  have hcomp := intervalIntegral.integral_comp_sub_left f (2 * Real.pi) (a := 0) (b := 2 * Real.pi)
  simp only [sub_zero, sub_self] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  let ξ : ℂ := circleMap 0 1 θ
  have hξ_mem : ξ ∈ Metric.sphere (0 : ℂ) 1 := circleMap_mem_sphere 0 zero_le_one θ
  have hξ_ne : ξ ≠ 0 := circleMap_ne_center one_ne_zero
  have hcm : circleMap 0 1 (2 * Real.pi - θ) = ξ⁻¹ := by
    simp only [ξ, circleMap, zero_add, Complex.ofReal_one, one_mul, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_ofNat, sub_mul, Complex.exp_sub,
      Complex.exp_two_pi_mul_I, one_div]
  have hξ_def : circleMap 0 1 θ = ξ := rfl
  simp only [f, g, deriv_circleMap, hcm, hξ_def, sub_zero, smul_eq_mul, hinv ξ hξ_mem]
  have hz1 : ξ⁻¹ * I * ((ξ⁻¹) ^ (-(-n) - 1) * L ξ) = I * ξ ^ (-n) * L ξ := by
    have hexp : (ξ⁻¹) ^ (-(-n) - 1) = ξ ^ (1 - n) := by
      rw [inv_zpow']
      congr 1
      ring
    have hzpow : ξ ^ (-1 : ℤ) * ξ ^ (1 - n) = ξ ^ (-n) := by
      rw [← zpow_add₀ hξ_ne]
      congr 1
      ring
    rw [hexp, ← zpow_neg_one ξ]
    calc
      ξ ^ (-1 : ℤ) * I * (ξ ^ (1 - n) * L ξ)
          = I * (ξ ^ (-1 : ℤ) * ξ ^ (1 - n)) * L ξ := by ring
      _ = I * ξ ^ (-n) * L ξ := by rw [hzpow]
  have hz2 : ξ * I * (ξ ^ (-n - 1) * L ξ) = I * ξ ^ (-n) * L ξ := by
    have hzpow : ξ ^ (1 : ℤ) * ξ ^ (-n - 1) = ξ ^ (-n) := by
      rw [← zpow_add₀ hξ_ne]
      congr 1
      ring
    calc
      ξ * I * (ξ ^ (-n - 1) * L ξ)
          = I * (ξ ^ (1 : ℤ) * ξ ^ (-n - 1)) * L ξ := by
              rw [zpow_one]
              ring
      _ = I * ξ ^ (-n) * L ξ := by rw [hzpow]
  exact hz1.trans hz2.symm

/-- For an inversion-invariant holomorphic function `L` on
`Metric.ball 0 R \ Metric.closedBall 0 R⁻¹` (`1 < R`), `multLogMinus L 1 z⁻¹ = multLogPlus L 1 z`
for `z ∈ Metric.ball 0 R` with `z ≠ 0`. -/
theorem multLogMinus_inv_eq_multLogPlus {R : ℝ} (hR : 1 < R) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (Metric.ball 0 R \ Metric.closedBall 0 R⁻¹))
    (hinv : ∀ z ∈ Metric.ball 0 R \ Metric.closedBall 0 R⁻¹, L z⁻¹ = L z)
    {z : ℂ} (hz : z ∈ Metric.ball 0 R) (hz₀ : z ≠ 0) :
    multLogMinus L 1 z⁻¹ = multLogPlus L 1 z := by
  have hr₁ : 0 < R⁻¹ := inv_pos.2 (zero_lt_one.trans hR)
  have hRinv : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hser := hasLaurentSeriesOnAnnulus_of_ball_sdiff_closedBall hr₁ ⟨hRinv, hR⟩ hL
  have hz' : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal R) := by
    rwa [Metric.eball_ofReal]
  have hsum : Summable (fun n : ℕ ↦ z ^ n * TauCeti.circleLaurentCoeff L 0 1 n) := by
    simpa [smul_eq_mul] using (hser.hasSum_laurentPosPart hz').summable
  have hcoeff : ∀ k : ℕ,
      TauCeti.circleLaurentCoeff L 0 1 (-((k : ℤ) + 1)) =
        TauCeti.circleLaurentCoeff L 0 1 (k + 1 : ℕ) := fun k ↦ by
    have hk : (-((k : ℤ) + 1)) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hk]
    exact circleLaurentCoeff_neg_eq_of_inv_eq
      (fun w hw ↦ hinv w (sphere_one_subset_symm_annulus hR hw)) _
  have hneg_eq : TauCeti.laurentNegPart (TauCeti.circleLaurentCoeff L 0 1) 0 z⁻¹ =
      ∑' k : ℕ, z ^ (k + 1) * TauCeti.circleLaurentCoeff L 0 1 (k + 1 : ℕ) := by
    rw [TauCeti.laurentNegPart_def]
    refine tsum_congr fun k ↦ ?_
    rw [sub_zero, smul_eq_mul, hcoeff k]
    have hzpow : (z⁻¹) ^ (-((k : ℤ) + 1)) = z ^ (k + 1) := by
      have hk : (-((k : ℤ) + 1)) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hk, zpow_neg, zpow_natCast, inv_eq_of_mul_eq_one_left]
      rw [← mul_pow, mul_inv_cancel₀ hz₀, one_pow]
    rw [hzpow]
  have hpos_eq : TauCeti.laurentPosPart (TauCeti.circleLaurentCoeff L 0 1) 0 z =
      TauCeti.circleLaurentCoeff L 0 1 0 +
        ∑' k : ℕ, z ^ (k + 1) * TauCeti.circleLaurentCoeff L 0 1 (k + 1 : ℕ) := by
    rw [TauCeti.laurentPosPart_def]
    simpa [smul_eq_mul] using hsum.tsum_eq_zero_add
  rw [multLogMinus_def, multLogPlus_def, hneg_eq, hpos_eq]
  ring

/-- For an inversion-invariant holomorphic function `L` on
`Metric.ball 0 R \ Metric.closedBall 0 R⁻¹` (`1 < R`), `multMinus L 1 z⁻¹ = multPlus L 1 z`
for `z ∈ Metric.ball 0 R` with `z ≠ 0`. -/
theorem multMinus_inv_eq_multPlus {R : ℝ} (hR : 1 < R) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (Metric.ball 0 R \ Metric.closedBall 0 R⁻¹))
    (hinv : ∀ z ∈ Metric.ball 0 R \ Metric.closedBall 0 R⁻¹, L z⁻¹ = L z)
    {z : ℂ} (hz : z ∈ Metric.ball 0 R) (hz₀ : z ≠ 0) :
    multMinus L 1 z⁻¹ = multPlus L 1 z := by
  rw [multMinus_def, multPlus_def, multLogMinus_inv_eq_multLogPlus hR hL hinv hz hz₀]

/-- For an inversion-invariant holomorphic function `L` on
`Metric.ball 0 R \ Metric.closedBall 0 R⁻¹` (`1 < R`), `multPlus L 1 z⁻¹ = multMinus L 1 z`
for `R⁻¹ < ‖z‖`. -/
theorem multPlus_inv_eq_multMinus {R : ℝ} (hR : 1 < R) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (Metric.ball 0 R \ Metric.closedBall 0 R⁻¹))
    (hinv : ∀ z ∈ Metric.ball 0 R \ Metric.closedBall 0 R⁻¹, L z⁻¹ = L z)
    {z : ℂ} (hz : R⁻¹ < ‖z‖) :
    multPlus L 1 z⁻¹ = multMinus L 1 z := by
  have hr₁ : 0 < R⁻¹ := inv_pos.2 (zero_lt_one.trans hR)
  have hz_pos : 0 < ‖z‖ := hr₁.trans hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hz_inv_ball : z⁻¹ ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_inv]
    have h := (inv_lt_inv₀ hz_pos hr₁).mpr hz
    rwa [inv_inv] at h
  rw [← multMinus_inv_eq_multPlus hR hL hinv hz_inv_ball (inv_ne_zero hz_ne), inv_inv]

/-- Cauchy integral formula for `multLogPlus L 1 z` in the inversion-symmetric setting. -/
theorem multLogPlus_eq_circleIntegral_of_inv_eq {R ρ' : ℝ} (hR : 1 < R) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (Metric.ball 0 R \ Metric.closedBall 0 R⁻¹))
    (hinv : ∀ z ∈ Metric.ball 0 R \ Metric.closedBall 0 R⁻¹, L z⁻¹ = L z)
    {z : ℂ} (hz₀ : 0 < ‖z‖) (hRρ' : R⁻¹ < ρ') (hρ'R : ρ' < R) (hρ'z : ρ' < ‖z⁻¹‖) :
    multLogPlus L 1 z =
      multLogPlus L 1 0 - (2 * Real.pi * I)⁻¹ * ∮ ξ in C(0, ρ'), L ξ / (ξ - z⁻¹) := by
  have hr₁ : 0 < R⁻¹ := inv_pos.2 (zero_lt_one.trans hR)
  have hRinv : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz₀
  have hnorm_lt : ‖z‖ < R := by
    have hinv_lt : R⁻¹ < ‖z‖⁻¹ := by simpa [norm_inv] using hRρ'.trans hρ'z
    have h := (inv_lt_inv₀ (inv_pos.2 hz₀) hr₁).mpr hinv_lt
    rwa [inv_inv, inv_inv] at h
  have hz_ball : z ∈ Metric.ball (0 : ℂ) R := mem_ball_zero_iff.mpr hnorm_lt
  rw [← multLogMinus_inv_eq_multLogPlus hR hL hinv hz_ball hz_ne]
  exact multLogMinus_eq_circleIntegral hr₁ ⟨hRinv, hR⟩ hRρ' hρ'R hL hρ'z

/-! ### 3. Inverse power series and Liouville uniqueness -/

/-- Taylor/Laurent coefficient of `(multPlus L ρ)⁻¹` at the origin, extracted along `C(0, ρ)`. -/
@[expose] noncomputable def invMultPlusCoeff (L : ℂ → ℂ) (ρ : ℝ) (n : ℕ) : ℂ :=
  TauCeti.circleLaurentCoeff (fun w ↦ (multPlus L ρ w)⁻¹) 0 ρ n

/-- Defining formula for `invMultPlusCoeff`. -/
theorem invMultPlusCoeff_def (L : ℂ → ℂ) (ρ : ℝ) (n : ℕ) :
    invMultPlusCoeff L ρ n =
      TauCeti.circleLaurentCoeff (fun w ↦ (multPlus L ρ w)⁻¹) 0 ρ n := rfl

private lemma hasFPowerSeriesOnBall_inv_multPlus {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁)
    (hρ : ρ ∈ Set.Ioo r₁ r₂) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁)) :
    HasFPowerSeriesOnBall (fun w ↦ (multPlus L ρ w)⁻¹)
      (TauCeti.laurentPosPowerSeries
        (TauCeti.circleLaurentCoeff (fun w ↦ (multPlus L ρ w)⁻¹) 0 ρ))
      0 (ENNReal.ofReal r₂) := by
  have hr₂ : 0 < r₂ := hr₁.trans (hρ.1.trans hρ.2)
  have hρ_pos : 0 < ρ := hr₁.trans hρ.1
  let F : ℂ → ℂ := fun w ↦ (multPlus L ρ w)⁻¹
  have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 r₂) :=
    (differentiableOn_multPlus hr₁ hρ hL).inv (fun w _ ↦ multPlus_ne_zero L ρ w)
  have hF_an0 : AnalyticAt ℂ F 0 :=
    (hF_diff.analyticOnNhd Metric.isOpen_ball) 0 (Metric.mem_ball_self hr₂)
  have hAnn_sub : Metric.eball (0 : ℂ) (ENNReal.ofReal r₂) \ Metric.closedBall 0 0 ⊆
      Metric.ball 0 r₂ := by
    rw [Metric.eball_ofReal]
    exact Set.sdiff_subset
  have hF_laurent : TauCeti.HasLaurentSeriesOnAnnulus F
      (TauCeti.circleLaurentCoeff F 0 ρ) 0 0 (ENNReal.ofReal r₂) :=
    DifferentiableOn.hasLaurentSeriesOnAnnulus (hF_diff.mono hAnn_sub) le_rfl hρ_pos
      ((ENNReal.ofReal_lt_ofReal_iff hr₂).2 hρ.2)
  have ha_neg : ∀ k : ℕ, TauCeti.circleLaurentCoeff F 0 ρ (-((k : ℤ) + 1)) = 0 :=
    fun k ↦ hF_laurent.coeff_neg_add_one_eq_zero_of_analyticAt hF_an0 EventuallyEq.rfl k
  have ha_zero : TauCeti.circleLaurentCoeff F 0 ρ 0 = F 0 :=
    hF_laurent.coeff_zero_eq_of_analyticAt hF_an0 EventuallyEq.rfl
  have hfps := hF_laurent.hasFPowerSeriesOnBall_update_of_neg_eq_zero ha_neg
  rwa [ha_zero, Function.update_eq_self] at hfps

/-- Power series expansion `(multPlus L ρ z)⁻¹ = ∑' n : ℕ, z ^ n * invMultPlusCoeff L ρ n` on
`Metric.ball 0 r₂`. -/
theorem hasSum_invMultPlus {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁) (hρ : ρ ∈ Set.Ioo r₁ r₂)
    {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁))
    {z : ℂ} (hz : z ∈ Metric.ball 0 r₂) :
    HasSum (fun n : ℕ ↦ z ^ n * invMultPlusCoeff L ρ n) (multPlus L ρ z)⁻¹ := by
  have hz' : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r₂) := by
    rwa [Metric.eball_ofReal]
  have hs := (hasFPowerSeriesOnBall_inv_multPlus hr₁ hρ hL).hasSum_sub hz'
  refine hs.congr_fun fun n ↦ ?_
  rw [sub_zero, TauCeti.laurentPosPowerSeries_apply, smul_eq_mul, invMultPlusCoeff_def]

/-- Iterated-derivative formula for `invMultPlusCoeff L ρ n`. -/
theorem invMultPlusCoeff_eq_iteratedDeriv {r₁ r₂ ρ : ℝ} (hr₁ : 0 < r₁)
    (hρ : ρ ∈ Set.Ioo r₁ r₂) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (Metric.ball 0 r₂ \ Metric.closedBall 0 r₁)) (n : ℕ) :
    invMultPlusCoeff L ρ n =
      ((n.factorial : ℂ)⁻¹) * iteratedDeriv n (fun w ↦ (multPlus L ρ w)⁻¹) 0 := by
  have hfac := (hasFPowerSeriesOnBall_inv_multPlus hr₁ hρ hL).factorial_smul 1 n
  rw [← iteratedDeriv_eq_iteratedFDeriv] at hfac
  change n.factorial •
      (TauCeti.laurentPosPowerSeries
        (TauCeti.circleLaurentCoeff (fun w ↦ (multPlus L ρ w)⁻¹) 0 ρ) n (fun _ ↦ 1)) =
      iteratedDeriv n (fun w ↦ (multPlus L ρ w)⁻¹) 0 at hfac
  rw [TauCeti.laurentPosPowerSeries_apply, one_pow, smul_eq_mul, one_mul,
    nsmul_eq_mul, ← invMultPlusCoeff_def] at hfac
  have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [← hfac, inv_mul_cancel_left₀ hn_ne]

/-- Laurent series expansion
`(multMinus L 1 z)⁻¹ = ∑' n : ℕ, z ^ (-(n : ℤ)) * invMultPlusCoeff L 1 n`
on `(Metric.closedBall 0 R⁻¹)ᶜ` when `L` is inversion-invariant. -/
theorem hasSum_invMultMinus_of_inv_eq {R : ℝ} (hR : 1 < R) {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L (Metric.ball 0 R \ Metric.closedBall 0 R⁻¹))
    (hinv : ∀ z ∈ Metric.ball 0 R \ Metric.closedBall 0 R⁻¹, L z⁻¹ = L z)
    {z : ℂ} (hz : R⁻¹ < ‖z‖) :
    HasSum (fun n : ℕ ↦ z ^ (-(n : ℤ)) * invMultPlusCoeff L 1 n) (multMinus L 1 z)⁻¹ := by
  have hr₁ : 0 < R⁻¹ := inv_pos.2 (zero_lt_one.trans hR)
  have hRinv : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hz_pos : 0 < ‖z‖ := hr₁.trans hz
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hz_inv_ball : z⁻¹ ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, norm_inv]
    have h := (inv_lt_inv₀ hz_pos hr₁).mpr hz
    rwa [inv_inv] at h
  have hz_inv_ne : z⁻¹ ≠ 0 := inv_ne_zero hz_ne
  have hplus := hasSum_invMultPlus hr₁ ⟨hRinv, hR⟩ hL hz_inv_ball
  rw [← multMinus_inv_eq_multPlus hR hL hinv hz_inv_ball hz_inv_ne, inv_inv] at hplus
  refine hplus.congr_fun fun n ↦ ?_
  rw [zpow_neg, zpow_natCast, inv_pow]

/-- Liouville uniqueness up to a global sign `±1` for normalized multiplicative Wiener–Hopf
factorizations on an open concentric annulus. -/
theorem exists_sign_of_multFactorization_eq {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂)
    {Kp₁ Km₁ Kp₂ Km₂ : ℂ → ℂ}
    (hKp₁ : DifferentiableOn ℂ Kp₁ (Metric.ball 0 r₂))
    (hKp₁₀ : ∀ z ∈ Metric.ball 0 r₂, Kp₁ z ≠ 0)
    (hKm₁ : DifferentiableOn ℂ Km₁ (Metric.closedBall 0 r₁)ᶜ)
    (hKm₁₀ : ∀ z ∈ (Metric.closedBall 0 r₁)ᶜ, Km₁ z ≠ 0)
    (hKp₂ : DifferentiableOn ℂ Kp₂ (Metric.ball 0 r₂))
    (hKp₂₀ : ∀ z ∈ Metric.ball 0 r₂, Kp₂ z ≠ 0)
    (hKm₂ : DifferentiableOn ℂ Km₂ (Metric.closedBall 0 r₁)ᶜ)
    (heq : ∀ z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁, Kp₁ z * Km₁ z = Kp₂ z * Km₂ z)
    (hnorm₁ : Filter.Tendsto Km₁ (Filter.cocompact ℂ) (nhds (Kp₁ 0)))
    (hnorm₂ : Filter.Tendsto Km₂ (Filter.cocompact ℂ) (nhds (Kp₂ 0))) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      (∀ z ∈ Metric.ball 0 r₂, Kp₁ z = ε * Kp₂ z) ∧
      (∀ z ∈ (Metric.closedBall 0 r₁)ᶜ, Km₁ z = ε * Km₂ z) := by
  classical
  have hr₂ : 0 < r₂ := hr₁.trans_lt hr
  have h0_mem : (0 : ℂ) ∈ Metric.ball 0 r₂ := Metric.mem_ball_self hr₂
  have hKp₁0_ne : Kp₁ 0 ≠ 0 := hKp₁₀ 0 h0_mem
  have hKp₂0_ne : Kp₂ 0 ≠ 0 := hKp₂₀ 0 h0_mem
  let Φ : ℂ → ℂ := fun z ↦ if z ∈ Metric.ball (0 : ℂ) r₂ then Kp₁ z / Kp₂ z else Km₂ z / Km₁ z
  have hΦ_ann : ∀ z ∈ Metric.ball (0 : ℂ) r₂ \ Metric.closedBall 0 r₁,
      Kp₁ z / Kp₂ z = Km₂ z / Km₁ z := by
    intro z hz
    have h1 : Kp₂ z ≠ 0 := hKp₂₀ z hz.1
    have h2 : Km₁ z ≠ 0 := hKm₁₀ z hz.2
    field_simp [h1, h2]
    exact heq z hz
  have hΦ_eq_plus : EqOn Φ (fun z ↦ Kp₁ z / Kp₂ z) (Metric.ball 0 r₂) := fun z hz ↦ by
    dsimp only [Φ]
    exact ite_eq_left (c := z ∈ Metric.ball (0 : ℂ) r₂) hz
  have hΦ_eq_minus : EqOn Φ (fun z ↦ Km₂ z / Km₁ z) (Metric.closedBall 0 r₁)ᶜ := by
    intro z hz
    dsimp only [Φ]
    by_cases hzb : z ∈ Metric.ball (0 : ℂ) r₂
    · exact (ite_eq_left (c := z ∈ Metric.ball (0 : ℂ) r₂) hzb).trans (hΦ_ann z ⟨hzb, hz⟩)
    · exact ite_eq_right (c := z ∈ Metric.ball (0 : ℂ) r₂) hzb
  have hΦ_diff : Differentiable ℂ Φ := by
    intro z
    by_cases hzb : z ∈ Metric.ball (0 : ℂ) r₂
    · exact (((hKp₁.div hKp₂ hKp₂₀) z hzb).differentiableAt
        (Metric.isOpen_ball.mem_nhds hzb)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hzb) hΦ_eq_plus)
    · have hzm : z ∈ (Metric.closedBall (0 : ℂ) r₁)ᶜ := by
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
        rw [mem_ball_zero_iff, not_lt] at hzb
        exact hr.trans_le hzb
      have hopen : IsOpen (Metric.closedBall (0 : ℂ) r₁)ᶜ := Metric.isClosed_closedBall.isOpen_compl
      exact (((hKm₂.div hKm₁ hKm₁₀) z hzm).differentiableAt
        (hopen.mem_nhds hzm)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hopen.mem_nhds hzm) hΦ_eq_minus)
  have hΦ_lim : Filter.Tendsto Φ (Filter.cocompact ℂ) (nhds (Kp₂ 0 / Kp₁ 0)) := by
    have hdiv : Filter.Tendsto (fun z ↦ Km₂ z / Km₁ z) (Filter.cocompact ℂ)
        (nhds (Kp₂ 0 / Kp₁ 0)) := hnorm₂.div hnorm₁ hKp₁0_ne
    refine hdiv.congr' ?_
    filter_upwards [(isCompact_closedBall (0 : ℂ) r₁).compl_mem_cocompact] with z hz
    exact (hΦ_eq_minus hz).symm
  have hΦ_const : ∀ z : ℂ, Φ z = Kp₂ 0 / Kp₁ 0 :=
    fun z ↦ hΦ_diff.apply_eq_of_tendsto_cocompact z hΦ_lim
  have hΦ0 : Kp₁ 0 / Kp₂ 0 = Kp₂ 0 / Kp₁ 0 :=
    (hΦ_eq_plus h0_mem).symm.trans (hΦ_const 0)
  have hsq : (Kp₁ 0) ^ 2 = (Kp₂ 0) ^ 2 := by
    field_simp [hKp₁0_ne, hKp₂0_ne] at hΦ0
    linear_combination hΦ0
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · refine ⟨1, Or.inl rfl, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have h := hΦ_const z
      rw [hΦ_eq_plus hz, hpos, div_self hKp₂0_ne] at h
      rw [one_mul]
      exact (div_eq_one_iff_eq (hKp₂₀ z hz)).mp h
    · have h := hΦ_const z
      rw [hΦ_eq_minus hz, hpos, div_self hKp₂0_ne] at h
      rw [one_mul]
      exact ((div_eq_one_iff_eq (hKm₁₀ z hz)).mp h).symm
  · refine ⟨-1, Or.inr rfl, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · have h := hΦ_const z
      rw [hΦ_eq_plus hz, hneg, div_neg_self hKp₂0_ne] at h
      rw [div_eq_iff (hKp₂₀ z hz)] at h
      rw [h]
    · have h := hΦ_const z
      rw [hΦ_eq_minus hz, hneg, div_neg_self hKp₂0_ne] at h
      rw [div_eq_iff (hKm₁₀ z hz)] at h
      rw [h]
      ring

/-- Exact uniqueness of normalized multiplicative Wiener–Hopf factorizations on an open
concentric annulus when `Kp₁ 0 = Kp₂ 0`. -/
theorem eq_of_multFactorization_eq {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂)
    {Kp₁ Km₁ Kp₂ Km₂ : ℂ → ℂ}
    (hKp₁ : DifferentiableOn ℂ Kp₁ (Metric.ball 0 r₂))
    (hKp₁₀ : ∀ z ∈ Metric.ball 0 r₂, Kp₁ z ≠ 0)
    (hKm₁ : DifferentiableOn ℂ Km₁ (Metric.closedBall 0 r₁)ᶜ)
    (hKm₁₀ : ∀ z ∈ (Metric.closedBall 0 r₁)ᶜ, Km₁ z ≠ 0)
    (hKp₂ : DifferentiableOn ℂ Kp₂ (Metric.ball 0 r₂))
    (hKp₂₀ : ∀ z ∈ Metric.ball 0 r₂, Kp₂ z ≠ 0)
    (hKm₂ : DifferentiableOn ℂ Km₂ (Metric.closedBall 0 r₁)ᶜ)
    (heq : ∀ z ∈ Metric.ball 0 r₂ \ Metric.closedBall 0 r₁, Kp₁ z * Km₁ z = Kp₂ z * Km₂ z)
    (hnorm₁ : Filter.Tendsto Km₁ (Filter.cocompact ℂ) (nhds (Kp₁ 0)))
    (hnorm₂ : Filter.Tendsto Km₂ (Filter.cocompact ℂ) (nhds (Kp₂ 0)))
    (h0 : Kp₁ 0 = Kp₂ 0) :
    (∀ z ∈ Metric.ball 0 r₂, Kp₁ z = Kp₂ z) ∧
      (∀ z ∈ (Metric.closedBall 0 r₁)ᶜ, Km₁ z = Km₂ z) := by
  have hr₂ : 0 < r₂ := hr₁.trans_lt hr
  have h0_mem : (0 : ℂ) ∈ Metric.ball 0 r₂ := Metric.mem_ball_self hr₂
  obtain ⟨ε, hε, hplus, hminus⟩ := exists_sign_of_multFactorization_eq hr₁ hr
    hKp₁ hKp₁₀ hKm₁ hKm₁₀ hKp₂ hKp₂₀ hKm₂ heq hnorm₁ hnorm₂
  have hε1 : ε = 1 := by
    have h := hplus 0 h0_mem
    rw [h0] at h
    have hne : Kp₂ 0 ≠ 0 := hKp₂₀ 0 h0_mem
    have hmul : (ε - 1) * Kp₂ 0 = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)
  subst hε1
  exact ⟨fun z hz ↦ by simpa using hplus z hz, fun z hz ↦ by simpa using hminus z hz⟩

/-- Benchmark witness on the symmetric annulus `Metric.ball 0 2 \ Metric.closedBall 0 (2⁻¹)` for
the non-constant inversion-invariant symbol `z ↦ Complex.exp (z + z⁻¹)` with logarithm
`L z = z + z⁻¹`: `multPlus L 1 z = Complex.exp z`, `multMinus L 1 z = Complex.exp z⁻¹`, and
`invMultPlusCoeff L 1 n = (n.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ n`. -/
private theorem exp_add_inv_multFactorization_witness :
    let L : ℂ → ℂ := fun z ↦ z + z⁻¹
    DifferentiableOn ℂ L (Metric.ball 0 2 \ Metric.closedBall 0 (2 : ℝ)⁻¹) ∧
    (∀ z ∈ Metric.ball 0 2 \ Metric.closedBall 0 (2 : ℝ)⁻¹, L z⁻¹ = L z) ∧
    (∀ z : ℂ, multPlus L 1 z = Complex.exp z) ∧
    (∀ z : ℂ, multMinus L 1 z = Complex.exp z⁻¹) ∧
    (∀ n : ℕ, invMultPlusCoeff L 1 n = (n.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ n) := by
  intro L
  have hR : (1 : ℝ) < 2 := by norm_num
  have hr₁ : (0 : ℝ) < (2 : ℝ)⁻¹ := by norm_num
  have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 2 \ Metric.closedBall 0 (2 : ℝ)⁻¹) := by
    refine differentiableOn_id.add ?_
    intro z hz
    have hz_ne : z ≠ 0 := norm_pos_iff.mp (hr₁.trans (mem_annulus_iff_norm.mp hz).1)
    exact (differentiableAt_inv hz_ne).differentiableWithinAt
  have hL_inv : ∀ z ∈ Metric.ball 0 2 \ Metric.closedBall 0 (2 : ℝ)⁻¹, L z⁻¹ = L z := fun z _ ↦ by
    simp [L, inv_inv, add_comm]
  have hcoeff : ∀ m : ℤ,
      TauCeti.circleLaurentCoeff L 0 1 m =
        (if m = 1 then (1 : ℂ) else 0) + (if m = -1 then (1 : ℂ) else 0) := by
    intro m
    have hL_eq : L = fun z : ℂ ↦
        ((z - 0) ^ (1 : ℤ) • (1 : ℂ)) + ((z - 0) ^ (-1 : ℤ) • (1 : ℂ)) := by
      ext z
      simp [L]
    have hi1 : CircleIntegrable (fun z : ℂ ↦ (z - 0) ^ (1 : ℤ) • (1 : ℂ)) 0 1 := by
      simp only [sub_zero, zpow_one, smul_eq_mul, mul_one]
      exact continuous_id.continuousOn.circleIntegrable zero_le_one
    have hi2 : CircleIntegrable (fun z : ℂ ↦ (z - 0) ^ (-1 : ℤ) • (1 : ℂ)) 0 1 := by
      have hc : ContinuousOn (fun z : ℂ ↦ (z - 0) ^ (-1 : ℤ) • (1 : ℂ)) (Metric.sphere 0 1) := by
        intro z hz
        have hz_ne : z ≠ 0 := ne_of_mem_sphere hz one_ne_zero
        simpa only [sub_zero, zpow_neg_one, smul_eq_mul, mul_one] using
          (continuousAt_inv₀ hz_ne).continuousWithinAt
      exact hc.circleIntegrable zero_le_one
    rw [hL_eq, TauCeti.circleLaurentCoeff_add hi1 hi2 m,
      TauCeti.circleLaurentCoeff_sub_zpow_smul (1 : ℂ) 0 zero_lt_one 1 m,
      TauCeti.circleLaurentCoeff_sub_zpow_smul (1 : ℂ) 0 zero_lt_one (-1) m]
  have hcoeff0 : TauCeti.circleLaurentCoeff L 0 1 0 = 0 := by
    rw [hcoeff 0]
    norm_num
  have hplus : ∀ z : ℂ, multPlus L 1 z = Complex.exp z := by
    intro z
    rw [multPlus_def, multLogPlus_def, hcoeff0, mul_zero, sub_zero, TauCeti.laurentPosPart_def]
    have htsum : (∑' n : ℕ, (z - 0) ^ n • TauCeti.circleLaurentCoeff L 0 1 n) = z := by
      rw [tsum_eq_single 1]
      · have h1 : TauCeti.circleLaurentCoeff L 0 1 1 = 1 := by
          rw [hcoeff 1]
          norm_num
        simp [h1]
      · intro n hn
        have hn1 : (n : ℤ) ≠ 1 := by exact_mod_cast hn
        have hn2 : (n : ℤ) ≠ -1 := by omega
        rw [hcoeff n, ite_eq_right hn1, ite_eq_right hn2, add_zero, smul_zero]
    rw [htsum]
  have hminus : ∀ z : ℂ, multMinus L 1 z = Complex.exp z⁻¹ := by
    intro z
    rw [multMinus_def, multLogMinus_def, hcoeff0, mul_zero, add_zero, TauCeti.laurentNegPart_def]
    have htsum : (∑' k : ℕ,
        (z - 0) ^ (-((k : ℤ) + 1)) • TauCeti.circleLaurentCoeff L 0 1 (-((k : ℤ) + 1))) =
        z⁻¹ := by
      rw [tsum_eq_single 0]
      · have h0 : TauCeti.circleLaurentCoeff L 0 1 (-1) = 1 := by
          rw [hcoeff (-1)]
          norm_num
        simp [h0]
      · intro k hk
        have hk1 : -((k : ℤ) + 1) ≠ 1 := by omega
        have hk2 : -((k : ℤ) + 1) ≠ -1 := by omega
        rw [hcoeff (-((k : ℤ) + 1)), ite_eq_right hk1, ite_eq_right hk2, add_zero, smul_zero]
    rw [htsum]
  refine ⟨hL_diff, hL_inv, hplus, hminus, fun n ↦ ?_⟩
  rw [invMultPlusCoeff_eq_iteratedDeriv hr₁ ⟨by norm_num, hR⟩ hL_diff n]
  have hfun : (fun w ↦ (multPlus L 1 w)⁻¹) = fun w ↦ Complex.exp (-w) := by
    ext w
    rw [hplus w, Complex.exp_neg]
  rw [hfun]
  congr 1
  induction n with
  | zero => simp
  | succ k ih =>
    have hderiv : deriv (fun w : ℂ ↦ Complex.exp (-w)) = -fun w : ℂ ↦ Complex.exp (-w) := by
      ext w
      change deriv (Complex.exp ∘ Neg.neg) w = -Complex.exp (-w)
      rw [((Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_id w).neg).deriv, mul_neg_one]
    rw [iteratedDeriv_succ', hderiv, iteratedDeriv_neg, ih]
    ring

end PaperLib.WienerHopf
