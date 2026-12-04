module

public import PaperLib.NumberTheory.LanglandsTrace.CongruenceScattering
import PaperLib.NumberTheory.LanglandsTrace.ZetaVerticalBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Critical-Line Asymptotics for Congruence Scattering Determinants and Selberg Trace Kernels

This module combines vertical-line bounds on `logDeriv riemannZeta` with sectorial digamma
asymptotics to control the critical-line scattering phase and Selberg trace kernel
$\mathcal{C}_{0, \ell}(1 / 2 + i t)$, defining the real main spectral counting term
`AutomorphicForm.scatteringMainTerm` and proving its two-sided linear Weyl derivative bounds.

## Main declarations

- `AutomorphicForm.scatteringMainTerm`
- `AutomorphicForm.continuous_scatteringMainTerm`, `AutomorphicForm.hasDerivAt_scatteringMainTerm`
- `AutomorphicForm.scatteringMainTerm_eq_symm_integral`
- `AutomorphicForm.exists_scatteringMainTerm_deriv_bounds`
-/

@[expose] public section

namespace AutomorphicForm

open PaperLib.AutomorphicForm

section CriticalLineAsymptotics

open Asymptotics Complex ComplexConjugate Filter MeasureTheory Set
open scoped Real Topology

/-- Every complex number with strictly positive real part satisfies $|\arg(s)| \le \pi / 2$. -/
private lemma abs_arg_le_pi_div_two_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    |s.arg| ≤ Real.pi / 2 := by
  by_contra hgt
  push Not at hgt
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hcos_pos : 0 < Real.cos s.arg := by
    rw [Complex.cos_arg hs0]
    exact div_pos hs (norm_pos_iff.mpr hs0)
  have hcos_nonpos : Real.cos |s.arg| ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hgt.le
      ((Complex.abs_arg_le_pi s).trans (by linarith [Real.pi_pos]))
  rw [Real.cos_abs] at hcos_nonpos
  linarith

/-- Uniform logarithmic upper bound on $\|\psi(s)\|$ for $\mathrm{Re}(s) > 0$ and $\|s\| \ge 1$. -/
private lemma norm_digamma_le_of_re_pos {s : ℂ} (hs : 0 < s.re) (hnorm : 1 ≤ ‖s‖) :
    ‖Complex.digamma s‖ ≤ Real.log ‖s‖ + 10 := by
  have harg : |s.arg| ≤ Real.pi - Real.pi / 2 := by
    linarith [abs_arg_le_pi_div_two_of_re_pos hs]
  have hsec := Complex.norm_digamma_sub_log_le_of_abs_arg_le
    (δ := Real.pi / 2) (by positivity) (by linarith [Real.pi_pos]) harg
  rw [Real.cos_pi_div_two] at hsec
  have hsec' : ‖Complex.digamma s - Complex.log s‖ ≤ 5 := by
    have h1 : (1 + 4 / (1 - (0 : ℝ)) ^ 2) / ‖s‖ = 5 / ‖s‖ := by norm_num
    rw [h1] at hsec
    exact hsec.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
  have hlog : ‖Complex.log s‖ ≤ Real.log ‖s‖ + Real.pi := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log s)
    rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg hnorm)] at h1
    linarith [Complex.abs_arg_le_pi s]
  have htri : ‖Complex.digamma s‖ ≤ ‖Complex.digamma s - Complex.log s‖ + ‖Complex.log s‖ := by
    simpa [sub_add_cancel] using norm_add_le (Complex.digamma s - Complex.log s) (Complex.log s)
  linarith [Real.pi_lt_four]

/-- Logarithmic derivative of `zetaEntireCompletion` on the vertical line $\mathrm{Re}(w) = 1$,
$w \ne 1$. -/
private lemma logDeriv_zetaEntireCompletion_eq {w : ℂ} (hw_re : 1 ≤ w.re) (hw1 : w ≠ 1) :
    logDeriv TauCeti.LFunctions.zetaEntireCompletion w =
      w⁻¹ + (w - 1)⁻¹ - (Real.log Real.pi : ℂ) / 2 +
        Complex.digamma (w / 2) / 2 + logDeriv riemannZeta w := by
  have hw0 : w ≠ 0 := fun h ↦ by norm_num [h] at hw_re
  have hw_pos : 0 < w.re := by linarith
  have hw2_nonpole : ∀ m : ℕ, w / 2 ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm
    simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hG_ne : Complex.Gamma (w / 2) ≠ 0 := Complex.Gamma_ne_zero hw2_nonpole
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hGℝ_ne : Complex.Gammaℝ w ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    exact mul_ne_zero (by rw [Complex.cpow_def_of_ne_zero hpi_ne]; exact Complex.exp_ne_zero _)
      hG_ne
  have hζ_ne : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hw_re
  have hev : TauCeti.LFunctions.zetaEntireCompletion =ᶠ[𝓝 w]
      fun z : ℂ ↦ (z * (z - 1)) * (Complex.Gammaℝ z * riemannZeta z) := by
    have hopen : IsOpen ({z : ℂ | 0 < z.re} ∩ {z : ℂ | z ≠ 1}) :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_ne (x := (1 : ℂ)))
    filter_upwards [hopen.mem_nhds ⟨hw_pos, hw1⟩] with z ⟨hzpos, hz1⟩
    have hzpos' : 0 < z.re := hzpos
    have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hzpos'
    have hGz : Complex.Gammaℝ z ≠ 0 := by
      rw [Complex.Gammaℝ_def]
      refine mul_ne_zero (by rw [Complex.cpow_def_of_ne_zero hpi_ne]; exact Complex.exp_ne_zero _)
        (Complex.Gamma_ne_zero fun m hm ↦ ?_)
      have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hz0 hz1,
      riemannZeta_def_of_ne_zero hz0, mul_div_cancel₀ _ hGz]
  have hd_poly : DifferentiableAt ℂ (fun z : ℂ ↦ z * (z - 1)) w := by fun_prop
  have hd_pi : DifferentiableAt ℂ (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) w := by
    have h1 := (differentiable_ofReal_cpow Real.pi_pos) (-w / 2)
    exact h1.comp w (differentiableAt_id.neg.div_const 2)
  have hd_Gam : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (z / 2)) w :=
    (Complex.differentiableAt_Gamma _ hw2_nonpole).comp w (differentiableAt_id.div_const 2)
  have hd_Gℝ : DifferentiableAt ℂ Complex.Gammaℝ w := by
    rw [show Complex.Gammaℝ = fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from
      funext Complex.Gammaℝ_def]
    exact hd_pi.mul hd_Gam
  have hd_ζ : DifferentiableAt ℂ riemannZeta w := differentiableAt_riemannZeta hw1
  have hev_ld : logDeriv TauCeti.LFunctions.zetaEntireCompletion w =
      logDeriv (fun z : ℂ ↦ (z * (z - 1)) * (Complex.Gammaℝ z * riemannZeta z)) w := by
    rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have hld_outer := logDeriv_fun_mul (f := fun z : ℂ ↦ z * (z - 1))
    (g := fun z : ℂ ↦ Complex.Gammaℝ z * riemannZeta z) w
    (mul_ne_zero hw0 (sub_ne_zero.mpr hw1)) (mul_ne_zero hGℝ_ne hζ_ne) hd_poly (hd_Gℝ.mul hd_ζ)
  have hld_poly := logDeriv_fun_mul (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ z - 1) w
    hw0 (sub_ne_zero.mpr hw1) differentiableAt_fun_id (differentiableAt_fun_id.sub_const 1)
  have hld_grz := logDeriv_fun_mul (f := Complex.Gammaℝ) (g := riemannZeta) w
    hGℝ_ne hζ_ne hd_Gℝ hd_ζ
  rw [hev_ld, hld_outer, hld_poly, hld_grz]
  have hld_id : logDeriv (fun z : ℂ ↦ z) w = w⁻¹ := by simp [logDeriv_apply]
  have hld_sub : logDeriv (fun z : ℂ ↦ z - 1) w = (w - 1)⁻¹ := by
    rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
  have hld_Gℝ : logDeriv Complex.Gammaℝ w =
      -(Real.log Real.pi : ℂ) / 2 + Complex.digamma (w / 2) / 2 := by
    rw [show Complex.Gammaℝ = fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2) from
      funext Complex.Gammaℝ_def,
      logDeriv_fun_mul w (by rw [Complex.cpow_def_of_ne_zero hpi_ne]; exact Complex.exp_ne_zero _)
        hG_ne hd_pi hd_Gam]
    have hld_pi : logDeriv (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) w =
        -(Real.log Real.pi : ℂ) / 2 := by
      have heq : (fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2)) =
          fun z : ℂ ↦ Complex.exp (Complex.log (Real.pi : ℂ) * (-z / 2)) :=
        funext fun z ↦ Complex.cpow_def_of_ne_zero hpi_ne (-z / 2)
      rw [heq, logDeriv_apply]
      have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp (Complex.log (Real.pi : ℂ) * (-z / 2)))
          (Complex.exp (Complex.log (Real.pi : ℂ) * (-w / 2)) *
            (Complex.log (Real.pi : ℂ) * (-1 / 2))) w :=
        (((hasDerivAt_id w).neg.div_const 2).const_mul (Complex.log (Real.pi : ℂ))).cexp
      rw [hd.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _),
        ← Complex.ofReal_log Real.pi_pos.le]
      ring
    have hld_Gam : logDeriv (fun z : ℂ ↦ Complex.Gamma (z / 2)) w =
        Complex.digamma (w / 2) / 2 := by
      rw [logDeriv_fun_comp (f := Complex.Gamma) (g := fun z : ℂ ↦ z / 2)
        (Complex.differentiableAt_Gamma _ hw2_nonpole)
        (differentiableAt_fun_id.div_const (2 : ℂ)), Complex.digamma_def]
      simp [div_eq_mul_inv]
    rw [hld_pi, hld_Gam]
  rw [hld_id, hld_sub, hld_Gℝ]; ring

/-- On the critical line $\mathrm{Re}(s) = 1 / 2$, `logDeriv (scatteringDet h Q)` is purely real
and even in $t$. -/
theorem logDeriv_scatteringDet_criticalLine_real_even {h Q : ℕ} (hh : 0 < h) (t : ℝ) :
    (logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + (t : ℂ) * I)).im = 0 ∧
      logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I) =
        logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hs_conj : conj s = 1 - s := by apply Complex.ext <;> simp [s]; norm_num
  have hs_neg : (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I = conj s := by
    apply Complex.ext <;> simp [s]
  have h1s : 1 - s = (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I := hs_conj.symm.trans hs_neg.symm
  have hconj_ld : logDeriv (scatteringDet h Q) (conj s) =
      conj (logDeriv (scatteringDet h Q) s) :=
    logDeriv_conj_of_conj_eq (scatteringDet_conj hh) s
  have hfe : logDeriv (scatteringDet h Q) (1 - s) = logDeriv (scatteringDet h Q) s := by
    have hφ := isEisensteinScatteringDet_scatteringDet (Q := Q) hh
    have hcrit := hφ.criticalLine t
    have hcrit' := hφ.criticalLine (-t)
    have hopen : IsOpen {z : ℂ | AnalyticAt ℂ (scatteringDet h Q) z ∧ scatteringDet h Q z ≠ 0} := by
      rw [isOpen_iff_mem_nhds]
      intro z ⟨han, hne⟩
      filter_upwards [han.eventually_analyticAt, han.continuousAt.eventually_ne hne] with w h1 h2
      exact ⟨h1, h2⟩
    have hU : IsOpen ({z : ℂ | AnalyticAt ℂ (scatteringDet h Q) z ∧ scatteringDet h Q z ≠ 0} ∩
        (fun z : ℂ ↦ 1 - z) ⁻¹'
          {z : ℂ | AnalyticAt ℂ (scatteringDet h Q) z ∧ scatteringDet h Q z ≠ 0}) :=
      hopen.inter (hopen.preimage (continuous_const.sub continuous_id))
    have hsU : s ∈ {z : ℂ | AnalyticAt ℂ (scatteringDet h Q) z ∧ scatteringDet h Q z ≠ 0} ∩
        (fun z : ℂ ↦ 1 - z) ⁻¹'
          {z : ℂ | AnalyticAt ℂ (scatteringDet h Q) z ∧ scatteringDet h Q z ≠ 0} :=
      ⟨⟨hcrit.1, hφ.criticalLine_ne_zero t⟩, by
        change AnalyticAt ℂ (scatteringDet h Q) (1 - s) ∧ scatteringDet h Q (1 - s) ≠ 0
        rw [h1s]; exact ⟨hcrit'.1, hφ.criticalLine_ne_zero (-t)⟩⟩
    have hev : (fun z : ℂ ↦ scatteringDet h Q (1 - z)) =ᶠ[𝓝 s]
        fun z : ℂ ↦ (scatteringDet h Q z)⁻¹ := by
      filter_upwards [hU.mem_nhds hsU] with z ⟨⟨ha1, hne1⟩, ⟨ha2, hne2⟩⟩
      have ho1 : meromorphicOrderAt (scatteringDet h Q) z = 0 :=
        ha1.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne1
      have ho2 : meromorphicOrderAt (scatteringDet h Q) (1 - z) = 0 :=
        ha2.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hne2
      have hmul := scatteringDet_functional_eq hh ho1 ho2
      exact eq_inv_of_mul_eq_one_right hmul
    have hld1 : logDeriv (fun z : ℂ ↦ scatteringDet h Q (1 - z)) s =
        -logDeriv (scatteringDet h Q) (1 - s) := by
      rw [logDeriv_apply, logDeriv_apply, deriv_comp_const_sub, neg_div]
    have hld2 : logDeriv (fun z : ℂ ↦ (scatteringDet h Q z)⁻¹) s =
        -logDeriv (scatteringDet h Q) s := by
      have hpow : (fun z : ℂ ↦ (scatteringDet h Q z)⁻¹) =
          fun z : ℂ ↦ (scatteringDet h Q z) ^ (-1 : ℤ) := funext fun z ↦ (zpow_neg_one _).symm
      rw [hpow, logDeriv_fun_zpow hcrit.1.differentiableAt (-1)]
      push_cast; ring
    have heq : logDeriv (fun z : ℂ ↦ scatteringDet h Q (1 - z)) s =
        logDeriv (fun z : ℂ ↦ (scatteringDet h Q z)⁻¹) s := by
      rw [logDeriv_apply, logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    rw [hld1, hld2] at heq
    exact neg_inj.mp heq
  rw [hs_neg, hconj_ld]
  have hreal : conj (logDeriv (scatteringDet h Q) s) = logDeriv (scatteringDet h Q) s := by
    rw [← hconj_ld, hs_conj, hfe]
  exact ⟨Complex.conj_eq_iff_im.mp hreal, hreal⟩

/-- On the critical line $s = 1 / 2 + i t$ ($t \ge 4$), the logarithmic derivative of
`scatteringDet h Q` grows at most as $O((\log t)^9)$. -/
theorem exists_norm_logDeriv_scatteringDet_criticalLine_le {h Q : ℕ} (hh : 0 < h) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 4 ≤ t →
      ‖logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤ C * (Real.log t) ^ 9 + C := by
  obtain ⟨Cz, hCz_pos, hCz⟩ := exists_norm_logDeriv_riemannZeta_one_add_mul_I_le
  let CE : ℝ := ∑ p ∈ Q.primeFactors,
    2 * Real.log (p : ℝ) * (Real.sqrt (p : ℝ) / (Real.sqrt (p : ℝ) - 1))
  let C : ℝ := max 1 (2 ^ 12 * Cz + 2 * |Real.log (h : ℝ)| + CE + 100)
  have hCE_nonneg : 0 ≤ CE := Finset.sum_nonneg fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hsq : 1 < Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    positivity
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hlogt_gt1 : 1 < Real.log t := by
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) ht]
  have hs0 : s ≠ 0 := fun h ↦ by have := congrArg Complex.im h; simp [s] at this; linarith
  have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp [s] at this; linarith
  have h2s_re : (2 * s).re = 1 := by simp [s]
  have h2s_im : (2 * s).im = 2 * t := by simp [s]
  have h2s_eq : 2 * s = 1 + ((2 * t : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [s]
  have h2s1_eq : 2 * s - 1 = 1 - conj (2 * s) := by
    apply Complex.ext <;> simp [s]
  have h2s_ne1 : 2 * s ≠ 1 := fun h ↦ by
    have := congrArg Complex.im h; simp [s] at this; linarith
  have hξ2s_ne : TauCeti.LFunctions.zetaEntireCompletion (2 * s) ≠ 0 :=
    zetaEntireCompletion_ne_zero_of_one_le_re (by rw [h2s_re])
  have hξ2s1_ne : TauCeti.LFunctions.zetaEntireCompletion (2 * s - 1) ≠ 0 := by
    rw [h2s1_eq, TauCeti.LFunctions.zetaEntireCompletion_one_sub, zetaEntireCompletion_conj]
    exact star_ne_zero.mpr hξ2s_ne
  -- Compute `logDeriv (scatteringDet h Q) s` by differentiating the 4 factors.
  let f1 : ℂ → ℂ := fun z ↦ (h : ℂ) ^ (1 - 2 * z)
  let f2 : ℂ → ℂ := fun z ↦
    ∏ p ∈ Q.primeFactors, ((p : ℂ) ^ (1 - z) + 1) / ((p : ℂ) ^ z + 1)
  let f3 : ℂ → ℂ := fun z ↦ z / (z - 1)
  let f4 : ℂ → ℂ := fun z ↦
    TauCeti.LFunctions.zetaEntireCompletion (2 * z - 1) /
      TauCeti.LFunctions.zetaEntireCompletion (2 * z)
  have hf1_d : DifferentiableAt ℂ f1 s := by
    have hd := (differentiable_ofReal_cpow (Nat.cast_pos.mpr hh)) (1 - 2 * s)
    have hlin : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - 2 * z) s :=
      (differentiableAt_const (1 : ℂ)).fun_sub (differentiableAt_id.const_mul 2)
    exact hd.comp s hlin
  have hf1_ne : f1 s ≠ 0 := natCast_cpow_ne_zero hh (1 - 2 * s)
  have hfac_d (p : ℕ) (hp : p ∈ Q.primeFactors) :
      DifferentiableAt ℂ (fun z : ℂ ↦ ((p : ℂ) ^ (1 - z) + 1) / ((p : ℂ) ^ z + 1)) s ∧
        ((p : ℂ) ^ (1 - s) + 1) / ((p : ℂ) ^ s + 1) ≠ 0 := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd1 : DifferentiableAt ℂ (fun z : ℂ ↦ (p : ℂ) ^ (1 - z) + 1) s :=
      ((differentiable_ofReal_cpow (Nat.cast_pos.mpr hpr.pos) (1 - s)).comp s
        ((differentiableAt_const (1 : ℂ)).fun_sub differentiableAt_id)).add_const 1
    have hd2 : DifferentiableAt ℂ (fun z : ℂ ↦ (p : ℂ) ^ z + 1) s :=
      (differentiable_ofReal_cpow (Nat.cast_pos.mpr hpr.pos) s).add_const 1
    have hne1 : (p : ℂ) ^ (1 - s) + 1 ≠ 0 :=
      prime_cpow_add_one_ne_zero hpr (by simp [s]; norm_num)
    have hne2 : (p : ℂ) ^ s + 1 ≠ 0 :=
      prime_cpow_add_one_ne_zero hpr (by simp [s])
    exact ⟨hd1.div hd2 hne2, div_ne_zero hne1 hne2⟩
  have hf2_d : DifferentiableAt ℂ f2 s :=
    DifferentiableAt.fun_finsetProd fun p hp ↦ (hfac_d p hp).1
  have hf2_ne : f2 s ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hfac_d p hp).2
  have hf3_d : DifferentiableAt ℂ f3 s :=
    differentiableAt_id.div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hs1)
  have hf3_ne : f3 s ≠ 0 := div_ne_zero hs0 (sub_ne_zero.mpr hs1)
  have hd_ξ1 : DifferentiableAt ℂ (fun z : ℂ ↦ TauCeti.LFunctions.zetaEntireCompletion (2 * z - 1))
      s := (TauCeti.LFunctions.differentiable_zetaEntireCompletion (2 * s - 1)).comp s
        ((differentiableAt_id.const_mul 2).sub_const 1)
  have hd_ξ2 : DifferentiableAt ℂ (fun z : ℂ ↦ TauCeti.LFunctions.zetaEntireCompletion (2 * z)) s :=
    (TauCeti.LFunctions.differentiable_zetaEntireCompletion (2 * s)).comp s
      (differentiableAt_id.const_mul 2)
  have hf4_d : DifferentiableAt ℂ f4 s := hd_ξ1.div hd_ξ2 hξ2s_ne
  have hf4_ne : f4 s ≠ 0 := div_ne_zero hξ2s1_ne hξ2s_ne
  have hsplit : logDeriv (scatteringDet h Q) s =
      logDeriv f1 s + logDeriv f2 s + logDeriv f3 s + logDeriv f4 s := by
    have hdef : scatteringDet h Q = fun z ↦ ((f1 z * f2 z) * f3 z) * f4 z :=
      funext fun z ↦ by simp only [scatteringDet_def, f1, f2, f3, f4]
    rw [hdef,
      logDeriv_fun_mul (f := fun z ↦ (f1 z * f2 z) * f3 z) (g := f4) s
        (mul_ne_zero (mul_ne_zero hf1_ne hf2_ne) hf3_ne) hf4_ne
        ((hf1_d.mul hf2_d).mul hf3_d) hf4_d,
      logDeriv_fun_mul (f := fun z ↦ f1 z * f2 z) (g := f3) s
        (mul_ne_zero hf1_ne hf2_ne) hf3_ne (hf1_d.mul hf2_d) hf3_d,
      logDeriv_fun_mul (f := f1) (g := f2) s hf1_ne hf2_ne hf1_d hf2_d]
  -- Bound 1: `‖logDeriv f1 s‖ = 2 * |log h|`.
  have hb1 : ‖logDeriv f1 s‖ ≤ 2 * |Real.log (h : ℝ)| := by
    have h1 : logDeriv f1 s = -2 * (Real.log (h : ℝ) : ℂ) := by
      have hhC : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
      have heq : f1 = fun z : ℂ ↦ Complex.exp (Complex.log (h : ℂ) * (1 - 2 * z)) :=
        funext fun z ↦ Complex.cpow_def_of_ne_zero hhC (1 - 2 * z)
      rw [heq, logDeriv_apply]
      have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp (Complex.log (h : ℂ) * (1 - 2 * z)))
          (Complex.exp (Complex.log (h : ℂ) * (1 - 2 * s)) *
            (Complex.log (h : ℂ) * (-2))) s := by
        have hlin : HasDerivAt (fun z : ℂ ↦ 1 - 2 * z) (-2) s := by
          simpa using (hasDerivAt_const s (1 : ℂ)).fun_sub ((hasDerivAt_id' s).const_mul (2 : ℂ))
        exact (hlin.const_mul (Complex.log (h : ℂ))).cexp
      rw [hd.deriv, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _),
        ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg h)]
      ring
    rw [h1, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  -- Bound 2: `‖logDeriv f2 s‖ ≤ CE`.
  have hb2 : ‖logDeriv f2 s‖ ≤ CE := by
    have hsum_ld : logDeriv f2 s = ∑ p ∈ Q.primeFactors,
        logDeriv (fun z : ℂ ↦ ((p : ℂ) ^ (1 - z) + 1) / ((p : ℂ) ^ z + 1)) s :=
      logDeriv_fun_prod (fun p hp ↦ (hfac_d p hp).2) (fun p hp ↦ (hfac_d p hp).1)
    rw [hsum_ld]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp ↦ ?_)
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpr.ne_zero
    have hne1 : (p : ℂ) ^ (1 - s) + 1 ≠ 0 :=
      prime_cpow_add_one_ne_zero hpr (by simp [s]; norm_num)
    have hne2 : (p : ℂ) ^ s + 1 ≠ 0 := prime_cpow_add_one_ne_zero hpr (by simp [s])
    have hd1 : HasDerivAt (fun z : ℂ ↦ (p : ℂ) ^ (1 - z) + 1)
        (-(Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (1 - s)) s := by
      have heq : (fun z : ℂ ↦ (p : ℂ) ^ (1 - z) + 1) =
          fun z : ℂ ↦ Complex.exp (Complex.log (p : ℂ) * (1 - z)) + 1 :=
        funext fun z ↦ by rw [Complex.cpow_def_of_ne_zero hpC]
      rw [heq]
      have hlin : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) s := by
        simpa using (hasDerivAt_const s (1 : ℂ)).fun_sub (hasDerivAt_id' s)
      refine ((hlin.const_mul (Complex.log (p : ℂ))).cexp.add_const 1).congr_deriv ?_
      rw [← Complex.cpow_def_of_ne_zero hpC, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hp_pos.le]
      ring
    have hd2 : HasDerivAt (fun z : ℂ ↦ (p : ℂ) ^ z + 1)
        ((Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ s) s := by
      have heq : (fun z : ℂ ↦ (p : ℂ) ^ z + 1) =
          fun z : ℂ ↦ Complex.exp (Complex.log (p : ℂ) * z) + 1 :=
        funext fun z ↦ by rw [Complex.cpow_def_of_ne_zero hpC]
      rw [heq]
      refine (((hasDerivAt_id' s).const_mul (Complex.log (p : ℂ))).cexp.add_const 1).congr_deriv ?_
      rw [← Complex.cpow_def_of_ne_zero hpC, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hp_pos.le]
      ring
    rw [logDeriv_fun_div s hne1 hne2 hd1.differentiableAt hd2.differentiableAt,
      logDeriv_apply, logDeriv_apply, hd1.deriv, hd2.deriv]
    have hnorm_p1 : ‖(p : ℂ) ^ (1 - s)‖ = Real.sqrt (p : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos,
        show (1 - s).re = 1 / 2 by simp [s]; norm_num, Real.sqrt_eq_rpow]
    have hnorm_p2 : ‖(p : ℂ) ^ s‖ = Real.sqrt (p : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos,
        show s.re = 1 / 2 by simp [s], Real.sqrt_eq_rpow]
    have hsq_gt1 : 1 < Real.sqrt (p : ℝ) := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    have hden1 : Real.sqrt (p : ℝ) - 1 ≤ ‖(p : ℂ) ^ (1 - s) + 1‖ := by
      have h := norm_sub_norm_le ((p : ℂ) ^ (1 - s)) (-1)
      simpa [hnorm_p1] using h
    have hden2 : Real.sqrt (p : ℝ) - 1 ≤ ‖(p : ℂ) ^ s + 1‖ := by
      have h := norm_sub_norm_le ((p : ℂ) ^ s) (-1)
      simpa [hnorm_p2] using h
    have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
    have ht1 : ‖-(Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (1 - s) / ((p : ℂ) ^ (1 - s) + 1)‖ ≤
        Real.log (p : ℝ) * (Real.sqrt (p : ℝ) / (Real.sqrt (p : ℝ) - 1)) := by
      rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hlogp_nonneg, hnorm_p1, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by linarith) hden1) hlogp_nonneg
    have ht2 : ‖(Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ s / ((p : ℂ) ^ s + 1)‖ ≤
        Real.log (p : ℝ) * (Real.sqrt (p : ℝ) / (Real.sqrt (p : ℝ) - 1)) := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hlogp_nonneg, hnorm_p2, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by linarith) hden2) hlogp_nonneg
    calc ‖-(Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (1 - s) / ((p : ℂ) ^ (1 - s) + 1) -
            (Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ s / ((p : ℂ) ^ s + 1)‖
        ≤ ‖-(Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ (1 - s) / ((p : ℂ) ^ (1 - s) + 1)‖ +
            ‖(Real.log (p : ℝ) : ℂ) * (p : ℂ) ^ s / ((p : ℂ) ^ s + 1)‖ := norm_sub_le _ _
      _ ≤ 2 * Real.log (p : ℝ) * (Real.sqrt (p : ℝ) / (Real.sqrt (p : ℝ) - 1)) := by linarith
  -- Bound 3: `‖logDeriv f3 s‖ ≤ 2`.
  have hb3 : ‖logDeriv f3 s‖ ≤ 2 := by
    dsimp only [f3]
    rw [logDeriv_fun_div (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ z - 1) s hs0 (sub_ne_zero.mpr hs1)
      differentiableAt_fun_id (differentiableAt_fun_id.sub_const 1)]
    have h1 : logDeriv (fun z : ℂ ↦ z) s = s⁻¹ := by simp [logDeriv_apply]
    have h2 : logDeriv (fun z : ℂ ↦ z - 1) s = (s - 1)⁻¹ := by
      rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
    rw [h1, h2]
    have hsim : |s.im| = t := by simp [s, abs_of_pos (by linarith : 0 < t)]
    have hsim1 : |(s - 1).im| = t := by simp [s, abs_of_pos (by linarith : 0 < t)]
    have hns : 1 ≤ ‖s‖ := by linarith [Complex.abs_im_le_norm s]
    have hns1 : 1 ≤ ‖s - 1‖ := by linarith [Complex.abs_im_le_norm (s - 1)]
    calc ‖s⁻¹ - (s - 1)⁻¹‖ ≤ ‖s⁻¹‖ + ‖(s - 1)⁻¹‖ := norm_sub_le _ _
      _ = ‖s‖⁻¹ + ‖s - 1‖⁻¹ := by rw [norm_inv, norm_inv]
      _ ≤ 1 + 1 := add_le_add (inv_le_one_of_one_le₀ hns) (inv_le_one_of_one_le₀ hns1)
      _ = 2 := by norm_num
  -- Bound 4: `‖logDeriv f4 s‖ ≤ 4 * ((2 ^ 9 * Cz + 1) * (log t)^9 + 13)`.
  have hb4 : ‖logDeriv f4 s‖ ≤ 4 * (2 ^ 9 * Cz + 1) * (Real.log t) ^ 9 + 52 := by
    rw [logDeriv_fun_div s hξ2s1_ne hξ2s_ne hd_ξ1 hd_ξ2]
    have hld1 : logDeriv (fun z : ℂ ↦ TauCeti.LFunctions.zetaEntireCompletion (2 * z - 1)) s =
        2 * logDeriv TauCeti.LFunctions.zetaEntireCompletion (2 * s - 1) := by
      rw [logDeriv_fun_comp (f := TauCeti.LFunctions.zetaEntireCompletion)
        (g := fun z : ℂ ↦ 2 * z - 1)
        (TauCeti.LFunctions.differentiable_zetaEntireCompletion (2 * s - 1))
        ((differentiableAt_fun_id.const_mul (2 : ℂ)).sub_const (1 : ℂ))]
      have hd : deriv (fun z : ℂ ↦ 2 * z - 1) s = 2 := by simp
      rw [hd, mul_comm]
    have hld2 : logDeriv (fun z : ℂ ↦ TauCeti.LFunctions.zetaEntireCompletion (2 * z)) s =
        2 * logDeriv TauCeti.LFunctions.zetaEntireCompletion (2 * s) := by
      rw [logDeriv_fun_comp (f := TauCeti.LFunctions.zetaEntireCompletion)
        (g := fun z : ℂ ↦ 2 * z)
        (TauCeti.LFunctions.differentiable_zetaEntireCompletion (2 * s))
        (differentiableAt_fun_id.const_mul (2 : ℂ))]
      have hd : deriv (fun z : ℂ ↦ 2 * z) s = 2 := by simp
      rw [hd, mul_comm]
    have hsym : logDeriv TauCeti.LFunctions.zetaEntireCompletion (2 * s - 1) =
        -conj (logDeriv TauCeti.LFunctions.zetaEntireCompletion (2 * s)) := by
      rw [h2s1_eq]
      have h1 : logDeriv TauCeti.LFunctions.zetaEntireCompletion (1 - conj (2 * s)) =
          -logDeriv TauCeti.LFunctions.zetaEntireCompletion (conj (2 * s)) := by
        have hcomp : logDeriv (fun z : ℂ ↦ TauCeti.LFunctions.zetaEntireCompletion (1 - z))
            (conj (2 * s)) =
            -logDeriv TauCeti.LFunctions.zetaEntireCompletion (1 - conj (2 * s)) := by
          rw [logDeriv_apply, logDeriv_apply, deriv_comp_const_sub, neg_div]
        have heq : (fun z : ℂ ↦ TauCeti.LFunctions.zetaEntireCompletion (1 - z)) =
            TauCeti.LFunctions.zetaEntireCompletion :=
          funext TauCeti.LFunctions.zetaEntireCompletion_one_sub
        rw [heq] at hcomp; linear_combination hcomp
      rw [h1, logDeriv_conj_of_conj_eq zetaEntireCompletion_conj (2 * s)]
    rw [hld1, hld2, hsym]
    have h4mul : ‖2 * (-conj (logDeriv TauCeti.LFunctions.zetaEntireCompletion (2 * s))) -
        2 * logDeriv TauCeti.LFunctions.zetaEntireCompletion (2 * s)‖ ≤
        4 * ‖logDeriv TauCeti.LFunctions.zetaEntireCompletion (2 * s)‖ := by
      calc ‖2 * (-conj (logDeriv TauCeti.LFunctions.zetaEntireCompletion (2 * s))) -
              2 * logDeriv TauCeti.LFunctions.zetaEntireCompletion (2 * s)‖
          ≤ ‖2 * (-conj (logDeriv TauCeti.LFunctions.zetaEntireCompletion (2 * s)))‖ +
              ‖2 * logDeriv TauCeti.LFunctions.zetaEntireCompletion (2 * s)‖ := norm_sub_le _ _
        _ = 4 * ‖logDeriv TauCeti.LFunctions.zetaEntireCompletion (2 * s)‖ := by
            rw [norm_mul, norm_neg, Complex.norm_conj, norm_mul, Complex.norm_ofNat]; ring
    have hξ_bd : ‖logDeriv TauCeti.LFunctions.zetaEntireCompletion (2 * s)‖ ≤
        (2 ^ 9 * Cz + 1) * (Real.log t) ^ 9 + 13 := by
      rw [logDeriv_zetaEntireCompletion_eq (by rw [h2s_re]) h2s_ne1]
      have hn2s : 1 ≤ ‖2 * s‖ := by
        linarith [Complex.abs_im_le_norm (2 * s),
          show |(2 * s).im| = 2 * t by rw [h2s_im, abs_of_pos (by linarith)]]
      have hn2s1 : 1 ≤ ‖2 * s - 1‖ := by
        linarith [Complex.abs_im_le_norm (2 * s - 1),
          show |(2 * s - 1).im| = 2 * t by
            rw [Complex.sub_im, Complex.one_im, sub_zero, h2s_im, abs_of_pos (by linarith)]]
      have h_inv1 : ‖(2 * s)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hn2s
      have h_inv2 : ‖(2 * s - 1)⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hn2s1
      have h_pi : ‖(Real.log Real.pi : ℂ) / 2‖ ≤ 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
        have hlp0 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
        have hlp2 : Real.log Real.pi ≤ 2 := by
          have : Real.pi ≤ Real.exp 2 := by
            have := Real.exp_one_gt_d9
            have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
            nlinarith [Real.pi_lt_four]
          simpa [Real.log_exp] using Real.log_le_log Real.pi_pos this
        rw [abs_of_nonneg hlp0]; linarith
      have h_dig : ‖Complex.digamma (2 * s / 2) / 2‖ ≤ Real.log t + 10 := by
        have hsimp : 2 * s / 2 = s := by ring
        rw [hsimp, norm_div, Complex.norm_ofNat]
        have hs_re : 0 < s.re := by simp [s]
        have hns : 1 ≤ ‖s‖ := by
          linarith [Complex.abs_im_le_norm s, show |s.im| = t by
            simp [s, abs_of_pos (by linarith : 0 < t)]]
        have hns_le : ‖s‖ ≤ 2 * t := by
          have h1 := Complex.norm_le_abs_re_add_abs_im s
          have hre : |s.re| = 1 / 2 := by simp [s]
          have him : |s.im| = t := by simp [s, abs_of_pos (by linarith : 0 < t)]
          linarith
        have hd := norm_digamma_le_of_re_pos hs_re hns
        have hlog_le : Real.log ‖s‖ ≤ 2 * Real.log t := by
          have h1 : Real.log ‖s‖ ≤ Real.log (t ^ 2) :=
            Real.log_le_log (by linarith) (hns_le.trans (by nlinarith))
          rw [Real.log_pow] at h1; simpa using h1
        linarith
      have h_zeta : ‖logDeriv riemannZeta (2 * s)‖ ≤ 2 ^ 9 * Cz * (Real.log t) ^ 9 := by
        rw [h2s_eq]
        have h2t_ge : 8 ≤ |2 * t| := by rw [abs_of_pos (by linarith)]; linarith
        have h1 := hCz (2 * t) h2t_ge
        rw [abs_of_pos (by linarith : 0 < 2 * t)] at h1
        have hlog2t : Real.log (2 * t) ≤ 2 * Real.log t := by
          have h2 : Real.log (2 * t) ≤ Real.log (t ^ 2) :=
            Real.log_le_log (by positivity) (by nlinarith)
          rw [Real.log_pow] at h2; simpa using h2
        have hpow : (Real.log (2 * t)) ^ 9 ≤ (2 * Real.log t) ^ 9 :=
          pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog2t 9
        have hmul : Cz * (Real.log (2 * t)) ^ 9 ≤ Cz * (2 * Real.log t) ^ 9 :=
          mul_le_mul_of_nonneg_left hpow hCz_pos.le
        calc ‖logDeriv riemannZeta (1 + ((2 * t : ℝ) : ℂ) * I)‖
            ≤ Cz * (2 * Real.log t) ^ 9 := h1.trans hmul
          _ = 2 ^ 9 * Cz * (Real.log t) ^ 9 := by ring
      have hlog_le_pow9 : Real.log t ≤ (Real.log t) ^ 9 := by
        simpa using pow_le_pow_right₀ hlogt_gt1.le (by norm_num : 1 ≤ 9)
      have hnorm_sum : ‖(2 * s)⁻¹ + (2 * s - 1)⁻¹ - (Real.log Real.pi : ℂ) / 2 +
          Complex.digamma (2 * s / 2) / 2 + logDeriv riemannZeta (2 * s)‖ ≤
          ‖(2 * s)⁻¹‖ + ‖(2 * s - 1)⁻¹‖ + ‖(Real.log Real.pi : ℂ) / 2‖ +
            ‖Complex.digamma (2 * s / 2) / 2‖ + ‖logDeriv riemannZeta (2 * s)‖ := by
        have t1 := norm_add_le ((2 * s)⁻¹ + (2 * s - 1)⁻¹ - (Real.log Real.pi : ℂ) / 2 +
          Complex.digamma (2 * s / 2) / 2) (logDeriv riemannZeta (2 * s))
        have t2 := norm_add_le ((2 * s)⁻¹ + (2 * s - 1)⁻¹ - (Real.log Real.pi : ℂ) / 2)
          (Complex.digamma (2 * s / 2) / 2)
        have t3 := norm_sub_le ((2 * s)⁻¹ + (2 * s - 1)⁻¹) ((Real.log Real.pi : ℂ) / 2)
        have t4 := norm_add_le ((2 * s)⁻¹) ((2 * s - 1)⁻¹)
        linarith
      linarith
    linarith
  have hnorm_all : ‖logDeriv (scatteringDet h Q) s‖ ≤
      ‖logDeriv f1 s‖ + ‖logDeriv f2 s‖ + ‖logDeriv f3 s‖ + ‖logDeriv f4 s‖ := by
    rw [hsplit]
    have t1 := norm_add_le (logDeriv f1 s + logDeriv f2 s + logDeriv f3 s) (logDeriv f4 s)
    have t2 := norm_add_le (logDeriv f1 s + logDeriv f2 s) (logDeriv f3 s)
    have t3 := norm_add_le (logDeriv f1 s) (logDeriv f2 s)
    linarith
  have hC_ge : 2 ^ 12 * Cz + 2 * |Real.log (h : ℝ)| + CE + 100 ≤ C := le_max_right _ _
  have habs_h : 0 ≤ |Real.log (h : ℝ)| := abs_nonneg _
  have hcoeff : 4 * (2 ^ 9 * Cz + 1) ≤ C := by linarith
  have hconst : 2 * |Real.log (h : ℝ)| + CE + 2 + 52 ≤ C := by linarith
  have hpow_nonneg : 0 ≤ (Real.log t) ^ 9 := pow_nonneg hlogt_pos.le 9
  nlinarith

/-- On the critical line $s = 1 / 2 + i t$, `selbergCFunction g ell` is purely real and even
in $t$. -/
theorem selbergCFunction_criticalLine_real_even (g : ℕ) (ell : List ℕ) (t : ℝ) :
    (selbergCFunction g ell ((1 / 2 : ℂ) + (t : ℂ) * I)).im = 0 ∧
      selbergCFunction g ell ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I) =
        selbergCFunction g ell ((1 / 2 : ℂ) + (t : ℂ) * I) := by
  have hconj (z : ℂ) : selbergCFunction g ell (conj z) = conj (selbergCFunction g ell z) := by
    rw [selbergCFunction_apply, selbergCFunction_apply]
    have htan : Complex.tan ((Real.pi : ℂ) * (conj z - 1 / 2)) =
        conj (Complex.tan ((Real.pi : ℂ) * (z - 1 / 2))) := by
      have harg : (Real.pi : ℂ) * (conj z - 1 / 2) = conj ((Real.pi : ℂ) * (z - 1 / 2)) := by
        simp [map_sub, map_ofNat]
      rw [harg, Complex.tan_eq_sin_div_cos, Complex.tan_eq_sin_div_cos, map_div₀,
        Complex.sin_conj, Complex.cos_conj]
    have hell : ((ell.map fun m : ℕ ↦ ellipticCKernelTerm m (conj z)).sum) =
        conj ((ell.map fun m : ℕ ↦ ellipticCKernelTerm m z).sum) := by
      rw [map_list_sum, List.map_map]
      congr 1; refine List.map_congr_left fun m _ ↦ ?_
      simp only [Function.comp_apply, ellipticCKernelTerm_def, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg1 : (Real.pi : ℂ) * (2 * (j : ℂ) / (m : ℂ) - 1) * (conj z - 1 / 2) =
          conj ((Real.pi : ℂ) * (2 * (j : ℂ) / (m : ℂ) - 1) * (z - 1 / 2)) := by
        simp [map_sub, map_div₀, map_ofNat]
      have harg2 : (Real.pi : ℂ) * (conj z - 1 / 2) = conj ((Real.pi : ℂ) * (z - 1 / 2)) := by
        simp [map_sub, map_ofNat]
      rw [map_mul, map_div₀, map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
        Complex.conj_natCast, harg1, harg2, Complex.cos_conj, Complex.cos_conj]
    have hdig (w : ℂ) : Complex.digamma (conj w) = conj (Complex.digamma w) := by
      rw [Complex.digamma_def]
      exact logDeriv_conj_of_conj_eq Complex.Gamma_conj w
    have hlog2 : conj (Complex.log 2) = Complex.log 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num),
        Complex.conj_ofReal]
    have h12 : (1 / 2 : ℂ) + conj z = conj (1 / 2 + z) := by simp [map_add, map_ofNat]
    have h32 : (3 / 2 : ℂ) - conj z = conj (3 / 2 - z) := by simp [map_sub, map_div₀, map_ofNat]
    simp only [map_add, map_sub, map_mul, map_div₀, Complex.conj_ofReal, map_ofNat, map_one, hlog2]
    rw [htan, hell, h12, h32, hdig, hdig]
  have heven (z : ℂ) : selbergCFunction g ell (1 - z) = selbergCFunction g ell z := by
    rw [selbergCFunction_apply, selbergCFunction_apply]
    have h1 : (1 - z - 1 / 2) = -(z - 1 / 2) := by ring
    have htan : (1 - z - 1 / 2) * Complex.tan ((Real.pi : ℂ) * (1 - z - 1 / 2)) =
        (z - 1 / 2) * Complex.tan ((Real.pi : ℂ) * (z - 1 / 2)) := by
      rw [h1, mul_neg, Complex.tan_neg]; ring
    have hell : (ell.map fun m : ℕ ↦ ellipticCKernelTerm m (1 - z)).sum =
        (ell.map fun m : ℕ ↦ ellipticCKernelTerm m z).sum := by
      congr 1; refine List.map_congr_left fun m _ ↦ ?_
      simp only [ellipticCKernelTerm_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h1, mul_neg, mul_neg, Complex.cos_neg, Complex.cos_neg]
    have hd1 : (1 / 2 : ℂ) + (1 - z) = 3 / 2 - z := by ring
    have hd2 : (3 / 2 : ℂ) - (1 - z) = 1 / 2 + z := by ring
    rw [mul_assoc, htan, ← mul_assoc, hell, hd1, hd2]; ring
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hneg : (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I = conj s := by apply Complex.ext <;> simp [s]
  have h1s : conj s = 1 - s := by apply Complex.ext <;> simp [s]; norm_num
  have hreal : conj (selbergCFunction g ell s) = selbergCFunction g ell s := by
    rw [← hconj, h1s, heven]
  exact ⟨Complex.conj_eq_iff_im.mp hreal, by rw [hneg, hconj, hreal]⟩

/-- The Selberg trace kernel $\mathcal{C}_{g, \ell}(1 / 2 + i t)$ is continuous on $\mathbb{R}$. -/
theorem continuous_selbergCFunction_criticalLine (g : ℕ) (ell : List ℕ) :
    Continuous (fun t : ℝ ↦ selbergCFunction g ell ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  refine ContinuousAt.comp (g := selbergCFunction g ell)
    (f := fun y : ℝ ↦ (1 / 2 : ℂ) + (y : ℂ) * I)
    (continuousAt_selbergCFunction g ell fun k hk h ↦ ?_) (by fun_prop)
  have hre : (1 : ℝ) = (k : ℝ) := by
    have := congrArg Complex.re h
    simpa [Complex.add_re, Complex.mul_re] using this
  exact hk (by exact_mod_cast hre.symm)

/-- Linear growth asymptotics of $-\mathrm{Re}\,\mathcal{C}_{g, \ell}(1 / 2 + i t)$ for
$t \ge 2$ and any valid hyperbolic one-cusp signature $(g; \ell)$. -/
theorem exists_selbergCFunction_criticalLine_bounds {g : ℕ} {ell : List ℕ}
    (hsig : IsOneCuspSignature g ell) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 2 ≤ t →
      (3 / 4) * oneCuspGaussBonnetVolume g ell * t - C * (Real.log t + 1) ≤
        -(selbergCFunction g ell ((1 / 2 : ℂ) + (t : ℂ) * I)).re ∧
      -(selbergCFunction g ell ((1 / 2 : ℂ) + (t : ℂ) * I)).re ≤
        oneCuspGaussBonnetVolume g ell * t + C * (Real.log t + 1) := by
  let Cell : ℝ := (ell.map fun m : ℕ ↦
    ∑ j ∈ Finset.Ico 1 m, |Real.pi / ((m : ℝ) * Real.sin (Real.pi * (j : ℝ) / (m : ℝ)))|).sum
  have hCell_nonneg : 0 ≤ Cell := List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨m, _, rfl⟩
    exact Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  let C : ℝ := Cell + 40
  have hC_pos : 0 < C := by linarith
  refine ⟨C, hC_pos, fun t ht ↦ ?_⟩
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hsub : s - 1 / 2 = (t : ℂ) * I := by simp [s]
  have hlogt_nonneg : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  -- Main term: `(Vol : ℂ) * (t * I) * tan(π * t * I) = -Vol * t * tanh(π * t)`.
  have hmain_re :
      ((oneCuspGaussBonnetVolume g ell : ℂ) * (s - 1 / 2) *
        Complex.tan ((Real.pi : ℂ) * (s - 1 / 2))).re =
        -(oneCuspGaussBonnetVolume g ell * t * Real.tanh (Real.pi * t)) := by
    rw [hsub, Complex.tan_eq_sin_div_cos]
    have harg : (Real.pi : ℂ) * ((t : ℂ) * I) = ((Real.pi * t : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.sin_mul_I, Complex.cos_mul_I, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh]
    have hprod : (oneCuspGaussBonnetVolume g ell : ℂ) * ((t : ℂ) * I) *
        ((Real.sinh (Real.pi * t) : ℂ) * I / (Real.cosh (Real.pi * t) : ℂ)) =
        ((-(oneCuspGaussBonnetVolume g ell * t * Real.tanh (Real.pi * t)) : ℝ) : ℂ) := by
      rw [Real.tanh_eq_sinh_div_cosh]; push_cast
      have hcosh : (Real.cosh (Real.pi * t) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
      field_simp [hcosh]; ring_nf; rw [Complex.I_sq]; ring
    rw [hprod, Complex.ofReal_re]
  have htanh_ge : (3 / 4 : ℝ) ≤ Real.tanh (Real.pi * t) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp_pos : 0 < Real.exp (Real.pi * t) := Real.exp_pos _
    have hexp_ge : 8 ≤ Real.exp (Real.pi * t) := by
      have hpi2 : 6 ≤ Real.pi * t := by nlinarith [Real.pi_gt_three]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hpow : (2 : ℝ) ^ (3 : ℕ) ≤ Real.exp 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) he1 3
      exact (by norm_num : (8 : ℝ) = 2 ^ (3 : ℕ)) ▸ hpow.trans (Real.exp_le_exp.mpr (by linarith))
    have hinv_le : Real.exp (-(Real.pi * t)) ≤ 1 / 8 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) hexp_ge
    have hden_pos : 0 < (Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t))) / 2 := by positivity
    rw [le_div_iff₀ hden_pos]; linarith
  have htanh_le : Real.tanh (Real.pi * t) ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hden_pos : 0 < (Real.exp (Real.pi * t) + Real.exp (-(Real.pi * t))) / 2 := by positivity
    rw [div_le_one hden_pos]; linarith [Real.exp_pos (-(Real.pi * t))]
  -- Elliptic sum bound: `‖∑ ell_m(1/2 + it)‖ ≤ Cell`.
  have hell_bd : ‖(ell.map fun m : ℕ ↦ ellipticCKernelTerm m s).sum‖ ≤ Cell := by
    have hlist : ∀ (L : List ℕ), (∀ m ∈ L, 2 ≤ m) →
        ‖(L.map fun m : ℕ ↦ ellipticCKernelTerm m s).sum‖ ≤
          (L.map fun m : ℕ ↦
            ∑ j ∈ Finset.Ico 1 m,
              |Real.pi / ((m : ℝ) * Real.sin (Real.pi * (j : ℝ) / (m : ℝ)))|).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons m tl ih =>
        simp only [List.map_cons, List.sum_cons]
        have hm : 2 ≤ m := hL m (List.mem_cons_self ..)
        have htl := ih fun k hk ↦ hL k (List.mem_cons_of_mem _ hk)
        have hterm : ‖ellipticCKernelTerm m s‖ ≤ ∑ j ∈ Finset.Ico 1 m,
            |Real.pi / ((m : ℝ) * Real.sin (Real.pi * (j : ℝ) / (m : ℝ)))| := by
          rw [ellipticCKernelTerm_def]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hjm : j < m := (Finset.mem_Ico.mp hj).2
          have hcoeff : ‖(Real.pi : ℂ) / ((m : ℂ) *
              (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ))‖ =
              |Real.pi / ((m : ℝ) * Real.sin (Real.pi * (j : ℝ) / (m : ℝ)))| := by
            have heq : (Real.pi : ℂ) / ((m : ℂ) * (Real.sin (Real.pi * (j : ℝ) / (m : ℝ)) : ℂ)) =
                ((Real.pi / ((m : ℝ) * Real.sin (Real.pi * (j : ℝ) / (m : ℝ))) : ℝ) : ℂ) := by
              push_cast; rfl
            rw [heq, Complex.norm_real, Real.norm_eq_abs]
          rw [norm_mul, hcoeff, norm_div, hsub]
          have ha1 : (Real.pi : ℂ) * (2 * (j : ℂ) / (m : ℂ) - 1) * ((t : ℂ) * I) =
              (((Real.pi * (2 * (j : ℝ) / (m : ℝ) - 1) * t : ℝ) : ℂ)) * I := by push_cast; ring
          have ha2 : (Real.pi : ℂ) * ((t : ℂ) * I) = ((Real.pi * t : ℝ) : ℂ) * I := by
            push_cast; ring
          rw [ha1, ha2, Complex.cos_mul_I, Complex.cos_mul_I, ← Complex.ofReal_cosh,
            ← Complex.ofReal_cosh, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), abs_of_pos (Real.cosh_pos _)]
          have hratio_le : Real.cosh (Real.pi * (2 * (j : ℝ) / (m : ℝ) - 1) * t) /
              Real.cosh (Real.pi * t) ≤ 1 := by
            rw [div_le_one (Real.cosh_pos _)]
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            have hj_le : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hjm.le
            have habs_fac : |2 * (j : ℝ) / (m : ℝ) - 1| ≤ 1 := by
              rw [abs_le]; constructor
              · have : (0 : ℝ) ≤ 2 * (j : ℝ) / (m : ℝ) := by positivity
                linarith
              · rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]; linarith
            have habs_arg : |Real.pi * (2 * (j : ℝ) / (m : ℝ) - 1) * t| ≤ |Real.pi * t| := by
              have hrew : Real.pi * (2 * (j : ℝ) / (m : ℝ) - 1) * t =
                  (2 * (j : ℝ) / (m : ℝ) - 1) * (Real.pi * t) := by ring
              rw [hrew, abs_mul]
              exact mul_le_of_le_one_left (abs_nonneg _) habs_fac
            rw [← Real.cosh_abs (Real.pi * (2 * (j : ℝ) / (m : ℝ) - 1) * t),
              ← Real.cosh_abs (Real.pi * t), Real.cosh_eq, Real.cosh_eq]
            set x : ℝ := |Real.pi * (2 * (j : ℝ) / (m : ℝ) - 1) * t|
            set y : ℝ := |Real.pi * t|
            have hx0 : 0 ≤ x := abs_nonneg _
            have hxy : x ≤ y := habs_arg
            have hdiff : 0 ≤ (Real.exp (y - x) - 1) * (Real.exp x - Real.exp (-y)) :=
              mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith)))
                (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
            have hexp1 : Real.exp (y - x) * Real.exp x = Real.exp y := by
              rw [← Real.exp_add]; ring_nf
            have hexp2 : Real.exp (y - x) * Real.exp (-y) = Real.exp (-x) := by
              rw [← Real.exp_add]; ring_nf
            linarith [show (Real.exp (y - x) - 1) * (Real.exp x - Real.exp (-y)) =
              (Real.exp y + Real.exp (-y)) - (Real.exp x + Real.exp (-x)) by
                linarith [hexp1, hexp2,
                  show (Real.exp (y - x) - 1) * (Real.exp x - Real.exp (-y)) =
                    Real.exp (y - x) * Real.exp x - Real.exp (y - x) * Real.exp (-y) -
                      Real.exp x + Real.exp (-y) by ring]]
          exact mul_le_of_le_one_right (abs_nonneg _) hratio_le
        exact (norm_add_le _ _).trans (add_le_add hterm htl)
    exact hlist ell (fun m hm ↦ hsig.two_le_ellipticOrder hm)
  -- Parabolic terms: `‖2 * log 2 + ψ(1 + it) + ψ(1 - it)‖ ≤ 40 * (log t + 1)`.
  have hpar_bd : ‖2 * Complex.log 2 + Complex.digamma (1 / 2 + s) +
      Complex.digamma (3 / 2 - s)‖ ≤ 40 * (Real.log t + 1) := by
    have hlog2 : ‖2 * Complex.log 2‖ ≤ 2 := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num),
        norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Real.log_nonneg (by norm_num))]
      linarith [Real.log_two_lt_d9]
    have hdig_bd (w : ℂ) (hre : w.re = 1) (him : |w.im| = t) :
        ‖Complex.digamma w‖ ≤ 2 * Real.log t + 10 := by
      have hw_re : 0 < w.re := by linarith
      have hwn : 1 ≤ ‖w‖ := by linarith [Complex.abs_im_le_norm w]
      have hwn_le : ‖w‖ ≤ t ^ 2 := by
        have h1 := Complex.norm_le_abs_re_add_abs_im w
        rw [hre, abs_of_pos zero_lt_one, him] at h1; nlinarith
      have hlog_le : Real.log ‖w‖ ≤ 2 * Real.log t := by
        have h1 := Real.log_le_log (by linarith) hwn_le
        rw [Real.log_pow] at h1; simpa using h1
      linarith [norm_digamma_le_of_re_pos hw_re hwn]
    have hd1 := hdig_bd (1 / 2 + s) (by simp [s]; norm_num)
      (by simp [s, abs_of_pos (by linarith : 0 < t)])
    have hd2 := hdig_bd (3 / 2 - s) (by simp [s]; norm_num)
      (by simp [s, abs_of_pos (by linarith : 0 < t)])
    have htri : ‖2 * Complex.log 2 + Complex.digamma (1 / 2 + s) + Complex.digamma (3 / 2 - s)‖ ≤
        ‖2 * Complex.log 2‖ + ‖Complex.digamma (1 / 2 + s)‖ + ‖Complex.digamma (3 / 2 - s)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have hvol_pos : 0 < oneCuspGaussBonnetVolume g ell := hsig.vol_pos
  have hre_split : (selbergCFunction g ell s).re =
      -(oneCuspGaussBonnetVolume g ell * t * Real.tanh (Real.pi * t)) -
        ((ell.map fun m : ℕ ↦ ellipticCKernelTerm m s).sum).re +
        (2 * Complex.log 2 + Complex.digamma (1 / 2 + s) + Complex.digamma (3 / 2 - s)).re := by
    rw [selbergCFunction_apply]
    simp only [add_re, sub_re]
    rw [hmain_re]; ring
  have hell_re : |((ell.map fun m : ℕ ↦ ellipticCKernelTerm m s).sum).re| ≤ Cell :=
    (Complex.abs_re_le_norm _).trans hell_bd
  have hpar_re : |(2 * Complex.log 2 + Complex.digamma (1 / 2 + s) +
      Complex.digamma (3 / 2 - s)).re| ≤ 40 * (Real.log t + 1) :=
    (Complex.abs_re_le_norm _).trans hpar_bd
  have hC_ge : Cell + 40 * (Real.log t + 1) ≤ C * (Real.log t + 1) := by
    dsimp [C]; nlinarith
  have hlo : (3 / 4) * oneCuspGaussBonnetVolume g ell * t ≤
      oneCuspGaussBonnetVolume g ell * t * Real.tanh (Real.pi * t) := by
    have := mul_le_mul_of_nonneg_left htanh_ge (mul_pos hvol_pos (by linarith : 0 < t)).le
    linarith
  have hhi : oneCuspGaussBonnetVolume g ell * t * Real.tanh (Real.pi * t) ≤
      oneCuspGaussBonnetVolume g ell * t := by
    have := mul_le_mul_of_nonneg_left htanh_le (mul_pos hvol_pos (by linarith : 0 < t)).le
    linarith
  constructor
  · linarith [(abs_le.mp hell_re).1, (abs_le.mp hpar_re).2]
  · linarith [(abs_le.mp hell_re).2, (abs_le.mp hpar_re).1]

end CriticalLineAsymptotics

section ScatteringMainTerm

open Asymptotics Complex ComplexConjugate Filter MeasureTheory Set
open scoped Interval Real Topology

/-- The real main spectral counting term
$F_{h, Q, \ell}(T) = -\frac{1}{2} + \frac{1}{2\pi} \int_0^T
\bigl(\mathrm{Re}\,\frac{\varphi'_{h, Q}}{\varphi_{h, Q}}(1/2 + i t) -
\mathrm{Re}\,\mathcal{C}_{0, \ell}(1/2 + i t)\bigr)\,dt$. -/
noncomputable def scatteringMainTerm (h Q : ℕ) (ell : List ℕ) (T : ℝ) : ℝ :=
  -1 / 2 + (1 / (2 * Real.pi)) * ∫ t : ℝ in (0 : ℝ)..T,
    ((logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + (t : ℂ) * I)).re -
      (selbergCFunction 0 ell ((1 / 2 : ℂ) + (t : ℂ) * I)).re)

/-- Defining formula for `AutomorphicForm.scatteringMainTerm`. -/
lemma scatteringMainTerm_def (h Q : ℕ) (ell : List ℕ) (T : ℝ) :
    scatteringMainTerm h Q ell T =
      -1 / 2 + (1 / (2 * Real.pi)) * ∫ t : ℝ in (0 : ℝ)..T,
        ((logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + (t : ℂ) * I)).re -
          (selbergCFunction 0 ell ((1 / 2 : ℂ) + (t : ℂ) * I)).re) := rfl

/-- Continuity of `t ↦ logDeriv (scatteringDet h Q) (1 / 2 + i t)` on $\mathbb{R}$. -/
theorem continuous_logDeriv_scatteringDet_criticalLine {h Q : ℕ} (hh : 0 < h) :
    Continuous (fun t : ℝ ↦ logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  have hφ := isEisensteinScatteringDet_scatteringDet (Q := Q) hh
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  have hAnLog : AnalyticAt ℂ (logDeriv (scatteringDet h Q)) ((1 / 2 : ℂ) + (t : ℂ) * I) := by
    rw [show logDeriv (scatteringDet h Q) = fun z ↦ deriv (scatteringDet h Q) z /
        scatteringDet h Q z from funext fun _ ↦ logDeriv_apply _ _]
    exact (hφ.criticalLine t).1.deriv.div (hφ.criticalLine t).1 (hφ.criticalLine_ne_zero t)
  exact ContinuousAt.comp (g := logDeriv (scatteringDet h Q))
    (f := fun x : ℝ ↦ (1 / 2 : ℂ) + (x : ℂ) * I) hAnLog.continuousAt (by fun_prop)

/-- The integrand of `scatteringMainTerm` is continuous on $\mathbb{R}$. -/
private lemma continuous_scatteringMainTerm_integrand {h Q : ℕ} (hh : 0 < h) (ell : List ℕ) :
    Continuous (fun t : ℝ ↦
      (logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + (t : ℂ) * I)).re -
        (selbergCFunction 0 ell ((1 / 2 : ℂ) + (t : ℂ) * I)).re) :=
  (Complex.continuous_re.comp (continuous_logDeriv_scatteringDet_criticalLine hh)).sub
    (Complex.continuous_re.comp (continuous_selbergCFunction_criticalLine 0 ell))

/-- Exact derivative of `scatteringMainTerm h Q ell` at every $T \in \mathbb{R}$. -/
theorem hasDerivAt_scatteringMainTerm {h Q : ℕ} (hh : 0 < h) (ell : List ℕ) (T : ℝ) :
    HasDerivAt (scatteringMainTerm h Q ell)
      ((1 / (2 * Real.pi)) *
        ((logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + (T : ℂ) * I)).re -
          (selbergCFunction 0 ell ((1 / 2 : ℂ) + (T : ℂ) * I)).re)) T := by
  have hcont := continuous_scatteringMainTerm_integrand (Q := Q) hh ell
  have hftc := intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 T)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 T)) hcont.continuousAt
  have h1 := (hftc.const_mul (1 / (2 * Real.pi))).const_add (-1 / 2 : ℝ)
  have heq : scatteringMainTerm h Q ell = fun x : ℝ ↦
      -1 / 2 + (1 / (2 * Real.pi)) * ∫ t : ℝ in (0 : ℝ)..x,
        ((logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + (t : ℂ) * I)).re -
          (selbergCFunction 0 ell ((1 / 2 : ℂ) + (t : ℂ) * I)).re) :=
    funext (scatteringMainTerm_def h Q ell)
  rw [heq]
  exact h1

/-- Continuity of `scatteringMainTerm h Q ell` on $\mathbb{R}$. -/
theorem continuous_scatteringMainTerm {h Q : ℕ} (hh : 0 < h) (ell : List ℕ) :
    Continuous (scatteringMainTerm h Q ell) :=
  continuous_iff_continuousAt.mpr fun T ↦ (hasDerivAt_scatteringMainTerm hh ell T).continuousAt

/-- For a continuous real-valued even complex function $f : \mathbb{R} \to \mathbb{C}$,
$\int_{-T}^T f(t)\,dt = 2 \int_0^T \mathrm{Re}(f(t))\,dt$. -/
private lemma symm_integral_of_real_even {f : ℝ → ℂ} (hf : Continuous f)
    (hreal : ∀ t : ℝ, (f t).im = 0) (heven : ∀ t : ℝ, f (-t) = f t) (T : ℝ) :
    ∫ t : ℝ in (-T)..T, f t = 2 * ((∫ t : ℝ in (0 : ℝ)..T, (f t).re : ℝ) : ℂ) := by
  have hreal_eq : f = fun t : ℝ ↦ ((f t).re : ℂ) :=
    funext fun t ↦ (Complex.ext rfl (by simp [hreal t]))
  have hsplit : ∫ t : ℝ in (-T)..T, f t =
      (∫ t : ℝ in (-T)..(0 : ℝ), f t) + ∫ t : ℝ in (0 : ℝ)..T, f t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable (-T) 0) (hf.intervalIntegrable 0 T)).symm
  have hneg : ∫ t : ℝ in (-T)..(0 : ℝ), f t = ∫ t : ℝ in (0 : ℝ)..T, f t := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := T) f
    simp only [neg_zero] at hcomp
    rw [intervalIntegral.integral_congr fun t _ ↦ heven t] at hcomp
    exact hcomp.symm
  rw [hsplit, hneg, ← two_mul]
  congr 1
  nth_rw 1 [hreal_eq]
  rw [intervalIntegral.integral_ofReal]

/-- Casting `scatteringMainTerm h Q ell T` to $\mathbb{C}$ recovers the symmetric critical-line
contour difference appearing in Hejhal's spectral formula. -/
theorem scatteringMainTerm_eq_symm_integral {h Q : ℕ} (hh : 0 < h) (ell : List ℕ) (T : ℝ) :
    (scatteringMainTerm h Q ell T : ℂ) =
      -1 / 2 + (1 / (4 * (Real.pi : ℂ))) *
          (∫ t : ℝ in (-T)..T, logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + (t : ℂ) * I)) -
        (1 / (4 * (Real.pi : ℂ))) *
          (∫ t : ℝ in (-T)..T, selbergCFunction 0 ell ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
  have hcont1 := continuous_logDeriv_scatteringDet_criticalLine (Q := Q) hh
  have hcont2 := continuous_selbergCFunction_criticalLine 0 ell
  have hs1 := symm_integral_of_real_even hcont1
    (fun t ↦ (logDeriv_scatteringDet_criticalLine_real_even hh t).1)
    (fun t ↦ (logDeriv_scatteringDet_criticalLine_real_even hh t).2) T
  have hs2 := symm_integral_of_real_even hcont2
    (fun t ↦ (selbergCFunction_criticalLine_real_even 0 ell t).1)
    (fun t ↦ (selbergCFunction_criticalLine_real_even 0 ell t).2) T
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ (logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + (t : ℂ) * I)).re) volume 0 T :=
    (Complex.continuous_re.comp hcont1).intervalIntegrable 0 T
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ (selbergCFunction 0 ell ((1 / 2 : ℂ) + (t : ℂ) * I)).re) volume 0 T :=
    (Complex.continuous_re.comp hcont2).intervalIntegrable 0 T
  rw [scatteringMainTerm_def, intervalIntegral.integral_sub hi1 hi2, hs1, hs2]
  set I1 : ℝ := ∫ t : ℝ in (0 : ℝ)..T,
    (logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + (t : ℂ) * I)).re
  set I2 : ℝ := ∫ t : ℝ in (0 : ℝ)..T,
    (selbergCFunction 0 ell ((1 / 2 : ℂ) + (t : ℂ) * I)).re
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]; ring

/-- For large $T \ge T_0 \ge 4$, the derivative of `scatteringMainTerm h Q ell` satisfies the
two-sided linear Weyl bounds
$\frac{\mathrm{Vol}}{4\pi} t \le F'(t) \le \frac{3\mathrm{Vol}}{4\pi} t$. -/
theorem exists_scatteringMainTerm_deriv_bounds {h Q : ℕ} (hh : 0 < h) {ell : List ℕ}
    (hsig : IsOneCuspSignature 0 ell) :
    ∃ T₀ : ℝ, 4 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      (oneCuspGaussBonnetVolume 0 ell / (4 * Real.pi)) * t ≤
        deriv (scatteringMainTerm h Q ell) t ∧
      deriv (scatteringMainTerm h Q ell) t ≤
        (3 * oneCuspGaussBonnetVolume 0 ell / (4 * Real.pi)) * t := by
  obtain ⟨Cφ, hCφ_pos, hCφ⟩ := exists_norm_logDeriv_scatteringDet_criticalLine_le (Q := Q) hh
  obtain ⟨CC, hCC_pos, hCC⟩ := exists_selbergCFunction_criticalLine_bounds hsig
  let V : ℝ := oneCuspGaussBonnetVolume 0 ell
  have hV_pos : 0 < V := hsig.vol_pos
  have hlo1 : (fun t : ℝ ↦ (Real.log t) ^ 9) =o[atTop] id := Real.isLittleO_pow_log_id_atTop
  have hlo2 : (fun t : ℝ ↦ Real.log t) =o[atTop] id := Real.isLittleO_log_id_atTop
  have hev1 : ∀ᶠ t : ℝ in atTop, Cφ * (Real.log t) ^ 9 ≤ (V / 16) * t := by
    have h := hlo1.bound (show (0 : ℝ) < V / (16 * Cφ) by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with t ht ht1
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.log_nonneg ht1) 9), id,
      Real.norm_eq_abs, abs_of_pos (by linarith)] at ht
    have hmul := mul_le_mul_of_nonneg_left ht hCφ_pos.le
    have hsimp : Cφ * (V / (16 * Cφ) * t) = (V / 16) * t := by
      field_simp [hCφ_pos.ne']
    linarith
  have hev2 : ∀ᶠ t : ℝ in atTop, CC * Real.log t ≤ (V / 16) * t := by
    have h := hlo2.bound (show (0 : ℝ) < V / (16 * CC) by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with t ht ht1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg ht1), id,
      Real.norm_eq_abs, abs_of_pos (by linarith)] at ht
    have hmul := mul_le_mul_of_nonneg_left ht hCC_pos.le
    have hsimp : CC * (V / (16 * CC) * t) = (V / 16) * t := by
      field_simp [hCC_pos.ne']
    linarith
  have hev3 : ∀ᶠ t : ℝ in atTop, Cφ + CC ≤ (V / 8) * t := by
    filter_upwards [eventually_ge_atTop ((8 * (Cφ + CC)) / V)] with t ht
    have hmul := mul_le_mul_of_nonneg_left ht hV_pos.le
    have hsimp : V * (8 * (Cφ + CC) / V) = 8 * (Cφ + CC) := by field_simp [hV_pos.ne']
    linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hev1.and (hev2.and hev3))
  refine ⟨max 4 M, le_max_left _ _, fun t ht ↦ ?_⟩
  have ht4 : 4 ≤ t := (le_max_left 4 M).trans ht
  have htM : M ≤ t := (le_max_right 4 M).trans ht
  obtain ⟨h1, h2, h3⟩ := hM t htM
  have hφ_re : |(logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + (t : ℂ) * I)).re| ≤
      Cφ * (Real.log t) ^ 9 + Cφ :=
    (Complex.abs_re_le_norm _).trans (hCφ t ht4)
  obtain ⟨hC_lo, hC_hi⟩ := hCC t (by linarith)
  have herr : Cφ * (Real.log t) ^ 9 + Cφ + CC * (Real.log t + 1) ≤ (V / 4) * t := by linarith
  have hderiv_eq : deriv (scatteringMainTerm h Q ell) t =
      (1 / (2 * Real.pi)) *
        ((logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + (t : ℂ) * I)).re -
          (selbergCFunction 0 ell ((1 / 2 : ℂ) + (t : ℂ) * I)).re) :=
    (hasDerivAt_scatteringMainTerm hh ell t).deriv
  rw [hderiv_eq]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hlo_inner : (1 / 2) * V * t ≤
      (logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + (t : ℂ) * I)).re -
        (selbergCFunction 0 ell ((1 / 2 : ℂ) + (t : ℂ) * I)).re := by
    linarith [(abs_le.mp hφ_re).1]
  have hhi_inner : (logDeriv (scatteringDet h Q) ((1 / 2 : ℂ) + (t : ℂ) * I)).re -
      (selbergCFunction 0 ell ((1 / 2 : ℂ) + (t : ℂ) * I)).re ≤ (3 / 2) * V * t := by
    linarith [(abs_le.mp hφ_re).2]
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hlo_inner (one_div_nonneg.mpr h2pi_pos.le)
    have hsimp : (1 / (2 * Real.pi)) * ((1 / 2) * V * t) =
        (oneCuspGaussBonnetVolume 0 ell / (4 * Real.pi)) * t := by dsimp [V]; ring
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hhi_inner (one_div_nonneg.mpr h2pi_pos.le)
    have hsimp : (1 / (2 * Real.pi)) * ((3 / 2) * V * t) =
        (3 * oneCuspGaussBonnetVolume 0 ell / (4 * Real.pi)) * t := by dsimp [V]; ring
    linarith

end ScatteringMainTerm

end AutomorphicForm

