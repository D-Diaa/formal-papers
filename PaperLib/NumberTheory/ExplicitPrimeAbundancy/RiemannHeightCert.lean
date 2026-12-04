module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.TopLineVerify
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroTableA
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroTableB
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroCountBound
import TauCeti.Analysis.Contour.Argument.Rectangle.Basic
import TauCeti.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.HardyZ

/-!
# Verification of the Riemann Hypothesis up to $T = 4005/2 = 2002.5$

This module combines the 1,519 kernel-certified critical-line sign changes of Hardy's $Z$-function
(`ZeroTableA` and `ZeroTableB`) with an exact argument-principle upper bound on the rectangle
$[-1, 2] \times [-T, T]$ at $T = 4005/2$ (`TopLineVerify`) to prove:
1. `zetaZeroCountPos_top`: `zetaZeroCountPos (4005 / 2) = 1519`.
2. `riemannHypothesis_up_to_top`: every nontrivial zero $\rho$ of $\zeta$ with
   $|\mathrm{Im}\,\rho| \le 4005/2$ lies on the critical line $\mathrm{Re}\,\rho = 1/2$.
3. `abs_im_gt_of_zetaZeroSupport`: every nontrivial zero $\rho$ of $\zeta$ satisfies
   $27/2 < |\mathrm{Im}\,\rho|$.
-/

@[expose] public section

open Real Complex
open scoped ComplexConjugate

namespace Nat.ExplicitPrimeAbundancy

private noncomputable abbrev ξ : ℂ → ℂ := TauCeti.LFunctions.zetaEntireCompletion

private lemma xi_eq_mul_gammaR_zeta {s : ℂ} (hre : 0 < s.re) (hs1 : s ≠ 1) :
    ξ s = s * (s - 1) * Complex.Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hG : Complex.Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre
  rw [ξ, TauCeti.LFunctions.zetaEntireCompletion_eq_mul hs0 hs1, riemannZeta_def_of_ne_zero hs0]
  field_simp [hG]

private lemma xi_ne_zero_topLine {σ : ℝ} (hσ : σ ∈ Set.Icc (1 / 2 : ℝ) 2) :
    ξ ((σ : ℂ) + ((4005 / 2 : ℝ) : ℂ) * I) ≠ 0 := by
  set s : ℂ := (σ : ℂ) + ((4005 / 2 : ℝ) : ℂ) * I
  have hre : 0 < s.re := by simp [s]; linarith [hσ.1]
  have hs0 : s ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hs1 : s ≠ 1 := by
    intro h
    have : s.im = 0 := by rw [h]; simp
    simp [s] at this
  have hG : Complex.Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre
  have hZ : riemannZeta s ≠ 0 := by
    intro h
    have hpos := re_riemannZeta_topLine_pos σ hσ
    rw [h] at hpos
    simp at hpos
  rw [xi_eq_mul_gammaR_zeta hre hs1]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hG) hZ

private lemma xi_ne_zero_topLine_full {σ : ℝ} (hσ : σ ∈ Set.Icc (-1 : ℝ) 2) :
    ξ ((σ : ℂ) + ((4005 / 2 : ℝ) : ℂ) * I) ≠ 0 := by
  by_cases hhalf : (1 / 2 : ℝ) ≤ σ
  · exact xi_ne_zero_topLine ⟨hhalf, hσ.2⟩
  · push Not at hhalf
    have hsym : ξ ((σ : ℂ) + ((4005 / 2 : ℝ) : ℂ) * I) =
        conj (ξ (((1 - σ : ℝ) : ℂ) + ((4005 / 2 : ℝ) : ℂ) * I)) := by
      rw [ξ, ← zetaEntireCompletion_conj, ← TauCeti.LFunctions.zetaEntireCompletion_one_sub]
      congr 1
      apply Complex.ext
      · simp [map_ofNat]
      · simp [map_ofNat]
    rw [hsym, ne_eq, map_eq_zero]
    exact xi_ne_zero_topLine ⟨by linarith, by linarith [hσ.1]⟩

private lemma mem_rect_top_iff (s : ℂ) :
    s ∈ Complex.Rectangle ((-1 : ℂ) - ((4005 / 2 : ℝ) : ℂ) * I)
      ((2 : ℂ) + ((4005 / 2 : ℝ) : ℂ) * I) ↔
      (-1 : ℝ) ≤ s.re ∧ s.re ≤ 2 ∧ -(4005 / 2 : ℝ) ≤ s.im ∧ s.im ≤ 4005 / 2 := by
  have hre : ((-1 : ℂ) - ((4005 / 2 : ℝ) : ℂ) * I).re = -1 := by simp
  have hre2 : ((2 : ℂ) + ((4005 / 2 : ℝ) : ℂ) * I).re = 2 := by simp
  have him : ((-1 : ℂ) - ((4005 / 2 : ℝ) : ℂ) * I).im = -(4005 / 2 : ℝ) := by simp
  have him2 : ((2 : ℂ) + ((4005 / 2 : ℝ) : ℂ) * I).im = 4005 / 2 := by simp
  change s.re ∈ Set.uIcc _ _ ∧ s.im ∈ Set.uIcc _ _ ↔ _
  rw [hre, hre2, him, him2, Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
  exact ⟨fun h ↦ ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩, fun h ↦ ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩⟩

private lemma mem_frontier_rect_top_iff (s : ℂ) :
    s ∈ frontier (Complex.Rectangle ((-1 : ℂ) - ((4005 / 2 : ℝ) : ℂ) * I)
      ((2 : ℂ) + ((4005 / 2 : ℝ) : ℂ) * I)) ↔
      ((-1 : ℝ) ≤ s.re ∧ s.re ≤ 2 ∧ (s.im = -(4005 / 2 : ℝ) ∨ s.im = 4005 / 2)) ∨
      ((s.re = -1 ∨ s.re = 2) ∧ -(4005 / 2 : ℝ) ≤ s.im ∧ s.im ≤ 4005 / 2) := by
  rw [Complex.frontier_rectangle]
  have hre : ((-1 : ℂ) - ((4005 / 2 : ℝ) : ℂ) * I).re = -1 := by simp
  have hre2 : ((2 : ℂ) + ((4005 / 2 : ℝ) : ℂ) * I).re = 2 := by simp
  have him : ((-1 : ℂ) - ((4005 / 2 : ℝ) : ℂ) * I).im = -(4005 / 2 : ℝ) := by simp
  have him2 : ((2 : ℂ) + ((4005 / 2 : ℝ) : ℂ) * I).im = 4005 / 2 := by simp
  change (s.re ∈ Set.uIcc _ _ ∧ s.im ∈ ({_, _} : Set ℝ)) ∨
    (s.re ∈ ({_, _} : Set ℝ) ∧ s.im ∈ Set.uIcc _ _) ↔ _
  rw [hre, hre2, him, him2, Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
  simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff, and_assoc]

private lemma xi_ne_zero_frontier :
    ∀ s ∈ frontier (Complex.Rectangle ((-1 : ℂ) - ((4005 / 2 : ℝ) : ℂ) * I)
      ((2 : ℂ) + ((4005 / 2 : ℝ) : ℂ) * I)), ξ s ≠ 0 := by
  intro s hs
  rw [mem_frontier_rect_top_iff] at hs
  rcases hs with ⟨hre_lo, hre_hi, him | him⟩ | ⟨hre | hre, _, _⟩
  · have hseq : s = conj ((s.re : ℂ) + ((4005 / 2 : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp [him, map_ofNat]
    rw [hseq, ξ, zetaEntireCompletion_conj, ne_eq, map_eq_zero]
    exact xi_ne_zero_topLine_full ⟨hre_lo, hre_hi⟩
  · have hseq : s = (s.re : ℂ) + ((4005 / 2 : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [him]
    rw [hseq]
    exact xi_ne_zero_topLine_full ⟨hre_lo, hre_hi⟩
  · exact zetaEntireCompletion_ne_zero_of_re_le_zero (by linarith)
  · exact zetaEntireCompletion_ne_zero_of_one_le_re (by linarith)

/-! ### Logarithmic derivative symmetries and local antiderivative of $\xi$ -/

private lemma logDeriv_xi_one_sub (s : ℂ) : logDeriv ξ (1 - s) = -logDeriv ξ s := by
  have h1 : HasDerivAt (ξ ∘ fun z : ℂ ↦ 1 - z) (-(deriv ξ (1 - s))) s := by
    have hd := (TauCeti.LFunctions.differentiable_zetaEntireCompletion (1 - s)).hasDerivAt
    have hc : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) s := (hasDerivAt_id s).const_sub (1 : ℂ)
    have hcomp := hd.comp s hc
    rwa [mul_neg_one] at hcomp
  have h2 : (ξ ∘ fun z : ℂ ↦ 1 - z) = ξ := funext TauCeti.LFunctions.zetaEntireCompletion_one_sub
  rw [h2] at h1
  have hd_eq : deriv ξ s = -deriv ξ (1 - s) := h1.deriv
  simp only [logDeriv_apply, ξ, TauCeti.LFunctions.zetaEntireCompletion_one_sub]
  rw [show deriv TauCeti.LFunctions.zetaEntireCompletion (1 - s) =
      -deriv TauCeti.LFunctions.zetaEntireCompletion s by rw [← ξ, hd_eq, neg_neg], neg_div]

private lemma logDeriv_xi_conj (s : ℂ) : logDeriv ξ (conj s) = conj (logDeriv ξ s) := by
  have h1 : HasDerivAt (fun z : ℂ ↦ conj (ξ (conj z))) (conj (deriv ξ (conj s))) s := by
    have hd := (TauCeti.LFunctions.differentiable_zetaEntireCompletion (conj s)).hasDerivAt
    have hcc := hd.conj_conj
    rw [conj_conj] at hcc
    exact hcc
  have h2 : (fun z : ℂ ↦ conj (ξ (conj z))) = ξ := by
    funext z
    rw [ξ, zetaEntireCompletion_conj, conj_conj]
  rw [h2] at h1
  have hd_eq : deriv ξ s = conj (deriv ξ (conj s)) := h1.deriv
  have hd_conj : deriv ξ (conj s) = conj (deriv ξ s) := by
    rw [hd_eq, conj_conj]
  rw [logDeriv_apply, logDeriv_apply, hd_conj, map_div₀]
  congr 1
  exact zetaEntireCompletion_conj s

private noncomputable def logXiTop (s : ℂ) : ℂ :=
  Complex.log s + Complex.log (s - 1) + TauCeti.logGamma (s / 2) -
    (s / 2) * (Real.log Real.pi : ℂ) + Complex.log (riemannZeta s)

private lemma exp_logXiTop_eq {s : ℂ} (hre : 0 < s.re) (hs1 : s ≠ 1)
    (hs_slit : s ∈ Complex.slitPlane) (hs1_slit : s - 1 ∈ Complex.slitPlane)
    (hz_slit : riemannZeta s ∈ Complex.slitPlane) :
    Complex.exp (logXiTop s) = ξ s := by
  have hs0 : s ≠ 0 := Complex.slitPlane_ne_zero hs_slit
  have hs10 : s - 1 ≠ 0 := Complex.slitPlane_ne_zero hs1_slit
  have hz0 : riemannZeta s ≠ 0 := Complex.slitPlane_ne_zero hz_slit
  have hhalf_slit : s / 2 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  rw [logXiTop, Complex.exp_add, Complex.exp_sub, Complex.exp_add, Complex.exp_add,
    Complex.exp_log hs0, Complex.exp_log hs10, TauCeti.exp_logGamma hhalf_slit,
    Complex.exp_log hz0, xi_eq_mul_gammaR_zeta hre hs1, Complex.Gammaℝ_def]
  have hpi : (Real.pi : ℂ) ^ (-s / 2) = (Complex.exp ((s / 2) * (Real.log Real.pi : ℂ)))⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
      ← Complex.ofReal_log Real.pi_pos.le, ← Complex.exp_neg]
    congr 1; ring
  rw [hpi]
  ring

private lemma hasDerivAt_logXiTop {s : ℂ} (hre : 0 < s.re) (hs1 : s ≠ 1)
    (hs1_slit : s - 1 ∈ Complex.slitPlane) (hz_pos : 0 < (riemannZeta s).re) :
    HasDerivAt logXiTop (logDeriv ξ s) s := by
  have hs_slit : s ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  have hz_slit : riemannZeta s ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz_pos)
  have hhalf_slit : s / 2 ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hzeta_diff : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hdiff : DifferentiableAt ℂ logXiTop s := by
    have h1 : DifferentiableAt ℂ Complex.log s := (Complex.hasDerivAt_log hs_slit).differentiableAt
    have h2 : DifferentiableAt ℂ (fun w ↦ Complex.log (w - 1)) s :=
      (Complex.hasDerivAt_log hs1_slit).differentiableAt.comp s
        (differentiableAt_id.sub (differentiableAt_const _))
    have h3 : DifferentiableAt ℂ (fun w ↦ TauCeti.logGamma (w / 2)) s :=
      (TauCeti.differentiableOn_logGamma.differentiableAt
        (Complex.isOpen_slitPlane.mem_nhds hhalf_slit)).comp s
        (differentiableAt_id.div_const _)
    have h4 : DifferentiableAt ℂ (fun w ↦ (w / 2) * (Real.log Real.pi : ℂ)) s :=
      (differentiableAt_id.div_const _).mul (differentiableAt_const _)
    have h5 : DifferentiableAt ℂ (fun w ↦ Complex.log (riemannZeta w)) s :=
      (Complex.hasDerivAt_log hz_slit).differentiableAt.comp s hzeta_diff
    exact (((h1.add h2).add h3).sub h4).add h5
  have hev : (fun w ↦ Complex.exp (logXiTop w)) =ᶠ[nhds s] ξ := by
    have h_re : ∀ᶠ w in nhds s, 0 < w.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre
    have h_ne1 : ∀ᶠ w in nhds s, w ≠ 1 :=
      (isOpen_ne (x := (1 : ℂ))).mem_nhds hs1
    have h_s1 : ∀ᶠ w in nhds s, w - 1 ∈ Complex.slitPlane :=
      (Complex.isOpen_slitPlane.preimage (continuous_id.sub continuous_const)).mem_nhds hs1_slit
    have h_z : ∀ᶠ w in nhds s, riemannZeta w ∈ Complex.slitPlane :=
      hzeta_diff.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hz_slit)
    filter_upwards [h_re, h_ne1, h_s1, h_z] with w hw_re hw1 hw1_s hwz_s
    exact exp_logXiTop_eq hw_re hw1 (Complex.mem_slitPlane_iff.mpr (Or.inl hw_re)) hw1_s hwz_s
  have hcomp : HasDerivAt (fun w ↦ Complex.exp (logXiTop w))
      (Complex.exp (logXiTop s) * deriv logXiTop s) s :=
    (Complex.hasDerivAt_exp (logXiTop s)).comp s hdiff.hasDerivAt
  have hxi_deriv : HasDerivAt ξ (Complex.exp (logXiTop s) * deriv logXiTop s) s :=
    hcomp.congr_of_eventuallyEq hev.symm
  have hxi_eq : Complex.exp (logXiTop s) = ξ s :=
    exp_logXiTop_eq hre hs1 hs_slit hs1_slit hz_slit
  have hxi_ne : ξ s ≠ 0 := by
    rw [← hxi_eq]; exact Complex.exp_ne_zero _
  have hd : deriv ξ s = ξ s * deriv logXiTop s := by
    rw [← hxi_eq]; exact hxi_deriv.deriv
  have hld : deriv logXiTop s = logDeriv ξ s := by
    rw [logDeriv_apply, hd, mul_div_cancel_left₀ _ hxi_ne]
  rw [← hld]
  exact hdiff.hasDerivAt

private lemma continuousOn_logDeriv_xi_frontier :
    ContinuousOn (logDeriv ξ)
      (frontier (Complex.Rectangle ((-1 : ℂ) - ((4005 / 2 : ℝ) : ℂ) * I)
        ((2 : ℂ) + ((4005 / 2 : ℝ) : ℂ) * I))) := by
  intro s hs
  have hana : AnalyticAt ℂ ξ s :=
    TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt s
  have hne : ξ s ≠ 0 := xi_ne_zero_frontier s hs
  have hcont_d : ContinuousAt (deriv ξ) s := hana.deriv.continuousAt
  have hcont_f : ContinuousAt ξ s := hana.continuousAt
  exact (hcont_d.div hcont_f hne).continuousWithinAt

/-! ### Argument principle upper bound `zetaZeroCountPos (4005 / 2) ≤ 1519` -/

private lemma analyticOrderNatAt_xi_eq_zetaZeroMult (ρ : ℂ) :
    analyticOrderNatAt ξ ρ = zetaZeroMult ρ := by
  have hana : AnalyticAt ℂ ξ ρ :=
    TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt ρ
  have hana_univ : AnalyticOnNhd ℂ ξ Set.univ :=
    fun z _ ↦ TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z
  have hne_top : meromorphicOrderAt ξ ρ ≠ ⊤ :=
    hana_univ.meromorphicOrderAt_ne_top_of_exists_ne_zero
      isConnected_univ ⟨0, Set.mem_univ _, by simp [ξ]⟩ (Set.mem_univ ρ)
  have hd : MeromorphicOn.divisor ξ Set.univ ρ = (meromorphicOrderAt ξ ρ).untop₀ :=
    hana_univ.meromorphicOn.divisor_apply (Set.mem_univ ρ)
  have hord_eq : meromorphicOrderAt ξ ρ = (analyticOrderAt ξ ρ).map (Nat.cast : ℕ → ℤ) :=
    hana.meromorphicOrderAt_eq
  cases ho : analyticOrderAt ξ ρ with
  | top =>
    rw [ho] at hord_eq
    exact absurd hord_eq hne_top
  | coe n =>
    have hm : meromorphicOrderAt ξ ρ = (n : ℤ) := by
      rw [hord_eq, ho]; rfl
    have hdiv : MeromorphicOn.divisor ξ Set.univ ρ = (n : ℤ) := by
      rw [hd, hm]; rfl
    rw [analyticOrderNatAt, ho, ENat.toNat_natCast]
    change n = (MeromorphicOn.divisor ξ Set.univ ρ).toNat
    rw [hdiv, Int.toNat_natCast]

private lemma arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg := by
  refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) (Ne.symm fun h0 ↦ ?_)
  have hsin := Complex.sin_arg z
  rw [h0, Real.sin_zero] at hsin
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; simp at hz
  have : z.im = 0 := (div_eq_zero_iff.mp hsin.symm).resolve_right (norm_ne_zero_iff.mpr hz0)
  linarith

private lemma arg_half_add_arg_neg_half {t : ℝ} (ht : 0 < t) :
    ((1 / 2 : ℂ) + (t : ℂ) * I).arg + (-(1 / 2 : ℂ) + (t : ℂ) * I).arg = Real.pi := by
  set z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  set w : ℂ := -(1 / 2 : ℂ) + (t : ℂ) * I
  have hz_re : 0 < z.re := by simp [z]
  have hz_im : 0 < z.im := by simp [z, ht]
  have hw_re : w.re < 0 := by simp [w]
  have hw_im : 0 < w.im := by simp [w, ht]
  have hzeq : w = -conj z := by apply Complex.ext <;> simp [z, w]
  have hz_arg_pos : 0 < z.arg := arg_pos_of_im_pos hz_im
  have hz_arg_lt : z.arg < Real.pi / 2 :=
    (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_re))).2
  have hw_arg_gt : Real.pi / 2 < w.arg := by
    by_contra hle; push Not at hle
    have hcos : 0 ≤ Real.cos w.arg := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [arg_pos_of_im_pos hw_im, Real.pi_pos], hle⟩
    have hw0 : w ≠ 0 := by intro h; rw [h] at hw_im; simp at hw_im
    have hre_nn : 0 ≤ w.re := by
      rw [← mul_div_cancel₀ w.re (norm_ne_zero_iff.mpr hw0), ← Complex.cos_arg hw0]
      exact mul_nonneg (norm_nonneg w) hcos
    linarith
  have hw_arg_lt : w.arg < Real.pi := by
    exact lt_of_le_of_ne (Complex.arg_le_pi w) (fun h ↦ by
      have him := Complex.sin_arg w
      rw [h, Real.sin_pi] at him
      have hw0 : w ≠ 0 := by intro h0; rw [h0] at hw_im; simp at hw_im
      have : w.im = 0 := (div_eq_zero_iff.mp him.symm).resolve_right (norm_ne_zero_iff.mpr hw0)
      linarith)
  have hsum_lo : Real.pi / 2 < z.arg + w.arg := by linarith
  have hsum_hi : z.arg + w.arg < 3 * Real.pi / 2 := by linarith
  have hsin0 : Real.sin (z.arg + w.arg) = 0 := by
    rw [Real.sin_add]
    have hz0 : z ≠ 0 := by intro h; rw [h] at hz_im; simp at hz_im
    have hw0 : w ≠ 0 := by intro h; rw [h] at hw_im; simp at hw_im
    rw [Complex.sin_arg, Complex.cos_arg hz0, Complex.sin_arg, Complex.cos_arg hw0]
    have hnw : ‖w‖ = ‖z‖ := by rw [hzeq, norm_neg, Complex.norm_conj]
    rw [hnw]
    simp only [z, w, add_re, add_im, neg_re, neg_im, div_ofNat_re, div_ofNat_im, one_re, one_im,
      mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero,
      zero_div, zero_add]
    ring
  have hsub := Real.sin_eq_zero_iff.mp hsin0
  obtain ⟨k, hk⟩ := hsub
  have hk1 : k = 1 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlo : (1 / 2 : ℝ) < (k : ℝ) := by nlinarith
    have hhi : (k : ℝ) < 3 / 2 := by nlinarith
    have hk_ge : (1 : ℤ) ≤ k := by
      by_contra hle; push Not at hle
      have : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
      linarith
    have hk_le : k ≤ 1 := by
      by_contra hgt; push Not at hgt
      have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
      linarith
    omega
  rw [hk1] at hk
  simp only [Int.cast_one, one_mul] at hk
  linarith

private lemma theta_top_lt : riemannSiegelTheta (4005 / 2) < 4770 := by
  have hble : Nat.ble (thetaFix 2002500).2 4769950000000 = true := rfl
  have hle : (thetaFix 2002500).2 ≤ 4769950000000 := Nat.ble_eq.mp hble
  have hsd := thetaFix_sound (m := 2002500) (by omega) (by omega)
  have hm_eq : ((2002500 : ℕ) : ℝ) / 1000 = 4005 / 2 := by norm_num
  rw [hm_eq] at hsd
  have hfx_le : fxVal (thetaFix 2002500) ≤ 4769.95 := by
    have h1 : fxVal (thetaFix 2002500) ≤ ((thetaFix 2002500).2 : ℝ) / 1000000000 := by
      rcases thetaFix 2002500 with ⟨b, n⟩
      cases b with
      | true => simp [fxVal_true]
      | false =>
        simp only [fxVal_false]
        linarith [show (0 : ℝ) ≤ (n : ℝ) / 1000000000 by positivity]
    have h2 : ((thetaFix 2002500).2 : ℝ) ≤ 4769950000000 := by exact_mod_cast hle
    linarith
  have herr : (((200000 * 1000000000) / (2002500 * 2002500) +
      (3 * 2002500) / 1000 + 10 : ℕ) : ℝ) / 1000000000 < 0.01 := by norm_num
  linarith [(abs_le.mp hsd).1]

private lemma pi_mul_zetaZeroCountPos_top_eq :
    Real.pi * (zetaZeroCountPos (4005 / 2) : ℝ) =
      (logXiTop (1 / 2 + ((4005 / 2 : ℝ) : ℂ) * I)).im := by
  classical
  set T : ℝ := 4005 / 2
  set z : ℂ := (-1 : ℂ) - (T : ℂ) * I
  set w : ℂ := (2 : ℂ) + (T : ℂ) * I
  set U : Set ℂ := Metric.ball 0 (T + 5)
  set S : Finset ℂ := (zetaZeroFinsetAbs (T + 5)).image Subtype.val
  have hre_le : z.re ≤ w.re := by simp [z, w]; norm_num
  have him_le : z.im ≤ w.im := by simp [z, w, T]; norm_num
  have hRU : Complex.Rectangle z w ⊆ U := by
    intro s hs
    rw [mem_rect_top_iff] at hs
    simp only [U, Metric.mem_ball, dist_zero_right]
    have h1 := Complex.norm_le_abs_re_add_abs_im s
    have h2 : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith [hs.1], hs.2.1⟩
    have h3 : |s.im| ≤ T := abs_le.mpr ⟨hs.2.2.1, hs.2.2.2⟩
    linarith
  have hana : AnalyticOnNhd ℂ ξ U :=
    fun s _ ↦ TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt s
  have hzeros : ∀ s ∈ U, ξ s = 0 → s ∈ S := by
    intro s hsU hs0
    have hmem_supp : s ∈ zetaZeroSupport := mem_zetaZeroSupport_iff.mpr hs0
    have him_le' : |s.im| ≤ T + 5 := by
      have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
      have h2 : ‖s‖ < T + 5 := by simpa [U, Metric.mem_ball, dist_zero_right] using hsU
      linarith
    exact Finset.mem_image.mpr ⟨⟨s, hmem_supp⟩, mem_zetaZeroFinsetAbs_iff.mpr him_le', rfl⟩
  have hap := TauCeti.Contour.argumentPrinciple_rectBoundary_of_analyticOnNhd
    hre_le him_le Metric.isOpen_ball hRU hana hzeros xi_ne_zero_frontier
  have hsum_eq : (∑ s ∈ S with s ∈ Complex.Rectangle z w, (analyticOrderNatAt ξ s : ℂ)) =
      (zetaZeroCountAbs T : ℂ) := by
    have hfilt : S.filter (· ∈ Complex.Rectangle z w) =
        (zetaZeroFinsetAbs T).image Subtype.val := by
      ext s
      simp only [S, Finset.mem_filter, Finset.mem_image, mem_zetaZeroFinsetAbs_iff]
      constructor
      · rintro ⟨⟨ρ, _, rfl⟩, hR⟩
        rw [mem_rect_top_iff] at hR
        exact ⟨ρ, abs_le.mpr ⟨hR.2.2.1, hR.2.2.2⟩, rfl⟩
      · rintro ⟨ρ, hρ, rfl⟩
        refine ⟨⟨ρ, by linarith, rfl⟩, ?_⟩
        have hre_ρ := re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero
          (mem_zetaZeroSupport_iff.mp ρ.2)
        rw [mem_rect_top_iff]
        exact ⟨by linarith [hre_ρ.1], by linarith [hre_ρ.2], (abs_le.mp hρ).1, (abs_le.mp hρ).2⟩
    rw [hfilt, Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext hab)]
    change _ = ((∑ ρ ∈ zetaZeroFinsetAbs T, zetaZeroMult ρ : ℕ) : ℂ)
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [analyticOrderNatAt_xi_eq_zetaZeroMult]
  rw [hsum_eq, zetaZeroCountAbs_eq_two_mul, Complex.integral_rectBoundary
    continuousOn_logDeriv_xi_frontier] at hap
  have hzre : z.re = -1 := by simp [z]
  have hwre : w.re = 2 := by simp [w]
  have hzim : z.im = -T := by simp [z]
  have hwim : w.im = T := by simp [w]
  rw [hzre, hwre, hzim, hwim] at hap
  simp only [ofReal_neg, ofReal_one, ofReal_ofNat, smul_eq_mul] at hap
  -- Extract imaginary part of `hap`:
  have him_hap := congrArg Complex.im hap
  have hrhs_im : (2 * (Real.pi : ℂ) * I * ((2 * zetaZeroCountPos T : ℕ) : ℂ)).im =
      4 * Real.pi * (zetaZeroCountPos T : ℝ) := by
    push_cast
    simp only [mul_im, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, natCast_re, natCast_im,
      I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]
    ring
  rw [hrhs_im] at him_hap
  -- Simplify each edge integral using the reflection symmetries of `logDeriv ξ`:
  have hcont_top : ContinuousOn (fun x : ℝ ↦ logDeriv ξ ((x : ℂ) + (T : ℂ) * I))
      (Set.uIcc (-1) 2) := by
    refine continuousOn_logDeriv_xi_frontier.comp (by fun_prop) fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 2)] at hx
    rw [mem_frontier_rect_top_iff]
    exact Or.inl ⟨by simpa using hx.1, by simpa using hx.2, Or.inr (by simp [T])⟩
  have hcont_right : ContinuousOn (fun y : ℝ ↦ logDeriv ξ (2 + (y : ℂ) * I))
      (Set.uIcc (-T) T) := by
    refine continuousOn_logDeriv_xi_frontier.comp (by fun_prop) fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by dsimp [T]; norm_num : -T ≤ T)] at hy
    rw [mem_frontier_rect_top_iff]
    exact Or.inr ⟨Or.inr (by simp), by simpa [T] using hy.1, by simpa [T] using hy.2⟩
  have h0_mem : (0 : ℝ) ∈ Set.uIcc (-T) T := by
    rw [Set.uIcc_of_le (by dsimp [T]; norm_num)]
    constructor <;> dsimp [T] <;> norm_num
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.uIcc (-1 : ℝ) 2 := by
    rw [Set.uIcc_of_le (by norm_num)]
    constructor <;> norm_num
  have hint_right_pos : IntervalIntegrable (fun y : ℝ ↦ logDeriv ξ (2 + (y : ℂ) * I))
      MeasureTheory.volume 0 T :=
    (hcont_right.mono (Set.uIcc_subset_uIcc_right h0_mem)).intervalIntegrable
  have hint_top_pos : IntervalIntegrable (fun x : ℝ ↦ logDeriv ξ ((x : ℂ) + (T : ℂ) * I))
      MeasureTheory.volume (1 / 2) 2 :=
    (hcont_top.mono (Set.uIcc_subset_uIcc_right hhalf_mem)).intervalIntegrable
  -- Bottom edge = conj(top edge):
  have hbot_eq : ∫ x in (-1 : ℝ)..2, logDeriv ξ ((x : ℂ) + -(T : ℂ) * I) =
      conj (∫ x in (-1 : ℝ)..2, logDeriv ξ ((x : ℂ) + (T : ℂ) * I)) := by
    have hcongr : ∀ x : ℝ, logDeriv ξ ((x : ℂ) + -(T : ℂ) * I) =
        conj (logDeriv ξ ((x : ℂ) + (T : ℂ) * I)) := fun x ↦ by
      rw [← logDeriv_xi_conj]
      congr 1; apply Complex.ext <;> simp
    simp_rw [hcongr]
    exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
      (hcont_top.intervalIntegrable (μ := MeasureTheory.volume))
  -- Left edge = -right edge:
  have hleft_eq : ∫ y in (-T)..T, logDeriv ξ (-1 + (y : ℂ) * I) =
      -(∫ y in (-T)..T, logDeriv ξ (2 + (y : ℂ) * I)) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun y : ℝ ↦ logDeriv ξ (-1 + (y : ℂ) * I)) (a := -T) (b := T)
    simp only [neg_neg] at hcomp
    rw [← hcomp]
    have hcongr : ∀ y : ℝ, logDeriv ξ (-1 + ((-y : ℝ) : ℂ) * I) =
        -logDeriv ξ (2 + (y : ℂ) * I) := fun y ↦ by
      rw [← logDeriv_xi_one_sub]
      congr 1; apply Complex.ext
      · simp; ring
      · simp
    simp_rw [hcongr, intervalIntegral.integral_neg]
  -- Right edge real part doubles `[0, T]`:
  have hright_re : (∫ y in (-T)..T, logDeriv ξ (2 + (y : ℂ) * I)).re =
      2 * (∫ y in (0 : ℝ)..T, logDeriv ξ (2 + (y : ℂ) * I)).re := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_right.mono (Set.uIcc_subset_uIcc_left h0_mem)).intervalIntegrable
      hint_right_pos
    have hneg_half : ∫ y in (-T)..0, logDeriv ξ (2 + (y : ℂ) * I) =
        conj (∫ y in (0 : ℝ)..T, logDeriv ξ (2 + (y : ℂ) * I)) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (f := fun y : ℝ ↦ logDeriv ξ (2 + (y : ℂ) * I)) (a := 0) (b := T)
      simp only [neg_zero] at hcomp
      rw [← hcomp]
      have hcongr : ∀ y : ℝ, logDeriv ξ (2 + ((-y : ℝ) : ℂ) * I) =
          conj (logDeriv ξ (2 + (y : ℂ) * I)) := fun y ↦ by
        rw [← logDeriv_xi_conj]
        congr 1; apply Complex.ext <;> simp
      simp_rw [hcongr]
      exact Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_right_pos
    rw [← hsplit, hneg_half, Complex.add_re, Complex.conj_re]
    ring
  -- Top edge imaginary part doubles `[1/2, 2]`:
  have htop_im : (∫ x in (-1 : ℝ)..2, logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im =
      2 * (∫ x in (1 / 2 : ℝ)..2, logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont_top.mono (Set.uIcc_subset_uIcc_left hhalf_mem)).intervalIntegrable
      hint_top_pos
    have hleft_half : ∫ x in (-1 : ℝ)..(1 / 2 : ℝ), logDeriv ξ ((x : ℂ) + (T : ℂ) * I) =
        -conj (∫ x in (1 / 2 : ℝ)..2, logDeriv ξ ((x : ℂ) + (T : ℂ) * I)) := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (f := fun x : ℝ ↦ logDeriv ξ ((x : ℂ) + (T : ℂ) * I)) (a := (1 / 2 : ℝ)) (b := 2) (1 : ℝ)
      rw [show (1 : ℝ) - 2 = -1 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcomp
      rw [← hcomp]
      have hcongr : ∀ x : ℝ, logDeriv ξ (((1 - x : ℝ) : ℂ) + (T : ℂ) * I) =
          -conj (logDeriv ξ ((x : ℂ) + (T : ℂ) * I)) := fun x ↦ by
        rw [← logDeriv_xi_conj, ← logDeriv_xi_one_sub]
        congr 1; apply Complex.ext <;> simp
      simp_rw [hcongr, intervalIntegral.integral_neg]
      exact congrArg Neg.neg
        (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint_top_pos)
    rw [← hsplit, hleft_half, Complex.add_im, Complex.neg_im, Complex.conj_im, neg_neg]
    ring
  -- Combine the four edges in `him_hap`:
  rw [hbot_eq, hleft_eq] at him_hap
  have hlhs_im : (conj (∫ x in (-1 : ℝ)..2, logDeriv ξ ((x : ℂ) + (T : ℂ) * I)) -
      (∫ x in (-1 : ℝ)..2, logDeriv ξ ((x : ℂ) + (T : ℂ) * I)) +
      I * (∫ y in (-T)..T, logDeriv ξ (2 + (y : ℂ) * I)) -
      I * -(∫ y in (-T)..T, logDeriv ξ (2 + (y : ℂ) * I))).im =
      4 * ((∫ y in (0 : ℝ)..T, logDeriv ξ (2 + (y : ℂ) * I)).re -
        (∫ x in (1 / 2 : ℝ)..2, logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im) := by
    simp only [sub_im, add_im, conj_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add, neg_re,
      neg_im, sub_neg_eq_add]
    linarith [hright_re, htop_im]
  rw [hlhs_im] at him_hap
  -- Evaluate the two L-shaped integrals by FTC with `logXiTop`:
  have hftc_right : I * (∫ y in (0 : ℝ)..T, logDeriv ξ (2 + (y : ℂ) * I)) =
      logXiTop (2 + (T : ℂ) * I) - logXiTop 2 := by
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun t : ℝ ↦ logXiTop (2 + (t : ℂ) * I))
          (I * logDeriv ξ (2 + (y : ℂ) * I)) y := by
      intro y _
      have hs_re : 0 < (2 + (y : ℂ) * I).re := by simp
      have hs1 : 2 + (y : ℂ) * I ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this
      have hs1_slit : (2 + (y : ℂ) * I) - 1 ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl (by simp))
      have hz_pos : 0 < (riemannZeta (2 + (y : ℂ) * I)).re := re_riemannZeta_two_add_im_pos y
      have h1 := hasDerivAt_logXiTop hs_re hs1 hs1_slit hz_pos
      have h2 : HasDerivAt (fun t : ℝ ↦ (2 : ℂ) + (t : ℂ) * I) I y := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using
          ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add 2
      have hc := ((h1.hasFDerivAt).restrictScalars ℝ).comp_hasDerivAt y h2
      rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul] at hc
      exact hc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_right_pos.const_mul I)
    rw [intervalIntegral.integral_const_mul] at hftc
    simpa using hftc
  have hftc_top : ∫ x in (1 / 2 : ℝ)..2, logDeriv ξ ((x : ℂ) + (T : ℂ) * I) =
      logXiTop (2 + (T : ℂ) * I) - logXiTop (1 / 2 + (T : ℂ) * I) := by
    have hderiv : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 2,
        HasDerivAt (fun u : ℝ ↦ logXiTop ((u : ℂ) + (T : ℂ) * I))
          (logDeriv ξ ((x : ℂ) + (T : ℂ) * I)) x := by
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)] at hx
      have hs_re : 0 < ((x : ℂ) + (T : ℂ) * I).re := by simp; linarith [hx.1]
      have hs1 : (x : ℂ) + (T : ℂ) * I ≠ 1 := by
        intro h; have := congrArg Complex.im h; simp [T] at this
      have hs1_slit : ((x : ℂ) + (T : ℂ) * I) - 1 ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [T]))
      have hz_pos : 0 < (riemannZeta ((x : ℂ) + (T : ℂ) * I)).re :=
        re_riemannZeta_topLine_pos x hx
      have h1 := hasDerivAt_logXiTop hs_re hs1 hs1_slit hz_pos
      have h2 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) + (T : ℂ) * I) 1 x := by
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using
          (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((T : ℂ) * I)
      have hc := ((h1.hasFDerivAt).restrictScalars ℝ).comp_hasDerivAt x h2
      rw [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul, one_mul] at hc
      exact hc
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_top_pos
    simpa [ofReal_div, ofReal_ofNat] using hftc
  have hlogXi_two_im : (logXiTop 2).im = 0 := by
    have hlg1 : (TauCeti.logGamma ((2 : ℂ) / 2)).im = 0 := by
      rw [show (2 : ℂ) / 2 = ((1 : ℝ) : ℂ) by norm_num, TauCeti.logGamma_ofReal zero_lt_one]
      simp
    have hz2_re : 0 < (riemannZeta 2).re := by
      simpa using re_riemannZeta_two_add_im_pos 0
    have hz2_im : (riemannZeta 2).im = 0 := by
      have h := riemannZeta_conj (2 : ℂ)
      have h2c : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
      rw [h2c] at h
      have him := congrArg Complex.im h
      simp only [conj_im] at him
      linarith
    have hlog_z2_im : (Complex.log (riemannZeta 2)).im = 0 := by
      rw [Complex.log_im]
      exact Complex.arg_eq_zero_iff.mpr ⟨hz2_re.le, hz2_im⟩
    have hlog2_im : (Complex.log (2 : ℂ)).im = 0 := by
      rw [Complex.log_im]; exact Complex.arg_eq_zero_iff.mpr ⟨by norm_num, by simp⟩
    have hlog1_im : (Complex.log ((2 : ℂ) - 1)).im = 0 := by
      rw [show (2 : ℂ) - 1 = 1 by norm_num, Complex.log_one]; simp
    simp only [logXiTop, add_im, sub_im, hlog2_im, hlog1_im, hlg1, hlog_z2_im, mul_im,
      div_ofNat_re, div_ofNat_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, mul_zero, zero_mul,
      add_zero, sub_zero, zero_div]
  have hdiff_eq : (I * (∫ y in (0 : ℝ)..T, logDeriv ξ (2 + (y : ℂ) * I)) -
      ∫ x in (1 / 2 : ℝ)..2, logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im =
      (logXiTop (1 / 2 + (T : ℂ) * I)).im := by
    rw [hftc_right, hftc_top]
    simp only [sub_im, hlogXi_two_im]
    ring
  have hdiff_lhs : (I * (∫ y in (0 : ℝ)..T, logDeriv ξ (2 + (y : ℂ) * I)) -
      ∫ x in (1 / 2 : ℝ)..2, logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im =
      (∫ y in (0 : ℝ)..T, logDeriv ξ (2 + (y : ℂ) * I)).re -
        (∫ x in (1 / 2 : ℝ)..2, logDeriv ξ ((x : ℂ) + (T : ℂ) * I)).im := by
    simp only [sub_im, mul_im, I_re, I_im, zero_mul, one_mul, zero_add]
  linarith

private lemma zetaZeroCountPos_top_le : zetaZeroCountPos (4005 / 2) ≤ 1519 := by
  have heq := pi_mul_zetaZeroCountPos_top_eq
  set T : ℝ := 4005 / 2
  have hTpos : 0 < T := by dsimp [T]; norm_num
  have harg_s : (Complex.log (1 / 2 + (T : ℂ) * I)).im +
      (Complex.log ((1 / 2 + (T : ℂ) * I) - 1)).im = Real.pi := by
    rw [Complex.log_im, Complex.log_im, show (1 / 2 + (T : ℂ) * I) - 1 = -(1 / 2 : ℂ) + (T : ℂ) * I
      by ring]
    exact arg_half_add_arg_neg_half hTpos
  have htheta_eq : (TauCeti.logGamma ((1 / 2 + (T : ℂ) * I) / 2) -
      ((1 / 2 + (T : ℂ) * I) / 2) * (Real.log Real.pi : ℂ)).im = riemannSiegelTheta T := by
    change _ = (TauCeti.logGamma (1 / 4 + ((T / 2 : ℝ) : ℂ) * I)).im - T / 2 * Real.log Real.pi
    rw [show (1 / 2 + (T : ℂ) * I) / 2 = 1 / 4 + ((T / 2 : ℝ) : ℂ) * I by
      push_cast; ring]
    simp only [sub_im, mul_im, add_re, add_im, div_ofNat_re, div_ofNat_im, one_re, one_im,
      ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero, zero_div, zero_add]
  have harg_z : (Complex.log (riemannZeta (1 / 2 + (T : ℂ) * I))).im < Real.pi / 2 := by
    rw [Complex.log_im]
    have hz_pos : 0 < (riemannZeta (1 / 2 + (T : ℂ) * I)).re := by
      simpa [T] using re_riemannZeta_topLine_pos (1 / 2) (by norm_num)
    exact (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz_pos))).2
  have hlogXi_im : (logXiTop (1 / 2 + (T : ℂ) * I)).im =
      Real.pi + riemannSiegelTheta T +
        (Complex.log (riemannZeta (1 / 2 + (T : ℂ) * I))).im := by
    simp only [logXiTop, add_im, sub_im] at htheta_eq ⊢
    linarith [harg_s, htheta_eq]
  have hpi_lt : Real.pi * (zetaZeroCountPos T : ℝ) < 1520 * Real.pi := by
    have hth := theta_top_lt
    have hpi4 : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    linarith [heq, hlogXi_im, harg_z]
  have hnat_lt : (zetaZeroCountPos T : ℝ) < 1520 := by
    nlinarith [Real.pi_pos]
  have : zetaZeroCountPos T < 1520 := by exact_mod_cast hnat_lt
  omega

/-! ### Combining the 1,519 critical-line zeros with the argument-principle upper bound -/

private lemma half_add_im_mem_zetaZeroSupport_of_hardyZ_eq_zero {t : ℝ} (ht : hardyZ t = 0) :
    (1 / 2 : ℂ) + (t : ℂ) * I ∈ zetaZeroSupport := by
  rw [mem_zetaZeroSupport_iff]
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hre : 0 < s.re := by simp [s]
  have hs1 : s ≠ 1 := by intro h; have := congrArg Complex.re h; simp [s] at this
  have hzs : riemannZeta s = 0 := by
    have hC : (hardyZ t : ℂ) =
        Complex.exp ((riemannSiegelTheta t : ℂ) * I) * riemannZeta s := by
      have hs0 : s ≠ 0 := by intro h; rw [h] at hre; simp at hre
      have hG : Complex.Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre
      have hL : completedRiemannZeta s = Complex.Gammaℝ s * riemannZeta s := by
        rw [riemannZeta_def_of_ne_zero hs0, mul_div_cancel₀ _ hG]
      rw [ofReal_hardyZ, hL, exp_riemannSiegelTheta_mul_I, div_mul_eq_mul_div]
    rw [ht, Complex.ofReal_zero] at hC
    simpa [Complex.exp_ne_zero] using hC.symm
  change ξ s = 0
  rw [xi_eq_mul_gammaR_zeta hre hs1, hzs, mul_zero]

private lemma exists_criticalLine_finset_top :
    ∃ zs : Finset zetaZeroSupport,
      zs.card = 1519 ∧
      zs ⊆ zetaZeroFinset (4005 / 2) ∧
      ∀ ρ ∈ zs, (ρ : ℂ).re = 1 / 2 ∧ (27 / 2 : ℝ) < (ρ : ℂ).im := by
  classical
  obtain ⟨zA, hcardA, hmemA⟩ := tableA_hardyZ_zeros
  obtain ⟨zB, hcardB, hmemB⟩ := tableB_hardyZ_zeros
  have hdisj : Disjoint zA zB := by
    rw [Finset.disjoint_left]
    intro t htA htB
    linarith [(hmemA t htA).2.1, (hmemB t htB).1]
  set zAB : Finset ℝ := zA ∪ zB
  have hcardAB : zAB.card = 1519 := by
    rw [Finset.card_union_of_disjoint hdisj, hcardA, hcardB]
  have hmemAB : ∀ t ∈ zAB, (27 / 2 : ℝ) < t ∧ t < 4005 / 2 ∧ hardyZ t = 0 := by
    intro t ht
    rcases Finset.mem_union.mp ht with hA | hB
    · have h := hmemA t hA; exact ⟨h.1, by linarith [h.2.1], h.2.2⟩
    · have h := hmemB t hB; exact ⟨by linarith [h.1], h.2.1, h.2.2⟩
  set f : {t : ℝ // t ∈ zAB} → zetaZeroSupport := fun t ↦
    ⟨(1 / 2 : ℂ) + (t.1 : ℂ) * I,
      half_add_im_mem_zetaZeroSupport_of_hardyZ_eq_zero (hmemAB t.1 t.2).2.2⟩
  set zs : Finset zetaZeroSupport := zAB.attach.image f
  have hcard_zs : zs.card = 1519 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, hcardAB]
    · intro a b hab
      have him := congrArg (fun x : zetaZeroSupport ↦ (x : ℂ).im) hab
      simp only [f, add_im, div_ofNat_im, one_im, zero_div, mul_im, ofReal_re, ofReal_im, I_re,
        I_im, mul_zero, mul_one, add_zero, zero_add] at him
      exact Subtype.ext him
  refine ⟨zs, hcard_zs, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hρ
    rw [mem_zetaZeroFinset_iff]
    have ht := hmemAB t.1 t.2
    have him : ((f t : zetaZeroSupport) : ℂ).im = t.1 := by simp [f]
    rw [him]
    exact ⟨by linarith [ht.1], ht.2.1.le⟩
  · intro ρ hρ
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hρ
    have ht := hmemAB t.1 t.2
    have hre : ((f t : zetaZeroSupport) : ℂ).re = 1 / 2 := by simp [f]
    have him : ((f t : zetaZeroSupport) : ℂ).im = t.1 := by simp [f]
    exact ⟨hre, by rw [him]; exact ht.1⟩

/-- Exact count of nontrivial zeros of $\zeta$ in the upper half-plane up to height $4005/2$:
there are precisely `1519` zeros (counted with multiplicity) with
$0 < \mathrm{Im}\,\rho \le 4005/2$. -/
theorem zetaZeroCountPos_top : zetaZeroCountPos (4005 / 2) = 1519 := by
  obtain ⟨zs, hcard, hsub, _⟩ := exists_criticalLine_finset_top
  have hge : 1519 ≤ zetaZeroCountPos (4005 / 2) := by
    calc 1519 = ∑ _ρ ∈ zs, (1 : ℕ) := by simp [hcard]
      _ ≤ ∑ ρ ∈ zs, zetaZeroMult ρ := Finset.sum_le_sum fun ρ _ ↦
          zetaZeroMult_pos_iff.mpr (mem_zetaZeroSupport_iff.mp ρ.2)
      _ ≤ ∑ ρ ∈ zetaZeroFinset (4005 / 2), zetaZeroMult ρ := Finset.sum_le_sum_of_subset hsub
      _ = zetaZeroCountPos (4005 / 2) := rfl
  exact le_antisymm zetaZeroCountPos_top_le hge

/-- **Riemann Hypothesis up to height $4005/2 = 2002.5$**: every nontrivial zero $\rho$ of
$\zeta$ with $|\mathrm{Im}\,\rho| \le 4005/2$ lies on the critical line $\mathrm{Re}\,\rho = 1/2$,
and satisfies $27/2 < |\mathrm{Im}\,\rho|$. -/
theorem riemannHypothesis_up_to_top {ρ : zetaZeroSupport} (hρ : |(ρ : ℂ).im| ≤ 4005 / 2) :
    (ρ : ℂ).re = 1 / 2 ∧ (27 / 2 : ℝ) < |(ρ : ℂ).im| := by
  obtain ⟨zs, hcard, hsub, hcrit⟩ := exists_criticalLine_finset_top
  have htop : zetaZeroCountPos (4005 / 2) = 1519 := zetaZeroCountPos_top
  have hpos_case : ∀ ρ' : zetaZeroSupport, 0 < (ρ' : ℂ).im → (ρ' : ℂ).im ≤ 4005 / 2 →
      (ρ' : ℂ).re = 1 / 2 ∧ (27 / 2 : ℝ) < (ρ' : ℂ).im := by
    intro ρ' him_pos him_le
    have hmem_all : ρ' ∈ zetaZeroFinset (4005 / 2) :=
      mem_zetaZeroFinset_iff.mpr ⟨him_pos, him_le⟩
    have hmem_zs : ρ' ∈ zs := by
      by_contra hnot
      have hsub' : insert ρ' zs ⊆ zetaZeroFinset (4005 / 2) :=
        Finset.insert_subset hmem_all hsub
      have hgt : 1519 < zetaZeroCountPos (4005 / 2) := by
        calc 1519 < 1519 + 1 := by omega
          _ = (insert ρ' zs).card := by rw [Finset.card_insert_of_notMem hnot, hcard]
          _ = ∑ _x ∈ insert ρ' zs, (1 : ℕ) := by simp
          _ ≤ ∑ x ∈ insert ρ' zs, zetaZeroMult x := Finset.sum_le_sum fun x _ ↦
              zetaZeroMult_pos_iff.mpr (mem_zetaZeroSupport_iff.mp x.2)
          _ ≤ zetaZeroCountPos (4005 / 2) := Finset.sum_le_sum_of_subset hsub'
      omega
    exact hcrit ρ' hmem_zs
  have him_ne : (ρ : ℂ).im ≠ 0 :=
    im_ne_zero_of_zetaEntireCompletion_eq_zero (mem_zetaZeroSupport_iff.mp ρ.2)
  rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
  · set ρ' : zetaZeroSupport := conjEquivZetaZeros ρ
    have hre' : (ρ' : ℂ).re = (ρ : ℂ).re := by
      change (conj (ρ : ℂ)).re = (ρ : ℂ).re
      exact Complex.conj_re _
    have him' : (ρ' : ℂ).im = -(ρ : ℂ).im := by
      change (conj (ρ : ℂ)).im = -(ρ : ℂ).im
      exact Complex.conj_im _
    have h := hpos_case ρ' (by linarith) (by rw [him']; linarith [(abs_le.mp hρ).1])
    rw [hre'] at h
    rw [abs_of_neg him_neg]
    exact ⟨h.1, by linarith [h.2]⟩
  · have h := hpos_case ρ him_pos (by linarith [(abs_le.mp hρ).2])
    rw [abs_of_pos him_pos]
    exact h

/-- Every nontrivial zero of $\zeta$ has imaginary part strictly greater than $27/2 = 13.5$ in
absolute value. -/
theorem abs_im_gt_of_zetaZeroSupport (ρ : zetaZeroSupport) : (27 / 2 : ℝ) < |(ρ : ℂ).im| := by
  by_cases h : |(ρ : ℂ).im| ≤ 4005 / 2
  · exact (riemannHypothesis_up_to_top h).2
  · push Not at h
    linarith

end Nat.ExplicitPrimeAbundancy
