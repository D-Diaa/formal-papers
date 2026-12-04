/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Open-Interval Van der Corput Oscillatory Integral Bounds

This module lifts the closed-interval minimal-regularity Van der Corput estimates from
`PaperLib.Analysis.Fourier.OscillatoryMonotone` to open intervals `(a, b)`, accommodating phases
whose derivatives blow up or fail to exist at the endpoints `a` and `b`, and derives real
trigonometric specializations together with endpoint-blowup and derivative-monotonicity witnesses:

- **Open-interval first-derivative Van der Corput bounds**
  (`PaperLib.MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv_Ioo`,
  `PaperLib.MeasureTheory.abs_integral_sin_le_of_monotoneOn_deriv_Ioo`,
  `PaperLib.MeasureTheory.abs_integral_cos_le_of_monotoneOn_deriv_Ioo`): for $a \le b$ and a real
  phase differentiable on $(a, b)$ with monotone or antitone derivative bounded below in absolute
  value by $\lambda > 0$, Darboux's theorem gives interior continuity of the derivative,
  unit-modulus bounds give interval integrability on $a..b$, and shrinking subintervals
  $[a + \delta, b - \delta]$ yields the $2/\lambda$ (and $2/(r\lambda)$) estimates as
  $\delta \to 0^+$.
- **Open-interval second-derivative Van der Corput bounds**
  (`PaperLib.MeasureTheory.norm_integral_exp_I_le_of_deriv2_ge_Ioo`,
  `PaperLib.MeasureTheory.norm_integral_exp_I_le_of_abs_deriv2_ge_Ioo`,
  `PaperLib.MeasureTheory.abs_integral_sin_le_of_abs_deriv2_ge_Ioo`,
  `PaperLib.MeasureTheory.abs_integral_sin_le_six_of_abs_deriv2_ge_Ioo`): signed and unsigned
  curvature bounds $|\psi''| \ge \lambda > 0$ on $(a, b)$ yield the sharp
  $4\sqrt{2}/\sqrt{r\lambda}$ bound and simplified $6/\sqrt{r\lambda}$ bound without requiring
  continuity of $\psi''$ or endpoint regularity.
- **Intended-domain and sharpness witnesses**
  (`PaperLib.MeasureTheory.abs_integral_sin_sqrt_one_sub_le`,
  `PaperLib.MeasureTheory.exists_strictMono_deriv_ge_not_vanDerCorput`): positive endpoint-blowup
  witness $\psi(x) = \sqrt{1 - x}$ on $(0, 1)$, and smooth strictly increasing counterexample
  $\psi(x) = x + (24\pi)^{-1} \cos(12\pi x)$ demonstrating that monotonicity of $\psi'$ cannot be
  weakened to strict monotonicity of $\psi$.

## Main results

- `PaperLib.MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv_Ioo`,
  `PaperLib.MeasureTheory.abs_integral_sin_le_of_monotoneOn_deriv_Ioo`,
  `PaperLib.MeasureTheory.abs_integral_cos_le_of_monotoneOn_deriv_Ioo`: open-interval
  first-derivative Van der Corput bounds for complex exponentials, sine, and cosine.
- `PaperLib.MeasureTheory.norm_integral_exp_I_le_of_deriv2_ge_Ioo`,
  `PaperLib.MeasureTheory.norm_integral_exp_I_le_of_abs_deriv2_ge_Ioo`,
  `PaperLib.MeasureTheory.abs_integral_sin_le_of_abs_deriv2_ge_Ioo`,
  `PaperLib.MeasureTheory.abs_integral_sin_le_six_of_abs_deriv2_ge_Ioo`: open-interval
  second-derivative Van der Corput bounds for signed and unsigned curvature lower bounds.
- `PaperLib.MeasureTheory.abs_integral_sin_sqrt_one_sub_le`,
  `PaperLib.MeasureTheory.exists_strictMono_deriv_ge_not_vanDerCorput`: endpoint-blowup positive
  witness and sharpness counterexample refuting omission of derivative monotonicity.

## References

- E. M. Stein, *Harmonic Analysis (PMS-43)*, Princeton Univ. Press, 1993,
  `doi:10.1515/9781400883929`.
- L. Grafakos, *Classical Fourier Analysis*, Springer, 2014,
  `doi:10.1007/978-1-4939-1194-3`.
-/

public section

open _root_.MeasureTheory
open scoped ContDiff

namespace PaperLib.MeasureTheory

/-! ### Open-interval integrability, Darboux regularity, and subinterval exhaustion -/

private lemma intervalIntegrable_exp_I_mul_of_continuousOn_Ioo {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Ioo a b)) :
    IntervalIntegrable (fun x ↦ Complex.exp (Complex.I * (g x : ℂ))) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hexp : ContinuousOn (fun x ↦ Complex.exp (Complex.I * (g x : ℂ))) (Set.Ioo a b) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hg))
  have hae : AEStronglyMeasurable (fun x ↦ Complex.exp (Complex.I * (g x : ℂ)))
      (volume.restrict (Set.Ioc a b)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact hexp.aestronglyMeasurable measurableSet_Ioo
  refine (intervalIntegrable_const (a := a) (b := b) (μ := volume) (c := (1 : ℝ))).1.mono' hae ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

private lemma norm_integral_exp_I_le_of_subinterval_Ioo
    {g : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    (hg_cont : ContinuousOn g (Set.Ioo a b))
    (hsub : ∀ u v : ℝ, a < u → u ≤ v → v < b →
      ‖∫ x in u..v, Complex.exp (Complex.I * (g x : ℂ))‖ ≤ B) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (g x : ℂ))‖ ≤ B := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp only [intervalIntegral.integral_same, norm_zero]
    exact hB
  let F : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (g x : ℂ))
  have hF_int : IntervalIntegrable F volume a b :=
    intervalIntegrable_exp_I_mul_of_continuousOn_Ioo hab hg_cont
  have hF_norm : ∀ x : ℝ, ‖F x‖ ≤ 1 := fun x ↦ by
    simp only [F, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, le_rfl]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := min ((b - a) / 4) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (half_pos hε)
  have hδ_ba : δ ≤ (b - a) / 4 := min_le_left _ _
  have hδ_eps : δ ≤ ε / 2 := min_le_right _ _
  let u : ℝ := a + δ
  let v : ℝ := b - δ
  have hau : a < u := by dsimp [u]; linarith
  have huv : u ≤ v := by dsimp [u, v]; linarith
  have hvb : v < b := by dsimp [v]; linarith
  have h_au : IntervalIntegrable F volume a u :=
    hF_int.mono_set' (by
      rw [Set.uIoc_of_le hau.le, Set.uIoc_of_le hab]
      exact Set.Ioc_subset_Ioc_right (huv.trans hvb.le))
  have h_uv : IntervalIntegrable F volume u v :=
    hF_int.mono_set' (by
      rw [Set.uIoc_of_le huv, Set.uIoc_of_le hab]
      exact Set.Ioc_subset_Ioc hau.le hvb.le)
  have h_vb : IntervalIntegrable F volume v b :=
    hF_int.mono_set' (by
      rw [Set.uIoc_of_le hvb.le, Set.uIoc_of_le hab]
      exact Set.Ioc_subset_Ioc_left (hau.le.trans huv))
  have hsplit : ∫ x in a..b, F x =
      (∫ x in a..u, F x) + (∫ x in u..v, F x) + (∫ x in v..b, F x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals h_au h_uv,
      intervalIntegral.integral_add_adjacent_intervals (h_au.trans h_uv) h_vb]
  have hbd_left : ‖∫ x in a..u, F x‖ ≤ δ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := u) (f := F)
      (C := 1) fun x _ ↦ hF_norm x
    simpa [u, one_mul, abs_of_pos hδ_pos] using h
  have hbd_right : ‖∫ x in v..b, F x‖ ≤ δ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := v) (b := b) (f := F)
      (C := 1) fun x _ ↦ hF_norm x
    simpa [v, sub_sub_cancel, one_mul, abs_of_pos hδ_pos] using h
  have hbd_mid : ‖∫ x in u..v, F x‖ ≤ B := hsub u v hau huv hvb
  calc ‖∫ x in a..b, F x‖
      = ‖(∫ x in a..u, F x) + (∫ x in u..v, F x) + (∫ x in v..b, F x)‖ := by rw [hsplit]
    _ ≤ ‖(∫ x in a..u, F x) + (∫ x in u..v, F x)‖ + ‖∫ x in v..b, F x‖ := norm_add_le _ _
    _ ≤ ‖∫ x in a..u, F x‖ + ‖∫ x in u..v, F x‖ + ‖∫ x in v..b, F x‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ δ + B + δ := by linarith
    _ ≤ B + ε := by linarith

private lemma continuousOn_of_hasDerivAt_monotoneOn_Ioo_aux
    {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x)
    (hg'_mono : MonotoneOn g' (Set.Ioo a b)) :
    ContinuousOn g' (Set.Ioo a b) := by
  intro x₀ hx₀
  refine (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_).continuousWithinAt
  let u : ℝ := (a + x₀) / 2
  let v : ℝ := (x₀ + b) / 2
  have hau : a < u := by dsimp [u]; linarith [hx₀.1]
  have hux₀ : u < x₀ := by dsimp [u]; linarith [hx₀.1]
  have hx₀v : x₀ < v := by dsimp [v]; linarith [hx₀.2]
  have hvb : v < b := by dsimp [v]; linarith [hx₀.2]
  have hu_mem : u ∈ Set.Ioo a b := ⟨hau, hux₀.trans hx₀.2⟩
  have hv_mem : v ∈ Set.Ioo a b := ⟨hx₀.1.trans hx₀v, hvb⟩
  have hsub_left : Set.Icc u x₀ ⊆ Set.Ioo a b := fun y hy ↦ ⟨hau.trans_le hy.1, hy.2.trans_lt hx₀.2⟩
  have hsub_right : Set.Icc x₀ v ⊆ Set.Ioo a b :=
    fun y hy ↦ ⟨hx₀.1.trans_le hy.1, hy.2.trans_lt hvb⟩
  obtain ⟨c₁, hc₁_mem, hc₁_gt⟩ : ∃ c₁ ∈ Set.Ioo a x₀, g' x₀ - ε < g' c₁ := by
    by_cases hlt : g' x₀ - ε < g' u
    · exact ⟨u, ⟨hau, hux₀⟩, hlt⟩
    · push Not at hlt
      obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt hux₀.le
        (fun y hy ↦ (hg y (hsub_left hy)).hasDerivWithinAt)
        (by linarith) (by linarith : g' x₀ - ε / 2 < g' x₀)
      exact ⟨c₁, ⟨hau.trans hc₁_mem.1, hc₁_mem.2⟩, by linarith⟩
  obtain ⟨c₂, hc₂_mem, hc₂_lt⟩ : ∃ c₂ ∈ Set.Ioo x₀ b, g' c₂ < g' x₀ + ε := by
    by_cases hlt : g' v < g' x₀ + ε
    · exact ⟨v, ⟨hx₀v, hvb⟩, hlt⟩
    · push Not at hlt
      obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivWithinAt_eq_of_gt_of_lt hx₀v.le
        (fun y hy ↦ (hg y (hsub_right hy)).hasDerivWithinAt)
        (by linarith : g' x₀ < g' x₀ + ε / 2) (by linarith)
      exact ⟨c₂, ⟨hc₂_mem.1, hc₂_mem.2.trans hvb⟩, by linarith⟩
  refine ⟨min (x₀ - c₁) (c₂ - x₀), lt_min (sub_pos.mpr hc₁_mem.2) (sub_pos.mpr hc₂_mem.1), ?_⟩
  intro x hx
  rw [Real.dist_eq, abs_lt] at hx ⊢
  have hx₁ : c₁ < x := by linarith [min_le_left (x₀ - c₁) (c₂ - x₀)]
  have hx₂ : x < c₂ := by linarith [min_le_right (x₀ - c₁) (c₂ - x₀)]
  have hc₁_Ioo : c₁ ∈ Set.Ioo a b := ⟨hc₁_mem.1, hc₁_mem.2.trans hx₀.2⟩
  have hc₂_Ioo : c₂ ∈ Set.Ioo a b := ⟨hx₀.1.trans hc₂_mem.1, hc₂_mem.2⟩
  have hx_Ioo : x ∈ Set.Ioo a b := ⟨hc₁_Ioo.1.trans hx₁, hx₂.trans hc₂_Ioo.2⟩
  have hle1 : g' c₁ ≤ g' x := hg'_mono hc₁_Ioo hx_Ioo hx₁.le
  have hle2 : g' x ≤ g' c₂ := hg'_mono hx_Ioo hc₂_Ioo hx₂.le
  exact ⟨by linarith, by linarith⟩

private lemma continuousOn_of_hasDerivAt_monotoneOn_Ioo
    {g g' : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x)
    (hg'_mono : MonotoneOn g' (Set.Ioo a b) ∨ AntitoneOn g' (Set.Ioo a b)) :
    ContinuousOn g' (Set.Ioo a b) := by
  rcases hg'_mono with hinc | hdec
  · exact continuousOn_of_hasDerivAt_monotoneOn_Ioo_aux hg hinc
  · have hneg : ContinuousOn (fun x ↦ -g' x) (Set.Ioo a b) :=
      continuousOn_of_hasDerivAt_monotoneOn_Ioo_aux
        (fun x hx ↦ (hg x hx).neg) (fun x hx y hy hxy ↦ neg_le_neg (hdec hx hy hxy))
    simpa using hneg.neg

private lemma const_sign_of_hasDerivAt_abs_ge_Ioo
    {f f' : ℝ → ℝ} {a b lam : ℝ} (hlam : 0 < lam)
    (hf : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hge : ∀ x ∈ Set.Ioo a b, lam ≤ |f' x|) :
    (∀ x ∈ Set.Ioo a b, lam ≤ f' x) ∨ (∀ x ∈ Set.Ioo a b, f' x ≤ -lam) := by
  have hne : ∀ x ∈ Set.Ioo a b, f' x ≠ 0 := fun x hx h0 ↦ by
    have h := hge x hx
    rw [h0, abs_zero] at h
    linarith
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioo a b)
      (fun x hx ↦ (hf x hx).hasDerivWithinAt) hne with hneg | hpos
  · right
    intro x hx
    have h := hge x hx
    rw [abs_of_neg (hneg x hx)] at h
    linarith
  · left
    intro x hx
    have h := hge x hx
    rw [abs_of_pos (hpos x hx)] at h
    linarith

private lemma abs_integral_sin_le_norm_exp_I_of_continuousOn_Ioo {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Ioo a b)) :
    |∫ x in a..b, Real.sin (g x)| ≤
      ‖∫ x in a..b, Complex.exp (Complex.I * (g x : ℂ))‖ := by
  have hint := intervalIntegrable_exp_I_mul_of_continuousOn_Ioo hab hg
  have him : ∫ x in a..b, Real.sin (g x) =
      (∫ x in a..b, Complex.exp (Complex.I * (g x : ℂ))).im := by
    rw [← Complex.imCLM_apply, ← Complex.imCLM.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Complex.imCLM_apply, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  rw [him]
  exact Complex.abs_im_le_norm _

private lemma abs_integral_cos_le_norm_exp_I_of_continuousOn_Ioo {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Set.Ioo a b)) :
    |∫ x in a..b, Real.cos (g x)| ≤
      ‖∫ x in a..b, Complex.exp (Complex.I * (g x : ℂ))‖ := by
  have hint := intervalIntegrable_exp_I_mul_of_continuousOn_Ioo hab hg
  have hre : ∫ x in a..b, Real.cos (g x) =
      (∫ x in a..b, Complex.exp (Complex.I * (g x : ℂ))).re := by
    rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [Complex.reCLM_apply, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  rw [hre]
  exact Complex.abs_re_le_norm _

/-! ### Open-interval first-derivative Van der Corput estimates -/

/-- **Open-interval first-derivative Van der Corput bound** (complex exponential): if $a \le b$,
$\lambda > 0$, $g$ is differentiable at every point of $(a, b)$ with derivative $g'$ that is
monotone or antitone on $(a, b)$ and satisfies $|g'(x)| \ge \lambda$ on $(a, b)$, then
$\|\int_a^b e^{i g(x)}\,dx\| \le 2 / \lambda$.
No endpoint continuity, differentiability at $a$ or $b$, or $g''$ assumption is required. -/
theorem norm_integral_exp_I_le_of_monotoneOn_deriv_Ioo
    {g g' : ℝ → ℝ} {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hg : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x)
    (hg'_mono : MonotoneOn g' (Set.Ioo a b) ∨ AntitoneOn g' (Set.Ioo a b))
    (hg'_ge : ∀ x ∈ Set.Ioo a b, lam ≤ |g' x|) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (g x : ℂ))‖ ≤ 2 / lam := by
  have hg_cont : ContinuousOn g (Set.Ioo a b) :=
    fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' (Set.Ioo a b) :=
    continuousOn_of_hasDerivAt_monotoneOn_Ioo hg hg'_mono
  refine norm_integral_exp_I_le_of_subinterval_Ioo hab (by positivity) hg_cont
    fun u v hau huv hvb ↦ ?_
  have hsub : Set.Icc u v ⊆ Set.Ioo a b := fun x hx ↦ ⟨hau.trans_le hx.1, hx.2.trans_lt hvb⟩
  have hne : ∀ x ∈ Set.Icc u v, g' x ≠ 0 := fun x hx h0 ↦ by
    have h := hg'_ge x (hsub hx)
    rw [h0, abs_zero] at h
    linarith
  have hsharp := norm_integral_exp_I_le_of_monotoneOn_deriv_sharp huv
    (fun x hx ↦ hg x (hsub hx)) (hg'_cont.mono hsub)
    (hg'_mono.imp (fun h ↦ h.mono hsub) (fun h ↦ h.mono hsub)) hne
  refine hsharp.trans ?_
  rw [div_eq_mul_inv]
  gcongr
  exact max_le
    (inv_anti₀ hlam (hg'_ge u (hsub ⟨le_rfl, huv⟩)))
    (inv_anti₀ hlam (hg'_ge v (hsub ⟨huv, le_rfl⟩)))

private lemma norm_integral_exp_I_mul_const_le_of_monotoneOn_deriv_Ioo
    {ψ ψ' : ℝ → ℝ} {a b r lam : ℝ} (hab : a ≤ b) (hr : 0 < r) (hlam : 0 < lam)
    (hψ : ∀ x ∈ Set.Ioo a b, HasDerivAt ψ (ψ' x) x)
    (hψ'_mono : MonotoneOn ψ' (Set.Ioo a b) ∨ AntitoneOn ψ' (Set.Ioo a b))
    (hψ'_ge : ∀ x ∈ Set.Ioo a b, lam ≤ |ψ' x|) :
    ‖∫ x in a..b, Complex.exp (Complex.I * ((r * ψ x : ℝ) : ℂ))‖ ≤ 2 / (r * lam) :=
  norm_integral_exp_I_le_of_monotoneOn_deriv_Ioo hab (mul_pos hr hlam)
    (fun x hx ↦ (hψ x hx).const_mul r)
    (hψ'_mono.imp
      (fun h x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (h hx hy hxy) hr.le)
      (fun h x hx y hy hxy ↦ mul_le_mul_of_nonneg_left (h hx hy hxy) hr.le))
    (fun x hx ↦ by
      rw [abs_mul, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (hψ'_ge x hx) hr.le)

/-- **Open-interval first-derivative Van der Corput bound** (sine integral): if $a \le b$,
$r > 0$, $\lambda > 0$, $\psi$ is differentiable on $(a, b)$ with derivative $\psi'$ that is
monotone or antitone on $(a, b)$ and satisfies $|\psi'(x)| \ge \lambda$ on $(a, b)$, then
$|\int_a^b \sin(r \psi(x))\,dx| \le 2 / (r \lambda)$. -/
theorem abs_integral_sin_le_of_monotoneOn_deriv_Ioo
    {ψ ψ' : ℝ → ℝ} {a b r lam : ℝ} (hab : a ≤ b) (hr : 0 < r) (hlam : 0 < lam)
    (hψ : ∀ x ∈ Set.Ioo a b, HasDerivAt ψ (ψ' x) x)
    (hψ'_mono : MonotoneOn ψ' (Set.Ioo a b) ∨ AntitoneOn ψ' (Set.Ioo a b))
    (hψ'_ge : ∀ x ∈ Set.Ioo a b, lam ≤ |ψ' x|) :
    |∫ x in a..b, Real.sin (r * ψ x)| ≤ 2 / (r * lam) := by
  have hcont : ContinuousOn (fun x ↦ r * ψ x) (Set.Ioo a b) :=
    continuousOn_const.mul fun x hx ↦ (hψ x hx).continuousAt.continuousWithinAt
  exact (abs_integral_sin_le_norm_exp_I_of_continuousOn_Ioo hab hcont).trans
    (norm_integral_exp_I_mul_const_le_of_monotoneOn_deriv_Ioo hab hr hlam hψ hψ'_mono hψ'_ge)

/-- **Open-interval first-derivative Van der Corput bound** (cosine integral): if $a \le b$,
$r > 0$, $\lambda > 0$, $\psi$ is differentiable on $(a, b)$ with derivative $\psi'$ that is
monotone or antitone on $(a, b)$ and satisfies $|\psi'(x)| \ge \lambda$ on $(a, b)$, then
$|\int_a^b \cos(r \psi(x))\,dx| \le 2 / (r \lambda)$. -/
theorem abs_integral_cos_le_of_monotoneOn_deriv_Ioo
    {ψ ψ' : ℝ → ℝ} {a b r lam : ℝ} (hab : a ≤ b) (hr : 0 < r) (hlam : 0 < lam)
    (hψ : ∀ x ∈ Set.Ioo a b, HasDerivAt ψ (ψ' x) x)
    (hψ'_mono : MonotoneOn ψ' (Set.Ioo a b) ∨ AntitoneOn ψ' (Set.Ioo a b))
    (hψ'_ge : ∀ x ∈ Set.Ioo a b, lam ≤ |ψ' x|) :
    |∫ x in a..b, Real.cos (r * ψ x)| ≤ 2 / (r * lam) := by
  have hcont : ContinuousOn (fun x ↦ r * ψ x) (Set.Ioo a b) :=
    continuousOn_const.mul fun x hx ↦ (hψ x hx).continuousAt.continuousWithinAt
  exact (abs_integral_cos_le_norm_exp_I_of_continuousOn_Ioo hab hcont).trans
    (norm_integral_exp_I_mul_const_le_of_monotoneOn_deriv_Ioo hab hr hlam hψ hψ'_mono hψ'_ge)

/-! ### Open-interval second-derivative Van der Corput estimates -/

/-- **Open-interval second-derivative Van der Corput bound** (signed curvature): if $a \le b$,
$\mu > 0$, $F$ is twice differentiable on $(a, b)$ with second derivative $F''$ satisfying either
$F''(x) \ge \mu$ for all $x \in (a, b)$ or $F''(x) \le -\mu$ for all $x \in (a, b)$, then
$\|\int_a^b e^{i F(x)}\,dx\| \le 4\sqrt{2}/\sqrt{\mu}$.
No continuity of $F''$ or endpoint regularity at $a$ or $b$ is required. -/
theorem norm_integral_exp_I_le_of_deriv2_ge_Ioo
    {F F' F'' : ℝ → ℝ} {μ a b : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (hF : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Set.Ioo a b, HasDerivAt F' (F'' x) x)
    (hcurv : (∀ x ∈ Set.Ioo a b, μ ≤ F'' x) ∨ (∀ x ∈ Set.Ioo a b, F'' x ≤ -μ)) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (F x : ℂ))‖ ≤
      4 * Real.sqrt 2 / Real.sqrt μ := by
  have hF_cont : ContinuousOn F (Set.Ioo a b) :=
    fun x hx ↦ (hF x hx).continuousAt.continuousWithinAt
  refine norm_integral_exp_I_le_of_subinterval_Ioo hab (by positivity) hF_cont
    fun u v hau huv hvb ↦ ?_
  have hsub : Set.Icc u v ⊆ Set.Ioo a b := fun x hx ↦ ⟨hau.trans_le hx.1, hx.2.trans_lt hvb⟩
  exact norm_integral_exp_I_le_of_deriv2_ge huv hμ
    (fun x hx ↦ hF x (hsub hx)) (fun x hx ↦ hF' x (hsub hx))
    (hcurv.imp (fun h x hx ↦ h x (hsub hx)) (fun h x hx ↦ h x (hsub hx)))

/-- **Open-interval second-derivative Van der Corput bound** (unsigned curvature): if $a \le b$,
$\mu > 0$, and $F$ is twice differentiable on $(a, b)$ with $|F''(x)| \ge \mu$ for all
$x \in (a, b)$, then $\|\int_a^b e^{i F(x)}\,dx\| \le 4\sqrt{2}/\sqrt{\mu}$.
By Darboux's theorem, $F''$ automatically has constant sign on $(a, b)$ without continuity of
$F''$. -/
theorem norm_integral_exp_I_le_of_abs_deriv2_ge_Ioo
    {F F' F'' : ℝ → ℝ} {μ a b : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (hF : ∀ x ∈ Set.Ioo a b, HasDerivAt F (F' x) x)
    (hF' : ∀ x ∈ Set.Ioo a b, HasDerivAt F' (F'' x) x)
    (hcurv : ∀ x ∈ Set.Ioo a b, μ ≤ |F'' x|) :
    ‖∫ x in a..b, Complex.exp (Complex.I * (F x : ℂ))‖ ≤
      4 * Real.sqrt 2 / Real.sqrt μ :=
  norm_integral_exp_I_le_of_deriv2_ge_Ioo hab hμ hF hF'
    (const_sign_of_hasDerivAt_abs_ge_Ioo hμ hF' hcurv)

/-- **Open-interval second-derivative Van der Corput bound** (sine integral, sharp constant
$4\sqrt{2}$): if $a \le b$, $r > 0$, $\lambda > 0$, and $\psi$ is twice differentiable on $(a, b)$
with $|\psi''(x)| \ge \lambda$ for all $x \in (a, b)$, then
$|\int_a^b \sin(r \psi(x))\,dx| \le 4\sqrt{2}/\sqrt{r\lambda}$. -/
theorem abs_integral_sin_le_of_abs_deriv2_ge_Ioo
    {ψ ψ' ψ'' : ℝ → ℝ} {a b r lam : ℝ} (hab : a ≤ b) (hr : 0 < r) (hlam : 0 < lam)
    (hψ : ∀ x ∈ Set.Ioo a b, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ Set.Ioo a b, HasDerivAt ψ' (ψ'' x) x)
    (hψ''_ge : ∀ x ∈ Set.Ioo a b, lam ≤ |ψ'' x|) :
    |∫ x in a..b, Real.sin (r * ψ x)| ≤ 4 * Real.sqrt 2 / Real.sqrt (r * lam) := by
  have hcont : ContinuousOn (fun x ↦ r * ψ x) (Set.Ioo a b) :=
    continuousOn_const.mul fun x hx ↦ (hψ x hx).continuousAt.continuousWithinAt
  refine (abs_integral_sin_le_norm_exp_I_of_continuousOn_Ioo hab hcont).trans ?_
  refine norm_integral_exp_I_le_of_abs_deriv2_ge_Ioo hab (mul_pos hr hlam)
    (fun x hx ↦ (hψ x hx).const_mul r) (fun x hx ↦ (hψ' x hx).const_mul r) fun x hx ↦ ?_
  rw [abs_mul, abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left (hψ''_ge x hx) hr.le

/-- **Open-interval second-derivative Van der Corput bound** (sine integral, constant $6$): if
$a \le b$, $r > 0$, $\lambda > 0$, and $\psi$ is twice differentiable on $(a, b)$ with
$|\psi''(x)| \ge \lambda$ for all $x \in (a, b)$, then
$|\int_a^b \sin(r \psi(x))\,dx| \le 6/\sqrt{r\lambda}$. -/
theorem abs_integral_sin_le_six_of_abs_deriv2_ge_Ioo
    {ψ ψ' ψ'' : ℝ → ℝ} {a b r lam : ℝ} (hab : a ≤ b) (hr : 0 < r) (hlam : 0 < lam)
    (hψ : ∀ x ∈ Set.Ioo a b, HasDerivAt ψ (ψ' x) x)
    (hψ' : ∀ x ∈ Set.Ioo a b, HasDerivAt ψ' (ψ'' x) x)
    (hψ''_ge : ∀ x ∈ Set.Ioo a b, lam ≤ |ψ'' x|) :
    |∫ x in a..b, Real.sin (r * ψ x)| ≤ 6 / Real.sqrt (r * lam) := by
  refine (abs_integral_sin_le_of_abs_deriv2_ge_Ioo hab hr hlam hψ hψ' hψ''_ge).trans ?_
  have hconst : 4 * Real.sqrt 2 ≤ 6 := by
    have hsq : (4 * Real.sqrt 2) ^ 2 ≤ (6 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      norm_num
    nlinarith [Real.sqrt_nonneg 2]
  exact div_le_div_of_nonneg_right hconst (Real.sqrt_nonneg _)

/-! ### Intended-domain witnesses and sharpness -/

/-- **Endpoint-blowup positive witness**: for $\psi(x) = \sqrt{1 - x}$ on $(0, 1)$, $\psi$ fails
to be differentiable at $x = 1$ with $\psi'(x) = -(2\sqrt{1 - x})^{-1} \to -\infty$, yet $\psi'$
is antitone on $(0, 1)$ with $|\psi'(x)| \ge 1/2$, so the open-interval first-derivative Van der
Corput bound gives $|\int_0^1 \sin(r \sqrt{1 - x})\,dx| \le 4 / r$ for every $r > 0$. -/
theorem abs_integral_sin_sqrt_one_sub_le {r : ℝ} (hr : 0 < r) :
    |∫ x in (0 : ℝ)..1, Real.sin (r * Real.sqrt (1 - x))| ≤ 4 / r := by
  let ψ : ℝ → ℝ := fun x ↦ Real.sqrt (1 - x)
  let ψ' : ℝ → ℝ := fun x ↦ -(2 * Real.sqrt (1 - x))⁻¹
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ψ (ψ' x) x := fun x hx ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
    have hne : (1 - x) ≠ 0 := by linarith [hx.2]
    convert hd.sqrt hne using 1
    simp [ψ', div_eq_inv_mul]
  have hanti : AntitoneOn ψ' (Set.Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    have hpos : 0 < 2 * Real.sqrt (1 - y) :=
      mul_pos two_pos (Real.sqrt_pos.mpr (by linarith [hy.2]))
    have hsqrt : Real.sqrt (1 - y) ≤ Real.sqrt (1 - x) := Real.sqrt_le_sqrt (by linarith)
    have hinv : (2 * Real.sqrt (1 - x))⁻¹ ≤ (2 * Real.sqrt (1 - y))⁻¹ :=
      inv_anti₀ hpos (mul_le_mul_of_nonneg_left hsqrt zero_le_two)
    exact neg_le_neg hinv
  have hge : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (1 / 2 : ℝ) ≤ |ψ' x| := fun x hx ↦ by
    have hpos : 0 < 2 * Real.sqrt (1 - x) :=
      mul_pos two_pos (Real.sqrt_pos.mpr (by linarith [hx.2]))
    have hle1 : Real.sqrt (1 - x) ≤ 1 := by
      rw [Real.sqrt_le_one]
      linarith [hx.1]
    have hle2 : 2 * Real.sqrt (1 - x) ≤ 2 := by linarith
    have hinv : (2 : ℝ)⁻¹ ≤ (2 * Real.sqrt (1 - x))⁻¹ := inv_anti₀ hpos hle2
    rw [show |ψ' x| = (2 * Real.sqrt (1 - x))⁻¹ by simp [ψ']]
    linarith
  have hbd := abs_integral_sin_le_of_monotoneOn_deriv_Ioo zero_le_one hr
    (by norm_num : (0 : ℝ) < 1 / 2) hderiv (Or.inr hanti) hge
  refine hbd.trans_eq ?_
  ring

/-- **Sharpness counterexample omitting derivative monotonicity**: the smooth, strictly increasing
function $\psi(x) = x + (24\pi)^{-1} \cos(12\pi x)$ satisfies $\psi'(x) \ge 1/2$ everywhere on
$(0, 1)$, yet at $r = 12\pi$ and $\lambda = 1/2$ its oscillatory sine integral violates the
first-derivative Van der Corput bound $2 / (r \lambda)$. Thus monotonicity of $\psi'$ in
`abs_integral_sin_le_of_monotoneOn_deriv_Ioo` cannot be replaced by strict monotonicity of $\psi$.
-/
theorem exists_strictMono_deriv_ge_not_vanDerCorput :
    ∃ ψ : ℝ → ℝ,
      ContDiff ℝ ∞ ψ ∧ StrictMono ψ ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, (1 / 2 : ℝ) ≤ deriv ψ x) ∧
        2 / (12 * Real.pi * (1 / 2)) <
          |∫ x in (0 : ℝ)..1, Real.sin (12 * Real.pi * ψ x)| := by
  let ψ : ℝ → ℝ := fun x ↦ x + (24 * Real.pi)⁻¹ * Real.cos (12 * Real.pi * x)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsmooth : ContDiff ℝ ∞ ψ := by
    change ContDiff ℝ ∞ (fun x : ℝ ↦ x + (24 * Real.pi)⁻¹ * Real.cos (12 * Real.pi * x))
    fun_prop
  have hderiv : ∀ x : ℝ, HasDerivAt ψ (1 - 1 / 2 * Real.sin (12 * Real.pi * x)) x := fun x ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ 12 * Real.pi * y) (12 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (12 * Real.pi)
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (12 * Real.pi * y))
        (-Real.sin (12 * Real.pi * x) * (12 * Real.pi)) x :=
      (Real.hasDerivAt_cos (12 * Real.pi * x)).comp x hlin
    have hsum : HasDerivAt (fun y : ℝ ↦ y + (24 * Real.pi)⁻¹ * Real.cos (12 * Real.pi * y))
        (1 + (24 * Real.pi)⁻¹ * (-Real.sin (12 * Real.pi * x) * (12 * Real.pi))) x :=
      (hasDerivAt_id x).add (hcos.const_mul (24 * Real.pi)⁻¹)
    refine hsum.congr_deriv ?_
    field_simp [hpi]
    ring
  have hderiv_ge : ∀ x : ℝ, (1 / 2 : ℝ) ≤ deriv ψ x := fun x ↦ by
    rw [(hderiv x).deriv]
    linarith [Real.sin_le_one (12 * Real.pi * x)]
  have hstrict : StrictMono ψ :=
    strictMono_of_deriv_pos fun x ↦ lt_of_lt_of_le (by norm_num) (hderiv_ge x)
  let f₁ : ℝ → ℝ := fun x ↦ Real.sin (12 * Real.pi * x) * Real.cos (Real.cos (12 * Real.pi * x) / 2)
  let f₂ : ℝ → ℝ := fun x ↦ Real.cos (12 * Real.pi * x) * Real.sin (Real.cos (12 * Real.pi * x) / 2)
  have hdecomp : ∀ x : ℝ, Real.sin (12 * Real.pi * ψ x) = f₁ x + f₂ x := fun x ↦ by
    have harg : 12 * Real.pi * ψ x = 12 * Real.pi * x + Real.cos (12 * Real.pi * x) / 2 := by
      dsimp only [ψ]
      field_simp [hpi]
      ring
    rw [harg, Real.sin_add]
  have hf₁_cont : Continuous f₁ := by fun_prop
  have hf₂_cont : Continuous f₂ := by fun_prop
  have hf₁_zero : ∫ x in (0 : ℝ)..1, f₁ x = 0 := by
    have href : ∀ x : ℝ, f₁ (1 - x) = -f₁ x := fun x ↦ by
      have harg : 12 * Real.pi * (1 - x) = ((6 : ℕ) : ℝ) * (2 * Real.pi) - 12 * Real.pi * x := by
        push_cast; ring
      have hsin : Real.sin (12 * Real.pi * (1 - x)) = -Real.sin (12 * Real.pi * x) := by
        rw [harg, Real.sin_nat_mul_two_pi_sub]
      have hcos : Real.cos (12 * Real.pi * (1 - x)) = Real.cos (12 * Real.pi * x) := by
        rw [harg, Real.cos_nat_mul_two_pi_sub]
      simp only [f₁, hsin, hcos, neg_mul]
    have hcomp := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) f₁ 1
    simp only [sub_self, sub_zero] at hcomp
    have hneg : ∫ x in (0 : ℝ)..1, f₁ (1 - x) = -(∫ x in (0 : ℝ)..1, f₁ x) := by
      simp_rw [href, intervalIntegral.integral_neg]
    linarith
  have hf₂_lb : 1 / (2 * Real.pi) ≤ ∫ x in (0 : ℝ)..1, f₂ x := by
    have hpt : ∀ x : ℝ, 1 / Real.pi * Real.cos (12 * Real.pi * x) ^ 2 ≤ f₂ x := fun x ↦ by
      let c : ℝ := Real.cos (12 * Real.pi * x)
      have hc1 : -1 ≤ c := Real.neg_one_le_cos _
      have hc2 : c ≤ 1 := Real.cos_le_one _
      have hpi2 : 1 ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
      change 1 / Real.pi * c ^ 2 ≤ c * Real.sin (c / 2)
      rcases le_total 0 c with hc_nn | hc_np
      · have hj := Real.mul_le_sin (by linarith) (by linarith : c / 2 ≤ Real.pi / 2)
        calc 1 / Real.pi * c ^ 2 = c * (2 / Real.pi * (c / 2)) := by ring
          _ ≤ c * Real.sin (c / 2) := mul_le_mul_of_nonneg_left hj hc_nn
      · have hj := Real.sin_le_mul (by linarith : -(Real.pi / 2) ≤ c / 2) (by linarith)
        calc 1 / Real.pi * c ^ 2 = c * (2 / Real.pi * (c / 2)) := by ring
          _ ≤ c * Real.sin (c / 2) := mul_le_mul_of_nonpos_left hj hc_np
    have hcos_sq_int : ∫ x in (0 : ℝ)..1, 1 / Real.pi * Real.cos (12 * Real.pi * x) ^ 2 =
        1 / (2 * Real.pi) := by
      let G : ℝ → ℝ := fun x ↦ 1 / Real.pi * (x / 2 + Real.sin (24 * Real.pi * x) / (48 * Real.pi))
      have hG_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt G (1 / Real.pi * Real.cos (12 * Real.pi * x) ^ 2) x := fun x _ ↦ by
        have hlin : HasDerivAt (fun y : ℝ ↦ 24 * Real.pi * y) (24 * Real.pi) x := by
          simpa using (hasDerivAt_id x).const_mul (24 * Real.pi)
        have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (24 * Real.pi * y))
            (Real.cos (24 * Real.pi * x) * (24 * Real.pi)) x :=
          (Real.hasDerivAt_sin (24 * Real.pi * x)).comp x hlin
        have hhalf : HasDerivAt (fun y : ℝ ↦ y / 2) (1 / 2) x := by
          simpa using (hasDerivAt_id x).div_const (2 : ℝ)
        have hd := (hhalf.add (hsin.div_const (48 * Real.pi))).const_mul (1 / Real.pi)
        convert hd using 1
        have hdouble : Real.cos (24 * Real.pi * x) = 2 * Real.cos (12 * Real.pi * x) ^ 2 - 1 := by
          rw [show 24 * Real.pi * x = 2 * (12 * Real.pi * x) by ring, Real.cos_two_mul]
        rw [hdouble]
        field_simp [hpi]
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
      rw [hftc]
      have hsin24 : Real.sin (24 * Real.pi * 1) = 0 := by
        rw [show 24 * Real.pi * 1 = ((24 : ℕ) : ℝ) * Real.pi by push_cast; ring,
          Real.sin_nat_mul_pi]
      dsimp only [G]
      rw [hsin24]
      simp
    rw [← hcos_sq_int]
    exact intervalIntegral.integral_mono zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (hf₂_cont.intervalIntegrable 0 1) hpt
  have hint_eq : ∫ x in (0 : ℝ)..1, Real.sin (12 * Real.pi * ψ x) = ∫ x in (0 : ℝ)..1, f₂ x := by
    simp_rw [hdecomp]
    rw [intervalIntegral.integral_add (hf₁_cont.intervalIntegrable 0 1)
      (hf₂_cont.intervalIntegrable 0 1), hf₁_zero, zero_add]
  have hint_pos : 0 < ∫ x in (0 : ℝ)..1, Real.sin (12 * Real.pi * ψ x) := by
    rw [hint_eq]
    exact lt_of_lt_of_le (div_pos one_pos (mul_pos two_pos Real.pi_pos)) hf₂_lb
  refine ⟨ψ, hsmooth, hstrict, fun x _ ↦ hderiv_ge x, ?_⟩
  rw [abs_of_pos hint_pos, hint_eq]
  have hlt : 2 / (12 * Real.pi * (1 / 2)) < 1 / (2 * Real.pi) := by
    have h1 : 2 / (12 * Real.pi * (1 / 2)) = 1 / (3 * Real.pi) := by
      field_simp [hpi]
      norm_num
    rw [h1]
    exact div_lt_div_of_pos_left one_pos (mul_pos two_pos Real.pi_pos) (by linarith [Real.pi_pos])
  exact hlt.trans_le hf₂_lb

end PaperLib.MeasureTheory
