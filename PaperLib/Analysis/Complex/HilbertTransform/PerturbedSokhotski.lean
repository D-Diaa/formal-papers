module

public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Perturbed Sokhotski--Plemelj Limit Theorem

This module proves quantitative uniform-in-parameter and pointwise perturbed Sokhotski--Plemelj
limit theorems on `ℝ`:

* `Complex.tendstoUniformlyOn_integral_div_perturbed_sokhotski`: uniform convergence on an index set
  `K` of perturbed Cauchy integrals `∫ g_p(s', ε) / ((s_p - s') + ε W_p(s', ε)) ds'` as `ε → 0⁺` to
  `π H(g_{0,p})(s_p) - i π sign(Im W_{0,p}(s_p)) g_{0,p}(s_p)` under uniform compact support,
  Lipschitz, boundedness, and non-vanishing imaginary-part hypotheses;
* `Complex.tendsto_integral_div_perturbed_sokhotski`: pointwise specialization for a single base
  point `s ∈ ℝ` without requiring `|s| ≤ R`.

## Main declarations

* `Complex.tendstoUniformlyOn_integral_div_perturbed_sokhotski`
* `Complex.tendsto_integral_div_perturbed_sokhotski`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Real ContDiff

namespace Complex

section PerturbedSokhotski

private lemma exists_lipschitz_of_hasCompactSupport {u : ℝ → ℂ}
    (hsupp : HasCompactSupport u) (hu : ContDiff ℝ 1 u) :
    ∃ L ≥ (0 : ℝ), ∀ x y : ℝ, ‖u x - u y‖ ≤ L * |x - y| := by
  obtain ⟨L, hL⟩ := (hu.continuous_deriv le_rfl).bounded_above_of_compact_support hsupp.deriv
  refine ⟨max L 0, le_max_right _ _, fun x y ↦ ?_⟩
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ (hu.differentiable one_ne_zero) z) (fun z _ ↦ (hL z).trans (le_max_left _ _))
    convex_univ (mem_univ y) (mem_univ x)

private lemma integrableOn_folded_Ioi {u : ℝ → ℂ} (hsupp : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (s : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (u (s - t) - u (s + t)) / (t : ℂ)) (Ioi (0 : ℝ)) := by
  obtain ⟨R, _, hR⟩ := hsupp.exists_pos_le_norm
  obtain ⟨L, _, hLip⟩ := exists_lipschitz_of_hasCompactSupport hsupp hu
  have hR' : ∀ x : ℝ, R ≤ |x| → u x = 0 :=
    fun x hx ↦ hR x (by simpa [Real.norm_eq_abs] using hx)
  have hcont : ContinuousOn (fun t : ℝ ↦ (u (s - t) - u (s + t)) / (t : ℂ)) (Ioi 0) :=
    (((hu.continuous.comp (continuous_const.sub continuous_id)).sub
      (hu.continuous.comp (continuous_const.add continuous_id))).continuousOn).div
      Complex.continuous_ofReal.continuousOn fun _ ht ↦ Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have hdom : Integrable ((Ioc (0 : ℝ) (|s| + R)).indicator fun _ ↦ 2 * L) :=
    (integrableOn_const (C := 2 * L) (hs := measure_Ioc_lt_top.ne)).integrable_indicator
      measurableSet_Ioc
  refine hdom.integrableOn.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  by_cases htM : t ≤ |s| + R
  · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) (|s| + R) from ⟨ht, htM⟩),
      norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
    have h1 := hLip (s - t) (s + t)
    rw [show s - t - (s + t) = -(2 * t) by ring, abs_neg, abs_of_pos (by positivity)] at h1
    exact (div_le_iff₀ ht).mpr (by linarith)
  · push Not at htM
    have h1 : R ≤ |s - t| := by
      have := abs_sub_abs_le_abs_sub t s; rw [abs_sub_comm, abs_of_pos ht] at this; linarith
    have h2 : R ≤ |s + t| := by
      have := abs_sub_abs_le_abs_sub t (-s)
      rw [sub_neg_eq_add, add_comm, abs_neg, abs_of_pos ht] at this; linarith
    rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) (|s| + R) from fun h ↦ htM.not_ge h.2),
      hR' _ h1, hR' _ h2, sub_self, zero_div, norm_zero]

private lemma abs_clamp_sub_le {R : ℝ} (x y : ℝ) :
    |max (-R) (min R x) - max (-R) (min R y)| ≤ |x - y| := by
  have hstep (a b : ℝ) : max (-R) (min R a) - max (-R) (min R b) ≤ |a - b| := by
    have h1 : min R a - min R b ≤ |a - b| := by
      rcases le_total R a with ha | ha <;> rcases le_total R b with hb | hb <;>
        simp only [min_eq_left, min_eq_right, ha, hb] <;>
        linarith [neg_abs_le (a - b), le_abs_self (a - b)]
    rcases le_total (-R) (min R a) with ha | ha <;> rcases le_total (-R) (min R b) with hb | hb <;>
      simp only [max_eq_left, max_eq_right, ha, hb] <;> linarith [abs_nonneg (a - b)]
  exact abs_le.mpr ⟨by linarith [hstep y x, abs_sub_comm y x], hstep x y⟩

private lemma lipschitz_global_of_support_Icc {f : ℝ → ℂ} {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L)
    (hcont : Continuous f) (hsupp : Function.support f ⊆ Icc (-R) R)
    (hlip : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ‖f x - f y‖ ≤ L * |x - y|) (x y : ℝ) :
    ‖f x - f y‖ ≤ L * |x - y| := by
  have hzero : ∀ z : ℝ, z ∉ Icc (-R) R → f z = 0 := fun _ hz ↦
    Function.notMem_support.mp fun h ↦ hz (hsupp h)
  have hbdry (a d : ℝ) (hd : ∀ δ > (0 : ℝ), a + d * δ ∉ Icc (-R) R) : f a = 0 := by
    by_contra hne
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := a)) ‖f a‖
      (norm_pos_iff.mpr hne)
    have hδ' : 0 < δ / (|d| + 1) := by positivity
    have hlt := hb (show dist (a + d * (δ / (|d| + 1))) a < δ by
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ']
      calc |d| * (δ / (|d| + 1)) = δ * (|d| / (|d| + 1)) := by ring
        _ < δ * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hδ
        _ = δ := mul_one δ)
    rw [hzero _ (hd _ hδ'), dist_zero_left] at hlt; exact lt_irrefl _ hlt
  have hR0 : f R = 0 := hbdry R 1 fun _ hδ hm ↦ by linarith [hm.2]
  have hnegR0 : f (-R) = 0 := hbdry (-R) (-1) fun _ hδ hm ↦ by linarith [hm.1]
  let cl : ℝ → ℝ := fun z ↦ max (-R) (min R z)
  have hcl_mem (z : ℝ) : cl z ∈ Icc (-R) R :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hcl_eq (z : ℝ) : f (cl z) = f z := by
    rcases lt_or_ge z (-R) with h1 | h1
    · rw [show cl z = -R by simp only [cl, min_eq_right (by linarith : z ≤ R), max_eq_left h1.le],
        hnegR0, hzero z fun hm ↦ h1.not_ge hm.1]
    · rcases lt_or_ge R z with h2 | h2
      · rw [show cl z = R by
            simp only [cl, min_eq_left h2.le, max_eq_right (by linarith : -R ≤ R)],
          hR0, hzero z fun hm ↦ h2.not_ge hm.2]
      · rw [show cl z = z by simp only [cl, min_eq_right h2, max_eq_right h1]]
  calc ‖f x - f y‖ = ‖f (cl x) - f (cl y)‖ := by rw [hcl_eq, hcl_eq]
    _ ≤ L * |cl x - cl y| := hlip _ (hcl_mem x) _ (hcl_mem y)
    _ ≤ L * |x - y| := mul_le_mul_of_nonneg_left (abs_clamp_sub_le x y) hL

private lemma norm_integral_symm_split_le {f : ℝ → ℂ} {R₁ η C_in C_out : ℝ}
    (hη : 0 < η) (hη_lt : η < R₁) (hC_out : 0 ≤ C_out)
    (hf : IntervalIntegrable f volume (-R₁) R₁) (hin : ∀ u ∈ uIoc (-η) η, ‖f u‖ ≤ C_in)
    (hout : ∀ u : ℝ, η ≤ |u| → ‖f u‖ ≤ C_out) :
    ‖∫ u in (-R₁)..R₁, f u‖ ≤ C_in * (2 * η) + C_out * (2 * R₁) := by
  have hsub (a b : ℝ) (ha : -R₁ ≤ a) (hb : b ≤ R₁) (hab : a ≤ b) :=
    hf.mono_set (by rw [uIcc_of_le hab, uIcc_of_le (by linarith)]; exact Icc_subset_Icc ha hb)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hsub (-R₁) (-η) le_rfl (by linarith) (by linarith))
    (hsub (-η) R₁ (by linarith) le_rfl (by linarith))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hsub (-η) η (by linarith) (by linarith) (by linarith))
    (hsub η R₁ (by linarith) le_rfl hη_lt.le)
  have hmid : ‖∫ u in (-η)..η, f u‖ ≤ C_in * (2 * η) := by
    simpa [sub_neg_eq_add, abs_of_pos (by linarith : (0 : ℝ) < η + η), two_mul] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := -η) (b := η) hin
  have hside (a b : ℝ) (hab : a ≤ b) (hba : b - a ≤ R₁) (habs : ∀ u ∈ uIoc a b, η ≤ |u|) :
      ‖∫ u in a..b, f u‖ ≤ C_out * R₁ := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      fun u hu ↦ hout u (habs u hu)
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h
    exact h.trans (mul_le_mul_of_nonneg_left hba hC_out)
  have hL := hside (-R₁) (-η) (by linarith) (by linarith) fun _ hu ↦ by
    rw [uIoc_of_le (by linarith)] at hu; rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.2]
  have hR := hside η R₁ hη_lt.le (by linarith) fun _ hu ↦ by
    rw [uIoc_of_le hη_lt.le] at hu; rw [abs_of_pos (hη.trans hu.1)]; exact hu.1.le
  rw [← h1, ← h2, ← add_assoc]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (by linarith)

private lemma integral_symm_inv_add_mul {R₁ ε : ℝ} (hε : 0 < ε) {w : ℂ} (hw : w.im ≠ 0) :
    (∫ u in (-R₁)..R₁, ((u : ℂ) + (ε : ℂ) * w)⁻¹) =
      ((2⁻¹ * Real.log (((R₁ + ε * w.re) ^ 2 + (ε * w.im) ^ 2) /
          ((-R₁ + ε * w.re) ^ 2 + (ε * w.im) ^ 2)) : ℝ) : ℂ) -
        Complex.I * ((Real.arctan ((R₁ + ε * w.re) / (ε * w.im)) -
          Real.arctan ((-R₁ + ε * w.re) / (ε * w.im)) : ℝ) : ℂ) := by
  let a := ε * w.re; let b := ε * w.im
  have hb : b ≠ 0 := mul_ne_zero hε.ne' hw
  have hden_pos (u : ℝ) : 0 < (u + a) ^ 2 + b ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  have hdecomp (u : ℝ) : ((u : ℂ) + (ε : ℂ) * w)⁻¹ =
      (((u + a) / ((u + a) ^ 2 + b ^ 2) : ℝ) : ℂ) -
        Complex.I * ((b / ((u + a) ^ 2 + b ^ 2) : ℝ) : ℂ) := by
    have hden_c : (((u + a) ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hden_pos u).ne'
    rw [show (u : ℂ) + (ε : ℂ) * w = ((u + a : ℝ) : ℂ) + Complex.I * (b : ℂ) by
        apply Complex.ext <;> simp [a, b], inv_eq_iff_eq_inv]
    apply eq_inv_of_mul_eq_one_left; push_cast at hden_c ⊢; field_simp [hden_c]
    linear_combination -((b : ℂ) ^ 2) * Complex.I_sq
  have hre_cont : Continuous fun u : ℝ ↦ (u + a) / ((u + a) ^ 2 + b ^ 2) :=
    (continuous_id.add continuous_const).div (by fun_prop) fun u ↦ (hden_pos u).ne'
  have him_cont : Continuous fun u : ℝ ↦ b / ((u + a) ^ 2 + b ^ 2) :=
    continuous_const.div (by fun_prop) fun u ↦ (hden_pos u).ne'
  have hre_int : (∫ u in (-R₁)..R₁, (u + a) / ((u + a) ^ 2 + b ^ 2)) =
      2⁻¹ * Real.log (((R₁ + a) ^ 2 + b ^ 2) / ((-R₁ + a) ^ 2 + b ^ 2)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦
        ((((by simpa using (((hasDerivAt_id u).add_const a).pow 2).add_const (b ^ 2) :
          HasDerivAt (fun u : ℝ ↦ (u + a) ^ 2 + b ^ 2) (2 * (u + a)) u).log
          (hden_pos u).ne').const_mul (2⁻¹ : ℝ)).congr_deriv (by ring)))
        (hre_cont.intervalIntegrable _ _), ← mul_sub,
      Real.log_div (hden_pos R₁).ne' (hden_pos (-R₁)).ne']
  have him_int : (∫ u in (-R₁)..R₁, b / ((u + a) ^ 2 + b ^ 2)) =
      Real.arctan ((R₁ + a) / b) - Real.arctan ((-R₁ + a) / b) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦
      ((by simpa [div_eq_mul_inv] using ((hasDerivAt_id u).add_const a).div_const b :
        HasDerivAt (fun u : ℝ ↦ (u + a) / b) b⁻¹ u).arctan).congr_deriv (by
        rw [div_pow, one_add_div (pow_ne_zero 2 hb)]; field_simp [hb, (hden_pos u).ne']; ring))
      (him_cont.intervalIntegrable _ _)
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ (((u + a) / ((u + a) ^ 2 + b ^ 2) : ℝ) : ℂ))
      volume (-R₁) R₁ := (Complex.continuous_ofReal.comp hre_cont).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ Complex.I * ((b / ((u + a) ^ 2 + b ^ 2) : ℝ) : ℂ))
      volume (-R₁) R₁ :=
    (continuous_const.mul (Complex.continuous_ofReal.comp him_cont)).intervalIntegrable _ _
  rw [intervalIntegral.integral_congr fun u _ ↦ hdecomp u, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, hre_int, him_int]

private lemma tendstoUniformly_integral_symm_inv_add_mul {R₁ M_W c₀ : ℝ}
    (hR₁ : 0 < R₁) (hMW : 0 ≤ M_W) (hc₀ : 0 < c₀) :
    ∀ γ > (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ w : ℂ, ‖w‖ ≤ M_W → c₀ / 2 ≤ |w.im| →
      ‖(∫ u in (-R₁)..R₁, ((u : ℂ) + (ε : ℂ) * w)⁻¹) -
        (-Complex.I * (Real.pi : ℂ) * (Real.sign w.im : ℂ))‖ < γ := by
  intro γ hγ
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp
    (continuousAt_const.mul (Real.continuousAt_log one_ne_zero) :
      ContinuousAt (fun x : ℝ ↦ 2⁻¹ * Real.log x) 1) (γ / 2) (by positivity)
  have hatan : Tendsto (fun x : ℝ ↦ Real.pi - 2 * Real.arctan x) atTop (𝓝 0) := by
    simpa [show Real.pi - 2 * (Real.pi / 2) = 0 by ring] using
      (tendsto_const_nhds (x := Real.pi)).sub
        ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).const_mul 2)
  obtain ⟨A₀, hA₀⟩ :=
    (Metric.tendsto_nhds.mp hatan (γ / 2) (by positivity)).exists_forall_of_atTop
  let ε₁ := min (R₁ / (2 * (M_W + 1)))
    (min (δ * R₁ / (16 * (M_W + 1))) (R₁ / ((max A₀ 0 + 2) * (M_W + 1))))
  have hε₁ : 0 < ε₁ := lt_min (by positivity) (lt_min (by positivity)
    (by have : 0 ≤ max A₀ 0 := le_max_right _ _; positivity))
  filter_upwards [Ioo_mem_nhdsGT hε₁] with ε ⟨hε0, hε1⟩ w hw_bd hw_im
  have hw_im_ne : w.im ≠ 0 := abs_pos.mp ((by positivity : (0 : ℝ) < c₀ / 2).trans_le hw_im)
  have hw_re_bd : |w.re| ≤ M_W := (Complex.abs_re_le_norm w).trans hw_bd
  have hw_im_bd : |w.im| ≤ M_W := (Complex.abs_im_le_norm w).trans hw_bd
  rw [integral_symm_inv_add_mul hε0 hw_im_ne]
  have hε_a : ε ≤ R₁ / (2 * (M_W + 1)) := hε1.le.trans (min_le_left _ _)
  have hε_b : ε < δ * R₁ / (16 * (M_W + 1)) :=
    hε1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_c : ε ≤ R₁ / ((max A₀ 0 + 2) * (M_W + 1)) :=
    hε1.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hlog_lt : |2⁻¹ * Real.log (((R₁ + ε * w.re) ^ 2 + (ε * w.im) ^ 2) /
      ((-R₁ + ε * w.re) ^ 2 + (ε * w.im) ^ 2))| < γ / 2 := by
    let num := (R₁ + ε * w.re) ^ 2 + (ε * w.im) ^ 2
    let den := (-R₁ + ε * w.re) ^ 2 + (ε * w.im) ^ 2
    have hre_small : |ε * w.re| ≤ R₁ / 2 := by
      rw [abs_mul, abs_of_pos hε0]
      nlinarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M_W + 1))).mp hε_a]
    have hden_ge : (R₁ / 2) ^ 2 ≤ den := by
      have h1 : R₁ / 2 ≤ |-R₁ + ε * w.re| := by
        rw [abs_of_nonpos (by linarith [(abs_le.mp hre_small).2])]
        linarith [(abs_le.mp hre_small).2]
      have h2 : (R₁ / 2) ^ 2 ≤ (-R₁ + ε * w.re) ^ 2 := by
        rw [← sq_abs (-R₁ + ε * w.re)]; nlinarith [abs_nonneg (-R₁ + ε * w.re)]
      linarith [sq_nonneg (ε * w.im)]
    have hden_pos : 0 < den := lt_of_lt_of_le (by positivity) hden_ge
    have hdiff : |num / den - 1| < δ := by
      rw [show num / den - 1 = 4 * R₁ * ε * w.re / den by
        simp only [num, den]; field_simp [hden_pos.ne']; ring, abs_div, abs_of_pos hden_pos,
        abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos hR₁, abs_of_pos hε0]
      calc 4 * R₁ * ε * |w.re| / den
          ≤ 4 * R₁ * ε * (M_W + 1) / (R₁ / 2) ^ 2 :=
            div_le_div₀ (by positivity) (by gcongr; linarith) (by positivity) hden_ge
        _ = 16 * (M_W + 1) * ε / R₁ := by field_simp [hR₁.ne']; ring
        _ < δ := (div_lt_iff₀ hR₁).mpr
            (by linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * (M_W + 1))).mp hε_b])
    simpa [Real.dist_eq, Real.log_one] using hδ (show dist (num / den) 1 < δ by
      simpa [Real.dist_eq] using hdiff)
  let A := (R₁ - ε * (M_W + 1)) / (ε * (M_W + 1))
  have hA_bound : Real.pi - 2 * Real.arctan A < γ / 2 := by
    have hA_ge : max A₀ 0 ≤ A := (le_div_iff₀ (by positivity)).mpr <| by
      nlinarith [(le_div_iff₀ (by positivity : (0 : ℝ) < (max A₀ 0 + 2) * (M_W + 1))).mp hε_c,
        le_max_right A₀ 0]
    have h0 := hA₀ _ ((le_max_left A₀ 0).trans hA_ge)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by linarith [Real.arctan_lt_pi_div_two A])] at h0
  have hatan_lt : |Real.arctan ((R₁ + ε * w.re) / (ε * w.im)) -
      Real.arctan ((-R₁ + ε * w.re) / (ε * w.im)) - Real.pi * Real.sign w.im| < γ / 2 := by
    have hnum_pos : 0 ≤ R₁ - ε * (M_W + 1) := by
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M_W + 1))).mp hε_a]
    have hre1 : R₁ - ε * (M_W + 1) ≤ R₁ + ε * w.re := by nlinarith [(abs_le.mp hw_re_bd).1]
    have hre2 : R₁ - ε * (M_W + 1) ≤ R₁ - ε * w.re := by nlinarith [(abs_le.mp hw_re_bd).2]
    have habs_pos : 0 < ε * |w.im| := mul_pos hε0 (abs_pos.mpr hw_im_ne)
    have hle_im : ε * |w.im| ≤ ε * (M_W + 1) := by nlinarith
    have ha1 := Real.arctan_mono (div_le_div₀ (hnum_pos.trans hre1) hre1 habs_pos hle_im)
    have ha2 : Real.arctan ((-R₁ + ε * w.re) / (ε * |w.im|)) ≤ -Real.arctan A := by
      rw [← Real.arctan_neg]; refine Real.arctan_mono ?_
      rw [show (-R₁ + ε * w.re) / (ε * |w.im|) = -((R₁ - ε * w.re) / (ε * |w.im|)) by ring,
        neg_le_neg_iff]
      exact div_le_div₀ (hnum_pos.trans hre2) hre2 habs_pos hle_im
    have hsym : |Real.arctan ((R₁ + ε * w.re) / (ε * w.im)) -
        Real.arctan ((-R₁ + ε * w.re) / (ε * w.im)) - Real.pi * Real.sign w.im| =
      |Real.arctan ((R₁ + ε * w.re) / (ε * |w.im|)) -
        Real.arctan ((-R₁ + ε * w.re) / (ε * |w.im|)) - Real.pi| := by
      rcases hw_im_ne.lt_or_gt with hneg | hpos
      · rw [Real.sign_of_neg hneg, abs_of_neg hneg, mul_neg_one, sub_neg_eq_add,
          show (R₁ + ε * w.re) / (ε * -w.im) = -((R₁ + ε * w.re) / (ε * w.im)) by ring,
          show (-R₁ + ε * w.re) / (ε * -w.im) = -((-R₁ + ε * w.re) / (ε * w.im)) by ring,
          Real.arctan_neg, Real.arctan_neg, ← abs_neg]; congr 1; ring
      · rw [Real.sign_of_pos hpos, abs_of_pos hpos, mul_one]
    rw [hsym, abs_lt]
    constructor <;> linarith [Real.arctan_lt_pi_div_two ((R₁ + ε * w.re) / (ε * |w.im|)),
      Real.neg_pi_div_two_lt_arctan ((-R₁ + ε * w.re) / (ε * |w.im|))]
  rw [show ((2⁻¹ * Real.log (((R₁ + ε * w.re) ^ 2 + (ε * w.im) ^ 2) /
          ((-R₁ + ε * w.re) ^ 2 + (ε * w.im) ^ 2)) : ℝ) : ℂ) -
        Complex.I * ((Real.arctan ((R₁ + ε * w.re) / (ε * w.im)) -
          Real.arctan ((-R₁ + ε * w.re) / (ε * w.im)) : ℝ) : ℂ) -
        -Complex.I * (Real.pi : ℂ) * (Real.sign w.im : ℂ) =
      ((2⁻¹ * Real.log (((R₁ + ε * w.re) ^ 2 + (ε * w.im) ^ 2) /
          ((-R₁ + ε * w.re) ^ 2 + (ε * w.im) ^ 2)) : ℝ) : ℂ) -
        Complex.I * ((Real.arctan ((R₁ + ε * w.re) / (ε * w.im)) -
          Real.arctan ((-R₁ + ε * w.re) / (ε * w.im)) - Real.pi * Real.sign w.im : ℝ) : ℂ) by
    push_cast; ring]
  refine (norm_sub_le _ _).trans_lt ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]; linarith

private lemma norm_add_mul_ge_of_lipschitz {M_W L_W c₀ ε : ℝ} (hMW : 0 ≤ M_W) (hLW : 0 ≤ L_W)
    (hc₀ : 0 < c₀) (hε0 : 0 < ε) (hε1 : ε ≤ c₀ / (8 * (M_W + 1) * (L_W + 1)))
    {w w' : ℂ} {u : ℝ} (hw'_bd : ‖w'‖ ≤ M_W) (hw_im : c₀ / 2 ≤ |w.im|)
    (hlip : ‖w' - w‖ ≤ L_W * |u|) :
    min (1 / 2) (c₀ / (8 * (M_W + 1))) * |u| ≤ ‖(u : ℂ) + (ε : ℂ) * w'‖ ∧
      min (1 / 2) (c₀ / (8 * (M_W + 1))) * ε ≤ ‖(u : ℂ) + (ε : ℂ) * w'‖ := by
  let κ := min (1 / 2 : ℝ) (c₀ / (8 * (M_W + 1)))
  rcases le_or_gt (2 * ε * (M_W + 1)) |u| with hbig | hsmall
  · have hnorm : (1 / 2 : ℝ) * |u| ≤ ‖(u : ℂ) + (ε : ℂ) * w'‖ := by
      have htri := norm_sub_norm_le (u : ℂ) (-((ε : ℂ) * w'))
      rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hε0.le] at htri; nlinarith
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg u)).trans hnorm,
      (by nlinarith [min_le_left (1 / 2 : ℝ) (c₀ / (8 * (M_W + 1))), hε0, hMW] :
        κ * ε ≤ (1 / 2 : ℝ) * |u|).trans hnorm⟩
  · have hdiff : ‖w' - w‖ ≤ c₀ / 4 := by
      have h1 : ε * (M_W + 1) * L_W ≤ c₀ / 8 := by
        nlinarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (M_W + 1) * (L_W + 1))).mp hε1,
          mul_nonneg hε0.le (by positivity : (0 : ℝ) ≤ M_W + 1)]
      exact hlip.trans ((mul_le_mul_of_nonneg_left hsmall.le hLW).trans (by linarith))
    have hw'_im : c₀ / 4 ≤ |w'.im| := by
      have h1 := abs_sub_abs_le_abs_sub w.im w'.im; rw [abs_sub_comm] at h1
      have h2 : |w'.im - w.im| ≤ ‖w' - w‖ := Complex.sub_im w' w ▸ Complex.abs_im_le_norm (w' - w)
      linarith
    have hnorm : (c₀ / 4) * ε ≤ ‖(u : ℂ) + (ε : ℂ) * w'‖ := by
      have h1 := Complex.abs_im_le_norm ((u : ℂ) + (ε : ℂ) * w')
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_im,
        Complex.ofReal_re, zero_mul, add_zero, abs_mul, abs_of_pos hε0] at h1; nlinarith
    refine ⟨?_, (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)) hε0.le).trans hnorm⟩
    calc κ * |u| ≤ (c₀ / (8 * (M_W + 1))) * (2 * ε * (M_W + 1)) :=
          mul_le_mul (min_le_right _ _) hsmall.le (abs_nonneg u) (by positivity)
      _ = (c₀ / 4) * ε := by field_simp [(by positivity : (0 : ℝ) < M_W + 1).ne']; ring
      _ ≤ ‖(u : ℂ) + (ε : ℂ) * w'‖ := hnorm

private lemma pi_mul_hilbertTransformPV_eq_intervalIntegral {g₀ : ℝ → ℂ} {R R₀ s : ℝ}
    (hR : 0 < R) (hs : |s| ≤ R₀) (hg₀_c1 : ContDiff ℝ 1 g₀)
    (hg₀_supp : Function.support g₀ ⊆ Icc (-R) R) :
    (Real.pi : ℂ) * hilbertTransformPV g₀ s =
      ∫ u in (-(R + R₀ + 1))..(R + R₀ + 1), (g₀ (s - u) - g₀ s) / (u : ℂ) := by
  let R₁ := R + R₀ + 1; have hR₁ : 0 < R₁ := by linarith [abs_nonneg s]
  have hsupp_c : HasCompactSupport g₀ :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hg₀_supp
  obtain ⟨L, hL0, hLip⟩ := exists_lipschitz_of_hasCompactSupport hsupp_c hg₀_c1
  rw [hilbertTransformPV_eq_folded_integral hsupp_c hg₀_c1 s, ← mul_assoc,
    mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul]
  have hint_all := integrableOn_folded_Ioi hsupp_c hg₀_c1 s
  have hzero_tail : ∀ t ∈ Ioi R₁, (g₀ (s - t) - g₀ (s + t)) / (t : ℂ) = 0 := fun t ht ↦ by
    have h1 : s - t ∉ Icc (-R) R := fun hm ↦ by
      linarith [hm.1, neg_abs_le s, le_abs_self s, mem_Ioi.mp ht]
    have h2 : s + t ∉ Icc (-R) R := fun hm ↦ by
      linarith [hm.2, neg_abs_le s, le_abs_self s, mem_Ioi.mp ht]
    rw [Function.notMem_support.mp fun h ↦ h1 (hg₀_supp h),
      Function.notMem_support.mp fun h ↦ h2 (hg₀_supp h), sub_self, zero_div]
  rw [(Ioc_union_Ioi_eq_Ioi hR₁.le).symm,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_all.mono_set Ioc_subset_Ioi_self) (hint_all.mono_set (Ioi_subset_Ioi hR₁.le)),
    setIntegral_eq_zero_of_forall_eq_zero hzero_tail, add_zero,
    ← intervalIntegral.integral_of_le hR₁.le]
  have hLip_int (a b : ℝ) : IntervalIntegrable (fun u : ℝ ↦ (g₀ (s - u) - g₀ s) / (u : ℂ))
      volume a b :=
    (intervalIntegrable_const (c := L)).mono_fun
      ((((hg₀_c1.continuous.comp (continuous_const.sub continuous_id)).sub
        continuous_const).measurable.div Complex.continuous_ofReal.measurable).aestronglyMeasurable)
      (.of_forall fun u ↦ by
        dsimp only; rcases eq_or_ne u 0 with rfl | hu0
        · simp
        · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hL0,
            div_le_iff₀ (abs_pos.mpr hu0)]
          simpa [sub_sub_cancel_left, abs_neg] using hLip (s - u) s)
  have hLip_int2 : IntervalIntegrable (fun t : ℝ ↦ (g₀ s - g₀ (s + t)) / (t : ℂ)) volume 0 R₁ :=
    (intervalIntegrable_const (c := L)).mono_fun
      (((continuous_const.sub (hg₀_c1.continuous.comp
        (continuous_const.add continuous_id))).measurable.div
        Complex.continuous_ofReal.measurable).aestronglyMeasurable)
      (.of_forall fun t ↦ by
        dsimp only; rcases eq_or_ne t 0 with rfl | ht0
        · simp
        · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hL0,
            div_le_iff₀ (abs_pos.mpr ht0)]
          simpa [sub_add_cancel_left, abs_neg] using hLip s (s + t))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hLip_int (-R₁) 0) (hLip_int 0 R₁)]
  have hneg : (∫ u in (-R₁)..(0 : ℝ), (g₀ (s - u) - g₀ s) / (u : ℂ)) =
      ∫ t in (0 : ℝ)..R₁, (g₀ s - g₀ (s + t)) / (t : ℂ) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun u : ℝ ↦ (g₀ (s - u) - g₀ s) / (u : ℂ)) (a := (0 : ℝ)) (b := R₁)
    rw [neg_zero] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun _ _ ↦ by
      simp only [sub_neg_eq_add, Complex.ofReal_neg]; ring
  rw [hneg, ← intervalIntegral.integral_add hLip_int2 (hLip_int 0 R₁)]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

private lemma norm_sokhotski_diff_integral_lt {R R₀ M_g L_g M_W κ ε γ η s : ℝ}
    (hR : 0 < R) (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g) (hMW : 0 ≤ M_W) (hκ : 0 < κ) (hε0 : 0 < ε)
    (hγ : 0 < γ) (hη : 0 < η) (hη_lt : η < R + R₀ + 1) (hs : |s| ≤ R₀)
    (hη_near : (L_g / κ + L_g) * (2 * η) ≤ γ / 4)
    (hε_I2 : ε < γ * κ * η ^ 2 / (32 * (R + R₀ + 1) * (M_g * M_W + 1)))
    {g g₀ Wt : ℝ → ℂ} (hg₀_c1 : ContDiff ℝ 1 g₀)
    (hg₀_supp : Function.support g₀ ⊆ Icc (-R) R) (hg₀_bd : ∀ x, ‖g₀ x‖ ≤ M_g)
    (hg₀_lip : ∀ x y, ‖g₀ x - g₀ y‖ ≤ L_g * |x - y|)
    (hg_diff : ∀ x, ‖g x - g₀ x‖ < γ * κ * η / (32 * (R + R₀ + 1)))
    (hWt_bd : ∀ x, ‖Wt x‖ ≤ M_W) (hden_Wt : ∀ u : ℝ, κ * |u| ≤ ‖(u : ℂ) + (ε : ℂ) * Wt (s - u)‖ ∧
      κ * ε ≤ ‖(u : ℂ) + (ε : ℂ) * Wt (s - u)‖)
    (hf₂_bound : ∀ u : ℝ, ‖(g (s - u) - g s) / ((u : ℂ) + (ε : ℂ) * Wt (s - u))‖ ≤ L_g / κ)
    (hf₂_int : IntervalIntegrable
      (fun u : ℝ ↦ (g (s - u) - g s) / ((u : ℂ) + (ε : ℂ) * Wt (s - u)))
      volume (-(R + R₀ + 1)) (R + R₀ + 1)) :
    ‖(∫ u in (-(R + R₀ + 1))..(R + R₀ + 1),
        (g (s - u) - g s) / ((u : ℂ) + (ε : ℂ) * Wt (s - u))) -
      (Real.pi : ℂ) * hilbertTransformPV g₀ s‖ < γ / 2 := by
  let R₁ := R + R₀ + 1; have hR₁ : 0 < R₁ := by linarith [abs_nonneg s]
  rw [pi_mul_hilbertTransformPV_eq_intervalIntegral hR hs hg₀_c1 hg₀_supp]
  let f₀ : ℝ → ℂ := fun u ↦ (g₀ (s - u) - g₀ s) / (u : ℂ)
  have hf₀_bd (u : ℝ) : ‖f₀ u‖ ≤ L_g := by
    rcases eq_or_ne u 0 with rfl | hu0
    · simp [f₀, hLg]
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (abs_pos.mpr hu0)]
      simpa [sub_sub_cancel_left, abs_neg] using hg₀_lip (s - u) s
  have hf₀_int : IntervalIntegrable f₀ volume (-R₁) R₁ :=
    (intervalIntegrable_const (c := L_g)).mono_fun
      ((((hg₀_c1.continuous.comp (continuous_const.sub continuous_id)).sub
        continuous_const).measurable.div Complex.continuous_ofReal.measurable).aestronglyMeasurable)
      (.of_forall fun u ↦ by dsimp only; rw [Real.norm_of_nonneg hLg]; exact hf₀_bd u)
  rw [← intervalIntegral.integral_sub hf₂_int hf₀_int]
  have hbd2 := norm_integral_symm_split_le hη hη_lt (by positivity) (hf₂_int.sub hf₀_int)
    (fun u _ ↦ (norm_sub_le _ _).trans (add_le_add (hf₂_bound u) (hf₀_bd u)))
    (C_out := 2 * (γ * κ * η / (32 * R₁)) / (κ * η) + 2 * M_g * M_W * ε / (κ * η ^ 2))
    fun u hu ↦ by
      have hne1 := norm_pos_iff.mp ((mul_pos hκ hε0).trans_le (hden_Wt u).2)
      have hne2 := Complex.ofReal_ne_zero.mpr (abs_pos.mp (hη.trans_le hu))
      rw [show (g (s - u) - g s) / ((u : ℂ) + (ε : ℂ) * Wt (s - u)) - f₀ u =
          ((g (s - u) - g₀ (s - u)) - (g s - g₀ s)) / ((u : ℂ) + (ε : ℂ) * Wt (s - u)) +
          (g₀ (s - u) - g₀ s) * (-((ε : ℂ) * Wt (s - u)) /
            ((u : ℂ) * ((u : ℂ) + (ε : ℂ) * Wt (s - u)))) by
        simp only [f₀]; field_simp [hne1, hne2]; ring]
      have hden_ge : κ * η ≤ ‖(u : ℂ) + (ε : ℂ) * Wt (s - u)‖ :=
        (mul_le_mul_of_nonneg_left hu hκ.le).trans (hden_Wt u).1
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_div]
        exact div_le_div₀ (by positivity)
          (by linarith [norm_sub_le (g (s - u) - g₀ (s - u)) (g s - g₀ s),
            hg_diff (s - u), hg_diff s]) (mul_pos hκ hη) hden_ge
      · rw [norm_mul, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg hε0.le, Real.norm_eq_abs, ← mul_div_assoc]
        have hg0_2 : ‖g₀ (s - u) - g₀ s‖ ≤ 2 * M_g := by
          linarith [norm_sub_le (g₀ (s - u)) (g₀ s), hg₀_bd (s - u), hg₀_bd s]
        have hprod : κ * η ^ 2 ≤ |u| * ‖(u : ℂ) + (ε : ℂ) * Wt (s - u)‖ := by
          calc κ * η ^ 2 = η * (κ * η) := by ring
            _ ≤ _ := mul_le_mul hu hden_ge (by positivity) (abs_nonneg u)
        calc ‖g₀ (s - u) - g₀ s‖ * (ε * ‖Wt (s - u)‖) /
              (|u| * ‖(u : ℂ) + (ε : ℂ) * Wt (s - u)‖)
            ≤ (2 * M_g) * (ε * M_W) / (κ * η ^ 2) :=
              div_le_div₀ (by positivity) (mul_le_mul hg0_2
                (mul_le_mul_of_nonneg_left (hWt_bd _) hε0.le) (by positivity) (by positivity))
                (by positivity) hprod
          _ = 2 * M_g * M_W * ε / (κ * η ^ 2) := by ring
  have hp_out1 : (2 * (γ * κ * η / (32 * R₁)) / (κ * η)) * (2 * R₁) = γ / 8 := by
    field_simp [hκ.ne', hη.ne', hR₁.ne']; ring
  have hp_out2 : (2 * M_g * M_W * ε / (κ * η ^ 2)) * (2 * R₁) < γ / 8 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 32 * R₁ * (M_g * M_W + 1))).mp hε_I2
    rw [show (2 * M_g * M_W * ε / (κ * η ^ 2)) * (2 * R₁) =
      (4 * M_g * M_W * R₁ * ε) / (κ * η ^ 2) by field_simp [hκ.ne', hη.ne']; ring,
      div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hε0 hR₁]
  linarith

private lemma norm_sokhotski_pert_integral_lt {R₁ M_g L_W κ ε γ η s : ℝ}
    (hR₁ : 0 < R₁) (hMg : 0 ≤ M_g) (hLW : 0 ≤ L_W) (hκ : 0 < κ) (hε0 : 0 < ε) (hη : 0 < η)
    (hη_lt : η < R₁) (hη_pert : (8 * M_g * L_W / κ ^ 2) * η ≤ γ / 8)
    (hε_I3 : ε < γ * κ ^ 2 * η / (64 * R₁ * (M_g * L_W + 1)))
    {gs ws : ℂ} {Wt : ℝ → ℂ} (hgs : ‖gs‖ ≤ M_g) (hWt_lip : ∀ x, ‖Wt x - ws‖ ≤ L_W * |x - s|)
    (hmeas_Wt_u : AEStronglyMeasurable (fun u : ℝ ↦ Wt (s - u)) volume)
    (hden_Wt : ∀ u : ℝ, κ * |u| ≤ ‖(u : ℂ) + (ε : ℂ) * Wt (s - u)‖ ∧
      κ * ε ≤ ‖(u : ℂ) + (ε : ℂ) * Wt (s - u)‖)
    (hden_ws : ∀ u : ℝ, κ * |u| ≤ ‖(u : ℂ) + (ε : ℂ) * ws‖ ∧
      κ * ε ≤ ‖(u : ℂ) + (ε : ℂ) * ws‖) :
    IntervalIntegrable (fun u : ℝ ↦ gs * ((ε : ℂ) * (ws - Wt (s - u)) /
        (((u : ℂ) + (ε : ℂ) * Wt (s - u)) * ((u : ℂ) + (ε : ℂ) * ws)))) volume (-R₁) R₁ ∧
      ‖∫ u in (-R₁)..R₁, gs * ((ε : ℂ) * (ws - Wt (s - u)) /
        (((u : ℂ) + (ε : ℂ) * Wt (s - u)) * ((u : ℂ) + (ε : ℂ) * ws)))‖ < γ / 4 := by
  let f₃ : ℝ → ℂ := fun u ↦ gs * ((ε : ℂ) * (ws - Wt (s - u)) /
    (((u : ℂ) + (ε : ℂ) * Wt (s - u)) * ((u : ℂ) + (ε : ℂ) * ws)))
  have hf₃_bound (u : ℝ) : ‖f₃ u‖ ≤ (4 * M_g * L_W / κ ^ 2) * (ε / (|u| + ε)) := by
    have hprod : (κ / 2) ^ 2 * (|u| + ε) ^ 2 ≤
        ‖(u : ℂ) + (ε : ℂ) * Wt (s - u)‖ * ‖(u : ℂ) + (ε : ℂ) * ws‖ := by
      calc (κ / 2) ^ 2 * (|u| + ε) ^ 2 = ((κ / 2) * (|u| + ε)) * ((κ / 2) * (|u| + ε)) := by ring
        _ ≤ _ := mul_le_mul (by linarith [(hden_Wt u).1, (hden_Wt u).2])
            (by linarith [(hden_ws u).1, (hden_ws u).2]) (by positivity) (norm_nonneg _)
    have hnum : ‖gs‖ * (ε * ‖ws - Wt (s - u)‖) ≤ M_g * (ε * (L_W * |u|)) :=
      mul_le_mul hgs (mul_le_mul_of_nonneg_left
        (by rw [norm_sub_rev]; simpa [sub_sub_cancel_left, abs_neg] using hWt_lip (s - u))
        hε0.le) (by positivity) hMg
    have hue : 0 < |u| + ε := by linarith [abs_nonneg u]
    simp only [f₃, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    calc ‖gs‖ * (ε * ‖ws - Wt (s - u)‖ /
          (‖(u : ℂ) + (ε : ℂ) * Wt (s - u)‖ * ‖(u : ℂ) + (ε : ℂ) * ws‖))
        = ‖gs‖ * (ε * ‖ws - Wt (s - u)‖) /
          (‖(u : ℂ) + (ε : ℂ) * Wt (s - u)‖ * ‖(u : ℂ) + (ε : ℂ) * ws‖) := by ring
      _ ≤ (M_g * (ε * (L_W * |u|))) / ((κ / 2) ^ 2 * (|u| + ε) ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hprod
      _ = (4 * M_g * L_W / κ ^ 2) * (ε / (|u| + ε)) * (|u| / (|u| + ε)) := by
          field_simp [hκ.ne', hue.ne']; ring
      _ ≤ (4 * M_g * L_W / κ ^ 2) * (ε / (|u| + ε)) :=
          mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ (by linarith) hue.le)
  have hf₃_meas : AEStronglyMeasurable f₃ volume := by
    have h1 : AEStronglyMeasurable (fun u : ℝ ↦ (ε : ℂ) * (ws - Wt (s - u))) volume :=
      aestronglyMeasurable_const.mul (aestronglyMeasurable_const.sub hmeas_Wt_u)
    have h2 : AEStronglyMeasurable
        (fun u : ℝ ↦ ((u : ℂ) + (ε : ℂ) * Wt (s - u)) * ((u : ℂ) + (ε : ℂ) * ws)) volume :=
      (Complex.continuous_ofReal.aestronglyMeasurable.add
        (aestronglyMeasurable_const.mul hmeas_Wt_u)).mul
        (Complex.continuous_ofReal.add continuous_const).aestronglyMeasurable
    have h3 : AEStronglyMeasurable
        (fun u : ℝ ↦ gs * (((ε : ℂ) * (ws - Wt (s - u))) *
          (((u : ℂ) + (ε : ℂ) * Wt (s - u)) * ((u : ℂ) + (ε : ℂ) * ws))⁻¹)) volume :=
      aestronglyMeasurable_const.mul (h1.mul h2.aemeasurable.inv.aestronglyMeasurable)
    exact h3.congr (.of_forall fun _ ↦ by simp only [f₃, div_eq_mul_inv])
  have hf₃_le (u : ℝ) : ‖f₃ u‖ ≤ 4 * M_g * L_W / κ ^ 2 :=
    (hf₃_bound u).trans (mul_le_of_le_one_right (by positivity)
      (div_le_one_of_le₀ (by linarith [abs_nonneg u]) (by linarith [abs_nonneg u])))
  have hf₃_int : IntervalIntegrable f₃ volume (-R₁) R₁ :=
    (intervalIntegrable_const (c := 4 * M_g * L_W / κ ^ 2)).mono_fun hf₃_meas.restrict
      (.of_forall fun u ↦ by dsimp only; rw [Real.norm_of_nonneg (by positivity)]; exact hf₃_le u)
  refine ⟨hf₃_int, ?_⟩
  have hbd3 := norm_integral_symm_split_le hη hη_lt (by positivity) hf₃_int (fun u _ ↦ hf₃_le u)
    (fun u hu ↦ (hf₃_bound u).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hε0.le hη (by linarith)) (by positivity)))
  have hp2 : (4 * M_g * L_W / κ ^ 2) * (ε / η) * (2 * R₁) < γ / 8 := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 64 * R₁ * (M_g * L_W + 1))).mp hε_I3
    rw [show (4 * M_g * L_W / κ ^ 2) * (ε / η) * (2 * R₁) =
      (8 * M_g * L_W * R₁ * ε) / (κ ^ 2 * η) by field_simp [hκ.ne', hη.ne']; ring,
      div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hε0 hR₁]
  have hp1 : 4 * M_g * L_W / κ ^ 2 * (2 * η) ≤ γ / 8 := by
    rw [show 4 * M_g * L_W / κ ^ 2 * (2 * η) = (8 * M_g * L_W / κ ^ 2) * η by ring]
    exact hη_pert
  linarith

private lemma norm_perturbed_sokhotski_pointwise_lt {R R₀ M_g L_g M_W L_W c₀ ε γ η s : ℝ}
    (hR : 0 < R) (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g) (hMW : 0 ≤ M_W) (hLW : 0 ≤ L_W) (hc₀ : 0 < c₀)
    (hε0 : 0 < ε) (hγ : 0 < γ) (hη : 0 < η) (hη_lt : η < R + R₀ + 1) (hs : |s| ≤ R₀)
    (hε_lip : ε ≤ c₀ / (8 * (M_W + 1) * (L_W + 1)))
    (hη_near : (2 * (L_g / min (1 / 2) (c₀ / (8 * (M_W + 1))) + L_g) +
      8 * M_g * L_W / (min (1 / 2) (c₀ / (8 * (M_W + 1)))) ^ 2) * η ≤ γ / 8)
    (hε_I3 : ε < γ * (min (1 / 2) (c₀ / (8 * (M_W + 1)))) ^ 2 * η /
      (64 * (R + R₀ + 1) * (M_g * L_W + 1)))
    (hε_I2 : ε < γ * min (1 / 2) (c₀ / (8 * (M_W + 1))) * η ^ 2 /
      (32 * (R + R₀ + 1) * (M_g * M_W + 1)))
    {g g₀ W W₀ : ℝ → ℂ} (hg_supp : Function.support g ⊆ Icc (-R) R) (hg_cont : Continuous g)
    (hg_lip : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, ‖g x - g y‖ ≤ L_g * |x - y|)
    (hg_bd : ∀ x ∈ Icc (-R) R, ‖g x‖ ≤ M_g)
    (hg_diff_Icc : ∀ x ∈ Icc (-R) R, ‖g x - g₀ x‖ < min (γ / (8 * (Real.pi + 1)))
      (γ * min (1 / 2) (c₀ / (8 * (M_W + 1))) * η / (32 * (R + R₀ + 1))))
    (hg₀_c1 : ContDiff ℝ 1 g₀) (hg₀_supp : Function.support g₀ ⊆ Icc (-R) R)
    (hg₀_bd : ∀ x, ‖g₀ x‖ ≤ M_g) (hg₀_lip : ∀ x y, ‖g₀ x - g₀ y‖ ≤ L_g * |x - y|)
    (hW_cont : ContinuousOn W (Icc (-max R R₀) (max R R₀)))
    (hW_bd : ∀ x ∈ Icc (-max R R₀) (max R R₀), ‖W x‖ ≤ M_W)
    (hW_lip : ∀ x ∈ Icc (-max R R₀) (max R R₀), ∀ y ∈ Icc (-max R R₀) (max R R₀),
      ‖W x - W y‖ ≤ L_W * |x - y|)
    (hW_s_close : ‖W s - W₀ s‖ < c₀ / 2) (hW₀_im : c₀ ≤ |(W₀ s).im|)
    (hI1 : ∀ w : ℂ, ‖w‖ ≤ M_W → c₀ / 2 ≤ |w.im| →
      ‖(∫ u in (-(R + R₀ + 1))..(R + R₀ + 1), ((u : ℂ) + (ε : ℂ) * w)⁻¹) -
        (-Complex.I * (Real.pi : ℂ) * (Real.sign w.im : ℂ))‖ < γ / (8 * (M_g + 1))) :
    ‖(∫ s' : ℝ, g s' / (((s - s' : ℝ) : ℂ) + (ε : ℂ) * W s')) -
      ((Real.pi : ℂ) * hilbertTransformPV g₀ s -
        Complex.I * (Real.pi : ℂ) * (Real.sign (W₀ s).im : ℂ) * g₀ s)‖ < γ := by
  let R₁ := R + R₀ + 1; have hR₁ : 0 < R₁ := by linarith [abs_nonneg s]
  let κ := min (1 / 2 : ℝ) (c₀ / (8 * (M_W + 1)))
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  have hη_near' : (2 * (L_g / κ + L_g) + 8 * M_g * L_W / κ ^ 2) * η ≤ γ / 8 := hη_near
  have hsp_W : s ∈ Icc (-max R R₀) (max R R₀) := abs_le.mp (hs.trans (le_max_right R R₀))
  have him_diff : |(W s).im - (W₀ s).im| < c₀ / 2 :=
    (Complex.sub_im _ _ ▸ Complex.abs_im_le_norm _).trans_lt hW_s_close
  have hW_sp_im : c₀ / 2 ≤ |(W s).im| := by
    have := abs_sub_abs_le_abs_sub (W₀ s).im (W s).im; rw [abs_sub_comm] at this; linarith
  have hsign_eq : Real.sign (W s).im = Real.sign (W₀ s).im := by
    rcases le_or_gt 0 (W₀ s).im with hge | hlt
    · rw [Real.sign_of_pos (by linarith [(abs_lt.mp him_diff).1, abs_of_nonneg hge ▸ hW₀_im]),
        Real.sign_of_pos (hc₀.trans_le (abs_of_nonneg hge ▸ hW₀_im))]
    · rw [Real.sign_of_neg (by linarith [(abs_lt.mp him_diff).2, abs_of_neg hlt ▸ hW₀_im]),
        Real.sign_of_neg hlt]
  have hg_all_bd (x : ℝ) : ‖g x‖ ≤ M_g := by
    by_cases hx : x ∈ Icc (-R) R
    · exact hg_bd x hx
    · rw [Function.notMem_support.mp fun h ↦ hx (hg_supp h), norm_zero]; exact hMg
  have hg_all_diff (x : ℝ) :
      ‖g x - g₀ x‖ < min (γ / (8 * (Real.pi + 1))) (γ * κ * η / (32 * R₁)) := by
    by_cases hx : x ∈ Icc (-R) R
    · exact hg_diff_Icc x hx
    · rw [Function.notMem_support.mp fun h ↦ hx (hg_supp h),
        Function.notMem_support.mp fun h ↦ hx (hg₀_supp h), sub_self, norm_zero]
      exact lt_min (by positivity) (by positivity)
  have hg_all_lip := lipschitz_global_of_support_Icc hR hLg hg_cont hg_supp hg_lip
  let Wt : ℝ → ℂ := fun x ↦ if x ∈ Icc (-R) R then W x else W s
  have hIcc_sub : Icc (-R) R ⊆ Icc (-max R R₀) (max R R₀) :=
    Icc_subset_Icc (neg_le_neg (le_max_left R R₀)) (le_max_left R R₀)
  have hWt_meas : AEStronglyMeasurable Wt volume := by
    have h1 : AEStronglyMeasurable ((Icc (-R) R).indicator W) volume :=
      (aestronglyMeasurable_indicator_iff isClosed_Icc.measurableSet).mpr
        ((hW_cont.mono hIcc_sub).aestronglyMeasurable isClosed_Icc.measurableSet)
    have h2 : AEStronglyMeasurable ((Icc (-R) R)ᶜ.indicator fun _ ↦ W s) volume :=
      aestronglyMeasurable_const.indicator isClosed_Icc.measurableSet.compl
    exact (h1.add h2).congr (.of_forall fun x ↦ by
      dsimp only [Pi.add_apply, Wt]
      by_cases hx : x ∈ Icc (-R) R
      · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx),
          ite_eq_left hx, add_zero]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx),
          ite_eq_right hx, zero_add])
  have hWt_bd (x : ℝ) : ‖Wt x‖ ≤ M_W := by
    by_cases hx : x ∈ Icc (-R) R
    · simp only [Wt, ite_eq_left hx]; exact hW_bd x (hIcc_sub hx)
    · simp only [Wt, ite_eq_right hx]; exact hW_bd s hsp_W
  have hWt_lip (x : ℝ) : ‖Wt x - W s‖ ≤ L_W * |x - s| := by
    by_cases hx : x ∈ Icc (-R) R
    · simp only [Wt, ite_eq_left hx]; exact hW_lip x (hIcc_sub hx) s hsp_W
    · simp only [Wt, ite_eq_right hx, sub_self, norm_zero]; positivity
  have hden_Wt (u : ℝ) := norm_add_mul_ge_of_lipschitz hMW hLW hc₀ hε0 hε_lip (u := u)
    (hWt_bd _) hW_sp_im (by simpa [sub_sub_cancel_left, abs_neg] using hWt_lip (s - u))
  have hden_Wsp (u : ℝ) := norm_add_mul_ge_of_lipschitz hMW hLW hc₀ hε0 hε_lip (u := u)
    (hW_bd s hsp_W) hW_sp_im (by rw [sub_self, norm_zero]; positivity)
  have hI_eq : (∫ s' : ℝ, g s' / (((s - s' : ℝ) : ℂ) + (ε : ℂ) * W s')) =
      ∫ u in (-R₁)..R₁, g (s - u) / ((u : ℂ) + (ε : ℂ) * Wt (s - u)) := by
    have hsub_R1 : Icc (-R) R ⊆ Ioc (s - R₁) (s + R₁) := fun _ hx ↦
      ⟨by linarith [hx.1, le_abs_self s], by linarith [hx.2, neg_abs_le s]⟩
    have hset : (∫ s' : ℝ, g s' / (((s - s' : ℝ) : ℂ) + (ε : ℂ) * W s')) =
        ∫ s' in (s - R₁)..(s + R₁), g s' / (((s - s' : ℝ) : ℂ) + (ε : ℂ) * Wt s') := by
      rw [intervalIntegral.integral_of_le (by linarith),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
        by_cases hx : x ∈ Icc (-R) R
        · dsimp only [Wt]; rw [ite_eq_left hx]
        · rw [Function.notMem_support.mp fun h ↦ hx (hg_supp h), zero_div, zero_div]
      · intro x hx; rw [Function.notMem_support.mp fun h ↦ hx (hsub_R1 (hg_supp h)), zero_div]
    rw [hset]
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun s' : ℝ ↦ g s' / (((s - s' : ℝ) : ℂ) + (ε : ℂ) * Wt s')) (a := -R₁) (b := R₁) s
    rw [sub_neg_eq_add] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun _ _ ↦ by simp [sub_sub_cancel]
  let f₁ : ℝ → ℂ := fun u ↦ g s * ((u : ℂ) + (ε : ℂ) * W s)⁻¹
  let f₂ : ℝ → ℂ := fun u ↦ (g (s - u) - g s) / ((u : ℂ) + (ε : ℂ) * Wt (s - u))
  let f₃ : ℝ → ℂ := fun u ↦ g s * ((ε : ℂ) * (W s - Wt (s - u)) /
    (((u : ℂ) + (ε : ℂ) * Wt (s - u)) * ((u : ℂ) + (ε : ℂ) * W s)))
  have hmeas_Wt_u : AEStronglyMeasurable (fun u : ℝ ↦ Wt (s - u)) volume :=
    hWt_meas.comp_measurePreserving (Measure.measurePreserving_sub_left volume s)
  have hf₂_bound (u : ℝ) : ‖f₂ u‖ ≤ L_g / κ := by
    rcases eq_or_ne u 0 with rfl | hu0
    · rw [show ‖f₂ 0‖ = 0 by simp [f₂]]; positivity
    · rw [norm_div]
      calc ‖g (s - u) - g s‖ / ‖(u : ℂ) + (ε : ℂ) * Wt (s - u)‖
          ≤ (L_g * |u|) / (κ * |u|) := div_le_div₀ (by positivity)
              (by simpa [sub_sub_cancel_left, abs_neg] using hg_all_lip (s - u) s)
              (mul_pos hκ (abs_pos.mpr hu0)) (hden_Wt u).1
        _ = L_g / κ := by field_simp [(abs_pos.mpr hu0).ne']
  have hf₁_int : IntervalIntegrable f₁ volume (-R₁) R₁ :=
    (intervalIntegrable_const (c := M_g / (κ * ε))).mono_fun
      (continuous_const.mul ((Complex.continuous_ofReal.add continuous_const).inv₀ fun u ↦
        norm_pos_iff.mp ((mul_pos hκ hε0).trans_le (hden_Wsp u).2))).aestronglyMeasurable
      (.of_forall fun u ↦ by
        dsimp only; rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_inv, ← div_eq_mul_inv]
        exact div_le_div₀ hMg (hg_all_bd s) (mul_pos hκ hε0) (hden_Wsp u).2)
  have hf₂_int : IntervalIntegrable f₂ volume (-R₁) R₁ :=
    (intervalIntegrable_const (c := L_g / κ)).mono_fun
      ((((hg_cont.comp (continuous_const.sub continuous_id)).sub
        continuous_const).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.aestronglyMeasurable.add
          (aestronglyMeasurable_const.mul hmeas_Wt_u)).aemeasurable.inv.aestronglyMeasurable).congr
        (.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)).restrict
      (.of_forall fun u ↦ by
        dsimp only; rw [Real.norm_of_nonneg (by positivity)]; exact hf₂_bound u)
  have hpert_η : (8 * M_g * L_W / κ ^ 2) * η ≤ γ / 8 := by
    have h0 : 0 ≤ 2 * (L_g / κ + L_g) * η := by positivity
    have heq : (2 * (L_g / κ + L_g) + 8 * M_g * L_W / κ ^ 2) * η =
        2 * (L_g / κ + L_g) * η + (8 * M_g * L_W / κ ^ 2) * η := by ring
    linarith [hη_near', heq]
  obtain ⟨hf₃_int, hE₃⟩ := norm_sokhotski_pert_integral_lt hR₁ hMg hLW hκ hε0 hη hη_lt
    hpert_η hε_I3 (hg_all_bd s) hWt_lip hmeas_Wt_u hden_Wt hden_Wsp
  have hsplit_int : (∫ u in (-R₁)..R₁, g (s - u) / ((u : ℂ) + (ε : ℂ) * Wt (s - u))) =
      (∫ u in (-R₁)..R₁, f₁ u) + (∫ u in (-R₁)..R₁, f₂ u) + (∫ u in (-R₁)..R₁, f₃ u) := by
    rw [← intervalIntegral.integral_add hf₁_int hf₂_int,
      ← intervalIntegral.integral_add (hf₁_int.add hf₂_int) hf₃_int]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hne1 := norm_pos_iff.mp ((mul_pos hκ hε0).trans_le (hden_Wt u).2)
    have hne2 := norm_pos_iff.mp ((mul_pos hκ hε0).trans_le (hden_Wsp u).2)
    simp only [f₁, f₂]; field_simp [hne1, hne2]; ring
  let Klim := -Complex.I * (Real.pi : ℂ) * (Real.sign (W₀ s).im : ℂ)
  have hE₁ : ‖(∫ u in (-R₁)..R₁, f₁ u) - Klim * g₀ s‖ < γ / 4 := by
    have hK_lt := hI1 (W s) (hW_bd s hsp_W) hW_sp_im; rw [hsign_eq] at hK_lt
    let Kval := ∫ u in (-R₁)..R₁, ((u : ℂ) + (ε : ℂ) * W s)⁻¹
    have hKlim_norm : ‖Klim‖ ≤ Real.pi := by
      simp only [Klim, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      exact mul_le_of_le_one_right Real.pi_pos.le (by
        rcases lt_trichotomy (W₀ s).im 0 with h | h | h <;>
          simp [Real.sign_of_neg, Real.sign_of_pos, h])
    rw [show (∫ u in (-R₁)..R₁, f₁ u) = g s * Kval from intervalIntegral.integral_const_mul _ _,
      show g s * Kval - Klim * g₀ s = g s * (Kval - Klim) + Klim * (g s - g₀ s) by ring]
    have ht1 : ‖g s * (Kval - Klim)‖ < γ / 8 := by
      rw [norm_mul]
      calc ‖g s‖ * ‖Kval - Klim‖ ≤ M_g * ‖Kval - Klim‖ :=
            mul_le_mul_of_nonneg_right (hg_all_bd s) (norm_nonneg _)
        _ < (M_g + 1) * (γ / (8 * (M_g + 1))) := by nlinarith [norm_nonneg (Kval - Klim)]
        _ = γ / 8 := by field_simp [(by positivity : (0 : ℝ) < M_g + 1).ne']
    have ht2 : ‖Klim * (g s - g₀ s)‖ < γ / 8 := by
      rw [norm_mul]; have hgd := (hg_all_diff s).trans_le (min_le_left _ _)
      calc ‖Klim‖ * ‖g s - g₀ s‖ ≤ Real.pi * ‖g s - g₀ s‖ :=
            mul_le_mul_of_nonneg_right hKlim_norm (norm_nonneg _)
        _ < (Real.pi + 1) * (γ / (8 * (Real.pi + 1))) := by
            nlinarith [norm_nonneg (g s - g₀ s), Real.pi_pos]
        _ = γ / 8 := by field_simp [(by positivity : (0 : ℝ) < Real.pi + 1).ne']
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hdiff_η : (L_g / κ + L_g) * (2 * η) ≤ γ / 4 := by
    have h0 : 0 ≤ (8 * M_g * L_W / κ ^ 2) * η := by positivity
    have heq : (L_g / κ + L_g) * (2 * η) + (8 * M_g * L_W / κ ^ 2) * η =
        (2 * (L_g / κ + L_g) + 8 * M_g * L_W / κ ^ 2) * η := by ring
    linarith [hη_near', heq]
  have hE₂ : ‖(∫ u in (-R₁)..R₁, f₂ u) - (Real.pi : ℂ) * hilbertTransformPV g₀ s‖ < γ / 2 :=
    norm_sokhotski_diff_integral_lt hR hMg hLg hMW hκ hε0 hγ hη hη_lt hs
      hdiff_η hε_I2 hg₀_c1 hg₀_supp hg₀_bd hg₀_lip
      (fun x ↦ (hg_all_diff x).trans_le (min_le_right _ _)) hWt_bd hden_Wt hf₂_bound hf₂_int
  let I₁ := (∫ u in (-R₁)..R₁, f₁ u) - Klim * g₀ s
  let I₂ := (∫ u in (-R₁)..R₁, f₂ u) - (Real.pi : ℂ) * hilbertTransformPV g₀ s
  let I₃ := ∫ u in (-R₁)..R₁, f₃ u
  rw [hI_eq, hsplit_int, show (∫ u in (-R₁)..R₁, f₁ u) + (∫ u in (-R₁)..R₁, f₂ u) +
      (∫ u in (-R₁)..R₁, f₃ u) - ((Real.pi : ℂ) * hilbertTransformPV g₀ s -
        Complex.I * (Real.pi : ℂ) * (Real.sign (W₀ s).im : ℂ) * g₀ s) = I₁ + I₂ + I₃ by
      simp only [I₁, I₂, I₃, Klim]; ring]
  exact ((norm_add_le (I₁ + I₂) I₃).trans (add_le_add (norm_add_le I₁ I₂) le_rfl)).trans_lt
    (by linarith [hE₁, hE₂, hE₃])

/-- **Uniform perturbed Sokhotski--Plemelj limit theorem**: for families `(s p, g p, g₀ p, W p,
W₀ p)` indexed by `p ∈ K` with uniform support `[-R, R]`, uniform `|s p| ≤ R₀`, uniform Lipschitz
and boundedness constants `(M_g, L_g, M_W, L_W)`, uniform lower bound `|(W₀ p (s p)).im| ≥ c₀ > 0`,
and uniform convergence `g → g₀`, `W → W₀`, the perturbed Cauchy integral converges uniformly on
`K` to `π H (g₀ p) (s p) - i π sign(Im W₀ p (s p)) g₀ p (s p)` as `ε → 0⁺`. -/
theorem tendstoUniformlyOn_integral_div_perturbed_sokhotski
    {ι : Type*} {K : Set ι} {R R₀ ε₀ M_g L_g M_W L_W c₀ : ℝ}
    (hR : 0 < R) (hε₀ : 0 < ε₀) (hc₀ : 0 < c₀)
    {s : ι → ℝ} {g W : ι → ℝ → ℝ → ℂ} {g₀ W₀ : ι → ℝ → ℂ}
    (hs_bd : ∀ p ∈ K, |s p| ≤ R₀)
    (hg_supp : ∀ p ∈ K, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      Function.support (fun s' ↦ g p s' ε) ⊆ Icc (-R) R)
    (hg_cont : ∀ p ∈ K, ∀ ε ∈ Ioo (0 : ℝ) ε₀, Continuous (fun s' ↦ g p s' ε))
    (hg_lip : ∀ p ∈ K, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ s₁ ∈ Icc (-R) R, ∀ s₂ ∈ Icc (-R) R,
      ‖g p s₁ ε - g p s₂ ε‖ ≤ L_g * |s₁ - s₂|)
    (hg_bd : ∀ p ∈ K, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ s' ∈ Icc (-R) R, ‖g p s' ε‖ ≤ M_g)
    (hg_tend : TendstoUniformlyOn (fun ε (q : ι × ℝ) ↦ g q.1 q.2 ε)
      (fun q ↦ g₀ q.1 q.2) (𝓝[>] 0) (K ×ˢ Icc (-R) R))
    (hg₀_c1 : ∀ p ∈ K, ContDiff ℝ 1 (g₀ p))
    (hg₀_supp : ∀ p ∈ K, Function.support (g₀ p) ⊆ Icc (-R) R)
    (hW_cont : ∀ p ∈ K, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ContinuousOn (fun s' ↦ W p s' ε) (Icc (-max R R₀) (max R R₀)))
    (hW_bd : ∀ p ∈ K, ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ s' ∈ Icc (-max R R₀) (max R R₀),
      ‖W p s' ε‖ ≤ M_W)
    (hW_lip : ∀ p ∈ K, ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      ∀ s₁ ∈ Icc (-max R R₀) (max R R₀), ∀ s₂ ∈ Icc (-max R R₀) (max R R₀),
      ‖W p s₁ ε - W p s₂ ε‖ ≤ L_W * |s₁ - s₂|)
    (hW_tend : TendstoUniformlyOn (fun ε (q : ι × ℝ) ↦ W q.1 q.2 ε)
      (fun q ↦ W₀ q.1 q.2) (𝓝[>] 0) (K ×ˢ Icc (-max R R₀) (max R R₀)))
    (hW₀_im : ∀ p ∈ K, c₀ ≤ |(W₀ p (s p)).im|) :
    TendstoUniformlyOn
      (fun ε p ↦ ∫ s' : ℝ, g p s' ε / (((s p - s' : ℝ) : ℂ) + (ε : ℂ) * W p s' ε))
      (fun p ↦ (Real.pi : ℂ) * hilbertTransformPV (g₀ p) (s p) -
        Complex.I * (Real.pi : ℂ) * (Real.sign (W₀ p (s p)).im : ℂ) * g₀ p (s p))
      (𝓝[>] 0) K := by
  rw [Metric.tendstoUniformlyOn_iff]; intro γ hγ
  rcases K.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact Eventually.of_forall fun _ _ hp ↦ False.elim hp
  have hR₀ : 0 ≤ R₀ := (abs_nonneg (s p₀)).trans (hs_bd p₀ hp₀)
  have hεh : ε₀ / 2 ∈ Ioo (0 : ℝ) ε₀ := ⟨by positivity, by linarith⟩
  have h0m : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, by linarith⟩
  have h0W : (0 : ℝ) ∈ Icc (-max R R₀) (max R R₀) :=
    ⟨by linarith [le_max_left R R₀], by linarith [le_max_left R R₀]⟩
  have hMg : 0 ≤ M_g := (norm_nonneg _).trans (hg_bd p₀ hp₀ _ hεh 0 h0m)
  have hMW : 0 ≤ M_W := (norm_nonneg _).trans (hW_bd p₀ hp₀ _ hεh 0 h0W)
  have hLg : 0 ≤ L_g := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (by
    simpa [abs_of_pos hR] using hg_lip p₀ hp₀ _ hεh R ⟨by linarith, le_rfl⟩ 0 h0m)) hR
  have hLW : 0 ≤ L_W := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (by
    simpa [abs_of_pos hR] using
      hW_lip p₀ hp₀ _ hεh R ⟨by linarith [le_max_left R R₀], le_max_left R R₀⟩ 0 h0W)) hR
  have hg₀_bd : ∀ p ∈ K, ∀ x : ℝ, ‖g₀ p x‖ ≤ M_g := fun p hp x ↦ by
    by_cases hx : x ∈ Icc (-R) R
    · exact le_of_tendsto (hg_tend.tendsto_at (x := (p, x)) ⟨hp, hx⟩).norm
        (eventually_of_mem (Ioo_mem_nhdsGT hε₀) fun ε hε ↦ hg_bd p hp ε hε x hx)
    · rw [Function.notMem_support.mp fun h ↦ hx (hg₀_supp p hp h), norm_zero]; exact hMg
  have hg₀_lip_all : ∀ p ∈ K, ∀ x y : ℝ, ‖g₀ p x - g₀ p y‖ ≤ L_g * |x - y| := fun p hp ↦
    lipschitz_global_of_support_Icc hR hLg (hg₀_c1 p hp).continuous (hg₀_supp p hp)
      fun x hx y hy ↦ le_of_tendsto ((hg_tend.tendsto_at (x := (p, x)) ⟨hp, hx⟩).sub
        (hg_tend.tendsto_at (x := (p, y)) ⟨hp, hy⟩)).norm
        (eventually_of_mem (Ioo_mem_nhdsGT hε₀) fun ε hε ↦ hg_lip p hp ε hε x hx y hy)
  let R₁ := R + R₀ + 1; have hR₁ : 0 < R₁ := by simp only [R₁]; linarith
  let κ := min (1 / 2 : ℝ) (c₀ / (8 * (M_W + 1)))
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  let C_near := 2 * (L_g / κ + L_g) + 8 * M_g * L_W / κ ^ 2 + 1
  have hC_near : 0 < C_near := by positivity
  let η := min (R₁ / 2) (γ / (8 * C_near))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hη_lt : η < R₁ := (min_le_left _ _).trans_lt (by linarith)
  let ε_cap := min ε₀ (min (c₀ / (8 * (M_W + 1) * (L_W + 1)))
    (min (γ * κ ^ 2 * η / (64 * R₁ * (M_g * L_W + 1)))
      (γ * κ * η ^ 2 / (32 * R₁ * (M_g * M_W + 1)))))
  have hε_cap : 0 < ε_cap :=
    lt_min hε₀ (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  filter_upwards [Ioo_mem_nhdsGT hε_cap,
    tendstoUniformly_integral_symm_inv_add_mul hR₁ hMW hc₀ (γ / (8 * (M_g + 1))) (by positivity),
    (Metric.tendstoUniformlyOn_iff.mp hg_tend)
      (min (γ / (8 * (Real.pi + 1))) (γ * κ * η / (32 * R₁)))
      (lt_min (by positivity) (by positivity)),
    (Metric.tendstoUniformlyOn_iff.mp hW_tend) (c₀ / 2) (by positivity)]
    with ε hε_mem hI1 hgU hWU
  intro p hp
  have hε_ε₀ : ε ∈ Ioo (0 : ℝ) ε₀ := ⟨hε_mem.1, hε_mem.2.trans_le (min_le_left _ _)⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact norm_perturbed_sokhotski_pointwise_lt hR hMg hLg hMW hLW hc₀ hε_mem.1 hγ hη hη_lt
    (hs_bd p hp) (hε_mem.2.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (by
      calc (2 * (L_g / κ + L_g) + 8 * M_g * L_W / κ ^ 2) * η
          ≤ C_near * (γ / (8 * C_near)) :=
            mul_le_mul (by simp only [C_near]; linarith) (min_le_right _ _) hη.le hC_near.le
        _ = γ / 8 := by field_simp [hC_near.ne'])
    (hε_mem.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    (hε_mem.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    (hg_supp p hp ε hε_ε₀) (hg_cont p hp ε hε_ε₀) (hg_lip p hp ε hε_ε₀) (hg_bd p hp ε hε_ε₀)
    (fun x hx ↦ by simpa [dist_eq_norm, norm_sub_rev, κ, R₁] using hgU (p, x) ⟨hp, hx⟩)
    (hg₀_c1 p hp) (hg₀_supp p hp) (hg₀_bd p hp) (hg₀_lip_all p hp)
    (hW_cont p hp ε hε_ε₀) (hW_bd p hp ε hε_ε₀) (hW_lip p hp ε hε_ε₀)
    (by
      simpa [dist_eq_norm, norm_sub_rev] using
        hWU (p, s p) ⟨hp, abs_le.mp ((hs_bd p hp).trans (le_max_right R R₀))⟩)
    (hW₀_im p hp) hI1

/-- **Pointwise perturbed Sokhotski--Plemelj limit theorem**: for `s : ℝ` and `g, W : ℝ → ℝ → ℂ`
converging uniformly on `[-R, R]` to `g₀, W₀` with uniform boundedness and Lipschitz constants,
`support g₀ ⊆ [-R, R]`, `ContDiff ℝ 1 g₀`, and `|(W₀ s).im| ≥ c₀ > 0`,
`∫ g(s', ε) / ((s - s') + ε W(s', ε)) ds' → π H g₀(s) - i π sign(Im W₀(s)) g₀(s)` as `ε → 0⁺`. -/
theorem tendsto_integral_div_perturbed_sokhotski
    {s R ε₀ M_g L_g M_W L_W c₀ : ℝ}
    (hR : 0 < R) (hε₀ : 0 < ε₀) (hc₀ : 0 < c₀)
    {g W : ℝ → ℝ → ℂ} {g₀ W₀ : ℝ → ℂ}
    (hg_supp : ∀ ε ∈ Ioo (0 : ℝ) ε₀, Function.support (fun s' ↦ g s' ε) ⊆ Icc (-R) R)
    (hg_cont : ∀ ε ∈ Ioo (0 : ℝ) ε₀, Continuous (fun s' ↦ g s' ε))
    (hg_lip : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ s₁ ∈ Icc (-R) R, ∀ s₂ ∈ Icc (-R) R,
      ‖g s₁ ε - g s₂ ε‖ ≤ L_g * |s₁ - s₂|)
    (hg_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ s' ∈ Icc (-R) R, ‖g s' ε‖ ≤ M_g)
    (hg_tend : TendstoUniformlyOn (fun ε s' ↦ g s' ε) g₀ (𝓝[>] 0) (Icc (-R) R))
    (hg₀_c1 : ContDiff ℝ 1 g₀)
    (hg₀_supp : Function.support g₀ ⊆ Icc (-R) R)
    (hW_cont : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ContinuousOn (fun s' ↦ W s' ε) (Icc (-R) R))
    (hW_bd : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ s' ∈ Icc (-R) R, ‖W s' ε‖ ≤ M_W)
    (hW_lip : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ s₁ ∈ Icc (-R) R, ∀ s₂ ∈ Icc (-R) R,
      ‖W s₁ ε - W s₂ ε‖ ≤ L_W * |s₁ - s₂|)
    (hW_tend : TendstoUniformlyOn (fun ε s' ↦ W s' ε) W₀ (𝓝[>] 0) (Icc (-R) R))
    (hW₀_im : c₀ ≤ |(W₀ s).im|) :
    Tendsto
      (fun ε ↦ ∫ s' : ℝ, g s' ε / (((s - s' : ℝ) : ℂ) + (ε : ℂ) * W s' ε))
      (𝓝[>] 0)
      (𝓝 ((Real.pi : ℂ) * hilbertTransformPV g₀ s -
        Complex.I * (Real.pi : ℂ) * (Real.sign (W₀ s).im : ℂ) * g₀ s)) := by
  have hg_u : TendstoUniformlyOn (fun ε (q : Unit × ℝ) ↦ g q.2 ε) (fun q ↦ g₀ q.2)
      (𝓝[>] 0) ({()} ×ˢ Icc (-R) R) := by
    rw [Metric.tendstoUniformlyOn_iff] at hg_tend ⊢
    intro δ hδ; filter_upwards [hg_tend δ hδ] with ε hε ⟨_, x⟩ ⟨_, hx⟩; exact hε x hx
  by_cases hs : s ∈ Icc (-R) R
  · exact (tendstoUniformlyOn_integral_div_perturbed_sokhotski (ι := Unit) (K := {()})
      (R := R) (R₀ := R) (ε₀ := ε₀) (M_g := M_g) (L_g := L_g) (M_W := M_W) (L_W := L_W) (c₀ := c₀)
      hR hε₀ hc₀ (s := fun _ ↦ s) (g := fun _ ↦ g) (W := fun _ ↦ W)
      (g₀ := fun _ ↦ g₀) (W₀ := fun _ ↦ W₀) (fun _ _ ↦ abs_le.mpr hs)
      (fun _ _ ↦ hg_supp) (fun _ _ ↦ hg_cont) (fun _ _ ↦ hg_lip) (fun _ _ ↦ hg_bd) hg_u
      (fun _ _ ↦ hg₀_c1) (fun _ _ ↦ hg₀_supp)
      (by simpa only [max_self] using fun (_ : Unit) (_ : () ∈ ({()} : Set Unit)) ↦ hW_cont)
      (by simpa only [max_self] using fun (_ : Unit) (_ : () ∈ ({()} : Set Unit)) ↦ hW_bd)
      (by simpa only [max_self] using fun (_ : Unit) (_ : () ∈ ({()} : Set Unit)) ↦ hW_lip)
      (by
        rw [max_self]; rw [Metric.tendstoUniformlyOn_iff] at hW_tend ⊢
        intro δ hδ; filter_upwards [hW_tend δ hδ] with ε hε ⟨_, x⟩ ⟨_, hx⟩; exact hε x hx)
      (fun _ _ ↦ hW₀_im)).tendsto_at (mem_singleton ())
  · have hRs : R < |s| := by by_contra hle; push Not at hle; exact hs (abs_le.mp hle)
    let d := |s| - R; have hd : 0 < d := by simp only [d]; linarith
    have hdist : ∀ x ∈ Icc (-R) R, d ≤ |s - x| := fun x hx ↦ by
      have := abs_sub_abs_le_abs_sub s x; have := abs_le.mpr hx; simp only [d]; linarith
    rw [Function.notMem_support.mp fun h ↦ hs (hg₀_supp h), mul_zero, sub_zero]
    have hlim_eq : (Real.pi : ℂ) * hilbertTransformPV g₀ s =
        ∫ s' in Icc (-R) R, g₀ s' / ((s - s' : ℝ) : ℂ) := by
      have hconst : Tendsto (fun δ : ℝ ↦ (Real.pi : ℂ)⁻¹ *
            ∫ s' in {s' : ℝ | δ ≤ |s - s'|}, g₀ s' / ((s - s' : ℝ) : ℂ)) (𝓝[>] 0)
          (𝓝 ((Real.pi : ℂ)⁻¹ * ∫ s' in Icc (-R) R, g₀ s' / ((s - s' : ℝ) : ℂ))) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hd] with δ hδ; congr 1
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            rw [Function.notMem_support.mp fun h ↦ hx (hg₀_supp h), zero_div],
          setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            rw [Function.notMem_support.mp fun h ↦
              hx (hδ.2.le.trans (hdist x (hg₀_supp h))), zero_div]]
      rw [hilbertTransformPV_def, hconst.limUnder_eq, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul]
    rw [hlim_eq, Metric.tendsto_nhds]; intro γ hγ
    have hεh : ε₀ / 2 ∈ Ioo (0 : ℝ) ε₀ := ⟨by positivity, by linarith⟩
    have hMW : 0 ≤ M_W := (norm_nonneg _).trans (hW_bd _ hεh 0 ⟨by linarith, by linarith⟩)
    have hMg : 0 ≤ M_g := (norm_nonneg _).trans (hg_bd _ hεh 0 ⟨by linarith, by linarith⟩)
    have hg₀_bd : ∀ x ∈ Icc (-R) R, ‖g₀ x‖ ≤ M_g := fun x hx ↦
      le_of_tendsto (hg_tend.tendsto_at hx).norm
        (eventually_of_mem (Ioo_mem_nhdsGT hε₀) fun ε hε ↦ hg_bd ε hε x hx)
    have hi₀ : IntegrableOn (fun x : ℝ ↦ g₀ x / ((s - x : ℝ) : ℂ)) (Icc (-R) R) :=
      (hg₀_c1.continuous.continuousOn.div
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn
        fun x hx ↦ Complex.ofReal_ne_zero.mpr
          (abs_pos.mp (hd.trans_le (hdist x hx)))).integrableOn_Icc
    let ε_cap := min ε₀ (min (d / (2 * (M_W + 1))) (γ * d ^ 2 / (16 * R * (M_g * M_W + 1))))
    have hε_cap : 0 < ε_cap := lt_min hε₀ (lt_min (by positivity) (by positivity))
    filter_upwards [Ioo_mem_nhdsGT hε_cap,
      (Metric.tendstoUniformlyOn_iff.mp hg_tend) (γ * d / (16 * R)) (by positivity)] with ε hε hgU
    have hε' : ε ∈ Ioo (0 : ℝ) ε₀ := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    have hden : ∀ x ∈ Icc (-R) R, d / 2 ≤ ‖((s - x : ℝ) : ℂ) + (ε : ℂ) * W x ε‖ := fun x hx ↦ by
      have h1 := norm_sub_norm_le (((s - x : ℝ) : ℂ)) (-((ε : ℂ) * W x ε))
      rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_of_nonneg hε.1.le] at h1
      have hεM : ε ≤ d / (2 * (M_W + 1)) :=
        hε.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hεM' := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (M_W + 1))).mp hεM
      nlinarith [hdist x hx, hW_bd ε hε' x hx, hε.1]
    have hiε : IntegrableOn (fun x : ℝ ↦ g x ε / (((s - x : ℝ) : ℂ) + (ε : ℂ) * W x ε))
        (Icc (-R) R) :=
      ((hg_cont ε hε').continuousOn.div
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).continuousOn.add
          (continuousOn_const.mul (hW_cont ε hε'))) fun x hx ↦
        norm_pos_iff.mp ((by positivity : (0 : ℝ) < d / 2).trans_le (hden x hx))).integrableOn_Icc
    rw [dist_eq_norm, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [Function.notMem_support.mp fun h ↦ hx (hg_supp ε hε' h), zero_div],
      ← integral_sub hiε hi₀]
    have hbd := norm_setIntegral_le_of_norm_le_const (μ := volume) (C := γ / (4 * R))
      (f := fun x : ℝ ↦ g x ε / (((s - x : ℝ) : ℂ) + (ε : ℂ) * W x ε) - g₀ x / ((s - x : ℝ) : ℂ))
      measure_Icc_lt_top fun x hx ↦ by
        have hne1 := norm_pos_iff.mp ((by positivity : (0 : ℝ) < d / 2).trans_le (hden x hx))
        have hne2 := Complex.ofReal_ne_zero.mpr (abs_pos.mp (hd.trans_le (hdist x hx)))
        have hident : g x ε / (((s - x : ℝ) : ℂ) + (ε : ℂ) * W x ε) - g₀ x / ((s - x : ℝ) : ℂ) =
            (g x ε - g₀ x) / (((s - x : ℝ) : ℂ) + (ε : ℂ) * W x ε) -
            (g₀ x * ((ε : ℂ) * W x ε)) /
              ((((s - x : ℝ) : ℂ) + (ε : ℂ) * W x ε) * ((s - x : ℝ) : ℂ)) := by
          field_simp [hne1, hne2]; ring
        rw [hident]
        refine (norm_sub_le _ _).trans ?_
        have ht1 : ‖(g x ε - g₀ x) / (((s - x : ℝ) : ℂ) + (ε : ℂ) * W x ε)‖ ≤ γ / (8 * R) := by
          rw [norm_div]
          calc ‖g x ε - g₀ x‖ / ‖((s - x : ℝ) : ℂ) + (ε : ℂ) * W x ε‖
              ≤ (γ * d / (16 * R)) / (d / 2) := div_le_div₀ (by positivity)
                  (by simpa [dist_eq_norm, norm_sub_rev] using (hgU x hx).le) (by positivity)
                  (hden x hx)
            _ = γ / (8 * R) := by field_simp [hd.ne', hR.ne']; ring
        have ht2 : ‖(g₀ x * ((ε : ℂ) * W x ε)) /
            ((((s - x : ℝ) : ℂ) + (ε : ℂ) * W x ε) * ((s - x : ℝ) : ℂ))‖ ≤ γ / (8 * R) := by
          rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hε.1.le, Real.norm_eq_abs]
          have hε2 : ε < γ * d ^ 2 / (16 * R * (M_g * M_W + 1)) :=
            hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
          have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * R * (M_g * M_W + 1))).mp hε2
          calc ‖g₀ x‖ * (ε * ‖W x ε‖) / (‖((s - x : ℝ) : ℂ) + (ε : ℂ) * W x ε‖ * |s - x|)
              ≤ M_g * (ε * M_W) / ((d / 2) * d) := div_le_div₀
                  (mul_nonneg hMg (mul_nonneg hε.1.le hMW))
                  (mul_le_mul (hg₀_bd x hx) (mul_le_mul_of_nonneg_left (hW_bd ε hε' x hx) hε.1.le)
                    (mul_nonneg hε.1.le (norm_nonneg _)) hMg) (by positivity)
                  (mul_le_mul (hden x hx) (hdist x hx) hd.le (norm_nonneg _))
            _ ≤ γ / (8 * R) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [mul_pos hε.1 hR]
        have hsum : γ / (8 * R) + γ / (8 * R) = γ / (4 * R) := by field_simp [hR.ne']; ring
        linarith
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)] at hbd
    have heq : γ / (4 * R) * (R - -R) = γ / 2 := by field_simp [hR.ne']; ring
    linarith

end PerturbedSokhotski

end Complex
