module

public import PaperLib.Analysis.Asymptotics.LogexponentialDegree

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Comparison, Monotonicity, and Elementary Evaluations of Logexponential Degrees

This module proves Landau comparison (`=O`, `=Θ`) and domain monotonicity theorems for the
iterated logarithmic degree (`logDegreeOn`, `logDegree`) and logexponential degree
(`logExpDegreeOn`, `logExpDegree`), together with closed-form evaluations on elementary
functions (`0`, nonzero constants, real powers `x ↦ x ^ a`, `id`, `Real.log`, and `Real.exp`).

## Implementation notes

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter Topology

namespace Asymptotics

section ComparisonAndMonotonicity

private lemma tendsto_exp_atTop_inf_principal (X : Set ℝ) :
    Tendsto Real.exp (atTop ⊓ 𝓟 (Real.exp ⁻¹' X)) (atTop ⊓ 𝓟 X) :=
  tendsto_inf.mpr ⟨Real.tendsto_exp_atTop.mono_left inf_le_left,
    tendsto_principal.mpr (Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h))⟩

private lemma eventually_gt_on (X : Set ℝ) (a : ℝ) : ∀ᶠ x in atTop ⊓ 𝓟 X, a < x :=
  (Filter.eventually_gt_atTop a).filter_mono inf_le_left

private lemma abs_mul_exp (a b : ℝ) : |a * Real.exp b| = |a| * Real.exp b := by
  rw [abs_mul, abs_of_pos (Real.exp_pos b)]

private lemma asymptoticDegreeOn_exp_neg_mul {X : Set ℝ} {r : ℝ} (hr : 0 < r) :
    asymptoticDegreeOn X (fun x : ℝ ↦ Real.exp (-r * x)) = ⊥ := by
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_) bot_le
  obtain ⟨t, _, ht2⟩ := EReal.exists_between_coe_real hb
  have h0 : Tendsto (fun x : ℝ ↦ x ^ (-t) * Real.exp (-r * x)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-t) r hr).congr fun x ↦ by ring_nf
  have hO : (fun x : ℝ ↦ Real.exp (-r * x)) =O[atTop ⊓ 𝓟 X] (fun x : ℝ ↦ x ^ t) :=
    ((isLittleO_iff_tendsto' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun x hx h0' ↦
      absurd h0' (Real.rpow_pos_of_pos hx t).ne')).mpr
        (h0.congr' ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ by
          dsimp only; rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, mul_comm]))).isBigO.mono
      inf_le_left
  exact (asymptoticDegreeOn_le_of_isBigO_rpow hO).trans ht2.le

private lemma zero_le_asymptoticDegreeOn_of_unbounded {X : Set ℝ} {g : ℝ → ℝ}
    (hunb : ∀ M : ℝ, ∃ᶠ x in atTop ⊓ 𝓟 X, M ≤ |g x|) :
    (0 : EReal) ≤ asymptoticDegreeOn X g := by
  rw [asymptoticDegreeOn_def]
  refine Filter.le_limsup_of_frequently_le (((hunb 1).and_eventually (eventually_gt_on X 1)).mono
    fun x ⟨h1, hx1⟩ ↦ ?_) (by isBoundedDefault)
  have hne : ‖g x‖ ≠ 0 := by rw [Real.norm_eq_abs]; linarith
  rw [logNormDivLog_of_norm_ne_zero hne, Real.norm_eq_abs]
  exact_mod_cast div_nonneg (Real.log_nonneg h1) (Real.log_pos hx1).le

private lemma neg_one_le_asymptoticDegreeOn_of_frequently_inv {X : Set ℝ} {g : ℝ → ℝ}
    (hfreq : ∀ M : ℝ, ∃ᶠ x in atTop ⊓ 𝓟 X, M * x⁻¹ ≤ |g x|) :
    ((-1 : ℝ) : EReal) ≤ asymptoticDegreeOn X g := by
  rw [asymptoticDegreeOn_def]
  refine Filter.le_limsup_of_frequently_le (((hfreq 1).and_eventually (eventually_gt_on X 1)).mono
    fun x ⟨h1, hx1⟩ ↦ ?_) (by isBoundedDefault)
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have h1' : x⁻¹ ≤ |g x| := by simpa using h1
  have hne : ‖g x‖ ≠ 0 := by rw [Real.norm_eq_abs]; linarith [inv_pos.mpr hxpos]
  rw [logNormDivLog_of_norm_ne_zero hne, Real.norm_eq_abs]
  have hlog : (-1 : ℝ) * Real.log x ≤ Real.log |g x| := by
    rw [neg_one_mul, ← Real.log_inv]; exact Real.log_le_log (inv_pos.mpr hxpos) h1'
  exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ (Real.log_pos hx1)).mpr hlog)

private lemma asymptoticDegreeOn_le_of_le_mul_add {X : Set ℝ} {f g h : ℝ → ℝ} {C : ℝ}
    (hC : 1 ≤ C) (hh_nn : ∀ᶠ x in atTop ⊓ 𝓟 X, 0 ≤ h x)
    (hbound : ∀ᶠ x in atTop ⊓ 𝓟 X, |f x| ≤ C * |g x| + h x)
    (hdeg : asymptoticDegreeOn X h ≤ asymptoticDegreeOn X g) :
    asymptoticDegreeOn X f ≤ asymptoticDegreeOn X g := by
  have hO : f =O[atTop ⊓ 𝓟 X] (fun x ↦ C * |g x| + h x) := IsBigO.of_bound 1 (by
    filter_upwards [hbound, hh_nn] with x hx hhx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (add_nonneg (mul_nonneg (by linarith) (abs_nonneg _)) hhx)]; exact hx)
  have h3 : asymptoticDegreeOn X (fun x ↦ C * |g x|) = asymptoticDegreeOn X g := by
    rw [asymptoticDegreeOn_const_mul (by linarith)]
    simpa [Real.norm_eq_abs] using asymptoticDegreeOn_norm X g
  exact (asymptoticDegreeOn_le_of_isBigO hO).trans
    ((asymptoticDegreeOn_add_le X _ h).trans (by rw [h3]; exact max_le le_rfl hdeg))

private lemma eventually_abs_lt_of_asymptoticDegreeOn_bot {X : Set ℝ} {g : ℝ → ℝ}
    (hbot : asymptoticDegreeOn X g = ⊥) (K : ℝ) :
    ∀ᶠ x in atTop ⊓ 𝓟 X, |g x| < Real.exp (-(2 * Real.log K)) ∧ |g x| < 1 := by
  have hg_lt : g =o[atTop ⊓ 𝓟 X] (fun x : ℝ ↦ x ^ (0 : ℝ)) :=
    isLittleO_rpow_of_asymptoticDegreeOn_lt (by rw [hbot]; exact EReal.bot_lt_coe 0)
  set m := min (Real.exp (-(2 * Real.log K))) 1
  have hm : 0 < m := lt_min (Real.exp_pos _) zero_lt_one
  filter_upwards [hg_lt.bound (half_pos hm)] with x hx
  rw [show ‖x ^ (0 : ℝ)‖ = 1 by simp, mul_one, Real.norm_eq_abs] at hx
  exact ⟨lt_of_le_of_lt hx (lt_of_lt_of_le (half_lt_self hm) (min_le_left _ _)),
    lt_of_le_of_lt hx (lt_of_lt_of_le (half_lt_self hm) (min_le_right _ _))⟩

private inductive PerturbedDom (X : Set ℝ) (f g : ℝ → ℝ) : Prop
  | bigO (h : f =O[atTop ⊓ 𝓟 X] g)
  | addConst (C c : ℝ) (hC : 1 ≤ C) (hc : 0 ≤ c)
      (hbound : ∀ᶠ x in atTop ⊓ 𝓟 X, |f x| ≤ C * |g x| + c)
      (hunb : ∀ M : ℝ, ∃ᶠ x in atTop ⊓ 𝓟 X, M ≤ |g x|)
  | expDecay (C c r : ℝ) (hC : 1 ≤ C) (hc : 0 ≤ c) (hr : 0 < r)
      (hbound : ∀ᶠ x in atTop ⊓ 𝓟 X, |f x| ≤ C * |g x| + c * Real.exp (-r * x))
      (hfreq : ∀ ε > 0, ∃ᶠ x in atTop ⊓ 𝓟 X, Real.exp (-ε * x) ≤ |g x|)
  | invDecay (C c : ℝ) (hC : 1 ≤ C) (hc : 0 ≤ c)
      (hbound : ∀ᶠ x in atTop ⊓ 𝓟 X, |f x| ≤ C * |g x| + c * x⁻¹)
      (hfreq : ∀ M : ℝ, ∃ᶠ x in atTop ⊓ 𝓟 X, M * x⁻¹ ≤ |g x|)

private lemma frequently_exp_preimage_of_mem {X : Set ℝ} {P : ℝ → Prop}
    (h : ∃ᶠ x in atTop ⊓ 𝓟 X, 1 < x ∧ P (Real.log x)) :
    ∃ᶠ t in atTop ⊓ 𝓟 (Real.exp ⁻¹' X), P t := by
  have hmem : ∀ᶠ x in atTop ⊓ 𝓟 X, x ∈ X :=
    Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ hx ↦ hx)
  rw [Filter.frequently_iff]; intro U hU
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.mem_inf_principal.mp hU)
  obtain ⟨x, ⟨⟨hx1, hPx⟩, hxX⟩, hxM⟩ :=
    ((h.and_eventually hmem).and_eventually (eventually_gt_on X (Real.exp M))).exists
  have hxpos : 0 < x := zero_lt_one.trans hx1
  exact ⟨Real.log x, hM (Real.log x) ((Real.le_log_iff_exp_le hxpos).mpr hxM.le)
    (by simpa [Set.mem_preimage, Real.exp_log hxpos] using hxX), hPx⟩

private lemma frequently_exp_neg_mul_of_asymptoticDegreeOn_eq {X : Set ℝ} {g : ℝ → ℝ} {s : ℝ}
    (hd : asymptoticDegreeOn X g = (s : EReal)) :
    ∀ ε > 0, ∃ᶠ t in atTop ⊓ 𝓟 (Real.exp ⁻¹' X),
      Real.exp (-ε * t) ≤ |g (Real.exp t) * Real.exp (-s * t)| := by
  intro ε hε
  have hlt : ((s - ε : ℝ) : EReal) < Filter.limsup (logNormDivLog g) (atTop ⊓ 𝓟 X) := by
    rw [← asymptoticDegreeOn_def, hd]; exact_mod_cast (show s - ε < s by linarith)
  refine frequently_exp_preimage_of_mem (((Filter.frequently_lt_of_lt_limsup (by isBoundedDefault)
    hlt).and_eventually (eventually_gt_on X 1)).mono fun x ⟨h1, hx1⟩ ↦ ⟨hx1, ?_⟩)
  have hgne : ‖g x‖ ≠ 0 :=
    fun h0 ↦ not_lt_bot (by rw [logNormDivLog_of_norm_eq_zero h0] at h1; exact h1)
  rw [logNormDivLog_of_norm_ne_zero hgne, Real.norm_eq_abs] at h1
  have hgpos : 0 < |g x| :=
    lt_of_le_of_ne (abs_nonneg _) (by simpa [Real.norm_eq_abs] using Ne.symm hgne)
  have hexp_lt : Real.exp ((s - ε) * Real.log x) < |g x| :=
    (Real.exp_lt_exp.mpr ((lt_div_iff₀ (Real.log_pos hx1)).mp (by exact_mod_cast h1))).trans_eq
      (Real.exp_log hgpos)
  rw [Real.exp_log (zero_lt_one.trans hx1), abs_mul_exp]
  calc Real.exp (-ε * Real.log x)
      = Real.exp ((s - ε) * Real.log x) * Real.exp (-s * Real.log x) := by
          rw [← Real.exp_add]; congr 1; ring
    _ ≤ |g x| * Real.exp (-s * Real.log x) :=
        mul_le_mul_of_nonneg_right hexp_lt.le (Real.exp_pos _).le

private lemma unbounded_max_log_of_asymptoticDegreeOn_top {X : Set ℝ} {g : ℝ → ℝ}
    (hd : asymptoticDegreeOn X g = ⊤) :
    ∀ M : ℝ, ∃ᶠ x in atTop ⊓ 𝓟 X, M ≤ |max (Real.log |g x|) 0| := by
  intro M
  have hlt : ((1 : ℝ) : EReal) < Filter.limsup (logNormDivLog g) (atTop ⊓ 𝓟 X) := by
    rw [← asymptoticDegreeOn_def, hd]; exact EReal.coe_lt_top 1
  refine ((Filter.frequently_lt_of_lt_limsup (by isBoundedDefault) hlt).and_eventually
    (eventually_gt_on X (max 1 (Real.exp M)))).mono fun x ⟨h1, hx⟩ ↦ ?_
  have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hgne : ‖g x‖ ≠ 0 :=
    fun h0 ↦ not_lt_bot (by rw [logNormDivLog_of_norm_eq_zero h0] at h1; exact h1)
  rw [logNormDivLog_of_norm_ne_zero hgne, Real.norm_eq_abs] at h1
  have hlog : Real.log x < Real.log |g x| := by
    have := (lt_div_iff₀ (Real.log_pos hx1)).mp (by exact_mod_cast h1 : (1 : ℝ) < _); linarith
  have hMlog : M < Real.log x :=
    (Real.lt_log_iff_exp_lt (zero_lt_one.trans hx1)).mpr (lt_of_le_of_lt (le_max_right _ _) hx)
  rw [abs_of_nonneg (le_max_right _ _)]; exact (hMlog.trans hlog).le.trans (le_max_left _ _)

private lemma max_log_le_add_of_le_mul_add {a b C c : ℝ} (hC : 1 ≤ C) (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : a ≤ C * b + c) :
    max (Real.log a) 0 ≤ max (Real.log b) 0 + Real.log (C + c) := by
  have hlogCc : 0 ≤ Real.log (C + c) := Real.log_nonneg (by linarith)
  rcases le_or_gt a 1 with ha1 | ha1
  · rw [max_eq_right (Real.log_nonpos ha ha1)]; exact add_nonneg (le_max_right _ _) hlogCc
  · have hmax1 : 1 ≤ max b 1 := le_max_right _ _
    have hprod : a ≤ (C + c) * max b 1 := by
      have := mul_le_mul_of_nonneg_left (le_max_left b 1) (by linarith : 0 ≤ C)
      have := le_mul_of_one_le_right hc hmax1; linarith
    have hlog_max : Real.log (max b 1) = max (Real.log b) 0 := by
      rcases le_or_gt b 1 with hb1 | hb1
      · rw [max_eq_right hb1, Real.log_one, max_eq_right (Real.log_nonpos hb hb1)]
      · rw [max_eq_left hb1.le, max_eq_left (Real.log_pos hb1).le]
    have hlog_le : Real.log a ≤ Real.log (C + c) + max (Real.log b) 0 := by
      rw [← hlog_max, ← Real.log_mul (by linarith) (lt_of_lt_of_le zero_lt_one hmax1).ne']
      exact Real.log_le_log (zero_lt_one.trans ha1) hprod
    rw [max_eq_left (Real.log_pos ha1).le]; linarith

private lemma neg_inv_log_le_two_mul {a b K : ℝ} (hK : 1 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hle : a ≤ K * b) (hb_small : b < Real.exp (-(2 * Real.log K))) (hb_lt1 : b < 1) :
    |-(Real.log a)⁻¹| ≤ 2 * |-(Real.log b)⁻¹| := by
  rcases eq_or_lt_of_le ha with rfl | hapos
  · simp
  · have hbpos : 0 < b := by
      by_contra hnb; push Not at hnb; rw [le_antisymm hnb hb, mul_zero] at hle; linarith
    have hlogb_neg : Real.log b < 0 := Real.log_neg hbpos hb_lt1
    have hlogb_lt : Real.log b < -(2 * Real.log K) := (Real.log_lt_iff_lt_exp hbpos).mpr hb_small
    have hloga_le : Real.log a ≤ Real.log K + Real.log b :=
      (Real.log_le_log hapos hle).trans_eq (Real.log_mul (by linarith) hbpos.ne')
    have hloga_neg : Real.log a < 0 := by linarith
    rw [abs_of_pos (neg_pos.mpr (inv_neg''.mpr hloga_neg)),
      abs_of_pos (neg_pos.mpr (inv_neg''.mpr hlogb_neg)), ← inv_neg, ← inv_neg]
    calc (-Real.log a)⁻¹ ≤ ((1 / 2 : ℝ) * (-Real.log b))⁻¹ := inv_anti₀ (by linarith) (by linarith)
      _ = 2 * (-Real.log b)⁻¹ := by rw [mul_inv]; ring

private lemma perturbedDom_asymptoticDegreeOn_le {X : Set ℝ} {f g : ℝ → ℝ}
    (hX : (atTop ⊓ 𝓟 X).NeBot) (hP : PerturbedDom X f g) :
    asymptoticDegreeOn X f ≤ asymptoticDegreeOn X g := by
  cases hP with
  | bigO hO => exact asymptoticDegreeOn_le_of_isBigO hO
  | addConst C c hC hc hbound hunb =>
    refine asymptoticDegreeOn_le_of_le_mul_add hC (Eventually.of_forall fun _ ↦ hc) hbound
      ((?_ : asymptoticDegreeOn X (fun _ : ℝ ↦ c) ≤ 0).trans
        (zero_le_asymptoticDegreeOn_of_unbounded hunb))
    by_cases hc0 : c = 0
    · subst hc0; exact le_trans (asymptoticDegreeOn_zero X).le bot_le
    · rw [asymptoticDegreeOn_const_of_ne_zero X hc0]
  | expDecay C c r hC hc hr hbound _ =>
    refine asymptoticDegreeOn_le_of_le_mul_add hC
      (Eventually.of_forall fun _ ↦ mul_nonneg hc (Real.exp_pos _).le) hbound ?_
    by_cases hc0 : c = 0
    · subst hc0; rw [show (fun x : ℝ ↦ (0 : ℝ) * Real.exp (-r * x)) = 0 by ext; simp,
        asymptoticDegreeOn_zero]; exact bot_le
    · rw [asymptoticDegreeOn_const_mul hc0, asymptoticDegreeOn_exp_neg_mul hr]; exact bot_le
  | invDecay C c hC hc hbound hfreq =>
    refine asymptoticDegreeOn_le_of_le_mul_add hC
      ((eventually_gt_on X 0).mono fun _ hx ↦ mul_nonneg hc (inv_pos.mpr hx).le) hbound
      ((?_ : asymptoticDegreeOn X (fun x : ℝ ↦ c * x⁻¹) ≤ ((-1 : ℝ) : EReal)).trans
        (neg_one_le_asymptoticDegreeOn_of_frequently_inv hfreq))
    by_cases hc0 : c = 0
    · subst hc0; rw [show (fun x : ℝ ↦ (0 : ℝ) * x⁻¹) = 0 by ext; simp,
        asymptoticDegreeOn_zero]; exact bot_le
    · rw [asymptoticDegreeOn_const_mul hc0, asymptoticDegreeOn_congr
        ((eventually_gt_on X 0).mono fun x _ ↦ (Real.rpow_neg_one x).symm),
        asymptoticDegreeOn_rpow X]

private lemma perturbedDom_to_linear {X : Set ℝ} {f g : ℝ → ℝ} (hP : PerturbedDom X f g) :
    ∃ C ≥ (1 : ℝ), ∃ c ≥ (0 : ℝ), ∀ᶠ x in atTop ⊓ 𝓟 X, |f x| ≤ C * |g x| + c := by
  cases hP with
  | bigO hO =>
    obtain ⟨C, _, hfg⟩ := isBigO_iff'.mp hO
    refine ⟨max C 1, le_max_right _ _, 0, le_rfl, hfg.mono fun x hx ↦ ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hx; rw [add_zero]
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  | addConst C c hC hc hbound _ => exact ⟨C, hC, c, hc, hbound⟩
  | expDecay C c r hC hc hr hbound _ =>
    refine ⟨C, hC, c, hc, ?_⟩
    filter_upwards [hbound, eventually_gt_on X 0] with x hx hxpos
    nlinarith [Real.exp_le_one_iff.mpr (by nlinarith : -r * x ≤ 0)]
  | invDecay C c hC hc hbound _ =>
    refine ⟨C, hC, c, hc, ?_⟩
    filter_upwards [hbound, eventually_gt_on X 1] with x hx hx1
    nlinarith [inv_le_one_of_one_le₀ hx1.le]

private lemma eventually_le_exp_add_linear {r s : ℝ} (hr : 0 < r) :
    ∀ᶠ t in atTop, t ≤ r * Real.exp t + s * t := by
  have hlim : Tendsto (fun t : ℝ ↦ t / Real.exp t) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) (1 : ℝ) zero_lt_one).congr'
      ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun t _ ↦ by
        dsimp only; rw [Real.rpow_one, neg_one_mul, Real.exp_neg, div_eq_mul_inv])
  filter_upwards [hlim.eventually (Iio_mem_nhds (div_pos hr (by positivity : 0 < |s| + 2))),
    Filter.eventually_gt_atTop (0 : ℝ)] with t ht htpos
  have hmul : (|s| + 2) * t < r * Real.exp t :=
    (mul_lt_mul_of_pos_left ((div_lt_iff₀ (Real.exp_pos t)).mp ht) (by positivity)).trans_eq
      (by field_simp)
  have hs_le : -s * t ≤ |s| * t := mul_le_mul_of_nonneg_right (neg_le_abs s) htpos.le
  linarith

private lemma perturbedDom_step_bot_expDecay {X : Set ℝ} {f g : ℝ → ℝ} {C c r : ℝ}
    (hC : 1 ≤ C) (hc : 0 ≤ c) (hr : 0 < r) (hbot : asymptoticDegreeOn X g = ⊥)
    (hbound : ∀ᶠ x in atTop ⊓ 𝓟 X, |f x| ≤ C * |g x| + c * Real.exp (-r * x))
    (hfreq : ∀ ε > 0, ∃ᶠ x in atTop ⊓ 𝓟 X, Real.exp (-ε * x) ≤ |g x|) :
    PerturbedDom X (fun x ↦ -(Real.log |f x|)⁻¹) (fun x ↦ -(Real.log |g x|)⁻¹) := by
  have hsmall_g := eventually_abs_lt_of_asymptoticDegreeOn_bot hbot (2 * C)
  have hinv_freq : ∀ M : ℝ, ∃ᶠ x in atTop ⊓ 𝓟 X, M * x⁻¹ ≤ |-(Real.log |g x|)⁻¹| := by
    intro M; set M' := max M 1
    have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ((hfreq M'⁻¹ (inv_pos.mpr hM')).and_eventually
      (hsmall_g.and (eventually_gt_on X 0))).mono fun x ⟨hge, ⟨_, hglt1⟩, hxpos⟩ ↦ ?_
    have hlog_neg : Real.log |g x| < 0 :=
      Real.log_neg (lt_of_lt_of_le (Real.exp_pos _) hge) hglt1
    have hlog_ge : -(M'⁻¹ * x) ≤ Real.log |g x| := by
      have := Real.log_le_log (Real.exp_pos _) hge; rw [Real.log_exp] at this; linarith
    have hinv_ge : M' * x⁻¹ ≤ (-Real.log |g x|)⁻¹ := by
      have := inv_anti₀ (neg_pos.mpr hlog_neg) (by linarith : -Real.log |g x| ≤ M'⁻¹ * x)
      rwa [mul_inv, inv_inv] at this
    rw [abs_of_pos (neg_pos.mpr (inv_neg''.mpr hlog_neg)), ← inv_neg]
    exact (mul_le_mul_of_nonneg_right (le_max_left M 1) (inv_pos.mpr hxpos).le).trans hinv_ge
  refine PerturbedDom.invDecay 2 (2 / r) (by norm_num) (by positivity) ?_ hinv_freq
  filter_upwards [hbound, hsmall_g, eventually_gt_on X 0,
    eventually_gt_on X ((2 * |Real.log (2 * c + 1)|) / r)] with x hbx ⟨hgs1, hgs2⟩ hxpos hxr
  have hrx : 2 * |Real.log (2 * c + 1)| < r * x := by linarith [(div_lt_iff₀ hr).mp hxr]
  rcases le_or_gt (c * Real.exp (-r * x)) (C * |g x|) with hdom | hdom
  · have hstep2 := neg_inv_log_le_two_mul (by linarith : 1 ≤ 2 * C) (abs_nonneg (f x))
      (abs_nonneg (g x)) (by linarith : |f x| ≤ (2 * C) * |g x|) hgs1 hgs2
    linarith [mul_nonneg (by positivity : 0 ≤ 2 / r) (inv_pos.mpr hxpos).le]
  · rcases eq_or_lt_of_le (abs_nonneg (f x)) with hf0 | hfpos
    · rw [← hf0]; simp only [Real.log_zero, inv_zero, neg_zero, abs_zero]; positivity
    · have hfle : |f x| ≤ (2 * c + 1) * Real.exp (-r * x) := by nlinarith [Real.exp_pos (-r * x)]
      have hloga : Real.log |f x| ≤ Real.log (2 * c + 1) - r * x := by
        have := (Real.log_le_log hfpos hfle).trans_eq
          (by rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp]); linarith
      have hrx_pos : 0 < r / 2 * x := by positivity
      have hloga_le : Real.log |f x| ≤ -(r / 2 * x) := by
        linarith [le_abs_self (Real.log (2 * c + 1))]
      have hloga_neg : Real.log |f x| < 0 := lt_of_le_of_lt hloga_le (neg_lt_zero.mpr hrx_pos)
      rw [abs_of_pos (neg_pos.mpr (inv_neg''.mpr hloga_neg)), ← inv_neg]
      have hinv_le : (-Real.log |f x|)⁻¹ ≤ (r / 2 * x)⁻¹ := inv_anti₀ hrx_pos (by linarith)
      have hsimp : (r / 2 * x)⁻¹ = (2 / r) * x⁻¹ := by field_simp
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (-(Real.log |g x|)⁻¹))]

private lemma perturbedDom_step {X : Set ℝ} {f g : ℝ → ℝ}
    (hP : PerturbedDom X f g) (hd : asymptoticDegreeOn X f = asymptoticDegreeOn X g) :
    (logExpDegreeStepOn X f 1).1 = (logExpDegreeStepOn X g 1).1 ∧
    PerturbedDom (logExpDegreeStepOn X f 1).1 (logExpDegreeStepOn X f 1).2
      (logExpDegreeStepOn X g 1).2 := by
  rw [logExpDegreeStepOn_succ, logExpDegreeStepOn_succ,
    logExpDegreeStepOn_zero, logExpDegreeStepOn_zero]
  dsimp only; rw [hd]; set d := asymptoticDegreeOn X g
  by_cases htop : d = ⊤
  · simp only [htop, ↓reduceIte]; refine ⟨trivial, ?_⟩
    obtain ⟨C, hC, c, hc, hbound⟩ := perturbedDom_to_linear hP
    refine PerturbedDom.addConst 1 (Real.log (C + c)) le_rfl (Real.log_nonneg (by linarith)) ?_
      (unbounded_max_log_of_asymptoticDegreeOn_top htop)
    filter_upwards [hbound] with x hx
    rw [one_mul, abs_of_nonneg (le_max_right (Real.log |f x|) 0),
      abs_of_nonneg (le_max_right (Real.log |g x|) 0)]
    exact max_log_le_add_of_le_mul_add hC hc (abs_nonneg _) (abs_nonneg _) hx
  · simp only [htop, ↓reduceIte]
    by_cases hbot : d = ⊥
    · simp only [hbot, ↓reduceIte]; refine ⟨trivial, ?_⟩
      cases hP with
      | bigO hO =>
        obtain ⟨C, _, hfg⟩ := isBigO_iff'.mp hO
        refine PerturbedDom.bigO (IsBigO.of_bound 2 ?_)
        filter_upwards [hfg, eventually_abs_lt_of_asymptoticDegreeOn_bot hbot (max C 1)]
          with x hfx ⟨hgs1, hgs2⟩
        rw [Real.norm_eq_abs, Real.norm_eq_abs] at hfx ⊢
        exact neg_inv_log_le_two_mul (le_max_right _ _) (abs_nonneg _) (abs_nonneg _)
          (hfx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))) hgs1 hgs2
      | addConst _ _ _ _ _ hunb =>
        exact absurd (hbot ▸ zero_le_asymptoticDegreeOn_of_unbounded hunb)
          (not_le_of_gt (EReal.bot_lt_coe 0))
      | invDecay _ _ _ _ _ hfreq =>
        exact absurd (hbot ▸ neg_one_le_asymptoticDegreeOn_of_frequently_inv hfreq)
          (not_le_of_gt (EReal.bot_lt_coe (-1)))
      | expDecay C c r hC hc hr hbound hfreq =>
        exact perturbedDom_step_bot_expDecay hC hc hr hbot hbound hfreq
    · simp only [hbot, ↓reduceIte]; refine ⟨trivial, ?_⟩
      set s : ℝ := d.toReal
      have hds : d = (s : EReal) := (EReal.coe_toReal htop hbot).symm
      have hfreq_exp := frequently_exp_neg_mul_of_asymptoticDegreeOn_eq hds
      cases hP with
      | bigO hO =>
        exact PerturbedDom.bigO
          ((hO.comp_tendsto (tendsto_exp_atTop_inf_principal X)).mul (isBigO_refl _ _))
      | addConst C c hC hc hbound hunb =>
        have h0le : 0 ≤ s := by
          have h0 := zero_le_asymptoticDegreeOn_of_unbounded hunb
          rw [show asymptoticDegreeOn X g = (s : EReal) from hds] at h0; exact_mod_cast h0
        rcases eq_or_lt_of_le h0le with hs0 | hspos
        · refine PerturbedDom.addConst C c hC hc
            (((tendsto_exp_atTop_inf_principal X).eventually hbound).mono fun _ ht ↦ by
              simp [← hs0, ht])
            fun M ↦ frequently_exp_preimage_of_mem
              (((hunb M).and_eventually (eventually_gt_on X 1)).mono fun x ⟨hM, hx1⟩ ↦ ⟨hx1, by
                rw [Real.exp_log (zero_lt_one.trans hx1), ← hs0]; simpa using hM⟩)
        · refine PerturbedDom.expDecay C c s hC hc hspos ?_ hfreq_exp
          filter_upwards [(tendsto_exp_atTop_inf_principal X).eventually hbound] with t ht
          rw [abs_mul_exp, abs_mul_exp]; nlinarith [Real.exp_pos (-s * t)]
      | expDecay C c r hC hc hr hbound _ =>
        refine PerturbedDom.expDecay C c 1 hC hc zero_lt_one ?_ hfreq_exp
        filter_upwards [(tendsto_exp_atTop_inf_principal X).eventually hbound,
          (eventually_le_exp_add_linear (s := s) hr).filter_mono inf_le_left] with t ht hdom
        rw [abs_mul_exp, abs_mul_exp]
        have hexp_le : Real.exp (-r * Real.exp t) * Real.exp (-s * t) ≤ Real.exp (-1 * t) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
        nlinarith [Real.exp_pos (-s * t)]
      | invDecay C c hC hc hbound hfreq =>
        have hm1le : -1 ≤ s := by
          have h0 := neg_one_le_asymptoticDegreeOn_of_frequently_inv hfreq
          rw [show asymptoticDegreeOn X g = (s : EReal) from hds] at h0; exact_mod_cast h0
        rcases eq_or_lt_of_le hm1le with hsm1 | hsm1
        · refine PerturbedDom.addConst C c hC hc ?_ fun M ↦ ?_
          · filter_upwards [(tendsto_exp_atTop_inf_principal X).eventually hbound] with t ht
            rw [abs_mul_exp, abs_mul_exp]
            have hmul1 : (Real.exp t)⁻¹ * Real.exp (-s * t) = 1 := by
              rw [← hsm1]; simp [← Real.exp_neg, ← Real.exp_add]
            nlinarith [Real.exp_pos (-s * t)]
          · refine frequently_exp_preimage_of_mem
              (((hfreq M).and_eventually (eventually_gt_on X 1)).mono fun x ⟨hM, hx1⟩ ↦ ⟨hx1, ?_⟩)
            have hxpos : 0 < x := zero_lt_one.trans hx1
            rw [Real.exp_log hxpos, abs_mul_exp, ← hsm1]
            rw [show Real.exp (-(-1 : ℝ) * Real.log x) = x by simp [Real.exp_log hxpos]]
            calc M = M * x⁻¹ * x := by field_simp [hxpos.ne']
              _ ≤ |g x| * x := mul_le_mul_of_nonneg_right hM hxpos.le
        · refine PerturbedDom.expDecay C c (s + 1) hC hc (by linarith) ?_ hfreq_exp
          filter_upwards [(tendsto_exp_atTop_inf_principal X).eventually hbound] with t ht
          rw [abs_mul_exp, abs_mul_exp]
          have hmul_exp : (Real.exp t)⁻¹ * Real.exp (-s * t) = Real.exp (-(s + 1) * t) := by
            rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
          nlinarith [Real.exp_pos (-s * t)]

/-- Along an unbounded set `X`, `f =O[atTop ⊓ 𝓟 X] g` implies
`logExpDegreeOn X f ≤ logExpDegreeOn X g`. -/
theorem logExpDegreeOn_le_of_isBigO {X : Set ℝ} {f g : ℝ → ℝ}
    (hX : (atTop ⊓ 𝓟 X).NeBot) (h : f =O[atTop ⊓ 𝓟 X] g) :
    logExpDegreeOn X f ≤ logExpDegreeOn X g := by
  rw [logExpDegreeOn_def, logExpDegreeOn_def, toLex_le_iff_forall_first]
  have hstep : ∀ n : ℕ, (∀ j < n, logExpDegreeCoordOn X f j = logExpDegreeCoordOn X g j) →
      (logExpDegreeStepOn X f n).1 = (logExpDegreeStepOn X g n).1 ∧
      PerturbedDom (logExpDegreeStepOn X f n).1 (logExpDegreeStepOn X f n).2
        (logExpDegreeStepOn X g n).2 := by
    intro n; induction n with
    | zero =>
      intro _; rw [logExpDegreeStepOn_zero, logExpDegreeStepOn_zero]
      exact ⟨rfl, PerturbedDom.bigO h⟩
    | succ n ih =>
      intro hpre
      obtain ⟨hdom, hP⟩ := ih (fun j hj ↦ hpre j (Nat.lt_succ_of_lt hj))
      have hdn : asymptoticDegreeOn (logExpDegreeStepOn X f n).1 (logExpDegreeStepOn X f n).2 =
          asymptoticDegreeOn (logExpDegreeStepOn X f n).1 (logExpDegreeStepOn X g n).2 := by
        have h' := hpre n (Nat.lt_succ_self n)
        rw [logExpDegreeCoordOn_def, logExpDegreeCoordOn_def, ← hdom] at h'; exact h'
      have hg1 : logExpDegreeStepOn X g (n + 1) =
          logExpDegreeStepOn (logExpDegreeStepOn X f n).1 (logExpDegreeStepOn X g n).2 1 := by
        rw [logExpDegreeStepOn_add X g n 1, ← hdom]
      rw [logExpDegreeStepOn_add X f n 1, hg1]; exact perturbedDom_step hP hdn
  intro n hpre
  obtain ⟨hdom, hP⟩ := hstep n hpre
  rw [logExpDegreeCoordOn_def, logExpDegreeCoordOn_def, ← hdom]
  exact perturbedDom_asymptoticDegreeOn_le (neBot_logExpDegreeStepOn hX f n) hP

/-- Along an unbounded set `X`, `f =Θ[atTop ⊓ 𝓟 X] g` implies
`logExpDegreeOn X f = logExpDegreeOn X g`. -/
theorem logExpDegreeOn_eq_of_isTheta {X : Set ℝ} {f g : ℝ → ℝ}
    (hX : (atTop ⊓ 𝓟 X).NeBot) (h : f =Θ[atTop ⊓ 𝓟 X] g) :
    logExpDegreeOn X f = logExpDegreeOn X g :=
  le_antisymm (logExpDegreeOn_le_of_isBigO hX h.isBigO)
    (logExpDegreeOn_le_of_isBigO hX h.symm.isBigO)

/-- `logDegreeOn` is monotone with respect to set inclusion `X ⊆ Y`. -/
theorem logDegreeOn_mono_set {X Y : Set ℝ} (hXY : X ⊆ Y) (f : ℝ → ℝ) :
    logDegreeOn X f ≤ logDegreeOn Y f := by
  rw [logDegreeOn_def, logDegreeOn_def, toLex_le_iff_forall_first]
  have hstep : ∀ n : ℕ, (∀ j < n, logDegreeCoordOn X f j = logDegreeCoordOn Y f j) →
      (logDegreeStepOn X f n).1 ⊆ (logDegreeStepOn Y f n).1 ∧
      (logDegreeStepOn X f n).2 = (logDegreeStepOn Y f n).2 := by
    intro n; induction n with
    | zero => intro _; rw [logDegreeStepOn_zero, logDegreeStepOn_zero]; exact ⟨hXY, rfl⟩
    | succ n ih =>
      intro hpre; obtain ⟨hsub, hfun⟩ := ih (fun j hj ↦ hpre j (Nat.lt_succ_of_lt hj))
      have hd : asymptoticDegreeOn (logDegreeStepOn X f n).1 (logDegreeStepOn X f n).2 =
          asymptoticDegreeOn (logDegreeStepOn Y f n).1 (logDegreeStepOn Y f n).2 := by
        simpa only [logDegreeCoordOn_def] using hpre n (Nat.lt_succ_self n)
      rw [logDegreeStepOn_succ, logDegreeStepOn_succ]; dsimp only; rw [← hd]
      split_ifs
      · exact ⟨hsub, hfun⟩
      · exact ⟨Set.preimage_mono hsub, by rw [hfun]⟩
  intro n hpre; obtain ⟨hsub, hfun⟩ := hstep n hpre
  rw [logDegreeCoordOn_def, logDegreeCoordOn_def, hfun]; exact asymptoticDegreeOn_mono_set hsub _

/-- `logExpDegreeOn` is monotone with respect to set inclusion `X ⊆ Y`. -/
theorem logExpDegreeOn_mono_set {X Y : Set ℝ} (hXY : X ⊆ Y) (f : ℝ → ℝ) :
    logExpDegreeOn X f ≤ logExpDegreeOn Y f := by
  rw [logExpDegreeOn_def, logExpDegreeOn_def, toLex_le_iff_forall_first]
  have hstep : ∀ n : ℕ, (∀ j < n, logExpDegreeCoordOn X f j = logExpDegreeCoordOn Y f j) →
      (logExpDegreeStepOn X f n).1 ⊆ (logExpDegreeStepOn Y f n).1 ∧
      (logExpDegreeStepOn X f n).2 = (logExpDegreeStepOn Y f n).2 := by
    intro n; induction n with
    | zero => intro _; rw [logExpDegreeStepOn_zero, logExpDegreeStepOn_zero]; exact ⟨hXY, rfl⟩
    | succ n ih =>
      intro hpre; obtain ⟨hsub, hfun⟩ := ih (fun j hj ↦ hpre j (Nat.lt_succ_of_lt hj))
      have hd : asymptoticDegreeOn (logExpDegreeStepOn X f n).1 (logExpDegreeStepOn X f n).2 =
          asymptoticDegreeOn (logExpDegreeStepOn Y f n).1 (logExpDegreeStepOn Y f n).2 := by
        simpa only [logExpDegreeCoordOn_def] using hpre n (Nat.lt_succ_self n)
      rw [logExpDegreeStepOn_succ, logExpDegreeStepOn_succ]; dsimp only; rw [← hd]
      split_ifs
      · exact ⟨hsub, by rw [hfun]⟩
      · exact ⟨hsub, by rw [hfun]⟩
      · exact ⟨Set.preimage_mono hsub, by rw [hfun]⟩
  intro n hpre; obtain ⟨hsub, hfun⟩ := hstep n hpre
  rw [logExpDegreeCoordOn_def, logExpDegreeCoordOn_def, hfun]
  exact asymptoticDegreeOn_mono_set hsub _

/-- `f =O[atTop] g` implies `logDegree f ≤ logDegree g`. -/
theorem logDegree_le_of_isBigO {f g : ℝ → ℝ} (h : f =O[atTop] g) :
    logDegree f ≤ logDegree g := by
  rw [logDegree_def, logDegree_def]; exact logDegreeOn_le_of_isBigO (by simpa using h)

/-- `f =Θ[atTop] g` implies `logDegree f = logDegree g`. -/
theorem logDegree_eq_of_isTheta {f g : ℝ → ℝ} (h : f =Θ[atTop] g) :
    logDegree f = logDegree g := by
  rw [logDegree_def, logDegree_def]; exact logDegreeOn_eq_of_isTheta (by simpa using h)

/-- `f =O[atTop] g` implies `logExpDegree f ≤ logExpDegree g`. -/
theorem logExpDegree_le_of_isBigO {f g : ℝ → ℝ} (h : f =O[atTop] g) :
    logExpDegree f ≤ logExpDegree g := by
  have hU : (atTop ⊓ 𝓟 (Set.univ : Set ℝ)).NeBot := by
    rw [principal_univ, inf_top_eq]; infer_instance
  rw [logExpDegree_def, logExpDegree_def]; exact logExpDegreeOn_le_of_isBigO hU (by simpa using h)

/-- `f =Θ[atTop] g` implies `logExpDegree f = logExpDegree g`. -/
theorem logExpDegree_eq_of_isTheta {f g : ℝ → ℝ} (h : f =Θ[atTop] g) :
    logExpDegree f = logExpDegree g :=
  le_antisymm (logExpDegree_le_of_isBigO h.isBigO) (logExpDegree_le_of_isBigO h.symm.isBigO)

end ComparisonAndMonotonicity

section ElementaryEvaluations

private lemma neBot_atTop_inf_univ : (atTop ⊓ 𝓟 (Set.univ : Set ℝ)).NeBot := by
  rw [principal_univ, inf_top_eq]; infer_instance

private lemma exp_rpow_mul_exp_neg (a x : ℝ) : Real.exp x ^ a * Real.exp (-(a * x)) = 1 := by
  rw [← Real.exp_mul, ← Real.exp_add, show x * a + -(a * x) = 0 by ring, Real.exp_zero]

private lemma toLex_eq_finTailSeq_cons {c : ℕ → EReal} {a : EReal} {v : List EReal}
    (h0 : c 0 = a) (hs : ∀ k, c (1 + k) = finTailSeq v k) :
    toLex c = toLex (finTailSeq (a :: v)) := by
  congr 1; ext (_ | k)
  · simpa [finTailSeq_apply] using h0
  · rw [finTailSeq_cons_succ, Nat.add_comm k 1]; exact hs k

private lemma logExpDegree_eq_of_logDegree_eq_finite {f : ℝ → ℝ} {c : ℕ → EReal}
    (h : logDegree f = toLex c) (hfin : ∀ k, c k ≠ ⊥ ∧ c k ≠ ⊤) : logExpDegree f = toLex c := by
  rw [logDegree_def, logDegreeOn_def] at h
  have hc : logDegreeCoordOn Set.univ f = c := congrArg ofLex h
  rw [logExpDegree_def, ← logDegreeOn_eq_logExpDegreeOn_of_hasFiniteLogDegreeOn
    ((hasFiniteLogDegreeOn_iff _ _).mpr fun k ↦ by rw [hc]; exact hfin k), logDegreeOn_def, hc]

/-- The zero function has iterated logarithmic degree `(⊥, ⊥, ...)`. -/
@[simp] theorem logDegree_zero : logDegree (0 : ℝ → ℝ) = toLex (fun _ ↦ (⊥ : EReal)) := by
  rw [logDegree_def, logDegreeOn_def]; congr 1; ext k
  exact logDegreeCoordOn_eq_bot_of_le
    (by rw [logDegreeCoordOn_zero]; exact asymptoticDegreeOn_zero Set.univ) (Nat.zero_le k)

/-- The zero function has logexponential degree `(⊥, ⊥, ...)`. -/
@[simp] theorem logExpDegree_zero : logExpDegree (0 : ℝ → ℝ) = toLex (fun _ ↦ (⊥ : EReal)) := by
  have hstep : ∀ k : ℕ, logExpDegreeStepOn Set.univ (0 : ℝ → ℝ) k = (Set.univ, 0) := by
    intro k; induction k with
    | zero => exact logExpDegreeStepOn_zero _ _
    | succ k ih =>
      rw [logExpDegreeStepOn_succ]; dsimp only; rw [ih, asymptoticDegreeOn_zero]
      simp [show (fun _ : ℝ ↦ (0 : ℝ)) = (0 : ℝ → ℝ) from rfl]
  rw [logExpDegree_def, logExpDegreeOn_def]; congr 1; ext k
  rw [logExpDegreeCoordOn_def, hstep k, asymptoticDegreeOn_zero]

/-- The zero function has lower logexponential degree `(⊥, ⊥, ...)`. -/
@[simp] theorem lowerLogExpDegree_zero :
    lowerLogExpDegree (0 : ℝ → ℝ) = toLex (fun _ ↦ (⊥ : EReal)) := by
  have hU := neBot_atTop_inf_univ
  have hstep : ∀ k : ℕ, lowerLogExpDegreeStepOn Set.univ (0 : ℝ → ℝ) k = (Set.univ, 0) := by
    intro k; induction k with
    | zero => exact lowerLogExpDegreeStepOn_zero _ _
    | succ k ih =>
      rw [lowerLogExpDegreeStepOn_succ]; dsimp only; rw [ih, lowerAsymptoticDegreeOn_zero Set.univ]
      simp [show (fun _ : ℝ ↦ (0 : ℝ)) = (0 : ℝ → ℝ) from rfl]
  rw [lowerLogExpDegree_def, lowerLogExpDegreeOn_def]; congr 1; ext k
  rw [lowerLogExpDegreeCoordOn_def, hstep k, lowerAsymptoticDegreeOn_zero Set.univ]

/-- Any nonzero constant function has iterated logarithmic degree `(0, 0, ...)`. -/
theorem logDegree_const_of_ne_zero {c : ℝ} (hc : c ≠ 0) :
    logDegree (fun _ : ℝ ↦ c) = toLex (fun _ ↦ (0 : EReal)) := by
  have hU := neBot_atTop_inf_univ
  have hstep : ∀ k : ℕ, logDegreeStepOn Set.univ (fun _ : ℝ ↦ c) k = (Set.univ, fun _ ↦ c) := by
    intro k; induction k with
    | zero => exact logDegreeStepOn_zero _ _
    | succ k ih =>
      rw [logDegreeStepOn_succ]; dsimp only
      rw [ih, asymptoticDegreeOn_const_of_ne_zero Set.univ hc]; simp
  rw [logDegree_def, logDegreeOn_def]; congr 1; ext k
  rw [logDegreeCoordOn_def, hstep k, asymptoticDegreeOn_const_of_ne_zero Set.univ hc]

/-- Any nonzero constant function has logexponential degree `(0, 0, ...)`. -/
theorem logExpDegree_const_of_ne_zero {c : ℝ} (hc : c ≠ 0) :
    logExpDegree (fun _ : ℝ ↦ c) = toLex (fun _ ↦ (0 : EReal)) :=
  logExpDegree_eq_of_logDegree_eq_finite (logDegree_const_of_ne_zero hc) fun _ ↦ by simp

/-- Any nonzero constant function has lower logexponential degree `(0, 0, ...)`. -/
theorem lowerLogExpDegree_const_of_ne_zero {c : ℝ} (hc : c ≠ 0) :
    lowerLogExpDegree (fun _ : ℝ ↦ c) = toLex (fun _ ↦ (0 : EReal)) := by
  have hU := neBot_atTop_inf_univ
  have hstep : ∀ k : ℕ,
      lowerLogExpDegreeStepOn Set.univ (fun _ : ℝ ↦ c) k = (Set.univ, fun _ ↦ c) := by
    intro k; induction k with
    | zero => exact lowerLogExpDegreeStepOn_zero _ _
    | succ k ih =>
      rw [lowerLogExpDegreeStepOn_succ]; dsimp only
      rw [ih, lowerAsymptoticDegreeOn_const_of_ne_zero Set.univ hc]; simp
  rw [lowerLogExpDegree_def, lowerLogExpDegreeOn_def]; congr 1; ext k
  rw [lowerLogExpDegreeCoordOn_def, hstep k, lowerAsymptoticDegreeOn_const_of_ne_zero Set.univ hc]

/-- The real power `x ↦ x ^ a` has iterated logarithmic degree `(a, 0, 0, ...)`. -/
theorem logDegree_rpow (a : ℝ) :
    logDegree (fun x : ℝ ↦ x ^ a) = toLex (finTailSeq [(a : EReal)]) := by
  have hU := neBot_atTop_inf_univ
  have h1 : logDegreeStepOn Set.univ (fun x : ℝ ↦ x ^ a) 1 = (Set.univ, fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [logDegreeStepOn_succ, logDegreeStepOn_zero]; dsimp only
    rw [asymptoticDegreeOn_rpow Set.univ a]; simp [EReal.toReal_coe,
      funext (exp_rpow_mul_exp_neg a)]
  rw [logDegree_def, logDegreeOn_def]
  refine toLex_eq_finTailSeq_cons (by rw [logDegreeCoordOn_zero,
    asymptoticDegreeOn_rpow Set.univ a])
    fun k ↦ by
      rw [logDegreeCoordOn_add, h1]
      have hc := congrFun (congrArg ofLex (logDegree_const_of_ne_zero (c := (1 : ℝ)) one_ne_zero)) k
      simpa [logDegree_def, logDegreeOn_def, finTailSeq_apply] using hc

/-- The real power `x ↦ x ^ a` has logexponential degree `(a, 0, 0, ...)`. -/
theorem logExpDegree_rpow (a : ℝ) :
    logExpDegree (fun x : ℝ ↦ x ^ a) = toLex (finTailSeq [(a : EReal)]) :=
  logExpDegree_eq_of_logDegree_eq_finite (logDegree_rpow a) fun
    | 0 => by simp [finTailSeq_apply]
    | _ + 1 => by simp [finTailSeq_apply]

/-- The real power `x ↦ x ^ a` has lower logexponential degree `(a, 0, 0, ...)`. -/
theorem lowerLogExpDegree_rpow (a : ℝ) :
    lowerLogExpDegree (fun x : ℝ ↦ x ^ a) = toLex (finTailSeq [(a : EReal)]) := by
  have hU := neBot_atTop_inf_univ
  have h1 : lowerLogExpDegreeStepOn Set.univ (fun x : ℝ ↦ x ^ a) 1 =
      (Set.univ, fun _ : ℝ ↦ (1 : ℝ)) := by
    rw [lowerLogExpDegreeStepOn_succ, lowerLogExpDegreeStepOn_zero]; dsimp only
    rw [lowerAsymptoticDegreeOn_rpow Set.univ a]
    simp [EReal.toReal_coe, funext (exp_rpow_mul_exp_neg a)]
  rw [lowerLogExpDegree_def, lowerLogExpDegreeOn_def]
  refine toLex_eq_finTailSeq_cons
    (by rw [lowerLogExpDegreeCoordOn_zero, lowerAsymptoticDegreeOn_rpow Set.univ a]) fun k ↦ by
      rw [lowerLogExpDegreeCoordOn_add, h1]
      have hc :=
        congrFun (congrArg ofLex (lowerLogExpDegree_const_of_ne_zero (c := (1 : ℝ)) one_ne_zero)) k
      simpa [lowerLogExpDegree_def, lowerLogExpDegreeOn_def, finTailSeq_apply] using hc

/-- The identity function `id : ℝ → ℝ` has iterated logarithmic degree `(1, 0, 0, ...)`. -/
theorem logDegree_id : logDegree (id : ℝ → ℝ) = toLex (finTailSeq [1]) := by
  rw [logDegree_congr (Eventually.of_forall fun x : ℝ ↦ by simp :
    (id : ℝ → ℝ) =ᶠ[atTop] fun x ↦ x ^ (1 : ℝ)), logDegree_rpow 1]; rfl

/-- The identity function `id : ℝ → ℝ` has logexponential degree `(1, 0, 0, ...)`. -/
theorem logExpDegree_id : logExpDegree (id : ℝ → ℝ) = toLex (finTailSeq [1]) := by
  rw [logExpDegree_congr (Eventually.of_forall fun x : ℝ ↦ by simp :
    (id : ℝ → ℝ) =ᶠ[atTop] fun x ↦ x ^ (1 : ℝ)), logExpDegree_rpow 1]; rfl

/-- The identity function `id : ℝ → ℝ` has lower logexponential degree `(1, 0, 0, ...)`. -/
theorem lowerLogExpDegree_id : lowerLogExpDegree (id : ℝ → ℝ) = toLex (finTailSeq [1]) := by
  rw [lowerLogExpDegree_congr (Eventually.of_forall fun x : ℝ ↦ by simp :
    (id : ℝ → ℝ) =ᶠ[atTop] fun x ↦ x ^ (1 : ℝ)), lowerLogExpDegree_rpow 1]; rfl

/-- `Real.log` has iterated logarithmic degree `(0, 1, 0, 0, ...)`. -/
theorem logDegree_log : logDegree Real.log = toLex (finTailSeq [0, 1]) := by
  have hU := neBot_atTop_inf_univ
  have h1 : logDegreeStepOn Set.univ Real.log 1 = (Set.univ, (id : ℝ → ℝ)) := by
    rw [logDegreeStepOn_succ, logDegreeStepOn_zero]; dsimp only
    rw [asymptoticDegreeOn_log Set.univ]; refine Prod.ext (by simp) (funext fun x ↦ by simp)
  rw [logDegree_def, logDegreeOn_def]
  exact toLex_eq_finTailSeq_cons (by rw [logDegreeCoordOn_zero, asymptoticDegreeOn_log Set.univ])
    fun k ↦ by
      rw [logDegreeCoordOn_add, h1]
      have hid := logDegree_id
      rw [logDegree_def, logDegreeOn_def] at hid
      exact congrFun (congrArg ofLex hid) k

/-- `Real.log` has logexponential degree `(0, 1, 0, 0, ...)`. -/
theorem logExpDegree_log : logExpDegree Real.log = toLex (finTailSeq [0, 1]) :=
  logExpDegree_eq_of_logDegree_eq_finite logDegree_log fun
    | 0 => by simp [finTailSeq_apply]
    | 1 => by
      simp only [finTailSeq_apply, List.getD_cons_succ, List.getD_cons_zero, ← EReal.coe_one]
      exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
    | _ + 2 => by simp [finTailSeq_apply]

/-- `Real.exp` has iterated logarithmic degree `(⊤, ⊤, ...)`. -/
theorem logDegree_exp : logDegree Real.exp = toLex (fun _ ↦ (⊤ : EReal)) := by
  have hU := neBot_atTop_inf_univ
  rw [logDegree_def, logDegreeOn_def]; congr 1; ext k
  exact logDegreeCoordOn_eq_top_of_le
    (by rw [logDegreeCoordOn_zero]; exact asymptoticDegreeOn_exp Set.univ) (Nat.zero_le k)

/-- `Real.exp` has logexponential degree `(⊤, 1, 0, 0, ...)`. -/
theorem logExpDegree_exp : logExpDegree Real.exp = toLex (finTailSeq [⊤, 1]) := by
  have hU := neBot_atTop_inf_univ
  have h1 : logExpDegreeStepOn Set.univ Real.exp 1 = (Set.univ, fun x : ℝ ↦ max x 0) := by
    rw [logExpDegreeStepOn_succ, logExpDegreeStepOn_zero]; dsimp only
    rw [asymptoticDegreeOn_exp Set.univ]; simp [abs_of_pos (Real.exp_pos _)]
  have hmax_id := logExpDegree_congr
    ((Filter.eventually_ge_atTop (0 : ℝ)).mono fun _ hx ↦ max_eq_left hx)
  rw [logExpDegree_def, logExpDegreeOn_def]
  exact toLex_eq_finTailSeq_cons (by rw [logExpDegreeCoordOn_zero, asymptoticDegreeOn_exp Set.univ])
    fun k ↦ by
      rw [logExpDegreeCoordOn_add, h1]
      have h' := hmax_id.trans logExpDegree_id
      rw [logExpDegree_def, logExpDegreeOn_def] at h'
      exact congrFun (congrArg ofLex h') k

/-- `Real.exp` has lower logexponential degree `(⊤, 1, 0, 0, ...)`. -/
theorem lowerLogExpDegree_exp : lowerLogExpDegree Real.exp = toLex (finTailSeq [⊤, 1]) := by
  have hU := neBot_atTop_inf_univ
  have h1 : lowerLogExpDegreeStepOn Set.univ Real.exp 1 = (Set.univ, (id : ℝ → ℝ)) := by
    rw [lowerLogExpDegreeStepOn_succ, lowerLogExpDegreeStepOn_zero]; dsimp only
    rw [lowerAsymptoticDegreeOn_exp Set.univ]
    refine Prod.ext (by simp) (funext fun x ↦ by simp [abs_of_pos (Real.exp_pos _)])
  rw [lowerLogExpDegree_def, lowerLogExpDegreeOn_def]
  exact toLex_eq_finTailSeq_cons
    (by rw [lowerLogExpDegreeCoordOn_zero, lowerAsymptoticDegreeOn_exp Set.univ])
    fun k ↦ by
      rw [lowerLogExpDegreeCoordOn_add, h1]
      have hid := lowerLogExpDegree_id
      rw [lowerLogExpDegree_def, lowerLogExpDegreeOn_def] at hid
      exact congrFun (congrArg ofLex hid) k

end ElementaryEvaluations

end Asymptotics
