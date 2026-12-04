module

public import PaperLib.Analysis.Complex.UnivalentDistortion.GrunskyCoeff

import PaperLib.Analysis.PDE.Green.ComplexPompeiu
import PaperLib.Analysis.Prestarlike.Basic
import PaperLib.NumberTheory.ModularForms.FaberPolynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Analysis.Complex.PlaneSeparation.Area
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Fourier.AreaEnergy
import TauCeti.Analysis.Green.Examples.CurveArea.Jordan
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Topology.JordanCurve.Interval

/-!
# Grunsky's Inequality for Univalent Functions

This module proves Grunsky's finite and infinite $\ell^2$-contraction inequalities for normalized
univalent functions $f \in \mathcal{S}$ (`Complex.IsSchlicht`) and their specialization to odd
univalent functions, using the universal formal Faber polynomial generating series, Gronwall's
area theorem on `{ζ : ℂ | 1 < ‖ζ‖}`, and the complex Jordan–Green–Stokes theorem.

## Main declarations

* `Complex.grunsky_ineq_fin`: Grunsky's finite $\ell^2$-contraction inequality for every
  $f \in \mathcal{S}$, $N \in \mathbb{N}$, and $x : \mathbb{N} \to \mathbb{C}$.
* `Complex.grunsky_ineq`: Grunsky's infinite $\ell^2$-contraction inequality for every weighted
  $\ell^2$ sequence $x : \mathbb{N} \to \mathbb{C}$.
* `Complex.grunsky_ineq_odd`: odd-function specialization of Grunsky's inequality for
  $\omega_{2p+1, 2q+1}(h)$.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real PowerSeries

namespace Complex

/-! ### Taylor-coefficient calculus and Faber–Grunsky Laurent expansion -/

private noncomputable def qFun (f : ℂ → ℂ) (w : ℂ) : ℂ := (dslope f 0 w)⁻¹

private noncomputable def cCoeff (f : ℂ → ℂ) (k : ℕ) : ℂ := taylorCoeffZero (qFun f) (k + 1)

private noncomputable def gExt (f : ℂ → ℂ) (ζ : ℂ) : ℂ := (f ζ⁻¹)⁻¹

private lemma dslope_zero_ne_zero {f : ℂ → ℂ} (hf : IsSchlicht f) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 w ≠ 0 := by
  rcases eq_or_ne w 0 with rfl | hw0
  · rw [dslope_same, hf.deriv_zero]; exact one_ne_zero
  · rw [dslope_of_ne _ hw0, slope_def_field, hf.map_zero, sub_zero, sub_zero]
    refine div_ne_zero (fun hfw ↦ hw0 ?_) hw0
    exact hf.injOn hw (mem_ball_self one_pos) (hfw.trans hf.map_zero.symm)

private lemma differentiableOn_qFun {f : ℂ → ℂ} (hf : IsSchlicht f) :
    DifferentiableOn ℂ (qFun f) (Metric.ball 0 1) := by
  have hd : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      hf.differentiableOn
  exact hd.inv fun _ hw ↦ dslope_zero_ne_zero hf hw

private lemma qFun_zero {f : ℂ → ℂ} (hf : IsSchlicht f) : qFun f 0 = 1 := by
  simp [qFun, dslope_same, hf.deriv_zero]

private lemma gExt_eq_mul_qFun {f : ℂ → ℂ} (hf : IsSchlicht f) {ζ : ℂ} (hζ : ζ ≠ 0) :
    gExt f ζ = ζ * qFun f ζ⁻¹ := by
  have hζi : ζ⁻¹ ≠ 0 := inv_ne_zero hζ
  rw [qFun, dslope_of_ne _ hζi, slope_def_field, hf.map_zero, sub_zero, sub_zero, inv_div, gExt]
  rw [div_eq_mul_inv]
  linear_combination (mul_inv_cancel₀ hζ).symm * (f ζ⁻¹)⁻¹

private lemma hasExteriorSchlichtExpansion_gExt {f : ℂ → ℂ} (hf : IsSchlicht f) :
    HasExteriorSchlichtExpansion (gExt f) (cCoeff f 0) (fun n ↦ cCoeff f n) := by
  rw [hasExteriorSchlichtExpansion_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro ζ hζ
    have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0] at hζ; norm_num at hζ
    have hinv_ball : ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv]
      exact inv_lt_one_of_one_lt₀ hζ
    have hf_ne : f ζ⁻¹ ≠ 0 := fun h0 ↦ inv_ne_zero hζ0
      (hf.injOn hinv_ball (mem_ball_self one_pos) (h0.trans hf.map_zero.symm))
    have hd_inv : DifferentiableAt ℂ Inv.inv ζ := differentiableAt_inv hζ0
    have hd_f : DifferentiableAt ℂ f ζ⁻¹ :=
      hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hinv_ball)
    exact ((hd_f.comp ζ hd_inv).inv hf_ne).differentiableWithinAt
  · intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    have h1 : ζ₁⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hζ₁
    have h2 : ζ₂⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hζ₂
    exact inv_injective (hf.injOn h1 h2 (inv_injective heq))
  · intro ζ hζ
    have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0] at hζ; norm_num at hζ
    have hinv_ball : ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hζ
    have hsum := hasSum_taylorCoeffZero_mul_pow (differentiableOn_qFun hf) hinv_ball
    rw [← hasSum_nat_add_iff' 2] at hsum
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
      mul_one, taylorCoeffZero_zero, qFun_zero hf] at hsum
    have hc0 : taylorCoeffZero (qFun f) 1 = cCoeff f 0 := rfl
    have hmul := hsum.mul_left ζ
    have hrhs : ζ * (qFun f ζ⁻¹ - (1 + cCoeff f 0 * ζ⁻¹)) = gExt f ζ - ζ - cCoeff f 0 := by
      rw [gExt_eq_mul_qFun hf hζ0]
      have hzz : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ0
      linear_combination -cCoeff f 0 * hzz
    rw [hc0, hrhs] at hmul
    refine hmul.congr_fun fun n ↦ ?_
    have hcn : taylorCoeffZero (qFun f) (n + 2) = cCoeff f (n + 1) := rfl
    rw [hcn, show (-((n + 1 : ℕ) : ℤ)) = -((n + 1 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      ← inv_pow]
    have hzz : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ0
    rw [show cCoeff f (n + 1) * ζ⁻¹ ^ (n + 1) = cCoeff f (n + 1) * (1 * ζ⁻¹ ^ (n + 1)) by ring,
      ← hzz]
    ring

private lemma taylorCoeffZero_mul {u v : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hu : DifferentiableOn ℂ u (Metric.ball 0 r))
    (hv : DifferentiableOn ℂ v (Metric.ball 0 r)) (n : ℕ) :
    taylorCoeffZero (fun w ↦ u w * v w) n =
      ∑ k ∈ Finset.range (n + 1), taylorCoeffZero u k * taylorCoeffZero v (n - k) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := mem_ball_self hr
  have hu_an : ContDiffAt ℂ n u 0 := ((hu.analyticOnNhd isOpen_ball) 0 h0).contDiffAt
  have hv_an : ContDiffAt ℂ n v 0 := ((hv.analyticOnNhd isOpen_ball) 0 h0).contDiffAt
  have hmul := iteratedDeriv_mul hu_an hv_an
  change taylorCoeffZero (u * v) n = _
  rw [taylorCoeffZero_def, hmul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [taylorCoeffZero_def, taylorCoeffZero_def]
  have hchoose : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hn_ne, hk_ne, hnk_ne]
  linear_combination hchoose * (iteratedDeriv k u 0 * iteratedDeriv (n - k) v 0)

private lemma taylorCoeffZero_sub {u v : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hu : DifferentiableOn ℂ u (Metric.ball 0 r))
    (hv : DifferentiableOn ℂ v (Metric.ball 0 r)) (n : ℕ) :
    taylorCoeffZero (fun w ↦ u w - v w) n = taylorCoeffZero u n - taylorCoeffZero v n := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := mem_ball_self hr
  have hu_an : ContDiffAt ℂ n u 0 := ((hu.analyticOnNhd isOpen_ball) 0 h0).contDiffAt
  have hv_an : ContDiffAt ℂ n v 0 := ((hv.analyticOnNhd isOpen_ball) 0 h0).contDiffAt
  change taylorCoeffZero (u - v) n = _
  rw [taylorCoeffZero_def, taylorCoeffZero_def, taylorCoeffZero_def,
    iteratedDeriv_sub hu_an hv_an, sub_div]

private lemma taylorCoeffZero_id_mul {v : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hv : DifferentiableOn ℂ v (Metric.ball 0 r)) (m : ℕ) :
    taylorCoeffZero (fun w ↦ w * v w) (m + 1) = taylorCoeffZero v m := by
  change taylorCoeffZero (fun w ↦ id w * v w) (m + 1) = taylorCoeffZero v m
  rw [taylorCoeffZero_mul hr differentiableOn_id hv (m + 1)]
  have hid0 : taylorCoeffZero (id : ℂ → ℂ) 0 = 0 := by simp [taylorCoeffZero_zero]
  have hid1 : taylorCoeffZero (id : ℂ → ℂ) 1 = 1 := by simp [taylorCoeffZero_one]
  have hid_ge : ∀ k : ℕ, 2 ≤ k → taylorCoeffZero (id : ℂ → ℂ) k = 0 := fun k hk ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [taylorCoeffZero_def, iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from
      deriv_id', iteratedDeriv_succ', show deriv (fun _ : ℂ ↦ (1 : ℂ)) = (0 : ℂ → ℂ) from by
        ext _; exact deriv_const _ _, iteratedDeriv_const_zero, zero_div]
  rw [Finset.sum_eq_single 1]
  · simp [hid1]
  · intro k _ hk1
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [hid0]
    · rw [hid_ge k (by omega), zero_mul]
  · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

private lemma taylorCoeffZero_deriv_eq {g : ℂ → ℂ} (n : ℕ) :
    taylorCoeffZero (deriv g) n = ((n + 1 : ℕ) : ℂ) * taylorCoeffZero g (n + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul]
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hn1]

private lemma iteratedDeriv_comp_ofReal_zero' {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 R)) (n : ℕ) :
    iteratedDeriv n (fun w : ℂ ↦ g ((R : ℂ) * w)) 0 = (R : ℂ) ^ n * iteratedDeriv n g 0 := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    have hg_an : AnalyticOnNhd ℂ g (Metric.ball 0 R) := hg.analyticOnNhd isOpen_ball
    have hd_ev : deriv (fun w : ℂ ↦ g ((R : ℂ) * w)) =ᶠ[𝓝 (0 : ℂ)]
        fun w : ℂ ↦ (R : ℂ) * deriv g ((R : ℂ) * w) := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
      have hRw : (R : ℂ) * w ∈ Metric.ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
        exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hw)
      have hdg := (hg.differentiableAt (isOpen_ball.mem_nhds hRw)).hasDerivAt
      have hmul : HasDerivAt (fun x : ℂ ↦ (R : ℂ) * x) (R : ℂ) w := by
        simpa using (hasDerivAt_id' w).const_mul (R : ℂ)
      exact ((hdg.comp w hmul).deriv).trans (mul_comm _ _)
    have hderiv_diff : DifferentiableOn ℂ (deriv g) (Metric.ball 0 R) :=
      fun z hz ↦ (hg_an z hz).deriv.differentiableAt.differentiableWithinAt
    rw [iteratedDeriv_succ', hd_ev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field,
      ih hderiv_diff, ← iteratedDeriv_succ']
    ring

private lemma taylorCoeffZero_eq_of_hasSum_on_ball_radius {g : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ}
    (hr : 0 < r) (hg : DifferentiableOn ℂ g (Metric.ball 0 r))
    (hsum : ∀ t ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ a n * t ^ n) (g t)) (n : ℕ) :
    taylorCoeffZero g n = a n := by
  have hsum_unit : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (a k * (r : ℂ) ^ k) * w ^ k) (g ((r : ℂ) * w)) := fun w hw ↦ by
    have hrw : (r : ℂ) * w ∈ Metric.ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hw)
    refine (hsum ((r : ℂ) * w) hrw).congr_fun fun k ↦ ?_
    rw [mul_pow]; ring
  have hcoeff := taylorCoeffZero_eq_of_hasSum_on_ball hsum_unit n
  rw [taylorCoeffZero_def, iteratedDeriv_comp_ofReal_zero' hr hg n] at hcoeff
  have hr0 : (r : ℂ) ^ n ≠ 0 := pow_ne_zero n (ofReal_ne_zero.mpr hr.ne')
  have h1 : (r : ℂ) ^ n * taylorCoeffZero g n = (r : ℂ) ^ n * a n := by
    rw [taylorCoeffZero_def, mul_div_assoc', hcoeff]; ring
  exact mul_left_cancel₀ hr0 h1

private lemma powerSeries_mk_taylorCoeffZero_mul {u v : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hu : DifferentiableOn ℂ u (Metric.ball 0 r))
    (hv : DifferentiableOn ℂ v (Metric.ball 0 r)) :
    PowerSeries.mk (taylorCoeffZero fun w ↦ u w * v w) =
      PowerSeries.mk (taylorCoeffZero u) * PowerSeries.mk (taylorCoeffZero v) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    taylorCoeffZero_mul hr hu hv n]
  simp only [PowerSeries.coeff_mk]

private lemma mem_slitPlane_of_mem_ball_quarter {w : ℂ}
    (hw : w ∈ Metric.ball (1 : ℂ) (1 / 4)) : w ∈ Complex.slitPlane := by
  rw [mem_slitPlane_iff]
  left
  have h1 : ‖1 - w‖ < 1 / 4 := by
    rw [norm_sub_rev]
    exact mem_ball_iff_norm.mp hw
  have hre := (re_le_norm (1 - w)).trans_lt h1
  simp only [sub_re, one_re] at hre
  linarith

private lemma dslope_comm_aux (f : ℂ → ℂ) (t z : ℂ) : dslope f t z = dslope f z t := by
  rcases eq_or_ne z t with rfl | hne
  · rfl
  · rw [dslope_of_ne _ hne, dslope_of_ne _ hne.symm, slope_def_field, slope_def_field,
      ← neg_div_neg_eq, neg_sub, neg_sub]

private lemma faberPoly_eval_gExt_inv_eq {f : ℂ → ℂ} (hf : IsSchlicht f)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1)
    (hball : ∀ t ∈ Metric.ball (0 : ℂ) R, ∀ z ∈ Metric.ball (0 : ℂ) R,
      dslope f t z ∈ Metric.ball (1 : ℂ) (1 / 4))
    (hsum : ∀ t ∈ Metric.ball (0 : ℂ) R, ∀ z ∈ Metric.ball (0 : ℂ) R,
      HasSum (fun α : ℕ × ℕ ↦ schlichtGrunskyCoeff f α.1 α.2 * t ^ α.1 * z ^ α.2)
        (Complex.log (dslope f t z)))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) (hz0 : z ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.faberPoly (cCoeff f) m).eval (gExt f z⁻¹) =
      z⁻¹ ^ m - (m : ℂ) * ∑' q : ℕ, schlichtGrunskyCoeff f m (q + 1) * z ^ (q + 1) := by
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR1 hz
  let A : ℂ → ℂ := fun t ↦ qFun f t - gExt f z⁻¹ * t
  let L_red : ℂ → ℂ := fun t ↦
    Complex.log (dslope f t z) - Complex.log (dslope f 0 t) - Complex.log (dslope f 0 z)
  have hA_diff : DifferentiableOn ℂ A (Metric.ball 0 1) :=
    (differentiableOn_qFun hf).sub ((differentiableOn_const _).mul differentiableOn_id)
  have hA0 : A 0 = 1 := by simp [A, qFun_zero hf]
  have hL_diff : DifferentiableOn ℂ L_red (Metric.ball 0 R) := by
    intro t ht
    have ht1 : t ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR1 ht
    have hds_tz : DifferentiableAt ℂ (fun w ↦ dslope f w z) t := by
      rw [show (fun w ↦ dslope f w z) = fun w ↦ dslope f z w from by
        ext w; exact dslope_comm_aux f w z]
      exact ((_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hz1)).mpr
        hf.differentiableOn).differentiableAt (isOpen_ball.mem_nhds ht1)
    have hds_0t : DifferentiableAt ℂ (fun w ↦ dslope f 0 w) t :=
      ((_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
        hf.differentiableOn).differentiableAt (isOpen_ball.mem_nhds ht1)
    have hslit1 := mem_slitPlane_of_mem_ball_quarter (hball t ht z hz)
    have hslit2 := mem_slitPlane_of_mem_ball_quarter (hball 0 (mem_ball_self hR0) t ht)
    have hlog1 : DifferentiableAt ℂ (fun w ↦ Complex.log (dslope f w z)) t := by
      convert (analyticAt_clog hslit1).differentiableAt.comp t hds_tz; rfl
    have hlog2 : DifferentiableAt ℂ (fun w ↦ Complex.log (dslope f 0 w)) t := by
      convert (analyticAt_clog hslit2).differentiableAt.comp t hds_0t; rfl
    exact ((hlog1.sub hlog2).sub_const _).differentiableWithinAt
  have hA_exp : ∀ t ∈ Metric.ball (0 : ℂ) R,
      A t = (1 - z⁻¹ * t) * Complex.exp (L_red t) := by
    intro t ht
    have ht1 : t ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR1 ht
    have hne_tz : dslope f t z ≠ 0 := by
      have hm := mem_slitPlane_of_mem_ball_quarter (hball t ht z hz)
      intro h0; rw [h0] at hm; simp at hm
    have hne_0t : dslope f 0 t ≠ 0 := dslope_zero_ne_zero hf ht1
    have hne_0z : dslope f 0 z ≠ 0 := dslope_zero_ne_zero hf hz1
    have hexp : Complex.exp (L_red t) = dslope f t z / (dslope f 0 t * dslope f 0 z) := by
      dsimp only [L_red]
      rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_log hne_tz, Complex.exp_log hne_0t,
        Complex.exp_log hne_0z, div_div]
    rw [hexp]
    have hg_val : gExt f z⁻¹ = (f z)⁻¹ := by simp [gExt]
    rcases eq_or_ne t 0 with rfl | ht0
    · simp only [A, qFun_zero hf, mul_zero, sub_zero, dslope_same, hf.deriv_zero, one_mul]
      rw [div_self hne_0z]
    · rcases eq_or_ne t z with rfl | htz
      · have hfz : f t ≠ 0 := fun h0 ↦ ht0
          (hf.injOn ht1 (mem_ball_self one_pos) (h0.trans hf.map_zero.symm))
        have hq : qFun f t = t / f t := by
          rw [qFun, dslope_of_ne _ ht0, slope_def_field, hf.map_zero, sub_zero, sub_zero, inv_div]
        simp only [A, hq, hg_val]
        rw [inv_mul_cancel₀ ht0, sub_self, zero_mul, div_eq_mul_inv, mul_comm (f t)⁻¹, sub_self]
      · have hfz : f z ≠ 0 := fun h0 ↦ hz0
          (hf.injOn hz1 (mem_ball_self one_pos) (h0.trans hf.map_zero.symm))
        have hft : f t ≠ 0 := fun h0 ↦ ht0
          (hf.injOn ht1 (mem_ball_self one_pos) (h0.trans hf.map_zero.symm))
        have hq : qFun f t = t / f t := by
          rw [qFun, dslope_of_ne _ ht0, slope_def_field, hf.map_zero, sub_zero, sub_zero, inv_div]
        rw [dslope_of_ne _ (Ne.symm htz), slope_def_field,
          dslope_of_ne _ ht0, slope_def_field, dslope_of_ne _ hz0, slope_def_field,
          hf.map_zero, sub_zero, sub_zero]
        simp only [A, hq, hg_val]
        have hzt : z - t ≠ 0 := sub_ne_zero.mpr (Ne.symm htz)
        field_simp [hz0, ht0, hfz, hft, hzt]
        ring
  let rz : ℝ := min R ‖z‖
  have hrz0 : 0 < rz := lt_min hR0 (norm_pos_iff.mpr hz0)
  have hrzR : rz ≤ R := min_le_left _ _
  have hrz_norm : rz ≤ ‖z‖ := min_le_right _ _
  have h1zt_ne : ∀ t ∈ Metric.ball (0 : ℂ) rz, 1 - z⁻¹ * t ≠ 0 := fun t ht ↦ by
    have hn : ‖z⁻¹ * t‖ < 1 := by
      rw [norm_mul, norm_inv]
      have htn : ‖t‖ < ‖z‖ := (mem_ball_zero_iff.mp ht).trans_le hrz_norm
      exact (inv_mul_lt_iff₀ (norm_pos_iff.mpr hz0)).mpr (by simpa using htn)
    intro h0
    have heq : z⁻¹ * t = 1 := (sub_eq_zero.mp h0).symm
    rw [heq, norm_one] at hn
    exact lt_irrefl _ hn
  have hode : ∀ t ∈ Metric.ball (0 : ℂ) rz,
      A t - t * deriv A t = A t * ((1 - z⁻¹ * t)⁻¹ - t * deriv L_red t) := by
    intro t ht
    have htR : t ∈ Metric.ball (0 : ℂ) R := Metric.ball_subset_ball hrzR ht
    have hL_at : DifferentiableAt ℂ L_red t :=
      hL_diff.differentiableAt (isOpen_ball.mem_nhds htR)
    have h_exp : HasDerivAt (fun w ↦ Complex.exp (L_red w))
        (Complex.exp (L_red t) * deriv L_red t) t := by
      have hc := (Complex.hasDerivAt_exp (L_red t)).comp t hL_at.hasDerivAt
      convert hc using 1
      rfl
    have h_lin : HasDerivAt (fun w : ℂ ↦ 1 - z⁻¹ * w) (-z⁻¹) t := by
      simpa using ((hasDerivAt_id' t).const_mul z⁻¹).const_sub 1
    have h_prod := h_lin.mul h_exp
    have hev : A =ᶠ[𝓝 t] fun w ↦ (1 - z⁻¹ * w) * Complex.exp (L_red w) :=
      eventually_of_mem (isOpen_ball.mem_nhds htR) fun w hw ↦ hA_exp w hw
    have hderiv_A : deriv A t =
        (-z⁻¹) * Complex.exp (L_red t) +
          (1 - z⁻¹ * t) * (Complex.exp (L_red t) * deriv L_red t) :=
      (h_prod.congr_of_eventuallyEq hev).deriv
    rw [hA_exp t htR, hderiv_A]
    have hne : 1 - z⁻¹ * t ≠ 0 := h1zt_ne t ht
    have hz1_mul : (1 - z⁻¹ * t) * (1 - z⁻¹ * t)⁻¹ = 1 := mul_inv_cancel₀ hne
    calc
      (1 - z⁻¹ * t) * Complex.exp (L_red t) -
          t * ((-z⁻¹) * Complex.exp (L_red t) +
            (1 - z⁻¹ * t) * (Complex.exp (L_red t) * deriv L_red t))
          = ((1 - z⁻¹ * t) + z⁻¹ * t) * Complex.exp (L_red t) -
              (1 - z⁻¹ * t) * Complex.exp (L_red t) * (t * deriv L_red t) := by ring
      _ = 1 * Complex.exp (L_red t) -
            (1 - z⁻¹ * t) * Complex.exp (L_red t) * (t * deriv L_red t) := by ring
      _ = ((1 - z⁻¹ * t) * (1 - z⁻¹ * t)⁻¹) * Complex.exp (L_red t) -
            (1 - z⁻¹ * t) * Complex.exp (L_red t) * (t * deriv L_red t) := by rw [hz1_mul]
      _ = (1 - z⁻¹ * t) * Complex.exp (L_red t) * ((1 - z⁻¹ * t)⁻¹ - t * deriv L_red t) := by ring
  have hPS_A : PowerSeries.mk (taylorCoeffZero A) =
      1 + PowerSeries.C (cCoeff f 0 - gExt f z⁻¹) * PowerSeries.X +
        PowerSeries.mk fun n ↦ match n with | 0 | 1 => 0 | k + 2 => cCoeff f (k + 1) := by
    refine PowerSeries.ext fun n ↦ ?_
    rcases n with _ | _ | k
    · simp [A, qFun_zero hf]
    · simp only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one, one_ne_zero, ↓reduceIte,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X, mul_one, zero_add]
      have hd1 : taylorCoeffZero A 1 = taylorCoeffZero (qFun f) 1 - gExt f z⁻¹ := by
        rw [taylorCoeffZero_one, taylorCoeffZero_one]
        have hq_at : DifferentiableAt ℂ (qFun f) 0 :=
          (differentiableOn_qFun hf).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
        have hd_g : HasDerivAt (fun w : ℂ ↦ gExt f z⁻¹ * w) (gExt f z⁻¹) 0 := by
          simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (gExt f z⁻¹)
        exact (hq_at.hasDerivAt.sub hd_g).deriv
      simpa [cCoeff] using hd1
    · simp only [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, zero_add, zero_add]
      have hlin : DifferentiableOn ℂ (fun w : ℂ ↦ gExt f z⁻¹ * w) (Metric.ball 0 1) :=
        (differentiableOn_const _).mul differentiableOn_id
      rw [taylorCoeffZero_sub zero_lt_one (differentiableOn_qFun hf) hlin (k + 2)]
      have hlin_zero : taylorCoeffZero (fun w : ℂ ↦ gExt f z⁻¹ * w) (k + 2) = 0 := by
        have hd : deriv (fun w : ℂ ↦ gExt f z⁻¹ * w) = fun _ ↦ gExt f z⁻¹ := by
          ext w
          have h1 : HasDerivAt (fun x : ℂ ↦ gExt f z⁻¹ * x) (gExt f z⁻¹) w := by
            simpa using (hasDerivAt_id' w).const_mul (gExt f z⁻¹)
          exact h1.deriv
        rw [taylorCoeffZero_def, iteratedDeriv_succ', hd, iteratedDeriv_succ',
          show deriv (fun _ : ℂ ↦ gExt f z⁻¹) = (0 : ℂ → ℂ) from by ext _; exact deriv_const _ _,
          iteratedDeriv_const_zero, zero_div]
      rw [hlin_zero, sub_zero]
      rfl
  have hPS_rhs : PowerSeries.mk (taylorCoeffZero fun t ↦ A t - t * deriv A t) =
      1 - PowerSeries.mk fun n ↦ match n with
        | 0 | 1 => 0 | k + 2 => ((k + 1 : ℕ) : ℂ) * cCoeff f (k + 1) := by
    have hA_ball : DifferentiableOn ℂ A (Metric.ball 0 1) := hA_diff
    have hdA_ball : DifferentiableOn ℂ (deriv A) (Metric.ball 0 1) := fun w hw ↦
      ((hA_ball.analyticOnNhd isOpen_ball) w hw).deriv.differentiableAt.differentiableWithinAt
    have hmulA_ball : DifferentiableOn ℂ (fun t : ℂ ↦ t * deriv A t) (Metric.ball 0 1) :=
      differentiableOn_id.mul hdA_ball
    refine PowerSeries.ext fun n ↦ ?_
    rw [PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_mk,
      taylorCoeffZero_sub zero_lt_one hA_ball hmulA_ball n]
    rcases n with _ | _ | k
    · simp [taylorCoeffZero_zero, hA0]
    · rw [taylorCoeffZero_id_mul zero_lt_one hdA_ball 0, taylorCoeffZero_deriv_eq 0]
      simp
    · rw [taylorCoeffZero_id_mul zero_lt_one hdA_ball (k + 1), taylorCoeffZero_deriv_eq (k + 1)]
      have hcA : taylorCoeffZero A (k + 2) = cCoeff f (k + 1) := by
        have h := congrArg (PowerSeries.coeff (k + 2)) hPS_A
        simpa [ite_eq_right (by omega)] using h
      rw [hcA]
      simp only [PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        zero_sub]
      push_cast
      ring
  have hgen : PowerSeries.mk (fun j ↦ (Polynomial.faberPoly (cCoeff f) j).eval (gExt f z⁻¹)) *
      PowerSeries.mk (taylorCoeffZero A) =
      PowerSeries.mk (taylorCoeffZero fun t ↦ A t - t * deriv A t) := by
    let φ : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom (gExt f z⁻¹)
    have h1 : PowerSeries.map φ (PowerSeries.mk (Polynomial.faberPoly (cCoeff f))) =
        PowerSeries.mk fun j ↦ (Polynomial.faberPoly (cCoeff f) j).eval (gExt f z⁻¹) := by
      ext j; simp [φ]
    have h2 : PowerSeries.map φ (1 +
          PowerSeries.C (Polynomial.C (cCoeff f 0) - Polynomial.X) * PowerSeries.X +
          PowerSeries.mk fun n ↦ match n with
            | 0 | 1 => 0 | k + 2 => Polynomial.C (cCoeff f (k + 1))) =
        PowerSeries.mk (taylorCoeffZero A) := by
      rw [hPS_A]
      ext n
      rw [PowerSeries.coeff_map]
      rcases n with _ | _ | k
      · simp [φ]
      · simp [φ]
      · simp only [φ, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
          PowerSeries.coeff_mk, Polynomial.coe_evalRingHom]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        simp
    have h3 : PowerSeries.map φ (1 - PowerSeries.mk fun n ↦ match n with
          | 0 | 1 => 0 | k + 2 => Polynomial.C (((k + 1 : ℕ) : ℂ) * cCoeff f (k + 1))) =
        PowerSeries.mk (taylorCoeffZero fun t ↦ A t - t * deriv A t) := by
      rw [hPS_rhs]
      ext n
      rw [PowerSeries.coeff_map]
      rcases n with _ | _ | k <;> simp [φ]
    calc
      (PowerSeries.mk fun j ↦ (Polynomial.faberPoly (cCoeff f) j).eval (gExt f z⁻¹)) *
          PowerSeries.mk (taylorCoeffZero A)
          = PowerSeries.map φ (PowerSeries.mk (Polynomial.faberPoly (cCoeff f))) *
              PowerSeries.map φ (1 +
                PowerSeries.C (Polynomial.C (cCoeff f 0) - Polynomial.X) * PowerSeries.X +
                PowerSeries.mk fun n ↦ match n with
                  | 0 | 1 => 0 | k + 2 => Polynomial.C (cCoeff f (k + 1))) := by
            rw [h1, h2]
      _ = PowerSeries.map φ (PowerSeries.mk (Polynomial.faberPoly (cCoeff f)) *
            (1 + PowerSeries.C (Polynomial.C (cCoeff f 0) - Polynomial.X) * PowerSeries.X +
              PowerSeries.mk fun n ↦ match n with
                | 0 | 1 => 0 | k + 2 => Polynomial.C (cCoeff f (k + 1)))) := by
            rw [← RingHom.map_mul]
      _ = PowerSeries.map φ (1 - PowerSeries.mk fun n ↦ match n with
            | 0 | 1 => 0 | k + 2 => Polynomial.C (((k + 1 : ℕ) : ℂ) * cCoeff f (k + 1))) := by
            congr 1
            convert Polynomial.faberPoly_generating_series (cCoeff f) using 4 <;>
              (ext n; rcases n with _ | _ | k <;> rfl)
      _ = PowerSeries.mk (taylorCoeffZero fun t ↦ A t - t * deriv A t) := h3
  let K : ℂ → ℂ := fun t ↦ (1 - z⁻¹ * t)⁻¹ - t * deriv L_red t
  have hinv_diff : DifferentiableOn ℂ (fun t : ℂ ↦ (1 - z⁻¹ * t)⁻¹) (Metric.ball 0 rz) :=
    ((differentiableOn_const 1).sub ((differentiableOn_const z⁻¹).mul differentiableOn_id)).inv
      fun t ht ↦ h1zt_ne t ht
  have hdL_diff : DifferentiableOn ℂ (deriv L_red) (Metric.ball 0 rz) := fun w hw ↦
    (((hL_diff.mono (Metric.ball_subset_ball hrzR)).analyticOnNhd isOpen_ball) w
      hw).deriv.differentiableAt.differentiableWithinAt
  have hmulL_diff : DifferentiableOn ℂ (fun t : ℂ ↦ t * deriv L_red t) (Metric.ball 0 rz) :=
    differentiableOn_id.mul hdL_diff
  have hK_diff : DifferentiableOn ℂ K (Metric.ball 0 rz) := hinv_diff.sub hmulL_diff
  have hprod_eq : PowerSeries.mk (taylorCoeffZero fun t ↦ A t - t * deriv A t) =
      PowerSeries.mk (taylorCoeffZero A) * PowerSeries.mk (taylorCoeffZero K) := by
    have hev : (fun t ↦ A t - t * deriv A t) =ᶠ[𝓝 (0 : ℂ)] fun t ↦ A t * K t :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hrz0)) fun t ht ↦ hode t ht
    have htc_eq : (taylorCoeffZero fun t ↦ A t - t * deriv A t) =
        taylorCoeffZero fun t ↦ A t * K t := by
      ext n
      simp only [taylorCoeffZero_def, hev.iteratedDeriv_eq n]
    rw [htc_eq]
    exact powerSeries_mk_taylorCoeffZero_mul hrz0 (hA_diff.mono (Metric.ball_subset_ball
      (hrzR.trans hR1))) hK_diff
  have hA_ps_ne : PowerSeries.mk (taylorCoeffZero A) ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff 0) h0
    simp [hA0] at hc
  have hcancel : PowerSeries.mk (fun j ↦
        (Polynomial.faberPoly (cCoeff f) j).eval (gExt f z⁻¹)) =
      PowerSeries.mk (taylorCoeffZero K) := by
    have heq := hgen.trans hprod_eq
    rw [mul_comm (PowerSeries.mk (taylorCoeffZero A))] at heq
    exact mul_right_cancel₀ hA_ps_ne heq
  have hm_eq : (Polynomial.faberPoly (cCoeff f) m).eval (gExt f z⁻¹) = taylorCoeffZero K m := by
    have hc := congrArg (PowerSeries.coeff m) hcancel
    simpa using hc
  rw [hm_eq]
  change taylorCoeffZero (fun t ↦ (1 - z⁻¹ * t)⁻¹ - t * deriv L_red t) m = _
  rw [taylorCoeffZero_sub hrz0 hinv_diff hmulL_diff m]
  have hterm1 : taylorCoeffZero (fun t : ℂ ↦ (1 - z⁻¹ * t)⁻¹) m = z⁻¹ ^ m := by
    refine taylorCoeffZero_eq_of_hasSum_on_ball_radius hrz0 hinv_diff (fun t ht ↦ ?_) m
    have hn : ‖z⁻¹ * t‖ < 1 := by
      rw [norm_mul, norm_inv]
      exact (inv_mul_lt_iff₀ (norm_pos_iff.mpr hz0)).mpr
        (by simpa using (mem_ball_zero_iff.mp ht).trans_le hrz_norm)
    exact (hasSum_geometric_of_norm_lt_one hn).congr_fun fun k ↦ by rw [mul_pow]
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hterm2 : taylorCoeffZero (fun t : ℂ ↦ t * deriv L_red t) (m' + 1) =
      ((m' + 1 : ℕ) : ℂ) * taylorCoeffZero L_red (m' + 1) := by
    rw [taylorCoeffZero_id_mul hrz0 hdL_diff m', taylorCoeffZero_deriv_eq m']
  have hL_coeff : taylorCoeffZero L_red (m' + 1) =
      ∑' q : ℕ, schlichtGrunskyCoeff f (m' + 1) (q + 1) * z ^ (q + 1) := by
    have hd_tz : DifferentiableOn ℂ (fun t ↦ Complex.log (dslope f t z)) (Metric.ball 0 R) := by
      intro t ht
      have ht1 : t ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR1 ht
      have hds : DifferentiableAt ℂ (fun w ↦ dslope f w z) t := by
        rw [show (fun w ↦ dslope f w z) = fun w ↦ dslope f z w from by
          ext w; exact dslope_comm_aux f w z]
        exact ((_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hz1)).mpr
          hf.differentiableOn).differentiableAt (isOpen_ball.mem_nhds ht1)
      have hslit := mem_slitPlane_of_mem_ball_quarter (hball t ht z hz)
      have hlog : DifferentiableAt ℂ (fun w ↦ Complex.log (dslope f w z)) t := by
        convert (analyticAt_clog hslit).differentiableAt.comp t hds; rfl
      exact hlog.differentiableWithinAt
    have hd_0t : DifferentiableOn ℂ (fun t ↦ Complex.log (dslope f 0 t)) (Metric.ball 0 R) := by
      intro t ht
      have ht1 : t ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR1 ht
      have hds : DifferentiableAt ℂ (fun w ↦ dslope f 0 w) t :=
        ((_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
          hf.differentiableOn).differentiableAt (isOpen_ball.mem_nhds ht1)
      have hslit := mem_slitPlane_of_mem_ball_quarter (hball 0 (mem_ball_self hR0) t ht)
      have hlog : DifferentiableAt ℂ (fun w ↦ Complex.log (dslope f 0 w)) t := by
        convert (analyticAt_clog hslit).differentiableAt.comp t hds; rfl
      exact hlog.differentiableWithinAt
    have hlog_sub : DifferentiableOn ℂ (fun t ↦ Complex.log (dslope f t z) -
        Complex.log (dslope f 0 t)) (Metric.ball 0 R) := hd_tz.sub hd_0t
    rw [taylorCoeffZero_sub hR0 hlog_sub (differentiableOn_const _) (m' + 1)]
    have hconst0 : taylorCoeffZero (fun _ : ℂ ↦ Complex.log (dslope f 0 z)) (m' + 1) = 0 := by
      rw [taylorCoeffZero_def, iteratedDeriv_succ',
        show deriv (fun _ : ℂ ↦ Complex.log (dslope f 0 z)) = (0 : ℂ → ℂ) from by
          ext _; exact deriv_const _ _, iteratedDeriv_const_zero, zero_div]
    rw [hconst0, sub_zero, taylorCoeffZero_sub hR0 hd_tz hd_0t (m' + 1)]
    have hR2_mem : ((R / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hR0).le]
      exact half_lt_self hR0
    have hsumm_q : ∀ p : ℕ, Summable (fun q : ℕ ↦ schlichtGrunskyCoeff f p q * z ^ q) := fun p ↦ by
      have hs_p := ((Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr
        (hsum ((R / 2 : ℝ) : ℂ) hR2_mem z hz)).summable.sigma_factor p
      have hR2_ne : (((R / 2 : ℝ) : ℂ) ^ p) ≠ 0 :=
        pow_ne_zero p (ofReal_ne_zero.mpr (half_pos hR0).ne')
      refine (hs_p.mul_right ((((R / 2 : ℝ) : ℂ) ^ p)⁻¹)).congr fun q ↦ ?_
      have heq_t : schlichtGrunskyCoeff f p q * ((R / 2 : ℝ) : ℂ) ^ p * z ^ q *
          (((R / 2 : ℝ) : ℂ) ^ p)⁻¹ = schlichtGrunskyCoeff f p q * z ^ q := by
        field_simp [hR2_ne]
      exact heq_t
    have hsum_tz : ∀ t ∈ Metric.ball (0 : ℂ) R,
        HasSum (fun p : ℕ ↦ (∑' q : ℕ, schlichtGrunskyCoeff f p q * z ^ q) * t ^ p)
          (Complex.log (dslope f t z)) := by
      intro t ht
      have hsig : HasSum (fun s : Σ _ : ℕ, ℕ ↦
          schlichtGrunskyCoeff f s.1 s.2 * t ^ s.1 * z ^ s.2) (Complex.log (dslope f t z)) :=
        (Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr (hsum t ht z hz)
      have hfib : ∀ p : ℕ, HasSum (fun q : ℕ ↦
          schlichtGrunskyCoeff f p q * t ^ p * z ^ q)
          ((∑' q : ℕ, schlichtGrunskyCoeff f p q * z ^ q) * t ^ p) := fun p ↦
        ((hsumm_q p).hasSum.mul_right (t ^ p)).congr_fun fun q ↦ by ring
      exact hsig.sigma hfib
    have hc1 := taylorCoeffZero_eq_of_hasSum_on_ball_radius hR0 hd_tz hsum_tz (m' + 1)
    have hsum_0t : ∀ t ∈ Metric.ball (0 : ℂ) R,
        HasSum (fun p : ℕ ↦ schlichtGrunskyCoeff f p 0 * t ^ p)
          (Complex.log (dslope f 0 t)) := fun t ht ↦ by
      have hs := hsum t ht 0 (mem_ball_self hR0)
      rw [dslope_comm_aux f t 0] at hs
      have hsig : HasSum (fun s : Σ _ : ℕ, ℕ ↦
          schlichtGrunskyCoeff f s.1 s.2 * t ^ s.1 * (0 : ℂ) ^ s.2)
          (Complex.log (dslope f 0 t)) :=
        (Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr hs
      have hfib : ∀ p : ℕ, HasSum (fun q : ℕ ↦ schlichtGrunskyCoeff f p q * t ^ p * (0 : ℂ) ^ q)
          (schlichtGrunskyCoeff f p 0 * t ^ p) := fun p ↦ by
        convert hasSum_ite_eq 0 (schlichtGrunskyCoeff f p 0 * t ^ p) using 1
        ext q
        rcases q with _ | q <;> simp
      exact hsig.sigma hfib
    have hc2 := taylorCoeffZero_eq_of_hasSum_on_ball_radius hR0 hd_0t hsum_0t (m' + 1)
    rw [hc1, hc2, (hsumm_q (m' + 1)).tsum_eq_zero_add]
    simp
  rw [hterm1, hterm2, hL_coeff]

private lemma hasSum_faberPoly_gExt {f : ℂ → ℂ} (hf : IsSchlicht f)
    {m : ℕ} (hm : 1 ≤ m) {ζ : ℂ} (hζ : 1 < ‖ζ‖) :
    HasSum (fun q : ℕ ↦ -((m : ℂ) * schlichtGrunskyCoeff f m (q + 1)) *
        ζ ^ (-((q + 1 : ℕ) : ℤ)))
      ((Polynomial.faberPoly (cCoeff f) m).eval (gExt f ζ) - ζ ^ m) := by
  let H : ℂ → ℂ := fun w ↦ ∑ j ∈ Finset.range (m + 1),
    (Polynomial.faberPoly (cCoeff f) m).coeff j * w ^ (m - j) * qFun f w ^ j
  have hH_term : ∀ j ∈ Finset.range (m + 1),
      DifferentiableOn ℂ (fun w ↦
        (Polynomial.faberPoly (cCoeff f) m).coeff j * w ^ (m - j) * qFun f w ^ j)
        (Metric.ball 0 1) := fun j _ ↦
    ((differentiableOn_const _).mul (differentiableOn_id.pow (m - j))).mul
      ((differentiableOn_qFun hf).pow j)
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) := by
    have heq : (∑ j ∈ Finset.range (m + 1), fun w : ℂ ↦
        (Polynomial.faberPoly (cCoeff f) m).coeff j * w ^ (m - j) * qFun f w ^ j) = H :=
      funext fun w ↦ Finset.sum_apply w _ _
    rw [← heq]
    exact DifferentiableOn.sum hH_term
  have hH_eq : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 →
      H w = w ^ m * (Polynomial.faberPoly (cCoeff f) m).eval (gExt f w⁻¹) := by
    intro w _ hw0
    have hdeg : (Polynomial.faberPoly (cCoeff f) m).natDegree < m + 1 :=
      lt_of_le_of_lt (Polynomial.natDegree_faberPoly_le (cCoeff f) m) (Nat.lt_succ_self m)
    rw [Polynomial.eval_eq_sum_range' hdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hgw : gExt f w⁻¹ = w⁻¹ * qFun f w := by
      have h := gExt_eq_mul_qFun hf (inv_ne_zero hw0)
      simpa [inv_inv] using h
    rw [hgw, mul_pow]
    have hww : w ^ m * w⁻¹ ^ j = w ^ (m - j) := by
      calc
        w ^ m * w⁻¹ ^ j = (w ^ (m - j) * w ^ j) * w⁻¹ ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hjm]
        _ = w ^ (m - j) := by
          rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hw0, one_pow, mul_one]
    calc
      (Polynomial.faberPoly (cCoeff f) m).coeff j * w ^ (m - j) * qFun f w ^ j
          = (Polynomial.faberPoly (cCoeff f) m).coeff j * (w ^ m * w⁻¹ ^ j) * qFun f w ^ j := by
            rw [hww]
      _ = w ^ m * ((Polynomial.faberPoly (cCoeff f) m).coeff j * (w⁻¹ ^ j * qFun f w ^ j)) := by
            ring
  have hH0 : H 0 = 1 := by
    dsimp only [H]
    rw [Finset.sum_eq_single m]
    · simp [Polynomial.coeff_faberPoly_self, qFun_zero hf]
    · intro j hj hjm
      have hj_lt : j < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjm
      have hsub : m - j ≠ 0 := Nat.sub_ne_zero_of_lt hj_lt
      simp [zero_pow hsub]
    · intro hm_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_not
  obtain ⟨R, hR0, hR1, hball, hsum_log⟩ := hasSum_log_dslope_schlichtGrunskyCoeff hf
  let a : ℕ → ℂ := fun n ↦
    if n = 0 then 1
    else if m + 1 ≤ n then -((m : ℂ) * schlichtGrunskyCoeff f m (n - m)) else 0
  have ha_sub : ∀ q : ℕ, a (q + (m + 1)) = -((m : ℂ) * schlichtGrunskyCoeff f m (q + 1)) := by
    intro q
    dsimp only [a]
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)),
      ite_eq_left_iff.mpr (fun hle ↦ absurd (by omega) hle),
      show q + (m + 1) - m = q + 1 by omega]
  have hsum_H : ∀ z ∈ Metric.ball (0 : ℂ) R, HasSum (fun n : ℕ ↦ a n * z ^ n) (H z) := by
    intro z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [hH0]
      refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun n ↦ ?_
      rcases n with _ | n <;> simp [a]
    · have hR2_mem : ((R / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) R := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (half_pos hR0).le]
        exact half_lt_self hR0
      have hsumm_q : Summable (fun q : ℕ ↦ schlichtGrunskyCoeff f m q * z ^ q) := by
        have hs_m := ((Equiv.sigmaEquivProd ℕ ℕ).hasSum_iff.mpr
          (hsum_log ((R / 2 : ℝ) : ℂ) hR2_mem z hz)).summable.sigma_factor m
        have hR2_ne : (((R / 2 : ℝ) : ℂ) ^ m) ≠ 0 :=
          pow_ne_zero m (ofReal_ne_zero.mpr (half_pos hR0).ne')
        refine (hs_m.mul_right ((((R / 2 : ℝ) : ℂ) ^ m)⁻¹)).congr fun q ↦ ?_
        have heq_t : schlichtGrunskyCoeff f m q * ((R / 2 : ℝ) : ℂ) ^ m * z ^ q *
            (((R / 2 : ℝ) : ℂ) ^ m)⁻¹ = schlichtGrunskyCoeff f m q * z ^ q := by
          field_simp [hR2_ne]
        exact heq_t
      have hsumm_shift : Summable (fun q : ℕ ↦ schlichtGrunskyCoeff f m (q + 1) * z ^ (q + 1)) :=
        (summable_nat_add_iff 1).mpr hsumm_q
      have htail : HasSum (fun q : ℕ ↦ a (q + (m + 1)) * z ^ (q + (m + 1)))
          (-(m : ℂ) * z ^ m *
            ∑' q : ℕ, schlichtGrunskyCoeff f m (q + 1) * z ^ (q + 1)) := by
        have hs := hsumm_shift.hasSum.mul_left (-(m : ℂ) * z ^ m)
        refine hs.congr_fun fun q ↦ ?_
        rw [ha_sub q, show q + (m + 1) = m + (q + 1) by omega, pow_add]
        ring
      have hpref : ∑ n ∈ Finset.range (m + 1), a n * z ^ n = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [a]
        · intro n hn hn0
          dsimp only [a]
          have hnot : ¬ m + 1 ≤ n := not_le.mpr (Finset.mem_range.mp hn)
          simp [hn0, hnot]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0
      have hHz : H z = 1 + -(m : ℂ) * z ^ m *
          ∑' q : ℕ, schlichtGrunskyCoeff f m (q + 1) * z ^ (q + 1) := by
        have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball hR1 hz
        rw [hH_eq z hz1 hz0, faberPoly_eval_gExt_inv_eq hf hR0 hR1 hball hsum_log hz hz0 hm,
          mul_sub, ← mul_pow, mul_inv_cancel₀ hz0, one_pow]
        ring
      rw [hHz, ← hpref]
      exact (hasSum_nat_add_iff' (m + 1)).mp (by rwa [add_sub_cancel_left])
  have htaylor : ∀ n : ℕ, taylorCoeffZero H n = a n := fun n ↦
    taylorCoeffZero_eq_of_hasSum_on_ball_radius hR0
      (hH_diff.mono (Metric.ball_subset_ball hR1)) hsum_H n
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0] at hζ; norm_num at hζ
  have hw_ball : ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_inv]; exact inv_lt_one_of_one_lt₀ hζ
  have hsum_w := hasSum_taylorCoeffZero_mul_pow hH_diff hw_ball
  simp_rw [htaylor] at hsum_w
  rw [← hasSum_nat_add_iff' (m + 1)] at hsum_w
  have hpref_w : ∑ n ∈ Finset.range (m + 1), a n * ζ⁻¹ ^ n = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [a]
    · intro n hn hn0
      dsimp only [a]
      have hnot : ¬ m + 1 ≤ n := not_le.mpr (Finset.mem_range.mp hn)
      simp [hn0, hnot]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h0
  rw [hpref_w] at hsum_w
  have hmul := hsum_w.mul_left (ζ ^ m)
  have hHw : ζ ^ m * (H ζ⁻¹ - 1) =
      (Polynomial.faberPoly (cCoeff f) m).eval (gExt f ζ) - ζ ^ m := by
    rw [hH_eq ζ⁻¹ hw_ball (inv_ne_zero hζ0), inv_inv, mul_sub, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hζ0, one_pow, one_mul, mul_one]
  rw [← hHw]
  refine hmul.congr_fun fun q ↦ ?_
  have hpow : ζ⁻¹ ^ (q + (m + 1)) = ζ⁻¹ ^ m * ζ⁻¹ ^ (q + 1) := by
    rw [show q + (m + 1) = m + (q + 1) by omega, pow_add]
  have hzz : (ζ * ζ⁻¹) ^ m = 1 := by rw [mul_inv_cancel₀ hζ0, one_pow]
  rw [ha_sub q, hpow, show (-((q + 1 : ℕ) : ℤ)) = -((q + 1 : ℕ) : ℤ) from rfl, zpow_neg,
    zpow_natCast, ← inv_pow]
  symm
  calc
    ζ ^ m * (-((m : ℂ) * schlichtGrunskyCoeff f m (q + 1)) * (ζ⁻¹ ^ m * ζ⁻¹ ^ (q + 1)))
        = (ζ * ζ⁻¹) ^ m * (-((m : ℂ) * schlichtGrunskyCoeff f m (q + 1)) * ζ⁻¹ ^ (q + 1)) := by
          rw [mul_pow]; ring
    _ = -((m : ℂ) * schlichtGrunskyCoeff f m (q + 1)) * ζ⁻¹ ^ (q + 1) := by rw [hzz, one_mul]

private lemma fourierCoeffOn_circleMap_eq_circleLaurentCoeff'
    {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ f (circleMap 0 r θ)) n =
      (r : ℂ) ^ n * TauCeti.circleLaurentCoeff f 0 r n := by
  rw [fourierCoeffOn_eq_integral, TauCeti.circleLaurentCoeff_def]
  have h1 := TauCeti.circleIntegral_sub_zpow_sub_one_smul f 0 hr.ne' (-n)
  simp only [sub_zero, smul_eq_mul, real_smul, ofReal_div, ofReal_one, ofReal_mul, ofReal_ofNat]
    at h1 ⊢
  rw [h1]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hint : (∫ θ in 0..2 * Real.pi,
        fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) * f (circleMap 0 r θ)) =
      (r : ℂ) ^ n * ∫ θ in 0..2 * Real.pi, circleMap 0 r θ ^ (-n) * f (circleMap 0 r θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [fourier_coe_apply]
    simp only [sub_zero, circleMap, zero_add]
    rw [mul_zpow, ← Complex.exp_int_mul]
    have hexp : Complex.exp (2 * ↑Real.pi * I * ↑(-n) * ↑θ / ↑(2 * Real.pi)) =
        Complex.exp (↑(-n) * (↑θ * I)) := by congr 1; push_cast; field_simp [hpi]
    have hrpow : (r : ℂ) ^ n * ((r : ℂ) ^ (-n) * Complex.exp (↑(-n) * (↑θ * I))) =
        Complex.exp (↑(-n) * (↑θ * I)) := by
      rw [← mul_assoc, ← zpow_add₀ hr0, add_neg_cancel, zpow_zero, one_mul]
    rw [hexp]; linear_combination -hrpow * f (↑r * Complex.exp (↑θ * I))
  rw [hint]; field_simp [hpi, I_ne_zero]

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (N : ℕ) (g : ℕ → M) :
    ∑ p ∈ Finset.Icc 1 N, g p = ∑ k ∈ Finset.range N, g (k + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)),
      Finset.sum_range_succ, ih]

private lemma signedArea_circleMap_laurent {F : ℂ → ℂ} {N : ℕ} {pos neg : ℕ → ℂ} {c₀ : ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | 1 < ‖z‖})
    (hsum : ∀ ⦃ζ : ℂ⦄, 1 < ‖ζ‖ →
      HasSum (fun q : ℕ ↦ neg q * ζ ^ (-((q + 1 : ℕ) : ℤ)))
        (F ζ - c₀ - ∑ p ∈ Finset.Icc 1 N, pos p * ζ ^ p))
    {r : ℝ} (hr : 1 < r) :
    HasSum (fun q : ℕ ↦
        Real.pi * ((q + 1 : ℕ) : ℝ) * ‖neg q‖ ^ 2 * (r ^ (2 * (q + 1)))⁻¹)
      (Real.pi * (∑ p ∈ Finset.Icc 1 N, (p : ℝ) * ‖pos p‖ ^ 2 * r ^ (2 * p)) -
        TauCeti.signedArea (fun θ ↦ F (circleMap 0 r θ)) 0 (2 * Real.pi)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  let ρ : ℝ := (1 + r) / 2
  have hρ1 : 1 < ρ := by dsimp [ρ]; linarith
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  have hρr : ρ < r := by dsimp [ρ]; linarith
  have hρ_norm : 1 < ‖(ρ : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hρ0.le]; exact hρ1
  let F_ρ : ℕ → ℝ := fun q ↦ ‖neg q * (ρ : ℂ) ^ (-((q + 1 : ℕ) : ℤ))‖
  have hsumm_neg : Summable (fun q : ℕ ↦ ‖neg q‖ * r ^ (-((q + 1 : ℕ) : ℤ))) := by
    have hlim : Tendsto F_ρ cofinite (𝓝 0) := by
      simpa [F_ρ, norm_zero] using (hsum hρ_norm).summable.tendsto_cofinite_zero.norm
    have hfin : {q : ℕ | 1 ≤ F_ρ q}.Finite := by
      have hev := Filter.eventually_cofinite.mp ((Metric.tendsto_nhds.mp hlim) 1 one_pos)
      refine hev.subset fun q hq ↦ ?_
      simpa [F_ρ, Real.dist_eq, abs_of_nonneg (norm_nonneg _), not_lt] using hq
    let C : ℝ := 1 + ∑ q ∈ hfin.toFinset, F_ρ q
    have hC0 : 0 ≤ C := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hq_le : ∀ q : ℕ, ‖neg q‖ * ρ ^ (-((q + 1 : ℕ) : ℤ)) ≤ C := fun q ↦ by
      have heq : ‖neg q‖ * ρ ^ (-((q + 1 : ℕ) : ℤ)) = F_ρ q := by
        dsimp [F_ρ]
        rw [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      rw [heq]
      by_cases hq : q ∈ hfin.toFinset
      · calc
          F_ρ q ≤ ∑ j ∈ hfin.toFinset, F_ρ j :=
            Finset.single_le_sum (s := hfin.toFinset) (f := F_ρ)
              (fun _ _ ↦ norm_nonneg _) hq
          _ ≤ 1 + ∑ j ∈ hfin.toFinset, F_ρ j := le_add_of_nonneg_left zero_le_one
          _ = C := rfl
      · have hlt : F_ρ q < 1 := by
          by_contra hge
          push Not at hge
          exact hq (hfin.mem_toFinset.mpr hge)
        have hs : 0 ≤ ∑ j ∈ hfin.toFinset, F_ρ j := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        exact hlt.le.trans (le_add_of_nonneg_right hs)
    have hgeom : Summable (fun q : ℕ ↦ C * (ρ / r) ^ (q + 1)) := by
      have hg := (summable_geometric_of_lt_one (div_nonneg hρ0.le hr0.le)
        ((div_lt_one hr0).mpr hρr)).mul_left C
      exact ((summable_nat_add_iff 1).mpr hg).congr fun q ↦ by rw [add_comm q 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_) hgeom
    have hpow_id : ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
        y ^ (-((q + 1 : ℕ) : ℤ)) = x ^ (-((q + 1 : ℕ) : ℤ)) * (x / y) ^ (q + 1) := by
      intro x y hx hy
      rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, div_pow]
      field_simp [hx, hy]
    calc
      ‖neg q‖ * r ^ (-((q + 1 : ℕ) : ℤ))
          = (‖neg q‖ * ρ ^ (-((q + 1 : ℕ) : ℤ))) * (ρ / r) ^ (q + 1) := by
            rw [mul_assoc, hpow_id ρ r hρ0.ne' hr0.ne', ← mul_assoc]
      _ ≤ C * (ρ / r) ^ (q + 1) := mul_le_mul_of_nonneg_right (hq_le q) (by positivity)
  let a : ℤ → ℂ := fun n ↦
    if n = 0 then c₀
    else if 1 ≤ n ∧ n ≤ (N : ℤ) then pos n.toNat
    else if n < 0 then neg ((-n).toNat - 1)
    else 0
  have ha0 : a 0 = c₀ := by simp [a]
  have ha_pos : ∀ p : ℕ, 1 ≤ p → p ≤ N → a (p : ℤ) = pos p := fun p hp1 hpN ↦ by
    dsimp only [a]
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)),
      ite_eq_left_iff.mpr (fun hle ↦ absurd ⟨by omega, by omega⟩ hle),
      Int.toNat_natCast]
  have ha_gt : ∀ n : ℕ, N < n → a (n : ℤ) = 0 := fun n hn ↦ by
    dsimp only [a]
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)),
      ite_eq_right_iff.mpr (fun hle ↦ absurd hle.2 (by omega)),
      ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (by omega))]
  have ha_neg : ∀ q : ℕ, a (-((q : ℤ) + 1)) = neg q := fun q ↦ by
    dsimp only [a]
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (by omega)),
      ite_eq_right_iff.mpr (fun hle ↦ absurd hle.1 (by omega)),
      ite_eq_left_iff.mpr (fun hlt ↦ absurd (by omega) hlt)]
    congr 1
  have hcircle_coeff : ∀ n : ℤ, TauCeti.circleLaurentCoeff F 0 r n = a n := by
    intro n
    refine TauCeti.circleLaurentCoeff_eq_of_hasSum_sphere hr0 (fun z hz ↦ ?_) ?_ n
    · have hzn : 1 < ‖z‖ := by
        rw [mem_sphere_zero_iff_norm] at hz
        linarith
      have hneg : HasSum (fun q : ℕ ↦ (z - 0) ^ (-((q : ℤ) + 1)) • a (-((q : ℤ) + 1)))
          (F z - c₀ - ∑ p ∈ Finset.Icc 1 N, pos p * z ^ p) :=
        (hsum hzn).congr_fun fun q ↦ by
          rw [sub_zero, ha_neg, smul_eq_mul, mul_comm]; push_cast; rfl
      have hpos : HasSum (fun k : ℕ ↦ (z - 0) ^ (k : ℤ) • a (k : ℤ))
          (c₀ + ∑ p ∈ Finset.Icc 1 N, pos p * z ^ p) := by
        have hfin : HasSum (fun k : ℕ ↦ (z - 0) ^ (k : ℤ) • a (k : ℤ))
            (∑ k ∈ Finset.range (N + 1), (z - 0) ^ (k : ℤ) • a (k : ℤ)) :=
          hasSum_sum_of_ne_finset_zero fun k hk ↦ by
            rw [ha_gt k (not_lt.mp (Finset.mem_range.not.mp hk)), smul_zero]
        have hval : (∑ k ∈ Finset.range (N + 1), (z - 0) ^ (k : ℤ) • a (k : ℤ)) =
            c₀ + ∑ p ∈ Finset.Icc 1 N, pos p * z ^ p := by
          rw [Finset.sum_range_succ', add_comm,
            ← sum_Icc_one_eq_sum_range N (fun p ↦ (z - 0) ^ (p : ℤ) • a (p : ℤ))]
          simp only [sub_zero, Nat.cast_zero, zpow_zero, ha0, smul_eq_mul, one_mul]
          congr 1
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [Finset.mem_Icc] at hp
          rw [ha_pos p hp.1 hp.2, zpow_natCast, mul_comm]
        rwa [hval] at hfin
      have htot := HasSum.of_nat_of_neg_add_one
        (f := fun k : ℤ ↦ (z - 0) ^ k • a k) hpos hneg
      rwa [show (c₀ + ∑ p ∈ Finset.Icc 1 N, pos p * z ^ p) +
          (F z - c₀ - ∑ p ∈ Finset.Icc 1 N, pos p * z ^ p) = F z by ring] at htot
    · rw [summable_int_iff_summable_nat_and_neg]
      refine ⟨summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun k hk ↦ ?_, ?_⟩
      · rw [ha_gt k (not_lt.mp (Finset.mem_range.not.mp hk)), norm_zero, zero_mul]
      · rw [← summable_nat_add_iff 1]
        refine hsumm_neg.congr fun q ↦ ?_
        rw [show -((q + 1 : ℕ) : ℤ) = -((q : ℤ) + 1) by omega, ha_neg]
  let γ : ℝ → ℂ := fun θ ↦ F (circleMap 0 r θ)
  have hopen : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ {z : ℂ | 1 < ‖z‖} := fun θ ↦ by
    simp [norm_circleMap_zero, abs_of_pos hr0, hr]
  have hAC : AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) :=
    (TauCeti.absolutelyContinuousOnInterval_circleMap 0 r 0 (2 * Real.pi)).comp_of_contDiffAt
      fun _ ⟨θ, _, hθ⟩ ↦ ((hF.contDiffOn hopen).contDiffAt
        (hopen.mem_nhds (hθ ▸ hmem θ))).restrict_scalars ℝ
  have hclosed : γ 0 = γ (2 * Real.pi) := by
    change F (circleMap 0 r 0) = F (circleMap 0 r (2 * Real.pi))
    rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, (periodic_circleMap 0 r) 0]
  have hderiv : ∀ θ : ℝ, HasDerivAt γ ((circleMap 0 r θ * I) • deriv F (circleMap 0 r θ)) θ :=
    fun θ ↦ ((hF.differentiableAt (hopen.mem_nhds (hmem θ))).hasDerivAt).scomp θ
      (hasDerivAt_circleMap 0 r θ)
  have hcont_γ' : Continuous (fun θ ↦ (circleMap 0 r θ * I) • deriv F (circleMap 0 r θ)) :=
    Continuous.smul ((continuous_circleMap 0 r).mul continuous_const)
      ((hF.deriv hopen).continuousOn.comp_continuous (continuous_circleMap 0 r) hmem)
  have harea := TauCeti.hasSum_mul_sq_fourierCoeffOn_signedArea Real.two_pi_pos hAC
    (Eventually.of_forall fun θ _ ↦ hderiv θ) hclosed
    ((hcont_γ'.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top)
  have hcoeff : ∀ n : ℤ, fourierCoeffOn Real.two_pi_pos γ n = (r : ℂ) ^ n * a n := fun n ↦ by
    rw [fourierCoeffOn_circleMap_eq_circleLaurentCoeff' hr0 n, hcircle_coeff n]
  have hpos_sum : HasSum (fun n : ℕ ↦ Real.pi * ((n : ℤ) : ℝ) *
      ‖fourierCoeffOn Real.two_pi_pos γ (n : ℤ)‖ ^ 2)
      (Real.pi * ∑ p ∈ Finset.Icc 1 N, (p : ℝ) * ‖pos p‖ ^ 2 * r ^ (2 * p)) := by
    have hfin : HasSum (fun n : ℕ ↦ Real.pi * ((n : ℤ) : ℝ) *
        ‖fourierCoeffOn Real.two_pi_pos γ (n : ℤ)‖ ^ 2)
        (∑ n ∈ Finset.range (N + 1), Real.pi * ((n : ℤ) : ℝ) *
          ‖fourierCoeffOn Real.two_pi_pos γ (n : ℤ)‖ ^ 2) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        rw [hcoeff (n : ℤ), ha_gt n (not_lt.mp (Finset.mem_range.not.mp hn))]
        simp
    have hval : (∑ n ∈ Finset.range (N + 1), Real.pi * ((n : ℤ) : ℝ) *
          ‖fourierCoeffOn Real.two_pi_pos γ (n : ℤ)‖ ^ 2) =
        Real.pi * ∑ p ∈ Finset.Icc 1 N, (p : ℝ) * ‖pos p‖ ^ 2 * r ^ (2 * p) := by
      rw [Finset.sum_range_succ', add_comm,
        ← sum_Icc_one_eq_sum_range N
          (fun p ↦ Real.pi * ((p : ℤ) : ℝ) * ‖fourierCoeffOn Real.two_pi_pos γ (p : ℤ)‖ ^ 2),
        Finset.mul_sum]
      simp only [Nat.cast_zero, Int.cast_zero, mul_zero, zero_mul, zero_add]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_Icc] at hp
      rw [hcoeff (p : ℤ), ha_pos p hp.1 hp.2, norm_mul, norm_zpow, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, zpow_natCast, mul_pow, ← pow_mul, mul_comm p 2]
      push_cast; ring
    rwa [hval] at hfin
  have hneg_sum : Summable (fun q : ℕ ↦ Real.pi * ((-((q : ℤ) + 1) : ℤ) : ℝ) *
      ‖fourierCoeffOn Real.two_pi_pos γ (-((q : ℤ) + 1))‖ ^ 2) :=
    harea.summable.comp_injective fun _ _ hmn ↦ by omega
  have hneg_has := hneg_sum.hasSum
  have heq := harea.unique (HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ ↦ Real.pi * (n : ℝ) * ‖fourierCoeffOn Real.two_pi_pos γ n‖ ^ 2)
    hpos_sum hneg_has)
  have hneg_neg := hneg_has.neg
  have hrhs' : -(∑' q : ℕ, Real.pi * ((-((q : ℤ) + 1) : ℤ) : ℝ) *
      ‖fourierCoeffOn Real.two_pi_pos γ (-((q : ℤ) + 1))‖ ^ 2) =
      Real.pi * ∑ p ∈ Finset.Icc 1 N, (p : ℝ) * ‖pos p‖ ^ 2 * r ^ (2 * p) -
        TauCeti.signedArea γ 0 (2 * Real.pi) := by linarith
  rw [hrhs'] at hneg_neg
  refine hneg_neg.congr_fun fun q ↦ ?_
  rw [hcoeff (-((q : ℤ) + 1)), ha_neg q]
  simp only [norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_pow,
    Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one]
  have hpow : (r ^ (-((q : ℤ) + 1))) ^ 2 = (r ^ (2 * (q + 1)))⁻¹ := by
    rw [← zpow_natCast, ← zpow_mul,
      show (-((q : ℤ) + 1)) * (2 : ℕ) = -((2 * (q + 1) : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast]
  rw [hpow]; push_cast; ring

private lemma jordanSign_gExt_circleMap {f : ℂ → ℂ} (hf : IsSchlicht f) {r : ℝ} (hr : 1 < r) :
    let γ : ℝ → ℂ := fun θ ↦ gExt f (circleMap 0 r θ)
    AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) ∧ γ 0 = γ (2 * Real.pi) ∧
      Set.InjOn γ (Ico 0 (2 * Real.pi)) ∧
      TauCeti.Contour.jordanSign γ 0 (2 * Real.pi) = 1 := by
  intro γ
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hg := hasExteriorSchlichtExpansion_gExt hf
  have hgs := hasExteriorSchlichtExpansion_iff.mp hg
  have hopen : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ {z : ℂ | 1 < ‖z‖} := fun θ ↦ by
    simp [norm_circleMap_zero, abs_of_pos hr0, hr]
  have hAC : AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) :=
    (TauCeti.absolutelyContinuousOnInterval_circleMap 0 r 0 (2 * Real.pi)).comp_of_contDiffAt
      fun _ ⟨θ, _, hθ⟩ ↦ ((hgs.1.contDiffOn hopen).contDiffAt
        (hopen.mem_nhds (hθ ▸ hmem θ))).restrict_scalars ℝ
  have hclosed : γ 0 = γ (2 * Real.pi) := by
    change gExt f (circleMap 0 r 0) = gExt f (circleMap 0 r (2 * Real.pi))
    rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, (periodic_circleMap 0 r) 0]
  have hinj : Set.InjOn γ (Ico 0 (2 * Real.pi)) := fun θ₁ hθ₁ θ₂ hθ₂ heq ↦
    injOn_circleMap_of_abs_sub_le' hr0.ne' (by linarith) hθ₁ hθ₂ (hgs.2.1 (hmem θ₁) (hmem θ₂) heq)
  have hsum_g : ∀ ⦃ζ : ℂ⦄, 1 < ‖ζ‖ →
      HasSum (fun q : ℕ ↦ cCoeff f (q + 1) * ζ ^ (-((q + 1 : ℕ) : ℤ)))
        (gExt f ζ - cCoeff f 0 - ∑ p ∈ Finset.Icc 1 1, (1 : ℂ) * ζ ^ p) := fun ζ hζ ↦ by
    simpa [sub_sub, add_comm (cCoeff f 0)] using hgs.2.2 hζ
  have hsa := signedArea_circleMap_laurent hgs.1 hsum_g hr
  have hgronwall := tsum_mul_norm_sq_le_one_of_hasExteriorSchlichtExpansion hg
  have hsumm_gronwall := summable_mul_norm_sq_of_hasExteriorSchlichtExpansion hg
  have hle_pi : ∑' q : ℕ, Real.pi * ((q + 1 : ℕ) : ℝ) * ‖cCoeff f (q + 1)‖ ^ 2 *
        (r ^ (2 * (q + 1)))⁻¹ ≤ Real.pi := by
    have hterm : ∀ q : ℕ, Real.pi * ((q + 1 : ℕ) : ℝ) * ‖cCoeff f (q + 1)‖ ^ 2 *
        (r ^ (2 * (q + 1)))⁻¹ ≤ Real.pi * (((q + 1 : ℕ) : ℝ) * ‖cCoeff f (q + 1)‖ ^ 2) :=
      fun q ↦ by
        have hinv : (r ^ (2 * (q + 1)))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (one_le_pow₀ hr.le)
        calc
          Real.pi * ((q + 1 : ℕ) : ℝ) * ‖cCoeff f (q + 1)‖ ^ 2 * (r ^ (2 * (q + 1)))⁻¹
              ≤ Real.pi * ((q + 1 : ℕ) : ℝ) * ‖cCoeff f (q + 1)‖ ^ 2 * 1 :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = Real.pi * (((q + 1 : ℕ) : ℝ) * ‖cCoeff f (q + 1)‖ ^ 2) := by ring
    calc
      ∑' q : ℕ, Real.pi * ((q + 1 : ℕ) : ℝ) * ‖cCoeff f (q + 1)‖ ^ 2 * (r ^ (2 * (q + 1)))⁻¹
          ≤ ∑' q : ℕ, Real.pi * (((q + 1 : ℕ) : ℝ) * ‖cCoeff f (q + 1)‖ ^ 2) :=
            hsa.summable.tsum_le_tsum hterm (hsumm_gronwall.mul_left Real.pi)
      _ = Real.pi * ∑' q : ℕ, ((q + 1 : ℕ) : ℝ) * ‖cCoeff f (q + 1)‖ ^ 2 := tsum_mul_left
      _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left hgronwall Real.pi_pos.le
      _ = Real.pi := mul_one _
  have hrhs_eq : Real.pi * ∑ p ∈ Finset.Icc (1 : ℕ) 1, (p : ℝ) * ‖(1 : ℂ)‖ ^ 2 * r ^ (2 * p) -
      TauCeti.signedArea γ 0 (2 * Real.pi) =
      Real.pi * r ^ 2 - TauCeti.signedArea γ 0 (2 * Real.pi) := by
    simp
  have htsum_eq : ∑' q : ℕ, Real.pi * ((q + 1 : ℕ) : ℝ) * ‖cCoeff f (q + 1)‖ ^ 2 *
      (r ^ (2 * (q + 1)))⁻¹ = Real.pi * r ^ 2 - TauCeti.signedArea γ 0 (2 * Real.pi) :=
    hsa.tsum_eq.trans hrhs_eq
  have hr2 : 1 < r ^ 2 := by nlinarith
  have hsa_pos : 0 < TauCeti.signedArea γ 0 (2 * Real.pi) := by
    have hlt : Real.pi * 1 < Real.pi * r ^ 2 := mul_lt_mul_of_pos_left hr2 Real.pi_pos
    linarith
  have hvol_nn : 0 ≤ volume.real (TauCeti.filledHull (γ '' uIcc 0 (2 * Real.pi)) \
      (γ '' uIcc 0 (2 * Real.pi))) := MeasureTheory.measureReal_nonneg
  have hj_eq := hAC.signedArea_eq_jordanSign_mul_volume_real Real.two_pi_pos hclosed hinj
  rcases hAC.jordanSign_eq_one_or_neg_one Real.two_pi_pos hclosed hinj with h1 | hm1
  · exact ⟨hAC, hclosed, hinj, h1⟩
  · rw [hj_eq, hm1] at hsa_pos
    simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hsa_pos
    exfalso
    linarith

private lemma signedArea_poly_gExt_nonneg {f : ℂ → ℂ} (hf : IsSchlicht f)
    (P : Polynomial ℂ) {r : ℝ} (hr : 1 < r) :
    0 ≤ TauCeti.signedArea (fun θ ↦ P.eval (gExt f (circleMap 0 r θ))) 0 (2 * Real.pi) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  obtain ⟨hAC, hclosed, hinj, hsign⟩ := jordanSign_gExt_circleMap hf hr
  let γ : ℝ → ℂ := fun θ ↦ gExt f (circleMap 0 r θ)
  let η : ℝ → ℂ := fun θ ↦ P.eval (γ θ)
  let F : ℂ → ℂ := fun w ↦ starRingEnd ℂ (P.eval w) * P.derivative.eval w
  have hP_cd : ContDiff ℝ 1 (fun w : ℂ ↦ P.eval w) := by
    have heq : (fun w : ℂ ↦ P.eval w) = fun w ↦
        ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * w ^ i := by
      ext w; exact P.eval_eq_sum_range w
    rw [heq]
    exact ContDiff.sum fun i _ ↦
      (contDiff_const.mul ((contDiff_id : ContDiff ℂ 1 id).pow i)).restrict_scalars ℝ
  have hP'_cd : ContDiff ℝ 1 (fun w : ℂ ↦ P.derivative.eval w) := by
    have heq : (fun w : ℂ ↦ P.derivative.eval w) = fun w ↦
        ∑ i ∈ Finset.range (P.derivative.natDegree + 1), P.derivative.coeff i * w ^ i := by
      ext w; exact P.derivative.eval_eq_sum_range w
    rw [heq]
    exact ContDiff.sum fun i _ ↦
      (contDiff_const.mul ((contDiff_id : ContDiff ℂ 1 id).pow i)).restrict_scalars ℝ
  have hF_cd : ContDiff ℝ 1 F :=
    (Complex.conjCLE.contDiff.comp hP_cd).mul hP'_cd
  have hgreen := PaperLib.Green.green_ac_complex_jordan Real.two_pi_pos hAC hclosed hinj
    isOpen_univ (subset_univ _) hF_cd.contDiffOn
  have hAC_η : AbsolutelyContinuousOnInterval η 0 (2 * Real.pi) :=
    hAC.comp_of_contDiffAt fun _ _ ↦ hP_cd.contDiffAt
  have hclosed_η : η 0 = η (2 * Real.pi) := congrArg P.eval hclosed
  have harea_η := PaperLib.Green.integral_deriv_mul_conj_eq_signedArea hAC_η hclosed_η
  have hopen : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ {z : ℂ | 1 < ‖z‖} := fun θ ↦ by
    simp [norm_circleMap_zero, abs_of_pos hr0, hr]
  have hg_diff := (hasExteriorSchlichtExpansion_iff.mp (hasExteriorSchlichtExpansion_gExt hf)).1
  have hcont_γ : ContinuousOn γ (Icc 0 (2 * Real.pi)) :=
    hg_diff.continuousOn.comp (continuous_circleMap 0 r).continuousOn fun θ _ ↦ hmem θ
  have hjordan : TauCeti.IsJordanCurve (γ '' uIcc 0 (2 * Real.pi)) := by
    rw [Set.uIcc_of_le Real.two_pi_pos.le]
    exact TauCeti.isJordanCurve_image_Icc Real.two_pi_pos hcont_γ hclosed hinj
  have hmeas_dom : MeasurableSet (TauCeti.filledHull (γ '' uIcc 0 (2 * Real.pi)) \
      (γ '' uIcc 0 (2 * Real.pi))) := by
    rw [← hjordan.interior_filledHull]
    exact isOpen_interior.measurableSet
  have hderiv_eq : ∀ θ : ℝ, deriv η θ * starRingEnd ℂ (η θ) = deriv γ θ * F (γ θ) := fun θ ↦ by
    have hγ_at : HasDerivAt γ ((circleMap 0 r θ * I) • deriv (gExt f) (circleMap 0 r θ)) θ :=
      ((hg_diff.differentiableAt (hopen.mem_nhds (hmem θ))).hasDerivAt).scomp θ
        (hasDerivAt_circleMap 0 r θ)
    have hη_at : HasDerivAt η
        (((circleMap 0 r θ * I) • deriv (gExt f) (circleMap 0 r θ)) •
          P.derivative.eval (γ θ)) θ :=
      (P.hasDerivAt (γ θ)).scomp θ hγ_at
    rw [hγ_at.deriv, hη_at.deriv]
    dsimp only [F, η]
    simp only [smul_eq_mul]
    ring
  have hconj_W : ∀ z : ℂ, TauCeti.conjWirtingerDeriv F z 1 =
      ((‖P.derivative.eval z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    have h1 : DifferentiableAt ℝ (fun w : ℂ ↦ starRingEnd ℂ (P.eval w)) z :=
      (Complex.conjCLE.differentiableAt.comp z
        (P.differentiableAt.restrictScalars ℝ))
    have h2 : DifferentiableAt ℝ (fun w : ℂ ↦ P.derivative.eval w) z :=
      P.derivative.differentiableAt.restrictScalars ℝ
    have hmul_w := TauCeti.conjWirtingerDeriv_fun_mul h1 h2
    have hmul_1 := congrArg (fun L : ℂ →L⋆[ℂ] ℂ ↦ L (1 : ℂ)) hmul_w
    simp only [add_apply, smul_apply] at hmul_1
    have h2_hol : DifferentiableAt ℂ (fun w : ℂ ↦ P.derivative.eval w) z :=
      P.derivative.differentiableAt
    rw [h2_hol.conjWirtingerDeriv_eq_zero] at hmul_1
    simp only [zero_apply, mul_zero, zero_add, smul_eq_mul] at hmul_1
    have hconj_P : TauCeti.conjWirtingerDeriv (fun w : ℂ ↦ starRingEnd ℂ (P.eval w)) z 1 =
        starRingEnd ℂ (P.derivative.eval z) := by
      rw [TauCeti.conjWirtingerDeriv_apply]
      have hfd_P := (P.hasDerivAt z).hasFDerivAt.restrictScalars ℝ
      have hfd_comp : HasFDerivAt (fun w : ℂ ↦ starRingEnd ℂ (P.eval w))
          (Complex.conjCLE.toContinuousLinearMap.comp
            (ContinuousLinearMap.restrictScalars ℝ
              (ContinuousLinearMap.toSpanSingleton ℂ (P.derivative.eval z)))) z :=
        Complex.conjCLE.hasFDerivAt.comp z hfd_P
      rw [hfd_comp.fderiv]
      change (2 : ℂ)⁻¹ • (starRingEnd ℂ (ContinuousLinearMap.toSpanSingleton ℂ
            (P.derivative.eval z) 1) +
          Complex.I • starRingEnd ℂ (ContinuousLinearMap.toSpanSingleton ℂ
            (P.derivative.eval z) (Complex.I • 1))) =
        starRingEnd ℂ (P.derivative.eval z)
      simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, mul_one,
        map_mul, Complex.conj_I]
      have hI : (Complex.I : ℂ) * -Complex.I = 1 := by simp [mul_neg]
      rw [← mul_assoc Complex.I (-Complex.I), hI, one_mul]
      ring
    rw [hmul_1, hconj_P, Complex.mul_conj', ← Complex.ofReal_pow]
  have hLHS : (∫ t in (0 : ℝ)..(2 * Real.pi), deriv γ t * F (γ t)) =
      (2 * Complex.I) * (TauCeti.signedArea η 0 (2 * Real.pi) : ℂ) := by
    rw [← harea_η]
    refine intervalIntegral.integral_congr fun t _ ↦ (hderiv_eq t).symm
  have hRHS := hgreen.2.2
  rw [hsign] at hRHS
  simp only [smul_eq_mul, Int.cast_one, mul_one] at hRHS
  have hRHS' : (2 * Complex.I) *
      ∫ z in TauCeti.filledHull (γ '' uIcc 0 (2 * Real.pi)) \ (γ '' uIcc 0 (2 * Real.pi)),
        TauCeti.conjWirtingerDeriv F z 1 =
      (2 * Complex.I) * ((∫ z in TauCeti.filledHull (γ '' uIcc 0 (2 * Real.pi)) \
        (γ '' uIcc 0 (2 * Real.pi)), ‖P.derivative.eval z‖ ^ 2 : ℝ) : ℂ) := by
    congr 1
    have hcongr : ∫ z in TauCeti.filledHull (γ '' uIcc 0 (2 * Real.pi)) \
          (γ '' uIcc 0 (2 * Real.pi)),
          TauCeti.conjWirtingerDeriv F z 1 =
        ∫ z in TauCeti.filledHull (γ '' uIcc 0 (2 * Real.pi)) \
          (γ '' uIcc 0 (2 * Real.pi)),
          ((‖P.derivative.eval z‖ ^ 2 : ℝ) : ℂ) :=
      MeasureTheory.setIntegral_congr_fun hmeas_dom fun z _ ↦ hconj_W z
    have hofReal : ∫ z in TauCeti.filledHull (γ '' uIcc 0 (2 * Real.pi)) \
          (γ '' uIcc 0 (2 * Real.pi)),
          ((‖P.derivative.eval z‖ ^ 2 : ℝ) : ℂ) =
        ((∫ z in TauCeti.filledHull (γ '' uIcc 0 (2 * Real.pi)) \
          (γ '' uIcc 0 (2 * Real.pi)), ‖P.derivative.eval z‖ ^ 2 : ℝ) : ℂ) :=
      integral_ofReal
    rw [hcongr, hofReal]
  have htot : (2 * Complex.I) * (TauCeti.signedArea η 0 (2 * Real.pi) : ℂ) =
      (2 * Complex.I) * ((∫ z in TauCeti.filledHull (γ '' uIcc 0 (2 * Real.pi)) \
        (γ '' uIcc 0 (2 * Real.pi)), ‖P.derivative.eval z‖ ^ 2 : ℝ) : ℂ) :=
    hLHS.symm.trans (hRHS.trans hRHS')
  have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hC_eq := mul_left_cancel₀ h2I htot
  have hR_eq := congrArg Complex.re hC_eq
  simp only [Complex.ofReal_re] at hR_eq
  rw [hR_eq]
  exact MeasureTheory.setIntegral_nonneg hmeas_dom fun z _ ↦ sq_nonneg _

/-- **Grunsky's finite inequality:** for every $f \in \mathcal{S}$, $N \in \mathbb{N}$, and
sequence $x : \mathbb{N} \to \mathbb{C}$, the weighted series
$\sum_{q=1}^\infty q |\sum_{p=1}^N \omega_{p, q}(f) x_p|^2$ converges and is bounded above by
$\sum_{p=1}^N |x_p|^2 / p$. -/
theorem grunsky_ineq_fin {f : ℂ → ℂ} (hf : IsSchlicht f) (N : ℕ) (x : ℕ → ℂ) :
    Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) *
      ‖∑ p ∈ Finset.Icc 1 N, schlichtGrunskyCoeff f p (q + 1) * x p‖ ^ 2) ∧
    (∑' q : ℕ, ((q + 1 : ℕ) : ℝ) *
      ‖∑ p ∈ Finset.Icc 1 N, schlichtGrunskyCoeff f p (q + 1) * x p‖ ^ 2) ≤
      ∑ p ∈ Finset.Icc 1 N, ‖x p‖ ^ 2 / (p : ℝ) := by
  let P : Polynomial ℂ := ∑ p ∈ Finset.Icc 1 N,
    Polynomial.C (x p / (p : ℂ)) * Polynomial.faberPoly (cCoeff f) p
  have hP_diff : DifferentiableOn ℂ (fun ζ ↦ P.eval (gExt f ζ)) {z : ℂ | 1 < ‖z‖} :=
    P.differentiable.comp_differentiableOn
      (hasExteriorSchlichtExpansion_iff.mp (hasExteriorSchlichtExpansion_gExt hf)).1
  have hP_sum : ∀ ⦃ζ : ℂ⦄, 1 < ‖ζ‖ →
      HasSum (fun q : ℕ ↦
          (-∑ p ∈ Finset.Icc 1 N, schlichtGrunskyCoeff f p (q + 1) * x p) *
            ζ ^ (-((q + 1 : ℕ) : ℤ)))
        (P.eval (gExt f ζ) - 0 - ∑ p ∈ Finset.Icc 1 N, (x p / (p : ℂ)) * ζ ^ p) := by
    intro ζ hζ
    have hterm : ∀ p ∈ Finset.Icc 1 N,
        HasSum (fun q : ℕ ↦ -(schlichtGrunskyCoeff f p (q + 1) * x p) *
            ζ ^ (-((q + 1 : ℕ) : ℤ)))
          ((Polynomial.C (x p / (p : ℂ)) * Polynomial.faberPoly (cCoeff f) p).eval (gExt f ζ) -
            (x p / (p : ℂ)) * ζ ^ p) := by
      intro p hp
      have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul := (hasSum_faberPoly_gExt hf hp1 hζ).mul_left (x p / (p : ℂ))
      have hrhs : (x p / (p : ℂ)) *
            ((Polynomial.faberPoly (cCoeff f) p).eval (gExt f ζ) - ζ ^ p) =
          (Polynomial.C (x p / (p : ℂ)) * Polynomial.faberPoly (cCoeff f) p).eval (gExt f ζ) -
            (x p / (p : ℂ)) * ζ ^ p := by
        simp [Polynomial.eval_mul, Polynomial.eval_C]; ring
      rw [hrhs] at hmul
      refine hmul.congr_fun fun q ↦ by field_simp [hp0]
    have hsum := hasSum_sum hterm
    have hP_eval : P.eval (gExt f ζ) = ∑ p ∈ Finset.Icc 1 N,
        (Polynomial.C (x p / (p : ℂ)) * Polynomial.faberPoly (cCoeff f) p).eval (gExt f ζ) := by
      dsimp only [P]
      simp only [← Polynomial.coe_evalRingHom, map_sum]
    rw [sub_zero, hP_eval, ← Finset.sum_sub_distrib]
    refine hsum.congr_fun fun q ↦ ?_
    rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]
  have hr_bound : ∀ {r : ℝ}, 1 < r → ∀ s : Finset ℕ,
      ∑ q ∈ s, ((q + 1 : ℕ) : ℝ) *
        ‖∑ p ∈ Finset.Icc 1 N, schlichtGrunskyCoeff f p (q + 1) * x p‖ ^ 2 *
          (r ^ (2 * (q + 1)))⁻¹ ≤
        ∑ p ∈ Finset.Icc 1 N, (‖x p‖ ^ 2 / (p : ℝ)) * r ^ (2 * p) := by
    intro r hr s
    have hsa := signedArea_circleMap_laurent hP_diff hP_sum hr
    have hsa_nn := signedArea_poly_gExt_nonneg hf P hr
    have hle_sum : ∑ q ∈ s, Real.pi * ((q + 1 : ℕ) : ℝ) *
          ‖-∑ p ∈ Finset.Icc 1 N, schlichtGrunskyCoeff f p (q + 1) * x p‖ ^ 2 *
            (r ^ (2 * (q + 1)))⁻¹ ≤
        Real.pi * ∑ p ∈ Finset.Icc 1 N, (p : ℝ) * ‖x p / (p : ℂ)‖ ^ 2 * r ^ (2 * p) := by
      have hfin := hsa.summable.sum_le_tsum s fun _ _ ↦ by positivity
      rw [hsa.tsum_eq] at hfin
      linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    have hmul_le : Real.pi * ∑ q ∈ s, ((q + 1 : ℕ) : ℝ) *
          ‖∑ p ∈ Finset.Icc 1 N, schlichtGrunskyCoeff f p (q + 1) * x p‖ ^ 2 *
            (r ^ (2 * (q + 1)))⁻¹ ≤
        Real.pi * ∑ p ∈ Finset.Icc 1 N, (p : ℝ) * ‖x p / (p : ℂ)‖ ^ 2 * r ^ (2 * p) := by
      rw [Finset.mul_sum]
      calc
        ∑ q ∈ s, Real.pi * (((q + 1 : ℕ) : ℝ) *
            ‖∑ p ∈ Finset.Icc 1 N, schlichtGrunskyCoeff f p (q + 1) * x p‖ ^ 2 *
              (r ^ (2 * (q + 1)))⁻¹)
            = ∑ q ∈ s, Real.pi * ((q + 1 : ℕ) : ℝ) *
                ‖-∑ p ∈ Finset.Icc 1 N, schlichtGrunskyCoeff f p (q + 1) * x p‖ ^ 2 *
                  (r ^ (2 * (q + 1)))⁻¹ := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [norm_neg]; ring
        _ ≤ Real.pi * ∑ p ∈ Finset.Icc 1 N, (p : ℝ) * ‖x p / (p : ℂ)‖ ^ 2 * r ^ (2 * p) := hle_sum
    have hdiv := le_of_mul_le_mul_left hmul_le hpi
    refine hdiv.trans_eq (Finset.sum_congr rfl fun p hp ↦ ?_)
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp hp).1
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [norm_div, Complex.norm_natCast, div_pow]
    field_simp [hp0]
  have hfin_le : ∀ s : Finset ℕ, ∑ q ∈ s, ((q + 1 : ℕ) : ℝ) *
      ‖∑ p ∈ Finset.Icc 1 N, schlichtGrunskyCoeff f p (q + 1) * x p‖ ^ 2 ≤
      ∑ p ∈ Finset.Icc 1 N, ‖x p‖ ^ 2 / (p : ℝ) := by
    intro s
    have hcontL : ContinuousAt (fun r : ℝ ↦ ∑ q ∈ s, ((q + 1 : ℕ) : ℝ) *
        ‖∑ p ∈ Finset.Icc 1 N, schlichtGrunskyCoeff f p (q + 1) * x p‖ ^ 2 *
          (r ^ (2 * (q + 1)))⁻¹) 1 :=
      (continuousOn_finsetSum s fun q _ ↦ continuousOn_const.mul
        ((continuousOn_pow (2 * (q + 1))).inv₀ fun r hr ↦ pow_ne_zero _ hr)).continuousAt
        (isOpen_ne.mem_nhds one_ne_zero)
    have hcontR : ContinuousAt (fun r : ℝ ↦
        ∑ p ∈ Finset.Icc 1 N, (‖x p‖ ^ 2 / (p : ℝ)) * r ^ (2 * p)) 1 :=
      (continuousOn_finsetSum (Finset.Icc 1 N) fun p _ ↦
        (continuous_const.mul (continuous_pow (2 * p))).continuousOn).continuousAt
        (isOpen_univ.mem_nhds (mem_univ _))
    have hlimL : Tendsto (fun r : ℝ ↦ ∑ q ∈ s, ((q + 1 : ℕ) : ℝ) *
        ‖∑ p ∈ Finset.Icc 1 N, schlichtGrunskyCoeff f p (q + 1) * x p‖ ^ 2 *
          (r ^ (2 * (q + 1)))⁻¹)
        (𝓝[>] 1) (𝓝 (∑ q ∈ s, ((q + 1 : ℕ) : ℝ) *
          ‖∑ p ∈ Finset.Icc 1 N, schlichtGrunskyCoeff f p (q + 1) * x p‖ ^ 2)) := by
      simpa using hcontL.tendsto.mono_left nhdsWithin_le_nhds
    have hlimR : Tendsto (fun r : ℝ ↦
        ∑ p ∈ Finset.Icc 1 N, (‖x p‖ ^ 2 / (p : ℝ)) * r ^ (2 * p))
        (𝓝[>] 1) (𝓝 (∑ p ∈ Finset.Icc 1 N, ‖x p‖ ^ 2 / (p : ℝ))) := by
      simpa using hcontR.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hlimL hlimR ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hr_bound hr s
  have hsumm : Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) *
      ‖∑ p ∈ Finset.Icc 1 N, schlichtGrunskyCoeff f p (q + 1) * x p‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ by positivity) hfin_le
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hfin_le⟩

/-- **Grunsky's infinite inequality:** for every $f \in \mathcal{S}$ and sequence
$x : \mathbb{N} \to \mathbb{C}$ satisfying $\sum_{p=1}^\infty |x_p|^2 / p < \infty$, the inner
sums $\sum_{p=1}^\infty \omega_{p, q}(f) x_p$ converge for all $q \ge 1$, the weighted
$\ell^2$ series converges, and
$\sum_{q=1}^\infty q |\sum_{p=1}^\infty \omega_{p, q}(f) x_p|^2 \le$
$\sum_{p=1}^\infty |x_p|^2 / p$. -/
theorem grunsky_ineq {f : ℂ → ℂ} (hf : IsSchlicht f) {x : ℕ → ℂ}
    (hx : Summable (fun p : ℕ ↦ ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ))) :
    (∀ q : ℕ, Summable (fun p : ℕ ↦ schlichtGrunskyCoeff f (p + 1) (q + 1) * x (p + 1))) ∧
    Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) *
      ‖∑' p : ℕ, schlichtGrunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2) ∧
    (∑' q : ℕ, ((q + 1 : ℕ) : ℝ) *
      ‖∑' p : ℕ, schlichtGrunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2) ≤
      ∑' p : ℕ, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ) := by
  have hcol_summ : ∀ q : ℕ, Summable (fun p : ℕ ↦
      ((p + 1 : ℕ) : ℝ) * ‖schlichtGrunskyCoeff f (p + 1) (q + 1)‖ ^ 2) := fun q ↦ by
    have hfin := (grunsky_ineq_fin hf (q + 1) (fun p ↦ if p = q + 1 then 1 else 0)).1
    refine hfin.congr fun p ↦ ?_
    rw [schlichtGrunskyCoeff_symm hf (p + 1) (q + 1)]
    have hq_mem : q + 1 ∈ Finset.Icc 1 (q + 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    rw [Finset.sum_eq_single (q + 1)]
    · simp
    · intro k _ hk; simp [hk]
    · intro hnot; exact absurd hq_mem hnot
  have hinner_summ : ∀ q : ℕ, Summable (fun p : ℕ ↦
      schlichtGrunskyCoeff f (p + 1) (q + 1) * x (p + 1)) := fun q ↦ by
    have hdom : Summable (fun p : ℕ ↦ (1 / 2 : ℝ) *
        (((p + 1 : ℕ) : ℝ) * ‖schlichtGrunskyCoeff f (p + 1) (q + 1)‖ ^ 2 +
          ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ))) :=
      ((hcol_summ q).add hx).mul_left (1 / 2)
    refine Summable.of_norm_bounded hdom fun p ↦ ?_
    have hp_pos : (0 : ℝ) < (p + 1 : ℕ) := by positivity
    have hsq : 0 ≤ (((p + 1 : ℕ) : ℝ) * ‖schlichtGrunskyCoeff f (p + 1) (q + 1)‖ -
        ‖x (p + 1)‖) ^ 2 := sq_nonneg _
    have ham : 2 * (((p + 1 : ℕ) : ℝ) * ‖schlichtGrunskyCoeff f (p + 1) (q + 1)‖ *
        ‖x (p + 1)‖) ≤
        ((p + 1 : ℕ) : ℝ) ^ 2 * ‖schlichtGrunskyCoeff f (p + 1) (q + 1)‖ ^ 2 + ‖x (p + 1)‖ ^ 2 := by
      linarith
    have ham' : ‖schlichtGrunskyCoeff f (p + 1) (q + 1)‖ * ‖x (p + 1)‖ ≤
        (1 / 2 : ℝ) * (((p + 1 : ℕ) : ℝ) * ‖schlichtGrunskyCoeff f (p + 1) (q + 1)‖ ^ 2 +
          ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ)) := by
      have hdiv := div_le_div_of_nonneg_right ham hp_pos.le
      have hp_ne : ((p + 1 : ℕ) : ℝ) ≠ 0 := hp_pos.ne'
      field_simp [hp_ne] at hdiv ⊢
      linarith
    rwa [norm_mul]
  have hfin_le : ∀ s : Finset ℕ, ∑ q ∈ s, ((q + 1 : ℕ) : ℝ) *
      ‖∑' p : ℕ, schlichtGrunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2 ≤
      ∑' p : ℕ, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ) := by
    intro s
    have hlim : Tendsto (fun N : ℕ ↦ ∑ q ∈ s, ((q + 1 : ℕ) : ℝ) *
        ‖∑ p ∈ Finset.Icc 1 N, schlichtGrunskyCoeff f p (q + 1) * x p‖ ^ 2)
        atTop (𝓝 (∑ q ∈ s, ((q + 1 : ℕ) : ℝ) *
          ‖∑' p : ℕ, schlichtGrunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert q s hq ih =>
        simp only [Finset.sum_insert hq]
        refine Tendsto.add (Tendsto.const_mul _ ?_) ih
        have hs_q := (hinner_summ q).hasSum.tendsto_sum_nat
        simp_rw [sum_Icc_one_eq_sum_range]
        exact (hs_q.norm).pow 2
    refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
    have hN := (grunsky_ineq_fin hf N x).1.sum_le_tsum s fun _ _ ↦ by positivity
    have hN_rhs := (grunsky_ineq_fin hf N x).2
    have hN_le : ∑ p ∈ Finset.Icc 1 N, ‖x p‖ ^ 2 / (p : ℝ) ≤
        ∑' p : ℕ, ‖x (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ) := by
      rw [sum_Icc_one_eq_sum_range]
      exact hx.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
    exact (hN.trans hN_rhs).trans hN_le
  have houter_summ : Summable (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) *
      ‖∑' p : ℕ, schlichtGrunskyCoeff f (p + 1) (q + 1) * x (p + 1)‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ by positivity) hfin_le
  exact ⟨hinner_summ, houter_summ, houter_summ.tsum_le_of_sum_le hfin_le⟩

private lemma summable_even_iff_of_odd_zero {E : Type*} [NormedAddCommGroup E] {F : ℕ → E}
    (hodd : ∀ p : ℕ, F (2 * p + 1) = 0) :
    (Summable F ↔ Summable (fun p : ℕ ↦ F (2 * p))) ∧
      (∑' n : ℕ, F n) = ∑' p : ℕ, F (2 * p) := by
  have hinj : Function.Injective (fun p : ℕ ↦ 2 * p) := fun _ _ h ↦ by dsimp at h; omega
  have hzero : ∀ n : ℕ, n ∉ Set.range (fun p : ℕ ↦ 2 * p) → F n = 0 := fun n hn ↦ by
    rcases Nat.even_or_odd n with ⟨p, hp⟩ | ⟨p, hp⟩
    · exact absurd ⟨p, show (fun k ↦ 2 * k) p = n from by dsimp; omega⟩ hn
    · rw [hp]; exact hodd p
  have hs_iff : Summable F ↔ Summable (fun p : ℕ ↦ F (2 * p)) :=
    (hinj.summable_iff hzero).symm
  refine ⟨hs_iff, ?_⟩
  by_cases hs : Summable (fun p : ℕ ↦ F (2 * p))
  · exact ((hinj.hasSum_iff hzero).mp hs.hasSum).tsum_eq
  · rw [tsum_eq_zero_of_not_summable (hs_iff.not.mpr hs), tsum_eq_zero_of_not_summable hs]

/-- **Odd Grunsky inequality:** for every odd univalent function $h \in \mathcal{S}$ and every
sequence $x : \mathbb{N} \to \mathbb{C}$ satisfying
$\sum_{p=0}^\infty |x_{2p+1}|^2 / (2p + 1) < \infty$, the inner sums
$\sum_{p=0}^\infty \omega_{2p+1, 2q+1}(h) x_{2p+1}$ converge for all $q \in \mathbb{N}$, the
weighted $\ell^2$ series converges, and
$\sum_{q=0}^\infty (2q + 1) |\sum_{p=0}^\infty \omega_{2p+1, 2q+1}(h) x_{2p+1}|^2 \le$
$\sum_{p=0}^\infty |x_{2p+1}|^2 / (2p + 1)$. -/
theorem grunsky_ineq_odd {h : ℂ → ℂ} (hh : IsSchlicht h)
    (hodd : ∀ z ∈ Metric.ball (0 : ℂ) 1, h (-z) = -h z) {x : ℕ → ℂ}
    (hx : Summable (fun p : ℕ ↦ ‖x (2 * p + 1)‖ ^ 2 / ((2 * p + 1 : ℕ) : ℝ))) :
    (∀ q : ℕ, Summable (fun p : ℕ ↦
      schlichtGrunskyCoeff h (2 * p + 1) (2 * q + 1) * x (2 * p + 1))) ∧
    Summable (fun q : ℕ ↦ ((2 * q + 1 : ℕ) : ℝ) *
      ‖∑' p : ℕ, schlichtGrunskyCoeff h (2 * p + 1) (2 * q + 1) * x (2 * p + 1)‖ ^ 2) ∧
    (∑' q : ℕ, ((2 * q + 1 : ℕ) : ℝ) *
      ‖∑' p : ℕ, schlichtGrunskyCoeff h (2 * p + 1) (2 * q + 1) * x (2 * p + 1)‖ ^ 2) ≤
      ∑' p : ℕ, ‖x (2 * p + 1)‖ ^ 2 / ((2 * p + 1 : ℕ) : ℝ) := by
  let y : ℕ → ℂ := fun n ↦ if Odd n then x n else 0
  have hy_odd : ∀ p : ℕ, y (2 * p + 1) = x (2 * p + 1) := fun p ↦ by
    simp [y, Nat.odd_iff, Nat.add_mod]
  have hy_even : ∀ p : ℕ, y (2 * p + 2) = 0 := fun p ↦ by
    have hnot : ¬ Odd (2 * p + 2) := by rw [Nat.not_odd_iff_even]; exact ⟨p + 1, by omega⟩
    simp [y, hnot]
  have hy_pair := summable_even_iff_of_odd_zero
    (F := fun n : ℕ ↦ ‖y (n + 1)‖ ^ 2 / ((n + 1 : ℕ) : ℝ)) fun p ↦ by
      rw [show (2 * p + 1) + 1 = 2 * p + 2 by omega, hy_even p]; simp
  have hy_summ : Summable (fun p : ℕ ↦ ‖y (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ)) := by
    rw [hy_pair.1]
    refine hx.congr fun p ↦ ?_
    rw [hy_odd p]
  have hy_tsum : ∑' p : ℕ, ‖y (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ) =
      ∑' p : ℕ, ‖x (2 * p + 1)‖ ^ 2 / ((2 * p + 1 : ℕ) : ℝ) := by
    rw [hy_pair.2]
    exact tsum_congr fun p ↦ by rw [hy_odd p]
  obtain ⟨hinn, hout, hineq⟩ := grunsky_ineq hh hy_summ
  have hinn_pair : ∀ q : ℕ,
      (Summable (fun n : ℕ ↦ schlichtGrunskyCoeff h (n + 1) (2 * q + 1) * y (n + 1)) ↔
        Summable (fun p : ℕ ↦
          schlichtGrunskyCoeff h (2 * p + 1) (2 * q + 1) * x (2 * p + 1))) ∧
      (∑' n : ℕ, schlichtGrunskyCoeff h (n + 1) (2 * q + 1) * y (n + 1)) =
        ∑' p : ℕ, schlichtGrunskyCoeff h (2 * p + 1) (2 * q + 1) * x (2 * p + 1) := fun q ↦ by
    have hp := summable_even_iff_of_odd_zero
      (F := fun n : ℕ ↦ schlichtGrunskyCoeff h (n + 1) (2 * q + 1) * y (n + 1)) fun p ↦ by
        rw [show (2 * p + 1) + 1 = 2 * p + 2 by omega, hy_even p, mul_zero]
    refine ⟨?_, ?_⟩
    · rw [hp.1]
      exact summable_congr fun p ↦ by rw [hy_odd p]
    · rw [hp.2]
      exact tsum_congr fun p ↦ by rw [hy_odd p]
  have hzero_even : ∀ k : ℕ,
      ((2 * k + 1 + 1 : ℕ) : ℝ) *
        ‖∑' p : ℕ, schlichtGrunskyCoeff h (p + 1) (2 * k + 1 + 1) * y (p + 1)‖ ^ 2 = 0 :=
    fun k ↦ by
      have hterm0 : ∀ p : ℕ, schlichtGrunskyCoeff h (p + 1) (2 * k + 2) * y (p + 1) = 0 :=
        fun p ↦ by
          rcases Nat.even_or_odd (p + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
          · have hj' : p + 1 = 2 * (j - 1) + 2 ∨ p + 1 = 0 := by omega
            rcases hj' with h2 | h0
            · rw [h2, hy_even, mul_zero]
            · omega
          · rw [hj, schlichtGrunskyCoeff_eq_zero_of_odd_add hh hodd ⟨j + k + 1, by omega⟩,
              zero_mul]
      simp [show (2 * k + 1) + 1 = 2 * k + 2 by omega, hterm0]
  have hout_pair := summable_even_iff_of_odd_zero
    (F := fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) *
      ‖∑' p : ℕ, schlichtGrunskyCoeff h (p + 1) (q + 1) * y (p + 1)‖ ^ 2) hzero_even
  have hout_even : Summable (fun q : ℕ ↦ ((2 * q + 1 : ℕ) : ℝ) *
      ‖∑' p : ℕ, schlichtGrunskyCoeff h (p + 1) (2 * q + 1) * y (p + 1)‖ ^ 2) := by
    exact hout_pair.1.mp hout
  refine ⟨fun q ↦ (hinn_pair q).1.mp (hinn (2 * q)), ?_, ?_⟩
  · exact hout_even.congr fun q ↦ by rw [(hinn_pair q).2]
  · calc
      ∑' q : ℕ, ((2 * q + 1 : ℕ) : ℝ) *
          ‖∑' p : ℕ, schlichtGrunskyCoeff h (2 * p + 1) (2 * q + 1) * x (2 * p + 1)‖ ^ 2
          = ∑' q : ℕ, ((2 * q + 1 : ℕ) : ℝ) *
              ‖∑' p : ℕ, schlichtGrunskyCoeff h (p + 1) (2 * q + 1) * y (p + 1)‖ ^ 2 :=
            tsum_congr fun q ↦ by rw [(hinn_pair q).2]
      _ = ∑' q : ℕ, ((q + 1 : ℕ) : ℝ) *
            ‖∑' p : ℕ, schlichtGrunskyCoeff h (p + 1) (q + 1) * y (p + 1)‖ ^ 2 :=
            hout_pair.2.symm
      _ ≤ ∑' p : ℕ, ‖y (p + 1)‖ ^ 2 / ((p + 1 : ℕ) : ℝ) := hineq
      _ = ∑' p : ℕ, ‖x (2 * p + 1)‖ ^ 2 / ((2 * p + 1 : ℕ) : ℝ) := hy_tsum

end Complex
