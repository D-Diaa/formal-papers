module

public import PaperLib.Probability.SpinGlassConformalKPZ.AiryIntegral
public import PaperLib.Probability.SpinGlassConformalKPZ.KPZSpaces

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hastings–McLeod Painlevé II Global Positivity and Two-Sided Asymptotics

Upgrades any global `C^2` Painlevé II solution `q''(x) = x q(x) + 2 q(x)^3` satisfying the
right-tail Airy asymptotic `q(x) / Ai(x) → 1` as `x → +∞` and the left-tail spectral energy lower
bound `∫_{x > -t} (x + t) q(x)^2 dx ≥ c₀ * t^(3/2) * log t` to a full
`IsTwoSidedHastingsMcLeodSolution q`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ProbabilityTheory

/-! ### 0. Reusable calculus and ODE helper lemmas -/

private lemma antitoneOn_Ici_of_hasDerivAt_nonpos {a : ℝ} {f : ℝ → ℝ} (f' : ℝ → ℝ)
    (hd : ∀ t, HasDerivAt f (f' t) t) (hle : ∀ t > a, f' t ≤ 0) : AntitoneOn f (Ici a) :=
  antitoneOn_of_deriv_nonpos (convex_Ici a)
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hd t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [interior_Ici] at ht; rw [(hd t).deriv]; exact hle t ht

private lemma exists_pos_Ioo_of_hasDerivAt_pos {f : ℝ → ℝ} {a d : ℝ}
    (hd : HasDerivAt f d a) (h0 : f a = 0) (hd_pos : 0 < d) :
    ∃ ε > 0, ∀ x ∈ Ioo a (a + ε), 0 < f x := by
  obtain ⟨ε, hε, hε_pos⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hd.tendsto_slope_zero_right.eventually (Ioi_mem_nhds hd_pos)))
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  have h1 : 0 < x - a := sub_pos.mpr hx.1
  have h2 := hε_pos (by rw [Real.dist_eq, sub_zero, abs_of_pos h1]; linarith [hx.2]) h1
  rwa [smul_eq_mul, inv_mul_eq_div, add_sub_cancel, h0, sub_zero, div_pos_iff_of_pos_right h1] at h2

private lemma deriv_nonneg_of_pos_right {f : ℝ → ℝ} {a d : ℝ} (hd : HasDerivAt f d a)
    (h0 : f a = 0) (hpos : ∀ x > a, 0 < f x) : 0 ≤ d := by
  by_contra hlt; push Not at hlt
  obtain ⟨ε, hε, hneg⟩ := exists_pos_Ioo_of_hasDerivAt_pos hd.neg (by simp [h0]) (neg_pos.mpr hlt)
  have h1 := hneg (a + ε / 2) ⟨by linarith, by linarith⟩
  dsimp only [Pi.neg_apply] at h1; linarith [hpos (a + ε / 2) (by linarith)]

private lemma deriv_nonpos_of_neg_right {f : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hd : HasDerivAt f d a) (h0 : f a = 0) (hneg : ∀ x ∈ Ioo a b, f x < 0) : d ≤ 0 := by
  by_contra hgt; push Not at hgt
  obtain ⟨ε, hε, hpos⟩ := exists_pos_Ioo_of_hasDerivAt_pos hd h0 hgt
  set r : ℝ := min (ε / 2) ((b - a) / 2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos (sub_pos.mpr hab))
  linarith [hpos (a + r) ⟨by linarith, by linarith [min_le_left (ε / 2) ((b - a) / 2)]⟩,
    hneg (a + r) ⟨by linarith, by linarith [min_le_right (ε / 2) ((b - a) / 2)]⟩]

private lemma deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {a : ℝ}
    (hf : Differentiable ℝ f) (hf' : Differentiable ℝ (deriv f))
    (hmax : IsLocalMax f a) : deriv (deriv f) a ≤ 0 := by
  by_contra hgt; push Not at hgt
  obtain ⟨δ, hδ, hδ_max⟩ := Metric.eventually_nhds_iff.mp hmax
  obtain ⟨ε, hε, hε_pos⟩ :=
    exists_pos_Ioo_of_hasDerivAt_pos (hf' a).hasDerivAt hmax.deriv_eq_zero hgt
  set r : ℝ := min (δ / 2) (ε / 2); have hr : 0 < r := lt_min (half_pos hδ) (half_pos hε)
  have hmono : StrictMonoOn f (Icc a (a + r)) :=
    strictMonoOn_of_deriv_pos (convex_Icc a (a + r)) hf.continuous.continuousOn fun x hx ↦ by
      rw [interior_Icc] at hx
      exact hε_pos x ⟨hx.1, hx.2.trans_le (by linarith [min_le_right (δ / 2) (ε / 2)])⟩
  have hle : f (a + r) ≤ f a := hδ_max (by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr]; linarith [min_le_left (δ / 2) (ε / 2)])
  linarith [hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)]

private lemma le_mul_rpow_of_deriv_le {E : ℝ → ℝ} {t₀ α : ℝ} (ht₀ : 0 < t₀)
    (hE : ∀ t ≥ t₀, HasDerivAt E (deriv E t) t) (hle : ∀ t ≥ t₀, deriv E t ≤ α * E t / t) :
    ∀ t ≥ t₀, E t ≤ (E t₀ * t₀ ^ (-α)) * t ^ α := by
  let ψ : ℝ → ℝ := fun t ↦ E t * t ^ (-α)
  have hanti : AntitoneOn ψ (Ici t₀) := antitoneOn_of_deriv_nonpos (convex_Ici t₀)
    (fun t ht ↦ ((hE t ht).continuousAt.mul (Real.continuousAt_rpow_const t (-α)
      (Or.inl (ht₀.trans_le ht).ne'))).continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      exact ((hE t ht.le).differentiableAt.mul (Real.hasDerivAt_rpow_const (p := -α)
        (Or.inl (ht₀.trans ht).ne')).differentiableAt).differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Ici] at ht; have htp : 0 < t := ht₀.trans ht
      have hd : HasDerivAt ψ ((deriv E t - α * E t / t) * t ^ (-α)) t :=
        ((hE t ht.le).mul (Real.hasDerivAt_rpow_const (p := -α) (Or.inl htp.ne'))).congr_deriv (by
          rw [Real.rpow_sub htp, Real.rpow_one]; ring)
      rw [hd.deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hle t ht.le))
        (Real.rpow_nonneg htp.le _)
  intro t ht; have htp : 0 < t := ht₀.trans_le ht
  have h2 := mul_le_mul_of_nonneg_right (hanti le_rfl ht ht) (Real.rpow_nonneg htp.le α)
  rwa [mul_assoc, ← Real.rpow_add htp, neg_add_cancel, Real.rpow_zero, mul_one] at h2

private lemma false_of_linear_growth_and_sqrt_upper {f : ℝ → ℝ} {s₀ m : ℝ}
    (hs₀ : s₀ < 0) (hm : 0 < m) (hlower : ∀ s ≤ s₀, f s₀ + m * (s₀ - s) ≤ f s)
    (hupper : ∀ s ≤ s₀, f s ≤ Real.sqrt (-s + 1)) (hf0 : 0 ≤ f s₀) : False := by
  set y : ℝ := max 1 ((4 - 2 * s₀) / m ^ 2); set s : ℝ := s₀ - y
  have hy1 : 1 ≤ y := le_max_left _ _; have hs : s ≤ s₀ := by dsimp only [s]; linarith
  have hym : 4 - 2 * s₀ ≤ m ^ 2 * y := by
    have := (div_le_iff₀ (by positivity : 0 < m ^ 2)).mp (le_max_right 1 ((4 - 2 * s₀) / m ^ 2))
    linarith
  have hlo : f s₀ + m * y ≤ f s := by
    have := hlower s hs; rwa [show s₀ - s = y by dsimp only [s]; ring] at this
  have hsq : (m * y) ^ 2 ≤ -s + 1 := by
    have h3 := pow_le_pow_left₀ (by positivity : 0 ≤ m * y)
      (by linarith [hupper s hs] : m * y ≤ Real.sqrt (-s + 1)) 2
    rwa [Real.sq_sqrt (by dsimp only [s]; linarith)] at h3
  have hmy : 1 ≤ m ^ 2 * y / 2 := by linarith
  have hquad : y + (2 - s₀) ≤ m ^ 2 * y ^ 2 := by nlinarith
  dsimp only [s] at hsq; nlinarith

/-! ### 1. Right-tail limit, positivity on `[0, ∞)`, and exponential decay -/

private lemma p2_tendsto_atTop {q : ℝ → ℝ}
    (hright : Tendsto (fun x : ℝ ↦ q x / Real.airyAi x) atTop (nhds 1)) :
    Tendsto q atTop (nhds 0) := by
  obtain ⟨C, _, hC⟩ := exists_airyAi_exp_bound 1 0 zero_lt_one
  have hAi0 : Tendsto Real.airyAi atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simpa [Real.norm_eq_abs] using hC x hx
  refine (show Tendsto (fun x : ℝ ↦ (q x / Real.airyAi x) * Real.airyAi x) atTop (nhds 0) by
    simpa using hright.mul hAi0).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  exact div_mul_cancel₀ (q x) (airyAi_pos_of_nonneg hx).ne'

private lemma p2_pos_of_nonneg {q : ℝ → ℝ}
    (hq_diff : Differentiable ℝ q) (hq'_diff : Differentiable ℝ (deriv q))
    (hode : ∀ x : ℝ, deriv (deriv q) x = x * q x + 2 * q x ^ 3)
    (hright : Tendsto (fun x : ℝ ↦ q x / Real.airyAi x) atTop (nhds 1)) :
    ∀ x ≥ (0 : ℝ), 0 < q x := by
  have hq0 := p2_tendsto_atTop hright
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hright.eventually (Ioi_mem_nhds zero_lt_one))
  set M₀ : ℝ := max M 0
  have hpos_M : ∀ x ≥ M₀, 0 < q x := fun x hx ↦
    (div_pos_iff_of_pos_right (airyAi_pos_of_nonneg ((le_max_right M 0).trans hx))).mp
      (hM x ((le_max_left M 0).trans hx))
  by_contra hall; push Not at hall; obtain ⟨x_bad, hx_bad0, hx_bad⟩ := hall
  let S : Set ℝ := {x : ℝ | 0 ≤ x ∧ q x ≤ 0}
  have hS_bdd : BddAbove S := ⟨M₀, fun x hx ↦ by
    by_contra hgt; push Not at hgt; exact not_lt_of_ge hx.2 (hpos_M x hgt.le)⟩
  set x₀ : ℝ := sSup S
  have hx₀_mem : x₀ ∈ S := (isClosed_Ici.inter (isClosed_le hq_diff.continuous
    continuous_const)).csSup_mem ⟨x_bad, hx_bad0, hx_bad⟩ hS_bdd
  have hpos_right : ∀ x > x₀, 0 < q x := fun x hx ↦ by
    by_contra hle; push Not at hle
    exact not_lt_of_ge (le_csSup hS_bdd ⟨hx₀_mem.1.trans hx.le, hle⟩) hx
  have hqx₀ : q x₀ = 0 := le_antisymm hx₀_mem.2 (ge_of_tendsto
    ((hq_diff.continuous.tendsto x₀).mono_left (nhdsWithin_le_nhds (s := Ioi x₀)))
    (by filter_upwards [self_mem_nhdsWithin] with x (hx : x₀ < x); exact (hpos_right x hx).le))
  have hd_mono : StrictMonoOn (deriv q) (Ici x₀) :=
    strictMonoOn_of_deriv_pos (convex_Ici x₀) hq'_diff.continuous.continuousOn fun x hx ↦ by
      rw [interior_Ici] at hx; rw [hode x]
      have : 0 < x := hx₀_mem.1.trans_lt hx; have := hpos_right x hx; positivity
  have hd0 : 0 ≤ deriv q x₀ := deriv_nonneg_of_pos_right (hq_diff x₀).hasDerivAt hqx₀ hpos_right
  have hq_mono : StrictMonoOn q (Ici x₀) :=
    strictMonoOn_of_deriv_pos (convex_Ici x₀) hq_diff.continuous.continuousOn fun x hx ↦ by
      rw [interior_Ici] at hx; exact hd0.trans_lt (hd_mono le_rfl hx.le hx)
  obtain ⟨y, hy1, hy2⟩ := ((hq0.eventually (Iio_mem_nhds (hpos_right (x₀ + 1) (by linarith)))).and
    (eventually_ge_atTop (x₀ + 1))).exists
  exact not_lt_of_ge
    (hq_mono.monotoneOn (show x₀ ≤ x₀ + 1 by linarith) (show x₀ ≤ y by linarith [hy2]) hy2) hy1

private lemma p2_right_tail_props {q : ℝ → ℝ}
    (hq_diff : Differentiable ℝ q) (hq'_diff : Differentiable ℝ (deriv q))
    (hode : ∀ x : ℝ, deriv (deriv q) x = x * q x + 2 * q x ^ 3)
    (hpos0 : ∀ x ≥ (0 : ℝ), 0 < q x) (hq0 : Tendsto q atTop (nhds 0)) :
    (∀ x ≥ (0 : ℝ), deriv q x < 0) ∧ Tendsto (deriv q) atTop (nhds 0) ∧
      (∀ x ≥ (1 : ℝ), q x ≤ q 1 * Real.exp (1 - x)) := by
  have hd_mono : StrictMonoOn (deriv q) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hq'_diff.continuous.continuousOn fun x hx ↦ by
      rw [interior_Ici] at hx; rw [hode x]; have : 0 < x := hx; have := hpos0 x hx.le; positivity
  have hd_neg : ∀ x ≥ (0 : ℝ), deriv q x < 0 := fun x hx ↦ by
    by_contra hge; push Not at hge
    have hmono : MonotoneOn q (Ici x) := monotoneOn_of_deriv_nonneg (convex_Ici x)
      hq_diff.continuous.continuousOn hq_diff.differentiableOn fun y hy ↦ by
        rw [interior_Ici] at hy
        exact hge.trans (hd_mono.monotoneOn hx (hx.trans hy.le) hy.le)
    obtain ⟨y, hy1, hy2⟩ :=
      ((hq0.eventually (Iio_mem_nhds (hpos0 x hx))).and (eventually_ge_atTop x)).exists
    exact not_lt_of_ge (hmono le_rfl hy2 hy2) hy1
  have hd_lim : Tendsto (deriv q) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    suffices h : ∃ N : ℝ, 0 ≤ N ∧ -ε < deriv q N by
      obtain ⟨N, hN0, hN⟩ := h; refine ⟨N, fun x hx ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_neg (hd_neg x (hN0.trans hx))]
      linarith [hN.trans_le (hd_mono.monotoneOn hN0 (hN0.trans hx) hx)]
    by_contra hall; push Not at hall
    let M : ℝ := q 0 / ε + 1; have hM : 0 < M := by have := hpos0 0 le_rfl; positivity
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q (deriv q) hM
      hq_diff.continuous.continuousOn fun y _ ↦ (hq_diff y).hasDerivAt
    rw [sub_zero] at hslope
    have hqM : q M - q 0 ≤ -ε * M := by nlinarith [(eq_div_iff hM.ne').mp hslope, hall c hc.1.le]
    have hεM : ε * M = q 0 + ε := by dsimp only [M]; field_simp [hε.ne']
    linarith [hpos0 M hM.le]
  have hexp : ∀ x ≥ (1 : ℝ), q x ≤ q 1 * Real.exp (1 - x) := fun x hx ↦ by
    have hEa : AntitoneOn (fun t ↦ deriv q t ^ 2 - q t ^ 2) (Ici 1) :=
      antitoneOn_Ici_of_hasDerivAt_nonpos (fun t ↦ 2 * deriv q t * (deriv (deriv q) t - q t))
        (fun t ↦ (((hasDerivAt_pow 2 (deriv q t)).comp t (hq'_diff t).hasDerivAt).sub
          ((hasDerivAt_pow 2 (q t)).comp t (hq_diff t).hasDerivAt)).congr_deriv (by ring))
        fun t ht ↦ by
          rw [hode t]; have hqt := hpos0 t (by linarith); have hdt := hd_neg t (by linarith)
          nlinarith [sq_nonneg (q t), show 0 ≤ t * q t + 2 * q t ^ 3 - q t by
            nlinarith [sq_nonneg (q t)]]
    have hEl : Tendsto (fun t ↦ deriv q t ^ 2 - q t ^ 2) atTop (nhds 0) := by
      simpa using (hd_lim.pow 2).sub (hq0.pow 2)
    have hga : AntitoneOn (fun s ↦ Real.exp s * q s) (Ici 1) :=
      antitoneOn_Ici_of_hasDerivAt_nonpos (fun t ↦ Real.exp t * (q t + deriv q t))
        (fun t ↦ ((Real.hasDerivAt_exp t).mul (hq_diff t).hasDerivAt).congr_deriv (by ring))
        fun t ht ↦ by
          have hEt : 0 ≤ deriv q t ^ 2 - q t ^ 2 := by
            by_contra hlt; push Not at hlt
            obtain ⟨y, hy1, hy2⟩ :=
              ((hEl.eventually (Ioi_mem_nhds hlt)).and (eventually_ge_atTop t)).exists
            exact not_lt_of_ge (hEa ht.le (ht.le.trans hy2) hy2) hy1
          have hqt := hpos0 t (by linarith); have hdt := hd_neg t (by linarith)
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg t) (by nlinarith)
    rw [Real.exp_sub, mul_div_assoc', le_div_iff₀ (Real.exp_pos x)]; linarith [hga le_rfl hx hx]
  exact ⟨hd_neg, hd_lim, hexp⟩

/-! ### 2. Painlevé II Hamiltonian and energy identities -/

private noncomputable def p2Ham (q : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv q s ^ 2 - s * q s ^ 2 - q s ^ 4

private lemma hasDerivAt_p2Ham {q : ℝ → ℝ}
    (hq_diff : Differentiable ℝ q) (hq'_diff : Differentiable ℝ (deriv q))
    (hode : ∀ x : ℝ, deriv (deriv q) x = x * q x + 2 * q x ^ 3) (s : ℝ) :
    HasDerivAt (p2Ham q) (-(q s ^ 2)) s := by
  have h1 := (hasDerivAt_pow 2 (deriv q s)).comp s (hq'_diff s).hasDerivAt
  have h2 := (hasDerivAt_id s).mul ((hasDerivAt_pow 2 (q s)).comp s (hq_diff s).hasDerivAt)
  refine ((h1.sub h2).sub ((hasDerivAt_pow 4 (q s)).comp s (hq_diff s).hasDerivAt)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, id_eq, Function.comp_apply]
  rw [hode s]; ring

private lemma p2_sq_exp_bound {q : ℝ → ℝ} (hpos0 : ∀ x ≥ (0 : ℝ), 0 < q x)
    (hexp : ∀ x ≥ (1 : ℝ), q x ≤ q 1 * Real.exp (1 - x)) {x : ℝ} (hx : 1 ≤ x) :
    q x ^ 2 ≤ q 1 ^ 2 * Real.exp (2 - 2 * x) := by
  have h1 := mul_le_mul (hexp x hx) (hexp x hx) (hpos0 x (by linarith)).le
    (by positivity [hpos0 1 zero_le_one])
  rw [← sq, mul_mul_mul_comm, ← sq, ← Real.exp_add] at h1
  simpa only [show (1 - x) + (1 - x) = 2 - 2 * x by ring] using h1

private lemma p2_integrableOn_one_add_abs_mul_sq {q : ℝ → ℝ}
    (hq_diff : Differentiable ℝ q) (hpos0 : ∀ x ≥ (0 : ℝ), 0 < q x)
    (hexp : ∀ x ≥ (1 : ℝ), q x ≤ q 1 * Real.exp (1 - x)) (a : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (1 + |x|) * q x ^ 2) (Ioi a) := by
  have hcont : Continuous fun x : ℝ ↦ (1 + |x|) * q x ^ 2 := by have := hq_diff.continuous; fun_prop
  have htail : IntegrableOn (fun x : ℝ ↦ (1 + |x|) * q x ^ 2) (Ioi (1 : ℝ)) := by
    refine (((integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 1).congr_fun
      (g := fun x : ℝ ↦ Real.exp (-x)) (fun x _ ↦ by ring_nf) measurableSet_Ioi).const_mul
      (2 * q 1 ^ 2 * Real.exp 2)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    have hlin : 1 + |x| ≤ 2 * Real.exp x := by
      rw [abs_of_pos (by linarith)]; linarith [Real.add_one_le_exp x, Real.exp_pos x]
    rw [Real.norm_of_nonneg (by positivity)]
    have hmul := mul_le_mul hlin (p2_sq_exp_bound hpos0 hexp hx.le) (sq_nonneg _) (by positivity)
    have hex : Real.exp x * Real.exp (2 - 2 * x) = Real.exp 2 * Real.exp (-x) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    linarith [show (2 * Real.exp x) * (q 1 ^ 2 * Real.exp (2 - 2 * x)) =
      (2 * q 1 ^ 2 * Real.exp 2) * Real.exp (-x) by linear_combination 2 * q 1 ^ 2 * hex]
  by_cases ha : a ≤ 1
  · rw [(Ioc_union_Ioi_eq_Ioi ha).symm]; exact hcont.integrableOn_Ioc.union htail
  · exact htail.mono_set (Ioi_subset_Ioi (le_of_not_ge ha))

private lemma p2_integrableOn_sq {q : ℝ → ℝ} (hq_diff : Differentiable ℝ q)
    (hint : ∀ a : ℝ, IntegrableOn (fun x : ℝ ↦ (1 + |x|) * q x ^ 2) (Ioi a)) (a : ℝ) :
    IntegrableOn (fun x : ℝ ↦ q x ^ 2) (Ioi a) :=
  (hint a).mono' (hq_diff.continuous.pow 2).aestronglyMeasurable (Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [abs_nonneg x, sq_nonneg (q x)])

private lemma p2_integrableOn_sub_mul_sq {q : ℝ → ℝ} (hq_diff : Differentiable ℝ q)
    (hint : ∀ a : ℝ, IntegrableOn (fun x : ℝ ↦ (1 + |x|) * q x ^ 2) (Ioi a)) (s : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (x - s) * q x ^ 2) (Ioi s) :=
  ((hint s).const_mul (1 + |s|)).mono' (by have := hq_diff.continuous; fun_prop)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (q x))]
      have h1 : |x - s| ≤ (1 + |s|) * (1 + |x|) := by
        have := abs_sub x s; nlinarith [abs_nonneg x, abs_nonneg s]
      linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (q x))])

private lemma p2Ham_tendsto_atTop {q : ℝ → ℝ} (hpos0 : ∀ x ≥ (0 : ℝ), 0 < q x)
    (hq0 : Tendsto q atTop (nhds 0)) (hd_lim : Tendsto (deriv q) atTop (nhds 0))
    (hexp : ∀ x ≥ (1 : ℝ), q x ≤ q 1 * Real.exp (1 - x)) : Tendsto (p2Ham q) atTop (nhds 0) := by
  have hmid : Tendsto (fun s : ℝ ↦ s * q s ^ 2) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (q 1 ^ 2 * Real.exp 2))
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    rw [Real.norm_of_nonneg (by positivity [hpos0 s (by linarith)])]
    exact (mul_le_mul (by linarith [Real.add_one_le_exp s]) (p2_sq_exp_bound hpos0 hexp hs)
      (sq_nonneg _) (Real.exp_pos s).le).trans_eq (by
      rw [mul_left_comm, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring)
  exact show Tendsto (fun s : ℝ ↦ deriv q s ^ 2 - s * q s ^ 2 - q s ^ 4) atTop (nhds 0) by
    simpa using ((hd_lim.pow 2).sub hmid).sub (hq0.pow 4)

private lemma p2Ham_eq_integral {q : ℝ → ℝ}
    (hq_diff : Differentiable ℝ q) (hq'_diff : Differentiable ℝ (deriv q))
    (hode : ∀ x : ℝ, deriv (deriv q) x = x * q x + 2 * q x ^ 3)
    (hint_sq : ∀ a : ℝ, IntegrableOn (fun x : ℝ ↦ q x ^ 2) (Ioi a))
    (hH_lim : Tendsto (p2Ham q) atTop (nhds 0)) (s : ℝ) :
    p2Ham q s = ∫ x in Ioi s, q x ^ 2 := by
  linarith [integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun x ↦ -p2Ham q x) (f' := fun x ↦ q x ^ 2)
    (fun x _ ↦ by have h := (hasDerivAt_p2Ham hq_diff hq'_diff hode x).neg; rwa [neg_neg] at h)
    (hint_sq s) (by simpa using hH_lim.neg)]

private lemma p2Ham_pos {q : ℝ → ℝ}
    (hq_diff : Differentiable ℝ q) (hpos0 : ∀ x ≥ (0 : ℝ), 0 < q x)
    (hint_sq : ∀ a : ℝ, IntegrableOn (fun x : ℝ ↦ q x ^ 2) (Ioi a))
    (hH_eq : ∀ s : ℝ, p2Ham q s = ∫ x in Ioi s, q x ^ 2) (s : ℝ) : 0 < p2Ham q s := by
  set a : ℝ := max s 0
  have h1 : 0 < ∫ x in a..(a + 1), q x ^ 2 :=
    intervalIntegral.integral_pos (by linarith) (hq_diff.continuous.pow 2).continuousOn
      (fun _ _ ↦ sq_nonneg _) ⟨a, ⟨le_rfl, by linarith⟩, by
        have := hpos0 a (le_max_right s 0); positivity⟩
  rw [intervalIntegral.integral_of_le (by linarith : a ≤ a + 1)] at h1
  linarith [hH_eq s, setIntegral_mono_set (hint_sq s) (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun x (hx : x ∈ Ioc a (a + 1)) ↦ (le_max_left s 0).trans_lt hx.1)]

private lemma p2_integrableOn_p2Ham {q : ℝ → ℝ}
    (hq_diff : Differentiable ℝ q) (hq'_diff : Differentiable ℝ (deriv q))
    (hpos0 : ∀ x ≥ (0 : ℝ), 0 < q x)
    (hexp : ∀ x ≥ (1 : ℝ), q x ≤ q 1 * Real.exp (1 - x))
    (hint_sq : ∀ a : ℝ, IntegrableOn (fun x : ℝ ↦ q x ^ 2) (Ioi a))
    (hH_eq : ∀ s : ℝ, p2Ham q s = ∫ x in Ioi s, q x ^ 2) (a : ℝ) :
    IntegrableOn (p2Ham q) (Ioi a) := by
  have hcont : Continuous (p2Ham q) := by
    have := hq_diff.continuous; have := hq'_diff.continuous; exact by
      change Continuous (fun s ↦ deriv q s ^ 2 - s * q s ^ 2 - q s ^ 4); fun_prop
  have htail : IntegrableOn (p2Ham q) (Ioi (1 : ℝ)) := by
    refine ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 1).const_mul
      (q 1 ^ 2 * Real.exp 2 / 2)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    rw [hH_eq u, Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _)]
    have hmono : ∫ x in Ioi u, q x ^ 2 ≤ ∫ x in Ioi u, (q 1 ^ 2 * Real.exp 2) * Real.exp (-2 * x) :=
      setIntegral_mono_on (hint_sq u) ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0)
        u).const_mul _) measurableSet_Ioi fun x (hx : u < x) ↦
          (p2_sq_exp_bound hpos0 hexp (hu.le.trans hx.le)).trans_eq (by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) u] at hmono
    exact hmono.trans_eq (by ring)
  by_cases ha : a ≤ 1
  · rw [(Ioc_union_Ioi_eq_Ioi ha).symm]; exact hcont.integrableOn_Ioc.union htail
  · exact htail.mono_set (Ioi_subset_Ioi (le_of_not_ge ha))

private lemma integral_sub_mul_sq_eq_integral_p2Ham {q : ℝ → ℝ}
    (hq_diff : Differentiable ℝ q)
    (hint_sub : ∀ s : ℝ, IntegrableOn (fun x : ℝ ↦ (x - s) * q x ^ 2) (Ioi s))
    (hH_eq : ∀ s : ℝ, p2Ham q s = ∫ x in Ioi s, q x ^ 2) (s : ℝ) :
    ∫ x in Ioi s, (x - s) * q x ^ 2 = ∫ u in Ioi s, p2Ham q u := by
  let μ : Measure ℝ := volume.restrict (Ioi s)
  let G : ℝ → ℝ → ℝ := fun u x ↦ if u < x then q x ^ 2 else 0
  have hF_meas : AEStronglyMeasurable (Function.uncurry G) (μ.prod μ) :=
    (((hq_diff.continuous.pow 2).comp continuous_snd).aestronglyMeasurable.indicator
      (isOpen_lt continuous_fst continuous_snd).measurableSet).congr (Eventually.of_forall fun p ↦
        by simp [Function.uncurry, G, Set.indicator_apply])
  have hinner_u (x : ℝ) (hx : s < x) :
      Integrable (fun u : ℝ ↦ G u x) μ ∧ ∫ u : ℝ, G u x ∂μ = (x - s) * q x ^ 2 := by
    rw [show (fun u : ℝ ↦ G u x) = (Iio x).indicator (fun _ ↦ q x ^ 2) by
        ext u; simp [G, Set.indicator_apply],
      integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, setIntegral_indicator measurableSet_Iio,
      show Iio x ∩ Ioi s = Ioo s x by ext u; simp [and_comm],
      show Ioi s ∩ Iio x = Ioo s x by ext u; simp]
    refine ⟨integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne), ?_⟩
    rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hx.le)]
  have hF_int : Integrable (Function.uncurry G) (μ.prod μ) := by
    rw [integrable_prod_iff' hF_meas]
    refine ⟨by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x h; exact (hinner_u x h).1,
      (hint_sub s).congr ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hnn : ∀ u, 0 ≤ G u x := fun u ↦ by dsimp only [G]; split_ifs <;> positivity
    simpa only [Function.uncurry, Real.norm_of_nonneg (hnn _)] using (hinner_u x hx).2.symm
  have hlhs : ∫ u : ℝ, ∫ x : ℝ, G u x ∂μ ∂μ = ∫ u in Ioi s, p2Ham q u :=
    setIntegral_congr_fun measurableSet_Ioi fun u (hu : s < u) ↦ by
      rw [show (fun x : ℝ ↦ G u x) = (Ioi u).indicator (fun x ↦ q x ^ 2) by
          ext x; simp [G, Set.indicator_apply], setIntegral_indicator measurableSet_Ioi,
        show Ioi s ∩ Ioi u = Ioi u from inter_eq_right.mpr (Ioi_subset_Ioi hu.le), hH_eq u]
  rw [← setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ (hinner_u x hx).2, ← hlhs,
    integral_integral_swap hF_int]

/-! ### 3. Global positivity `∀ x : ℝ, 0 < q x` via `E(t) = O(t^{1/2})` contradiction -/

private lemma p2Ham_lt_sq_div_four_at_zero {q : ℝ → ℝ}
    (hq_diff : Differentiable ℝ q) (hq'_diff : Differentiable ℝ (deriv q))
    (hode : ∀ x : ℝ, deriv (deriv q) x = x * q x + 2 * q x ^ 3)
    (hd0_neg : deriv q 0 < 0) {s₀ : ℝ} (hs₀ : s₀ < 0)
    (hqs₀ : q s₀ = 0) (hpos_right : ∀ x > s₀, 0 < q x) :
    p2Ham q s₀ < s₀ ^ 2 / 4 := by
  obtain ⟨s_m, hs_m_mem, hs_m_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hs₀.le) hq_diff.continuous.continuousOn
  have hqm_pos : 0 < q s_m := (hpos_right 0 hs₀).trans_le (hs_m_max (right_mem_Icc.mpr hs₀.le))
  have hsm_gt : s₀ < s_m := lt_of_le_of_ne hs_m_mem.1 (by intro h; rw [← h] at hqm_pos; linarith)
  have hsm_lt : s_m < 0 := lt_of_le_of_ne hs_m_mem.2 fun h ↦ by
    rw [h] at hs_m_max
    have hnd : HasDerivAt (fun t ↦ q (-t) - q 0) (-deriv q 0) 0 := by
      simpa only [Function.comp_def, neg_zero, mul_neg, mul_one] using
        ((hq_diff (-0)).hasDerivAt.comp 0 (hasDerivAt_neg (0 : ℝ))).sub_const (q 0)
    obtain ⟨ε, hε, hpos⟩ := exists_pos_Ioo_of_hasDerivAt_pos hnd (by simp) (neg_pos.mpr hd0_neg)
    set r : ℝ := min (ε / 2) (-s₀ / 2)
    have hr : 0 < r := lt_min (half_pos hε) (half_pos (neg_pos.mpr hs₀))
    linarith [hpos r ⟨hr, by linarith [min_le_left (ε / 2) (-s₀ / 2)]⟩,
      show q (-r) ≤ q 0 from hs_m_max ⟨by linarith [min_le_right (ε / 2) (-s₀ / 2)], by linarith⟩]
  have hloc : IsLocalMax q s_m := Filter.eventually_of_mem (Ioo_mem_nhds hsm_gt hsm_lt)
    fun x hx ↦ hs_m_max ⟨hx.1.le, hx.2.le⟩
  have hddm : deriv (deriv q) s_m ≤ 0 := deriv_deriv_nonpos_of_isLocalMax hq_diff hq'_diff hloc
  rw [hode s_m] at hddm
  have hqm_sq : q s_m ^ 2 ≤ -s_m / 2 := by nlinarith
  have hHm : p2Ham q s_m ≤ s_m ^ 2 / 4 := by
    dsimp only [p2Ham]; rw [hloc.deriv_eq_zero]; nlinarith [sq_nonneg (q s_m ^ 2 + s_m / 2)]
  have hlin_int : IntervalIntegrable (fun x : ℝ ↦ -x / 2) volume s₀ s_m :=
    (by fun_prop : Continuous fun x : ℝ ↦ -x / 2).intervalIntegrable s₀ s_m
  have hsq_int : IntervalIntegrable (fun x : ℝ ↦ q x ^ 2) volume s₀ s_m :=
    (by have := hq_diff.continuous; fun_prop : Continuous fun x : ℝ ↦ q x ^ 2).intervalIntegrable
      s₀ s_m
  have hint_pos : 0 < ∫ x in s₀..s_m, (-x / 2 - q x ^ 2) := intervalIntegral.integral_pos hsm_gt
    (by have := hq_diff.continuous; fun_prop : Continuous fun x ↦ -x / 2 - q x ^ 2).continuousOn
    (fun x hx ↦ by
      have hqx_le : q x ≤ q s_m := hs_m_max ⟨hx.1.le, hx.2.trans hsm_lt.le⟩
      nlinarith [hpos_right x hx.1, hx.2])
    ⟨s₀, left_mem_Icc.mpr hsm_gt.le, by rw [hqs₀]; linarith⟩
  have hftc_lin := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ ↦ -(x ^ 2 / 4)) (f' := fun x : ℝ ↦ -x / 2)
    (fun x _ ↦ (((hasDerivAt_pow 2 x).div_const 4).neg).congr_deriv (by ring)) hlin_int
  have hftc_H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x ↦ -p2Ham q x) (f' := fun x ↦ q x ^ 2)
    (fun x _ ↦ by have h1 := (hasDerivAt_p2Ham hq_diff hq'_diff hode x).neg; rwa [neg_neg] at h1)
    hsq_int
  rw [intervalIntegral.integral_sub hlin_int hsq_int] at hint_pos; linarith

private lemma p2_reflected_energy_sqrt_bound {u E : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hu_diff : Differentiable ℝ u)
    (hddu : ∀ t, HasDerivAt (deriv u) (-t * u t + 2 * u t ^ 3) t)
    (hE_eq : ∀ t, E t = deriv u t ^ 2 + t * u t ^ 2 - u t ^ 4)
    (hE_pos : ∀ t, 0 < E t) (hE_deriv : ∀ t, HasDerivAt E (u t ^ 2) t)
    (hut₀ : u t₀ = 0) (hEt₀ : E t₀ < t₀ ^ 2 / 4) :
    ∃ T₁ ≥ max t₀ 1, ∃ C₂ > 0, ∀ t ≥ T₁, E t ≤ C₂ * t ^ ((1 : ℝ) / 2) := by
  have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun x ↦ (hE_deriv x).continuousAt
  set c : ℝ := E t₀ / t₀ ^ 2; set δ : ℝ := 1 / 4 - c
  have hδ_pos : 0 < δ := by
    dsimp only [δ, c]; rw [sub_pos, div_lt_iff₀ (sq_pos_of_pos ht₀)]; linarith
  set β : ℝ := (1 / 2 + Real.sqrt δ)⁻¹; have hβ_pos : 0 < β := by dsimp only [β]; positivity
  have hβ_lt : β < 2 := by
    dsimp only [β]; rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith [Real.sqrt_pos.mpr hδ_pos]
  have hstep : ∀ t ≥ t₀, u t ^ 2 ≤ t / 2 → E t ≤ c * t ^ 2 →
      u t ^ 2 ≤ (1 / 2 - Real.sqrt δ) * t ∧ u t ^ 2 ≤ β * E t / t := fun t ht hu2 hEc ↦ by
    have htp : 0 < t := ht₀.trans_le ht
    have hsq : (Real.sqrt δ * t) ^ 2 ≤ (t / 2 - u t ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hδ_pos.le]
      have hE := hE_eq t; dsimp only [δ] at *; nlinarith [sq_nonneg (deriv u t)]
    have hu_le : u t ^ 2 ≤ (1 / 2 - Real.sqrt δ) * t := by nlinarith [Real.sqrt_nonneg δ]
    have hden : β⁻¹ * t ≤ t - u t ^ 2 := by dsimp only [β]; rw [inv_inv]; linarith
    have h1 : u t ^ 2 * (β⁻¹ * t) ≤ E t := (mul_le_mul_of_nonneg_left hden (sq_nonneg _)).trans
      (by have := hE_eq t; nlinarith [sq_nonneg (deriv u t)])
    refine ⟨hu_le, (le_div_iff₀ htp).mpr ?_⟩
    have h2 := mul_le_mul_of_nonneg_left h1 hβ_pos.le
    have h3 : β * (u t ^ 2 * (β⁻¹ * t)) = u t ^ 2 * t := by field_simp [hβ_pos.ne']
    linarith
  have hbarrier : ∀ t ≥ t₀, u t ^ 2 < t / 2 ∧ E t ≤ c * t ^ 2 := by
    by_contra hnb; push Not at hnb
    let A : Set ℝ := {t : ℝ | t₀ ≤ t ∧ ¬ (u t ^ 2 < t / 2 ∧ E t ≤ c * t ^ 2)}
    have hA_ne : A.Nonempty := let ⟨t, ht, hnt⟩ := hnb
      ⟨t, ht, fun ⟨h1, h2⟩ ↦ not_le_of_gt (hnt h1) h2⟩
    have hA_bdd : BddBelow A := ⟨t₀, fun _ ht ↦ ht.1⟩
    set t₁ : ℝ := sInf A; have ht₁_ge : t₀ ≤ t₁ := le_csInf hA_ne fun _ ht ↦ ht.1
    have htp₁ : 0 < t₁ := ht₀.trans_le ht₁_ge
    have hpre : ∀ t ∈ Ico t₀ t₁, u t ^ 2 < t / 2 ∧ E t ≤ c * t ^ 2 := fun t ht ↦ by
      by_contra hbad; exact not_lt_of_ge (csInf_le hA_bdd ⟨ht.1, hbad⟩) ht.2
    have ht₁_le : u t₁ ^ 2 ≤ t₁ / 2 ∧ E t₁ ≤ c * t₁ ^ 2 := by
      rcases ht₁_ge.eq_or_lt with hEq | hlt
      · rw [← hEq]; refine ⟨by simp [hut₀]; linarith, ?_⟩
        dsimp only [c]; rw [div_mul_cancel₀ _ (sq_pos_of_pos ht₀).ne']
      · refine ⟨le_of_tendsto_of_tendsto
            ((hu_diff.continuous.pow 2).tendsto t₁ |>.mono_left (nhdsWithin_le_nhds (s := Iio t₁)))
            ((continuous_id.div_const 2).tendsto t₁ |>.mono_left (nhdsWithin_le_nhds (s := Iio t₁)))
            (by filter_upwards [Ioo_mem_nhdsLT hlt] with t ht; exact (hpre t ⟨ht.1.le, ht.2⟩).1.le),
          le_of_tendsto_of_tendsto ((hE_cont.tendsto t₁).mono_left
            (nhdsWithin_le_nhds (s := Iio t₁))) (((continuous_const.mul (continuous_pow 2)).tendsto
              t₁).mono_left (nhdsWithin_le_nhds (s := Iio t₁)))
            (by filter_upwards [Ioo_mem_nhdsLT hlt] with t ht; exact (hpre t ⟨ht.1.le, ht.2⟩).2)⟩
    have ⟨hu₁_le, hdu₁_le⟩ := hstep t₁ ht₁_ge ht₁_le.1 ht₁_le.2
    have hu₁_lt : u t₁ ^ 2 < t₁ / 2 := by nlinarith [Real.sqrt_pos.mpr hδ_pos]
    let φ : ℝ → ℝ := fun t ↦ E t / t ^ 2
    have hφ_d (t : ℝ) (ht : 0 < t) : HasDerivAt φ ((u t ^ 2 * t - 2 * E t) / t ^ 3) t := by
      refine ((hE_deriv t).div (hasDerivAt_pow 2 t) (sq_pos_of_pos ht).ne').congr_deriv ?_
      field_simp [ht.ne']; ring
    have hφ'_neg : (u t₁ ^ 2 * t₁ - 2 * E t₁) / t₁ ^ 3 < 0 :=
      div_neg_of_neg_of_pos (by have := (le_div_iff₀ htp₁).mp hdu₁_le; nlinarith [hE_pos t₁])
        (pow_pos htp₁ 3)
    have hφ'_cont : ContinuousAt (fun t : ℝ ↦ (u t ^ 2 * t - 2 * E t) / t ^ 3) t₁ := by
      have := hu_diff.continuous
      exact ContinuousAt.div (by fun_prop) (by fun_prop) (pow_pos htp₁ 3).ne'
    have hu_cont : ContinuousAt (fun t : ℝ ↦ u t ^ 2 - t / 2) t₁ := by
      have := hu_diff.continuous; fun_prop
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp
      ((hφ'_cont.eventually (Iio_mem_nhds hφ'_neg)).and
        (hu_cont.eventually (Iio_mem_nhds (sub_neg.mpr hu₁_lt))))
    have hφ_anti : AntitoneOn φ (Icc t₁ (t₁ + ε / 2)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc t₁ (t₁ + ε / 2))
        (fun t ht ↦ (hφ_d t (htp₁.trans_le ht.1)).continuousAt.continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hφ_d t (htp₁.trans ht.1)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht; rw [(hφ_d t (htp₁.trans ht.1)).deriv]
          exact (hε (by rw [Real.dist_eq, abs_of_pos (by linarith [ht.1])]; linarith [ht.2])).1.le
    have hle_inf : t₁ + ε / 2 ≤ t₁ := le_csInf hA_ne fun t ht ↦ by
      by_contra hlt; push Not at hlt; refine ht.2 ?_
      by_cases h1 : t < t₁
      · exact hpre t ⟨ht.1, h1⟩
      · push Not at h1
        have hd : dist t t₁ < ε := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
        exact ⟨sub_neg.mp (hε hd).2, (div_le_iff₀ (sq_pos_of_pos (htp₁.trans_le h1))).mp
          ((hφ_anti (left_mem_Icc.mpr (by linarith)) ⟨h1, hlt.le⟩ h1).trans
            ((div_le_iff₀ (sq_pos_of_pos htp₁)).mpr ht₁_le.2))⟩
    linarith
  have hE_beta : ∀ t ≥ t₀, E t ≤ (E t₀ * t₀ ^ (-β)) * t ^ β :=
    le_mul_rpow_of_deriv_le ht₀ (fun t _ ↦ by rw [(hE_deriv t).deriv]; exact hE_deriv t)
      fun t ht ↦ by
        rw [(hE_deriv t).deriv]; exact (hstep t ht (hbarrier t ht).1.le (hbarrier t ht).2).2
  have hE_div_sq : Tendsto (fun t : ℝ ↦ E t / t ^ 2) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using
        (tendsto_rpow_neg_atTop (show 0 < 2 - β by linarith)).const_mul (E t₀ * t₀ ^ (-β)))
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have htp : 0 < t := ht₀.trans_le ht
    rw [Real.norm_of_nonneg (div_nonneg (hE_pos t).le (sq_nonneg t))]
    exact (div_le_div_of_nonneg_right (hE_beta t ht) (sq_nonneg t)).trans_eq (by
      rw [mul_div_assoc, ← Real.rpow_natCast t 2, ← Real.rpow_sub htp]; norm_cast)
  obtain ⟨T₁_raw, hT₁_raw⟩ := eventually_atTop.mp
    (hE_div_sq.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < (1 / 100 : ℝ) * (99 / 100))))
  set T₁ : ℝ := max (max T₁_raw t₀) 1
  have hT₁_ge_t₀ : t₀ ≤ T₁ := (le_max_right T₁_raw t₀).trans (le_max_left _ 1)
  have hT₁_ge_1 : 1 ≤ T₁ := le_max_right _ 1; have hT₁_pos : 0 < T₁ := zero_lt_one.trans_le hT₁_ge_1
  have hboot : ∀ t ≥ T₁, u t ^ 2 ≤ 2 * E t / t ∧ deriv u t ^ 2 ≤ E t ∧
      u t ^ 2 ≤ (100 / 99 : ℝ) * E t / t := fun t ht ↦ by
    have htp : 0 < t := hT₁_pos.trans_le ht
    have hEt : E t ≤ (99 / 10000 : ℝ) * t ^ 2 := by
      have h1 := hT₁_raw t (((le_max_left T₁_raw t₀).trans (le_max_left _ 1)).trans ht)
      rw [div_le_iff₀ (sq_pos_of_pos htp)] at h1; linarith
    have hu_half := (hbarrier t (hT₁_ge_t₀.trans ht)).1.le
    have hsq : ((49 / 100 : ℝ) * t) ^ 2 ≤ (t / 2 - u t ^ 2) ^ 2 := by
      have := hE_eq t; nlinarith [sq_nonneg (deriv u t)]
    have hu_small : u t ^ 2 ≤ (1 / 100 : ℝ) * t := by nlinarith
    have h1 : (99 / 100 : ℝ) * t * u t ^ 2 ≤ E t := by
      have := hE_eq t; nlinarith [sq_nonneg (u t), sq_nonneg (deriv u t)]
    refine ⟨(le_div_iff₀ htp).mpr (by nlinarith),
      by have := hE_eq t; nlinarith [sq_nonneg (u t)], (le_div_iff₀ htp).mpr (by nlinarith)⟩
  set C₁ : ℝ := E T₁ * T₁ ^ (-(100 / 99 : ℝ))
  have hC₁_pos : 0 < C₁ := mul_pos (hE_pos T₁) (Real.rpow_pos_of_pos hT₁_pos _)
  have hE_boot : ∀ t ≥ T₁, E t ≤ C₁ * t ^ ((100 : ℝ) / 99) :=
    le_mul_rpow_of_deriv_le hT₁_pos (fun t _ ↦ by rw [(hE_deriv t).deriv]; exact hE_deriv t)
      fun t ht ↦ by rw [(hE_deriv t).deriv]; exact (hboot t ht).2.2
  let g : ℝ → ℝ := fun t ↦ E t * t ^ (-(1 / 2 : ℝ)) + (u t * deriv u t / 2) * t ^ (-(3 / 2 : ℝ))
  have hg_d (t : ℝ) (ht : 0 < t) : HasDerivAt g ((3 / 2 : ℝ) * u t ^ 4 * t ^ (-(3 / 2 : ℝ)) -
      (3 / 4 : ℝ) * u t * deriv u t * t ^ (-(5 / 2 : ℝ))) t := by
    refine (((hE_deriv t).mul (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl ht.ne'))).add
      ((((hu_diff t).hasDerivAt.mul (hddu t)).div_const 2).mul (Real.hasDerivAt_rpow_const
        (p := -(3 / 2 : ℝ)) (Or.inl ht.ne')))).congr_deriv ?_
    have hpm : t * t ^ (-(3 / 2 : ℝ)) = t ^ (-(1 / 2 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht]; congr 1; norm_num
    rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num,
      show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num, hE_eq t]
    dsimp only [Pi.mul_apply]; linear_combination (-(u t ^ 2)) * hpm
  have hu2_bd : ∀ t ≥ T₁, u t ^ 2 ≤ 2 * C₁ * t ^ ((1 : ℝ) / 99) := fun t ht ↦ by
    have htp : 0 < t := hT₁_pos.trans_le ht
    have hdiv : t ^ ((100 : ℝ) / 99) / t = t ^ ((1 : ℝ) / 99) := by
      nth_rw 2 [← Real.rpow_one t]; rw [← Real.rpow_sub htp]; congr 1; norm_num
    refine (hboot t ht).1.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hE_boot t ht) zero_le_two) htp.le).trans_eq ?_)
    rw [mul_div_assoc, ← mul_assoc, mul_div_assoc, hdiv]; dsimp only [C₁]; ring
  have huu'_bd : ∀ t ≥ T₁, |u t * deriv u t| ≤ 2 * C₁ * t ^ ((51 : ℝ) / 99) := fun t ht ↦ by
    have htp : 0 < t := hT₁_pos.trans_le ht; have ht1 : 1 ≤ t := hT₁_ge_1.trans ht
    have hsq : (u t * deriv u t) ^ 2 ≤ (2 * C₁ * t ^ ((51 : ℝ) / 99)) ^ 2 := by
      rw [mul_pow]
      refine (mul_le_mul (hu2_bd t ht) ((hboot t ht).2.1.trans (hE_boot t ht))
        (sq_nonneg _) (by positivity)).trans ?_
      rw [show (2 * C₁ * t ^ ((1 : ℝ) / 99)) * (C₁ * t ^ ((100 : ℝ) / 99)) =
        2 * C₁ ^ 2 * (t ^ ((1 : ℝ) / 99) * t ^ ((100 : ℝ) / 99)) by ring, ← Real.rpow_add htp]
      refine (mul_le_mul (by nlinarith : 2 * C₁ ^ 2 ≤ 4 * C₁ ^ 2)
        (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num : (1 : ℝ) / 99 + 100 / 99 ≤ 102 / 99))
        (Real.rpow_nonneg htp.le _) (by positivity)).trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul htp.le]
      exact congrArg₂ (· * ·) (by ring) (by congr 1; norm_num)
    rw [← sq_abs] at hsq; nlinarith [abs_nonneg (u t * deriv u t),
      show (0 : ℝ) ≤ 2 * C₁ * t ^ ((51 : ℝ) / 99) by positivity]
  set B : ℝ := 6 * C₁ ^ 2 + (3 / 2 : ℝ) * C₁
  have hg'_le : ∀ t ≥ T₁, deriv g t ≤ B * t ^ (-(5 / 4 : ℝ)) := fun t ht ↦ by
    have htp : 0 < t := hT₁_pos.trans_le ht; have ht1 : 1 ≤ t := hT₁_ge_1.trans ht
    rw [(hg_d t htp).deriv]
    have hu4 : u t ^ 4 ≤ 4 * C₁ ^ 2 * t ^ ((2 : ℝ) / 99) := by
      have h1 := pow_le_pow_left₀ (sq_nonneg (u t)) (hu2_bd t ht) 2
      rw [show (u t ^ 2) ^ 2 = u t ^ 4 by ring] at h1
      refine h1.trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul htp.le]
      exact congrArg₂ (· * ·) (by ring) (by congr 1; norm_num)
    have hterm1 : (3 / 2 : ℝ) * u t ^ 4 * t ^ (-(3 / 2 : ℝ)) ≤ 6 * C₁ ^ 2 * t ^ (-(5 / 4 : ℝ)) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu4 (by norm_num))
        (Real.rpow_nonneg htp.le _)).trans (by
        rw [show (3 / 2 : ℝ) * (4 * C₁ ^ 2 * t ^ ((2 : ℝ) / 99)) * t ^ (-(3 / 2 : ℝ)) =
          6 * C₁ ^ 2 * (t ^ ((2 : ℝ) / 99) * t ^ (-(3 / 2 : ℝ))) by ring, ← Real.rpow_add htp]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num))
          (by positivity))
    have hterm2 : -((3 / 4 : ℝ) * u t * deriv u t * t ^ (-(5 / 2 : ℝ))) ≤
        (3 / 2 : ℝ) * C₁ * t ^ (-(5 / 4 : ℝ)) :=
      (show -((3 / 4 : ℝ) * u t * deriv u t * t ^ (-(5 / 2 : ℝ))) =
          (3 / 4 : ℝ) * (-(u t * deriv u t)) * t ^ (-(5 / 2 : ℝ)) by ring).trans_le
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((neg_le_abs _).trans (huu'_bd t ht)) (by norm_num))
          (Real.rpow_nonneg htp.le _)).trans (by
          rw [show (3 / 4 : ℝ) * (2 * C₁ * t ^ ((51 : ℝ) / 99)) * t ^ (-(5 / 2 : ℝ)) =
            (3 / 2 : ℝ) * C₁ * (t ^ ((51 : ℝ) / 99) * t ^ (-(5 / 2 : ℝ))) by ring,
            ← Real.rpow_add htp]
          exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num))
            (by positivity)))
    dsimp only [B]; linarith
  let hfun : ℝ → ℝ := fun t ↦ g t + 4 * B * t ^ (-(1 / 4 : ℝ))
  have hh_anti : AntitoneOn hfun (Ici T₁) := antitoneOn_of_deriv_nonpos (convex_Ici T₁)
    (fun t ht ↦ ((hg_d t (hT₁_pos.trans_le ht)).continuousAt.add (continuousAt_const.mul
      (Real.continuousAt_rpow_const t _ (Or.inl (hT₁_pos.trans_le ht).ne')))).continuousWithinAt)
    (fun t ht ↦ by
      rw [interior_Ici] at ht
      exact ((hg_d t (hT₁_pos.trans ht)).differentiableAt.add
        ((Real.hasDerivAt_rpow_const (p := -(1 / 4 : ℝ)) (Or.inl (hT₁_pos.trans ht).ne')).const_mul
          (4 * B)).differentiableAt).differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Ici] at ht; have htp : 0 < t := hT₁_pos.trans ht
      have hd : HasDerivAt hfun (deriv g t - B * t ^ (-(5 / 4 : ℝ))) t :=
        (((hg_d t htp).congr_deriv (hg_d t htp).deriv.symm).add ((Real.hasDerivAt_rpow_const
          (p := -(1 / 4 : ℝ)) (Or.inl htp.ne')).const_mul (4 * B))).congr_deriv (by
            rw [show -(1 / 4 : ℝ) - 1 = -(5 / 4 : ℝ) by norm_num]; ring)
      rw [hd.deriv]; linarith [hg'_le t ht.le]
  set C₂ : ℝ := max (hfun T₁ + C₁) 1
  refine ⟨T₁, max_le hT₁_ge_t₀ hT₁_ge_1, C₂, zero_lt_one.trans_le (le_max_right _ 1), fun t ht ↦ ?_⟩
  have htp : 0 < t := hT₁_pos.trans_le ht; have ht1 : 1 ≤ t := hT₁_ge_1.trans ht
  have hg_le : g t ≤ hfun T₁ := by
    have h1 := hh_anti le_rfl ht ht; have h2 : 0 ≤ 4 * B * t ^ (-(1 / 4 : ℝ)) := by positivity
    dsimp only [hfun] at h1; linarith
  have hrem : |u t * deriv u t / 2 * t ^ (-(3 / 2 : ℝ))| ≤ C₁ := by
    rw [abs_mul, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
      abs_of_nonneg (Real.rpow_nonneg htp.le _)]
    refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (huu'_bd t ht) zero_le_two)
      (Real.rpow_nonneg htp.le _)).trans (by
      rw [show (2 * C₁ * t ^ ((51 : ℝ) / 99)) / 2 * t ^ (-(3 / 2 : ℝ)) =
        C₁ * (t ^ ((51 : ℝ) / 99) * t ^ (-(3 / 2 : ℝ))) by ring, ← Real.rpow_add htp]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1
        (show (51 : ℝ) / 99 + -(3 / 2 : ℝ) ≤ 0 by norm_num)) hC₁_pos.le).trans_eq
        (by rw [Real.rpow_zero, mul_one]))
  have hE_rpow : E t * t ^ (-(1 / 2 : ℝ)) ≤ C₂ := by
    have h1 := (neg_le_abs _).trans hrem; have h2 : hfun T₁ + C₁ ≤ C₂ := le_max_left _ 1
    dsimp only [g] at hg_le; linarith
  have h3 := mul_le_mul_of_nonneg_right hE_rpow (Real.rpow_nonneg htp.le ((1 : ℝ) / 2))
  rwa [mul_assoc, ← Real.rpow_add htp, neg_add_cancel, Real.rpow_zero, mul_one] at h3

private lemma p2_pos_global {q : ℝ → ℝ}
    (hq_diff : Differentiable ℝ q) (hq'_diff : Differentiable ℝ (deriv q))
    (hode : ∀ x : ℝ, deriv (deriv q) x = x * q x + 2 * q x ^ 3)
    (hpos0 : ∀ x ≥ (0 : ℝ), 0 < q x) (hd0_neg : deriv q 0 < 0)
    (hH_pos : ∀ s : ℝ, 0 < p2Ham q s) (hH_int : IntegrableOn (p2Ham q) (Ioi (0 : ℝ)))
    (hdouble : ∀ s : ℝ, ∫ x in Ioi s, (x - s) * q x ^ 2 = ∫ u in Ioi s, p2Ham q u)
    (hbound : ∃ c₀ > 0, ∃ T₀ ≥ (2 : ℝ), ∀ t ≥ T₀,
      c₀ * t ^ ((3 : ℝ) / 2) * Real.log t ≤ ∫ x in Ioi (-t), (x + t) * q x ^ 2) :
    ∀ x : ℝ, 0 < q x := by
  by_contra hall; push Not at hall; obtain ⟨x_bad, hx_bad⟩ := hall
  let S : Set ℝ := {x : ℝ | q x ≤ 0}
  have hS_le0 : ∀ x ∈ S, x ≤ 0 := fun x hx ↦ by
    by_contra hgt; push Not at hgt; exact not_lt_of_ge hx (hpos0 x hgt.le)
  have hS_bdd : BddAbove S := ⟨0, hS_le0⟩
  set s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S :=
    (isClosed_le hq_diff.continuous continuous_const).csSup_mem ⟨x_bad, hx_bad⟩ hS_bdd
  have hs₀_neg : s₀ < 0 := lt_of_le_of_ne (csSup_le ⟨x_bad, hx_bad⟩ hS_le0) fun h ↦ by
    have h0 : q s₀ ≤ 0 := hs₀_mem; rw [h] at h0; exact not_lt_of_ge h0 (hpos0 0 le_rfl)
  have hpos_right : ∀ x > s₀, 0 < q x := fun x hx ↦ by
    by_contra hle; push Not at hle; exact not_lt_of_ge (le_csSup hS_bdd hle) hx
  have hqs₀ : q s₀ = 0 := le_antisymm hs₀_mem (ge_of_tendsto
    ((hq_diff.continuous.tendsto s₀).mono_left (nhdsWithin_le_nhds (s := Ioi s₀)))
    (by filter_upwards [self_mem_nhdsWithin] with x (hx : s₀ < x); exact (hpos_right x hx).le))
  have hHs₀ := p2Ham_lt_sq_div_four_at_zero hq_diff hq'_diff hode hd0_neg hs₀_neg hqs₀ hpos_right
  let u : ℝ → ℝ := fun t ↦ q (-t); let E : ℝ → ℝ := fun t ↦ p2Ham q (-t)
  have hdu (t : ℝ) : HasDerivAt u (-deriv q (-t)) t := by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      (hq_diff (-t)).hasDerivAt.comp t (hasDerivAt_neg t)
  have hddu (t : ℝ) : HasDerivAt (deriv u) (-t * u t + 2 * u t ^ 3) t := by
    rw [show deriv u = fun s ↦ -deriv q (-s) from funext fun s ↦ (hdu s).deriv]
    refine (((hq'_diff (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).neg).congr_deriv ?_
    rw [hode (-t)]; dsimp only [u]; ring
  have hE_d (t : ℝ) : HasDerivAt E (u t ^ 2) t := by
    simpa only [Function.comp_def, neg_mul, mul_neg, neg_neg, mul_one] using
      (hasDerivAt_p2Ham hq_diff hq'_diff hode (-t)).comp t (hasDerivAt_neg t)
  obtain ⟨T₁, hT₁_max, C₂, hC₂_pos, hE_half⟩ := p2_reflected_energy_sqrt_bound (u := u) (E := E)
    (neg_pos.mpr hs₀_neg) (hq_diff.comp differentiable_neg) hddu
    (fun t ↦ by dsimp only [E, p2Ham, u]; rw [(hdu t).deriv]; ring) (fun t ↦ hH_pos (-t)) hE_d
    (by simp [u, hqs₀]) (by simpa [E, neg_sq] using hHs₀)
  obtain ⟨c₀, hc₀, T₀, _, hbd⟩ := hbound
  have hE_cont : Continuous E := continuous_iff_continuousAt.mpr fun x ↦ (hE_d x).continuousAt
  set K : ℝ := (∫ v in (0 : ℝ)..T₁, E v) + ∫ w in Ioi (0 : ℝ), p2Ham q w
  set T : ℝ := max (max T₀ T₁) (Real.exp ((C₂ + |K| + 1) / c₀))
  have hT_T₀ : T₀ ≤ T := (le_max_left T₀ T₁).trans (le_max_left _ _)
  have hT_T₁ : T₁ ≤ T := (le_max_right T₀ T₁).trans (le_max_left _ _)
  have hT₁_ge_1 : 1 ≤ T₁ := (le_max_right _ 1).trans hT₁_max
  have hT_ge_1 : 1 ≤ T := hT₁_ge_1.trans hT_T₁; have hT_pos : 0 < T := zero_lt_one.trans_le hT_ge_1
  have hlog : (C₂ + |K| + 1) / c₀ ≤ Real.log T := by
    rw [← Real.log_exp ((C₂ + |K| + 1) / c₀)]
    exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  have hupper : ∫ x in Ioi (-T), (x + T) * q x ^ 2 ≤ C₂ * T ^ ((3 : ℝ) / 2) + K := by
    rw [show ∫ x in Ioi (-T), (x + T) * q x ^ 2 = ∫ w in Ioi (-T), p2Ham q w by
        simpa only [sub_neg_eq_add] using hdouble (-T),
      ← Ioc_union_Ioi_eq_Ioi (show -T ≤ 0 by linarith), setIntegral_union Ioc_disjoint_Ioi_same
        measurableSet_Ioi ((hE_cont.comp continuous_neg).integrableOn_Ioc.congr_fun
          (fun _ _ ↦ by simp [E]) measurableSet_Ioc) hH_int]
    have hcomp : ∫ w in Ioc (-T) (0 : ℝ), p2Ham q w = ∫ v in (0 : ℝ)..T, E v := by
      rw [← intervalIntegral.integral_of_le (show -T ≤ 0 by linarith)]
      have hneg := intervalIntegral.integral_comp_neg (f := p2Ham q) (a := (0 : ℝ)) (b := T)
      rw [neg_zero] at hneg; exact hneg.symm
    rw [hcomp, ← intervalIntegral.integral_add_adjacent_intervals
      (hE_cont.intervalIntegrable 0 T₁) (hE_cont.intervalIntegrable T₁ T)]
    have hm := intervalIntegral.integral_mono_on hT_T₁ (hE_cont.intervalIntegrable T₁ T)
      (intervalIntegrable_const (μ := volume)) fun v hv ↦
        (hE_half v hv.1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith [hv.1]) hv.2 (by norm_num)) hC₂_pos.le)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hm
    have hT12 : T * T ^ ((1 : ℝ) / 2) = T ^ ((3 : ℝ) / 2) := by
      nth_rw 1 [← Real.rpow_one T]; rw [← Real.rpow_add hT_pos]; congr 1; norm_num
    have htail_le : ∫ v in T₁..T, E v ≤ C₂ * T ^ ((3 : ℝ) / 2) :=
      hm.trans ((mul_le_mul_of_nonneg_right (by linarith : T - T₁ ≤ T) (by positivity)).trans_eq
        (by linear_combination C₂ * hT12))
    dsimp only [K]; linarith
  have hT32 : 1 ≤ T ^ ((3 : ℝ) / 2) := Real.one_le_rpow hT_ge_1 (by norm_num)
  have hprod : C₂ + |K| + 1 ≤ c₀ * Real.log T := by
    have := mul_le_mul_of_nonneg_left hlog hc₀.le; rwa [mul_div_cancel₀ _ hc₀.ne'] at this
  have hmul : (C₂ + |K| + 1) * T ^ ((3 : ℝ) / 2) ≤ c₀ * T ^ ((3 : ℝ) / 2) * Real.log T := by
    have := mul_le_mul_of_nonneg_right hprod (by positivity : 0 ≤ T ^ ((3 : ℝ) / 2)); linarith
  nlinarith [hbd T hT_T₀, hupper, hT32, le_abs_self K, abs_nonneg K]

/-! ### 4. Global strict monotonicity `∀ s : ℝ, deriv q s < 0` -/

private lemma p2_deriv_neg_global {q : ℝ → ℝ}
    (hq_diff : Differentiable ℝ q) (hq'_diff : Differentiable ℝ (deriv q))
    (hode : ∀ x : ℝ, deriv (deriv q) x = x * q x + 2 * q x ^ 3)
    (hpos : ∀ x : ℝ, 0 < q x) (hd_neg0 : ∀ x ≥ (0 : ℝ), deriv q x < 0) :
    ∀ s : ℝ, deriv q s < 0 := by
  by_contra hall; push Not at hall; obtain ⟨s_bad, hs_bad⟩ := hall
  let S : Set ℝ := {s : ℝ | s ≤ 0 ∧ 0 ≤ deriv q s}
  have hs_bad_neg : s_bad ≤ 0 := by
    by_contra hgt; push Not at hgt; exact not_lt_of_ge hs_bad (hd_neg0 s_bad hgt.le)
  have hS_bdd : BddAbove S := ⟨0, fun _ hs ↦ hs.1⟩; set s₁ : ℝ := sSup S
  have hs₁_mem : s₁ ∈ S := (isClosed_Iic.inter (isClosed_le continuous_const
    hq'_diff.continuous)).csSup_mem ⟨s_bad, hs_bad_neg, hs_bad⟩ hS_bdd
  have hs₁_neg : s₁ < 0 := lt_of_le_of_ne hs₁_mem.1 fun h ↦ by
    have h0 : 0 ≤ deriv q s₁ := hs₁_mem.2; rw [h] at h0; exact not_lt_of_ge h0 (hd_neg0 0 le_rfl)
  have hd_neg_right : ∀ s > s₁, deriv q s < 0 := fun s hs ↦ by
    by_cases h0 : s ≤ 0
    · by_contra hge; push Not at hge; exact not_lt_of_ge (le_csSup hS_bdd ⟨h0, hge⟩) hs
    · exact hd_neg0 s (le_of_not_ge h0)
  have hds₁ : deriv q s₁ = 0 := le_antisymm (le_of_tendsto
    ((hq'_diff.continuous.tendsto s₁).mono_left (nhdsWithin_le_nhds (s := Ioi s₁)))
    (by filter_upwards [self_mem_nhdsWithin] with s (hs : s₁ < s); exact (hd_neg_right s hs).le))
    hs₁_mem.2
  have hdd_le : deriv (deriv q) s₁ ≤ 0 :=
    deriv_nonpos_of_neg_right hs₁_neg (hq'_diff s₁).hasDerivAt hds₁ fun s hs ↦ hd_neg_right s hs.1
  have hddd : HasDerivAt (deriv (deriv q)) (q s₁) s₁ := by
    rw [show deriv (deriv q) = fun x ↦ x * q x + 2 * q x ^ 3 from funext hode]
    refine (((hasDerivAt_id s₁).mul (hq_diff s₁).hasDerivAt).add
      (((hasDerivAt_pow 3 (q s₁)).comp s₁ (hq_diff s₁).hasDerivAt).const_mul 2)).congr_deriv ?_
    rw [hds₁]; dsimp only [id_eq]; ring
  have hdd_neg : deriv (deriv q) s₁ < 0 := lt_of_le_of_ne hdd_le fun h0 ↦ by
    obtain ⟨ε, hε, hε_pos⟩ := exists_pos_Ioo_of_hasDerivAt_pos hddd h0 (hpos s₁)
    have hmono : StrictMonoOn (deriv q) (Icc s₁ (s₁ + ε / 2)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) hq'_diff.continuous.continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx; exact hε_pos x ⟨hx.1, by linarith [hx.2]⟩
    have hgt := hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
      (by linarith)
    rw [hds₁] at hgt; exact not_lt_of_gt hgt (hd_neg_right (s₁ + ε / 2) (by linarith))
  have hsum_neg : s₁ + 2 * q s₁ ^ 2 < 0 := by rw [hode s₁] at hdd_neg; nlinarith [hpos s₁]
  have hdd_cont : Continuous (deriv (deriv q)) := by
    rw [show deriv (deriv q) = fun x ↦ x * q x + 2 * q x ^ 3 from funext hode]
    have := hq_diff.continuous; fun_prop
  obtain ⟨ε, hε, hε_neg⟩ := Metric.eventually_nhds_iff.mp
    (hdd_cont.continuousAt.eventually (Iio_mem_nhds hdd_neg))
  have hpos_near : ∀ x ∈ Ico (s₁ - ε / 2) s₁, 0 < deriv q x := fun x hx ↦ by
    have hanti : StrictAntiOn (deriv q) (Icc (s₁ - ε / 2) s₁) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) hq'_diff.continuous.continuousOn fun y hy ↦ by
        rw [interior_Icc] at hy
        exact hε_neg (by rw [Real.dist_eq, abs_of_neg (by linarith [hy.2])]; linarith [hy.1])
    linarith [hanti ⟨hx.1, hx.2.le⟩ (right_mem_Icc.mpr (by linarith)) hx.2]
  have hd_pos_left : ∀ x < s₁, 0 < deriv q x := by
    by_contra hnb; push Not at hnb; obtain ⟨x_b, hxb_lt, hxb⟩ := hnb
    let B : Set ℝ := {x : ℝ | x ≤ s₁ - ε / 2 ∧ deriv q x ≤ 0}
    have hxb_le : x_b ≤ s₁ - ε / 2 := by
      by_contra hgt; push Not at hgt; exact not_lt_of_ge hxb (hpos_near x_b ⟨hgt.le, hxb_lt⟩)
    have hB_bdd : BddAbove B := ⟨s₁ - ε / 2, fun _ hx ↦ hx.1⟩; set s₂ : ℝ := sSup B
    have hs₂_mem : s₂ ∈ B := (isClosed_Iic.inter (isClosed_le hq'_diff.continuous
      continuous_const)).csSup_mem ⟨x_b, hxb_le, hxb⟩ hB_bdd
    have hs₂_lt : s₂ < s₁ := hs₂_mem.1.trans_lt (by linarith)
    have hq_mono : StrictMonoOn q (Icc s₂ s₁) :=
      strictMonoOn_of_deriv_pos (convex_Icc s₂ s₁) hq_diff.continuous.continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx
        by_cases h1 : x ≤ s₁ - ε / 2
        · by_contra hle; push Not at hle; exact not_lt_of_ge (le_csSup hB_bdd ⟨h1, hle⟩) hx.1
        · exact hpos_near x ⟨le_of_not_ge h1, hx.2⟩
    have hd_anti : StrictAntiOn (deriv q) (Icc s₂ s₁) :=
      strictAntiOn_of_deriv_neg (convex_Icc s₂ s₁) hq'_diff.continuous.continuousOn fun x hx ↦ by
        rw [interior_Icc] at hx; rw [hode x]
        have hqx := hq_mono.monotoneOn ⟨hx.1.le, hx.2.le⟩ (right_mem_Icc.mpr hs₂_lt.le) hx.2.le
        have : q x ^ 2 ≤ q s₁ ^ 2 := by nlinarith [hpos x, hpos s₁]
        nlinarith [hpos x, hx.2]
    linarith [hd_anti (left_mem_Icc.mpr hs₂_lt.le) (right_mem_Icc.mpr hs₂_lt.le) hs₂_lt, hs₂_mem.2]
  have hq_mono_left : StrictMonoOn q (Iic s₁) :=
    strictMonoOn_of_deriv_pos (convex_Iic s₁) hq_diff.continuous.continuousOn fun x hx ↦ by
      rw [interior_Iic] at hx; exact hd_pos_left x hx
  have hd_anti_left : StrictAntiOn (deriv q) (Iic s₁) :=
    strictAntiOn_of_deriv_neg (convex_Iic s₁) hq'_diff.continuous.continuousOn fun x hx ↦ by
      rw [interior_Iic] at hx; rw [hode x]; have hxlt : x < s₁ := hx
      have hqx := hq_mono_left.monotoneOn hxlt.le le_rfl hxlt.le
      have : q x ^ 2 ≤ q s₁ ^ 2 := by nlinarith [hpos x, hpos s₁]
      nlinarith [hpos x]
  set m : ℝ := deriv q (s₁ - 1); have hm : 0 < m := hd_pos_left (s₁ - 1) (by linarith)
  set x : ℝ := (s₁ - 1) - (q (s₁ - 1) + 1) / m
  have hx_lt : x < s₁ - 1 := by
    have : 0 < (q (s₁ - 1) + 1) / m := div_pos (by linarith [hpos (s₁ - 1)]) hm
    dsimp only [x]; linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q (deriv q) hx_lt
    hq_diff.continuous.continuousOn fun y _ ↦ (hq_diff y).hasDerivAt
  have hmc : m ≤ deriv q c :=
    hd_anti_left.antitoneOn (show c ≤ s₁ by linarith [hc.2]) (show s₁ - 1 ≤ s₁ by linarith) hc.2.le
  have hdiff := ((eq_div_iff (sub_pos.mpr hx_lt).ne').mp hslope).symm
  have hval : m * ((s₁ - 1) - x) = q (s₁ - 1) + 1 := by
    dsimp only [x]; rw [sub_sub_cancel]; field_simp [hm.ne']
  nlinarith [hpos x, sub_pos.mpr hx_lt]

/-! ### 5. Blowup ceiling `∀ s ≤ 0, q s ≤ Real.sqrt (-s + 1)` -/

private lemma p2_le_sqrt_neg_add_one {q : ℝ → ℝ}
    (hq_diff : Differentiable ℝ q) (hpos : ∀ x : ℝ, 0 < q x)
    (hd_neg : ∀ x : ℝ, deriv q x < 0) (hH_pos : ∀ x : ℝ, 0 < p2Ham q x) :
    ∀ s ≤ (0 : ℝ), q s ≤ Real.sqrt (-s + 1) := by
  by_contra hall; push Not at hall; obtain ⟨s₁, hs₁0, hs₁⟩ := hall
  let w : ℝ → ℝ := fun x ↦ q x ^ 2 + x
  have hw_d (x : ℝ) : HasDerivAt w (2 * q x * deriv q x + 1) x :=
    (((hasDerivAt_pow 2 (q x)).comp x (hq_diff x).hasDerivAt).add (hasDerivAt_id x)).congr_deriv
      (by ring)
  have hws₁ : 1 < w s₁ := by
    have h1 := pow_lt_pow_left₀ hs₁ (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (by linarith)] at h1; dsimp only [w]; linarith
  have hstep_w : ∀ x ≤ (0 : ℝ), 1 ≤ w x →
      1 ≤ q x ∧ deriv q x < -q x ∧ 2 * q x * deriv q x + 1 < 0 := fun x hx0 hwx ↦ by
    have hq2 : 1 ≤ q x ^ 2 := by dsimp only [w] at hwx; linarith
    have hd2 : q x ^ 2 < deriv q x ^ 2 := by
      have hH := hH_pos x; dsimp only [p2Ham] at hH; dsimp only [w] at hwx; nlinarith
    have hd_lt : deriv q x < -q x := by nlinarith [hd_neg x, hpos x]
    exact ⟨by nlinarith [hpos x], hd_lt, by nlinarith [hpos x]⟩
  have hw_gt : ∀ x ≤ s₁, 1 < w x := by
    by_contra hnb; push Not at hnb; obtain ⟨x_b, hxb_le, hxb⟩ := hnb
    let C : Set ℝ := {x : ℝ | x ≤ s₁ ∧ w x ≤ 1}; have hC_bdd : BddAbove C := ⟨s₁, fun _ hx ↦ hx.1⟩
    set x_s : ℝ := sSup C
    have hxs_mem : x_s ∈ C := (isClosed_Iic.inter (isClosed_le
      ((hq_diff.continuous.pow 2).add continuous_id) continuous_const)).csSup_mem
        ⟨x_b, hxb_le, hxb⟩ hC_bdd
    have hxs_lt : x_s < s₁ := lt_of_le_of_ne hxs_mem.1 fun h ↦ by
      have : w s₁ ≤ 1 := by rw [← h]; exact hxs_mem.2
      linarith
    have hw_anti : StrictAntiOn w (Icc x_s s₁) :=
      strictAntiOn_of_deriv_neg (convex_Icc x_s s₁)
        ((hq_diff.continuous.pow 2).add continuous_id).continuousOn fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hw_d x).deriv]
          have h1 : 1 < w x := by
            by_contra hle; push Not at hle; exact not_lt_of_ge (le_csSup hC_bdd ⟨hx.2.le, hle⟩) hx.1
          exact (hstep_w x (hx.2.le.trans hs₁0) h1.le).2.2
    linarith [hw_anti (left_mem_Icc.mpr hxs_lt.le) (right_mem_Icc.mpr hxs_lt.le) hxs_lt, hxs_mem.2]
  have hf_anti : AntitoneOn (fun x ↦ Real.exp x * q x) (Iic s₁) :=
    antitoneOn_of_deriv_nonpos (convex_Iic s₁)
      (Real.continuous_exp.mul hq_diff.continuous).continuousOn
      (Real.differentiable_exp.mul hq_diff).differentiableOn fun x hx ↦ by
        rw [interior_Iic] at hx
        have hd : HasDerivAt (fun y ↦ Real.exp y * q y) (Real.exp x * (q x + deriv q x)) x :=
          ((Real.hasDerivAt_exp x).mul (hq_diff x).hasDerivAt).congr_deriv (by ring)
        rw [hd.deriv]; exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg x)
          (by linarith [(hstep_w x (hx.le.trans hs₁0) (hw_gt x hx.le).le).2.1])
  set y : ℝ := max 2 (-2 * s₁ + 2); set s₂ : ℝ := s₁ - y
  have hy2 : 2 ≤ y := le_max_left _ _; have hs₂_le : s₂ ≤ s₁ := by dsimp only [s₂]; linarith
  have hqs₂ : 1 + y ≤ q s₂ := by
    have h1 := hf_anti hs₂_le le_rfl hs₂_le; have h2 := (hstep_w s₁ hs₁0 hws₁.le).1
    have hexp : Real.exp y * Real.exp s₂ = Real.exp s₁ := by
      rw [← Real.exp_add]; congr 1; dsimp only [s₂]; ring
    have h3 : Real.exp y * Real.exp s₂ ≤ q s₂ * Real.exp s₂ := by
      rw [hexp]; nlinarith [Real.exp_pos s₁]
    linarith [le_of_mul_le_mul_right h3 (Real.exp_pos s₂), Real.add_one_le_exp y]
  let v : ℝ → ℝ := fun x ↦ q x ^ 2 + 2 * x
  have hv_anti : AntitoneOn v (Iic s₂) :=
    antitoneOn_of_deriv_nonpos (convex_Iic s₂)
      ((hq_diff.continuous.pow 2).add (continuous_const.mul continuous_id)).continuousOn
      ((hq_diff.pow 2).add ((differentiable_const 2).mul differentiable_id)).differentiableOn
      fun x hx ↦ by
        rw [interior_Iic] at hx
        have hd : HasDerivAt v (2 * q x * deriv q x + 2) x :=
          (((hasDerivAt_pow 2 (q x)).comp x (hq_diff x).hasDerivAt).add
            ((hasDerivAt_id x).const_mul 2)).congr_deriv (by ring)
        rw [hd.deriv]; have ⟨hq1, hd_lt, _⟩ := hstep_w x ((hx.le.trans hs₂_le).trans hs₁0)
          (hw_gt x (hx.le.trans hs₂_le)).le
        nlinarith [hpos x]
  have hvs₂ : 0 < v s₂ := by
    have h1 : (1 + y) ^ 2 ≤ q s₂ ^ 2 := by nlinarith
    have h2 : -2 * s₁ + 2 ≤ y := le_max_right _ _; dsimp only [v, s₂]; nlinarith
  have hr_d : ∀ x ≤ s₂, HasDerivAt (fun t ↦ (q t)⁻¹) (-deriv q x / q x ^ 2) x ∧
      (Real.sqrt 2)⁻¹ < -deriv q x / q x ^ 2 := fun x hx ↦ by
    refine ⟨(hq_diff x).hasDerivAt.inv (hpos x).ne', ?_⟩
    have hvx : 0 < v x := hvs₂.trans_le (hv_anti hx le_rfl hx)
    have hH := hH_pos x; dsimp only [p2Ham] at hH; dsimp only [v] at hvx
    have hd2 : q x ^ 4 / 2 < deriv q x ^ 2 := by nlinarith [sq_nonneg (q x)]
    have h1 : q x ^ 2 / Real.sqrt 2 < -deriv q x := by
      have hsq : (q x ^ 2 / Real.sqrt 2) ^ 2 < (-deriv q x) ^ 2 := by
        rw [div_pow, Real.sq_sqrt zero_le_two, neg_sq]; linarith
      nlinarith [hd_neg x, Real.sqrt_pos.mpr zero_lt_two]
    rw [lt_div_iff₀ (sq_pos_of_pos (hpos x))]
    linarith [show (Real.sqrt 2)⁻¹ * q x ^ 2 = q x ^ 2 / Real.sqrt 2 by ring]
  set x_end : ℝ := s₂ - 2 / q s₂
  have hx_end_lt : x_end < s₂ := by
    have : 0 < 2 / q s₂ := div_pos zero_lt_two (hpos s₂); dsimp only [x_end]; linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ (q t)⁻¹)
    (fun t ↦ -deriv q t / q t ^ 2) hx_end_lt
    (hq_diff.continuous.inv₀ fun t ↦ (hpos t).ne').continuousOn fun t ht ↦ (hr_d t ht.2.le).1
  have hsub := ((eq_div_iff (sub_pos.mpr hx_end_lt).ne').mp hslope).symm
  have hprod : (Real.sqrt 2)⁻¹ * (s₂ - x_end) = Real.sqrt 2 / q s₂ := by
    dsimp only [x_end]; rw [sub_sub_cancel]; have hsq2 := Real.mul_self_sqrt zero_le_two
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (hpos s₂).ne']; linarith
  have hlt1 : Real.sqrt 2 / q s₂ < (q s₂)⁻¹ - (q x_end)⁻¹ := by
    rw [hsub, ← hprod]; exact mul_lt_mul_of_pos_right (hr_d c hc.2.le).2 (sub_pos.mpr hx_end_lt)
  have h1 : (q s₂)⁻¹ < Real.sqrt 2 / q s₂ := by
    rw [inv_eq_one_div]; exact div_lt_div_of_pos_right
      (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two) (hpos s₂)
  linarith [inv_pos.mpr (hpos x_end)]

/-! ### 6. Left-tail trapping and asymptotic `q s - Real.sqrt (-s / 2) → 0` -/

private lemma p2_exists_lt_sqrt_neg_div_two {q : ℝ → ℝ}
    (hq_diff : Differentiable ℝ q) (hq'_diff : Differentiable ℝ (deriv q))
    (hode : ∀ x : ℝ, deriv (deriv q) x = x * q x + 2 * q x ^ 3)
    (hpos : ∀ x : ℝ, 0 < q x) (hd_neg : ∀ x : ℝ, deriv q x < 0)
    (hceil : ∀ s ≤ (0 : ℝ), q s ≤ Real.sqrt (-s + 1)) {s₀ : ℝ} (hs₀ : s₀ < 0) :
    ∃ s ≤ s₀, q s < Real.sqrt (-s / 2) := by
  by_contra hall; push Not at hall
  have hd_mono : MonotoneOn (deriv q) (Iic s₀) :=
    monotoneOn_of_deriv_nonneg (convex_Iic s₀) hq'_diff.continuous.continuousOn
      hq'_diff.differentiableOn fun s hs ↦ by
        rw [interior_Iic] at hs; rw [hode s]
        have hsq : -s / 2 ≤ q s ^ 2 := by
          have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hall s hs.le) 2
          rwa [Real.sq_sqrt (by linarith [hs.le])] at h1
        nlinarith [hpos s]
  refine false_of_linear_growth_and_sqrt_upper (f := q) hs₀ (neg_pos.mpr (hd_neg s₀))
    (fun s hs ↦ ?_) (fun s hs ↦ hceil s (hs.trans hs₀.le)) (hpos s₀).le
  rcases hs.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q (deriv q) hlt
      hq_diff.continuous.continuousOn fun y _ ↦ (hq_diff y).hasDerivAt
    have hle := hd_mono hc.2.le le_rfl hc.2.le
    have hdiff := ((eq_div_iff (sub_pos.mpr hlt).ne').mp hslope).symm
    nlinarith [sub_pos.mpr hlt]

private lemma p2_left_tail_trapped {q : ℝ → ℝ}
    (hq_diff : Differentiable ℝ q) (hq'_diff : Differentiable ℝ (deriv q))
    (hode : ∀ x : ℝ, deriv (deriv q) x = x * q x + 2 * q x ^ 3)
    (hpos : ∀ x : ℝ, 0 < q x) (hd_neg : ∀ x : ℝ, deriv q x < 0)
    (hceil : ∀ s ≤ (0 : ℝ), q s ≤ Real.sqrt (-s + 1)) :
    ∃ s₂ < (0 : ℝ), ∀ s ≤ s₂, q s < Real.sqrt (-s / 2) := by
  obtain ⟨s₂, hs₂_le, hs₂⟩ := p2_exists_lt_sqrt_neg_div_two hq_diff hq'_diff hode hpos hd_neg hceil
    (by norm_num : (-1 : ℝ) < 0)
  have hs₂_neg : s₂ < 0 := hs₂_le.trans_lt (by norm_num)
  refine ⟨s₂, hs₂_neg, ?_⟩
  let d : ℝ → ℝ := fun s ↦ q s - Real.sqrt (-s / 2)
  let d' : ℝ → ℝ := fun s ↦ deriv q s + (4 * Real.sqrt (-s / 2))⁻¹
  let d'' : ℝ → ℝ := fun s ↦ deriv (deriv q) s + (16 * (-s / 2) * Real.sqrt (-s / 2))⁻¹
  have hsqrt_d (s : ℝ) (hs : s < 0) :
      HasDerivAt (fun t ↦ Real.sqrt (-t / 2)) (-(4 * Real.sqrt (-s / 2))⁻¹) s := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -t / 2) (-1 / 2) s := (hasDerivAt_neg s).div_const 2
    refine (hlin.sqrt (by linarith)).congr_deriv ?_
    have hsq_ne : Real.sqrt (-s / 2) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp [hsq_ne]; ring
  have hd_d (s : ℝ) (hs : s < 0) : HasDerivAt d (d' s) s :=
    ((hq_diff s).hasDerivAt.sub (hsqrt_d s hs)).congr_deriv (by dsimp only [d']; ring)
  have hd'_d (s : ℝ) (hs : s < 0) : HasDerivAt d' (d'' s) s := by
    have hsq_pos : 0 < Real.sqrt (-s / 2) := Real.sqrt_pos.mpr (by linarith)
    refine ((hq'_diff s).hasDerivAt.add (((hsqrt_d s hs).const_mul 4).inv
      (by positivity))).congr_deriv ?_
    dsimp only [d'']; congr 1
    set r : ℝ := Real.sqrt (-s / 2); have hsq2 : r ^ 2 = -s / 2 := Real.sq_sqrt (by linarith)
    rw [← hsq2]; field_simp [hsq_pos.ne']; ring
  have hd''_pos (s : ℝ) (hs : s < 0) (hds : 0 ≤ d s) : 0 < d'' s := by
    have hsq : -s / 2 ≤ q s ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (sub_nonneg.mp hds) 2
      rwa [Real.sq_sqrt (by linarith)] at h1
    have hq'' : 0 ≤ deriv (deriv q) s := by rw [hode s]; nlinarith [hpos s]
    have hhalf : 0 < -s / 2 := by linarith
    have hsqp : 0 < Real.sqrt (-s / 2) := Real.sqrt_pos.mpr hhalf
    dsimp only [d'']; linarith [show 0 < (16 * (-s / 2) * Real.sqrt (-s / 2))⁻¹ by positivity]
  by_contra hnb; push Not at hnb; obtain ⟨s₁, hs₁_le, hs₁⟩ := hnb
  let D : Set ℝ := {s : ℝ | s ≤ s₂ ∧ 0 ≤ d s}; have hD_bdd : BddAbove D := ⟨s₂, fun _ hs ↦ hs.1⟩
  have hd_cont : Continuous d :=
    hq_diff.continuous.sub (Real.continuous_sqrt.comp (continuous_neg.div_const 2))
  set s_star : ℝ := sSup D
  have hs_star_mem : s_star ∈ D := (isClosed_Iic.inter (isClosed_le continuous_const
    hd_cont)).csSup_mem ⟨s₁, hs₁_le, sub_nonneg.mpr hs₁⟩ hD_bdd
  have hs_star_lt : s_star < s₂ := lt_of_le_of_ne hs_star_mem.1 fun h ↦ by
    have h0 : 0 ≤ d s_star := hs_star_mem.2; rw [h] at h0; exact not_lt_of_ge h0 (sub_neg.mpr hs₂)
  have hs_star_neg : s_star < 0 := hs_star_lt.trans hs₂_neg
  have hd_neg_right : ∀ s ∈ Ioo s_star s₂, d s < 0 := fun s hs ↦ by
    by_contra hge; push Not at hge; exact not_lt_of_ge (le_csSup hD_bdd ⟨hs.2.le, hge⟩) hs.1
  have hds_star : d s_star = 0 := le_antisymm (le_of_tendsto
    ((hd_cont.tendsto s_star).mono_left (nhdsWithin_le_nhds (s := Ioi s_star)))
    (by filter_upwards [Ioo_mem_nhdsGT hs_star_lt] with s hs; exact (hd_neg_right s hs).le))
    hs_star_mem.2
  have hd'_star : d' s_star ≤ 0 :=
    deriv_nonpos_of_neg_right hs_star_lt (hd_d s_star hs_star_neg) hds_star hd_neg_right
  have hd''_cont : ContinuousAt d'' s_star := by
    have h1 : ContinuousAt (deriv (deriv q)) s_star := by
      rw [show deriv (deriv q) = fun x ↦ x * q x + 2 * q x ^ 3 from funext hode]
      have := hq_diff.continuous; fun_prop
    have hhalf : 0 < -s_star / 2 := by linarith
    have hsq_pos : 0 < Real.sqrt (-s_star / 2) := Real.sqrt_pos.mpr hhalf
    exact h1.add (ContinuousAt.inv₀ (by fun_prop) (by positivity))
  obtain ⟨ε, hε, hε_pos⟩ := Metric.eventually_nhds_iff.mp
    (hd''_cont.eventually (Ioi_mem_nhds (hd''_pos s_star hs_star_neg (by rw [hds_star]))))
  have hd_pos_near : ∀ s ∈ Ico (s_star - ε / 2) s_star, 0 < d s := fun s hs ↦ by
    have hd'_mono : StrictMonoOn d' (Icc (s_star - ε / 2) s_star) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun x hx ↦ (hd'_d x (hx.2.trans_lt hs_star_neg)).continuousAt.continuousWithinAt)
        fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hd'_d x (hx.2.trans hs_star_neg)).deriv]
          exact hε_pos (by rw [Real.dist_eq, abs_of_neg (by linarith [hx.2])]; linarith [hx.1])
    have hd_anti : StrictAntiOn d (Icc (s_star - ε / 2) s_star) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun x hx ↦ (hd_d x (hx.2.trans_lt hs_star_neg)).continuousAt.continuousWithinAt)
        fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hd_d x (hx.2.trans hs_star_neg)).deriv]
          exact (hd'_mono ⟨hx.1.le, hx.2.le⟩ (right_mem_Icc.mpr (by linarith)) hx.2).trans_le
            hd'_star
    linarith [hd_anti ⟨hs.1, hs.2.le⟩ (right_mem_Icc.mpr (by linarith)) hs.2]
  have hd_nonneg_left : ∀ s ≤ s_star, 0 ≤ d s := by
    by_contra hnb2; push Not at hnb2; obtain ⟨s_b, hsb_le, hsb⟩ := hnb2
    let E' : Set ℝ := {s : ℝ | s ≤ s_star - ε / 2 ∧ d s ≤ 0}
    have hsb_lt : s_b ≤ s_star - ε / 2 := by
      by_contra hgt; push Not at hgt
      rcases hsb_le.eq_or_lt with rfl | hlt
      · linarith
      · exact not_lt_of_ge hsb.le (hd_pos_near s_b ⟨hgt.le, hlt⟩)
    have hE'_bdd : BddAbove E' := ⟨s_star - ε / 2, fun _ hs ↦ hs.1⟩
    set s₃ : ℝ := sSup E'
    have hs₃_mem : s₃ ∈ E' := (isClosed_Iic.inter (isClosed_le hd_cont continuous_const)).csSup_mem
      ⟨s_b, hsb_lt, hsb.le⟩ hE'_bdd
    have hs₃_lt : s₃ < s_star := hs₃_mem.1.trans_lt (by linarith)
    have hd'_mono : StrictMonoOn d' (Icc s₃ s_star) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun x hx ↦ (hd'_d x (hx.2.trans_lt hs_star_neg)).continuousAt.continuousWithinAt)
        fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hd'_d x (hx.2.trans hs_star_neg)).deriv]
          have hdx : 0 < d x := by
            by_cases h1 : x ≤ s_star - ε / 2
            · by_contra hle; push Not at hle; exact not_lt_of_ge (le_csSup hE'_bdd ⟨h1, hle⟩) hx.1
            · exact hd_pos_near x ⟨le_of_not_ge h1, hx.2⟩
          exact hd''_pos x (hx.2.trans hs_star_neg) hdx.le
    have hd_anti : StrictAntiOn d (Icc s₃ s_star) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (fun x hx ↦ (hd_d x (hx.2.trans_lt hs_star_neg)).continuousAt.continuousWithinAt)
        fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hd_d x (hx.2.trans hs_star_neg)).deriv]
          exact (hd'_mono ⟨hx.1.le, hx.2.le⟩ (right_mem_Icc.mpr hs₃_lt.le) hx.2).trans_le hd'_star
    linarith [hd_anti (left_mem_Icc.mpr hs₃_lt.le) (right_mem_Icc.mpr hs₃_lt.le) hs₃_lt, hs₃_mem.2]
  obtain ⟨s_lt, hslt_le, hslt⟩ := p2_exists_lt_sqrt_neg_div_two hq_diff hq'_diff hode hpos hd_neg
    hceil hs_star_neg
  exact not_lt_of_ge (sub_nonneg.mp (hd_nonneg_left s_lt hslt_le)) hslt

private lemma p2_tendsto_left_tail {q : ℝ → ℝ}
    (hq_diff : Differentiable ℝ q) (hq'_diff : Differentiable ℝ (deriv q))
    (hode : ∀ x : ℝ, deriv (deriv q) x = x * q x + 2 * q x ^ 3)
    (hpos : ∀ x : ℝ, 0 < q x) (hd_neg : ∀ x : ℝ, deriv q x < 0)
    (hceil : ∀ s ≤ (0 : ℝ), q s ≤ Real.sqrt (-s + 1))
    {s₂ : ℝ} (hs₂_neg : s₂ < 0) (htrap : ∀ s ≤ s₂, q s < Real.sqrt (-s / 2)) :
    Tendsto (fun s : ℝ ↦ q s - Real.sqrt (-s / 2)) atBot (nhds 0) := by
  have hd_anti : StrictAntiOn (deriv q) (Iic s₂) :=
    strictAntiOn_of_deriv_neg (convex_Iic s₂) hq'_diff.continuous.continuousOn fun s hs ↦ by
      rw [interior_Iic] at hs; rw [hode s]
      have hsq : q s ^ 2 < -s / 2 := by
        have h1 := pow_lt_pow_left₀ (htrap s hs.le) (hpos s).le two_ne_zero
        rwa [Real.sq_sqrt (by linarith [hs.le])] at h1
      nlinarith [hpos s]
  have hq_anti : StrictAntiOn q (Iic s₂) :=
    strictAntiOn_of_deriv_neg (convex_Iic s₂) hq_diff.continuous.continuousOn fun s _ ↦ hd_neg s
  have hd_bot : Tendsto (deriv q) atBot (nhds 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε; rw [eventually_atBot]
    suffices h : ∃ N ≤ s₂, -ε < deriv q N by
      obtain ⟨N, hN, hNd⟩ := h; refine ⟨N, fun s hs ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_neg (hd_neg s)]
      linarith [hd_anti.antitoneOn (hs.trans hN) hN hs]
    by_contra hall; push Not at hall
    refine false_of_linear_growth_and_sqrt_upper (f := q) hs₂_neg hε (fun s hs ↦ ?_)
      (fun s hs ↦ hceil s (hs.trans hs₂_neg.le)) (hpos s₂).le
    rcases hs.eq_or_lt with rfl | hlt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope q (deriv q) hlt
        hq_diff.continuous.continuousOn fun y _ ↦ (hq_diff y).hasDerivAt
      have hdiff := ((eq_div_iff (sub_pos.mpr hlt).ne').mp hslope).symm
      nlinarith [hall c hc.2.le, sub_pos.mpr hlt]
  have hdd_cont : Continuous fun t : ℝ ↦ -deriv (deriv q) t := by
    rw [show (fun t : ℝ ↦ -deriv (deriv q) t) = fun t ↦ -(t * q t + 2 * q t ^ 3) from
      funext fun t ↦ by rw [hode t]]
    have := hq_diff.continuous; fun_prop
  have hnum_lim : Tendsto (fun s : ℝ ↦ 1 + (-deriv q (s + 1)) / q s₂) atBot (nhds 1) := by
    simpa using tendsto_const_nhds.add
      (((hd_bot.comp (tendsto_atBot_add_const_right atBot 1 tendsto_id)).neg).div_const (q s₂))
  have hden_lim : Tendsto (fun s : ℝ ↦ 2 * Real.sqrt (-s / 2)) atBot atTop :=
    (Real.tendsto_sqrt_atTop.comp
      (tendsto_neg_atBot_atTop.atTop_div_const zero_lt_two)).const_mul_atTop zero_lt_two
  refine squeeze_zero_norm' ?_ (hnum_lim.div_atTop hden_lim)
  filter_upwards [eventually_le_atBot (s₂ - 1)] with s hs
  have hs_le : s ≤ s₂ := by linarith
  have hs1_le : s + 1 ≤ s₂ := by linarith
  have hint_le : q s₂ * (-(s + 1) - 2 * q s ^ 2) ≤ -deriv q (s + 1) := by
    have hmono := intervalIntegral.integral_mono_on (by linarith : s ≤ s + 1)
      (intervalIntegrable_const (μ := volume) (c := q s₂ * (-(s + 1) - 2 * q s ^ 2)))
      (hdd_cont.intervalIntegrable s (s + 1)) fun t ht ↦ by
        have ht_le : t ≤ s₂ := ht.2.trans hs1_le
        have hqt_ge : q s₂ ≤ q t := hq_anti.antitoneOn ht_le le_rfl ht_le
        have hqt_le : q t ≤ q s := hq_anti.antitoneOn hs_le ht_le ht.1
        have hqt2 : q t ^ 2 ≤ q s ^ 2 := by nlinarith [hpos t, hpos s]
        rw [show -deriv (deriv q) t = q t * (-t - 2 * q t ^ 2) by rw [hode t]; ring]
        by_cases hneg : -(s + 1) - 2 * q s ^ 2 ≤ 0
        · have hpos_rhs : 0 < q t * (-t - 2 * q t ^ 2) := by
            have h1 := pow_lt_pow_left₀ (htrap t ht_le) (hpos t).le two_ne_zero
            rw [Real.sq_sqrt (by linarith)] at h1; nlinarith [hpos t]
          nlinarith [hpos s₂]
        · push Not at hneg
          exact mul_le_mul hqt_ge (by linarith [ht.2]) hneg.le (hpos t).le
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul] at hmono
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ -deriv q t) (f' := fun t ↦ -deriv (deriv q) t)
      (fun t _ ↦ (hq'_diff t).hasDerivAt.neg) (hdd_cont.intervalIntegrable s (s + 1))
    linarith [hd_neg s]
  have hsub_sq : (-s / 2) - q s ^ 2 ≤ (1 + (-deriv q (s + 1)) / q s₂) / 2 := by
    linarith [(le_div_iff₀ (hpos s₂)).mpr (by
      linarith : (-(s + 1) - 2 * q s ^ 2) * q s₂ ≤ -deriv q (s + 1))]
  have hfac : (Real.sqrt (-s / 2) - q s) * (Real.sqrt (-s / 2) + q s) = (-s / 2) - q s ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ -s / 2 by linarith); nlinarith
  have hden_pos : 0 < Real.sqrt (-s / 2) := Real.sqrt_pos.mpr (by linarith)
  rw [Real.norm_eq_abs, abs_of_neg (sub_neg.mpr (htrap s hs_le)), neg_sub,
    le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt (-s / 2))]
  nlinarith [hpos s, sub_pos.mpr (htrap s hs_le)]

/-! ### 7. Main theorem -/

/-- **Pure-ODE upgrade of a spectral Painlevé II solution to a two-sided Hastings–McLeod solution**:
any global `C^2` solution of `q''(x) = x q(x) + 2 q(x)^3` with right-tail Airy asymptotic
`q(x) / Ai(x) → 1` and left-tail spectral energy lower bound
`∫_{x > -t} (x + t) q(x)^2 dx ≥ c₀ * t^(3/2) * log t` is globally positive (`0 < q x`), vanishes
as `x → +∞`, and satisfies the Hastings–McLeod left-tail asymptotic `q(x) - √(-x/2) → 0` as
`x → -∞`. -/
theorem isTwoSidedHastingsMcLeodSolution_of_painleve_spectral {q : ℝ → ℝ}
    (hq_diff : Differentiable ℝ q) (hq'_diff : Differentiable ℝ (deriv q))
    (hode : ∀ x : ℝ, deriv (deriv q) x = x * q x + 2 * q x ^ 3)
    (hright : Filter.Tendsto (fun x : ℝ ↦ q x / Real.airyAi x) Filter.atTop (nhds 1))
    (hbound : ∃ c₀ > 0, ∃ T₀ ≥ (2 : ℝ), ∀ t ≥ T₀,
      c₀ * t ^ ((3 : ℝ) / 2) * Real.log t ≤ ∫ x in Set.Ioi (-t), (x + t) * q x ^ 2) :
    IsTwoSidedHastingsMcLeodSolution q := by
  have hq0 := p2_tendsto_atTop hright
  have hpos0 := p2_pos_of_nonneg hq_diff hq'_diff hode hright
  obtain ⟨hd_neg0, hd_lim, hexp⟩ := p2_right_tail_props hq_diff hq'_diff hode hpos0 hq0
  have hint_w := p2_integrableOn_one_add_abs_mul_sq hq_diff hpos0 hexp
  have hint_sq := p2_integrableOn_sq hq_diff hint_w
  have hH_eq := p2Ham_eq_integral hq_diff hq'_diff hode hint_sq
    (p2Ham_tendsto_atTop hpos0 hq0 hd_lim hexp)
  have hH_pos := p2Ham_pos hq_diff hpos0 hint_sq hH_eq
  have hpos := p2_pos_global hq_diff hq'_diff hode hpos0 (hd_neg0 0 le_rfl) hH_pos
    (p2_integrableOn_p2Ham hq_diff hq'_diff hpos0 hexp hint_sq hH_eq 0)
    (integral_sub_mul_sq_eq_integral_p2Ham hq_diff
      (p2_integrableOn_sub_mul_sq hq_diff hint_w) hH_eq) hbound
  have hd_neg := p2_deriv_neg_global hq_diff hq'_diff hode hpos hd_neg0
  have hceil := p2_le_sqrt_neg_add_one hq_diff hpos hd_neg hH_pos
  obtain ⟨s₂, hs₂_neg, htrap⟩ := p2_left_tail_trapped hq_diff hq'_diff hode hpos hd_neg hceil
  exact (isTwoSidedHastingsMcLeodSolution_iff q).mpr ⟨hq_diff, hq'_diff, hode, hpos, hright, hq0,
    p2_tendsto_left_tail hq_diff hq'_diff hode hpos hd_neg hceil hs₂_neg htrap⟩

end ProbabilityTheory
