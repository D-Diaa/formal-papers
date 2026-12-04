module

public import PaperLib.Dynamics.LocalHolomorphicDynamics.AbelFatou

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Analytic.Inverse

/-!
# Leau–Fatou Attracting and Repelling Petals

When a holomorphic germ $f \colon \mathbb{C} \to \mathbb{C}$ has parabolic petal number $\nu \ge 1$
at a fixed point $z_0 \in \mathbb{C}$ with local cofactor $g$ ($g(z_0) = a \ne 0$), sectorial
power-log inversion conjugates $f$ on attracting directions to an asymptotic unit translation on a
right half-plane, pulling back half-plane Abel–Fatou coordinates to disjoint nonempty open
attracting and repelling Leau–Fatou petals $\mathcal{P}_+, \mathcal{P}_- \subseteq \mathbb{C}$
accumulating at $z_0$ with Écalle–Fatou orbit asymptotics $n \nu a (f^{[n]}(z) - z_0)^\nu \to -1$.

## Main declarations

- `Dynamics.HasParabolicPetalNumber.exists_attracting_and_repelling_petals`: full Leau–Fatou petal
  theorem constructing disjoint attracting and repelling petals $\mathcal{P}_+, \mathcal{P}_-$ with
  Abel–Fatou coordinates $\varphi_+, \varphi_-$, an analytic local inverse $f_{\mathrm{inv}}$
  fixing $z_0$, and Écalle–Fatou orbit asymptotics on $\mathcal{P}_+$.
- `Dynamics.HasParabolicPetalNumber.exists_attracting_petal`,
  `Dynamics.HasParabolicPetalNumber.exists_repelling_petal`: convenience projections extracting the
  attracting petal $\mathcal{P}_+$ and the repelling petal $\mathcal{P}_-$.
- `Dynamics.exists_attracting_and_repelling_petals_add_pow_zero`: concrete petal witness for the
  canonical parabolic polynomial $z \mapsto z + z^{\nu + 1}$ ($\nu \ge 1$) at $0 \in \mathbb{C}$.
-/

open Complex Filter Function Metric Set
open scoped Polynomial Real Topology

namespace Dynamics

section LeauFatouPetals

private lemma cexp_neg_div_nat_log_pow {w : ℂ} (hw : w ≠ 0) {ν : ℕ} (hν : 1 ≤ ν) :
    (exp (-(log w / (ν : ℂ)))) ^ ν = w⁻¹ := by
  have hν_ne : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← exp_nat_mul, show (ν : ℂ) * -(log w / (ν : ℂ)) = -log w by field_simp [hν_ne],
    exp_neg, exp_log hw]

private lemma norm_cexp_neg_div_nat_log {w : ℂ} (hw : w ≠ 0) (ν : ℕ) :
    ‖exp (-(log w / (ν : ℂ)))‖ = ‖w‖ ^ (-(1 / (ν : ℝ))) := by
  rw [norm_exp, show (-(log w / (ν : ℂ))).re = -(Real.log ‖w‖ / (ν : ℝ)) by
    simp [div_natCast_re, log_re], Real.rpow_def_of_pos (norm_pos_iff.mpr hw)]
  congr 1; ring

private lemma injOn_petalChart {z₀ u : ℂ} (hu : u ≠ 0) {ν : ℕ} (hν : 1 ≤ ν) :
    InjOn (fun W : ℂ ↦ z₀ + u * exp (-(log W / (ν : ℂ)))) {W : ℂ | 0 < W.re} := by
  intro W₁ hW₁ W₂ hW₂ heq
  simp only [mem_ofPred_eq] at hW₁ hW₂
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hu (add_left_cancel heq))
  have him1 : |W₁.arg| < π / 2 := abs_lt.mpr
    ⟨neg_pi_div_two_lt_arg_iff.mpr (Or.inl hW₁), arg_lt_pi_div_two_iff.mpr (Or.inl hW₁)⟩
  have him2 : |W₂.arg| < π / 2 := abs_lt.mpr
    ⟨neg_pi_div_two_lt_arg_iff.mpr (Or.inl hW₂), arg_lt_pi_div_two_iff.mpr (Or.inl hW₂)⟩
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν
  have hk_im : -(W₁.arg / (ν : ℝ)) = -(W₂.arg / (ν : ℝ)) + (k : ℝ) * (2 * π) := by
    have him := congrArg im hk
    have hrhs : (-(log W₂ / (ν : ℂ)) + (k : ℂ) * (2 * ↑π * I)).im =
        -(W₂.arg / (ν : ℝ)) + (k : ℝ) * (2 * π) := by
      simp [div_natCast_im, log_im, mul_assoc]
    simpa [div_natCast_im, log_im, hrhs] using him
  have hdiff_lt : |-(W₁.arg / (ν : ℝ)) - -(W₂.arg / (ν : ℝ))| < 2 * π := by
    have hsub_eq : -(W₁.arg / (ν : ℝ)) - -(W₂.arg / (ν : ℝ)) =
        (W₂.arg - W₁.arg) / (ν : ℝ) := by ring
    rw [hsub_eq, abs_div, abs_of_pos hν_pos]
    have h2 := (abs_sub _ _).trans_lt ((add_lt_add him2 him1).trans_eq (add_halves π))
    calc |W₂.arg - W₁.arg| / (ν : ℝ) ≤ |W₂.arg - W₁.arg| / 1 :=
          div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one (by exact_mod_cast hν)
      _ < π := by simpa using h2
      _ < 2 * π := by linarith [Real.pi_pos]
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
    have habs_eq : |-(W₁.arg / (ν : ℝ)) - -(W₂.arg / (ν : ℝ))| = |(k : ℝ)| * (2 * π) := by
      rw [show -(W₁.arg / (ν : ℝ)) - -(W₂.arg / (ν : ℝ)) = (k : ℝ) * (2 * π) by linarith,
        abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.two_pi_pos]
  simp only [hk0, Int.cast_zero, zero_mul, add_zero, neg_inj] at hk
  have hν_ne : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog : log W₁ = log W₂ := by
    calc log W₁ = (log W₁ / (ν : ℂ)) * (ν : ℂ) := (div_mul_cancel₀ _ hν_ne).symm
      _ = log W₂ := by rw [hk, div_mul_cancel₀ _ hν_ne]
  rw [← exp_log (show W₁ ≠ 0 from fun h ↦ by simp [h] at hW₁),
    ← exp_log (show W₂ ≠ 0 from fun h ↦ by simp [h] at hW₂), hlog]

private lemma tendsto_div_atTop_one_of_diff {F : ℂ → ℂ} {W : ℂ}
    (hlim : Tendsto (fun k : ℕ ↦ F (F^[k] W) - F^[k] W) atTop (𝓝 (1 : ℂ))) :
    Tendsto (fun n : ℕ ↦ (F^[n] W) / (n : ℂ)) atTop (𝓝 (1 : ℂ)) := by
  have htel : ∀ n : ℕ, ∑ i ∈ Finset.range n, (F (F^[i] W) - F^[i] W) = F^[n] W - W := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, iterate_succ_apply']; ring
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (F^[n] W - W)) atTop (𝓝 (1 : ℂ)) := by
    simpa only [htel] using hlim.cesaro_smul
  have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • W) atTop (𝓝 (0 : ℂ)) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).smul_const W
  have h3 := h1.add h2; rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  rw [← smul_add, sub_add_cancel, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
    div_eq_inv_mul]

private lemma exists_petal_germs {f g : ℂ → ℂ} {z₀ a u : ℂ} {ν : ℕ} (hν : 1 ≤ ν)
    (hf : AnalyticAt ℂ f z₀) (hg : AnalyticAt ℂ g z₀) (hga : g z₀ = a)
    (hfg : (fun z ↦ f z - z) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (ν + 1) * g z)
    (hu_pow : (-(ν : ℂ) * a) * u ^ ν = 1) {U : Set ℂ} (hU : U ∈ 𝓝 z₀) :
    let q : ℂ → ℂ := fun w ↦ 1 + u ^ ν * w ^ ν * g (z₀ + u * w)
    ∃ (r M : ℝ), 0 < r ∧ 0 ≤ M ∧
      ∀ w ∈ ball (0 : ℂ) r,
        z₀ + u * w ∈ U ∧ AnalyticAt ℂ f (z₀ + u * w) ∧
        q w ∈ slitPlane ∧ ‖log (q w)‖ < 1 / (ν : ℝ) ∧
        f (z₀ + u * w) - z₀ = u * w * q w ∧
        (w ≠ 0 → ‖(w ^ ν * q w ^ ν)⁻¹ - (w ^ ν)⁻¹ - 1‖ ≤ M * ‖w‖) := by
  intro q
  have hν_ne : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hzu : AnalyticAt ℂ (fun w ↦ z₀ + u * w) 0 := by fun_prop
  have hq_an : AnalyticAt ℂ q 0 :=
    analyticAt_const.fun_add ((analyticAt_const.fun_mul (analyticAt_id.fun_pow ν)).fun_mul
      (hg.comp_of_eq hzu (by simp)))
  let P : ℂ[X] := (1 + Polynomial.X) ^ ν - 1 - Polynomial.C (ν : ℂ) * Polynomial.X
  obtain ⟨R₁, hR₁⟩ : Polynomial.X ∣ P := by
    simpa using Polynomial.dvd_iff_isRoot.mpr (by simp [P] : P.eval 0 = 0)
  have hR₁0 : R₁.eval 0 = 0 := by
    simpa [P, Polynomial.derivative_pow] using
      (congrArg (fun p : ℂ[X] ↦ p.derivative.eval 0) hR₁).symm
  obtain ⟨R₂, hR₂⟩ : Polynomial.X ∣ R₁ := by simpa using Polynomial.dvd_iff_isRoot.mpr hR₁0
  let c : ℂ → ℂ := fun w ↦ u ^ ν * g (z₀ + u * w)
  have hc_an : AnalyticAt ℂ c 0 := analyticAt_const.fun_mul (hg.comp_of_eq hzu (by simp))
  have hc0 : c 0 = -(ν : ℂ)⁻¹ := by
    dsimp only [c]; rw [mul_zero, add_zero, hga]
    calc u ^ ν * a
        = -(ν : ℂ)⁻¹ * ((-(ν : ℂ) * a) * u ^ ν) := by
            rw [← mul_assoc, ← mul_assoc, neg_mul_neg, inv_mul_cancel₀ hν_ne, one_mul, mul_comm]
      _ = -(ν : ℂ)⁻¹ := by rw [hu_pow, mul_one]
  let B : ℂ → ℂ := dslope c 0
  let D : ℂ → ℂ := fun w ↦ (ν : ℂ) * B w + w ^ (ν - 1) * c w ^ 2 * R₂.eval (w ^ ν * c w)
  have hD_an : AnalyticAt ℂ D 0 :=
    (analyticAt_const.fun_mul (hc_an.dslope 0)).fun_add
      (((analyticAt_id.fun_pow (ν - 1)).fun_mul (hc_an.fun_pow 2)).fun_mul
        ((R₂.differentiable.analyticAt _).comp ((analyticAt_id.fun_pow ν).fun_mul hc_an)))
  have hq_pow_eq : ∀ w : ℂ, q w ^ ν = 1 - w ^ ν + w ^ (ν + 1) * D w := fun w ↦ by
    have hc_eq : c w = -(ν : ℂ)⁻¹ + w * B w := by
      have h := sub_smul_dslope c 0 w; rw [hc0, sub_zero, smul_eq_mul] at h; linear_combination -h
    have hP_eval : (1 + w ^ ν * c w) ^ ν - 1 - (ν : ℂ) * (w ^ ν * c w) =
        (w ^ ν * c w) ^ 2 * R₂.eval (w ^ ν * c w) := by
      have h := congrArg (Polynomial.eval (w ^ ν * c w))
        (hR₁.trans (congrArg (Polynomial.X * ·) hR₂))
      simpa only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, sq,
        mul_assoc] using h
    have h2ν : w ^ (2 * ν) = w ^ (ν + 1) * w ^ (ν - 1) := by rw [← pow_add]; congr 1; omega
    calc q w ^ ν
        = 1 + (ν : ℂ) * (w ^ ν * c w) + (w ^ ν * c w) ^ 2 * R₂.eval (w ^ ν * c w) := by
            rw [show q w = 1 + w ^ ν * c w by dsimp only [q, c]; ring]; linear_combination hP_eval
      _ = 1 + (ν : ℂ) * (w ^ ν * (-(ν : ℂ)⁻¹ + w * B w)) +
            w ^ (2 * ν) * c w ^ 2 * R₂.eval (w ^ ν * c w) := by
          rw [hc_eq, mul_pow, ← pow_mul, mul_comm ν 2]
      _ = 1 - w ^ ν + w ^ (ν + 1) * D w := by
          dsimp only [D]; rw [h2ν, pow_succ w ν]
          have hcancel : (ν : ℂ) * -(ν : ℂ)⁻¹ = -1 := by rw [mul_neg, mul_inv_cancel₀ hν_ne]
          linear_combination (w ^ ν) * hcancel
  have hq0 : q 0 = 1 := by simp [q, zero_pow (show ν ≠ 0 by omega)]
  let K : ℂ → ℂ := fun w ↦ (w ^ (ν - 1) * (1 - w * D w) - D w) * (q w ^ ν)⁻¹
  have hK_an : AnalyticAt ℂ K 0 :=
    (((analyticAt_id.fun_pow (ν - 1)).fun_mul
      (analyticAt_const.fun_sub (analyticAt_id.fun_mul hD_an))).fun_sub hD_an).fun_mul
      ((hq_an.fun_pow ν).inv (by simp [hq0]))
  have hlim_log : Tendsto (fun w : ℂ ↦ ‖log (q w)‖) (𝓝 0) (𝓝 0) := by
    have h := (continuousAt_clog (hq0 ▸ one_mem_slitPlane)).norm.tendsto.comp hq_an.continuousAt
    simpa only [Function.comp_def, hq0, log_one, norm_zero] using h
  have hzu_tend : Tendsto (fun w ↦ z₀ + u * w) (𝓝 0) (𝓝 z₀) :=
    hzu.continuousAt.tendsto.mono_right (by simp)
  have hev_all :=
    (hzu_tend.eventually (Filter.Eventually.and hU (hf.eventually_analyticAt.and hfg))).and
      ((hq_an.continuousAt.eventually (isOpen_slitPlane.mem_nhds (hq0 ▸ one_mem_slitPlane))).and
        (((tendsto_order.mp hlim_log).2 (1 / (ν : ℝ)) (by positivity)).and
          (hK_an.continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one ‖K 0‖)))))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
  refine ⟨r, ‖K 0‖ + 1, hr, by positivity, fun w hw ↦ ?_⟩
  obtain ⟨⟨hwU, hf_w, hfg_w⟩, hslit, hlog, hK_lt⟩ := hball w hw
  have hfg_w' : f (z₀ + u * w) - (z₀ + u * w) =
      (z₀ + u * w - z₀) ^ (ν + 1) * g (z₀ + u * w) := hfg_w
  have hq_ne : q w ≠ 0 := slitPlane_ne_zero hslit
  refine ⟨hwU, hf_w, hslit, hlog, ?_, fun hw_ne ↦ ?_⟩
  · calc f (z₀ + u * w) - z₀ = u * w + (f (z₀ + u * w) - (z₀ + u * w)) := by ring
      _ = u * w + (u * w) ^ (ν + 1) * g (z₀ + u * w) := by rw [hfg_w', add_sub_cancel_left]
      _ = u * w * q w := by dsimp only [q]; rw [pow_succ', mul_pow]; ring
  · have hden_ne : w ^ ν * q w ^ ν ≠ 0 := mul_ne_zero (pow_ne_zero ν hw_ne) (pow_ne_zero ν hq_ne)
    have hident : (w ^ ν * q w ^ ν)⁻¹ - (w ^ ν)⁻¹ - 1 = w * K w := by
      apply mul_left_cancel₀ hden_ne
      have h1 : (w ^ ν * q w ^ ν) * (w ^ ν)⁻¹ = q w ^ ν := by
        rw [mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero ν hw_ne), one_mul]
      have h2 : (w ^ ν * q w ^ ν) * (w * K w) =
          w ^ (ν + 1) * (w ^ (ν - 1) * (1 - w * D w) - D w) := by
        dsimp only [K]
        calc (w ^ ν * q w ^ ν) * (w * ((w ^ (ν - 1) * (1 - w * D w) - D w) * (q w ^ ν)⁻¹))
            = w ^ (ν + 1) * (w ^ (ν - 1) * (1 - w * D w) - D w) *
                (q w ^ ν * (q w ^ ν)⁻¹) := by rw [pow_succ]; ring
          _ = w ^ (ν + 1) * (w ^ (ν - 1) * (1 - w * D w) - D w) := by
                rw [mul_inv_cancel₀ (pow_ne_zero ν hq_ne), mul_one]
      have h3 : 1 - q w ^ ν - w ^ ν * q w ^ ν =
          w ^ (ν + 1) * (w ^ (ν - 1) * (1 - w * D w) - D w) := by
        have h2ν : w ^ ν * w ^ ν = w ^ (ν + 1) * w ^ (ν - 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hq_pow_eq w]
        calc 1 - (1 - w ^ ν + w ^ (ν + 1) * D w) - w ^ ν * (1 - w ^ ν + w ^ (ν + 1) * D w)
            = (w ^ ν * w ^ ν) * (1 - w * D w) - w ^ (ν + 1) * D w := by rw [pow_succ w ν]; ring
          _ = w ^ (ν + 1) * (w ^ (ν - 1) * (1 - w * D w) - D w) := by rw [h2ν]; ring
      calc (w ^ ν * q w ^ ν) * ((w ^ ν * q w ^ ν)⁻¹ - (w ^ ν)⁻¹ - 1)
          = (w ^ ν * q w ^ ν) * (w ^ ν * q w ^ ν)⁻¹ -
              (w ^ ν * q w ^ ν) * (w ^ ν)⁻¹ - w ^ ν * q w ^ ν := by ring
        _ = 1 - q w ^ ν - w ^ ν * q w ^ ν := by rw [mul_inv_cancel₀ hden_ne, h1]
        _ = (w ^ ν * q w ^ ν) * (w * K w) := by rw [h3, h2]
    rw [hident, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hK_lt.le (norm_nonneg w)

private lemma exists_petal_halfPlane_lift {f g : ℂ → ℂ} {z₀ a : ℂ} {ν : ℕ}
    (hf : HasParabolicPetalNumber f z₀ ν) (hg : AnalyticAt ℂ g z₀) (hga : g z₀ = a)
    (hfg : (fun z ↦ f z - z) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (ν + 1) * g z)
    {U : Set ℂ} (hU : U ∈ 𝓝 z₀) {u : ℂ} {wMap ι Wmap F : ℂ → ℂ} {ε : ℝ}
    (hu_def : u = exp (-(log (-(ν : ℂ) * a) / (ν : ℂ))))
    (hw_def : wMap = fun W ↦ exp (-(log W / (ν : ℂ))))
    (hι_def : ι = fun W ↦ z₀ + u * wMap W)
    (hW_def : Wmap = fun z ↦ (-(ν : ℂ) * a * (z - z₀) ^ ν)⁻¹)
    (hF_def : F = fun W ↦ Wmap (f (ι W))) (hε_def : ε = 1 / (ν : ℝ)) :
    ∃ (R₀ M_w : ℝ), 0 < R₀ ∧ 0 ≤ M_w ∧ M_w * R₀ ^ (-ε) < 1 / 2 ∧
      AnalyticOnNhd ℂ ι {W : ℂ | 0 < W.re} ∧
      (∀ W : ℂ, 0 < W.re → (-(ν : ℂ) * a) * (ι W - z₀) ^ ν = W⁻¹) ∧
      (∀ W : ℂ, 0 < W.re → Wmap (ι W) = W) ∧
      (∀ W : ℂ, 0 < W.re → ‖ι W - z₀‖ = ‖u‖ * ‖W‖ ^ (-ε)) ∧
      (∀ W : ℂ, R₀ < W.re → ι W ∈ U ∧ AnalyticAt ℂ f (ι W)) ∧
      DifferentiableOn ℂ F {W : ℂ | R₀ < W.re} ∧
      (∀ W : ℂ, R₀ < W.re → ‖F W - W - 1‖ ≤ M_w * W.re ^ (-ε)) ∧
      ∀ W : ℂ, R₀ < W.re → ι (F W) = f (ι W) := by
  subst hu_def hw_def hι_def hW_def hF_def hε_def
  have hν : 1 ≤ ν := hf.one_le
  have hν_pos : (0 : ℝ) < (ν : ℝ) := by exact_mod_cast hν
  have hν_ne : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_ne : a ≠ 0 := hga ▸ hf.cofactor_ne_zero hg hfg
  have hna_ne : -(ν : ℂ) * a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hν_ne) ha_ne
  let u : ℂ := exp (-(log (-(ν : ℂ) * a) / (ν : ℂ)))
  have hu_ne : u ≠ 0 := exp_ne_zero _
  have hu_pow : (-(ν : ℂ) * a) * u ^ ν = 1 := by
    dsimp only [u]; rw [cexp_neg_div_nat_log_pow hna_ne hν, mul_inv_cancel₀ hna_ne]
  let wMap : ℂ → ℂ := fun W ↦ exp (-(log W / (ν : ℂ)))
  let ι : ℂ → ℂ := fun W ↦ z₀ + u * wMap W
  let Wmap : ℂ → ℂ := fun z ↦ (-(ν : ℂ) * a * (z - z₀) ^ ν)⁻¹
  let F : ℂ → ℂ := fun W ↦ Wmap (f (ι W))
  let ε : ℝ := 1 / (ν : ℝ)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hw_an_pos : AnalyticOnNhd ℂ wMap {W : ℂ | 0 < W.re} := fun W hW ↦
    (((analyticAt_clog (Complex.mem_slitPlane_iff.mpr (Or.inl hW))).fun_div
      analyticAt_const hν_ne).fun_neg).cexp
  have hι_an_pos : AnalyticOnNhd ℂ ι {W : ℂ | 0 < W.re} := fun W hW ↦
    analyticAt_const.fun_add (analyticAt_const.fun_mul (hw_an_pos W hW))
  have hw_pow : ∀ W : ℂ, 0 < W.re → (wMap W) ^ ν = W⁻¹ := fun W hW ↦
    cexp_neg_div_nat_log_pow (fun h ↦ by simp [h] at hW) hν
  have hw_norm : ∀ W : ℂ, 0 < W.re → ‖wMap W‖ = ‖W‖ ^ (-ε) := fun W hW ↦
    norm_cexp_neg_div_nat_log (fun h ↦ by simp [h] at hW) ν
  have hι_pow : ∀ W : ℂ, 0 < W.re → (-(ν : ℂ) * a) * (ι W - z₀) ^ ν = W⁻¹ := fun W hW ↦ by
    dsimp only [ι]; rw [add_sub_cancel_left, mul_pow, ← mul_assoc, hu_pow, one_mul, hw_pow W hW]
  have hWmap_ι : ∀ W : ℂ, 0 < W.re → Wmap (ι W) = W := fun W hW ↦ by
    dsimp only [Wmap]; rw [hι_pow W hW, inv_inv]
  have hι_norm : ∀ W : ℂ, 0 < W.re → ‖ι W - z₀‖ = ‖u‖ * ‖W‖ ^ (-ε) := fun W hW ↦ by
    rw [show ι W - z₀ = u * wMap W from add_sub_cancel_left z₀ _, norm_mul, hw_norm W hW]
  obtain ⟨r_w, M_w, hr_w, hMw_nonneg, hw_ball⟩ :=
    exists_petal_germs hν hf.isTangentToIdentityAt.analyticAt hg hga hfg hu_pow hU
  have ht_r : Tendsto (fun R : ℝ ↦ R ^ (-ε)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hε_pos
  have ht_M : Tendsto (fun R : ℝ ↦ M_w * R ^ (-ε)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht_r.const_mul M_w
  obtain ⟨R₀, hR₀_pos, hR₀_rw, hR₀_ME⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (((tendsto_order.mp ht_r).2 r_w hr_w).and
      ((tendsto_order.mp ht_M).2 (1 / 2) (by norm_num)))).exists
  have hw_mem_ball : ∀ W : ℂ, R₀ < W.re → wMap W ∈ ball (0 : ℂ) r_w := fun W hW ↦ by
    rw [mem_ball, dist_zero_right, hw_norm W (hR₀_pos.trans hW)]
    exact (Real.rpow_le_rpow_of_nonpos hR₀_pos (hW.le.trans (Complex.re_le_norm W))
      (neg_nonpos.mpr hε_pos.le)).trans_lt hR₀_rw
  let q : ℂ → ℂ := fun w ↦ 1 + u ^ ν * w ^ ν * g (z₀ + u * w)
  have hFW_eq_wq : ∀ W : ℂ, R₀ < W.re → F W = (wMap W ^ ν * q (wMap W) ^ ν)⁻¹ := fun W hW ↦ by
    obtain ⟨_, _, _, _, hfz_w, _⟩ := hw_ball (wMap W) (hw_mem_ball W hW)
    dsimp only [F, Wmap, ι]
    rw [hfz_w, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc, hu_pow, one_mul]
  have hF_error : ∀ W : ℂ, R₀ < W.re → ‖F W - W - 1‖ ≤ M_w * W.re ^ (-ε) := fun W hW ↦ by
    have hWp : 0 < W.re := hR₀_pos.trans hW
    obtain ⟨_, _, _, _, _, herr_w⟩ := hw_ball (wMap W) (hw_mem_ball W hW)
    have h1 : ‖(wMap W ^ ν * q (wMap W) ^ ν)⁻¹ - (wMap W ^ ν)⁻¹ - 1‖ ≤ M_w * ‖wMap W‖ :=
      herr_w (exp_ne_zero _)
    rw [← hFW_eq_wq W hW, hw_pow W hWp, inv_inv, hw_norm W hWp] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hWp (Complex.re_le_norm W) (neg_nonpos.mpr hε_pos.le))
      hMw_nonneg)
  have hF_diff : DifferentiableOn ℂ F {W : ℂ | R₀ < W.re} := fun W hW ↦ by
    obtain ⟨_, hf_an_W, hslit_w, _, hfz_w, _⟩ := hw_ball (wMap W) (hw_mem_ball W hW)
    have hf_an_ιW : AnalyticAt ℂ f (ι W) := hf_an_W
    have hfι_an : AnalyticAt ℂ (fun ζ ↦ f (ι ζ)) W :=
      hf_an_ιW.comp (hι_an_pos W (hR₀_pos.trans hW))
    have hfz_ne : f (ι W) - z₀ ≠ 0 := by
      dsimp only [ι]; rw [hfz_w]
      exact mul_ne_zero (mul_ne_zero hu_ne (exp_ne_zero _)) (slitPlane_ne_zero hslit_w)
    exact ((analyticAt_const.fun_mul ((hfι_an.fun_sub analyticAt_const).fun_pow ν)).inv
      (mul_ne_zero hna_ne (pow_ne_zero ν hfz_ne))).differentiableAt.differentiableWithinAt
  have hι_semiconj : ∀ W : ℂ, R₀ < W.re → ι (F W) = f (ι W) := fun W hW ↦ by
    have hW_pos : 0 < W.re := hR₀_pos.trans hW
    have hW_ne : W ≠ 0 := fun h ↦ by simp [h] at hW_pos
    have herr_half : ‖F W - W - 1‖ ≤ 1 / 2 := (hF_error W hW).trans
      ((mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hR₀_pos hW.le (neg_nonpos.mpr hε_pos.le))
        hMw_nonneg).trans hR₀_ME.le)
    have hFW_re : 0 < (F W).re := by
      have h1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans herr_half)).1
      simp only [Complex.sub_re, Complex.one_re] at h1; linarith
    have hFW_ne : F W ≠ 0 := fun h ↦ by simp [h] at hFW_re
    obtain ⟨_, _, hslit, hlog_lt, hfz_w, _⟩ := hw_ball (wMap W) (hw_mem_ball W hW)
    let Q := q (wMap W)
    have hQ_exp : exp (log Q) = Q := exp_log (slitPlane_ne_zero hslit)
    let α : ℂ := -(log W / (ν : ℂ)) + log Q
    let β : ℂ := -(log (F W) / (ν : ℂ))
    have h1α : (ν : ℂ) * α = -log W + (ν : ℂ) * log Q := by dsimp only [α]; field_simp [hν_ne]
    have h2β : (ν : ℂ) * β = -log (F W) := by dsimp only [β]; field_simp [hν_ne]
    have hexp_να : exp ((ν : ℂ) * α) = exp ((ν : ℂ) * β) := by
      rw [h1α, h2β, exp_add, exp_neg, exp_log hW_ne, exp_nat_mul, hQ_exp, exp_neg, exp_log hFW_ne,
        hFW_eq_wq W hW, inv_inv, hw_pow W hW_pos]
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp hexp_να
    have hW_arg : |W.arg| < π / 2 := abs_lt.mpr
      ⟨neg_pi_div_two_lt_arg_iff.mpr (Or.inl hW_pos), arg_lt_pi_div_two_iff.mpr (Or.inl hW_pos)⟩
    have hFW_arg : |(F W).arg| < π / 2 := abs_lt.mpr
      ⟨neg_pi_div_two_lt_arg_iff.mpr (Or.inl hFW_re), arg_lt_pi_div_two_iff.mpr (Or.inl hFW_re)⟩
    have hQ_arg : |(ν : ℝ) * Q.arg| < π := by
      have harg_le : |Q.arg| ≤ ‖log Q‖ := by
        simpa only [log_im] using Complex.abs_im_le_norm (log Q)
      rw [abs_mul, abs_of_pos hν_pos]
      exact ((mul_le_mul_of_nonneg_left harg_le hν_pos.le).trans_lt
        (mul_lt_mul_of_pos_left hlog_lt hν_pos)).trans
          (by rw [mul_one_div_cancel hν_pos.ne']; linarith [Real.two_le_pi])
    have hk0 : k = 0 := by
      have him := congrArg im hk; rw [h1α, h2β] at him
      have him' : -W.arg + (ν : ℝ) * Q.arg = -(F W).arg + (k : ℝ) * (2 * π) := by
        simpa [log_im, mul_assoc] using him
      have htri1 := abs_add_le ((F W).arg - W.arg) ((ν : ℝ) * Q.arg)
      rw [show (F W).arg - W.arg + (ν : ℝ) * Q.arg =
        (-W.arg + (ν : ℝ) * Q.arg) - -(F W).arg by ring] at htri1
      have hdiff_lt : |(-W.arg + (ν : ℝ) * Q.arg) - -(F W).arg| < 2 * π := by
        linarith [abs_sub (F W).arg W.arg]
      by_contra hk_ne
      have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
      have habs_eq : |(-W.arg + (ν : ℝ) * Q.arg) - -(F W).arg| = |(k : ℝ)| * (2 * π) := by
        rw [show (-W.arg + (ν : ℝ) * Q.arg) - -(F W).arg =
          (k : ℝ) * (2 * π) by linarith, abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.two_pi_pos]
    simp only [hk0, Int.cast_zero, zero_mul, add_zero] at hk
    have hexp_eq : wMap (F W) = wMap W * Q := by
      change exp β = exp (-(log W / (ν : ℂ))) * Q
      rw [← mul_left_cancel₀ hν_ne hk]; dsimp only [α]; rw [exp_add, hQ_exp]
    calc ι (F W) = z₀ + u * wMap W * Q := by dsimp only [ι]; rw [hexp_eq, mul_assoc]
      _ = f (ι W) := by dsimp only [ι, Q]; rw [← hfz_w, add_sub_cancel]
  exact ⟨R₀, M_w, hR₀_pos, hMw_nonneg, hR₀_ME, hι_an_pos, hι_pow, hWmap_ι, hι_norm,
    fun W hW ↦ ⟨(hw_ball (wMap W) (hw_mem_ball W hW)).1,
      (hw_ball (wMap W) (hw_mem_ball W hW)).2.1⟩,
    hF_diff, hF_error, hι_semiconj⟩

private theorem exists_attracting_petal_subset {f g : ℂ → ℂ} {z₀ a : ℂ} {ν : ℕ}
    (hf : HasParabolicPetalNumber f z₀ ν) (hg : AnalyticAt ℂ g z₀) (hga : g z₀ = a)
    (hfg : (fun z ↦ f z - z) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (ν + 1) * g z)
    {U : Set ℂ} (hU : U ∈ 𝓝 z₀) :
    ∃ (P : Set ℂ) (φ : ℂ → ℂ), P.Nonempty ∧ P ⊆ U ∧
      (∀ z ∈ P, 0 < (-(ν : ℂ) * a * (z - z₀) ^ ν).re) ∧
      AnalyticOnNhd ℂ f P ∧ z₀ ∉ P ∧ z₀ ∈ frontier P ∧
      P ⊆ attractingBasin f z₀ ∧ IsAbelFatouCoordOn f φ P ∧
      (∀ z ∈ P, ∀ n : ℕ, 1 ≤ n → f^[n] z ≠ z) ∧
      ∀ z ∈ P, Tendsto (fun n : ℕ ↦ (n : ℂ) * (ν : ℂ) * a * (f^[n] z - z₀) ^ ν)
        atTop (𝓝 (-1)) := by
  have hν : 1 ≤ ν := hf.one_le
  let u : ℂ := exp (-(log (-(ν : ℂ) * a) / (ν : ℂ)))
  have hu_ne : u ≠ 0 := exp_ne_zero _
  let wMap : ℂ → ℂ := fun W ↦ exp (-(log W / (ν : ℂ)))
  let ι : ℂ → ℂ := fun W ↦ z₀ + u * wMap W
  let Wmap : ℂ → ℂ := fun z ↦ (-(ν : ℂ) * a * (z - z₀) ^ ν)⁻¹
  let F : ℂ → ℂ := fun W ↦ Wmap (f (ι W))
  let ε : ℝ := 1 / (ν : ℝ)
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨R₀, M_w, hR₀_pos, hMw_nonneg, hR₀_ME, hι_an_pos, hι_pow, hWmap_ι, hι_norm,
    hι_U_an, hF_diff, hF_error, hι_semiconj⟩ :=
    exists_petal_halfPlane_lift hf hg hga hfg hU (u := u) (wMap := wMap) (ι := ι) (Wmap := Wmap)
      (F := F) (ε := ε) rfl rfl rfl rfl rfl rfl
  obtain ⟨R, Φ, hR_gt_R₀, hΦ_coord, _, _⟩ :=
    exists_isAbelFatouCoordOn_halfPlane hR₀_pos hMw_nonneg hε_pos hF_diff hF_error
  have hR_pos : 0 < R := hR₀_pos.trans hR_gt_R₀
  let HR : Set ℂ := {W : ℂ | R < W.re}
  have hHR_R₀ : HR ⊆ {W : ℂ | R₀ < W.re} := fun _ hW ↦ hR_gt_R₀.trans hW
  have hHR_pos : HR ⊆ {W : ℂ | 0 < W.re} := fun _ hW ↦ hR_pos.trans hW
  let P : Set ℂ := ι '' HR
  let φ : ℂ → ℂ := Φ ∘ Wmap
  have hP_ne : P.Nonempty := ⟨ι ((R + 1 : ℝ) : ℂ), (R + 1 : ℝ), by simp [HR], rfl⟩
  have hP_sector : ∀ z ∈ P, 0 < (-(ν : ℂ) * a * (z - z₀) ^ ν).re := by
    rintro _ ⟨W, hW, rfl⟩; have hWp := hHR_pos hW
    rw [hι_pow W hWp, Complex.inv_re]
    exact div_pos hWp (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hWp)
  have hP_open : IsOpen P := by
    rcases (hι_an_pos.mono hHR_pos).is_constant_or_isOpen
      (convex_halfSpace_re_gt R).isPreconnected with ⟨w₀, hw₀⟩ | hopen
    · exfalso
      let W₁ : ℂ := ((R + 1 : ℝ) : ℂ)
      let W₂ : ℂ := ((R + 2 : ℝ) : ℂ)
      have hinj := injOn_petalChart hu_ne hν (hHR_pos (by simp [HR, W₁]))
        (hHR_pos (by simp [HR, W₂]))
        ((hw₀ W₁ (by simp [HR, W₁])).trans (hw₀ W₂ (by simp [HR, W₂])).symm)
      have hre_eq := congrArg re hinj; simp [W₁, W₂] at hre_eq
    · exact hopen HR Subset.rfl hΦ_coord.isOpen
  have hz₀_notMem : z₀ ∉ P := by
    rintro ⟨W, _, hEq⟩
    have hsub : ι W - z₀ = 0 := sub_eq_zero.mpr hEq
    rw [show ι W - z₀ = u * wMap W from add_sub_cancel_left z₀ _] at hsub
    exact mul_ne_zero hu_ne (exp_ne_zero _) hsub
  have hz₀_frontier : z₀ ∈ frontier P := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨mem_closure_iff_seq_limit.mpr ?_, subset_closure hz₀_notMem⟩
    let wseq : ℕ → ℂ := fun n ↦ ((R + 1 + (n : ℝ) : ℝ) : ℂ)
    refine ⟨fun n ↦ ι (wseq n), fun n ↦ ⟨wseq n, ?_, rfl⟩, ?_⟩
    · simp only [HR, wseq, mem_ofPred_eq, ofReal_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hrpow : Tendsto (fun n : ℕ ↦ (R + 1 + (n : ℝ)) ^ (-ε)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hε_pos).comp
          (tendsto_atTop_add_const_left atTop (R + 1) tendsto_natCast_atTop_atTop)
      have hlim0 : Tendsto (fun n : ℕ ↦ ‖u‖ * (R + 1 + (n : ℝ)) ^ (-ε)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hrpow.const_mul ‖u‖
      refine hlim0.congr fun n ↦ ?_
      have hpos : 0 < R + 1 + (n : ℝ) := by positivity
      rw [hι_norm (wseq n) (by simpa [wseq] using hpos)]
      simp only [wseq, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have hmaps_P : MapsTo f P P := by
    rintro _ ⟨W, hW, rfl⟩; exact ⟨F W, hΦ_coord.mapsTo hW, hι_semiconj W (hHR_R₀ hW)⟩
  have hiter_semi : ∀ (n : ℕ), ∀ W ∈ HR, f^[n] (ι W) = ι (F^[n] W) := fun n ↦ by
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro W hW; rw [iterate_succ_apply', iterate_succ_apply', ih W hW,
        ← hι_semiconj (F^[n] W) (hHR_R₀ (hΦ_coord.mapsTo.iterate n hW))]
  have hWmap_an_P : AnalyticOnNhd ℂ Wmap P := fun z hz ↦
    (analyticAt_const.fun_mul ((analyticAt_id.fun_sub analyticAt_const).fun_pow ν)).inv
      fun h0 ↦ by
        have h0' : -(ν : ℂ) * a * (z - z₀) ^ ν = 0 := h0
        have hp := hP_sector z hz; rw [h0', zero_re] at hp; exact lt_irrefl 0 hp
  have hφ_coord : IsAbelFatouCoordOn f φ P := by
    rw [isAbelFatouCoordOn_iff]
    refine ⟨hP_open, fun z hz ↦ (hΦ_coord.analyticOnNhd _ ?_).comp (hWmap_an_P z hz),
      ?_, hmaps_P, ?_⟩
    · rcases hz with ⟨W, hW, rfl⟩; rwa [hWmap_ι W (hHR_pos hW)]
    · rintro _ ⟨W₁, hW₁, rfl⟩ _ ⟨W₂, hW₂, rfl⟩ heq
      dsimp only [φ, Function.comp_apply] at heq
      rw [hWmap_ι W₁ (hHR_pos hW₁), hWmap_ι W₂ (hHR_pos hW₂)] at heq
      rw [hΦ_coord.injOn hW₁ hW₂ heq]
    · rintro _ ⟨W, hW, rfl⟩; dsimp only [φ, Function.comp_apply]
      rw [← hι_semiconj W (hHR_R₀ hW), hWmap_ι (F W) (hHR_pos (hΦ_coord.mapsTo hW)),
        hWmap_ι W (hHR_pos hW), hΦ_coord.map_apply hW]
  have hF_re_top : ∀ W ∈ HR, Tendsto (fun n : ℕ ↦ (F^[n] W).re) atTop atTop := fun W hW ↦ by
    have hstep_re : ∀ ζ ∈ HR, ζ.re + 1 / 2 ≤ (F ζ).re := fun ζ hζ ↦ by
      have hζ_R₀ : R₀ < ζ.re := hHR_R₀ hζ
      have herr : ‖F ζ - ζ - 1‖ ≤ 1 / 2 := (hF_error ζ hζ_R₀).trans
        ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hR₀_pos hζ_R₀.le (neg_nonpos.mpr hε_pos.le))
          hMw_nonneg).trans hR₀_ME.le)
      have habs := (abs_le.mp ((Complex.abs_re_le_norm _).trans herr)).1
      simp only [Complex.sub_re, Complex.one_re] at habs; linarith
    have hind : ∀ n : ℕ, W.re + (n : ℝ) / 2 ≤ (F^[n] W).re := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iterate_succ_apply', Nat.cast_add, Nat.cast_one]
        linarith [ih, hstep_re (F^[n] W) (hΦ_coord.mapsTo.iterate n hW)]
    exact tendsto_atTop_mono hind (tendsto_atTop_add_const_left atTop W.re
      (Tendsto.atTop_div_const zero_lt_two tendsto_natCast_atTop_atTop))
  have hP_basin : P ⊆ attractingBasin f z₀ := by
    rintro _ ⟨W, hW, rfl⟩
    rw [mem_attractingBasin_iff, tendsto_iff_norm_sub_tendsto_zero]
    have hrpow : Tendsto (fun n : ℕ ↦ ‖F^[n] W‖ ^ (-ε)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hε_pos).comp
        (tendsto_atTop_mono (fun n ↦ Complex.re_le_norm (F^[n] W)) (hF_re_top W hW))
    have hlim0 : Tendsto (fun n : ℕ ↦ ‖u‖ * ‖F^[n] W‖ ^ (-ε)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hrpow.const_mul ‖u‖
    exact hlim0.congr fun n ↦ by
      rw [hiter_semi n W hW, hι_norm (F^[n] W) (hHR_pos (hΦ_coord.mapsTo.iterate n hW))]
  have hasymp : ∀ z ∈ P, Tendsto
      (fun n : ℕ ↦ (n : ℂ) * (ν : ℂ) * a * (f^[n] z - z₀) ^ ν) atTop (𝓝 (-1)) := by
    rintro _ ⟨W, hW, rfl⟩
    have herr_zero : Tendsto (fun k : ℕ ↦ F (F^[k] W) - F^[k] W - 1) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hrpow : Tendsto (fun k : ℕ ↦ ((F^[k] W).re) ^ (-ε)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hε_pos).comp (hF_re_top W hW)
      have hlim0 : Tendsto (fun k : ℕ ↦ M_w * ((F^[k] W).re) ^ (-ε)) atTop (𝓝 0) := by
        simpa only [mul_zero] using hrpow.const_mul M_w
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ hF_error (F^[k] W) (hHR_R₀ (hΦ_coord.mapsTo.iterate k hW))) hlim0
    have hdiff_lim : Tendsto (fun k : ℕ ↦ F (F^[k] W) - F^[k] W) atTop (𝓝 (1 : ℂ)) := by
      simpa only [sub_add_cancel, zero_add] using herr_zero.add_const (1 : ℂ)
    have hinv_ces : Tendsto (fun n : ℕ ↦ -(F^[n] W / (n : ℂ))⁻¹) atTop (𝓝 (-1)) := by
      simpa only [inv_one] using ((tendsto_div_atTop_one_of_diff hdiff_lim).inv₀ one_ne_zero).neg
    refine hinv_ces.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hpow_Fn : (-(ν : ℂ) * a) * (f^[n] (ι W) - z₀) ^ ν = (F^[n] W)⁻¹ := by
      rw [hiter_semi n W hW]; exact hι_pow (F^[n] W) (hHR_pos (hΦ_coord.mapsTo.iterate n hW))
    calc -(F^[n] W / (n : ℂ))⁻¹
        = -(n : ℂ) * ((-(ν : ℂ) * a) * (f^[n] (ι W) - z₀) ^ ν) := by
            rw [inv_div, div_eq_mul_inv, neg_mul, hpow_Fn]
      _ = (n : ℂ) * (ν : ℂ) * a * (f^[n] (ι W) - z₀) ^ ν := by ring
  exact ⟨P, φ, hP_ne, fun _ ⟨W, hW, hEq⟩ ↦ hEq ▸ (hι_U_an W (hHR_R₀ hW)).1, hP_sector,
    fun _ ⟨W, hW, hEq⟩ ↦ hEq ▸ (hι_U_an W (hHR_R₀ hW)).2, hz₀_notMem, hz₀_frontier,
    hP_basin, hφ_coord, fun z hz n hn ↦ hφ_coord.iterate_ne_self hn hz, hasymp⟩

/-- **Leau–Fatou attracting and repelling petals**: if $f \colon \mathbb{C} \to \mathbb{C}$ has
parabolic petal number $\nu \ge 1$ at $z_0 \in \mathbb{C}$ with local cofactor $g$
($g(z_0) = a \ne 0$), then there exist disjoint nonempty open attracting and repelling petals
$\mathcal{P}_+, \mathcal{P}_- \subseteq \mathbb{C}$, an analytic local inverse $f_{\mathrm{inv}}$
at $z_0$, and Abel–Fatou coordinates $\varphi_+$ for $f$ on $\mathcal{P}_+$ and $\varphi_-$ for
$f_{\mathrm{inv}}$ on $\mathcal{P}_-$ satisfying all topological, dynamical, and asymptotic
properties of the Leau–Fatou flower theorem. -/
public theorem HasParabolicPetalNumber.exists_attracting_and_repelling_petals {f g : ℂ → ℂ}
    {z₀ a : ℂ} {ν : ℕ} (hf : HasParabolicPetalNumber f z₀ ν) (hg : AnalyticAt ℂ g z₀)
    (hga : g z₀ = a)
    (hfg : (fun z ↦ f z - z) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (ν + 1) * g z) :
    ∃ (P_pos P_neg : Set ℂ) (φ_pos f_inv φ_neg : ℂ → ℂ),
      P_pos.Nonempty ∧ AnalyticOnNhd ℂ f P_pos ∧ z₀ ∉ P_pos ∧
      z₀ ∈ frontier P_pos ∧ P_pos ⊆ attractingBasin f z₀ ∧
      IsAbelFatouCoordOn f φ_pos P_pos ∧
      (∀ z ∈ P_pos, ∀ n : ℕ, 1 ≤ n → f^[n] z ≠ z) ∧
      (∀ z ∈ P_pos, Tendsto
        (fun n : ℕ ↦ (n : ℂ) * (ν : ℂ) * a * (f^[n] z - z₀) ^ ν) atTop (𝓝 (-1))) ∧
      P_neg.Nonempty ∧ AnalyticAt ℂ f_inv z₀ ∧ f_inv z₀ = z₀ ∧
      (∀ z ∈ P_neg, f (f_inv z) = z) ∧ z₀ ∉ P_neg ∧ z₀ ∈ frontier P_neg ∧
      Disjoint P_pos P_neg ∧ AnalyticOnNhd ℂ f P_neg ∧ InjOn f P_neg ∧
      P_neg ⊆ f '' P_neg ∧ IsAbelFatouCoordOn f_inv φ_neg P_neg ∧
      ∀ z ∈ P_neg, Tendsto (fun n : ℕ ↦ f_inv^[n] z) atTop (𝓝 z₀) := by
  obtain ⟨P_pos, φ_pos, hPpos_ne, _, hPpos_sec, hf_an_Ppos, hz₀_notPpos, hz₀_frPpos,
    hPpos_bas, hφpos, hPpos_noper, hPpos_asymp⟩ :=
    exists_attracting_petal_subset hf hg hga hfg univ_mem
  have htan := hf.isTangentToIdentityAt
  have hfderiv : fderiv ℂ f z₀ = (ContinuousLinearEquiv.refl ℂ ℂ : ℂ →L[ℂ] ℂ) := by
    ext; simp [htan.deriv_eq_one, htan.differentiableAt.hasDerivAt.hasFDerivAt.fderiv]
  obtain ⟨Θ, hΘ_coe, hz₀_src, _, hf_an_src, hΘsymm_an⟩ :=
    htan.analyticAt.exists_openPartialHomeomorph hfderiv univ_mem
  let f_inv : ℂ → ℂ := Θ.symm
  have hz₀_tgt : z₀ ∈ Θ.target := by
    have hm := Θ.map_source hz₀_src; rwa [hΘ_coe, htan.isFixedPt.eq] at hm
  have hfinv_z₀ : f_inv z₀ = z₀ := by
    have hl := Θ.left_inv hz₀_src; rwa [hΘ_coe, htan.isFixedPt.eq] at hl
  have hfinv_an : AnalyticAt ℂ f_inv z₀ := hΘsymm_an z₀ hz₀_tgt
  have hleft_inv : (fun z ↦ f_inv (f z)) =ᶠ[𝓝 z₀] id := by
    filter_upwards [Θ.open_source.mem_nhds hz₀_src] with z hz
    dsimp only [f_inv, id_eq]; rw [← hΘ_coe]; exact Θ.left_inv hz
  obtain ⟨hfinv_petal, g_inv, hginv_an, hginv_val, hfinv_fg⟩ :=
    hf.of_left_inv_eventuallyEq hg hga hfg hfinv_an hfinv_z₀ hleft_inv
  obtain ⟨P_neg, φ_neg, hPneg_ne, hPneg_sub, hPneg_sec, _, hz₀_notPneg, hz₀_frPneg,
    hPneg_bas, hφneg, _, _⟩ := exists_attracting_petal_subset hfinv_petal hginv_an hginv_val
    hfinv_fg ((Θ.open_source.inter Θ.open_target).mem_nhds ⟨hz₀_src, hz₀_tgt⟩)
  have hdisj : Disjoint P_pos P_neg := Set.disjoint_left.mpr fun z hz_pos hz_neg ↦ by
    have h2 := hPneg_sec z hz_neg
    have hneg : -(ν : ℂ) * (-a) * (z - z₀) ^ ν = -(-(ν : ℂ) * a * (z - z₀) ^ ν) := by ring
    rw [hneg, neg_re] at h2; linarith [hPpos_sec z hz_pos]
  have hright_on_Pneg : ∀ z ∈ P_neg, f (f_inv z) = z := fun z hz ↦ by
    rw [← hΘ_coe]; exact Θ.right_inv (hPneg_sub hz).2
  have hf_inj_Pneg : InjOn f P_neg := fun _ hz₁ _ hz₂ heq ↦
    Θ.injOn (hPneg_sub hz₁).1 (hPneg_sub hz₂).1 (hΘ_coe.symm ▸ heq)
  exact ⟨P_pos, P_neg, φ_pos, f_inv, φ_neg, hPpos_ne, hf_an_Ppos, hz₀_notPpos, hz₀_frPpos,
    hPpos_bas, hφpos, hPpos_noper, hPpos_asymp, hPneg_ne, hfinv_an, hfinv_z₀,
    hright_on_Pneg, hz₀_notPneg, hz₀_frPneg, hdisj,
    fun z hz ↦ hf_an_src z (hPneg_sub hz).1, hf_inj_Pneg,
    fun z hz ↦ ⟨f_inv z, hφneg.mapsTo hz, hright_on_Pneg z hz⟩,
    hφneg, fun z hz ↦ mem_attractingBasin_iff.mp (hPneg_bas hz)⟩

/-- **Leau–Fatou attracting petal**: convenience projection extracting the attracting petal
$\mathcal{P}_+$ and its Abel–Fatou coordinate $\varphi_+$. -/
public theorem HasParabolicPetalNumber.exists_attracting_petal {f g : ℂ → ℂ} {z₀ a : ℂ}
    {ν : ℕ} (hf : HasParabolicPetalNumber f z₀ ν) (hg : AnalyticAt ℂ g z₀)
    (hga : g z₀ = a)
    (hfg : (fun z ↦ f z - z) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (ν + 1) * g z) :
    ∃ (P_pos : Set ℂ) (φ_pos : ℂ → ℂ),
      P_pos.Nonempty ∧ AnalyticOnNhd ℂ f P_pos ∧ z₀ ∉ P_pos ∧
      z₀ ∈ frontier P_pos ∧ P_pos ⊆ attractingBasin f z₀ ∧
      IsAbelFatouCoordOn f φ_pos P_pos ∧
      (∀ z ∈ P_pos, ∀ n : ℕ, 1 ≤ n → f^[n] z ≠ z) ∧
      ∀ z ∈ P_pos, Tendsto
        (fun n : ℕ ↦ (n : ℂ) * (ν : ℂ) * a * (f^[n] z - z₀) ^ ν) atTop (𝓝 (-1)) := by
  obtain ⟨P_pos, _, φ_pos, _, _, h1, h2, h3, h4, h5, h6, h7, h8, _⟩ :=
    hf.exists_attracting_and_repelling_petals hg hga hfg
  exact ⟨P_pos, φ_pos, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- **Leau–Fatou repelling petal**: convenience projection extracting the repelling petal
$\mathcal{P}_-$, the local analytic inverse $f_{\mathrm{inv}}$, and its Abel–Fatou coordinate
$\varphi_-$. -/
public theorem HasParabolicPetalNumber.exists_repelling_petal {f g : ℂ → ℂ} {z₀ a : ℂ}
    {ν : ℕ} (hf : HasParabolicPetalNumber f z₀ ν) (hg : AnalyticAt ℂ g z₀)
    (hga : g z₀ = a)
    (hfg : (fun z ↦ f z - z) =ᶠ[𝓝 z₀] fun z ↦ (z - z₀) ^ (ν + 1) * g z) :
    ∃ (P_neg : Set ℂ) (f_inv φ_neg : ℂ → ℂ),
      P_neg.Nonempty ∧ AnalyticAt ℂ f_inv z₀ ∧ f_inv z₀ = z₀ ∧
      (∀ z ∈ P_neg, f (f_inv z) = z) ∧ z₀ ∉ P_neg ∧ z₀ ∈ frontier P_neg ∧
      AnalyticOnNhd ℂ f P_neg ∧ InjOn f P_neg ∧ P_neg ⊆ f '' P_neg ∧
      IsAbelFatouCoordOn f_inv φ_neg P_neg ∧
      ∀ z ∈ P_neg, Tendsto (fun n : ℕ ↦ f_inv^[n] z) atTop (𝓝 z₀) := by
  obtain ⟨_, P_neg, _, f_inv, φ_neg, _, _, _, _, _, _, _, _, h9, h10, h11, h12, h13, h14, _,
    h16, h17, h18, h19, h20⟩ := hf.exists_attracting_and_repelling_petals hg hga hfg
  exact ⟨P_neg, f_inv, φ_neg, h9, h10, h11, h12, h13, h14, h16, h17, h18, h19, h20⟩

/-- Concrete Leau–Fatou petal witness at $0 \in \mathbb{C}$: for every integer $\nu \ge 1$, the
polynomial map $z \mapsto z + z^{\nu + 1}$ admits disjoint nonempty open attracting and repelling
petals $\mathcal{P}_+, \mathcal{P}_- \subseteq \mathbb{C}$ with $0 \in \partial \mathcal{P}_+ \cap
\partial \mathcal{P}_-$, Abel–Fatou coordinates $\varphi_+, \varphi_-$, an analytic local inverse
$f_{\mathrm{inv}}$ fixing $0$, and Écalle–Fatou orbit asymptotics at $0$. -/
public theorem exists_attracting_and_repelling_petals_add_pow_zero {ν : ℕ} (hν : 1 ≤ ν) :
    ∃ (P_pos P_neg : Set ℂ) (φ_pos f_inv φ_neg : ℂ → ℂ),
      P_pos.Nonempty ∧ (0 : ℂ) ∉ P_pos ∧ (0 : ℂ) ∈ frontier P_pos ∧
      P_pos ⊆ attractingBasin (fun z : ℂ ↦ z + z ^ (ν + 1)) 0 ∧
      IsAbelFatouCoordOn (fun z : ℂ ↦ z + z ^ (ν + 1)) φ_pos P_pos ∧
      (∀ z ∈ P_pos, ∀ n : ℕ, 1 ≤ n → (fun w : ℂ ↦ w + w ^ (ν + 1))^[n] z ≠ z) ∧
      (∀ z ∈ P_pos, Tendsto
        (fun n : ℕ ↦ (n : ℂ) * (ν : ℂ) * ((fun w : ℂ ↦ w + w ^ (ν + 1))^[n] z) ^ ν)
        atTop (𝓝 (-1))) ∧
      P_neg.Nonempty ∧ AnalyticAt ℂ f_inv 0 ∧ f_inv 0 = 0 ∧
      (∀ z ∈ P_neg, f_inv z + f_inv z ^ (ν + 1) = z) ∧
      (0 : ℂ) ∉ P_neg ∧ (0 : ℂ) ∈ frontier P_neg ∧ Disjoint P_pos P_neg ∧
      InjOn (fun z : ℂ ↦ z + z ^ (ν + 1)) P_neg ∧
      P_neg ⊆ (fun z : ℂ ↦ z + z ^ (ν + 1)) '' P_neg ∧
      IsAbelFatouCoordOn f_inv φ_neg P_neg ∧
      ∀ z ∈ P_neg, Tendsto (fun n : ℕ ↦ f_inv^[n] z) atTop (𝓝 0) := by
  obtain ⟨P_pos, P_neg, φ_pos, f_inv, φ_neg, h1, _, h3, h4, h5, h6, h7, h8,
    h9, h10, h11, h12, h13, h14, h15, _, h17, h18, h19, h20⟩ :=
    (hasParabolicPetalNumber_add_pow_zero hν).exists_attracting_and_repelling_petals
      (g := fun _ ↦ 1) analyticAt_const rfl (Eventually.of_forall fun _ ↦ by simp)
  exact ⟨P_pos, P_neg, φ_pos, f_inv, φ_neg, h1, h3, h4, h5, h6, h7,
    fun z hz ↦ by simpa using h8 z hz, h9, h10, h11, h12, h13, h14, h15, h17, h18, h19, h20⟩

end LeauFatouPetals

end Dynamics
