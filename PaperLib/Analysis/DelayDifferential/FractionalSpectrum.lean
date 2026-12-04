module

public import PaperLib.Analysis.DelayDifferential.FractionalHopf

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Right-Half-Plane Spectral Classification for Single-Delay Caputo Quasipolynomials

Complete spectral classification in the closed right half-plane $\mathrm{Re}(z) \ge 0$ for the
scalar Caputo fractional delay characteristic quasipolynomial
$$P_{\alpha, a, b, \tau}(z) = z^\alpha - a - b e^{-z \tau}$$
of order $\alpha \in (0, 1]$ with real coefficients $a, b \in \mathbb{R}$ and delay $\tau \ge 0$.

## Main declarations

* `FractionalDelayDifferential.re_cpow_nonneg_of_re_nonneg`,
  `FractionalDelayDifferential.norm_le_of_singleDelayCharPoly_eq_zero`:
  $\mathrm{Re}(z^\alpha) \ge 0$ and root norm bound $\|z\| \le (|a| + |b|)^{1/\alpha}$ on
  $\mathrm{Re}(z) \ge 0$.
* `FractionalDelayDifferential.singleDelayCharPoly_eq_zero_at_zero_of_eq`,
  `FractionalDelayDifferential.singleDelayCharPoly_abs_lt_lower_bound`,
  `FractionalDelayDifferential.forall_re_nonneg_singleDelayCharPoly_ne_zero_of_abs_lt`,
  `FractionalDelayDifferential.forall_re_nonneg_singleDelayCharPoly_ne_zero_of_eq_left`,
  `FractionalDelayDifferential.exists_pos_real_singleDelayCharPoly_eq_zero_of_gt`:
  zero root at $b = -a$, uniform sector lower bound and delay-independent stability for
  $a \le b < -a$ ($a < 0$), and positive real roots for $b > -a$.
* `FractionalDelayDifferential.forall_re_nonneg_singleDelayCharPoly_ne_zero_of_lt`,
  `FractionalDelayDifferential.exists_re_pos_singleDelayCharPoly_eq_zero_of_gt`:
  delay-dependent stability on $0 \le \tau < \tau_*$ and open right-half-plane instability on
  $\tau > \tau_*$ when $b < -|a|$.
-/

public section

namespace FractionalDelayDifferential

open Complex Filter Metric Real Set
open scoped Topology

/-! ### 1. Right-Half-Plane Estimates and Delay-Independent Regimes -/

section DelayIndependentAndBounds

private lemma norm_exp_neg_mul_le_one {τ : ℝ} (hτ : 0 ≤ τ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖Complex.exp (-z * (τ : ℂ))‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  nlinarith

private lemma eq_im_mul_I_of_re_eq_zero {w : ℂ} (hw : w.re = 0) :
    w = ((w.im : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [hw]

/-- For fractional order $0 < \alpha \le 1$, the principal power $z^\alpha$ maps the closed
right half-plane $\{z \in \mathbb{C} \mid \mathrm{Re}(z) \ge 0\}$ into itself. -/
theorem re_cpow_nonneg_of_re_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {z : ℂ} (hz : 0 ≤ z.re) : 0 ≤ (z ^ (α : ℂ)).re := by
  rw [Complex.cpow_ofReal_re]
  have harg : |z.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hz
  have habs_mul : |z.arg * α| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hα0]
    exact (mul_le_mul_of_nonneg_right harg hα0.le).trans (by nlinarith [Real.pi_pos])
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg z) α)
    (Real.cos_nonneg_of_mem_Icc (abs_le.mp habs_mul))

/-- A priori norm bound $\|z\| \le (|a| + |b|)^{1/\alpha}$ for any right-half-plane root
$\mathrm{Re}(z) \ge 0$ of `singleDelayCharPoly α a b τ` when $\alpha > 0$ and $\tau \ge 0$. -/
theorem norm_le_of_singleDelayCharPoly_eq_zero {α a b τ : ℝ}
    (hα : 0 < α) (hτ : 0 ≤ τ) {z : ℂ} (hz : 0 ≤ z.re)
    (hchar : singleDelayCharPoly α a b τ z = 0) :
    ‖z‖ ≤ (|a| + |b|) ^ (1 / α) := by
  rw [singleDelayCharPoly_apply] at hchar
  have hpow_eq : z ^ (α : ℂ) = (a : ℂ) + (b : ℂ) * Complex.exp (-z * (τ : ℂ)) := by
    linear_combination hchar
  have hexp_norm : ‖Complex.exp (-z * (τ : ℂ))‖ ≤ 1 := norm_exp_neg_mul_le_one hτ hz
  have hpow_norm : ‖z ^ (α : ℂ)‖ ≤ |a| + |b| := by
    rw [hpow_eq]
    have htri := norm_add_le (a : ℂ) ((b : ℂ) * Complex.exp (-z * (τ : ℂ)))
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs] at htri
    nlinarith [abs_nonneg b]
  rw [Complex.norm_cpow_real] at hpow_norm
  rw [show ‖z‖ = (‖z‖ ^ α) ^ (1 / α) by rw [one_div, Real.rpow_rpow_inv (norm_nonneg z) hα.ne']]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg z) α) hpow_norm (by positivity)

/-- Along the critical line $b = -a$, the origin $z = 0$ is a root of
`singleDelayCharPoly α a (-a) τ` for every $\alpha > 0$ and $\tau \in \mathbb{R}$. -/
theorem singleDelayCharPoly_eq_zero_at_zero_of_eq {α a τ : ℝ} (hα : 0 < α) :
    singleDelayCharPoly α a (-a) τ 0 = 0 := by
  rw [singleDelayCharPoly_zero hα, add_neg_cancel, Complex.ofReal_zero, neg_zero]

/-- **Uniform sector lower bound**: for $0 < \alpha \le 1$, $a < 0$, $a < b < -a$, and
$\tau \ge 0$, every $z \in \mathbb{C}$ with $\mathrm{Re}(z) \ge 0$ satisfies
$\|P_{\alpha, a, b, \tau}(z)\| \ge \frac{-a - |b|}{-2a + 1} (\|z\|^\alpha + 1)$. -/
theorem singleDelayCharPoly_abs_lt_lower_bound {α a b τ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha : a < 0) (hab1 : a < b) (hab2 : b < -a)
    (hτ : 0 ≤ τ) {z : ℂ} (hz : 0 ≤ z.re) :
    ((-a - |b|) / (-2 * a + 1)) * (‖z‖ ^ α + 1) ≤ ‖singleDelayCharPoly α a b τ z‖ := by
  set r : ℝ := ‖z‖ ^ α
  have hpow_re : 0 ≤ (z ^ (α : ℂ)).re := re_cpow_nonneg_of_re_nonneg hα0 hα1 hz
  have h1 : -a ≤ ‖z ^ (α : ℂ) - (a : ℂ)‖ :=
    (by simp; linarith : -a ≤ (z ^ (α : ℂ) - (a : ℂ)).re).trans (Complex.re_le_norm _)
  have h2 : r + a ≤ ‖z ^ (α : ℂ) - (a : ℂ)‖ := by
    have hnorm_a : ‖(a : ℂ)‖ = -a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg ha]
    have hsub := norm_sub_norm_le (z ^ (α : ℂ)) (a : ℂ)
    rw [Complex.norm_cpow_real, hnorm_a] at hsub
    linarith
  have hexp_norm : ‖Complex.exp (-z * (τ : ℂ))‖ ≤ 1 := norm_exp_neg_mul_le_one hτ hz
  have hb_exp : ‖(b : ℂ) * Complex.exp (-z * (τ : ℂ))‖ ≤ |b| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; nlinarith [abs_nonneg b]
  have hP_ge : max (-a) (r + a) - |b| ≤ ‖singleDelayCharPoly α a b τ z‖ := by
    rw [singleDelayCharPoly_apply]
    have htri := norm_sub_norm_le (z ^ (α : ℂ) - (a : ℂ)) ((b : ℂ) * Complex.exp (-z * (τ : ℂ)))
    linarith [max_le h1 h2]
  set c₀ : ℝ := (-a - |b|) / (-2 * a + 1)
  have hden_pos : 0 < -2 * a + 1 := by linarith
  have hba : |b| < -a := abs_lt.mpr ⟨by linarith, hab2⟩
  have hc₀_nn : 0 ≤ c₀ := div_nonneg (by linarith) hden_pos.le
  have hcmul : c₀ * (-2 * a + 1) = -a - |b| := div_mul_cancel₀ _ hden_pos.ne'
  rcases le_or_gt r (-2 * a) with hr | hr
  · have hle1 : c₀ * (r + 1) ≤ c₀ * (-2 * a + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hc₀_nn
    linarith [le_max_left (-a) (r + a)]
  · have halg : ((r + a - |b|) - c₀ * (r + 1)) * (-2 * a + 1) =
        (1 - a + |b|) * (r + 2 * a) := by rw [sub_mul, mul_right_comm, hcmul]; ring
    have hpos1 : 0 < (1 - a + |b|) * (r + 2 * a) :=
      mul_pos (by linarith [abs_nonneg b]) (by linarith)
    have hpos2 : 0 < (r + a - |b|) - c₀ * (r + 1) := by
      by_contra! hle; linarith [mul_nonpos_of_nonpos_of_nonneg hle hden_pos.le]
    linarith [le_max_right (-a) (r + a)]

/-- **Delay-independent stability**: for fractional order $0 < \alpha \le 1$, $a < 0$,
$a < b < -a$, and every delay $\tau \ge 0$, `singleDelayCharPoly α a b τ` has no zeros in
the closed right half-plane $\mathrm{Re}(z) \ge 0$. -/
theorem forall_re_nonneg_singleDelayCharPoly_ne_zero_of_abs_lt {α a b τ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha : a < 0) (hab1 : a < b) (hab2 : b < -a) (hτ : 0 ≤ τ) :
    ∀ z : ℂ, 0 ≤ z.re → singleDelayCharPoly α a b τ z ≠ 0 := by
  intro z hz_re hz_eq
  have hlow := singleDelayCharPoly_abs_lt_lower_bound hα0 hα1 ha hab1 hab2 hτ hz_re
  have hba : |b| < -a := abs_lt.mpr ⟨by linarith, hab2⟩
  have hc_pos : 0 < (-a - |b|) / (-2 * a + 1) := div_pos (by linarith) (by linarith)
  rw [hz_eq, norm_zero] at hlow
  linarith [mul_pos hc_pos (by positivity : 0 < ‖z‖ ^ α + 1)]

/-- **Boundary delay-independent stability**: for fractional order $0 < \alpha \le 1$,
$b = a < 0$, and every delay $\tau \ge 0$, `singleDelayCharPoly α a a τ` has no zeros in the
closed right half-plane $\mathrm{Re}(z) \ge 0$. -/
theorem forall_re_nonneg_singleDelayCharPoly_ne_zero_of_eq_left {α a τ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha : a < 0) (hτ : 0 ≤ τ) :
    ∀ z : ℂ, 0 ≤ z.re → singleDelayCharPoly α a a τ z ≠ 0 := by
  intro z hz_re hz_eq
  rcases eq_or_ne z 0 with rfl | hz_ne
  · rw [singleDelayCharPoly_zero hα0] at hz_eq
    exact (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (by linarith))) hz_eq
  have hexp_norm : ‖Complex.exp (-z * (τ : ℂ))‖ ≤ 1 := norm_exp_neg_mul_le_one hτ hz_re
  have ha_norm : ‖(a : ℂ)‖ = -a := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg ha]
  have hpow_eq : z ^ (α : ℂ) - (a : ℂ) = (a : ℂ) * Complex.exp (-z * (τ : ℂ)) := by
    rw [singleDelayCharPoly_apply] at hz_eq; linear_combination hz_eq
  have hrhs_le : ‖(a : ℂ) * Complex.exp (-z * (τ : ℂ))‖ ≤ -a := by
    rw [norm_mul, ha_norm]; nlinarith
  rcases hα1.lt_or_eq with hα_lt | rfl
  · have harg : |z.arg| ≤ Real.pi / 2 := Complex.abs_arg_le_pi_div_two_iff.mpr hz_re
    have habs_mul : |z.arg * α| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hα0]
      exact (mul_le_mul_of_nonneg_right harg hα0.le).trans_lt (by nlinarith [Real.pi_pos])
    have hpow_pos : 0 < (z ^ (α : ℂ)).re := by
      rw [Complex.cpow_ofReal_re]
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz_ne) α)
        (Real.cos_pos_of_mem_Ioo (abs_lt.mp habs_mul))
    have hlt : -a < ‖z ^ (α : ℂ) - (a : ℂ)‖ :=
      (by simp; linarith : -a < (z ^ (α : ℂ) - (a : ℂ)).re).trans_le (Complex.re_le_norm _)
    rw [hpow_eq] at hlt; linarith
  · rcases hz_re.lt_or_eq with hz_pos | hz_zero
    · have hlt : -a < ‖z ^ ((1 : ℝ) : ℂ) - (a : ℂ)‖ :=
        (by simp; linarith : -a < (z ^ ((1 : ℝ) : ℂ) - (a : ℂ)).re).trans_le
          (Complex.re_le_norm _)
      rw [hpow_eq] at hlt; linarith
    · simp only [Complex.ofReal_one, Complex.cpow_one] at hpow_eq
      set w : ℂ := Complex.exp (-z * (τ : ℂ))
      have hw_norm : ‖w‖ = 1 := by
        dsimp only [w]; rw [Complex.norm_exp]
        have hre0 : (-z * (τ : ℂ)).re = 0 := by simp [← hz_zero]
        rw [hre0, Real.exp_zero]
      have hre_eq : -a = a * w.re := by simpa [← hz_zero] using congrArg Complex.re hpow_eq
      have hw_re : w.re = -1 := mul_left_cancel₀ ha.ne (by linarith : a * w.re = a * -1)
      have hw_nsq : Complex.normSq w = 1 := by rw [← Complex.sq_norm, hw_norm, one_pow]
      have hw_im : w.im = 0 := by rw [Complex.normSq_apply, hw_re] at hw_nsq; nlinarith
      have him_eq : z.im = a * w.im := by simpa using congrArg Complex.im hpow_eq
      exact hz_ne (Complex.ext (by simp [← hz_zero]) (by simp [him_eq, hw_im]))

/-- **Delay-independent instability**: for fractional order $0 < \alpha \le 1$, $b > -a$, and
every delay $\tau \ge 0$, `singleDelayCharPoly α a b τ` possesses a positive real root
$x \in \mathbb{R}_{>0}$. -/
theorem exists_pos_real_singleDelayCharPoly_eq_zero_of_gt {α a b τ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hab : -a < b) (hτ : 0 ≤ τ) :
    ∃ x : ℝ, 0 < x ∧ singleDelayCharPoly α a b τ (x : ℂ) = 0 := by
  set f : ℝ → ℝ := fun x ↦ x ^ α - a - b * Real.exp (-x * τ)
  have hf_cont : Continuous f :=
    ((Real.continuous_rpow_const hα0.le).sub continuous_const).sub (by fun_prop)
  have hf0 : f 0 < 0 := by
    simp only [f, Real.zero_rpow hα0.ne', zero_sub, neg_zero, zero_mul, Real.exp_zero, mul_one]
    linarith [hab]
  set C : ℝ := |a| + |b| + 1
  set M : ℝ := C ^ (1 / α)
  have hM_ge : C ≤ M :=
    Real.self_le_rpow_of_one_le (by linarith [abs_nonneg a, abs_nonneg b]) (one_le_one_div hα0 hα1)
  have hM_pow : M ^ α = C := by
    dsimp only [M]
    rw [one_div, Real.rpow_inv_rpow (by linarith [abs_nonneg a, abs_nonneg b]) hα0.ne']
  have hfM : 0 < f M := by
    have hexp_le : Real.exp (-M * τ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg a, abs_nonneg b])
    have hb_le : b * Real.exp (-M * τ) ≤ |b| :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_left hexp_le (abs_nonneg b)).trans_eq (mul_one _))
    change 0 < M ^ α - a - b * Real.exp (-M * τ)
    rw [hM_pow]; linarith [le_abs_self a]
  obtain ⟨x, hx_mem, hx_zero⟩ :=
    intermediate_value_Icc (by linarith [abs_nonneg a, abs_nonneg b]) hf_cont.continuousOn
      ⟨hf0.le, hfM.le⟩
  have hx_pos : 0 < x := hx_mem.1.lt_of_ne' fun h0 ↦ by rw [h0] at hx_zero; linarith
  refine ⟨x, hx_pos, ?_⟩
  rw [singleDelayCharPoly_apply, ← Complex.ofReal_cpow hx_pos.le,
    show Complex.exp (-(x : ℂ) * (τ : ℂ)) = ((Real.exp (-x * τ) : ℝ) : ℂ) by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp]]
  exact_mod_cast hx_zero

end DelayIndependentAndBounds

/-! ### 2. Delay-Dependent Spectral Classification -/

section DelayDependentClassification

private lemma exists_limit_zero_of_tendsto {α a b : ℝ} (hα0 : 0 < α)
    {t_seq : ℕ → ℝ} {τ_lim : ℝ} (ht_nn : ∀ n, 0 ≤ t_seq n)
    (ht_tend : Tendsto t_seq atTop (𝓝 τ_lim))
    {z_seq : ℕ → ℂ} (hz_re : ∀ n, 0 ≤ (z_seq n).re)
    (hz_eq : ∀ n, singleDelayCharPoly α a b (t_seq n) (z_seq n) = 0) :
    ∃ (w : ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (z_seq ∘ φ) atTop (𝓝 w) ∧
      0 ≤ w.re ∧ singleDelayCharPoly α a b τ_lim w = 0 := by
  set R : ℝ := (|a| + |b|) ^ (1 / α)
  have hz_bdd : ∀ n, z_seq n ∈ closedBall (0 : ℂ) R := fun n ↦
    mem_closedBall_zero_iff.mpr
      (norm_le_of_singleDelayCharPoly_eq_zero hα0 (ht_nn n) (hz_re n) (hz_eq n))
  obtain ⟨w, -, φ, hφ_mono, hw_tend⟩ := tendsto_subseq_of_bounded isBounded_closedBall hz_bdd
  have hw_re : 0 ≤ w.re :=
    (isClosed_le continuous_const Complex.continuous_re).mem_of_tendsto hw_tend
      (Eventually.of_forall fun n ↦ hz_re (φ n))
  have ht_sub : Tendsto (t_seq ∘ φ) atTop (𝓝 τ_lim) := ht_tend.comp hφ_mono.tendsto_atTop
  have hcont : ContinuousAt
      (fun p : ℝ × ℂ ↦ singleDelayCharPoly α a b p.1 p.2) (τ_lim, w) := by
    have hpow0 : ContinuousAt (fun x : ℂ ↦ x ^ (α : ℂ)) w :=
      Complex.continuousAt_cpow_const_of_re_pos (Or.inl hw_re) (by simp [hα0])
    have hpow : ContinuousAt (fun p : ℝ × ℂ ↦ p.2 ^ (α : ℂ)) (τ_lim, w) :=
      ContinuousAt.comp (g := fun x : ℂ ↦ x ^ (α : ℂ)) hpow0 continuous_snd.continuousAt
    simp_rw [singleDelayCharPoly_apply]
    exact (hpow.sub continuousAt_const).sub (by fun_prop)
  have hw_eq : singleDelayCharPoly α a b τ_lim w = 0 :=
    tendsto_nhds_unique (hcont.tendsto.comp (ht_sub.prodMk_nhds hw_tend))
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hz_eq (φ n)).symm))
  exact ⟨w, φ, hφ_mono, hw_tend, hw_re, hw_eq⟩

private lemma exists_seq_limit_zero_below {α a b τ₀ τ_sup : ℝ}
    (hα0 : 0 < α) (hτ₀_nn : 0 ≤ τ₀)
    (hIoo : ∀ t' ∈ Ioo τ₀ τ_sup, ∃ z : ℂ, 0 < z.re ∧ singleDelayCharPoly α a b t' z = 0)
    {t_lo : ℝ} (ht_lo_ge : τ₀ ≤ t_lo) (ht_lo_lt : t_lo < τ_sup) :
    ∃ (t_seq : ℕ → ℝ) (z_seq : ℕ → ℂ) (w : ℂ) (φ : ℕ → ℕ),
      (∀ n, t_seq n ∈ Ioo t_lo τ_sup) ∧
      (∀ n, 0 < (z_seq n).re ∧ singleDelayCharPoly α a b (t_seq n) (z_seq n) = 0) ∧
      StrictMono φ ∧ Tendsto (z_seq ∘ φ) atTop (𝓝 w) ∧
      0 ≤ w.re ∧ singleDelayCharPoly α a b τ_sup w = 0 := by
  set t_seq : ℕ → ℝ := fun n ↦ τ_sup - (τ_sup - t_lo) / ((n : ℝ) + 2)
  have ht_seq_in : ∀ n, t_seq n ∈ Ioo t_lo τ_sup := fun n ↦ by
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv_pos : 0 < (τ_sup - t_lo) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr ht_lo_lt) hn2
    have hdiv_lt : (τ_sup - t_lo) / ((n : ℝ) + 2) < τ_sup - t_lo :=
      div_lt_self (sub_pos.mpr ht_lo_lt) (by linarith)
    exact ⟨by linarith, by linarith⟩
  choose z_seq hz_re hz_eq using
    fun n ↦ hIoo (t_seq n) ⟨ht_lo_ge.trans_lt (ht_seq_in n).1, (ht_seq_in n).2⟩
  have ht_tend : Tendsto t_seq atTop (𝓝 τ_sup) := by
    have hdiv_tend : Tendsto (fun n : ℕ ↦ (τ_sup - t_lo) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.sub hdiv_tend
  obtain ⟨w, φ, hφ_mono, hw_tend, hw_re, hw_eq⟩ :=
    exists_limit_zero_of_tendsto hα0 (fun n ↦ hτ₀_nn.trans (ht_lo_ge.trans (ht_seq_in n).1.le))
      ht_tend (fun n ↦ (hz_re n).le) hz_eq
  exact ⟨t_seq, z_seq, w, φ, ht_seq_in, fun n ↦ ⟨hz_re n, hz_eq n⟩,
    hφ_mono, hw_tend, hw_re, hw_eq⟩

private lemma norm_singleDelayCharPoly_sub_le_of_exp_bound {α a b τ₀ τ C : ℝ}
    {z : ℂ} (hexp : ‖Complex.exp (-z * (τ : ℂ))‖ ≤ C)
    (hsmall : ‖z‖ * |τ - τ₀| ≤ 1) :
    ‖singleDelayCharPoly α a b τ z - singleDelayCharPoly α a b τ₀ z‖ ≤
      2 * |b| * C * ‖z‖ * |τ - τ₀| := by
  have hsub_eq : singleDelayCharPoly α a b τ z - singleDelayCharPoly α a b τ₀ z =
      (b : ℂ) * Complex.exp (-z * (τ : ℂ)) *
        (Complex.exp (-z * ((τ₀ - τ : ℝ) : ℂ)) - 1) := by
    rw [singleDelayCharPoly_apply, singleDelayCharPoly_apply, mul_sub, mul_one, mul_assoc,
      ← Complex.exp_add]
    have hsum : -z * (τ : ℂ) + -z * ((τ₀ - τ : ℝ) : ℂ) = -z * (τ₀ : ℂ) := by push_cast; ring
    rw [hsum]; ring
  rw [hsub_eq, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hw : ‖-z * ((τ₀ - τ : ℝ) : ℂ)‖ = ‖z‖ * |τ - τ₀| := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  have hsub1 : ‖Complex.exp (-z * ((τ₀ - τ : ℝ) : ℂ)) - 1‖ ≤ 2 * (‖z‖ * |τ - τ₀|) := by
    rw [← hw]; exact Complex.norm_exp_sub_one_le (hw.le.trans hsmall)
  have hmul : |b| * ‖Complex.exp (-z * (τ : ℂ))‖ *
      ‖Complex.exp (-z * ((τ₀ - τ : ℝ) : ℂ)) - 1‖ ≤ |b| * C * (2 * (‖z‖ * |τ - τ₀|)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hexp (abs_nonneg b)) hsub1 (norm_nonneg _)
      (mul_nonneg (abs_nonneg b) ((norm_nonneg _).trans hexp))
  linarith

private lemma exists_zero_re_pos_near_of_zero {α a b τ₀ : ℝ}
    (hα0 : 0 < α) (hτ₀ : 0 ≤ τ₀) {z₀ : ℂ} (hz₀ : 0 < z₀.re)
    (hF0 : singleDelayCharPoly α a b τ₀ z₀ = 0) :
    ∃ δ > 0, ∀ τ : ℝ, 0 ≤ τ → |τ - τ₀| < δ →
      ∃ z : ℂ, 0 < z.re ∧ singleDelayCharPoly α a b τ z = 0 := by
  set F : ℝ → ℂ → ℂ := singleDelayCharPoly α a b
  have hAn : AnalyticOnNhd ℂ (F τ₀) {z : ℂ | 0 < z.re} :=
    analyticOnNhd_singleDelayCharPoly α a b τ₀
  have hnot_zero : ∃ w ∈ {z : ℂ | 0 < z.re}, F τ₀ w ≠ 0 := by
    set R : ℝ := (|a| + |b|) ^ (1 / α) + 1
    have hR_pos : 0 < R := by positivity
    refine ⟨(R : ℂ), by simpa using hR_pos, fun hw ↦ ?_⟩
    have hle := norm_le_of_singleDelayCharPoly_eq_zero hα0 hτ₀ (by simpa using hR_pos.le) hw
    rw [Complex.norm_of_nonneg hR_pos.le] at hle; linarith
  have hev_ne : ∀ᶠ z in 𝓝[≠] z₀, F τ₀ z ≠ 0 := by
    rcases AnalyticAt.eventually_eq_zero_or_eventually_ne_zero (hAn z₀ hz₀) with hzero | hne
    · exfalso; obtain ⟨w, hwU, hwne⟩ := hnot_zero
      exact hwne (hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_halfSpace_re_gt 0).isPreconnected hz₀ hzero hwU)
    · exact hne
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhdsWithin_iff.mp hev_ne
  set r : ℝ := min (r₁ / 2) (z₀.re / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₁_pos) (half_pos hz₀)
  have hball_sub : closedBall z₀ r ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz; rw [mem_closedBall, dist_eq_norm] at hz
    have h1 : (z₀ - z).re ≤ ‖z₀ - z‖ := Complex.re_le_norm _
    rw [Complex.sub_re, norm_sub_rev] at h1
    change 0 < z.re; linarith [min_le_right (r₁ / 2) (z₀.re / 2)]
  have hsphere_ne : ∀ z ∈ sphere z₀ r, F τ₀ z ≠ 0 := by
    intro z hz; rw [mem_sphere, dist_eq_norm] at hz
    have hlt_r₁ : dist z z₀ < r₁ := by
      rw [dist_eq_norm, hz]; exact (min_le_left _ _).trans_lt (half_lt_self hr₁_pos)
    exact hr₁ ⟨hlt_r₁, fun h ↦ by rw [h, sub_self, norm_zero] at hz; linarith⟩
  have hsphere_ne_empty : (sphere z₀ r).Nonempty := ⟨z₀ + (r : ℂ), by simp [abs_of_pos hr_pos]⟩
  obtain ⟨z_min, hz_min_mem, hz_min⟩ := IsCompact.exists_isMinOn (isCompact_sphere z₀ r)
    hsphere_ne_empty (hAn.continuousOn.mono (sphere_subset_closedBall.trans hball_sub)).norm
  set m : ℝ := ‖F τ₀ z_min‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (hsphere_ne z_min hz_min_mem)
  set M_z : ℝ := ‖z₀‖ + r + 1
  have hM_pos : 0 < M_z := by positivity
  set δ : ℝ := min (1 / M_z) (m / (4 * (|b| + 1) * M_z))
  refine ⟨δ, lt_min (one_div_pos.mpr hM_pos) (by positivity), fun τ hτ hτ_dist ↦ ?_⟩
  have hlt : ∀ z ∈ sphere z₀ r, ‖F τ z - F τ₀ z‖ < ‖F τ₀ z‖ := by
    intro z hz
    have hz_re : 0 ≤ z.re := (hball_sub (sphere_subset_closedBall hz)).le
    have hz_norm : ‖z‖ ≤ M_z := by
      rw [mem_sphere, dist_eq_norm] at hz
      have htri := norm_add_le z₀ (z - z₀)
      rw [show z₀ + (z - z₀) = z by ring, hz] at htri; linarith
    have hsmall : ‖z‖ * |τ - τ₀| ≤ 1 :=
      (mul_le_mul hz_norm (hτ_dist.le.trans (min_le_left _ _)) (abs_nonneg _) hM_pos.le).trans_eq
        (mul_one_div_cancel hM_pos.ne')
    have hlip := norm_singleDelayCharPoly_sub_le_of_exp_bound (α := α) (a := a) (b := b)
      (norm_exp_neg_mul_le_one hτ hz_re) hsmall
    have hbound : 2 * |b| * 1 * ‖z‖ * |τ - τ₀| < m := by
      have h2 : |τ - τ₀| < m / (4 * (|b| + 1) * M_z) := hτ_dist.trans_le (min_le_right _ _)
      have h3 : 2 * |b| * 1 * ‖z‖ ≤ 2 * (|b| + 1) * M_z := by
        nlinarith [abs_nonneg b, norm_nonneg z]
      have hden : 4 * (|b| + 1) * M_z ≠ 0 := by positivity
      calc 2 * |b| * 1 * ‖z‖ * |τ - τ₀|
          ≤ (2 * (|b| + 1) * M_z) * |τ - τ₀| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
        _ < (2 * (|b| + 1) * M_z) * (m / (4 * (|b| + 1) * M_z)) :=
            mul_lt_mul_of_pos_left h2 (by positivity)
        _ = m / 2 := by field_simp; ring
        _ < m := half_lt_self hm_pos
    exact (hlip.trans_lt hbound).trans_le (hz_min hz)
  obtain ⟨z, hz_ball, hz_zero⟩ := (TauCeti.rouche_add_exists_eq_zero_iff (hAn.mono hball_sub)
    ((analyticOnNhd_singleDelayCharPoly α a b τ).sub hAn |>.mono hball_sub) hlt).mp
    ⟨z₀, mem_ball_self hr_pos, hF0⟩
  exact ⟨z, hball_sub (ball_subset_closedBall hz_ball), by simpa [F] using hz_zero⟩

/-- **Delay-dependent stability**: for fractional order $0 < \alpha \le 1$, $b < -|a|$, and
$0 \le \tau < \tau_*$, the characteristic quasipolynomial `singleDelayCharPoly α a b τ` has no
zeros in the closed right half-plane $\mathrm{Re}(z) \ge 0$. -/
theorem forall_re_nonneg_singleDelayCharPoly_ne_zero_of_lt {α a b τ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hb : b < -|a|) (hτ0 : 0 ≤ τ)
    (hτ1 : τ < singleDelayCritTau α a b) :
    ∀ z : ℂ, 0 ≤ z.re → singleDelayCharPoly α a b τ z ≠ 0 := by
  set I : Set ℝ := Icc 0 τ
  set E : Set ℝ := {t ∈ I | ∃ z : ℂ, 0 ≤ z.re ∧ singleDelayCharPoly α a b t z = 0}
  have h0_not_mem : (0 : ℝ) ∉ E := by
    rintro ⟨_, z, hz_re, hz_eq⟩
    rw [singleDelayCharPoly_zero_delay] at hz_eq
    have hpow_re : 0 ≤ (z ^ (α : ℂ)).re := re_cpow_nonneg_of_re_nonneg hα0 hα1 hz_re
    have hab_neg : a + b < 0 := by linarith [le_abs_self a]
    have hre_pos : 0 < (z ^ (α : ℂ) - ((a + b : ℝ) : ℂ)).re := by
      simp only [Complex.sub_re, Complex.ofReal_re]; linarith
    rw [hz_eq, Complex.zero_re] at hre_pos
    exact lt_irrefl 0 hre_pos
  have hE_closed : IsClosed E := by
    rw [← isSeqClosed_iff_isClosed]
    intro t_seq _ ht_mem ht_tend
    choose z_seq hz_re hz_eq using fun n ↦ (ht_mem n).2
    have ht_I : ∀ n, t_seq n ∈ I := fun n ↦ (ht_mem n).1
    obtain ⟨w, -, -, -, hw_re, hlim_zero⟩ :=
      exists_limit_zero_of_tendsto hα0 (fun n ↦ (ht_I n).1) ht_tend hz_re hz_eq
    exact ⟨isClosed_Icc.mem_of_tendsto ht_tend (Eventually.of_forall ht_I), w, hw_re, hlim_zero⟩
  have hE_open : IsOpen (Subtype.val ⁻¹' E : Set I) := by
    rw [Metric.isOpen_iff]
    rintro ⟨t, ht_I⟩ ⟨_, z₀, hz₀_re, hz₀_eq⟩
    have hz₀_pos : 0 < z₀.re := hz₀_re.lt_of_ne' fun heq ↦ by
      rw [eq_im_mul_I_of_re_eq_zero heq] at hz₀_eq
      exact singleDelayCharPoly_purelyImag_ne_zero_of_lt hα0 hα1 hb ht_I.1
        (ht_I.2.trans_lt hτ1) z₀.im hz₀_eq
    obtain ⟨δ, hδ_pos, hδ⟩ := exists_zero_re_pos_near_of_zero hα0 ht_I.1 hz₀_pos hz₀_eq
    refine ⟨δ, hδ_pos, fun ⟨t', ht'_I⟩ ht'_dist ↦ ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] at ht'_dist
    obtain ⟨z', hz'_re, hz'_eq⟩ := hδ t' ht'_I.1 ht'_dist
    exact ⟨ht'_I, z', hz'_re.le, hz'_eq⟩
  have hE_empty : E = ∅ := by
    by_contra! hne
    obtain ⟨t₀, ht₀⟩ := hne
    have hconn : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have huniv := IsClopen.eq_univ ⟨hE_closed.preimage continuous_subtype_val, hE_open⟩
      ⟨⟨t₀, ht₀.1⟩, ht₀⟩
    have hmem0 : (⟨0, ⟨le_rfl, hτ0⟩⟩ : I) ∈ (Subtype.val ⁻¹' E : Set I) := by rw [huniv]; trivial
    exact h0_not_mem hmem0
  intro z hz_re hz_eq
  have hmem : τ ∈ E := ⟨⟨hτ0, le_rfl⟩, z, hz_re, hz_eq⟩
  rw [hE_empty] at hmem
  exact hmem

private lemma closedBall_sub_im_pos {c z₀ : ℂ} {v₀ r : ℝ} (K h : ℝ) (hv₀ : 0 < v₀)
    (hz₀_im : z₀.im = v₀) (hc : ‖c - z₀‖ + r ≤ K * h) (hKh : K * h ≤ v₀ / 2) :
    closedBall c r ⊆ {z : ℂ | 0 < z.im} := by
  intro z hz; rw [mem_closedBall, dist_eq_norm] at hz
  have him1 : (z₀ - c).im ≤ ‖z₀ - c‖ := Complex.im_le_norm _
  have him2 : (c - z).im ≤ ‖c - z‖ := Complex.im_le_norm _
  rw [Complex.sub_im, norm_sub_rev] at him1 him2
  change 0 < z.im; linarith

private lemma exists_zero_moving_ball_near_hopfTauSeq {α a b : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hb : b < -|a|) (k : ℕ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let v₀ : ℝ := singleDelayCrossFreq α a b
    let z₀ : ℂ := (v₀ : ℂ) * Complex.I
    let τ₀ : ℝ := singleDelayHopfTauSeq α a b k
    let dz : ℂ := (α : ℂ) * z₀ ^ ((α - 1 : ℝ) : ℂ) +
      (b * τ₀ : ℂ) * Complex.exp (-z₀ * (τ₀ : ℂ))
    let dτ : ℂ := (b : ℂ) * z₀ * Complex.exp (-z₀ * (τ₀ : ℂ))
    let q : ℂ := -dτ / dz
    ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ →
      ∃ z : ℂ, ‖z - z₀‖ < (q.re / 2 + ‖q‖) * h ∧
        (s = 1 → 0 < z.re) ∧ (s = -1 → z.re < 0) ∧
        singleDelayCharPoly α a b (τ₀ + s * h) z = 0 := by
  intro v₀ z₀ τ₀ dz dτ q
  set F : ℝ → ℂ → ℂ := singleDelayCharPoly α a b
  have hv₀_pos : 0 < v₀ := singleDelayCrossFreq_pos hα0 hb
  have hz₀_im : z₀.im = v₀ := by dsimp only [z₀]; simp
  obtain ⟨hdz_ne, hre_pos⟩ := hopf_transversality_singleDelay_hopfTauSeq hα0 hα1 hb k
  set c : ℝ := q.re
  have hc_pos : 0 < c := hre_pos
  set M : ℝ := ‖q‖
  set K : ℝ := c / 2 + M
  have hK_pos : 0 < K := by positivity
  have hdz_norm_pos : 0 < ‖dz‖ := norm_pos_iff.mpr hdz_ne
  set κ : ℝ := ‖dz‖ * c / 2
  have hκ_pos : 0 < κ := by positivity
  have hz₀_slit : z₀ ∈ Complex.slitPlane := Or.inr (by rw [hz₀_im]; exact hv₀_pos.ne')
  have hF0 : singleDelayCharPoly α a b τ₀ z₀ = 0 :=
    singleDelayCharPoly_purelyImag_hopfTauSeq hα0 hα1 hb k
  have hlo := (hasDerivAt_singleDelayCharPoly_of_slitPlane (a := a) (b := b) (τ := τ₀)
    (α := α) hz₀_slit).isLittleO
  rw [Asymptotics.isLittleO_iff] at hlo
  set ε₁ : ℝ := (κ / 4) / K
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (hlo hε₁_pos)
  set g : ℝ → ℂ → ℂ := fun t z ↦ (b : ℂ) * z * Complex.exp (-z * (t : ℂ)) - dτ
  have hg_cont : Continuous (fun p : ℝ × ℂ ↦ g p.1 p.2) := by
    change Continuous (fun p : ℝ × ℂ ↦ (b : ℂ) * p.2 * Complex.exp (-p.2 * (p.1 : ℂ)) - dτ)
    fun_prop
  have hg_nhds : ∀ᶠ p : ℝ × ℂ in 𝓝 (τ₀, z₀), ‖g p.1 p.2‖ < κ / 4 := by
    have h1 : Tendsto (fun p : ℝ × ℂ ↦ ‖g p.1 p.2‖) (𝓝 (τ₀, z₀)) (𝓝 ‖g τ₀ z₀‖) :=
      hg_cont.continuousAt.norm.tendsto
    rw [show g τ₀ z₀ = 0 by dsimp only [g, dτ]; simp [neg_mul], norm_zero] at h1
    exact h1 (gt_mem_nhds (by positivity))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hg_nhds
  set δ : ℝ := min (min (v₀ / (2 * K)) (δ₁ / K)) (δ₂ / max 1 K)
  refine ⟨δ, by positivity, fun h hh_pos hh_lt ↦ ?_⟩
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  set τ : ℝ := τ₀ + s * h
  set z_lin : ℂ := z₀ + ((s * h : ℝ) : ℂ) * q
  set r : ℝ := (c / 2) * h
  have hr_pos : 0 < r := by positivity
  have hsh_norm : ‖((s * h : ℝ) : ℂ) * q‖ = h * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hs_abs, one_mul,
      abs_of_pos hh_pos]
  have hball_sub : closedBall z_lin r ⊆ {z : ℂ | 0 < z.im} := by
    refine closedBall_sub_im_pos K h hv₀_pos hz₀_im ?_ ?_
    · rw [show z_lin - z₀ = ((s * h : ℝ) : ℂ) * q by dsimp only [z_lin]; ring, hsh_norm]
      dsimp only [r, K]; ring_nf; rfl
    · have h1 : h ≤ v₀ / (2 * K) := hh_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _))
      exact (mul_le_mul_of_nonneg_left h1 hK_pos.le).trans_eq (by field_simp [hK_pos.ne'])
  have hAn_F : AnalyticOnNhd ℂ (F τ) (closedBall z_lin r) :=
    (analyticOnNhd_singleDelayCharPoly_im_pos α a b τ).mono hball_sub
  set L : ℂ → ℂ := fun z ↦ dz * (z - z_lin)
  have hsphere : ∀ z ∈ sphere z_lin r, ‖L z - F τ z‖ < ‖L z‖ := by
    intro z hz; rw [mem_sphere, dist_eq_norm] at hz
    have hL_norm : ‖L z‖ = κ * h := by rw [norm_mul, hz]; dsimp only [κ, r]; ring
    have hz_dist : ‖z - z₀‖ ≤ K * h := by
      have htri := norm_add_le (z - z_lin) (((s * h : ℝ) : ℂ) * q)
      rw [show (z - z_lin) + ((s * h : ℝ) : ℂ) * q = z - z₀ by dsimp only [z_lin]; ring,
        hz, hsh_norm] at htri
      exact htri.trans_eq (by dsimp only [r, K]; ring)
    have hz_lt_δ₁ : dist z z₀ < δ₁ := by
      rw [dist_eq_norm]
      have h1 : h < δ₁ / K := hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      exact hz_dist.trans_lt ((mul_lt_mul_of_pos_left h1 hK_pos).trans_eq
        (mul_div_cancel₀ δ₁ hK_pos.ne'))
    have hpart1 : ‖F τ₀ z - dz * (z - z₀)‖ ≤ (κ / 4) * h := by
      have hlo_z := hδ₁ hz_lt_δ₁
      rw [hF0, sub_zero, smul_eq_mul, mul_comm _ dz] at hlo_z
      refine hlo_z.trans ((mul_le_mul_of_nonneg_left hz_dist hε₁_pos.le).trans_eq ?_)
      dsimp only [ε₁]; field_simp [hK_pos.ne']
    have hpart2 : ‖(F τ z - F τ₀ z) - dτ * ((s * h : ℝ) : ℂ)‖ ≤ (κ / 4) * h := by
      set φ : ℝ → ℂ := fun t ↦ -(b : ℂ) * Complex.exp (-z * (t : ℂ)) - dτ * (t : ℂ)
      have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (g t z) t := fun t ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ -z * (u : ℂ)) (-z) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt).const_mul (-z)
        have h2 : HasDerivAt (fun u : ℝ ↦ -(b : ℂ) * Complex.exp (-z * (u : ℂ)))
            ((b : ℂ) * z * Complex.exp (-z * (t : ℂ))) t := by
          convert (h1.cexp).const_mul (-(b : ℂ)) using 1; ring
        exact h2.fun_sub (by simpa using (Complex.ofRealCLM.hasDerivAt).const_mul dτ)
      have hg_bound : ∀ t : ℝ, |t - τ₀| ≤ h → ‖g t z‖ ≤ κ / 4 := fun t ht ↦ by
        have hh_δ₂ : h < δ₂ / max 1 K := hh_lt.trans_le (min_le_right _ _)
        have hm1K : 0 < max 1 K := lt_of_lt_of_le zero_lt_one (le_max_left 1 K)
        have hp_dist : dist (t, z) (τ₀, z₀) < δ₂ := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]
          exact ⟨ht.trans_lt (hh_δ₂.trans_le ((div_le_div_of_nonneg_left hδ₂_pos.le zero_lt_one
              (le_max_left 1 K)).trans_eq (div_one δ₂))),
            (hz_dist.trans (mul_le_mul_of_nonneg_right (le_max_right 1 K)
              hh_pos.le)).trans_lt ((mul_lt_mul_of_pos_left hh_δ₂ hm1K).trans_eq
                (mul_div_cancel₀ δ₂ hm1K.ne'))⟩
        exact (hδ₂ hp_dist).le
      have hφ_norm : ‖φ τ - φ τ₀‖ ≤ (κ / 4) * h := by
        rcases hs with rfl | rfl
        · have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
            (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt)
            (fun t ht ↦ hg_bound t (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]))
            τ (right_mem_Icc.mpr (show τ₀ ≤ τ by dsimp only [τ]; linarith))
          rwa [show τ - τ₀ = h by dsimp only [τ]; ring] at hmvt
        · have hmvt := norm_image_sub_le_of_norm_deriv_le_segment'
            (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt)
            (fun t ht ↦ hg_bound t (by
              rw [abs_of_neg (sub_neg.mpr ht.2), neg_sub]; linarith [ht.1]))
            τ₀ (right_mem_Icc.mpr (show τ ≤ τ₀ by dsimp only [τ]; linarith))
          rw [show τ₀ - τ = h by dsimp only [τ]; ring, norm_sub_rev] at hmvt; exact hmvt
      have hφ_sub : φ τ - φ τ₀ = (F τ z - F τ₀ z) - dτ * ((s * h : ℝ) : ℂ) := by
        dsimp only [φ, F, τ]; rw [singleDelayCharPoly_apply, singleDelayCharPoly_apply]; push_cast
        ring
      rwa [← hφ_sub]
    have hL_eq : L z = dz * (z - z₀) + dτ * ((s * h : ℝ) : ℂ) := by
      have hdz_q : dz * q = -dτ := mul_div_cancel₀ (-dτ) hdz_ne
      calc L z = dz * (z - z₀) - ((s * h : ℝ) : ℂ) * (dz * q) := by
            dsimp only [L, z_lin]; ring
        _ = dz * (z - z₀) + dτ * ((s * h : ℝ) : ℂ) := by rw [hdz_q]; ring
    have hsub_eq : L z - F τ z =
        -(F τ₀ z - dz * (z - z₀)) - ((F τ z - F τ₀ z) - dτ * ((s * h : ℝ) : ℂ)) := by
      rw [hL_eq]; ring
    rw [hsub_eq, hL_norm]
    have htri := norm_sub_le (-(F τ₀ z - dz * (z - z₀))) ((F τ z - F τ₀ z) - dτ * ((s * h : ℝ) : ℂ))
    rw [norm_neg] at htri; linarith [mul_pos hκ_pos hh_pos]
  obtain ⟨z, hz_ball, hz_eq⟩ :=
    (TauCeti.rouche_exists_eq_zero_iff (fun _ _ ↦ by fun_prop) hAn_F hsphere).mp
      ⟨z_lin, mem_ball_self hr_pos, by simp [L]⟩
  rw [mem_ball, dist_eq_norm] at hz_ball
  dsimp only [r] at hz_ball
  rw [show c / 2 * h = (c * h) / 2 by ring] at hz_ball
  have hch_pos : 0 < c * h := mul_pos hc_pos hh_pos
  refine ⟨z, ?_, ?_, ?_, hz_eq⟩
  · have htri := norm_add_le (z - z_lin) (((s * h : ℝ) : ℂ) * q)
    rw [show (z - z_lin) + ((s * h : ℝ) : ℂ) * q = z - z₀ by dsimp only [z_lin]; ring,
      hsh_norm] at htri
    dsimp only [K, c, M] at hz_ball htri ⊢
    linarith [show (q.re / 2 + ‖q‖) * h = q.re * h / 2 + h * ‖q‖ by ring]
  · rintro rfl
    have h1 : (z_lin - z).re ≤ ‖z_lin - z‖ := Complex.re_le_norm _
    rw [Complex.sub_re, norm_sub_rev] at h1
    have hz_lin_re : z_lin.re = c * h := by dsimp only [z_lin, z₀, c]; simp [mul_comm]
    linarith
  · rintro rfl
    have h1 : (z - z_lin).re ≤ ‖z - z_lin‖ := Complex.re_le_norm _
    rw [Complex.sub_re] at h1
    have hz_lin_re : z_lin.re = -c * h := by dsimp only [z_lin, z₀, c]; simp [mul_comm]
    linarith

private lemma finsum_analyticOrderNatAt_mul_sub_eq_one {dz z₀ : ℂ} (hdz : dz ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    (∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt (fun w ↦ dz * (w - z₀)) z) = 1 := by
  classical
  set L : ℂ → ℂ := fun w ↦ dz * (w - z₀)
  have hord : analyticOrderNatAt L z₀ = 1 := by
    have h1 : analyticOrderAt L z₀ = 1 :=
      (by fun_prop : AnalyticAt ℂ L z₀).analyticOrderAt_eq_natCast.mpr
        ⟨fun _ ↦ dz, by fun_prop, hdz, Eventually.of_forall fun z ↦ by simp [L, mul_comm]⟩
    simp [analyticOrderNatAt, h1]
  simp_rw [finsum_eq_if]
  rw [finsum_eq_single _ z₀]
  · simp [mem_ball_self hr, hord]
  · intro z hz_ne
    have hne0 : L z ≠ 0 := mul_ne_zero hdz (sub_ne_zero.mpr hz_ne)
    simp [analyticOrderNatAt, (by fun_prop : AnalyticAt ℂ L z).analyticOrderAt_eq_zero.mpr hne0]

private lemma eq_of_finsum_analyticOrderNatAt_eq_one {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hne : ∃ a ∈ closedBall c r, f a ≠ 0)
    (hsum : (∑ᶠ z ∈ ball c r, analyticOrderNatAt f z) = 1)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ ball c r) (hf₁ : f z₁ = 0)
    (hz₂ : z₂ ∈ ball c r) (hf₂ : f z₂ = 0) : z₁ = z₂ := by
  classical
  by_contra hne_z
  obtain ⟨a, ha_mem, ha_ne⟩ := hne
  obtain ⟨S, hS_mem, hS_sum⟩ :=
    hf.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha_mem ha_ne
  have hord_ge : ∀ u ∈ ball c r, f u = 0 → 1 ≤ analyticOrderNatAt f u := by
    intro u hu hfu
    have htop : analyticOrderAt f u ≠ ⊤ :=
      hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c r).isPreconnected
        ha_mem (ball_subset_closedBall hu)
        (by simp [(hf a ha_mem).analyticOrderAt_eq_zero.2 ha_ne])
    rw [Nat.one_le_iff_ne_zero, analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero, not_or]
    exact ⟨(hf u (ball_subset_closedBall hu)).analyticOrderAt_ne_zero.mpr hfu, htop⟩
  have hsub_S : ({z₁, z₂} : Finset ℂ) ⊆ S := by
    intro u hu
    rcases Finset.mem_insert.mp hu with hu' | hu'
    · rw [hu']; exact (hS_mem z₁).mpr ⟨hz₁, hf₁⟩
    · rw [Finset.mem_singleton.mp hu']; exact (hS_mem z₂).mpr ⟨hz₂, hf₂⟩
  have hsum_ge : 2 ≤ ∑ u ∈ S, analyticOrderNatAt f u := by
    calc 2 ≤ analyticOrderNatAt f z₁ + analyticOrderNatAt f z₂ :=
          add_le_add (hord_ge z₁ hz₁ hf₁) (hord_ge z₂ hz₂ hf₂)
      _ = ∑ u ∈ ({z₁, z₂} : Finset ℂ), analyticOrderNatAt f u := by rw [Finset.sum_pair hne_z]
      _ ≤ ∑ u ∈ S, analyticOrderNatAt f u := Finset.sum_le_sum_of_subset hsub_S
  linarith [hsum.symm.trans hS_sum]

private lemma exists_exclusion_lt_hopfTauSeq {α a b : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hb : b < -|a|) (k : ℕ) :
    ∃ r > 0, ∃ δ > 0, ∀ τ : ℝ, 0 ≤ τ →
      singleDelayHopfTauSeq α a b k - δ < τ → τ < singleDelayHopfTauSeq α a b k →
      ∀ z : ℂ, 0 ≤ z.re → singleDelayCharPoly α a b τ z = 0 →
        z ∉ ball ((singleDelayCrossFreq α a b : ℂ) * Complex.I) r ∧
        z ∉ ball (-((singleDelayCrossFreq α a b : ℂ) * Complex.I)) r := by
  set F : ℝ → ℂ → ℂ := singleDelayCharPoly α a b
  set v₀ : ℝ := singleDelayCrossFreq α a b
  set z₀ : ℂ := (v₀ : ℂ) * Complex.I
  set τ₀ : ℝ := singleDelayHopfTauSeq α a b k
  set dz : ℂ := (α : ℂ) * z₀ ^ ((α - 1 : ℝ) : ℂ) +
    (b * τ₀ : ℂ) * Complex.exp (-z₀ * (τ₀ : ℂ))
  set dτ : ℂ := (b : ℂ) * z₀ * Complex.exp (-z₀ * (τ₀ : ℂ))
  have hv₀_pos : 0 < v₀ := singleDelayCrossFreq_pos hα0 hb
  have hz₀_im : z₀.im = v₀ := by dsimp only [z₀]; simp
  obtain ⟨hdz_ne, hre_pos⟩ := hopf_transversality_singleDelay_hopfTauSeq hα0 hα1 hb k
  set q : ℂ := -dτ / dz
  set K : ℝ := q.re / 2 + ‖q‖
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hdz_norm_pos : 0 < ‖dz‖ := norm_pos_iff.mpr hdz_ne
  have hz₀_slit : z₀ ∈ Complex.slitPlane := Or.inr (by rw [hz₀_im]; exact hv₀_pos.ne')
  have hF0 : singleDelayCharPoly α a b τ₀ z₀ = 0 :=
    singleDelayCharPoly_purelyImag_hopfTauSeq hα0 hα1 hb k
  have hlo := (hasDerivAt_singleDelayCharPoly_of_slitPlane (a := a) (b := b) (τ := τ₀)
    (α := α) hz₀_slit).isLittleO
  rw [Asymptotics.isLittleO_iff] at hlo
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (hlo (show 0 < ‖dz‖ / 3 by positivity))
  set r : ℝ := min (v₀ / 4) (δ₁ / 2)
  have hr_pos : 0 < r := lt_min (by positivity) (half_pos hδ₁_pos)
  have hball_r_sub : closedBall z₀ r ⊆ {z : ℂ | 0 < z.im} :=
    closedBall_sub_im_pos (v₀ / 2) 1 hv₀_pos hz₀_im
      (by rw [sub_self, norm_zero, zero_add, mul_one]; exact (min_le_left _ _).trans (by linarith))
      (by rw [mul_one])
  obtain ⟨δ_mov, hδ_mov_pos, hmov⟩ :=
    exists_zero_moving_ball_near_hopfTauSeq hα0 hα1 hb k (-1) (Or.inr rfl)
  set M_z : ℝ := ‖z₀‖ + r + 1
  have hM_z_pos : 0 < M_z := by positivity
  set C_exp : ℝ := Real.exp (M_z * (|τ₀| + 1))
  have hC_exp_pos : 0 < C_exp := Real.exp_pos _
  set δ : ℝ := min (min (r / K) δ_mov)
    (min 1 (min (1 / M_z) ((‖dz‖ * r) / (8 * (|b| + 1) * C_exp * M_z))))
  refine ⟨r, hr_pos, δ, by positivity, fun τ hτ_nn hτ_gt hτ_lt ↦ ?_⟩
  set h : ℝ := τ₀ - τ
  have hh_pos : 0 < h := sub_pos.mpr hτ_lt
  have hh_lt : h < δ := sub_lt_iff_lt_add'.mpr (by linarith)
  have hAn_F : AnalyticOnNhd ℂ (F τ) (closedBall z₀ r) :=
    (analyticOnNhd_singleDelayCharPoly_im_pos α a b τ).mono hball_r_sub
  set L₀ : ℂ → ℂ := fun z ↦ dz * (z - z₀)
  have hsphere₀ : ∀ z ∈ sphere z₀ r, ‖L₀ z - F τ z‖ < ‖L₀ z‖ := by
    intro z hz; rw [mem_sphere, dist_eq_norm] at hz
    have hL_norm : ‖L₀ z‖ = ‖dz‖ * r := by rw [norm_mul, hz]
    have hz_lt_δ₁ : dist z z₀ < δ₁ := by
      rw [dist_eq_norm, hz]; exact (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
    have hpart1 : ‖L₀ z - F τ₀ z‖ ≤ (‖dz‖ / 3) * r := by
      have hlo_z := hδ₁ hz_lt_δ₁
      rw [hF0, sub_zero, smul_eq_mul, mul_comm _ dz, hz] at hlo_z; rwa [norm_sub_rev]
    have hpart2 : ‖F τ₀ z - F τ z‖ ≤ (‖dz‖ / 3) * r := by
      have hz_norm : ‖z‖ ≤ M_z := by
        have htri := norm_add_le z₀ (z - z₀)
        rw [show z₀ + (z - z₀) = z by ring, hz] at htri; linarith
      have hτ_le : |τ| ≤ |τ₀| + 1 := by
        rw [abs_of_nonneg hτ_nn]
        linarith [hh_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _)), le_abs_self τ₀]
      have htau_abs : |τ - τ₀| = h := by rw [abs_of_neg (sub_neg.mpr hτ_lt), neg_sub]
      have hsmall : ‖z‖ * |τ - τ₀| ≤ 1 := by
        rw [htau_abs]
        have h1 : h ≤ 1 / M_z := hh_lt.le.trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_left _ _)))
        exact (mul_le_mul hz_norm h1 hh_pos.le hM_z_pos.le).trans_eq
          (mul_one_div_cancel hM_z_pos.ne')
      have hexp_τ : ‖Complex.exp (-z * (τ : ℂ))‖ ≤ C_exp := by
        rw [Complex.norm_exp, Real.exp_le_exp]
        have hre1 : (-z * (τ : ℂ)).re ≤ ‖-z * (τ : ℂ)‖ := Complex.re_le_norm _
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs] at hre1
        exact hre1.trans (mul_le_mul hz_norm hτ_le (abs_nonneg τ) hM_z_pos.le)
      have hlip := norm_singleDelayCharPoly_sub_le_of_exp_bound (α := α) (a := a) (b := b)
        hexp_τ hsmall
      rw [norm_sub_rev]
      have hh_bound : h ≤ (‖dz‖ * r) / (8 * (|b| + 1) * C_exp * M_z) :=
        hh_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hden : 8 * (|b| + 1) * C_exp * M_z ≠ 0 := by positivity
      calc ‖F τ z - F τ₀ z‖ ≤ 2 * |b| * C_exp * ‖z‖ * |τ - τ₀| := hlip
        _ ≤ 2 * (|b| + 1) * C_exp * M_z * h := by rw [htau_abs]; gcongr; linarith
        _ ≤ 2 * (|b| + 1) * C_exp * M_z * ((‖dz‖ * r) / (8 * (|b| + 1) * C_exp * M_z)) :=
            mul_le_mul_of_nonneg_left hh_bound (by positivity)
        _ ≤ (‖dz‖ / 3) * r := by
            rw [show 2 * (|b| + 1) * C_exp * M_z * ((‖dz‖ * r) /
                (8 * (|b| + 1) * C_exp * M_z)) = (‖dz‖ / 4) * r by field_simp; ring]
            linarith [mul_pos hdz_norm_pos hr_pos]
    rw [hL_norm]
    have htri := norm_add_le (L₀ z - F τ₀ z) (F τ₀ z - F τ z)
    rw [show (L₀ z - F τ₀ z) + (F τ₀ z - F τ z) = L₀ z - F τ z by ring] at htri
    linarith [mul_pos hdz_norm_pos hr_pos]
  have hF_sum : (∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt (F τ) z) = 1 :=
    (TauCeti.rouche (fun _ _ ↦ by fun_prop) hAn_F hsphere₀).symm.trans
      (finsum_analyticOrderNatAt_mul_sub_eq_one hdz_ne hr_pos)
  obtain ⟨z_neg, hz_neg_dist, -, hz_neg_re_imp, hz_neg_eq⟩ :=
    hmov h hh_pos (hh_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hz_neg_re : z_neg.re < 0 := hz_neg_re_imp rfl
  rw [show τ₀ + -1 * h = τ from by dsimp only [τ₀, h]; ring] at hz_neg_eq
  have hz_neg_in : z_neg ∈ ball z₀ r := by
    rw [mem_ball, dist_eq_norm]
    have h1 : h < r / K := hh_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    exact hz_neg_dist.trans ((mul_lt_mul_of_pos_left h1 hK_pos).trans_eq
      (mul_div_cancel₀ r hK_pos.ne'))
  have ha_ne : ∃ a ∈ closedBall z₀ r, F τ a ≠ 0 := by
    refine ⟨z₀ + (r : ℂ), by simp [abs_of_pos hr_pos], fun h0 ↦ ?_⟩
    have hlt := hsphere₀ (z₀ + (r : ℂ)) (by simp [abs_of_pos hr_pos])
    rw [h0, sub_zero] at hlt; exact lt_irrefl _ hlt
  have hno_pos_ball : ∀ w ∈ ball z₀ r, 0 ≤ w.re → F τ w ≠ 0 := by
    intro w hw_ball hw_re hw_eq
    have heq := eq_of_finsum_analyticOrderNatAt_eq_one hAn_F ha_ne hF_sum
      hw_ball hw_eq hz_neg_in hz_neg_eq
    rw [heq] at hw_re; linarith
  intro z hz_re hz_eq
  refine ⟨fun hz_in ↦ hno_pos_ball z hz_in hz_re hz_eq, fun hz_in_neg ↦ ?_⟩
  have hstar_in : star z ∈ ball z₀ r := by
    rw [mem_ball, dist_eq_norm] at hz_in_neg ⊢
    rw [show star z - z₀ = star (z - (-z₀)) by dsimp only [z₀]; simp; ring,
      Complex.star_def, Complex.norm_conj]
    exact hz_in_neg
  have hstar_eq : F τ (star z) = 0 := by
    dsimp only [F] at hz_eq ⊢; rw [singleDelayCharPoly_conj hα0 hz_re, hz_eq, star_zero]
  exact hno_pos_ball (star z) hstar_in (by simpa using hz_re) hstar_eq

/-- **Delay-dependent instability**: for fractional order $0 < \alpha \le 1$, $b < -|a|$, and
$\tau > \tau_*$, there exists a root $z \in \mathbb{C}$ of `singleDelayCharPoly α a b τ` in the
open right half-plane $\mathrm{Re}(z) > 0$. -/
theorem exists_re_pos_singleDelayCharPoly_eq_zero_of_gt {α a b τ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hb : b < -|a|) (hτ : singleDelayCritTau α a b < τ) :
    ∃ z : ℂ, 0 < z.re ∧ singleDelayCharPoly α a b τ z = 0 := by
  set F : ℝ → ℂ → ℂ := singleDelayCharPoly α a b
  set τ₀ : ℝ := singleDelayCritTau α a b
  have hτ₀_pos : 0 < τ₀ := singleDelayCritTau_pos hα0 hα1 hb
  set A : Set ℝ := {t : ℝ | τ₀ ≤ t ∧ t ≤ τ ∧
    ∀ t' ∈ Ioo τ₀ t, ∃ z : ℂ, 0 < z.re ∧ F t' z = 0}
  have hA_ne : A.Nonempty := ⟨τ₀, ⟨le_rfl, hτ.le, fun t' ht' ↦ by linarith [ht'.1, ht'.2]⟩⟩
  have hA_bdd : BddAbove A := ⟨τ, fun _ ht ↦ ht.2.1⟩
  set τ_sup : ℝ := sSup A
  have hτ_sup_ge : τ₀ ≤ τ_sup :=
    le_csSup hA_bdd ⟨le_rfl, hτ.le, fun t' ht' ↦ by linarith [ht'.1, ht'.2]⟩
  have hτ_sup_le : τ_sup ≤ τ := csSup_le hA_ne fun _ ht ↦ ht.2.1
  have hIoo_sup : ∀ t' ∈ Ioo τ₀ τ_sup, ∃ z : ℂ, 0 < z.re ∧ F t' z = 0 := fun t' ht' ↦
    let ⟨t, ht_A, ht'_lt⟩ := exists_lt_of_lt_csSup hA_ne ht'.2; ht_A.2.2 t' ⟨ht'.1, ht'_lt⟩
  obtain ⟨δ₀, hδ₀_pos, hmov₀⟩ :=
    exists_zero_moving_ball_near_hopfTauSeq hα0 hα1 hb 0 1 (Or.inl rfl)
  rw [singleDelayHopfTauSeq_zero] at hmov₀
  have hτ_sup_gt : τ₀ < τ_sup := by
    set t₁ : ℝ := min (τ₀ + δ₀ / 2) τ
    have ht₁_gt : τ₀ < t₁ := lt_min (by linarith) hτ
    have ht₁_mem : t₁ ∈ A := by
      refine ⟨ht₁_gt.le, min_le_right _ _, fun t' ht' ↦ ?_⟩
      obtain ⟨z, -, hz_re, -, hz_eq⟩ :=
        hmov₀ (t' - τ₀) (sub_pos.mpr ht'.1) (by linarith [ht'.2.trans_le (min_le_left _ _)])
      rw [show singleDelayCritTau α a b + 1 * (t' - τ₀) = t' by dsimp only [τ₀]; ring] at hz_eq
      exact ⟨z, hz_re rfl, hz_eq⟩
    exact ht₁_gt.trans_le (le_csSup hA_bdd ht₁_mem)
  have hex_at_sup : ∃ w : ℂ, 0 < w.re ∧ F τ_sup w = 0 := by
    by_cases himag : ∃ v : ℝ, F τ_sup ((v : ℂ) * Complex.I) = 0
    · obtain ⟨v, hv_eq⟩ := himag
      obtain ⟨_, k, hτ_sup_eq⟩ :=
        (singleDelayCharPoly_purelyImag_eq_zero_iff hα0 hα1 hb
          (hτ₀_pos.le.trans hτ_sup_ge)).mp hv_eq
      have hk_pos : 0 < k := by
        by_contra! hk0
        rw [Nat.eq_zero_of_le_zero hk0, singleDelayHopfTauSeq_zero] at hτ_sup_eq; linarith
      obtain ⟨r, hr_pos, δ_k, hδ_k_pos, hexcl⟩ :=
        exists_exclusion_lt_hopfTauSeq hα0 hα1 hb k
      set t_lo : ℝ := max τ₀ (τ_sup - δ_k)
      obtain ⟨t_seq, z_seq, w, φ, ht_seq_in, hz_spec, _, hw_tend, hw_re, hw_eq⟩ :=
        exists_seq_limit_zero_below hα0 hτ₀_pos.le hIoo_sup
          (le_max_left τ₀ (τ_sup - δ_k)) (max_lt hτ_sup_gt (by linarith))
      have hz_not_mem : ∀ n,
          z_seq n ∉ ball ((singleDelayCrossFreq α a b : ℂ) * Complex.I) r ∧
          z_seq n ∉ ball (-((singleDelayCrossFreq α a b : ℂ) * Complex.I)) r := fun n ↦ by
        have ht_in := ht_seq_in n
        exact hexcl (t_seq n) (hτ₀_pos.le.trans ((le_max_left _ _).trans ht_in.1.le))
          (by linarith [ht_in.1, hτ_sup_eq, le_max_right τ₀ (τ_sup - δ_k)])
          (hτ_sup_eq ▸ ht_in.2) (z_seq n) (hz_spec n).1.le (hz_spec n).2
      have hw_not_mem1 : w ∉ ball ((singleDelayCrossFreq α a b : ℂ) * Complex.I) r :=
        isOpen_ball.isClosed_compl.mem_of_tendsto hw_tend
          (Eventually.of_forall fun n ↦ (hz_not_mem (φ n)).1)
      have hw_not_mem2 : w ∉ ball (-((singleDelayCrossFreq α a b : ℂ) * Complex.I)) r :=
        isOpen_ball.isClosed_compl.mem_of_tendsto hw_tend
          (Eventually.of_forall fun n ↦ (hz_not_mem (φ n)).2)
      have hw_pos : 0 < w.re := hw_re.lt_of_ne' fun heq ↦ by
        have hw_I := eq_im_mul_I_of_re_eq_zero heq
        rw [hw_I] at hw_eq
        obtain ⟨hw_cases, _⟩ :=
          (singleDelayCharPoly_purelyImag_eq_zero_iff hα0 hα1 hb
            (hτ₀_pos.le.trans hτ_sup_ge)).mp hw_eq
        rcases hw_cases with hw1 | hw2
        · rw [hw1] at hw_I; exact hw_not_mem1 (hw_I ▸ mem_ball_self hr_pos)
        · rw [hw2] at hw_I
          have hneg_eq : ((-singleDelayCrossFreq α a b : ℝ) : ℂ) * Complex.I =
              -((singleDelayCrossFreq α a b : ℂ) * Complex.I) := by push_cast; ring
          rw [hneg_eq] at hw_I; exact hw_not_mem2 (hw_I ▸ mem_ball_self hr_pos)
      exact ⟨w, hw_pos, hw_eq⟩
    · push Not at himag
      obtain ⟨_, _, w, -, _, _, _, _, hw_re, hw_eq⟩ :=
        exists_seq_limit_zero_below hα0 hτ₀_pos.le hIoo_sup le_rfl hτ_sup_gt
      exact ⟨w, hw_re.lt_of_ne' fun heq ↦ by
        rw [eq_im_mul_I_of_re_eq_zero heq] at hw_eq; exact himag w.im hw_eq, hw_eq⟩
  obtain ⟨w, hw_pos, hw_eq⟩ := hex_at_sup
  rcases hτ_sup_le.eq_or_lt with h_eq | h_lt
  · exact ⟨w, hw_pos, h_eq ▸ hw_eq⟩
  · exfalso
    obtain ⟨η, hη_pos, hη⟩ :=
      exists_zero_re_pos_near_of_zero hα0 (hτ₀_pos.le.trans hτ_sup_ge) hw_pos hw_eq
    set t_next : ℝ := min (τ_sup + η / 2) τ
    have ht_next_gt : τ_sup < t_next := lt_min (by linarith) h_lt
    have ht_next_mem : t_next ∈ A := by
      refine ⟨hτ_sup_ge.trans ht_next_gt.le, min_le_right _ _, fun t' ht' ↦ ?_⟩
      rcases lt_or_ge t' τ_sup with ht'_lt | ht'_ge
      · exact hIoo_sup t' ⟨ht'.1, ht'_lt⟩
      · exact hη t' (hτ₀_pos.le.trans (hτ_sup_ge.trans ht'_ge)) (by
          rw [abs_of_nonneg (sub_nonneg.mpr ht'_ge)]; linarith [ht'.2.trans_le (min_le_left _ _)])
    linarith [le_csSup hA_bdd ht_next_mem]

end DelayDependentClassification

end FractionalDelayDifferential
