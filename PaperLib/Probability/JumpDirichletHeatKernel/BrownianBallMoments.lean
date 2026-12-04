module

public import PaperLib.Probability.JumpDirichletHeatKernel.ExitSkeleton

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Gaussian Tail Domination and Uniform Brownian Ball Exit-Time Moments

standard Lean axioms Gaussian tail and ball exit-time moment infrastructure for the Brownian
($\alpha = 2$)
specialization of `ProbabilityTheory.IsIsotropicStableExitProcess` on $\mathbb{R}^d$ ($d \ge 1$):

* spherical Gaussian tail domination via `TauCeti.heatKernel_eq_mul_heatKernel_two_mul`,
* uniform one-step half-survival decay on any Euclidean ball $B(c, R)$ at time $K R^2$,
* geometric multi-step survival decay via Chapman–Kolmogorov iteration of $p_{B(c, R)}$,
* uniform $L^q$ ($q \ge 1$) exit-time moment bounds $\int_\Omega \tau_{B(c, R)}^q\,d\mathbb{P}_y
  \le \mathrm{ofReal}(C R^{2 q})$ independent of center $c$, radius $R > 0$, and starting point
  $y \in \mathbb{R}^d$.

## Main declarations

* `ProbabilityTheory.gaussianWholeSpaceKernel_tail_le`: spherical Gaussian tail bound
  $\int_{\|y - x\| \ge a} p^{\mathrm{BM}}_d(t, x, y)\,dy \le 2^{d/2}\exp(-a^2 / (4 t))$.
* `ProbabilityTheory.IsIsotropicStableExitProcess.lintegral_exitTime_ball_rpow_le`: uniform
  Brownian ball exit-time moment bound $\int_\Omega \tau_{B(c, R)}^q\,d\mathbb{P}_y \le
  \mathrm{ofReal}(C R^{2q})$ for all $q \ge 1$, $c \in \mathbb{R}^d$, $R > 0$, and $y$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- Spherical Gaussian tail bound in $\mathbb{R}^d$: for all $t > 0$, $a \ge 0$, and
$x \in \mathbb{R}^d$,
$\int_{\{y : a \le \|y - x\|\}} p^{\mathrm{BM}}_d(t, x, y)\,dy \le
2^{d / 2} \exp(-a^2 / (4 t))$. -/
theorem gaussianWholeSpaceKernel_tail_le {d : ℕ} {t a : ℝ} (ht : 0 < t) (ha : 0 ≤ a)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y in {y : EuclideanSpace ℝ (Fin d) | a ≤ ‖y - x‖},
      gaussianWholeSpaceKernel t x y ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(a ^ 2 / (4 * t))) := by
  have hfn : ∀ y : EuclideanSpace ℝ (Fin d),
      gaussianWholeSpaceKernel t x y =
        (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(‖y - x‖ ^ 2 / (4 * t))) *
          TauCeti.heatKernel t (y - x) := fun y ↦ by
    rw [gaussianWholeSpaceKernel_of_pos ht, ← TauCeti.heatKernel_neg, neg_sub,
      TauCeti.heatKernel_eq_mul_heatKernel_two_mul (t := t / 2), finrank_euclideanSpace_fin,
      show 2 * (t / 2) = t by ring, show 8 * (t / 2) = 4 * t by ring, neg_div]
  have hint_g : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      gaussianWholeSpaceKernel t x y) volume := by
    have hfun : (fun y ↦ gaussianWholeSpaceKernel t x y) =
        fun y ↦ TauCeti.heatKernel (t / 2) (y - x) := by
      ext y; rw [gaussianWholeSpaceKernel_of_pos ht, ← TauCeti.heatKernel_neg, neg_sub]
    rw [hfun]
    exact (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d))
      (half_pos ht)).comp_sub_right x
  have hint_K : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      TauCeti.heatKernel t (y - x)) volume :=
    (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) ht).comp_sub_right x
  let C : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-(a ^ 2 / (4 * t)))
  have hS : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | a ≤ ‖y - x‖} :=
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm |>.measurableSet
  calc ∫ y in {y : EuclideanSpace ℝ (Fin d) | a ≤ ‖y - x‖}, gaussianWholeSpaceKernel t x y
      ≤ ∫ y in {y : EuclideanSpace ℝ (Fin d) | a ≤ ‖y - x‖}, C * TauCeti.heatKernel t (y - x) := by
        refine setIntegral_mono_on hint_g.integrableOn (hint_K.const_mul C).integrableOn hS
          fun y hy ↦ ?_
        rw [hfn y]
        have hsq : a ^ 2 ≤ ‖y - x‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (y - x)]) hy
        have hexp : Real.exp (-(‖y - x‖ ^ 2 / (4 * t))) ≤ Real.exp (-(a ^ 2 / (4 * t))) :=
          Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity)))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp (by positivity))
          (TauCeti.heatKernel_pos ht (y - x)).le
    _ ≤ ∫ y, C * TauCeti.heatKernel t (y - x) :=
        setIntegral_le_integral (hint_K.const_mul C)
          (Eventually.of_forall fun y ↦ mul_nonneg (by positivity) (TauCeti.heatKernel_pos ht _).le)
    _ = C * ∫ y, TauCeti.heatKernel t (y - x) := integral_const_mul C _
    _ = C := by
        rw [integral_sub_right_eq_self (TauCeti.heatKernel t) x,
          TauCeti.integral_heatKernel ht, mul_one]

private lemma ball_step_const_pos (d : ℕ) :
    0 < max (1 : ℝ) ((2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ 2) :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

private lemma survivalProb_ball_le_half {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) (hα : α = 2)
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (y : EuclideanSpace ℝ (Fin d)) :
    let K := max (1 : ℝ) ((2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ 2)
    survivalProb (pD (Metric.ball c R)) (Metric.ball c R) (K * R ^ 2) y volume ≤ 1 / 2 := by
  intro K
  have hp_eq : p = gaussianWholeSpaceKernel (d := d) := by
    rcases hsys.bochner_or_brownian with ⟨_, hp, _⟩ | ⟨hlt, _⟩
    · exact hp
    · linarith
  have hK : 0 < K := ball_step_const_pos d
  have ht0 : 0 < K * R ^ 2 := by positivity
  have hpD_sym :=
    hsys.killedFamily.isSymmetricSubMarkovDensity (Metric.isOpen_ball (x := c) (ε := R))
  have hdiag : ∀ w, pD (Metric.ball c R) (K * R ^ 2) y w ≤
      (2 * Real.pi * (K * R ^ 2)) ^ (-(d : ℝ) / 2) := fun w ↦ by
    calc pD (Metric.ball c R) (K * R ^ 2) y w
        ≤ p (K * R ^ 2) y w := hsys.killedFamily.le_ambient Metric.isOpen_ball ht0 y w
      _ = TauCeti.heatKernel (K * R ^ 2 / 2) (y - w) := by
          rw [hp_eq, gaussianWholeSpaceKernel_of_pos ht0]
      _ ≤ (4 * Real.pi * (K * R ^ 2 / 2)) ^
            (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) :=
          TauCeti.heatKernel_le (half_pos ht0) (y - w)
      _ = (2 * Real.pi * (K * R ^ 2)) ^ (-(d : ℝ) / 2) := by
          rw [finrank_euclideanSpace_fin]; congr 1; ring
  have hvol_fin : volume (Metric.ball c R) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  rw [survivalProb_apply]
  have hint_le := setIntegral_mono_on (hpD_sym.integrableOn ht0 y)
    (integrableOn_const hvol_fin) Metric.isOpen_ball.measurableSet fun w _ ↦ hdiag w
  rw [setIntegral_const, smul_eq_mul, volume_real_ball_eq d c hR] at hint_le
  set Vd := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hVd : 0 < Vd := volume_real_unitBall_pos d
  have hmul : R ^ d * Vd * (2 * Real.pi * (K * R ^ 2)) ^ (-(d : ℝ) / 2) =
      Vd * (2 * Real.pi * K) ^ (-(d : ℝ) / 2) := by
    have hRpow : (R ^ 2) ^ (-(d : ℝ) / 2) = (R ^ d)⁻¹ := by
      rw [← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le,
        show ((2 : ℕ) : ℝ) * (-(d : ℝ) / 2) = -(d : ℝ) by push_cast; ring,
        Real.rpow_neg hR.le, Real.rpow_natCast]
    rw [show 2 * Real.pi * (K * R ^ 2) = (2 * Real.pi * K) * R ^ 2 by ring,
      Real.mul_rpow (by positivity) (by positivity), hRpow]
    have hRd_ne : R ^ d ≠ 0 := (pow_pos hR d).ne'
    field_simp [hRd_ne]
  have h2pi_ge1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have h2piK_ge : (2 * Vd) ^ 2 ≤ 2 * Real.pi * K := by
    calc (2 * Vd) ^ 2 ≤ K := le_max_right _ _
      _ = 1 * K := (one_mul K).symm
      _ ≤ (2 * Real.pi) * K := mul_le_mul_of_nonneg_right h2pi_ge1 hK.le
  have h1_le_2piK : (1 : ℝ) ≤ 2 * Real.pi * K := by
    have hK_ge1 : (1 : ℝ) ≤ K := le_max_left _ _
    nlinarith
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hsys.one_le_dim
  have hpow_ge : 2 * Vd ≤ (2 * Real.pi * K) ^ ((d : ℝ) / 2) := by
    calc 2 * Vd = ((2 * Vd) ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast (2 * Vd) 2, ← Real.rpow_mul (by positivity)]
          norm_num
      _ ≤ (2 * Real.pi * K) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) h2piK_ge (by positivity)
      _ ≤ (2 * Real.pi * K) ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le h1_le_2piK (by linarith)
  refine hint_le.trans ?_
  rw [hmul, neg_div, Real.rpow_neg (by positivity)]
  have hpos_den : 0 < (2 * Real.pi * K) ^ ((d : ℝ) / 2) := by positivity
  rw [← div_eq_mul_inv, div_le_iff₀ hpos_den]
  linarith

private lemma survivalProb_ball_le_half_pow {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) (hα : α = 2)
    (c : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (m : ℕ)
    (y : EuclideanSpace ℝ (Fin d)) :
    let t₀ := max (1 : ℝ)
      ((2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ 2) * R ^ 2
    (prob y) {ω | ENNReal.ofReal ((m : ℝ) * t₀) < exitTime (Metric.ball c R) ω} ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
  intro t₀
  have ht₀ : 0 < t₀ := mul_pos (ball_step_const_pos d) (sq_pos_of_pos hR)
  have hU_open : IsOpen (Metric.ball c R) := Metric.isOpen_ball
  have hpU := hsys.killedFamily.isSymmetricSubMarkovDensity hU_open
  have : IsProbabilityMeasure (prob y) := hsys.isProbabilityMeasure y
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero, ENNReal.ofReal_one]
    exact prob_le_one
  | succ m =>
    have hsurv_ind : ∀ k : ℕ, ∀ z : EuclideanSpace ℝ (Fin d),
        survivalProb (pD (Metric.ball c R)) (Metric.ball c R)
          (((k + 1 : ℕ) : ℝ) * t₀) z volume ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro z
        simpa [t₀] using survivalProb_ball_le_half hsys hα c hR z
      | succ k ih =>
        intro z
        have hk1 : 0 < ((k + 1 : ℕ) : ℝ) * t₀ := by positivity
        have hstep : (((k + 2 : ℕ) : ℝ) * t₀) = t₀ + (((k + 1 : ℕ) : ℝ) * t₀) := by
          push_cast; ring
        have hmeas_prod : Measurable (fun q : EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal (pD (Metric.ball c R) t₀ z q.1 *
              pD (Metric.ball c R) (((k + 1 : ℕ) : ℝ) * t₀) q.1 q.2)) :=
          ENNReal.measurable_ofReal.comp <|
            (hpU.measurable.comp ((measurable_const (a := t₀)).prodMk
              ((measurable_const (a := z)).prodMk measurable_fst))).mul
            (hpU.measurable.comp ((measurable_const (a := ((k + 1 : ℕ) : ℝ) * t₀)).prodMk
              (measurable_fst.prodMk measurable_snd)))
        have h_enn : ENNReal.ofReal (survivalProb (pD (Metric.ball c R)) (Metric.ball c R)
              (((k + 2 : ℕ) : ℝ) * t₀) z volume) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) := by
          rw [hstep, survivalProb_apply,
            ofReal_integral_eq_lintegral_ofReal (hpU.integrableOn (add_pos ht₀ hk1) z)
              (ae_of_all _ fun w ↦ hpU.nonneg (add_pos ht₀ hk1) z w)]
          calc ∫⁻ w in Metric.ball c R,
                  ENNReal.ofReal (pD (Metric.ball c R) (t₀ + ((k + 1 : ℕ) : ℝ) * t₀) z w)
              = ∫⁻ w in Metric.ball c R, ∫⁻ u in Metric.ball c R,
                  ENNReal.ofReal (pD (Metric.ball c R) t₀ z u *
                    pD (Metric.ball c R) (((k + 1 : ℕ) : ℝ) * t₀) u w) := by
                refine lintegral_congr fun w ↦ ?_
                rw [hpU.chapmanKolmogorov ht₀ hk1 z w,
                  ofReal_integral_eq_lintegral_ofReal (hpU.integrableOn_mul ht₀ hk1 z w)
                    (ae_of_all _ fun u ↦ mul_nonneg (hpU.nonneg ht₀ z u) (hpU.nonneg hk1 u w))]
            _ = ∫⁻ u in Metric.ball c R, ∫⁻ w in Metric.ball c R,
                  ENNReal.ofReal (pD (Metric.ball c R) t₀ z u *
                    pD (Metric.ball c R) (((k + 1 : ℕ) : ℝ) * t₀) u w) :=
                (lintegral_lintegral_swap hmeas_prod.aemeasurable).symm
            _ = ∫⁻ u in Metric.ball c R, ENNReal.ofReal (pD (Metric.ball c R) t₀ z u) *
                  ENNReal.ofReal (survivalProb (pD (Metric.ball c R)) (Metric.ball c R)
                    (((k + 1 : ℕ) : ℝ) * t₀) u volume) := by
                refine lintegral_congr fun u ↦ ?_
                simp_rw [ENNReal.ofReal_mul (hpU.nonneg ht₀ z u)]
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                  survivalProb_apply,
                  ofReal_integral_eq_lintegral_ofReal (hpU.integrableOn hk1 u)
                    (ae_of_all _ fun w ↦ hpU.nonneg hk1 u w)]
            _ ≤ ∫⁻ u in Metric.ball c R, ENNReal.ofReal (pD (Metric.ball c R) t₀ z u) *
                  ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) :=
                lintegral_mono fun u ↦ mul_le_mul_right (ENNReal.ofReal_le_ofReal (ih u)) _
            _ = ENNReal.ofReal (survivalProb (pD (Metric.ball c R)) (Metric.ball c R) t₀ z volume) *
                  ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) := by
                rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
                  survivalProb_apply,
                  ofReal_integral_eq_lintegral_ofReal (hpU.integrableOn ht₀ z)
                    (ae_of_all _ fun u ↦ hpU.nonneg ht₀ z u)]
            _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) :=
                mul_le_mul_left (ENNReal.ofReal_le_ofReal
                  (survivalProb_ball_le_half hsys hα c hR z)) _
            _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 2)) := by
                rw [← ENNReal.ofReal_mul (by positivity), ← pow_succ']
        exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_enn
    have hm_pos : 0 < ((m + 1 : ℕ) : ℝ) * t₀ := by positivity
    have hreal := hsys.prob_exitTime_gt_eq_survivalProb hU_open hm_pos y
    rw [← ENNReal.ofReal_toReal (measure_ne_top (prob y) _), ← measureReal_def, hreal]
    exact ENNReal.ofReal_le_ofReal (hsurv_ind m y)

private lemma summable_rpow_mul_half_pow (q : ℝ) :
    Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ q * (1 / 2 : ℝ) ^ m) := by
  have hgeom : Summable (fun m : ℕ ↦ (3 / 4 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let N : ℕ := ⌈q⌉₊
  have hratio : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ N * (2 / 3 : ℝ) ^ m) atTop (nhds 0) := by
    have hpow : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ N * ((3 / 2 : ℝ) ^ m)⁻¹) atTop (nhds 0) := by
      have h1 := tendsto_pow_const_div_const_pow_of_one_lt N (show (1 : ℝ) < 3 / 2 by norm_num)
      have h2 := h1.comp (tendsto_add_atTop_nat 1)
      have h3 : (fun m : ℕ ↦ ((m : ℝ) + 1) ^ N * ((3 / 2 : ℝ) ^ m)⁻¹) =
          fun m ↦ (3 / 2 : ℝ) * (((m + 1 : ℕ) : ℝ) ^ N / (3 / 2 : ℝ) ^ (m + 1)) := by
        ext m; push_cast; rw [pow_succ]; field_simp
      rw [h3]; simpa using h2.const_mul (3 / 2 : ℝ)
    refine hpow.congr fun m ↦ ?_
    rw [← inv_pow]; norm_num
  obtain ⟨M, hM⟩ := (hratio.eventually (Iio_mem_nhds zero_lt_one)).exists_forall_of_atTop
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
    (hgeom.mul_left (max (1 : ℝ) ((M + 1 : ℝ) ^ N)))
  by_cases hm : M ≤ m
  · have hlt : ((m : ℝ) + 1) ^ N * (2 / 3 : ℝ) ^ m < 1 := hM m hm
    have hqN : ((m : ℝ) + 1) ^ q ≤ ((m : ℝ) + 1) ^ N := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil q)
    have hmul_le : ((m : ℝ) + 1) ^ q * (1 / 2 : ℝ) ^ m ≤ (3 / 4 : ℝ) ^ m := by
      have hsplit : (1 / 2 : ℝ) ^ m = (2 / 3 : ℝ) ^ m * (3 / 4 : ℝ) ^ m := by
        rw [← mul_pow]; norm_num
      rw [hsplit, ← mul_assoc]
      calc ((m : ℝ) + 1) ^ q * (2 / 3 : ℝ) ^ m * (3 / 4 : ℝ) ^ m
          ≤ ((m : ℝ) + 1) ^ N * (2 / 3 : ℝ) ^ m * (3 / 4 : ℝ) ^ m := by gcongr
        _ ≤ 1 * (3 / 4 : ℝ) ^ m := by gcongr
        _ = (3 / 4 : ℝ) ^ m := one_mul _
    exact hmul_le.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · push Not at hm
    have hqN : ((m : ℝ) + 1) ^ q ≤ (M + 1 : ℝ) ^ N := by
      calc ((m : ℝ) + 1) ^ q ≤ ((m : ℝ) + 1) ^ (N : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil q)
        _ = ((m : ℝ) + 1) ^ N := Real.rpow_natCast _ _
        _ ≤ (M + 1 : ℝ) ^ N := by gcongr
    have h12 : (1 / 2 : ℝ) ^ m ≤ (3 / 4 : ℝ) ^ m :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) m
    calc ((m : ℝ) + 1) ^ q * (1 / 2 : ℝ) ^ m
        ≤ (M + 1 : ℝ) ^ N * (3 / 4 : ℝ) ^ m := mul_le_mul hqN h12 (by positivity) (by positivity)
      _ ≤ max (1 : ℝ) ((M + 1 : ℝ) ^ N) * (3 / 4 : ℝ) ^ m := by gcongr; exact le_max_right _ _

/-- Uniform $L^q$ ($q \ge 1$) exit-time moment bound on Euclidean balls $B(c, R)$ for Brownian
($\alpha = 2$) exit-time processes: there exists $C(d, q) > 0$ independent of center $c$, radius
$R > 0$, and starting point $y \in \mathbb{R}^d$ such that
$\int_\Omega \tau_{B(c, R)}^q\,d\mathbb{P}_y \le \mathrm{ofReal}(C R^{2 q})$. -/
theorem IsIsotropicStableExitProcess.lintegral_exitTime_ball_rpow_le
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {subDensity : ℝ → ℝ → ℝ} {prob : EuclideanSpace ℝ (Fin d) → Measure Ω}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    {exitTime : Set (EuclideanSpace ℝ (Fin d)) → Ω → ℝ≥0∞}
    (hsys : IsIsotropicStableExitProcess α p pD subDensity prob X exitTime) (hα : α = 2)
    {q : ℝ} (hq : 1 ≤ q) :
    ∃ C > 0, ∀ (c : EuclideanSpace ℝ (Fin d)) {R : ℝ}, 0 < R →
      ∀ y : EuclideanSpace ℝ (Fin d),
        ∫⁻ ω, exitTime (Metric.ball c R) ω ^ q ∂(prob y) ≤
          ENNReal.ofReal (C * R ^ (2 * q)) := by
  let K := max (1 : ℝ) ((2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ 2)
  have hK : 0 < K := ball_step_const_pos d
  let S : ℝ := ∑' m : ℕ, ((m : ℝ) + 1) ^ q * (1 / 2 : ℝ) ^ m
  have hsum : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ q * (1 / 2 : ℝ) ^ m) :=
    summable_rpow_mul_half_pow q
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < ((0 : ℕ) : ℝ) + 1 ^ q * (1 / 2) ^ 0)
      (by
        have h0 : ((0 : ℕ) : ℝ) + 1 ^ q * (1 / 2 : ℝ) ^ 0 =
            (((0 : ℕ) : ℝ) + 1) ^ q * (1 / 2 : ℝ) ^ 0 := by simp
        rw [h0]
        exact hsum.le_tsum 0 fun m _ ↦ by positivity)
  refine ⟨K ^ q * S, by positivity, fun c {R} hR y ↦ ?_⟩
  let t₀ : ℝ := K * R ^ 2
  have ht₀ : 0 < t₀ := by positivity
  set τ := exitTime (Metric.ball c R)
  have hτ_m : Measurable τ := hsys.measurable_exitTime Metric.isOpen_ball
  let E : ℕ → Set Ω := fun m ↦
    {ω | ENNReal.ofReal ((m : ℝ) * t₀) < τ ω ∧ τ ω ≤ ENNReal.ofReal (((m : ℝ) + 1) * t₀)}
  have hE_m : ∀ m, MeasurableSet (E m) := fun m ↦
    (measurableSet_lt measurable_const hτ_m).inter (measurableSet_le hτ_m measurable_const)
  have hpw : ∀ᵐ ω ∂(prob y), τ ω ^ q ≤
      ∑' m : ℕ, (E m).indicator (fun _ ↦ ENNReal.ofReal ((((m : ℝ) + 1) * t₀) ^ q)) ω := by
    filter_upwards [hsys.ae_exitTime_lt_top Metric.isOpen_ball Metric.isBounded_ball y] with ω hfin
    have hfin' : τ ω ≠ ⊤ := hfin.ne
    rcases eq_or_ne (τ ω) 0 with h0 | hne
    · rw [h0, ENNReal.zero_rpow_of_pos (by linarith)]; exact bot_le
    · have hpos : 0 < (τ ω).toReal := ENNReal.toReal_pos hne hfin'
      let m : ℕ := ⌈(τ ω).toReal / t₀⌉₊ - 1
      have hceil_pos : 1 ≤ ⌈(τ ω).toReal / t₀⌉₊ := Nat.one_le_iff_ne_zero.mpr <| by
        intro hc
        have hle := Nat.le_ceil ((τ ω).toReal / t₀)
        rw [hc, Nat.cast_zero] at hle
        exact not_le.mpr (div_pos hpos ht₀) hle
      have hm_lt : (m : ℝ) * t₀ < (τ ω).toReal := by
        have h1 : (m : ℝ) < (τ ω).toReal / t₀ := by
          have : m < ⌈(τ ω).toReal / t₀⌉₊ := Nat.sub_lt hceil_pos zero_lt_one
          exact Nat.lt_ceil.mp this
        exact (lt_div_iff₀ ht₀).mp h1
      have hm_le : (τ ω).toReal ≤ ((m : ℝ) + 1) * t₀ := by
        have h1 : (τ ω).toReal / t₀ ≤ (m : ℝ) + 1 := by
          have : (m : ℝ) + 1 = (⌈(τ ω).toReal / t₀⌉₊ : ℝ) := by
            have := Nat.sub_add_cancel hceil_pos
            exact_mod_cast this
          rw [this]; exact Nat.le_ceil _
        exact (div_le_iff₀ ht₀).mp h1
      have hmem : ω ∈ E m := by
        refine ⟨?_, ?_⟩
        · rw [← ENNReal.ofReal_toReal hfin']
          exact ENNReal.ofReal_lt_ofReal_iff hpos |>.mpr hm_lt
        · rw [← ENNReal.ofReal_toReal hfin']
          exact ENNReal.ofReal_le_ofReal hm_le
      calc τ ω ^ q
          ≤ ENNReal.ofReal (((m : ℝ) + 1) * t₀) ^ q := ENNReal.rpow_le_rpow hmem.2 (by linarith)
        _ = ENNReal.ofReal ((((m : ℝ) + 1) * t₀) ^ q) :=
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)
        _ = (E m).indicator (fun _ ↦ ENNReal.ofReal ((((m : ℝ) + 1) * t₀) ^ q)) ω := by
            rw [Set.indicator_of_mem hmem]
        _ ≤ ∑' k : ℕ, (E k).indicator (fun _ ↦ ENNReal.ofReal ((((k : ℝ) + 1) * t₀) ^ q)) ω :=
            le_tsum (fun k ↦ (E k).indicator
              (fun _ ↦ ENNReal.ofReal ((((k : ℝ) + 1) * t₀) ^ q)) ω) m
  calc ∫⁻ ω, τ ω ^ q ∂(prob y)
      ≤ ∫⁻ ω, ∑' m : ℕ,
          (E m).indicator (fun _ ↦ ENNReal.ofReal ((((m : ℝ) + 1) * t₀) ^ q)) ω ∂(prob y) :=
        lintegral_mono_ae hpw
    _ = ∑' m : ℕ, ∫⁻ ω,
          (E m).indicator (fun _ ↦ ENNReal.ofReal ((((m : ℝ) + 1) * t₀) ^ q)) ω ∂(prob y) :=
        lintegral_tsum fun m ↦ (measurable_const.indicator (hE_m m)).aemeasurable
    _ = ∑' m : ℕ, ENNReal.ofReal ((((m : ℝ) + 1) * t₀) ^ q) * (prob y) (E m) := by
        congr 1; ext m; rw [lintegral_indicator (hE_m m), setLIntegral_const]
    _ ≤ ∑' m : ℕ, ENNReal.ofReal ((((m : ℝ) + 1) * t₀) ^ q) *
          ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
        refine tsum_le_tsum fun m ↦ mul_le_mul_right ?_ _
        refine (measure_mono (show E m ⊆ {ω | ENNReal.ofReal ((m : ℝ) * t₀) < τ ω} from
          fun _ hω ↦ hω.1)).trans ?_
        exact survivalProb_ball_le_half_pow hsys hα c hR m y
    _ = ∑' m : ℕ, ENNReal.ofReal (t₀ ^ q * (((m : ℝ) + 1) ^ q * (1 / 2 : ℝ) ^ m)) := by
        congr 1; ext m
        rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by positivity) ht₀.le]
        congr 1; ring
    _ = ENNReal.ofReal (∑' m : ℕ, t₀ ^ q * (((m : ℝ) + 1) ^ q * (1 / 2 : ℝ) ^ m)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) (hsum.mul_left (t₀ ^ q))).symm
    _ = ENNReal.ofReal (K ^ q * S * R ^ (2 * q)) := by
        rw [tsum_mul_left]
        congr 1
        have ht₀_pow : t₀ ^ q = K ^ q * R ^ (2 * q) := by
          simp only [t₀]
          rw [Real.mul_rpow hK.le (sq_nonneg R), ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le]
          simp
        rw [ht₀_pow]; ring

end ProbabilityTheory
