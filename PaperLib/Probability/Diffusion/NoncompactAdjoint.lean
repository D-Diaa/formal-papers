module

public import PaperLib.Probability.Diffusion.Generator
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Non-Compact Generator-Adjoint Vanishing and Cutoff-Commutator Criteria

On a compact state space, an invariant probability measure $m$ of a Markov diffusion with generator
$L$ automatically satisfies $\int L F\,\mathrm{d}m = 0$ for every smooth observable $F$. On a
non-compact state space, integrability $F, L F \in L^1(m)$ together with compactly supported
stationarity $\int L\varphi\,\mathrm{d}m = 0$ ($\varphi \in C_c^2$) does **not** suffice to force
$\int L F\,\mathrm{d}m = 0$, because probability flux can escape to infinity or an open boundary.

This module establishes two general non-compact criteria guaranteeing $\int_E L F\,\mathrm{d}m = 0$:
1. **Stopped-process uniform integrability and Lyapunov generator-adjoint vanishing**
   (`StoppedLyapunovAdjoint`): asymptotic tail domination, stopped exponential Grönwall bounds,
   stopped uniform integrability, the $m$-a.e. unstopped Dynkin identity, and generator-adjoint
   vanishing for observables dominated at infinity by a Lyapunov function $V$.
2. **Cutoff-commutator and carré du champ criteria** (`CutoffCommutatorAdjoint`): exact commutator
   identity $[L, \chi] F = F\,L\chi + 2\,\Gamma_L(\chi, F)$, cutoff-commutator generator-adjoint
   vanishing, finite-energy carré du champ vanishing via Cauchy–Schwarz and Young's inequality, and
   pointwise local-regularity formulas for `ProbabilityTheory.diffusionGenerator`.

Unbounded Gaussian / Ornstein–Uhlenbeck witnesses and the radial Ornstein–Uhlenbeck / Rayleigh
logarithmic sharpness counterexample live in `PaperLib.Probability.Diffusion.RayleighSharpness`.

## Main declarations

* `ProbabilityTheory.lyapunov_domination_iff_tendsto_div_zero`,
  `ProbabilityTheory.stopped_lyapunov_integral_le_exp_mul`,
  `ProbabilityTheory.stopped_lyapunov_integral_le_exp_mul_prob`,
  `ProbabilityTheory.tendsto_stopped_integral_of_lyapunov`,
  `ProbabilityTheory.tendsto_stopped_setIntegral_Ioc`,
  `ProbabilityTheory.ae_dynkin_formula_of_stopped_lyapunov`,
  `ProbabilityTheory.integral_eq_zero_of_stopped_lyapunov`,
  `ProbabilityTheory.integral_eq_zero_of_stopped_supermartingale_lyapunov`.
* `ProbabilityTheory.cutoff_commutator_eq_carreDuChamp`,
  `ProbabilityTheory.integral_eq_zero_of_cutoff_commutator`,
  `ProbabilityTheory.integral_eq_zero_of_carreDuChamp_cutoff`,
  `ProbabilityTheory.bilinearCarreDuChamp_diffusionGenerator_of_nhds`,
  `ProbabilityTheory.abs_bilinearCarreDuChamp_diffusionGenerator_le`.
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory

section StoppedLyapunovAdjoint

/-- For an observable $F : E \to \mathbb{R}$ and a strictly positive Lyapunov function
$V : E \to \mathbb{R}$, asymptotic vanishing $|F(y)| / V(y) \to 0$ as $|F(y)| \to \infty$ is
equivalent to uniform tail domination: for every $\varepsilon > 0$, there exists $c \ge 0$ such
that $c \le |F(y)|$ implies $|F(y)| \le \varepsilon V(y)$. -/
theorem lyapunov_domination_iff_tendsto_div_zero {E : Type*} {F V : E → ℝ}
    (hV_pos : ∀ y, 0 < V y) :
    Tendsto (fun y ↦ |F y| / V y) (Filter.comap (fun y ↦ |F y|) atTop) (𝓝 0) ↔
      ∀ ε > 0, ∃ c ≥ 0, ∀ y, c ≤ |F y| → |F y| ≤ ε * V y := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    have hev := h ε hε
    rw [Filter.eventually_comap, Filter.eventually_atTop] at hev
    obtain ⟨c₀, hc₀⟩ := hev
    refine ⟨max c₀ 0, le_max_right _ _, fun y hy ↦ ?_⟩
    have hdist : dist (|F y| / V y) 0 < ε := hc₀ (|F y|) ((le_max_left c₀ 0).trans hy) y rfl
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (hV_pos y).le),
      div_lt_iff₀ (hV_pos y)] at hdist
    exact hdist.le
  · intro h ε hε
    obtain ⟨c, _, hc⟩ := h (ε / 2) (half_pos hε)
    rw [Filter.eventually_comap, Filter.eventually_atTop]
    refine ⟨c, fun r hr y hy_eq ↦ ?_⟩
    subst hy_eq
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (hV_pos y).le),
      div_lt_iff₀ (hV_pos y)]
    exact (hc y hr).trans_lt (mul_lt_mul_of_pos_right (half_lt_self hε) (hV_pos y))

/-- Stopped exponential Grönwall bound for a nonnegative Lyapunov function $V$: if
$L V(y) \le k V(y)$ ($k \in \mathbb{R}$), $0 \le t$, $0 \le \delta$ a.e. on a finite measure space
$(\Omega, P)$, and $e^{-k(t \wedge \delta)} V(X_{t \wedge \delta})$ satisfies the stopped
supermartingale inequality started from $x$, then
$\int_\Omega V(X_{t \wedge \delta})\,\mathrm{d}P \le e^{\max(k, 0) t} P(\Omega) V(x)$. -/
theorem stopped_lyapunov_integral_le_exp_mul {E Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ → Ω → E} {L : (E → ℝ) → E → ℝ}
    {V : E → ℝ} {k t : ℝ} {x : E} {δ : Ω → ℝ}
    (ht : 0 ≤ t) (hV_nn : ∀ y, 0 ≤ V y) (hLV : ∀ y, L V y ≤ k * V y)
    (hδ_nn : ∀ᵐ ω ∂P, 0 ≤ δ ω)
    (hV_int : Integrable (fun ω ↦ V (X (min t (δ ω)) ω)) P)
    (h_disc_int : Integrable (fun ω ↦ Real.exp (-k * min t (δ ω)) * V (X (min t (δ ω)) ω)) P)
    (h_dynkin : ∫ ω, (Real.exp (-k * min t (δ ω)) * V (X (min t (δ ω)) ω) - V x) ∂P ≤
      ∫ ω, (∫ s in Ioc 0 (min t (δ ω)),
        Real.exp (-k * s) * (L V (X s ω) - k * V (X s ω))) ∂P) :
    ∫ ω, V (X (min t (δ ω)) ω) ∂P ≤ Real.exp (max k 0 * t) * (P.real univ * V x) := by
  have hrhs_nonpos : ∫ ω, (∫ s in Ioc 0 (min t (δ ω)),
      Real.exp (-k * s) * (L V (X s ω) - k * V (X s ω))) ∂P ≤ 0 :=
    integral_nonpos_of_ae (ae_of_all _ fun _ ↦ setIntegral_nonpos measurableSet_Ioc fun _ _ ↦
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (hLV _)))
  have hsub_eq : ∫ ω, (Real.exp (-k * min t (δ ω)) * V (X (min t (δ ω)) ω) - V x) ∂P =
      ∫ ω, Real.exp (-k * min t (δ ω)) * V (X (min t (δ ω)) ω) ∂P - P.real univ * V x := by
    rw [integral_sub h_disc_int (integrable_const (V x)), integral_const, smul_eq_mul]
  have hdisc_le : ∫ ω, Real.exp (-k * min t (δ ω)) * V (X (min t (δ ω)) ω) ∂P ≤
      P.real univ * V x := by linarith
  have hpt : ∀ᵐ ω ∂P, V (X (min t (δ ω)) ω) ≤
      Real.exp (max k 0 * t) * (Real.exp (-k * min t (δ ω)) * V (X (min t (δ ω)) ω)) := by
    filter_upwards [hδ_nn] with ω hδω
    have hτ_nn : 0 ≤ min t (δ ω) := le_min ht hδω
    have hτ_le : min t (δ ω) ≤ t := min_le_left _ _
    have hexp_ge : 1 ≤ Real.exp (max k 0 * t + -k * min t (δ ω)) := by
      rw [Real.one_le_exp_iff]
      by_cases hk : 0 ≤ k
      · rw [max_eq_left hk]; nlinarith
      · push Not at hk; rw [max_eq_right hk.le]; nlinarith
    calc V (X (min t (δ ω)) ω) = 1 * V (X (min t (δ ω)) ω) := (one_mul _).symm
      _ ≤ Real.exp (max k 0 * t + -k * min t (δ ω)) * V (X (min t (δ ω)) ω) :=
          mul_le_mul_of_nonneg_right hexp_ge (hV_nn _)
      _ = Real.exp (max k 0 * t) * (Real.exp (-k * min t (δ ω)) * V (X (min t (δ ω)) ω)) := by
          rw [Real.exp_add, mul_assoc]
  exact (integral_mono_ae hV_int (h_disc_int.const_mul _) hpt).trans
    ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hdisc_le (Real.exp_nonneg _)))

/-- Probability-measure specialization of `ProbabilityTheory.stopped_lyapunov_integral_le_exp_mul`:
under $L V \le k V$, $\mathbb{E}[V(X_{t \wedge \delta})] \le e^{\max(k, 0) t} V(x)$. -/
lemma stopped_lyapunov_integral_le_exp_mul_prob {E Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → E} {L : (E → ℝ) → E → ℝ}
    {V : E → ℝ} {k t : ℝ} {x : E} {δ : Ω → ℝ}
    (ht : 0 ≤ t) (hV_nn : ∀ y, 0 ≤ V y) (hLV : ∀ y, L V y ≤ k * V y) (hδ_nn : ∀ᵐ ω ∂P, 0 ≤ δ ω)
    (hV_int : Integrable (fun ω ↦ V (X (min t (δ ω)) ω)) P)
    (h_disc_int : Integrable (fun ω ↦ Real.exp (-k * min t (δ ω)) * V (X (min t (δ ω)) ω)) P)
    (h_dynkin : ∫ ω, Real.exp (-k * min t (δ ω)) * V (X (min t (δ ω)) ω) ∂P - V x ≤
      ∫ ω, (∫ s in Ioc 0 (min t (δ ω)),
        Real.exp (-k * s) * (L V (X s ω) - k * V (X s ω))) ∂P) :
    ∫ ω, V (X (min t (δ ω)) ω) ∂P ≤ Real.exp (max k 0 * t) * V x := by
  have h_dynkin' : ∫ ω, (Real.exp (-k * min t (δ ω)) * V (X (min t (δ ω)) ω) - V x) ∂P ≤
      ∫ ω, (∫ s in Ioc 0 (min t (δ ω)),
        Real.exp (-k * s) * (L V (X s ω) - k * V (X s ω))) ∂P := by
    rwa [integral_sub h_disc_int (integrable_const (V x)), integral_const, probReal_univ, one_smul]
  simpa [probReal_univ] using
    stopped_lyapunov_integral_le_exp_mul ht hV_nn hLV hδ_nn hV_int h_disc_int h_dynkin'

/-- Uniform-integrability limit for stopped observables controlled by a Lyapunov function $V \ge 0$
on a finite measure space $(\Omega, P)$: if $|F|$ is asymptotically dominated by $V$,
$\int_\Omega V(X_{t \wedge \delta_n})\,\mathrm{d}P \le B$ uniformly in $n$, and
$F(X_{t \wedge \delta_n}) \to F(X_t)$ $P$-a.e., then $F(X_t) \in L^1(P)$ and
$\int_\Omega F(X_{t \wedge \delta_n})\,\mathrm{d}P \to \int_\Omega F(X_t)\,\mathrm{d}P$. -/
theorem tendsto_stopped_integral_of_lyapunov {E Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℝ → Ω → E} {F V : E → ℝ}
    {t B : ℝ} {δ : ℕ → Ω → ℝ} (hV_nn : ∀ y, 0 ≤ V y)
    (hdom : ∀ ε > 0, ∃ c ≥ 0, ∀ y, c ≤ |F y| → |F y| ≤ ε * V y)
    (hV_int : ∀ n, Integrable (fun ω ↦ V (X (min t (δ n ω)) ω)) P)
    (hV_bound : ∀ n, ∫ ω, V (X (min t (δ n ω)) ω) ∂P ≤ B)
    (hF_meas : ∀ n, AEStronglyMeasurable (fun ω ↦ F (X (min t (δ n ω)) ω)) P)
    (hF_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ F (X (min t (δ n ω)) ω)) atTop (𝓝 (F (X t ω)))) :
    Integrable (fun ω ↦ F (X t ω)) P ∧
      Tendsto (fun n ↦ ∫ ω, F (X (min t (δ n ω)) ω) ∂P) atTop (𝓝 (∫ ω, F (X t ω) ∂P)) := by
  let f : ℕ → Ω → ℝ := fun n ω ↦ F (X (min t (δ n ω)) ω)
  let f_lim : Ω → ℝ := fun ω ↦ F (X t ω)
  let g : ℕ → Ω → ℝ := fun n ω ↦ V (X (min t (δ n ω)) ω)
  have hB_nn : 0 ≤ B := (integral_nonneg fun _ ↦ hV_nn _).trans (hV_bound 0)
  obtain ⟨c₁, hc₁_nn, hc₁⟩ := hdom 1 zero_lt_one
  have hfn_le_c1 : ∀ n ω, |f n ω| ≤ c₁ + g n ω := fun n ω ↦ by
    by_cases hlt : |f n ω| < c₁
    · linarith [hV_nn (X (min t (δ n ω)) ω)]
    · push Not at hlt; linarith [hc₁ (X (min t (δ n ω)) ω) hlt]
  have hfn_int : ∀ n, Integrable (f n) P := fun n ↦
    ((integrable_const c₁).add (hV_int n)).mono' (hF_meas n)
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hfn_le_c1 n ω)
  have hflim_meas : AEStronglyMeasurable f_lim P :=
    aestronglyMeasurable_of_tendsto_ae atTop hF_meas hF_lim
  have hflim_int : Integrable f_lim P := by
    refine ⟨hflim_meas, ?_⟩
    rw [HasFiniteIntegral]
    have hfatou : ∫⁻ ω, ‖f_lim ω‖ₑ ∂P ≤ liminf (fun n ↦ ∫⁻ ω, ‖f n ω‖ₑ ∂P) atTop :=
      (lintegral_mono_ae (hF_lim.mono fun _ hω ↦ le_of_eq hω.eNorm.liminf_eq.symm)).trans
        (lintegral_liminf_le' fun n ↦ (hF_meas n).eNorm)
    have hunif : ∀ n, ∫⁻ ω, ‖f n ω‖ₑ ∂P ≤ ENNReal.ofReal (c₁ * P.real univ + B) := fun n ↦ by
      have h1 : ∫⁻ ω, ‖f n ω‖ₑ ∂P ≤ ∫⁻ ω, ENNReal.ofReal (c₁ + g n ω) ∂P :=
        lintegral_mono fun ω ↦ by
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hfn_le_c1 n ω)
      have h2 := (ofReal_integral_eq_lintegral_ofReal ((integrable_const c₁).add (hV_int n))
        (ae_of_all _ fun _ ↦ add_nonneg hc₁_nn (hV_nn _))).symm
      have h3 : ∫ ω, (c₁ + g n ω) ∂P ≤ c₁ * P.real univ + B := by
        rw [integral_add (integrable_const c₁) (hV_int n), integral_const, smul_eq_mul,
          mul_comm (P.real univ) c₁]
        exact add_le_add le_rfl (hV_bound n)
      exact h1.trans (h2.trans_le (ENNReal.ofReal_le_ofReal h3))
    exact (hfatou.trans (liminf_le_of_frequently_le'
      (Eventually.frequently (Eventually.of_forall hunif)))).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hflim_int, ?_⟩
  let clamp : ℝ → ℝ → ℝ := fun c r ↦ max (-c) (min c r)
  have hclamp_cont : ∀ c, Continuous (clamp c) := fun _ ↦
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_abs : ∀ {c : ℝ}, 0 ≤ c → ∀ r, |clamp c r| ≤ c := fun hc _ ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_err : ∀ {c : ℝ}, 0 ≤ c → ∀ r, |r - clamp c r| ≤ |r| := fun {c} hc r ↦ by
    dsimp only [clamp]
    by_cases h1 : r < -c
    · rw [min_eq_right (by linarith), max_eq_left h1.le,
        abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
    · push Not at h1
      by_cases h2 : c < r
      · rw [min_eq_left h2.le, max_eq_right (by linarith),
          abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
      · push Not at h2
        rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]; exact abs_nonneg r
  have hclamp_zero : ∀ {c r : ℝ}, |r| ≤ c → r - clamp c r = 0 := fun hr ↦ by
    dsimp only [clamp]; rw [abs_le] at hr; rw [min_eq_right hr.2, max_eq_right hr.1, sub_self]
  have htail_lim : Tendsto (fun k : ℕ ↦ ∫ ω, |f_lim ω - clamp (k : ℝ) (f_lim ω)| ∂P)
      atTop (𝓝 0) := by
    rw [← integral_zero Ω ℝ (μ := P)]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ |f_lim ω|)
      (fun k ↦ continuous_abs.comp_aestronglyMeasurable
        (hflim_meas.sub ((hclamp_cont k).comp_aestronglyMeasurable hflim_meas))) hflim_int.abs
      (fun k ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_abs]; exact hclamp_err (Nat.cast_nonneg k) (f_lim ω))
      (ae_of_all _ fun ω ↦ tendsto_const_nhds.congr'
        ((eventually_ge_atTop (Nat.ceil |f_lim ω|)).mono fun k hk ↦ by
          dsimp only; rw [hclamp_zero ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk)), abs_zero]))
  rw [Metric.tendsto_atTop]; intro η hη
  set ε : ℝ := η / (4 * (B + 1))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨c₀, _, hc₀⟩ := hdom ε hε_pos
  rw [Metric.tendsto_atTop] at htail_lim
  obtain ⟨K₀, hK₀⟩ := htail_lim (η / 3) (by positivity)
  set c : ℝ := ((max K₀ (Nat.ceil c₀) : ℕ) : ℝ)
  have hc_nn : 0 ≤ c := Nat.cast_nonneg _
  have hc_ge_c0 : c₀ ≤ c := (Nat.le_ceil c₀).trans (Nat.cast_le.mpr (le_max_right K₀ _))
  have htail_flim : ∫ ω, |f_lim ω - clamp c (f_lim ω)| ∂P < η / 3 := by
    have h := hK₀ (max K₀ (Nat.ceil c₀)) (le_max_left _ _)
    rwa [dist_zero_right, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at h
  have hclamp_fn_int : ∀ n, Integrable (fun ω ↦ clamp c (f n ω)) P := fun n ↦
    (integrable_const c).mono' ((hclamp_cont c).comp_aestronglyMeasurable (hF_meas n))
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hclamp_abs hc_nn (f n ω))
  have hclamp_flim_int : Integrable (fun ω ↦ clamp c (f_lim ω)) P :=
    (integrable_const c).mono' ((hclamp_cont c).comp_aestronglyMeasurable hflim_meas)
      (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hclamp_abs hc_nn (f_lim ω))
  have htail_fn : ∀ n, ∫ ω, |f n ω - clamp c (f n ω)| ∂P < η / 3 := fun n ↦ by
    have hpt : ∀ ω, |f n ω - clamp c (f n ω)| ≤ ε * g n ω := fun ω ↦ by
      by_cases hlt : |f n ω| < c
      · rw [hclamp_zero hlt.le, abs_zero]; exact mul_nonneg hε_pos.le (hV_nn _)
      · push Not at hlt; exact (hclamp_err hc_nn _).trans (hc₀ _ (hc_ge_c0.trans hlt))
    refine ((integral_mono ((hfn_int n).sub (hclamp_fn_int n)).abs ((hV_int n).const_mul ε)
      hpt).trans ((integral_const_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (hV_bound n) hε_pos.le))).trans_lt ?_
    dsimp only [ε]
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) zero_lt_three]; nlinarith
  have hclamp_tend : Tendsto (fun n ↦ ∫ ω, clamp c (f n ω) ∂P) atTop
      (𝓝 (∫ ω, clamp c (f_lim ω) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ c)
      (fun n ↦ (hclamp_cont c).comp_aestronglyMeasurable (hF_meas n)) (integrable_const c)
      (fun n ↦ ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hclamp_abs hc_nn (f n ω))
      (hF_lim.mono fun _ hω ↦ (hclamp_cont c).continuousAt.tendsto.comp hω)
  rw [Metric.tendsto_atTop] at hclamp_tend
  obtain ⟨N, hN⟩ := hclamp_tend (η / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hmid := hN n hn; rw [Real.dist_eq] at hmid ⊢
  have hb1 := abs_integral_le_integral_abs.trans_lt (htail_fn n)
  have hb2 := abs_integral_le_integral_abs.trans_lt htail_flim
  rw [show ∫ ω, f n ω ∂P - ∫ ω, f_lim ω ∂P = ∫ ω, (f n ω - clamp c (f n ω)) ∂P +
      (∫ ω, clamp c (f n ω) ∂P - ∫ ω, clamp c (f_lim ω) ∂P) - ∫ ω, (f_lim ω - clamp c (f_lim ω)) ∂P
      by rw [integral_sub (hfn_int n) (hclamp_fn_int n),
        integral_sub hflim_int hclamp_flim_int]; ring]
  exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans_lt (by linarith)

/-- Dominated convergence for stopped pathwise time integrals over $(0, t \wedge \delta_n(\omega)]$:
if $\omega \mapsto \int_0^t |g(s, \omega)|\,\mathrm{d}s$ is $P$-integrable on an $s$-finite measure
space $(\Omega, P)$ and $0 \le \delta_n(\omega)$ satisfies $\min(t, \delta_n(\omega)) \to t$
`P`-almost everywhere, then
`∫ ω, (∫ s in Ioc 0 (min t (δ n ω)), g s ω) ∂P → ∫ ω, (∫ s in Ioc 0 t, g s ω) ∂P`. -/
theorem tendsto_stopped_setIntegral_Ioc {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {g : ℝ → Ω → ℝ} {t : ℝ} {δ : ℕ → Ω → ℝ} (_ht : 0 ≤ t)
    (hg_meas : AEStronglyMeasurable (Function.uncurry g) ((volume.restrict (Ioc 0 t)).prod P))
    (hδ_meas : ∀ n, AEMeasurable (δ n) P)
    (h_abs_int : Integrable (fun ω ↦ ∫ s in Ioc 0 t, |g s ω|) P)
    (h_slice_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ g s ω) (Ioc 0 t) volume)
    (hδ_nn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ δ n ω)
    (hδ_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ min t (δ n ω)) atTop (𝓝 t)) :
    Tendsto (fun n ↦ ∫ ω, (∫ s in Ioc 0 (min t (δ n ω)), g s ω) ∂P) atTop
      (𝓝 (∫ ω, (∫ s in Ioc 0 t, g s ω) ∂P)) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 t)
  let G : ℕ → ℝ × Ω → ℝ := fun n p ↦ if p.1 ≤ min t (δ n p.2) then g p.1 p.2 else 0
  have hG_meas : ∀ n, AEStronglyMeasurable (G n) (ν.prod P) := fun n ↦ by
    have h_ind_meas : AEMeasurable (fun p : ℝ × Ω ↦ min t (δ n p.2) - p.1) (ν.prod P) :=
      (aemeasurable_const.min ((hδ_meas n).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).sub measurable_fst.aemeasurable
    have h_eq : G n = fun p ↦ (Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ))
        (min t (δ n p.2) - p.1) * Function.uncurry g p := by
      ext ⟨s, ω⟩; dsimp only [G, Function.uncurry]; split_ifs with hle
      · rw [indicator_of_mem (sub_nonneg.mpr hle), one_mul]
      · rw [indicator_of_notMem (fun hm ↦ hle (sub_nonneg.mp hm)), zero_mul]
    rw [h_eq]
    exact ((stronglyMeasurable_const.indicator measurableSet_Ici).aestronglyMeasurable
      |>.comp_aemeasurable h_ind_meas).mul hg_meas
  have h_eq_fn : ∀ n, (fun ω ↦ ∫ s in Ioc 0 (min t (δ n ω)), g s ω) =ᵐ[P]
      fun ω ↦ ∫ s, G n (s, ω) ∂ν := fun n ↦ by
    filter_upwards [hδ_nn n] with ω _
    rw [← inter_eq_self_of_subset_right (Ioc_subset_Ioc_right (min_le_left t (δ n ω))),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    dsimp only [G]; split_ifs with hle
    · exact Set.indicator_of_mem (s := Ioc 0 (min t (δ n ω))) ⟨hs.1, hle⟩ (fun s ↦ g s ω)
    · exact Set.indicator_of_notMem (s := Ioc 0 (min t (δ n ω)))
        (fun hm ↦ hle hm.2) (fun s ↦ g s ω)
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ ∫ s in Ioc 0 t, |g s ω|)
    (fun n ↦ (((hG_meas n).prod_swap).integral_prod_right').congr (h_eq_fn n).symm)
    h_abs_int (fun n ↦ ?_) ?_
  · filter_upwards [hδ_nn n, h_slice_int] with ω _ hslice
    rw [Real.norm_eq_abs]
    exact abs_integral_le_integral_abs.trans (setIntegral_mono_set hslice.abs
      (ae_of_all _ fun _ ↦ abs_nonneg _)
      (Eventually.of_forall (Ioc_subset_Ioc_right (min_le_left _ _))))
  · filter_upwards [ae_all_iff.mpr hδ_nn, hδ_lim, h_slice_int] with ω _ hlim hslice
    have hpt_eq : ∀ n, ∫ s in Ioc 0 (min t (δ n ω)), g s ω =
        ∫ s, (Ioc 0 (min t (δ n ω))).indicator (fun s ↦ g s ω) s ∂ν := fun n ↦ by
      rw [setIntegral_indicator measurableSet_Ioc,
        inter_eq_self_of_subset_right (Ioc_subset_Ioc_right (min_le_left _ _))]
    simp_rw [hpt_eq]
    have hne_t : ∀ᵐ s ∂ν, s ≠ t := by
      rw [ae_iff, show {a : ℝ | ¬a ≠ t} = {t} by ext; simp,
        Measure.restrict_apply' measurableSet_Ioc]
      exact measure_mono_null inter_subset_left Real.volume_singleton
    refine tendsto_integral_of_dominated_convergence (fun s ↦ |g s ω|)
      (fun _ ↦ hslice.aestronglyMeasurable.indicator measurableSet_Ioc) hslice.abs
      (fun n ↦ ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs]
        by_cases hm : s ∈ Ioc 0 (min t (δ n ω))
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, abs_zero]; exact abs_nonneg _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne_t] with s hs hs_ne
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim.eventually (Ioi_mem_nhds (lt_of_le_of_ne hs.2 hs_ne))] with n hn
    exact (Set.indicator_of_mem (s := Ioc 0 (min t (δ n ω))) ⟨hs.1, hn.le⟩ (fun s ↦ g s ω)).symm

private lemma integrable_uncurry_generator_comp_prod {E Ω : Type*} [MeasurableSpace E]
    [MeasurableSpace Ω] {P : Kernel E Ω} [IsMarkovKernel P] {m : Measure E} [IsFiniteMeasure m]
    {X : ℝ → Ω → E} {h : E → ℝ} {t : ℝ}
    (hX_meas : Measurable (Function.uncurry X))
    (hm_inv : ∀ s ∈ Ioc 0 t, (P ∘ₘ m).map (X s) = m) (hh : Integrable h m) :
    Integrable (fun p : ℝ × Ω ↦ h (X p.1 p.2)) ((volume.restrict (Ioc 0 t)).prod (P ∘ₘ m)) ∧
      (∀ᵐ x ∂m, AEStronglyMeasurable (fun p : ℝ × Ω ↦ h (X p.1 p.2))
        ((volume.restrict (Ioc 0 t)).prod (P x))) ∧
      (∀ᵐ x ∂m, ∀ᵐ ω ∂(P x), IntegrableOn (fun s ↦ h (X s ω)) (Ioc 0 t) volume) ∧
      (∀ᵐ x ∂m, Integrable (fun ω ↦ ∫ s in Ioc 0 t, |h (X s ω)|) (P x)) := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 t)
  let g₀ : E → ℝ := hh.1.mk h
  have hg₀_meas : Measurable g₀ := hh.1.stronglyMeasurable_mk.measurable
  let N : Set E := toMeasurable m {y | h y ≠ g₀ y}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable m _
  have hN_sub : {y | h y ≠ g₀ y} ⊆ N := subset_toMeasurable m _
  have hN_null : m N = 0 := by rw [measure_toMeasurable]; exact hh.1.ae_eq_mk
  let S : Set (ℝ × Ω) := {p | X p.1 p.2 ∈ N}
  have hS_meas : MeasurableSet S := hX_meas hN_meas
  have hS_bind_null : (ν.prod (P ∘ₘ m)) S = 0 := by
    rw [Measure.prod_apply hS_meas]
    refine (setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_).trans lintegral_zero
    have hXs : Measurable (X s) := hX_meas.comp (measurable_const.prodMk measurable_id)
    change (P ∘ₘ m) (X s ⁻¹' N) = 0
    rw [← Measure.map_apply hXs hN_meas, hm_inv s hs, hN_null]
  have hH0_meas : Measurable (fun p : ℝ × Ω ↦ g₀ (X p.1 p.2)) := hg₀_meas.comp hX_meas
  have hH0_int : Integrable (fun p : ℝ × Ω ↦ g₀ (X p.1 p.2)) (ν.prod (P ∘ₘ m)) := by
    refine ⟨hH0_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hH0_meas.eNorm.aemeasurable]
    have h_inner : ∀ s ∈ Ioc 0 t, ∫⁻ ω, ‖g₀ (X s ω)‖ₑ ∂(P ∘ₘ m) = ∫⁻ y, ‖h y‖ₑ ∂m := fun s hs ↦ by
      have hXs : Measurable (X s) := hX_meas.comp (measurable_const.prodMk measurable_id)
      rw [← lintegral_map hg₀_meas.eNorm hXs, hm_inv s hs]
      exact lintegral_congr_ae (hh.1.ae_eq_mk.symm.fun_comp (fun r ↦ ‖r‖ₑ))
    calc ∫⁻ s, ∫⁻ ω, ‖g₀ (X s ω)‖ₑ ∂(P ∘ₘ m) ∂ν
        = ∫⁻ _ in Ioc 0 t, (∫⁻ y, ‖h y‖ₑ ∂m) := setLIntegral_congr_fun measurableSet_Ioc h_inner
      _ = (∫⁻ y, ‖h y‖ₑ ∂m) * ν univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top hh.2 (measure_lt_top ν univ)
  have hae_bind : (fun p : ℝ × Ω ↦ h (X p.1 p.2)) =ᵐ[ν.prod (P ∘ₘ m)]
      fun p ↦ g₀ (X p.1 p.2) := by
    rw [EventuallyEq, ae_iff]
    exact measure_mono_null (fun _ hp ↦ hN_sub hp) hS_bind_null
  have hH_int : Integrable (fun p : ℝ × Ω ↦ h (X p.1 p.2)) (ν.prod (P ∘ₘ m)) :=
    hH0_int.congr hae_bind.symm
  have hS_symm : ∫⁻ ω, ν ((fun s ↦ (s, ω)) ⁻¹' S) ∂(P ∘ₘ m) = 0 := by
    rwa [← Measure.prod_apply_symm hS_meas]
  have h_ae_Px_S : ∀ᵐ x ∂m, ∀ᵐ ω ∂(P x), ν ((fun s ↦ (s, ω)) ⁻¹' S) = 0 :=
    Measure.ae_ae_of_ae_comp
      ((lintegral_eq_zero_iff (measurable_measure_prodMk_right hS_meas)).mp hS_symm)
  have h_ae_meas_Px : ∀ᵐ x ∂m,
      AEStronglyMeasurable (fun p : ℝ × Ω ↦ h (X p.1 p.2)) (ν.prod (P x)) := by
    filter_upwards [h_ae_Px_S] with x hx
    have hPx_S : (ν.prod (P x)) S = 0 := by
      rw [Measure.prod_apply_symm hS_meas]
      exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right hS_meas)).mpr hx
    have hae_x : (fun p : ℝ × Ω ↦ h (X p.1 p.2)) =ᵐ[ν.prod (P x)] fun p ↦ g₀ (X p.1 p.2) := by
      rw [EventuallyEq, ae_iff]; exact measure_mono_null (fun _ hp ↦ hN_sub hp) hPx_S
    exact hH0_meas.aestronglyMeasurable.congr hae_x.symm
  exact ⟨hH_int, h_ae_meas_Px, Measure.ae_ae_of_ae_comp hH_int.prod_left_ae,
    Measure.ae_integrable_of_integrable_comp
      (by simpa [Real.norm_eq_abs, ν] using hH_int.integral_norm_prod_right)⟩

/-- Unstopped Dynkin identity for $m$-almost every starting point $x \in E$ under Markov
invariance $(P \circ_m m) \circ X_s^{-1} = m$ ($s \in (0, t]$), integrability $L F \in L^1(m)$,
stopped Dynkin along $\delta_{x, n}$, and Lyapunov domination of $F$ by $V \ge 0$. -/
theorem ae_dynkin_formula_of_stopped_lyapunov {E Ω : Type*} [MeasurableSpace E]
    [MeasurableSpace Ω] {P : Kernel E Ω} [IsMarkovKernel P] {m : Measure E} [IsFiniteMeasure m]
    {X : ℝ → Ω → E} {L : (E → ℝ) → E → ℝ} {F V : E → ℝ} {δ : E → ℕ → Ω → ℝ} {t : ℝ}
    (ht : 0 < t) (hX_meas : Measurable (Function.uncurry X))
    (hm_inv : ∀ s ∈ Ioc 0 t, (P ∘ₘ m).map (X s) = m) (hLF : Integrable (L F) m)
    (hV_nn : ∀ y, 0 ≤ V y) (hdom : ∀ ε > 0, ∃ c ≥ 0, ∀ y, c ≤ |F y| → |F y| ≤ ε * V y)
    (h_stopped : ∀ᵐ x ∂m,
      (∀ n, AEMeasurable (δ x n) (P x)) ∧
      (∀ n, AEStronglyMeasurable (fun ω ↦ F (X (min t (δ x n ω)) ω)) (P x)) ∧
      (∀ n, ∫ ω, F (X (min t (δ x n ω)) ω) ∂(P x) - F x =
        ∫ ω, (∫ s in Ioc 0 (min t (δ x n ω)), L F (X s ω)) ∂(P x)) ∧
      (∃ B : ℝ, ∀ n, Integrable (fun ω ↦ V (X (min t (δ x n ω)) ω)) (P x) ∧
        ∫ ω, V (X (min t (δ x n ω)) ω) ∂(P x) ≤ B) ∧
      (∀ n, ∀ᵐ ω ∂(P x), 0 ≤ δ x n ω) ∧
      (∀ᵐ ω ∂(P x), Tendsto (fun n ↦ min t (δ x n ω)) atTop (𝓝 t)) ∧
      (∀ᵐ ω ∂(P x), Tendsto (fun n ↦ F (X (min t (δ x n ω)) ω)) atTop (𝓝 (F (X t ω))))) :
    ∀ᵐ x ∂m, Integrable (fun ω ↦ F (X t ω)) (P x) ∧
      (∫ ω, F (X t ω) ∂(P x)) - F x = ∫ ω, (∫ s in Ioc 0 t, L F (X s ω)) ∂(P x) := by
  obtain ⟨_, h_meas_Px, h_slice_Px, h_abs_Px⟩ :=
    integrable_uncurry_generator_comp_prod hX_meas hm_inv hLF
  filter_upwards [h_stopped, h_meas_Px, h_slice_Px, h_abs_Px] with x hx hmeas hsl habs
  obtain ⟨hδm, hFm, hdyn, ⟨B, hVB⟩, hδnn, hδlim, hFlim⟩ := hx
  obtain ⟨hFt_int, hlhs_tend⟩ := tendsto_stopped_integral_of_lyapunov hV_nn hdom
    (fun n ↦ (hVB n).1) (fun n ↦ (hVB n).2) hFm hFlim
  have hrhs_tend := tendsto_stopped_setIntegral_Ioc ht.le hmeas hδm habs hsl hδnn hδlim
  have hlhs_sub := hlhs_tend.sub_const (F x)
  rw [funext hdyn] at hlhs_sub
  exact ⟨hFt_int, tendsto_nhds_unique hlhs_sub hrhs_tend⟩

/-- **Non-Compact Stopped-Lyapunov Generator-Adjoint Vanishing Theorem**: let $m$ be a finite
invariant measure of a
Markov process $(P, X)$ on $E$ over $(0, t]$ ($t > 0$), let $F, L F \in L^1(m)$, and suppose
$F$ is asymptotically dominated at infinity by a nonnegative Lyapunov function $V$ along a
non-explosive stopping sequence $\delta_{x, n}$ satisfying stopped Dynkin's formula. Then
$\int_E (L F)(x)\,\mathrm{d}m(x) = 0$. -/
theorem integral_eq_zero_of_stopped_lyapunov {E Ω : Type*} [MeasurableSpace E]
    [MeasurableSpace Ω] {P : Kernel E Ω} [IsMarkovKernel P] {m : Measure E} [IsFiniteMeasure m]
    {X : ℝ → Ω → E} {L : (E → ℝ) → E → ℝ} {F V : E → ℝ} {δ : E → ℕ → Ω → ℝ} {t : ℝ}
    (ht : 0 < t) (hX_meas : Measurable (Function.uncurry X))
    (hm_inv : ∀ s ∈ Ioc 0 t, (P ∘ₘ m).map (X s) = m)
    (hF : Integrable F m) (hLF : Integrable (L F) m) (hV_nn : ∀ y, 0 ≤ V y)
    (hdom : ∀ ε > 0, ∃ c ≥ 0, ∀ y, c ≤ |F y| → |F y| ≤ ε * V y)
    (h_stopped : ∀ᵐ x ∂m,
      (∀ n, AEMeasurable (δ x n) (P x)) ∧
      (∀ n, AEStronglyMeasurable (fun ω ↦ F (X (min t (δ x n ω)) ω)) (P x)) ∧
      (∀ n, ∫ ω, F (X (min t (δ x n ω)) ω) ∂(P x) - F x =
        ∫ ω, (∫ s in Ioc 0 (min t (δ x n ω)), L F (X s ω)) ∂(P x)) ∧
      (∃ B : ℝ, ∀ n, Integrable (fun ω ↦ V (X (min t (δ x n ω)) ω)) (P x) ∧
        ∫ ω, V (X (min t (δ x n ω)) ω) ∂(P x) ≤ B) ∧
      (∀ n, ∀ᵐ ω ∂(P x), 0 ≤ δ x n ω) ∧
      (∀ᵐ ω ∂(P x), Tendsto (fun n ↦ min t (δ x n ω)) atTop (𝓝 t)) ∧
      (∀ᵐ ω ∂(P x), Tendsto (fun n ↦ F (X (min t (δ x n ω)) ω)) atTop (𝓝 (F (X t ω))))) :
    ∫ x, L F x ∂m = 0 := by
  have hae_dynkin := ae_dynkin_formula_of_stopped_lyapunov ht hX_meas hm_inv hLF
    hV_nn hdom h_stopped
  obtain ⟨hH_int, _, _, _⟩ := integrable_uncurry_generator_comp_prod hX_meas hm_inv hLF
  have ht_mem : t ∈ Ioc 0 t := ⟨ht, le_rfl⟩
  have hXt_meas : Measurable (X t) := hX_meas.comp (measurable_const.prodMk measurable_id)
  have hFt_comp_int : Integrable (fun ω ↦ F (X t ω)) (P ∘ₘ m) := by
    have hmap : Integrable F ((P ∘ₘ m).map (X t)) := by rwa [hm_inv t ht_mem]
    exact (integrable_map_measure hmap.1 hXt_meas.aemeasurable).mp hmap
  have hFt_prod_int : Integrable (fun p : E × Ω ↦ F (X t p.2)) (m ⊗ₘ P) :=
    (Measure.integrable_compProd_snd_iff hFt_comp_int.1).mpr hFt_comp_int
  have hFt_x_int : Integrable (fun x ↦ ∫ ω, F (X t ω) ∂(P x)) m :=
    (Measure.integrable_integral_norm_of_integrable_comp hFt_comp_int).mono'
      (by simpa using hFt_prod_int.1.integral_kernel_compProd)
      (ae_of_all _ fun _ ↦ norm_integral_le_integral_norm _)
  have hlhs_zero : ∫ x, ((∫ ω, F (X t ω) ∂(P x)) - F x) ∂m = 0 := by
    rw [integral_sub hFt_x_int hF]
    have hmap := integral_map (μ := m ⊗ₘ P) (f := fun ω ↦ F (X t ω)) measurable_snd.aemeasurable
      (by rw [← Measure.snd, Measure.snd_compProd]; exact hFt_comp_int.1)
    rw [← Measure.snd, Measure.snd_compProd] at hmap
    have h2 := integral_map hXt_meas.aemeasurable (by rw [hm_inv t ht_mem]; exact hF.1)
    rw [hm_inv t ht_mem] at h2
    rw [(Measure.integral_compProd hFt_prod_int).symm.trans hmap.symm, h2.symm, sub_self]
  have hrhs_comp_int : Integrable (fun ω ↦ ∫ s in Ioc 0 t, L F (X s ω)) (P ∘ₘ m) :=
    hH_int.integral_prod_right
  have hrhs_prod_int : Integrable (fun p : E × Ω ↦ ∫ s in Ioc 0 t, L F (X s p.2)) (m ⊗ₘ P) :=
    (Measure.integrable_compProd_snd_iff hrhs_comp_int.1).mpr hrhs_comp_int
  have hrhs_eq : ∫ x, (∫ ω, (∫ s in Ioc 0 t, L F (X s ω)) ∂(P x)) ∂m =
      t * ∫ y, L F y ∂m := by
    have hmap := integral_map (μ := m ⊗ₘ P) (f := fun ω ↦ ∫ s in Ioc 0 t, L F (X s ω))
      measurable_snd.aemeasurable
      (by rw [← Measure.snd, Measure.snd_compProd]; exact hrhs_comp_int.1)
    rw [← Measure.snd, Measure.snd_compProd] at hmap
    have h1 := (Measure.integral_compProd hrhs_prod_int).symm.trans hmap.symm
    have h2 := (integral_prod_symm _ hH_int).symm.trans (integral_prod _ hH_int)
    have h3 : ∀ s ∈ Ioc 0 t, ∫ ω, L F (X s ω) ∂(P ∘ₘ m) = ∫ y, L F y ∂m := fun s hs ↦ by
      have hXs : Measurable (X s) := hX_meas.comp (measurable_const.prodMk measurable_id)
      have h := integral_map hXs.aemeasurable (by rw [hm_inv s hs]; exact hLF.1)
      rw [hm_inv s hs] at h; exact h.symm
    rw [h1, h2, setIntegral_congr_fun measurableSet_Ioc h3, setIntegral_const,
      Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht.le, smul_eq_mul]
  have hint_eq := integral_congr_ae (hae_dynkin.mono fun _ hx ↦ hx.2)
  rw [hlhs_zero, hrhs_eq] at hint_eq
  exact (mul_eq_zero.mp hint_eq.symm).resolve_left ht.ne'

/-- Supermartingale-Lyapunov specialization of
`ProbabilityTheory.integral_eq_zero_of_stopped_lyapunov`:
suppose $F$ is measurable with $F, L F \in L^1(m)$, $V > 0$ satisfies $L V \le k V$
($k \in \mathbb{R}$) and $|F(y)| / V(y) \to 0$ as $|F(y)| \to \infty$, and for $m$-a.e. $x \in E$
the stopped process $X_{t \wedge \delta_{x, n}}$ satisfies stopped Dynkin for $F$ and the stopped
supermartingale inequality for $e^{-k s} V(X_s)$. Then $\int_E L F\,\mathrm{d}m = 0$. -/
theorem integral_eq_zero_of_stopped_supermartingale_lyapunov {E Ω : Type*}
    [MeasurableSpace E] [MeasurableSpace Ω] {P : Kernel E Ω} [IsMarkovKernel P]
    {m : Measure E} [IsFiniteMeasure m] {X : ℝ → Ω → E} {L : (E → ℝ) → E → ℝ}
    {F V : E → ℝ} {δ : E → ℕ → Ω → ℝ} {k t : ℝ}
    (ht : 0 < t) (hX_meas : Measurable (Function.uncurry X))
    (hm_inv : ∀ s ∈ Ioc 0 t, (P ∘ₘ m).map (X s) = m)
    (hF_meas : Measurable F) (hF : Integrable F m) (hLF : Integrable (L F) m)
    (hV_pos : ∀ y, 0 < V y) (hLV : ∀ y, L V y ≤ k * V y)
    (h_ratio : Tendsto (fun y ↦ |F y| / V y) (Filter.comap (fun y ↦ |F y|) atTop) (𝓝 0))
    (h_stopped : ∀ᵐ x ∂m,
      (∀ n, AEMeasurable (δ x n) (P x)) ∧
      (∀ n, ∫ ω, F (X (min t (δ x n ω)) ω) ∂(P x) - F x =
        ∫ ω, (∫ s in Ioc 0 (min t (δ x n ω)), L F (X s ω)) ∂(P x)) ∧
      (∀ n, Integrable (fun ω ↦ V (X (min t (δ x n ω)) ω)) (P x)) ∧
      (∀ n, Integrable (fun ω ↦ Real.exp (-k * min t (δ x n ω)) *
        V (X (min t (δ x n ω)) ω)) (P x)) ∧
      (∀ n, ∫ ω, Real.exp (-k * min t (δ x n ω)) * V (X (min t (δ x n ω)) ω) ∂(P x) - V x ≤
        ∫ ω, (∫ s in Ioc 0 (min t (δ x n ω)),
          Real.exp (-k * s) * (L V (X s ω) - k * V (X s ω))) ∂(P x)) ∧
      (∀ n, ∀ᵐ ω ∂(P x), 0 ≤ δ x n ω) ∧
      (∀ᵐ ω ∂(P x), Tendsto (fun n ↦ min t (δ x n ω)) atTop (𝓝 t)) ∧
      (∀ᵐ ω ∂(P x), Tendsto (fun n ↦ F (X (min t (δ x n ω)) ω)) atTop (𝓝 (F (X t ω))))) :
    ∫ x, L F x ∂m = 0 := by
  refine integral_eq_zero_of_stopped_lyapunov (δ := δ) ht hX_meas hm_inv hF hLF
    (fun y ↦ (hV_pos y).le) ((lyapunov_domination_iff_tendsto_div_zero hV_pos).mp h_ratio) ?_
  filter_upwards [h_stopped] with x hx
  obtain ⟨hδm, hdyn, hVint, hdisc_int, hVdyn, hδnn, hδlim, hFlim⟩ := hx
  refine ⟨hδm, fun n ↦ (hF_meas.comp hX_meas).aestronglyMeasurable.comp_aemeasurable
    ((aemeasurable_const.min (hδm n)).prodMk aemeasurable_id), hdyn,
    ⟨Real.exp (max k 0 * t) * V x, fun n ↦ ⟨hVint n,
      stopped_lyapunov_integral_le_exp_mul_prob ht.le (fun y ↦ (hV_pos y).le) hLV
        (hδnn n) (hVint n) (hdisc_int n) (hVdyn n)⟩⟩,
    hδnn, hδlim, hFlim⟩

end StoppedLyapunovAdjoint

section CutoffCommutatorAdjoint

/-- Exact algebraic cutoff-commutator identity in terms of `ProbabilityTheory.bilinearCarreDuChamp`:
$L(\chi \cdot F)(x) - \chi(x)\,(L F)(x) = F(x)\,(L \chi)(x) + 2\,\Gamma_L(\chi, F)(x)$. -/
theorem cutoff_commutator_eq_carreDuChamp {E : Type*} (L : (E → ℝ) → E → ℝ)
    (χ F : E → ℝ) (x : E) :
    L (χ * F) x - χ x * L F x = F x * L χ x + 2 * bilinearCarreDuChamp L χ F x := by
  rw [bilinearCarreDuChamp_apply]; ring

/-- **Cutoff-Commutator Generator-Adjoint Criterion**: on an arbitrary measure space $(E, m)$,
if $L F \in L^1(m)$, $\chi_n$ is uniformly bounded a.e. and converges a.e. to $1$, each truncated
observable satisfies $L(\chi_n F) \in L^1(m)$ with $\int_E L(\chi_n F)\,\mathrm{d}m = 0$, and
$\int_E (L(\chi_n F) - \chi_n L F)\,\mathrm{d}m \to 0$, then $\int_E L F\,\mathrm{d}m = 0$. -/
theorem integral_eq_zero_of_cutoff_commutator {E : Type*} [MeasurableSpace E]
    {m : Measure E} {L : (E → ℝ) → E → ℝ} {F : E → ℝ} {χ : ℕ → E → ℝ}
    (hLF : Integrable (L F) m) (hLχF_int : ∀ n, Integrable (L (χ n * F)) m)
    (h_core : ∀ n, ∫ x, L (χ n * F) x ∂m = 0)
    (hχ_meas : ∀ n, AEStronglyMeasurable (χ n) m)
    (hχ_bound : ∃ M : ℝ, ∀ n, ∀ᵐ x ∂m, |χ n x| ≤ M)
    (hχ_lim : ∀ᵐ x ∂m, Tendsto (fun n ↦ χ n x) atTop (𝓝 1))
    (h_comm : Tendsto (fun n ↦ ∫ x, (L (χ n * F) x - χ n x * L F x) ∂m) atTop (𝓝 0)) :
    ∫ x, L F x ∂m = 0 := by
  obtain ⟨M, hM⟩ := hχ_bound
  have hχLF_int : ∀ n, Integrable (fun x ↦ χ n x * L F x) m := fun n ↦
    hLF.bdd_mul (hχ_meas n) ((hM n).mono fun _ hx ↦ by
      rw [Real.norm_eq_abs]; exact hx.trans (le_max_left M 0))
  have hlhs_eq : ∀ n, ∫ x, χ n x * L F x ∂m =
      -(∫ x, (L (χ n * F) x - χ n x * L F x) ∂m) := fun n ↦ by
    rw [integral_sub (hLχF_int n) (hχLF_int n), h_core n, zero_sub, neg_neg]
  have hlhs_tend : Tendsto (fun n ↦ ∫ x, χ n x * L F x ∂m) atTop (𝓝 (∫ x, L F x ∂m)) := by
    rw [show ∫ x, L F x ∂m = ∫ x, 1 * L F x ∂m by simp]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ max M 0 * ‖L F x‖)
      (fun n ↦ (hχ_meas n).mul hLF.1) (hLF.norm.const_mul _)
      (fun n ↦ (hM n).mono fun _ hx ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left M 0)) (norm_nonneg _))
      (hχ_lim.mono fun x hx ↦ hx.mul_const (L F x))
  have hrhs_tend : Tendsto (fun n ↦ ∫ x, χ n x * L F x ∂m) atTop (𝓝 0) := by
    simp_rw [hlhs_eq]; simpa using h_comm.neg
  exact tendsto_nhds_unique hlhs_tend hrhs_tend

/-- **Carré du Champ / Finite-Energy Non-Compact Generator-Adjoint Theorem**: on an arbitrary
measure space $(E, m)$, if $F, L F, \Gamma_L(F, F) \in L^1(m)$ ($\Gamma_L(F, F) \ge 0$ a.e.),
$\int_E L(\chi_n F)\,\mathrm{d}m = 0$, $\chi_n \to 1$ boundedly a.e., $L\chi_n \to 0$ boundedly
a.e., $\Gamma_L$ satisfies a.e. Cauchy–Schwarz along $(\chi_n, F)$, and
$\int_E \Gamma_L(\chi_n, \chi_n)\,\mathrm{d}m \to 0$, then $\int_E L F\,\mathrm{d}m = 0$. -/
theorem integral_eq_zero_of_carreDuChamp_cutoff {E : Type*} [MeasurableSpace E]
    {m : Measure E} {L : (E → ℝ) → E → ℝ} {F : E → ℝ} {χ : ℕ → E → ℝ}
    (hF : Integrable F m) (hLF : Integrable (L F) m)
    (hΓF_nn : ∀ᵐ x ∂m, 0 ≤ bilinearCarreDuChamp L F F x)
    (hΓF_int : Integrable (bilinearCarreDuChamp L F F) m)
    (hLχF_int : ∀ n, Integrable (L (χ n * F)) m)
    (h_core : ∀ n, ∫ x, L (χ n * F) x ∂m = 0)
    (hχ_meas : ∀ n, AEStronglyMeasurable (χ n) m)
    (hχ_bound : ∃ M : ℝ, ∀ n, ∀ᵐ x ∂m, |χ n x| ≤ M)
    (hχ_lim : ∀ᵐ x ∂m, Tendsto (fun n ↦ χ n x) atTop (𝓝 1))
    (hLχ_meas : ∀ n, AEStronglyMeasurable (L (χ n)) m)
    (hLχ_bound : ∃ K : ℝ, ∀ n, ∀ᵐ x ∂m, |L (χ n) x| ≤ K)
    (hLχ_lim : ∀ᵐ x ∂m, Tendsto (fun n ↦ L (χ n) x) atTop (𝓝 0))
    (hΓχ_nn : ∀ n, ∀ᵐ x ∂m, 0 ≤ bilinearCarreDuChamp L (χ n) (χ n) x)
    (hΓχ_int : ∀ n, Integrable (bilinearCarreDuChamp L (χ n) (χ n)) m)
    (hΓχ_lim : Tendsto (fun n ↦ ∫ x, bilinearCarreDuChamp L (χ n) (χ n) x ∂m) atTop (𝓝 0))
    (hCS : ∀ n, ∀ᵐ x ∂m, |bilinearCarreDuChamp L (χ n) F x| ≤
      Real.sqrt (bilinearCarreDuChamp L (χ n) (χ n) x) *
        Real.sqrt (bilinearCarreDuChamp L F F x)) :
    ∫ x, L F x ∂m = 0 := by
  refine integral_eq_zero_of_cutoff_commutator hLF hLχF_int h_core hχ_meas hχ_bound hχ_lim ?_
  obtain ⟨M, hM⟩ := hχ_bound; obtain ⟨K, hK⟩ := hLχ_bound
  have hFLχ_int : ∀ n, Integrable (fun x ↦ F x * L (χ n) x) m := fun n ↦
    (hF.bdd_mul (hLχ_meas n) ((hK n).mono fun _ hx ↦ by
      rw [Real.norm_eq_abs]; exact hx.trans (le_max_left K 0))).congr
      (ae_of_all _ fun _ ↦ mul_comm _ _)
  have hχLF_int : ∀ n, Integrable (fun x ↦ χ n x * L F x) m := fun n ↦
    hLF.bdd_mul (hχ_meas n) ((hM n).mono fun _ hx ↦ by
      rw [Real.norm_eq_abs]; exact hx.trans (le_max_left M 0))
  have h2Γ_int : ∀ n, Integrable (fun x ↦ 2 * bilinearCarreDuChamp L (χ n) F x) m := fun n ↦ by
    have heq : (fun x ↦ 2 * bilinearCarreDuChamp L (χ n) F x) =
        fun x ↦ (L (χ n * F) x - χ n x * L F x) - F x * L (χ n) x := by
      ext x; rw [cutoff_commutator_eq_carreDuChamp]; ring
    rw [heq]; exact ((hLχF_int n).sub (hχLF_int n)).sub (hFLχ_int n)
  have hFLχ_tend : Tendsto (fun n ↦ ∫ x, F x * L (χ n) x ∂m) atTop (𝓝 0) := by
    rw [← integral_zero E ℝ (μ := m)]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ max K 0 * ‖F x‖)
      (fun n ↦ hF.1.mul (hLχ_meas n)) (hF.norm.const_mul _)
      (fun n ↦ (hK n).mono fun x hx ↦ by
        rw [norm_mul, mul_comm ‖F x‖, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left K 0)) (norm_nonneg _))
      (hLχ_lim.mono fun x hx ↦ by simpa using hx.const_mul (F x))
  have h2Γ_tend : Tendsto (fun n ↦ ∫ x, 2 * bilinearCarreDuChamp L (χ n) F x ∂m) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    set I_F : ℝ := ∫ x, bilinearCarreDuChamp L F F x ∂m
    have hIF_nn : 0 ≤ I_F := integral_nonneg_of_ae hΓF_nn
    set δ : ℝ := ε / (2 * (I_F + 1))
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    rw [Metric.tendsto_atTop] at hΓχ_lim
    obtain ⟨N, hN⟩ := hΓχ_lim (δ * (ε / 2)) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hyoung : ∀ᵐ x ∂m, |2 * bilinearCarreDuChamp L (χ n) F x| ≤
        (1 / δ) * bilinearCarreDuChamp L (χ n) (χ n) x + δ * bilinearCarreDuChamp L F F x := by
      filter_upwards [hCS n, hΓχ_nn n, hΓF_nn] with x hcs h1 h2
      set a := Real.sqrt (bilinearCarreDuChamp L (χ n) (χ n) x)
      set b := Real.sqrt (bilinearCarreDuChamp L F F x)
      have hdiv : 2 * (a * b) ≤ (1 / δ) * a ^ 2 + δ * b ^ 2 := by
        rw [one_div, inv_mul_eq_div]
        have := (div_le_div_iff_of_pos_right hδ_pos).mpr
          (show 2 * (a * b) * δ ≤ a ^ 2 + δ * b ^ 2 * δ by nlinarith [sq_nonneg (a - δ * b)])
        have hcR : (a ^ 2 + δ * b ^ 2 * δ) / δ = a ^ 2 / δ + δ * b ^ 2 := by
          field_simp [hδ_pos.ne']
        linarith [mul_div_cancel_right₀ (2 * (a * b)) hδ_pos.ne']
      rw [abs_mul, abs_of_nonneg zero_le_two, ← Real.sq_sqrt h1, ← Real.sq_sqrt h2]
      exact (mul_le_mul_of_nonneg_left hcs zero_le_two).trans hdiv
    have hint_le : |∫ x, 2 * bilinearCarreDuChamp L (χ n) F x ∂m| ≤
        (1 / δ) * (∫ x, bilinearCarreDuChamp L (χ n) (χ n) x ∂m) + δ * I_F :=
      abs_integral_le_integral_abs.trans ((integral_mono_ae (h2Γ_int n).abs
        (((hΓχ_int n).const_mul _).fun_add (hΓF_int.const_mul _)) hyoung).trans_eq
        (by rw [integral_add ((hΓχ_int n).const_mul _) (hΓF_int.const_mul _),
          integral_const_mul, integral_const_mul]))
    have hΓχ_n : ∫ x, bilinearCarreDuChamp L (χ n) (χ n) x ∂m < δ * (ε / 2) := by
      have h := hN n hn
      rwa [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (integral_nonneg_of_ae (hΓχ_nn n))] at h
    have hp1 : (1 / δ) * (∫ x, bilinearCarreDuChamp L (χ n) (χ n) x ∂m) < ε / 2 := by
      have := mul_lt_mul_of_pos_left hΓχ_n (one_div_pos.mpr hδ_pos)
      have hc : (1 / δ) * (δ * (ε / 2)) = ε / 2 := by field_simp [hδ_pos.ne']
      linarith
    have hp2 : δ * I_F < ε / 2 := by
      dsimp only [δ]
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith
    rw [dist_zero_right, Real.norm_eq_abs]; linarith
  rw [show (fun n ↦ ∫ x, (L (χ n * F) x - χ n x * L F x) ∂m) =
      fun n ↦ (∫ x, F x * L (χ n) x ∂m) + ∫ x, 2 * bilinearCarreDuChamp L (χ n) F x ∂m by
      ext n; simp_rw [cutoff_commutator_eq_carreDuChamp]
      exact integral_add (hFLχ_int n) (h2Γ_int n)]
  simpa using hFLχ_tend.add h2Γ_tend

/-- Local-regularity formula for the bilinear carré du champ of
`ProbabilityTheory.diffusionGenerator b a`: if $f, g$ are differentiable near $x$ and $f', g'$ are
differentiable at $x$, $\Gamma_{L_{b, a}}(f, g)(x) = \frac{1}{2}\,a(x)\,f'(x)\,g'(x)$. -/
theorem bilinearCarreDuChamp_diffusionGenerator_of_nhds (b a : ℝ → ℝ) {f g : ℝ → ℝ} {x : ℝ}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hf' : DifferentiableAt ℝ (deriv f) x) (hg' : DifferentiableAt ℝ (deriv g) x) :
    bilinearCarreDuChamp (diffusionGenerator b a) f g x =
      (1 / 2 : ℝ) * a x * deriv f x * deriv g x := by
  have hderiv_mul_ev : deriv (f * g) =ᶠ[𝓝 x] fun y ↦ deriv f y * g y + f y * deriv g y := by
    filter_upwards [hf, hg] with y hfy hgy; exact (hfy.hasDerivAt.mul hgy.hasDerivAt).deriv
  have hderiv2_mul_x : deriv (deriv (f * g)) x =
      deriv (deriv f) x * g x + 2 * deriv f x * deriv g x + f x * deriv (deriv g) x := by
    rw [hderiv_mul_ev.deriv_eq]
    exact (((hf'.hasDerivAt.fun_mul hg.self_of_nhds.hasDerivAt).fun_add
      (hf.self_of_nhds.hasDerivAt.fun_mul hg'.hasDerivAt)).deriv).trans (by ring)
  rw [bilinearCarreDuChamp_apply, diffusionGenerator_apply, diffusionGenerator_apply,
    diffusionGenerator_apply, hderiv_mul_ev.self_of_nhds, hderiv2_mul_x]; ring

/-- Pointwise Cauchy–Schwarz inequality for `ProbabilityTheory.diffusionGenerator b a` on $C^2$
observables when $a(x) \ge 0$. -/
theorem abs_bilinearCarreDuChamp_diffusionGenerator_le (b : ℝ → ℝ) {a f g : ℝ → ℝ} {x : ℝ}
    (ha : 0 ≤ a x) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    |bilinearCarreDuChamp (diffusionGenerator b a) f g x| ≤
      Real.sqrt (bilinearCarreDuChamp (diffusionGenerator b a) f f x) *
        Real.sqrt (bilinearCarreDuChamp (diffusionGenerator b a) g g x) := by
  rw [bilinearCarreDuChamp_diffusionGenerator b a hf hg x,
    bilinearCarreDuChamp_diffusionGenerator_self b a hf x,
    bilinearCarreDuChamp_diffusionGenerator_self b a hg x]
  set c : ℝ := (1 / 2 : ℝ) * a x
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  rw [Real.sqrt_mul hc, Real.sqrt_mul hc, Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    show Real.sqrt c * |deriv f x| * (Real.sqrt c * |deriv g x|) =
      (Real.sqrt c * Real.sqrt c) * |deriv f x| * |deriv g x| by ring,
    Real.mul_self_sqrt hc, abs_mul, abs_mul, abs_of_nonneg hc]

end CutoffCommutatorAdjoint

end ProbabilityTheory
