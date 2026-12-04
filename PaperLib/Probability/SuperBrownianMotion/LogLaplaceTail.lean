module

public import PaperLib.Probability.SuperBrownianMotion.LogLaplaceMass

import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Minimal Blow-Up Solutions and Uniform Gaussian Tail Bounds for the Log-Laplace PDE

This module defines the minimal blow-up solution `ProbabilityTheory.logLaplaceBlowup`
$u_A(t, x) = \sup_{\theta > 0} u_{\theta \mathbf{1}_A}(t, x)$ ($t > 0$) of the critical
binary-branching log-Laplace equation $\partial_t u = \frac{1}{2}\Delta u - u^2$ on
$\mathbb{R}^d$, establishes its monotonicity, translation and parabolic rescaling symmetries, and
proves a uniform-in-$\theta$ Gaussian spatial tail bound for `logLaplaceSol` and
`logLaplaceBlowup` supported in a Euclidean ball $B(r)$:
$$u_{B(r)}(1, x) \le C(d) \exp\!\Bigl(-\frac{(\|x\| - r)^2}{1024}\Bigr), \qquad \|x\| \ge r + 1.$$
Consequently, $u_{B(r)}(t, \cdot) \in L^1(\mathbb{R}^d)$ for every $t > 0$ and $r \ge 0$, and for
the unit ball $B(1)$ and all $t > 1$,
$$u_{B(1)}(t, x) \le C_1(d)\, p(t + 1023, x),$$
recovering the Dawson–Iscoe–Perkins (1989, Lemma 3.2) heat-kernel domination bound from the
Markovian semigroup law and Chapman–Kolmogorov identity.

## Main declarations

* `ProbabilityTheory.logLaplaceBlowup`, `ProbabilityTheory.logLaplaceBlowup_def`,
  `ProbabilityTheory.logLaplaceBlowup_nonneg`, `ProbabilityTheory.logLaplaceBlowup_le_inv`,
  `ProbabilityTheory.monotone_logLaplaceSol_indicator_nat`,
  `ProbabilityTheory.tendsto_logLaplaceSol_indicator_nat`,
  `ProbabilityTheory.tendsto_logLaplaceSol_indicator_atTop`,
  `ProbabilityTheory.logLaplaceBlowup_mono_set`,
  `ProbabilityTheory.logLaplaceBlowup_translate`,
  `ProbabilityTheory.logLaplaceBlowup_rescale`,
  `ProbabilityTheory.measurable_logLaplaceBlowup`.
* `ProbabilityTheory.sbmHeatSemigroup_shell_le`,
  `ProbabilityTheory.logLaplaceSol_ball_le_exp`,
  `ProbabilityTheory.logLaplaceBlowup_ball_le_exp`,
  `ProbabilityTheory.integrable_logLaplaceBlowup_ball`,
  `ProbabilityTheory.logLaplaceBlowup_unitBall_le_heatKernel`.
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory Real Set Topology
open scoped ENNReal NNReal

/-! ### 1. Minimal Blow-Up Solution `logLaplaceBlowup` -/

section Blowup

/-- The minimal blow-up solution
$u_A(t, x) = \sup_{n \in \mathbb{N}} u_{(n + 1)\mathbf{1}_A}(t, x)$ of
$\partial_t u = \frac{1}{2}\Delta u - u^2$ with formal initial datum
$+\infty \cdot \mathbf{1}_A$. -/
def logLaplaceBlowup {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨆ n : ℕ, logLaplaceSol (A.indicator (fun _ ↦ (n : ℝ) + 1)) t x

lemma logLaplaceBlowup_def {d : ℕ} (A : Set (EuclideanSpace ℝ (Fin d)))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    logLaplaceBlowup A t x = ⨆ n : ℕ, logLaplaceSol (A.indicator (fun _ ↦ (n : ℝ) + 1)) t x :=
  rfl

private lemma indicator_nat_spec {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (n : ℕ) :
    Measurable (A.indicator (fun _ ↦ (n : ℝ) + 1)) ∧
      (∀ x, 0 ≤ A.indicator (fun _ ↦ (n : ℝ) + 1) x) ∧
      (∀ x, A.indicator (fun _ ↦ (n : ℝ) + 1) x ≤ (n : ℝ) + 1) := by
  refine ⟨measurable_const.indicator hA, fun x ↦ ?_, fun x ↦ ?_⟩
  · by_cases hx : x ∈ A <;> simp [hx, show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]
  · by_cases hx : x ∈ A <;> simp [hx, show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]

private lemma bddAbove_logLaplaceSol_indicator_nat {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    BddAbove (Set.range fun n : ℕ ↦ logLaplaceSol (A.indicator (fun _ ↦ (n : ℝ) + 1)) t x) := by
  refine ⟨1 / t, ?_⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨hm, hnn, hb⟩ := indicator_nat_spec hA n
  exact (logLaplaceSol_lt_inv hm hnn hb ht x).le

/-- Monotonicity of $n \mapsto u_{(n + 1)\mathbf{1}_A}(t, x)$. -/
theorem monotone_logLaplaceSol_indicator_nat {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Monotone (fun n : ℕ ↦ logLaplaceSol (A.indicator (fun _ ↦ (n : ℝ) + 1)) t x) := by
  intro m n hmn
  obtain ⟨hm1, hnn1, _⟩ := indicator_nat_spec hA m
  obtain ⟨hm2, _, hb2⟩ := indicator_nat_spec hA n
  refine logLaplaceSol_le_of_le hm1 hnn1 hm2 hb2 (fun y ↦ ?_) t x
  by_cases hy : y ∈ A
  · simp only [Set.indicator_of_mem hy]
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    linarith
  · simp [hy]

/-- Nonnegativity of `logLaplaceBlowup A t x` for $t > 0$. -/
theorem logLaplaceBlowup_nonneg {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ logLaplaceBlowup A t x := by
  obtain ⟨hm, hnn, hb⟩ := indicator_nat_spec hA 0
  exact (logLaplaceSol_nonneg hm hnn hb ht.le x).trans
    (le_ciSup (bddAbove_logLaplaceSol_indicator_nat hA ht x) 0)

/-- Universal extinction-rate upper bound $u_A(t, x) \le 1 / t$ for $t > 0$. -/
theorem logLaplaceBlowup_le_inv {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    logLaplaceBlowup A t x ≤ 1 / t := by
  refine ciSup_le fun n ↦ ?_
  obtain ⟨hm, hnn, hb⟩ := indicator_nat_spec hA n
  exact (logLaplaceSol_lt_inv hm hnn hb ht x).le

/-- Convergence of $u_{(n + 1)\mathbf{1}_A}(t, x)$ to $u_A(t, x)$ as $n \to \infty$. -/
theorem tendsto_logLaplaceSol_indicator_nat {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ logLaplaceSol (A.indicator (fun _ ↦ (n : ℝ) + 1)) t x)
      atTop (𝓝 (logLaplaceBlowup A t x)) :=
  tendsto_atTop_ciSup (monotone_logLaplaceSol_indicator_nat hA t x)
    (bddAbove_logLaplaceSol_indicator_nat hA ht x)

/-- Convergence of $u_{\theta \mathbf{1}_A}(t, x)$ to $u_A(t, x)$ as $\theta \to +\infty$. -/
theorem tendsto_logLaplaceSol_indicator_atTop {d : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun θ : ℝ ↦ logLaplaceSol (A.indicator (fun _ ↦ θ)) t x)
      atTop (𝓝 (logLaplaceBlowup A t x)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨N, hN⟩ := ((tendsto_order.mp
      (tendsto_logLaplaceSol_indicator_nat hA ht x)).1 a ha).exists_forall_of_atTop
    filter_upwards [eventually_ge_atTop ((N : ℝ) + 1)] with θ hθ
    obtain ⟨hm1, hnn1, _⟩ := indicator_nat_spec hA N
    have hθ0 : 0 ≤ θ := (show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity).trans hθ
    refine (hN N le_rfl).trans_le (logLaplaceSol_le_of_le (M := θ) hm1 hnn1
      (measurable_const.indicator hA)
      (fun y ↦ by by_cases hy : y ∈ A <;> simp [hy, hθ0]) (fun y ↦ ?_) t x)
    by_cases hy : y ∈ A
    · simpa [hy] using hθ
    · simp [hy]
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
    let n : ℕ := ⌈θ⌉₊
    have hθn : θ ≤ (n : ℝ) + 1 := (Nat.le_ceil θ).trans (by linarith)
    obtain ⟨hm2, _, hb2⟩ := indicator_nat_spec hA n
    have hle1 : logLaplaceSol (A.indicator (fun _ ↦ θ)) t x ≤
        logLaplaceSol (A.indicator (fun _ ↦ (n : ℝ) + 1)) t x := by
      refine logLaplaceSol_le_of_le (measurable_const.indicator hA)
        (fun y ↦ by by_cases hy : y ∈ A <;> simp [hy, hθ.le])
        hm2 hb2 (fun y ↦ ?_) t x
      by_cases hy : y ∈ A
      · simpa [hy] using hθn
      · simp [hy]
    exact (hle1.trans (le_ciSup (bddAbove_logLaplaceSol_indicator_nat hA ht x) n)).trans_lt hb

/-- Set monotonicity of `logLaplaceBlowup`: if $A \subseteq B$, then $u_A(t, x) \le u_B(t, x)$. -/
theorem logLaplaceBlowup_mono_set {d : ℕ} {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    logLaplaceBlowup A t x ≤ logLaplaceBlowup B t x := by
  refine ciSup_le fun n ↦ ?_
  obtain ⟨hm1, hnn1, _⟩ := indicator_nat_spec hA n
  obtain ⟨hm2, _, hb2⟩ := indicator_nat_spec hB n
  refine (logLaplaceSol_le_of_le hm1 hnn1 hm2 hb2 (fun y ↦ ?_) t x).trans
    (le_ciSup (bddAbove_logLaplaceSol_indicator_nat hB ht x) n)
  by_cases hy : y ∈ A
  · simp [hy, hAB hy]
  · by_cases hyB : y ∈ B <;> simp [hy, hyB, show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity]

/-- Spatial translation invariance of `logLaplaceBlowup`. -/
theorem logLaplaceBlowup_translate {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (t : ℝ) (x h : EuclideanSpace ℝ (Fin d)) :
    logLaplaceBlowup ((fun y ↦ y + h) ⁻¹' A) t x = logLaplaceBlowup A t (x + h) := by
  simp only [logLaplaceBlowup_def]
  congr 1 with n
  obtain ⟨hm, hnn, hb⟩ := indicator_nat_spec hA n
  have hind : ((fun y ↦ y + h) ⁻¹' A).indicator (fun _ ↦ (n : ℝ) + 1) =
      fun y ↦ A.indicator (fun _ ↦ (n : ℝ) + 1) (y + h) := by
    ext y
    by_cases hy : y + h ∈ A <;> simp [hy]
  rw [hind]
  exact logLaplaceSol_translate hm hnn hb t x h

/-- Parabolic rescaling invariance of `logLaplaceBlowup`: for $\varepsilon > 0$ and $t > 0$,
$u_{\varepsilon A}(t, x) = \varepsilon^{-2} u_A(\varepsilon^{-2} t, \varepsilon^{-1} x)$. -/
theorem logLaplaceBlowup_rescale {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin d)) :
    logLaplaceBlowup ((fun y ↦ ε⁻¹ • y) ⁻¹' A) t x =
      ε ^ (-2 : ℝ) * logLaplaceBlowup A (ε ^ (-2 : ℝ) * t) (ε⁻¹ • x) := by
  have hA' : MeasurableSet ((fun y ↦ ε⁻¹ • y) ⁻¹' A) :=
    hA.preimage ((measurable_const (a := ε⁻¹)).smul measurable_id)
  have ht' : 0 < ε ^ (-2 : ℝ) * t := by positivity
  have hc : 0 < ε ^ (-2 : ℝ) := by positivity
  have hlim1 := tendsto_logLaplaceSol_indicator_atTop hA' ht x
  have hlim2 := ((tendsto_logLaplaceSol_indicator_atTop hA ht' (ε⁻¹ • x)).comp
    (tendsto_id.const_mul_atTop (show 0 < ε ^ (2 : ℝ) by positivity))).const_mul (ε ^ (-2 : ℝ))
  have heq :
      (fun θ : ℝ ↦ logLaplaceSol (((fun y ↦ ε⁻¹ • y) ⁻¹' A).indicator (fun _ ↦ θ)) t x) =ᶠ[atTop]
        fun θ : ℝ ↦ ε ^ (-2 : ℝ) *
          logLaplaceSol (A.indicator (fun _ ↦ ε ^ (2 : ℝ) * θ)) (ε ^ (-2 : ℝ) * t) (ε⁻¹ • x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
    have hpow_nn : 0 ≤ ε ^ (2 : ℝ) * θ := by positivity
    have hind : ((fun y ↦ ε⁻¹ • y) ⁻¹' A).indicator (fun _ ↦ θ) =
        fun y ↦ ε ^ (-2 : ℝ) * A.indicator (fun _ ↦ ε ^ (2 : ℝ) * θ) (ε⁻¹ • y) := by
      ext y
      by_cases hy : ε⁻¹ • y ∈ A
      · simp only [Set.mem_preimage, hy, Set.indicator_of_mem, ← mul_assoc, ← rpow_add hε]
        norm_num
      · simp [hy]
    rw [hind]
    refine logLaplaceSol_rescale (M := ε ^ (2 : ℝ) * θ) (measurable_const.indicator hA)
      (fun y ↦ by by_cases hy : y ∈ A <;> [simpa [hy] using hpow_nn; simp [hy]])
      (fun y ↦ by by_cases hy : y ∈ A <;> [simp [hy]; simpa [hy] using hpow_nn])
      hε ht.le x
  exact tendsto_nhds_unique (hlim1.congr' heq) hlim2

/-- Borel measurability of $x \mapsto u_A(t, x)$. -/
theorem measurable_logLaplaceBlowup {d : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (t : ℝ) :
    Measurable (logLaplaceBlowup A t) := by
  refine Measurable.iSup fun n ↦ ?_
  obtain ⟨hm, hnn, hb⟩ := indicator_nat_spec hA n
  exact (isMildLogLaplaceSol_logLaplaceSol hm hnn hb).1.comp (measurable_prodMk_left (x := t))

end Blowup

/-! ### 2. One-Step Shell Propagation and Uniform Gaussian Tail Bounds -/

section GaussianTail

/-- One-step Gaussian shell propagation for `sbmHeatSemigroup`: if $f \ge 0$ satisfies $f \le M$ on
$B(0, r)$ and $f \le S$ outside $B(0, r)$, then for $\|z\| \ge r + \delta$ and $h > 0$,
$(P_h f)(z) \le S + M \cdot 2^{d/2} \exp(-\delta^2 / (4 h))$. -/
theorem sbmHeatSemigroup_shell_le {d : ℕ} {h r δ M S : ℝ}
    (hh : 0 < h) (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hS : 0 ≤ S)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_m : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) (hf_in : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, f y ≤ M)
    (hf_out : ∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r, f y ≤ S)
    {z : EuclideanSpace ℝ (Fin d)} (hz : r + δ ≤ ‖z‖) :
    sbmHeatSemigroup h f z ≤ S + M * (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * h)) := by
  rw [sbmHeatSemigroup_of_pos hh]
  have hh2 : 0 < h / 2 := half_pos hh
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  let c_shell : ℝ := M * (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * h))
  have hc_shell : 0 ≤ c_shell := by dsimp [c_shell]; positivity
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    S * TauCeti.heatKernel (h / 2) (z - y) +
      B.indicator (fun _ ↦ c_shell) y * TauCeti.heatKernel h (z - y)
  have hint_K1 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel (h / 2) (z - y))
      volume :=
    (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) hh2).comp_sub_left z
  have hint_K2 : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ TauCeti.heatKernel h (z - y))
      volume :=
    (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) hh).comp_sub_left z
  have hint_ind : Integrable (fun y ↦ B.indicator (fun _ ↦ c_shell) y *
      TauCeti.heatKernel h (z - y)) volume :=
    hint_K2.bdd_mul (c := c_shell) ((measurable_const.indicator hB).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ hc_shell) y)]
        by_cases hy : y ∈ B <;> simp [hy, hc_shell])
  have hint_g : Integrable g volume := (hint_K1.const_mul S).add hint_ind
  have hpt : ∀ y, TauCeti.heatKernel (h / 2) (z - y) * f y ≤ g y := fun y ↦ by
    dsimp only [g]
    have hK_nn : 0 ≤ TauCeti.heatKernel (h / 2) (z - y) := (TauCeti.heatKernel_pos hh2 _).le
    by_cases hy : y ∈ B
    · simp only [Set.indicator_of_mem hy]
      have hdist : δ ≤ ‖z - y‖ := by
        have hyr : ‖y‖ < r := by simpa [B] using hy
        have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by
          simpa [sub_add_cancel] using norm_add_le (z - y) y
        linarith
      have hK_eq := TauCeti.heatKernel_eq_mul_heatKernel_two_mul (t := h / 2) (z - y)
      rw [show (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) by simp,
        show 8 * (h / 2) = 4 * h by ring, show 2 * (h / 2) = h by ring] at hK_eq
      have hexp : Real.exp (-‖z - y‖ ^ 2 / (4 * h)) ≤ Real.exp (-δ ^ 2 / (4 * h)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hδ hdist 2) (by positivity)
      have hK2_nn : 0 ≤ TauCeti.heatKernel h (z - y) := (TauCeti.heatKernel_pos hh _).le
      have h1 : TauCeti.heatKernel (h / 2) (z - y) * f y ≤
          TauCeti.heatKernel (h / 2) (z - y) * M :=
        mul_le_mul_of_nonneg_left (hf_in y hy) hK_nn
      have h2 : TauCeti.heatKernel (h / 2) (z - y) * M ≤
          c_shell * TauCeti.heatKernel h (z - y) := by
        rw [hK_eq]
        dsimp only [c_shell]
        calc (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-‖z - y‖ ^ 2 / (4 * h)) *
              TauCeti.heatKernel h (z - y) * M
            = M * (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-‖z - y‖ ^ 2 / (4 * h)) *
                TauCeti.heatKernel h (z - y) := by ring
          _ ≤ M * (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * h)) *
                TauCeti.heatKernel h (z - y) := by
              gcongr
      have hS_nn : 0 ≤ S * TauCeti.heatKernel (h / 2) (z - y) := mul_nonneg hS hK_nn
      linarith
    · simp only [Set.indicator_of_notMem hy, zero_mul, add_zero]
      rw [mul_comm S]
      exact mul_le_mul_of_nonneg_left (hf_out y hy) hK_nn
  have hint_lhs : Integrable (fun y ↦ TauCeti.heatKernel (h / 2) (z - y) * f y) volume :=
    hint_g.mono' ((TauCeti.contDiff_heatKernel (k := 0) (h / 2)).continuous.comp
      (continuous_const.sub continuous_id) |>.aestronglyMeasurable.mul hf_m.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (TauCeti.heatKernel_pos hh2 _).le (hf_nn y))]
        exact hpt y)
  calc ∫ y, TauCeti.heatKernel (h / 2) (z - y) * f y
      ≤ ∫ y, g y := integral_mono hint_lhs hint_g hpt
    _ = (∫ y, S * TauCeti.heatKernel (h / 2) (z - y)) +
          ∫ y, B.indicator (fun _ ↦ c_shell) y * TauCeti.heatKernel h (z - y) :=
        integral_add (hint_K1.const_mul S) hint_ind
    _ ≤ (∫ y, S * TauCeti.heatKernel (h / 2) (z - y)) +
          ∫ y, c_shell * TauCeti.heatKernel h (z - y) := by
        refine add_le_add_right (integral_mono hint_ind (hint_K2.const_mul c_shell) fun y ↦ ?_) _
        exact mul_le_mul_of_nonneg_right
          (by by_cases hy : y ∈ B <;> simp [hy, hc_shell]) (TauCeti.heatKernel_pos hh _).le
    _ = S + M * (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (4 * h)) := by
        dsimp only [c_shell]
        rw [integral_const_mul, integral_const_mul,
          integral_sub_left_eq_self (fun y ↦ TauCeti.heatKernel (h / 2) y) volume z,
          integral_sub_left_eq_self (fun y ↦ TauCeti.heatKernel h y) volume z,
          TauCeti.integral_heatKernel (E := EuclideanSpace ℝ (Fin d)) hh2,
          TauCeti.integral_heatKernel (E := EuclideanSpace ℝ (Fin d)) hh,
          mul_one, mul_one]

private lemma logLaplaceSol_le_sbmHeatSemigroup {d : ℕ} {M : ℝ}
    {ϕ : EuclideanSpace ℝ (Fin d) → ℝ} (hϕ_m : Measurable ϕ) (hϕ_nn : ∀ x, 0 ≤ ϕ x)
    (hϕ_b : ∀ x, ϕ x ≤ M) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    logLaplaceSol ϕ t x ≤ sbmHeatSemigroup t ϕ x := by
  have hu := isMildLogLaplaceSol_logLaplaceSol hϕ_m hϕ_nn hϕ_b
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..t,
      sbmHeatSemigroup (t - s) (fun y ↦ logLaplaceSol ϕ s y ^ 2) x :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ sbmHeatSemigroup_nonneg (fun _ ↦ sq_nonneg _) _ _
  linarith [hu.2.2.2 t ht x]

private lemma half_pow_div_three_le (k : ℕ) :
    (1 / 2 : ℝ) ^ (k / 3) ≤ (25 / 16 : ℝ) * (4 / 5 : ℝ) ^ k := by
  have h1 : (1 / 2 : ℝ) ≤ (4 / 5 : ℝ) ^ 3 := by norm_num
  have h2 : (1 / 2 : ℝ) ^ (k / 3) ≤ (4 / 5 : ℝ) ^ (3 * (k / 3)) := by
    calc (1 / 2 : ℝ) ^ (k / 3)
        ≤ ((4 / 5 : ℝ) ^ 3) ^ (k / 3) := pow_le_pow_left₀ (by norm_num) h1 _
      _ = (4 / 5 : ℝ) ^ (3 * (k / 3)) := (pow_mul _ _ _).symm
  have h3 : (4 / 5 : ℝ) ^ (3 * (k / 3) + 2) ≤ (4 / 5 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h4 : (4 / 5 : ℝ) ^ (3 * (k / 3) + 2) = (16 / 25 : ℝ) * (4 / 5 : ℝ) ^ (3 * (k / 3)) := by
    rw [pow_add]; norm_num; ring
  linarith

private lemma logLaplaceSol_ball_dyadic_step {d : ℕ} {r θ : ℝ} (hθ : 0 < θ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : r + 1 ≤ ‖x‖) :
    logLaplaceSol ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r).indicator (fun _ ↦ θ)) 1 x ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) *
        ∑ k ∈ Finset.range (Nat.clog 2 (⌈θ⌉₊ + 1) + 1),
          (2 : ℝ) ^ (k + 1) * Real.exp (-(2 : ℝ) ^ ((k + 1) / 3) * ((‖x‖ - r) ^ 2 / 512)) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 r
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  let ϕ : EuclideanSpace ℝ (Fin d) → ℝ := B.indicator (fun _ ↦ θ)
  have hϕ_m : Measurable ϕ := measurable_const.indicator hB
  have hϕ_nn : ∀ y, 0 ≤ ϕ y := fun y ↦ by by_cases hy : y ∈ B <;> simp [ϕ, hy, hθ.le]
  have hϕ_b : ∀ y, ϕ y ≤ θ := fun y ↦ by by_cases hy : y ∈ B <;> simp [ϕ, hy, hθ.le]
  let u := logLaplaceSol ϕ
  have hu := isMildLogLaplaceSol_logLaplaceSol hϕ_m hϕ_nn hϕ_b
  let M : ℕ := Nat.clog 2 (⌈θ⌉₊ + 1)
  have hM_ge : θ ≤ (2 : ℝ) ^ M := by
    have h1 : ⌈θ⌉₊ + 1 ≤ 2 ^ M := Nat.le_pow_clog (by decide) _
    have h2 : (⌈θ⌉₊ : ℝ) + 1 ≤ (2 : ℝ) ^ M := by exact_mod_cast h1
    linarith [Nat.le_ceil θ]
  let a : ℝ := (‖x‖ - r) ^ 2 / 512
  have ha_nn : 0 ≤ a := by positivity
  let term : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ (k + 1) * Real.exp (-(2 : ℝ) ^ ((k + 1) / 3) * a)
  let δ_term : ℕ → ℝ := fun k ↦ (‖x‖ - r) * (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ (k / 3)
  let t : ℕ → ℝ := fun m ↦ if m = 0 then 0 else (1 / 2 : ℝ) ^ (M + 1 - m)
  let rad : ℕ → ℝ := fun m ↦ r + ∑ j ∈ Finset.range m, δ_term (M + 1 - j)
  have hbound : ∀ m ≤ M + 1, ∀ z : EuclideanSpace ℝ (Fin d), rad m ≤ ‖z‖ →
      u (t m) z ≤ (2 : ℝ) ^ ((d : ℝ) / 2) *
        ∑ j ∈ Finset.range m, term (M - j) := by
    intro m
    induction m with
    | zero =>
      intro _ z hz
      simp only [t, ↓reduceIte, Finset.range_zero, Finset.sum_empty, mul_zero]
      have hu0 : u 0 z = ϕ z := by
        have h := hu.2.2.2 0 le_rfl z
        simpa [u] using h
      rw [hu0]
      have hnotB : z ∉ B := by
        simp only [B, Metric.mem_ball, dist_zero_right, not_lt]
        simpa [rad] using hz
      simp [ϕ, hnotB]
    | succ m ih =>
      intro hm z hz
      have hm_le : m ≤ M := Nat.lt_succ_iff.mp hm
      have htm1 : t (m + 1) = (1 / 2 : ℝ) ^ (M - m) := by
        simp [t, show M + 1 - (m + 1) = M - m by omega]
      let h_step : ℝ := t (m + 1) - t m
      have hh_pos : 0 < h_step := by
        dsimp only [h_step]
        rw [htm1]
        dsimp only [t]
        split_ifs with hm0
        · simp
        · have hlt : M - m < M + 1 - m := by omega
          have hp : (1 / 2 : ℝ) ^ (M + 1 - m) < (1 / 2 : ℝ) ^ (M - m) :=
            pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt
          linarith
      have hh_le : h_step ≤ 2 * (1 / 2 : ℝ) ^ (M + 1 - m) := by
        dsimp only [h_step]
        rw [htm1]
        dsimp only [t]
        split_ifs with hm0
        · subst hm0
          simp only [Nat.sub_zero, sub_zero, pow_succ]
          linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ M by positivity]
        · have heq : M + 1 - m = (M - m) + 1 := by omega
          rw [heq, pow_succ]
          linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (M - m) by positivity]
      let δ_step : ℝ := δ_term (M + 1 - m)
      have hδ_pos : 0 < δ_step := by
        dsimp only [δ_step, δ_term]
        have : 0 < ‖x‖ - r := by linarith
        positivity
      have hrad_step : rad m + δ_step ≤ rad (m + 1) := by
        dsimp only [rad, δ_step]
        rw [Finset.sum_range_succ]
        linarith
      let S_prev : ℝ := (2 : ℝ) ^ ((d : ℝ) / 2) *
        ∑ j ∈ Finset.range m, term (M - j)
      have hS_nn : 0 ≤ S_prev := by
        dsimp only [S_prev]
        refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ by dsimp [term]; positivity)
      let M_step : ℝ := (2 : ℝ) ^ (M + 1 - m)
      have hM_bound : ∀ y, u (t m) y ≤ M_step := fun y ↦ by
        dsimp only [t, M_step]
        split_ifs with hm0
        · subst hm0
          have hu0 : u 0 y = ϕ y := by simpa [u] using hu.2.2.2 0 le_rfl y
          rw [hu0]
          exact (hϕ_b y).trans (hM_ge.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
        · have htm_pos : 0 < (1 / 2 : ℝ) ^ (M + 1 - m) := by positivity
          refine (logLaplaceSol_lt_inv hϕ_m hϕ_nn hϕ_b htm_pos y).le.trans_eq ?_
          rw [one_div, one_div, inv_pow, inv_inv]
      have htm_nn : 0 ≤ t m := by dsimp [t]; split_ifs <;> positivity
      have hum_m : Measurable (u (t m)) := hu.1.comp (measurable_prodMk_left (x := t m))
      have hum_nn : ∀ y, 0 ≤ u (t m) y := hu.2.1 (t m) htm_nn
      have hadd : u (t (m + 1)) z = logLaplaceSol (u (t m)) h_step z := by
        have hteq : t (m + 1) = t m + h_step := by dsimp [h_step]; ring
        rw [hteq]
        exact logLaplaceSol_add hϕ_m hϕ_nn hϕ_b htm_nn hh_pos.le z
      rw [hadd]
      have h1 := (logLaplaceSol_le_sbmHeatSemigroup hum_m hum_nn hM_bound hh_pos.le z).trans
        (sbmHeatSemigroup_shell_le hh_pos hδ_pos.le (by positivity) hS_nn hum_m hum_nn
          (fun y _ ↦ hM_bound y)
          (fun y hy ↦ ih (Nat.le_succ_of_le hm_le) y (by
            simp only [Metric.mem_ball, dist_zero_right, not_lt] at hy
            exact hy))
          (hrad_step.trans hz))
      have hM_idx : M + 1 - m = (M - m) + 1 := by omega
      let k : ℕ := M + 1 - m
      have hexp_cmp : -δ_step ^ 2 / (4 * h_step) ≤ -(2 : ℝ) ^ (k / 3) * a := by
        have hnum : (2 : ℝ) ^ (k / 3) * a ≤ δ_step ^ 2 / (4 * h_step) := by
          have hk_le : 3 * (k / 3) ≤ k := Nat.mul_div_le k 3
          have hpow_cmp : (2 : ℝ) ^ (k / 3) * (2 : ℝ) ^ (2 * (k / 3)) ≤ (2 : ℝ) ^ k := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          have hmid : (2 : ℝ) ^ (k / 3) * a ≤
              δ_step ^ 2 / (4 * (2 * (1 / 2 : ℝ) ^ k)) := by
            have h_eq : δ_step ^ 2 / (4 * (2 * (1 / 2 : ℝ) ^ k)) =
                ((2 : ℝ) ^ k * ((2 : ℝ) ^ (2 * (k / 3)))⁻¹) * a := by
              dsimp only [δ_step, δ_term, a]
              simp only [mul_pow, div_eq_mul_inv, inv_pow, one_mul, mul_inv_rev, inv_inv,
                ← pow_mul]
              ring
            rw [h_eq]
            refine mul_le_mul_of_nonneg_right ?_ ha_nn
            have h2k_pos : 0 < (2 : ℝ) ^ (2 * (k / 3)) := by positivity
            calc (2 : ℝ) ^ (k / 3)
                = ((2 : ℝ) ^ (k / 3) * (2 : ℝ) ^ (2 * (k / 3))) *
                    ((2 : ℝ) ^ (2 * (k / 3)))⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ h2k_pos.ne', mul_one]
              _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ (2 * (k / 3)))⁻¹ :=
                  mul_le_mul_of_nonneg_right hpow_cmp (inv_nonneg.mpr h2k_pos.le)
          refine hmid.trans ?_
          have hinv := one_div_le_one_div_of_le
            (by positivity : (0 : ℝ) < 4 * h_step)
            (mul_le_mul_of_nonneg_left hh_le (by norm_num))
          rw [div_eq_mul_inv, div_eq_mul_inv]
          simp only [one_div, one_mul] at hinv ⊢
          exact mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
        rw [neg_div, neg_mul, neg_le_neg_iff]
        exact hnum
      have hterm_exact : M_step * (2 : ℝ) ^ ((d : ℝ) / 2) *
          Real.exp (-δ_step ^ 2 / (4 * h_step)) ≤
          (2 : ℝ) ^ ((d : ℝ) / 2) * term (M - m) := by
        calc M_step * (2 : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-δ_step ^ 2 / (4 * h_step))
            ≤ M_step * (2 : ℝ) ^ ((d : ℝ) / 2) *
                Real.exp (-(2 : ℝ) ^ (k / 3) * a) := by
              gcongr
          _ = (2 : ℝ) ^ ((d : ℝ) / 2) * term (M - m) := by
              dsimp only [M_step, term, k]; rw [hM_idx]; ring
      rw [Finset.sum_range_succ, mul_add]
      dsimp only [S_prev] at h1
      linarith
  have ht_final : t (M + 1) = 1 := by simp [t]
  have hrad_final : rad (M + 1) ≤ ‖x‖ := by
    dsimp only [rad]
    have hxr : 0 ≤ ‖x‖ - r := by linarith
    have hsum_δ : ∑ j ∈ Finset.range (M + 1), δ_term (M + 1 - j) ≤ ‖x‖ - r := by
      have h1 : ∑ j ∈ Finset.range (M + 1), δ_term (M + 1 - j) ≤
          ∑ j ∈ Finset.range (M + 1),
            (‖x‖ - r) * (25 / 128 : ℝ) * (4 / 5 : ℝ) ^ (M + 1 - j) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        dsimp only [δ_term]
        have hstep := half_pow_div_three_le (M + 1 - j)
        calc (‖x‖ - r) * (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ ((M + 1 - j) / 3)
            ≤ (‖x‖ - r) * (1 / 8 : ℝ) * ((25 / 16 : ℝ) * (4 / 5 : ℝ) ^ (M + 1 - j)) := by
              gcongr
          _ = (‖x‖ - r) * (25 / 128 : ℝ) * (4 / 5 : ℝ) ^ (M + 1 - j) := by ring
      have h2 : ∑ j ∈ Finset.range (M + 1),
          (‖x‖ - r) * (25 / 128 : ℝ) * (4 / 5 : ℝ) ^ (M + 1 - j) ≤ ‖x‖ - r := by
        rw [← Finset.sum_range_reflect (fun j ↦
          (‖x‖ - r) * (25 / 128 : ℝ) * (4 / 5 : ℝ) ^ (M + 1 - j)) (M + 1)]
        have hrew : ∑ j ∈ Finset.range (M + 1),
            (‖x‖ - r) * (25 / 128 : ℝ) * (4 / 5 : ℝ) ^ (M + 1 - (M + 1 - 1 - j)) =
            ((‖x‖ - r) * (25 / 128 : ℝ) * (4 / 5 : ℝ)) *
              ∑ j ∈ Finset.range (M + 1), (4 / 5 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hj_le : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hexp : M + 1 - (M + 1 - 1 - j) = j + 1 := by omega
          rw [hexp, pow_succ]
          ring
        rw [hrew]
        have hgeom : ∑ j ∈ Finset.range (M + 1), (4 / 5 : ℝ) ^ j ≤ 5 := by
          rw [geom_sum_eq (by norm_num)]
          have hp : 0 ≤ (4 / 5 : ℝ) ^ (M + 1) := by positivity
          have hg : ((4 / 5 : ℝ) ^ (M + 1) - 1) / (4 / 5 - 1) =
              5 - 5 * (4 / 5 : ℝ) ^ (M + 1) := by ring
          linarith
        nlinarith
      exact h1.trans h2
    linarith
  have hfin := hbound (M + 1) le_rfl x hrad_final
  rw [ht_final] at hfin
  refine hfin.trans_eq ?_
  congr 1
  dsimp only [term, a]
  rw [← Finset.sum_range_reflect
    (fun j ↦ (2 : ℝ) ^ (M - j + 1) *
      Real.exp (-(2 : ℝ) ^ ((M - j + 1) / 3) * ((‖x‖ - r) ^ 2 / 512)))
    (M + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp_eq : M - (M + 1 - 1 - j) + 1 = j + 1 := by omega
  rw [hexp_eq]

/-- Uniform-in-$\theta$ Gaussian spatial tail bound for `logLaplaceSol` with ball initial data:
there exists $C(d) > 0$ such that for all $r \ge 0$, $\theta > 0$, and $\|x\| \ge r + 1$,
$$u_{\theta \mathbf{1}_{B(r)}}(1, x) \le C(d) \exp\!\Bigl(-\frac{(\|x\| - r)^2}{1024}\Bigr).$$ -/
theorem logLaplaceSol_ball_le_exp (d : ℕ) :
    ∃ C > 0, ∀ {r θ : ℝ}, 0 ≤ r → 0 < θ →
      ∀ x : EuclideanSpace ℝ (Fin d), r + 1 ≤ ‖x‖ →
        logLaplaceSol ((Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r).indicator (fun _ ↦ θ)) 1 x ≤
          C * Real.exp (-(‖x‖ - r) ^ 2 / 1024) := by
  let C_raw : ℝ := 150 * 24 * (1024 : ℝ) ^ 4
  refine ⟨C_raw * (2 : ℝ) ^ ((d : ℝ) / 2), by positivity, fun {r θ} hr hθ x hx ↦ ?_⟩
  let a : ℝ := (‖x‖ - r) ^ 2 / 1024
  have ha_ge : (1 : ℝ) / 1024 ≤ a := by
    dsimp only [a]
    have h1 : 1 ≤ (‖x‖ - r) ^ 2 := by nlinarith
    linarith
  have hterm : ∀ k : ℕ,
      (2 : ℝ) ^ (k + 1) * Real.exp (-(2 : ℝ) ^ ((k + 1) / 3) * ((‖x‖ - r) ^ 2 / 512)) ≤
        (30 * 24 * (1024 : ℝ) ^ 4) * ((4 / 5 : ℝ) ^ (k + 1)) * Real.exp (-a) := fun k ↦ by
    set q : ℕ := (k + 1) / 3
    have hq_exp : (‖x‖ - r) ^ 2 / 512 = a + a := by dsimp only [a]; ring
    have hexp_split : Real.exp (-(2 : ℝ) ^ q * ((‖x‖ - r) ^ 2 / 512)) =
        Real.exp (-(2 : ℝ) ^ q * a) * Real.exp (-(2 : ℝ) ^ q * a) := by
      rw [← Real.exp_add]; congr 1; rw [hq_exp]; ring
    have h1 : Real.exp (-(2 : ℝ) ^ q * a) ≤ Real.exp (-a) := by
      refine Real.exp_le_exp.mpr ?_
      have h2q : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
      nlinarith
    have h2 : (2 : ℝ) ^ (k + 1) * Real.exp (-(2 : ℝ) ^ q * a) ≤
        (30 * 24 * (1024 : ℝ) ^ 4) * ((4 / 5 : ℝ) ^ (k + 1)) := by
      have hk_le : k + 1 ≤ 3 * q + 2 := by dsimp [q]; omega
      have h2k_le : (2 : ℝ) ^ (k + 1) ≤ 4 * (8 : ℝ) ^ q := by
        calc (2 : ℝ) ^ (k + 1)
            ≤ (2 : ℝ) ^ (3 * q + 2) := pow_le_pow_right₀ (by norm_num) hk_le
          _ = 4 * ((2 : ℝ) ^ 3) ^ q := by rw [pow_add, pow_mul]; norm_num; ring
          _ = 4 * (8 : ℝ) ^ q := by norm_num
      have hu : 0 ≤ (2 : ℝ) ^ q / 1024 := by positivity
      have hquart : ((2 : ℝ) ^ q / 1024) ^ 4 / 24 ≤ Real.exp ((2 : ℝ) ^ q / 1024) := by
        have hsum := Real.sum_le_exp_of_nonneg hu 5
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
          Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, Nat.cast_mul] at hsum
        norm_num at hsum
        nlinarith
      have hquart_pos : 0 < ((2 : ℝ) ^ q / 1024) ^ 4 / 24 := by positivity
      have hinv : Real.exp (-(2 : ℝ) ^ q * a) ≤ (24 * (1024 : ℝ) ^ 4) / (16 : ℝ) ^ q := by
        have hle1 : Real.exp (-(2 : ℝ) ^ q * a) ≤ Real.exp (-((2 : ℝ) ^ q / 1024)) := by
          refine Real.exp_le_exp.mpr ?_
          have h2q_pos : 0 < (2 : ℝ) ^ q := by positivity
          nlinarith
        have hle2 : Real.exp (-((2 : ℝ) ^ q / 1024)) ≤ (((2 : ℝ) ^ q / 1024) ^ 4 / 24)⁻¹ := by
          rw [Real.exp_neg]
          exact inv_anti₀ hquart_pos hquart
        refine hle1.trans (hle2.trans_eq ?_)
        have h16q : ((2 : ℝ) ^ q) ^ 4 = (16 : ℝ) ^ q := by
          rw [← pow_mul, mul_comm q 4, pow_mul]; norm_num
        rw [div_pow, h16q, inv_div, div_eq_mul_inv, div_eq_mul_inv]
        ring
      have h8_div_16 : (8 : ℝ) ^ q / (16 : ℝ) ^ q = (1 / 2 : ℝ) ^ q := by
        rw [← div_pow]; norm_num
      have hhalf := half_pow_div_three_le (k + 1)
      calc (2 : ℝ) ^ (k + 1) * Real.exp (-(2 : ℝ) ^ q * a)
          ≤ (4 * (8 : ℝ) ^ q) * ((24 * (1024 : ℝ) ^ 4) / (16 : ℝ) ^ q) :=
            mul_le_mul h2k_le hinv (Real.exp_pos _).le (by positivity)
        _ = (4 * 24 * (1024 : ℝ) ^ 4) * ((8 : ℝ) ^ q / (16 : ℝ) ^ q) := by ring
        _ = (4 * 24 * (1024 : ℝ) ^ 4) * (1 / 2 : ℝ) ^ q := by rw [h8_div_16]
        _ ≤ (4 * 24 * (1024 : ℝ) ^ 4) * ((25 / 16 : ℝ) * (4 / 5 : ℝ) ^ (k + 1)) :=
            mul_le_mul_of_nonneg_left hhalf (by positivity)
        _ ≤ (30 * 24 * (1024 : ℝ) ^ 4) * ((4 / 5 : ℝ) ^ (k + 1)) := by
            have : 0 ≤ (4 / 5 : ℝ) ^ (k + 1) := by positivity
            nlinarith
    rw [hexp_split, ← mul_assoc]
    exact mul_le_mul h2 h1 (Real.exp_pos _).le (by positivity)
  have hsum : ∑ k ∈ Finset.range (Nat.clog 2 (⌈θ⌉₊ + 1) + 1),
      (2 : ℝ) ^ (k + 1) * Real.exp (-(2 : ℝ) ^ ((k + 1) / 3) * ((‖x‖ - r) ^ 2 / 512)) ≤
        C_raw * Real.exp (-a) := by
    calc ∑ k ∈ Finset.range (Nat.clog 2 (⌈θ⌉₊ + 1) + 1),
          (2 : ℝ) ^ (k + 1) * Real.exp (-(2 : ℝ) ^ ((k + 1) / 3) * ((‖x‖ - r) ^ 2 / 512))
        ≤ ∑ k ∈ Finset.range (Nat.clog 2 (⌈θ⌉₊ + 1) + 1),
            (30 * 24 * (1024 : ℝ) ^ 4) * ((4 / 5 : ℝ) ^ (k + 1)) * Real.exp (-a) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ((30 * 24 * (1024 : ℝ) ^ 4) * Real.exp (-a)) *
            ∑ k ∈ Finset.range (Nat.clog 2 (⌈θ⌉₊ + 1) + 1), (4 / 5 : ℝ) ^ (k + 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ((30 * 24 * (1024 : ℝ) ^ 4) * Real.exp (-a)) * 5 := by
          gcongr
          calc ∑ k ∈ Finset.range (Nat.clog 2 (⌈θ⌉₊ + 1) + 1), (4 / 5 : ℝ) ^ (k + 1)
              ≤ ∑ k ∈ Finset.range (Nat.clog 2 (⌈θ⌉₊ + 1) + 1), (4 / 5 : ℝ) ^ k :=
                Finset.sum_le_sum fun k _ ↦
                  pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
            _ ≤ 5 := by
                rw [geom_sum_eq (by norm_num)]
                have hp : 0 ≤ (4 / 5 : ℝ) ^ (Nat.clog 2 (⌈θ⌉₊ + 1) + 1) := by positivity
                have hgeom : ((4 / 5 : ℝ) ^ (Nat.clog 2 (⌈θ⌉₊ + 1) + 1) - 1) / (4 / 5 - 1) =
                    5 - 5 * (4 / 5 : ℝ) ^ (Nat.clog 2 (⌈θ⌉₊ + 1) + 1) := by ring
                linarith
      _ = C_raw * Real.exp (-a) := by dsimp only [C_raw]; ring
  have h1 := logLaplaceSol_ball_dyadic_step hθ hx
  have h2 := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) / 2))
  refine h1.trans (h2.trans_eq ?_)
  dsimp only [a]
  rw [neg_div]
  ring

/-- Uniform Gaussian spatial tail bound for `logLaplaceBlowup (Metric.ball 0 r) 1`. -/
theorem logLaplaceBlowup_ball_le_exp (d : ℕ) :
    ∃ C > 0, ∀ {r : ℝ}, 0 ≤ r →
      ∀ x : EuclideanSpace ℝ (Fin d), r + 1 ≤ ‖x‖ →
        logLaplaceBlowup (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) 1 x ≤
          C * Real.exp (-(‖x‖ - r) ^ 2 / 1024) := by
  obtain ⟨C, hC, hbd⟩ := logLaplaceSol_ball_le_exp d
  refine ⟨C, hC, fun {r} hr x hx ↦ ?_⟩
  refine ciSup_le fun n ↦ ?_
  exact hbd hr (by positivity : (0 : ℝ) < (n : ℝ) + 1) x hx

private lemma integrable_exp_neg_sub_norm_sq {d : ℕ} {r c : ℝ} (hc : 0 < c) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * (‖x‖ - r) ^ 2)) volume := by
  have hquad : ∀ x : EuclideanSpace ℝ (Fin d),
      (c / 2) * ‖x‖ ^ 2 ≤ c * (‖x‖ - r) ^ 2 + c * r ^ 2 := fun x ↦ by
    have : c * (‖x‖ - r) ^ 2 + c * r ^ 2 - (c / 2) * ‖x‖ ^ 2 =
        (c / 2) * (‖x‖ - 2 * r) ^ 2 := by ring
    linarith [show 0 ≤ (c / 2) * (‖x‖ - 2 * r) ^ 2 by positivity]
  let t : ℝ := 1 / (2 * c)
  have ht : 0 < t := by positivity
  let C_norm : ℝ := (4 * π * t) ^ ((d : ℝ) / 2) * Real.exp (c * r ^ 2)
  refine ((TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin d)) ht).const_mul C_norm).mono'
    (Real.continuous_exp.comp (continuous_const.mul
      ((continuous_norm.sub continuous_const).pow 2))).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
    TauCeti.heatKernel_apply,
    show (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) by simp]
  have hcancel : (4 * π * t) ^ ((d : ℝ) / 2) * (4 * π * t) ^ (-(d : ℝ) / 2) = 1 := by
    rw [← rpow_add (by positivity)]
    ring_nf
    exact rpow_zero _
  have hexp_eq : -‖x‖ ^ 2 / (4 * t) = -(c / 2) * ‖x‖ ^ 2 := by
    dsimp only [t]; field_simp; ring
  calc Real.exp (-c * (‖x‖ - r) ^ 2)
      ≤ Real.exp (c * r ^ 2) * Real.exp (-(c / 2) * ‖x‖ ^ 2) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [hquad x])
    _ = ((4 * π * t) ^ ((d : ℝ) / 2) * (4 * π * t) ^ (-(d : ℝ) / 2)) *
          Real.exp (c * r ^ 2) * Real.exp (-‖x‖ ^ 2 / (4 * t)) := by
        rw [hcancel, one_mul, hexp_eq]
    _ = C_norm * ((4 * π * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))) := by
        dsimp only [C_norm]; ring

/-- $L^1(\mathbb{R}^d)$ integrability of `logLaplaceBlowup (Metric.ball 0 r) t` for every $d \ge 1$,
$r \ge 0$, and $t > 0$. -/
theorem integrable_logLaplaceBlowup_ball {d : ℕ} {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    Integrable (logLaplaceBlowup (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) t) volume := by
  suffices h1 : ∀ r₀ : ℝ, 0 ≤ r₀ →
      Integrable (logLaplaceBlowup (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r₀) 1) volume by
    let ε : ℝ := Real.sqrt t
    have hε : 0 < ε := Real.sqrt_pos.mpr ht
    have hball : (fun y : EuclideanSpace ℝ (Fin d) ↦ ε⁻¹ • y) ⁻¹'
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / ε) =
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
      ext y
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos hε]
      rw [inv_mul_lt_iff₀ hε, mul_div_cancel₀ _ hε.ne']
    have hresc := logLaplaceBlowup_rescale (d := d)
      (A := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / ε))
      Metric.isOpen_ball.measurableSet hε ht
    have ht_eq : ε ^ (-2 : ℝ) * t = 1 := by
      dsimp only [ε]
      rw [rpow_neg (Real.sqrt_nonneg t), rpow_two, Real.sq_sqrt ht.le, inv_mul_cancel₀ ht.ne']
    have hfn : logLaplaceBlowup (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) t =
        fun x ↦ ε ^ (-2 : ℝ) *
          logLaplaceBlowup (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / ε)) 1 (ε⁻¹ • x) := by
      ext x
      have h := hresc x
      rw [hball, ht_eq] at h
      exact h
    rw [hfn]
    exact ((h1 (r / ε) (div_nonneg hr hε.le)).comp_smul (inv_ne_zero hε.ne')).const_mul _
  intro r₀ hr₀
  obtain ⟨C, hC, hbd⟩ := logLaplaceBlowup_ball_le_exp d
  have hint_exp : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      C * Real.exp (-(1 / 1024 : ℝ) * (‖x‖ - r₀) ^ 2)) volume :=
    (integrable_exp_neg_sub_norm_sq (by norm_num)).const_mul C
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 (r₀ + 1)
  have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
  have hint_ind : Integrable (K.indicator (fun _ ↦ (1 : ℝ))) volume :=
    integrableOn_const (hs := measure_closedBall_lt_top.ne) |>.integrable_indicator hK_meas
  refine (hint_ind.add hint_exp).mono'
    (measurable_logLaplaceBlowup Metric.isOpen_ball.measurableSet 1).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg
    (logLaplaceBlowup_nonneg Metric.isOpen_ball.measurableSet one_pos x)]
  by_cases hx : x ∈ K
  · simp only [Pi.add_apply, Set.indicator_of_mem hx]
    have hle1 := logLaplaceBlowup_le_inv
      (Metric.isOpen_ball (x := (0 : EuclideanSpace ℝ (Fin d))) (ε := r₀)).measurableSet one_pos x
    have hexp_nn : 0 ≤ C * Real.exp (-(1 / 1024 : ℝ) * (‖x‖ - r₀) ^ 2) := by positivity
    linarith
  · simp only [Pi.add_apply, Set.indicator_of_notMem hx, zero_add]
    have hx_gt : r₀ + 1 < ‖x‖ := by
      simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
    refine (hbd hr₀ x hx_gt.le).trans_eq ?_
    congr 2
    ring

/-- **Dawson–Iscoe–Perkins heat-kernel domination bound** (`DIP1989, Lemma 3.2`): for every
$d \ge 1$, there exists $C(d) > 0$ such that for all $t > 1$ and $x \in \mathbb{R}^d$,
$$u_{B(1)}(t, x) \le C(d)\, p(t + 2047, x).$$ -/
theorem logLaplaceBlowup_unitBall_le_heatKernel (d : ℕ) :
    ∃ C > 0, ∀ {t : ℝ}, 1 < t → ∀ x : EuclideanSpace ℝ (Fin d),
      logLaplaceBlowup (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) t x ≤
        C * TauCeti.heatKernel ((t + 2047) / 2) x := by
  obtain ⟨C₀, hC₀, hbd0⟩ := logLaplaceBlowup_ball_le_exp d
  let c_norm1024 : ℝ := (4 * π * 1024) ^ ((d : ℝ) / 2)
  let C : ℝ := max (Real.exp 1 * c_norm1024) (C₀ * c_norm1024)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC, fun {t} ht x ↦ ?_⟩
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  -- First show `u_{B(1)}(1, y) ≤ C * heatKernel 1024 y` for all `y`.
  have htime1 : ∀ y : EuclideanSpace ℝ (Fin d),
      logLaplaceBlowup B 1 y ≤ C * TauCeti.heatKernel (1024 : ℝ) y := fun y ↦ by
    have hcancel : c_norm1024 * (4 * π * 1024) ^ (-(d : ℝ) / 2) = 1 := by
      dsimp only [c_norm1024]
      rw [← rpow_add (by positivity)]
      ring_nf
      exact rpow_zero _
    by_cases hy : ‖y‖ ≤ 2
    · have hu1 : logLaplaceBlowup B 1 y ≤ 1 := by
        simpa using logLaplaceBlowup_le_inv hB one_pos y
      have hK1 : 1 ≤ Real.exp 1 * c_norm1024 * TauCeti.heatKernel (1024 : ℝ) y := by
        rw [TauCeti.heatKernel_apply,
          show (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) by simp]
        have hexp : Real.exp (-1) ≤ Real.exp (-‖y‖ ^ 2 / (4 * 1024)) := by
          refine Real.exp_le_exp.mpr ?_
          have : ‖y‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg y]
          linarith
        calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; simp
          _ ≤ Real.exp 1 * Real.exp (-‖y‖ ^ 2 / (4 * 1024)) :=
              mul_le_mul_of_nonneg_left hexp (Real.exp_pos 1).le
          _ = Real.exp 1 * (c_norm1024 * (4 * π * 1024) ^ (-(d : ℝ) / 2)) *
                Real.exp (-‖y‖ ^ 2 / (4 * 1024)) := by rw [hcancel, mul_one]
          _ = Real.exp 1 * c_norm1024 *
                ((4 * π * 1024) ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (4 * 1024))) := by ring
      exact hu1.trans (hK1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (TauCeti.heatKernel_pos (by norm_num) y).le))
    · have hy_gt : 2 < ‖y‖ := lt_of_not_ge hy
      have hu2 : logLaplaceBlowup B 1 y ≤ C₀ * Real.exp (-(‖y‖ - 1) ^ 2 / 1024) :=
        hbd0 zero_le_one y (by linarith)
      have hquad : ‖y‖ ^ 2 / (4 * 1024) ≤ (‖y‖ - 1) ^ 2 / 1024 := by
        nlinarith
      have hK1024 :
          Real.exp (-(‖y‖ - 1) ^ 2 / 1024) ≤ c_norm1024 * TauCeti.heatKernel (1024 : ℝ) y := by
        rw [TauCeti.heatKernel_apply,
          show (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) by simp]
        calc Real.exp (-(‖y‖ - 1) ^ 2 / 1024)
            ≤ Real.exp (-‖y‖ ^ 2 / (4 * 1024)) := by
              refine Real.exp_le_exp.mpr ?_
              linarith
          _ = (c_norm1024 * (4 * π * 1024) ^ (-(d : ℝ) / 2)) *
                Real.exp (-‖y‖ ^ 2 / (4 * 1024)) := by
              rw [hcancel, one_mul]
          _ = c_norm1024 *
                ((4 * π * 1024) ^ (-(d : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (4 * 1024))) := by
              ring
      calc logLaplaceBlowup B 1 y
          ≤ C₀ * Real.exp (-(‖y‖ - 1) ^ 2 / 1024) := hu2
        _ ≤ C₀ * (c_norm1024 * TauCeti.heatKernel (1024 : ℝ) y) :=
            mul_le_mul_of_nonneg_left hK1024 hC₀.le
        _ = (C₀ * c_norm1024) * TauCeti.heatKernel (1024 : ℝ) y := by ring
        _ ≤ C * TauCeti.heatKernel (1024 : ℝ) y :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (TauCeti.heatKernel_pos (by norm_num) y).le
  -- Now propagate from `t = 1` to `t > 1` using the semigroup law.
  refine ciSup_le fun n ↦ ?_
  obtain ⟨hm, hnn, hb⟩ := indicator_nat_spec hB n
  let u_n := logLaplaceSol (B.indicator (fun _ ↦ (n : ℝ) + 1))
  have hun_m : Measurable (u_n 1) :=
    (isMildLogLaplaceSol_logLaplaceSol hm hnn hb).1.comp (measurable_prodMk_left (x := 1))
  have hun_nn : ∀ y, 0 ≤ u_n 1 y := logLaplaceSol_nonneg hm hnn hb zero_le_one
  have hun_b : ∀ y, u_n 1 y ≤ 1 := fun y ↦ by
    simpa [u_n] using (logLaplaceSol_lt_inv hm hnn hb one_pos y).le
  have htsub : 0 < t - 1 := sub_pos.mpr ht
  have hadd : u_n t x = logLaplaceSol (u_n 1) (t - 1) x := by
    have hteq : t = 1 + (t - 1) := by ring
    conv_lhs => rw [hteq]
    exact logLaplaceSol_add hm hnn hb zero_le_one htsub.le x
  have hK1024_m :
      Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ C * TauCeti.heatKernel (1024 : ℝ) y) :=
    ((TauCeti.contDiff_heatKernel (k := 0) (1024 : ℝ)).continuous.measurable).const_mul C
  have hK1024_b :
      ∃ M', ∀ y : EuclideanSpace ℝ (Fin d), |C * TauCeti.heatKernel (1024 : ℝ) y| ≤ M' := by
    refine ⟨C * (4 * π * 1024) ^ (-(d : ℝ) / 2), fun y ↦ ?_⟩
    rw [abs_of_nonneg (mul_nonneg hC.le (TauCeti.heatKernel_pos (by norm_num) y).le),
      TauCeti.heatKernel_apply,
      show (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = (d : ℝ) by simp]
    have hexp_le : Real.exp (-‖y‖ ^ 2 / (4 * 1024)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by norm_num))
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) hexp_le) hC.le
  have hu1_b' : ∃ M', ∀ y, |u_n 1 y| ≤ M' :=
    ⟨1, fun y ↦ by rw [abs_of_nonneg (hun_nn y)]; exact hun_b y⟩
  calc u_n t x = logLaplaceSol (u_n 1) (t - 1) x := hadd
    _ ≤ sbmHeatSemigroup (t - 1) (u_n 1) x :=
        logLaplaceSol_le_sbmHeatSemigroup hun_m hun_nn hun_b htsub.le x
    _ ≤ sbmHeatSemigroup (t - 1) (fun y ↦ C * TauCeti.heatKernel (1024 : ℝ) y) x :=
        sbmHeatSemigroup_mono hun_m hu1_b' hK1024_m hK1024_b
          (fun y ↦ (le_ciSup (bddAbove_logLaplaceSol_indicator_nat hB one_pos y) n).trans
            (htime1 y))
          (t - 1) x
    _ = C * sbmHeatSemigroup (t - 1) (TauCeti.heatKernel (1024 : ℝ)) x :=
        sbmHeatSemigroup_smul C (TauCeti.heatKernel (1024 : ℝ)) (t - 1) x
    _ = C * TauCeti.heatKernel ((t + 2047) / 2) x := by
        congr 1
        rw [sbmHeatSemigroup_of_pos htsub]
        have hconv := congrFun
          (TauCeti.heatKernel_convolution_heatKernel (E := EuclideanSpace ℝ (Fin d))
            (half_pos htsub) (by norm_num : (0 : ℝ) < 1024)) x
        have hsub := integral_sub_left_eq_self
          (fun y : EuclideanSpace ℝ (Fin d) ↦
            TauCeti.heatKernel ((t - 1) / 2) y * TauCeti.heatKernel (1024 : ℝ) (x - y)) volume x
        simp only [sub_sub_cancel] at hsub
        rw [hsub]
        simpa [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
          show (t - 1) / 2 + 1024 = (t + 2047) / 2 by ring] using hconv

end GaussianTail

end ProbabilityTheory
