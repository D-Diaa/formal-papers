/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.ShiftedGaussianCutoff

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Linear Comparison and Hypercontractive Bootstrap for Shifted-Gaussian Estimates

Pointwise linear Duhamel comparison, finite-horizon $L^{2, r}_\rho$ linear propagation,
initial $L^{2, K_0}_\rho$ control from $[\bar{s} - 1, \bar{s}]$, and hypercontractive
$L^{4, r_s(u)}_\rho \leftarrow L^{2, r_s(u - \log 4)}_\rho$ bootstrap estimates for the
Velázquez–Nguyen shifted-Gaussian parabolic framework.

## Main results

* `PaperLib.SemilinearHeat.velazquez_linear_comparison`: linear Duhamel comparison on $[t_0, \tau]$
  by clamping $N_{\mathrm{rem}}$ to absorb $C_1 q^2$ into $\Lambda_{\mathrm{lin}} = C_1 + C_1 M_0$.
* `PaperLib.SemilinearHeat.velazquez_linear_prop`: finite-horizon $L^{2, r}_\rho$ linear
  propagation over duration $\tau - t_0 \le D$.
* `PaperLib.SemilinearHeat.velazquez_initial_bound`: initial $L^{2, K_0}_\rho$ bound at
  $\bar{s} = s - \log s$ from $[\bar{s} - 1, \bar{s}]$.
* `PaperLib.SemilinearHeat.velazquez_l4_step`: hypercontractive
  $L^{4, r_s(u)}_\rho \leftarrow L^{2, r_s(u - \log 4)}_\rho$ step.

## References

* J. J. L. Velázquez, *Higher-dimensional blow up for semilinear parabolic equations*,
  Comm. Partial Differential Equations 17 (1992), no. 9–10, 1567–1596, Proposition 2.3,
  doi:10.1080/03605309208820896.
* V. T. Nguyen, *On the blow-up results for a class of strongly perturbed semilinear heat
  equations*, Discrete Contin. Dyn. Syst. 35 (2015), no. 8, 3585–3626, Section 3, Lemma 3.3,
  doi:10.3934/dcds.2015.35.3585.

## Tags

semilinear heat equation, Ornstein-Uhlenbeck, shifted Gaussian norm, hypercontractivity
-/

public section

namespace PaperLib.SemilinearHeat

open _root_.MeasureTheory Real Set Filter PaperLib.MeasureTheory PaperLib.OrnsteinUhlenbeck
open scoped Topology Convolution RealInnerProductSpace NNReal

/-- Scaling equivariance of the Ornstein-Uhlenbeck drift semigroup. -/
theorem ouDriftSemigroup_const_mul {n : ℕ} (Δ c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    ouDriftSemigroup Δ (fun z ↦ c * f z) y = c * ouDriftSemigroup Δ f y := by
  rw [ouDriftSemigroup_def, ouDriftSemigroup_def, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by ring)

/-- Uniform $L^\infty$ contraction of the Ornstein-Uhlenbeck drift semigroup. -/
theorem ouDriftSemigroup_abs_le' {n : ℕ} {Δ M : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_bdd : ∀ z, |f z| ≤ M) (y : EuclideanSpace ℝ (Fin n)) :
    |ouDriftSemigroup Δ f y| ≤ M := by
  rw [ouDriftSemigroup_def]
  have hdom : Integrable (fun w : EuclideanSpace ℝ (Fin n) ↦ TauCeti.heatKernel 1 w * M) :=
    (TauCeti.integrable_heatKernel (E := EuclideanSpace ℝ (Fin n)) one_pos).mul_const M
  calc |∫ w : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel 1 w *
          f (Real.exp (-Δ / 2) • y - Real.sqrt (1 - Real.exp (-Δ)) • w)|
      = ‖∫ w : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel 1 w *
          f (Real.exp (-Δ / 2) • y - Real.sqrt (1 - Real.exp (-Δ)) • w)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ w : EuclideanSpace ℝ (Fin n), ‖TauCeti.heatKernel 1 w *
          f (Real.exp (-Δ / 2) • y - Real.sqrt (1 - Real.exp (-Δ)) • w)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ w : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel 1 w * M :=
        integral_mono (integrable_heatKernel_one_mul_comp hf_meas hf_bdd _ _).norm hdom fun w ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (TauCeti.heatKernel_pos one_pos w).le]
          exact mul_le_mul_of_nonneg_left (hf_bdd _) (TauCeti.heatKernel_pos one_pos w).le
    _ = M := by rw [integral_mul_const, TauCeti.integral_heatKernel one_pos, one_mul]

/-- Continuity of `ouDriftSemigroup Δ f` for bounded continuous `f`. -/
theorem continuous_ouDriftSemigroup {n : ℕ} {Δ M : ℝ} (hΔ : 0 ≤ Δ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : Continuous f) (hf_bdd : ∀ z, |f z| ≤ M) :
    Continuous (ouDriftSemigroup Δ f) := by
  have h := continuousOn_ouDriftSemigroup_family (a := 0) (b := 0) (τ := Δ) (c := 0)
    (F := fun z _ ↦ f z) hΔ (M := M)
    (hf_cont.comp continuous_fst).continuousOn (fun _ _ z ↦ hf_bdd z)
  have h2 := h.comp_continuous (continuous_const.prodMk continuous_id)
    fun _ ↦ ⟨Set.left_mem_Icc.2 le_rfl, trivial⟩
  exact h2.congr fun y ↦ by
    dsimp only [Function.comp_apply, Function.uncurry_apply_pair, id_eq]
    rw [sub_zero, zero_mul, Real.exp_zero, one_mul]

private theorem continuous_const_mul_outerCutoff {n : ℕ} (C₁ K₀ s : ℝ) :
    Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ C₁ * outerCutoff K₀ s z) :=
  continuous_const.mul (outerCutoff_continuous K₀ s)

private theorem abs_const_mul_outerCutoff_le {n : ℕ} {C₁ : ℝ} (hC₁ : 0 ≤ C₁) (K₀ s : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    |C₁ * outerCutoff K₀ s z| ≤ 2 * C₁ := by
  rw [abs_of_nonneg (mul_nonneg hC₁ (outerCutoff_nonneg K₀ s z))]
  calc C₁ * outerCutoff K₀ s z ≤ C₁ * 2 :=
        mul_le_mul_of_nonneg_left (outerCutoff_le_two K₀ s z) hC₁
    _ = 2 * C₁ := by ring

private theorem weighted_sum3_le {A B C x y z : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    A * x + B * z + C * y ≤ (A + B + C) * (x + y + z) := by nlinarith

/-- The tail indicator at time $t \ge \frac{49}{64} s$ is dominated by `outerCutoff K₀ s`. -/
theorem indicator_le_outerCutoff_of_ratio {n : ℕ} {K₀ s t : ℝ} (hK₀ : 0 < K₀) (hs : 0 < s)
    (ht : 49 / 64 * s ≤ t) (z : EuclideanSpace ℝ (Fin n)) :
    (if 2 * K₀ * Real.sqrt t ≤ ‖z‖ then (1 : ℝ) else 0) ≤ outerCutoff K₀ s z := by
  split_ifs with h
  · refine one_le_outerCutoff_of_ge hK₀ hs (le_trans ?_ h)
    have hsq : 7 / 8 * Real.sqrt s ≤ Real.sqrt t := by
      have h1 := Real.sqrt_le_sqrt ht
      rw [Real.sqrt_mul (by positivity), show Real.sqrt (49 / 64 : ℝ) = 7 / 8 by
        rw [show (49 / 64 : ℝ) = (7 / 8) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]] at h1
      exact h1
    nlinarith
  · exact outerCutoff_nonneg K₀ s z

/-- Linear Duhamel comparison on $[t_0, \tau]$ by clamping $N_{\mathrm{rem}}$ to absorb
$C_1 q^2$ into the linear potential rate $\Lambda_{\mathrm{lin}} = C_1 + C_1 M_0$. -/
theorem velazquez_linear_comparison
    {n : ℕ} {K₀ M₀ C₁ a' s₀ : ℝ}
    (hK₀ : 0 < K₀) (hM₀ : 0 < M₀) (hC₁ : 0 < C₁) (ha' : 0 < a') (hs₀ : 1 ≤ s₀)
    {q α_coeff N_rem : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hq_cont : ContinuousOn (Function.uncurry q) (Set.univ ×ˢ Set.Ici s₀))
    (hq_c2 : ∀ s ≥ s₀, ContDiff ℝ 2 (fun y ↦ q y s))
    (hq_diff : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s > s₀, DifferentiableAt ℝ (q y) s)
    (hq_bdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), |q y s| ≤ M₀)
    (hq_pde : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), deriv (q y) s =
      ornsteinUhlenbeckShiftOp (fun z ↦ q z s) y + α_coeff y s * q y s + N_rem y s)
    (hα : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), α_coeff y s ≤ C₁ / s ^ a')
    (hN : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), |N_rem y s| ≤
      C₁ * ((q y s) ^ 2 + (‖y‖ ^ 2 + 1) / s ^ 2 + (if 2 * K₀ * Real.sqrt s ≤ ‖y‖ then 1 else 0)))
    {s t₀ τ : ℝ} (hs_ge : 1 ≤ s) (hsbar_ge : s₀ + 2 ≤ s - Real.log s)
    (hsbar_ratio : 49 / 64 * s ≤ s - Real.log s - 1)
    (ht₀_bar : s - Real.log s - 1 ≤ t₀) (hτ : t₀ ≤ τ) (y : EuclideanSpace ℝ (Fin n)) :
    |q y τ| ≤
      Real.exp ((1 + (C₁ + C₁ * M₀)) * (τ - t₀)) *
        ouDriftSemigroup (τ - t₀) (fun z ↦ |q z t₀|) y +
      (∫ u in t₀..τ, Real.exp ((1 + (C₁ + C₁ * M₀)) * (τ - u)) *
        ouDriftSemigroup (τ - u) (fun z ↦ C₁ * outerCutoff K₀ s z) y) +
      (C₁ / t₀ ^ 2) * Real.exp ((C₁ + C₁ * M₀) * (τ - t₀)) *
        ((τ - t₀) * ‖y‖ ^ 2 + (1 + 2 * (n : ℝ)) * Real.exp (τ - t₀)) := by
  let E := EuclideanSpace ℝ (Fin n)
  set Λ_lin : ℝ := C₁ + C₁ * M₀
  have hΛ_lin : 0 ≤ Λ_lin := by positivity
  have ht₀ : s₀ ≤ t₀ := by linarith
  have hs_pos : 0 < s := by linarith
  have ht₀_ge1 : 1 ≤ t₀ := hs₀.trans ht₀
  let R : E → ℝ → ℝ := fun z t ↦ C₁ * ((‖z‖ ^ 2 + 1) / t ^ 2 + outerCutoff K₀ s z)
  let N_cl : E → ℝ → ℝ := fun z t ↦ max (-R z t) (min (R z t) (N_rem z t))
  let β : E → ℝ → ℝ := fun z t ↦ if q z t = 0 then 0 else (N_rem z t - N_cl z t) / q z t
  let α' : E → ℝ → ℝ := fun z t ↦ α_coeff z t + β z t
  have hR_nn : ∀ z t, 0 ≤ R z t := fun z t ↦ by
    dsimp only [R]; have := outerCutoff_nonneg K₀ s z; positivity
  have hN_bound : ∀ t, t₀ < t → ∀ z : E, |N_rem z t| ≤ C₁ * (q z t) ^ 2 + R z t :=
    fun t ht z ↦ by
      have h1 := hN t (lt_of_le_of_lt ht₀ ht) z
      have hind := indicator_le_outerCutoff_of_ratio hK₀ hs_pos (by linarith : 49 / 64 * s ≤ t) z
      dsimp only [R]; nlinarith
  refine ou_duhamel_comparison (t₀ := t₀) (t₁ := τ + 1) (Λ := Λ_lin) (M₀ := M₀)
    (α := α') (N := N_cl) (F := fun z _ ↦ C₁ * outerCutoff K₀ s z)
    (M_F := 2 * C₁) (C_q := C₁ / t₀ ^ 2) (by linarith) hΛ_lin hM₀.le (by positivity)
    (by positivity)
    (hq_cont.mono (Set.prod_mono subset_rfl fun t ht ↦ ht₀.trans ht.1))
    (fun t ht ↦ hq_c2 t (ht₀.trans ht.1))
    (fun z t ht ↦ hq_diff z t (lt_of_le_of_lt ht₀ ht.1))
    (fun t ht z ↦ hq_bdd t (ht₀.trans ht.1) z)
    (fun t ht z ↦ by
      have hpde := hq_pde t (lt_of_le_of_lt ht₀ ht.1) z
      dsimp only [α', β]
      by_cases hq0 : q z t = 0
      · simp only [hq0, ↓reduceIte, add_zero, mul_zero] at hpde ⊢
        have h1 := hN_bound t ht.1 z
        rw [hq0] at h1; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, zero_add] at h1
        have hle := abs_le.1 h1
        have hcl : N_cl z t = N_rem z t := by
          dsimp only [N_cl]; rw [min_eq_right hle.2, max_eq_right hle.1]
        rw [hcl]; linarith
      · simp only [hq0, ↓reduceIte, add_mul, div_mul_cancel₀ _ hq0]; linarith)
    (fun t ht z ↦ by
      have ht1 : 1 ≤ t := ht₀_ge1.trans ht.1.le
      have h1 : α_coeff z t ≤ C₁ := by
        have := hα t (lt_of_le_of_lt ht₀ ht.1) z
        have hpow : 1 ≤ t ^ a' := Real.one_le_rpow ht1 ha'.le
        exact this.trans ((div_le_iff₀ (by positivity)).2 (by nlinarith))
      have h2 : β z t ≤ C₁ * M₀ := by
        dsimp only [β]
        split_ifs with hq0
        · positivity
        · have hnb := abs_le.1 (hN_bound t ht.1 z)
          have hdiff : |N_rem z t - N_cl z t| ≤ C₁ * (q z t) ^ 2 := by
            dsimp only [N_cl]
            rcases le_total (N_rem z t) (R z t) with hle1 | hge1
            · rw [min_eq_right hle1]
              rcases le_total (-R z t) (N_rem z t) with hle2 | hge2
              · rw [max_eq_right hle2, sub_self, abs_zero]; positivity
              · rw [max_eq_left hge2, abs_of_nonpos (by linarith)]; linarith
            · rw [min_eq_left hge1, max_eq_right (by linarith [hR_nn z t]),
                abs_of_nonneg (by linarith)]; linarith
          have hq_pos : 0 < |q z t| := abs_pos.2 hq0
          have hdiv : |N_rem z t - N_cl z t| / |q z t| ≤ C₁ * |q z t| := by
            rw [div_le_iff₀ hq_pos]; rwa [mul_assoc, ← sq, sq_abs]
          calc (N_rem z t - N_cl z t) / q z t
              ≤ |(N_rem z t - N_cl z t) / q z t| := le_abs_self _
            _ = |N_rem z t - N_cl z t| / |q z t| := abs_div _ _
            _ ≤ C₁ * |q z t| := hdiv
            _ ≤ C₁ * M₀ := mul_le_mul_of_nonneg_left
                  (hq_bdd t (ht₀.trans ht.1.le) z) hC₁.le
      dsimp only [α', Λ_lin]; linarith)
    (fun t ht z ↦ by
      have hcl_abs : |N_cl z t| ≤ R z t := by
        dsimp only [N_cl]
        rw [abs_le]; refine ⟨le_max_left _ _, max_le (by linarith [hR_nn z t]) (min_le_left _ _)⟩
      have ht_ge : t₀ ≤ t := ht.1.le
      have hR_le : R z t ≤ C₁ * outerCutoff K₀ s z + (C₁ / t₀ ^ 2) * (‖z‖ ^ 2 + 1) := by
        dsimp only [R]
        have hdiv : (‖z‖ ^ 2 + 1) / t ^ 2 ≤ (‖z‖ ^ 2 + 1) / t₀ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos (by linarith))
            (pow_le_pow_left₀ (by linarith) ht_ge 2)
        have hmul : C₁ * ((‖z‖ ^ 2 + 1) / t ^ 2) ≤ (C₁ / t₀ ^ 2) * (‖z‖ ^ 2 + 1) := by
          calc C₁ * ((‖z‖ ^ 2 + 1) / t ^ 2) ≤ C₁ * ((‖z‖ ^ 2 + 1) / t₀ ^ 2) :=
                mul_le_mul_of_nonneg_left hdiv hC₁.le
            _ = (C₁ / t₀ ^ 2) * (‖z‖ ^ 2 + 1) := by ring
        linarith
      exact hcl_abs.trans hR_le)
    ((continuous_const_mul_outerCutoff C₁ K₀ s).comp continuous_fst).continuousOn
    (fun _ _ z ↦ mul_nonneg hC₁.le (outerCutoff_nonneg K₀ s z))
    (fun _ _ z ↦ by nlinarith [outerCutoff_le_two K₀ s z])
    τ ⟨hτ, by linarith⟩ y

private lemma outerCutoff_duhamel_props {n : ℕ} {C₁ K₀ s Λ a b D : ℝ}
    (hC₁ : 0 < C₁) (hΛ : 0 ≤ Λ) (habD : b - a ≤ D) :
    let G : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun u y ↦
      Real.exp ((1 + Λ) * (b - u)) *
        ouDriftSemigroup (b - u) (fun z ↦ C₁ * outerCutoff K₀ s z) y
    ContinuousOn (Function.uncurry G) (Set.Icc a b ×ˢ Set.univ) ∧
      (∀ u ∈ Set.Icc a b, ∀ y, 0 ≤ G u y) ∧
      (∀ u ∈ Set.Icc a b, ∀ y, G u y ≤ Real.exp ((1 + Λ) * D) * (2 * C₁)) := by
  intro G
  refine ⟨?_, ?_, ?_⟩
  · exact continuousOn_ouDriftSemigroup_family (F := fun z _ ↦ C₁ * outerCutoff K₀ s z)
      le_rfl (M := 2 * C₁)
      ((continuous_const_mul_outerCutoff C₁ K₀ s).comp continuous_fst).continuousOn
      (fun _ _ z ↦ by
        rw [abs_of_nonneg (mul_nonneg hC₁.le (outerCutoff_nonneg K₀ s z))]
        nlinarith [outerCutoff_le_two K₀ s z])
  · exact fun u _ y ↦
      mul_nonneg (Real.exp_pos _).le (ouDriftSemigroup_nonneg (b - u) (fun z ↦
        mul_nonneg hC₁.le (outerCutoff_nonneg K₀ s z)) y)
  · exact fun u hu y ↦
      mul_le_mul (Real.exp_le_exp.2 (by nlinarith [hu.1]))
        ((le_abs_self _).trans (ouDriftSemigroup_abs_le' (M := 2 * C₁)
          (continuous_const_mul_outerCutoff C₁ K₀ s).aestronglyMeasurable
          (fun z ↦ by
            rw [abs_of_nonneg (mul_nonneg hC₁.le (outerCutoff_nonneg K₀ s z))]
            nlinarith [outerCutoff_le_two K₀ s z]) y))
        (ouDriftSemigroup_nonneg (b - u) (fun z ↦ mul_nonneg hC₁.le (outerCutoff_nonneg K₀ s z)) y)
        (Real.exp_pos _).le

-- Helper: linear propagation in `L^{2, r_s(τ)}` over a bounded duration `τ - t₀ ≤ D`.

/-- Finite-horizon $L^{2, r_s(\tau)}_\rho$ linear propagation over duration $\tau - t_0 \le D$. -/
theorem velazquez_linear_prop
    {n : ℕ} {K₀ M₀ C₁ a' s₀ C_q2 : ℝ}
    (hK₀ : 0 < K₀) (hM₀ : 0 < M₀) (hC₁ : 0 < C₁) (ha' : 0 < a') (hs₀ : 1 ≤ s₀)
    (hC_q2_pos : 0 < C_q2)
    (hC_q2 : ∀ r ≥ 0,
      BddAbove ((fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (∫ y : EuclideanSpace ℝ (Fin n),
            |(‖y‖ ^ 2 : ℝ)| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 2 : ℝ)) ''
        Metric.closedBall 0 r) ∧
      shiftedGaussianNorm 2 r (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) ≤ C_q2 * (r ^ 2 + 1))
    {q α_coeff N_rem : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hq_cont : ContinuousOn (Function.uncurry q) (Set.univ ×ˢ Set.Ici s₀))
    (hq_c2 : ∀ s ≥ s₀, ContDiff ℝ 2 (fun y ↦ q y s))
    (hq_diff : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s > s₀, DifferentiableAt ℝ (q y) s)
    (hq_bdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), |q y s| ≤ M₀)
    (hq_pde : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), deriv (q y) s =
      ornsteinUhlenbeckShiftOp (fun z ↦ q z s) y + α_coeff y s * q y s + N_rem y s)
    (hα : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), α_coeff y s ≤ C₁ / s ^ a')
    (hN : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), |N_rem y s| ≤
      C₁ * ((q y s) ^ 2 + (‖y‖ ^ 2 + 1) / s ^ 2 + (if 2 * K₀ * Real.sqrt s ≤ ‖y‖ then 1 else 0)))
    {s t₀ τ D : ℝ} (hD : 0 ≤ D) (hs_ge : 1 ≤ s)
    (hsbar_ge : s₀ + 2 ≤ s - Real.log s) (_hsbar_half : s / 2 ≤ s - Real.log s)
    (hsbar_ratio : 49 / 64 * s ≤ s - Real.log s - 1) (hlarge : 1 ≤ 25 / 64 * (K₀ ^ 2 * s))
    (ht₀ : s - Real.log s ≤ t₀) (hτ : t₀ ≤ τ) (hτs : τ ≤ s) (hdur : τ - t₀ ≤ D) :
    shiftedGaussianNorm 2 (K₀ * Real.exp ((τ - (s - Real.log s)) / 2)) (fun y ↦ q y τ) ≤
      (Real.exp ((1 + (C₁ + C₁ * M₀)) * D) +
        D * Real.exp ((1 + (C₁ + C₁ * M₀)) * D) * C₁ * (2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2))) +
        C₁ * Real.exp ((C₁ + C₁ * M₀) * D) *
          (D * C_q2 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)) * Real.exp D)) *
      (shiftedGaussianNorm 2 (K₀ * Real.exp ((t₀ - (s - Real.log s)) / 2)) (fun y ↦ q y t₀) +
        Real.exp (τ - (s - Real.log s)) / (s - Real.log s) ^ 2 +
        Real.exp (-(K₀ ^ 2 / 128) * s)) := by
  let E := EuclideanSpace ℝ (Fin n)
  set sbar := s - Real.log s
  set δ₀ : ℝ := K₀ ^ 2 / 128
  set C_χ : ℝ := 2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2))
  set Λ_lin : ℝ := C₁ + C₁ * M₀
  have hΛ_lin : 0 ≤ Λ_lin := by positivity
  have hs_pos : 0 < s := by linarith
  have hsbar_pos : 0 < sbar := by linarith
  have ht₀_ge : s₀ ≤ t₀ := by linarith
  set rτ := K₀ * Real.exp ((τ - sbar) / 2)
  set rt₀ := K₀ * Real.exp ((t₀ - sbar) / 2)
  have hrτ_nn : 0 ≤ rτ := by positivity
  have hrt₀_nn : 0 ≤ rt₀ := by positivity
  have hr_step : rτ = Real.exp ((τ - t₀) / 2) * rt₀ := by
    dsimp only [rτ, rt₀]; rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hqτ_c : Continuous (fun y : E ↦ q y τ) :=
    hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨trivial, by change s₀ ≤ _; linarith⟩
  have hqt₀_c : Continuous (fun y : E ↦ q y t₀) :=
    hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨trivial, ht₀_ge⟩
  set a1 : E → ℝ := fun y ↦
    Real.exp ((1 + Λ_lin) * (τ - t₀)) * ouDriftSemigroup (τ - t₀) (fun z ↦ |q z t₀|) y
  set G_lin : ℝ → E → ℝ := fun u y ↦
    Real.exp ((1 + Λ_lin) * (τ - u)) *
      ouDriftSemigroup (τ - u) (fun z ↦ C₁ * outerCutoff K₀ s z) y
  set a2 : E → ℝ := fun y ↦ ∫ u in t₀..τ, G_lin u y
  obtain ⟨hG_cont, hG_nn, hG_bdd⟩ :=
    outerCutoff_duhamel_props (n := n) (K₀ := K₀) (s := s) hC₁ hΛ_lin hdur
  have ha1_meas : AEStronglyMeasurable a1 volume :=
    (continuous_const.mul (continuous_ouDriftSemigroup (sub_nonneg.2 hτ) (M := M₀) hqt₀_c.abs
      (fun z ↦ by rw [abs_abs]; exact hq_bdd t₀ ht₀_ge z))).aestronglyMeasurable
  have ha1_bdd : ∀ y, |a1 y| ≤ Real.exp ((1 + Λ_lin) * D) * M₀ := fun y ↦ by
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul (Real.exp_le_exp.2 (by nlinarith))
      (ouDriftSemigroup_abs_le' hqt₀_c.abs.aestronglyMeasurable
        (fun z ↦ by rw [abs_abs]; exact hq_bdd t₀ ht₀_ge z) y) (abs_nonneg _) (Real.exp_pos _).le
  have ha2_cont : Continuous a2 := continuous_intervalIntegral_of_continuousOn hτ hG_cont
    fun u hu y ↦ by rw [abs_of_nonneg (hG_nn u hu y)]; exact hG_bdd u hu y
  have ha2_bdd : ∀ y, |a2 y| ≤ D * (Real.exp ((1 + Λ_lin) * D) * (2 * C₁)) := fun y ↦ by
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hτ fun u hu ↦ hG_nn u hu y)]
    have hcy : ContinuousOn (fun u ↦ G_lin u y) (Set.Icc t₀ τ) :=
      hG_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ⟨hu, trivial⟩
    calc ∫ u in t₀..τ, G_lin u y ≤ ∫ _ in t₀..τ, Real.exp ((1 + Λ_lin) * D) * (2 * C₁) :=
          intervalIntegral.integral_mono_on hτ (hcy.intervalIntegrable_of_Icc hτ)
            intervalIntegrable_const fun u hu ↦ hG_bdd u hu y
      _ = (τ - t₀) * (Real.exp ((1 + Λ_lin) * D) * (2 * C₁)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ D * (Real.exp ((1 + Λ_lin) * D) * (2 * C₁)) :=
          mul_le_mul_of_nonneg_right hdur (by positivity)
  set c3 : ℝ := (C₁ / t₀ ^ 2) * Real.exp (Λ_lin * (τ - t₀)) * (τ - t₀)
  set c4 : ℝ := (C₁ / t₀ ^ 2) * Real.exp (Λ_lin * (τ - t₀)) *
    ((1 + 2 * (n : ℝ)) * Real.exp (τ - t₀))
  have hproj := shiftedGaussianNorm_two_le_of_duhamel_bound (f := fun y ↦ q y τ)
    (a1 := a1) (a2 := a2) (c3 := c3) (c4 := c4) hrτ_nn (by positivity) (by positivity)
    (by positivity) (by positivity) hqτ_c.aestronglyMeasurable ⟨M₀, hq_bdd τ (by linarith)⟩
    ha1_meas ha1_bdd ha2_cont.aestronglyMeasurable ha2_bdd (fun y ↦ by
      have := velazquez_linear_comparison hK₀ hM₀ hC₁ ha' hs₀ hq_cont hq_c2 hq_diff hq_bdd
        hq_pde hα hN hs_ge hsbar_ge hsbar_ratio (by linarith) hτ y
      dsimp only [a1, a2, G_lin, c3, c4, Λ_lin]; linarith)
  have hT1 : shiftedGaussianNorm 2 rτ a1 ≤
      Real.exp ((1 + Λ_lin) * D) * shiftedGaussianNorm 2 rt₀ (fun y ↦ q y t₀) := by
    rw [shiftedGaussianNorm_const_mul two_pos hrτ_nn (Real.exp_pos _).le, hr_step]
    have hcon := ouDriftSemigroup_shiftedGaussianNorm_two_le (sub_nonneg.2 hτ) hrt₀_nn hM₀.le
      hqt₀_c.abs.aestronglyMeasurable (fun z ↦ by rw [abs_abs]; exact hq_bdd t₀ ht₀_ge z)
    have habs_eq : shiftedGaussianNorm 2 rt₀ (fun z ↦ |q z t₀|) =
        shiftedGaussianNorm 2 rt₀ (fun z ↦ q z t₀) := by
      exact shiftedGaussianNorm_abs _ _ _
    rw [habs_eq] at hcon
    exact mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) hcon
      (shiftedGaussianNorm_nonneg (by positivity) _) (Real.exp_pos _).le
  have hT2 : shiftedGaussianNorm 2 rτ a2 ≤
      D * Real.exp ((1 + Λ_lin) * D) * C₁ * C_χ * Real.exp (-δ₀ * s) := by
    have h1 := shiftedGaussianNorm_two_integral_le hτ hrτ_nn (by positivity) hG_cont hG_nn hG_bdd
      (g_bd := fun _ ↦ Real.exp ((1 + Λ_lin) * D) * C₁ * C_χ * Real.exp (-δ₀ * s))
      intervalIntegrable_const fun u hu ↦ by
        rw [shiftedGaussianNorm_const_mul two_pos hrτ_nn (Real.exp_pos _).le]
        set ru := K₀ * Real.exp ((u - sbar) / 2)
        have hru_nn : 0 ≤ ru := by positivity
        have hr_eq : rτ = Real.exp ((τ - u) / 2) * ru := by
          dsimp only [rτ, ru]; rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring
        have hru_le : ru ≤ K₀ * Real.sqrt s := by
          dsimp only [ru]
          have hsqrt_eq : Real.exp ((s - sbar) / 2) = Real.sqrt s := by
            rw [show s - sbar = Real.log s by dsimp only [sbar]; ring, Real.sqrt_eq_rpow,
              Real.rpow_def_of_pos hs_pos]; congr 1; ring
          rw [← hsqrt_eq]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hu.2])) hK₀.le
        rw [hr_eq]
        have hcon := ouDriftSemigroup_shiftedGaussianNorm_two_le (sub_nonneg.2 hu.2) hru_nn
          (by positivity : 0 ≤ 2 * C₁)
          (continuous_const_mul_outerCutoff (n := n) C₁ K₀ s).aestronglyMeasurable
          (abs_const_mul_outerCutoff_le (n := n) hC₁.le K₀ s)
        have hrad := shiftedGaussianNorm_mono_radius (q := 2)
          (f := fun z ↦ C₁ * outerCutoff K₀ s z) hru_nn hru_le
          (bddAbove_shiftedGaussianNorm_of_bdd two_pos (by positivity : 0 ≤ 2 * C₁)
            (continuous_const_mul_outerCutoff (n := n) C₁ K₀ s).aestronglyMeasurable
            (abs_const_mul_outerCutoff_le (n := n) hC₁.le K₀ s))
        have hcut := outerCutoff_shiftedGaussianNorm_le (n := n) hK₀ hs_pos hlarge
          (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4)
        have hmul : shiftedGaussianNorm 2 (K₀ * Real.sqrt s)
            (fun z : E ↦ C₁ * outerCutoff K₀ s z) ≤
            C₁ * C_χ * Real.exp (-δ₀ * s) := by
          rw [shiftedGaussianNorm_const_mul two_pos (by positivity) hC₁.le]
          calc C₁ * shiftedGaussianNorm 2 (K₀ * Real.sqrt s) (outerCutoff K₀ s)
              ≤ C₁ * (C_χ * Real.exp (-δ₀ * s)) := mul_le_mul_of_nonneg_left hcut hC₁.le
            _ = C₁ * C_χ * Real.exp (-δ₀ * s) := by ring
        calc Real.exp ((1 + Λ_lin) * (τ - u)) *
              shiftedGaussianNorm 2 (Real.exp ((τ - u) / 2) * ru)
                (ouDriftSemigroup (τ - u) fun z ↦ C₁ * outerCutoff K₀ s z)
            ≤ Real.exp ((1 + Λ_lin) * D) * (C₁ * C_χ * Real.exp (-δ₀ * s)) :=
              mul_le_mul (Real.exp_le_exp.2 (by nlinarith [hu.1]))
                ((hcon.trans hrad).trans hmul) (shiftedGaussianNorm_nonneg (by positivity) _)
                (Real.exp_pos _).le
          _ = _ := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    calc shiftedGaussianNorm 2 rτ a2
        ≤ (τ - t₀) * (Real.exp ((1 + Λ_lin) * D) * C₁ * C_χ * Real.exp (-δ₀ * s)) := h1
      _ ≤ D * (Real.exp ((1 + Λ_lin) * D) * C₁ * C_χ * Real.exp (-δ₀ * s)) :=
          mul_le_mul_of_nonneg_right hdur (by positivity)
      _ = _ := by ring
  have hT3 : c3 * shiftedGaussianNorm 2 rτ (fun y : E ↦ ‖y‖ ^ 2) + c4 ≤
      C₁ * Real.exp (Λ_lin * D) * (D * C_q2 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)) * Real.exp D) *
        (Real.exp (τ - sbar) / sbar ^ 2) := by
    have hq2 := (hC_q2 rτ hrτ_nn).2
    have hinv : C₁ / t₀ ^ 2 ≤ C₁ / sbar ^ 2 :=
      div_le_div_of_nonneg_left hC₁.le (sq_pos_of_pos hsbar_pos)
        (pow_le_pow_left₀ hsbar_pos.le ht₀ 2)
    have hrτ2 : rτ ^ 2 + 1 ≤ (K₀ ^ 2 + 1) * Real.exp (τ - sbar) := by
      have h1 : rτ ^ 2 = K₀ ^ 2 * Real.exp (τ - sbar) := by
        dsimp only [rτ]; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
      have h2 : 1 ≤ Real.exp (τ - sbar) := Real.one_le_exp (by linarith)
      nlinarith
    have h3a : c3 * shiftedGaussianNorm 2 rτ (fun y : E ↦ ‖y‖ ^ 2) ≤
        (C₁ / sbar ^ 2) * Real.exp (Λ_lin * D) * (D * C_q2 * (K₀ ^ 2 + 1)) *
          Real.exp (τ - sbar) := by
      calc c3 * shiftedGaussianNorm 2 rτ (fun y : E ↦ ‖y‖ ^ 2)
          ≤ c3 * (C_q2 * ((K₀ ^ 2 + 1) * Real.exp (τ - sbar))) :=
            mul_le_mul_of_nonneg_left (hq2.trans (mul_le_mul_of_nonneg_left hrτ2 hC_q2_pos.le))
              (by positivity)
        _ = (C₁ / t₀ ^ 2) * Real.exp (Λ_lin * (τ - t₀)) * (τ - t₀) *
              (C_q2 * (K₀ ^ 2 + 1) * Real.exp (τ - sbar)) := by dsimp only [c3]; ring
        _ ≤ (C₁ / sbar ^ 2) * Real.exp (Λ_lin * D) * D *
              (C_q2 * (K₀ ^ 2 + 1) * Real.exp (τ - sbar)) := by gcongr
        _ = _ := by ring
    have h3b : c4 ≤ (C₁ / sbar ^ 2) * Real.exp (Λ_lin * D) *
        ((1 + 2 * (n : ℝ)) * Real.exp D) * Real.exp (τ - sbar) := by
      have h1 : 1 ≤ Real.exp (τ - sbar) := Real.one_le_exp (by linarith)
      calc c4 = (C₁ / t₀ ^ 2) * Real.exp (Λ_lin * (τ - t₀)) *
            ((1 + 2 * (n : ℝ)) * Real.exp (τ - t₀)) * 1 := by dsimp only [c4]; ring
        _ ≤ (C₁ / sbar ^ 2) * Real.exp (Λ_lin * D) *
            ((1 + 2 * (n : ℝ)) * Real.exp D) * Real.exp (τ - sbar) := by
            gcongr
    have : (C₁ / sbar ^ 2) * Real.exp (Λ_lin * D) * (D * C_q2 * (K₀ ^ 2 + 1)) *
        Real.exp (τ - sbar) + (C₁ / sbar ^ 2) * Real.exp (Λ_lin * D) *
        ((1 + 2 * (n : ℝ)) * Real.exp D) * Real.exp (τ - sbar) =
        C₁ * Real.exp (Λ_lin * D) * (D * C_q2 * (K₀ ^ 2 + 1) +
          (1 + 2 * (n : ℝ)) * Real.exp D) * (Real.exp (τ - sbar) / sbar ^ 2) := by ring
    linarith
  have hsum := weighted_sum3_le (Real.exp_pos ((1 + Λ_lin) * D)).le
    (by positivity : 0 ≤ D * Real.exp ((1 + Λ_lin) * D) * C₁ * C_χ)
    (by positivity : 0 ≤ C₁ * Real.exp (Λ_lin * D) *
      (D * C_q2 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)) * Real.exp D))
    (shiftedGaussianNorm_nonneg (q := 2) hrt₀_nn (fun y ↦ q y t₀))
    (by positivity : 0 ≤ Real.exp (τ - sbar) / sbar ^ 2)
    (Real.exp_pos (-δ₀ * s)).le
  linarith

/-- Initial $L^{2, K_0}_\rho$ control at $\bar{s} = s - \log s$ from $[\bar{s} - 1, \bar{s}]$. -/
theorem velazquez_initial_bound
    {n : ℕ} {K₀ M₀ C₁ a' s₀ C_one C_q2 : ℝ}
    (hK₀ : 0 < K₀) (hM₀ : 0 < M₀) (hC₁ : 0 < C₁) (ha' : 0 < a') (hs₀ : 1 ≤ s₀)
    (hC_one_pos : 0 < C_one)
    (hC_one : ∀ {M : ℝ}, 0 ≤ M → ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ},
      AEStronglyMeasurable f volume → (∀ y, |f y| ≤ M) →
      shiftedGaussianNorm 2 K₀ (ouDriftSemigroup 1 f) ≤ C_one * shiftedGaussianNorm 2 0 f)
    (hC_q2_pos : 0 < C_q2)
    (hC_q2 : ∀ r ≥ 0,
      BddAbove ((fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (∫ y : EuclideanSpace ℝ (Fin n),
            |(‖y‖ ^ 2 : ℝ)| ^ (2 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 2 : ℝ)) ''
        Metric.closedBall 0 r) ∧
      shiftedGaussianNorm 2 r (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) ≤ C_q2 * (r ^ 2 + 1))
    {q α_coeff N_rem : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hq_cont : ContinuousOn (Function.uncurry q) (Set.univ ×ˢ Set.Ici s₀))
    (hq_c2 : ∀ s ≥ s₀, ContDiff ℝ 2 (fun y ↦ q y s))
    (hq_diff : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s > s₀, DifferentiableAt ℝ (q y) s)
    (hq_bdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), |q y s| ≤ M₀)
    (hq_pde : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), deriv (q y) s =
      ornsteinUhlenbeckShiftOp (fun z ↦ q z s) y + α_coeff y s * q y s + N_rem y s)
    (hα : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), α_coeff y s ≤ C₁ / s ^ a')
    (hN : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), |N_rem y s| ≤
      C₁ * ((q y s) ^ 2 + (‖y‖ ^ 2 + 1) / s ^ 2 + (if 2 * K₀ * Real.sqrt s ≤ ‖y‖ then 1 else 0)))
    {s : ℝ} (hs_ge : 1 ≤ s) (hsbar_ge : s₀ + 2 ≤ s - Real.log s)
    (_hsbar_half : s / 2 ≤ s - Real.log s)
    (hsbar_ratio : 49 / 64 * s ≤ s - Real.log s - 1) (hlarge : 1 ≤ 25 / 64 * (K₀ ^ 2 * s)) :
    shiftedGaussianNorm 2 K₀ (fun y ↦ q y (s - Real.log s)) ≤
      (Real.exp (1 + (C₁ + C₁ * M₀)) * C_one +
        Real.exp (1 + (C₁ + C₁ * M₀)) * C₁ * (2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2))) +
        4 * C₁ * Real.exp (C₁ + C₁ * M₀) *
          (C_q2 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)) * Real.exp 1)) *
      (sSup ((fun σ ↦ shiftedGaussianNorm 2 0 (fun y ↦ q y σ)) ''
          Set.Icc (s - Real.log s - 1) (s - Real.log s)) +
        1 / (s - Real.log s) ^ 2 + Real.exp (-(K₀ ^ 2 / 128) * (s - Real.log s))) := by
  let E := EuclideanSpace ℝ (Fin n)
  set δ₀ : ℝ := K₀ ^ 2 / 128
  set C_χ : ℝ := 2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2))
  set Λ_lin : ℝ := C₁ + C₁ * M₀
  have hΛ_lin : 0 ≤ Λ_lin := by positivity
  set sbar := s - Real.log s
  have hs_pos : 0 < s := by linarith
  have hsbar_pos : 0 < sbar := by linarith
  have hsbar1_ge : s₀ ≤ sbar - 1 := by linarith
  have hqs_c : Continuous (fun y : E ↦ q y sbar) :=
    hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨trivial, by change s₀ ≤ _; linarith⟩
  have hqs1_c : Continuous (fun y : E ↦ q y (sbar - 1)) :=
    hq_cont.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, hsbar1_ge⟩
  set a1 : E → ℝ := fun y ↦
    Real.exp ((1 + Λ_lin) * 1) * ouDriftSemigroup 1 (fun z ↦ |q z (sbar - 1)|) y
  set G_init : ℝ → E → ℝ := fun u y ↦
    Real.exp ((1 + Λ_lin) * (sbar - u)) *
      ouDriftSemigroup (sbar - u) (fun z ↦ C₁ * outerCutoff K₀ s z) y
  set a2 : E → ℝ := fun y ↦ ∫ u in (sbar - 1)..sbar, G_init u y
  obtain ⟨hG_cont, hG_nn, hG_bdd'⟩ :=
    outerCutoff_duhamel_props (n := n) (K₀ := K₀) (s := s) (a := sbar - 1) (b := sbar) (D := 1)
      hC₁ hΛ_lin (by linarith)
  have hG_bdd : ∀ u ∈ Set.Icc (sbar - 1) sbar, ∀ y,
      G_init u y ≤ Real.exp (1 + Λ_lin) * (2 * C₁) := fun u hu y ↦ by
    simpa only [mul_one] using hG_bdd' u hu y
  have ha1_meas : AEStronglyMeasurable a1 volume :=
    (continuous_const.mul (continuous_ouDriftSemigroup zero_le_one (M := M₀) hqs1_c.abs
      (fun z ↦ by rw [abs_abs]; exact hq_bdd (sbar - 1) hsbar1_ge z))).aestronglyMeasurable
  have ha1_bdd : ∀ y, |a1 y| ≤ Real.exp (1 + Λ_lin) * M₀ := fun y ↦ by
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, mul_one]
    exact mul_le_mul_of_nonneg_left (ouDriftSemigroup_abs_le' hqs1_c.abs.aestronglyMeasurable
      (fun z ↦ by rw [abs_abs]; exact hq_bdd (sbar - 1) hsbar1_ge z) y) (Real.exp_pos _).le
  have ha2_cont : Continuous a2 := continuous_intervalIntegral_of_continuousOn (by linarith)
    hG_cont fun u hu y ↦ by rw [abs_of_nonneg (hG_nn u hu y)]; exact hG_bdd u hu y
  have ha2_bdd : ∀ y, |a2 y| ≤ Real.exp (1 + Λ_lin) * (2 * C₁) := fun y ↦ by
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun u hu ↦ hG_nn u hu y)]
    have hcy : ContinuousOn (fun u ↦ G_init u y) (Set.Icc (sbar - 1) sbar) :=
      hG_cont.comp (continuousOn_id.prodMk continuousOn_const) fun u hu ↦ ⟨hu, trivial⟩
    calc ∫ u in (sbar - 1)..sbar, G_init u y
        ≤ ∫ _ in (sbar - 1)..sbar, Real.exp (1 + Λ_lin) * (2 * C₁) :=
          intervalIntegral.integral_mono_on (by linarith)
            (hcy.intervalIntegrable_of_Icc (by linarith))
            intervalIntegrable_const fun u hu ↦ hG_bdd u hu y
      _ = Real.exp (1 + Λ_lin) * (2 * C₁) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  set c3 : ℝ := (C₁ / (sbar - 1) ^ 2) * Real.exp Λ_lin
  set c4 : ℝ := (C₁ / (sbar - 1) ^ 2) * Real.exp Λ_lin * ((1 + 2 * (n : ℝ)) * Real.exp 1)
  have hproj := shiftedGaussianNorm_two_le_of_duhamel_bound (f := fun y ↦ q y sbar)
    (a1 := a1) (a2 := a2) (c3 := c3) (c4 := c4) hK₀.le (by positivity) (by positivity)
    (by positivity) (by positivity) hqs_c.aestronglyMeasurable ⟨M₀, hq_bdd sbar (by linarith)⟩
    ha1_meas ha1_bdd ha2_cont.aestronglyMeasurable ha2_bdd (fun y ↦ by
      have h1 := velazquez_linear_comparison hK₀ hM₀ hC₁ ha' hs₀ hq_cont hq_c2 hq_diff hq_bdd
        hq_pde hα hN hs_ge hsbar_ge hsbar_ratio le_rfl (by linarith : sbar - 1 ≤ sbar) y
      rw [show sbar - (sbar - 1) = 1 by ring] at h1
      dsimp only [a1, a2, G_init, c3, c4, Λ_lin]
      simp only [mul_one, one_mul] at h1 ⊢; linarith)
  set S_init := sSup ((fun σ ↦ shiftedGaussianNorm 2 0 (fun y ↦ q y σ)) ''
    Set.Icc (sbar - 1) sbar)
  have hS_bdd : BddAbove ((fun σ ↦ shiftedGaussianNorm 2 0 (fun y ↦ q y σ)) ''
      Set.Icc (sbar - 1) sbar) := by
    refine ⟨M₀, ?_⟩; rintro _ ⟨σ, hσ, rfl⟩
    have hσ_c : Continuous (fun y : E ↦ q y σ) :=
      hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
        fun _ ↦ ⟨trivial, by change s₀ ≤ _; linarith [hσ.1]⟩
    exact shiftedGaussianNorm_le_of_bdd two_pos le_rfl hM₀.le hσ_c.aestronglyMeasurable
      (hq_bdd σ (by linarith [hσ.1]))
  have hS_nn : 0 ≤ S_init :=
    (shiftedGaussianNorm_nonneg le_rfl (fun y ↦ q y (sbar - 1))).trans
      (le_csSup hS_bdd ⟨sbar - 1, ⟨le_rfl, by linarith⟩, rfl⟩)
  have hT1 : shiftedGaussianNorm 2 K₀ a1 ≤ Real.exp (1 + Λ_lin) * C_one * S_init := by
    rw [shiftedGaussianNorm_const_mul two_pos hK₀.le (Real.exp_pos _).le, mul_one]
    have h1 := hC_one hM₀.le hqs1_c.abs.aestronglyMeasurable
      (fun z ↦ by rw [abs_abs]; exact hq_bdd (sbar - 1) hsbar1_ge z)
    have habs_eq : shiftedGaussianNorm 2 0 (fun z ↦ |q z (sbar - 1)|) =
        shiftedGaussianNorm 2 0 (fun z ↦ q z (sbar - 1)) := by
      exact shiftedGaussianNorm_abs _ _ _
    rw [habs_eq] at h1
    have h2 := le_csSup hS_bdd ⟨sbar - 1, ⟨le_rfl, by linarith⟩, rfl⟩
    calc Real.exp (1 + Λ_lin) * shiftedGaussianNorm 2 K₀
          (ouDriftSemigroup 1 fun z ↦ |q z (sbar - 1)|)
        ≤ Real.exp (1 + Λ_lin) * (C_one * S_init) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hC_one_pos.le))
            (Real.exp_pos _).le
      _ = _ := by ring
  have hT2 : shiftedGaussianNorm 2 K₀ a2 ≤
      Real.exp (1 + Λ_lin) * C₁ * C_χ * Real.exp (-δ₀ * sbar) := by
    have h1 := shiftedGaussianNorm_two_integral_le (by linarith) hK₀.le (by positivity)
      hG_cont hG_nn hG_bdd
      (g_bd := fun _ ↦ Real.exp (1 + Λ_lin) * C₁ * C_χ * Real.exp (-δ₀ * sbar))
      intervalIntegrable_const fun u hu ↦ by
        rw [shiftedGaussianNorm_const_mul two_pos hK₀.le (Real.exp_pos _).le]
        set ru := Real.exp (-(sbar - u) / 2) * K₀
        have hru_nn : 0 ≤ ru := by positivity
        have hK_eq : K₀ = Real.exp ((sbar - u) / 2) * ru := by
          dsimp only [ru]; rw [← mul_assoc, ← Real.exp_add,
            show (sbar - u) / 2 + -(sbar - u) / 2 = 0 by ring, Real.exp_zero, one_mul]
        have hru_le : ru ≤ K₀ * Real.sqrt s := by
          have h1 : Real.exp (-(sbar - u) / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hu.2])
          have h2 : 1 ≤ Real.sqrt s := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
          dsimp only [ru]; nlinarith
        have hcon := ouDriftSemigroup_shiftedGaussianNorm_two_le (sub_nonneg.2 hu.2) hru_nn
          (by positivity : 0 ≤ 2 * C₁)
          (continuous_const_mul_outerCutoff (n := n) C₁ K₀ s).aestronglyMeasurable
          (abs_const_mul_outerCutoff_le (n := n) hC₁.le K₀ s)
        have hrad := shiftedGaussianNorm_mono_radius (q := 2)
          (f := fun z ↦ C₁ * outerCutoff K₀ s z) hru_nn hru_le
          (bddAbove_shiftedGaussianNorm_of_bdd two_pos (by positivity : 0 ≤ 2 * C₁)
            (continuous_const_mul_outerCutoff (n := n) C₁ K₀ s).aestronglyMeasurable
            (abs_const_mul_outerCutoff_le (n := n) hC₁.le K₀ s))
        have hcut := outerCutoff_shiftedGaussianNorm_le (n := n) hK₀ hs_pos hlarge
          (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≤ 4)
        have hsbar_le_s : sbar ≤ s := by
          dsimp only [sbar]; linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ s)]
        have hδ₀ : 0 ≤ δ₀ := by positivity
        have hexp_s : Real.exp (-δ₀ * s) ≤ Real.exp (-δ₀ * sbar) :=
          Real.exp_le_exp.2 (by nlinarith)
        have hmul : shiftedGaussianNorm 2 (K₀ * Real.sqrt s)
            (fun z : E ↦ C₁ * outerCutoff K₀ s z) ≤
            C₁ * C_χ * Real.exp (-δ₀ * sbar) := by
          rw [shiftedGaussianNorm_const_mul two_pos (by positivity) hC₁.le]
          calc C₁ * shiftedGaussianNorm 2 (K₀ * Real.sqrt s) (outerCutoff K₀ s)
              ≤ C₁ * (C_χ * Real.exp (-δ₀ * s)) := mul_le_mul_of_nonneg_left hcut hC₁.le
            _ ≤ C₁ * (C_χ * Real.exp (-δ₀ * sbar)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hexp_s (by positivity : (0 : ℝ) ≤ C_χ)) hC₁.le
            _ = C₁ * C_χ * Real.exp (-δ₀ * sbar) := by ring
        calc Real.exp ((1 + Λ_lin) * (sbar - u)) *
              shiftedGaussianNorm 2 K₀
                (ouDriftSemigroup (sbar - u) fun z ↦ C₁ * outerCutoff K₀ s z)
            = Real.exp ((1 + Λ_lin) * (sbar - u)) *
              shiftedGaussianNorm 2 (Real.exp ((sbar - u) / 2) * ru)
                (ouDriftSemigroup (sbar - u) fun z ↦ C₁ * outerCutoff K₀ s z) :=
              congrArg (fun r ↦ Real.exp ((1 + Λ_lin) * (sbar - u)) *
                shiftedGaussianNorm 2 r _) hK_eq
          _ ≤ Real.exp (1 + Λ_lin) * (C₁ * C_χ * Real.exp (-δ₀ * sbar)) :=
              mul_le_mul (Real.exp_le_exp.2 (by nlinarith [hu.1]))
                ((hcon.trans hrad).trans hmul) (shiftedGaussianNorm_nonneg (by positivity) _)
                (Real.exp_pos _).le
          _ = _ := by ring
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    simpa only [sub_sub_cancel, one_mul] using h1
  have hT3 : c3 * shiftedGaussianNorm 2 K₀ (fun y : E ↦ ‖y‖ ^ 2) + c4 ≤
      4 * C₁ * Real.exp Λ_lin * (C_q2 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)) * Real.exp 1) *
        (1 / sbar ^ 2) := by
    have hq2 := (hC_q2 K₀ hK₀.le).2
    have hinv : C₁ / (sbar - 1) ^ 2 ≤ 4 * C₁ / sbar ^ 2 := by
      have hhalf : sbar / 2 ≤ sbar - 1 := by linarith
      have hsq : sbar ^ 2 / 4 ≤ (sbar - 1) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hhalf 2; linarith
      rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hsbar_pos)]
      nlinarith
    calc c3 * shiftedGaussianNorm 2 K₀ (fun y : E ↦ ‖y‖ ^ 2) + c4
        ≤ c3 * (C_q2 * (K₀ ^ 2 + 1)) + c4 := by gcongr
      _ = (C₁ / (sbar - 1) ^ 2) * Real.exp Λ_lin *
            (C_q2 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)) * Real.exp 1) := by
          dsimp only [c3, c4]; ring
      _ ≤ (4 * C₁ / sbar ^ 2) * Real.exp Λ_lin *
            (C_q2 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)) * Real.exp 1) := by gcongr
      _ = _ := by ring
  have hsum := weighted_sum3_le (by positivity : 0 ≤ Real.exp (1 + Λ_lin) * C_one)
    (by positivity : 0 ≤ Real.exp (1 + Λ_lin) * C₁ * C_χ)
    (by positivity : 0 ≤ 4 * C₁ * Real.exp Λ_lin *
      (C_q2 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)) * Real.exp 1))
    hS_nn (by positivity : 0 ≤ 1 / sbar ^ 2) (Real.exp_pos (-δ₀ * sbar)).le
  linarith

/-- Hypercontractive $L^{4, r_s(u)}_\rho \leftarrow L^{2, r_s(u - \log 4)}_\rho$ bootstrap step. -/
theorem velazquez_l4_step
    {n : ℕ} {K₀ M₀ C₁ a' s₀ C_hyp C_q4 : ℝ}
    (hK₀ : 0 < K₀) (hM₀ : 0 < M₀) (hC₁ : 0 < C₁) (ha' : 0 < a') (hs₀ : 1 ≤ s₀)
    (hC_hyp_pos : 0 < C_hyp)
    (hC_hyp : ∀ {r M : ℝ}, 0 ≤ r → 0 ≤ M → ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ},
      AEStronglyMeasurable f volume → (∀ y, |f y| ≤ M) →
      shiftedGaussianNorm 4 (2 * r) (ouDriftSemigroup (Real.log 4) f) ≤
        C_hyp * shiftedGaussianNorm 2 r f)
    (hC_q4_pos : 0 < C_q4)
    (hC_q4 : ∀ r ≥ 0,
      BddAbove ((fun ξ : EuclideanSpace ℝ (Fin n) ↦
          (∫ y : EuclideanSpace ℝ (Fin n),
            |(‖y‖ ^ 2 : ℝ)| ^ (4 : ℝ) * TauCeti.heatKernel 1 (y - ξ)) ^ (1 / 4 : ℝ)) ''
        Metric.closedBall 0 r) ∧
      shiftedGaussianNorm 4 r (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2) ≤ C_q4 * (r ^ 2 + 1))
    {q α_coeff N_rem : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hq_cont : ContinuousOn (Function.uncurry q) (Set.univ ×ˢ Set.Ici s₀))
    (hq_c2 : ∀ s ≥ s₀, ContDiff ℝ 2 (fun y ↦ q y s))
    (hq_diff : ∀ y : EuclideanSpace ℝ (Fin n), ∀ s > s₀, DifferentiableAt ℝ (q y) s)
    (hq_bdd : ∀ s ≥ s₀, ∀ y : EuclideanSpace ℝ (Fin n), |q y s| ≤ M₀)
    (hq_pde : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), deriv (q y) s =
      ornsteinUhlenbeckShiftOp (fun z ↦ q z s) y + α_coeff y s * q y s + N_rem y s)
    (hα : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), α_coeff y s ≤ C₁ / s ^ a')
    (hN : ∀ s > s₀, ∀ y : EuclideanSpace ℝ (Fin n), |N_rem y s| ≤
      C₁ * ((q y s) ^ 2 + (‖y‖ ^ 2 + 1) / s ^ 2 + (if 2 * K₀ * Real.sqrt s ≤ ‖y‖ then 1 else 0)))
    {s u : ℝ} (hs_ge : 1 ≤ s) (hsbar_ge : s₀ + 2 ≤ s - Real.log s)
    (hsbar_ratio : 49 / 64 * s ≤ s - Real.log s - 1) (hlarge : 1 ≤ 25 / 64 * (K₀ ^ 2 * s))
    (hu1 : s - Real.log s + Real.log 4 ≤ u) (hu2 : u ≤ s) :
    shiftedGaussianNorm 4 (K₀ * Real.exp ((u - (s - Real.log s)) / 2)) (fun y ↦ q y u) ≤
      (4 * (Real.exp ((1 + (C₁ + C₁ * M₀)) * Real.log 4) * C_hyp +
        Real.log 4 * Real.exp ((1 + (C₁ + C₁ * M₀)) * Real.log 4) * C₁ *
          (2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2))) +
        C₁ * Real.exp ((C₁ + C₁ * M₀) * Real.log 4) *
          (Real.log 4 * C_q4 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)) * 4))) *
      (shiftedGaussianNorm 2
          (K₀ * Real.exp ((u - Real.log 4 - (s - Real.log s)) / 2))
          (fun y ↦ q y (u - Real.log 4)) +
        Real.exp (u - (s - Real.log s)) / (s - Real.log s) ^ 2 +
        Real.exp (-(K₀ ^ 2 / 128) * s)) := by
  let E := EuclideanSpace ℝ (Fin n)
  set δ₀ : ℝ := K₀ ^ 2 / 128
  set C_χ : ℝ := 2 * (1 + (2 : ℝ) ^ ((n : ℝ) / 2))
  set Λ_lin : ℝ := C₁ + C₁ * M₀
  have hΛ_lin : 0 ≤ Λ_lin := by positivity
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hexp_log4_half : Real.exp (Real.log 4 / 2) = 2 := by
    rw [show Real.log 4 / 2 = Real.log 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring,
      Real.exp_log two_pos]
  set sbar := s - Real.log s
  have hs_pos : 0 < s := by linarith
  have hsbar_pos : 0 < sbar := by linarith
  set t₀ := u - Real.log 4
  have ht₀_ge : s₀ ≤ t₀ := by linarith
  have ht₀_sbar : sbar ≤ t₀ := by linarith
  set ru := K₀ * Real.exp ((u - sbar) / 2)
  set rt₀ := K₀ * Real.exp ((t₀ - sbar) / 2)
  have hru_nn : 0 ≤ ru := by positivity
  have hrt₀_nn : 0 ≤ rt₀ := by positivity
  have hru_eq : ru = 2 * rt₀ := by
    calc ru = K₀ * Real.exp (Real.log 4 / 2 + (t₀ - sbar) / 2) := by
            dsimp only [ru, t₀]; congr 2; ring
      _ = K₀ * (Real.exp (Real.log 4 / 2) * Real.exp ((t₀ - sbar) / 2)) := by rw [Real.exp_add]
      _ = 2 * rt₀ := by rw [hexp_log4_half]; dsimp only [rt₀]; ring
  have hqu_c : Continuous (fun y : E ↦ q y u) :=
    hq_cont.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ ↦ ⟨trivial, by change s₀ ≤ _; linarith⟩
  have hqt₀_c : Continuous (fun y : E ↦ q y t₀) :=
    hq_cont.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦ ⟨trivial, ht₀_ge⟩
  set a1 : E → ℝ := fun y ↦
    Real.exp ((1 + Λ_lin) * Real.log 4) * ouDriftSemigroup (Real.log 4) (fun z ↦ |q z t₀|) y
  set G4 : ℝ → E → ℝ := fun v y ↦
    Real.exp ((1 + Λ_lin) * (u - v)) *
      ouDriftSemigroup (u - v) (fun z ↦ C₁ * outerCutoff K₀ s z) y
  set a2 : E → ℝ := fun y ↦ ∫ v in t₀..u, G4 v y
  obtain ⟨hG_cont, hG_nn, hG_bdd⟩ :=
    outerCutoff_duhamel_props (n := n) (K₀ := K₀) (s := s) (a := t₀) (b := u) (D := Real.log 4)
      hC₁ hΛ_lin (by dsimp only [t₀]; linarith)
  have ha1_meas : AEStronglyMeasurable a1 volume :=
    (continuous_const.mul (continuous_ouDriftSemigroup hlog4_pos.le (M := M₀) hqt₀_c.abs
      (fun z ↦ by rw [abs_abs]; exact hq_bdd t₀ ht₀_ge z))).aestronglyMeasurable
  have ha1_bdd : ∀ y, |a1 y| ≤ Real.exp ((1 + Λ_lin) * Real.log 4) * M₀ := fun y ↦ by
    rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (ouDriftSemigroup_abs_le' hqt₀_c.abs.aestronglyMeasurable
      (fun z ↦ by rw [abs_abs]; exact hq_bdd t₀ ht₀_ge z) y) (Real.exp_pos _).le
  have ha2_cont : Continuous a2 := continuous_intervalIntegral_of_continuousOn
    (by dsimp only [t₀]; linarith) hG_cont
    fun v hv y ↦ by rw [abs_of_nonneg (hG_nn v hv y)]; exact hG_bdd v hv y
  have ha2_bdd : ∀ y, |a2 y| ≤ Real.log 4 * (Real.exp ((1 + Λ_lin) * Real.log 4) * (2 * C₁)) :=
    fun y ↦ by
      rw [abs_of_nonneg (intervalIntegral.integral_nonneg (by dsimp only [t₀]; linarith)
        fun v hv ↦ hG_nn v hv y)]
      have hcy : ContinuousOn (fun v ↦ G4 v y) (Set.Icc t₀ u) :=
        hG_cont.comp (continuousOn_id.prodMk continuousOn_const) fun v hv ↦ ⟨hv, trivial⟩
      calc ∫ v in t₀..u, G4 v y
          ≤ ∫ _ in t₀..u, Real.exp ((1 + Λ_lin) * Real.log 4) * (2 * C₁) :=
            intervalIntegral.integral_mono_on (by dsimp only [t₀]; linarith)
              (hcy.intervalIntegrable_of_Icc (by dsimp only [t₀]; linarith))
              intervalIntegrable_const fun v hv ↦ hG_bdd v hv y
        _ = Real.log 4 * (Real.exp ((1 + Λ_lin) * Real.log 4) * (2 * C₁)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul,
              show u - t₀ = Real.log 4 by dsimp only [t₀]; ring]
  set c3 : ℝ := (C₁ / t₀ ^ 2) * Real.exp (Λ_lin * Real.log 4) * Real.log 4
  set c4 : ℝ := (C₁ / t₀ ^ 2) * Real.exp (Λ_lin * Real.log 4) * ((1 + 2 * (n : ℝ)) * 4)
  have hproj := shiftedGaussianNorm_four_le_of_duhamel_bound (f := fun y ↦ q y u)
    (a1 := a1) (a2 := a2) (c3 := c3) (c4 := c4) hru_nn (by positivity) (by positivity)
    (by positivity) (by positivity) hqu_c.aestronglyMeasurable ⟨M₀, hq_bdd u (by linarith)⟩
    ha1_meas ha1_bdd ha2_cont.aestronglyMeasurable ha2_bdd (fun y ↦ by
      have h1 := velazquez_linear_comparison hK₀ hM₀ hC₁ ha' hs₀ hq_cont hq_c2 hq_diff hq_bdd
        hq_pde hα hN hs_ge hsbar_ge hsbar_ratio (by dsimp only [sbar, t₀] at ht₀_sbar ⊢; linarith)
        (by dsimp only [t₀]; linarith : t₀ ≤ u) y
      rw [show u - t₀ = Real.log 4 by dsimp only [t₀]; ring, Real.exp_log (by norm_num)] at h1
      dsimp only [a1, a2, G4, c3, c4, Λ_lin]; linarith)
  have hT1 : shiftedGaussianNorm 4 ru a1 ≤
      Real.exp ((1 + Λ_lin) * Real.log 4) * C_hyp *
        shiftedGaussianNorm 2 rt₀ (fun y ↦ q y t₀) := by
    rw [shiftedGaussianNorm_const_mul (by norm_num) hru_nn (Real.exp_pos _).le, hru_eq]
    have h1 := hC_hyp hrt₀_nn hM₀.le hqt₀_c.abs.aestronglyMeasurable
      (fun z ↦ by rw [abs_abs]; exact hq_bdd t₀ ht₀_ge z)
    have habs_eq : shiftedGaussianNorm 2 rt₀ (fun z ↦ |q z t₀|) =
        shiftedGaussianNorm 2 rt₀ (fun z ↦ q z t₀) := by
      exact shiftedGaussianNorm_abs _ _ _
    rw [habs_eq] at h1
    calc Real.exp ((1 + Λ_lin) * Real.log 4) *
          shiftedGaussianNorm 4 (2 * rt₀) (ouDriftSemigroup (Real.log 4) fun z ↦ |q z t₀|)
        ≤ Real.exp ((1 + Λ_lin) * Real.log 4) *
            (C_hyp * shiftedGaussianNorm 2 rt₀ (fun z ↦ q z t₀)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = _ := by ring
  have hT2 : shiftedGaussianNorm 4 ru a2 ≤
      Real.log 4 * Real.exp ((1 + Λ_lin) * Real.log 4) * C₁ * C_χ * Real.exp (-δ₀ * s) := by
    have h1 := shiftedGaussianNorm_four_integral_le (by dsimp only [t₀]; linarith) hru_nn
      (by positivity) (by positivity) hG_cont hG_nn hG_bdd
      (B := Real.exp ((1 + Λ_lin) * Real.log 4) * C₁ * C_χ * Real.exp (-δ₀ * s)) fun v hv ↦ by
        rw [shiftedGaussianNorm_const_mul (by norm_num) hru_nn (Real.exp_pos _).le]
        set rv := K₀ * Real.exp ((v - sbar) / 2)
        have hrv_nn : 0 ≤ rv := by positivity
        have hr_eq : ru = Real.exp ((u - v) / 2) * rv := by
          dsimp only [ru, rv]; rw [← mul_left_comm, ← Real.exp_add]; congr 2; ring
        have hrv_le : rv ≤ K₀ * Real.sqrt s := by
          dsimp only [rv]
          have hsqrt_eq : Real.exp ((s - sbar) / 2) = Real.sqrt s := by
            rw [show s - sbar = Real.log s by dsimp only [sbar]; ring, Real.sqrt_eq_rpow,
              Real.rpow_def_of_pos hs_pos]; congr 1; ring
          rw [← hsqrt_eq]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hv.2])) hK₀.le
        rw [hr_eq]
        have hcon := ouDriftSemigroup_shiftedGaussianNorm_four_le (sub_nonneg.2 hv.2) hrv_nn
          (by positivity : 0 ≤ 2 * C₁)
          (continuous_const_mul_outerCutoff (n := n) C₁ K₀ s).aestronglyMeasurable
          (abs_const_mul_outerCutoff_le (n := n) hC₁.le K₀ s)
        have hrad := shiftedGaussianNorm_mono_radius (q := 4)
          (f := fun z ↦ C₁ * outerCutoff K₀ s z) hrv_nn hrv_le
          (bddAbove_shiftedGaussianNorm_of_bdd (by norm_num) (by positivity : 0 ≤ 2 * C₁)
            (continuous_const_mul_outerCutoff (n := n) C₁ K₀ s).aestronglyMeasurable
            (abs_const_mul_outerCutoff_le (n := n) hC₁.le K₀ s))
        have hcut := outerCutoff_shiftedGaussianNorm_le (n := n) hK₀ hs_pos hlarge
          (by norm_num : (1 : ℝ) ≤ 4) le_rfl
        have hmul : shiftedGaussianNorm 4 (K₀ * Real.sqrt s)
            (fun z : E ↦ C₁ * outerCutoff K₀ s z) ≤
            C₁ * C_χ * Real.exp (-δ₀ * s) := by
          rw [shiftedGaussianNorm_const_mul (by norm_num) (by positivity) hC₁.le]
          calc C₁ * shiftedGaussianNorm 4 (K₀ * Real.sqrt s) (outerCutoff K₀ s)
              ≤ C₁ * (C_χ * Real.exp (-δ₀ * s)) := mul_le_mul_of_nonneg_left hcut hC₁.le
            _ = C₁ * C_χ * Real.exp (-δ₀ * s) := by ring
        calc Real.exp ((1 + Λ_lin) * (u - v)) *
              shiftedGaussianNorm 4 (Real.exp ((u - v) / 2) * rv)
                (ouDriftSemigroup (u - v) fun z ↦ C₁ * outerCutoff K₀ s z)
            ≤ Real.exp ((1 + Λ_lin) * Real.log 4) * (C₁ * C_χ * Real.exp (-δ₀ * s)) :=
              mul_le_mul (Real.exp_le_exp.2 (by dsimp only [t₀] at hv; nlinarith [hv.1]))
                ((hcon.trans hrad).trans hmul) (shiftedGaussianNorm_nonneg (by positivity) _)
                (Real.exp_pos _).le
          _ = _ := by ring
    rw [show u - t₀ = Real.log 4 by dsimp only [t₀]; ring] at h1
    linarith
  have hT3 : c3 * shiftedGaussianNorm 4 ru (fun y : E ↦ ‖y‖ ^ 2) + c4 ≤
      C₁ * Real.exp (Λ_lin * Real.log 4) *
        (Real.log 4 * C_q4 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)) * 4) *
        (Real.exp (u - sbar) / sbar ^ 2) := by
    have hq4 := (hC_q4 ru hru_nn).2
    have hinv : C₁ / t₀ ^ 2 ≤ C₁ / sbar ^ 2 :=
      div_le_div_of_nonneg_left hC₁.le (sq_pos_of_pos hsbar_pos)
        (pow_le_pow_left₀ hsbar_pos.le ht₀_sbar 2)
    have hru2 : ru ^ 2 + 1 ≤ (K₀ ^ 2 + 1) * Real.exp (u - sbar) := by
      have h1 : ru ^ 2 = K₀ ^ 2 * Real.exp (u - sbar) := by
        dsimp only [ru]; rw [mul_pow, sq (Real.exp _), ← Real.exp_add]; congr 2; ring
      have h2 : 1 ≤ Real.exp (u - sbar) := Real.one_le_exp (by linarith)
      nlinarith
    have h1 : 1 ≤ Real.exp (u - sbar) := Real.one_le_exp (by linarith)
    calc c3 * shiftedGaussianNorm 4 ru (fun y : E ↦ ‖y‖ ^ 2) + c4
        ≤ c3 * (C_q4 * ((K₀ ^ 2 + 1) * Real.exp (u - sbar))) + c4 * Real.exp (u - sbar) := by
          refine add_le_add (mul_le_mul_of_nonneg_left
            (hq4.trans (mul_le_mul_of_nonneg_left hru2 hC_q4_pos.le)) (by positivity)) ?_
          exact le_mul_of_one_le_right (by positivity) h1
      _ = (C₁ / t₀ ^ 2) * Real.exp (Λ_lin * Real.log 4) *
            (Real.log 4 * C_q4 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)) * 4) *
            Real.exp (u - sbar) := by dsimp only [c3, c4]; ring
      _ ≤ (C₁ / sbar ^ 2) * Real.exp (Λ_lin * Real.log 4) *
            (Real.log 4 * C_q4 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)) * 4) *
            Real.exp (u - sbar) := by gcongr
      _ = _ := by ring
  have hsum := weighted_sum3_le (by positivity : 0 ≤ Real.exp ((1 + Λ_lin) * Real.log 4) * C_hyp)
    (by positivity : 0 ≤ Real.log 4 * Real.exp ((1 + Λ_lin) * Real.log 4) * C₁ * C_χ)
    (by positivity : 0 ≤ C₁ * Real.exp (Λ_lin * Real.log 4) *
      (Real.log 4 * C_q4 * (K₀ ^ 2 + 1) + (1 + 2 * (n : ℝ)) * 4))
    (shiftedGaussianNorm_nonneg (q := 2) hrt₀_nn (fun y ↦ q y t₀))
    (by positivity : 0 ≤ Real.exp (u - sbar) / sbar ^ 2)
    (Real.exp_pos (-δ₀ * s)).le
  linarith

end PaperLib.SemilinearHeat
