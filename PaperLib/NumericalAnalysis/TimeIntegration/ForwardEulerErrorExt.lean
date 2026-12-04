module

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local Truncation and Global Error Bounds for the Forward Euler Method

Forward Euler iteration sequences on normed vector spaces, $O(h^2)$ one-step local truncation
error bounds for $C^1$ trajectories of non-autonomous ordinary differential equations $x'(t) =
f(x(t), t)$ under state and time Lipschitz continuity, exponential discrete Grönwall error
propagation, and $O(h)$ global error estimates for both perturbed and exact forward Euler
discretizations on bounded intervals and on $\mathbb{R}$.

## Main declarations

- `NumericalAnalysis.forwardEulerIterate`, `NumericalAnalysis.forwardEulerIterate_def`,
  `NumericalAnalysis.forwardEulerIterate_zero`, `NumericalAnalysis.forwardEulerIterate_succ`,
  `NumericalAnalysis.forwardEulerIterate_succ_eq_forwardEulerStep`: recursive forward Euler
  sequence on a real vector space and its relation to `forwardEulerStep`.
- `NumericalAnalysis.norm_forwardEuler_local_truncation_le_of_continuousOn`,
  `NumericalAnalysis.norm_forwardEuler_local_truncation_le`: $O(h^2)$ one-step local truncation
  error bounds for forward Euler on Banach spaces.
- `NumericalAnalysis.discrete_gronwall_step_euler`,
  `NumericalAnalysis.discrete_gronwall_step_euler_of_nonneg`: exponential and Grönwall-envelope
  step bounds for linear recurrences $e_{k+1} \le (1 + L h) e_k + h Q$.
- `NumericalAnalysis.norm_perturbedForwardEuler_sub_le_local`,
  `NumericalAnalysis.norm_forwardEulerIterate_sub_le_local`,
  `NumericalAnalysis.norm_forwardEulerIterate_sub_le`: global $O(h + \delta)$ and $O(h)$ error
  estimates on closed intervals and on $\mathbb{R}$.
- `NumericalAnalysis.forwardEulerIterate_id_zero_one`,
  `NumericalAnalysis.norm_forwardEulerIterate_exp_sub_le`: explicit specialization to the scalar
  linear equation $x'(t) = x(t)$.
-/

public section

namespace NumericalAnalysis

section ForwardEulerSequence

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The forward Euler iterate sequence $y_k$ starting at $y_0 = x_0$ with initial time $t_0$ and
step size $h$, defined recursively by $y_{k+1} = y_k + h \cdot f(y_k, t_0 + k h)$. -/
def forwardEulerIterate (f : E → ℝ → E) (t₀ : ℝ) (x₀ : E) (h : ℝ) : ℕ → E
  | 0 => x₀
  | k + 1 =>
    forwardEulerIterate f t₀ x₀ h k +
      h • f (forwardEulerIterate f t₀ x₀ h k) (t₀ + (k : ℝ) * h)

/-- Closed-form recursion formula for `forwardEulerIterate`. -/
theorem forwardEulerIterate_def (f : E → ℝ → E) (t₀ : ℝ) (x₀ : E) (h : ℝ) :
    forwardEulerIterate f t₀ x₀ h =
      fun k ↦ Nat.rec x₀ (fun j prev ↦ prev + h • f prev (t₀ + (j : ℝ) * h)) k := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    change forwardEulerIterate f t₀ x₀ h k +
        h • f (forwardEulerIterate f t₀ x₀ h k) (t₀ + (k : ℝ) * h) =
      Nat.rec x₀ (fun j prev ↦ prev + h • f prev (t₀ + (j : ℝ) * h)) k +
        h • f (Nat.rec x₀ (fun j prev ↦ prev + h • f prev (t₀ + (j : ℝ) * h)) k)
          (t₀ + (k : ℝ) * h)
    rw [ih]

/-- Base step $k = 0$ of `forwardEulerIterate` equals the initial state $x_0$. -/
@[simp, grind =] theorem forwardEulerIterate_zero (f : E → ℝ → E) (t₀ : ℝ) (x₀ : E) (h : ℝ) :
    forwardEulerIterate f t₀ x₀ h 0 = x₀ := by
  rw [forwardEulerIterate]

/-- Recursive step $k + 1$ of `forwardEulerIterate`. -/
@[simp, grind =] theorem forwardEulerIterate_succ (f : E → ℝ → E) (t₀ : ℝ) (x₀ : E) (h : ℝ)
    (k : ℕ) :
    forwardEulerIterate f t₀ x₀ h (k + 1) =
      forwardEulerIterate f t₀ x₀ h k +
        h • f (forwardEulerIterate f t₀ x₀ h k) (t₀ + (k : ℝ) * h) := by
  rw [forwardEulerIterate]

/-- Each recursive step of `forwardEulerIterate` agrees with `forwardEulerStep` applied to the
frozen-time vector field $u \mapsto f(u, t_0 + k h)$. -/
theorem forwardEulerIterate_succ_eq_forwardEulerStep (f : E → ℝ → E) (t₀ : ℝ) (x₀ : E) (h : ℝ)
    (k : ℕ) :
    forwardEulerIterate f t₀ x₀ h (k + 1) =
      forwardEulerStep (fun u ↦ f u (t₀ + (k : ℝ) * h)) h (forwardEulerIterate f t₀ x₀ h k) := by
  rw [forwardEulerIterate_succ, forwardEulerStep_apply]

end ForwardEulerSequence

section LocalTruncation

private lemma integral_sub_left_eq_half_sq (t_k h : ℝ) :
    (∫ t in t_k..(t_k + h), (t - t_k)) = h ^ 2 / 2 := by
  have hderiv : ∀ t ∈ Set.uIcc t_k (t_k + h),
      HasDerivAt (fun s ↦ (s - t_k) ^ 2 / 2) (t - t_k) t := by
    intro t _
    have h1 : HasDerivAt (fun s ↦ s - t_k) 1 t := (hasDerivAt_id t).sub_const t_k
    have h2 : HasDerivAt (fun s ↦ (s - t_k) ^ 2) (2 * (t - t_k) ^ 1 * 1) t := h1.pow 2
    simpa [pow_one, mul_comm] using h2.div_const 2
  have hint : IntervalIntegrable (fun t ↦ t - t_k) MeasureTheory.volume t_k (t_k + h) :=
    (continuous_id.sub continuous_const).intervalIntegrable t_k (t_k + h)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma norm_traj_sub_le_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {x : ℝ → E} {f : E → ℝ → E} {t_k h M : ℝ}
    (hx_cont : ContinuousOn x (Set.Icc t_k (t_k + h)))
    (hx_deriv : ∀ t ∈ Set.Ioo t_k (t_k + h), HasDerivAt x (f (x t) t) t)
    (hf_cont : ContinuousOn (fun t ↦ f (x t) t) (Set.Icc t_k (t_k + h)))
    (hf_bound : ∀ t ∈ Set.Icc t_k (t_k + h), ‖f (x t) t‖ ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc t_k (t_k + h)) :
    ‖x t - x t_k‖ ≤ M * (t - t_k) := by
  have hsub_icc : Set.Icc t_k t ⊆ Set.Icc t_k (t_k + h) := Set.Icc_subset_Icc_right ht.2
  have hsub_ioo : Set.Ioo t_k t ⊆ Set.Ioo t_k (t_k + h) := Set.Ioo_subset_Ioo_right ht.2
  have hint : IntervalIntegrable (fun s ↦ f (x s) s) MeasureTheory.volume t_k t :=
    (hf_cont.mono hsub_icc).intervalIntegrable_of_Icc ht.1
  have hftc : (∫ s in t_k..t, f (x s) s) = x t - x t_k :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hx_cont.mono hsub_icc) (fun s hs ↦ hx_deriv s (hsub_ioo hs)) hint
  rw [← hftc]
  have hle : ∀ s ∈ Set.uIoc t_k t, ‖f (x s) s‖ ≤ M := by
    intro s hs
    rw [Set.uIoc_of_le ht.1] at hs
    exact hf_bound s (hsub_icc (Set.Ioc_subset_Icc_self hs))
  calc
    ‖∫ s in t_k..t, f (x s) s‖ ≤ M * |t - t_k| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hle
    _ = M * (t - t_k) := by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]

private lemma continuousOn_field_along_traj {E : Type*} [NormedAddCommGroup E]
    {x : ℝ → E} {f : E → ℝ → E} {a b L_x L_t : ℝ}
    (hL_x : 0 ≤ L_x) (hL_t : 0 ≤ L_t) (hx_cont : ContinuousOn x (Set.Icc a b))
    (hf_x : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ‖f (x s) t - f (x t) t‖ ≤ L_x * ‖x s - x t‖)
    (hf_t : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, ‖f (x s) s - f (x s) t‖ ≤ L_t * |s - t|) :
    ContinuousOn (fun t ↦ f (x t) t) (Set.Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have hx_at := (Metric.continuousOn_iff.mp hx_cont) t₀ ht₀
  have hL_x_pos : 0 < L_x + 1 := by linarith
  have hL_t_pos : 0 < L_t + 1 := by linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hx_at (ε / (2 * (L_x + 1))) (by positivity)
  refine ⟨min δ₁ (ε / (2 * (L_t + 1))), by positivity, fun t ht hdist ↦ ?_⟩
  have hdist₁ : dist t t₀ < δ₁ := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdist₂ : dist t t₀ < ε / (2 * (L_t + 1)) := lt_of_lt_of_le hdist (min_le_right _ _)
  have hx_dist : ‖x t - x t₀‖ < ε / (2 * (L_x + 1)) := by
    simpa [dist_eq_norm] using hδ₁ t ht hdist₁
  have ht_dist : |t - t₀| < ε / (2 * (L_t + 1)) := by
    simpa [Real.dist_eq] using hdist₂
  have hterm₁ : L_t * |t - t₀| < ε / 2 := by
    have h1 : L_t * |t - t₀| ≤ (L_t + 1) * |t - t₀| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h2 : (L_t + 1) * |t - t₀| < (L_t + 1) * (ε / (2 * (L_t + 1))) :=
      mul_lt_mul_of_pos_left ht_dist hL_t_pos
    have h3 : (L_t + 1) * (ε / (2 * (L_t + 1))) = ε / 2 := by
      field_simp [hL_t_pos.ne']
    linarith
  have hterm₂ : L_x * ‖x t - x t₀‖ < ε / 2 := by
    have h1 : L_x * ‖x t - x t₀‖ ≤ (L_x + 1) * ‖x t - x t₀‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h2 : (L_x + 1) * ‖x t - x t₀‖ < (L_x + 1) * (ε / (2 * (L_x + 1))) :=
      mul_lt_mul_of_pos_left hx_dist hL_x_pos
    have h3 : (L_x + 1) * (ε / (2 * (L_x + 1))) = ε / 2 := by
      field_simp [hL_x_pos.ne']
    linarith
  rw [dist_eq_norm]
  calc
    ‖f (x t) t - f (x t₀) t₀‖
      ≤ ‖f (x t) t - f (x t) t₀‖ + ‖f (x t) t₀ - f (x t₀) t₀‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L_t * |t - t₀| + L_x * ‖x t - x t₀‖ := add_le_add (hf_t t ht t₀ ht₀) (hf_x t ht t₀ ht₀)
    _ < ε / 2 + ε / 2 := add_lt_add hterm₁ hterm₂
    _ = ε := add_halves ε

/-- One-step local truncation error bound $\|(x(t_k) + h f(x(t_k), t_k)) - x(t_k + h)\| \le
\frac{h^2}{2}(L_t + M L_x)$ when $t \mapsto f(x(t), t)$ is continuous on $[t_k, t_k + h]$ and
$f$ is Lipschitz at $t_k$ and bounded by $M$ along $x$. -/
theorem norm_forwardEuler_local_truncation_le_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {x : ℝ → E} {f : E → ℝ → E}
    {t_k h L_x L_t M : ℝ} (hh : 0 ≤ h) (hL_x : 0 ≤ L_x)
    (hx_cont : ContinuousOn x (Set.Icc t_k (t_k + h)))
    (hx_deriv : ∀ t ∈ Set.Ioo t_k (t_k + h), HasDerivAt x (f (x t) t) t)
    (hf_cont : ContinuousOn (fun t ↦ f (x t) t) (Set.Icc t_k (t_k + h)))
    (hf_x : ∀ t ∈ Set.Icc t_k (t_k + h), ‖f (x t) t_k - f (x t_k) t_k‖ ≤ L_x * ‖x t - x t_k‖)
    (hf_t : ∀ t ∈ Set.Icc t_k (t_k + h), ‖f (x t) t - f (x t) t_k‖ ≤ L_t * |t - t_k|)
    (hf_bound : ∀ t ∈ Set.Icc t_k (t_k + h), ‖f (x t) t‖ ≤ M) :
    ‖x t_k + h • f (x t_k) t_k - x (t_k + h)‖ ≤ (h ^ 2 / 2) * (L_t + M * L_x) := by
  have hle_end : t_k ≤ t_k + h := le_add_of_nonneg_right hh
  have hint_f : IntervalIntegrable (fun t ↦ f (x t) t) MeasureTheory.volume t_k (t_k + h) :=
    hf_cont.intervalIntegrable_of_Icc hle_end
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ f (x t_k) t_k)
      MeasureTheory.volume t_k (t_k + h) := intervalIntegrable_const
  have hftc : (∫ t in t_k..(t_k + h), f (x t) t) = x (t_k + h) - x t_k :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle_end hx_cont hx_deriv hint_f
  have hconst_int : (∫ _ in t_k..(t_k + h), f (x t_k) t_k) = h • f (x t_k) t_k := by
    rw [intervalIntegral.integral_const, add_sub_cancel_left]
  have herr_eq : x t_k + h • f (x t_k) t_k - x (t_k + h) =
      ∫ t in t_k..(t_k + h), (f (x t_k) t_k - f (x t) t) := by
    rw [intervalIntegral.integral_sub hint_c hint_f, hconst_int, hftc]
    abel
  have hintegrand_le : ∀ t ∈ Set.Icc t_k (t_k + h),
      ‖f (x t_k) t_k - f (x t) t‖ ≤ (L_t + M * L_x) * (t - t_k) := by
    intro t ht
    have hx_diff : ‖x t - x t_k‖ ≤ M * (t - t_k) :=
      norm_traj_sub_le_of_bound hx_cont hx_deriv hf_cont hf_bound ht
    calc
      ‖f (x t_k) t_k - f (x t) t‖ = ‖f (x t) t - f (x t_k) t_k‖ := norm_sub_rev _ _
      _ ≤ ‖f (x t) t - f (x t) t_k‖ + ‖f (x t) t_k - f (x t_k) t_k‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ L_t * |t - t_k| + L_x * ‖x t - x t_k‖ := add_le_add (hf_t t ht) (hf_x t ht)
      _ ≤ L_t * (t - t_k) + L_x * (M * (t - t_k)) := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hx_diff hL_x) _
      _ = (L_t + M * L_x) * (t - t_k) := by ring
  have hint_g : IntervalIntegrable (fun t ↦ (L_t + M * L_x) * (t - t_k))
      MeasureTheory.volume t_k (t_k + h) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable _ _
  rw [herr_eq]
  calc
    ‖∫ t in t_k..(t_k + h), (f (x t_k) t_k - f (x t) t)‖
      ≤ ∫ t in t_k..(t_k + h), (L_t + M * L_x) * (t - t_k) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hle_end ?_ hint_g
        exact Filter.Eventually.of_forall fun t ht ↦ hintegrand_le t (Set.Ioc_subset_Icc_self ht)
    _ = (L_t + M * L_x) * ∫ t in t_k..(t_k + h), (t - t_k) :=
        intervalIntegral.integral_const_mul _ _
    _ = (h ^ 2 / 2) * (L_t + M * L_x) := by
        rw [integral_sub_left_eq_half_sq, mul_comm]

/-- One-step local truncation error bound $\|(x(t_k) + h f(x(t_k), t_k)) - x(t_k + h)\| \le
\frac{h^2}{2}(L_t + M L_x)$ on $[t_k, t_k + h]$ when $f$ is Lipschitz in state and time and
bounded by $M$ along $x$. -/
theorem norm_forwardEuler_local_truncation_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {x : ℝ → E} {f : E → ℝ → E}
    {t_k h L_x L_t M : ℝ} (hh : 0 ≤ h) (hL_x : 0 ≤ L_x) (hL_t : 0 ≤ L_t)
    (hx_cont : ContinuousOn x (Set.Icc t_k (t_k + h)))
    (hx_deriv : ∀ t ∈ Set.Ioo t_k (t_k + h), HasDerivAt x (f (x t) t) t)
    (hf_x : ∀ s ∈ Set.Icc t_k (t_k + h), ∀ t ∈ Set.Icc t_k (t_k + h),
      ‖f (x s) t - f (x t) t‖ ≤ L_x * ‖x s - x t‖)
    (hf_t : ∀ s ∈ Set.Icc t_k (t_k + h), ∀ t ∈ Set.Icc t_k (t_k + h),
      ‖f (x s) s - f (x s) t‖ ≤ L_t * |s - t|)
    (hf_bound : ∀ t ∈ Set.Icc t_k (t_k + h), ‖f (x t) t‖ ≤ M) :
    ‖x t_k + h • f (x t_k) t_k - x (t_k + h)‖ ≤ (h ^ 2 / 2) * (L_t + M * L_x) := by
  have ht_k_mem : t_k ∈ Set.Icc t_k (t_k + h) := ⟨le_rfl, le_add_of_nonneg_right hh⟩
  have hf_cont : ContinuousOn (fun t ↦ f (x t) t) (Set.Icc t_k (t_k + h)) :=
    continuousOn_field_along_traj hL_x hL_t hx_cont hf_x hf_t
  exact norm_forwardEuler_local_truncation_le_of_continuousOn hh hL_x hx_cont hx_deriv hf_cont
    (fun t ht ↦ hf_x t ht t_k ht_k_mem) (fun t ht ↦ hf_t t ht t_k ht_k_mem) hf_bound

end LocalTruncation

section DiscreteGronwallStep

private lemma discrete_gronwall_step_affine_pow_aux {e : ℕ → ℝ} {a b : ℝ} {N : ℕ}
    (ha : 0 ≤ 1 + a) (hstep : ∀ k < N, e (k + 1) ≤ (1 + a) * e k + b) :
    ∀ k ≤ N, e k ≤ (1 + a) ^ k * e 0 + b * ∑ j ∈ Finset.range k, (1 + a) ^ j := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hk
    have ihk := ih (Nat.le_of_lt hkN)
    calc
      e (k + 1) ≤ (1 + a) * e k + b := hstep k hkN
      _ ≤ (1 + a) * ((1 + a) ^ k * e 0 + b * ∑ j ∈ Finset.range k, (1 + a) ^ j) + b :=
        add_le_add_left (mul_le_mul_of_nonneg_left ihk ha) b
      _ = (1 + a) ^ (k + 1) * e 0 +
            b * ((∑ j ∈ Finset.range k, (1 + a) ^ (j + 1)) + 1) := by
        simp only [pow_succ', mul_add, ← mul_assoc, Finset.mul_sum]
        rw [add_assoc]
        congr 1
        exact congr_arg₂ (· + ·) (Finset.sum_congr rfl fun j _ ↦ by ring) (by ring)
      _ = (1 + a) ^ (k + 1) * e 0 + b * ∑ j ∈ Finset.range (k + 1), (1 + a) ^ j := by
        congr 1
        rw [Finset.sum_range_succ', pow_zero]

/-- Exponential step bound for a recurrence $e_{k+1} \le (1 + L h) e_k + h Q$ with $e_0 = 0$,
$L > 0$, $h \ge 0$, and $Q \ge 0$: for every $k \le N$,
$e_k \le \frac{Q}{L}(e^{L h k} - 1)$. -/
theorem discrete_gronwall_step_euler {e : ℕ → ℝ} {L h Q : ℝ} {N : ℕ}
    (hL : 0 < L) (hh : 0 ≤ h) (hQ : 0 ≤ Q) (he0 : e 0 = 0)
    (hstep : ∀ k < N, e (k + 1) ≤ (1 + L * h) * e k + h * Q) :
    ∀ k ≤ N, e k ≤ (Q / L) * (Real.exp (L * h * (k : ℝ)) - 1) := by
  intro k hk
  have ha : 0 ≤ 1 + L * h := by positivity
  have hpow := discrete_gronwall_step_affine_pow_aux ha hstep k hk
  rw [he0, mul_zero, zero_add] at hpow
  have hgeom : L * (h * ∑ j ∈ Finset.range k, (1 + L * h) ^ j) = (1 + L * h) ^ k - 1 := by
    have hgs := geom_sum_mul (1 + L * h) k
    have hsub : (1 + L * h) - 1 = L * h := by ring
    rw [hsub] at hgs
    linarith
  have hexp_pow : (1 + L * h) ^ k ≤ Real.exp (L * h * (k : ℝ)) := by
    calc
      (1 + L * h) ^ k ≤ Real.exp (L * h) ^ k :=
        pow_le_pow_left₀ ha (by linarith [Real.add_one_le_exp (L * h)]) k
      _ = Real.exp ((k : ℝ) * (L * h)) := (Real.exp_nat_mul (L * h) k).symm
      _ = Real.exp (L * h * (k : ℝ)) := by ring_nf
  have hsum_le : h * ∑ j ∈ Finset.range k, (1 + L * h) ^ j ≤
      (Real.exp (L * h * (k : ℝ)) - 1) / L := by
    rw [le_div_iff₀ hL]
    linarith
  calc
    e k ≤ (h * Q) * ∑ j ∈ Finset.range k, (1 + L * h) ^ j := hpow
    _ = Q * (h * ∑ j ∈ Finset.range k, (1 + L * h) ^ j) := by ring
    _ ≤ Q * ((Real.exp (L * h * (k : ℝ)) - 1) / L) :=
        mul_le_mul_of_nonneg_left hsum_le hQ
    _ = (Q / L) * (Real.exp (L * h * (k : ℝ)) - 1) := by ring

/-- Unified Grönwall-envelope step bound for $e_{k+1} \le (1 + L h) e_k + h Q$ with $e_0 = 0$,
$L \ge 0$, $h \ge 0$, and $Q \ge 0$ (covering both $L = 0$ and $L > 0$): for every $k \le N$,
$e_k \le Q \cdot \psi_L(k h)$. -/
theorem discrete_gronwall_step_euler_of_nonneg {e : ℕ → ℝ} {L h Q : ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hh : 0 ≤ h) (hQ : 0 ≤ Q) (he0 : e 0 = 0)
    (hstep : ∀ k < N, e (k + 1) ≤ (1 + L * h) * e k + h * Q) :
    ∀ k ≤ N, e k ≤ Q * gronwallEnvelope L ((k : ℝ) * h) := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · intro k hk
    rw [gronwallEnvelope_zero_left]
    have ha : 0 ≤ 1 + 0 * h := by norm_num
    have hpow := discrete_gronwall_step_affine_pow_aux ha hstep k hk
    have h1 : (1 : ℝ) + 0 * h = 1 := by ring
    simp only [h1, one_pow, one_mul, he0, zero_add,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hpow
    linarith [show h * Q * (k : ℝ) = Q * ((k : ℝ) * h) by ring]
  · intro k hk
    rw [gronwallEnvelope_of_ne_zero hL_pos.ne']
    have hbound := discrete_gronwall_step_euler hL_pos hh hQ he0 hstep k hk
    calc
      e k ≤ (Q / L) * (Real.exp (L * h * (k : ℝ)) - 1) := hbound
      _ = Q * ((Real.exp (L * ((k : ℝ) * h)) - 1) / L) := by
        have harg : L * h * (k : ℝ) = L * ((k : ℝ) * h) := by ring
        rw [harg]
        ring

end DiscreteGronwallStep

section GlobalError

/-- Global error estimate on a closed interval $[a, b]$ for a perturbed forward Euler sequence
$y_{k+1} = y_k + h g_k(y_k, t_0 + k h)$ with stage perturbation
$\|g_k(y_k, t_k) - f(y_k, t_k)\| \le \delta$: for every $k \le N$ such that the grid nodes
$t_0 + j h$ ($0 \le j \le N$) lie in $[a, b]$,
$\|y_k - x(t_0 + k h)\| \le
  \left(\frac{\delta}{L_x} + \frac{h}{2}\left(M + \frac{L_t}{L_x}\right)\right)(e^{L_x h k} - 1)$.
-/
theorem norm_perturbedForwardEuler_sub_le_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {x : ℝ → E} {f : E → ℝ → E}
    {g : ℕ → E → ℝ → E} {y : ℕ → E} {a b t₀ h L_x L_t M δ : ℝ} {N : ℕ}
    (hL_x : 0 < L_x) (hL_t : 0 ≤ L_t) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hh : 0 ≤ h)
    (hgrid : ∀ k ≤ N, t₀ + (k : ℝ) * h ∈ Set.Icc a b)
    (hy0 : y 0 = x t₀)
    (hystep : ∀ k < N, y (k + 1) = y k + h • g k (y k) (t₀ + (k : ℝ) * h))
    (hpert : ∀ k < N, ‖g k (y k) (t₀ + (k : ℝ) * h) - f (y k) (t₀ + (k : ℝ) * h)‖ ≤ δ)
    (hx_cont : ContinuousOn x (Set.Icc a b))
    (hx_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt x (f (x t) t) t)
    (hf_x_traj : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖f (x s) t - f (x t) t‖ ≤ L_x * ‖x s - x t‖)
    (hf_x_iter : ∀ k < N,
      ‖f (y k) (t₀ + (k : ℝ) * h) - f (x (t₀ + (k : ℝ) * h)) (t₀ + (k : ℝ) * h)‖ ≤
        L_x * ‖y k - x (t₀ + (k : ℝ) * h)‖)
    (hf_t : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖f (x s) s - f (x s) t‖ ≤ L_t * |s - t|)
    (hf_bound : ∀ t ∈ Set.Icc a b, ‖f (x t) t‖ ≤ M) :
    ∀ k ≤ N, ‖y k - x (t₀ + (k : ℝ) * h)‖ ≤
      (δ / L_x + (h / 2) * (M + L_t / L_x)) * (Real.exp (L_x * h * (k : ℝ)) - 1) := by
  let e : ℕ → ℝ := fun k ↦ ‖y k - x (t₀ + (k : ℝ) * h)‖
  let Q : ℝ := δ + (h / 2) * (L_t + M * L_x)
  have hQ : 0 ≤ Q := by positivity
  have he0 : e 0 = 0 := by simp [e, hy0]
  have hstep : ∀ k < N, e (k + 1) ≤ (1 + L_x * h) * e k + h * Q := by
    intro k hk
    set t_k : ℝ := t₀ + (k : ℝ) * h
    have htk_mem : t_k ∈ Set.Icc a b := hgrid k (Nat.le_of_lt hk)
    have htk1_eq : t₀ + ((k + 1 : ℕ) : ℝ) * h = t_k + h := by
      push_cast
      dsimp [t_k]
      ring
    have htk1_mem : t_k + h ∈ Set.Icc a b := by
      rw [← htk1_eq]
      exact hgrid (k + 1) hk
    have hsub_icc : Set.Icc t_k (t_k + h) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc htk_mem.1 htk1_mem.2
    have hsub_ioo : Set.Ioo t_k (t_k + h) ⊆ Set.Ioo a b :=
      Set.Ioo_subset_Ioo htk_mem.1 htk1_mem.2
    have htrunc : ‖x t_k + h • f (x t_k) t_k - x (t_k + h)‖ ≤ (h ^ 2 / 2) * (L_t + M * L_x) :=
      norm_forwardEuler_local_truncation_le hh hL_x.le hL_t
        (hx_cont.mono hsub_icc) (fun t ht ↦ hx_deriv t (hsub_ioo ht))
        (fun s hs t ht ↦ hf_x_traj s (hsub_icc hs) t (hsub_icc ht))
        (fun s hs t ht ↦ hf_t s (hsub_icc hs) t (hsub_icc ht))
        (fun t ht ↦ hf_bound t (hsub_icc ht))
    have hdecomp : y (k + 1) - x (t_k + h) =
        ((y k - x t_k) + h • (g k (y k) t_k - f (y k) t_k)) +
          (h • (f (y k) t_k - f (x t_k) t_k) + (x t_k + h • f (x t_k) t_k - x (t_k + h))) := by
      rw [hystep k hk]
      dsimp [t_k]
      rw [smul_sub, smul_sub]
      abel
    have hpert_term : ‖h • (g k (y k) t_k - f (y k) t_k)‖ ≤ h * δ := by
      rw [norm_smul, Real.norm_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left (hpert k hk) hh
    have hlip_term : ‖h • (f (y k) t_k - f (x t_k) t_k)‖ ≤ h * (L_x * e k) := by
      rw [norm_smul, Real.norm_of_nonneg hh]
      exact mul_le_mul_of_nonneg_left (hf_x_iter k hk) hh
    have htri : ‖y (k + 1) - x (t_k + h)‖ ≤
        e k + h * δ + h * (L_x * e k) + (h ^ 2 / 2) * (L_t + M * L_x) := by
      rw [hdecomp]
      calc
        ‖((y k - x t_k) + h • (g k (y k) t_k - f (y k) t_k)) +
            (h • (f (y k) t_k - f (x t_k) t_k) + (x t_k + h • f (x t_k) t_k - x (t_k + h)))‖
          ≤ (‖y k - x t_k‖ + ‖h • (g k (y k) t_k - f (y k) t_k)‖) +
              (‖h • (f (y k) t_k - f (x t_k) t_k)‖ + ‖x t_k + h • f (x t_k) t_k - x (t_k + h)‖) :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
        _ ≤ (e k + h * δ) + (h * (L_x * e k) + (h ^ 2 / 2) * (L_t + M * L_x)) :=
            add_le_add (add_le_add_right hpert_term _) (add_le_add hlip_term htrunc)
        _ = e k + h * δ + h * (L_x * e k) + (h ^ 2 / 2) * (L_t + M * L_x) := by ring
    dsimp [e]
    rw [htk1_eq]
    calc
      ‖y (k + 1) - x (t_k + h)‖ ≤
          e k + h * δ + h * (L_x * e k) + (h ^ 2 / 2) * (L_t + M * L_x) := htri
      _ = (1 + L_x * h) * e k + h * Q := by
        dsimp [Q]
        ring
  intro k hk
  have hgron := discrete_gronwall_step_euler hL_x hh hQ he0 hstep k hk
  have hcoeff : Q / L_x = δ / L_x + (h / 2) * (M + L_t / L_x) := by
    dsimp [Q]
    field_simp [hL_x.ne']
    ring
  rw [hcoeff] at hgron
  exact hgron

/-- Global error estimate on a closed interval $[a, b]$ for the exact forward Euler iteration
$y_k = \mathrm{forwardEulerIterate}(f, t_0, x_0, h, k)$ with $x(t_0) = x_0$: for every $k \le N$
such that the grid nodes $t_0 + j h$ ($0 \le j \le N$) lie in $[a, b]$,
$\|y_k - x(t_0 + k h)\| \le \frac{h}{2}\left(M + \frac{L_t}{L_x}\right)(e^{L_x h k} - 1)$. -/
theorem norm_forwardEulerIterate_sub_le_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {x : ℝ → E} {f : E → ℝ → E}
    {x₀ : E} {a b t₀ h L_x L_t M : ℝ} {N : ℕ}
    (hL_x : 0 < L_x) (hL_t : 0 ≤ L_t) (hM : 0 ≤ M) (hh : 0 ≤ h)
    (hx0 : x t₀ = x₀)
    (hgrid : ∀ k ≤ N, t₀ + (k : ℝ) * h ∈ Set.Icc a b)
    (hx_cont : ContinuousOn x (Set.Icc a b))
    (hx_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt x (f (x t) t) t)
    (hf_x_traj : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖f (x s) t - f (x t) t‖ ≤ L_x * ‖x s - x t‖)
    (hf_x_iter : ∀ k < N,
      ‖f (forwardEulerIterate f t₀ x₀ h k) (t₀ + (k : ℝ) * h) -
          f (x (t₀ + (k : ℝ) * h)) (t₀ + (k : ℝ) * h)‖ ≤
        L_x * ‖forwardEulerIterate f t₀ x₀ h k - x (t₀ + (k : ℝ) * h)‖)
    (hf_t : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      ‖f (x s) s - f (x s) t‖ ≤ L_t * |s - t|)
    (hf_bound : ∀ t ∈ Set.Icc a b, ‖f (x t) t‖ ≤ M) :
    ∀ k ≤ N, ‖forwardEulerIterate f t₀ x₀ h k - x (t₀ + (k : ℝ) * h)‖ ≤
      (h / 2) * (M + L_t / L_x) * (Real.exp (L_x * h * (k : ℝ)) - 1) := by
  intro k hk
  have hpert_bound := norm_perturbedForwardEuler_sub_le_local
    (g := fun _ u t ↦ f u t) (y := forwardEulerIterate f t₀ x₀ h) (δ := 0)
    hL_x hL_t hM le_rfl hh hgrid hx0.symm
    (fun j _ ↦ forwardEulerIterate_succ f t₀ x₀ h j)
    (fun _ _ ↦ by simp)
    hx_cont hx_deriv hf_x_traj hf_x_iter hf_t hf_bound k hk
  simpa using hpert_bound

/-- Global forward Euler error estimate on $\mathbb{R}$: if $f$ is globally Lipschitz in state
with constant $L_x > 0$, Lipschitz in time with constant $L_t \ge 0$, and bounded by $M \ge 0$,
and $x$ solves $x'(t) = f(x(t), t)$ on $\mathbb{R}$ with $x(t_0) = x_0$, then for every step
size $h \ge 0$ and every $k \in \mathbb{N}$,
$\|y_k - x(t_0 + k h)\| \le \frac{h}{2}\left(M + \frac{L_t}{L_x}\right)(e^{L_x h k} - 1)$. -/
theorem norm_forwardEulerIterate_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {x : ℝ → E} {f : E → ℝ → E}
    {x₀ : E} {t₀ h L_x L_t M : ℝ}
    (hL_x : 0 < L_x) (hL_t : 0 ≤ L_t) (hM : 0 ≤ M) (hh : 0 ≤ h)
    (hx0 : x t₀ = x₀)
    (hx_deriv : ∀ t : ℝ, HasDerivAt x (f (x t) t) t)
    (hf_x : ∀ x₁ x₂ : E, ∀ t : ℝ, ‖f x₁ t - f x₂ t‖ ≤ L_x * ‖x₁ - x₂‖)
    (hf_t : ∀ u : E, ∀ t₁ t₂ : ℝ, ‖f u t₁ - f u t₂‖ ≤ L_t * |t₁ - t₂|)
    (hf_bound : ∀ u : E, ∀ t : ℝ, ‖f u t‖ ≤ M) :
    ∀ k : ℕ, ‖forwardEulerIterate f t₀ x₀ h k - x (t₀ + (k : ℝ) * h)‖ ≤
      (h / 2) * (M + L_t / L_x) * (Real.exp (L_x * h * (k : ℝ)) - 1) := by
  intro k
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
  have hgrid : ∀ j ≤ k, t₀ + (j : ℝ) * h ∈ Set.Icc t₀ (t₀ + (k : ℝ) * h) := by
    intro j hj
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hh), ?_⟩
    gcongr
  exact norm_forwardEulerIterate_sub_le_local
    (a := t₀) (b := t₀ + (k : ℝ) * h) (N := k)
    hL_x hL_t hM hh hx0 hgrid hx_cont.continuousOn
    (fun t _ ↦ hx_deriv t)
    (fun s _ t _ ↦ hf_x (x s) (x t) t)
    (fun j _ ↦ hf_x _ _ _)
    (fun s _ t _ ↦ hf_t (x s) s t)
    (fun t _ ↦ hf_bound (x t) t)
    k le_rfl

end GlobalError

section ExponentialBenchmark

/-- Forward Euler iterates for the autonomous scalar linear equation $x'(t) = x(t)$ starting
from $x(0) = 1$ with step size $h$ equal $(1 + h)^k$. -/
theorem forwardEulerIterate_id_zero_one (h : ℝ) (k : ℕ) :
    forwardEulerIterate (fun (u : ℝ) (_ : ℝ) ↦ u) 0 1 h k = (1 + h) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [forwardEulerIterate_succ, ih, pow_succ, smul_eq_mul]
    ring

/-- Explicit forward Euler global error bound for the scalar exponential initial-value problem
$x'(t) = x(t)$, $x(0) = 1$, obtained by specializing `norm_forwardEulerIterate_sub_le_local`. -/
theorem norm_forwardEulerIterate_exp_sub_le {h : ℝ} (hh : 0 ≤ h) (k : ℕ) :
    |(1 + h) ^ k - Real.exp ((k : ℝ) * h)| ≤
      (h / 2) * Real.exp ((k : ℝ) * h) * (Real.exp (h * (k : ℝ)) - 1) := by
  have hbound := norm_forwardEulerIterate_sub_le_local
    (x := Real.exp) (f := fun (u : ℝ) (_ : ℝ) ↦ u)
    (x₀ := 1) (a := 0) (b := (k : ℝ) * h) (t₀ := 0) (h := h)
    (L_x := 1) (L_t := 0) (M := Real.exp ((k : ℝ) * h)) (N := k)
    zero_lt_one le_rfl (Real.exp_pos _).le hh Real.exp_zero
    (fun j hj ↦ ⟨by positivity, by rw [zero_add]; gcongr⟩)
    Real.continuous_exp.continuousOn
    (fun t _ ↦ Real.hasDerivAt_exp t)
    (fun s _ t _ ↦ by simp [Real.norm_eq_abs])
    (fun j _ ↦ by simp [Real.norm_eq_abs])
    (fun s _ t _ ↦ by simp)
    (fun t ht ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
      exact Real.exp_le_exp.mpr ht.2)
    k le_rfl
  rw [forwardEulerIterate_id_zero_one] at hbound
  simpa [Real.norm_eq_abs] using hbound

end ExponentialBenchmark

end NumericalAnalysis
