module

public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Tube-Localized Non-Autonomous Forward Euler and Moment Error Propagation

Non-autonomous Forward Euler discretization on real modules and normed spaces, tube-localized
`O(1 / N)` global error estimates without completeness hypotheses, uniform convergence across
compact parameter families of `C^1` vector fields, and `L^1`/`L^2` error propagation for
expectations, variances, and standard deviations:

1. **Non-autonomous Forward Euler trajectories**: primitive-recursive step trajectory
   `PaperLib.Optimization.nonautoEulerTraj` over arbitrary real modules `E`, zero-step
   stationarity, single step evaluation, and exact trajectory recovery for velocity fields that
   are constant along an affine ray (`PaperLib.Optimization.nonautoEulerTraj_eq_of_const_field`,
   `PaperLib.Optimization.nonautoEulerTraj_unit_step_eq_of_const_field`).
2. **Tube-localized Taylor defect and discrete Grönwall `O(1 / N)` bound**: completeness-free
   local one-step remainder `(M / 2) * h ^ 2` via right-derivative fencing
   (`PaperLib.Optimization.norm_sub_add_smul_le_half_mul_sq_of_Icc`,
   `PaperLib.Optimization.norm_sub_add_smul_le_half_mul_sq`), monotonicity and one-step
   amplification of `gronwallEnvelope` (`PaperLib.Optimization.gronwallEnvelope_mono`,
   `PaperLib.Optimization.gronwallEnvelope_step_le`), and inductive `r`-tube retention with global
   error bound `(M * gronwallEnvelope L 1 / 2) / N`
   (`PaperLib.Optimization.norm_nonautoEulerTraj_sub_le_of_tube`,
   `PaperLib.Optimization.norm_nonautoEulerTraj_sub_le_radius_of_tube`,
   `PaperLib.Optimization.norm_nonautoEulerTraj_sub_one_le_of_tube`).
3. **Uniform `O(1 / N)` convergence on compact parameter sets**: uniform step threshold extraction
   from uniform tube constants
   (`PaperLib.Optimization.exists_uniform_nonautoEulerTraj_bound_of_tube`) and smoothness-to-tube
   extraction for `ContDiffOn ℝ 1` parameter-time-state fields over arbitrary real normed
   parameter and state spaces
   (`PaperLib.Optimization.exists_uniform_nonautoEulerTraj_bound_of_contDiffOn`).
4. **Probabilistic moment error propagation**: standard deviation
   `PaperLib.Optimization.probStdDev`, mean stability
   `PaperLib.Optimization.norm_integral_sub_le_of_ae_bound`, Hilbert-space `Lp ℝ 2 μ` reverse
   triangle inequality `PaperLib.Optimization.abs_probStdDev_sub_le_probStdDev_sub`,
   standard-deviation stability `PaperLib.Optimization.abs_probStdDev_sub_le_of_ae_bound`, and
   variance stability `PaperLib.Optimization.abs_variance_sub_le_of_ae_bound`.
5. **Exactness, sharpness, and parametric witnesses**: single-step affine exactness
   (`PaperLib.Optimization.nonautoEulerTraj_affine_exact_one`), exact `1 / N` error on
   `y(t) = t ^ 2` (`PaperLib.Optimization.abs_nonautoEulerTraj_two_mul_time_sub_one`), and compact
   parametric ODE witness (`PaperLib.Optimization.exists_uniform_euler_bound_exp_family`).

## Main declarations

- `PaperLib.Optimization.nonautoEulerTraj`, `PaperLib.Optimization.nonautoEulerTraj_def`,
  `PaperLib.Optimization.nonautoEulerTraj_zero`, `PaperLib.Optimization.nonautoEulerTraj_succ`,
  `PaperLib.Optimization.nonautoEulerTraj_zero_step`,
  `PaperLib.Optimization.nonautoEulerTraj_one_step`,
  `PaperLib.Optimization.nonautoEulerTraj_eq_of_const_field`,
  `PaperLib.Optimization.nonautoEulerTraj_unit_step_eq_of_const_field`,
  `PaperLib.Optimization.nonautoEulerTraj_eq_of_const_field_and_unit_step`.
- `PaperLib.Optimization.gronwallEnvelope_mono`,
  `PaperLib.Optimization.gronwallEnvelope_step_le`,
  `PaperLib.Optimization.norm_sub_add_smul_le_half_mul_sq_of_Icc`,
  `PaperLib.Optimization.norm_sub_add_smul_le_half_mul_sq`,
  `PaperLib.Optimization.norm_nonautoEulerTraj_sub_le_of_tube`,
  `PaperLib.Optimization.norm_nonautoEulerTraj_sub_le_radius_of_tube`,
  `PaperLib.Optimization.norm_nonautoEulerTraj_sub_one_le_of_tube`.
- `PaperLib.Optimization.exists_uniform_nonautoEulerTraj_bound_of_tube`,
  `PaperLib.Optimization.exists_uniform_nonautoEulerTraj_bound_of_contDiffOn`.
- `PaperLib.Optimization.probStdDev`, `PaperLib.Optimization.probStdDev_def`,
  `PaperLib.Optimization.probStdDev_zero`, `PaperLib.Optimization.probStdDev_zero_measure`,
  `PaperLib.Optimization.probStdDev_nonneg`, `PaperLib.Optimization.sq_probStdDev`,
  `PaperLib.Optimization.probStdDev_neg`, `PaperLib.Optimization.probStdDev_fun_neg`,
  `PaperLib.Optimization.probStdDev_const_mul`, `PaperLib.Optimization.probStdDev_smul`,
  `PaperLib.Optimization.probStdDev_const`, `PaperLib.Optimization.probStdDev_congr`,
  `PaperLib.Optimization.probStdDev_add_const`, `PaperLib.Optimization.probStdDev_sub_const`,
  `PaperLib.Optimization.norm_integral_sub_le_of_ae_bound`,
  `PaperLib.Optimization.abs_integral_sub_le_of_ae_bound`,
  `PaperLib.Optimization.probStdDev_le_of_ae_abs_le`,
  `PaperLib.Optimization.abs_probStdDev_sub_le_probStdDev_sub`,
  `PaperLib.Optimization.abs_probStdDev_sub_le_of_ae_bound`,
  `PaperLib.Optimization.abs_variance_sub_le_of_ae_bound`.
- `PaperLib.Optimization.nonautoEulerTraj_affine_exact_one`,
  `PaperLib.Optimization.nonautoEulerTraj_two_mul_time`,
  `PaperLib.Optimization.nonautoEulerTraj_two_mul_time_unit_step`,
  `PaperLib.Optimization.abs_nonautoEulerTraj_two_mul_time_sub_one`,
  `PaperLib.Optimization.exists_uniform_euler_bound_exp_family`.
-/

public section

namespace PaperLib.Optimization

/-! ### Non-Autonomous Forward Euler Trajectory -/

section NonautoEulerAlgebraic

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Discrete trajectory generated by the non-autonomous Forward Euler scheme
`y_{n+1} = y_n + h • f (n * h) y_n` from initial state `y₀` with step size `h`. -/
@[expose]
def nonautoEulerTraj (f : ℝ → E → E) (y₀ : E) (h : ℝ) : ℕ → E
  | 0 => y₀
  | n + 1 => nonautoEulerTraj f y₀ h n + h • f ((n : ℝ) * h) (nonautoEulerTraj f y₀ h n)

/-- Definitional case-split unfolding of `nonautoEulerTraj`. -/
lemma nonautoEulerTraj_def (f : ℝ → E → E) (y₀ : E) (h : ℝ) (n : ℕ) :
    nonautoEulerTraj f y₀ h n =
      match n with
      | 0 => y₀
      | m + 1 => nonautoEulerTraj f y₀ h m + h • f ((m : ℝ) * h) (nonautoEulerTraj f y₀ h m) := by
  cases n <;> rfl

/-- At step `n = 0`, `nonautoEulerTraj` returns the initial state `y₀`. -/
@[simp, grind =]
lemma nonautoEulerTraj_zero (f : ℝ → E → E) (y₀ : E) (h : ℝ) :
    nonautoEulerTraj f y₀ h 0 = y₀ := rfl

/-- One-step recursion `y_{n+1} = y_n + h • f (n * h) y_n` for `nonautoEulerTraj`. -/
@[simp, grind =]
lemma nonautoEulerTraj_succ (f : ℝ → E → E) (y₀ : E) (h : ℝ) (n : ℕ) :
    nonautoEulerTraj f y₀ h (n + 1) =
      nonautoEulerTraj f y₀ h n + h • f ((n : ℝ) * h) (nonautoEulerTraj f y₀ h n) := rfl

/-- With zero step size `h = 0`, `nonautoEulerTraj` stays constant at `y₀` for all `n`. -/
@[simp]
lemma nonautoEulerTraj_zero_step (f : ℝ → E → E) (y₀ : E) (n : ℕ) :
    nonautoEulerTraj f y₀ 0 n = y₀ := by
  induction n with
  | zero => rfl
  | succ m ih => simp [ih]

/-- Explicit formula after a single Forward Euler step (`n = 1`). -/
theorem nonautoEulerTraj_one_step (f : ℝ → E → E) (y₀ : E) (h : ℝ) :
    nonautoEulerTraj f y₀ h 1 = y₀ + h • f 0 y₀ := by
  change nonautoEulerTraj f y₀ h (0 + 1) = _
  simp

/-- If the vector field `f` evaluates to a constant velocity `v` at the affine grid points
`(n * h, y₀ + (n * h) • v)` for all `n < N`, then Forward Euler reproduces `y₀ + (n * h) • v`
exactly for every `n ≤ N`. -/
theorem nonautoEulerTraj_eq_of_const_field {f : ℝ → E → E} {y₀ v : E} {h : ℝ} {N : ℕ}
    (hf : ∀ n < N, f ((n : ℝ) * h) (y₀ + ((n : ℝ) * h) • v) = v) :
    ∀ n ≤ N, nonautoEulerTraj f y₀ h n = y₀ + ((n : ℝ) * h) • v := by
  intro n hn
  induction n with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < N := Nat.lt_of_succ_le hn
    rw [nonautoEulerTraj_succ, ih hm_lt.le, hf m hm_lt, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_smul, add_assoc]

/-- Under a constant velocity `v` along the affine trajectory on `[0, 1]`, the `N`-step Forward
Euler terminal state with step size `1 / N` (`0 < N`) equals `y₀ + v` with zero discretization
error for every `N ≥ 1` (including `N = 1`). -/
theorem nonautoEulerTraj_unit_step_eq_of_const_field {f : ℝ → E → E} {y₀ v : E} {N : ℕ}
    (hN : 0 < N)
    (hf : ∀ n < N, f ((n : ℝ) * (1 / (N : ℝ))) (y₀ + ((n : ℝ) * (1 / (N : ℝ))) • v) = v) :
    nonautoEulerTraj f y₀ (1 / (N : ℝ)) N = y₀ + v := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [nonautoEulerTraj_eq_of_const_field hf N le_rfl, mul_one_div_cancel hN0, one_smul]

/-- Combined step-by-step and terminal (`h = 1 / N`, `0 < N`) exact affine trajectory recovery for
`nonautoEulerTraj` when `f` equals `v` along the affine grid on `[0, 1]`. -/
theorem nonautoEulerTraj_eq_of_const_field_and_unit_step {f : ℝ → E → E} {y₀ v : E} {N : ℕ}
    (hN : 0 < N)
    (hf : ∀ n < N, f ((n : ℝ) * (1 / (N : ℝ))) (y₀ + ((n : ℝ) * (1 / (N : ℝ))) • v) = v) :
    (∀ n ≤ N,
        nonautoEulerTraj f y₀ (1 / (N : ℝ)) n = y₀ + ((n : ℝ) * (1 / (N : ℝ))) • v) ∧
      nonautoEulerTraj f y₀ (1 / (N : ℝ)) N = y₀ + v :=
  ⟨nonautoEulerTraj_eq_of_const_field hf, nonautoEulerTraj_unit_step_eq_of_const_field hN hf⟩

end NonautoEulerAlgebraic

/-! ### Tube-Localized Discrete Grönwall and Taylor `O(1 / N)` Error Bound -/

section GronwallEnvelopeLemmas

/-- For `0 ≤ L`, the Grönwall amplification envelope `t ↦ gronwallEnvelope L t` is monotone on
`ℝ`. -/
theorem gronwallEnvelope_mono {L : ℝ} (hL : 0 ≤ L) : Monotone (gronwallEnvelope L) := by
  intro s t hst
  rcases hL.eq_or_lt with rfl | hL_pos
  · rw [gronwallEnvelope_zero_left, gronwallEnvelope_zero_left]
    exact hst
  · rw [gronwallEnvelope_of_ne_zero hL_pos.ne', gronwallEnvelope_of_ne_zero hL_pos.ne']
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hL_pos.le)) 1)
      hL_pos.le

/-- One-step affine-exponential recurrence bound for `gronwallEnvelope`: for `0 ≤ L` and any
`t, h : ℝ`, `(1 + h * L) * gronwallEnvelope L t + h ≤ gronwallEnvelope L (t + h)`. -/
theorem gronwallEnvelope_step_le {L : ℝ} (hL : 0 ≤ L) (t h : ℝ) :
    (1 + h * L) * gronwallEnvelope L t + h ≤ gronwallEnvelope L (t + h) := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · rw [gronwallEnvelope_zero_left, gronwallEnvelope_zero_left]
    linarith
  · have hL_ne : L ≠ 0 := hL_pos.ne'
    rw [gronwallEnvelope_of_ne_zero hL_ne, gronwallEnvelope_of_ne_zero hL_ne]
    have halg : (1 + h * L) * ((Real.exp (L * t) - 1) / L) + h =
        ((1 + h * L) * Real.exp (L * t) - 1) / L := by
      field_simp
      ring
    rw [halg]
    refine div_le_div_of_nonneg_right (sub_le_sub_right ?_ 1) hL_pos.le
    calc
      (1 + h * L) * Real.exp (L * t)
          ≤ Real.exp (h * L) * Real.exp (L * t) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (h * L)])
              (Real.exp_nonneg _)
      _ = Real.exp (L * (t + h)) := by rw [← Real.exp_add]; ring_nf

end GronwallEnvelopeLemmas

section TubeEulerNormed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Completeness-free local Taylor remainder bound on `[a, a + h]` (`0 ≤ h`): if `y` has
derivative `y'` within `[a, a + h]` and `y'` is `M`-Lipschitz on `[a, a + h]`, then
`‖y (a + h) - (y a + h • y' a)‖ ≤ (M / 2) * h ^ 2`. -/
theorem norm_sub_add_smul_le_half_mul_sq_of_Icc {y y' : ℝ → E} {a h M : ℝ}
    (hh : 0 ≤ h)
    (hy : ∀ t ∈ Set.Icc a (a + h), HasDerivWithinAt y (y' t) (Set.Icc a (a + h)) t)
    (hy' : ∀ t ∈ Set.Icc a (a + h), ∀ s ∈ Set.Icc a (a + h), ‖y' t - y' s‖ ≤ M * |t - s|) :
    ‖y (a + h) - (y a + h • y' a)‖ ≤ (M / 2) * h ^ 2 := by
  let φ : ℝ → E := fun s ↦ y s - y a - (s - a) • y' a
  let B : ℝ → ℝ := fun s ↦ (M / 2) * (s - a) ^ 2
  have ha_mem : a ∈ Set.Icc a (a + h) := ⟨le_rfl, le_add_of_nonneg_right hh⟩
  have hah_mem : a + h ∈ Set.Icc a (a + h) := ⟨le_add_of_nonneg_right hh, le_rfl⟩
  have hφ_cont : ContinuousOn φ (Set.Icc a (a + h)) := by
    have hy_cont : ContinuousOn y (Set.Icc a (a + h)) := fun t ht ↦ (hy t ht).continuousWithinAt
    exact (hy_cont.sub continuousOn_const).sub
      ((continuousOn_id.sub continuousOn_const).smul continuousOn_const)
  have hφ_deriv : ∀ s ∈ Set.Ico a (a + h), HasDerivWithinAt φ (y' s - y' a) (Set.Ici s) s := by
    intro s hs
    have hs_right : HasDerivWithinAt y (y' s) (Set.Ici s) s :=
      (hy s (Set.Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs)
    have hlin : HasDerivWithinAt (fun τ : ℝ ↦ (τ - a) • y' a) (y' a) (Set.Ici s) s := by
      simpa using (((hasDerivAt_id s).sub_const a).smul_const (y' a)).hasDerivWithinAt
    exact (hs_right.sub_const (y a)).sub hlin
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (M * (s - a)) s := fun s ↦ by
    have hd := (((hasDerivAt_id' s).sub_const a).fun_pow 2).const_mul (M / 2)
    have heq : (M / 2) * (↑(2 : ℕ) * (s - a) ^ (2 - 1) * 1) = M * (s - a) := by
      norm_num
      ring
    exact heq ▸ hd
  have hφa : ‖φ a‖ ≤ B a := by simp [φ, B]
  have hbound : ∀ s ∈ Set.Ico a (a + h), ‖y' s - y' a‖ ≤ M * (s - a) := by
    intro s hs
    have hlip := hy' s (Set.Ico_subset_Icc_self hs) a ha_mem
    rwa [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hlip
  have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary hφ_cont hφ_deriv hφa hB_deriv
    hbound hah_mem
  have hφ_end : φ (a + h) = y (a + h) - (y a + h • y' a) := by
    simp only [φ, add_sub_cancel_left, sub_sub]
  have hB_end : B (a + h) = (M / 2) * h ^ 2 := by
    simp only [B, add_sub_cancel_left]
  rwa [hφ_end, hB_end] at hres

/-- Local one-step Forward Euler defect bound on a subinterval `[a, a + h] ⊆ [0, 1]` (`0 ≤ a`,
`a + h ≤ 1`, `0 ≤ h`) in any real normed space `E`. -/
theorem norm_sub_add_smul_le_half_mul_sq {y y' : ℝ → E} {a h M : ℝ}
    (ha : 0 ≤ a) (hah : a + h ≤ 1) (hh : 0 ≤ h)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y (y' t) (Set.Icc 0 1) t)
    (hy' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖y' t - y' s‖ ≤ M * |t - s|) :
    ‖y (a + h) - (y a + h • y' a)‖ ≤ (M / 2) * h ^ 2 := by
  have hsub : Set.Icc a (a + h) ⊆ Set.Icc 0 1 := fun s hs ↦ ⟨ha.trans hs.1, hs.2.trans hah⟩
  exact norm_sub_add_smul_le_half_mul_sq_of_Icc hh
    (fun t ht ↦ (hy t (hsub ht)).mono hsub)
    (fun t ht s hs ↦ hy' t (hsub ht) s (hsub hs))

/-- **Tube-Localized Forward Euler Error Bound**: if `y : ℝ → E` solves `y'(t) = f(t, y(t))` on
`[0, 1]`, the trajectory velocity `t ↦ f(t, y(t))` is `M`-Lipschitz on `[0, 1]` (`0 ≤ M`), and
`f(t, ·)` is `L`-Lipschitz (`0 ≤ L`) relative to `y(t)` on the `r`-tube `{z | ‖z - y(t)‖ ≤ r}`,
then for every `N > 0` satisfying `(M / (2 * N)) * gronwallEnvelope L 1 ≤ r` and every step
`n ≤ N`, `‖y_n - y(n / N)‖ ≤ (M / (2 * N)) * gronwallEnvelope L (n / N)`. -/
theorem norm_nonautoEulerTraj_sub_le_of_tube {f : ℝ → E → E} {y : ℝ → E} {L M r : ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y (f t (y t)) (Set.Icc 0 1) t)
    (hf_traj : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖f t (y t) - f s (y s)‖ ≤ M * |t - s|)
    (hf_tube : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : E,
      ‖z - y t‖ ≤ r → ‖f t z - f t (y t)‖ ≤ L * ‖z - y t‖)
    (hN : 0 < N)
    (hNr : (M / (2 * (N : ℝ))) * gronwallEnvelope L 1 ≤ r) :
    ∀ n ≤ N,
      ‖nonautoEulerTraj f (y 0) (1 / (N : ℝ)) n - y ((n : ℝ) * (1 / (N : ℝ)))‖ ≤
        (M / (2 * (N : ℝ))) * gronwallEnvelope L ((n : ℝ) * (1 / (N : ℝ))) := by
  let h : ℝ := 1 / (N : ℝ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hh_pos : 0 < h := one_div_pos.mpr hN_pos
  have hh_nonneg : 0 ≤ h := hh_pos.le
  have hMN_nonneg : 0 ≤ M / (2 * (N : ℝ)) := div_nonneg hM (by positivity)
  intro n hn
  induction n with
  | zero => simp [gronwallEnvelope_zero_right]
  | succ m ih =>
    have hm_le : m ≤ N := Nat.le_of_succ_le hn
    have hm_ih : ‖nonautoEulerTraj f (y 0) h m - y ((m : ℝ) * h)‖ ≤
        (M / (2 * (N : ℝ))) * gronwallEnvelope L ((m : ℝ) * h) := ih hm_le
    have htm_nonneg : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh_nonneg
    have htm1_le : ((m + 1 : ℕ) : ℝ) * h ≤ 1 := by
      have hm1_cast : ((m + 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hn
      calc
        ((m + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hm1_cast hh_nonneg
        _ = 1 := mul_one_div_cancel hN_ne
    have htm_step : ((m + 1 : ℕ) : ℝ) * h = (m : ℝ) * h + h := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have htm_le_one : (m : ℝ) * h ≤ 1 := by linarith [htm_step, htm1_le]
    have htm_mem : (m : ℝ) * h ∈ Set.Icc (0 : ℝ) 1 := ⟨htm_nonneg, htm_le_one⟩
    have htube_m : ‖nonautoEulerTraj f (y 0) h m - y ((m : ℝ) * h)‖ ≤ r :=
      hm_ih.trans ((mul_le_mul_of_nonneg_left (gronwallEnvelope_mono hL htm_le_one)
        hMN_nonneg).trans hNr)
    have hlip_m :
        ‖f ((m : ℝ) * h) (nonautoEulerTraj f (y 0) h m) - f ((m : ℝ) * h) (y ((m : ℝ) * h))‖ ≤
          L * ‖nonautoEulerTraj f (y 0) h m - y ((m : ℝ) * h)‖ :=
      hf_tube ((m : ℝ) * h) htm_mem (nonautoEulerTraj f (y 0) h m) htube_m
    have hloc_m :
        ‖y ((m : ℝ) * h + h) - (y ((m : ℝ) * h) + h • f ((m : ℝ) * h) (y ((m : ℝ) * h)))‖ ≤
          (M / 2) * h ^ 2 :=
      norm_sub_add_smul_le_half_mul_sq htm_nonneg (htm_step ▸ htm1_le) hh_nonneg hy hf_traj
    let ym := nonautoEulerTraj f (y 0) h m
    have hsplit : nonautoEulerTraj f (y 0) h (m + 1) - y (((m + 1 : ℕ) : ℝ) * h) =
        ((ym - y ((m : ℝ) * h)) +
          h • (f ((m : ℝ) * h) ym - f ((m : ℝ) * h) (y ((m : ℝ) * h)))) -
          (y ((m : ℝ) * h + h) - (y ((m : ℝ) * h) + h • f ((m : ℝ) * h) (y ((m : ℝ) * h)))) := by
      rw [nonautoEulerTraj_succ, htm_step, smul_sub]
      abel
    have hnorm_step :
        ‖nonautoEulerTraj f (y 0) h (m + 1) - y (((m + 1 : ℕ) : ℝ) * h)‖ ≤
          (1 + h * L) * ‖ym - y ((m : ℝ) * h)‖ + (M / 2) * h ^ 2 := by
      have htri := (hsplit ▸ norm_sub_le
        ((ym - y ((m : ℝ) * h)) + h • (f ((m : ℝ) * h) ym - f ((m : ℝ) * h) (y ((m : ℝ) * h))))
        (y ((m : ℝ) * h + h) - (y ((m : ℝ) * h) + h • f ((m : ℝ) * h) (y ((m : ℝ) * h)))))
      have htri2 := norm_add_le (ym - y ((m : ℝ) * h))
        (h • (f ((m : ℝ) * h) ym - f ((m : ℝ) * h) (y ((m : ℝ) * h))))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh_nonneg] at htri2
      linarith [mul_le_mul_of_nonneg_left hlip_m hh_nonneg, hloc_m]
    have hsq_eq : (M / 2) * h ^ 2 = (M / (2 * (N : ℝ))) * h := by
      dsimp only [h]
      field_simp
    calc
      ‖nonautoEulerTraj f (y 0) h (m + 1) - y (((m + 1 : ℕ) : ℝ) * h)‖
          ≤ (1 + h * L) * ‖ym - y ((m : ℝ) * h)‖ + (M / 2) * h ^ 2 := hnorm_step
      _ ≤ (1 + h * L) * ((M / (2 * (N : ℝ))) * gronwallEnvelope L ((m : ℝ) * h)) +
            (M / (2 * (N : ℝ))) * h := by
          rw [hsq_eq]
          exact add_le_add (mul_le_mul_of_nonneg_left hm_ih (by positivity)) le_rfl
      _ = (M / (2 * (N : ℝ))) * ((1 + h * L) * gronwallEnvelope L ((m : ℝ) * h) + h) := by ring
      _ ≤ (M / (2 * (N : ℝ))) * gronwallEnvelope L ((m : ℝ) * h + h) :=
        mul_le_mul_of_nonneg_left (gronwallEnvelope_step_le hL ((m : ℝ) * h) h) hMN_nonneg
      _ = (M / (2 * (N : ℝ))) * gronwallEnvelope L (((m + 1 : ℕ) : ℝ) * h) := by rw [htm_step]

/-- Under the hypotheses of `norm_nonautoEulerTraj_sub_le_of_tube`, every Forward Euler iterate
`n ≤ N` remains inside the closed `r`-tube around `y(n / N)`. -/
theorem norm_nonautoEulerTraj_sub_le_radius_of_tube {f : ℝ → E → E} {y : ℝ → E} {L M r : ℝ}
    {N : ℕ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y (f t (y t)) (Set.Icc 0 1) t)
    (hf_traj : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖f t (y t) - f s (y s)‖ ≤ M * |t - s|)
    (hf_tube : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : E,
      ‖z - y t‖ ≤ r → ‖f t z - f t (y t)‖ ≤ L * ‖z - y t‖)
    (hN : 0 < N)
    (hNr : (M / (2 * (N : ℝ))) * gronwallEnvelope L 1 ≤ r) :
    ∀ n ≤ N, ‖nonautoEulerTraj f (y 0) (1 / (N : ℝ)) n - y ((n : ℝ) * (1 / (N : ℝ)))‖ ≤ r := by
  intro n hn
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have htn_le : (n : ℝ) * (1 / (N : ℝ)) ≤ 1 := by
    calc
      (n : ℝ) * (1 / (N : ℝ)) ≤ (N : ℝ) * (1 / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)
      _ = 1 := mul_one_div_cancel hN_pos.ne'
  exact (norm_nonautoEulerTraj_sub_le_of_tube hL hM hy hf_traj hf_tube hN hNr n hn).trans
    ((mul_le_mul_of_nonneg_left (gronwallEnvelope_mono hL htn_le)
      (div_nonneg hM (by positivity))).trans hNr)

/-- Terminal (`t = 1`, `n = N`) global error bound `(M * gronwallEnvelope L 1 / 2) / N` for
tube-localized Forward Euler on any real normed space `E`. -/
theorem norm_nonautoEulerTraj_sub_one_le_of_tube {f : ℝ → E → E} {y : ℝ → E} {L M r : ℝ} {N : ℕ}
    (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y (f t (y t)) (Set.Icc 0 1) t)
    (hf_traj : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖f t (y t) - f s (y s)‖ ≤ M * |t - s|)
    (hf_tube : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : E,
      ‖z - y t‖ ≤ r → ‖f t z - f t (y t)‖ ≤ L * ‖z - y t‖)
    (hN : 0 < N)
    (hNr : (M / (2 * (N : ℝ))) * gronwallEnvelope L 1 ≤ r) :
    ‖nonautoEulerTraj f (y 0) (1 / (N : ℝ)) N - y 1‖ ≤
      (M * gronwallEnvelope L 1 / 2) / (N : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hstep := norm_nonautoEulerTraj_sub_le_of_tube hL hM hy hf_traj hf_tube hN hNr N le_rfl
  rw [mul_one_div_cancel hN_ne] at hstep
  exact hstep.trans_eq (by ring)

end TubeEulerNormed

/-! ### Uniform `O(1 / N)` Convergence Across Compact Parameter Families -/

section UniformParameterTube

variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform `O(1 / N)` Forward Euler convergence across a parameter family `p ∈ S` admitting
uniform tube constants `0 ≤ L`, `0 ≤ M`, and `0 < r`. -/
theorem exists_uniform_nonautoEulerTraj_bound_of_tube {S : Set P} {f : P → ℝ → E → E}
    {Y : P → ℝ → E} {L M r : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hr : 0 < r)
    (hY : ∀ p ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (Y p) (f p t (Y p t)) (Set.Icc 0 1) t)
    (hf_traj : ∀ p ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖f p t (Y p t) - f p s (Y p s)‖ ≤ M * |t - s|)
    (hf_tube : ∀ p ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : E,
      ‖z - Y p t‖ ≤ r → ‖f p t z - f p t (Y p t)‖ ≤ L * ‖z - Y p t‖) :
    ∃ C ≥ 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ p ∈ S,
      ‖nonautoEulerTraj (f p) (Y p 0) (1 / (N : ℝ)) N - Y p 1‖ ≤ C / (N : ℝ) := by
  let C : ℝ := M * gronwallEnvelope L 1 / 2
  have hC_nonneg : 0 ≤ C :=
    div_nonneg (mul_nonneg hM (gronwallEnvelope_nonneg hL zero_le_one)) zero_le_two
  obtain ⟨k, hk⟩ := exists_nat_gt (C / r)
  let N₀ : ℕ := max k 1
  refine ⟨C, hC_nonneg, N₀, le_max_right k 1, fun N hN p hp ↦ ?_⟩
  have hN_pos : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_right k 1).trans hN)
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hkN : C / r < (N : ℝ) := hk.trans_le (Nat.cast_le.mpr ((le_max_left k 1).trans hN))
  have hCr : C / (N : ℝ) ≤ r := by
    rw [div_le_iff₀ hN_real_pos]
    have hmul := (div_lt_iff₀ hr).mp hkN
    linarith [mul_comm (N : ℝ) r]
  have hNr : (M / (2 * (N : ℝ))) * gronwallEnvelope L 1 ≤ r := by
    have heq : (M / (2 * (N : ℝ))) * gronwallEnvelope L 1 = C / (N : ℝ) := by
      dsimp only [C]
      ring
    exact heq.trans_le hCr
  exact norm_nonautoEulerTraj_sub_one_le_of_tube hL hM (hY p hp) (hf_traj p hp) (hf_tube p hp)
    hN_pos hNr

end UniformParameterTube

section UniformParameterContDiff

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_traj_lipschitz_of_contDiffOn {S : Set P} {Ω : Set (P × ℝ × E)}
    {G : P × ℝ × E → E} {Y : P → ℝ → E}
    (hS : IsCompact S) (hS_ne : S.Nonempty) (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ 1 G Ω)
    (hY_cont : ContinuousOn (fun q : P × ℝ ↦ Y q.1 q.2) (S ×ˢ Set.Icc 0 1))
    (hY_mem : ∀ p ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, (p, t, Y p t) ∈ Ω)
    (hY_ode : ∀ p ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (Y p) (G (p, t, Y p t)) (Set.Icc 0 1) t) :
    ∃ M ≥ 0, ∀ p ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ‖G (p, t, Y p t) - G (p, s, Y p s)‖ ≤ M * |t - s| := by
  let I : Set ℝ := Set.Icc 0 1
  let φ : P × ℝ → P × ℝ × E := fun q ↦ (q.1, q.2, Y q.1 q.2)
  have hφ_cont : ContinuousOn φ (S ×ˢ I) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk hY_cont)
  let Γ : Set (P × ℝ × E) := φ '' (S ×ˢ I)
  have hΓ_compact : IsCompact Γ := (hS.prod isCompact_Icc).image_of_continuousOn hφ_cont
  have hΓ_ne : Γ.Nonempty := (hS_ne.prod ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩).image φ
  have hΓ_sub : Γ ⊆ Ω := by rintro _ ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩; exact hY_mem p hp t ht
  have hfderiv_cont : ContinuousOn (fderiv ℝ G) Ω := hG.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hG_diff : DifferentiableOn ℝ G Ω := hG.differentiableOn one_ne_zero
  let velBound : P × ℝ × E → ℝ := fun x ↦ ‖fderiv ℝ G x‖ * (1 + ‖G x‖)
  have hvel_cont : ContinuousOn velBound Γ :=
    (hfderiv_cont.mono hΓ_sub).norm.mul (continuousOn_const.add (hG.continuousOn.mono hΓ_sub).norm)
  obtain ⟨x_max, -, hx_max_le⟩ := hΓ_compact.exists_isMaxOn hΓ_ne hvel_cont
  refine ⟨velBound x_max, mul_nonneg (norm_nonneg _) (add_nonneg zero_le_one (norm_nonneg _)),
    fun p hp t ht s hs ↦ ?_⟩
  have hcomp_deriv : ∀ τ ∈ I,
      HasDerivWithinAt (fun u ↦ G (p, u, Y p u))
        ((fderiv ℝ G (p, τ, Y p τ)) ((0 : P), ((1 : ℝ), G (p, τ, Y p τ)))) I τ := fun τ hτ ↦ by
    have hCurve : HasDerivWithinAt (fun u : ℝ ↦ (p, (u, Y p u)))
        ((0 : P), ((1 : ℝ), G (p, τ, Y p τ))) I τ :=
      (hasDerivWithinAt_const τ I p).prodMk
        ((hasDerivWithinAt_id τ I).prodMk (hY_ode p hp τ hτ))
    exact (hG_diff.differentiableAt (hΩ.mem_nhds (hY_mem p hp τ hτ))).hasFDerivAt
      |>.comp_hasDerivWithinAt τ hCurve
  have hcomp_bound : ∀ τ ∈ I,
      ‖(fderiv ℝ G (p, τ, Y p τ)) ((0 : P), ((1 : ℝ), G (p, τ, Y p τ)))‖ ≤ velBound x_max := by
    intro τ hτ
    have hv_norm : ‖((0 : P), ((1 : ℝ), G (p, τ, Y p τ)))‖ ≤ 1 + ‖G (p, τ, Y p τ)‖ := by
      simp only [Prod.norm_mk, norm_zero, Real.norm_eq_abs, abs_one]
      exact max_le (by positivity) (max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left zero_le_one))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)).trans
        (hx_max_le ⟨(p, τ), ⟨hp, hτ⟩, rfl⟩))
  simpa [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hcomp_deriv hcomp_bound hs ht

private lemma exists_tube_lipschitz_of_contDiffOn {S : Set P} {Ω : Set (P × ℝ × E)}
    {G : P × ℝ × E → E} {Y : P → ℝ → E}
    (hS : IsCompact S) (hS_ne : S.Nonempty) (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ 1 G Ω)
    (hY_cont : ContinuousOn (fun q : P × ℝ ↦ Y q.1 q.2) (S ×ˢ Set.Icc 0 1))
    (hY_mem : ∀ p ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, (p, t, Y p t) ∈ Ω) :
    ∃ r > 0, ∃ L ≥ 0, ∀ p ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : E,
      ‖z - Y p t‖ ≤ r → ‖G (p, t, z) - G (p, t, Y p t)‖ ≤ L * ‖z - Y p t‖ := by
  classical
  let I : Set ℝ := Set.Icc 0 1
  let φ : P × ℝ → P × ℝ × E := fun q ↦ (q.1, q.2, Y q.1 q.2)
  have hφ_cont : ContinuousOn φ (S ×ˢ I) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk hY_cont)
  let Γ : Set (P × ℝ × E) := φ '' (S ×ˢ I)
  have hΓ_compact : IsCompact Γ := (hS.prod isCompact_Icc).image_of_continuousOn hφ_cont
  have hΓ_ne : Γ.Nonempty := (hS_ne.prod ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩).image φ
  have hΓ_sub : Γ ⊆ Ω := by rintro _ ⟨⟨p, t⟩, ⟨hp, ht⟩, rfl⟩; exact hY_mem p hp t ht
  have hfderiv_cont : ContinuousOn (fderiv ℝ G) Ω := hG.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hG_diff : DifferentiableOn ℝ G Ω := hG.differentiableOn one_ne_zero
  have hlocal : ∀ x ∈ Γ, ∃ δ > 0, Metric.ball x (2 * δ) ⊆ Ω ∧
      ∀ w ∈ Metric.ball x (2 * δ), ‖fderiv ℝ G w‖ ≤ ‖fderiv ℝ G x‖ + 1 := fun x hx ↦ by
    have hxΩ : x ∈ Ω := hΓ_sub hx
    have hcont_at : ContinuousAt (fderiv ℝ G) x := hfderiv_cont.continuousAt (hΩ.mem_nhds hxΩ)
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hΩ.mem_nhds hxΩ)
        (hcont_at.norm.eventually (gt_mem_nhds (lt_add_one _))))
    refine ⟨ε / 2, half_pos hε_pos, fun w hw ↦ ?_, fun w hw ↦ ?_⟩ <;>
      rw [mul_div_cancel₀ ε two_ne_zero] at hw
    · exact (hε_ball hw).1
    · exact (hε_ball hw).2.le
  let δ : P × ℝ × E → ℝ := fun x ↦ if hx : x ∈ Γ then (hlocal x hx).choose else 1
  have hδ_pos : ∀ x ∈ Γ, 0 < δ x := fun x hx ↦ by
    simp only [δ, hx, ↓reduceDIte]; exact (hlocal x hx).choose_spec.1
  have hδ_sub : ∀ x ∈ Γ, Metric.ball x (2 * δ x) ⊆ Ω := fun x hx ↦ by
    simp only [δ, hx, ↓reduceDIte]; exact (hlocal x hx).choose_spec.2.1
  have hδ_norm : ∀ x ∈ Γ, ∀ w ∈ Metric.ball x (2 * δ x),
      ‖fderiv ℝ G w‖ ≤ ‖fderiv ℝ G x‖ + 1 := fun x hx ↦ by
    simp only [δ, hx, ↓reduceDIte]; exact (hlocal x hx).choose_spec.2.2
  obtain ⟨F, hF_sub, hF_cover⟩ := hΓ_compact.elim_nhds_subcover (fun x ↦ Metric.ball x (δ x))
    (fun x hx ↦ Metric.ball_mem_nhds x (hδ_pos x hx))
  have hF_ne : F.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hΓ_ne
    obtain ⟨x, hxF, _⟩ := Set.mem_iUnion₂.mp (hF_cover hy₀)
    exact ⟨x, hxF⟩
  let r : ℝ := (F.inf' hF_ne δ) / 2
  have hr_pos : 0 < r :=
    half_pos ((Finset.lt_inf'_iff hF_ne).mpr fun x hx ↦ hδ_pos x (hF_sub x hx))
  let L : ℝ := F.sup' hF_ne (fun x ↦ ‖fderiv ℝ G x‖ + 1)
  have hL_nonneg : 0 ≤ L := by
    obtain ⟨x₀, hx₀⟩ := hF_ne
    exact (by positivity : 0 ≤ ‖fderiv ℝ G x₀‖ + 1).trans
      (Finset.le_sup' (fun u ↦ ‖fderiv ℝ G u‖ + 1) hx₀)
  let inE : E →L[ℝ] P × ℝ × E :=
    (0 : E →L[ℝ] P).prod ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))
  refine ⟨r, hr_pos, L, hL_nonneg, fun p hp t ht z hz ↦ ?_⟩
  obtain ⟨x, hxF, hx_ball⟩ := Set.mem_iUnion₂.mp (hF_cover ⟨(p, t), ⟨hp, ht⟩, rfl⟩)
  have hxΓ : x ∈ Γ := hF_sub x hxF
  have hr_lt_δ : r < δ x := by
    linarith [Finset.inf'_le δ hxF, hδ_pos x hxΓ, show r = (F.inf' hF_ne δ) / 2 from rfl]
  let Bz : Set E := Metric.closedBall (Y p t) r
  have hBz_in_ball : ∀ w ∈ Bz, (p, t, w) ∈ Metric.ball x (2 * δ x) := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball] at hx_ball ⊢
    have hdist_pt : dist (p, t, w) (p, t, Y p t) = ‖w - Y p t‖ := by simp [dist_eq_norm]
    linarith [dist_triangle (p, t, w) (p, t, Y p t) x]
  have hg_deriv : ∀ w ∈ Bz, HasFDerivWithinAt (fun u : E ↦ G (p, t, u))
      ((fderiv ℝ G (p, t, w)).comp inE) Bz w := fun w hw ↦ by
    have hG_w : HasFDerivAt G (fderiv ℝ G (p, t, w)) (p, t, w) :=
      (hG_diff.differentiableAt (hΩ.mem_nhds (hδ_sub x hxΓ (hBz_in_ball w hw)))).hasFDerivAt
    have hin_w : HasFDerivAt (fun u : E ↦ (p, (t, u))) inE w :=
      (hasFDerivAt_const p w).prodMk ((hasFDerivAt_const t w).prodMk (hasFDerivAt_id w))
    exact (hG_w.comp w hin_w).hasFDerivWithinAt
  have hg_bound : ∀ w ∈ Bz, ‖(fderiv ℝ G (p, t, w)).comp inE‖ ≤ L := fun w hw ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ hL_nonneg fun v ↦ ?_
    have h1 : ‖((fderiv ℝ G (p, t, w)).comp inE) v‖ ≤ ‖fderiv ℝ G (p, t, w)‖ * ‖v‖ := by
      simpa [inE, Prod.norm_mk] using ContinuousLinearMap.le_opNorm (fderiv ℝ G (p, t, w)) (inE v)
    have h2 : ‖fderiv ℝ G (p, t, w)‖ ≤ L :=
      (hδ_norm x hxΓ (p, t, w) (hBz_in_ball w hw)).trans
        (Finset.le_sup' (fun u ↦ ‖fderiv ℝ G u‖ + 1) hxF)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg v))
  exact (convex_closedBall (Y p t) r).norm_image_sub_le_of_norm_hasFDerivWithin_le hg_deriv hg_bound
    (Metric.mem_closedBall_self hr_pos.le) (by rwa [Metric.mem_closedBall, dist_eq_norm])

/-- Smoothness-to-tube extraction: if `S ⊆ P` is compact, `Ω ⊆ P × ℝ × E` is open, `G` is `C^1` on
`Ω`, and `(p, t) ↦ Y p t` is continuous on `S ×ˢ [0, 1]`, remains in `Ω`, and solves
`Y'(p, t) = G(p, t, Y(p, t))` on `[0, 1]`, then Forward Euler converges uniformly at rate `O(1 / N)`
over all `p ∈ S` without finite-dimensionality or completeness assumptions on `P` or `E`. -/
theorem exists_uniform_nonautoEulerTraj_bound_of_contDiffOn {S : Set P} {Ω : Set (P × ℝ × E)}
    {G : P × ℝ × E → E} {Y : P → ℝ → E}
    (hS : IsCompact S) (hΩ : IsOpen Ω) (hG : ContDiffOn ℝ 1 G Ω)
    (hY_cont : ContinuousOn (fun q : P × ℝ ↦ Y q.1 q.2) (S ×ˢ Set.Icc 0 1))
    (hY_mem : ∀ p ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, (p, t, Y p t) ∈ Ω)
    (hY_ode : ∀ p ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (Y p) (G (p, t, Y p t)) (Set.Icc 0 1) t) :
    ∃ C ≥ 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ p ∈ S,
      ‖nonautoEulerTraj (fun t z ↦ G (p, t, z)) (Y p 0) (1 / (N : ℝ)) N - Y p 1‖ ≤
        C / (N : ℝ) := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact ⟨0, le_rfl, 1, le_rfl, fun _ _ _ hp ↦ hp.elim⟩
  obtain ⟨M, hM, hf_traj⟩ :=
    exists_traj_lipschitz_of_contDiffOn hS hS_ne hΩ hG hY_cont hY_mem hY_ode
  obtain ⟨r, hr, L, hL, hf_tube⟩ :=
    exists_tube_lipschitz_of_contDiffOn hS hS_ne hΩ hG hY_cont hY_mem
  exact exists_uniform_nonautoEulerTraj_bound_of_tube hL hM hr hY_ode hf_traj hf_tube

end UniformParameterContDiff

/-! ### Probabilistic Moment (`mean`, `variance`, `std`) Error Propagation -/

section ProbabilisticMoments

/-- Standard deviation `√(Var[X; μ])` of a real-valued random variable `X` under measure `μ`. -/
@[expose]
noncomputable def probStdDev {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : MeasureTheory.Measure Ω) : ℝ :=
  Real.sqrt (ProbabilityTheory.variance X μ)

/-- Definitional unfolding of `probStdDev`. -/
lemma probStdDev_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ)
    (μ : MeasureTheory.Measure Ω) :
    probStdDev X μ = Real.sqrt (ProbabilityTheory.variance X μ) := rfl

section BasicStdDev

variable {Ω : Type*} [MeasurableSpace Ω]

@[simp, grind =]
lemma probStdDev_zero (μ : MeasureTheory.Measure Ω) : probStdDev 0 μ = 0 := by
  simp [probStdDev_def]

@[simp, grind =]
lemma probStdDev_zero_measure (X : Ω → ℝ) :
    probStdDev X (0 : MeasureTheory.Measure Ω) = 0 := by
  simp [probStdDev_def]

@[simp]
lemma probStdDev_nonneg (X : Ω → ℝ) (μ : MeasureTheory.Measure Ω) :
    0 ≤ probStdDev X μ :=
  Real.sqrt_nonneg _

@[simp, grind =]
lemma sq_probStdDev (X : Ω → ℝ) (μ : MeasureTheory.Measure Ω) :
    probStdDev X μ ^ 2 = ProbabilityTheory.variance X μ :=
  Real.sq_sqrt (ProbabilityTheory.variance_nonneg X μ)

@[simp, grind =]
lemma probStdDev_neg (X : Ω → ℝ) (μ : MeasureTheory.Measure Ω) :
    probStdDev (-X) μ = probStdDev X μ := by
  rw [probStdDev_def, probStdDev_def, ProbabilityTheory.variance_neg]

@[simp]
lemma probStdDev_fun_neg (X : Ω → ℝ) (μ : MeasureTheory.Measure Ω) :
    probStdDev (fun ω ↦ -X ω) μ = probStdDev X μ := by
  rw [probStdDev_def, probStdDev_def, ProbabilityTheory.variance_fun_neg]

@[simp]
lemma probStdDev_const_mul (c : ℝ) (X : Ω → ℝ) (μ : MeasureTheory.Measure Ω) :
    probStdDev (fun ω ↦ c * X ω) μ = |c| * probStdDev X μ := by
  rw [probStdDev_def, probStdDev_def, ProbabilityTheory.variance_const_mul,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

@[simp, grind =]
lemma probStdDev_smul (c : ℝ) (X : Ω → ℝ) (μ : MeasureTheory.Measure Ω) :
    probStdDev (c • X) μ = |c| * probStdDev X μ :=
  probStdDev_const_mul c X μ

/-- Almost-everywhere equal random variables have equal `probStdDev`. -/
theorem probStdDev_congr {X Y : Ω → ℝ} {μ : MeasureTheory.Measure Ω} (h : X =ᵐ[μ] Y) :
    probStdDev X μ = probStdDev Y μ := by
  rw [probStdDev_def, probStdDev_def, ProbabilityTheory.variance_congr h]

section ProbabilityMeasure

variable {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]

@[simp]
lemma probStdDev_const (c : ℝ) : probStdDev (fun _ : Ω ↦ c) μ = 0 := by
  rw [probStdDev_def, ProbabilityTheory.variance_eq_integral aemeasurable_const]
  simp

/-- Translation invariance `probStdDev (X + c) μ = probStdDev X μ` under a probability measure. -/
theorem probStdDev_add_const {X : Ω → ℝ} (hX : MeasureTheory.AEStronglyMeasurable X μ) (c : ℝ) :
    probStdDev (fun ω ↦ X ω + c) μ = probStdDev X μ := by
  rw [probStdDev_def, probStdDev_def, ProbabilityTheory.variance_add_const hX c]

/-- Translation invariance `probStdDev (X - c) μ = probStdDev X μ` under a probability measure. -/
theorem probStdDev_sub_const {X : Ω → ℝ} (hX : MeasureTheory.AEStronglyMeasurable X μ) (c : ℝ) :
    probStdDev (fun ω ↦ X ω - c) μ = probStdDev X μ := by
  rw [probStdDev_def, probStdDev_def, ProbabilityTheory.variance_sub_const hX c]

end ProbabilityMeasure

end BasicStdDev

section MomentErrorBounds

variable {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
  [MeasureTheory.IsProbabilityMeasure μ]

/-- Expectation (`mean`) stability under an almost-sure `ε`-error bound in any real normed space:
if `X` and `Y` are Bochner integrable and `‖X ω - Y ω‖ ≤ ε` a.e. (`0 ≤ ε`), then
`‖∫ ω, X ω ∂μ - ∫ ω, Y ω ∂μ‖ ≤ ε`. -/
theorem norm_integral_sub_le_of_ae_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X Y : Ω → E} {ε : ℝ}
    (hX : MeasureTheory.Integrable X μ) (hY : MeasureTheory.Integrable Y μ) (hε : 0 ≤ ε)
    (hXY : ∀ᵐ ω ∂μ, ‖X ω - Y ω‖ ≤ ε) :
    ‖∫ ω, X ω ∂μ - ∫ ω, Y ω ∂μ‖ ≤ ε := by
  rw [← MeasureTheory.integral_sub hX hY]
  have hlin : (∫⁻ ω, ENNReal.ofReal ‖X ω - Y ω‖ ∂μ) ≤ ENNReal.ofReal ε := by
    calc
      (∫⁻ ω, ENNReal.ofReal ‖X ω - Y ω‖ ∂μ)
          ≤ ∫⁻ _ : Ω, ENNReal.ofReal ε ∂μ :=
            MeasureTheory.lintegral_mono_ae (hXY.mono fun _ hω ↦ ENNReal.ofReal_le_ofReal hω)
      _ = ENNReal.ofReal ε := by simp
  calc
    ‖∫ ω, X ω - Y ω ∂μ‖
        ≤ (∫⁻ ω, ENNReal.ofReal ‖X ω - Y ω‖ ∂μ).toReal :=
          MeasureTheory.norm_integral_le_lintegral_norm _
    _ ≤ (ENNReal.ofReal ε).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    _ = ε := ENNReal.toReal_ofReal hε

/-- Scalar expectation stability: if `X, Y : Ω → ℝ` are integrable and `|X ω - Y ω| ≤ ε` a.e.
(`0 ≤ ε`), then `|∫ ω, X ω ∂μ - ∫ ω, Y ω ∂μ| ≤ ε`. -/
theorem abs_integral_sub_le_of_ae_bound {X Y : Ω → ℝ} {ε : ℝ}
    (hX : MeasureTheory.Integrable X μ) (hY : MeasureTheory.Integrable Y μ) (hε : 0 ≤ ε)
    (hXY : ∀ᵐ ω ∂μ, |X ω - Y ω| ≤ ε) :
    |∫ ω, X ω ∂μ - ∫ ω, Y ω ∂μ| ≤ ε := by
  simpa [Real.norm_eq_abs] using norm_integral_sub_le_of_ae_bound hX hY hε
    (by simpa [Real.norm_eq_abs] using hXY)

private lemma probStdDev_eq_norm_centered_toLp {X : Ω → ℝ} (hX : MeasureTheory.MemLp X 2 μ) :
    probStdDev X μ =
      ‖(hX.sub (MeasureTheory.memLp_const (∫ ω, X ω ∂μ))).toLp
        (X - fun _ ↦ ∫ ω', X ω' ∂μ)‖ := by
  let hXc := hX.sub (MeasureTheory.memLp_const (∫ ω, X ω ∂μ))
  let u : MeasureTheory.Lp ℝ 2 μ := hXc.toLp (X - fun _ ↦ ∫ ω', X ω' ∂μ)
  have hnorm_sq : ‖u‖ ^ 2 = ProbabilityTheory.variance X μ := by
    rw [← real_inner_self_eq_norm_sq u, MeasureTheory.L2.inner_def,
      ProbabilityTheory.variance_eq_integral hX.aemeasurable]
    refine MeasureTheory.integral_congr_ae ((hXc.coeFn_toLp).mono fun ω hω ↦ ?_)
    simp [u, hω, sq]
  rw [probStdDev_def, ← hnorm_sq, Real.sqrt_sq (norm_nonneg u)]

/-- If `Z ∈ L^2(μ)` satisfies `|Z ω| ≤ ε` a.e. (`0 ≤ ε`), then `probStdDev Z μ ≤ ε`. -/
theorem probStdDev_le_of_ae_abs_le {Z : Ω → ℝ} {ε : ℝ}
    (hZ : MeasureTheory.MemLp Z 2 μ) (hε : 0 ≤ ε) (hZε : ∀ᵐ ω ∂μ, |Z ω| ≤ ε) :
    probStdDev Z μ ≤ ε := by
  have hvar : ProbabilityTheory.variance Z μ ≤ ε ^ 2 := by
    calc
      ProbabilityTheory.variance Z μ
          ≤ ∫ ω, (Z ^ 2) ω ∂μ :=
            ProbabilityTheory.variance_le_expectation_sq hZ.aestronglyMeasurable
      _ ≤ ∫ _ : Ω, ε ^ 2 ∂μ := by
        refine MeasureTheory.integral_mono_ae hZ.integrable_sq (MeasureTheory.integrable_const _)
          (hZε.mono fun ω hω ↦ ?_)
        have hsq : Z ω ^ 2 ≤ ε ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hε])
        simpa [Pi.pow_apply] using hsq
      _ = ε ^ 2 := by simp
  calc
    probStdDev Z μ = Real.sqrt (ProbabilityTheory.variance Z μ) := rfl
    _ ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hvar
    _ = ε := Real.sqrt_sq hε

/-- Reverse triangle inequality for `probStdDev` on `L^2(μ)`: for `X, Y ∈ L^2(μ)` under a
probability measure, `|probStdDev X μ - probStdDev Y μ| ≤ probStdDev (X - Y) μ`. -/
theorem abs_probStdDev_sub_le_probStdDev_sub {X Y : Ω → ℝ}
    (hX : MeasureTheory.MemLp X 2 μ) (hY : MeasureTheory.MemLp Y 2 μ) :
    |probStdDev X μ - probStdDev Y μ| ≤ probStdDev (X - Y) μ := by
  let hXc := hX.sub (MeasureTheory.memLp_const (∫ ω, X ω ∂μ))
  let hYc := hY.sub (MeasureTheory.memLp_const (∫ ω, Y ω ∂μ))
  let hXYc := (hX.sub hY).sub (MeasureTheory.memLp_const (∫ ω, (X - Y) ω ∂μ))
  let u : MeasureTheory.Lp ℝ 2 μ := hXc.toLp (X - fun _ ↦ ∫ ω', X ω' ∂μ)
  let v : MeasureTheory.Lp ℝ 2 μ := hYc.toLp (Y - fun _ ↦ ∫ ω', Y ω' ∂μ)
  let w : MeasureTheory.Lp ℝ 2 μ := hXYc.toLp (X - Y - fun _ ↦ ∫ ω', (X - Y) ω' ∂μ)
  have huv_eq_w : u - v = w := by
    dsimp only [u, v, w]
    rw [← MeasureTheory.MemLp.toLp_sub hXc hYc]
    refine MeasureTheory.MemLp.toLp_congr (hXc.sub hYc) hXYc
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hint_sub : ∫ ω', X ω' - Y ω' ∂μ = ∫ ω', X ω' ∂μ - ∫ ω', Y ω' ∂μ :=
      MeasureTheory.integral_sub (hX.integrable one_le_two) (hY.integrable one_le_two)
    simp only [Pi.sub_apply]
    linarith [hint_sub]
  rw [probStdDev_eq_norm_centered_toLp hX, probStdDev_eq_norm_centered_toLp hY,
    probStdDev_eq_norm_centered_toLp (hX.sub hY)]
  change |‖u‖ - ‖v‖| ≤ ‖w‖
  rw [← huv_eq_w]
  exact abs_norm_sub_norm_le u v

/-- **Standard-Deviation Error Propagation**: if `X, Y ∈ L^2(μ)` under a probability measure `μ`
and `|X ω - Y ω| ≤ ε` a.e. (`0 ≤ ε`), then `|probStdDev X μ - probStdDev Y μ| ≤ ε` unconditionally
(including when `variance Y μ = 0`). -/
theorem abs_probStdDev_sub_le_of_ae_bound {X Y : Ω → ℝ} {ε : ℝ}
    (hX : MeasureTheory.MemLp X 2 μ) (hY : MeasureTheory.MemLp Y 2 μ) (hε : 0 ≤ ε)
    (hXY : ∀ᵐ ω ∂μ, |X ω - Y ω| ≤ ε) :
    |probStdDev X μ - probStdDev Y μ| ≤ ε :=
  (abs_probStdDev_sub_le_probStdDev_sub hX hY).trans
    (probStdDev_le_of_ae_abs_le (hX.sub hY) hε (by simpa [Pi.sub_apply] using hXY))

/-- **Variance Error Propagation**: if `X, Y ∈ L^2(μ)` under a probability measure `μ` and
`|X ω - Y ω| ≤ ε` a.e. (`0 ≤ ε`), then
`|Var[X; μ] - Var[Y; μ]| ≤ ε * (2 * probStdDev Y μ + ε)`. -/
theorem abs_variance_sub_le_of_ae_bound {X Y : Ω → ℝ} {ε : ℝ}
    (hX : MeasureTheory.MemLp X 2 μ) (hY : MeasureTheory.MemLp Y 2 μ) (hε : 0 ≤ ε)
    (hXY : ∀ᵐ ω ∂μ, |X ω - Y ω| ≤ ε) :
    |ProbabilityTheory.variance X μ - ProbabilityTheory.variance Y μ| ≤
      ε * (2 * probStdDev Y μ + ε) := by
  have hstd := abs_probStdDev_sub_le_of_ae_bound hX hY hε hXY
  have hX_le : probStdDev X μ ≤ probStdDev Y μ + ε := by
    linarith [(abs_le.mp hstd).2]
  have hdiff : ProbabilityTheory.variance X μ - ProbabilityTheory.variance Y μ =
      (probStdDev X μ - probStdDev Y μ) * (probStdDev X μ + probStdDev Y μ) := by
    rw [← sq_probStdDev X μ, ← sq_probStdDev Y μ]
    ring
  rw [hdiff, abs_mul, abs_of_nonneg (add_nonneg (probStdDev_nonneg X μ) (probStdDev_nonneg Y μ))]
  exact mul_le_mul hstd (by linarith)
    (add_nonneg (probStdDev_nonneg X μ) (probStdDev_nonneg Y μ)) hε

end MomentErrorBounds

end ProbabilisticMoments

/-! ### Non-Vacuity and Sharpness Witnesses -/

section EulerWitnesses

/-- Single-step (`N = 1`) affine exactness witness on `ℝ`: for constant velocity `v` and initial
state `y₀`, Forward Euler hits `y₀ + v` with zero error in a single step. -/
theorem nonautoEulerTraj_affine_exact_one (y₀ v : ℝ) :
    nonautoEulerTraj (fun _ _ : ℝ ↦ v) y₀ 1 1 = y₀ + v ∧
      |nonautoEulerTraj (fun _ _ : ℝ ↦ v) y₀ 1 1 - (y₀ + v)| = 0 := by
  simp

/-- Closed-form Forward Euler trajectory for the non-autonomous quadratic test problem `y'(t) = 2t`
(`y(0) = 0`): `y_n = n * (n - 1) * h ^ 2` for every step size `h` and step index `n`. -/
theorem nonautoEulerTraj_two_mul_time (h : ℝ) (n : ℕ) :
    nonautoEulerTraj (fun t (_ : ℝ) ↦ 2 * t) (0 : ℝ) h n = (n : ℝ) * ((n : ℝ) - 1) * h ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [nonautoEulerTraj_succ, ih, smul_eq_mul]
    push_cast
    ring

/-- Terminal state `1 - 1 / N` of `N`-step Forward Euler (`1 ≤ N`) on `y'(t) = 2t`, `y(0) = 0`. -/
theorem nonautoEulerTraj_two_mul_time_unit_step {N : ℕ} (hN : 1 ≤ N) :
    nonautoEulerTraj (fun t (_ : ℝ) ↦ 2 * t) (0 : ℝ) (1 / (N : ℝ)) N = 1 - 1 / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  rw [nonautoEulerTraj_two_mul_time]
  field_simp

/-- Sharpness witness for the `O(1 / N)` exponent and leading constant `(M / 2)` on `y(t) = t ^ 2`
(`f(t, z) = 2t`, `M = 2`, `L = 0`): for every `N ≥ 1`, the terminal Forward Euler error equals
`1 / N` identically. -/
theorem abs_nonautoEulerTraj_two_mul_time_sub_one {N : ℕ} (hN : 1 ≤ N) :
    |nonautoEulerTraj (fun t (_ : ℝ) ↦ 2 * t) (0 : ℝ) (1 / (N : ℝ)) N - 1| = 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  rw [nonautoEulerTraj_two_mul_time_unit_step hN]
  have hdiff : 1 - 1 / (N : ℝ) - 1 = -(1 / (N : ℝ)) := by ring
  rw [hdiff, abs_neg, abs_of_pos (one_div_pos.mpr hN_pos)]

/-- Intended-domain non-vacuity witness for `exists_uniform_nonautoEulerTraj_bound_of_contDiffOn`:
the bilinear parameter-state ODE family `y_p'(t) = p * y_p(t)`, `y_p(0) = 1` (`y_p(t) = exp(p t)`)
over the compact parameter interval `p ∈ [0, 1]` admits a uniform `O(1 / N)` Forward Euler bound. -/
theorem exists_uniform_euler_bound_exp_family :
    ∃ C ≥ 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ p ∈ Set.Icc (0 : ℝ) 1,
      ‖nonautoEulerTraj (fun _ z : ℝ ↦ p * z) (1 : ℝ) (1 / (N : ℝ)) N - Real.exp p‖ ≤
        C / (N : ℝ) := by
  let G : ℝ × ℝ × ℝ → ℝ := fun x ↦ x.1 * x.2.2
  let Y : ℝ → ℝ → ℝ := fun p t ↦ Real.exp (p * t)
  have hG : ContDiffOn ℝ 1 G Set.univ :=
    contDiff_fst.mul (contDiff_snd.comp contDiff_snd) |>.contDiffOn
  have hY_cont : ContinuousOn (fun q : ℝ × ℝ ↦ Y q.1 q.2) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_fst.mul continuous_snd)).continuousOn
  have hY_ode : ∀ p ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (Y p) (G (p, t, Y p t)) (Set.Icc 0 1) t := by
    intro p _ t _
    have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (p * τ)) (Real.exp (p * t) * p) t := by
      simpa using ((hasDerivAt_id t).const_mul p).exp
    have heq : Real.exp (p * t) * p = G (p, t, Y p t) := by
      simp [G, Y, mul_comm]
    exact heq ▸ hd.hasDerivWithinAt
  obtain ⟨C, hC, N₀, hN₀, hbound⟩ :=
    exists_uniform_nonautoEulerTraj_bound_of_contDiffOn isCompact_Icc isOpen_univ hG hY_cont
      (fun _ _ _ _ ↦ Set.mem_univ _) hY_ode
  refine ⟨C, hC, N₀, hN₀, fun N hN p hp ↦ ?_⟩
  have hp_bound := hbound N hN p hp
  simpa [G, Y] using hp_bound

end EulerWitnesses

end PaperLib.Optimization
