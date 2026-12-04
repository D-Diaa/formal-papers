module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StochasticDiagPrecond
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity

/-!
# Non-Convex Convergence of Stochastic Diagonal Preconditioned Optimization

Expected weighted gradient bounds and `O(log T / √T)` non-convex stochastic convergence theorems for
generalized Adam-type diagonal preconditioned methods on `EuclideanSpace ℝ ι` under standard Lean
axioms, following Chen, Liu, Sun, and Hong (*On the Convergence of A Class of Adam-Type Algorithms
for Non-Convex Optimization*, ICLR 2019, Theorem 3.1 and Corollary 3.1).

Using Euclidean `L²` gradient bounds `‖g t ω‖ ≤ G` and `‖gradJ (θ t ω)‖ ≤ G`, all constants
`adamDiagC₁`, `adamDiagC₂`, `adamDiagC₃` and `adamCorC₁`–`adamCorC₃` are completely independent of
both the parameter dimension `Fintype.card ι` and the horizon `T`, while causal independence allows
the adaptive preconditioner `v t` to depend on the current stochastic gradient `g t`.

## Main declarations

* `Optimization.stochasticDiagPrecond_expected_weighted_grad_sq_le`
* `Optimization.stochasticDiagPrecond_expected_weighted_grad_sq_le_predictable`
* `Optimization.stochasticDiagPrecond_min_expected_grad_sq_le_cmax`
* `Optimization.stochasticDiagPrecond_min_expected_grad_sq_le`
* `Optimization.stochasticDiagPrecond_bool_witness`
* `Optimization.stochasticDiagPrecond_beta_one_stall_witness`
-/

public section

noncomputable section

open BigOperators Finset MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal RealInnerProductSpace

namespace Optimization

section InternalHelpers

private lemma abs_coord_le_of_norm_le {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι} {G : ℝ}
    (hx : ‖x‖ ≤ G) (j : ι) : |x j| ≤ G :=
  (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j : |x j| ≤ ‖x‖).trans hx

private lemma inv_div_anti_of_div_mono {ι : Type*} {η : ℕ → ℝ} {v : ℕ → EuclideanSpace ℝ ι}
    {c_min : ℝ} (hc_min : 0 < c_min) (hη_pos : ∀ t, 1 ≤ t → 0 < η t)
    (hv_lo : ∀ t, 1 ≤ t → ∀ j, c_min ≤ v t j)
    (hmono : ∀ t, 2 ≤ t → ∀ j, v (t - 1) j / η (t - 1) ≤ v t j / η t) :
    (∀ t, 1 ≤ t → ∀ j, 0 ≤ η t / v t j) ∧
      (∀ t, 1 ≤ t → ∀ j, η (t + 1) / v (t + 1) j ≤ η t / v t j) := by
  refine ⟨fun t ht j ↦ div_nonneg (hη_pos t ht).le (hc_min.trans_le (hv_lo t ht j)).le,
    fun t ht j ↦ ?_⟩
  have hinv := one_div_le_one_div_of_le (div_pos (hc_min.trans_le (hv_lo t ht j)) (hη_pos t ht))
    (by simpa only [Nat.add_sub_cancel] using hmono (t + 1) (by omega) j)
  rwa [one_div_div, one_div_div] at hinv

private lemma measurable_coord {Ω ι : Type*} [MeasurableSpace Ω]
    {f : Ω → EuclideanSpace ℝ ι} (hf : Measurable f) (j : ι) : Measurable (fun ω ↦ f ω j) :=
  (measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (ι → ℝ)).comp hf)

private lemma integrable_of_measurable_bounded {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ} (hm : Measurable f) {M : ℝ}
    (hbd : ∀ ω, |f ω| ≤ M) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable M (Filter.Eventually.of_forall fun ω ↦ by
    simpa only [Real.norm_eq_abs] using hbd ω)

private lemma measurable_theta_of_step {Ω ι : Type*} [MeasurableSpace Ω]
    {θ g v : ℕ → Ω → EuclideanSpace ℝ ι} {η β : ℕ → ℝ}
    (hstep : ∀ t ω, θ (t + 1) ω =
      diagPrecondStep (η t) (adamMomentumSeq β g t ω) (v t ω) (θ t ω))
    (hθ₀ : Measurable (θ 0)) (hg : ∀ t, Measurable (g t)) (hv : ∀ t, Measurable (v t))
    (t : ℕ) : Measurable (θ t) := by
  induction t with
  | zero => exact hθ₀
  | succ t ih =>
    have hm : ∀ k, Measurable (adamMomentumSeq β g k) := fun k ↦ by
      induction k with
      | zero =>
        rw [show adamMomentumSeq β g 0 = fun _ ↦ 0 from funext (adamMomentumSeq_zero β g)]
        exact measurable_const
      | succ s ihs =>
        rw [show adamMomentumSeq β g (s + 1) = fun ω ↦ WithLp.toLp 2 (fun j ↦
            β (s + 1) * adamMomentumSeq β g s ω j + (1 - β (s + 1)) * g (s + 1) ω j) by
          ext ω j; simp]
        exact (WithLp.measurable_toLp 2 (ι → ℝ)).comp (measurable_pi_iff.mpr fun j ↦
          ((measurable_coord ihs j).const_mul (β (s + 1))).add
            ((measurable_coord (hg (s + 1)) j).const_mul (1 - β (s + 1))))
    have heq : θ (t + 1) = fun ω ↦
        WithLp.toLp 2 (fun j ↦ θ t ω j - η t * adamMomentumSeq β g t ω j / v t ω j) := by
      ext ω j; simp only [hstep t ω, diagPrecondStep_apply]
    rw [heq]
    exact (WithLp.measurable_toLp 2 (ι → ℝ)).comp (measurable_pi_iff.mpr fun j ↦
      (measurable_coord ih j).sub
        (((measurable_coord (hm t) j).const_mul (η t)).div (measurable_coord (hv t) j)))

private lemma abs_sum_mul_div_le_norm {ι : Type*} [Fintype ι] (a b v : EuclideanSpace ℝ ι)
    {c_min : ℝ} (hc_min : 0 < c_min) (hv_lo : ∀ j, c_min ≤ v j) :
    |∑ j : ι, a j * b j / v j| ≤ ‖a‖ * ‖b‖ / c_min := by
  have hpt : ∑ j : ι, |a j * b j / v j| ≤ (1 / c_min) * ∑ j : ι, |a j| * |b j| := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_div, abs_mul, abs_of_pos (hc_min.trans_le (hv_lo j)), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hc_min (hv_lo j)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ |a j|) (fun j ↦ |b j|)
  have hna : ∑ j : ι, |a j| ^ 2 = ‖a‖ ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
  have hnb : ∑ j : ι, |b j| ^ 2 = ‖b‖ ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
  rw [hna, hnb] at hcs
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg a),
    Real.sqrt_sq (norm_nonneg b)] at hsqrt
  linarith [Finset.abs_sum_le_sum_abs (fun j ↦ a j * b j / v j) Finset.univ,
    mul_le_mul_of_nonneg_left hsqrt (one_div_nonneg.mpr hc_min.le),
    show (1 / c_min) * (‖a‖ * ‖b‖) = ‖a‖ * ‖b‖ / c_min by ring]

private lemma integrable_grad_mul_noise_div_coord {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {gradJ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hgrad_meas : Measurable gradJ)
    {θ g u : Ω → EuclideanSpace ℝ ι} (hθ_meas : Measurable θ) (hg_meas : Measurable g)
    (hu_meas : Measurable u) {c_min G : ℝ} (hc_min : 0 < c_min) (hG : 0 ≤ G)
    (hu_lo : ∀ ω j, c_min ≤ u ω j) (hgrad_bd : ∀ ω, ‖gradJ (θ ω)‖ ≤ G)
    (hg_bd : ∀ ω, ‖g ω‖ ≤ G) (j : ι) :
    Integrable (fun ω ↦ gradJ (θ ω) j * (g ω j - gradJ (θ ω) j) / u ω j) μ := by
  refine integrable_of_measurable_bounded
    (((measurable_coord (hgrad_meas.comp hθ_meas) j).mul
      ((measurable_coord hg_meas j).sub (measurable_coord (hgrad_meas.comp hθ_meas) j))).div
      (measurable_coord hu_meas j)) (M := G * (2 * G) / c_min) fun ω ↦ ?_
  rw [abs_div, abs_mul, abs_of_pos (hc_min.trans_le (hu_lo ω j))]
  exact div_le_div₀ (mul_nonneg hG (mul_nonneg zero_le_two hG))
    (mul_le_mul (abs_coord_le_of_norm_le (hgrad_bd ω) j)
      (by linarith [abs_coord_le_of_norm_le (hg_bd ω) j, abs_coord_le_of_norm_le (hgrad_bd ω) j,
        abs_sub (g ω j) (gradJ (θ ω) j)]) (abs_nonneg _) hG) hc_min (hu_lo ω j)

private lemma abs_inv_sub_inv_le {a b c d c_min : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc_min : 0 < c_min) (hc : c_min ≤ c) (hd : c_min ≤ d) :
    |a / c - b / d| ≤ a / c_min + b / c_min := by
  have h1 : |a / c| ≤ a / c_min := by
    rw [abs_div, abs_of_pos ha, abs_of_pos (hc_min.trans_le hc)]
    exact div_le_div_of_nonneg_left ha.le hc_min hc
  have h2 : |b / d| ≤ b / c_min := by
    rw [abs_div, abs_of_pos hb, abs_of_pos (hc_min.trans_le hd)]
    exact div_le_div_of_nonneg_left hb.le hc_min hd
  linarith [abs_sub (a / c) (b / d)]

private lemma sum_sq_adamMomentumSeq_coord_le {Ω ι : Type*} (β : ℕ → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ ι) (α : ℕ → ℝ) {β_max : ℝ}
    (hβ0 : ∀ s, 0 ≤ β (s + 1)) (hβ_le : ∀ s, β (s + 1) ≤ β_max) (hβ_lt : β_max < 1)
    (hα_nn : ∀ t, 1 ≤ t → 0 ≤ α t) (hα_anti : ∀ t, 1 ≤ t → α (t + 1) ≤ α t)
    (T : ℕ) (ω : Ω) (j : ι) :
    ∑ t ∈ Finset.Icc 1 T, (α t * adamMomentumSeq β g t ω j) ^ 2 ≤
      (1 / (1 - β_max)) * ∑ t ∈ Finset.Icc 1 T, (α t * g t ω j) ^ 2 := by
  have h1β : 0 < 1 - β_max := sub_pos.mpr hβ_lt
  have hβ_max_nn : 0 ≤ β_max := (hβ0 0).trans (hβ_le 0)
  have hstep_sq : ∀ s : ℕ, 1 ≤ s →
      (α (s + 1) * adamMomentumSeq β g (s + 1) ω j) ^ 2 ≤
        β_max * (α s * adamMomentumSeq β g s ω j) ^ 2 + (α (s + 1) * g (s + 1) ω j) ^ 2 := by
    intro s hs
    have hmul : α (s + 1) * adamMomentumSeq β g (s + 1) ω j =
        β (s + 1) * (α (s + 1) * adamMomentumSeq β g s ω j) +
          (1 - β (s + 1)) * (α (s + 1) * g (s + 1) ω j) := by
      rw [adamMomentumSeq_succ_apply]; ring
    have hconv : (α (s + 1) * adamMomentumSeq β g (s + 1) ω j) ^ 2 ≤
        β (s + 1) * (α (s + 1) * adamMomentumSeq β g s ω j) ^ 2 +
          (1 - β (s + 1)) * (α (s + 1) * g (s + 1) ω j) ^ 2 := by
      rw [hmul]; nlinarith [sq_nonneg (α (s + 1) * adamMomentumSeq β g s ω j -
        α (s + 1) * g (s + 1) ω j), mul_nonneg (hβ0 s) (sub_nonneg.mpr ((hβ_le s).trans hβ_lt.le))]
    have hα_sq : (α (s + 1) * adamMomentumSeq β g s ω j) ^ 2 ≤
        (α s * adamMomentumSeq β g s ω j) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq' (by linarith [hα_nn (s + 1) (by omega), hα_nn s hs]) (hα_anti s hs))
        (sq_nonneg _)
    linarith [mul_le_mul (hβ_le s) hα_sq (sq_nonneg _) hβ_max_nn,
      mul_le_of_le_one_left (sq_nonneg (α (s + 1) * g (s + 1) ω j))
        (by linarith [hβ0 s] : 1 - β (s + 1) ≤ 1)]
  have htel : ∀ n : ℕ, (1 - β_max) * ∑ t ∈ Finset.Icc 1 n, (α t * adamMomentumSeq β g t ω j) ^ 2 +
      β_max * (if n = 0 then 0 else (α n * adamMomentumSeq β g n ω j) ^ 2) ≤
      ∑ t ∈ Finset.Icc 1 n, (α t * g t ω j) ^ 2 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      cases n with
      | zero =>
        simp only [zero_add, show Finset.Icc 1 0 = ∅ from rfl, Finset.sum_empty, add_zero,
          Nat.one_ne_zero, ↓reduceIte, adamMomentumSeq_succ_apply, adamMomentumSeq_zero_apply,
          mul_zero, zero_add]
        have hsq : ((1 - β 1) * (α 1 * g 1 ω j)) ^ 2 ≤ (α 1 * g 1 ω j) ^ 2 := by
          rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _)
            (by nlinarith [hβ0 0, hβ_le 0, hβ_lt] : (1 - β 1) ^ 2 ≤ 1)
        linarith [show (α 1 * ((1 - β 1) * g 1 ω j)) ^ 2 = ((1 - β 1) * (α 1 * g 1 ω j)) ^ 2 by
          ring]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte] at ih ⊢; linarith [hstep_sq (m + 1) (by omega)]
  have hnn : 0 ≤ β_max * (if T = 0 then 0 else (α T * adamMomentumSeq β g T ω j) ^ 2) := by
    split_ifs <;> positivity
  rw [one_div_mul_eq_div, le_div_iff₀ h1β]; linarith [htel T]
end InternalHelpers

section ChenLiuSunHong

private def adamAuxSeq {Ω ι : Type*} (β : ℕ → ℝ) (θ : ℕ → Ω → EuclideanSpace ℝ ι) :
    ℕ → Ω → EuclideanSpace ℝ ι
  | 0, ω => θ 0 ω
  | t + 1, ω => θ (t + 1) ω + (β (t + 1) / (1 - β (t + 1))) • (θ (t + 1) ω - θ t ω)

private lemma sum_Icc_one_ite_eq_Icc_two {α : Type*} [AddCommMonoid α] (f : ℕ → α) (T : ℕ) :
    (∑ t ∈ Finset.Icc 1 T, if t = 1 then (0 : α) else f t) = ∑ t ∈ Finset.Icc 2 T, f t := by
  cases T with
  | zero => simp
  | succ n =>
    have hIcc : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), zero_add]
    exact Finset.sum_congr rfl fun t ht ↦
      ite_eq_right_iff.mpr (fun h ↦ by simp only [Finset.mem_Icc] at ht; omega)

private lemma sum_Icc_one_ite_double_le {ι : Type*} [Fintype ι] (f g : ℕ → ι → ℝ) {C : ℝ}
    (T : ℕ) (hpt : ∀ t ∈ Finset.Icc 1 T, ∀ j : ι, f t j ≤ C * (if t = 1 then 0 else g t j)) :
    ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, f t j ≤ C * ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, g t j := by
  calc ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, f t j
      ≤ ∑ t ∈ Finset.Icc 1 T, C * if t = 1 then 0 else ∑ j : ι, g t j :=
        Finset.sum_le_sum fun t ht ↦ by
          split_ifs with h <;>
            simpa only [h, ↓reduceIte, mul_zero, Finset.sum_const_zero, Finset.mul_sum] using
              Finset.sum_le_sum fun j _ ↦ hpt t ht j
    _ = C * ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, g t j := by
        rw [← Finset.mul_sum, sum_Icc_one_ite_eq_Icc_two]

private lemma sum_inner_diag_le {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) (α : ι → ℝ)
    {G α_max : ℝ} (hG : 0 ≤ G) (hα_max : 0 ≤ α_max) (hα : ∀ j, 0 ≤ α j ∧ α j ≤ α_max)
    (hu : ‖u‖ ≤ G) (hv : ‖v‖ ≤ G) : ∑ j : ι, u j * (α j * v j) ≤ G ^ 2 * α_max := by
  let av : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j ↦ α j * v j)
  have hav : ‖av‖ ≤ α_max * G := by
    have hsq : ‖av‖ ^ 2 ≤ (α_max * G) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ j : ι, (av j) ^ 2
          = ∑ j : ι, (α j) ^ 2 * (v j) ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by simp [av, mul_pow]
        _ ≤ ∑ j : ι, α_max ^ 2 * (v j) ^ 2 := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith [(hα j).1]) (hα j).2) (sq_nonneg _)
        _ = α_max ^ 2 * ‖v‖ ^ 2 := by rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]
        _ ≤ α_max ^ 2 * G ^ 2 :=
            mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [norm_nonneg v]) hv) (sq_nonneg _)
        _ = (α_max * G) ^ 2 := by ring
    nlinarith [norm_nonneg av, mul_nonneg hα_max hG]
  have hin : ⟪u, av⟫ = ∑ j : ι, u j * (α j * v j) := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [av, mul_comm]
  have hcs := hin ▸ real_inner_le_norm u av
  linarith [mul_le_mul hu hav (norm_nonneg av) hG, show G * (α_max * G) = G ^ 2 * α_max by ring]

private lemma sum_Icc_tel_sub (f : ℕ → ℝ) (a n : ℕ) :
    ∑ t ∈ Finset.Icc a (a + n), (f t - f (t + 1)) = f a - f (a + n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc a (a + (n + 1)) = insert (a + n + 1) (Finset.Icc a (a + n)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      show a + (n + 1) = a + n + 1 by omega]; ring

private def adamTermA {Ω ι : Type*} (β η : ℕ → ℝ) (v g : ℕ → Ω → EuclideanSpace ℝ ι)
    (t : ℕ) (ω : Ω) (j : ι) : ℝ :=
  ((β t - β (t + 1)) / (1 - β (t + 1))) * ((η t / v t ω j) * g t ω j)

private def adamTermB {Ω ι : Type*} (β η : ℕ → ℝ) (v g : ℕ → Ω → EuclideanSpace ℝ ι)
    (t : ℕ) (ω : Ω) (j : ι) : ℝ :=
  if t = 1 then 0 else
    (β t * (1 / (1 - β t) - 1 / (1 - β (t + 1)))) *
      ((η t / v t ω j) * adamMomentumSeq β g (t - 1) ω j)

private def adamTermD {Ω ι : Type*} (β η : ℕ → ℝ) (v g : ℕ → Ω → EuclideanSpace ℝ ι)
    (t : ℕ) (ω : Ω) (j : ι) : ℝ :=
  if t = 1 then 0 else
    (β t / (1 - β t)) *
      ((η (t - 1) / v (t - 1) ω j - η t / v t ω j) * adamMomentumSeq β g (t - 1) ω j)

private def adamZDiff {Ω ι : Type*} (β η : ℕ → ℝ) (v g : ℕ → Ω → EuclideanSpace ℝ ι)
    (t : ℕ) (ω : Ω) (j : ι) : ℝ :=
  -(η t / v t ω j) * g t ω j + adamTermA β η v g t ω j +
    adamTermB β η v g t ω j + adamTermD β η v g t ω j

private lemma adamAuxSeq_step_eq {Ω ι : Type*} {θ g v : ℕ → Ω → EuclideanSpace ℝ ι}
    {η β : ℕ → ℝ} (hstep : ∀ t ω, θ (t + 1) ω =
      diagPrecondStep (η t) (adamMomentumSeq β g t ω) (v t ω) (θ t ω))
    (h1sub : ∀ t, 1 ≤ t → 0 < 1 - β t) (ω : Ω) :
    adamAuxSeq β θ 1 ω = θ 0 ω ∧ ∀ t, 1 ≤ t → ∀ j,
      adamAuxSeq β θ (t + 1) ω j - adamAuxSeq β θ t ω j = adamZDiff β η v g t ω j := by
  have h10 : ∀ j, θ 1 ω j = θ 0 ω j := fun j ↦ by
    simpa only [diagPrecondStep_apply, adamMomentumSeq_zero, PiLp.zero_apply, mul_zero, zero_div,
      sub_zero] using congrArg (fun x : EuclideanSpace ℝ ι ↦ x j) (hstep 0 ω)
  refine ⟨by ext j; simp [adamAuxSeq, h10 j], fun t ht j ↦ ?_⟩
  rcases eq_or_ne t 1 with rfl | ht1
  · have h20 : θ 2 ω j - θ 0 ω j = -(η 1 / v 1 ω j) * ((1 - β 1) * g 1 ω j) := by
      have hs := congrArg (fun x : EuclideanSpace ℝ ι ↦ x j) (hstep 1 ω)
      rw [diagPrecondStep_apply, adamMomentumSeq_succ_apply, adamMomentumSeq_zero_apply,
        mul_zero, zero_add, h10 j] at hs
      linarith [show η 1 * ((1 - β 1) * g 1 ω j) / v 1 ω j =
        (η 1 / v 1 ω j) * ((1 - β 1) * g 1 ω j) by ring]
    have h12 := (h1sub 2 (by omega)).ne'
    simp only [adamAuxSeq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      h10 j, sub_self, mul_zero, add_zero, adamZDiff, adamTermA, adamTermB, adamTermD, ↓reduceIte]
    rw [show (θ 2 ω j + β 2 / (1 - β 2) * (θ 2 ω j - θ 0 ω j)) - θ 0 ω j =
      (1 + β 2 / (1 - β 2)) * (θ 2 ω j - θ 0 ω j) by ring, h20]
    field_simp; ring
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have hst : θ (s + 2) ω j - θ (s + 1) ω j = -(η (s + 1) / v (s + 1) ω j) *
        (β (s + 1) * adamMomentumSeq β g s ω j + (1 - β (s + 1)) * g (s + 1) ω j) := by
      have hs' := congrArg (fun x : EuclideanSpace ℝ ι ↦ x j) (hstep (s + 1) ω)
      rw [diagPrecondStep_apply, adamMomentumSeq_succ_apply] at hs'; rw [hs']; ring
    have hsp : θ (s + 1) ω j - θ s ω j = -(η s / v s ω j) * adamMomentumSeq β g s ω j := by
      have hs' := congrArg (fun x : EuclideanSpace ℝ ι ↦ x j) (hstep s ω)
      rw [diagPrecondStep_apply] at hs'; rw [hs']; ring
    have h1t := (h1sub (s + 1) ht).ne'; have h1n := (h1sub (s + 2) (by omega)).ne'
    simp only [adamAuxSeq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      adamZDiff, adamTermA, adamTermB, adamTermD, ht1, ↓reduceIte, show s + 1 - 1 = s by omega]
    rw [show (θ (s + 2) ω j + β (s + 2) / (1 - β (s + 2)) * (θ (s + 2) ω j - θ (s + 1) ω j)) -
        (θ (s + 1) ω j + β (s + 1) / (1 - β (s + 1)) * (θ (s + 1) ω j - θ s ω j)) =
        1 / (1 - β (s + 2)) * (θ (s + 2) ω j - θ (s + 1) ω j) -
          β (s + 1) / (1 - β (s + 1)) * (θ (s + 1) ω j - θ s ω j) by field_simp; ring, hst, hsp]
    field_simp; ring

private lemma adamAuxSeq_quad_bounds {Ω ι : Type*} [Fintype ι]
    {θ g v : ℕ → Ω → EuclideanSpace ℝ ι} {η β : ℕ → ℝ} {β_max c_min G : ℝ}
    (hstep : ∀ t ω, θ (t + 1) ω =
      diagPrecondStep (η t) (adamMomentumSeq β g t ω) (v t ω) (θ t ω))
    (hβ0 : ∀ t, 1 ≤ t → 0 ≤ β t) (hβ_anti : ∀ t, 1 ≤ t → β (t + 1) ≤ β t)
    (hβ_le : ∀ t, 1 ≤ t → β t ≤ β_max) (hβ_lt : β_max < 1)
    (hc_min : 0 < c_min) (hG : 0 ≤ G) (hη_pos : ∀ t, 1 ≤ t → 0 < η t)
    (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j)
    (hmono : ∀ t, 2 ≤ t → ∀ ω j, v (t - 1) ω j / η (t - 1) ≤ v t ω j / η t)
    (hg_bd : ∀ t, 1 ≤ t → ∀ ω, ‖g t ω‖ ≤ G) (T : ℕ) (ω : Ω) :
    (∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (adamAuxSeq β θ t ω j - θ t ω j) ^ 2 ≤
      (β_max ^ 2 / (1 - β_max) ^ 3) *
        ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2) ∧
    (∑ t ∈ Finset.Icc 1 T, ∑ j : ι, adamZDiff β η v g t ω j ^ 2 ≤
      (3 + 3 * β_max ^ 2 / (1 - β_max) ^ 3) *
        ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 +
      (3 * β_max ^ 2 * G ^ 2 / (1 - β_max) ^ 2) *
        ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2) := by
  have h1β : 0 < 1 - β_max := sub_pos.mpr hβ_lt
  have hβ_nn : 0 ≤ β_max := (hβ0 1 le_rfl).trans (hβ_le 1 le_rfl)
  have h1sub : ∀ t, 1 ≤ t → 0 < 1 - β t := fun t ht ↦ sub_pos.mpr ((hβ_le t ht).trans_lt hβ_lt)
  obtain ⟨hα_nn, hα_anti⟩ := inv_div_anti_of_div_mono hc_min hη_pos
    (fun t ht j ↦ hv_lo t ht ω j) (fun t ht j ↦ hmono t ht ω j)
  have hm_norm : ∀ t, ‖adamMomentumSeq β g t ω‖ ≤ G := fun t ↦ norm_adamMomentumSeq_le β g t ω hG
    (fun s hs1 _ ↦ ⟨hβ0 s hs1, (hβ_le s hs1).trans hβ_lt.le⟩) (fun s hs1 _ ↦ hg_bd s hs1 ω)
  have hαeq : ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, ((η t / v t ω j) * g t ω j) ^ 2 =
      ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hmom_sh : ∑ t ∈ Finset.Icc 2 T, ∑ j : ι,
        ((η (t - 1) / v (t - 1) ω j) * adamMomentumSeq β g (t - 1) ω j) ^ 2 ≤
      (1 / (1 - β_max)) * ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 := by
    rw [← hαeq, Finset.sum_comm, Finset.sum_comm (s := Finset.Icc 1 T), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hinj : ∑ t ∈ Finset.Icc 2 T,
          ((η (t - 1) / v (t - 1) ω j) * adamMomentumSeq β g (t - 1) ω j) ^ 2 =
        ∑ s ∈ Finset.Icc 1 (T - 1), ((η s / v s ω j) * adamMomentumSeq β g s ω j) ^ 2 :=
      Finset.sum_bij (fun t _ ↦ t - 1) (fun _ ht ↦ by simp only [Finset.mem_Icc] at ht ⊢; omega)
        (fun _ h₁ _ h₂ h ↦ by simp only [Finset.mem_Icc] at h₁ h₂; omega)
        (fun s hs ↦ ⟨s + 1, by simp only [Finset.mem_Icc] at hs ⊢; omega, by omega⟩) (fun _ _ ↦ rfl)
    rw [hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_right (Nat.sub_le T 1)) (fun _ _ _ ↦ sq_nonneg _)).trans
      (sum_sq_adamMomentumSeq_coord_le β g (fun t ↦ η t / v t ω j)
        (fun s ↦ hβ0 (s + 1) (by omega)) (fun s ↦ hβ_le (s + 1) (by omega)) hβ_lt
        (fun t ht ↦ hα_nn t ht j) (fun t ht ↦ hα_anti t ht j) T ω j)
  have hz_th_sq : ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (adamAuxSeq β θ t ω j - θ t ω j) ^ 2 ≤
      (β_max ^ 2 / (1 - β_max) ^ 3) *
        ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 := by
    have hz1 := (adamAuxSeq_step_eq hstep h1sub ω).1
    have h10 : ∀ j, θ 1 ω j = θ 0 ω j := fun j ↦ by
      simpa only [diagPrecondStep_apply, adamMomentumSeq_zero, PiLp.zero_apply, mul_zero, zero_div,
        sub_zero] using congrArg (fun x : EuclideanSpace ℝ ι ↦ x j) (hstep 0 ω)
    have h1 := sum_Icc_one_ite_double_le (fun t j ↦ (adamAuxSeq β θ t ω j - θ t ω j) ^ 2)
      (fun t j ↦ ((η (t - 1) / v (t - 1) ω j) * adamMomentumSeq β g (t - 1) ω j) ^ 2)
      (C := (β_max / (1 - β_max)) ^ 2) T fun t ht j ↦ by
        simp only [Finset.mem_Icc] at ht; rcases eq_or_ne t 1 with rfl | ht1
        · simp [hz1, h10 j]
        · simp only [ht1, ↓reduceIte]; obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
          have hs' := congrArg (fun x : EuclideanSpace ℝ ι ↦ x j) (hstep s ω)
          rw [diagPrecondStep_apply] at hs'
          have hd : adamAuxSeq β θ (s + 1) ω j - θ (s + 1) ω j =
              (β (s + 1) / (1 - β (s + 1))) * (-(η s / v s ω j) * adamMomentumSeq β g s ω j) := by
            simp only [adamAuxSeq, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
              add_sub_cancel_left]; rw [hs']; ring
          rw [hd, show s + 1 - 1 = s by omega, mul_pow,
            show (-(η s / v s ω j) * adamMomentumSeq β g s ω j) ^ 2 =
              ((η s / v s ω j) * adamMomentumSeq β g s ω j) ^ 2 by ring]
          have hrat := div_le_div₀ hβ_nn (hβ_le (s + 1) ht.1) h1β
            (sub_le_sub_left (hβ_le (s + 1) ht.1) 1)
          have hsq_lo : -(β_max / (1 - β_max)) ≤ β (s + 1) / (1 - β (s + 1)) := by
            linarith [div_nonneg (hβ0 (s + 1) ht.1) (h1sub (s + 1) ht.1).le,
              div_nonneg hβ_nn h1β.le]
          exact mul_le_mul_of_nonneg_right (sq_le_sq' hsq_lo hrat) (sq_nonneg _)
    calc ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (adamAuxSeq β θ t ω j - θ t ω j) ^ 2
        ≤ (β_max / (1 - β_max)) ^ 2 * ∑ t ∈ Finset.Icc 2 T, ∑ j : ι,
            ((η (t - 1) / v (t - 1) ω j) * adamMomentumSeq β g (t - 1) ω j) ^ 2 := h1
      _ ≤ (β_max / (1 - β_max)) ^ 2 * ((1 / (1 - β_max)) *
            ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2) :=
          mul_le_mul_of_nonneg_left hmom_sh (sq_nonneg _)
      _ = (β_max ^ 2 / (1 - β_max) ^ 3) *
            ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 := by
          field_simp [h1β.ne']
  have hB_sq : ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, adamTermB β η v g t ω j ^ 2 ≤
      (β_max ^ 2 / (1 - β_max) ^ 3) *
        ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 := by
    have h1 := sum_Icc_one_ite_double_le (fun t j ↦ adamTermB β η v g t ω j ^ 2)
      (fun t j ↦ ((η (t - 1) / v (t - 1) ω j) * adamMomentumSeq β g (t - 1) ω j) ^ 2)
      (C := (β_max / (1 - β_max)) ^ 2) T fun t ht j ↦ by
        simp only [Finset.mem_Icc] at ht; rcases eq_or_ne t 1 with rfl | ht1
        · simp [adamTermB]
        · simp only [adamTermB, ht1, ↓reduceIte, mul_pow]
          have hdn : 0 ≤ 1 / (1 - β t) - 1 / (1 - β (t + 1)) :=
            sub_nonneg.mpr (one_div_le_one_div_of_le (h1sub t ht.1)
              (sub_le_sub_left (hβ_anti t ht.1) 1))
          have hdl : 1 / (1 - β t) - 1 / (1 - β (t + 1)) ≤ 1 / (1 - β_max) := by
            linarith [one_div_le_one_div_of_le h1β (sub_le_sub_left (hβ_le t ht.1) 1),
              one_div_nonneg.mpr (h1sub (t + 1) (by omega)).le]
          have hcl : β t * (1 / (1 - β t) - 1 / (1 - β (t + 1))) ≤ β_max / (1 - β_max) :=
            (mul_le_mul (hβ_le t ht.1) hdl hdn hβ_nn).trans_eq (by ring)
          have hαp : η t / v t ω j ≤ η (t - 1) / v (t - 1) ω j :=
            (show t - 1 + 1 = t by omega) ▸ hα_anti (t - 1) (by omega) j
          have hαsq : (η t / v t ω j) ^ 2 ≤ (η (t - 1) / v (t - 1) ω j) ^ 2 :=
            sq_le_sq' (by linarith [hα_nn t ht.1 j]) hαp
          have hsq_lo : -(β_max / (1 - β_max)) ≤
              β t * (1 / (1 - β t) - 1 / (1 - β (t + 1))) := by
            linarith [mul_nonneg (hβ0 t ht.1) hdn, div_nonneg hβ_nn h1β.le]
          have hsq_coeff : (β t * (1 / (1 - β t) - 1 / (1 - β (t + 1)))) ^ 2 ≤
              (β_max / (1 - β_max)) ^ 2 := sq_le_sq' hsq_lo hcl
          rw [mul_pow] at hsq_coeff
          have hfin := mul_le_mul hsq_coeff
            (mul_le_mul_of_nonneg_right hαsq (sq_nonneg (adamMomentumSeq β g (t - 1) ω j)))
            (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
          simpa only [← mul_pow] using hfin
    calc ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, adamTermB β η v g t ω j ^ 2
        ≤ (β_max / (1 - β_max)) ^ 2 * ∑ t ∈ Finset.Icc 2 T, ∑ j : ι,
            ((η (t - 1) / v (t - 1) ω j) * adamMomentumSeq β g (t - 1) ω j) ^ 2 := h1
      _ ≤ (β_max / (1 - β_max)) ^ 2 * ((1 / (1 - β_max)) *
            ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2) :=
          mul_le_mul_of_nonneg_left hmom_sh (sq_nonneg _)
      _ = (β_max ^ 2 / (1 - β_max) ^ 3) *
            ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 := by
          field_simp [h1β.ne']
  have hD_sq : ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, adamTermD β η v g t ω j ^ 2 ≤
      (β_max ^ 2 * G ^ 2 / (1 - β_max) ^ 2) *
        ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2 := by
    have h1 := sum_Icc_one_ite_double_le (fun t j ↦ adamTermD β η v g t ω j ^ 2)
      (fun t j ↦ (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2)
      (C := (β_max * G / (1 - β_max)) ^ 2) T fun t ht j ↦ by
        simp only [Finset.mem_Icc] at ht; rcases eq_or_ne t 1 with rfl | ht1
        · simp [adamTermD]
        · simp only [adamTermD, ht1, ↓reduceIte, mul_pow]
          have hrat := div_le_div₀ hβ_nn (hβ_le t ht.1) h1β (sub_le_sub_left (hβ_le t ht.1) 1)
          have hmj := abs_coord_le_of_norm_le (hm_norm (t - 1)) j
          have hmsq : adamMomentumSeq β g (t - 1) ω j ^ 2 ≤ G ^ 2 :=
            sq_le_sq' (by linarith [neg_le_of_abs_le hmj]) (le_trans (le_abs_self _) hmj)
          have hsq_lo : -(β_max / (1 - β_max)) ≤ β t / (1 - β t) := by
            linarith [div_nonneg (hβ0 t ht.1) (h1sub t ht.1).le, div_nonneg hβ_nn h1β.le]
          have hpr := mul_le_mul (sq_le_sq' hsq_lo hrat)
            (mul_le_mul_of_nonneg_left hmsq (sq_nonneg (η t / v t ω j - η (t - 1) / v (t - 1) ω j)))
            (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
          rw [show (η (t - 1) / v (t - 1) ω j - η t / v t ω j) ^ 2 =
            (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2 by ring]
          linarith [show (β_max * G / (1 - β_max)) ^ 2 *
              (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2 =
            (β_max / (1 - β_max)) ^ 2 *
              ((η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2 * G ^ 2) by ring]
    rwa [show (β_max * G / (1 - β_max)) ^ 2 = β_max ^ 2 * G ^ 2 / (1 - β_max) ^ 2 by
      field_simp [h1β.ne']] at h1
  refine ⟨hz_th_sq, ?_⟩
  have hpt : ∀ t ∈ Finset.Icc 1 T, ∑ j : ι, adamZDiff β η v g t ω j ^ 2 ≤
      3 * ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 + 3 * ∑ j : ι, adamTermB β η v g t ω j ^ 2 +
        3 * ∑ j : ι, adamTermD β η v g t ω j ^ 2 := fun t ht ↦ by
    simp only [Finset.mem_Icc] at ht
    have h1t := h1sub t ht.1; have h1n := h1sub (t + 1) (by omega)
    have hrat : ((1 - β t) / (1 - β (t + 1))) ^ 2 ≤ 1 := by
      nlinarith [div_nonneg h1t.le h1n.le,
        (div_le_one h1n).mpr (sub_le_sub_left (hβ_anti t ht.1) 1)]
    have hc : ∀ j : ι, adamZDiff β η v g t ω j ^ 2 ≤ 3 * (η t * g t ω j / v t ω j) ^ 2 +
        3 * adamTermB β η v g t ω j ^ 2 + 3 * adamTermD β η v g t ω j ^ 2 := fun j ↦ by
      let c := -((1 - β t) / (1 - β (t + 1))) * (η t * g t ω j / v t ω j)
      have hr : adamZDiff β η v g t ω j = c + adamTermB β η v g t ω j + adamTermD β η v g t ω j :=
        by simp only [adamZDiff, adamTermA, c]; field_simp [h1n.ne']; ring
      rw [hr]
      have h3 : (c + adamTermB β η v g t ω j + adamTermD β η v g t ω j) ^ 2 ≤
          3 * c ^ 2 + 3 * adamTermB β η v g t ω j ^ 2 + 3 * adamTermD β η v g t ω j ^ 2 := by
        nlinarith [sq_nonneg (c - adamTermB β η v g t ω j),
          sq_nonneg (adamTermB β η v g t ω j - adamTermD β η v g t ω j),
          sq_nonneg (adamTermD β η v g t ω j - c)]
      have hf : c ^ 2 ≤ (η t * g t ω j / v t ω j) ^ 2 := by
        rw [show c ^ 2 = ((1 - β t) / (1 - β (t + 1))) ^ 2 * (η t * g t ω j / v t ω j) ^ 2 by
          simp only [c]; ring]
        nlinarith [sq_nonneg (η t * g t ω j / v t ω j)]
      linarith
    simpa only [Finset.sum_add_distrib, Finset.mul_sum] using Finset.sum_le_sum fun j _ ↦ hc j
  have h1 := Finset.sum_le_sum hpt; simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
  calc ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, adamZDiff β η v g t ω j ^ 2
      ≤ 3 * ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 +
          3 * ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, adamTermB β η v g t ω j ^ 2 +
          3 * ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, adamTermD β η v g t ω j ^ 2 := h1
    _ ≤ 3 * ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 +
          3 * ((β_max ^ 2 / (1 - β_max) ^ 3) *
            ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2) +
          3 * ((β_max ^ 2 * G ^ 2 / (1 - β_max) ^ 2) *
            ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2) := by
        gcongr
    _ = (3 + 3 * β_max ^ 2 / (1 - β_max) ^ 3) *
          ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 +
        (3 * β_max ^ 2 * G ^ 2 / (1 - β_max) ^ 2) *
          ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2 := by
        ring

private lemma pathwise_chenLiuSunHong_bound {Ω ι : Type*} [Fintype ι]
    {J : EuclideanSpace ℝ ι → ℝ} {gradJ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L J_min : ℝ} (hsmooth : HasLipschitzGrad L J gradJ) (hJ_lower : ∀ x, J_min ≤ J x)
    {θ g v : ℕ → Ω → EuclideanSpace ℝ ι} {η β : ℕ → ℝ} {β_max c_min G : ℝ}
    (hstep : ∀ t ω, θ (t + 1) ω =
      diagPrecondStep (η t) (adamMomentumSeq β g t ω) (v t ω) (θ t ω))
    (hβ0 : ∀ t, 1 ≤ t → 0 ≤ β t) (hβ_anti : ∀ t, 1 ≤ t → β (t + 1) ≤ β t)
    (hβ_le : ∀ t, 1 ≤ t → β t ≤ β_max) (hβ_lt : β_max < 1)
    (hc_min : 0 < c_min) (hG : 0 ≤ G) (hη_pos : ∀ t, 1 ≤ t → 0 < η t)
    (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j)
    (hmono : ∀ t, 2 ≤ t → ∀ ω j, v (t - 1) ω j / η (t - 1) ≤ v t ω j / η t)
    (hg_bd : ∀ t, 1 ≤ t → ∀ ω, ‖g t ω‖ ≤ G)
    (hgrad_bd : ∀ t, 1 ≤ t → ∀ ω, ‖gradJ (θ t ω)‖ ≤ G) (T : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.Icc 1 T, η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j ≤
      (J (θ 0 ω) - J_min) +
        (∑ t ∈ Finset.Icc 1 T,
          -η t * ∑ j : ι, gradJ (θ t ω) j * (g t ω j - gradJ (θ t ω) j) / v t ω j) +
        adamDiagC₁ L β_max * ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 +
        adamDiagPredC₂ β_max G *
          ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| +
        adamDiagC₃ L β_max G *
          ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2 +
        (2 * β_max / (1 - β_max)) * G ^ 2 * (η 1 / c_min) := by
  have h1β : 0 < 1 - β_max := sub_pos.mpr hβ_lt
  have hβ_nn : 0 ≤ β_max := (hβ0 1 le_rfl).trans (hβ_le 1 le_rfl)
  have h1sub : ∀ t, 1 ≤ t → 0 < 1 - β t := fun t ht ↦ sub_pos.mpr ((hβ_le t ht).trans_lt hβ_lt)
  obtain ⟨hz1, hz_diff⟩ := adamAuxSeq_step_eq hstep h1sub ω
  obtain ⟨hz_th_sq, hz_all⟩ := adamAuxSeq_quad_bounds hstep hβ0 hβ_anti hβ_le hβ_lt hc_min hG
    hη_pos hv_lo hmono hg_bd T ω
  obtain ⟨hα_nn, hα_anti⟩ := inv_div_anti_of_div_mono hc_min hη_pos
    (fun t ht j ↦ hv_lo t ht ω j) (fun t ht j ↦ hmono t ht ω j)
  have hα_le_one : ∀ t, 1 ≤ t → ∀ j, η t / v t ω j ≤ η 1 / c_min := fun t ht j ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    have hle : η (1 + k) / v (1 + k) ω j ≤ η 1 / v 1 ω j := by
      induction k with
      | zero => simp
      | succ k ih => exact (hα_anti (1 + k) (by omega) j).trans (ih (by omega))
    exact hle.trans (div_le_div_of_nonneg_left (hη_pos 1 le_rfl).le hc_min (hv_lo 1 le_rfl ω j))
  have hm_norm : ∀ t, ‖adamMomentumSeq β g t ω‖ ≤ G := fun t ↦ norm_adamMomentumSeq_le β g t ω hG
    (fun s hs1 _ ↦ ⟨hβ0 s hs1, (hβ_le s hs1).trans hβ_lt.le⟩) (fun s hs1 _ ↦ hg_bd s hs1 ω)
  have hgrad_err : ∑ t ∈ Finset.Icc 1 T, ∑ j : ι,
        (gradJ (adamAuxSeq β θ t ω) j - gradJ (θ t ω) j) * adamZDiff β η v g t ω j ≤
      (L / 2) * ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (adamAuxSeq β θ t ω j - θ t ω j) ^ 2 +
        (L / 2) * ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, adamZDiff β η v g t ω j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    let dz : EuclideanSpace ℝ ι := WithLp.toLp 2 (adamZDiff β η v g t ω)
    have hin : ⟪gradJ (adamAuxSeq β θ t ω) - gradJ (θ t ω), dz⟫ =
        ∑ j : ι, (gradJ (adamAuxSeq β θ t ω) j - gradJ (θ t ω) j) * adamZDiff β η v g t ω j := by
      rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [dz, mul_comm]
    have hlip := mul_le_mul_of_nonneg_right (hsmooth.lipschitz (adamAuxSeq β θ t ω) (θ t ω))
      (norm_nonneg dz)
    have hn1 : ‖adamAuxSeq β θ t ω - θ t ω‖ ^ 2 = ∑ j : ι, (adamAuxSeq β θ t ω j - θ t ω j) ^ 2 :=
      by simp [EuclideanSpace.real_norm_sq_eq]
    have hn2 : ‖dz‖ ^ 2 = ∑ j : ι, adamZDiff β η v g t ω j ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, dz]
    nlinarith [hin ▸ real_inner_le_norm (gradJ (adamAuxSeq β θ t ω) - gradJ (θ t ω)) dz,
      sq_nonneg (‖adamAuxSeq β θ t ω - θ t ω‖ - ‖dz‖), hsmooth.nonneg]
  have htermA_sum : ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, gradJ (θ t ω) j * adamTermA β η v g t ω j ≤
      (β_max / (1 - β_max)) * G ^ 2 * (η 1 / c_min) := by
    have hpt : ∀ t ∈ Finset.Icc 1 T, ∑ j : ι, gradJ (θ t ω) j * adamTermA β η v g t ω j ≤
        (β t - β (t + 1)) * (G ^ 2 * (η 1 / c_min) / (1 - β_max)) := fun t ht ↦ by
      simp only [Finset.mem_Icc] at ht
      have hdn : 0 ≤ β t - β (t + 1) := sub_nonneg.mpr (hβ_anti t ht.1)
      have hin := sum_inner_diag_le (gradJ (θ t ω)) (g t ω) (fun j ↦ η t / v t ω j) hG
        (div_nonneg (hη_pos 1 le_rfl).le hc_min.le) (fun j ↦ ⟨hα_nn t ht.1 j, hα_le_one t ht.1 j⟩)
        (hgrad_bd t ht.1 ω) (hg_bd t ht.1 ω)
      have hse : ∑ j : ι, gradJ (θ t ω) j * adamTermA β η v g t ω j =
          ((β t - β (t + 1)) / (1 - β (t + 1))) *
            ∑ j : ι, gradJ (θ t ω) j * ((η t / v t ω j) * g t ω j) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [adamTermA]; ring
      rw [hse]
      have hfr : (β t - β (t + 1)) / (1 - β (t + 1)) ≤ (β t - β (t + 1)) / (1 - β_max) :=
        div_le_div_of_nonneg_left hdn h1β (sub_le_sub_left (hβ_le (t + 1) (by omega)) 1)
      have h1 := mul_le_mul_of_nonneg_left hin (div_nonneg hdn (h1sub (t + 1) (by omega)).le)
      have h2 := mul_le_mul_of_nonneg_right hfr
        (mul_nonneg (sq_nonneg G) (div_nonneg (hη_pos 1 le_rfl).le hc_min.le))
      linarith [show (β t - β (t + 1)) / (1 - β_max) * (G ^ 2 * (η 1 / c_min)) =
        (β t - β (t + 1)) * (G ^ 2 * (η 1 / c_min) / (1 - β_max)) by ring]
    have htelβ : ∑ t ∈ Finset.Icc 1 T, (β t - β (t + 1)) ≤ β_max := by
      cases T with
      | zero => simp [hβ_nn]
      | succ n =>
        rw [show n + 1 = 1 + n by omega, sum_Icc_tel_sub β 1 n]
        linarith [hβ_le 1 le_rfl, hβ0 (1 + n + 1) (by omega)]
    have hmul := ((Finset.sum_le_sum hpt).trans_eq (Finset.sum_mul _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right htelβ
        (div_nonneg (mul_nonneg (sq_nonneg G) (div_nonneg (hη_pos 1 le_rfl).le hc_min.le)) h1β.le))
    linarith [show β_max * (G ^ 2 * (η 1 / c_min) / (1 - β_max)) =
      (β_max / (1 - β_max)) * G ^ 2 * (η 1 / c_min) by ring]
  have htermB_sum : ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, gradJ (θ t ω) j * adamTermB β η v g t ω j ≤
      (β_max / (1 - β_max)) * G ^ 2 * (η 1 / c_min) := by
    have hpt : ∀ t ∈ Finset.Icc 1 T, ∑ j : ι, gradJ (θ t ω) j * adamTermB β η v g t ω j ≤
        (G ^ 2 * (η 1 / c_min)) *
          (if t = 1 then (0 : ℝ) else 1 / (1 - β t) - 1 / (1 - β (t + 1))) := by
      intro t ht; simp only [Finset.mem_Icc] at ht; rcases eq_or_ne t 1 with rfl | ht1
      · simp [adamTermB]
      · simp only [ht1, ↓reduceIte]
        have hdn : 0 ≤ 1 / (1 - β t) - 1 / (1 - β (t + 1)) :=
          sub_nonneg.mpr (one_div_le_one_div_of_le (h1sub t ht.1)
            (sub_le_sub_left (hβ_anti t ht.1) 1))
        have hin := sum_inner_diag_le (gradJ (θ t ω)) (adamMomentumSeq β g (t - 1) ω)
          (fun j ↦ η t / v t ω j) hG (div_nonneg (hη_pos 1 le_rfl).le hc_min.le)
          (fun j ↦ ⟨hα_nn t ht.1 j, hα_le_one t ht.1 j⟩) (hgrad_bd t ht.1 ω) (hm_norm (t - 1))
        have hse : ∑ j : ι, gradJ (θ t ω) j * adamTermB β η v g t ω j =
            (β t * (1 / (1 - β t) - 1 / (1 - β (t + 1)))) *
              ∑ j : ι, gradJ (θ t ω) j * ((η t / v t ω j) * adamMomentumSeq β g (t - 1) ω j) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [adamTermB, ht1, ↓reduceIte]; ring
        rw [hse]
        have h1 := mul_le_mul_of_nonneg_left hin (mul_nonneg (hβ0 t ht.1) hdn)
        have h2 := mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_left hdn ((hβ_le t ht.1).trans hβ_lt.le))
          (mul_nonneg (sq_nonneg G) (div_nonneg (hη_pos 1 le_rfl).le hc_min.le))
        linarith
    have hsum := Finset.sum_le_sum hpt; rw [← Finset.mul_sum, sum_Icc_one_ite_eq_Icc_two] at hsum
    have htel2 : ∑ t ∈ Finset.Icc 2 T, (1 / (1 - β t) - 1 / (1 - β (t + 1))) ≤
        β_max / (1 - β_max) := by
      rcases lt_or_ge T 2 with hT2 | hT2
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg hβ_nn h1β.le
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hT2
        rw [sum_Icc_tel_sub (fun t ↦ 1 / (1 - β t)) 2 n]
        have h1l : 1 ≤ 1 / (1 - β (2 + n + 1)) :=
          (one_le_div (h1sub _ (by omega))).mpr (by linarith [hβ0 (2 + n + 1) (by omega)])
        have h2l := one_div_le_one_div_of_le h1β (sub_le_sub_left (hβ_le 2 (by omega)) 1)
        linarith [show 1 / (1 - β_max) - 1 = β_max / (1 - β_max) by field_simp [h1β.ne']; ring]
    have hmul := hsum.trans (mul_le_mul_of_nonneg_left htel2
      (mul_nonneg (sq_nonneg G) (div_nonneg (hη_pos 1 le_rfl).le hc_min.le)))
    linarith [show G ^ 2 * (η 1 / c_min) * (β_max / (1 - β_max)) =
      (β_max / (1 - β_max)) * G ^ 2 * (η 1 / c_min) by ring]
  have htermD_sum : ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, gradJ (θ t ω) j * adamTermD β η v g t ω j ≤
      adamDiagPredC₂ β_max G *
        ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| := by
    refine sum_Icc_one_ite_double_le (fun t j ↦ gradJ (θ t ω) j * adamTermD β η v g t ω j)
      (fun t j ↦ |η t / v t ω j - η (t - 1) / v (t - 1) ω j|) T fun t ht j ↦ ?_
    simp only [Finset.mem_Icc] at ht; rcases eq_or_ne t 1 with rfl | ht1
    · simp [adamTermD]
    · simp only [adamTermD, ht1, ↓reduceIte]
      have h1 := le_abs_self (gradJ (θ t ω) j * ((β t / (1 - β t)) *
        ((η (t - 1) / v (t - 1) ω j - η t / v t ω j) * adamMomentumSeq β g (t - 1) ω j)))
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (hβ0 t ht.1) (h1sub t ht.1).le),
        abs_sub_comm] at h1
      have hrat := div_le_div₀ hβ_nn (hβ_le t ht.1) h1β (sub_le_sub_left (hβ_le t ht.1) 1)
      have hp1 := mul_le_mul (abs_coord_le_of_norm_le (hgrad_bd t ht.1 ω) j)
        (abs_coord_le_of_norm_le (hm_norm (t - 1)) j) (abs_nonneg _) hG
      have hp2 := mul_le_mul hrat (by linarith : |gradJ (θ t ω) j| *
        |adamMomentumSeq β g (t - 1) ω j| ≤ G ^ 2) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (div_nonneg hβ_nn h1β.le)
      have hp3 := mul_le_mul_of_nonneg_right hp2
        (abs_nonneg (η t / v t ω j - η (t - 1) / v (t - 1) ω j))
      exact (h1.trans_eq (by ring)).trans (hp3.trans_eq (by rw [adamDiagPredC₂_def]; ring))
  have hquad_step : ∀ t ∈ Finset.Icc 1 T, J (adamAuxSeq β θ (t + 1) ω) - J (adamAuxSeq β θ t ω) ≤
      (-η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j) +
      (-η t * ∑ j : ι, gradJ (θ t ω) j * (g t ω j - gradJ (θ t ω) j) / v t ω j) +
      (∑ j : ι, gradJ (θ t ω) j * adamTermA β η v g t ω j) +
      (∑ j : ι, gradJ (θ t ω) j * adamTermB β η v g t ω j) +
      (∑ j : ι, gradJ (θ t ω) j * adamTermD β η v g t ω j) +
      (∑ j : ι, (gradJ (adamAuxSeq β θ t ω) j - gradJ (θ t ω) j) * adamZDiff β η v g t ω j) +
      (L / 2) * ∑ j : ι, adamZDiff β η v g t ω j ^ 2 := fun t ht ↦ by
    simp only [Finset.mem_Icc] at ht
    have hub := hsmooth.apply_le_add_inner_add_div_norm_sq (adamAuxSeq β θ t ω)
      (adamAuxSeq β θ (t + 1) ω)
    have hd : adamAuxSeq β θ (t + 1) ω - adamAuxSeq β θ t ω =
        WithLp.toLp 2 (adamZDiff β η v g t ω) := by ext j; simp [hz_diff t ht.1 j]
    have hin : ⟪gradJ (adamAuxSeq β θ t ω), adamAuxSeq β θ (t + 1) ω - adamAuxSeq β θ t ω⟫ =
        ∑ j : ι, gradJ (adamAuxSeq β θ t ω) j * adamZDiff β η v g t ω j := by
      rw [hd, PiLp.inner_apply]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
    have hnsq : ‖adamAuxSeq β θ (t + 1) ω - adamAuxSeq β θ t ω‖ ^ 2 =
        ∑ j : ι, adamZDiff β η v g t ω j ^ 2 := by rw [hd]; simp [EuclideanSpace.real_norm_sq_eq]
    rw [hin, hnsq] at hub
    have hsp : ∑ j : ι, gradJ (adamAuxSeq β θ t ω) j * adamZDiff β η v g t ω j =
        (-η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j) +
        (-η t * ∑ j : ι, gradJ (θ t ω) j * (g t ω j - gradJ (θ t ω) j) / v t ω j) +
        (∑ j : ι, gradJ (θ t ω) j * adamTermA β η v g t ω j) +
        (∑ j : ι, gradJ (θ t ω) j * adamTermB β η v g t ω j) +
        (∑ j : ι, gradJ (θ t ω) j * adamTermD β η v g t ω j) +
        (∑ j : ι, (gradJ (adamAuxSeq β θ t ω) j - gradJ (θ t ω) j) * adamZDiff β η v g t ω j) := by
      rw [Finset.mul_sum, Finset.mul_sum]; simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [adamZDiff]; ring
    linarith
  have hsum_J : J_min - J (θ 0 ω) ≤
      ∑ t ∈ Finset.Icc 1 T, (J (adamAuxSeq β θ (t + 1) ω) - J (adamAuxSeq β θ t ω)) := by
    have htel : J (adamAuxSeq β θ (T + 1) ω) - J (adamAuxSeq β θ 1 ω) =
        ∑ t ∈ Finset.Icc 1 T, (J (adamAuxSeq β θ (t + 1) ω) - J (adamAuxSeq β θ t ω)) := by
      cases T with
      | zero => simp
      | succ n =>
        rw [show n + 1 = 1 + n by omega, ← neg_inj, ← Finset.sum_neg_distrib]
        have h := sum_Icc_tel_sub (fun t ↦ J (adamAuxSeq β θ t ω)) 1 n
        simp only [neg_sub] at *; rw [← h]
    rw [← htel, hz1]; linarith [hJ_lower (adamAuxSeq β θ (T + 1) ω)]
  have hsum_quad := Finset.sum_le_sum hquad_step
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_quad
  have hcomb_eq : (L / 2) * ((β_max ^ 2 / (1 - β_max) ^ 3) *
        ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2) +
      L * ((3 + 3 * β_max ^ 2 / (1 - β_max) ^ 3) *
          ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 +
        (3 * β_max ^ 2 * G ^ 2 / (1 - β_max) ^ 2) *
          ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2) =
      adamDiagC₁ L β_max * ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 +
        adamDiagC₃ L β_max G *
          ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2 := by
    rw [adamDiagC₁_def, adamDiagC₃_def]; field_simp [h1β.ne']; ring
  have hneg : (∑ t ∈ Finset.Icc 1 T, -η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j) =
      -(∑ t ∈ Finset.Icc 1 T, η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdiff_le : J_min - J (θ 0 ω) ≤
      -(∑ t ∈ Finset.Icc 1 T, η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j) +
      (∑ t ∈ Finset.Icc 1 T,
        -η t * ∑ j : ι, gradJ (θ t ω) j * (g t ω j - gradJ (θ t ω) j) / v t ω j) +
      adamDiagC₁ L β_max * ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 +
      adamDiagPredC₂ β_max G *
        ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| +
      adamDiagC₃ L β_max G *
        ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2 +
      (2 * β_max / (1 - β_max)) * G ^ 2 * (η 1 / c_min) := by
    calc J_min - J (θ 0 ω)
        ≤ ∑ t ∈ Finset.Icc 1 T, (J (adamAuxSeq β θ (t + 1) ω) - J (adamAuxSeq β θ t ω)) := hsum_J
      _ ≤ _ := hsum_quad
      _ ≤ -(∑ t ∈ Finset.Icc 1 T, η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j) +
            (∑ t ∈ Finset.Icc 1 T,
              -η t * ∑ j : ι, gradJ (θ t ω) j * (g t ω j - gradJ (θ t ω) j) / v t ω j) +
            (β_max / (1 - β_max)) * G ^ 2 * (η 1 / c_min) +
            (β_max / (1 - β_max)) * G ^ 2 * (η 1 / c_min) +
            adamDiagPredC₂ β_max G *
              ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| +
            ((L / 2) * ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (adamAuxSeq β θ t ω j - θ t ω j) ^ 2 +
              (L / 2) * ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, adamZDiff β η v g t ω j ^ 2) +
            (L / 2) * ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, adamZDiff β η v g t ω j ^ 2 := by
          rw [hneg]; gcongr
      _ = -(∑ t ∈ Finset.Icc 1 T, η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j) +
            (∑ t ∈ Finset.Icc 1 T,
              -η t * ∑ j : ι, gradJ (θ t ω) j * (g t ω j - gradJ (θ t ω) j) / v t ω j) +
            (L / 2) * ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (adamAuxSeq β θ t ω j - θ t ω j) ^ 2 +
            L * ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, adamZDiff β η v g t ω j ^ 2 +
            adamDiagPredC₂ β_max G *
              ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| +
            (2 * β_max / (1 - β_max)) * G ^ 2 * (η 1 / c_min) := by ring
      _ ≤ -(∑ t ∈ Finset.Icc 1 T, η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j) +
            (∑ t ∈ Finset.Icc 1 T,
              -η t * ∑ j : ι, gradJ (θ t ω) j * (g t ω j - gradJ (θ t ω) j) / v t ω j) +
            (L / 2) * ((β_max ^ 2 / (1 - β_max) ^ 3) *
              ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2) +
            L * ((3 + 3 * β_max ^ 2 / (1 - β_max) ^ 3) *
                ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 +
              (3 * β_max ^ 2 * G ^ 2 / (1 - β_max) ^ 2) *
                ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2) +
            adamDiagPredC₂ β_max G *
              ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| +
            (2 * β_max / (1 - β_max)) * G ^ 2 * (η 1 / c_min) := by
          have := hsmooth.nonneg; gcongr
      _ = _ := by linear_combination hcomb_eq
  linarith

private lemma integrable_weighted_grad_and_rhs {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype ι]
    {gradJ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hgrad_meas : Measurable gradJ)
    {θ g v : ℕ → Ω → EuclideanSpace ℝ ι} (hθ_meas : ∀ t, Measurable (θ t))
    (hg_meas : ∀ t, Measurable (g t)) (hv_meas : ∀ t, Measurable (v t))
    (η : ℕ → ℝ) {c_min G : ℝ} (hc_min : 0 < c_min) (hG : 0 ≤ G)
    (hη_pos : ∀ t, 1 ≤ t → 0 < η t) (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j)
    (hg_bd : ∀ t, 1 ≤ t → ∀ ω, ‖g t ω‖ ≤ G)
    (hgrad_bd : ∀ t, 1 ≤ t → ∀ ω, ‖gradJ (θ t ω)‖ ≤ G) (T : ℕ) :
    (∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j) μ) ∧
    (∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦
      -η t * ∑ j : ι, gradJ (θ t ω) j * (g t ω j - gradJ (θ t ω) j) / v t ω j) μ) ∧
    Integrable (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2) μ ∧
    (∀ t ∈ Finset.Icc 2 T, Integrable (fun ω ↦
      ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j|) μ) ∧
    Integrable (fun ω ↦
      ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2) μ := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_, ?_⟩
  · have ht1 := (Finset.mem_Icc.mp ht).1
    refine (integrable_finsetSum _ fun j _ ↦ integrable_of_measurable_bounded
      (((measurable_coord (hgrad_meas.comp (hθ_meas t)) j).pow_const 2).div
        (measurable_coord (hv_meas t) j)) (M := G ^ 2 / c_min) fun ω ↦ ?_).const_mul (η t)
    have hgrj := abs_coord_le_of_norm_le (hgrad_bd t ht1 ω) j
    simp only [Pi.div_apply, Function.comp_apply]
    rw [abs_div, abs_sq, abs_of_pos (hc_min.trans_le (hv_lo t ht1 ω j))]
    exact div_le_div₀ (sq_nonneg G)
      (sq_le_sq' (by linarith [neg_le_of_abs_le hgrj]) (le_trans (le_abs_self _) hgrj))
      hc_min (hv_lo t ht1 ω j)
  · have ht1 := (Finset.mem_Icc.mp ht).1
    exact (integrable_finsetSum _ fun j _ ↦ integrable_grad_mul_noise_div_coord hgrad_meas
      (hθ_meas t) (hg_meas t) (hv_meas t) hc_min hG (hv_lo t ht1) (hgrad_bd t ht1)
      (hg_bd t ht1) j).const_mul (-η t)
  · refine integrable_finsetSum _ fun t ht ↦ integrable_finsetSum _ fun j _ ↦
      integrable_of_measurable_bounded
        ((((measurable_coord (hg_meas t) j).const_mul (η t)).div
          (measurable_coord (hv_meas t) j)).pow_const 2) (M := (η t * G / c_min) ^ 2) fun ω ↦ ?_
    have ht1 := (Finset.mem_Icc.mp ht).1
    have hgj := abs_coord_le_of_norm_le (hg_bd t ht1 ω) j
    have hvpos := hc_min.trans_le (hv_lo t ht1 ω j)
    have habs : |η t * g t ω j / v t ω j| ≤ η t * G / c_min := by
      rw [abs_div, abs_mul, abs_of_pos (hη_pos t ht1), abs_of_pos hvpos]
      exact div_le_div₀ (mul_nonneg (hη_pos t ht1).le hG)
        (mul_le_mul_of_nonneg_left hgj (hη_pos t ht1).le) hc_min (hv_lo t ht1 ω j)
    dsimp only; rw [abs_sq]
    exact sq_le_sq' (by linarith [neg_le_of_abs_le habs]) (le_trans (le_abs_self _) habs)
  · have ht2 := (Finset.mem_Icc.mp ht).1
    refine integrable_finsetSum _ fun j _ ↦ integrable_of_measurable_bounded
      (continuous_abs.measurable.comp ((measurable_const.div (measurable_coord (hv_meas t) j)).sub
        (measurable_const.div (measurable_coord (hv_meas (t - 1)) j))))
      (M := η t / c_min + η (t - 1) / c_min) fun ω ↦ by
        dsimp only; rw [abs_abs]
        exact abs_inv_sub_inv_le (hη_pos t (by omega)) (hη_pos (t - 1) (by omega))
          hc_min (hv_lo t (by omega) ω j) (hv_lo (t - 1) (by omega) ω j)
  · refine integrable_finsetSum _ fun t ht ↦ integrable_finsetSum _ fun j _ ↦
      integrable_of_measurable_bounded
        (((measurable_const.div (measurable_coord (hv_meas t) j)).sub
          (measurable_const.div (measurable_coord (hv_meas (t - 1)) j))).pow_const 2)
        (M := (η t / c_min + η (t - 1) / c_min) ^ 2) fun ω ↦ ?_
    have ht2 := (Finset.mem_Icc.mp ht).1
    have habs := abs_inv_sub_inv_le (hη_pos t (by omega)) (hη_pos (t - 1) (by omega))
      hc_min (hv_lo t (by omega) ω j) (hv_lo (t - 1) (by omega) ω j)
    dsimp only; rw [abs_sq]
    exact sq_le_sq' (by linarith [neg_le_of_abs_le habs]) (le_trans (le_abs_self _) habs)

private lemma expected_pathwise_chenLiuSunHong_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : EuclideanSpace ℝ ι → ℝ} {gradJ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L J_min : ℝ} (hsmooth : HasLipschitzGrad L J gradJ) (hJ_lower : ∀ x, J_min ≤ J x)
    {θ g v : ℕ → Ω → EuclideanSpace ℝ ι} {η β : ℕ → ℝ} {β_max c_min G : ℝ}
    (hstep : ∀ t ω, θ (t + 1) ω =
      diagPrecondStep (η t) (adamMomentumSeq β g t ω) (v t ω) (θ t ω))
    (hθ₀_meas : Measurable (θ 0)) (hg_meas : ∀ t, Measurable (g t))
    (hv_meas : ∀ t, Measurable (v t)) (hJ₀_int : Integrable (fun ω ↦ J (θ 0 ω)) μ)
    (hβ0 : ∀ t, 1 ≤ t → 0 ≤ β t) (hβ_anti : ∀ t, 1 ≤ t → β (t + 1) ≤ β t)
    (hβ_le : ∀ t, 1 ≤ t → β t ≤ β_max) (hβ_lt : β_max < 1)
    (hc_min : 0 < c_min) (hG : 0 ≤ G) (hη_pos : ∀ t, 1 ≤ t → 0 < η t)
    (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j)
    (hmono : ∀ t, 2 ≤ t → ∀ ω j, v (t - 1) ω j / η (t - 1) ≤ v t ω j / η t)
    (hg_bd : ∀ t, 1 ≤ t → ∀ ω, ‖g t ω‖ ≤ G)
    (hgrad_bd : ∀ t, 1 ≤ t → ∀ ω, ‖gradJ (θ t ω)‖ ≤ G) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.Icc 1 T, η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j ∂μ ≤
      (∫ ω, (J (θ 0 ω) - J_min) ∂μ) +
        (∑ t ∈ Finset.Icc 1 T, ∫ ω,
          -η t * ∑ j : ι, gradJ (θ t ω) j * (g t ω j - gradJ (θ t ω) j) / v t ω j ∂μ) +
        adamDiagC₁ L β_max *
          ∫ ω, ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 ∂μ +
        adamDiagPredC₂ β_max G *
          ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| ∂μ +
        adamDiagC₃ L β_max G *
          ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2 ∂μ +
        (2 * β_max / (1 - β_max)) * G ^ 2 * (η 1 / c_min) := by
  have hθ_meas := measurable_theta_of_step hstep hθ₀_meas hg_meas hv_meas
  obtain ⟨hint_w, hint_n, hint_s1, hint_s2_each, hint_s3⟩ :=
    integrable_weighted_grad_and_rhs μ hsmooth.continuous_grad.measurable hθ_meas hg_meas hv_meas η
      hc_min hG hη_pos hv_lo hg_bd hgrad_bd T
  let f0 : Ω → ℝ := fun ω ↦ J (θ 0 ω) - J_min
  let f1 : Ω → ℝ := fun ω ↦ ∑ t ∈ Finset.Icc 1 T,
    -η t * ∑ j : ι, gradJ (θ t ω) j * (g t ω j - gradJ (θ t ω) j) / v t ω j
  let f2 : Ω → ℝ := fun ω ↦ adamDiagC₁ L β_max *
    ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2
  let f3 : Ω → ℝ := fun ω ↦ adamDiagPredC₂ β_max G *
    ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j|
  let f4 : Ω → ℝ := fun ω ↦ adamDiagC₃ L β_max G *
    ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2
  let f5 : Ω → ℝ := fun _ ↦ (2 * β_max / (1 - β_max)) * G ^ 2 * (η 1 / c_min)
  have hi0 : Integrable f0 μ := hJ₀_int.sub (integrable_const _)
  have hi1 : Integrable f1 μ := integrable_finsetSum _ hint_n
  have hi2 : Integrable f2 μ := hint_s1.const_mul _
  have hi3 : Integrable f3 μ := (integrable_finsetSum _ hint_s2_each).const_mul _
  have hi4 : Integrable f4 μ := hint_s3.const_mul _
  have hi5 : Integrable f5 μ := integrable_const _
  have hs0 : Integrable (fun ω ↦ f0 ω + f1 ω) μ := hi0.add hi1
  have hs1 : Integrable (fun ω ↦ f0 ω + f1 ω + f2 ω) μ := hs0.add hi2
  have hs2 : Integrable (fun ω ↦ f0 ω + f1 ω + f2 ω + f3 ω) μ := hs1.add hi3
  have hs3 : Integrable (fun ω ↦ f0 ω + f1 ω + f2 ω + f3 ω + f4 ω) μ := hs2.add hi4
  have hmono_int := integral_mono (integrable_finsetSum _ hint_w) (hs3.add hi5)
    (pathwise_chenLiuSunHong_bound hsmooth hJ_lower hstep hβ0 hβ_anti hβ_le hβ_lt hc_min hG
      hη_pos hv_lo hmono hg_bd hgrad_bd T)
  have heq : ∫ ω, (f0 ω + f1 ω + f2 ω + f3 ω + f4 ω + f5 ω) ∂μ =
      (∫ ω, f0 ω ∂μ) + (∫ ω, f1 ω ∂μ) + (∫ ω, f2 ω ∂μ) + (∫ ω, f3 ω ∂μ) +
        (∫ ω, f4 ω ∂μ) + ∫ ω, f5 ω ∂μ := by
    rw [integral_add hs3 hi5, integral_add hs2 hi4, integral_add hs1 hi3, integral_add hs0 hi2,
      integral_add hi0 hi1]
  simpa only [f0, f1, f2, f3, f4, f5, Pi.add_apply, integral_finsetSum _ hint_n,
    integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, one_mul] using (show _ ≤ ∫ ω, f0 ω + f1 ω + f2 ω + f3 ω + f4 ω + f5 ω ∂μ from
      hmono_int).trans_eq heq

/-- Expected weighted squared-gradient bound for generalized Adam under causal independence:
allowing `v t` to depend on `g t`, if `(θ t, v (t - 1))` is independent of zero-mean noise
`g t - gradJ (θ t)` for `t ≥ 2`, the expected weighted gradient sum is bounded with dimension-
and horizon-independent constants `adamDiagC₁`, `adamDiagC₂`, `adamDiagC₃`, and
`adamDiagInitBound`. -/
theorem stochasticDiagPrecond_expected_weighted_grad_sq_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : EuclideanSpace ℝ ι → ℝ} {gradJ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L J_min : ℝ} (hsmooth : HasLipschitzGrad L J gradJ) (hJ_lower : ∀ x, J_min ≤ J x)
    {θ g v : ℕ → Ω → EuclideanSpace ℝ ι} {η β : ℕ → ℝ} {β_max c_min G : ℝ}
    (hstep : ∀ t ω, θ (t + 1) ω =
      diagPrecondStep (η t) (adamMomentumSeq β g t ω) (v t ω) (θ t ω))
    (hθ₀_meas : Measurable (θ 0)) (hg_meas : ∀ t, Measurable (g t))
    (hv_meas : ∀ t, Measurable (v t)) (hJ₀_int : Integrable (fun ω ↦ J (θ 0 ω)) μ)
    (hβ0 : ∀ t, 1 ≤ t → 0 ≤ β t) (hβ_anti : ∀ t, 1 ≤ t → β (t + 1) ≤ β t)
    (hβ_le : ∀ t, 1 ≤ t → β t ≤ β_max) (hβ_lt : β_max < 1)
    (hc_min : 0 < c_min) (hG : 0 ≤ G) (hη_pos : ∀ t, 1 ≤ t → 0 < η t)
    (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j)
    (hmono : ∀ t, 2 ≤ t → ∀ ω j, v (t - 1) ω j / η (t - 1) ≤ v t ω j / η t)
    (hg_bd : ∀ t, 1 ≤ t → ∀ ω, ‖g t ω‖ ≤ G)
    (hgrad_bd : ∀ t, 1 ≤ t → ∀ ω, ‖gradJ (θ t ω)‖ ≤ G)
    (hIndep : ∀ t, 2 ≤ t →
      IndepFun (fun ω ↦ (θ t ω, v (t - 1) ω)) (fun ω ↦ g t ω - gradJ (θ t ω)) μ)
    (hMean : ∀ t, 2 ≤ t → ∀ j, ∫ ω, (g t ω j - gradJ (θ t ω) j) ∂μ = 0) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.Icc 1 T, η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j ∂μ ≤
      adamDiagC₁ L β_max *
          ∫ ω, ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 ∂μ +
        adamDiagC₂ β_max G *
          ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| ∂μ +
        adamDiagC₃ L β_max G *
          ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2 ∂μ +
        adamDiagInitBound μ J (θ 0) J_min β_max c_min G (η 1) := by
  have hθ_meas := measurable_theta_of_step hstep hθ₀_meas hg_meas hv_meas
  have hbase := expected_pathwise_chenLiuSunHong_bound hsmooth hJ_lower hstep hθ₀_meas hg_meas
    hv_meas hJ₀_int hβ0 hβ_anti hβ_le hβ_lt hc_min hG hη_pos hv_lo hmono hg_bd hgrad_bd T
  obtain ⟨_, hint_n, _, hint_s2_each, _⟩ :=
    integrable_weighted_grad_and_rhs μ hsmooth.continuous_grad.measurable hθ_meas hg_meas hv_meas η
      hc_min hG hη_pos hv_lo hg_bd hgrad_bd T
  have hsplit : (∑ t ∈ Finset.Icc 1 T, ∫ ω,
      -η t * ∑ j : ι, gradJ (θ t ω) j * (g t ω j - gradJ (θ t ω) j) / v t ω j ∂μ) =
      (if 1 ≤ T then
        ∫ ω, -η 1 * ∑ j : ι, gradJ (θ 1 ω) j * (g 1 ω j - gradJ (θ 1 ω) j) / v 1 ω j ∂μ else 0) +
      ∑ t ∈ Finset.Icc 2 T, ∫ ω,
        -η t * ∑ j : ι, gradJ (θ t ω) j * (g t ω j - gradJ (θ t ω) j) / v t ω j ∂μ := by
    cases T with
    | zero => simp
    | succ n =>
      have hIcc : Finset.Icc 1 (n + 1) = insert 1 (Finset.Icc 2 (n + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)]
  have ht1_bd : (if 1 ≤ T then
      ∫ ω, -η 1 * ∑ j : ι, gradJ (θ 1 ω) j * (g 1 ω j - gradJ (θ 1 ω) j) / v 1 ω j ∂μ else 0) ≤
      2 * G ^ 2 * (η 1 / c_min) := by
    split_ifs with hT1
    · refine (integral_mono (hint_n 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT1⟩))
        (integrable_const (2 * G ^ 2 * (η 1 / c_min))) fun ω ↦ ?_).trans_eq
        (by simp [Measure.real, measure_univ])
      have hpt1 := abs_sum_mul_div_le_norm (gradJ (θ 1 ω)) (g 1 ω - gradJ (θ 1 ω)) (v 1 ω)
        hc_min (hv_lo 1 le_rfl ω)
      have hnn : ‖g 1 ω - gradJ (θ 1 ω)‖ ≤ 2 * G :=
        (norm_sub_le _ _).trans (by linarith [hg_bd 1 le_rfl ω, hgrad_bd 1 le_rfl ω])
      have hmul := mul_le_mul (hgrad_bd 1 le_rfl ω) hnn (norm_nonneg _) hG
      have habs1 : |(-η 1) * ∑ j : ι, gradJ (θ 1 ω) j * (g 1 ω j - gradJ (θ 1 ω) j) / v 1 ω j| ≤
          η 1 * (2 * G ^ 2 / c_min) := by
        rw [abs_mul, abs_neg, abs_of_pos (hη_pos 1 le_rfl)]
        exact mul_le_mul_of_nonneg_left (hpt1.trans (div_le_div_of_nonneg_right (by linarith)
          hc_min.le)) (hη_pos 1 le_rfl).le
      exact (le_abs_self _).trans (habs1.trans_eq (by ring))
    · exact mul_nonneg (mul_nonneg zero_le_two (sq_nonneg G))
        (div_nonneg (hη_pos 1 le_rfl).le hc_min.le)
  have ht2_bd : ∑ t ∈ Finset.Icc 2 T, ∫ ω,
        -η t * ∑ j : ι, gradJ (θ t ω) j * (g t ω j - gradJ (θ t ω) j) / v t ω j ∂μ ≤
      2 * G ^ 2 *
        ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| ∂μ := by
    have hsum_bd : ∑ t ∈ Finset.Icc 2 T, ∫ ω,
          -η t * ∑ j : ι, gradJ (θ t ω) j * (g t ω j - gradJ (θ t ω) j) / v t ω j ∂μ ≤
        ∑ t ∈ Finset.Icc 2 T, 2 * G ^ 2 *
          ∫ ω, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| ∂μ := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht2 := (Finset.mem_Icc.mp ht).1
      exact integral_sum_grad_mul_noise_causal_le hsmooth.continuous_grad.measurable (hθ_meas t)
        (hv_meas (t - 1)) (hv_meas t) (hg_meas t) (hIndep t ht2)
        (hη_pos (t - 1) (by omega)) (hη_pos t (by omega)) hc_min hG
        (hv_lo (t - 1) (by omega)) (hv_lo t (by omega))
        (hgrad_bd t (by omega)) (hg_bd t (by omega)) (hMean t ht2)
    rwa [← Finset.mul_sum, ← integral_finsetSum _ hint_s2_each] at hsum_bd
  have h1β : 1 - β_max ≠ 0 := (sub_pos.mpr hβ_lt).ne'
  have hc2' : adamDiagPredC₂ β_max G *
        (∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| ∂μ) +
      2 * G ^ 2 *
        (∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| ∂μ) =
      adamDiagC₂ β_max G *
        ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| ∂μ := by
    rw [← add_mul, show adamDiagPredC₂ β_max G + 2 * G ^ 2 = adamDiagC₂ β_max G by
      rw [adamDiagPredC₂_def, adamDiagC₂_def]; field_simp [h1β]; ring]
  have hc4 : (∫ ω, (J (θ 0 ω) - J_min) ∂μ) + (2 * β_max / (1 - β_max)) * G ^ 2 * (η 1 / c_min) +
      2 * G ^ 2 * (η 1 / c_min) = adamDiagInitBound μ J (θ 0) J_min β_max c_min G (η 1) := by
    rw [adamDiagInitBound_def]; field_simp [h1β]; ring
  linarith [hbase, hsplit, ht1_bd, ht2_bd, hc2', hc4]

/-- Predictable expected weighted squared-gradient bound: when `(θ t, v t)` is independent of
zero-mean noise `g t - gradJ (θ t)` for every `t ≥ 1`, all noise expectations vanish identically,
giving the sharper constants `adamDiagPredC₂` and `adamDiagPredInitBound`. -/
theorem stochasticDiagPrecond_expected_weighted_grad_sq_le_predictable
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : EuclideanSpace ℝ ι → ℝ} {gradJ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L J_min : ℝ} (hsmooth : HasLipschitzGrad L J gradJ) (hJ_lower : ∀ x, J_min ≤ J x)
    {θ g v : ℕ → Ω → EuclideanSpace ℝ ι} {η β : ℕ → ℝ} {β_max c_min G : ℝ}
    (hstep : ∀ t ω, θ (t + 1) ω =
      diagPrecondStep (η t) (adamMomentumSeq β g t ω) (v t ω) (θ t ω))
    (hθ₀_meas : Measurable (θ 0)) (hg_meas : ∀ t, Measurable (g t))
    (hv_meas : ∀ t, Measurable (v t)) (hJ₀_int : Integrable (fun ω ↦ J (θ 0 ω)) μ)
    (hβ0 : ∀ t, 1 ≤ t → 0 ≤ β t) (hβ_anti : ∀ t, 1 ≤ t → β (t + 1) ≤ β t)
    (hβ_le : ∀ t, 1 ≤ t → β t ≤ β_max) (hβ_lt : β_max < 1)
    (hc_min : 0 < c_min) (hG : 0 ≤ G) (hη_pos : ∀ t, 1 ≤ t → 0 < η t)
    (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j)
    (hmono : ∀ t, 2 ≤ t → ∀ ω j, v (t - 1) ω j / η (t - 1) ≤ v t ω j / η t)
    (hg_bd : ∀ t, 1 ≤ t → ∀ ω, ‖g t ω‖ ≤ G)
    (hgrad_bd : ∀ t, 1 ≤ t → ∀ ω, ‖gradJ (θ t ω)‖ ≤ G)
    (hIndep : ∀ t, 1 ≤ t →
      IndepFun (fun ω ↦ (θ t ω, v t ω)) (fun ω ↦ g t ω - gradJ (θ t ω)) μ)
    (hMean : ∀ t, 1 ≤ t → ∀ j, ∫ ω, (g t ω j - gradJ (θ t ω) j) ∂μ = 0) (T : ℕ) :
    ∫ ω, ∑ t ∈ Finset.Icc 1 T, η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j ∂μ ≤
      adamDiagC₁ L β_max *
          ∫ ω, ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 ∂μ +
        adamDiagPredC₂ β_max G *
          ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| ∂μ +
        adamDiagC₃ L β_max G *
          ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2 ∂μ +
        adamDiagPredInitBound μ J (θ 0) J_min β_max c_min G (η 1) := by
  have hθ_meas := measurable_theta_of_step hstep hθ₀_meas hg_meas hv_meas
  have hbase := expected_pathwise_chenLiuSunHong_bound hsmooth hJ_lower hstep hθ₀_meas hg_meas
    hv_meas hJ₀_int hβ0 hβ_anti hβ_le hβ_lt hc_min hG hη_pos hv_lo hmono hg_bd hgrad_bd T
  have hzero : (∑ t ∈ Finset.Icc 1 T, ∫ ω,
      -η t * ∑ j : ι, gradJ (θ t ω) j * (g t ω j - gradJ (θ t ω) j) / v t ω j ∂μ) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      have ht1 := (Finset.mem_Icc.mp ht).1
      rw [integral_const_mul, integral_sum_grad_mul_noise_div_eq_zero
        hsmooth.continuous_grad.measurable (hθ_meas t) (hg_meas t) (hv_meas t) (hIndep t ht1)
        hc_min hG (hv_lo t ht1) (hgrad_bd t ht1) (hg_bd t ht1) (hMean t ht1), mul_zero]
  rw [adamDiagPredInitBound_def]
  linarith [hbase, hzero]

/-- Sharp `O(log T / √T)` non-convex convergence bound with explicit `c_max` prefactor and
`η₀`-free constants `adamDiagC₁`, `adamDiagC₂`, and `adamDiagC₃`. -/
theorem stochasticDiagPrecond_min_expected_grad_sq_le_cmax
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : EuclideanSpace ℝ ι → ℝ} {gradJ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L J_min : ℝ} (hsmooth : HasLipschitzGrad L J gradJ) (hJ_lower : ∀ x, J_min ≤ J x)
    {θ g v : ℕ → Ω → EuclideanSpace ℝ ι} {η β : ℕ → ℝ}
    {η₀ β_max c_min c_max G : ℝ} (hη₀ : 0 < η₀)
    (hη : ∀ t, 1 ≤ t → η t = η₀ / Real.sqrt (t : ℝ))
    (hstep : ∀ t ω, θ (t + 1) ω =
      diagPrecondStep (η t) (adamMomentumSeq β g t ω) (v t ω) (θ t ω))
    (hθ₀_meas : Measurable (θ 0)) (hg_meas : ∀ t, Measurable (g t))
    (hv_meas : ∀ t, Measurable (v t)) (hJ₀_int : Integrable (fun ω ↦ J (θ 0 ω)) μ)
    (hβ0 : ∀ t, 1 ≤ t → 0 ≤ β t) (hβ_anti : ∀ t, 1 ≤ t → β (t + 1) ≤ β t)
    (hβ_le : ∀ t, 1 ≤ t → β t ≤ β_max) (hβ_lt : β_max < 1) (hc_min : 0 < c_min)
    (hv_bounds : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j ∧ v t ω j ≤ c_max)
    (hmono : ∀ t, 2 ≤ t → ∀ ω j, v (t - 1) ω j / η (t - 1) ≤ v t ω j / η t)
    (hg_bd : ∀ t, 1 ≤ t → ∀ ω, ‖g t ω‖ ≤ G)
    (hgrad_bd : ∀ t, 1 ≤ t → ∀ ω, ‖gradJ (θ t ω)‖ ≤ G)
    (hIndep : ∀ t, 2 ≤ t →
      IndepFun (fun ω ↦ (θ t ω, v (t - 1) ω)) (fun ω ↦ g t ω - gradJ (θ t ω)) μ)
    (hMean : ∀ t, 2 ≤ t → ∀ j, ∫ ω, (g t ω j - gradJ (θ t ω) j) ∂μ = 0)
    {T : ℕ} (hT : 1 ≤ T) :
    ∃ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ ≤
        (c_max / (η₀ * Real.sqrt (T : ℝ))) *
          ((adamDiagC₁ L β_max / c_min ^ 2) * η₀ ^ 2 * G ^ 2 * (1 + Real.log (T : ℝ)) +
            (adamDiagC₂ β_max G / c_min) * (Fintype.card ι : ℝ) * η₀ +
            (adamDiagC₃ L β_max G / c_min ^ 2) * (Fintype.card ι : ℝ) * η₀ ^ 2 +
            adamDiagInitBound μ J (θ 0) J_min β_max c_min G η₀) := by
  have hη_pos : ∀ t, 1 ≤ t → 0 < η t := fun t ht ↦
    hη t ht ▸ div_pos hη₀ (Real.sqrt_pos.mpr (by exact_mod_cast ht))
  have hη1 : η 1 = η₀ := by simp [hη 1 le_rfl]
  have hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j := fun t ht ω j ↦ (hv_bounds t ht ω j).1
  have hΩ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure μ
  let ω₀ : Ω := Classical.arbitrary Ω
  let j₀ : ι := Classical.arbitrary ι
  have hc_max : 0 < c_max :=
    hc_min.trans_le ((hv_bounds 1 le_rfl ω₀ j₀).1.trans (hv_bounds 1 le_rfl ω₀ j₀).2)
  have hG : 0 ≤ G := (norm_nonneg _).trans (hg_bd 1 le_rfl ω₀)
  have hθ_meas := measurable_theta_of_step hstep hθ₀_meas hg_meas hv_meas
  obtain ⟨hint_w, _, hint_s1, hint_s2_each, hint_s3⟩ :=
    integrable_weighted_grad_and_rhs μ hsmooth.continuous_grad.measurable hθ_meas hg_meas hv_meas η
      hc_min hG hη_pos hv_lo hg_bd hgrad_bd T
  have hthm31 := stochasticDiagPrecond_expected_weighted_grad_sq_le hsmooth hJ_lower hstep
    hθ₀_meas hg_meas hv_meas hJ₀_int hβ0 hβ_anti hβ_le hβ_lt hc_min hG hη_pos hv_lo hmono
    hg_bd hgrad_bd hIndep hMean T
  have hs1_bd : ∫ ω, ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 ∂μ ≤
      (η₀ ^ 2 * G ^ 2 / c_min ^ 2) * (1 + Real.log (T : ℝ)) := by
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul] using integral_mono (μ := μ) hint_s1
      (integrable_const ((η₀ ^ 2 * G ^ 2 / c_min ^ 2) * (1 + Real.log (T : ℝ)))) fun ω ↦ by
        have hterm : ∀ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 ≤
            (η₀ ^ 2 * G ^ 2 / c_min ^ 2) * ((1 : ℝ) / (t : ℝ)) := fun t ht ↦ by
          simp only [Finset.mem_Icc] at ht
          have hcoord : ∀ j : ι, (η t * g t ω j / v t ω j) ^ 2 ≤
              (η t / c_min) ^ 2 * (g t ω j) ^ 2 := fun j ↦ by
            have hvpos := hc_min.trans_le (hv_lo t ht.1 ω j)
            rw [show (η t * g t ω j / v t ω j) ^ 2 = (η t / v t ω j) ^ 2 * (g t ω j) ^ 2 by ring]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (div_nonneg (hη_pos t ht.1).le hvpos.le)
                (div_le_div_of_nonneg_left (hη_pos t ht.1).le hc_min (hv_lo t ht.1 ω j)) 2)
              (sq_nonneg _)
          have hsum : ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 ≤
              ∑ j : ι, (η t / c_min) ^ 2 * (g t ω j) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hcoord j
          rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq] at hsum
          have hle := hsum.trans (mul_le_mul_of_nonneg_left
            (sq_le_sq' (by linarith [norm_nonneg (g t ω)]) (hg_bd t ht.1 ω)) (sq_nonneg _))
          rw [hη t ht.1] at hle ⊢
          have halg : ((η₀ / Real.sqrt (t : ℝ)) / c_min) ^ 2 * G ^ 2 =
              (η₀ ^ 2 * G ^ 2 / c_min ^ 2) * ((1 : ℝ) / (t : ℝ)) := by
            rw [div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg t)]; ring
          exact hle.trans_eq halg
        exact (Finset.sum_le_sum hterm).trans (by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_inv_nat_le_one_add_log hT) (by positivity))
  have hs2_bd : ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι,
        |η t / v t ω j - η (t - 1) / v (t - 1) ω j| ∂μ ≤ (Fintype.card ι : ℝ) * (η₀ / c_min) := by
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul] using integral_mono (μ := μ) (integrable_finsetSum _ hint_s2_each)
      (integrable_const ((Fintype.card ι : ℝ) * (η₀ / c_min))) fun ω ↦ by
        simpa only [hη1] using sum_effectiveStep_l1_le η v hc_min hη_pos hv_lo hmono T ω
  have hs3_bd : ∫ ω, ∑ t ∈ Finset.Icc 2 T, ∑ j : ι,
        (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2 ∂μ ≤
      (Fintype.card ι : ℝ) * (η₀ / c_min) ^ 2 := by
    simpa only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul] using integral_mono (μ := μ) hint_s3
      (integrable_const ((Fintype.card ι : ℝ) * (η₀ / c_min) ^ 2)) fun ω ↦ by
        simpa only [hη1] using sum_effectiveStep_l2_sq_le η v hc_min hη_pos hv_lo hmono T ω
  have hint_grad : ∀ t ∈ Finset.Icc 1 T, Integrable (fun ω ↦ ‖gradJ (θ t ω)‖ ^ 2) μ := fun t ht ↦
    integrable_of_measurable_bounded
      ((continuous_norm.measurable.comp (hsmooth.continuous_grad.measurable.comp
        (hθ_meas t))).pow_const 2) (M := G ^ 2) fun ω ↦ by
      rw [abs_sq]; exact sq_le_sq' (by linarith [norm_nonneg (gradJ (θ t ω))])
        (hgrad_bd t (Finset.mem_Icc.mp ht).1 ω)
  obtain ⟨tStar, htStar, htStar_min⟩ := Finset.exists_min_image (Finset.Icc 1 T)
    (fun t ↦ ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hT⟩⟩
  refine ⟨tStar, htStar, ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hlhs_low : (η₀ * Real.sqrt (T : ℝ) / c_max) * ∫ ω, ‖gradJ (θ tStar ω)‖ ^ 2 ∂μ ≤
      ∫ ω, ∑ t ∈ Finset.Icc 1 T, η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j ∂μ := by
    rw [integral_finsetSum _ hint_w]
    have hterm_low : ∀ t ∈ Finset.Icc 1 T,
        (η₀ / (c_max * Real.sqrt (T : ℝ))) * ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ ≤
          ∫ ω, η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j ∂μ := fun t ht ↦ by
      have hm := Finset.mem_Icc.mp ht
      rw [← integral_const_mul]
      refine integral_mono ((hint_grad t ht).const_mul _) (hint_w t ht) fun ω ↦ ?_
      have hη_ge : η₀ / Real.sqrt (T : ℝ) ≤ η t := by
        rw [hη t hm.1]; exact div_le_div_of_nonneg_left hη₀.le
          (Real.sqrt_pos.mpr (by exact_mod_cast hm.1)) (Real.sqrt_le_sqrt (by exact_mod_cast hm.2))
      have hsum_ge : (1 / c_max) * ‖gradJ (θ t ω)‖ ^ 2 ≤
          ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j := by
        rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (sq_nonneg _)
          (hc_min.trans_le (hv_lo t hm.1 ω j)) (hv_bounds t hm.1 ω j).2
      have hmul := mul_le_mul hη_ge hsum_ge
        (mul_nonneg (one_div_nonneg.mpr hc_max.le) (sq_nonneg _)) (hη_pos t hm.1).le
      linarith [show (η₀ / Real.sqrt (T : ℝ)) * ((1 / c_max) * ‖gradJ (θ t ω)‖ ^ 2) =
        (η₀ / (c_max * Real.sqrt (T : ℝ))) * ‖gradJ (θ t ω)‖ ^ 2 by ring]
    have hsum2 : (T : ℝ) * ((η₀ / (c_max * Real.sqrt (T : ℝ))) * ∫ ω, ‖gradJ (θ tStar ω)‖ ^ 2 ∂μ) ≤
        ∑ t ∈ Finset.Icc 1 T, (η₀ / (c_max * Real.sqrt (T : ℝ))) * ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ := by
      have hconst : (∑ _t ∈ Finset.Icc 1 T, (η₀ / (c_max * Real.sqrt (T : ℝ))) *
          ∫ ω, ‖gradJ (θ tStar ω)‖ ^ 2 ∂μ) = (T : ℝ) * ((η₀ / (c_max * Real.sqrt (T : ℝ))) *
          ∫ ω, ‖gradJ (θ tStar ω)‖ ^ 2 ∂μ) := by
        rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul]
      rw [← hconst]
      exact Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (htStar_min t ht) (by positivity)
    have halg : (T : ℝ) * ((η₀ / (c_max * Real.sqrt (T : ℝ))) * ∫ ω, ‖gradJ (θ tStar ω)‖ ^ 2 ∂μ) =
        (η₀ * Real.sqrt (T : ℝ) / c_max) * ∫ ω, ‖gradJ (θ tStar ω)‖ ^ 2 ∂μ := by
      field_simp [hη₀.ne', hsqrtT_pos.ne', hc_max.ne']; rw [Real.sq_sqrt hT_pos.le]
    linarith [Finset.sum_le_sum hterm_low]
  have hrhs_up : ∫ ω, ∑ t ∈ Finset.Icc 1 T, η t * ∑ j : ι, gradJ (θ t ω) j ^ 2 / v t ω j ∂μ ≤
      (adamDiagC₁ L β_max / c_min ^ 2) * η₀ ^ 2 * G ^ 2 * (1 + Real.log (T : ℝ)) +
        (adamDiagC₂ β_max G / c_min) * (Fintype.card ι : ℝ) * η₀ +
        (adamDiagC₃ L β_max G / c_min ^ 2) * (Fintype.card ι : ℝ) * η₀ ^ 2 +
        adamDiagInitBound μ J (θ 0) J_min β_max c_min G η₀ := by
    have hc1 := mul_le_mul_of_nonneg_left hs1_bd (adamDiagC₁_nonneg hsmooth.nonneg hβ_lt)
    have hc2 := mul_le_mul_of_nonneg_left hs2_bd (adamDiagC₂_nonneg (G := G) hβ_lt)
    have hc3 := mul_le_mul_of_nonneg_left hs3_bd (adamDiagC₃_nonneg (β_max := β_max) (G := G)
      hsmooth.nonneg)
    have halg : adamDiagC₁ L β_max * ((η₀ ^ 2 * G ^ 2 / c_min ^ 2) * (1 + Real.log (T : ℝ))) +
          adamDiagC₂ β_max G * ((Fintype.card ι : ℝ) * (η₀ / c_min)) +
          adamDiagC₃ L β_max G * ((Fintype.card ι : ℝ) * (η₀ / c_min) ^ 2) +
          adamDiagInitBound μ J (θ 0) J_min β_max c_min G (η 1) =
        (adamDiagC₁ L β_max / c_min ^ 2) * η₀ ^ 2 * G ^ 2 * (1 + Real.log (T : ℝ)) +
          (adamDiagC₂ β_max G / c_min) * (Fintype.card ι : ℝ) * η₀ +
          (adamDiagC₃ L β_max G / c_min ^ 2) * (Fintype.card ι : ℝ) * η₀ ^ 2 +
          adamDiagInitBound μ J (θ 0) J_min β_max c_min G η₀ := by
      rw [hη1, adamDiagInitBound_def]; field_simp [hc_min.ne']
    linarith
  have hmul := mul_le_mul_of_nonneg_left (hlhs_low.trans hrhs_up)
    (by positivity : 0 ≤ c_max / (η₀ * Real.sqrt (T : ℝ)))
  have hleft_eq : (c_max / (η₀ * Real.sqrt (T : ℝ))) *
      ((η₀ * Real.sqrt (T : ℝ) / c_max) * ∫ ω, ‖gradJ (θ tStar ω)‖ ^ 2 ∂μ) =
      ∫ ω, ‖gradJ (θ tStar ω)‖ ^ 2 ∂μ := by field_simp [hη₀.ne', hsqrtT_pos.ne', hc_max.ne']
  linarith

/-- Smoothness-prefactor `O(log T / √T)` non-convex convergence bound with `L / √T` when
`c_max ≤ L`. -/
theorem stochasticDiagPrecond_min_expected_grad_sq_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {J : EuclideanSpace ℝ ι → ℝ} {gradJ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {L J_min : ℝ} (hsmooth : HasLipschitzGrad L J gradJ) (hJ_lower : ∀ x, J_min ≤ J x)
    {θ g v : ℕ → Ω → EuclideanSpace ℝ ι} {η β : ℕ → ℝ}
    {η₀ β_max c_min c_max G : ℝ} (hη₀ : 0 < η₀)
    (hη : ∀ t, 1 ≤ t → η t = η₀ / Real.sqrt (t : ℝ))
    (hstep : ∀ t ω, θ (t + 1) ω =
      diagPrecondStep (η t) (adamMomentumSeq β g t ω) (v t ω) (θ t ω))
    (hθ₀_meas : Measurable (θ 0)) (hg_meas : ∀ t, Measurable (g t))
    (hv_meas : ∀ t, Measurable (v t)) (hJ₀_int : Integrable (fun ω ↦ J (θ 0 ω)) μ)
    (hβ0 : ∀ t, 1 ≤ t → 0 ≤ β t) (hβ_anti : ∀ t, 1 ≤ t → β (t + 1) ≤ β t)
    (hβ_le : ∀ t, 1 ≤ t → β t ≤ β_max) (hβ_lt : β_max < 1)
    (hc_min : 0 < c_min) (hc_max_le : c_max ≤ L)
    (hv_bounds : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j ∧ v t ω j ≤ c_max)
    (hmono : ∀ t, 2 ≤ t → ∀ ω j, v (t - 1) ω j / η (t - 1) ≤ v t ω j / η t)
    (hg_bd : ∀ t, 1 ≤ t → ∀ ω, ‖g t ω‖ ≤ G)
    (hgrad_bd : ∀ t, 1 ≤ t → ∀ ω, ‖gradJ (θ t ω)‖ ≤ G)
    (hIndep : ∀ t, 2 ≤ t →
      IndepFun (fun ω ↦ (θ t ω, v (t - 1) ω)) (fun ω ↦ g t ω - gradJ (θ t ω)) μ)
    (hMean : ∀ t, 2 ≤ t → ∀ j, ∫ ω, (g t ω j - gradJ (θ t ω) j) ∂μ = 0)
    {T : ℕ} (hT : 1 ≤ T) :
    ∃ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ ≤
        (L / Real.sqrt (T : ℝ)) *
          (adamCorC₁ L β_max c_min η₀ * η₀ ^ 2 * G ^ 2 * (1 + Real.log (T : ℝ)) +
            adamCorC₂ β_max c_min G η₀ * (Fintype.card ι : ℝ) * η₀ +
            adamCorC₃ L β_max c_min G η₀ * (Fintype.card ι : ℝ) * η₀ ^ 2 +
            adamCorC₄ μ J (θ 0) J_min β_max c_min G η₀) := by
  obtain ⟨t, ht, hbd⟩ := stochasticDiagPrecond_min_expected_grad_sq_le_cmax hsmooth hJ_lower
    hη₀ hη hstep hθ₀_meas hg_meas hv_meas hJ₀_int hβ0 hβ_anti hβ_le hβ_lt hc_min hv_bounds
    hmono hg_bd hgrad_bd hIndep hMean hT
  refine ⟨t, ht, hbd.trans ?_⟩
  have hsqrtT_pos : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hT)
  have hsum_nn : 0 ≤ ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hΩ : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure μ
  let ω₀ : Ω := Classical.arbitrary Ω
  let j₀ : ι := Classical.arbitrary ι
  have hc_max_pos : 0 < c_max :=
    hc_min.trans_le ((hv_bounds 1 le_rfl ω₀ j₀).1.trans (hv_bounds 1 le_rfl ω₀ j₀).2)
  have hrhs_eq : (c_max / (η₀ * Real.sqrt (T : ℝ))) *
        ((adamDiagC₁ L β_max / c_min ^ 2) * η₀ ^ 2 * G ^ 2 * (1 + Real.log (T : ℝ)) +
          (adamDiagC₂ β_max G / c_min) * (Fintype.card ι : ℝ) * η₀ +
          (adamDiagC₃ L β_max G / c_min ^ 2) * (Fintype.card ι : ℝ) * η₀ ^ 2 +
          adamDiagInitBound μ J (θ 0) J_min β_max c_min G η₀) =
      (c_max / Real.sqrt (T : ℝ)) *
        (adamCorC₁ L β_max c_min η₀ * η₀ ^ 2 * G ^ 2 * (1 + Real.log (T : ℝ)) +
          adamCorC₂ β_max c_min G η₀ * (Fintype.card ι : ℝ) * η₀ +
          adamCorC₃ L β_max c_min G η₀ * (Fintype.card ι : ℝ) * η₀ ^ 2 +
          adamCorC₄ μ J (θ 0) J_min β_max c_min G η₀) := by
    rw [adamCorC₁_def, adamCorC₂_def, adamCorC₃_def, adamCorC₄_def]
    field_simp [hη₀.ne', hsqrtT_pos.ne', hc_min.ne']
  have hbracket_nn : 0 ≤ adamCorC₁ L β_max c_min η₀ * η₀ ^ 2 * G ^ 2 * (1 + Real.log (T : ℝ)) +
      adamCorC₂ β_max c_min G η₀ * (Fintype.card ι : ℝ) * η₀ +
      adamCorC₃ L β_max c_min G η₀ * (Fintype.card ι : ℝ) * η₀ ^ 2 +
      adamCorC₄ μ J (θ 0) J_min β_max c_min G η₀ := by
    by_contra hneg; push Not at hneg
    linarith [mul_neg_of_pos_of_neg (div_pos hc_max_pos hsqrtT_pos) hneg, hbd, hrhs_eq, hsum_nn]
  rw [hrhs_eq]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc_max_le hsqrtT_pos.le) hbracket_nn

end ChenLiuSunHong

section Witnesses

private lemma bool_uniform_integral (f : Bool → ℝ) :
    ∫ ω, f ω ∂((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) =
      (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]; norm_num

/-- Concrete `Bool`-space stochastic convergence witness for generalized Adam with non-convex
objective `1 - cos(x₀)` and data-dependent preconditioner `v t ω`. -/
theorem stochasticDiagPrecond_bool_witness :
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let _ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
    let J : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - Real.cos (x 0)
    let gradJ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ WithLp.toLp 2 (fun _ ↦ Real.sin (x 0))
    let η : ℕ → ℝ := fun t ↦ (1 / 2 : ℝ) / Real.sqrt (t : ℝ)
    let β : ℕ → ℝ := fun _ ↦ 1 / 2
    let v : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun t ω ↦
      WithLp.toLp 2 (fun _ ↦ if t = 1 then (if ω then (3 / 2 : ℝ) else 1) else (3 / 2 : ℝ))
    let state : ℕ → Bool → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
      Nat.rec (fun _ ↦ (WithLp.toLp 2 (fun _ ↦ 1), 0)) fun t prev ω ↦
        let θ_next := diagPrecondStep (η t) (prev ω).2 (v t ω) (prev ω).1
        let g_next : EuclideanSpace ℝ (Fin 1) :=
          WithLp.toLp 2 (fun _ ↦ Real.sin (θ_next 0) + (if t = 0 then (if ω then 1 else -1) else 0))
        (θ_next, (1 / 2 : ℝ) • (prev ω).2 + (1 - 1 / 2 : ℝ) • g_next)
    let g : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun t ω ↦
      WithLp.toLp 2 (fun _ ↦
        Real.sin ((state t ω).1 0) + (if t = 1 then (if ω then 1 else -1) else 0))
    let θ := diagPrecondIter η β g v (fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1))
    θ 2 true 0 ≠ θ 2 false 0 ∧
      (∀ t : ℕ, 2 ≤ t →
        IndepFun (fun ω ↦ (θ t ω, v (t - 1) ω)) (fun ω ↦ g t ω - gradJ (θ t ω)) μ) ∧
      (∀ T : ℕ, 1 ≤ T → ∃ t ∈ Finset.Icc 1 T,
        ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ ≤
          (3 / 2 / (1 / 2 * Real.sqrt (T : ℝ))) *
            ((adamDiagC₁ 1 (1 / 2) / 1 ^ 2) * (1 / 2) ^ 2 * 2 ^ 2 * (1 + Real.log (T : ℝ)) +
              (adamDiagC₂ (1 / 2) 2 / 1) * (1 : ℝ) * (1 / 2) +
              (adamDiagC₃ 1 (1 / 2) 2 / 1 ^ 2) * (1 : ℝ) * (1 / 2) ^ 2 +
              adamDiagInitBound μ J (θ 0) 0 (1 / 2) 1 2 (1 / 2))) := by
  intro μ hprob J gradJ η β v state g θ
  have hstate0 : ∀ ω, state 0 ω = (WithLp.toLp 2 (fun _ ↦ 1), 0) := fun _ ↦ rfl
  have hstate_succ : ∀ t ω, state (t + 1) ω =
      (diagPrecondStep (η t) (state t ω).2 (v t ω) (state t ω).1,
        (1 / 2 : ℝ) • (state t ω).2 + (1 - 1 / 2 : ℝ) • WithLp.toLp 2 (fun _ ↦
          Real.sin ((diagPrecondStep (η t) (state t ω).2 (v t ω) (state t ω).1) 0) +
            (if t = 0 then (if ω then 1 else -1) else 0))) := fun _ _ ↦ rfl
  have hstate : ∀ t ω, (state t ω).1 = θ t ω ∧ (state t ω).2 = adamMomentumSeq β g t ω := by
    intro t ω; induction t with
    | zero =>
      exact ⟨by dsimp only [θ]; rw [diagPrecondIter_zero]; rfl,
        by rw [adamMomentumSeq_zero]; rfl⟩
    | succ t ih =>
      refine ⟨by rw [hstate_succ]; simp [θ, ih.1, ih.2], ?_⟩
      ext j; rw [hstate_succ]; simp [g, β, ih.2, hstate_succ]
  have hθ_eq : ∀ t ω, θ t ω = (state t ω).1 := fun t ω ↦ (hstate t ω).1.symm
  have hstoch : θ 2 true 0 ≠ θ 2 false 0 := by
    have h1 : ∀ ω, (state 1 ω).1 0 = 1 ∧ (state 1 ω).2 0 = (1 / 2 : ℝ) *
        (Real.sin 1 + (if ω then 1 else -1)) := fun ω ↦ by
      rw [show state 1 ω = state (0 + 1) ω from rfl, hstate_succ 0 ω, hstate0]
      refine ⟨by simp, ?_⟩
      simp only [diagPrecondStep_apply, PiLp.zero_apply, mul_zero, zero_div, sub_zero,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ↓reduceIte]; norm_num
    have h2 : ∀ ω, (state 2 ω).1 0 = 1 - (1 / 2) * ((1 / 2) * (Real.sin 1 +
        (if ω then 1 else -1))) / (if ω then (3 / 2 : ℝ) else 1) := fun ω ↦ by
      rw [show state 2 ω = state (1 + 1) ω from rfl, hstate_succ 1 ω]
      simp [diagPrecondStep_apply, (h1 ω).1, (h1 ω).2, η, v]
    rw [hθ_eq 2 true, hθ_eq 2 false, h2 true, h2 false]; simp only [↓reduceIte, Bool.false_eq_true]
    linarith [Real.sin_le_one 1]
  have hindep : ∀ t : ℕ, 2 ≤ t →
      IndepFun (fun ω ↦ (θ t ω, v (t - 1) ω)) (fun ω ↦ g t ω - gradJ (θ t ω)) μ := by
    intro t ht
    have hzero : (fun ω : Bool ↦ g t ω - gradJ (θ t ω)) = fun _ ↦ 0 := by
      ext ω j; simp [g, gradJ, hθ_eq t ω, show t ≠ 1 by omega]
    rw [hzero]; exact indepFun_const_right _ _
  refine ⟨hstoch, hindep, fun T hT ↦ ?_⟩
  have hsmooth : HasLipschitzGrad (1 : ℝ) J gradJ := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
    · let coord0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
      have hd := ((Real.hasDerivAt_cos (x 0)).hasFDerivAt.comp x coord0.hasFDerivAt).const_sub 1
      refine hd.congr_fderiv ?_
      ext w; simp [coord0, PiLp.inner_apply, gradJ, mul_comm]
    · have hnsq : ‖gradJ x - gradJ y‖ = |Real.sin (x 0) - Real.sin (y 0)| := by
        rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
        simp [gradJ, Real.sqrt_sq_eq_abs]
      rw [one_mul, hnsq]
      have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
        simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0
      exact (Real.abs_sin_sub_sin_le (x 0) (y 0)).trans hcoord
  have hv_bds : ∀ t, 1 ≤ t → ∀ (ω : Bool) (j : Fin 1), (1 : ℝ) ≤ v t ω j ∧ v t ω j ≤ 3 / 2 := by
    intro t _ ω j; simp only [v]; split_ifs <;> norm_num
  have hmono : ∀ t, 2 ≤ t → ∀ (ω : Bool) (j : Fin 1),
      v (t - 1) ω j / η (t - 1) ≤ v t ω j / η t := by
    intro t ht ω j
    have hv_le : v (t - 1) ω j ≤ v t ω j := by
      simp only [v, show t ≠ 1 by omega, ↓reduceIte]; split_ifs <;> norm_num
    have hsqrt_le : Real.sqrt ((t - 1 : ℕ) : ℝ) ≤ Real.sqrt (t : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : t - 1 ≤ t))
    simp only [η, div_div_eq_mul_div, one_div]
    exact div_le_div_of_nonneg_right (mul_le_mul hv_le hsqrt_le (Real.sqrt_nonneg _)
      (by linarith [(hv_bds t (by omega) ω j).1])) (by norm_num)
  have hg_bd : ∀ t, 1 ≤ t → ∀ (ω : Bool), ‖g t ω‖ ≤ 2 := fun t _ ω ↦ by
    have hsq : ‖g t ω‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, g]
      have hs := Real.abs_sin_le_one ((state t ω).1 0)
      have hab : |Real.sin ((state t ω).1 0) + if t = 1 then if ω then (1 : ℝ) else -1 else 0| ≤
          2 := by split_ifs <;> exact (abs_add_le _ _).trans (by norm_num at *; linarith)
      nlinarith [sq_le_sq' (by linarith [neg_le_of_abs_le hab]) (le_trans (le_abs_self _) hab)]
    nlinarith [norm_nonneg (g t ω)]
  have hgrad_bd : ∀ t, 1 ≤ t → ∀ (ω : Bool), ‖gradJ (θ t ω)‖ ≤ 2 := fun t _ ω ↦ by
    have hsq : ‖gradJ (θ t ω)‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, gradJ]
      have hs := Real.abs_sin_le_one ((θ t ω) 0)
      nlinarith [sq_abs (Real.sin ((θ t ω) 0)), sq_le_sq' (by linarith [neg_le_of_abs_le hs])
        (le_trans (le_abs_self _) hs)]
    nlinarith [norm_nonneg (gradJ (θ t ω))]
  simpa only [Fintype.card_fin, Nat.cast_one] using
    stochasticDiagPrecond_min_expected_grad_sq_le_cmax
      (θ := θ) (β_max := 1 / 2) (c_min := 1) (c_max := 3 / 2) hsmooth
      (fun x ↦ sub_nonneg.mpr (Real.cos_le_one (x 0))) (by norm_num) (fun _ _ ↦ rfl)
      (diagPrecondIter_succ η β g v _) Measurable.of_discrete (fun _ ↦ Measurable.of_discrete)
      (fun _ ↦ Measurable.of_discrete) Integrable.of_finite (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (by norm_num) zero_lt_one hv_bds hmono hg_bd hgrad_bd
      hindep (fun t ht j ↦ by
        rw [bool_uniform_integral]
        simp [g, gradJ, hθ_eq t true, hθ_eq t false, show t ≠ 1 by omega]) hT

/-- Sharpness witness for `β_max < 1`: when `β t = 1` for all `t`, `adamMomentumSeq` vanishes
identically, `θ t ω = θ₀ ω`, and the expected squared gradient norm stays equal to `1`. -/
theorem stochasticDiagPrecond_beta_one_stall_witness :
    let μ : Measure Bool :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
    let _ : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
    let gradJ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let η : ℕ → ℝ := fun t ↦ (1 : ℝ) / Real.sqrt (t : ℝ)
    let β : ℕ → ℝ := fun _ ↦ 1
    let v : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    let g : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ WithLp.toLp 2 (fun _ ↦ 1)
    let θ := diagPrecondIter η β g v (fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1))
    (∀ t ω, adamMomentumSeq β g t ω = 0) ∧
      (∀ t ω, θ t ω = WithLp.toLp 2 (fun _ ↦ 1)) ∧
      (∀ t ω, g t ω = gradJ (θ t ω)) ∧
      (∀ T : ℕ, 1 ≤ T → ∀ t ∈ Finset.Icc 1 T, ∫ ω, ‖gradJ (θ t ω)‖ ^ 2 ∂μ = 1) := by
  intro μ hprob gradJ η β v g θ
  have hm0 : ∀ t ω, adamMomentumSeq β g t ω = 0 := fun t ω ↦ by
    induction t with
    | zero => rw [adamMomentumSeq_zero]
    | succ t ih => simp [adamMomentumSeq_succ, β, ih]
  have hθ1 : ∀ t ω, θ t ω = WithLp.toLp 2 (fun _ ↦ 1) := fun t ω ↦ by
    induction t with
    | zero => dsimp only [θ]; rw [diagPrecondIter_zero]
    | succ t ih => ext j; simp [θ, diagPrecondIter_succ, diagPrecondStep_apply, hm0, ih]
  refine ⟨hm0, hθ1, fun t ω ↦ by simp [gradJ, g, hθ1 t ω], fun T _ t _ ↦ ?_⟩
  have hnorm : ∀ ω : Bool, ‖gradJ (θ t ω)‖ ^ 2 = 1 := fun ω ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [gradJ, hθ1 t ω]
  simp_rw [hnorm]; rw [bool_uniform_integral]; norm_num

end Witnesses

end Optimization

end
