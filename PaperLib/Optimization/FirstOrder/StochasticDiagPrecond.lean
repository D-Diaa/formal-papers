module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity

/-!
# Stochastic Diagonal Preconditioned Optimization: Recurrences, Bounds, and Noise Lemmas

Foundational definitions, pathwise momentum and variation bounds, dimension-independent constants,
and causal noise decomposition lemmas for generalized Adam-type diagonal preconditioned methods on
`EuclideanSpace ℝ ι` over a probability space `(Ω, m₀, μ)` under standard Lean axioms, following
Chen, Liu, Sun, and Hong (*On the Convergence of A Class of Adam-Type Algorithms for Non-Convex
Optimization*, ICLR 2019).

## Main declarations

* `Optimization.adamMomentumSeq` (`adamMomentumSeq_def`, `adamMomentumSeq_zero`,
  `adamMomentumSeq_succ`, `adamMomentumSeq_apply`, `adamMomentumSeq_zero_apply`,
  `adamMomentumSeq_succ_apply`), `Optimization.diagPrecondStep` (`diagPrecondStep_def`,
  `diagPrecondStep_apply`), `Optimization.diagPrecondIter` (`diagPrecondIter_def`,
  `diagPrecondIter_zero`, `diagPrecondIter_succ`, `diagPrecondIter_one`).
* `Optimization.biasCorrectedStepSeq` (`biasCorrectedStepSeq_def`, `biasCorrectedStepSeq_apply`,
  `biasCorrectedStepSeq_one`, `biasCorrectedStepSeq_pos`, `Optimization.le_biasCorrectedStepSeq`,
  `Optimization.biasCorrectedStepSeq_le`, `Optimization.div_biasCorrectedStepSeq_mono`).
* `Optimization.norm_adamMomentumSeq_le`, `Optimization.abs_adamMomentumSeq_apply_le`,
  `Optimization.sum_sq_diagPrecond_momentum_le`, `Optimization.sum_inv_nat_le_one_add_log`,
  `Optimization.sum_effectiveStep_l1_le`, `Optimization.sum_effectiveStep_l2_sq_le`.
* `Optimization.adamDiagC₁` (`adamDiagC₁_def`, `adamDiagC₁_nonneg`), `Optimization.adamDiagC₂`
  (`adamDiagC₂_def`, `adamDiagC₂_nonneg`), `Optimization.adamDiagPredC₂` (`adamDiagPredC₂_def`,
  `adamDiagPredC₂_nonneg`), `Optimization.adamDiagC₃` (`adamDiagC₃_def`, `adamDiagC₃_nonneg`),
  `Optimization.adamDiagInitBound` (`adamDiagInitBound_def`), `Optimization.adamDiagPredInitBound`
  (`adamDiagPredInitBound_def`), `Optimization.adamCorC₁` (`adamCorC₁_def`),
  `Optimization.adamCorC₂` (`adamCorC₂_def`), `Optimization.adamCorC₃` (`adamCorC₃_def`),
  `Optimization.adamCorC₄` (`adamCorC₄_def`).
* `Optimization.integral_sum_grad_mul_noise_div_eq_zero`,
  `Optimization.integral_sum_grad_mul_noise_causal_le`.
-/

public section

noncomputable section

open BigOperators Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Optimization

section Recurrences

/-- Exponential moving-average momentum sequence `m t ω` on `EuclideanSpace ℝ ι`. -/
def adamMomentumSeq {Ω ι : Type*} (β : ℕ → ℝ) (g : ℕ → Ω → EuclideanSpace ℝ ι) :
    ℕ → Ω → EuclideanSpace ℝ ι
  | 0, _ => 0
  | t + 1, ω => β (t + 1) • adamMomentumSeq β g t ω + (1 - β (t + 1)) • g (t + 1) ω

/-- Definitional unfolding of `Optimization.adamMomentumSeq`. -/
theorem adamMomentumSeq_def {Ω ι : Type*} (β : ℕ → ℝ) (g : ℕ → Ω → EuclideanSpace ℝ ι)
    (t : ℕ) (ω : Ω) : adamMomentumSeq β g t ω = match t with
      | 0 => 0
      | s + 1 => β (s + 1) • adamMomentumSeq β g s ω + (1 - β (s + 1)) • g (s + 1) ω := by
  cases t <;> rfl

@[simp, grind =]
theorem adamMomentumSeq_zero {Ω ι : Type*} (β : ℕ → ℝ) (g : ℕ → Ω → EuclideanSpace ℝ ι) (ω : Ω) :
    adamMomentumSeq β g 0 ω = 0 := by rfl

@[simp, grind =]
theorem adamMomentumSeq_succ {Ω ι : Type*} (β : ℕ → ℝ) (g : ℕ → Ω → EuclideanSpace ℝ ι)
    (t : ℕ) (ω : Ω) : adamMomentumSeq β g (t + 1) ω =
      β (t + 1) • adamMomentumSeq β g t ω + (1 - β (t + 1)) • g (t + 1) ω := by rfl

/-- Coordinatewise unfolding of `Optimization.adamMomentumSeq`. -/
theorem adamMomentumSeq_apply {Ω ι : Type*} (β : ℕ → ℝ) (g : ℕ → Ω → EuclideanSpace ℝ ι)
    (t : ℕ) (ω : Ω) (j : ι) : adamMomentumSeq β g t ω j = match t with
      | 0 => 0
      | s + 1 => β (s + 1) * adamMomentumSeq β g s ω j + (1 - β (s + 1)) * g (s + 1) ω j := by
  cases t <;> simp

/-- Coordinatewise zero evaluation of `Optimization.adamMomentumSeq`. -/
theorem adamMomentumSeq_zero_apply {Ω ι : Type*} (β : ℕ → ℝ) (g : ℕ → Ω → EuclideanSpace ℝ ι)
    (ω : Ω) (j : ι) : adamMomentumSeq β g 0 ω j = 0 := by simp

/-- Coordinatewise successor evaluation of `Optimization.adamMomentumSeq`. -/
theorem adamMomentumSeq_succ_apply {Ω ι : Type*} (β : ℕ → ℝ) (g : ℕ → Ω → EuclideanSpace ℝ ι)
    (t : ℕ) (ω : Ω) (j : ι) : adamMomentumSeq β g (t + 1) ω j =
      β (t + 1) * adamMomentumSeq β g t ω j + (1 - β (t + 1)) * g (t + 1) ω j := by simp

/-- Coordinatewise diagonally preconditioned update `θ j - η * m j / v j`. -/
def diagPrecondStep {ι : Type*} (η : ℝ) (m v θ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun j ↦ θ j - η * m j / v j)

/-- Definitional unfolding of `Optimization.diagPrecondStep`. -/
theorem diagPrecondStep_def {ι : Type*} (η : ℝ) (m v θ : EuclideanSpace ℝ ι) :
    diagPrecondStep η m v θ = WithLp.toLp 2 (fun j ↦ θ j - η * m j / v j) := by rfl

@[simp, grind =]
theorem diagPrecondStep_apply {ι : Type*} (η : ℝ) (m v θ : EuclideanSpace ℝ ι) (j : ι) :
    diagPrecondStep η m v θ j = θ j - η * m j / v j := by rfl

/-- Open-loop diagonally preconditioned stochastic gradient trajectory on `EuclideanSpace ℝ ι`. -/
def diagPrecondIter {Ω ι : Type*} (η β : ℕ → ℝ) (g v : ℕ → Ω → EuclideanSpace ℝ ι)
    (θ₀ : Ω → EuclideanSpace ℝ ι) : ℕ → Ω → EuclideanSpace ℝ ι
  | 0, ω => θ₀ ω
  | t + 1, ω =>
      diagPrecondStep (η t) (adamMomentumSeq β g t ω) (v t ω) (diagPrecondIter η β g v θ₀ t ω)

/-- Definitional unfolding of `Optimization.diagPrecondIter`. -/
theorem diagPrecondIter_def {Ω ι : Type*} (η β : ℕ → ℝ) (g v : ℕ → Ω → EuclideanSpace ℝ ι)
    (θ₀ : Ω → EuclideanSpace ℝ ι) (t : ℕ) (ω : Ω) : diagPrecondIter η β g v θ₀ t ω = match t with
      | 0 => θ₀ ω
      | s + 1 => diagPrecondStep (η s) (adamMomentumSeq β g s ω) (v s ω)
          (diagPrecondIter η β g v θ₀ s ω) := by cases t <;> rfl

@[simp, grind =]
theorem diagPrecondIter_zero {Ω ι : Type*} (η β : ℕ → ℝ) (g v : ℕ → Ω → EuclideanSpace ℝ ι)
    (θ₀ : Ω → EuclideanSpace ℝ ι) (ω : Ω) : diagPrecondIter η β g v θ₀ 0 ω = θ₀ ω := by rfl

@[simp, grind =]
theorem diagPrecondIter_succ {Ω ι : Type*} (η β : ℕ → ℝ) (g v : ℕ → Ω → EuclideanSpace ℝ ι)
    (θ₀ : Ω → EuclideanSpace ℝ ι) (t : ℕ) (ω : Ω) : diagPrecondIter η β g v θ₀ (t + 1) ω =
      diagPrecondStep (η t) (adamMomentumSeq β g t ω) (v t ω)
        (diagPrecondIter η β g v θ₀ t ω) := by rfl

/-- Since `adamMomentumSeq β g 0 ω = 0`, the first iterate equals `θ₀ ω`. -/
theorem diagPrecondIter_one {Ω ι : Type*} (η β : ℕ → ℝ) (g v : ℕ → Ω → EuclideanSpace ℝ ι)
    (θ₀ : Ω → EuclideanSpace ℝ ι) (ω : Ω) : diagPrecondIter η β g v θ₀ 1 ω = θ₀ ω := by
  ext j; simp

/-- First-moment bias-corrected step-size schedule `η t / (1 - β₁ ^ t)`. -/
def biasCorrectedStepSeq (β₁ : ℝ) (η : ℕ → ℝ) (t : ℕ) : ℝ := η t / (1 - β₁ ^ t)

/-- Definitional unfolding of `Optimization.biasCorrectedStepSeq`. -/
theorem biasCorrectedStepSeq_def (β₁ : ℝ) (η : ℕ → ℝ) :
    biasCorrectedStepSeq β₁ η = fun t ↦ η t / (1 - β₁ ^ t) := by rfl

@[simp, grind =]
theorem biasCorrectedStepSeq_apply (β₁ : ℝ) (η : ℕ → ℝ) (t : ℕ) :
    biasCorrectedStepSeq β₁ η t = η t / (1 - β₁ ^ t) := by rfl

/-- At `t = 1`, `biasCorrectedStepSeq β₁ η 1 = η 1 / (1 - β₁)`. -/
theorem biasCorrectedStepSeq_one (β₁ : ℝ) (η : ℕ → ℝ) :
    biasCorrectedStepSeq β₁ η 1 = η 1 / (1 - β₁) := by simp

/-- Positivity of `biasCorrectedStepSeq` for `0 ≤ β₁ < 1`, `1 ≤ t`, and `0 < η t`. -/
theorem biasCorrectedStepSeq_pos {β₁ : ℝ} {η : ℕ → ℝ} (hβ₀ : 0 ≤ β₁) (hβ₁ : β₁ < 1)
    {t : ℕ} (ht : 1 ≤ t) (hη : 0 < η t) : 0 < biasCorrectedStepSeq β₁ η t :=
  div_pos hη (sub_pos.mpr (pow_lt_one₀ hβ₀ hβ₁ (by omega)))

/-- Lower comparison `η t ≤ biasCorrectedStepSeq β₁ η t` for `0 ≤ β₁ < 1`, `1 ≤ t`, `0 ≤ η t`. -/
theorem le_biasCorrectedStepSeq {β₁ : ℝ} {η : ℕ → ℝ} (hβ₀ : 0 ≤ β₁) (hβ₁ : β₁ < 1)
    {t : ℕ} (ht : 1 ≤ t) (hη : 0 ≤ η t) : η t ≤ biasCorrectedStepSeq β₁ η t :=
  le_div_self hη (sub_pos.mpr (pow_lt_one₀ hβ₀ hβ₁ (by omega))) (sub_le_self 1 (pow_nonneg hβ₀ t))

/-- Upper comparison `biasCorrectedStepSeq β₁ η t ≤ η t / (1 - β₁)`. -/
theorem biasCorrectedStepSeq_le {β₁ : ℝ} {η : ℕ → ℝ} (hβ₀ : 0 ≤ β₁) (hβ₁ : β₁ < 1)
    {t : ℕ} (ht : 1 ≤ t) (hη : 0 ≤ η t) : biasCorrectedStepSeq β₁ η t ≤ η t / (1 - β₁) :=
  div_le_div_of_nonneg_left hη (sub_pos.mpr hβ₁)
    (sub_le_sub_left (pow_le_of_le_one hβ₀ hβ₁.le (by omega)) 1)

/-- Monotonicity preservation for the bias-corrected step-size schedule when `2 ≤ t`. -/
theorem div_biasCorrectedStepSeq_mono {β₁ : ℝ} {η : ℕ → ℝ} (hβ₀ : 0 ≤ β₁) (hβ₁ : β₁ < 1)
    {t : ℕ} (ht : 2 ≤ t) {v_prev v_curr : ℝ} (hv_prev : 0 ≤ v_prev)
    (hη_prev : 0 < η (t - 1)) (hmono : v_prev / η (t - 1) ≤ v_curr / η t) :
    v_prev / biasCorrectedStepSeq β₁ η (t - 1) ≤ v_curr / biasCorrectedStepSeq β₁ η t := by
  have hpos_curr : 0 < 1 - β₁ ^ t := sub_pos.mpr (pow_lt_one₀ hβ₀ hβ₁ (by omega))
  have hle_den : 1 - β₁ ^ (t - 1) ≤ 1 - β₁ ^ t :=
    sub_le_sub_left (pow_le_pow_of_le_one hβ₀ hβ₁.le (by omega)) 1
  simp only [biasCorrectedStepSeq_apply]
  rw [div_div_eq_mul_div, div_div_eq_mul_div, mul_comm v_prev, mul_comm v_curr, mul_div_assoc,
    mul_div_assoc]
  exact mul_le_mul hle_den hmono (div_nonneg hv_prev hη_prev.le) hpos_curr.le

end Recurrences

section PathwiseBounds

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

/-- Euclidean norm bound on `adamMomentumSeq` under `0 ≤ β s ≤ 1` and `‖g s ω‖ ≤ G`. -/
theorem norm_adamMomentumSeq_le {Ω ι : Type*} [Fintype ι] (β : ℕ → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ ι) (t : ℕ) (ω : Ω) {G : ℝ} (hG : 0 ≤ G)
    (hβ : ∀ s, 1 ≤ s → s ≤ t → 0 ≤ β s ∧ β s ≤ 1)
    (hg : ∀ s, 1 ≤ s → s ≤ t → ‖g s ω‖ ≤ G) : ‖adamMomentumSeq β g t ω‖ ≤ G := by
  induction t with
  | zero => simpa only [adamMomentumSeq_zero, norm_zero] using hG
  | succ t ih =>
    obtain ⟨hβ0, hβ1⟩ := hβ (t + 1) (by omega) le_rfl
    have hprev := ih (fun s hs1 _ ↦ hβ s hs1 (by omega)) (fun s hs1 _ ↦ hg s hs1 (by omega))
    have hcur := hg (t + 1) (by omega) le_rfl
    rw [adamMomentumSeq_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hβ0,
      abs_of_nonneg (sub_nonneg.mpr hβ1)]
    nlinarith

/-- Coordinatewise bound on `adamMomentumSeq` under the Euclidean norm bound `‖g s ω‖ ≤ G`. -/
theorem abs_adamMomentumSeq_apply_le {Ω ι : Type*} [Fintype ι] (β : ℕ → ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ ι) (t : ℕ) (ω : Ω) (j : ι) {G : ℝ} (hG : 0 ≤ G)
    (hβ : ∀ s, 1 ≤ s → s ≤ t → 0 ≤ β s ∧ β s ≤ 1)
    (hg : ∀ s, 1 ≤ s → s ≤ t → ‖g s ω‖ ≤ G) : |adamMomentumSeq β g t ω j| ≤ G :=
  abs_coord_le_of_norm_le (norm_adamMomentumSeq_le β g t ω hG hβ hg) j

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
    have h1 := mul_le_mul (hβ_le s) hα_sq (sq_nonneg _) hβ_max_nn
    have h2 := mul_le_of_le_one_left (sq_nonneg (α (s + 1) * g (s + 1) ω j))
      (by linarith [hβ0 s] : 1 - β (s + 1) ≤ 1)
    linarith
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

/-- Discounted momentum sum bound for `0 ≤ β s ≤ β_max < 1` and nonincreasing effective step
sizes `η t / v t ω j`. -/
theorem sum_sq_diagPrecond_momentum_le {Ω ι : Type*} [Fintype ι] (β : ℕ → ℝ)
    (g v : ℕ → Ω → EuclideanSpace ℝ ι) (η : ℕ → ℝ) {β_max c_min : ℝ}
    (hβ0 : ∀ s, 1 ≤ s → 0 ≤ β s) (hβ_le : ∀ s, 1 ≤ s → β s ≤ β_max) (hβ_lt : β_max < 1)
    (hc_min : 0 < c_min) (hη_pos : ∀ t, 1 ≤ t → 0 < η t)
    (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j)
    (hmono : ∀ t, 2 ≤ t → ∀ ω j, v (t - 1) ω j / η (t - 1) ≤ v t ω j / η t)
    (T : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * adamMomentumSeq β g t ω j / v t ω j) ^ 2 ≤
      (1 / (1 - β_max) ^ 2) * ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 := by
  obtain ⟨hα_nn, hα_anti⟩ := inv_div_anti_of_div_mono hc_min hη_pos
    (fun t ht j ↦ hv_lo t ht ω j) (fun t ht j ↦ hmono t ht ω j)
  have h1β : 0 < 1 - β_max := sub_pos.mpr hβ_lt
  have hβ_max_nn : 0 ≤ β_max := (hβ0 1 le_rfl).trans (hβ_le 1 le_rfl)
  have hsum : ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * adamMomentumSeq β g t ω j / v t ω j) ^ 2 ≤
      (1 / (1 - β_max)) * ∑ t ∈ Finset.Icc 1 T, ∑ j : ι, (η t * g t ω j / v t ω j) ^ 2 := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.Icc 1 T), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simpa only [mul_div_assoc', div_mul_eq_mul_div] using
      sum_sq_adamMomentumSeq_coord_le β g (fun t ↦ η t / v t ω j)
        (fun s ↦ hβ0 (s + 1) (by omega)) (fun s ↦ hβ_le (s + 1) (by omega)) hβ_lt
        (fun t ht ↦ hα_nn t ht j) (fun t ht ↦ hα_anti t ht j) T ω j
  have hinv_le : 1 / (1 - β_max) ≤ 1 / (1 - β_max) ^ 2 := by
    rw [sq, div_le_div_iff₀ h1β (mul_pos h1β h1β)]; nlinarith
  exact hsum.trans (mul_le_mul_of_nonneg_right hinv_le
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Harmonic sum logarithmic bound `∑ t ∈ Icc 1 T, 1 / t ≤ 1 + Real.log T` for `1 ≤ T`. -/
theorem sum_inv_nat_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.Icc 1 T, (1 : ℝ) / (t : ℝ) ≤ 1 + Real.log (T : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hT
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (1 + (n + 1)) = insert (n + 2) (Finset.Icc 1 (1 + n)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hpos1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hpos2 hpos1)
    rw [Real.log_div hpos2.ne' hpos1.ne'] at hlog
    have h1 : 1 - (((n : ℝ) + 2) / ((n : ℝ) + 1))⁻¹ = 1 / ((n : ℝ) + 2) := by
      field_simp [hpos1.ne', hpos2.ne']; ring
    have ih' := ih (by omega)
    rw [show ((1 + n : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring] at ih'
    rw [show ((1 + (n + 1) : ℕ) : ℝ) = (n : ℝ) + 2 by push_cast; ring]; push_cast; linarith

/-- Telescoping `ℓ₁` variation bound for nonincreasing effective step sizes `η t / v t ω j`. -/
theorem sum_effectiveStep_l1_le {Ω ι : Type*} [Fintype ι] (η : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ ι) {c_min : ℝ} (hc_min : 0 < c_min)
    (hη_pos : ∀ t, 1 ≤ t → 0 < η t) (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j)
    (hmono : ∀ t, 2 ≤ t → ∀ ω j, v (t - 1) ω j / η (t - 1) ≤ v t ω j / η t)
    (T : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, |η t / v t ω j - η (t - 1) / v (t - 1) ω j| ≤
      (Fintype.card ι : ℝ) * (η 1 / c_min) := by
  obtain ⟨hα_nn, hα_anti⟩ := inv_div_anti_of_div_mono hc_min hη_pos
    (fun t ht j ↦ hv_lo t ht ω j) (fun t ht j ↦ hmono t ht ω j)
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have htel : ∀ n : ℕ, ∑ t ∈ Finset.Icc 2 (n + 1), |η t / v t ω j - η (t - 1) / v (t - 1) ω j| =
      η 1 / v 1 ω j - η (n + 1) / v (n + 1) ω j := by
    intro n; induction n with
    | zero => simp
    | succ n ihn =>
      have hIcc : Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ihn, show n + 2 - 1 = n + 1 by omega,
        abs_of_nonpos (sub_nonpos.mpr (hα_anti (n + 1) (by omega) j))]; ring
  have h1_le := div_le_div_of_nonneg_left (hη_pos 1 le_rfl).le hc_min (hv_lo 1 le_rfl ω j)
  cases T with
  | zero =>
    simp only [show Finset.Icc 2 0 = ∅ from rfl, Finset.sum_empty]
    exact div_nonneg (hη_pos 1 le_rfl).le hc_min.le
  | succ n => rw [htel n]; linarith [hα_nn (n + 1) (by omega) j]

/-- Telescoping `ℓ₂²` variation bound for nonincreasing effective step sizes `η t / v t ω j`. -/
theorem sum_effectiveStep_l2_sq_le {Ω ι : Type*} [Fintype ι] (η : ℕ → ℝ)
    (v : ℕ → Ω → EuclideanSpace ℝ ι) {c_min : ℝ} (hc_min : 0 < c_min)
    (hη_pos : ∀ t, 1 ≤ t → 0 < η t) (hv_lo : ∀ t, 1 ≤ t → ∀ ω j, c_min ≤ v t ω j)
    (hmono : ∀ t, 2 ≤ t → ∀ ω j, v (t - 1) ω j / η (t - 1) ≤ v t ω j / η t)
    (T : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.Icc 2 T, ∑ j : ι, (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2 ≤
      (Fintype.card ι : ℝ) * (η 1 / c_min) ^ 2 := by
  obtain ⟨hα_nn, hα_anti⟩ := inv_div_anti_of_div_mono hc_min hη_pos
    (fun t ht j ↦ hv_lo t ht ω j) (fun t ht j ↦ hmono t ht ω j)
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
  have htel : ∀ n : ℕ, ∑ t ∈ Finset.Icc 2 (n + 1), (η t / v t ω j - η (t - 1) / v (t - 1) ω j) ^ 2 ≤
      (η 1 / v 1 ω j) ^ 2 - (η (n + 1) / v (n + 1) ω j) ^ 2 := by
    intro n; induction n with
    | zero => simp
    | succ n ihn =>
      have hIcc : Finset.Icc 2 (n + 2) = insert (n + 2) (Finset.Icc 2 (n + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), show n + 2 - 1 = n + 1 by omega]
      nlinarith [mul_nonneg (hα_nn (n + 2) (by omega) j)
        (sub_nonneg.mpr (hα_anti (n + 1) (by omega) j))]
  have h1_sq : (η 1 / v 1 ω j) ^ 2 ≤ (η 1 / c_min) ^ 2 :=
    pow_le_pow_left₀ (hα_nn 1 le_rfl j)
      (div_le_div_of_nonneg_left (hη_pos 1 le_rfl).le hc_min (hv_lo 1 le_rfl ω j)) 2
  cases T with
  | zero => simp only [show Finset.Icc 2 0 = ∅ from rfl, Finset.sum_empty]; positivity
  | succ n => exact (htel n).trans (by linarith [sq_nonneg (η (n + 1) / v (n + 1) ω j)])

end PathwiseBounds

section Constants

/-- Dimension- and horizon-independent quadratic-gradient constant `C₁`. -/
def adamDiagC₁ (L β_max : ℝ) : ℝ := L * (3 + 7 * β_max ^ 2 / (2 * (1 - β_max) ^ 3))

@[simp, grind =]
theorem adamDiagC₁_def (L β_max : ℝ) :
    adamDiagC₁ L β_max = L * (3 + 7 * β_max ^ 2 / (2 * (1 - β_max) ^ 3)) := by rfl

/-- Nonnegativity of `Optimization.adamDiagC₁` for `0 ≤ L` and `β_max < 1`. -/
theorem adamDiagC₁_nonneg {L β_max : ℝ} (hL : 0 ≤ L) (hβ : β_max < 1) : 0 ≤ adamDiagC₁ L β_max := by
  have : 0 ≤ 1 - β_max := (sub_pos.mpr hβ).le; rw [adamDiagC₁_def]; positivity

/-- Dimension- and horizon-independent causal `ℓ₁`-variation constant `C₂`. -/
def adamDiagC₂ (β_max G : ℝ) : ℝ := (2 - β_max) * G ^ 2 / (1 - β_max)

@[simp, grind =]
theorem adamDiagC₂_def (β_max G : ℝ) :
    adamDiagC₂ β_max G = (2 - β_max) * G ^ 2 / (1 - β_max) := by rfl

/-- Nonnegativity of `Optimization.adamDiagC₂` for `β_max < 1`. -/
theorem adamDiagC₂_nonneg {β_max G : ℝ} (hβ : β_max < 1) : 0 ≤ adamDiagC₂ β_max G := by
  have : 0 ≤ 1 - β_max := (sub_pos.mpr hβ).le; have : 0 ≤ 2 - β_max := by linarith
  rw [adamDiagC₂_def]; positivity

/-- Dimension- and horizon-independent predictable `ℓ₁`-variation constant `C₂^pred`. -/
def adamDiagPredC₂ (β_max G : ℝ) : ℝ := β_max * G ^ 2 / (1 - β_max)

@[simp, grind =]
theorem adamDiagPredC₂_def (β_max G : ℝ) :
    adamDiagPredC₂ β_max G = β_max * G ^ 2 / (1 - β_max) := by rfl

/-- Nonnegativity of `Optimization.adamDiagPredC₂` for `0 ≤ β_max < 1`. -/
theorem adamDiagPredC₂_nonneg {β_max G : ℝ} (hβ₀ : 0 ≤ β_max) (hβ₁ : β_max < 1) :
    0 ≤ adamDiagPredC₂ β_max G := by
  have : 0 ≤ 1 - β_max := (sub_pos.mpr hβ₁).le; rw [adamDiagPredC₂_def]; positivity

/-- Dimension- and horizon-independent `ℓ₂²`-variation constant `C₃`. -/
def adamDiagC₃ (L β_max G : ℝ) : ℝ := 3 * L * β_max ^ 2 * G ^ 2 / (1 - β_max) ^ 2

@[simp, grind =]
theorem adamDiagC₃_def (L β_max G : ℝ) :
    adamDiagC₃ L β_max G = 3 * L * β_max ^ 2 * G ^ 2 / (1 - β_max) ^ 2 := by rfl

/-- Nonnegativity of `Optimization.adamDiagC₃` for `0 ≤ L`. -/
theorem adamDiagC₃_nonneg {L β_max G : ℝ} (hL : 0 ≤ L) : 0 ≤ adamDiagC₃ L β_max G := by
  rw [adamDiagC₃_def]; positivity

/-- Dimension- and horizon-independent causal initial/step-1 constant `C₄`. -/
def adamDiagInitBound {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (J : EuclideanSpace ℝ ι → ℝ) (θ₀ : Ω → EuclideanSpace ℝ ι)
    (J_min β_max c_min G η₁ : ℝ) : ℝ :=
  (∫ ω, (J (θ₀ ω) - J_min) ∂μ) + (2 / (1 - β_max)) * G ^ 2 * (η₁ / c_min)

@[simp, grind =]
theorem adamDiagInitBound_def {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (J : EuclideanSpace ℝ ι → ℝ) (θ₀ : Ω → EuclideanSpace ℝ ι) (J_min β_max c_min G η₁ : ℝ) :
    adamDiagInitBound μ J θ₀ J_min β_max c_min G η₁ =
      (∫ ω, (J (θ₀ ω) - J_min) ∂μ) + (2 / (1 - β_max)) * G ^ 2 * (η₁ / c_min) := by rfl

/-- Dimension- and horizon-independent predictable initial constant `C₄^pred`. -/
def adamDiagPredInitBound {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (J : EuclideanSpace ℝ ι → ℝ) (θ₀ : Ω → EuclideanSpace ℝ ι)
    (J_min β_max c_min G η₁ : ℝ) : ℝ :=
  (∫ ω, (J (θ₀ ω) - J_min) ∂μ) + (2 * β_max / (1 - β_max)) * G ^ 2 * (η₁ / c_min)

@[simp, grind =]
theorem adamDiagPredInitBound_def {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (J : EuclideanSpace ℝ ι → ℝ) (θ₀ : Ω → EuclideanSpace ℝ ι) (J_min β_max c_min G η₁ : ℝ) :
    adamDiagPredInitBound μ J θ₀ J_min β_max c_min G η₁ =
      (∫ ω, (J (θ₀ ω) - J_min) ∂μ) + (2 * β_max / (1 - β_max)) * G ^ 2 * (η₁ / c_min) := by rfl

/-- Dimension- and horizon-independent constant `C₁'` in the `O(log T / √T)` rate bound. -/
def adamCorC₁ (L β_max c_min η₀ : ℝ) : ℝ := adamDiagC₁ L β_max / (η₀ * c_min ^ 2)

@[simp, grind =]
theorem adamCorC₁_def (L β_max c_min η₀ : ℝ) :
    adamCorC₁ L β_max c_min η₀ = adamDiagC₁ L β_max / (η₀ * c_min ^ 2) := by rfl

/-- Dimension- and horizon-independent constant `C₂'` in the `O(log T / √T)` rate bound. -/
def adamCorC₂ (β_max c_min G η₀ : ℝ) : ℝ := adamDiagC₂ β_max G / (η₀ * c_min)

@[simp, grind =]
theorem adamCorC₂_def (β_max c_min G η₀ : ℝ) :
    adamCorC₂ β_max c_min G η₀ = adamDiagC₂ β_max G / (η₀ * c_min) := by rfl

/-- Dimension- and horizon-independent constant `C₃'` in the `O(log T / √T)` rate bound. -/
def adamCorC₃ (L β_max c_min G η₀ : ℝ) : ℝ := adamDiagC₃ L β_max G / (η₀ * c_min ^ 2)

@[simp, grind =]
theorem adamCorC₃_def (L β_max c_min G η₀ : ℝ) :
    adamCorC₃ L β_max c_min G η₀ = adamDiagC₃ L β_max G / (η₀ * c_min ^ 2) := by rfl

/-- Horizon-independent initial constant `C₄'` in the `O(log T / √T)` rate bound. -/
def adamCorC₄ {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (J : EuclideanSpace ℝ ι → ℝ) (θ₀ : Ω → EuclideanSpace ℝ ι)
    (J_min β_max c_min G η₀ : ℝ) : ℝ :=
  adamDiagInitBound μ J θ₀ J_min β_max c_min G η₀ / η₀

@[simp, grind =]
theorem adamCorC₄_def {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (J : EuclideanSpace ℝ ι → ℝ) (θ₀ : Ω → EuclideanSpace ℝ ι) (J_min β_max c_min G η₀ : ℝ) :
    adamCorC₄ μ J θ₀ J_min β_max c_min G η₀ =
      adamDiagInitBound μ J θ₀ J_min β_max c_min G η₀ / η₀ := by rfl

end Constants

section SmoothnessAndNoise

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
      | zero => exact measurable_const
      | succ s ihs =>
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
  have hmul := mul_le_mul_of_nonneg_left hsqrt (one_div_nonneg.mpr hc_min.le)
  linarith [Finset.abs_sum_le_sum_abs (fun j ↦ a j * b j / v j) Finset.univ,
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
  have hgj := abs_coord_le_of_norm_le (hg_bd ω) j
  have hgrj := abs_coord_le_of_norm_le (hgrad_bd ω) j
  exact div_le_div₀ (mul_nonneg hG (mul_nonneg zero_le_two hG))
    (mul_le_mul hgrj (by linarith [abs_sub (g ω j) (gradJ (θ ω) j)]) (abs_nonneg _) hG)
    hc_min (hu_lo ω j)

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

/-- Independence-based weighted gradient noise orthogonality under `(θ, u) ⟂ᵢ[μ] (g - gradJ ∘ θ)`
and coordinatewise zero-mean noise. -/
theorem integral_sum_grad_mul_noise_div_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {gradJ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hgrad_meas : Measurable gradJ)
    {θ g u : Ω → EuclideanSpace ℝ ι} (hθ_meas : Measurable θ) (hg_meas : Measurable g)
    (hu_meas : Measurable u)
    (hIndep : IndepFun (fun ω ↦ (θ ω, u ω)) (fun ω ↦ g ω - gradJ (θ ω)) μ)
    {c_min G : ℝ} (hc_min : 0 < c_min) (hG : 0 ≤ G)
    (hu_lo : ∀ ω j, c_min ≤ u ω j) (hgrad_bd : ∀ ω, ‖gradJ (θ ω)‖ ≤ G)
    (hg_bd : ∀ ω, ‖g ω‖ ≤ G) (hMean : ∀ j, ∫ ω, (g ω j - gradJ (θ ω) j) ∂μ = 0) :
    ∫ ω, ∑ j : ι, gradJ (θ ω) j * (g ω j - gradJ (θ ω) j) / u ω j ∂μ = 0 := by
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_grad_mul_noise_div_coord hgrad_meas
    hθ_meas hg_meas hu_meas hc_min hG hu_lo hgrad_bd hg_bd j]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let φ : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → ℝ := fun p ↦ gradJ p.1 j / p.2 j
  let ψ : EuclideanSpace ℝ ι → ℝ := fun q ↦ q j
  have hφ : Measurable φ := ((measurable_coord hgrad_meas j).comp measurable_fst).div
    ((measurable_coord measurable_id j).comp measurable_snd)
  have hψ : Measurable ψ := measurable_coord measurable_id j
  have hprod : (fun ω ↦ gradJ (θ ω) j * (g ω j - gradJ (θ ω) j) / u ω j) =
      fun ω ↦ φ (θ ω, u ω) * ψ (g ω - gradJ (θ ω)) := by
    ext ω; simp only [φ, ψ, PiLp.sub_apply]; ring
  rw [hprod, hIndep.integral_fun_comp_mul_comp (hθ_meas.prodMk hu_meas).aemeasurable
    (hg_meas.sub (hgrad_meas.comp hθ_meas)).aemeasurable
    hφ.aestronglyMeasurable hψ.aestronglyMeasurable]
  simp only [ψ, PiLp.sub_apply, hMean j, mul_zero]

/-- Causal noise decomposition: when `(θ_t, v_prev)` is independent of zero-mean noise
`g_t - gradJ ∘ θ_t`, comparing `η_t / v_t` against `η_prev / v_prev` bounds the expected weighted
noise inner product by `2 * G^2` times the expected `ℓ₁` effective step-size variation. -/
theorem integral_sum_grad_mul_noise_causal_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {gradJ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hgrad_meas : Measurable gradJ)
    {θ_t v_prev v_t g_t : Ω → EuclideanSpace ℝ ι}
    (hθ_meas : Measurable θ_t) (hv_prev_meas : Measurable v_prev)
    (hv_t_meas : Measurable v_t) (hg_meas : Measurable g_t)
    (hIndep : IndepFun (fun ω ↦ (θ_t ω, v_prev ω)) (fun ω ↦ g_t ω - gradJ (θ_t ω)) μ)
    {η_prev η_t c_min G : ℝ} (hη_prev : 0 < η_prev) (hη_t : 0 < η_t)
    (hc_min : 0 < c_min) (hG : 0 ≤ G)
    (hv_prev_lo : ∀ ω j, c_min ≤ v_prev ω j) (hv_t_lo : ∀ ω j, c_min ≤ v_t ω j)
    (hgrad_bd : ∀ ω, ‖gradJ (θ_t ω)‖ ≤ G) (hg_bd : ∀ ω, ‖g_t ω‖ ≤ G)
    (hMean : ∀ j, ∫ ω, (g_t ω j - gradJ (θ_t ω) j) ∂μ = 0) :
    ∫ ω, -η_t * ∑ j : ι, gradJ (θ_t ω) j * (g_t ω j - gradJ (θ_t ω) j) / v_t ω j ∂μ ≤
      2 * G ^ 2 * ∫ ω, ∑ j : ι, |η_t / v_t ω j - η_prev / v_prev ω j| ∂μ := by
  have hint_t : Integrable (fun ω ↦
      -η_t * ∑ j : ι, gradJ (θ_t ω) j * (g_t ω j - gradJ (θ_t ω) j) / v_t ω j) μ :=
    (integrable_finsetSum _ fun j _ ↦ integrable_grad_mul_noise_div_coord hgrad_meas hθ_meas
      hg_meas hv_t_meas hc_min hG hv_t_lo hgrad_bd hg_bd j).const_mul _
  have hint_prev : Integrable (fun ω ↦
      -η_prev * ∑ j : ι, gradJ (θ_t ω) j * (g_t ω j - gradJ (θ_t ω) j) / v_prev ω j) μ :=
    (integrable_finsetSum _ fun j _ ↦ integrable_grad_mul_noise_div_coord hgrad_meas hθ_meas
      hg_meas hv_prev_meas hc_min hG hv_prev_lo hgrad_bd hg_bd j).const_mul _
  have hint_abs : Integrable (fun ω ↦ ∑ j : ι, |η_t / v_t ω j - η_prev / v_prev ω j|) μ :=
    integrable_finsetSum _ fun j _ ↦ integrable_of_measurable_bounded
      (continuous_abs.measurable.comp ((measurable_const.div (measurable_coord hv_t_meas j)).sub
        (measurable_const.div (measurable_coord hv_prev_meas j))))
      (M := η_t / c_min + η_prev / c_min) fun ω ↦ by
        rw [abs_abs]; exact abs_inv_sub_inv_le hη_t hη_prev hc_min (hv_t_lo ω j) (hv_prev_lo ω j)
  have hzero_prev : ∫ ω, (-η_prev * ∑ j : ι,
      gradJ (θ_t ω) j * (g_t ω j - gradJ (θ_t ω) j) / v_prev ω j) ∂μ = 0 := by
    rw [integral_const_mul, integral_sum_grad_mul_noise_div_eq_zero hgrad_meas hθ_meas hg_meas
      hv_prev_meas hIndep hc_min hG hv_prev_lo hgrad_bd hg_bd hMean, mul_zero]
  have hpt : ∀ ω, (-η_t * ∑ j : ι, gradJ (θ_t ω) j * (g_t ω j - gradJ (θ_t ω) j) / v_t ω j) -
      (-η_prev * ∑ j : ι, gradJ (θ_t ω) j * (g_t ω j - gradJ (θ_t ω) j) / v_prev ω j) ≤
      2 * G ^ 2 * ∑ j : ι, |η_t / v_t ω j - η_prev / v_prev ω j| := fun ω ↦ by
    have heq : (-η_t * ∑ j : ι, gradJ (θ_t ω) j * (g_t ω j - gradJ (θ_t ω) j) / v_t ω j) -
        (-η_prev * ∑ j : ι, gradJ (θ_t ω) j * (g_t ω j - gradJ (θ_t ω) j) / v_prev ω j) =
        ∑ j : ι, -(η_t / v_t ω j - η_prev / v_prev ω j) *
          (gradJ (θ_t ω) j * (g_t ω j - gradJ (θ_t ω) j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]; refine (Finset.sum_le_sum fun j _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm
    have hgj := abs_coord_le_of_norm_le (hg_bd ω) j
    have hgrj := abs_coord_le_of_norm_le (hgrad_bd ω) j
    have hnoise : |g_t ω j - gradJ (θ_t ω) j| ≤ 2 * G := by
      linarith [abs_sub (g_t ω j) (gradJ (θ_t ω) j)]
    have hprod : |gradJ (θ_t ω) j * (g_t ω j - gradJ (θ_t ω) j)| ≤ 2 * G ^ 2 := by
      rw [abs_mul]; nlinarith [mul_le_mul hgrj hnoise (abs_nonneg _) hG]
    have h1 := le_abs_self (-(η_t / v_t ω j - η_prev / v_prev ω j) *
      (gradJ (θ_t ω) j * (g_t ω j - gradJ (θ_t ω) j)))
    rw [abs_mul, abs_neg] at h1
    linarith [mul_le_mul_of_nonneg_left hprod (abs_nonneg (η_t / v_t ω j - η_prev / v_prev ω j))]
  have hmono : ∫ ω, ((-η_t * ∑ j : ι, gradJ (θ_t ω) j * (g_t ω j - gradJ (θ_t ω) j) / v_t ω j) -
        (-η_prev * ∑ j : ι, gradJ (θ_t ω) j * (g_t ω j - gradJ (θ_t ω) j) / v_prev ω j)) ∂μ ≤
      ∫ ω, 2 * G ^ 2 * ∑ j : ι, |η_t / v_t ω j - η_prev / v_prev ω j| ∂μ :=
    integral_mono (hint_t.sub hint_prev) (hint_abs.const_mul (2 * G ^ 2)) hpt
  rw [integral_sub hint_t hint_prev, hzero_prev, sub_zero,
    integral_const_mul (2 * G ^ 2) (fun ω ↦ ∑ j : ι, |η_t / v_t ω j - η_prev / v_prev ω j|)]
    at hmono
  exact hmono

end SmoothnessAndNoise

end Optimization

end
