module

public import PaperLib.Analysis.Complex.BlochCarleson.BlochMoebius
public import PaperLib.Analysis.Complex.BlochCarleson.HerglotzPoisson

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Dyadic Herglotz Stage Approximations and Difference Bounds

Constructs the generation-`n` dyadic Herglotz approximation `Complex.dyadicHerglotzStage` and the
level differences `Complex.dyadicHerglotzDiff` of a real dyadic martingale `S`, and establishes
paired martingale cancellation, uniform compact value and derivative decay
(`Complex.norm_dyadicHerglotzDiff_le`, `Complex.norm_deriv_dyadicHerglotzDiff_le`), the
dyadic interval real-part integral bound `Complex.abs_re_integral_dyadicHerglotzDiff_le`, and the
generation-`m` stage derivative bound `Complex.norm_deriv_dyadicHerglotzStage_le`.

## Main declarations

* `Complex.dyadicHerglotzStage`, `Complex.dyadicHerglotzStage_def`,
  `Complex.dyadicHerglotzDiff`, `Complex.dyadicHerglotzDiff_def`,
  `Complex.dyadicHerglotzDiff_apply`: dyadic Herglotz approximations and stage differences.
* `Complex.hasDerivAt_dyadicHerglotzStage`, `Complex.differentiableOn_dyadicHerglotzStage`,
  `Complex.dyadicHerglotzDiff_eq_paired`, `Complex.deriv_dyadicHerglotzDiff_eq_paired`.
* `Complex.norm_dyadicHerglotzDiff_le`, `Complex.norm_deriv_dyadicHerglotzDiff_le`,
  `Complex.abs_re_integral_dyadicHerglotzDiff_le`, `Complex.norm_deriv_dyadicHerglotzStage_le`.
-/

@[expose] public section

namespace Complex

open Filter MeasureTheory Metric Set Topology
open scoped Real

section DyadicHerglotz

private lemma continuous_finset_sum_aux {X E : Type*} [TopologicalSpace X] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ℕ) {g : ℕ → X → E}
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous fun x ↦ ∑ i ∈ s, g i x := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma sum_range_two_mul {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N : ℕ) :
    ∑ j ∈ Finset.range (2 * N), f j = ∑ j ∈ Finset.range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      ih, Finset.sum_range_succ, add_assoc]

private lemma continuous_ivlIntegral_add_right {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    Continuous fun s : ℝ ↦ ∫ θ in a..b, f (θ + s) := by
  have hprim : Continuous fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, f t :=
    intervalIntegral.continuous_primitive (fun u v ↦ hf.intervalIntegrable (μ := volume) u v) 0
  have heq : (fun s : ℝ ↦ ∫ θ in a..b, f (θ + s)) =
      fun s : ℝ ↦ (∫ t in (0 : ℝ)..(b + s), f t) - ∫ t in (0 : ℝ)..(a + s), f t := by
    ext s
    rw [intervalIntegral.integral_comp_add_right f s,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable (μ := volume) 0 (a + s))
        (hf.intervalIntegrable (μ := volume) (a + s) (b + s))]
    ring
  rw [heq]
  exact (hprim.comp (continuous_const.add continuous_id)).sub
    (hprim.comp (continuous_const.add continuous_id))

private lemma continuous_ivlIntegral_add_left {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    Continuous fun θ : ℝ ↦ ∫ s in a..b, f (θ + s) := by
  simpa only [add_comm] using continuous_ivlIntegral_add_right hf a b

private lemma continuous_ivlIntegral_sub_right {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    Continuous fun φ : ℝ ↦ ∫ θ in a..b, f (θ - φ) := by
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (continuous_ivlIntegral_add_right hf a b).comp continuous_neg

private lemma sum_ivlIntegral_eq_ivlIntegral_sum (A : Finset ℕ) {g : ℕ → ℝ → ℝ} (u v : ℝ)
    (hg : ∀ j ∈ A, Continuous (g j)) :
    ∑ j ∈ A, (∫ s in u..v, g j s) = ∫ s in u..v, ∑ j ∈ A, g j s := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a₀ A ha₀ ih =>
    have hcA := continuous_finset_sum_aux A fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert ha₀]
    rw [ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj),
      ← intervalIntegral.integral_add
        ((hg a₀ (Finset.mem_insert_self a₀ A)).intervalIntegrable (μ := volume) u v)
        (hcA.intervalIntegrable (μ := volume) u v)]

private lemma sum_intervalIntegral_le_of_nonneg {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ t, 0 ≤ f t) (N : ℕ) :
    ∑ k ∈ Finset.range N,
      ∫ θ in (((2 * k : ℕ) : ℝ) / (2 * N : ℝ))..(((2 * k + 1 : ℕ) : ℝ) / (2 * N : ℝ)), f θ ≤
      ∫ θ in (0 : ℝ)..1, f θ := by
  have hstep : ∀ j ≤ N, ∑ k ∈ Finset.range j,
      ∫ θ in (((2 * k : ℕ) : ℝ) / (2 * N : ℝ))..(((2 * k + 1 : ℕ) : ℝ) / (2 * N : ℝ)), f θ ≤
      ∫ θ in (0 : ℝ)..(((2 * j : ℕ) : ℝ) / (2 * N : ℝ)), f θ := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [Finset.sum_range_succ]
      set p0 : ℝ := ((2 * j : ℕ) : ℝ) / (2 * N : ℝ)
      set p1 : ℝ := ((2 * j + 1 : ℕ) : ℝ) / (2 * N : ℝ)
      set p2 : ℝ := ((2 * (j + 1) : ℕ) : ℝ) / (2 * N : ℝ)
      have hp12 : p1 ≤ p2 := by dsimp [p1, p2]; gcongr; omega
      have hnonneg : 0 ≤ ∫ θ in p1..p2, f θ :=
        intervalIntegral.integral_nonneg hp12 fun θ _ ↦ hf_nn θ
      have hadj1 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) 0 p0)
        (hf_cont.intervalIntegrable (μ := volume) p0 p1)
      have hadj2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) 0 p1)
        (hf_cont.intervalIntegrable (μ := volume) p1 p2)
      linarith [ih (by omega)]
  rcases eq_or_ne N 0 with rfl | hN
  · rw [Finset.range_zero, Finset.sum_empty]
    exact intervalIntegral.integral_nonneg zero_le_one fun θ _ ↦ hf_nn θ
  · have h := hstep N le_rfl
    rwa [show ((2 * N : ℕ) : ℝ) / (2 * N : ℝ) = 1 by
      push_cast; exact div_self (by positivity)] at h

/-- Generation-`n` dyadic Herglotz approximation of a doubly-indexed real sequence `S`. -/
noncomputable def dyadicHerglotzStage (S : ℕ → ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (2 ^ n), (S n k : ℂ) *
    ∫ θ in ((k : ℝ) / (2 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n), herglotzTurn z θ

/-- Definitional unfolding of `Complex.dyadicHerglotzStage`. -/
lemma dyadicHerglotzStage_def (S : ℕ → ℕ → ℝ) (n : ℕ) (z : ℂ) :
    dyadicHerglotzStage S n z =
      ∑ k ∈ Finset.range (2 ^ n), (S n k : ℂ) *
        ∫ θ in ((k : ℝ) / (2 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n), herglotzTurn z θ :=
  rfl

/-- Successive difference `dyadicHerglotzStage S (n + 1) - dyadicHerglotzStage S n`. -/
noncomputable def dyadicHerglotzDiff (S : ℕ → ℕ → ℝ) (n : ℕ) : ℂ → ℂ :=
  dyadicHerglotzStage S (n + 1) - dyadicHerglotzStage S n

/-- Definitional unfolding of `Complex.dyadicHerglotzDiff`. -/
lemma dyadicHerglotzDiff_def (S : ℕ → ℕ → ℝ) (n : ℕ) :
    dyadicHerglotzDiff S n = dyadicHerglotzStage S (n + 1) - dyadicHerglotzStage S n := rfl

@[simp] lemma dyadicHerglotzDiff_apply (S : ℕ → ℕ → ℝ) (n : ℕ) (z : ℂ) :
    dyadicHerglotzDiff S n z =
      dyadicHerglotzStage S (n + 1) z - dyadicHerglotzStage S n z := rfl

lemma hasDerivAt_dyadicHerglotzStage (S : ℕ → ℕ → ℝ) (n : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (dyadicHerglotzStage S n)
      (∑ k ∈ Finset.range (2 ^ n), (S n k : ℂ) *
        ∫ θ in ((k : ℝ) / (2 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n),
          herglotzTurnDeriv z θ) z := by
  unfold dyadicHerglotzStage
  exact HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_integral_herglotzTurn _ _ hz).const_mul (S n k : ℂ)

lemma differentiableOn_dyadicHerglotzStage (S : ℕ → ℕ → ℝ) (n : ℕ) :
    DifferentiableOn ℂ (dyadicHerglotzStage S n) (ball (0 : ℂ) 1) := fun _ hz ↦
  (hasDerivAt_dyadicHerglotzStage S n hz).differentiableAt.differentiableWithinAt

private lemma paired_dyadic_integral_sum {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    (n : ℕ) {g : ℝ → ℂ} (hg : Continuous g) :
    (∑ k ∈ Finset.range (2 ^ (n + 1)), (S (n + 1) k : ℂ) *
        ∫ θ in ((k : ℝ) / (2 : ℝ) ^ (n + 1))..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)), g θ) -
      (∑ k ∈ Finset.range (2 ^ n), (S n k : ℂ) *
        ∫ θ in ((k : ℝ) / (2 : ℝ) ^ n)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n), g θ) =
      ∑ k ∈ Finset.range (2 ^ n), ((S (n + 1) (2 * k) - S n k : ℝ) : ℂ) *
        ∫ θ in (((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))..
          (((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)),
          (g θ - g (θ + (2 : ℝ)⁻¹ ^ (n + 1))) := by
  rw [show 2 ^ (n + 1) = 2 * 2 ^ n by ring, sum_range_two_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have havg := hM n k hk; simp only [smul_eq_mul] at havg
  have hright_c : S (n + 1) (2 * k + 1) - S n k = -(S (n + 1) (2 * k) - S n k) := by linarith
  set a0 : ℝ := ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
  set a1 : ℝ := ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
  set a2 : ℝ := ((2 * k + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
  set δ : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
  have ha0 : (k : ℝ) / (2 : ℝ) ^ n = a0 := by dsimp [a0]; push_cast; rw [pow_succ]; ring
  have ha2 : (((k + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ n = a2 := by dsimp [a2]; push_cast; rw [pow_succ]; ring
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable (μ := volume) a0 a1) (hg.intervalIntegrable (μ := volume) a1 a2)
  have hshift : ∫ θ in a1..a2, g θ = ∫ θ in a0..a1, g (θ + δ) := by
    have h := (intervalIntegral.integral_comp_add_right g δ (a := a0) (b := a1)).symm
    have h0 : a0 + δ = a1 := by dsimp [a0, a1, δ]; push_cast; rw [inv_pow]; ring
    have h1 : a1 + δ = a2 := by dsimp [a1, a2, δ]; push_cast; rw [inv_pow]; ring
    rwa [h0, h1] at h
  have hg_sh : Continuous fun θ : ℝ ↦ g (θ + δ) := hg.comp (continuous_id.add continuous_const)
  have hsub_int : (∫ θ in a0..a1, (g θ - g (θ + δ))) =
      (∫ θ in a0..a1, g θ) - ∫ θ in a0..a1, g (θ + δ) :=
    intervalIntegral.integral_sub (hg.intervalIntegrable (μ := volume) a0 a1)
      (hg_sh.intervalIntegrable (μ := volume) a0 a1)
  rw [ha0, ha2, ← hsplit, hshift, hsub_int]
  have hcast : ((S (n + 1) (2 * k + 1) : ℂ) - (S n k : ℂ)) =
      -((S (n + 1) (2 * k) - S n k : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sub, hright_c, Complex.ofReal_neg]
  calc (S (n + 1) (2 * k) : ℂ) * (∫ θ in a0..a1, g θ) +
          (S (n + 1) (2 * k + 1) : ℂ) * (∫ θ in a0..a1, g (θ + δ)) -
        (S n k : ℂ) * ((∫ θ in a0..a1, g θ) + ∫ θ in a0..a1, g (θ + δ))
      = ((S (n + 1) (2 * k) - S n k : ℝ) : ℂ) * (∫ θ in a0..a1, g θ) +
          ((S (n + 1) (2 * k + 1) : ℂ) - (S n k : ℂ)) * (∫ θ in a0..a1, g (θ + δ)) := by
            push_cast; ring
    _ = ((S (n + 1) (2 * k) - S n k : ℝ) : ℂ) *
          ((∫ θ in a0..a1, g θ) - ∫ θ in a0..a1, g (θ + δ)) := by rw [hcast]; ring

lemma dyadicHerglotzDiff_eq_paired {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    dyadicHerglotzDiff S n z =
      ∑ k ∈ Finset.range (2 ^ n), ((S (n + 1) (2 * k) - S n k : ℝ) : ℂ) *
        ∫ θ in (((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))..
          (((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)),
          (herglotzTurn z θ - herglotzTurn z (θ + (2 : ℝ)⁻¹ ^ (n + 1))) := by
  rw [dyadicHerglotzDiff_apply, dyadicHerglotzStage_def, dyadicHerglotzStage_def]
  exact paired_dyadic_integral_sum hM n (continuous_herglotzTurn hz)

lemma deriv_dyadicHerglotzDiff_eq_paired {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (dyadicHerglotzDiff S n) z =
      ∑ k ∈ Finset.range (2 ^ n), ((S (n + 1) (2 * k) - S n k : ℝ) : ℂ) *
        ∫ θ in (((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))..
          (((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)),
          (herglotzTurnDeriv z θ - herglotzTurnDeriv z (θ + (2 : ℝ)⁻¹ ^ (n + 1))) := by
  rw [dyadicHerglotzDiff_def, ((hasDerivAt_dyadicHerglotzStage S (n + 1) hz).sub
    (hasDerivAt_dyadicHerglotzStage S n hz)).deriv]
  exact paired_dyadic_integral_sum hM n (continuous_herglotzTurnDeriv hz)

lemma norm_dyadicHerglotzDiff_le {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    {C : ℝ} (hC : 0 ≤ C) (hadj : ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C)
    (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖dyadicHerglotzDiff S n z‖ ≤ Real.pi * C * (2 : ℝ)⁻¹ ^ n / (1 - ‖z‖) ^ 2 := by
  rw [dyadicHerglotzDiff_eq_paired hM n hz]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Finset.range (2 ^ n),
      ‖((S (n + 1) (2 * k) - S n k : ℝ) : ℂ) *
          ∫ θ in (((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))..
            (((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)),
            (herglotzTurn z θ - herglotzTurn z (θ + (2 : ℝ)⁻¹ ^ (n + 1)))‖ ≤
        (C / 2) * ((2 : ℝ)⁻¹ ^ (n + 1) *
          (4 * Real.pi * (2 : ℝ)⁻¹ ^ (n + 1) / (1 - ‖z‖) ^ 2)) := by
    intro k hk; rw [Finset.mem_range] at hk
    have hch := (hM.abs_child_sub_le hadj hk).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    set a0 : ℝ := ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
    set a1 : ℝ := ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
    have hab : a0 ≤ a1 := by dsimp [a0, a1]; gcongr; omega
    have hint_le : ‖∫ θ in a0..a1,
          (herglotzTurn z θ - herglotzTurn z (θ + (2 : ℝ)⁻¹ ^ (n + 1)))‖ ≤
        (2 : ℝ)⁻¹ ^ (n + 1) * (4 * Real.pi * (2 : ℝ)⁻¹ ^ (n + 1) / (1 - ‖z‖) ^ 2) := by
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a0) (b := a1)
        (C := 4 * Real.pi * (2 : ℝ)⁻¹ ^ (n + 1) / (1 - ‖z‖) ^ 2) fun θ _ ↦ by
          have hdiff := norm_herglotzTurn_sub_le hz θ (θ + (2 : ℝ)⁻¹ ^ (n + 1))
          rwa [show θ - (θ + (2 : ℝ)⁻¹ ^ (n + 1)) = -((2 : ℝ)⁻¹ ^ (n + 1)) by ring,
            abs_neg, abs_of_nonneg (by positivity)] at hdiff
      have hlen : |a1 - a0| = (2 : ℝ)⁻¹ ^ (n + 1) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hab)]; dsimp [a0, a1]; push_cast; rw [inv_pow]; ring
      rw [hlen, mul_comm] at hbd; exact hbd
    exact mul_le_mul hch hint_le (norm_nonneg _) (by linarith)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    pow_succ ((2 : ℝ)⁻¹)]
  have h2n : (2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  have heq : (2 : ℝ) ^ n * (C / 2 * ((2 : ℝ)⁻¹ ^ n * 2⁻¹ *
        (4 * Real.pi * ((2 : ℝ)⁻¹ ^ n * 2⁻¹) / (1 - ‖z‖) ^ 2))) =
      ((2 : ℝ) ^ n * (2 : ℝ)⁻¹ ^ n) *
        ((Real.pi * C / 2) * (2 : ℝ)⁻¹ ^ n / (1 - ‖z‖) ^ 2) := by ring
  rw [heq, h2n, one_mul]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith [mul_nonneg Real.pi_pos.le hC]) (by positivity)) (by positivity)

lemma norm_deriv_dyadicHerglotzDiff_le {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    {C : ℝ} (hC : 0 ≤ C) (hadj : ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C)
    (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (dyadicHerglotzDiff S n) z‖ ≤ 32 * Real.pi * C * (2 : ℝ)⁻¹ ^ n / (1 - ‖z‖) ^ 2 := by
  rw [deriv_dyadicHerglotzDiff_eq_paired hM n hz]
  set h : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
  have hh : 0 < h := by positivity
  let w : ℝ → ℝ := fun θ ↦ 8 * Real.pi * (‖unitCircleTurn θ - z‖ ^ 3)⁻¹
  have hw_cont : Continuous w := continuous_const.mul (Continuous.inv₀ (by fun_prop) fun θ ↦
    pow_ne_zero 3 (norm_ne_zero_iff.mpr (unitCircleTurn_sub_ne_zero hz θ)))
  have hw_nn : ∀ θ, 0 ≤ w θ := fun θ ↦ by positivity
  have hw_per : Function.Periodic w 1 := fun θ ↦ by simp only [w, unitCircleTurn_periodic]
  have hdiff_le : ∀ θ : ℝ, ‖herglotzTurnDeriv z θ - herglotzTurnDeriv z (θ + h)‖ ≤
      ∫ s in (0 : ℝ)..h, w (θ + s) := fun θ ↦ by
    let D' : ℝ → ℂ := fun t ↦
      2 * (2 * Real.pi * Complex.I * unitCircleTurn t) *
        (-z - unitCircleTurn t) / (unitCircleTurn t - z) ^ 3
    have hD'_cont : Continuous D' := Continuous.div (by fun_prop) (by fun_prop) fun t ↦
      pow_ne_zero 3 (unitCircleTurn_sub_ne_zero hz t)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (norm_deriv_herglotzTurnDeriv_le hz t).1)
      (hD'_cont.intervalIntegrable (μ := volume) θ (θ + h))
    rw [norm_sub_rev, ← hftc]
    have hle : (∫ t in θ..(θ + h), ‖D' t‖) ≤ ∫ t in θ..(θ + h), w t :=
      intervalIntegral.integral_mono_on (by linarith)
        (hD'_cont.norm.intervalIntegrable (μ := volume) θ (θ + h))
        (hw_cont.intervalIntegrable (μ := volume) θ (θ + h))
        fun t _ ↦ by
          dsimp only [D', w]
          simpa only [div_eq_mul_inv] using (norm_deriv_herglotzTurnDeriv_le hz t).2
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans (hle.trans_eq ?_)
    have hcomp := (intervalIntegral.integral_comp_add_left w θ (a := 0) (b := h)).symm
    rwa [add_zero] at hcomp
  have hterm : ∀ k ∈ Finset.range (2 ^ n),
      ‖((S (n + 1) (2 * k) - S n k : ℝ) : ℂ) *
          ∫ θ in (((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))..
            (((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)),
            (herglotzTurnDeriv z θ - herglotzTurnDeriv z (θ + h))‖ ≤
        (C / 2) * ∫ s in (0 : ℝ)..h,
          ∫ θ in (((2 * k : ℕ) : ℝ) / (2 * (2 ^ n : ℕ) : ℝ))..
            (((2 * k + 1 : ℕ) : ℝ) / (2 * (2 ^ n : ℕ) : ℝ)), w (θ + s) := by
    intro k hk; rw [Finset.mem_range] at hk
    have hch := (hM.abs_child_sub_le hadj hk).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    set a0 : ℝ := ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
    set a1 : ℝ := ((2 * k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
    have ha01 : a0 ≤ a1 := by dsimp [a0, a1]; gcongr; omega
    have hcont_d : Continuous fun θ ↦ herglotzTurnDeriv z θ - herglotzTurnDeriv z (θ + h) :=
      (continuous_herglotzTurnDeriv hz).sub
        ((continuous_herglotzTurnDeriv hz).comp (continuous_id.add continuous_const))
    have hcont_I := continuous_ivlIntegral_add_left hw_cont 0 h
    have hint1 : ‖∫ θ in a0..a1, (herglotzTurnDeriv z θ - herglotzTurnDeriv z (θ + h))‖ ≤
        ∫ θ in a0..a1, ∫ s in (0 : ℝ)..h, w (θ + s) :=
      (intervalIntegral.norm_integral_le_integral_norm ha01).trans
        (intervalIntegral.integral_mono_on ha01
          (hcont_d.norm.intervalIntegrable (μ := volume) a0 a1)
          (hcont_I.intervalIntegrable (μ := volume) a0 a1) fun θ _ ↦ hdiff_le θ)
    have hswap : ∫ θ in a0..a1, ∫ s in (0 : ℝ)..h, w (θ + s) =
        ∫ s in (0 : ℝ)..h, ∫ θ in a0..a1, w (θ + s) :=
      intervalIntegral_intervalIntegral_swap (F := fun θ s ↦ w (θ + s))
        (((hw_cont.comp (continuous_fst.add continuous_snd)).continuousOn.integrableOn_compact
          (μ := volume) (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
    have hden_eq : (2 : ℝ) ^ (n + 1) = (2 * (2 ^ n : ℕ) : ℝ) := by push_cast; rw [pow_succ]; ring
    rw [hswap] at hint1
    exact mul_le_mul hch (by simpa [a0, a1, hden_eq] using hint1) (norm_nonneg _) (by linarith)
  have hcont_g : ∀ k : ℕ, Continuous fun s : ℝ ↦
      ∫ θ in (((2 * k : ℕ) : ℝ) / (2 * (2 ^ n : ℕ) : ℝ))..
        (((2 * k + 1 : ℕ) : ℝ) / (2 * (2 ^ n : ℕ) : ℝ)), w (θ + s) :=
    fun k ↦ continuous_ivlIntegral_add_right hw_cont _ _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum, sum_ivlIntegral_eq_ivlIntegral_sum _ 0 h fun k _ ↦ hcont_g k]
  have hinner_le : ∀ s ∈ Icc (0 : ℝ) h,
      (∑ k ∈ Finset.range (2 ^ n),
        ∫ θ in (((2 * k : ℕ) : ℝ) / (2 * (2 ^ n : ℕ) : ℝ))..
          (((2 * k + 1 : ℕ) : ℝ) / (2 * (2 ^ n : ℕ) : ℝ)), w (θ + s)) ≤
        128 * Real.pi / (1 - ‖z‖) ^ 2 := by
    intro s _
    have hs1 := sum_intervalIntegral_le_of_nonneg
      (hw_cont.comp (continuous_id.add continuous_const)) (fun θ ↦ hw_nn (θ + s)) (2 ^ n)
    have hs2 : ∫ θ in (0 : ℝ)..1, w (θ + s) = ∫ θ in (0 : ℝ)..1, w θ := by
      rw [intervalIntegral.integral_comp_add_right w s, zero_add, add_comm 1 s,
        hw_per.intervalIntegral_add_eq s 0, zero_add]
    have hs3 : ∫ θ in (0 : ℝ)..1, w θ ≤ 128 * Real.pi / (1 - ‖z‖) ^ 2 := by
      dsimp [w]
      rw [intervalIntegral.integral_const_mul]
      have hc := mul_le_mul_of_nonneg_left (integral_inv_cube_unitCircleTurn_le hz)
        (by positivity : (0 : ℝ) ≤ 8 * Real.pi)
      linarith [show 8 * Real.pi * (16 / (1 - ‖z‖) ^ 2) = 128 * Real.pi / (1 - ‖z‖) ^ 2 by ring]
    exact hs1.trans (hs2.trans_le hs3)
  have hint_bd := intervalIntegral.integral_mono_on hh.le
    ((continuous_finset_sum_aux _ fun k _ ↦ hcont_g k).intervalIntegrable (μ := volume) 0 h)
    intervalIntegrable_const hinner_le
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_bd
  calc (C / 2) * ∫ s in (0 : ℝ)..h, _
      ≤ (C / 2) * (h * (128 * Real.pi / (1 - ‖z‖) ^ 2)) :=
        mul_le_mul_of_nonneg_left hint_bd (by linarith)
    _ = 32 * Real.pi * C * (2 : ℝ)⁻¹ ^ n / (1 - ‖z‖) ^ 2 := by
        dsimp [h]; rw [pow_succ]; ring

private lemma re_integral_dyadicHerglotzDiff_eq {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    {m k n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∫ φ in ((k : ℝ) / (2 : ℝ) ^ m)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m),
        (dyadicHerglotzDiff S n ((r : ℂ) * unitCircleTurn φ)).re) =
      ∑ j ∈ Finset.range (2 ^ n), (S (n + 1) (2 * j) - S n j) *
        ∫ θ in (((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))..
          (((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)),
          ((∫ φ in ((k : ℝ) / (2 : ℝ) ^ m)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m),
              poissonTurn r (θ - φ)) -
            ∫ φ in ((k : ℝ) / (2 : ℝ) ^ m)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m),
              poissonTurn r (θ + (2 : ℝ)⁻¹ ^ (n + 1) - φ)) := by
  set a : ℝ := (k : ℝ) / (2 : ℝ) ^ m
  set b : ℝ := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m
  set h : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
  have hp_cont := continuous_poissonTurn hr0.le hr1
  have hpt_re : ∀ φ : ℝ, (dyadicHerglotzDiff S n ((r : ℂ) * unitCircleTurn φ)).re =
      ∑ j ∈ Finset.range (2 ^ n), (S (n + 1) (2 * j) - S n j) *
        ∫ θ in (((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))..
          (((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)),
          (poissonTurn r (θ - φ) - poissonTurn r (θ + h - φ)) := fun φ ↦ by
    rw [dyadicHerglotzDiff_eq_paired hM n (r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ),
      Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcont_h : Continuous fun θ : ℝ ↦
        herglotzTurn ((r : ℂ) * unitCircleTurn φ) θ -
          herglotzTurn ((r : ℂ) * unitCircleTurn φ) (θ + h) :=
      (continuous_herglotzTurn (r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ)).sub
        ((continuous_herglotzTurn (r_mul_unitCircleTurn_mem_ball hr0.le hr1 φ)).comp
          (continuous_id.add continuous_const))
    rw [Complex.re_ofReal_mul]
    congr 1
    have hre_i := Complex.reCLM.intervalIntegral_comp_comm
      (hcont_h.intervalIntegrable (μ := volume)
        (((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)) (((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)))
    simp only [Complex.reCLM_apply] at hre_i
    dsimp only [h] at hre_i
    rw [← hre_i]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      simp only [Complex.sub_re, re_herglotzTurn_eq_poissonTurn]
      rfl
  simp_rw [hpt_re]
  have hcont_j : ∀ j : ℕ, Continuous fun φ : ℝ ↦ (S (n + 1) (2 * j) - S n j) *
      ∫ θ in (((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))..
        (((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)),
        (poissonTurn r (θ - φ) - poissonTurn r (θ + h - φ)) := fun j ↦ by
    refine continuous_const.mul ?_
    set p0 : ℝ := ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
    set p1 : ℝ := ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
    have hc_sub : ∀ φ : ℝ,
        ∫ θ in p0..p1, (poissonTurn r (θ - φ) - poissonTurn r (θ + h - φ)) =
          (∫ θ in p0..p1, poissonTurn r (θ - φ)) -
            ∫ θ in p0..p1, poissonTurn r (θ - (φ - h)) := fun φ ↦ by
      have h1 : Continuous fun θ : ℝ ↦ poissonTurn r (θ - φ) :=
        hp_cont.comp (continuous_id.sub continuous_const)
      have h2 : Continuous fun θ : ℝ ↦ poissonTurn r (θ + h - φ) :=
        hp_cont.comp ((continuous_id.add continuous_const).sub continuous_const)
      rw [intervalIntegral.integral_sub (h1.intervalIntegrable (μ := volume) p0 p1)
        (h2.intervalIntegrable (μ := volume) p0 p1)]
      congr 1
      exact intervalIntegral.integral_congr fun θ _ ↦ by rw [show θ + h - φ = θ - (φ - h) by ring]
    simp_rw [hc_sub]
    exact (continuous_ivlIntegral_sub_right hp_cont p0 p1).sub
      ((continuous_ivlIntegral_sub_right hp_cont p0 p1).comp
        (continuous_id.sub continuous_const))
  rw [← sum_ivlIntegral_eq_ivlIntegral_sum _ a b fun j _ ↦ hcont_j j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hK_cont : Continuous fun q : ℝ × ℝ ↦ poissonTurn r (q.2 - q.1) -
      poissonTurn r (q.2 + h - q.1) :=
    (hp_cont.comp (continuous_snd.sub continuous_fst)).sub
      (hp_cont.comp ((continuous_snd.add continuous_const).sub continuous_fst))
  rw [intervalIntegral_intervalIntegral_swap
    (F := fun φ θ ↦ poissonTurn r (θ - φ) - poissonTurn r (θ + h - φ))
    ((hK_cont.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hc1 : Continuous fun φ : ℝ ↦ poissonTurn r (θ - φ) :=
    hp_cont.comp (continuous_const.sub continuous_id)
  have hc2 : Continuous fun φ : ℝ ↦ poissonTurn r (θ + h - φ) :=
    hp_cont.comp (continuous_const.sub continuous_id)
  exact intervalIntegral.integral_sub (hc1.intervalIntegrable (μ := volume) a b)
    (hc2.intervalIntegrable (μ := volume) a b)

lemma abs_re_integral_dyadicHerglotzDiff_le {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    {C : ℝ} (hC : 0 ≤ C) (hadj : ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C)
    {m k n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    |(∫ φ in ((k : ℝ) / (2 : ℝ) ^ m)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m),
        (dyadicHerglotzDiff S n ((r : ℂ) * unitCircleTurn φ)).re)| ≤
      C * (2 : ℝ)⁻¹ ^ (n + 1) := by
  set a : ℝ := (k : ℝ) / (2 : ℝ) ^ m
  set b : ℝ := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m
  set h : ℝ := (2 : ℝ)⁻¹ ^ (n + 1)
  have hh : 0 < h := by positivity
  have hp_cont := continuous_poissonTurn hr0.le hr1
  have hp_nn := poissonTurn_nonneg hr0.le hr1
  have hp_per := poissonTurn_periodic r
  let ψ : ℝ → ℝ := fun θ ↦ ∫ φ in a..b, poissonTurn r (θ - φ)
  let W : ℝ → ℝ := fun t ↦ poissonTurn r (t - a) + poissonTurn r (t - b)
  have hW_cont : Continuous W :=
    (hp_cont.comp (continuous_id.sub continuous_const)).add
      (hp_cont.comp (continuous_id.sub continuous_const))
  have hW_nn : ∀ t, 0 ≤ W t := fun t ↦ add_nonneg (hp_nn _) (hp_nn _)
  have hW_per : Function.Periodic W 1 := fun t ↦ by
    dsimp [W]
    rw [show t + 1 - a = (t - a) + 1 by ring, show t + 1 - b = (t - b) + 1 by ring,
      hp_per _, hp_per _]
  have hW_int1 : ∫ t in (0 : ℝ)..1, W t = 2 := by
    have hc1 : Continuous fun t : ℝ ↦ poissonTurn r (t - a) :=
      hp_cont.comp (continuous_id.sub continuous_const)
    have hc2 : Continuous fun t : ℝ ↦ poissonTurn r (t - b) :=
      hp_cont.comp (continuous_id.sub continuous_const)
    dsimp [W]
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) 0 1)
      (hc2.intervalIntegrable (μ := volume) 0 1)]
    have hi : ∀ c : ℝ, ∫ t in (0 : ℝ)..1, poissonTurn r (t - c) = 1 := fun c ↦ by
      rw [intervalIntegral.integral_comp_sub_right (poissonTurn r) c, zero_sub,
        show 1 - c = -c + 1 by ring, hp_per.intervalIntegral_add_eq (-c) 0, zero_add,
        integral_poissonTurn_eq_one hr0 hr1]
    rw [hi a, hi b]; norm_num
  have hψ_cont : Continuous ψ := by
    have hc : Continuous fun t : ℝ ↦ ∫ φ in a..b, poissonTurn r (-(φ + (-t))) :=
      (continuous_ivlIntegral_add_right (hp_cont.comp continuous_neg) a b).comp continuous_neg
    refine hc.congr fun t ↦ intervalIntegral.integral_congr fun φ _ ↦ ?_
    congr 1; ring
  have hψ_diff : ∀ θ : ℝ, |ψ θ - ψ (θ + h)| ≤ ∫ s in (0 : ℝ)..h, W (θ + s) := fun θ ↦
    poisson_arc_conv_osc_le a b hr0 hr1 h hh.le θ
  rw [re_integral_dyadicHerglotzDiff_eq hM hr0 hr1]
  have hterm : ∀ j ∈ Finset.range (2 ^ n),
      |(S (n + 1) (2 * j) - S n j) *
          ∫ θ in (((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1))..
            (((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)), (ψ θ - ψ (θ + h))| ≤
        (C / 2) * ∫ s in (0 : ℝ)..h,
          ∫ θ in (((2 * j : ℕ) : ℝ) / (2 * (2 ^ n : ℕ) : ℝ))..
            (((2 * j + 1 : ℕ) : ℝ) / (2 * (2 ^ n : ℕ) : ℝ)), W (θ + s) := by
    intro j hj; rw [Finset.mem_range] at hj
    have hch := (hM.abs_child_sub_le hadj hj).1
    rw [abs_mul]
    set p0 : ℝ := ((2 * j : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
    set p1 : ℝ := ((2 * j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1)
    have hp01 : p0 ≤ p1 := by dsimp [p0, p1]; gcongr; omega
    have hcont_WI := continuous_ivlIntegral_add_left hW_cont 0 h
    have hint1 : |∫ θ in p0..p1, (ψ θ - ψ (θ + h))| ≤
        ∫ θ in p0..p1, ∫ s in (0 : ℝ)..h, W (θ + s) := by
      rw [← Real.norm_eq_abs]
      exact (intervalIntegral.norm_integral_le_integral_norm hp01).trans
        (intervalIntegral.integral_mono_on hp01
          ((hψ_cont.sub (hψ_cont.comp (continuous_id.add continuous_const))).norm.intervalIntegrable
            (μ := volume) p0 p1)
          (hcont_WI.intervalIntegrable (μ := volume) p0 p1)
          fun θ _ ↦ by simpa only [Real.norm_eq_abs] using hψ_diff θ)
    have hswap : ∫ θ in p0..p1, ∫ s in (0 : ℝ)..h, W (θ + s) =
        ∫ s in (0 : ℝ)..h, ∫ θ in p0..p1, W (θ + s) :=
      intervalIntegral_intervalIntegral_swap (F := fun θ s ↦ W (θ + s))
        (((hW_cont.comp (continuous_fst.add continuous_snd)).continuousOn.integrableOn_compact
          (μ := volume) (isCompact_uIcc.prod isCompact_uIcc)).mono_set
          (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
    have hden_eq : (2 : ℝ) ^ (n + 1) = (2 * (2 ^ n : ℕ) : ℝ) := by push_cast; rw [pow_succ]; ring
    rw [hswap] at hint1
    exact mul_le_mul hch (by simpa [p0, p1, hden_eq] using hint1) (abs_nonneg _) (by linarith)
  have hcont_g : ∀ j : ℕ, Continuous fun s : ℝ ↦
      ∫ θ in (((2 * j : ℕ) : ℝ) / (2 * (2 ^ n : ℕ) : ℝ))..
        (((2 * j + 1 : ℕ) : ℝ) / (2 * (2 ^ n : ℕ) : ℝ)), W (θ + s) :=
    fun j ↦ continuous_ivlIntegral_add_right hW_cont _ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum, sum_ivlIntegral_eq_ivlIntegral_sum _ 0 h fun j _ ↦ hcont_g j]
  have hinner_le : ∀ s ∈ Icc (0 : ℝ) h,
      (∑ j ∈ Finset.range (2 ^ n),
        ∫ θ in (((2 * j : ℕ) : ℝ) / (2 * (2 ^ n : ℕ) : ℝ))..
          (((2 * j + 1 : ℕ) : ℝ) / (2 * (2 ^ n : ℕ) : ℝ)), W (θ + s)) ≤ 2 := fun s _ ↦ by
    have hs1 := sum_intervalIntegral_le_of_nonneg
      (hW_cont.comp (continuous_id.add continuous_const)) (fun θ ↦ hW_nn (θ + s)) (2 ^ n)
    have hs2 : ∫ θ in (0 : ℝ)..1, W (θ + s) = 2 := by
      rw [intervalIntegral.integral_comp_add_right W s, zero_add, add_comm 1 s,
        hW_per.intervalIntegral_add_eq s 0, zero_add, hW_int1]
    exact hs1.trans_eq hs2
  have hint_bd := intervalIntegral.integral_mono_on hh.le
    ((continuous_finset_sum_aux _ fun j _ ↦ hcont_g j).intervalIntegrable (μ := volume) 0 h)
    intervalIntegrable_const hinner_le
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_bd
  calc (C / 2) * ∫ s in (0 : ℝ)..h, _
      ≤ (C / 2) * (h * 2) := mul_le_mul_of_nonneg_left hint_bd (by linarith)
    _ = C * (2 : ℝ)⁻¹ ^ (n + 1) := by dsimp [h]; ring

private lemma clog_add_one_le_five_mul_sqrt (d : ℕ) :
    ((Nat.clog 2 (d + 1) : ℝ) + 1) ≤ 5 * Real.sqrt (d + 1 : ℝ) := by
  set r := Nat.clog 2 (d + 1)
  rcases le_or_gt r 3 with hr | hr
  · have h1 : (1 : ℝ) ≤ Real.sqrt (d + 1 : ℝ) := by
      nth_rw 1 [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) d])
    have hr' : (r : ℝ) ≤ 3 := by exact_mod_cast hr
    linarith
  · have hgt : 2 ^ (r - 1) < d + 1 := (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega)
    have hpow_ge : (r + 1) ^ 2 ≤ 25 * 2 ^ (r - 1) := by
      have haux : ∀ j : ℕ, (j + 4 + 1) ^ 2 ≤ 25 * 2 ^ (j + 3) := fun j ↦ by
        induction j with
        | zero => norm_num
        | succ j ih =>
          have hlin : (j + 1 + 4 + 1) ^ 2 ≤ 2 * (j + 4 + 1) ^ 2 := by
            have hexp : (j + 1 + 4 + 1) ^ 2 = (j + 4 + 1) ^ 2 + 2 * (j + 4 + 1) + 1 := by ring
            have hge : 5 ≤ j + 4 + 1 := by omega
            nlinarith
          have h2 : 2 * (25 * 2 ^ (j + 3)) = 25 * 2 ^ (j + 1 + 3) := by rw [pow_succ]; ring
          linarith
      have hrm1 : r - 1 = (r - 4) + 3 := by omega
      have hrj : r = (r - 4) + 4 := by omega
      rw [hrm1, hrj]
      exact haux (r - 4)
    have hreal : ((r : ℝ) + 1) ^ 2 ≤ (5 * Real.sqrt (d + 1 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hcast : ((r : ℝ) + 1) ^ 2 ≤ 25 * (d + 1 : ℝ) := by
        exact_mod_cast hpow_ge.trans (Nat.mul_le_mul_left 25 hgt.le)
      linarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hreal

private lemma tsum_inv_rpow_three_halves_le :
    Summable (fun d : ℕ ↦ ((d + 1 : ℝ) ^ ((3 : ℝ) / 2))⁻¹) ∧
      ∑' d : ℕ, ((d + 1 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ ≤ 4 := by
  let pterm : ℕ → ℝ := fun d ↦ ((d + 1 : ℝ) ^ ((3 : ℝ) / 2))⁻¹
  have hp_sum : Summable pterm := by
    have hs : Summable fun n : ℕ ↦ ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    simpa [pterm, Nat.cast_add, Nat.cast_one] using (_root_.summable_nat_add_iff 1).mpr hs
  refine ⟨hp_sum, ?_⟩
  have hshift := hp_sum.tsum_eq_zero_add
  have hp0 : pterm 0 = 1 := by simp [pterm]
  have hdom : ∀ j : ℕ, pterm (j + 1) ≤
      2 * (((j + 1 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ - ((j + 2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹) := by
    intro j
    set a : ℝ := Real.sqrt (j + 1 : ℝ)
    set b : ℝ := Real.sqrt (j + 2 : ℝ)
    have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
    have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    have ha2 : a ^ 2 = j + 1 := Real.sq_sqrt (by positivity)
    have hb2 : b ^ 2 = j + 2 := Real.sq_sqrt (by positivity)
    have hr1 : (j + 1 : ℝ) ^ ((1 : ℝ) / 2) = a := (Real.sqrt_eq_rpow _).symm
    have hr2 : (j + 2 : ℝ) ^ ((1 : ℝ) / 2) = b := (Real.sqrt_eq_rpow _).symm
    dsimp [pterm]
    rw [show ((j + 1 : ℕ) : ℝ) + 1 = (j + 2 : ℝ) by push_cast; ring]
    have hr3' : (j + 2 : ℝ) ^ ((3 : ℝ) / 2) = b ^ 3 := by
      rw [show ((3 : ℝ) / 2) = ((1 : ℝ) / 2) * (3 : ℕ) by norm_num,
        Real.rpow_mul (by positivity), Real.rpow_natCast, hr2]
    rw [hr3', hr1, hr2]
    have hdiff : a⁻¹ - b⁻¹ = 1 / (a * b * (a + b)) := by
      have hba : b ^ 2 - a ^ 2 = 1 := by linarith
      field_simp [ha.ne', hb.ne']
      nlinarith [hba]
    rw [hdiff, show 2 * (1 / (a * b * (a + b))) = 2 / (a * b * (a + b)) by ring,
      ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hab, ha, hb]
  have hpart_le : ∀ N : ℕ, ∑ j ∈ Finset.range N, pterm (j + 1) ≤ 2 := fun N ↦ by
    calc ∑ j ∈ Finset.range N, pterm (j + 1)
        ≤ ∑ j ∈ Finset.range N,
            2 * (((j + 1 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ - ((j + 2 : ℝ) ^ ((1 : ℝ) / 2))⁻¹) :=
          Finset.sum_le_sum fun j _ ↦ hdom j
      _ = 2 * (1 - ((N + 1 : ℝ) ^ ((1 : ℝ) / 2))⁻¹) := by
          rw [← Finset.mul_sum]
          congr 1
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast; ring_nf
      _ ≤ 2 := by
          have hnn : 0 ≤ ((N + 1 : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by positivity
          linarith
  have htsum_tail : ∑' j : ℕ, pterm (j + 1) ≤ 2 :=
    ((_root_.summable_nat_add_iff 1).mpr hp_sum).tsum_le_of_sum_range_le hpart_le
  linarith [hshift, hp0, htsum_tail]

private lemma card_filter_circDist_le_two {M k₀ : ℕ} (hk₀ : k₀ < M) (d : ℕ) :
    ((Finset.range M).filter fun k ↦ min ((k + M - k₀) % M) ((k₀ + M - k) % M) = d).card ≤ 2 := by
  have hsub : ((Finset.range M).filter fun k ↦
        min ((k + M - k₀) % M) ((k₀ + M - k) % M) = d) ⊆
      {(k₀ + d) % M, (k₀ + M - d % M) % M} := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_insert, Finset.mem_singleton]
    have hmin_eq : (k + M - k₀) % M = d ∨ (k₀ + M - k) % M = d := by
      rcases min_cases ((k + M - k₀) % M) ((k₀ + M - k) % M) with h1 | h1
      · exact Or.inl (h1.1.symm.trans hk.2)
      · exact Or.inr (h1.1.symm.trans hk.2)
    rcases hmin_eq with h1 | h2
    · left
      rw [← h1]
      rcases le_or_gt k₀ k with hle | hlt
      · have hmod : (k + M - k₀) % M = k - k₀ := by
          rw [show k + M - k₀ = (k - k₀) + M by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod, show k₀ + (k - k₀) = k by omega, Nat.mod_eq_of_lt hk.1]
      · have hmod : (k + M - k₀) % M = k + M - k₀ := Nat.mod_eq_of_lt (by omega)
        rw [hmod, show k₀ + (k + M - k₀) = k + M by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hk.1]
    · right
      have hd_lt : d < M := h2 ▸ Nat.mod_lt _ (by omega)
      rw [Nat.mod_eq_of_lt hd_lt, ← h2]
      rcases le_or_gt k k₀ with hle | hlt
      · have hmod : (k₀ + M - k) % M = k₀ - k := by
          rw [show k₀ + M - k = (k₀ - k) + M by omega, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod, show k₀ + M - (k₀ - k) = k + M by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hk.1]
      · have hmod : (k₀ + M - k) % M = k₀ + M - k := Nat.mod_eq_of_lt (by omega)
        rw [hmod, show k₀ + M - (k₀ + M - k) = k by omega, Nat.mod_eq_of_lt hk.1]
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma dyadic_turn_dist_lb {m k k₀ : ℕ} (hk : k < 2 ^ m) (hk₀ : k₀ < 2 ^ m)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hm_lo : (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 - ‖z‖)
    {φ₀ : ℝ} (hφ₀_lo : 0 ≤ φ₀) (hφ₀_hi : φ₀ < 1)
    (hz_eq : z = (‖z‖ : ℂ) * unitCircleTurn φ₀)
    (hk₀_lo : (k₀ : ℝ) / (2 : ℝ) ^ m ≤ φ₀)
    (hk₀_hi : φ₀ < ((k₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) :
    let d := min ((k + 2 ^ m - k₀) % 2 ^ m) ((k₀ + 2 ^ m - k) % 2 ^ m)
    ∀ θ ∈ Icc ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m),
      ((d + 1 : ℝ) / 8) * (2 : ℝ)⁻¹ ^ m ≤ ‖unitCircleTurn θ - z‖ := by
  intro d θ hθ
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rcases le_or_gt d 1 with hd1 | hd1
  · have hd1_r : (d : ℝ) ≤ 1 := by exact_mod_cast hd1
    calc ((d + 1 : ℝ) / 8) * (2 : ℝ)⁻¹ ^ m
        ≤ (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ m :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (2 : ℝ)⁻¹ ^ (m + 1) := by
          rw [pow_succ]; linarith [show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m by positivity]
      _ ≤ 1 - ‖z‖ := hm_lo
      _ ≤ ‖unitCircleTurn θ - z‖ := one_sub_norm_le_norm_unitCircleTurn_sub z θ
  · have hθ_in : θ ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (div_nonneg (Nat.cast_nonneg k) h2m_pos.le) hθ.1,
        hθ.2.trans ((div_le_one h2m_pos).mpr (by exact_mod_cast hk))⟩
    set Δ : ℝ := θ - φ₀
    set nsh : ℤ := if Δ > 1 / 2 then -1 else if Δ < -1 / 2 then 1 else 0
    set t : ℝ := Δ + (nsh : ℝ)
    have hΔ_bd : -1 ≤ Δ ∧ Δ ≤ 1 := ⟨by linarith [hθ_in.1], by linarith [hθ_in.2]⟩
    have ht_bd : |t| ≤ 1 / 2 := by
      dsimp [t, nsh]
      split_ifs with h1 h2
      · rw [Int.cast_neg, Int.cast_one, abs_le]; constructor <;> linarith
      · rw [Int.cast_one, abs_le]; constructor <;> linarith
      · rw [Int.cast_zero, add_zero, abs_le]; constructor <;> linarith
    have hut : unitCircleTurn (φ₀ + t) = unitCircleTurn θ := by
      have hper : Function.Periodic unitCircleTurn 1 := unitCircleTurn_periodic
      have hsh : φ₀ + t = θ + (nsh : ℝ) * 1 := by dsimp [t, Δ]; ring
      rw [hsh]; exact hper.int_mul nsh θ
    have ht_lb : ((d - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ |t| := by
      have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hd_sub, div_le_iff₀ h2m_pos]
      dsimp [t, nsh]
      split_ifs with h1 h2
      · have hk_gt : k₀ < k := by
          by_contra hle; push Not at hle
          have : θ ≤ ((k₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := hθ.2.trans (by gcongr)
          have hstep : (((k₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) - φ₀ ≤ 1 / (2 : ℝ) ^ m := by
            have : (((k₀ + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ m =
                (k₀ : ℝ) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := by push_cast; ring
            linarith [hk₀_lo]
          have hm1 : 1 ≤ m := by
            by_contra hm0; have hm0' : m = 0 := by omega
            subst hm0'; omega
          have h2m2 : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
            calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
              _ ≤ (2 : ℝ) ^ m := pow_right_mono₀ one_le_two hm1
          have : 1 / (2 : ℝ) ^ m ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two h2m2
          linarith
        have hd_le : (d : ℝ) ≤ (2 : ℝ) ^ m + (k₀ : ℝ) - (k : ℝ) := by
          have hmod : (k₀ + 2 ^ m - k) % 2 ^ m = k₀ + 2 ^ m - k := Nat.mod_eq_of_lt (by omega)
          have hmin : d ≤ k₀ + 2 ^ m - k := hmod ▸ min_le_right _ _
          have hnat : (d : ℝ) ≤ ((k₀ + 2 ^ m - k : ℕ) : ℝ) := Nat.cast_le.mpr hmin
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hnat
          linarith
        rw [Int.cast_neg, Int.cast_one]
        have hneg_t : Δ + -1 ≤ 0 := by linarith [hΔ_bd.2]
        rw [abs_of_nonpos hneg_t]
        have hθk : θ * (2 : ℝ) ^ m ≤ (k : ℝ) + 1 := by
          simpa [Nat.cast_add, Nat.cast_one] using (le_div_iff₀ h2m_pos).mp hθ.2
        have hφk0 : (k₀ : ℝ) ≤ φ₀ * (2 : ℝ) ^ m := (div_le_iff₀ h2m_pos).mp hk₀_lo
        dsimp [Δ]; nlinarith
      · have hk_lt : k < k₀ := by
          by_contra hge; push Not at hge
          have : (k₀ : ℝ) / (2 : ℝ) ^ m ≤ θ := le_trans (by gcongr) hθ.1
          have hstep : φ₀ - (k₀ : ℝ) / (2 : ℝ) ^ m ≤ 1 / (2 : ℝ) ^ m := by
            have : (((k₀ + 1 : ℕ) : ℝ)) / (2 : ℝ) ^ m =
                (k₀ : ℝ) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m := by push_cast; ring
            linarith [hk₀_hi]
          have hm1 : 1 ≤ m := by
            by_contra hm0; have hm0' : m = 0 := by omega
            subst hm0'; omega
          have h2m2 : (2 : ℝ) ≤ (2 : ℝ) ^ m :=
            (pow_right_mono₀ one_le_two hm1).trans_eq' (pow_one 2)
          have : 1 / (2 : ℝ) ^ m ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two h2m2
          linarith
        have hd_le : (d : ℝ) ≤ (2 : ℝ) ^ m + (k : ℝ) - (k₀ : ℝ) := by
          have hmod : (k + 2 ^ m - k₀) % 2 ^ m = k + 2 ^ m - k₀ := Nat.mod_eq_of_lt (by omega)
          have hmin : d ≤ k + 2 ^ m - k₀ := hmod ▸ min_le_left _ _
          have hnat : (d : ℝ) ≤ ((k + 2 ^ m - k₀ : ℕ) : ℝ) := Nat.cast_le.mpr hmin
          rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at hnat
          linarith
        rw [Int.cast_one, abs_of_nonneg (by linarith [hΔ_bd.1])]
        have hθk : (k : ℝ) ≤ θ * (2 : ℝ) ^ m := (div_le_iff₀ h2m_pos).mp hθ.1
        have hφk0 : φ₀ * (2 : ℝ) ^ m ≤ (k₀ : ℝ) + 1 := by
          simpa [Nat.cast_add, Nat.cast_one] using ((lt_div_iff₀ h2m_pos).mp hk₀_hi).le
        dsimp [Δ]; nlinarith
      · rw [Int.cast_zero, add_zero]
        rcases le_or_gt k₀ k with hle | hlt
        · have hd_le : (d : ℝ) ≤ (k : ℝ) - (k₀ : ℝ) := by
            have hmod : (k + 2 ^ m - k₀) % 2 ^ m = k - k₀ := by
              rw [show k + 2 ^ m - k₀ = (k - k₀) + 2 ^ m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            have hmin : d ≤ k - k₀ := hmod ▸ min_le_left _ _
            exact (Nat.cast_le.mpr hmin).trans_eq (Nat.cast_sub hle)
          have hθk : (k : ℝ) ≤ θ * (2 : ℝ) ^ m := (div_le_iff₀ h2m_pos).mp hθ.1
          have hφk0 : φ₀ * (2 : ℝ) ^ m ≤ (k₀ : ℝ) + 1 := by
            simpa [Nat.cast_add, Nat.cast_one] using ((lt_div_iff₀ h2m_pos).mp hk₀_hi).le
          have hge : (d : ℝ) - 1 ≤ Δ * (2 : ℝ) ^ m := by dsimp [Δ]; linarith
          exact hge.trans (mul_le_mul_of_nonneg_right (le_abs_self Δ) h2m_pos.le)
        · have hd_le : (d : ℝ) ≤ (k₀ : ℝ) - (k : ℝ) := by
            have hmod : (k₀ + 2 ^ m - k) % 2 ^ m = k₀ - k := by
              rw [show k₀ + 2 ^ m - k = (k₀ - k) + 2 ^ m by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            have hmin : d ≤ k₀ - k := hmod ▸ min_le_right _ _
            exact (Nat.cast_le.mpr hmin).trans_eq (Nat.cast_sub hlt.le)
          have hθk : θ * (2 : ℝ) ^ m ≤ (k : ℝ) + 1 := by
            simpa [Nat.cast_add, Nat.cast_one] using (le_div_iff₀ h2m_pos).mp hθ.2
          have hφk0 : (k₀ : ℝ) ≤ φ₀ * (2 : ℝ) ^ m := (div_le_iff₀ h2m_pos).mp hk₀_lo
          have hge : (d : ℝ) - 1 ≤ (-Δ) * (2 : ℝ) ^ m := by dsimp [Δ]; linarith
          exact hge.trans (mul_le_mul_of_nonneg_right (neg_le_abs Δ) h2m_pos.le)
    have hch := norm_unitCircleTurn_add_sub_ge hz hz_eq ht_bd
    rw [hut] at hch
    refine le_trans ?_ hch
    have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd1
    have h1 : ((d - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m = ((d : ℝ) - 1) * (2 : ℝ)⁻¹ ^ m := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, inv_pow, div_eq_mul_inv]
    have h2 : (2 : ℝ)⁻¹ ^ (m + 1) = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ m := by rw [pow_succ]; ring
    have hlin_d : (d + 1 : ℝ) / 4 ≤ (1 / 2 : ℝ) + ((d : ℝ) - 1) := by linarith
    linarith [ht_lb, hm_lo, h1, h2,
      mul_le_mul_of_nonneg_right hlin_d (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m)]

private lemma norm_dyadicHerglotzStage_deriv_term_le {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    {C : ℝ} (hC : 0 ≤ C) (hadj : ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C)
    {m k₀ k : ℕ} (hk₀ : k₀ < 2 ^ m) (hk : k < 2 ^ m) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hm_lo : (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 - ‖z‖) {φ₀ : ℝ} (hφ₀_lo : 0 ≤ φ₀) (hφ₀_hi : φ₀ < 1)
    (hz_eq : z = (‖z‖ : ℂ) * unitCircleTurn φ₀)
    (hk₀_lo : (k₀ : ℝ) / (2 : ℝ) ^ m ≤ φ₀)
    (hk₀_hi : φ₀ < ((k₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) :
    let d := min ((k + 2 ^ m - k₀) % 2 ^ m) ((k₀ + 2 ^ m - k) % 2 ^ m)
    ‖((S m k - S m k₀ : ℝ) : ℂ) *
        ∫ θ in ((k : ℝ) / (2 : ℝ) ^ m)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m),
          herglotzTurnDeriv z θ‖ ≤
      800 * C * (2 : ℝ) ^ m * ((d + 1 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
  intro d
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hd_half : 2 * d ≤ 2 ^ m := by
    dsimp [d]
    by_cases hkeq : k = k₀
    · subst hkeq; simp
    · have hsum_mod : (k + 2 ^ m - k₀) % 2 ^ m + (k₀ + 2 ^ m - k) % 2 ^ m = 2 ^ m := by
        rcases lt_or_gt_of_ne hkeq with hlt | hlt
        · rw [Nat.mod_eq_of_lt (by omega), show k₀ + 2 ^ m - k = (k₀ - k) + 2 ^ m by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [show k + 2 ^ m - k₀ = (k - k₀) + 2 ^ m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      omega
  set r := Nat.clog 2 (d + 1)
  have hrm : r ≤ m := (Nat.clog_le_iff_le_pow one_lt_two).mpr (by omega)
  have hpow_gt : d < 2 ^ r := Nat.lt_of_succ_le (Nat.le_pow_clog one_lt_two (d + 1))
  have hS_diff : |S m k - S m k₀| ≤ 5 * Real.sqrt (d + 1 : ℝ) * C := by
    have htc : |S m k - S m k₀| ≤ ((r : ℝ) + 1) * C := by
      rcases le_total ((k + 2 ^ m - k₀) % 2 ^ m) ((k₀ + 2 ^ m - k) % 2 ^ m) with hle | hle
      · have hd1 : (k + 2 ^ m - k₀) % 2 ^ m < 2 ^ r := by
          simpa [d, min_eq_left hle] using hpow_gt
        rw [abs_sub_comm]
        exact hM.abs_sub_le_of_circDist hC hadj hrm hk₀ hk hd1
      · have hd2 : (k₀ + 2 ^ m - k) % 2 ^ m < 2 ^ r := by
          simpa [d, min_eq_right hle] using hpow_gt
        exact hM.abs_sub_le_of_circDist hC hadj hrm hk hk₀ hd2
    exact htc.trans (mul_le_mul_of_nonneg_right (clog_add_one_le_five_mul_sqrt d) hC)
  have hdist_lb := dyadic_turn_dist_lb hk hk₀ hz hm_lo hφ₀_lo hφ₀_hi hz_eq hk₀_lo hk₀_hi
  have hab : (k : ℝ) / (2 : ℝ) ^ m ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by gcongr; omega
  have hint_le : ‖∫ θ in ((k : ℝ) / (2 : ℝ) ^ m)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m),
        herglotzTurnDeriv z θ‖ ≤ 128 * (2 : ℝ) ^ m / (d + 1 : ℝ) ^ 2 := by
    have hlen : (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m) - ((k : ℝ) / (2 : ℝ) ^ m) =
        (2 : ℝ)⁻¹ ^ m := by push_cast; rw [inv_pow]; ring
    have hpt_int : ∀ θ ∈ uIoc ((k : ℝ) / (2 : ℝ) ^ m) (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m),
        ‖herglotzTurnDeriv z θ‖ ≤ 128 * ((2 : ℝ) ^ m) ^ 2 / (d + 1 : ℝ) ^ 2 := by
      intro θ hθ
      rw [uIoc_of_le hab] at hθ
      have hlb := hdist_lb θ ⟨hθ.1.le, hθ.2⟩
      rw [herglotzTurnDeriv_def, norm_div, norm_mul, Complex.norm_ofNat, norm_unitCircleTurn,
        mul_one, norm_pow]
      have hsq := pow_le_pow_left₀ (by positivity) hlb 2
      have hdiv := div_le_div_of_nonneg_left zero_le_two (by positivity) hsq
      refine hdiv.trans_eq ?_
      have h2m_inv : ((2 : ℝ)⁻¹ ^ m) ^ 2 * ((2 : ℝ) ^ m) ^ 2 = 1 := by
        rw [← mul_pow, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_pow]
      field_simp [h2m_pos.ne']
      nlinarith [h2m_inv]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt_int
    rw [abs_of_nonneg (sub_nonneg.mpr hab), hlen] at hbd
    refine hbd.trans_eq ?_
    have h2m_inv : (2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
    calc 128 * ((2 : ℝ) ^ m) ^ 2 / (d + 1 : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ m
        = 128 * (2 : ℝ) ^ m * ((2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m) / (d + 1 : ℝ) ^ 2 := by ring
      _ = 128 * (2 : ℝ) ^ m / (d + 1 : ℝ) ^ 2 := by rw [h2m_inv, mul_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (mul_le_mul hS_diff hint_le (norm_nonneg _) (by positivity)).trans ?_
  have halg : Real.sqrt (d + 1 : ℝ) / (d + 1 : ℝ) ^ 2 = ((d + 1 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv,
      show ((d + 1 : ℝ) ^ 2)⁻¹ = (d + 1 : ℝ) ^ (-2 : ℝ) by
        rw [Real.rpow_neg (by positivity), Real.rpow_two],
      ← Real.rpow_add (by positivity),
      show (1 / 2 : ℝ) + (-2 : ℝ) = -((3 : ℝ) / 2) by norm_num,
      Real.rpow_neg (by positivity)]
  calc 5 * Real.sqrt (d + 1 : ℝ) * C * (128 * (2 : ℝ) ^ m / (d + 1 : ℝ) ^ 2)
      = 640 * C * (2 : ℝ) ^ m * (Real.sqrt (d + 1 : ℝ) / (d + 1 : ℝ) ^ 2) := by ring
    _ ≤ 800 * C * (2 : ℝ) ^ m * ((d + 1 : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
        rw [halg]; exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- Uniform `O(C * 2 ^ m)` derivative bound for the generation-`m` dyadic Herglotz stage on
`1 - ‖z‖ ≥ 2⁻¹ ^ (m + 1)`. -/
lemma norm_deriv_dyadicHerglotzStage_le {S : ℕ → ℕ → ℝ} (hM : IsDyadicMartingale S)
    {C : ℝ} (hC : 0 ≤ C) (hadj : ∀ n : ℕ, ∀ k < 2 ^ n, |S n ((k + 1) % 2 ^ n) - S n k| ≤ C)
    (m : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hm_lo : (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 - ‖z‖) :
    ‖deriv (dyadicHerglotzStage S m) z‖ ≤ 6400 * C * (2 : ℝ) ^ m := by
  obtain ⟨φ₀, ⟨hφ₀_lo, hφ₀_hi⟩, hz_eq⟩ := exists_norm_mul_unitCircleTurn z
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let k₀ : ℕ := Nat.floor (φ₀ * (2 : ℝ) ^ m)
  have hk₀_lt : k₀ < 2 ^ m := by
    rw [← @Nat.cast_lt ℝ, Nat.cast_pow, Nat.cast_ofNat]
    exact (Nat.floor_le (by positivity)).trans_lt (by nlinarith)
  have hk₀_lo : (k₀ : ℝ) / (2 : ℝ) ^ m ≤ φ₀ :=
    (div_le_iff₀ h2m_pos).mpr (Nat.floor_le (by positivity))
  have hk₀_hi : φ₀ < ((k₀ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
    rw [lt_div_iff₀ h2m_pos, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one (φ₀ * (2 : ℝ) ^ m)
  have hd_eq : deriv (dyadicHerglotzStage S m) z =
      ∑ k ∈ Finset.range (2 ^ m), ((S m k - S m k₀ : ℝ) : ℂ) *
        ∫ θ in ((k : ℝ) / (2 : ℝ) ^ m)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m),
          herglotzTurnDeriv z θ := by
    rw [(hasDerivAt_dyadicHerglotzStage S m hz).deriv]
    have hsum_all : ∑ k ∈ Finset.range (2 ^ m),
        (∫ θ in ((k : ℝ) / (2 : ℝ) ^ m)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m),
          herglotzTurnDeriv z θ) = ∫ θ in (0 : ℝ)..1, herglotzTurnDeriv z θ := by
      have hpart : ∀ j : ℕ, ∑ k ∈ Finset.range j,
          (∫ θ in ((k : ℝ) / (2 : ℝ) ^ m)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m),
            herglotzTurnDeriv z θ) =
          ∫ θ in (0 : ℝ)..((j : ℝ) / (2 : ℝ) ^ m), herglotzTurnDeriv z θ := by
        intro j; induction j with
        | zero => simp
        | succ j ih =>
          rw [Finset.sum_range_succ, ih, intervalIntegral.integral_add_adjacent_intervals
            ((continuous_herglotzTurnDeriv hz).intervalIntegrable (μ := volume) 0 _)
            ((continuous_herglotzTurnDeriv hz).intervalIntegrable (μ := volume) _ _)]
      rw [hpart (2 ^ m), Nat.cast_pow, Nat.cast_ofNat, div_self h2m_pos.ne']
    have hzero : (S m k₀ : ℂ) * ∑ k ∈ Finset.range (2 ^ m),
        (∫ θ in ((k : ℝ) / (2 : ℝ) ^ m)..(((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m),
          herglotzTurnDeriv z θ) = 0 := by
      rw [hsum_all, integral_herglotzTurnDeriv_zero hz, mul_zero]
    rw [Finset.mul_sum] at hzero
    conv_lhs => rw [← sub_zero (∑ k ∈ Finset.range (2 ^ m), _), ← hzero, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring
  let dOf : ℕ → ℕ := fun k ↦ min ((k + 2 ^ m - k₀) % 2 ^ m) ((k₀ + 2 ^ m - k) % 2 ^ m)
  let pterm : ℕ → ℝ := fun d ↦ ((d + 1 : ℝ) ^ ((3 : ℝ) / 2))⁻¹
  obtain ⟨hp_sum, hp_tsum_le⟩ := tsum_inv_rpow_three_halves_le
  rw [hd_eq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦
    norm_dyadicHerglotzStage_deriv_term_le hM hC hadj hk₀_lt (Finset.mem_range.mp hk)
      hz hm_lo hφ₀_lo hφ₀_hi hz_eq hk₀_lo hk₀_hi).trans ?_)
  rw [← Finset.mul_sum]
  have hfiber_sum : ∑ k ∈ Finset.range (2 ^ m), pterm (dOf k) ≤ 2 * ∑' d : ℕ, pterm d := by
    have hmem : ∀ k ∈ Finset.range (2 ^ m), dOf k ∈ Finset.range (2 ^ m) := fun k _ ↦
      Finset.mem_range.mpr (lt_of_le_of_lt (min_le_left _ _) (Nat.mod_lt _ (Nat.two_pow_pos m)))
    rw [← Finset.sum_fiberwise_of_maps_to hmem]
    calc ∑ d ∈ Finset.range (2 ^ m),
            ∑ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ dOf k = d), pterm (dOf k)
        = ∑ d ∈ Finset.range (2 ^ m),
            (((Finset.range (2 ^ m)).filter (fun k ↦ dOf k = d)).card : ℝ) * pterm d := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2],
            Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ d ∈ Finset.range (2 ^ m), 2 * pterm d :=
          Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_filter_circDist_le_two hk₀_lt d) (by positivity)
      _ = 2 * ∑ d ∈ Finset.range (2 ^ m), pterm d := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑' d : ℕ, pterm d :=
          mul_le_mul_of_nonneg_left (hp_sum.sum_le_tsum _ fun _ _ ↦ by positivity) zero_le_two
  nlinarith [hfiber_sum, hp_tsum_le, show 0 ≤ 800 * C * (2 : ℝ) ^ m by positivity]

end DyadicHerglotz

end Complex
