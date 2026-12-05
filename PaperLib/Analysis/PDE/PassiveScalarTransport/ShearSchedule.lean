module

public import PaperLib.Analysis.PassiveScalarTransport.Basic
public import PaperLib.Analysis.PDE.PassiveScalarTransport.ShearMixing

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Alternating-Shear Parameter Schedule and Admissible Half-Time Velocity

This module constructs the explicit doubly-exponential parameter schedule
`(K_n, m_n, A_n, τ_n, δ_n)` and the resulting alternating-shear velocity field `uStar` on
`[0, T/2)` for the Drivas–Elgindi–Iyer–Jeong anomalous dissipation theorem.

## Main definitions and results

- `PaperLib.PassiveScalarTransport.ShearSchedule`: bundled schedule of frequencies, shear
  amplitudes, epoch/pause times, dissipation thresholds, and the half-time velocity `uStar`,
  together with all quantitative inequalities and admissibility proofs.
- `PaperLib.PassiveScalarTransport.exists_shearSchedule`: constructs a `ShearSchedule` for any
  dimension `d ≥ 2`, Hölder exponent `α < 1`, terminal time `T > 0`, initial high-frequency energy
  `q₀ > 0`, Dirichlet bound `D₀ ≥ 1`, and alternating direction sequence `dir`.
-/

open MeasureTheory Filter UnitAddTorus
open scoped ContDiff NNReal ENNReal Topology

namespace PaperLib.PassiveScalarTransport

public section

/-! ### Public bundled schedule structure -/

/-- Bundled alternating-shear parameter schedule and half-time velocity on `[0, T / 2)`. -/
structure ShearSchedule (d : ℕ) (α : ℝ≥0) (T q₀ D₀ : ℝ) where
  /-- Alternating shear directions (`dir n ≠ dir (n + 1)`). -/
  dir : ℕ → Fin d
  /-- Frequency thresholds `K n` (`K 0 = 1`, `K n = R ^ (β ^ n)` for `n ≥ 1`). -/
  K : ℕ → ℝ
  /-- Shear amplitudes `A n`. -/
  A : ℕ → ℝ
  /-- Shear profile wavenumbers `m n`. -/
  m : ℕ → ℕ
  /-- Triangle-wave mollification radii `r n`. -/
  r : ℕ → ℝ
  /-- Epoch durations `τ n`. -/
  τ : ℕ → ℝ
  /-- Pause durations `δ n`. -/
  δ : ℕ → ℝ
  /-- Initial pure-heat pause duration `T₀ ∈ (0, T / 2)`. -/
  T₀ : ℝ
  /-- Epoch start times `tEpoch n` (`tEpoch 0 = T₀`). -/
  tEpoch : ℕ → ℝ
  /-- Epoch end times `sEpoch n = tEpoch n + τ n`. -/
  sEpoch : ℕ → ℝ
  /-- Cumulative Dirichlet-growth prefactors `P n` (`P 0 = 1`). -/
  P : ℕ → ℝ
  /-- Critical viscosity thresholds `κThresh n = 1 / ((K n)^2 * δ (n - 1))` for `n ≥ 1`. -/
  κThresh : ℕ → ℝ
  /-- Half-time velocity field `uStar` on `[0, T / 2)`. -/
  uStar : ℝ → UnitAddTorus (Fin d) → Fin d → ℝ
  dir_ne : ∀ n, dir n ≠ dir (n + 1)
  K_zero : K 0 = 1
  K_pos : ∀ n, 0 < K n
  K_mono : Monotone K
  A_pos : ∀ n, 0 < A n
  r_pos : ∀ n, 0 < r n
  r_lt : ∀ n, r n < 1 / 8
  m_ge_one : ∀ n, 1 ≤ m n
  two_K_le_m : ∀ n, 2 * K (n + 1) ≤ (m n : ℝ)
  P_zero : P 0 = 1
  P_pos : ∀ n, 0 < P n
  dirichlet_factor : ∀ n s, |s| ≤ A n →
    (2 + 32 * (|s| * (m n : ℝ)) ^ 2) * (P n * (K n) ^ 2) ≤ P (n + 1) * (K (n + 1)) ^ 2
  osc_err : ∀ n, 2 * (1 / (2 * Real.pi * K n * A n) + 4 * r n) ^ 2 ≤
    1 / (128 * ((n : ℝ) + 1) ^ 2)
  high_tail_err : ∀ n, 2 * P n * (K n) ^ 2 * D₀ / (4 * Real.pi ^ 2 * (K (n + 1)) ^ 2) ≤
    q₀ / (8 * 2 ^ (n + 1))
  T₀_pos : 0 < T₀
  T₀_lt : T₀ < T / 2
  tEpoch_zero : tEpoch 0 = T₀
  τ_pos : ∀ n, 0 < τ n
  δ_pos : ∀ n, 0 < δ n
  sEpoch_eq : ∀ n, sEpoch n = tEpoch n + τ n
  tEpoch_succ : ∀ n, tEpoch (n + 1) = sEpoch n + δ n
  sEpoch_strictMono : StrictMono sEpoch
  sEpoch_lt_half : ∀ n, sEpoch n < T / 2
  tEpoch_lt_half : ∀ n, tEpoch n < T / 2
  sEpoch_tendsto : Tendsto sEpoch atTop (nhds (T / 2))
  κThresh_pos : ∀ n, 1 ≤ n → 0 < κThresh n
  κThresh_eq : ∀ n, 1 ≤ n → κThresh n = 1 / ((K n) ^ 2 * δ (n - 1))
  κThresh_antitone : ∀ {p q}, 1 ≤ p → p ≤ q → κThresh q ≤ κThresh p
  κThresh_tendsto : Tendsto κThresh atTop (nhds 0)
  init_heat_err : ∀ κ, 0 < κ → κ < κThresh 1 → 2 * κ * T * D₀ ≤ q₀ / 1000
  epoch0_err : ∀ κ, 0 < κ → κ < κThresh 1 →
    κ * (τ 0 * P 1 * (K 1) ^ 2 * D₀) ≤ q₀ / 1000
  prev_epochs_err : ∀ n, 2 ≤ n → ∀ κ, 0 < κ → κ < κThresh n →
    κ * (∑ j ∈ Finset.Ico 1 n, τ j * P (j + 1) * (K (j + 1)) ^ 2 * D₀) ≤ q₀ / 1000
  prev_pauses_err : ∀ n, 2 ≤ n → ∀ κ, 0 < κ → κ < κThresh n →
    κ * (∑ j ∈ Finset.range (n - 1), δ j * P (j + 1) * (K (j + 1)) ^ 2 * D₀) ≤ q₀ / 1000
  curr_epoch_err : ∀ n, 1 ≤ n → ∀ κ, 0 < κ → κ < κThresh n →
    κ * (τ n * P (n + 1) * (K (n + 1)) ^ 2 * D₀) ≤ q₀ / 100
  admissible : IsAdmissibleHalfTimeVelocity T α uStar
  uStar_bound : ∃ U ≥ 0, ∀ t ∈ Set.Ico 0 (T / 2), ∀ x, ‖uStar t x‖ ≤ U
  uStar_init_pause : ∀ t ∈ Set.Icc 0 T₀, ∀ x, uStar t x = 0
  uStar_pause : ∀ n, ∀ t ∈ Set.Icc (sEpoch n) (tEpoch (n + 1)), ∀ x, uStar t x = 0
  uStar_epoch : ∀ n, ∀ t ∈ Set.Icc (tEpoch n) (sEpoch n), ∀ x,
    uStar t x = shearVel (dir n) (dir (n + 1)) (tEpoch n) (sEpoch n) (A n) (m n) (r n) t x

end

/-! ### Elementary super-exponential base existence and series helpers -/

private lemma quadratic_le_one_add_pow {u : ℝ} (hu : 0 ≤ u) :
    ∀ n : ℕ, 1 + (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2 ≤ (1 + u) ^ n
  | 0 => by norm_num
  | n + 1 => by
      have ih := quadratic_le_one_add_pow hu n
      have hnn : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
        cases n with
        | zero => norm_num
        | succ k => push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hstep : (1 + (n : ℝ) * u + ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2) * (1 + u) ≤
          (1 + u) ^ (n + 1) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (by linarith)
      push_cast; nlinarith [mul_nonneg hnn (pow_nonneg hu 3)]

private lemma sq_succ_le_const_mul_pow {u : ℝ} (hu : 0 < u) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1) ^ 2 ≤ (16 / u ^ 2 + 4) * (1 + u) ^ n := by
  have h1u : 1 ≤ (1 + u) ^ n := one_le_pow₀ (by linarith)
  by_cases hn1 : n = 1
  · subst hn1; norm_num; nlinarith [div_pos (by norm_num : (0 : ℝ) < 16) (sq_pos_of_pos hu)]
  · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.lt_of_le_of_ne hn (Ne.symm hn1)
    have hq := quadratic_le_one_add_pow hu.le n
    have hterm : ((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2 ≤ (1 + u) ^ n := by
      nlinarith [mul_nonneg (Nat.cast_nonneg n) hu.le]
    have hpoly : ((n : ℝ) + 1) ^ 2 ≤ 16 * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by nlinarith
    have hdiv : ((n : ℝ) + 1) ^ 2 ≤ (16 / u ^ 2) * (1 + u) ^ n := by
      have hmul := mul_le_mul_of_nonneg_left hterm
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 16) (sq_nonneg u))
      have hcancel : (16 / u ^ 2) * (((n : ℝ) * ((n : ℝ) - 1) / 2) * u ^ 2) =
          16 * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by field_simp [hu.ne']
      linarith
    nlinarith

private lemma exists_base_ge_superexp {β γ C₀ C₁ C₂ : ℝ} (hβ : 1 < β) (hγ : 0 < γ)
    (hC₀ : 1 ≤ C₀) (hC₁ : 1 ≤ C₁) (hC₂ : 1 ≤ C₂) :
    ∃ R : ℝ, 4 ≤ R ∧ C₀ ≤ R ^ (2 * β) ∧
      ∀ n : ℕ, 1 ≤ n → C₁ * (C₂ * ((n : ℝ) + 1) ^ 6) ^ (n + 1) ≤ R ^ (γ * β ^ n) := by
  let u : ℝ := β - 1
  have hu : 0 < u := sub_pos.mpr hβ
  let L : ℝ := (C₁ + C₂ + 6) * (16 / u ^ 2 + 4) / γ
  let R : ℝ := max 4 (max (C₀ ^ (1 / (2 * β))) (Real.exp L))
  have hR4 : 4 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  refine ⟨R, hR4, ?_, fun n hn ↦ ?_⟩
  · have hR_C0 : C₀ ^ (1 / (2 * β)) ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have h2β : 0 < 2 * β := by linarith
    calc C₀ = (C₀ ^ (1 / (2 * β))) ^ (2 * β) := by
          rw [← Real.rpow_mul (by linarith), one_div_mul_cancel h2β.ne', Real.rpow_one]
      _ ≤ R ^ (2 * β) := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hR_C0 h2β.le
  · have hlogR : L ≤ Real.log R := by
      have h1 : Real.exp L ≤ R := (le_max_right _ _).trans (le_max_right _ _)
      rw [← Real.log_exp L]; exact Real.log_le_log (Real.exp_pos L) h1
    have hpos_lhs : 0 < C₁ * (C₂ * ((n : ℝ) + 1) ^ 6) ^ (n + 1) := by positivity
    have hpos_rhs : 0 < R ^ (γ * β ^ n) := Real.rpow_pos_of_pos hR_pos _
    rw [← Real.exp_log hpos_lhs, ← Real.exp_log hpos_rhs]
    apply Real.exp_le_exp.mpr
    have hlog_lhs : Real.log (C₁ * (C₂ * ((n : ℝ) + 1) ^ 6) ^ (n + 1)) =
        Real.log C₁ + ((n : ℝ) + 1) * (Real.log C₂ + 6 * Real.log ((n : ℝ) + 1)) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow,
        Real.log_mul (by linarith) (by positivity), Real.log_pow]
      push_cast; ring
    have hlogC1 : Real.log C₁ ≤ C₁ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hlogC2 : Real.log C₂ ≤ C₂ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hlogn : Real.log ((n : ℝ) + 1) ≤ (n : ℝ) + 1 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hsq : ((n : ℝ) + 1) ^ 2 ≤ (16 / u ^ 2 + 4) * β ^ n := by
      simpa [u, add_sub_cancel] using sq_succ_le_const_mul_pow hu hn
    have hle1 : Real.log (C₁ * (C₂ * ((n : ℝ) + 1) ^ 6) ^ (n + 1)) ≤
        (C₁ + C₂ + 6) * ((n : ℝ) + 1) ^ 2 := by
      rw [hlog_lhs]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have h1 : Real.log C₂ + 6 * Real.log ((n : ℝ) + 1) ≤ C₂ + 6 * ((n : ℝ) + 1) := by linarith
      have h2 : ((n : ℝ) + 1) * (Real.log C₂ + 6 * Real.log ((n : ℝ) + 1)) ≤
          ((n : ℝ) + 1) * (C₂ + 6 * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have hsq1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq1 (by linarith : 0 ≤ C₁),
        mul_le_mul_of_nonneg_left hn1 (by linarith : 0 ≤ C₂)]
    have hle2 : (C₁ + C₂ + 6) * ((n : ℝ) + 1) ^ 2 ≤ γ * β ^ n * L := by
      have heq : γ * β ^ n * L = (C₁ + C₂ + 6) * ((16 / u ^ 2 + 4) * β ^ n) := by
        dsimp only [L]; field_simp [hγ.ne']
      rw [heq]; exact mul_le_mul_of_nonneg_left hsq (by linarith)
    calc Real.log (C₁ * (C₂ * ((n : ℝ) + 1) ^ 6) ^ (n + 1))
        ≤ γ * β ^ n * L := hle1.trans hle2
      _ ≤ γ * β ^ n * Real.log R := mul_le_mul_of_nonneg_left hlogR (by positivity)
      _ = Real.log (R ^ (γ * β ^ n)) := (Real.log_rpow hR_pos _).symm

private lemma geom_half_tsum : (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) = 1 := by
  have h1 : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n :=
    funext fun n ↦ by rw [pow_succ']
  rw [h1, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

private lemma summable_half_pow : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  have h1 : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n :=
    funext fun n ↦ by rw [pow_succ']
  rw [h1]; exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

private lemma lintegral_ofReal_indicator_Ioo_eq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ t, 0 ≤ f t) :
    (∫⁻ t : ℝ, ENNReal.ofReal (Set.indicator (Set.Ioo a b) f t) ∂volume) =
      ENNReal.ofReal (∫ t in a..b, f t) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hf_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).integrable_indicator
      measurableSet_Ioo)
    (Eventually.of_forall fun t ↦ Set.indicator_nonneg (fun s _ ↦ hf_nn s) t)]
  congr 1
  rw [integral_indicator measurableSet_Ioo, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-! ### Modular internal schedule representation `RawSched` -/

private structure RawSched (d : ℕ) (α : ℝ≥0) (T q₀ D₀ : ℝ) where
  hα : α < 1
  hT : 0 < T
  hq₀ : 0 < q₀
  hD₀ : 1 ≤ D₀
  dir : ℕ → Fin d
  hdir : ∀ n, dir n ≠ dir (n + 1)
  β : ℝ
  γ : ℝ
  C₀ : ℝ
  C₁ : ℝ
  R : ℝ
  hβ1 : 1 < β
  h2β3 : 2 * β - 3 ≤ -(1 / 2 : ℝ)
  hγ_pos : 0 < γ
  hγ_le_2β : γ ≤ 2 * (β - 1)
  hγ_le_half : γ ≤ 1 / 2
  hγ_le_αβ : γ ≤ 1 - (α : ℝ) * β
  hC₀_ge1 : 1 ≤ C₀
  hC₀_16 : 16 * D₀ / q₀ ≤ C₀
  hC₀_init : 2000 * T * D₀ / (q₀ * ((T / 8) * (1 / 2 : ℝ) ^ 1)) ≤ C₀
  hC₁_ge1 : 1 ≤ C₁
  hC₁_T : 256 / T ≤ C₁
  hC₁_400 : 400 ≤ C₁
  hC₁_8 : 8 * D₀ / q₀ ≤ C₁
  hC₁_big : 130000 * D₀ / (T * q₀) ≤ C₁
  hC₁_1000 : 1000 * D₀ / q₀ ≤ C₁
  hR4 : 4 ≤ R
  hR_C₀ : C₀ ≤ R ^ (2 * β)
  hR_super : ∀ n : ℕ, 1 ≤ n → C₁ * (160000 * ((n : ℝ) + 1) ^ 6) ^ (n + 1) ≤ R ^ (γ * β ^ n)

namespace RawSched

private noncomputable def M (n : ℕ) : ℝ := 16 * ((n : ℝ) + 1) ^ 2

private noncomputable def r (n : ℕ) : ℝ := 1 / (8 * M n)

private noncomputable def P (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, (306 * (M j) ^ 2)

private noncomputable def δ (T : ℝ) (n : ℕ) : ℝ := (T / 8) * (1 / 2 : ℝ) ^ (n + 1)

private lemma M_ge (n : ℕ) : 16 ≤ M n := by dsimp only [M]; nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma M_pos (n : ℕ) : 0 < M n := by linarith [M_ge n]

private lemma r_pos (n : ℕ) : 0 < r n := by dsimp only [r]; have := M_pos n; positivity

private lemma r_lt (n : ℕ) : r n < 1 / 8 := by
  dsimp only [r]; rw [div_lt_div_iff₀ (by linarith [M_ge n]) (by norm_num)]; linarith [M_ge n]

private lemma P_zero : P 0 = 1 := by simp [P]

private lemma P_pos (n : ℕ) : 0 < P n := Finset.prod_pos fun j _ ↦ by have := M_pos j; positivity

private lemma P_succ (n : ℕ) : P (n + 1) = P n * (306 * (M n) ^ 2) := by
  simp [P, Finset.prod_range_succ]

private lemma P_mono : Monotone P := monotone_nat_of_le_succ fun n ↦ by
  rw [P_succ n]; have hge : 1 ≤ 306 * (M n) ^ 2 := by nlinarith [M_ge n]
  nlinarith [P_pos n]

private lemma P_le (n : ℕ) : P (n + 1) ≤ (80000 * ((n : ℝ) + 1) ^ 4) ^ (n + 1) := by
  have haux : ∀ k ≤ n + 1, P k ≤ (80000 * ((n : ℝ) + 1) ^ 4) ^ k := by
    intro k hk
    induction k with
    | zero => simp [P_zero]
    | succ j ih =>
        rw [P_succ j, pow_succ]
        have hj_le : (j : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast (show j + 1 ≤ n + 1 by omega)
        have hstep : 306 * (M j) ^ 2 ≤ 80000 * ((n : ℝ) + 1) ^ 4 := by
          dsimp only [M]
          have hpow : ((j : ℝ) + 1) ^ 4 ≤ ((n : ℝ) + 1) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hj_le 4
          have hmul : 306 * (16 * ((j : ℝ) + 1) ^ 2) ^ 2 = 78336 * ((j : ℝ) + 1) ^ 4 := by ring
          rw [hmul]; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1) 4]
        exact mul_le_mul (ih (by omega)) hstep (by have := M_pos j; positivity)
          (pow_nonneg (by positivity) j)
  exact haux (n + 1) le_rfl

variable {d : ℕ} {α : ℝ≥0} {T q₀ D₀ : ℝ} (S : RawSched d α T q₀ D₀)

private noncomputable def τ₀ (_S : RawSched d α T q₀ D₀) : ℝ :=
  min (T / 16) (δ T 0 * q₀ / (1000 * P 1 * D₀))

private noncomputable def K (n : ℕ) : ℝ := if n = 0 then 1 else S.R ^ (S.β ^ n)

private noncomputable def m (n : ℕ) : ℕ := Nat.ceil (2 * S.K (n + 1))

private noncomputable def A (n : ℕ) : ℝ := M n / S.K n

private noncomputable def τ (n : ℕ) : ℝ := if n = 0 then S.τ₀ else S.A n

private noncomputable def T₀ : ℝ := T / 2 - ∑' n : ℕ, (S.τ n + δ T n)

private noncomputable def tEpoch (n : ℕ) : ℝ := S.T₀ + ∑ j ∈ Finset.range n, (S.τ j + δ T j)

private noncomputable def sEpoch (n : ℕ) : ℝ := S.tEpoch n + S.τ n

private noncomputable def κThresh (n : ℕ) : ℝ := 1 / ((S.K n) ^ 2 * δ T (n - 1))

private noncomputable def uStar (t : ℝ) (x : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  @dite _ (∃ n : ℕ, t ∈ Set.Icc (S.tEpoch n) (S.sEpoch n)) (Classical.propDecidable _)
    (fun h ↦ let n := Classical.choose h
      shearVel (S.dir n) (S.dir (n + 1)) (S.tEpoch n) (S.sEpoch n) (S.A n) (S.m n) (r n) t x)
    (fun _ ↦ 0)

private lemma δ_pos (S : RawSched d α T q₀ D₀) (n : ℕ) : 0 < δ T n := by
  have := S.hT; dsimp only [δ]; positivity

private lemma δ_le (S : RawSched d α T q₀ D₀) (n : ℕ) : δ T n ≤ T / 8 := by
  have := S.hT; dsimp only [δ]
  have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  nlinarith

private lemma δ_tsum : (∑' n : ℕ, δ T n) = T / 8 := by
  dsimp only [δ]; rw [tsum_mul_left, geom_half_tsum, mul_one]

private lemma τ₀_pos : 0 < S.τ₀ := by
  have := S.hT; have := S.hq₀; have := S.hD₀; have := S.δ_pos 0; have := P_pos 1
  exact lt_min (by positivity) (by positivity)

private lemma R_pos : 0 < S.R := by linarith [S.hR4]

private lemma R_gt1 : 1 < S.R := by linarith [S.hR4]

private lemma K_zero : S.K 0 = 1 := rfl

private lemma K_pos (n : ℕ) : 0 < S.K n := by
  dsimp only [K]; split_ifs
  · norm_num
  · exact Real.rpow_pos_of_pos S.R_pos _

private lemma K_ge1 (n : ℕ) : 1 ≤ S.K n := by
  dsimp only [K]; split_ifs
  · norm_num
  · exact Real.one_le_rpow S.R_gt1.le (by have := S.hβ1; positivity)

private lemma K_succ_rpow {n : ℕ} (hn : 1 ≤ n) : S.K (n + 1) = (S.K n) ^ S.β := by
  have hn0 : n ≠ 0 := by omega
  simp only [K, Nat.succ_ne_zero, hn0, ite_false]
  rw [← Real.rpow_mul S.R_pos.le, pow_succ]

private lemma K_mono : Monotone S.K := monotone_nat_of_le_succ fun n ↦ by
  cases n with
  | zero =>
      simpa [K] using Real.one_le_rpow S.R_gt1.le (by have := S.hβ1; positivity : (0 : ℝ) ≤ S.β ^ 1)
  | succ k =>
      rw [S.K_succ_rpow (Nat.succ_pos k)]
      calc S.K (k + 1) = (S.K (k + 1)) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (S.K (k + 1)) ^ S.β := Real.rpow_le_rpow_of_exponent_le (S.K_ge1 _) S.hβ1.le

private lemma K_rpow_γ {n : ℕ} (hn : 1 ≤ n) : (S.K n) ^ S.γ = S.R ^ (S.γ * S.β ^ n) := by
  have hn0 : n ≠ 0 := by omega
  simp only [K, hn0, ite_false]
  rw [← Real.rpow_mul S.R_pos.le, mul_comm]

private lemma K_super {n : ℕ} (hn : 1 ≤ n) :
    S.C₁ * (160000 * ((n : ℝ) + 1) ^ 6) ^ (n + 1) ≤ (S.K n) ^ S.γ := by
  rw [S.K_rpow_γ hn]; exact S.hR_super n hn

private lemma K1_sq_eq : (S.K 1) ^ 2 = S.R ^ (2 * S.β) := by
  simp only [K, Nat.one_ne_zero, ite_false, pow_one]
  rw [← Real.rpow_natCast (S.R ^ S.β) 2, ← Real.rpow_mul S.R_pos.le, mul_comm]
  push_cast; rfl

private lemma K_ratio_sq {n : ℕ} (hn : 1 ≤ n) :
    (S.K n) ^ S.γ ≤ (S.K (n + 1)) ^ 2 / (S.K n) ^ 2 := by
  rw [S.K_succ_rpow hn, ← Real.rpow_natCast (S.K n ^ S.β) 2, ← Real.rpow_mul (S.K_pos n).le,
    ← Real.rpow_natCast (S.K n) 2, ← Real.rpow_sub (S.K_pos n)]
  apply Real.rpow_le_rpow_of_exponent_le (S.K_ge1 n)
  push_cast; linarith [S.hγ_le_2β]

private lemma two_K_le_m (n : ℕ) : 2 * S.K (n + 1) ≤ (S.m n : ℝ) := Nat.le_ceil _

private lemma m_ge_one (n : ℕ) : 1 ≤ S.m n := by
  have h1 : (1 : ℝ) < (S.m n : ℝ) := by linarith [S.two_K_le_m n, S.K_ge1 (n + 1)]
  exact_mod_cast h1.le

private lemma m_le_3K (n : ℕ) : (S.m n : ℝ) ≤ 3 * S.K (n + 1) := by
  have hlt : (S.m n : ℝ) < 2 * S.K (n + 1) + 1 :=
    Nat.ceil_lt_add_one (by have := S.K_pos (n + 1); positivity)
  linarith [S.K_ge1 (n + 1)]

private lemma A_pos (n : ℕ) : 0 < S.A n := div_pos (M_pos n) (S.K_pos n)

private lemma KA_eq (n : ℕ) : S.K n * S.A n = M n := mul_div_cancel₀ _ (S.K_pos n).ne'

private lemma τ_pos (n : ℕ) : 0 < S.τ n := by
  dsimp only [τ]; split_ifs
  · exact S.τ₀_pos
  · exact S.A_pos n

private lemma τ_tail {n : ℕ} (hn : 1 ≤ n) : S.τ n ≤ (T / 16) * (1 / 2 : ℝ) ^ (n + 1) := by
  have hn0 : n ≠ 0 := by omega
  simp only [τ, hn0, ite_false, A]
  have hKn_ge : (S.K n) ^ S.γ ≤ S.K n := by
    calc (S.K n) ^ S.γ ≤ (S.K n) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (S.K_ge1 n) (by linarith [S.hγ_le_half])
      _ = S.K n := Real.rpow_one _
  have h1 : (2 : ℝ) ^ (n + 1) * ((n : ℝ) + 1) ^ 2 ≤ (160000 * ((n : ℝ) + 1) ^ 6) ^ (n + 1) := by
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity) (by positivity)
  have hbase : (256 / T) * 2 ^ (n + 1) * ((n : ℝ) + 1) ^ 2 ≤ S.K n := by
    calc (256 / T) * 2 ^ (n + 1) * ((n : ℝ) + 1) ^ 2
        = (256 / T) * (2 ^ (n + 1) * ((n : ℝ) + 1) ^ 2) := by ring
      _ ≤ S.C₁ * (160000 * ((n : ℝ) + 1) ^ 6) ^ (n + 1) :=
          mul_le_mul S.hC₁_T h1 (by positivity) (by linarith [S.hC₁_ge1])
      _ ≤ (S.K n) ^ S.γ := S.K_super hn
      _ ≤ S.K n := hKn_ge
  rw [div_le_iff₀ (S.K_pos n)]
  have hrew : (T / 16) * (1 / 2 : ℝ) ^ (n + 1) *
      ((256 / T) * 2 ^ (n + 1) * ((n : ℝ) + 1) ^ 2) = M n := by
    dsimp only [M]; rw [one_div, inv_pow]; field_simp [S.hT.ne']; ring
  calc M n = (T / 16) * (1 / 2 : ℝ) ^ (n + 1) *
          ((256 / T) * 2 ^ (n + 1) * ((n : ℝ) + 1) ^ 2) := hrew.symm
    _ ≤ (T / 16) * (1 / 2 : ℝ) ^ (n + 1) * S.K n :=
        mul_le_mul_of_nonneg_left hbase (by have := S.hT; positivity)

private lemma τ_summable : Summable S.τ := by
  have hdom : Summable (fun n : ℕ ↦ (T / 16) * (1 / 2 : ℝ) ^ (n + 1)) :=
    summable_half_pow.mul_left _
  rw [← summable_nat_add_iff 1] at hdom ⊢
  exact hdom.of_nonneg_of_le (fun n ↦ (S.τ_pos _).le) (fun n ↦ S.τ_tail (Nat.succ_pos n))

private lemma δ_summable : Summable (δ T) := summable_half_pow.mul_left _

private lemma tot_summable : Summable (fun n : ℕ ↦ S.τ n + δ T n) := S.τ_summable.add δ_summable

private lemma tot_tsum_le : (∑' n : ℕ, (S.τ n + δ T n)) ≤ T / 4 := by
  rw [S.τ_summable.tsum_add δ_summable, δ_tsum, S.τ_summable.tsum_eq_zero_add]
  have htail : (∑' n : ℕ, S.τ (n + 1)) ≤ T / 16 := by
    have hdom : Summable (fun n : ℕ ↦ (T / 16) * (1 / 2 : ℝ) ^ (n + 2)) :=
      (summable_nat_add_iff 1).mpr (summable_half_pow.mul_left _)
    have hle := ((summable_nat_add_iff 1).mpr S.τ_summable).tsum_le_tsum
      (fun n ↦ S.τ_tail (Nat.succ_pos n)) hdom
    have hsum_dom : (∑' n : ℕ, (T / 16) * (1 / 2 : ℝ) ^ (n + 2)) = T / 32 := by
      have h1 : (fun n : ℕ ↦ (T / 16) * (1 / 2 : ℝ) ^ (n + 2)) =
          fun n ↦ (T / 32) * (1 / 2 : ℝ) ^ (n + 1) :=
        funext fun n ↦ by rw [pow_succ']; ring
      rw [h1, tsum_mul_left, geom_half_tsum, mul_one]
    linarith [S.hT]
  have h0 : S.τ 0 ≤ T / 16 := min_le_left _ _
  linarith [S.hT]

private lemma T₀_pos : 0 < S.T₀ := by dsimp only [T₀]; linarith [S.tot_tsum_le, S.hT]

private lemma T₀_lt : S.T₀ < T / 2 := by
  dsimp only [T₀]
  have hpos : 0 < ∑' n : ℕ, (S.τ n + δ T n) :=
    lt_of_lt_of_le (add_pos (S.τ_pos 0) (S.δ_pos 0))
      (S.tot_summable.le_tsum 0 fun n _ ↦ add_nonneg (S.τ_pos n).le (S.δ_pos n).le)
  linarith

private lemma tEpoch_zero : S.tEpoch 0 = S.T₀ := by simp [tEpoch]

private lemma sEpoch_eq (n : ℕ) : S.sEpoch n = S.tEpoch n + S.τ n := rfl

private lemma tEpoch_succ (n : ℕ) : S.tEpoch (n + 1) = S.sEpoch n + δ T n := by
  simp only [tEpoch, sEpoch, Finset.sum_range_succ]; ring

private lemma tEpoch_lt_sEpoch (n : ℕ) : S.tEpoch n < S.sEpoch n := by
  rw [S.sEpoch_eq n]; linarith [S.τ_pos n]

private lemma sEpoch_lt_tEpoch_succ (n : ℕ) : S.sEpoch n < S.tEpoch (n + 1) := by
  rw [S.tEpoch_succ n]; linarith [S.δ_pos n]

private lemma tEpoch_strictMono : StrictMono S.tEpoch := strictMono_nat_of_lt_succ fun n ↦
  (S.tEpoch_lt_sEpoch n).trans (S.sEpoch_lt_tEpoch_succ n)

private lemma sEpoch_strictMono : StrictMono S.sEpoch := strictMono_nat_of_lt_succ fun n ↦
  (S.sEpoch_lt_tEpoch_succ n).trans (S.tEpoch_lt_sEpoch (n + 1))

private lemma tEpoch_lt_half (n : ℕ) : S.tEpoch n < T / 2 := by
  dsimp only [tEpoch, T₀]
  have h1 : (∑ j ∈ Finset.range n, (S.τ j + δ T j)) + (S.τ n + δ T n) ≤
      ∑' j : ℕ, (S.τ j + δ T j) := by
    rw [← Finset.sum_range_succ]
    exact S.tot_summable.sum_le_tsum (Finset.range (n + 1)) fun j _ ↦
      add_nonneg (S.τ_pos j).le (S.δ_pos j).le
  linarith [S.τ_pos n, S.δ_pos n]

private lemma sEpoch_lt_half (n : ℕ) : S.sEpoch n < T / 2 :=
  (S.sEpoch_lt_tEpoch_succ n).trans (S.tEpoch_lt_half (n + 1))

private lemma tEpoch_tendsto : Tendsto S.tEpoch atTop (nhds (T / 2)) := by
  have h1 : Tendsto (fun n ↦ S.T₀ + ∑ j ∈ Finset.range n, (S.τ j + δ T j)) atTop
      (nhds (S.T₀ + ∑' j : ℕ, (S.τ j + δ T j))) :=
    tendsto_const_nhds.add S.tot_summable.hasSum.tendsto_sum_nat
  have hsum : S.T₀ + ∑' j : ℕ, (S.τ j + δ T j) = T / 2 := by dsimp only [T₀]; ring
  rw [hsum] at h1; exact h1

private lemma sEpoch_tendsto : Tendsto S.sEpoch atTop (nhds (T / 2)) := by
  have h1 : Tendsto (fun n ↦ S.tEpoch n + S.τ n) atTop (nhds (T / 2 + 0)) :=
    S.tEpoch_tendsto.add S.τ_summable.tendsto_atTop_zero
  rw [add_zero] at h1; exact h1

private lemma holder_summable :
    Summable (fun n : ℕ ↦ S.A n * (4 * (S.m n : ℝ)) ^ (α : ℝ) * 2) := by
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast S.hα
  have hα_nn : (0 : ℝ) ≤ (α : ℝ) := α.coe_nonneg
  rw [← summable_nat_add_iff 1]
  refine ((summable_nat_add_iff 1).mpr summable_half_pow).of_nonneg_of_le
    (fun n ↦ by have := S.A_pos (n + 1); positivity) fun n ↦ ?_
  set k := n + 1
  have hk : 1 ≤ k := Nat.succ_pos n
  have h4m : 4 * (S.m k : ℝ) ≤ 12 * (S.K k) ^ S.β := by
    rw [← S.K_succ_rpow hk]; linarith [S.m_le_3K k]
  have hrpow : (4 * (S.m k : ℝ)) ^ (α : ℝ) ≤ 12 * (S.K k) ^ ((α : ℝ) * S.β) := by
    calc (4 * (S.m k : ℝ)) ^ (α : ℝ) ≤ (12 * (S.K k) ^ S.β) ^ (α : ℝ) :=
          Real.rpow_le_rpow (by positivity) h4m hα_nn
      _ = (12 : ℝ) ^ (α : ℝ) * ((S.K k) ^ S.β) ^ (α : ℝ) :=
          Real.mul_rpow (by norm_num) (Real.rpow_nonneg (S.K_pos k).le _)
      _ ≤ 12 * (S.K k) ^ ((α : ℝ) * S.β) := by
          rw [← Real.rpow_mul (S.K_pos k).le, mul_comm S.β (α : ℝ)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (S.K_pos k).le _)
          calc (12 : ℝ) ^ (α : ℝ) ≤ (12 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hα_lt.le
            _ = 12 := Real.rpow_one _
  have h1 : ((k : ℝ) + 1) ^ 2 * 2 ^ (k + 1) ≤ (160000 * ((k : ℝ) + 1) ^ 6) ^ (k + 1) := by
    rw [mul_pow, ← pow_mul, mul_comm (((k : ℝ) + 1) ^ 2)]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity) (by positivity)
  have hdenom : 384 * ((k : ℝ) + 1) ^ 2 * 2 ^ (k + 1) ≤ (S.K k) ^ (1 - (α : ℝ) * S.β) := by
    calc 384 * ((k : ℝ) + 1) ^ 2 * 2 ^ (k + 1)
        = 384 * (((k : ℝ) + 1) ^ 2 * 2 ^ (k + 1)) := by ring
      _ ≤ S.C₁ * (160000 * ((k : ℝ) + 1) ^ 6) ^ (k + 1) :=
          mul_le_mul (by linarith [S.hC₁_400]) h1 (by positivity) (by linarith [S.hC₁_ge1])
      _ ≤ (S.K k) ^ S.γ := S.K_super hk
      _ ≤ (S.K k) ^ (1 - (α : ℝ) * S.β) :=
          Real.rpow_le_rpow_of_exponent_le (S.K_ge1 k) S.hγ_le_αβ
  have hmul_id : S.A k * (12 * (S.K k) ^ ((α : ℝ) * S.β)) * 2 =
      384 * ((k : ℝ) + 1) ^ 2 / (S.K k) ^ (1 - (α : ℝ) * S.β) := by
    dsimp only [A, M]
    rw [Real.rpow_sub (S.K_pos k), Real.rpow_one]
    field_simp [(S.K_pos k).ne', (Real.rpow_pos_of_pos (S.K_pos k) _).ne']; ring
  calc S.A k * (4 * (S.m k : ℝ)) ^ (α : ℝ) * 2
      ≤ S.A k * (12 * (S.K k) ^ ((α : ℝ) * S.β)) * 2 := by
        have := S.A_pos k; nlinarith [mul_le_mul_of_nonneg_left hrpow this.le]
    _ = 384 * ((k : ℝ) + 1) ^ 2 / (S.K k) ^ (1 - (α : ℝ) * S.β) := hmul_id
    _ ≤ (1 / 2 : ℝ) ^ (k + 1) := by
        rw [div_le_iff₀ (Real.rpow_pos_of_pos (S.K_pos k) _), one_div, inv_pow]
        have h2pos : (0 : ℝ) < 2 ^ (k + 1) := by positivity
        rw [← mul_le_mul_iff_left₀ h2pos]
        calc 384 * ((k : ℝ) + 1) ^ 2 * 2 ^ (k + 1)
            ≤ (S.K k) ^ (1 - (α : ℝ) * S.β) := hdenom
          _ = (2 ^ (k + 1))⁻¹ * (S.K k) ^ (1 - (α : ℝ) * S.β) * 2 ^ (k + 1) := by
              field_simp [h2pos.ne']

private lemma κThresh_pos {n : ℕ} (_hn : 1 ≤ n) : 0 < S.κThresh n := by
  dsimp only [κThresh]; have := S.K_pos n; have := S.δ_pos (n - 1); positivity

private lemma κThresh_antitone {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) :
    S.κThresh q ≤ S.κThresh p := by
  have hstep : ∀ n, 1 ≤ n → S.κThresh (n + 1) ≤ S.κThresh n := fun n hn ↦ by
    dsimp only [κThresh]
    apply one_div_le_one_div_of_le (by have := S.K_pos n; have := S.δ_pos (n - 1); positivity)
    have hδ_rel : δ T n = δ T (n - 1) / 2 := by
      have hsub : n = (n - 1) + 1 := by omega
      dsimp only [δ]; nth_rw 1 [hsub]; rw [pow_succ]; ring
    have h2_le : (2 : ℝ) ≤ (S.K n) ^ S.γ := by
      have h1 : (2 : ℝ) ≤ (160000 * ((n : ℝ) + 1) ^ 6) ^ (n + 1) := by
        have hge : (2 : ℝ) ≤ 160000 * ((n : ℝ) + 1) ^ 6 := by
          have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 6 := one_le_pow₀ (by linarith); nlinarith
        calc (2 : ℝ) ≤ 160000 * ((n : ℝ) + 1) ^ 6 := hge
          _ = (160000 * ((n : ℝ) + 1) ^ 6) ^ 1 := (pow_one _).symm
          _ ≤ (160000 * ((n : ℝ) + 1) ^ 6) ^ (n + 1) :=
              pow_le_pow_right₀ (by linarith) (by omega)
      exact (by nlinarith [S.hC₁_ge1] : (2 : ℝ) ≤ S.C₁ * _).trans (S.K_super hn)
    have hK_sq : 2 * (S.K n) ^ 2 ≤ (S.K (n + 1)) ^ 2 := by
      linarith [(le_div_iff₀ (sq_pos_of_pos (S.K_pos n))).mp (h2_le.trans (S.K_ratio_sq hn))]
    rw [Nat.add_sub_cancel, hδ_rel]; nlinarith [S.δ_pos (n - 1)]
  induction hpq with
  | refl => exact le_rfl
  | @step m hpm ih => exact (hstep m (hp.trans hpm)).trans ih

private lemma κThresh_tendsto : Tendsto S.κThresh atTop (nhds 0) := by
  have hle : ∀ n, 1 ≤ n → S.κThresh n ≤ (1 / 2 : ℝ) ^ n := fun n hn ↦ by
    dsimp only [κThresh]
    have hp : (2 : ℝ) ^ (2 * n) ≤ (160000 * ((n : ℝ) + 1) ^ 6) ^ (n + 1) := by
      rw [show (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n by rw [pow_mul]; norm_num]
      calc (4 : ℝ) ^ n ≤ (4 : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (160000 * ((n : ℝ) + 1) ^ 6) ^ (n + 1) :=
            pow_le_pow_left₀ (by norm_num) (by
              have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 6 := one_le_pow₀ (by linarith); nlinarith) _
    have h1 : (8 / T) * 2 ^ (2 * n) ≤ (S.K n) ^ S.γ := by
      have h8 : 8 / T ≤ 256 / T := div_le_div_of_nonneg_right (by norm_num) S.hT.le
      calc (8 / T) * 2 ^ (2 * n) ≤ S.C₁ * (160000 * ((n : ℝ) + 1) ^ 6) ^ (n + 1) :=
            mul_le_mul (h8.trans S.hC₁_T) hp (by positivity) (by linarith [S.hC₁_ge1])
        _ ≤ (S.K n) ^ S.γ := S.K_super hn
    have h2 : (S.K n) ^ S.γ ≤ (S.K n) ^ 2 := by
      rw [← Real.rpow_natCast (S.K n) 2]
      exact Real.rpow_le_rpow_of_exponent_le (S.K_ge1 n) (by push_cast; linarith [S.hγ_le_half])
    have h3 : (2 : ℝ) ^ n / δ T (n - 1) = (8 / T) * 2 ^ (2 * n) := by
      dsimp only [δ]; rw [Nat.sub_add_cancel hn, one_div, inv_pow, two_mul, pow_add]
      field_simp [S.hT.ne']
    rw [one_div, one_div, inv_pow]
    exact inv_anti₀ (by positivity)
      ((div_le_iff₀ (S.δ_pos (n - 1))).mp (h3 ▸ h1.trans h2))
  refine squeeze_zero_norm' (a := fun n ↦ (1 / 2 : ℝ) ^ n) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_of_nonneg (S.κThresh_pos hn).le]; exact hle n hn

private lemma dirichlet_factor (n : ℕ) (s : ℝ) (hs : |s| ≤ S.A n) :
    (2 + 32 * (|s| * (S.m n : ℝ)) ^ 2) * (P n * (S.K n) ^ 2) ≤ P (n + 1) * (S.K (n + 1)) ^ 2 := by
  have hsm : |s| * (S.m n : ℝ) ≤ 3 * M n * (S.K (n + 1) / S.K n) := by
    have h1 := mul_le_mul hs (S.m_le_3K n) (by positivity) (S.A_pos n).le
    have h2 : S.A n * (3 * S.K (n + 1)) = 3 * M n * (S.K (n + 1) / S.K n) := by dsimp only [A]; ring
    linarith
  have hsq : (|s| * (S.m n : ℝ)) ^ 2 ≤ 9 * (M n) ^ 2 * (S.K (n + 1) / S.K n) ^ 2 := by
    calc (|s| * (S.m n : ℝ)) ^ 2 ≤ (3 * M n * (S.K (n + 1) / S.K n)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsm 2
      _ = 9 * (M n) ^ 2 * (S.K (n + 1) / S.K n) ^ 2 := by ring
  have hratio : 1 ≤ (S.K (n + 1) / S.K n) ^ 2 := by
    have : 1 ≤ S.K (n + 1) / S.K n := (one_le_div (S.K_pos n)).mpr (S.K_mono (Nat.le_succ n))
    nlinarith
  have hfac : 2 + 32 * (|s| * (S.m n : ℝ)) ^ 2 ≤ 306 * (M n) ^ 2 * (S.K (n + 1) / S.K n) ^ 2 := by
    have : 1 ≤ (M n) ^ 2 := by nlinarith [M_ge n]
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hfac (mul_nonneg (P_pos n).le (sq_nonneg (S.K n)))
  have hrhs : 306 * (M n) ^ 2 * (S.K (n + 1) / S.K n) ^ 2 * (P n * (S.K n) ^ 2) =
      P (n + 1) * (S.K (n + 1)) ^ 2 := by
    rw [P_succ n, div_pow]; field_simp [(S.K_pos n).ne']
  linarith

private lemma osc_err (n : ℕ) :
    2 * (1 / (2 * Real.pi * S.K n * S.A n) + 4 * r n) ^ 2 ≤ 1 / (128 * ((n : ℝ) + 1) ^ 2) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h1 : 1 / (2 * Real.pi * S.K n * S.A n) + 4 * r n ≤ 1 / M n := by
    rw [show 2 * Real.pi * S.K n * S.A n = (2 * Real.pi) * (S.K n * S.A n) by ring, S.KA_eq n]
    dsimp only [r]
    have h2pi : 1 / (2 * Real.pi * M n) ≤ 1 / (2 * M n) :=
      one_div_le_one_div_of_le (by have := M_pos n; positivity) (by nlinarith [M_pos n])
    have h4r : 4 * (1 / (8 * M n)) = 1 / (2 * M n) := by field_simp [(M_pos n).ne']; ring
    have hhalf : 1 / (2 * M n) + 1 / (2 * M n) = 1 / M n := by field_simp [(M_pos n).ne']; ring
    linarith
  have hnn : 0 ≤ 1 / (2 * Real.pi * S.K n * S.A n) + 4 * r n := by
    have := S.K_pos n; have := S.A_pos n; have := r_pos n; positivity
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn h1 2) (by norm_num : (0 : ℝ) ≤ 2)
  have h3 : 2 * (1 / M n) ^ 2 ≤ 1 / (128 * ((n : ℝ) + 1) ^ 2) := by
    dsimp only [M]
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith [sq_nonneg ((n : ℝ) + 1)]
  exact h2.trans h3

private lemma high_tail_err (n : ℕ) :
    2 * P n * (S.K n) ^ 2 * D₀ / (4 * Real.pi ^ 2 * (S.K (n + 1)) ^ 2) ≤
      q₀ / (8 * 2 ^ (n + 1)) := by
  have hpi : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  cases n with
  | zero =>
      rw [P_zero, S.K_zero]
      have hK1sq : 16 * D₀ / q₀ ≤ (S.K 1) ^ 2 := by
        rw [S.K1_sq_eq]; exact S.hC₀_16.trans S.hR_C₀
      rw [div_le_div_iff₀ (by have := S.K_pos 1; positivity) (by norm_num)]
      have h1 : 16 * D₀ ≤ q₀ * (S.K 1) ^ 2 := by
        have := (div_le_iff₀ S.hq₀).mp hK1sq; linarith [mul_comm q₀ ((S.K 1) ^ 2)]
      have h4 : 4 * (q₀ * (S.K 1) ^ 2) ≤ q₀ * (4 * Real.pi ^ 2 * (S.K 1) ^ 2) := by
        have hpos : 0 < q₀ * (S.K 1) ^ 2 := mul_pos S.hq₀ (sq_pos_of_pos (S.K_pos 1))
        nlinarith
      have h0 : 2 * 1 * 1 ^ 2 * D₀ * (8 * (2 : ℝ) ^ (0 + 1)) = 32 * D₀ := by ring
      rw [h0]; change 32 * D₀ ≤ q₀ * (4 * Real.pi ^ 2 * (S.K 1) ^ 2)
      nlinarith [S.hD₀]
  | succ k =>
      set m0 := k + 1
      have hm0 : 1 ≤ m0 := Nat.succ_pos k
      have hPm : P m0 ≤ (80000 * ((m0 : ℝ) + 1) ^ 4) ^ (m0 + 1) :=
        (P_mono (Nat.le_succ m0)).trans (P_le m0)
      have h1 : (2 : ℝ) ^ (m0 + 1) * P m0 ≤ (160000 * ((m0 : ℝ) + 1) ^ 6) ^ (m0 + 1) := by
        calc (2 : ℝ) ^ (m0 + 1) * P m0
            ≤ 2 ^ (m0 + 1) * (80000 * ((m0 : ℝ) + 1) ^ 4) ^ (m0 + 1) :=
              mul_le_mul_of_nonneg_left hPm (by positivity)
          _ = (160000 * ((m0 : ℝ) + 1) ^ 4) ^ (m0 + 1) := by rw [← mul_pow]; ring
          _ ≤ (160000 * ((m0 : ℝ) + 1) ^ 6) ^ (m0 + 1) := by
              refine pow_le_pow_left₀ (by positivity) ?_ _
              have : ((m0 : ℝ) + 1) ^ 4 ≤ ((m0 : ℝ) + 1) ^ 6 :=
                pow_le_pow_right₀ (by linarith) (by omega)
              linarith
      have hrat : (8 * D₀ / q₀) * (2 ^ (m0 + 1) * P m0) ≤ (S.K (m0 + 1)) ^ 2 / (S.K m0) ^ 2 :=
        ((mul_le_mul S.hC₁_8 h1 (mul_nonneg (by positivity) (P_pos m0).le)
          (by linarith [S.hC₁_ge1])).trans (S.K_super hm0)).trans (S.K_ratio_sq hm0)
      have hmul : 8 * D₀ * 2 ^ (m0 + 1) * P m0 * (S.K m0) ^ 2 ≤ q₀ * (S.K (m0 + 1)) ^ 2 := by
        have h1' := (le_div_iff₀ (sq_pos_of_pos (S.K_pos m0))).mp hrat
        have h2' := (div_le_iff₀ S.hq₀).mp
          (show (8 * D₀ * 2 ^ (m0 + 1) * P m0 * (S.K m0) ^ 2) / q₀ ≤ (S.K (m0 + 1)) ^ 2 by
            calc (8 * D₀ * 2 ^ (m0 + 1) * P m0 * (S.K m0) ^ 2) / q₀
                = (8 * D₀ / q₀) * (2 ^ (m0 + 1) * P m0) * (S.K m0) ^ 2 := by ring
              _ ≤ (S.K (m0 + 1)) ^ 2 := h1')
        linarith [mul_comm q₀ ((S.K (m0 + 1)) ^ 2)]
      rw [div_le_div_iff₀ (by have := S.K_pos (m0 + 1); positivity) (by positivity)]
      have h4 : 4 * (q₀ * (S.K (m0 + 1)) ^ 2) ≤ q₀ * (4 * Real.pi ^ 2 * (S.K (m0 + 1)) ^ 2) := by
        have hpos : 0 < q₀ * (S.K (m0 + 1)) ^ 2 := mul_pos S.hq₀ (sq_pos_of_pos (S.K_pos (m0 + 1)))
        nlinarith
      have hlhs : 2 * P m0 * (S.K m0) ^ 2 * D₀ * (8 * (2 : ℝ) ^ (m0 + 1)) =
          2 * (8 * D₀ * (2 : ℝ) ^ (m0 + 1) * P m0 * (S.K m0) ^ 2) := by ring
      rw [hlhs]
      have hpos : 0 < q₀ * (S.K (m0 + 1)) ^ 2 := mul_pos S.hq₀ (sq_pos_of_pos (S.K_pos (m0 + 1)))
      linarith

private lemma init_heat_err {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < S.κThresh 1) :
    2 * κ * T * D₀ ≤ q₀ / 1000 := by
  have hK1sq : 2000 * T * D₀ / (q₀ * δ T 0) ≤ (S.K 1) ^ 2 := by
    rw [S.K1_sq_eq]; exact S.hC₀_init.trans S.hR_C₀
  have hκ1 : κ * ((S.K 1) ^ 2 * δ T 0) ≤ 1 := by
    have := hκ.le; dsimp only [κThresh] at this; simp only [Nat.sub_self] at this
    exact (le_div_iff₀ (by have := S.K_pos 1; have := S.δ_pos 0; positivity)).mp this
  have h1 : 2000 * T * D₀ ≤ q₀ * ((S.K 1) ^ 2 * δ T 0) := by
    linarith [(div_le_iff₀ (mul_pos S.hq₀ (S.δ_pos 0))).mp hK1sq]
  have h2 := mul_le_mul_of_nonneg_left h1 hκ0.le
  nlinarith [S.hq₀]

private lemma epoch0_err {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < S.κThresh 1) :
    κ * (S.τ 0 * P 1 * (S.K 1) ^ 2 * D₀) ≤ q₀ / 1000 := by
  have hκ1 : κ * ((S.K 1) ^ 2 * δ T 0) ≤ 1 := by
    have := hκ.le; dsimp only [κThresh] at this; simp only [Nat.sub_self] at this
    exact (le_div_iff₀ (by have := S.K_pos 1; have := S.δ_pos 0; positivity)).mp this
  have hτ0 : S.τ 0 * (1000 * P 1 * D₀) ≤ δ T 0 * q₀ :=
    (le_div_iff₀ (by have := P_pos 1; have := S.hD₀; positivity)).mp (min_le_right _ _)
  have hm := mul_le_mul_of_nonneg_left hτ0 (mul_nonneg hκ0.le (sq_nonneg (S.K 1)))
  nlinarith [S.hq₀]

private lemma prev_epochs_err {n : ℕ} (hn2 : 2 ≤ n) {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < S.κThresh n) :
    κ * (∑ j ∈ Finset.Ico 1 n, S.τ j * P (j + 1) * (S.K (j + 1)) ^ 2 * D₀) ≤ q₀ / 1000 := by
  set m0 := n - 1
  have hm0_ge1 : 1 ≤ m0 := by omega
  have hm0_succ : m0 + 1 = n := by omega
  have hterm : ∀ j ∈ Finset.Ico 1 n, S.τ j * P (j + 1) * (S.K (j + 1)) ^ 2 * D₀ ≤
      M m0 * P n * (S.K n) ^ 2 * D₀ / (S.K m0) ^ S.γ := fun j hj ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjn : j < n := (Finset.mem_Ico.mp hj).2
    have hPj : P (j + 1) ≤ P n := P_mono hjn
    have hMj : M j ≤ M m0 := by
      dsimp only [M]
      have hle : (j : ℝ) + 1 ≤ (m0 : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (show j ≤ m0 by omega)
      nlinarith [pow_le_pow_left₀ (by positivity) hle 2]
    have hj0 : j ≠ 0 := by omega
    have hτj : S.τ j = M j / S.K j := by simp [τ, hj0, A]
    have hkey : S.τ j * (S.K (j + 1)) ^ 2 ≤ M m0 * (S.K n) ^ 2 / (S.K m0) ^ S.γ := by
      rw [hτj]
      by_cases hjeq : j = m0
      · rw [hjeq, hm0_succ]
        have hKγ : (S.K m0) ^ S.γ ≤ S.K m0 := by
          calc (S.K m0) ^ S.γ ≤ (S.K m0) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (S.K_ge1 m0) (by linarith [S.hγ_le_half])
            _ = S.K m0 := Real.rpow_one _
        rw [div_mul_eq_mul_div,
          div_le_div_iff₀ (S.K_pos m0) (Real.rpow_pos_of_pos (S.K_pos m0) _)]
        exact mul_le_mul_of_nonneg_left hKγ (by have := M_pos m0; positivity)
      · have hKj1 : (S.K (j + 1)) ^ 2 ≤ (S.K m0) ^ 2 :=
          pow_le_pow_left₀ (S.K_pos _).le (S.K_mono (by omega)) 2
        have hτ_le : M j / S.K j ≤ M m0 := (div_le_self (M_pos j).le (S.K_ge1 j)).trans hMj
        have hrat : (S.K m0) ^ 2 ≤ (S.K n) ^ 2 / (S.K m0) ^ S.γ := by
          rw [← hm0_succ, le_div_iff₀ (Real.rpow_pos_of_pos (S.K_pos m0) _)]
          linarith [(le_div_iff₀ (sq_pos_of_pos (S.K_pos m0))).mp (S.K_ratio_sq hm0_ge1)]
        calc (M j / S.K j) * (S.K (j + 1)) ^ 2
            ≤ M m0 * (S.K m0) ^ 2 := mul_le_mul hτ_le hKj1 (sq_nonneg _) (M_pos m0).le
          _ ≤ M m0 * ((S.K n) ^ 2 / (S.K m0) ^ S.γ) :=
              mul_le_mul_of_nonneg_left hrat (M_pos m0).le
          _ = M m0 * (S.K n) ^ 2 / (S.K m0) ^ S.γ := by ring
    calc S.τ j * P (j + 1) * (S.K (j + 1)) ^ 2 * D₀
        = (S.τ j * (S.K (j + 1)) ^ 2) * (P (j + 1) * D₀) := by ring
      _ ≤ (M m0 * (S.K n) ^ 2 / (S.K m0) ^ S.γ) * (P n * D₀) :=
          mul_le_mul hkey (mul_le_mul_of_nonneg_right hPj (by linarith [S.hD₀]))
            (by have := P_pos (j + 1); have := S.hD₀; positivity)
            (by have := M_pos m0; have := S.K_pos m0; positivity)
      _ = M m0 * P n * (S.K n) ^ 2 * D₀ / (S.K m0) ^ S.γ := by ring
  have hsum_le : (∑ j ∈ Finset.Ico 1 n, S.τ j * P (j + 1) * (S.K (j + 1)) ^ 2 * D₀) ≤
      ((m0 : ℝ) + 1) * (M m0 * P n * (S.K n) ^ 2 * D₀ / (S.K m0) ^ S.γ) := by
    calc (∑ j ∈ Finset.Ico 1 n, S.τ j * P (j + 1) * (S.K (j + 1)) ^ 2 * D₀)
        ≤ ∑ _j ∈ Finset.Ico 1 n, (M m0 * P n * (S.K n) ^ 2 * D₀ / (S.K m0) ^ S.γ) :=
          Finset.sum_le_sum hterm
      _ = ((n - 1 : ℕ) : ℝ) * (M m0 * P n * (S.K n) ^ 2 * D₀ / (S.K m0) ^ S.γ) := by
          simp [Nat.card_Ico]
      _ ≤ ((m0 : ℝ) + 1) * (M m0 * P n * (S.K n) ^ 2 * D₀ / (S.K m0) ^ S.γ) := by
          refine mul_le_mul_of_nonneg_right (by dsimp only [m0]; linarith) ?_
          have := M_pos m0; have := P_pos n; have := S.K_pos m0; have := S.hD₀; positivity
  have hκ_bd : κ * ((S.K n) ^ 2 * δ T m0) ≤ 1 := by
    have := hκ.le; dsimp only [κThresh] at this
    exact (le_div_iff₀ (by have := S.K_pos n; have := S.δ_pos m0; positivity)).mp this
  have hnum_le : 1000 * ((m0 : ℝ) + 1) * M m0 * P n * D₀ / (q₀ * δ T m0) ≤ (S.K m0) ^ S.γ := by
    have hPm : P n ≤ (80000 * ((m0 : ℝ) + 1) ^ 4) ^ (m0 + 1) := by rw [← hm0_succ]; exact P_le m0
    have hδ_inv : 1 / δ T m0 = (8 / T) * 2 ^ (m0 + 1) := by
      simp only [δ, one_div, inv_pow]; field_simp [S.hT.ne']
    have hrew : 1000 * ((m0 : ℝ) + 1) * M m0 * P n * D₀ / (q₀ * δ T m0) =
        (128000 * D₀ / (T * q₀)) * (((m0 : ℝ) + 1) ^ 3 * (2 ^ (m0 + 1) * P n)) := by
      have : 1000 * ((m0 : ℝ) + 1) * M m0 * P n * D₀ / (q₀ * δ T m0) =
          (1000 * ((m0 : ℝ) + 1) * M m0 * P n * D₀ / q₀) * (1 / δ T m0) := by ring
      rw [this, hδ_inv]; dsimp only [M]; ring
    rw [hrew]
    have hfac_le : ((m0 : ℝ) + 1) ^ 3 * (2 ^ (m0 + 1) * P n) ≤
        (160000 * ((m0 : ℝ) + 1) ^ 6) ^ (m0 + 1) := by
      calc ((m0 : ℝ) + 1) ^ 3 * (2 ^ (m0 + 1) * P n)
          ≤ ((m0 : ℝ) + 1) ^ 3 * (2 ^ (m0 + 1) * (80000 * ((m0 : ℝ) + 1) ^ 4) ^ (m0 + 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hPm (by positivity)) (by positivity)
        _ = 160000 ^ (m0 + 1) * ((m0 : ℝ) + 1) ^ (4 * (m0 + 1) + 3) := by
            rw [← mul_pow, show (2 : ℝ) * (80000 * ((m0 : ℝ) + 1) ^ 4) =
              160000 * ((m0 : ℝ) + 1) ^ 4 by ring, mul_pow, ← pow_mul, pow_add]; ring
        _ ≤ 160000 ^ (m0 + 1) * ((m0 : ℝ) + 1) ^ (6 * (m0 + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
        _ = (160000 * ((m0 : ℝ) + 1) ^ 6) ^ (m0 + 1) := by rw [mul_pow, ← pow_mul]
    have h128 : 128000 * D₀ / (T * q₀) ≤ S.C₁ := by
      have : 128000 * D₀ / (T * q₀) ≤ 130000 * D₀ / (T * q₀) :=
        div_le_div_of_nonneg_right (by linarith [S.hD₀]) (mul_pos S.hT S.hq₀).le
      exact this.trans S.hC₁_big
    exact (mul_le_mul h128 hfac_le (by have := P_pos n; positivity)
      (by linarith [S.hC₁_ge1])).trans (S.K_super hm0_ge1)
  have hmul_q : 1000 * ((m0 : ℝ) + 1) * (M m0 * P n * D₀ / (S.K m0) ^ S.γ) ≤ q₀ * δ T m0 := by
    have h1 := (div_le_iff₀ (mul_pos S.hq₀ (S.δ_pos m0))).mp hnum_le
    have h2 := (div_le_iff₀ (Real.rpow_pos_of_pos (S.K_pos m0) S.γ)).mpr (by linarith :
      1000 * ((m0 : ℝ) + 1) * (M m0 * P n * D₀) ≤ q₀ * δ T m0 * (S.K m0) ^ S.γ)
    linarith [show 1000 * ((m0 : ℝ) + 1) * (M m0 * P n * D₀ / (S.K m0) ^ S.γ) =
      1000 * ((m0 : ℝ) + 1) * (M m0 * P n * D₀) / (S.K m0) ^ S.γ by ring]
  calc κ * (∑ j ∈ Finset.Ico 1 n, S.τ j * P (j + 1) * (S.K (j + 1)) ^ 2 * D₀)
      ≤ κ * (((m0 : ℝ) + 1) * (M m0 * P n * (S.K n) ^ 2 * D₀ / (S.K m0) ^ S.γ)) :=
        mul_le_mul_of_nonneg_left hsum_le hκ0.le
    _ = (κ * (S.K n) ^ 2) * (((m0 : ℝ) + 1) * (M m0 * P n * D₀ / (S.K m0) ^ S.γ)) := by ring
    _ ≤ (κ * (S.K n) ^ 2) * (q₀ * δ T m0 / 1000) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (κ * ((S.K n) ^ 2 * δ T m0)) * (q₀ / 1000) := by ring
    _ ≤ 1 * (q₀ / 1000) := mul_le_mul_of_nonneg_right hκ_bd (by have := S.hq₀; positivity)
    _ = q₀ / 1000 := one_mul _

private lemma prev_pauses_err {n : ℕ} (hn2 : 2 ≤ n) {κ : ℝ} (hκ0 : 0 < κ) (hκ : κ < S.κThresh n) :
    κ * (∑ j ∈ Finset.range (n - 1), δ T j * P (j + 1) * (S.K (j + 1)) ^ 2 * D₀) ≤ q₀ / 1000 := by
  set m0 := n - 1
  have hm0_ge1 : 1 ≤ m0 := by omega
  have hm0_succ : m0 + 1 = n := by omega
  have hterm : ∀ j ∈ Finset.range m0, δ T j * P (j + 1) * (S.K (j + 1)) ^ 2 * D₀ ≤
      (T / 8) * P n * (S.K n) ^ 2 * D₀ / (S.K m0) ^ S.γ := fun j hj ↦ by
    have hj_le : j + 1 ≤ m0 := Finset.mem_range.mp hj
    have hPj : P (j + 1) ≤ P n := P_mono (by omega)
    have hKj : (S.K (j + 1)) ^ 2 ≤ (S.K m0) ^ 2 :=
      pow_le_pow_left₀ (S.K_pos _).le (S.K_mono hj_le) 2
    have hrat : (S.K m0) ^ 2 ≤ (S.K n) ^ 2 / (S.K m0) ^ S.γ := by
      rw [← hm0_succ, le_div_iff₀ (Real.rpow_pos_of_pos (S.K_pos m0) _)]
      linarith [(le_div_iff₀ (sq_pos_of_pos (S.K_pos m0))).mp (S.K_ratio_sq hm0_ge1)]
    calc δ T j * P (j + 1) * (S.K (j + 1)) ^ 2 * D₀
        ≤ (T / 8) * P n * (S.K m0) ^ 2 * D₀ := by
          have h1 : δ T j * P (j + 1) ≤ (T / 8) * P n :=
            mul_le_mul (S.δ_le j) hPj (P_pos _).le (by have := S.hT; positivity)
          have h2 : δ T j * P (j + 1) * (S.K (j + 1)) ^ 2 ≤ (T / 8) * P n * (S.K m0) ^ 2 :=
            mul_le_mul h1 hKj (sq_nonneg _) (by have := S.hT; have := P_pos n; positivity)
          exact mul_le_mul_of_nonneg_right h2 (by linarith [S.hD₀])
      _ ≤ (T / 8) * P n * ((S.K n) ^ 2 / (S.K m0) ^ S.γ) * D₀ := by
          have := S.hT; have := P_pos n; have := S.hD₀
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrat (by positivity)) (by linarith)
      _ = (T / 8) * P n * (S.K n) ^ 2 * D₀ / (S.K m0) ^ S.γ := by ring
  have hsum_le : (∑ j ∈ Finset.range m0, δ T j * P (j + 1) * (S.K (j + 1)) ^ 2 * D₀) ≤
      ((m0 : ℝ) + 1) * ((T / 8) * P n * (S.K n) ^ 2 * D₀ / (S.K m0) ^ S.γ) := by
    calc (∑ j ∈ Finset.range m0, δ T j * P (j + 1) * (S.K (j + 1)) ^ 2 * D₀)
        ≤ ∑ _j ∈ Finset.range m0, ((T / 8) * P n * (S.K n) ^ 2 * D₀ / (S.K m0) ^ S.γ) :=
          Finset.sum_le_sum hterm
      _ = (m0 : ℝ) * ((T / 8) * P n * (S.K n) ^ 2 * D₀ / (S.K m0) ^ S.γ) := by simp
      _ ≤ ((m0 : ℝ) + 1) * ((T / 8) * P n * (S.K n) ^ 2 * D₀ / (S.K m0) ^ S.γ) := by
          refine mul_le_mul_of_nonneg_right (by linarith) ?_
          have := S.hT; have := P_pos n; have := S.K_pos m0; have := S.hD₀; positivity
  have hκ_bd : κ * ((S.K n) ^ 2 * δ T m0) ≤ 1 := by
    have := hκ.le; dsimp only [κThresh] at this
    exact (le_div_iff₀ (by have := S.K_pos n; have := S.δ_pos m0; positivity)).mp this
  have hnum_le : 1000 * ((m0 : ℝ) + 1) * (T / 8) * P n * D₀ / (q₀ * δ T m0) ≤ (S.K m0) ^ S.γ := by
    have hPm : P n ≤ (80000 * ((m0 : ℝ) + 1) ^ 4) ^ (m0 + 1) := by rw [← hm0_succ]; exact P_le m0
    have hδ_inv : (T / 8) / δ T m0 = 2 ^ (m0 + 1) := by
      dsimp only [δ]; rw [one_div, inv_pow]; field_simp [S.hT.ne']
    have hrew : 1000 * ((m0 : ℝ) + 1) * (T / 8) * P n * D₀ / (q₀ * δ T m0) =
        (1000 * D₀ / q₀) * (((m0 : ℝ) + 1) * (2 ^ (m0 + 1) * P n)) := by
      have : 1000 * ((m0 : ℝ) + 1) * (T / 8) * P n * D₀ / (q₀ * δ T m0) =
          (1000 * D₀ / q₀) * (((m0 : ℝ) + 1) * (((T / 8) / δ T m0) * P n)) := by ring
      rw [this, hδ_inv]
    rw [hrew]
    have hfac_le : ((m0 : ℝ) + 1) * (2 ^ (m0 + 1) * P n) ≤
        (160000 * ((m0 : ℝ) + 1) ^ 6) ^ (m0 + 1) := by
      calc ((m0 : ℝ) + 1) * (2 ^ (m0 + 1) * P n)
          ≤ ((m0 : ℝ) + 1) * (2 ^ (m0 + 1) * (80000 * ((m0 : ℝ) + 1) ^ 4) ^ (m0 + 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hPm (by positivity)) (by positivity)
        _ = 160000 ^ (m0 + 1) * ((m0 : ℝ) + 1) ^ (4 * (m0 + 1) + 1) := by
            rw [← mul_pow, show (2 : ℝ) * (80000 * ((m0 : ℝ) + 1) ^ 4) =
              160000 * ((m0 : ℝ) + 1) ^ 4 by ring, mul_pow, ← pow_mul, pow_add]; ring
        _ ≤ 160000 ^ (m0 + 1) * ((m0 : ℝ) + 1) ^ (6 * (m0 + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
        _ = (160000 * ((m0 : ℝ) + 1) ^ 6) ^ (m0 + 1) := by rw [mul_pow, ← pow_mul]
    exact (mul_le_mul S.hC₁_1000 hfac_le (by have := P_pos n; positivity)
      (by linarith [S.hC₁_ge1])).trans (S.K_super hm0_ge1)
  have hmul_q : 1000 * ((m0 : ℝ) + 1) * ((T / 8) * P n * D₀ / (S.K m0) ^ S.γ) ≤ q₀ * δ T m0 := by
    have h1 := (div_le_iff₀ (mul_pos S.hq₀ (S.δ_pos m0))).mp hnum_le
    have h2 := (div_le_iff₀ (Real.rpow_pos_of_pos (S.K_pos m0) S.γ)).mpr (by linarith :
      1000 * ((m0 : ℝ) + 1) * ((T / 8) * P n * D₀) ≤ q₀ * δ T m0 * (S.K m0) ^ S.γ)
    linarith [show 1000 * ((m0 : ℝ) + 1) * ((T / 8) * P n * D₀ / (S.K m0) ^ S.γ) =
      1000 * ((m0 : ℝ) + 1) * ((T / 8) * P n * D₀) / (S.K m0) ^ S.γ by ring]
  calc κ * (∑ j ∈ Finset.range m0, δ T j * P (j + 1) * (S.K (j + 1)) ^ 2 * D₀)
      ≤ κ * (((m0 : ℝ) + 1) * ((T / 8) * P n * (S.K n) ^ 2 * D₀ / (S.K m0) ^ S.γ)) :=
        mul_le_mul_of_nonneg_left hsum_le hκ0.le
    _ = (κ * (S.K n) ^ 2) * (((m0 : ℝ) + 1) * ((T / 8) * P n * D₀ / (S.K m0) ^ S.γ)) := by ring
    _ ≤ (κ * (S.K n) ^ 2) * (q₀ * δ T m0 / 1000) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = (κ * ((S.K n) ^ 2 * δ T m0)) * (q₀ / 1000) := by ring
    _ ≤ 1 * (q₀ / 1000) := mul_le_mul_of_nonneg_right hκ_bd (by have := S.hq₀; positivity)
    _ = q₀ / 1000 := one_mul _

private lemma curr_epoch_err {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (_hκ0 : 0 < κ) (hκ : κ < S.κThresh n) :
    κ * (S.τ n * P (n + 1) * (S.K (n + 1)) ^ 2 * D₀) ≤ q₀ / 100 := by
  have hn0 : n ≠ 0 := by omega
  have hτn : S.τ n = M n / S.K n := by simp [τ, hn0, A]
  have hK_pow : (S.K (n + 1)) ^ 2 / ((S.K n) ^ 2 * S.K n) ≤ 1 / (S.K n) ^ S.γ := by
    rw [S.K_succ_rpow hn, ← Real.rpow_natCast (S.K n ^ S.β) 2, ← Real.rpow_mul (S.K_pos n).le,
      show (S.K n) ^ 2 * S.K n = (S.K n) ^ (3 : ℝ) by
        rw [show (S.K n) ^ 2 * S.K n = (S.K n) ^ (3 : ℕ) by ring, ← Real.rpow_natCast]
        norm_num,
      ← Real.rpow_sub (S.K_pos n), one_div, ← Real.rpow_neg (S.K_pos n).le]
    exact Real.rpow_le_rpow_of_exponent_le (S.K_ge1 n)
      (by push_cast; linarith [S.h2β3, S.hγ_le_half])
  have hnum : 100 * M n * P (n + 1) * D₀ / (q₀ * δ T (n - 1)) ≤ (S.K n) ^ S.γ := by
    have hδ_inv : 1 / δ T (n - 1) = (8 / T) * 2 ^ n := by
      simp only [δ, Nat.sub_add_cancel hn, one_div, inv_pow]; field_simp [S.hT.ne']
    have hrew : 100 * M n * P (n + 1) * D₀ / (q₀ * δ T (n - 1)) =
        (12800 * D₀ / (T * q₀)) * (((n : ℝ) + 1) ^ 2 * (2 ^ n * P (n + 1))) := by
      have : 100 * M n * P (n + 1) * D₀ / (q₀ * δ T (n - 1)) =
          (100 * M n * P (n + 1) * D₀ / q₀) * (1 / δ T (n - 1)) := by ring
      rw [this, hδ_inv]; dsimp only [M]; ring
    rw [hrew]
    have hfac_le : ((n : ℝ) + 1) ^ 2 * (2 ^ n * P (n + 1)) ≤
        (160000 * ((n : ℝ) + 1) ^ 6) ^ (n + 1) := by
      have h2n : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)
      calc ((n : ℝ) + 1) ^ 2 * (2 ^ n * P (n + 1))
          ≤ ((n : ℝ) + 1) ^ 2 * (2 ^ (n + 1) * (80000 * ((n : ℝ) + 1) ^ 4) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul h2n (P_le n) (P_pos _).le (by positivity)) (by positivity)
        _ = 160000 ^ (n + 1) * ((n : ℝ) + 1) ^ (4 * (n + 1) + 2) := by
            rw [← mul_pow, show (2 : ℝ) * (80000 * ((n : ℝ) + 1) ^ 4) =
              160000 * ((n : ℝ) + 1) ^ 4 by ring, mul_pow, ← pow_mul, pow_add]; ring
        _ ≤ 160000 ^ (n + 1) * ((n : ℝ) + 1) ^ (6 * (n + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) (by positivity)
        _ = (160000 * ((n : ℝ) + 1) ^ 6) ^ (n + 1) := by rw [mul_pow, ← pow_mul]
    have h12800 : 12800 * D₀ / (T * q₀) ≤ S.C₁ := by
      have : 12800 * D₀ / (T * q₀) ≤ 130000 * D₀ / (T * q₀) :=
        div_le_div_of_nonneg_right (by linarith [S.hD₀]) (mul_pos S.hT S.hq₀).le
      exact this.trans S.hC₁_big
    exact (mul_le_mul h12800 hfac_le (by have := P_pos (n + 1); positivity)
      (by linarith [S.hC₁_ge1])).trans (S.K_super hn)
  calc κ * (S.τ n * P (n + 1) * (S.K (n + 1)) ^ 2 * D₀)
      ≤ (1 / ((S.K n) ^ 2 * δ T (n - 1))) * (S.τ n * P (n + 1) * (S.K (n + 1)) ^ 2 * D₀) :=
        mul_le_mul_of_nonneg_right hκ.le
          (by have := S.τ_pos n; have := P_pos (n + 1); have := S.hD₀; positivity)
    _ = (M n * P (n + 1) * D₀ / δ T (n - 1)) * ((S.K (n + 1)) ^ 2 / ((S.K n) ^ 2 * S.K n)) := by
        rw [hτn]; field_simp [(S.K_pos n).ne', (S.δ_pos (n - 1)).ne']
    _ ≤ (M n * P (n + 1) * D₀ / δ T (n - 1)) * (1 / (S.K n) ^ S.γ) := by
        have hnn : 0 ≤ M n * P (n + 1) * D₀ / δ T (n - 1) := by
          have := M_pos n; have := P_pos (n + 1); have := S.δ_pos (n - 1); have := S.hD₀; positivity
        exact mul_le_mul_of_nonneg_left hK_pow hnn
    _ = (100 * M n * P (n + 1) * D₀ / (q₀ * δ T (n - 1))) / (S.K n) ^ S.γ * (q₀ / 100) := by
        field_simp [S.hq₀.ne', (S.δ_pos (n - 1)).ne', (Real.rpow_pos_of_pos (S.K_pos n) S.γ).ne']
    _ ≤ 1 * (q₀ / 100) :=
        mul_le_mul_of_nonneg_right
          ((div_le_one (Real.rpow_pos_of_pos (S.K_pos n) S.γ)).mpr hnum)
          (by have := S.hq₀; positivity)
    _ = q₀ / 100 := one_mul _

/-! ### Velocity properties of `RawSched.uStar` -/

private lemma epoch_unique {n₁ n₂ : ℕ} {t : ℝ}
    (h1 : t ∈ Set.Icc (S.tEpoch n₁) (S.sEpoch n₁))
    (h2 : t ∈ Set.Icc (S.tEpoch n₂) (S.sEpoch n₂)) : n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · have := (S.sEpoch_lt_tEpoch_succ n₁).trans_le (S.tEpoch_strictMono.monotone hlt)
    linarith [h1.2, h2.1]
  · rfl
  · have := (S.sEpoch_lt_tEpoch_succ n₂).trans_le (S.tEpoch_strictMono.monotone hgt)
    linarith [h2.2, h1.1]

private lemma uStar_epoch (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (S.tEpoch n) (S.sEpoch n))
    (x : UnitAddTorus (Fin d)) :
    S.uStar t x = shearVel (S.dir n) (S.dir (n + 1)) (S.tEpoch n) (S.sEpoch n) (S.A n) (S.m n)
      (r n) t x := by
  dsimp only [uStar]
  split_ifs with hex
  · rw [S.epoch_unique (Classical.choose_spec hex) ht]
  · exact absurd ⟨n, ht⟩ hex

private lemma uStar_zero_of_not {t : ℝ} (hnot : ∀ n, t ∉ Set.Icc (S.tEpoch n) (S.sEpoch n))
    (x : UnitAddTorus (Fin d)) : S.uStar t x = 0 := by
  dsimp only [uStar]
  split_ifs with hex
  · obtain ⟨n, hn⟩ := hex; exact absurd hn (hnot n)
  · rfl

private lemma uStar_init_pause {t : ℝ} (ht : t ∈ Set.Icc 0 S.T₀) (x : UnitAddTorus (Fin d)) :
    S.uStar t x = 0 := by
  by_cases hex : ∃ n : ℕ, t ∈ Set.Icc (S.tEpoch n) (S.sEpoch n)
  · obtain ⟨n, hn⟩ := hex
    have hn0 : n = 0 := by
      by_contra hne
      have hlt : S.T₀ < S.tEpoch n := by
        rw [← S.tEpoch_zero]; exact S.tEpoch_strictMono (Nat.pos_of_ne_zero hne)
      linarith [ht.2, hn.1]
    subst hn0; rw [S.uStar_epoch 0 hn x]
    exact shearVel_eq_zero_of_le (S.tEpoch_lt_sEpoch 0)
      (by linarith [ht.2, S.tEpoch_zero]) _ _ _ _ _ _
  · exact S.uStar_zero_of_not (fun n hn ↦ hex ⟨n, hn⟩) x

private lemma uStar_pause (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (S.sEpoch n) (S.tEpoch (n + 1)))
    (x : UnitAddTorus (Fin d)) : S.uStar t x = 0 := by
  by_cases h1 : t = S.sEpoch n
  · subst h1; rw [S.uStar_epoch n ⟨(S.tEpoch_lt_sEpoch n).le, le_rfl⟩ x]
    exact shearVel_eq_zero_of_ge (S.tEpoch_lt_sEpoch n) le_rfl _ _ _ _ _ _
  · by_cases h2 : t = S.tEpoch (n + 1)
    · subst h2; rw [S.uStar_epoch (n + 1) ⟨le_rfl, (S.tEpoch_lt_sEpoch (n + 1)).le⟩ x]
      exact shearVel_eq_zero_of_le (S.tEpoch_lt_sEpoch (n + 1)) le_rfl _ _ _ _ _ _
    · apply S.uStar_zero_of_not; intro k hk
      rcases le_or_gt k n with hle | hgt
      · exact h1 (le_antisymm (hk.2.trans (S.sEpoch_strictMono.monotone hle)) ht.1)
      · exact h2 (le_antisymm ht.2 ((S.tEpoch_strictMono.monotone hgt).trans hk.1))

private lemma uStar_local {t : ℝ} (ht : t ∈ Set.Ico 0 (T / 2)) :
    ∃ n : ℕ, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      ∀ s ∈ U, ∀ x, S.uStar s x =
        shearVel (S.dir n) (S.dir (n + 1)) (S.tEpoch n) (S.sEpoch n) (S.A n) (S.m n) (r n) s x := by
  have hex_gt : ∃ k : ℕ, t < S.tEpoch k := ((tendsto_order.mp S.tEpoch_tendsto).1 t ht.2).exists
  have hk_spec : t < S.tEpoch (Nat.find hex_gt) := Nat.find_spec hex_gt
  have hk_min : ∀ m < Nat.find hex_gt, S.tEpoch m ≤ t :=
    fun m hm ↦ not_lt.mp (Nat.find_min hex_gt hm)
  generalize Nat.find hex_gt = k at hk_spec hk_min
  cases k with
  | zero =>
      refine ⟨0, Set.Iio (S.tEpoch 1), isOpen_Iio,
        hk_spec.trans (S.tEpoch_strictMono Nat.zero_lt_one), fun s hs x ↦ ?_⟩
      by_cases hmem : s ∈ Set.Icc (S.tEpoch 0) (S.sEpoch 0)
      · exact S.uStar_epoch 0 hmem x
      · have hnot : ∀ j, s ∉ Set.Icc (S.tEpoch j) (S.sEpoch j) := fun j hj ↦ by
          cases j with
          | zero => exact hmem hj
          | succ j' =>
              have hle : S.tEpoch 1 ≤ S.tEpoch (j' + 1) :=
                S.tEpoch_strictMono.monotone (Nat.succ_pos j')
              linarith [Set.mem_Iio.mp hs, hj.1]
        rw [S.uStar_zero_of_not hnot x,
          shearVel_eq_zero_of_not_mem (S.tEpoch_lt_sEpoch 0) (fun h ↦ hmem ⟨h.1.le, h.2.le⟩)]
  | succ n =>
      have hle_n : S.tEpoch n ≤ t := hk_min n (Nat.lt_succ_self n)
      let lo : ℝ := if h : n = 0 then -1 else S.sEpoch (n - 1)
      have hlo_lt : lo < S.tEpoch n := by
        dsimp only [lo]; split_ifs with hn0
        · subst hn0; linarith [S.tEpoch_zero, S.T₀_pos]
        · have hsub : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)
          simpa [hsub] using S.sEpoch_lt_tEpoch_succ (n - 1)
      refine ⟨n, Set.Ioo lo (S.tEpoch (n + 1)), isOpen_Ioo, ⟨hlo_lt.trans_le hle_n, hk_spec⟩,
        fun s hs x ↦ ?_⟩
      by_cases hmem : s ∈ Set.Icc (S.tEpoch n) (S.sEpoch n)
      · exact S.uStar_epoch n hmem x
      · have hnot : ∀ j, s ∉ Set.Icc (S.tEpoch j) (S.sEpoch j) := fun j hj ↦ by
          rcases lt_trichotomy j n with hlt | rfl | hgt
          · have hn0 : n ≠ 0 := by omega
            have hlo_eq : lo = S.sEpoch (n - 1) := by simp [lo, hn0]
            have hle : S.sEpoch j ≤ lo := by
              rw [hlo_eq]; exact S.sEpoch_strictMono.monotone (by omega)
            linarith [hs.1, hj.2]
          · exact hmem hj
          · have : S.tEpoch (n + 1) ≤ S.tEpoch j := S.tEpoch_strictMono.monotone hgt
            linarith [hs.2, hj.1]
        rw [S.uStar_zero_of_not hnot x,
          shearVel_eq_zero_of_not_mem (S.tEpoch_lt_sEpoch n) (fun h ↦ hmem ⟨h.1.le, h.2.le⟩)]

private lemma uStar_div : ∀ t ∈ Set.Ico 0 (T / 2), IsDivergenceFree (S.uStar t) := fun t ht ↦ by
  obtain ⟨n, U, _, htU, hagree⟩ := S.uStar_local ht
  rw [show S.uStar t = shearVel (S.dir n) (S.dir (n + 1)) (S.tEpoch n) (S.sEpoch n) (S.A n)
    (S.m n) (r n) t from funext (hagree t htU)]
  exact isDivergenceFree_shearVel (S.hdir n) _ _ _ _ _ _

private lemma uStar_smooth : SmoothOnHalfInterval T S.uStar := fun i p hp ↦ by
  obtain ⟨n, U, hU_open, hpU, hagree⟩ := S.uStar_local hp.1
  have hshear := (contDiff_shearVel (S.dir n) (S.dir (n + 1)) (S.tEpoch n) (S.sEpoch n) (S.A n)
    (S.m n) (r n) i).contDiffAt (x := p)
  exact (hshear.congr_of_eventuallyEq (by
    filter_upwards [(hU_open.prod isOpen_univ).mem_nhds ⟨hpU, trivial⟩] with q hq
    exact congrFun (hagree q.1 hq.1 (UnitAddTorus.mk q.2)) i)).contDiffWithinAt

private lemma uStar_bound : ∃ U ≥ 0, ∀ t ∈ Set.Ico 0 (T / 2), ∀ x, ‖S.uStar t x‖ ≤ U := by
  refine ⟨max 2 (2 * S.A 0 / S.τ₀), by positivity, fun t _ x ↦ ?_⟩
  by_cases hex : ∃ n : ℕ, t ∈ Set.Icc (S.tEpoch n) (S.sEpoch n)
  · obtain ⟨n, hn⟩ := hex
    rw [S.uStar_epoch n hn x]
    have h1 := norm_shearVel_le (S.tEpoch_lt_sEpoch n) (S.dir n) (S.dir (n + 1)) (S.A n) (S.m n)
      (r n) t x
    rw [abs_of_pos (S.A_pos n)] at h1
    have h2 := timeBump_le (S.tEpoch_lt_sEpoch n) t
    rw [S.sEpoch_eq n, add_sub_cancel_left] at h2
    have h3 : S.A n * timeBump (S.tEpoch n) (S.sEpoch n) t ≤ S.A n * (2 / S.τ n) :=
      mul_le_mul_of_nonneg_left h2 (S.A_pos n).le
    cases n with
    | zero =>
        have h0 : S.A 0 * (2 / S.τ 0) = 2 * S.A 0 / S.τ₀ := by simp only [τ, ite_true]; ring
        exact (h1.trans h3).trans (by rw [h0]; exact le_max_right 2 _)
    | succ k =>
        have hk : S.A (k + 1) * (2 / S.τ (k + 1)) = 2 := by
          simp only [τ, Nat.succ_ne_zero, ite_false]; field_simp [(S.A_pos (k + 1)).ne']
        exact (h1.trans h3).trans (by rw [hk]; exact le_max_left 2 _)
  · rw [S.uStar_zero_of_not (fun n hn ↦ hex ⟨n, hn⟩) x, norm_zero]; positivity

private lemma uStar_linfty : MemLinftyHalfSpacetime T S.uStar := by
  obtain ⟨Ubd, _, hUbd⟩ := S.uStar_bound
  have hcont_Ico : ContinuousOn (Function.uncurry S.uStar) (Set.Ico 0 (T / 2) ×ˢ Set.univ) := by
    have hquot : IsOpenQuotientMap (Prod.map (id : ℝ → ℝ) (@UnitAddTorus.mk d)) :=
      IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk
    intro ⟨t, x⟩ ⟨ht, _⟩
    obtain ⟨n, U, hU_open, htU, hagree⟩ := S.uStar_local ht
    have hsh_cont : Continuous (Function.uncurry (shearVel (S.dir n) (S.dir (n + 1))
        (S.tEpoch n) (S.sEpoch n) (S.A n) (S.m n) (r n))) := by
      rw [← hquot.continuous_comp_iff]
      exact continuous_pi fun i ↦ (contDiff_shearVel (S.dir n) (S.dir (n + 1)) (S.tEpoch n)
        (S.sEpoch n) (S.A n) (S.m n) (r n) i).continuous
    exact (hsh_cont.continuousAt.congr (by
      filter_upwards [(hU_open.prod isOpen_univ).mem_nhds ⟨htU, trivial⟩] with q hq
      exact (hagree q.1 hq.1 q.2).symm)).continuousWithinAt
  have hmeas_Ico : AEStronglyMeasurable (Function.uncurry S.uStar)
      ((volume.restrict (Set.Ico 0 (T / 2))).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hcont_Ico.aestronglyMeasurable (measurableSet_Ico.prod MeasurableSet.univ)
  have hvol_eq : (volume.restrict (Set.Icc 0 (T / 2)) : Measure ℝ) =
      volume.restrict (Set.Ico 0 (T / 2)) := Measure.restrict_congr_set Ico_ae_eq_Icc.symm
  rw [memLinftyHalfSpacetime_iff, hvol_eq]
  refine MemLp.of_bound hmeas_Ico Ubd ?_
  have hae : ∀ᵐ p : ℝ × UnitAddTorus (Fin d) ∂((volume.restrict (Set.Ico 0 (T / 2))).prod volume),
      p.1 ∈ Set.Ico 0 (T / 2) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (measurableSet_Ico.prod MeasurableSet.univ)] with p hp
    exact hp.1
  filter_upwards [hae] with p hp; exact hUbd p.1 hp p.2

private lemma uStar_holder : MemL1Holder (T / 2) α S.uStar := by
  let g_term : ℕ → ℝ → ℝ := fun n t ↦
    Set.indicator (Set.Ioo (S.tEpoch n) (S.sEpoch n))
      (fun s ↦ S.A n * timeBump (S.tEpoch n) (S.sEpoch n) s * (4 * (S.m n : ℝ)) ^ (α : ℝ) * 2) t
  have hg_nn : ∀ n t, 0 ≤ g_term n t := fun n t ↦
    Set.indicator_nonneg (fun s _ ↦ by
      have := S.A_pos n; have := timeBump_nonneg (S.tEpoch_lt_sEpoch n) s; positivity) t
  let K_hold : ℝ → ℝ≥0 := fun t ↦ ⟨∑' n : ℕ, g_term n t, tsum_nonneg fun n ↦ hg_nn n t⟩
  have hK_eq : ∀ n, ∀ t ∈ Set.Icc (S.tEpoch n) (S.sEpoch n), (K_hold t : ℝ) =
      S.A n * timeBump (S.tEpoch n) (S.sEpoch n) t * (4 * (S.m n : ℝ)) ^ (α : ℝ) * 2 := by
    intro n t ht
    change (∑' k : ℕ, g_term k t) = _
    by_cases ht_oo : t ∈ Set.Ioo (S.tEpoch n) (S.sEpoch n)
    · rw [tsum_eq_single n fun k hkn ↦ by
        dsimp only [g_term]
        exact Set.indicator_of_notMem
          (fun (hk : t ∈ Set.Ioo (S.tEpoch k) (S.sEpoch k)) ↦
            hkn (S.epoch_unique ⟨hk.1.le, hk.2.le⟩ ht)) _]
      simp [g_term, ht_oo]
    · have htb0 : timeBump (S.tEpoch n) (S.sEpoch n) t = 0 := by
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · exact timeBump_eq_zero_of_le (S.tEpoch_lt_sEpoch n) le_rfl
        · exact timeBump_eq_zero_of_ge (S.tEpoch_lt_sEpoch n) (not_lt.mp fun h ↦ ht_oo ⟨hlt, h⟩)
      have hall0 : ∀ k, g_term k t = 0 := fun k ↦ by
        by_cases hk : t ∈ Set.Ioo (S.tEpoch k) (S.sEpoch k)
        · exact absurd (S.epoch_unique ⟨hk.1.le, hk.2.le⟩ ht ▸ hk) ht_oo
        · exact Set.indicator_of_notMem hk _
      simp [hall0, htb0]
  have hK_int : Integrable (fun t : ℝ ↦ (K_hold t : ℝ)) volume := by
    have hg_meas : ∀ n, Measurable (g_term n) := fun n ↦
      (((continuous_const.mul (contDiff_timeBump (S.tEpoch n) (S.sEpoch n)).continuous).mul
        continuous_const).mul continuous_const).measurable.indicator measurableSet_Ioo
    have hpoint : ∀ t : ℝ, ENNReal.ofReal (K_hold t : ℝ) =
        ∑' n : ℕ, ENNReal.ofReal (g_term n t) := fun t ↦ by
      by_cases hex : ∃ n : ℕ, t ∈ Set.Ioo (S.tEpoch n) (S.sEpoch n)
      · obtain ⟨n, hn⟩ := hex
        have h0 : ∀ k ≠ n, g_term k t = 0 := fun k hkn ↦ by
          dsimp only [g_term]
          exact Set.indicator_of_notMem
            (fun (hk : t ∈ Set.Ioo (S.tEpoch k) (S.sEpoch k)) ↦
              hkn (S.epoch_unique ⟨hk.1.le, hk.2.le⟩ ⟨hn.1.le, hn.2.le⟩)) _
        change ENNReal.ofReal (∑' k, g_term k t) = _
        rw [tsum_eq_single n h0, tsum_eq_single n fun k hkn ↦ by simp [h0 k hkn]]
      · have h0 : ∀ k, g_term k t = 0 := fun k ↦ Set.indicator_of_notMem (fun hk ↦ hex ⟨k, hk⟩) _
        change ENNReal.ofReal (∑' k, g_term k t) = _; simp [h0]
    have hK_meas : Measurable (fun t : ℝ ↦ (K_hold t : ℝ)) := by
      have h1 : (fun t : ℝ ↦ (K_hold t : ℝ)) = fun t ↦ (ENNReal.ofReal (K_hold t : ℝ)).toReal :=
        funext fun t ↦ (ENNReal.toReal_ofReal (K_hold t).coe_nonneg).symm
      rw [h1]
      refine Measurable.ennreal_toReal ?_
      have hsup : (fun t : ℝ ↦ ENNReal.ofReal (K_hold t : ℝ)) =
          fun t ↦ ⨆ N : ℕ, ∑ n ∈ Finset.range N, ENNReal.ofReal (g_term n t) :=
        funext fun t ↦ by rw [hpoint t, ENNReal.tsum_eq_iSup_nat]
      rw [hsup]
      exact Measurable.iSup fun N ↦ Finset.measurable_sum _ fun n _ ↦
        ENNReal.measurable_ofReal.comp (hg_meas n)
    have hlint : (∫⁻ t : ℝ, ENNReal.ofReal (K_hold t : ℝ) ∂volume) < ⊤ := by
      simp_rw [hpoint]
      rw [lintegral_tsum (f := fun n t ↦ ENNReal.ofReal (g_term n t))
        fun n ↦ (ENNReal.measurable_ofReal.comp (hg_meas n)).aemeasurable]
      have hterm_int : ∀ n : ℕ, (∫⁻ t : ℝ, ENNReal.ofReal (g_term n t) ∂volume) =
          ENNReal.ofReal (S.A n * (4 * (S.m n : ℝ)) ^ (α : ℝ) * 2) := fun n ↦ by
        dsimp only [g_term]
        rw [lintegral_ofReal_indicator_Ioo_eq (S.tEpoch_lt_sEpoch n).le
          (f := fun s ↦ S.A n * timeBump (S.tEpoch n) (S.sEpoch n) s *
            (4 * (S.m n : ℝ)) ^ (α : ℝ) * 2)
          (((continuous_const.mul (contDiff_timeBump (S.tEpoch n) (S.sEpoch n)).continuous).mul
            continuous_const).mul continuous_const)
          (fun s ↦ by
            have := S.A_pos n; have := timeBump_nonneg (S.tEpoch_lt_sEpoch n) s; positivity)]
        congr 1
        have h1 : (∫ s in S.tEpoch n..S.sEpoch n,
            S.A n * timeBump (S.tEpoch n) (S.sEpoch n) s * (4 * (S.m n : ℝ)) ^ (α : ℝ) * 2) =
            (S.A n * (4 * (S.m n : ℝ)) ^ (α : ℝ) * 2) *
              ∫ s in S.tEpoch n..S.sEpoch n, timeBump (S.tEpoch n) (S.sEpoch n) s := by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun s _ ↦ by ring
        have hint_one :
            (∫ s in S.tEpoch n..S.sEpoch n, timeBump (S.tEpoch n) (S.sEpoch n) s) = 1 := by
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (a := S.tEpoch n) (b := S.sEpoch n)
            (fun s _ ↦ hasDerivAt_timeBumpInt (S.tEpoch_lt_sEpoch n) s)
            ((contDiff_timeBump (S.tEpoch n) (S.sEpoch n)).continuous.intervalIntegrable _ _)
          rw [timeBumpInt_right (S.tEpoch_lt_sEpoch n), timeBumpInt_left, sub_zero] at hftc
          exact hftc
        rw [h1, hint_one, mul_one]
      simp_rw [hterm_int]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by have := S.A_pos n; positivity)
        S.holder_summable]
      exact ENNReal.ofReal_lt_top
    exact ⟨hK_meas.aestronglyMeasurable, by
      simpa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t ↦ (K_hold t).coe_nonneg)]
        using hlint⟩
  refine ⟨K_hold, hK_int.integrableOn, ?_⟩
  filter_upwards with t
  by_cases hex : ∃ n : ℕ, t ∈ Set.Icc (S.tEpoch n) (S.sEpoch n)
  · obtain ⟨n, hn⟩ := hex
    have hu_eq : S.uStar t =
        shearVel (S.dir n) (S.dir (n + 1)) (S.tEpoch n) (S.sEpoch n) (S.A n) (S.m n) (r n) t :=
      funext (S.uStar_epoch n hn)
    rw [hu_eq]
    have hK_val : K_hold t =
        ⟨S.A n * timeBump (S.tEpoch n) (S.sEpoch n) t * (4 * (S.m n : ℝ)) ^ (α : ℝ) * 2,
          by have := S.A_pos n; have := timeBump_nonneg (S.tEpoch_lt_sEpoch n) t; positivity⟩ :=
      NNReal.eq (hK_eq n t hn)
    rw [hK_val]
    exact ⟨holderWith_shearVel S.hα.le (S.tEpoch_lt_sEpoch n) (S.A_pos n).le (S.m_ge_one n)
        (S.dir n) (S.dir (n + 1)) (r n) t,
      fun x ↦ norm_shearVel_le_holderConst (S.tEpoch_lt_sEpoch n) (S.A_pos n).le (S.m_ge_one n)
        (S.dir n) (S.dir (n + 1)) (r n) t x⟩
  · rw [show S.uStar t = 0 from funext (S.uStar_zero_of_not (fun n hn ↦ hex ⟨n, hn⟩))]
    exact ⟨fun x y ↦ by simp, fun x ↦ by simp⟩

end RawSched

public section

/-- Existence of a complete `ShearSchedule` for any `α < 1`, `T > 0`, `q₀ > 0`, `D₀ ≥ 1`, and
alternating direction sequence `dir`. -/
theorem exists_shearSchedule {d : ℕ} {α : ℝ≥0} (hα : α < 1) {T q₀ D₀ : ℝ}
    (hT : 0 < T) (hq₀ : 0 < q₀) (hD₀ : 1 ≤ D₀)
    (dir : ℕ → Fin d) (hdir : ∀ n, dir n ≠ dir (n + 1)) :
    ∃ S : ShearSchedule d α T q₀ D₀, S.dir = dir := by
  have hα_lt : (α : ℝ) < 1 := by exact_mod_cast hα
  have hα_nn : (0 : ℝ) ≤ (α : ℝ) := α.coe_nonneg
  let β : ℝ := 1 + (1 - (α : ℝ)) / 4
  have hβ1 : 1 < β := by dsimp only [β]; linarith
  have hαβ : (α : ℝ) * β < 1 := by
    have h1 : 1 - (α : ℝ) * β = (1 - (α : ℝ)) * (1 - (α : ℝ) / 4) := by dsimp only [β]; ring
    nlinarith
  have h2β3 : 2 * β - 3 ≤ -(1 / 2 : ℝ) := by dsimp only [β]; linarith
  let γ : ℝ := min (2 * (β - 1)) (min (1 / 2 : ℝ) (1 - (α : ℝ) * β))
  have hγ_pos : 0 < γ := lt_min (by linarith) (lt_min (by norm_num) (by linarith))
  let C₀ : ℝ := max 1 (max (16 * D₀ / q₀) (2000 * T * D₀ / (q₀ * ((T / 8) * (1 / 2 : ℝ) ^ 1))))
  let C₁ : ℝ := max 1 (max (256 / T) (max 400
    (max (8 * D₀ / q₀) (max (130000 * D₀ / (T * q₀)) (1000 * D₀ / q₀)))))
  obtain ⟨R, hR4, hR_C₀, hR_super⟩ := exists_base_ge_superexp hβ1 hγ_pos
    (le_max_left _ _) (le_max_left _ _) (by norm_num : (1 : ℝ) ≤ 160000)
  let S : RawSched d α T q₀ D₀ := {
    hα := hα, hT := hT, hq₀ := hq₀, hD₀ := hD₀, dir := dir, hdir := hdir,
    β := β, γ := γ, C₀ := C₀, C₁ := C₁, R := R,
    hβ1 := hβ1, h2β3 := h2β3, hγ_pos := hγ_pos,
    hγ_le_2β := min_le_left _ _,
    hγ_le_half := (min_le_right _ _).trans (min_le_left _ _),
    hγ_le_αβ := (min_le_right _ _).trans (min_le_right _ _),
    hC₀_ge1 := le_max_left _ _,
    hC₀_16 := (le_max_left _ _).trans (le_max_right _ _),
    hC₀_init := (le_max_right _ _).trans (le_max_right _ _),
    hC₁_ge1 := le_max_left _ _,
    hC₁_T := (le_max_left _ _).trans (le_max_right _ _),
    hC₁_400 := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)),
    hC₁_8 := (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))),
    hC₁_big := (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
    hC₁_1000 := (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))),
    hR4 := hR4, hR_C₀ := hR_C₀, hR_super := hR_super }
  exact ⟨{
    dir := dir, K := S.K, A := S.A, m := S.m, r := RawSched.r, τ := S.τ, δ := RawSched.δ T,
    T₀ := S.T₀, tEpoch := S.tEpoch, sEpoch := S.sEpoch, P := RawSched.P, κThresh := S.κThresh,
    uStar := S.uStar, dir_ne := hdir, K_zero := S.K_zero, K_pos := S.K_pos, K_mono := S.K_mono,
    A_pos := S.A_pos, r_pos := RawSched.r_pos, r_lt := RawSched.r_lt, m_ge_one := S.m_ge_one,
    two_K_le_m := S.two_K_le_m, P_zero := RawSched.P_zero, P_pos := RawSched.P_pos,
    dirichlet_factor := S.dirichlet_factor, osc_err := S.osc_err, high_tail_err := S.high_tail_err,
    T₀_pos := S.T₀_pos, T₀_lt := S.T₀_lt, tEpoch_zero := S.tEpoch_zero, τ_pos := S.τ_pos,
    δ_pos := S.δ_pos, sEpoch_eq := S.sEpoch_eq, tEpoch_succ := S.tEpoch_succ,
    sEpoch_strictMono := S.sEpoch_strictMono, sEpoch_lt_half := S.sEpoch_lt_half,
    tEpoch_lt_half := S.tEpoch_lt_half, sEpoch_tendsto := S.sEpoch_tendsto,
    κThresh_pos := fun _ hn ↦ S.κThresh_pos hn, κThresh_eq := fun _ _ ↦ rfl,
    κThresh_antitone := fun hp hpq ↦ S.κThresh_antitone hp hpq,
    κThresh_tendsto := S.κThresh_tendsto, init_heat_err := fun _ h0 h1 ↦ S.init_heat_err h0 h1,
    epoch0_err := fun _ h0 h1 ↦ S.epoch0_err h0 h1,
    prev_epochs_err := fun _ hn2 _ h0 h1 ↦ S.prev_epochs_err hn2 h0 h1,
    prev_pauses_err := fun _ hn2 _ h0 h1 ↦ S.prev_pauses_err hn2 h0 h1,
    curr_epoch_err := fun _ hn _ h0 h1 ↦ S.curr_epoch_err hn h0 h1,
    admissible := ⟨S.uStar_div, S.uStar_smooth, S.uStar_holder, S.uStar_linfty⟩,
    uStar_bound := S.uStar_bound, uStar_init_pause := fun _ ht ↦ S.uStar_init_pause ht,
    uStar_pause := fun n _ ht ↦ S.uStar_pause n ht,
    uStar_epoch := fun n _ ht ↦ S.uStar_epoch n ht }, rfl⟩

end

end PaperLib.PassiveScalarTransport
