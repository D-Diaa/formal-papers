module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SubharmonicLDT
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.DiophantineErgodic
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.AvalanchePrinciple
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Avalanche Principle Bootstrap for Zero-Beta Irrational Frequencies

This module implements the multiscale Large-Deviation + Avalanche-Principle bootstrap for
analytic $1$-periodic $\mathrm{SL}(2, \mathbb{C})$ cocycles at irrational frequencies $\alpha$
with $\beta(\alpha) = 0$ (subexponential continued-fraction denominator growth):

1. `Dynamics.lyapAvg`: finite-scale averaged Lyapunov exponent $L_n(\beta) =
   \frac{1}{n} \int_0^1 \log \|B_n(\beta, x)\|\,dx$, with subadditivity, remainder stability,
   and continuity in $\beta$.
2. `avalanche_multi_step` and `avalanche_quad_step`: deterministic + probabilistic avalanche
   recurrence reducing the defect $D(m) = L_m - L_{2m}$ by a factor $3/4$ while controlling
   the corrected quantity $Q(m) = L_m - 6 D(m)$.
3. `Dynamics.avalanche_bootstrap_zero_beta`: for $\beta(\alpha) = 0$ and any height
   $y \in (-\delta_0, \delta_0)$ with $L(\alpha, A_y) > 0$, we obtain
   $L_{2 q_j}(p_j / q_j) \ge L(\alpha, A_y) - \eta$ for all sufficiently large $j$.
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real Interval Matrix Matrix.Norms.L2Operator

local notation "SL2ℂ" => Matrix.SpecialLinearGroup (Fin 2) ℂ
local notation "Mat2ℂ" => Matrix (Fin 2) (Fin 2) ℂ

namespace Dynamics

/-! ### 1. Finite-Scale Averaged Lyapunov Exponents -/

section LyapAvgBasics

/-- Finite-scale averaged Lyapunov exponent for a complexified cocycle along the real axis. -/
@[expose] noncomputable def lyapAvg (B : ℂ → SL2ℂ) (β : ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1,
    (n : ℝ)⁻¹ * Real.log ‖(TransferCocycle.complexIterate β B n (x : ℂ) : Mat2ℂ)‖

private lemma continuous_log_norm_complexIterate {r : ℝ} {B : ℂ → SL2ℂ}
    (hB : TransferCocycle.IsAnalyticCocycle r B) (β : ℝ) (n : ℕ) :
    Continuous
      (fun x : ℝ ↦
        Real.log ‖(TransferCocycle.complexIterate β B n (x : ℂ) : Mat2ℂ)‖) := by
  have hr : 0 < r := (TransferCocycle.isAnalyticCocycle_iff.mp hB).1
  refine Continuous.log ?_ fun x ↦
    (lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)).ne'
  have hd := (TransferCocycle.differentiableOn_complexIterate (α := β) hB n).continuousOn
  exact continuous_norm.comp (hd.comp_continuous Complex.continuous_ofReal fun x ↦ by
    rw [TransferCocycle.mem_horizontalStrip]
    simpa only [Complex.ofReal_im, abs_zero] using hr)

private lemma periodic_log_norm_complexIterate {r : ℝ} {B : ℂ → SL2ℂ}
    (hB : TransferCocycle.IsAnalyticCocycle r B) (β : ℝ) (n : ℕ) :
    Function.Periodic
      (fun x : ℝ ↦
        Real.log ‖(TransferCocycle.complexIterate β B n (x : ℂ) : Mat2ℂ)‖) 1 := by
  have hr : 0 < r := (TransferCocycle.isAnalyticCocycle_iff.mp hB).1
  intro x
  have hmem : (x : ℂ) ∈ TransferCocycle.horizontalStrip r := by
    rw [TransferCocycle.mem_horizontalStrip]
    simpa only [Complex.ofReal_im, abs_zero] using hr
  have hper := TransferCocycle.periodic_complexIterate (α := β) hB n (x : ℂ) hmem
  have hcast : ((x + 1 : ℝ) : ℂ) = (x : ℂ) + 1 := by push_cast; ring
  dsimp only
  rw [hcast, hper]

private lemma norm_complexIterate_le_exp {r M : ℝ} {B : ℂ → SL2ℂ}
    (hr : 0 < r)
    (hbound : ∀ z ∈ TransferCocycle.horizontalStrip r, ‖(B z : Mat2ℂ)‖ ≤ Real.exp M)
    (β : ℝ) (n : ℕ) (x : ℝ) :
    ‖(TransferCocycle.complexIterate β B n (x : ℂ) : Mat2ℂ)‖ ≤
      Real.exp ((n : ℝ) * M) := by
  induction n with
  | zero =>
    simp only [TransferCocycle.complexIterate_zero, Matrix.SpecialLinearGroup.coe_one,
      Nat.cast_zero, zero_mul, Real.exp_zero]
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one, norm_one]
  | succ k ih =>
    rw [TransferCocycle.complexIterate_succ, Matrix.SpecialLinearGroup.coe_mul]
    have hmem : (x : ℂ) + (k : ℂ) * (β : ℂ) ∈ TransferCocycle.horizontalStrip r := by
      rw [TransferCocycle.mem_horizontalStrip]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.natCast_re,
        Complex.natCast_im, Complex.ofReal_re, mul_zero, zero_mul, add_zero, abs_zero]
      exact hr
    calc ‖(B ((x : ℂ) + (k : ℂ) * (β : ℂ)) : Mat2ℂ) *
            (TransferCocycle.complexIterate β B k (x : ℂ) : Mat2ℂ)‖
        ≤ ‖(B ((x : ℂ) + (k : ℂ) * (β : ℂ)) : Mat2ℂ)‖ *
            ‖(TransferCocycle.complexIterate β B k (x : ℂ) : Mat2ℂ)‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ Real.exp M * Real.exp ((k : ℝ) * M) :=
          mul_le_mul (hbound _ hmem) ih (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * M) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

private lemma log_norm_complexIterate_le {r M : ℝ} {B : ℂ → SL2ℂ}
    (hr : 0 < r)
    (hbound : ∀ z ∈ TransferCocycle.horizontalStrip r, ‖(B z : Mat2ℂ)‖ ≤ Real.exp M)
    (β : ℝ) (n : ℕ) (x : ℝ) :
    Real.log ‖(TransferCocycle.complexIterate β B n (x : ℂ) : Mat2ℂ)‖ ≤
      (n : ℝ) * M := by
  have hpos : 0 < ‖(TransferCocycle.complexIterate β B n (x : ℂ) : Mat2ℂ)‖ :=
    lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
  calc Real.log ‖(TransferCocycle.complexIterate β B n (x : ℂ) : Mat2ℂ)‖
      ≤ Real.log (Real.exp ((n : ℝ) * M)) :=
        Real.log_le_log hpos (norm_complexIterate_le_exp hr hbound β n x)
    _ = (n : ℝ) * M := Real.log_exp _

private lemma lyapAvg_nonneg (B : ℂ → SL2ℂ) (β : ℝ) (n : ℕ) : 0 ≤ lyapAvg B β n := by
  dsimp only [lyapAvg]
  refine intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ ?_
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Real.log_nonneg (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _))

private lemma lyapAvg_le_M {r M : ℝ} {B : ℂ → SL2ℂ}
    (hB : TransferCocycle.IsAnalyticCocycle r B)
    (hbound : ∀ z ∈ TransferCocycle.horizontalStrip r, ‖(B z : Mat2ℂ)‖ ≤ Real.exp M)
    (β : ℝ) {n : ℕ} (hn : 0 < n) : lyapAvg B β n ≤ M := by
  have hr : 0 < r := (TransferCocycle.isAnalyticCocycle_iff.mp hB).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcont : Continuous
      (fun x : ℝ ↦ (n : ℝ)⁻¹ *
        Real.log ‖(TransferCocycle.complexIterate β B n (x : ℂ) : Mat2ℂ)‖) :=
    continuous_const.mul (continuous_log_norm_complexIterate hB β n)
  have hconst : (∫ _ in (0 : ℝ)..1, M) = M := by simp
  rw [← hconst]
  refine intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
    intervalIntegrable_const fun x _ ↦ ?_
  calc (n : ℝ)⁻¹ * Real.log ‖(TransferCocycle.complexIterate β B n (x : ℂ) : Mat2ℂ)‖
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * M) :=
        mul_le_mul_of_nonneg_left (log_norm_complexIterate_le hr hbound β n x)
          (inv_nonneg.mpr hn_pos.le)
    _ = M := by field_simp [hn_pos.ne']

private lemma log_norm_complexIterate_block_le (B : ℂ → SL2ℂ) (β : ℝ)
    (k m : ℕ) (x : ℝ) :
    Real.log ‖(TransferCocycle.complexIterate β B (k * m) (x : ℂ) : Mat2ℂ)‖ ≤
      ∑ j ∈ Finset.range k,
        Real.log ‖(TransferCocycle.complexIterate β B m
          ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖ := by
  induction k with
  | zero =>
    simp only [zero_mul, TransferCocycle.complexIterate_zero, Matrix.SpecialLinearGroup.coe_one,
      Finset.range_zero, Finset.sum_empty]
    rw [← Matrix.l2_opNorm_toEuclideanCLM, map_one, norm_one, Real.log_one]
  | succ s ih =>
    rw [Finset.sum_range_succ, show (s + 1) * m = m + s * m by ring,
      TransferCocycle.complexIterate_add, Matrix.SpecialLinearGroup.coe_mul]
    have harg : (x : ℂ) + ((s * m : ℕ) : ℂ) * (β : ℂ) =
        ((x + (s : ℝ) * (m : ℝ) * β : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg]
    have h1 : 0 < ‖(TransferCocycle.complexIterate β B m
        ((x + (s : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have h2 : 0 < ‖(TransferCocycle.complexIterate β B (s * m) (x : ℂ) : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have h12 : 0 < ‖(TransferCocycle.complexIterate β B m
        ((x + (s : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ) *
        (TransferCocycle.complexIterate β B (s * m) (x : ℂ) : Mat2ℂ)‖ := by
      rw [← Matrix.SpecialLinearGroup.coe_mul]
      exact lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have hlog := Real.log_le_log h12 (Matrix.l2_opNorm_mul _ _)
    rw [Real.log_mul h1.ne' h2.ne'] at hlog
    linarith

private lemma integral_shift_periodic_one {f : ℝ → ℝ}
    (hper : Function.Periodic f 1) (a : ℝ) :
    (∫ x in (0 : ℝ)..1, f (x + a)) = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ) a,
    hper.intervalIntegral_add_eq a 0, zero_add]

private lemma lyapAvg_mul_le {r : ℝ} {B : ℂ → SL2ℂ}
    (hB : TransferCocycle.IsAnalyticCocycle r B) (β : ℝ) {k m : ℕ}
    (hk : 0 < k) (hm : 0 < m) :
    lyapAvg B β (k * m) ≤ lyapAvg B β m := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hkm_pos : (0 : ℝ) < ((k * m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hk hm)
  have hcont_km : Continuous
      (fun x : ℝ ↦
        ((k * m : ℕ) : ℝ)⁻¹ *
          Real.log ‖(TransferCocycle.complexIterate β B (k * m) (x : ℂ) : Mat2ℂ)‖) :=
    continuous_const.mul (continuous_log_norm_complexIterate hB β (k * m))
  have hcont_m := continuous_log_norm_complexIterate hB β m
  have hper_m := periodic_log_norm_complexIterate hB β m
  have hterm_int : ∀ j ∈ Finset.range k,
      IntervalIntegrable
        (fun x : ℝ ↦
          Real.log ‖(TransferCocycle.complexIterate β B m
            ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖) volume 0 1 := fun j _ ↦
    (hcont_m.comp (continuous_id.add continuous_const)).intervalIntegrable 0 1
  have hsum_int : IntervalIntegrable
      (fun x : ℝ ↦
        ((k * m : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ Finset.range k,
            Real.log ‖(TransferCocycle.complexIterate β B m
              ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖) volume 0 1 :=
    (continuous_const.mul (continuous_finsetSum _ fun _ _ ↦
      hcont_m.comp (continuous_id.add continuous_const))).intervalIntegrable 0 1
  have hmono : lyapAvg B β (k * m) ≤
      ∫ x in (0 : ℝ)..1,
        ((k * m : ℕ) : ℝ)⁻¹ *
          ∑ j ∈ Finset.range k,
            Real.log ‖(TransferCocycle.complexIterate β B m
              ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖ := by
    refine intervalIntegral.integral_mono_on zero_le_one (hcont_km.intervalIntegrable 0 1)
      hsum_int fun x _ ↦ ?_
    exact mul_le_mul_of_nonneg_left (log_norm_complexIterate_block_le B β k m x)
      (inv_nonneg.mpr hkm_pos.le)
  have heq : (∫ x in (0 : ℝ)..1,
      ((k * m : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ Finset.range k,
          Real.log ‖(TransferCocycle.complexIterate β B m
            ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖) = lyapAvg B β m := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum hterm_int]
    have hshift : ∀ j ∈ Finset.range k,
        (∫ x in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.complexIterate β B m
            ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖) =
        ∫ x in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.complexIterate β B m (x : ℂ) : Mat2ℂ)‖ := fun j _ ↦
      integral_shift_periodic_one hper_m ((j : ℝ) * (m : ℝ) * β)
    rw [Finset.sum_congr rfl hshift, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [lyapAvg]
    rw [intervalIntegral.integral_const_mul]
    push_cast
    field_simp [hk_pos.ne', hm_pos.ne']
  linarith

private lemma lyapAvg_add_rem_ge {r M : ℝ} {B : ℂ → SL2ℂ}
    (hB : TransferCocycle.IsAnalyticCocycle r B) (hM : 0 ≤ M)
    (hbound : ∀ z ∈ TransferCocycle.horizontalStrip r, ‖(B z : Mat2ℂ)‖ ≤ Real.exp M)
    (β : ℝ) {N : ℕ} (hN : 0 < N) (rem : ℕ) :
    lyapAvg B β N - ((rem : ℝ) / (N : ℝ)) * (2 * M) ≤ lyapAvg B β (N + rem) := by
  have hr : 0 < r := (TransferCocycle.isAnalyticCocycle_iff.mp hB).1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNr_pos : (0 : ℝ) < ((N + rem : ℕ) : ℝ) := by positivity
  have hpt : ∀ x : ℝ,
      Real.log ‖(TransferCocycle.complexIterate β B N (x : ℂ) : Mat2ℂ)‖ -
        (rem : ℝ) * M ≤
      Real.log ‖(TransferCocycle.complexIterate β B (N + rem) (x : ℂ) : Mat2ℂ)‖ := by
    intro x
    have hsplit : TransferCocycle.complexIterate β B (N + rem) (x : ℂ) =
        TransferCocycle.complexIterate β B rem ((x + (N : ℝ) * β : ℝ) : ℂ) *
          TransferCocycle.complexIterate β B N (x : ℂ) := by
      have h1 := TransferCocycle.complexIterate_add β B rem N (x : ℂ)
      rw [Nat.add_comm] at h1
      have harg : (x : ℂ) + (N : ℂ) * (β : ℂ) = ((x + (N : ℝ) * β : ℝ) : ℂ) := by
        push_cast; ring
      rwa [harg] at h1
    have hinv_eq : TransferCocycle.complexIterate β B N (x : ℂ) =
        (TransferCocycle.complexIterate β B rem ((x + (N : ℝ) * β : ℝ) : ℂ))⁻¹ *
          TransferCocycle.complexIterate β B (N + rem) (x : ℂ) := by
      rw [hsplit, inv_mul_cancel_left]
    have hposN : 0 < ‖(TransferCocycle.complexIterate β B N (x : ℂ) : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have hposNr : 0 < ‖(TransferCocycle.complexIterate β B (N + rem) (x : ℂ) : Mat2ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have hnorm : ‖(TransferCocycle.complexIterate β B N (x : ℂ) : Mat2ℂ)‖ ≤
        Real.exp ((rem : ℝ) * M) *
          ‖(TransferCocycle.complexIterate β B (N + rem) (x : ℂ) : Mat2ℂ)‖ := by
      rw [hinv_eq, Matrix.SpecialLinearGroup.coe_mul]
      calc ‖(((TransferCocycle.complexIterate β B rem
                ((x + (N : ℝ) * β : ℝ) : ℂ))⁻¹ : SL2ℂ) : Mat2ℂ) *
              (TransferCocycle.complexIterate β B (N + rem) (x : ℂ) : Mat2ℂ)‖
          ≤ ‖(((TransferCocycle.complexIterate β B rem
                ((x + (N : ℝ) * β : ℝ) : ℂ))⁻¹ : SL2ℂ) : Mat2ℂ)‖ *
              ‖(TransferCocycle.complexIterate β B (N + rem) (x : ℂ) : Mat2ℂ)‖ :=
            Matrix.l2_opNorm_mul _ _
        _ = ‖(TransferCocycle.complexIterate β B rem
                ((x + (N : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖ *
              ‖(TransferCocycle.complexIterate β B (N + rem) (x : ℂ) : Mat2ℂ)‖ := by
            rw [Matrix.SpecialLinearGroup.l2_opNorm_coe_inv]
        _ ≤ Real.exp ((rem : ℝ) * M) *
              ‖(TransferCocycle.complexIterate β B (N + rem) (x : ℂ) : Mat2ℂ)‖ :=
            mul_le_mul_of_nonneg_right
              (norm_complexIterate_le_exp hr hbound β rem (x + (N : ℝ) * β)) (norm_nonneg _)
    have hlog := Real.log_le_log hposN hnorm
    rw [Real.log_mul (Real.exp_pos _).ne' hposNr.ne', Real.log_exp] at hlog
    linarith
  have hint_le :
      (∫ x in (0 : ℝ)..1,
        (Real.log ‖(TransferCocycle.complexIterate β B N (x : ℂ) : Mat2ℂ)‖ -
          (rem : ℝ) * M)) ≤
      ∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.complexIterate β B (N + rem) (x : ℂ) : Mat2ℂ)‖ :=
    intervalIntegral.integral_mono_on zero_le_one
      (((continuous_log_norm_complexIterate hB β N).sub continuous_const).intervalIntegrable 0 1)
      ((continuous_log_norm_complexIterate hB β (N + rem)).intervalIntegrable 0 1)
      fun x _ ↦ hpt x
  rw [intervalIntegral.integral_sub
    ((continuous_log_norm_complexIterate hB β N).intervalIntegrable 0 1)
    intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    at hint_le
  have hI_N : (∫ x in (0 : ℝ)..1,
      Real.log ‖(TransferCocycle.complexIterate β B N (x : ℂ) : Mat2ℂ)‖) =
      (N : ℝ) * lyapAvg B β N := by
    dsimp only [lyapAvg]
    rw [intervalIntegral.integral_const_mul]
    field_simp [hN_pos.ne']
  have hI_Nr : (∫ x in (0 : ℝ)..1,
      Real.log ‖(TransferCocycle.complexIterate β B (N + rem) (x : ℂ) : Mat2ℂ)‖) =
      ((N + rem : ℕ) : ℝ) * lyapAvg B β (N + rem) := by
    dsimp only [lyapAvg]
    rw [intervalIntegral.integral_const_mul]
    field_simp [hNr_pos.ne']
  rw [hI_N, hI_Nr] at hint_le
  have hLN_le : lyapAvg B β N ≤ M := lyapAvg_le_M hB hbound β hN
  have hLN_nn : 0 ≤ lyapAvg B β N := lyapAvg_nonneg B β N
  have hNr_cast : ((N + rem : ℕ) : ℝ) = (N : ℝ) + (rem : ℝ) := by push_cast; ring
  rw [hNr_cast] at hint_le
  have hdiff : ((N : ℝ) + (rem : ℝ)) * (lyapAvg B β N - lyapAvg B β (N + rem)) ≤
      (rem : ℝ) * (lyapAvg B β N + M) := by linarith
  have hstep1 : lyapAvg B β N - lyapAvg B β (N + rem) ≤
      ((rem : ℝ) / ((N : ℝ) + (rem : ℝ))) * (lyapAvg B β N + M) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + (rem : ℝ))]
    linarith
  have hfrac : (rem : ℝ) / ((N : ℝ) + (rem : ℝ)) ≤ (rem : ℝ) / (N : ℝ) := by
    by_cases hrem : rem = 0
    · simp [hrem]
    · exact div_le_div_of_nonneg_left (Nat.cast_nonneg rem) hN_pos (by linarith)
  have hstep2 : ((rem : ℝ) / ((N : ℝ) + (rem : ℝ))) * (lyapAvg B β N + M) ≤
      ((rem : ℝ) / (N : ℝ)) * (2 * M) :=
    mul_le_mul hfrac (by linarith) (by linarith) (by positivity)
  linarith

private lemma continuous_complexIterate_real_pair {r : ℝ} {B : ℂ → SL2ℂ}
    (hB : TransferCocycle.IsAnalyticCocycle r B) (n : ℕ) :
    Continuous
      (fun p : ℝ × ℝ ↦ (TransferCocycle.complexIterate p.1 B n (p.2 : ℂ) : Mat2ℂ)) := by
  have hr : 0 < r := (TransferCocycle.isAnalyticCocycle_iff.mp hB).1
  have hB_real : Continuous (fun t : ℝ ↦ (B (t : ℂ) : Mat2ℂ)) :=
    (TransferCocycle.isAnalyticCocycle_iff.mp hB).2.1.continuousOn.comp_continuous
      Complex.continuous_ofReal fun t ↦ by
        rw [TransferCocycle.mem_horizontalStrip]
        simpa only [Complex.ofReal_im, abs_zero] using hr
  induction n with
  | zero =>
    simp only [TransferCocycle.complexIterate_zero]
    exact continuous_const
  | succ k ih =>
    have hrew : (fun p : ℝ × ℝ ↦
        (TransferCocycle.complexIterate p.1 B (k + 1) (p.2 : ℂ) : Mat2ℂ)) =
        fun p : ℝ × ℝ ↦
          (B (((p.2 + (k : ℝ) * p.1 : ℝ) : ℂ)) : Mat2ℂ) *
            (TransferCocycle.complexIterate p.1 B k (p.2 : ℂ) : Mat2ℂ) := by
      ext p
      rw [TransferCocycle.complexIterate_succ, Matrix.SpecialLinearGroup.coe_mul]
      have harg : (p.2 : ℂ) + (k : ℂ) * (p.1 : ℂ) =
          ((p.2 + (k : ℝ) * p.1 : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg]
    rw [hrew]
    exact (hB_real.comp (continuous_snd.add (continuous_const.mul continuous_fst))).mul ih

private lemma lyapAvg_continuousAt_beta {r : ℝ} {B : ℂ → SL2ℂ}
    (hB : TransferCocycle.IsAnalyticCocycle r B) (n : ℕ) (α : ℝ) :
    ContinuousAt (fun β : ℝ ↦ lyapAvg B β n) α := by
  let f : ℝ × ℝ → ℝ := fun p ↦
    (n : ℝ)⁻¹ * Real.log ‖(TransferCocycle.complexIterate p.1 B n (p.2 : ℂ) : Mat2ℂ)‖
  have hf_cont : Continuous f := by
    dsimp only [f]
    refine continuous_const.mul
      (Continuous.log (continuous_norm.comp
        (continuous_complexIterate_real_pair hB n)) fun _ ↦ ?_)
    exact (lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)).ne'
  have hcomp : IsCompact (Icc (α - 1) (α + 1) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_Icc (a := α - 1) (b := α + 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hunif := hcomp.uniformContinuousOn_of_continuous hf_cont.continuousOn
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (by linarith)
  refine ⟨min 1 δ₀, lt_min zero_lt_one hδ₀_pos, fun β hβ ↦ ?_⟩
  rw [Real.dist_eq] at hβ ⊢
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1, |f (β, t) - f (α, t)| ≤ ε / 2 := fun t ht ↦ by
    have hβ_mem : (β, t) ∈ Icc (α - 1) (α + 1) ×ˢ Icc (0 : ℝ) 1 := by
      refine ⟨⟨?_, ?_⟩, ht⟩
      · linarith [(abs_lt.mp (hβ.trans_le (min_le_left _ _))).1]
      · linarith [(abs_lt.mp (hβ.trans_le (min_le_left _ _))).2]
    have hα_mem : (α, t) ∈ Icc (α - 1) (α + 1) ×ˢ Icc (0 : ℝ) 1 :=
      ⟨⟨by linarith, by linarith⟩, ht⟩
    have hdist : dist (β, t) (α, t) < δ₀ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_left (abs_nonneg _)]
      exact hβ.trans_le (min_le_right _ _)
    have hfd := hδ₀ (β, t) hβ_mem (α, t) hα_mem hdist
    rw [Real.dist_eq] at hfd
    exact hfd.le
  have hfβ_int : IntervalIntegrable (fun t : ℝ ↦ f (β, t)) volume 0 1 :=
    (continuous_const.mul (continuous_log_norm_complexIterate hB β n)).intervalIntegrable 0 1
  have hfα_int : IntervalIntegrable (fun t : ℝ ↦ f (α, t)) volume 0 1 :=
    (continuous_const.mul (continuous_log_norm_complexIterate hB α n)).intervalIntegrable 0 1
  have hsub : lyapAvg B β n - lyapAvg B α n = ∫ t in (0 : ℝ)..1, (f (β, t) - f (α, t)) := by
    dsimp only [lyapAvg, f]
    rw [intervalIntegral.integral_sub hfβ_int hfα_int]
  rw [hsub]
  have hhi : (∫ t in (0 : ℝ)..1, (f (β, t) - f (α, t))) ≤ ε / 2 := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one (hfβ_int.sub hfα_int)
      intervalIntegrable_const fun t ht ↦ (abs_le.mp (hpt t ht)).2
    simpa using h1
  have hlo : -(ε / 2) ≤ ∫ t in (0 : ℝ)..1, (f (β, t) - f (α, t)) := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
      (hfβ_int.sub hfα_int) fun t ht ↦ (abs_le.mp (hpt t ht)).1
    simpa using h1
  exact lt_of_le_of_lt (abs_le.mpr ⟨hlo, hhi⟩) (by linarith)

end LyapAvgBasics

/-! ### 2. Periodic Measure Shifts and Multiscale Avalanche Recurrence -/

section AvalancheRecurrence

private lemma volume_real_shift_periodic_Icc {E : Set ℝ}
    (hE_meas : MeasurableSet E) (hE_per : ∀ x : ℝ, x + 1 ∈ E ↔ x ∈ E) (a : ℝ) :
    volume.real (Icc (0 : ℝ) 1 ∩ {x : ℝ | x + a ∈ E}) =
      volume.real (Icc (0 : ℝ) 1 ∩ E) := by
  let ind : ℝ → ℝ := E.indicator (fun _ ↦ (1 : ℝ))
  have hind_per : Function.Periodic ind 1 := fun x ↦ by
    dsimp only [ind]
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem ((hE_per x).mpr hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (mt (hE_per x).mp hx), Set.indicator_of_notMem hx]
  have hvol_eq : ∀ s : ℝ,
      (∫ x in (0 : ℝ)..1, ind (x + s)) =
        volume.real (Icc (0 : ℝ) 1 ∩ {x : ℝ | x + s ∈ E}) := fun s ↦ by
    have hS_meas : MeasurableSet {x : ℝ | x + s ∈ E} :=
      hE_meas.preimage (measurable_id.add measurable_const)
    have hfun : (fun x : ℝ ↦ ind (x + s)) =
        ({x : ℝ | x + s ∈ E}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      dsimp only [ind]
      by_cases hx : x + s ∈ E
      · rw [Set.indicator_of_mem hx,
          Set.indicator_of_mem (show x ∈ {x | x + s ∈ E} from hx)]
      · rw [Set.indicator_of_notMem hx,
          Set.indicator_of_notMem (show x ∉ {x | x + s ∈ E} from hx)]
    rw [hfun, intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.setIntegral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one]
  calc volume.real (Icc (0 : ℝ) 1 ∩ {x : ℝ | x + a ∈ E})
      = ∫ x in (0 : ℝ)..1, ind (x + a) := (hvol_eq a).symm
    _ = ∫ x in (0 : ℝ)..1, ind x := integral_shift_periodic_one hind_per a
    _ = ∫ x in (0 : ℝ)..1, ind (x + 0) := by simp
    _ = volume.real (Icc (0 : ℝ) 1 ∩ {x : ℝ | x + 0 ∈ E}) := hvol_eq 0
    _ = volume.real (Icc (0 : ℝ) 1 ∩ E) := by simp

private lemma measureReal_biUnion_range_le {S : ℕ → Set ℝ} {ε : ℝ}
    (hbound : ∀ j : ℕ, volume.real (Icc (0 : ℝ) 1 ∩ S j) ≤ ε) (k : ℕ) :
    volume.real (Icc (0 : ℝ) 1 ∩ ⋃ j ∈ Finset.range k, S j) ≤ (k : ℝ) * ε := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hunion : Icc (0 : ℝ) 1 ∩ ⋃ j ∈ Finset.range (m + 1), S j =
        (Icc (0 : ℝ) 1 ∩ ⋃ j ∈ Finset.range m, S j) ∪ (Icc (0 : ℝ) 1 ∩ S m) := by
      ext x
      simp only [mem_inter_iff, mem_iUnion, Finset.mem_range, mem_union, Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro ⟨hx0, j, hjm | rfl, hxj⟩
        · exact Or.inl ⟨hx0, j, hjm, hxj⟩
        · exact Or.inr ⟨hx0, hxj⟩
      · rintro (⟨hx0, j, hjm, hxj⟩ | ⟨hx0, hxm⟩)
        · exact ⟨hx0, j, Or.inl hjm, hxj⟩
        · exact ⟨hx0, m, Or.inr rfl, hxm⟩
    rw [hunion]
    calc volume.real ((Icc (0 : ℝ) 1 ∩ ⋃ j ∈ Finset.range m, S j) ∪
            (Icc (0 : ℝ) 1 ∩ S m))
        ≤ volume.real (Icc (0 : ℝ) 1 ∩ ⋃ j ∈ Finset.range m, S j) +
            volume.real (Icc (0 : ℝ) 1 ∩ S m) :=
          measureReal_union_le _ _
      _ ≤ (m : ℝ) * ε + ε := add_le_add ih (hbound m)
      _ = ((m + 1 : ℕ) : ℝ) * ε := by push_cast; ring

private lemma exp_ten_ge_10000 : (10000 : ℝ) ≤ Real.exp 10 := by
  have h1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hpow : (8 / 3 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  linarith

private lemma sl2ChainProd_complexIterate (B : ℂ → SL2ℂ) (β : ℝ) (m k : ℕ) (x : ℝ) :
    sl2ChainProd
      (fun j ↦
        TransferCocycle.complexIterate β B m ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ)) k =
      TransferCocycle.complexIterate β B (k * m) (x : ℂ) := by
  induction k with
  | zero => simp [sl2ChainProd_zero]
  | succ s ih =>
    rw [sl2ChainProd_succ, ih, show (s + 1) * m = m + s * m by ring,
      TransferCocycle.complexIterate_add]
    congr 2
    push_cast; ring

private lemma complexIterate_two_mul_shift (B : ℂ → SL2ℂ) (β : ℝ) (m j : ℕ) (x : ℝ) :
    TransferCocycle.complexIterate β B m
        ((x + ((j + 1 : ℕ) : ℝ) * (m : ℝ) * β : ℝ) : ℂ) *
      TransferCocycle.complexIterate β B m ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) =
      TransferCocycle.complexIterate β B (2 * m)
        ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) := by
  rw [show 2 * m = m + m by ring, TransferCocycle.complexIterate_add]
  congr 2
  push_cast; ring

private lemma avalanche_multi_step {R M : ℝ} {B : ℂ → SL2ℂ}
    (hR : 0 < R) (hM : 1 ≤ M) (hB : TransferCocycle.IsAnalyticCocycle (2 * R) B)
    (hbound : ∀ z ∈ TransferCocycle.horizontalStrip (2 * R),
      ‖(B z : Mat2ℂ)‖ ≤ Real.exp M)
    {β : ℝ} {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    {σ U ε : ℝ} (hε_nn : 0 ≤ ε)
    (hmu_ge : (10 : ℝ) ≤ (m : ℝ) * (lyapAvg B β m - σ))
    (hU_upper : ∀ x : ℝ, (m : ℝ)⁻¹ *
      Real.log ‖(TransferCocycle.complexIterate β B m (x : ℂ) : Mat2ℂ)‖ ≤ U)
    (hangle_gap : 4 * U + 5 * σ ≤ lyapAvg B β m + 4 * lyapAvg B β (2 * m))
    (hldt_m : volume.real {x ∈ Icc (0 : ℝ) 1 |
      (m : ℝ)⁻¹ * Real.log ‖(TransferCocycle.complexIterate β B m (x : ℂ) : Mat2ℂ)‖ <
        lyapAvg B β m - σ} ≤ ε)
    (hldt_2m : volume.real {x ∈ Icc (0 : ℝ) 1 |
      ((2 * m : ℕ) : ℝ)⁻¹ *
        Real.log ‖(TransferCocycle.complexIterate β B (2 * m) (x : ℂ) : Mat2ℂ)‖ <
        lyapAvg B β (2 * m) - σ} ≤ ε) :
    ((2 * (k : ℝ) - 2) / (k : ℝ)) * lyapAvg B β (2 * m) -
      (((k : ℝ) - 2) / (k : ℝ)) * lyapAvg B β m -
      4 * (k : ℝ) * M * ε -
      16 / ((m : ℝ) * Real.exp ((m : ℝ) * (lyapAvg B β m - σ) / 2)) ≤
      lyapAvg B β (k * m) := by
  have h2R : 0 < 2 * R := by linarith
  have hM_pos : 0 < M := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hkm_pos : (0 : ℝ) < ((k * m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) hm)
  set Lm : ℝ := lyapAvg B β m
  set L2m : ℝ := lyapAvg B β (2 * m)
  set μ : ℝ := Real.exp ((m : ℝ) * (Lm - σ))
  have hsqrt_μ : Real.sqrt μ = Real.exp ((m : ℝ) * (Lm - σ) / 2) := by
    rw [Real.sqrt_eq_iff_eq_sq (Real.exp_pos _).le (Real.exp_pos _).le, sq, ← Real.exp_add]
    congr 1; ring
  have hμ_ge : (10000 : ℝ) ≤ μ :=
    exp_ten_ge_10000.trans (Real.exp_le_exp.mpr hmu_ge)
  let E₁ : Set ℝ := {x : ℝ | (m : ℝ)⁻¹ *
    Real.log ‖(TransferCocycle.complexIterate β B m (x : ℂ) : Mat2ℂ)‖ < Lm - σ}
  let E₂ : Set ℝ := {x : ℝ |
    ((2 * m : ℕ) : ℝ)⁻¹ *
      Real.log ‖(TransferCocycle.complexIterate β B (2 * m) (x : ℂ) : Mat2ℂ)‖ < L2m - σ}
  have hcont_m := continuous_log_norm_complexIterate hB β m
  have hcont_2m := continuous_log_norm_complexIterate hB β (2 * m)
  have hcont_km := continuous_log_norm_complexIterate hB β (k * m)
  have hper_m := periodic_log_norm_complexIterate hB β m
  have hper_2m := periodic_log_norm_complexIterate hB β (2 * m)
  have hE₁_meas : MeasurableSet E₁ :=
    measurableSet_lt (continuous_const.mul hcont_m).measurable measurable_const
  have hE₂_meas : MeasurableSet E₂ :=
    measurableSet_lt (continuous_const.mul hcont_2m).measurable measurable_const
  have hE₁_per : ∀ x : ℝ, x + 1 ∈ E₁ ↔ x ∈ E₁ := fun x ↦ by
    have hpx := hper_m x
    dsimp only at hpx
    change (m : ℝ)⁻¹ *
        Real.log ‖(TransferCocycle.complexIterate β B m ((x + 1 : ℝ) : ℂ) : Mat2ℂ)‖ < Lm - σ ↔
      (m : ℝ)⁻¹ * Real.log ‖(TransferCocycle.complexIterate β B m (x : ℂ) : Mat2ℂ)‖ < Lm - σ
    rw [hpx]
  have hE₂_per : ∀ x : ℝ, x + 1 ∈ E₂ ↔ x ∈ E₂ := fun x ↦ by
    have hpx := hper_2m x
    dsimp only at hpx
    change ((2 * m : ℕ) : ℝ)⁻¹ *
        Real.log ‖(TransferCocycle.complexIterate β B (2 * m) ((x + 1 : ℝ) : ℂ) : Mat2ℂ)‖ <
          L2m - σ ↔
      ((2 * m : ℕ) : ℝ)⁻¹ *
        Real.log ‖(TransferCocycle.complexIterate β B (2 * m) (x : ℂ) : Mat2ℂ)‖ < L2m - σ
    rw [hpx]
  let S₁ : ℕ → Set ℝ := fun j ↦ {x : ℝ | x + (j : ℝ) * (m : ℝ) * β ∈ E₁}
  let S₂ : ℕ → Set ℝ := fun j ↦ {x : ℝ | x + (j : ℝ) * (m : ℝ) * β ∈ E₂}
  let Ubad : Set ℝ :=
    (⋃ j ∈ Finset.range k, S₁ j) ∪ (⋃ j ∈ Finset.range (k - 1), S₂ j)
  have hUbad_meas : MeasurableSet Ubad := by
    refine MeasurableSet.union ?_ ?_
    · exact Finset.measurableSet_biUnion _ fun j _ ↦
        hE₁_meas.preimage (measurable_id.add measurable_const)
    · exact Finset.measurableSet_biUnion _ fun j _ ↦
        hE₂_meas.preimage (measurable_id.add measurable_const)
  have hvol_Ubad : volume.real (Icc (0 : ℝ) 1 ∩ Ubad) ≤ 2 * (k : ℝ) * ε := by
    have hunion : Icc (0 : ℝ) 1 ∩ Ubad =
        (Icc (0 : ℝ) 1 ∩ ⋃ j ∈ Finset.range k, S₁ j) ∪
          (Icc (0 : ℝ) 1 ∩ ⋃ j ∈ Finset.range (k - 1), S₂ j) :=
      inter_union_distrib_left _ _ _
    rw [hunion]
    have h1 : volume.real (Icc (0 : ℝ) 1 ∩ ⋃ j ∈ Finset.range k, S₁ j) ≤
        (k : ℝ) * ε := by
      refine measureReal_biUnion_range_le (fun j ↦ ?_) k
      rw [volume_real_shift_periodic_Icc hE₁_meas hE₁_per]
      exact hldt_m
    have h2 : volume.real (Icc (0 : ℝ) 1 ∩ ⋃ j ∈ Finset.range (k - 1), S₂ j) ≤
        ((k - 1 : ℕ) : ℝ) * ε := by
      refine measureReal_biUnion_range_le (fun j ↦ ?_) (k - 1)
      rw [volume_real_shift_periodic_Icc hE₂_meas hE₂_per]
      exact hldt_2m
    have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.sub_le k 1)
    calc volume.real ((Icc (0 : ℝ) 1 ∩ ⋃ j ∈ Finset.range k, S₁ j) ∪
            (Icc (0 : ℝ) 1 ∩ ⋃ j ∈ Finset.range (k - 1), S₂ j))
        ≤ volume.real (Icc (0 : ℝ) 1 ∩ ⋃ j ∈ Finset.range k, S₁ j) +
            volume.real (Icc (0 : ℝ) 1 ∩ ⋃ j ∈ Finset.range (k - 1), S₂ j) :=
          measureReal_union_le _ _
      _ ≤ (k : ℝ) * ε + ((k - 1 : ℕ) : ℝ) * ε := add_le_add h1 h2
      _ ≤ (k : ℝ) * ε + (k : ℝ) * ε :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hkm1 hε_nn)
      _ = 2 * (k : ℝ) * ε := by ring
  let g : ℝ → ℝ := fun x ↦
    Real.log ‖(TransferCocycle.complexIterate β B (k * m) (x : ℂ) : Mat2ℂ)‖ +
      (∑ j ∈ Finset.Ico 1 (k - 1),
        Real.log ‖(TransferCocycle.complexIterate β B m
          ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖) -
      (∑ j ∈ Finset.range (k - 1),
        Real.log ‖(TransferCocycle.complexIterate β B (2 * m)
          ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖)
  have hg_good : ∀ x : ℝ, x ∉ Ubad → -(16 * (k : ℝ) / Real.sqrt μ) ≤ g x := by
    intro x hx
    let Mj : ℕ → SL2ℂ := fun j ↦
      TransferCocycle.complexIterate β B m ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ)
    have hnorm_j : ∀ j < k, μ ≤ ‖(Mj j : Mat2ℂ)‖ := fun j hj ↦ by
      have hnot : x + (j : ℝ) * (m : ℝ) * β ∉ E₁ := fun hmem ↦
        hx (Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, hmem⟩))
      have hge1 : Lm - σ ≤ (m : ℝ)⁻¹ * Real.log ‖(Mj j : Mat2ℂ)‖ := not_lt.mp hnot
      have hlog : (m : ℝ) * (Lm - σ) ≤ Real.log ‖(Mj j : Mat2ℂ)‖ := by
        have hmul := mul_le_mul_of_nonneg_left hge1 hm_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at hmul
      have hpos : 0 < ‖(Mj j : Mat2ℂ)‖ :=
        lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
      calc μ = Real.exp ((m : ℝ) * (Lm - σ)) := rfl
        _ ≤ Real.exp (Real.log ‖(Mj j : Mat2ℂ)‖) := Real.exp_le_exp.mpr hlog
        _ = ‖(Mj j : Mat2ℂ)‖ := Real.exp_log hpos
    have hangle_j : ∀ j, j + 1 < k →
        (Real.sqrt μ)⁻¹ * ‖(Mj (j + 1) : Mat2ℂ)‖ * ‖(Mj j : Mat2ℂ)‖ ≤
          ‖((Mj (j + 1) * Mj j : SL2ℂ) : Mat2ℂ)‖ := fun j hj ↦ by
      have hj_lt : j < k - 1 := by omega
      have hnot : x + (j : ℝ) * (m : ℝ) * β ∉ E₂ := fun hmem ↦
        hx (Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, hmem⟩))
      have hge2 : L2m - σ ≤ ((2 * m : ℕ) : ℝ)⁻¹ *
          Real.log ‖(TransferCocycle.complexIterate β B (2 * m)
            ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖ := not_lt.mp hnot
      have hprod_eq : Mj (j + 1) * Mj j =
          TransferCocycle.complexIterate β B (2 * m)
            ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) :=
        complexIterate_two_mul_shift B β m j x
      have hlog2 : 2 * (m : ℝ) * (L2m - σ) ≤
          Real.log ‖((Mj (j + 1) * Mj j : SL2ℂ) : Mat2ℂ)‖ := by
        rw [hprod_eq]
        have hmul := mul_le_mul_of_nonneg_left hge2 h2m_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ h2m_pos.ne', one_mul, Nat.cast_mul, Nat.cast_ofNat] at hmul
        exact hmul
      have hup1 : Real.log ‖(Mj (j + 1) : Mat2ℂ)‖ ≤ (m : ℝ) * U := by
        have h1 := hU_upper (x + ((j + 1 : ℕ) : ℝ) * (m : ℝ) * β)
        have hmul := mul_le_mul_of_nonneg_left h1 hm_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at hmul
      have hup0 : Real.log ‖(Mj j : Mat2ℂ)‖ ≤ (m : ℝ) * U := by
        have h0 := hU_upper (x + (j : ℝ) * (m : ℝ) * β)
        have hmul := mul_le_mul_of_nonneg_left h0 hm_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hm_pos.ne', one_mul] at hmul
      have hpos1 : 0 < ‖(Mj (j + 1) : Mat2ℂ)‖ :=
        lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
      have hpos0 : 0 < ‖(Mj j : Mat2ℂ)‖ :=
        lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
      have hpos12 : 0 < ‖((Mj (j + 1) * Mj j : SL2ℂ) : Mat2ℂ)‖ :=
        lt_of_lt_of_le zero_lt_one (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
      have hlog_lhs :
          Real.log ((Real.sqrt μ)⁻¹ * ‖(Mj (j + 1) : Mat2ℂ)‖ * ‖(Mj j : Mat2ℂ)‖) ≤
            Real.log ‖((Mj (j + 1) * Mj j : SL2ℂ) : Mat2ℂ)‖ := by
        rw [Real.log_mul (by rw [hsqrt_μ]; positivity) hpos0.ne',
          Real.log_mul (inv_ne_zero (by rw [hsqrt_μ]; exact (Real.exp_pos _).ne')) hpos1.ne',
          Real.log_inv, hsqrt_μ, Real.log_exp]
        nlinarith only [hangle_gap, hm_pos, hup1, hup0, hlog2]
      have hpos_lhs :
          0 < (Real.sqrt μ)⁻¹ * ‖(Mj (j + 1) : Mat2ℂ)‖ * ‖(Mj j : Mat2ℂ)‖ := by
        rw [hsqrt_μ]; positivity
      have hexp := Real.exp_le_exp.mpr hlog_lhs
      rwa [Real.exp_log hpos_lhs, Real.exp_log hpos12] at hexp
    have hap := avalanche_principle hk hμ_ge hnorm_j hangle_j
    have hge := (abs_le.mp hap).1
    have hg_eq : g x =
        Real.log ‖(sl2ChainProd Mj k : Mat2ℂ)‖ +
          (∑ j ∈ Finset.Ico 1 (k - 1), Real.log ‖(Mj j : Mat2ℂ)‖) -
          (∑ j ∈ Finset.range (k - 1),
            Real.log ‖((Mj (j + 1) * Mj j : SL2ℂ) : Mat2ℂ)‖) := by
      dsimp only [g, Mj]
      rw [sl2ChainProd_complexIterate]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [complexIterate_two_mul_shift]
    rw [hg_eq]
    exact hge
  have hg_triv : ∀ x : ℝ, -(2 * (k : ℝ) * (m : ℝ) * M) ≤ g x := fun x ↦ by
    dsimp only [g]
    have h1 :
        0 ≤ Real.log ‖(TransferCocycle.complexIterate β B (k * m) (x : ℂ) : Mat2ℂ)‖ :=
      Real.log_nonneg (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have h2 : 0 ≤ ∑ j ∈ Finset.Ico 1 (k - 1),
        Real.log ‖(TransferCocycle.complexIterate β B m
          ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖ :=
      Finset.sum_nonneg fun _ _ ↦
        Real.log_nonneg (Matrix.SpecialLinearGroup.one_le_l2_opNorm_coe _)
    have h3 : (∑ j ∈ Finset.range (k - 1),
        Real.log ‖(TransferCocycle.complexIterate β B (2 * m)
          ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖) ≤
        2 * (k : ℝ) * (m : ℝ) * M := by
      calc ∑ j ∈ Finset.range (k - 1),
            Real.log ‖(TransferCocycle.complexIterate β B (2 * m)
              ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖
          ≤ ∑ _ ∈ Finset.range (k - 1), (((2 * m : ℕ) : ℝ) * M) :=
            Finset.sum_le_sum fun j _ ↦
              log_norm_complexIterate_le h2R hbound β (2 * m) (x + (j : ℝ) * (m : ℝ) * β)
        _ = ((k - 1 : ℕ) : ℝ) * (2 * (m : ℝ) * M) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
        _ ≤ (k : ℝ) * (2 * (m : ℝ) * M) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) (by positivity)
        _ = 2 * (k : ℝ) * (m : ℝ) * M := by ring
    linarith
  have hg_pt : ∀ x : ℝ,
      -(16 * (k : ℝ) / Real.sqrt μ) -
        Ubad.indicator (fun _ ↦ 2 * (k : ℝ) * (m : ℝ) * M) x ≤ g x := fun x ↦ by
    by_cases hx : x ∈ Ubad
    · rw [Set.indicator_of_mem hx]
      have hpos : 0 ≤ 16 * (k : ℝ) / Real.sqrt μ := by rw [hsqrt_μ]; positivity
      linarith [hg_triv x]
    · rw [Set.indicator_of_notMem hx, sub_zero]
      exact hg_good x hx
  have hcont_s1 : Continuous (fun x : ℝ ↦ ∑ j ∈ Finset.Ico 1 (k - 1),
      Real.log ‖(TransferCocycle.complexIterate β B m
        ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖) :=
    continuous_finsetSum _ fun _ _ ↦ hcont_m.comp (continuous_id.add continuous_const)
  have hcont_s2 : Continuous (fun x : ℝ ↦ ∑ j ∈ Finset.range (k - 1),
      Real.log ‖(TransferCocycle.complexIterate β B (2 * m)
        ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖) :=
    continuous_finsetSum _ fun _ _ ↦ hcont_2m.comp (continuous_id.add continuous_const)
  have hg_cont : Continuous g := (hcont_km.add hcont_s1).sub hcont_s2
  have hind_int : IntervalIntegrable
      (Ubad.indicator (fun _ ↦ 2 * (k : ℝ) * (m : ℝ) * M)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine (integrableOn_const (C := 2 * (k : ℝ) * (m : ℝ) * M)
      (hs := measure_Ioc_lt_top.ne)).mono'
      (measurable_const.indicator hUbad_meas).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Ubad
    · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
    · rw [Set.indicator_of_notMem hx, norm_zero]; positivity
  have hint_mono := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const.sub hind_int) (hg_cont.intervalIntegrable 0 1) fun x _ ↦ hg_pt x
  have hind_val : (∫ x in (0 : ℝ)..1,
      Ubad.indicator (fun _ ↦ 2 * (k : ℝ) * (m : ℝ) * M) x) ≤
      4 * (k : ℝ) ^ 2 * (m : ℝ) * M * ε := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.setIntegral_indicator hUbad_meas, setIntegral_const, smul_eq_mul]
    calc volume.real (Icc (0 : ℝ) 1 ∩ Ubad) * (2 * (k : ℝ) * (m : ℝ) * M)
        ≤ (2 * (k : ℝ) * ε) * (2 * (k : ℝ) * (m : ℝ) * M) :=
          mul_le_mul_of_nonneg_right hvol_Ubad (by positivity)
      _ = 4 * (k : ℝ) ^ 2 * (m : ℝ) * M * ε := by ring
  have hg_int_eq : (∫ x in (0 : ℝ)..1, g x) =
      ((k * m : ℕ) : ℝ) * lyapAvg B β (k * m) +
        ((k - 2 : ℕ) : ℝ) * (m : ℝ) * Lm -
        ((k - 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) * L2m := by
    have h1_int : ∀ j ∈ Finset.Ico 1 (k - 1),
        IntervalIntegrable (fun x : ℝ ↦
          Real.log ‖(TransferCocycle.complexIterate β B m
            ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖) volume 0 1 := fun j _ ↦
      (hcont_m.comp (continuous_id.add continuous_const)).intervalIntegrable 0 1
    have h2_int : ∀ j ∈ Finset.range (k - 1),
        IntervalIntegrable (fun x : ℝ ↦
          Real.log ‖(TransferCocycle.complexIterate β B (2 * m)
            ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖) volume 0 1 := fun j _ ↦
      (hcont_2m.comp (continuous_id.add continuous_const)).intervalIntegrable 0 1
    dsimp only [g]
    rw [intervalIntegral.integral_sub
        ((hcont_km.intervalIntegrable 0 1).add (hcont_s1.intervalIntegrable 0 1))
        (hcont_s2.intervalIntegrable 0 1),
      intervalIntegral.integral_add (hcont_km.intervalIntegrable 0 1)
        (hcont_s1.intervalIntegrable 0 1),
      intervalIntegral.integral_finsetSum h1_int,
      intervalIntegral.integral_finsetSum h2_int]
    have hshift1 : ∀ j ∈ Finset.Ico 1 (k - 1),
        (∫ x in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.complexIterate β B m
            ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖) =
          (m : ℝ) * Lm := fun j _ ↦ by
      rw [integral_shift_periodic_one hper_m]
      dsimp only [Lm, lyapAvg]
      rw [intervalIntegral.integral_const_mul]
      field_simp [hm_pos.ne']
    have hshift2 : ∀ j ∈ Finset.range (k - 1),
        (∫ x in (0 : ℝ)..1,
          Real.log ‖(TransferCocycle.complexIterate β B (2 * m)
            ((x + (j : ℝ) * (m : ℝ) * β : ℝ) : ℂ) : Mat2ℂ)‖) =
        ((2 * m : ℕ) : ℝ) * L2m := fun j _ ↦ by
      rw [integral_shift_periodic_one hper_2m]
      dsimp only [L2m, lyapAvg]
      rw [intervalIntegral.integral_const_mul]
      field_simp [h2m_pos.ne']
    have hkm_eq : (∫ x in (0 : ℝ)..1,
        Real.log ‖(TransferCocycle.complexIterate β B (k * m) (x : ℂ) : Mat2ℂ)‖) =
        ((k * m : ℕ) : ℝ) * lyapAvg B β (k * m) := by
      dsimp only [lyapAvg]
      rw [intervalIntegral.integral_const_mul]
      field_simp [hkm_pos.ne']
    rw [hkm_eq, Finset.sum_congr rfl hshift1, Finset.sum_congr rfl hshift2,
      Finset.sum_const, Finset.sum_const, Nat.card_Ico, Finset.card_range,
      nsmul_eq_mul, nsmul_eq_mul]
    have hcard : k - 1 - 1 = k - 2 := by omega
    rw [hcard]
    ring
  rw [intervalIntegral.integral_sub intervalIntegrable_const hind_int,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, hg_int_eq] at hint_mono
  have hcast_k1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  have hcast_k2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub hk, Nat.cast_ofNat]
  rw [hcast_k1, hcast_k2] at hint_mono
  have hcomb : -(16 * (k : ℝ) / Real.sqrt μ) - 4 * (k : ℝ) ^ 2 * (m : ℝ) * M * ε ≤
      ((k * m : ℕ) : ℝ) * lyapAvg B β (k * m) +
        ((k : ℝ) - 2) * (m : ℝ) * Lm - ((k : ℝ) - 1) * ((2 * m : ℕ) : ℝ) * L2m := by
    linarith [hint_mono, hind_val]
  have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hkm_pos.le)
  rw [hsqrt_μ] at hdiv
  have hrew_lhs : ((k * m : ℕ) : ℝ)⁻¹ *
      (-(16 * (k : ℝ) / Real.exp ((m : ℝ) * (Lm - σ) / 2)) -
        4 * (k : ℝ) ^ 2 * (m : ℝ) * M * ε) =
      -(16 / ((m : ℝ) * Real.exp ((m : ℝ) * (Lm - σ) / 2))) - 4 * (k : ℝ) * M * ε := by
    push_cast
    have hexp_ne : Real.exp ((m : ℝ) * (Lm - σ) / 2) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hk_pos.ne', hm_pos.ne', hexp_ne]
  have hrew_rhs : ((k * m : ℕ) : ℝ)⁻¹ *
      (((k * m : ℕ) : ℝ) * lyapAvg B β (k * m) +
        ((k : ℝ) - 2) * (m : ℝ) * Lm - ((k : ℝ) - 1) * ((2 * m : ℕ) : ℝ) * L2m) =
      lyapAvg B β (k * m) + (((k : ℝ) - 2) / (k : ℝ)) * Lm -
        ((2 * (k : ℝ) - 2) / (k : ℝ)) * L2m := by
    push_cast
    field_simp [hk_pos.ne', hm_pos.ne']
  rw [hrew_lhs, hrew_rhs] at hdiv
  linarith

private lemma avalanche_quad_step {R M : ℝ} {B : ℂ → SL2ℂ}
    (hR : 0 < R) (hM : 1 ≤ M) (hB : TransferCocycle.IsAnalyticCocycle (2 * R) B)
    (hbound : ∀ z ∈ TransferCocycle.horizontalStrip (2 * R),
      ‖(B z : Mat2ℂ)‖ ≤ Real.exp M)
    {β : ℝ} {m : ℕ} (hm : 0 < m)
    {σ U ε : ℝ} (hε_nn : 0 ≤ ε)
    (hmu_ge : (10 : ℝ) ≤ (m : ℝ) * (lyapAvg B β m - σ))
    (hU_upper : ∀ x : ℝ, (m : ℝ)⁻¹ *
      Real.log ‖(TransferCocycle.complexIterate β B m (x : ℂ) : Mat2ℂ)‖ ≤ U)
    (hangle_gap : 4 * U + 5 * σ ≤ lyapAvg B β m + 4 * lyapAvg B β (2 * m))
    (hldt_m : volume.real {x ∈ Icc (0 : ℝ) 1 |
      (m : ℝ)⁻¹ * Real.log ‖(TransferCocycle.complexIterate β B m (x : ℂ) : Mat2ℂ)‖ <
        lyapAvg B β m - σ} ≤ ε)
    (hldt_2m : volume.real {x ∈ Icc (0 : ℝ) 1 |
      ((2 * m : ℕ) : ℝ)⁻¹ *
        Real.log ‖(TransferCocycle.complexIterate β B (2 * m) (x : ℂ) : Mat2ℂ)‖ <
        lyapAvg B β (2 * m) - σ} ≤ ε) :
    (lyapAvg B β (4 * m) - lyapAvg B β (8 * m)) ≤
      (3 / 4 : ℝ) * (lyapAvg B β m - lyapAvg B β (2 * m)) + 32 * M * ε +
        16 / ((m : ℝ) * Real.exp ((m : ℝ) * (lyapAvg B β m - σ) / 2)) ∧
      (lyapAvg B β m - 6 * (lyapAvg B β m - lyapAvg B β (2 * m))) -
        (208 * M * ε +
          7 * (16 / ((m : ℝ) * Real.exp ((m : ℝ) * (lyapAvg B β m - σ) / 2)))) ≤
        lyapAvg B β (4 * m) - 6 * (lyapAvg B β (4 * m) - lyapAvg B β (8 * m)) := by
  have h4 := avalanche_multi_step hR hM hB hbound (k := 4) (by omega) hm hε_nn hmu_ge
    hU_upper hangle_gap hldt_m hldt_2m
  have h8 := avalanche_multi_step hR hM hB hbound (k := 8) (by omega) hm hε_nn hmu_ge
    hU_upper hangle_gap hldt_m hldt_2m
  have h4_le_2 : lyapAvg B β (4 * m) ≤ lyapAvg B β (2 * m) := by
    have h := lyapAvg_mul_le hB β (k := 2) (m := 2 * m) (by omega) (by omega)
    rwa [show 2 * (2 * m) = 4 * m by ring] at h
  norm_num at h4 h8
  constructor <;> linarith

end AvalancheRecurrence

/-! ### 3. Zero-Beta LDT Scale Selection and Main Bootstrap Theorem -/

section ZeroBetaBootstrap

private lemma exp_inv_le_four_div_sq {t : ℝ} (ht : 0 < t) :
    (Real.exp t)⁻¹ ≤ 4 / t ^ 2 := by
  have h1 : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have h2 : (t / 2) ^ 2 ≤ Real.exp t := by
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [← Real.exp_nat_mul] at hsq
    rwa [show ((2 : ℕ) : ℝ) * (t / 2) = t by push_cast; ring] at hsq
  rw [inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos t) (by positivity)]
  nlinarith only [h2]

private lemma avalanche_err_le_inv_sq {L x : ℝ} {m : ℕ}
    (hL : 0 < L) (hm : 0 < m) (hx : L / 2 ≤ x) :
    16 / ((m : ℝ) * Real.exp ((m : ℝ) * x / 2)) ≤ 1024 / (L ^ 2 * (m : ℝ) ^ 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ht_pos : 0 < (m : ℝ) * L / 4 := by positivity
  have hexp_ge : Real.exp ((m : ℝ) * L / 4) ≤ Real.exp ((m : ℝ) * x / 2) :=
    Real.exp_le_exp.mpr (by nlinarith only [hm_pos, hx])
  calc 16 / ((m : ℝ) * Real.exp ((m : ℝ) * x / 2))
      ≤ 16 / (1 * Real.exp ((m : ℝ) * L / 4)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (mul_le_mul hm_ge1 hexp_ge (Real.exp_pos _).le hm_pos.le)
    _ = 16 * (Real.exp ((m : ℝ) * L / 4))⁻¹ := by rw [one_mul, div_eq_mul_inv]
    _ ≤ 16 * (4 / ((m : ℝ) * L / 4) ^ 2) :=
        mul_le_mul_of_nonneg_left (exp_inv_le_four_div_sq ht_pos) (by norm_num)
    _ = 1024 / (L ^ 2 * (m : ℝ) ^ 2) := by field_simp [hL.ne', hm_pos.ne']; ring

private lemma exists_max_pow4_mul_le {a N : ℕ} (ha : 0 < a) (hle : a ≤ N) :
    ∃ S : ℕ, 4 ^ S * a ≤ N ∧ N < 4 ^ (S + 1) * a := by
  have hex : ∃ s : ℕ, N < 4 ^ (s + 1) * a := by
    refine ⟨N, lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_right _ ha)⟩
    have h2 : N < 2 ^ N := Nat.lt_two_pow_self
    have h24 : 2 ^ N ≤ 4 ^ (N + 1) :=
      (Nat.pow_le_pow_left (by omega) N).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ N))
    omega
  let S : ℕ := Nat.find hex
  refine ⟨S, ?_, Nat.find_spec hex⟩
  cases hS : S with
  | zero => simpa using hle
  | succ r => exact not_lt.mp (Nat.find_min hex (show r < S by omega))

private lemma ldt_scale_bound_zero_beta {C₁ c₁ M σ τ α : ℝ} {B : ℂ → SL2ℂ}
    {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hM : 0 < M) (hσ : 0 < σ) (hτ_eq : τ = σ / (16 * M))
    (hq_pos : ∀ j, 0 < q j) (hq_strict : StrictMono q)
    (hcop : ∀ j, Nat.Coprime (p j).natAbs (q j))
    (happrox_cf : ∀ j, |α - (p j : ℝ) / (q j : ℝ)| ≤ 1 / ((q j : ℝ) * (q (j + 1) : ℝ)))
    (hldt : ∀ (β : ℝ) (n : ℕ), 0 < n →
      ∀ (p' : ℤ) (q' : ℕ), 0 < q' → Nat.Coprime p'.natAbs q' →
        |β - (p' : ℝ) / (q' : ℝ)| ≤ 2 / ((q' : ℝ) ^ 2) →
        ∀ σ' > 0, 16 * M * (q' : ℝ) / (n : ℝ) ≤ σ' →
          volume.real {x ∈ Icc (0 : ℝ) 1 | (n : ℝ)⁻¹ *
            Real.log ‖(TransferCocycle.complexIterate β B n (x : ℂ) : Mat2ℂ)‖ <
              lyapAvg B β n - σ'} ≤
            C₁ * (q' : ℝ) ^ 2 * Real.exp (-c₁ * σ' * (q' : ℝ)))
    {I₀ : ℕ}
    (hsubexp : ∀ i ≥ I₀, (q (i + 1) : ℝ) < Real.exp ((c₁ * σ / 4) * (q i : ℝ)))
    {j n : ℕ} (hn : 0 < n)
    (hlow : (q I₀ : ℝ) ≤ τ * (n : ℝ)) (hhi : τ * (n : ℝ) < (q j : ℝ)) :
    volume.real {x ∈ Icc (0 : ℝ) 1 | (n : ℝ)⁻¹ *
      Real.log ‖(TransferCocycle.complexIterate ((p j : ℝ) / (q j : ℝ)) B n
          (x : ℂ) : Mat2ℂ)‖ <
        lyapAvg B ((p j : ℝ) / (q j : ℝ)) n - σ} ≤
      (C₁ / ((c₁ * σ / 4) ^ 2 * τ ^ 2)) / (n : ℝ) ^ 2 := by
  have hτ_pos : 0 < τ := by rw [hτ_eq]; positivity
  set a : ℝ := c₁ * σ / 4
  have ha_pos : 0 < a := by positivity
  have hfloor_iff : ∀ m : ℕ, ⌊τ * (n : ℝ)⌋₊ < m ↔ τ * (n : ℝ) < (m : ℝ) := fun _ ↦
    Nat.floor_lt (by positivity)
  have hex : ∃ r : ℕ, ⌊τ * (n : ℝ)⌋₊ < q (r + 1) :=
    ⟨j, (hfloor_iff _).mpr (hhi.trans (by exact_mod_cast hq_strict (Nat.lt_succ_self j)))⟩
  let i : ℕ := Nat.find hex
  have hi_hi : τ * (n : ℝ) < (q (i + 1) : ℝ) := (hfloor_iff _).mp (Nat.find_spec hex)
  have hi_le_j : i ≤ j :=
    Nat.find_min' hex
      ((hfloor_iff _).mpr (hhi.trans (by exact_mod_cast hq_strict (Nat.lt_succ_self j))))
  have hI₀_le_i : I₀ ≤ i := by
    by_contra hlt
    have hleR : (q (i + 1) : ℝ) ≤ (q I₀ : ℝ) := by
      exact_mod_cast hq_strict.monotone (show i + 1 ≤ I₀ by omega)
    linarith
  have hi_lo : (q i : ℝ) ≤ τ * (n : ℝ) := by
    cases hi_eq : i with
    | zero =>
      have hI0 : I₀ = 0 := by omega
      rwa [hI0] at hlow
    | succ r =>
      have hmin := Nat.find_min hex (show r < i by omega)
      rw [hfloor_iff] at hmin
      exact not_lt.mp hmin
  have hqi_pos : (0 : ℝ) < (q i : ℝ) := Nat.cast_pos.mpr (hq_pos i)
  have hqj_pos : (0 : ℝ) < (q j : ℝ) := Nat.cast_pos.mpr (hq_pos j)
  have hqi_le_qj : (q i : ℝ) ≤ (q j : ℝ) := by exact_mod_cast hq_strict.monotone hi_le_j
  have hqi_le_qi1 : (q i : ℝ) ≤ (q (i + 1) : ℝ) := by
    exact_mod_cast hq_strict.monotone (Nat.le_succ i)
  have hqj_le_qj1 : (q j : ℝ) ≤ (q (j + 1) : ℝ) := by
    exact_mod_cast hq_strict.monotone (Nat.le_succ j)
  have hdist_ij :
      |(p j : ℝ) / (q j : ℝ) - (p i : ℝ) / (q i : ℝ)| ≤ 2 / ((q i : ℝ) ^ 2) := by
    have h1 : |α - (p i : ℝ) / (q i : ℝ)| ≤ 1 / ((q i : ℝ) ^ 2) :=
      (happrox_cf i).trans (by
        rw [sq]; exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left hqi_le_qi1 hqi_pos.le))
    have h2 : |α - (p j : ℝ) / (q j : ℝ)| ≤ 1 / ((q i : ℝ) ^ 2) :=
      (happrox_cf j).trans (by
        rw [sq]; exact one_div_le_one_div_of_le (by positivity)
          (mul_le_mul hqi_le_qj (hqi_le_qj.trans hqj_le_qj1) hqi_pos.le hqj_pos.le))
    have htri : |(p j : ℝ) / (q j : ℝ) - (p i : ℝ) / (q i : ℝ)| ≤
        |α - (p j : ℝ) / (q j : ℝ)| + |α - (p i : ℝ) / (q i : ℝ)| := by
      rw [show (p j : ℝ) / (q j : ℝ) - (p i : ℝ) / (q i : ℝ) =
          -(α - (p j : ℝ) / (q j : ℝ)) + (α - (p i : ℝ) / (q i : ℝ)) by ring]
      simpa only [abs_neg] using abs_add_le (-(α - (p j : ℝ) / (q j : ℝ)))
        (α - (p i : ℝ) / (q i : ℝ))
    calc |(p j : ℝ) / (q j : ℝ) - (p i : ℝ) / (q i : ℝ)|
        ≤ 1 / (q i : ℝ) ^ 2 + 1 / (q i : ℝ) ^ 2 := by linarith
      _ = 2 / (q i : ℝ) ^ 2 := by ring
  have hqn_le : 16 * M * (q i : ℝ) / (n : ℝ) ≤ σ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos]
    have hmul := mul_le_mul_of_nonneg_left hi_lo (by positivity : (0 : ℝ) ≤ 16 * M)
    have hτM : 16 * M * τ = σ := by rw [hτ_eq]; field_simp [hM.ne']
    nlinarith only [hmul, hτM]
  have hldt_app := hldt ((p j : ℝ) / (q j : ℝ)) n hn (p i) (q i) (hq_pos i) (hcop i)
    hdist_ij σ hσ hqn_le
  have hq_exp1 : (a * (q i : ℝ)) ^ 2 ≤ Real.exp (2 * a * (q i : ℝ)) := by
    have h1 : a * (q i : ℝ) ≤ Real.exp (a * (q i : ℝ)) := by
      linarith [Real.add_one_le_exp (a * (q i : ℝ))]
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [← Real.exp_nat_mul] at hsq
    simpa only [Nat.cast_ofNat, mul_assoc] using hsq
  have hq_exp2 : (τ * (n : ℝ)) ^ 2 ≤ Real.exp (2 * a * (q i : ℝ)) := by
    have h1 : τ * (n : ℝ) ≤ Real.exp (a * (q i : ℝ)) :=
      hi_hi.le.trans (hsubexp i hI₀_le_i).le
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [← Real.exp_nat_mul] at hsq
    simpa only [Nat.cast_ofNat, mul_assoc] using hsq
  have hprod_exp :
      (a * (q i : ℝ)) ^ 2 * (τ * (n : ℝ)) ^ 2 ≤ Real.exp (c₁ * σ * (q i : ℝ)) := by
    have heq : 2 * a * (q i : ℝ) + 2 * a * (q i : ℝ) = c₁ * σ * (q i : ℝ) := by
      dsimp only [a]; ring
    calc (a * (q i : ℝ)) ^ 2 * (τ * (n : ℝ)) ^ 2
        ≤ Real.exp (2 * a * (q i : ℝ)) * Real.exp (2 * a * (q i : ℝ)) :=
          mul_le_mul hq_exp1 hq_exp2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (c₁ * σ * (q i : ℝ)) := by rw [← Real.exp_add, heq]
  have hfinal : C₁ * (q i : ℝ) ^ 2 * Real.exp (-c₁ * σ * (q i : ℝ)) ≤
      (C₁ / (a ^ 2 * τ ^ 2)) / (n : ℝ) ^ 2 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have he_neg :
        Real.exp (-c₁ * σ * (q i : ℝ)) = (Real.exp (c₁ * σ * (q i : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [he_neg, div_div, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    calc C₁ * (q i : ℝ) ^ 2 * (a ^ 2 * τ ^ 2 * (n : ℝ) ^ 2)
        = C₁ * ((a * (q i : ℝ)) ^ 2 * (τ * (n : ℝ)) ^ 2) := by ring
      _ ≤ C₁ * Real.exp (c₁ * σ * (q i : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_exp hC₁.le
  exact hldt_app.trans hfinal

private lemma ldt_pair_at_scale {C₁ c₁ M σ τ α : ℝ} {B : ℂ → SL2ℂ}
    {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (hM : 0 < M) (hσ : 0 < σ)
    (hτ_eq : τ = σ / (16 * M)) (hτ_le : τ ≤ 1 / 32)
    (hq_pos : ∀ j, 0 < q j) (hq_strict : StrictMono q)
    (hcop : ∀ j, Nat.Coprime (p j).natAbs (q j))
    (happrox_cf : ∀ j, |α - (p j : ℝ) / (q j : ℝ)| ≤ 1 / ((q j : ℝ) * (q (j + 1) : ℝ)))
    (hldt : ∀ (β : ℝ) (n : ℕ), 0 < n →
      ∀ (p' : ℤ) (q' : ℕ), 0 < q' → Nat.Coprime p'.natAbs q' →
        |β - (p' : ℝ) / (q' : ℝ)| ≤ 2 / ((q' : ℝ) ^ 2) →
        ∀ σ' > 0, 16 * M * (q' : ℝ) / (n : ℝ) ≤ σ' →
          volume.real {x ∈ Icc (0 : ℝ) 1 | (n : ℝ)⁻¹ *
            Real.log ‖(TransferCocycle.complexIterate β B n (x : ℂ) : Mat2ℂ)‖ <
              lyapAvg B β n - σ'} ≤
            C₁ * (q' : ℝ) ^ 2 * Real.exp (-c₁ * σ' * (q' : ℝ)))
    {I₀ j ms : ℕ}
    (hsubexp : ∀ i ≥ I₀, (q (i + 1) : ℝ) < Real.exp ((c₁ * σ / 4) * (q i : ℝ)))
    (hms : 0 < ms) (hlo : (q I₀ : ℝ) ≤ τ * (ms : ℝ)) (h2ms : 2 * ms ≤ 2 * q j) :
    let β : ℝ := (p j : ℝ) / (q j : ℝ)
    let C_LDT : ℝ := C₁ / ((c₁ * σ / 4) ^ 2 * τ ^ 2)
    volume.real {x ∈ Icc (0 : ℝ) 1 | (ms : ℝ)⁻¹ *
      Real.log ‖(TransferCocycle.complexIterate β B ms (x : ℂ) : Mat2ℂ)‖ <
        lyapAvg B β ms - σ} ≤ C_LDT / (ms : ℝ) ^ 2 ∧
    volume.real {x ∈ Icc (0 : ℝ) 1 | ((2 * ms : ℕ) : ℝ)⁻¹ *
      Real.log ‖(TransferCocycle.complexIterate β B (2 * ms) (x : ℂ) : Mat2ℂ)‖ <
        lyapAvg B β (2 * ms) - σ} ≤ C_LDT / (ms : ℝ) ^ 2 := by
  have hτ_pos : 0 < τ := by rw [hτ_eq]; positivity
  have hms_posR : (0 : ℝ) < (ms : ℝ) := Nat.cast_pos.mpr hms
  have hqj_posR : (0 : ℝ) < (q j : ℝ) := Nat.cast_pos.mpr (hq_pos j)
  have hms_hi : τ * (ms : ℝ) < (q j : ℝ) := by
    have hle : (ms : ℝ) ≤ 2 * (q j : ℝ) := by exact_mod_cast (by omega : ms ≤ 2 * q j)
    calc τ * (ms : ℝ) ≤ (1 / 32) * (2 * (q j : ℝ)) :=
          mul_le_mul hτ_le hle hms_posR.le (by norm_num)
      _ < (q j : ℝ) := by linarith
  have h2ms_hi : τ * ((2 * ms : ℕ) : ℝ) < (q j : ℝ) := by
    have hle : ((2 * ms : ℕ) : ℝ) ≤ 2 * (q j : ℝ) := by exact_mod_cast h2ms
    calc τ * ((2 * ms : ℕ) : ℝ) ≤ (1 / 32) * (2 * (q j : ℝ)) :=
          mul_le_mul hτ_le hle (by positivity) (by norm_num)
      _ < (q j : ℝ) := by linarith
  have h2ms_lo : (q I₀ : ℝ) ≤ τ * ((2 * ms : ℕ) : ℝ) :=
    hlo.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : ms ≤ 2 * ms)) hτ_pos.le)
  have h1 := ldt_scale_bound_zero_beta hC₁ hc₁ hM hσ hτ_eq hq_pos hq_strict hcop
    happrox_cf hldt hsubexp hms hlo hms_hi
  have h2 := ldt_scale_bound_zero_beta hC₁ hc₁ hM hσ hτ_eq hq_pos hq_strict hcop
    happrox_cf hldt hsubexp (by omega : 0 < 2 * ms) h2ms_lo h2ms_hi
  have hsq_le : (ms : ℝ) ^ 2 ≤ ((2 * ms : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith
  have hC_pos : 0 ≤ C₁ / ((c₁ * σ / 4) ^ 2 * τ ^ 2) := by positivity
  exact ⟨h1, h2.trans (div_le_div_of_nonneg_left hC_pos (by positivity) hsq_le)⟩

/-- **Zero-Beta Avalanche Bootstrap**: when $\beta(\alpha) = 0$ (subexponential continued-fraction
denominators) and $L(\alpha, A_y) > 0$, the finite-scale averaged Lyapunov exponents along the
rational approximations $p_j / q_j$ at doubled period $2 q_j$ satisfy
$L_{2 q_j}(p_j / q_j) \ge L(\alpha, A_y) - \eta$ for all sufficiently large $j$. -/
theorem avalanche_bootstrap_zero_beta {δ₀ α : ℝ} {A : ℂ → SL2ℂ}
    (hα : Irrational α) (hA : TransferCocycle.IsAnalyticCocycle δ₀ A)
    {p : ℕ → ℤ} {q : ℕ → ℕ}
    (hq_pos : ∀ j, 0 < q j) (hq_strict : StrictMono q)
    (hcop : ∀ j, Nat.Coprime (p j).natAbs (q j))
    (hq_top : Tendsto q atTop atTop)
    (happrox : Tendsto (fun j ↦ (p j : ℝ) / (q j : ℝ)) atTop (𝓝 α))
    (happrox_cf : ∀ j, |α - (p j : ℝ) / (q j : ℝ)| ≤
      1 / ((q j : ℝ) * (q (j + 1) : ℝ)))
    (hbeta0 : ∀ c > 0, ∀ᶠ j in atTop,
      (q (j + 1) : ℝ) < Real.exp (c * (q j : ℝ)))
    {y : ℝ} (hy : y ∈ Ioo (-δ₀) δ₀)
    (hL_pos : 0 < TransferCocycle.complexifiedLyapunov α A y)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop,
      TransferCocycle.complexifiedLyapunov α A y - η ≤
        lyapAvg (shiftCocycle A y) ((p j : ℝ) / (q j : ℝ)) (2 * q j) := by
  set L : ℝ := TransferCocycle.complexifiedLyapunov α A y
  let B : ℂ → SL2ℂ := shiftCocycle A y
  have hy_abs : |y| < δ₀ := abs_lt.mpr hy
  set R : ℝ := (δ₀ - |y|) / 4
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  set δ₁ : ℝ := |y| + 2 * R
  have hδ₁_pos : 0 < δ₁ := by dsimp only [δ₁]; linarith [abs_nonneg y]
  have hδ₁_lt : δ₁ < δ₀ := by dsimp only [δ₁, R]; linarith
  have hB_ana : TransferCocycle.IsAnalyticCocycle (2 * R) B :=
    isAnalyticCocycle_shiftCocycle (δ₁ := δ₁) hA hR_pos (by dsimp only [δ₁, R]; linarith)
      (abs_lt.mp (by dsimp only [δ₁]; linarith))
  obtain ⟨M, hM_ge1, _, _, hA_strip, _⟩ := cocycle_uniform_strip_bound hA hδ₁_pos hδ₁_lt
  have hM_pos : 0 < M := by linarith
  have hB_bound : ∀ z ∈ TransferCocycle.horizontalStrip (2 * R),
      ‖(B z : Mat2ℂ)‖ ≤ Real.exp M := fun z hz ↦ by
    apply hA_strip
    rw [TransferCocycle.mem_horizontalStrip] at hz ⊢
    have him : (z + (y : ℂ) * I).im = z.im + y := by simp
    rw [him]
    calc |z.im + y| ≤ |z.im| + |y| := abs_add_le _ _
      _ < 2 * R + |y| := by linarith
      _ = δ₁ := by dsimp only [δ₁]; ring
  obtain ⟨C₁, hC₁_pos, c₁, hc₁_pos, hldt⟩ :=
    cocycle_exponential_ldt hR_pos hM_ge1 hB_ana hB_bound
  set η' : ℝ := min η (L / 16)
  have hη'_pos : 0 < η' := lt_min hη (by positivity)
  have hη'_le_η : η' ≤ η := min_le_left _ _
  have hη'_le_L : η' ≤ L / 16 := min_le_right _ _
  set σ : ℝ := min (L / 32) (M / 2)
  have hσ_pos : 0 < σ := lt_min (by positivity) (by positivity)
  have hσ_le_L : σ ≤ L / 32 := min_le_left _ _
  have hσ_le_M : σ ≤ M / 2 := min_le_right _ _
  set τ : ℝ := σ / (16 * M)
  have hτ_pos : 0 < τ := by positivity
  have hτ_le : τ ≤ 1 / 32 := by
    dsimp only [τ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hσ_le_M]
  set δD : ℝ := min (η' / 100) (L / 64)
  have hδD_pos : 0 < δD := lt_min (by positivity) (by positivity)
  have hδD_le_η : δD ≤ η' / 100 := min_le_left _ _
  have hδD_le_L : δD ≤ L / 64 := min_le_right _ _
  set K_end : ℕ := max 4 ⌈16 * M / η'⌉₊
  have hK_end_ge4 : 4 ≤ K_end := le_max_left _ _
  have hK_end_pos : 0 < K_end := by omega
  have hK_end_bound : 16 * M / η' ≤ (K_end : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 ⌈16 * M / η'⌉₊)
  obtain ⟨N₁, hN₁_pos, Δ₁, hΔ₁_pos, _, _, hupper_all, _⟩ :=
    uniform_upper_bound_cocycle hα (hA.continuous_complexifiedSlice hy)
      (hA.periodic_complexifiedSlice hy) (by positivity : 0 < L / 32)
  have hB_upper : ∀ β : ℝ, |β - α| < Δ₁ → ∀ m : ℕ, N₁ ≤ m → ∀ x : ℝ,
      (m : ℝ)⁻¹ * Real.log ‖(TransferCocycle.complexIterate β B m (x : ℂ) : Mat2ℂ)‖ ≤
        L + L / 32 := fun β hβ m hm x ↦ by
    have h1 := hupper_all β hβ m hm x
    have hrew : TransferCocycle.complexIterate β B m (x : ℂ) =
        TransferCocycle.qpIterate β (TransferCocycle.complexifiedSlice A y) (m : ℤ) x := by
      dsimp only [B]
      rw [complexIterate_shiftCocycle, TransferCocycle.qpIterate_complexifiedSlice_natCast]
    rw [hrew]
    exact h1
  set a : ℝ := c₁ * σ / 4
  have ha_pos : 0 < a := by positivity
  obtain ⟨I₀, hI₀⟩ := Filter.eventually_atTop.mp (hbeta0 a ha_pos)
  set C_LDT : ℝ := C₁ / (a ^ 2 * τ ^ 2)
  have hC_LDT_pos : 0 < C_LDT := by positivity
  set C_tot : ℝ := 208 * M * C_LDT + 7168 / L ^ 2
  have hC_tot_pos : 0 < C_tot := by positivity
  set C_fin : ℝ := 16 * (K_end : ℝ) * M * C_LDT + 1024 / L ^ 2
  have hC_fin_pos : 0 < C_fin := by positivity
  have hlim_B : Tendsto (fun n : ℕ ↦ lyapAvg B α n) atTop (𝓝 L) := by
    have ht := TransferCocycle.tendsto_qpLyapunov α
      (hA.continuous_complexifiedSlice hy) (hA.periodic_complexifiedSlice hy)
    have heq : (fun n : ℕ ↦ lyapAvg B α n) =
        fun n : ℕ ↦
          (∫ x in (0 : ℝ)..1,
            Real.log ‖(TransferCocycle.qpIterate α
              (TransferCocycle.complexifiedSlice A y) (n : ℤ) x : Mat2ℂ)‖) / (n : ℝ) := by
      ext n
      dsimp only [lyapAvg, B]
      rw [intervalIntegral.integral_const_mul, ← div_eq_inv_mul]
      congr 2; ext x
      rw [complexIterate_shiftCocycle, TransferCocycle.qpIterate_complexifiedSlice_natCast]
    rw [heq]; exact ht
  set ε₀ : ℝ := min (η' / 100) (δD / 4)
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  obtain ⟨N_lim, hN_lim⟩ := (Metric.tendsto_atTop.mp hlim_B) ε₀ hε₀_pos
  obtain ⟨N_mu, hN_mu⟩ := exists_nat_gt (20 / L)
  obtain ⟨N_I₀, hN_I₀⟩ := exists_nat_gt ((q I₀ : ℝ) / τ)
  obtain ⟨N_err, hN_err⟩ :=
    exists_nat_gt (Real.sqrt (max (max (32 * C_tot / η') (4 * C_tot / δD)) (4 * C_fin / η')))
  set m₀ : ℕ := max (max (max N₁ N_lim) (max N_mu N_I₀)) (max 1 N_err)
  have hm₀_pos : 0 < m₀ :=
    lt_of_lt_of_le zero_lt_one ((le_max_left 1 N_err).trans (le_max_right _ _))
  have hm₀_posR : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_pos
  have hm₀_ge_N₁ : N₁ ≤ m₀ :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hm₀_ge_lim : N_lim ≤ m₀ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hm₀_mu : 20 / L ≤ (m₀ : ℝ) :=
    hN_mu.le.trans (by
      exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hm₀_I₀ : (q I₀ : ℝ) ≤ τ * (m₀ : ℝ) := by
    have h1 : (q I₀ : ℝ) / τ < (m₀ : ℝ) :=
      hN_I₀.trans_le (by
        exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
    linarith only [(div_lt_iff₀ hτ_pos).mp h1]
  have hm₀_sq_ge : max (max (32 * C_tot / η') (4 * C_tot / δD)) (4 * C_fin / η') ≤
      (m₀ : ℝ) ^ 2 := by
    have hgt : Real.sqrt (max (max (32 * C_tot / η') (4 * C_tot / δD)) (4 * C_fin / η')) ≤
        (m₀ : ℝ) :=
      hN_err.le.trans (by exact_mod_cast (le_max_right 1 N_err).trans (le_max_right _ _))
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hgt 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hCtot_η : 2 * C_tot / (m₀ : ℝ) ^ 2 ≤ η' / 16 := by
    have h1 : 32 * C_tot / η' ≤ (m₀ : ℝ) ^ 2 :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hm₀_sq_ge
    have h1' := (div_le_iff₀ hη'_pos).mp h1
    rw [div_le_iff₀ (by positivity)]
    linarith only [h1']
  have hCtot_D : C_tot / (m₀ : ℝ) ^ 2 ≤ δD / 4 := by
    have h1 : 4 * C_tot / δD ≤ (m₀ : ℝ) ^ 2 :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hm₀_sq_ge
    have h1' := (div_le_iff₀ hδD_pos).mp h1
    rw [div_le_iff₀ (by positivity)]
    linarith only [h1']
  have hCfin_η : C_fin / (m₀ : ℝ) ^ 2 ≤ η' / 4 := by
    have h1 : 4 * C_fin / η' ≤ (m₀ : ℝ) ^ 2 := (le_max_right _ _).trans hm₀_sq_ge
    have h1' := (div_le_iff₀ hη'_pos).mp h1
    rw [div_le_iff₀ (by positivity)]
    linarith only [h1']
  obtain ⟨δ_m₀, hδ_m₀_pos, hδ_m₀⟩ :=
    Metric.continuousAt_iff.mp (lyapAvg_continuousAt_beta hB_ana m₀ α) ε₀ hε₀_pos
  obtain ⟨δ_2m₀, hδ_2m₀_pos, hδ_2m₀⟩ :=
    Metric.continuousAt_iff.mp (lyapAvg_continuousAt_beta hB_ana (2 * m₀) α) ε₀ hε₀_pos
  set Δ : ℝ := min Δ₁ (min δ_m₀ δ_2m₀)
  have hΔ_pos : 0 < Δ := lt_min hΔ₁_pos (lt_min hδ_m₀_pos hδ_2m₀_pos)
  have hev_close : ∀ᶠ j in atTop, |(p j : ℝ) / (q j : ℝ) - α| < Δ := by
    filter_upwards [happrox.eventually (Metric.ball_mem_nhds α hΔ_pos)] with j hj
    simpa only [Metric.mem_ball, Real.dist_eq] using hj
  have hev_large : ∀ᶠ j in atTop, m₀ * K_end ≤ 2 * q j := by
    filter_upwards [hq_top.eventually (Filter.eventually_ge_atTop (m₀ * K_end))] with j hj
    omega
  filter_upwards [hev_close, hev_large] with j hj_close hj_large
  set β : ℝ := (p j : ℝ) / (q j : ℝ)
  have hβ_Δ₁ : |β - α| < Δ₁ := hj_close.trans_le (min_le_left _ _)
  let D : ℕ → ℝ := fun n ↦ lyapAvg B β n - lyapAvg B β (2 * n)
  let Q : ℕ → ℝ := fun n ↦ lyapAvg B β n - 6 * D n
  have hD_nn : ∀ n, 0 < n → 0 ≤ D n := fun n hn ↦ by
    dsimp only [D]
    linarith only [lyapAvg_mul_le hB_ana β (k := 2) (m := n) (by omega) hn]
  have hD_m₀ : D m₀ ≤ δD := by
    have h1 := hN_lim m₀ hm₀_ge_lim
    have h2 := hN_lim (2 * m₀) (by omega)
    have h3 := hδ_m₀ (by
      rw [Real.dist_eq]; exact hj_close.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have h4 := hδ_2m₀ (by
      rw [Real.dist_eq]; exact hj_close.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq, abs_lt] at h1 h2 h3 h4
    have hε₀_D : ε₀ ≤ δD / 4 := min_le_right _ _
    dsimp only [D]
    linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, hε₀_D]
  have hQ_m₀ : L - η' / 4 ≤ Q m₀ := by
    have h1 := hN_lim m₀ hm₀_ge_lim
    have h3 := hδ_m₀ (by
      rw [Real.dist_eq]; exact hj_close.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    rw [Real.dist_eq, abs_lt] at h1 h3
    have hε₀_η : ε₀ ≤ η' / 100 := min_le_left _ _
    dsimp only [Q]
    linarith only [h1.1, h3.1, hD_m₀, hδD_le_η, hε₀_η, hη'_pos]
  have hscale_data : ∀ ms : ℕ, m₀ ≤ ms → 2 * ms ≤ 2 * q j →
      D ms ≤ δD → L - 5 * η' / 16 ≤ Q ms →
      (10 : ℝ) ≤ (ms : ℝ) * (lyapAvg B β ms - σ) ∧
      4 * (L + L / 32) + 5 * σ ≤ lyapAvg B β ms + 4 * lyapAvg B β (2 * ms) ∧
      16 / ((ms : ℝ) * Real.exp ((ms : ℝ) * (lyapAvg B β ms - σ) / 2)) ≤
        1024 / (L ^ 2 * (ms : ℝ) ^ 2) := fun ms hm₀_ms _ hDms hQms ↦ by
    have hms_pos : 0 < ms := lt_of_lt_of_le hm₀_pos hm₀_ms
    have hms_posR : (0 : ℝ) < (ms : ℝ) := Nat.cast_pos.mpr hms_pos
    have hLms_ge : (15 / 16 : ℝ) * L ≤ lyapAvg B β ms := by
      have hDnn := hD_nn ms hms_pos
      dsimp only [Q] at hQms
      linarith only [hQms, hDnn, hη'_le_L, hL_pos]
    have hsub_σ : L / 2 ≤ lyapAvg B β ms - σ := by linarith only [hLms_ge, hσ_le_L, hL_pos]
    refine ⟨?_, ?_, avalanche_err_le_inv_sq hL_pos hms_pos hsub_σ⟩
    · have hmR : (m₀ : ℝ) ≤ (ms : ℝ) := by exact_mod_cast hm₀_ms
      calc (10 : ℝ) = (20 / L) * (L / 2) := by field_simp [hL_pos.ne']; norm_num
        _ ≤ (m₀ : ℝ) * (L / 2) := mul_le_mul_of_nonneg_right hm₀_mu (by positivity)
        _ ≤ (ms : ℝ) * (lyapAvg B β ms - σ) :=
            mul_le_mul hmR hsub_σ (by positivity) hms_posR.le
    · dsimp only [D] at hDms
      linarith only [hLms_ge, hDms, hδD_le_L, hσ_le_L, hL_pos]
  obtain ⟨S, hS_le, hS_lt⟩ := exists_max_pow4_mul_le (Nat.mul_pos hm₀_pos hK_end_pos) hj_large
  have hind : ∀ s ≤ S,
      D (4 ^ s * m₀) ≤ δD ∧
        Q m₀ - (2 * C_tot / (m₀ : ℝ) ^ 2) * (1 - (1 / 16 : ℝ) ^ s) ≤
          Q (4 ^ s * m₀) := by
    intro s
    induction s with
    | zero =>
      intro _
      simp only [pow_zero, one_mul, sub_self, mul_zero, sub_zero]
      exact ⟨hD_m₀, le_rfl⟩
    | succ r ih =>
      intro hrS
      obtain ⟨hDr, hQr⟩ := ih (by omega)
      set ms : ℕ := 4 ^ r * m₀
      have hms_pos : 0 < ms := Nat.mul_pos (pow_pos (by omega) r) hm₀_pos
      have hms_posR : (0 : ℝ) < (ms : ℝ) := Nat.cast_pos.mpr hms_pos
      have hm₀_le_ms : m₀ ≤ ms := Nat.le_mul_of_pos_left m₀ (pow_pos (by omega) r)
      have hms_le_2qj : 2 * ms ≤ 2 * q j := by
        have h1 : 4 ^ r * (m₀ * K_end) ≤ 4 ^ S * (m₀ * K_end) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
        have h2 : 2 * ms ≤ 4 ^ r * (m₀ * K_end) := by
          dsimp only [ms]
          calc 2 * (4 ^ r * m₀) = 4 ^ r * (m₀ * 2) := by ring
            _ ≤ 4 ^ r * (m₀ * K_end) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
        exact h2.trans (h1.trans hS_le)
      have h16_nn : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ r := by positivity
      have hQms_ge : L - 5 * η' / 16 ≤ Q ms := by
        have hsub_le : (2 * C_tot / (m₀ : ℝ) ^ 2) * (1 - (1 / 16 : ℝ) ^ r) ≤ η' / 16 := by
          calc (2 * C_tot / (m₀ : ℝ) ^ 2) * (1 - (1 / 16 : ℝ) ^ r)
              ≤ (2 * C_tot / (m₀ : ℝ) ^ 2) * 1 :=
                mul_le_mul_of_nonneg_left (by linarith only [h16_nn]) (by positivity)
            _ = 2 * C_tot / (m₀ : ℝ) ^ 2 := mul_one _
            _ ≤ η' / 16 := hCtot_η
        linarith only [hQr, hQ_m₀, hsub_le]
      obtain ⟨hmu_ge, hangle, herr_le⟩ :=
        hscale_data ms hm₀_le_ms hms_le_2qj hDr hQms_ge
      have hms_lo : (q I₀ : ℝ) ≤ τ * (ms : ℝ) :=
        hm₀_I₀.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm₀_le_ms) hτ_pos.le)
      obtain ⟨hldt_ms, hldt_2ms⟩ :=
        ldt_pair_at_scale hC₁_pos hc₁_pos hM_pos hσ_pos rfl hτ_le
          hq_pos hq_strict hcop happrox_cf hldt hI₀ hms_pos hms_lo hms_le_2qj
      have hquad := avalanche_quad_step hR_pos hM_ge1 hB_ana hB_bound hms_pos
        (by positivity : 0 ≤ C_LDT / (ms : ℝ) ^ 2) hmu_ge
        (hB_upper β hβ_Δ₁ ms (hm₀_ge_N₁.trans hm₀_le_ms)) hangle hldt_ms hldt_2ms
      have hcomb_tot :
          208 * M * (C_LDT / (ms : ℝ) ^ 2) +
            7 * (16 / ((ms : ℝ) * Real.exp ((ms : ℝ) * (lyapAvg B β ms - σ) / 2))) ≤
            C_tot / (ms : ℝ) ^ 2 := by
        have hrew : C_tot / (ms : ℝ) ^ 2 =
            208 * M * (C_LDT / (ms : ℝ) ^ 2) + 7 * (1024 / (L ^ 2 * (ms : ℝ) ^ 2)) := by
          dsimp only [C_tot]; field_simp [hL_pos.ne', hms_posR.ne']; ring
        rw [hrew]
        linarith only [herr_le]
      have hcomb_D :
          32 * M * (C_LDT / (ms : ℝ) ^ 2) +
            16 / ((ms : ℝ) * Real.exp ((ms : ℝ) * (lyapAvg B β ms - σ) / 2)) ≤
            C_tot / (ms : ℝ) ^ 2 := by
        have h1 : (0 : ℝ) ≤ 176 * M * (C_LDT / (ms : ℝ) ^ 2) := by positivity
        have h2 : (0 : ℝ) ≤
            6 * (16 / ((ms : ℝ) * Real.exp ((ms : ℝ) * (lyapAvg B β ms - σ) / 2))) := by
          positivity
        linarith only [hcomb_tot, h1, h2]
      have hms_sq : (ms : ℝ) ^ 2 = (16 : ℝ) ^ r * (m₀ : ℝ) ^ 2 := by
        dsimp only [ms]; push_cast; rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul]; norm_num
      have h4_eq : 4 ^ (r + 1) * m₀ = 4 * ms := by dsimp only [ms]; ring
      rw [h4_eq]
      have h24 : 2 * (4 * ms) = 8 * ms := by ring
      constructor
      · have hC_le : C_tot / (ms : ℝ) ^ 2 ≤ δD / 4 := by
          have hsq : (m₀ : ℝ) ^ 2 ≤ (ms : ℝ) ^ 2 :=
            pow_le_pow_left₀ hm₀_posR.le (by exact_mod_cast hm₀_le_ms) 2
          exact (div_le_div_of_nonneg_left hC_tot_pos.le (by positivity) hsq).trans hCtot_D
        dsimp only [D] at hDr ⊢
        rw [h24]
        linarith only [hquad.1, hDr, hcomb_D, hC_le]
      · have hstep_eq : C_tot / (ms : ℝ) ^ 2 =
            (C_tot / (m₀ : ℝ) ^ 2) * (1 / 16 : ℝ) ^ r := by
          rw [hms_sq, one_div, inv_pow]; field_simp [hm₀_posR.ne']
        have hgeom : (1 / 16 : ℝ) ^ (r + 1) ≤ (1 / 2 : ℝ) * (1 / 16 : ℝ) ^ r := by
          rw [pow_succ']; linarith only [h16_nn]
        have hbound_geom :
            (2 * C_tot / (m₀ : ℝ) ^ 2) * (1 - (1 / 16 : ℝ) ^ r) +
              (C_tot / (m₀ : ℝ) ^ 2) * (1 / 16 : ℝ) ^ r ≤
              (2 * C_tot / (m₀ : ℝ) ^ 2) * (1 - (1 / 16 : ℝ) ^ (r + 1)) := by
          have hnn : 0 ≤ C_tot / (m₀ : ℝ) ^ 2 := by positivity
          rw [mul_div_assoc]
          nlinarith only [hnn, hgeom]
        dsimp only [Q, D] at hQr ⊢
        rw [h24]
        linarith only [hquad.2, hQr, hcomb_tot, hstep_eq, hbound_geom]
  obtain ⟨hDS, hQS⟩ := hind S le_rfl
  set mS : ℕ := 4 ^ S * m₀
  have hmS_pos : 0 < mS := Nat.mul_pos (pow_pos (by omega) S) hm₀_pos
  have hmS_posR : (0 : ℝ) < (mS : ℝ) := Nat.cast_pos.mpr hmS_pos
  have hm₀_le_mS : m₀ ≤ mS := Nat.le_mul_of_pos_left m₀ (pow_pos (by omega) S)
  have hQmS_ge : L - 5 * η' / 16 ≤ Q mS := by
    have h16_nn : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ S := by positivity
    have hsub_le : (2 * C_tot / (m₀ : ℝ) ^ 2) * (1 - (1 / 16 : ℝ) ^ S) ≤ η' / 16 := by
      calc (2 * C_tot / (m₀ : ℝ) ^ 2) * (1 - (1 / 16 : ℝ) ^ S)
          ≤ (2 * C_tot / (m₀ : ℝ) ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith only [h16_nn]) (by positivity)
        _ = 2 * C_tot / (m₀ : ℝ) ^ 2 := mul_one _
        _ ≤ η' / 16 := hCtot_η
    linarith only [hQS, hQ_m₀, hsub_le]
  have hmS_K_le : mS * K_end ≤ 2 * q j := by
    simpa only [mS, Nat.mul_assoc] using hS_le
  have hmS_K_gt : 2 * q j < 4 * K_end * mS := by
    have hrew : 4 ^ (S + 1) * (m₀ * K_end) = 4 * K_end * mS := by dsimp only [mS]; ring
    omega
  have h2mS_le : 2 * mS ≤ 2 * q j :=
    (calc 2 * mS = mS * 2 := by ring
      _ ≤ mS * K_end := Nat.mul_le_mul_left mS (by omega)).trans hmS_K_le
  obtain ⟨hmu_S, hangle_S, herr_S⟩ :=
    hscale_data mS hm₀_le_mS h2mS_le hDS hQmS_ge
  have hmS_lo : (q I₀ : ℝ) ≤ τ * (mS : ℝ) :=
    hm₀_I₀.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm₀_le_mS) hτ_pos.le)
  obtain ⟨hldt_mS, hldt_2mS⟩ :=
    ldt_pair_at_scale hC₁_pos hc₁_pos hM_pos hσ_pos rfl hτ_le
      hq_pos hq_strict hcop happrox_cf hldt hI₀ hmS_pos hmS_lo h2mS_le
  set k : ℕ := (2 * q j) / mS
  set rem : ℕ := (2 * q j) % mS
  have hk_ge : K_end ≤ k := (Nat.le_div_iff_mul_le hmS_pos).mpr (by simpa [mul_comm] using hmS_K_le)
  have hk_ge2 : 2 ≤ k := by omega
  have hk_lt : k < 4 * K_end := (Nat.div_lt_iff_lt_mul hmS_pos).mpr hmS_K_gt
  have hrem_lt : rem < mS := Nat.mod_lt (2 * q j) hmS_pos
  have hdiv_eq : k * mS + rem = 2 * q j := by
    rw [mul_comm]; exact Nat.div_add_mod (2 * q j) mS
  have hfin_ap := avalanche_multi_step hR_pos hM_ge1 hB_ana hB_bound hk_ge2 hmS_pos
    (by positivity : 0 ≤ C_LDT / (mS : ℝ) ^ 2) hmu_S
    (hB_upper β hβ_Δ₁ mS (hm₀_ge_N₁.trans hm₀_le_mS)) hangle_S hldt_mS hldt_2mS
  have hmain_ge : Q mS ≤
      ((2 * (k : ℝ) - 2) / (k : ℝ)) * lyapAvg B β (2 * mS) -
        (((k : ℝ) - 2) / (k : ℝ)) * lyapAvg B β mS := by
    have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hDnn := hD_nn mS hmS_pos
    have hrew : ((2 * (k : ℝ) - 2) / (k : ℝ)) * lyapAvg B β (2 * mS) -
        (((k : ℝ) - 2) / (k : ℝ)) * lyapAvg B β mS =
        lyapAvg B β mS - ((2 * (k : ℝ) - 2) / (k : ℝ)) * D mS := by
      dsimp only [D]; field_simp [hk_posR.ne']; ring
    rw [hrew]
    have hcoeff : (2 * (k : ℝ) - 2) / (k : ℝ) ≤ 6 := by
      rw [div_le_iff₀ hk_posR]; linarith only [hk_posR]
    dsimp only [Q]
    nlinarith only [hDnn, hcoeff]
  have herr_fin_le :
      4 * (k : ℝ) * M * (C_LDT / (mS : ℝ) ^ 2) +
        16 / ((mS : ℝ) * Real.exp ((mS : ℝ) * (lyapAvg B β mS - σ) / 2)) ≤ η' / 4 := by
    have h1 : 4 * (k : ℝ) * M * (C_LDT / (mS : ℝ) ^ 2) ≤
        16 * (K_end : ℝ) * M * C_LDT / (mS : ℝ) ^ 2 := by
      have hkR : (k : ℝ) ≤ 4 * (K_end : ℝ) := by exact_mod_cast hk_lt.le
      rw [mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hMC : 0 ≤ M * C_LDT := by positivity
      calc 4 * (k : ℝ) * M * C_LDT = (4 * (k : ℝ)) * (M * C_LDT) := by ring
        _ ≤ (16 * (K_end : ℝ)) * (M * C_LDT) :=
            mul_le_mul_of_nonneg_right (by linarith only [hkR]) hMC
        _ = 16 * (K_end : ℝ) * M * C_LDT := by ring
    have hsum : 16 * (K_end : ℝ) * M * C_LDT / (mS : ℝ) ^ 2 +
        1024 / (L ^ 2 * (mS : ℝ) ^ 2) = C_fin / (mS : ℝ) ^ 2 := by
      dsimp only [C_fin]; field_simp [hL_pos.ne', hmS_posR.ne']
    have hsq : (m₀ : ℝ) ^ 2 ≤ (mS : ℝ) ^ 2 :=
      pow_le_pow_left₀ hm₀_posR.le (by exact_mod_cast hm₀_le_mS) 2
    have hle : C_fin / (mS : ℝ) ^ 2 ≤ η' / 4 :=
      (div_le_div_of_nonneg_left hC_fin_pos.le (by positivity) hsq).trans hCfin_η
    linarith only [h1, herr_S, hsum, hle]
  have hkmS_ge : L - 9 * η' / 16 ≤ lyapAvg B β (k * mS) := by
    linarith only [hfin_ap, hmain_ge, hQmS_ge, herr_fin_le]
  have hrem_step := lyapAvg_add_rem_ge hB_ana hM_pos.le hB_bound β
    (Nat.mul_pos (by omega : 0 < k) hmS_pos) rem
  rw [hdiv_eq] at hrem_step
  have hrem_err : ((rem : ℝ) / ((k * mS : ℕ) : ℝ)) * (2 * M) ≤ η' / 8 := by
    have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hremR : (rem : ℝ) ≤ (mS : ℝ) := by exact_mod_cast hrem_lt.le
    have hKeR : (K_end : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have hKe_pos : (0 : ℝ) < (K_end : ℝ) := Nat.cast_pos.mpr hK_end_pos
    have hfrac : (rem : ℝ) / ((k * mS : ℕ) : ℝ) ≤ 1 / (K_end : ℝ) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) hKe_pos]
      nlinarith only [hremR, hKeR, hKe_pos, hmS_posR]
    have hM_Ke : (1 / (K_end : ℝ)) * (2 * M) ≤ η' / 8 := by
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hKe_pos]
      have hmul := mul_le_mul_of_nonneg_left hK_end_bound hη'_pos.le
      rw [mul_div_cancel₀ _ hη'_pos.ne'] at hmul
      linarith only [hmul]
    exact (mul_le_mul_of_nonneg_right hfrac (by positivity)).trans hM_Ke
  change L - η ≤ lyapAvg B β (2 * q j)
  linarith only [hkmS_ge, hrem_step, hrem_err, hη'_le_η, hη'_pos]

end ZeroBetaBootstrap

end Dynamics
