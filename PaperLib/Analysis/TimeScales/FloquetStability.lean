/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.TimeScales.LinearSystem
public import PaperLib.LinearAlgebra.Matrix.SpectralPower

import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Floquet Periodicity and Stability Trichotomy on Time Scales

This module develops Floquet theory for $P$-periodic regressive linear dynamic systems
$x^\Delta(t) = A(t)\,x(t)$ on an arbitrary $P$-periodic time scale `𝕋` under standard Lean axioms:

1. **Stability predicates**: `TimeScale.IsStableFrom`, `TimeScale.IsExpStableFrom`,
   `TimeScale.IsUnstableFrom`, their `_def`/`_iff` characterizations, and
   `TimeScale.IsExpStableFrom.isStableFrom`.
2. **Floquet period shift identities**: `TimeScale.IsFundMatrixFrom.add_period` and
   `TimeScale.IsFundMatrixFrom.add_nsmul_period` relating a normalized fundamental matrix `Φ` at
   shifted times `t + k • P` to powers of the monodromy matrix `Φ (t₀ + P)`.
3. **Floquet stability and instability trichotomy**:
   `TimeScale.IsFundMatrixFrom.isExpStableFrom_of_multiplier_norm_lt_one`,
   `TimeScale.IsFundMatrixFrom.isStableFrom_of_multiplier_norm_lt_one`,
   `TimeScale.IsFundMatrixFrom.isStableFrom_of_semisimple_unit`,
   `TimeScale.IsFundMatrixFrom.exists_linear_growth_of_defective_unit`,
   `TimeScale.IsFundMatrixFrom.isUnstableFrom_of_defective_unit`,
   `TimeScale.IsFundMatrixFrom.isUnstableFrom_of_one_lt_norm_multiplier`, and
   `TimeScale.IsFundMatrixFrom.floquet_stability_trichotomy`.
-/

public section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Operator

namespace TimeScale

/-! ### 1. Stability Predicates for Linear Dynamic Systems -/

section StabilityPredicates

/-- Lyapunov stability from `t₀` of the linear dynamic system `x^Δ(t) = A(t) *ᵥ x(t)` on `𝕋`. -/
@[expose] def IsStableFrom {n : Type*} [Fintype n]
    (𝕋 : TimeScale) (A : ℝ → Matrix n n ℝ) (t₀ : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x₀ : n → ℝ, ‖x₀‖ < δ →
    ∀ x : ℝ → n → ℝ, 𝕋.IsLinearSysSolFrom A t₀ x → x t₀ = x₀ →
      ∀ t ∈ 𝕋, t₀ ≤ t → ‖x t‖ < ε

/-- Definitional unfolding lemma for `TimeScale.IsStableFrom`. -/
theorem isStableFrom_def {n : Type*} [Fintype n]
    (𝕋 : TimeScale) (A : ℝ → Matrix n n ℝ) (t₀ : ℝ) :
    𝕋.IsStableFrom A t₀ =
      (∀ ε > 0, ∃ δ > 0, ∀ x₀ : n → ℝ, ‖x₀‖ < δ →
        ∀ x : ℝ → n → ℝ, 𝕋.IsLinearSysSolFrom A t₀ x → x t₀ = x₀ →
          ∀ t ∈ 𝕋, t₀ ≤ t → ‖x t‖ < ε) := rfl

/-- Characterization of `TimeScale.IsStableFrom`. -/
@[simp, grind =]
theorem isStableFrom_iff {n : Type*} [Fintype n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} :
    𝕋.IsStableFrom A t₀ ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x₀ : n → ℝ, ‖x₀‖ < δ →
        ∀ x : ℝ → n → ℝ, 𝕋.IsLinearSysSolFrom A t₀ x → x t₀ = x₀ →
          ∀ t ∈ 𝕋, t₀ ≤ t → ‖x t‖ < ε := Iff.rfl

/-- Exponential stability from `t₀` of the linear dynamic system `x^Δ(t) = A(t) *ᵥ x(t)` on
`𝕋`. -/
@[expose] def IsExpStableFrom {n : Type*} [Fintype n]
    (𝕋 : TimeScale) (A : ℝ → Matrix n n ℝ) (t₀ : ℝ) : Prop :=
  ∃ C > 0, ∃ α > 0, ∀ x : ℝ → n → ℝ, 𝕋.IsLinearSysSolFrom A t₀ x →
    ∀ t ∈ 𝕋, t₀ ≤ t → ‖x t‖ ≤ C * Real.exp (-α * (t - t₀)) * ‖x t₀‖

/-- Definitional unfolding lemma for `TimeScale.IsExpStableFrom`. -/
theorem isExpStableFrom_def {n : Type*} [Fintype n]
    (𝕋 : TimeScale) (A : ℝ → Matrix n n ℝ) (t₀ : ℝ) :
    𝕋.IsExpStableFrom A t₀ =
      (∃ C > 0, ∃ α > 0, ∀ x : ℝ → n → ℝ, 𝕋.IsLinearSysSolFrom A t₀ x →
        ∀ t ∈ 𝕋, t₀ ≤ t → ‖x t‖ ≤ C * Real.exp (-α * (t - t₀)) * ‖x t₀‖) := rfl

/-- Characterization of `TimeScale.IsExpStableFrom`. -/
@[simp, grind =]
theorem isExpStableFrom_iff {n : Type*} [Fintype n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} :
    𝕋.IsExpStableFrom A t₀ ↔
      ∃ C > 0, ∃ α > 0, ∀ x : ℝ → n → ℝ, 𝕋.IsLinearSysSolFrom A t₀ x →
        ∀ t ∈ 𝕋, t₀ ≤ t → ‖x t‖ ≤ C * Real.exp (-α * (t - t₀)) * ‖x t₀‖ := Iff.rfl

/-- Instability from `t₀` of the linear dynamic system `x^Δ(t) = A(t) *ᵥ x(t)` on `𝕋`, defined
as the negation of `TimeScale.IsStableFrom`. -/
@[expose] def IsUnstableFrom {n : Type*} [Fintype n]
    (𝕋 : TimeScale) (A : ℝ → Matrix n n ℝ) (t₀ : ℝ) : Prop :=
  ¬ 𝕋.IsStableFrom A t₀

/-- Definitional unfolding lemma for `TimeScale.IsUnstableFrom`. -/
theorem isUnstableFrom_def {n : Type*} [Fintype n]
    (𝕋 : TimeScale) (A : ℝ → Matrix n n ℝ) (t₀ : ℝ) :
    𝕋.IsUnstableFrom A t₀ = ¬ 𝕋.IsStableFrom A t₀ := rfl

/-- Characterization of `TimeScale.IsUnstableFrom`. -/
@[simp, grind =]
theorem isUnstableFrom_iff {n : Type*} [Fintype n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {t₀ : ℝ} :
    𝕋.IsUnstableFrom A t₀ ↔ ¬ 𝕋.IsStableFrom A t₀ := Iff.rfl

/-- Exponential stability implies Lyapunov stability on `[t₀, ∞) ∩ 𝕋`. -/
theorem IsExpStableFrom.isStableFrom {n : Type*} [Fintype n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {t₀ : ℝ}
    (hexp : 𝕋.IsExpStableFrom A t₀) : 𝕋.IsStableFrom A t₀ := by
  rcases hexp with ⟨C, hC, α, hα, hbound⟩
  intro ε hε
  refine ⟨ε / C, div_pos hε hC, fun x₀ hx₀ x hx hxt₀ t ht ht₀t ↦ ?_⟩
  have hexp_le : Real.exp (-α * (t - t₀)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  calc ‖x t‖ ≤ C * Real.exp (-α * (t - t₀)) * ‖x t₀‖ := hbound x hx t ht ht₀t
    _ ≤ C * 1 * ‖x₀‖ := by
        rw [hxt₀]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le (le_of_lt hC)) (norm_nonneg _)
    _ = C * ‖x₀‖ := by ring
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hx₀ hC
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hC)

end StabilityPredicates

/-! ### 2. Floquet Period Shift Identities -/

section PeriodShift

/-- **Floquet period shift identity.** If `𝕋` is `P`-periodic, `A` is `P`-periodic on `𝕋`,
`t₀ ∈ 𝕋`, and `Φ` is a normalized fundamental matrix from `t₀`, then
`Φ (t + P) = Φ t * Φ (t₀ + P)` for all `t ∈ 𝕋` with `t₀ ≤ t`. -/
theorem IsFundMatrixFrom.add_period {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {P t₀ : ℝ} {Φ : ℝ → Matrix n n ℝ}
    (hA : 𝕋.IsRdContinuous A) (hreg : 𝕋.IsMatrixRegressive A)
    (hP : 𝕋.IsPeriodic P) (hA_per : ∀ t ∈ 𝕋, A (t + P) = A t)
    (ht₀ : t₀ ∈ 𝕋) (hΦ : 𝕋.IsFundMatrixFrom A t₀ Φ) :
    ∀ t ∈ 𝕋, t₀ ≤ t → Φ (t + P) = Φ t * Φ (t₀ + P) := by
  have hshift_deriv : ∀ t ∈ 𝕋.kappaTop, t₀ ≤ t → ¬ IsGreatest (𝕋 : Set ℝ) t →
      PaperLib.TimeScale.HasVecDeltaDerivAt 𝕋 (fun s ↦ Φ (s + P)) (A t * Φ (t + P)) t := by
    intro t ht ht₀t _
    have htT : t ∈ 𝕋 := 𝕋.kappaTop_subset_carrier ht
    have htP_mem : t + P ∈ 𝕋 := hP.add_mem htT
    have htP_kappa : t + P ∈ 𝕋.kappaTop := hP.kappaTop_eq_carrier ▸ htP_mem
    have htP_notmax : ¬ IsGreatest (𝕋 : Set ℝ) (t + P) :=
      fun hmax ↦ hP.not_bddAbove ⟨t + P, hmax.2⟩
    have hd_shift := hΦ.2.2 (t + P) htP_kappa (by linarith [hP.pos]) htP_notmax
    rw [hA_per t htT] at hd_shift
    rw [PaperLib.TimeScale.hasVecDeltaDerivAt_iff] at hd_shift ⊢
    refine ⟨ht, fun ε hε ↦ ?_⟩
    rcases hd_shift.2 ε hε with ⟨δ, hδ, hbound⟩
    refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
    have hb := hbound (s + P) (hP.add_mem hs) (by simpa [add_sub_add_right_eq_sub] using hdist)
    rwa [hP.sigma_add_period htT, add_sub_add_right_eq_sub] at hb
  intro t ht ht₀t
  ext i j
  let v : ℝ → n → ℝ := fun s r ↦ Φ (s + P) r j
  have hv_sol : 𝕋.IsLinearSysSolFrom A t₀ v := by
    refine ⟨?_, fun s hs ht₀s hmax ↦ ?_⟩
    · refine continuousOn_pi.mpr fun r ↦ ?_
      have hcomp := hΦ.1.comp (continuous_id.add continuous_const).continuousOn
        fun τ hτ ↦ hP.add_mem hτ
      exact (continuous_apply j).comp_continuousOn
        ((continuous_apply r).comp_continuousOn hcomp)
    · rw [PaperLib.TimeScale.hasVecDeltaDerivAt_pi hs]
      intro r
      have hd_r :=
        ((PaperLib.TimeScale.hasVecDeltaDerivAt_matrix_iff hs).mp
          (hshift_deriv s hs ht₀s hmax)) r j
      simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hd_r
  have hcol := hv_sol.eq_mulVec_of_isFundMatrixFrom hA hreg ht₀ hΦ t ht ht₀t
  simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun hcol i

/-- **Iterated Floquet period shift identity.** Under the hypotheses of
`TimeScale.IsFundMatrixFrom.add_period`, `Φ (t + k • P) = Φ t * (Φ (t₀ + P)) ^ k` for every
`k : ℕ` and `t ∈ 𝕋` with `t₀ ≤ t`. -/
theorem IsFundMatrixFrom.add_nsmul_period {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {P t₀ : ℝ} {Φ : ℝ → Matrix n n ℝ}
    (hA : 𝕋.IsRdContinuous A) (hreg : 𝕋.IsMatrixRegressive A)
    (hP : 𝕋.IsPeriodic P) (hA_per : ∀ t ∈ 𝕋, A (t + P) = A t)
    (ht₀ : t₀ ∈ 𝕋) (hΦ : 𝕋.IsFundMatrixFrom A t₀ Φ) (k : ℕ) :
    ∀ t ∈ 𝕋, t₀ ≤ t → Φ (t + k • P) = Φ t * (Φ (t₀ + P)) ^ k := by
  induction k with
  | zero => intro t _ _; simp
  | succ k ih =>
    intro t ht ht₀t
    have hk_ge : t₀ ≤ t + (k : ℝ) * P :=
      by linarith [mul_nonneg (Nat.cast_nonneg k) (le_of_lt hP.pos)]
    have hstep1 := hΦ.add_period hA hreg hP hA_per ht₀ (t + (k : ℝ) * P)
      (hP.add_nat_mul_mem ht k) hk_ge
    have hstep2 := ih t ht ht₀t
    have heq : t + (k + 1) • P = (t + (k : ℝ) * P) + P := by
      rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
    rw [heq, hstep1, nsmul_eq_mul] at *
    rw [hstep2, pow_succ, mul_assoc]

end PeriodShift

/-! ### 3. Floquet Stability and Instability Trichotomy -/

section FloquetStability

private lemma period_decomp {𝕋 : TimeScale} {P t₀ t : ℝ}
    (hP : 𝕋.IsPeriodic P) (ht₀ : t₀ ∈ 𝕋) (ht : t ∈ 𝕋) (ht₀t : t₀ ≤ t) :
    ∃ (k : ℕ) (s : ℝ), s ∈ 𝕋.Icc t₀ (t₀ + P) ∧ t = s + k • P ∧
      (k : ℝ) * P ≤ t - t₀ ∧ t - t₀ < ((k : ℝ) + 1) * P := by
  have hP_pos : 0 < P := hP.pos
  set k : ℕ := ⌊(t - t₀) / P⌋₊
  set s : ℝ := t - (k : ℝ) * P
  have hq_nonneg : 0 ≤ (t - t₀) / P := div_nonneg (sub_nonneg.mpr ht₀t) (le_of_lt hP_pos)
  have hkP_le : (k : ℝ) * P ≤ t - t₀ := (le_div_iff₀ hP_pos).mp (Nat.floor_le hq_nonneg)
  have hlt_k1P : t - t₀ < ((k : ℝ) + 1) * P := (div_lt_iff₀ hP_pos).mp (Nat.lt_floor_add_one _)
  have hs_mem : ∀ m : ℕ, m ≤ k → t - (m : ℝ) * P ∈ 𝕋 := by
    intro m hm
    induction m with
    | zero => simpa using ht
    | succ m ihm =>
      have hprev := ihm (Nat.le_of_succ_le hm)
      have hle_step : t₀ + P ≤ t - (m : ℝ) * P := by
        have hmul : ((m + 1 : ℕ) : ℝ) * P ≤ (k : ℝ) * P :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (le_of_lt hP_pos)
        rw [Nat.cast_add, Nat.cast_one] at hmul; linarith
      have hsub := hP.sub_period_mem_of_le ht₀ hprev hle_step
      have heq : t - ((m + 1 : ℕ) : ℝ) * P = (t - (m : ℝ) * P) - P := by
        rw [Nat.cast_add, Nat.cast_one]; ring
      rwa [heq]
  refine ⟨k, s, mem_Icc.mpr ⟨by dsimp [s]; linarith, by dsimp [s]; linarith, hs_mem k le_rfl⟩,
    ?_, hkP_le, hlt_k1P⟩
  dsimp [s]; rw [nsmul_eq_mul]; ring

private lemma exists_fundMatrix_period_bound {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {P t₀ : ℝ} {Φ : ℝ → Matrix n n ℝ}
    (hP : 𝕋.IsPeriodic P) (ht₀ : t₀ ∈ 𝕋) (hΦ : 𝕋.IsFundMatrixFrom A t₀ Φ) :
    ∃ K > 0, ∀ s ∈ 𝕋.Icc t₀ (t₀ + P), ‖Φ s‖ ≤ K := by
  have hne : (𝕋.Icc t₀ (t₀ + P)).Nonempty :=
    ⟨t₀, mem_Icc.mpr ⟨le_rfl, by linarith [hP.pos], ht₀⟩⟩
  obtain ⟨s₀, _, hs₀_max⟩ :=
    (𝕋.isCompact_Icc t₀ (t₀ + P)).exists_isMaxOn hne
      (continuous_norm.comp_continuousOn (hΦ.1.mono (𝕋.Icc_subset_carrier t₀ (t₀ + P))))
  refine ⟨‖Φ s₀‖ + 1, by positivity, fun s hs ↦ ?_⟩
  have hle : ‖Φ s‖ ≤ ‖Φ s₀‖ := hs₀_max hs
  linarith

/-- **Floquet exponential stability.** If `𝕋` is `P`-periodic, `A` is $\mathrm{rd}$-continuous,
regressive, and `P`-periodic on `𝕋`, `t₀ ∈ 𝕋`, `Φ` is a normalized fundamental matrix from `t₀`,
and every Floquet multiplier `μ : ℂ` of the monodromy matrix `Φ (t₀ + P)` satisfies `‖μ‖ < 1`,
then the linear system is exponentially stable from `t₀`. -/
theorem IsFundMatrixFrom.isExpStableFrom_of_multiplier_norm_lt_one
    {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {P t₀ : ℝ} {Φ : ℝ → Matrix n n ℝ}
    (hA : 𝕋.IsRdContinuous A) (hreg : 𝕋.IsMatrixRegressive A)
    (hP : 𝕋.IsPeriodic P) (hA_per : ∀ t ∈ 𝕋, A (t + P) = A t)
    (ht₀ : t₀ ∈ 𝕋) (hΦ : 𝕋.IsFundMatrixFrom A t₀ Φ)
    (hspec : ∀ μ : ℂ, (Φ (t₀ + P)).IsFloquetMultiplier μ → ‖μ‖ < 1) :
    𝕋.IsExpStableFrom A t₀ := by
  obtain ⟨C₀, hC₀, γ, hγ_mem, hpow⟩ :=
    (Φ (t₀ + P)).exists_pow_mulVec_bound_of_norm_lt_one hspec
  obtain ⟨K, hK, hΦ_bd⟩ := exists_fundMatrix_period_bound hP ht₀ hΦ
  have hP_pos : 0 < P := hP.pos
  have hlog_neg : Real.log γ < 0 := Real.log_neg hγ_mem.1 hγ_mem.2
  set α : ℝ := -Real.log γ / P
  have hα : 0 < α := div_pos (neg_pos.mpr hlog_neg) hP_pos
  set C : ℝ := K * C₀ / γ
  have hC : 0 < C := div_pos (mul_pos hK hC₀) hγ_mem.1
  refine ⟨C, hC, α, hα, fun x hx t ht ht₀t ↦ ?_⟩
  obtain ⟨k, s, hs_icc, ht_eq, _, hlt_k1P⟩ := period_decomp hP ht₀ ht ht₀t
  have hs_ge : t₀ ≤ s := (mem_Icc.mp hs_icc).1
  have hs_mem : s ∈ 𝕋 := (mem_Icc.mp hs_icc).2.2
  have hx_eq : x t = Φ s *ᵥ ((Φ (t₀ + P)) ^ k *ᵥ x t₀) := by
    rw [hx.eq_mulVec_of_isFundMatrixFrom hA hreg ht₀ hΦ t ht ht₀t, ht_eq,
      hΦ.add_nsmul_period hA hreg hP hA_per ht₀ k s hs_mem hs_ge, Matrix.mulVec_mulVec]
  have hγk_le : γ ^ k ≤ Real.exp (-α * (t - t₀)) / γ := by
    have hk_gt : (t - t₀) / P - 1 < (k : ℝ) := by
      have : (t - t₀) / P < (k : ℝ) + 1 := (div_lt_iff₀ hP_pos).mpr hlt_k1P
      linarith
    have hexp_arg : (k : ℝ) * Real.log γ ≤ -α * (t - t₀) - Real.log γ := by
      have hmul := mul_le_mul_of_nonpos_right (le_of_lt hk_gt) (le_of_lt hlog_neg)
      have halg : ((t - t₀) / P - 1) * Real.log γ = -α * (t - t₀) - Real.log γ := by
        dsimp [α]; field_simp
      linarith
    calc γ ^ k = (Real.exp (Real.log γ)) ^ k := by rw [Real.exp_log hγ_mem.1]
      _ = Real.exp ((k : ℝ) * Real.log γ) := (Real.exp_nat_mul (Real.log γ) k).symm
      _ ≤ Real.exp (-α * (t - t₀) - Real.log γ) := Real.exp_le_exp.mpr hexp_arg
      _ = Real.exp (-α * (t - t₀)) / γ := by
          rw [Real.exp_sub, Real.exp_log hγ_mem.1]
  calc ‖x t‖ = ‖Φ s *ᵥ ((Φ (t₀ + P)) ^ k *ᵥ x t₀)‖ := by rw [hx_eq]
    _ ≤ ‖Φ s‖ * ‖(Φ (t₀ + P)) ^ k *ᵥ x t₀‖ := Matrix.linfty_opNorm_mulVec _ _
    _ ≤ K * (C₀ * γ ^ k * ‖x t₀‖) :=
        mul_le_mul (hΦ_bd s hs_icc) (hpow k (x t₀)) (norm_nonneg _) (le_of_lt hK)
    _ ≤ K * (C₀ * (Real.exp (-α * (t - t₀)) / γ) * ‖x t₀‖) := by gcongr
    _ = C * Real.exp (-α * (t - t₀)) * ‖x t₀‖ := by dsimp [C]; ring

/-- **Floquet Lyapunov stability under strict spectral contraction.** Direct consequence of
`TimeScale.IsFundMatrixFrom.isExpStableFrom_of_multiplier_norm_lt_one`. -/
theorem IsFundMatrixFrom.isStableFrom_of_multiplier_norm_lt_one
    {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {P t₀ : ℝ} {Φ : ℝ → Matrix n n ℝ}
    (hA : 𝕋.IsRdContinuous A) (hreg : 𝕋.IsMatrixRegressive A)
    (hP : 𝕋.IsPeriodic P) (hA_per : ∀ t ∈ 𝕋, A (t + P) = A t)
    (ht₀ : t₀ ∈ 𝕋) (hΦ : 𝕋.IsFundMatrixFrom A t₀ Φ)
    (hspec : ∀ μ : ℂ, (Φ (t₀ + P)).IsFloquetMultiplier μ → ‖μ‖ < 1) :
    𝕋.IsStableFrom A t₀ :=
  (hΦ.isExpStableFrom_of_multiplier_norm_lt_one hA hreg hP hA_per ht₀ hspec).isStableFrom

/-- **Floquet Lyapunov stability for semisimple unit-circle spectrum.** If all Floquet
multipliers `μ` of `Φ (t₀ + P)` satisfy `‖μ‖ ≤ 1` and every multiplier with `‖μ‖ = 1` is
semisimple (`geomMultiplicity = algMultiplicity` for `(Φ (t₀ + P)).map (algebraMap ℝ ℂ)`), then
the linear system is stable from `t₀`. -/
theorem IsFundMatrixFrom.isStableFrom_of_semisimple_unit
    {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {P t₀ : ℝ} {Φ : ℝ → Matrix n n ℝ}
    (hA : 𝕋.IsRdContinuous A) (hreg : 𝕋.IsMatrixRegressive A)
    (hP : 𝕋.IsPeriodic P) (hA_per : ∀ t ∈ 𝕋, A (t + P) = A t)
    (ht₀ : t₀ ∈ 𝕋) (hΦ : 𝕋.IsFundMatrixFrom A t₀ Φ)
    (hdisk : ∀ μ : ℂ, (Φ (t₀ + P)).IsFloquetMultiplier μ → ‖μ‖ ≤ 1)
    (hsemi : ∀ μ : ℂ, (Φ (t₀ + P)).IsFloquetMultiplier μ → ‖μ‖ = 1 →
      ((Φ (t₀ + P)).map (algebraMap ℝ ℂ)).geomMultiplicity μ =
        ((Φ (t₀ + P)).map (algebraMap ℝ ℂ)).algMultiplicity μ) :
    𝕋.IsStableFrom A t₀ := by
  obtain ⟨C₀, hC₀, hpow⟩ :=
    (Φ (t₀ + P)).exists_pow_mulVec_bound_of_semisimple_unit hdisk hsemi
  obtain ⟨K, hK, hΦ_bd⟩ := exists_fundMatrix_period_bound hP ht₀ hΦ
  intro ε hε
  refine ⟨ε / (K * C₀), div_pos hε (mul_pos hK hC₀), fun x₀ hx₀ x hx hxt₀ t ht ht₀t ↦ ?_⟩
  obtain ⟨k, s, hs_icc, ht_eq, _, _⟩ := period_decomp hP ht₀ ht ht₀t
  have hs_ge : t₀ ≤ s := (mem_Icc.mp hs_icc).1
  have hs_mem : s ∈ 𝕋 := (mem_Icc.mp hs_icc).2.2
  have hx_eq : x t = Φ s *ᵥ ((Φ (t₀ + P)) ^ k *ᵥ x t₀) := by
    rw [hx.eq_mulVec_of_isFundMatrixFrom hA hreg ht₀ hΦ t ht ht₀t, ht_eq,
      hΦ.add_nsmul_period hA hreg hP hA_per ht₀ k s hs_mem hs_ge, Matrix.mulVec_mulVec]
  calc ‖x t‖ = ‖Φ s *ᵥ ((Φ (t₀ + P)) ^ k *ᵥ x t₀)‖ := by rw [hx_eq]
    _ ≤ ‖Φ s‖ * ‖(Φ (t₀ + P)) ^ k *ᵥ x t₀‖ := Matrix.linfty_opNorm_mulVec _ _
    _ ≤ K * (C₀ * ‖x₀‖) := by
        rw [← hxt₀]
        exact mul_le_mul (hΦ_bd s hs_icc) (hpow k (x t₀)) (norm_nonneg _) (le_of_lt hK)
    _ = (K * C₀) * ‖x₀‖ := by ring
    _ < (K * C₀) * (ε / (K * C₀)) := mul_lt_mul_of_pos_left hx₀ (mul_pos hK hC₀)
    _ = ε := mul_div_cancel₀ ε (ne_of_gt (mul_pos hK hC₀))

private lemma isUnstableFrom_of_unbounded_orbit
    {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {P t₀ : ℝ} {Φ : ℝ → Matrix n n ℝ}
    (hP : 𝕋.IsPeriodic P) (hA_per : ∀ t ∈ 𝕋, A (t + P) = A t)
    (hA : 𝕋.IsRdContinuous A) (hreg : 𝕋.IsMatrixRegressive A)
    (ht₀ : t₀ ∈ 𝕋) (hΦ : 𝕋.IsFundMatrixFrom A t₀ Φ)
    {v : n → ℝ} (hv_ne : v ≠ 0) (hunbdd : ∀ B : ℝ, ∃ k : ℕ, B < ‖(Φ (t₀ + P)) ^ k *ᵥ v‖) :
    𝕋.IsUnstableFrom A t₀ := by
  intro hstab
  obtain ⟨δ, hδ, hδ_bound⟩ := hstab 1 zero_lt_one
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  set scale : ℝ := δ / (2 * ‖v‖)
  have hscale_pos : 0 < scale := div_pos hδ (by positivity)
  let x₀ : n → ℝ := scale • v
  have hx₀_norm : ‖x₀‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hscale_pos)]
    calc scale * ‖v‖ = δ / 2 := by dsimp [scale]; field_simp
      _ < δ := half_lt_self hδ
  have hx_sol : 𝕋.IsLinearSysSolFrom A t₀ (fun t ↦ Φ t *ᵥ x₀) := hΦ.mulVec_const x₀
  have hx_t₀ : Φ t₀ *ᵥ x₀ = x₀ := by rw [hΦ.2.1, Matrix.one_mulVec]
  obtain ⟨k, hk_unbdd⟩ := hunbdd (1 / scale + 1)
  have htk_mem : t₀ + (k : ℝ) * P ∈ 𝕋 := hP.add_nat_mul_mem ht₀ k
  have htk_ge : t₀ ≤ t₀ + (k : ℝ) * P := by
    linarith [mul_nonneg (Nat.cast_nonneg k) (le_of_lt hP.pos)]
  have hbound_k := hδ_bound x₀ hx₀_norm (fun t ↦ Φ t *ᵥ x₀) hx_sol hx_t₀
    (t₀ + (k : ℝ) * P) htk_mem htk_ge
  have heval_k : Φ (t₀ + (k : ℝ) * P) *ᵥ x₀ = scale • ((Φ (t₀ + P)) ^ k *ᵥ v) := by
    have hper := hΦ.add_nsmul_period hA hreg hP hA_per ht₀ k t₀ ht₀ le_rfl
    rw [nsmul_eq_mul, hΦ.2.1, one_mul] at hper
    rw [hper, Matrix.mulVec_smul]
  rw [heval_k, norm_smul, Real.norm_of_nonneg (le_of_lt hscale_pos)] at hbound_k
  have h1 : 1 < scale * (1 / scale + 1) := by
    rw [mul_add, mul_one_div_cancel (ne_of_gt hscale_pos), mul_one]; linarith
  have h2 : scale * (1 / scale + 1) ≤ scale * ‖(Φ (t₀ + P)) ^ k *ᵥ v‖ :=
    mul_le_mul_of_nonneg_left (le_of_lt hk_unbdd) (le_of_lt hscale_pos)
  linarith

/-- **Linear growth along a trajectory for a defective unit-modulus multiplier.** If `𝕋` is
`P`-periodic, `A` is `P`-periodic, $\mathrm{rd}$-continuous, and regressive on `𝕋`, `t₀ ∈ 𝕋`,
`Φ` is a normalized fundamental matrix from `t₀`, and `Φ (t₀ + P)` has a Floquet multiplier `μ`
with `‖μ‖ = 1` and `geomMultiplicity μ < algMultiplicity μ` for
`(Φ (t₀ + P)).map (algebraMap ℝ ℂ)`, then there exist a nonzero initial vector `x₀`, `c > 0`,
and `t₁ ∈ 𝕋` with `t₀ ≤ t₁` such that `c * (t - t₀) ≤ ‖Φ t *ᵥ x₀‖` for all `t ∈ 𝕋` with
`t₁ ≤ t`. -/
theorem IsFundMatrixFrom.exists_linear_growth_of_defective_unit
    {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {P t₀ : ℝ} {Φ : ℝ → Matrix n n ℝ}
    (hP : 𝕋.IsPeriodic P) (hA_per : ∀ t ∈ 𝕋, A (t + P) = A t)
    (hA : 𝕋.IsRdContinuous A) (hreg : 𝕋.IsMatrixRegressive A)
    (ht₀ : t₀ ∈ 𝕋) (hΦ : 𝕋.IsFundMatrixFrom A t₀ Φ)
    (hdef : ∃ μ : ℂ, (Φ (t₀ + P)).IsFloquetMultiplier μ ∧ ‖μ‖ = 1 ∧
      ((Φ (t₀ + P)).map (algebraMap ℝ ℂ)).geomMultiplicity μ <
        ((Φ (t₀ + P)).map (algebraMap ℝ ℂ)).algMultiplicity μ) :
    ∃ x₀ : n → ℝ, x₀ ≠ 0 ∧ ∃ c > 0, ∃ t₁ ∈ 𝕋, t₀ ≤ t₁ ∧
      ∀ t ∈ 𝕋, t₁ ≤ t → c * (t - t₀) ≤ ‖Φ t *ᵥ x₀‖ := by
  obtain ⟨x₀, hx₀_ne, ⟨c₀, hc₀, K, hk_bd⟩, _⟩ :=
    (Φ (t₀ + P)).exists_linear_growth_of_lt_algMultiplicity_unit hdef
  let Φ_can : ℝ → Matrix n n ℝ := fun s ↦ ((Φ s).det)⁻¹ • (Φ s).adjugate
  have hdet_ne : ∀ s ∈ 𝕋.Icc t₀ (t₀ + P), (Φ s).det ≠ 0 := fun s hs ↦ isUnit_iff_ne_zero.mp
    ((Φ s).isUnit_iff_isUnit_det.mp
      (hΦ.isUnit hA hreg ht₀ s (mem_Icc.mp hs).2.2 (mem_Icc.mp hs).1))
  have hcont_can : ContinuousOn Φ_can (𝕋.Icc t₀ (t₀ + P)) :=
    ((continuous_id.matrix_det.comp_continuousOn
      (hΦ.1.mono (𝕋.Icc_subset_carrier t₀ (t₀ + P)))).inv₀ hdet_ne).smul
      (continuous_id.matrix_adjugate.comp_continuousOn
        (hΦ.1.mono (𝕋.Icc_subset_carrier t₀ (t₀ + P))))
  have hne_icc : (𝕋.Icc t₀ (t₀ + P)).Nonempty :=
    ⟨t₀, mem_Icc.mpr ⟨le_rfl, by linarith [hP.pos], ht₀⟩⟩
  obtain ⟨s₀, _, hs₀_max⟩ := (𝕋.isCompact_Icc t₀ (t₀ + P)).exists_isMaxOn hne_icc
    (continuous_norm.comp_continuousOn hcont_can)
  have hP_pos : 0 < P := hP.pos
  set M_inv : ℝ := ‖Φ_can s₀‖ + 1
  have hM_pos : 0 < M_inv := by positivity
  set N : ℕ := max K 1
  set t₁ : ℝ := t₀ + (N : ℝ) * P
  have ht₁_mem : t₁ ∈ 𝕋 := hP.add_nat_mul_mem ht₀ N
  have ht₀_t₁ : t₀ ≤ t₁ := by
    linarith [mul_nonneg (Nat.cast_nonneg N) (le_of_lt hP_pos)]
  refine ⟨x₀, hx₀_ne, c₀ / (2 * P * M_inv), div_pos hc₀ (by positivity), t₁, ht₁_mem, ht₀_t₁, ?_⟩
  intro t ht ht₁t
  obtain ⟨k, s, hs_icc, ht_eq, _, hlt_k1P⟩ := period_decomp hP ht₀ ht (ht₀_t₁.trans ht₁t)
  have hk_gt_N : (N : ℝ) < (k : ℝ) + 1 := by
    have h1 : (N : ℝ) * P < ((k : ℝ) + 1) * P := by linarith
    exact lt_of_mul_lt_mul_right h1 (le_of_lt hP_pos)
  have hNk : N ≤ k := by
    have h1 : N < k + 1 := by exact_mod_cast hk_gt_N
    omega
  have hKk : K ≤ k := (le_max_left K 1).trans hNk
  have h1k : 1 ≤ k := (le_max_right K 1).trans hNk
  have hsub_le : t - t₀ ≤ 2 * P * (k : ℝ) := by
    have h1 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1k
      linarith
    have hP0 : 0 ≤ P := le_of_lt hP_pos
    nlinarith
  have hs_inv : Φ_can s * Φ s = 1 := by
    dsimp [Φ_can]
    rw [smul_mul_assoc, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ (hdet_ne s hs_icc),
      one_smul]
  have hy_eq : Φ t *ᵥ x₀ = Φ s *ᵥ ((Φ (t₀ + P)) ^ k *ᵥ x₀) := by
    rw [ht_eq, hΦ.add_nsmul_period hA hreg hP hA_per ht₀ k s (mem_Icc.mp hs_icc).2.2
      (mem_Icc.mp hs_icc).1, Matrix.mulVec_mulVec]
  have hnorm_y : ‖(Φ (t₀ + P)) ^ k *ᵥ x₀‖ ≤ M_inv * ‖Φ t *ᵥ x₀‖ := by
    have hrec : (Φ (t₀ + P)) ^ k *ᵥ x₀ = Φ_can s *ᵥ (Φ t *ᵥ x₀) := by
      rw [hy_eq, Matrix.mulVec_mulVec, hs_inv, Matrix.one_mulVec]
    have hbd_can : ‖Φ_can s‖ ≤ M_inv :=
      le_trans (hs₀_max hs_icc) (le_add_of_nonneg_right zero_le_one)
    calc ‖(Φ (t₀ + P)) ^ k *ᵥ x₀‖ = ‖Φ_can s *ᵥ (Φ t *ᵥ x₀)‖ := by rw [hrec]
      _ ≤ ‖Φ_can s‖ * ‖Φ t *ᵥ x₀‖ := Matrix.linfty_opNorm_mulVec _ _
      _ ≤ M_inv * ‖Φ t *ᵥ x₀‖ := mul_le_mul_of_nonneg_right hbd_can (norm_nonneg _)
  have hck : c₀ * (k : ℝ) ≤ M_inv * ‖Φ t *ᵥ x₀‖ := (hk_bd k hKk).trans hnorm_y
  have hdiv : c₀ / (2 * P * M_inv) * (t - t₀) ≤ c₀ * (k : ℝ) / M_inv := by
    have hle1 : c₀ / (2 * P * M_inv) * (t - t₀) ≤ c₀ / (2 * P * M_inv) * (2 * P * (k : ℝ)) :=
      mul_le_mul_of_nonneg_left hsub_le (div_nonneg hc₀.le (by positivity))
    have heq1 : c₀ / (2 * P * M_inv) * (2 * P * (k : ℝ)) = c₀ * (k : ℝ) / M_inv := by
      have hP_ne : P ≠ 0 := hP.pos.ne'
      have hM_ne : M_inv ≠ 0 := hM_pos.ne'
      field_simp
    exact hle1.trans_eq heq1
  exact hdiv.trans ((div_le_iff₀ hM_pos).mpr (by linarith))

/-- **Floquet instability from a defective unit-modulus multiplier.** If `Φ (t₀ + P)` admits a
Floquet multiplier `μ` with `‖μ‖ = 1` and `geomMultiplicity μ < algMultiplicity μ` for
`(Φ (t₀ + P)).map (algebraMap ℝ ℂ)`, then the linear system is unstable from `t₀`. -/
theorem IsFundMatrixFrom.isUnstableFrom_of_defective_unit
    {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {P t₀ : ℝ} {Φ : ℝ → Matrix n n ℝ}
    (hP : 𝕋.IsPeriodic P) (hA_per : ∀ t ∈ 𝕋, A (t + P) = A t)
    (hA : 𝕋.IsRdContinuous A) (hreg : 𝕋.IsMatrixRegressive A)
    (ht₀ : t₀ ∈ 𝕋) (hΦ : 𝕋.IsFundMatrixFrom A t₀ Φ)
    (hdef : ∃ μ : ℂ, (Φ (t₀ + P)).IsFloquetMultiplier μ ∧ ‖μ‖ = 1 ∧
      ((Φ (t₀ + P)).map (algebraMap ℝ ℂ)).geomMultiplicity μ <
        ((Φ (t₀ + P)).map (algebraMap ℝ ℂ)).algMultiplicity μ) :
    𝕋.IsUnstableFrom A t₀ := by
  obtain ⟨v, hv_ne, _, hunbdd⟩ :=
    (Φ (t₀ + P)).exists_linear_growth_of_lt_algMultiplicity_unit hdef
  exact isUnstableFrom_of_unbounded_orbit hP hA_per hA hreg ht₀ hΦ hv_ne hunbdd

/-- **Floquet instability from a super-unit Floquet multiplier.** If `Φ (t₀ + P)` admits a
Floquet multiplier `μ` with `1 < ‖μ‖`, then the linear system is unstable from `t₀`. -/
theorem IsFundMatrixFrom.isUnstableFrom_of_one_lt_norm_multiplier
    {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {P t₀ : ℝ} {Φ : ℝ → Matrix n n ℝ}
    (hP : 𝕋.IsPeriodic P) (hA_per : ∀ t ∈ 𝕋, A (t + P) = A t)
    (hA : 𝕋.IsRdContinuous A) (hreg : 𝕋.IsMatrixRegressive A)
    (ht₀ : t₀ ∈ 𝕋) (hΦ : 𝕋.IsFundMatrixFrom A t₀ Φ)
    (hexp : ∃ μ : ℂ, (Φ (t₀ + P)).IsFloquetMultiplier μ ∧ 1 < ‖μ‖) :
    𝕋.IsUnstableFrom A t₀ := by
  obtain ⟨v, hv_ne, _, hunbdd⟩ := (Φ (t₀ + P)).exists_unbounded_of_one_lt_norm_multiplier hexp
  exact isUnstableFrom_of_unbounded_orbit hP hA_per hA hreg ht₀ hΦ hv_ne hunbdd

/-- **Floquet stability trichotomy on periodic time scales.** Any `P`-periodic,
$\mathrm{rd}$-continuous, regressive linear dynamic system `x^Δ(t) = A(t) *ᵥ x(t)` with normalized
fundamental matrix `Φ` from `t₀ ∈ 𝕋` is either exponentially stable from `t₀`, or admits a
unimodular Floquet multiplier of `Φ (t₀ + P)` while being Lyapunov stable from `t₀`, or is
unstable from `t₀`. -/
theorem IsFundMatrixFrom.floquet_stability_trichotomy
    {n : Type*} [Fintype n] [DecidableEq n]
    {𝕋 : TimeScale} {A : ℝ → Matrix n n ℝ} {P t₀ : ℝ} {Φ : ℝ → Matrix n n ℝ}
    (hA : 𝕋.IsRdContinuous A) (hreg : 𝕋.IsMatrixRegressive A)
    (hP : 𝕋.IsPeriodic P) (hA_per : ∀ t ∈ 𝕋, A (t + P) = A t)
    (ht₀ : t₀ ∈ 𝕋) (hΦ : 𝕋.IsFundMatrixFrom A t₀ Φ) :
    𝕋.IsExpStableFrom A t₀ ∨
      ((∃ μ : ℂ, (Φ (t₀ + P)).IsFloquetMultiplier μ ∧ ‖μ‖ = 1) ∧ 𝕋.IsStableFrom A t₀) ∨
      𝕋.IsUnstableFrom A t₀ := by
  by_cases hexp : ∃ μ : ℂ, (Φ (t₀ + P)).IsFloquetMultiplier μ ∧ 1 < ‖μ‖
  · exact Or.inr (Or.inr (hΦ.isUnstableFrom_of_one_lt_norm_multiplier hP hA_per hA hreg ht₀ hexp))
  have hdisk : ∀ μ : ℂ, (Φ (t₀ + P)).IsFloquetMultiplier μ → ‖μ‖ ≤ 1 := fun μ hμ ↦
    not_lt.mp fun hgt ↦ hexp ⟨μ, hμ, hgt⟩
  by_cases hunit : ∃ μ : ℂ, (Φ (t₀ + P)).IsFloquetMultiplier μ ∧ ‖μ‖ = 1
  · by_cases hdef : ∃ μ : ℂ, (Φ (t₀ + P)).IsFloquetMultiplier μ ∧ ‖μ‖ = 1 ∧
        ((Φ (t₀ + P)).map (algebraMap ℝ ℂ)).geomMultiplicity μ <
          ((Φ (t₀ + P)).map (algebraMap ℝ ℂ)).algMultiplicity μ
    · exact Or.inr (Or.inr (hΦ.isUnstableFrom_of_defective_unit hP hA_per hA hreg ht₀ hdef))
    · refine Or.inr (Or.inl ⟨hunit,
        hΦ.isStableFrom_of_semisimple_unit hA hreg hP hA_per ht₀ hdisk ?_⟩)
      intro μ hμ hnorm
      exact le_antisymm
        (((Φ (t₀ + P)).map (algebraMap ℝ ℂ)).geomMultiplicity_le_algMultiplicity μ)
        (not_lt.mp fun hlt ↦ hdef ⟨μ, hμ, hnorm, hlt⟩)
  · exact Or.inl (hΦ.isExpStableFrom_of_multiplier_norm_lt_one hA hreg hP hA_per ht₀ fun μ hμ ↦
      lt_of_le_of_ne (hdisk μ hμ) fun heq ↦ hunit ⟨μ, hμ, heq⟩)

end FloquetStability

end TimeScale
