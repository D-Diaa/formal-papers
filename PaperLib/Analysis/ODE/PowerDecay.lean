/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bernoulli–Power Decay and Complex Resonant Normal-Form ODEs

Real Bernoulli–power decay ODE `u'(t) = -Γ * (u t) ^ (N + 1)` (`1 ≤ N`, `Γ > 0`, `u > 0` on
`[t₀, ∞)`) and complex resonant normal-form ODE
`Z'(t) = ∑ l ∈ Finset.Icc 1 N, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l`
with `∀ l ∈ Finset.Ico 1 N, (c l).re = 0` and `(c N).re < 0`:
explicit solutions, comparison inequalities, uniqueness, forward nonvanishing, amplitude
asymptotics, polar phase decomposition, real oscillatory cosine form, logarithmic (`N = 1`) and
power-law (`N ≥ 2`) phase asymptotics, and positive/sharpness witnesses.

## Main declarations

* `ODE.bernoulliPowerDecaySol`, `_def`, `_apply`, `_self`, `_pos`,
  `ODE.hasDerivAt_bernoulliPowerDecaySol`, `ODE.continuousOn_bernoulliPowerDecaySol`,
  `ODE.le_bernoulliPowerDecaySol_of_hasDerivAt_le`,
  `ODE.bernoulliPowerDecaySol_le_of_hasDerivAt_ge`, `ODE.eq_bernoulliPowerDecaySol_of_hasDerivAt`,
  `ODE.tendsto_rpow_mul_bernoulliPowerDecaySol`,
  `ODE.tendsto_rpow_mul_of_hasDerivAt_bernoulliPowerDecay`,
  `ODE.tendsto_rpow_mul_sqrt_bernoulliPowerDecaySol`,
  `ODE.tendsto_rpow_mul_sqrt_of_hasDerivAt_bernoulliPowerDecay`,
  `ODE.tendsto_mul_bernoulliPowerDecaySol_one`,
  `ODE.tendsto_mul_of_hasDerivAt_bernoulliPowerDecay_one`,
  `ODE.tendsto_sqrt_mul_sqrt_bernoulliPowerDecaySol_one`,
  `ODE.tendsto_sqrt_mul_sqrt_of_hasDerivAt_bernoulliPowerDecay_one`,
  `ODE.integral_bernoulliPowerDecaySol_pow_eq_log`, `ODE.integral_bernoulliPowerDecaySol_pow_of_lt`.
* `ODE.complex_pow_succ_mul_conj_pow`, `ODE.hasDerivAt_normSq_of_hasDerivAt_resonant`,
  `ODE.hasDerivAt_normSq_resonant_eq`, `ODE.ne_zero_of_hasDerivAt_resonant`,
  `ODE.normSq_eq_bernoulliPowerDecaySol_of_hasDerivAt_resonant`,
  `ODE.norm_eq_sqrt_bernoulliPowerDecaySol_of_hasDerivAt_resonant`,
  `ODE.tendsto_rpow_mul_norm_of_hasDerivAt_resonant`,
  `ODE.tendsto_sqrt_mul_norm_of_hasDerivAt_resonant_one`, `ODE.resonantPhase`, `_def`, `_apply`,
  `_self`, `ODE.hasDerivAt_resonantPhase`, `ODE.eq_norm_mul_exp_resonantPhase`,
  `ODE.exists_eq_norm_mul_exp_resonantPhase`, `ODE.oscillatory_re_eq_norm_mul_cos_resonantPhase`,
  `ODE.tendsto_resonantPhase_div_log_one`, `ODE.isBigO_resonantPhase_log_one`,
  `ODE.tendsto_resonantPhase_div_rpow`, `ODE.isBigO_resonantPhase_rpow`.
* `ODE.exists_resonant_witness_one`, `ODE.exists_resonant_witness_two`,
  `ODE.exists_resonant_no_decay_of_re_eq_zero`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace ODE

/-! ### Real Bernoulli–power decay ODE -/

section BernoulliPowerDecay

/-- Closed-form solution of `u'(t) = -Γ * (u t) ^ (N + 1)` with `u(t₀) = u₀`. -/
def bernoulliPowerDecaySol (N : ℕ) (Γ u₀ t₀ t : ℝ) : ℝ :=
  (u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (t - t₀)) ^ (-(1 / (N : ℝ)))

theorem bernoulliPowerDecaySol_def (N : ℕ) (Γ u₀ t₀ : ℝ) :
    bernoulliPowerDecaySol N Γ u₀ t₀ =
      fun t ↦ (u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (t - t₀)) ^ (-(1 / (N : ℝ))) := rfl

@[simp, grind =]
theorem bernoulliPowerDecaySol_apply (N : ℕ) (Γ u₀ t₀ t : ℝ) :
    bernoulliPowerDecaySol N Γ u₀ t₀ t =
      (u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (t - t₀)) ^ (-(1 / (N : ℝ))) := rfl

private lemma bernoulliBase_pos {N : ℕ} {Γ u₀ t₀ t : ℝ} (hΓ : 0 ≤ Γ) (hu₀ : 0 < u₀)
    (ht : t₀ ≤ t) : 0 < u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (t - t₀) :=
  add_pos_of_pos_of_nonneg (rpow_pos_of_pos hu₀ _)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hΓ) (sub_nonneg.mpr ht))

private lemma hasDerivAt_bernoulliBase (N : ℕ) (Γ u₀ t₀ t : ℝ) :
    HasDerivAt (fun s ↦ u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (s - t₀)) ((N : ℝ) * Γ) t := by
  simpa only [id_eq, mul_one] using
    (((hasDerivAt_id t).sub_const t₀).const_mul ((N : ℝ) * Γ)).const_add (u₀ ^ (-(N : ℝ)))

/-- Evaluation of `ODE.bernoulliPowerDecaySol` at the initial time `t₀`. -/
lemma bernoulliPowerDecaySol_self {N : ℕ} {Γ u₀ t₀ : ℝ} (hN : 1 ≤ N) (hu₀ : 0 < u₀) :
    bernoulliPowerDecaySol N Γ u₀ t₀ t₀ = u₀ := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [bernoulliPowerDecaySol_apply, sub_self, mul_zero, add_zero]
  rw [← rpow_mul hu₀.le, show -(N : ℝ) * -(1 / (N : ℝ)) = 1 by field_simp [hN0], rpow_one]

/-- Strict positivity of `ODE.bernoulliPowerDecaySol` on `[t₀, ∞)` for `0 ≤ Γ` and `0 < u₀`. -/
lemma bernoulliPowerDecaySol_pos {N : ℕ} {Γ u₀ t₀ t : ℝ} (hΓ : 0 ≤ Γ) (hu₀ : 0 < u₀)
    (ht : t₀ ≤ t) : 0 < bernoulliPowerDecaySol N Γ u₀ t₀ t :=
  rpow_pos_of_pos (bernoulliBase_pos hΓ hu₀ ht) _

/-- Exact pointwise derivative of `ODE.bernoulliPowerDecaySol` on `[t₀, ∞)`. -/
theorem hasDerivAt_bernoulliPowerDecaySol {N : ℕ} {Γ u₀ t₀ t : ℝ} (hN : 1 ≤ N)
    (hΓ : 0 ≤ Γ) (hu₀ : 0 < u₀) (ht : t₀ ≤ t) :
    HasDerivAt (bernoulliPowerDecaySol N Γ u₀ t₀)
      (-Γ * (bernoulliPowerDecaySol N Γ u₀ t₀ t) ^ (N + 1)) t := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbase := bernoulliBase_pos (N := N) hΓ hu₀ ht
  rw [bernoulliPowerDecaySol_def]
  convert (hasDerivAt_bernoulliBase N Γ u₀ t₀ t).rpow_const (p := -(1 / (N : ℝ)))
    (Or.inl hbase.ne') using 1
  rw [← rpow_natCast, ← rpow_mul hbase.le,
    show -(1 / (N : ℝ)) * ((N + 1 : ℕ) : ℝ) = -(1 / (N : ℝ)) - 1 by push_cast; field_simp; ring]
  field_simp [hN0]

/-- Continuity of `ODE.bernoulliPowerDecaySol` on `[t₀, ∞)`. -/
theorem continuousOn_bernoulliPowerDecaySol {N : ℕ} {Γ u₀ t₀ : ℝ} (hN : 1 ≤ N)
    (hΓ : 0 ≤ Γ) (hu₀ : 0 < u₀) : ContinuousOn (bernoulliPowerDecaySol N Γ u₀ t₀) (Ici t₀) :=
  fun _ ht ↦ (hasDerivAt_bernoulliPowerDecaySol hN hΓ hu₀ ht).continuousAt.continuousWithinAt

private lemma bernoulli_cmp_on_Icc {N : ℕ} {Γ u₀ t₀ t : ℝ} {u u' : ℝ → ℝ}
    (hN : 1 ≤ N) (hΓ : 0 ≤ Γ) (hu₀ : 0 < u₀) (ht : t₀ ≤ t)
    (hpos : ∀ s ∈ Icc t₀ t, 0 < u s) (hderiv : ∀ s ∈ Icc t₀ t, HasDerivAt u (u' s) s) :
    ((∀ s ∈ Icc t₀ t, u' s ≤ -Γ * (u s) ^ (N + 1)) → u t₀ ≤ u₀ →
      u t ≤ bernoulliPowerDecaySol N Γ u₀ t₀ t) ∧
    ((∀ s ∈ Icc t₀ t, -Γ * (u s) ^ (N + 1) ≤ u' s) → u₀ ≤ u t₀ →
      bernoulliPowerDecaySol N Γ u₀ t₀ t ≤ u t) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hiff : ∀ {a b : ℝ}, 0 < a → 0 < b → (b ^ (-(N : ℝ)) ≤ a ^ (-(N : ℝ)) ↔ a ≤ b) :=
    fun ha hb ↦ by rw [rpow_neg hb.le, rpow_neg ha.le, rpow_natCast, rpow_natCast,
      inv_le_inv₀ (pow_pos hb N) (pow_pos ha N), pow_le_pow_iff_left₀ ha.le hb.le (by omega)]
  let F : ℝ → ℝ := fun s ↦ (u s) ^ (-(N : ℝ)) - (u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (s - t₀))
  have hFd : ∀ s ∈ Icc t₀ t, HasDerivAt F
      (-(N : ℝ) * ((u s) ^ (N + 1))⁻¹ * u' s - (N : ℝ) * Γ) s := fun s hs ↦
    (by convert (hderiv s hs).rpow_const (p := -(N : ℝ)) (Or.inl (hpos s hs).ne') using 1
        rw [show -(N : ℝ) - 1 = -((N + 1 : ℕ) : ℝ) by push_cast; ring,
          rpow_neg (hpos s hs).le, rpow_natCast]; ring :
      HasDerivAt (fun x ↦ (u x) ^ (-(N : ℝ))) _ s).sub (hasDerivAt_bernoulliBase N Γ u₀ t₀ s)
  have hsol_pow : (bernoulliPowerDecaySol N Γ u₀ t₀ t) ^ (-(N : ℝ)) =
      u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (t - t₀) := by
    rw [bernoulliPowerDecaySol_apply, ← rpow_mul (bernoulliBase_pos hΓ hu₀ ht).le,
      show -(1 / (N : ℝ)) * -(N : ℝ) = 1 by field_simp [hN0], rpow_one]
  have hneg : ∀ s ∈ Icc t₀ t, -(N : ℝ) * ((u s) ^ (N + 1))⁻¹ ≤ 0 := fun s hs ↦
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg N))
      (inv_nonneg.mpr (pow_pos (hpos s hs) _).le)
  have hsimp : ∀ s ∈ Icc t₀ t,
      -(N : ℝ) * ((u s) ^ (N + 1))⁻¹ * (-Γ * (u s) ^ (N + 1)) = (N : ℝ) * Γ := fun s hs ↦ by
    field_simp [(pow_pos (hpos s hs) _).ne']
  have hc : ContinuousOn F (Icc t₀ t) := fun s hs ↦ (hFd s hs).continuousAt.continuousWithinAt
  have hd : ∀ s ∈ interior (Icc t₀ t), HasDerivWithinAt F _ (interior (Icc t₀ t)) s :=
    fun s hs ↦ (hFd s (interior_subset hs)).hasDerivWithinAt
  refine ⟨fun hineq hinit ↦ ?_, fun hineq hinit ↦ ?_⟩
  · have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t) hc hd fun s hs ↦ by
      have hs' := interior_subset hs
      linarith [mul_le_mul_of_nonpos_left (hineq s hs') (hneg s hs'), hsimp s hs']
    rw [← hiff (hpos t ⟨ht, le_rfl⟩) (bernoulliPowerDecaySol_pos hΓ hu₀ ht), hsol_pow]
    exact sub_nonneg.mp ((show 0 ≤ F t₀ by
      simpa only [F, sub_self, mul_zero, add_zero, sub_nonneg] using
        (hiff (hpos t₀ ⟨le_rfl, ht⟩) hu₀).mpr hinit).trans (hm ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht))
  · have ha := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t) hc hd fun s hs ↦ by
      have hs' := interior_subset hs
      linarith [mul_le_mul_of_nonpos_left (hineq s hs') (hneg s hs'), hsimp s hs']
    rw [← hiff (bernoulliPowerDecaySol_pos hΓ hu₀ ht) (hpos t ⟨ht, le_rfl⟩), hsol_pow]
    exact sub_nonpos.mp ((ha ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht).trans (show F t₀ ≤ 0 by
      simpa only [F, sub_self, mul_zero, add_zero, sub_nonpos] using
        (hiff hu₀ (hpos t₀ ⟨le_rfl, ht⟩)).mpr hinit))

/-- **Upper comparison**: `u' ≤ -Γ * u ^ (N + 1)` and `u t₀ ≤ u₀` imply `u ≤ sol` on `[t₀, ∞)`. -/
theorem le_bernoulliPowerDecaySol_of_hasDerivAt_le {N : ℕ} {Γ u₀ t₀ : ℝ} {u u' : ℝ → ℝ}
    (hN : 1 ≤ N) (hΓ : 0 ≤ Γ) (hu₀ : 0 < u₀) (hpos : ∀ t ∈ Ici t₀, 0 < u t)
    (hderiv : ∀ t ∈ Ici t₀, HasDerivAt u (u' t) t)
    (hineq : ∀ t ∈ Ici t₀, u' t ≤ -Γ * (u t) ^ (N + 1)) (hinit : u t₀ ≤ u₀) :
    ∀ t ∈ Ici t₀, u t ≤ bernoulliPowerDecaySol N Γ u₀ t₀ t :=
  fun _ ht ↦ (bernoulli_cmp_on_Icc hN hΓ hu₀ ht (fun s hs ↦ hpos s hs.1)
    (fun s hs ↦ hderiv s hs.1)).1 (fun s hs ↦ hineq s hs.1) hinit

/-- **Lower comparison**: `-Γ * u ^ (N + 1) ≤ u'` and `u₀ ≤ u t₀` imply `sol ≤ u` on `[t₀, ∞)`. -/
theorem bernoulliPowerDecaySol_le_of_hasDerivAt_ge {N : ℕ} {Γ u₀ t₀ : ℝ} {u u' : ℝ → ℝ}
    (hN : 1 ≤ N) (hΓ : 0 ≤ Γ) (hu₀ : 0 < u₀) (hpos : ∀ t ∈ Ici t₀, 0 < u t)
    (hderiv : ∀ t ∈ Ici t₀, HasDerivAt u (u' t) t)
    (hineq : ∀ t ∈ Ici t₀, -Γ * (u t) ^ (N + 1) ≤ u' t) (hinit : u₀ ≤ u t₀) :
    ∀ t ∈ Ici t₀, bernoulliPowerDecaySol N Γ u₀ t₀ t ≤ u t :=
  fun _ ht ↦ (bernoulli_cmp_on_Icc hN hΓ hu₀ ht (fun s hs ↦ hpos s hs.1)
    (fun s hs ↦ hderiv s hs.1)).2 (fun s hs ↦ hineq s hs.1) hinit

/-- **Uniqueness** of positive solutions to `u'(t) = -Γ * (u t) ^ (N + 1)` on `[t₀, ∞)`. -/
theorem eq_bernoulliPowerDecaySol_of_hasDerivAt {N : ℕ} {Γ u₀ t₀ : ℝ} {u : ℝ → ℝ}
    (hN : 1 ≤ N) (hΓ : 0 ≤ Γ) (hu₀ : 0 < u₀) (hpos : ∀ t ∈ Ici t₀, 0 < u t)
    (hderiv : ∀ t ∈ Ici t₀, HasDerivAt u (-Γ * (u t) ^ (N + 1)) t) (hinit : u t₀ = u₀) :
    ∀ t ∈ Ici t₀, u t = bernoulliPowerDecaySol N Γ u₀ t₀ t := fun t ht ↦ le_antisymm
  (le_bernoulliPowerDecaySol_of_hasDerivAt_le hN hΓ hu₀ hpos hderiv
    (fun _ _ ↦ le_rfl) hinit.le t ht)
  (bernoulliPowerDecaySol_le_of_hasDerivAt_ge hN hΓ hu₀ hpos hderiv
    (fun _ _ ↦ le_rfl) hinit.ge t ht)

private lemma tendsto_bernoulliBase_div_id {N : ℕ} {Γ u₀ t₀ : ℝ} :
    Tendsto (fun t ↦ (u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (t - t₀)) / t) atTop (𝓝 ((N : ℝ) * Γ)) := by
  have hlim := ((tendsto_const_nhds (x := u₀ ^ (-(N : ℝ))) |>.div_atTop tendsto_id).add
    (tendsto_const_nhds (x := (N : ℝ) * Γ))).sub
    (tendsto_const_nhds (x := (N : ℝ) * Γ * t₀) |>.div_atTop tendsto_id)
  rw [zero_add, sub_zero] at hlim
  exact hlim.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
    dsimp only [id_eq]; field_simp [ht.ne']; ring

/-- Exact asymptotic equivalence `((N * Γ * t) ^ (1 / N)) * bernoulliPowerDecaySol N Γ u₀ t₀ t → 1`.
-/
theorem tendsto_rpow_mul_bernoulliPowerDecaySol {N : ℕ} {Γ u₀ t₀ : ℝ} (hN : 1 ≤ N)
    (hΓ : 0 < Γ) (hu₀ : 0 < u₀) :
    Tendsto (fun t ↦ ((N : ℝ) * Γ * t) ^ (1 / (N : ℝ)) * bernoulliPowerDecaySol N Γ u₀ t₀ t)
      atTop (𝓝 1) := by
  have hNΓ : 0 < (N : ℝ) * Γ := mul_pos (Nat.cast_pos.mpr (by omega)) hΓ
  have hdiv : Tendsto (fun t ↦ (u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (t - t₀)) / ((N : ℝ) * Γ * t))
      atTop (𝓝 1) := by
    have h := (tendsto_bernoulliBase_div_id (N := N) (Γ := Γ) (u₀ := u₀) (t₀ := t₀)).div_const
      ((N : ℝ) * Γ)
    rw [div_self hNΓ.ne'] at h
    exact h.congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by
      dsimp only; field_simp [hNΓ.ne', ht.ne']
  have hpow := (continuousAt_id.rpow_const (p := -(1 / (N : ℝ))) (Or.inl one_ne_zero)).tendsto.comp
    hdiv
  rw [show id (1 : ℝ) ^ (-(1 / (N : ℝ))) = 1 by simp only [id_eq, one_rpow]] at hpow
  exact hpow.congr' <| (eventually_gt_atTop (max t₀ 0)).mono fun t ht ↦ by
    have hb := bernoulliBase_pos (N := N) hΓ.le hu₀ ((le_max_left t₀ 0).trans ht.le)
    have hd : 0 < (N : ℝ) * Γ * t := mul_pos hNΓ ((le_max_right t₀ 0).trans_lt ht)
    dsimp only [Function.comp_def, id_eq]
    rw [bernoulliPowerDecaySol_apply, div_rpow hb.le hd.le, rpow_neg hd.le, div_inv_eq_mul,
      mul_comm]

/-- Exact asymptotic equivalence `((N * Γ * t) ^ (1 / N)) * u t → 1` for positive solutions. -/
theorem tendsto_rpow_mul_of_hasDerivAt_bernoulliPowerDecay {N : ℕ} {Γ u₀ t₀ : ℝ} {u : ℝ → ℝ}
    (hN : 1 ≤ N) (hΓ : 0 < Γ) (hu₀ : 0 < u₀) (hpos : ∀ t ∈ Ici t₀, 0 < u t)
    (hderiv : ∀ t ∈ Ici t₀, HasDerivAt u (-Γ * (u t) ^ (N + 1)) t) (hinit : u t₀ = u₀) :
    Tendsto (fun t ↦ ((N : ℝ) * Γ * t) ^ (1 / (N : ℝ)) * u t) atTop (𝓝 1) :=
  (tendsto_rpow_mul_bernoulliPowerDecaySol (t₀ := t₀) hN hΓ hu₀).congr' <|
    (eventually_ge_atTop t₀).mono fun t ht ↦ by
      dsimp only; rw [eq_bernoulliPowerDecaySol_of_hasDerivAt hN hΓ.le hu₀ hpos hderiv hinit t ht]

/-- Exact square-root amplitude asymptotics for `ODE.bernoulliPowerDecaySol` as `t → +∞`. -/
theorem tendsto_rpow_mul_sqrt_bernoulliPowerDecaySol {N : ℕ} {Γ u₀ t₀ : ℝ} (hN : 1 ≤ N)
    (hΓ : 0 < Γ) (hu₀ : 0 < u₀) :
    Tendsto (fun t ↦ ((N : ℝ) * Γ) ^ (1 / (2 * (N : ℝ))) * t ^ (1 / (2 * (N : ℝ))) *
        Real.sqrt (bernoulliPowerDecaySol N Γ u₀ t₀ t)) atTop (𝓝 1) := by
  have hNΓ : 0 < (N : ℝ) * Γ := mul_pos (Nat.cast_pos.mpr (by omega)) hΓ
  have hsq : Tendsto (fun t ↦ Real.sqrt (((N : ℝ) * Γ * t) ^ (1 / (N : ℝ)) *
      bernoulliPowerDecaySol N Γ u₀ t₀ t)) atTop (𝓝 (Real.sqrt 1)) :=
    (continuous_sqrt.continuousAt.tendsto).comp
      (tendsto_rpow_mul_bernoulliPowerDecaySol (t₀ := t₀) hN hΓ hu₀)
  rw [sqrt_one] at hsq
  exact hsq.congr' <| (eventually_gt_atTop (max t₀ 0)).mono fun t ht ↦ by
    have htpos : 0 < t := (le_max_right t₀ 0).trans_lt ht
    have hd : 0 ≤ (N : ℝ) * Γ * t := (mul_pos hNΓ htpos).le
    dsimp only; rw [sqrt_mul (rpow_nonneg hd _), sqrt_eq_rpow, ← rpow_mul hd,
      show 1 / (N : ℝ) * (1 / 2) = 1 / (2 * (N : ℝ)) by ring, mul_rpow hNΓ.le htpos.le]

/-- Exact square-root amplitude asymptotics for positive solutions of `u' = -Γ * u ^ (N + 1)`. -/
theorem tendsto_rpow_mul_sqrt_of_hasDerivAt_bernoulliPowerDecay {N : ℕ} {Γ u₀ t₀ : ℝ} {u : ℝ → ℝ}
    (hN : 1 ≤ N) (hΓ : 0 < Γ) (hu₀ : 0 < u₀) (hpos : ∀ t ∈ Ici t₀, 0 < u t)
    (hderiv : ∀ t ∈ Ici t₀, HasDerivAt u (-Γ * (u t) ^ (N + 1)) t) (hinit : u t₀ = u₀) :
    Tendsto (fun t ↦ ((N : ℝ) * Γ) ^ (1 / (2 * (N : ℝ))) * t ^ (1 / (2 * (N : ℝ))) *
        Real.sqrt (u t)) atTop (𝓝 1) :=
  (tendsto_rpow_mul_sqrt_bernoulliPowerDecaySol (t₀ := t₀) hN hΓ hu₀).congr' <|
    (eventually_ge_atTop t₀).mono fun t ht ↦ by
      dsimp only; rw [eq_bernoulliPowerDecaySol_of_hasDerivAt hN hΓ.le hu₀ hpos hderiv hinit t ht]

/-- Specialization of `ODE.tendsto_rpow_mul_bernoulliPowerDecaySol` to `N = 1`. -/
theorem tendsto_mul_bernoulliPowerDecaySol_one {Γ u₀ t₀ : ℝ} (hΓ : 0 < Γ) (hu₀ : 0 < u₀) :
    Tendsto (fun t ↦ Γ * t * bernoulliPowerDecaySol 1 Γ u₀ t₀ t) atTop (𝓝 1) := by
  simpa only [Nat.cast_one, one_mul, div_one, rpow_one] using
    tendsto_rpow_mul_bernoulliPowerDecaySol (N := 1) (t₀ := t₀) le_rfl hΓ hu₀

/-- Specialization of `ODE.tendsto_rpow_mul_of_hasDerivAt_bernoulliPowerDecay` to `N = 1`. -/
theorem tendsto_mul_of_hasDerivAt_bernoulliPowerDecay_one {Γ u₀ t₀ : ℝ} {u : ℝ → ℝ}
    (hΓ : 0 < Γ) (hu₀ : 0 < u₀) (hpos : ∀ t ∈ Ici t₀, 0 < u t)
    (hderiv : ∀ t ∈ Ici t₀, HasDerivAt u (-Γ * (u t) ^ 2) t) (hinit : u t₀ = u₀) :
    Tendsto (fun t ↦ Γ * t * u t) atTop (𝓝 1) := by
  simpa only [Nat.cast_one, one_mul, div_one, rpow_one] using
    tendsto_rpow_mul_of_hasDerivAt_bernoulliPowerDecay (N := 1) le_rfl hΓ hu₀ hpos hderiv hinit

/-- Specialization of `ODE.tendsto_rpow_mul_sqrt_bernoulliPowerDecaySol` to `N = 1`. -/
theorem tendsto_sqrt_mul_sqrt_bernoulliPowerDecaySol_one {Γ u₀ t₀ : ℝ} (hΓ : 0 < Γ)
    (hu₀ : 0 < u₀) :
    Tendsto (fun t ↦ Real.sqrt (Γ * t) * Real.sqrt (bernoulliPowerDecaySol 1 Γ u₀ t₀ t))
      atTop (𝓝 1) :=
  (tendsto_rpow_mul_sqrt_bernoulliPowerDecaySol (N := 1) (t₀ := t₀) le_rfl hΓ hu₀).congr' <|
    (eventually_gt_atTop (0 : ℝ)).mono fun _ _ ↦ by
      simp only [Nat.cast_one, one_mul, mul_one, ← sqrt_eq_rpow, sqrt_mul hΓ.le]

/-- Specialization of `ODE.tendsto_rpow_mul_sqrt_of_hasDerivAt_bernoulliPowerDecay` to `N = 1`. -/
theorem tendsto_sqrt_mul_sqrt_of_hasDerivAt_bernoulliPowerDecay_one {Γ u₀ t₀ : ℝ} {u : ℝ → ℝ}
    (hΓ : 0 < Γ) (hu₀ : 0 < u₀) (hpos : ∀ t ∈ Ici t₀, 0 < u t)
    (hderiv : ∀ t ∈ Ici t₀, HasDerivAt u (-Γ * (u t) ^ 2) t) (hinit : u t₀ = u₀) :
    Tendsto (fun t ↦ Real.sqrt (Γ * t) * Real.sqrt (u t)) atTop (𝓝 1) :=
  (tendsto_sqrt_mul_sqrt_bernoulliPowerDecaySol_one (t₀ := t₀) hΓ hu₀).congr' <|
    (eventually_ge_atTop t₀).mono fun t ht ↦ by
      dsimp only
      rw [eq_bernoulliPowerDecaySol_of_hasDerivAt (N := 1) le_rfl hΓ.le hu₀ hpos hderiv hinit t ht]

/-- Exact closed-form integral of `(bernoulliPowerDecaySol N Γ u₀ t₀ s) ^ N` on `[t₀, t]`. -/
theorem integral_bernoulliPowerDecaySol_pow_eq_log {N : ℕ} {Γ u₀ t₀ t : ℝ} (hN : 1 ≤ N)
    (hΓ : 0 < Γ) (hu₀ : 0 < u₀) (ht : t₀ ≤ t) :
    ∫ s in t₀..t, (bernoulliPowerDecaySol N Γ u₀ t₀ s) ^ N = (1 / ((N : ℝ) * Γ)) *
      (Real.log (u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (t - t₀)) - Real.log (u₀ ^ (-(N : ℝ)))) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv : ∀ s ∈ uIcc t₀ t, HasDerivAt (fun x ↦
      (1 / ((N : ℝ) * Γ)) * Real.log (u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (x - t₀)))
      ((bernoulliPowerDecaySol N Γ u₀ t₀ s) ^ N) s := fun s hs ↦ by
    rw [uIcc_of_le ht] at hs; have hbase := bernoulliBase_pos (N := N) hΓ.le hu₀ hs.1
    convert ((hasDerivAt_bernoulliBase N Γ u₀ t₀ s).log hbase.ne').const_mul
      (1 / ((N : ℝ) * Γ)) using 1
    rw [bernoulliPowerDecaySol_apply, ← rpow_natCast, ← rpow_mul hbase.le,
      show -(1 / (N : ℝ)) * (N : ℝ) = -1 by field_simp [hN0], rpow_neg_one]
    field_simp [mul_ne_zero hN0 hΓ.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuousOn_bernoulliPowerDecaySol hN hΓ.le hu₀).pow N).mono
      (by rw [uIcc_of_le ht]; exact fun _ h ↦ h.1)).intervalIntegrable]
  simp only [sub_self, mul_zero, add_zero, mul_sub]

/-- Exact closed-form integral of `(bernoulliPowerDecaySol N Γ u₀ t₀ s) ^ l` on `[t₀, t]`
for `l < N`. -/
theorem integral_bernoulliPowerDecaySol_pow_of_lt {N l : ℕ} {Γ u₀ t₀ t : ℝ} (hl : l < N)
    (hΓ : 0 < Γ) (hu₀ : 0 < u₀) (ht : t₀ ≤ t) :
    ∫ s in t₀..t, (bernoulliPowerDecaySol N Γ u₀ t₀ s) ^ l = (1 / (((N : ℝ) - (l : ℝ)) * Γ)) *
      ((u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (t - t₀)) ^ (((N : ℝ) - (l : ℝ)) / (N : ℝ)) -
        (u₀ ^ (-(N : ℝ))) ^ (((N : ℝ) - (l : ℝ)) / (N : ℝ))) := by
  have hN : 1 ≤ N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNl : (N : ℝ) - (l : ℝ) ≠ 0 := (sub_pos.mpr (Nat.cast_lt.mpr hl)).ne'
  let p : ℝ := ((N : ℝ) - (l : ℝ)) / (N : ℝ)
  have hderiv : ∀ s ∈ uIcc t₀ t, HasDerivAt (fun x ↦
      (1 / (((N : ℝ) - (l : ℝ)) * Γ)) * (u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (x - t₀)) ^ p)
      ((bernoulliPowerDecaySol N Γ u₀ t₀ s) ^ l) s := fun s hs ↦ by
    rw [uIcc_of_le ht] at hs; have hbase := bernoulliBase_pos (N := N) hΓ.le hu₀ hs.1
    convert ((hasDerivAt_bernoulliBase N Γ u₀ t₀ s).rpow_const (p := p)
      (Or.inl hbase.ne')).const_mul (1 / (((N : ℝ) - (l : ℝ)) * Γ)) using 1
    rw [bernoulliPowerDecaySol_apply, ← rpow_natCast, ← rpow_mul hbase.le,
      show -(1 / (N : ℝ)) * (l : ℝ) = p - 1 by simp only [p]; field_simp [hN0]; ring]
    simp only [p]; field_simp [hN0, hNl, hΓ.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuousOn_bernoulliPowerDecaySol hN hΓ.le hu₀).pow l).mono
      (by rw [uIcc_of_le ht]; exact fun _ h ↦ h.1)).intervalIntegrable]
  simp only [p, sub_self, mul_zero, add_zero, mul_sub]

end BernoulliPowerDecay

/-! ### Complex resonant normal-form ODE -/

section ComplexResonant

/-- Algebraic identity `z ^ (l + 1) * conj(z) ^ l = (Complex.normSq z : ℂ) ^ l * z`. -/
lemma complex_pow_succ_mul_conj_pow (z : ℂ) (l : ℕ) :
    z ^ (l + 1) * (starRingEnd ℂ z) ^ l = ((Complex.normSq z : ℂ) ^ l) * z := by
  rw [pow_succ', mul_assoc, ← mul_pow, Complex.mul_conj, mul_comm]

/-- Pointwise derivative of `t ↦ Complex.normSq (Z t)` along a complex resonant trajectory. -/
theorem hasDerivAt_normSq_of_hasDerivAt_resonant {c : ℕ → ℂ} {N : ℕ} {Z : ℝ → ℂ} {t : ℝ}
    (hZ : HasDerivAt Z
      (∑ l ∈ Finset.Icc 1 N, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l) t) :
    HasDerivAt (fun s ↦ Complex.normSq (Z s))
      (2 * ∑ l ∈ Finset.Icc 1 N, (c l).re * (Complex.normSq (Z t)) ^ (l + 1)) t := by
  have hre : HasDerivAt (fun s ↦ (Z s).re)
      (∑ l ∈ Finset.Icc 1 N, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hZ
  have him : HasDerivAt (fun s ↦ (Z s).im)
      (∑ l ∈ Finset.Icc 1 N, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hZ
  rw [show (fun s ↦ Complex.normSq (Z s)) = fun s ↦ (Z s).re ^ 2 + (Z s).im ^ 2 by
    ext s; simp only [Complex.normSq_apply, sq]]
  convert (hre.pow 2).add (him.pow 2) using 1
  have hdot : ∀ w : ℂ, ((2 : ℕ) : ℝ) * (Z t).re ^ (2 - 1) * w.re +
      ((2 : ℕ) : ℝ) * (Z t).im ^ (2 - 1) * w.im = 2 * (starRingEnd ℂ (Z t) * w).re := fun w ↦ by
    simp only [Nat.cast_ofNat, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hdot]; congr 1; rw [Finset.mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  calc (c l).re * (Complex.normSq (Z t)) ^ (l + 1)
      = (c l * ((Complex.normSq (Z t) : ℂ) ^ (l + 1))).re := by
          rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero]
    _ = (c l * (((Complex.normSq (Z t) : ℂ) ^ l) * (Z t * starRingEnd ℂ (Z t)))).re := by
          rw [Complex.mul_conj, ← pow_succ]
    _ = (starRingEnd ℂ (Z t) * (c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l)).re := by
          rw [mul_assoc (c l), complex_pow_succ_mul_conj_pow]; congr 1; ring

/-- Exact Bernoulli–power decay norm-squared ODE when all lower resonant real parts vanish. -/
theorem hasDerivAt_normSq_resonant_eq {c : ℕ → ℂ} {N : ℕ} {Z : ℝ → ℂ} {t : ℝ}
    (hN : 1 ≤ N) (hre_zero : ∀ l ∈ Finset.Ico 1 N, (c l).re = 0)
    (hZ : HasDerivAt Z
      (∑ l ∈ Finset.Icc 1 N, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l) t) :
    HasDerivAt (fun s ↦ Complex.normSq (Z s))
      (2 * (c N).re * (Complex.normSq (Z t)) ^ (N + 1)) t := by
  convert hasDerivAt_normSq_of_hasDerivAt_resonant hZ using 1
  rw [show Finset.Icc 1 N = insert N (Finset.Ico 1 N) by
      ext l; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
    Finset.sum_insert (by simp),
    Finset.sum_eq_zero fun l hl ↦ by rw [hre_zero l hl, zero_mul], add_zero, mul_assoc]

/-- **Forward nonvanishing preservation**: `(c N).re < 0` and `Z t₀ ≠ 0` imply `Z t ≠ 0` on
`[t₀, ∞)`. -/
theorem ne_zero_of_hasDerivAt_resonant {c : ℕ → ℂ} {N : ℕ} {Z : ℝ → ℂ} {t₀ : ℝ}
    (hN : 1 ≤ N) (hre_zero : ∀ l ∈ Finset.Ico 1 N, (c l).re = 0) (hcN : (c N).re < 0)
    (hZ : ∀ t ∈ Ici t₀, HasDerivAt Z
      (∑ l ∈ Finset.Icc 1 N, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l) t)
    (hZ₀ : Z t₀ ≠ 0) : ∀ t ∈ Ici t₀, Z t ≠ 0 := by
  let g : ℝ → ℝ := fun s ↦ Complex.normSq (Z s); let Γ : ℝ := -2 * (c N).re
  have hΓ : 0 < Γ := by simp only [Γ]; linarith
  have hg₀ : 0 < g t₀ := Complex.normSq_pos.mpr hZ₀
  have hg_deriv : ∀ t ∈ Ici t₀, HasDerivAt g (-Γ * (g t) ^ (N + 1)) t := fun t ht ↦ by
    convert hasDerivAt_normSq_resonant_eq hN hre_zero (hZ t ht) using 1; simp only [Γ, g]; ring
  have hg_cont : ContinuousOn g (Ici t₀) :=
    fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
  intro t ht htZ
  let S : Set ℝ := {s ∈ Ici t₀ | g s = 0}; have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1⟩
  let t₁ : ℝ := sInf S
  have ht₁_mem : t₁ ∈ S := (hg_cont.preimage_isClosed_of_isClosed isClosed_Ici
    isClosed_singleton).csInf_mem ⟨t, ht, Complex.normSq_eq_zero.mpr htZ⟩ hS_bdd
  have ht₀_lt : t₀ < t₁ :=
    lt_of_le_of_ne ht₁_mem.1 fun h ↦ by have : g t₀ = 0 := h ▸ ht₁_mem.2; linarith
  have hpos_Ico : ∀ s ∈ Ico t₀ t₁, 0 < g s := fun s hs ↦
    lt_of_le_of_ne (Complex.normSq_nonneg _) fun h0 ↦
      (notMem_of_lt_csInf hs.2 hS_bdd) ⟨hs.1, h0.symm⟩
  have heq_Ico : ∀ s ∈ Ico t₀ t₁, g s = bernoulliPowerDecaySol N Γ (g t₀) t₀ s := fun s hs ↦ by
    have hc := bernoulli_cmp_on_Icc hN hΓ.le hg₀ hs.1
      (fun x hx ↦ hpos_Ico x ⟨hx.1, hx.2.trans_lt hs.2⟩) (fun x hx ↦ hg_deriv x hx.1)
    exact le_antisymm (hc.1 (fun _ _ ↦ le_rfl) le_rfl) (hc.2 (fun _ _ ↦ le_rfl) le_rfl)
  have hg_lim : Tendsto g (𝓝[<] t₁) (𝓝 0) :=
    ht₁_mem.2 ▸ (hg_deriv t₁ ht₁_mem.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hsol_lim := (hasDerivAt_bernoulliPowerDecaySol hN hΓ.le hg₀ ht₁_mem.1).continuousAt.tendsto
    |>.mono_left (nhdsWithin_le_nhds (s := Iio t₁))
  have hev : g =ᶠ[𝓝[<] t₁] bernoulliPowerDecaySol N Γ (g t₀) t₀ :=
    Filter.mem_of_superset (Ico_mem_nhdsLT ht₀_lt) heq_Ico
  exact (bernoulliPowerDecaySol_pos hΓ.le hg₀ ht₁_mem.1).ne <|
    tendsto_nhds_unique hg_lim (hsol_lim.congr' hev.symm)

/-- Exact closed-form formula for `Complex.normSq (Z t)` on `[t₀, ∞)`. -/
theorem normSq_eq_bernoulliPowerDecaySol_of_hasDerivAt_resonant {c : ℕ → ℂ} {N : ℕ} {Z : ℝ → ℂ}
    {t₀ : ℝ} (hN : 1 ≤ N) (hre_zero : ∀ l ∈ Finset.Ico 1 N, (c l).re = 0) (hcN : (c N).re < 0)
    (hZ : ∀ t ∈ Ici t₀, HasDerivAt Z
      (∑ l ∈ Finset.Icc 1 N, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l) t)
    (hZ₀ : Z t₀ ≠ 0) :
    ∀ t ∈ Ici t₀, Complex.normSq (Z t) =
      bernoulliPowerDecaySol N (-2 * (c N).re) (Complex.normSq (Z t₀)) t₀ t := by
  have hne := ne_zero_of_hasDerivAt_resonant hN hre_zero hcN hZ hZ₀
  refine eq_bernoulliPowerDecaySol_of_hasDerivAt hN (by linarith) (Complex.normSq_pos.mpr hZ₀)
    (fun t ht ↦ Complex.normSq_pos.mpr (hne t ht)) (fun t ht ↦ ?_) rfl
  convert hasDerivAt_normSq_resonant_eq hN hre_zero (hZ t ht) using 1; ring

/-- Exact closed-form formula for `‖Z t‖` on `[t₀, ∞)`. -/
theorem norm_eq_sqrt_bernoulliPowerDecaySol_of_hasDerivAt_resonant {c : ℕ → ℂ} {N : ℕ}
    {Z : ℝ → ℂ} {t₀ : ℝ} (hN : 1 ≤ N) (hre_zero : ∀ l ∈ Finset.Ico 1 N, (c l).re = 0)
    (hcN : (c N).re < 0)
    (hZ : ∀ t ∈ Ici t₀, HasDerivAt Z
      (∑ l ∈ Finset.Icc 1 N, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l) t)
    (hZ₀ : Z t₀ ≠ 0) :
    ∀ t ∈ Ici t₀, ‖Z t‖ =
      Real.sqrt (bernoulliPowerDecaySol N (-2 * (c N).re) (Complex.normSq (Z t₀)) t₀ t) :=
  fun t ht ↦ by rw [Complex.norm_def,
    normSq_eq_bernoulliPowerDecaySol_of_hasDerivAt_resonant hN hre_zero hcN hZ hZ₀ t ht]

/-- Exact amplitude asymptotics:
`(2 * N * |(c N).re|) ^ (1 / (2 * N)) * t ^ (1 / (2 * N)) * ‖Z t‖ → 1` as `t → +∞`. -/
theorem tendsto_rpow_mul_norm_of_hasDerivAt_resonant {c : ℕ → ℂ} {N : ℕ} {Z : ℝ → ℂ} {t₀ : ℝ}
    (hN : 1 ≤ N) (hre_zero : ∀ l ∈ Finset.Ico 1 N, (c l).re = 0) (hcN : (c N).re < 0)
    (hZ : ∀ t ∈ Ici t₀, HasDerivAt Z
      (∑ l ∈ Finset.Icc 1 N, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l) t)
    (hZ₀ : Z t₀ ≠ 0) :
    Tendsto (fun t ↦ (2 * (N : ℝ) * |(c N).re|) ^ (1 / (2 * (N : ℝ))) *
        t ^ (1 / (2 * (N : ℝ))) * ‖Z t‖) atTop (𝓝 1) := by
  have hbase := tendsto_rpow_mul_sqrt_bernoulliPowerDecaySol (t₀ := t₀) hN
    (by linarith : 0 < -2 * (c N).re) (Complex.normSq_pos.mpr hZ₀)
  have hcoeff : (N : ℝ) * (-2 * (c N).re) = 2 * (N : ℝ) * |(c N).re| := by
    rw [abs_of_neg hcN]; ring
  rw [hcoeff] at hbase
  exact hbase.congr' <| (eventually_ge_atTop t₀).mono fun t ht ↦ by
    dsimp only
    rw [norm_eq_sqrt_bernoulliPowerDecaySol_of_hasDerivAt_resonant hN hre_zero hcN hZ hZ₀ t ht]

/-- Specialization of `ODE.tendsto_rpow_mul_norm_of_hasDerivAt_resonant` to `N = 1`. -/
theorem tendsto_sqrt_mul_norm_of_hasDerivAt_resonant_one {c : ℕ → ℂ} {Z : ℝ → ℂ} {t₀ : ℝ}
    (hc1 : (c 1).re < 0)
    (hZ : ∀ t ∈ Ici t₀, HasDerivAt Z (c 1 * Z t ^ 2 * starRingEnd ℂ (Z t)) t)
    (hZ₀ : Z t₀ ≠ 0) :
    Tendsto (fun t ↦ Real.sqrt ((-2 * (c 1).re) * t) * ‖Z t‖) atTop (𝓝 1) := by
  have hZ' : ∀ t ∈ Ici t₀, HasDerivAt Z
      (∑ l ∈ Finset.Icc 1 1, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l) t := by
    simpa only [Finset.Icc_self, Finset.sum_singleton, pow_one] using hZ
  exact (tendsto_sqrt_mul_sqrt_bernoulliPowerDecaySol_one (t₀ := t₀)
    (by linarith : 0 < -2 * (c 1).re) (Complex.normSq_pos.mpr hZ₀)).congr' <|
      (eventually_ge_atTop t₀).mono fun t ht ↦ by
        dsimp only
        rw [norm_eq_sqrt_bernoulliPowerDecaySol_of_hasDerivAt_resonant (N := 1) le_rfl (by simp)
          hc1 hZ' hZ₀ t ht]

end ComplexResonant

/-! ### Polar phase decomposition and asymptotic phase growth -/

section ResonantPhase

/-- Accumulated polar phase of a complex resonant trajectory starting from `θ₀` at `t₀`. -/
def resonantPhase (c : ℕ → ℂ) (N : ℕ) (Z : ℝ → ℂ) (t₀ θ₀ t : ℝ) : ℝ :=
  θ₀ + ∫ s in t₀..t, ∑ l ∈ Finset.Icc 1 N, (c l).im * (Complex.normSq (Z s)) ^ l

theorem resonantPhase_def (c : ℕ → ℂ) (N : ℕ) (Z : ℝ → ℂ) (t₀ θ₀ : ℝ) :
    resonantPhase c N Z t₀ θ₀ = fun t ↦
      θ₀ + ∫ s in t₀..t, ∑ l ∈ Finset.Icc 1 N, (c l).im * (Complex.normSq (Z s)) ^ l := rfl

@[simp, grind =]
theorem resonantPhase_apply (c : ℕ → ℂ) (N : ℕ) (Z : ℝ → ℂ) (t₀ θ₀ t : ℝ) :
    resonantPhase c N Z t₀ θ₀ t =
      θ₀ + ∫ s in t₀..t, ∑ l ∈ Finset.Icc 1 N, (c l).im * (Complex.normSq (Z s)) ^ l := rfl

lemma resonantPhase_self (c : ℕ → ℂ) (N : ℕ) (Z : ℝ → ℂ) (t₀ θ₀ : ℝ) :
    resonantPhase c N Z t₀ θ₀ t₀ = θ₀ := by
  simp only [resonantPhase_apply, intervalIntegral.integral_same, add_zero]

private lemma continuousOn_phaseIntegrand (c : ℕ → ℂ) (N : ℕ) {Z : ℝ → ℂ} {t₀ : ℝ}
    (hZ : ContinuousOn Z (Ici t₀)) :
    ContinuousOn (fun s ↦ ∑ l ∈ Finset.Icc 1 N, (c l).im * (Complex.normSq (Z s)) ^ l) (Ici t₀) :=
  continuousOn_finsetSum _ fun _ _ ↦
    continuousOn_const.mul ((Complex.continuous_normSq.comp_continuousOn hZ).pow _)

/-- Derivative of `ODE.resonantPhase` on `(t₀, ∞)` whenever `Z` is continuous on `[t₀, ∞)`. -/
theorem hasDerivAt_resonantPhase {c : ℕ → ℂ} {N : ℕ} {Z : ℝ → ℂ} {t₀ θ₀ t : ℝ}
    (hZ : ContinuousOn Z (Ici t₀)) (ht : t ∈ Ioi t₀) :
    HasDerivAt (resonantPhase c N Z t₀ θ₀)
      (∑ l ∈ Finset.Icc 1 N, (c l).im * (Complex.normSq (Z t)) ^ l) t := by
  have hφ := continuousOn_phaseIntegrand c N hZ
  have hint := (hφ.mono (by rw [uIcc_of_le ht.le]; exact fun _ h ↦ h.1)).intervalIntegrable
    (μ := volume)
  simpa only [resonantPhase_def] using (intervalIntegral.integral_hasDerivAt_right hint
    ((hφ.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht)
    ((hφ.mono Ioi_subset_Ici_self).continuousAt (isOpen_Ioi.mem_nhds ht))).const_add θ₀

/-- **Polar decomposition** of a dissipative complex resonant trajectory on `[t₀, ∞)`. -/
theorem eq_norm_mul_exp_resonantPhase {c : ℕ → ℂ} {N : ℕ} {Z : ℝ → ℂ} {t₀ θ₀ : ℝ}
    (hN : 1 ≤ N) (hre_zero : ∀ l ∈ Finset.Ico 1 N, (c l).re = 0) (hcN : (c N).re < 0)
    (hZ : ∀ t ∈ Ici t₀, HasDerivAt Z
      (∑ l ∈ Finset.Icc 1 N, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l) t)
    (hZ₀ : Z t₀ ≠ 0) (hinit : Z t₀ = (‖Z t₀‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))) :
    ∀ t ∈ Ici t₀, Z t =
      (‖Z t‖ : ℂ) * Complex.exp (Complex.I * (resonantPhase c N Z t₀ θ₀ t : ℂ)) := by
  have hne := ne_zero_of_hasDerivAt_resonant hN hre_zero hcN hZ hZ₀
  have hZ_cont : ContinuousOn Z (Ici t₀) := fun s hs ↦ (hZ s hs).continuousAt.continuousWithinAt
  let θ : ℝ → ℝ := resonantPhase c N Z t₀ θ₀; let r : ℝ → ℝ := fun s ↦ ‖Z s‖
  let W : ℝ → ℂ := fun s ↦ (((r s)⁻¹ : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ s : ℂ)) * Z s
  have hr_pos : ∀ s ∈ Ici t₀, 0 < r s := fun s hs ↦ norm_pos_iff.mpr (hne s hs)
  have hθ_cont : ContinuousOn θ (Ici t₀) := fun s hs ↦ by
    have hle : t₀ ≤ s + 1 := by linarith [hs.out]
    have hint_Icc : IntegrableOn _ (Icc t₀ (s + 1)) volume :=
      ((continuousOn_phaseIntegrand c N hZ_cont).mono
        (Icc_subset_Ici_self : Icc t₀ (s + 1) ⊆ Ici t₀)).integrableOn_Icc
    have hball := intervalIntegral.continuousOn_primitive_interval (a := t₀) (b := s + 1)
      (by rwa [uIcc_of_le hle])
    rw [uIcc_of_le hle] at hball
    exact continuousWithinAt_const.add ((hball s ⟨hs, by linarith⟩).mono_of_mem_nhdsWithin <|
      Filter.mem_of_superset (Filter.inter_mem
        (nhdsWithin_le_nhds (Iic_mem_nhds (by linarith : s < s + 1))) self_mem_nhdsWithin)
        fun _ hx ↦ ⟨hx.2, hx.1⟩)
  have hW_cont : ContinuousOn W (Ici t₀) :=
    ((Complex.continuous_ofReal.comp_continuousOn ((continuous_norm.comp_continuousOn hZ_cont).inv₀
      fun s hs ↦ (hr_pos s hs).ne')).mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hθ_cont)))).mul hZ_cont
  have hW_deriv : ∀ s ∈ Ioi t₀, HasDerivAt W 0 s := fun s hs ↦ by
    have hns_pos : 0 < Complex.normSq (Z s) := Complex.normSq_pos.mpr (hne s hs.le)
    have hr_d : HasDerivAt r ((c N).re * (Complex.normSq (Z s)) ^ N * r s) s := by
      have hsq : HasDerivAt (fun x ↦ Real.sqrt (Complex.normSq (Z x))) _ s :=
        (Real.hasDerivAt_sqrt hns_pos.ne').comp s
          (hasDerivAt_normSq_resonant_eq hN hre_zero (hZ s hs.le))
      rw [show r = fun x ↦ Real.sqrt (Complex.normSq (Z x)) by ext x; exact Complex.norm_def (Z x)]
      convert hsq using 1
      rw [pow_succ]; field_simp [(sqrt_pos.mpr hns_pos).ne']; rw [sq_sqrt hns_pos.le]
    have hrinv_d : HasDerivAt (fun x ↦ (((r x)⁻¹ : ℝ) : ℂ))
        (((-((c N).re * (Complex.normSq (Z s)) ^ N) * (r s)⁻¹ : ℝ) : ℂ)) s :=
      (by convert hr_d.inv (hr_pos s hs.le).ne' using 1; field_simp [(hr_pos s hs.le).ne'] :
        HasDerivAt (fun x ↦ (r x)⁻¹) _ s).ofReal_comp
    let b : ℝ := ∑ l ∈ Finset.Icc 1 N, (c l).im * (Complex.normSq (Z s)) ^ l
    have hexp_d : HasDerivAt (fun x ↦ Complex.exp (-Complex.I * (θ x : ℂ)))
        (-Complex.I * (b : ℂ) * Complex.exp (-Complex.I * (θ s : ℂ))) s := by
      simpa only [mul_comm] using
        ((hasDerivAt_resonantPhase hZ_cont hs).ofReal_comp.const_mul (-Complex.I)).cexp
    have hZ_d : HasDerivAt Z ((((c N).re * (Complex.normSq (Z s)) ^ N : ℝ) : ℂ) * Z s +
        Complex.I * (b : ℂ) * Z s) s := by
      convert hZ s hs.le using 1
      rw [show ∑ l ∈ Finset.Icc 1 N, c l * Z s ^ (l + 1) * (starRingEnd ℂ (Z s)) ^ l =
          (∑ l ∈ Finset.Icc 1 N, c l * ((Complex.normSq (Z s) : ℂ) ^ l)) * Z s by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by
          rw [mul_assoc, complex_pow_succ_mul_conj_pow, mul_assoc], ← add_mul]
      congr 1; apply Complex.ext
      · rw [Complex.re_sum, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        simp only [zero_mul, one_mul, sub_zero, add_zero]
        rw [show Finset.Icc 1 N = insert N (Finset.Ico 1 N) by
            ext l; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega,
          Finset.sum_insert (by simp),
          Finset.sum_eq_zero fun l hl ↦ by
            rw [← Complex.ofReal_pow, Complex.mul_re, hre_zero l hl, Complex.ofReal_im]; ring,
          add_zero, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
      · rw [Complex.im_sum, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        simp only [zero_add, zero_mul, one_mul]
        exact Finset.sum_congr rfl fun l _ ↦ by
          rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, zero_add]
    convert (hrinv_d.mul hexp_d).mul hZ_d using 1
    simp only [Pi.mul_apply, Complex.ofReal_mul, Complex.ofReal_neg]; ring
  intro t ht
  have hcr : ∀ (f : ℝ → ℝ), ContinuousOn f (Icc t₀ t) → (∀ s ∈ Ioo t₀ t, HasDerivAt f 0 s) →
      f t = f t₀ := fun f hc hd ↦ by
    have hdw : ∀ s ∈ interior (Icc t₀ t), HasDerivWithinAt f 0 (interior (Icc t₀ t)) s :=
      fun s hs ↦ by rw [interior_Icc] at hs; exact (hd s hs).hasDerivWithinAt
    exact le_antisymm
      (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ t) hc hdw (fun _ _ ↦ le_rfl)
        ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
      (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t₀ t) hc hdw (fun _ _ ↦ le_rfl)
        ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht)
  have hW_eq : W t = W t₀ := Complex.ext
    (hcr (fun s ↦ (W s).re) ((Complex.continuous_re.comp_continuousOn hW_cont).mono fun _ h ↦ h.1)
      fun s hs ↦ by
        have h : HasDerivAt (fun x ↦ (W x).re) (Complex.reCLM 0) s :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hW_deriv s hs.1)
        simpa only [map_zero] using h)
    (hcr (fun s ↦ (W s).im) ((Complex.continuous_im.comp_continuousOn hW_cont).mono fun _ h ↦ h.1)
      fun s hs ↦ by
        have h : HasDerivAt (fun x ↦ (W x).im) (Complex.imCLM 0) s :=
          Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hW_deriv s hs.1)
        simpa only [map_zero] using h)
  have hW₀ : W t₀ = 1 := by
    set a : ℂ := (‖Z t₀‖ : ℂ)
    have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hZ₀).ne'
    have hexp : Complex.exp (-Complex.I * (θ₀ : ℂ)) * Complex.exp (Complex.I * (θ₀ : ℂ)) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (θ₀ : ℂ) + Complex.I * (θ₀ : ℂ) = 0 by ring,
        Complex.exp_zero]
    calc W t₀ = a⁻¹ * Complex.exp (-Complex.I * (θ₀ : ℂ)) * Z t₀ := by
            simp only [W, θ, r, a, resonantPhase_self, Complex.ofReal_inv]
      _ = (a⁻¹ * a) *
            (Complex.exp (-Complex.I * (θ₀ : ℂ)) * Complex.exp (Complex.I * (θ₀ : ℂ))) := by
            rw [hinit]; ring
      _ = 1 := by rw [inv_mul_cancel₀ ha, hexp, mul_one]
  rw [hW₀] at hW_eq
  have hrt : (r t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr_pos t ht).ne'
  have hexp : Complex.exp (Complex.I * (θ t : ℂ)) * Complex.exp (-Complex.I * (θ t : ℂ)) = 1 := by
    rw [← Complex.exp_add, show Complex.I * (θ t : ℂ) + -Complex.I * (θ t : ℂ) = 0 by ring,
      Complex.exp_zero]
  calc Z t = ((r t : ℂ) * (r t : ℂ)⁻¹) *
        (Complex.exp (Complex.I * (θ t : ℂ)) * Complex.exp (-Complex.I * (θ t : ℂ))) * Z t := by
        rw [mul_inv_cancel₀ hrt, hexp, mul_one, one_mul]
    _ = (r t : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)) * W t := by
        simp only [W, Complex.ofReal_inv]; ring
    _ = (‖Z t‖ : ℂ) * Complex.exp (Complex.I * (resonantPhase c N Z t₀ θ₀ t : ℂ)) := by
        rw [hW_eq, mul_one]

/-- Existence of an initial phase `θ₀` yielding the global polar decomposition on `[t₀, ∞)`. -/
theorem exists_eq_norm_mul_exp_resonantPhase {c : ℕ → ℂ} {N : ℕ} {Z : ℝ → ℂ} {t₀ : ℝ}
    (hN : 1 ≤ N) (hre_zero : ∀ l ∈ Finset.Ico 1 N, (c l).re = 0) (hcN : (c N).re < 0)
    (hZ : ∀ t ∈ Ici t₀, HasDerivAt Z
      (∑ l ∈ Finset.Icc 1 N, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l) t)
    (hZ₀ : Z t₀ ≠ 0) :
    ∃ θ₀ : ℝ, ∀ t ∈ Ici t₀, Z t =
      (‖Z t‖ : ℂ) * Complex.exp (Complex.I * (resonantPhase c N Z t₀ θ₀ t : ℂ)) :=
  ⟨Complex.arg (Z t₀), eq_norm_mul_exp_resonantPhase hN hre_zero hcN hZ hZ₀
    (by rw [mul_comm Complex.I, Complex.norm_mul_exp_arg_mul_I])⟩

/-- Real oscillatory cosine representation of a polar-decomposed complex resonant trajectory. -/
theorem oscillatory_re_eq_norm_mul_cos_resonantPhase {c : ℕ → ℂ} {N : ℕ} {Z : ℝ → ℂ}
    {t₀ θ₀ ω : ℝ} (hN : 1 ≤ N) (hre_zero : ∀ l ∈ Finset.Ico 1 N, (c l).re = 0)
    (hcN : (c N).re < 0)
    (hZ : ∀ t ∈ Ici t₀, HasDerivAt Z
      (∑ l ∈ Finset.Icc 1 N, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l) t)
    (hZ₀ : Z t₀ ≠ 0) (hinit : Z t₀ = (‖Z t₀‖ : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))) :
    ∀ t ∈ Ici t₀,
      ((Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ)) * Z t +
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * starRingEnd ℂ (Z t)) / 2).re =
      ‖Z t‖ * Real.cos (ω * t + (-resonantPhase c N Z t₀ θ₀ t)) := fun t ht ↦ by
  set θ := resonantPhase c N Z t₀ θ₀ t
  have hpol := eq_norm_mul_exp_resonantPhase hN hre_zero hcN hZ hZ₀ hinit t ht
  have hconj : starRingEnd ℂ (Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ)) * Z t) =
      Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * starRingEnd ℂ (Z t) := by
    rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
  have havg : ((Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ)) * Z t +
      Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * starRingEnd ℂ (Z t)) / 2).re =
      (Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ)) * Z t).re := by
    rw [← hconj]; simp only [Complex.div_ofNat_re, Complex.add_re, Complex.conj_re]; ring
  have hmul : Complex.exp (-Complex.I * ((ω * t : ℝ) : ℂ)) * Z t =
      (‖Z t‖ : ℂ) * Complex.exp ((((θ - ω * t : ℝ) : ℂ)) * Complex.I) := by
    conv_lhs => rw [hpol]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [havg, hmul, Complex.exp_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
    Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  simp only [mul_zero, zero_mul, sub_zero, add_zero]
  rw [← Real.cos_neg (θ - ω * t), show -(θ - ω * t) = ω * t + -θ by ring]

private lemma tendsto_log_bernoulliBase_div_log {N : ℕ} {Γ u₀ t₀ : ℝ} (hN : 1 ≤ N)
    (hΓ : 0 < Γ) (hu₀ : 0 < u₀) :
    Tendsto (fun t ↦ Real.log (u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (t - t₀)) / Real.log t)
      atTop (𝓝 1) := by
  have hNΓ : 0 < (N : ℝ) * Γ := mul_pos (Nat.cast_pos.mpr (by omega)) hΓ
  have hlog_ratio : Tendsto (fun t ↦ Real.log ((u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (t - t₀)) / t))
      atTop (𝓝 (Real.log ((N : ℝ) * Γ))) :=
    (Real.continuousAt_log hNΓ.ne').tendsto.comp
      (tendsto_bernoulliBase_div_id (N := N) (Γ := Γ) (u₀ := u₀) (t₀ := t₀))
  have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).add (hlog_ratio.div_atTop tendsto_log_atTop)
  rw [add_zero] at hdiv
  exact hdiv.congr' <| (eventually_gt_atTop (max t₀ 1)).mono fun t ht ↦ by
    have hb := bernoulliBase_pos (N := N) hΓ.le hu₀ ((le_max_left t₀ 1).trans ht.le)
    have ht1 : 1 < t := (le_max_right t₀ 1).trans_lt ht
    dsimp only; rw [Real.log_div hb.ne' (zero_lt_one.trans ht1).ne']
    field_simp [(Real.log_pos ht1).ne']; ring

private lemma isBigO_of_tendsto_div {f g : ℝ → ℝ} {L : ℝ}
    (hlim : Tendsto (fun t ↦ f t / g t) atTop (𝓝 L)) (hg : ∀ᶠ t in atTop, g t ≠ 0) :
    Asymptotics.IsBigO atTop f g := by
  rw [Asymptotics.isBigO_iff]; refine ⟨|L| + 1, ?_⟩
  filter_upwards [(hlim.eventually (Metric.ball_mem_nhds L zero_lt_one)).mono fun _ ht ↦ by
    simpa only [Metric.mem_ball, Real.dist_eq] using ht, hg] with t ht hgt
  have habs : |f t / g t| ≤ |L| + 1 := by linarith [abs_sub_abs_le_abs_sub (f t / g t) L]
  rw [abs_div] at habs
  simpa only [Real.norm_eq_abs] using (div_le_iff₀ (abs_pos.mpr hgt)).mp habs

/-- Exact logarithmic phase growth rate for `N = 1`:
`ODE.resonantPhase c 1 Z t₀ θ₀ t / Real.log t → (c 1).im / (-2 * (c 1).re)` as `t → +∞`. -/
theorem tendsto_resonantPhase_div_log_one {c : ℕ → ℂ} {Z : ℝ → ℂ} {t₀ θ₀ : ℝ}
    (hc1 : (c 1).re < 0)
    (hZ : ∀ t ∈ Ici t₀, HasDerivAt Z (c 1 * Z t ^ 2 * starRingEnd ℂ (Z t)) t)
    (hZ₀ : Z t₀ ≠ 0) :
    Tendsto (fun t ↦ resonantPhase c 1 Z t₀ θ₀ t / Real.log t)
      atTop (𝓝 ((c 1).im / (-2 * (c 1).re))) := by
  let Γ : ℝ := -2 * (c 1).re; let u₀ : ℝ := Complex.normSq (Z t₀)
  have hΓ : 0 < Γ := by simp only [Γ]; linarith
  have hu₀ : 0 < u₀ := Complex.normSq_pos.mpr hZ₀
  have hZ' : ∀ t ∈ Ici t₀, HasDerivAt Z
      (∑ l ∈ Finset.Icc 1 1, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l) t := by
    simpa only [Finset.Icc_self, Finset.sum_singleton, pow_one] using hZ
  have hns := normSq_eq_bernoulliPowerDecaySol_of_hasDerivAt_resonant (N := 1) le_rfl
    (by simp) hc1 hZ' hZ₀
  have hmain : Tendsto (fun t ↦ (c 1).im * (1 / Γ) *
      (Real.log (u₀ ^ (-(1 : ℝ)) + (1 : ℝ) * Γ * (t - t₀)) / Real.log t))
      atTop (𝓝 ((c 1).im * (1 / Γ) * 1)) := by
    simpa only [Nat.cast_one] using
      (tendsto_log_bernoulliBase_div_log (N := 1) (t₀ := t₀) le_rfl hΓ hu₀).const_mul
        ((c 1).im * (1 / Γ))
  have hsum := (tendsto_const_nhds (x := θ₀ - (c 1).im * (1 / Γ) * Real.log (u₀ ^ (-(1 : ℝ))))
    |>.div_atTop tendsto_log_atTop).add hmain
  rw [zero_add, mul_one, mul_one_div] at hsum
  exact hsum.congr' <| (eventually_gt_atTop (max t₀ 1)).mono fun t ht ↦ by
    have ht₀ : t₀ ≤ t := (le_max_left t₀ 1).trans ht.le
    have hint_eq : ∫ s in t₀..t, ∑ l ∈ Finset.Icc 1 1, (c l).im * (Complex.normSq (Z s)) ^ l =
        (c 1).im * ∫ s in t₀..t, (bernoulliPowerDecaySol 1 Γ u₀ t₀ s) ^ 1 := by
      simp only [Finset.Icc_self, Finset.sum_singleton, intervalIntegral.integral_const_mul]
      congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht₀] at hs; rw [hns s hs.1]
    dsimp only
    rw [resonantPhase_apply, hint_eq, integral_bernoulliPowerDecaySol_pow_eq_log le_rfl hΓ hu₀ ht₀]
    simp only [Nat.cast_one, one_mul]; ring

/-- Logarithmic big-O bound on `ODE.resonantPhase` for `N = 1`. -/
theorem isBigO_resonantPhase_log_one {c : ℕ → ℂ} {Z : ℝ → ℂ} {t₀ θ₀ : ℝ} (hc1 : (c 1).re < 0)
    (hZ : ∀ t ∈ Ici t₀, HasDerivAt Z (c 1 * Z t ^ 2 * starRingEnd ℂ (Z t)) t) (hZ₀ : Z t₀ ≠ 0) :
    Asymptotics.IsBigO atTop (resonantPhase c 1 Z t₀ θ₀) Real.log :=
  isBigO_of_tendsto_div (tendsto_resonantPhase_div_log_one hc1 hZ hZ₀)
    ((eventually_gt_atTop (1 : ℝ)).mono fun _ ht ↦ (Real.log_pos ht).ne')

/-- Exact asymptotic phase growth rate for `N ≥ 2`:
`ODE.resonantPhase c N Z t₀ θ₀ t / t ^ ((N - 1) / N) →
  (c 1).im * (N * Γ) ^ (-(1 / N)) * (N / (N - 1))` where `Γ = -2 * (c N).re`. -/
theorem tendsto_resonantPhase_div_rpow {c : ℕ → ℂ} {N : ℕ} {Z : ℝ → ℂ} {t₀ θ₀ : ℝ}
    (hN : 2 ≤ N) (hre_zero : ∀ l ∈ Finset.Ico 1 N, (c l).re = 0) (hcN : (c N).re < 0)
    (hZ : ∀ t ∈ Ici t₀, HasDerivAt Z
      (∑ l ∈ Finset.Icc 1 N, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l) t)
    (hZ₀ : Z t₀ ≠ 0) :
    Tendsto (fun t ↦ resonantPhase c N Z t₀ θ₀ t / t ^ (((N : ℝ) - 1) / (N : ℝ)))
      atTop (𝓝 ((c 1).im * ((N : ℝ) * (-2 * (c N).re)) ^ (-(1 / (N : ℝ))) *
        ((N : ℝ) / ((N : ℝ) - 1)))) := by
  let Γ : ℝ := -2 * (c N).re; let u₀ : ℝ := Complex.normSq (Z t₀)
  let q : ℝ := ((N : ℝ) - 1) / (N : ℝ); have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN; linarith
  have hq : 0 < q := div_pos hN1pos hNpos; have hΓ : 0 < Γ := by simp only [Γ]; linarith
  have hu₀ : 0 < u₀ := Complex.normSq_pos.mpr hZ₀; have hNΓ : 0 < (N : ℝ) * Γ := mul_pos hNpos hΓ
  have hns := normSq_eq_bernoulliPowerDecaySol_of_hasDerivAt_resonant hN1 hre_zero hcN hZ hZ₀
  have hterm : ∀ l ∈ Finset.Icc 1 N,
      Tendsto (fun t ↦ ((c l).im * ∫ s in t₀..t, (bernoulliPowerDecaySol N Γ u₀ t₀ s) ^ l) /
        t ^ q) atTop (𝓝 (if l = 1 then
          (c l).im * ((N : ℝ) * Γ) ^ (-(1 / (N : ℝ))) * ((N : ℝ) / ((N : ℝ) - 1)) else 0)) := by
    intro l hl; rw [Finset.mem_Icc] at hl
    by_cases hlN : l = N
    · rw [hlN, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
      have hlog_div : Tendsto (fun t ↦ Real.log (u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (t - t₀)) / t ^ q)
          atTop (𝓝 0) := by
        have hm := (tendsto_log_bernoulliBase_div_log (u₀ := u₀) (t₀ := t₀) hN1 hΓ hu₀).mul
          (isLittleO_log_rpow_atTop hq).tendsto_div_nhds_zero
        rw [mul_zero] at hm
        exact hm.congr' <| (eventually_gt_atTop (1 : ℝ)).mono fun t ht ↦ by
          dsimp only; field_simp [(Real.log_pos ht).ne']
      have hsub := (hlog_div.const_mul ((c N).im * (1 / ((N : ℝ) * Γ)))).sub
        (tendsto_const_nhds (x := (c N).im * (1 / ((N : ℝ) * Γ)) * Real.log (u₀ ^ (-(N : ℝ))))
          |>.div_atTop (tendsto_rpow_atTop hq))
      rw [mul_zero, sub_zero] at hsub
      exact hsub.congr' <| (eventually_ge_atTop t₀).mono fun t ht ↦ by
        dsimp only; rw [integral_bernoulliPowerDecaySol_pow_eq_log hN1 hΓ hu₀ ht]; ring
    · have hl_lt : l < N := lt_of_le_of_ne hl.2 hlN; let p : ℝ := ((N : ℝ) - (l : ℝ)) / (N : ℝ)
      have hconst := tendsto_const_nhds
        (x := (c l).im * (1 / (((N : ℝ) - (l : ℝ)) * Γ)) * (u₀ ^ (-(N : ℝ))) ^ p)
        |>.div_atTop (tendsto_rpow_atTop hq)
      have hratio : Tendsto (fun t ↦ ((u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (t - t₀)) / t) ^ p)
          atTop (𝓝 (((N : ℝ) * Γ) ^ p)) :=
        (continuousAt_id.rpow_const (Or.inl hNΓ.ne')).tendsto.comp
          (tendsto_bernoulliBase_div_id (N := N) (Γ := Γ) (u₀ := u₀) (t₀ := t₀))
      by_cases hl1 : l = 1
      · rw [hl1, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have hmain := (hratio.const_mul ((c 1).im * (1 / (((N : ℝ) - 1) * Γ)))).sub
          (by simpa only [hl1, Nat.cast_one] using hconst)
        rw [show p = q by simp only [p, q, hl1, Nat.cast_one],
          show (c 1).im * (1 / (((N : ℝ) - 1) * Γ)) * ((N : ℝ) * Γ) ^ q - 0 =
            (c 1).im * ((N : ℝ) * Γ) ^ (-(1 / (N : ℝ))) * ((N : ℝ) / ((N : ℝ) - 1)) by
          rw [sub_zero, show q = 1 + -(1 / (N : ℝ)) by simp only [q]; field_simp [hNpos.ne']; ring,
            rpow_add hNΓ, rpow_one]; field_simp [hN1pos.ne', hΓ.ne']] at hmain
        exact hmain.congr' <| (eventually_gt_atTop (max t₀ 0)).mono fun t ht ↦ by
          have ht₀ : t₀ ≤ t := (le_max_left t₀ 0).trans ht.le
          have htpos : 0 < t := (le_max_right t₀ 0).trans_lt ht
          dsimp only
          rw [integral_bernoulliPowerDecaySol_pow_of_lt (by omega : 1 < N) hΓ hu₀ ht₀,
            div_rpow (bernoulliBase_pos (N := N) hΓ.le hu₀ ht₀).le htpos.le]
          simp only [Nat.cast_one, q]; ring
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl1)]
        have hpq : p < q := div_lt_div_of_pos_right
          (by have : (1 : ℝ) < (l : ℝ) := Nat.one_lt_cast.mpr (by omega); linarith) hNpos
        have hpow0 : Tendsto (fun t ↦ (u₀ ^ (-(N : ℝ)) + (N : ℝ) * Γ * (t - t₀)) ^ p / t ^ q)
            atTop (𝓝 0) := by
          have hm := hratio.mul
            (by simpa only [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.mpr hpq))
          rw [mul_zero] at hm
          exact hm.congr' <| (eventually_gt_atTop (max t₀ 0)).mono fun t ht ↦ by
            have htpos : 0 < t := (le_max_right t₀ 0).trans_lt ht
            have hb := bernoulliBase_pos (N := N) hΓ.le hu₀ ((le_max_left t₀ 0).trans ht.le)
            dsimp only; rw [div_rpow hb.le htpos.le, rpow_sub htpos]
            field_simp [(rpow_pos_of_pos htpos p).ne', (rpow_pos_of_pos htpos q).ne']
        have hmain := (hpow0.const_mul ((c l).im * (1 / (((N : ℝ) - (l : ℝ)) * Γ)))).sub hconst
        rw [mul_zero, sub_zero] at hmain
        exact hmain.congr' <| (eventually_ge_atTop t₀).mono fun t ht ↦ by
          dsimp only; rw [integral_bernoulliPowerDecaySol_pow_of_lt hl_lt hΓ hu₀ ht]
          simp only [p]; ring
  have hsum := tendsto_finsetSum (Finset.Icc 1 N) hterm
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hN1⟩) h]
    at hsum
  have htot := ((tendsto_const_nhds (x := θ₀)).div_atTop (tendsto_rpow_atTop hq)).add hsum
  rw [zero_add] at htot
  exact htot.congr' <| (eventually_ge_atTop t₀).mono fun t ht ↦ by
    have hcont : ∀ l ∈ Finset.Icc 1 N,
        IntervalIntegrable (fun s ↦ (c l).im * (Complex.normSq (Z s)) ^ l) volume t₀ t :=
      fun l _ ↦ ((continuousOn_const.mul ((Complex.continuous_normSq.comp_continuousOn
        (fun s hs ↦ (hZ s hs).continuousAt.continuousWithinAt)).pow l)).mono
        (by rw [uIcc_of_le ht]; exact fun _ h ↦ h.1)).intervalIntegrable
    have hint_eq : ∫ s in t₀..t, ∑ l ∈ Finset.Icc 1 N, (c l).im * (Complex.normSq (Z s)) ^ l =
        ∑ l ∈ Finset.Icc 1 N, (c l).im *
          ∫ s in t₀..t, (bernoulliPowerDecaySol N Γ u₀ t₀ s) ^ l := by
      rw [intervalIntegral.integral_finsetSum hcont]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]; congr 1
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht] at hs; rw [hns s hs.1]
    dsimp only; rw [resonantPhase_apply, hint_eq, add_div, Finset.sum_div]

/-- Power-law big-O bound on `ODE.resonantPhase` for `N ≥ 2`. -/
theorem isBigO_resonantPhase_rpow {c : ℕ → ℂ} {N : ℕ} {Z : ℝ → ℂ} {t₀ θ₀ : ℝ}
    (hN : 2 ≤ N) (hre_zero : ∀ l ∈ Finset.Ico 1 N, (c l).re = 0) (hcN : (c N).re < 0)
    (hZ : ∀ t ∈ Ici t₀, HasDerivAt Z
      (∑ l ∈ Finset.Icc 1 N, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l) t)
    (hZ₀ : Z t₀ ≠ 0) :
    Asymptotics.IsBigO atTop (resonantPhase c N Z t₀ θ₀)
      (fun t ↦ t ^ (((N : ℝ) - 1) / (N : ℝ))) :=
  isBigO_of_tendsto_div (tendsto_resonantPhase_div_rpow hN hre_zero hcN hZ hZ₀)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ (rpow_pos_of_pos ht _).ne')

end ResonantPhase

/-! ### Nontrivial positive and sharpness witnesses -/

section Witnesses

private lemma normSq_polar_rpow (p θ t : ℝ) (hpos : 0 < 1 + t) :
    Complex.normSq ((((1 + t) ^ p : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) =
      (1 + t) ^ (2 * p) := by
  simp only [map_mul, Complex.normSq_ofReal]
  have h1 : Complex.normSq (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
    rw [mul_comm, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  rw [h1, mul_one, ← rpow_add hpos, two_mul]

private lemma hasDerivAt_polar_rpow {p θ' : ℝ} {θ : ℝ → ℝ} {t : ℝ} (hpos : 0 < 1 + t)
    (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s ↦ (((1 + s) ^ p : ℝ) : ℂ) * Complex.exp (Complex.I * (θ s : ℂ)))
      ((((p * (1 + t)⁻¹ : ℝ) : ℂ) + Complex.I * (θ' : ℂ)) *
        ((((1 + t) ^ p : ℝ) : ℂ) * Complex.exp (Complex.I * (θ t : ℂ)))) t := by
  have hr : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ p) (p * (1 + t) ^ (p - 1)) t := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id t).const_add (1 : ℝ)).rpow_const (p := p) (Or.inl hpos.ne')
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (θ s : ℂ)))
      (Complex.I * (θ' : ℂ) * Complex.exp (Complex.I * (θ t : ℂ))) t := by
    simpa only [mul_comm] using (hθ.ofReal_comp.const_mul Complex.I).cexp
  convert hr.ofReal_comp.mul hexp using 1
  rw [show (1 + t) ^ (p - 1) = (1 + t)⁻¹ * (1 + t) ^ p by
    rw [← rpow_neg_one, ← rpow_add hpos]; congr 1; ring]
  push_cast; ring

/-- Concrete `N = 1` decaying complex resonant witness with `c 1 = -1/2 + I` and `Z 0 = 1`. -/
theorem exists_resonant_witness_one : ∃ (c : ℕ → ℂ) (Z : ℝ → ℂ),
    c 1 = -(1 / 2 : ℂ) + Complex.I ∧ Z 0 = 1 ∧
    (∀ t ∈ Ici (0 : ℝ), HasDerivAt Z (c 1 * Z t ^ 2 * starRingEnd ℂ (Z t)) t) ∧
    Tendsto (fun t ↦ Real.sqrt (1 * t) * ‖Z t‖) atTop (𝓝 1) ∧
    Tendsto (fun t ↦ resonantPhase c 1 Z 0 0 t / Real.log t) atTop (𝓝 1) := by
  let c : ℕ → ℂ := fun l ↦ if l = 1 then -(1 / 2 : ℂ) + Complex.I else 0
  let Z : ℝ → ℂ := fun t ↦
    (((1 + t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.log (1 + t) : ℂ))
  have hc1 : c 1 = -(1 / 2 : ℂ) + Complex.I := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hZ₀ : Z 0 = 1 := by
    simp only [Z, add_zero, one_rpow, Complex.ofReal_one, Real.log_one, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one]
  have hZ : ∀ t ∈ Ici (0 : ℝ), HasDerivAt Z (c 1 * Z t ^ 2 * starRingEnd ℂ (Z t)) t := fun t ht ↦ by
    have hpos : 0 < 1 + t := by linarith [ht.out]
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹) t := by
      simpa only [id_eq, one_div] using ((hasDerivAt_id t).const_add (1 : ℝ)).log hpos.ne'
    convert hasDerivAt_polar_rpow (p := -(1 / 2 : ℝ)) hpos hlog using 1
    have hns : Complex.normSq (Z t) = (1 + t)⁻¹ := by
      rw [normSq_polar_rpow _ _ t hpos]; norm_num [rpow_neg_one]
    have hterm : Z t ^ 2 * starRingEnd ℂ (Z t) = (Complex.normSq (Z t) : ℂ) * Z t := by
      simpa only [pow_one] using complex_pow_succ_mul_conj_pow (Z t) 1
    rw [mul_assoc (c 1), hterm, hns, hc1]; simp only [Z]; push_cast; ring
  have hc1_re : (c 1).re = -(1 / 2 : ℝ) := by
    rw [hc1]; simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.I_re, add_zero]
  have hc1_im : (c 1).im = 1 := by
    rw [hc1]; simp only [Complex.add_im, Complex.neg_im, Complex.div_ofNat_im, Complex.one_im,
      Complex.I_im, zero_div, neg_zero, zero_add]
  have hc1_neg : (c 1).re < 0 := by linarith
  exact ⟨c, Z, hc1, hZ₀, hZ,
    by simpa only [hc1_re, show -2 * -(1 / 2 : ℝ) = 1 by norm_num] using
      tendsto_sqrt_mul_norm_of_hasDerivAt_resonant_one hc1_neg hZ (by rw [hZ₀]; exact one_ne_zero),
    by simpa only [hc1_re, hc1_im, show (1 : ℝ) / (-2 * -(1 / 2 : ℝ)) = 1 by norm_num] using
      tendsto_resonantPhase_div_log_one (θ₀ := 0) hc1_neg hZ (by rw [hZ₀]; exact one_ne_zero)⟩

/-- Concrete `N = 2` decaying complex resonant witness with `c 1 = I`, `c 2 = -1/4`, and `Z 0 = 1`.
-/
theorem exists_resonant_witness_two : ∃ (c : ℕ → ℂ) (Z : ℝ → ℂ),
    c 1 = Complex.I ∧ c 2 = -(1 / 4 : ℂ) ∧ Z 0 = 1 ∧
    (∀ t ∈ Ici (0 : ℝ), HasDerivAt Z
      (∑ l ∈ Finset.Icc 1 2, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l) t) ∧
    Tendsto (fun t ↦ t ^ (1 / 4 : ℝ) * ‖Z t‖) atTop (𝓝 1) ∧
    Tendsto (fun t ↦ resonantPhase c 2 Z 0 0 t / t ^ (1 / 2 : ℝ)) atTop (𝓝 2) := by
  let c : ℕ → ℂ := fun l ↦ if l = 1 then Complex.I else if l = 2 then -(1 / 4 : ℂ) else 0
  let Z : ℝ → ℂ := fun t ↦ (((1 + t) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.sqrt (1 + t) - 2 : ℝ) : ℂ))
  have hc1 : c 1 = Complex.I := by simp [c]
  have hc2 : c 2 = -(1 / 4 : ℂ) := by simp [c]
  have hZ₀ : Z 0 = 1 := by
    simp only [Z, add_zero, one_rpow, Complex.ofReal_one, sqrt_one, mul_one, sub_self,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have hZ : ∀ t ∈ Ici (0 : ℝ), HasDerivAt Z
      (∑ l ∈ Finset.Icc 1 2, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l) t := fun t ht ↦ by
    have hpos : 0 < 1 + t := by linarith [ht.out]
    have hθ : HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt (1 + s) - 2)
        ((1 + t) ^ (-(1 / 2 : ℝ))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt (1 + s) - 2)
          (2 * (1 / (2 * Real.sqrt (1 + t)) * 1)) t :=
        ((((Real.hasDerivAt_sqrt hpos.ne').comp t
          (by simpa only [id_eq] using (hasDerivAt_id t).const_add (1 : ℝ))).const_mul 2).sub_const
          2)
      convert h1 using 1
      rw [rpow_neg hpos.le, ← sqrt_eq_rpow]; field_simp [(sqrt_pos.mpr hpos).ne']
    convert hasDerivAt_polar_rpow (p := -(1 / 4 : ℝ)) hpos hθ using 1
    have hns : Complex.normSq (Z t) = (1 + t) ^ (-(1 / 2 : ℝ)) := by
      rw [normSq_polar_rpow _ _ t hpos]; congr 1; norm_num
    have hns2 : (Complex.normSq (Z t)) ^ 2 = (1 + t)⁻¹ := by
      rw [hns, sq, ← rpow_add hpos]; norm_num [rpow_neg_one]
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num), mul_assoc (c 1),
      complex_pow_succ_mul_conj_pow, pow_one, mul_assoc (c 2), complex_pow_succ_mul_conj_pow,
      ← Complex.ofReal_pow, hns2, hns, hc1, hc2]
    simp only [Z]; push_cast; ring
  have hre_zero : ∀ l ∈ Finset.Ico 1 2, (c l).re = 0 := fun l hl ↦ by
    rw [show l = 1 by simp only [Finset.mem_Ico] at hl; omega, hc1, Complex.I_re]
  have hc2_re : (c 2).re = -(1 / 4 : ℝ) := by
    rw [hc2]; simp only [Complex.neg_re, Complex.div_ofNat_re, Complex.one_re]
  have hc2_neg : (c 2).re < 0 := by linarith
  refine ⟨c, Z, hc1, hc2, hZ₀, hZ, ?_, ?_⟩
  · have h2 : (1 : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 1 / 4 := by norm_num
    have h1 : (2 * ((2 : ℕ) : ℝ) * |(c 2).re|) ^ (1 / 4 : ℝ) = 1 := by rw [hc2_re]; norm_num
    simpa only [h2, h1, one_mul] using tendsto_rpow_mul_norm_of_hasDerivAt_resonant (N := 2)
      (by omega) hre_zero hc2_neg hZ (by rw [hZ₀]; exact one_ne_zero)
  · have h1 : (((2 : ℕ) : ℝ) - 1) / ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
    have h2 : (c 1).im * (((2 : ℕ) : ℝ) * (-2 * (c 2).re)) ^ (-(1 / ((2 : ℕ) : ℝ))) *
        (((2 : ℕ) : ℝ) / (((2 : ℕ) : ℝ) - 1)) = 2 := by rw [hc1, hc2_re]; norm_num
    simpa only [h1, h2] using tendsto_resonantPhase_div_rpow (N := 2) (θ₀ := 0) le_rfl hre_zero
      hc2_neg hZ (by rw [hZ₀]; exact one_ne_zero)

/-- **Sharpness counterexample**: when `(c N).re = 0`, there exists a resonant normal-form solution
with constant unit norm `‖Z t‖ = 1` and hence no decay to `0`. -/
theorem exists_resonant_no_decay_of_re_eq_zero {N : ℕ} (hN : 1 ≤ N) :
    ∃ (c : ℕ → ℂ) (Z : ℝ → ℂ), (∀ l ∈ Finset.Ico 1 N, (c l).re = 0) ∧ (c N).re = 0 ∧ Z 0 = 1 ∧
      (∀ t : ℝ, HasDerivAt Z
        (∑ l ∈ Finset.Icc 1 N, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l) t) ∧
      (∀ t : ℝ, ‖Z t‖ = 1) ∧ ¬ Tendsto (fun t ↦ ‖Z t‖) atTop (𝓝 0) := by
  let c : ℕ → ℂ := fun l ↦ if l = N then Complex.I else 0
  let Z : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  have hnorm : ∀ t : ℝ, ‖Z t‖ = 1 := fun t ↦ by
    simp only [Z, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hZ : ∀ t : ℝ, HasDerivAt Z
      (∑ l ∈ Finset.Icc 1 N, c l * Z t ^ (l + 1) * (starRingEnd ℂ (Z t)) ^ l) t := fun t ↦ by
    have hd : HasDerivAt Z (Complex.I * Z t) t := by
      have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * (s : ℂ)) Complex.I t := by
        simpa only [id_eq, Complex.ofReal_one, mul_one] using
          (hasDerivAt_id t).ofReal_comp.const_mul Complex.I
      simpa only [Z, mul_comm] using harg.cexp
    convert hd using 1
    rw [Finset.sum_eq_single N]
    · have hns : Complex.normSq (Z t) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hnorm t, one_pow]
      rw [mul_assoc (c N), complex_pow_succ_mul_conj_pow, hns]; simp [c]
    · intro l _ hlN; simp [c, hlN]
    · intro hmem; exact absurd (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩) hmem
  refine ⟨c, Z, fun l hl ↦ by simp [c, (Finset.mem_Ico.mp hl).2.ne], by simp [c],
    by simp [Z], hZ, hnorm, fun hlim ↦ one_ne_zero (tendsto_nhds_unique
      (by simpa only [hnorm] using tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)) hlim)⟩

end Witnesses

end ODE
