/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.FilippovSignum
public import PaperLib.Analysis.ODE.SqrtDissipation

import PaperLib.Analysis.ODE.SingularComparison
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Fixed-Time Stability, Polyakov Comparison, and Sliding-Mode Reaching

Domain-agnostic fixed-time stability predicates, Polyakov dual-power scalar and normed-space
Lyapunov comparison theorems, decoupled coordinatewise sliding-mode settling, practical fixed-time
ultimate bounds under bounded additive disturbances, and Filippov set-valued signum finite-time
and fixed-time reaching:

1. **Fixed-time settling and global stability predicates** (`ODE.IsFixedTimeSettling`,
   `ODE.IsGloballyFixedTimeStableWithinOn`): `_def`/`_iff` characterizations, settling-time
   monotonicity, and implication to asymptotic stability.
2. **Polyakov scalar and normed-space fixed-time theorems**:
   sublinear finite-time decay (`ODE.rpow_le_sub_of_ac_deriv_le`,
   `ODE.eq_zero_of_ac_deriv_le_neg_rpow`) and superlinear uniform contraction
   (`ODE.le_rpow_of_ac_deriv_le_neg_rpow`), yielding Polyakov's fixed-time settling bound for
   absolutely continuous curves (`ODE.eq_zero_of_ac_deriv_le_two_power_polyakov`), classical
   continuous right-differentiable curves (`ODE.eq_zero_of_hasDerivWithinAt_le_polyakov`), and
   normed-space Lyapunov systems (`ODE.isGloballyFixedTimeStableWithinOn_of_polyakov_lyapunov`).
3. **Coordinatewise Polyakov, practical disturbance bounds, and Filippov reaching**:
   decoupled coordinatewise sliding-mode settling (`ODE.eq_zero_of_coord_polyakov`),
   continuous-power practical ultimate boundedness (`ODE.le_of_ac_deriv_le_polyakov_add_sqrt`,
   `ODE.practical_threshold_rpow_spec`), and Filippov set-valued signum finite- and fixed-time
   reaching (`ODE.filippov_sgn_finite_time`, `ODE.filippov_sgn_fixed_time`).
4. **Positive witnesses and sharpness counterexamples**: exact finite-time power witness
   `V(t) = max (2 - t) 0 ^ 2`, sharpness at `β₁ = 1` via `V(t) = (2 * exp t - 1)⁻¹`, and
   sharpness at `β₂ = 1` via `V_c(t) = (max ((c + 1) * exp (-t / 2) - 1) 0) ^ 2`.

## Main declarations

- `ODE.IsFixedTimeSettling`, `ODE.IsFixedTimeSettling.mono_time`,
  `ODE.IsGloballyFixedTimeStableWithinOn`, `ODE.IsGloballyFixedTimeStableWithinOn.isAsympStableOn`.
- `ODE.rpow_le_sub_of_ac_deriv_le`, `ODE.eq_zero_of_ac_deriv_le_neg_rpow`,
  `ODE.le_rpow_of_ac_deriv_le_neg_rpow`, `ODE.eq_zero_of_ac_deriv_le_two_power_polyakov`,
  `ODE.eq_zero_of_hasDerivWithinAt_le_polyakov`,
  `ODE.isGloballyFixedTimeStableWithinOn_of_polyakov_lyapunov`.
- `ODE.eq_zero_of_coord_polyakov`, `ODE.le_of_ac_deriv_le_polyakov_add_sqrt`,
  `ODE.practical_threshold_rpow_spec`, `ODE.filippov_sgn_finite_time`,
  `ODE.filippov_sgn_fixed_time`.
- `ODE.exists_sublinear_finite_time_witness`, `ODE.not_fixedTime_of_sublinear_deg_one`,
  `ODE.exists_unbounded_settling_of_superlinear_deg_one`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Real Set Topology

namespace ODE

/-! ## 1. Fixed-Time Settling and Global Fixed-Time Stability -/

section SettlingPredicate

variable {E : Type*}

/-- A trajectory `x : ℝ → E` settles to `xStar` by horizon `T_M` from initial time `t₀` if
`x t = xStar` for all `t ≥ t₀ + T_M`. -/
@[expose]
def IsFixedTimeSettling (x : ℝ → E) (xStar : E) (t₀ T_M : ℝ) : Prop :=
  ∀ t, t₀ + T_M ≤ t → x t = xStar

/-- Definitional unfolding of `ODE.IsFixedTimeSettling`. -/
theorem isFixedTimeSettling_def (x : ℝ → E) (xStar : E) (t₀ T_M : ℝ) :
    IsFixedTimeSettling x xStar t₀ T_M = (∀ t, t₀ + T_M ≤ t → x t = xStar) := rfl

/-- Characterization of `ODE.IsFixedTimeSettling`. -/
theorem isFixedTimeSettling_iff {x : ℝ → E} {xStar : E} {t₀ T_M : ℝ} :
    IsFixedTimeSettling x xStar t₀ T_M ↔ ∀ t, t₀ + T_M ≤ t → x t = xStar := Iff.rfl

/-- Increasing the settling horizon preserves `ODE.IsFixedTimeSettling`. -/
theorem IsFixedTimeSettling.mono_time {x : ℝ → E} {xStar : E} {t₀ T₁ T₂ : ℝ}
    (h : IsFixedTimeSettling x xStar t₀ T₁) (hle : T₁ ≤ T₂) :
    IsFixedTimeSettling x xStar t₀ T₂ := fun t ht ↦ h t (by linarith)

end SettlingPredicate

section GlobalFixedTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Global fixed-time stability on `X` at `xStar` with uniform settling bound `T_M`: `0 < T_M`,
Lyapunov stability on `X`, and every global forward ODE solution on `[0, ∞)` inside `X` reaches
and remains at `xStar` for all `t ≥ T_M`. -/
@[expose]
def IsGloballyFixedTimeStableWithinOn (v : E → E) (X : Set E) (xStar : E) (T_M : ℝ) : Prop :=
  0 < T_M ∧ IsLyapunovStableOn v X xStar ∧
    ∀ x₀ ∈ X, ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x → IsFixedTimeSettling x xStar 0 T_M

/-- Definitional unfolding of `ODE.IsGloballyFixedTimeStableWithinOn`. -/
theorem isGloballyFixedTimeStableWithinOn_def (v : E → E) (X : Set E) (xStar : E) (T_M : ℝ) :
    IsGloballyFixedTimeStableWithinOn v X xStar T_M = (0 < T_M ∧ IsLyapunovStableOn v X xStar ∧
      ∀ x₀ ∈ X, ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
        IsFixedTimeSettling x xStar 0 T_M) := rfl

/-- Characterization of `ODE.IsGloballyFixedTimeStableWithinOn`. -/
theorem isGloballyFixedTimeStableWithinOn_iff {v : E → E} {X : Set E} {xStar : E} {T_M : ℝ} :
    IsGloballyFixedTimeStableWithinOn v X xStar T_M ↔ 0 < T_M ∧ IsLyapunovStableOn v X xStar ∧
      ∀ x₀ ∈ X, ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
        IsFixedTimeSettling x xStar 0 T_M := Iff.rfl

/-- Global fixed-time stability implies asymptotic stability on `X`. -/
theorem IsGloballyFixedTimeStableWithinOn.isAsympStableOn {v : E → E} {X : Set E}
    {xStar : E} {T_M : ℝ}
    (h : IsGloballyFixedTimeStableWithinOn v X xStar T_M) : IsAsympStableOn v X xStar := by
  refine ⟨h.2.1, 1, zero_lt_one, fun x₀ hx₀ _ x hx ↦ ?_⟩
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop T_M).mono fun t ht ↦
    (h.2.2 x₀ hx₀ x hx t (by linarith)).symm)

end GlobalFixedTime

/-! ## 2. Polyakov Scalar Comparison and Normed-Space Lyapunov Theorem -/

section PolyakovComparison

/-- Auxiliary `ContDiffAt` composition helper for `(V s + ε) ^ p` when `V s + ε > 0`. -/
private lemma acOnInterval_add_const_rpow {V : ℝ → ℝ} {a b ε p : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hV_nn : ∀ s ∈ Icc a b, 0 ≤ V s) (hV_ac : IsAbsolutelyContinuousOn V a b) :
    AbsolutelyContinuousOnInterval (fun s ↦ (V s + ε) ^ p) a b := by
  have hadd : AbsolutelyContinuousOnInterval (fun s ↦ V s + ε) a b :=
    (hV_ac.absolutelyContinuousOnInterval hab).add
      (LipschitzWith.const ε).lipschitzOnWith.absolutelyContinuousOnInterval
  exact hadd.comp_of_contDiffAt (φ := fun u : ℝ ↦ u ^ p) fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸
    (Real.contDiffAt_rpow_const (Or.inl (add_pos_of_nonneg_of_pos
      (hV_nn s (uIcc_of_le hab ▸ hs)) hε).ne'))

/-- Auxiliary blowup helper: `(a * (s - t₀)) ^ (-γ) → +∞` as `s ↘ t₀` for `a, γ > 0`. -/
private lemma tendsto_mul_sub_rpow_neg {a γ t₀ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    Tendsto (fun s : ℝ ↦ (a * (s - t₀)) ^ (-γ)) (𝓝[>] t₀) atTop := by
  have hmul : Tendsto (fun s : ℝ ↦ a * (s - t₀)) (𝓝[>] t₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousAt (fun s : ℝ ↦ a * (s - t₀)) t₀ := by fun_prop
      simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t₀))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos ha (sub_pos.mpr (mem_Ioi.mp hs))
  have hpow : Tendsto (fun u : ℝ ↦ u ^ γ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun x : ℝ ↦ x ^ γ) 0 :=
        continuousAt_rpow_const 0 γ (Or.inr hγ.le)
      simpa [zero_rpow hγ.ne'] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact rpow_pos_of_pos (mem_Ioi.mp hu) γ
  refine (tendsto_inv_nhdsGT_zero.comp (hpow.comp hmul)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (rpow_neg (mul_pos ha (sub_pos.mpr (mem_Ioi.mp hs))).le γ).symm

/-- **Sublinear finite-time decay for absolutely continuous curves**: if `V` is nonnegative and
absolutely continuous on `[a, b]` (`a ≤ b`) and `deriv V t ≤ -ρ * V t ^ β` almost everywhere on
`[a, b]` with `0 < ρ` and `0 < β < 1`, then `V` is nonincreasing on `[a, b]` and satisfies
`V t ^ (1 - β) ≤ max (V a ^ (1 - β) - ρ * (1 - β) * (t - a)) 0`. -/
theorem rpow_le_sub_of_ac_deriv_le {V : ℝ → ℝ} {a b ρ β : ℝ} (hab : a ≤ b) (hρ : 0 < ρ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hV_nn : ∀ t ∈ Icc a b, 0 ≤ V t)
    (hV_ac : IsAbsolutelyContinuousOn V a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b), deriv V t ≤ -ρ * (V t) ^ β) :
    AntitoneOn V (Icc a b) ∧ ∀ t ∈ Icc a b,
      (V t) ^ (1 - β) ≤ max ((V a) ^ (1 - β) - ρ * (1 - β) * (t - a)) 0 := by
  have hanti : AntitoneOn V (Icc a b) := by
    intro t₁ ht₁ t₂ ht₂ h12
    have hsub12 : Icc t₁ t₂ ⊆ Icc a b := Icc_subset_Icc ht₁.1 ht₂.2
    refine antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos h12
      (hV_ac.mono ht₁.1 h12 ht₂.2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub12 hderiv] with t ht hle
    exact hle.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le)
      (rpow_nonneg (hV_nn t (hsub12 ht)) β))
  refine ⟨hanti, fun t ht ↦ ?_⟩
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  rcases eq_or_lt_of_le (hV_nn t ht) with hVt0 | hVt_pos
  · rw [← hVt0, Real.zero_rpow (sub_pos.mpr hβ1).ne']
    exact le_max_right _ _
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hε_bound : ∀ ε > 0, (V t + ε) ^ (1 - β) ≤ (V a + ε) ^ (1 - β) -
      ρ * (1 - β) * (V t / (V t + ε)) ^ β * (t - a) := by
    intro ε hε
    let W : ℝ → ℝ := fun s ↦ (V s + ε) ^ (1 - β)
    have hW_ac : AbsolutelyContinuousOnInterval W a t :=
      acOnInterval_add_const_rpow ht.1 hε (fun s hs ↦ hV_nn s (hsub hs))
        (hV_ac.mono le_rfl ht.1 ht.2)
    have hae_V : ∀ᵐ s ∂volume.restrict (Icc a t), HasDerivAt V (deriv V s) s :=
      ae_restrict_of_ae_restrict_of_subset hsub (hV_ac.ae_hasDerivAt_deriv hab)
    have hae_ineq := ae_restrict_of_ae_restrict_of_subset hsub hderiv
    have hW_deriv : ∀ᵐ s ∂volume.restrict (Icc a t),
        deriv W s ≤ -ρ * (1 - β) * (V t / (V t + ε)) ^ β := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_V, hae_ineq] with s hs hdV hineq
      have hs_ab : s ∈ Icc a b := hsub hs
      have hVε_pos : 0 < V s + ε := add_pos_of_nonneg_of_pos (hV_nn s hs_ab) hε
      have hdW : HasDerivAt W ((1 - β) * (V s + ε) ^ (1 - β - 1) * deriv V s) s :=
        ((hdV.add_const ε).rpow_const (p := 1 - β) (Or.inl hVε_pos.ne')).congr_deriv (by ring)
      rw [hdW.deriv, show 1 - β - 1 = -β by ring]
      have hVst : V t ≤ V s := hanti hs_ab ht hs.2
      have hfrac_le : V t / (V t + ε) ≤ V s / (V s + ε) := by
        rw [div_le_div_iff₀ (add_pos hVt_pos hε) hVε_pos]; nlinarith
      have hpow_le : (V t / (V t + ε)) ^ β ≤ (V s / (V s + ε)) ^ β :=
        rpow_le_rpow (div_nonneg hVt_pos.le (add_pos hVt_pos hε).le) hfrac_le hβ0.le
      have hrpow_id : (V s + ε) ^ (-β) * (V s) ^ β = (V s / (V s + ε)) ^ β := by
        rw [Real.div_rpow (hV_nn s hs_ab) hVε_pos.le, div_eq_mul_inv,
          ← Real.rpow_neg hVε_pos.le, mul_comm]
      have hstep1 : (1 - β) * (V s + ε) ^ (-β) * deriv V s ≤
          (1 - β) * (V s + ε) ^ (-β) * (-ρ * (V s) ^ β) :=
        mul_le_mul_of_nonneg_left hineq (mul_nonneg h1β.le (rpow_nonneg hVε_pos.le _))
      have hneg : -ρ * (1 - β) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le) h1β.le
      calc (1 - β) * (V s + ε) ^ (-β) * deriv V s
          ≤ (1 - β) * (V s + ε) ^ (-β) * (-ρ * (V s) ^ β) := hstep1
        _ = -ρ * (1 - β) * ((V s + ε) ^ (-β) * (V s) ^ β) := by ring
        _ = -ρ * (1 - β) * (V s / (V s + ε)) ^ β := by rw [hrpow_id]
        _ ≤ -ρ * (1 - β) * (V t / (V t + ε)) ^ β := mul_le_mul_of_nonpos_left hpow_le hneg
    have hint_le : W t - W a ≤ ∫ _s in a..t, -ρ * (1 - β) * (V t / (V t + ε)) ^ β := by
      rw [← hW_ac.integral_deriv_eq_sub]
      exact intervalIntegral.integral_mono_ae_restrict ht.1 hW_ac.intervalIntegrable_deriv
        intervalIntegrable_const hW_deriv
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    dsimp only [W] at hint_le
    linarith
  have htend_lhs : Tendsto (fun ε : ℝ ↦ (V t + ε) ^ (1 - β)) (𝓝[>] 0)
      (𝓝 ((V t) ^ (1 - β))) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ (V t + ε) ^ (1 - β)) 0 :=
      ContinuousAt.rpow (continuousAt_const.add continuousAt_id) continuousAt_const
        (Or.inl (by simpa using hVt_pos.ne'))
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have htend_rhs : Tendsto (fun ε : ℝ ↦ (V a + ε) ^ (1 - β) -
      ρ * (1 - β) * (V t / (V t + ε)) ^ β * (t - a)) (𝓝[>] 0)
      (𝓝 ((V a) ^ (1 - β) - ρ * (1 - β) * (t - a))) := by
    have hVa_pos : 0 < V a := lt_of_lt_of_le hVt_pos (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
    have h1 : ContinuousAt (fun ε : ℝ ↦ (V a + ε) ^ (1 - β)) 0 :=
      ContinuousAt.rpow (continuousAt_const.add continuousAt_id) continuousAt_const
        (Or.inl (by simpa using hVa_pos.ne'))
    have h2 : ContinuousAt (fun ε : ℝ ↦ (V t / (V t + ε)) ^ β) 0 := by
      have hd : ContinuousAt (fun ε : ℝ ↦ V t / (V t + ε)) 0 :=
        ContinuousAt.div continuousAt_const (continuousAt_const.add continuousAt_id) (by linarith)
      exact ContinuousAt.rpow hd continuousAt_const
        (Or.inl (by rw [add_zero, div_self hVt_pos.ne']; exact one_ne_zero))
    have h3 : ContinuousAt (fun ε : ℝ ↦ ρ * (1 - β) * (V t / (V t + ε)) ^ β * (t - a)) 0 :=
      (continuousAt_const.mul h2).mul continuousAt_const
    have htot : Tendsto (fun ε : ℝ ↦ (V a + ε) ^ (1 - β) -
        ρ * (1 - β) * (V t / (V t + ε)) ^ β * (t - a)) (𝓝[>] 0)
        (𝓝 ((V a) ^ (1 - β) - ρ * (1 - β) * (V t / (V t + 0)) ^ β * (t - a))) := by
      simpa using (h1.fun_sub h3).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [div_self hVt_pos.ne'] using htot
  have hlim := le_of_tendsto_of_tendsto htend_lhs htend_rhs
    (eventually_nhdsWithin_of_forall fun ε hε ↦ hε_bound ε hε)
  exact hlim.trans (le_max_left _ _)

/-- **Finite-time settling for sublinear AC dissipation**: under the hypotheses of
`ODE.rpow_le_sub_of_ac_deriv_le`, `V t = 0` for every `t ∈ [a, b]` with
`t ≥ a + (V a) ^ (1 - β) / (ρ * (1 - β))`. -/
theorem eq_zero_of_ac_deriv_le_neg_rpow {V : ℝ → ℝ} {a b ρ β : ℝ} (hab : a ≤ b) (hρ : 0 < ρ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hV_nn : ∀ t ∈ Icc a b, 0 ≤ V t)
    (hV_ac : IsAbsolutelyContinuousOn V a b)
    (hderiv : ∀ᵐ t ∂volume.restrict (Icc a b), deriv V t ≤ -ρ * (V t) ^ β)
    {t : ℝ} (ht : t ∈ Icc a b) (ht_ge : a + (V a) ^ (1 - β) / (ρ * (1 - β)) ≤ t) :
    V t = 0 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hpow_le := (rpow_le_sub_of_ac_deriv_le hab hρ hβ0 hβ1 hV_nn hV_ac hderiv).2 t ht
  have hdiff_nonpos : (V a) ^ (1 - β) - ρ * (1 - β) * (t - a) ≤ 0 := by
    have hmul : (V a) ^ (1 - β) ≤ ρ * (1 - β) * (t - a) :=
      ((div_le_iff₀ (mul_pos hρ h1β)).mp (by linarith)).trans_eq (mul_comm _ _)
    linarith
  rw [max_eq_right hdiff_nonpos] at hpow_le
  exact (rpow_eq_zero (hV_nn t ht) h1β.ne').mp
    (le_antisymm hpow_le (rpow_nonneg (hV_nn t ht) _))

/-- **Superlinear uniform unit contraction for AC curves**: if `V` is locally absolutely
continuous on every `[t₀, T]` (`T ≥ t₀`) and `deriv V t ≤ -ρ * (V t) ^ β` almost everywhere on
`[t₀, ∞)` with `ρ > 0`, `β > 1`, then for every `t > t₀`,
`V t ≤ (ρ * (β - 1) * (t - t₀)) ^ (-(β - 1)⁻¹)`; in particular `V (t₀ + 1 / (ρ * (β - 1))) ≤ 1`. -/
theorem le_rpow_of_ac_deriv_le_neg_rpow {V : ℝ → ℝ} {t₀ ρ β : ℝ} (hρ : 0 < ρ) (hβ : 1 < β)
    (hV_ac : ∀ T ≥ t₀, IsAbsolutelyContinuousOn V t₀ T)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici t₀), deriv V t ≤ -ρ * (V t) ^ β) :
    (∀ t > t₀, V t ≤ (ρ * (β - 1) * (t - t₀)) ^ (-(β - 1)⁻¹)) ∧
      V (t₀ + 1 / (ρ * (β - 1))) ≤ 1 := by
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  let a : ℝ := ρ * (β - 1)
  have ha_pos : 0 < a := mul_pos hρ hβ1
  let γ : ℝ := (β - 1)⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr hβ1
  have hbound : ∀ t > t₀, V t ≤ (a * (t - t₀)) ^ (-γ) := by
    intro t ht
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let B : ℝ → ℝ := fun s ↦ (a * (s - t₀)) ^ (-γ) + ε
    have hV_cont : ContinuousOn V (Icc t₀ t) := (hV_ac t ht.le).continuousOn ht.le
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hV_cont
    have hev_Ioo : ∀ᶠ s in 𝓝[>] t₀, s ∈ Ioo t₀ t := Ioo_mem_nhdsGT ht
    obtain ⟨s₀, hs₀_Ioo, hs₀_ge⟩ :=
      (hev_Ioo.and
        ((tendsto_mul_sub_rpow_neg ha_pos hγ_pos).eventually (eventually_ge_atTop M))).exists
    have hs₀_le : V s₀ ≤ B s₀ :=
      le_add_of_le_of_nonneg ((hM ⟨s₀, Ioo_subset_Icc_self hs₀_Ioo, rfl⟩).trans hs₀_ge) hε.le
    by_contra hnot
    push Not at hnot
    let D : ℝ → ℝ := fun s ↦ V s - B s
    have hB_cd : ∀ s ∈ Icc s₀ t, HasDerivAt B (-ρ * (a * (s - t₀)) ^ (-γ - 1)) s := fun s hs ↦ by
      have hau : 0 < a * (s - t₀) := mul_pos ha_pos (sub_pos.mpr (hs₀_Ioo.1.trans_le hs.1))
      have hlin : HasDerivAt (fun r : ℝ ↦ a * (r - t₀)) a s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).sub_const t₀).const_mul a
      refine ((hlin.rpow_const (p := -γ) (Or.inl hau.ne')).add_const ε).congr_deriv ?_
      dsimp only [a, γ]; field_simp [hβ1.ne']
    have hB_ac : IsAbsolutelyContinuousOn B s₀ t := by
      refine ⟨fun s ↦ -ρ * (a * (s - t₀)) ^ (-γ - 1), ?_, fun s hs ↦ ?_⟩
      · have hcont : ContinuousOn (fun s ↦ -ρ * (a * (s - t₀)) ^ (-γ - 1)) (Icc s₀ t) :=
          continuousOn_const.mul ((continuousOn_const.mul
            (continuousOn_id.sub continuousOn_const)).rpow_const
            fun r hr ↦ Or.inl (mul_pos ha_pos (sub_pos.mpr (hs₀_Ioo.1.trans_le hr.1))).ne')
        rw [← uIcc_of_le hs₀_Ioo.2.le] at hcont
        exact hcont.intervalIntegrable
      · have hsub_s : Icc s₀ s ⊆ Icc s₀ t := Icc_subset_Icc_right hs.2
        have hcont : ContinuousOn (fun r ↦ -ρ * (a * (r - t₀)) ^ (-γ - 1)) (uIcc s₀ s) := by
          rw [uIcc_of_le hs.1]
          exact continuousOn_const.mul ((continuousOn_const.mul
            (continuousOn_id.sub continuousOn_const)).rpow_const
            fun r hr ↦ Or.inl (mul_pos ha_pos (sub_pos.mpr (hs₀_Ioo.1.trans_le hr.1))).ne')
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
          ((continuousOn_of_forall_continuousAt fun r hr ↦ (hB_cd r hr).continuousAt).mono hsub_s)
          (fun r hr ↦ hB_cd r (hsub_s (Ioo_subset_Icc_self hr))) hcont.intervalIntegrable
        linarith
    have hD_ac : IsAbsolutelyContinuousOn D s₀ t :=
      isAbsolutelyContinuousOn_sub ((hV_ac t ht.le).mono hs₀_Ioo.1.le hs₀_Ioo.2.le le_rfl) hB_ac
    have hD_cont : ContinuousOn D (Icc s₀ t) := hD_ac.continuousOn hs₀_Ioo.2.le
    let S : Set ℝ := {s ∈ Icc s₀ t | D s ≤ 0}
    have hS_closed : IsClosed S := hD_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let sstar : ℝ := sSup S
    have hsstar_mem : sstar ∈ S :=
      hS_closed.csSup_mem ⟨s₀, left_mem_Icc.mpr hs₀_Ioo.2.le, sub_nonpos.mpr hs₀_le⟩
        ⟨t, fun _ hs ↦ hs.1.2⟩
    have hsstar_lt : sstar < t := lt_of_le_of_ne hsstar_mem.1.2 fun hEq ↦ by
      linarith [show D t ≤ 0 from hEq ▸ hsstar_mem.2, show 0 < D t from sub_pos.mpr hnot]
    have hsub_star : Icc sstar t ⊆ Icc t₀ t := Icc_subset_Icc_left
      (hs₀_Ioo.1.le.trans hsstar_mem.1.1)
    have hsub_ici : Icc sstar t ⊆ Ici t₀ := fun _ hr ↦ (hsub_star hr).1
    have hae_V : ∀ᵐ s ∂volume.restrict (Icc sstar t), HasDerivAt V (deriv V s) s :=
      ae_restrict_of_ae_restrict_of_subset hsub_star ((hV_ac t ht.le).ae_hasDerivAt_deriv ht.le)
    have hae_ineq := ae_restrict_of_ae_restrict_of_subset hsub_ici hderiv
    have hD_deriv_nonpos : ∀ᵐ s ∂volume.restrict (Icc sstar t), deriv D s ≤ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_V, hae_ineq] with s hs hdV hineq
      have hs_Icc : s ∈ Icc s₀ t := ⟨hsstar_mem.1.1.trans hs.1, hs.2⟩
      have hdD : HasDerivAt D (deriv V s - (-ρ * (a * (s - t₀)) ^ (-γ - 1))) s :=
        hdV.sub (hB_cd s hs_Icc)
      rw [hdD.deriv]
      have hB_le : B s ≤ V s := by
        rcases eq_or_lt_of_le hs.1 with rfl | hgt
        · have hge : 0 ≤ D sstar := by
            have hcont_at : ContinuousWithinAt D (Ioc sstar t) sstar :=
              (hD_cont sstar hsstar_mem.1).mono fun r hr ↦ ⟨hsstar_mem.1.1.trans hr.1.le, hr.2⟩
            have hne : (𝓝[Ioc sstar t] sstar).NeBot := by
              rw [nhdsWithin_Ioc_eq_nhdsGT hsstar_lt]; infer_instance
            refine ge_of_tendsto hcont_at (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
            by_contra hlt0; push Not at hlt0
            exact hr.1.not_ge (le_csSup ⟨t, fun _ u ↦ u.1.2⟩
              ⟨⟨hsstar_mem.1.1.trans hr.1.le, hr.2⟩, hlt0.le⟩)
          dsimp only [D] at hge; linarith
        · by_contra hle; push Not at hle
          exact hgt.not_ge (le_csSup ⟨t, fun _ hr ↦ hr.1.2⟩ ⟨hs_Icc, sub_nonpos.mpr hle.le⟩)
      have hau : 0 < a * (s - t₀) := mul_pos ha_pos (sub_pos.mpr (hs₀_Ioo.1.trans_le hs_Icc.1))
      have hterm_pos : 0 < (a * (s - t₀)) ^ (-γ) := rpow_pos_of_pos hau (-γ)
      have hrpow_lt : ((a * (s - t₀)) ^ (-γ)) ^ β < (V s) ^ β :=
        rpow_lt_rpow hterm_pos.le (by dsimp only [B] at hB_le; linarith) hβ_pos
      have hexp : (-γ) * β = -γ - 1 := by
        dsimp only [γ]; field_simp [hβ1.ne']; ring
      have hcomb : ((a * (s - t₀)) ^ (-γ)) ^ β = (a * (s - t₀)) ^ (-γ - 1) := by
        rw [← rpow_mul hau.le, hexp]
      nlinarith [mul_lt_mul_of_pos_left hrpow_lt hρ]
    have hD_le : D t ≤ D sstar :=
      antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hsstar_lt.le
        (hD_ac.mono hsstar_mem.1.1 hsstar_lt.le le_rfl) hD_deriv_nonpos
    linarith [hsstar_mem.2, show 0 < D t from sub_pos.mpr hnot]
  refine ⟨hbound, ?_⟩
  have ht2 : t₀ < t₀ + 1 / a := lt_add_of_pos_right t₀ (one_div_pos.mpr ha_pos)
  have hspec := hbound (t₀ + 1 / a) ht2
  have heval : ρ * (β - 1) * (t₀ + 1 / a - t₀) = 1 := by
    change a * (t₀ + 1 / a - t₀) = 1
    rw [add_sub_cancel_left, mul_one_div_cancel ha_pos.ne']
  calc V (t₀ + 1 / (ρ * (β - 1))) = V (t₀ + 1 / a) := rfl
    _ ≤ (ρ * (β - 1) * (t₀ + 1 / a - t₀)) ^ (-(β - 1)⁻¹) := hspec
    _ = (1 : ℝ) ^ (-(β - 1)⁻¹) := by rw [heval]
    _ = 1 := Real.one_rpow _

/-- **Scalar Polyakov fixed-time settling for absolutely continuous curves**: if `V` is nonnegative
on `[t₀, ∞)`, absolutely continuous on every `[t₀, T]` (`T ≥ t₀`), and obeys
`deriv V t ≤ -ρ₁ * V t ^ β₁ - ρ₂ * V t ^ β₂` almost everywhere on `[t₀, ∞)` with
`ρ₁, ρ₂ > 0`, `0 < β₁ < 1`, `β₂ > 1`, then `V t = 0` for all
`t ≥ t₀ + 1 / (ρ₁ * (1 - β₁)) + 1 / (ρ₂ * (β₂ - 1))`. -/
theorem eq_zero_of_ac_deriv_le_two_power_polyakov {V : ℝ → ℝ} {t₀ ρ₁ ρ₂ β₁ β₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ < 1) (hβ₂ : 1 < β₂)
    (hV_nn : ∀ t ≥ t₀, 0 ≤ V t) (hV_ac : ∀ T ≥ t₀, IsAbsolutelyContinuousOn V t₀ T)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici t₀),
      deriv V t ≤ -ρ₁ * (V t) ^ β₁ - ρ₂ * (V t) ^ β₂) :
    ∀ t ≥ t₀ + 1 / (ρ₁ * (1 - β₁)) + 1 / (ρ₂ * (β₂ - 1)), V t = 0 := by
  let T₂ : ℝ := 1 / (ρ₂ * (β₂ - 1))
  let T₁ : ℝ := 1 / (ρ₁ * (1 - β₁))
  have hT₂_pos : 0 < T₂ := one_div_pos.mpr (mul_pos hρ₂ (sub_pos.mpr hβ₂))
  have hT₁_pos : 0 < T₁ := one_div_pos.mpr (mul_pos hρ₁ (sub_pos.mpr hβ₁1))
  have hderiv_super : ∀ᵐ t ∂volume.restrict (Ici t₀), deriv V t ≤ -ρ₂ * (V t) ^ β₂ := by
    filter_upwards [ae_restrict_mem measurableSet_Ici, hderiv] with t ht hle
    have hterm_nn : 0 ≤ ρ₁ * (V t) ^ β₁ := mul_nonneg hρ₁.le (rpow_nonneg (hV_nn t ht) β₁)
    linarith
  have hV_t₂ : V (t₀ + T₂) ≤ 1 :=
    (le_rpow_of_ac_deriv_le_neg_rpow hρ₂ hβ₂ hV_ac hderiv_super).2
  intro t ht
  have ht₂_le : t₀ + T₂ ≤ t := by dsimp only [T₁, T₂] at ht ⊢; linarith
  have hsub : Icc (t₀ + T₂) t ⊆ Ici t₀ := fun _ hs ↦ le_trans (by linarith) hs.1
  have hderiv_sub : ∀ᵐ s ∂volume.restrict (Icc (t₀ + T₂) t), deriv V s ≤ -ρ₁ * (V s) ^ β₁ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset hsub hderiv] with s hs hle
    have hterm_nn : 0 ≤ ρ₂ * (V s) ^ β₂ := mul_nonneg hρ₂.le (rpow_nonneg (hV_nn s (hsub hs)) β₂)
    linarith
  have hpow_le_one : (V (t₀ + T₂)) ^ (1 - β₁) ≤ 1 :=
    rpow_le_one (hV_nn (t₀ + T₂) (by linarith)) hV_t₂ (sub_pos.mpr hβ₁1).le
  have hdiv_le : (V (t₀ + T₂)) ^ (1 - β₁) / (ρ₁ * (1 - β₁)) ≤ T₁ := by
    dsimp only [T₁]
    exact div_le_div_of_nonneg_right hpow_le_one (mul_pos hρ₁ (sub_pos.mpr hβ₁1)).le
  exact eq_zero_of_ac_deriv_le_neg_rpow ht₂_le hρ₁ hβ₁0 hβ₁1
    (fun s hs ↦ hV_nn s (hsub hs))
    ((hV_ac t (ht₂_le.trans' (by linarith))).mono (by linarith) ht₂_le le_rfl)
    hderiv_sub ⟨ht₂_le, le_rfl⟩ (by dsimp only [T₁, T₂] at ht hdiv_le ⊢; linarith)

/-- Helper: right-derivative sublinear finite-time decay for continuous functions. -/
private lemma eq_zero_of_hasDerivWithinAt_le_neg_rpow {V V' : ℝ → ℝ} {a b ρ β : ℝ}
    (hρ : 0 < ρ) (hβ1 : β < 1)
    (hV_nn : ∀ t ∈ Icc a b, 0 ≤ V t) (hV_cont : ContinuousOn V (Icc a b))
    (hV_rderiv : ∀ t ∈ Ico a b, HasDerivWithinAt V (V' t) (Ici t) t)
    (hderiv : ∀ t ∈ Ico a b, V' t ≤ -ρ * (V t) ^ β)
    {t : ℝ} (ht : t ∈ Icc a b) (ht_ge : a + (V a) ^ (1 - β) / (ρ * (1 - β)) ≤ t) :
    V t = 0 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hanti : AntitoneOn V (Icc a b) :=
    Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc a b) hV_cont
      (countable_singleton b) fun s hs ↦ by
        have hs_Ico : s ∈ Ico a b := ⟨hs.1.1, lt_of_le_of_ne hs.1.2 hs.2⟩
        have hd_le : V' s ≤ 0 :=
          (hderiv s hs_Ico).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ.le)
            (rpow_nonneg (hV_nn s hs.1) β))
        rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp
          ((hV_rderiv s hs_Ico).mono Ioi_subset_Ici_self)).2]
        exact EReal.coe_le_coe_iff.mpr hd_le
  by_contra hVt_ne
  have hVt_pos : 0 < V t := lt_of_le_of_ne (hV_nn t ht) (Ne.symm hVt_ne)
  have hVs_pos : ∀ s ∈ Icc a t, 0 < V s := fun s hs ↦
    lt_of_lt_of_le hVt_pos (hanti ⟨hs.1, hs.2.trans ht.2⟩ ht hs.2)
  let W : ℝ → ℝ := fun s ↦ (V s) ^ (1 - β) + ρ * (1 - β) * s
  have hW_cont : ContinuousOn W (Icc a t) := by
    refine ContinuousOn.add (ContinuousOn.rpow_const (hV_cont.mono (Icc_subset_Icc_right ht.2))
      fun s hs ↦ Or.inl (hVs_pos s hs).ne') (continuousOn_const.mul continuousOn_id)
  have hW_anti : AntitoneOn W (Icc a t) :=
    Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc a t) hW_cont
      (countable_singleton t) fun s hs ↦ by
        have hs_lt : s < t := lt_of_le_of_ne hs.1.2 hs.2
        have hs_Ico : s ∈ Ico a b := ⟨hs.1.1, hs_lt.trans_le ht.2⟩
        have hs_pos : 0 < V s := hVs_pos s hs.1
        have hdV := hV_rderiv s hs_Ico
        have hd_pow : HasDerivWithinAt (fun r ↦ (V r) ^ (1 - β))
            ((1 - β) * (V s) ^ (1 - β - 1) * V' s) (Ici s) s :=
          ((Real.hasDerivAt_rpow_const (p := 1 - β) (Or.inl hs_pos.ne')).comp_hasDerivWithinAt s
            hdV).congr_deriv (by ring)
        have hdW : HasDerivWithinAt W ((1 - β) * (V s) ^ (-β) * V' s + ρ * (1 - β)) (Ici s) s := by
          rw [show -β = 1 - β - 1 by ring]
          have hlin : HasDerivWithinAt (fun r : ℝ ↦ ρ * (1 - β) * r) (ρ * (1 - β)) (Ici s) s := by
            simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (ρ * (1 - β))).hasDerivWithinAt
          exact hd_pow.add hlin
        have hpow_neg_mul : (V s) ^ (-β) * (V s) ^ β = 1 := by
          rw [← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero]
        have hW'_le : (1 - β) * (V s) ^ (-β) * V' s + ρ * (1 - β) ≤ 0 := by
          have h1 : (1 - β) * (V s) ^ (-β) * V' s ≤
              (1 - β) * (V s) ^ (-β) * (-ρ * (V s) ^ β) :=
            mul_le_mul_of_nonneg_left (hderiv s hs_Ico)
              (mul_nonneg h1β.le (rpow_nonneg hs_pos.le _))
          have h2 : (1 - β) * (V s) ^ (-β) * (-ρ * (V s) ^ β) = -ρ * (1 - β) := by
            calc (1 - β) * (V s) ^ (-β) * (-ρ * (V s) ^ β)
                = -ρ * (1 - β) * ((V s) ^ (-β) * (V s) ^ β) := by ring
              _ = -ρ * (1 - β) := by rw [hpow_neg_mul, mul_one]
          linarith
        rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp (hdW.mono Ioi_subset_Ici_self)).2]
        exact EReal.coe_le_coe_iff.mpr hW'_le
  have hWt : W t ≤ W a := hW_anti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  dsimp only [W] at hWt
  have hmul : (V a) ^ (1 - β) ≤ ρ * (1 - β) * (t - a) :=
    ((div_le_iff₀ (mul_pos hρ h1β)).mp (by linarith)).trans_eq (mul_comm _ _)
  linarith [rpow_pos_of_pos hVt_pos (1 - β)]

/-- Helper: right-derivative superlinear uniform unit contraction for continuous functions. -/
private lemma le_rpow_of_hasDerivWithinAt_le_neg_rpow {V V' : ℝ → ℝ} {t₀ ρ β : ℝ}
    (hρ : 0 < ρ) (hβ : 1 < β)
    (hV_cont : ContinuousOn V (Ici t₀))
    (hV_rderiv : ∀ t ≥ t₀, HasDerivWithinAt V (V' t) (Ici t) t)
    (hderiv : ∀ t ≥ t₀, V' t ≤ -ρ * (V t) ^ β) :
    V (t₀ + 1 / (ρ * (β - 1))) ≤ 1 := by
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  let a : ℝ := ρ * (β - 1)
  have ha_pos : 0 < a := mul_pos hρ hβ1
  let γ : ℝ := (β - 1)⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr hβ1
  let t : ℝ := t₀ + 1 / a
  have ht : t₀ < t := lt_add_of_pos_right t₀ (one_div_pos.mpr ha_pos)
  suffices hbound : V t ≤ (a * (t - t₀)) ^ (-γ) by
    have heval : a * (t - t₀) = 1 := by
      dsimp only [t]; rw [add_sub_cancel_left, mul_one_div_cancel ha_pos.ne']
    rwa [heval, Real.one_rpow] at hbound
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let B : ℝ → ℝ := fun s ↦ (a * (s - t₀)) ^ (-γ) + ε
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hV_cont.mono Icc_subset_Ici_self)
  have hev_Ioo : ∀ᶠ s in 𝓝[>] t₀, s ∈ Ioo t₀ t := Ioo_mem_nhdsGT ht
  obtain ⟨s₀, hs₀_Ioo, hs₀_ge⟩ :=
    (hev_Ioo.and
      ((tendsto_mul_sub_rpow_neg ha_pos hγ_pos).eventually (eventually_ge_atTop M))).exists
  have hs₀_le : V s₀ ≤ B s₀ :=
    le_add_of_le_of_nonneg ((hM ⟨s₀, Ioo_subset_Icc_self hs₀_Ioo, rfl⟩).trans hs₀_ge) hε.le
  by_contra hnot
  push Not at hnot
  let D : ℝ → ℝ := fun s ↦ V s - B s
  have hB_cd : ∀ s ∈ Icc s₀ t, HasDerivAt B (-ρ * (a * (s - t₀)) ^ (-γ - 1)) s := fun s hs ↦ by
    have hau : 0 < a * (s - t₀) := mul_pos ha_pos (sub_pos.mpr (hs₀_Ioo.1.trans_le hs.1))
    have hlin : HasDerivAt (fun r : ℝ ↦ a * (r - t₀)) a s := by
      simpa only [mul_one] using ((hasDerivAt_id' s).sub_const t₀).const_mul a
    refine ((hlin.rpow_const (p := -γ) (Or.inl hau.ne')).add_const ε).congr_deriv ?_
    dsimp only [a, γ]; field_simp [hβ1.ne']
  have hB_cont : ContinuousOn B (Icc s₀ t) :=
    ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).rpow_const
      fun r (hr : r ∈ Icc s₀ t) ↦
        Or.inl (mul_pos ha_pos (sub_pos.mpr (hs₀_Ioo.1.trans_le hr.1))).ne').add
      continuousOn_const
  have hD_cont : ContinuousOn D (Icc s₀ t) :=
    (hV_cont.mono fun _ (hr : _ ∈ Icc s₀ t) ↦ hs₀_Ioo.1.le.trans hr.1).sub hB_cont
  let S : Set ℝ := {s ∈ Icc s₀ t | D s ≤ 0}
  have hS_closed : IsClosed S := hD_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let sstar : ℝ := sSup S
  have hsstar_mem : sstar ∈ S :=
    hS_closed.csSup_mem ⟨s₀, left_mem_Icc.mpr hs₀_Ioo.2.le, sub_nonpos.mpr hs₀_le⟩
      ⟨t, fun _ hs ↦ hs.1.2⟩
  have hsstar_lt : sstar < t := lt_of_le_of_ne hsstar_mem.1.2 fun hEq ↦ by
    linarith [show D t ≤ 0 from hEq ▸ hsstar_mem.2, show 0 < D t from sub_pos.mpr hnot]
  have hD_anti : AntitoneOn D (Icc sstar t) :=
    Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc sstar t)
      (hD_cont.mono (Icc_subset_Icc_left hsstar_mem.1.1)) (countable_singleton t) fun s hs ↦ by
        have hs_Icc : s ∈ Icc s₀ t := ⟨hsstar_mem.1.1.trans hs.1.1, hs.1.2⟩
        have hs_ici : t₀ ≤ s := hs₀_Ioo.1.le.trans hs_Icc.1
        have hdD : HasDerivWithinAt D (V' s - (-ρ * (a * (s - t₀)) ^ (-γ - 1))) (Ici s) s :=
          (hV_rderiv s hs_ici).sub (hB_cd s hs_Icc).hasDerivWithinAt
        have hB_le : B s ≤ V s := by
          rcases eq_or_lt_of_le hs.1.1 with rfl | hgt
          · have hge : 0 ≤ D sstar := by
              have hcont_at : ContinuousWithinAt D (Ioc sstar t) sstar :=
                (hD_cont sstar hsstar_mem.1).mono fun r hr ↦
                  ⟨hsstar_mem.1.1.trans (le_of_lt hr.1), hr.2⟩
              have hne : (𝓝[Ioc sstar t] sstar).NeBot := by
                rw [nhdsWithin_Ioc_eq_nhdsGT hsstar_lt]; infer_instance
              refine ge_of_tendsto hcont_at (eventually_nhdsWithin_of_forall fun r hr ↦ ?_)
              by_contra hlt0; push Not at hlt0
              exact hr.1.not_ge (le_csSup ⟨t, fun _ u ↦ u.1.2⟩
                ⟨⟨hsstar_mem.1.1.trans (le_of_lt hr.1), hr.2⟩, hlt0.le⟩)
            dsimp only [D] at hge; linarith
          · by_contra hle; push Not at hle
            exact hgt.not_ge (le_csSup ⟨t, fun _ hr ↦ hr.1.2⟩ ⟨hs_Icc, sub_nonpos.mpr hle.le⟩)
        have hau : 0 < a * (s - t₀) := mul_pos ha_pos (sub_pos.mpr (hs₀_Ioo.1.trans_le hs_Icc.1))
        have hterm_pos : 0 < (a * (s - t₀)) ^ (-γ) := rpow_pos_of_pos hau (-γ)
        have hrpow_lt : ((a * (s - t₀)) ^ (-γ)) ^ β < (V s) ^ β :=
          rpow_lt_rpow hterm_pos.le (by dsimp only [B] at hB_le; linarith) hβ_pos
        have hexp : (-γ) * β = -γ - 1 := by
          dsimp only [γ]; field_simp [hβ1.ne']; ring
        have hcomb : ((a * (s - t₀)) ^ (-γ)) ^ β = (a * (s - t₀)) ^ (-γ - 1) := by
          rw [← rpow_mul hau.le, hexp]
        have hderiv_le : V' s - (-ρ * (a * (s - t₀)) ^ (-γ - 1)) ≤ 0 := by
          have hineq := hderiv s hs_ici
          nlinarith [mul_lt_mul_of_pos_left hrpow_lt hρ]
        rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp (hdD.mono Ioi_subset_Ici_self)).2]
        exact EReal.coe_le_coe_iff.mpr hderiv_le
  have hD_le : D t ≤ D sstar :=
    hD_anti (left_mem_Icc.mpr hsstar_lt.le) (right_mem_Icc.mpr hsstar_lt.le) hsstar_lt.le
  linarith [hsstar_mem.2, show 0 < D t from sub_pos.mpr hnot]

/-- **Classical Polyakov fixed-time settling (continuous right-derivative form)**: if `V : ℝ → ℝ`
is nonnegative and continuous on `[t₀, ∞)`, and admits at every `t ≥ t₀` a right-hand derivative
`HasDerivWithinAt V (V' t) (Ici t) t` satisfying `V' t ≤ -ρ₁ * V t ^ β₁ - ρ₂ * V t ^ β₂` with
`ρ₁, ρ₂ > 0`, `β₁ < 1`, `β₂ > 1`, then `V t = 0` for all
`t ≥ t₀ + 1 / (ρ₁ * (1 - β₁)) + 1 / (ρ₂ * (β₂ - 1))`. -/
theorem eq_zero_of_hasDerivWithinAt_le_polyakov {V V' : ℝ → ℝ} {t₀ ρ₁ ρ₂ β₁ β₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hβ₁1 : β₁ < 1) (hβ₂ : 1 < β₂)
    (hV_nn : ∀ t ≥ t₀, 0 ≤ V t) (hV_cont : ContinuousOn V (Ici t₀))
    (hV_rderiv : ∀ t ≥ t₀, HasDerivWithinAt V (V' t) (Ici t) t)
    (hderiv : ∀ t ≥ t₀, V' t ≤ -ρ₁ * (V t) ^ β₁ - ρ₂ * (V t) ^ β₂) :
    ∀ t ≥ t₀ + 1 / (ρ₁ * (1 - β₁)) + 1 / (ρ₂ * (β₂ - 1)), V t = 0 := by
  let T₂ : ℝ := 1 / (ρ₂ * (β₂ - 1))
  let T₁ : ℝ := 1 / (ρ₁ * (1 - β₁))
  have hT₂_pos : 0 < T₂ := one_div_pos.mpr (mul_pos hρ₂ (sub_pos.mpr hβ₂))
  have hT₁_pos : 0 < T₁ := one_div_pos.mpr (mul_pos hρ₁ (sub_pos.mpr hβ₁1))
  have hV_t₂ : V (t₀ + T₂) ≤ 1 :=
    le_rpow_of_hasDerivWithinAt_le_neg_rpow hρ₂ hβ₂ hV_cont hV_rderiv fun t ht ↦ by
      have hterm_nn : 0 ≤ ρ₁ * (V t) ^ β₁ := mul_nonneg hρ₁.le (rpow_nonneg (hV_nn t ht) β₁)
      linarith [hderiv t ht]
  intro t ht
  have ht₂_le : t₀ + T₂ ≤ t := by dsimp only [T₁, T₂] at ht ⊢; linarith
  have hsub : Icc (t₀ + T₂) t ⊆ Ici t₀ := fun _ hs ↦ le_trans (by linarith) hs.1
  have hpow_le_one : (V (t₀ + T₂)) ^ (1 - β₁) ≤ 1 :=
    rpow_le_one (hV_nn (t₀ + T₂) (by linarith)) hV_t₂ (sub_pos.mpr hβ₁1).le
  have hdiv_le : (V (t₀ + T₂)) ^ (1 - β₁) / (ρ₁ * (1 - β₁)) ≤ T₁ := by
    dsimp only [T₁]
    exact div_le_div_of_nonneg_right hpow_le_one (mul_pos hρ₁ (sub_pos.mpr hβ₁1)).le
  exact eq_zero_of_hasDerivWithinAt_le_neg_rpow hρ₁ hβ₁1
    (fun s hs ↦ hV_nn s (hsub hs)) (hV_cont.mono hsub)
    (fun s hs ↦ hV_rderiv s (hsub (Ico_subset_Icc_self hs)))
    (fun s hs ↦ by
      have hterm_nn : 0 ≤ ρ₂ * (V s) ^ β₂ :=
        mul_nonneg hρ₂.le (rpow_nonneg (hV_nn s (hsub (Ico_subset_Icc_self hs))) β₂)
      linarith [hderiv s (hsub (Ico_subset_Icc_self hs))])
    ⟨ht₂_le, le_rfl⟩ (by dsimp only [T₁, T₂] at ht hdiv_le ⊢; linarith)

/-- **Normed-space Polyakov fixed-time Lyapunov stability theorem**: on any real normed space `E`,
if `V : E → ℝ` is continuous on `X`, vanishes at `xStar ∈ X`, satisfies class-$\mathcal{K}$
sandwich bounds `ψ₁ (dist x xStar) ≤ V x ≤ ψ₂ (dist x xStar)` on `X`, and every global forward ODE
solution on `[0, ∞)` inside `X` satisfies a right-hand derivative Polyakov inequality
`d ≤ -ρ₁ * (V (x t)) ^ β₁ - ρ₂ * (V (x t)) ^ β₂` (`ρ₁, ρ₂ > 0`, `β₁ < 1`, `β₂ > 1`), then
`xStar` is globally fixed-time stable on `X` with uniform settling bound
`T_M = 1 / (ρ₁ * (1 - β₁)) + 1 / (ρ₂ * (β₂ - 1))`. -/
theorem isGloballyFixedTimeStableWithinOn_of_polyakov_lyapunov {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {X : Set E} {xStar : E} {ψ₁ ψ₂ : ℝ → ℝ}
    {V : E → ℝ} {ρ₁ ρ₂ β₁ β₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (hβ₁1 : β₁ < 1) (hβ₂ : 1 < β₂)
    (hψ₁ : IsClassK ψ₁) (hψ₂ : IsClassK ψ₂) (hV : ContinuousOn V X)
    (hbounds : ∀ x ∈ X, ψ₁ (dist x xStar) ≤ V x ∧ V x ≤ ψ₂ (dist x xStar))
    (hdec : ∀ x₀ ∈ X, ∀ x : ℝ → E, IsGlobalForwardODESol v X x₀ x →
      ∀ t ≥ (0 : ℝ), ∃ d : ℝ, HasDerivWithinAt (V ∘ x) d (Ici t) t ∧
        d ≤ -ρ₁ * (V (x t)) ^ β₁ - ρ₂ * (V (x t)) ^ β₂) :
    IsGloballyFixedTimeStableWithinOn v X xStar
      (1 / (ρ₁ * (1 - β₁)) + 1 / (ρ₂ * (β₂ - 1))) := by
  have hTM_pos : 0 < 1 / (ρ₁ * (1 - β₁)) + 1 / (ρ₂ * (β₂ - 1)) :=
    add_pos (one_div_pos.mpr (mul_pos hρ₁ (sub_pos.mpr hβ₁1)))
      (one_div_pos.mpr (mul_pos hρ₂ (sub_pos.mpr hβ₂)))
  have hlyap : IsLyapunovStableOn v X xStar := by
    refine isLyapunovStableOn_of_dini_nonpos one_pos hV hψ₁ hψ₂ (fun z hz _ ↦ hbounds z hz) ?_
    intro x₀ hx₀ x hx t ht _
    obtain ⟨d, hd, hle⟩ := hdec x₀ hx₀ x hx t ht
    have hnn : 0 ≤ V (x t) := (hψ₁.nonneg dist_nonneg).trans (hbounds (x t) (hx.mem_domain ht)).1
    have h1 : 0 ≤ ρ₁ * (V (x t)) ^ β₁ := mul_nonneg hρ₁.le (rpow_nonneg hnn β₁)
    have h2 : 0 ≤ ρ₂ * (V (x t)) ^ β₂ := mul_nonneg hρ₂.le (rpow_nonneg hnn β₂)
    rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp (hd.mono Ioi_subset_Ici_self)).2]
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  refine ⟨hTM_pos, hlyap, fun x₀ hx₀ x hx t ht ↦ ?_⟩
  classical
  choose d hd hle using fun s : Ici (0 : ℝ) ↦ hdec x₀ hx₀ x hx s.1 s.2
  let dext : ℝ → ℝ := fun s ↦ if hs : s ∈ Ici (0 : ℝ) then d ⟨s, hs⟩ else 0
  have ht' : 1 / (ρ₁ * (1 - β₁)) + 1 / (ρ₂ * (β₂ - 1)) ≤ t := by linarith
  have hV_zero : V (x t) = 0 :=
    eq_zero_of_hasDerivWithinAt_le_polyakov hρ₁ hρ₂ hβ₁1 hβ₂
      (fun s hs ↦ (hψ₁.nonneg dist_nonneg).trans (hbounds (x s) (hx.mem_domain hs)).1)
      (hV.comp hx.continuousOn fun _ hs ↦ hx.mem_domain hs)
      (fun s hs ↦ by
        have hdeq : dext s = d ⟨s, hs⟩ := dite_eq_left hs
        change HasDerivWithinAt (V ∘ x) (dext s) (Ici s) s
        rw [hdeq]; exact hd ⟨s, hs⟩)
      (fun s hs ↦ by
        have hdeq : dext s = d ⟨s, hs⟩ := dite_eq_left hs
        change dext s ≤ _
        rw [hdeq]; exact hle ⟨s, hs⟩)
      t (by simpa only [zero_add] using ht')
  have hdist_le : ψ₁ (dist (x t) xStar) ≤ 0 := by
    have ht0 : 0 ≤ t := hTM_pos.le.trans ht'
    linarith [(hbounds (x t) (hx.mem_domain ht0)).1]
  have hdist0 : dist (x t) xStar = 0 := by
    by_contra hne
    have hpos : 0 < dist (x t) xStar := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
    exact (hψ₁.pos hpos).not_ge hdist_le
  exact dist_eq_zero.mp hdist0

end PolyakovComparison

/-! ## 3. Coordinatewise Polyakov, Practical Disturbance Bounds, and Filippov Reaching -/

section CoordAndFilippov

/-- **Decoupled coordinatewise Polyakov fixed-time settling**: for an arbitrary family of scalar
channels `s : ℝ → ι → ℝ` that are locally absolutely continuous on `[t₀, ∞)` and satisfy
`s t i * deriv (fun r ↦ s r i) t ≤ -α i * |s t i| ^ (1 + p) - β i * |s t i| ^ (1 + q)` almost
everywhere on `[t₀, ∞)` with `α i ≥ αmin > 0`, `β i ≥ βmin > 0`, `0 < p < 1`, and `q > 1`,
every coordinate settles to `0` by `t₀ + 2 ^ ((1 - p) / 2) / (αmin * (1 - p)) +`
`2 ^ ((1 - q) / 2) / (βmin * (q - 1))`, and hence by
`t₀ + 2 / (αmin * (1 - p)) + 2 / (βmin * (q - 1))`. -/
theorem eq_zero_of_coord_polyakov {ι : Type*} {s : ℝ → ι → ℝ} {α β : ι → ℝ}
    {t₀ αmin βmin p q : ℝ} (hαmin : 0 < αmin) (hβmin : 0 < βmin)
    (hα : ∀ i, αmin ≤ α i) (hβ : ∀ i, βmin ≤ β i)
    (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < q)
    (hs_ac : ∀ i, ∀ T ≥ t₀, IsAbsolutelyContinuousOn (fun t ↦ s t i) t₀ T)
    (hderiv : ∀ i, ∀ᵐ t ∂volume.restrict (Ici t₀),
      s t i * deriv (fun r ↦ s r i) t ≤ -α i * |s t i| ^ (1 + p) - β i * |s t i| ^ (1 + q)) :
    (∀ t ≥ t₀ + (2 : ℝ) ^ ((1 - p) / 2) / (αmin * (1 - p)) +
        (2 : ℝ) ^ ((1 - q) / 2) / (βmin * (q - 1)), s t = 0) ∧
      (∀ t ≥ t₀ + 2 / (αmin * (1 - p)) + 2 / (βmin * (q - 1)), s t = 0) := by
  have h1 : ∀ t ≥ t₀ + (2 : ℝ) ^ ((1 - p) / 2) / (αmin * (1 - p)) +
      (2 : ℝ) ^ ((1 - q) / 2) / (βmin * (q - 1)), s t = 0 := by
    intro t ht
    ext i
    let V : ℝ → ℝ := fun r ↦ (1 / 2 : ℝ) * (s r i) ^ 2
    have hV_nn : ∀ r ≥ t₀, 0 ≤ V r := fun r _ ↦ mul_nonneg (by norm_num) (sq_nonneg _)
    have hV_ac : ∀ T ≥ t₀, IsAbsolutelyContinuousOn V t₀ T := fun T hT ↦ by
      simpa only [V, Real.norm_eq_abs, sq_abs] using
        isAbsolutelyContinuousOn_half_norm_sq hT (hs_ac i T hT)
    let β₁ : ℝ := (1 + p) / 2
    let β₂ : ℝ := (1 + q) / 2
    let ρ₁ : ℝ := αmin * (2 : ℝ) ^ β₁
    let ρ₂ : ℝ := βmin * (2 : ℝ) ^ β₂
    have hβ₁0 : 0 < β₁ := by dsimp only [β₁]; linarith
    have hβ₁1 : β₁ < 1 := by dsimp only [β₁]; linarith
    have hβ₂ : 1 < β₂ := by dsimp only [β₂]; linarith
    have hρ₁ : 0 < ρ₁ := mul_pos hαmin (rpow_pos_of_pos zero_lt_two β₁)
    have hρ₂ : 0 < ρ₂ := mul_pos hβmin (rpow_pos_of_pos zero_lt_two β₂)
    have hV_deriv : ∀ᵐ r ∂volume.restrict (Ici t₀),
        deriv V r ≤ -ρ₁ * (V r) ^ β₁ - ρ₂ * (V r) ^ β₂ := by
      have hae_d : ∀ᵐ r ∂volume.restrict (Ici t₀),
          deriv V r = s r i * deriv (fun u ↦ s u i) r := by
        rw [ae_restrict_iff' measurableSet_Ici]
        have hae_N : ∀ N : ℕ, ∀ᵐ r ∂volume, r ∈ Icc t₀ (t₀ + N) →
            deriv V r = s r i * deriv (fun u ↦ s u i) r := fun N ↦ by
          rw [← ae_restrict_iff' measurableSet_Icc]
          filter_upwards [ae_deriv_half_norm_sq (le_add_of_nonneg_right (Nat.cast_nonneg N))
            (hs_ac i (t₀ + N) (le_add_of_nonneg_right (Nat.cast_nonneg N)))] with r hr
          change deriv (fun u ↦ (1 / 2 : ℝ) * ‖s u i‖ ^ 2) r =
              inner ℝ (s r i) (deriv (fun u ↦ s u i) r) at hr
          rw [show inner ℝ (s r i) (deriv (fun u ↦ s u i) r) =
              s r i * deriv (fun u ↦ s u i) r from mul_comm _ _] at hr
          simpa only [V, Real.norm_eq_abs, sq_abs] using hr
        filter_upwards [ae_all_iff.mpr hae_N] with r hr hr0
        obtain ⟨N, hN⟩ := exists_nat_ge (r - t₀)
        exact hr N ⟨hr0, by linarith⟩
      filter_upwards [ae_restrict_mem measurableSet_Ici, hae_d, hderiv i] with r hr hr_d hr_ineq
      have hsq_eq : (V r) ^ β₁ = (|s r i| ^ (1 + p)) / (2 : ℝ) ^ β₁ := by
        have h1 : 2 * V r = |s r i| ^ 2 := by dsimp only [V]; rw [sq_abs]; ring
        have h2 : (2 * V r) ^ β₁ = (2 : ℝ) ^ β₁ * (V r) ^ β₁ :=
          Real.mul_rpow zero_le_two (hV_nn r hr)
        have h3 : (|s r i| ^ 2) ^ β₁ = |s r i| ^ (1 + p) := by
          rw [← Real.rpow_natCast |s r i| 2, ← Real.rpow_mul (abs_nonneg _)]
          congr 1; dsimp only [β₁]; ring
        rw [h1, h3] at h2
        exact (eq_div_iff (rpow_pos_of_pos zero_lt_two β₁).ne').mpr (by linarith)
      have hsq_eq2 : (V r) ^ β₂ = (|s r i| ^ (1 + q)) / (2 : ℝ) ^ β₂ := by
        have h1 : 2 * V r = |s r i| ^ 2 := by dsimp only [V]; rw [sq_abs]; ring
        have h2 : (2 * V r) ^ β₂ = (2 : ℝ) ^ β₂ * (V r) ^ β₂ :=
          Real.mul_rpow zero_le_two (hV_nn r hr)
        have h3 : (|s r i| ^ 2) ^ β₂ = |s r i| ^ (1 + q) := by
          rw [← Real.rpow_natCast |s r i| 2, ← Real.rpow_mul (abs_nonneg _)]
          congr 1; dsimp only [β₂]; ring
        rw [h1, h3] at h2
        exact (eq_div_iff (rpow_pos_of_pos zero_lt_two β₂).ne').mpr (by linarith)
      have h1_bound : α i * |s r i| ^ (1 + p) ≥ ρ₁ * (V r) ^ β₁ := by
        rw [hsq_eq]; dsimp only [ρ₁]
        rw [mul_assoc, mul_div_cancel₀ _ (rpow_pos_of_pos zero_lt_two β₁).ne']
        exact mul_le_mul_of_nonneg_right (hα i) (rpow_nonneg (abs_nonneg _) _)
      have h2_bound : β i * |s r i| ^ (1 + q) ≥ ρ₂ * (V r) ^ β₂ := by
        rw [hsq_eq2]; dsimp only [ρ₂]
        rw [mul_assoc, mul_div_cancel₀ _ (rpow_pos_of_pos zero_lt_two β₂).ne']
        exact mul_le_mul_of_nonneg_right (hβ i) (rpow_nonneg (abs_nonneg _) _)
      linarith
    have hV0 := eq_zero_of_ac_deriv_le_two_power_polyakov hρ₁ hρ₂ hβ₁0 hβ₁1 hβ₂ hV_nn hV_ac
      hV_deriv t ?_
    · have hsq0 : (s t i) ^ 2 = 0 := by dsimp only [V] at hV0; linarith
      exact sq_eq_zero_iff.mp hsq0
    · have hT₁_eq : 1 / (ρ₁ * (1 - β₁)) = (2 : ℝ) ^ ((1 - p) / 2) / (αmin * (1 - p)) := by
        have hpow_mul : (2 : ℝ) ^ ((1 + p) / 2) * (2 : ℝ) ^ ((1 - p) / 2) = 2 := by
          rw [← Real.rpow_add zero_lt_two, show (1 + p) / 2 + (1 - p) / 2 = 1 by ring,
            Real.rpow_one]
        dsimp only [ρ₁, β₁]
        rw [show 1 - (1 + p) / 2 = (1 - p) / 2 by ring]
        field_simp [hαmin.ne', (sub_pos.mpr hp1).ne',
          (rpow_pos_of_pos zero_lt_two ((1 + p) / 2)).ne']
        nlinarith [hpow_mul]
      have hT₂_eq : 1 / (ρ₂ * (β₂ - 1)) = (2 : ℝ) ^ ((1 - q) / 2) / (βmin * (q - 1)) := by
        have hpow_mul : (2 : ℝ) ^ ((1 + q) / 2) * (2 : ℝ) ^ ((1 - q) / 2) = 2 := by
          rw [← Real.rpow_add zero_lt_two, show (1 + q) / 2 + (1 - q) / 2 = 1 by ring,
            Real.rpow_one]
        dsimp only [ρ₂, β₂]
        rw [show (1 + q) / 2 - 1 = (q - 1) / 2 by ring]
        field_simp [hβmin.ne', (sub_pos.mpr hq).ne',
          (rpow_pos_of_pos zero_lt_two ((1 + q) / 2)).ne']
        nlinarith [hpow_mul]
      linarith
  refine ⟨h1, fun t ht ↦ h1 t ?_⟩
  have h2p : (2 : ℝ) ^ ((1 - p) / 2) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 - p) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := Real.rpow_one 2
  have h2q : (2 : ℝ) ^ ((1 - q) / 2) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 - q) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := Real.rpow_one 2
  have hd1 : (2 : ℝ) ^ ((1 - p) / 2) / (αmin * (1 - p)) ≤ 2 / (αmin * (1 - p)) :=
    div_le_div_of_nonneg_right h2p (mul_pos hαmin (sub_pos.mpr hp1)).le
  have hd2 : (2 : ℝ) ^ ((1 - q) / 2) / (βmin * (q - 1)) ≤ 2 / (βmin * (q - 1)) :=
    div_le_div_of_nonneg_right h2q (mul_pos hβmin (sub_pos.mpr hq)).le
  linarith

/-- **Practical fixed-time ultimate bound under bounded additive disturbance**: if `V` is
locally absolutely continuous on every `[t₀, T]` (`T ≥ t₀`) and satisfies
`deriv V t ≤ -ρ₁ * V t ^ β₁ - ρ₂ * V t ^ β₂ + ηbar * √(V t)` almost everywhere on `[t₀, ∞)`
(`ρ₁, ρ₂ > 0`, `0 < β₁ < 1`, `β₂ > 1`, `θ < 1`, `δ ≥ 0`), and
`ηbar * √v ≤ θ * (ρ₁ * v ^ β₁ + ρ₂ * v ^ β₂)` for all `v ≥ δ`, then
`V t ≤ δ` for every `t ≥ t₀ + 1 / ((1 - θ) * ρ₁ * (1 - β₁)) + 1 / ((1 - θ) * ρ₂ * (β₂ - 1))`.
In particular, if `ηbar = 0` then `δ = 0, θ = 0` works, and for `0 < ηbar` and `θ ∈ (0, 1)` the
explicit threshold `δ = (ηbar / (θ * ρ₂)) ^ (β₂ - 1 / 2)⁻¹` satisfies this condition. -/
theorem le_of_ac_deriv_le_polyakov_add_sqrt {V : ℝ → ℝ} {t₀ ρ₁ ρ₂ β₁ β₂ ηbar θ δ : ℝ}
    (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hβ₁0 : 0 < β₁) (hβ₁1 : β₁ < 1) (hβ₂ : 1 < β₂)
    (hθ1 : θ < 1) (hδ : 0 ≤ δ)
    (hdom : ∀ v ≥ δ, ηbar * Real.sqrt v ≤ θ * (ρ₁ * v ^ β₁ + ρ₂ * v ^ β₂))
    (hV_ac : ∀ T ≥ t₀, IsAbsolutelyContinuousOn V t₀ T)
    (hderiv : ∀ᵐ t ∂volume.restrict (Ici t₀),
      deriv V t ≤ -ρ₁ * (V t) ^ β₁ - ρ₂ * (V t) ^ β₂ + ηbar * Real.sqrt (V t)) :
    ∀ t ≥ t₀ + 1 / ((1 - θ) * ρ₁ * (1 - β₁)) + 1 / ((1 - θ) * ρ₂ * (β₂ - 1)),
      V t ≤ δ := by
  let W : ℝ → ℝ := fun t ↦ max (V t - δ) 0
  have hW_nn : ∀ t ≥ t₀, 0 ≤ W t := fun _ _ ↦ le_max_right _ _
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hmax_lip : LipschitzWith 1 (fun u : ℝ ↦ max u 0) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y; rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    rcases le_total x 0 with hx | hx <;> rcases le_total y 0 with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, zero_sub, abs_neg, abs_of_nonneg hy, abs_sub_comm]
      exact le_trans (by linarith) (le_abs_self (y - x))
    · rw [max_eq_left hx, max_eq_right hy, sub_zero, abs_of_nonneg hx]
      exact le_trans (by linarith) (le_abs_self (x - y))
    · rw [max_eq_left hx, max_eq_left hy]
  have hW_ac : ∀ T ≥ t₀, IsAbsolutelyContinuousOn W t₀ T := fun T hT ↦
    isAbsolutelyContinuousOn_comp_lipschitz hT (hmax_lip.lipschitzOnWith) (mapsTo_univ _ _)
      (isAbsolutelyContinuousOn_sub (hV_ac T hT)
        ⟨fun _ ↦ 0, intervalIntegrable_const, fun _ _ ↦ by simp⟩)
  have hW_deriv : ∀ᵐ t ∂volume.restrict (Ici t₀),
      deriv W t ≤ -((1 - θ) * ρ₁) * (W t) ^ β₁ - ((1 - θ) * ρ₂) * (W t) ^ β₂ := by
    have hae_V : ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt V (deriv V t) t := by
      rw [ae_restrict_iff' measurableSet_Ici]
      have hae_N : ∀ N : ℕ, ∀ᵐ t ∂volume,
          t ∈ Icc t₀ (t₀ + N) → HasDerivAt V (deriv V t) t := fun N ↦ by
        rw [← ae_restrict_iff' measurableSet_Icc]
        exact (hV_ac (t₀ + N) (le_add_of_nonneg_right (Nat.cast_nonneg N))).ae_hasDerivAt_deriv
          (le_add_of_nonneg_right (Nat.cast_nonneg N))
      filter_upwards [ae_all_iff.mpr hae_N] with t ht ht0
      obtain ⟨N, hN⟩ := exists_nat_ge (t - t₀)
      exact ht N ⟨ht0, by linarith⟩
    have hae_W : ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt W (deriv W t) t := by
      rw [ae_restrict_iff' measurableSet_Ici]
      have hae_N : ∀ N : ℕ, ∀ᵐ t ∂volume,
          t ∈ Icc t₀ (t₀ + N) → HasDerivAt W (deriv W t) t := fun N ↦ by
        rw [← ae_restrict_iff' measurableSet_Icc]
        exact (hW_ac (t₀ + N) (le_add_of_nonneg_right (Nat.cast_nonneg N))).ae_hasDerivAt_deriv
          (le_add_of_nonneg_right (Nat.cast_nonneg N))
      filter_upwards [ae_all_iff.mpr hae_N] with t ht ht0
      obtain ⟨N, hN⟩ := exists_nat_ge (t - t₀)
      exact ht N ⟨ht0, by linarith⟩
    filter_upwards [ae_restrict_mem measurableSet_Ici, hae_V, hae_W, hderiv] with
        t ht hdV hdW hineq
    rcases le_or_gt (V t) δ with hle | hgt
    · have hWt0 : W t = 0 := max_eq_right (sub_nonpos.mpr hle)
      have hmin : IsMinOn W univ t := fun s _ ↦ hWt0.symm ▸ le_max_right _ _
      have hdW0 : deriv W t = 0 := (hmin.isLocalMin Filter.univ_mem).hasDerivAt_eq_zero hdW
      rw [hdW0, hWt0, Real.zero_rpow hβ₁0.ne', Real.zero_rpow (zero_lt_one.trans hβ₂).ne']
      ring_nf; exact le_rfl
    · have hev_gt : ∀ᶠ s in 𝓝 t, δ < V s := hdV.continuousAt.eventually (lt_mem_nhds hgt)
      have hev_eq : W =ᶠ[𝓝 t] fun s ↦ V s - δ :=
        hev_gt.mono fun s hs ↦ max_eq_left (sub_pos.mpr hs).le
      have hdW_eq : HasDerivAt W (deriv V t) t := (hdV.sub_const δ).congr_of_eventuallyEq hev_eq
      rw [hdW_eq.deriv]
      have hWt_eq : W t = V t - δ := max_eq_left (sub_pos.mpr hgt).le
      have hW_le_V : W t ≤ V t := hWt_eq ▸ sub_le_self (V t) hδ
      have hdom_t := hdom (V t) hgt.le
      have hp₁ : (W t) ^ β₁ ≤ (V t) ^ β₁ := rpow_le_rpow (hW_nn t ht) hW_le_V hβ₁0.le
      have hp₂ : (W t) ^ β₂ ≤ (V t) ^ β₂ :=
        rpow_le_rpow (hW_nn t ht) hW_le_V (zero_lt_one.trans hβ₂).le
      nlinarith [mul_le_mul_of_nonneg_left hp₁ (mul_nonneg h1θ.le hρ₁.le),
        mul_le_mul_of_nonneg_left hp₂ (mul_nonneg h1θ.le hρ₂.le)]
  intro t ht
  have hW0 := eq_zero_of_ac_deriv_le_two_power_polyakov (mul_pos h1θ hρ₁) (mul_pos h1θ hρ₂)
    hβ₁0 hβ₁1 hβ₂ hW_nn hW_ac hW_deriv t (by linarith)
  have hmax : max (V t - δ) 0 = 0 := hW0
  linarith [le_max_left (V t - δ) 0]

/-- **Explicit threshold verification for practical boundedness**: for `ρ₂ > 0`, `β₂ > 1`,
`θ ∈ (0, 1)`, and `ηbar > 0`, setting `δ = (ηbar / (θ * ρ₂)) ^ (β₂ - 1 / 2)⁻¹` ensures
`ηbar * √v ≤ θ * (ρ₁ * v ^ β₁ + ρ₂ * v ^ β₂)` for all `v ≥ δ` whenever `ρ₁ ≥ 0`. -/
theorem practical_threshold_rpow_spec {ρ₁ ρ₂ β₁ β₂ ηbar θ : ℝ}
    (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 < ρ₂) (hβ₂ : 1 < β₂) (hθ : 0 < θ) (hη : 0 < ηbar) :
    let δ : ℝ := (ηbar / (θ * ρ₂)) ^ (β₂ - 1 / 2)⁻¹
    0 < δ ∧ ∀ v ≥ δ, ηbar * Real.sqrt v ≤ θ * (ρ₁ * v ^ β₁ + ρ₂ * v ^ β₂) := by
  intro δ
  have hβhalf : 0 < β₂ - 1 / 2 := by linarith
  have hδ_pos : 0 < δ := rpow_pos_of_pos (div_pos hη (mul_pos hθ hρ₂)) _
  refine ⟨hδ_pos, fun v hv ↦ ?_⟩
  have hv_pos : 0 < v := hδ_pos.trans_le hv
  have hrpow : ηbar / (θ * ρ₂) ≤ v ^ (β₂ - 1 / 2) := by
    have hpow := rpow_le_rpow hδ_pos.le hv hβhalf.le
    rwa [← Real.rpow_mul (div_pos hη (mul_pos hθ hρ₂)).le, inv_mul_cancel₀ hβhalf.ne',
      Real.rpow_one] at hpow
  have hmul : ηbar ≤ θ * ρ₂ * v ^ (β₂ - 1 / 2) := by
    have h1 := mul_le_mul_of_nonneg_left hrpow (mul_pos hθ hρ₂).le
    rw [mul_div_cancel₀ _ (mul_pos hθ hρ₂).ne'] at h1
    linarith
  have hsq : Real.sqrt v = v ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow v
  have hmul_sq : ηbar * Real.sqrt v ≤ θ * ρ₂ * v ^ β₂ := by
    calc ηbar * Real.sqrt v
        ≤ (θ * ρ₂ * v ^ (β₂ - 1 / 2)) * Real.sqrt v :=
          mul_le_mul_of_nonneg_right hmul (Real.sqrt_nonneg v)
      _ = θ * ρ₂ * (v ^ (β₂ - 1 / 2) * v ^ (1 / 2 : ℝ)) := by rw [hsq]; ring
      _ = θ * ρ₂ * v ^ β₂ := by
          rw [← Real.rpow_add hv_pos, show β₂ - 1 / 2 + 1 / 2 = β₂ by ring]
  have h1_nn : 0 ≤ θ * (ρ₁ * v ^ β₁) :=
    mul_nonneg hθ.le (mul_nonneg hρ₁ (rpow_nonneg hv_pos.le β₁))
  linarith

/-- **Filippov discontinuous finite-time reaching**: if `s : ℝ → ℝ` is locally absolutely
continuous on `[t₀, ∞)` and solves the Filippov differential inclusion
`deriv s t ∈ {y | ∃ w ∈ setValuedSgn (s t), ∃ d ∈ Icc (-ηbar) ηbar,`
`y = -ρ * w - α * scalarSgn (s t) * |s t| ^ p - β * scalarSgn (s t) * |s t| ^ q + d}`
almost everywhere on `[t₀, ∞)` with `ρ > ηbar`, `α, β ≥ 0`, then `s t = 0` for all
`t ≥ t₀ + |s t₀| / (ρ - ηbar)`. -/
theorem filippov_sgn_finite_time {s : ℝ → ℝ} {t₀ ρ ηbar α β p q : ℝ}
    (hρη : ηbar < ρ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hs_ac : ∀ T ≥ t₀, IsAbsolutelyContinuousOn s t₀ T)
    (hsol : ∀ᵐ t ∂volume.restrict (Ici t₀), ∃ w ∈ setValuedSgn (s t), ∃ d ∈ Icc (-ηbar) ηbar,
      deriv s t = -ρ * w - α * scalarSgn (s t) * |s t| ^ p - β * scalarSgn (s t) * |s t| ^ q + d) :
    ∀ t ≥ t₀ + |s t₀| / (ρ - ηbar), s t = 0 := by
  intro t ht
  have hρη_pos : 0 < ρ - ηbar := sub_pos.mpr hρη
  have ht₀ : t₀ ≤ t := le_trans (le_add_of_nonneg_right (div_nonneg (abs_nonneg _) hρη_pos.le)) ht
  let V : ℝ → ℝ := fun r ↦ (s r) ^ 2
  have hV_nn : ∀ r ∈ Icc t₀ t, 0 ≤ V r := fun r _ ↦ sq_nonneg _
  have hV_ac : IsAbsolutelyContinuousOn V t₀ t := by
    simpa only [V, Real.norm_eq_abs, sq_abs] using
      isAbsolutelyContinuousOn_norm_sq ht₀ (hs_ac t ht₀)
  have hae_ineq : ∀ᵐ r ∂volume.restrict (Icc t₀ t),
      deriv V r ≤ -(2 * (ρ - ηbar)) * (V r) ^ (1 / 2 : ℝ) := by
    have hsub : Icc t₀ t ⊆ Ici t₀ := Icc_subset_Ici_self
    filter_upwards [ae_deriv_norm_sq ht₀ (hs_ac t ht₀),
      ae_restrict_of_ae_restrict_of_subset hsub hsol] with r hr_d ⟨w, hw, d, hd, hr_eq⟩
    rw [show deriv (fun u ↦ ‖s u‖ ^ 2) r = deriv V r by simp [V, Real.norm_eq_abs]] at hr_d
    rw [hr_d, show inner ℝ (s r) (deriv s r) = s r * deriv s r from mul_comm _ _, hr_eq]
    have hsw : s r * w = |s r| := (mem_setValuedSgn_iff.mp hw).2
    have hssgn : s r * scalarSgn (s r) = |s r| := mul_scalarSgn_eq_abs (s r)
    have hsd : s r * d ≤ |s r| * ηbar := by
      have h1 : s r * d ≤ |s r * d| := le_abs_self _
      rw [abs_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hd) (abs_nonneg _))
    have hpow : (V r) ^ (1 / 2 : ℝ) = |s r| := by
      dsimp only [V]; rw [← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    have hprod1 : s r * (α * scalarSgn (s r) * |s r| ^ p) = α * |s r| * |s r| ^ p := by
      calc s r * (α * scalarSgn (s r) * |s r| ^ p)
          = α * (s r * scalarSgn (s r)) * |s r| ^ p := by ring
        _ = α * |s r| * |s r| ^ p := by rw [hssgn]
    have hprod2 : s r * (β * scalarSgn (s r) * |s r| ^ q) = β * |s r| * |s r| ^ q := by
      calc s r * (β * scalarSgn (s r) * |s r| ^ q)
          = β * (s r * scalarSgn (s r)) * |s r| ^ q := by ring
        _ = β * |s r| * |s r| ^ q := by rw [hssgn]
    have hnn1 : 0 ≤ α * |s r| * |s r| ^ p :=
      mul_nonneg (mul_nonneg hα (abs_nonneg _)) (rpow_nonneg (abs_nonneg _) _)
    have hnn2 : 0 ≤ β * |s r| * |s r| ^ q :=
      mul_nonneg (mul_nonneg hβ (abs_nonneg _)) (rpow_nonneg (abs_nonneg _) _)
    rw [hpow]
    calc 2 * (s r * (-ρ * w - α * scalarSgn (s r) * |s r| ^ p -
          β * scalarSgn (s r) * |s r| ^ q + d))
        = 2 * (-ρ * (s r * w) - s r * (α * scalarSgn (s r) * |s r| ^ p) -
            s r * (β * scalarSgn (s r) * |s r| ^ q) + s r * d) := by ring
      _ ≤ 2 * (-ρ * |s r| - 0 - 0 + |s r| * ηbar) := by
          rw [hsw, hprod1, hprod2]; linarith
      _ = -(2 * (ρ - ηbar)) * |s r| := by ring
  have hV0 := eq_zero_of_ac_deriv_le_neg_rpow ht₀ (by positivity : 0 < 2 * (ρ - ηbar))
    (by norm_num) (by norm_num) hV_nn hV_ac hae_ineq ⟨ht₀, le_rfl⟩ ?_
  · have hsq0 : (s t) ^ 2 = 0 := hV0
    exact sq_eq_zero_iff.mp hsq0
  · have hV_rpow : (V t₀) ^ (1 - (1 / 2 : ℝ)) = |s t₀| := by
      dsimp only [V]
      rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
    rw [hV_rpow, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num,
      show 2 * (ρ - ηbar) * (1 / 2) = ρ - ηbar by ring]
    exact ht

/-- **Filippov discontinuous fixed-time reaching**: under the hypotheses of
`ODE.filippov_sgn_finite_time` with `α > 0`, `β > 0`, `0 < p < 1`, and `q > 1`, `s t = 0` for all
`t ≥ t₀ + 1 / (α * (1 - p)) + 1 / (β * (q - 1))`, independently of `s t₀`
(and `|s t₀| / (ρ - ηbar)`). -/
theorem filippov_sgn_fixed_time {s : ℝ → ℝ} {t₀ ρ ηbar α β p q : ℝ}
    (hρη : ηbar ≤ ρ) (hα : 0 < α) (hβ : 0 < β) (hp0 : 0 < p) (hp1 : p < 1) (hq : 1 < q)
    (hs_ac : ∀ T ≥ t₀, IsAbsolutelyContinuousOn s t₀ T)
    (hsol : ∀ᵐ t ∂volume.restrict (Ici t₀), ∃ w ∈ setValuedSgn (s t), ∃ d ∈ Icc (-ηbar) ηbar,
      deriv s t = -ρ * w - α * scalarSgn (s t) * |s t| ^ p - β * scalarSgn (s t) * |s t| ^ q + d) :
    ∀ t ≥ t₀ + 1 / (α * (1 - p)) + 1 / (β * (q - 1)), s t = 0 := by
  let V : ℝ → ℝ := fun r ↦ (s r) ^ 2
  have hV_nn : ∀ r ≥ t₀, 0 ≤ V r := fun _ _ ↦ sq_nonneg _
  have hV_ac : ∀ T ≥ t₀, IsAbsolutelyContinuousOn V t₀ T := fun T hT ↦ by
    simpa only [V, Real.norm_eq_abs, sq_abs] using isAbsolutelyContinuousOn_norm_sq hT (hs_ac T hT)
  let β₁ : ℝ := (1 + p) / 2
  let β₂ : ℝ := (1 + q) / 2
  let ρ₁ : ℝ := 2 * α
  let ρ₂ : ℝ := 2 * β
  have hβ₁0 : 0 < β₁ := by dsimp only [β₁]; linarith
  have hβ₁1 : β₁ < 1 := by dsimp only [β₁]; linarith
  have hβ₂ : 1 < β₂ := by dsimp only [β₂]; linarith
  have hρ₁ : 0 < ρ₁ := mul_pos two_pos hα
  have hρ₂ : 0 < ρ₂ := mul_pos two_pos hβ
  have hV_deriv : ∀ᵐ r ∂volume.restrict (Ici t₀),
      deriv V r ≤ -ρ₁ * (V r) ^ β₁ - ρ₂ * (V r) ^ β₂ := by
    have hae_d : ∀ᵐ r ∂volume.restrict (Ici t₀), deriv V r = 2 * (s r * deriv s r) := by
      rw [ae_restrict_iff' measurableSet_Ici]
      have hae_N : ∀ N : ℕ, ∀ᵐ r ∂volume, r ∈ Icc t₀ (t₀ + N) →
          deriv V r = 2 * (s r * deriv s r) := fun N ↦ by
        rw [← ae_restrict_iff' measurableSet_Icc]
        filter_upwards [ae_deriv_norm_sq (le_add_of_nonneg_right (Nat.cast_nonneg N))
          (hs_ac (t₀ + N) (le_add_of_nonneg_right (Nat.cast_nonneg N)))] with r hr
        change deriv (fun u ↦ ‖s u‖ ^ 2) r = 2 * inner ℝ (s r) (deriv s r) at hr
        rw [show inner ℝ (s r) (deriv s r) = s r * deriv s r from mul_comm _ _] at hr
        simpa only [V, Real.norm_eq_abs, sq_abs] using hr
      filter_upwards [ae_all_iff.mpr hae_N] with r hr hr0
      obtain ⟨N, hN⟩ := exists_nat_ge (r - t₀)
      exact hr N ⟨hr0, by linarith⟩
    filter_upwards [hae_d, hsol] with r hr_d ⟨w, hw, d, hd, hr_eq⟩
    have hsw : s r * w = |s r| := (mem_setValuedSgn_iff.mp hw).2
    have hssgn : s r * scalarSgn (s r) = |s r| := mul_scalarSgn_eq_abs (s r)
    have hsd : s r * d ≤ |s r| * ηbar := by
      have h1 : s r * d ≤ |s r * d| := le_abs_self _
      rw [abs_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hd) (abs_nonneg _))
    have hlin_nn : 0 ≤ (ρ - ηbar) * |s r| := mul_nonneg (sub_nonneg.mpr hρη) (abs_nonneg _)
    have hpow1 : (V r) ^ β₁ = |s r| * |s r| ^ p := by
      have hsq : V r = |s r| ^ 2 := by dsimp only [V]; rw [sq_abs]
      rw [hsq, ← Real.rpow_natCast |s r| 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
        show (2 : ℝ) * β₁ = 1 + p by dsimp only [β₁]; ring]
      by_cases h0 : s r = 0
      · simp [h0, show (1 + p : ℝ) ≠ 0 by linarith]
      · rw [Real.rpow_add (abs_pos.mpr h0) 1 p, Real.rpow_one]
    have hpow2 : (V r) ^ β₂ = |s r| * |s r| ^ q := by
      have hsq : V r = |s r| ^ 2 := by dsimp only [V]; rw [sq_abs]
      rw [hsq, ← Real.rpow_natCast |s r| 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
        show (2 : ℝ) * β₂ = 1 + q by dsimp only [β₂]; ring]
      by_cases h0 : s r = 0
      · simp [h0, show (1 + q : ℝ) ≠ 0 by linarith]
      · rw [Real.rpow_add (abs_pos.mpr h0) 1 q, Real.rpow_one]
    rw [hr_d, hr_eq, hpow1, hpow2]
    have hmul1 : s r * (α * scalarSgn (s r) * |s r| ^ p) = α * (|s r| * |s r| ^ p) := by
      calc s r * (α * scalarSgn (s r) * |s r| ^ p)
          = α * (s r * scalarSgn (s r)) * |s r| ^ p := by ring
        _ = α * (|s r| * |s r| ^ p) := by rw [hssgn]; ring
    have hmul2 : s r * (β * scalarSgn (s r) * |s r| ^ q) = β * (|s r| * |s r| ^ q) := by
      calc s r * (β * scalarSgn (s r) * |s r| ^ q)
          = β * (s r * scalarSgn (s r)) * |s r| ^ q := by ring
        _ = β * (|s r| * |s r| ^ q) := by rw [hssgn]; ring
    calc 2 * (s r * (-ρ * w - α * scalarSgn (s r) * |s r| ^ p -
          β * scalarSgn (s r) * |s r| ^ q + d))
        = -2 * (ρ * (s r * w) - s r * d) - 2 * (s r * (α * scalarSgn (s r) * |s r| ^ p)) -
            2 * (s r * (β * scalarSgn (s r) * |s r| ^ q)) := by ring
      _ ≤ -2 * ((ρ - ηbar) * |s r|) - ρ₁ * (|s r| * |s r| ^ p) - ρ₂ * (|s r| * |s r| ^ q) := by
          rw [hsw, hmul1, hmul2]; dsimp only [ρ₁, ρ₂]; linarith
      _ ≤ -ρ₁ * (|s r| * |s r| ^ p) - ρ₂ * (|s r| * |s r| ^ q) := by linarith
  intro t ht
  have hT₁ : 1 / (ρ₁ * (1 - β₁)) = 1 / (α * (1 - p)) := by
    have hp_ne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
    have hmul : ρ₁ * (1 - β₁) = α * (1 - p) := by dsimp only [ρ₁, β₁]; ring
    rw [hmul]
  have hT₂ : 1 / (ρ₂ * (β₂ - 1)) = 1 / (β * (q - 1)) := by
    have hq_ne : q - 1 ≠ 0 := (sub_pos.mpr hq).ne'
    have hmul : ρ₂ * (β₂ - 1) = β * (q - 1) := by dsimp only [ρ₂, β₂]; ring
    rw [hmul]
  have hV0 := eq_zero_of_ac_deriv_le_two_power_polyakov hρ₁ hρ₂ hβ₁0 hβ₁1 hβ₂ hV_nn hV_ac hV_deriv t
    (by linarith)
  have hsq0 : (s t) ^ 2 = 0 := hV0
  exact sq_eq_zero_iff.mp hsq0

end CoordAndFilippov

/-! ## 4. Positive Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- **Positive sublinear finite-time witness**: `V(t) = (max (2 - t) 0) ^ 2` satisfies `V(0) = 4`,
`HasDerivAt V (-2 * √(V t)) t` everywhere on `[0, ∞)`, and `V(t) = 0` for all `t ≥ 2` while
`V(t) > 0` for `0 ≤ t < 2`, attaining the exact formula `V₀ ^ (1 - 1/2) / (2 * (1 - 1/2)) = 2`. -/
theorem exists_sublinear_finite_time_witness :
    ∃ V : ℝ → ℝ, V 0 = 4 ∧ (∀ t ≥ (0 : ℝ), 0 ≤ V t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt V (-2 * Real.sqrt (V t)) t) ∧
      (∀ t ∈ Ico (0 : ℝ) 2, 0 < V t) ∧ (∀ t ≥ (2 : ℝ), V t = 0) := by
  let V : ℝ → ℝ := fun t ↦ (max (2 - t) 0) ^ 2
  refine ⟨V, by norm_num [V], fun _ _ ↦ sq_nonneg _, fun t _ ↦ ?_,
    fun t ht ↦ sq_pos_of_pos (lt_max_of_lt_left (sub_pos.mpr ht.2)), fun t ht ↦ ?_⟩
  · have hsqrt : Real.sqrt (V t) = max (2 - t) 0 := Real.sqrt_sq (le_max_right _ _)
    rw [hsqrt]
    rcases lt_trichotomy t 2 with hlt | rfl | hgt
    · have hev : V =ᶠ[𝓝 t] fun r ↦ (2 - r) ^ 2 := by
        filter_upwards [Iio_mem_nhds hlt] with r hr
        dsimp only [V]; rw [max_eq_left (sub_nonneg.mpr hr.le)]
      have hd : HasDerivAt (fun r : ℝ ↦ (2 - r) ^ 2) (-2 * (2 - t)) t := by
        have h := (((hasDerivAt_id' t).const_sub 2).pow 2)
        exact h.congr_deriv (by ring)
      rw [max_eq_left (sub_nonneg.mpr hlt.le)]
      exact hd.congr_of_eventuallyEq hev
    · rw [sub_self, max_self, mul_zero]
      rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      simp only [V, sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs]
      have hmax_le : max (2 - (2 + h)) 0 ≤ |h| := by
        rw [show 2 - (2 + h) = -h by ring]
        exact max_le (neg_le_abs h) (abs_nonneg h)
      rw [abs_of_nonneg (sq_nonneg _)]
      have hsq : (max (2 - (2 + h)) 0) ^ 2 ≤ |h| ^ 2 :=
        pow_le_pow_left₀ (le_max_right _ _) hmax_le 2
      nlinarith [abs_nonneg h]
    · have hev : V =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with r hr
        dsimp only [V]; rw [max_eq_right (sub_nonpos.mpr hr.le), zero_pow two_ne_zero]
      rw [max_eq_right (sub_nonpos.mpr hgt.le), mul_zero]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · dsimp only [V]; rw [max_eq_right (sub_nonpos.mpr ht), zero_pow two_ne_zero]

/-- **Sharpness at `β₁ = 1`**: when the sublinear exponent degenerates to `β₁ = 1`, even with
superlinear damping `β₂ = 2`, the smooth curve `V(t) = (2 * exp t - 1)⁻¹` satisfies
`V t > 0` and `HasDerivAt V (-V t - V t ^ 2) t` everywhere on `[0, ∞)`, so it never settles. -/
theorem not_fixedTime_of_sublinear_deg_one :
    ∃ V : ℝ → ℝ, V 0 = 1 ∧ (∀ t ≥ (0 : ℝ), 0 < V t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt V (-V t - (V t) ^ 2) t) := by
  let V : ℝ → ℝ := fun t ↦ (2 * Real.exp t - 1)⁻¹
  have hden_pos : ∀ t ≥ (0 : ℝ), 0 < 2 * Real.exp t - 1 := fun t ht ↦ by
    have hexp : 1 ≤ Real.exp t := Real.one_le_exp ht
    linarith
  refine ⟨V, by norm_num [V], fun t ht ↦ inv_pos.mpr (hden_pos t ht), fun t ht ↦ ?_⟩
  have hden : HasDerivAt (fun r : ℝ ↦ 2 * Real.exp r - 1) (2 * Real.exp t) t := by
    simpa using ((Real.hasDerivAt_exp t).const_mul (2 : ℝ)).sub_const 1
  have hinv := hden.inv (hden_pos t ht).ne'
  refine hinv.congr_deriv ?_
  dsimp only [V]
  have hne : 2 * Real.exp t - 1 ≠ 0 := (hden_pos t ht).ne'
  field_simp [hne]
  ring

/-- **Sharpness at `β₂ = 1`**: when the superlinear exponent degenerates to `β₂ = 1`, for every
horizon `M : ℝ` there exists a nonnegative differentiable trajectory `V` satisfying
`HasDerivAt V (-√(V t) - V t) t` everywhere on `[0, ∞)` yet `V (max M 0) ≥ 1 > 0`. -/
theorem exists_unbounded_settling_of_superlinear_deg_one (M : ℝ) :
    ∃ V : ℝ → ℝ, (∀ t ≥ (0 : ℝ), 0 ≤ V t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivAt V (-Real.sqrt (V t) - V t) t) ∧
      1 ≤ V (max M 0) := by
  let c : ℝ := 2 * Real.exp (max M 0 / 2)
  let u : ℝ → ℝ := fun t ↦ (c + 1) * Real.exp (-t / 2) - 1
  let V : ℝ → ℝ := fun t ↦ (max (u t) 0) ^ 2
  have hc_pos : 0 < c := by positivity
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (-(1 / 2) * (c + 1) * Real.exp (-t / 2)) t := fun t ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r / 2)) (-(1 / 2) * Real.exp (-t / 2)) t := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -r / 2) (-(1 / 2 : ℝ)) t := by
        have h := (hasDerivAt_id' t).const_mul (-(1 / 2 : ℝ))
        exact (h.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by ring)).congr_deriv
          (by ring)
      simpa [mul_comm] using hlin.exp
    have h := (hexp.const_mul (c + 1)).sub_const 1
    exact h.congr_deriv (by ring)
  have hu_at_M : 1 ≤ u (max M 0) := by
    dsimp only [u, c]
    have h1 : Real.exp (max M 0 / 2) * Real.exp (-(max M 0) / 2) = 1 := by
      rw [← Real.exp_add, show max M 0 / 2 + -(max M 0) / 2 = 0 by ring, Real.exp_zero]
    have hexp_pos : 0 < Real.exp (-(max M 0) / 2) := Real.exp_pos _
    nlinarith
  refine ⟨V, fun _ _ ↦ sq_nonneg _, fun t _ ↦ ?_, ?_⟩
  · have hsqrt : Real.sqrt (V t) = max (u t) 0 := Real.sqrt_sq (le_max_right _ _)
    rw [hsqrt]
    rcases lt_trichotomy (u t) 0 with hlt | heq | hgt
    · have hu_cont : Continuous u := by fun_prop
      have hev : V =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hu_cont.continuousAt.eventually (Iio_mem_nhds hlt)] with r hr
        dsimp only [V]; rw [max_eq_right hr.le, zero_pow two_ne_zero]
      have hVt0 : V t = 0 := by dsimp only [V]; rw [max_eq_right hlt.le, zero_pow two_ne_zero]
      rw [max_eq_right hlt.le, hVt0, neg_zero, sub_self]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have hVt0 : V t = 0 := by dsimp only [V]; rw [heq, max_self, zero_pow two_ne_zero]
      rw [heq, max_self, hVt0, neg_zero, sub_self]
      rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro ε hε
      let K : ℝ := (c + 1) * Real.exp (-t / 2) / 2 + 1
      have hK_pos : 0 < K := by positivity
      have hbd_u : ∀ᶠ h in 𝓝 (0 : ℝ), |u (t + h)| ≤ K * |h| := by
        have hd := hasDerivAt_iff_isLittleO_nhds_zero.mp (hu_deriv t)
        rw [Asymptotics.isLittleO_iff] at hd
        filter_upwards [hd zero_lt_one] with h hh
        rw [heq, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
          at hh
        have htri := abs_sub_abs_le_abs_sub (u (t + h))
          (h * (-(1 / 2) * (c + 1) * Real.exp (-t / 2)))
        have hderiv_eq : |h * (-(1 / 2) * (c + 1) * Real.exp (-t / 2))| =
            ((c + 1) * Real.exp (-t / 2) / 2) * |h| := by
          have hc1 : 0 < c + 1 := by linarith
          rw [abs_mul, abs_mul, abs_mul, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hc1,
            abs_of_pos (Real.exp_pos _)]
          ring
        rw [hderiv_eq] at htri
        dsimp only [K]
        linarith
      filter_upwards [hbd_u, Metric.ball_mem_nhds (0 : ℝ) (div_pos hε (mul_pos hK_pos hK_pos))]
        with h hu_h hh
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      simp only [V, heq, max_self, zero_pow two_ne_zero, sub_zero, smul_eq_mul,
        mul_zero, Real.norm_eq_abs]
      rw [abs_of_nonneg (sq_nonneg _)]
      have hmax_le : max (u (t + h)) 0 ≤ |u (t + h)| := max_le (le_abs_self _) (abs_nonneg _)
      have hsq1 : (max (u (t + h)) 0) ^ 2 ≤ (|u (t + h)|) ^ 2 :=
        pow_le_pow_left₀ (le_max_right _ _) hmax_le 2
      have hsq2 : (|u (t + h)|) ^ 2 ≤ (K * |h|) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hu_h 2
      have hKsq : K ^ 2 * |h| ≤ ε := by
        have h1 : K ^ 2 * |h| < K ^ 2 * (ε / (K ^ 2)) :=
          mul_lt_mul_of_pos_left (by simpa only [sq] using hh) (sq_pos_of_pos hK_pos)
        have h2 : K ^ 2 * (ε / K ^ 2) = ε := by field_simp [(sq_pos_of_pos hK_pos).ne']
        linarith
      have hsq3 : (K * |h|) ^ 2 = K ^ 2 * |h| * |h| := by ring
      have hmul_lt : (K ^ 2 * |h|) * |h| ≤ ε * |h| :=
        mul_le_mul_of_nonneg_right hKsq (abs_nonneg h)
      linarith [hsq1, hsq2, hsq3, hmul_lt]
    · have hu_cont : Continuous u := by fun_prop
      have hev : V =ᶠ[𝓝 t] fun r ↦ (u r) ^ 2 := by
        filter_upwards [hu_cont.continuousAt.eventually (Ioi_mem_nhds hgt)] with r hr
        dsimp only [V]; rw [max_eq_left hr.le]
      have hd : HasDerivAt (fun r ↦ (u r) ^ 2)
          (2 * u t * (-(1 / 2) * (c + 1) * Real.exp (-t / 2))) t := by
        have h := (hu_deriv t).pow 2
        exact h.congr_deriv (by ring)
      have hVt : V t = (u t) ^ 2 := by dsimp only [V]; rw [max_eq_left hgt.le]
      rw [max_eq_left hgt.le, hVt]
      refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
      have hrel : (c + 1) * Real.exp (-t / 2) = u t + 1 := by dsimp only [u]; ring
      calc 2 * u t * (-(1 / 2) * (c + 1) * Real.exp (-t / 2))
          = 2 * u t * (-(1 / 2) * ((c + 1) * Real.exp (-t / 2))) := by ring
        _ = 2 * u t * (-(1 / 2) * (u t + 1)) := by rw [hrel]
        _ = -u t - u t ^ 2 := by ring
  · dsimp only [V]
    rw [max_eq_left (zero_le_one.trans hu_at_M)]
    nlinarith

end Witnesses

end ODE
