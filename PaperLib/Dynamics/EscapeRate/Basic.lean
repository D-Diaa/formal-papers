module

public import PaperLib.Dynamics.Flow.SuspensionMeasure.HoleSurvival
public import PaperLib.Dynamics.HyperbolicMarkovCoding.BranchEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Extended-Real Escape Rates, One-Sided Gibbs Measures, and Shrinking Nested Hole Families

Building on `PaperLib.Dynamics.Flow.SuspensionMeasure.HoleSurvival` and
`PaperLib.Dynamics.HyperbolicMarkovCoding.BranchEntropy`, this module develops the extended-real
escape-rate calculus for discrete-time and continuous-time dynamical systems alongside the symbolic
Gibbs, shrinking-hole, and periodic-cancellation infrastructure on `Dynamics.OneSidedMarkovSpace`:

1. **Extended-real log-survival, escape rates, discretisation, and limit transfer**:
   - `Dynamics.continuousLogSurvival`, `Dynamics.continuousEscapeRate`,
     `Dynamics.discreteLogSurvival`, and `Dynamics.discreteEscapeRate` taking values in `EReal` via
     `ENNReal.log`, yielding unconditional antitonicity in time, monotonicity in the hole, and
     rate `⊤` on finite-time total escape without positivity side conditions.
   - `Dynamics.limsup_one_div_mul_le_of_add_le`,
     `Dynamics.limsup_one_div_mul_eq_one_div_mul_limsup_nat`,
     `Dynamics.continuousEscapeRate_le_of_logSurvival_add_le`,
     `Dynamics.continuousEscapeRate_eq_one_div_mul_discreteEscapeRate`,
     `Dynamics.tendsto_toReal_div_of_tendsto_ereal_div`, and
     `Dynamics.tendsto_ereal_of_forall_pos_eventually_gt_lt`.

2. **One-sided symbolic Gibbs measures, shrinking nested hole families, and escape-rate factors**:
   - `Dynamics.IsOneSidedGibbsMeasure`: shift-invariant probability measures satisfying two-sided
     Bowen–Gibbs cylinder bounds for a potential `ψ` and real pressure `P : ℝ`.
   - `Dynamics.IsNestedHoleSeq`: shrinking sequences of finite cylinder unions around a target point
     `z` satisfying monotonicity, singleton intersection, exponential measure decay, linear prefix
     cylinder confinement, and prime-period return absorption.
   - `Dynamics.escapeRateFactor`: the Ferguson–Pollicott periodic-cancellation factor
     `γ(z) ∈ [0, 1]` equal to `1` at non-periodic points and `1 - exp(S_p ψ(z) - p P)` at minimal
     period `p > 0`.

3. **Concrete nontrivial probability and Bernoulli symbolic witnesses**:
   - Geometric shift witnesses on `ℕ` (`Dynamics.exists_discreteEscapeRate_eq_log_two`,
     `Dynamics.exists_continuousEscapeRate_eq_log_two`), subsingleton exclusion
     (`Dynamics.not_isNestedHoleSeq_of_subsingleton`), and binary `(1/2, 1/2)`-Bernoulli witnesses
     on `Dynamics.OneSidedMarkovSpace (Dynamics.FullRel (Fin 2))`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

/-! ### Continuous-Time Survival Complements, Log-Survival, and Escape Rate -/

section ContinuousSurvivalComplements

variable {Λ : Type*} {Φ : ℝ → Λ → Λ} {H : Set Λ} {t : ℝ}

lemma continuousSurvivalSet_eq_biInter :
    continuousSurvivalSet Φ H t = ⋂ s ∈ Icc 0 t, Φ s ⁻¹' Hᶜ := by ext x; simp

@[simp] lemma continuousSurvivalSet_zero : continuousSurvivalSet Φ H 0 = Φ 0 ⁻¹' Hᶜ := by
  ext x; simp

lemma continuousSurvivalSet_zero_of_id (h0 : ∀ x, Φ 0 x = x) :
    continuousSurvivalSet Φ H 0 = Hᶜ := by ext x; simp [h0]

@[simp] lemma continuousSurvivalSet_empty : continuousSurvivalSet Φ ∅ t = univ := by ext x; simp

lemma continuousSurvivalSet_of_neg (ht : t < 0) : continuousSurvivalSet Φ H t = univ := by
  ext x; simp only [mem_continuousSurvivalSet_iff, mem_Icc, mem_univ, iff_true]
  intro s hs; linarith

lemma continuousSurvivalSet_univ_of_nonneg (ht : 0 ≤ t) :
    continuousSurvivalSet Φ univ t = ∅ := by
  ext x; simp only [mem_continuousSurvivalSet_iff, mem_univ, not_true_eq_false,
    mem_empty_iff_false, iff_false]
  push Not; exact ⟨0, ⟨le_rfl, ht⟩, trivial⟩

lemma continuousSurvivalSet_anti_hole {H₁ H₂ : Set Λ} (h : H₁ ⊆ H₂) :
    continuousSurvivalSet Φ H₂ t ⊆ continuousSurvivalSet Φ H₁ t :=
  fun _ hx s hs hmem ↦ hx s hs (h hmem)

end ContinuousSurvivalComplements

section ContinuousEscapeRate

variable {Λ : Type*} [MeasurableSpace Λ] {ν : Measure Λ} {Φ : ℝ → Λ → Λ} {H : Set Λ} {t : ℝ}

/-- Extended-real continuous-time log-survival `K(ν, Φ, H, t) = log(ν(S_cont(Φ, H, t)))` in `EReal`,
taking value `⊥` when the survival set has measure zero. -/
noncomputable def continuousLogSurvival (ν : Measure Λ) (Φ : ℝ → Λ → Λ) (H : Set Λ) (t : ℝ) :
    EReal := ENNReal.log (ν (continuousSurvivalSet Φ H t))

lemma continuousLogSurvival_def (ν : Measure Λ) (Φ : ℝ → Λ → Λ) (H : Set Λ) (t : ℝ) :
    continuousLogSurvival ν Φ H t = ENNReal.log (ν (continuousSurvivalSet Φ H t)) := rfl

@[simp] lemma continuousLogSurvival_empty [IsProbabilityMeasure ν] :
    continuousLogSurvival ν Φ ∅ t = 0 := by simp [continuousLogSurvival]

lemma continuousLogSurvival_nonpos [IsProbabilityMeasure ν] :
    continuousLogSurvival ν Φ H t ≤ 0 := ENNReal.log_le_zero_iff.2 prob_le_one

@[simp] lemma continuousLogSurvival_eq_bot_iff :
    continuousLogSurvival ν Φ H t = ⊥ ↔ ν (continuousSurvivalSet Φ H t) = 0 :=
  ENNReal.log_eq_bot_iff

/-- Continuous-time log-survival is unconditionally antitone in the horizon `t`. -/
theorem continuousLogSurvival_anti {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    continuousLogSurvival ν Φ H t₂ ≤ continuousLogSurvival ν Φ H t₁ :=
  ENNReal.log_monotone (measure_mono (continuousSurvivalSet_anti Φ H h))

lemma antitone_continuousLogSurvival : Antitone (continuousLogSurvival ν Φ H) :=
  fun _ _ h ↦ continuousLogSurvival_anti h

lemma continuousLogSurvival_anti_hole {H₁ H₂ : Set Λ} (h : H₁ ⊆ H₂) :
    continuousLogSurvival ν Φ H₂ t ≤ continuousLogSurvival ν Φ H₁ t :=
  ENNReal.log_monotone (measure_mono (continuousSurvivalSet_anti_hole h))

lemma continuousLogSurvival_eq_coe_log (h0 : ν (continuousSurvivalSet Φ H t) ≠ 0)
    (htop : ν (continuousSurvivalSet Φ H t) ≠ ⊤) :
    continuousLogSurvival ν Φ H t = (Real.log (ν.real (continuousSurvivalSet Φ H t)) : EReal) :=
  ENNReal.log_pos_real h0 htop

/-- Continuous-time escape rate `R(ν, Φ, H) = -limsup_{t → ∞} (1 / t) * continuousLogSurvival`
taking values in `EReal`. -/
noncomputable def continuousEscapeRate (ν : Measure Λ) (Φ : ℝ → Λ → Λ) (H : Set Λ) : EReal :=
  -limsup (fun t : ℝ ↦ ((1 / t : ℝ) : EReal) * continuousLogSurvival ν Φ H t) atTop

lemma continuousEscapeRate_def (ν : Measure Λ) (Φ : ℝ → Λ → Λ) (H : Set Λ) :
    continuousEscapeRate ν Φ H =
      -limsup (fun t : ℝ ↦ ((1 / t : ℝ) : EReal) * continuousLogSurvival ν Φ H t) atTop := rfl

@[simp] lemma continuousEscapeRate_empty [IsProbabilityMeasure ν] :
    continuousEscapeRate ν Φ ∅ = 0 := by simp [continuousEscapeRate]

lemma continuousEscapeRate_nonneg [IsProbabilityMeasure ν] : 0 ≤ continuousEscapeRate ν Φ H := by
  rw [continuousEscapeRate, EReal.neg_nonneg]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact mul_nonpos_of_nonneg_of_nonpos
    (EReal.coe_nonneg.2 (one_div_nonneg.2 ht)) continuousLogSurvival_nonpos

/-- Finite-time total escape yields continuous-time escape rate `⊤`. -/
theorem continuousEscapeRate_eq_top_of_eventually_zero
    (h : ∀ᶠ t : ℝ in atTop, ν (continuousSurvivalSet Φ H t) = 0) :
    continuousEscapeRate ν Φ H = ⊤ := by
  rw [continuousEscapeRate]
  have heq : (fun t : ℝ ↦ ((1 / t : ℝ) : EReal) * continuousLogSurvival ν Φ H t) =ᶠ[atTop]
      fun _ ↦ (⊥ : EReal) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), h] with t ht hzero
    rw [continuousLogSurvival_eq_bot_iff.2 hzero, EReal.coe_mul_bot_of_pos (one_div_pos.2 ht)]
  rw [limsup_congr heq, limsup_const, EReal.neg_bot]

@[simp] lemma continuousEscapeRate_univ : continuousEscapeRate ν Φ univ = ⊤ := by
  refine continuousEscapeRate_eq_top_of_eventually_zero ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [continuousSurvivalSet_univ_of_nonneg ht, measure_empty]

/-- Unconditional hole-monotonicity of `Dynamics.continuousEscapeRate`. -/
theorem continuousEscapeRate_mono_hole {H₁ H₂ : Set Λ} (h : H₁ ⊆ H₂) :
    continuousEscapeRate ν Φ H₁ ≤ continuousEscapeRate ν Φ H₂ := by
  rw [continuousEscapeRate, continuousEscapeRate, EReal.neg_le_neg_iff]
  refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact mul_le_mul_of_nonneg_left (continuousLogSurvival_anti_hole h)
    (EReal.coe_nonneg.2 (one_div_nonneg.2 ht))

end ContinuousEscapeRate

/-! ### Discrete-Time Survival Complements, Log-Survival, and Escape Rate -/

section DiscreteSurvivalComplements

variable {X : Type*} {T : X → X} {H : Set X} {k : ℕ}

lemma discreteSurvivalSet_eq_biInter :
    discreteSurvivalSet T H k = ⋂ i < k, T^[i] ⁻¹' Hᶜ := by ext x; simp

@[simp] lemma discreteSurvivalSet_one : discreteSurvivalSet T H 1 = Hᶜ := by ext x; simp

@[simp] lemma discreteSurvivalSet_empty : discreteSurvivalSet T ∅ k = univ := by ext x; simp

lemma discreteSurvivalSet_succ :
    discreteSurvivalSet T H (k + 1) = discreteSurvivalSet T H k ∩ T^[k] ⁻¹' Hᶜ := by
  ext x; simp only [mem_discreteSurvivalSet_iff, mem_inter_iff, mem_preimage, mem_compl_iff]
  refine ⟨fun hx ↦ ⟨fun i hi ↦ hx i (Nat.lt_succ_of_lt hi), hx k (Nat.lt_succ_self k)⟩, ?_⟩
  rintro ⟨hx, hxk⟩ i hi
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
  · exact hx i hlt
  · exact hxk

lemma discreteSurvivalSet_add (m n : ℕ) :
    discreteSurvivalSet T H (m + n) =
      discreteSurvivalSet T H m ∩ T^[m] ⁻¹' discreteSurvivalSet T H n := by
  ext x; simp only [mem_discreteSurvivalSet_iff, mem_inter_iff, mem_preimage]
  refine ⟨fun hx ↦ ⟨fun i hi ↦ hx i (Nat.lt_add_right n hi), fun j hj ↦ ?_⟩, ?_⟩
  · rw [← Function.iterate_add_apply, Nat.add_comm]; exact hx (m + j) (Nat.add_lt_add_left hj m)
  · rintro ⟨hm, hn⟩ i hi
    rcases lt_or_ge i m with hlt | hge
    · exact hm i hlt
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
      have h := hn j (Nat.lt_of_add_lt_add_left hi)
      rwa [← Function.iterate_add_apply, Nat.add_comm] at h

lemma discreteSurvivalSet_univ_of_pos (hk : 0 < k) : discreteSurvivalSet T univ k = ∅ := by
  ext x; simp only [mem_discreteSurvivalSet_iff, mem_univ, not_true_eq_false,
    mem_empty_iff_false, iff_false]
  push Not; exact ⟨0, hk, trivial⟩

lemma discreteSurvivalSet_anti_hole {H₁ H₂ : Set X} (h : H₁ ⊆ H₂) :
    discreteSurvivalSet T H₂ k ⊆ discreteSurvivalSet T H₁ k :=
  fun _ hx i hi hmem ↦ hx i hi (h hmem)

@[measurability] lemma _root_.MeasurableSet.discreteSurvivalSet [MeasurableSpace X]
    (hH : MeasurableSet H) (hT : Measurable T) (k : ℕ) :
    MeasurableSet (discreteSurvivalSet T H k) := by
  rw [discreteSurvivalSet_eq_biInter]
  exact MeasurableSet.biInter (to_countable _) fun i _ ↦ (hT.iterate i) hH.compl

end DiscreteSurvivalComplements

section DiscreteEscapeRate

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X} {H : Set X} {k : ℕ}

/-- Extended-real discrete-time log-survival `K_disc(μ, T, H, k) = log(μ(S_disc(T, H, k)))`
in `EReal`. -/
noncomputable def discreteLogSurvival (μ : Measure X) (T : X → X) (H : Set X) (k : ℕ) : EReal :=
  ENNReal.log (μ (discreteSurvivalSet T H k))

lemma discreteLogSurvival_def (μ : Measure X) (T : X → X) (H : Set X) (k : ℕ) :
    discreteLogSurvival μ T H k = ENNReal.log (μ (discreteSurvivalSet T H k)) := rfl

@[simp] lemma discreteLogSurvival_zero [IsProbabilityMeasure μ] :
    discreteLogSurvival μ T H 0 = 0 := by simp [discreteLogSurvival]

@[simp] lemma discreteLogSurvival_empty [IsProbabilityMeasure μ] :
    discreteLogSurvival μ T ∅ k = 0 := by simp [discreteLogSurvival]

lemma discreteLogSurvival_nonpos [IsProbabilityMeasure μ] :
    discreteLogSurvival μ T H k ≤ 0 := ENNReal.log_le_zero_iff.2 prob_le_one

@[simp] lemma discreteLogSurvival_eq_bot_iff :
    discreteLogSurvival μ T H k = ⊥ ↔ μ (discreteSurvivalSet T H k) = 0 := ENNReal.log_eq_bot_iff

/-- Discrete-time log-survival is unconditionally antitone in the horizon `k`. -/
theorem discreteLogSurvival_anti {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    discreteLogSurvival μ T H k₂ ≤ discreteLogSurvival μ T H k₁ :=
  ENNReal.log_monotone (measure_mono (discreteSurvivalSet_anti T H h))

lemma antitone_discreteLogSurvival : Antitone (discreteLogSurvival μ T H) :=
  fun _ _ h ↦ discreteLogSurvival_anti h

lemma discreteLogSurvival_anti_hole {H₁ H₂ : Set X} (h : H₁ ⊆ H₂) :
    discreteLogSurvival μ T H₂ k ≤ discreteLogSurvival μ T H₁ k :=
  ENNReal.log_monotone (measure_mono (discreteSurvivalSet_anti_hole h))

lemma discreteLogSurvival_eq_coe_log (h0 : μ (discreteSurvivalSet T H k) ≠ 0)
    (htop : μ (discreteSurvivalSet T H k) ≠ ⊤) :
    discreteLogSurvival μ T H k = (Real.log (μ.real (discreteSurvivalSet T H k)) : EReal) :=
  ENNReal.log_pos_real h0 htop

/-- Discrete-time escape rate `R_disc(μ, T, H) = -limsup_{k → ∞} (1 / k) * discreteLogSurvival`
in `EReal`. -/
noncomputable def discreteEscapeRate (μ : Measure X) (T : X → X) (H : Set X) : EReal :=
  -limsup (fun k : ℕ ↦ ((1 / (k : ℝ) : ℝ) : EReal) * discreteLogSurvival μ T H k) atTop

lemma discreteEscapeRate_def (μ : Measure X) (T : X → X) (H : Set X) :
    discreteEscapeRate μ T H =
      -limsup (fun k : ℕ ↦ ((1 / (k : ℝ) : ℝ) : EReal) * discreteLogSurvival μ T H k) atTop := rfl

@[simp] lemma discreteEscapeRate_empty [IsProbabilityMeasure μ] :
    discreteEscapeRate μ T ∅ = 0 := by simp [discreteEscapeRate]

lemma discreteEscapeRate_nonneg [IsProbabilityMeasure μ] : 0 ≤ discreteEscapeRate μ T H := by
  rw [discreteEscapeRate, EReal.neg_nonneg]
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards with k
  exact mul_nonpos_of_nonneg_of_nonpos
    (EReal.coe_nonneg.2 (one_div_nonneg.2 (Nat.cast_nonneg k))) discreteLogSurvival_nonpos

/-- Finite-time total escape yields discrete-time escape rate `⊤`. -/
theorem discreteEscapeRate_eq_top_of_eventually_zero
    (h : ∀ᶠ k : ℕ in atTop, μ (discreteSurvivalSet T H k) = 0) :
    discreteEscapeRate μ T H = ⊤ := by
  rw [discreteEscapeRate]
  have heq : (fun k : ℕ ↦ ((1 / (k : ℝ) : ℝ) : EReal) * discreteLogSurvival μ T H k) =ᶠ[atTop]
      fun _ ↦ (⊥ : EReal) := by
    filter_upwards [eventually_ge_atTop 1, h] with k hk hzero
    rw [discreteLogSurvival_eq_bot_iff.2 hzero,
      EReal.coe_mul_bot_of_pos (one_div_pos.2 (Nat.cast_pos.2 hk))]
  rw [limsup_congr heq, limsup_const, EReal.neg_bot]

@[simp] lemma discreteEscapeRate_univ : discreteEscapeRate μ T univ = ⊤ := by
  refine discreteEscapeRate_eq_top_of_eventually_zero ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  rw [discreteSurvivalSet_univ_of_pos hk, measure_empty]

/-- Unconditional hole-monotonicity of `Dynamics.discreteEscapeRate`. -/
theorem discreteEscapeRate_mono_hole {H₁ H₂ : Set X} (h : H₁ ⊆ H₂) :
    discreteEscapeRate μ T H₁ ≤ discreteEscapeRate μ T H₂ := by
  rw [discreteEscapeRate, discreteEscapeRate, EReal.neg_le_neg_iff]
  refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards with k
  exact mul_le_mul_of_nonneg_left (discreteLogSurvival_anti_hole h)
    (EReal.coe_nonneg.2 (one_div_nonneg.2 (Nat.cast_nonneg k)))

end DiscreteEscapeRate

/-! ### Unconditional `EReal` `limsup` Comparison, Discretisation, and Limit Transfer -/

section ERealLimsup

private lemma add_coe_add_neg_coe (a : EReal) (c : ℝ) :
    a + (c : EReal) + ((-c : ℝ) : EReal) = a := by
  cases a with | bot | top => simp | coe r => norm_cast; ring

private lemma coe_mul_add_coe {t : ℝ} (ht : 0 < t) (a : EReal) (c : ℝ) :
    (t : EReal) * (a + (c : EReal)) = (t : EReal) * a + ((t * c : ℝ) : EReal) := by
  cases a with
  | bot => simp [EReal.coe_mul_bot_of_pos ht]
  | top => rw [EReal.top_add_coe, EReal.coe_mul_top_of_pos ht, EReal.top_add_coe]
  | coe r => norm_cast; ring

/-- Additive finite constant offsets between `EReal`-valued functions vanish after scaling by
`1 / t` and taking `limsup` as `t → ∞`, unconditionally (including at `⊥` and `⊤`). -/
theorem limsup_one_div_mul_le_of_add_le {g₁ g₂ : ℝ → EReal} {c₁ c₂ δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t ≥ δ, g₁ t + (c₁ : EReal) ≤ g₂ t + (c₂ : EReal)) :
    limsup (fun t : ℝ ↦ ((1 / t : ℝ) : EReal) * g₁ t) atTop ≤
      limsup (fun t : ℝ ↦ ((1 / t : ℝ) : EReal) * g₂ t) atTop := by
  set c : ℝ := c₂ - c₁
  have hle : (fun t : ℝ ↦ ((1 / t : ℝ) : EReal) * g₁ t) ≤ᶠ[atTop]
      fun t : ℝ ↦ ((1 / t : ℝ) : EReal) * g₂ t + ((c / t : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop δ] with t ht
    have htpos : 0 < t := hδ.trans_le ht
    have h1 : g₁ t ≤ g₂ t + (c : EReal) := by
      have hstep := add_le_add (h t ht) (le_refl ((-c₁ : ℝ) : EReal))
      rw [add_coe_add_neg_coe] at hstep
      refine hstep.trans_eq ?_
      cases g₂ t with | bot | top => simp | coe r => norm_cast; simp [c, sub_eq_add_neg, add_assoc]
    calc ((1 / t : ℝ) : EReal) * g₁ t
        ≤ ((1 / t : ℝ) : EReal) * (g₂ t + (c : EReal)) :=
          mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.2 (one_div_nonneg.2 htpos.le))
      _ = ((1 / t : ℝ) : EReal) * g₂ t + ((c / t : ℝ) : EReal) := by
          rw [coe_mul_add_coe (one_div_pos.2 htpos) (g₂ t) c, one_div_mul_eq_div]
  have hv : limsup (fun t : ℝ ↦ ((c / t : ℝ) : EReal)) atTop = 0 :=
    (show Tendsto (fun t : ℝ ↦ ((c / t : ℝ) : EReal)) atTop (𝓝 (0 : EReal)) by
      simpa [EReal.coe_zero] using
        EReal.tendsto_coe.2 ((tendsto_const_nhds (x := c)).div_atTop tendsto_id)).limsup_eq
  calc limsup (fun t : ℝ ↦ ((1 / t : ℝ) : EReal) * g₁ t) atTop
      ≤ limsup (fun t : ℝ ↦ ((1 / t : ℝ) : EReal) * g₂ t + ((c / t : ℝ) : EReal)) atTop :=
        limsup_le_limsup hle (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ limsup (fun t : ℝ ↦ ((1 / t : ℝ) : EReal) * g₂ t) atTop +
          limsup (fun t : ℝ ↦ ((c / t : ℝ) : EReal)) atTop :=
        EReal.limsup_add_le (Or.inr (by rw [hv]; exact EReal.zero_ne_top))
          (Or.inr (by rw [hv]; exact EReal.zero_ne_bot))
    _ = limsup (fun t : ℝ ↦ ((1 / t : ℝ) : EReal) * g₂ t) atTop := by rw [hv, add_zero]

/-- Discretisation of a continuous-time scaled `EReal` limsup along `k ↦ k * δ` (`δ > 0`) for any
antitone nonpositive function on `[0, ∞)`. -/
theorem limsup_one_div_mul_eq_one_div_mul_limsup_nat {g : ℝ → EReal} {δ : ℝ} (hδ : 0 < δ)
    (hanti : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → g t₂ ≤ g t₁)
    (hnonpos : ∀ t ≥ 0, g t ≤ 0) :
    limsup (fun t : ℝ ↦ ((1 / t : ℝ) : EReal) * g t) atTop =
      ((1 / δ : ℝ) : EReal) *
        limsup (fun k : ℕ ↦ ((1 / (k : ℝ) : ℝ) : EReal) * g ((k : ℝ) * δ)) atTop := by
  let a : ℕ → EReal :=
    fun k ↦ ((1 / δ : ℝ) : EReal) * (((1 / (k : ℝ) : ℝ) : EReal) * g ((k : ℝ) * δ))
  rw [(EReal.limsup_const_mul_of_nonneg_of_ne_top
    (EReal.coe_nonneg.2 (one_div_nonneg.2 hδ.le)) (EReal.coe_ne_top _)).symm]
  change limsup _ atTop = limsup a atTop
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
    rcases le_or_gt (0 : EReal) b with hb0 | hbneg
    · refine (limsup_le_of_le (by isBoundedDefault) ?_).trans hb0
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact mul_nonpos_of_nonneg_of_nonpos
        (EReal.coe_nonneg.2 (one_div_nonneg.2 ht)) (hnonpos t ht)
    · lift b to ℝ using ⟨ne_top_of_lt hbneg, ne_bot_of_gt hb⟩
      obtain ⟨b', hlt1, hlt2⟩ := exists_between hb
      lift b' to ℝ using ⟨ne_top_of_lt (hlt2.trans (EReal.coe_lt_top b)), ne_bot_of_gt hlt1⟩
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hlt1)
      obtain ⟨K₁, hK₁⟩ := exists_nat_gt (-b / (b - b'))
      let K : ℕ := max (max K₀ K₁) 1
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [eventually_ge_atTop ((K : ℝ) * δ)] with t ht
      set k : ℕ := ⌊t / δ⌋₊
      have hK_le : K ≤ k := Nat.le_floor ((le_div_iff₀ hδ).2 ht)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 ((le_max_right _ _).trans hK_le)
      have hkδ_le_t : (k : ℝ) * δ ≤ t := (le_div_iff₀ hδ).1 (Nat.floor_le
        (div_nonneg ((mul_nonneg (Nat.cast_nonneg K) hδ.le).trans ht) hδ.le))
      have ht_lt : t < ((k : ℝ) + 1) * δ := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one (t / δ))
      have ht_pos : 0 < t := lt_of_lt_of_le (mul_pos hk_pos hδ) hkδ_le_t
      have hratio_id : ((1 / (((k : ℝ) + 1) * δ) : ℝ) : EReal) * g ((k : ℝ) * δ) =
          (((k : ℝ) / ((k : ℝ) + 1) : ℝ) : EReal) * a k := by
        dsimp only [a]; rw [← mul_assoc, ← mul_assoc, ← EReal.coe_mul, ← EReal.coe_mul]
        congr 1; apply EReal.coe_eq_coe_iff.2
        have : (k : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hk_pos.ne', hδ.ne']
      have hratio_mul : ((k : ℝ) / ((k : ℝ) + 1)) * b' ≤ b := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        have := (div_lt_iff₀ (sub_pos.2 (EReal.coe_lt_coe_iff.1 hlt2))).1
          (hK₁.trans_le (Nat.cast_le.2 (((le_max_right _ _).trans (le_max_left _ _)).trans hK_le)))
        linarith
      calc ((1 / t : ℝ) : EReal) * g t
          ≤ ((1 / t : ℝ) : EReal) * g ((k : ℝ) * δ) :=
            mul_le_mul_of_nonneg_left (hanti (mul_nonneg hk_pos.le hδ.le) hkδ_le_t)
              (EReal.coe_nonneg.2 (one_div_nonneg.2 ht_pos.le))
        _ ≤ ((1 / (((k : ℝ) + 1) * δ) : ℝ) : EReal) * g ((k : ℝ) * δ) :=
            EReal.mul_le_mul_of_nonpos_right
              (EReal.coe_le_coe_iff.2 (one_div_le_one_div_of_le ht_pos ht_lt.le))
              (hnonpos _ (mul_nonneg hk_pos.le hδ.le))
        _ = (((k : ℝ) / ((k : ℝ) + 1) : ℝ) : EReal) * a k := hratio_id
        _ ≤ (((k : ℝ) / ((k : ℝ) + 1) : ℝ) : EReal) * (b' : EReal) :=
            mul_le_mul_of_nonneg_left
              (hK₀ k (((le_max_left _ _).trans (le_max_left _ _)).trans hK_le)).le
              (EReal.coe_nonneg.2 (div_nonneg hk_pos.le (by linarith)))
        _ = ((((k : ℝ) / ((k : ℝ) + 1)) * b' : ℝ) : EReal) := (EReal.coe_mul _ _).symm
        _ ≤ (b : EReal) := EReal.coe_le_coe_iff.2 hratio_mul
  · let f : ℝ → EReal := fun t ↦ ((1 / t : ℝ) : EReal) * g t
    have hcomp : a = f ∘ fun k : ℕ ↦ (k : ℝ) * δ := by
      funext k; dsimp only [a, f, Function.comp_apply]
      rw [← mul_assoc, ← EReal.coe_mul]
      congr 1; exact EReal.coe_eq_coe_iff.2 (by rw [one_div_mul_one_div, mul_comm δ (k : ℝ)])
    rw [hcomp]
    exact limsup_le_limsup_of_le (Tendsto.atTop_mul_const hδ tendsto_natCast_atTop_atTop)
      (u := f) (by isBoundedDefault) (by isBoundedDefault)

/-- Discrete `d`-step progression discretisation for `Dynamics.discreteEscapeRate`: for `d ≥ 1` and
a probability measure `μ`, the discrete escape rate equals `(1 / d)` times the scaled limsup
sampled along `k ↦ k * d`. -/
theorem discreteEscapeRate_eq_one_div_mul_of_step {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X} {H : Set X} {d : ℕ} (hd : 0 < d) :
    discreteEscapeRate μ T H =
      ((1 / (d : ℝ) : ℝ) : EReal) *
        (-limsup (fun k : ℕ ↦ ((1 / (k : ℝ) : ℝ) : EReal) *
            discreteLogSurvival μ T H (k * d)) atTop) := by
  let g : ℝ → EReal := fun t ↦ if 0 ≤ t then discreteLogSurvival μ T H ⌊t⌋₊ else 0
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hanti : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → g t₂ ≤ g t₁ := fun t₁ t₂ ht₁ h12 ↦ by
    simp only [g, ht₁, ht₁.trans h12, ↓reduceIte]
    exact discreteLogSurvival_anti (Nat.floor_le_floor h12)
  have hnonpos : ∀ t ≥ 0, g t ≤ 0 := fun t ht ↦ by
    simp only [g, ht, ↓reduceIte]; exact discreteLogSurvival_nonpos
  have h1 := limsup_one_div_mul_eq_one_div_mul_limsup_nat one_pos hanti hnonpos
  have h2 := limsup_one_div_mul_eq_one_div_mul_limsup_nat hd_pos hanti hnonpos
  have hg_nat (m : ℕ) : g (m : ℝ) = discreteLogSurvival μ T H m := by
    simp [g, Nat.floor_natCast]
  have hr1 : limsup (fun t : ℝ ↦ ((1 / t : ℝ) : EReal) * g t) atTop =
      limsup (fun k : ℕ ↦ ((1 / (k : ℝ) : ℝ) : EReal) * discreteLogSurvival μ T H k) atTop := by
    rw [h1, div_one, EReal.coe_one, one_mul]
    exact limsup_congr (Eventually.of_forall fun k ↦ by rw [mul_one, hg_nat])
  rw [discreteEscapeRate_def, ← hr1, h2, ← mul_neg]
  congr 2; refine limsup_congr (Eventually.of_forall fun k ↦ ?_)
  rw [show (k : ℝ) * (d : ℝ) = ((k * d : ℕ) : ℝ) by push_cast; rfl, hg_nat]

/-- Additive-offset comparison between continuous-time log-survival functions reverses for
continuous-time escape rates. -/
theorem continuousEscapeRate_le_of_logSurvival_add_le
    {Λ₁ Λ₂ : Type*} [MeasurableSpace Λ₁] [MeasurableSpace Λ₂]
    {ν₁ : Measure Λ₁} {ν₂ : Measure Λ₂} {Φ₁ : ℝ → Λ₁ → Λ₁} {Φ₂ : ℝ → Λ₂ → Λ₂}
    {H₁ : Set Λ₁} {H₂ : Set Λ₂} {c₁ c₂ δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t ≥ δ, continuousLogSurvival ν₁ Φ₁ H₁ t + (c₁ : EReal) ≤
      continuousLogSurvival ν₂ Φ₂ H₂ t + (c₂ : EReal)) :
    continuousEscapeRate ν₂ Φ₂ H₂ ≤ continuousEscapeRate ν₁ Φ₁ H₁ := by
  rw [continuousEscapeRate, continuousEscapeRate, EReal.neg_le_neg_iff]
  exact limsup_one_div_mul_le_of_add_le hδ h

/-- Sampling continuous-time log-survival at multiples `k * δ` (`δ > 0`) identifies
`continuousEscapeRate` with `(1 / δ)` times `discreteEscapeRate`. -/
theorem continuousEscapeRate_eq_one_div_mul_discreteEscapeRate
    {Λ X : Type*} [MeasurableSpace Λ] [MeasurableSpace X]
    {ν : Measure Λ} [IsProbabilityMeasure ν] {μ : Measure X}
    {Φ : ℝ → Λ → Λ} {T : X → X} {H_c : Set Λ} {H_d : Set X} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ k : ℕ in atTop,
      discreteLogSurvival μ T H_d k = continuousLogSurvival ν Φ H_c ((k : ℝ) * δ)) :
    continuousEscapeRate ν Φ H_c =
      ((1 / δ : ℝ) : EReal) * discreteEscapeRate μ T H_d := by
  rw [continuousEscapeRate, discreteEscapeRate,
    limsup_one_div_mul_eq_one_div_mul_limsup_nat hδ
      (fun _ _ _ hle ↦ continuousLogSurvival_anti hle)
      (fun _ _ ↦ continuousLogSurvival_nonpos), ← mul_neg]
  congr 2; refine limsup_congr ?_; filter_upwards [h] with k hk; rw [hk]

/-- Transfer from `EReal` ratio convergence `R n / m n → L` (`m n > 0` eventually) to eventual
finiteness of `R n` and real ratio convergence `(R n).toReal / m n → L`. -/
theorem tendsto_toReal_div_of_tendsto_ereal_div {R : ℕ → EReal} {m : ℕ → ℝ} {L : ℝ}
    (hm : ∀ᶠ n in atTop, 0 < m n)
    (hR : Tendsto (fun n ↦ R n / (m n : EReal)) atTop (𝓝 (L : EReal))) :
    (∀ᶠ n in atTop, R n ≠ ⊥ ∧ R n ≠ ⊤) ∧
      Tendsto (fun n ↦ (R n).toReal / m n) atTop (𝓝 L) := by
  have hfin : ∀ᶠ n in atTop, R n ≠ ⊥ ∧ R n ≠ ⊤ := by
    filter_upwards [hm, hR.eventually (eventually_lt_nhds (EReal.coe_lt_top L)),
      hR.eventually (eventually_gt_nhds (EReal.bot_lt_coe L))] with n hmn htop hbot
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · rw [heq, EReal.bot_div_of_pos_ne_top (EReal.coe_pos.2 hmn) (EReal.coe_ne_top _)] at hbot
      exact lt_irrefl _ hbot
    · rw [heq, EReal.top_div_of_pos_ne_top (EReal.coe_pos.2 hmn) (EReal.coe_ne_top _)] at htop
      exact lt_irrefl _ htop
  refine ⟨hfin, ?_⟩
  have htoReal : Tendsto (fun n ↦ (R n / (m n : EReal)).toReal) atTop (𝓝 L) := by
    simpa [Function.comp_def, EReal.toReal_coe] using
      (EReal.tendsto_toReal (EReal.coe_ne_top L) (EReal.coe_ne_bot L)).comp hR
  refine htoReal.congr' ?_
  filter_upwards [hfin] with n ⟨hbot, htop⟩
  conv_lhs => rw [← EReal.coe_toReal htop hbot]
  rw [← EReal.coe_div, EReal.toReal_coe]

/-- Two-sided `ε`-bracket convergence criterion in `EReal` to a finite real limit `L`. -/
theorem tendsto_ereal_of_forall_pos_eventually_gt_lt {α : Type*} {l : Filter α}
    {a : α → EReal} {L : ℝ}
    (h : ∀ ε > 0, ∀ᶠ x in l, ((L - ε : ℝ) : EReal) < a x ∧ a x < ((L + ε : ℝ) : EReal)) :
    Tendsto a l (𝓝 (L : EReal)) := by
  rw [EReal.nhds_coe, tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [mem_map, Metric.mem_nhds_iff] at hs
  obtain ⟨ε, hε, hball⟩ := hs
  filter_upwards [h ε hε] with x ⟨hlo, hhi⟩
  have hne_bot : a x ≠ ⊥ := ne_bot_of_gt hlo
  have hne_top : a x ≠ ⊤ := ne_top_of_lt hhi
  have hxs := hball (show (a x).toReal ∈ Metric.ball L ε by
    rw [Real.ball_eq_Ioo]
    exact ⟨by rwa [← EReal.coe_lt_coe_iff, EReal.coe_toReal hne_top hne_bot],
      by rwa [← EReal.coe_lt_coe_iff, EReal.coe_toReal hne_top hne_bot]⟩)
  rwa [mem_preimage, EReal.coe_toReal hne_top hne_bot] at hxs

end ERealLimsup

/-! ### One-Sided Symbolic Gibbs Measures, Nested Hole Families, and Escape-Rate Factor -/

section SymbolicGibbsAndNested

variable {ι : Type*} [MeasurableSpace ι] {T : ι → ι → Prop}

/-- A Borel probability measure `μ` on `OneSidedMarkovSpace T` is a one-sided Gibbs measure for
potential `ψ` and pressure `P : ℝ` if `μ` is `oneSidedMarkovShift T`-invariant and satisfies
uniform positive Bowen–Gibbs cylinder bounds for all `n ≥ 1` and `x`. -/
def IsOneSidedGibbsMeasure (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (P : ℝ)
    (μ : Measure (OneSidedMarkovSpace T)) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving (oneSidedMarkovShift T) μ μ ∧
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 1 ≤ n → ∀ x : OneSidedMarkovSpace T,
      c₁ ≤ μ.real (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1)) /
          Real.exp (-P * (n : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ n x) ∧
        μ.real (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1)) /
          Real.exp (-P * (n : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ n x) ≤ c₂

lemma isOneSidedGibbsMeasure_def (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (P : ℝ)
    (μ : Measure (OneSidedMarkovSpace T)) :
    IsOneSidedGibbsMeasure T ψ P μ =
      (IsProbabilityMeasure μ ∧ MeasurePreserving (oneSidedMarkovShift T) μ μ ∧
        ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 1 ≤ n → ∀ x : OneSidedMarkovSpace T,
          c₁ ≤ μ.real (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1)) /
              Real.exp (-P * (n : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ n x) ∧
            μ.real (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1)) /
              Real.exp (-P * (n : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ n x) ≤ c₂) := rfl

@[simp, grind =] lemma isOneSidedGibbsMeasure_iff {ψ : OneSidedMarkovSpace T → ℝ} {P : ℝ}
    {μ : Measure (OneSidedMarkovSpace T)} :
    IsOneSidedGibbsMeasure T ψ P μ ↔
      IsProbabilityMeasure μ ∧ MeasurePreserving (oneSidedMarkovShift T) μ μ ∧
        ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, 1 ≤ n → ∀ x : OneSidedMarkovSpace T,
          c₁ ≤ μ.real (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1)) /
              Real.exp (-P * (n : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ n x) ∧
            μ.real (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1)) /
              Real.exp (-P * (n : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ n x) ≤ c₂ := Iff.rfl

/-- Equivalent `∀ n : ℕ` formulation of `Dynamics.IsOneSidedGibbsMeasure`. -/
theorem isOneSidedGibbsMeasure_iff_forall_nat {ψ : OneSidedMarkovSpace T → ℝ} {P : ℝ}
    {μ : Measure (OneSidedMarkovSpace T)} :
    IsOneSidedGibbsMeasure T ψ P μ ↔
      IsProbabilityMeasure μ ∧ MeasurePreserving (oneSidedMarkovShift T) μ μ ∧
        ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, ∀ x : OneSidedMarkovSpace T,
          c₁ ≤ μ.real (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1)) /
              Real.exp (-P * (n : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ n x) ∧
            μ.real (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1)) /
              Real.exp (-P * (n : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ n x) ≤ c₂ := by
  refine ⟨fun ⟨hprob, hmp, c₁, hc₁, c₂, hc₂, hb⟩ ↦ ⟨hprob, hmp, min c₁ 1, lt_min hc₁ one_pos,
      max c₂ 1, lt_max_of_lt_left hc₂, fun n x ↦ ?_⟩,
    fun ⟨hprob, hmp, c₁, hc₁, c₂, hc₂, hb⟩ ↦ ⟨hprob, hmp, c₁, hc₁, c₂, hc₂, fun n _ x ↦ hb n x⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hu : oneSidedCylinder T (fun j : Fin 0 ↦ x.1 j.1) = univ := by
      ext y; simp [oneSidedCylinder_def]
    simp [hu]
  · exact ⟨(min_le_left _ _).trans (hb n hn x).1, (hb n hn x).2.trans (le_max_left _ _)⟩

lemma IsOneSidedGibbsMeasure.exists_pos_mul_bounds {ψ : OneSidedMarkovSpace T → ℝ} {P : ℝ}
    {μ : Measure (OneSidedMarkovSpace T)} (hμ : IsOneSidedGibbsMeasure T ψ P μ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ n : ℕ, ∀ x : OneSidedMarkovSpace T,
      c₁ * Real.exp (-P * (n : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ n x) ≤
          μ.real (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1)) ∧
        μ.real (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1)) ≤
          c₂ * Real.exp (-P * (n : ℝ) + birkhoffSum (oneSidedMarkovShift T) ψ n x) := by
  obtain ⟨_, _, c₁, hc₁, c₂, hc₂, hb⟩ := isOneSidedGibbsMeasure_iff_forall_nat.mp hμ
  exact ⟨c₁, hc₁, c₂, hc₂, fun n x ↦ ⟨(le_div_iff₀ (Real.exp_pos _)).mp (hb n x).1,
    (div_le_iff₀ (Real.exp_pos _)).mp (hb n x).2⟩⟩

lemma IsOneSidedGibbsMeasure.cylinder_measureReal_pos {ψ : OneSidedMarkovSpace T → ℝ} {P : ℝ}
    {μ : Measure (OneSidedMarkovSpace T)} (hμ : IsOneSidedGibbsMeasure T ψ P μ)
    (x : OneSidedMarkovSpace T) (n : ℕ) :
    0 < μ.real (oneSidedCylinder T (fun j : Fin n ↦ x.1 j.1)) := by
  obtain ⟨c₁, hc₁, _, _, hb⟩ := hμ.exists_pos_mul_bounds
  exact (mul_pos hc₁ (Real.exp_pos _)).trans_le (hb n x).1

/-- Ferguson–Pollicott nested shrinking hole condition around `z : OneSidedMarkovSpace T` with
respect to `μ`: finite unions of length-`n` cylinders, monotone shrinking to `{z}`, exponential
measure decay, linear prefix cylinder confinement, and prime-period return absorption. -/
def IsNestedHoleSeq (T : ι → ι → Prop) (μ : Measure (OneSidedMarkovSpace T))
    (I : ℕ → Set (OneSidedMarkovSpace T)) (z : OneSidedMarkovSpace T) : Prop :=
  (∀ n : ℕ, ∃ S : Finset (Fin n → ι), I n = ⋃ w ∈ S, oneSidedCylinder T w) ∧
  (∀ n : ℕ, I (n + 1) ⊆ I n) ∧
  (⋂ n : ℕ, I n) = {z} ∧
  (∃ c > 0, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ, μ.real (I n) ≤ c * ρ ^ n) ∧
  (∃ l : ℕ → ℕ, ∃ κ > 0,
    (∀ n : ℕ, 1 ≤ n → κ < (l n : ℝ) / (n : ℝ) ∧ (l n : ℝ) / (n : ℝ) ≤ 1) ∧
    ∀ n : ℕ, I n ⊆ oneSidedCylinder T (fun j : Fin (l n) ↦ z.1 j.1)) ∧
  (∀ p : ℕ, 0 < p → Function.minimalPeriod (oneSidedMarkovShift T) z = p →
    ∀ᶠ n in atTop,
      (oneSidedMarkovShift T)^[p] ⁻¹' I n ∩
        oneSidedCylinder T (fun j : Fin p ↦ z.1 j.1) ⊆ I n)

lemma isNestedHoleSeq_def (T : ι → ι → Prop) (μ : Measure (OneSidedMarkovSpace T))
    (I : ℕ → Set (OneSidedMarkovSpace T)) (z : OneSidedMarkovSpace T) :
    IsNestedHoleSeq T μ I z =
      ((∀ n : ℕ, ∃ S : Finset (Fin n → ι), I n = ⋃ w ∈ S, oneSidedCylinder T w) ∧
        (∀ n : ℕ, I (n + 1) ⊆ I n) ∧ (⋂ n : ℕ, I n) = {z} ∧
        (∃ c > 0, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ, μ.real (I n) ≤ c * ρ ^ n) ∧
        (∃ l : ℕ → ℕ, ∃ κ > 0,
          (∀ n : ℕ, 1 ≤ n → κ < (l n : ℝ) / (n : ℝ) ∧ (l n : ℝ) / (n : ℝ) ≤ 1) ∧
          ∀ n : ℕ, I n ⊆ oneSidedCylinder T (fun j : Fin (l n) ↦ z.1 j.1)) ∧
        (∀ p : ℕ, 0 < p → Function.minimalPeriod (oneSidedMarkovShift T) z = p →
          ∀ᶠ n in atTop, (oneSidedMarkovShift T)^[p] ⁻¹' I n ∩
            oneSidedCylinder T (fun j : Fin p ↦ z.1 j.1) ⊆ I n)) := rfl

lemma IsNestedHoleSeq.mem {μ : Measure (OneSidedMarkovSpace T)}
    {I : ℕ → Set (OneSidedMarkovSpace T)} {z : OneSidedMarkovSpace T}
    (h : IsNestedHoleSeq T μ I z) (n : ℕ) : z ∈ I n :=
  mem_iInter.mp (h.2.2.1.symm ▸ mem_singleton z) n

lemma IsNestedHoleSeq.antitone {μ : Measure (OneSidedMarkovSpace T)}
    {I : ℕ → Set (OneSidedMarkovSpace T)} {z : OneSidedMarkovSpace T}
    (h : IsNestedHoleSeq T μ I z) : Antitone I := antitone_nat_of_succ_le h.2.1

/-- Every set `I n` in a nested hole sequence contains the prefix cylinder `[z]_n`. -/
theorem IsNestedHoleSeq.cylinder_subset {μ : Measure (OneSidedMarkovSpace T)}
    {I : ℕ → Set (OneSidedMarkovSpace T)} {z : OneSidedMarkovSpace T}
    (h : IsNestedHoleSeq T μ I z) (n : ℕ) :
    oneSidedCylinder T (fun j : Fin n ↦ z.1 j.1) ⊆ I n := by
  obtain ⟨S, hI⟩ := h.1 n; have hz : z ∈ I n := h.mem n; rw [hI, mem_iUnion₂] at hz
  obtain ⟨w, hwS, hzw⟩ := hz
  rw [hI]; refine subset_biUnion_of_mem (u := oneSidedCylinder T) hwS |>.trans' fun y hy j ↦ ?_
  exact (hy j).trans (hzw j)

lemma IsNestedHoleSeq.measurableSet [MeasurableSingletonClass ι]
    {μ : Measure (OneSidedMarkovSpace T)} {I : ℕ → Set (OneSidedMarkovSpace T)}
    {z : OneSidedMarkovSpace T} (h : IsNestedHoleSeq T μ I z) (n : ℕ) :
    MeasurableSet (I n) := by
  obtain ⟨S, hI⟩ := h.1 n; rw [hI]
  exact S.measurableSet_biUnion fun w _ ↦ measurableSet_oneSidedCylinder T w

lemma IsNestedHoleSeq.measureReal_pos_of_isOneSidedGibbsMeasure
    {ψ : OneSidedMarkovSpace T → ℝ} {P : ℝ} {μ : Measure (OneSidedMarkovSpace T)}
    {I : ℕ → Set (OneSidedMarkovSpace T)} {z : OneSidedMarkovSpace T}
    (h : IsNestedHoleSeq T μ I z) (hμ : IsOneSidedGibbsMeasure T ψ P μ) (n : ℕ) :
    0 < μ.real (I n) := by
  have := hμ.1
  exact (hμ.cylinder_measureReal_pos z n).trans_le (measureReal_mono (h.cylinder_subset n))

lemma IsNestedHoleSeq.tendsto_measureReal_zero {μ : Measure (OneSidedMarkovSpace T)}
    {I : ℕ → Set (OneSidedMarkovSpace T)} {z : OneSidedMarkovSpace T}
    (h : IsNestedHoleSeq T μ I z) : Tendsto (fun n ↦ μ.real (I n)) atTop (𝓝 0) := by
  obtain ⟨c, _, ρ, hρ₀, hρ₁, hle⟩ := h.2.2.2.1
  exact squeeze_zero (fun _ ↦ measureReal_nonneg) hle
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀.le hρ₁).const_mul c)

/-- On a subsingleton Markov shift (such as `FullRel (Fin 1)`), no sequence can satisfy
`Dynamics.IsNestedHoleSeq` for a probability measure because `I n = univ` has constant measure `1`
contradicting exponential decay. -/
theorem not_isNestedHoleSeq_of_subsingleton [Subsingleton (OneSidedMarkovSpace T)]
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (I : ℕ → Set (OneSidedMarkovSpace T)) (z : OneSidedMarkovSpace T) :
    ¬ IsNestedHoleSeq T μ I z := by
  intro h
  have huniv (n : ℕ) : I n = univ := Set.eq_univ_of_forall fun x ↦ Subsingleton.elim z x ▸ h.mem n
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    simpa [huniv] using h.tendsto_measureReal_zero
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

end SymbolicGibbsAndNested

section EscapeRateFactor

variable {ι : Type*} {T : ι → ι → Prop}

/-- The Ferguson–Pollicott escape-rate factor `γ(x)` on `OneSidedMarkovSpace T` for potential `ψ`
and pressure `P : ℝ`, equal to `1` at non-periodic points and `1 - exp(S_p ψ(x) - p P)` when `x`
has minimal period `p > 0` under `oneSidedMarkovShift T`. -/
noncomputable def escapeRateFactor (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (P : ℝ)
    (x : OneSidedMarkovSpace T) : ℝ :=
  if Function.minimalPeriod (oneSidedMarkovShift T) x = 0 then 1
  else 1 - Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ
          (Function.minimalPeriod (oneSidedMarkovShift T) x) x -
        (Function.minimalPeriod (oneSidedMarkovShift T) x : ℝ) * P)

lemma escapeRateFactor_def (T : ι → ι → Prop) (ψ : OneSidedMarkovSpace T → ℝ) (P : ℝ)
    (x : OneSidedMarkovSpace T) :
    escapeRateFactor T ψ P x =
      if Function.minimalPeriod (oneSidedMarkovShift T) x = 0 then 1
      else 1 - Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ
              (Function.minimalPeriod (oneSidedMarkovShift T) x) x -
            (Function.minimalPeriod (oneSidedMarkovShift T) x : ℝ) * P) := rfl

lemma escapeRateFactor_of_notMem_periodicPts (ψ : OneSidedMarkovSpace T → ℝ) (P : ℝ)
    {x : OneSidedMarkovSpace T} (hx : x ∉ Function.periodicPts (oneSidedMarkovShift T)) :
    escapeRateFactor T ψ P x = 1 := by
  have h0 := Function.minimalPeriod_eq_zero_iff_notMem_periodicPts.mpr hx
  rw [escapeRateFactor_def, h0]; simp

lemma escapeRateFactor_of_minimalPeriod_eq (ψ : OneSidedMarkovSpace T → ℝ) (P : ℝ)
    {x : OneSidedMarkovSpace T} {p : ℕ} (hp : 0 < p)
    (hmin : Function.minimalPeriod (oneSidedMarkovShift T) x = p) :
    escapeRateFactor T ψ P x =
      1 - Real.exp (birkhoffSum (oneSidedMarkovShift T) ψ p x - (p : ℝ) * P) := by
  rw [escapeRateFactor_def, hmin]; simp [hp.ne']

lemma escapeRateFactor_le_one (ψ : OneSidedMarkovSpace T → ℝ) (P : ℝ)
    (x : OneSidedMarkovSpace T) : escapeRateFactor T ψ P x ≤ 1 := by
  rw [escapeRateFactor_def]; split_ifs
  · exact le_rfl
  · linarith [Real.exp_pos (birkhoffSum (oneSidedMarkovShift T) ψ
      (Function.minimalPeriod (oneSidedMarkovShift T) x) x -
      (Function.minimalPeriod (oneSidedMarkovShift T) x : ℝ) * P)]

private lemma birkhoffSum_mul_of_isPeriodicPt {X : Type*} {f : X → X} (ψ : X → ℝ) {x : X}
    {p : ℕ} (hp : Function.IsPeriodicPt f p x) (k : ℕ) :
    birkhoffSum f ψ (k * p) x = (k : ℝ) * birkhoffSum f ψ p x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, birkhoffSum_add_right_apply, ih, (hp.const_mul k).eq, Nat.cast_add,
      Nat.cast_one]; ring

lemma IsOneSidedGibbsMeasure.birkhoffSum_sub_mul_pressure_nonpos_of_isPeriodicPt
    [MeasurableSpace ι] {ψ : OneSidedMarkovSpace T → ℝ} {P : ℝ}
    {μ : Measure (OneSidedMarkovSpace T)} (hμ : IsOneSidedGibbsMeasure T ψ P μ)
    {x : OneSidedMarkovSpace T} {p : ℕ} (hper : Function.IsPeriodicPt (oneSidedMarkovShift T) p x) :
    birkhoffSum (oneSidedMarkovShift T) ψ p x - (p : ℝ) * P ≤ 0 := by
  by_contra hpos; push Not at hpos
  set d : ℝ := birkhoffSum (oneSidedMarkovShift T) ψ p x - (p : ℝ) * P
  obtain ⟨c₁, hc₁, _, _, hb⟩ := hμ.exists_pos_mul_bounds
  have := hμ.1
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (c₁ * d))
  have hb_kp := (hb (k * p) x).1
  have hprob : μ.real (oneSidedCylinder T (fun j : Fin (k * p) ↦ x.1 j.1)) ≤ 1 := by simp
  rw [birkhoffSum_mul_of_isPeriodicPt ψ hper k, Nat.cast_mul,
    show -P * ((k : ℝ) * (p : ℝ)) + (k : ℝ) * birkhoffSum (oneSidedMarkovShift T) ψ p x =
      (k : ℝ) * d by dsimp [d]; ring] at hb_kp
  have hlin : c₁ * (1 + (k : ℝ) * d) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((k : ℝ) * d)]) hc₁.le).trans
      (hb_kp.trans hprob)
  have hgt : 1 < (k : ℝ) * (c₁ * d) := (div_lt_iff₀ (mul_pos hc₁ hpos)).mp hk
  linarith

/-- Under any one-sided Gibbs measure, `escapeRateFactor T ψ P x ∈ [0, 1]` for all `x`. -/
theorem escapeRateFactor_mem_Icc_of_isOneSidedGibbsMeasure [MeasurableSpace ι]
    {ψ : OneSidedMarkovSpace T → ℝ} {P : ℝ} {μ : Measure (OneSidedMarkovSpace T)}
    (hμ : IsOneSidedGibbsMeasure T ψ P μ) (x : OneSidedMarkovSpace T) :
    escapeRateFactor T ψ P x ∈ Icc 0 1 := by
  refine ⟨?_, escapeRateFactor_le_one ψ P x⟩
  rw [escapeRateFactor_def]; split_ifs with h0
  · exact zero_le_one
  · rw [sub_nonneg, Real.exp_le_one_iff]
    exact hμ.birkhoffSum_sub_mul_pressure_nonpos_of_isPeriodicPt
      (Function.isPeriodicPt_minimalPeriod (oneSidedMarkovShift T) x)

end EscapeRateFactor

/-! ### Concrete Probability-Space and Binary Bernoulli Symbolic Witnesses -/

section Witnesses

private noncomputable def halfGeometricMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n

private lemma halfGeometricMeasure_Ici (k : ℕ) :
    halfGeometricMeasure (Ici k) = (2⁻¹ : ℝ≥0∞) ^ k := by
  induction k with
  | zero =>
    rw [halfGeometricMeasure, Measure.sum_apply _ MeasurableSet.of_discrete]
    have hterm (n : ℕ) : ((2⁻¹ : ℝ≥0∞) ^ (n + 1) • Measure.dirac n) (Ici 0) =
        (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞) ^ n := by
      simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, pow_succ']
    simp_rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, pow_zero]
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := ENNReal.sub_eq_of_eq_add (by simp)
      (by rw [← two_mul, ENNReal.mul_inv_cancel (by simp) (by simp)])
    rw [hsub, ENNReal.mul_inv_cancel (by simp) (by simp)]
  | succ k ih =>
    have hunion : Ici k = {k} ∪ Ici (k + 1) := by
      ext n; simp only [mem_Ici, mem_union, mem_singleton_iff]; omega
    have hdisj : Disjoint ({k} : Set ℕ) (Ici (k + 1)) := by
      simp only [disjoint_singleton_left, mem_Ici]; omega
    have hsing : halfGeometricMeasure {k} = (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
      rw [halfGeometricMeasure, Measure.sum_apply _ MeasurableSet.of_discrete, tsum_eq_single k]
      · simp [Measure.dirac_apply' _ MeasurableSet.of_discrete]
      · intro n hn; simp [Measure.dirac_apply' _ MeasurableSet.of_discrete, Ne.symm hn]
    rw [hunion, measure_union hdisj MeasurableSet.of_discrete, hsing] at ih
    have hsplit : (2⁻¹ : ℝ≥0∞) ^ k = (2⁻¹ : ℝ≥0∞) ^ (k + 1) + (2⁻¹ : ℝ≥0∞) ^ (k + 1) := by
      rw [← two_mul, pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    rw [hsplit] at ih; exact (ENNReal.add_right_inj (ENNReal.pow_ne_top (by simp))).1 ih

private lemma isProbabilityMeasure_halfGeometricMeasure :
    IsProbabilityMeasure halfGeometricMeasure :=
  ⟨by rw [show (univ : Set ℕ) = Ici 0 by ext; simp, halfGeometricMeasure_Ici, pow_zero]⟩

private lemma pred_iterate (i n : ℕ) : Nat.pred^[i] n = n - i := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih, Nat.pred_eq_sub_one, Nat.sub_sub, Nat.add_comm]

private lemma discreteEscapeRate_halfGeometricMeasure :
    discreteEscapeRate halfGeometricMeasure Nat.pred {0} = (Real.log 2 : EReal) := by
  have hsurv (k : ℕ) : discreteSurvivalSet Nat.pred {0} k = Ici k := by
    ext n; simp only [mem_discreteSurvivalSet_iff, mem_singleton_iff, pred_iterate, mem_Ici]
    refine ⟨fun hn ↦ ?_, fun hkn i hi ↦ Nat.sub_ne_zero_of_lt (lt_of_lt_of_le hi hkn)⟩
    by_contra hlt; push Not at hlt; exact hn n hlt (Nat.sub_self n)
  have hlog : ENNReal.log (2⁻¹ : ℝ≥0∞) = ((-Real.log 2 : ℝ) : EReal) := by
    rw [ENNReal.log_inv, ENNReal.log_pos_real (by simp) (by simp)]; simp
  rw [discreteEscapeRate]
  have heq : (fun k : ℕ ↦ ((1 / (k : ℝ) : ℝ) : EReal) *
      discreteLogSurvival halfGeometricMeasure Nat.pred {0} k) =ᶠ[atTop]
      fun _ ↦ ((-Real.log 2 : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [discreteLogSurvival, hsurv, halfGeometricMeasure_Ici, ENNReal.log_pow, hlog,
      ← mul_assoc, ← EReal.coe_coe_eq_natCast, ← EReal.coe_mul,
      one_div_mul_cancel (Nat.cast_pos.2 hk).ne', EReal.coe_one, one_mul]
  rw [limsup_congr heq, limsup_const, ← EReal.coe_neg, neg_neg]

/-- Nontrivial witness on `ℕ` with finite positive discrete escape rate `Real.log 2`. -/
theorem exists_discreteEscapeRate_eq_log_two :
    ∃ (μ : Measure ℕ) (_ : IsProbabilityMeasure μ),
      discreteEscapeRate μ Nat.pred {0} = (Real.log 2 : EReal) ∧
        0 < discreteEscapeRate μ Nat.pred {0} ∧ discreteEscapeRate μ Nat.pred {0} < ⊤ :=
  ⟨halfGeometricMeasure, isProbabilityMeasure_halfGeometricMeasure,
    discreteEscapeRate_halfGeometricMeasure,
    by rw [discreteEscapeRate_halfGeometricMeasure, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
       exact Real.log_pos one_lt_two,
    by rw [discreteEscapeRate_halfGeometricMeasure]; exact EReal.coe_lt_top _⟩

/-- Nontrivial witness on `ℕ` with finite positive continuous escape rate `Real.log 2`. -/
theorem exists_continuousEscapeRate_eq_log_two :
    ∃ (μ : Measure ℕ) (_ : IsProbabilityMeasure μ) (Φ : ℝ → ℕ → ℕ),
      continuousEscapeRate μ Φ {0} = (Real.log 2 : EReal) := by
  let Φ : ℝ → ℕ → ℕ := fun t n ↦ Nat.pred^[⌈t⌉₊ - 1] n
  refine ⟨halfGeometricMeasure, isProbabilityMeasure_halfGeometricMeasure, Φ, ?_⟩
  have hprob := isProbabilityMeasure_halfGeometricMeasure
  have hrate := @continuousEscapeRate_eq_one_div_mul_discreteEscapeRate _ _ _ _ _ hprob
    halfGeometricMeasure Φ Nat.pred {0} {0} 1 one_pos (by
      filter_upwards [eventually_ge_atTop 1] with k _
      rw [discreteLogSurvival, continuousLogSurvival, mul_one]
      congr 2; ext n; simp only [mem_discreteSurvivalSet_iff, mem_continuousSurvivalSet_iff,
        mem_Icc, mem_singleton_iff, Φ, pred_iterate]
      refine ⟨fun hn s hs ↦ hn (⌈s⌉₊ - 1) (by have := Nat.ceil_le.2 hs.2; omega), fun hn i hi ↦ ?_⟩
      have h := hn ((i + 1 : ℕ) : ℝ) ⟨Nat.cast_nonneg _, Nat.cast_le.2 hi⟩
      rwa [Nat.ceil_natCast, Nat.add_sub_cancel] at h)
  rw [hrate, div_one, EReal.coe_one, one_mul, discreteEscapeRate_halfGeometricMeasure]

private lemma isProbabilityMeasure_uniformFinTwo :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset (Fin 2))) :=
  ⟨by rw [Measure.uniformOfFinset_apply]; simp [ENNReal.div_self]⟩
attribute [local instance] isProbabilityMeasure_uniformFinTwo

/-- The `(1/2, 1/2)`-Bernoulli product probability measure on
`OneSidedMarkovSpace (FullRel (Fin 2))`. -/
noncomputable def bernoulliOneSidedFullFinTwo : Measure (OneSidedMarkovSpace (FullRel (Fin 2))) :=
  Measure.map (fun x : ℕ → Fin 2 ↦ (⟨x, fun _ ↦ trivial⟩ : OneSidedMarkovSpace (FullRel (Fin 2))))
    (Measure.infinitePi fun _ : ℕ ↦ Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)))

private lemma measurable_mk_fullFinTwo :
    Measurable (fun x : ℕ → Fin 2 ↦
      (⟨x, fun _ ↦ trivial⟩ : OneSidedMarkovSpace (FullRel (Fin 2)))) :=
  Measurable.subtype_mk measurable_id

/-- `Dynamics.bernoulliOneSidedFullFinTwo` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliOneSidedFullFinTwo :
    IsProbabilityMeasure bernoulliOneSidedFullFinTwo :=
  ⟨by rw [bernoulliOneSidedFullFinTwo, Measure.map_apply measurable_mk_fullFinTwo
        MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- Every length-`n` prefix cylinder on `FullRel (Fin 2)` has `bernoulliOneSidedFullFinTwo`-measure
`(1 / 2) ^ n`. -/
@[simp] theorem bernoulliOneSidedFullFinTwo_cylinder {n : ℕ} (w : Fin n → Fin 2) :
    bernoulliOneSidedFullFinTwo (oneSidedCylinder (FullRel (Fin 2)) w) = (1 / 2 : ℝ≥0∞) ^ n := by
  let wExt : ℕ → Fin 2 := fun i ↦ if h : i < n then w ⟨i, h⟩ else 0
  rw [bernoulliOneSidedFullFinTwo,
    Measure.map_apply measurable_mk_fullFinTwo (measurableSet_oneSidedCylinder _ w),
    show (fun x : ℕ → Fin 2 ↦ (⟨x, fun _ ↦ trivial⟩ : OneSidedMarkovSpace (FullRel (Fin 2)))) ⁻¹'
        oneSidedCylinder (FullRel (Fin 2)) w =
      Set.pi (Finset.range n) (fun i ↦ {wExt i}) by
      ext x; simp only [mem_preimage, mem_oneSidedCylinder_iff, Set.mem_pi, Finset.mem_coe,
        Finset.mem_range, mem_singleton_iff, wExt]
      exact ⟨fun hx i hi ↦ by simp [hi, hx ⟨i, hi⟩],
        fun hx j ↦ by simpa [j.2] using hx j.1 j.2⟩,
    Measure.infinitePi_pi _ (fun i _ ↦ MeasurableSet.singleton (wExt i))]
  simp

@[simp] theorem bernoulliOneSidedFullFinTwo_real_cylinder {n : ℕ} (w : Fin n → Fin 2) :
    bernoulliOneSidedFullFinTwo.real (oneSidedCylinder (FullRel (Fin 2)) w) = (1 / 2 : ℝ) ^ n := by
  simp [Measure.real]

/-- `Dynamics.bernoulliOneSidedFullFinTwo` is shift-invariant. -/
theorem measurePreserving_bernoulliOneSidedFullFinTwo :
    MeasurePreserving (oneSidedMarkovShift (FullRel (Fin 2)))
      bernoulliOneSidedFullFinTwo bernoulliOneSidedFullFinTwo := by
  refine ⟨measurable_oneSidedMarkovShift _, ?_⟩
  have hsh : Measurable (fun (x : ℕ → Fin 2) (i : ℕ) ↦ x (i + 1)) := by fun_prop
  rw [bernoulliOneSidedFullFinTwo,
    Measure.map_map (measurable_oneSidedMarkovShift _) measurable_mk_fullFinTwo,
    show oneSidedMarkovShift (FullRel (Fin 2)) ∘
        (fun x : ℕ → Fin 2 ↦ (⟨x, fun _ ↦ trivial⟩ : OneSidedMarkovSpace (FullRel (Fin 2)))) =
      (fun x : ℕ → Fin 2 ↦ (⟨x, fun _ ↦ trivial⟩ : OneSidedMarkovSpace (FullRel (Fin 2)))) ∘
        (fun (x : ℕ → Fin 2) (i : ℕ) ↦ x (i + 1)) from rfl,
    ← Measure.map_map measurable_mk_fullFinTwo hsh]
  congr 1
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply hsh (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
  let e : ℕ ↪ ℕ := ⟨fun i ↦ i + 1, fun _ _ h ↦ Nat.add_right_cancel h⟩
  have hpre : (fun (x : ℕ → Fin 2) (i : ℕ) ↦ x (i + 1)) ⁻¹' Set.pi s t =
      Set.pi (s.map e) (fun j ↦ t (j - 1)) := by
    ext x; simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; rfl
  rw [hpre, Measure.infinitePi_pi _ (fun j _ ↦ ht (j - 1)), Finset.prod_map]
  exact rfl

/-- `Dynamics.bernoulliOneSidedFullFinTwo` is a one-sided Gibbs measure for `ψ = 0` and pressure
`P = log 2`. -/
theorem isOneSidedGibbsMeasure_bernoulliOneSidedFullFinTwo :
    IsOneSidedGibbsMeasure (FullRel (Fin 2)) 0 (Real.log 2) bernoulliOneSidedFullFinTwo := by
  refine ⟨inferInstance, measurePreserving_bernoulliOneSidedFullFinTwo, 1, one_pos, 1, one_pos,
    fun n _ x ↦ ?_⟩
  have h0 : birkhoffSum (oneSidedMarkovShift (FullRel (Fin 2)))
      (0 : OneSidedMarkovSpace (FullRel (Fin 2)) → ℝ) n x = 0 := by simp [birkhoffSum]
  have hexp : Real.exp (-Real.log 2 * (n : ℝ) +
      birkhoffSum (oneSidedMarkovShift (FullRel (Fin 2))) 0 n x) = (1 / 2 : ℝ) ^ n := by
    rw [h0, add_zero, ← Real.log_inv, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast,
      one_div]
  rw [bernoulliOneSidedFullFinTwo_real_cylinder, hexp, div_self (by positivity)]
  exact ⟨le_rfl, le_rfl⟩

/-- For every `z` in the binary full shift, shrinking prefix cylinders `[z]_n` satisfy
`Dynamics.IsNestedHoleSeq` under `bernoulliOneSidedFullFinTwo`. -/
theorem isNestedHoleSeq_bernoulliOneSidedFullFinTwo_cylinder
    (z : OneSidedMarkovSpace (FullRel (Fin 2))) :
    IsNestedHoleSeq (FullRel (Fin 2)) bernoulliOneSidedFullFinTwo
      (fun n ↦ oneSidedCylinder (FullRel (Fin 2)) (fun j : Fin n ↦ z.1 j.1)) z := by
  refine ⟨fun n ↦ ⟨{fun j : Fin n ↦ z.1 j.1}, by simp⟩,
    fun n x hx j ↦ hx ⟨j.1, Nat.lt_succ_of_lt j.2⟩, ?_,
    ⟨1, one_pos, 1 / 2, by norm_num, by norm_num, fun n ↦ by simp⟩,
    ⟨id, 1 / 2, by norm_num, fun n hn ↦ ?_, fun _ ↦ Subset.rfl⟩,
    fun p _ hmin ↦ Eventually.of_forall fun n x ⟨hx1, hx2⟩ j ↦ ?_⟩
  · ext x; simp only [mem_iInter, mem_oneSidedCylinder_iff, mem_singleton_iff, Subtype.ext_iff,
      funext_iff]
    exact ⟨fun h i ↦ h (i + 1) ⟨i, Nat.lt_succ_self i⟩, fun h _ j ↦ h j.1⟩
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [id_eq, div_self hn0]; exact ⟨by norm_num, le_rfl⟩
  · have hper : (oneSidedMarkovShift (FullRel (Fin 2)))^[p] z = z :=
      hmin ▸ Function.iterate_minimalPeriod
    by_cases hjp : j.1 < p
    · exact hx2 ⟨j.1, hjp⟩
    · have hlt : j.1 - p < n := by omega
      have h1 := hx1 ⟨j.1 - p, hlt⟩
      rw [oneSidedMarkovShift_iterate_val_apply, show j.1 - p + p = j.1 by omega] at h1
      have h2 := congrFun (congrArg Subtype.val hper) (j.1 - p)
      rw [oneSidedMarkovShift_iterate_val_apply, show j.1 - p + p = j.1 by omega] at h2
      exact h1.trans h2.symm

end Witnesses

end Dynamics
