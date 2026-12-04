/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Dynamics.Nonautonomous.ImpulsiveSystem.Basic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Zorn
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Carathéodory Impulsive ODE Existence, Maximal Continuation, and Blow-Up Dichotomy

Foundational existence, Zorn continuation, finite-horizon blow-up, and global existence
theory for Carathéodory impulsive differential equations on Banach spaces:

1. **Locally Integrably Bounded Carathéodory Vector Fields**:
   `PaperLib.Dynamics.IsCaratheodoryLocBounded` captures vector fields
   $F : \mathbb{R} \to E \to E$ that are `AEStronglyMeasurable` in $t$, continuous in $\xi$ for
   a.e. $t$, and dominated on every compact rectangle $[a, b] \times \overline{B}(0, R)$ by an
   $L^1([a, b])$ bound, together with constructors from local affine growth
   (`PaperLib.Dynamics.IsCaratheodoryLocBounded.of_affine_growth`) and joint continuity
   (`PaperLib.Dynamics.IsCaratheodoryLocBounded.of_continuous`).
2. **Local Existence via Schauder and Arzelà–Ascoli**:
   On a proper Banach space $E$, `PaperLib.Dynamics.exists_local_caratheodory_solOn_Icc`
   establishes local Carathéodory ODE existence on $[t_0, T_1]$ via Schauder's fixed-point theorem
   and the Arzelà–Ascoli theorem, and `PaperLib.Dynamics.exists_local_caratheodory_impulsiveSol`
   yields local impulsive solutions on $[t_0, T)$ for any `PaperLib.Dynamics.IsImpulseSet`.
3. **Maximal Continuation and Blow-Up Dichotomy**:
   `PaperLib.Dynamics.IsMaximalImpulsiveSolOn` and `PaperLib.Dynamics.exists_maximal_impulsiveSol`
   construct maximal right continuations via Zorn's lemma. Whenever a maximal solution has finite
   horizon $T < \infty$, its trajectory is unbounded
   (`PaperLib.Dynamics.not_isBounded_of_maximal_lt_top`) and its norm diverges to $+\infty$ as
   $t \to T^-$ (`PaperLib.Dynamics.tendsto_norm_atTop_of_maximal_lt_top`).
4. **Global Existence under Local Affine Growth**:
   Under local affine growth $\|F(t, \xi)\| \le \alpha \|\xi\| + \beta$ on compact intervals,
   every maximal impulsive solution is global
   (`PaperLib.Dynamics.eq_top_of_maximal_of_affine_growth`), yielding global existence from any
   initial state (`PaperLib.Dynamics.exists_global_impulsiveSol_of_affine_growth`).

## Main declarations

* `PaperLib.Dynamics.IsCaratheodoryLocBounded`, `PaperLib.Dynamics.isCaratheodoryLocBounded_def`,
  `PaperLib.Dynamics.isCaratheodoryLocBounded_iff`,
  `PaperLib.Dynamics.IsCaratheodoryLocBounded.of_affine_growth`,
  `PaperLib.Dynamics.IsCaratheodoryLocBounded.of_continuous`: locally integrably bounded
  Carathéodory vector fields.
* `PaperLib.Dynamics.IsMaximalImpulsiveSolOn`, `PaperLib.Dynamics.isMaximalImpulsiveSolOn_def`,
  `PaperLib.Dynamics.isMaximalImpulsiveSolOn_iff`,
  `PaperLib.Dynamics.IsMaximalImpulsiveSolOn.isImpulsiveSolOn`,
  `PaperLib.Dynamics.exists_maximal_impulsiveSol`: maximal impulsive solutions via Zorn's lemma.
* `PaperLib.Dynamics.exists_local_caratheodory_solOn_Icc`,
  `PaperLib.Dynamics.exists_local_caratheodory_impulsiveSol`: local Carathéodory ODE and impulsive
  existence on proper Banach spaces.
* `PaperLib.Dynamics.not_isBounded_of_maximal_lt_top`,
  `PaperLib.Dynamics.tendsto_norm_atTop_of_maximal_lt_top`: boundedness and norm blow-up dichotomy
  at finite maximal horizons.
* `PaperLib.Dynamics.eq_top_of_maximal_of_affine_growth`,
  `PaperLib.Dynamics.exists_global_impulsiveSol_of_affine_growth`: global existence under local
  affine growth.
-/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal

namespace PaperLib.Dynamics

/-- A vector field $F : \mathbb{R} \to E \to E$ is **locally integrably bounded Carathéodory**
(`IsCaratheodoryLocBounded F`) if $t \mapsto F(t, \xi)$ is `AEStronglyMeasurable` for every
$\xi \in E$, $\xi \mapsto F(t, \xi)$ is continuous for a.e. $t \in \mathbb{R}$, and on every
compact rectangle $[a, b] \times \overline{B}(0, R)$ ($a \le b$, $R \ge 0$), $\|F(t, \xi)\|$ is
dominated a.e. by an integrable function $m \in L^1([a, b])$. -/
@[expose] def IsCaratheodoryLocBounded {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → E → E) : Prop :=
  (∀ ξ : E, MeasureTheory.AEStronglyMeasurable (fun t ↦ F t ξ) MeasureTheory.volume) ∧
    (∀ᵐ t ∂MeasureTheory.volume, Continuous (F t)) ∧
    ∀ a b R : ℝ, a ≤ b → 0 ≤ R →
      ∃ m : ℝ → ℝ, MeasureTheory.IntegrableOn m (Set.Icc a b) ∧
        ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc a b),
          ∀ ξ ∈ Metric.closedBall (0 : E) R, ‖F t ξ‖ ≤ m t

/-- Definitional unfolding of `PaperLib.Dynamics.IsCaratheodoryLocBounded`. -/
theorem isCaratheodoryLocBounded_def {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → E → E) :
    IsCaratheodoryLocBounded F =
      ((∀ ξ : E, MeasureTheory.AEStronglyMeasurable (fun t ↦ F t ξ) MeasureTheory.volume) ∧
        (∀ᵐ t ∂MeasureTheory.volume, Continuous (F t)) ∧
        ∀ a b R : ℝ, a ≤ b → 0 ≤ R →
          ∃ m : ℝ → ℝ, MeasureTheory.IntegrableOn m (Set.Icc a b) ∧
            ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc a b),
              ∀ ξ ∈ Metric.closedBall (0 : E) R, ‖F t ξ‖ ≤ m t) := rfl

@[grind =]
theorem isCaratheodoryLocBounded_iff {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → E → E} :
    IsCaratheodoryLocBounded F ↔
      (∀ ξ : E, MeasureTheory.AEStronglyMeasurable (fun t ↦ F t ξ) MeasureTheory.volume) ∧
        (∀ᵐ t ∂MeasureTheory.volume, Continuous (F t)) ∧
        ∀ a b R : ℝ, a ≤ b → 0 ≤ R →
          ∃ m : ℝ → ℝ, MeasureTheory.IntegrableOn m (Set.Icc a b) ∧
            ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc a b),
              ∀ ξ ∈ Metric.closedBall (0 : E) R, ‖F t ξ‖ ≤ m t := Iff.rfl

/-- Carathéodory vector fields with local affine growth `‖F t ξ‖ ≤ α * ‖ξ‖ + β` on compact
intervals satisfy `PaperLib.Dynamics.IsCaratheodoryLocBounded`. -/
theorem IsCaratheodoryLocBounded.of_affine_growth {E : Type*} [NormedAddCommGroup E]
    {F : ℝ → E → E}
    (hmeas : ∀ ξ : E, MeasureTheory.AEStronglyMeasurable (fun t ↦ F t ξ) MeasureTheory.volume)
    (hcont : ∀ᵐ t ∂MeasureTheory.volume, Continuous (F t))
    (haff : ∀ a b : ℝ, a ≤ b → ∃ α β : ℝ,
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc a b), ∀ ξ : E, ‖F t ξ‖ ≤ α * ‖ξ‖ + β) :
    IsCaratheodoryLocBounded F := by
  refine ⟨hmeas, hcont, fun a b R hab _ ↦ ?_⟩
  obtain ⟨α, β, h⟩ := haff a b hab
  refine ⟨fun _ ↦ |α| * R + |β|, integrableOn_const (hs := measure_Icc_lt_top.ne), ?_⟩
  filter_upwards [h] with t ht ξ hξ
  have hξ_le : ‖ξ‖ ≤ R := by simpa [Metric.mem_closedBall] using hξ
  calc ‖F t ξ‖
    _ ≤ α * ‖ξ‖ + β := ht ξ
    _ ≤ |α| * ‖ξ‖ + |β| := add_le_add (mul_le_mul_of_nonneg_right (le_abs_self α) (norm_nonneg ξ))
        (le_abs_self β)
    _ ≤ |α| * R + |β| := add_le_add (mul_le_mul_of_nonneg_left hξ_le (abs_nonneg α)) le_rfl

/-- Jointly continuous vector fields on a proper normed space satisfy
`PaperLib.Dynamics.IsCaratheodoryLocBounded`. -/
theorem IsCaratheodoryLocBounded.of_continuous {E : Type*} [NormedAddCommGroup E]
    [ProperSpace E] {F : ℝ → E → E}
    (hcont : Continuous (Function.uncurry F)) :
    IsCaratheodoryLocBounded F := by
  refine ⟨fun ξ ↦ (hcont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable,
    Eventually.of_forall fun t ↦ hcont.comp (continuous_const.prodMk continuous_id),
    fun a b R _ _ ↦ ?_⟩
  have hK : IsCompact (Set.Icc a b ×ˢ Metric.closedBall (0 : E) R) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨fun _ ↦ M, integrableOn_const (hs := measure_Icc_lt_top.ne), ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht ξ hξ
  exact hM (t, ξ) ⟨ht, hξ⟩

private lemma IsCaratheodoryLocBounded.integrableOn_of_ae_norm_le {E : Type*}
    [NormedAddCommGroup E] {F : ℝ → E → E} (hF : IsCaratheodoryLocBounded F)
    {a b R : ℝ} (hab : a ≤ b) {x : ℝ → E}
    (hx_meas : AEStronglyMeasurable x (volume.restrict (Set.Icc a b)))
    (hx_bdd : ∀ᵐ t ∂volume.restrict (Set.Icc a b), ‖x t‖ ≤ R) :
    IntegrableOn (fun t ↦ F t (x t)) (Set.Icc a b) := by
  obtain ⟨m, hm_int, hm_bound⟩ := hF.2.2 a b (max R 0) hab (le_max_right R 0)
  have hasm : AEStronglyMeasurable (fun t ↦ F t (x t)) (volume.restrict (Set.Icc a b)) :=
    hx_meas.apply_of_forall_of_continuousAt
      (fun ξ ↦ (hF.1 ξ).mono_measure Measure.restrict_le_self)
      (ae_restrict_of_ae (hF.2.1.mono fun _ ht ↦ ht.continuousAt))
  refine hm_int.mono' hasm ?_
  filter_upwards [hm_bound, hx_bdd] with t hmt hxt
  exact hmt (x t) (by simpa [Metric.mem_closedBall] using hxt.trans (le_max_left R 0))

private lemma aestronglyMeasurable_impulsiveSol_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {σ : Set ℝ} {F G : ℝ → E → E} {t₀ T : ℝ} {T_x : WithTop ℝ} {x₀ : E}
    {x : ℝ → E} (hσ : IsImpulseSet σ) (hx : IsImpulsiveSolOn σ F G t₀ T_x x₀ x)
    (hsub : Set.Ico t₀ T ⊆ IcoTop t₀ T_x) :
    AEStronglyMeasurable x (volume.restrict (Set.Icc t₀ T)) := by
  classical
  let S : Set ℝ := σ ∪ ({t₀, T} : Set ℝ)
  have hS_meas : MeasurableSet S :=
    hσ.isClosed.measurableSet.union
      ((measurableSet_singleton t₀).union (measurableSet_singleton T))
  have hS_null : volume S = 0 :=
    (hσ.countable.union (Set.toFinite ({t₀, T} : Set ℝ)).countable).measure_zero volume
  have hU_ae : (Set.Icc t₀ T \ S) =ᵐ[volume] Set.Icc t₀ T :=
    (AEDisjoint.of_null_right hS_null).sdiff_ae_eq_left
  have hU_cont : ContinuousOn x (Set.Icc t₀ T \ S) := by
    intro t ht
    have ht_notσ : t ∉ σ := fun h ↦ ht.2 (Or.inl h)
    have ht₀t : t₀ < t := lt_of_le_of_ne ht.1.1 (fun h ↦ ht.2 (Or.inr (Or.inl h.symm)))
    have htT : t < T := lt_of_le_of_ne ht.1.2 (fun h ↦ ht.2 (Or.inr (Or.inr h)))
    obtain ⟨a₁, ha₁t, hdisj_l⟩ := hσ.exists_Ioo_disjoint_left t
    obtain ⟨b₁, htb₁, hdisj_r⟩ := hσ.exists_Ioo_disjoint_right t
    let a : ℝ := max t₀ a₁
    let b : ℝ := min T b₁
    have hat : a < t := max_lt ht₀t ha₁t
    have htb : t < b := lt_min htT htb₁
    have hsub_ico : Set.Ico a b ⊆ IcoTop t₀ T_x :=
      (Set.Ico_subset_Ico (le_max_left t₀ a₁) (min_le_left T b₁)).trans hsub
    have hdisj_ab : Disjoint (Set.Ioo a b) σ := by
      rw [Set.disjoint_left]
      intro r hr hrσ
      rcases lt_trichotomy r t with hrt | rfl | htr
      · exact Set.disjoint_left.mp hdisj_l ⟨(le_max_right t₀ a₁).trans_lt hr.1, hrt⟩ hrσ
      · exact ht_notσ hrσ
      · exact Set.disjoint_left.mp hdisj_r ⟨htr, hr.2.trans_le (min_le_right T b₁)⟩ hrσ
    let c : ℝ := (t + b) / 2
    have htc : t < c := by dsimp [c]; linarith
    have hcb : c < b := by dsimp [c]; linarith
    have hac : AbsolutelyContinuousOnInterval x a c :=
      (isImpulsiveSolOn_iff.mp hx).2.2.2.2.1 a b hsub_ico hdisj_ab c ⟨hat.le.trans htc.le, hcb⟩
    exact ((Set.uIcc_of_le (hat.le.trans htc.le) ▸ hac.continuousOn).continuousAt
      (Filter.mem_of_superset (Ioo_mem_nhds hat htc) Set.Ioo_subset_Icc_self)).continuousWithinAt
  rw [← Measure.restrict_congr_set hU_ae]
  exact hU_cont.aestronglyMeasurable (measurableSet_Icc.diff hS_meas)

private lemma IsCaratheodoryLocBounded.integrableOn_comp_of_impulsiveSol {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : Set ℝ} {F G : ℝ → E → E} {t₀ : ℝ}
    {T_x : WithTop ℝ} {x₀ : E} {x : ℝ → E}
    (hσ : IsImpulseSet σ) (hF : IsCaratheodoryLocBounded F)
    (hx : IsImpulsiveSolOn σ F G t₀ T_x x₀ x) {T : ℝ} (hT : T ∈ IcoTop t₀ T_x) :
    IntegrableOn (fun t ↦ F t (x t)) (Set.Icc t₀ T) := by
  obtain ⟨R, hR⟩ := (hx.isBounded_image_Icc hT).subset_closedBall (0 : E)
  have ht₀T : t₀ ≤ T := (mem_icoTop_iff.mp hT).1
  have hx_meas := aestronglyMeasurable_impulsiveSol_Icc hσ hx
    (Set.Ico_subset_Icc_self.trans (Icc_subset_icoTop (mem_icoTop_iff.mp hT).2))
  refine hF.integrableOn_of_ae_norm_le (R := R) ht₀T hx_meas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simpa [Metric.mem_closedBall] using hR ⟨t, ht, rfl⟩

private lemma impulsesIn_eq_nil_of_disjoint_Ioc {σ : Set ℝ} {a b : ℝ}
    (hdisj : Disjoint (Set.Ioc a b) σ) : impulsesIn σ a b = [] := by
  classical
  have hemp : σ ∩ Set.Ioc a b = ∅ := hdisj.symm.inter_eq
  rw [impulsesIn_eq_sort (hemp ▸ Set.finite_empty)]
  simp [hemp]

private lemma IsImpulseSet.impulsesIn_eq_singleton {σ : Set ℝ} (hσ : IsImpulseSet σ) {a b : ℝ}
    (hab : a < b) (hb : b ∈ σ) (hdisj : Disjoint (Set.Ioo a b) σ) :
    impulsesIn σ a b = [b] := by
  have hchain : List.IsChain (· < ·) (impulsesIn σ a b) := hσ.impulsesIn_chain_lt a b
  have hmem : ∀ r : ℝ, r ∈ impulsesIn σ a b ↔ r = b := by
    intro r
    rw [hσ.mem_impulsesIn_iff]
    refine ⟨fun ⟨hrσ, har, hrb⟩ ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hrb with rfl | hlt
      · rfl
      · exact absurd hrσ (Set.disjoint_left.mp hdisj ⟨har, hlt⟩)
    · rintro rfl; exact ⟨hb, hab, le_rfl⟩
  cases hlist : impulsesIn σ a b with
  | nil =>
    have := (hmem b).mpr rfl
    rw [hlist] at this; cases this
  | cons x xs =>
    have hx_eq : x = b := (hmem x).mp (by rw [hlist]; exact List.mem_cons_self)
    subst hx_eq
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hy_eq : y = x :=
        (hmem y).mp (by rw [hlist]; exact List.mem_cons_of_mem x List.mem_cons_self)
      rw [hlist, List.isChain_iff_pairwise] at hchain
      have hxy : x < y := (List.pairwise_cons.mp hchain).1 y List.mem_cons_self
      exact absurd hy_eq hxy.ne'

private lemma impulsiveSol_eq_add_integral_of_disjoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {σ : Set ℝ} {F G : ℝ → E → E} {t₀ a b : ℝ}
    {T_x : WithTop ℝ} {x₀ : E} {x : ℝ → E}
    (hσ : IsImpulseSet σ) (hF : IsCaratheodoryLocBounded F)
    (hx : IsImpulsiveSolOn σ F G t₀ T_x x₀ x)
    (ha : a ∈ IcoTop t₀ T_x) (hb : b ∈ IcoTop t₀ T_x) (hab : a ≤ b)
    (hdisj : Disjoint (Set.Ioc a b) σ) :
    x b = x a + ∫ s in a..b, F s (x s) := by
  have hint_t₀b : IntegrableOn (fun s ↦ F s (x s)) (Set.Icc t₀ b) :=
    hF.integrableOn_comp_of_impulsiveSol hσ hx hb
  have hx_pw := (isImpulsiveSolOn_iff_piecewise_integral (T_x := T_x) (G := G) hσ
    (fun U hU ↦ hF.integrableOn_comp_of_impulsiveSol hσ hx hU)).mp hx
  have ht₀a : t₀ ≤ a := (mem_icoTop_iff.mp ha).1
  have hint_t₀a : IntervalIntegrable (fun s ↦ F s (x s)) volume t₀ a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀a).mpr
      (hint_t₀b.mono_set (Set.Icc_subset_Icc_right hab))
  have hint_ab : IntervalIntegrable (fun s ↦ F s (x s)) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      (hint_t₀b.mono_set (Set.Icc_subset_Icc_left ht₀a))
  rw [hx_pw.2.2 b hb, hx_pw.2.2 a ha, hσ.impulsesIn_append ht₀a hab,
    impulsesIn_eq_nil_of_disjoint_Ioc hdisj, List.append_nil,
    ← intervalIntegral.integral_add_adjacent_intervals hint_t₀a hint_ab]
  abel

/-- A trajectory $x : \mathbb{R} \to E$ on $[t_0, T_x)$ is a **maximal impulsive solution**
(`IsMaximalImpulsiveSolOn σ F G t₀ T_x x₀ x`) if it is an impulsive solution on $[t_0, T_x)$ and
admits no proper right extension: any impulsive solution $y$ on $[t_0, T_y)$ with $T_x \le T_y$
agreeing with $x$ on $[t_0, T_x)$ satisfies $T_y = T_x$. -/
@[expose] def IsMaximalImpulsiveSolOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Set ℝ) (F G : ℝ → E → E) (t₀ : ℝ) (T_x : WithTop ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  IsImpulsiveSolOn σ F G t₀ T_x x₀ x ∧
    ∀ (T_y : WithTop ℝ) (y : ℝ → E),
      IsImpulsiveSolOn σ F G t₀ T_y x₀ y → T_x ≤ T_y → Set.EqOn x y (IcoTop t₀ T_x) → T_y = T_x

/-- Definitional unfolding of `PaperLib.Dynamics.IsMaximalImpulsiveSolOn`. -/
theorem isMaximalImpulsiveSolOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : Set ℝ) (F G : ℝ → E → E) (t₀ : ℝ) (T_x : WithTop ℝ) (x₀ : E) (x : ℝ → E) :
    IsMaximalImpulsiveSolOn σ F G t₀ T_x x₀ x =
      (IsImpulsiveSolOn σ F G t₀ T_x x₀ x ∧
        ∀ (T_y : WithTop ℝ) (y : ℝ → E),
          IsImpulsiveSolOn σ F G t₀ T_y x₀ y → T_x ≤ T_y →
            Set.EqOn x y (IcoTop t₀ T_x) → T_y = T_x) :=
  rfl

@[grind =]
theorem isMaximalImpulsiveSolOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Set ℝ} {F G : ℝ → E → E} {t₀ : ℝ} {T_x : WithTop ℝ} {x₀ : E} {x : ℝ → E} :
    IsMaximalImpulsiveSolOn σ F G t₀ T_x x₀ x ↔
      IsImpulsiveSolOn σ F G t₀ T_x x₀ x ∧
        ∀ (T_y : WithTop ℝ) (y : ℝ → E),
          IsImpulsiveSolOn σ F G t₀ T_y x₀ y → T_x ≤ T_y →
            Set.EqOn x y (IcoTop t₀ T_x) → T_y = T_x :=
  Iff.rfl

/-- Extract the underlying `IsImpulsiveSolOn` property from `IsMaximalImpulsiveSolOn`. -/
theorem IsMaximalImpulsiveSolOn.isImpulsiveSolOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {σ : Set ℝ} {F G : ℝ → E → E} {t₀ : ℝ} {T_x : WithTop ℝ} {x₀ : E}
    {x : ℝ → E} (h : IsMaximalImpulsiveSolOn σ F G t₀ T_x x₀ x) :
    IsImpulsiveSolOn σ F G t₀ T_x x₀ x :=
  h.1

private structure ImpulsiveExt (E : Type*) (t₀ : ℝ) where
  T : WithTop ℝ
  x : ℝ → E

@[instance_reducible]
private def instPreorderImpulsiveExt (E : Type*) (t₀ : ℝ) : Preorder (ImpulsiveExt E t₀) where
  le p q := p.T ≤ q.T ∧ Set.EqOn p.x q.x (IcoTop t₀ p.T)
  le_refl p := ⟨le_rfl, Set.eqOn_refl p.x _⟩
  le_trans p q r hpq hqr :=
    ⟨hpq.1.trans hqr.1, fun t ht ↦ (hpq.2 ht).trans (hqr.2 (icoTop_subset_icoTop_of_le hpq.1 ht))⟩

/-- **Zorn maximal continuation of impulsive solutions.** Every local impulsive solution `x₁` on
`IcoTop t₀ T₁` extends to a maximal impulsive solution
`IsMaximalImpulsiveSolOn σ F G t₀ T_x x₀ x`. -/
theorem exists_maximal_impulsiveSol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : Set ℝ} {F G : ℝ → E → E} {t₀ : ℝ} {T₁ : WithTop ℝ} {x₀ : E} {x₁ : ℝ → E}
    (hx₁ : IsImpulsiveSolOn σ F G t₀ T₁ x₀ x₁) :
    ∃ (T_x : WithTop ℝ) (x : ℝ → E),
      IsMaximalImpulsiveSolOn σ F G t₀ T_x x₀ x ∧ T₁ ≤ T_x ∧ Set.EqOn x₁ x (IcoTop t₀ T₁) := by
  classical
  let inst : Preorder (ImpulsiveExt E t₀) := instPreorderImpulsiveExt E t₀
  let s : Set (ImpulsiveExt E t₀) := {p | IsImpulsiveSolOn σ F G t₀ p.T x₀ p.x}
  have ih : ∀ c ⊆ s, @IsChain (ImpulsiveExt E t₀) (@LE.le _ inst.toLE) c → ∀ y ∈ c,
      ∃ ub ∈ s, ∀ z ∈ c, @LE.le (ImpulsiveExt E t₀) inst.toLE z ub := by
    intro c hc hchain y₀ hy₀
    let T_sup : WithTop ℝ := sSup (ImpulsiveExt.T '' c)
    have hT_lub : IsLUB (ImpulsiveExt.T '' c) T_sup :=
      WithTop.isLUB_sSup' ⟨y₀.T, y₀, hy₀, rfl⟩
    have hT_le : ∀ p ∈ c, p.T ≤ T_sup := fun p hp ↦ hT_lub.1 ⟨p, hp, rfl⟩
    let P_at (t : ℝ) : Prop := ∃ p ∈ c, t ∈ IcoTop t₀ p.T
    let x_sup (t : ℝ) : E := if h : P_at t then h.choose.x t else 0
    have hx_agree : ∀ p ∈ c, Set.EqOn p.x x_sup (IcoTop t₀ p.T) := by
      intro p hp t ht
      have hpat : P_at t := ⟨p, hp, ht⟩
      dsimp only [x_sup]
      rw [dite_eq_left hpat]
      let q := hpat.choose
      have hq : q ∈ c := hpat.choose_spec.1
      have htq : t ∈ IcoTop t₀ q.T := hpat.choose_spec.2
      rcases eq_or_ne p q with rfl | hpq_ne
      · rfl
      · rcases hchain hp hq hpq_ne with hpq | hqp
        · exact hpq.2 ht
        · exact (hqp.2 htq).symm
    have h_sol_on : ∀ p ∈ c, IsImpulsiveSolOn σ F G t₀ p.T x₀ x_sup :=
      fun p hp ↦ (hc hp).congr_right (hx_agree p hp)
    have hlt_sup : ∀ t : ℝ, (t : WithTop ℝ) < T_sup → ∃ p ∈ c, (t : WithTop ℝ) < p.T := by
      intro t ht
      by_contra! hall
      have hle : T_sup ≤ (t : WithTop ℝ) :=
        hT_lub.2 (by rintro _ ⟨p, hp, rfl⟩; exact hall p hp)
      exact hle.not_gt ht
    have hy₀_sol := isImpulsiveSolOn_iff.mp (hc hy₀)
    have hsup_mem : ImpulsiveExt.mk T_sup x_sup ∈ s := by
      rw [Set.mem_ofPred_eq, isImpulsiveSolOn_iff]
      refine ⟨hy₀_sol.1, hy₀_sol.2.1.trans_le (hT_le y₀ hy₀), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hx_agree y₀ hy₀ (left_mem_icoTop.mpr hy₀_sol.2.1)).symm.trans hy₀_sol.2.2.1
      · intro t ht
        obtain ⟨p, hp, htp⟩ := hlt_sup t (mem_icoTop_iff.mp ht).2
        have htp_mem : t ∈ IcoTop t₀ p.T := mem_icoTop_iff.mpr ⟨(mem_icoTop_iff.mp ht).1, htp⟩
        exact (isImpulsiveSolOn_iff.mp (h_sol_on p hp)).2.2.2.1 t htp_mem
      · intro a b hab hdisj c_pt hc_pt
        have hc_ico : c_pt ∈ IcoTop t₀ T_sup := hab hc_pt
        obtain ⟨p, hp, hcp⟩ := hlt_sup c_pt (mem_icoTop_iff.mp hc_ico).2
        have ha_ge : t₀ ≤ a := (mem_icoTop_iff.mp (hab ⟨le_rfl, hc_pt.1.trans_lt hc_pt.2⟩)).1
        cases hpT : p.T with
        | top =>
          have hsub_p : Set.Ico a b ⊆ IcoTop t₀ p.T := by
            rw [hpT, icoTop_top]
            exact fun r hr ↦ ha_ge.trans hr.1
          exact (isImpulsiveSolOn_iff.mp (h_sol_on p hp)).2.2.2.2.1 a b hsub_p hdisj c_pt hc_pt
        | coe P =>
          rw [hpT] at hcp
          have hcP : c_pt < P := WithTop.coe_lt_coe.mp hcp
          let b' : ℝ := min b P
          have hcb' : c_pt < b' := lt_min hc_pt.2 hcP
          have hsub_p : Set.Ico a b' ⊆ IcoTop t₀ p.T := by
            rw [hpT, icoTop_coe]
            exact Set.Ico_subset_Ico ha_ge (min_le_right b P)
          have hdisj' : Disjoint (Set.Ioo a b') σ :=
            hdisj.mono_left (Set.Ioo_subset_Ioo_right (min_le_left b P))
          exact (isImpulsiveSolOn_iff.mp (h_sol_on p hp)).2.2.2.2.1 a b' hsub_p hdisj'
            c_pt ⟨hc_pt.1, hcb'⟩
      · intro t ht ht₀t
        obtain ⟨p, hp, htp⟩ := hlt_sup t (mem_icoTop_iff.mp ht).2
        have htp_mem : t ∈ IcoTop t₀ p.T := mem_icoTop_iff.mpr ⟨(mem_icoTop_iff.mp ht).1, htp⟩
        exact (isImpulsiveSolOn_iff.mp (h_sol_on p hp)).2.2.2.2.2.1 t htp_mem ht₀t
      · let Q : Set ℚ := {q : ℚ | ∃ p ∈ c, ((q : ℝ) : WithTop ℝ) < p.T}
        have hQ_ex : ∀ q ∈ Q, ∃ p ∈ c, ((q : ℝ) : WithTop ℝ) < p.T := fun _ hq ↦ hq
        choose p_q hp_q_c hp_q_lt using fun q (hq : q ∈ Q) ↦ hQ_ex q hq
        let p_q' : ℚ → ImpulsiveExt E t₀ := fun q ↦ if hq : q ∈ Q then p_q q hq else y₀
        have hp_q'_c : ∀ q ∈ Q, p_q' q ∈ c := fun q hq ↦ by
          dsimp only [p_q']; rw [dite_eq_left hq]; exact hp_q_c q hq
        have hp_q'_lt : ∀ q ∈ Q, ((q : ℝ) : WithTop ℝ) < (p_q' q).T := fun q hq ↦ by
          dsimp only [p_q']; rw [dite_eq_left hq]; exact hp_q_lt q hq
        have hcov : IcoTop t₀ T_sup \ σ = ⋃ q ∈ Q, (IcoTop t₀ (p_q' q).T \ σ) := by
          ext t
          simp only [Set.mem_sdiff, Set.mem_iUnion]
          refine ⟨fun ⟨ht_ico, htσ⟩ ↦ ?_, fun ⟨q, hq, ht_ico, htσ⟩ ↦ ?_⟩
          · obtain ⟨p, hp, htp⟩ := hlt_sup t (mem_icoTop_iff.mp ht_ico).2
            cases hpT : p.T with
            | top =>
              obtain ⟨q, htq⟩ := exists_rat_gt t
              have hqQ : q ∈ Q := ⟨p, hp, by rw [hpT]; exact WithTop.coe_lt_top _⟩
              exact ⟨q, hqQ, mem_icoTop_iff.mpr ⟨(mem_icoTop_iff.mp ht_ico).1,
                (WithTop.coe_lt_coe.mpr htq).trans (hp_q'_lt q hqQ)⟩, htσ⟩
            | coe P =>
              rw [hpT] at htp
              obtain ⟨q, htq, hqP⟩ := exists_rat_btwn (WithTop.coe_lt_coe.mp htp)
              have hqQ : q ∈ Q := ⟨p, hp, by rw [hpT]; exact WithTop.coe_lt_coe.mpr hqP⟩
              exact ⟨q, hqQ, mem_icoTop_iff.mpr ⟨(mem_icoTop_iff.mp ht_ico).1,
                (WithTop.coe_lt_coe.mpr htq).trans (hp_q'_lt q hqQ)⟩, htσ⟩
          · exact ⟨icoTop_subset_icoTop_of_le (hT_le _ (hp_q'_c q hq)) ht_ico, htσ⟩
        rw [hcov, ae_restrict_biUnion_iff _ (Set.to_countable Q)]
        intro q hq
        exact (isImpulsiveSolOn_iff.mp (h_sol_on _ (hp_q'_c q hq))).2.2.2.2.2.2.1
      · intro t ht ht₀t htσ
        obtain ⟨p, hp, htp⟩ := hlt_sup t (mem_icoTop_iff.mp ht).2
        have htp_mem : t ∈ IcoTop t₀ p.T := mem_icoTop_iff.mpr ⟨(mem_icoTop_iff.mp ht).1, htp⟩
        exact (isImpulsiveSolOn_iff.mp (h_sol_on p hp)).2.2.2.2.2.2.2 t htp_mem ht₀t htσ
    exact ⟨ImpulsiveExt.mk T_sup x_sup, hsup_mem, fun p hp ↦ ⟨hT_le p hp, hx_agree p hp⟩⟩
  obtain ⟨m, hm_ext, hm_s, hm_max⟩ :=
    @zorn_le_nonempty₀ (ImpulsiveExt E t₀) inst s ih (ImpulsiveExt.mk T₁ x₁) hx₁
  refine ⟨m.T, m.x, ⟨hm_s, fun T_y y hy hTy hxy ↦ ?_⟩, hm_ext.1, hm_ext.2⟩
  have hle_m : @LE.le (ImpulsiveExt E t₀) inst.toLE (ImpulsiveExt.mk T_y y) m :=
    hm_max hy ⟨hTy, hxy⟩
  exact le_antisymm hle_m.1 hTy

section ProperSpaceCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E]

omit [CompleteSpace E] in
/-- **Carathéodory local ODE existence on `[t₀, T₁]`** in a proper Banach space: under
`IsCaratheodoryLocBounded F`, for every `(t₀, x₀)` there exists `T₁ > t₀` and a continuous curve
`α : ℝ → E` with `α t₀ = x₀` solving `α t = x₀ + ∫ s in t₀..t, F s (α s)` on `[t₀, T₁]`. -/
theorem exists_local_caratheodory_solOn_Icc {F : ℝ → E → E}
    (hF : IsCaratheodoryLocBounded F) (t₀ : ℝ) (x₀ : E) :
    ∃ (T₁ : ℝ) (α : ℝ → E), t₀ < T₁ ∧ Continuous α ∧ α t₀ = x₀ ∧
      ∀ t ∈ Set.Icc t₀ T₁, α t = x₀ + ∫ s in t₀..t, F s (α s) := by
  let R : ℝ := ‖x₀‖ + 1
  obtain ⟨m, hm_int, hm_bound⟩ := hF.2.2 t₀ (t₀ + 1) R (by linarith) (by positivity)
  let m' : ℝ → ℝ := fun s ↦ max (m s) 0
  have hm'_nn : ∀ s, 0 ≤ m' s := fun s ↦ le_max_right (m s) 0
  have hm'_int : IntegrableOn m' (Set.Icc t₀ (t₀ + 1)) :=
    hm_int.sup (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hm'_bound : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ (t₀ + 1)),
      ∀ ξ ∈ Metric.closedBall x₀ 1, ‖F s ξ‖ ≤ m' s := by
    filter_upwards [hm_bound] with s hs ξ hξ
    have hξ0 : ξ ∈ Metric.closedBall (0 : E) R := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hdist : ‖ξ - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hξ
      calc ‖ξ‖ = ‖(ξ - x₀) + x₀‖ := by abel_nf
        _ ≤ ‖ξ - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖x₀‖ := by linarith
        _ = R := by dsimp [R]; ring
    exact (hs ξ hξ0).trans (le_max_left (m s) 0)
  have hΦ_cont : ContinuousOn (fun t ↦ ∫ s in t₀..t, m' s) (Set.Icc t₀ (t₀ + 1)) := by
    have h := intervalIntegral.continuousOn_primitive_interval
      (by rwa [Set.uIcc_of_le (by linarith)] : IntegrableOn m' (Set.uIcc t₀ (t₀ + 1)))
    rwa [Set.uIcc_of_le (by linarith)] at h
  have hΦ_tend : Filter.Tendsto (fun t ↦ ∫ s in t₀..t, m' s)
      (nhdsWithin t₀ (Set.Ioi t₀)) (nhds 0) := by
    have hmem : Set.Icc t₀ (t₀ + 1) ∈ nhdsWithin t₀ (Set.Ioi t₀) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT (by linarith : t₀ < t₀ + 1)) Set.Ioo_subset_Icc_self
    have ht := (hΦ_cont t₀ (left_mem_Icc.mpr (by linarith))).tendsto.mono_left
      (nhdsWithin_le_of_mem hmem)
    simpa only [intervalIntegral.integral_same] using ht
  have hev_le : ∀ᶠ t in nhdsWithin t₀ (Set.Ioi t₀), (∫ s in t₀..t, m' s) ≤ 1 :=
    hΦ_tend.eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨T₁, hT₁_ioo, hT₁_int⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT (by linarith : t₀ < t₀ + 1)) hev_le).exists
  have ht₀T₁ : t₀ < T₁ := hT₁_ioo.1
  have hT₁_le : T₁ ≤ t₀ + 1 := hT₁_ioo.2.le
  have hsub_T₁ : Set.Icc t₀ T₁ ⊆ Set.Icc t₀ (t₀ + 1) := Set.Icc_subset_Icc_right hT₁_le
  let t₀' : Set.Icc t₀ T₁ := ⟨t₀, left_mem_Icc.mpr ht₀T₁.le⟩
  let ret : E → E := TauCeti.centeredRadialRetraction x₀ 1
  have hret_cont : Continuous ret :=
    (TauCeti.lipschitzWith_centeredRadialRetraction zero_le_one).continuous
  have hret_mem : ∀ ξ, ret ξ ∈ Metric.closedBall x₀ 1 :=
    TauCeti.centeredRadialRetraction_mem_closedBall zero_le_one
  let extCurve (γ : C(Set.Icc t₀ T₁, E)) (s : ℝ) : E :=
    ret (γ (Set.projIcc t₀ T₁ ht₀T₁.le s))
  have hext_cont (γ : C(Set.Icc t₀ T₁, E)) : Continuous (extCurve γ) :=
    hret_cont.comp (γ.continuous.comp continuous_projIcc)
  have hext_mem (γ : C(Set.Icc t₀ T₁, E)) (s : ℝ) : extCurve γ s ∈ Metric.closedBall x₀ 1 :=
    hret_mem _
  have hm'_T₁ : IntegrableOn m' (Set.Icc t₀ T₁) := hm'_int.mono_set hsub_T₁
  have hm'_bound_T₁ : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ T₁),
      ∀ ξ ∈ Metric.closedBall x₀ 1, ‖F s ξ‖ ≤ m' s :=
    ae_restrict_of_ae_restrict_of_subset hsub_T₁ hm'_bound
  have hint_ext (γ : C(Set.Icc t₀ T₁, E)) :
      IntegrableOn (fun s ↦ F s (extCurve γ s)) (Set.Icc t₀ T₁) := by
    have hasm : AEStronglyMeasurable (fun s ↦ F s (extCurve γ s))
        (volume.restrict (Set.Icc t₀ T₁)) :=
      (hext_cont γ).aestronglyMeasurable.apply_of_forall_of_continuousAt
        (fun ξ ↦ (hF.1 ξ).mono_measure Measure.restrict_le_self)
        (ae_restrict_of_ae (hF.2.1.mono fun _ ht ↦ ht.continuousAt))
    refine hm'_T₁.mono' hasm ?_
    filter_upwards [hm'_bound_T₁] with s hs
    exact hs (extCurve γ s) (hext_mem γ s)
  have hint_iv (γ : C(Set.Icc t₀ T₁, E)) (t : Set.Icc t₀ T₁) :
      IntervalIntegrable (fun s ↦ F s (extCurve γ s)) volume t₀ t.1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr
      ((hint_ext γ).mono_set (Set.Icc_subset_Icc_right t.2.2))
  let Φ (t : ℝ) : ℝ := ∫ s in t₀..t, m' s
  have hΦ_cont_T₁ : ContinuousOn Φ (Set.Icc t₀ T₁) := hΦ_cont.mono hsub_T₁
  have hP_lip_Φ : ∀ (γ : C(Set.Icc t₀ T₁, E)) (t₁ t₂ : Set.Icc t₀ T₁),
      dist (ODE.picard F t₀ x₀ (extCurve γ) t₁.1) (ODE.picard F t₀ x₀ (extCurve γ) t₂.1) ≤
        |Φ t₂.1 - Φ t₁.1| := by
    intro γ t₁ t₂
    have hbound_le : ∀ {u v : Set.Icc t₀ T₁}, u.1 ≤ v.1 →
        ‖ODE.picard F t₀ x₀ (extCurve γ) v.1 - ODE.picard F t₀ x₀ (extCurve γ) u.1‖ ≤
          Φ v.1 - Φ u.1 := by
      intro u v huv
      have hm_uv : IntervalIntegrable m' volume u.1 v.1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
          (hm'_T₁.mono_set (Set.Icc_subset_Icc u.2.1 v.2.2))
      have hint_uv : IntervalIntegrable (fun s ↦ F s (extCurve γ s)) volume u.1 v.1 :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
          ((hint_ext γ).mono_set (Set.Icc_subset_Icc u.2.1 v.2.2))
      rw [ODE.picard_apply, ODE.picard_apply,
        ← intervalIntegral.integral_add_adjacent_intervals (hint_iv γ u) hint_uv,
        add_sub_add_left_eq_sub, add_sub_cancel_left]
      have hsub_uv : Set.Icc u.1 v.1 ⊆ Set.Icc t₀ T₁ := Set.Icc_subset_Icc u.2.1 v.2.2
      calc ‖∫ s in u.1..v.1, F s (extCurve γ s)‖
        _ ≤ ∫ s in u.1..v.1, m' s :=
            intervalIntegral.norm_integral_le_of_norm_le huv
              (by
                filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
                  (ae_restrict_of_ae_restrict_of_subset hsub_uv hm'_bound_T₁)] with s hs hsu
                exact hs (Set.Ioc_subset_Icc_self hsu) (extCurve γ s) (hext_mem γ s)) hm_uv
        _ = Φ v.1 - Φ u.1 := by
            dsimp only [Φ]
            rw [← intervalIntegral.integral_add_adjacent_intervals
              ((intervalIntegrable_iff_integrableOn_Icc_of_le u.2.1).mpr
                (hm'_T₁.mono_set (Set.Icc_subset_Icc_right u.2.2))) hm_uv]
            ring
    rcases le_total t₁.1 t₂.1 with hle | hle
    · rw [dist_comm, dist_eq_norm, abs_of_nonneg (sub_nonneg.mpr
        (by linarith [hbound_le hle, norm_nonneg (ODE.picard F t₀ x₀ (extCurve γ) t₂.1 -
          ODE.picard F t₀ x₀ (extCurve γ) t₁.1)]))]
      exact hbound_le hle
    · rw [dist_eq_norm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (by linarith [hbound_le hle, norm_nonneg (ODE.picard F t₀ x₀ (extCurve γ) t₁.1 -
          ODE.picard F t₀ x₀ (extCurve γ) t₂.1)]))]
      exact hbound_le hle
  let P (γ : C(Set.Icc t₀ T₁, E)) : C(Set.Icc t₀ T₁, E) :=
    ⟨fun t ↦ ODE.picard F t₀ x₀ (extCurve γ) t.1, by
      rw [Metric.continuous_iff]
      intro t ε hε
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.continuousWithinAt_iff.mp (hΦ_cont_T₁ t.1 t.2) ε hε
      refine ⟨δ, hδ, fun s hs ↦ ?_⟩
      rw [dist_comm]
      refine (hP_lip_Φ γ t s).trans_lt ?_
      rw [← Real.dist_eq]
      exact hδ_prop s.2 hs⟩
  have hP_t₀ (γ : C(Set.Icc t₀ T₁, E)) : P γ t₀' = x₀ := by simp [P, t₀']
  have hP_ball (γ : C(Set.Icc t₀ T₁, E)) (t : Set.Icc t₀ T₁) : P γ t ∈ Metric.closedBall x₀ 1 := by
    rw [Metric.mem_closedBall, ← hP_t₀ γ]
    have h1 := hP_lip_Φ γ t₀' t
    change dist (P γ t) (P γ t₀') ≤ 1
    rw [dist_comm]
    refine h1.trans ?_
    have hΦ₀ : Φ t₀'.1 = 0 := by simp [Φ, t₀']
    have hΦ_nn : 0 ≤ Φ t.1 := intervalIntegral.integral_nonneg t.2.1 (fun s _ ↦ hm'_nn s)
    have hΦ_le : Φ t.1 ≤ 1 := by
      refine (intervalIntegral.integral_mono_interval le_rfl t.2.1 t.2.2
        (Eventually.of_forall hm'_nn)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T₁.le).mpr hm'_T₁)).trans hT₁_int
    rw [hΦ₀, sub_zero, abs_of_nonneg hΦ_nn]
    exact hΦ_le
  let Cset : Set C(Set.Icc t₀ T₁, E) :=
    {γ | γ t₀' = x₀ ∧ ∀ t : Set.Icc t₀ T₁, γ t ∈ Metric.closedBall x₀ 1}
  have hC_closed : IsClosed Cset := by
    have h1 : IsClosed {γ : C(Set.Icc t₀ T₁, E) | γ t₀' = x₀} :=
      isClosed_eq (continuous_eval_const t₀') continuous_const
    have h2 : IsClosed {γ : C(Set.Icc t₀ T₁, E) | ∀ t, γ t ∈ Metric.closedBall x₀ 1} := by
      have heq : {γ : C(Set.Icc t₀ T₁, E) | ∀ t, γ t ∈ Metric.closedBall x₀ 1} =
          ⋂ t : Set.Icc t₀ T₁,
            (fun γ : C(Set.Icc t₀ T₁, E) ↦ γ t) ⁻¹' Metric.closedBall x₀ 1 := by
        ext γ; simp
      rw [heq]
      exact isClosed_iInter fun t ↦ Metric.isClosed_closedBall.preimage (continuous_eval_const t)
    exact h1.inter h2
  have hC_conv : Convex ℝ Cset := by
    intro γ₁ hγ₁ γ₂ hγ₂ c₁ c₂ hc₁ hc₂ hsum
    refine ⟨?_, fun t ↦ ?_⟩
    · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, hγ₁.1, hγ₂.1, ← add_smul,
        hsum, one_smul]
    · simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply]
      exact convex_closedBall x₀ 1 (hγ₁.2 t) (hγ₂.2 t) hc₁ hc₂ hsum
  have hC_ne : Cset.Nonempty :=
    ⟨ContinuousMap.const _ x₀, rfl, fun _ ↦ Metric.mem_closedBall_self zero_le_one⟩
  have hP_maps : MapsTo P Cset Cset := fun γ _ ↦ ⟨hP_t₀ γ, hP_ball γ⟩
  have hP_cont : Continuous P := by
    rw [continuous_iff_seqContinuous]
    intro γ γ₀ hγ
    rw [tendsto_iff_dist_tendsto_zero]
    let I_n : ℕ → ℝ := fun n ↦
      ∫ s in t₀..T₁, ‖F s (extCurve (γ n) s) - F s (extCurve γ₀ s)‖
    have hdist_le : ∀ n, dist (P (γ n)) (P γ₀) ≤ I_n n := by
      intro n
      rw [ContinuousMap.dist_le (intervalIntegral.integral_nonneg ht₀T₁.le
        (fun _ _ ↦ norm_nonneg _))]
      intro t
      rw [dist_eq_norm]
      change ‖ODE.picard F t₀ x₀ (extCurve (γ n)) t.1 -
        ODE.picard F t₀ x₀ (extCurve γ₀) t.1‖ ≤ I_n n
      rw [ODE.picard_apply, ODE.picard_apply, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (hint_iv (γ n) t) (hint_iv γ₀ t)]
      have hint_diff : IntegrableOn
          (fun s ↦ ‖F s (extCurve (γ n) s) - F s (extCurve γ₀ s)‖) (Set.Icc t₀ T₁) :=
        ((hint_ext (γ n)).sub (hint_ext γ₀)).norm
      calc ‖∫ s in t₀..t.1, (F s (extCurve (γ n) s) - F s (extCurve γ₀ s))‖
        _ ≤ ∫ s in t₀..t.1, ‖F s (extCurve (γ n) s) - F s (extCurve γ₀ s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm t.2.1
        _ ≤ I_n n := intervalIntegral.integral_mono_interval le_rfl t.2.1 t.2.2
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T₁.le).mpr hint_diff)
    have hI_tend : Filter.Tendsto I_n atTop (nhds 0) := by
      have h0 : (0 : ℝ) = ∫ _ in t₀..T₁, (0 : ℝ) := by simp
      rw [h0]
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun s ↦ 2 * m' s)
        (Eventually.of_forall fun n ↦ by
          rw [Set.uIoc_of_le ht₀T₁.le]
          exact ((hint_ext (γ n)).sub (hint_ext γ₀)).norm.aestronglyMeasurable.mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
        (Eventually.of_forall fun n ↦ ?_)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T₁.le).mpr (hm'_T₁.const_mul 2))
        ?_
      · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hm'_bound_T₁] with s hs hs_ioc
        rw [Set.uIoc_of_le ht₀T₁.le] at hs_ioc
        have hs_icc : s ∈ Set.Icc t₀ T₁ := Set.Ioc_subset_Icc_self hs_ioc
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        calc ‖F s (extCurve (γ n) s) - F s (extCurve γ₀ s)‖
          _ ≤ ‖F s (extCurve (γ n) s)‖ + ‖F s (extCurve γ₀ s)‖ := norm_sub_le _ _
          _ ≤ m' s + m' s := add_le_add (hs hs_icc _ (hext_mem (γ n) s))
              (hs hs_icc _ (hext_mem γ₀ s))
          _ = 2 * m' s := by ring
      · filter_upwards [hF.2.1] with s hs_cont _
        have hproj_tend : Filter.Tendsto (fun n ↦ γ n (Set.projIcc t₀ T₁ ht₀T₁.le s))
            atTop (nhds (γ₀ (Set.projIcc t₀ T₁ ht₀T₁.le s))) :=
          (ContinuousMap.tendsto_iff_tendstoUniformly.mp hγ).tendsto_at _
        have hext_tend : Filter.Tendsto (fun n ↦ extCurve (γ n) s)
            atTop (nhds (extCurve γ₀ s)) :=
          (hret_cont.tendsto _).comp hproj_tend
        have hF_tend : Filter.Tendsto (fun n ↦ F s (extCurve (γ n) s))
            atTop (nhds (F s (extCurve γ₀ s))) :=
          (hs_cont.tendsto _).comp hext_tend
        simpa only [sub_self, norm_zero] using
          (hF_tend.sub (tendsto_const_nhds (x := F s (extCurve γ₀ s)))).norm
    exact squeeze_zero (fun _ ↦ dist_nonneg) hdist_le hI_tend
  have hP_compact : IsCompact (closure (P '' Cset)) := by
    have hequi : Equicontinuous (fun γ : Cset ↦ ⇑(P γ.1)) := by
      intro t
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      have huc := isCompact_Icc.uniformContinuousOn_of_continuous hΦ_cont_T₁
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
      refine ⟨δ, hδ, fun s hs γ ↦ ?_⟩
      refine (hP_lip_Φ γ.1 t s).trans_lt ?_
      rw [← Real.dist_eq]
      exact hδ_prop s.1 s.2 t.1 t.2 hs
    have hrange := ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      (f := fun γ : Cset ↦ P γ.1) hequi
      (fun t ↦ ⟨Metric.closedBall x₀ 1, isCompact_closedBall x₀ 1, fun γ ↦ hP_ball γ.1 t⟩)
    have himg : P '' Cset = range (fun γ : Cset ↦ P γ.1) := image_eq_range P Cset
    rwa [himg]
  obtain ⟨γ, hγC, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    hC_closed hC_conv hC_ne hP_cont.continuousOn hP_maps hP_compact
  let α : ℝ → E := fun t ↦ γ (Set.projIcc t₀ T₁ ht₀T₁.le t)
  have hα_cont : Continuous α := γ.continuous.comp continuous_projIcc
  have hα_t₀ : α t₀ = x₀ := by
    change γ (Set.projIcc t₀ T₁ ht₀T₁.le t₀) = x₀
    rw [Set.projIcc_of_mem ht₀T₁.le (left_mem_Icc.mpr ht₀T₁.le)]
    exact hγC.1
  have hα_ball (t : ℝ) : α t ∈ Metric.closedBall x₀ 1 := hγC.2 _
  have hext_eq : extCurve γ = α :=
    funext fun t ↦ TauCeti.centeredRadialRetraction_of_mem_closedBall (hα_ball t)
  refine ⟨T₁, α, ht₀T₁, hα_cont, hα_t₀, fun s hs ↦ ?_⟩
  have hs' : P γ ⟨s, hs⟩ = γ ⟨s, hs⟩ := congrArg (· ⟨s, hs⟩) hfix.eq
  have hpic : ODE.picard F t₀ x₀ α s = α s := by
    simpa only [P, ContinuousMap.coe_mk, hext_eq, α, Set.projIcc_of_mem ht₀T₁.le hs] using hs'
  rw [← hpic, ODE.picard_apply]

/-- **Local Carathéodory impulsive ODE existence.** For any `IsImpulseSet σ`, locally integrably
bounded Carathéodory vector field `F`, jump map `G`, initial time `t₀ ≥ 0`, and initial state
`x₀ : E` in a proper Banach space `E`, there exist `T > t₀` and `x : ℝ → E` satisfying
`IsImpulsiveSolOn σ F G t₀ (T : WithTop ℝ) x₀ x`. -/
theorem exists_local_caratheodory_impulsiveSol {σ : Set ℝ} {F G : ℝ → E → E} {t₀ : ℝ}
    (hσ : IsImpulseSet σ) (hF : IsCaratheodoryLocBounded F) (ht₀ : 0 ≤ t₀) (x₀ : E) :
    ∃ (T : ℝ) (x : ℝ → E), t₀ < T ∧ IsImpulsiveSolOn σ F G t₀ (T : WithTop ℝ) x₀ x := by
  obtain ⟨T₁, α, ht₀T₁, hα_cont, hα_t₀, hα_pic⟩ := exists_local_caratheodory_solOn_Icc hF t₀ x₀
  obtain ⟨b, ht₀b, hdisj_b⟩ := hσ.exists_Ioo_disjoint_right t₀
  let T : ℝ := min T₁ b
  have ht₀T : t₀ < T := lt_min ht₀T₁ ht₀b
  have hT_le_T₁ : T ≤ T₁ := min_le_left T₁ b
  have hdisj_T : Disjoint (Set.Ioo t₀ T) σ :=
    hdisj_b.mono_left (Set.Ioo_subset_Ioo_right (min_le_right T₁ b))
  have hint_T : IntegrableOn (fun s ↦ F s (α s)) (Set.Icc t₀ T) := by
    obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hα_cont.continuousOn (s := Set.Icc t₀ T))
    exact hF.integrableOn_of_ae_norm_le (R := R) ht₀T.le hα_cont.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs; exact hR s hs)
  have hα_eq : ∀ s ∈ Set.Icc t₀ T, α s = α t₀ + ∫ u in t₀..s, F u (α u) := fun s hs ↦ by
    rw [hα_t₀]; exact hα_pic s (Set.Icc_subset_Icc_right hT_le_T₁ hs)
  have hac_deriv :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      ht₀T.le hint_T).mpr hα_eq
  refine ⟨T, α, ht₀T, isImpulsiveSolOn_iff.mpr ⟨ht₀, WithTop.coe_lt_coe.mpr ht₀T, hα_t₀,
    fun t _ ↦ hα_cont.continuousWithinAt, ?_, ?_, ?_, ?_⟩⟩
  · intro u v huv _ c hc
    rw [icoTop_coe] at huv
    have hsub_uIcc : Set.uIcc u c ⊆ Set.Icc t₀ T := by
      rw [Set.uIcc_of_le hc.1]
      exact (Set.Icc_subset_Ico_right hc.2).trans (huv.trans Set.Ico_subset_Icc_self)
    exact hac_deriv.1.mono (by rwa [Set.uIcc_of_le ht₀T.le])
  · intro t _ _
    exact ⟨α t, hα_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
  · have hsub_sdiff : IcoTop t₀ (T : WithTop ℝ) \ σ ⊆ Set.Icc t₀ T := by
      rw [icoTop_coe]; exact Set.sdiff_subset.trans Set.Ico_subset_Icc_self
    exact ae_restrict_of_ae_restrict_of_subset hsub_sdiff hac_deriv.2
  · intro t ht ht₀t htσ
    rw [icoTop_coe] at ht
    exact absurd htσ (Set.disjoint_left.mp hdisj_T ⟨ht₀t, ht.2⟩)

omit [ProperSpace E] in
private lemma exists_impulseFree_tail {σ : Set ℝ} {F G : ℝ → E → E} {t₀ T : ℝ} {x₀ : E}
    {x : ℝ → E} (hσ : IsImpulseSet σ) (hF : IsCaratheodoryLocBounded F)
    (hx : IsImpulsiveSolOn σ F G t₀ (T : WithTop ℝ) x₀ x) :
    ∃ a ∈ Set.Ico t₀ T, Disjoint (Set.Ioo a T) σ ∧
      ∀ s ∈ Set.Ico a T, x s = x a + ∫ u in a..s, F u (x u) := by
  have ht₀T : t₀ < T := WithTop.coe_lt_coe.mp (isImpulsiveSolOn_iff.mp hx).2.1
  obtain ⟨a₁, ha₁T, hdisj_a₁⟩ := hσ.exists_Ioo_disjoint_left T
  let a : ℝ := max t₀ a₁
  have ht₀a : t₀ ≤ a := le_max_left t₀ a₁
  have haT : a < T := max_lt ht₀T ha₁T
  have hdisj_aT : Disjoint (Set.Ioo a T) σ :=
    hdisj_a₁.mono_left (Set.Ioo_subset_Ioo_left (le_max_right t₀ a₁))
  refine ⟨a, ⟨ht₀a, haT⟩, hdisj_aT, fun s hs ↦ ?_⟩
  have ha_ico : a ∈ IcoTop t₀ (T : WithTop ℝ) := by rw [icoTop_coe]; exact ⟨ht₀a, haT⟩
  have hs_ico : s ∈ IcoTop t₀ (T : WithTop ℝ) := by rw [icoTop_coe]; exact ⟨ht₀a.trans hs.1, hs.2⟩
  exact impulsiveSol_eq_add_integral_of_disjoint hσ hF hx ha_ico hs_ico hs.1
    (hdisj_aT.mono_left (Set.Ioc_subset_Ioo_right hs.2))

omit [ProperSpace E] in
private lemma continuousOn_Icc_of_impulseFree {σ : Set ℝ} {F G : ℝ → E → E} {t₀ T a s : ℝ}
    {x₀ : E} {x : ℝ → E} (hσ : IsImpulseSet σ) (hF : IsCaratheodoryLocBounded F)
    (hx : IsImpulsiveSolOn σ F G t₀ (T : WithTop ℝ) x₀ x)
    (ha : a ∈ Set.Ico t₀ T) (hs : s ∈ Set.Ico a T)
    (hdisj : Disjoint (Set.Ioo a T) σ) :
    ContinuousOn x (Set.Icc a s) := by
  have ha_ico : a ∈ IcoTop t₀ (T : WithTop ℝ) := by rw [icoTop_coe]; exact ha
  have hs_ico : s ∈ IcoTop t₀ (T : WithTop ℝ) := by rw [icoTop_coe]; exact ⟨ha.1.trans hs.1, hs.2⟩
  have hint_as : IntervalIntegrable (fun u ↦ F u (x u)) volume a s :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
      ((hF.integrableOn_comp_of_impulsiveSol hσ hx hs_ico).mono_set (Set.Icc_subset_Icc_left ha.1))
  have hprim : ContinuousOn (fun r ↦ x a + ∫ u in a..r, F u (x u)) (Set.Icc a s) := by
    rw [← Set.uIcc_of_le hs.1]
    exact continuousOn_const.add
      (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral'
        hint_as left_mem_uIcc).continuousOn
  refine hprim.congr fun r hr ↦ ?_
  have hr_ico : r ∈ IcoTop t₀ (T : WithTop ℝ) := by
    rw [icoTop_coe]; exact ⟨ha.1.trans hr.1, hr.2.trans_lt hs.2⟩
  exact impulsiveSol_eq_add_integral_of_disjoint hσ hF hx ha_ico hr_ico hr.1
    (hdisj.mono_left (Set.Ioc_subset_Ioo_right (hr.2.trans_lt hs.2)))

omit [ProperSpace E] in
private lemma glue_impulsiveSol {σ : Set ℝ} {F G : ℝ → E → E} {t₀ T T' : ℝ} {x₀ x_T : E}
    {x y : ℝ → E} (hσ : IsImpulseSet σ) (hF : IsCaratheodoryLocBounded F)
    (hx : IsImpulsiveSolOn σ F G t₀ (T : WithTop ℝ) x₀ x)
    (hy : IsImpulsiveSolOn σ F G T (T' : WithTop ℝ) x_T y)
    (hTT' : T < T')
    (hint_x : IntegrableOn (fun s ↦ F s (x s)) (Set.Icc t₀ T))
    (hx_T_eq : ∀ u ∈ Set.Ico t₀ T, Disjoint (Set.Ioo u T) σ →
      Filter.Tendsto x (nhdsWithin T (Set.Iio T)) (nhds (x u + ∫ s in u..T, F s (x s))))
    (hx_T_in : ∀ l : E, Filter.Tendsto x (nhdsWithin T (Set.Iio T)) (nhds l) →
      T ∈ σ → x_T = G T l)
    (hx_T_out : ∀ l : E, Filter.Tendsto x (nhdsWithin T (Set.Iio T)) (nhds l) →
      T ∉ σ → x_T = l) :
    IsImpulsiveSolOn σ F G t₀ (T' : WithTop ℝ) x₀ (fun t ↦ if t < T then x t else y t) := by
  classical
  let z : ℝ → E := fun t ↦ if t < T then x t else y t
  have ht₀T : t₀ < T := WithTop.coe_lt_coe.mp (isImpulsiveSolOn_iff.mp hx).2.1
  have ht₀ : 0 ≤ t₀ := (isImpulsiveSolOn_iff.mp hx).1
  have hy_init : y T = x_T := (isImpulsiveSolOn_iff.mp hy).2.2.1
  have hint_z : ∀ S ∈ IcoTop t₀ (T' : WithTop ℝ),
      IntegrableOn (fun s ↦ F s (z s)) (Set.Icc t₀ S) := by
    intro S hS
    rw [icoTop_coe] at hS
    rcases lt_or_ge S T with hST | hTS
    · have heq : Set.EqOn (fun s ↦ F s (z s)) (fun s ↦ F s (x s)) (Set.Icc t₀ S) := by
        intro s hs; dsimp only [z]; rw [ite_eq_left (hs.2.trans_lt hST)]
      exact (hint_x.mono_set (Set.Icc_subset_Icc_right hST.le)).congr_fun heq.symm
        measurableSet_Icc
    · rw [← Set.Icc_union_Icc_eq_Icc ht₀T.le hTS]
      have hx_part : IntegrableOn (fun s ↦ F s (z s)) (Set.Icc t₀ T) := by
        refine Integrable.congr hint_x ?_
        rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Icc]
        refine measure_mono_null (fun s hs ↦ ?_) (measure_singleton T)
        by_cases hsT : s = T
        · exact hsT
        · exfalso
          apply hs.1
          have hlt : s < T := lt_of_le_of_ne hs.2.2 hsT
          dsimp only [z]; rw [ite_eq_left hlt]
      have hy_part : IntegrableOn (fun s ↦ F s (z s)) (Set.Icc T S) := by
        have hS_ico : S ∈ IcoTop T (T' : WithTop ℝ) :=
          mem_icoTop_iff.mpr ⟨hTS, WithTop.coe_lt_coe.mpr hS.2⟩
        refine (hF.integrableOn_comp_of_impulsiveSol hσ hy hS_ico).congr_fun
          (fun s hs ↦ ?_) measurableSet_Icc
        dsimp only [z]; rw [ite_eq_right (not_lt.mpr hs.1)]
      exact hx_part.union hy_part
  rw [isImpulsiveSolOn_iff_piecewise_integral (T_x := (T' : WithTop ℝ)) (G := G) hσ hint_z]
  refine ⟨ht₀, WithTop.coe_lt_coe.mpr (ht₀T.trans hTT'), fun t ht ↦ ?_⟩
  have hx_pw := (isImpulsiveSolOn_iff_piecewise_integral (T_x := (T : WithTop ℝ)) (G := G) hσ
    (fun S hS ↦ hint_x.mono_set (Set.Icc_subset_Icc_right
      (WithTop.coe_lt_coe.mp (mem_icoTop_iff.mp hS).2).le))).mp hx
  have hy_pw := (isImpulsiveSolOn_iff_piecewise_integral (T_x := (T' : WithTop ℝ)) (G := G) hσ
    (fun S hS ↦ hF.integrableOn_comp_of_impulsiveSol hσ hy hS)).mp hy
  obtain ⟨a, ha_ico_r, hdisj_aT, _⟩ := exists_impulseFree_tail hσ hF hx
  have ht₀a : t₀ ≤ a := ha_ico_r.1
  have haT : a < T := ha_ico_r.2
  have hlim_aT := hx_T_eq a ha_ico_r hdisj_aT
  have hz_left_T : Function.leftLim z T = x a + ∫ s in a..T, F s (x s) := by
    have hEq : Set.EqOn z x (Set.Ioo a T) := fun s hs ↦ by dsimp only [z]; rw [ite_eq_left hs.2]
    rw [← leftLim_eq_of_eqOn_Ioo haT hEq.symm ⟨_, hlim_aT⟩]
    exact leftLim_eq_of_tendsto hlim_aT
  have hz_at_T : z T = x₀ + (∫ s in t₀..T, F s (z s)) +
      ((impulsesIn σ t₀ T).map
        (fun τ ↦ G τ (Function.leftLim z τ) - Function.leftLim z τ)).sum := by
    have ha_ico : a ∈ IcoTop t₀ (T : WithTop ℝ) :=
      mem_icoTop_iff.mpr ⟨ht₀a, WithTop.coe_lt_coe.mpr haT⟩
    have hxa := hx_pw.2.2 a ha_ico
    have hsum_a : ((impulsesIn σ t₀ a).map
        (fun τ ↦ G τ (Function.leftLim x τ) - Function.leftLim x τ)).sum =
        ((impulsesIn σ t₀ a).map
          (fun τ ↦ G τ (Function.leftLim z τ) - Function.leftLim z τ)).sum := by
      refine congrArg List.sum (List.map_congr_left fun τ hτ ↦ ?_)
      obtain ⟨_, ht₀τ, hτa⟩ := hσ.mem_impulsesIn_iff.mp hτ
      have hτ_ico : τ ∈ IcoTop t₀ (T : WithTop ℝ) :=
        mem_icoTop_iff.mpr ⟨ht₀τ.le, WithTop.coe_lt_coe.mpr (hτa.trans_lt haT)⟩
      have hEq : Set.EqOn x z (Set.Ioo t₀ τ) := fun s hs ↦ by
        dsimp only [z]; rw [ite_eq_left (hs.2.trans (hτa.trans_lt haT))]
      rw [leftLim_eq_of_eqOn_Ioo ht₀τ hEq (hx.2.2.2.2.2.1 τ hτ_ico ht₀τ)]
    have hT_ico : T ∈ IcoTop t₀ (T' : WithTop ℝ) :=
      mem_icoTop_iff.mpr ⟨ht₀T.le, WithTop.coe_lt_coe.mpr hTT'⟩
    have hint_t₀a : IntervalIntegrable (fun s ↦ F s (z s)) volume t₀ a :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀a).mpr
        ((hint_z T hT_ico).mono_set (Set.Icc_subset_Icc_right haT.le))
    have hint_aT_z : IntervalIntegrable (fun s ↦ F s (z s)) volume a T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le haT.le).mpr
        ((hint_z T hT_ico).mono_set (Set.Icc_subset_Icc_left ht₀a))
    have hint_eq_t₀a : (∫ s in t₀..a, F s (x s)) = ∫ s in t₀..a, F s (z s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht₀a] at hs
        dsimp only [z]; rw [ite_eq_left (hs.2.trans_lt haT)]
    have hint_eq_aT : (∫ s in a..T, F s (x s)) = ∫ s in a..T, F s (z s) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff, measure_singleton]
      filter_upwards [hne] with s hsT hs
      rw [Set.uIoc_of_le haT.le] at hs
      dsimp only [z]; rw [ite_eq_left (lt_of_le_of_ne hs.2 hsT)]
    have hzT_eq : z T = x_T := by dsimp only [z]; rw [ite_eq_right (lt_irrefl T), hy_init]
    have hx_arg : x a + ∫ s in a..T, F s (x s) =
        x₀ + (∫ s in t₀..a, F s (z s)) +
          ((impulsesIn σ t₀ a).map
            (fun τ ↦ G τ (Function.leftLim z τ) - Function.leftLim z τ)).sum +
          ∫ s in a..T, F s (z s) := by
      rw [hxa, hsum_a, hint_eq_t₀a, hint_eq_aT]
    by_cases hTσ : T ∈ σ
    · have himp_aT : impulsesIn σ a T = [T] := hσ.impulsesIn_eq_singleton haT hTσ hdisj_aT
      rw [hzT_eq, hx_T_in _ hlim_aT hTσ, hx_arg,
        hσ.impulsesIn_append ht₀a haT.le, himp_aT, List.map_append, List.map_singleton,
        List.sum_append, List.sum_singleton, hz_left_T, hx_arg,
        ← intervalIntegral.integral_add_adjacent_intervals hint_t₀a hint_aT_z]
      abel
    · have hdisj_ioc : Disjoint (Set.Ioc a T) σ := by
        rw [Set.disjoint_left]
        intro r hr hrσ
        rcases eq_or_lt_of_le hr.2 with rfl | hrT
        · exact hTσ hrσ
        · exact Set.disjoint_left.mp hdisj_aT ⟨hr.1, hrT⟩ hrσ
      have himp_aT : impulsesIn σ a T = [] := impulsesIn_eq_nil_of_disjoint_Ioc hdisj_ioc
      rw [hzT_eq, hx_T_out _ hlim_aT hTσ, hx_arg,
        hσ.impulsesIn_append ht₀a haT.le, himp_aT, List.append_nil,
        ← intervalIntegral.integral_add_adjacent_intervals hint_t₀a hint_aT_z]
      abel
  rw [icoTop_coe] at ht
  rcases lt_trichotomy t T with htT | rfl | hTt
  · have ht_ico : t ∈ IcoTop t₀ (T : WithTop ℝ) :=
      mem_icoTop_iff.mpr ⟨ht.1, WithTop.coe_lt_coe.mpr htT⟩
    have hxt := hx_pw.2.2 t ht_ico
    have hz_eq_xt : z t = x t := by dsimp only [z]; rw [ite_eq_left htT]
    have hint_eq : (∫ s in t₀..t, F s (x s)) = ∫ s in t₀..t, F s (z s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le ht.1] at hs
        dsimp only [z]; rw [ite_eq_left (hs.2.trans_lt htT)]
    have hsum_eq : ((impulsesIn σ t₀ t).map
        (fun τ ↦ G τ (Function.leftLim x τ) - Function.leftLim x τ)).sum =
        ((impulsesIn σ t₀ t).map
          (fun τ ↦ G τ (Function.leftLim z τ) - Function.leftLim z τ)).sum := by
      refine congrArg List.sum (List.map_congr_left fun τ hτ ↦ ?_)
      obtain ⟨_, ht₀τ, hτt⟩ := hσ.mem_impulsesIn_iff.mp hτ
      have hτ_ico : τ ∈ IcoTop t₀ (T : WithTop ℝ) :=
        mem_icoTop_iff.mpr ⟨ht₀τ.le, WithTop.coe_lt_coe.mpr (hτt.trans_lt htT)⟩
      have hEq : Set.EqOn x z (Set.Ioo t₀ τ) := fun s hs ↦ by
        dsimp only [z]; rw [ite_eq_left (hs.2.trans (hτt.trans_lt htT))]
      rw [leftLim_eq_of_eqOn_Ioo ht₀τ hEq (hx.2.2.2.2.2.1 τ hτ_ico ht₀τ)]
    rw [hz_eq_xt, hxt, hint_eq, hsum_eq]
  · exact hz_at_T
  · have ht_ico_y : t ∈ IcoTop T (T' : WithTop ℝ) :=
      mem_icoTop_iff.mpr ⟨hTt.le, WithTop.coe_lt_coe.mpr ht.2⟩
    have hyt := hy_pw.2.2 t ht_ico_y
    have hz_eq_yt : z t = y t := by dsimp only [z]; rw [ite_eq_right (not_lt.mpr hTt.le)]
    have hint_eq : (∫ s in T..t, F s (y s)) = ∫ s in T..t, F s (z s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hTt.le] at hs
        dsimp only [z]; rw [ite_eq_right (not_lt.mpr hs.1)]
    have hsum_eq : ((impulsesIn σ T t).map
        (fun τ ↦ G τ (Function.leftLim y τ) - Function.leftLim y τ)).sum =
        ((impulsesIn σ T t).map
          (fun τ ↦ G τ (Function.leftLim z τ) - Function.leftLim z τ)).sum := by
      refine congrArg List.sum (List.map_congr_left fun τ hτ ↦ ?_)
      obtain ⟨_, hTτ, hτt⟩ := hσ.mem_impulsesIn_iff.mp hτ
      have hτ_ico : τ ∈ IcoTop T (T' : WithTop ℝ) :=
        mem_icoTop_iff.mpr ⟨hTτ.le, WithTop.coe_lt_coe.mpr (hτt.trans_lt ht.2)⟩
      have hEq : Set.EqOn y z (Set.Ioo T τ) := fun s hs ↦ by
        dsimp only [z]; rw [ite_eq_right (not_lt.mpr hs.1.le)]
      rw [leftLim_eq_of_eqOn_Ioo hTτ hEq (hy.2.2.2.2.2.1 τ hτ_ico hTτ)]
    have ht_ico_z : t ∈ IcoTop t₀ (T' : WithTop ℝ) :=
      mem_icoTop_iff.mpr ⟨ht.1, WithTop.coe_lt_coe.mpr ht.2⟩
    have hint_t₀T : IntervalIntegrable (fun s ↦ F s (z s)) volume t₀ T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀T.le).mpr
        ((hint_z t ht_ico_z).mono_set (Set.Icc_subset_Icc_right hTt.le))
    have hint_Tt : IntervalIntegrable (fun s ↦ F s (z s)) volume T t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hTt.le).mpr
        ((hint_z t ht_ico_z).mono_set (Set.Icc_subset_Icc_left ht₀T.le))
    have hzT_eq : z T = x_T := by dsimp only [z]; rw [ite_eq_right (lt_irrefl T), hy_init]
    rw [hz_eq_yt, hyt, ← hzT_eq, hz_at_T, hint_eq, hsum_eq,
      hσ.impulsesIn_append ht₀T.le hTt.le, List.map_append, List.sum_append,
      ← intervalIntegral.integral_add_adjacent_intervals hint_t₀T hint_Tt]
    abel

/-- **Boundedness dichotomy for finite maximal horizons.** If a maximal impulsive solution
`IsMaximalImpulsiveSolOn σ F G t₀ (T : WithTop ℝ) x₀ x` has finite horizon `T : ℝ`, then its
image `x '' Set.Ico t₀ T` cannot be bounded. -/
theorem not_isBounded_of_maximal_lt_top {σ : Set ℝ} {F G : ℝ → E → E} {t₀ T : ℝ} {x₀ : E}
    {x : ℝ → E} (hσ : IsImpulseSet σ) (hF : IsCaratheodoryLocBounded F)
    (hmax : IsMaximalImpulsiveSolOn σ F G t₀ (T : WithTop ℝ) x₀ x) :
    ¬ Bornology.IsBounded (x '' Set.Ico t₀ T) := by
  classical
  intro hbdd
  have hx := hmax.1
  have ht₀T : t₀ < T := WithTop.coe_lt_coe.mp (isImpulsiveSolOn_iff.mp hx).2.1
  have ht₀ : 0 ≤ t₀ := (isImpulsiveSolOn_iff.mp hx).1
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : E)
  have hx_meas := aestronglyMeasurable_impulsiveSol_Icc hσ hx (by rw [icoTop_coe])
  have hint_x : IntegrableOn (fun s ↦ F s (x s)) (Set.Icc t₀ T) := by
    refine hF.integrableOn_of_ae_norm_le (R := R) ht₀T.le hx_meas ?_
    have hneT : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ T), s ≠ T := by
      rw [ae_iff, Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono_null (fun s hs ↦ by simpa using hs.1) (measure_singleton T)
    filter_upwards [ae_restrict_mem measurableSet_Icc, hneT] with s hs hsT
    simpa [Metric.mem_closedBall] using hR ⟨s, ⟨hs.1, lt_of_le_of_ne hs.2 hsT⟩, rfl⟩
  have hx_T_eq : ∀ u ∈ Set.Ico t₀ T, Disjoint (Set.Ioo u T) σ →
      Filter.Tendsto x (nhdsWithin T (Set.Iio T)) (nhds (x u + ∫ s in u..T, F s (x s))) := by
    intro u hu hdisj_u
    have huT : u < T := hu.2
    have hcont_int : ContinuousOn (fun r ↦ x u + ∫ s in u..r, F s (x s)) (Set.Icc u T) := by
      rw [← Set.uIcc_of_le huT.le]
      have hint_uT : IntervalIntegrable (fun s ↦ F s (x s)) volume u T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le huT.le).mpr
          (hint_x.mono_set (Set.Icc_subset_Icc_left hu.1))
      exact continuousOn_const.add
        (IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral'
          hint_uT left_mem_uIcc).continuousOn
    have htend_int : Filter.Tendsto (fun r ↦ x u + ∫ s in u..r, F s (x s))
        (nhdsWithin T (Set.Iio T)) (nhds (x u + ∫ s in u..T, F s (x s))) := by
      have hmem : Set.Icc u T ∈ nhdsWithin T (Set.Iio T) :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT huT) Set.Ioo_subset_Icc_self
      exact (hcont_int T (right_mem_Icc.mpr huT.le)).tendsto.mono_left (nhdsWithin_le_of_mem hmem)
    refine htend_int.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT huT) fun r hr ↦ ?_)
    have hu_ico : u ∈ IcoTop t₀ (T : WithTop ℝ) :=
      mem_icoTop_iff.mpr ⟨hu.1, WithTop.coe_lt_coe.mpr huT⟩
    have hr_ico : r ∈ IcoTop t₀ (T : WithTop ℝ) :=
      mem_icoTop_iff.mpr ⟨hu.1.trans hr.1.le, WithTop.coe_lt_coe.mpr hr.2⟩
    exact (impulsiveSol_eq_add_integral_of_disjoint hσ hF hx hu_ico hr_ico hr.1.le
      (hdisj_u.mono_left (Set.Ioc_subset_Ioo_right hr.2))).symm
  obtain ⟨a, ha_ico, hdisj_aT, _⟩ := exists_impulseFree_tail hσ hF hx
  let l_T : E := x a + ∫ s in a..T, F s (x s)
  have hlim_T : Filter.Tendsto x (nhdsWithin T (Set.Iio T)) (nhds l_T) :=
    hx_T_eq a ha_ico hdisj_aT
  let x_T : E := if T ∈ σ then G T l_T else l_T
  obtain ⟨T', y, hTT', hy⟩ := exists_local_caratheodory_impulsiveSol hσ hF (ht₀.trans ht₀T.le) x_T
  let z : ℝ → E := fun t ↦ if t < T then x t else y t
  have hz_sol : IsImpulsiveSolOn σ F G t₀ (T' : WithTop ℝ) x₀ z :=
    glue_impulsiveSol hσ hF hx hy hTT' hint_x hx_T_eq
      (fun l hl hTσ ↦ by
        rw [tendsto_nhds_unique hl hlim_T]; dsimp only [x_T]; rw [ite_eq_left hTσ])
      (fun l hl hTσ ↦ by
        rw [tendsto_nhds_unique hl hlim_T]; dsimp only [x_T]; rw [ite_eq_right hTσ])
  have hEq_xz : Set.EqOn x z (IcoTop t₀ (T : WithTop ℝ)) := by
    intro t ht; rw [icoTop_coe] at ht; dsimp only [z]; rw [ite_eq_left ht.2]
  have hT_eq := hmax.2 (T' : WithTop ℝ) z hz_sol (WithTop.coe_le_coe.mpr hTT'.le) hEq_xz
  exact hTT'.ne (WithTop.coe_eq_coe.mp hT_eq.symm)

/-- **Norm blow-up at finite maximal horizons.** If a maximal impulsive solution
`IsMaximalImpulsiveSolOn σ F G t₀ (T : WithTop ℝ) x₀ x` has finite horizon `T : ℝ`, then
`‖x t‖ → +∞` as `t → T⁻`. -/
theorem tendsto_norm_atTop_of_maximal_lt_top {σ : Set ℝ} {F G : ℝ → E → E} {t₀ T : ℝ} {x₀ : E}
    {x : ℝ → E} (hσ : IsImpulseSet σ) (hF : IsCaratheodoryLocBounded F)
    (hmax : IsMaximalImpulsiveSolOn σ F G t₀ (T : WithTop ℝ) x₀ x) :
    Filter.Tendsto (fun t ↦ ‖x t‖) (nhdsWithin T (Set.Iio T)) Filter.atTop := by
  by_contra hnot
  rw [Filter.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨B, hB⟩ := hnot
  have hx := hmax.1
  have ht₀T : t₀ < T := WithTop.coe_lt_coe.mp (isImpulsiveSolOn_iff.mp hx).2.1
  let R : ℝ := max B 0 + 1
  obtain ⟨m, hm_int, hm_bound⟩ := hF.2.2 t₀ T R ht₀T.le (by positivity)
  let m' : ℝ → ℝ := fun s ↦ max (m s) 0
  have hm'_nn : ∀ s, 0 ≤ m' s := fun s ↦ le_max_right (m s) 0
  have hm'_int : IntegrableOn m' (Set.Icc t₀ T) :=
    hm_int.sup (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hm'_bound : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ T),
      ∀ ξ ∈ Metric.closedBall (0 : E) R, ‖F s ξ‖ ≤ m' s := by
    filter_upwards [hm_bound] with s hs ξ hξ
    exact (hs ξ hξ).trans (le_max_left (m s) 0)
  obtain ⟨a, ha_ico_r, hdisj_aT, _⟩ := exists_impulseFree_tail hσ hF hx
  have ht₀a : t₀ ≤ a := ha_ico_r.1
  have haT : a < T := ha_ico_r.2
  have hprim_cont : ContinuousOn (fun u ↦ ∫ s in a..u, m' s) (Set.Icc a T) := by
    have h := intervalIntegral.continuousOn_primitive_interval
      (by
        rw [Set.uIcc_of_le haT.le]
        exact hm'_int.mono_set (Set.Icc_subset_Icc_left ht₀a) : IntegrableOn m' (Set.uIcc a T))
    rwa [Set.uIcc_of_le haT.le] at h
  have hprim_tend : Filter.Tendsto (fun u ↦ ∫ s in u..T, m' s)
      (nhdsWithin T (Set.Iio T)) (nhds 0) := by
    have hmem : Set.Icc a T ∈ nhdsWithin T (Set.Iio T) :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT haT) Set.Ioo_subset_Icc_self
    have ht := (hprim_cont T (right_mem_Icc.mpr haT.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem hmem)
    have hsub_tend : Filter.Tendsto (fun u ↦ (∫ s in a..T, m' s) - (∫ s in a..u, m' s))
        (nhdsWithin T (Set.Iio T)) (nhds 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := ∫ s in a..T, m' s)).sub ht
    refine hsub_tend.congr' (Filter.eventuallyEq_of_mem hmem fun u hu ↦ ?_)
    have hint1 : IntervalIntegrable m' volume a u :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
        (hm'_int.mono_set (Set.Icc_subset_Icc ht₀a hu.2))
    have hint2 : IntervalIntegrable m' volume u T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hu.2).mpr
        (hm'_int.mono_set (Set.Icc_subset_Icc_left (ht₀a.trans hu.1)))
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    ring
  have hev_small : ∀ᶠ u in nhdsWithin T (Set.Iio T), (∫ s in u..T, m' s) < 1 / 2 :=
    hprim_tend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨t₁, ⟨ht₁_ioo, ht₁_int⟩, ht₁_norm⟩ :=
    ((Filter.Eventually.and (Ioo_mem_nhdsLT haT) hev_small).and_frequently hB).exists
  have hat₁ : a < t₁ := ht₁_ioo.1
  have ht₁T : t₁ < T := ht₁_ioo.2
  have ht₁_lt_R : ‖x t₁‖ < R - 1 := by
    dsimp only [R]; linarith [ht₁_norm, le_max_left B 0]
  have hbound_t₁T : ∀ s ∈ Set.Ico t₁ T, ‖x s‖ ≤ R := by
    intro s hs
    by_contra! hgt_R
    let S : Set ℝ := {u ∈ Set.Icc t₁ s | R ≤ ‖x u‖}
    have hcont_t₁s : ContinuousOn (fun u ↦ ‖x u‖) (Set.Icc t₁ s) :=
      continuous_norm.comp_continuousOn
        ((continuousOn_Icc_of_impulseFree hσ hF hx ha_ico_r ⟨hat₁.le.trans hs.1, hs.2⟩
          hdisj_aT).mono (Set.Icc_subset_Icc_left hat₁.le))
    have hS_closed : IsClosed S := by
      have hS_eq : S = (fun u : Set.Icc t₁ s ↦ (u : ℝ)) ''
          {u : Set.Icc t₁ s | R ≤ ‖x u.1‖} := by
        ext u; simp only [S, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right,
          exists_eq_right]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [hS_eq]
      exact ((isCompact_iff_isCompact_univ.mp isCompact_Icc).of_isClosed_subset
        (isClosed_le continuous_const (continuousOn_iff_continuous_domRestrict.mp hcont_t₁s))
        (Set.subset_univ _)).image continuous_subtype_val |>.isClosed
    have hS_ne : S.Nonempty := ⟨s, ⟨hs.1, le_rfl⟩, hgt_R.le⟩
    have hS_bdd : BddBelow S := ⟨t₁, fun _ hu ↦ hu.1.1⟩
    let sStar : ℝ := sInf S
    have hsStar_mem : sStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have ht₁_le_sStar : t₁ ≤ sStar := hsStar_mem.1.1
    have hsStar_le_s : sStar ≤ s := hsStar_mem.1.2
    have hR_le_sStar : R ≤ ‖x sStar‖ := hsStar_mem.2
    have ht₁_lt_sStar : t₁ < sStar := by
      rcases eq_or_lt_of_le ht₁_le_sStar with heq | hlt
      · rw [← heq] at hR_le_sStar; linarith
      · exact hlt
    have hle_R_ico : ∀ u ∈ Set.Ico t₁ sStar, ‖x u‖ ≤ R := by
      intro u hu
      by_contra! hu_gt
      have hu_in : u ∈ S := ⟨⟨hu.1, hu.2.le.trans hsStar_le_s⟩, hu_gt.le⟩
      exact (csInf_le hS_bdd hu_in).not_gt hu.2
    have hsStar_le_R : ‖x sStar‖ ≤ R := by
      have hcont_sub : ContinuousOn (fun u ↦ ‖x u‖) (Set.Icc t₁ sStar) :=
        hcont_t₁s.mono (Set.Icc_subset_Icc_right hsStar_le_s)
      have hmem : Set.Icc t₁ sStar ∈ nhdsWithin sStar (Set.Iio sStar) :=
        Filter.mem_of_superset (Ioo_mem_nhdsLT ht₁_lt_sStar) Set.Ioo_subset_Icc_self
      have htend := (hcont_sub sStar (right_mem_Icc.mpr ht₁_le_sStar)).tendsto.mono_left
        (nhdsWithin_le_of_mem hmem)
      exact le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT ht₁_lt_sStar)
        fun u hu ↦ hle_R_ico u ⟨hu.1.le, hu.2⟩)
    have hball_t₁sStar : ∀ u ∈ Set.Icc t₁ sStar, ‖x u‖ ≤ R := by
      intro u hu
      rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact hsStar_le_R
      · exact hle_R_ico u ⟨hu.1, hlt⟩
    have ht₁_ico : t₁ ∈ IcoTop t₀ (T : WithTop ℝ) := by
      rw [icoTop_coe]; exact ⟨ht₀a.trans hat₁.le, ht₁T⟩
    have hsStar_ico : sStar ∈ IcoTop t₀ (T : WithTop ℝ) := by
      rw [icoTop_coe]; exact ⟨ht₀a.trans (hat₁.le.trans ht₁_le_sStar), hsStar_le_s.trans_lt hs.2⟩
    have hx_eq_int : x sStar = x t₁ + ∫ u in t₁..sStar, F u (x u) :=
      impulsiveSol_eq_add_integral_of_disjoint hσ hF hx ht₁_ico hsStar_ico ht₁_le_sStar
        (hdisj_aT.mono_left (Set.Ioc_subset_Ioo hat₁.le (hsStar_le_s.trans_lt hs.2)))
    have hsub_t₁sStar : Set.Icc t₁ sStar ⊆ Set.Icc t₀ T :=
      Set.Icc_subset_Icc (ht₀a.trans hat₁.le) (hsStar_le_s.trans hs.2.le)
    have hm'_t₁sStar : IntervalIntegrable m' volume t₁ sStar :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁_le_sStar).mpr
        (hm'_int.mono_set hsub_t₁sStar)
    have hint_le_m : ‖∫ u in t₁..sStar, F u (x u)‖ ≤ ∫ u in t₁..sStar, m' u := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht₁_le_sStar ?_ hm'_t₁sStar
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
        (ae_restrict_of_ae_restrict_of_subset hsub_t₁sStar hm'_bound)] with u hu hu_ioc
      have hu_icc : u ∈ Set.Icc t₁ sStar := Set.Ioc_subset_Icc_self hu_ioc
      exact hu hu_icc (x u) (by simpa [Metric.mem_closedBall] using hball_t₁sStar u hu_icc)
    have hm_le_T : (∫ u in t₁..sStar, m' u) ≤ ∫ u in t₁..T, m' u :=
      intervalIntegral.integral_mono_interval le_rfl ht₁_le_sStar (hsStar_le_s.trans hs.2.le)
        (Eventually.of_forall hm'_nn)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₁T.le).mpr
          (hm'_int.mono_set (Set.Icc_subset_Icc_left (ht₀a.trans hat₁.le))))
    have hnorm_sStar : ‖x sStar‖ ≤ ‖x t₁‖ + ∫ u in t₁..T, m' u := by
      calc ‖x sStar‖ = ‖x t₁ + ∫ u in t₁..sStar, F u (x u)‖ := by rw [hx_eq_int]
        _ ≤ ‖x t₁‖ + ‖∫ u in t₁..sStar, F u (x u)‖ := norm_add_le _ _
        _ ≤ ‖x t₁‖ + ∫ u in t₁..sStar, m' u := by linarith
        _ ≤ ‖x t₁‖ + ∫ u in t₁..T, m' u := by linarith
    linarith
  have ht₁_ico : t₁ ∈ IcoTop t₀ (T : WithTop ℝ) := by
    rw [icoTop_coe]; exact ⟨ht₀a.trans hat₁.le, ht₁T⟩
  obtain ⟨M₀, hM₀⟩ := (hx.isBounded_image_Icc ht₁_ico).subset_closedBall (0 : E)
  have hbdd_all : Bornology.IsBounded (x '' Set.Ico t₀ T) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr ⟨max M₀ R, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases le_or_gt s t₁ with hst₁ | ht₁s
    · exact (by simpa [Metric.mem_closedBall] using hM₀ ⟨s, ⟨hs.1, hst₁⟩, rfl⟩ : ‖x s‖ ≤ M₀).trans
        (le_max_left M₀ R)
    · exact (hbound_t₁T s ⟨ht₁s.le, hs.2⟩).trans (le_max_right M₀ R)
  exact not_isBounded_of_maximal_lt_top hσ hF hmax hbdd_all

/-- **Global horizon under local affine growth.** If `F` is locally integrably bounded
Carathéodory and satisfies a local affine growth bound `‖F t ξ‖ ≤ α * ‖ξ‖ + β` on compact
intervals, then every maximal impulsive solution `IsMaximalImpulsiveSolOn σ F G t₀ T_x x₀ x` has
`T_x = ⊤`. -/
theorem eq_top_of_maximal_of_affine_growth {σ : Set ℝ} {F G : ℝ → E → E} {t₀ : ℝ}
    {T_x : WithTop ℝ} {x₀ : E} {x : ℝ → E}
    (hσ : IsImpulseSet σ) (hF : IsCaratheodoryLocBounded F)
    (haff : ∀ a b : ℝ, a ≤ b → ∃ α β : ℝ,
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc a b), ∀ ξ : E, ‖F t ξ‖ ≤ α * ‖ξ‖ + β)
    (hmax : IsMaximalImpulsiveSolOn σ F G t₀ T_x x₀ x) :
    T_x = ⊤ := by
  by_contra hne_top
  obtain ⟨T, hT_eq⟩ := WithTop.ne_top_iff_exists.mp hne_top
  subst hT_eq
  have hx := hmax.1
  obtain ⟨a, ha_ico_r, hdisj_aT, _⟩ := exists_impulseFree_tail hσ hF hx
  have ht₀a : t₀ ≤ a := ha_ico_r.1
  have haT : a < T := ha_ico_r.2
  have ha_ico : a ∈ IcoTop t₀ (T : WithTop ℝ) := by rw [icoTop_coe]; exact ha_ico_r
  obtain ⟨M₀, hM₀⟩ := (hx.isBounded_image_Icc ha_ico).subset_closedBall (0 : E)
  have hxa_le : ‖x a‖ ≤ M₀ := by
    simpa [Metric.mem_closedBall] using hM₀ ⟨a, ⟨ht₀a, le_rfl⟩, rfl⟩
  obtain ⟨α, β, hαβ⟩ := haff a T haT.le
  let α' : ℝ := max α 0
  let β' : ℝ := max β 0
  have hα'_nn : 0 ≤ α' := le_max_right α 0
  have hβ'_nn : 0 ≤ β' := le_max_right β 0
  have hαβ' : ∀ᵐ u ∂volume.restrict (Set.Icc a T), ∀ ξ : E, ‖F u ξ‖ ≤ α' * ‖ξ‖ + β' := by
    filter_upwards [hαβ] with u hu ξ
    exact (hu ξ).trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left α 0) (norm_nonneg ξ)) (le_max_left β 0))
  have hbound_aT : ∀ t ∈ Set.Ico a T,
      ‖x t‖ ≤ (max M₀ 0 + β' * (T - a)) * Real.exp (α' * (T - a)) := by
    intro t ht
    have hcont_at : ContinuousOn (fun s ↦ ‖x s‖) (Set.Icc a t) :=
      continuous_norm.comp_continuousOn
        (continuousOn_Icc_of_impulseFree hσ hF hx ha_ico_r ht hdisj_aT)
    have hgr_at : ∀ s ∈ Set.Icc a t,
        ‖x s‖ ≤ (max M₀ 0 + β' * (T - a)) + ∫ u in a..s, α' * ‖x u‖ := by
      intro s hs
      have hs_ico : s ∈ IcoTop t₀ (T : WithTop ℝ) := by
        rw [icoTop_coe]; exact ⟨ht₀a.trans hs.1, hs.2.trans_lt ht.2⟩
      have hx_eq_s : x s = x a + ∫ u in a..s, F u (x u) :=
        impulsiveSol_eq_add_integral_of_disjoint hσ hF hx ha_ico hs_ico hs.1
          (hdisj_aT.mono_left (Set.Ioc_subset_Ioo_right (hs.2.trans_lt ht.2)))
      have hsub_as : Set.Icc a s ⊆ Set.Icc a T := Set.Icc_subset_Icc_right (hs.2.trans ht.2.le)
      have hint_lin : IntervalIntegrable (fun u ↦ α' * ‖x u‖) volume a s :=
        ContinuousOn.intervalIntegrable (by
          rw [Set.uIcc_of_le hs.1]
          exact continuousOn_const.mul (hcont_at.mono (Set.Icc_subset_Icc_right hs.2)))
      have hint_rhs : IntervalIntegrable (fun u ↦ α' * ‖x u‖ + β') volume a s :=
        hint_lin.add intervalIntegrable_const
      have hnorm_le : ‖x s‖ ≤ ‖x a‖ + ∫ u in a..s, (α' * ‖x u‖ + β') := by
        have hint_le : ‖∫ u in a..s, F u (x u)‖ ≤ ∫ u in a..s, (α' * ‖x u‖ + β') := by
          refine intervalIntegral.norm_integral_le_of_norm_le hs.1 ?_ hint_rhs
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
            (ae_restrict_of_ae_restrict_of_subset hsub_as hαβ')] with u hu hu_ioc
          exact hu (Set.Ioc_subset_Icc_self hu_ioc) (x u)
        rw [hx_eq_s]
        exact (norm_add_le _ _).trans (add_le_add le_rfl hint_le)
      have hconst_int : (∫ _ in a..s, β') = β' * (s - a) := by
        simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [intervalIntegral.integral_add hint_lin intervalIntegrable_const, hconst_int] at hnorm_le
      have hβ_le : β' * (s - a) ≤ β' * (T - a) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right (hs.2.trans ht.2.le) a) hβ'_nn
      linarith [hxa_le.trans (le_max_left M₀ 0)]
    have hgr_res := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hcont_at
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hα'_nn) hgr_at t (right_mem_Icc.mpr ht.1)
    have hα_int_eq : (∫ _ in a..t, α') = α' * (t - a) := by
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hα_int_eq] at hgr_res
    refine hgr_res.trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le a) hα'_nn
  let C_T : ℝ := (max M₀ 0 + β' * (T - a)) * Real.exp (α' * (T - a))
  have hbdd_all : Bornology.IsBounded (x '' Set.Ico t₀ T) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : E)).mpr ⟨max M₀ C_T, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases le_or_gt s a with hsa | has
    · exact (by simpa [Metric.mem_closedBall] using hM₀ ⟨s, ⟨hs.1, hsa⟩, rfl⟩ : ‖x s‖ ≤ M₀).trans
        (le_max_left M₀ C_T)
    · exact (hbound_aT s ⟨has.le, hs.2⟩).trans (le_max_right M₀ C_T)
  exact not_isBounded_of_maximal_lt_top hσ hF hmax hbdd_all

/-- **Global Carathéodory impulsive ODE existence under local affine growth.** For any
`IsImpulseSet σ`, locally integrably bounded Carathéodory vector field `F` with local affine
growth `‖F t ξ‖ ≤ α * ‖ξ‖ + β`, jump map `G`, initial time `t₀ ≥ 0`, and initial state `x₀ : E`
in a proper Banach space `E`, there exists a global impulsive solution
`IsImpulsiveSolOn σ F G t₀ ⊤ x₀ x`. -/
theorem exists_global_impulsiveSol_of_affine_growth {σ : Set ℝ} {F G : ℝ → E → E} {t₀ : ℝ}
    (hσ : IsImpulseSet σ) (hF : IsCaratheodoryLocBounded F)
    (haff : ∀ a b : ℝ, a ≤ b → ∃ α β : ℝ,
      ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc a b), ∀ ξ : E, ‖F t ξ‖ ≤ α * ‖ξ‖ + β)
    (ht₀ : 0 ≤ t₀) (x₀ : E) :
    ∃ x : ℝ → E, IsImpulsiveSolOn σ F G t₀ ⊤ x₀ x := by
  obtain ⟨T₁, x₁, _, hx₁⟩ := exists_local_caratheodory_impulsiveSol hσ hF ht₀ x₀
  obtain ⟨T_x, x, hmax, _, _⟩ := exists_maximal_impulsiveSol hx₁
  have htop : T_x = ⊤ := eq_top_of_maximal_of_affine_growth hσ hF haff hmax
  exact ⟨x, htop ▸ hmax.1⟩

end ProperSpaceCaratheodory

end PaperLib.Dynamics
