/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovProcess.FirstPassageTransience

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Killed and Stopped Continuous-Time Markov Chains

For a sub-conservative $Q$-matrix $Q$ on a countable discrete state space $S$ and a subset
$A \subseteq S$, this module establishes exact sample-path and transition-kernel formulas
for two canonical path transformations of $Q$:

1. **Killing upon entering $A$ (`Q.restrictSet A`)**:
   - $P_t^{A,\infty}(x, y) = \mathbb{P}_x(\omega(t) = y,\, t < T_A)$
     (`ProbabilityTheory.QMatrix.restrictSet_transProbENN_eq`,
     `ProbabilityTheory.QMatrix.restrictSet_transProb_eq`),
   - $G^{A,\infty}(x, y) = \int_0^\infty \mathbb{P}_x(\omega(t) = y,\, t < T_A)\,\mathrm{d}t$
     (`ProbabilityTheory.QMatrix.restrictSet_resolventENN_eq`),
   - $\mathbb{P}_x^A(T_B < \zeta^A) = \mathbb{P}_x(T_B < T_A \wedge \zeta)$
     (`ProbabilityTheory.QMatrix.restrictSet_firstHitTime_eq`,
     `ProbabilityTheory.QMatrix.restrictSet_firstHitTime_sub_eq`),
   - Switching identity $\pi(x) G^{A,\infty}(x, y) = \pi(y) \widehat{G}^{A,\infty}(y, x)$
     (`ProbabilityTheory.QMatrix.dual_restrictSet_resolventENN_eq`,
     `ProbabilityTheory.QMatrix.dual_restrictSet_resolvent_eq`).
2. **Stopping upon hitting $A$ (`Q.stopOn A`)**:
   - $\overline{\mathbb{P}}_x^A =
     (\omega \mapsto \omega(\cdot \wedge T_A(\omega)))_* \mathbb{P}_x$
     (`ProbabilityTheory.QMatrix.stopOn_ctmcLaw_eq`),
   - $\overline{P}_t^{A,\infty}(x, y) = \mathbb{P}_x(\omega(t \wedge T_A(\omega)) = y)$
     (`ProbabilityTheory.QMatrix.stopOn_transProbENN_eq`,
     `ProbabilityTheory.QMatrix.stopOn_transProb_eq`).

## Main declarations

* `ProbabilityTheory.CTMCPath.killAt`, `ProbabilityTheory.CTMCPath.stopAt`: path-level killing
  and stopping operators on `CTMCPath S`.
* `ProbabilityTheory.QMatrix.restrictSet_transProbENN_eq`,
  `ProbabilityTheory.QMatrix.restrictSet_transProb_eq`,
  `ProbabilityTheory.QMatrix.restrictSet_resolventENN_eq`,
  `ProbabilityTheory.QMatrix.restrictSet_firstHitTime_eq`,
  `ProbabilityTheory.QMatrix.restrictSet_firstHitTime_sub_eq`,
  `ProbabilityTheory.QMatrix.dual_restrictSet_resolventENN_eq`,
  `ProbabilityTheory.QMatrix.dual_restrictSet_resolvent_eq`.
* `ProbabilityTheory.QMatrix.stopOn_ctmcLaw_eq`,
  `ProbabilityTheory.QMatrix.stopOn_transProbENN_eq`,
  `ProbabilityTheory.QMatrix.stopOn_transProb_eq`.
-/

public section

open MeasureTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Path killing and stopping operators -/

namespace CTMCPath

section KillStopOps

variable {S : Type*}

/-- Path killed at time `t₀ : WithTop ℝ≥0`: agrees with `ω` for `(t : WithTop ℝ≥0) < t₀` and
takes the cemetery state `none` for `t₀ ≤ t`. -/
noncomputable def killAt (ω : CTMCPath S) (t₀ : WithTop ℝ≥0) : CTMCPath S where
  toFun t := @ite _ ((t : WithTop ℝ≥0) < t₀) (Classical.propDecidable _) (ω t) none
  cemetery_absorbing s t hst hs := by
    by_cases hs_lt : (s : WithTop ℝ≥0) < t₀ <;> by_cases ht_lt : (t : WithTop ℝ≥0) < t₀
    · rw [ite_eq_left hs_lt] at hs; rw [ite_eq_left ht_lt]; exact ω.cemetery_absorbing hst hs
    · rw [ite_eq_right ht_lt]
    · exact absurd (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hst) ht_lt) hs_lt
    · rw [ite_eq_right ht_lt]
  right_const t := by
    by_cases hlt : (t : WithTop ℝ≥0) < t₀
    · obtain ⟨δ, hδ, hconst⟩ := ω.right_const t
      cases ht₀ : t₀ with
      | top =>
          subst ht₀
          refine ⟨δ, hδ, fun s hts hs ↦ ?_⟩
          have hs_lt : (s : WithTop ℝ≥0) < (⊤ : WithTop ℝ≥0) := WithTop.coe_lt_top s
          rw [ite_eq_left hs_lt, ite_eq_left hlt]
          exact hconst s hts hs
      | coe r =>
          subst ht₀
          have htr : t < r := WithTop.coe_lt_coe.mp hlt
          refine ⟨min δ (r - t), lt_min hδ (tsub_pos_of_lt htr), fun s hts hs ↦ ?_⟩
          have hsr : s < r := by
            have hle : t + min δ (r - t) ≤ r := by
              calc t + min δ (r - t) ≤ t + (r - t) := add_le_add_right (min_le_right _ _) t
                _ = r := add_tsub_cancel_of_le htr.le
            exact lt_of_lt_of_le hs hle
          have hs_lt : (s : WithTop ℝ≥0) < (r : WithTop ℝ≥0) := WithTop.coe_lt_coe.mpr hsr
          have hs_d : s < t + δ := lt_of_lt_of_le hs (add_le_add_right (min_le_left _ _) t)
          rw [ite_eq_left hs_lt, ite_eq_left hlt]
          exact hconst s hts hs_d
    · refine ⟨1, one_pos, fun s hts _ ↦ ?_⟩
      have hnot : ¬ (s : WithTop ℝ≥0) < t₀ := fun hs ↦
        hlt (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hts) hs)
      rw [ite_eq_right hnot, ite_eq_right hlt]

/-- Pointwise evaluation of `CTMCPath.killAt`. -/
@[simp, grind =]
lemma killAt_apply (ω : CTMCPath S) (t₀ : WithTop ℝ≥0) (t : ℝ≥0)
    [Decidable ((t : WithTop ℝ≥0) < t₀)] :
    ω.killAt t₀ t = if (t : WithTop ℝ≥0) < t₀ then ω t else none := by
  change @ite _ ((t : WithTop ℝ≥0) < t₀) (Classical.propDecidable _) (ω t) none = _
  split_ifs <;> rfl

/-- `(ω.killAt t₀) t = none` iff `min ω.lifetime t₀ ≤ t`. -/
lemma killAt_eq_none_iff (ω : CTMCPath S) (t₀ : WithTop ℝ≥0) (t : ℝ≥0) :
    ω.killAt t₀ t = none ↔ min ω.lifetime t₀ ≤ t := by
  classical
  rw [killAt_apply]
  by_cases hlt : (t : WithTop ℝ≥0) < t₀
  · rw [ite_eq_left hlt, eq_none_iff_lifetime_le, min_le_iff]
    exact ⟨fun h ↦ Or.inl h, fun h ↦ h.elim id fun ht₀ ↦ absurd hlt (not_lt.mpr ht₀)⟩
  · rw [ite_eq_right hlt]
    exact ⟨fun _ ↦ le_trans (min_le_right _ _) (not_lt.mp hlt), fun _ ↦ rfl⟩

/-- Lifetime of `ω.killAt t₀` equals `min ω.lifetime t₀`. -/
lemma lifetime_killAt (ω : CTMCPath S) (t₀ : WithTop ℝ≥0) :
    (ω.killAt t₀).lifetime = min ω.lifetime t₀ := by
  refine le_antisymm ?_ ?_
  · by_contra hgt
    push Not at hgt
    cases hmin : min ω.lifetime t₀ with
    | top =>
        rw [hmin] at hgt
        exact not_lt.mpr le_top hgt
    | coe r =>
        rw [hmin] at hgt
        have hnone : ω.killAt t₀ r = none :=
          (killAt_eq_none_iff ω t₀ r).mpr (by rw [hmin])
        exact absurd hgt (not_lt.mpr (lifetime_le_of_eq_none hnone))
  · rw [lifetime_def (ω.killAt t₀)]
    refine le_iInf₂ fun t ht ↦ ?_
    exact (killAt_eq_none_iff ω t₀ t).mp ht

/-- For `B : Set S`, `((ω.killAt t₀).firstHitTime B) < (ω.killAt t₀).lifetime` iff
`ω.firstHitTime B < min ω.lifetime t₀`. -/
lemma firstHitTime_killAt_lt_lifetime_iff (ω : CTMCPath S) (t₀ : WithTop ℝ≥0) (B : Set S) :
    (ω.killAt t₀).firstHitTime B < (ω.killAt t₀).lifetime ↔
      ω.firstHitTime B < min ω.lifetime t₀ := by
  have h1 : (ω.killAt t₀).firstHitTime B < (ω.killAt t₀).lifetime ↔
      ∃ t : ℝ≥0, (t : WithTop ℝ≥0) < min ω.lifetime t₀ ∧ ∃ x ∈ B, ω t = some x := by
    constructor
    · intro hfin
      have htop : (ω.killAt t₀).firstHitTime B < ⊤ :=
        lt_of_lt_of_le hfin le_top
      obtain ⟨x, hx, hmem⟩ := eval_firstHitTime_mem htop
      set t := ((ω.killAt t₀).firstHitTime B).untopD 0
      have ht_coe : (t : WithTop ℝ≥0) = (ω.killAt t₀).firstHitTime B := by
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp htop.ne
        have hr' : t = r := by dsimp [t]; rw [← hr, WithTop.untopD_coe]
        rw [hr', hr]
      have ht_lt : (t : WithTop ℝ≥0) < min ω.lifetime t₀ := by
        rwa [← lifetime_killAt ω t₀, ht_coe]
      have ht₀ : (t : WithTop ℝ≥0) < t₀ := lt_of_lt_of_le ht_lt (min_le_right _ _)
      classical
      rw [killAt_apply, ite_eq_left ht₀] at hmem
      exact ⟨t, ht_lt, x, hx, hmem⟩
    · rintro ⟨t, ht_lt, x, hx, hxt⟩
      have ht₀ : (t : WithTop ℝ≥0) < t₀ := lt_of_lt_of_le ht_lt (min_le_right _ _)
      have hkill : ω.killAt t₀ t = some x := by
        classical
        rw [killAt_apply, ite_eq_left ht₀, hxt]
      exact (firstHitTime_le_of_mem hx hkill).trans_lt (by rw [lifetime_killAt]; exact ht_lt)
  rw [h1]
  constructor
  · rintro ⟨t, ht_lt, x, hx, hxt⟩
    exact (firstHitTime_le_of_mem hx hxt).trans_lt ht_lt
  · intro hfin
    have htop : ω.firstHitTime B < ⊤ := lt_of_lt_of_le hfin le_top
    obtain ⟨x, hx, hmem⟩ := eval_firstHitTime_mem htop
    set t := (ω.firstHitTime B).untopD 0
    have ht_coe : (t : WithTop ℝ≥0) = ω.firstHitTime B := by
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp htop.ne
      have hr' : t = r := by dsimp [t]; rw [← hr, WithTop.untopD_coe]
      rw [hr', hr]
    exact ⟨t, by rwa [ht_coe], x, hx, hmem⟩

/-- Path stopped at time `t₀ : WithTop ℝ≥0`: evaluates `ω` at
`(min (t : WithTop ℝ≥0) t₀).untopD 0`. -/
noncomputable def stopAt (ω : CTMCPath S) (t₀ : WithTop ℝ≥0) : CTMCPath S where
  toFun t := ω ((min (t : WithTop ℝ≥0) t₀).untopD 0)
  cemetery_absorbing s t hst hs := by
    have hle : (min (s : WithTop ℝ≥0) t₀).untopD 0 ≤ (min (t : WithTop ℝ≥0) t₀).untopD 0 := by
      cases t₀ with
      | top =>
          rw [min_eq_left le_top, min_eq_left le_top, WithTop.untopD_coe, WithTop.untopD_coe]
          exact hst
      | coe r =>
          have h1 : (min (s : WithTop ℝ≥0) r).untopD 0 = min s r := by
            rw [← WithTop.coe_min, WithTop.untopD_coe]
          have h2 : (min (t : WithTop ℝ≥0) r).untopD 0 = min t r := by
            rw [← WithTop.coe_min, WithTop.untopD_coe]
          rw [h1, h2]
          exact min_le_min_right r hst
    exact ω.cemetery_absorbing hle hs
  right_const t := by
    cases t₀ with
    | top =>
        obtain ⟨δ, hδ, hconst⟩ := ω.right_const t
        refine ⟨δ, hδ, fun s hts hs ↦ ?_⟩
        rw [min_eq_left le_top, min_eq_left le_top, WithTop.untopD_coe, WithTop.untopD_coe]
        exact hconst s hts hs
    | coe r =>
        by_cases htr : t < r
        · obtain ⟨δ, hδ, hconst⟩ := ω.right_const t
          refine ⟨min δ (r - t), lt_min hδ (tsub_pos_of_lt htr), fun s hts hs ↦ ?_⟩
          have hsr : s < r := by
            have hle : t + min δ (r - t) ≤ r := by
              calc t + min δ (r - t) ≤ t + (r - t) := add_le_add_right (min_le_right _ _) t
                _ = r := add_tsub_cancel_of_le htr.le
            exact lt_of_lt_of_le hs hle
          have hsd : s < t + δ := lt_of_lt_of_le hs (add_le_add_right (min_le_left _ _) t)
          have hm1 : (min (s : WithTop ℝ≥0) (r : WithTop ℝ≥0)).untopD 0 = s := by
            rw [← WithTop.coe_min, WithTop.untopD_coe, min_eq_left hsr.le]
          have hm2 : (min (t : WithTop ℝ≥0) (r : WithTop ℝ≥0)).untopD 0 = t := by
            rw [← WithTop.coe_min, WithTop.untopD_coe, min_eq_left htr.le]
          rw [hm1, hm2, hconst s hts hsd]
        · have hrt : r ≤ t := not_lt.mp htr
          refine ⟨1, one_pos, fun s hts _ ↦ ?_⟩
          have hrs : r ≤ s := hrt.trans hts
          have hm1 : (min (s : WithTop ℝ≥0) (r : WithTop ℝ≥0)).untopD 0 = r := by
            rw [← WithTop.coe_min, WithTop.untopD_coe, min_eq_right hrs]
          have hm2 : (min (t : WithTop ℝ≥0) (r : WithTop ℝ≥0)).untopD 0 = r := by
            rw [← WithTop.coe_min, WithTop.untopD_coe, min_eq_right hrt]
          rw [hm1, hm2]

/-- Pointwise evaluation of `CTMCPath.stopAt`. -/
@[simp, grind =]
lemma stopAt_apply (ω : CTMCPath S) (t₀ : WithTop ℝ≥0) (t : ℝ≥0) :
    ω.stopAt t₀ t = ω ((min (t : WithTop ℝ≥0) t₀).untopD 0) := by
  unfold stopAt; rfl

/-- Measurability of `ω ↦ ω.killAt (T ω)` whenever `T` is a stopping time for
`CTMCPath.ctmcFiltration`. -/
lemma measurable_killAt [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {T : CTMCPath S → WithTop ℝ≥0} (hT : IsStoppingTime (CTMCPath.ctmcFiltration (S := S)) T) :
    Measurable (fun ω : CTMCPath S ↦ ω.killAt (T ω)) := by
  rw [measurable_iff_eval]
  intro t U _
  have hsing : ∀ y : Option S, MeasurableSet ({y} : Set (Option S)) := fun y ↦ by
    cases y with
    | none => exact Option.measurableSet_none
    | some x =>
        simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
          (measurableSet_singleton x)
  have heq : (fun ω : CTMCPath S ↦ ω.killAt (T ω) t) ⁻¹' U =
      ⋃ y ∈ U, {ω : CTMCPath S | ω.killAt (T ω) t = y} := by
    ext ω; simp
  rw [heq]
  refine MeasurableSet.biUnion (Set.to_countable U) fun y _ ↦ ?_
  have ht_lt : MeasurableSet {ω : CTMCPath S | (t : WithTop ℝ≥0) < T ω} :=
    measurableSet_lt measurable_const hT.measurable'
  cases y with
  | none =>
      have hnone : {ω : CTMCPath S | ω.killAt (T ω) t = none} =
          {ω | ¬ (t : WithTop ℝ≥0) < T ω} ∪
            ({ω | (t : WithTop ℝ≥0) < T ω} ∩ {ω | ω t = none}) := by
        ext ω
        classical
        simp only [Set.mem_ofPred_eq, killAt_apply, Set.mem_union, Set.mem_inter_iff]
        by_cases h : (t : WithTop ℝ≥0) < T ω
        · rw [ite_eq_left h]
          exact ⟨fun hw ↦ Or.inr ⟨h, hw⟩, fun hw ↦ hw.elim (absurd h) And.right⟩
        · rw [ite_eq_right h]; exact ⟨fun _ ↦ Or.inl h, fun _ ↦ rfl⟩
      rw [hnone]
      exact ht_lt.compl.union (ht_lt.inter ((hsing none).preimage (measurable_eval t)))
  | some x =>
      have hsome : {ω : CTMCPath S | ω.killAt (T ω) t = some x} =
          {ω | (t : WithTop ℝ≥0) < T ω} ∩ {ω | ω t = some x} := by
        ext ω
        classical
        simp only [Set.mem_ofPred_eq, killAt_apply, Set.mem_inter_iff]
        by_cases h : (t : WithTop ℝ≥0) < T ω
        · rw [ite_eq_left h]; exact ⟨fun hw ↦ ⟨h, hw⟩, And.right⟩
        · rw [ite_eq_right h]
          constructor
          · intro hw; cases hw
          · intro hw; exact absurd hw.1 h
      rw [hsome]
      exact ht_lt.inter ((hsing (some x)).preimage (measurable_eval t))

/-- Measurability of `ω ↦ ω.stopAt (T ω)` whenever `T` is a stopping time for
`CTMCPath.ctmcFiltration`. -/
lemma measurable_stopAt [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {T : CTMCPath S → WithTop ℝ≥0} (hT : IsStoppingTime (CTMCPath.ctmcFiltration (S := S)) T) :
    Measurable (fun ω : CTMCPath S ↦ ω.stopAt (T ω)) := by
  rw [measurable_iff_eval]
  intro t U _
  have hsing : ∀ y : Option S, MeasurableSet ({y} : Set (Option S)) := fun y ↦ by
    cases y with
    | none => exact Option.measurableSet_none
    | some x =>
        simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
          (measurableSet_singleton x)
  have hT_eval := QMatrix.measurable_eval_at_stoppingTime (S := S) hT
  have heq : (fun ω : CTMCPath S ↦ ω.stopAt (T ω) t) ⁻¹' U =
      ({ω : CTMCPath S | (t : WithTop ℝ≥0) < T ω} ∩ (fun ω ↦ ω t) ⁻¹' U) ∪
        (({ω : CTMCPath S | (t : WithTop ℝ≥0) < T ω})ᶜ ∩
          (fun ω ↦ if T ω ≠ ⊤ then ω ((T ω).untopD 0) else none) ⁻¹' U) := by
    ext ω
    simp only [Set.mem_preimage, stopAt_apply, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_compl_iff]
    by_cases hlt : (t : WithTop ℝ≥0) < T ω
    · have hmin : (min (t : WithTop ℝ≥0) (T ω)).untopD 0 = t := by
        rw [min_eq_left hlt.le, WithTop.untopD_coe]
      rw [hmin]
      exact ⟨fun hw ↦ Or.inl ⟨hlt, hw⟩, fun hw ↦ hw.elim And.right (fun h ↦ absurd hlt h.1)⟩
    · have hle : T ω ≤ (t : WithTop ℝ≥0) := not_lt.mp hlt
      have hne : T ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
      have hmin : (min (t : WithTop ℝ≥0) (T ω)).untopD 0 = (T ω).untopD 0 := by
        rw [min_eq_right hle]
      rw [hmin]
      constructor
      · intro hw; exact Or.inr ⟨hlt, by rw [ite_eq_left hne]; exact hw⟩
      · rintro (⟨h, _⟩ | ⟨_, hw⟩)
        · exact absurd h hlt
        · rwa [ite_eq_left hne] at hw
  rw [heq]
  have hmU : MeasurableSet U := by
    have hu : U = ⋃ y ∈ U, {y} := by ext y; simp
    rw [hu]
    exact MeasurableSet.biUnion (Set.to_countable U) fun y _ ↦ hsing y
  have ht_lt : MeasurableSet {ω : CTMCPath S | (t : WithTop ℝ≥0) < T ω} :=
    measurableSet_lt measurable_const hT.measurable'
  exact (ht_lt.inter (hmU.preimage (measurable_eval t))).union
    (ht_lt.compl.inter (hmU.preimage hT_eval))

end KillStopOps

end CTMCPath

/-! ### Killed process on `Aᶜ` (`Q.restrictSet A`) and stopped process (`Q.stopOn A`) -/

namespace QMatrix

section RestrictSet

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)

omit [Countable S] in
private lemma measurableSet_eval_some_ks (t : ℝ≥0) (y : S) :
    MeasurableSet {ω : CTMCPath S | ω t = some y} := by
  have hsing : MeasurableSet ({some y} : Set (Option S)) := by
    simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
      (measurableSet_singleton y)
  exact hsing.preimage (CTMCPath.measurable_eval t)

private def subPathToOptionPath (A : Set S) (ω : CTMCPath ↥Aᶜ) : CTMCPath S where
  toFun t := (ω t).map Subtype.val
  cemetery_absorbing s t hst hs := by
    cases hws : ω s with
    | none => rw [ω.cemetery_absorbing hst hws]; rfl
    | some _ => simp [hws] at hs
  right_const t := by
    obtain ⟨δ, hδ, hconst⟩ := ω.right_const t
    exact ⟨δ, hδ, fun s hts hs ↦ congrArg (Option.map Subtype.val) (hconst s hts hs)⟩

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma subPathToOptionPath_apply (A : Set S) (ω : CTMCPath ↥Aᶜ) (t : ℝ≥0) :
    subPathToOptionPath A ω t = (ω t).map Subtype.val := rfl

omit [Countable S] [MeasurableSingletonClass S] in
private lemma measurable_subPathToOptionPath (A : Set S) :
    Measurable (subPathToOptionPath (S := S) A) := by
  rw [CTMCPath.measurable_iff_eval]
  intro t
  have hm_opt : Measurable (Option.map (Subtype.val : ↥Aᶜ → S)) :=
    Option.measurable_iff.mpr (by
      refine Measurable.comp ?_ measurable_subtype_coe
      exact Option.measurableEmbedding_some.measurable)
  exact hm_opt.comp (CTMCPath.measurable_eval t)

private noncomputable def optionCastSub (A : Set S) (o : Option S) : Option ↥Aᶜ := by
  classical
  exact match o with
  | none => none
  | some x => if hx : x ∈ Aᶜ then some ⟨x, hx⟩ else none

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma optionCastSub_none (A : Set S) : optionCastSub A none = none := by
  unfold optionCastSub; rfl

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma optionCastSub_some_mem (A : Set S) {x : S} (hx : x ∈ Aᶜ) :
    optionCastSub A (some x) = some ⟨x, hx⟩ := by
  classical
  unfold optionCastSub
  exact dite_eq_left hx

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma optionCastSub_some_notMem (A : Set S) {x : S} (hx : x ∉ Aᶜ) :
    optionCastSub A (some x) = none := by
  classical
  unfold optionCastSub
  exact dite_eq_right hx

private lemma measurable_option_fn_sub {β : Type*} [MeasurableSpace β] (f : Option S → β) :
    Measurable f :=
  Option.measurable_iff.mpr (measurable_of_countable _)

private lemma measurableSet_discrete_sub {α : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (U : Set (Option α)) : MeasurableSet U := by
  have hu : U = ⋃ o ∈ U, {o} := by ext o; simp
  rw [hu]
  refine MeasurableSet.biUnion (Set.to_countable U) fun o _ ↦ ?_
  cases o with
  | none => exact Option.measurableSet_none
  | some x =>
      simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
        (measurableSet_singleton x)

private noncomputable def restrictJumpSeqFun (A : Set S) (h : ℕ → ℝ≥0∞ × Option S) :
    ℕ → ℝ≥0∞ × Option ↥Aᶜ
  | 0 => ((h 0).1, optionCastSub A (h 0).2)
  | n + 1 =>
      match (restrictJumpSeqFun A h n).2 with
      | none => (⊤, none)
      | some _ => ((h (n + 1)).1, optionCastSub A (h (n + 1)).2)

private lemma measurable_restrictJumpSeqFun (A : Set S) :
    Measurable (restrictJumpSeqFun (S := S) A) := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  have hm_cast : Measurable (optionCastSub (S := S) A) := measurable_option_fn_sub _
  induction n with
  | zero =>
      exact (measurable_fst.comp (measurable_pi_apply 0)).prodMk
        (hm_cast.comp (measurable_snd.comp (measurable_pi_apply 0)))
  | succ n ih =>
      have hm_none :
          MeasurableSet {h : ℕ → ℝ≥0∞ × Option S | (restrictJumpSeqFun A h n).2 = none} :=
        Option.measurableSet_none.preimage (measurable_snd.comp ih)
      have heq : (fun h ↦ restrictJumpSeqFun A h (n + 1)) =
          fun h ↦ if (restrictJumpSeqFun A h n).2 = none then (⊤, none)
            else ((h (n + 1)).1, optionCastSub A (h (n + 1)).2) := by
        funext h
        cases h2 : (restrictJumpSeqFun A h n).2 <;> simp [restrictJumpSeqFun, h2]
      rw [heq]
      refine Measurable.ite hm_none measurable_const ?_
      exact (measurable_fst.comp (measurable_pi_apply (n + 1))).prodMk
        (hm_cast.comp (measurable_snd.comp (measurable_pi_apply (n + 1))))

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma measurable_option_prod {T α β : Type*}
    [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]
    [MeasurableSpace α] [MeasurableSpace β]
    {g : Option T × α → β} (hg : ∀ y : Option T, Measurable (fun a ↦ g (y, a))) :
    Measurable g := by
  intro U hU
  have heq : g ⁻¹' U = ⋃ y : Option T, ({y} : Set (Option T)) ×ˢ ((fun a ↦ g (y, a)) ⁻¹' U) := by
    ext ⟨y, a⟩; simp
  rw [heq]
  exact MeasurableSet.iUnion fun y ↦ (measurableSet_discrete_sub {y}).prod (hg y hU)

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma jumpSeqLaw_map_rec_eq {S' T : Type*}
    [Countable S'] [MeasurableSpace S'] [MeasurableSingletonClass S']
    [Countable T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (Q₁ : QMatrix S') (Q₂ : QMatrix T) (x₀ : Option S') (y₀ : Option T)
    (step0 : ℝ≥0∞ × Option S' → ℝ≥0∞ × Option T) (hm0 : Measurable step0)
    (hstep0 : step0 (0, x₀) = (0, y₀))
    (step : Option T → ℝ≥0∞ × Option S' → ℝ≥0∞ × Option T)
    (hm_step : Measurable (Function.uncurry step))
    (Φ : (ℕ → ℝ≥0∞ × Option S') → (ℕ → ℝ≥0∞ × Option T))
    (hΦ0 : ∀ h, Φ h 0 = step0 (h 0))
    (hΦsucc : ∀ h n, Φ h (n + 1) = step (Φ h n).2 (h (n + 1)))
    (hker : ∀ n (w : Fin (n + 1) → ℝ≥0∞ × Option S'),
      let wext : ℕ → ℝ≥0∞ × Option S' := fun k ↦ if hk : k < n + 1 then w ⟨k, hk⟩ else (0, none)
      (Q₁.jumpHoldKernel (w (Fin.last n))).map (step (Φ wext n).2) =
        Q₂.jumpHoldKernel (Φ wext n)) :
    (Q₁.jumpSeqLaw x₀).map Φ = Q₂.jumpSeqLaw y₀ := by
  have hmΦ : Measurable Φ := by
    refine measurable_pi_iff.mpr fun n ↦ ?_
    induction n with
    | zero =>
        have h0 : (fun h ↦ Φ h 0) = step0 ∘ fun h ↦ h 0 := funext hΦ0
        rw [h0]
        exact hm0.comp (measurable_pi_apply 0)
    | succ n ih =>
        have hs : (fun h ↦ Φ h (n + 1)) =
            Function.uncurry step ∘ fun h ↦ ((Φ h n).2, h (n + 1)) :=
          funext fun h ↦ hΦsucc h n
        rw [hs]
        exact hm_step.comp ((measurable_snd.comp ih).prodMk (measurable_pi_apply (n + 1)))
  rw [jumpSeqLaw_def Q₂]
  refine Measure.eq_markovChainLaw (Measure.dirac (0, y₀)) Q₂.jumpHoldKernel ?_ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hmΦ]
    have hcomp : ((fun y : ℕ → ℝ≥0∞ × Option T ↦ y 0) ∘ Φ) = step0 ∘ fun h ↦ h 0 :=
      funext hΦ0
    rw [hcomp, ← Measure.map_map hm0 (measurable_pi_apply 0), jumpSeqLaw_def,
      markovChainLaw_map_eval_zero, Measure.map_dirac' hm0, hstep0]
  · intro n
    let μ := (Q₁.jumpSeqLaw x₀).map Φ
    let ΦPref : (Fin (n + 1) → ℝ≥0∞ × Option S') → (Fin (n + 1) → ℝ≥0∞ × Option T) :=
      fun w i ↦ Φ (fun k ↦ if hk : k < n + 1 then w ⟨k, hk⟩ else (0, none)) i.1
    have hΦPref_eq : ∀ (h : ℕ → ℝ≥0∞ × Option S') (m : ℕ), m ≤ n →
        Φ (fun k ↦ if hk : k < n + 1 then h k else (0, none)) m = Φ h m := by
      intro h m hm
      induction m with
      | zero => simp [hΦ0]
      | succ m ihm =>
          simp only [hΦsucc, ihm (Nat.le_of_succ_le hm), Nat.succ_lt_succ hm, ↓reduceDIte]
    have hΦPref_ext : ∀ (h : ℕ → ℝ≥0∞ × Option S') (i : Fin (n + 1)),
        ΦPref (fun j : Fin (n + 1) ↦ h j.1) i = Φ h i.1 := fun h i ↦
      hΦPref_eq h i.1 (Nat.lt_succ_iff.mp i.2)
    have hΦPref_m : Measurable ΦPref := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      have hm_in : Measurable (fun (w : Fin (n + 1) → ℝ≥0∞ × Option S') k ↦
          if hk : k < n + 1 then w ⟨k, hk⟩ else (0, none)) := by
        refine measurable_pi_iff.mpr fun k ↦ ?_
        by_cases hk : k < n + 1
        · simp only [hk, ↓reduceDIte]; exact measurable_pi_apply (⟨k, hk⟩ : Fin (n + 1))
        · simp only [hk, ↓reduceDIte]; exact measurable_const
      exact ((measurable_pi_apply i.1).comp hmΦ).comp hm_in
    have hstep_m : Measurable (fun (y : ℕ → ℝ≥0∞ × Option T) ↦
        (fun i : Fin (n + 1) ↦ y i.1, y (n + 1))) :=
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk (measurable_pi_apply _)
    have hstep_h : Measurable (fun (h : ℕ → ℝ≥0∞ × Option S') ↦
        (fun i : Fin (n + 1) ↦ h i.1, h (n + 1))) :=
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk (measurable_pi_apply _)
    have hpref_y : Measurable (fun (y : ℕ → ℝ≥0∞ × Option T) (i : Fin (n + 1)) ↦ y i.1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hpref_h : Measurable (fun (h : ℕ → ℝ≥0∞ × Option S') (i : Fin (n + 1)) ↦ h i.1) :=
      measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
    have hmap_pref_eq : μ.map (fun y (i : Fin (n + 1)) ↦ y i.1) =
        ((Q₁.jumpSeqLaw x₀).map (fun h (i : Fin (n + 1)) ↦ h i.1)).map ΦPref := by
      dsimp [μ]
      rw [Measure.map_map hpref_y hmΦ,
        show (fun y (i : Fin (n + 1)) ↦ y i.1) ∘ Φ =
          ΦPref ∘ fun h (i : Fin (n + 1)) ↦ h i.1 from funext fun h ↦ funext fun i ↦
            (hΦPref_ext h i).symm,
        ← Measure.map_map hΦPref_m hpref_h]
    refine Measure.ext_prod fun {E F} hE hF ↦ ?_
    let g_next : (Fin (n + 1) → ℝ≥0∞ × Option S') × (ℝ≥0∞ × Option S') →
        (Fin (n + 1) → ℝ≥0∞ × Option T) × (ℝ≥0∞ × Option T) :=
      fun p ↦ (ΦPref p.1, step (ΦPref p.1 (Fin.last n)).2 p.2)
    have hg_next_m : Measurable g_next :=
      (hΦPref_m.comp measurable_fst).prodMk
        (hm_step.comp ((measurable_snd.comp ((measurable_pi_apply (Fin.last n)).comp
          (hΦPref_m.comp measurable_fst))).prodMk measurable_snd))
    have hcomp_step : (fun y : ℕ → ℝ≥0∞ × Option T ↦
        (fun i : Fin (n + 1) ↦ y i.1, y (n + 1))) ∘ Φ =
        g_next ∘ fun h : ℕ → ℝ≥0∞ × Option S' ↦ (fun i : Fin (n + 1) ↦ h i.1, h (n + 1)) := by
      funext h
      refine Prod.ext (funext fun i ↦ (hΦPref_ext h i).symm) ?_
      change Φ h (n + 1) = step (ΦPref (fun i : Fin (n + 1) ↦ h i.1) (Fin.last n)).2 (h (n + 1))
      rw [hΦsucc, hΦPref_ext h (Fin.last n), Fin.val_last]
    have hLHS : (μ.map (fun y ↦ (fun i : Fin (n + 1) ↦ y i.1, y (n + 1)))) (E ×ˢ F) =
        ∫⁻ w in ΦPref ⁻¹' E,
          ((Q₁.jumpHoldKernel (w (Fin.last n))).map (step (ΦPref w (Fin.last n)).2)) F
          ∂((Q₁.jumpSeqLaw x₀).map (fun h (i : Fin (n + 1)) ↦ h i.1)) := by
      dsimp [μ]
      rw [Measure.map_map hstep_m hmΦ, hcomp_step, ← Measure.map_map hg_next_m hstep_h,
        Measure.map_apply hg_next_m (hE.prod hF), jumpSeqLaw_def,
        markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac (0, x₀)) Q₁.jumpHoldKernel n,
        ← jumpSeqLaw_def, Measure.compProd_apply (hg_next_m (hE.prod hF))]
      have hsect : ∀ w : Fin (n + 1) → ℝ≥0∞ × Option S',
          Q₁.jumpHoldKernel.comap (fun w : Fin (n + 1) → ℝ≥0∞ × Option S' ↦ w (Fin.last n))
              (measurable_pi_apply (Fin.last n)) w (Prod.mk w ⁻¹' (g_next ⁻¹' (E ×ˢ F))) =
            Set.indicator (ΦPref ⁻¹' E) (fun w ↦
              ((Q₁.jumpHoldKernel (w (Fin.last n))).map (step (ΦPref w (Fin.last n)).2)) F)
              w := by
        intro w
        rw [Kernel.comap_apply]
        by_cases hw : w ∈ ΦPref ⁻¹' E
        · have hpre : Prod.mk w ⁻¹' (g_next ⁻¹' (E ×ˢ F)) =
              step (ΦPref w (Fin.last n)).2 ⁻¹' F := by
            ext p
            simp only [Set.mem_preimage, Set.mem_prod, g_next]
            exact ⟨fun hmem ↦ hmem.2, fun hmem ↦ ⟨hw, hmem⟩⟩
          have hm_st : Measurable (step (ΦPref w (Fin.last n)).2) :=
            hm_step.comp (measurable_const.prodMk measurable_id)
          rw [Set.indicator_of_mem hw, hpre, ← Measure.map_apply hm_st hF]
        · rw [Set.indicator_of_notMem hw]
          have hemp : Prod.mk w ⁻¹' (g_next ⁻¹' (E ×ˢ F)) = ∅ := by
            ext p
            simp only [Set.mem_preimage, Set.mem_prod, g_next, Set.mem_empty_iff_false, iff_false]
            exact fun hmem ↦ hw hmem.1
          rw [hemp, measure_empty]
      simp_rw [hsect]
      rw [lintegral_indicator (hE.preimage hΦPref_m)]
    have hRHS :
        ((μ.map (fun y (i : Fin (n + 1)) ↦ y i.1)) ⊗ₘ
            Q₂.jumpHoldKernel.comap
              (fun w : Fin (n + 1) → ℝ≥0∞ × Option T ↦ w (Fin.last n))
              (measurable_pi_apply (Fin.last n))) (E ×ˢ F) =
          ∫⁻ w in ΦPref ⁻¹' E, Q₂.jumpHoldKernel (ΦPref w (Fin.last n)) F
            ∂((Q₁.jumpSeqLaw x₀).map (fun h (i : Fin (n + 1)) ↦ h i.1)) := by
      rw [Measure.compProd_apply_prod hE hF, hmap_pref_eq]
      have hm_ker : Measurable (fun v : Fin (n + 1) → ℝ≥0∞ × Option T ↦
          Q₂.jumpHoldKernel (v (Fin.last n)) F) :=
        (Q₂.jumpHoldKernel.measurable_coe hF).comp (measurable_pi_apply (Fin.last n))
      have hcomap_fn : (fun a : Fin (n + 1) → ℝ≥0∞ × Option T ↦
          (Q₂.jumpHoldKernel.comap
            (fun w : Fin (n + 1) → ℝ≥0∞ × Option T ↦ w (Fin.last n))
            (measurable_pi_apply (Fin.last n))) a F) =
          fun v ↦ Q₂.jumpHoldKernel (v (Fin.last n)) F := by
        funext v; rw [Kernel.comap_apply]
      rw [hcomap_fn, setLIntegral_map hE hm_ker hΦPref_m]
    rw [hLHS, hRHS]
    refine setLIntegral_congr_fun (hE.preimage hΦPref_m) fun w _ ↦ ?_
    exact congrArg (fun ν : Measure (ℝ≥0∞ × Option T) ↦ ν F) (hker n w)

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma restrictJumpSeqFun_snd_eq_some {A : Set S} {h : ℕ → ℝ≥0∞ × Option S}
    {k : ℕ} {z : ↥Aᶜ} (hk : (restrictJumpSeqFun A h k).2 = some z) :
    (h k).2 = some z.1 := by
  cases k with
  | zero =>
      simp only [restrictJumpSeqFun] at hk
      cases h0 : (h 0).2 with
      | none => rw [h0, optionCastSub_none] at hk; cases hk
      | some w =>
          by_cases hw : w ∈ Aᶜ
          · rw [h0, optionCastSub_some_mem A hw] at hk
            exact congrArg some (congrArg Subtype.val (Option.some.inj hk))
          · rw [h0, optionCastSub_some_notMem A hw] at hk; cases hk
  | succ m =>
      simp only [restrictJumpSeqFun] at hk
      cases hprev : (restrictJumpSeqFun A h m).2 with
      | none => rw [hprev] at hk; cases hk
      | some _ =>
          rw [hprev] at hk
          cases h1 : (h (m + 1)).2 with
          | none => rw [h1, optionCastSub_none] at hk; cases hk
          | some w =>
              by_cases hw : w ∈ Aᶜ
              · rw [h1, optionCastSub_some_mem A hw] at hk
                exact congrArg some (congrArg Subtype.val (Option.some.inj hk))
              · rw [h1, optionCastSub_some_notMem A hw] at hk; cases hk

private lemma restrictJumpSeqFun_eq_map_prefix (A : Set S) (x : ↥Aᶜ) :
    (Q.jumpSeqLaw (some x.1)).map (restrictJumpSeqFun A) =
      (Q.restrictSet A).jumpSeqLaw (some x) := by
  have hm_cast : Measurable (optionCastSub (S := S) A) := measurable_option_fn_sub _
  let step0 : ℝ≥0∞ × Option S → ℝ≥0∞ × Option ↥Aᶜ := fun p ↦ (p.1, optionCastSub A p.2)
  let step : Option ↥Aᶜ → ℝ≥0∞ × Option S → ℝ≥0∞ × Option ↥Aᶜ := fun y p ↦
    match y with | none => (⊤, none) | some _ => (p.1, optionCastSub A p.2)
  have hm0 : Measurable step0 := measurable_fst.prodMk (hm_cast.comp measurable_snd)
  have hm_step : Measurable (Function.uncurry step) := measurable_option_prod fun y ↦ by
    cases y with
    | none => exact measurable_const
    | some _ => exact hm0
  refine jumpSeqLaw_map_rec_eq Q (Q.restrictSet A) (some x.1) (some x) step0 hm0
    (by simp [step0, optionCastSub_some_mem A x.2]) step hm_step (restrictJumpSeqFun A)
    (fun _ ↦ rfl) (fun h n ↦ rfl) fun n w ↦ ?_
  intro wext
  cases hv : (restrictJumpSeqFun A wext n).2 with
  | none =>
      have hfn : step none = fun _ ↦ (⊤, none) := rfl
      rw [hfn, Measure.map_const, measure_univ, one_smul,
        QMatrix.jumpHoldKernel_apply, hv, holdMeasure_none, jumpStateMeasure_none,
        Measure.dirac_prod_dirac]
  | some z =>
      have hwz : (w (Fin.last n)).2 = some z.1 := by
        have hwext : (wext n).2 = some z.1 := restrictJumpSeqFun_snd_eq_some hv
        dsimp only [wext] at hwext
        rw [dite_eq_left (Nat.lt_succ_self n)] at hwext
        exact hwext
      have hfn : step (some z) = Prod.map id (optionCastSub A) := rfl
      rw [QMatrix.jumpHoldKernel_apply, QMatrix.jumpHoldKernel_apply, hv, hwz, hfn,
        ← Measure.map_prod_map _ _ measurable_id hm_cast, Measure.map_id]
      congr 1
      · rcases eq_or_lt_of_le (Q.totalRate_nonneg z.1) with h0 | hpos
        · rw [Q.holdMeasure_of_totalRate_eq_zero h0.symm,
            (Q.restrictSet A).holdMeasure_of_totalRate_eq_zero
              (by rw [Q.restrictSet_totalRate]; exact h0.symm)]
        · rw [Q.holdMeasure_of_totalRate_pos hpos,
            (Q.restrictSet A).holdMeasure_of_totalRate_pos
              (by rw [Q.restrictSet_totalRate]; exact hpos),
            Q.restrictSet_totalRate]
      · refine Measure.ext_of_singleton fun y' ↦ ?_
        rw [Measure.map_apply hm_cast (measurableSet_discrete_sub {y'})]
        have hsome_eq : ∀ u : ↥Aᶜ, Q.jumpStateMeasure (some z.1) {some u.1} =
            (Q.restrictSet A).jumpStateMeasure (some z) {some u} := by
          intro u
          classical
          rw [Q.jumpStateMeasure_singleton_some z.1 u.1,
            (Q.restrictSet A).jumpStateMeasure_singleton_some z u, Q.restrictSet_totalRate]
          by_cases h0 : Q.totalRate z.1 = 0
          · rw [ite_eq_left h0, ite_eq_left h0]; simp [Subtype.ext_iff]
          · rw [ite_eq_right h0, ite_eq_right h0]
            by_cases huz : u = z
            · subst huz; simp
            · have huz1 : u.1 ≠ z.1 := fun h ↦ huz (Subtype.ext h)
              simp [Set.indicator_of_mem, huz, huz1, restrictSet_apply]
        cases y' with
        | none =>
            have hcompl_none : (optionCastSub A ⁻¹' {none})ᶜ = ⋃ u : ↥Aᶜ, {some u.1} := by
              ext o
              cases o with
              | none => simp [optionCastSub_none]
              | some u =>
                  by_cases hu : u ∈ Aᶜ
                  · simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff,
                      optionCastSub_some_mem A hu, reduceCtorEq, not_false_eq_true,
                      Set.mem_iUnion, Option.some.injEq, true_iff]
                    exact ⟨⟨u, hu⟩, rfl⟩
                  · simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff,
                      optionCastSub_some_notMem A hu, not_true_eq_false, Set.mem_iUnion,
                      Option.some.injEq, false_iff, not_exists]
                    exact fun v hv ↦ hu (hv ▸ v.2)
            have hsing : ∀ u : ↥Aᶜ, MeasurableSet ({some u.1} : Set (Option S)) := fun u ↦ by
              simpa using Option.measurableEmbedding_some.measurableSet_image.mpr
                (measurableSet_singleton u.1)
            have hdisj : Pairwise (Function.onFun Disjoint
                fun u : ↥Aᶜ ↦ ({some u.1} : Set (Option S))) := fun u₁ u₂ hne ↦
              Set.disjoint_singleton.mpr (fun h ↦ hne (Subtype.ext (Option.some.inj h)))
            have hcompl_val : (Q.jumpStateMeasure (some z.1)) (optionCastSub A ⁻¹' {none}) =
                1 - ∑' u : ↥Aᶜ, Q.jumpStateMeasure (some z.1) {some u.1} := by
              have hsum := measure_compl
                (hm_cast (measurableSet_discrete_sub {none})).compl
                (measure_ne_top (Q.jumpStateMeasure (some z.1)) _)
              rw [compl_compl, measure_univ, hcompl_none, measure_iUnion hdisj hsing] at hsum
              exact hsum
            have hsub_val : (Q.restrictSet A).jumpStateMeasure (some z) {none} =
                1 - ∑' u : ↥Aᶜ, (Q.restrictSet A).jumpStateMeasure (some z) {some u} := by
              have hcompl' : ({none} : Set (Option ↥Aᶜ))ᶜ = ⋃ u : ↥Aᶜ, {some u} := by
                ext o; cases o <;> simp
              have hsing' : ∀ u : ↥Aᶜ, MeasurableSet ({some u} : Set (Option ↥Aᶜ)) := fun u ↦
                measurableSet_discrete_sub {some u}
              have hdisj' : Pairwise (Function.onFun Disjoint
                  fun u : ↥Aᶜ ↦ ({some u} : Set (Option ↥Aᶜ))) := fun u₁ u₂ hne ↦
                Set.disjoint_singleton.mpr (fun h ↦ hne (Option.some.inj h))
              have hsum := measure_compl Option.measurableSet_none.compl
                (measure_ne_top ((Q.restrictSet A).jumpStateMeasure (some z)) _)
              rw [compl_compl, measure_univ, hcompl', measure_iUnion hdisj' hsing'] at hsum
              exact hsum
            rw [hcompl_val, hsub_val]
            exact congrArg (1 - ·) (tsum_congr hsome_eq)
        | some u =>
            have hpre_some : optionCastSub A ⁻¹' {some u} = {some u.1} := by
              ext o
              cases o with
              | none => simp [optionCastSub_none]
              | some w =>
                  by_cases hw : w ∈ Aᶜ
                  · simp [optionCastSub_some_mem A hw, Subtype.ext_iff]
                  · have hne : w ≠ u.1 := fun h ↦ hw (h ▸ u.2)
                    simp [optionCastSub_some_notMem A hw, hne]
            rw [hpre_some, hsome_eq u]

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma restrictJumpSeqFun_jumpTime_eq (A : Set S) {h : ℕ → ℝ≥0∞ × Option S}
    {n : ℕ} (hr_none : ∀ k ≤ n, (restrictJumpSeqFun A h k).2 ≠ none)
    {j : ℕ} (hj : j ≤ n + 1) :
    jumpSeqJumpTime (restrictJumpSeqFun A h) j = jumpSeqJumpTime h j := by
  have hr_fst : ∀ i ≤ n + 1, (restrictJumpSeqFun A h i).1 = (h i).1 := fun i hi ↦ by
    cases i with
    | zero => rfl
    | succ k =>
        simp only [restrictJumpSeqFun]
        cases hprev : (restrictJumpSeqFun A h k).2 with
        | none => exact absurd hprev (hr_none k (Nat.le_of_succ_le_succ hi))
        | some _ => rfl
  induction j with
  | zero => simp
  | succ k ih =>
      rw [jumpSeqJumpTime_succ, jumpSeqJumpTime_succ, ih (Nat.le_of_succ_le hj),
        hr_fst (k + 1) hj]

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma jumpSeqToPath_eval_jumpTime {h : ℕ → ℝ≥0∞ × Option S}
    (hpos : ∀ n : ℕ, 0 < (h (n + 1)).1) {t : ℝ≥0} {k n : ℕ} (hk : k ≤ n)
    (hJn : jumpSeqJumpTime h n ≤ (t : ℝ≥0∞)) (hnone : ∀ j ≤ n, (h j).2 ≠ none) :
    let u := (jumpSeqJumpTime h k).toNNReal
    u ≤ t ∧ (u : ℝ≥0∞) = jumpSeqJumpTime h k ∧
      (u : ℝ≥0∞) < jumpSeqJumpTime h (k + 1) ∧ jumpSeqToPath h u = (h k).2 := by
  have hJk_le : jumpSeqJumpTime h k ≤ (t : ℝ≥0∞) := (jumpSeqJumpTime_mono h hk).trans hJn
  have hJk_ne : jumpSeqJumpTime h k ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hJk_le
  set u := (jumpSeqJumpTime h k).toNNReal
  have hu_coe : (u : ℝ≥0∞) = jumpSeqJumpTime h k := ENNReal.coe_toNNReal hJk_ne
  have hu_lt : (u : ℝ≥0∞) < jumpSeqJumpTime h (k + 1) := by
    rw [hu_coe, jumpSeqJumpTime_succ]
    exact ENNReal.lt_add_right hJk_ne (hpos k).ne'
  exact ⟨ENNReal.coe_le_coe.mp (hu_coe.symm ▸ hJk_le), hu_coe, hu_lt,
    jumpSeqToPath_eq_of_lt (le_of_eq hu_coe.symm) hu_lt fun j hj ↦ hnone j (hj.trans hk)⟩

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma jumpSeqToPath_restrictJumpSeqFun_eq (A : Set S)
    {h : ℕ → ℝ≥0∞ × Option S} (hpos : ∀ n : ℕ, 0 < (h (n + 1)).1) :
    subPathToOptionPath A (jumpSeqToPath (restrictJumpSeqFun A h)) =
      (jumpSeqToPath h).killAt ((jumpSeqToPath h).firstHitTime A) := by
  let r := restrictJumpSeqFun A h
  let ω := jumpSeqToPath h
  have hiff : ∀ (t : ℝ≥0) (y : S),
      subPathToOptionPath A (jumpSeqToPath r) t = some y ↔
        ω.killAt (ω.firstHitTime A) t = some y := by
    intro t y
    have hlhs : subPathToOptionPath A (jumpSeqToPath r) t = some y ↔
        ∃ hy : y ∈ Aᶜ, jumpSeqToPath r t = some ⟨y, hy⟩ := by
      rw [subPathToOptionPath_apply]
      constructor
      · intro hmap
        cases hw : jumpSeqToPath r t with
        | none => simp [hw] at hmap
        | some u =>
            rw [hw, Option.map_some] at hmap
            obtain rfl := Option.some.inj hmap
            exact ⟨u.2, rfl⟩
      · rintro ⟨hy, hr⟩; rw [hr]; rfl
    have hrhs : ω.killAt (ω.firstHitTime A) t = some y ↔
        (t : WithTop ℝ≥0) < ω.firstHitTime A ∧ ω t = some y := by
      classical
      rw [CTMCPath.killAt_apply]
      by_cases hlt : (t : WithTop ℝ≥0) < ω.firstHitTime A
      · rw [ite_eq_left hlt]; exact ⟨fun h ↦ ⟨hlt, h⟩, And.right⟩
      · rw [ite_eq_right hlt]; exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h.1 hlt⟩
    rw [hlhs, hrhs]
    constructor
    · rintro ⟨hy, hr⟩
      obtain ⟨n, hJn, hlt_n, hr_none, hrn⟩ := jumpSeqToPath_eq_some_iff.mp hr
      have h_none : ∀ k ≤ n, (h k).2 ≠ none := fun k hk ↦ by
        cases hrk : (r k).2 with
        | none => exact absurd hrk (hr_none k hk)
        | some u => simp [restrictJumpSeqFun_snd_eq_some hrk]
      have hhn : (h n).2 = some y :=
        restrictJumpSeqFun_snd_eq_some hrn
      have hωt : ω t = some y :=
        jumpSeqToPath_eq_some_iff.mpr
          ⟨n, restrictJumpSeqFun_jumpTime_eq A hr_none (Nat.le_succ n) ▸ hJn,
            restrictJumpSeqFun_jumpTime_eq A hr_none le_rfl ▸ hlt_n, h_none, hhn⟩
      have ht_lt : (t : WithTop ℝ≥0) < ω.firstHitTime A := by
        by_contra hnot
        rw [not_lt, CTMCPath.firstHitTime_le_iff_exists] at hnot
        obtain ⟨s, hst, z, hzA, hωs⟩ := hnot
        obtain ⟨m, hJm, _, _, hhm⟩ := jumpSeqToPath_eq_some_iff.mp hωs
        have hm_lt : jumpSeqJumpTime h m < jumpSeqJumpTime h (n + 1) :=
          hJm.trans_lt ((ENNReal.coe_le_coe.mpr hst).trans_lt
            (restrictJumpSeqFun_jumpTime_eq A hr_none le_rfl ▸ hlt_n))
        have hmn : m ≤ n := by
          by_contra hm_gt
          push Not at hm_gt
          exact absurd ((jumpSeqJumpTime_mono h hm_gt).trans_lt hm_lt) (lt_irrefl _)
        cases hrm : (r m).2 with
        | none => exact absurd hrm (hr_none m hmn)
        | some u =>
            have hzu : z = u.1 :=
              Option.some.inj (hhm.symm.trans (restrictJumpSeqFun_snd_eq_some hrm))
            exact u.2 (hzu ▸ hzA)
      exact ⟨ht_lt, hωt⟩
    · rintro ⟨ht_lt, hωt⟩
      obtain ⟨n, hJn, hlt_n, h_none, hhn⟩ := jumpSeqToPath_eq_some_iff.mp hωt
      have hmem_Ac : ∀ k ≤ n, ∃ u : ↥Aᶜ, (h k).2 = some u.1 := fun k hk ↦ by
        cases hhk : (h k).2 with
        | none => exact absurd hhk (h_none k hk)
        | some w =>
            obtain ⟨hu_le, _, _, hωu⟩ := jumpSeqToPath_eval_jumpTime hpos hk hJn h_none
            rw [hhk] at hωu
            have hwAc : w ∈ Aᶜ := fun hwA ↦
              absurd ((CTMCPath.firstHitTime_le_of_mem hwA hωu).trans
                (WithTop.coe_le_coe.mpr hu_le)) (not_le.mpr ht_lt)
            exact ⟨⟨w, hwAc⟩, rfl⟩
      have hr_none : ∀ k ≤ n, (r k).2 ≠ none := fun k hk ↦ by
        induction k with
        | zero =>
            obtain ⟨u, hu⟩ := hmem_Ac 0 hk
            simp [r, restrictJumpSeqFun, hu, optionCastSub_some_mem A u.2]
        | succ k ih =>
            have ih' := ih (Nat.le_of_succ_le hk)
            obtain ⟨u, hu⟩ := hmem_Ac (k + 1) hk
            simp only [r, restrictJumpSeqFun]
            cases hprev : (restrictJumpSeqFun A h k).2 with
            | none => exact absurd hprev ih'
            | some _ => simp [hu, optionCastSub_some_mem A u.2]
      obtain ⟨u, hu⟩ := hmem_Ac n le_rfl
      have hy : y ∈ Aᶜ := (Option.some.inj (hu.symm.trans hhn)) ▸ u.2
      have hrn : (r n).2 = some ⟨y, hy⟩ := by
        cases hrn_eq : (r n).2 with
        | none => exact absurd hrn_eq (hr_none n le_rfl)
        | some v =>
            have hvy : v = ⟨y, hy⟩ := Subtype.ext
              (Option.some.inj ((restrictJumpSeqFun_snd_eq_some hrn_eq).symm.trans hhn))
            rw [hvy]
      refine ⟨hy, jumpSeqToPath_eq_some_iff.mpr ?_⟩
      exact ⟨n, (restrictJumpSeqFun_jumpTime_eq A hr_none (Nat.le_succ n)).symm ▸ hJn,
        (restrictJumpSeqFun_jumpTime_eq A hr_none le_rfl).symm ▸ hlt_n, hr_none, hrn⟩
  refine CTMCPath.ext fun t ↦ ?_
  cases h1 : subPathToOptionPath A (jumpSeqToPath r) t with
  | none =>
      cases h2 : ω.killAt (ω.firstHitTime A) t with
      | none => rfl
      | some y => exact absurd ((hiff t y).mpr h2) (by rw [h1]; simp)
  | some y => exact ((hiff t y).mp h1).symm

private lemma restrictSet_ctmcLaw_map_eq (A : Set S) (x : ↥Aᶜ) :
    ((Q.restrictSet A).ctmcLaw (some x)).map (subPathToOptionPath A) =
      (Q.ctmcLaw (some x.1)).map (fun ω ↦ ω.killAt (ω.firstHitTime A)) := by
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hm_kill : Measurable (fun ω : CTMCPath S ↦ ω.killAt (ω.firstHitTime A)) :=
    CTMCPath.measurable_killAt (CTMCPath.isStoppingTime_firstHitTime hA)
  have hm_comp : Measurable (subPathToOptionPath A ∘ jumpSeqToPath (S := ↥Aᶜ)) :=
    (measurable_subPathToOptionPath A).comp (measurable_jumpSeqToPath (S := ↥Aᶜ))
  rw [QMatrix.ctmcLaw_def, QMatrix.ctmcLaw_def,
    ← Q.restrictJumpSeqFun_eq_map_prefix A x,
    Measure.map_map (measurable_subPathToOptionPath A) (measurable_jumpSeqToPath (S := ↥Aᶜ)),
    Measure.map_map hm_comp (measurable_restrictJumpSeqFun A),
    Measure.map_map hm_kill (measurable_jumpSeqToPath (S := S))]
  refine Measure.map_congr ?_
  filter_upwards [Q.ctmcLaw_jumpSeq_ae_hold_pos (some x.1)] with h hpos
  exact jumpSeqToPath_restrictJumpSeqFun_eq A hpos

/-- Transition probability formula for the killed `Q`-matrix `Q.restrictSet A` in `ℝ≥0∞`:
`(Q.restrictSet A).transProbENN t x y = Q.ctmcLaw (some x.1) {ω | ω t = some y.1 ∧ t < T_A}`. -/
theorem restrictSet_transProbENN_eq (A : Set S) (t : ℝ≥0) (x y : ↥Aᶜ) :
    (Q.restrictSet A).transProbENN t x y =
      Q.ctmcLaw (some x.1)
        {ω : CTMCPath S | ω t = some y.1 ∧ (t : WithTop ℝ≥0) < ω.firstHitTime A} := by
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hm_kill : Measurable (fun ω : CTMCPath S ↦ ω.killAt (ω.firstHitTime A)) :=
    CTMCPath.measurable_killAt (CTMCPath.isStoppingTime_firstHitTime hA)
  have hm_eval : MeasurableSet {ω : CTMCPath S | ω t = some y.1} :=
    measurableSet_eval_some_ks t y.1
  have hpre1 : {ω : CTMCPath ↥Aᶜ | ω t = some y} =
      subPathToOptionPath A ⁻¹' {ω : CTMCPath S | ω t = some y.1} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, subPathToOptionPath_apply]
    cases ω t <;> simp [Subtype.ext_iff]
  have hpre2 : (fun ω : CTMCPath S ↦ ω.killAt (ω.firstHitTime A)) ⁻¹'
      {ω : CTMCPath S | ω t = some y.1} =
      {ω : CTMCPath S | ω t = some y.1 ∧ (t : WithTop ℝ≥0) < ω.firstHitTime A} := by
    ext ω
    classical
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, CTMCPath.killAt_apply]
    by_cases hlt : (t : WithTop ℝ≥0) < ω.firstHitTime A
    · rw [ite_eq_left hlt]
      exact ⟨fun h ↦ ⟨h, hlt⟩, And.left⟩
    · rw [ite_eq_right hlt]
      exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h.2 hlt⟩
  rw [QMatrix.transProbENN_def, hpre1,
    ← Measure.map_apply (measurable_subPathToOptionPath A) hm_eval,
    Q.restrictSet_ctmcLaw_map_eq A x, Measure.map_apply hm_kill hm_eval, hpre2]

/-- Real-valued transition probability formula for `Q.restrictSet A`. -/
theorem restrictSet_transProb_eq (A : Set S) (t : ℝ≥0) (x y : ↥Aᶜ) :
    (Q.restrictSet A).transProb t x y =
      (Q.ctmcLaw (some x.1)
        {ω : CTMCPath S | ω t = some y.1 ∧ (t : WithTop ℝ≥0) < ω.firstHitTime A}).toReal := by
  rw [QMatrix.transProb_def, Q.restrictSet_transProbENN_eq]

/-- Resolvent formula for the killed `Q`-matrix `Q.restrictSet A` in `ℝ≥0∞`:
`(Q.restrictSet A).resolventENN x y = ∫⁻ t in (0, ∞), P_x(ω t = y, t < T_A)`. -/
theorem restrictSet_resolventENN_eq (A : Set S) (x y : ↥Aᶜ) :
    (Q.restrictSet A).resolventENN x y =
      ∫⁻ t in Set.Ioi (0 : ℝ),
        Q.ctmcLaw (some x.1)
          {ω : CTMCPath S |
            ω t.toNNReal = some y.1 ∧ (t.toNNReal : WithTop ℝ≥0) < ω.firstHitTime A} := by
  rw [QMatrix.resolventENN_def]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  exact Q.restrictSet_transProbENN_eq A t.toNNReal x y

/-- Hitting-before-lifetime probability under `Q.restrictSet A` for a set `B : Set S`:
`(Q.restrictSet A).ctmcLaw (some x) {ω | ω.firstHitTime (Subtype.val ⁻¹' B) < ω.lifetime} =
  Q.ctmcLaw (some x.1) {ω | ω.firstHitTime B < min ω.lifetime (ω.firstHitTime A)}`. -/
theorem restrictSet_firstHitTime_eq (A B : Set S) (x : ↥Aᶜ) :
    (Q.restrictSet A).ctmcLaw (some x)
        {ω : CTMCPath ↥Aᶜ | ω.firstHitTime (Subtype.val ⁻¹' B) < ω.lifetime} =
      Q.ctmcLaw (some x.1)
        {ω : CTMCPath S | ω.firstHitTime B < min ω.lifetime (ω.firstHitTime A)} := by
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  have hm_kill : Measurable (fun ω : CTMCPath S ↦ ω.killAt (ω.firstHitTime A)) :=
    CTMCPath.measurable_killAt (CTMCPath.isStoppingTime_firstHitTime hA)
  let E : Set (CTMCPath S) := {ω : CTMCPath S | ω.firstHitTime B < ω.lifetime}
  have hmE : MeasurableSet E :=
    measurableSet_lt (CTMCPath.measurable_firstHitTime hB) CTMCPath.measurable_lifetime
  have hpre1 : {ω : CTMCPath ↥Aᶜ | ω.firstHitTime (Subtype.val ⁻¹' B) < ω.lifetime} =
      subPathToOptionPath A ⁻¹' E := by
    ext ω
    have hlife : (subPathToOptionPath A ω).lifetime = ω.lifetime := by
      simp only [CTMCPath.lifetime_def]
      refine iInf_congr fun t ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
      cases hwt : ω t <;> simp [subPathToOptionPath_apply, hwt]
    have hhit : (subPathToOptionPath A ω).firstHitTime B =
        ω.firstHitTime (Subtype.val ⁻¹' B) := by
      simp only [CTMCPath.firstHitTime_def]
      refine iInf_congr fun t ↦ iInf_congr_Prop ?_ fun _ ↦ rfl
      cases hwt : ω t with
      | none => simp [subPathToOptionPath_apply, hwt]
      | some u =>
          simp only [subPathToOptionPath_apply, hwt, Option.map_some, Option.some.injEq,
            exists_eq_right', Set.mem_preimage]
    simp only [E, Set.mem_preimage, Set.mem_ofPred_eq, hlife, hhit]
  have hpre2 : (fun ω : CTMCPath S ↦ ω.killAt (ω.firstHitTime A)) ⁻¹' E =
      {ω : CTMCPath S | ω.firstHitTime B < min ω.lifetime (ω.firstHitTime A)} := by
    ext ω
    exact CTMCPath.firstHitTime_killAt_lt_lifetime_iff ω (ω.firstHitTime A) B
  rw [hpre1, ← Measure.map_apply (measurable_subPathToOptionPath A) hmE,
    Q.restrictSet_ctmcLaw_map_eq A x, Measure.map_apply hm_kill hmE, hpre2]

/-- Hitting-before-lifetime probability under `Q.restrictSet A` for a subset `B : Set ↥Aᶜ`. -/
theorem restrictSet_firstHitTime_sub_eq (A : Set S) (B : Set ↥Aᶜ) (x : ↥Aᶜ) :
    (Q.restrictSet A).ctmcLaw (some x) {ω : CTMCPath ↥Aᶜ | ω.firstHitTime B < ω.lifetime} =
      Q.ctmcLaw (some x.1)
        {ω : CTMCPath S |
          ω.firstHitTime (Subtype.val '' B) < min ω.lifetime (ω.firstHitTime A)} := by
  have hpre : (Subtype.val ⁻¹' (Subtype.val '' B) : Set ↥Aᶜ) = B :=
    Set.preimage_image_eq B Subtype.val_injective
  simpa only [hpre] using Q.restrictSet_firstHitTime_eq A (Subtype.val '' B) x

/-- **Switching / duality identity for restricted resolvents** in `ℝ≥0∞`:
for a strictly positive `Q`-subinvariant weight `π : S → (0, ∞)` and `A : Set S`,
`ENNReal.ofReal (π x.1) * (Q.restrictSet A).resolventENN x y =
  ENNReal.ofReal (π y.1) * ((Q.dual π hπ_pos hπ_sum hπ_exc).restrictSet A).resolventENN y x`. -/
theorem dual_restrictSet_resolventENN_eq (π : S → ℝ) (hπ_pos : ∀ x, 0 < π x)
    (hπ_sum : ∀ y, Summable (fun x ↦ π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x))
    (hπ_exc : ∀ y, (∑' x, π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x) ≤ -(π y * Q y y))
    (A : Set S) (x y : ↥Aᶜ) :
    ENNReal.ofReal (π x.1) * (Q.restrictSet A).resolventENN x y =
      ENNReal.ofReal (π y.1) *
        ((Q.dual π hπ_pos hπ_sum hπ_exc).restrictSet A).resolventENN y x := by
  let QA := Q.restrictSet A
  let πA : ↥Aᶜ → ℝ := fun u ↦ π u.1
  have hπA_pos : ∀ u : ↥Aᶜ, 0 < πA u := fun u ↦ hπ_pos u.1
  have hπA_sum : ∀ v : ↥Aᶜ,
      Summable (fun u : ↥Aᶜ ↦ πA u * Set.indicator {v}ᶜ (fun w ↦ QA w v) u) := by
    intro v
    have hcomp : Summable (fun u : ↥Aᶜ ↦ π u.1 * Set.indicator {v.1}ᶜ (fun z ↦ Q z v.1) u.1) :=
      (hπ_sum v.1).comp_injective Subtype.val_injective
    refine hcomp.congr fun u ↦ ?_
    by_cases huv : u = v
    · subst huv; simp
    · have huv1 : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
      simp [πA, QA, Set.indicator_of_mem, huv, huv1]
  have hπA_exc : ∀ v : ↥Aᶜ,
      (∑' u : ↥Aᶜ, πA u * Set.indicator {v}ᶜ (fun w ↦ QA w v) u) ≤ -(πA v * QA v v) := by
    intro v
    have hEq : (fun u : ↥Aᶜ ↦ πA u * Set.indicator {v}ᶜ (fun w ↦ QA w v) u) =
        fun u : ↥Aᶜ ↦ π u.1 * Set.indicator {v.1}ᶜ (fun z ↦ Q z v.1) u.1 := by
      ext u
      by_cases huv : u = v
      · subst huv; simp
      · have huv1 : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
        simp [πA, QA, Set.indicator_of_mem, huv, huv1]
    rw [hEq]
    have hnn : ∀ z : S, 0 ≤ π z * Set.indicator {v.1}ᶜ (fun w ↦ Q w v.1) z := by
      intro z
      by_cases hzv : z = v.1
      · subst hzv; simp
      · simp only [Set.indicator_of_mem, Set.mem_compl_iff, Set.mem_singleton_iff, hzv,
          not_false_eq_true]
        exact mul_nonneg (hπ_pos z).le (Q.nonneg_offDiag z v.1 hzv)
    calc ∑' u : ↥Aᶜ, π u.1 * Set.indicator {v.1}ᶜ (fun z ↦ Q z v.1) u.1
        ≤ ∑' z : S, π z * Set.indicator {v.1}ᶜ (fun w ↦ Q w v.1) z :=
          Summable.tsum_subtype_le _ Aᶜ hnn (hπ_sum v.1)
      _ ≤ -(π v.1 * Q v.1 v.1) := hπ_exc v.1
      _ = -(πA v * QA v v) := by simp [πA, QA]
  let QhatA := QA.dual πA hπA_pos hπA_sum hπA_exc
  have hQhatA_eq : QhatA = (Q.dual π hπ_pos hπ_sum hπ_exc).restrictSet A := by
    ext u v
    dsimp [QhatA, QA, πA]
    rw [dual_apply, Q.dual_restrictSet_rate]
  have hπA_sum₂ : ∀ u : ↥Aᶜ,
      Summable (fun v : ↥Aᶜ ↦ πA v * Set.indicator {u}ᶜ (fun w ↦ QhatA w u) v) := by
    intro u
    refine ((QA.summable_offDiag u).mul_left (πA u)).congr fun v ↦ ?_
    by_cases hvu : v = u
    · subst hvu; simp
    · simp only [QhatA, dual_apply, Set.indicator_of_mem, Set.mem_compl_iff,
        Set.mem_singleton_iff, hvu, not_false_eq_true]
      rw [mul_div_cancel₀ _ (hπA_pos v).ne']
  have hπA_exc₂ : ∀ u : ↥Aᶜ,
      (∑' v : ↥Aᶜ, πA v * Set.indicator {u}ᶜ (fun w ↦ QhatA w u) v) ≤ -(πA u * QhatA u u) := by
    intro u
    have hEq : (fun v : ↥Aᶜ ↦ πA v * Set.indicator {u}ᶜ (fun w ↦ QhatA w u) v) =
        fun v : ↥Aᶜ ↦ πA u * Set.indicator {u}ᶜ (QA u) v := by
      ext v
      by_cases hvu : v = u
      · subst hvu; simp
      · simp only [QhatA, dual_apply, Set.indicator_of_mem, Set.mem_compl_iff,
          Set.mem_singleton_iff, hvu, not_false_eq_true]
        rw [mul_div_cancel₀ _ (hπA_pos v).ne']
    rw [hEq, tsum_mul_left]
    calc πA u * ∑' v : ↥Aᶜ, Set.indicator {u}ᶜ (QA u) v
        ≤ πA u * (-QA u u) := mul_le_mul_of_nonneg_left (QA.subconservative u) (hπA_pos u).le
      _ = -(πA u * QhatA u u) := by
          simp only [QhatA, dual_apply]
          rw [mul_div_cancel_left₀ _ (hπA_pos u).ne', mul_neg]
  have hdual := QA.resolventENN_dual πA hπA_pos hπA_sum hπA_exc hπA_sum₂ hπA_exc₂ x y
  change ENNReal.ofReal (πA x) * QA.resolventENN x y =
    ENNReal.ofReal (πA y) * QhatA.resolventENN y x at hdual
  rwa [hQhatA_eq] at hdual

/-- Real-valued switching / duality identity for restricted resolvents:
`π x.1 * (Q.restrictSet A).resolvent x y =
  π y.1 * ((Q.dual π hπ_pos hπ_sum hπ_exc).restrictSet A).resolvent y x`. -/
theorem dual_restrictSet_resolvent_eq (π : S → ℝ) (hπ_pos : ∀ x, 0 < π x)
    (hπ_sum : ∀ y, Summable (fun x ↦ π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x))
    (hπ_exc : ∀ y, (∑' x, π x * Set.indicator {y}ᶜ (fun z ↦ Q z y) x) ≤ -(π y * Q y y))
    (A : Set S) (x y : ↥Aᶜ) :
    π x.1 * (Q.restrictSet A).resolvent x y =
      π y.1 * ((Q.dual π hπ_pos hπ_sum hπ_exc).restrictSet A).resolvent y x := by
  have henn := Q.dual_restrictSet_resolventENN_eq π hπ_pos hπ_sum hπ_exc A x y
  have htoReal := congrArg ENNReal.toReal henn
  simpa only [QMatrix.resolvent_def, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (hπ_pos x.1).le, ENNReal.toReal_ofReal (hπ_pos y.1).le] using htoReal

end RestrictSet

section StopOn

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
variable (Q : QMatrix S)

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private noncomputable def stopStep (A : Set S) (y : Option S) (p : ℝ≥0∞ × Option S) :
    ℝ≥0∞ × Option S :=
  match y with
  | none => (⊤, none)
  | some z => @ite _ (z ∈ A) (Classical.propDecidable _) (⊤, some z) p

private lemma measurable_stopStep (A : Set S) :
    Measurable (Function.uncurry (stopStep (S := S) A)) :=
  measurable_option_prod fun y ↦ by
    cases y with
    | none => exact measurable_const
    | some z =>
        dsimp only [Function.uncurry, stopStep]
        by_cases hz : z ∈ A
        · simp only [ite_eq_left hz]; exact measurable_const
        · simp only [ite_eq_right hz]; exact measurable_id

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private noncomputable def stopJumpSeqFun (A : Set S) (h : ℕ → ℝ≥0∞ × Option S) :
    ℕ → ℝ≥0∞ × Option S
  | 0 => h 0
  | n + 1 => stopStep A (stopJumpSeqFun A h n).2 (h (n + 1))

private lemma measurable_stopJumpSeqFun (A : Set S) :
    Measurable (stopJumpSeqFun (S := S) A) := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  induction n with
  | zero => exact measurable_pi_apply 0
  | succ n ih =>
      exact (measurable_stopStep A).comp
        ((measurable_snd.comp ih).prodMk (measurable_pi_apply (n + 1)))

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma stopJumpSeqFun_succ_some {A : Set S} {h : ℕ → ℝ≥0∞ × Option S} {n : ℕ} {z : S}
    (hn : (stopJumpSeqFun A h n).2 = some z) :
    stopJumpSeqFun A h (n + 1) =
      @ite _ (z ∈ A) (Classical.propDecidable _) (⊤, some z) (h (n + 1)) := by
  rw [stopJumpSeqFun, hn, stopStep]

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma stopJumpSeqFun_snd_eq_some_of_notMem {A : Set S} {h : ℕ → ℝ≥0∞ × Option S}
    {n : ℕ} {z : S} (hz : z ∉ A) (hn : (stopJumpSeqFun A h n).2 = some z) :
    (h n).2 = some z := by
  cases n with
  | zero => exact hn
  | succ m =>
      cases hm : (stopJumpSeqFun A h m).2 with
      | none => rw [stopJumpSeqFun, hm, stopStep] at hn; cases hn
      | some u =>
          rw [stopJumpSeqFun_succ_some hm] at hn
          by_cases hu : u ∈ A
          · rw [ite_eq_left hu] at hn
            exact absurd (Option.some.inj hn ▸ hu) hz
          · rwa [ite_eq_right hu] at hn

private lemma stopJumpSeqFun_eq_map_prefix (A : Set S) (x : S) :
    (Q.jumpSeqLaw (some x)).map (stopJumpSeqFun A) = (Q.stopOn A).jumpSeqLaw (some x) := by
  refine jumpSeqLaw_map_rec_eq Q (Q.stopOn A) (some x) (some x) id measurable_id rfl
    (stopStep A) (measurable_stopStep A) (stopJumpSeqFun A) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    fun n w ↦ ?_
  intro wext
  cases hv : (stopJumpSeqFun A wext n).2 with
  | none =>
      have hfn : stopStep A none = fun _ ↦ (⊤, none) := rfl
      rw [hfn, Measure.map_const, measure_univ, one_smul,
        QMatrix.jumpHoldKernel_apply, hv, holdMeasure_none, jumpStateMeasure_none,
        Measure.dirac_prod_dirac]
  | some z =>
      by_cases hz : z ∈ A
      · have hfn : stopStep A (some z) = fun _ ↦ (⊤, some z) :=
          funext fun _ ↦ ite_eq_left hz
        rw [hfn, Measure.map_const, measure_univ, one_smul, QMatrix.jumpHoldKernel_apply, hv,
          (Q.stopOn A).holdMeasure_of_totalRate_eq_zero (Q.stopOn_totalRate_of_mem hz),
          (Q.stopOn A).jumpStateMeasure_of_totalRate_eq_zero (Q.stopOn_totalRate_of_mem hz),
          Measure.dirac_prod_dirac]
      · have hfn : stopStep A (some z) = id := funext fun _ ↦ ite_eq_right hz
        have hwz : (w (Fin.last n)).2 = some z := by
          have hwext : (wext n).2 = some z := stopJumpSeqFun_snd_eq_some_of_notMem hz hv
          dsimp only [wext] at hwext
          rw [dite_eq_left (Nat.lt_succ_self n)] at hwext
          exact hwext
        rw [hfn, Measure.map_id, QMatrix.jumpHoldKernel_apply, QMatrix.jumpHoldKernel_apply,
          hv, hwz]
        congr 1
        · rcases eq_or_lt_of_le (Q.totalRate_nonneg z) with h0 | hpos
          · rw [Q.holdMeasure_of_totalRate_eq_zero h0.symm,
              (Q.stopOn A).holdMeasure_of_totalRate_eq_zero
                (by rw [Q.stopOn_totalRate_of_notMem hz]; exact h0.symm)]
          · rw [Q.holdMeasure_of_totalRate_pos hpos,
              (Q.stopOn A).holdMeasure_of_totalRate_pos
                (by rw [Q.stopOn_totalRate_of_notMem hz]; exact hpos),
              Q.stopOn_totalRate_of_notMem hz]
        · refine Measure.ext_of_singleton fun y' ↦ ?_
          have hrow : (Q.stopOn A : S → S → ℝ) z = Q z :=
            funext (Q.stopOn_apply_of_notMem hz)
          cases y' with
          | none =>
              rw [Q.jumpStateMeasure_singleton_none, (Q.stopOn A).jumpStateMeasure_singleton_none,
                Q.stopOn_totalRate_of_notMem hz]
              simp only [QMatrix.cemeteryRate_apply, Q.stopOn_totalRate_of_notMem hz, hrow]
          | some u =>
              classical
              rw [Q.jumpStateMeasure_singleton_some, (Q.stopOn A).jumpStateMeasure_singleton_some,
                Q.stopOn_totalRate_of_notMem hz]
              simp [hrow]

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private lemma jumpSeqToPath_stopJumpSeqFun_eq (A : Set S)
    {h : ℕ → ℝ≥0∞ × Option S} (hpos : ∀ n : ℕ, 0 < (h (n + 1)).1) :
    jumpSeqToPath (stopJumpSeqFun A h) =
      (jumpSeqToPath h).stopAt ((jumpSeqToPath h).firstHitTime A) := by
  let s := stopJumpSeqFun A h
  let ω := jumpSeqToPath h
  let T := ω.firstHitTime A
  have hs_eq : ∀ n, (∀ k < n, ∃ z ∉ A, (h k).2 = some z) →
      (∀ j ≤ n, s j = h j) ∧ (∀ j ≤ n, jumpSeqJumpTime s j = jumpSeqJumpTime h j) := by
    intro n hgood
    have h_eq : ∀ j ≤ n, s j = h j := by
      intro j hj
      induction j with
      | zero => rfl
      | succ k ih =>
          obtain ⟨z, hz, hkz⟩ := hgood k hj
          have hk_eq : (s k).2 = some z := (ih (Nat.le_of_succ_le hj)).symm ▸ hkz
          rw [show s (k + 1) = stopJumpSeqFun A h (k + 1) from rfl,
            stopJumpSeqFun_succ_some hk_eq, ite_eq_right hz]
    refine ⟨h_eq, fun j hj ↦ ?_⟩
    induction j with
    | zero => simp
    | succ k ih =>
        rw [jumpSeqJumpTime_succ, jumpSeqJumpTime_succ,
          ih (Nat.le_of_succ_le hj), h_eq (k + 1) hj]
  refine CTMCPath.ext fun t ↦ ?_
  by_cases hlt : (t : WithTop ℝ≥0) < T
  · have hmin : (min (t : WithTop ℝ≥0) T).untopD 0 = t := by
      rw [min_eq_left hlt.le, WithTop.untopD_coe]
    rw [CTMCPath.stopAt_apply, hmin]
    have hiff : ∀ y : S, jumpSeqToPath s t = some y ↔ ω t = some y := by
      intro y
      constructor
      · intro hst
        obtain ⟨n, hJn, hlt_n, hs_none, hsn⟩ := jumpSeqToPath_eq_some_iff.mp hst
        have hgood : ∀ k < n, ∃ z ∉ A, (h k).2 = some z := fun k hk ↦ by
          cases hsk : (s k).2 with
          | none => exact absurd hsk (hs_none k hk.le)
          | some z =>
              have hzA : z ∉ A := fun hzA ↦ by
                have hsn1 : (s (k + 1)).1 = ⊤ := by
                  change (stopJumpSeqFun A h (k + 1)).1 = ⊤
                  rw [stopJumpSeqFun_succ_some hsk, ite_eq_left hzA]
                have htop : jumpSeqJumpTime s (k + 1) = ⊤ := by
                  rw [jumpSeqJumpTime_succ, hsn1, add_top]
                exact not_le.mpr ENNReal.coe_lt_top
                  (htop ▸ (jumpSeqJumpTime_mono s hk).trans hJn)
              exact ⟨z, hzA, stopJumpSeqFun_snd_eq_some_of_notMem hzA hsk⟩
        obtain ⟨h_eq, h_J⟩ := hs_eq n hgood
        have h_none : ∀ k ≤ n, (h k).2 ≠ none := fun k hk ↦
          (h_eq k hk) ▸ hs_none k hk
        have hhn : (h n).2 = some y := (h_eq n le_rfl).symm ▸ hsn
        have hJn_h : jumpSeqJumpTime h n ≤ (t : ℝ≥0∞) := (h_J n le_rfl).symm ▸ hJn
        obtain ⟨hu_le, _, _, hωu⟩ := jumpSeqToPath_eval_jumpTime hpos le_rfl hJn_h h_none
        rw [hhn] at hωu
        have hyA : y ∉ A := fun hy ↦
          absurd ((CTMCPath.firstHitTime_le_of_mem hy hωu).trans
            (WithTop.coe_le_coe.mpr hu_le)) (not_le.mpr hlt)
        have hsn1 : s (n + 1) = h (n + 1) := by
          change stopJumpSeqFun A h (n + 1) = h (n + 1)
          rw [stopJumpSeqFun_succ_some hsn, ite_eq_right hyA]
        have hJn1 : jumpSeqJumpTime h (n + 1) = jumpSeqJumpTime s (n + 1) := by
          rw [jumpSeqJumpTime_succ, jumpSeqJumpTime_succ, h_J n le_rfl, hsn1]
        exact jumpSeqToPath_eq_some_iff.mpr ⟨n, hJn_h, hJn1 ▸ hlt_n, h_none, hhn⟩
      · intro hωt
        obtain ⟨n, hJn, hlt_n, h_none, hhn⟩ := jumpSeqToPath_eq_some_iff.mp hωt
        have hgood : ∀ k < n + 1, ∃ z ∉ A, (h k).2 = some z := fun k hk ↦ by
          have hk' : k ≤ n := Nat.le_of_lt_succ hk
          cases hhk : (h k).2 with
          | none => exact absurd hhk (h_none k hk')
          | some z =>
              obtain ⟨hu_le, _, _, hωu⟩ := jumpSeqToPath_eval_jumpTime hpos hk' hJn h_none
              rw [hhk] at hωu
              refine ⟨z, fun hzA ↦ absurd ((CTMCPath.firstHitTime_le_of_mem hzA hωu).trans
                (WithTop.coe_le_coe.mpr hu_le)) (not_le.mpr hlt), rfl⟩
        obtain ⟨h_eq, h_J⟩ := hs_eq (n + 1) hgood
        exact jumpSeqToPath_eq_some_iff.mpr
          ⟨n, (h_J n (Nat.le_succ n)).symm ▸ hJn, (h_J (n + 1) le_rfl).symm ▸ hlt_n,
            fun k hk ↦ (h_eq k (hk.trans (Nat.le_succ n))).symm ▸ h_none k hk,
            (h_eq n (Nat.le_succ n)).symm ▸ hhn⟩
    cases h1 : jumpSeqToPath s t with
    | none =>
        cases h2 : ω t with
        | none => rfl
        | some y => exact absurd ((hiff y).mpr h2) (by rw [h1]; simp)
    | some y => exact ((hiff y).mp h1).symm
  · have hle : T ≤ (t : WithTop ℝ≥0) := not_lt.mp hlt
    have hT_lt : T < ⊤ := lt_of_le_of_lt hle (WithTop.coe_lt_top t)
    obtain ⟨r, hr_eq⟩ := WithTop.ne_top_iff_exists.mp hT_lt.ne
    have hrt : r ≤ t := WithTop.coe_le_coe.mp (hr_eq ▸ hle)
    have hmin : (min (t : WithTop ℝ≥0) T).untopD 0 = r := by
      rw [min_eq_right hle, ← hr_eq, WithTop.untopD_coe]
    rw [CTMCPath.stopAt_apply, hmin]
    obtain ⟨a, haA, hωr⟩ := CTMCPath.eval_firstHitTime_mem hT_lt
    have hωr' : ω r = some a := by
      change ω (T.untopD 0) = some a at hωr
      rwa [← hr_eq, WithTop.untopD_coe] at hωr
    rw [hωr']
    obtain ⟨n, hJn, _, h_none, hhn⟩ := jumpSeqToPath_eq_some_iff.mp hωr'
    have hgood : ∀ k < n, ∃ z ∉ A, (h k).2 = some z := fun k hk ↦ by
      cases hhk : (h k).2 with
      | none => exact absurd hhk (h_none k hk.le)
      | some z =>
          have hJk1_le : jumpSeqJumpTime h (k + 1) ≤ (r : ℝ≥0∞) :=
            (jumpSeqJumpTime_mono h hk).trans hJn
          obtain ⟨_, hu_coe, hu_lt_Jk1, hωu⟩ :=
            jumpSeqToPath_eval_jumpTime hpos hk.le hJn h_none
          rw [hhk] at hωu
          have hu_lt_r : (jumpSeqJumpTime h k).toNNReal < r :=
            ENNReal.coe_lt_coe.mp (hu_coe.symm ▸ hu_lt_Jk1.trans_le hJk1_le)
          refine ⟨z, fun hzA ↦ ?_, rfl⟩
          have hle_T : T ≤ ((jumpSeqJumpTime h k).toNNReal : WithTop ℝ≥0) :=
            CTMCPath.firstHitTime_le_of_mem hzA hωu
          exact absurd (hle_T.trans_lt (WithTop.coe_lt_coe.mpr hu_lt_r))
            (by rw [← hr_eq]; exact lt_irrefl _)
    obtain ⟨h_eq, h_J⟩ := hs_eq n hgood
    have hJn_s : jumpSeqJumpTime s n ≤ (t : ℝ≥0∞) :=
      (h_J n le_rfl).symm ▸ hJn.trans (ENNReal.coe_le_coe.mpr hrt)
    have hsn_eq : s n = h n := h_eq n le_rfl
    have hsn1_top : (s (n + 1)).1 = ⊤ := by
      change (stopJumpSeqFun A h (n + 1)).1 = ⊤
      rw [stopJumpSeqFun_succ_some (show (s n).2 = some a from hsn_eq ▸ hhn), ite_eq_left haA]
    have hlt_s : (t : ℝ≥0∞) < jumpSeqJumpTime s (n + 1) := by
      rw [jumpSeqJumpTime_succ, hsn1_top, add_top]
      exact ENNReal.coe_lt_top
    have hs_none : ∀ k ≤ n, (s k).2 ≠ none := fun k hk ↦
      (h_eq k hk).symm ▸ h_none k hk
    exact (jumpSeqToPath_eq_of_lt hJn_s hlt_s hs_none).trans (hsn_eq ▸ hhn)

/-- Path-law coupling for `Q.stopOn A`: `(Q.stopOn A).ctmcLaw (some x)` is the pushforward
of `Q.ctmcLaw (some x)` under stopping paths at `firstHitTime A`. -/
theorem stopOn_ctmcLaw_eq (A : Set S) (x : S) :
    (Q.stopOn A).ctmcLaw (some x) =
      (Q.ctmcLaw (some x)).map (fun ω ↦ ω.stopAt (ω.firstHitTime A)) := by
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hm_stop : Measurable (fun ω : CTMCPath S ↦ ω.stopAt (ω.firstHitTime A)) :=
    CTMCPath.measurable_stopAt (CTMCPath.isStoppingTime_firstHitTime hA)
  rw [QMatrix.ctmcLaw_def, QMatrix.ctmcLaw_def, ← Q.stopJumpSeqFun_eq_map_prefix A x,
    Measure.map_map (measurable_jumpSeqToPath (S := S)) (measurable_stopJumpSeqFun A),
    Measure.map_map hm_stop (measurable_jumpSeqToPath (S := S))]
  refine Measure.map_congr ?_
  filter_upwards [Q.ctmcLaw_jumpSeq_ae_hold_pos (some x)] with h hpos
  exact jumpSeqToPath_stopJumpSeqFun_eq A hpos

/-- Transition probability formula for the stopped `Q`-matrix `Q.stopOn A` in `ℝ≥0∞`:
`(Q.stopOn A).transProbENN t x y =`
`Q.ctmcLaw (some x) {ω | ω.stopAt (ω.firstHitTime A) t = some y}`. -/
theorem stopOn_transProbENN_eq (A : Set S) (t : ℝ≥0) (x y : S) :
    (Q.stopOn A).transProbENN t x y =
      Q.ctmcLaw (some x) {ω : CTMCPath S | ω.stopAt (ω.firstHitTime A) t = some y} := by
  have hA : MeasurableSet A := (Set.to_countable A).measurableSet
  have hm_stop : Measurable (fun ω : CTMCPath S ↦ ω.stopAt (ω.firstHitTime A)) :=
    CTMCPath.measurable_stopAt (CTMCPath.isStoppingTime_firstHitTime hA)
  rw [QMatrix.transProbENN_def, Q.stopOn_ctmcLaw_eq A x,
    Measure.map_apply hm_stop (measurableSet_eval_some_ks t y)]
  rfl

/-- Real-valued transition probability formula for `Q.stopOn A`. -/
theorem stopOn_transProb_eq (A : Set S) (t : ℝ≥0) (x y : S) :
    (Q.stopOn A).transProb t x y =
      (Q.ctmcLaw (some x)
        {ω : CTMCPath S | ω.stopAt (ω.firstHitTime A) t = some y}).toReal := by
  rw [QMatrix.transProb_def, Q.stopOn_transProbENN_eq]

end StopOn

end QMatrix

end ProbabilityTheory

