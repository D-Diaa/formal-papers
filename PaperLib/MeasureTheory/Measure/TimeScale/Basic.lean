/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Time Scales, Forward Jump Operator, Graininess, and Right-Scattered Points

This module formalizes the foundational order-theoretic and topological calculus of time scales
`𝕋 ⊆ ℝ` (`PaperLib.MeasureTheory.IsTimeScale`), namely nonempty closed subsets of `ℝ`:

* `PaperLib.MeasureTheory.IsTimeScale`: predicate characterizing nonempty closed subsets of `ℝ`,
  closed under finite nonempty intersections, unions, intervals `Icc`, `Ici`, `Iic`, singletons,
  and finite nonempty sets.
* `PaperLib.MeasureTheory.forwardJump` and `PaperLib.MeasureTheory.graininess`: the forward jump
  operator `σ(t) = inf {s ∈ 𝕋 | t < s}` (defaulting to `t` when `t` is the maximum element of `𝕋`)
  and the graininess function `μ(t) = σ(t) - t ≥ 0`.
* `PaperLib.MeasureTheory.timeScaleNonMax` and `PaperLib.MeasureTheory.rightScatteredSet`: the
  non-maximal subset `𝕋^*` (`𝕋 \ 𝕋^*` is a subsingleton) and the set of right-scattered points
  `t ∈ 𝕋` with `t < σ(t)`, proving pairwise disjointness of the gap intervals `(t, σ(t))` and
  countability of `rightScatteredSet 𝕋`.

## Main definitions

* `PaperLib.MeasureTheory.IsTimeScale`, `PaperLib.MeasureTheory.isTimeScale_iff`
* `PaperLib.MeasureTheory.forwardJump`, `PaperLib.MeasureTheory.graininess`
* `PaperLib.MeasureTheory.timeScaleNonMax`, `PaperLib.MeasureTheory.rightScatteredSet`

## Main results

* `PaperLib.MeasureTheory.countable_rightScatteredSet`
* `PaperLib.MeasureTheory.disjoint_Ioo_forwardJump_on_rightScatteredSet`
* `PaperLib.MeasureTheory.forwardJump_eq_of_Ioo_disjoint`
* `PaperLib.MeasureTheory.forwardJump_eq_self_of_Icc_subset`

## References

* S. Hilger, *Analysis on measure chains — a unified approach to continuous and discrete calculus*,
  Results Math. 18 (1990), 18–56, doi:10.1007/BF03323153.
* M. Bohner and A. Peterson, *Dynamic Equations on Time Scales: An Introduction with Applications*,
  Birkhäuser, Boston, 2001, doi:10.1007/978-1-4612-0201-1.
-/

public section

noncomputable section

open MeasureTheory Set

namespace PaperLib.MeasureTheory

/-! ### Predicate for Time Scales -/

/-- A time scale is a nonempty closed subset of `ℝ`. -/
@[expose]
def IsTimeScale (T : Set ℝ) : Prop :=
  T.Nonempty ∧ IsClosed T

/-- Characterization of `PaperLib.MeasureTheory.IsTimeScale`. -/
@[grind =]
theorem isTimeScale_iff (T : Set ℝ) : IsTimeScale T ↔ T.Nonempty ∧ IsClosed T :=
  Iff.rfl

/-- A time scale is nonempty. -/
theorem IsTimeScale.nonempty {T : Set ℝ} (hT : IsTimeScale T) : T.Nonempty :=
  hT.1

/-- A time scale is closed in `ℝ`. -/
theorem IsTimeScale.isClosed {T : Set ℝ} (hT : IsTimeScale T) : IsClosed T :=
  hT.2

/-- A time scale is Borel measurable in `ℝ`. -/
@[measurability]
theorem IsTimeScale.measurableSet {T : Set ℝ} (hT : IsTimeScale T) : MeasurableSet T :=
  hT.2.measurableSet

/-- `ℝ` (`Set.univ`) is a time scale. -/
theorem isTimeScale_univ : IsTimeScale (univ : Set ℝ) :=
  ⟨⟨0, mem_univ 0⟩, isClosed_univ⟩

/-- Every nonempty compact interval `Icc a b` is a time scale. -/
theorem isTimeScale_Icc {a b : ℝ} (hab : a ≤ b) : IsTimeScale (Icc a b) :=
  ⟨⟨a, left_mem_Icc.mpr hab⟩, isClosed_Icc⟩

/-- Every right half-line `Ici a` is a time scale. -/
theorem isTimeScale_Ici (a : ℝ) : IsTimeScale (Ici a) :=
  ⟨⟨a, mem_Ici.mpr le_rfl⟩, isClosed_Ici⟩

/-- Every left half-line `Iic a` is a time scale. -/
theorem isTimeScale_Iic (a : ℝ) : IsTimeScale (Iic a) :=
  ⟨⟨a, mem_Iic.mpr le_rfl⟩, isClosed_Iic⟩

/-- Every singleton `{a}` is a time scale. -/
theorem isTimeScale_singleton (a : ℝ) : IsTimeScale ({a} : Set ℝ) :=
  ⟨singleton_nonempty a, isClosed_singleton⟩

/-- Every nonempty finite subset of `ℝ` is a time scale. -/
theorem isTimeScale_of_finite {T : Set ℝ} (hf : T.Finite) (hn : T.Nonempty) : IsTimeScale T :=
  ⟨hn, hf.isClosed⟩

/-- The union of two time scales is a time scale. -/
theorem IsTimeScale.union {T₁ T₂ : Set ℝ} (h₁ : IsTimeScale T₁) (h₂ : IsTimeScale T₂) :
    IsTimeScale (T₁ ∪ T₂) :=
  ⟨h₁.nonempty.mono subset_union_left, h₁.isClosed.union h₂.isClosed⟩

/-- A nonempty intersection of two time scales is a time scale. -/
theorem IsTimeScale.inter {T₁ T₂ : Set ℝ} (h₁ : IsTimeScale T₁) (h₂ : IsTimeScale T₂)
    (hn : (T₁ ∩ T₂).Nonempty) : IsTimeScale (T₁ ∩ T₂) :=
  ⟨hn, h₁.isClosed.inter h₂.isClosed⟩

/-! ### Forward Jump Operator and Graininess -/

section JumpOperators

/-- The forward jump operator `σ(t) = inf {s ∈ T | t < s}`, defaulting to `t` when no element
of `T` lies strictly above `t`. -/
def forwardJump (T : Set ℝ) (t : ℝ) : ℝ := by
  classical
  exact if (T ∩ Ioi t).Nonempty then sInf (T ∩ Ioi t) else t

/-- Definitional unfolding of `PaperLib.MeasureTheory.forwardJump`. -/
theorem forwardJump_def (T : Set ℝ) (t : ℝ) :
    forwardJump T t = @ite _ (T ∩ Ioi t).Nonempty (Classical.propDecidable _)
      (sInf (T ∩ Ioi t)) t := by
  rfl

/-- Evaluation of `forwardJump` when `{s ∈ T | t < s}` is nonempty. -/
theorem forwardJump_of_nonempty {T : Set ℝ} {t : ℝ} (h : (T ∩ Ioi t).Nonempty) :
    forwardJump T t = sInf (T ∩ Ioi t) := by
  rw [forwardJump_def]
  split_ifs
  rfl

/-- When `{s ∈ T | t < s}` is empty, `forwardJump T t = t`. -/
@[simp]
theorem forwardJump_of_not_nonempty {T : Set ℝ} {t : ℝ} (h : ¬ (T ∩ Ioi t).Nonempty) :
    forwardJump T t = t := by
  rw [forwardJump_def]
  split_ifs
  rfl

/-- `t ≤ forwardJump T t` for all `T : Set ℝ` and `t : ℝ`. -/
theorem le_forwardJump (T : Set ℝ) (t : ℝ) : t ≤ forwardJump T t := by
  by_cases h : (T ∩ Ioi t).Nonempty
  · rw [forwardJump_of_nonempty h]
    exact le_csInf h fun _ hs ↦ hs.2.le
  · rw [forwardJump_of_not_nonempty h]

/-- If `s ∈ T` and `t < s`, then `forwardJump T t ≤ s`. -/
theorem forwardJump_le_of_mem_of_lt {T : Set ℝ} {t s : ℝ} (hs : s ∈ T) (hts : t < s) :
    forwardJump T t ≤ s := by
  rw [forwardJump_of_nonempty ⟨s, hs, hts⟩]
  exact csInf_le ⟨t, fun _ hx ↦ hx.2.le⟩ ⟨hs, hts⟩

private lemma csInf_mem_closure_of_bddBelow {S : Set ℝ} (hS : S.Nonempty) (hb : BddBelow S) :
    sInf S ∈ closure S := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, hyS, hy_lt⟩ := Real.lt_sInf_add_pos hS hε
  refine ⟨y, hyS, ?_⟩
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (csInf_le hb hyS))]
  linarith

/-- On a closed set `T`, `forwardJump T t ∈ T` whenever `t ∈ T`. -/
theorem forwardJump_mem {T : Set ℝ} (hT : IsClosed T) {t : ℝ} (ht : t ∈ T) :
    forwardJump T t ∈ T := by
  by_cases h : (T ∩ Ioi t).Nonempty
  · rw [forwardJump_of_nonempty h]
    have hcl : sInf (T ∩ Ioi t) ∈ closure (T ∩ Ioi t) :=
      csInf_mem_closure_of_bddBelow h ⟨t, fun _ hx ↦ hx.2.le⟩
    exact hT.closure_subset_iff.mpr inter_subset_left hcl
  · rw [forwardJump_of_not_nonempty h]
    exact ht

/-- The open gap interval `(t, forwardJump T t)` is disjoint from `T`. -/
theorem disjoint_Ioo_forwardJump (T : Set ℝ) (t : ℝ) :
    Disjoint (Ioo t (forwardJump T t)) T := by
  rw [disjoint_left]
  intro x hx hxT
  exact (forwardJump_le_of_mem_of_lt hxT hx.1).not_gt hx.2

/-- When `t ∈ T` is right-scattered (`t < forwardJump T t`), `[t, forwardJump T t) ∩ T = {t}`. -/
theorem Ico_forwardJump_inter_eq {T : Set ℝ} {t : ℝ} (ht : t ∈ T) (hgt : t < forwardJump T t) :
    Ico t (forwardJump T t) ∩ T = {t} := by
  ext x
  simp only [mem_inter_iff, mem_Ico, mem_singleton_iff]
  constructor
  · rintro ⟨⟨htx, hx_lt⟩, hxT⟩
    rcases htx.eq_or_lt with rfl | hlt
    · rfl
    · exact False.elim ((disjoint_Ioo_forwardJump T t).notMem_of_mem_left ⟨hlt, hx_lt⟩ hxT)
  · rintro rfl
    exact ⟨⟨le_rfl, hgt⟩, ht⟩

/-- The graininess function `μ(t) = forwardJump T t - t`. -/
def graininess (T : Set ℝ) (t : ℝ) : ℝ :=
  forwardJump T t - t

/-- Definitional unfolding of `PaperLib.MeasureTheory.graininess`. -/
theorem graininess_def (T : Set ℝ) (t : ℝ) : graininess T t = forwardJump T t - t := by
  rfl

/-- Graininess is always nonnegative. -/
theorem graininess_nonneg (T : Set ℝ) (t : ℝ) : 0 ≤ graininess T t := by
  rw [graininess_def]
  exact sub_nonneg.mpr (le_forwardJump T t)

/-- If `t` is the maximum of `T`, then `forwardJump T t = t`. -/
theorem forwardJump_eq_self_of_isGreatest {T : Set ℝ} {t : ℝ} (ht : IsGreatest T t) :
    forwardJump T t = t :=
  forwardJump_of_not_nonempty fun ⟨_, hsT, hts⟩ ↦ (ht.2 hsT).not_gt hts

/-- If `t` is the maximum of `T`, then `graininess T t = 0`. -/
theorem graininess_eq_zero_of_isGreatest {T : Set ℝ} {t : ℝ} (ht : IsGreatest T t) :
    graininess T t = 0 := by
  rw [graininess_def, forwardJump_eq_self_of_isGreatest ht, sub_self]

/-- Exact forward-jump formula across an open gap: if `t < b`, `b ∈ T`, and `(t, b) ∩ T = ∅`,
then `forwardJump T t = b`. -/
theorem forwardJump_eq_of_Ioo_disjoint {T : Set ℝ} {t b : ℝ} (hb : b ∈ T) (htb : t < b)
    (hgap : Disjoint (Ioo t b) T) : forwardJump T t = b := by
  refine le_antisymm (forwardJump_le_of_mem_of_lt hb htb) ?_
  rw [forwardJump_of_nonempty ⟨b, hb, htb⟩]
  refine le_csInf ⟨b, hb, htb⟩ fun s hs ↦ ?_
  by_contra! hsb
  exact hgap.notMem_of_mem_left ⟨hs.2, hsb⟩ hs.1

/-- Exact graininess across an open gap `(t, b)` with `b ∈ T` and `(t, b) ∩ T = ∅`. -/
theorem graininess_eq_of_Ioo_disjoint {T : Set ℝ} {t b : ℝ} (hb : b ∈ T) (htb : t < b)
    (hgap : Disjoint (Ioo t b) T) : graininess T t = b - t := by
  rw [graininess_def, forwardJump_eq_of_Ioo_disjoint hb htb hgap]

/-- Any point of `[a, b)` inside an interval `[a, b] ⊆ T` is right-dense: `forwardJump T t = t`. -/
theorem forwardJump_eq_self_of_Icc_subset {T : Set ℝ} {a b t : ℝ} (hsub : Icc a b ⊆ T)
    (ht : t ∈ Ico a b) : forwardJump T t = t := by
  refine le_antisymm ?_ (le_forwardJump T t)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set s : ℝ := (t + min b (t + ε)) / 2
  have hmin : t < min b (t + ε) := lt_min ht.2 (lt_add_of_pos_right t hε)
  have hts : t < s := by
    dsimp only [s]
    linarith
  have hsb : s ≤ b := by
    dsimp only [s]
    have hmb : min b (t + ε) ≤ b := min_le_left _ _
    linarith [ht.2.le]
  have hsT : s ∈ T := hsub ⟨ht.1.trans hts.le, hsb⟩
  have hs_le : s ≤ t + ε := by
    dsimp only [s]
    have hme : min b (t + ε) ≤ t + ε := min_le_right _ _
    linarith
  exact (forwardJump_le_of_mem_of_lt hsT hts).trans hs_le

/-- Every point in `Icc a b` has zero graininess in `Icc a b`. -/
@[simp]
theorem graininess_Icc {a b t : ℝ} (ht : t ∈ Icc a b) : graininess (Icc a b) t = 0 := by
  rcases ht.2.eq_or_lt with rfl | htb
  · exact graininess_eq_zero_of_isGreatest ⟨ht, fun _ hx ↦ hx.2⟩
  · rw [graininess_def, forwardJump_eq_self_of_Icc_subset Subset.rfl ⟨ht.1, htb⟩, sub_self]

/-- On `ℝ`, `forwardJump univ t = t`. -/
@[simp]
theorem forwardJump_univ (t : ℝ) : forwardJump univ t = t :=
  forwardJump_eq_self_of_Icc_subset (a := t) (b := t + 1) (subset_univ _)
    ⟨le_rfl, lt_add_one t⟩

/-- On `ℝ`, `graininess univ t = 0`. -/
@[simp]
theorem graininess_univ (t : ℝ) : graininess univ t = 0 := by
  rw [graininess_def, forwardJump_univ, sub_self]

/-- On a singleton `{a}`, `forwardJump {a} t = t` whenever `a ≤ t`. -/
theorem forwardJump_singleton {a t : ℝ} (hat : a ≤ t) :
    forwardJump ({a} : Set ℝ) t = t :=
  forwardJump_of_not_nonempty fun ⟨x, hx1, hx2⟩ ↦ by
    rcases mem_singleton_iff.mp hx1 with rfl
    exact hat.not_gt hx2

/-- On a singleton `{a}`, `graininess {a} a = 0`. -/
@[simp]
theorem graininess_singleton (a : ℝ) : graininess ({a} : Set ℝ) a = 0 := by
  rw [graininess_def, forwardJump_singleton le_rfl, sub_self]

end JumpOperators

/-! ### Non-Maximal Points and Right-Scattered Set -/

section RightScattered

/-- The non-maximal subset `𝕋^*` of `T`, consisting of points strictly below some element of
`T`. Its complement `T \ timeScaleNonMax T` contains at most the maximum of `T`. -/
@[expose]
def timeScaleNonMax (T : Set ℝ) : Set ℝ :=
  {t ∈ T | (T ∩ Ioi t).Nonempty}

/-- Characterization of membership in `PaperLib.MeasureTheory.timeScaleNonMax`. -/
@[simp, grind =]
theorem mem_timeScaleNonMax {T : Set ℝ} {t : ℝ} :
    t ∈ timeScaleNonMax T ↔ t ∈ T ∧ (T ∩ Ioi t).Nonempty :=
  Iff.rfl

/-- `timeScaleNonMax T` is contained in `T`. -/
theorem timeScaleNonMax_subset (T : Set ℝ) : timeScaleNonMax T ⊆ T :=
  fun _ ht ↦ ht.1

/-- The maximal points `T \ timeScaleNonMax T` form a subsingleton. -/
theorem subsingleton_sdiff_timeScaleNonMax (T : Set ℝ) :
    (T \ timeScaleNonMax T).Subsingleton := by
  intro x hx y hy
  have hnx : ¬ (T ∩ Ioi x).Nonempty := fun h ↦ hx.2 ⟨hx.1, h⟩
  have hny : ¬ (T ∩ Ioi y).Nonempty := fun h ↦ hy.2 ⟨hy.1, h⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hnx ⟨y, hy.1, hlt⟩
  · exact hny ⟨x, hx.1, hgt⟩

/-- The set of right-scattered points `t ∈ T` satisfying `t < forwardJump T t`. -/
@[expose]
def rightScatteredSet (T : Set ℝ) : Set ℝ :=
  {t ∈ T | t < forwardJump T t}

/-- Characterization of membership in `PaperLib.MeasureTheory.rightScatteredSet`. -/
@[simp, grind =]
theorem mem_rightScatteredSet {T : Set ℝ} {t : ℝ} :
    t ∈ rightScatteredSet T ↔ t ∈ T ∧ t < forwardJump T t :=
  Iff.rfl

/-- Every right-scattered point belongs to `T`. -/
theorem rightScatteredSet_subset (T : Set ℝ) : rightScatteredSet T ⊆ T :=
  fun _ ht ↦ ht.1

/-- Every right-scattered point belongs to `timeScaleNonMax T`. -/
theorem rightScatteredSet_subset_timeScaleNonMax (T : Set ℝ) :
    rightScatteredSet T ⊆ timeScaleNonMax T := by
  intro t ht
  refine ⟨ht.1, ?_⟩
  by_contra hne
  have hfj : forwardJump T t = t := forwardJump_of_not_nonempty hne
  have hlt := ht.2
  rw [hfj] at hlt
  exact lt_irrefl t hlt

/-- A point `t ∈ T` is right-scattered iff its graininess is strictly positive. -/
theorem mem_rightScatteredSet_iff_graininess_pos {T : Set ℝ} {t : ℝ} (ht : t ∈ T) :
    t ∈ rightScatteredSet T ↔ 0 < graininess T t := by
  simp [mem_rightScatteredSet, ht, graininess_def, sub_pos]

/-- `ℝ` has no right-scattered points. -/
@[simp]
theorem rightScatteredSet_univ : rightScatteredSet univ = ∅ := by
  ext t
  simp

/-- Any compact interval `Icc a b` has no right-scattered points. -/
@[simp]
theorem rightScatteredSet_Icc (a b : ℝ) : rightScatteredSet (Icc a b) = ∅ := by
  ext t
  simp only [mem_rightScatteredSet, mem_empty_iff_false, iff_false, not_and, not_lt]
  intro ht
  have hg := graininess_Icc ht
  rw [graininess_def] at hg
  linarith

/-- A singleton `{a}` has no right-scattered points. -/
@[simp]
theorem rightScatteredSet_singleton (a : ℝ) : rightScatteredSet ({a} : Set ℝ) = ∅ := by
  ext t
  simp only [mem_rightScatteredSet, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
  rintro rfl
  simp

/-- The gap intervals `(t, forwardJump T t)` indexed by `t ∈ rightScatteredSet T` are pairwise
disjoint. -/
theorem disjoint_Ioo_forwardJump_on_rightScatteredSet (T : Set ℝ) :
    (rightScatteredSet T).Pairwise (fun t₁ t₂ ↦
      Disjoint (Ioo t₁ (forwardJump T t₁)) (Ioo t₂ (forwardJump T t₂))) := by
  intro t₁ ht₁ t₂ ht₂ hne
  rw [disjoint_left]
  intro x hx₁ hx₂
  rcases lt_or_gt_of_ne hne with h12 | h21
  · have hle : forwardJump T t₁ ≤ t₂ := forwardJump_le_of_mem_of_lt ht₂.1 h12
    exact (hx₁.2.trans_le hle).not_gt hx₂.1
  · have hle : forwardJump T t₂ ≤ t₁ := forwardJump_le_of_mem_of_lt ht₁.1 h21
    exact (hx₂.2.trans_le hle).not_gt hx₁.1

/-- The set of right-scattered points of any subset `T ⊆ ℝ` is countable. -/
theorem countable_rightScatteredSet (T : Set ℝ) : (rightScatteredSet T).Countable := by
  classical
  let f : rightScatteredSet T → ℚ := fun t ↦
    (exists_rat_btwn t.2.2).choose
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ heq
    have h₁ : (f t₁ : ℝ) ∈ Ioo t₁.1 (forwardJump T t₁.1) := (exists_rat_btwn t₁.2.2).choose_spec
    have h₂ : (f t₂ : ℝ) ∈ Ioo t₂.1 (forwardJump T t₂.1) := (exists_rat_btwn t₂.2.2).choose_spec
    rw [heq] at h₁
    by_contra hne
    have hdisj := disjoint_Ioo_forwardJump_on_rightScatteredSet T t₁.2 t₂.2
      (Subtype.coe_ne_coe.mpr hne)
    exact hdisj.notMem_of_mem_left h₁ h₂
  exact Set.countable_coe_iff.mp hf_inj.countable

/-- For any time scale `T`, `timeScaleNonMax T` is Borel measurable. -/
@[measurability]
theorem timeScaleNonMax_measurableSet {T : Set ℝ} (hT : IsTimeScale T) :
    MeasurableSet (timeScaleNonMax T) := by
  have hsub : T \ (T \ timeScaleNonMax T) = timeScaleNonMax T :=
    sdiff_sdiff_eq_self (timeScaleNonMax_subset T)
  rw [← hsub]
  exact hT.measurableSet.diff (subsingleton_sdiff_timeScaleNonMax T).countable.measurableSet

/-- Every right-scattered set is Borel measurable. -/
@[measurability]
theorem rightScatteredSet_measurableSet (T : Set ℝ) : MeasurableSet (rightScatteredSet T) :=
  (countable_rightScatteredSet T).measurableSet

end RightScattered

end PaperLib.MeasureTheory
