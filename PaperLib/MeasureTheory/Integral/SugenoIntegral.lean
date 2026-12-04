/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.MeasureTheory.Measure.FuzzyMeasure

/-!
# The Sugeno Fuzzy Integral

This module develops the theory of the Sugeno fuzzy integral on a measurable space equipped with
a `MeasureTheory.FuzzyMeasure`.

## Main definitions

* `MeasureTheory.sugenoLevelSet`: closed upper level set `{a : X | c ≤ f a}` for
  `f : X → ℝ≥0∞` and `c : ℝ≥0∞`.
* `MeasureTheory.sugenoStrictLevelSet`: strict upper level set `{a : X | c < f a}`.
* `MeasureTheory.FuzzyMeasure.sugenoIntegral`: the Sugeno fuzzy integral
  `⨆ c : ℝ≥0∞, min c (μ (P ∩ sugenoLevelSet f c))`.
* `MeasureTheory.FuzzyMeasure.ofSugenoIntegral`: the finite fuzzy measure induced by integrating a
  measurable function against a finite fuzzy measure.
* `MeasureTheory.FuzzyMeasure.map`: pushforward of a fuzzy measure along a measurable map.

## Main results

* Level-set calculus: antitonicity, indicator identities, lattice and constant-shift identities,
  countable union decomposition `MeasureTheory.sugenoStrictLevelSet_zero_eq_iUnion`, and Borel
  measurability (`MeasureTheory.measurableSet_sugenoLevelSet`,
  `MeasureTheory.measurableSet_sugenoStrictLevelSet`).
* Basic integral bounds and strict-level-set equivalence:
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_le_measure`,
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_congr`,
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_eq_iSup_strictLevelSet`.
* Calculus rules 1–11 (following Wang & Klir 2008) and lattice-constant preservation:
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_eq_zero_iff`,
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_mono_fun`,
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_eq_univ_indicator`,
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_const`,
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_add_const_le`,
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_mono_set`,
  `MeasureTheory.FuzzyMeasure.sup_sugenoIntegral_le`,
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_inf_le`,
  `MeasureTheory.FuzzyMeasure.sup_sugenoIntegral_le_union`,
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_inter_le`,
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_min_const`,
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_max_const`, together with two-point regular sharpness
  witnesses (`MeasureTheory.FuzzyMeasure.exists_sugenoIntegral_const_ne_mul`,
  `MeasureTheory.FuzzyMeasure.exists_sugenoIntegral_sup_ne_sup`,
  `MeasureTheory.FuzzyMeasure.exists_sugenoIntegral_inf_ne_inf`).
* Lebesgue transformation, monotone convergence, and pushforward invariance:
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_lebesgueTransform`,
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_tendsto_iUnion`,
  `MeasureTheory.FuzzyMeasure.isLowerSemicontinuousFuzzyMeasure_sugenoIntegral`,
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_tendsto_iInter`,
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_tendsto_iSup_fun`,
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_tendsto_iInf_fun`,
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_map`,
  `MeasureTheory.FuzzyMeasure.sugenoIntegral_eq_of_measure_preimage`.

## References

* M. Sugeno, *Theory of fuzzy integrals and its applications*, PhD thesis, Tokyo Institute of
  Technology, 1974.
* Z. Wang and G. J. Klir, *Generalized Measure Theory*, Springer, New York, 2008,
  doi:10.1007/978-0-387-76852-6.
* T. Murofushi and M. Sugeno, *An interpretation of fuzzy measures and the Choquet integral as an
  integral with respect to a fuzzy measure*, Fuzzy Sets and Systems **29** (1989), 201–227,
  doi:10.1016/0165-0114(89)90194-2.
* D. Denneberg, *Non-Additive Measure and Integral*, Kluwer Academic Publishers, Dordrecht, 1994,
  doi:10.1007/978-94-017-2434-0.
-/

public section

noncomputable section

open Filter MeasurableSpace Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### Section 1: Level sets -/

section LevelSets

variable {X : Type*}

/-- The closed upper level set `{a : X | c ≤ f a}` of a function `f : X → ℝ≥0∞`. -/
def sugenoLevelSet (f : X → ℝ≥0∞) (c : ℝ≥0∞) : Set X := {a : X | c ≤ f a}

/-- Definitional unfolding of `MeasureTheory.sugenoLevelSet`. -/
theorem sugenoLevelSet_def (f : X → ℝ≥0∞) (c : ℝ≥0∞) :
    sugenoLevelSet f c = {a : X | c ≤ f a} := by
  rw [sugenoLevelSet]

/-- Membership characterization for `MeasureTheory.sugenoLevelSet`. -/
@[simp, grind =]
theorem mem_sugenoLevelSet (f : X → ℝ≥0∞) (c : ℝ≥0∞) (a : X) :
    a ∈ sugenoLevelSet f c ↔ c ≤ f a := by
  rw [sugenoLevelSet_def]
  exact Iff.rfl

/-- The strict upper level set `{a : X | c < f a}` of a function `f : X → ℝ≥0∞`. -/
def sugenoStrictLevelSet (f : X → ℝ≥0∞) (c : ℝ≥0∞) : Set X := {a : X | c < f a}

/-- Definitional unfolding of `MeasureTheory.sugenoStrictLevelSet`. -/
theorem sugenoStrictLevelSet_def (f : X → ℝ≥0∞) (c : ℝ≥0∞) :
    sugenoStrictLevelSet f c = {a : X | c < f a} := by
  rw [sugenoStrictLevelSet]

/-- Membership characterization for `MeasureTheory.sugenoStrictLevelSet`. -/
@[simp, grind =]
theorem mem_sugenoStrictLevelSet (f : X → ℝ≥0∞) (c : ℝ≥0∞) (a : X) :
    a ∈ sugenoStrictLevelSet f c ↔ c < f a := by
  rw [sugenoStrictLevelSet_def]
  exact Iff.rfl

/-- The closed upper level set at `0` is all of `X`. -/
@[simp, grind =]
theorem sugenoLevelSet_zero (f : X → ℝ≥0∞) : sugenoLevelSet f 0 = Set.univ := by
  ext a
  simp

/-- The strict upper level set at `⊤` is empty. -/
@[simp, grind =]
theorem sugenoStrictLevelSet_top (f : X → ℝ≥0∞) : sugenoStrictLevelSet f ⊤ = ∅ := by
  ext a
  simp

/-- `MeasureTheory.sugenoLevelSet` is antitone in the threshold `c`. -/
theorem sugenoLevelSet_antitone (f : X → ℝ≥0∞) : Antitone (sugenoLevelSet f) := by
  intro _ _ hcd a ha
  simp only [mem_sugenoLevelSet] at ha ⊢
  exact hcd.trans ha

/-- `MeasureTheory.sugenoStrictLevelSet` is antitone in the threshold `c`. -/
theorem sugenoStrictLevelSet_antitone (f : X → ℝ≥0∞) : Antitone (sugenoStrictLevelSet f) := by
  intro _ _ hcd a ha
  simp only [mem_sugenoStrictLevelSet] at ha ⊢
  exact lt_of_le_of_lt hcd ha

/-- Every strict upper level set is contained in the corresponding closed upper level set. -/
theorem sugenoStrictLevelSet_subset_sugenoLevelSet (f : X → ℝ≥0∞) (c : ℝ≥0∞) :
    sugenoStrictLevelSet f c ⊆ sugenoLevelSet f c := by
  intro a ha
  simp only [mem_sugenoStrictLevelSet, mem_sugenoLevelSet] at ha ⊢
  exact le_of_lt ha

/-- If `c < d`, the closed level set at `d` is contained in the strict level set at `c`. -/
theorem sugenoLevelSet_subset_sugenoStrictLevelSet_of_lt (f : X → ℝ≥0∞) {c d : ℝ≥0∞}
    (hcd : c < d) : sugenoLevelSet f d ⊆ sugenoStrictLevelSet f c := by
  intro a ha
  simp only [mem_sugenoLevelSet, mem_sugenoStrictLevelSet] at ha ⊢
  exact lt_of_lt_of_le hcd ha

/-- `MeasureTheory.sugenoLevelSet` is monotone in the function `f`. -/
@[gcongr]
theorem sugenoLevelSet_mono_fun {f₁ f₂ : X → ℝ≥0∞} (h : f₁ ≤ f₂) (c : ℝ≥0∞) :
    sugenoLevelSet f₁ c ⊆ sugenoLevelSet f₂ c := by
  intro a ha
  simp only [mem_sugenoLevelSet] at ha ⊢
  exact le_trans ha (h a)

/-- `MeasureTheory.sugenoStrictLevelSet` is monotone in the function `f`. -/
@[gcongr]
theorem sugenoStrictLevelSet_mono_fun {f₁ f₂ : X → ℝ≥0∞} (h : f₁ ≤ f₂) (c : ℝ≥0∞) :
    sugenoStrictLevelSet f₁ c ⊆ sugenoStrictLevelSet f₂ c := by
  intro a ha
  simp only [mem_sugenoStrictLevelSet] at ha ⊢
  exact lt_of_lt_of_le ha (h a)

/-- For `c > 0`, the closed level set of `P.indicator f` at `c` equals
`P ∩ sugenoLevelSet f c`. -/
theorem sugenoLevelSet_indicator (P : Set X) (f : X → ℝ≥0∞) {c : ℝ≥0∞} (hc : 0 < c) :
    sugenoLevelSet (P.indicator f) c = P ∩ sugenoLevelSet f c := by
  ext a
  by_cases ha : a ∈ P <;> simp [ha, hc.not_ge]

/-- For every `c`, the strict level set of `P.indicator f` at `c` equals
`P ∩ sugenoStrictLevelSet f c`. -/
theorem sugenoStrictLevelSet_indicator (P : Set X) (f : X → ℝ≥0∞) (c : ℝ≥0∞) :
    sugenoStrictLevelSet (P.indicator f) c = P ∩ sugenoStrictLevelSet f c := by
  ext a
  by_cases ha : a ∈ P <;> simp [ha]

/-- The closed upper level set of a constant `m` at level `c ≤ m` is `Set.univ`. -/
theorem sugenoLevelSet_const_of_le {m c : ℝ≥0∞} (h : c ≤ m) :
    sugenoLevelSet (fun _ : X ↦ m) c = Set.univ := by
  ext a
  simp [h]

/-- The closed upper level set of a constant `m` at level `m < c` is `∅`. -/
theorem sugenoLevelSet_const_of_lt {m c : ℝ≥0∞} (h : m < c) :
    sugenoLevelSet (fun _ : X ↦ m) c = ∅ := by
  ext a
  simp [h.not_ge]

/-- Closed upper level sets turn pointwise suprema into unions. -/
@[simp, grind =]
theorem sugenoLevelSet_sup (f₁ f₂ : X → ℝ≥0∞) (c : ℝ≥0∞) :
    sugenoLevelSet (f₁ ⊔ f₂) c = sugenoLevelSet f₁ c ∪ sugenoLevelSet f₂ c := by
  ext a
  simp [le_sup_iff]

/-- Closed upper level sets turn pointwise infima into intersections. -/
@[simp, grind =]
theorem sugenoLevelSet_inf (f₁ f₂ : X → ℝ≥0∞) (c : ℝ≥0∞) :
    sugenoLevelSet (f₁ ⊓ f₂) c = sugenoLevelSet f₁ c ∩ sugenoLevelSet f₂ c := by
  ext a
  simp [le_inf_iff]

/-- Closed upper level sets of `fun a ↦ f a + m` shift the threshold by truncated subtraction
`c - m`. -/
@[simp]
theorem sugenoLevelSet_add_const (f : X → ℝ≥0∞) (m c : ℝ≥0∞) :
    sugenoLevelSet (fun a ↦ f a + m) c = sugenoLevelSet f (c - m) := by
  ext a
  simp [tsub_le_iff_right]

/-- Closed upper level sets commute with precomposition. -/
@[simp, grind =]
theorem sugenoLevelSet_comp {Y : Type*} (f : Y → ℝ≥0∞) (T : X → Y) (c : ℝ≥0∞) :
    sugenoLevelSet (f ∘ T) c = T ⁻¹' sugenoLevelSet f c := by
  ext a
  simp

/-- Decomposition of `{0 < f}` as a countable union of closed level sets at `(n + 1)⁻¹`. -/
theorem sugenoStrictLevelSet_zero_eq_iUnion (f : X → ℝ≥0∞) :
    sugenoStrictLevelSet f 0 = ⋃ n : ℕ, sugenoLevelSet f (((n : ℝ≥0∞) + 1)⁻¹) := by
  ext a
  simp only [mem_sugenoStrictLevelSet, mem_iUnion, mem_sugenoLevelSet]
  constructor
  · intro ha
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt ha)
    rcases n with _ | k
    · simp at hn
    · refine ⟨k, ?_⟩
      exact_mod_cast hn.le
  · rintro ⟨n, hn⟩
    have hpos : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.inv_pos.2 (by exact_mod_cast ENNReal.natCast_ne_top (n + 1))
    exact lt_of_lt_of_le hpos hn

section Measurable

variable [MeasurableSpace X]

/-- Closed upper level sets of a measurable function `X → ℝ≥0∞` are measurable. -/
@[measurability]
theorem measurableSet_sugenoLevelSet {f : X → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) :
    MeasurableSet (sugenoLevelSet f c) := by
  rw [sugenoLevelSet_def]
  exact hf measurableSet_Ici

/-- Strict upper level sets of a measurable function `X → ℝ≥0∞` are measurable. -/
@[measurability]
theorem measurableSet_sugenoStrictLevelSet {f : X → ℝ≥0∞} (hf : Measurable f) (c : ℝ≥0∞) :
    MeasurableSet (sugenoStrictLevelSet f c) := by
  rw [sugenoStrictLevelSet_def]
  exact hf measurableSet_Ioi

end Measurable

end LevelSets

/-! ### Section 2: The Sugeno fuzzy integral and basic properties -/

namespace FuzzyMeasure

section Basic

variable {X : Type*} [MeasurableSpace X]

/-- The Sugeno fuzzy integral of `f : X → ℝ≥0∞` over `P : Set X` with respect to a fuzzy measure
`μ : FuzzyMeasure X`. -/
def sugenoIntegral (μ : FuzzyMeasure X) (P : Set X) (f : X → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ c : ℝ≥0∞, min c (μ (P ∩ sugenoLevelSet f c))

/-- Definitional unfolding of `MeasureTheory.FuzzyMeasure.sugenoIntegral`. -/
theorem sugenoIntegral_def (μ : FuzzyMeasure X) (P : Set X) (f : X → ℝ≥0∞) :
    sugenoIntegral μ P f = ⨆ c : ℝ≥0∞, min c (μ (P ∩ sugenoLevelSet f c)) := by
  rw [sugenoIntegral]

/-- Lower bound on `MeasureTheory.FuzzyMeasure.sugenoIntegral` from any threshold `c`. -/
theorem le_sugenoIntegral (μ : FuzzyMeasure X) (P : Set X) (f : X → ℝ≥0∞) (c : ℝ≥0∞) :
    min c (μ (P ∩ sugenoLevelSet f c)) ≤ sugenoIntegral μ P f := by
  rw [sugenoIntegral_def]
  exact le_iSup (fun c ↦ min c (μ (P ∩ sugenoLevelSet f c))) c

private lemma exists_lt_sugenoLevelSet_of_lt_sugenoIntegral (μ : FuzzyMeasure X) (P : Set X)
    (f : X → ℝ≥0∞) {r : ℝ≥0∞} (hr : r < sugenoIntegral μ P f) :
    ∃ c : ℝ≥0∞, r < c ∧ r < μ (P ∩ sugenoLevelSet f c) := by
  rw [sugenoIntegral_def, lt_iSup_iff] at hr
  obtain ⟨c, hc⟩ := hr
  exact ⟨c, lt_of_lt_of_le hc (min_le_left _ _), lt_of_lt_of_le hc (min_le_right _ _)⟩

private lemma le_measure_inter_sugenoLevelSet_of_lt_sugenoIntegral (μ : FuzzyMeasure X)
    {P : Set X} (hP : MeasurableSet P) {f : X → ℝ≥0∞} (hf : Measurable f) {α : ℝ≥0∞}
    (hα : α < sugenoIntegral μ P f) : α ≤ μ (P ∩ sugenoLevelSet f α) := by
  obtain ⟨c, hαc, hαμ⟩ := exists_lt_sugenoLevelSet_of_lt_sugenoIntegral μ P f hα
  exact hαμ.le.trans (μ.measure_mono (hP.inter (measurableSet_sugenoLevelSet hf c))
    (hP.inter (measurableSet_sugenoLevelSet hf α))
    (Set.inter_subset_inter_right P (sugenoLevelSet_antitone f hαc.le)))

/-- If `a ≤ c` and `a ≤ μ (P ∩ sugenoLevelSet f c)`, then `a ≤ sugenoIntegral μ P f`. -/
theorem le_sugenoIntegral_of_le (μ : FuzzyMeasure X) (P : Set X) (f : X → ℝ≥0∞)
    {a c : ℝ≥0∞} (hac : a ≤ c) (haμ : a ≤ μ (P ∩ sugenoLevelSet f c)) :
    a ≤ sugenoIntegral μ P f :=
  (le_min hac haμ).trans (le_sugenoIntegral μ P f c)

/-- Upper bound on `MeasureTheory.FuzzyMeasure.sugenoIntegral` from a uniform bound over all
thresholds. -/
theorem sugenoIntegral_le (μ : FuzzyMeasure X) (P : Set X) (f : X → ℝ≥0∞) {b : ℝ≥0∞}
    (h : ∀ c : ℝ≥0∞, min c (μ (P ∩ sugenoLevelSet f c)) ≤ b) :
    sugenoIntegral μ P f ≤ b := by
  rw [sugenoIntegral_def]
  exact iSup_le h

/-- The Sugeno integral over a measurable set `P` of a measurable function is bounded above by
`μ P`. -/
theorem sugenoIntegral_le_measure (μ : FuzzyMeasure X) {P : Set X} (hP : MeasurableSet P)
    {f : X → ℝ≥0∞} (hf : Measurable f) : sugenoIntegral μ P f ≤ μ P :=
  sugenoIntegral_le μ P f fun c ↦
    (min_le_right _ _).trans
      (μ.measure_mono (hP.inter (measurableSet_sugenoLevelSet hf c)) hP Set.inter_subset_left)

/-- The Sugeno integral over the empty set vanishes. -/
@[simp, grind =]
theorem sugenoIntegral_empty (μ : FuzzyMeasure X) (f : X → ℝ≥0∞) :
    sugenoIntegral μ ∅ f = 0 := by
  refine le_antisymm (sugenoIntegral_le μ ∅ f fun c ↦ ?_) _root_.zero_le
  simp

/-- Expression for the Sugeno integral over `Set.univ`. -/
theorem sugenoIntegral_univ (μ : FuzzyMeasure X) (f : X → ℝ≥0∞) :
    sugenoIntegral μ Set.univ f = ⨆ c : ℝ≥0∞, min c (μ (sugenoLevelSet f c)) := by
  rw [sugenoIntegral_def]
  simp only [Set.univ_inter]

/-- Two functions agreeing on `P` have the same Sugeno integral over `P`. -/
theorem sugenoIntegral_congr (μ : FuzzyMeasure X) {P : Set X} {f₁ f₂ : X → ℝ≥0∞}
    (h : ∀ a ∈ P, f₁ a = f₂ a) : sugenoIntegral μ P f₁ = sugenoIntegral μ P f₂ := by
  rw [sugenoIntegral_def, sugenoIntegral_def]
  refine iSup_congr fun c ↦ ?_
  have hset : P ∩ sugenoLevelSet f₁ c = P ∩ sugenoLevelSet f₂ c := by
    ext a
    simp only [mem_inter_iff, mem_sugenoLevelSet]
    exact and_congr_right fun ha ↦ by rw [h a ha]
  rw [hset]

/-- Equivalent expression of `MeasureTheory.FuzzyMeasure.sugenoIntegral` using strict upper level
sets. -/
theorem sugenoIntegral_eq_iSup_strictLevelSet (μ : FuzzyMeasure X) {P : Set X}
    (hP : MeasurableSet P) {f : X → ℝ≥0∞} (hf : Measurable f) :
    sugenoIntegral μ P f = ⨆ c : ℝ≥0∞, min c (μ (P ∩ sugenoStrictLevelSet f c)) := by
  refine le_antisymm ?_ ?_
  · refine sugenoIntegral_le μ P f fun c ↦ ?_
    by_contra! hlt
    obtain ⟨r, hr_sup, hr_min⟩ := exists_between hlt
    have hrc : r < c := lt_of_lt_of_le hr_min (min_le_left _ _)
    have hrμ : r < μ (P ∩ sugenoLevelSet f c) := lt_of_lt_of_le hr_min (min_le_right _ _)
    have hsub : P ∩ sugenoLevelSet f c ⊆ P ∩ sugenoStrictLevelSet f r :=
      Set.inter_subset_inter_right P (sugenoLevelSet_subset_sugenoStrictLevelSet_of_lt f hrc)
    have hle : μ (P ∩ sugenoLevelSet f c) ≤ μ (P ∩ sugenoStrictLevelSet f r) :=
      μ.measure_mono (hP.inter (measurableSet_sugenoLevelSet hf c))
        (hP.inter (measurableSet_sugenoStrictLevelSet hf r)) hsub
    have hmin : r ≤ min r (μ (P ∩ sugenoStrictLevelSet f r)) :=
      le_min le_rfl (hrμ.le.trans hle)
    have hsup := le_iSup (fun d ↦ min d (μ (P ∩ sugenoStrictLevelSet f d))) r
    exact not_le_of_gt hr_sup (hmin.trans hsup)
  · refine iSup_le fun c ↦ ?_
    have hle : μ (P ∩ sugenoStrictLevelSet f c) ≤ μ (P ∩ sugenoLevelSet f c) :=
      μ.measure_mono (hP.inter (measurableSet_sugenoStrictLevelSet hf c))
        (hP.inter (measurableSet_sugenoLevelSet hf c))
        (Set.inter_subset_inter_right P (sugenoStrictLevelSet_subset_sugenoLevelSet f c))
    exact (min_le_min_left c hle).trans (le_sugenoIntegral μ P f c)

end Basic

/-! ### Section 3: Sugeno integral calculus rules and sharpness witnesses -/

section CalculusRules

variable {X : Type*} [MeasurableSpace X]

/-- **Rule 1**: If `μ P = 0`, then the Sugeno integral of any measurable function over `P` is
`0`. -/
theorem sugenoIntegral_eq_zero_of_measure_eq_zero (μ : FuzzyMeasure X) {P : Set X}
    (hP : MeasurableSet P) {f : X → ℝ≥0∞} (hf : Measurable f) (hμP : μ P = 0) :
    sugenoIntegral μ P f = 0 :=
  le_antisymm ((sugenoIntegral_le_measure μ hP hf).trans hμP.le) _root_.zero_le

/-- **Rule 2**: If the Sugeno integral of a measurable function `f` over a measurable set `P` is
`0`, then `μ (P ∩ {0 < f}) = 0`. -/
theorem measure_inter_pos_eq_zero_of_sugenoIntegral_eq_zero (μ : FuzzyMeasure X) {P : Set X}
    (hP : MeasurableSet P) {f : X → ℝ≥0∞} (hf : Measurable f)
    (hI : sugenoIntegral μ P f = 0) : μ (P ∩ sugenoStrictLevelSet f 0) = 0 := by
  let A : ℕ → Set X := fun n ↦ P ∩ sugenoLevelSet f (((n : ℝ≥0∞) + 1)⁻¹)
  have hAm : ∀ n, MeasurableSet (A n) := fun n ↦
    hP.inter (measurableSet_sugenoLevelSet hf (((n : ℝ≥0∞) + 1)⁻¹))
  have hAmono : Monotone A := fun m n hmn ↦ by
    refine Set.inter_subset_inter_right P (sugenoLevelSet_antitone f ?_)
    exact ENNReal.inv_le_inv.2 (add_le_add_left (Nat.cast_le.2 hmn) 1)
  have hU : (⋃ n, A n) = P ∩ sugenoStrictLevelSet f 0 := by
    rw [sugenoStrictLevelSet_zero_eq_iUnion, Set.inter_iUnion]
  have ht := μ.tendsto_iUnion hAm hAmono
  rw [hU] at ht
  have hzero : ∀ n, μ (A n) = 0 := fun n ↦ by
    have hle := le_sugenoIntegral μ P f (((n : ℝ≥0∞) + 1)⁻¹)
    rw [hI, le_zero_iff] at hle
    have hpos : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.inv_pos.2 (by exact_mod_cast ENNReal.natCast_ne_top (n + 1))
    rcases le_total (((n : ℝ≥0∞) + 1)⁻¹) (μ (A n)) with h | h
    · have hc0 : ((n : ℝ≥0∞) + 1)⁻¹ = 0 := by rwa [min_eq_left h] at hle
      exact absurd hc0 hpos.ne'
    · rwa [min_eq_right h] at hle
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n ↦ (hzero n).symm)

/-- Characterization of vanishing of the Sugeno integral of a measurable function over a
measurable set. -/
theorem sugenoIntegral_eq_zero_iff (μ : FuzzyMeasure X) {P : Set X} (hP : MeasurableSet P)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    sugenoIntegral μ P f = 0 ↔ μ (P ∩ sugenoStrictLevelSet f 0) = 0 := by
  refine ⟨measure_inter_pos_eq_zero_of_sugenoIntegral_eq_zero μ hP hf, fun h0 ↦ ?_⟩
  refine le_antisymm (sugenoIntegral_le μ P f fun c ↦ ?_) _root_.zero_le
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hsub : P ∩ sugenoLevelSet f c ⊆ P ∩ sugenoStrictLevelSet f 0 :=
      Set.inter_subset_inter_right P
        (sugenoLevelSet_subset_sugenoStrictLevelSet_of_lt f (pos_iff_ne_zero.2 hc))
    have hμc : μ (P ∩ sugenoLevelSet f c) = 0 :=
      μ.measure_mono_null (hP.inter (measurableSet_sugenoLevelSet hf c))
        (hP.inter (measurableSet_sugenoStrictLevelSet hf 0)) hsub h0
    simp [hμc]

/-- **Rule 3**: Monotonicity of the Sugeno integral in the integrand. -/
@[gcongr]
theorem sugenoIntegral_mono_fun (μ : FuzzyMeasure X) {P : Set X} (hP : MeasurableSet P)
    {f₁ f₂ : X → ℝ≥0∞} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) (h : f₁ ≤ f₂) :
    sugenoIntegral μ P f₁ ≤ sugenoIntegral μ P f₂ :=
  sugenoIntegral_le μ P f₁ fun c ↦
    (min_le_min_left c
      (μ.measure_mono (hP.inter (measurableSet_sugenoLevelSet hf₁ c))
        (hP.inter (measurableSet_sugenoLevelSet hf₂ c))
        (Set.inter_subset_inter_right P (sugenoLevelSet_mono_fun h c)))).trans
      (le_sugenoIntegral μ P f₂ c)

/-- **Rule 4**: Reduction of the Sugeno integral over `P` to the integral of `P.indicator f` over
`Set.univ`. -/
theorem sugenoIntegral_eq_univ_indicator (μ : FuzzyMeasure X) (P : Set X) (f : X → ℝ≥0∞) :
    sugenoIntegral μ P f = sugenoIntegral μ Set.univ (P.indicator f) := by
  rw [sugenoIntegral_def, sugenoIntegral_def]
  refine iSup_congr fun c ↦ ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [Set.univ_inter, sugenoLevelSet_indicator P f (pos_iff_ne_zero.2 hc)]

/-- **Rule 5**: Evaluation of the Sugeno integral of a constant function. -/
@[simp]
theorem sugenoIntegral_const (μ : FuzzyMeasure X) (P : Set X) (m : ℝ≥0∞) :
    sugenoIntegral μ P (fun _ ↦ m) = min m (μ P) := by
  refine le_antisymm (sugenoIntegral_le μ P (fun _ ↦ m) fun c ↦ ?_) ?_
  · rcases le_or_gt c m with hcm | hmc
    · rw [sugenoLevelSet_const_of_le hcm, Set.inter_univ]
      exact min_le_min_right (μ P) hcm
    · rw [sugenoLevelSet_const_of_lt hmc, Set.inter_empty, μ.measure_empty, min_zero]
      exact _root_.zero_le
  · have hle := le_sugenoIntegral μ P (fun _ ↦ m) m
    rwa [sugenoLevelSet_const_of_le le_rfl, Set.inter_univ] at hle

/-- The Sugeno integral of the zero function vanishes. -/
theorem sugenoIntegral_zero (μ : FuzzyMeasure X) (P : Set X) :
    sugenoIntegral μ P (0 : X → ℝ≥0∞) = 0 := by
  change sugenoIntegral μ P (fun _ ↦ 0) = 0
  simp

/-- Evaluation of the Sugeno integral of an indicator constant function. -/
theorem sugenoIntegral_indicator_const (μ : FuzzyMeasure X) (P : Set X) (m : ℝ≥0∞) :
    sugenoIntegral μ Set.univ (P.indicator fun _ ↦ m) = min m (μ P) := by
  rw [← sugenoIntegral_eq_univ_indicator, sugenoIntegral_const]

/-- **Rule 6**: Subadditivity of the Sugeno integral under adding a constant. -/
theorem sugenoIntegral_add_const_le (μ : FuzzyMeasure X) {P : Set X} (hP : MeasurableSet P)
    {f : X → ℝ≥0∞} (hf : Measurable f) (m : ℝ≥0∞) :
    sugenoIntegral μ P (fun a ↦ f a + m) ≤
      sugenoIntegral μ P f + sugenoIntegral μ P (fun _ ↦ m) := by
  rw [sugenoIntegral_const]
  refine sugenoIntegral_le μ P (fun a ↦ f a + m) fun c ↦ ?_
  rw [sugenoLevelSet_add_const]
  have hM : μ (P ∩ sugenoLevelSet f (c - m)) ≤ μ P :=
    μ.measure_mono (hP.inter (measurableSet_sugenoLevelSet hf (c - m))) hP Set.inter_subset_left
  rcases le_or_gt c m with hcm | hmc
  · exact (min_le_min hcm hM).trans le_add_self
  · rcases le_or_gt (μ (P ∩ sugenoLevelSet f (c - m))) m with hMm | hmM
    · exact ((min_le_right _ _).trans (le_min hMm hM)).trans le_add_self
    · have hmP : min m (μ P) = m := min_eq_left (hmM.le.trans hM)
      have hc : (c - m) + m = c := tsub_add_cancel_of_le hmc.le
      rw [hmP]
      rcases le_or_gt (μ (P ∩ sugenoLevelSet f (c - m))) (c - m) with hMc | hcM
      · exact (min_le_right _ _).trans
          ((le_min hMc le_rfl).trans ((le_sugenoIntegral μ P f (c - m)).trans le_self_add))
      · exact (min_le_left _ _).trans
          (hc.symm.trans_le (add_le_add
            ((le_min le_rfl hcM.le).trans (le_sugenoIntegral μ P f (c - m))) le_rfl))

/-- **Rule 7**: Monotonicity of the Sugeno integral in the domain of integration. -/
@[gcongr]
theorem sugenoIntegral_mono_set (μ : FuzzyMeasure X) {P Q : Set X} (hP : MeasurableSet P)
    (hQ : MeasurableSet Q) (hQP : Q ⊆ P) {f : X → ℝ≥0∞} (hf : Measurable f) :
    sugenoIntegral μ Q f ≤ sugenoIntegral μ P f :=
  sugenoIntegral_le μ Q f fun c ↦
    (min_le_min_left c
      (μ.measure_mono (hQ.inter (measurableSet_sugenoLevelSet hf c))
        (hP.inter (measurableSet_sugenoLevelSet hf c))
        (Set.inter_subset_inter_left (sugenoLevelSet f c) hQP))).trans
      (le_sugenoIntegral μ P f c)

/-- **Rule 8**: Sub-distributivity of the Sugeno integral over pointwise suprema of functions. -/
theorem sup_sugenoIntegral_le (μ : FuzzyMeasure X) {P : Set X} (hP : MeasurableSet P)
    {f₁ f₂ : X → ℝ≥0∞} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    sugenoIntegral μ P f₁ ⊔ sugenoIntegral μ P f₂ ≤ sugenoIntegral μ P (f₁ ⊔ f₂) :=
  sup_le (sugenoIntegral_mono_fun μ hP hf₁ (hf₁.sup hf₂) le_sup_left)
    (sugenoIntegral_mono_fun μ hP hf₂ (hf₁.sup hf₂) le_sup_right)

/-- **Rule 9**: Super-distributivity of the Sugeno integral over pointwise infima of functions. -/
theorem sugenoIntegral_inf_le (μ : FuzzyMeasure X) {P : Set X} (hP : MeasurableSet P)
    {f₁ f₂ : X → ℝ≥0∞} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    sugenoIntegral μ P (f₁ ⊓ f₂) ≤ sugenoIntegral μ P f₁ ⊓ sugenoIntegral μ P f₂ :=
  le_inf (sugenoIntegral_mono_fun μ hP (hf₁.inf hf₂) hf₁ inf_le_left)
    (sugenoIntegral_mono_fun μ hP (hf₁.inf hf₂) hf₂ inf_le_right)

/-- **Rule 10**: Monotonicity bound for the Sugeno integral over a binary union of sets. -/
theorem sup_sugenoIntegral_le_union (μ : FuzzyMeasure X) {P Q : Set X} (hP : MeasurableSet P)
    (hQ : MeasurableSet Q) {f : X → ℝ≥0∞} (hf : Measurable f) :
    sugenoIntegral μ P f ⊔ sugenoIntegral μ Q f ≤ sugenoIntegral μ (P ∪ Q) f :=
  sup_le (sugenoIntegral_mono_set μ (hP.union hQ) hP Set.subset_union_left hf)
    (sugenoIntegral_mono_set μ (hP.union hQ) hQ Set.subset_union_right hf)

/-- **Rule 11**: Monotonicity bound for the Sugeno integral over a binary intersection of sets. -/
theorem sugenoIntegral_inter_le (μ : FuzzyMeasure X) {P Q : Set X} (hP : MeasurableSet P)
    (hQ : MeasurableSet Q) {f : X → ℝ≥0∞} (hf : Measurable f) :
    sugenoIntegral μ (P ∩ Q) f ≤ sugenoIntegral μ P f ⊓ sugenoIntegral μ Q f :=
  le_inf (sugenoIntegral_mono_set μ hP (hP.inter hQ) Set.inter_subset_left hf)
    (sugenoIntegral_mono_set μ hQ (hP.inter hQ) Set.inter_subset_right hf)

/-- The Sugeno integral commutes with taking pointwise minima with a constant `m`. -/
theorem sugenoIntegral_min_const (μ : FuzzyMeasure X) {P : Set X} (hP : MeasurableSet P)
    {f : X → ℝ≥0∞} (hf : Measurable f) (m : ℝ≥0∞) :
    sugenoIntegral μ P (fun a ↦ min m (f a)) = min m (sugenoIntegral μ P f) := by
  refine le_antisymm ?_ ?_
  · refine sugenoIntegral_le μ P (fun a ↦ min m (f a)) fun c ↦ ?_
    rcases le_or_gt c m with hcm | hmc
    · have hset : sugenoLevelSet (fun a ↦ min m (f a)) c = sugenoLevelSet f c := by
        ext a
        simp [hcm]
      rw [hset]
      exact le_min ((min_le_left _ _).trans hcm) (le_sugenoIntegral μ P f c)
    · have hset : sugenoLevelSet (fun a ↦ min m (f a)) c = ∅ := by
        ext a
        simp [hmc.not_ge]
      rw [hset, Set.inter_empty, μ.measure_empty, min_zero]
      exact _root_.zero_le
  · by_contra! hlt
    obtain ⟨r, hr_int, hr_min⟩ := exists_between hlt
    have hrm : r < m := lt_of_lt_of_le hr_min (min_le_left _ _)
    obtain ⟨c, hrc, hrμ⟩ := exists_lt_sugenoLevelSet_of_lt_sugenoIntegral μ P f
      (lt_of_lt_of_le hr_min (min_le_right _ _))
    let d : ℝ≥0∞ := min c m
    have hrd : r < d := lt_min hrc hrm
    have hdm : d ≤ m := min_le_right c m
    have hdc : d ≤ c := min_le_left c m
    have hset : sugenoLevelSet f d = sugenoLevelSet (fun a ↦ min m (f a)) d := by
      ext a
      simp [hdm]
    have hsub : P ∩ sugenoLevelSet f c ⊆ P ∩ sugenoLevelSet (fun a ↦ min m (f a)) d := by
      rw [← hset]
      exact Set.inter_subset_inter_right P (sugenoLevelSet_antitone f hdc)
    have hμ_le : μ (P ∩ sugenoLevelSet f c) ≤
        μ (P ∩ sugenoLevelSet (fun a ↦ min m (f a)) d) :=
      μ.measure_mono (hP.inter (measurableSet_sugenoLevelSet hf c))
        (hP.inter (measurableSet_sugenoLevelSet (measurable_const.inf hf) d)) hsub
    have hbound := le_sugenoIntegral μ P (fun a ↦ min m (f a)) d
    exact not_le_of_gt hr_int ((le_min hrd.le (hrμ.le.trans hμ_le)).trans hbound)

/-- The Sugeno integral commutes with taking pointwise maxima with a constant `m`, shifting the
lower bound to `min m (μ P)`. -/
theorem sugenoIntegral_max_const (μ : FuzzyMeasure X) {P : Set X} (hP : MeasurableSet P)
    {f : X → ℝ≥0∞} (hf : Measurable f) (m : ℝ≥0∞) :
    sugenoIntegral μ P (fun a ↦ max m (f a)) = max (min m (μ P)) (sugenoIntegral μ P f) := by
  refine le_antisymm ?_ ?_
  · refine sugenoIntegral_le μ P (fun a ↦ max m (f a)) fun c ↦ ?_
    rcases le_or_gt c m with hcm | hmc
    · have hsub : P ∩ sugenoLevelSet (fun a ↦ max m (f a)) c ⊆ P := Set.inter_subset_left
      have hle := μ.measure_mono
        (hP.inter (measurableSet_sugenoLevelSet (measurable_const.sup hf) c)) hP hsub
      exact (min_le_min hcm hle).trans (le_max_left _ _)
    · have hset : sugenoLevelSet (fun a ↦ max m (f a)) c = sugenoLevelSet f c := by
        ext a
        simp [hmc.not_ge]
      rw [hset]
      exact (le_sugenoIntegral μ P f c).trans (le_max_right _ _)
  · refine max_le ?_ ?_
    · rw [← sugenoIntegral_const μ P m]
      exact sugenoIntegral_mono_fun μ hP measurable_const (measurable_const.sup hf)
        fun _ ↦ le_max_left _ _
    · exact sugenoIntegral_mono_fun μ hP hf (measurable_const.sup hf) fun _ ↦ le_max_right _ _

section Sharpness

private noncomputable def boolUniformMeasure : @Measure Bool ⊤ :=
  (2⁻¹ : ℝ≥0∞) • Measure.count

private noncomputable def boolUniformFuzzy : @FuzzyMeasure Bool ⊤ :=
  @ofMeasure Bool ⊤ boolUniformMeasure

private lemma boolUniformFuzzy_univ : boolUniformFuzzy Set.univ = 1 := by
  rw [boolUniformFuzzy, @ofMeasure_apply Bool ⊤, boolUniformMeasure]
  simp only [smul_apply, smul_eq_mul]
  rw [@Measure.count_apply Bool ⊤ _ MeasurableSet.of_discrete, Set.encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_bool]
  norm_num [ENNReal.inv_mul_cancel]

private lemma boolUniformFuzzy_singleton (b : Bool) : boolUniformFuzzy {b} = 2⁻¹ := by
  rw [boolUniformFuzzy, @ofMeasure_apply Bool ⊤, boolUniformMeasure]
  simp only [smul_apply, smul_eq_mul]
  rw [@Measure.count_apply Bool ⊤ _ MeasurableSet.of_discrete, Set.encard_singleton]
  simp

private lemma sugenoIntegral_boolUniformFuzzy_singleton (b : Bool) :
    @sugenoIntegral Bool ⊤ boolUniformFuzzy Set.univ
      (({b} : Set Bool).indicator (fun _ ↦ 1)) = 2⁻¹ := by
  rw [@sugenoIntegral_indicator_const Bool ⊤ boolUniformFuzzy {b} 1,
    boolUniformFuzzy_singleton]
  exact min_eq_right (ENNReal.inv_le_one.2 (by norm_num))

private lemma isRegular_boolUniformFuzzy :
    @IsRegular Bool ⊤ boolUniformFuzzy := by
  rw [@isRegular_iff Bool ⊤]
  exact boolUniformFuzzy_univ

/-- Sharpness of scalar homogeneity: the Sugeno integral of the constant `2` against a regular
fuzzy measure is `1`, whereas `2 * μ univ = 2`. -/
theorem exists_sugenoIntegral_const_ne_mul :
    ∃ (X : Type) (m : MeasurableSpace X) (μ : @FuzzyMeasure X m) (P : Set X) (c : ℝ≥0∞),
      MeasurableSet P ∧ @IsRegular X m μ ∧
        @sugenoIntegral X m μ P (fun _ ↦ c) ≠ c * μ P := by
  refine ⟨Bool, ⊤, dirac true, Set.univ, 2, MeasurableSet.of_discrete,
    @isRegular_dirac Bool ⊤ true, ?_⟩
  rw [@sugenoIntegral_const Bool ⊤, @isRegular_iff.1 (@isRegular_dirac Bool ⊤ true)]
  norm_num

/-- Sharpness of Rule 8 (`MeasureTheory.FuzzyMeasure.sup_sugenoIntegral_le`): `sugenoIntegral`
does not in general preserve binary suprema of functions. -/
theorem exists_sugenoIntegral_sup_ne_sup :
    ∃ (X : Type) (m : MeasurableSpace X) (μ : @FuzzyMeasure X m) (P : Set X)
      (f₁ f₂ : X → ℝ≥0∞), MeasurableSet P ∧ @Measurable X ℝ≥0∞ m _ f₁ ∧
      @Measurable X ℝ≥0∞ m _ f₂ ∧ @IsRegular X m μ ∧
      @sugenoIntegral X m μ P (f₁ ⊔ f₂) ≠
        @sugenoIntegral X m μ P f₁ ⊔ @sugenoIntegral X m μ P f₂ := by
  let f₁ : Bool → ℝ≥0∞ := ({true} : Set Bool).indicator (fun _ ↦ 1)
  let f₂ : Bool → ℝ≥0∞ := ({false} : Set Bool).indicator (fun _ ↦ 1)
  refine ⟨Bool, ⊤, boolUniformFuzzy, Set.univ, f₁, f₂, MeasurableSet.of_discrete,
    Measurable.of_discrete, Measurable.of_discrete, isRegular_boolUniformFuzzy, ?_⟩
  have hsup : f₁ ⊔ f₂ = fun _ ↦ (1 : ℝ≥0∞) := by
    ext b
    cases b <;> simp [f₁, f₂]
  have hI1 : @sugenoIntegral Bool ⊤ boolUniformFuzzy Set.univ f₁ = 2⁻¹ :=
    sugenoIntegral_boolUniformFuzzy_singleton true
  have hI2 : @sugenoIntegral Bool ⊤ boolUniformFuzzy Set.univ f₂ = 2⁻¹ :=
    sugenoIntegral_boolUniformFuzzy_singleton false
  rw [hsup, @sugenoIntegral_const Bool ⊤, boolUniformFuzzy_univ, hI1, hI2]
  simp only [min_self, sup_idem]
  intro h
  have hr := congr_arg ENNReal.toReal h
  simp at hr

/-- Sharpness of Rule 9 (`MeasureTheory.FuzzyMeasure.sugenoIntegral_inf_le`): `sugenoIntegral`
does not in general preserve binary infima of functions. -/
theorem exists_sugenoIntegral_inf_ne_inf :
    ∃ (X : Type) (m : MeasurableSpace X) (μ : @FuzzyMeasure X m) (P : Set X)
      (f₁ f₂ : X → ℝ≥0∞), MeasurableSet P ∧ @Measurable X ℝ≥0∞ m _ f₁ ∧
      @Measurable X ℝ≥0∞ m _ f₂ ∧ @IsRegular X m μ ∧
      @sugenoIntegral X m μ P (f₁ ⊓ f₂) ≠
        @sugenoIntegral X m μ P f₁ ⊓ @sugenoIntegral X m μ P f₂ := by
  let f₁ : Bool → ℝ≥0∞ := ({true} : Set Bool).indicator (fun _ ↦ 1)
  let f₂ : Bool → ℝ≥0∞ := ({false} : Set Bool).indicator (fun _ ↦ 1)
  refine ⟨Bool, ⊤, boolUniformFuzzy, Set.univ, f₁, f₂, MeasurableSet.of_discrete,
    Measurable.of_discrete, Measurable.of_discrete, isRegular_boolUniformFuzzy, ?_⟩
  have hinf : f₁ ⊓ f₂ = 0 := by
    ext b
    cases b <;> simp [f₁, f₂]
  have hI1 : @sugenoIntegral Bool ⊤ boolUniformFuzzy Set.univ f₁ = 2⁻¹ :=
    sugenoIntegral_boolUniformFuzzy_singleton true
  have hI2 : @sugenoIntegral Bool ⊤ boolUniformFuzzy Set.univ f₂ = 2⁻¹ :=
    sugenoIntegral_boolUniformFuzzy_singleton false
  rw [hinf, @sugenoIntegral_zero Bool ⊤, hI1, hI2]
  simp only [inf_idem]
  intro h
  have hr := congr_arg ENNReal.toReal h
  simp at hr

end Sharpness

end CalculusRules

/-! ### Section 4: Lebesgue transformation, convergence, and pushforwards -/

section TransformationAndConvergence

variable {X : Type*} [MeasurableSpace X]

private lemma volume_restrict_Ici_Icc_toReal {r : ℝ≥0∞} (hr : r ≠ ⊤) :
    (volume.restrict (Set.Ici (0 : ℝ))) (Set.Icc 0 r.toReal) = r := by
  rw [Measure.restrict_apply measurableSet_Icc]
  have hinter : Set.Icc (0 : ℝ) r.toReal ∩ Set.Ici 0 = Set.Icc 0 r.toReal := by
    ext y
    simp [and_comm]
  rw [hinter, Real.volume_Icc, sub_zero, ENNReal.ofReal_toReal hr]

/-- The level-measure profile `t ↦ μ (P ∩ sugenoLevelSet f (ENNReal.ofReal t))` is antitone. -/
theorem antitone_measure_inter_sugenoLevelSet_ofReal (μ : FuzzyMeasure X) {P : Set X}
    (hP : MeasurableSet P) {f : X → ℝ≥0∞} (hf : Measurable f) :
    Antitone fun t : ℝ ↦ μ (P ∩ sugenoLevelSet f (ENNReal.ofReal t)) := by
  intro t₁ t₂ ht
  refine μ.measure_mono (hP.inter (measurableSet_sugenoLevelSet hf _))
    (hP.inter (measurableSet_sugenoLevelSet hf _)) ?_
  exact Set.inter_subset_inter_right P (sugenoLevelSet_antitone f (ENNReal.ofReal_le_ofReal ht))

/-- The level-measure profile `t ↦ μ (P ∩ sugenoLevelSet f (ENNReal.ofReal t))` is Borel
measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_measure_inter_sugenoLevelSet_ofReal (μ : FuzzyMeasure X) {P : Set X}
    (hP : MeasurableSet P) {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun t : ℝ ↦ μ (P ∩ sugenoLevelSet f (ENNReal.ofReal t)) :=
  (antitone_measure_inter_sugenoLevelSet_ofReal μ hP hf).measurable

/-- **Lebesgue-measure transformation theorem**: the Sugeno integral of `f` over `P` equals the
Sugeno integral over `[0, ∞)` of the antitone distribution function
`t ↦ μ (P ∩ {ENNReal.ofReal t ≤ f})` with respect to Lebesgue measure restricted to `[0, ∞)`. -/
theorem sugenoIntegral_lebesgueTransform (μ : FuzzyMeasure X) {P : Set X} (hP : MeasurableSet P)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    sugenoIntegral μ P f =
      sugenoIntegral (ofMeasure (volume.restrict (Set.Ici (0 : ℝ))))
        (Set.Ici 0) (fun t ↦ μ (P ∩ sugenoLevelSet f (ENNReal.ofReal t))) := by
  let g : ℝ → ℝ≥0∞ := fun t ↦ μ (P ∩ sugenoLevelSet f (ENNReal.ofReal t))
  let ν : FuzzyMeasure ℝ := ofMeasure (volume.restrict (Set.Ici (0 : ℝ)))
  refine le_antisymm ?_ ?_
  -- Step 1: bound the left-hand Sugeno integral by the transformed right-hand integral.
  · refine sugenoIntegral_le μ P f fun c ↦ ?_
    let L : ℝ≥0∞ := min c (μ (P ∩ sugenoLevelSet f c))
    refine le_trans (le_min le_rfl ?_) (le_sugenoIntegral ν (Set.Ici 0) g L)
    rw [ofMeasure_apply]
    rcases eq_or_ne c ⊤ with rfl | hc_top
    · have hsub : Set.Ici (0 : ℝ) ⊆ Set.Ici 0 ∩ sugenoLevelSet g L := by
        intro t ht
        refine ⟨ht, (mem_sugenoLevelSet g L t).2 (le_trans (min_le_right _ _) ?_)⟩
        exact μ.measure_mono (hP.inter (measurableSet_sugenoLevelSet hf ⊤))
          (hP.inter (measurableSet_sugenoLevelSet hf (ENNReal.ofReal t)))
          (Set.inter_subset_inter_right P (sugenoLevelSet_antitone f le_top))
      have hvol : (volume.restrict (Set.Ici (0 : ℝ))) (Set.Ici 0) = ⊤ := by
        rw [Measure.restrict_apply measurableSet_Ici, Set.inter_self, Real.volume_Ici]
      exact (le_top.trans_eq hvol.symm).trans (MeasureTheory.measure_mono hsub)
    · have hsub : Set.Icc (0 : ℝ) c.toReal ⊆ Set.Ici 0 ∩ sugenoLevelSet g L := by
        intro t ht
        refine ⟨ht.1, (mem_sugenoLevelSet g L t).2 (le_trans (min_le_right _ _) ?_)⟩
        have htc : ENNReal.ofReal t ≤ c := by
          simpa [ENNReal.ofReal_toReal hc_top] using ENNReal.ofReal_le_ofReal ht.2
        exact μ.measure_mono (hP.inter (measurableSet_sugenoLevelSet hf c))
          (hP.inter (measurableSet_sugenoLevelSet hf (ENNReal.ofReal t)))
          (Set.inter_subset_inter_right P (sugenoLevelSet_antitone f htc))
      exact (min_le_left _ _).trans
        ((volume_restrict_Ici_Icc_toReal hc_top).symm.trans_le (MeasureTheory.measure_mono hsub))
  -- Step 2: prove the reverse inequality by threshold approximation on `[0, ∞)`.
  · refine sugenoIntegral_le ν (Set.Ici 0) g fun α ↦ ?_
    by_contra! hlt
    obtain ⟨r, hr_sup, hr_min⟩ := exists_between hlt
    have hrα : r < α := lt_of_lt_of_le hr_min (min_le_left _ _)
    have hr_vol : r < (volume.restrict (Set.Ici (0 : ℝ))) (Set.Ici 0 ∩ sugenoLevelSet g α) := by
      simpa [ν, ofMeasure_apply] using lt_of_lt_of_le hr_min (min_le_right _ _)
    have hr_top : r ≠ ⊤ := ne_top_of_lt hr_min
    let t : ℝ := r.toReal
    have hex : ∃ x ∈ Set.Ici (0 : ℝ) ∩ sugenoLevelSet g α, t ≤ x := by
      by_contra! hno
      have hsub : Set.Ici (0 : ℝ) ∩ sugenoLevelSet g α ⊆ Set.Icc 0 t :=
        fun x hx ↦ ⟨hx.1, (hno x hx).le⟩
      have hle := MeasureTheory.measure_mono (μ := volume.restrict (Set.Ici (0 : ℝ))) hsub
      exact not_le_of_gt hr_vol (hle.trans_eq (volume_restrict_Ici_Icc_toReal hr_top))
    obtain ⟨x, hx, htx⟩ := hex
    have hrx : r ≤ ENNReal.ofReal x := by
      simpa [t, ENNReal.ofReal_toReal hr_top] using ENNReal.ofReal_le_ofReal htx
    have hx_mem : α ≤ g x := (mem_sugenoLevelSet g α x).1 hx.2
    have hrμ : r ≤ μ (P ∩ sugenoLevelSet f (ENNReal.ofReal x)) := hrα.le.trans hx_mem
    exact not_le_of_gt hr_sup (le_sugenoIntegral_of_le μ P f hrx hrμ)

/-- Continuity from below of the Sugeno integral along monotone sequences of measurable sets. -/
theorem sugenoIntegral_tendsto_iUnion (μ : FuzzyMeasure X) {f : X → ℝ≥0∞} (hf : Measurable f)
    {s : ℕ → Set X} (hs : ∀ n, MeasurableSet (s n)) (hm : Monotone s) :
    Tendsto (fun n ↦ sugenoIntegral μ (s n) f) atTop (𝓝 (sugenoIntegral μ (⋃ n, s n) f)) := by
  have hmono : Monotone (fun n ↦ sugenoIntegral μ (s n) f) := fun m n hmn ↦
    sugenoIntegral_mono_set μ (hs n) (hs m) (hm hmn) hf
  have heq : (⨆ n, sugenoIntegral μ (s n) f) = sugenoIntegral μ (⋃ n, s n) f := by
    refine le_antisymm ?_ ?_
    · exact iSup_le fun n ↦
        sugenoIntegral_mono_set μ (MeasurableSet.iUnion hs) (hs n) (Set.subset_iUnion s n) hf
    · refine sugenoIntegral_le μ (⋃ n, s n) f fun c ↦ ?_
      by_contra! hlt
      obtain ⟨r, hr_sup, hr_min⟩ := exists_between hlt
      have hrc : r < c := lt_of_lt_of_le hr_min (min_le_left _ _)
      have hrμ : r < μ ((⋃ n, s n) ∩ sugenoLevelSet f c) :=
        lt_of_lt_of_le hr_min (min_le_right _ _)
      have ht := μ.tendsto_iUnion (fun n ↦ (hs n).inter (measurableSet_sugenoLevelSet hf c))
        (fun _ _ hmn ↦ Set.inter_subset_inter_left _ (hm hmn))
      rw [← Set.iUnion_inter] at ht
      obtain ⟨N, hN⟩ := eventually_atTop.1 (ht (Ioi_mem_nhds hrμ))
      have hbound : r ≤ sugenoIntegral μ (s N) f :=
        le_sugenoIntegral_of_le μ (s N) f hrc.le (le_of_lt (hN N le_rfl))
      exact not_le_of_gt hr_sup (hbound.trans (le_iSup (fun m ↦ sugenoIntegral μ (s m) f) N))
  rw [← heq]
  exact tendsto_atTop_iSup hmono

/-- For any measurable function `f`, the set function `P ↦ sugenoIntegral μ P f` is a lower
semicontinuous fuzzy measure. -/
theorem isLowerSemicontinuousFuzzyMeasure_sugenoIntegral (μ : FuzzyMeasure X)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    IsLowerSemicontinuousFuzzyMeasure (fun P ↦ sugenoIntegral μ P f) := by
  rw [isLowerSemicontinuousFuzzyMeasure_iff]
  exact ⟨sugenoIntegral_empty μ f,
    fun _ _ hP hQ hPQ ↦ sugenoIntegral_mono_set μ hQ hP hPQ hf,
    fun _ hs hm ↦ sugenoIntegral_tendsto_iUnion μ hf hs hm⟩

/-- Continuity from above of the Sugeno integral along antitone sequences of measurable sets with
`μ (s 0) ≠ ⊤`. -/
theorem sugenoIntegral_tendsto_iInter (μ : FuzzyMeasure X) {f : X → ℝ≥0∞} (hf : Measurable f)
    {s : ℕ → Set X} (hs : ∀ n, MeasurableSet (s n)) (ha : Antitone s) (h0 : μ (s 0) ≠ ⊤) :
    Tendsto (fun n ↦ sugenoIntegral μ (s n) f) atTop (𝓝 (sugenoIntegral μ (⋂ n, s n) f)) := by
  have hanti : Antitone (fun n ↦ sugenoIntegral μ (s n) f) := fun m n hmn ↦
    sugenoIntegral_mono_set μ (hs m) (hs n) (ha hmn) hf
  have heq : (⨅ n, sugenoIntegral μ (s n) f) = sugenoIntegral μ (⋂ n, s n) f := by
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      obtain ⟨α, hRα, hαL⟩ := exists_between hlt
      have hα_mem : ∀ n, α ≤ μ (s n ∩ sugenoLevelSet f α) := fun n ↦
        le_measure_inter_sugenoLevelSet_of_lt_sugenoIntegral μ (hs n) hf
          (lt_of_lt_of_le hαL (iInf_le _ n))
      have h0α : μ (s 0 ∩ sugenoLevelSet f α) ≠ ⊤ := ne_top_of_le_ne_top h0
        (μ.measure_mono ((hs 0).inter (measurableSet_sugenoLevelSet hf α)) (hs 0)
          Set.inter_subset_left)
      have ht := μ.tendsto_iInter (fun n ↦ (hs n).inter (measurableSet_sugenoLevelSet hf α))
        (fun _ _ hmn ↦ Set.inter_subset_inter_left _ (ha hmn)) h0α
      rw [← Set.iInter_inter] at ht
      have hlim : α ≤ μ ((⋂ n, s n) ∩ sugenoLevelSet f α) := ge_of_tendsto ht
        (Eventually.of_forall hα_mem)
      exact not_le_of_gt hRα (le_sugenoIntegral_of_le μ (⋂ n, s n) f le_rfl hlim)
    · exact le_iInf fun n ↦
        sugenoIntegral_mono_set μ (hs n) (MeasurableSet.iInter hs) (Set.iInter_subset s n) hf
  rw [← heq]
  exact tendsto_atTop_iInf hanti

/-- **Sugeno monotone convergence (increasing)**: for a monotone sequence of measurable functions
`f n : X → ℝ≥0∞` and a measurable set `P`, the Sugeno integrals converge to the Sugeno integral of
the pointwise supremum. -/
theorem sugenoIntegral_tendsto_iSup_fun (μ : FuzzyMeasure X) {P : Set X} (hP : MeasurableSet P)
    {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (hm : Monotone f) :
    Tendsto (fun n ↦ sugenoIntegral μ P (f n)) atTop
      (𝓝 (sugenoIntegral μ P (fun a ↦ ⨆ n, f n a))) := by
  let F : X → ℝ≥0∞ := fun a ↦ ⨆ n, f n a
  have hF : Measurable F := Measurable.iSup hf
  have hmono : Monotone (fun n ↦ sugenoIntegral μ P (f n)) := fun m n hmn ↦
    sugenoIntegral_mono_fun μ hP (hf m) (hf n) (hm hmn)
  have heq : (⨆ n, sugenoIntegral μ P (f n)) = sugenoIntegral μ P F := by
    refine le_antisymm ?_ ?_
    · exact iSup_le fun n ↦
        sugenoIntegral_mono_fun μ hP (hf n) hF (fun a ↦ le_iSup (fun m ↦ f m a) n)
    · rw [sugenoIntegral_eq_iSup_strictLevelSet μ hP hF]
      refine iSup_le fun c ↦ ?_
      by_contra! hlt
      obtain ⟨r, hr_sup, hr_min⟩ := exists_between hlt
      have hrc : r < c := lt_of_lt_of_le hr_min (min_le_left _ _)
      have hrμ : r < μ (P ∩ sugenoStrictLevelSet F c) := lt_of_lt_of_le hr_min (min_le_right _ _)
      have hU : P ∩ sugenoStrictLevelSet F c = ⋃ n, P ∩ sugenoStrictLevelSet (f n) c := by
        ext a
        simp [F, lt_iSup_iff]
      have ht := μ.tendsto_iUnion (fun n ↦ hP.inter (measurableSet_sugenoStrictLevelSet (hf n) c))
        (fun _ _ hmn ↦ Set.inter_subset_inter_right P (sugenoStrictLevelSet_mono_fun (hm hmn) c))
      rw [← hU] at ht
      obtain ⟨N, hN⟩ := eventually_atTop.1 (ht (Ioi_mem_nhds hrμ))
      have hle : μ (P ∩ sugenoStrictLevelSet (f N) c) ≤ μ (P ∩ sugenoLevelSet (f N) c) :=
        μ.measure_mono (hP.inter (measurableSet_sugenoStrictLevelSet (hf N) c))
          (hP.inter (measurableSet_sugenoLevelSet (hf N) c))
          (Set.inter_subset_inter_right P (sugenoStrictLevelSet_subset_sugenoLevelSet (f N) c))
      have hbound : r ≤ sugenoIntegral μ P (f N) :=
        le_sugenoIntegral_of_le μ P (f N) hrc.le ((hN N le_rfl).le.trans hle)
      exact not_le_of_gt hr_sup (hbound.trans (le_iSup (fun m ↦ sugenoIntegral μ P (f m)) N))
  rw [← heq]
  exact tendsto_atTop_iSup hmono

/-- **Sugeno monotone convergence (decreasing)**: for an antitone sequence of measurable functions
`f n : X → ℝ≥0∞` over a measurable set `P` with `μ P ≠ ⊤`, the Sugeno integrals converge to the
Sugeno integral of the pointwise infimum. -/
theorem sugenoIntegral_tendsto_iInf_fun (μ : FuzzyMeasure X) {P : Set X} (hP : MeasurableSet P)
    (hμP : μ P ≠ ⊤) {f : ℕ → X → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) (ha : Antitone f) :
    Tendsto (fun n ↦ sugenoIntegral μ P (f n)) atTop
      (𝓝 (sugenoIntegral μ P (fun a ↦ ⨅ n, f n a))) := by
  let F : X → ℝ≥0∞ := fun a ↦ ⨅ n, f n a
  have hF : Measurable F := Measurable.iInf hf
  have hanti : Antitone (fun n ↦ sugenoIntegral μ P (f n)) := fun m n hmn ↦
    sugenoIntegral_mono_fun μ hP (hf n) (hf m) (ha hmn)
  have heq : (⨅ n, sugenoIntegral μ P (f n)) = sugenoIntegral μ P F := by
    refine le_antisymm ?_ ?_
    · by_contra! hlt
      obtain ⟨α, hRα, hαL⟩ := exists_between hlt
      have hα_mem : ∀ n, α ≤ μ (P ∩ sugenoLevelSet (f n) α) := fun n ↦
        le_measure_inter_sugenoLevelSet_of_lt_sugenoIntegral μ hP (hf n)
          (lt_of_lt_of_le hαL (iInf_le _ n))
      have h0α : μ (P ∩ sugenoLevelSet (f 0) α) ≠ ⊤ := ne_top_of_le_ne_top hμP
        (μ.measure_mono (hP.inter (measurableSet_sugenoLevelSet (hf 0) α)) hP
          Set.inter_subset_left)
      have hI : P ∩ sugenoLevelSet F α = ⋂ n, P ∩ sugenoLevelSet (f n) α := by
        ext a
        simp [F, le_iInf_iff, forall_and]
      have ht := μ.tendsto_iInter (fun n ↦ hP.inter (measurableSet_sugenoLevelSet (hf n) α))
        (fun _ _ hmn ↦ Set.inter_subset_inter_right P (sugenoLevelSet_mono_fun (ha hmn) α)) h0α
      rw [← hI] at ht
      have hlim : α ≤ μ (P ∩ sugenoLevelSet F α) := ge_of_tendsto ht
        (Eventually.of_forall hα_mem)
      exact not_le_of_gt hRα (le_sugenoIntegral_of_le μ P F le_rfl hlim)
    · exact le_iInf fun n ↦
        sugenoIntegral_mono_fun μ hP hF (hf n) (fun a ↦ iInf_le (fun m ↦ f m a) n)
  rw [← heq]
  exact tendsto_atTop_iInf hanti

/-- The finite fuzzy measure induced by integrating a measurable function `f : X → ℝ≥0∞` against a
finite fuzzy measure `μ`. -/
def ofSugenoIntegral (μ : FuzzyMeasure X) (hμ : μ.IsFinite) {f : X → ℝ≥0∞}
    (hf : Measurable f) : FuzzyMeasure X where
  toFun P := sugenoIntegral μ P f
  measure_empty' := sugenoIntegral_empty μ f
  measure_mono' _ _ hP hQ hPQ := sugenoIntegral_mono_set μ hQ hP hPQ hf
  tendsto_iUnion' _ hs hm := sugenoIntegral_tendsto_iUnion μ hf hs hm
  tendsto_iInter' _ hs ha _ := sugenoIntegral_tendsto_iInter μ hf hs ha (hμ.measure_ne_top (hs 0))

/-- Definitional unfolding of `MeasureTheory.FuzzyMeasure.ofSugenoIntegral`. -/
theorem ofSugenoIntegral_def (μ : FuzzyMeasure X) (hμ : μ.IsFinite)
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ofSugenoIntegral μ hμ hf =
      ⟨fun P ↦ sugenoIntegral μ P f, sugenoIntegral_empty μ f,
        fun _ _ hP hQ hPQ ↦ sugenoIntegral_mono_set μ hQ hP hPQ hf,
        fun _ hs hm ↦ sugenoIntegral_tendsto_iUnion μ hf hs hm,
        fun _ hs ha _ ↦ sugenoIntegral_tendsto_iInter μ hf hs ha (hμ.measure_ne_top (hs 0))⟩ := by
  rw [ofSugenoIntegral]

/-- Evaluation of the induced fuzzy measure `MeasureTheory.FuzzyMeasure.ofSugenoIntegral`. -/
@[simp, grind =]
theorem ofSugenoIntegral_apply (μ : FuzzyMeasure X) (hμ : μ.IsFinite)
    {f : X → ℝ≥0∞} (hf : Measurable f) (P : Set X) :
    ofSugenoIntegral μ hμ hf P = sugenoIntegral μ P f := by
  rw [ofSugenoIntegral]
  rfl

/-- The fuzzy measure induced by a Sugeno integral against a finite fuzzy measure is finite. -/
theorem isFinite_ofSugenoIntegral (μ : FuzzyMeasure X) (hμ : μ.IsFinite)
    {f : X → ℝ≥0∞} (hf : Measurable f) : (ofSugenoIntegral μ hμ hf).IsFinite := by
  rw [isFinite_iff] at hμ ⊢
  rw [ofSugenoIntegral_apply]
  exact ne_top_of_le_ne_top hμ (sugenoIntegral_le_measure μ MeasurableSet.univ hf)

/-- The pushforward of a fuzzy measure `μ` along a measurable map `T : X → Y`. -/
def map {Y : Type*} [MeasurableSpace Y] (μ : FuzzyMeasure X) {T : X → Y}
    (hT : Measurable T) : FuzzyMeasure Y where
  toFun Q := μ (T ⁻¹' Q)
  measure_empty' := by simp
  measure_mono' _ _ hP hQ hPQ := μ.measure_mono (hT hP) (hT hQ) (Set.preimage_mono hPQ)
  tendsto_iUnion' s hs hm := by
    rw [Set.preimage_iUnion]
    exact μ.tendsto_iUnion (fun n ↦ hT (hs n)) (fun _ _ hmn ↦ Set.preimage_mono (hm hmn))
  tendsto_iInter' s hs ha h0 := by
    rw [Set.preimage_iInter]
    exact μ.tendsto_iInter (fun n ↦ hT (hs n)) (fun _ _ hmn ↦ Set.preimage_mono (ha hmn)) h0

/-- Definitional unfolding of `MeasureTheory.FuzzyMeasure.map`. -/
theorem map_def {Y : Type*} [MeasurableSpace Y] (μ : FuzzyMeasure X) {T : X → Y}
    (hT : Measurable T) :
    μ.map hT =
      ⟨fun Q ↦ μ (T ⁻¹' Q), by simp,
        fun _ _ hP hQ hPQ ↦ μ.measure_mono (hT hP) (hT hQ) (Set.preimage_mono hPQ),
        fun s hs hm ↦ by
          rw [Set.preimage_iUnion]
          exact μ.tendsto_iUnion (fun n ↦ hT (hs n)) (fun _ _ hmn ↦ Set.preimage_mono (hm hmn)),
        fun s hs ha h0 ↦ by
          rw [Set.preimage_iInter]
          exact μ.tendsto_iInter (fun n ↦ hT (hs n)) (fun _ _ hmn ↦ Set.preimage_mono (ha hmn))
            h0⟩ := by
  rw [map]

/-- Evaluation of the pushforward fuzzy measure `MeasureTheory.FuzzyMeasure.map`. -/
@[simp, grind =]
theorem map_apply {Y : Type*} [MeasurableSpace Y] (μ : FuzzyMeasure X) {T : X → Y}
    (hT : Measurable T) (Q : Set Y) : (μ.map hT) Q = μ (T ⁻¹' Q) := by
  rw [map]
  rfl

/-- The pushforward of a regular fuzzy measure along a measurable map is regular. -/
theorem isRegular_map {Y : Type*} [MeasurableSpace Y] (μ : FuzzyMeasure X)
    {T : X → Y} (hT : Measurable T) (hμ : μ.IsRegular) : (μ.map hT).IsRegular := by
  simpa [isRegular_iff] using hμ

/-- The pushforward of a finite fuzzy measure along a measurable map is finite. -/
theorem isFinite_map {Y : Type*} [MeasurableSpace Y] (μ : FuzzyMeasure X)
    {T : X → Y} (hT : Measurable T) (hμ : μ.IsFinite) : (μ.map hT).IsFinite := by
  simpa [isFinite_iff] using hμ

/-- Change-of-variables formula for the Sugeno integral under `MeasureTheory.FuzzyMeasure.map`. -/
theorem sugenoIntegral_map {Y : Type*} [MeasurableSpace Y] (μ : FuzzyMeasure X) {T : X → Y}
    (hT : Measurable T) (Q : Set Y) (f : Y → ℝ≥0∞) :
    sugenoIntegral (μ.map hT) Q f = sugenoIntegral μ (T ⁻¹' Q) (f ∘ T) := by
  rw [sugenoIntegral_def, sugenoIntegral_def]
  refine iSup_congr fun c ↦ ?_
  rw [map_apply, sugenoLevelSet_comp, Set.preimage_inter]

/-- Preimage invariance of the Sugeno integral when `μ (T ⁻¹' S) = ν S` on measurable sets. -/
theorem sugenoIntegral_eq_of_measure_preimage {Y : Type*} [MeasurableSpace Y]
    (μ : FuzzyMeasure X) (ν : FuzzyMeasure Y) {T : X → Y} {Q : Set Y} (hQ : MeasurableSet Q)
    {f : Y → ℝ≥0∞} (hf : Measurable f) (hT : ∀ S : Set Y, MeasurableSet S → μ (T ⁻¹' S) = ν S) :
    sugenoIntegral μ (T ⁻¹' Q) (f ∘ T) = sugenoIntegral ν Q f := by
  rw [sugenoIntegral_def, sugenoIntegral_def]
  refine iSup_congr fun c ↦ ?_
  rw [sugenoLevelSet_comp, ← Set.preimage_inter,
    hT _ (hQ.inter (measurableSet_sugenoLevelSet hf c))]

end TransformationAndConvergence

end FuzzyMeasure

end MeasureTheory
