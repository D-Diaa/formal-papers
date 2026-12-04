module

public import PaperLib.MeasureTheory.Constructions.HyperfiniteInternal
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.OuterMeasure.Caratheodory

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Hyperfinite Loeb Measures, Subspace Rescaling, and the Lebesgue Pushforward

This module constructs the Loeb premeasure, Loeb outer measure, Carathéodory Loeb σ-algebra, and
countably additive Loeb probability measure on sequential ultrapowers `Hyperext X` associated to a
hyperfinite set `I`, proves multiplicative subspace rescaling compatibility across nested
hyperfinite sets `J ⊆ I`, and proves that pushing forward the Loeb probability measure on the
hyperfinite grid `{0, 1, ..., N}` (for infinite `N : Hypernat`) along `K ↦ \mathrm{st}(K / N)`
recovers Lebesgue measure restricted to `[0, 1]`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
without extra axioms or megatheorems.

## Main declarations

- Loeb premeasure: `MeasureTheory.HyperfiniteLoeb.loebPremeasure`,
  `MeasureTheory.HyperfiniteLoeb.loebPremeasure_self`,
  `MeasureTheory.HyperfiniteLoeb.loebPremeasure_union_add_inter`,
  `MeasureTheory.HyperfiniteLoeb.loebPremeasure_eq_mul`.
- Loeb outer measure and Carathéodory measurability:
  `MeasureTheory.HyperfiniteLoeb.loebOuterMeasure`,
  `MeasureTheory.HyperfiniteLoeb.loebOuterMeasure_apply_of_isHyperfinite`,
  `MeasureTheory.HyperfiniteLoeb.isCaratheodory_loebOuterMeasure_of_isInternal`.
- Loeb σ-algebra, Loeb probability measure, and subspace rescaling:
  `MeasureTheory.HyperfiniteLoeb.loebMeasurableSpace`,
  `MeasureTheory.HyperfiniteLoeb.measurableSet_of_isInternal`,
  `MeasureTheory.HyperfiniteLoeb.loebMeasure`,
  `MeasureTheory.HyperfiniteLoeb.isProbabilityMeasure_loebMeasure`,
  `MeasureTheory.HyperfiniteLoeb.loebOuterMeasure_inter_eq_mul`,
  `MeasureTheory.HyperfiniteLoeb.loebOuterMeasure_eq_mul_of_subset`,
  `MeasureTheory.HyperfiniteLoeb.loebMeasure_inter_eq_mul`,
  `MeasureTheory.HyperfiniteLoeb.loebMeasure_eq_mul_of_subset`.
- Hyperfinite grid and standard-part Lebesgue pushforward on `[0, 1]`:
  `MeasureTheory.HyperfiniteLoeb.Hypernat.isHyperfinite_Iic`,
  `MeasureTheory.HyperfiniteLoeb.Hypernat.internalCard_Iic`,
  `MeasureTheory.HyperfiniteLoeb.gridScaleMap`,
  `MeasureTheory.HyperfiniteLoeb.measurable_gridScaleMap`,
  `MeasureTheory.HyperfiniteLoeb.map_stdPart_loebMeasure_grid_Icc`,
  `MeasureTheory.HyperfiniteLoeb.loebMeasure_gridScaleMap_Icc`,
  `MeasureTheory.HyperfiniteLoeb.loebOuterMeasure_gridScaleMap_Icc`.
- Non-vacuity and strict σ-algebra extension witnesses:
  `MeasureTheory.HyperfiniteLoeb.loebMeasure_hyperfiniteInterval_witness`,
  `MeasureTheory.HyperfiniteLoeb.exists_loebMeasurable_not_isInternal_witness`.
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal

namespace MeasureTheory.HyperfiniteLoeb

/-! ### Loeb premeasure on hyperfinite sets -/

section LoebPremeasure

variable {X : Type*}

/-- Standard-part normalized counting content of a hyperfinite set `B` relative to a hyperfinite
ambient set `I`. -/
noncomputable def loebPremeasure {I B : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB : Hyperext.IsHyperfinite B) : ℝ≥0∞ :=
  ENNReal.ofReal
    (ArchimedeanClass.stdPart
      ((Hyperext.internalCard hB).toHyperreal / (Hyperext.internalCard hI).toHyperreal))

/-- Definitional expansion of `loebPremeasure`. -/
theorem loebPremeasure_def {I B : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB : Hyperext.IsHyperfinite B) :
    loebPremeasure hI hB =
      ENNReal.ofReal
        (ArchimedeanClass.stdPart
          ((Hyperext.internalCard hB).toHyperreal / (Hyperext.internalCard hI).toHyperreal)) := by
  unfold loebPremeasure; rfl

private lemma ratio_nonneg {I B : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB : Hyperext.IsHyperfinite B) :
    (0 : ℝ*) ≤ (Hyperext.internalCard hB).toHyperreal / (Hyperext.internalCard hI).toHyperreal :=
  div_nonneg (Hypernat.toHyperreal_nonneg _) (Hypernat.toHyperreal_nonneg _)

private lemma ratio_le_one {I B : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB : Hyperext.IsHyperfinite B) (hBI : B ⊆ I) :
    (Hyperext.internalCard hB).toHyperreal / (Hyperext.internalCard hI).toHyperreal ≤ 1 := by
  by_cases h0 : (Hyperext.internalCard hI).toHyperreal = 0
  · rw [h0, div_zero]; exact zero_le_one
  · have hpos : 0 < (Hyperext.internalCard hI).toHyperreal :=
      lt_of_le_of_ne (Hypernat.toHyperreal_nonneg _) (Ne.symm h0)
    rw [div_le_one hpos]
    exact Hypernat.toHyperreal_le_iff.mpr (Hyperext.internalCard_mono hB hI hBI)

private lemma mk_ratio_nonneg {I B : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB : Hyperext.IsHyperfinite B) (hBI : B ⊆ I) :
    0 ≤ ArchimedeanClass.mk
      ((Hyperext.internalCard hB).toHyperreal / (Hyperext.internalCard hI).toHyperreal) :=
  ArchimedeanClass.mk_nonneg_of_le_of_le_of_archimedean Hyperreal.coeRingHom (r := 0) (s := 1)
    (by simpa using ratio_nonneg hI hB) (by simpa using ratio_le_one hI hB hBI)

private lemma stdPart_ratio_nonneg {I B : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB : Hyperext.IsHyperfinite B) :
    0 ≤ ArchimedeanClass.stdPart
      ((Hyperext.internalCard hB).toHyperreal / (Hyperext.internalCard hI).toHyperreal) :=
  ArchimedeanClass.stdPart_nonneg (ratio_nonneg hI hB)

private lemma stdPart_ratio_le_one {I B : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB : Hyperext.IsHyperfinite B) (hBI : B ⊆ I) :
    ArchimedeanClass.stdPart
      ((Hyperext.internalCard hB).toHyperreal / (Hyperext.internalCard hI).toHyperreal) ≤ 1 :=
  ArchimedeanClass.stdPart_le_of_le Hyperreal.coeRingHom (r := 1)
    (mk_ratio_nonneg hI hB hBI) (by simpa using ratio_le_one hI hB hBI)

/-- `loebPremeasure` is proof-irrelevant and respects equality of hyperfinite sets. -/
theorem loebPremeasure_congr {I₁ I₂ B₁ B₂ : Set (Hyperext X)}
    (hI₁ : Hyperext.IsHyperfinite I₁) (hI₂ : Hyperext.IsHyperfinite I₂)
    (hB₁ : Hyperext.IsHyperfinite B₁) (hB₂ : Hyperext.IsHyperfinite B₂)
    (hI : I₁ = I₂) (hB : B₁ = B₂) :
    loebPremeasure hI₁ hB₁ = loebPremeasure hI₂ hB₂ := by
  rw [loebPremeasure_def, loebPremeasure_def,
    Hyperext.internalCard_congr hI₁ hI₂ hI, Hyperext.internalCard_congr hB₁ hB₂ hB]

/-- The empty hyperfinite set has Loeb premeasure `0`. -/
@[simp]
theorem loebPremeasure_empty {I : Set (Hyperext X)} (hI : Hyperext.IsHyperfinite I) :
    loebPremeasure hI Hyperext.isHyperfinite_empty = 0 := by
  simp [loebPremeasure_def]

/-- A nonempty hyperfinite ambient set `I` has Loeb premeasure `1` relative to itself. -/
theorem loebPremeasure_self {I : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hne : I.Nonempty) :
    loebPremeasure hI hI = 1 := by
  have hpos : 0 < (Hyperext.internalCard hI).toHyperreal :=
    Hypernat.toHyperreal_pos_iff.mpr ((Hyperext.internalCard_pos_iff_nonempty hI).mpr hne)
  rw [loebPremeasure_def, div_self hpos.ne', ArchimedeanClass.stdPart_one, ENNReal.ofReal_one]

/-- Every hyperfinite subset `B ⊆ I` has Loeb premeasure at most `1`. -/
theorem loebPremeasure_le_one {I B : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB : Hyperext.IsHyperfinite B) (hBI : B ⊆ I) :
    loebPremeasure hI hB ≤ 1 := by
  rw [loebPremeasure_def, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (stdPart_ratio_le_one hI hB hBI)

/-- Monotonicity of `loebPremeasure` on hyperfinite subsets of `I`. -/
theorem loebPremeasure_mono {I B₁ B₂ : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB₁ : Hyperext.IsHyperfinite B₁)
    (hB₂ : Hyperext.IsHyperfinite B₂) (hB₁B₂ : B₁ ⊆ B₂) (hB₂I : B₂ ⊆ I) :
    loebPremeasure hI hB₁ ≤ loebPremeasure hI hB₂ := by
  rw [loebPremeasure_def, loebPremeasure_def]
  apply ENNReal.ofReal_le_ofReal
  refine ArchimedeanClass.stdPart_monotoneOn
    (mk_ratio_nonneg hI hB₁ (hB₁B₂.trans hB₂I))
    (mk_ratio_nonneg hI hB₂ hB₂I) ?_
  exact div_le_div_of_nonneg_right
    (Hypernat.toHyperreal_le_iff.mpr (Hyperext.internalCard_mono hB₁ hB₂ hB₁B₂))
    (Hypernat.toHyperreal_nonneg _)

/-- Modularity (inclusion-exclusion) for `loebPremeasure` on hyperfinite subsets of `I`. -/
theorem loebPremeasure_union_add_inter {I B₁ B₂ : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB₁ : Hyperext.IsHyperfinite B₁)
    (hB₂ : Hyperext.IsHyperfinite B₂) (hB₁I : B₁ ⊆ I) (hB₂I : B₂ ⊆ I) :
    loebPremeasure hI (hB₁.union hB₂) + loebPremeasure hI (hB₁.inter_isInternal hB₂.isInternal) =
      loebPremeasure hI hB₁ + loebPremeasure hI hB₂ := by
  rw [loebPremeasure_def, loebPremeasure_def, loebPremeasure_def, loebPremeasure_def,
    ← ENNReal.ofReal_add (stdPart_ratio_nonneg hI _) (stdPart_ratio_nonneg hI _),
    ← ENNReal.ofReal_add (stdPart_ratio_nonneg hI _) (stdPart_ratio_nonneg hI _)]
  congr 1
  rw [← ArchimedeanClass.stdPart_add
      (mk_ratio_nonneg hI (hB₁.union hB₂) (Set.union_subset hB₁I hB₂I))
      (mk_ratio_nonneg hI (hB₁.inter_isInternal hB₂.isInternal)
        (Set.inter_subset_left.trans hB₁I)),
    ← ArchimedeanClass.stdPart_add (mk_ratio_nonneg hI hB₁ hB₁I) (mk_ratio_nonneg hI hB₂ hB₂I),
    ← add_div, ← add_div, ← Hypernat.toHyperreal_add, ← Hypernat.toHyperreal_add,
    Hyperext.internalCard_union_add_inter hB₁ hB₂]

private lemma loebPremeasure_union_le {I B₁ B₂ : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB₁ : Hyperext.IsHyperfinite B₁)
    (hB₂ : Hyperext.IsHyperfinite B₂) (hB₁I : B₁ ⊆ I) (hB₂I : B₂ ⊆ I) :
    loebPremeasure hI (hB₁.union hB₂) ≤ loebPremeasure hI hB₁ + loebPremeasure hI hB₂ :=
  le_trans le_self_add (loebPremeasure_union_add_inter hI hB₁ hB₂ hB₁I hB₂I).le

/-- Finite additivity of `loebPremeasure` on disjoint hyperfinite subsets of `I`. -/
theorem loebPremeasure_union_of_disjoint {I B₁ B₂ : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB₁ : Hyperext.IsHyperfinite B₁)
    (hB₂ : Hyperext.IsHyperfinite B₂) (hB₁I : B₁ ⊆ I) (hB₂I : B₂ ⊆ I)
    (hdisj : Disjoint B₁ B₂) :
    loebPremeasure hI (hB₁.union hB₂) = loebPremeasure hI hB₁ + loebPremeasure hI hB₂ := by
  have h := loebPremeasure_union_add_inter hI hB₁ hB₂ hB₁I hB₂I
  have h0 : loebPremeasure hI (hB₁.inter_isInternal hB₂.isInternal) = 0 := by
    rw [loebPremeasure_congr hI hI _ Hyperext.isHyperfinite_empty rfl
      (Set.disjoint_iff_inter_eq_empty.mp hdisj)]
    exact loebPremeasure_empty hI
  simpa [h0] using h

/-- Multiplicative chain rule for `loebPremeasure` across nested hyperfinite sets `B ⊆ J ⊆ I`. -/
theorem loebPremeasure_eq_mul {I J B : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hJ : Hyperext.IsHyperfinite J)
    (hB : Hyperext.IsHyperfinite B) (hJI : J ⊆ I) (hBJ : B ⊆ J) :
    loebPremeasure hI hB = loebPremeasure hI hJ * loebPremeasure hJ hB := by
  by_cases hJne : J.Nonempty
  · have hJpos : 0 < (Hyperext.internalCard hJ).toHyperreal :=
      Hypernat.toHyperreal_pos_iff.mpr ((Hyperext.internalCard_pos_iff_nonempty hJ).mpr hJne)
    have hmul :
        (Hyperext.internalCard hB).toHyperreal / (Hyperext.internalCard hI).toHyperreal =
          ((Hyperext.internalCard hJ).toHyperreal / (Hyperext.internalCard hI).toHyperreal) *
            ((Hyperext.internalCard hB).toHyperreal /
              (Hyperext.internalCard hJ).toHyperreal) := by
      rw [mul_comm, div_mul_div_cancel₀ hJpos.ne']
    rw [loebPremeasure_def, loebPremeasure_def, loebPremeasure_def,
      ← ENNReal.ofReal_mul (stdPart_ratio_nonneg hI hJ),
      ← ArchimedeanClass.stdPart_mul (mk_ratio_nonneg hI hJ hJI) (mk_ratio_nonneg hJ hB hBJ),
      ← hmul]
  · have hJemp : J = ∅ := Set.not_nonempty_iff_eq_empty.mp hJne
    have hBemp : B = ∅ := Set.eq_empty_of_subset hBJ hJemp
    rw [loebPremeasure_congr hI hI hB Hyperext.isHyperfinite_empty rfl hBemp,
      loebPremeasure_congr hJ hJ hB Hyperext.isHyperfinite_empty rfl hBemp,
      loebPremeasure_empty, loebPremeasure_empty, mul_zero]

private lemma loebPremeasure_biUnion_range_le {I : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) {B : ℕ → Set (Hyperext X)}
    (hB : ∀ k, Hyperext.IsHyperfinite (B k)) (hBI : ∀ k, B k ⊆ I) :
    ∀ n : ℕ,
      loebPremeasure hI
        (Hyperext.isHyperfinite_biUnion_finset (Finset.range n) (fun k _ ↦ hB k)) ≤
        ∑ k ∈ Finset.range n, loebPremeasure hI (hB k) := by
  intro n
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    have hemp : (⋃ k ∈ (∅ : Finset ℕ), B k) = ∅ := by simp
    rw [loebPremeasure_congr hI hI _ Hyperext.isHyperfinite_empty rfl hemp, loebPremeasure_empty]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hunion :
        (⋃ k ∈ Finset.range (n + 1), B k) = (⋃ k ∈ Finset.range n, B k) ∪ B n := by
      rw [Finset.range_add_one, Finset.set_biUnion_insert, Set.union_comm]
    have hprev := Hyperext.isHyperfinite_biUnion_finset (Finset.range n) (fun k _ ↦ hB k)
    have hprevI : (⋃ k ∈ Finset.range n, B k) ⊆ I := Set.iUnion₂_subset fun k _ ↦ hBI k
    rw [loebPremeasure_congr hI hI _ (hprev.union (hB n)) rfl hunion]
    exact (loebPremeasure_union_le hI hprev (hB n) hprevI (hBI n)).trans
      (add_le_add_left ih (loebPremeasure hI (hB n)))

end LoebPremeasure

/-! ### Loeb outer measure, Carathéodory σ-algebra, and Loeb probability measure -/

section LoebMeasure

variable {X : Type*}

/-- Raw Loeb outer measure value on `S ⊆ Hyperext X` relative to a hyperfinite set `I`. -/
private noncomputable def loebOuterFun {I : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (S : Set (Hyperext X)) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | ∃ (B : Set (Hyperext X)) (hB : Hyperext.IsHyperfinite B),
    B ⊆ I ∧ S ∩ I ⊆ B ∧ r = loebPremeasure hI hB}

private lemma loebOuterFun_le {I B S : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB : Hyperext.IsHyperfinite B)
    (hBI : B ⊆ I) (hSB : S ∩ I ⊆ B) :
    loebOuterFun hI S ≤ loebPremeasure hI hB :=
  sInf_le ⟨B, hB, hBI, hSB, rfl⟩

private lemma le_loebOuterFun {I S : Set (Hyperext X)} (hI : Hyperext.IsHyperfinite I) {a : ℝ≥0∞}
    (ha : ∀ (B : Set (Hyperext X)) (hB : Hyperext.IsHyperfinite B),
      B ⊆ I → S ∩ I ⊆ B → a ≤ loebPremeasure hI hB) :
    a ≤ loebOuterFun hI S :=
  le_sInf fun _ ⟨B, hB, hBI, hSB, hr⟩ ↦ hr ▸ ha B hB hBI hSB

private lemma loebOuterFun_le_one {I S : Set (Hyperext X)} (hI : Hyperext.IsHyperfinite I) :
    loebOuterFun hI S ≤ 1 :=
  (loebOuterFun_le hI hI Subset.rfl Set.inter_subset_right).trans
    (loebPremeasure_le_one hI hI Subset.rfl)

private lemma loebOuterFun_empty {I : Set (Hyperext X)} (hI : Hyperext.IsHyperfinite I) :
    loebOuterFun hI ∅ = 0 := by
  refine le_antisymm ?_ bot_le
  exact (loebOuterFun_le hI Hyperext.isHyperfinite_empty (Set.empty_subset I)
    (by simp)).trans (loebPremeasure_empty hI).le

private lemma loebOuterFun_mono {I S T : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hST : S ⊆ T) :
    loebOuterFun hI S ≤ loebOuterFun hI T :=
  le_loebOuterFun hI fun _ hB hBI hTB ↦
    loebOuterFun_le hI hB hBI ((Set.inter_subset_inter_left I hST).trans hTB)

private lemma loebOuterFun_eq_of_isHyperfinite {I B : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB : Hyperext.IsHyperfinite B) (hBI : B ⊆ I) :
    loebOuterFun hI B = loebPremeasure hI hB := by
  refine le_antisymm (loebOuterFun_le hI hB hBI Set.inter_subset_left) ?_
  refine le_loebOuterFun hI fun C hC hCI hBC ↦ ?_
  rw [Set.inter_eq_left.mpr hBI] at hBC
  exact loebPremeasure_mono hI hB hC hBC hCI

/-- Internal-cover compactness via countable saturation: a countable family of hyperfinite subsets
`B k ⊆ I` whose premeasures have finite sum is contained in a single hyperfinite `C ⊆ I` of
premeasure at most `(∑' k, loebPremeasure hI (hB k)) + ENNReal.ofReal ε`. -/
private lemma exists_hyperfinite_cover_of_iUnion {I : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) {B : ℕ → Set (Hyperext X)}
    (hB : ∀ k, Hyperext.IsHyperfinite (B k)) (hBI : ∀ k, B k ⊆ I)
    {ε : ℝ} (hε : 0 < ε) (hsum : ∑' k, loebPremeasure hI (hB k) ≠ ⊤) :
    ∃ (C : Set (Hyperext X)) (hC : Hyperext.IsHyperfinite C),
      C ⊆ I ∧ (⋃ k, B k) ⊆ C ∧
        loebPremeasure hI hC ≤ (∑' k, loebPremeasure hI (hB k)) + ENNReal.ofReal ε := by
  classical
  rcases (Hyperext.isHyperfinite_def I).mp hI with ⟨F, rfl⟩
  have hI' : Hyperext.IsHyperfinite (Hyperext.hyperfiniteSet F) :=
    Hyperext.isHyperfinite_hyperfiniteSet F
  have hB' : ∀ k, ∃ G : ℕ → Finset X, B k = Hyperext.hyperfiniteSet G :=
    fun k ↦ (Hyperext.isHyperfinite_def (B k)).mp (hB k)
  let G : ℕ → ℕ → Finset X := fun k ↦ (hB' k).choose
  have hG : ∀ k, B k = Hyperext.hyperfiniteSet (G k) := fun k ↦ (hB' k).choose_spec
  let s : ℝ := (∑' k, loebPremeasure hI' (hB k)).toReal
  have hs_nonneg : 0 ≤ s := ENNReal.toReal_nonneg
  have hs_eq : ENNReal.ofReal s = ∑' k, loebPremeasure hI' (hB k) :=
    ENNReal.ofReal_toReal hsum
  let U : ℕ → ℕ → Set (Finset X) := fun k n ↦
    {H : Finset X | H ⊆ F n ∧ G k n ⊆ H ∧
      (H.card : ℝ) ≤ (s + ε / 2) * ((F n).card : ℝ)}
  let D : ℕ → Set (Hyperext (Finset X)) := fun k ↦ Hyperext.internalSet (U k)
  have hD_int : ∀ k, Hyperext.IsInternal (D k) := fun k ↦ Hyperext.isInternal_internalSet (U k)
  have hD_fin : ∀ m : ℕ, (⋂ k ≤ m, D k).Nonempty := by
    intro m
    let Bm : Set (Hyperext X) := ⋃ k ∈ Finset.range (m + 1), B k
    have hBm : Hyperext.IsHyperfinite Bm :=
      Hyperext.isHyperfinite_biUnion_finset (Finset.range (m + 1)) (fun k _ ↦ hB k)
    let Hm : ℕ → Finset X := fun n ↦ (Finset.range (m + 1)).biUnion (fun k ↦ G k n) ∩ F n
    have hBm_eq : Bm = Hyperext.hyperfiniteSet Hm := by
      ext x
      rcases Hyperext.ofSeq_surjective x with ⟨f, rfl⟩
      have hBmI : Bm ⊆ Hyperext.hyperfiniteSet F := Set.iUnion₂_subset fun k _ ↦ hBI k
      constructor
      · intro hx
        have hxF : Hyperext.ofSeq f ∈ Hyperext.hyperfiniteSet F := hBmI hx
        rw [Hyperext.mem_hyperfiniteSet_ofSeq] at hxF ⊢
        simp only [Bm, Set.mem_iUnion] at hx
        rcases hx with ⟨k, hk, hxk⟩
        rw [hG k, Hyperext.mem_hyperfiniteSet_ofSeq] at hxk
        exact (hxk.and hxF).mono fun n ⟨h1, h2⟩ ↦
          Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨k, hk, h1⟩, h2⟩
      · intro hx
        rw [Hyperext.mem_hyperfiniteSet_ofSeq] at hx
        have hmem : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
            ∃ k ∈ ((Finset.range (m + 1) : Finset ℕ) : Set ℕ), f n ∈ G k n :=
          hx.mono fun n hn ↦ Finset.mem_biUnion.mp (Finset.mem_inter.mp hn).1
        have hex : ∃ k ∈ ((Finset.range (m + 1) : Finset ℕ) : Set ℕ),
            ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n ∈ G k n := by
          by_contra hall
          push Not at hall
          have hAll : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
              ∀ k ∈ ((Finset.range (m + 1) : Finset ℕ) : Set ℕ), f n ∉ G k n :=
            (Filter.eventually_all_finite (Finset.finite_toSet _)).mpr hall
          have hbot : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), False :=
            (hmem.and hAll).mono fun _ ⟨⟨k, hk, hfk⟩, hno⟩ ↦ hno k hk hfk
          exact Filter.empty_notMem _ hbot
        rcases hex with ⟨k, hk, hfk⟩
        simp only [Bm, Set.mem_iUnion]
        exact ⟨k, hk, by rw [hG k, Hyperext.mem_hyperfiniteSet_ofSeq]; exact hfk⟩
    have hpre_le : loebPremeasure hI' hBm ≤ ENNReal.ofReal s := by
      rw [hs_eq]
      exact (loebPremeasure_biUnion_range_le hI' hB hBI (m + 1)).trans
        (sum_le_tsum (Finset.range (m + 1)))
    have hstd_lt :
        ArchimedeanClass.stdPart
          ((Hyperext.internalCard hBm).toHyperreal / (Hyperext.internalCard hI').toHyperreal) <
          s + ε / 2 := by
      have hstd_le :
          ArchimedeanClass.stdPart
            ((Hyperext.internalCard hBm).toHyperreal / (Hyperext.internalCard hI').toHyperreal) ≤
            s := by
        rw [loebPremeasure_def] at hpre_le
        exact (ENNReal.ofReal_le_ofReal_iff hs_nonneg).mp hpre_le
      linarith
    have hrat_lt :
        (Hyperext.internalCard hBm).toHyperreal / (Hyperext.internalCard hI').toHyperreal <
          ((s + ε / 2 : ℝ) : ℝ*) :=
      ArchimedeanClass.lt_of_stdPart_lt Hyperreal.coeRingHom
        (mk_ratio_nonneg hI' hBm (Set.iUnion₂_subset fun k _ ↦ hBI k)) hstd_lt
    have hcard_le :
        ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
          ((Hm n).card : ℝ) ≤ (s + ε / 2) * ((F n).card : ℝ) := by
      have hBmCard : (Hyperext.internalCard hBm).toHyperreal =
          Hyperreal.ofSeq (fun n ↦ ((Hm n).card : ℝ)) := by
        rw [Hyperext.internalCard_eq_ofSeq hBm hBm_eq, Hypernat.toHyperreal_ofSeq]
      have hICard : (Hyperext.internalCard hI').toHyperreal =
          Hyperreal.ofSeq (fun n ↦ ((F n).card : ℝ)) := by
        rw [Hyperext.internalCard_hyperfiniteSet, Hypernat.toHyperreal_ofSeq]
      rw [hBmCard, hICard] at hrat_lt
      have hrat_lt' : Hyperreal.ofSeq (fun n ↦ ((Hm n).card : ℝ) / ((F n).card : ℝ)) <
          Hyperreal.ofSeq (fun _ ↦ s + ε / 2) := hrat_lt
      exact (Hyperreal.ofSeq_lt_ofSeq.mp hrat_lt').mono fun n hn ↦ by
        by_cases hFn : (F n).card = 0
        · have hH0 : (Hm n).card = 0 :=
            Nat.eq_zero_of_le_zero (hFn ▸ Finset.card_le_card Finset.inter_subset_right)
          simp [hFn, hH0]
        · have hFpos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hFn)
          exact ((div_lt_iff₀ hFpos).mp hn).le
    refine ⟨Hyperext.ofSeq Hm, Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mpr fun hkm ↦ ?_⟩
    rw [Hyperext.mem_internalSet_ofSeq]
    have hGkF : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), G k n ⊆ F n := by
      have hsub : Hyperext.hyperfiniteSet (G k) ⊆ Hyperext.hyperfiniteSet F := hG k ▸ hBI k
      exact Hyperext.hyperfiniteSet_subset_iff.mp hsub
    refine (hGkF.and hcard_le).mono fun n ⟨hsub, hcard⟩ ↦ ?_
    refine ⟨Finset.inter_subset_right, ?_, hcard⟩
    intro a ha
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hkm), ha⟩, hsub ha⟩
  rcases exists_mem_iInter_of_isInternal hD_int hD_fin with ⟨c, hc⟩
  rcases Hyperext.ofSeq_surjective c with ⟨H, rfl⟩
  let C : Set (Hyperext X) := Hyperext.hyperfiniteSet H
  have hC : Hyperext.IsHyperfinite C := Hyperext.isHyperfinite_hyperfiniteSet H
  have hc0 : Hyperext.ofSeq H ∈ D 0 := Set.mem_iInter.mp hc 0
  rw [Hyperext.mem_internalSet_ofSeq] at hc0
  have hCI : C ⊆ Hyperext.hyperfiniteSet F :=
    Hyperext.hyperfiniteSet_subset_iff.mpr (hc0.mono fun _ hn ↦ hn.1)
  have hBkC : (⋃ k, B k) ⊆ C := by
    refine Set.iUnion_subset fun k ↦ ?_
    have hck : Hyperext.ofSeq H ∈ D k := Set.mem_iInter.mp hc k
    rw [Hyperext.mem_internalSet_ofSeq] at hck
    rw [hG k]
    exact Hyperext.hyperfiniteSet_subset_iff.mpr (hck.mono fun _ hn ↦ hn.2.1)
  have hpreC : loebPremeasure hI' hC ≤ (∑' k, loebPremeasure hI' (hB k)) + ENNReal.ofReal ε := by
    rw [← hs_eq, ← ENNReal.ofReal_add hs_nonneg hε.le, loebPremeasure_def]
    apply ENNReal.ofReal_le_ofReal
    have hrat_le :
        (Hyperext.internalCard hC).toHyperreal / (Hyperext.internalCard hI').toHyperreal ≤
          ((s + ε / 2 : ℝ) : ℝ*) := by
      rw [Hyperext.internalCard_hyperfiniteSet, Hyperext.internalCard_hyperfiniteSet,
        Hypernat.toHyperreal_ofSeq, Hypernat.toHyperreal_ofSeq]
      refine Hyperreal.ofSeq_le_ofSeq.mpr (hc0.mono fun n hn ↦ ?_)
      change ((H n).card : ℝ) / ((F n).card : ℝ) ≤ s + ε / 2
      by_cases hFn : (F n).card = 0
      · rw [hFn, Nat.cast_zero, div_zero]
        linarith
      · have hFpos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hFn)
        exact (div_le_iff₀ hFpos).mpr hn.2.2
    have hstd_le :
        ArchimedeanClass.stdPart
          ((Hyperext.internalCard hC).toHyperreal / (Hyperext.internalCard hI').toHyperreal) ≤
          s + ε / 2 :=
      ArchimedeanClass.stdPart_le_of_le Hyperreal.coeRingHom (mk_ratio_nonneg hI' hC hCI) hrat_le
    linarith
  exact ⟨C, hC, hCI, hBkC, hpreC⟩

/-- Countable subadditivity of `loebOuterFun`. -/
private lemma loebOuterFun_iUnion_le {I : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (S : ℕ → Set (Hyperext X)) :
    loebOuterFun hI (⋃ k, S k) ≤ ∑' k, loebOuterFun hI (S k) := by
  by_cases htop : ∑' k, loebOuterFun hI (S k) = ⊤
  · rw [htop]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε2 : (0 : ℝ) < (ε : ℝ) / 2 := by positivity
  have hcov : ∀ k : ℕ, ∃ (B : Set (Hyperext X)) (hB : Hyperext.IsHyperfinite B),
      B ⊆ I ∧ S k ∩ I ⊆ B ∧ loebPremeasure hI hB ≤
        loebOuterFun hI (S k) + ENNReal.ofReal ((ε : ℝ) / 2 ^ (k + 2)) := by
    intro k
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((ε : ℝ) / 2 ^ (k + 2)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    have hfin_k : loebOuterFun hI (S k) ≠ ⊤ :=
      ne_of_lt ((loebOuterFun_le_one hI).trans_lt ENNReal.one_lt_top)
    have hlt : loebOuterFun hI (S k) <
        loebOuterFun hI (S k) + ENNReal.ofReal ((ε : ℝ) / 2 ^ (k + 2)) :=
      ENNReal.lt_add_right hfin_k hpos.ne'
    rcases sInf_lt_iff.mp hlt with ⟨r, ⟨B, hB, hBI, hSB, rfl⟩, hr⟩
    exact ⟨B, hB, hBI, hSB, hr.le⟩
  classical
  let B : ℕ → Set (Hyperext X) := fun k ↦ (hcov k).choose
  have hB : ∀ k, Hyperext.IsHyperfinite (B k) := fun k ↦ (hcov k).choose_spec.choose
  have hBI : ∀ k, B k ⊆ I := fun k ↦ (hcov k).choose_spec.choose_spec.1
  have hSB : ∀ k, S k ∩ I ⊆ B k := fun k ↦ (hcov k).choose_spec.choose_spec.2.1
  have hBle : ∀ k,
      loebPremeasure hI (hB k) ≤
        loebOuterFun hI (S k) + ENNReal.ofReal ((ε : ℝ) / 2 ^ (k + 2)) :=
    fun k ↦ (hcov k).choose_spec.choose_spec.2.2
  have hgeom_real : ∑' k : ℕ, (ε : ℝ) / 2 ^ (k + 2) = (ε : ℝ) / 2 := by
    have hrew : ∀ k : ℕ, (ε : ℝ) / 2 ^ (k + 2) = ((ε : ℝ) / 4) * ((1 / 2 : ℝ) ^ k) := fun k ↦ by
      rw [pow_add, one_div, inv_pow]; ring
    simp_rw [hrew, tsum_mul_left]
    rw [tsum_geometric_two]
    ring
  have hgeom :
      (∑' k : ℕ, ENNReal.ofReal ((ε : ℝ) / 2 ^ (k + 2))) = ENNReal.ofReal ((ε : ℝ) / 2) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)]
    · rw [hgeom_real]
    · have hrew : (fun k : ℕ ↦ (ε : ℝ) / 2 ^ (k + 2)) =
          fun k ↦ ((ε : ℝ) / 4) * ((1 / 2 : ℝ) ^ k) := by
        ext k; rw [pow_add, one_div, inv_pow]; ring
      rw [hrew]
      exact summable_geometric_two.mul_left _
  have hsumB_le :
      (∑' k, loebPremeasure hI (hB k)) ≤
        (∑' k, loebOuterFun hI (S k)) + ENNReal.ofReal ((ε : ℝ) / 2) := by
    calc ∑' k, loebPremeasure hI (hB k)
        ≤ ∑' k, (loebOuterFun hI (S k) + ENNReal.ofReal ((ε : ℝ) / 2 ^ (k + 2))) :=
          tsum_le_tsum hBle
      _ = (∑' k, loebOuterFun hI (S k)) + ∑' k, ENNReal.ofReal ((ε : ℝ) / 2 ^ (k + 2)) :=
          tsum_add
      _ = (∑' k, loebOuterFun hI (S k)) + ENNReal.ofReal ((ε : ℝ) / 2) := by rw [hgeom]
  have hsumB_ne_top : (∑' k, loebPremeasure hI (hB k)) ≠ ⊤ := by
    refine ne_of_lt (hsumB_le.trans_lt ?_)
    exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr htop, ENNReal.ofReal_lt_top⟩
  rcases exists_hyperfinite_cover_of_iUnion hI hB hBI hε2 hsumB_ne_top with
    ⟨C, hC, hCI, hBC, hC_le⟩
  have hSC : (⋃ k, S k) ∩ I ⊆ C := by
    rw [Set.iUnion_inter]
    exact (Set.iUnion_mono hSB).trans hBC
  calc loebOuterFun hI (⋃ k, S k)
      ≤ loebPremeasure hI hC := loebOuterFun_le hI hC hCI hSC
    _ ≤ (∑' k, loebPremeasure hI (hB k)) + ENNReal.ofReal ((ε : ℝ) / 2) := hC_le
    _ ≤ ((∑' k, loebOuterFun hI (S k)) + ENNReal.ofReal ((ε : ℝ) / 2)) +
          ENNReal.ofReal ((ε : ℝ) / 2) := add_le_add_left hsumB_le _
    _ = (∑' k, loebOuterFun hI (S k)) +
          (ENNReal.ofReal ((ε : ℝ) / 2) + ENNReal.ofReal ((ε : ℝ) / 2)) := add_assoc _ _ _
    _ = (∑' k, loebOuterFun hI (S k)) + ENNReal.ofReal (ε : ℝ) := by
          rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]
    _ = (∑' k, loebOuterFun hI (S k)) + (ε : ℝ≥0∞) := by
          rw [ENNReal.ofReal_coe_nnreal]

/-- The Loeb outer measure on `Hyperext X` associated to a hyperfinite set `I`. -/
noncomputable def loebOuterMeasure {I : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) : OuterMeasure (Hyperext X) where
  measureOf := loebOuterFun hI
  empty := loebOuterFun_empty hI
  mono h := loebOuterFun_mono hI h
  iUnion_nat s _ := loebOuterFun_iUnion_le hI s

/-- Evaluation of `loebOuterMeasure` as the infimum of `loebPremeasure` over hyperfinite covers
inside `I`. -/
theorem loebOuterMeasure_apply {I : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (S : Set (Hyperext X)) :
    loebOuterMeasure hI S =
      sInf {r : ℝ≥0∞ | ∃ (B : Set (Hyperext X)) (hB : Hyperext.IsHyperfinite B),
        B ⊆ I ∧ S ∩ I ⊆ B ∧ r = loebPremeasure hI hB} := by
  unfold loebOuterMeasure loebOuterFun; rfl

/-- On any hyperfinite subset `B ⊆ I`, `loebOuterMeasure` agrees with `loebPremeasure`. -/
theorem loebOuterMeasure_eq_loebPremeasure {I B : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB : Hyperext.IsHyperfinite B) (hBI : B ⊆ I) :
    loebOuterMeasure hI B = loebPremeasure hI hB :=
  loebOuterFun_eq_of_isHyperfinite hI hB hBI

/-- On any hyperfinite subset `B ⊆ I`, the Loeb outer measure agrees with the standard part of the
internal cardinality ratio `|B| / |I|`. -/
@[simp]
theorem loebOuterMeasure_apply_of_isHyperfinite {I B : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB : Hyperext.IsHyperfinite B) (hBI : B ⊆ I) :
    loebOuterMeasure hI B =
      ENNReal.ofReal
        (ArchimedeanClass.stdPart
          ((Hyperext.internalCard hB).toHyperreal / (Hyperext.internalCard hI).toHyperreal)) :=
  loebOuterFun_eq_of_isHyperfinite hI hB hBI

/-- On a nonempty hyperfinite set `I`, `loebOuterMeasure` assigns mass `1` to `I`. -/
theorem loebOuterMeasure_self {I : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hne : I.Nonempty) :
    loebOuterMeasure hI I = 1 := by
  rw [loebOuterMeasure_eq_loebPremeasure hI hI Subset.rfl, loebPremeasure_self hI hne]

/-- The Loeb outer measure assigns mass `0` to the complement of `I`. -/
@[simp]
theorem loebOuterMeasure_compl_self {I : Set (Hyperext X)} (hI : Hyperext.IsHyperfinite I) :
    loebOuterMeasure hI Iᶜ = 0 := by
  refine le_antisymm ?_ bot_le
  exact (loebOuterFun_le hI Hyperext.isHyperfinite_empty (Set.empty_subset I)
    (by simp)).trans (loebPremeasure_empty hI).le

/-- Intersecting a set with the ambient hyperfinite set `I` preserves `loebOuterMeasure`. -/
@[simp]
theorem loebOuterMeasure_inter_self {I : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (S : Set (Hyperext X)) :
    loebOuterMeasure hI (S ∩ I) = loebOuterMeasure hI S := by
  simp only [loebOuterMeasure_apply, Set.inter_assoc, Set.inter_self]

/-- Every internal subset of `Hyperext X` is Carathéodory measurable for `loebOuterMeasure`. -/
theorem isCaratheodory_loebOuterMeasure_of_isInternal {I A : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hA : Hyperext.IsInternal A) :
    (loebOuterMeasure hI).IsCaratheodory A := by
  rw [OuterMeasure.isCaratheodory_iff_le']
  intro T
  refine le_loebOuterFun hI fun B hB hBI hTB ↦ ?_
  have hBA : Hyperext.IsHyperfinite (B ∩ A) := hB.inter_isInternal hA
  have hBdiff : Hyperext.IsHyperfinite (B \ A) := hB.sdiff_isInternal hA
  have h1 : loebOuterMeasure hI (T ∩ A) ≤ loebPremeasure hI hBA := by
    refine loebOuterFun_le hI hBA (Set.inter_subset_left.trans hBI) ?_
    intro x ⟨⟨hxT, hxA⟩, hxI⟩
    exact ⟨hTB ⟨hxT, hxI⟩, hxA⟩
  have h2 : loebOuterMeasure hI (T \ A) ≤ loebPremeasure hI hBdiff := by
    refine loebOuterFun_le hI hBdiff (Set.sdiff_subset.trans hBI) ?_
    intro x ⟨⟨hxT, hxnA⟩, hxI⟩
    exact ⟨hTB ⟨hxT, hxI⟩, hxnA⟩
  have hdisj : Disjoint (B ∩ A) (B \ A) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hunion : (B ∩ A) ∪ (B \ A) = B := Set.inter_union_sdiff B A
  have hadd : loebPremeasure hI hBA + loebPremeasure hI hBdiff = loebPremeasure hI hB := by
    rw [← loebPremeasure_union_of_disjoint hI hBA hBdiff
      (Set.inter_subset_left.trans hBI) (Set.sdiff_subset.trans hBI) hdisj]
    exact loebPremeasure_congr hI hI _ hB rfl hunion
  exact (add_le_add h1 h2).trans hadd.le

/-- The Loeb σ-algebra on `Hyperext X` associated to a hyperfinite set `I`, defined as the
Carathéodory σ-algebra of `loebOuterMeasure hI`. -/
@[instance_reducible]
noncomputable def loebMeasurableSpace {I : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) : MeasurableSpace (Hyperext X) :=
  (loebOuterMeasure hI).caratheodory

/-- Definitional expansion of `loebMeasurableSpace`. -/
theorem loebMeasurableSpace_def {I : Set (Hyperext X)} (hI : Hyperext.IsHyperfinite I) :
    loebMeasurableSpace hI = (loebOuterMeasure hI).caratheodory := by
  unfold loebMeasurableSpace; rfl

/-- Every internal subset of `Hyperext X` is Loeb measurable. -/
theorem measurableSet_of_isInternal {I A : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hA : Hyperext.IsInternal A) :
    MeasurableSet[loebMeasurableSpace hI] A := by
  rw [loebMeasurableSpace_def]
  exact isCaratheodory_loebOuterMeasure_of_isInternal hI hA

private lemma measurableSet_of_outerMeasure_eq_zero {I S : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (h0 : loebOuterMeasure hI S = 0) :
    MeasurableSet[loebMeasurableSpace hI] S := by
  rw [loebMeasurableSpace_def]
  change (loebOuterMeasure hI).IsCaratheodory S
  rw [OuterMeasure.isCaratheodory_iff_le']
  intro T
  have h1 : loebOuterMeasure hI (T ∩ S) = 0 :=
    le_antisymm (((loebOuterMeasure hI).mono Set.inter_subset_right).trans h0.le) bot_le
  rw [h1, zero_add]
  exact (loebOuterMeasure hI).mono Set.sdiff_subset

/-- Every subset disjoint from the ambient hyperfinite set `I` is Loeb measurable. -/
theorem measurableSet_of_subset_compl {I S : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hS : S ⊆ Iᶜ) :
    MeasurableSet[loebMeasurableSpace hI] S := by
  refine measurableSet_of_outerMeasure_eq_zero hI (le_antisymm ?_ bot_le)
  exact ((loebOuterMeasure hI).mono hS).trans (loebOuterMeasure_compl_self hI).le

/-- The Loeb measure on `Hyperext X` (equipped with `loebMeasurableSpace hI`) associated to a
hyperfinite set `I`. When `I` is nonempty, this is a probability measure. -/
noncomputable def loebMeasure {I : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) :
    @Measure (Hyperext X) (loebMeasurableSpace hI) :=
  @OuterMeasure.toMeasure (Hyperext X) (loebMeasurableSpace hI)
    (loebOuterMeasure hI) (loebMeasurableSpace_def hI).le

/-- Definitional expansion of `loebMeasure`. -/
theorem loebMeasure_def {I : Set (Hyperext X)} (hI : Hyperext.IsHyperfinite I) :
    loebMeasure hI =
      @OuterMeasure.toMeasure (Hyperext X) (loebMeasurableSpace hI)
        (loebOuterMeasure hI) (loebMeasurableSpace_def hI).le := by
  unfold loebMeasure; rfl

/-- On any Loeb-measurable set, `loebMeasure` coincides with `loebOuterMeasure`. -/
theorem loebMeasure_apply {I S : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hS : MeasurableSet[loebMeasurableSpace hI] S) :
    loebMeasure hI S = loebOuterMeasure hI S :=
  @toMeasure_apply (Hyperext X) (loebMeasurableSpace hI)
    (loebOuterMeasure hI) (loebMeasurableSpace_def hI).le S hS

/-- On any hyperfinite subset `B ⊆ I`, `loebMeasure` coincides with `loebPremeasure`. -/
theorem loebMeasure_eq_loebPremeasure {I B : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB : Hyperext.IsHyperfinite B) (hBI : B ⊆ I) :
    loebMeasure hI B = loebPremeasure hI hB := by
  rw [loebMeasure_apply hI (measurableSet_of_isInternal hI hB.isInternal)]
  exact loebOuterMeasure_eq_loebPremeasure hI hB hBI

/-- On a hyperfinite subset `B ⊆ I`, the Loeb measure equals the standard part of `|B| / |I|`. -/
@[simp]
theorem loebMeasure_apply_of_isHyperfinite {I B : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hB : Hyperext.IsHyperfinite B) (hBI : B ⊆ I) :
    loebMeasure hI B =
      ENNReal.ofReal
        (ArchimedeanClass.stdPart
          ((Hyperext.internalCard hB).toHyperreal / (Hyperext.internalCard hI).toHyperreal)) := by
  rw [loebMeasure_apply hI (measurableSet_of_isInternal hI hB.isInternal)]
  exact loebOuterMeasure_apply_of_isHyperfinite hI hB hBI

/-- For any nonempty hyperfinite set `I`, `loebMeasure hI` is a probability measure. -/
theorem isProbabilityMeasure_loebMeasure {I : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hne : I.Nonempty) :
    @IsProbabilityMeasure (Hyperext X) (loebMeasurableSpace hI) (loebMeasure hI) := by
  let : MeasurableSpace (Hyperext X) := loebMeasurableSpace hI
  refine ⟨?_⟩
  rw [loebMeasure_apply hI MeasurableSet.univ]
  refine le_antisymm (loebOuterFun_le_one hI) ?_
  calc (1 : ℝ≥0∞) = loebOuterMeasure hI I := (loebOuterMeasure_self hI hne).symm
    _ ≤ loebOuterMeasure hI Set.univ := (loebOuterMeasure hI).mono (Set.subset_univ I)

/-- Monotonicity of `loebMeasure` with respect to set inclusion. -/
theorem loebMeasure_mono {I A B : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hAB : A ⊆ B) :
    loebMeasure hI A ≤ loebMeasure hI B := by
  let : MeasurableSpace (Hyperext X) := loebMeasurableSpace hI
  exact measure_mono hAB

/-- For a nonempty hyperfinite set `I`, `loebMeasure` gives mass `1` to `I`. -/
theorem loebMeasure_self {I : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hne : I.Nonempty) :
    loebMeasure hI I = 1 := by
  rw [loebMeasure_eq_loebPremeasure hI hI Subset.rfl, loebPremeasure_self hI hne]

/-- The Loeb measure gives mass `0` to the complement of the ambient hyperfinite set `I`. -/
@[simp]
theorem loebMeasure_compl_self {I : Set (Hyperext X)} (hI : Hyperext.IsHyperfinite I) :
    loebMeasure hI Iᶜ = 0 := by
  rw [loebMeasure_apply hI (measurableSet_of_isInternal hI hI.isInternal.compl)]
  exact loebOuterMeasure_compl_self hI

/-- Intersecting any set with the ambient hyperfinite set `I` preserves its `loebMeasure`. -/
@[simp]
theorem loebMeasure_inter_self {I : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (S : Set (Hyperext X)) :
    loebMeasure hI (S ∩ I) = loebMeasure hI S := by
  let : MeasurableSpace (Hyperext X) := loebMeasurableSpace hI
  have hnull : loebMeasure hI (S \ I) = 0 :=
    le_antisymm
      ((loebMeasure_mono hI (Set.sdiff_subset_compl S I)).trans (loebMeasure_compl_self hI).le)
      bot_le
  refine le_antisymm (loebMeasure_mono hI Set.inter_subset_left) ?_
  calc loebMeasure hI S
      = loebMeasure hI ((S ∩ I) ∪ (S \ I)) := by rw [Set.inter_union_sdiff]
    _ ≤ loebMeasure hI (S ∩ I) + loebMeasure hI (S \ I) := measure_union_le _ _
    _ = loebMeasure hI (S ∩ I) := by rw [hnull, add_zero]

/-- When the ambient hyperfinite set is empty, `loebMeasure` is the zero measure. -/
@[simp]
theorem loebMeasure_empty_ambient :
    loebMeasure (Hyperext.isHyperfinite_empty (X := X)) = 0 := by
  let : MeasurableSpace (Hyperext X) := loebMeasurableSpace Hyperext.isHyperfinite_empty
  ext S _
  rw [FunLike.coe_zero, Pi.zero_apply]
  have hsub : S ⊆ (∅ : Set (Hyperext X))ᶜ := by simp
  refine le_antisymm ?_ bot_le
  exact (loebMeasure_mono Hyperext.isHyperfinite_empty hsub).trans
    (loebMeasure_compl_self Hyperext.isHyperfinite_empty).le

/-! ### Subspace and rescaling compatibility across nested hyperfinite sets -/

/-- Multiplicative subspace compatibility of `loebOuterMeasure`: for hyperfinite `J ⊆ I` and any
subset `S`, `loebOuterMeasure hI (S ∩ J) = loebPremeasure hI hJ * loebOuterMeasure hJ S`. -/
theorem loebOuterMeasure_inter_eq_mul {I J : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hJ : Hyperext.IsHyperfinite J)
    (hJI : J ⊆ I) (S : Set (Hyperext X)) :
    loebOuterMeasure hI (S ∩ J) = loebPremeasure hI hJ * loebOuterMeasure hJ S := by
  set c : ℝ≥0∞ := loebPremeasure hI hJ
  have hc_top : c ≠ ⊤ :=
    ne_of_lt ((loebPremeasure_le_one hI hJ hJI).trans_lt ENNReal.one_lt_top)
  refine le_antisymm ?_ ?_
  · by_cases hc0 : c = 0
    · rw [hc0, zero_mul]
      calc loebOuterMeasure hI (S ∩ J)
          ≤ loebOuterMeasure hI J := (loebOuterMeasure hI).mono Set.inter_subset_right
        _ = c := loebOuterMeasure_eq_loebPremeasure hI hJ hJI
        _ = 0 := hc0
    · rw [← ENNReal.inv_mul_le_iff hc0 hc_top]
      refine le_loebOuterFun hJ fun B hB hBJ hSB ↦ ?_
      rw [ENNReal.inv_mul_le_iff hc0 hc_top]
      have hBI : B ⊆ I := hBJ.trans hJI
      have hSJB : (S ∩ J) ∩ I ⊆ B := by
        intro x ⟨⟨hxS, hxJ⟩, _⟩
        exact hSB ⟨hxS, hxJ⟩
      calc loebOuterMeasure hI (S ∩ J)
          ≤ loebPremeasure hI hB := loebOuterFun_le hI hB hBI hSJB
        _ = c * loebPremeasure hJ hB := loebPremeasure_eq_mul hI hJ hB hJI hBJ
  · refine le_loebOuterFun hI fun C hC hCI hSC ↦ ?_
    have hCJ : Hyperext.IsHyperfinite (C ∩ J) := hC.inter_isInternal hJ.isInternal
    have hSCJ : S ∩ J ⊆ C ∩ J := fun x ⟨hxS, hxJ⟩ ↦ ⟨hSC ⟨⟨hxS, hxJ⟩, hJI hxJ⟩, hxJ⟩
    have hle_CJ : loebOuterMeasure hJ S ≤ loebPremeasure hJ hCJ :=
      loebOuterFun_le hJ hCJ Set.inter_subset_right hSCJ
    calc c * loebOuterMeasure hJ S
        ≤ c * loebPremeasure hJ hCJ := by gcongr
      _ = loebPremeasure hI hCJ :=
          (loebPremeasure_eq_mul hI hJ hCJ hJI Set.inter_subset_right).symm
      _ ≤ loebPremeasure hI hC := loebPremeasure_mono hI hCJ hC Set.inter_subset_left hCI

/-- For `S ⊆ J ⊆ I` with `J, I` hyperfinite, `loebOuterMeasure hI S` rescales
`loebOuterMeasure hJ S` by `loebPremeasure hI hJ`. -/
theorem loebOuterMeasure_eq_mul_of_subset {I J S : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hJ : Hyperext.IsHyperfinite J)
    (hJI : J ⊆ I) (hSJ : S ⊆ J) :
    loebOuterMeasure hI S = loebPremeasure hI hJ * loebOuterMeasure hJ S := by
  conv_lhs => rw [← Set.inter_eq_left.mpr hSJ]
  exact loebOuterMeasure_inter_eq_mul hI hJ hJI S

/-- Any `loebMeasurableSpace hJ`-measurable set intersected with `J ⊆ I` is
`loebMeasurableSpace hI`-measurable. -/
theorem measurableSet_inter_of_subset {I J S : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hJ : Hyperext.IsHyperfinite J)
    (hJI : J ⊆ I) (hS : MeasurableSet[loebMeasurableSpace hJ] S) :
    MeasurableSet[loebMeasurableSpace hI] (S ∩ J) := by
  have hS' : (loebOuterMeasure hJ).IsCaratheodory S := by
    rwa [loebMeasurableSpace_def] at hS
  rw [loebMeasurableSpace_def]
  change (loebOuterMeasure hI).IsCaratheodory (S ∩ J)
  rw [OuterMeasure.isCaratheodory_iff_le']
  intro T
  have hJ_car : (loebOuterMeasure hI).IsCaratheodory J :=
    isCaratheodory_loebOuterMeasure_of_isInternal hI hJ.isInternal
  have hT_split : loebOuterMeasure hI (T ∩ J) + loebOuterMeasure hI (T \ J) =
      loebOuterMeasure hI T := (hJ_car T).symm
  have hdiff_sub : T \ (S ∩ J) ⊆ ((T \ S) ∩ J) ∪ (T \ J) := by
    intro x ⟨hxT, hxnot⟩
    by_cases hxJ : x ∈ J
    · exact Or.inl ⟨⟨hxT, fun hxS ↦ hxnot ⟨hxS, hxJ⟩⟩, hxJ⟩
    · exact Or.inr ⟨hxT, hxJ⟩
  have hdiff_le : loebOuterMeasure hI (T \ (S ∩ J)) ≤
      loebOuterMeasure hI ((T \ S) ∩ J) + loebOuterMeasure hI (T \ J) :=
    (measure_mono hdiff_sub).trans (measure_union_le _ _)
  have hinter_eq : T ∩ (S ∩ J) = (T ∩ S) ∩ J := by
    ext x; simp [and_assoc]
  have hres : loebOuterMeasure hI ((T ∩ S) ∩ J) + loebOuterMeasure hI ((T \ S) ∩ J) =
      loebOuterMeasure hI (T ∩ J) := by
    rw [loebOuterMeasure_inter_eq_mul hI hJ hJI (T ∩ S),
      loebOuterMeasure_inter_eq_mul hI hJ hJI (T \ S),
      loebOuterMeasure_inter_eq_mul hI hJ hJI T, ← mul_add, (hS' T).symm]
  calc loebOuterMeasure hI (T ∩ (S ∩ J)) + loebOuterMeasure hI (T \ (S ∩ J))
      ≤ loebOuterMeasure hI ((T ∩ S) ∩ J) +
          (loebOuterMeasure hI ((T \ S) ∩ J) + loebOuterMeasure hI (T \ J)) := by
        rw [hinter_eq]
        exact add_le_add_right hdiff_le _
    _ = (loebOuterMeasure hI ((T ∩ S) ∩ J) + loebOuterMeasure hI ((T \ S) ∩ J)) +
          loebOuterMeasure hI (T \ J) := (add_assoc _ _ _).symm
    _ = loebOuterMeasure hI (T ∩ J) + loebOuterMeasure hI (T \ J) := by rw [hres]
    _ = loebOuterMeasure hI T := hT_split

/-- When `J ⊆ I` has positive Loeb premeasure in `I`, every `loebMeasurableSpace hI`-measurable
set is also `loebMeasurableSpace hJ`-measurable. -/
theorem measurableSet_of_subset_of_pos {I J S : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hJ : Hyperext.IsHyperfinite J)
    (hJI : J ⊆ I) (hpos : 0 < loebPremeasure hI hJ)
    (hS : MeasurableSet[loebMeasurableSpace hI] S) :
    MeasurableSet[loebMeasurableSpace hJ] S := by
  have hS' : (loebOuterMeasure hI).IsCaratheodory S := by
    rwa [loebMeasurableSpace_def] at hS
  rw [loebMeasurableSpace_def]
  change (loebOuterMeasure hJ).IsCaratheodory S
  rw [OuterMeasure.isCaratheodory_iff_le']
  intro T
  have htop : loebPremeasure hI hJ ≠ ⊤ :=
    ne_of_lt ((loebPremeasure_le_one hI hJ hJI).trans_lt ENNReal.one_lt_top)
  rw [← ENNReal.mul_le_mul_iff_right hpos.ne' htop, mul_add,
    ← loebOuterMeasure_inter_eq_mul hI hJ hJI (T ∩ S),
    ← loebOuterMeasure_inter_eq_mul hI hJ hJI (T \ S),
    ← loebOuterMeasure_inter_eq_mul hI hJ hJI T]
  have h1 : (T ∩ S) ∩ J = (T ∩ J) ∩ S := by ext x; simp only [Set.mem_inter_iff]; tauto
  have h2 : (T \ S) ∩ J = (T ∩ J) \ S := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_sdiff]; tauto
  rw [h1, h2]
  exact (hS' (T ∩ J)).ge

/-- Multiplicative subspace compatibility of `loebMeasure` for `loebMeasurableSpace hJ`-measurable
sets `S` and hyperfinite `J ⊆ I`. -/
theorem loebMeasure_inter_eq_mul {I J S : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hJ : Hyperext.IsHyperfinite J)
    (hJI : J ⊆ I) (hS : MeasurableSet[loebMeasurableSpace hJ] S) :
    loebMeasure hI (S ∩ J) = loebPremeasure hI hJ * loebMeasure hJ S := by
  rw [loebMeasure_apply hI (measurableSet_inter_of_subset hI hJ hJI hS),
    loebMeasure_apply hJ hS, loebOuterMeasure_inter_eq_mul hI hJ hJI S]

/-- For `S ⊆ J ⊆ I` with `S` measurable in `loebMeasurableSpace hJ`, `loebMeasure hI S` rescales
`loebMeasure hJ S` by `loebPremeasure hI hJ`. -/
theorem loebMeasure_eq_mul_of_subset {I J S : Set (Hyperext X)}
    (hI : Hyperext.IsHyperfinite I) (hJ : Hyperext.IsHyperfinite J)
    (hJI : J ⊆ I) (hSJ : S ⊆ J) (hS : MeasurableSet[loebMeasurableSpace hJ] S) :
    loebMeasure hI S = loebPremeasure hI hJ * loebMeasure hJ S := by
  conv_lhs => rw [← Set.inter_eq_left.mpr hSJ]
  exact loebMeasure_inter_eq_mul hI hJ hJI hS

end LoebMeasure

/-! ### Hyperfinite grid `{K ≤ N}` and standard-part Lebesgue pushforward on `[0, 1]` -/

namespace Hypernat

private lemma Iic_ofSeq_eq (n : ℕ → ℕ) :
    Set.Iic (Hyperext.ofSeq n) = Hyperext.hyperfiniteSet (fun i ↦ Finset.range (n i + 1)) := by
  ext K
  rcases Hyperext.ofSeq_surjective K with ⟨k, rfl⟩
  rw [Set.mem_Iic, Hyperext.mem_hyperfiniteSet_ofSeq, Hyperext.ofSeq_def, Hyperext.ofSeq_def,
    Filter.Germ.coe_le]
  exact Filter.eventually_congr
    (Filter.Eventually.of_forall fun _ ↦ Nat.lt_succ_iff.symm.trans Finset.mem_range.symm)

/-- For any hypernatural `N`, the initial segment `Set.Iic N = {K : Hypernat | K ≤ N}` is
hyperfinite. -/
theorem isHyperfinite_Iic (N : Hypernat) : Hyperext.IsHyperfinite (Set.Iic N) := by
  obtain ⟨n, rfl⟩ := Hyperext.ofSeq_surjective N
  rw [Iic_ofSeq_eq]
  exact Hyperext.isHyperfinite_hyperfiniteSet _

/-- The internal cardinality of `Set.Iic N = {K : Hypernat | K ≤ N}` is `N + 1`. -/
@[simp]
theorem internalCard_Iic (N : Hypernat) :
    Hyperext.internalCard (isHyperfinite_Iic N) = N + 1 := by
  obtain ⟨n, rfl⟩ := Hyperext.ofSeq_surjective N
  rw [Hyperext.internalCard_eq_ofSeq (isHyperfinite_Iic _) (Iic_ofSeq_eq n),
    Hyperext.ofSeq_def, Hyperext.ofSeq_def]
  change ((fun i ↦ (Finset.range (n i + 1)).card : ℕ → ℕ) : Hypernat) =
    ((fun i ↦ n i + 1 : ℕ → ℕ) : Hypernat)
  exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun i ↦ Finset.card_range (n i + 1))

end Hypernat

/-- Standard-part rescaling map `K ↦ \mathrm{st}(K / N)` sending the hyperfinite grid
`Set.Iic N = {0, 1, ..., N}` into `[0, 1]`. -/
noncomputable def gridScaleMap (N K : Hypernat) : ℝ :=
  ArchimedeanClass.stdPart (K.toHyperreal / N.toHyperreal)

/-- Unapplied definitional expansion of `gridScaleMap`. -/
theorem gridScaleMap_def (N : Hypernat) :
    gridScaleMap N = fun K ↦ ArchimedeanClass.stdPart (K.toHyperreal / N.toHyperreal) := by
  unfold gridScaleMap; rfl

/-- Applied evaluation of `gridScaleMap`. -/
@[simp]
theorem gridScaleMap_apply (N K : Hypernat) :
    gridScaleMap N K = ArchimedeanClass.stdPart (K.toHyperreal / N.toHyperreal) := by
  unfold gridScaleMap; rfl

private lemma mk_gridRatio_nonneg {N K : Hypernat} (hKN : K ∈ Set.Iic N) :
    0 ≤ ArchimedeanClass.mk (K.toHyperreal / N.toHyperreal) := by
  have h0 : (0 : ℝ*) ≤ K.toHyperreal / N.toHyperreal :=
    div_nonneg (Hypernat.toHyperreal_nonneg K) (Hypernat.toHyperreal_nonneg N)
  have h1 : K.toHyperreal / N.toHyperreal ≤ 1 := by
    by_cases hN0 : N.toHyperreal = 0
    · rw [hN0, div_zero]; exact zero_le_one
    · rw [div_le_one (lt_of_le_of_ne (Hypernat.toHyperreal_nonneg N) (Ne.symm hN0))]
      exact Hypernat.toHyperreal_le_iff.mpr hKN
  exact ArchimedeanClass.mk_nonneg_of_le_of_le_of_archimedean Hyperreal.coeRingHom
    (r := 0) (s := 1) (by simpa using h0) (by simpa using h1)

/-- `gridScaleMap N` maps `Set.Iic N = {K : Hypernat | K ≤ N}` into `[0, 1]`. -/
theorem gridScaleMap_mem_Icc {N K : Hypernat} (hKN : K ∈ Set.Iic N) :
    gridScaleMap N K ∈ Set.Icc (0 : ℝ) 1 := by
  rw [gridScaleMap_apply, Set.mem_Icc]
  refine ⟨ArchimedeanClass.stdPart_nonneg
    (div_nonneg (Hypernat.toHyperreal_nonneg K) (Hypernat.toHyperreal_nonneg N)), ?_⟩
  have h1 : K.toHyperreal / N.toHyperreal ≤ 1 := by
    by_cases hN0 : N.toHyperreal = 0
    · rw [hN0, div_zero]; exact zero_le_one
    · rw [div_le_one (lt_of_le_of_ne (Hypernat.toHyperreal_nonneg N) (Ne.symm hN0))]
      exact Hypernat.toHyperreal_le_iff.mpr hKN
  exact ArchimedeanClass.stdPart_le_of_le Hyperreal.coeRingHom (r := 1)
    (mk_gridRatio_nonneg hKN) (by simpa using h1)

private lemma isInternal_toHyperreal_le (y : ℝ*) :
    Hyperext.IsInternal {K : Hypernat | K.toHyperreal ≤ y} := by
  obtain ⟨g, rfl⟩ := Quot.exists_rep y
  have heq : {K : Hypernat | K.toHyperreal ≤ Hyperreal.ofSeq g} =
      Hyperext.internalSet (fun i ↦ {m : ℕ | (m : ℝ) ≤ g i}) := by
    ext K
    rcases Hyperext.ofSeq_surjective K with ⟨m, rfl⟩
    rw [Set.mem_ofPred_eq, Hyperext.mem_internalSet_ofSeq, Hypernat.toHyperreal_ofSeq]
    exact Hyperreal.ofSeq_le_ofSeq
  change Hyperext.IsInternal {K : Hypernat | K.toHyperreal ≤ Hyperreal.ofSeq g}
  rw [heq]
  exact Hyperext.isInternal_internalSet _

/-- `gridScaleMap N` is measurable from
`(Hypernat, loebMeasurableSpace (Hypernat.isHyperfinite_Iic N))` to `ℝ` with its Borel
σ-algebra. -/
theorem measurable_gridScaleMap (N : Hypernat) :
    @Measurable Hypernat ℝ (loebMeasurableSpace (Hypernat.isHyperfinite_Iic N)) _
      (gridScaleMap N) := by
  let hI := Hypernat.isHyperfinite_Iic N
  let : MeasurableSpace Hypernat := loebMeasurableSpace hI
  refine measurable_of_Iic fun b ↦ ?_
  rw [← Set.inter_union_sdiff (gridScaleMap N ⁻¹' Set.Iic b) (Set.Iic N)]
  refine MeasurableSet.union ?_
    (measurableSet_of_subset_compl hI (Set.sdiff_subset_compl _ _))
  by_cases hN0 : N = 0
  · subst hN0
    by_cases hb : 0 ≤ b
    · have heq : gridScaleMap 0 ⁻¹' Set.Iic b ∩ Set.Iic 0 = Set.Iic 0 := by ext K; simp [hb]
      rw [heq]; exact measurableSet_of_isInternal hI hI.isInternal
    · have heq : gridScaleMap 0 ⁻¹' Set.Iic b ∩ Set.Iic 0 = ∅ := by ext K; simp [hb]
      rw [heq]; exact MeasurableSet.empty
  · have hNpos : 0 < N.toHyperreal :=
      Hypernat.toHyperreal_pos_iff.mpr
        (lt_of_le_of_ne (bot_le : (0 : Hypernat) ≤ N) (Ne.symm hN0))
    have heq : gridScaleMap N ⁻¹' Set.Iic b ∩ Set.Iic N =
        Set.Iic N ∩ ⋂ k : ℕ, {K : Hypernat |
          K.toHyperreal ≤ ((b + 1 / (k + 1 : ℝ) : ℝ) : ℝ*) * N.toHyperreal} := by
      ext K
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_iInter,
        Set.mem_ofPred_eq, gridScaleMap_apply]
      constructor
      · rintro ⟨hstd, hKN⟩
        refine ⟨hKN, fun k ↦ ?_⟩
        have hlt_b : ArchimedeanClass.stdPart (K.toHyperreal / N.toHyperreal) <
            b + 1 / (k + 1 : ℝ) := by
          have hkpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
          linarith
        have hlt_hr : K.toHyperreal / N.toHyperreal < ((b + 1 / (k + 1 : ℝ) : ℝ) : ℝ*) :=
          ArchimedeanClass.lt_of_stdPart_lt Hyperreal.coeRingHom (mk_gridRatio_nonneg hKN) hlt_b
        exact ((div_lt_iff₀ hNpos).mp hlt_hr).le
      · rintro ⟨hKN, hall⟩
        refine ⟨?_, hKN⟩
        by_contra hnot
        push Not at hnot
        set r := ArchimedeanClass.stdPart (K.toHyperreal / N.toHyperreal)
        rcases exists_nat_one_div_lt (sub_pos.mpr hnot) with ⟨k, hk⟩
        have hle_k : K.toHyperreal / N.toHyperreal ≤ ((b + 1 / (k + 1 : ℝ) : ℝ) : ℝ*) :=
          (div_le_iff₀ hNpos).mpr (hall k)
        have hstd_le : r ≤ b + 1 / (k + 1 : ℝ) :=
          ArchimedeanClass.stdPart_le_of_le Hyperreal.coeRingHom (mk_gridRatio_nonneg hKN) hle_k
        linarith
    rw [heq]
    exact (measurableSet_of_isInternal hI hI.isInternal).inter
      (MeasurableSet.iInter fun _ ↦
        measurableSet_of_isInternal hI (isInternal_toHyperreal_le _))

/-- Every Borel subset `E ⊆ ℝ` has Loeb-measurable restricted preimage
`gridScaleMap N ⁻¹' E ∩ Set.Iic N`. -/
theorem measurableSet_preimage_gridScaleMap_inter_Iic (N : Hypernat) {E : Set ℝ}
    (hE : MeasurableSet E) :
    MeasurableSet[loebMeasurableSpace (Hypernat.isHyperfinite_Iic N)]
      (gridScaleMap N ⁻¹' E ∩ Set.Iic N) := by
  let hI := Hypernat.isHyperfinite_Iic N
  let : MeasurableSpace Hypernat := loebMeasurableSpace hI
  exact ((measurable_gridScaleMap N) hE).inter (measurableSet_of_isInternal hI hI.isInternal)

private lemma loebMeasure_gridScaleMap_Iic_of_mem_Icc {N : Hypernat} (hN : Hypernat.IsInfinite N)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    loebMeasure (Hypernat.isHyperfinite_Iic N) (gridScaleMap N ⁻¹' Set.Iic b) =
      ENNReal.ofReal b := by
  let hI := Hypernat.isHyperfinite_Iic N
  let : MeasurableSpace Hypernat := loebMeasurableSpace hI
  obtain ⟨n, rfl⟩ := Hyperext.ofSeq_surjective N
  have hN_tendsto : Tendsto n (hyperfilter ℕ : Filter ℕ) atTop :=
    Hypernat.isInfinite_ofSeq_iff.mp hN
  have hNpos : 0 < Hypernat.toHyperreal (Hyperext.ofSeq n) :=
    Hypernat.toHyperreal_pos_iff.mpr ((Hypernat.isInfinite_def _).mp hN 0)
  have h1_hr : Hypernat.toHyperreal 1 = Hyperreal.ofSeq (fun _ ↦ 1) := by
    have h1 : (1 : Hypernat) = Hyperext.ofSeq (fun _ ↦ 1) := by rw [Hyperext.ofSeq_def]; rfl
    rw [h1, Hypernat.toHyperreal_ofSeq, Nat.cast_one]
  rw [← loebMeasure_inter_self hI]
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set δ : ℝ := (ε : ℝ) / 2
    have hδ : 0 < δ := by positivity
    let F_up : ℕ → Finset ℕ := fun i ↦ Finset.range (min (n i) ⌊(b + δ) * (n i : ℝ)⌋₊ + 1)
    let B_up : Set Hypernat := Hyperext.hyperfiniteSet F_up
    have hB_up : Hyperext.IsHyperfinite B_up := Hyperext.isHyperfinite_hyperfiniteSet F_up
    have hB_up_sub : B_up ⊆ Set.Iic (Hyperext.ofSeq n) := by
      intro K hK
      rcases Hyperext.ofSeq_surjective K with ⟨k, rfl⟩
      rw [Hyperext.mem_hyperfiniteSet_ofSeq] at hK
      rw [Set.mem_Iic, Hyperext.ofSeq_def, Hyperext.ofSeq_def, Filter.Germ.coe_le]
      exact hK.mono fun i hi ↦
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans (min_le_left _ _)
    have hcov : gridScaleMap (Hyperext.ofSeq n) ⁻¹' Set.Iic b ∩ Set.Iic (Hyperext.ofSeq n) ⊆
        B_up := by
      intro K ⟨hKb, hKN⟩
      have hKb' : ArchimedeanClass.stdPart
          (K.toHyperreal / Hypernat.toHyperreal (Hyperext.ofSeq n)) ≤ b := by
        simpa only [Set.mem_preimage, Set.mem_Iic, gridScaleMap_apply] using hKb
      have hlt_b : ArchimedeanClass.stdPart
          (K.toHyperreal / Hypernat.toHyperreal (Hyperext.ofSeq n)) < b + δ :=
        lt_of_le_of_lt hKb' (by linarith)
      have hlt_hr : K.toHyperreal / Hypernat.toHyperreal (Hyperext.ofSeq n) <
          ((b + δ : ℝ) : ℝ*) :=
        ArchimedeanClass.lt_of_stdPart_lt Hyperreal.coeRingHom (mk_gridRatio_nonneg hKN) hlt_b
      have hle_mul :
          K.toHyperreal ≤ ((b + δ : ℝ) : ℝ*) * Hypernat.toHyperreal (Hyperext.ofSeq n) :=
        ((div_lt_iff₀ hNpos).mp hlt_hr).le
      rcases Hyperext.ofSeq_surjective K with ⟨k, rfl⟩
      rw [Set.mem_Iic, Hyperext.ofSeq_def, Hyperext.ofSeq_def, Filter.Germ.coe_le] at hKN
      rw [Hypernat.toHyperreal_ofSeq, Hypernat.toHyperreal_ofSeq] at hle_mul
      have hae_mul : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), (k i : ℝ) ≤ (b + δ) * (n i : ℝ) :=
        Hyperreal.ofSeq_le_ofSeq.mp hle_mul
      rw [Hyperext.mem_hyperfiniteSet_ofSeq]
      exact (hKN.and hae_mul).mono fun i ⟨hki_n, hki_b⟩ ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hki_n (Nat.le_floor hki_b)))
    have hpre_le : loebPremeasure hI hB_up ≤ ENNReal.ofReal (b + 2 * δ) := by
      rw [loebPremeasure_def]
      apply ENNReal.ofReal_le_ofReal
      refine ArchimedeanClass.stdPart_le_of_le Hyperreal.coeRingHom
        (mk_ratio_nonneg hI hB_up hB_up_sub) ?_
      rw [Hypernat.internalCard_Iic, Hyperext.internalCard_hyperfiniteSet,
        Hypernat.toHyperreal_add, Hypernat.toHyperreal_ofSeq, Hypernat.toHyperreal_ofSeq, h1_hr]
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
      have hae_large : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), M ≤ n i :=
        hN_tendsto.eventually_ge_atTop M
      refine Hyperreal.ofSeq_le_ofSeq.mpr (hae_large.mono fun i hMi ↦ ?_)
      change ((F_up i).card : ℝ) / ((n i : ℝ) + 1) ≤ b + 2 * δ
      have hni_pos : (0 : ℝ) < (n i : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hni_pos]
      have hcard_le : ((F_up i).card : ℝ) ≤ (b + δ) * (n i : ℝ) + 1 := by
        simp only [F_up, Finset.card_range, Nat.cast_add, Nat.cast_one]
        have hmin_le : ((min (n i) ⌊(b + δ) * (n i : ℝ)⌋₊ : ℕ) : ℝ) ≤
            (⌊(b + δ) * (n i : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
        have hfl_le : (⌊(b + δ) * (n i : ℝ)⌋₊ : ℝ) ≤ (b + δ) * (n i : ℝ) :=
          Nat.floor_le (by positivity)
        linarith
      have h1_le_δ : (1 : ℝ) ≤ δ * ((n i : ℝ) + 1) := by
        have hMn : (1 / δ : ℝ) < (n i : ℝ) + 1 :=
          lt_of_lt_of_le hM (by exact_mod_cast Nat.le_succ_of_le hMi)
        have := (div_lt_iff₀ hδ).mp hMn
        linarith
      nlinarith
    have h2δ : b + 2 * δ = b + (ε : ℝ) := by dsimp [δ]; ring
    calc loebMeasure hI
          (gridScaleMap (Hyperext.ofSeq n) ⁻¹' Set.Iic b ∩ Set.Iic (Hyperext.ofSeq n))
        ≤ loebMeasure hI B_up := loebMeasure_mono hI hcov
      _ = loebPremeasure hI hB_up := loebMeasure_eq_loebPremeasure hI hB_up hB_up_sub
      _ ≤ ENNReal.ofReal (b + 2 * δ) := hpre_le
      _ = ENNReal.ofReal (b + (ε : ℝ)) := by rw [h2δ]
      _ = ENNReal.ofReal b + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add hb0 (by positivity), ENNReal.ofReal_coe_nnreal]
  · by_cases hb_pos : 0 < b
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      set δ : ℝ := min (b / 2) ((ε : ℝ) / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hb_pos) (by positivity)
      have hbd_nonneg : 0 ≤ b - δ := by
        have : δ ≤ b / 2 := min_le_left _ _
        linarith
      let F_lo : ℕ → Finset ℕ := fun i ↦ Finset.range (⌊(b - δ) * (n i : ℝ)⌋₊ + 1)
      let B_lo : Set Hypernat := Hyperext.hyperfiniteSet F_lo
      have hB_lo : Hyperext.IsHyperfinite B_lo := Hyperext.isHyperfinite_hyperfiniteSet F_lo
      have hB_lo_sub : B_lo ⊆ Set.Iic (Hyperext.ofSeq n) := by
        intro K hK
        rcases Hyperext.ofSeq_surjective K with ⟨k, rfl⟩
        rw [Hyperext.mem_hyperfiniteSet_ofSeq] at hK
        rw [Set.mem_Iic, Hyperext.ofSeq_def, Hyperext.ofSeq_def, Filter.Germ.coe_le]
        refine hK.mono fun i hi ↦ ?_
        have hki : k i ≤ ⌊(b - δ) * (n i : ℝ)⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        refine hki.trans (Nat.floor_le_of_le ?_)
        exact mul_le_of_le_one_left (Nat.cast_nonneg (n i)) (by linarith)
      have hsub_lo : B_lo ⊆
          gridScaleMap (Hyperext.ofSeq n) ⁻¹' Set.Iic b ∩ Set.Iic (Hyperext.ofSeq n) := by
        intro K hK
        have hKN : K ∈ Set.Iic (Hyperext.ofSeq n) := hB_lo_sub hK
        refine ⟨?_, hKN⟩
        rw [Set.mem_preimage, Set.mem_Iic, gridScaleMap_apply]
        have hle_hr : K.toHyperreal / Hypernat.toHyperreal (Hyperext.ofSeq n) ≤
            ((b - δ : ℝ) : ℝ*) := by
          rw [div_le_iff₀ hNpos]
          rcases Hyperext.ofSeq_surjective K with ⟨k, rfl⟩
          rw [Hyperext.mem_hyperfiniteSet_ofSeq] at hK
          rw [Hypernat.toHyperreal_ofSeq, Hypernat.toHyperreal_ofSeq]
          refine Hyperreal.ofSeq_le_ofSeq.mpr (hK.mono fun i hi ↦ ?_)
          have hki : (k i : ℝ) ≤ (⌊(b - δ) * (n i : ℝ)⌋₊ : ℝ) :=
            Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
          exact hki.trans (Nat.floor_le (mul_nonneg hbd_nonneg (Nat.cast_nonneg (n i))))
        exact (ArchimedeanClass.stdPart_le_of_le Hyperreal.coeRingHom
          (mk_gridRatio_nonneg hKN) hle_hr).trans (by linarith)
      have hpre_ge : ENNReal.ofReal (b - 2 * δ) ≤ loebPremeasure hI hB_lo := by
        rw [loebPremeasure_def]
        apply ENNReal.ofReal_le_ofReal
        obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
        have hae_large : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), M ≤ n i :=
          hN_tendsto.eventually_ge_atTop M
        have hrat_ge : ((b - 2 * δ : ℝ) : ℝ*) ≤
            (Hyperext.internalCard hB_lo).toHyperreal /
              (Hyperext.internalCard hI).toHyperreal := by
          rw [Hypernat.internalCard_Iic, Hyperext.internalCard_hyperfiniteSet,
            Hypernat.toHyperreal_add, Hypernat.toHyperreal_ofSeq, Hypernat.toHyperreal_ofSeq,
            h1_hr]
          refine Hyperreal.ofSeq_le_ofSeq.mpr (hae_large.mono fun i hMi ↦ ?_)
          change b - 2 * δ ≤ ((F_lo i).card : ℝ) / ((n i : ℝ) + 1)
          have hni_pos : (0 : ℝ) < (n i : ℝ) + 1 := by positivity
          rw [le_div_iff₀ hni_pos]
          have hcard_gt : (b - δ) * (n i : ℝ) < ((F_lo i).card : ℝ) := by
            simp only [F_lo, Finset.card_range, Nat.cast_add, Nat.cast_one]
            exact Nat.lt_floor_add_one ((b - δ) * (n i : ℝ))
          have h1_le_δ : (1 : ℝ) ≤ δ * ((n i : ℝ) + 1) := by
            have hMn : (1 / δ : ℝ) < (n i : ℝ) + 1 :=
              lt_of_lt_of_le hM (by exact_mod_cast Nat.le_succ_of_le hMi)
            have := (div_lt_iff₀ hδ_pos).mp hMn
            linarith
          have hbd1 : b - δ ≤ 1 := by linarith
          nlinarith
        have hmk_const : 0 ≤ ArchimedeanClass.mk ((b - 2 * δ : ℝ) : ℝ*) := by
          by_cases h0 : b - 2 * δ = 0
          · simp [h0]
          · rw [Hyperreal.archimedeanClassMk_coe h0]
        have hmono := ArchimedeanClass.stdPart_monotoneOn hmk_const
          (mk_ratio_nonneg hI hB_lo hB_lo_sub) hrat_ge
        rwa [Hyperreal.stdPart_coe] at hmono
      have hle_add : ENNReal.ofReal b ≤ ENNReal.ofReal (b - 2 * δ) + (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_add (by have : δ ≤ b / 2 := min_le_left _ _; linarith) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hδ_le : δ ≤ (ε : ℝ) / 2 := min_le_right _ _
        linarith
      exact hle_add.trans (add_le_add_left
        (hpre_ge.trans ((loebMeasure_eq_loebPremeasure hI hB_lo hB_lo_sub).symm.le.trans
          (loebMeasure_mono hI hsub_lo))) _)
    · have hb_eq : b = 0 := le_antisymm (not_lt.mp hb_pos) hb0
      rw [hb_eq, ENNReal.ofReal_zero]
      exact bot_le

/-- Pushing forward the Loeb probability measure on the hyperfinite grid
`Set.Iic N = {K : Hypernat | K ≤ N}` (for infinite `N`) along `K ↦ \mathrm{st}(K / N)` recovers
Lebesgue measure restricted to `[0, 1]`. -/
theorem map_stdPart_loebMeasure_grid_Icc {N : Hypernat} (hN : Hypernat.IsInfinite N) :
    @Measure.map Hypernat ℝ (loebMeasurableSpace (Hypernat.isHyperfinite_Iic N)) _
      (gridScaleMap N) (loebMeasure (Hypernat.isHyperfinite_Iic N)) =
      MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) := by
  let hI := Hypernat.isHyperfinite_Iic N
  let : MeasurableSpace Hypernat := loebMeasurableSpace hI
  have hne : (Set.Iic N).Nonempty := Set.nonempty_Iic
  have : IsProbabilityMeasure (loebMeasure hI) := isProbabilityMeasure_loebMeasure hI hne
  have hmeas : Measurable (gridScaleMap N) := measurable_gridScaleMap N
  have : IsFiniteMeasure (Measure.map (gridScaleMap N) (loebMeasure hI)) :=
    Measure.isFiniteMeasure_map (loebMeasure hI) (gridScaleMap N)
  refine Measure.ext_of_Iic _ _ fun b ↦ ?_
  rw [Measure.map_apply hmeas measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  by_cases hb0 : b < 0
  · have hemp_real : Set.Iic b ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_and]; intro hxb hx0 _; linarith
    rw [hemp_real, measure_empty]
    have hsub_compl : gridScaleMap N ⁻¹' Set.Iic b ⊆ (Set.Iic N)ᶜ := by
      intro K hKb hKN
      have h0 := (gridScaleMap_mem_Icc hKN).1
      have hle : gridScaleMap N K ≤ b := hKb
      linarith
    refine le_antisymm ?_ bot_le
    exact (loebMeasure_mono hI hsub_compl).trans (loebMeasure_compl_self hI).le
  · push Not at hb0
    by_cases hb1 : b ≤ 1
    · have hinter : Set.Iic b ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 b := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hb1⟩⟩
      rw [hinter, Real.volume_Icc, sub_zero]
      exact loebMeasure_gridScaleMap_Iic_of_mem_Icc hN hb0 hb1
    · push Not at hb1
      have hinter : Set.Iic b ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨h0, h1⟩ ↦ ⟨h1.trans hb1.le, h0, h1⟩⟩
      rw [hinter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
      have hsub : Set.Iic N ⊆ gridScaleMap N ⁻¹' Set.Iic b := fun K hKN ↦
        (gridScaleMap_mem_Icc hKN).2.trans hb1.le
      refine le_antisymm prob_le_one ?_
      calc (1 : ℝ≥0∞) = loebMeasure hI (Set.Iic N) := (loebMeasure_self hI hne).symm
        _ ≤ loebMeasure hI (gridScaleMap N ⁻¹' Set.Iic b) := loebMeasure_mono hI hsub

/-- For any infinite `N : Hypernat` and any Borel set `E ⊆ ℝ`, the Loeb measure of
`gridScaleMap N ⁻¹' E ∩ Set.Iic N` equals the Lebesgue measure of `E ∩ [0, 1]`. -/
theorem loebMeasure_gridScaleMap_preimage_inter_Iic {N : Hypernat} (hN : Hypernat.IsInfinite N)
    {E : Set ℝ} (hE : MeasurableSet E) :
    loebMeasure (Hypernat.isHyperfinite_Iic N) (gridScaleMap N ⁻¹' E ∩ Set.Iic N) =
      MeasureTheory.volume (E ∩ Set.Icc (0 : ℝ) 1) := by
  let hI := Hypernat.isHyperfinite_Iic N
  let : MeasurableSpace Hypernat := loebMeasurableSpace hI
  rw [loebMeasure_inter_self hI, ← Measure.map_apply (measurable_gridScaleMap N) hE,
    map_stdPart_loebMeasure_grid_Icc hN, Measure.restrict_apply hE]

/-- For any infinite `N : Hypernat` and `a, b ∈ [0, 1]` (or `0 ≤ a` and `b ≤ 1`), the Loeb measure
of `{K ∈ Set.Iic N | gridScaleMap N K ∈ [a, b]}` equals `ENNReal.ofReal (b - a)`. -/
theorem loebMeasure_gridScaleMap_Icc {N : Hypernat} (hN : Hypernat.IsInfinite N)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    loebMeasure (Hypernat.isHyperfinite_Iic N)
        {K ∈ Set.Iic N | gridScaleMap N K ∈ Set.Icc a b} =
      ENNReal.ofReal (b - a) := by
  have hset : {K ∈ Set.Iic N | gridScaleMap N K ∈ Set.Icc a b} =
      gridScaleMap N ⁻¹' Set.Icc a b ∩ Set.Iic N := by
    ext K; simp [and_comm]
  have hinter : Set.Icc a b ∩ Set.Icc (0 : ℝ) 1 = Set.Icc a b :=
    Set.inter_eq_left.mpr fun _ ⟨hxa, hxb⟩ ↦ ⟨ha.trans hxa, hxb.trans hb⟩
  rw [hset, loebMeasure_gridScaleMap_preimage_inter_Iic hN measurableSet_Icc, hinter,
    Real.volume_Icc]

/-- For any infinite `N : Hypernat` and `0 ≤ a`, `b ≤ 1`, the Loeb outer measure of
`{K ∈ Set.Iic N | gridScaleMap N K ∈ [a, b]}` equals `ENNReal.ofReal (b - a)`. -/
theorem loebOuterMeasure_gridScaleMap_Icc {N : Hypernat} (hN : Hypernat.IsInfinite N)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    loebOuterMeasure (Hypernat.isHyperfinite_Iic N)
        {K ∈ Set.Iic N | gridScaleMap N K ∈ Set.Icc a b} =
      ENNReal.ofReal (b - a) := by
  have hset : {K ∈ Set.Iic N | gridScaleMap N K ∈ Set.Icc a b} =
      gridScaleMap N ⁻¹' Set.Icc a b ∩ Set.Iic N := by
    ext K; simp [and_comm]
  rw [← loebMeasure_apply (Hypernat.isHyperfinite_Iic N)
    (hset ▸ measurableSet_preimage_gridScaleMap_inter_Iic N measurableSet_Icc)]
  exact loebMeasure_gridScaleMap_Icc hN ha hb

/-! ### Non-vacuity and strict σ-algebra extension witnesses -/

/-- Positive non-vacuity witness: on the hyperfinite interval `I = {0, 1, ..., 2N - 1}` with
infinite `N = [n ↦ n + 1]`, the lower half `B = {0, 1, ..., N - 1}` is hyperfinite of infinite
internal cardinality and has Loeb measure `1 / 2`. -/
theorem loebMeasure_hyperfiniteInterval_witness :
    let F : ℕ → Finset ℕ := fun n ↦ Finset.range (2 * (n + 1))
    let G : ℕ → Finset ℕ := fun n ↦ Finset.range (n + 1)
    let I : Set Hypernat := Hyperext.hyperfiniteSet F
    let B : Set Hypernat := Hyperext.hyperfiniteSet G
    let hI : Hyperext.IsHyperfinite I := Hyperext.isHyperfinite_hyperfiniteSet F
    I.Nonempty ∧
      Hypernat.IsInfinite (Hyperext.internalCard hI) ∧
      B ⊆ I ∧
      loebMeasure hI B = ENNReal.ofReal (1 / 2) := by
  intro F G I B hI
  have hB : Hyperext.IsHyperfinite B := Hyperext.isHyperfinite_hyperfiniteSet G
  have hne : I.Nonempty := by
    refine ⟨Hyperext.coe 0, ?_⟩
    change Hyperext.coe 0 ∈ Hyperext.hyperfiniteSet F
    rw [Hyperext.mem_hyperfiniteSet_coe]
    exact Filter.Eventually.of_forall fun n ↦ Finset.mem_range.mpr (by omega)
  have hBI : B ⊆ I :=
    Hyperext.hyperfiniteSet_subset_iff.mpr <| Filter.Eventually.of_forall fun _ _ ha ↦
      Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega)
  refine ⟨hne, ?_, hBI, ?_⟩
  · rw [Hyperext.internalCard_hyperfiniteSet, Hypernat.isInfinite_ofSeq_iff]
    refine Filter.Tendsto.mono_left ?_ Nat.hyperfilter_le_atTop
    rw [Filter.tendsto_atTop]
    intro b
    refine Filter.eventually_atTop.mpr ⟨b, fun n hn ↦ ?_⟩
    rw [Finset.card_range]
    omega
  · rw [loebMeasure_apply_of_isHyperfinite hI hB hBI,
      Hyperext.internalCard_hyperfiniteSet, Hyperext.internalCard_hyperfiniteSet,
      Hypernat.toHyperreal_ofSeq, Hypernat.toHyperreal_ofSeq]
    have hratio :
        Hyperreal.ofSeq (fun n ↦ ((G n).card : ℝ)) / Hyperreal.ofSeq (fun n ↦ ((F n).card : ℝ)) =
          ((1 / 2 : ℝ) : ℝ*) := by
      refine Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun n ↦ ?_)
      change ((G n).card : ℝ) / ((F n).card : ℝ) = (1 / 2 : ℝ)
      simp only [G, F, Finset.card_range, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_add, Nat.cast_one]
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hpos]
    rw [hratio, Hyperreal.stdPart_coe]

/-- Sharpness witness: on the infinite hyperfinite grid `Set.Iic (Hyperext.ofSeq id)`, the
standard copy `Set.range Hyperext.coe` is Loeb measurable of Loeb measure `0`, yet is not internal
(so the Loeb σ-algebra strictly extends the algebra of internal subsets). -/
theorem exists_loebMeasurable_not_isInternal_witness :
    let hI := Hypernat.isHyperfinite_Iic (Hyperext.ofSeq id)
    MeasurableSet[loebMeasurableSpace hI] (Set.range (Hyperext.coe : ℕ → Hypernat)) ∧
      loebMeasure hI (Set.range (Hyperext.coe : ℕ → Hypernat)) = 0 ∧
      ¬ Hyperext.IsInternal (Set.range (Hyperext.coe : ℕ → Hypernat)) := by
  intro hI
  let : MeasurableSpace Hypernat := loebMeasurableSpace hI
  have hsingle : ∀ k : ℕ,
      MeasurableSet ({Hyperext.coe k} : Set Hypernat) ∧ loebMeasure hI {Hyperext.coe k} = 0 := by
    intro k
    let S_k : ℕ → Finset ℕ := fun _ ↦ {k}
    have hSk_eq : ({Hyperext.coe k} : Set Hypernat) = Hyperext.hyperfiniteSet S_k := by
      ext x
      constructor
      · rintro rfl
        rw [Hyperext.mem_hyperfiniteSet_coe]
        exact Filter.Eventually.of_forall fun _ ↦ Finset.mem_singleton_self k
      · intro hx
        rw [Hyperext.hyperfiniteSet_def] at hx
        rcases Hyperext.eq_coe_of_mem_internalSet_const_finset {k} hx with ⟨a, ha, rfl⟩
        rw [Finset.mem_singleton.mp ha]
        rfl
    have hSk : Hyperext.IsHyperfinite ({Hyperext.coe k} : Set Hypernat) :=
      hSk_eq ▸ Hyperext.isHyperfinite_hyperfiniteSet S_k
    have hsub : ({Hyperext.coe k} : Set Hypernat) ⊆ Set.Iic (Hyperext.ofSeq id) := by
      intro x hx
      rw [Set.mem_singleton_iff.mp hx, Set.mem_Iic, Hyperext.coe_def, Hyperext.ofSeq_def]
      exact Filter.Germ.coe_le.mpr (Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop k))
    refine ⟨measurableSet_of_isInternal hI hSk.isInternal, ?_⟩
    rw [loebMeasure_apply_of_isHyperfinite hI hSk hsub, Hypernat.internalCard_Iic,
      Hyperext.internalCard_eq_ofSeq hSk hSk_eq]
    have hcard1 : Hypernat.toHyperreal (Hyperext.ofSeq (fun i ↦ (S_k i).card)) = 1 := by
      rw [Hypernat.toHyperreal_ofSeq]
      exact Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun _ ↦ by simp [S_k])
    have hinf_succ : Hypernat.IsInfinite (Hyperext.ofSeq id + (1 : Hypernat)) := by
      rw [Hypernat.isInfinite_def]
      intro m
      exact ((Hypernat.isInfinite_def _).mp Hypernat.isInfinite_ofSeq_id m).trans_le le_self_add
    have hinv_inf : Hyperreal.IsInfinitesimal
        (Hypernat.toHyperreal (Hyperext.ofSeq id + (1 : Hypernat)))⁻¹ :=
      hinf_succ.inv_toHyperreal_infinitesimal
    rw [hcard1, one_div, Hyperreal.stdPart_eq_zero_of_isInfinitesimal hinv_inf,
      ENNReal.ofReal_zero]
  have hunion : Set.range (Hyperext.coe : ℕ → Hypernat) = ⋃ k : ℕ, {Hyperext.coe k} := by
    ext x; simp
  rw [hunion]
  exact ⟨MeasurableSet.iUnion fun k ↦ (hsingle k).1,
    measure_iUnion_null fun k ↦ (hsingle k).2,
    hunion ▸ exists_external_subset_hypernat⟩

end MeasureTheory.HyperfiniteLoeb
