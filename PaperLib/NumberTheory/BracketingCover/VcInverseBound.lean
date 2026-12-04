module

public import PaperLib.NumberTheory.BracketingCover.Discrepancy
public import PaperLib.Probability.EmpiricalProcess.Shattering
public import PaperLib.Probability.EmpiricalProcess.UniformCubeDiscrepancy

import PaperLib.Probability.EmpiricalProcess.VCSubgraphMaximal
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# VC-Dimension Bounds and HNWW Inverse Discrepancy Bounds

VC-dimension bounds under standard Lean axioms for the canonical axis-aligned box classes
`anchoredBoxes d`, `unanchoredBoxes d`, and `periodicBoxes d`, countable rational approximation
theorems, base-case and sharpness results (`d = 0, 1` and `ε = 0`), the canonical
Heinrich--Novak--Wasilkowski--Woźniakowski (2001) theorem relating VC-dimension to QMC
discrepancy on probability spaces (proved unconditionally under standard Lean axioms via Haussler
packing and Dudley chaining), and inverse discrepancy bounds for star, extreme, and periodic
$L_\infty$-discrepancies.

## Main declarations

* `NumberTheory.BracketingCover.periodicBoxes`: family of periodic boxes
  $\prod_{i=1}^d I(x_i, y_i)$ for $\mathbf{x}, \mathbf{y} \in [0, 1)^d$.
* `NumberTheory.BracketingCover.hasVCDimLe_anchoredBoxes`,
  `NumberTheory.BracketingCover.hasVCDimLe_unanchoredBoxes`,
  `NumberTheory.BracketingCover.hasVCDimLe_periodicBoxes`: VC-dimension upper bounds
  `d`, `2 * d`, and `⌈48 * d * log (d + 2)⌉₊` proved under standard Lean axioms.
* `NumberTheory.BracketingCover.anchoredBoxesRat`,
  `NumberTheory.BracketingCover.unanchoredBoxesRat`,
  `NumberTheory.BracketingCover.periodicBoxesRat`,
  `NumberTheory.BracketingCover.discrepancy_anchoredBoxesRat_eq`,
  `NumberTheory.BracketingCover.discrepancy_unanchoredBoxesRat_eq`,
  `NumberTheory.BracketingCover.discrepancy_periodicBoxesRat_eq`: countable rational box classes
  with matching VC bounds and supremum discrepancy.
* `NumberTheory.BracketingCover.minExtremeDiscrepancy`,
  `NumberTheory.BracketingCover.invExtremeDiscrepancy`,
  `NumberTheory.BracketingCover.minPeriodicDiscrepancy`,
  `NumberTheory.BracketingCover.invPeriodicDiscrepancy`: minimal and inverse $L_\infty$
  extreme and periodic discrepancies on $[0, 1)^d$.
* `NumberTheory.BracketingCover.invStarDiscrepancy_zero_dim`,
  `NumberTheory.BracketingCover.minStarDiscrepancy_le_half_div_one`,
  `NumberTheory.BracketingCover.invStarDiscrepancy_one_le_ceil`,
  `NumberTheory.BracketingCover.half_div_le_minStarDiscrepancy`,
  `NumberTheory.BracketingCover.invStarDiscrepancy_zero_eq_top`,
  `NumberTheory.BracketingCover.not_hnww_without_hasVCDimLe`,
  `NumberTheory.BracketingCover.not_hnww_vc_zero`: base-case and sharpness witnesses proved under
  standard Lean axioms.
* `NumberTheory.BracketingCover.hnww_exists_qmc_discrepancy_le_of_hasVCDimLe`:
  Heinrich--Novak--Wasilkowski--Woźniakowski (2001, Theorem 4) existence bound proved under
  standard Lean axioms.
* `NumberTheory.BracketingCover.exists_qmc_starDiscrepancy_le`,
  `NumberTheory.BracketingCover.exists_qmc_extremeDiscrepancy_le`,
  `NumberTheory.BracketingCover.exists_qmc_periodicDiscrepancy_le`,
  `NumberTheory.BracketingCover.hnww_star_discrepancy_bound`,
  `NumberTheory.BracketingCover.hnww_extreme_discrepancy_bound`,
  `NumberTheory.BracketingCover.hnww_periodic_discrepancy_bound`:
  consequences for star (`C d ε⁻²`), extreme (`C d ε⁻²`), and
  periodic (`C d log (d + 1) ε⁻²`) inverse discrepancies.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open PaperLib.MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace NumberTheory.BracketingCover

/-! ### 1. Periodic Boxes Family and Minimal / Inverse Discrepancies -/

/-- The family of $d$-dimensional periodic boxes $B(\mathbf{x}, \mathbf{y}) =
\prod_{i=1}^d I(x_i, y_i)$ indexed by $\mathbf{x}, \mathbf{y} \in [0, 1)^d$. -/
def periodicBoxes (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  {B | ∃ x ∈ PaperLib.MeasureTheory.unitCube d, ∃ y ∈ PaperLib.MeasureTheory.unitCube d,
    B = Discrepancy.periodicBox x y}

theorem periodicBoxes_def (d : ℕ) :
    periodicBoxes d = {B | ∃ x ∈ unitCube d, ∃ y ∈ unitCube d,
      B = Discrepancy.periodicBox x y} := by rfl

@[simp]
theorem mem_periodicBoxes_iff {d : ℕ} {B : Set (Fin d → ℝ)} :
    B ∈ periodicBoxes d ↔ ∃ x ∈ unitCube d, ∃ y ∈ unitCube d,
      B = Discrepancy.periodicBox x y := by rfl

theorem subset_unitCube_of_mem_periodicBoxes {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : B ∈ periodicBoxes d) : B ⊆ PaperLib.MeasureTheory.unitCube d := by
  rcases hB with ⟨x, hx, y, hy, rfl⟩
  intro z hz
  rw [Discrepancy.mem_periodicBox] at hz
  rw [PaperLib.MeasureTheory.mem_unitCube] at hx hy ⊢
  intro i
  have hzi := hz i
  rw [Discrepancy.mem_periodicIco] at hzi
  split_ifs at hzi
  · exact ⟨(hx i).1.trans hzi.1, hzi.2.trans (hy i).2⟩
  · rcases hzi with h1 | h2
    · exact ⟨(hx i).1.trans h1.1, h1.2⟩
    · exact ⟨h2.1, h2.2.trans (hy i).2⟩

theorem measurableSet_of_mem_periodicBoxes {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : B ∈ periodicBoxes d) : MeasurableSet B := by
  rcases hB with ⟨x, _, y, _, rfl⟩
  exact Discrepancy.measurableSet_periodicBox x y

/-- Minimal normalized $L_\infty$ extreme discrepancy of an $n$-point set in $[0, 1]^d$. -/
noncomputable def minExtremeDiscrepancy (n d : ℕ) : ℝ :=
  sInf ((fun P : Fin n → Fin d → ℝ ↦ extremeDiscrepancy P) ''
    {P : Fin n → Fin d → ℝ | ∀ k, P k ∈ closedUnitCube d})

theorem minExtremeDiscrepancy_def (n d : ℕ) :
    minExtremeDiscrepancy n d = sInf ((fun P : Fin n → Fin d → ℝ ↦ extremeDiscrepancy P) ''
      {P : Fin n → Fin d → ℝ | ∀ k, P k ∈ closedUnitCube d}) := by rfl

theorem minExtremeDiscrepancy_le_of_mem_closedUnitCube {n d : ℕ} {P : Fin n → Fin d → ℝ}
    (hP : ∀ k, P k ∈ closedUnitCube d) : minExtremeDiscrepancy n d ≤ extremeDiscrepancy P := by
  rw [minExtremeDiscrepancy_def]
  exact csInf_le ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact extremeDiscrepancy_nonneg Q⟩ ⟨P, hP, rfl⟩

/-- `ENat`-valued inverse $L_\infty$ extreme discrepancy. -/
noncomputable def invExtremeDiscrepancy (ε : ℝ) (d : ℕ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ m = (n : ℕ∞) ∧ minExtremeDiscrepancy n d ≤ ε}

theorem invExtremeDiscrepancy_def (ε : ℝ) (d : ℕ) :
    invExtremeDiscrepancy ε d =
      sInf {m : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ m = (n : ℕ∞) ∧ minExtremeDiscrepancy n d ≤ ε} := by rfl

theorem invExtremeDiscrepancy_le {n d : ℕ} {ε : ℝ} (hn : 1 ≤ n)
    (h : minExtremeDiscrepancy n d ≤ ε) : invExtremeDiscrepancy ε d ≤ (n : ℕ∞) := by
  rw [invExtremeDiscrepancy_def]
  exact sInf_le ⟨n, hn, rfl, h⟩

/-- Minimal normalized $L_\infty$ periodic discrepancy of an $n$-point set in $[0, 1)^d$. -/
noncomputable def minPeriodicDiscrepancy (n d : ℕ) : ℝ :=
  sInf ((fun P : Fin n → Fin d → ℝ ↦ discrepancy P (periodicBoxes d)) ''
    {P : Fin n → Fin d → ℝ | ∀ k, P k ∈ PaperLib.MeasureTheory.unitCube d})

theorem minPeriodicDiscrepancy_def (n d : ℕ) :
    minPeriodicDiscrepancy n d =
      sInf ((fun P : Fin n → Fin d → ℝ ↦ discrepancy P (periodicBoxes d)) ''
        {P : Fin n → Fin d → ℝ | ∀ k, P k ∈ PaperLib.MeasureTheory.unitCube d}) := by rfl

theorem minPeriodicDiscrepancy_le_of_mem_unitCube {n d : ℕ} {P : Fin n → Fin d → ℝ}
    (hP : ∀ k, P k ∈ PaperLib.MeasureTheory.unitCube d) :
    minPeriodicDiscrepancy n d ≤ discrepancy P (periodicBoxes d) := by
  rw [minPeriodicDiscrepancy_def]
  exact csInf_le ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact discrepancy_nonneg Q _⟩ ⟨P, hP, rfl⟩

/-- `ENat`-valued inverse $L_\infty$ periodic discrepancy. -/
noncomputable def invPeriodicDiscrepancy (ε : ℝ) (d : ℕ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ m = (n : ℕ∞) ∧ minPeriodicDiscrepancy n d ≤ ε}

theorem invPeriodicDiscrepancy_def (ε : ℝ) (d : ℕ) :
    invPeriodicDiscrepancy ε d =
      sInf {m : ℕ∞ | ∃ n : ℕ, 1 ≤ n ∧ m = (n : ℕ∞) ∧ minPeriodicDiscrepancy n d ≤ ε} := by rfl

theorem invPeriodicDiscrepancy_le {n d : ℕ} {ε : ℝ} (hn : 1 ≤ n)
    (h : minPeriodicDiscrepancy n d ≤ ε) : invPeriodicDiscrepancy ε d ≤ (n : ℕ∞) := by
  rw [invPeriodicDiscrepancy_def]
  exact sInf_le ⟨n, hn, rfl, h⟩

/-! ### 2. VC-Dimension Upper Bounds under Standard Lean Axioms -/

/-- The family `anchoredBoxes d` of anchored half-open boxes in $[0, 1]^d$ has VC-dimension
at most $d$. -/
theorem hasVCDimLe_anchoredBoxes (d : ℕ) : HasVCDimLe (anchoredBoxes d) d := by
  intro S hcard hshat
  have hcoord : ∀ s ∈ S, ∃ i : Fin d, ∀ s' ∈ S, s' ≠ s → s' i < s i := by
    intro s hs
    have hT : (S \ {s} : Set (Fin d → ℝ)) ⊆ (S : Set (Fin d → ℝ)) := Set.sdiff_subset
    obtain ⟨B, hB, hEq⟩ := hshat hT
    rcases mem_anchoredBoxes_iff.mp hB with ⟨t, _, rfl⟩
    have hsnot : s ∉ (S : Set (Fin d → ℝ)) ∩ anchoredBox t := by
      rw [hEq]; simp
    have hsnotB : s ∉ anchoredBox t := fun h ↦ hsnot ⟨hs, h⟩
    rw [mem_anchoredBox_iff] at hsnotB
    push Not at hsnotB
    obtain ⟨i, hi⟩ := hsnotB
    by_cases hs0 : 0 ≤ s i
    · have hti : t i ≤ s i := hi hs0
      refine ⟨i, fun s' hs' hne ↦ ?_⟩
      have hs'B : s' ∈ (S : Set (Fin d → ℝ)) ∩ anchoredBox t := by
        rw [hEq]; exact ⟨hs', by simp [hne]⟩
      exact ((mem_anchoredBox_iff.mp hs'B.2) i).2.trans_le hti
    · have hS1 : ({s} : Set (Fin d → ℝ)) ⊆ (S : Set (Fin d → ℝ)) :=
        Set.singleton_subset_iff.mpr hs
      obtain ⟨B₁, hB₁, hEq₁⟩ := hshat hS1
      rcases mem_anchoredBoxes_iff.mp hB₁ with ⟨t₁, _, rfl⟩
      have hsB₁ : s ∈ anchoredBox t₁ := by
        have : s ∈ (S : Set (Fin d → ℝ)) ∩ anchoredBox t₁ := by rw [hEq₁]; exact rfl
        exact this.2
      exact absurd ((mem_anchoredBox_iff.mp hsB₁) i).1 hs0
  choose idx hidx using fun s : {x // x ∈ S} ↦ hcoord s.1 s.2
  have hinj : Function.Injective idx := by
    intro a b hab
    by_contra hne
    have h1 := hidx a b.1 b.2 (fun h ↦ hne (Subtype.ext h.symm))
    have h2 := hidx b a.1 a.2 (fun h ↦ hne (Subtype.ext h))
    rw [hab] at h1
    exact h1.asymm h2
  have hle := Fintype.card_le_of_injective idx hinj
  simp only [Fintype.card_coe, Fintype.card_fin] at hle
  omega

/-- The family `unanchoredBoxes d` of axis-aligned half-open boxes in $[0, 1]^d$ has
VC-dimension at most $2d$. -/
theorem hasVCDimLe_unanchoredBoxes (d : ℕ) : HasVCDimLe (unanchoredBoxes d) (2 * d) := by
  intro S hcard hshat
  have hcoord : ∀ s ∈ S, ∃ p : Fin d × Bool,
      if p.2 then (∀ s' ∈ S, s' ≠ s → s' p.1 < s p.1)
      else (∀ s' ∈ S, s' ≠ s → s p.1 < s' p.1) := by
    intro s hs
    obtain ⟨B, hB, hEq⟩ := hshat (Set.sdiff_subset (t := ({s} : Set (Fin d → ℝ))))
    rcases mem_unanchoredBoxes_iff.mp hB with ⟨x, _, y, _, rfl⟩
    have hsnot : s ∉ Discrepancy.axisBox x y := fun h ↦ by
      have : s ∈ (S : Set (Fin d → ℝ)) ∩ Discrepancy.axisBox x y := ⟨hs, h⟩
      rw [hEq] at this; simp at this
    rw [Discrepancy.mem_axisBox] at hsnot
    simp only [Set.mem_Ico] at hsnot
    push Not at hsnot
    obtain ⟨i, hi⟩ := hsnot
    have hmin_lt_max : ∀ s' ∈ S, s' ≠ s → x i ≤ s' i ∧ s' i < y i := fun s' hs' hne ↦ by
      have hs'B : s' ∈ Discrepancy.axisBox x y := by
        have : s' ∈ (S : Set (Fin d → ℝ)) ∩ Discrepancy.axisBox x y := by
          rw [hEq]; exact ⟨hs', by simp [hne]⟩
        exact this.2
      exact Discrepancy.mem_axisBox.mp hs'B i
    by_cases hxi : x i ≤ s i
    · have hyi : y i ≤ s i := hi hxi
      refine ⟨(i, true), ?_⟩
      simp only [↓reduceIte]
      intro s' hs' hne
      exact (hmin_lt_max s' hs' hne).2.trans_le hyi
    · have hsi : s i < x i := lt_of_not_ge hxi
      refine ⟨(i, false), ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      intro s' hs' hne
      exact hsi.trans_le (hmin_lt_max s' hs' hne).1
  choose idx hidx using fun s : {x // x ∈ S} ↦ hcoord s.1 s.2
  have hinj : Function.Injective idx := by
    intro a b hab
    by_contra hne
    have ha := hidx a; have hb := hidx b
    rw [hab] at ha
    cases hflag : (idx b).2
    · simp only [hflag, Bool.false_eq_true, ↓reduceIte] at ha hb
      exact (ha b.1 b.2 (fun h ↦ hne (Subtype.ext h.symm))).asymm
        (hb a.1 a.2 (fun h ↦ hne (Subtype.ext h)))
    · simp only [hflag, ↓reduceIte] at ha hb
      exact (ha b.1 b.2 (fun h ↦ hne (Subtype.ext h.symm))).asymm
        (hb a.1 a.2 (fun h ↦ hne (Subtype.ext h)))
  have hle := Fintype.card_le_of_injective idx hinj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hle
  omega

private lemma card_tupleTrace_periodicIco_le {m : ℕ} (x : Fin m → ℝ) :
    (tupleTrace (Set.range fun p : ℝ × ℝ ↦ Discrepancy.periodicIco p.1 p.2) x).card ≤
      2 * (m + 1) ^ 2 := by
  classical
  let enc : Option (Fin m) × Option (Fin m) × Bool → Finset (Fin m)
    | (none, _, false) => ∅
    | (some _, none, false) => ∅
    | (some a, some b, false) => Finset.univ.filter fun j ↦ x a ≤ x j ∧ x j ≤ x b
    | (o₁, o₂, true) =>
      (match o₁ with
       | none => ∅
       | some a => Finset.univ.filter fun j ↦ x a ≤ x j ∧ x j < 1) ∪
      (match o₂ with
       | none => ∅
       | some b => Finset.univ.filter fun j ↦ 0 ≤ x j ∧ x j ≤ x b)
  let rng : Finset (Finset (Fin m)) := Finset.univ.image enc
  have hsub : tupleTrace (Set.range fun p : ℝ × ℝ ↦ Discrepancy.periodicIco p.1 p.2) x ⊆ rng := by
    intro s hs
    obtain ⟨B, ⟨⟨u, v⟩, rfl⟩, hEq⟩ := mem_tupleTrace_iff.mp hs
    have hs_eq : s = Finset.univ.filter fun j : Fin m ↦ x j ∈ Discrepancy.periodicIco u v := by
      ext j; simp [hEq j]
    rw [hs_eq]
    by_cases huv : u < v
    · have hfilt : (Finset.univ.filter fun j : Fin m ↦ x j ∈ Discrepancy.periodicIco u v) =
          Finset.univ.filter fun j : Fin m ↦ u ≤ x j ∧ x j < v := by
        ext j; simp [Discrepancy.mem_periodicIco, huv]
      rw [hfilt]
      let Slo : Finset (Fin m) := Finset.univ.filter fun j ↦ u ≤ x j ∧ x j < v
      by_cases hne : Slo.Nonempty
      · obtain ⟨a, ha_mem, ha_min⟩ := Slo.exists_min_image x hne
        obtain ⟨b, hb_mem, hb_max⟩ := Slo.exists_max_image x hne
        have ha_prop := (Finset.mem_filter.mp ha_mem).2
        have hb_prop := (Finset.mem_filter.mp hb_mem).2
        refine Finset.mem_image.mpr ⟨(some a, some b, false), Finset.mem_univ _, ?_⟩
        ext j
        simp only [enc, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨haj, hjb⟩ ↦ ⟨ha_prop.1.trans haj, hjb.trans_lt hb_prop.2⟩,
          fun hj ↦ ⟨ha_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩),
            hb_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩⟩
      · refine Finset.mem_image.mpr ⟨(none, none, false), Finset.mem_univ _, ?_⟩
        ext j; simp only [enc, Finset.notMem_empty, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨False.elim, fun hj ↦ hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩⟩
    · have hfilt : (Finset.univ.filter fun j : Fin m ↦ x j ∈ Discrepancy.periodicIco u v) =
          (Finset.univ.filter fun j : Fin m ↦ u ≤ x j ∧ x j < 1) ∪
            (Finset.univ.filter fun j : Fin m ↦ 0 ≤ x j ∧ x j < v) := by
        ext j
        simp only [Discrepancy.mem_periodicIco, huv, ↓reduceIte, Set.mem_Ico, Finset.mem_union,
          Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfilt]
      let Stail : Finset (Fin m) := Finset.univ.filter fun j ↦ u ≤ x j ∧ x j < 1
      let Shead : Finset (Fin m) := Finset.univ.filter fun j ↦ 0 ≤ x j ∧ x j < v
      have ho1 : ∃ o₁ : Option (Fin m), Stail =
          match o₁ with
          | none => ∅
          | some a => Finset.univ.filter fun j ↦ x a ≤ x j ∧ x j < 1 := by
        by_cases h1 : Stail.Nonempty
        · obtain ⟨a, ha_mem, ha_min⟩ := Stail.exists_min_image x h1
          have ha_prop := (Finset.mem_filter.mp ha_mem).2
          refine ⟨some a, ?_⟩
          ext j; simp only [Stail, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hj ↦ ⟨ha_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩), hj.2⟩,
            fun ⟨haj, hj1⟩ ↦ ⟨ha_prop.1.trans haj, hj1⟩⟩
        · refine ⟨none, Finset.not_nonempty_iff_eq_empty.mp h1⟩
      have ho2 : ∃ o₂ : Option (Fin m), Shead =
          match o₂ with
          | none => ∅
          | some b => Finset.univ.filter fun j ↦ 0 ≤ x j ∧ x j ≤ x b := by
        by_cases h2 : Shead.Nonempty
        · obtain ⟨b, hb_mem, hb_max⟩ := Shead.exists_max_image x h2
          have hb_prop := (Finset.mem_filter.mp hb_mem).2
          refine ⟨some b, ?_⟩
          ext j; simp only [Shead, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hj ↦ ⟨hj.1, hb_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩,
            fun ⟨hj0, hjb⟩ ↦ ⟨hj0, hjb.trans_lt hb_prop.2⟩⟩
        · refine ⟨none, Finset.not_nonempty_iff_eq_empty.mp h2⟩
      obtain ⟨o₁, ho₁⟩ := ho1
      obtain ⟨o₂, ho₂⟩ := ho2
      refine Finset.mem_image.mpr ⟨(o₁, o₂, true), Finset.mem_univ _, ?_⟩
      simp only [enc]
      rw [← ho₁, ← ho₂]
  have hcard_rng : rng.card ≤ 2 * (m + 1) ^ 2 := by
    calc rng.card ≤ (Finset.univ : Finset (Option (Fin m) × Option (Fin m) × Bool)).card :=
          Finset.card_image_le
      _ = (m + 1) * ((m + 1) * 2) := by simp [Fintype.card_option, Fintype.card_bool]
      _ = 2 * (m + 1) ^ 2 := by ring
  exact (Finset.card_le_card hsub).trans hcard_rng

private lemma log_bound_for_periodic_vc {d m : ℕ} (hd : 1 ≤ d)
    (hm_lo : 48 * (d : ℝ) * Real.log ((d : ℝ) + 2) < (m : ℝ))
    (hm_hi : (m : ℝ) < 48 * (d : ℝ) * Real.log ((d : ℝ) + 2) + 2) :
    (2 * (m + 1) ^ 2) ^ d < 2 ^ m := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hx_ge : (3 : ℝ) ≤ (d : ℝ) + 2 := by
    have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    linarith
  have hx_pos : (0 : ℝ) < (d : ℝ) + 2 := by linarith
  have hlog3_gt1 : (1 : ℝ) < Real.log ((d : ℝ) + 2) := by
    have hexp : Real.exp 1 < (d : ℝ) + 2 := Real.exp_one_lt_d9.trans_le (by linarith)
    exact (Real.lt_log_iff_exp_lt hx_pos).mpr hexp
  have hm_pos : (0 : ℝ) < m := by nlinarith
  have hlog_x_le : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 2 :=
    (Real.log_le_sub_one_of_pos hx_pos).trans (by linarith)
  have hm1_le : (m : ℝ) + 1 ≤ 51 * ((d : ℝ) + 2) ^ 2 := by
    have hd_le : (d : ℝ) ≤ (d : ℝ) + 2 := by linarith
    have h1_le : (1 : ℝ) ≤ ((d : ℝ) + 2) ^ 2 := by nlinarith
    have hprod : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ ((d : ℝ) + 2) ^ 2 := by
      rw [sq]; exact mul_le_mul hd_le hlog_x_le (by positivity) hx_pos.le
    linarith
  have hbase_le : 2 * ((m : ℝ) + 1) ^ 2 ≤ ((d : ℝ) + 2) ^ 12 := by
    have hsq : ((m : ℝ) + 1) ^ 2 ≤ (51 * ((d : ℝ) + 2) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hm1_le 2
    have hpow8 : (5202 : ℝ) ≤ ((d : ℝ) + 2) ^ 8 := by
      have h38 : (5202 : ℝ) ≤ (3 : ℝ) ^ 8 := by norm_num
      exact h38.trans (pow_le_pow_left₀ (by norm_num) hx_ge 8)
    calc 2 * ((m : ℝ) + 1) ^ 2
        ≤ 5202 * ((d : ℝ) + 2) ^ 4 := by nlinarith
      _ ≤ ((d : ℝ) + 2) ^ 8 * ((d : ℝ) + 2) ^ 4 :=
          mul_le_mul_of_nonneg_right hpow8 (by positivity)
      _ = ((d : ℝ) + 2) ^ 12 := by ring
  have hlog_lhs : (d : ℝ) * Real.log (2 * ((m : ℝ) + 1) ^ 2) ≤
      12 * (d : ℝ) * Real.log ((d : ℝ) + 2) := by
    have hle := Real.log_le_log (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1) ^ 2) hbase_le
    rw [Real.log_pow] at hle
    calc (d : ℝ) * Real.log (2 * ((m : ℝ) + 1) ^ 2)
        ≤ (d : ℝ) * (12 * Real.log ((d : ℝ) + 2)) := mul_le_mul_of_nonneg_left hle hd_pos.le
      _ = 12 * (d : ℝ) * Real.log ((d : ℝ) + 2) := by ring
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := (by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans
    Real.log_two_gt_d9
  have hlog_rhs : 12 * (d : ℝ) * Real.log ((d : ℝ) + 2) < (m : ℝ) * Real.log 2 := by
    have hmul : 48 * (d : ℝ) * Real.log ((d : ℝ) + 2) * (1 / 2) < (m : ℝ) * Real.log 2 :=
      mul_lt_mul'' hm_lo hlog2 (by positivity) (by positivity)
    have hpos_dl : 0 < (d : ℝ) * Real.log ((d : ℝ) + 2) := mul_pos hd_pos (by linarith)
    linarith
  have hpow_real : ((2 * (m + 1) ^ 2 : ℕ) : ℝ) ^ d < (2 : ℝ) ^ m := by
    have hlog_pow : Real.log (((2 * (m + 1) ^ 2 : ℕ) : ℝ) ^ d) < Real.log ((2 : ℝ) ^ m) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      exact hlog_lhs.trans_lt hlog_rhs
    exact (Real.log_lt_log_iff (by positivity) (by positivity)).mp hlog_pow
  exact_mod_cast hpow_real

/-- The family `periodicBoxes d` of periodic boxes in $[0, 1)^d$ has VC-dimension at most
$\lceil 48 d \log(d + 2) \rceil$. -/
theorem hasVCDimLe_periodicBoxes (d : ℕ) :
    HasVCDimLe (periodicBoxes d) ⌈48 * (d : ℝ) * Real.log ((d : ℝ) + 2)⌉₊ := by
  cases d with
  | zero =>
    intro S hcard hshat
    have hcard1 : S.card = 1 := by simpa using hcard
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨B, hB, hEq⟩ := hshat (Set.empty_subset (S : Set (Fin 0 → ℝ)))
    rcases mem_periodicBoxes_iff.mp hB with ⟨x, _, y, _, rfl⟩
    have hBu : Discrepancy.periodicBox x y = Set.univ := by
      ext z; simp [Discrepancy.mem_periodicBox]
    rw [hBu, Set.inter_univ] at hEq
    have hs_in : s ∈ (∅ : Set (Fin 0 → ℝ)) := hEq ▸ Finset.mem_coe.mpr hs
    exact hs_in
  | succ d' =>
    let d : ℕ := d' + 1
    let k : ℕ := ⌈48 * (d : ℝ) * Real.log ((d : ℝ) + 2)⌉₊
    change HasVCDimLe (periodicBoxes d) k
    intro S hcard hshat
    let m : ℕ := k + 1
    have hS_card : S.card = m := hcard
    let e : Fin m ≃ S := (S.equivFin.trans (finCongr hS_card)).symm
    let x : Fin m → Fin d → ℝ := fun j ↦ (e j).1
    have htrace_all : (tupleTrace (periodicBoxes d) x).card = 2 ^ m := by
      have hall : tupleTrace (periodicBoxes d) x = Finset.univ := by
        ext s; simp only [mem_tupleTrace_iff, Finset.mem_univ, iff_true]
        let T : Set (Fin d → ℝ) := {z | ∃ j ∈ s, x j = z}
        have hTS : T ⊆ (S : Set (Fin d → ℝ)) := by rintro _ ⟨j, _, rfl⟩; exact (e j).2
        obtain ⟨B, hB, hEq⟩ := hshat hTS
        refine ⟨B, hB, fun j ↦ ⟨fun hj ↦ ?_, fun hjB ↦ ?_⟩⟩
        · have hjT : x j ∈ (S : Set (Fin d → ℝ)) ∩ B := by rw [hEq]; exact ⟨j, hj, rfl⟩
          exact hjT.2
        · have hjT : x j ∈ T := by rw [← hEq]; exact ⟨(e j).2, hjB⟩
          rcases hjT with ⟨j', hj', heq⟩
          have hje : e j' = e j := Subtype.ext heq
          exact (e.injective hje) ▸ hj'
      rw [hall, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    let 𝒞₁ : Set (Set ℝ) := Set.range fun p : ℝ × ℝ ↦ Discrepancy.periodicIco p.1 p.2
    let G : Finset (Fin d → Finset (Fin m)) :=
      Fintype.piFinset fun i : Fin d ↦ tupleTrace 𝒞₁ fun j ↦ x j i
    let φ : (Fin d → Finset (Fin m)) → Finset (Fin m) :=
      fun g ↦ Finset.univ.filter fun j ↦ ∀ i : Fin d, j ∈ g i
    have hsub : tupleTrace (periodicBoxes d) x ⊆ G.image φ := by
      intro s hs
      obtain ⟨B, hB, hEq⟩ := mem_tupleTrace_iff.mp hs
      rcases mem_periodicBoxes_iff.mp hB with ⟨u, _, v, _, rfl⟩
      classical
      let g : Fin d → Finset (Fin m) :=
        fun i ↦ Finset.univ.filter fun j ↦ x j i ∈ Discrepancy.periodicIco (u i) (v i)
      refine Finset.mem_image.mpr ⟨g, Fintype.mem_piFinset.mpr fun i ↦ ?_, ?_⟩
      · exact mem_tupleTrace_iff.mpr
          ⟨Discrepancy.periodicIco (u i) (v i), ⟨(u i, v i), rfl⟩, fun j ↦ by
            simp [g]⟩
      · ext j
        simp only [φ, Finset.mem_filter, Finset.mem_univ, true_and, g]
        rw [hEq j, Discrepancy.mem_periodicBox]
    have hcard_upper : (tupleTrace (periodicBoxes d) x).card ≤ (2 * (m + 1) ^ 2) ^ d := by
      calc (tupleTrace (periodicBoxes d) x).card
          ≤ (G.image φ).card := Finset.card_le_card hsub
        _ ≤ G.card := Finset.card_image_le
        _ = ∏ i : Fin d, (tupleTrace 𝒞₁ fun j ↦ x j i).card := Fintype.card_piFinset _
        _ ≤ ∏ _ : Fin d, (2 * (m + 1) ^ 2) :=
            Finset.prod_le_prod fun i _ ↦ card_tupleTrace_periodicIco_le (fun j ↦ x j i)
        _ = (2 * (m + 1) ^ 2) ^ d := by simp
    have hk_le : 48 * (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ (k : ℝ) := Nat.le_ceil _
    have hk_lt : (k : ℝ) < 48 * (d : ℝ) * Real.log ((d : ℝ) + 2) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (by positivity)
        (Real.log_nonneg (by norm_cast; omega)))
    have hlt_pow := log_bound_for_periodic_vc (d := d) (m := m) (by omega)
      (by push_cast [m]; linarith) (by push_cast [m]; linarith)
    omega

/-! ### 3. Countable Rational Box Classes and Discrepancy Equivalence -/

/-- Countable family of anchored boxes with rational corners in $[0, 1]^d \cap \mathbb{Q}^d$. -/
def anchoredBoxesRat (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  Set.range fun q : RatUnitBoxPt d ↦ anchoredBox (ratVecCast q.1)

theorem anchoredBoxesRat_def (d : ℕ) :
    anchoredBoxesRat d = Set.range fun q : RatUnitBoxPt d ↦ anchoredBox (ratVecCast q.1) := by rfl

theorem countable_anchoredBoxesRat (d : ℕ) : (anchoredBoxesRat d).Countable :=
  Set.countable_range _

theorem anchoredBoxesRat_subset (d : ℕ) : anchoredBoxesRat d ⊆ anchoredBoxes d := by
  rintro _ ⟨q, rfl⟩
  have hmem := ratVecCast_mem_Icc q
  exact mem_anchoredBoxes_iff.mpr ⟨ratVecCast q.1, mem_closedUnitCube_iff.mpr
    fun i ↦ ⟨hmem.1 i, hmem.2 i⟩, rfl⟩

theorem measurableSet_of_mem_anchoredBoxesRat {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : B ∈ anchoredBoxesRat d) : MeasurableSet B :=
  measurableSet_of_mem_anchoredBoxes (anchoredBoxesRat_subset d hB)

theorem hasVCDimLe_anchoredBoxesRat (d : ℕ) : HasVCDimLe (anchoredBoxesRat d) d :=
  (hasVCDimLe_anchoredBoxes d).mono_left (anchoredBoxesRat_subset d)

theorem discrepancy_anchoredBoxesRat_eq {d n : ℕ} (P : Fin n → Fin d → ℝ) :
    discrepancy P (anchoredBoxesRat d) = starDiscrepancy P := by
  have hle : discrepancy P (anchoredBoxesRat d) ≤ starDiscrepancy P :=
    discrepancy_mono P (anchoredBoxesRat_subset d) (bddAbove_image_anchoredBoxes P)
  refine le_antisymm hle ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [starDiscrepancy_eq_linfStarDiscrepancy_div]
    simpa using discrepancy_nonneg P (anchoredBoxesRat d)
  · have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [starDiscrepancy_eq_linfStarDiscrepancy_div, div_le_iff₀ hnr,
      linfStarDiscrepancy_eq_iSup_rat]
    refine ciSup_le fun q ↦ ?_
    have hmem : anchoredBox (ratVecCast q.1) ∈ anchoredBoxesRat d := ⟨q, rfl⟩
    have hbdd : BddAbove ((fun B ↦ |normLocalDiscrepancy P B|) '' anchoredBoxesRat d) :=
      (bddAbove_image_anchoredBoxes P).mono (Set.image_mono (anchoredBoxesRat_subset d))
    have hq_le := abs_normLocalDiscrepancy_le_discrepancy P hmem hbdd
    rwa [abs_normLocalDiscrepancy_eq, anchoredBox_def, div_le_iff₀ hnr] at hq_le

/-- Countable family of unanchored axis-aligned boxes with rational corners in
$[0, 1]^d \cap \mathbb{Q}^d$. -/
def unanchoredBoxesRat (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  Set.range fun p : RatAxisBoxIdx d ↦
    Discrepancy.axisBox (ratVecCast p.1.1) (ratVecCast p.1.2)

theorem unanchoredBoxesRat_def (d : ℕ) :
    unanchoredBoxesRat d = Set.range fun p : RatAxisBoxIdx d ↦
      Discrepancy.axisBox (ratVecCast p.1.1) (ratVecCast p.1.2) := by rfl

theorem countable_unanchoredBoxesRat (d : ℕ) : (unanchoredBoxesRat d).Countable :=
  Set.countable_range _

theorem unanchoredBoxesRat_subset (d : ℕ) : unanchoredBoxesRat d ⊆ unanchoredBoxes d := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨hx, hy, _⟩ := ratAxisBoxIdx_mem_Icc p
  exact mem_unanchoredBoxes_iff.mpr ⟨ratVecCast p.1.1,
    mem_closedUnitCube_iff.mpr fun i ↦ ⟨hx.1 i, hx.2 i⟩, ratVecCast p.1.2,
    mem_closedUnitCube_iff.mpr fun i ↦ ⟨hy.1 i, hy.2 i⟩, rfl⟩

theorem measurableSet_of_mem_unanchoredBoxesRat {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : B ∈ unanchoredBoxesRat d) : MeasurableSet B :=
  measurableSet_of_mem_unanchoredBoxes (unanchoredBoxesRat_subset d hB)

theorem hasVCDimLe_unanchoredBoxesRat (d : ℕ) : HasVCDimLe (unanchoredBoxesRat d) (2 * d) :=
  (hasVCDimLe_unanchoredBoxes d).mono_left (unanchoredBoxesRat_subset d)

theorem discrepancy_unanchoredBoxesRat_eq {d n : ℕ} (P : Fin n → Fin d → ℝ) :
    discrepancy P (unanchoredBoxesRat d) = extremeDiscrepancy P := by
  have hle : discrepancy P (unanchoredBoxesRat d) ≤ extremeDiscrepancy P :=
    discrepancy_mono P (unanchoredBoxesRat_subset d) (bddAbove_image_unanchoredBoxes P)
  refine le_antisymm hle ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [extremeDiscrepancy_eq_linfExtremeDiscrepancy_div]
    simpa using discrepancy_nonneg P (unanchoredBoxesRat d)
  · have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [extremeDiscrepancy_eq_linfExtremeDiscrepancy_div, div_le_iff₀ hnr,
      linfExtremeDiscrepancy_eq_iSup_rat]
    refine ciSup_le fun p ↦ ?_
    have hmem : Discrepancy.axisBox (ratVecCast p.1.1) (ratVecCast p.1.2) ∈
        unanchoredBoxesRat d := ⟨p, rfl⟩
    have hbdd : BddAbove ((fun B ↦ |normLocalDiscrepancy P B|) '' unanchoredBoxesRat d) :=
      (bddAbove_image_unanchoredBoxes P).mono (Set.image_mono (unanchoredBoxesRat_subset d))
    have hp_le := abs_normLocalDiscrepancy_le_discrepancy P hmem hbdd
    rwa [abs_normLocalDiscrepancy_eq, div_le_iff₀ hnr] at hp_le

/-- Index subtype of rational corner pairs in $[0, 1)^d \cap \mathbb{Q}^d$ for periodic boxes. -/
abbrev RatPeriodicBoxIdx (d : ℕ) : Type :=
  {p : (Fin d → ℚ) × (Fin d → ℚ) // ∀ i, (0 ≤ p.1 i ∧ p.1 i < 1) ∧ (0 ≤ p.2 i ∧ p.2 i < 1)}

/-- Countable family of periodic boxes with rational corners in $[0, 1)^d \cap \mathbb{Q}^d$. -/
noncomputable def periodicBoxesRat (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  Set.range fun p : RatPeriodicBoxIdx d ↦
    Discrepancy.periodicBox (ratVecCast p.1.1) (ratVecCast p.1.2)

theorem periodicBoxesRat_def (d : ℕ) :
    periodicBoxesRat d = Set.range fun p : RatPeriodicBoxIdx d ↦
      Discrepancy.periodicBox (ratVecCast p.1.1) (ratVecCast p.1.2) := by rfl

theorem countable_periodicBoxesRat (d : ℕ) : (periodicBoxesRat d).Countable :=
  Set.countable_range _

theorem periodicBoxesRat_subset (d : ℕ) : periodicBoxesRat d ⊆ periodicBoxes d := by
  rintro _ ⟨p, rfl⟩
  refine mem_periodicBoxes_iff.mpr ⟨ratVecCast p.1.1, ?_, ratVecCast p.1.2, ?_, rfl⟩
  · exact PaperLib.MeasureTheory.mem_unitCube.mpr fun i ↦ by
      rw [Set.mem_Ico, ratVecCast_apply]; exact_mod_cast (p.2 i).1
  · exact PaperLib.MeasureTheory.mem_unitCube.mpr fun i ↦ by
      rw [Set.mem_Ico, ratVecCast_apply]; exact_mod_cast (p.2 i).2

theorem measurableSet_of_mem_periodicBoxesRat {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : B ∈ periodicBoxesRat d) : MeasurableSet B :=
  measurableSet_of_mem_periodicBoxes (periodicBoxesRat_subset d hB)

theorem hasVCDimLe_periodicBoxesRat (d : ℕ) :
    HasVCDimLe (periodicBoxesRat d) ⌈48 * (d : ℝ) * Real.log ((d : ℝ) + 2)⌉₊ :=
  (hasVCDimLe_periodicBoxes d).mono_left (periodicBoxesRat_subset d)

theorem bddAbove_image_periodicBoxes {d n : ℕ} (P : Fin n → Fin d → ℝ) :
    BddAbove ((fun B ↦ |normLocalDiscrepancy P B|) '' periodicBoxes d) :=
  bddAbove_image_abs_normLocalDiscrepancy P (M := 1) fun _ hB ↦ by
    have hsub := (subset_unitCube_of_mem_periodicBoxes hB).trans fun z hz ↦
      mem_closedUnitCube_iff.mpr fun i ↦
        ⟨(mem_unitCube.mp hz i).1, (mem_unitCube.mp hz i).2.le⟩
    exact volume_real_le_one_of_subset_closedUnitCube hsub

private lemma abs_finset_prod_sub_le {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, |a i| ≤ 1) (hb : ∀ i ∈ s, |b i| ≤ 1) :
    |(∏ i ∈ s, a i) - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have ha_s : ∀ j ∈ s, |a j| ≤ 1 := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hb_s : ∀ j ∈ s, |b j| ≤ 1 := fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    have hprod_a : |∏ j ∈ s, a j| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) ha_s
    calc |a i * ∏ j ∈ s, a j - b i * ∏ j ∈ s, b j|
        = |(a i - b i) * ∏ j ∈ s, a j + b i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j)| := by
          congr 1; ring
      _ ≤ |(a i - b i) * ∏ j ∈ s, a j| + |b i * ((∏ j ∈ s, a j) - ∏ j ∈ s, b j)| :=
          abs_add_le _ _
      _ = |a i - b i| * |∏ j ∈ s, a j| + |b i| * |(∏ j ∈ s, a j) - ∏ j ∈ s, b j| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a i - b i| * 1 + 1 * ∑ j ∈ s, |a j - b j| := add_le_add
          (mul_le_mul_of_nonneg_left hprod_a (abs_nonneg _))
          (mul_le_mul (hb i (Finset.mem_insert_self i s)) (ih ha_s hb_s)
            (abs_nonneg _) zero_le_one)
      _ = |a i - b i| + ∑ j ∈ s, |a j - b j| := by ring

private lemma exists_rat_approx_unit_left {N : ℕ} (u : Fin N → ℝ) {c δ : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hδ : 0 < δ) :
    ∃ q : ℚ, 0 ≤ q ∧ q < 1 ∧ (q : ℝ) ≤ c ∧ c - δ < (q : ℝ) ∧
      ∀ k : Fin N, u k < (q : ℝ) ↔ u k < c := by
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · exact ⟨0, le_rfl, zero_lt_one, by simp, by simpa using hδ, fun _ ↦ by simp⟩
  · classical
    let S : Finset ℝ := (Finset.univ.image u).filter (· < c)
    let L : ℝ := if hS : S.Nonempty then max (c - δ) (max 0 (S.sup' hS id)) else max (c - δ) 0
    have hL_lt : L < c := by
      dsimp only [L]; split_ifs with hS
      · exact max_lt (by linarith)
          (max_lt hc_pos ((Finset.sup'_lt_iff hS).mpr fun _ hz ↦ (Finset.mem_filter.mp hz).2))
      · exact max_lt (by linarith) hc_pos
    have hL_ge0 : 0 ≤ L := by
      dsimp only [L]; split_ifs <;>
        [exact (le_max_left 0 _).trans (le_max_right _ _); exact le_max_right _ _]
    have hL_gt : c - δ ≤ L := by dsimp only [L]; split_ifs <;> exact le_max_left _ _
    obtain ⟨q, hLq, hqc⟩ := exists_rat_btwn hL_lt
    refine ⟨q, by exact_mod_cast (hL_ge0.trans_lt hLq).le, by exact_mod_cast (hqc.trans hc1),
      hqc.le, hL_gt.trans_lt hLq, fun k ↦ ⟨fun h ↦ h.trans hqc, fun hkc ↦ ?_⟩⟩
    have hkS : u k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem u (Finset.mem_univ k), hkc⟩
    have hleL : u k ≤ L := by
      dsimp only [L]; rw [dite_eq_left ⟨u k, hkS⟩]
      exact (Finset.le_sup' id hkS).trans ((le_max_right 0 _).trans (le_max_right _ _))
    exact hleL.trans_lt hLq

private lemma periodicIco_zero_zero_eq (x : ℝ) (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Discrepancy.periodicIco x x = Discrepancy.periodicIco 0 0 := by
  ext z
  simp only [Discrepancy.mem_periodicIco, lt_self_iff_false, ↓reduceIte, Set.mem_Ico]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨hx.1.trans h1, h2⟩
    · exact Or.inl ⟨h1, h2.trans hx.2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
    · by_cases hzx : x ≤ z
      · exact Or.inl ⟨hzx, h2⟩
      · exact Or.inr ⟨h1, lt_of_not_ge hzx⟩
    · linarith

private lemma exists_ratPeriodicBox_approx {d N : ℕ} (P : Fin N → Fin d → ℝ)
    {x y : Fin d → ℝ} (hx : x ∈ unitCube d) (hy : y ∈ unitCube d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : RatPeriodicBoxIdx d,
      Discrepancy.pointCount P (Discrepancy.periodicBox (ratVecCast p.1.1) (ratVecCast p.1.2)) =
        Discrepancy.pointCount P (Discrepancy.periodicBox x y) ∧
      |volume.real (Discrepancy.periodicBox (ratVecCast p.1.1) (ratVecCast p.1.2)) -
        volume.real (Discrepancy.periodicBox x y)| ≤ ε := by
  let δ : ℝ := ε / (2 * ((d : ℝ) + 1))
  have hδ_pos : 0 < δ := div_pos hε (by positivity)
  have hex_coord : ∀ i : Fin d, ∃ q₁ q₂ : ℚ,
      (0 ≤ q₁ ∧ q₁ < 1) ∧ (0 ≤ q₂ ∧ q₂ < 1) ∧
      (∀ k : Fin N, P k i ∈ Discrepancy.periodicIco (q₁ : ℝ) (q₂ : ℝ) ↔
        P k i ∈ Discrepancy.periodicIco (x i) (y i)) ∧
      |(if (q₁ : ℝ) < (q₂ : ℝ) then (q₂ : ℝ) - (q₁ : ℝ) else 1 - ((q₁ : ℝ) - (q₂ : ℝ))) -
        (if x i < y i then y i - x i else 1 - (x i - y i))| ≤ 2 * δ := fun i ↦ by
    have hxi := PaperLib.MeasureTheory.mem_unitCube.mp hx i
    have hyi := PaperLib.MeasureTheory.mem_unitCube.mp hy i
    rcases lt_trichotomy (x i) (y i) with hxy | hxy | hxy
    · let δ' : ℝ := min δ ((y i - x i) / 2)
      have hδ' : 0 < δ' := lt_min hδ_pos (by linarith)
      obtain ⟨q₁, hq₁0, hq₁1, hq₁x, hq₁δ, hq₁P⟩ :=
        exists_rat_approx_unit_left (fun k ↦ P k i) hxi.1 hxi.2 hδ'
      obtain ⟨q₂, hq₂0, hq₂1, hq₂y, hq₂δ, hq₂P⟩ :=
        exists_rat_approx_unit_left (fun k ↦ P k i) hyi.1 hyi.2 hδ'
      have hq12 : (q₁ : ℝ) < (q₂ : ℝ) := by
        have : δ' ≤ (y i - x i) / 2 := min_le_right _ _
        linarith
      refine ⟨q₁, q₂, ⟨hq₁0, hq₁1⟩, ⟨hq₂0, hq₂1⟩, fun k ↦ ?_, ?_⟩
      · simp only [Discrepancy.mem_periodicIco, hxy, hq12, ↓reduceIte, Set.mem_Ico]
        exact and_congr (by rw [← not_lt, ← not_lt]; exact not_congr (hq₁P k)) (hq₂P k)
      · simp only [hq12, hxy, ↓reduceIte]
        have h1 : |y i - (q₂ : ℝ)| ≤ δ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hq₂y)]
          exact (by linarith : y i - (q₂ : ℝ) ≤ δ').trans (min_le_left _ _)
        have h2 : |x i - (q₁ : ℝ)| ≤ δ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hq₁x)]
          exact (by linarith : x i - (q₁ : ℝ) ≤ δ').trans (min_le_left _ _)
        calc |((q₂ : ℝ) - (q₁ : ℝ)) - (y i - x i)|
            = |(x i - (q₁ : ℝ)) - (y i - (q₂ : ℝ))| := by ring_nf
          _ ≤ |x i - (q₁ : ℝ)| + |y i - (q₂ : ℝ)| := abs_sub _ _
          _ ≤ 2 * δ := by linarith
    · refine ⟨0, 0, ⟨le_rfl, zero_lt_one⟩, ⟨le_rfl, zero_lt_one⟩, fun k ↦ ?_, ?_⟩
      · simp only [Rat.cast_zero, hxy]
        rw [periodicIco_zero_zero_eq (y i) (hxy ▸ hxi)]
      · simp only [Rat.cast_zero, hxy, lt_self_iff_false, ↓reduceIte, sub_self, sub_zero,
          abs_zero]
        exact (mul_pos zero_lt_two hδ_pos).le
    · let δ' : ℝ := min δ ((x i - y i) / 2)
      have hδ' : 0 < δ' := lt_min hδ_pos (by linarith)
      obtain ⟨q₁, hq₁0, hq₁1, hq₁x, hq₁δ, hq₁P⟩ :=
        exists_rat_approx_unit_left (fun k ↦ P k i) hxi.1 hxi.2 hδ'
      obtain ⟨q₂, hq₂0, hq₂1, hq₂y, hq₂δ, hq₂P⟩ :=
        exists_rat_approx_unit_left (fun k ↦ P k i) hyi.1 hyi.2 hδ'
      have hq21 : (q₂ : ℝ) < (q₁ : ℝ) := by
        have : δ' ≤ (x i - y i) / 2 := min_le_right _ _
        linarith
      refine ⟨q₁, q₂, ⟨hq₁0, hq₁1⟩, ⟨hq₂0, hq₂1⟩, fun k ↦ ?_, ?_⟩
      · simp only [Discrepancy.mem_periodicIco, hxy.not_gt, hq21.not_gt, ↓reduceIte, Set.mem_Ico]
        exact or_congr (and_congr (by rw [← not_lt, ← not_lt]; exact not_congr (hq₁P k)) Iff.rfl)
          (and_congr Iff.rfl (hq₂P k))
      · simp only [hq21.not_gt, hxy.not_gt, ↓reduceIte]
        have h1 : |x i - (q₁ : ℝ)| ≤ δ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hq₁x)]
          exact (by linarith : x i - (q₁ : ℝ) ≤ δ').trans (min_le_left _ _)
        have h2 : |y i - (q₂ : ℝ)| ≤ δ := by
          rw [abs_of_nonneg (sub_nonneg.mpr hq₂y)]
          exact (by linarith : y i - (q₂ : ℝ) ≤ δ').trans (min_le_left _ _)
        calc |(1 - ((q₁ : ℝ) - (q₂ : ℝ))) - (1 - (x i - y i))|
            = |(x i - (q₁ : ℝ)) - (y i - (q₂ : ℝ))| := by ring_nf
          _ ≤ |x i - (q₁ : ℝ)| + |y i - (q₂ : ℝ)| := abs_sub _ _
          _ ≤ 2 * δ := by linarith
  choose q₁ q₂ hq₁ hq₂ hmem_P hlen_diff using hex_coord
  let pIdx : RatPeriodicBoxIdx d := ⟨(q₁, q₂), fun i ↦ ⟨hq₁ i, hq₂ i⟩⟩
  refine ⟨pIdx, ?_, ?_⟩
  · classical
    simp only [Discrepancy.pointCount_eq_card_filter]
    congr 1; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Discrepancy.mem_periodicBox,
      ratVecCast_apply]
    exact forall_congr' fun i ↦ hmem_P i k
  · have hp1 : ratVecCast pIdx.1.1 ∈ PaperLib.MeasureTheory.unitCube d :=
      PaperLib.MeasureTheory.mem_unitCube.mpr fun i ↦ by
        rw [Set.mem_Ico, ratVecCast_apply]; exact_mod_cast hq₁ i
    have hp2 : ratVecCast pIdx.1.2 ∈ PaperLib.MeasureTheory.unitCube d :=
      PaperLib.MeasureTheory.mem_unitCube.mpr fun i ↦ by
        rw [Set.mem_Ico, ratVecCast_apply]; exact_mod_cast hq₂ i
    rw [Discrepancy.volume_real_periodicBox hp1 hp2, Discrepancy.volume_real_periodicBox hx hy]
    have hbd1 : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        |if ratVecCast pIdx.1.1 i < ratVecCast pIdx.1.2 i then
          ratVecCast pIdx.1.2 i - ratVecCast pIdx.1.1 i else
          1 - (ratVecCast pIdx.1.1 i - ratVecCast pIdx.1.2 i)| ≤ 1 := fun i _ ↦ by
      have ha := PaperLib.MeasureTheory.mem_unitCube.mp hp1 i
      have hb := PaperLib.MeasureTheory.mem_unitCube.mp hp2 i
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have hbd2 : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        |if x i < y i then y i - x i else 1 - (x i - y i)| ≤ 1 := fun i _ ↦ by
      have ha := PaperLib.MeasureTheory.mem_unitCube.mp hx i
      have hb := PaperLib.MeasureTheory.mem_unitCube.mp hy i
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    refine (abs_finset_prod_sub_le Finset.univ hbd1 hbd2).trans ?_
    have hsum : ∑ i : Fin d, |(if ratVecCast pIdx.1.1 i < ratVecCast pIdx.1.2 i then
          ratVecCast pIdx.1.2 i - ratVecCast pIdx.1.1 i else
          1 - (ratVecCast pIdx.1.1 i - ratVecCast pIdx.1.2 i)) -
          (if x i < y i then y i - x i else 1 - (x i - y i))| ≤ (d : ℝ) * (2 * δ) := by
      have hcoord : ∀ i : Fin d,
          |(if ratVecCast pIdx.1.1 i < ratVecCast pIdx.1.2 i then
              ratVecCast pIdx.1.2 i - ratVecCast pIdx.1.1 i else
              1 - (ratVecCast pIdx.1.1 i - ratVecCast pIdx.1.2 i)) -
            (if x i < y i then y i - x i else 1 - (x i - y i))| ≤ 2 * δ := fun i ↦ by
        dsimp only [pIdx]
        simpa [ratVecCast_apply] using hlen_diff i
      exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans_eq (by simp [nsmul_eq_mul])
    refine hsum.trans ?_
    dsimp only [δ]
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    calc (d : ℝ) * (2 * (ε / (2 * ((d : ℝ) + 1))))
        = ((d : ℝ) / ((d : ℝ) + 1)) * ε := by field_simp [hd1.ne']
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right ((div_le_one hd1).mpr (by linarith)) hε.le
      _ = ε := one_mul ε

theorem discrepancy_periodicBoxesRat_eq {d n : ℕ} (P : Fin n → Fin d → ℝ) :
    discrepancy P (periodicBoxesRat d) = discrepancy P (periodicBoxes d) := by
  refine le_antisymm
    (discrepancy_mono P (periodicBoxesRat_subset d) (bddAbove_image_periodicBoxes P)) ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [discrepancy_def]
    refine csSup_le ⟨0, Discrepancy.periodicBox 0 0,
      mem_periodicBoxes_iff.mpr ⟨0, mem_unitCube.mpr fun _ ↦ ⟨le_rfl, zero_lt_one⟩,
        0, PaperLib.MeasureTheory.mem_unitCube.mpr fun _ ↦ ⟨le_rfl, zero_lt_one⟩, rfl⟩, by simp⟩ ?_
    rintro _ ⟨B, _, rfl⟩
    dsimp only
    rw [show |normLocalDiscrepancy P B| = 0 by simp, ← discrepancy_def]
    exact discrepancy_nonneg P (periodicBoxesRat d)
  · refine discrepancy_le_of_forall P (discrepancy_nonneg P (periodicBoxesRat d)) fun B hB ↦ ?_
    rcases mem_periodicBoxes_iff.mp hB with ⟨x, hx, y, hy, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨p, hcnt, hvol⟩ := exists_ratPeriodicBox_approx P hx hy hε
    have hmem : Discrepancy.periodicBox (ratVecCast p.1.1) (ratVecCast p.1.2) ∈
        periodicBoxesRat d := ⟨p, rfl⟩
    have hbdd : BddAbove ((fun B ↦ |normLocalDiscrepancy P B|) '' periodicBoxesRat d) :=
      (bddAbove_image_periodicBoxes P).mono (Set.image_mono (periodicBoxesRat_subset d))
    have hp_le := abs_normLocalDiscrepancy_le_discrepancy P hmem hbdd
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiff : |normLocalDiscrepancy P (Discrepancy.periodicBox x y)| ≤
        |normLocalDiscrepancy P (Discrepancy.periodicBox (ratVecCast p.1.1) (ratVecCast p.1.2))| +
          ε := by
      rw [normLocalDiscrepancy_eq_sub P _ hn.ne', normLocalDiscrepancy_eq_sub P _ hn.ne', hcnt]
      have hvol' : |volume.real (Discrepancy.periodicBox x y) -
          volume.real (Discrepancy.periodicBox (ratVecCast p.1.1) (ratVecCast p.1.2))| ≤ ε := by
        rwa [abs_sub_comm]
      have hsub := abs_sub_abs_le_abs_sub
        (volume.real (Discrepancy.periodicBox x y) -
          (Discrepancy.pointCount P (Discrepancy.periodicBox x y) : ℝ) / (n : ℝ))
        (volume.real (Discrepancy.periodicBox (ratVecCast p.1.1) (ratVecCast p.1.2)) -
          (Discrepancy.pointCount P (Discrepancy.periodicBox x y) : ℝ) / (n : ℝ))
      have hab : (volume.real (Discrepancy.periodicBox x y) -
          (Discrepancy.pointCount P (Discrepancy.periodicBox x y) : ℝ) / (n : ℝ)) -
          (volume.real (Discrepancy.periodicBox (ratVecCast p.1.1) (ratVecCast p.1.2)) -
            (Discrepancy.pointCount P (Discrepancy.periodicBox x y) : ℝ) / (n : ℝ)) =
          volume.real (Discrepancy.periodicBox x y) -
            volume.real (Discrepancy.periodicBox (ratVecCast p.1.1) (ratVecCast p.1.2)) := by
        ring
      rw [hab] at hsub
      linarith [hsub, hvol']
    linarith

/-! ### 4. Base-Case and Sharpness Witnesses under Standard Lean Axioms -/

/-- Zero-dimensional base case: for `0 ≤ ε`, `invStarDiscrepancy ε 0 = 1`. -/
theorem invStarDiscrepancy_zero_dim {ε : ℝ} (hε : 0 ≤ ε) : invStarDiscrepancy ε 0 = 1 := by
  have h0 : minStarDiscrepancy 1 0 = 0 := by
    refine le_antisymm ?_ (minStarDiscrepancy_nonneg 1 0)
    refine (minStarDiscrepancy_le_of_mem_closedUnitCube (P := fun _ _ ↦ 0)
      fun _ ↦ zero_mem_closedUnitCube 0).trans_eq ?_
    refine le_antisymm ?_ (starDiscrepancy_nonneg _)
    refine discrepancy_le_of_forall _ le_rfl fun B hB ↦ ?_
    rcases mem_anchoredBoxes_iff.mp hB with ⟨t, _, rfl⟩
    have hBu : anchoredBox t = Set.univ := by ext z; simp [mem_anchoredBox_iff]
    rw [hBu, normLocalDiscrepancy_eq_sub _ Set.univ one_ne_zero, Discrepancy.pointCount_univ,
      measureReal_def, volume_pi, Measure.pi_empty_univ, ENNReal.toReal_one]
    simp
  exact le_antisymm (invStarDiscrepancy_le le_rfl (h0.le.trans hε)) (one_le_invStarDiscrepancy ε 0)

/-- Sharp 1D upper bound: using the midpoint grid $(2k + 1) / (2n)$,
`minStarDiscrepancy n 1 ≤ 1 / (2 * n)` for all `1 ≤ n`. -/
theorem minStarDiscrepancy_le_half_div_one {n : ℕ} (hn : 1 ≤ n) :
    minStarDiscrepancy n 1 ≤ 1 / (2 * (n : ℝ)) := by
  let P : Fin n → Fin 1 → ℝ := fun k _ ↦ (2 * (k.val : ℝ) + 1) / (2 * (n : ℝ))
  have hP : ∀ k, P k ∈ closedUnitCube 1 := fun k ↦
    mem_closedUnitCube_iff.mpr fun _ ↦ by
      have hk := k.isLt
      have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
      have hk1 : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast hk
      linarith
  refine (minStarDiscrepancy_le_of_mem_closedUnitCube hP).trans ?_
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine discrepancy_le_of_forall P (by positivity) fun B hB ↦ ?_
  rcases mem_anchoredBoxes_iff.mp hB with ⟨t, ht, rfl⟩
  have ht0 := mem_closedUnitCube_iff.mp ht 0
  rw [normLocalDiscrepancy_eq_sub P (anchoredBox t) (by omega),
    volume_real_anchoredBox (mem_closedUnitCube_iff_le.mp ht).1, cornerVolume_def,
    Fin.prod_univ_one]
  classical
  have hlt : ∀ k : Fin n, P k ∈ anchoredBox t ↔ (2 * (k.val : ℝ) + 1) < 2 * (n : ℝ) * t 0 :=
    fun k ↦ by
      rw [mem_anchoredBox_iff, Fin.forall_fin_one]
      refine ⟨fun ⟨_, hkt⟩ ↦ ?_, fun hkt ↦ ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr ?_⟩⟩
      · exact (div_lt_iff₀ (by positivity)).mp hkt |>.trans_eq (by ring)
      · linarith
  let S : Finset (Fin n) := Finset.univ.filter fun k ↦ P k ∈ anchoredBox t
  have hcnt : Discrepancy.pointCount P (anchoredBox t) = S.card :=
    Discrepancy.pointCount_eq_card_filter P (anchoredBox t)
  rw [hcnt, abs_sub_le_iff]
  let m : ℕ := S.card
  have hm_le : m ≤ n := (Finset.card_le_univ S).trans_eq (by simp)
  have hmem_iff : ∀ k : Fin n, k ∈ S ↔ k.val < m := by
    intro k
    have hdown : ∀ a b : Fin n, a.val ≤ b.val → b ∈ S → a ∈ S := fun a b hab hb ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hlt] at hb ⊢
      have hab' : (a.val : ℝ) ≤ b.val := Nat.cast_le.mpr hab
      linarith
    have hsub : Finset.univ.filter (fun j : Fin n ↦ j.val < m) ⊆ S ∨
        S ⊆ Finset.univ.filter (fun j : Fin n ↦ j.val < m) := by
      by_cases hex : ∃ a ∈ S, m ≤ a.val
      · left
        obtain ⟨a, haS, ham⟩ := hex
        intro j hj
        exact hdown j a (le_trans (Nat.lt_of_lt_of_le (Finset.mem_filter.mp hj).2 ham).le le_rfl)
          haS
      · right
        push Not at hex
        intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hex j hj⟩
    have hcard_lt : (Finset.univ.filter fun j : Fin n ↦ j.val < m).card = m := by
      have heq : Finset.univ.filter (fun j : Fin n ↦ j.val < m) =
          (Finset.range m).attach.map
            ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le (Finset.mem_range.mp j.2) hm_le⟩,
              fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach]
        exact ⟨fun hj ↦ ⟨⟨j.1, Finset.mem_range.mpr hj⟩, rfl⟩,
          fun ⟨k, hk⟩ ↦ hk ▸ Finset.mem_range.mp k.2⟩
      rw [heq, Finset.card_map, Finset.card_attach, Finset.card_range]
    rcases hsub with h1 | h2
    · have heq := Finset.eq_of_subset_of_card_le h1 (by rw [hcard_lt])
      rw [← heq]; simp
    · have heq := Finset.eq_of_subset_of_card_le h2 (by rw [hcard_lt])
      rw [heq]; simp
  have hlower : (2 * (m : ℝ) - 1) ≤ 2 * (n : ℝ) * t 0 := by
    cases hm_eq : m with
    | zero => simp; linarith [mul_nonneg hnr.le ht0.1]
    | succ m' =>
      have hm'_lt : m' < n := by omega
      let k : Fin n := ⟨m', hm'_lt⟩
      have hkS : k ∈ S := (hmem_iff k).mpr (by dsimp [k]; omega)
      have hklt := (hlt k).mp (Finset.mem_filter.mp hkS).2
      have hcast : ((m' + 1 : ℕ) : ℝ) = (k.val : ℝ) + 1 := by push_cast; rfl
      linarith
  have hupper : 2 * (n : ℝ) * t 0 ≤ 2 * (m : ℝ) + 1 := by
    by_cases hmn : m < n
    · let k : Fin n := ⟨m, hmn⟩
      have hk_not : k ∉ S := fun h ↦ by have := (hmem_iff k).mp h; simp [k] at this
      have hk_ge : ¬ (2 * (k.val : ℝ) + 1 < 2 * (n : ℝ) * t 0) := fun h ↦
        hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, (hlt k).mpr h⟩)
      push Not at hk_ge
      simpa [k] using hk_ge
    · have heq : (m : ℝ) = n := congrArg Nat.cast (by omega : m = n)
      have hnt : (n : ℝ) * t 0 ≤ n := mul_le_of_le_one_right hnr.le ht0.2
      linarith
  have hm_eq_card : (m : ℝ) = (S.card : ℝ) := rfl
  constructor
  · calc t 0 - (S.card : ℝ) / (n : ℝ)
        = (2 * (n : ℝ) * t 0 - 2 * (m : ℝ)) / (2 * (n : ℝ)) := by
          rw [← hm_eq_card]; field_simp [hnr.ne']
      _ ≤ 1 / (2 * (n : ℝ)) := div_le_div_of_nonneg_right (by linarith) (by positivity)
  · calc (S.card : ℝ) / (n : ℝ) - t 0
        = (2 * (m : ℝ) - 2 * (n : ℝ) * t 0) / (2 * (n : ℝ)) := by
          rw [← hm_eq_card]; field_simp [hnr.ne']
      _ ≤ 1 / (2 * (n : ℝ)) := div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Sharp 1D inverse discrepancy bound: `invStarDiscrepancy ε 1 ≤ ⌈(2 * ε)⁻¹⌉₊` for `0 < ε`. -/
theorem invStarDiscrepancy_one_le_ceil {ε : ℝ} (hε : 0 < ε) :
    invStarDiscrepancy ε 1 ≤ (⌈(2 * ε)⁻¹⌉₊ : ℕ∞) := by
  let n : ℕ := ⌈(2 * ε)⁻¹⌉₊
  have hn1 : 1 ≤ n := Nat.ceil_pos.mpr (by positivity)
  have hle_n : (2 * ε)⁻¹ ≤ (n : ℝ) := Nat.le_ceil _
  have hdiv : 1 / (2 * (n : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ (n : ℝ) * (2 * ε) := by
      calc (1 : ℝ) = (2 * ε)⁻¹ * (2 * ε) := (inv_mul_cancel₀ (by positivity)).symm
        _ ≤ (n : ℝ) * (2 * ε) := mul_le_mul_of_nonneg_right hle_n (by positivity)
    linarith
  exact invStarDiscrepancy_le hn1 ((minStarDiscrepancy_le_half_div_one hn1).trans hdiv)

/-- Universal positive lower bound on `minStarDiscrepancy`: for all `1 ≤ d` and `1 ≤ n`,
`1 / (2 * n) ≤ minStarDiscrepancy n d`. -/
theorem half_div_le_minStarDiscrepancy {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    1 / (2 * (n : ℝ)) ≤ minStarDiscrepancy n d := by
  rw [le_minStarDiscrepancy_iff]
  intro P _
  let i0 : Fin d := ⟨0, hd⟩
  let x : Fin d → ℝ := fun i ↦ if i = i0 then 1 / (2 * (n : ℝ)) else 1
  have hx : x ∈ closedUnitCube d := mem_closedUnitCube_iff.mpr fun i ↦ by
    dsimp only [x]; split_ifs
    · have hnr : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hvol : volume.real (anchoredBox x) = 1 / (2 * (n : ℝ)) := by
    rw [volume_real_anchoredBox (mem_closedUnitCube_iff_le.mp hx).1, cornerVolume_def,
      ← Finset.prod_erase_mul Finset.univ x (Finset.mem_univ i0)]
    have hrest : ∏ i ∈ Finset.univ.erase i0, x i = 1 := Finset.prod_eq_one fun i hi ↦ by
      simp [x, (Finset.mem_erase.mp hi).1]
    simp only [x, hrest, one_mul, ↓reduceIte]
  have hle := abs_normLocalDiscrepancy_le_discrepancy P
    (mem_anchoredBoxes_iff.mpr ⟨x, hx, rfl⟩) (bddAbove_image_anchoredBoxes P)
  rw [← starDiscrepancy_def] at hle
  rw [normLocalDiscrepancy_eq_sub P (anchoredBox x) (by omega), hvol] at hle
  let m : ℕ := Discrepancy.pointCount P (anchoredBox x)
  have hm_abs : (1 : ℝ) ≤ |1 - 2 * (m : ℝ)| := by
    cases m with
    | zero => norm_num
    | succ m' =>
      rw [abs_of_nonpos (by push_cast; linarith)]
      push_cast; linarith
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcalc : |1 / (2 * (n : ℝ)) - (m : ℝ) / (n : ℝ)| = |1 - 2 * (m : ℝ)| / (2 * (n : ℝ)) := by
    rw [show 1 / (2 * (n : ℝ)) - (m : ℝ) / (n : ℝ) = (1 - 2 * (m : ℝ)) / (2 * (n : ℝ)) by
      field_simp [hnr.ne'], abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
  calc 1 / (2 * (n : ℝ)) ≤ |1 - 2 * (m : ℝ)| / (2 * (n : ℝ)) :=
        div_le_div_of_nonneg_right hm_abs (by positivity)
    _ = |1 / (2 * (n : ℝ)) - (m : ℝ) / (n : ℝ)| := hcalc.symm
    _ ≤ starDiscrepancy P := hle

/-- Tolerance-zero sharpness: for all `1 ≤ d`, `invStarDiscrepancy 0 d = ⊤`. -/
theorem invStarDiscrepancy_zero_eq_top {d : ℕ} (hd : 1 ≤ d) : invStarDiscrepancy 0 d = ⊤ := by
  by_contra hne
  obtain ⟨n, hn, hmin⟩ := invStarDiscrepancy_ne_top_iff.mp hne
  have hpos : 0 < 1 / (2 * (n : ℝ)) := by
    have : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  linarith [half_div_le_minStarDiscrepancy hn hd]

/-- VC-dimension sharpness counterexample: dropping `HasVCDimLe` fails the HNWW bound on
$[0, 1)$, using the countable measurable class of finite unions of rational half-open
intervals. -/
theorem not_hnww_without_hasVCDimLe :
    let Ω := {x : Fin 1 → ℝ // x ∈ PaperLib.MeasureTheory.unitCube 1}
    let μ : Measure Ω := (volume.restrict (PaperLib.MeasureTheory.unitCube 1)).comap Subtype.val
    let 𝒞 : Set (Set Ω) := Set.range fun S : Finset (ℚ × ℚ) ↦
      ⋃ p ∈ S, {x : Ω | (p.1 : ℝ) ≤ x.1 0 ∧ x.1 0 < (p.2 : ℝ)}
    IsProbabilityMeasure μ ∧ 𝒞.Countable ∧ (∀ B ∈ 𝒞, MeasurableSet B) ∧
      ¬ ∃ C > (0 : ℝ), ∀ {v N : ℕ}, 1 ≤ v → 1 ≤ N →
        ∃ P : Fin N → Ω, ∀ B ∈ 𝒞,
          |(∑ k : Fin N, B.indicator (1 : Ω → ℝ) (P k)) / (N : ℝ) - μ.real B| ≤
            C * Real.sqrt ((v : ℝ) / (N : ℝ)) := by
  intro Ω μ 𝒞
  have emb : MeasurableEmbedding (Subtype.val : Ω → Fin 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe (PaperLib.MeasureTheory.measurableSet_unitCube 1)
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [emb.comap_apply, Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
      Measure.restrict_apply_self, PaperLib.MeasureTheory.volume_unitCube]
  have hcount : 𝒞.Countable := Set.countable_range _
  have hmeas : ∀ B ∈ 𝒞, MeasurableSet B := by
    rintro _ ⟨S, rfl⟩
    refine Finset.measurableSet_biUnion S fun p _ ↦ ?_
    have hm0 : Measurable fun x : Ω ↦ x.1 0 := (measurable_pi_apply 0).comp measurable_subtype_coe
    exact (measurableSet_le measurable_const hm0).inter (measurableSet_lt hm0 measurable_const)
  refine ⟨hprob, hcount, hmeas, ?_⟩
  rintro ⟨C, hC, hbound⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (16 * C ^ 2)
  have hN_pos : 1 ≤ N := by
    by_contra h0
    have heq : N = 0 := by omega
    subst heq
    norm_num at hN
    linarith [sq_nonneg C]
  obtain ⟨P, hP⟩ := hbound (v := 1) (N := N) le_rfl hN_pos
  have hnr : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let δ : ℝ := 1 / (4 * (N : ℝ))
  have hδ : 0 < δ := by positivity
  have hex_int : ∀ k : Fin N, ∃ pq : ℚ × ℚ,
      (pq.1 : ℝ) ≤ (P k).1 0 ∧ (P k).1 0 < (pq.2 : ℝ) ∧
      (pq.2 : ℝ) - (pq.1 : ℝ) < 2 * δ := fun k ↦ by
    obtain ⟨q₁, hq₁a, hq₁b⟩ := exists_rat_btwn (show (P k).1 0 - δ < (P k).1 0 by linarith)
    obtain ⟨q₂, hq₂a, hq₂b⟩ := exists_rat_btwn (show (P k).1 0 < (P k).1 0 + δ by linarith)
    exact ⟨(q₁, q₂), hq₁b.le, hq₂a, by linarith⟩
  choose pq hpq_lo hpq_hi hpq_len using hex_int
  let S : Finset (ℚ × ℚ) := Finset.univ.image pq
  let B : Set Ω := ⋃ p ∈ S, {x : Ω | (p.1 : ℝ) ≤ x.1 0 ∧ x.1 0 < (p.2 : ℝ)}
  have hBC : B ∈ 𝒞 := ⟨S, rfl⟩
  have hPk_in : ∀ k : Fin N, P k ∈ B := fun k ↦
    Set.mem_biUnion (Finset.mem_image_of_mem pq (Finset.mem_univ k)) ⟨hpq_lo k, hpq_hi k⟩
  have hsum : (∑ k : Fin N, B.indicator (1 : Ω → ℝ) (P k)) / (N : ℝ) = 1 := by
    simp [hPk_in, hnr.ne']
  let J : Finset (Fin N) := Finset.univ
  have hB_sub : Subtype.val '' B ⊆ ⋃ k : Fin N,
      Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ico ((pq k).1 : ℝ) ((pq k).2 : ℝ) := by
    rintro z ⟨x, hxB, rfl⟩
    obtain ⟨p, hpS, hpx⟩ := Set.mem_iUnion₂.mp hxB
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hpS
    exact Set.mem_iUnion.mpr ⟨k, fun i _ ↦ by fin_cases i; exact ⟨hpx.1, hpx.2⟩⟩
  have hμ_le : μ B ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [emb.comap_apply]
    have hvol_le : volume.restrict (PaperLib.MeasureTheory.unitCube 1) (Subtype.val '' B) ≤
        volume (⋃ k : Fin N,
          Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ico ((pq k).1 : ℝ) ((pq k).2 : ℝ)) :=
      (Measure.restrict_apply_le _ _).trans (measure_mono hB_sub)
    refine hvol_le.trans ((measure_iUnion_le _).trans ?_)
    have hterm : ∀ k : Fin N,
        volume (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ico ((pq k).1 : ℝ) ((pq k).2 : ℝ)) ≤
          ENNReal.ofReal (2 * δ) := fun k ↦ by
      rw [MeasureTheory.volume_pi_pi, Fin.prod_univ_one, Real.volume_Ico]
      exact ENNReal.ofReal_le_ofReal (hpq_len k).le
    rw [tsum_fintype]
    refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    refine ENNReal.ofReal_le_ofReal ?_
    have heq : (N : ℝ) * (2 * δ) = 1 / 2 := by dsimp [δ]; field_simp [hnr.ne']; ring
    linarith
  have hμ_real_le : μ.real B ≤ 1 / 2 := by
    rw [MeasureTheory.measureReal_def]
    simpa [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ_le
  have hbd_B := hP B hBC
  rw [hsum] at hbd_B
  have hhalf_le : 1 / 2 ≤ |1 - μ.real B| := by
    have : 1 / 2 ≤ 1 - μ.real B := by linarith
    exact this.trans (le_abs_self _)
  have hsqrt_lt : C * Real.sqrt ((1 : ℝ) / (N : ℝ)) < 1 / 4 := by
    have h1 : 1 / (N : ℝ) < 1 / (16 * C ^ 2) := by
      exact one_div_lt_one_div_of_lt (by positivity) hN
    have h2 : Real.sqrt ((1 : ℝ) / (N : ℝ)) < 1 / (4 * C) := by
      refine (Real.sqrt_lt_sqrt (by positivity) h1).trans_eq ?_
      rw [show (1 : ℝ) / (16 * C ^ 2) = (1 / (4 * C)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    calc C * Real.sqrt ((1 : ℝ) / (N : ℝ))
        < C * (1 / (4 * C)) := mul_lt_mul_of_pos_left h2 hC
      _ = 1 / 4 := by field_simp [hC.ne']
  linarith

/-- Positive-VC sharpness counterexample: the hypothesis `1 ≤ v` cannot be dropped from the HNWW
theorem, because a singleton class has `HasVCDimLe _ 0` yet positive discrepancy. -/
theorem not_hnww_vc_zero :
    let Ω := {x : Fin 1 → ℝ // x ∈ PaperLib.MeasureTheory.unitCube 1}
    let μ : Measure Ω := (volume.restrict (PaperLib.MeasureTheory.unitCube 1)).comap Subtype.val
    let B₀ : Set Ω := {x : Ω | x.1 0 < 1 / 2}
    let 𝒞 : Set (Set Ω) := {B₀}
    IsProbabilityMeasure μ ∧ 𝒞.Countable ∧ (∀ B ∈ 𝒞, MeasurableSet B) ∧ HasVCDimLe 𝒞 0 ∧
      ¬ ∃ C > (0 : ℝ), ∀ {N : ℕ}, 1 ≤ N → ∃ P : Fin N → Ω, ∀ B ∈ 𝒞,
        |(∑ k : Fin N, B.indicator (1 : Ω → ℝ) (P k)) / (N : ℝ) - μ.real B| ≤
          C * Real.sqrt ((0 : ℝ) / (N : ℝ)) := by
  intro Ω μ B₀ 𝒞
  have emb : MeasurableEmbedding (Subtype.val : Ω → Fin 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe (PaperLib.MeasureTheory.measurableSet_unitCube 1)
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [emb.comap_apply, Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
      Measure.restrict_apply_self, PaperLib.MeasureTheory.volume_unitCube]⟩
  have hmeas : ∀ B ∈ 𝒞, MeasurableSet B := by
    rintro B hB
    rw [Set.mem_singleton_iff.mp hB]
    exact measurableSet_lt ((measurable_pi_apply 0).comp measurable_subtype_coe) measurable_const
  refine ⟨hprob, Set.countable_singleton B₀, hmeas, hasVCDimLe_singleton B₀ 0, ?_⟩
  rintro ⟨_, _, hbound⟩
  obtain ⟨P, hP⟩ := hbound (N := 1) le_rfl
  have hbd := hP B₀ rfl
  have hμB : μ.real B₀ = 1 / 2 := by
    have him : Subtype.val '' B₀ = Set.pi Set.univ fun _ : Fin 1 ↦ Set.Ico (0 : ℝ) (1 / 2) := by
      ext z; constructor
      · rintro ⟨x, hx, rfl⟩ i _
        fin_cases i
        exact ⟨(PaperLib.MeasureTheory.mem_unitCube.mp x.2 0).1, hx⟩
      · intro hz
        refine ⟨⟨z, PaperLib.MeasureTheory.mem_unitCube.mpr fun i ↦ by
          fin_cases i
          exact ⟨(hz 0 (Set.mem_univ _)).1, (hz 0 (Set.mem_univ _)).2.trans (by norm_num)⟩⟩,
          (hz 0 (Set.mem_univ _)).2, rfl⟩
    have hsub : Subtype.val '' B₀ ⊆ PaperLib.MeasureTheory.unitCube 1 := fun z hz ↦ by
      rcases hz with ⟨x, _, rfl⟩; exact x.2
    rw [MeasureTheory.measureReal_def, emb.comap_apply,
      Measure.restrict_apply' (PaperLib.MeasureTheory.measurableSet_unitCube 1),
      Set.inter_eq_left.mpr hsub, him, MeasureTheory.volume_pi_pi, Fin.prod_univ_one,
      Real.volume_Ico]
    norm_num
  simp only [Nat.cast_one, div_one, Real.sqrt_zero, mul_zero, hμB] at hbd
  by_cases h0 : P 0 ∈ B₀ <;> simp [h0] at hbd <;> norm_num at hbd

/-! ### 5. HNWW (2001) Theorem and Inverse Discrepancy Corollaries -/

private lemma hasVCDimLe_insert_empty {Ω : Type*} {𝒞 : Set (Set Ω)} {v : ℕ}
    (hvc : HasVCDimLe 𝒞 v) : HasVCDimLe (insert ∅ 𝒞) (v + 1) := by
  classical
  intro S hcard hshat
  obtain ⟨s₀, hs₀⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
  let S' : Finset Ω := S.erase s₀
  have hcard' : S'.card = v + 1 := by rw [Finset.card_erase_of_mem hs₀, hcard]; omega
  refine hvc S' hcard' fun T hTS' ↦ ?_
  have hins_sub : insert s₀ T ⊆ (S : Set Ω) := fun x hx ↦
    (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ Finset.mem_coe.mpr hs₀) fun hxT ↦
      Finset.coe_subset.mpr (Finset.erase_subset s₀ S) (hTS' hxT)
  obtain ⟨B, hB_mem, hEq⟩ := hshat hins_sub
  have hs₀_in : s₀ ∈ (S : Set Ω) ∩ B := hEq.symm ▸ Set.mem_insert s₀ T
  rcases Set.mem_insert_iff.mp hB_mem with rfl | hB𝒞
  · exact False.elim hs₀_in.2
  · refine ⟨B, hB𝒞, Set.ext fun z ↦ ⟨fun ⟨hzS', hzB⟩ ↦ ?_, fun hzT ↦ ?_⟩⟩
    · have hz_er := Finset.mem_erase.mp (Finset.mem_coe.mp hzS')
      exact (Set.mem_insert_iff.mp (hEq ▸ ⟨Finset.mem_coe.mpr hz_er.2, hzB⟩)).resolve_left hz_er.1
    · exact ⟨hTS' hzT, (show z ∈ (S : Set Ω) ∩ B from hEq.symm ▸ Set.mem_insert_of_mem s₀ hzT).2⟩

private lemma hasPseudoDimLe_indicatorClass {Ω : Type*} {𝒟 : Set (Set Ω)} {d : ℕ}
    (hvc : HasVCDimLe 𝒟 d) : HasPseudoDimLe (indicatorClass 𝒟) d := by
  classical
  rw [hasPseudoDimLe_iff]; intro x y hshat
  obtain ⟨_, ⟨B_all, _, rfl⟩, hall⟩ := hshat (fun _ ↦ true)
  obtain ⟨_, ⟨B_none, _, rfl⟩, hnone⟩ := hshat (fun _ ↦ false)
  have hy_lt_one (i : Fin (d + 1)) : y i < 1 := by
    have hi := (hall i).mpr rfl; by_cases hx : x i ∈ B_all <;> simp [hx] at hi <;> linarith
  have hy_nonneg (i : Fin (d + 1)) : 0 ≤ y i := by
    have hi : ¬ y i < B_none.indicator (1 : Ω → ℝ) (x i) := by simpa using (hnone i).not
    by_cases hx : x i ∈ B_none <;> simp [hx] at hi <;> linarith
  have hind_iff (B : Set Ω) (i : Fin (d + 1)) :
      y i < B.indicator (1 : Ω → ℝ) (x i) ↔ x i ∈ B := by
    by_cases hx : x i ∈ B <;> [simp [hx, hy_lt_one i]; simp [hx, not_lt.mpr (hy_nonneg i)]]
  have hinj : Function.Injective x := fun i j hij ↦ by
    by_contra hne; obtain ⟨_, ⟨B, _, rfl⟩, hiff⟩ := hshat (fun k ↦ decide (k = i))
    have hi : x i ∈ B := (hind_iff B i).mp ((hiff i).mpr (by simp))
    exact hne (of_decide_eq_true ((hiff j).mp ((hind_iff B j).mpr (hij ▸ hi)))).symm
  let S : Finset Ω := Finset.univ.image x
  have hcard : S.card = d + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine hvc S hcard fun T hTS ↦ ?_
  obtain ⟨_, ⟨B, hB, rfl⟩, hiff⟩ := hshat (fun i ↦ decide (x i ∈ T))
  refine ⟨B, hB, Set.ext fun z ↦ ⟨fun ⟨hzS, hzB⟩ ↦ ?_, fun hzT ↦ ?_⟩⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hzS)
    exact of_decide_eq_true ((hiff i).mp ((hind_iff B i).mpr hzB))
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hTS hzT))
    exact ⟨hTS hzT, (hind_iff B i).mp ((hiff i).mpr (decide_eq_true hzT))⟩

universe u in
/-- **Heinrich--Novak--Wasilkowski--Woźniakowski Theorem** (HNWW, *Acta Arith.* 96(3), 2001,
Theorem 4): there exists a universal constant $C > 0$ such that for every probability space
$(\Omega, \mu)$, every countable measurable family $\mathcal{C} \subseteq \mathcal{P}(\Omega)$
of VC-dimension at most $v \ge 1$, and every sample size $N \ge 1$, there exists an $N$-point
configuration $\mathcal{P} \in \Omega^N$ satisfying
$\sup_{B \in \mathcal{C}} \bigl| \frac{1}{N} \sum_{k=0}^{N-1} \mathbf{1}_B(P_k) - \mu(B) \bigr|
\le C \sqrt{v / N}$. -/
theorem hnww_exists_qmc_discrepancy_le_of_hasVCDimLe :
    ∃ C > (0 : ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (𝒞 : Set (Set Ω)), 𝒞.Countable → (∀ B ∈ 𝒞, MeasurableSet B) →
      ∀ {v N : ℕ}, 1 ≤ v → 1 ≤ N → HasVCDimLe 𝒞 v →
      ∃ P : Fin N → Ω, ∀ B ∈ 𝒞,
        |(∑ k : Fin N, B.indicator (1 : Ω → ℝ) (P k)) / (N : ℝ) - μ.real B| ≤
          C * Real.sqrt ((v : ℝ) / (N : ℝ)) := by
  refine ⟨480 * Real.sqrt 3, by positivity, fun {Ω} _ μ _ 𝒞 hcount hmeas {v N} hv hN hvc ↦ ?_⟩
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  let 𝒞₀ : Set (Set Ω) := insert ∅ 𝒞; let ℱ : Set (Ω → ℝ) := indicatorClass 𝒞₀
  let M : ℝ := 480 * Real.sqrt 3 * Real.sqrt ((v : ℝ) / (N : ℝ))
  let ν : Measure (Fin N → Ω) := Measure.pi (fun _ : Fin N ↦ μ)
  have hmeas₀ : ∀ B ∈ 𝒞₀, MeasurableSet B := by
    rintro B (rfl | hB) <;> [exact MeasurableSet.empty; exact hmeas B hB]
  have h0 : (0 : Ω → ℝ) ∈ ℱ := ⟨∅, Set.mem_insert ∅ 𝒞, by ext; simp⟩
  have hcountℱ : ℱ.Countable := (hcount.insert ∅).image _
  have hmeasℱ : ∀ f ∈ ℱ, Measurable f := fun _ hf ↦ measurable_of_mem_indicatorClass hmeas₀ hf
  have hintℱ : ∀ f ∈ ℱ, Integrable f μ := by
    rintro _ ⟨B, hB, rfl⟩; exact (integrable_const (1 : ℝ)).indicator (hmeas₀ B hB)
  have henv : ∀ f ∈ ℱ, ∀ z : Ω, |f z| ≤ (1 : ℝ) := fun f hf z ↦
    abs_le.mpr ⟨by linarith [(mem_Icc_of_mem_indicatorClass hf z).1],
      (mem_Icc_of_mem_indicatorClass hf z).2⟩
  have hosc : ∀ f ∈ ℱ, ∀ a b : Ω, |f a - f b| ≤ (1 : ℝ) := fun f hf a b ↦
    abs_le.mpr ⟨by linarith [(mem_Icc_of_mem_indicatorClass hf a).1,
        (mem_Icc_of_mem_indicatorClass hf b).2],
      by linarith [(mem_Icc_of_mem_indicatorClass hf a).2, (mem_Icc_of_mem_indicatorClass hf b).1]⟩
  have hpdim : HasPseudoDimLe ℱ (v + 1) :=
    hasPseudoDimLe_indicatorClass (hasVCDimLe_insert_empty hvc)
  have hmax := hpdim.integral_empiricalSupDiscrepancy_le_of_countable μ hN h0 hcountℱ hmeasℱ
    (memLp_const (1 : ℝ)) henv
  have hF_norm : (∫ _ : Ω, (1 : ℝ) ^ 2 ∂μ) ^ (1 / 2 : ℝ) = 1 := by simp [probReal_univ]
  have hdiv_le : (((v + 1 : ℕ) : ℝ) + 1) / (N : ℝ) ≤ 3 * ((v : ℝ) / (N : ℝ)) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right
      (by push_cast; linarith [show (1 : ℝ) ≤ v from Nat.one_le_cast.mpr hv]) (Nat.cast_nonneg N)
  have hint_le : ∫ P : Fin N → Ω, empiricalSupDiscrepancy μ ℱ P ∂ν ≤ M := by
    dsimp only [ν, M]; refine hmax.trans ?_; rw [hF_norm, mul_one]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le) (by positivity)).trans_eq
      (by rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), ← mul_assoc])
  obtain ⟨P, hP_le⟩ : ∃ P : Fin N → Ω, empiricalSupDiscrepancy μ ℱ P ≤ M := by
    by_contra! hgt
    have hg_int : Integrable (empiricalSupDiscrepancy μ ℱ) ν :=
      integrable_empiricalSupDiscrepancy_of_osc μ hcountℱ hmeasℱ hintℱ zero_le_one hosc
    have hsub_int := hg_int.sub (integrable_const M)
    have hint_sub_nonpos : ∫ P, (empiricalSupDiscrepancy μ ℱ P - M) ∂ν ≤ 0 := by
      rw [integral_sub hg_int (integrable_const M), integral_const, probReal_univ, smul_eq_mul,
        one_mul]; linarith
    have hint_sub_zero : ∫ P, (empiricalSupDiscrepancy μ ℱ P - M) ∂ν = 0 :=
      le_antisymm hint_sub_nonpos (integral_nonneg fun P ↦ sub_nonneg.mpr (hgt P).le)
    have hae : ∀ᵐ P ∂ν, empiricalSupDiscrepancy μ ℱ P - M = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun P ↦ sub_nonneg.mpr (hgt P).le) hsub_int).mp hint_sub_zero
    have hfalse : ∀ᵐ P ∂ν, False := hae.mono fun P h0 ↦ (sub_pos.mpr (hgt P)).ne' h0
    simp [ae_iff] at hfalse
  refine ⟨P, fun B hB ↦ ?_⟩
  have hfB : B.indicator (1 : Ω → ℝ) ∈ ℱ := ⟨B, Set.mem_insert_of_mem ∅ hB, rfl⟩
  have hstep := (abs_sub_le_empiricalSupDiscrepancy
    (bddAbove_empiricalSupDiscrepancy_of_osc μ hintℱ hosc P) hfB).trans hP_le
  rwa [empiricalExpectation_def, Fintype.card_fin, inv_mul_eq_div,
    integral_indicator_one (hmeas B hB)] at hstep

private lemma exists_qmc_unitCube_discrepancy_le_of_hasVCDimLe :
    ∃ C > (0 : ℝ), ∀ {d v N : ℕ}, 1 ≤ v → 1 ≤ N →
      ∀ 𝒞 : Set (Set (Fin d → ℝ)), 𝒞.Countable → (∀ B ∈ 𝒞, MeasurableSet B) →
      (∀ B ∈ 𝒞, B ⊆ PaperLib.MeasureTheory.unitCube d) → HasVCDimLe 𝒞 v →
      ∃ P : Fin N → Fin d → ℝ, (∀ k, P k ∈ PaperLib.MeasureTheory.unitCube d) ∧
        discrepancy P 𝒞 ≤ C * Real.sqrt ((v : ℝ) / (N : ℝ)) := by
  obtain ⟨C, hC_pos, hHNWW⟩ := hnww_exists_qmc_discrepancy_le_of_hasVCDimLe.{0}
  refine ⟨C, hC_pos, fun {d v N} hv hN 𝒞 hcount hmeas hsub hvc ↦ ?_⟩
  let Ω := {x : Fin d → ℝ // x ∈ PaperLib.MeasureTheory.unitCube d}
  let emb : MeasurableEmbedding (Subtype.val : Ω → Fin d → ℝ) :=
    MeasurableEmbedding.subtype_coe (PaperLib.MeasureTheory.measurableSet_unitCube d)
  let μ : Measure Ω := (volume.restrict (PaperLib.MeasureTheory.unitCube d)).comap Subtype.val
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [emb.comap_apply, Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
      Measure.restrict_apply_self, PaperLib.MeasureTheory.volume_unitCube]⟩
  let 𝒞' : Set (Set Ω) := (fun B : Set (Fin d → ℝ) ↦ Subtype.val ⁻¹' B) '' 𝒞
  have hcount' : 𝒞'.Countable := hcount.image _
  have hmeas' : ∀ B' ∈ 𝒞', MeasurableSet B' := by
    rintro _ ⟨B, hB, rfl⟩; exact (hmeas B hB).preimage measurable_subtype_coe
  have hvc' : HasVCDimLe 𝒞' v := by
    intro S' hcard' hshat'
    let S : Finset (Fin d → ℝ) := S'.image Subtype.val
    have hcard : S.card = v + 1 :=
      (Finset.card_image_of_injective S' Subtype.val_injective).trans hcard'
    refine hvc S hcard fun T hTS ↦ ?_
    let T' : Set Ω := Subtype.val ⁻¹' T
    have hT'S' : T' ⊆ (S' : Set Ω) := fun x hx ↦ by
      obtain ⟨y, hyS', hyx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hTS hx))
      exact (Subtype.ext hyx) ▸ Finset.mem_coe.mpr hyS'
    obtain ⟨B', ⟨B, hB, rfl⟩, hEq'⟩ := hshat' hT'S'
    refine ⟨B, hB, Set.ext fun z ↦ ⟨fun ⟨hzS, hzB⟩ ↦ ?_, fun hzT ↦ ?_⟩⟩
    · obtain ⟨x, hxS', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hzS)
      have hxT' : x ∈ (S' : Set Ω) ∩ Subtype.val ⁻¹' B := ⟨Finset.mem_coe.mpr hxS', hzB⟩
      rwa [hEq'] at hxT'
    · have hzS : z ∈ (S : Set (Fin d → ℝ)) := hTS hzT
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hzS)
      exact ⟨hzS, (show x ∈ (S' : Set Ω) ∩ Subtype.val ⁻¹' B from hEq'.symm ▸ hzT).2⟩
  obtain ⟨P', hP'⟩ := hHNWW μ 𝒞' hcount' hmeas' hv hN hvc'
  refine ⟨fun k ↦ (P' k).1, fun k ↦ (P' k).2,
    discrepancy_le_of_forall _ (by positivity) fun B hB ↦ ?_⟩
  have hbd := hP' (Subtype.val ⁻¹' B) ⟨B, hB, rfl⟩
  have him : (Subtype.val : Ω → Fin d → ℝ) '' ((Subtype.val : Ω → Fin d → ℝ) ⁻¹' B) = B :=
    Set.ext fun z ↦ ⟨by rintro ⟨_, hx, rfl⟩; exact hx, fun hz ↦ ⟨⟨z, hsub B hB hz⟩, hz, rfl⟩⟩
  have hvol : μ.real (Subtype.val ⁻¹' B) = volume.real B := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, emb.comap_apply, him,
      Measure.restrict_apply' (PaperLib.MeasureTheory.measurableSet_unitCube d),
      Set.inter_eq_self_of_subset_left (hsub B hB)]
  have hsum : (∑ k : Fin N, (Subtype.val ⁻¹' B).indicator (1 : Ω → ℝ) (P' k)) =
      ∑ k : Fin N, B.indicator (1 : (Fin d → ℝ) → ℝ) (P' k).1 :=
    Finset.sum_congr rfl fun k _ ↦ by by_cases hk : (P' k).1 ∈ B <;> simp [hk]
  rw [hvol, hsum] at hbd
  rwa [normLocalDiscrepancy_eq_sub _ B (by omega), Discrepancy.cast_pointCount_eq_sum_indicator,
    abs_sub_comm]

/-- HNWW discrepancy upper bound for QMC star $L_\infty$ discrepancy (`O(√(d / N))`). -/
theorem exists_qmc_starDiscrepancy_le :
    ∃ C > (0 : ℝ), ∀ (d N : ℕ), 1 ≤ d → 1 ≤ N →
      ∃ P : Fin N → Fin d → ℝ, (∀ k, P k ∈ PaperLib.MeasureTheory.unitCube d) ∧
        starDiscrepancy P ≤ C * Real.sqrt ((d : ℝ) / (N : ℝ)) := by
  obtain ⟨C, hC, hU⟩ := exists_qmc_unitCube_discrepancy_le_of_hasVCDimLe
  refine ⟨C, hC, fun d N hd hN ↦ ?_⟩
  have hsub : ∀ B ∈ anchoredBoxesRat d, B ⊆ PaperLib.MeasureTheory.unitCube d := by
    rintro _ ⟨q, rfl⟩ z hz; rw [mem_anchoredBox_iff] at hz
    exact PaperLib.MeasureTheory.mem_unitCube.mpr fun i ↦
      ⟨(hz i).1, (hz i).2.trans_le ((ratVecCast_mem_Icc q).2 i)⟩
  obtain ⟨P, hP, hdisc⟩ := hU hd hN (anchoredBoxesRat d) (countable_anchoredBoxesRat d)
    (fun _ hB ↦ measurableSet_of_mem_anchoredBoxesRat hB) hsub (hasVCDimLe_anchoredBoxesRat d)
  exact ⟨P, hP, discrepancy_anchoredBoxesRat_eq P ▸ hdisc⟩

/-- HNWW discrepancy upper bound for QMC extreme $L_\infty$ discrepancy (`O(√(d / N))`). -/
theorem exists_qmc_extremeDiscrepancy_le :
    ∃ C > (0 : ℝ), ∀ (d N : ℕ), 1 ≤ d → 1 ≤ N →
      ∃ P : Fin N → Fin d → ℝ, (∀ k, P k ∈ PaperLib.MeasureTheory.unitCube d) ∧
        extremeDiscrepancy P ≤ C * Real.sqrt ((d : ℝ) / (N : ℝ)) := by
  obtain ⟨C, hC, hU⟩ := exists_qmc_unitCube_discrepancy_le_of_hasVCDimLe
  refine ⟨C * Real.sqrt 2, by positivity, fun d N hd hN ↦ ?_⟩
  have hsub : ∀ B ∈ unanchoredBoxesRat d, B ⊆ PaperLib.MeasureTheory.unitCube d := by
    rintro _ ⟨p, rfl⟩ z hz; rw [Discrepancy.mem_axisBox] at hz
    obtain ⟨hx, hy, _⟩ := ratAxisBoxIdx_mem_Icc p
    exact PaperLib.MeasureTheory.mem_unitCube.mpr fun i ↦
      ⟨(hx.1 i).trans (hz i).1, (hz i).2.trans_le (hy.2 i)⟩
  obtain ⟨P, hP, hdisc⟩ := hU (by omega : 1 ≤ 2 * d) hN (unanchoredBoxesRat d)
    (countable_unanchoredBoxesRat d) (fun _ hB ↦ measurableSet_of_mem_unanchoredBoxesRat hB)
    hsub (hasVCDimLe_unanchoredBoxesRat d)
  rw [discrepancy_unanchoredBoxesRat_eq] at hdisc
  refine ⟨P, hP, hdisc.trans_eq ?_⟩
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, Real.sqrt_mul zero_le_two, mul_assoc,
    mul_comm (Real.sqrt 2)]

/-- HNWW discrepancy upper bound for QMC periodic $L_\infty$ discrepancy
(`O(√(d log(d + 1) / N))`). -/
theorem exists_qmc_periodicDiscrepancy_le :
    ∃ C > (0 : ℝ), ∀ (d N : ℕ), 1 ≤ d → 1 ≤ N →
      ∃ P : Fin N → Fin d → ℝ, (∀ k, P k ∈ PaperLib.MeasureTheory.unitCube d) ∧
        discrepancy P (periodicBoxes d) ≤
          C * Real.sqrt ((d : ℝ) * Real.log ((d : ℝ) + 1) / (N : ℝ)) := by
  obtain ⟨C, hC, hU⟩ := exists_qmc_unitCube_discrepancy_le_of_hasVCDimLe
  refine ⟨C * Real.sqrt 98, by positivity, fun d N hd hN ↦ ?_⟩
  let v : ℕ := ⌈48 * (d : ℝ) * Real.log ((d : ℝ) + 2)⌉₊
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1_r : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hlog2 : 1 < Real.log ((d : ℝ) + 2) :=
    (Real.lt_log_iff_exp_lt (by linarith)).mpr (Real.exp_one_lt_d9.trans_le (by linarith))
  have hv1 : 1 ≤ v := Nat.ceil_pos.mpr (by positivity)
  have hsub : ∀ B ∈ periodicBoxesRat d, B ⊆ PaperLib.MeasureTheory.unitCube d := fun B hB ↦
    subset_unitCube_of_mem_periodicBoxes (periodicBoxesRat_subset d hB)
  obtain ⟨P, hP, hdisc⟩ := hU hv1 hN (periodicBoxesRat d) (countable_periodicBoxesRat d)
    (fun _ hB ↦ measurableSet_of_mem_periodicBoxesRat hB) hsub (hasVCDimLe_periodicBoxesRat d)
  rw [discrepancy_periodicBoxesRat_eq] at hdisc
  have hv_lt : (v : ℝ) < 48 * (d : ℝ) * Real.log ((d : ℝ) + 2) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hlog_le : Real.log ((d : ℝ) + 2) ≤ 2 * Real.log ((d : ℝ) + 1) := by
    have := Real.log_le_log (by positivity) (show (d : ℝ) + 2 ≤ ((d : ℝ) + 1) ^ 2 by nlinarith)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have h1_le : (1 : ℝ) ≤ 2 * (d : ℝ) * Real.log ((d : ℝ) + 1) := by
    have hlog_d1 : (1 / 2 : ℝ) < Real.log ((d : ℝ) + 1) :=
      ((by norm_num : (1 / 2 : ℝ) < 0.6931471803).trans Real.log_two_gt_d9).trans_le
        (Real.log_le_log (by norm_num) (by linarith))
    nlinarith
  have hdiv_le : (v : ℝ) / (N : ℝ) ≤ 98 * ((d : ℝ) * Real.log ((d : ℝ) + 1) / (N : ℝ)) := by
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg N)
  refine ⟨P, hP, hdisc.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiv_le)
    hC.le).trans_eq ?_)⟩
  rw [Real.sqrt_mul (by norm_num), mul_assoc]

/-- **HNWW Polynomial Tractability for Star $L_\infty$ Discrepancy** (HNWW 2001): there exists
$C > 0$ such that $n^*_\infty(\varepsilon, d) \le \lceil C d \varepsilon^{-2} \rceil$ for all
$d \ge 1$ and $\varepsilon > 0$. -/
theorem hnww_star_discrepancy_bound :
    ∃ C > (0 : ℝ), ∀ (d : ℕ) {ε : ℝ}, 1 ≤ d → 0 < ε →
      invStarDiscrepancy ε d ≤ (⌈C * (d : ℝ) * ε⁻¹ ^ 2⌉₊ : ℕ∞) := by
  obtain ⟨C₀, hC₀, hQMC⟩ := exists_qmc_starDiscrepancy_le
  refine ⟨C₀ ^ 2, by positivity, fun d ε hd hε ↦
    invStarDiscrepancy_le_ceil_of_minStarDiscrepancy_le hd hC₀ hε fun N hN ↦ ?_⟩
  obtain ⟨P, hP, hdisc⟩ := hQMC d N hd hN
  refine (minStarDiscrepancy_le_of_mem_closedUnitCube fun k ↦ mem_closedUnitCube_iff.mpr fun i ↦
    ⟨(PaperLib.MeasureTheory.mem_unitCube.mp (hP k) i).1,
      (PaperLib.MeasureTheory.mem_unitCube.mp (hP k) i).2.le⟩).trans hdisc

/-- **HNWW Polynomial Tractability for Extreme $L_\infty$ Discrepancy** (HNWW 2001): there exists
$C > 0$ such that $n^{\mathrm{ex}}_\infty(\varepsilon, d) \le \lceil C d \varepsilon^{-2} \rceil$
for all $d \ge 1$ and $\varepsilon > 0$. -/
theorem hnww_extreme_discrepancy_bound :
    ∃ C > (0 : ℝ), ∀ (d : ℕ) {ε : ℝ}, 1 ≤ d → 0 < ε →
      invExtremeDiscrepancy ε d ≤ (⌈C * (d : ℝ) * ε⁻¹ ^ 2⌉₊ : ℕ∞) := by
  obtain ⟨C₀, hC₀, hQMC⟩ := exists_qmc_extremeDiscrepancy_le
  refine ⟨C₀ ^ 2, by positivity, fun d ε hd hε ↦ ?_⟩
  set N₀ : ℕ := ⌈C₀ ^ 2 * (d : ℝ) * ε⁻¹ ^ 2⌉₊
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hN₀ : 1 ≤ N₀ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨P, hP, hdisc⟩ := hQMC d N₀ hd hN₀
  have hmin : minExtremeDiscrepancy N₀ d ≤ extremeDiscrepancy P :=
    minExtremeDiscrepancy_le_of_mem_closedUnitCube fun k ↦ mem_closedUnitCube_iff.mpr fun i ↦
      ⟨(mem_unitCube.mp (hP k) i).1, (mem_unitCube.mp (hP k) i).2.le⟩
  have hdiv : (d : ℝ) / (N₀ : ℝ) ≤ (ε / C₀) ^ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hN₀),
      show (ε / C₀) ^ 2 * (N₀ : ℝ) = (N₀ : ℝ) * ε ^ 2 / C₀ ^ 2 by ring, le_div_iff₀ (by positivity)]
    have hmul := ((show C₀ ^ 2 * (d : ℝ) = (C₀ ^ 2 * (d : ℝ) * ε⁻¹ ^ 2) * ε ^ 2 by
      field_simp [hε.ne']).le).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    linarith
  have hsqrt := (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by positivity))
  have hε_le : C₀ * Real.sqrt ((d : ℝ) / (N₀ : ℝ)) ≤ ε :=
    (mul_le_mul_of_nonneg_left hsqrt hC₀.le).trans_eq (mul_div_cancel₀ ε hC₀.ne')
  exact invExtremeDiscrepancy_le hN₀ (hmin.trans (hdisc.trans hε_le))

/-- **HNWW Polynomial Tractability for Periodic $L_\infty$ Discrepancy**: there exists $C > 0$
such that $n^{\mathrm{per}}_\infty(\varepsilon, d) \le
\lceil C d \log(d + 1) \varepsilon^{-2} \rceil$ for all $d \ge 1$ and $\varepsilon > 0$. -/
theorem hnww_periodic_discrepancy_bound :
    ∃ C > (0 : ℝ), ∀ (d : ℕ) {ε : ℝ}, 1 ≤ d → 0 < ε →
      invPeriodicDiscrepancy ε d ≤ (⌈C * (d : ℝ) * Real.log ((d : ℝ) + 1) * ε⁻¹ ^ 2⌉₊ : ℕ∞) := by
  obtain ⟨C₀, hC₀, hQMC⟩ := exists_qmc_periodicDiscrepancy_le
  refine ⟨C₀ ^ 2, by positivity, fun d ε hd hε ↦ ?_⟩
  set N₀ : ℕ := ⌈C₀ ^ 2 * (d : ℝ) * Real.log ((d : ℝ) + 1) * ε⁻¹ ^ 2⌉₊
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog_pos : 0 < Real.log ((d : ℝ) + 1) :=
    Real.log_pos (by linarith [show (1 : ℝ) ≤ d from Nat.one_le_cast.mpr hd])
  have hN₀ : 1 ≤ N₀ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨P, hP, hdisc⟩ := hQMC d N₀ hd hN₀
  have hmin : minPeriodicDiscrepancy N₀ d ≤ discrepancy P (periodicBoxes d) :=
    minPeriodicDiscrepancy_le_of_mem_unitCube hP
  have hdiv : (d : ℝ) * Real.log ((d : ℝ) + 1) / (N₀ : ℝ) ≤ (ε / C₀) ^ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hN₀),
      show (ε / C₀) ^ 2 * (N₀ : ℝ) = (N₀ : ℝ) * ε ^ 2 / C₀ ^ 2 by ring, le_div_iff₀ (by positivity)]
    have hmul := ((show C₀ ^ 2 * (d : ℝ) * Real.log ((d : ℝ) + 1) =
        (C₀ ^ 2 * (d : ℝ) * Real.log ((d : ℝ) + 1) * ε⁻¹ ^ 2) * ε ^ 2 by
      field_simp [hε.ne']).le).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
    linarith
  have hsqrt := (Real.sqrt_le_sqrt hdiv).trans_eq (Real.sqrt_sq (by positivity))
  have hε_le : C₀ * Real.sqrt ((d : ℝ) * Real.log ((d : ℝ) + 1) / (N₀ : ℝ)) ≤ ε :=
    (mul_le_mul_of_nonneg_left hsqrt hC₀.le).trans_eq (mul_div_cancel₀ ε hC₀.ne')
  exact invPeriodicDiscrepancy_le hN₀ (hmin.trans (hdisc.trans hε_le))

end NumberTheory.BracketingCover

