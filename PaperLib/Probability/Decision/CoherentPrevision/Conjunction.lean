module

public import PaperLib.Probability.Decision.CoherentPrevision.Representation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conjunctions of Conditional Events and Fréchet–Hoeffding Bounds

This module formalizes Gilio and Sanfilippo's `n`-ary conjunction of conditional events as a
conditional random quantity together with its fundamental coherence, monotonicity, and
Fréchet–Hoeffding properties:

1. **Conjunction of conditional events**: `PaperLib.ProbabilityTheory.conjunctionIndicator` and its
   `AssessedQuantity` bundle `PaperLib.ProbabilityTheory.conjunctionAssessed`, together with the
   binary explicit specialization `PaperLib.ProbabilityTheory.conjunctionPairIndicator` and the
   coherent conjunction-book predicate `PaperLib.ProbabilityTheory.IsCoherentConjunctionBook`.
2. **Constructive bottom-up existence and extension**: `IsCoherent.exists_conjunctionBook` and
   `IsCoherentConjunctionBook.exists_extend`, showing by induction on subset cardinality via
   de Finetti's Fundamental Theorem of Prevision that every coherent conditional probability
   assessment extends to a coherent conjunction assessment on finite families.
3. **Bounds, monotonicity, and Fréchet–Hoeffding inequalities**:
   `IsCoherentConjunctionBook.prevision_mem_Icc`,
   `IsCoherentConjunctionBook.prevision_le_of_subset`,
   `IsCoherentConjunctionBook.frechet_hoeffding_bounds`, and binary specialization
   `IsCoherentConjunctionBook.pair_frechet_hoeffding_bounds`.
4. **Unit and zero absorption laws**: `IsCoherentConjunctionBook.prevision_eq_one_iff`,
   `IsCoherentConjunctionBook.prevision_eq_zero_of_subset`,
   `IsCoherentConjunctionBook.exists_ne_zero_of_prevision_pos`, and
   `IsCoherentConjunctionBook.conjunction_eq_zero_iff`.
5. **Concrete `Fin 4` witness**: `isCoherentConjunctionBook_fin4` demonstrating joint
   satisfiability on non-trivial strictly fractional values (`x₁ = x₂ = 1 / 2`, `x₁₂ = 3 / 10`).

## Main declarations

* `PaperLib.ProbabilityTheory.conjunctionActive`: union `⋃ i ∈ S, (e i).condition` of conditioning
  events.
* `PaperLib.ProbabilityTheory.conjunctionIndicator`,
  `PaperLib.ProbabilityTheory.conjunctionPairIndicator`,
  `PaperLib.ProbabilityTheory.conjunctionAssessed`: `n`-ary and binary conjunction random
  quantities.
* `PaperLib.ProbabilityTheory.IsCoherentConjunctionBook`: coherence of a prevision tuple `(x S)`
  over all nonempty subsets `S ⊆ F`.
* `PaperLib.ProbabilityTheory.IsCoherent.exists_conjunctionBook`,
  `PaperLib.ProbabilityTheory.IsCoherentConjunctionBook.exists_extend`: bottom-up coherent
  extension.
* `PaperLib.ProbabilityTheory.IsCoherentConjunctionBook.prevision_mem_Icc`,
  `PaperLib.ProbabilityTheory.IsCoherentConjunctionBook.prevision_le_of_subset`,
  `PaperLib.ProbabilityTheory.IsCoherentConjunctionBook.frechet_hoeffding_bounds`,
  `PaperLib.ProbabilityTheory.IsCoherentConjunctionBook.pair_frechet_hoeffding_bounds`:
  monotonicity and Fréchet–Hoeffding bounds.
* `PaperLib.ProbabilityTheory.IsCoherentConjunctionBook.prevision_eq_one_iff`,
  `PaperLib.ProbabilityTheory.IsCoherentConjunctionBook.prevision_eq_zero_of_subset`,
  `PaperLib.ProbabilityTheory.IsCoherentConjunctionBook.conjunction_eq_zero_iff`: unit and zero
  absorption criteria.
* `PaperLib.ProbabilityTheory.isCoherentConjunctionBook_fin4`: explicit non-trivial `Fin 4` witness.

## References

* A. Gilio and G. Sanfilippo, "Conditional Random Quantities and Compounds of Conditionals",
  *Studia Logica* (2013), doi:10.1007/s11225-013-9511-6.
* G. Coletti and R. Scozzafava, "Characterization of coherent conditional probabilities as a tool
  for their assessment and extension", *Internat. J. Uncertain. Fuzziness Knowledge-Based Systems*
  (1996), doi:10.1142/s021848859600007x.
* P. Walley, *Statistical Reasoning with Imprecise Probabilities*, Springer, 1991,
  doi:10.1007/978-1-4899-3472-7.
* B. de Finetti, *Theory of Probability*, John Wiley & Sons, 2017,
  doi:10.1002/9781119286387.
-/

public section

open Set

namespace PaperLib.ProbabilityTheory

/-! ### 1. Conjunction of conditional events and coherent conjunction books -/

section ConjunctionDefs

/-- Active conditioning event `⋃ i ∈ S, (e i).condition` for a finite family `S` of conditional
events. -/
@[expose] def conjunctionActive {Ω ι : Type*} (e : ι → ConditionalEvent Ω) (S : Finset ι) :
    Set Ω :=
  ⋃ i ∈ S, (e i).condition

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.conjunctionActive`. -/
theorem conjunctionActive_def {Ω ι : Type*} (e : ι → ConditionalEvent Ω) (S : Finset ι) :
    conjunctionActive e S = ⋃ i ∈ S, (e i).condition :=
  rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.conjunctionActive`. -/
@[grind =]
theorem mem_conjunctionActive_iff {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {S : Finset ι} {ω : Ω} :
    ω ∈ conjunctionActive e S ↔ ∃ i ∈ S, ω ∈ (e i).condition := by
  simp only [conjunctionActive_def, mem_iUnion, exists_prop]

/-- Nonemptiness of `conjunctionActive e S` whenever `S` is nonempty. -/
theorem conjunctionActive_nonempty {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    {S : Finset ι} (hS : S.Nonempty) : (conjunctionActive e S).Nonempty := by
  obtain ⟨i, hi⟩ := hS
  obtain ⟨ω, hω⟩ := (e i).condition_nonempty
  exact ⟨ω, mem_conjunctionActive_iff.mpr ⟨i, hi, hω⟩⟩

/-- `conjunctionActive` is monotone with respect to `Finset` inclusion. -/
theorem conjunctionActive_subset_of_subset {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {S₁ S₂ : Finset ι} (hsub : S₁ ⊆ S₂) :
    conjunctionActive e S₁ ⊆ conjunctionActive e S₂ := by
  intro ω hω
  obtain ⟨i, hi, hHi⟩ := mem_conjunctionActive_iff.mp hω
  exact mem_conjunctionActive_iff.mpr ⟨i, hsub hi, hHi⟩

private noncomputable def conjunctionVoidSubset {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (S : Finset ι) (ω : Ω) : Finset ι := by
  classical
  exact S.filter fun i ↦ ω ∉ (e i).condition

private lemma mem_conjunctionVoidSubset_iff {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {S : Finset ι} {ω : Ω} {i : ι} :
    i ∈ conjunctionVoidSubset e S ω ↔ i ∈ S ∧ ω ∉ (e i).condition := by
  classical
  simp [conjunctionVoidSubset]

private lemma conjunctionVoidSubset_subset {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (S : Finset ι) (ω : Ω) : conjunctionVoidSubset e S ω ⊆ S := by
  intro i hi
  exact (mem_conjunctionVoidSubset_iff.mp hi).1

private lemma conjunctionVoidSubset_ssubset {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {S : Finset ι} {ω : Ω} (hω : ω ∈ conjunctionActive e S) :
    conjunctionVoidSubset e S ω ⊂ S := by
  obtain ⟨i, hiS, hiH⟩ := mem_conjunctionActive_iff.mp hω
  rw [Finset.ssubset_iff_of_subset (conjunctionVoidSubset_subset e S ω)]
  exact ⟨i, hiS, fun hmem ↦ (mem_conjunctionVoidSubset_iff.mp hmem).2 hiH⟩

/-- Called-off indicator of the conjunction `⋀ i ∈ S, e i` with sub-conjunction previsions
`x : Finset ι → ℝ`. Equals `0` if some active member is false, `1` if all members are true (or `S`
is empty), `x T` when `T = {i ∈ S | ω ∉ (e i).condition}` is nonempty and no member is false, and
in particular `x S` outside `conjunctionActive e S`. -/
@[expose] noncomputable def conjunctionIndicator {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (x : Finset ι → ℝ) (S : Finset ι) (ω : Ω) : ℝ := by
  classical
  exact if ∃ i ∈ S, ω ∈ (e i).condition ∧ ω ∉ (e i).event then 0
    else if (S.filter (fun i ↦ ω ∉ (e i).condition)).Nonempty then
      x (S.filter (fun i ↦ ω ∉ (e i).condition))
    else 1

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.conjunctionIndicator`. -/
theorem conjunctionIndicator_def {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (x : Finset ι → ℝ) (S : Finset ι) (ω : Ω) :
    conjunctionIndicator e x S ω =
      (by
        classical
        exact if ∃ i ∈ S, ω ∈ (e i).condition ∧ ω ∉ (e i).event then 0
          else if (S.filter (fun i ↦ ω ∉ (e i).condition)).Nonempty then
            x (S.filter (fun i ↦ ω ∉ (e i).condition))
          else 1) :=
  rfl

private lemma all_true_of_not_false_of_not_void {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {S : Finset ι} {ω : Ω}
    (hno_false : ¬ ∃ i ∈ S, ω ∈ (e i).condition ∧ ω ∉ (e i).event)
    (hno_void : ¬ (conjunctionVoidSubset e S ω).Nonempty) :
    ∀ i ∈ S, ω ∈ (e i).event ∩ (e i).condition := by
  intro i hi
  have hiH : ω ∈ (e i).condition := by
    by_contra hn
    exact hno_void ⟨i, mem_conjunctionVoidSubset_iff.mpr ⟨hi, hn⟩⟩
  have hiE : ω ∈ (e i).event := by
    by_contra hn
    exact hno_false ⟨i, hi, hiH, hn⟩
  exact ⟨hiE, hiH⟩

private lemma conjunctionIndicator_eq_ite_void {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (x : Finset ι → ℝ) (S : Finset ι) (ω : Ω) :
    conjunctionIndicator e x S ω =
      (by
        classical
        exact if ∃ i ∈ S, ω ∈ (e i).condition ∧ ω ∉ (e i).event then 0
          else if (conjunctionVoidSubset e S ω).Nonempty then x (conjunctionVoidSubset e S ω)
          else 1) := by
  classical
  rw [conjunctionIndicator_def]
  have hfilt : (S.filter (fun i ↦ ω ∉ (e i).condition)) = conjunctionVoidSubset e S ω := by
    ext i
    simp [mem_conjunctionVoidSubset_iff]
  simp only [hfilt]

/-- If every `i ∈ S` is true at `ω`, then `conjunctionIndicator e x S ω = 1`. -/
theorem conjunctionIndicator_of_all_true {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {x : Finset ι → ℝ} {S : Finset ι} {ω : Ω}
    (hall : ∀ i ∈ S, ω ∈ (e i).event ∩ (e i).condition) :
    conjunctionIndicator e x S ω = 1 := by
  classical
  rw [conjunctionIndicator_eq_ite_void]
  have hno_false : ¬ ∃ i ∈ S, ω ∈ (e i).condition ∧ ω ∉ (e i).event := by
    rintro ⟨i, hi, _, hE⟩
    exact hE (hall i hi).1
  have hno_void : ¬ (conjunctionVoidSubset e S ω).Nonempty := by
    rintro ⟨i, hi⟩
    have hi' := mem_conjunctionVoidSubset_iff.mp hi
    exact hi'.2 (hall i hi'.1).2
  simp [hno_false, hno_void]

/-- If some `i ∈ S` is false at `ω`, then `conjunctionIndicator e x S ω = 0`. -/
theorem conjunctionIndicator_of_exists_false {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {x : Finset ι → ℝ} {S : Finset ι} {ω : Ω}
    (hfalse : ∃ i ∈ S, ω ∈ (e i).condition ∧ ω ∉ (e i).event) :
    conjunctionIndicator e x S ω = 0 := by
  classical
  rw [conjunctionIndicator_eq_ite_void]
  simp [hfalse]

/-- If no member of `S` is false at `ω` and the void subset `{i ∈ S | ω ∉ (e i).condition}`
matches `T` with `T.Nonempty`, then `conjunctionIndicator e x S ω = x T`. -/
theorem conjunctionIndicator_of_void {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {x : Finset ι → ℝ} {S T : Finset ι} {ω : Ω}
    (hno_false : ¬ ∃ i ∈ S, ω ∈ (e i).condition ∧ ω ∉ (e i).event)
    (hTne : T.Nonempty) (hT : ∀ i, i ∈ T ↔ i ∈ S ∧ ω ∉ (e i).condition) :
    conjunctionIndicator e x S ω = x T := by
  classical
  have heq : conjunctionVoidSubset e S ω = T := by
    ext i
    rw [mem_conjunctionVoidSubset_iff, hT]
  rw [conjunctionIndicator_eq_ite_void, heq]
  have hfalse : ¬ ∃ i ∈ S, ω ∈ (e i).condition ∧ ω ∉ (e i).event := hno_false
  have hne : T ≠ ∅ := hTne.ne_empty
  simp [hfalse, hne]

/-- Outside `conjunctionActive e S`, `conjunctionIndicator e x S ω` equals `x S` whenever `S` is
nonempty. -/
theorem conjunctionIndicator_of_notMem_active {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {x : Finset ι → ℝ} {S : Finset ι} (hS : S.Nonempty) {ω : Ω}
    (hnot : ω ∉ conjunctionActive e S) :
    conjunctionIndicator e x S ω = x S := by
  have hcond : ∀ i ∈ S, ω ∉ (e i).condition := fun i hi hH ↦
    hnot (mem_conjunctionActive_iff.mpr ⟨i, hi, hH⟩)
  have hno_false : ¬ ∃ i ∈ S, ω ∈ (e i).condition ∧ ω ∉ (e i).event := by
    rintro ⟨i, hi, hH, _⟩
    exact hcond i hi hH
  exact conjunctionIndicator_of_void hno_false hS fun i ↦
    ⟨fun hi ↦ ⟨hi, hcond i hi⟩, fun h ↦ h.1⟩

/-- Singleton conjunction agrees everywhere with `ConditionalEvent.indicator`. -/
@[simp]
theorem conjunctionIndicator_singleton {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (x : Finset ι → ℝ) (i : ι) (ω : Ω) :
    conjunctionIndicator e x {i} ω = (e i).indicator (x {i}) ω := by
  classical
  by_cases hH : ω ∈ (e i).condition
  · by_cases hE : ω ∈ (e i).event
    · rw [conjunctionIndicator_of_all_true (fun j hj ↦ by
          rw [Finset.mem_singleton.mp hj]; exact ⟨hE, hH⟩),
        (e i).indicator_of_mem_inter hE hH]
    · rw [conjunctionIndicator_of_exists_false ⟨i, Finset.mem_singleton_self i, hH, hE⟩,
        (e i).indicator_of_notMem_event hE hH]
  · have hnot : ω ∉ conjunctionActive e {i} := by
      simp only [mem_conjunctionActive_iff, Finset.mem_singleton, exists_eq_left]
      exact hH
    rw [conjunctionIndicator_of_notMem_active (Finset.singleton_nonempty i) hnot,
      (e i).indicator_of_notMem_condition hH]

/-- Explicit binary conjunction indicator `(e₁ ∧ e₂)` with single-event assessments `x₁, x₂` and
joint conjunction assessment `x₁₂`. -/
@[expose] noncomputable def conjunctionPairIndicator {Ω : Type*} (e₁ e₂ : ConditionalEvent Ω)
    (x₁ x₂ x₁₂ : ℝ) (ω : Ω) : ℝ := by
  classical
  exact if ω ∈ e₁.condition ∧ ω ∉ e₁.event ∨ ω ∈ e₂.condition ∧ ω ∉ e₂.event then 0
    else if ω ∈ e₁.condition ∧ ω ∈ e₂.condition then 1
    else if ω ∉ e₁.condition ∧ ω ∈ e₂.condition then x₁
    else if ω ∈ e₁.condition ∧ ω ∉ e₂.condition then x₂
    else x₁₂

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.conjunctionPairIndicator`. -/
theorem conjunctionPairIndicator_def {Ω : Type*} (e₁ e₂ : ConditionalEvent Ω)
    (x₁ x₂ x₁₂ : ℝ) (ω : Ω) :
    conjunctionPairIndicator e₁ e₂ x₁ x₂ x₁₂ ω =
      (by
        classical
        exact if ω ∈ e₁.condition ∧ ω ∉ e₁.event ∨ ω ∈ e₂.condition ∧ ω ∉ e₂.event then 0
          else if ω ∈ e₁.condition ∧ ω ∈ e₂.condition then 1
          else if ω ∉ e₁.condition ∧ ω ∈ e₂.condition then x₁
          else if ω ∈ e₁.condition ∧ ω ∉ e₂.condition then x₂
          else x₁₂) :=
  rfl

/-- Agreement between `conjunctionIndicator` on a pair `{a, b}` and
`conjunctionPairIndicator`. -/
theorem conjunctionIndicator_pair {Ω ι : Type*} [DecidableEq ι] (e : ι → ConditionalEvent Ω)
    (x : Finset ι → ℝ) {a b : ι} (ω : Ω) :
    conjunctionIndicator e x {a, b} ω =
      conjunctionPairIndicator (e a) (e b) (x {a}) (x {b}) (x {a, b}) ω := by
  classical
  by_cases hfalse :
      ω ∈ (e a).condition ∧ ω ∉ (e a).event ∨ ω ∈ (e b).condition ∧ ω ∉ (e b).event
  · have hf : ∃ i ∈ ({a, b} : Finset ι), ω ∈ (e i).condition ∧ ω ∉ (e i).event := by
      rcases hfalse with ⟨haH, haE⟩ | ⟨hbH, hbE⟩
      · exact ⟨a, Finset.mem_insert_self a {b}, haH, haE⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b), hbH, hbE⟩
    rw [conjunctionIndicator_of_exists_false hf, conjunctionPairIndicator_def]
    simp [hfalse]
  · have hnf : ¬ ∃ i ∈ ({a, b} : Finset ι), ω ∈ (e i).condition ∧ ω ∉ (e i).event := by
      rintro ⟨i, hi, hiH, hiE⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hfalse (Or.inl ⟨hiH, hiE⟩)
      · rw [Finset.mem_singleton.mp hi'] at hiH hiE
        exact hfalse (Or.inr ⟨hiH, hiE⟩)
    obtain ⟨hfa, hfb⟩ := not_or.mp hfalse
    by_cases ha : ω ∈ (e a).condition <;> by_cases hb : ω ∈ (e b).condition
    · have haE : ω ∈ (e a).event := by
        by_contra hn; exact hfa ⟨ha, hn⟩
      have hbE : ω ∈ (e b).event := by
        by_contra hn; exact hfb ⟨hb, hn⟩
      have hall : ∀ i ∈ ({a, b} : Finset ι), ω ∈ (e i).event ∩ (e i).condition := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact ⟨haE, ha⟩
        · rw [Finset.mem_singleton.mp hi']; exact ⟨hbE, hb⟩
      rw [conjunctionIndicator_of_all_true hall, conjunctionPairIndicator_def]
      simp [ha, hb, haE, hbE]
    · have haE : ω ∈ (e a).event := by
        by_contra hn; exact hfa ⟨ha, hn⟩
      have hvoid : ∀ i, i ∈ ({b} : Finset ι) ↔
          i ∈ ({a, b} : Finset ι) ∧ ω ∉ (e i).condition := by
        intro i
        simp only [Finset.mem_singleton, Finset.mem_insert]
        constructor
        · intro rfl; exact ⟨Or.inr rfl, hb⟩
        · rintro ⟨rfl | rfl, hi⟩
          · exact absurd ha hi
          · rfl
      rw [conjunctionIndicator_of_void hnf (Finset.singleton_nonempty b) hvoid,
        conjunctionPairIndicator_def]
      simp [ha, hb, haE]
    · have hbE : ω ∈ (e b).event := by
        by_contra hn; exact hfb ⟨hb, hn⟩
      have hvoid : ∀ i, i ∈ ({a} : Finset ι) ↔
          i ∈ ({a, b} : Finset ι) ∧ ω ∉ (e i).condition := by
        intro i
        simp only [Finset.mem_singleton, Finset.mem_insert]
        constructor
        · intro rfl; exact ⟨Or.inl rfl, ha⟩
        · rintro ⟨rfl | rfl, hi⟩
          · rfl
          · exact absurd hb hi
      rw [conjunctionIndicator_of_void hnf (Finset.singleton_nonempty a) hvoid,
        conjunctionPairIndicator_def]
      simp [ha, hb, hbE]
    · have hnot : ω ∉ conjunctionActive e ({a, b} : Finset ι) := by
        simp only [mem_conjunctionActive_iff, Finset.mem_insert, Finset.mem_singleton]
        rintro ⟨i, rfl | rfl, hi⟩ <;> contradiction
      rw [conjunctionIndicator_of_notMem_active (Finset.insert_nonempty a {b}) hnot,
        conjunctionPairIndicator_def]
      simp [ha, hb]

/-- `conjunctionIndicator e x S` takes values in `{0, 1} ∪ x '' S.powerset`, hence has finite
range. -/
theorem finite_range_conjunctionIndicator {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (x : Finset ι → ℝ) (S : Finset ι) :
    (Set.range (conjunctionIndicator e x S)).Finite := by
  classical
  refine (((S.powerset.finite_toSet.image x).insert 0).insert 1).subset ?_
  rintro _ ⟨ω, rfl⟩
  rw [conjunctionIndicator_eq_ite_void]
  split_ifs with hfalse hvoid
  · simp
  · right; right
    refine Set.mem_image_of_mem x ?_
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (conjunctionVoidSubset_subset e S ω))
  · left; rfl

/-- Congruence in the prevision map `x`: if `x` and `x'` agree on all nonempty subsets `T ⊆ S`,
then `conjunctionIndicator e x S = conjunctionIndicator e x' S`. -/
theorem conjunctionIndicator_congr {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    {x x' : Finset ι → ℝ} {S : Finset ι}
    (hagree : ∀ T, T.Nonempty → T ⊆ S → x T = x' T) (ω : Ω) :
    conjunctionIndicator e x S ω = conjunctionIndicator e x' S ω := by
  classical
  by_cases hfalse : ∃ i ∈ S, ω ∈ (e i).condition ∧ ω ∉ (e i).event
  · rw [conjunctionIndicator_of_exists_false hfalse, conjunctionIndicator_of_exists_false hfalse]
  · by_cases hvoid : (conjunctionVoidSubset e S ω).Nonempty
    · rw [conjunctionIndicator_of_void hfalse hvoid (fun _ ↦ mem_conjunctionVoidSubset_iff),
        conjunctionIndicator_of_void hfalse hvoid (fun _ ↦ mem_conjunctionVoidSubset_iff)]
      exact hagree _ hvoid (conjunctionVoidSubset_subset e S ω)
    · have hall := all_true_of_not_false_of_not_void hfalse hvoid
      rw [conjunctionIndicator_of_all_true hall, conjunctionIndicator_of_all_true hall]

/-- If `x` and `x'` agree on all nonempty strict subsets `T ⊂ S`, then `conjunctionIndicator e x S`
and `conjunctionIndicator e x' S` agree on `conjunctionActive e S`. -/
theorem conjunctionIndicator_eqOn_active_of_eq_ssubset {Ω ι : Type*}
    (e : ι → ConditionalEvent Ω) {x x' : Finset ι → ℝ} {S : Finset ι}
    (hagree : ∀ T, T.Nonempty → T ⊂ S → x T = x' T) {ω : Ω}
    (hω : ω ∈ conjunctionActive e S) :
    conjunctionIndicator e x S ω = conjunctionIndicator e x' S ω := by
  classical
  by_cases hfalse : ∃ i ∈ S, ω ∈ (e i).condition ∧ ω ∉ (e i).event
  · rw [conjunctionIndicator_of_exists_false hfalse, conjunctionIndicator_of_exists_false hfalse]
  · by_cases hvoid : (conjunctionVoidSubset e S ω).Nonempty
    · rw [conjunctionIndicator_of_void hfalse hvoid (fun _ ↦ mem_conjunctionVoidSubset_iff),
        conjunctionIndicator_of_void hfalse hvoid (fun _ ↦ mem_conjunctionVoidSubset_iff)]
      exact hagree _ hvoid (conjunctionVoidSubset_ssubset hω)
    · have hall := all_true_of_not_false_of_not_void hfalse hvoid
      rw [conjunctionIndicator_of_all_true hall, conjunctionIndicator_of_all_true hall]

/-- Packages the conjunction of a nonempty finite family `S` of conditional events with prevision
`x S` as an `AssessedQuantity Ω`. -/
@[expose] noncomputable def conjunctionAssessed {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (x : Finset ι → ℝ) (S : Finset ι) (hS : S.Nonempty) : AssessedQuantity Ω where
  quantity := conjunctionIndicator e x S
  active := conjunctionActive e S
  prevision := x S
  active_nonempty := conjunctionActive_nonempty e hS
  called_off := fun _ hω ↦ conjunctionIndicator_of_notMem_active hS hω
  finite_range := finite_range_conjunctionIndicator e x S

/-- Payoff function of `PaperLib.ProbabilityTheory.conjunctionAssessed`. -/
@[simp, grind =]
theorem conjunctionAssessed_quantity {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (x : Finset ι → ℝ) (S : Finset ι) (hS : S.Nonempty) :
    (conjunctionAssessed e x S hS).quantity = conjunctionIndicator e x S :=
  rfl

/-- Active conditioning set of `PaperLib.ProbabilityTheory.conjunctionAssessed`. -/
@[simp, grind =]
theorem conjunctionAssessed_active {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (x : Finset ι → ℝ) (S : Finset ι) (hS : S.Nonempty) :
    (conjunctionAssessed e x S hS).active = conjunctionActive e S :=
  rfl

/-- Assessed prevision of `PaperLib.ProbabilityTheory.conjunctionAssessed`. -/
@[simp, grind =]
theorem conjunctionAssessed_prevision {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (x : Finset ι → ℝ) (S : Finset ι) (hS : S.Nonempty) :
    (conjunctionAssessed e x S hS).prevision = x S :=
  rfl

/-- Singleton `conjunctionAssessed` equals `AssessedQuantity.ofConditionalEvent`. -/
@[simp]
theorem conjunctionAssessed_singleton {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (x : Finset ι → ℝ) (i : ι) :
    conjunctionAssessed e x {i} (Finset.singleton_nonempty i) =
      AssessedQuantity.ofConditionalEvent (e i) (x {i}) := by
  ext ω
  · exact conjunctionIndicator_singleton e x i ω
  · simp [conjunctionActive_def]
  · rfl

/-- Coherence of a prevision tuple `x : Finset ι → ℝ` over all nonempty subsets `S ⊆ F` of a
finite family `e` of conditional events. -/
@[expose] def IsCoherentConjunctionBook {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (F : Finset ι) (x : Finset ι → ℝ) : Prop :=
  IsCoherent (fun S : {S : Finset ι // S.Nonempty ∧ S ⊆ F} ↦
    conjunctionAssessed e x S.1 S.2.1)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsCoherentConjunctionBook`. -/
theorem isCoherentConjunctionBook_def {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (F : Finset ι) (x : Finset ι → ℝ) :
    IsCoherentConjunctionBook e F x =
      IsCoherent (fun S : {S : Finset ι // S.Nonempty ∧ S ⊆ F} ↦
        conjunctionAssessed e x S.1 S.2.1) :=
  rfl

/-- Restricting a coherent conjunction book to a subfamily `F₁ ⊆ F₂` preserves coherence. -/
theorem IsCoherentConjunctionBook.subset {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {F₁ F₂ : Finset ι} {x : Finset ι → ℝ} (hx : IsCoherentConjunctionBook e F₂ x)
    (hsub : F₁ ⊆ F₂) :
    IsCoherentConjunctionBook e F₁ x := by
  let g : {S : Finset ι // S.Nonempty ∧ S ⊆ F₁} → {S : Finset ι // S.Nonempty ∧ S ⊆ F₂} :=
    fun S ↦ ⟨S.1, S.2.1, S.2.2.trans hsub⟩
  exact hx.comp g

/-- Evaluating a coherent conjunction book on singleton events yields a coherent conditional-event
assessment on `{e i | i ∈ F}`. -/
theorem IsCoherentConjunctionBook.coherent_singletons {Ω ι : Type*}
    {e : ι → ConditionalEvent Ω} {F : Finset ι} {x : Finset ι → ℝ}
    (hx : IsCoherentConjunctionBook e F x) :
    IsCoherent (fun i : {i : ι // i ∈ F} ↦
      AssessedQuantity.ofConditionalEvent (e i.1) (x {i.1})) := by
  let g : {i : ι // i ∈ F} → {S : Finset ι // S.Nonempty ∧ S ⊆ F} := fun i ↦
    ⟨{i.1}, Finset.singleton_nonempty i.1, Finset.singleton_subset_iff.mpr i.2⟩
  have hcomp : IsCoherent (fun i : {i : ι // i ∈ F} ↦
      conjunctionAssessed e x (g i).1 (g i).2.1) := hx.comp g
  have hfun : (fun i : {i : ι // i ∈ F} ↦
      conjunctionAssessed e x (g i).1 (g i).2.1) =
        fun i : {i : ι // i ∈ F} ↦ AssessedQuantity.ofConditionalEvent (e i.1) (x {i.1}) := by
    funext i
    exact conjunctionAssessed_singleton e x i.1
  rwa [hfun] at hcomp

end ConjunctionDefs

/-! ### 2. Bottom-up constructive existence and coherent extension -/

section Extension

private noncomputable def conjBookAtCard {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (F : Finset ι) (k : ℕ) (x : Finset ι → ℝ) :
    {S : Finset ι // S.Nonempty ∧ S ⊆ F ∧ S.card ≤ k} → AssessedQuantity Ω :=
  fun S ↦ conjunctionAssessed e x S.1 S.2.1

private lemma conjBookAtCard_step {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (F : Finset ι) (k : ℕ) (xk : Finset ι → ℝ)
    (hxk : IsCoherent (conjBookAtCard e F k xk)) :
    ∃ x' : Finset ι → ℝ,
      (∀ S, S.Nonempty → S ⊆ F → S.card ≤ k → x' S = xk S) ∧
      IsCoherent (conjBookAtCard e F (k + 1) x') := by
  classical
  let κ := {S : Finset ι // S ⊆ F ∧ S.card = k + 1}
  have : Finite κ := by
    refine Finite.of_injective (f := fun S : κ ↦ (⟨S.1, Finset.mem_powerset.mpr S.2.1⟩ :
      {S : Finset ι // S ∈ F.powerset})) fun a b hab ↦ ?_
    exact Subtype.ext (congrArg (fun p ↦ p.1) hab)
  let X : κ → Ω → ℝ := fun S ↦ conjunctionIndicator e xk S.1
  let H : κ → Set Ω := fun S ↦ conjunctionActive e S.1
  have hH : ∀ S : κ, (H S).Nonempty := fun S ↦
    conjunctionActive_nonempty e (Finset.card_pos.mp (by rw [S.2.2]; exact Nat.succ_pos k))
  have hX : ∀ S : κ, (Set.range (X S)).Finite := fun S ↦
    finite_range_conjunctionIndicator e xk S.1
  obtain ⟨μ, hμ⟩ := hxk.exists_coherent_extend_of_finite X H hH hX
  let x' : Finset ι → ℝ := fun S ↦
    if h : S ⊆ F ∧ S.card = k + 1 then μ ⟨S, h⟩ else xk S
  have hagree : ∀ S, S.Nonempty → S ⊆ F → S.card ≤ k → x' S = xk S := by
    intro S _ _ hle
    have hne : ¬ (S ⊆ F ∧ S.card = k + 1) := by
      rintro ⟨_, hcard⟩
      omega
    simp [x', hne]
  refine ⟨x', hagree, ?_⟩
  let f : {S : Finset ι // S.Nonempty ∧ S ⊆ F ∧ S.card ≤ k + 1} →
      {S : Finset ι // S.Nonempty ∧ S ⊆ F ∧ S.card ≤ k} ⊕ κ :=
    fun S ↦
      if h : S.1.card = k + 1 then Sum.inr ⟨S.1, S.2.2.1, h⟩
      else Sum.inl ⟨S.1, S.2.1, S.2.2.1, Nat.lt_succ_iff.mp (lt_of_le_of_ne S.2.2.2 h)⟩
  have hcomp := hμ.comp f
  have heq :
      (Sum.elim (conjBookAtCard e F k xk)
        (fun S : κ ↦ AssessedQuantity.ofConditional (X S) (H S) (hH S) (hX S) (μ S)) ∘ f) =
        conjBookAtCard e F (k + 1) x' := by
    funext S
    dsimp only [Function.comp_apply, f]
    split_ifs with hcard
    · simp only [Sum.elim_inr]
      ext ω
      · simp only [AssessedQuantity.ofConditional_quantity, conjBookAtCard,
          conjunctionAssessed_quantity, H, X]
        by_cases hω : ω ∈ conjunctionActive e S.1
        · simp only [hω, ↓reduceIte]
          symm
          refine conjunctionIndicator_eqOn_active_of_eq_ssubset e ?_ hω
          intro T hTne hssub
          have hTlt : T.card < k + 1 := by
            have := Finset.card_lt_card hssub
            omega
          exact hagree T hTne (hssub.subset.trans S.2.2.1) (Nat.lt_succ_iff.mp hTlt)
        · simp only [hω, ↓reduceIte]
          rw [conjunctionIndicator_of_notMem_active S.2.1 hω]
          have hS : S.1 ⊆ F ∧ S.1.card = k + 1 := ⟨S.2.2.1, hcard⟩
          simp [x', hS]
      · rfl
      · have hS : S.1 ⊆ F ∧ S.1.card = k + 1 := ⟨S.2.2.1, hcard⟩
        simp [conjBookAtCard, x', hS]
    · simp only [Sum.elim_inl, conjBookAtCard]
      ext ω
      · simp only [conjunctionAssessed_quantity]
        refine conjunctionIndicator_congr e (fun T hTne hTsub ↦ ?_) ω
        exact (hagree T hTne (hTsub.trans S.2.2.1)
          ((Finset.card_le_card hTsub).trans
            (Nat.lt_succ_iff.mp (lt_of_le_of_ne S.2.2.2 hcard)))).symm
      · rfl
      · simp only [conjunctionAssessed_prevision]
        exact (hagree S.1 S.2.1 S.2.2.1
          (Nat.lt_succ_iff.mp (lt_of_le_of_ne S.2.2.2 hcard))).symm
  rwa [heq] at hcomp

/-- Bottom-up constructive existence: any coherent conditional-event probability assessment `x₀` on
`{e i | i ∈ F}` extends to a coherent conjunction book `x` on `F` agreeing with `x₀` on
singletons. -/
theorem IsCoherent.exists_conjunctionBook {Ω ι : Type*} (e : ι → ConditionalEvent Ω)
    (F : Finset ι) {x₀ : ι → ℝ}
    (hx₀ : IsCoherent (fun i : {i : ι // i ∈ F} ↦
      AssessedQuantity.ofConditionalEvent (e i.1) (x₀ i.1))) :
    ∃ x : Finset ι → ℝ,
      (∀ i ∈ F, x {i} = x₀ i) ∧ IsCoherentConjunctionBook e F x := by
  classical
  let x₁ : Finset ι → ℝ := fun S ↦
    if h : ∃ i, S = {i} then x₀ h.choose else 0
  have hx₁_sing : ∀ i : ι, x₁ {i} = x₀ i := by
    intro i
    have hex : ∃ j, ({i} : Finset ι) = {j} := ⟨i, rfl⟩
    have hval : x₁ {i} = x₀ hex.choose := by
      dsimp [x₁]
      simp only [hex, ↓reduceDIte]
    have heq : i = hex.choose := Finset.singleton_injective hex.choose_spec
    rw [hval, ← heq]
  have hx₁_coh : IsCoherent (conjBookAtCard e F 1 x₁) := by
    let f : {S : Finset ι // S.Nonempty ∧ S ⊆ F ∧ S.card ≤ 1} → {i : ι // i ∈ F} :=
      fun S ↦
        have h1 : S.1.card = 1 := le_antisymm S.2.2.2 (Finset.card_pos.mpr S.2.1)
        ⟨(Finset.card_eq_one.mp h1).choose, by
          have hsub := S.2.2.1
          rw [(Finset.card_eq_one.mp h1).choose_spec] at hsub
          exact hsub (Finset.mem_singleton_self _)⟩
    have hcomp := hx₀.comp f
    have heq :
        ((fun i : {i : ι // i ∈ F} ↦
          AssessedQuantity.ofConditionalEvent (e i.1) (x₀ i.1)) ∘ f) =
          conjBookAtCard e F 1 x₁ := by
      funext S
      dsimp only [Function.comp_apply, f, conjBookAtCard]
      have h1 : S.1.card = 1 := le_antisymm S.2.2.2 (Finset.card_pos.mpr S.2.1)
      let i := (Finset.card_eq_one.mp h1).choose
      have hi_eq : S.1 = {i} := (Finset.card_eq_one.mp h1).choose_spec
      ext ω
      · simp only [AssessedQuantity.ofConditionalEvent_quantity, conjunctionAssessed_quantity]
        rw [← hx₁_sing i]
        conv_rhs => rw [hi_eq]
        exact (conjunctionIndicator_singleton e x₁ i ω).symm
      · simp only [AssessedQuantity.ofConditionalEvent_active, conjunctionAssessed_active,
          conjunctionActive_def, mem_iUnion, exists_prop]
        change ω ∈ (e i).condition ↔ ∃ j ∈ S.1, ω ∈ (e j).condition
        rw [hi_eq]
        simp
      · simp only [AssessedQuantity.ofConditionalEvent_prevision, conjunctionAssessed_prevision]
        change x₀ i = x₁ S.1
        rw [hi_eq, hx₁_sing i]
    rwa [heq] at hcomp
  have hbuild : ∀ k : ℕ, 1 ≤ k →
      ∃ x : Finset ι → ℝ,
        (∀ i ∈ F, x {i} = x₀ i) ∧ IsCoherent (conjBookAtCard e F k x) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      exact ⟨x₁, fun i _ ↦ hx₁_sing i, hx₁_coh⟩
    | succ k hk ih =>
      rcases ih with ⟨xk, hxk_sing, hxk_coh⟩
      rcases conjBookAtCard_step e F k xk hxk_coh with ⟨x', hx'_agree, hx'_coh⟩
      refine ⟨x', fun i hi ↦ ?_, hx'_coh⟩
      rw [hx'_agree {i} (Finset.singleton_nonempty i) (Finset.singleton_subset_iff.mpr hi)
        (by simp [hk]), hxk_sing i hi]
  rcases hbuild (max 1 F.card) (le_max_left 1 F.card) with ⟨x, hx_sing, hx_coh⟩
  refine ⟨x, hx_sing, ?_⟩
  exact hx_coh.comp (fun S : {S : Finset ι // S.Nonempty ∧ S ⊆ F} ↦
    ⟨S.1, S.2.1, S.2.2, (Finset.card_le_card S.2.2).trans (le_max_right 1 F.card)⟩)

/-- Extension of a coherent conjunction book: given finite sets `F₁, F₂` and a coherent book
`x₁` on `F₁`, there exists a coherent conjunction book `x₂` on `F₂` agreeing with `x₁` on all
nonempty subsets `S ⊆ F₁`. -/
theorem IsCoherentConjunctionBook.exists_extend {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {F₁ F₂ : Finset ι} {x₁ : Finset ι → ℝ} (hx₁ : IsCoherentConjunctionBook e F₁ x₁) :
    ∃ x₂ : Finset ι → ℝ,
      (∀ S, S.Nonempty → S ⊆ F₁ → x₂ S = x₁ S) ∧ IsCoherentConjunctionBook e F₂ x₂ := by
  classical
  have hstep : ∀ k : ℕ,
      ∃ x : Finset ι → ℝ,
        (∀ S, S.Nonempty → S ⊆ F₁ → x S = x₁ S) ∧
        IsCoherent (fun S : {S : Finset ι // S.Nonempty ∧ S ⊆ F₂ ∧ (S ⊆ F₁ ∨ S.card ≤ k)} ↦
          conjunctionAssessed e x S.1 S.2.1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨x₁, fun _ _ _ ↦ rfl, ?_⟩
      let f : {S : Finset ι // S.Nonempty ∧ S ⊆ F₂ ∧ (S ⊆ F₁ ∨ S.card ≤ 0)} →
          {S : Finset ι // S.Nonempty ∧ S ⊆ F₁} :=
        fun S ↦
          ⟨S.1, S.2.1, S.2.2.2.resolve_right (fun hc ↦ by
            have := Finset.card_pos.mpr S.2.1
            omega)⟩
      exact hx₁.comp f
    | succ k ih =>
      rcases ih with ⟨xk, hxk_agree, hxk_coh⟩
      let κ := {S : Finset ι // S ⊆ F₂ ∧ ¬ S ⊆ F₁ ∧ S.card = k + 1}
      have : Finite κ := by
        refine Finite.of_injective (f := fun S : κ ↦ (⟨S.1, Finset.mem_powerset.mpr S.2.1⟩ :
          {S : Finset ι // S ∈ F₂.powerset})) fun a b hab ↦ ?_
        exact Subtype.ext (congrArg (fun p ↦ p.1) hab)
      let X : κ → Ω → ℝ := fun S ↦ conjunctionIndicator e xk S.1
      let H : κ → Set Ω := fun S ↦ conjunctionActive e S.1
      have hH : ∀ S : κ, (H S).Nonempty := fun S ↦
        conjunctionActive_nonempty e (Finset.card_pos.mp (by rw [S.2.2.2]; exact Nat.succ_pos k))
      have hX : ∀ S : κ, (Set.range (X S)).Finite := fun S ↦
        finite_range_conjunctionIndicator e xk S.1
      obtain ⟨μ, hμ⟩ := hxk_coh.exists_coherent_extend_of_finite X H hH hX
      let x' : Finset ι → ℝ := fun S ↦
        if h : S ⊆ F₂ ∧ ¬ S ⊆ F₁ ∧ S.card = k + 1 then μ ⟨S, h⟩ else xk S
      have hx'_agree_F₁ : ∀ S, S.Nonempty → S ⊆ F₁ → x' S = x₁ S := by
        intro S hSne hSF₁
        have hn : ¬ (S ⊆ F₂ ∧ ¬ S ⊆ F₁ ∧ S.card = k + 1) := fun h ↦ h.2.1 hSF₁
        simp [x', hn, hxk_agree S hSne hSF₁]
      have hx'_agree_prev : ∀ S, S.Nonempty → S ⊆ F₂ → (S ⊆ F₁ ∨ S.card ≤ k) →
          x' S = xk S := by
        intro S _ _ hdisj
        have hn : ¬ (S ⊆ F₂ ∧ ¬ S ⊆ F₁ ∧ S.card = k + 1) := by
          rintro ⟨_, hnF₁, hcard⟩
          rcases hdisj with hF₁ | hle
          · exact hnF₁ hF₁
          · omega
        simp [x', hn]
      refine ⟨x', hx'_agree_F₁, ?_⟩
      let f : {S : Finset ι // S.Nonempty ∧ S ⊆ F₂ ∧ (S ⊆ F₁ ∨ S.card ≤ k + 1)} →
          {S : Finset ι // S.Nonempty ∧ S ⊆ F₂ ∧ (S ⊆ F₁ ∨ S.card ≤ k)} ⊕ κ :=
        fun S ↦
          if h : ¬ S.1 ⊆ F₁ ∧ S.1.card = k + 1 then Sum.inr ⟨S.1, S.2.2.1, h⟩
          else
            have hprev : S.1 ⊆ F₁ ∨ S.1.card ≤ k :=
              S.2.2.2.elim Or.inl fun hle ↦
                (Classical.em (S.1 ⊆ F₁)).elim Or.inl fun hnF₁ ↦
                  Or.inr (Nat.lt_succ_iff.mp (lt_of_le_of_ne hle (fun hc ↦ h ⟨hnF₁, hc⟩)))
            Sum.inl ⟨S.1, S.2.1, S.2.2.1, hprev⟩
      have hcomp := hμ.comp f
      have heq :
          (Sum.elim
            (fun S : {S : Finset ι // S.Nonempty ∧ S ⊆ F₂ ∧ (S ⊆ F₁ ∨ S.card ≤ k)} ↦
              conjunctionAssessed e xk S.1 S.2.1)
            (fun S : κ ↦ AssessedQuantity.ofConditional (X S) (H S) (hH S) (hX S) (μ S)) ∘ f) =
            fun S : {S : Finset ι // S.Nonempty ∧ S ⊆ F₂ ∧ (S ⊆ F₁ ∨ S.card ≤ k + 1)} ↦
              conjunctionAssessed e x' S.1 S.2.1 := by
        funext S
        dsimp only [Function.comp_apply, f]
        split_ifs with hnew
        · simp only [Sum.elim_inr]
          ext ω
          · simp only [AssessedQuantity.ofConditional_quantity, conjunctionAssessed_quantity, H, X]
            by_cases hω : ω ∈ conjunctionActive e S.1
            · simp only [hω, ↓reduceIte]
              symm
              refine conjunctionIndicator_eqOn_active_of_eq_ssubset e ?_ hω
              intro T hTne hssub
              have hT_le : T.card ≤ k := by
                have := Finset.card_lt_card hssub
                omega
              exact hx'_agree_prev T hTne (hssub.subset.trans S.2.2.1) (Or.inr hT_le)
            · simp only [hω, ↓reduceIte]
              rw [conjunctionIndicator_of_notMem_active S.2.1 hω]
              have hS : S.1 ⊆ F₂ ∧ ¬ S.1 ⊆ F₁ ∧ S.1.card = k + 1 := ⟨S.2.2.1, hnew⟩
              simp [x', hS]
          · rfl
          · have hS : S.1 ⊆ F₂ ∧ ¬ S.1 ⊆ F₁ ∧ S.1.card = k + 1 := ⟨S.2.2.1, hnew⟩
            simp [x', hS]
        · simp only [Sum.elim_inl]
          have hprev : S.1 ⊆ F₁ ∨ S.1.card ≤ k :=
            S.2.2.2.elim Or.inl fun hle ↦
              (Classical.em (S.1 ⊆ F₁)).elim Or.inl fun hnF₁ ↦
                Or.inr (Nat.lt_succ_iff.mp (lt_of_le_of_ne hle (fun hc ↦ hnew ⟨hnF₁, hc⟩)))
          ext ω
          · simp only [conjunctionAssessed_quantity]
            refine conjunctionIndicator_congr e (fun T hTne hTsub ↦ ?_) ω
            have hTprev : T ⊆ F₁ ∨ T.card ≤ k := by
              rcases hprev with hF₁ | hle
              · exact Or.inl (hTsub.trans hF₁)
              · exact Or.inr ((Finset.card_le_card hTsub).trans hle)
            exact (hx'_agree_prev T hTne (hTsub.trans S.2.2.1) hTprev).symm
          · rfl
          · simp only [conjunctionAssessed_prevision]
            exact (hx'_agree_prev S.1 S.2.1 S.2.2.1 hprev).symm
      rwa [heq] at hcomp
  rcases hstep F₂.card with ⟨x₂, hx₂_agree, hx₂_coh⟩
  refine ⟨x₂, hx₂_agree, ?_⟩
  exact hx₂_coh.comp (fun S : {S : Finset ι // S.Nonempty ∧ S ⊆ F₂} ↦
    ⟨S.1, S.2.1, S.2.2, Or.inr (Finset.card_le_card S.2.2)⟩)

end Extension

/-! ### 3. Bounds, monotonicity, Fréchet–Hoeffding inequalities, and unit/zero laws -/

section FrechetHoeffdingAndLaws

private lemma conjBook_mem_Icc_card {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {F : Finset ι} {x : Finset ι → ℝ} (hx : IsCoherentConjunctionBook e F x) :
    ∀ k : ℕ, ∀ S : Finset ι, S.Nonempty → S ⊆ F → S.card ≤ k →
      x S ∈ Set.Icc 0 1 ∧ ∀ ω, conjunctionIndicator e x S ω ∈ Set.Icc 0 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hSne hSF hcard
    have hact : ∀ ω ∈ conjunctionActive e S, conjunctionIndicator e x S ω ∈ Set.Icc 0 1 := by
      intro ω hω
      classical
      by_cases hfalse : ∃ i ∈ S, ω ∈ (e i).condition ∧ ω ∉ (e i).event
      · rw [conjunctionIndicator_of_exists_false hfalse]
        exact ⟨le_rfl, zero_le_one⟩
      · by_cases hvoid : (conjunctionVoidSubset e S ω).Nonempty
        · rw [conjunctionIndicator_of_void hfalse hvoid (fun _ ↦ mem_conjunctionVoidSubset_iff)]
          have hssub : conjunctionVoidSubset e S ω ⊂ S := conjunctionVoidSubset_ssubset hω
          have hTlt : (conjunctionVoidSubset e S ω).card < k :=
            lt_of_lt_of_le (Finset.card_lt_card hssub) hcard
          exact (ih _ hTlt _ hvoid (hssub.subset.trans hSF) le_rfl).1
        · have hall := all_true_of_not_false_of_not_void hfalse hvoid
          rw [conjunctionIndicator_of_all_true hall]
          exact ⟨zero_le_one, le_rfl⟩
    let S_sub : {S : Finset ι // S.Nonempty ∧ S ⊆ F} := ⟨S, hSne, hSF⟩
    obtain ⟨⟨ω₁, hω₁, hle₁⟩, ⟨ω₂, hω₂, hle₂⟩⟩ := hx.exists_le_and_ge S_sub
    have h1 := hact ω₁ hω₁
    have h2 := hact ω₂ hω₂
    have hxS : x S ∈ Set.Icc 0 1 := ⟨h2.1.trans hle₂, hle₁.trans h1.2⟩
    refine ⟨hxS, fun ω ↦ ?_⟩
    by_cases hω : ω ∈ conjunctionActive e S
    · exact hact ω hω
    · rw [conjunctionIndicator_of_notMem_active hSne hω]
      exact hxS

/-- Under coherence, every conjunction prevision `x S` (`∅ ≠ S ⊆ F`) lies in `[0, 1]`. -/
theorem IsCoherentConjunctionBook.prevision_mem_Icc {Ω ι : Type*}
    {e : ι → ConditionalEvent Ω} {F : Finset ι} {x : Finset ι → ℝ}
    (hx : IsCoherentConjunctionBook e F x) {S : Finset ι} (hSne : S.Nonempty) (hSF : S ⊆ F) :
    x S ∈ Set.Icc 0 1 :=
  (conjBook_mem_Icc_card hx S.card S hSne hSF le_rfl).1

/-- Under coherence, `conjunctionIndicator e x S ω` lies in `[0, 1]` everywhere for nonempty
`S ⊆ F`. -/
theorem IsCoherentConjunctionBook.indicator_mem_Icc {Ω ι : Type*}
    {e : ι → ConditionalEvent Ω} {F : Finset ι} {x : Finset ι → ℝ}
    (hx : IsCoherentConjunctionBook e F x) {S : Finset ι} (hSne : S.Nonempty) (hSF : S ⊆ F)
    (ω : Ω) :
    conjunctionIndicator e x S ω ∈ Set.Icc 0 1 :=
  (conjBook_mem_Icc_card hx S.card S hSne hSF le_rfl).2 ω

private lemma conjBook_mono_card {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {F : Finset ι} {x : Finset ι → ℝ} (hx : IsCoherentConjunctionBook e F x) :
    ∀ k : ℕ, ∀ S₁ S₂ : Finset ι, S₁.Nonempty → S₁ ⊆ S₂ → S₂ ⊆ F → S₂.card ≤ k →
      x S₂ ≤ x S₁ ∧ ∀ ω, conjunctionIndicator e x S₂ ω ≤ conjunctionIndicator e x S₁ ω := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S₁ S₂ hS₁ne hS₁₂ hS₂F hcard
    have hS₂ne : S₂.Nonempty := hS₁ne.mono hS₁₂
    have hS₁F : S₁ ⊆ F := hS₁₂.trans hS₂F
    have hact : ∀ ω ∈ conjunctionActive e S₁ ∪ conjunctionActive e S₂,
        conjunctionIndicator e x S₂ ω ≤ conjunctionIndicator e x S₁ ω := by
      intro ω hω
      have hω₂ : ω ∈ conjunctionActive e S₂ := by
        rcases hω with hω₁ | hω₂
        · exact conjunctionActive_subset_of_subset hS₁₂ hω₁
        · exact hω₂
      classical
      by_cases hfalse₁ : ∃ i ∈ S₁, ω ∈ (e i).condition ∧ ω ∉ (e i).event
      · rcases hfalse₁ with ⟨i, hi, hiH, hiE⟩
        rw [conjunctionIndicator_of_exists_false ⟨i, hi, hiH, hiE⟩,
          conjunctionIndicator_of_exists_false ⟨i, hS₁₂ hi, hiH, hiE⟩]
      · by_cases hfalse₂ : ∃ i ∈ S₂, ω ∈ (e i).condition ∧ ω ∉ (e i).event
        · rw [conjunctionIndicator_of_exists_false hfalse₂]
          exact (hx.indicator_mem_Icc hS₁ne hS₁F ω).1
        · let T₂ := conjunctionVoidSubset e S₂ ω
          let T₁ := conjunctionVoidSubset e S₁ ω
          have hT₁₂ : T₁ ⊆ T₂ := by
            intro i hi
            obtain ⟨hiS₁, hiH⟩ := mem_conjunctionVoidSubset_iff.mp hi
            exact mem_conjunctionVoidSubset_iff.mpr ⟨hS₁₂ hiS₁, hiH⟩
          have hT₂_ssub : T₂ ⊂ S₂ := conjunctionVoidSubset_ssubset hω₂
          have hT₂_lt : T₂.card < k := lt_of_lt_of_le (Finset.card_lt_card hT₂_ssub) hcard
          by_cases hT₂_ne : T₂.Nonempty
          · rw [conjunctionIndicator_of_void hfalse₂ hT₂_ne
              (fun _ ↦ mem_conjunctionVoidSubset_iff)]
            by_cases hT₁_ne : T₁.Nonempty
            · rw [conjunctionIndicator_of_void hfalse₁ hT₁_ne
                (fun _ ↦ mem_conjunctionVoidSubset_iff)]
              exact (ih _ hT₂_lt T₁ T₂ hT₁_ne hT₁₂ (hT₂_ssub.subset.trans hS₂F) le_rfl).1
            · have hall₁ := all_true_of_not_false_of_not_void hfalse₁ hT₁_ne
              rw [conjunctionIndicator_of_all_true hall₁]
              exact (hx.prevision_mem_Icc hT₂_ne (hT₂_ssub.subset.trans hS₂F)).2
          · have hall₂ := all_true_of_not_false_of_not_void hfalse₂ hT₂_ne
            rw [conjunctionIndicator_of_all_true hall₂,
              conjunctionIndicator_of_all_true (fun i hi ↦ hall₂ i (hS₁₂ hi))]
    have hle : x S₂ ≤ x S₁ :=
      hx.prevision_le_prevision (i := ⟨S₂, hS₂ne, hS₂F⟩) (j := ⟨S₁, hS₁ne, hS₁F⟩) fun ω hω ↦ by
        rw [Set.union_comm] at hω
        exact hact ω hω
    refine ⟨hle, fun ω ↦ ?_⟩
    by_cases hω : ω ∈ conjunctionActive e S₁ ∪ conjunctionActive e S₂
    · exact hact ω hω
    · simp only [mem_union, not_or] at hω
      rw [conjunctionIndicator_of_notMem_active hS₂ne hω.2,
        conjunctionIndicator_of_notMem_active hS₁ne hω.1]
      exact hle

/-- **Monotonicity of conjunction**: under coherence on `F`, if `∅ ≠ S₁ ⊆ S₂ ⊆ F`, then
`x S₂ ≤ x S₁` and `conjunctionIndicator e x S₂ ω ≤ conjunctionIndicator e x S₁ ω` for all `ω`. -/
theorem IsCoherentConjunctionBook.prevision_le_of_subset {Ω ι : Type*}
    {e : ι → ConditionalEvent Ω} {F : Finset ι} {x : Finset ι → ℝ}
    (hx : IsCoherentConjunctionBook e F x) {S₁ S₂ : Finset ι}
    (hS₁ne : S₁.Nonempty) (hS₁₂ : S₁ ⊆ S₂) (hS₂F : S₂ ⊆ F) :
    x S₂ ≤ x S₁ ∧ ∀ ω, conjunctionIndicator e x S₂ ω ≤ conjunctionIndicator e x S₁ ω :=
  conjBook_mono_card hx S₂.card S₁ S₂ hS₁ne hS₁₂ hS₂F le_rfl

/-- Left union monotonicity of conjunction: under coherence on `F`, for any nonempty `F₁` and
any `F₂` with `F₁ ∪ F₂ ⊆ F`, the conjunction over `F₁ ∪ F₂` is bounded above by that over `F₁`
in prevision (`x (F₁ ∪ F₂) ≤ x F₁`) and pointwise for all `ω`. -/
theorem IsCoherentConjunctionBook.prevision_union_le_left {Ω ι : Type*} [DecidableEq ι]
    {e : ι → ConditionalEvent Ω} {F : Finset ι} {x : Finset ι → ℝ}
    (hx : IsCoherentConjunctionBook e F x) {F₁ F₂ : Finset ι}
    (hF₁ne : F₁.Nonempty) (hsub : F₁ ∪ F₂ ⊆ F) :
    x (F₁ ∪ F₂) ≤ x F₁ ∧
      ∀ ω, conjunctionIndicator e x (F₁ ∪ F₂) ω ≤ conjunctionIndicator e x F₁ ω :=
  hx.prevision_le_of_subset hF₁ne Finset.subset_union_left hsub

/-- Right union monotonicity of conjunction: under coherence on `F`, for any `F₁` and nonempty
`F₂` with `F₁ ∪ F₂ ⊆ F`, the conjunction over `F₁ ∪ F₂` is bounded above by that over `F₂`
in prevision (`x (F₁ ∪ F₂) ≤ x F₂`) and pointwise for all `ω`. -/
theorem IsCoherentConjunctionBook.prevision_union_le_right {Ω ι : Type*} [DecidableEq ι]
    {e : ι → ConditionalEvent Ω} {F : Finset ι} {x : Finset ι → ℝ}
    (hx : IsCoherentConjunctionBook e F x) {F₁ F₂ : Finset ι}
    (hF₂ne : F₂.Nonempty) (hsub : F₁ ∪ F₂ ⊆ F) :
    x (F₁ ∪ F₂) ≤ x F₂ ∧
      ∀ ω, conjunctionIndicator e x (F₁ ∪ F₂) ω ≤ conjunctionIndicator e x F₂ ω :=
  hx.prevision_le_of_subset hF₂ne Finset.subset_union_right hsub

private lemma conjBook_fh_lower_card {Ω ι : Type*} {e : ι → ConditionalEvent Ω}
    {F : Finset ι} {x : Finset ι → ℝ} (hx : IsCoherentConjunctionBook e F x) :
    ∀ k : ℕ, ∀ S : Finset ι, S.Nonempty → S ⊆ F → S.card ≤ k →
      (∑ i ∈ S, x {i}) - (S.card : ℝ) + 1 ≤ x S := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hSne hSF hcard
    have hS_pt : ∀ ω ∈ conjunctionActive e S,
        (∑ i ∈ S, (e i).indicator (x {i}) ω) - (S.card : ℝ) + 1 ≤
          conjunctionIndicator e x S ω := by
      intro ω hω
      let V := conjunctionVoidSubset e S ω
      let A := S.filter fun i ↦ ω ∈ (e i).condition
      let B := A.filter fun i ↦ ω ∉ (e i).event
      let T := A.filter fun i ↦ ω ∈ (e i).event
      have hAV : Disjoint A V := by
        rw [Finset.disjoint_left]
        intro i hiA hiV
        exact (mem_conjunctionVoidSubset_iff.mp hiV).2 (Finset.mem_filter.mp hiA).2
      have hAV_eq : A ∪ V = S := by
        ext i
        rw [Finset.mem_union, Finset.mem_filter, mem_conjunctionVoidSubset_iff]
        constructor
        · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
        · intro hi
          by_cases hH : ω ∈ (e i).condition
          · exact Or.inl ⟨hi, hH⟩
          · exact Or.inr ⟨hi, hH⟩
      have hBT : Disjoint B T := by
        rw [Finset.disjoint_left]
        intro i hiB hiT
        exact (Finset.mem_filter.mp hiB).2 (Finset.mem_filter.mp hiT).2
      have hBT_eq : B ∪ T = A := by
        ext i
        simp only [B, T, A, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          by_cases hE : ω ∈ (e i).event
          · exact Or.inr ⟨h, hE⟩
          · exact Or.inl ⟨h, hE⟩
      have hsum_V : ∑ i ∈ V, (e i).indicator (x {i}) ω = ∑ i ∈ V, x {i} := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        exact (e i).indicator_of_notMem_condition (mem_conjunctionVoidSubset_iff.mp hi).2
      have hsum_B : ∑ i ∈ B, (e i).indicator (x {i}) ω = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hiB := Finset.mem_filter.mp hi
        exact (e i).indicator_of_notMem_event hiB.2 (Finset.mem_filter.mp hiB.1).2
      have hsum_T : ∑ i ∈ T, (e i).indicator (x {i}) ω = (T.card : ℝ) := by
        have heq : ∑ i ∈ T, (e i).indicator (x {i}) ω = ∑ _i ∈ T, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiT := Finset.mem_filter.mp hi
          exact (e i).indicator_of_mem_inter hiT.2 (Finset.mem_filter.mp hiT.1).2
        rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsum_split :
          ∑ i ∈ S, (e i).indicator (x {i}) ω = (∑ i ∈ V, x {i}) + (T.card : ℝ) := by
        rw [← hAV_eq, Finset.sum_union hAV, ← hBT_eq, Finset.sum_union hBT,
          hsum_B, hsum_T, hsum_V, zero_add, add_comm]
      have hcard_split : (S.card : ℝ) = (B.card : ℝ) + (T.card : ℝ) + (V.card : ℝ) := by
        have h1 : S.card = A.card + V.card := by
          rw [← hAV_eq, Finset.card_union_of_disjoint hAV]
        have h2 : A.card = B.card + T.card := by
          rw [← hBT_eq, Finset.card_union_of_disjoint hBT]
        rw [h1, h2]; push_cast; ring
      have hV_le : ∑ i ∈ V, x {i} ≤ (V.card : ℝ) := by
        have hterm : ∀ i ∈ V, x {i} ≤ (1 : ℝ) := fun i hi ↦
          (hx.prevision_mem_Icc (Finset.singleton_nonempty i)
            (Finset.singleton_subset_iff.mpr
              (hSF (mem_conjunctionVoidSubset_iff.mp hi).1))).2
        calc ∑ i ∈ V, x {i} ≤ ∑ _i ∈ V, (1 : ℝ) := Finset.sum_le_sum hterm
          _ = (V.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      by_cases hBne : B.Nonempty
      · have hB_ge : (1 : ℝ) ≤ (B.card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr hBne
        obtain ⟨i₀, hi₀⟩ := hBne
        have hi₀B := Finset.mem_filter.mp hi₀
        have hi₀A := Finset.mem_filter.mp hi₀B.1
        rw [conjunctionIndicator_of_exists_false ⟨i₀, hi₀A.1, hi₀A.2, hi₀B.2⟩, hsum_split,
          hcard_split]
        linarith
      · have hno_false : ¬ ∃ i ∈ S, ω ∈ (e i).condition ∧ ω ∉ (e i).event := by
          rintro ⟨i, hiS, hiH, hiE⟩
          exact hBne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hiS, hiH⟩, hiE⟩⟩
        rw [Finset.not_nonempty_iff_eq_empty] at hBne
        have hB0 : (B.card : ℝ) = 0 := by simp [hBne]
        by_cases hVne : V.Nonempty
        · have hV_ssub : V ⊂ S := conjunctionVoidSubset_ssubset hω
          have hV_lt : V.card < k := lt_of_lt_of_le (Finset.card_lt_card hV_ssub) hcard
          have hih := ih _ hV_lt V hVne (hV_ssub.subset.trans hSF) le_rfl
          rw [conjunctionIndicator_of_void hno_false hVne (fun _ ↦ mem_conjunctionVoidSubset_iff),
            hsum_split, hcard_split, hB0]
          linarith
        · have hall := all_true_of_not_false_of_not_void hno_false hVne
          have hV_eq : V = ∅ := Finset.not_nonempty_iff_eq_empty.mp hVne
          have hV0 : (V.card : ℝ) = 0 := by simp [hV_eq]
          have hVsum0 : ∑ i ∈ V, x {i} = 0 := by simp [hV_eq]
          rw [conjunctionIndicator_of_all_true hall, hsum_split, hcard_split, hB0, hV0, hVsum0]
          linarith
    by_contra hlt
    push Not at hlt
    let ι' := {T : Finset ι // T.Nonempty ∧ T ⊆ F}
    let J_sing : Finset ι' := S.attach.image fun i ↦
      ⟨{i.1}, Finset.singleton_nonempty i.1, Finset.singleton_subset_iff.mpr (hSF i.2)⟩
    let J : Finset ι' := insert ⟨S, hSne, hSF⟩ J_sing
    let s : ι' → ℝ := fun T ↦
      (if T.1 = S then (1 : ℝ) else 0) + (if ∃ i ∈ S, T.1 = {i} then -1 else 0)
    have hact_J : ⋃ T ∈ J, (conjunctionAssessed e x T.1 T.2.1).active = conjunctionActive e S := by
      ext ω
      simp only [J, J_sing, mem_iUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_attach,
        true_and, conjunctionAssessed_active, exists_prop]
      constructor
      · rintro ⟨T, hTmem, hω⟩
        rcases hTmem with hTS | ⟨⟨i, hiS⟩, hTi⟩
        · have hTeq : T.1 = S := congrArg Subtype.val hTS
          rwa [← hTeq]
        · have hTeq : T.1 = {i} := congrArg Subtype.val hTi.symm
          rw [hTeq] at hω
          exact conjunctionActive_subset_of_subset (Finset.singleton_subset_iff.mpr hiS) hω
      · intro hω
        exact ⟨⟨S, hSne, hSF⟩, Or.inl rfl, hω⟩
    refine hx J (Finset.insert_nonempty _ _) s fun ω hω ↦ ?_
    rw [hact_J] at hω
    have hsum_eq :
        ∑ T ∈ J, s T *
          ((conjunctionAssessed e x T.1 T.2.1).quantity ω -
            (conjunctionAssessed e x T.1 T.2.1).prevision) =
          (conjunctionIndicator e x S ω - x S) -
            ∑ i ∈ S, ((e i).indicator (x {i}) ω - x {i}) := by
      have hsplit :
          ∑ T ∈ J, s T *
              ((conjunctionAssessed e x T.1 T.2.1).quantity ω -
                (conjunctionAssessed e x T.1 T.2.1).prevision) =
            (∑ T ∈ J, (if T.1 = S then (1 : ℝ) else 0) *
              ((conjunctionAssessed e x T.1 T.2.1).quantity ω -
                (conjunctionAssessed e x T.1 T.2.1).prevision)) +
            (∑ T ∈ J, (if ∃ i ∈ S, T.1 = {i} then (-1 : ℝ) else 0) *
              ((conjunctionAssessed e x T.1 T.2.1).quantity ω -
                (conjunctionAssessed e x T.1 T.2.1).prevision)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        simp [s, add_mul]
      have h1 :
          ∑ T ∈ J, (if T.1 = S then (1 : ℝ) else 0) *
              ((conjunctionAssessed e x T.1 T.2.1).quantity ω -
                (conjunctionAssessed e x T.1 T.2.1).prevision) =
            conjunctionIndicator e x S ω - x S := by
        have hmemS : (⟨S, hSne, hSF⟩ : ι') ∈ J := Finset.mem_insert_self _ _
        rw [Finset.sum_eq_single_of_mem ⟨S, hSne, hSF⟩ hmemS]
        · simp
        · intro T _ hne
          have hTne : T.1 ≠ S := fun heq ↦ hne (Subtype.ext heq)
          simp [hTne]
      have h2 :
          ∑ T ∈ J, (if ∃ i ∈ S, T.1 = {i} then (-1 : ℝ) else 0) *
              ((conjunctionAssessed e x T.1 T.2.1).quantity ω -
                (conjunctionAssessed e x T.1 T.2.1).prevision) =
            - ∑ i ∈ S, ((e i).indicator (x {i}) ω - x {i}) := by
        have hJsing_sub : J_sing ⊆ J := fun T hT ↦ Finset.mem_insert_of_mem hT
        have hsub_eq :
            ∑ T ∈ J, (if ∃ i ∈ S, T.1 = {i} then (-1 : ℝ) else 0) *
                ((conjunctionAssessed e x T.1 T.2.1).quantity ω -
                  (conjunctionAssessed e x T.1 T.2.1).prevision) =
              ∑ T ∈ J_sing, (-1 : ℝ) *
                ((conjunctionAssessed e x T.1 T.2.1).quantity ω -
                  (conjunctionAssessed e x T.1 T.2.1).prevision) := by
          rw [← Finset.sum_subset hJsing_sub]
          · refine Finset.sum_congr rfl fun T hT ↦ ?_
            obtain ⟨⟨i, hi⟩, _, rfl⟩ := Finset.mem_image.mp hT
            have hex : ∃ j ∈ S, ({i} : Finset ι) = {j} := ⟨i, hi, rfl⟩
            change (if ∃ j ∈ S, ({i} : Finset ι) = {j} then (-1 : ℝ) else 0) * _ = (-1 : ℝ) * _
            simp only [hex, ↓reduceIte]
          · intro T _ hnot
            have hnex : ¬ ∃ i ∈ S, T.1 = {i} := by
              rintro ⟨i, hiS, hTi⟩
              refine hnot (Finset.mem_image.mpr ⟨⟨i, hiS⟩, Finset.mem_attach _ _, ?_⟩)
              exact Subtype.ext hTi.symm
            change (if ∃ i ∈ S, T.1 = {i} then (-1 : ℝ) else 0) * _ = 0
            simp only [hnex, ↓reduceIte, zero_mul]
        rw [hsub_eq]
        have hinj : ∀ a ∈ S.attach, ∀ b ∈ S.attach,
            (⟨{a.1}, Finset.singleton_nonempty a.1,
              Finset.singleton_subset_iff.mpr (hSF a.2)⟩ : ι') =
            ⟨{b.1}, Finset.singleton_nonempty b.1,
              Finset.singleton_subset_iff.mpr (hSF b.2)⟩ → a = b := by
          intro a _ b _ hab
          have := Finset.singleton_injective (Subtype.ext_iff.mp hab)
          exact Subtype.ext this
        rw [Finset.sum_image hinj]
        simp only [neg_one_mul, Finset.sum_neg_distrib, conjunctionAssessed_quantity,
          conjunctionAssessed_prevision, conjunctionIndicator_singleton]
        rw [← Finset.sum_attach (f := fun i ↦ (e i).indicator (x {i}) ω - x {i})]
      rw [hsplit, h1, h2]
      ring
    rw [hsum_eq]
    have hpt := hS_pt ω hω
    have hsum_split_ind :
        ∑ i ∈ S, ((e i).indicator (x {i}) ω - x {i}) =
          (∑ i ∈ S, (e i).indicator (x {i}) ω) - ∑ i ∈ S, x {i} :=
      Finset.sum_sub_distrib _ _
    rw [hsum_split_ind]
    linarith

/-- **Fréchet–Hoeffding bounds for conjunctions of conditional events**: under coherence on `F`,
for any nonempty `S ⊆ F`,
`max ((∑ i ∈ S, x {i}) - S.card + 1) 0 ≤ x S` and `x S ≤ x {i}` for all `i ∈ S`. -/
theorem IsCoherentConjunctionBook.frechet_hoeffding_bounds {Ω ι : Type*}
    {e : ι → ConditionalEvent Ω} {F : Finset ι} {x : Finset ι → ℝ}
    (hx : IsCoherentConjunctionBook e F x) {S : Finset ι} (hSne : S.Nonempty) (hSF : S ⊆ F) :
    max ((∑ i ∈ S, x {i}) - (S.card : ℝ) + 1) 0 ≤ x S ∧ ∀ i ∈ S, x S ≤ x {i} := by
  refine ⟨max_le (conjBook_fh_lower_card hx S.card S hSne hSF le_rfl)
    (hx.prevision_mem_Icc hSne hSF).1, fun i hi ↦ ?_⟩
  exact (hx.prevision_le_of_subset (Finset.singleton_nonempty i)
    (Finset.singleton_subset_iff.mpr hi) hSF).1

/-- Binary specialization of the Fréchet–Hoeffding bounds: for distinct `a, b ∈ F`,
`max (x {a} + x {b} - 1) 0 ≤ x {a, b} ≤ min (x {a}) (x {b})`. -/
theorem IsCoherentConjunctionBook.pair_frechet_hoeffding_bounds {Ω ι : Type*} [DecidableEq ι]
    {e : ι → ConditionalEvent Ω} {F : Finset ι} {x : Finset ι → ℝ}
    (hx : IsCoherentConjunctionBook e F x) {a b : ι} (ha : a ∈ F) (hb : b ∈ F) (hab : a ≠ b) :
    max (x {a} + x {b} - 1) 0 ≤ x {a, b} ∧ x {a, b} ≤ min (x {a}) (x {b}) := by
  have hS : ({a, b} : Finset ι) ⊆ F :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  have hfh := hx.frechet_hoeffding_bounds (Finset.insert_nonempty a {b}) hS
  have hcard : (({a, b} : Finset ι).card : ℝ) = 2 := by
    rw [Finset.card_pair hab]; norm_num
  have hsum : ∑ i ∈ ({a, b} : Finset ι), x {i} = x {a} + x {b} := Finset.sum_pair hab
  rw [hsum, hcard] at hfh
  refine ⟨?_, le_min (hfh.2 a (Finset.mem_insert_self _ _))
    (hfh.2 b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩
  have hbound : x {a} + x {b} - 1 = x {a} + x {b} - 2 + 1 := by ring
  rw [hbound]
  exact hfh.1

/-- Under coherence on `F`, a conjunction prevision `x S` (`∅ ≠ S ⊆ F`) equals `1` if and only if
every constituent singleton `x {i}` (`i ∈ S`) equals `1`. -/
theorem IsCoherentConjunctionBook.prevision_eq_one_iff {Ω ι : Type*}
    {e : ι → ConditionalEvent Ω} {F : Finset ι} {x : Finset ι → ℝ}
    (hx : IsCoherentConjunctionBook e F x) {S : Finset ι} (hSne : S.Nonempty) (hSF : S ⊆ F) :
    x S = 1 ↔ ∀ i ∈ S, x {i} = 1 := by
  constructor
  · intro h1 i hi
    have hupper := (hx.frechet_hoeffding_bounds hSne hSF).2 i hi
    have hmem := hx.prevision_mem_Icc (Finset.singleton_nonempty i)
      (Finset.singleton_subset_iff.mpr (hSF hi))
    exact le_antisymm hmem.2 (h1 ▸ hupper)
  · intro hall
    have hsum : ∑ i ∈ S, x {i} = (S.card : ℝ) := by
      calc ∑ i ∈ S, x {i} = ∑ _i ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun i hi ↦ hall i hi
        _ = (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hlow := (hx.frechet_hoeffding_bounds hSne hSF).1
    have hmem := hx.prevision_mem_Icc hSne hSF
    rw [hsum] at hlow
    have h1le : (1 : ℝ) ≤ x S := le_trans (le_max_of_le_left (by linarith)) hlow
    exact le_antisymm hmem.2 h1le

/-- Zero absorption under subset monotonicity: if `∅ ≠ S₁ ⊆ S₂ ⊆ F` and `x S₁ = 0`, then
`x S₂ = 0`. -/
theorem IsCoherentConjunctionBook.prevision_eq_zero_of_subset {Ω ι : Type*}
    {e : ι → ConditionalEvent Ω} {F : Finset ι} {x : Finset ι → ℝ}
    (hx : IsCoherentConjunctionBook e F x) {S₁ S₂ : Finset ι}
    (hS₁ne : S₁.Nonempty) (hS₁₂ : S₁ ⊆ S₂) (hS₂F : S₂ ⊆ F) (hz : x S₁ = 0) :
    x S₂ = 0 := by
  have hle := (hx.prevision_le_of_subset hS₁ne hS₁₂ hS₂F).1
  have hmem := hx.prevision_mem_Icc (hS₁ne.mono hS₁₂) hS₂F
  exact le_antisymm (hle.trans hz.le) hmem.1

/-- If a conjunction prevision `x S` is strictly positive, then `conjunctionIndicator e x S` does
not vanish identically (strictly positive on `conjunctionActive e S`). -/
theorem IsCoherentConjunctionBook.exists_ne_zero_of_prevision_pos {Ω ι : Type*}
    {e : ι → ConditionalEvent Ω} {F : Finset ι} {x : Finset ι → ℝ}
    (hx : IsCoherentConjunctionBook e F x) {S : Finset ι} (hSne : S.Nonempty) (hSF : S ⊆ F)
    (hpos : 0 < x S) :
    ∃ ω ∈ conjunctionActive e S, conjunctionIndicator e x S ω ≠ 0 := by
  obtain ⟨⟨ω₁, hω₁, hle₁⟩, _⟩ := hx.exists_le_and_ge (⟨S, hSne, hSF⟩)
  exact ⟨ω₁, hω₁, ne_of_gt (lt_of_lt_of_le hpos hle₁)⟩

/-- Characterization of when `conjunctionIndicator e x S` vanishes identically (`= fun _ ↦ 0`):
under coherence on `F` (`∅ ≠ S ⊆ F`), `conjunctionIndicator e x S = 0` everywhere if and only if
there are no outcomes where all members of `S` are simultaneously true and every nonempty strict
void-realizable subset `T ⊂ S` satisfies `x T = 0` (which automatically yields `x S = 0`). -/
theorem IsCoherentConjunctionBook.conjunction_eq_zero_iff {Ω ι : Type*} [DecidableEq ι]
    {e : ι → ConditionalEvent Ω} {F : Finset ι} {x : Finset ι → ℝ}
    (hx : IsCoherentConjunctionBook e F x) {S : Finset ι} (hSne : S.Nonempty) (hSF : S ⊆ F) :
    (∀ ω, conjunctionIndicator e x S ω = 0) ↔
      (¬ ∃ ω, ∀ i ∈ S, ω ∈ (e i).event ∩ (e i).condition) ∧
        (∀ T : Finset ι, T.Nonempty → T ⊂ S →
          (∃ ω, (∀ i ∈ T, ω ∉ (e i).condition) ∧
            (∀ i ∈ S \ T, ω ∈ (e i).event ∩ (e i).condition)) →
          x T = 0) := by
  classical
  constructor
  · intro hz
    refine ⟨?_, ?_⟩
    · rintro ⟨ω, hω⟩
      have h1 := conjunctionIndicator_of_all_true (x := x) hω
      linarith [hz ω]
    · rintro T hTne hTssub ⟨ω, hTvoid, hTtrue⟩
      have hno_false : ¬ ∃ i ∈ S, ω ∈ (e i).condition ∧ ω ∉ (e i).event := by
        rintro ⟨i, hiS, hiH, hiE⟩
        by_cases hiT : i ∈ T
        · exact hTvoid i hiT hiH
        · exact hiE (hTtrue i (Finset.mem_sdiff.mpr ⟨hiS, hiT⟩)).1
      have hT_iff : ∀ i, i ∈ T ↔ i ∈ S ∧ ω ∉ (e i).condition := by
        intro i
        constructor
        · intro hiT
          exact ⟨hTssub.subset hiT, hTvoid i hiT⟩
        · rintro ⟨hiS, hiH⟩
          by_contra hiT
          exact hiH (hTtrue i (Finset.mem_sdiff.mpr ⟨hiS, hiT⟩)).2
      have hval : conjunctionIndicator e x S ω = x T :=
        conjunctionIndicator_of_void hno_false hTne hT_iff
      linarith [hz ω]
  · rintro ⟨hno_all, hvoid_zero⟩
    have hact0 : ∀ ω ∈ conjunctionActive e S, conjunctionIndicator e x S ω = 0 := by
      intro ω hω
      by_cases hfalse : ∃ i ∈ S, ω ∈ (e i).condition ∧ ω ∉ (e i).event
      · exact conjunctionIndicator_of_exists_false hfalse
      · by_cases hvoid : (conjunctionVoidSubset e S ω).Nonempty
        · have hssub : conjunctionVoidSubset e S ω ⊂ S := conjunctionVoidSubset_ssubset hω
          rw [conjunctionIndicator_of_void hfalse hvoid (fun _ ↦ mem_conjunctionVoidSubset_iff)]
          refine hvoid_zero _ hvoid hssub
            ⟨ω, fun i hi ↦ (mem_conjunctionVoidSubset_iff.mp hi).2, ?_⟩
          intro i hi
          rw [Finset.mem_sdiff, mem_conjunctionVoidSubset_iff] at hi
          have hiH : ω ∈ (e i).condition := by
            by_contra hn
            exact hi.2 ⟨hi.1, hn⟩
          have hiE : ω ∈ (e i).event := by
            by_contra hn
            exact hfalse ⟨i, hi.1, hiH, hn⟩
          exact ⟨hiE, hiH⟩
        · exfalso
          exact hno_all ⟨ω, all_true_of_not_false_of_not_void hfalse hvoid⟩
    have hxS0 : x S = 0 := by
      have hconst := hx.prevision_eq_const (i := ⟨S, hSne, hSF⟩) (c := 0) hact0
      simpa using hconst
    intro ω
    by_cases hω : ω ∈ conjunctionActive e S
    · exact hact0 ω hω
    · rw [conjunctionIndicator_of_notMem_active hSne hω, hxS0]

/-- When all true conjunction realizations are empty and every singleton assessment vanishes
(`x {i} = 0`), the conjunction indicator vanishes identically (`= 0`). -/
theorem IsCoherentConjunctionBook.conjunction_eq_zero_of_singletons_zero {Ω ι : Type*}
    {e : ι → ConditionalEvent Ω} {F : Finset ι} {x : Finset ι → ℝ}
    (hx : IsCoherentConjunctionBook e F x) {S : Finset ι} (hSne : S.Nonempty) (hSF : S ⊆ F)
    (hno_all : ¬ ∃ ω, ∀ i ∈ S, ω ∈ (e i).event ∩ (e i).condition)
    (hsingle : ∀ i ∈ S, x {i} = 0) :
    ∀ ω, conjunctionIndicator e x S ω = 0 := by
  classical
  refine (hx.conjunction_eq_zero_iff hSne hSF).mpr ⟨hno_all, ?_⟩
  intro T hTne hTssub _
  obtain ⟨i, hiT⟩ := hTne
  exact hx.prevision_eq_zero_of_subset (Finset.singleton_nonempty i)
    (Finset.singleton_subset_iff.mpr hiT) (hTssub.subset.trans hSF)
    (hsingle i (hTssub.subset hiT))

end FrechetHoeffdingAndLaws

/-! ### 4. Concrete `Fin 4` witness with strictly fractional conjunction assessment -/

section Fin4Witness

/-- Two conditional events on `Fin 4`: `e₁ = {0, 1} ∣ {0, 1, 2}` and `e₂ = {0, 2} ∣ {0, 1, 3}`. -/
@[expose] def fin4PairEvents : Fin 2 → ConditionalEvent (Fin 4)
  | 0 => ⟨{0, 1}, {0, 1, 2}, ⟨0, by simp⟩⟩
  | 1 => ⟨{0, 2}, {0, 1, 3}, ⟨0, by simp⟩⟩

/-- Target event of `fin4PairEvents 0` is `{0, 1}`. -/
@[simp, grind =]
theorem fin4PairEvents_zero_event : (fin4PairEvents 0).event = {0, 1} := rfl

/-- Conditioning event of `fin4PairEvents 0` is `{0, 1, 2}`. -/
@[simp, grind =]
theorem fin4PairEvents_zero_condition : (fin4PairEvents 0).condition = {0, 1, 2} := rfl

/-- Target event of `fin4PairEvents 1` is `{0, 2}`. -/
@[simp, grind =]
theorem fin4PairEvents_one_event : (fin4PairEvents 1).event = {0, 2} := rfl

/-- Conditioning event of `fin4PairEvents 1` is `{0, 1, 3}`. -/
@[simp, grind =]
theorem fin4PairEvents_one_condition : (fin4PairEvents 1).condition = {0, 1, 3} := rfl

/-- Strictly fractional coherent conjunction prevision map on `Fin 2` for `fin4PairEvents`:
`x {0} = 1 / 2`, `x {1} = 1 / 2`, `x {0, 1} = 3 / 10`. -/
noncomputable def fin4PairPrevision : Finset (Fin 2) → ℝ := fun S ↦
  if S = {0} then 1 / 2 else if S = {1} then 1 / 2 else 3 / 10

private lemma fin4PairEvents_zero_eval :
    (fin4PairEvents 0).indicator (fin4PairPrevision {0}) 0 = 1 ∧
      (fin4PairEvents 0).indicator (fin4PairPrevision {0}) 1 = 1 ∧
      (fin4PairEvents 0).indicator (fin4PairPrevision {0}) 2 = 0 ∧
      (fin4PairEvents 0).indicator (fin4PairPrevision {0}) 3 = fin4PairPrevision {0} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ConditionalEvent.indicator_of_mem_inter
      (by simp [fin4PairEvents_zero_event]) (by simp [fin4PairEvents_zero_condition])
  · exact ConditionalEvent.indicator_of_mem_inter
      (by simp [fin4PairEvents_zero_event]) (by simp [fin4PairEvents_zero_condition])
  · exact ConditionalEvent.indicator_of_notMem_event
      (by simp [fin4PairEvents_zero_event]) (by simp [fin4PairEvents_zero_condition])
  · exact ConditionalEvent.indicator_of_notMem_condition
      (by simp [fin4PairEvents_zero_condition])

private lemma fin4PairEvents_one_eval :
    (fin4PairEvents 1).indicator (fin4PairPrevision {1}) 0 = 1 ∧
      (fin4PairEvents 1).indicator (fin4PairPrevision {1}) 1 = 0 ∧
      (fin4PairEvents 1).indicator (fin4PairPrevision {1}) 2 = fin4PairPrevision {1} ∧
      (fin4PairEvents 1).indicator (fin4PairPrevision {1}) 3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ConditionalEvent.indicator_of_mem_inter
      (by simp [fin4PairEvents_one_event]) (by simp [fin4PairEvents_one_condition])
  · exact ConditionalEvent.indicator_of_notMem_event
      (by simp [fin4PairEvents_one_event]) (by simp [fin4PairEvents_one_condition])
  · exact ConditionalEvent.indicator_of_notMem_condition
      (by simp [fin4PairEvents_one_condition])
  · exact ConditionalEvent.indicator_of_notMem_event
      (by simp [fin4PairEvents_one_event]) (by simp [fin4PairEvents_one_condition])

/-- Concrete witness that `IsCoherentConjunctionBook` is jointly satisfiable with strictly
fractional values (`x {0} = 1 / 2`, `x {1} = 1 / 2`, `x {0, 1} = 3 / 10`) satisfying strict
Fréchet–Hoeffding inequalities `0 < x {0, 1} < min (x {0}) (x {1})`. -/
theorem isCoherentConjunctionBook_fin4 :
    IsCoherentConjunctionBook fin4PairEvents (Finset.univ : Finset (Fin 2)) fin4PairPrevision := by
  let w : Fin 4 → ℝ := fun ω ↦
    if ω = 0 then 3 / 10 else if ω = 1 then 1 / 10 else if ω = 2 then 4 / 10 else 2 / 10
  refine IsCoherent.of_nonneg_weights Finset.univ w (fun ω ↦ ?_) (fun S ↦ ?_) (fun S ↦ ?_)
  · dsimp [w]
    split_ifs <;> norm_num
  · refine ⟨0, Finset.mem_univ 0, ?_, by simp [w]⟩
    obtain ⟨i, hi⟩ := S.2.1
    refine mem_conjunctionActive_iff.mpr ⟨i, hi, ?_⟩
    fin_cases i <;> simp
  · have hS : S.1 = {0} ∨ S.1 = {1} ∨ S.1 = {0, 1} := by
      rcases S with ⟨T, hTne, _⟩
      by_cases h0 : (0 : Fin 2) ∈ T <;> by_cases h1 : (1 : Fin 2) ∈ T
      · right; right; ext i; fin_cases i <;> simp [h0, h1]
      · left; ext i; fin_cases i <;> simp [h0, h1]
      · right; left; ext i; fin_cases i <;> simp [h0, h1]
      · exfalso
        obtain ⟨i, hi⟩ := hTne
        fin_cases i <;> contradiction
    have hx0 : fin4PairPrevision {0} = 1 / 2 := by simp [fin4PairPrevision]
    have hx1 : fin4PairPrevision {1} = 1 / 2 := by
      simp only [fin4PairPrevision]
      have hne : ({1} : Finset (Fin 2)) ≠ {0} := by decide
      simp [hne]
    have hx01 : fin4PairPrevision {0, 1} = 3 / 10 := by
      simp only [fin4PairPrevision]
      have hne0 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
      have hne1 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
      simp [hne0, hne1]
    rcases hS with hS0 | hS1 | hS01
    · obtain ⟨h0, h1, h2, h3⟩ := fin4PairEvents_zero_eval
      change ∑ ω : Fin 4, w ω *
        ((conjunctionAssessed fin4PairEvents fin4PairPrevision S.1 S.2.1).quantity ω -
          (conjunctionAssessed fin4PairEvents fin4PairPrevision S.1 S.2.1).prevision) = 0
      simp only [conjunctionAssessed_quantity, conjunctionAssessed_prevision, hS0,
        conjunctionIndicator_singleton]
      rw [Fin.sum_univ_four, h0, h1, h2, h3, hx0]
      simp only [w]
      norm_num
    · obtain ⟨h0, h1, h2, h3⟩ := fin4PairEvents_one_eval
      change ∑ ω : Fin 4, w ω *
        ((conjunctionAssessed fin4PairEvents fin4PairPrevision S.1 S.2.1).quantity ω -
          (conjunctionAssessed fin4PairEvents fin4PairPrevision S.1 S.2.1).prevision) = 0
      simp only [conjunctionAssessed_quantity, conjunctionAssessed_prevision, hS1,
        conjunctionIndicator_singleton]
      rw [Fin.sum_univ_four, h0, h1, h2, h3, hx1]
      simp only [w]
      norm_num
    · have h0 :
          (conjunctionAssessed fin4PairEvents fin4PairPrevision S.1 S.2.1).quantity 0 = 1 := by
        simp only [conjunctionAssessed_quantity, hS01]
        exact conjunctionIndicator_of_all_true fun i hi ↦ by
          fin_cases i <;> simp
      have h1 :
          (conjunctionAssessed fin4PairEvents fin4PairPrevision S.1 S.2.1).quantity 1 = 0 := by
        simp only [conjunctionAssessed_quantity, hS01]
        exact conjunctionIndicator_of_exists_false ⟨1, by simp, by simp, by simp⟩
      have h2 :
          (conjunctionAssessed fin4PairEvents fin4PairPrevision S.1 S.2.1).quantity 2 = 0 := by
        simp only [conjunctionAssessed_quantity, hS01]
        exact conjunctionIndicator_of_exists_false ⟨0, by simp, by simp, by simp⟩
      have h3 :
          (conjunctionAssessed fin4PairEvents fin4PairPrevision S.1 S.2.1).quantity 3 = 0 := by
        simp only [conjunctionAssessed_quantity, hS01]
        exact conjunctionIndicator_of_exists_false ⟨1, by simp, by simp, by simp⟩
      change ∑ ω : Fin 4, w ω *
        ((conjunctionAssessed fin4PairEvents fin4PairPrevision S.1 S.2.1).quantity ω -
          (conjunctionAssessed fin4PairEvents fin4PairPrevision S.1 S.2.1).prevision) = 0
      simp only [conjunctionAssessed_prevision, hS01, hx01] at *
      rw [Fin.sum_univ_four, h0, h1, h2, h3]
      simp only [w]
      norm_num

end Fin4Witness

end PaperLib.ProbabilityTheory
