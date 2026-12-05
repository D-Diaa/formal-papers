module

public import PaperLib.Probability.Combinatorics.CardGuessing.Multiset
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Probability.Distributions.Weibull.Basic

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Discrete
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Two-Color Complete-Feedback Card Guessing: Ballot Law and Asymptotic Regimes

Complete-feedback card guessing for a uniformly shuffled two-color multiset deck $(m_1, m_2)$ over
$\mathrm{Fin}\,2$ of size $N = m_1 + m_2$, establishing modal tie-breaking law invariance, the
Diaconis--Graham--Zagier ballot survival identity, the linear-exponential distribution
$\mathrm{LinExp}(\rho)$, and all five Kuba--Panholzer--Prodinger weak-convergence limit regimes,
all under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.ProbabilityTheory.twoColorMult`, `PaperLib.ProbabilityTheory.twoColorDeckPMF`,
  `PaperLib.ProbabilityTheory.twoColorModalStrategy`,
  `PaperLib.ProbabilityTheory.twoColorCorrectPMF`,
  `PaperLib.ProbabilityTheory.twoColorSurplusPMF`: two-color multiplicity profile, uniform deck
  distribution, canonical deterministic modal strategy, correct-guess law, and surplus law.
- `PaperLib.ProbabilityTheory.linExpPDFReal`, `PaperLib.ProbabilityTheory.linExpPDF`,
  `PaperLib.ProbabilityTheory.linExpMeasure`: real and `ℝ≥0∞`-valued densities and probability
  measure of the linear-exponential limit distribution $\mathrm{LinExp}(\rho)$.

## Main results

- `PaperLib.ProbabilityTheory.map_correctCount_eq_twoColorCorrectPMF`: law invariance across all
  modal tie-breaking strategies on a two-color deck.
- `PaperLib.ProbabilityTheory.twoColorCorrectPMF_measureReal_Ici`,
  `PaperLib.ProbabilityTheory.twoColorSurplusPMF_measureReal_Ici`,
  `PaperLib.ProbabilityTheory.twoColorSurplusPMF_apply_toReal`,
  `PaperLib.ProbabilityTheory.log_twoColorSurplusPMF_measureReal_Ici_bounds`:
  Diaconis--Graham--Zagier ballot survival identity, exact point masses, and non-asymptotic
  log-survival bounds.
- `PaperLib.ProbabilityTheory.cdf_linExpMeasure_eq`,
  `PaperLib.ProbabilityTheory.linExpMeasure_zero_eq_weibullMeasure`: closed-form cumulative
  distribution function of $\mathrm{LinExp}(\rho)$ and identification of $\mathrm{LinExp}(0)$
  with `TauCeti.Probability.weibullMeasure 2 1`.
- `PaperLib.ProbabilityTheory.tendsto_twoColorSurplus_dirac_nat`,
  `PaperLib.ProbabilityTheory.tendsto_twoColorSurplus_geometricMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_twoColorSurplus_expMeasure`,
  `PaperLib.ProbabilityTheory.twoColorSurplus_counterexample_not_expMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_twoColorSurplus_linExpMeasure`,
  `PaperLib.ProbabilityTheory.tendsto_twoColorSurplus_weibullMeasure`: Kuba--Panholzer--Prodinger
  weak-convergence limit regimes and sharpness counterexample for the exponential regime.

## References

- P. Diaconis and R. L. Graham, *The Analysis of Sequential Experiments with Feedback to Subjects*,
  Ann. Statist. **9** (1981), no. 1, 3–23, `doi:10.1214/aos/1176345329`.
- M. Kuba and A. Panholzer, *On card guessing with two types of cards*,
  J. Statist. Plann. Inference **232** (2024), 106160, `doi:10.1016/j.jspi.2024.106160`.
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999,
  `doi:10.1002/9780470316962`.
-/

public section

open scoped BigOperators ENNReal NNReal Nat Topology
open Filter MeasureTheory Set Asymptotics ProbabilityTheory

namespace PaperLib.ProbabilityTheory

section TwoColorGame

/-- The two-color card multiplicity profile `![m₁, m₂]` on `Fin 2`. -/
@[expose] def twoColorMult (m₁ m₂ : ℕ) : Fin 2 → ℕ := ![m₁, m₂]

lemma twoColorMult_def (m₁ m₂ : ℕ) : twoColorMult m₁ m₂ = ![m₁, m₂] := rfl

@[simp, grind =] lemma twoColorMult_zero (m₁ m₂ : ℕ) : twoColorMult m₁ m₂ 0 = m₁ := rfl

@[simp, grind =] lemma twoColorMult_one (m₁ m₂ : ℕ) : twoColorMult m₁ m₂ 1 = m₂ := rfl

@[grind =] lemma sum_twoColorMult (m₁ m₂ : ℕ) :
    ∑ i : Fin 2, twoColorMult m₁ m₂ i = m₁ + m₂ := by
  rw [Fin.sum_univ_two, twoColorMult_zero, twoColorMult_one]

private lemma choose_add_max_eq (m₁ m₂ : ℕ) :
    (m₁ + m₂).choose (max m₁ m₂) = (m₁ + m₂).choose m₁ := by
  rcases le_total m₂ m₁ with h | h; · rw [max_eq_left h]
  · rw [max_eq_right h, ← Nat.choose_symm_add]

private lemma card_multisetDeckWords_fin_two {N : ℕ} (s : Fin 2 → ℕ) (hN : s 0 + s 1 = N) :
    (multisetDeckWords (N := N) s).card = N.choose (s 0) := by
  have hsum : ∑ i : Fin 2, s i = N := (Fin.sum_univ_two s).trans hN
  rw [card_multisetDeckWords s hsum]
  refine Nat.eq_of_mul_eq_mul_left (mul_pos (Nat.factorial_pos (s 0)) (Nat.factorial_pos (s 1))) ?_
  have hspec := Nat.multinomial_spec Finset.univ s; rw [Fin.prod_univ_two, hsum] at hspec
  have hchoose := Nat.choose_mul_factorial_mul_factorial (Nat.le.intro hN)
  rw [show N - s 0 = s 1 by omega] at hchoose; linarith

/-- Valid two-color deck words with multiplicities `(m₁, m₂)` have size `(m₁ + m₂).choose m₁`. -/
@[simp, grind =] theorem card_multisetDeckWords_twoColorMult (m₁ m₂ : ℕ) :
    (multisetDeckWords (N := m₁ + m₂) (twoColorMult m₁ m₂)).card = (m₁ + m₂).choose m₁ :=
  card_multisetDeckWords_fin_two (twoColorMult m₁ m₂) rfl

/-- Uniform probability mass function over two-color deck words with multiplicities `(m₁, m₂)`. -/
@[expose] noncomputable def twoColorDeckPMF (m₁ m₂ : ℕ) : PMF (Fin (m₁ + m₂) → Fin 2) :=
  multisetDeckPMF (twoColorMult m₁ m₂) (sum_twoColorMult m₁ m₂)

lemma twoColorDeckPMF_def (m₁ m₂ : ℕ) :
    twoColorDeckPMF m₁ m₂ = multisetDeckPMF (twoColorMult m₁ m₂) (sum_twoColorMult m₁ m₂) := rfl

private lemma maxRemainingMult_fin_two (s : Fin 2 → ℕ) {m : ℕ} (h : Fin m → Fin 2) :
    maxRemainingMult s h = max (remainingMult s h 0) (remainingMult s h 1) := by
  rw [maxRemainingMult_def, show (Finset.univ : Finset (Fin 2)) = {0, 1} by
    ext i; fin_cases i <;> simp, Finset.sup_insert, Finset.sup_singleton]

/-- Canonical deterministic modal strategy for the two-color deck `(m₁, m₂)`. -/
@[expose] def twoColorModalStrategy (m₁ m₂ : ℕ) : DetCardStrategy (m₁ + m₂) (Fin 2) := fun _ h ↦
  if remainingMult (twoColorMult m₁ m₂) h 1 ≤ remainingMult (twoColorMult m₁ m₂) h 0 then 0 else 1

lemma twoColorModalStrategy_def (m₁ m₂ : ℕ) : twoColorModalStrategy m₁ m₂ = fun _ h ↦
  if remainingMult (twoColorMult m₁ m₂) h 1 ≤ remainingMult (twoColorMult m₁ m₂) h 0
  then 0 else 1 := rfl

@[simp, grind =] lemma twoColorModalStrategy_apply (m₁ m₂ : ℕ) (k : Fin (m₁ + m₂))
    (h : Fin k.val → Fin 2) : twoColorModalStrategy m₁ m₂ k h =
  if remainingMult (twoColorMult m₁ m₂) h 1 ≤ remainingMult (twoColorMult m₁ m₂) h 0
  then 0 else 1 := rfl

/-- `twoColorModalStrategy m₁ m₂` is a modal strategy for `twoColorMult m₁ m₂`. -/
theorem isModalMultisetStrategy_twoColorModalStrategy (m₁ m₂ : ℕ) :
    IsModalMultisetStrategy (twoColorMult m₁ m₂) (twoColorModalStrategy m₁ m₂) := by
  rw [isModalMultisetStrategy_iff]; intro k h _
  rw [twoColorModalStrategy_apply, maxRemainingMult_fin_two]
  split_ifs with hle; · exact (max_eq_left hle).symm
  · exact (max_eq_right (le_of_not_ge hle)).symm

/-- `twoColorModalStrategy m₁ m₂` is locally optimal for `twoColorDeckPMF m₁ m₂`. -/
theorem isLocallyOptimalStrategy_twoColorModalStrategy (m₁ m₂ : ℕ) :
    IsLocallyOptimalStrategy (twoColorDeckPMF m₁ m₂) (twoColorModalStrategy m₁ m₂) :=
  twoColorDeckPMF_def m₁ m₂ ▸ (isModalMultisetStrategy_twoColorModalStrategy
    m₁ m₂).isLocallyOptimalStrategy (sum_twoColorMult m₁ m₂)

/-- Distribution (`PMF ℕ`) of the number of correct guesses of `twoColorModalStrategy m₁ m₂`. -/
@[expose] noncomputable def twoColorCorrectPMF (m₁ m₂ : ℕ) : PMF ℕ :=
  (twoColorDeckPMF m₁ m₂).map (correctCount (twoColorModalStrategy m₁ m₂))

lemma twoColorCorrectPMF_def (m₁ m₂ : ℕ) : twoColorCorrectPMF m₁ m₂ =
  (twoColorDeckPMF m₁ m₂).map (correctCount (twoColorModalStrategy m₁ m₂)) := rfl

/-- Distribution (`PMF ℕ`) of the surplus `correctCount - max m₁ m₂` above `max m₁ m₂`. -/
@[expose] noncomputable def twoColorSurplusPMF (m₁ m₂ : ℕ) : PMF ℕ :=
  (twoColorCorrectPMF m₁ m₂).map (· - max m₁ m₂)

lemma twoColorSurplusPMF_def (m₁ m₂ : ℕ) :
    twoColorSurplusPMF m₁ m₂ = (twoColorCorrectPMF m₁ m₂).map (· - max m₁ m₂) := rfl

private def tailStrategy {N : ℕ} {α : Type*} (G : DetCardStrategy (N + 1) α) (c : α) :
    DetCardStrategy N α := fun k h ↦ G k.succ (Fin.cons (α := fun _ ↦ α) c h)

private lemma correctCount_cons {N : ℕ} {α : Type*} [DecidableEq α]
    (G : DetCardStrategy (N + 1) α) (c : α) (u : Fin N → α) :
    correctCount G (Fin.cons (α := fun _ ↦ α) c u) =
      (if G 0 (deckPrefix 0 (Fin.cons (α := fun _ ↦ α) c u)) = c then 1 else 0) +
        correctCount (tailStrategy G c) u := by
  have hpref : ∀ j : Fin N, deckPrefix j.succ (Fin.cons (α := fun _ ↦ α) c u) =
      Fin.cons (α := fun _ ↦ α) c (deckPrefix j u) := fun j ↦ funext fun i ↦
    Fin.cases (by simp [deckPrefix_apply]) (fun r ↦ by
      change Fin.cons (α := fun _ ↦ α) c u (Fin.succ ⟨r.val, lt_trans r.isLt j.isLt⟩) =
        u ⟨r.val, lt_trans r.isLt j.isLt⟩; rfl) i
  rw [correctCount_def, correctCount_def, Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, hpref, tailStrategy]; rfl

private lemma card_filter_cons_eq {m : ℕ} (c i : Fin 2) (h : Fin m → Fin 2) :
    (Finset.univ.filter fun r : Fin (m + 1) ↦ Fin.cons (α := fun _ ↦ Fin 2) c h r = i).card =
      (if c = i then 1 else 0) + (Finset.univ.filter fun r : Fin m ↦ h r = i).card := by
  rw [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ, ← Finset.card_filter]

private lemma isModal_tailStrategy {N : ℕ} {s : Fin 2 → ℕ} {c : Fin 2} (hc : 0 < s c)
    {G : DetCardStrategy (N + 1) (Fin 2)} (hG : IsModalMultisetStrategy s G) :
    IsModalMultisetStrategy (Function.update s c (s c - 1)) (tailStrategy G c) := by
  have hrem : ∀ {m : ℕ} (h : Fin m → Fin 2) (i : Fin 2),
      remainingMult s (Fin.cons (α := fun _ ↦ Fin 2) c h) i =
        remainingMult (Function.update s c (s c - 1)) h i := fun h i ↦ by
    rw [remainingMult_def, remainingMult_def, card_filter_cons_eq]
    by_cases hci : c = i; · subst hci; simp only [↓reduceIte, Function.update_self]; omega
    · simp only [hci, ↓reduceIte, zero_add, Function.update_of_ne (Ne.symm hci)]
  rw [isModalMultisetStrategy_iff] at hG ⊢; intro k h hvalid
  have hstep := hG k.succ (Fin.cons (α := fun _ ↦ Fin 2) c h) fun i ↦ by
    change (Finset.univ.filter fun j : Fin (k.val + 1) ↦
      Fin.cons (α := fun _ ↦ Fin 2) c h j = i).card ≤ s i
    rw [card_filter_cons_eq]; have hi := hvalid i
    by_cases hci : c = i; · subst hci; simp only [↓reduceIte, Function.update_self] at hi ⊢; omega
    · simp only [hci, ↓reduceIte, zero_add, Function.update_of_ne (Ne.symm hci)] at hi ⊢; exact hi
  rw [maxRemainingMult_fin_two] at hstep; rw [maxRemainingMult_fin_two]
  simpa [tailStrategy, hrem] using hstep

private lemma modal_apply_zero_spec {N : ℕ} {s : Fin 2 → ℕ}
    {G : DetCardStrategy (N + 1) (Fin 2)} (hG : IsModalMultisetStrategy s G)
    (h : Fin (0 : Fin (N + 1)).val → Fin 2) : s (G 0 h) = max (s 0) (s 1) := by
  have hempty : ∀ i : Fin 2, (Finset.univ.filter fun j : Fin (0 : Fin (N + 1)).val ↦ h j = i) = ∅ :=
    fun _ ↦ Finset.filter_false_of_mem fun j _ ↦ Fin.elim0 j
  have hr : ∀ i : Fin 2, remainingMult s h i = s i := fun i ↦ by
    rw [remainingMult_def, hempty i, Finset.card_empty, Nat.sub_zero]
  have hmax := (isModalMultisetStrategy_iff.mp hG) 0 h fun i ↦ by
    rw [hempty i, Finset.card_empty]; exact Nat.zero_le _
  rwa [maxRemainingMult_fin_two, hr, hr, hr] at hmax

private lemma mem_multisetDeckWords_cons_iff {N : ℕ} {s : Fin 2 → ℕ} {c : Fin 2} (hc : 0 < s c)
    (u : Fin N → Fin 2) : Fin.cons (α := fun _ ↦ Fin 2) c u ∈ multisetDeckWords (N := N + 1) s ↔
      u ∈ multisetDeckWords (N := N) (Function.update s c (s c - 1)) := by
  simp only [mem_multisetDeckWords_iff, isMultisetDeckWord_iff]
  constructor <;> intro h i <;> have hi := h i <;> rw [card_filter_cons_eq] at * <;>
    (by_cases hci : c = i; · subst hci; simp only [↓reduceIte, Function.update_self] at hi ⊢; omega
     · simp only [hci, ↓reduceIte, zero_add, Function.update_of_ne (Ne.symm hci)] at hi ⊢; exact hi)

private lemma filter_first_empty_of_eq_zero {N : ℕ} {s : Fin 2 → ℕ} {c : Fin 2} (hc : s c = 0) :
    ((multisetDeckWords (N := N + 1) s).filter fun w ↦ w 0 = c) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro w hw; obtain ⟨hword, hw0⟩ := Finset.mem_filter.mp hw
  have hcard := (isMultisetDeckWord_iff.mp (mem_multisetDeckWords_iff.mp hword)) c
  have hpos : 0 < (Finset.univ.filter fun k : Fin (N + 1) ↦ w k = c).card :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩⟩; omega

private lemma card_filter_first_prop {N : ℕ} {s : Fin 2 → ℕ} {c : Fin 2} (hc : 0 < s c)
    (G : DetCardStrategy (N + 1) (Fin 2)) (r : ℕ) :
    ((multisetDeckWords (N := N + 1) s).filter fun w ↦ w 0 = c ∧ r ≤ correctCount G w).card =
      ((multisetDeckWords (N := N) (Function.update s c (s c - 1))).filter fun u ↦
        r ≤ (if G 0 Fin.elim0 = c then 1 else 0) + correctCount (tailStrategy G c) u).card := by
  have hf0 : ∀ f : Fin (0 : Fin (N + 1)).val → Fin 2, f = Fin.elim0 :=
    fun _ ↦ funext fun i ↦ Fin.elim0 i; refine Finset.card_nbij Fin.tail ?_ ?_ ?_
  · intro w hw; obtain ⟨hword, hw0, hr⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hw)
    have hcons : Fin.cons (α := fun _ ↦ Fin 2) c (Fin.tail w) = w := hw0 ▸ Fin.cons_self_tail w
    rw [← hcons, correctCount_cons, hf0 (deckPrefix 0 (Fin.cons c (Fin.tail w)))] at hr
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨(mem_multisetDeckWords_cons_iff hc (Fin.tail w)).mp (hcons.symm ▸ hword), hr⟩)
  · intro w₁ hw₁ w₂ hw₂ htail; rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂,
      (Finset.mem_filter.mp (Finset.mem_coe.mp hw₁)).2.1,
      (Finset.mem_filter.mp (Finset.mem_coe.mp hw₂)).2.1, htail]
  · intro u hu; obtain ⟨hu_word, hru⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
    exact ⟨Fin.cons (α := fun _ ↦ Fin 2) c u, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨(mem_multisetDeckWords_cons_iff hc u).mpr hu_word, rfl,
        by rw [correctCount_cons, hf0 (deckPrefix 0 (Fin.cons c u))]; exact hru⟩), rfl⟩

private lemma sum_update_pred {N : ℕ} {s : Fin 2 → ℕ} (hN : s 0 + s 1 = N + 1) {c : Fin 2}
    (hc : 0 < s c) : Function.update s c (s c - 1) 0 + Function.update s c (s c - 1) 1 = N := by
  fin_cases c <;> simp at hc ⊢ <;> omega

private lemma max_le_correctCount_fin_two : ∀ {N : ℕ} {s : Fin 2 → ℕ}, s 0 + s 1 = N →
    ∀ {G : DetCardStrategy N (Fin 2)}, IsModalMultisetStrategy s G →
    ∀ {w : Fin N → Fin 2}, w ∈ multisetDeckWords (N := N) s → max (s 0) (s 1) ≤ correctCount G w
  | 0, s, hN, _, _, _, _ => by simp [show s 0 = 0 by omega, show s 1 = 0 by omega]
  | N + 1, s, hN, G, hG, w, hw => by
    have hcons : Fin.cons (α := fun _ ↦ Fin 2) (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
    have hpos_c : 0 < s (w 0) := Nat.pos_of_ne_zero fun hc0 ↦ Finset.notMem_empty w
      (filter_first_empty_of_eq_zero hc0 ▸ Finset.mem_filter.mpr ⟨hw, rfl⟩)
    have hih := max_le_correctCount_fin_two (sum_update_pred hN hpos_c)
      (isModal_tailStrategy hpos_c hG)
      ((mem_multisetDeckWords_cons_iff hpos_c (Fin.tail w)).mp (hcons.symm ▸ hw))
    have hg := modal_apply_zero_spec hG (deckPrefix 0 (Fin.cons (w 0) (Fin.tail w)))
    have hle : max (s 0) (s 1) ≤
        (if G 0 (deckPrefix 0 (Fin.cons (w 0) (Fin.tail w))) = w 0 then 1 else 0) +
          max (Function.update s (w 0) (s (w 0) - 1) 0)
            (Function.update s (w 0) (s (w 0) - 1) 1) := by
      generalize G 0 (deckPrefix 0 (Fin.cons (w 0) (Fin.tail w))) = g at hg ⊢
      generalize w 0 = c; fin_cases c <;> fin_cases g <;> simp at hg ⊢ <;> omega
    rw [← hcons, correctCount_cons]; omega

/-- Every modal strategy for `twoColorMult m₁ m₂` makes at least `max m₁ m₂` correct guesses. -/
theorem max_le_correctCount_of_isModalMultisetStrategy {m₁ m₂ : ℕ}
    {G : DetCardStrategy (m₁ + m₂) (Fin 2)} (hG : IsModalMultisetStrategy (twoColorMult m₁ m₂) G)
    {w : Fin (m₁ + m₂) → Fin 2} (hw : w ∈ multisetDeckWords (N := m₁ + m₂) (twoColorMult m₁ m₂)) :
    max m₁ m₂ ≤ correctCount G w := max_le_correctCount_fin_two rfl hG hw

/-- Every strategy on a two-color deck `(m₁, m₂)` makes at most `m₁ + m₂` correct guesses. -/
theorem correctCount_le_add_of_twoColor {m₁ m₂ : ℕ} (G : DetCardStrategy (m₁ + m₂) (Fin 2))
    (w : Fin (m₁ + m₂) → Fin 2) : correctCount G w ≤ m₁ + m₂ := correctCount_le G w

private lemma card_filter_correctCount_ge_fin_two :
    ∀ {N : ℕ} {s : Fin 2 → ℕ}, s 0 + s 1 = N → ∀ {G : DetCardStrategy N (Fin 2)},
      IsModalMultisetStrategy s G → ∀ k : ℕ, ((multisetDeckWords (N := N) s).filter
        fun w ↦ max (s 0) (s 1) + k ≤ correctCount G w).card = N.choose (max (s 0) (s 1) + k)
  | 0, s, hN, G, _, k => by
    obtain ⟨h0, h1⟩ : s 0 = 0 ∧ s 1 = 0 := ⟨by omega, by omega⟩; rcases k with _ | k
    · rw [Finset.filter_true_of_mem fun _ _ ↦ by omega, card_multisetDeckWords_fin_two s hN,
        h0, h1, max_self, add_zero, Nat.choose_zero_right]
    · rw [Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ by
        have := correctCount_le G w; have := (Finset.mem_filter.mp hw).2; omega),
        h0, h1, max_self, zero_add, Nat.choose_eq_zero_of_lt (by omega)]
  | N + 1, s, hN, G, hG, 0 => by
    rw [Finset.filter_true_of_mem fun w hw ↦ by simpa using max_le_correctCount_fin_two hN hG hw,
      card_multisetDeckWords_fin_two s hN, add_zero, ← hN, choose_add_max_eq (s 0) (s 1)]
  | N + 1, s, hN, G, hG, k + 1 => by
    let W := multisetDeckWords (N := N + 1) s
    have hsplit : (W.filter fun w ↦ max (s 0) (s 1) + (k + 1) ≤ correctCount G w).card =
        (W.filter fun w ↦ w 0 = 0 ∧ max (s 0) (s 1) + (k + 1) ≤ correctCount G w).card +
          (W.filter fun w ↦ w 0 = 1 ∧ max (s 0) (s 1) + (k + 1) ≤ correctCount G w).card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        zero_ne_one ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1))]
      congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_union]
      rcases Fin.eq_zero_or_eq_succ (w 0) with h0 | ⟨j, hj⟩; · simp [h0]
      · rw [Fin.eq_zero j] at hj; simp [hj]
    have hbranch : ∀ c : Fin 2, (W.filter fun w ↦ w 0 = c ∧ max (s 0) (s 1) + (k + 1) ≤
        correctCount G w).card = if G 0 Fin.elim0 = c then N.choose (max (s 0) (s 1) + k)
          else N.choose (max (s 0) (s 1) + k + 1) := fun c ↦ by
      have hspec := modal_apply_zero_spec hG Fin.elim0; by_cases hsc : s c = 0
      · rw [ite_eq_right (fun heq ↦ by rw [heq, hsc] at hspec; omega),
          Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
            Finset.eq_empty_iff_forall_notMem.mp (filter_first_empty_of_eq_zero hsc) w
              (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.1⟩)),
          Nat.choose_eq_zero_of_lt (by fin_cases c <;> simp at hsc <;> omega)]
      · have hc_pos : 0 < s c := Nat.pos_of_ne_zero hsc
        rw [card_filter_first_prop hc_pos G _]; by_cases hgc : G 0 Fin.elim0 = c
        · rw [ite_eq_left hgc]; simp only [hgc, ↓reduceIte]; have hmc : s c = _ := hgc ▸ hspec
          let r := if max (Function.update s c (s c - 1) 0) (Function.update s c (s c - 1) 1) =
            max (s 0) (s 1) then k else k + 1
          have hr : max (Function.update s c (s c - 1) 0) (Function.update s c (s c - 1) 1) + r =
              max (s 0) (s 1) + k := by
            dsimp [r]; fin_cases c <;> simp at hc_pos hmc ⊢ <;> split_ifs at * <;> omega
          simp_rw [show ∀ u, (max (s 0) (s 1) + (k + 1) ≤ 1 + correctCount (tailStrategy G c) u) ↔
              (max (Function.update s c (s c - 1) 0) (Function.update s c (s c - 1) 1) + r ≤
                correctCount (tailStrategy G c) u) from fun _ ↦ by omega]
          rw [card_filter_correctCount_ge_fin_two (sum_update_pred hN hc_pos)
            (isModal_tailStrategy hc_pos hG) r, hr]
        · rw [ite_eq_right hgc]; simp only [hgc, ↓reduceIte, zero_add]
          have hmax : max (Function.update s c (s c - 1) 0) (Function.update s c (s c - 1) 1) =
              max (s 0) (s 1) := by
            generalize G 0 Fin.elim0 = g at hgc hspec
            fin_cases c <;> fin_cases g <;> simp at hgc hspec ⊢ <;> omega
          simp_rw [← hmax]; rw [card_filter_correctCount_ge_fin_two (sum_update_pred hN hc_pos)
            (isModal_tailStrategy hc_pos hG) (k + 1), hmax, ← add_assoc]
    rw [hsplit, hbranch 0, hbranch 1]
    rcases Fin.eq_zero_or_eq_succ (G 0 Fin.elim0) with hg | ⟨j, hj⟩
    · simp only [hg, ↓reduceIte, zero_ne_one]
      rw [show max (s 0) (s 1) + (k + 1) = (max (s 0) (s 1) + k) + 1 by omega, Nat.choose_succ_succ]
    · have hj1 : G 0 Fin.elim0 = 1 := hj.trans (Fin.eq_zero j ▸ rfl)
      simp only [hj1, one_ne_zero, ↓reduceIte]; rw [add_comm,
        show max (s 0) (s 1) + (k + 1) = (max (s 0) (s 1) + k) + 1 by omega, Nat.choose_succ_succ]

private lemma measureReal_Ici_map_correctCount_of_isModal {N m₁ m₂ : ℕ}
    (hsum : ∑ i : Fin 2, twoColorMult m₁ m₂ i = N)
    {G : DetCardStrategy N (Fin 2)} (hG : IsModalMultisetStrategy (twoColorMult m₁ m₂) G) (r : ℕ) :
    ((multisetDeckPMF (twoColorMult m₁ m₂) hsum).map (correctCount G)).toMeasure.real (Set.Ici r) =
      ((if max m₁ m₂ ≤ r then N.choose r else N.choose (max m₁ m₂) : ℕ) : ℝ) /
        (N.choose (max m₁ m₂) : ℝ) := by
  have hN : m₁ + m₂ = N := (sum_twoColorMult m₁ m₂).symm.trans hsum
  let μ := multisetDeckPMF (twoColorMult m₁ m₂) hsum
  let S : Set (Fin N → Fin 2) := correctCount G ⁻¹' Set.Ici r
  let W := multisetDeckWords (N := N) (twoColorMult m₁ m₂)
  rw [measureReal_def, PMF.toMeasure_map_apply (correctCount G) μ (Set.Ici r)
      Measurable.of_discrete MeasurableSet.of_discrete, PMF.toMeasure_apply_eq_tsum μ S,
    tsum_fintype, ENNReal.toReal_sum fun w _ ↦ by
      by_cases hw : w ∈ S; · simpa [Set.indicator_of_mem hw] using μ.apply_ne_top w
      · simp [Set.indicator_of_notMem hw],
    ← Finset.sum_subset (Finset.subset_univ (W.filter fun w ↦ r ≤ correctCount G w))]
  · rw [Finset.sum_congr rfl (g := fun _ ↦ (N.choose (max m₁ m₂) : ℝ)⁻¹) fun w hw ↦ by
      obtain ⟨hword, hge⟩ := Finset.mem_filter.mp hw
      rw [Set.indicator_of_mem (hge : w ∈ S), multisetDeckPMF_apply_toReal_of_isMultisetDeckWord
        hsum (mem_multisetDeckWords_iff.mp hword), card_multisetDeckWords_fin_two
          (twoColorMult m₁ m₂) hN, twoColorMult_zero, ← hN, choose_add_max_eq m₁ m₂],
      Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]; congr 2; by_cases hr : max m₁ m₂ ≤ r
    · rw [ite_eq_left hr]; simpa [W, Nat.add_sub_of_le hr] using
        card_filter_correctCount_ge_fin_two (s := twoColorMult m₁ m₂) hN hG (r - max m₁ m₂)
    · rw [ite_eq_right hr, Finset.filter_true_of_mem fun w hw ↦ (le_of_not_ge hr).trans
        (max_le_correctCount_fin_two (s := twoColorMult m₁ m₂) hN hG hw),
        card_multisetDeckWords_fin_two (twoColorMult m₁ m₂) hN, twoColorMult_zero, ← hN,
        choose_add_max_eq m₁ m₂]
  · intro w _ hnot; by_cases hwS : w ∈ S
    · rw [Set.indicator_of_mem hwS, multisetDeckPMF_apply_eq_zero_of_not_isMultisetDeckWord hsum
        (fun hword ↦ hnot (Finset.mem_filter.mpr ⟨mem_multisetDeckWords_iff.mpr hword, hwS⟩)),
        ENNReal.toReal_zero]
    · simp [Set.indicator_of_notMem hwS]

private lemma pmf_eq_of_measureReal_Ici {p q : PMF ℕ}
    (h : ∀ r : ℕ, p.toMeasure.real (Set.Ici r) = q.toMeasure.real (Set.Ici r)) : p = q := by
  ext r; have hsing : ∀ μ : PMF ℕ,
      (μ r).toReal = μ.toMeasure.real (Set.Ici r) - μ.toMeasure.real (Set.Ici (r + 1)) := fun μ ↦ by
    rw [← measureReal_sdiff (fun _ hj ↦ by simp only [Set.mem_Ici] at hj ⊢; omega)
      MeasurableSet.of_discrete, show Set.Ici r \ Set.Ici (r + 1) = ({r} : Set ℕ) by
        ext j; simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff]; omega,
      measureReal_def, μ.toMeasure_apply_singleton r (measurableSet_singleton r)]
  rw [← ENNReal.ofReal_toReal (p.apply_ne_top r), ← ENNReal.ofReal_toReal (q.apply_ne_top r),
    hsing p, hsing q, h r, h (r + 1)]

/-- Modal strategy law invariance across all modal tie-breaking rules on `twoColorMult m₁ m₂`. -/
theorem map_correctCount_eq_twoColorCorrectPMF {m₁ m₂ : ℕ} {G : DetCardStrategy (m₁ + m₂) (Fin 2)}
    (hG : IsModalMultisetStrategy (twoColorMult m₁ m₂) G) :
    (twoColorDeckPMF m₁ m₂).map (correctCount G) = twoColorCorrectPMF m₁ m₂ :=
  pmf_eq_of_measureReal_Ici fun r ↦ by rw [twoColorCorrectPMF_def, twoColorDeckPMF_def,
    measureReal_Ici_map_correctCount_of_isModal (sum_twoColorMult m₁ m₂) hG r,
    measureReal_Ici_map_correctCount_of_isModal (sum_twoColorMult m₁ m₂)
      (isModalMultisetStrategy_twoColorModalStrategy m₁ m₂) r]

/-- Exchanging the multiplicities `m₁` and `m₂` preserves `twoColorCorrectPMF`. -/
theorem twoColorCorrectPMF_comm (m₁ m₂ : ℕ) : twoColorCorrectPMF m₁ m₂ = twoColorCorrectPMF m₂ m₁ :=
  pmf_eq_of_measureReal_Ici fun r ↦ by
    rw [twoColorCorrectPMF_def, twoColorCorrectPMF_def, twoColorDeckPMF_def, twoColorDeckPMF_def,
      measureReal_Ici_map_correctCount_of_isModal (sum_twoColorMult m₁ m₂)
        (isModalMultisetStrategy_twoColorModalStrategy m₁ m₂) r,
      measureReal_Ici_map_correctCount_of_isModal (sum_twoColorMult m₂ m₁)
        (isModalMultisetStrategy_twoColorModalStrategy m₂ m₁) r]; simp only [add_comm, max_comm]

/-- Exchanging the multiplicities `m₁` and `m₂` preserves `twoColorSurplusPMF`. -/
theorem twoColorSurplusPMF_comm (m₁ m₂ : ℕ) :
    twoColorSurplusPMF m₁ m₂ = twoColorSurplusPMF m₂ m₁ := by
  rw [twoColorSurplusPMF_def, twoColorSurplusPMF_def, twoColorCorrectPMF_comm m₁ m₂, max_comm]

/-- Recovering `twoColorCorrectPMF m₁ m₂` from `twoColorSurplusPMF m₁ m₂` via `max m₁ m₂ + ·`. -/
theorem twoColorCorrectPMF_eq_map_twoColorSurplusPMF (m₁ m₂ : ℕ) :
    twoColorCorrectPMF m₁ m₂ = (twoColorSurplusPMF m₁ m₂).map (max m₁ m₂ + ·) := by
  rw [twoColorSurplusPMF_def, twoColorCorrectPMF_def, PMF.map_comp, PMF.map_comp]
  ext r; rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hw : w ∈ multisetDeckWords (N := m₁ + m₂) (twoColorMult m₁ m₂)
  · simp only [Function.comp_apply, Nat.add_sub_of_le
      (max_le_correctCount_of_isModalMultisetStrategy
        (isModalMultisetStrategy_twoColorModalStrategy m₁ m₂) hw)]; congr 1
  · simp [twoColorDeckPMF_def m₁ m₂ ▸ multisetDeckPMF_apply_eq_zero_of_not_isMultisetDeckWord
      (sum_twoColorMult m₁ m₂) (by simpa [mem_multisetDeckWords_iff] using hw)]

/-- The surplus above `max m₁ m₂` never exceeds `min m₁ m₂`. -/
theorem twoColorSurplusPMF_apply_eq_zero_of_gt {m₁ m₂ k : ℕ} (hk : min m₁ m₂ < k) :
    twoColorSurplusPMF m₁ m₂ k = 0 := by
  rw [twoColorSurplusPMF_def, twoColorCorrectPMF_def, PMF.map_comp, PMF.map_apply, tsum_fintype]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  have := correctCount_le (twoColorModalStrategy m₁ m₂) w; have := max_add_min m₁ m₂
  simp [Function.comp_apply, show k ≠ correctCount (twoColorModalStrategy m₁ m₂) w - max m₁ m₂ by
    omega]

end TwoColorGame

section BallotLaw

/-- Diaconis--Graham--Zagier ballot survival identity for `twoColorCorrectPMF`. -/
theorem twoColorCorrectPMF_measureReal_Ici (m₁ m₂ k : ℕ) :
    (twoColorCorrectPMF m₁ m₂).toMeasure.real (Set.Ici (max m₁ m₂ + k)) =
      ((m₁ + m₂).choose (max m₁ m₂ + k) : ℝ) / ((m₁ + m₂).choose (max m₁ m₂) : ℝ) := by
  rw [twoColorCorrectPMF_def, twoColorDeckPMF_def,
    measureReal_Ici_map_correctCount_of_isModal (sum_twoColorMult m₁ m₂)
      (isModalMultisetStrategy_twoColorModalStrategy m₁ m₂) (max m₁ m₂ + k),
    ite_eq_left (Nat.le_add_right _ _)]

/-- Diaconis--Graham--Zagier ballot survival identity for `twoColorSurplusPMF`. -/
theorem twoColorSurplusPMF_measureReal_Ici (m₁ m₂ k : ℕ) :
    (twoColorSurplusPMF m₁ m₂).toMeasure.real (Set.Ici k) =
      ((m₁ + m₂).choose (max m₁ m₂ + k) : ℝ) / ((m₁ + m₂).choose (max m₁ m₂) : ℝ) := by
  rw [← twoColorCorrectPMF_measureReal_Ici m₁ m₂ k,
    twoColorCorrectPMF_eq_map_twoColorSurplusPMF m₁ m₂, measureReal_def, measureReal_def,
    PMF.toMeasure_map_apply (max m₁ m₂ + ·) (twoColorSurplusPMF m₁ m₂) (Set.Ici (max m₁ m₂ + k))
      Measurable.of_discrete MeasurableSet.of_discrete,
    show (max m₁ m₂ + ·) ⁻¹' Set.Ici (max m₁ m₂ + k) = Set.Ici k by ext; simp]

/-- Exact point-mass formula for the surplus distribution `twoColorSurplusPMF m₁ m₂`. -/
theorem twoColorSurplusPMF_apply_toReal (m₁ m₂ k : ℕ) :
    (twoColorSurplusPMF m₁ m₂ k).toReal = (((m₁ + m₂).choose (max m₁ m₂ + k) : ℝ) -
      ((m₁ + m₂).choose (max m₁ m₂ + k + 1) : ℝ)) / ((m₁ + m₂).choose (max m₁ m₂) : ℝ) := by
  rw [show (twoColorSurplusPMF m₁ m₂ k).toReal =
      (twoColorSurplusPMF m₁ m₂).toMeasure.real ({k} : Set ℕ) by rw [measureReal_def,
      (twoColorSurplusPMF m₁ m₂).toMeasure_apply_singleton k (measurableSet_singleton k)],
    show ({k} : Set ℕ) = Set.Ici k \ Set.Ici (k + 1) by
      ext j; simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ici]; omega,
    measureReal_sdiff (fun _ hj ↦ by simp only [Set.mem_Ici] at hj ⊢; omega)
      MeasurableSet.of_discrete, twoColorSurplusPMF_measureReal_Ici m₁ m₂ k,
    twoColorSurplusPMF_measureReal_Ici m₁ m₂ (k + 1), add_assoc, sub_div]

/-- When `m₂ ≤ m₁`, the probability of zero surplus above `m₁` equals `1 - m₂ / (m₁ + 1)`. -/
theorem twoColorSurplusPMF_zero_toReal {m₁ m₂ : ℕ} (hm : m₂ ≤ m₁) :
    (twoColorSurplusPMF m₁ m₂ 0).toReal = 1 - (m₂ : ℝ) / ((m₁ + 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((m₁ + m₂).choose m₁ : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right m₁ m₂))
  have hm1_pos : (0 : ℝ) < ((m₁ + 1 : ℕ) : ℝ) := by positivity
  have hstep : (((m₁ + m₂).choose (m₁ + 1) : ℝ)) * ((m₁ + 1 : ℕ) : ℝ) =
      (((m₁ + m₂).choose m₁ : ℝ)) * (m₂ : ℝ) := by
    exact_mod_cast (by simpa using Nat.choose_succ_right_eq (m₁ + m₂) m₁ :
      (m₁ + m₂).choose (m₁ + 1) * (m₁ + 1) = (m₁ + m₂).choose m₁ * m₂)
  rw [twoColorSurplusPMF_apply_toReal, max_eq_left hm, add_zero, sub_div, div_self hpos.ne']
  congr 1; rw [div_eq_div_iff hpos.ne' hm1_pos.ne']; linarith

/-- Falling-ratio product representation of the ballot survival probability for `k ≤ min m₁ m₂`. -/
theorem choose_max_add_div_choose_max {m₁ m₂ k : ℕ} (hk : k ≤ min m₁ m₂) :
    ((m₁ + m₂).choose (max m₁ m₂ + k) : ℝ) / ((m₁ + m₂).choose (max m₁ m₂) : ℝ) =
      ∏ j ∈ Finset.range k, (((min m₁ m₂ - j : ℕ) : ℝ) / ((max m₁ m₂ + 1 + j : ℕ) : ℝ)) := by
  have hden_pos : (0 : ℝ) < ((m₁ + m₂).choose (max m₁ m₂) : ℝ) := by
    rw [choose_add_max_eq]; exact Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right m₁ m₂))
  induction k with
  | zero => rw [add_zero, div_self hden_pos.ne', Finset.prod_range_zero]
  | succ k ih => rw [Finset.prod_range_succ, ← ih (Nat.le_of_succ_le hk)]
                 have hstep : (((m₁ + m₂).choose (max m₁ m₂ + k + 1) : ℝ)) *
                     ((max m₁ m₂ + 1 + k : ℕ) : ℝ) =
                     (((m₁ + m₂).choose (max m₁ m₂ + k) : ℝ)) * ((min m₁ m₂ - k : ℕ) : ℝ) := by
                   have hch := Nat.choose_succ_right_eq (m₁ + m₂) (max m₁ m₂ + k)
                   have := max_add_min m₁ m₂
                   exact_mod_cast (by simpa [show max m₁ m₂ + k + 1 = max m₁ m₂ + 1 + k by omega,
                     show m₁ + m₂ - (max m₁ m₂ + k) = min m₁ m₂ - k by omega] using hch :
                     (m₁ + m₂).choose (max m₁ m₂ + k + 1) * (max m₁ m₂ + 1 + k) =
                       (m₁ + m₂).choose (max m₁ m₂ + k) * (min m₁ m₂ - k))
                 have hpos_k : (0 : ℝ) < ((max m₁ m₂ + 1 + k : ℕ) : ℝ) := by positivity
                 rw [← add_assoc (max m₁ m₂) k 1, div_mul_div_comm,
                   div_eq_div_iff hden_pos.ne' (mul_ne_zero hden_pos.ne' hpos_k.ne')]; nlinarith

/-- Product representation of `(twoColorSurplusPMF m₁ m₂).toMeasure.real (Set.Ici k)`. -/
theorem twoColorSurplusPMF_measureReal_Ici_eq_prod {m₁ m₂ k : ℕ} (hk : k ≤ min m₁ m₂) :
    (twoColorSurplusPMF m₁ m₂).toMeasure.real (Set.Ici k) =
      ∏ j ∈ Finset.range k, (((min m₁ m₂ - j : ℕ) : ℝ) / ((max m₁ m₂ + 1 + j : ℕ) : ℝ)) :=
  (twoColorSurplusPMF_measureReal_Ici m₁ m₂ k).trans (choose_max_add_div_choose_max hk)

/-- Survival factor rewrite `1 - (m₁ - m₂ + 1 + 2 * j) / (m₁ + 1 + j)` when `m₂ ≤ m₁`, `j ≤ m₂`. -/
lemma twoColor_survival_factor_eq {m₁ m₂ j : ℕ} (hm : m₂ ≤ m₁) (hj : j ≤ m₂) :
    (((min m₁ m₂ - j : ℕ) : ℝ) / ((max m₁ m₂ + 1 + j : ℕ) : ℝ)) =
      1 - ((m₁ - m₂ + 1 + 2 * j : ℕ) : ℝ) / ((m₁ + 1 + j : ℕ) : ℝ) := by
  rw [min_eq_right hm, max_eq_left hm, one_sub_div (by positivity)]
  have hnum : ((m₂ - j : ℕ) : ℝ) + ((m₁ - m₂ + 1 + 2 * j : ℕ) : ℝ) = ((m₁ + 1 + j : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (m₂ - j) + (m₁ - m₂ + 1 + 2 * j) = m₁ + 1 + j)
  congr 1; linarith

private lemma neg_sub_sq_le_log_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -t - t ^ 2 ≤ Real.log (1 - t) := by
  let f : ℝ → ℝ := fun u ↦ Real.log (1 - u) + u + u ^ 2
  have hderiv : ∀ u ∈ Icc (0 : ℝ) (1 / 2), HasDerivWithinAt f ((u * (1 - 2 * u)) / (1 - u))
      (Icc 0 (1 / 2)) u := fun u hu ↦ by
    have hu1 : 1 - u ≠ 0 := by linarith [hu.2]
    have hdlog : HasDerivAt (fun z ↦ Real.log (1 - z)) (-1 / (1 - u)) u := by
      simpa [div_eq_mul_inv, mul_comm] using ((hasDerivAt_id u).const_sub 1).log hu1
    have hd2 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    exact (((hdlog.add (hasDerivAt_id u)).add hd2).congr_deriv
      (by field_simp [hu1]; ring)).hasDerivWithinAt
  have h0 : f 0 ≤ f t := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
    (fun u hu ↦ (hderiv u hu).continuousWithinAt)
    (fun u hu ↦ (hderiv u (interior_subset hu)).mono interior_subset)
    (fun _ hu ↦ by obtain ⟨hu0, hu2⟩ := interior_subset hu
                   exact div_nonneg (mul_nonneg hu0 (by linarith)) (by linarith))
    ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  dsimp [f] at h0; rw [sub_zero, Real.log_one] at h0; linarith

/-- Non-asymptotic log-survival sandwich for `twoColorSurplusPMF`. -/
theorem log_twoColorSurplusPMF_measureReal_Ici_bounds {m₁ m₂ k : ℕ} (hm : m₂ ≤ m₁) (hk : k ≤ m₂)
    (ht : ((m₁ - m₂ + 1 + 2 * k : ℕ) : ℝ) ≤ ((m₁ + 1 : ℕ) : ℝ) / 2) :
    -(∑ j ∈ Finset.range k, ((m₁ - m₂ + 1 + 2 * j : ℕ) : ℝ) / ((m₁ + 1 + j : ℕ) : ℝ)) -
        (∑ j ∈ Finset.range k, (((m₁ - m₂ + 1 + 2 * j : ℕ) : ℝ) / ((m₁ + 1 + j : ℕ) : ℝ)) ^ 2) ≤
      Real.log ((twoColorSurplusPMF m₁ m₂).toMeasure.real (Set.Ici k)) ∧
    Real.log ((twoColorSurplusPMF m₁ m₂).toMeasure.real (Set.Ici k)) ≤
      -(∑ j ∈ Finset.range k, ((m₁ - m₂ + 1 + 2 * j : ℕ) : ℝ) / ((m₁ + 1 + j : ℕ) : ℝ)) := by
  let t : ℕ → ℝ := fun j ↦ ((m₁ - m₂ + 1 + 2 * j : ℕ) : ℝ) / ((m₁ + 1 + j : ℕ) : ℝ)
  have ht_bounds : ∀ j ∈ Finset.range k, 0 ≤ t j ∧ t j ≤ 1 / 2 := fun j hj ↦ by
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hm1_pos : (0 : ℝ) < ((m₁ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m₁)
    refine ⟨by positivity, ?_⟩
    calc t j ≤ ((m₁ - m₂ + 1 + 2 * k : ℕ) : ℝ) / ((m₁ + 1 + j : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega :
            m₁ - m₂ + 1 + 2 * j ≤ m₁ - m₂ + 1 + 2 * k)) (by positivity)
      _ ≤ ((m₁ - m₂ + 1 + 2 * k : ℕ) : ℝ) / ((m₁ + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left
          (by positivity) hm1_pos (by exact_mod_cast (by omega : m₁ + 1 ≤ m₁ + 1 + j))
      _ ≤ 1 / 2 := (div_le_iff₀ hm1_pos).mpr (by linarith)
  rw [twoColorSurplusPMF_measureReal_Ici_eq_prod (by rwa [min_eq_right hm]),
    Finset.prod_congr rfl fun j hj ↦
      twoColor_survival_factor_eq hm ((Finset.mem_range.mp hj).le.trans hk),
    Real.log_prod fun j hj ↦ by linarith [(ht_bounds j hj).2]]; refine ⟨?_, ?_⟩
  · rw [show -(∑ j ∈ Finset.range k, t j) - ∑ j ∈ Finset.range k, t j ^ 2 =
        ∑ j ∈ Finset.range k, (-t j - t j ^ 2) by
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]]
    exact Finset.sum_le_sum fun j hj ↦
      neg_sub_sq_le_log_one_sub (ht_bounds j hj).1 (ht_bounds j hj).2
  · rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun j hj ↦ by
      linarith [Real.log_le_sub_one_of_pos (by linarith [(ht_bounds j hj).2] : 0 < 1 - t j)]

end BallotLaw

section LinExp

/-- Real density `(ρ + 2 * x) * exp (-x * (ρ + x))` on `(0, ∞)` of `LinExp(ρ)` (`ρ ≥ 0`). -/
@[expose] noncomputable def linExpPDFReal (ρ x : ℝ) : ℝ :=
  if 0 ≤ ρ ∧ 0 < x then (ρ + 2 * x) * Real.exp (-x * (ρ + x)) else 0

lemma linExpPDFReal_def (ρ x : ℝ) : linExpPDFReal ρ x =
  if 0 ≤ ρ ∧ 0 < x then (ρ + 2 * x) * Real.exp (-x * (ρ + x)) else 0 := rfl

@[simp, grind =] lemma linExpPDFReal_of_pos {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 < x) :
    linExpPDFReal ρ x = (ρ + 2 * x) * Real.exp (-x * (ρ + x)) := by simp [linExpPDFReal_def, hρ, hx]

@[simp, grind =] lemma linExpPDFReal_of_nonpos {x : ℝ} (hx : x ≤ 0) (ρ : ℝ) :
    linExpPDFReal ρ x = 0 := by simp [linExpPDFReal_def, not_lt.mpr hx]

@[simp, grind =] lemma linExpPDFReal_of_neg_param {ρ : ℝ} (hρ : ρ < 0) (x : ℝ) :
    linExpPDFReal ρ x = 0 := by simp [linExpPDFReal_def, not_le.mpr hρ]

lemma linExpPDFReal_nonneg (ρ x : ℝ) : 0 ≤ linExpPDFReal ρ x := by
  rw [linExpPDFReal_def]; split_ifs with h <;> [exact mul_nonneg (by linarith [h.1, h.2])
    (Real.exp_nonneg _); exact le_rfl]

/-- `ℝ≥0∞`-valued density of the linear-exponential distribution `LinExp(ρ)`. -/
@[expose] noncomputable def linExpPDF (ρ x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (linExpPDFReal ρ x)

lemma linExpPDF_def (ρ x : ℝ) : linExpPDF ρ x = ENNReal.ofReal (linExpPDFReal ρ x) := rfl

@[simp, grind =] lemma linExpPDF_of_pos {ρ x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 < x) :
    linExpPDF ρ x = ENNReal.ofReal ((ρ + 2 * x) * Real.exp (-x * (ρ + x))) := by
  rw [linExpPDF_def, linExpPDFReal_of_pos hρ hx]

@[simp, grind =] lemma linExpPDF_of_nonpos {x : ℝ} (hx : x ≤ 0) (ρ : ℝ) : linExpPDF ρ x = 0 := by
  rw [linExpPDF_def, linExpPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

@[simp, grind =] lemma linExpPDF_of_neg_param {ρ : ℝ} (hρ : ρ < 0) (x : ℝ) : linExpPDF ρ x = 0 := by
  rw [linExpPDF_def, linExpPDFReal_of_neg_param hρ, ENNReal.ofReal_zero]

/-- Linear-exponential measure `linExpMeasure ρ` on `ℝ`, totalized to `0` for `ρ < 0`. -/
@[expose] noncomputable def linExpMeasure (ρ : ℝ) : Measure ℝ :=
  if 0 ≤ ρ then volume.withDensity (linExpPDF ρ) else 0

lemma linExpMeasure_def (ρ : ℝ) :
    linExpMeasure ρ = if 0 ≤ ρ then volume.withDensity (linExpPDF ρ) else 0 := rfl

@[simp, grind =] lemma linExpMeasure_of_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) :
    linExpMeasure ρ = volume.withDensity (linExpPDF ρ) := ite_eq_left hρ

@[simp, grind =] lemma linExpMeasure_of_neg {ρ : ℝ} (hρ : ρ < 0) :
    linExpMeasure ρ = 0 := ite_eq_right (not_le.mpr hρ)

private lemma hasDerivAt_neg_exp_linExp (ρ z : ℝ) :
    HasDerivAt (fun w ↦ -Real.exp (-w * (ρ + w))) ((ρ + 2 * z) * Real.exp (-z * (ρ + z))) z := by
  have hd : HasDerivAt (fun w ↦ -w * (ρ + w)) (-(ρ + 2 * z)) z :=
    (((hasDerivAt_id z).neg.mul ((hasDerivAt_id z).const_add ρ))).congr_deriv
      (by simp only [Pi.neg_apply, id_eq]; ring); exact hd.exp.neg.congr_deriv (by ring)

private lemma tendsto_neg_exp_linExp_atTop {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (fun w : ℝ ↦ -Real.exp (-w * (ρ + w))) atTop (𝓝 0) := by
  simpa [neg_mul] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_mono' atTop
    ((eventually_ge_atTop (1 : ℝ)).mono fun _ hw ↦ by dsimp only [id_eq]; nlinarith)
    tendsto_id)).neg

private lemma integrable_linExpPDFReal {ρ : ℝ} (hρ : 0 ≤ ρ) : Integrable (linExpPDFReal ρ) := by
  have hcont : Continuous (fun w : ℝ ↦ -Real.exp (-w * (ρ + w))) := by fun_prop
  refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp
    (integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt
      (fun z hz ↦ linExpPDFReal_of_pos hρ hz ▸ hasDerivAt_neg_exp_linExp ρ z)
      (fun z _ ↦ linExpPDFReal_nonneg ρ z) (tendsto_neg_exp_linExp_atTop hρ))
  by_contra hnot; exact hx (linExpPDFReal_of_nonpos (not_lt.mp hnot) ρ)

private lemma integral_linExpPDFReal_Ioi {ρ a : ℝ} (hρ : 0 ≤ ρ) (ha : 0 ≤ a) :
    ∫ z in Ioi a, linExpPDFReal ρ z = Real.exp (-a * (ρ + a)) := by
  have hcont : Continuous (fun w : ℝ ↦ -Real.exp (-w * (ρ + w))) := by fun_prop
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hcont.continuousWithinAt
    (fun z hz ↦ linExpPDFReal_of_pos hρ (ha.trans_lt hz) ▸ hasDerivAt_neg_exp_linExp ρ z)
    (fun z _ ↦ linExpPDFReal_nonneg ρ z) (tendsto_neg_exp_linExp_atTop hρ), zero_sub, neg_neg]

/-- For every `ρ ≥ 0`, `linExpMeasure ρ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_linExpMeasure {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsProbabilityMeasure (linExpMeasure ρ) := by
  constructor; rw [linExpMeasure_of_nonneg hρ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]; simp_rw [linExpPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_linExpPDFReal hρ)
    (ae_of_all _ (linExpPDFReal_nonneg ρ)), ← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioi (0 : ℝ)) (fun z hz ↦ linExpPDFReal_of_nonpos (not_lt.mp hz) ρ),
    integral_linExpPDFReal_Ioi hρ le_rfl]; simp

/-- Every `linExpMeasure ρ` (`ρ : ℝ`) assigns measure zero to singletons. -/
instance nullSingletonClass_linExpMeasure (ρ : ℝ) : NullSingletonClass (linExpMeasure ρ) := by
  rw [linExpMeasure_def]; split_ifs; · infer_instance
  · exact ⟨fun _ ↦ rfl⟩

/-- Closed-form cumulative distribution function of `linExpMeasure ρ` for `ρ ≥ 0`. -/
theorem cdf_linExpMeasure_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (x : ℝ) :
    cdf (linExpMeasure ρ) x = if x ≤ 0 then 0 else 1 - Real.exp (-x * (ρ + x)) := by
  let _ : IsProbabilityMeasure (linExpMeasure ρ) := isProbabilityMeasure_linExpMeasure hρ
  have hmeas_real : ∀ {s : Set ℝ}, MeasurableSet s →
      (linExpMeasure ρ).real s = ∫ z in s, linExpPDFReal ρ z := fun hs ↦ by
    rw [linExpMeasure_of_nonneg hρ, funext (linExpPDF_def ρ)]
    exact TauCeti.Probability.measureReal_withDensity_ofReal
      (ae_of_all _ (linExpPDFReal_nonneg ρ)) hs
      (integrable_linExpPDFReal hρ).integrableOn.aemeasurable
  rw [cdf_eq_real]; split_ifs with hx
  · rw [hmeas_real measurableSet_Iic]; exact integral_eq_zero_of_ae
      ((ae_restrict_mem measurableSet_Iic).mono fun z hz ↦ linExpPDFReal_of_nonpos (hz.trans hx) ρ)
  · rw [← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
      hmeas_real measurableSet_Ioi, integral_linExpPDFReal_Ioi hρ (not_le.mp hx).le]

/-- At `ρ = 0`, `linExpMeasure 0` coincides with `TauCeti.Probability.weibullMeasure 2 1`. -/
theorem linExpMeasure_zero_eq_weibullMeasure :
    linExpMeasure 0 = TauCeti.Probability.weibullMeasure 2 1 := by
  rw [linExpMeasure_of_nonneg le_rfl, TauCeti.Probability.weibullMeasure_def]
  congr 1; ext x; by_cases hx : 0 < x
  · rw [linExpPDF_of_pos le_rfl hx, TauCeti.Probability.weibullPDF_of_pos two_pos one_pos hx]
    congr 1; norm_num [sq]
  · rw [linExpPDF_of_nonpos (not_lt.mp hx), TauCeti.Probability.weibullPDF_of_nonpos (not_lt.mp hx)]

end LinExp

section LimitRegimes

private lemma tendsto_pmf_toProbabilityMeasure {p : ℕ → PMF ℕ} {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (h : ∀ k, Tendsto (fun n ↦ (p n k).toReal) atTop (𝓝 (ν.real {k}))) :
    Tendsto (fun n ↦ (p n).toMeasure.toProbabilityMeasure) atTop (𝓝 ν.toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_tendsto_singleton]; intro k; rw [← NNReal.tendsto_coe]
  simp_rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, Measure.coe_toProbabilityMeasure]
  exact (h k).congr fun n ↦ by
    rw [measureReal_def, (p n).toMeasure_apply_singleton k (measurableSet_singleton k)]

/-- **Regime 1 (zero-surplus mass)**: `(twoColorSurplusPMF (m₁ n) (m₂ n) 0).toReal → 1` when
`m₂ = o(m₁)`. -/
theorem tendsto_twoColorSurplusPMF_zero_toReal {m₁ m₂ : ℕ → ℕ} (hm : ∀ᶠ n in atTop, m₂ n ≤ m₁ n)
    (ho : (fun n ↦ (m₂ n : ℝ)) =o[atTop] (fun n ↦ (m₁ n : ℝ))) :
    Tendsto (fun n ↦ (twoColorSurplusPMF (m₁ n) (m₂ n) 0).toReal) atTop (𝓝 1) := by
  have hdiv1 : Tendsto (fun n ↦ (m₂ n : ℝ) / ((m₁ n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ho.tendsto_div_nhds_zero
      (Eventually.of_forall fun _ ↦ by positivity) (hm.mono fun n hmn ↦ by
        rcases Nat.eq_zero_or_pos (m₁ n) with h0 | hpos; · simp [h0, show m₂ n = 0 by omega]
        · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hpos)
            (by exact_mod_cast Nat.le_succ (m₁ n)))
  exact (by simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv1 :
    Tendsto (fun n ↦ (1 : ℝ) - (m₂ n : ℝ) / ((m₁ n + 1 : ℕ) : ℝ)) atTop (𝓝 1)).congr'
    (hm.mono fun _ hmn ↦ (twoColorSurplusPMF_zero_toReal hmn).symm)

/-- **Regime 1 (`ProbabilityMeasure ℕ`)**: weak convergence to `Measure.dirac 0`. -/
theorem tendsto_twoColorSurplus_dirac_nat {m₁ m₂ : ℕ → ℕ} (hm : ∀ᶠ n in atTop, m₂ n ≤ m₁ n)
    (ho : (fun n ↦ (m₂ n : ℝ)) =o[atTop] (fun n ↦ (m₁ n : ℝ))) :
    Tendsto (fun n ↦ ((twoColorSurplusPMF (m₁ n) (m₂ n)).toMeasure).toProbabilityMeasure)
      atTop (𝓝 ((Measure.dirac 0).toProbabilityMeasure)) := by
  refine tendsto_pmf_toProbabilityMeasure fun k ↦ ?_
  have h0 := tendsto_twoColorSurplusPMF_zero_toReal hm ho
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simpa [measureReal_def] using h0
  · rw [measureReal_def, Measure.dirac_apply' 0 (measurableSet_singleton k)]
    simp only [Set.mem_singleton_iff, hk.ne, not_false_eq_true, Set.indicator_of_notMem,
      ENNReal.toReal_zero]; refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0)
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) (Eventually.of_forall fun n ↦ ?_)
    have hle : ((twoColorSurplusPMF (m₁ n) (m₂ n)).toMeasure).real {k} ≤
        1 - ((twoColorSurplusPMF (m₁ n) (m₂ n)).toMeasure).real {0} := by
      rw [← probReal_compl_eq_one_sub (measurableSet_singleton 0)]
      exact measureReal_mono (Set.singleton_subset_iff.mpr hk.ne')
    simpa [measureReal_def,
      (twoColorSurplusPMF (m₁ n) (m₂ n)).toMeasure_apply_singleton 0 (measurableSet_singleton 0),
      (twoColorSurplusPMF (m₁ n) (m₂ n)).toMeasure_apply_singleton k (measurableSet_singleton k)]
      using hle

/-- **Regime 1 (`ProbabilityMeasure ℝ`)**: weak convergence of real cast to `Measure.dirac 0`. -/
theorem tendsto_twoColorSurplus_dirac_real {m₁ m₂ : ℕ → ℕ} (hm : ∀ᶠ n in atTop, m₂ n ≤ m₁ n)
    (ho : (fun n ↦ (m₂ n : ℝ)) =o[atTop] (fun n ↦ (m₁ n : ℝ))) :
    Tendsto (fun n ↦ (((twoColorSurplusPMF (m₁ n) (m₂ n)).toMeasure.map
      (Nat.cast : ℕ → ℝ))).toProbabilityMeasure)
      atTop (𝓝 ((Measure.dirac (0 : ℝ)).toProbabilityMeasure)) := by
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_twoColorSurplus_dirac_nat hm ho)
    (continuous_of_discreteTopology (f := (Nat.cast : ℕ → ℝ)))
  have hlim : (((Measure.dirac (0 : ℕ)).toProbabilityMeasure).map (Nat.cast : ℕ → ℝ)) =
      (Measure.dirac (0 : ℝ)).toProbabilityMeasure :=
    ProbabilityMeasure.toMeasure_injective (by simp [Measure.map_dirac' Measurable.of_discrete])
  exact hlim ▸ hmap

private lemma tendsto_twoColorSurplus_Ici_geometric {m₁ m₂ : ℕ → ℕ} {ρ : ℝ}
    (hm₁ : Tendsto (fun n ↦ (m₁ n : ℝ)) atTop atTop) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hratio : Tendsto (fun n ↦ (m₂ n : ℝ) / (m₁ n : ℝ)) atTop (𝓝 ρ)) (k : ℕ) :
    Tendsto (fun n ↦ (twoColorSurplusPMF (m₁ n) (m₂ n)).toMeasure.real (Set.Ici k))
      atTop (𝓝 (ρ ^ k)) := by
  have hm₂_top : Tendsto (fun n ↦ (m₂ n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (((hratio.eventually (Ioi_mem_nhds (by linarith : ρ / 2 < ρ))).and
      (hm₁.eventually (eventually_gt_atTop 0))).mono fun _ ⟨h1, h2⟩ ↦ ((lt_div_iff₀ h2).mp h1).le)
      (hm₁.const_mul_atTop (half_pos hρ0))
  have hprod : Tendsto (fun n ↦ ∏ j ∈ Finset.range k,
      ((m₂ n : ℝ) / (m₁ n : ℝ) - (j : ℝ) / (m₁ n : ℝ)) /
        (1 + ((1 + j : ℕ) : ℝ) / (m₁ n : ℝ))) atTop (𝓝 (ρ ^ k)) := by
    induction k with
    | zero => simp
    | succ r ih => simp_rw [Finset.prod_range_succ, pow_succ]
                   rw [show ρ ^ r * ρ = ρ ^ r * ((ρ - 0) / (1 + 0)) by ring]
                   exact ih.mul ((hratio.sub ((tendsto_const_nhds (x := (r : ℝ))).div_atTop
                     hm₁)).div ((tendsto_const_nhds (x := (1 : ℝ))).add
                       ((tendsto_const_nhds (x := ((1 + r : ℕ) : ℝ))).div_atTop hm₁)) (by norm_num))
  refine hprod.congr' ?_
  filter_upwards [hratio.eventually (Iio_mem_nhds hρ1), hm₁.eventually (eventually_gt_atTop 0),
    hm₂_top.eventually (eventually_ge_atTop (k : ℝ))] with n h1 hm1_pos h3
  have hmn : m₂ n ≤ m₁ n := Nat.cast_le.mp ((div_lt_one hm1_pos).mp h1).le
  rw [twoColorSurplusPMF_measureReal_Ici_eq_prod
      (by rw [min_eq_right hmn]; exact Nat.cast_le.mp h3), min_eq_right hmn, max_eq_left hmn]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Nat.cast_sub ((Finset.mem_range.mp hj).le.trans (Nat.cast_le.mp h3))]
  have hm1_ne : (m₁ n : ℝ) ≠ 0 := hm1_pos.ne'; push_cast; field_simp [hm1_ne]; ring

/-- **Regime 2 (pointwise geometric limit)**: `(twoColorSurplusPMF (m₁ n) (m₂ n) k).toReal`
tends to `(1 - ρ) * ρ ^ k` when `m₁ n → ∞` and `m₂ n / m₁ n → ρ ∈ (0, 1)`. -/
theorem tendsto_twoColorSurplusPMF_apply_toReal_geometric {m₁ m₂ : ℕ → ℕ} {ρ : ℝ}
    (hm₁ : Tendsto (fun n ↦ (m₁ n : ℝ)) atTop atTop) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hratio : Tendsto (fun n ↦ (m₂ n : ℝ) / (m₁ n : ℝ)) atTop (𝓝 ρ)) (k : ℕ) :
    Tendsto (fun n ↦ (twoColorSurplusPMF (m₁ n) (m₂ n) k).toReal) atTop (𝓝 ((1 - ρ) * ρ ^ k)) := by
  have hsub : Tendsto (fun n ↦ (twoColorSurplusPMF (m₁ n) (m₂ n)).toMeasure.real (Set.Ici k) -
      (twoColorSurplusPMF (m₁ n) (m₂ n)).toMeasure.real (Set.Ici (k + 1)))
      atTop (𝓝 ((1 - ρ) * ρ ^ k)) := by rw [show (1 - ρ) * ρ ^ k = ρ ^ k - ρ ^ (k + 1) by ring]
                                        exact (tendsto_twoColorSurplus_Ici_geometric hm₁ hρ0 hρ1
                                          hratio k).sub (tendsto_twoColorSurplus_Ici_geometric hm₁
                                            hρ0 hρ1 hratio (k + 1))
  exact hsub.congr fun _ ↦ by rw [twoColorSurplusPMF_measureReal_Ici,
    twoColorSurplusPMF_measureReal_Ici, twoColorSurplusPMF_apply_toReal, add_assoc, sub_div]

/-- **Regime 2 (`ProbabilityMeasure ℕ`)**: weak convergence to `geometricMeasure (1 - ρ)`. -/
theorem tendsto_twoColorSurplus_geometricMeasure {m₁ m₂ : ℕ → ℕ} {ρ : ℝ}
    (hm₁ : Tendsto (fun n ↦ (m₁ n : ℝ)) atTop atTop) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hratio : Tendsto (fun n ↦ (m₂ n : ℝ) / (m₁ n : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun n ↦ ((twoColorSurplusPMF (m₁ n) (m₂ n)).toMeasure).toProbabilityMeasure)
      atTop (𝓝 ((geometricMeasure ⟨1 - ρ, ⟨by linarith, by linarith⟩⟩).toProbabilityMeasure)) := by
  let p : unitInterval := ⟨1 - ρ, ⟨by linarith, by linarith⟩⟩
  have hp : p ≠ 0 := fun h ↦ by have hv : (1 - ρ : ℝ) = 0 := congrArg Subtype.val h; linarith
  refine tendsto_pmf_toProbabilityMeasure fun k ↦ ?_
  rw [geometricMeasure_real_singleton hp k, show (1 - (p : ℝ)) ^ k * (p : ℝ) = (1 - ρ) * ρ ^ k by
    change (1 - (1 - ρ)) ^ k * (1 - ρ) = (1 - ρ) * ρ ^ k; ring]
  exact tendsto_twoColorSurplusPMF_apply_toReal_geometric hm₁ hρ0 hρ1 hratio k

/-- **Regime 2 (`ProbabilityMeasure ℝ`)**: weak convergence of the real cast to
`geometricMeasure (1 - ρ)`. -/
theorem tendsto_twoColorSurplus_geometricMeasure_real {m₁ m₂ : ℕ → ℕ} {ρ : ℝ}
    (hm₁ : Tendsto (fun n ↦ (m₁ n : ℝ)) atTop atTop) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hratio : Tendsto (fun n ↦ (m₂ n : ℝ) / (m₁ n : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun n ↦ (((twoColorSurplusPMF (m₁ n) (m₂ n)).toMeasure.map
      (Nat.cast : ℕ → ℝ))).toProbabilityMeasure)
      atTop (𝓝 (((geometricMeasure ⟨1 - ρ, ⟨by linarith, by linarith⟩⟩).map
        (Nat.cast : ℕ → ℝ)).toProbabilityMeasure)) :=
  ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
    (tendsto_twoColorSurplus_geometricMeasure hm₁ hρ0 hρ1 hratio)
    (continuous_of_discreteTopology (f := (Nat.cast : ℕ → ℝ)))

private lemma sum_range_lin (d k : ℕ) : ∑ j ∈ Finset.range k, (d + 1 + 2 * j) = k * (d + k) := by
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private lemma surplus_Ici_exp_bounds {m₁ m₂ k : ℕ} (hm₁ : 0 < m₁) (hm : m₂ ≤ m₁) (hk : k ≤ m₂)
    (ht : ((m₁ - m₂ + 1 + 2 * k : ℕ) : ℝ) ≤ ((m₁ + 1 : ℕ) : ℝ) / 2) :
    Real.exp (-(((k * (m₁ - m₂ + k) : ℕ) : ℝ) / m₁) -
        (((m₁ - m₂ + 1 + 2 * k : ℕ) : ℝ) / m₁) * (((k * (m₁ - m₂ + k) : ℕ) : ℝ) / m₁)) ≤
      (twoColorSurplusPMF m₁ m₂).toMeasure.real (Set.Ici k) ∧
    (twoColorSurplusPMF m₁ m₂).toMeasure.real (Set.Ici k) ≤
      Real.exp (-(((k * (m₁ - m₂ + k) : ℕ) : ℝ) / ((m₁ + k : ℕ) : ℝ))) := by
  obtain ⟨hlow, hup⟩ := log_twoColorSurplusPMF_measureReal_Ici_bounds hm hk ht
  have hm1R : (0 : ℝ) < m₁ := Nat.cast_pos.mpr hm₁
  have hS_up : ∑ j ∈ Finset.range k, ((m₁ - m₂ + 1 + 2 * j : ℕ) : ℝ) / ((m₁ + 1 + j : ℕ) : ℝ) ≤
      ((k * (m₁ - m₂ + k) : ℕ) : ℝ) / m₁ := by
    rw [← sum_range_lin (m₁ - m₂) k, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun j _ ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm1R
      (by exact_mod_cast (by omega : m₁ ≤ m₁ + 1 + j))
  have hS_low : ((k * (m₁ - m₂ + k) : ℕ) : ℝ) / ((m₁ + k : ℕ) : ℝ) ≤
      ∑ j ∈ Finset.range k, ((m₁ - m₂ + 1 + 2 * j : ℕ) : ℝ) / ((m₁ + 1 + j : ℕ) : ℝ) := by
    rw [← sum_range_lin (m₁ - m₂) k, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun j hj ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (by have := Finset.mem_range.mp hj; exact_mod_cast (by omega))
  have hQ_up : ∑ j ∈ Finset.range k,
        (((m₁ - m₂ + 1 + 2 * j : ℕ) : ℝ) / ((m₁ + 1 + j : ℕ) : ℝ)) ^ 2 ≤
      (((m₁ - m₂ + 1 + 2 * k : ℕ) : ℝ) / m₁) * (((k * (m₁ - m₂ + k) : ℕ) : ℝ) / m₁) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hS_up (by positivity))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have := Finset.mem_range.mp hj; rw [sq]
    exact mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
      (by exact_mod_cast (by omega : m₁ - m₂ + 1 + 2 * j ≤ m₁ - m₂ + 1 + 2 * k))
      (by positivity)).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hm1R
        (by exact_mod_cast (by omega : m₁ ≤ m₁ + 1 + j)))) (by positivity)
  have hpos : 0 < (twoColorSurplusPMF m₁ m₂).toMeasure.real (Set.Ici k) := by
    rw [twoColorSurplusPMF_measureReal_Ici]
    have : 0 < (m₁ + m₂).choose (max m₁ m₂ + k) := Nat.choose_pos (by omega)
    have : 0 < (m₁ + m₂).choose (max m₁ m₂) := Nat.choose_pos (by omega); positivity
  rw [← Real.exp_log hpos]
  exact ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

private lemma tendsto_floor_add_one_mul {s : ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hs_pos : ∀ᶠ n in atTop, 0 < s n) (hs_zero : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((⌊x / s n⌋₊ + 1 : ℕ) : ℝ) * s n) atTop (𝓝 x) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using (tendsto_const_nhds (x := x)).add hs_zero)
    (hs_pos.mono fun n hsn ↦ ((div_lt_iff₀ hsn).mp
      (by push_cast; exact Nat.lt_floor_add_one (x / s n))).le) (hs_pos.mono fun n hsn ↦ by
        have := (le_div_iff₀ hsn).mp (Nat.floor_le (div_nonneg hx hsn.le)); push_cast; linarith)

private lemma tendsto_rescaled_twoColorSurplus {m₁ m₂ : ℕ → ℕ} {s : ℕ → ℝ} {g : ℝ → ℝ}
    (μlim : ProbabilityMeasure ℝ) [NullSingletonClass (μlim : Measure ℝ)]
    (hcdf : ∀ x : ℝ, cdf (μlim : Measure ℝ) x = if x ≤ 0 then 0 else 1 - Real.exp (-g x))
    (hg0 : g 0 = 0) (hm : ∀ᶠ n in atTop, m₂ n ≤ m₁ n)
    (hm₁ : Tendsto (fun n ↦ (m₁ n : ℝ)) atTop atTop)
    (hs_nn : ∀ n, 0 ≤ s n) (hs_pos : ∀ᶠ n in atTop, 0 < s n)
    (hK_div : ∀ x ≥ 0, Tendsto (fun n ↦ ((⌊x / s n⌋₊ + 1 : ℕ) : ℝ) / (m₁ n : ℝ)) atTop (𝓝 0))
    (hd_div : Tendsto (fun n ↦ ((m₁ n - m₂ n : ℕ) : ℝ) / (m₁ n : ℝ)) atTop (𝓝 0))
    (hprod_lim : ∀ x ≥ 0, Tendsto (fun n ↦ (((⌊x / s n⌋₊ + 1) * ((m₁ n - m₂ n) +
      (⌊x / s n⌋₊ + 1)) : ℕ) : ℝ) / (m₁ n : ℝ)) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ (((twoColorSurplusPMF (m₁ n) (m₂ n)).toMeasure.map
      (fun k : ℕ ↦ s n * (k : ℝ)))).toProbabilityMeasure) atTop (𝓝 μlim) := by
  rw [ProbabilityMeasure.tendsto_iff_tendsto_cdf (μ := μlim)]; intro x
  simp only [Measure.coe_toProbabilityMeasure, hcdf x]; by_cases hx_neg : x < 0
  · rw [ite_eq_left hx_neg.le]; refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun n ↦ Eq.symm ?_
    rw [Measure.cdf_map _ _ Measurable.of_discrete.aemeasurable,
      show ((fun k : ℕ ↦ s n * (k : ℝ)) ⁻¹' Iic x) = ∅ by
        ext k; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact hx_neg.trans_le (mul_nonneg (hs_nn n) (Nat.cast_nonneg k)), measureReal_empty]
  · have hx : 0 ≤ x := not_lt.mp hx_neg
    rw [show (if x ≤ 0 then (0 : ℝ) else 1 - Real.exp (-g x)) = 1 - Real.exp (-g x) by
      split_ifs with hxle; · simp [le_antisymm hxle hx, hg0]
      · rfl]
    let K : ℕ → ℕ := fun n ↦ ⌊x / s n⌋₊ + 1; let d : ℕ → ℕ := fun n ↦ m₁ n - m₂ n
    have hm₁_pos : ∀ᶠ n in atTop, 0 < m₁ n :=
      (hm₁.eventually (eventually_gt_atTop 0)).mono fun _ hn ↦ Nat.cast_pos.mp hn
    have htop_ratio : Tendsto (fun n ↦ ((d n + 1 + 2 * K n : ℕ) : ℝ) / (m₁ n : ℝ)) atTop (𝓝 0) :=
      (by rw [show (0 : ℝ) = 0 + 0 + 2 * 0 by ring]
          exact (hd_div.add (tendsto_const_nhds.div_atTop hm₁)).add ((hK_div x hx).const_mul 2) :
        Tendsto (fun n ↦ (d n : ℝ) / (m₁ n : ℝ) + 1 / (m₁ n : ℝ) + 2 * ((K n : ℝ) / (m₁ n : ℝ)))
          atTop (𝓝 0)).congr fun n ↦ by dsimp only [K, d]; push_cast; ring
    have hev_cond : ∀ᶠ n in atTop, 0 < m₁ n ∧ m₂ n ≤ m₁ n ∧ K n ≤ m₂ n ∧
        ((d n + 1 + 2 * K n : ℕ) : ℝ) ≤ ((m₁ n + 1 : ℕ) : ℝ) / 2 := by
      have hkd_lim : Tendsto (fun n ↦ (K n : ℝ) / (m₁ n : ℝ) + (d n : ℝ) / (m₁ n : ℝ))
          atTop (𝓝 0) := by rw [show (0 : ℝ) = 0 + 0 by ring]; exact (hK_div x hx).add hd_div
      filter_upwards [hm₁_pos, hm, hkd_lim.eventually (Iio_mem_nhds one_pos),
        htop_ratio.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hm1p hmn hkd hh
      have hm1R : (0 : ℝ) < (m₁ n : ℝ) := Nat.cast_pos.mpr hm1p
      have hkdN : K n + (m₁ n - m₂ n) < m₁ n := by
        exact_mod_cast (by rwa [← add_div, div_lt_one hm1R] at hkd : (K n : ℝ) + (d n : ℝ) < m₁ n)
      have hhR := (div_lt_iff₀ hm1R).mp hh
      have hm1_le : (m₁ n : ℝ) ≤ ((m₁ n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (m₁ n)
      exact ⟨hm1p, hmn, by omega, by linarith⟩
    have hup_lim : Tendsto (fun n ↦ -(((K n * (d n + K n) : ℕ) : ℝ) / ((m₁ n + K n : ℕ) : ℝ)))
        atTop (𝓝 (-g x)) := by
      have hdiv : Tendsto (fun n ↦ (((K n * (d n + K n) : ℕ) : ℝ) / (m₁ n : ℝ)) /
          (1 + (K n : ℝ) / (m₁ n : ℝ))) atTop (𝓝 (g x)) := by
        rw [show g x = g x / (1 + 0) by ring]
        exact (hprod_lim x hx).div (tendsto_const_nhds.add (hK_div x hx)) (by norm_num)
      refine hdiv.neg.congr' (hm₁_pos.mono fun n hm1p ↦ ?_)
      have hm1R : (0 : ℝ) < (m₁ n : ℝ) := Nat.cast_pos.mpr hm1p
      dsimp only [K, d]; rw [Nat.cast_add]; field_simp [hm1R.ne']; push_cast; ring
    have hsurv_lim : Tendsto (fun n ↦ (twoColorSurplusPMF (m₁ n) (m₂ n)).toMeasure.real
        (Set.Ici (K n))) atTop (𝓝 (Real.exp (-g x))) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((Real.continuous_exp.tendsto (-g x)).comp (by rw [show -g x = -g x - 0 * g x by ring]
                                                     exact (hprod_lim x hx).neg.sub
                                                       (htop_ratio.mul (hprod_lim x hx))))
      ((Real.continuous_exp.tendsto (-g x)).comp hup_lim)
      (hev_cond.mono fun _ ⟨hm1p, hmn, hKm, ht⟩ ↦ (surplus_Ici_exp_bounds hm1p hmn hKm ht).1)
      (hev_cond.mono fun _ ⟨hm1p, hmn, hKm, ht⟩ ↦ (surplus_Ici_exp_bounds hm1p hmn hKm ht).2)
    refine ((tendsto_const_nhds (x := (1 : ℝ))).sub hsurv_lim).congr' (hs_pos.mono fun n hsn ↦ ?_)
    dsimp only; rw [Measure.cdf_map _ _ Measurable.of_discrete.aemeasurable,
      show ((fun k : ℕ ↦ s n * (k : ℝ)) ⁻¹' Iic x) = (Set.Ici (K n))ᶜ by
        ext k; simp only [mem_preimage, mem_Iic, mem_compl_iff, mem_Ici, K, not_le, Nat.lt_succ_iff]
        rw [mul_comm, ← le_div_iff₀ hsn, Nat.le_floor_iff (div_nonneg hx hsn.le)],
      probReal_compl_eq_one_sub MeasurableSet.of_discrete]

/-- **Regime 3 (exponential limit)**: if `m₂ n ≤ m₁ n` eventually, `m₁ n → ∞`,
`m₁ = o((m₁ - m₂)²)`, and `m₁ - m₂ = o(m₁)`, then pushing forward `twoColorSurplusPMF (m₁ n) (m₂ n)`
by `k ↦ ((m₁ n - m₂ n) / m₁ n) * k` converges weakly in `ProbabilityMeasure ℝ` to `expMeasure 1`. -/
theorem tendsto_twoColorSurplus_expMeasure {m₁ m₂ : ℕ → ℕ} (hm : ∀ᶠ n in atTop, m₂ n ≤ m₁ n)
    (hm₁ : Tendsto (fun n ↦ (m₁ n : ℝ)) atTop atTop)
    (hsq : (fun n ↦ (m₁ n : ℝ)) =o[atTop] (fun n ↦ ((m₁ n - m₂ n : ℕ) : ℝ) ^ 2))
    (ho : (fun n ↦ ((m₁ n - m₂ n : ℕ) : ℝ)) =o[atTop] (fun n ↦ (m₁ n : ℝ))) :
    Tendsto (fun n ↦ (((twoColorSurplusPMF (m₁ n) (m₂ n)).toMeasure.map
      (fun k : ℕ ↦ (((m₁ n - m₂ n : ℕ) : ℝ) / (m₁ n : ℝ)) * (k : ℝ)))).toProbabilityMeasure)
      atTop (𝓝 ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩) := by
  let μlim : ProbabilityMeasure ℝ := ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩
  have : NullSingletonClass (μlim : Measure ℝ) :=
    TauCeti.Probability.nullSingletonClass_expMeasure 1
  let d : ℕ → ℕ := fun n ↦ m₁ n - m₂ n; let s : ℕ → ℝ := fun n ↦ (d n : ℝ) / (m₁ n : ℝ)
  have hd_sq_top : Tendsto (fun n ↦ (d n : ℝ) ^ 2) atTop atTop :=
    tendsto_atTop_mono' atTop ((hsq.bound one_pos).mono fun _ hn ↦ by
      simpa [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)] using hn)
      hm₁
  have hd_top : Tendsto (fun n ↦ (d n : ℝ)) atTop atTop := tendsto_atTop.mpr fun b ↦
    (tendsto_atTop.mp hd_sq_top ((max b 0) ^ 2)).mono fun n _ ↦ (le_max_left b 0).trans
      (by nlinarith [le_max_right b 0, (Nat.cast_nonneg (d n) : (0 : ℝ) ≤ (d n : ℝ))])
  have hs_pos : ∀ᶠ n in atTop, 0 < s n := ((hd_top.eventually (eventually_gt_atTop 0)).and
    (hm₁.eventually (eventually_gt_atTop 0))).mono fun _ ⟨hdn, hm1n⟩ ↦ div_pos hdn hm1n
  have hs_zero : Tendsto s atTop (𝓝 0) := ho.tendsto_div_nhds_zero
  refine tendsto_rescaled_twoColorSurplus (g := id) μlim (fun x ↦ ?_) rfl hm hm₁
    (fun _ ↦ by positivity) hs_pos (fun x hx ↦ ?_) hs_zero (fun x hx ↦ ?_)
  · simp only [μlim, ProbabilityMeasure.coe_mk, cdf_expMeasure_eq one_pos x, one_mul, id_eq]
    split_ifs with h1 h2 <;> [simp [le_antisymm h2 h1]; rfl; rfl; linarith]
  · exact ((tendsto_floor_add_one_mul hx hs_pos hs_zero).div_atTop hd_top).congr'
      ((hd_top.eventually (eventually_gt_atTop 0)).mono fun n hdp ↦ by
        have hdn : ((m₁ n - m₂ n : ℕ) : ℝ) ≠ 0 := hdp.ne'
        dsimp only [s, d]; rw [mul_div_assoc, div_right_comm, div_self hdn, mul_one_div])
  · have hKs := tendsto_floor_add_one_mul hx hs_pos hs_zero
    have hK_sq : Tendsto (fun n ↦ ((⌊x / s n⌋₊ + 1 : ℕ) : ℝ) ^ 2 / (m₁ n : ℝ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n ↦ (((⌊x / s n⌋₊ + 1 : ℕ) : ℝ) * s n) ^ 2 *
          ((m₁ n : ℝ) / (d n : ℝ) ^ 2)) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hKs.pow 2).mul hsq.tendsto_div_nhds_zero
      exact h0.congr' (((hd_top.eventually (eventually_gt_atTop 0)).and
        (hm₁.eventually (eventually_gt_atTop 0))).mono fun n ⟨hdp, hm1p⟩ ↦ by
        have hdn : ((m₁ n - m₂ n : ℕ) : ℝ) ≠ 0 := hdp.ne'
        dsimp only [s, d]; field_simp [hdn, hm1p.ne'])
    have hsum : Tendsto (fun n ↦ ((⌊x / s n⌋₊ + 1 : ℕ) : ℝ) * s n +
        ((⌊x / s n⌋₊ + 1 : ℕ) : ℝ) ^ 2 / (m₁ n : ℝ)) atTop (𝓝 (id x)) := by
      simpa only [add_zero, id_eq] using hKs.add hK_sq
    exact hsum.congr' ((hm₁.eventually (eventually_gt_atTop 0)).mono fun n hm1p ↦ by
      dsimp only [d, s]; push_cast; field_simp [hm1p.ne'])

/-- **Sharpness counterexample for Regime 3**: `m₁ n = n + 1`, `m₂ n = 0` satisfies `m₁ = o(Δ²)`
without `Δ = o(m₁)` and yields `Measure.dirac 0 ≠ expMeasure 1`. -/
theorem twoColorSurplus_counterexample_not_expMeasure :
    (∀ n : ℕ, (0 : ℕ) ≤ n + 1) ∧ Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop ∧
    ((fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) =o[atTop] (fun n : ℕ ↦ ((n + 1 - 0 : ℕ) : ℝ) ^ 2)) ∧
    ¬ ((fun n : ℕ ↦ ((n + 1 - 0 : ℕ) : ℝ)) =o[atTop] (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))) ∧
    (∀ n : ℕ, (twoColorSurplusPMF (n + 1) 0).toMeasure.map
      (fun k : ℕ ↦ (((n + 1 - 0 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * (k : ℝ)) =
        Measure.dirac (0 : ℝ)) ∧ Measure.dirac (0 : ℝ) ≠ expMeasure 1 ∧
    ¬ Tendsto (fun n : ℕ ↦ (((twoColorSurplusPMF (n + 1) 0).toMeasure.map (fun k : ℕ ↦
        (((n + 1 - 0 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * (k : ℝ)))).toProbabilityMeasure)
      atTop (𝓝 ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩) := by
  have hm1_top : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop := by
    simpa [Nat.cast_add, Nat.cast_one] using
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hsq : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) =o[atTop] (fun n : ℕ ↦ ((n + 1 - 0 : ℕ) : ℝ) ^ 2) :=
    Asymptotics.isLittleO_of_tendsto
      (fun _ hn ↦ by simp only [Nat.sub_zero] at hn; exact absurd hn (by positivity))
      (((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hm1_top).congr fun n ↦ by
        have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        simp only [Nat.sub_zero]; field_simp [hne])
  have hnot_o : ¬ ((fun n : ℕ ↦ ((n + 1 - 0 : ℕ) : ℝ)) =o[atTop]
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ))) := fun ho ↦
    zero_ne_one (tendsto_nhds_unique ho.tendsto_div_nhds_zero
      ((tendsto_const_nhds (x := (1 : ℝ))).congr fun _ ↦ by
        simp only [Nat.sub_zero]; exact (div_self (by positivity)).symm))
  have hpmf_pure : ∀ n : ℕ, twoColorSurplusPMF (n + 1) 0 = PMF.pure 0 := fun n ↦
    pmf_eq_of_measureReal_Ici fun r ↦ by
      rw [twoColorSurplusPMF_measureReal_Ici]
      rcases r with _ | r <;> simp [measureReal_def, Nat.choose_eq_zero_of_lt]
  have hmap_dirac : ∀ n : ℕ, (twoColorSurplusPMF (n + 1) 0).toMeasure.map
      (fun k : ℕ ↦ (((n + 1 - 0 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * (k : ℝ)) =
        Measure.dirac (0 : ℝ) := fun n ↦ by
    rw [hpmf_pure n, PMF.toMeasure_pure, Measure.map_dirac' Measurable.of_discrete]; simp
  have hne_exp : Measure.dirac (0 : ℝ) ≠ expMeasure 1 := fun heq ↦ by
    have h1 : Measure.dirac (0 : ℝ) {(0 : ℝ)} = 1 := by simp
    rw [heq, (measure_singleton (0 : ℝ) : expMeasure 1 {(0 : ℝ)} = 0)] at h1; exact zero_ne_one h1
  refine ⟨fun _ ↦ Nat.zero_le _, hm1_top, hsq, hnot_o, hmap_dirac, hne_exp, fun htend ↦ ?_⟩
  rw [show (fun n : ℕ ↦ (((twoColorSurplusPMF (n + 1) 0).toMeasure.map (fun k : ℕ ↦
      (((n + 1 - 0 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * (k : ℝ)))).toProbabilityMeasure) =
      fun _ : ℕ ↦ (Measure.dirac (0 : ℝ)).toProbabilityMeasure from
    funext fun n ↦ ProbabilityMeasure.toMeasure_injective (hmap_dirac n)] at htend
  exact hne_exp (congrArg ProbabilityMeasure.toMeasure
    (tendsto_nhds_unique tendsto_const_nhds htend))

/-- **Regime 4 (linear-exponential limit)**: if `m₂ n ≤ m₁ n` eventually, `m₁ n → ∞`, `0 ≤ ρ`
(in particular `0 < ρ`), and `(m₁ n - m₂ n) / √(m₁ n) → ρ`, then pushing forward
`twoColorSurplusPMF (m₁ n) (m₂ n)` by `k ↦ k / √(m₁ n)` converges weakly in `ProbabilityMeasure ℝ`
to `linExpMeasure ρ`. -/
theorem tendsto_twoColorSurplus_linExpMeasure {m₁ m₂ : ℕ → ℕ} {ρ : ℝ}
    (hm : ∀ᶠ n in atTop, m₂ n ≤ m₁ n) (hm₁ : Tendsto (fun n ↦ (m₁ n : ℝ)) atTop atTop)
    (hρ : 0 ≤ ρ) (hratio : Tendsto (fun n ↦ ((m₁ n - m₂ n : ℕ) : ℝ) / √(m₁ n : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun n ↦ (((twoColorSurplusPMF (m₁ n) (m₂ n)).toMeasure.map
      (fun k : ℕ ↦ (k : ℝ) / √(m₁ n : ℝ)))).toProbabilityMeasure)
      atTop (𝓝 ⟨linExpMeasure ρ, isProbabilityMeasure_linExpMeasure hρ⟩) := by
  let μlim : ProbabilityMeasure ℝ := ⟨linExpMeasure ρ, isProbabilityMeasure_linExpMeasure hρ⟩
  have : NullSingletonClass (μlim : Measure ℝ) := nullSingletonClass_linExpMeasure ρ
  let s : ℕ → ℝ := fun n ↦ 1 / √(m₁ n : ℝ)
  simp_rw [show ∀ n : ℕ, (fun k : ℕ ↦ (k : ℝ) / √(m₁ n : ℝ)) = fun k : ℕ ↦ s n * (k : ℝ) from
    fun _ ↦ funext fun _ ↦ by dsimp [s]; ring]
  have hsqrt_top : Tendsto (fun n ↦ √(m₁ n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hm₁
  have hs_pos : ∀ᶠ n in atTop, 0 < s n :=
    (hsqrt_top.eventually (eventually_gt_atTop 0)).mono fun _ hn ↦ one_div_pos.mpr hn
  have hK_sqrt : ∀ x ≥ 0, Tendsto (fun n ↦ ((⌊x / s n⌋₊ + 1 : ℕ) : ℝ) / √(m₁ n : ℝ)) atTop (𝓝 x) :=
    fun x hx0 ↦ (tendsto_floor_add_one_mul hx0 hs_pos
      (tendsto_const_nhds.div_atTop hsqrt_top)).congr fun _ ↦ by dsimp [s]; ring
  refine tendsto_rescaled_twoColorSurplus (g := fun x ↦ x * (ρ + x)) μlim
    (fun x ↦ by simp only [μlim, ProbabilityMeasure.coe_mk, cdf_linExpMeasure_eq hρ x, neg_mul])
    (by ring) hm hm₁ (fun _ ↦ by positivity) hs_pos
    (fun x hx0 ↦ ((hK_sqrt x hx0).div_atTop hsqrt_top).congr'
      ((hm₁.eventually (eventually_gt_atTop 0)).mono fun n hm1p ↦ by
        rw [div_div, Real.mul_self_sqrt hm1p.le]))
    ((hratio.div_atTop hsqrt_top).congr' ((hm₁.eventually (eventually_gt_atTop 0)).mono
      fun n hm1p ↦ by rw [div_div, Real.mul_self_sqrt hm1p.le]))
    (fun x hx0 ↦ ((hK_sqrt x hx0).mul (hratio.add (hK_sqrt x hx0))).congr'
      ((hm₁.eventually (eventually_gt_atTop 0)).mono fun n hm1p ↦ by
        rw [← add_div, div_mul_div_comm, Real.mul_self_sqrt hm1p.le]; push_cast; ring))

/-- **Regime 5 (Rayleigh limit via `linExpMeasure 0`)**: weak convergence under `k ↦ k / √(m₁ n)`
to `linExpMeasure 0` when `m₁ - m₂ = o(√m₁)`. -/
theorem tendsto_twoColorSurplus_linExpMeasure_zero {m₁ m₂ : ℕ → ℕ}
    (hm : ∀ᶠ n in atTop, m₂ n ≤ m₁ n) (hm₁ : Tendsto (fun n ↦ (m₁ n : ℝ)) atTop atTop)
    (ho : (fun n ↦ ((m₁ n - m₂ n : ℕ) : ℝ)) =o[atTop] (fun n ↦ √(m₁ n : ℝ))) :
    Tendsto (fun n ↦ (((twoColorSurplusPMF (m₁ n) (m₂ n)).toMeasure.map
      (fun k : ℕ ↦ (k : ℝ) / √(m₁ n : ℝ)))).toProbabilityMeasure)
      atTop (𝓝 ⟨linExpMeasure 0, isProbabilityMeasure_linExpMeasure le_rfl⟩) :=
  tendsto_twoColorSurplus_linExpMeasure hm hm₁ le_rfl ho.tendsto_div_nhds_zero

/-- **Regime 5 (Rayleigh limit via `TauCeti.Probability.weibullMeasure 2 1`)**: weak convergence
under `k ↦ k / √(m₁ n)` to `TauCeti.Probability.weibullMeasure 2 1` when `m₁ - m₂ = o(√m₁)`. -/
theorem tendsto_twoColorSurplus_weibullMeasure {m₁ m₂ : ℕ → ℕ}
    (hm : ∀ᶠ n in atTop, m₂ n ≤ m₁ n) (hm₁ : Tendsto (fun n ↦ (m₁ n : ℝ)) atTop atTop)
    (ho : (fun n ↦ ((m₁ n - m₂ n : ℕ) : ℝ)) =o[atTop] (fun n ↦ √(m₁ n : ℝ))) :
    Tendsto (fun n ↦ (((twoColorSurplusPMF (m₁ n) (m₂ n)).toMeasure.map
      (fun k : ℕ ↦ (k : ℝ) / √(m₁ n : ℝ)))).toProbabilityMeasure)
      atTop (𝓝 ⟨TauCeti.Probability.weibullMeasure 2 1,
        TauCeti.Probability.isProbabilityMeasure_weibullMeasure two_pos one_pos⟩) := by
  have heq : (⟨linExpMeasure 0, isProbabilityMeasure_linExpMeasure le_rfl⟩ :
      ProbabilityMeasure ℝ) = ⟨TauCeti.Probability.weibullMeasure 2 1,
        TauCeti.Probability.isProbabilityMeasure_weibullMeasure two_pos one_pos⟩ :=
    ProbabilityMeasure.toMeasure_injective linExpMeasure_zero_eq_weibullMeasure
  exact heq ▸ tendsto_twoColorSurplus_linExpMeasure_zero hm hm₁ ho

end LimitRegimes

end PaperLib.ProbabilityTheory
