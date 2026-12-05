/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.BuchiAutomaton
public import Mathlib.Computability.DFA

import PaperLib.Combinatorics.Ramsey.InfiniteRamsey
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Find

/-!
# Büchi Complementation, Boolean Closure, and Ultimately Periodic Equivalence

This module formalizes Büchi's closure and equivalence theorems for nondeterministic Büchi
automata (`NBA`) over infinite words `ℕ → α` on arbitrary alphabets `α : Type u` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **State-space reindexing and toggle-product intersection**: Language invariance under
   state-space equivalences (`reindexNBA`, `language_reindexNBA`, `isBuchiRecognizable_of_finite`)
   and the two-phase toggle-product automaton (`toggleProd`, `language_toggleProd`,
   `isBuchiRecognizable_inter`).
2. **Büchi congruence and ω-powers**: Accepting-passage runs (`HasAcceptingFiniteRun`),
   concatenation calculus (`hasAcceptingFiniteRun_append_iff`), Büchi's two-sided finite-index
   congruence (`BuchiCongruent`, `BuchiQuotient`, `buchiCongruent_append`, `finite_buchiQuotient`),
   prefix–ω-power products (`omegaPowerProd`), and direct NBA realization of
   `D₁.accepts · (D₂.accepts \ {[]})^ω` (`omegaProdNBA`, `language_omegaProdNBA`,
   `isBuchiRecognizable_omegaPowerProd_buchiClass`).
3. **Ramsey cover, saturation, and complementation**: Infinite Ramsey cover of `ℕ → α` by
   congruence products (`iUnion_omegaPowerProd_buchiClass_eq_univ`), saturation
   (`omegaPowerProd_buchiClass_subset_of_nonempty_inter`), closure under complementation
   (`isBuchiRecognizable_compl`), and full Boolean-algebra closure (`isBuchiRecognizable_empty`,
   `isBuchiRecognizable_univ`, `isBuchiRecognizable_sdiff`).
4. **Ultimately periodic equivalence**: Stem–period lasso words (`lassoWord`,
   `IsUltimatelyPeriodic`, `isUltimatelyPeriodic_iff_exists_period`), lasso acceptance
   (`lassoWord_mem_language_of_hasFiniteRun`), existence of an ultimately periodic word in every
   nonempty regular ω-language (`exists_lassoWord_mem_of_isBuchiRecognizable_nonempty`), and
   Büchi's ultimately periodic equivalence theorem (`eq_of_isBuchiRecognizable_agree_on_lasso`).

## Main definitions

* `PaperLib.Computability.Automata.subword`: Finite subword `w[i..j)` of an infinite word.
* `PaperLib.Computability.Automata.reindexNBA`: State-space reindexing of an `NBA`.
* `PaperLib.Computability.Automata.toggleFlag`, `PaperLib.Computability.Automata.toggleProd`:
  Two-phase toggle-product NBA for intersection.
* `PaperLib.Computability.Automata.HasAcceptingFiniteRun`,
  `PaperLib.Computability.Automata.BuchiCongruent`, `PaperLib.Computability.Automata.buchiSetoid`,
  `PaperLib.Computability.Automata.BuchiQuotient`, `PaperLib.Computability.Automata.buchiClass`:
  Büchi's congruence relation and quotient monoid.
* `PaperLib.Computability.Automata.omegaPowerProd`,
  `PaperLib.Computability.Automata.omegaProdNBA`,
  `PaperLib.Computability.Automata.congruenceDFA`: Prefix–ω-power product and its NBA/DFA
  realizations.
* `PaperLib.Computability.Automata.lassoWord`,
  `PaperLib.Computability.Automata.IsUltimatelyPeriodic`: Lasso words and ultimate periodicity.

## Main results

* `PaperLib.Computability.Automata.language_reindexNBA`,
  `PaperLib.Computability.Automata.isBuchiRecognizable_of_finite`.
* `PaperLib.Computability.Automata.language_toggleProd`,
  `PaperLib.Computability.Automata.isBuchiRecognizable_inter`.
* `PaperLib.Computability.Automata.hasAcceptingFiniteRun_append_iff`,
  `PaperLib.Computability.Automata.buchiCongruent_append`,
  `PaperLib.Computability.Automata.finite_buchiQuotient`.
* `PaperLib.Computability.Automata.language_omegaProdNBA`,
  `PaperLib.Computability.Automata.isBuchiRecognizable_omegaPowerProd_buchiClass`.
* `PaperLib.Computability.Automata.iUnion_omegaPowerProd_buchiClass_eq_univ`,
  `PaperLib.Computability.Automata.omegaPowerProd_buchiClass_subset_of_nonempty_inter`.
* `PaperLib.Computability.Automata.isBuchiRecognizable_compl`,
  `PaperLib.Computability.Automata.isBuchiRecognizable_empty`,
  `PaperLib.Computability.Automata.isBuchiRecognizable_univ`,
  `PaperLib.Computability.Automata.isBuchiRecognizable_sdiff`.
* `PaperLib.Computability.Automata.isUltimatelyPeriodic_iff_exists_period`,
  `PaperLib.Computability.Automata.exists_lassoWord_mem_of_isBuchiRecognizable_nonempty`,
  `PaperLib.Computability.Automata.eq_of_isBuchiRecognizable_agree_on_lasso`.

## References

* J. R. Büchi (1962), *On a decision method in restricted second order arithmetic*, in *Logic,
  Methodology and Philosophy of Science (Proc. 1960 Int. Congr.)*, Stanford Univ. Press, 1–11,
  Zbl 0147.25103.
* W. Thomas (1990), *Automata on infinite objects*, in *Handbook of Theoretical Computer Science,
  Vol. B*, Elsevier, 133–191, `doi:10.1016/b978-0-444-88074-1.50009-3`.
* E. Grädel, W. Thomas, and T. Wilke (eds., 2002), *Automata, Logics, and Infinite Games*,
  LNCS **2500**, Springer, `doi:10.1007/3-540-36387-4`.
* C. Baier and J.-P. Katoen (2008), *Principles of Model Checking*, MIT Press,
  ISBN 978-0-262-02649-9, Zbl 1179.68076.

## Tags

Büchi automaton, complementation, Ramsey theorem, Büchi congruence, ultimately periodic word
-/

public section

namespace PaperLib.Computability.Automata

universe u v w

/-! ### Subwords of infinite words -/

section Subword

/-- The finite subword `w[i..j)` of `w : ℕ → α` of length `j - i` (empty when `j ≤ i`). -/
@[expose]
def subword {α : Type u} (w : ℕ → α) (i j : ℕ) : List α :=
  List.ofFn (fun k : Fin (j - i) ↦ w (i + k.val))

@[simp]
theorem subword_self {α : Type u} (w : ℕ → α) (i : ℕ) : subword w i i = [] := by
  simp [subword]

@[simp]
theorem subword_length {α : Type u} (w : ℕ → α) (i j : ℕ) : (subword w i j).length = j - i := by
  simp [subword]

theorem subword_getElem {α : Type u} (w : ℕ → α) {i j k : ℕ} (hk : k < (subword w i j).length) :
    (subword w i j)[k] = w (i + k) := by
  simp [subword]

theorem subword_append {α : Type u} (w : ℕ → α) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    subword w i j ++ subword w j k = subword w i k := by
  refine List.ext_getElem ?_ ?_
  · simp only [List.length_append, subword_length]; omega
  · intro m hm₁ hm₂
    simp only [List.length_append, subword_length] at hm₁
    by_cases hm : m < j - i
    · rw [List.getElem_append_left (by simp [hm]), subword_getElem, subword_getElem]
    · have hge : j - i ≤ m := Nat.le_of_not_lt hm
      rw [List.getElem_append_right (by simp [hge]), subword_getElem, subword_getElem]
      have hidx : j + (m - (subword w i j).length) = i + m := by
        simp only [subword_length]; omega
      rw [hidx]

theorem subword_singleton {α : Type u} (w : ℕ → α) (i : ℕ) :
    subword w i (i + 1) = [w i] := by
  refine List.ext_getElem (by simp) ?_
  intro m hm₁ hm₂
  have hm0 : m = 0 := by simp at hm₁; omega
  subst hm0
  simp [subword]

theorem subword_succ_right {α : Type u} (w : ℕ → α) {i j : ℕ} (hij : i ≤ j) :
    subword w i (j + 1) = subword w i j ++ [w j] := by
  rw [← subword_singleton w j, subword_append w hij (Nat.le_succ j)]

private lemma hasFiniteRun_subword_of_isInfiniteRun {α : Type u} {σ : Type v}
    {A : NBA α σ} {w : ℕ → α} {r : ℕ → σ} (hr : A.IsInfiniteRun w r)
    {i j : ℕ} (hij : i ≤ j) :
    A.HasFiniteRun (r i) (r j) (subword w i j) := by
  have h := hr.hasFiniteRun_ofFn i (j - i)
  rwa [Nat.add_sub_of_le hij] at h

private lemma exists_finSeq_of_hasFiniteRun_subword {α : Type u} {σ : Type v}
    {A : NBA α σ} {q q' : σ} {w : ℕ → α} {i j : ℕ}
    (hrun : A.HasFiniteRun q q' (subword w i j)) :
    ∃ p : Fin (j - i + 1) → σ,
      p 0 = q ∧ p (Fin.last (j - i)) = q' ∧
        ∀ k : Fin (j - i), p k.succ ∈ A.step (p k.castSucc) (w (i + k.val)) := by
  rw [NBA.hasFiniteRun_iff_exists_finSeq] at hrun
  rcases hrun with ⟨p, hp0, hplast, hpstep⟩
  have hlen : (subword w i j).length = j - i := subword_length w i j
  let qseq : Fin (j - i + 1) → σ := fun k ↦ p ⟨k.val, by omega⟩
  refine ⟨qseq, ?_, ?_, ?_⟩
  · simpa [qseq] using hp0
  · refine (congrArg p ?_).trans hplast
    ext; simp [hlen]
  · intro k
    have hk' : k.val < (subword w i j).length := by omega
    have hst := hpstep ⟨k.val, hk'⟩
    have hget : (subword w i j).get ⟨k.val, hk'⟩ = w (i + k.val) := by simp [subword]
    rw [hget] at hst
    simpa [qseq, Fin.succ, Fin.castSucc] using hst

end Subword

/-! ### 1. State-Space Reindexing and Toggle-Product Intersection -/

section ReindexAndInter

/-- Reindex an `NBA` along a state-space equivalence `e : σ ≃ σ'`. -/
@[expose]
def reindexNBA {α : Type u} {σ : Type v} {σ' : Type w}
    (A : NBA α σ) (e : σ ≃ σ') : NBA α σ' where
  step q' a := e '' A.step (e.symm q') a
  start := e '' A.start
  accept := e '' A.accept

@[simp, grind =]
theorem reindexNBA_step {α : Type u} {σ : Type v} {σ' : Type w}
    (A : NBA α σ) (e : σ ≃ σ') (q' : σ') (a : α) :
    (reindexNBA A e).step q' a = e '' A.step (e.symm q') a := rfl

@[simp, grind =]
theorem reindexNBA_start {α : Type u} {σ : Type v} {σ' : Type w}
    (A : NBA α σ) (e : σ ≃ σ') :
    (reindexNBA A e).start = e '' A.start := rfl

@[simp, grind =]
theorem reindexNBA_accept {α : Type u} {σ : Type v} {σ' : Type w}
    (A : NBA α σ) (e : σ ≃ σ') :
    (reindexNBA A e).accept = e '' A.accept := rfl

/-- Language invariance of an `NBA` under a state-space equivalence `e : σ ≃ σ'`. -/
theorem language_reindexNBA {α : Type u} {σ : Type v} {σ' : Type w}
    (A : NBA α σ) (e : σ ≃ σ') :
    (reindexNBA A e).language = A.language := by
  ext w
  constructor
  · rintro ⟨q₀', hq₀', r', ⟨hr0', hrstep'⟩, hracc'⟩
    refine ⟨e.symm q₀', ?_, fun n ↦ e.symm (r' n), ⟨?_, ?_⟩, ?_⟩
    · rcases hq₀' with ⟨q₀, hq₀, hEq⟩
      simpa [← hEq] using hq₀
    · simp [hr0']
    · intro n
      have hst := hrstep' n
      simp only [reindexNBA_step, Set.mem_image] at hst
      rcases hst with ⟨s, hs, hEq⟩
      have hs' : e.symm (r' (n + 1)) = s := e.injective (by simpa using hEq.symm)
      simpa [hs'] using hs
    · intro i
      rcases hracc' i with ⟨j, hj, hjacc⟩
      simp only [reindexNBA_accept, Set.mem_image] at hjacc
      rcases hjacc with ⟨s, hs, hEq⟩
      have hs' : e.symm (r' j) = s := e.injective (by simpa using hEq.symm)
      exact ⟨j, hj, by simpa [hs'] using hs⟩
  · rintro ⟨q₀, hq₀, r, ⟨hr0, hrstep⟩, hracc⟩
    refine ⟨e q₀, ⟨q₀, hq₀, rfl⟩, fun n ↦ e (r n), ⟨?_, ?_⟩, ?_⟩
    · simp [hr0]
    · exact fun n ↦ ⟨r (n + 1), by simpa using hrstep n, rfl⟩
    · intro i
      rcases hracc i with ⟨j, hj, hjacc⟩
      exact ⟨j, hj, ⟨r j, hjacc, rfl⟩⟩

/-- Every `NBA` on a finite state space in any universe recognizes a `NBA.IsBuchiRecognizable`
ω-language. -/
theorem isBuchiRecognizable_of_finite {α : Type u} {σ : Type v} [Finite σ] (A : NBA α σ) :
    NBA.IsBuchiRecognizable A.language := by
  have := Fintype.ofFinite σ
  let e := Fintype.equivFin σ
  exact ⟨Fin (Fintype.card σ), inferInstance, reindexNBA A e, language_reindexNBA A e⟩

/-- Deterministic flag update `τ` for the two-phase toggle-product NBA (`false` = phase `0`,
`true` = phase `1`). -/
@[expose]
noncomputable def toggleFlag {σ₁ : Type v} {σ₂ : Type w}
    (F₁ : Set σ₁) (F₂ : Set σ₂) (q₁ : σ₁) (q₂ : σ₂) (b : Bool) : Bool :=
  let := Classical.propDecidable
  if !b ∧ q₁ ∈ F₁ then true
  else if b ∧ q₂ ∈ F₂ then false
  else b

/-- Two-phase toggle-product NBA `A₁ ⊗_bool A₂` on `σ₁ × σ₂ × Bool`, recognizing
`A₁.language ∩ A₂.language`. -/
@[expose]
noncomputable def toggleProd {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) : NBA α (σ₁ × σ₂ × Bool) where
  step q a :=
    let (q₁, q₂, b) := q
    A₁.step q₁ a ×ˢ A₂.step q₂ a ×ˢ {toggleFlag A₁.accept A₂.accept q₁ q₂ b}
  start := A₁.start ×ˢ A₂.start ×ˢ {false}
  accept := A₁.accept ×ˢ Set.univ ×ˢ {false}

@[simp, grind =]
theorem toggleProd_step {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) (q₁ : σ₁) (q₂ : σ₂) (b : Bool) (a : α) :
    (toggleProd A₁ A₂).step (q₁, q₂, b) a =
      A₁.step q₁ a ×ˢ A₂.step q₂ a ×ˢ {toggleFlag A₁.accept A₂.accept q₁ q₂ b} := rfl

@[simp, grind =]
theorem toggleProd_start {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) :
    (toggleProd A₁ A₂).start = A₁.start ×ˢ A₂.start ×ˢ {false} := rfl

@[simp, grind =]
theorem toggleProd_accept {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) :
    (toggleProd A₁ A₂).accept = A₁.accept ×ˢ Set.univ ×ˢ {false} := rfl

private lemma toggleFlag_eq_true_of_false {σ₁ : Type v} {σ₂ : Type w}
    {F₁ : Set σ₁} {F₂ : Set σ₂} {q₁ : σ₁} {q₂ : σ₂} (hq₁ : q₁ ∈ F₁) :
    toggleFlag F₁ F₂ q₁ q₂ false = true := by
  classical
  simp [toggleFlag, hq₁]

private lemma toggleFlag_false_of_not_mem {σ₁ : Type v} {σ₂ : Type w}
    {F₁ : Set σ₁} {F₂ : Set σ₂} {q₁ : σ₁} {q₂ : σ₂} (hq₁ : q₁ ∉ F₁) :
    toggleFlag F₁ F₂ q₁ q₂ false = false := by
  classical
  simp [toggleFlag, hq₁]

private lemma toggleFlag_eq_false_of_true {σ₁ : Type v} {σ₂ : Type w}
    {F₁ : Set σ₁} {F₂ : Set σ₂} {q₁ : σ₁} {q₂ : σ₂} (hq₂ : q₂ ∈ F₂) :
    toggleFlag F₁ F₂ q₁ q₂ true = false := by
  classical
  simp [toggleFlag, hq₂]

private lemma toggleFlag_true_of_not_mem {σ₁ : Type v} {σ₂ : Type w}
    {F₁ : Set σ₁} {F₂ : Set σ₂} {q₁ : σ₁} {q₂ : σ₂} (hq₂ : q₂ ∉ F₂) :
    toggleFlag F₁ F₂ q₁ q₂ true = true := by
  classical
  simp [toggleFlag, hq₂]

private lemma toggleProd_run_b_eq_false_until {σ₁ : Type v} {σ₂ : Type w}
    {F₁ : Set σ₁} {F₂ : Set σ₂} {r₁ : ℕ → σ₁} {r₂ : ℕ → σ₂} {b : ℕ → Bool}
    (hb : ∀ k : ℕ, b (k + 1) = toggleFlag F₁ F₂ (r₁ k) (r₂ k) (b k))
    (hr₁ : ∀ i : ℕ, ∃ j ≥ i, r₁ j ∈ F₁) {t : ℕ} (ht : b t = false) :
    ∃ k ≥ t, r₁ k ∈ F₁ ∧ b k = false := by
  classical
  have hex : ∃ k : ℕ, t ≤ k ∧ r₁ k ∈ F₁ := hr₁ t
  let k := Nat.find hex
  have hk_spec : t ≤ k ∧ r₁ k ∈ F₁ := Nat.find_spec hex
  have hmin : ∀ m < k, ¬(t ≤ m ∧ r₁ m ∈ F₁) := fun m hm ↦ Nat.find_min hex hm
  have hstay : ∀ d : ℕ, t + d ≤ k → b (t + d) = false := by
    intro d
    induction d with
    | zero => intro _; simpa using ht
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hnot : r₁ (t + d) ∉ F₁ := fun hmem ↦ hmin (t + d) (by omega) ⟨by omega, hmem⟩
      rw [← Nat.add_assoc, hb (t + d), hprev, toggleFlag_false_of_not_mem hnot]
  refine ⟨k, hk_spec.left, hk_spec.right, ?_⟩
  simpa [Nat.add_sub_of_le hk_spec.left] using hstay (k - t) (by omega)

private lemma toggleProd_run_b_eq_true_until {σ₁ : Type v} {σ₂ : Type w}
    {F₁ : Set σ₁} {F₂ : Set σ₂} {r₁ : ℕ → σ₁} {r₂ : ℕ → σ₂} {b : ℕ → Bool}
    (hb : ∀ k : ℕ, b (k + 1) = toggleFlag F₁ F₂ (r₁ k) (r₂ k) (b k))
    (hr₂ : ∀ i : ℕ, ∃ j ≥ i, r₂ j ∈ F₂) {t : ℕ} (ht : b t = true) :
    ∃ m ≥ t, b (m + 1) = false := by
  classical
  have hex : ∃ m : ℕ, t ≤ m ∧ r₂ m ∈ F₂ := hr₂ t
  let m := Nat.find hex
  have hm_spec : t ≤ m ∧ r₂ m ∈ F₂ := Nat.find_spec hex
  have hmin : ∀ j < m, ¬(t ≤ j ∧ r₂ j ∈ F₂) := fun j hj ↦ Nat.find_min hex hj
  have hstay : ∀ d : ℕ, t + d ≤ m → b (t + d) = true := by
    intro d
    induction d with
    | zero => intro _; simpa using ht
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hnot : r₂ (t + d) ∉ F₂ := fun hmem ↦ hmin (t + d) (by omega) ⟨by omega, hmem⟩
      rw [← Nat.add_assoc, hb (t + d), hprev, toggleFlag_true_of_not_mem hnot]
  have hbm : b m = true := by
    simpa [Nat.add_sub_of_le hm_spec.left] using hstay (m - t) (by omega)
  exact ⟨m, hm_spec.left, by rw [hb m, hbm, toggleFlag_eq_false_of_true hm_spec.right]⟩

/-- The toggle-product automaton `toggleProd A₁ A₂` recognizes `A₁.language ∩ A₂.language`. -/
theorem language_toggleProd {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (A₁ : NBA α σ₁) (A₂ : NBA α σ₂) :
    (toggleProd A₁ A₂).language = A₁.language ∩ A₂.language := by
  classical
  ext w
  constructor
  · rintro ⟨q₀, hq₀, r, ⟨hr0, hrstep⟩, hracc⟩
    let r₁ : ℕ → σ₁ := fun n ↦ (r n).fst
    let r₂ : ℕ → σ₂ := fun n ↦ (r n).snd.fst
    let b : ℕ → Bool := fun n ↦ (r n).snd.snd
    rcases hq₀ with ⟨hq₀₁, hq₀₂, -⟩
    have hr₁_step : ∀ n : ℕ, r₁ (n + 1) ∈ A₁.step (r₁ n) (w n) := fun n ↦ (hrstep n).left
    have hr₂_step : ∀ n : ℕ, r₂ (n + 1) ∈ A₂.step (r₂ n) (w n) := fun n ↦ (hrstep n).right.left
    have hb_step : ∀ n : ℕ, b (n + 1) = toggleFlag A₁.accept A₂.accept (r₁ n) (r₂ n) (b n) :=
      fun n ↦ (hrstep n).right.right
    have hr₁_acc : A₁.IsAcceptingRun r₁ := fun i ↦
      let ⟨j, hj, hjacc⟩ := hracc i; ⟨j, hj, hjacc.left⟩
    have hr₂_acc : A₂.IsAcceptingRun r₂ := by
      intro N
      rcases hracc N with ⟨k, hkN, hkacc⟩
      have hk1 : r₁ k ∈ A₁.accept := hkacc.left
      have hkb : b k = false := hkacc.right.right
      have hb_succ : b (k + 1) = true := by
        rw [hb_step k, hkb, toggleFlag_eq_true_of_false hk1]
      have hex : ∃ j : ℕ, k + 1 ≤ j ∧ b j = false := by
        rcases hracc (k + 1) with ⟨j, hj, hjacc⟩; exact ⟨j, hj, hjacc.right.right⟩
      let m := Nat.find hex
      have hm_spec : k + 1 ≤ m ∧ b m = false := Nat.find_spec hex
      have hmin : ∀ j < m, ¬(k + 1 ≤ j ∧ b j = false) := fun j hj ↦ Nat.find_min hex hj
      have hk1_lt : k + 1 < m := lt_of_le_of_ne hm_spec.left fun hEq ↦ by
        have := hm_spec.right; rw [← hEq, hb_succ] at this; cases this
      have hm_prev : b (m - 1) = true := by
        cases hbm : b (m - 1) with
        | false => exact absurd ⟨by omega, hbm⟩ (hmin (m - 1) (by omega))
        | true => rfl
      have hstep_m : b m = toggleFlag A₁.accept A₂.accept (r₁ (m - 1)) (r₂ (m - 1)) true := by
        conv_lhs => rw [show m = m - 1 + 1 by omega]
        rw [hb_step (m - 1), hm_prev]
      have hr₂_mem : r₂ (m - 1) ∈ A₂.accept := by
        by_contra hnot
        rw [hm_spec.right, toggleFlag_true_of_not_mem hnot] at hstep_m
        cases hstep_m
      exact ⟨m - 1, by omega, hr₂_mem⟩
    exact ⟨⟨q₀.fst, hq₀₁, r₁, ⟨congrArg Prod.fst hr0, hr₁_step⟩, hr₁_acc⟩,
      ⟨q₀.snd.fst, hq₀₂, r₂, ⟨congrArg (fun x ↦ x.snd.fst) hr0, hr₂_step⟩, hr₂_acc⟩⟩
  · rintro ⟨⟨q₀₁, hq₀₁, r₁, ⟨hr₁0, hr₁step⟩, hr₁acc⟩,
      ⟨q₀₂, hq₀₂, r₂, ⟨hr₂0, hr₂step⟩, hr₂acc⟩⟩
    let b : ℕ → Bool := Nat.rec false
      (fun k bk ↦ toggleFlag A₁.accept A₂.accept (r₁ k) (r₂ k) bk)
    have hbstep : ∀ k : ℕ, b (k + 1) = toggleFlag A₁.accept A₂.accept (r₁ k) (r₂ k) (b k) :=
      fun _ ↦ rfl
    let r : ℕ → σ₁ × σ₂ × Bool := fun k ↦ (r₁ k, r₂ k, b k)
    refine ⟨(q₀₁, q₀₂, false), ?_, r, ⟨?_, ?_⟩, ?_⟩
    · simp [toggleProd_start, hq₀₁, hq₀₂]
    · simp [r, hr₁0, hr₂0, b]
    · intro k
      simp only [r, toggleProd_step, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨hr₁step k, hr₂step k, hbstep k⟩
    · intro N
      cases hbn : b N with
      | false =>
        rcases toggleProd_run_b_eq_false_until hbstep hr₁acc hbn with ⟨k, hkN, hk1, hbk⟩
        exact ⟨k, hkN, by simp [r, toggleProd_accept, hk1, hbk]⟩
      | true =>
        rcases toggleProd_run_b_eq_true_until hbstep hr₂acc hbn with ⟨m, hmN, hbm1⟩
        rcases toggleProd_run_b_eq_false_until hbstep hr₁acc (t := m + 1) hbm1 with
          ⟨k, hkm, hk1, hbk⟩
        exact ⟨k, by omega, by simp [r, toggleProd_accept, hk1, hbk]⟩

/-- Büchi-recognizable ω-languages are closed under binary intersection. -/
theorem isBuchiRecognizable_inter {α : Type u} {L₁ L₂ : Set (ℕ → α)}
    (h₁ : NBA.IsBuchiRecognizable L₁) (h₂ : NBA.IsBuchiRecognizable L₂) :
    NBA.IsBuchiRecognizable (L₁ ∩ L₂) := by
  rcases h₁ with ⟨σ₁, _, A₁, rfl⟩
  rcases h₂ with ⟨σ₂, _, A₂, rfl⟩
  have hrec := isBuchiRecognizable_of_finite (toggleProd A₁ A₂)
  rwa [language_toggleProd] at hrec

end ReindexAndInter

/-! ### 2. Büchi Congruence and Regularity of ω-Powers -/

section CongruenceAndOmegaPower

/-- `HasAcceptingFiniteRun A q q' u` holds if there is a finite run of `A` from `q` to `q'` along
`u` that passes through at least one accepting state `qf ∈ A.accept`. -/
def HasAcceptingFiniteRun {α : Type u} {σ : Type v}
    (A : NBA α σ) (q q' : σ) (u : List α) : Prop :=
  ∃ u₁ u₂ : List α, ∃ qf ∈ A.accept,
    u = u₁ ++ u₂ ∧ A.HasFiniteRun q qf u₁ ∧ A.HasFiniteRun qf q' u₂

theorem hasAcceptingFiniteRun_iff {α : Type u} {σ : Type v}
    (A : NBA α σ) (q q' : σ) (u : List α) :
    HasAcceptingFiniteRun A q q' u ↔
      ∃ u₁ u₂ : List α, ∃ qf ∈ A.accept,
        u = u₁ ++ u₂ ∧ A.HasFiniteRun q qf u₁ ∧ A.HasFiniteRun qf q' u₂ := Iff.rfl

/-- Two finite words `u, v : List α` are Büchi-congruent with respect to `A` if they induce the
same finite-run and accepting-passage finite-run relations on `σ × σ`. -/
def BuchiCongruent {α : Type u} {σ : Type v} (A : NBA α σ) (u v : List α) : Prop :=
  ∀ q q' : σ,
    (A.HasFiniteRun q q' u ↔ A.HasFiniteRun q q' v) ∧
      (HasAcceptingFiniteRun A q q' u ↔ HasAcceptingFiniteRun A q q' v)

theorem buchiCongruent_iff {α : Type u} {σ : Type v} (A : NBA α σ) (u v : List α) :
    BuchiCongruent A u v ↔
      ∀ q q' : σ,
        (A.HasFiniteRun q q' u ↔ A.HasFiniteRun q q' v) ∧
          (HasAcceptingFiniteRun A q q' u ↔ HasAcceptingFiniteRun A q q' v) := Iff.rfl

/-- Right concatenation preserves accepting-passage runs (`q ⟶^u_{A,F} q₁ ⟶^v_A q₂`). -/
theorem hasAcceptingFiniteRun_append_left {α : Type u} {σ : Type v} {A : NBA α σ}
    {q q₁ q₂ : σ} {u v : List α}
    (hu : HasAcceptingFiniteRun A q q₁ u) (hv : A.HasFiniteRun q₁ q₂ v) :
    HasAcceptingFiniteRun A q q₂ (u ++ v) := by
  rcases hu with ⟨u₁, u₂, qf, hqf, rfl, h1, h2⟩
  exact ⟨u₁, u₂ ++ v, qf, hqf, List.append_assoc u₁ u₂ v, h1,
    (A.hasFiniteRun_append qf q₂ u₂ v).mpr ⟨q₁, h2, hv⟩⟩

/-- Left concatenation preserves accepting-passage runs (`q ⟶^u_A q₁ ⟶^v_{A,F} q₂`). -/
theorem hasAcceptingFiniteRun_append_right {α : Type u} {σ : Type v} {A : NBA α σ}
    {q q₁ q₂ : σ} {u v : List α}
    (hu : A.HasFiniteRun q q₁ u) (hv : HasAcceptingFiniteRun A q₁ q₂ v) :
    HasAcceptingFiniteRun A q q₂ (u ++ v) := by
  rcases hv with ⟨v₁, v₂, qf, hqf, rfl, h1, h2⟩
  exact ⟨u ++ v₁, v₂, qf, hqf, (List.append_assoc u v₁ v₂).symm,
    (A.hasFiniteRun_append q qf u v₁).mpr ⟨q₁, hu, h1⟩, h2⟩

/-- Concatenation calculus for accepting-passage finite runs `q ⟶^{u ++ v}_{A,F} q₂`. -/
theorem hasAcceptingFiniteRun_append_iff {α : Type u} {σ : Type v} (A : NBA α σ)
    (q q₂ : σ) (u v : List α) :
    HasAcceptingFiniteRun A q q₂ (u ++ v) ↔
      ∃ q₁ : σ,
        (HasAcceptingFiniteRun A q q₁ u ∧ A.HasFiniteRun q₁ q₂ v) ∨
          (A.HasFiniteRun q q₁ u ∧ HasAcceptingFiniteRun A q₁ q₂ v) := by
  constructor
  · rintro ⟨w₁, w₂, qf, hqf, hEq, h1, h2⟩
    rcases List.append_eq_append_iff.mp hEq with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
    · rw [A.hasFiniteRun_append] at h1
      rcases h1 with ⟨q₁, hqu, hqa⟩
      exact ⟨q₁, Or.inr ⟨hqu, ⟨a, w₂, qf, hqf, rfl, hqa, h2⟩⟩⟩
    · rw [A.hasFiniteRun_append] at h2
      rcases h2 with ⟨q₁, hqa, hqv⟩
      exact ⟨q₁, Or.inl ⟨⟨w₁, a, qf, hqf, rfl, h1, hqa⟩, hqv⟩⟩
  · rintro ⟨q₁, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
    · exact hasAcceptingFiniteRun_append_left hu hv
    · exact hasAcceptingFiniteRun_append_right hu hv

/-- `BuchiCongruent A` is an equivalence relation on `List α`. -/
theorem buchiCongruent_equivalence {α : Type u} {σ : Type v} (A : NBA α σ) :
    Equivalence (BuchiCongruent A) where
  refl _ _ _ := ⟨Iff.rfl, Iff.rfl⟩
  symm h q q' := ⟨(h q q').left.symm, (h q q').right.symm⟩
  trans h₁₂ h₂₃ q q' :=
    ⟨(h₁₂ q q').left.trans (h₂₃ q q').left, (h₁₂ q q').right.trans (h₂₃ q q').right⟩

/-- `Setoid` on `List α` induced by Büchi's congruence `BuchiCongruent A`. -/
@[expose]
def buchiSetoid {α : Type u} {σ : Type v} (A : NBA α σ) : Setoid (List α) where
  r := BuchiCongruent A
  iseqv := buchiCongruent_equivalence A

/-- The Büchi congruence quotient monoid `M_A = List α / ~_A`. -/
abbrev BuchiQuotient {α : Type u} {σ : Type v} (A : NBA α σ) : Type u :=
  Quotient (buchiSetoid A)

/-- The congruence class `c : BuchiQuotient A` viewed as a language of finite words. -/
def buchiClass {α : Type u} {σ : Type v} (A : NBA α σ) (c : BuchiQuotient A) : Set (List α) :=
  {u | Quotient.mk (buchiSetoid A) u = c}

@[simp]
theorem mem_buchiClass_iff {α : Type u} {σ : Type v}
    (A : NBA α σ) (c : BuchiQuotient A) (u : List α) :
    u ∈ buchiClass A c ↔ Quotient.mk (buchiSetoid A) u = c := Iff.rfl

/-- `BuchiCongruent A` is a two-sided congruence with respect to word concatenation `++`. -/
theorem buchiCongruent_append {α : Type u} {σ : Type v} {A : NBA α σ}
    {u₁ v₁ u₂ v₂ : List α} (h₁ : BuchiCongruent A u₁ v₁) (h₂ : BuchiCongruent A u₂ v₂) :
    BuchiCongruent A (u₁ ++ u₂) (v₁ ++ v₂) := by
  intro q q₂
  constructor
  · simp only [A.hasFiniteRun_append]
    constructor <;> rintro ⟨q₁, hq₁, hq₂⟩
    · exact ⟨q₁, (h₁ q q₁).left.mp hq₁, (h₂ q₁ q₂).left.mp hq₂⟩
    · exact ⟨q₁, (h₁ q q₁).left.mpr hq₁, (h₂ q₁ q₂).left.mpr hq₂⟩
  · simp only [hasAcceptingFiniteRun_append_iff]
    constructor <;> rintro ⟨q₁, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
    · exact ⟨q₁, Or.inl ⟨(h₁ q q₁).right.mp ha, (h₂ q₁ q₂).left.mp hb⟩⟩
    · exact ⟨q₁, Or.inr ⟨(h₁ q q₁).left.mp ha, (h₂ q₁ q₂).right.mp hb⟩⟩
    · exact ⟨q₁, Or.inl ⟨(h₁ q q₁).right.mpr ha, (h₂ q₁ q₂).left.mpr hb⟩⟩
    · exact ⟨q₁, Or.inr ⟨(h₁ q q₁).left.mpr ha, (h₂ q₁ q₂).right.mpr hb⟩⟩

/-- `BuchiQuotient A` is nonempty (inhabited by `[[]]`). -/
theorem nonempty_buchiQuotient {α : Type u} {σ : Type v} (A : NBA α σ) :
    Nonempty (BuchiQuotient A) :=
  ⟨Quotient.mk (buchiSetoid A) []⟩

/-- Whenever the state space `σ` is finite, `BuchiQuotient A` is finite. -/
theorem finite_buchiQuotient {α : Type u} {σ : Type v} [Finite σ] (A : NBA α σ) :
    Finite (BuchiQuotient A) := by
  classical
  let inv : List α → (σ × σ → Bool × Bool) := fun u p ↦
    (decide (A.HasFiniteRun p.fst p.snd u), decide (HasAcceptingFiniteRun A p.fst p.snd u))
  have hinv_wd : ∀ u v : List α, (buchiSetoid A).r u v → inv u = inv v := by
    intro u v huv
    ext p
    · simp only [inv, decide_eq_decide]; exact (huv p.fst p.snd).left
    · simp only [inv, decide_eq_decide]; exact (huv p.fst p.snd).right
  let f : BuchiQuotient A → (σ × σ → Bool × Bool) := Quotient.lift inv hinv_wd
  have hf_inj : Function.Injective f := by
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun u v huv ↦ ?_) hxy
    apply Quotient.sound
    intro q q'
    have h1 : decide (A.HasFiniteRun q q' u) = decide (A.HasFiniteRun q q' v) :=
      congrArg (fun g ↦ (g (q, q')).fst) huv
    have h2 : decide (HasAcceptingFiniteRun A q q' u) =
        decide (HasAcceptingFiniteRun A q q' v) :=
      congrArg (fun g ↦ (g (q, q')).snd) huv
    simp only [decide_eq_decide] at h1 h2
    exact ⟨h1, h2⟩
  exact Finite.of_injective f hf_inj

/-- The prefix–ω-power product `L₁ · (L₂ \ {[]})^ω ⊆ (ℕ → α)`: infinite words `w` admitting
strictly increasing cutpoints `0 ≤ c 0 < c 1 < c 2 < ⋯` such that `subword w 0 (c 0) ∈ L₁` and
`subword w (c k) (c (k + 1)) ∈ L₂` for all `k`. -/
def omegaPowerProd {α : Type u} (L₁ L₂ : Set (List α)) : Set (ℕ → α) :=
  {w | ∃ c : ℕ → ℕ, StrictMono c ∧ subword w 0 (c 0) ∈ L₁ ∧
    ∀ k : ℕ, subword w (c k) (c (k + 1)) ∈ L₂}

theorem mem_omegaPowerProd_iff {α : Type u} (L₁ L₂ : Set (List α)) (w : ℕ → α) :
    w ∈ omegaPowerProd L₁ L₂ ↔
      ∃ c : ℕ → ℕ, StrictMono c ∧ subword w 0 (c 0) ∈ L₁ ∧
        ∀ k : ℕ, subword w (c k) (c (k + 1)) ∈ L₂ := Iff.rfl

/-- Direct NBA realizing `D₁.accepts · (D₂.accepts \ {[]})^ω` on `σ₁ ⊕ (σ₂ × Bool)`. -/
@[expose]
def omegaProdNBA {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (D₁ : DFA α σ₁) (D₂ : DFA α σ₂) : NBA α (σ₁ ⊕ (σ₂ × Bool)) where
  step q a := match q with
    | Sum.inl q₁ =>
      {q' | q' = Sum.inl (D₁.step q₁ a) ∨
        (D₁.step q₁ a ∈ D₁.accept ∧ q' = Sum.inr (D₂.start, true))}
    | Sum.inr (q₂, _) =>
      {q' | q' = Sum.inr (D₂.step q₂ a, false) ∨
        (D₂.step q₂ a ∈ D₂.accept ∧ q' = Sum.inr (D₂.start, true))}
  start := {q | q = Sum.inl D₁.start ∨ (D₁.start ∈ D₁.accept ∧ q = Sum.inr (D₂.start, true))}
  accept := {Sum.inr (D₂.start, true)}

private lemma dfa_evalFrom_subword_succ {α : Type u} {τ : Type v}
    (D : DFA α τ) (s : τ) (w : ℕ → α) {i j : ℕ} (hij : i ≤ j) :
    D.evalFrom s (subword w i (j + 1)) = D.step (D.evalFrom s (subword w i j)) (w j) := by
  rw [subword_succ_right w hij, D.evalFrom_of_append]
  rfl

private def cutIndex (c : ℕ → ℕ) (hc : StrictMono c) (n : ℕ) : ℕ :=
  Nat.find (⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hc.id_le (n + 1))⟩ :
    ∃ k : ℕ, n < c (k + 1))

private lemma cutIndex_spec {c : ℕ → ℕ} (hc : StrictMono c) {n : ℕ} (hn : c 0 ≤ n) :
    c (cutIndex c hc n) ≤ n ∧ n < c (cutIndex c hc n + 1) := by
  have hex : ∃ k : ℕ, n < c (k + 1) :=
    ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hc.id_le (n + 1))⟩
  have hlt : n < c (cutIndex c hc n + 1) := Nat.find_spec hex
  refine ⟨?_, hlt⟩
  cases hk : cutIndex c hc n with
  | zero => exact hn
  | succ k =>
    have hlt_find : k < Nat.find hex := by
      have : k < cutIndex c hc n := by rw [hk]; exact Nat.lt_succ_self k
      exact this
    exact Nat.le_of_not_lt (Nat.find_min hex hlt_find)

private lemma cutIndex_eq_of_bounds {c : ℕ → ℕ} (hc : StrictMono c) {n k : ℕ}
    (hlo : c k ≤ n) (hhi : n < c (k + 1)) :
    cutIndex c hc n = k := by
  have hbounds := cutIndex_spec hc ((hc.monotone (Nat.zero_le k)).trans hlo)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : c (cutIndex c hc n + 1) ≤ c k := hc.monotone hlt; omega
  · have : c (k + 1) ≤ c (cutIndex c hc n) := hc.monotone hgt; omega

/-- `omegaProdNBA D₁ D₂` recognizes `omegaPowerProd D₁.accepts D₂.accepts`. -/
theorem language_omegaProdNBA {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    (D₁ : DFA α σ₁) (D₂ : DFA α σ₂) :
    (omegaProdNBA D₁ D₂).language = omegaPowerProd D₁.accepts D₂.accepts := by
  classical
  ext w
  constructor
  · rintro ⟨q₀, hq₀, r, ⟨hr0, hrstep⟩, hracc⟩
    let P : ℕ → Prop := fun n ↦ r n = Sum.inr (D₂.start, true)
    have hcof : ∀ N : ℕ, ∃ n ≥ N, P n := fun N ↦
      let ⟨j, hjN, hjacc⟩ := hracc N; ⟨j, hjN, by simpa [omegaProdNBA, P] using hjacc⟩
    have hex0 : ∃ n : ℕ, P n := let ⟨n, _, hn⟩ := hcof 0; ⟨n, hn⟩
    have hex_next : ∀ prev : ℕ, ∃ n : ℕ, prev < n ∧ P n := fun prev ↦
      let ⟨n, hn, hPn⟩ := hcof (prev + 1); ⟨n, by omega, hPn⟩
    have hstep_find : ∀ prev : ℕ,
        prev < Nat.find (hex_next prev) ∧ P (Nat.find (hex_next prev)) :=
      fun prev ↦ Nat.find_spec (hex_next prev)
    have hmin_find : ∀ prev n : ℕ, n < Nat.find (hex_next prev) → ¬(prev < n ∧ P n) :=
      fun prev n hn ↦ Nat.find_min (hex_next prev) hn
    let c : ℕ → ℕ := Nat.rec (Nat.find hex0) (fun _ prev ↦ Nat.find (hex_next prev))
    have hc_strict : StrictMono c := strictMono_nat_of_lt_succ fun k ↦ (hstep_find (c k)).left
    have hc_P : ∀ k : ℕ, P (c k) := fun k ↦ match k with
      | 0 => Nat.find_spec hex0
      | k + 1 => (hstep_find (c k)).right
    have hc0_min : ∀ n < c 0, ¬P n := fun n hn ↦ Nat.find_min hex0 hn
    have hck_min : ∀ k n : ℕ, c k < n → n < c (k + 1) → ¬P n := fun k n hlt₁ hlt₂ hPn ↦
      hmin_find (c k) n hlt₂ ⟨hlt₁, hPn⟩
    have hprefix : ∀ n : ℕ, n < c 0 → r n = Sum.inl (D₁.evalFrom D₁.start (subword w 0 n)) := by
      intro n
      induction n with
      | zero =>
        intro h0
        rcases hq₀ with hq1 | ⟨_, hq2⟩
        · simpa [subword, hq1] using hr0
        · exact absurd (hr0.trans hq2) (hc0_min 0 h0)
      | succ n ih =>
        intro hn
        have hrn := ih (Nat.lt_of_succ_lt hn)
        have hst := hrstep n
        rw [hrn] at hst
        simp only [omegaProdNBA, Set.mem_ofPred_eq] at hst
        rcases hst with hleft | ⟨_, hright⟩
        · rw [hleft, dfa_evalFrom_subword_succ D₁ D₁.start w (Nat.zero_le n)]
        · exact absurd hright (hc0_min (n + 1) hn)
    have hc0_acc : subword w 0 (c 0) ∈ D₁.accepts := by
      change D₁.evalFrom D₁.start (subword w 0 (c 0)) ∈ D₁.accept
      cases hc0 : c 0 with
      | zero =>
        have hP0 : P 0 := by rw [← hc0]; exact hc_P 0
        have hq0_eq : q₀ = Sum.inr (D₂.start, true) := hr0.symm.trans hP0
        rcases hq₀ with hq1 | ⟨hacc1, _⟩
        · rw [hq1] at hq0_eq; cases hq0_eq
        · simpa [subword] using hacc1
      | succ m =>
        have hst := hrstep m
        rw [hprefix m (by omega)] at hst
        simp only [omegaProdNBA, Set.mem_ofPred_eq] at hst
        have hPm1 : r (m + 1) = Sum.inr (D₂.start, true) := by rw [← hc0]; exact hc_P 0
        rw [hPm1] at hst
        rcases hst with hbad | ⟨hacc1, _⟩
        · cases hbad
        · rwa [dfa_evalFrom_subword_succ D₁ D₁.start w (Nat.zero_le m)]
    have hcycle_acc : ∀ k : ℕ, subword w (c k) (c (k + 1)) ∈ D₂.accepts := by
      intro k
      have hseg : ∀ d : ℕ, c k + d < c (k + 1) →
          ∃ b : Bool,
            r (c k + d) = Sum.inr (D₂.evalFrom D₂.start (subword w (c k) (c k + d)), b) := by
        intro d
        induction d with
        | zero => intro _; exact ⟨true, by simpa [subword] using hc_P k⟩
        | succ d ih =>
          intro hd
          rcases ih (by omega) with ⟨b, hrb⟩
          have hst := hrstep (c k + d)
          rw [hrb] at hst
          simp only [omegaProdNBA, Set.mem_ofPred_eq] at hst
          rcases hst with hleft | ⟨_, hright⟩
          · refine ⟨false, ?_⟩
            rw [← Nat.add_assoc, hleft,
              dfa_evalFrom_subword_succ D₂ D₂.start w (Nat.le_add_right _ _)]
          · exact absurd hright
              (by simpa [Nat.add_assoc] using hck_min k (c k + d + 1) (by omega) hd)
      have hlt : c k < c (k + 1) := hc_strict (Nat.lt_succ_self k)
      let d := c (k + 1) - c k - 1
      have hd_eq : c k + d + 1 = c (k + 1) := by omega
      rcases hseg d (by omega) with ⟨b, hrb⟩
      have hst := hrstep (c k + d)
      rw [hrb] at hst
      simp only [omegaProdNBA, Set.mem_ofPred_eq] at hst
      have hPk1 : r (c k + d + 1) = Sum.inr (D₂.start, true) := by rw [hd_eq]; exact hc_P (k + 1)
      rw [hPk1] at hst
      rcases hst with hbad | ⟨hacc2, _⟩
      · simp at hbad
      · change D₂.evalFrom D₂.start (subword w (c k) (c (k + 1))) ∈ D₂.accept
        rw [← hd_eq]
        rwa [dfa_evalFrom_subword_succ D₂ D₂.start w (Nat.le_add_right _ _)]
    exact ⟨c, hc_strict, hc0_acc, hcycle_acc⟩
  · rintro ⟨c, hc_strict, hc0_acc, hck_acc⟩
    let r : ℕ → σ₁ ⊕ (σ₂ × Bool) := fun n ↦
      if n < c 0 then Sum.inl (D₁.evalFrom D₁.start (subword w 0 n))
      else if ∃ k : ℕ, n = c k then Sum.inr (D₂.start, true)
      else Sum.inr (D₂.evalFrom D₂.start (subword w (c (cutIndex c hc_strict n)) n), false)
    have hr_at_cut : ∀ k : ℕ, r (c k) = Sum.inr (D₂.start, true) := fun k ↦ by
      have hge : ¬(c k < c 0) := not_lt_of_ge (hc_strict.monotone (Nat.zero_le k))
      have hexk : ∃ j : ℕ, c k = c j := ⟨k, rfl⟩
      simp [r, hge, hexk]
    have hr0_mem : r 0 ∈ (omegaProdNBA D₁ D₂).start := by
      by_cases h0 : 0 < c 0
      · simp [r, h0, omegaProdNBA, subword]
      · have hc0_eq : c 0 = 0 := by omega
        have hc0_mem : D₁.start ∈ D₁.accept := by
          change D₁.evalFrom D₁.start (subword w 0 (c 0)) ∈ D₁.accept at hc0_acc
          simpa [hc0_eq, subword_self, D₁.evalFrom_nil] using hc0_acc
        rw [show r 0 = Sum.inr (D₂.start, true) by simpa [hc0_eq] using hr_at_cut 0]
        exact Or.inr ⟨hc0_mem, rfl⟩
    have hrstep : ∀ n : ℕ, r (n + 1) ∈ (omegaProdNBA D₁ D₂).step (r n) (w n) := by
      intro n
      by_cases hn0 : n + 1 < c 0
      · have hn : n < c 0 := Nat.lt_of_succ_lt hn0
        have hrn : r n = Sum.inl (D₁.evalFrom D₁.start (subword w 0 n)) := by simp [r, hn]
        have hrn1 : r (n + 1) = Sum.inl (D₁.evalFrom D₁.start (subword w 0 (n + 1))) := by
          simp [r, hn0]
        rw [hrn, hrn1]
        simp only [omegaProdNBA, Set.mem_ofPred_eq]
        left
        rw [dfa_evalFrom_subword_succ D₁ D₁.start w (Nat.zero_le n)]
      · by_cases heq0 : n + 1 = c 0
        · have hn : n < c 0 := by omega
          have hrn : r n = Sum.inl (D₁.evalFrom D₁.start (subword w 0 n)) := by simp [r, hn]
          have hrn1 : r (n + 1) = Sum.inr (D₂.start, true) := by rw [heq0]; exact hr_at_cut 0
          rw [hrn, hrn1]
          simp only [omegaProdNBA, Set.mem_ofPred_eq]
          right
          refine ⟨?_, trivial⟩
          rw [← dfa_evalFrom_subword_succ D₁ D₁.start w (Nat.zero_le n), heq0]
          exact hc0_acc
        · have hc0_le : c 0 ≤ n := by omega
          let k := cutIndex c hc_strict n
          have hk_bounds : c k ≤ n ∧ n < c (k + 1) := cutIndex_spec hc_strict hc0_le
          have hrn_coord : ∃ b : Bool,
              r n = Sum.inr (D₂.evalFrom D₂.start (subword w (c k) n), b) := by
            by_cases heqk : ∃ j : ℕ, n = c j
            · rcases heqk with ⟨j, hj⟩
              have hjk : j = k := by
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · have : c j < c k := hc_strict hlt; omega
                · have : c (k + 1) ≤ c j := hc_strict.monotone hgt; omega
              subst hjk
              exact ⟨true, by rw [hj]; simpa [subword] using hr_at_cut k⟩
            · exact ⟨false, by simp [r, not_lt_of_ge hc0_le, heqk, k]⟩
          rcases hrn_coord with ⟨b, hrb⟩
          by_cases heqk1 : n + 1 = c (k + 1)
          · have hrn1 : r (n + 1) = Sum.inr (D₂.start, true) := by
              rw [heqk1]; exact hr_at_cut (k + 1)
            rw [hrb, hrn1]
            simp only [omegaProdNBA, Set.mem_ofPred_eq]
            right
            refine ⟨?_, trivial⟩
            rw [← dfa_evalFrom_subword_succ D₂ D₂.start w hk_bounds.left, heqk1]
            exact hck_acc k
          · have hlt_k1 : n + 1 < c (k + 1) := by omega
            have hnot_lt0 : ¬(n + 1 < c 0) :=
              not_lt_of_ge ((hc_strict.monotone (Nat.zero_le k)).trans
                (hk_bounds.left.trans (Nat.le_succ n)))
            have hnot_eq : ¬∃ j : ℕ, n + 1 = c j := by
              rintro ⟨j, hj⟩
              rcases le_or_gt j k with hjk | hkj
              · have : c j ≤ c k := hc_strict.monotone hjk; omega
              · have : c (k + 1) ≤ c j := hc_strict.monotone hkj; omega
            have hcut_n1 : cutIndex c hc_strict (n + 1) = k :=
              cutIndex_eq_of_bounds hc_strict (hk_bounds.left.trans (Nat.le_succ n)) hlt_k1
            have hrn1 : r (n + 1) =
                Sum.inr (D₂.evalFrom D₂.start (subword w (c k) (n + 1)), false) := by
              simp [r, hnot_lt0, hnot_eq, hcut_n1]
            rw [hrb, hrn1]
            simp only [omegaProdNBA, Set.mem_ofPred_eq]
            left
            rw [dfa_evalFrom_subword_succ D₂ D₂.start w hk_bounds.left]
    refine ⟨r 0, hr0_mem, r, ⟨rfl, hrstep⟩, fun i ↦ ⟨c i, hc_strict.id_le i, ?_⟩⟩
    simp [hr_at_cut i, omegaProdNBA]

/-- For finite-state DFAs `D₁` and `D₂`, `omegaPowerProd D₁.accepts D₂.accepts` is
Büchi-recognizable. -/
theorem isBuchiRecognizable_omegaPowerProd_dfa {α : Type u} {σ₁ : Type v} {σ₂ : Type w}
    [Finite σ₁] [Finite σ₂] (D₁ : DFA α σ₁) (D₂ : DFA α σ₂) :
    NBA.IsBuchiRecognizable (omegaPowerProd D₁.accepts D₂.accepts) := by
  have hrec := isBuchiRecognizable_of_finite (omegaProdNBA D₁ D₂)
  rwa [language_omegaProdNBA] at hrec

/-- The finite-state DFA `D_c` on `BuchiQuotient A` recognizing `buchiClass A c`. -/
@[expose]
def congruenceDFA {α : Type u} {σ : Type v} (A : NBA α σ) (c : BuchiQuotient A) :
    DFA α (BuchiQuotient A) where
  step q a := Quotient.liftOn q
    (fun u ↦ Quotient.mk (buchiSetoid A) (u ++ [a]))
    (fun _ _ huv ↦
      Quotient.sound (buchiCongruent_append huv ((buchiCongruent_equivalence A).refl [a])))
  start := Quotient.mk (buchiSetoid A) []
  accept := {c}

private lemma congruenceDFA_evalFrom {α : Type u} {σ : Type v} (A : NBA α σ) (c : BuchiQuotient A)
    (u v : List α) :
    (congruenceDFA A c).evalFrom (Quotient.mk (buchiSetoid A) u) v =
      Quotient.mk (buchiSetoid A) (u ++ v) := by
  induction v generalizing u with
  | nil => rw [DFA.evalFrom_nil, List.append_nil]
  | cons a v ih =>
    have hstep : (congruenceDFA A c).step (Quotient.mk (buchiSetoid A) u) a =
        Quotient.mk (buchiSetoid A) (u ++ [a]) := rfl
    change (congruenceDFA A c).evalFrom
        ((congruenceDFA A c).step (Quotient.mk (buchiSetoid A) u) a) v =
      Quotient.mk (buchiSetoid A) (u ++ a :: v)
    rw [hstep, ih (u ++ [a]), List.append_assoc]
    rfl

/-- `congruenceDFA A c` recognizes `buchiClass A c`. -/
theorem accepts_congruenceDFA {α : Type u} {σ : Type v} (A : NBA α σ) (c : BuchiQuotient A) :
    (congruenceDFA A c).accepts = buchiClass A c := by
  ext u
  rw [DFA.mem_accepts]
  have hev := congruenceDFA_evalFrom A c [] u
  simp only [List.nil_append] at hev
  change (congruenceDFA A c).evalFrom (Quotient.mk (buchiSetoid A) []) u ∈
      ({c} : Set (BuchiQuotient A)) ↔
    Quotient.mk (buchiSetoid A) u = c
  rw [hev]
  exact Set.mem_singleton_iff

/-- For every NBA `A` on a finite state space and every pair `(a, b)` of Büchi congruence classes,
`omegaPowerProd (buchiClass A a) (buchiClass A b)` is Büchi-recognizable. -/
theorem isBuchiRecognizable_omegaPowerProd_buchiClass {α : Type u} {σ : Type v} [Finite σ]
    (A : NBA α σ) (a b : BuchiQuotient A) :
    NBA.IsBuchiRecognizable (omegaPowerProd (buchiClass A a) (buchiClass A b)) := by
  have := finite_buchiQuotient A
  have hrec := isBuchiRecognizable_omegaPowerProd_dfa (congruenceDFA A a) (congruenceDFA A b)
  rwa [accepts_congruenceDFA, accepts_congruenceDFA] at hrec

end CongruenceAndOmegaPower

/-! ### 3. Ramsey Cover, Saturation, and Closure under Complementation -/

section RamseyAndComplementation

private lemma exists_strictMono_mem_of_infinite {S : Set ℕ} (hS : S.Infinite) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ n : ℕ, f n ∈ S := by
  classical
  have hbound : ∀ m : ℕ, ∃ n : ℕ, m < n ∧ n ∈ S := by
    intro m
    by_contra hno
    push Not at hno
    have hsub : S ⊆ ↑(Finset.range (m + 1)) := fun x hx ↦ by
      simp only [Finset.coe_range, Set.mem_Iio]
      by_contra hge
      exact hno x (by omega) hx
    exact hS ((Finset.finite_toSet _).subset hsub)
  have hex0 : ∃ n : ℕ, n ∈ S := let ⟨n, _, hn⟩ := hbound 0; ⟨n, hn⟩
  have hstep : ∀ prev : ℕ, prev < Nat.find (hbound prev) ∧ Nat.find (hbound prev) ∈ S :=
    fun prev ↦ Nat.find_spec (hbound prev)
  let f : ℕ → ℕ := Nat.rec (Nat.find hex0) (fun _ prev ↦ Nat.find (hbound prev))
  refine ⟨f, strictMono_nat_of_lt_succ fun n ↦ (hstep (f n)).left, fun n ↦ ?_⟩
  cases n with
  | zero => exact Nat.find_spec hex0
  | succ n => exact (hstep (f n)).right

/-- Infinite Ramsey cover of `Set.univ : Set (ℕ → α)` by congruence-class prefix–ω-power
products. -/
theorem iUnion_omegaPowerProd_buchiClass_eq_univ {α : Type u} {σ : Type v} [Finite σ]
    (A : NBA α σ) :
    (⋃ p : BuchiQuotient A × BuchiQuotient A,
      omegaPowerProd (buchiClass A p.fst) (buchiClass A p.snd)) = Set.univ := by
  rw [Set.eq_univ_iff_forall]
  intro w
  have := finite_buchiQuotient A
  have := nonempty_buchiQuotient A
  let χ : {e : Finset ℕ // e.card = 2} → BuchiQuotient A := fun e ↦
    let hne : e.val.Nonempty := Finset.card_pos.mp (by rw [e.property]; omega)
    Quotient.mk (buchiSetoid A) (subword w (e.val.min' hne) (e.val.max' hne))
  rcases Finset.exists_infinite_isUniformMono_univ 2 χ with ⟨Y, b, hYinf, hmono⟩
  rcases exists_strictMono_mem_of_infinite hYinf with ⟨c, hc_strict, hc_mem⟩
  let a : BuchiQuotient A := Quotient.mk (buchiSetoid A) (subword w 0 (c 0))
  refine Set.mem_iUnion.mpr ⟨(a, b), c, hc_strict, rfl, fun k ↦ ?_⟩
  have hlt : c k < c (k + 1) := hc_strict (Nat.lt_succ_self k)
  let e : Finset ℕ := {c k, c (k + 1)}
  have he_card : e.card = 2 := Finset.card_pair hlt.ne
  have he_sub : (e : Set ℕ) ⊆ Y := by
    intro x hx
    simp only [e, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> exact hc_mem _
  have hcol := (Finset.isUniformMono_iff.mp (hmono e he_sub)) e he_card (Finset.Subset.refl e)
  have hne : e.Nonempty := Finset.card_pos.mp (by rw [he_card]; omega)
  have hmin : e.min' hne = c k := le_antisymm (Finset.min'_le e (c k) (by simp [e]))
    (Finset.le_min' e hne (c k) fun x hx ↦ by
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> omega)
  have hmax : e.max' hne = c (k + 1) := le_antisymm
    (Finset.max'_le e hne (c (k + 1)) fun x hx ↦ by
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> omega)
    (Finset.le_max' e (c (k + 1)) (by simp [e]))
  change Quotient.mk (buchiSetoid A) (subword w (c k) (c (k + 1))) = b
  rw [← hmin, ← hmax]
  exact hcol

private lemma exists_finSeq_of_hasAcceptingFiniteRun_subword {α : Type u} {σ : Type v}
    {A : NBA α σ} {q q' : σ} {w : ℕ → α} {i j : ℕ} (hij : i ≤ j)
    (hacc : HasAcceptingFiniteRun A q q' (subword w i j)) :
    ∃ p : Fin (j - i + 1) → σ,
      p 0 = q ∧ p (Fin.last (j - i)) = q' ∧
        (∀ m : Fin (j - i), p m.succ ∈ A.step (p m.castSucc) (w (i + m.val))) ∧
        (∃ t : Fin (j - i + 1), p t ∈ A.accept) := by
  rcases hacc with ⟨u₁, u₂, qf, hqf, hEq, hu₁, hu₂⟩
  have hlen : u₁.length + u₂.length = j - i := by
    have h := congrArg List.length hEq
    rw [List.length_append, subword_length] at h
    exact h.symm
  have hsub₁ : subword w i (i + u₁.length) = u₁ := by
    refine List.ext_getElem (by simp) fun m hm₁ hm₂ ↦ ?_
    have hm_sub : m < (subword w i j).length := by rw [subword_length]; omega
    have hget : (subword w i j)[m]'hm_sub = (u₁ ++ u₂)[m]'(by rw [← hEq]; exact hm_sub) := by
      simp_rw [hEq]
    rw [subword_getElem, ← subword_getElem w (hk := hm_sub), hget,
      List.getElem_append_left (by simp at hm₁; omega)]
  have hsub₂ : subword w (i + u₁.length) j = u₂ := by
    refine List.ext_getElem (by simp; omega) fun m hm₁ hm₂ ↦ ?_
    have hm_sub : u₁.length + m < (subword w i j).length := by rw [subword_length]; omega
    have hget : (subword w i j)[u₁.length + m]'hm_sub =
        (u₁ ++ u₂)[u₁.length + m]'(by rw [← hEq]; exact hm_sub) := by
      simp_rw [hEq]
    have hidx : (subword w i j)[u₁.length + m]'hm_sub = w (i + u₁.length + m) := by
      rw [subword_getElem, Nat.add_assoc]
    rw [subword_getElem, ← hidx, hget, List.getElem_append_right (Nat.le_add_right u₁.length m)]
    simp
  rcases exists_finSeq_of_hasFiniteRun_subword (hsub₁ ▸ hu₁) with ⟨p₁, hp₁0, hp₁last, hp₁step⟩
  rcases exists_finSeq_of_hasFiniteRun_subword (hsub₂ ▸ hu₂) with ⟨p₂, hp₂0, hp₂last, hp₂step⟩
  let p : Fin (j - i + 1) → σ := fun m ↦
    if hm : m.val ≤ u₁.length then p₁ ⟨m.val, by omega⟩
    else p₂ ⟨m.val - u₁.length, by omega⟩
  have hp_left : ∀ m : ℕ, (hm : m ≤ u₁.length) → p ⟨m, by omega⟩ = p₁ ⟨m, by omega⟩ := by
    intro m hm
    dsimp only [p]
    split_ifs
    rfl
  have hp_right : ∀ m : ℕ, (hm : u₁.length ≤ m) → (hm' : m ≤ j - i) →
      p ⟨m, by omega⟩ = p₂ ⟨m - u₁.length, by omega⟩ := by
    intro m hm hm'
    dsimp only [p]
    split_ifs with hle
    · have hmeq : m = u₁.length := by omega
      subst hmeq
      have hl1 : (⟨u₁.length, by omega⟩ : Fin (i + u₁.length - i + 1)) =
          Fin.last (i + u₁.length - i) := by ext; simp
      have hz2 : (⟨0, by omega⟩ : Fin (j - (i + u₁.length) + 1)) = 0 := by ext; simp
      simp only [Nat.sub_self, hl1, hp₁last, hz2, hp₂0]
    · rfl
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · simpa [p] using hp₁0
  · refine (hp_right (j - i) (by omega) le_rfl).trans ?_
    have hl2 : (⟨j - i - u₁.length, by omega⟩ : Fin (j - (i + u₁.length) + 1)) =
        Fin.last (j - (i + u₁.length)) := by ext; simp; omega
    rw [hl2, hp₂last]
  · intro m
    by_cases hm : m.val + 1 ≤ u₁.length
    · have h1 := hp_left m.val (by omega)
      have h2 := hp_left (m.val + 1) hm
      have hst := hp₁step ⟨m.val, by omega⟩
      have hm0 : m.castSucc = ⟨m.val, by omega⟩ := Fin.ext rfl
      have hm1 : m.succ = ⟨m.val + 1, by omega⟩ := Fin.ext rfl
      rw [hm0, hm1, h1, h2]
      exact hst
    · have h1 := hp_right m.val (by omega) (by omega)
      have h2 := hp_right (m.val + 1) (by omega) (by omega)
      have hst := hp₂step ⟨m.val - u₁.length, by omega⟩
      have hidx : i + u₁.length + (m.val - u₁.length) = i + m.val := by omega
      rw [hidx] at hst
      have hm0 : m.castSucc = ⟨m.val, by omega⟩ := Fin.ext rfl
      have hm1 : m.succ = ⟨m.val + 1, by omega⟩ := Fin.ext rfl
      have hp2_0 : (⟨m.val - u₁.length, by omega⟩ : Fin (j - (i + u₁.length))).castSucc =
          ⟨m.val - u₁.length, by omega⟩ := Fin.ext rfl
      have hp2_1 : (⟨m.val - u₁.length, by omega⟩ : Fin (j - (i + u₁.length))).succ =
          ⟨m.val + 1 - u₁.length, by omega⟩ := Fin.ext (by simp; omega)
      rw [hm0, hm1, h1, h2]
      rwa [hp2_0, hp2_1] at hst
  · refine ⟨⟨u₁.length, by omega⟩, ?_⟩
    rw [hp_left u₁.length le_rfl]
    have hl1 : (⟨u₁.length, by omega⟩ : Fin (i + u₁.length - i + 1)) =
        Fin.last (i + u₁.length - i) := by ext; simp
    rwa [hl1, hp₁last]

/-- Saturation of congruence products: if `omegaPowerProd (buchiClass A a) (buchiClass A b)`
intersects `A.language`, then it is wholly contained in `A.language`. -/
theorem omegaPowerProd_buchiClass_subset_of_nonempty_inter {α : Type u} {σ : Type v}
    (A : NBA α σ) (a b : BuchiQuotient A)
    (hne : (omegaPowerProd (buchiClass A a) (buchiClass A b) ∩ A.language).Nonempty) :
    omegaPowerProd (buchiClass A a) (buchiClass A b) ⊆ A.language := by
  classical
  rcases hne with ⟨x, ⟨c, hc_strict, hxc0, hxck⟩, ⟨q₀, hq₀, r, ⟨hr0, hrstep⟩, hracc⟩⟩
  have hr_inf : A.IsInfiniteRun x r := hrstep
  intro y ⟨d, hd_strict, hyd0, hydk⟩
  have hx0_congr : BuchiCongruent A (subword x 0 (c 0)) (subword y 0 (d 0)) :=
    Quotient.exact (s := buchiSetoid A) (hxc0.trans hyd0.symm)
  have hxk_congr : ∀ k : ℕ,
      BuchiCongruent A (subword x (c k) (c (k + 1))) (subword y (d k) (d (k + 1))) :=
    fun k ↦ Quotient.exact (s := buchiSetoid A) ((hxck k).trans (hydk k).symm)
  have hKacc : ∀ K : ℕ, ∃ k ≥ K,
      HasAcceptingFiniteRun A (r (c k)) (r (c (k + 1))) (subword x (c k) (c (k + 1))) := by
    intro K
    rcases hracc (c K) with ⟨j, hjcK, hjacc⟩
    have hex : ∃ m : ℕ, j < c m := ⟨j + 1, lt_of_lt_of_le (Nat.lt_succ_self j) (hc_strict.id_le _)⟩
    let k₁ := Nat.find hex
    have hk₁_lt : j < c k₁ := Nat.find_spec hex
    have hk₁_pos : 0 < k₁ := by
      by_contra h0
      have hc0_le : c 0 ≤ c K := hc_strict.monotone (Nat.zero_le K)
      rw [show k₁ = 0 by omega] at hk₁_lt
      omega
    have hk₁_gt_K : K < k₁ := by
      by_contra hle
      have hle' : c k₁ ≤ c K := hc_strict.monotone (not_lt.mp hle)
      omega
    let k := k₁ - 1
    have hck_le_j : c k ≤ j := not_lt.mp (Nat.find_min hex (by omega))
    have hj_lt_ck1 : j < c (k + 1) := by rwa [show k + 1 = k₁ by omega]
    exact ⟨k, by omega, subword x (c k) j, subword x j (c (k + 1)), r j, hjacc,
      (subword_append x hck_le_j hj_lt_ck1.le).symm,
      hasFiniteRun_subword_of_isInfiniteRun hr_inf hck_le_j,
      hasFiniteRun_subword_of_isInfiniteRun hr_inf hj_lt_ck1.le⟩
  have hy0_run : A.HasFiniteRun (r 0) (r (c 0)) (subword y 0 (d 0)) :=
    (hx0_congr (r 0) (r (c 0))).left.mp
      (hasFiniteRun_subword_of_isInfiniteRun hr_inf (Nat.zero_le _))
  have hp0_ex := exists_finSeq_of_hasFiniteRun_subword hy0_run
  let p₀ : Fin (d 0 + 1) → σ := Classical.choose hp0_ex
  have hp0_spec := Classical.choose_spec hp0_ex
  have hyk_run_data : ∀ k : ℕ, ∃ p : Fin (d (k + 1) - d k + 1) → σ,
      p 0 = r (c k) ∧ p (Fin.last (d (k + 1) - d k)) = r (c (k + 1)) ∧
        (∀ m : Fin (d (k + 1) - d k),
          p m.succ ∈ A.step (p m.castSucc) (y (d k + m.val))) ∧
        (HasAcceptingFiniteRun A (r (c k)) (r (c (k + 1))) (subword x (c k) (c (k + 1))) →
          ∃ t : Fin (d (k + 1) - d k + 1), p t ∈ A.accept) := by
    intro k
    by_cases hacc : HasAcceptingFiniteRun A (r (c k)) (r (c (k + 1))) (subword x (c k) (c (k + 1)))
    · have hy_acc := (hxk_congr k (r (c k)) (r (c (k + 1)))).right.mp hacc
      rcases exists_finSeq_of_hasAcceptingFiniteRun_subword
        (hd_strict.monotone (Nat.le_succ k)) hy_acc with ⟨p, hp0, hplast, hpstep, ht⟩
      exact ⟨p, hp0, hplast, hpstep, fun _ ↦ ht⟩
    · have hy_run : A.HasFiniteRun (r (c k)) (r (c (k + 1))) (subword y (d k) (d (k + 1))) :=
        (hxk_congr k (r (c k)) (r (c (k + 1)))).left.mp
          (hasFiniteRun_subword_of_isInfiniteRun hr_inf (hc_strict.monotone (Nat.le_succ k)))
      rcases exists_finSeq_of_hasFiniteRun_subword hy_run with ⟨p, hp0, hplast, hpstep⟩
      exact ⟨p, hp0, hplast, hpstep, fun h ↦ absurd h hacc⟩
  let pk : (k : ℕ) → Fin (d (k + 1) - d k + 1) → σ := fun k ↦ Classical.choose (hyk_run_data k)
  have hpk_spec : ∀ k : ℕ,
      pk k 0 = r (c k) ∧ pk k (Fin.last (d (k + 1) - d k)) = r (c (k + 1)) ∧
        (∀ m : Fin (d (k + 1) - d k),
          pk k m.succ ∈ A.step (pk k m.castSucc) (y (d k + m.val))) ∧
        (HasAcceptingFiniteRun A (r (c k)) (r (c (k + 1))) (subword x (c k) (c (k + 1))) →
          ∃ t : Fin (d (k + 1) - d k + 1), pk k t ∈ A.accept) :=
    fun k ↦ Classical.choose_spec (hyk_run_data k)
  let r' : ℕ → σ := fun n ↦
    if hn : n < d 0 then p₀ ⟨n, by omega⟩
    else
      let k := cutIndex d hd_strict n
      pk k ⟨n - d k, by
        have hsp := (cutIndex_spec hd_strict (not_lt.mp hn)).right
        change n < d (k + 1) at hsp
        omega⟩
  have hr'_ge : ∀ {k m : ℕ} (hk : cutIndex d hd_strict m = k) (hm0 : ¬m < d 0)
      (hm : m - d k < d (k + 1) - d k + 1), r' m = pk k ⟨m - d k, hm⟩ := by
    intro k m hk hm0 hm
    have heq : ∀ (k₁ k₂ : ℕ) (h₁ : m - d k₁ < d (k₁ + 1) - d k₁ + 1)
        (h₂ : m - d k₂ < d (k₂ + 1) - d k₂ + 1), k₁ = k₂ →
        pk k₁ ⟨m - d k₁, h₁⟩ = pk k₂ ⟨m - d k₂, h₂⟩ := by
      rintro k₁ _ h₁ h₂ rfl; rfl
    dsimp only [r']; split_ifs
    exact heq _ k _ hm hk
  have hr'_at_d : ∀ k : ℕ, r' (d k) = r (c k) := by
    intro k
    have hnot : ¬(d k < d 0) := not_lt_of_ge (hd_strict.monotone (Nat.zero_le k))
    have hcut : cutIndex d hd_strict (d k) = k :=
      cutIndex_eq_of_bounds hd_strict le_rfl (hd_strict (Nat.lt_succ_self k))
    rw [hr'_ge hcut hnot (by omega)]
    simp only [Nat.sub_self]
    exact (hpk_spec k).left
  have hr'_zero : r' 0 = r 0 := by
    by_cases h0 : 0 < d 0
    · simpa [r', h0] using hp0_spec.left
    · have hd0 : d 0 = 0 := by omega
      have hrc0 : r 0 = r (c 0) := by
        have := hy0_run
        rw [hd0, subword_self, NBA.hasFiniteRun_nil] at this
        exact this.symm
      conv_lhs => rw [← hd0]
      rw [hr'_at_d 0, hrc0]
  have hr'_step : ∀ n : ℕ, r' (n + 1) ∈ A.step (r' n) (y n) := by
    intro n
    by_cases hn0 : n + 1 < d 0
    · have hn : n < d 0 := Nat.lt_of_succ_lt hn0
      have hst := hp0_spec.right.right ⟨n, hn⟩
      simpa [r', hn0, hn, Fin.succ, Fin.castSucc] using hst
    · by_cases heq0 : n + 1 = d 0
      · have hn : n < d 0 := by omega
        have hrn1 : r' (n + 1) = r (c 0) := by rw [heq0]; exact hr'_at_d 0
        have hrn : r' n = p₀ ⟨n, by omega⟩ := by simp [r', hn]
        have hst := hp0_spec.right.right ⟨n, hn⟩
        have hlast : (⟨n, hn⟩ : Fin (d 0 - 0)).succ = Fin.last (d 0 - 0) := by ext; simp [heq0]
        rw [hlast, hp0_spec.right.left] at hst
        simpa [hrn1, hrn, Fin.castSucc] using hst
      · have hd0_le : d 0 ≤ n := by omega
        let k := cutIndex d hd_strict n
        have hk_bounds : d k ≤ n ∧ n < d (k + 1) := cutIndex_spec hd_strict hd0_le
        have hnot_n : ¬(n < d 0) := not_lt_of_ge hd0_le
        have hrn : r' n = pk k ⟨n - d k, by omega⟩ := by
          dsimp only [r']; split_ifs; rfl
        have hst := (hpk_spec k).right.right.left ⟨n - d k, by omega⟩
        rw [show d k + (n - d k) = n by omega] at hst
        by_cases heqk1 : n + 1 = d (k + 1)
        · have hrn1 : r' (n + 1) = r (c (k + 1)) := by rw [heqk1]; exact hr'_at_d (k + 1)
          have hlast : (⟨n - d k, by omega⟩ : Fin (d (k + 1) - d k)).succ =
              Fin.last (d (k + 1) - d k) := by ext; simp; omega
          rw [hlast, (hpk_spec k).right.left] at hst
          simpa [hrn, hrn1, Fin.castSucc] using hst
        · have hlt_k1 : n + 1 < d (k + 1) := by omega
          have hnot_n1 : ¬(n + 1 < d 0) :=
            not_lt_of_ge ((hd_strict.monotone (Nat.zero_le k)).trans
              (hk_bounds.left.trans (Nat.le_succ n)))
          have hcut_n1 : cutIndex d hd_strict (n + 1) = k :=
            cutIndex_eq_of_bounds hd_strict (hk_bounds.left.trans (Nat.le_succ n)) hlt_k1
          have hrn1 : r' (n + 1) = pk k ⟨n + 1 - d k, by omega⟩ :=
            hr'_ge hcut_n1 hnot_n1 (by omega)
          have hidx0 : (⟨n - d k, by omega⟩ : Fin (d (k + 1) - d k)).castSucc =
              ⟨n - d k, by omega⟩ := Fin.ext rfl
          have hidx1 : (⟨n - d k, by omega⟩ : Fin (d (k + 1) - d k)).succ =
              ⟨n + 1 - d k, by omega⟩ := Fin.ext (by simp; omega)
          rw [hidx0, hidx1] at hst
          simpa [hrn, hrn1] using hst
  have hr'_acc : A.IsAcceptingRun r' := by
    intro N
    rcases hKacc N with ⟨k, hkN, hk_acc⟩
    rcases (hpk_spec k).right.right.right hk_acc with ⟨t, ht⟩
    by_cases ht_last : t.val < d (k + 1) - d k
    · have hnot : ¬(d k + t.val < d 0) :=
        not_lt_of_ge ((hd_strict.monotone (Nat.zero_le k)).trans (Nat.le_add_right _ _))
      have hcut : cutIndex d hd_strict (d k + t.val) = k :=
        cutIndex_eq_of_bounds hd_strict (Nat.le_add_right _ _) (by omega)
      have hr'_eq : r' (d k + t.val) = pk k t := by
        rw [hr'_ge hcut hnot (by omega)]
        exact congrArg (pk k) (Fin.ext (Nat.add_sub_cancel_left (d k) t.val))
      exact ⟨d k + t.val, (hkN.trans (hd_strict.id_le k)).trans (Nat.le_add_right _ _),
        by rwa [hr'_eq]⟩
    · have ht_eq : t = Fin.last (d (k + 1) - d k) := by ext; simp; omega
      have hrc : r (c (k + 1)) ∈ A.accept := by
        rw [← (hpk_spec k).right.left, ← ht_eq]; exact ht
      exact ⟨d (k + 1), (hkN.trans (Nat.le_succ k)).trans (hd_strict.id_le (k + 1)),
        by rwa [hr'_at_d (k + 1)]⟩
  exact ⟨q₀, by simpa [hr0] using hq₀, r', ⟨hr'_zero.trans hr0, hr'_step⟩, hr'_acc⟩

/-- The empty ω-language `∅` is Büchi-recognizable. -/
theorem isBuchiRecognizable_empty {α : Type u} :
    NBA.IsBuchiRecognizable (∅ : Set (ℕ → α)) := by
  let A : NBA α Empty := { step := fun _ _ ↦ ∅, start := ∅, accept := ∅ }
  refine ⟨Empty, inferInstance, A, ?_⟩
  ext w
  rw [NBA.mem_language_iff, NBA.accepts_def]
  simp [A]

/-- The full ω-language `Set.univ` is Büchi-recognizable. -/
theorem isBuchiRecognizable_univ {α : Type u} :
    NBA.IsBuchiRecognizable (Set.univ : Set (ℕ → α)) := by
  let A : NBA α Unit := { step := fun _ _ ↦ Set.univ, start := Set.univ, accept := Set.univ }
  refine ⟨Unit, inferInstance, A, ?_⟩
  ext w
  rw [NBA.mem_language_iff_of_accept_eq_univ (A := A) rfl]
  simp only [Set.mem_univ, iff_true]
  exact ⟨fun _ ↦ (), Set.mem_univ (), fun _ ↦ Set.mem_univ ()⟩

private lemma isBuchiRecognizable_biUnion_finset {α ι : Type*} (S : Finset ι)
    (F : ι → Set (ℕ → α)) (hF : ∀ i ∈ S, NBA.IsBuchiRecognizable (F i)) :
    NBA.IsBuchiRecognizable (⋃ i ∈ S, F i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using isBuchiRecognizable_empty
  | @insert a S ha ih =>
    have hrest := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have ha_rec := hF a (Finset.mem_insert_self a S)
    simpa [Finset.set_biUnion_insert] using ha_rec.union hrest

/-- Büchi's complementation theorem: the complement of any Büchi-recognizable ω-language over any
alphabet `α` is Büchi-recognizable. -/
theorem isBuchiRecognizable_compl {α : Type u} {L : Set (ℕ → α)}
    (hL : NBA.IsBuchiRecognizable L) :
    NBA.IsBuchiRecognizable Lᶜ := by
  classical
  rcases hL with ⟨σ, _, A, rfl⟩
  have := finite_buchiQuotient A
  have := Fintype.ofFinite (BuchiQuotient A)
  let Pout : Finset (BuchiQuotient A × BuchiQuotient A) :=
    Finset.univ.filter fun p ↦
      (omegaPowerProd (buchiClass A p.fst) (buchiClass A p.snd) ∩ A.language) = ∅
  have hcompl_eq :
      A.languageᶜ =
        ⋃ p ∈ Pout, omegaPowerProd (buchiClass A p.fst) (buchiClass A p.snd) := by
    ext w
    constructor
    · intro hw
      have hmem : w ∈ ⋃ p : BuchiQuotient A × BuchiQuotient A,
          omegaPowerProd (buchiClass A p.fst) (buchiClass A p.snd) := by
        rw [iUnion_omegaPowerProd_buchiClass_eq_univ A]; trivial
      rcases Set.mem_iUnion.mp hmem with ⟨p, hwp⟩
      refine Set.mem_iUnion₂.mpr ⟨p, ?_, hwp⟩
      simp only [Pout, Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hne
      have hne' :
          (omegaPowerProd (buchiClass A p.fst) (buchiClass A p.snd) ∩ A.language).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hne
      exact hw (omegaPowerProd_buchiClass_subset_of_nonempty_inter A p.fst p.snd hne' hwp)
    · intro hw
      rcases Set.mem_iUnion₂.mp hw with ⟨p, hp, hwp⟩
      simp only [Pout, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      intro hwal
      have hmem : w ∈ omegaPowerProd (buchiClass A p.fst) (buchiClass A p.snd) ∩ A.language :=
        ⟨hwp, hwal⟩
      rw [hp] at hmem
      exact hmem
  rw [hcompl_eq]
  exact isBuchiRecognizable_biUnion_finset Pout _ fun p _ ↦
    isBuchiRecognizable_omegaPowerProd_buchiClass A p.fst p.snd

/-- Büchi-recognizable ω-languages are closed under set difference `L₁ \ L₂`. -/
theorem isBuchiRecognizable_sdiff {α : Type u} {L₁ L₂ : Set (ℕ → α)}
    (h₁ : NBA.IsBuchiRecognizable L₁) (h₂ : NBA.IsBuchiRecognizable L₂) :
    NBA.IsBuchiRecognizable (L₁ \ L₂) := by
  rw [Set.sdiff_eq]
  exact isBuchiRecognizable_inter h₁ (isBuchiRecognizable_compl h₂)

end RamseyAndComplementation

/-! ### 4. Ultimately Periodic Words and Büchi's Equivalence Theorem -/

section UltimatelyPeriodic

/-- The lasso (ultimately periodic) infinite word `u · v^ω` with finite stem `u` and nonempty
period `v`. -/
@[expose]
def lassoWord {α : Type u} (u v : List α) (hv : v ≠ []) : ℕ → α :=
  fun n ↦
    if hn : n < u.length then
      u[n]
    else
      v[(n - u.length) % v.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hv))

@[simp]
theorem lassoWord_of_lt {α : Type u} {u v : List α} (hv : v ≠ []) {n : ℕ} (hn : n < u.length) :
    lassoWord u v hv n = u[n] := by
  simp [lassoWord, hn]

theorem lassoWord_of_le {α : Type u} {u v : List α} (hv : v ≠ []) {n : ℕ} (hn : u.length ≤ n) :
    lassoWord u v hv n =
      v[(n - u.length) % v.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hv)) := by
  simp [lassoWord, not_lt_of_ge hn]

/-- An infinite word `w : ℕ → α` is ultimately periodic if `w = lassoWord u v hv` for some stem
`u` and nonempty period `v`. -/
def IsUltimatelyPeriodic {α : Type u} (w : ℕ → α) : Prop :=
  ∃ (u v : List α) (hv : v ≠ []), w = lassoWord u v hv

theorem isUltimatelyPeriodic_iff {α : Type u} (w : ℕ → α) :
    IsUltimatelyPeriodic w ↔ ∃ (u v : List α) (hv : v ≠ []), w = lassoWord u v hv := Iff.rfl

/-- Characterization of ultimate periodicity via an eventual shift period `w (n + p) = w n` for
all `n ≥ N`. -/
theorem isUltimatelyPeriodic_iff_exists_period {α : Type u} (w : ℕ → α) :
    IsUltimatelyPeriodic w ↔ ∃ N p : ℕ, 0 < p ∧ ∀ n ≥ N, w (n + p) = w n := by
  constructor
  · rintro ⟨u, v, hv, rfl⟩
    refine ⟨u.length, v.length, List.length_pos_iff.mpr hv, fun n hn ↦ ?_⟩
    rw [lassoWord_of_le hv (by omega), lassoWord_of_le hv hn]
    have hmod : (n + v.length - u.length) % v.length = (n - u.length) % v.length := by
      rw [show n + v.length - u.length = (n - u.length) + v.length by omega, Nat.add_mod_right]
    simp [hmod]
  · rintro ⟨N, p, hp, hper⟩
    let u := subword w 0 N
    let v := subword w N (N + p)
    have hu_len : u.length = N := by simp [u]
    have hv_len : v.length = p := by simp [v]
    have hv : v ≠ [] := List.length_pos_iff.mp (by omega)
    refine ⟨u, v, hv, ?_⟩
    have hshift : ∀ q r : ℕ, w (N + q * p + r) = w (N + r) := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have hstep := hper (N + q * p + r) (by omega)
        rw [show N + (q + 1) * p + r = N + q * p + r + p by ring, hstep, ih r]
    ext n
    by_cases hn : n < N
    · rw [lassoWord_of_lt hv (by omega)]; simp [u, subword]
    · have hge : N ≤ n := not_lt.mp hn
      rw [lassoWord_of_le hv (by omega)]
      have hdiv : n = N + (n - N) / p * p + (n - N) % p := by
        have := Nat.div_add_mod (n - N) p
        rw [Nat.mul_comm] at this
        omega
      have hmod_lt : (n - N) % p < v.length := by rw [hv_len]; exact Nat.mod_lt _ hp
      have h1 : v[(n - u.length) % v.length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hv)) =
          v[(n - N) % p]'hmod_lt := by
        congr 1; rw [hu_len, hv_len]
      rw [h1]
      have hv_get : v[(n - N) % p]'hmod_lt = w (N + (n - N) % p) := by
        simp only [v, subword, List.getElem_ofFn]
      rw [hv_get]
      conv_lhs => rw [hdiv]
      exact hshift ((n - N) / p) ((n - N) % p)

/-- A stem run `q₀ ⟶^u_A qf` into `qf ∈ A.accept` followed by a nonempty cycle `qf ⟶^v_A qf`
witnesses `lassoWord u v hv ∈ A.language`. -/
theorem lassoWord_mem_language_of_hasFiniteRun {α : Type u} {σ : Type v} (A : NBA α σ)
    {q₀ qf : σ} (hq₀ : q₀ ∈ A.start) (hqf : qf ∈ A.accept) {u v : List α} (hv : v ≠ [])
    (hu : A.HasFiniteRun q₀ qf u) (hvrun : A.HasFiniteRun qf qf v) :
    lassoWord u v hv ∈ A.language := by
  rw [NBA.hasFiniteRun_iff_exists_finSeq] at hu hvrun
  rcases hu with ⟨p, hp0, hplast, hpstep⟩
  rcases hvrun with ⟨s, hs0, hslast, hsstep⟩
  have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
  let r : ℕ → σ := fun n ↦
    if hn : n < u.length then p ⟨n, by omega⟩
    else s ⟨(n - u.length) % v.length,
      Nat.lt_of_lt_of_le (Nat.mod_lt _ hvpos) (Nat.le_succ _)⟩
  have hr0 : r 0 = q₀ := by
    by_cases h0 : 0 < u.length
    · simpa [r, h0] using hp0
    · have hu0 : u.length = 0 := by omega
      have hq0_qf : q₀ = qf := by
        have : (0 : Fin (u.length + 1)) = Fin.last u.length := by ext; simp [hu0]
        rw [← hp0, this, hplast]
      simpa [r, h0, hu0, hq0_qf] using hs0
  have hrstep : ∀ n : ℕ, r (n + 1) ∈ A.step (r n) (lassoWord u v hv n) := by
    intro n
    by_cases hn1 : n + 1 < u.length
    · have hn : n < u.length := Nat.lt_of_succ_lt hn1
      simpa [r, hn1, hn, lassoWord_of_lt hv hn, Fin.succ, Fin.castSucc] using hpstep ⟨n, hn⟩
    · by_cases heq : n + 1 = u.length
      · have hn : n < u.length := by omega
        have hrn1 : r (n + 1) = qf := by simp [r, heq, hs0]
        have hst := hpstep ⟨n, hn⟩
        have hlast : (⟨n, hn⟩ : Fin u.length).succ = Fin.last u.length := by ext; simp [heq]
        rw [hlast, hplast] at hst
        simpa [r, hn, hrn1, lassoWord_of_lt hv hn, Fin.castSucc] using hst
      · have hle : u.length ≤ n := by omega
        have hnot_n : ¬(n < u.length) := not_lt_of_ge hle
        have hnot_n1 : ¬(n + 1 < u.length) := by omega
        let m := (n - u.length) % v.length
        have hm : m < v.length := Nat.mod_lt _ hvpos
        have hst := hsstep ⟨m, hm⟩
        have hget : v.get ⟨m, hm⟩ = lassoWord u v hv n := by simp [lassoWord_of_le hv hle, m]
        rw [hget] at hst
        have hdiv : n + 1 - u.length = v.length * ((n - u.length) / v.length) + (m + 1) := by
          have := Nat.div_add_mod (n - u.length) v.length
          change v.length * ((n - u.length) / v.length) + m = n - u.length at this
          omega
        by_cases hm1 : m + 1 < v.length
        · have hmod1 : (n + 1 - u.length) % v.length = m + 1 := by
            rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hm1]
          have hidx0 : (⟨m, hm⟩ : Fin v.length).castSucc =
              ⟨(n - u.length) % v.length, by omega⟩ := Fin.ext rfl
          have hidx1 : (⟨m, hm⟩ : Fin v.length).succ =
              ⟨(n + 1 - u.length) % v.length, by omega⟩ := Fin.ext (by simp [hmod1])
          rw [hidx0, hidx1] at hst
          have hrn : r n = s ⟨(n - u.length) % v.length, by omega⟩ := by
            dsimp only [r]; exact dite_eq_right (fun h ↦ absurd h hnot_n)
          have hrn1 : r (n + 1) = s ⟨(n + 1 - u.length) % v.length, by omega⟩ := by
            dsimp only [r]; exact dite_eq_right (fun h ↦ absurd h hnot_n1)
          simpa [hrn, hrn1] using hst
        · have hmeq : m + 1 = v.length := by omega
          have hmod1 : (n + 1 - u.length) % v.length = 0 := by
            rw [hdiv, hmeq, ← Nat.mul_succ, Nat.mul_mod_right]
          have hlast : (⟨m, hm⟩ : Fin v.length).succ = Fin.last v.length := by ext; simp [hmeq]
          rw [hlast, hslast] at hst
          have hrn1 : r (n + 1) = qf := by
            dsimp only [r]
            rw [dite_eq_right (fun h ↦ absurd h hnot_n1)]
            simpa [hmod1] using hs0
          have hrn : r n = s ⟨m, by omega⟩ := by
            dsimp only [r]; exact dite_eq_right (fun h ↦ absurd h hnot_n)
          simpa [hrn, hrn1, Fin.castSucc] using hst
  refine ⟨q₀, hq₀, r, ⟨hr0, hrstep⟩, ?_⟩
  intro N
  let j := u.length + N * v.length
  have hjN : N ≤ j := (Nat.le_mul_of_pos_right N hvpos).trans (Nat.le_add_left _ _)
  have hjnot : ¬(j < u.length) := by omega
  have hmodj : (j - u.length) % v.length = 0 := by
    rw [show j - u.length = N * v.length by omega, Nat.mul_mod_left]
  refine ⟨j, hjN, ?_⟩
  dsimp only [r]
  split_ifs
  have hzero : (⟨(j - u.length) % v.length,
      Nat.lt_of_lt_of_le (Nat.mod_lt _ hvpos) (Nat.le_succ _)⟩ : Fin (v.length + 1)) = 0 :=
    Fin.ext (by simp [hmodj])
  rw [hzero, hs0]
  exact hqf

/-- Every nonempty Büchi-recognizable ω-language contains an ultimately periodic lasso word
`lassoWord u v hv`. -/
theorem exists_lassoWord_mem_of_isBuchiRecognizable_nonempty {α : Type u}
    {L : Set (ℕ → α)} (hL : NBA.IsBuchiRecognizable L) (hne : L.Nonempty) :
    ∃ (u v : List α) (hv : v ≠ []), lassoWord u v hv ∈ L := by
  rcases hL with ⟨σ, _, A, rfl⟩
  rcases hne with ⟨w, q₀, hq₀, hacc⟩
  have hmem : q₀ ∈ A.nonemptyStates := ⟨w, hacc⟩
  rcases (A.mem_nonemptyStates_iff_exists_lasso q₀).mp hmem with
    ⟨qf, hqf, ⟨u, hu⟩, ⟨v, hv, hvrun⟩⟩
  exact ⟨u, v, hv, lassoWord_mem_language_of_hasFiniteRun A hq₀ hqf hv hu hvrun⟩

/-- Every nonempty Büchi-recognizable ω-language contains an ultimately periodic word. -/
theorem exists_isUltimatelyPeriodic_of_isBuchiRecognizable_nonempty {α : Type u}
    {L : Set (ℕ → α)} (hL : NBA.IsBuchiRecognizable L) (hne : L.Nonempty) :
    ∃ w ∈ L, IsUltimatelyPeriodic w := by
  rcases exists_lassoWord_mem_of_isBuchiRecognizable_nonempty hL hne with ⟨u, v, hv, hw⟩
  exact ⟨lassoWord u v hv, hw, u, v, hv, rfl⟩

/-- Büchi's ultimately periodic equivalence theorem: any two Büchi-recognizable ω-languages over
`α` that agree on all lasso words `lassoWord u v hv` are equal. -/
theorem eq_of_isBuchiRecognizable_agree_on_lasso {α : Type u} {L₁ L₂ : Set (ℕ → α)}
    (h₁ : NBA.IsBuchiRecognizable L₁) (h₂ : NBA.IsBuchiRecognizable L₂)
    (hagree : ∀ (u v : List α) (hv : v ≠ []), lassoWord u v hv ∈ L₁ ↔ lassoWord u v hv ∈ L₂) :
    L₁ = L₂ := by
  ext w
  constructor
  · intro hw₁
    by_contra hw₂
    have hdiff := isBuchiRecognizable_sdiff h₁ h₂
    rcases exists_lassoWord_mem_of_isBuchiRecognizable_nonempty hdiff ⟨w, hw₁, hw₂⟩ with
      ⟨u, v, hv, hmem⟩
    exact hmem.right ((hagree u v hv).mp hmem.left)
  · intro hw₂
    by_contra hw₁
    have hdiff := isBuchiRecognizable_sdiff h₂ h₁
    rcases exists_lassoWord_mem_of_isBuchiRecognizable_nonempty hdiff ⟨w, hw₂, hw₁⟩ with
      ⟨u, v, hv, hmem⟩
    exact hmem.right ((hagree u v hv).mpr hmem.left)

/-- Büchi's ultimately periodic equivalence theorem phrased via `IsUltimatelyPeriodic`. -/
theorem eq_of_isBuchiRecognizable_agree_on_isUltimatelyPeriodic {α : Type u}
    {L₁ L₂ : Set (ℕ → α)} (h₁ : NBA.IsBuchiRecognizable L₁) (h₂ : NBA.IsBuchiRecognizable L₂)
    (hagree : ∀ w : ℕ → α, IsUltimatelyPeriodic w → (w ∈ L₁ ↔ w ∈ L₂)) :
    L₁ = L₂ :=
  eq_of_isBuchiRecognizable_agree_on_lasso h₁ h₂ fun u v hv ↦
    hagree (lassoWord u v hv) ⟨u, v, hv, rfl⟩

end UltimatelyPeriodic

end PaperLib.Computability.Automata
