module

public import PaperLib.Computability.FormalLanguage.StarFreeRegex.GeneralizedExpressions
public import PaperLib.GroupTheory.Monoid.SyntacticVarietyEilenberg.AperiodicSyntacticVariety
public import PaperLib.Logic.SecondOrder.BuchiElgotTrakhtenbrot.WordMSOAutomata

import PaperLib.Logic.SecondOrder.BuchiElgotTrakhtenbrot.StarFreeAperiodic
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Computability.Language
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# First-Order Logic on Finite Words and the Schützenberger–McNaughton–Papert Theorem

This module proves that star-free languages are definable in first-order logic
`FO(<, (P_a)_{a ∈ α})`, that every first-order definable language over a finite alphabet is
recognized by a finite aperiodic monoid (via Ehrenfeucht–Fraïssé games), and combines these with
Schützenberger's theorem to establish the full three-way Schützenberger–McNaughton–Papert
equivalence and a concrete strict separation `FO < MSO`, under standard Lean axioms.

## Main results

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.wordFO_isDefinable_of_isStarFree`:
  star-free languages are first-order definable.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.aperiodicMonoidRecognizable_of_wordFO`:
  first-order definable languages over finite alphabets are recognized by finite aperiodic monoids.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.wordFO_isDefinable_iff_isStarFree`:
  McNaughton–Papert equivalence (`FO(<, (P_a)_{a ∈ α})` ↔ star-free).
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.isStarFree_iff_aperiodicMonoidRecognizable`:
  Schützenberger equivalence (star-free ↔ finite aperiodic monoid recognizable).
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.msoFirstOrder_aperiodic_schutzenberger`:
  combined three-way characterization (`FO ↔ Star-Free ∧ Aperiodic`).
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.exists_msoDefinable_not_wordFODefinable`:
  strict separation `FO < MSO` via even-length words over `Unit`.
-/

public section

universe u

open scoped Computability
open GroupTheory.SteinbergEilenbergWreath

namespace PaperLib.Logic.KripkeJoyalGentzenBuchi

/-! ## Section 1: Star-Free Languages are First-Order Definable -/

private def relLt {α : Type u} : ∀ {n : ℕ}, WordMSO α n 0 → WordMSO α (n + 1) 0
  | _, .lt i j => .lt i.castSucc j.castSucc
  | _, .eq i j => .eq i.castSucc j.castSucc
  | _, .letter a i => .letter a i.castSucc
  | _, .mem _ X => X.elim0
  | _, .bot => .bot
  | _, .imp φ ψ => .imp (relLt φ) (relLt ψ)
  | n, .exFO φ => .exFO (WordMSO.and (.lt 0 (Fin.last (n + 1))) (relLt φ))
  | _, .exSO _ => .bot

private def relGe {α : Type u} : ∀ {n : ℕ}, WordMSO α n 0 → WordMSO α (n + 1) 0
  | _, .lt i j => .lt i.castSucc j.castSucc
  | _, .eq i j => .eq i.castSucc j.castSucc
  | _, .letter a i => .letter a i.castSucc
  | _, .mem _ X => X.elim0
  | _, .bot => .bot
  | _, .imp φ ψ => .imp (relGe φ) (relGe ψ)
  | n, .exFO φ => .exFO (WordMSO.and (WordMSO.not (.lt 0 (Fin.last (n + 1)))) (relGe φ))
  | _, .exSO _ => .bot

private lemma relLt_isFirstOrder {α : Type u} :
    ∀ {n : ℕ} {φ : WordMSO α n 0}, φ.IsFirstOrder → (relLt φ).IsFirstOrder
  | _, .lt _ _, _ => by simp [relLt]
  | _, .eq _ _, _ => by simp [relLt]
  | _, .letter _ _, _ => by simp [relLt]
  | _, .mem _ X, _ => X.elim0
  | _, .bot, _ => by simp [relLt]
  | _, .imp φ ψ, h => by
      simp only [WordMSO.isFirstOrder_imp] at h
      simp [relLt, relLt_isFirstOrder h.1, relLt_isFirstOrder h.2]
  | _, .exFO φ, h => by
      simp only [WordMSO.isFirstOrder_exFO] at h
      simp [relLt, relLt_isFirstOrder h]
  | _, .exSO _, h => by simp at h

private lemma relGe_isFirstOrder {α : Type u} :
    ∀ {n : ℕ} {φ : WordMSO α n 0}, φ.IsFirstOrder → (relGe φ).IsFirstOrder
  | _, .lt _ _, _ => by simp [relGe]
  | _, .eq _ _, _ => by simp [relGe]
  | _, .letter _ _, _ => by simp [relGe]
  | _, .mem _ X, _ => X.elim0
  | _, .bot, _ => by simp [relGe]
  | _, .imp φ ψ, h => by
      simp only [WordMSO.isFirstOrder_imp] at h
      simp [relGe, relGe_isFirstOrder h.1, relGe_isFirstOrder h.2]
  | _, .exFO φ, h => by
      simp only [WordMSO.isFirstOrder_exFO] at h
      simp [relGe, relGe_isFirstOrder h]
  | _, .exSO _, h => by simp at h

private lemma cons_snoc_eq {α : Type*} {n : ℕ} (x y : α) (f : Fin n → α) :
    Fin.cons (α := fun _ => α) x (Fin.snoc (α := fun _ => α) f y) =
      Fin.snoc (α := fun _ => α) (Fin.cons (α := fun _ => α) x f) y := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change x = Fin.snoc (α := fun _ => α)
      (Fin.cons (α := fun _ => α) x f) y (0 : Fin (n + 1)).castSucc
    rw [Fin.snoc_castSucc, Fin.cons_zero]
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · change Fin.snoc (α := fun _ => α) f y (Fin.last n) =
        Fin.snoc (α := fun _ => α) (Fin.cons (α := fun _ => α) x f) y (Fin.last (n + 1))
      rw [Fin.snoc_last, Fin.snoc_last]
    · change Fin.snoc (α := fun _ => α) f y k.castSucc =
        Fin.snoc (α := fun _ => α) (Fin.cons (α := fun _ => α) x f) y k.succ.castSucc
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.cons_succ]

private lemma sat_relLt {α : Type u} {u v : List α} (p : Fin (u ++ v).length)
    (hp : p.1 = u.length) :
    ∀ {n : ℕ} (φ : WordMSO α n 0) (_ : φ.IsFirstOrder) (ρ : Fin n → Fin u.length),
      (relLt φ).Sat (u ++ v)
          (Fin.snoc (α := fun _ => Fin (u ++ v).length)
            (fun i => ⟨(ρ i).1, by rw [List.length_append]; omega⟩) p) Fin.elim0 ↔
        φ.Sat u ρ Fin.elim0
  | _, .lt i j, _, ρ => by simp only [relLt, WordMSO.sat_lt, Fin.snoc_castSucc]; exact Iff.rfl
  | _, .eq i j, _, ρ => by simp only [relLt, WordMSO.sat_eq, Fin.snoc_castSucc, Fin.ext_iff]
  | _, .letter a i, _, ρ => by
      simp only [relLt, WordMSO.sat_letter, Fin.snoc_castSucc]
      change (u ++ v)[(ρ i).1]'(by rw [List.length_append]; omega) = a ↔ u[(ρ i).1] = a
      rw [List.getElem_append_left (ρ i).2]
  | _, .mem _ X, _, _ => X.elim0
  | _, .bot, _, _ => by simp [relLt]
  | _, .imp φ ψ, hfo, ρ => by
      simp only [WordMSO.isFirstOrder_imp] at hfo
      simp only [relLt, WordMSO.sat_imp, sat_relLt p hp φ hfo.1 ρ, sat_relLt p hp ψ hfo.2 ρ]
  | _, .exFO φ, hfo, ρ => by
      simp only [WordMSO.isFirstOrder_exFO] at hfo
      simp only [relLt, WordMSO.sat_exFO, WordMSO.sat_and, WordMSO.sat_lt]
      constructor
      · rintro ⟨q, hq, hsat⟩
        have hqlt : q.1 < u.length := by
          have : q.1 < p.1 := by simpa [Fin.snoc_last] using hq
          omega
        let qu : Fin u.length := ⟨q.1, hqlt⟩
        refine ⟨qu, (sat_relLt p hp φ hfo (Fin.cons (α := fun _ => Fin u.length) qu ρ)).mp ?_⟩
        have heq : Fin.cons (α := fun _ => Fin (u ++ v).length) q
            (Fin.snoc (α := fun _ => Fin (u ++ v).length)
              (fun i => ⟨(ρ i).1, by rw [List.length_append]; omega⟩) p) =
            Fin.snoc (α := fun _ => Fin (u ++ v).length)
              (fun i => ⟨(Fin.cons (α := fun _ => Fin u.length) qu ρ i).1,
                by rw [List.length_append]; omega⟩) p := by
          rw [cons_snoc_eq]; congr 1; funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp [qu]
        rwa [← heq]
      · rintro ⟨q, hsat⟩
        let q' : Fin (u ++ v).length := ⟨q.1, by rw [List.length_append]; omega⟩
        refine ⟨q', by simp [Fin.snoc_last, Fin.lt_def, hp, q'], ?_⟩
        have heq : Fin.cons (α := fun _ => Fin (u ++ v).length) q'
            (Fin.snoc (α := fun _ => Fin (u ++ v).length)
              (fun i => ⟨(ρ i).1, by rw [List.length_append]; omega⟩) p) =
            Fin.snoc (α := fun _ => Fin (u ++ v).length)
              (fun i => ⟨(Fin.cons (α := fun _ => Fin u.length) q ρ i).1,
                by rw [List.length_append]; omega⟩) p := by
          rw [cons_snoc_eq]; congr 1; funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp [q']
        rw [heq]; exact (sat_relLt p hp φ hfo (Fin.cons (α := fun _ => Fin u.length) q ρ)).mpr hsat
  | _, .exSO _, hfo, _ => by simp at hfo

private lemma sat_relGe {α : Type u} {u v : List α} (p : Fin (u ++ v).length)
    (hp : p.1 = u.length) :
    ∀ {n : ℕ} (φ : WordMSO α n 0) (_ : φ.IsFirstOrder) (ρ : Fin n → Fin v.length),
      (relGe φ).Sat (u ++ v)
          (Fin.snoc (α := fun _ => Fin (u ++ v).length)
            (fun i => ⟨u.length + (ρ i).1, by rw [List.length_append]; omega⟩) p) Fin.elim0 ↔
        φ.Sat v ρ Fin.elim0
  | _, .lt i j, _, ρ => by simp only [relGe, WordMSO.sat_lt, Fin.snoc_castSucc, Fin.lt_def]; omega
  | _, .eq i j, _, ρ => by simp only [relGe, WordMSO.sat_eq, Fin.snoc_castSucc, Fin.ext_iff]; omega
  | _, .letter a i, _, ρ => by
      simp only [relGe, WordMSO.sat_letter, Fin.snoc_castSucc]
      change (u ++ v)[u.length + (ρ i).1]'(by rw [List.length_append]; omega) = a ↔ v[(ρ i).1] = a
      rw [List.getElem_append_right (Nat.le_add_right u.length _)]
      simp only [Nat.add_sub_cancel_left]
  | _, .mem _ X, _, _ => X.elim0
  | _, .bot, _, _ => by simp [relGe]
  | _, .imp φ ψ, hfo, ρ => by
      simp only [WordMSO.isFirstOrder_imp] at hfo
      simp only [relGe, WordMSO.sat_imp, sat_relGe p hp φ hfo.1 ρ, sat_relGe p hp ψ hfo.2 ρ]
  | _, .exFO φ, hfo, ρ => by
      simp only [WordMSO.isFirstOrder_exFO] at hfo
      simp only [relGe, WordMSO.sat_exFO, WordMSO.sat_and, WordMSO.sat_not, WordMSO.sat_lt]
      constructor
      · rintro ⟨q, hq, hsat⟩
        have hqge : u.length ≤ q.1 := by
          have : ¬ q.1 < p.1 := by simpa [Fin.snoc_last] using hq
          omega
        have hqlt : q.1 - u.length < v.length := by
          have hq2 : q.1 < u.length + v.length := (List.length_append) ▸ q.2; omega
        let qv : Fin v.length := ⟨q.1 - u.length, hqlt⟩
        refine ⟨qv, (sat_relGe p hp φ hfo (Fin.cons (α := fun _ => Fin v.length) qv ρ)).mp ?_⟩
        have heq : Fin.cons (α := fun _ => Fin (u ++ v).length) q
            (Fin.snoc (α := fun _ => Fin (u ++ v).length)
              (fun i => ⟨u.length + (ρ i).1, by rw [List.length_append]; omega⟩) p) =
            Fin.snoc (α := fun _ => Fin (u ++ v).length)
              (fun i => ⟨u.length + (Fin.cons (α := fun _ => Fin v.length) qv ρ i).1,
                by rw [List.length_append]; omega⟩) p := by
          rw [cons_snoc_eq]; congr 1; funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [qv, Nat.add_sub_of_le hqge]
          · simp
        rwa [← heq]
      · rintro ⟨q, hsat⟩
        let q' : Fin (u ++ v).length := ⟨u.length + q.1, by rw [List.length_append]; omega⟩
        refine ⟨q', by simp [Fin.snoc_last, Fin.lt_def, hp, q'], ?_⟩
        have heq : Fin.cons (α := fun _ => Fin (u ++ v).length) q'
            (Fin.snoc (α := fun _ => Fin (u ++ v).length)
              (fun i => ⟨u.length + (ρ i).1, by rw [List.length_append]; omega⟩) p) =
            Fin.snoc (α := fun _ => Fin (u ++ v).length)
              (fun i => ⟨u.length + (Fin.cons (α := fun _ => Fin v.length) q ρ i).1,
                by rw [List.length_append]; omega⟩) p := by
          rw [cons_snoc_eq]; congr 1; funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> simp [q']
        rw [heq]; exact (sat_relGe p hp φ hfo (Fin.cons (α := fun _ => Fin v.length) q ρ)).mpr hsat
  | _, .exSO _, hfo, _ => by simp at hfo

private lemma wordFO_isDefinable_mul {α : Type u} {L₁ L₂ : Language α}
    (h₁ : WordFO.IsDefinable L₁) (h₂ : WordFO.IsDefinable L₂) :
    WordFO.IsDefinable (L₁ * L₂) := by
  classical
  obtain ⟨φ₁, hfo₁, rfl⟩ := (WordFO.isDefinable_def L₁).mp h₁
  obtain ⟨φ₂, hfo₂, rfl⟩ := (WordFO.isDefinable_def L₂).mp h₂
  rw [WordFO.isDefinable_def]
  let ψNil : WordMSO α 0 0 := if ([] : List α) ∈ WordMSO.lang φ₂ then φ₁ else .bot
  let ψSplit : WordMSO α 0 0 := .exFO (WordMSO.and (relLt φ₁) (relGe φ₂))
  refine ⟨ψNil.or ψSplit, ?_, ?_⟩
  · simp only [WordMSO.isFirstOrder_or, ψSplit, WordMSO.isFirstOrder_exFO,
      WordMSO.isFirstOrder_and]
    refine ⟨?_, relLt_isFirstOrder hfo₁, relGe_isFirstOrder hfo₂⟩
    by_cases h : ([] : List α) ∈ WordMSO.lang φ₂ <;> simp [ψNil, h, hfo₁]
  · ext w
    simp only [WordMSO.mem_lang, WordMSO.sat_or, ψSplit, WordMSO.sat_exFO, WordMSO.sat_and,
      Language.mem_mul]
    have hsplit : ∀ p : Fin w.length,
        ((relLt φ₁).Sat w (Fin.cons p Fin.elim0) Fin.elim0 ∧
          (relGe φ₂).Sat w (Fin.cons p Fin.elim0) Fin.elim0) ↔
        (w.take p.1 ∈ WordMSO.lang φ₁ ∧ w.drop p.1 ∈ WordMSO.lang φ₂) := by
      intro p
      have hw : w.take p.1 ++ w.drop p.1 = w := List.take_append_drop p.1 w
      have hlen : (w.take p.1).length = p.1 := List.length_take_of_le (Nat.le_of_lt p.2)
      let p' : Fin (w.take p.1 ++ w.drop p.1).length := ⟨p.1, by rw [hw]; exact p.2⟩
      have hsnoc1 : Fin.snoc (α := fun _ => Fin (w.take p.1 ++ w.drop p.1).length)
          (fun i : Fin 0 => ⟨(Fin.elim0 i : Fin (w.take p.1).length).1, i.elim0⟩) p' =
          Fin.cons p' Fin.elim0 := by
        funext i; fin_cases i; simp [Fin.snoc]
      have hsnoc2 : Fin.snoc (α := fun _ => Fin (w.take p.1 ++ w.drop p.1).length)
          (fun i : Fin 0 => ⟨(w.take p.1).length +
            (Fin.elim0 i : Fin (w.drop p.1).length).1, i.elim0⟩) p' =
          Fin.cons p' Fin.elim0 := by
        funext i; fin_cases i; simp [Fin.snoc]
      have h1 := sat_relLt (u := w.take p.1) (v := w.drop p.1) p' hlen.symm φ₁ hfo₁ Fin.elim0
      have h2 := sat_relGe (u := w.take p.1) (v := w.drop p.1) p' hlen.symm φ₂ hfo₂ Fin.elim0
      rw [hsnoc1] at h1; rw [hsnoc2] at h2
      have hcast : ∀ (ψ : WordMSO α 1 0) {w₁ w₂ : List α} (hw' : w₁ = w₂)
          (q₁ : Fin w₁.length) (q₂ : Fin w₂.length) (_ : q₁.1 = q₂.1),
          ψ.Sat w₁ (Fin.cons q₁ Fin.elim0) Fin.elim0 ↔
          ψ.Sat w₂ (Fin.cons q₂ Fin.elim0) Fin.elim0 := by
        intro ψ w₁ w₂ hw' q₁ q₂ hq; subst hw'
        have : q₁ = q₂ := Fin.ext hq; subst this; exact Iff.rfl
      rw [hcast (relLt φ₁) hw.symm p p' rfl, hcast (relGe φ₂) hw.symm p p' rfl, h1, h2]
      exact and_congr (WordMSO.mem_lang φ₁ _).symm (WordMSO.mem_lang φ₂ _).symm
    simp only [hsplit]
    constructor
    · rintro (h | ⟨p, h1, h2⟩)
      · by_cases hnil : ([] : List α) ∈ WordMSO.lang φ₂
        · simp only [ψNil, hnil, ↓reduceIte] at h
          exact ⟨w, h, [], (WordMSO.mem_lang φ₂ []).mp hnil, List.append_nil w⟩
        · simp only [ψNil, hnil, ↓reduceIte, WordMSO.sat_bot] at h
      · exact ⟨w.take p.1, (WordMSO.mem_lang φ₁ _).mp h1, w.drop p.1,
          (WordMSO.mem_lang φ₂ _).mp h2, List.take_append_drop p.1 w⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      cases v with
      | nil =>
        left
        have hv' : ([] : List α) ∈ WordMSO.lang φ₂ := (WordMSO.mem_lang φ₂ []).mpr hv
        rw [List.append_nil]
        simp only [ψNil, hv', ↓reduceIte]
        exact hu
      | cons a v' =>
        right
        refine ⟨⟨u.length, by rw [List.length_append, List.length_cons]; omega⟩, ?_, ?_⟩
        · simpa [List.take_left, WordMSO.mem_lang] using hu
        · simpa [List.drop_left, WordMSO.mem_lang] using hv

/-- Every star-free language is definable in first-order logic `FO(<, (P_a)_{a ∈ α})`. -/
theorem wordFO_isDefinable_of_isStarFree {α : Type u} {L : Language α}
    (hL : Language.IsStarFree L) : WordFO.IsDefinable L := by
  obtain ⟨R, hR, rfl⟩ := (Language.isStarFree_def L).mp hL
  clear hL
  induction R with
  | zero =>
    rw [WordFO.isDefinable_def]
    refine ⟨.bot, by simp, ?_⟩
    ext w
    rw [WordMSO.mem_lang, GeneralizedRegularExpression.zero_eq,
      GeneralizedRegularExpression.matches'_zero]
    change (WordMSO.bot : WordMSO α 0 0).Sat w Fin.elim0 Fin.elim0 ↔ w ∈ (∅ : Set (List α))
    simp
  | epsilon =>
    rw [WordFO.isDefinable_def]
    refine ⟨WordMSO.not (.exFO .top), by simp, ?_⟩
    ext w
    simp only [WordMSO.mem_lang, WordMSO.sat_not, WordMSO.sat_exFO, WordMSO.sat_top,
      exists_true_iff_nonempty, GeneralizedRegularExpression.epsilon_eq,
      GeneralizedRegularExpression.matches'_one, Language.mem_one]
    cases w <;> simp
  | char a =>
    rw [WordFO.isDefinable_def]
    refine ⟨.exFO (WordMSO.and (.letter a 0) (.allFO (.eq 0 1))), by simp, ?_⟩
    ext w
    simp only [WordMSO.mem_lang, WordMSO.sat_exFO, WordMSO.sat_and, WordMSO.sat_letter,
      WordMSO.sat_allFO, WordMSO.sat_eq, Fin.cons_zero, Fin.cons_one,
      GeneralizedRegularExpression.matches'_char]
    change (∃ p : Fin w.length, w[p] = a ∧ ∀ q : Fin w.length, q = p) ↔ w = [a]
    constructor
    · rintro ⟨p, ha, hall⟩
      cases w with
      | nil => exact p.elim0
      | cons b w' =>
        cases w' with
        | nil =>
          have hp0 : p = 0 := Fin.eq_zero p
          subst hp0
          have hba : b = a := ha
          rw [hba]
        | cons c w'' =>
          have h01 : (⟨0, by simp⟩ : Fin (b :: c :: w'').length) =
              ⟨1, by simp⟩ := (hall ⟨0, by simp⟩).trans (hall ⟨1, by simp⟩).symm
          have h01' : (0 : ℕ) = 1 := congrArg Fin.val h01
          omega
    · rintro rfl
      exact ⟨0, rfl, fun q => Fin.eq_zero q⟩
  | plus P Q ihP ihQ =>
    rw [GeneralizedRegularExpression.plus_eq] at hR ⊢
    obtain ⟨hP, hQ⟩ := GeneralizedRegularExpression.isStarFree_add.mp hR
    obtain ⟨φ, hfoφ, hφ⟩ := (WordFO.isDefinable_def _).mp (ihP hP)
    obtain ⟨ψ, hfoψ, hψ⟩ := (WordFO.isDefinable_def _).mp (ihQ hQ)
    rw [WordFO.isDefinable_def]
    refine ⟨φ.or ψ, WordMSO.isFirstOrder_or.mpr ⟨hfoφ, hfoψ⟩, ?_⟩
    rw [GeneralizedRegularExpression.matches'_add, ← hφ, ← hψ]
    ext w; rw [Language.mem_add]; simp
  | comp P Q ihP ihQ =>
    rw [GeneralizedRegularExpression.comp_eq] at hR ⊢
    obtain ⟨hP, hQ⟩ := GeneralizedRegularExpression.isStarFree_mul.mp hR
    rw [GeneralizedRegularExpression.matches'_mul]
    exact wordFO_isDefinable_mul (ihP hP) (ihQ hQ)
  | star P => exact absurd hR (GeneralizedRegularExpression.isStarFree_star P)
  | neg P ihP =>
    obtain ⟨φ, hfoφ, hφ⟩ := (WordFO.isDefinable_def _).mp
      (ihP (GeneralizedRegularExpression.isStarFree_neg.mp hR))
    rw [WordFO.isDefinable_def]
    refine ⟨φ.not, WordMSO.isFirstOrder_not.mpr hfoφ, ?_⟩
    rw [GeneralizedRegularExpression.matches'_neg, ← hφ]
    ext w
    change w ∈ (WordMSO.lang φ.not : Set (List α)) ↔ w ∉ (WordMSO.lang φ : Set (List α))
    simp

/-! ## Section 2: First-Order Definable Languages Have Finite Aperiodic Monoids (EF Games) -/

private def foDepth {α : Type u} : ∀ {n : ℕ}, WordMSO α n 0 → ℕ
  | _, .lt _ _ | _, .eq _ _ | _, .letter _ _ | _, .mem _ _ | _, .bot | _, .exSO _ => 0
  | _, .imp φ ψ => max (foDepth φ) (foDepth ψ)
  | _, .exFO φ => foDepth φ + 1

private def EFEquiv {α : Type u} : ∀ (_k n : ℕ) (w₁ w₂ : List α),
    (Fin n → Fin w₁.length) → (Fin n → Fin w₂.length) → Prop
  | 0, _, w₁, w₂, ρ₁, ρ₂ =>
      (∀ i j, ρ₁ i < ρ₁ j ↔ ρ₂ i < ρ₂ j) ∧
      (∀ i j, ρ₁ i = ρ₁ j ↔ ρ₂ i = ρ₂ j) ∧
      (∀ i, w₁[ρ₁ i] = w₂[ρ₂ i])
  | k + 1, _, w₁, w₂, ρ₁, ρ₂ =>
      EFEquiv 0 _ w₁ w₂ ρ₁ ρ₂ ∧
      (∀ p₁ : Fin w₁.length, ∃ p₂ : Fin w₂.length,
        EFEquiv k _ w₁ w₂ (Fin.cons p₁ ρ₁) (Fin.cons p₂ ρ₂)) ∧
      (∀ p₂ : Fin w₂.length, ∃ p₁ : Fin w₁.length,
        EFEquiv k _ w₁ w₂ (Fin.cons p₁ ρ₁) (Fin.cons p₂ ρ₂))

private lemma efEquiv_zero_iff {α : Type u} {n : ℕ} {w₁ w₂ : List α}
    {ρ₁ : Fin n → Fin w₁.length} {ρ₂ : Fin n → Fin w₂.length} :
    EFEquiv 0 n w₁ w₂ ρ₁ ρ₂ ↔
      (∀ i j, ρ₁ i < ρ₁ j ↔ ρ₂ i < ρ₂ j) ∧
      (∀ i j, ρ₁ i = ρ₁ j ↔ ρ₂ i = ρ₂ j) ∧
      (∀ i, w₁[ρ₁ i] = w₂[ρ₂ i]) := by simp [EFEquiv]

private lemma efEquiv_succ_iff {α : Type u} {k n : ℕ} {w₁ w₂ : List α}
    {ρ₁ : Fin n → Fin w₁.length} {ρ₂ : Fin n → Fin w₂.length} :
    EFEquiv (k + 1) n w₁ w₂ ρ₁ ρ₂ ↔
      EFEquiv 0 n w₁ w₂ ρ₁ ρ₂ ∧
      (∀ p₁ : Fin w₁.length, ∃ p₂ : Fin w₂.length,
        EFEquiv k (n + 1) w₁ w₂ (Fin.cons p₁ ρ₁) (Fin.cons p₂ ρ₂)) ∧
      (∀ p₂ : Fin w₂.length, ∃ p₁ : Fin w₁.length,
        EFEquiv k (n + 1) w₁ w₂ (Fin.cons p₁ ρ₁) (Fin.cons p₂ ρ₂)) := by simp [EFEquiv]

private lemma efEquiv_refl {α : Type u} :
    ∀ (k n : ℕ) (w : List α) (ρ : Fin n → Fin w.length), EFEquiv k n w w ρ ρ
  | 0, _, _, _ => efEquiv_zero_iff.mpr ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl⟩
  | k + 1, _, w, ρ =>
      efEquiv_succ_iff.mpr ⟨efEquiv_refl 0 _ w ρ,
        fun p => ⟨p, efEquiv_refl k _ w (Fin.cons p ρ)⟩,
        fun p => ⟨p, efEquiv_refl k _ w (Fin.cons p ρ)⟩⟩

private lemma efEquiv_symm {α : Type u} :
    ∀ {k n : ℕ} {w₁ w₂ : List α} {ρ₁ : Fin n → Fin w₁.length} {ρ₂ : Fin n → Fin w₂.length},
      EFEquiv k n w₁ w₂ ρ₁ ρ₂ → EFEquiv k n w₂ w₁ ρ₂ ρ₁
  | 0, _, _, _, _, _, h => by
      obtain ⟨h1, h2, h3⟩ := efEquiv_zero_iff.mp h
      exact efEquiv_zero_iff.mpr
        ⟨fun i j => (h1 i j).symm, fun i j => (h2 i j).symm, fun i => (h3 i).symm⟩
  | _ + 1, _, _, _, _, _, h => by
      obtain ⟨h0, hf, hb⟩ := efEquiv_succ_iff.mp h
      exact efEquiv_succ_iff.mpr ⟨efEquiv_symm h0,
        fun p₂ => let ⟨p₁, hp⟩ := hb p₂; ⟨p₁, efEquiv_symm hp⟩,
        fun p₁ => let ⟨p₂, hp⟩ := hf p₁; ⟨p₂, efEquiv_symm hp⟩⟩

private lemma efEquiv_trans {α : Type u} :
    ∀ {k n : ℕ} {w₁ w₂ w₃ : List α} {ρ₁ : Fin n → Fin w₁.length}
      {ρ₂ : Fin n → Fin w₂.length} {ρ₃ : Fin n → Fin w₃.length},
      EFEquiv k n w₁ w₂ ρ₁ ρ₂ → EFEquiv k n w₂ w₃ ρ₂ ρ₃ → EFEquiv k n w₁ w₃ ρ₁ ρ₃
  | 0, _, _, _, _, _, _, _, ha, hb => by
      obtain ⟨a1, a2, a3⟩ := efEquiv_zero_iff.mp ha
      obtain ⟨b1, b2, b3⟩ := efEquiv_zero_iff.mp hb
      exact efEquiv_zero_iff.mpr
        ⟨fun i j => (a1 i j).trans (b1 i j),
         fun i j => (a2 i j).trans (b2 i j),
         fun i => (a3 i).trans (b3 i)⟩
  | _ + 1, _, _, _, _, _, _, _, ha, hb => by
      obtain ⟨a0, af, ab⟩ := efEquiv_succ_iff.mp ha
      obtain ⟨b0, bf, bb⟩ := efEquiv_succ_iff.mp hb
      exact efEquiv_succ_iff.mpr ⟨efEquiv_trans a0 b0,
        fun p₁ => let ⟨p₂, hp12⟩ := af p₁; let ⟨p₃, hp23⟩ := bf p₂; ⟨p₃, efEquiv_trans hp12 hp23⟩,
        fun p₃ => let ⟨p₂, hp23⟩ := bb p₃; let ⟨p₁, hp12⟩ := ab p₂; ⟨p₁, efEquiv_trans hp12 hp23⟩⟩

private lemma efEquiv_mono {α : Type u} :
    ∀ {k₁ k₂ n : ℕ} {w₁ w₂ : List α} {ρ₁ : Fin n → Fin w₁.length} {ρ₂ : Fin n → Fin w₂.length},
      k₁ ≤ k₂ → EFEquiv k₂ n w₁ w₂ ρ₁ ρ₂ → EFEquiv k₁ n w₁ w₂ ρ₁ ρ₂
  | 0, 0, _, _, _, _, _, _, h => h
  | 0, _ + 1, _, _, _, _, _, _, h => (efEquiv_succ_iff.mp h).1
  | _ + 1, 0, _, _, _, _, _, hle, _ => absurd hle (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, _, _, _, _, _, hle, h => by
      obtain ⟨h0, hf, hb⟩ := efEquiv_succ_iff.mp h
      exact efEquiv_succ_iff.mpr ⟨h0,
        fun p₁ => let ⟨p₂, hp⟩ := hf p₁; ⟨p₂, efEquiv_mono (Nat.le_of_succ_le_succ hle) hp⟩,
        fun p₂ => let ⟨p₁, hp⟩ := hb p₂; ⟨p₁, efEquiv_mono (Nat.le_of_succ_le_succ hle) hp⟩⟩

private lemma efEquiv_reindex {α : Type u} :
    ∀ {k n m : ℕ} {w₁ w₂ : List α} {ρ₁ : Fin n → Fin w₁.length} {ρ₂ : Fin n → Fin w₂.length}
      (σ : Fin m → Fin n),
      EFEquiv k n w₁ w₂ ρ₁ ρ₂ → EFEquiv k m w₁ w₂ (ρ₁ ∘ σ) (ρ₂ ∘ σ)
  | 0, _, _, _, _, _, _, σ, h => by
      obtain ⟨h1, h2, h3⟩ := efEquiv_zero_iff.mp h
      exact efEquiv_zero_iff.mpr
        ⟨fun i j => h1 (σ i) (σ j), fun i j => h2 (σ i) (σ j), fun i => h3 (σ i)⟩
  | _ + 1, _, _, _, _, _, _, σ, h => by
      obtain ⟨h0, hf, hb⟩ := efEquiv_succ_iff.mp h
      refine efEquiv_succ_iff.mpr ⟨efEquiv_reindex σ h0, fun p₁ => ?_, fun p₂ => ?_⟩
      · obtain ⟨p₂, hp⟩ := hf p₁
        refine ⟨p₂, ?_⟩
        have hr := efEquiv_reindex (Fin.cons (0 : Fin _) (fun i => (σ i).succ)) hp
        convert hr using 1 <;> (funext i; refine Fin.cases rfl (fun _ => rfl) i)
      · obtain ⟨p₁, hp⟩ := hb p₂
        refine ⟨p₁, ?_⟩
        have hr := efEquiv_reindex (Fin.cons (0 : Fin _) (fun i => (σ i).succ)) hp
        convert hr using 1 <;> (funext i; refine Fin.cases rfl (fun _ => rfl) i)

private lemma sat_iff_of_efEquiv {α : Type u} :
    ∀ {n k : ℕ} (φ : WordMSO α n 0) (_ : φ.IsFirstOrder) (_ : foDepth φ ≤ k)
      {w₁ w₂ : List α} {ρ₁ : Fin n → Fin w₁.length} {ρ₂ : Fin n → Fin w₂.length},
      EFEquiv k n w₁ w₂ ρ₁ ρ₂ → (φ.Sat w₁ ρ₁ Fin.elim0 ↔ φ.Sat w₂ ρ₂ Fin.elim0)
  | _, k, .lt i j, _, _, _, _, _, _, heq => by
      rw [WordMSO.sat_lt, WordMSO.sat_lt]
      exact (efEquiv_zero_iff.mp (efEquiv_mono (Nat.zero_le k) heq)).1 i j
  | _, k, .eq i j, _, _, _, _, _, _, heq => by
      rw [WordMSO.sat_eq, WordMSO.sat_eq]
      exact (efEquiv_zero_iff.mp (efEquiv_mono (Nat.zero_le k) heq)).2.1 i j
  | _, k, .letter a i, _, _, _, _, _, _, heq => by
      simp only [WordMSO.sat_letter,
        (efEquiv_zero_iff.mp (efEquiv_mono (Nat.zero_le k) heq)).2.2 i]
  | _, _, .mem _ X, _, _, _, _, _, _, _ => X.elim0
  | _, _, .bot, _, _, _, _, _, _, _ => by simp
  | _, _, .imp φ ψ, hfo, hd, _, _, _, _, heq => by
      simp only [WordMSO.isFirstOrder_imp] at hfo
      simp only [foDepth, Nat.max_le] at hd
      simp only [WordMSO.sat_imp,
        sat_iff_of_efEquiv φ hfo.1 hd.1 heq, sat_iff_of_efEquiv ψ hfo.2 hd.2 heq]
  | _, 0, .exFO φ, _, hd, _, _, _, _, _ => by
      simp only [foDepth] at hd; exact absurd hd (Nat.not_succ_le_zero _)
  | _, k + 1, .exFO φ, hfo, hd, _, _, _, _, heq => by
      simp only [WordMSO.isFirstOrder_exFO] at hfo
      obtain ⟨_, hf, hb⟩ := efEquiv_succ_iff.mp heq
      simp only [foDepth] at hd
      have hd' : foDepth φ ≤ k := Nat.le_of_succ_le_succ hd
      simp only [WordMSO.sat_exFO]
      exact ⟨fun ⟨p₁, hp₁⟩ => let ⟨p₂, h⟩ := hf p₁; ⟨p₂, (sat_iff_of_efEquiv φ hfo hd' h).mp hp₁⟩,
        fun ⟨p₂, hp₂⟩ => let ⟨p₁, h⟩ := hb p₂; ⟨p₁, (sat_iff_of_efEquiv φ hfo hd' h).mpr hp₂⟩⟩
  | _, _, .exSO _, hfo, _, _, _, _, _, _ => by simp at hfo

private def combineVal {α : Type u} (u v : List α) {nL nR : ℕ}
    (ρL : Fin nL → Fin u.length) (ρR : Fin nR → Fin v.length) :
    Fin (nL + nR) → Fin (u ++ v).length :=
  Fin.addCases (fun i => ⟨(ρL i).1, by rw [List.length_append]; omega⟩)
    (fun j => ⟨u.length + (ρR j).1, by rw [List.length_append]; omega⟩)

private lemma efEquiv_append_aux {α : Type u} :
    ∀ (k : ℕ) {nL nR : ℕ} {u₁ u₂ v₁ v₂ : List α}
      {ρL₁ : Fin nL → Fin u₁.length} {ρL₂ : Fin nL → Fin u₂.length}
      {ρR₁ : Fin nR → Fin v₁.length} {ρR₂ : Fin nR → Fin v₂.length},
      EFEquiv k nL u₁ u₂ ρL₁ ρL₂ → EFEquiv k nR v₁ v₂ ρR₁ ρR₂ →
        EFEquiv k (nL + nR) (u₁ ++ v₁) (u₂ ++ v₂)
          (combineVal u₁ v₁ ρL₁ ρR₁) (combineVal u₂ v₂ ρL₂ ρR₂)
  | 0, nL, nR, u₁, u₂, v₁, v₂, ρL₁, ρL₂, ρR₁, ρR₂, hL, hR => by
      obtain ⟨l1, l2, l3⟩ := efEquiv_zero_iff.mp hL
      obtain ⟨r1, r2, r3⟩ := efEquiv_zero_iff.mp hR
      refine efEquiv_zero_iff.mpr ⟨fun i j => ?_, fun i j => ?_, fun i => ?_⟩
      · refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
          · simp only [combineVal, Fin.addCases_left, Fin.lt_def]
            exact l1 i₁ j₁
          · simp only [combineVal, Fin.addCases_left, Fin.addCases_right, Fin.lt_def]
            have h1 := (ρL₁ i₁).2; have h2 := (ρL₂ i₁).2; omega
        · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
          · simp only [combineVal, Fin.addCases_left, Fin.addCases_right, Fin.lt_def]
            have h1 := (ρL₁ j₁).2; have h2 := (ρL₂ j₁).2; omega
          · simp only [combineVal, Fin.addCases_right, Fin.lt_def]
            have := r1 i₂ j₂; simp only [Fin.lt_def] at this; omega
      · refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
          · simp only [combineVal, Fin.addCases_left, Fin.ext_iff]
            exact Fin.ext_iff.symm.trans ((l2 i₁ j₁).trans Fin.ext_iff)
          · simp only [combineVal, Fin.addCases_left, Fin.addCases_right, Fin.ext_iff]
            have h1 := (ρL₁ i₁).2; have h2 := (ρL₂ i₁).2; omega
        · refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
          · simp only [combineVal, Fin.addCases_left, Fin.addCases_right, Fin.ext_iff]
            have h1 := (ρL₁ j₁).2; have h2 := (ρL₂ j₁).2; omega
          · simp only [combineVal, Fin.addCases_right, Fin.ext_iff]
            have := r2 i₂ j₂; simp only [Fin.ext_iff] at this; omega
      · refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
        · simp only [combineVal, Fin.addCases_left]
          change (u₁ ++ v₁)[(ρL₁ i₁).1]'(by rw [List.length_append]; omega) =
            (u₂ ++ v₂)[(ρL₂ i₁).1]'(by rw [List.length_append]; omega)
          rw [List.getElem_append_left (ρL₁ i₁).2, List.getElem_append_left (ρL₂ i₁).2]
          exact l3 i₁
        · simp only [combineVal, Fin.addCases_right]
          change (u₁ ++ v₁)[u₁.length + (ρR₁ i₂).1]'(by rw [List.length_append]; omega) =
            (u₂ ++ v₂)[u₂.length + (ρR₂ i₂).1]'(by rw [List.length_append]; omega)
          rw [List.getElem_append_right (Nat.le_add_right u₁.length _),
            List.getElem_append_right (Nat.le_add_right u₂.length _)]
          simp only [Nat.add_sub_cancel_left]; exact r3 i₂
  | k + 1, nL, nR, u₁, u₂, v₁, v₂, ρL₁, ρL₂, ρR₁, ρR₂, hL, hR => by
      obtain ⟨hL0, hLf, hLb⟩ := efEquiv_succ_iff.mp hL
      obtain ⟨hR0, hRf, hRb⟩ := efEquiv_succ_iff.mp hR
      refine efEquiv_succ_iff.mpr ⟨efEquiv_append_aux 0 hL0 hR0, fun p₁ => ?_, fun p₂ => ?_⟩
      · by_cases hp : p₁.1 < u₁.length
        · obtain ⟨q₂, hq⟩ := hLf ⟨p₁.1, hp⟩
          let p₂ : Fin (u₂ ++ v₂).length := ⟨q₂.1, by rw [List.length_append]; omega⟩
          refine ⟨p₂, ?_⟩
          have ih := efEquiv_append_aux k hq (efEquiv_mono (Nat.le_succ k) hR)
          let σ : Fin (nL + nR + 1) → Fin ((nL + 1) + nR) :=
            Fin.cases (Fin.castAdd nR 0)
              (Fin.addCases (fun a => Fin.castAdd nR a.succ) (fun b => Fin.natAdd (nL + 1) b))
          convert efEquiv_reindex σ ih using 1 <;>
            · funext i; apply Fin.ext
              refine Fin.cases ?_ (Fin.addCases (fun a => ?_) (fun b => ?_)) i
              · simp [σ, combineVal, p₂]
              · simp [σ, combineVal]
              · simp [σ, combineVal]
        · have hp2 : p₁.1 < u₁.length + v₁.length := (List.length_append) ▸ p₁.2
          have hlt : p₁.1 - u₁.length < v₁.length := by omega
          obtain ⟨q₂, hq⟩ := hRf ⟨p₁.1 - u₁.length, hlt⟩
          let p₂ : Fin (u₂ ++ v₂).length := ⟨u₂.length + q₂.1, by rw [List.length_append]; omega⟩
          refine ⟨p₂, ?_⟩
          have ih := efEquiv_append_aux k (efEquiv_mono (Nat.le_succ k) hL) hq
          let σ : Fin (nL + nR + 1) → Fin (nL + (nR + 1)) :=
            Fin.cases (Fin.natAdd nL 0)
              (Fin.addCases (fun a => Fin.castAdd (nR + 1) a) (fun b => Fin.natAdd nL b.succ))
          convert efEquiv_reindex σ ih using 1 <;>
            · funext i; apply Fin.ext
              refine Fin.cases ?_ (Fin.addCases (fun a => ?_) (fun b => ?_)) i
              · simp [σ, combineVal, p₂, Nat.add_sub_of_le (Nat.not_lt.mp hp)]
              · simp [σ, combineVal]
              · simp [σ, combineVal]
      · by_cases hp : p₂.1 < u₂.length
        · obtain ⟨q₁, hq⟩ := hLb ⟨p₂.1, hp⟩
          let p₁ : Fin (u₁ ++ v₁).length := ⟨q₁.1, by rw [List.length_append]; omega⟩
          refine ⟨p₁, ?_⟩
          have ih := efEquiv_append_aux k hq (efEquiv_mono (Nat.le_succ k) hR)
          let σ : Fin (nL + nR + 1) → Fin ((nL + 1) + nR) :=
            Fin.cases (Fin.castAdd nR 0)
              (Fin.addCases (fun a => Fin.castAdd nR a.succ) (fun b => Fin.natAdd (nL + 1) b))
          convert efEquiv_reindex σ ih using 1 <;>
            · funext i; apply Fin.ext
              refine Fin.cases ?_ (Fin.addCases (fun a => ?_) (fun b => ?_)) i
              · simp [σ, combineVal, p₁]
              · simp [σ, combineVal]
              · simp [σ, combineVal]
        · have hp2 : p₂.1 < u₂.length + v₂.length := (List.length_append) ▸ p₂.2
          have hlt : p₂.1 - u₂.length < v₂.length := by omega
          obtain ⟨q₁, hq⟩ := hRb ⟨p₂.1 - u₂.length, hlt⟩
          let p₁ : Fin (u₁ ++ v₁).length := ⟨u₁.length + q₁.1, by rw [List.length_append]; omega⟩
          refine ⟨p₁, ?_⟩
          have ih := efEquiv_append_aux k (efEquiv_mono (Nat.le_succ k) hL) hq
          let σ : Fin (nL + nR + 1) → Fin (nL + (nR + 1)) :=
            Fin.cases (Fin.natAdd nL 0)
              (Fin.addCases (fun a => Fin.castAdd (nR + 1) a) (fun b => Fin.natAdd nL b.succ))
          convert efEquiv_reindex σ ih using 1 <;>
            · funext i; apply Fin.ext
              refine Fin.cases ?_ (Fin.addCases (fun a => ?_) (fun b => ?_)) i
              · simp [σ, combineVal, p₁, Nat.add_sub_of_le (Nat.not_lt.mp hp)]
              · simp [σ, combineVal]
              · simp [σ, combineVal]

private lemma efEquiv_append0 {α : Type u} {k : ℕ} {u₁ u₂ v₁ v₂ : List α}
    (hu : EFEquiv k 0 u₁ u₂ Fin.elim0 Fin.elim0) (hv : EFEquiv k 0 v₁ v₂ Fin.elim0 Fin.elim0) :
    EFEquiv k 0 (u₁ ++ v₁) (u₂ ++ v₂) Fin.elim0 Fin.elim0 := by
  have h := efEquiv_append_aux k hu hv
  have h1 : combineVal u₁ v₁ Fin.elim0 Fin.elim0 = Fin.elim0 := funext fun i => i.elim0
  have h2 : combineVal u₂ v₂ Fin.elim0 Fin.elim0 = Fin.elim0 := funext fun i => i.elim0
  rwa [h1, h2] at h

private abbrev EFType0 (α : Type u) (n : ℕ) : Type u :=
  (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool) × (Fin n → α)

private abbrev EFType (α : Type u) : ℕ → ℕ → Type u
  | 0, n => EFType0 α n
  | k + 1, n => EFType0 α n × Finset (EFType α k (n + 1))

private lemma efType_finite {α : Type u} [Finite α] : ∀ (k n : ℕ), Finite (EFType α k n)
  | 0, n => inferInstanceAs (Finite (EFType0 α n))
  | k + 1, n => by
      let _ : Fintype (EFType α k (n + 1)) := @Fintype.ofFinite _ (efType_finite k (n + 1))
      exact inferInstanceAs (Finite (EFType0 α n × Finset (EFType α k (n + 1))))

private noncomputable def efType {α : Type u} :
    ∀ (k n : ℕ) (w : List α), (Fin n → Fin w.length) → EFType α k n
  | 0, _, w, ρ =>
      (fun i j => decide (ρ i < ρ j), fun i j => decide (ρ i = ρ j), fun i => w[ρ i])
  | k + 1, n, w, ρ => by
      classical
      exact (efType 0 n w ρ,
        Finset.univ.image (fun p : Fin w.length => efType k (n + 1) w (Fin.cons p ρ)))

private lemma efType_eq_iff {α : Type u} :
    ∀ (k n : ℕ) (w₁ w₂ : List α) (ρ₁ : Fin n → Fin w₁.length) (ρ₂ : Fin n → Fin w₂.length),
      efType k n w₁ ρ₁ = efType k n w₂ ρ₂ ↔ EFEquiv k n w₁ w₂ ρ₁ ρ₂
  | 0, _, w₁, w₂, ρ₁, ρ₂ => by
      rw [efType, efType, efEquiv_zero_iff]
      simp only [Prod.mk.injEq, funext_iff, decide_eq_decide]
  | k + 1, n, w₁, w₂, ρ₁, ρ₂ => by
      classical
      rw [efType.eq_2, efType.eq_2, efEquiv_succ_iff, Prod.mk.injEq, efType_eq_iff 0,
        Finset.ext_iff]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      refine and_congr_right fun _ => ⟨fun h => ⟨fun p₁ => ?_, fun p₂ => ?_⟩, fun ⟨hf, hb⟩ x => ?_⟩
      · obtain ⟨p₂, hp₂⟩ := (h (efType k (n + 1) w₁ (Fin.cons p₁ ρ₁))).mp ⟨p₁, rfl⟩
        exact ⟨p₂, (efType_eq_iff k (n + 1) _ _ _ _).mp hp₂.symm⟩
      · obtain ⟨p₁, hp₁⟩ := (h (efType k (n + 1) w₂ (Fin.cons p₂ ρ₂))).mpr ⟨p₂, rfl⟩
        exact ⟨p₁, (efType_eq_iff k (n + 1) _ _ _ _).mp hp₁⟩
      · constructor
        · rintro ⟨p₁, rfl⟩; obtain ⟨p₂, hp⟩ := hf p₁
          exact ⟨p₂, ((efType_eq_iff k (n + 1) _ _ _ _).mpr hp).symm⟩
        · rintro ⟨p₂, rfl⟩; obtain ⟨p₁, hp⟩ := hb p₂
          exact ⟨p₁, (efType_eq_iff k (n + 1) _ _ _ _).mpr hp⟩

private def powList {α : Type u} (u : List α) : ℕ → List α
  | 0 => []
  | m + 1 => u ++ powList u m

private lemma powList_length {α : Type u} (u : List α) (m : ℕ) :
    (powList u m).length = m * u.length := by
  induction m with
  | zero => simp [powList]
  | succ m ih => simp [powList, ih, Nat.succ_mul, Nat.add_comm]

private lemma powList_add {α : Type u} (u : List α) (a b : ℕ) :
    powList u (a + b) = powList u a ++ powList u b := by
  induction a with
  | zero => simp [powList]
  | succ a ih => simp [powList, Nat.succ_add, ih, List.append_assoc]

private lemma toList_pow {α : Type u} (u : FreeMonoid α) (m : ℕ) :
    (u ^ m).toList = powList u.toList m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', FreeMonoid.toList_mul, ih]; rfl

private lemma efEquiv_triple {α : Type u} {k : ℕ} {a₁ a₂ b c₁ c₂ : List α}
    (ha : EFEquiv k 0 a₁ a₂ Fin.elim0 Fin.elim0)
    (hc : EFEquiv k 0 c₁ c₂ Fin.elim0 Fin.elim0) (r : Fin b.length) :
    EFEquiv k 1 (a₁ ++ b ++ c₁) (a₂ ++ b ++ c₂)
      (Fin.cons ⟨a₁.length + r.1, by simp; omega⟩ Fin.elim0)
      (Fin.cons ⟨a₂.length + r.1, by simp; omega⟩ Fin.elim0) := by
  have h1 := efEquiv_append_aux k ha (efEquiv_refl k 1 b (Fin.cons r Fin.elim0))
  have h2 := efEquiv_append_aux k h1 hc
  convert h2 using 1 <;> (ext i; fin_cases i; simp [combineVal, Fin.addCases])

private lemma efEquiv_cast {α : Type u} {k n : ℕ} {w₁ w₁' w₂ w₂' : List α}
    {ρ₁ : Fin n → Fin w₁.length} {ρ₁' : Fin n → Fin w₁'.length}
    {ρ₂ : Fin n → Fin w₂.length} {ρ₂' : Fin n → Fin w₂'.length}
    (hw₁ : w₁ = w₁') (hw₂ : w₂ = w₂')
    (hρ₁ : ∀ i, (ρ₁ i).1 = (ρ₁' i).1) (hρ₂ : ∀ i, (ρ₂ i).1 = (ρ₂' i).1)
    (h : EFEquiv k n w₁ w₂ ρ₁ ρ₂) : EFEquiv k n w₁' w₂' ρ₁' ρ₂' := by
  subst hw₁ hw₂
  have h1 : ρ₁ = ρ₁' := funext fun i => Fin.ext (hρ₁ i)
  have h2 : ρ₂ = ρ₂' := funext fun i => Fin.ext (hρ₂ i)
  rwa [← h1, ← h2]

private lemma efEquiv_pow_aperiodic {α : Type u} :
    ∀ (k : ℕ) (u : List α) (m : ℕ), 2 ^ k - 1 ≤ m →
      EFEquiv k 0 (powList u m) (powList u (m + 1)) Fin.elim0 Fin.elim0
  | 0, _, _, _ => efEquiv_zero_iff.mpr ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | k + 1, u, m, hm => by
      refine efEquiv_succ_iff.mpr ⟨efEquiv_zero_iff.mpr
        ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun p₁ => ?_, fun p₂ => ?_⟩
      · have hp1lt : p₁.1 < m * u.length := (powList_length u m) ▸ p₁.2
        have hu : 0 < u.length := by
          by_contra h0; push Not at h0
          rw [Nat.le_zero.mp h0, Nat.mul_zero] at hp1lt; omega
        let j := p₁.1 / u.length
        let r : Fin u.length := ⟨p₁.1 % u.length, Nat.mod_lt _ hu⟩
        have hj : j < m := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hp1 : p₁.1 = j * u.length + r.1 := (Nat.div_add_mod' p₁.1 u.length).symm
        have hdecomp1 : powList u m = powList u j ++ u ++ powList u (m - 1 - j) := by
          have : m = j + 1 + (m - 1 - j) := by omega
          conv_lhs => rw [this, powList_add, powList_add]
          simp [powList]
        by_cases hjbig : 2 ^ k - 1 ≤ j
        · have hdecomp2 : powList u (m + 1) = powList u (j + 1) ++ u ++ powList u (m - 1 - j) := by
            have : m + 1 = (j + 1) + 1 + (m - 1 - j) := by omega
            conv_lhs => rw [this, powList_add, powList_add]
            simp [powList]
          have h3 := efEquiv_triple (efEquiv_pow_aperiodic k u j hjbig)
            (efEquiv_refl k 0 (powList u (m - 1 - j)) Fin.elim0) r
          refine ⟨⟨(j + 1) * u.length + r.1, by rw [powList_length]; nlinarith [r.2]⟩, ?_⟩
          exact efEquiv_cast hdecomp1.symm hdecomp2.symm
            (fun i => by fin_cases i; simp [powList_length, hp1])
            (fun i => by fin_cases i; simp [powList_length]) h3
        · have hrbig : 2 ^ k - 1 ≤ m - 1 - j := by
            have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
            have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            omega
          have hdecomp2 : powList u (m + 1) = powList u j ++ u ++ powList u (m - 1 - j + 1) := by
            have : m + 1 = j + 1 + (m - 1 - j + 1) := by omega
            conv_lhs => rw [this, powList_add, powList_add]
            simp [powList]
          have h3 := efEquiv_triple (efEquiv_refl k 0 (powList u j) Fin.elim0)
            (efEquiv_pow_aperiodic k u (m - 1 - j) hrbig) r
          refine ⟨⟨j * u.length + r.1, by rw [powList_length]; nlinarith [r.2]⟩, ?_⟩
          exact efEquiv_cast hdecomp1.symm hdecomp2.symm
            (fun i => by fin_cases i; simp [powList_length, hp1])
            (fun i => by fin_cases i; simp [powList_length]) h3
      · have hp2lt : p₂.1 < (m + 1) * u.length := (powList_length u (m + 1)) ▸ p₂.2
        have hu : 0 < u.length := by
          by_contra h0; push Not at h0
          rw [Nat.le_zero.mp h0, Nat.mul_zero] at hp2lt; omega
        let j := p₂.1 / u.length
        let r : Fin u.length := ⟨p₂.1 % u.length, Nat.mod_lt _ hu⟩
        have hj : j < m + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
        have hp2 : p₂.1 = j * u.length + r.1 := (Nat.div_add_mod' p₂.1 u.length).symm
        have hdecomp2 : powList u (m + 1) = powList u j ++ u ++ powList u (m - j) := by
          have : m + 1 = j + 1 + (m - j) := by omega
          conv_lhs => rw [this, powList_add, powList_add]
          simp [powList]
        by_cases hjbig : 2 ^ k ≤ j
        · have hj1 : 2 ^ k - 1 ≤ j - 1 := by omega
          have hdecomp1 : powList u m = powList u (j - 1) ++ u ++ powList u (m - j) := by
            have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            have : m = (j - 1) + 1 + (m - j) := by omega
            conv_lhs => rw [this, powList_add, powList_add]
            simp [powList]
          have h3 := efEquiv_triple (efEquiv_pow_aperiodic k u (j - 1) hj1)
            (efEquiv_refl k 0 (powList u (m - j)) Fin.elim0) r
          have hjm : j - 1 < m := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
          have hjeq : j - 1 + 1 = j := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
          refine ⟨⟨(j - 1) * u.length + r.1, by rw [powList_length]; nlinarith [r.2]⟩, ?_⟩
          exact efEquiv_cast hdecomp1.symm (by rw [hjeq]; exact hdecomp2.symm)
            (fun i => by fin_cases i; simp [powList_length])
            (fun i => by fin_cases i; simp [powList_length, hjeq, hp2]) h3
        · have h2k : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          have h12k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have hjm : j < m := by omega
          have hrbig : 2 ^ k - 1 ≤ m - 1 - j := by omega
          have hdecomp1 : powList u m = powList u j ++ u ++ powList u (m - 1 - j) := by
            have : m = j + 1 + (m - 1 - j) := by omega
            conv_lhs => rw [this, powList_add, powList_add]
            simp [powList]
          have h3 := efEquiv_triple (efEquiv_refl k 0 (powList u j) Fin.elim0)
            (efEquiv_pow_aperiodic k u (m - 1 - j) hrbig) r
          have hmj : m - 1 - j + 1 = m - j := by omega
          refine ⟨⟨j * u.length + r.1, by rw [powList_length]; nlinarith [r.2]⟩, ?_⟩
          exact efEquiv_cast hdecomp1.symm (by rw [hmj]; exact hdecomp2.symm)
            (fun i => by fin_cases i; simp [powList_length])
            (fun i => by fin_cases i; simp [powList_length, hp2]) h3

/-- Every first-order definable language over a finite alphabet is recognized by a finite aperiodic
monoid. -/
theorem aperiodicMonoidRecognizable_of_wordFO {α : Type u} [Finite α] {L : Language α}
    (hL : WordFO.IsDefinable L) : AperiodicMonoidRecognizable L := by
  classical
  obtain ⟨φ, hfo, rfl⟩ := (WordFO.isDefinable_def L).mp hL
  rw [aperiodicMonoidRecognizable_def]
  let k := foDepth φ
  let c : Con (FreeMonoid α) :=
    { r := fun u v => EFEquiv k 0 u.toList v.toList Fin.elim0 Fin.elim0
      iseqv :=
        { refl := fun u => efEquiv_refl k 0 u.toList Fin.elim0
          symm := fun h => efEquiv_symm h
          trans := fun h1 h2 => efEquiv_trans h1 h2 }
      mul' := fun h1 h2 => efEquiv_append0 h1 h2 }
  let M := c.Quotient
  let f : M → EFType α k 0 :=
    Quotient.lift (fun u : FreeMonoid α => efType k 0 u.toList Fin.elim0)
      (fun _ _ h => (efType_eq_iff k 0 _ _ _ _).mpr h)
  have hf_inj : Function.Injective f := by
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun u v h => ?_) hxy
    exact Quotient.sound ((efType_eq_iff k 0 _ _ _ _).mp h)
  have : Finite (EFType α k 0) := efType_finite k 0
  have : Finite M := Finite.of_injective f hf_inj
  have hAp : Semigroup.IsAperiodic M := by
    refine (aperiodicMonoid_hTrivial_omegaIdempotent_iff M).2.2.mpr fun x => ?_
    refine Quotient.inductionOn x fun u => ?_
    refine ⟨2 ^ k, ?_⟩
    change c.mk' (u ^ (2 ^ k + 1)) = c.mk' (u ^ (2 ^ k))
    apply Quotient.sound
    change EFEquiv k 0 (u ^ (2 ^ k + 1)).toList (u ^ (2 ^ k)).toList Fin.elim0 Fin.elim0
    rw [toList_pow, toList_pow]
    exact efEquiv_symm (efEquiv_pow_aperiodic k u.toList (2 ^ k) (Nat.sub_le _ _))
  refine ⟨M, inferInstance, inferInstance, hAp,
    fun w => c.mk' (FreeMonoid.ofList w),
    {x : M | ∃ u : FreeMonoid α, c.mk' u = x ∧ u.toList ∈ WordMSO.lang φ},
    by simp, fun u v => by
      change c.mk' (FreeMonoid.ofList (u ++ v)) =
        c.mk' (FreeMonoid.ofList u) * c.mk' (FreeMonoid.ofList v)
      rw [FreeMonoid.ofList_append, map_mul], ?_⟩
  ext w
  change w ∈ WordMSO.lang φ ↔
    ∃ u : FreeMonoid α, c.mk' u = c.mk' (FreeMonoid.ofList w) ∧ u.toList ∈ WordMSO.lang φ
  constructor
  · intro hw; exact ⟨FreeMonoid.ofList w, rfl, hw⟩
  · rintro ⟨u, hu, hlang⟩
    have heq : EFEquiv k 0 u.toList w Fin.elim0 Fin.elim0 := Quotient.exact hu
    exact (WordMSO.mem_lang φ w).mpr
      ((sat_iff_of_efEquiv φ hfo le_rfl heq).mp ((WordMSO.mem_lang φ u.toList).mp hlang))

/-! ## Section 3: Main Equivalences and Separation Witnesses -/

/-- **McNaughton–Papert Theorem**: over a finite alphabet, a language is first-order definable
in `FO(<, (P_a)_{a ∈ α})` if and only if it is star-free. -/
theorem wordFO_isDefinable_iff_isStarFree {α : Type u} [Finite α] (L : Language α) :
    WordFO.IsDefinable L ↔ Language.IsStarFree L :=
  ⟨fun h => isStarFree_of_aperiodicMonoidRecognizable (aperiodicMonoidRecognizable_of_wordFO h),
   wordFO_isDefinable_of_isStarFree⟩

/-- **Schützenberger's Theorem**: over a finite alphabet, a language is star-free if and only if
it is recognized by a finite aperiodic monoid. -/
theorem isStarFree_iff_aperiodicMonoidRecognizable {α : Type u} [Finite α] (L : Language α) :
    Language.IsStarFree L ↔ AperiodicMonoidRecognizable L :=
  ⟨fun h => aperiodicMonoidRecognizable_of_wordFO (wordFO_isDefinable_of_isStarFree h),
   isStarFree_of_aperiodicMonoidRecognizable⟩

/-- **Schützenberger–McNaughton–Papert Theorem**: over any finite alphabet, first-order
definability in `FO(<, (P_a)_{a ∈ α})`, star-freeness, and recognition by a finite aperiodic
monoid coincide. -/
theorem msoFirstOrder_aperiodic_schutzenberger {α : Type u} [Finite α] (L : Language α) :
    WordFO.IsDefinable L ↔ Language.IsStarFree L ∧ AperiodicMonoidRecognizable L :=
  ⟨fun h => ⟨(wordFO_isDefinable_iff_isStarFree L).mp h, aperiodicMonoidRecognizable_of_wordFO h⟩,
   fun ⟨h, _⟩ => wordFO_isDefinable_of_isStarFree h⟩

private theorem evenLengthUnit_mso_not_wordFO_witness :
    let L : Language Unit := {w : List Unit | Even w.length}
    WordMSO.IsDefinable L ∧ L.IsRegular ∧ ¬ WordFO.IsDefinable L ∧ ¬ Language.IsStarFree L := by
  intro L
  have hpre : FreeMonoid.toList ⁻¹' L = langEvenParity := by
    ext w; exact Iff.rfl
  have hW := syntacticMonoid_even_parity_witness
  have hfin : Finite (SyntacticMonoid (FreeMonoid.toList ⁻¹' L)) := by
    rw [hpre]; exact hW.2.2.1
  have hreg : L.IsRegular := (isRegular_iff_finite_syntacticMonoid L).mpr hfin
  have hmso : WordMSO.IsDefinable L := (buchiElgot_msoFiniteWord_iff_regular L).mpr hreg
  have hnotAp : ¬ Semigroup.IsAperiodic (SyntacticMonoid (FreeMonoid.toList ⁻¹' L)) := by
    rw [hpre]
    intro hAp
    obtain ⟨e⟩ := hW.1
    exact Semigroup.not_isAperiodic_multiplicative_zmod_two
      (hAp.of_injective e.symm.toMulHom e.symm.injective)
  have hnotRec : ¬ AperiodicMonoidRecognizable L := fun h =>
    hnotAp ((aperiodicMonoidRecognizable_iff_aperiodicSyntacticMonoid L).mp h).2
  have hnotFO : ¬ WordFO.IsDefinable L := fun h =>
    hnotRec (aperiodicMonoidRecognizable_of_wordFO h)
  have hnotSF : ¬ Language.IsStarFree L := fun h =>
    hnotRec ((isStarFree_iff_aperiodicMonoidRecognizable L).mp h)
  exact ⟨hmso, hreg, hnotFO, hnotSF⟩

/-- Strict inclusion `FO < MSO` over finite words: there exists a finite alphabet and a regular
MSO-definable language that is not first-order definable. -/
theorem exists_msoDefinable_not_wordFODefinable :
    ∃ L : Language Unit, WordMSO.IsDefinable L ∧ ¬ WordFO.IsDefinable L :=
  ⟨{w : List Unit | Even w.length},
   evenLengthUnit_mso_not_wordFO_witness.1,
   evenLengthUnit_mso_not_wordFO_witness.2.2.1⟩

end PaperLib.Logic.KripkeJoyalGentzenBuchi
