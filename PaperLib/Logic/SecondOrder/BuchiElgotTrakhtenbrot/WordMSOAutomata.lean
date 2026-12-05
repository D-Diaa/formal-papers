module

public import PaperLib.GroupTheory.Semigroup.Monogenic
public import Mathlib.Computability.DFA

import Mathlib.Computability.NFA
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Tauto

/-!
# Monadic Second-Order Logic on Finite Words and the Büchi–Elgot–Trakhtenbrot Theorem

This module establishes the Büchi–Elgot–Trakhtenbrot equivalence between monadic second-order
logic `MSO(<, (P_a)_{a ∈ α})` over finite words and regular languages recognized by finite
automata, proved under standard Lean axioms on canonical `Mathlib` carriers.

## Main definitions

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.WordMSO`: syntax and semantics of `MSO(<, (P_a)_{a ∈ α})`
  on finite words.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.WordMSO.IsDefinable` and
  `PaperLib.Logic.KripkeJoyalGentzenBuchi.WordFO.IsDefinable`: MSO-definability and first-order
  definability of formal languages.
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.AperiodicMonoidRecognizable`: recognition by a finite
  aperiodic monoid.

## Main results

* `PaperLib.Logic.KripkeJoyalGentzenBuchi.buchiElgot_msoFiniteWord_iff_regular`:
  Büchi–Elgot–Trakhtenbrot theorem (`MSO(<, (P_a)_{a ∈ α})` definability ↔ regularity).
* `PaperLib.Logic.KripkeJoyalGentzenBuchi.buchiElgot_msoNonemptyWord_iff_regular`:
  nonempty-word definability characterization for languages of nonempty finite words.

## References

* J. R. Büchi, *Weak second-order arithmetic and finite automata*, Z. Math. Logik Grundlag. Math.
  6 (1960), 66–92.
* C. C. Elgot, *Decision problems of finite automata design and related arithmetics*, Trans. Amer.
  Math. Soc. 98 (1961), 21–51.
* B. A. Trakhtenbrot, *Finite automata and the logic of one-place predicates*, Sibirsk. Mat. Zh.
  3 (1962), 103–131.
-/

public section

universe u

open scoped Computability

namespace PaperLib.Logic.KripkeJoyalGentzenBuchi

/-! ## Section 1: Monadic Second-Order Logic on Finite Words -/

/-- Formulas of monadic second-order logic `MSO(<, (P_a)_{a ∈ α})` over finite words in alphabet
`α`, with `n` first-order position variables and `m` monadic second-order set variables. -/
inductive WordMSO (α : Type u) : ℕ → ℕ → Type u
  | lt {n m : ℕ} (i j : Fin n) : WordMSO α n m
  | eq {n m : ℕ} (i j : Fin n) : WordMSO α n m
  | letter {n m : ℕ} (a : α) (i : Fin n) : WordMSO α n m
  | mem {n m : ℕ} (i : Fin n) (X : Fin m) : WordMSO α n m
  | bot {n m : ℕ} : WordMSO α n m
  | imp {n m : ℕ} (φ ψ : WordMSO α n m) : WordMSO α n m
  | exFO {n m : ℕ} (φ : WordMSO α (n + 1) m) : WordMSO α n m
  | exSO {n m : ℕ} (φ : WordMSO α n (m + 1)) : WordMSO α n m

namespace WordMSO
variable {α : Type u}
/-- Negation `¬φ`. -/
def not {n m : ℕ} (φ : WordMSO α n m) : WordMSO α n m := .imp φ .bot

/-- Truth `⊤`. -/
def top {n m : ℕ} : WordMSO α n m := not .bot

/-- Disjunction `φ ∨ ψ`. -/
def or {n m : ℕ} (φ ψ : WordMSO α n m) : WordMSO α n m := .imp (not φ) ψ

/-- Conjunction `φ ∧ ψ`. -/
def and {n m : ℕ} (φ ψ : WordMSO α n m) : WordMSO α n m := not (.imp φ (not ψ))

/-- Bi-implication `φ ↔ ψ`. -/
def iff {n m : ℕ} (φ ψ : WordMSO α n m) : WordMSO α n m := and (.imp φ ψ) (.imp ψ φ)

/-- Universal first-order quantifier `∀ x, φ`. -/
def allFO {n m : ℕ} (φ : WordMSO α (n + 1) m) : WordMSO α n m := not (.exFO (not φ))

/-- Universal monadic second-order quantifier `∀ X, φ`. -/
def allSO {n m : ℕ} (φ : WordMSO α n (m + 1)) : WordMSO α n m := not (.exSO (not φ))

/-- Satisfaction of `WordMSO` on a finite word `w : List α` with position valuation `ρv` and
monadic predicate valuation `ρs`. -/
def Sat (w : List α) :
    ∀ {n m : ℕ}, (Fin n → Fin w.length) → (Fin m → Set (Fin w.length)) → WordMSO α n m → Prop
  | _, _, ρv, _, .lt i j => ρv i < ρv j | _, _, ρv, _, .eq i j => ρv i = ρv j
  | _, _, ρv, _, .letter a i => w[ρv i] = a | _, _, ρv, ρs, .mem i X => ρv i ∈ ρs X
  | _, _, _, _, .bot => False | _, _, ρv, ρs, .imp φ ψ => Sat w ρv ρs φ → Sat w ρv ρs ψ
  | _, _, ρv, ρs, .exFO φ => ∃ p : Fin w.length, Sat w (Fin.cons p ρv) ρs φ
  | _, _, ρv, ρs, .exSO φ => ∃ S : Set (Fin w.length), Sat w ρv (Fin.cons S ρs) φ

section SimpLemmas
variable (w : List α) {n m : ℕ} (ρv : Fin n → Fin w.length) (ρs : Fin m → Set (Fin w.length))
@[simp] theorem sat_lt (i j) : Sat w ρv ρs (.lt i j) ↔ ρv i < ρv j := Iff.rfl

@[simp] theorem sat_eq (i j) : Sat w ρv ρs (.eq i j) ↔ ρv i = ρv j := Iff.rfl

@[simp] theorem sat_letter (a i) : Sat w ρv ρs (.letter a i) ↔ w[ρv i] = a := Iff.rfl

@[simp] theorem sat_mem (i X) : Sat w ρv ρs (.mem i X) ↔ ρv i ∈ ρs X := Iff.rfl

@[simp] theorem sat_bot : Sat w ρv ρs .bot ↔ False := Iff.rfl

@[simp] theorem sat_imp (φ ψ : WordMSO α n m) :
    Sat w ρv ρs (.imp φ ψ) ↔ (Sat w ρv ρs φ → Sat w ρv ρs ψ) := Iff.rfl

@[simp] theorem sat_exFO (φ : WordMSO α (n + 1) m) :
    Sat w ρv ρs (.exFO φ) ↔ ∃ p : Fin w.length, Sat w (Fin.cons p ρv) ρs φ := Iff.rfl

@[simp] theorem sat_exSO (φ : WordMSO α n (m + 1)) :
    Sat w ρv ρs (.exSO φ) ↔ ∃ S : Set (Fin w.length), Sat w ρv (Fin.cons S ρs) φ := Iff.rfl

@[simp] theorem sat_not (φ : WordMSO α n m) : Sat w ρv ρs (not φ) ↔ ¬Sat w ρv ρs φ := Iff.rfl

@[simp] theorem sat_top : Sat w ρv ρs top ↔ True := by simp [top]

@[simp] theorem sat_or (φ ψ : WordMSO α n m) :
    Sat w ρv ρs (or φ ψ) ↔ (Sat w ρv ρs φ ∨ Sat w ρv ρs ψ) := by simp [or]; tauto

@[simp] theorem sat_and (φ ψ : WordMSO α n m) :
    Sat w ρv ρs (and φ ψ) ↔ (Sat w ρv ρs φ ∧ Sat w ρv ρs ψ) := by simp [and]

@[simp] theorem sat_iff (φ ψ : WordMSO α n m) :
    Sat w ρv ρs (iff φ ψ) ↔ (Sat w ρv ρs φ ↔ Sat w ρv ρs ψ) := by simp [iff]; tauto

@[simp] theorem sat_allFO (φ : WordMSO α (n + 1) m) :
    Sat w ρv ρs (allFO φ) ↔ ∀ p : Fin w.length, Sat w (Fin.cons p ρv) ρs φ := by simp [allFO]

@[simp] theorem sat_allSO (φ : WordMSO α n (m + 1)) :
    Sat w ρv ρs (allSO φ) ↔ ∀ S : Set (Fin w.length), Sat w ρv (Fin.cons S ρs) φ := by
  simp [allSO]
end SimpLemmas

/-- Language of finite words defined by a closed `WordMSO` sentence. -/
def lang (φ : WordMSO α 0 0) : Language α := {w : List α | Sat w Fin.elim0 Fin.elim0 φ}

@[simp] theorem mem_lang (φ : WordMSO α 0 0) (w : List α) :
    w ∈ lang φ ↔ Sat w Fin.elim0 Fin.elim0 φ := Iff.rfl

/-- A formal language is MSO-definable if it is `lang φ` for some closed `WordMSO` sentence. -/
def IsDefinable (L : Language α) : Prop := ∃ φ : WordMSO α 0 0, lang φ = L

theorem isDefinable_def (L : Language α) :
    IsDefinable L ↔ ∃ φ : WordMSO α 0 0, lang φ = L := Iff.rfl

/-- First-order fragment of `WordMSO`: formulas without set quantifiers or membership atoms. -/
def IsFirstOrder : ∀ {n m : ℕ}, WordMSO α n m → Prop
  | _, _, .lt _ _ | _, _, .eq _ _ | _, _, .letter _ _ | _, _, .bot => True
  | _, _, .mem _ _ | _, _, .exSO _ => False
  | _, _, .imp φ ψ => IsFirstOrder φ ∧ IsFirstOrder ψ | _, _, .exFO φ => IsFirstOrder φ

@[simp] theorem isFirstOrder_lt {n m} (i j : Fin n) :
    (WordMSO.lt (α := α) (n := n) (m := m) i j).IsFirstOrder := trivial

@[simp] theorem isFirstOrder_eq {n m} (i j : Fin n) :
    (WordMSO.eq (α := α) (n := n) (m := m) i j).IsFirstOrder := trivial

@[simp] theorem isFirstOrder_letter {n m} (a : α) (i : Fin n) :
    (WordMSO.letter (α := α) (n := n) (m := m) a i).IsFirstOrder := trivial

@[simp] theorem isFirstOrder_mem {n m} (i : Fin n) (X : Fin m) :
    ¬(WordMSO.mem (α := α) (n := n) (m := m) i X).IsFirstOrder := id

@[simp] theorem isFirstOrder_bot {n m} :
    (WordMSO.bot (α := α) (n := n) (m := m)).IsFirstOrder := trivial

@[simp] theorem isFirstOrder_imp {n m} {φ ψ : WordMSO α n m} :
    (WordMSO.imp φ ψ).IsFirstOrder ↔ φ.IsFirstOrder ∧ ψ.IsFirstOrder := Iff.rfl

@[simp] theorem isFirstOrder_exFO {n m} {φ : WordMSO α (n + 1) m} :
    (WordMSO.exFO φ).IsFirstOrder ↔ φ.IsFirstOrder := Iff.rfl

@[simp] theorem isFirstOrder_exSO {n m} {φ : WordMSO α n (m + 1)} :
    ¬(WordMSO.exSO φ).IsFirstOrder := id

@[simp] theorem isFirstOrder_not {n m} {φ : WordMSO α n m} :
    φ.not.IsFirstOrder ↔ φ.IsFirstOrder := by simp [not]

@[simp] theorem isFirstOrder_top {n m} :
    (WordMSO.top (α := α) (n := n) (m := m)).IsFirstOrder := by simp [top]

@[simp] theorem isFirstOrder_or {n m} {φ ψ : WordMSO α n m} :
    (φ.or ψ).IsFirstOrder ↔ φ.IsFirstOrder ∧ ψ.IsFirstOrder := by simp [or]

@[simp] theorem isFirstOrder_and {n m} {φ ψ : WordMSO α n m} :
    (φ.and ψ).IsFirstOrder ↔ φ.IsFirstOrder ∧ ψ.IsFirstOrder := by simp [and]

@[simp] theorem isFirstOrder_allFO {n m} {φ : WordMSO α (n + 1) m} :
    φ.allFO.IsFirstOrder ↔ φ.IsFirstOrder := by simp [allFO]
end WordMSO

/-- First-order definability of a language in `FO(<, (P_a)_{a ∈ α})`. -/
def WordFO.IsDefinable {α : Type u} (L : Language α) : Prop :=
  ∃ φ : WordMSO α 0 0, φ.IsFirstOrder ∧ WordMSO.lang φ = L

theorem WordFO.isDefinable_def {α : Type u} (L : Language α) :
    WordFO.IsDefinable L ↔ ∃ φ : WordMSO α 0 0, φ.IsFirstOrder ∧ WordMSO.lang φ = L := Iff.rfl

/-- A formal language `L : Language α` is recognized by a finite aperiodic monoid if it is the
preimage of a subset under a monoid homomorphism `List α → M` into a finite aperiodic monoid. -/
def AperiodicMonoidRecognizable {α : Type u} (L : Language α) : Prop :=
  ∃ (M : Type u) (_ : Monoid M) (_ : Finite M), Semigroup.IsAperiodic M ∧
    ∃ (h : List α → M) (F : Set M), h [] = 1 ∧ (∀ u v, h (u ++ v) = h u * h v) ∧ L = h ⁻¹' F

theorem aperiodicMonoidRecognizable_def {α : Type u} (L : Language α) :
    AperiodicMonoidRecognizable L ↔ ∃ (M : Type u) (_ : Monoid M) (_ : Finite M),
      Semigroup.IsAperiodic M ∧ ∃ (h : List α → M) (F : Set M),
        h [] = 1 ∧ (∀ u v, h (u ++ v) = h u * h v) ∧ L = h ⁻¹' F := Iff.rfl

/-! ## Section 2: Büchi–Elgot–Trakhtenbrot Theorem (`MSO ↔ Regular`) -/

private noncomputable def decB (P : Prop) : Bool := @decide P (Classical.propDecidable P)

private lemma decB_true (P : Prop) : decB P = true ↔ P :=
  @decide_eq_true_iff P (Classical.propDecidable P)

private lemma decB_false (P : Prop) : decB P = false ↔ ¬P :=
  @decide_eq_false_iff_not P (Classical.propDecidable P)

private lemma decB_eq {P Q : Prop} : decB P = decB Q ↔ (P ↔ Q) := by
  cases hP : decB P <;> cases hQ : decB Q <;> simp_all [decB_true, decB_false]

private abbrev Track (α : Type u) (n m : ℕ) : Type u := α × (Fin n → Bool) × (Fin m → Bool)

private noncomputable def encodeTrack {α : Type u} {n m : ℕ} (w : List α)
    (ρv : Fin n → Fin w.length) (ρs : Fin m → Set (Fin w.length)) : List (Track α n m) :=
  List.ofFn fun p : Fin w.length => (w[p], fun i => decB (ρv i = p), fun X => decB (p ∈ ρs X))

private def validLang (α : Type u) (n m : ℕ) : Language (Track α n m) :=
  {t | ∀ i : Fin n, (t.map fun c => c.2.1 i).count true = 1}

private def trackLang {α : Type u} {n m : ℕ} (φ : WordMSO α n m) : Language (Track α n m) :=
  {t | ∃ (w : List α) (ρv : Fin n → Fin w.length) (ρs : Fin m → Set (Fin w.length)),
    t = encodeTrack w ρv ρs ∧ φ.Sat w ρv ρs}

private lemma count_ofFn_eq_one {k : ℕ} (f : Fin k → Bool) (p : Fin k)
    (hf : ∀ q, f q = true ↔ q = p) : (List.ofFn f).count true = 1 := by
  induction k with | zero => exact p.elim0 | succ k ih =>
    rw [List.ofFn_succ, List.count_cons]; revert hf; refine Fin.cases ?_ ?_ p
    · intro hf; have hr : (List.ofFn (fun i : Fin k => f i.succ)).count true = 0 :=
        List.count_eq_zero.mpr fun hm => by
          obtain ⟨q, hq⟩ := List.mem_ofFn.mp hm; exact Fin.succ_ne_zero q ((hf q.succ).mp hq)
      simp [(hf 0).mpr rfl, hr]
    · intro p' hf; have h0 : f 0 = false :=
        Bool.eq_false_iff.mpr fun h => Fin.succ_ne_zero p' ((hf 0).mp h).symm
      simp [h0, ih (fun i => f i.succ) p' (fun q => by rw [hf q.succ, Fin.succ_inj])]

private lemma existsUnique_of_count_eq_one {l : List Bool} (h : l.count true = 1) :
    ∃! p : Fin l.length, l[p] = true := by
  induction l with | nil => simp at h | cons b l' ih =>
    rw [List.count_cons] at h; cases b with
    | true => simp only [beq_self_eq_true, ↓reduceIte, Nat.add_eq_right] at h
              exact ⟨0, rfl, fun q => Fin.cases (fun _ => rfl)
                (fun q' hq => absurd (hq ▸ List.getElem_mem q'.2) (List.count_eq_zero.mp h)) q⟩
    | false => simp only [Bool.false_eq_true, beq_iff_eq, ↓reduceIte, Nat.add_zero] at h
               obtain ⟨p', hp', hu⟩ := ih h
               exact ⟨p'.succ, hp', fun q => Fin.cases (fun hq => by simp at hq)
                 (fun q' hq => congrArg Fin.succ (hu q' hq)) q⟩

private lemma mem_validLang_iff {α : Type u} {n m : ℕ} (t : List (Track α n m)) :
    t ∈ validLang α n m ↔ ∃ (w : List α) (ρv : Fin n → Fin w.length)
      (ρs : Fin m → Set (Fin w.length)), t = encodeTrack w ρv ρs := by
  constructor
  · intro ht; let w : List α := t.map Prod.fst; have hlen : w.length = t.length := List.length_map _
    have hex : ∀ i : Fin n, ∃! p : Fin w.length, (t[p.cast hlen]).2.1 i = true := fun i => by
      obtain ⟨p, hp, hu⟩ := existsUnique_of_count_eq_one (ht i)
      exact ⟨⟨p.1, by rw [hlen]; simpa using p.2⟩, by simpa using hp, fun q hq =>
        Fin.ext (by simpa using congrArg Fin.val (hu ⟨q.1, by simp [← hlen]⟩ (by simpa using hq)))⟩
    let ρv : Fin n → Fin w.length := fun i => (hex i).choose
    refine ⟨w, ρv, fun X => {p | (t[p.cast hlen]).2.2 X = true},
      List.ext_getElem (by simp [encodeTrack, hlen]) fun k hk1 _ => ?_⟩
    simp only [encodeTrack, List.getElem_ofFn]
    refine Prod.ext (by simp [w]) (Prod.ext (funext fun i => ?_) (funext fun X => ?_))
    · dsimp only; have hsp := (hex i).choose_spec; by_cases h : ρv i = ⟨k, by rw [hlen]; exact hk1⟩
      · rw [(decB_true _).mpr h]
        have h1 : (t[(ρv i).1]'(by rw [← hlen]; exact (ρv i).2)).2.1 i = true := hsp.1
        simp only [h] at h1; exact h1
      · rw [(decB_false _).mpr h]; exact Bool.eq_false_iff.mpr fun hc =>
          h (hsp.2 ⟨k, by rw [hlen]; exact hk1⟩ (by simpa using hc)).symm
    · dsimp only; cases hc : (t[k]).2.2 X <;> simp [hc, decB_true, decB_false]
  · rintro ⟨w, ρv, ρs, rfl⟩ i
    rw [show (encodeTrack w ρv ρs).map (fun c => c.2.1 i) =
      List.ofFn (fun p : Fin w.length => decB (ρv i = p)) from by
      simp [encodeTrack, List.map_ofFn, Function.comp_def]]
    exact count_ofFn_eq_one _ (ρv i) (fun q => by rw [decB_true, eq_comm])

private lemma encodeTrack_sat_eq {α : Type u} {n m : ℕ} {φ : WordMSO α n m}
    {w₁ w₂ : List α} {ρv₁ : Fin n → Fin w₁.length} {ρv₂ : Fin n → Fin w₂.length}
    {ρs₁ : Fin m → Set (Fin w₁.length)} {ρs₂ : Fin m → Set (Fin w₂.length)}
    (h : encodeTrack w₁ ρv₁ ρs₁ = encodeTrack w₂ ρv₂ ρs₂) :
    φ.Sat w₁ ρv₁ ρs₁ ↔ φ.Sat w₂ ρv₂ ρs₂ := by
  have hw : w₁ = w₂ := by
    simpa [encodeTrack, List.map_ofFn, Function.comp_def, List.ofFn_getElem] using
      congrArg (List.map Prod.fst) h
  subst hw
  have hrv : ρv₁ = ρv₂ := funext fun i => Fin.ext (by
    have h2 := congrArg (fun l => (l[(ρv₁ i).1]?).map fun c => c.2.1 i) h
    simp only [encodeTrack, List.getElem?_ofFn, (ρv₁ i).2, ↓reduceDIte, Fin.eta, Option.map_some,
      Option.some.injEq] at h2
    exact congrArg Fin.val ((decB_true _).mp (h2.symm.trans ((decB_true _).mpr trivial))).symm)
  have hrs : ρs₁ = ρs₂ := funext fun X => Set.ext fun p => by
    have h2 := congrArg (fun l => (l[p.1]?).map fun c => c.2.2 X) h
    simp only [encodeTrack, List.getElem?_ofFn, p.2, ↓reduceDIte, Fin.eta, Option.map_some,
      Option.some.injEq] at h2
    exact decB_eq.mp h2
  subst_vars; rfl

private lemma mem_encodeTrack_eq {α : Type u} {n m : ℕ} (w : List α) (ρv : Fin n → Fin w.length)
    (ρs : Fin m → Set (Fin w.length)) (i : Fin n) :
    (w[ρv i], fun k => decB (ρv k = ρv i), fun X => decB (ρv i ∈ ρs X)) ∈
      encodeTrack w ρv ρs := by
  simpa [encodeTrack] using
    List.getElem_mem (l := encodeTrack w ρv ρs) (n := (ρv i).1) (by simp [encodeTrack])

private def allPredDFA {α : Type u} (P : α → Bool) : DFA α Bool :=
  ⟨fun b c => b && P c, true, {b | b = true}⟩

private lemma allPredDFA_accepts {α : Type u} (P : α → Bool) (w : List α) :
    w ∈ (allPredDFA P).accepts ↔ ∀ c ∈ w, P c = true := by
  have hev : ∀ (u : List α) (b : Bool),
      (allPredDFA P).evalFrom b u = true ↔ b = true ∧ ∀ c ∈ u, P c = true := fun u => by
    induction u with | nil => intro b; simp | cons _ _ ih =>
      intro b; rw [DFA.evalFrom_cons, ih]; simp [allPredDFA]; tauto
  change (allPredDFA P).evalFrom true w = true ↔ _; simp [hev]

private def binDFA {α : Type u} {σ₁ σ₂ : Type} (op : Bool → Bool → Bool) (M₁ : DFA α σ₁)
    (M₂ : DFA α σ₂) (a₁ : σ₁ → Bool) (a₂ : σ₂ → Bool) : DFA α (σ₁ × σ₂) :=
  ⟨fun ⟨s₁, s₂⟩ a => (M₁.step s₁ a, M₂.step s₂ a), (M₁.start, M₂.start),
    {s | op (a₁ s.1) (a₂ s.2) = true}⟩

private lemma binDFA_accepts {α : Type u} {σ₁ σ₂ : Type} (op : Bool → Bool → Bool) (M₁ : DFA α σ₁)
    (M₂ : DFA α σ₂) (a₁ : σ₁ → Bool) (a₂ : σ₂ → Bool) (w : List α) :
    w ∈ (binDFA op M₁ M₂ a₁ a₂).accepts ↔ op (a₁ (M₁.eval w)) (a₂ (M₂.eval w)) = true := by
  have hev : ∀ (u : List α) (s₁ : σ₁) (s₂ : σ₂),
      (binDFA op M₁ M₂ a₁ a₂).evalFrom (s₁, s₂) u = (M₁.evalFrom s₁ u, M₂.evalFrom s₂ u) :=
    fun u => by induction u with | nil => intros; rfl | cons _ _ ih =>
      intro _ _; simp only [DFA.evalFrom_cons, binDFA] at ih ⊢; exact ih _ _
  change op (a₁ ((binDFA op M₁ M₂ a₁ a₂).evalFrom (M₁.start, M₂.start) w).1)
    (a₂ ((binDFA op M₁ M₂ a₁ a₂).evalFrom (M₁.start, M₂.start) w).2) = true ↔ _
  rw [hev]; rfl

private def trackValidDFA {α : Type u} (n m : ℕ) : DFA (Track α n m) (Fin n → Fin 3) :=
  ⟨fun f c i => if c.2.1 i then ⟨min 2 ((f i).1 + 1), by omega⟩ else f i,
    fun _ => 0, {f | ((List.finRange n).all fun i => decide (f i = 1)) = true}⟩

private lemma trackValidDFA_accepts {α : Type u} (n m : ℕ) (t : List (Track α n m)) :
    t ∈ (trackValidDFA n m).accepts ↔ t ∈ validLang α n m := by
  have hev : ∀ (u : List (Track α n m)) (f : Fin n → Fin 3) (i : Fin n),
      ((trackValidDFA n m).evalFrom f u i).1 =
        min 2 ((f i).1 + (u.map fun c => c.2.1 i).count true) := fun u => by
    induction u with | nil => intro f i; simp; have := (f i).2; omega | cons c _ ih =>
      intro f i; rw [DFA.evalFrom_cons, ih]; cases hc : c.2.1 i <;> simp [trackValidDFA, hc]; omega
  change ((List.finRange n).all fun i => decide ((trackValidDFA n m).eval t i = 1)) = true ↔ _
  simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
  refine ⟨fun h i => ?_, fun h i => ?_⟩
  · have := congrArg Fin.val (h i); rw [DFA.eval, hev] at this
    change min 2 ((0 : Fin 3).1 + _) = 1 at this; simp at this; omega
  · rw [Fin.ext_iff, DFA.eval, hev]; change min 2 ((0 : Fin 3).1 + _) = 1; simp [h i]

private def trackLtDFA {α : Type u} (n m : ℕ) (i j : Fin n) : DFA (Track α n m) (Fin 3) :=
  ⟨fun s c => match s with
    | 0 => if c.2.1 j then 2 else if c.2.1 i then 1 else 0 | 1 => 1 | 2 => 2,
    0, {s | decide (s = 1) = true}⟩

private lemma trackLtDFA_accepts {α : Type u} (n m : ℕ) (i j : Fin n) (t : List (Track α n m)) :
    t ∈ (trackLtDFA n m i j).accepts ↔ ∃ p : Fin t.length,
      (t[p.1]).2.1 i = true ∧ ∀ q : Fin t.length, q ≤ p → (t[q.1]).2.1 j = false := by
  have h1 : ∀ u : List (Track α n m), (trackLtDFA n m i j).evalFrom 1 u = 1 := fun u => by
    induction u with | nil => rfl | cons _ _ ih =>
      simpa [DFA.evalFrom_cons, trackLtDFA] using ih
  have h2 : ∀ u : List (Track α n m), (trackLtDFA n m i j).evalFrom 2 u = 2 := fun u => by
    induction u with | nil => rfl | cons _ _ ih =>
      simpa [DFA.evalFrom_cons, trackLtDFA] using ih
  have h0 : ∀ u : List (Track α n m), (trackLtDFA n m i j).evalFrom 0 u = 1 ↔ ∃ p : Fin u.length,
      (u[p.1]).2.1 i = true ∧ ∀ q : Fin u.length, q ≤ p → (u[q.1]).2.1 j = false := fun u => by
    induction u with | nil => simp | cons c u' ih =>
      rw [DFA.evalFrom_cons]
      have hs0 : (trackLtDFA n m i j).step 0 c =
          if c.2.1 j then 2 else if c.2.1 i then 1 else 0 := rfl
      rw [hs0]; cases hj : c.2.1 j
      · cases hi : c.2.1 i
        · simp only [Bool.false_eq_true, ↓reduceIte, ih]
          exact ⟨fun ⟨p, ha, hb⟩ => ⟨p.succ, ha, fun q => Fin.cases (fun _ => hj)
            (fun q' hq => hb q' (Fin.succ_le_succ_iff.mp hq)) q⟩,
            fun ⟨p, ha, hb⟩ => Fin.cases (fun ha _ => by simp [hi] at ha) (fun p' ha hb =>
              ⟨p', ha, fun q' hq' => hb q'.succ (Fin.succ_le_succ_iff.mpr hq')⟩) p ha hb⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, h1, true_iff]
          exact ⟨0, hi, fun q hq => by rw [Fin.le_zero_iff.mp hq]; exact hj⟩
      · simp only [↓reduceIte, h2]
        exact ⟨fun h => absurd h (by decide),
          fun ⟨p, _, hp⟩ => by have := hp 0 (Fin.zero_le p); simp [hj] at this⟩
  change decide ((trackLtDFA n m i j).evalFrom 0 t = 1) = true ↔ _
  rw [decide_eq_true_eq, h0]

private def projDFA {α : Type u} {β : Type*} {σ : Type} [Fintype α] [DecidableEq β]
    [DecidableEq σ] (f : α → β) (M : DFA α σ) (acc : σ → Bool) : DFA β (Finset σ) :=
  ⟨fun S b => S.biUnion fun s =>
      ((Finset.univ : Finset α).filter fun a => decide (f a = b)).image (M.step s),
    {M.start}, {S | decide (S.filter fun s => acc s = true).Nonempty = true}⟩

private lemma projDFA_accepts {α : Type u} {β : Type*} {σ : Type} [Fintype α] [DecidableEq β]
    [DecidableEq σ] (f : α → β) (M : DFA α σ) (acc : σ → Bool)
    (hacc : M.accept = {s | acc s = true}) (y : List β) :
    y ∈ (projDFA f M acc).accepts ↔ ∃ x : List α, x.map f = y ∧ x ∈ M.accepts := by
  have hev : ∀ (y : List β) (S : Finset σ) (t : σ),
      t ∈ (projDFA f M acc).evalFrom S y ↔
        ∃ s ∈ S, ∃ x : List α, x.map f = y ∧ M.evalFrom s x = t := fun y => by
    induction y with
    | nil =>
      intro S t; simp only [DFA.evalFrom_nil, List.map_eq_nil_iff]
      exact ⟨fun h => ⟨t, h, [], rfl, rfl⟩, fun ⟨s, hs, _, rfl, h⟩ => h ▸ hs⟩
    | cons b y' ih =>
      intro S t; rw [DFA.evalFrom_cons, ih]; constructor
      · rintro ⟨s', hs', x', rfl, rfl⟩
        simp only [projDFA, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, decide_eq_true_eq] at hs'
        obtain ⟨s, hs, a, ha, rfl⟩ := hs'; exact ⟨s, hs, a :: x', by simp [ha], rfl⟩
      · rintro ⟨s, hs, x, hx, rfl⟩; cases x with | nil => simp at hx | cons a x' =>
        simp only [List.map_cons, List.cons.injEq] at hx
        refine ⟨M.step s a, ?_, x', hx.2, rfl⟩
        simp only [projDFA, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, decide_eq_true_eq]; exact ⟨s, hs, a, hx.1, rfl⟩
  change decide (((projDFA f M acc).evalFrom {M.start} y).filter fun s => acc s = true).Nonempty
    = true ↔ _
  rw [decide_eq_true_eq, Finset.filter_nonempty_iff]; constructor
  · rintro ⟨t, htS, ht⟩; obtain ⟨s, hs, x, hx, rfl⟩ := (hev y {M.start} t).mp htS
    obtain rfl : s = M.start := Finset.mem_singleton.mp hs
    refine ⟨x, hx, ?_⟩; change M.eval x ∈ M.accept; rw [hacc]; exact ht
  · rintro ⟨x, hx, ht⟩; refine ⟨M.eval x, (hev y {M.start} _).mpr ⟨M.start,
      Finset.mem_singleton_self _, x, hx, rfl⟩, ?_⟩
    change M.eval x ∈ M.accept at ht; rw [hacc] at ht; exact ht

private structure CompDFA (α : Type u) where
  σ : Type
  dfa : DFA α σ
  fin : Fintype σ
  dec : DecidableEq σ
  acc : σ → Bool
  acc_eq : dfa.accept = {s | acc s = true}

private lemma CompDFA.mem_accepts {α : Type u} (M : CompDFA α) (w : List α) :
    w ∈ M.dfa.accepts ↔ M.acc (M.dfa.eval w) = true := by
  change M.dfa.eval w ∈ M.dfa.accept ↔ _; rw [M.acc_eq]; rfl

private def compPred {α : Type u} (P : α → Bool) : CompDFA α :=
  ⟨Bool, allPredDFA P, inferInstance, inferInstance, id, rfl⟩

private lemma compPred_accepts {α : Type u} (P : α → Bool) (w : List α) :
    w ∈ (compPred P).dfa.accepts ↔ ∀ c ∈ w, P c = true := allPredDFA_accepts P w

private def compBot {α : Type u} : CompDFA α :=
  ⟨Unit, ⟨fun _ _ => (), (), {s | (fun _ : Unit => false) s = true}⟩,
    inferInstance, inferInstance, fun _ => false, rfl⟩

private lemma compBot_accepts {α : Type u} (w : List α) :
    w ∈ (compBot : CompDFA α).dfa.accepts ↔ False := by
  change (false = true) ↔ False; simp

private def compBin {α : Type u} (op : Bool → Bool → Bool) (M₁ M₂ : CompDFA α) : CompDFA α :=
  let _ := M₁.fin; let _ := M₂.fin; let _ := M₁.dec; let _ := M₂.dec
  ⟨M₁.σ × M₂.σ, binDFA op M₁.dfa M₂.dfa M₁.acc M₂.acc, inferInstance, inferInstance,
    fun s => op (M₁.acc s.1) (M₂.acc s.2), rfl⟩

private lemma compAnd_accepts {α : Type u} (M₁ M₂ : CompDFA α) (w : List α) :
    w ∈ (compBin (· && ·) M₁ M₂).dfa.accepts ↔ w ∈ M₁.dfa.accepts ∧ w ∈ M₂.dfa.accepts := by
  change w ∈ (binDFA (· && ·) M₁.dfa M₂.dfa M₁.acc M₂.acc).accepts ↔ _
  rw [binDFA_accepts, CompDFA.mem_accepts, CompDFA.mem_accepts]; simp

private lemma compImp_accepts {α : Type u} (M₁ M₂ : CompDFA α) (w : List α) :
    w ∈ (compBin (fun a b => !a || b) M₁ M₂).dfa.accepts ↔
      (w ∈ M₁.dfa.accepts → w ∈ M₂.dfa.accepts) := by
  change w ∈ (binDFA (fun a b => !a || b) M₁.dfa M₂.dfa M₁.acc M₂.acc).accepts ↔ _
  rw [binDFA_accepts, CompDFA.mem_accepts, CompDFA.mem_accepts]
  cases M₁.acc (M₁.dfa.eval w) <;> cases M₂.acc (M₂.dfa.eval w) <;> simp

private def compTrackValid (α : Type u) (n m : ℕ) : CompDFA (Track α n m) :=
  ⟨Fin n → Fin 3, trackValidDFA n m, inferInstance, inferInstance,
    fun f => (List.finRange n).all fun i => decide (f i = 1), rfl⟩

private lemma compTrackValid_accepts {α : Type u} (n m : ℕ) (t : List (Track α n m)) :
    t ∈ (compTrackValid α n m).dfa.accepts ↔ t ∈ validLang α n m := trackValidDFA_accepts n m t

private def compTrackLt (α : Type u) (n m : ℕ) (i j : Fin n) : CompDFA (Track α n m) :=
  ⟨Fin 3, trackLtDFA n m i j, inferInstance, inferInstance, fun s => decide (s = 1), rfl⟩

private lemma compTrackLt_accepts {α : Type u} (n m : ℕ) (i j : Fin n) (t : List (Track α n m)) :
    t ∈ (compTrackLt α n m i j).dfa.accepts ↔ ∃ p : Fin t.length,
      (t[p.1]).2.1 i = true ∧ ∀ q : Fin t.length, q ≤ p → (t[q.1]).2.1 j = false :=
  trackLtDFA_accepts n m i j t

private def compTrackProj {α : Type u} {β : Type*} [Fintype α] [DecidableEq β] (f : α → β)
    (M : CompDFA α) : CompDFA β :=
  let _ := M.fin; let _ := M.dec
  ⟨Finset M.σ, projDFA f M.dfa M.acc, inferInstance, inferInstance,
    fun S => decide (S.filter fun s => M.acc s = true).Nonempty, rfl⟩

private lemma compTrackProj_accepts {α : Type u} {β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (M : CompDFA α) (y : List β) :
    y ∈ (compTrackProj f M).dfa.accepts ↔ ∃ x : List α, x.map f = y ∧ x ∈ M.dfa.accepts := by
  let _ := M.fin; let _ := M.dec; exact projDFA_accepts f M.dfa M.acc M.acc_eq y

private def wordMSOCompile {α : Type u} [Fintype α] [DecidableEq α] :
    ∀ {n m : ℕ}, WordMSO α n m → CompDFA (Track α n m)
  | n, m, .lt i j => compBin (· && ·) (compTrackValid α n m) (compTrackLt α n m i j)
  | n, m, .eq i j => compBin (· && ·) (compTrackValid α n m)
      (compPred fun c => decide (c.2.1 i = c.2.1 j))
  | n, m, .letter a i => compBin (· && ·) (compTrackValid α n m)
      (compPred fun c => !c.2.1 i || decide (c.1 = a))
  | n, m, .mem i X => compBin (· && ·) (compTrackValid α n m)
      (compPred fun c => !c.2.1 i || c.2.2 X)
  | _, _, .bot => compBot
  | n, m, .imp φ ψ => compBin (· && ·) (compTrackValid α n m)
      (compBin (fun a b => !a || b) (wordMSOCompile φ) (wordMSOCompile ψ))
  | _, _, .exFO φ => compTrackProj (fun c => (c.1, Fin.tail c.2.1, c.2.2)) (wordMSOCompile φ)
  | _, _, .exSO φ => compTrackProj (fun c => (c.1, c.2.1, Fin.tail c.2.2)) (wordMSOCompile φ)

private lemma wordMSOCompile_accepts {α : Type u} [Fintype α] [DecidableEq α] :
    ∀ {n m : ℕ} (φ : WordMSO α n m) (t : List (Track α n m)),
      t ∈ (wordMSOCompile φ).dfa.accepts ↔ t ∈ trackLang φ := by
  intro n m φ; induction φ with
  | @lt n m i j =>
    intro t; rw [wordMSOCompile, compAnd_accepts, compTrackValid_accepts, compTrackLt_accepts]
    constructor
    · rintro ⟨hv, p, hp1, hp2⟩; obtain ⟨w, ρv, ρs, rfl⟩ := (mem_validLang_iff _).mp hv
      refine ⟨w, ρv, ρs, rfl, ?_⟩
      simp only [encodeTrack, List.getElem_ofFn, decB_true] at hp1; by_contra hnot
      have hle : (ρv j).1 ≤ p.1 := by
        have : (ρv i).1 = p.1 := congrArg Fin.val hp1
        change ¬((ρv i).1 < (ρv j).1) at hnot; omega
      have hbad := hp2 ⟨(ρv j).1, by simp [encodeTrack]⟩ hle
      simp only [encodeTrack, List.getElem_ofFn, Fin.eta, decB_false] at hbad; exact hbad trivial
    · rintro ⟨w, ρv, ρs, rfl, hlt⟩
      refine ⟨(mem_validLang_iff _).mpr ⟨w, ρv, ρs, rfl⟩, ⟨(ρv i).1, by simp [encodeTrack]⟩,
        by simp [encodeTrack, decB_true], fun q hq => ?_⟩
      simp only [encodeTrack, List.getElem_ofFn, decB_false]
      exact fun he => Nat.not_lt_of_ge ((congrArg Fin.val he) ▸ hq) hlt
  | @eq n m i j =>
    intro t; rw [wordMSOCompile, compAnd_accepts, compTrackValid_accepts, compPred_accepts]
    constructor
    · rintro ⟨hv, hp⟩; obtain ⟨w, ρv, ρs, rfl⟩ := (mem_validLang_iff _).mp hv
      have h1 := decide_eq_true_eq.mp (hp _ (mem_encodeTrack_eq w ρv ρs i))
      exact ⟨w, ρv, ρs, rfl, ((decB_true _).mp (h1.symm.trans ((decB_true _).mpr rfl))).symm⟩
    · rintro ⟨w, ρv, ρs, rfl, heq⟩; refine ⟨(mem_validLang_iff _).mpr ⟨w, ρv, ρs, rfl⟩,
        fun c hc => let ⟨_, h⟩ := List.mem_ofFn.mp hc
          h ▸ decide_eq_true_eq.mpr (decB_eq.mpr (by rw [heq]))⟩
  | @letter n m a i =>
    intro t; rw [wordMSOCompile, compAnd_accepts, compTrackValid_accepts, compPred_accepts]
    constructor
    · rintro ⟨hv, hp⟩; obtain ⟨w, ρv, ρs, rfl⟩ := (mem_validLang_iff _).mp hv
      have h1 := hp _ (mem_encodeTrack_eq w ρv ρs i)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decB_false] at h1
      exact ⟨w, ρv, ρs, rfl, h1.resolve_left (fun h => h trivial)⟩
    · rintro ⟨w, ρv, ρs, rfl, hla⟩
      refine ⟨(mem_validLang_iff _).mpr ⟨w, ρv, ρs, rfl⟩, fun c hc => ?_⟩
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      by_cases hi : decB (ρv i = p) = true
      · exact Or.inr ((decB_true _).mp hi ▸ hla)
      · exact Or.inl (Bool.eq_false_iff.mpr hi)
  | @mem n m i X =>
    intro t; rw [wordMSOCompile, compAnd_accepts, compTrackValid_accepts, compPred_accepts]
    constructor
    · rintro ⟨hv, hp⟩; obtain ⟨w, ρv, ρs, rfl⟩ := (mem_validLang_iff _).mp hv
      have h1 := hp _ (mem_encodeTrack_eq w ρv ρs i)
      simp only [Bool.or_eq_true, Bool.not_eq_true', decB_false, decB_true] at h1
      exact ⟨w, ρv, ρs, rfl, h1.resolve_left (fun h => h trivial)⟩
    · rintro ⟨w, ρv, ρs, rfl, hm⟩
      refine ⟨(mem_validLang_iff _).mpr ⟨w, ρv, ρs, rfl⟩, fun c hc => ?_⟩
      obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hc; simp only [Bool.or_eq_true, Bool.not_eq_true']
      by_cases hi : decB (ρv i = p) = true
      · exact Or.inr ((decB_true _).mpr ((decB_true _).mp hi ▸ hm))
      · exact Or.inl (Bool.eq_false_iff.mpr hi)
  | @bot n m =>
    intro t; rw [wordMSOCompile, compBot_accepts]
    exact ⟨False.elim, fun ⟨_, _, _, _, hf⟩ => hf⟩
  | @imp n m φ ψ ihφ ihψ =>
    intro t; rw [wordMSOCompile, compAnd_accepts, compTrackValid_accepts, compImp_accepts,
      ihφ, ihψ]; constructor
    · rintro ⟨hv, himp⟩; obtain ⟨w, ρv, ρs, rfl⟩ := (mem_validLang_iff _).mp hv
      refine ⟨w, ρv, ρs, rfl, fun hφ => ?_⟩
      obtain ⟨w', ρv', ρs', henc, hψ'⟩ := himp ⟨w, ρv, ρs, rfl, hφ⟩
      exact (encodeTrack_sat_eq (φ := ψ) henc).mpr hψ'
    · rintro ⟨w, ρv, ρs, rfl, himp⟩
      refine ⟨(mem_validLang_iff _).mpr ⟨w, ρv, ρs, rfl⟩, fun ⟨w', ρv', ρs', henc, hφ'⟩ => ?_⟩
      exact ⟨w, ρv, ρs, rfl, himp ((encodeTrack_sat_eq (φ := φ) henc).mpr hφ')⟩
  | @exFO n m φ ih =>
    intro t; rw [wordMSOCompile, compTrackProj_accepts]; simp only [ih]; constructor
    · rintro ⟨t', rfl, w, ρv', ρs, rfl, hs⟩
      exact ⟨w, Fin.tail ρv', ρs,
        by simp only [encodeTrack, List.map_ofFn, Function.comp_def]; congr 1,
        ρv' 0, by simpa [Fin.cons_self_tail] using hs⟩
    · rintro ⟨w, ρv, ρs, rfl, p, hs⟩
      exact ⟨_, by simp only [encodeTrack, List.map_ofFn, Function.comp_def]; congr 1,
        w, Fin.cons p ρv, ρs, rfl, hs⟩
  | @exSO n m φ ih =>
    intro t; rw [wordMSOCompile, compTrackProj_accepts]; simp only [ih]; constructor
    · rintro ⟨t', rfl, w, ρv, ρs', rfl, hs⟩
      exact ⟨w, ρv, Fin.tail ρs',
        by simp only [encodeTrack, List.map_ofFn, Function.comp_def]; congr 1,
        ρs' 0, by simpa [Fin.cons_self_tail] using hs⟩
    · rintro ⟨w, ρv, ρs, rfl, S, hs⟩
      exact ⟨_, by simp only [encodeTrack, List.map_ofFn, Function.comp_def]; congr 1,
        w, ρv, Fin.cons S ρs, rfl, hs⟩

private lemma wordMSO_isRegular {α : Type u} [Finite α] (φ : WordMSO α 0 0) : φ.lang.IsRegular := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let M := compTrackProj Prod.fst (wordMSOCompile φ)
  refine (Language.isRegular_iff.{u, 0}).mpr ⟨M.σ, M.fin, M.dfa, ?_⟩
  ext w; simp only [M, compTrackProj_accepts, wordMSOCompile_accepts, WordMSO.mem_lang]
  constructor
  · rintro ⟨_, hw, w', ρv', ρs', rfl, hs⟩
    have hw' : w' = w := by
      simpa [encodeTrack, List.map_ofFn, Function.comp_def, List.ofFn_getElem] using hw
    subst hw'; have : ρv' = Fin.elim0 := funext fun i => i.elim0
    have : ρs' = Fin.elim0 := funext fun X => X.elim0; subst_vars; exact hs
  · intro h; exact ⟨encodeTrack w Fin.elim0 Fin.elim0,
      by simp [encodeTrack, List.map_ofFn, Function.comp_def, List.ofFn_getElem],
      w, Fin.elim0, Fin.elim0, rfl, h⟩

private def bigAnd {α : Type u} {n m : ℕ} : List (WordMSO α n m) → WordMSO α n m
  | [] => .top | φ :: l => φ.and (bigAnd l)

private lemma sat_bigAnd {α : Type u} {n m} (w : List α) (ρv : Fin n → Fin w.length)
    (ρs : Fin m → Set (Fin w.length)) (l : List (WordMSO α n m)) :
    (bigAnd l).Sat w ρv ρs ↔ ∀ φ ∈ l, φ.Sat w ρv ρs := by
  induction l with | nil => simp [bigAnd] | cons _ _ ih => simp [bigAnd, ih]

private def bigOr {α : Type u} {n m : ℕ} : List (WordMSO α n m) → WordMSO α n m
  | [] => .bot | φ :: l => φ.or (bigOr l)

private lemma sat_bigOr {α : Type u} {n m} (w : List α) (ρv : Fin n → Fin w.length)
    (ρs : Fin m → Set (Fin w.length)) (l : List (WordMSO α n m)) :
    (bigOr l).Sat w ρv ρs ↔ ∃ φ ∈ l, φ.Sat w ρv ρs := by
  induction l with | nil => simp [bigOr] | cons _ _ ih => simp [bigOr, ih]

private def exSOMany {α : Type u} : ∀ (k : ℕ) {n : ℕ}, WordMSO α n k → WordMSO α n 0
  | 0, _, φ => φ | k + 1, _, φ => exSOMany k (.exSO φ)

private lemma sat_exSOMany {α : Type u} :
    ∀ (k : ℕ) {n : ℕ} (w : List α) (ρv : Fin n → Fin w.length) (φ : WordMSO α n k),
      (exSOMany k φ).Sat w ρv Fin.elim0 ↔ ∃ ρs : Fin k → Set (Fin w.length), φ.Sat w ρv ρs
  | 0, _, _, _, _ => ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨ρs, h⟩ => by
      have : ρs = Fin.elim0 := funext fun i => i.elim0; rwa [← this]⟩
  | k + 1, _, _, _, _ => by
    rw [exSOMany, sat_exSOMany k]; simp only [WordMSO.sat_exSO]
    exact ⟨fun ⟨ρs, S, h⟩ => ⟨Fin.cons S ρs, h⟩,
      fun ⟨ρs, h⟩ => ⟨Fin.tail ρs, ρs 0, by simpa [Fin.cons_self_tail] using h⟩⟩

private lemma isDefinable_of_dfa {α : Type u} [Finite α] {k : ℕ} (M : DFA α (Fin k)) :
    WordMSO.IsDefinable M.accepts := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let st : List (Fin k) := List.finRange k; let al : List α := (Finset.univ : Finset α).toList
  have hst : ∀ q : Fin k, q ∈ st := List.mem_finRange
  have hal : ∀ a : α, a ∈ al := fun a => Finset.mem_toList.mpr (Finset.mem_univ a)
  let isEmpty : WordMSO α 0 0 := WordMSO.not (.exFO .top)
  let partF : WordMSO α 0 k := .allFO (WordMSO.and (bigOr (st.map fun q => .mem 0 q))
    (bigAnd (st.flatMap fun q₁ => st.map fun q₂ =>
      if q₁ = q₂ then .top else WordMSO.not (WordMSO.and (.mem 0 q₁) (.mem 0 q₂)))))
  let initF : WordMSO α 0 k := .allFO (.imp (.allFO (WordMSO.not (.lt 0 1)))
    (bigAnd (al.map fun a => .imp (.letter a 0) (.mem 0 (M.step M.start a)))))
  let isSucc : WordMSO α 2 k :=
    WordMSO.and (.lt 1 0) (.allFO (WordMSO.not (WordMSO.and (.lt 2 0) (.lt 0 1))))
  let transF : WordMSO α 0 k := .allFO (.allFO (.imp isSucc (bigAnd (st.flatMap fun q =>
    al.map fun a => .imp (WordMSO.and (.mem 1 q) (.letter a 0)) (.mem 0 (M.step q a))))))
  let accF : WordMSO α 0 k := .allFO (.imp (.allFO (WordMSO.not (.lt 1 0)))
    (bigOr ((st.filter fun q => decide (q ∈ M.accept)).map fun q => .mem 0 q)))
  refine ⟨WordMSO.or (WordMSO.and isEmpty (if M.start ∈ M.accept then .top else .bot))
    (WordMSO.and (WordMSO.not isEmpty)
      (exSOMany k (WordMSO.and partF (WordMSO.and initF (WordMSO.and transF accF))))), ?_⟩
  ext w; simp only [WordMSO.mem_lang, DFA.mem_accepts, WordMSO.sat_or, WordMSO.sat_and,
    WordMSO.sat_not, isEmpty, WordMSO.sat_exFO, WordMSO.sat_top, exists_true_iff_nonempty]
  cases w with
  | nil =>
    have he : ¬Nonempty (Fin ([] : List α).length) := fun ⟨p⟩ => Nat.not_lt_zero p.1 p.2
    simp only [he, not_false_eq_true, true_and, not_true_eq_false, false_and, or_false,
      DFA.eval_nil]
    split_ifs with h <;> simp [h]
  | cons a w' =>
    have hne : Nonempty (Fin (a :: w').length) := ⟨⟨0, Nat.succ_pos _⟩⟩
    simp only [hne, not_true_eq_false, false_and, not_false_eq_true, true_and, false_or,
      sat_exSOMany, WordMSO.sat_and, partF, initF, transF, accF, WordMSO.sat_allFO]
    set w := a :: w'; constructor
    · rintro ⟨ρs, hpart, hinit, htrans, hacc⟩
      have huniq : ∀ p q₁ q₂, q₁ ≠ q₂ → p ∈ ρs q₁ → p ∉ ρs q₂ := fun p q₁ q₂ hne' h1 h2 => by
        have hp := (hpart p).2; rw [sat_bigAnd] at hp
        simpa [hne', h1, h2] using
          hp _ (List.mem_flatMap.mpr ⟨q₁, hst q₁, List.mem_map.mpr ⟨q₂, hst q₂, rfl⟩⟩)
      have hrun : ∀ (i : ℕ) (hi : i < w.length),
          (⟨i, hi⟩ : Fin w.length) ∈ ρs (M.eval (w.take (i + 1))) := fun i => by
        induction i with
        | zero =>
          intro hi; have h0 := hinit ⟨0, hi⟩
          simp only [WordMSO.sat_imp, WordMSO.sat_allFO, WordMSO.sat_not, WordMSO.sat_lt,
            Fin.cons_zero, Fin.cons_one, sat_bigAnd, List.mem_map] at h0
          have hs := h0 (fun _ => by simp) _ ⟨w[0], hal w[0], rfl⟩
          change (⟨0, hi⟩ : Fin w.length) ∈ ρs (M.eval [w[0]])
          rw [DFA.eval_singleton]; exact hs rfl
        | succ i ih =>
          intro hi; have hi0 : i < w.length := Nat.lt_of_succ_lt hi
          have htr := htrans ⟨i, hi0⟩ ⟨i + 1, hi⟩
          simp only [WordMSO.sat_imp, isSucc, WordMSO.sat_and, WordMSO.sat_lt, WordMSO.sat_allFO,
            WordMSO.sat_not, Fin.cons_zero, Fin.cons_one, sat_bigAnd, List.mem_flatMap,
            List.mem_map] at htr
          have hsc : (⟨i, hi0⟩ : Fin w.length) < ⟨i + 1, hi⟩ ∧
              ∀ z : Fin w.length, ¬((⟨i, hi0⟩ : Fin w.length) < z ∧ z < ⟨i + 1, hi⟩) :=
            ⟨Nat.lt_succ_self i, fun z => by simp only [Fin.lt_def]; omega⟩
          have hs := htr hsc _ ⟨M.eval (w.take (i + 1)), hst _, w[i + 1], hal _, rfl⟩
          simp only [WordMSO.sat_imp, WordMSO.sat_and, WordMSO.sat_mem, WordMSO.sat_letter,
            Fin.cons_zero, Fin.cons_one] at hs
          rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
            DFA.eval_append_singleton]; exact hs ⟨ih hi0, rfl⟩
      have hl : w.length - 1 < w.length := Nat.sub_lt (Nat.succ_pos _) Nat.one_pos
      have hin := hrun (w.length - 1) hl
      rw [show w.take (w.length - 1 + 1) = w from by
        rw [Nat.sub_add_cancel (by simp [w])]; exact List.take_length] at hin
      have hmx := hacc ⟨w.length - 1, hl⟩
      simp only [WordMSO.sat_imp, WordMSO.sat_allFO, WordMSO.sat_not, WordMSO.sat_lt,
        Fin.cons_zero, Fin.cons_one, sat_bigOr, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at hmx
      obtain ⟨_, ⟨q, ⟨_, hq⟩, rfl⟩, hqm⟩ := hmx (fun q => by simp only [Fin.lt_def]; omega)
      have he : M.eval w = q := by by_contra hne'; exact huniq _ _ _ hne' hin hqm
      exact he ▸ hq
    · intro haccM
      let ρs : Fin k → Set (Fin w.length) := fun q => {p | M.eval (w.take (p.1 + 1)) = q}
      refine ⟨ρs, fun p => ?_, fun p => ?_, fun p q => ?_, fun p => ?_⟩
      · simp only [sat_bigOr, sat_bigAnd, List.mem_map, List.mem_flatMap]
        refine ⟨⟨_, ⟨M.eval (w.take (p.1 + 1)), hst _, rfl⟩, by simp [ρs]⟩, ?_⟩
        rintro _ ⟨q₁, _, q₂, _, rfl⟩; split_ifs with h
        · simp
        · simp only [WordMSO.sat_not, WordMSO.sat_and, WordMSO.sat_mem, Fin.cons_zero]
          exact fun ⟨h1, h2⟩ => h (h1.symm.trans h2)
      · simp only [WordMSO.sat_imp, WordMSO.sat_allFO, WordMSO.sat_not, WordMSO.sat_lt,
          Fin.cons_zero, Fin.cons_one, sat_bigAnd, List.mem_map]
        rintro hmin _ ⟨b, _, rfl⟩ hb; simp only [WordMSO.sat_letter, Fin.cons_zero] at hb
        have hp0 : p.1 = 0 := by by_contra h; exact hmin ⟨0, Nat.succ_pos _⟩ (Nat.pos_of_ne_zero h)
        change M.eval (w.take (p.1 + 1)) = M.step M.start b
        rw [show w.take (p.1 + 1) = [w[p]] by simp [hp0, w], DFA.eval_singleton, hb]
      · simp only [WordMSO.sat_imp, isSucc, WordMSO.sat_and, WordMSO.sat_lt, WordMSO.sat_allFO,
          WordMSO.sat_not, Fin.cons_zero, Fin.cons_one, sat_bigAnd, List.mem_flatMap, List.mem_map]
        rintro ⟨hlt, hno⟩ _ ⟨s, _, b, _, rfl⟩ hsb
        simp only [WordMSO.sat_and, WordMSO.sat_mem, WordMSO.sat_letter, Fin.cons_zero,
          Fin.cons_one] at hsb
        have hq : q.1 = p.1 + 1 := by
          by_contra h; have hl' : p.1 + 1 < q.1 := by change p.1 < q.1 at hlt; omega
          exact hno ⟨p.1 + 1, lt_trans hl' q.2⟩ ⟨Nat.lt_succ_self _, hl'⟩
        change M.eval (w.take (q.1 + 1)) = M.step s b
        rw [hq, List.take_add_one, List.getElem?_eq_getElem (by omega : p.1 + 1 < w.length),
          Option.toList_some, DFA.eval_append_singleton, hsb.1, ← hsb.2,
          show w[p.1 + 1] = w[q] from by simp [hq]]
      · simp only [WordMSO.sat_imp, WordMSO.sat_allFO, WordMSO.sat_not, WordMSO.sat_lt,
          Fin.cons_zero, Fin.cons_one, sat_bigOr, List.mem_map, List.mem_filter,
          decide_eq_true_eq]
        intro hmax; have hp : p.1 + 1 = w.length := by
          by_contra h
          exact hmax ⟨w.length - 1, Nat.sub_lt (Nat.succ_pos _) Nat.one_pos⟩
            (show p.1 < w.length - 1 by omega)
        exact ⟨_, ⟨M.eval w, ⟨hst _, haccM⟩, rfl⟩, by simp [ρs, hp]⟩

/-- **Büchi–Elgot–Trakhtenbrot Theorem**: over a finite alphabet, a language of finite words is
definable in monadic second-order logic `MSO(<, (P_a)_{a ∈ α})` if and only if it is regular. -/
theorem buchiElgot_msoFiniteWord_iff_regular {α : Type u} [Finite α]
    (L : Language α) : WordMSO.IsDefinable L ↔ L.IsRegular := by
  constructor
  · rintro ⟨φ, rfl⟩; exact wordMSO_isRegular φ
  · intro hL; obtain ⟨σ, _, M, rfl⟩ := (Language.isRegular_iff.{u, 0}).mp hL
    have hdef := isDefinable_of_dfa (M.reindex (Fintype.equivFin σ))
    rwa [DFA.accepts_reindex] at hdef

/-- Corollary of Büchi–Elgot–Trakhtenbrot for languages of nonempty finite words: a language
`L ⊆ α⁺` of nonempty words is regular if and only if some closed MSO sentence agrees with `L` on
all nonempty words. -/
theorem buchiElgot_msoNonemptyWord_iff_regular {α : Type u} [Finite α]
    (L : Language α) (hL : ∀ w ∈ L, w ≠ []) :
    (∃ φ : WordMSO α 0 0, ∀ w : List α, w ≠ [] → (w ∈ L ↔ WordMSO.Sat w Fin.elim0 Fin.elim0 φ)) ↔
      L.IsRegular := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hdef : WordMSO.IsDefinable L := by
      refine ⟨WordMSO.and (.exFO (.eq (0 : Fin 1) 0)) φ, ?_⟩
      ext w
      cases w with
      | nil =>
        simp only [WordMSO.mem_lang, WordMSO.sat_and, WordMSO.sat_exFO, List.length_nil,
          IsEmpty.exists_iff, false_and]
        exact ⟨False.elim, fun hw => (hL [] hw rfl).elim⟩
      | cons a ws =>
        have hne : a :: ws ≠ [] := List.cons_ne_nil a ws
        have hex : WordMSO.Sat (a :: ws) Fin.elim0 Fin.elim0 (.exFO (.eq (0 : Fin 1) 0)) :=
          ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
        simpa [WordMSO.mem_lang, WordMSO.sat_and, hex] using (hφ (a :: ws) hne).symm
    exact (buchiElgot_msoFiniteWord_iff_regular L).mp hdef
  · intro hreg
    obtain ⟨φ, hφ⟩ := (buchiElgot_msoFiniteWord_iff_regular L).mpr hreg
    exact ⟨φ, fun w _ => by rw [← hφ]; rfl⟩

end PaperLib.Logic.KripkeJoyalGentzenBuchi
