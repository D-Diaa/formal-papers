module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Basic

import Mathlib.Data.Finset.Card

/-!
# Propositional Dynamic Logic: Syntax, Substitutions, and Fischer–Ladner Closure

This module develops the syntactic foundations of Propositional Dynamic Logic ($\mathrm{PDL}$) over
arbitrary types `Atom : Type u` of atomic propositions and `Prog : Type v` of atomic programs under
standard Lean axioms:

- Mutual inductive syntax `PaperLib.PDL.Formula` ($\bot, p, \neg\varphi, \varphi \land \psi$) and
  `PaperLib.PDL.Program` ($a, \tau?, \alpha \cup \beta, \alpha ; \beta, \alpha^\ast$), with
  derived Boolean connectives (`top`, `or`, `imp`, `iff`), diamond modalities (`dia`), iterated box
  prefixes (`Formula.boxes`), finite list/set conjunctions and disjunctions (`conjList`,
  `disjList`, `conjFinset`, `disjFinset`), and sequential/choice program folds (`seqList`,
  `choiceList`).
- Shallow structural recursion (`Program.shallowRec`), shallow test sets (`Program.tests`),
  shallow subprograms (`Program.subprograms`), program size (`Program.size`), and atomicity
  check (`Program.isAtomic`).
- Atomic proposition and program vocabularies (`Formula.atomVoc`, `Formula.progVoc`,
  `Program.atomVoc`, `Program.progVoc`, `Sequent.atomVoc`, `Sequent.progVoc`).
- Uniform substitutions (`Formula.subst`, `Program.subst`), single-variable substitutions
  (`Formula.substSingle`, `Program.substSingle`), and vocabulary maps (`Formula.map`,
  `Program.map`).
- Single negation (`Formula.singleNeg`), basic formulas and sequents (`Formula.IsBasic`,
  `Sequent.IsBasic`), and the finite Fischer–Ladner closure (`IsFischerLadnerClosed`,
  `fischerLadner`).

## Main definitions

- `PaperLib.PDL.Formula`, `PaperLib.PDL.Program`: mutually inductive PDL formulas and programs.
- `PaperLib.PDL.Formula.top`, `PaperLib.PDL.Formula.or`, `PaperLib.PDL.Formula.imp`,
  `PaperLib.PDL.Formula.iff`, `PaperLib.PDL.Formula.dia`, `PaperLib.PDL.Formula.boxes`,
  `PaperLib.PDL.Formula.conjList`, `PaperLib.PDL.Formula.disjList`,
  `PaperLib.PDL.Formula.conjFinset`, `PaperLib.PDL.Formula.disjFinset`,
  `PaperLib.PDL.Program.seqList`, `PaperLib.PDL.Program.choiceList`.
- `PaperLib.PDL.Program.shallowRec`, `PaperLib.PDL.Program.tests`,
  `PaperLib.PDL.Program.subprograms`, `PaperLib.PDL.Program.size`,
  `PaperLib.PDL.Program.isAtomic`.
- `PaperLib.PDL.Formula.atomVoc`, `PaperLib.PDL.Formula.progVoc`,
  `PaperLib.PDL.Program.atomVoc`, `PaperLib.PDL.Program.progVoc`,
  `PaperLib.PDL.Sequent.atomVoc`, `PaperLib.PDL.Sequent.progVoc`.
- `PaperLib.PDL.Formula.subst`, `PaperLib.PDL.Program.subst`,
  `PaperLib.PDL.Formula.substSingle`, `PaperLib.PDL.Program.substSingle`,
  `PaperLib.PDL.Formula.map`, `PaperLib.PDL.Program.map`.
- `PaperLib.PDL.Formula.singleNeg`, `PaperLib.PDL.Formula.IsBasic`,
  `PaperLib.PDL.Sequent.IsBasic`, `PaperLib.PDL.IsFischerLadnerClosed`,
  `PaperLib.PDL.fischerLadner`.

## Main results

- `PaperLib.PDL.mutual_rec`: mutual structural induction principle for PDL formulas and programs.
- `PaperLib.PDL.subset_fischerLadner`, `PaperLib.PDL.isFischerLadnerClosed_fischerLadner`,
  `PaperLib.PDL.fischerLadner_minimal`, `PaperLib.PDL.fischerLadner_mono`,
  `PaperLib.PDL.fischerLadner_idem`: constructive minimality and closure properties of the
  Fischer–Ladner closure.

## References

* M. J. Fischer and R. E. Ladner, *Propositional dynamic logic of regular programs*, Journal of
  Computer and System Sciences 18 (1979), 194–211, doi:10.1016/0022-0000(79)90046-1.
* R. Goré and F. Widmann, *Optimal and cut-free tableaux for propositional dynamic logic with
  converse*, Automated Reasoning (IJCAR 2010), Lecture Notes in Computer Science 6173, Springer
  (2010), 225–239, doi:10.1007/978-3-642-14203-1_19, arXiv:1002.0172.
* S. Frittella, G. Greco, A. Kurz, and A. Palmigiano, *Multi-type display calculus for propositional
  dynamic logic*, Journal of Logic and Computation 26 (2016), 2067–2104,
  doi:10.1093/logcom/exu064, arXiv:1805.09144.
-/

public section

namespace PaperLib.PDL

universe u v u' v' w

/-! ### Mutually Inductive Syntax of PDL Formulas and Programs -/

mutual
  /-- Formulas of Propositional Dynamic Logic over atomic propositions `Atom` and atomic
  programs `Prog`. -/
  inductive Formula (Atom : Type u) (Prog : Type v) : Type (max u v)
    /-- Falsum $\bot$. -/
    | bot : Formula Atom Prog
    /-- Atomic proposition $p \in \mathrm{Atom}$. -/
    | atom (p : Atom) : Formula Atom Prog
    /-- Classical negation $\neg \varphi$. -/
    | neg (φ : Formula Atom Prog) : Formula Atom Prog
    /-- Conjunction $\varphi \land \psi$. -/
    | and (φ ψ : Formula Atom Prog) : Formula Atom Prog
    /-- Program box modality $[\alpha]\varphi$. -/
    | box (α : Program Atom Prog) (φ : Formula Atom Prog) : Formula Atom Prog
    deriving DecidableEq

  /-- Programs of Propositional Dynamic Logic over atomic propositions `Atom` and atomic
  programs `Prog`. -/
  inductive Program (Atom : Type u) (Prog : Type v) : Type (max u v)
    /-- Atomic program $a \in \mathrm{Prog}$. -/
    | atom (a : Prog) : Program Atom Prog
    /-- Test program $\tau?$. -/
    | test (τ : Formula Atom Prog) : Program Atom Prog
    /-- Nondeterministic choice $\alpha \cup \beta$. -/
    | choice (α β : Program Atom Prog) : Program Atom Prog
    /-- Sequential composition $\alpha ; \beta$. -/
    | seq (α β : Program Atom Prog) : Program Atom Prog
    /-- Kleene iteration $\alpha^\ast$. -/
    | star (α : Program Atom Prog) : Program Atom Prog
    deriving DecidableEq
end

namespace Formula

variable {Atom : Type u} {Prog : Type v}

/-- `Formula Atom Prog` is inhabited by `.bot`. -/
instance instInhabited : Inhabited (Formula Atom Prog) := ⟨.bot⟩

/-- Verum $\top \coloneqq \neg \bot$. -/
@[expose] def top : Formula Atom Prog := .neg .bot

/-- Definitional expansion of `Formula.top`. -/
lemma top_def : (top : Formula Atom Prog) = .neg .bot := rfl

/-- Disjunction $\varphi \lor \psi \coloneqq \neg(\neg \varphi \land \neg \psi)$. -/
@[expose] def or (φ ψ : Formula Atom Prog) : Formula Atom Prog := .neg (.and (.neg φ) (.neg ψ))

/-- Definitional expansion of `Formula.or`. -/
lemma or_def (φ ψ : Formula Atom Prog) : φ.or ψ = .neg (.and (.neg φ) (.neg ψ)) := rfl

/-- Material implication $\varphi \to \psi \coloneqq \neg(\varphi \land \neg \psi)$. -/
@[expose] def imp (φ ψ : Formula Atom Prog) : Formula Atom Prog := .neg (.and φ (.neg ψ))

/-- Definitional expansion of `Formula.imp`. -/
lemma imp_def (φ ψ : Formula Atom Prog) : φ.imp ψ = .neg (.and φ (.neg ψ)) := rfl

/-- Material biconditional $\varphi \leftrightarrow \psi \coloneqq
(\varphi \to \psi) \land (\psi \to \varphi)$. -/
@[expose] def iff (φ ψ : Formula Atom Prog) : Formula Atom Prog := .and (φ.imp ψ) (ψ.imp φ)

/-- Definitional expansion of `Formula.iff`. -/
lemma iff_def (φ ψ : Formula Atom Prog) : φ.iff ψ = .and (φ.imp ψ) (ψ.imp φ) := rfl

/-- Diamond modality $\langle \alpha \rangle \varphi \coloneqq \neg [\alpha] \neg \varphi$. -/
@[expose] def dia (α : Program Atom Prog) (φ : Formula Atom Prog) : Formula Atom Prog :=
  .neg (.box α (.neg φ))

/-- Definitional expansion of `Formula.dia`. -/
lemma dia_def (α : Program Atom Prog) (φ : Formula Atom Prog) :
    dia α φ = .neg (.box α (.neg φ)) := rfl

/-- Iterated box prefix
$\Box(\alpha_1 \cdots \alpha_n, \varphi) = [\alpha_1]\cdots[\alpha_n]\varphi$. -/
@[expose] def boxes : List (Program Atom Prog) → Formula Atom Prog → Formula Atom Prog
  | [], φ => φ
  | α :: αs, φ => .box α (boxes αs φ)

@[simp, grind =]
theorem boxes_nil (φ : Formula Atom Prog) : boxes [] φ = φ := rfl

@[simp, grind =]
theorem boxes_cons (α : Program Atom Prog) (αs : List (Program Atom Prog))
    (φ : Formula Atom Prog) :
    boxes (α :: αs) φ = .box α (boxes αs φ) := rfl

/-- Appending two program lists under `Formula.boxes` nests the prefixes. -/
@[simp, grind =]
theorem boxes_append (αs βs : List (Program Atom Prog)) (φ : Formula Atom Prog) :
    boxes (αs ++ βs) φ = boxes αs (boxes βs φ) := by
  induction αs with
  | nil => rfl
  | cons α αs ih => simp [ih]

/-- Predicate asserting that `φ` is a box formula `[\alpha]\psi`. -/
@[expose] def IsBox : Formula Atom Prog → Prop
  | .box _ _ => True
  | _ => False

/-- Definitional expansion of `Formula.IsBox`. -/
lemma isBox_def (φ : Formula Atom Prog) :
    φ.IsBox = match φ with | .box _ _ => True | _ => False := rfl

/-- Decidability of `Formula.IsBox`. -/
instance instDecidablePredIsBox : DecidablePred (IsBox (Atom := Atom) (Prog := Prog))
  | .box _ _ => isTrue trivial
  | .bot => isFalse id
  | .atom _ => isFalse id
  | .neg _ => isFalse id
  | .and _ _ => isFalse id

@[simp]
theorem isBox_box (α : Program Atom Prog) (φ : Formula Atom Prog) :
    (Formula.box α φ).IsBox := trivial

@[simp]
theorem not_isBox_bot : ¬ (Formula.bot (Atom := Atom) (Prog := Prog)).IsBox := id

@[simp]
theorem not_isBox_atom (p : Atom) : ¬ (Formula.atom (Prog := Prog) p).IsBox := id

@[simp]
theorem not_isBox_neg (φ : Formula Atom Prog) : ¬ (Formula.neg φ).IsBox := id

@[simp]
theorem not_isBox_and (φ ψ : Formula Atom Prog) : ¬ (Formula.and φ ψ).IsBox := id

/-- Conjunction of a list of formulas, returning `top` on `[]`. -/
@[expose] def conjList : List (Formula Atom Prog) → Formula Atom Prog
  | [] => top
  | φ :: l => .and φ (conjList l)

@[simp, grind =]
theorem conjList_nil : (conjList [] : Formula Atom Prog) = top := rfl

@[simp, grind =]
theorem conjList_cons (φ : Formula Atom Prog) (l : List (Formula Atom Prog)) :
    conjList (φ :: l) = .and φ (conjList l) := rfl

/-- Disjunction of a list of formulas, returning `bot` on `[]`. -/
@[expose] def disjList : List (Formula Atom Prog) → Formula Atom Prog
  | [] => .bot
  | φ :: l => or φ (disjList l)

@[simp, grind =]
theorem disjList_nil : (disjList [] : Formula Atom Prog) = .bot := rfl

@[simp, grind =]
theorem disjList_cons (φ : Formula Atom Prog) (l : List (Formula Atom Prog)) :
    disjList (φ :: l) = or φ (disjList l) := rfl

/-- Conjunction of a finite set of formulas via its canonical list representation. -/
@[expose] noncomputable def conjFinset (s : Finset (Formula Atom Prog)) : Formula Atom Prog :=
  conjList s.toList

/-- Definitional expansion of `Formula.conjFinset`. -/
lemma conjFinset_def (s : Finset (Formula Atom Prog)) :
    conjFinset s = conjList s.toList := rfl

/-- Disjunction of a finite set of formulas via its canonical list representation. -/
@[expose] noncomputable def disjFinset (s : Finset (Formula Atom Prog)) : Formula Atom Prog :=
  disjList s.toList

/-- Definitional expansion of `Formula.disjFinset`. -/
lemma disjFinset_def (s : Finset (Formula Atom Prog)) :
    disjFinset s = disjList s.toList := rfl

end Formula

/-! ### Shallow Program Operations, Subprograms, and Test Sets -/

namespace Program

variable {Atom : Type u} {Prog : Type v}

/-- `Program Atom Prog` is inhabited by `.test .bot`. -/
instance instInhabited : Inhabited (Program Atom Prog) := ⟨.test .bot⟩

/-- Shallow structural recursion principle on `PaperLib.PDL.Program`, treating tests $\tau?$ as
base cases. -/
@[expose] def shallowRec {motive : Program Atom Prog → Sort w}
    (atom : ∀ a, motive (.atom a))
    (test : ∀ τ, motive (.test τ))
    (choice : ∀ α β, motive α → motive β → motive (.choice α β))
    (seq : ∀ α β, motive α → motive β → motive (.seq α β))
    (star : ∀ α, motive α → motive (.star α)) : ∀ α, motive α
  | .atom a => atom a
  | .test τ => test τ
  | .choice α β => choice α β (shallowRec atom test choice seq star α)
      (shallowRec atom test choice seq star β)
  | .seq α β => seq α β (shallowRec atom test choice seq star α)
      (shallowRec atom test choice seq star β)
  | .star α => star α (shallowRec atom test choice seq star α)

/-- Sequential fold $\alpha_1 ; \cdots ; \alpha_n$ of a list of programs, returning $\top?$ on `[]`.
-/
@[expose] def seqList : List (Program Atom Prog) → Program Atom Prog
  | [] => .test Formula.top
  | [α] => α
  | α :: β :: γs => .seq α (seqList (β :: γs))

@[simp, grind =]
theorem seqList_nil : (seqList [] : Program Atom Prog) = .test Formula.top := rfl

@[simp, grind =]
theorem seqList_singleton (α : Program Atom Prog) : seqList [α] = α := rfl

@[simp, grind =]
theorem seqList_cons_cons (α β : Program Atom Prog) (γs : List (Program Atom Prog)) :
    seqList (α :: β :: γs) = .seq α (seqList (β :: γs)) := rfl

/-- Nondeterministic choice fold $\alpha_1 \cup \cdots \cup \alpha_n$ of a list of programs,
returning $\bot?$ on `[]`. -/
@[expose] def choiceList : List (Program Atom Prog) → Program Atom Prog
  | [] => .test .bot
  | [α] => α
  | α :: β :: γs => .choice α (choiceList (β :: γs))

@[simp, grind =]
theorem choiceList_nil : (choiceList [] : Program Atom Prog) = .test .bot := rfl

@[simp, grind =]
theorem choiceList_singleton (α : Program Atom Prog) : choiceList [α] = α := rfl

@[simp, grind =]
theorem choiceList_cons_cons (α β : Program Atom Prog) (γs : List (Program Atom Prog)) :
    choiceList (α :: β :: γs) = .choice α (choiceList (β :: γs)) := rfl

/-- Boolean test for whether a program is an atomic program `a`. -/
@[expose] def isAtomic : Program Atom Prog → Bool
  | .atom _ => true
  | _ => false

@[simp, grind =]
theorem isAtomic_atom (a : Prog) : (Program.atom (Atom := Atom) a).isAtomic = true := rfl

@[simp, grind =]
theorem isAtomic_test (τ : Formula Atom Prog) : (Program.test τ).isAtomic = false := rfl

@[simp, grind =]
theorem isAtomic_choice (α β : Program Atom Prog) : (Program.choice α β).isAtomic = false := rfl

@[simp, grind =]
theorem isAtomic_seq (α β : Program Atom Prog) : (Program.seq α β).isAtomic = false := rfl

@[simp, grind =]
theorem isAtomic_star (α : Program Atom Prog) : (Program.star α).isAtomic = false := rfl

/-- `α.isAtomic = true` if and only if `α` is of the form `Program.atom a`. -/
theorem isAtomic_eq_true_iff {α : Program Atom Prog} :
    α.isAtomic = true ↔ ∃ a, α = .atom a := by
  cases α with
  | atom a => exact ⟨fun _ ↦ ⟨a, rfl⟩, fun _ ↦ rfl⟩
  | test _ | choice _ _ | seq _ _ | star _ => simp

/-- `α.isAtomic = false` if and only if `α` is not of the form `Program.atom a`. -/
theorem isAtomic_eq_false_iff {α : Program Atom Prog} :
    α.isAtomic = false ↔ ∀ a, α ≠ .atom a := by
  cases α <;> simp

/-- Shallow program length $|\alpha|$, counting atomic programs and shallow tests as `1`. -/
@[expose] def size : Program Atom Prog → ℕ
  | .atom _ => 1
  | .test _ => 1
  | .choice α β => 1 + α.size + β.size
  | .seq α β => 1 + α.size + β.size
  | .star α => 1 + α.size

@[simp, grind =]
theorem size_atom (a : Prog) : (Program.atom (Atom := Atom) a).size = 1 := rfl

@[simp, grind =]
theorem size_test (τ : Formula Atom Prog) : (Program.test τ).size = 1 := rfl

@[simp, grind =]
theorem size_choice (α β : Program Atom Prog) :
    (Program.choice α β).size = 1 + α.size + β.size := rfl

@[simp, grind =]
theorem size_seq (α β : Program Atom Prog) :
    (Program.seq α β).size = 1 + α.size + β.size := rfl

@[simp, grind =]
theorem size_star (α : Program Atom Prog) : (Program.star α).size = 1 + α.size := rfl

/-- Every program has strictly positive shallow size. -/
theorem size_pos (α : Program Atom Prog) : 0 < α.size := by
  cases α <;> simp <;> omega

section FinsetOps

variable [DecidableEq Atom] [DecidableEq Prog]

/-- Finite set $\mathrm{Tests}(\alpha)$ of shallow test formulas occurring in $\alpha$. -/
@[expose] def tests : Program Atom Prog → Finset (Formula Atom Prog)
  | .atom _ => ∅
  | .test τ => {τ}
  | .choice α β => α.tests ∪ β.tests
  | .seq α β => α.tests ∪ β.tests
  | .star α => α.tests

@[simp, grind =]
theorem tests_atom (a : Prog) : (Program.atom (Atom := Atom) a).tests = ∅ := rfl

@[simp, grind =]
theorem tests_test (τ : Formula Atom Prog) : (Program.test τ).tests = {τ} := rfl

@[simp, grind =]
theorem tests_choice (α β : Program Atom Prog) :
    (Program.choice α β).tests = α.tests ∪ β.tests := rfl

@[simp, grind =]
theorem tests_seq (α β : Program Atom Prog) :
    (Program.seq α β).tests = α.tests ∪ β.tests := rfl

@[simp, grind =]
theorem tests_star (α : Program Atom Prog) : (Program.star α).tests = α.tests := rfl

/-- Finite set $\mathrm{Progs}(\alpha)$ of shallow subprograms of $\alpha$. -/
@[expose] def subprograms : Program Atom Prog → Finset (Program Atom Prog)
  | .atom a => {.atom a}
  | .test τ => {.test τ}
  | .choice α β => insert (.choice α β) (α.subprograms ∪ β.subprograms)
  | .seq α β => insert (.seq α β) (α.subprograms ∪ β.subprograms)
  | .star α => insert (.star α) α.subprograms

@[simp, grind =]
theorem subprograms_atom (a : Prog) :
    (Program.atom (Atom := Atom) a).subprograms = {.atom a} := rfl

@[simp, grind =]
theorem subprograms_test (τ : Formula Atom Prog) :
    (Program.test τ).subprograms = {.test τ} := rfl

@[simp, grind =]
theorem subprograms_choice (α β : Program Atom Prog) :
    (Program.choice α β).subprograms = insert (.choice α β) (α.subprograms ∪ β.subprograms) := rfl

@[simp, grind =]
theorem subprograms_seq (α β : Program Atom Prog) :
    (Program.seq α β).subprograms = insert (.seq α β) (α.subprograms ∪ β.subprograms) := rfl

@[simp, grind =]
theorem subprograms_star (α : Program Atom Prog) :
    (Program.star α).subprograms = insert (.star α) α.subprograms := rfl

/-- Every program belongs to its own shallow subprogram set. -/
@[simp]
theorem self_mem_subprograms (α : Program Atom Prog) : α ∈ α.subprograms := by
  cases α <;> simp

/-- Induction principle for shallow subprogram membership `β ∈ α.subprograms`. -/
theorem mem_subprograms_rec {motive : Program Atom Prog → Program Atom Prog → Prop}
    (hrefl : ∀ γ, motive γ γ)
    (hchoice_l : ∀ α₁ α₂ γ, γ ∈ α₁.subprograms → motive α₁ γ → motive (.choice α₁ α₂) γ)
    (hchoice_r : ∀ α₁ α₂ γ, γ ∈ α₂.subprograms → motive α₂ γ → motive (.choice α₁ α₂) γ)
    (hseq_l : ∀ α₁ α₂ γ, γ ∈ α₁.subprograms → motive α₁ γ → motive (.seq α₁ α₂) γ)
    (hseq_r : ∀ α₁ α₂ γ, γ ∈ α₂.subprograms → motive α₂ γ → motive (.seq α₁ α₂) γ)
    (hstar : ∀ α₁ γ, γ ∈ α₁.subprograms → motive α₁ γ → motive (.star α₁) γ) :
    ∀ {α β : Program Atom Prog}, β ∈ α.subprograms → motive α β := by
  intro α
  induction α using Program.shallowRec with
  | atom a =>
    intro β h
    rw [subprograms_atom, Finset.mem_singleton] at h
    exact h ▸ hrefl _
  | test τ =>
    intro β h
    rw [subprograms_test, Finset.mem_singleton] at h
    exact h ▸ hrefl _
  | choice α₁ α₂ ih₁ ih₂ =>
    intro β h
    rw [subprograms_choice, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact hrefl _
    · exact hchoice_l α₁ α₂ β h (ih₁ h)
    · exact hchoice_r α₁ α₂ β h (ih₂ h)
  | seq α₁ α₂ ih₁ ih₂ =>
    intro β h
    rw [subprograms_seq, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact hrefl _
    · exact hseq_l α₁ α₂ β h (ih₁ h)
    · exact hseq_r α₁ α₂ β h (ih₂ h)
  | star α₁ ih₁ =>
    intro β h
    rw [subprograms_star, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact hrefl _
    · exact hstar α₁ β h (ih₁ h)

/-- Shallow subprogram containment is transitive. -/
theorem subprograms_subset_of_mem {α β : Program Atom Prog} (h : β ∈ α.subprograms) :
    β.subprograms ⊆ α.subprograms :=
  mem_subprograms_rec (motive := fun α β ↦ β.subprograms ⊆ α.subprograms)
    (fun _ ↦ Finset.Subset.refl _)
    (fun _ _ _ _ ih ↦ ih.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _)))
    (fun _ _ _ _ ih ↦ ih.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _)))
    (fun _ _ _ _ ih ↦ ih.trans (Finset.subset_union_left.trans (Finset.subset_insert _ _)))
    (fun _ _ _ _ ih ↦ ih.trans (Finset.subset_union_right.trans (Finset.subset_insert _ _)))
    (fun _ _ _ ih ↦ ih.trans (Finset.subset_insert _ _)) h

/-- Shallow tests of a shallow subprogram are shallow tests of the ambient program. -/
theorem tests_subset_of_mem_subprograms {α β : Program Atom Prog} (h : β ∈ α.subprograms) :
    β.tests ⊆ α.tests :=
  mem_subprograms_rec (motive := fun α β ↦ β.tests ⊆ α.tests)
    (fun _ ↦ Finset.Subset.refl _)
    (fun _ _ _ _ ih ↦ ih.trans Finset.subset_union_left)
    (fun _ _ _ _ ih ↦ ih.trans Finset.subset_union_right)
    (fun _ _ _ _ ih ↦ ih.trans Finset.subset_union_left)
    (fun _ _ _ _ ih ↦ ih.trans Finset.subset_union_right)
    (fun _ _ _ ih ↦ ih) h

/-- Every shallow subprogram has size at most the ambient program. -/
theorem size_le_of_mem_subprograms {α β : Program Atom Prog} (h : β ∈ α.subprograms) :
    β.size ≤ α.size :=
  mem_subprograms_rec (motive := fun α β ↦ β.size ≤ α.size)
    (fun _ ↦ le_rfl)
    (fun _ _ _ _ ih ↦ by simp; omega)
    (fun _ _ _ _ ih ↦ by simp; omega)
    (fun _ _ _ _ ih ↦ by simp; omega)
    (fun _ _ _ _ ih ↦ by simp; omega)
    (fun _ _ _ ih ↦ by simp; omega) h

/-- Every proper shallow subprogram has strictly smaller shallow size. -/
theorem size_lt_of_mem_subprograms_ne {α β : Program Atom Prog}
    (h : β ∈ α.subprograms) (hne : β ≠ α) : β.size < α.size :=
  mem_subprograms_rec (motive := fun α β ↦ β ≠ α → β.size < α.size)
    (fun _ hne ↦ absurd rfl hne)
    (fun _ _ _ h _ _ ↦ by have := size_le_of_mem_subprograms h; simp; omega)
    (fun _ _ _ h _ _ ↦ by have := size_le_of_mem_subprograms h; simp; omega)
    (fun _ _ _ h _ _ ↦ by have := size_le_of_mem_subprograms h; simp; omega)
    (fun _ _ _ h _ _ ↦ by have := size_le_of_mem_subprograms h; simp; omega)
    (fun _ _ h _ _ ↦ by have := size_le_of_mem_subprograms h; simp; omega) h hne

end FinsetOps

end Program

/-! ### Vocabularies, Substitutions, and Atom Embeddings -/

section VocabAndSubst

variable {Atom : Type u} {Prog : Type v} {Atom' : Type u'} {Prog' : Type v'}

mutual
  /-- Set of atomic propositions occurring in a formula $\varphi$. -/
  @[expose] def Formula.atomVoc [DecidableEq Atom] : Formula Atom Prog → Finset Atom
    | .bot => ∅
    | .atom p => {p}
    | .neg φ => φ.atomVoc
    | .and φ ψ => φ.atomVoc ∪ ψ.atomVoc
    | .box α φ => α.atomVoc ∪ φ.atomVoc

  /-- Set of atomic propositions occurring in a program $\alpha$. -/
  @[expose] def Program.atomVoc [DecidableEq Atom] : Program Atom Prog → Finset Atom
    | .atom _ => ∅
    | .test τ => τ.atomVoc
    | .choice α β => α.atomVoc ∪ β.atomVoc
    | .seq α β => α.atomVoc ∪ β.atomVoc
    | .star α => α.atomVoc
end

mutual
  /-- Set of atomic programs occurring in a formula $\varphi$. -/
  @[expose] def Formula.progVoc [DecidableEq Prog] : Formula Atom Prog → Finset Prog
    | .bot => ∅
    | .atom _ => ∅
    | .neg φ => φ.progVoc
    | .and φ ψ => φ.progVoc ∪ ψ.progVoc
    | .box α φ => α.progVoc ∪ φ.progVoc

  /-- Set of atomic programs occurring in a program $\alpha$. -/
  @[expose] def Program.progVoc [DecidableEq Prog] : Program Atom Prog → Finset Prog
    | .atom a => {a}
    | .test τ => τ.progVoc
    | .choice α β => α.progVoc ∪ β.progVoc
    | .seq α β => α.progVoc ∪ β.progVoc
    | .star α => α.progVoc
end

mutual
  /-- Uniform substitution $\varphi\langle\sigma\rangle$ replacing atomic propositions via `σ`. -/
  @[expose] def Formula.subst (σ : Atom → Formula Atom' Prog) :
      Formula Atom Prog → Formula Atom' Prog
    | .bot => .bot
    | .atom p => σ p
    | .neg φ => .neg (φ.subst σ)
    | .and φ ψ => .and (φ.subst σ) (ψ.subst σ)
    | .box α φ => .box (α.subst σ) (φ.subst σ)

  /-- Uniform substitution $\alpha\langle\sigma\rangle$ on programs. -/
  @[expose] def Program.subst (σ : Atom → Formula Atom' Prog) :
      Program Atom Prog → Program Atom' Prog
    | .atom a => .atom a
    | .test τ => .test (τ.subst σ)
    | .choice α β => .choice (α.subst σ) (β.subst σ)
    | .seq α β => .seq (α.subst σ) (β.subst σ)
    | .star α => .star (α.subst σ)
end

mutual
  /-- Map atomic propositions and atomic programs across types. -/
  @[expose] def Formula.map (f : Atom → Atom') (g : Prog → Prog') :
      Formula Atom Prog → Formula Atom' Prog'
    | .bot => .bot
    | .atom p => .atom (f p)
    | .neg φ => .neg (φ.map f g)
    | .and φ ψ => .and (φ.map f g) (ψ.map f g)
    | .box α φ => .box (α.map f g) (φ.map f g)

  /-- Map atomic propositions and atomic programs on programs. -/
  @[expose] def Program.map (f : Atom → Atom') (g : Prog → Prog') :
      Program Atom Prog → Program Atom' Prog'
    | .atom a => .atom (g a)
    | .test τ => .test (τ.map f g)
    | .choice α β => .choice (α.map f g) (β.map f g)
    | .seq α β => .seq (α.map f g) (β.map f g)
    | .star α => .star (α.map f g)
end

/-- Single-atom substitution $\varphi[\theta/p]$ replacing `p` with `θ` and fixing other atoms. -/
@[expose] def Formula.substSingle [DecidableEq Atom] (φ : Formula Atom Prog) (p : Atom)
    (θ : Formula Atom Prog) : Formula Atom Prog :=
  φ.subst (fun q ↦ if q = p then θ else .atom q)

/-- Definitional expansion of `Formula.substSingle`. -/
theorem Formula.substSingle_def [DecidableEq Atom] (φ : Formula Atom Prog) (p : Atom)
    (θ : Formula Atom Prog) :
    φ.substSingle p θ = φ.subst (fun q ↦ if q = p then θ else .atom q) := rfl

/-- Single-atom substitution $\alpha[\theta/p]$ on programs. -/
@[expose] def Program.substSingle [DecidableEq Atom] (α : Program Atom Prog) (p : Atom)
    (θ : Formula Atom Prog) : Program Atom Prog :=
  α.subst (fun q ↦ if q = p then θ else .atom q)

/-- Definitional expansion of `Program.substSingle`. -/
theorem Program.substSingle_def [DecidableEq Atom] (α : Program Atom Prog) (p : Atom)
    (θ : Formula Atom Prog) :
    α.substSingle p θ = α.subst (fun q ↦ if q = p then θ else .atom q) := rfl

@[simp, grind =]
theorem Formula.atomVoc_bot [DecidableEq Atom] :
    (Formula.bot (Atom := Atom) (Prog := Prog)).atomVoc = ∅ := rfl

@[simp, grind =]
theorem Formula.atomVoc_atom [DecidableEq Atom] (p : Atom) :
    (Formula.atom (Prog := Prog) p).atomVoc = {p} := rfl

@[simp, grind =]
theorem Formula.atomVoc_neg [DecidableEq Atom] (φ : Formula Atom Prog) :
    (Formula.neg φ).atomVoc = φ.atomVoc := rfl

@[simp, grind =]
theorem Formula.atomVoc_and [DecidableEq Atom] (φ ψ : Formula Atom Prog) :
    (Formula.and φ ψ).atomVoc = φ.atomVoc ∪ ψ.atomVoc := rfl

@[simp, grind =]
theorem Formula.atomVoc_box [DecidableEq Atom] (α : Program Atom Prog) (φ : Formula Atom Prog) :
    (Formula.box α φ).atomVoc = α.atomVoc ∪ φ.atomVoc := rfl

@[simp, grind =]
theorem Program.atomVoc_atom [DecidableEq Atom] (a : Prog) :
    (Program.atom (Atom := Atom) a).atomVoc = ∅ := rfl

@[simp, grind =]
theorem Program.atomVoc_test [DecidableEq Atom] (τ : Formula Atom Prog) :
    (Program.test τ).atomVoc = τ.atomVoc := rfl

@[simp, grind =]
theorem Program.atomVoc_choice [DecidableEq Atom] (α β : Program Atom Prog) :
    (Program.choice α β).atomVoc = α.atomVoc ∪ β.atomVoc := rfl

@[simp, grind =]
theorem Program.atomVoc_seq [DecidableEq Atom] (α β : Program Atom Prog) :
    (Program.seq α β).atomVoc = α.atomVoc ∪ β.atomVoc := rfl

@[simp, grind =]
theorem Program.atomVoc_star [DecidableEq Atom] (α : Program Atom Prog) :
    (Program.star α).atomVoc = α.atomVoc := rfl

@[simp, grind =]
theorem Formula.progVoc_bot [DecidableEq Prog] :
    (Formula.bot (Atom := Atom) (Prog := Prog)).progVoc = ∅ := rfl

@[simp, grind =]
theorem Formula.progVoc_atom [DecidableEq Prog] (p : Atom) :
    (Formula.atom (Prog := Prog) p).progVoc = ∅ := rfl

@[simp, grind =]
theorem Formula.progVoc_neg [DecidableEq Prog] (φ : Formula Atom Prog) :
    (Formula.neg φ).progVoc = φ.progVoc := rfl

@[simp, grind =]
theorem Formula.progVoc_and [DecidableEq Prog] (φ ψ : Formula Atom Prog) :
    (Formula.and φ ψ).progVoc = φ.progVoc ∪ ψ.progVoc := rfl

@[simp, grind =]
theorem Formula.progVoc_box [DecidableEq Prog] (α : Program Atom Prog) (φ : Formula Atom Prog) :
    (Formula.box α φ).progVoc = α.progVoc ∪ φ.progVoc := rfl

@[simp, grind =]
theorem Program.progVoc_atom [DecidableEq Prog] (a : Prog) :
    (Program.atom (Atom := Atom) a).progVoc = {a} := rfl

@[simp, grind =]
theorem Program.progVoc_test [DecidableEq Prog] (τ : Formula Atom Prog) :
    (Program.test τ).progVoc = τ.progVoc := rfl

@[simp, grind =]
theorem Program.progVoc_choice [DecidableEq Prog] (α β : Program Atom Prog) :
    (Program.choice α β).progVoc = α.progVoc ∪ β.progVoc := rfl

@[simp, grind =]
theorem Program.progVoc_seq [DecidableEq Prog] (α β : Program Atom Prog) :
    (Program.seq α β).progVoc = α.progVoc ∪ β.progVoc := rfl

@[simp, grind =]
theorem Program.progVoc_star [DecidableEq Prog] (α : Program Atom Prog) :
    (Program.star α).progVoc = α.progVoc := rfl

@[simp, grind =]
theorem Formula.atomVoc_top [DecidableEq Atom] :
    (Formula.top (Atom := Atom) (Prog := Prog)).atomVoc = ∅ := rfl

@[simp, grind =]
theorem Formula.progVoc_top [DecidableEq Prog] :
    (Formula.top (Atom := Atom) (Prog := Prog)).progVoc = ∅ := rfl

@[simp, grind =]
theorem Formula.atomVoc_or [DecidableEq Atom] (φ ψ : Formula Atom Prog) :
    (φ.or ψ).atomVoc = φ.atomVoc ∪ ψ.atomVoc := rfl

@[simp, grind =]
theorem Formula.progVoc_or [DecidableEq Prog] (φ ψ : Formula Atom Prog) :
    (φ.or ψ).progVoc = φ.progVoc ∪ ψ.progVoc := rfl

@[simp, grind =]
theorem Formula.atomVoc_imp [DecidableEq Atom] (φ ψ : Formula Atom Prog) :
    (φ.imp ψ).atomVoc = φ.atomVoc ∪ ψ.atomVoc := rfl

@[simp, grind =]
theorem Formula.progVoc_imp [DecidableEq Prog] (φ ψ : Formula Atom Prog) :
    (φ.imp ψ).progVoc = φ.progVoc ∪ ψ.progVoc := rfl

@[simp, grind =]
theorem Formula.atomVoc_boxes [DecidableEq Atom] (αs : List (Program Atom Prog))
    (φ : Formula Atom Prog) :
    (Formula.boxes αs φ).atomVoc = (αs.foldr (fun α acc ↦ α.atomVoc ∪ acc) ∅) ∪ φ.atomVoc := by
  induction αs with
  | nil => simp
  | cons α αs ih => simp [ih, Finset.union_assoc]

@[simp, grind =]
theorem Formula.progVoc_boxes [DecidableEq Prog] (αs : List (Program Atom Prog))
    (φ : Formula Atom Prog) :
    (Formula.boxes αs φ).progVoc = (αs.foldr (fun α acc ↦ α.progVoc ∪ acc) ∅) ∪ φ.progVoc := by
  induction αs with
  | nil => simp
  | cons α αs ih => simp [ih, Finset.union_assoc]

/-- Atomic vocabulary of a finite sequent $\Gamma$. -/
@[expose] def Sequent.atomVoc [DecidableEq Atom] (Γ : Finset (Formula Atom Prog)) : Finset Atom :=
  Γ.biUnion Formula.atomVoc

/-- Program vocabulary of a finite sequent $\Gamma$. -/
@[expose] def Sequent.progVoc [DecidableEq Prog] (Γ : Finset (Formula Atom Prog)) : Finset Prog :=
  Γ.biUnion Formula.progVoc

@[simp, grind =]
theorem Sequent.atomVoc_empty [DecidableEq Atom] :
    Sequent.atomVoc (∅ : Finset (Formula Atom Prog)) = ∅ := rfl

@[simp, grind =]
theorem Sequent.progVoc_empty [DecidableEq Prog] :
    Sequent.progVoc (∅ : Finset (Formula Atom Prog)) = ∅ := rfl

@[simp, grind =]
theorem Sequent.atomVoc_insert [DecidableEq Atom] [DecidableEq Prog]
    (φ : Formula Atom Prog) (Γ : Finset (Formula Atom Prog)) :
    Sequent.atomVoc (insert φ Γ) = φ.atomVoc ∪ Sequent.atomVoc Γ :=
  Finset.biUnion_insert

@[simp, grind =]
theorem Sequent.progVoc_insert [DecidableEq Atom] [DecidableEq Prog]
    (φ : Formula Atom Prog) (Γ : Finset (Formula Atom Prog)) :
    Sequent.progVoc (insert φ Γ) = φ.progVoc ∪ Sequent.progVoc Γ :=
  Finset.biUnion_insert

@[simp, grind =]
theorem Sequent.atomVoc_union [DecidableEq Atom] [DecidableEq Prog]
    (Γ Δ : Finset (Formula Atom Prog)) :
    Sequent.atomVoc (Γ ∪ Δ) = Sequent.atomVoc Γ ∪ Sequent.atomVoc Δ :=
  Finset.union_biUnion

@[simp, grind =]
theorem Sequent.progVoc_union [DecidableEq Atom] [DecidableEq Prog]
    (Γ Δ : Finset (Formula Atom Prog)) :
    Sequent.progVoc (Γ ∪ Δ) = Sequent.progVoc Γ ∪ Sequent.progVoc Δ :=
  Finset.union_biUnion

/-- Mutual structural induction principle for `Formula` and `Program`. -/
theorem mutual_rec {Atom : Type u} {Prog : Type v}
    {motive_1 : Formula Atom Prog → Prop}
    {motive_2 : Program Atom Prog → Prop}
    (hbot : motive_1 .bot)
    (hatom : ∀ p, motive_1 (.atom p))
    (hneg : ∀ φ, motive_1 φ → motive_1 (.neg φ))
    (hand : ∀ φ ψ, motive_1 φ → motive_1 ψ → motive_1 (.and φ ψ))
    (hbox : ∀ α φ, motive_2 α → motive_1 φ → motive_1 (.box α φ))
    (hpatom : ∀ a, motive_2 (.atom a))
    (htest : ∀ τ, motive_1 τ → motive_2 (.test τ))
    (hchoice : ∀ α β, motive_2 α → motive_2 β → motive_2 (.choice α β))
    (hseq : ∀ α β, motive_2 α → motive_2 β → motive_2 (.seq α β))
    (hstar : ∀ α, motive_2 α → motive_2 (.star α)) :
    (∀ φ, motive_1 φ) ∧ (∀ α, motive_2 α) :=
  ⟨Formula.rec hbot hatom hneg hand hbox hpatom htest hchoice hseq hstar,
   Program.rec hbot hatom hneg hand hbox hpatom htest hchoice hseq hstar⟩

/-- Substitution `σ` agrees with atomic identity outside `atomVoc`, leaving formulas unchanged. -/
theorem Formula.subst_eq_self_of_forall_not_mem [DecidableEq Atom]
    (σ : Atom → Formula Atom Prog) :
    (∀ φ : Formula Atom Prog, (∀ p ∈ φ.atomVoc, σ p = .atom p) → φ.subst σ = φ) ∧
    (∀ α : Program Atom Prog, (∀ p ∈ α.atomVoc, σ p = .atom p) → α.subst σ = α) := by
  refine mutual_rec
    (motive_1 := fun φ ↦ (∀ p ∈ φ.atomVoc, σ p = .atom p) → φ.subst σ = φ)
    (motive_2 := fun α ↦ (∀ p ∈ α.atomVoc, σ p = .atom p) → α.subst σ = α)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; rfl
  · intro p hp; exact hp p (Finset.mem_singleton_self p)
  · intro φ ih h; exact congrArg Formula.neg (ih h)
  · intro φ ψ ih₁ ih₂ h
    simp only [atomVoc_and, Finset.mem_union] at h
    exact congrArg₂ Formula.and (ih₁ fun p hp ↦ h p (Or.inl hp)) (ih₂ fun p hp ↦ h p (Or.inr hp))
  · intro α φ ih₁ ih₂ h
    simp only [atomVoc_box, Finset.mem_union] at h
    exact congrArg₂ Formula.box (ih₁ fun p hp ↦ h p (Or.inl hp)) (ih₂ fun p hp ↦ h p (Or.inr hp))
  · intro a _; rfl
  · intro τ ih h; exact congrArg Program.test (ih h)
  · intro α β ih₁ ih₂ h
    simp only [Program.atomVoc_choice, Finset.mem_union] at h
    exact congrArg₂ Program.choice (ih₁ fun p hp ↦ h p (Or.inl hp))
      (ih₂ fun p hp ↦ h p (Or.inr hp))
  · intro α β ih₁ ih₂ h
    simp only [Program.atomVoc_seq, Finset.mem_union] at h
    exact congrArg₂ Program.seq (ih₁ fun p hp ↦ h p (Or.inl hp)) (ih₂ fun p hp ↦ h p (Or.inr hp))
  · intro α ih h; exact congrArg Program.star (ih h)

/-- Substitution leaves a formula unchanged when it acts as the identity on `φ.atomVoc`. -/
theorem Formula.subst_eq_self [DecidableEq Atom] {σ : Atom → Formula Atom Prog}
    {φ : Formula Atom Prog} (h : ∀ p ∈ φ.atomVoc, σ p = .atom p) : φ.subst σ = φ :=
  (Formula.subst_eq_self_of_forall_not_mem σ).1 φ h

/-- Substitution leaves a program unchanged when it acts as the identity on `α.atomVoc`. -/
theorem Program.subst_eq_self [DecidableEq Atom] {σ : Atom → Formula Atom Prog}
    {α : Program Atom Prog} (h : ∀ p ∈ α.atomVoc, σ p = .atom p) : α.subst σ = α :=
  (Formula.subst_eq_self_of_forall_not_mem σ).2 α h

/-- Single-atom substitution `substSingle p θ` fixes any formula not containing `p`. -/
theorem Formula.substSingle_eq_self [DecidableEq Atom] {p : Atom} {θ φ : Formula Atom Prog}
    (hp : p ∉ φ.atomVoc) : φ.substSingle p θ = φ :=
  Formula.subst_eq_self fun _ hq ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hq) hp

/-- Single-atom substitution `substSingle p θ` fixes any program not containing `p`. -/
theorem Program.substSingle_eq_self [DecidableEq Atom] {p : Atom} {θ : Formula Atom Prog}
    {α : Program Atom Prog} (hp : p ∉ α.atomVoc) : α.substSingle p θ = α :=
  Program.subst_eq_self fun _ hq ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hq) hp

/-- Substitution commutes with `Formula.boxes`. -/
@[simp, grind =]
theorem Formula.subst_boxes (σ : Atom → Formula Atom' Prog)
    (αs : List (Program Atom Prog)) (φ : Formula Atom Prog) :
    (Formula.boxes αs φ).subst σ = Formula.boxes (αs.map (Program.subst σ)) (φ.subst σ) := by
  induction αs with
  | nil => rfl
  | cons α αs ih => simp [Formula.subst, ih]

/-- Substitution commutes with `Formula.conjList`. -/
@[simp, grind =]
theorem Formula.subst_conjList (σ : Atom → Formula Atom' Prog) (l : List (Formula Atom Prog)) :
    (Formula.conjList l).subst σ = Formula.conjList (l.map (Formula.subst σ)) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [Formula.subst, ih]

/-- Substitution commutes with `Formula.disjList`. -/
@[simp, grind =]
theorem Formula.subst_disjList (σ : Atom → Formula Atom' Prog) (l : List (Formula Atom Prog)) :
    (Formula.disjList l).subst σ = Formula.disjList (l.map (Formula.subst σ)) := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp [Formula.subst, Formula.or, ih]

/-- Atomic vocabulary of `φ.subst σ` is bounded by `φ.atomVoc.biUnion (fun p ↦ (σ p).atomVoc)`.
-/
theorem Formula.atomVoc_subst_subset [DecidableEq Atom] [DecidableEq Atom']
    (σ : Atom → Formula Atom' Prog) :
    (∀ φ : Formula Atom Prog, (φ.subst σ).atomVoc ⊆ φ.atomVoc.biUnion fun p ↦ (σ p).atomVoc) ∧
    (∀ α : Program Atom Prog, (α.subst σ).atomVoc ⊆ α.atomVoc.biUnion fun p ↦ (σ p).atomVoc) := by
  refine mutual_rec
    (motive_1 := fun φ ↦ (φ.subst σ).atomVoc ⊆ φ.atomVoc.biUnion fun p ↦ (σ p).atomVoc)
    (motive_2 := fun α ↦ (α.subst σ).atomVoc ⊆ α.atomVoc.biUnion fun p ↦ (σ p).atomVoc)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [Formula.subst]
  · intro p; simp [Formula.subst]
  · intro φ ih; simpa [Formula.subst] using ih
  · intro φ ψ ih₁ ih₂
    simp only [Formula.subst, atomVoc_and, Finset.union_biUnion]
    exact Finset.union_subset_union ih₁ ih₂
  · intro α φ ih₁ ih₂
    simp only [Formula.subst, atomVoc_box, Finset.union_biUnion]
    exact Finset.union_subset_union ih₁ ih₂
  · intro _; simp [Program.subst]
  · intro τ ih; simpa [Program.subst] using ih
  · intro α β ih₁ ih₂
    simp only [Program.subst, Program.atomVoc_choice, Finset.union_biUnion]
    exact Finset.union_subset_union ih₁ ih₂
  · intro α β ih₁ ih₂
    simp only [Program.subst, Program.atomVoc_seq, Finset.union_biUnion]
    exact Finset.union_subset_union ih₁ ih₂
  · intro α ih; simpa [Program.subst] using ih

/-- Program vocabulary of `φ.subst σ` equals
`φ.progVoc ∪ φ.atomVoc.biUnion (fun p ↦ (σ p).progVoc)`. -/
theorem Formula.progVoc_subst [DecidableEq Atom] [DecidableEq Prog]
    (σ : Atom → Formula Atom' Prog) :
    (∀ φ : Formula Atom Prog,
      (φ.subst σ).progVoc = φ.progVoc ∪ φ.atomVoc.biUnion fun p ↦ (σ p).progVoc) ∧
    (∀ α : Program Atom Prog,
      (α.subst σ).progVoc = α.progVoc ∪ α.atomVoc.biUnion fun p ↦ (σ p).progVoc) := by
  refine mutual_rec
    (motive_1 := fun φ ↦
      (φ.subst σ).progVoc = φ.progVoc ∪ φ.atomVoc.biUnion fun p ↦ (σ p).progVoc)
    (motive_2 := fun α ↦
      (α.subst σ).progVoc = α.progVoc ∪ α.atomVoc.biUnion fun p ↦ (σ p).progVoc)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [Formula.subst]
  · intro p; simp [Formula.subst]
  · intro φ ih; simpa [Formula.subst] using ih
  · intro φ ψ ih₁ ih₂
    simp only [Formula.subst, progVoc_and, atomVoc_and, Finset.union_biUnion, ih₁, ih₂]
    exact Finset.union_union_union_comm _ _ _ _
  · intro α φ ih₁ ih₂
    simp only [Formula.subst, progVoc_box, atomVoc_box, Finset.union_biUnion, ih₁, ih₂]
    exact Finset.union_union_union_comm _ _ _ _
  · intro a; simp [Program.subst]
  · intro τ ih; simpa [Program.subst] using ih
  · intro α β ih₁ ih₂
    simp only [Program.subst, Program.progVoc_choice, Program.atomVoc_choice,
      Finset.union_biUnion, ih₁, ih₂]
    exact Finset.union_union_union_comm _ _ _ _
  · intro α β ih₁ ih₂
    simp only [Program.subst, Program.progVoc_seq, Program.atomVoc_seq,
      Finset.union_biUnion, ih₁, ih₂]
    exact Finset.union_union_union_comm _ _ _ _
  · intro α ih; simpa [Program.subst] using ih

/-- Substitution by program-free formulas preserves `progVoc`. -/
theorem Formula.progVoc_subst_eq_of_progVoc_empty [DecidableEq Prog]
    {σ : Atom → Formula Atom' Prog} (hσ : ∀ p, (σ p).progVoc = ∅) :
    (∀ φ : Formula Atom Prog, (φ.subst σ).progVoc = φ.progVoc) ∧
    (∀ α : Program Atom Prog, (α.subst σ).progVoc = α.progVoc) := by
  classical
  refine ⟨fun φ ↦ ?_, fun α ↦ ?_⟩
  · rw [(Formula.progVoc_subst σ).1 φ]
    simp [hσ]
  · rw [(Formula.progVoc_subst σ).2 α]
    simp [hσ]

/-- Mapping along `Sum.inl : Atom → Atom ⊕ Extra` and retracting via `Sum.elim id f` is the
identity on formulas. -/
theorem Formula.subst_map_inl {Extra : Type w} (f : Extra → Formula Atom Prog) :
    (∀ φ : Formula Atom Prog, (φ.map Sum.inl id).subst (Sum.elim Formula.atom f) = φ) ∧
    (∀ α : Program Atom Prog, (α.map Sum.inl id).subst (Sum.elim Formula.atom f) = α) := by
  refine mutual_rec
    (motive_1 := fun φ ↦ (φ.map Sum.inl id).subst (Sum.elim Formula.atom f) = φ)
    (motive_2 := fun α ↦ (α.map Sum.inl id).subst (Sum.elim Formula.atom f) = α)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rfl
  · intro _; rfl
  · intro φ ih; exact congrArg Formula.neg ih
  · intro φ ψ ih₁ ih₂; exact congrArg₂ Formula.and ih₁ ih₂
  · intro α φ ih₁ ih₂; exact congrArg₂ Formula.box ih₁ ih₂
  · intro _; rfl
  · intro τ ih; exact congrArg Program.test ih
  · intro α β ih₁ ih₂; exact congrArg₂ Program.choice ih₁ ih₂
  · intro α β ih₁ ih₂; exact congrArg₂ Program.seq ih₁ ih₂
  · intro α ih; exact congrArg Program.star ih

end VocabAndSubst

/-! ### Single Negation, Basic Sequents, and Fischer–Ladner Closure -/

section FischerLadner

variable {Atom : Type u} {Prog : Type v}

/-- Single negation $\sim \varphi$: strips one leading negation if present, else prepends $\neg$. -/
@[expose] def Formula.singleNeg : Formula Atom Prog → Formula Atom Prog
  | .neg φ => φ
  | φ => .neg φ

@[simp, grind =]
theorem Formula.singleNeg_neg (φ : Formula Atom Prog) : (Formula.neg φ).singleNeg = φ := rfl

/-- When `φ` is not a negation, `φ.singleNeg = .neg φ`. -/
theorem Formula.singleNeg_of_not_neg {φ : Formula Atom Prog} (h : ∀ ψ, φ ≠ .neg ψ) :
    φ.singleNeg = .neg φ := by
  cases φ with
  | neg ψ => exact absurd rfl (h ψ)
  | bot | atom _ | and _ _ | box _ _ => rfl

/-- `singleNeg (singleNeg φ) = φ` for all formulas except double negations. -/
theorem Formula.singleNeg_singleNeg_of_not_neg_neg {φ : Formula Atom Prog}
    (h : ∀ ψ, φ ≠ .neg (.neg ψ)) : φ.singleNeg.singleNeg = φ := by
  cases φ with
  | neg ψ =>
    cases ψ with
    | neg χ => exact absurd rfl (h χ)
    | bot | atom _ | and _ _ | box _ _ => rfl
  | bot | atom _ | and _ _ | box _ _ => rfl

/-- Basic formula predicate: $\bot$, $\neg\bot$, $p$, $\neg p$, $[a]\varphi$, or $\neg[a]\varphi$
with $a \in \mathrm{Prog}$ atomic. -/
@[expose] def Formula.IsBasic : Formula Atom Prog → Prop
  | .bot => True
  | .neg .bot => True
  | .atom _ => True
  | .neg (.atom _) => True
  | .box (.atom _) _ => True
  | .neg (.box (.atom _) _) => True
  | _ => False

/-- Decidability of `Formula.IsBasic`. -/
instance Formula.instDecidablePredIsBasic :
    DecidablePred (Formula.IsBasic (Atom := Atom) (Prog := Prog))
  | .bot => isTrue trivial
  | .neg .bot => isTrue trivial
  | .atom _ => isTrue trivial
  | .neg (.atom _) => isTrue trivial
  | .box (.atom _) _ => isTrue trivial
  | .neg (.box (.atom _) _) => isTrue trivial
  | .neg (.neg _) => isFalse id
  | .neg (.and _ _) => isFalse id
  | .neg (.box (.test _) _) => isFalse id
  | .neg (.box (.choice _ _) _) => isFalse id
  | .neg (.box (.seq _ _) _) => isFalse id
  | .neg (.box (.star _) _) => isFalse id
  | .and _ _ => isFalse id
  | .box (.test _) _ => isFalse id
  | .box (.choice _ _) _ => isFalse id
  | .box (.seq _ _) _ => isFalse id
  | .box (.star _) _ => isFalse id

@[simp]
theorem Formula.isBasic_bot : (Formula.bot (Atom := Atom) (Prog := Prog)).IsBasic := trivial

@[simp]
theorem Formula.isBasic_neg_bot :
    (Formula.neg (Formula.bot (Atom := Atom) (Prog := Prog))).IsBasic := trivial

@[simp]
theorem Formula.isBasic_atom (p : Atom) : (Formula.atom (Prog := Prog) p).IsBasic := trivial

@[simp]
theorem Formula.isBasic_neg_atom (p : Atom) :
    (Formula.neg (Formula.atom (Prog := Prog) p)).IsBasic := trivial

@[simp]
theorem Formula.isBasic_box_atom (a : Prog) (φ : Formula Atom Prog) :
    (Formula.box (.atom a) φ).IsBasic := trivial

@[simp]
theorem Formula.isBasic_neg_box_atom (a : Prog) (φ : Formula Atom Prog) :
    (Formula.neg (.box (.atom a) φ)).IsBasic := trivial

/-- A finite sequent is basic if all its elements are basic formulas. -/
@[expose] def Sequent.IsBasic (Γ : Finset (Formula Atom Prog)) : Prop :=
  ∀ φ ∈ Γ, φ.IsBasic

/-- Definitional expansion of `Sequent.IsBasic`. -/
lemma Sequent.isBasic_def (Γ : Finset (Formula Atom Prog)) :
    Sequent.IsBasic Γ = ∀ φ ∈ Γ, φ.IsBasic := rfl

instance Sequent.instDecidablePredIsBasic :
    DecidablePred (Sequent.IsBasic (Atom := Atom) (Prog := Prog)) :=
  fun Γ ↦ inferInstanceAs (Decidable (∀ φ ∈ Γ, φ.IsBasic))

/-- Fischer–Ladner closure predicate on sets of PDL formulas. -/
structure IsFischerLadnerClosed [DecidableEq Atom] [DecidableEq Prog]
    (X : Set (Formula Atom Prog)) : Prop where
  /-- Closure under single negations. -/
  singleNeg_mem : ∀ φ ∈ X, φ.singleNeg ∈ X
  /-- Closure under negation subformulas. -/
  of_neg_mem : ∀ φ, .neg φ ∈ X → φ ∈ X
  /-- Closure under conjunction subformulas. -/
  of_and_mem : ∀ φ ψ, .and φ ψ ∈ X → φ ∈ X ∧ ψ ∈ X
  /-- Closure under box target formula and shallow test formulas. -/
  of_box_mem : ∀ α φ, .box α φ ∈ X → φ ∈ X ∧ ∀ τ ∈ α.tests, τ ∈ X
  /-- Closure under choice boxes. -/
  of_box_choice : ∀ α β φ, .box (.choice α β) φ ∈ X → .box α φ ∈ X ∧ .box β φ ∈ X
  /-- Closure under sequential boxes. -/
  of_box_seq : ∀ α β φ, .box (.seq α β) φ ∈ X → .box α (.box β φ) ∈ X
  /-- Closure under iteration boxes. -/
  of_box_star : ∀ α φ, .box (.star α) φ ∈ X → .box α (.box (.star α) φ) ∈ X

section ComputeFL

variable [DecidableEq Atom] [DecidableEq Prog]

/-- Auxiliary shallow box-unfolding closure for `[\alpha]\varphi`. -/
@[expose] def boxStepFL : Program Atom Prog → Formula Atom Prog → Finset (Formula Atom Prog)
  | .atom _, _ => ∅
  | .test _, _ => ∅
  | .choice α β, φ =>
      insert (.box α φ) (insert (.box β φ) (boxStepFL α φ ∪ boxStepFL β φ))
  | .seq α β, φ =>
      insert (.box α (.box β φ)) (insert (.box β φ) (boxStepFL α (.box β φ) ∪ boxStepFL β φ))
  | .star α, φ =>
      insert (.box α (.box (.star α) φ)) (boxStepFL α (.box (.star α) φ))

mutual
  /-- Positive Fischer–Ladner subformula closure of a formula $\varphi$. -/
  @[expose] def rawFL : Formula Atom Prog → Finset (Formula Atom Prog)
    | .bot => {.bot}
    | .atom p => {.atom p}
    | .neg φ => insert (.neg φ) (rawFL φ)
    | .and φ ψ => insert (.and φ ψ) (rawFL φ ∪ rawFL ψ)
    | .box α φ => insert (.box α φ) (rawFL φ ∪ rawProgFL α ∪ boxStepFL α φ)

  /-- Positive Fischer–Ladner test-subformula closure of a program $\alpha$. -/
  @[expose] def rawProgFL : Program Atom Prog → Finset (Formula Atom Prog)
    | .atom _ => ∅
    | .test τ => rawFL τ
    | .choice α β => rawProgFL α ∪ rawProgFL β
    | .seq α β => rawProgFL α ∪ rawProgFL β
    | .star α => rawProgFL α
end

/-- Computable finite Fischer–Ladner closure $\mathrm{FL}(\Gamma)$ of a finite sequent $\Gamma$.
-/
@[expose] def fischerLadner (Γ : Finset (Formula Atom Prog)) : Finset (Formula Atom Prog) :=
  let base := Γ.biUnion rawFL
  base ∪ base.image Formula.singleNeg

/-- Definitional expansion of `fischerLadner`. -/
lemma fischerLadner_def (Γ : Finset (Formula Atom Prog)) :
    fischerLadner Γ = (Γ.biUnion rawFL) ∪ (Γ.biUnion rawFL).image Formula.singleNeg := rfl

private theorem self_mem_rawFL (φ : Formula Atom Prog) : φ ∈ rawFL φ := by
  cases φ <;> simp [rawFL]

/-- Every formula in $\Gamma$ belongs to $\mathrm{FL}(\Gamma)$. -/
theorem subset_fischerLadner (Γ : Finset (Formula Atom Prog)) :
    (Γ : Set (Formula Atom Prog)) ⊆ fischerLadner Γ := by
  intro φ hφ
  rw [Finset.mem_coe, fischerLadner_def, Finset.mem_union]
  exact Or.inl (Finset.mem_biUnion.mpr ⟨φ, hφ, self_mem_rawFL φ⟩)

private theorem rawFL_box_choice_left (α β : Program Atom Prog) (φ : Formula Atom Prog) :
    rawFL (.box α φ) ⊆ rawFL (.box (.choice α β) φ) := by
  intro x hx
  simp only [rawFL, rawProgFL, boxStepFL, Finset.mem_insert, Finset.mem_union] at hx ⊢
  tauto

private theorem rawFL_box_choice_right (α β : Program Atom Prog) (φ : Formula Atom Prog) :
    rawFL (.box β φ) ⊆ rawFL (.box (.choice α β) φ) := by
  intro x hx
  simp only [rawFL, rawProgFL, boxStepFL, Finset.mem_insert, Finset.mem_union] at hx ⊢
  tauto

private theorem rawFL_box_seq_left (α β : Program Atom Prog) (φ : Formula Atom Prog) :
    rawFL (.box α (.box β φ)) ⊆ rawFL (.box (.seq α β) φ) := by
  intro x hx
  simp only [rawFL, rawProgFL, boxStepFL, Finset.mem_insert, Finset.mem_union] at hx ⊢
  tauto

private theorem rawFL_box_seq_right (α β : Program Atom Prog) (φ : Formula Atom Prog) :
    rawFL (.box β φ) ⊆ rawFL (.box (.seq α β) φ) := by
  intro x hx
  simp only [rawFL, rawProgFL, boxStepFL, Finset.mem_insert, Finset.mem_union] at hx ⊢
  tauto

private theorem rawFL_box_star_step (α : Program Atom Prog) (φ : Formula Atom Prog) :
    rawFL (.box α (.box (.star α) φ)) ⊆ rawFL (.box (.star α) φ) := by
  intro x hx
  simp only [rawFL, rawProgFL, boxStepFL, Finset.mem_insert, Finset.mem_union] at hx ⊢
  tauto

private theorem boxStepFL_subset_rawFL (α : Program Atom Prog) :
    ∀ (φ χ : Formula Atom Prog), χ ∈ boxStepFL α φ → rawFL χ ⊆ rawFL (.box α φ) := by
  induction α using Program.shallowRec with
  | atom a => intro φ χ hχ; simp [boxStepFL] at hχ
  | test τ => intro φ χ hχ; simp [boxStepFL] at hχ
  | choice α β iha ihb =>
    intro φ χ hχ
    simp only [boxStepFL, Finset.mem_insert, Finset.mem_union] at hχ
    rcases hχ with rfl | rfl | hχ | hχ
    · exact rawFL_box_choice_left α β φ
    · exact rawFL_box_choice_right α β φ
    · exact (iha φ χ hχ).trans (rawFL_box_choice_left α β φ)
    · exact (ihb φ χ hχ).trans (rawFL_box_choice_right α β φ)
  | seq α β iha ihb =>
    intro φ χ hχ
    simp only [boxStepFL, Finset.mem_insert, Finset.mem_union] at hχ
    rcases hχ with rfl | rfl | hχ | hχ
    · exact rawFL_box_seq_left α β φ
    · exact rawFL_box_seq_right α β φ
    · exact (iha (.box β φ) χ hχ).trans (rawFL_box_seq_left α β φ)
    · exact (ihb φ χ hχ).trans (rawFL_box_seq_right α β φ)
  | star α iha =>
    intro φ χ hχ
    simp only [boxStepFL, Finset.mem_insert] at hχ
    rcases hχ with rfl | hχ
    · exact rawFL_box_star_step α φ
    · exact (iha (.box (.star α) φ) χ hχ).trans (rawFL_box_star_step α φ)

private theorem rawFL_subset_of_mem_rawFL :
    (∀ φ χ : Formula Atom Prog, χ ∈ rawFL φ → rawFL χ ⊆ rawFL φ) ∧
    (∀ α : Program Atom Prog,
      ∀ χ : Formula Atom Prog, χ ∈ rawProgFL α → rawFL χ ⊆ rawProgFL α) := by
  refine mutual_rec
    (motive_1 := fun φ ↦ ∀ χ ∈ rawFL φ, rawFL χ ⊆ rawFL φ)
    (motive_2 := fun α ↦ ∀ χ ∈ rawProgFL α, rawFL χ ⊆ rawProgFL α)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro χ hχ
    simp only [rawFL, Finset.mem_singleton] at hχ
    subst hχ; exact Finset.Subset.refl _
  · intro p χ hχ
    simp only [rawFL, Finset.mem_singleton] at hχ
    subst hχ; exact Finset.Subset.refl _
  · intro φ ih χ hχ
    simp only [rawFL, Finset.mem_insert] at hχ
    rcases hχ with rfl | hχ
    · exact Finset.Subset.refl _
    · exact (ih χ hχ).trans (Finset.subset_insert _ _)
  · intro φ ψ ih₁ ih₂ χ hχ
    simp only [rawFL, Finset.mem_insert, Finset.mem_union] at hχ
    rcases hχ with rfl | hχ | hχ
    · exact Finset.Subset.refl _
    · exact (ih₁ χ hχ).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ χ hχ).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  · intro α φ ih₁ ih₂ χ hχ
    simp only [rawFL, Finset.mem_insert, Finset.mem_union] at hχ
    rcases hχ with rfl | (hχ | hχ) | hχ
    · exact Finset.Subset.refl _
    · exact (ih₂ χ hχ).trans
        (Finset.subset_union_left.trans
          (Finset.subset_union_left.trans (Finset.subset_insert _ _)))
    · exact (ih₁ χ hχ).trans
        (Finset.subset_union_right.trans
          (Finset.subset_union_left.trans (Finset.subset_insert _ _)))
    · exact boxStepFL_subset_rawFL α φ χ hχ
  · intro a χ hχ; simp [rawProgFL] at hχ
  · intro τ ih χ hχ; exact ih χ hχ
  · intro α β ih₁ ih₂ χ hχ
    simp only [rawProgFL, Finset.mem_union] at hχ
    rcases hχ with hχ | hχ
    · exact (ih₁ χ hχ).trans Finset.subset_union_left
    · exact (ih₂ χ hχ).trans Finset.subset_union_right
  · intro α β ih₁ ih₂ χ hχ
    simp only [rawProgFL, Finset.mem_union] at hχ
    rcases hχ with hχ | hχ
    · exact (ih₁ χ hχ).trans Finset.subset_union_left
    · exact (ih₂ χ hχ).trans Finset.subset_union_right
  · intro α ih χ hχ; exact ih χ hχ

private theorem mem_rawFL_of_mem_rawFL {φ χ : Formula Atom Prog} (h : χ ∈ rawFL φ) :
    rawFL χ ⊆ rawFL φ :=
  rawFL_subset_of_mem_rawFL.1 φ χ h

private theorem tests_subset_rawProgFL (α : Program Atom Prog) :
    ∀ τ ∈ α.tests, rawFL τ ⊆ rawProgFL α := by
  induction α using Program.shallowRec with
  | atom a => intro τ hτ; simp at hτ
  | test τ' =>
    intro τ hτ
    simp only [Program.tests_test, Finset.mem_singleton] at hτ
    subst hτ; exact Finset.Subset.refl _
  | choice α β ih₁ ih₂ =>
    intro τ hτ
    simp only [Program.tests_choice, Finset.mem_union] at hτ
    rcases hτ with hτ | hτ
    · exact (ih₁ τ hτ).trans Finset.subset_union_left
    · exact (ih₂ τ hτ).trans Finset.subset_union_right
  | seq α β ih₁ ih₂ =>
    intro τ hτ
    simp only [Program.tests_seq, Finset.mem_union] at hτ
    rcases hτ with hτ | hτ
    · exact (ih₁ τ hτ).trans Finset.subset_union_left
    · exact (ih₂ τ hτ).trans Finset.subset_union_right
  | star α ih =>
    intro τ hτ
    exact ih τ hτ

private theorem rawFL_closed_aux (base : Finset (Formula Atom Prog))
    (hbase : ∀ φ ∈ base, rawFL φ ⊆ base) :
    IsFischerLadnerClosed ((base ∪ base.image Formula.singleNeg : Finset _) :
      Set (Formula Atom Prog)) := by
  have hbase_mem : ∀ (φ ψ : Formula Atom Prog), φ ∈ base → ψ ∈ rawFL φ → ψ ∈ base :=
    fun φ _ hφ hψ ↦ hbase φ hφ hψ
  have hpos_of_mem : ∀ (φ : Formula Atom Prog), φ ∈ base ∪ base.image Formula.singleNeg →
      (∃ ψ, φ = .neg ψ ∧ ψ ∈ base) ∨ φ ∈ base := by
    intro φ hφ
    rw [Finset.mem_union, Finset.mem_image] at hφ
    rcases hφ with hφ | ⟨χ, hχ, rfl⟩
    · exact Or.inr hφ
    · cases χ with
      | neg ψ =>
        exact Or.inr (hbase_mem (.neg ψ) ψ hχ (Finset.mem_insert_of_mem (self_mem_rawFL ψ)))
      | bot | atom _ | and _ _ | box _ _ => exact Or.inl ⟨_, rfl, hχ⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ hφ
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_image] at hφ ⊢
    rcases hφ with hφ | ⟨χ, hχ, rfl⟩
    · exact Or.inr ⟨φ, hφ, rfl⟩
    · cases χ with
      | neg ψ =>
        have hψ : ψ ∈ base :=
          hbase_mem (.neg ψ) ψ hχ (Finset.mem_insert_of_mem (self_mem_rawFL ψ))
        exact Or.inr ⟨ψ, hψ, rfl⟩
      | bot | atom _ | and _ _ | box _ _ => exact Or.inl hχ
  · intro φ hφ
    rw [Finset.mem_coe] at hφ ⊢
    rcases hpos_of_mem (.neg φ) hφ with ⟨ψ, hEq, hψ⟩ | hneg
    · cases hEq; exact Finset.mem_union_left _ hψ
    · exact Finset.mem_union_left _
        (hbase_mem (.neg φ) φ hneg (Finset.mem_insert_of_mem (self_mem_rawFL φ)))
  · intro φ ψ hand
    rw [Finset.mem_coe] at hand ⊢
    rcases hpos_of_mem (.and φ ψ) hand with ⟨_, hEq, _⟩ | hand'
    · cases hEq
    · exact ⟨Finset.mem_union_left _ (hbase_mem (.and φ ψ) φ hand'
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (self_mem_rawFL φ)))),
        Finset.mem_union_left _ (hbase_mem (.and φ ψ) ψ hand'
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (self_mem_rawFL ψ))))⟩
  · intro α φ hbox
    rw [Finset.mem_coe] at hbox ⊢
    rcases hpos_of_mem (.box α φ) hbox with ⟨_, hEq, _⟩ | hbox'
    · cases hEq
    · refine ⟨Finset.mem_union_left _ (hbase_mem (.box α φ) φ hbox'
          (Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Finset.mem_union_left _ (self_mem_rawFL φ))))),
        fun τ hτ ↦ ?_⟩
      have hsub := tests_subset_rawProgFL α τ hτ (self_mem_rawFL τ)
      exact Finset.mem_union_left _ (hbase_mem (.box α φ) τ hbox'
        (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hsub))))
  · intro α β φ hbox
    rw [Finset.mem_coe] at hbox ⊢
    rcases hpos_of_mem (.box (.choice α β) φ) hbox with ⟨_, hEq, _⟩ | hbox'
    · cases hEq
    · exact ⟨Finset.mem_union_left _ (hbase_mem (.box (.choice α β) φ) (.box α φ) hbox'
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))),
        Finset.mem_union_left _ (hbase_mem (.box (.choice α β) φ) (.box β φ) hbox'
          (Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))⟩
  · intro α β φ hbox
    rw [Finset.mem_coe] at hbox ⊢
    rcases hpos_of_mem (.box (.seq α β) φ) hbox with ⟨_, hEq, _⟩ | hbox'
    · cases hEq
    · exact Finset.mem_union_left _ (hbase_mem (.box (.seq α β) φ) (.box α (.box β φ)) hbox'
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self _ _))))
  · intro α φ hbox
    rw [Finset.mem_coe] at hbox ⊢
    rcases hpos_of_mem (.box (.star α) φ) hbox with ⟨_, hEq, _⟩ | hbox'
    · cases hEq
    · exact Finset.mem_union_left _ (hbase_mem (.box (.star α) φ) (.box α (.box (.star α) φ)) hbox'
        (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self _ _))))

/-- $\mathrm{FL}(\Gamma)$ is Fischer–Ladner closed. -/
theorem isFischerLadnerClosed_fischerLadner (Γ : Finset (Formula Atom Prog)) :
    IsFischerLadnerClosed (fischerLadner Γ : Set (Formula Atom Prog)) := by
  refine rawFL_closed_aux (Γ.biUnion rawFL) fun φ hφ ↦ ?_
  rcases Finset.mem_biUnion.mp hφ with ⟨ψ, hψ, hmem⟩
  exact (mem_rawFL_of_mem_rawFL hmem).trans (Finset.subset_biUnion_of_mem rawFL hψ)

private theorem rawFL_subset_of_closed {X : Set (Formula Atom Prog)}
    (hX : IsFischerLadnerClosed X) :
    (∀ φ : Formula Atom Prog, φ ∈ X → (rawFL φ : Set (Formula Atom Prog)) ⊆ X) ∧
    (∀ α : Program Atom Prog, (∀ φ, .box α φ ∈ X →
      (rawProgFL α : Set (Formula Atom Prog)) ⊆ X ∧
      (boxStepFL α φ : Set (Formula Atom Prog)) ⊆ X)) := by
  refine mutual_rec
    (motive_1 := fun φ ↦ φ ∈ X → (rawFL φ : Set (Formula Atom Prog)) ⊆ X)
    (motive_2 := fun α ↦ ∀ φ, .box α φ ∈ X →
      (rawProgFL α : Set (Formula Atom Prog)) ⊆ X ∧
      (boxStepFL α φ : Set (Formula Atom Prog)) ⊆ X)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro hbot χ hχ
    simp only [Finset.mem_coe, rawFL, Finset.mem_singleton] at hχ
    exact hχ ▸ hbot
  · intro p hp χ hχ
    simp only [Finset.mem_coe, rawFL, Finset.mem_singleton] at hχ
    exact hχ ▸ hp
  · intro φ ih hneg χ hχ
    simp only [Finset.mem_coe, rawFL, Finset.mem_insert] at hχ
    rcases hχ with rfl | hχ
    · exact hneg
    · exact ih (hX.of_neg_mem φ hneg) hχ
  · intro φ ψ ih₁ ih₂ hand χ hχ
    simp only [Finset.mem_coe, rawFL, Finset.mem_insert, Finset.mem_union] at hχ
    rcases hχ with rfl | hχ | hχ
    · exact hand
    · exact ih₁ (hX.of_and_mem φ ψ hand).1 hχ
    · exact ih₂ (hX.of_and_mem φ ψ hand).2 hχ
  · intro α φ ih₁ ih₂ hbox χ hχ
    simp only [Finset.mem_coe, rawFL, Finset.mem_insert, Finset.mem_union] at hχ
    rcases hχ with rfl | (hχ | hχ) | hχ
    · exact hbox
    · exact ih₂ (hX.of_box_mem α φ hbox).1 hχ
    · exact (ih₁ φ hbox).1 hχ
    · exact (ih₁ φ hbox).2 hχ
  · intro a φ _
    refine ⟨?_, ?_⟩ <;> intro χ hχ <;> simp [rawProgFL, boxStepFL] at hχ
  · intro τ ih φ hbox
    refine ⟨?_, ?_⟩
    · exact ih ((hX.of_box_mem (.test τ) φ hbox).2 τ (Finset.mem_singleton_self τ))
    · intro χ hχ; simp [boxStepFL] at hχ
  · intro α β ih₁ ih₂ φ hbox
    have ⟨hα, hβ⟩ := hX.of_box_choice α β φ hbox
    refine ⟨?_, ?_⟩
    · intro χ hχ
      simp only [Finset.mem_coe, rawProgFL, Finset.mem_union] at hχ
      rcases hχ with hχ | hχ
      · exact (ih₁ φ hα).1 hχ
      · exact (ih₂ φ hβ).1 hχ
    · intro χ hχ
      simp only [Finset.mem_coe, boxStepFL, Finset.mem_insert, Finset.mem_union] at hχ
      rcases hχ with rfl | rfl | hχ | hχ
      · exact hα
      · exact hβ
      · exact (ih₁ φ hα).2 hχ
      · exact (ih₂ φ hβ).2 hχ
  · intro α β ih₁ ih₂ φ hbox
    have hαβ := hX.of_box_seq α β φ hbox
    have hβ := (hX.of_box_mem α (.box β φ) hαβ).1
    refine ⟨?_, ?_⟩
    · intro χ hχ
      simp only [Finset.mem_coe, rawProgFL, Finset.mem_union] at hχ
      rcases hχ with hχ | hχ
      · exact (ih₁ (.box β φ) hαβ).1 hχ
      · exact (ih₂ φ hβ).1 hχ
    · intro χ hχ
      simp only [Finset.mem_coe, boxStepFL, Finset.mem_insert, Finset.mem_union] at hχ
      rcases hχ with rfl | rfl | hχ | hχ
      · exact hαβ
      · exact hβ
      · exact (ih₁ (.box β φ) hαβ).2 hχ
      · exact (ih₂ φ hβ).2 hχ
  · intro α ih φ hbox
    have hαs := hX.of_box_star α φ hbox
    refine ⟨?_, ?_⟩
    · exact (ih (.box (.star α) φ) hαs).1
    · intro χ hχ
      simp only [Finset.mem_coe, boxStepFL, Finset.mem_insert] at hχ
      rcases hχ with rfl | hχ
      · exact hαs
      · exact (ih (.box (.star α) φ) hαs).2 hχ

/-- $\mathrm{FL}(\Gamma)$ is the least Fischer–Ladner closed set containing $\Gamma$. -/
theorem fischerLadner_minimal {Γ : Finset (Formula Atom Prog)} {X : Set (Formula Atom Prog)}
    (hΓ : (Γ : Set (Formula Atom Prog)) ⊆ X) (hX : IsFischerLadnerClosed X) :
    (fischerLadner Γ : Set (Formula Atom Prog)) ⊆ X := by
  intro χ hχ
  rw [Finset.mem_coe, fischerLadner_def, Finset.mem_union, Finset.mem_image] at hχ
  rcases hχ with hχ | ⟨ψ, hψ, rfl⟩
  · rcases Finset.mem_biUnion.mp hχ with ⟨φ, hφ, hmem⟩
    exact (rawFL_subset_of_closed hX).1 φ (hΓ hφ) hmem
  · rcases Finset.mem_biUnion.mp hψ with ⟨φ, hφ, hmem⟩
    exact hX.singleNeg_mem ψ ((rawFL_subset_of_closed hX).1 φ (hΓ hφ) hmem)

/-- Monotonicity of $\mathrm{FL}$ with respect to sequent inclusion. -/
theorem fischerLadner_mono {Γ Δ : Finset (Formula Atom Prog)} (h : Γ ⊆ Δ) :
    fischerLadner Γ ⊆ fischerLadner Δ :=
  Finset.coe_subset.mp (fischerLadner_minimal
    ((Finset.coe_subset.mpr h).trans (subset_fischerLadner Δ))
    (isFischerLadnerClosed_fischerLadner Δ))

/-- Idempotence of $\mathrm{FL}$: $\mathrm{FL}(\mathrm{FL}(\Gamma)) = \mathrm{FL}(\Gamma)$. -/
theorem fischerLadner_idem (Γ : Finset (Formula Atom Prog)) :
    fischerLadner (fischerLadner Γ) = fischerLadner Γ :=
  Finset.Subset.antisymm
    (Finset.coe_subset.mp (fischerLadner_minimal Finset.Subset.rfl
      (isFischerLadnerClosed_fischerLadner Γ)))
    (Finset.coe_subset.mp (subset_fischerLadner (fischerLadner Γ)))

end ComputeFL

end FischerLadner

end PaperLib.PDL
