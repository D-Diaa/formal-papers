/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.NonClassical.Paraconsistent

/-!
# Da Costa's Hierarchy of Paraconsistent Calculi $C_n$

Syntax, iterated consistency ("ball") macros $A^\circ$, $A^k$, and $A^{(n)}$, Hilbert-style
deductive systems, Tarskian consequence operators, multi-valued truth-matrix semantics, strict
trivialization separation across consecutive levels $C_n$ and $C_{n+1}$, and LFI structure for
Newton da Costa's hierarchy of paraconsistent propositional calculi $\{C_n\}_{n \in \mathbb{N}}$
(with $C_0$ coinciding with Classical Propositional Logic), formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Logic.PCFormula`: propositional formulas over `Atom` with primitive connectives
  `and`, `or`, `imp`, and `neg`.
- `PaperLib.Logic.PCFormula.daCostaBall`, `PaperLib.Logic.PCFormula.daCostaIterBall`,
  `PaperLib.Logic.PCFormula.daCostaWellBehaved`: da Costa's consistency macro
  $A^\circ = \lnot(A \land \lnot A)$, its iterates $A^k$, and cumulative well-behavedness
  $A^{(n)} = A^1 \land \dots \land A^n$ for $n \ge 1$ (with $A^{(0)} = A \to A$ for $C_0$).
- `PaperLib.Logic.DaCostaDerivable`, `PaperLib.Logic.daCostaConsequence`: Hilbert calculus and
  Tarskian consequence operator $\mathcal{D}_{C_n}$ for level $n \in \mathbb{N}$.
- `PaperLib.Logic.daCostaCriticalSet`: canonical $C_n$-trivializing contradiction set
  $\Gamma_0(A) = \{A, \lnot A\}$ and $\Gamma_{n+1}(A) = \{A, \lnot A, A^{(n+1)}\}$.

## Main results

- `PaperLib.Logic.daCosta_gentle_explosion`,
  `PaperLib.Logic.isExplosive_daCostaConsequence_zero`: in $C_n$, deriving $A$, $\lnot A$, and
  $A^{(n)}$ derives every formula $B$; in particular, $C_0$ is explosive.
- `PaperLib.Logic.trivializes_daCostaCriticalSet`,
  `PaperLib.Logic.not_trivializes_daCostaCriticalSet_succ`,
  `PaperLib.Logic.trivializes_daCostaCriticalSet_union_next`: for every $n \in \mathbb{N}$,
  $\Gamma_n(p)$ trivializes $C_n$, does not trivialize $C_{n+1}$, and adjoining $p^{n+1}$
  trivializes $C_{n+1}$.
- `PaperLib.Logic.isParaconsistent_daCostaConsequence_succ`,
  `PaperLib.Logic.isLFI_daCostaConsequence_succ`: for every $n \in \mathbb{N}$ over a nonempty
  atom type, $C_{n+1}$ is paraconsistent and is an LFI with respect to $A \mapsto A^{(n+1)}$.

## References

- N. C. A. da Costa, *Calculs propositionnels pour les systèmes formels inconsistants*, C. R.
  Acad. Sci. Paris **257** (1963), 3790–3792.
- N. C. A. da Costa, *On the theory of inconsistent formal systems*, Notre Dame Journal of Formal
  Logic **15** (1974), no. 4, 497–510, doi:10.1305/ndjfl/1093891487.
- W. A. Carnielli and J. Marcos, *A taxonomy of C-systems*, in *Paraconsistency: The Logical Way
  to the Inconsistent*, Lecture Notes in Pure and Applied Mathematics **228**, Marcel Dekker /
  CRC Press (2002), 1–94, ISBN 978-0-8247-0805-4.

## Tags

da Costa hierarchy, paraconsistent logic, C-systems, non-triviality, matrix semantics
-/

public section

universe u

namespace PaperLib.Logic

/-- Propositional formulas over `Atom` with primitive conjunction, disjunction, implication, and
negation. -/
inductive PCFormula (Atom : Type u) : Type u where
  /-- Propositional variable. -/
  | atom (p : Atom)
  /-- Conjunction `A ∧ B`. -/
  | and (A B : PCFormula Atom)
  /-- Disjunction `A ∨ B`. -/
  | or (A B : PCFormula Atom)
  /-- Implication `A → B`. -/
  | imp (A B : PCFormula Atom)
  /-- Primitive negation `¬A`. -/
  | neg (A : PCFormula Atom)
  deriving DecidableEq

/-- Da Costa's single-step consistency ("ball") formula $A^\circ := \lnot(A \land \lnot A)$. -/
@[expose] def PCFormula.daCostaBall {Atom : Type u} (A : PCFormula Atom) : PCFormula Atom :=
  .neg (.and A (.neg A))

/-- Iterated da Costa ball $A^k$: $A^0 = A$ and $A^{k+1} = (A^k)^\circ$. -/
@[expose] def PCFormula.daCostaIterBall {Atom : Type u} : ℕ → PCFormula Atom → PCFormula Atom
  | 0, A => A
  | k + 1, A => (A.daCostaIterBall k).daCostaBall

/-- Cumulative da Costa well-behavedness formula $A^{(n)}$: $A^{(0)} = (A \to A)$ for classical
logic $C_0$, $A^{(1)} = A^1 = A^\circ$, and $A^{(k+2)} = A^{(k+1)} \land A^{k+2}$. -/
@[expose] def PCFormula.daCostaWellBehaved {Atom : Type u} : ℕ → PCFormula Atom → PCFormula Atom
  | 0, A => .imp A A
  | 1, A => A.daCostaIterBall 1
  | k + 2, A => .and (A.daCostaWellBehaved (k + 1)) (A.daCostaIterBall (k + 2))

/-- Hilbert-style derivability `Γ ⊢_{C_n} A` for da Costa's calculus $C_n$ ($n \in \mathbb{N}$). -/
inductive DaCostaDerivable {Atom : Type u} (n : ℕ) (Γ : Set (PCFormula Atom)) :
    PCFormula Atom → Prop where
  /-- Premise assumption `A ∈ Γ`. -/
  | hyp {A : PCFormula Atom} (h : A ∈ Γ) : DaCostaDerivable n Γ A
  /-- Modus ponens: from `A → B` and `A`, infer `B`. -/
  | mp {A B : PCFormula Atom} :
      DaCostaDerivable n Γ (.imp A B) → DaCostaDerivable n Γ A → DaCostaDerivable n Γ B
  /-- Positive implication axiom `A → (B → A)`. -/
  | axK (A B : PCFormula Atom) : DaCostaDerivable n Γ (.imp A (.imp B A))
  /-- Positive distribution axiom `(A → (B → C)) → ((A → B) → (A → C))`. -/
  | axS (A B C : PCFormula Atom) :
      DaCostaDerivable n Γ (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)))
  /-- Left conjunction elimination `(A ∧ B) → A`. -/
  | andElimL (A B : PCFormula Atom) : DaCostaDerivable n Γ (.imp (.and A B) A)
  /-- Right conjunction elimination `(A ∧ B) → B`. -/
  | andElimR (A B : PCFormula Atom) : DaCostaDerivable n Γ (.imp (.and A B) B)
  /-- Conjunction introduction `A → (B → (A ∧ B))`. -/
  | andIntro (A B : PCFormula Atom) : DaCostaDerivable n Γ (.imp A (.imp B (.and A B)))
  /-- Left disjunction introduction `A → (A ∨ B)`. -/
  | orIntroL (A B : PCFormula Atom) : DaCostaDerivable n Γ (.imp A (.or A B))
  /-- Right disjunction introduction `B → (A ∨ B)`. -/
  | orIntroR (A B : PCFormula Atom) : DaCostaDerivable n Γ (.imp B (.or A B))
  /-- Disjunction elimination `(A → C) → ((B → C) → ((A ∨ B) → C))`. -/
  | orElim (A B C : PCFormula Atom) :
      DaCostaDerivable n Γ (.imp (.imp A C) (.imp (.imp B C) (.imp (.or A B) C)))
  /-- Peirce's law `((A → B) → A) → A`. -/
  | peirce (A B : PCFormula Atom) :
      DaCostaDerivable n Γ (.imp (.imp (.imp A B) A) A)
  /-- Law of Excluded Middle `A ∨ ¬A`. -/
  | lem (A : PCFormula Atom) : DaCostaDerivable n Γ (.or A (.neg A))
  /-- Double Negation Elimination `¬¬A → A`. -/
  | dne (A : PCFormula Atom) : DaCostaDerivable n Γ (.imp (.neg (.neg A)) A)
  /-- Da Costa's gentle reductio schema
  $B^{(n)} \to ((A \to B) \to ((A \to \lnot B) \to \lnot A))$. -/
  | gentleReductio (A B : PCFormula Atom) :
      DaCostaDerivable n Γ
        (.imp (B.daCostaWellBehaved n)
          (.imp (.imp A B) (.imp (.imp A (.neg B)) (.neg A))))
  /-- Propagation of $n$-well-behavedness across conjunction. -/
  | propAnd (A B : PCFormula Atom) :
      DaCostaDerivable n Γ
        (.imp (.and (A.daCostaWellBehaved n) (B.daCostaWellBehaved n))
          ((A.and B).daCostaWellBehaved n))
  /-- Propagation of $n$-well-behavedness across disjunction. -/
  | propOr (A B : PCFormula Atom) :
      DaCostaDerivable n Γ
        (.imp (.and (A.daCostaWellBehaved n) (B.daCostaWellBehaved n))
          ((A.or B).daCostaWellBehaved n))
  /-- Propagation of $n$-well-behavedness across implication. -/
  | propImp (A B : PCFormula Atom) :
      DaCostaDerivable n Γ
        (.imp (.and (A.daCostaWellBehaved n) (B.daCostaWellBehaved n))
          ((A.imp B).daCostaWellBehaved n))

private theorem DaCostaDerivable.cut {Atom : Type u} {n : ℕ}
    {Γ Δ : Set (PCFormula Atom)} (hsub : Γ ⊆ {B | DaCostaDerivable n Δ B})
    {A : PCFormula Atom} (hd : DaCostaDerivable n Γ A) : DaCostaDerivable n Δ A := by
  induction hd with
  | hyp h => exact hsub h
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axK A B => exact .axK A B
  | axS A B C => exact .axS A B C
  | andElimL A B => exact .andElimL A B
  | andElimR A B => exact .andElimR A B
  | andIntro A B => exact .andIntro A B
  | orIntroL A B => exact .orIntroL A B
  | orIntroR A B => exact .orIntroR A B
  | orElim A B C => exact .orElim A B C
  | peirce A B => exact .peirce A B
  | lem A => exact .lem A
  | dne A => exact .dne A
  | gentleReductio A B => exact .gentleReductio A B
  | propAnd A B => exact .propAnd A B
  | propOr A B => exact .propOr A B
  | propImp A B => exact .propImp A B

/-- Tarskian consequence operator $\mathcal{D}_{C_n}$ of da Costa's calculus $C_n$. -/
def daCostaConsequence (Atom : Type u) (n : ℕ) : ClosureOperator (Set (PCFormula Atom)) :=
  ClosureOperator.mk₂
    (fun Γ ↦ {A | DaCostaDerivable n Γ A})
    (fun _ _ hA ↦ DaCostaDerivable.hyp hA)
    (fun _ _ hsub _ hd ↦ DaCostaDerivable.cut hsub hd)

/-- Membership in `daCostaConsequence Atom n Γ` is `DaCostaDerivable n Γ`. -/
@[simp]
theorem mem_daCostaConsequence_iff {Atom : Type u} (n : ℕ)
    (Γ : Set (PCFormula Atom)) (A : PCFormula Atom) :
    A ∈ daCostaConsequence Atom n Γ ↔ DaCostaDerivable n Γ A :=
  Iff.rfl

/-- Identity implication `Γ ⊢_{C_n} A → A` derived from `axS` and `axK`. -/
theorem DaCostaDerivable.impRefl {Atom : Type u} (n : ℕ)
    (Γ : Set (PCFormula Atom)) (A : PCFormula Atom) :
    DaCostaDerivable n Γ (.imp A A) :=
  .mp (.mp (.axS A (.imp A A) A) (.axK A (.imp A A))) (.axK A A)

/-- Da Costa's gentle explosion theorem: in $C_n$, deriving $A$, $\lnot A$, and $A^{(n)}$ from
`Γ` derives every formula `B`. -/
theorem daCosta_gentle_explosion {Atom : Type u} {n : ℕ} {Γ : Set (PCFormula Atom)}
    {A : PCFormula Atom}
    (hA : DaCostaDerivable n Γ A)
    (hnA : DaCostaDerivable n Γ (.neg A))
    (hWB : DaCostaDerivable n Γ (A.daCostaWellBehaved n))
    (B : PCFormula Atom) :
    DaCostaDerivable n Γ B := by
  have h1 : DaCostaDerivable n Γ (.imp (.neg B) A) := .mp (.axK A (.neg B)) hA
  have h2 : DaCostaDerivable n Γ (.imp (.neg B) (.neg A)) := .mp (.axK (.neg A) (.neg B)) hnA
  have h3 : DaCostaDerivable n Γ (.neg (.neg B)) :=
    .mp (.mp (.mp (.gentleReductio (.neg B) A) hWB) h1) h2
  exact .mp (.dne B) h3

/-- Gentle explosion holds for `daCostaConsequence Atom n` with respect to
`A ↦ A.daCostaWellBehaved n`. -/
theorem isGentlyExplosive_daCostaConsequence (Atom : Type u) (n : ℕ) :
    IsGentlyExplosive (daCostaConsequence Atom n) PCFormula.neg
      (fun A ↦ A.daCostaWellBehaved n) := by
  intro Γ A hA hnA hWB
  rw [trivializes_iff]
  exact daCosta_gentle_explosion hA hnA hWB

/-- Level $0$ of the da Costa hierarchy ($C_0$, Classical Propositional Logic) is explosive with
respect to `PCFormula.neg`. -/
theorem isExplosive_daCostaConsequence_zero (Atom : Type u) :
    IsExplosive (daCostaConsequence Atom 0) PCFormula.neg := by
  rintro Γ ⟨A, hA, hnA⟩
  rw [trivializes_iff]
  exact daCosta_gentle_explosion hA hnA (DaCostaDerivable.impRefl 0 Γ A)

/-- Canonical $C_n$-trivializing contradiction set $\Gamma_n(A)$: $\{A, \lnot A\}$ at $n = 0$, and
$\{A, \lnot A, A^{(n)}\}$ for $n \ge 1$. -/
@[expose] def daCostaCriticalSet {Atom : Type u} (A : PCFormula Atom) : ℕ → Set (PCFormula Atom)
  | 0 => {A, .neg A}
  | k + 1 => {A, .neg A, A.daCostaWellBehaved (k + 1)}

/-- Every canonical critical set `daCostaCriticalSet A n` is syntactically inconsistent. -/
theorem isInconsistentSet_daCostaCriticalSet {Atom : Type u} (A : PCFormula Atom) (n : ℕ) :
    IsInconsistentSet PCFormula.neg (daCostaCriticalSet A n) := by
  cases n with
  | zero => exact ⟨A, Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl⟩
  | succ k =>
      exact ⟨A, Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_insert _ _)⟩

/-- For every `n : ℕ` and formula `A`, `daCostaCriticalSet A n` trivializes $C_n$. -/
theorem trivializes_daCostaCriticalSet {Atom : Type u} (n : ℕ) (A : PCFormula Atom) :
    Trivializes (daCostaConsequence Atom n) (daCostaCriticalSet A n) := by
  rw [trivializes_iff]
  cases n with
  | zero =>
      exact daCosta_gentle_explosion
        (.hyp (Set.mem_insert _ _))
        (.hyp (Set.mem_insert_of_mem _ rfl))
        (.impRefl 0 _ A)
  | succ k =>
      exact daCosta_gentle_explosion
        (.hyp (Set.mem_insert _ _))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
        (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))

/-- Adjoining the next ball formula `A^{n+1}` to `daCostaCriticalSet A n` trivializes $C_{n+1}$. -/
theorem trivializes_daCostaCriticalSet_union_next {Atom : Type u} (n : ℕ) (A : PCFormula Atom) :
    Trivializes (daCostaConsequence Atom (n + 1))
      (daCostaCriticalSet A n ∪ {A.daCostaIterBall (n + 1)}) := by
  rw [trivializes_iff]
  cases n with
  | zero =>
      let Δ : Set (PCFormula Atom) := daCostaCriticalSet A 0 ∪ {A.daCostaIterBall 1}
      have hA : DaCostaDerivable 1 Δ A :=
        .hyp (Set.mem_union_left _ (Set.mem_insert _ _))
      have hnA : DaCostaDerivable 1 Δ (.neg A) :=
        .hyp (Set.mem_union_left _ (Set.mem_insert_of_mem _ rfl))
      have hWB1 : DaCostaDerivable 1 Δ (A.daCostaWellBehaved 1) :=
        .hyp (Set.mem_union_right _ (Set.mem_singleton _))
      exact daCosta_gentle_explosion hA hnA hWB1
  | succ k =>
      let Δ : Set (PCFormula Atom) := daCostaCriticalSet A (k + 1) ∪ {A.daCostaIterBall (k + 2)}
      have hA : DaCostaDerivable (k + 2) Δ A :=
        .hyp (Set.mem_union_left _ (Set.mem_insert _ _))
      have hnA : DaCostaDerivable (k + 2) Δ (.neg A) :=
        .hyp (Set.mem_union_left _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      have hWBk : DaCostaDerivable (k + 2) Δ (A.daCostaWellBehaved (k + 1)) :=
        .hyp (Set.mem_union_left _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)))
      have hNext : DaCostaDerivable (k + 2) Δ (A.daCostaIterBall (k + 2)) :=
        .hyp (Set.mem_union_right _ (Set.mem_singleton _))
      have hWB : DaCostaDerivable (k + 2) Δ (A.daCostaWellBehaved (k + 2)) :=
        .mp (.mp (.andIntro _ _) hWBk) hNext
      exact daCosta_gentle_explosion hA hnA hWB

/-! ### Multi-Valued Matrix Semantics Separating $C_n$ and $C_{n+1}$ -/

/-- Truth values for separating da Costa's hierarchy: `.f` is the sole undesignated value, `.t` is
purely true, `.pos m` and `.negVal m` form a degree-`m` dialetheic pair, and `.conjVal m` records
their conjunction $I_m \land \lnot I_m$. -/
private inductive DCVal : Type where
  | f
  | t
  | pos (m : ℕ)
  | negVal (m : ℕ)
  | conjVal (m : ℕ)
  deriving DecidableEq

private def DCVal.desig : DCVal → Bool
  | .f => false
  | _ => true

private def DCVal.Bounded (N : ℕ) : DCVal → Prop
  | .f => True
  | .t => True
  | .pos m => 1 ≤ m ∧ m ≤ N
  | .negVal m => 1 ≤ m ∧ m ≤ N
  | .conjVal m => 1 ≤ m ∧ m ≤ N

private def DCVal.negOp : DCVal → DCVal
  | .f => .t
  | .t => .f
  | .pos m => .negVal m
  | .negVal m => .pos m
  | .conjVal m => if m ≤ 1 then .f else .pos (m - 1)

private def DCVal.andOp (a b : DCVal) : DCVal :=
  match a, b with
  | .f, _ => .f
  | _, .f => .f
  | .pos m, .negVal m' => if m = m' then .conjVal m else .t
  | .negVal m, .pos m' => if m = m' then .conjVal m else .t
  | .conjVal m, .pos k => if 2 ≤ m ∧ k = m - 1 then .conjVal 1 else .t
  | .pos k, .conjVal m => if 2 ≤ m ∧ k = m - 1 then .conjVal 1 else .t
  | _, _ => .t

private def DCVal.orOp (a b : DCVal) : DCVal :=
  if a.desig || b.desig then .t else .f

private def DCVal.impOp (a b : DCVal) : DCVal :=
  if !a.desig || b.desig then .t else .f

private theorem DCVal.desig_andOp (a b : DCVal) :
    (a.andOp b).desig = (a.desig && b.desig) := by
  cases a <;> cases b <;> dsimp only [DCVal.andOp] <;>
    (try split_ifs) <;> rfl

private theorem DCVal.desig_orOp (a b : DCVal) :
    (a.orOp b).desig = (a.desig || b.desig) := by
  simp only [DCVal.orOp]
  cases a.desig <;> cases b.desig <;> rfl

private theorem DCVal.desig_impOp (a b : DCVal) :
    (a.impOp b).desig = (!a.desig || b.desig) := by
  simp only [DCVal.impOp]
  cases a.desig <;> cases b.desig <;> rfl

private theorem DCVal.bounded_negOp {N : ℕ} {v : DCVal} (hv : v.Bounded N) :
    v.negOp.Bounded N := by
  cases v with
  | f => trivial
  | t => trivial
  | pos m => exact hv
  | negVal m => exact hv
  | conjVal m =>
      dsimp only [DCVal.Bounded] at hv
      simp only [DCVal.negOp]
      split_ifs with h1
      · trivial
      · exact ⟨by omega, by omega⟩

private theorem DCVal.bounded_andOp {N : ℕ} (hN : 1 ≤ N) {a b : DCVal}
    (ha : a.Bounded N) (hb : b.Bounded N) : (a.andOp b).Bounded N := by
  cases a <;> cases b <;> dsimp only [DCVal.Bounded] at ha hb <;>
    dsimp only [DCVal.andOp] <;> (try split_ifs) <;> dsimp only [DCVal.Bounded]
  all_goals trivial

private def DCVal.eval {Atom : Type u} (v : Atom → DCVal) : PCFormula Atom → DCVal
  | .atom p => v p
  | .and A B => (eval v A).andOp (eval v B)
  | .or A B => (eval v A).orOp (eval v B)
  | .imp A B => (eval v A).impOp (eval v B)
  | .neg A => (eval v A).negOp

private theorem DCVal.bounded_eval {Atom : Type u} {N : ℕ} (hN : 1 ≤ N)
    {v : Atom → DCVal} (hv : ∀ p, (v p).Bounded N) (A : PCFormula Atom) :
    (DCVal.eval v A).Bounded N := by
  induction A with
  | atom p => exact hv p
  | and A B ihA ihB => exact DCVal.bounded_andOp hN ihA ihB
  | or A B _ _ =>
      simp only [DCVal.eval, DCVal.orOp]
      split_ifs <;> trivial
  | imp A B _ _ =>
      simp only [DCVal.eval, DCVal.impOp]
      split_ifs <;> trivial
  | neg A ihA => exact DCVal.bounded_negOp ihA

private def DCVal.ballOp (x : DCVal) : DCVal :=
  (x.andOp x.negOp).negOp

private def DCVal.iterBallOp : ℕ → DCVal → DCVal
  | 0, x => x
  | k + 1, x => (iterBallOp k x).ballOp

private theorem DCVal.eval_daCostaIterBall {Atom : Type u} (v : Atom → DCVal)
    (k : ℕ) (A : PCFormula Atom) :
    DCVal.eval v (A.daCostaIterBall k) = DCVal.iterBallOp k (DCVal.eval v A) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [PCFormula.daCostaIterBall, PCFormula.daCostaBall, DCVal.eval, ih,
        DCVal.iterBallOp, DCVal.ballOp]

private theorem DCVal.ballOp_f : DCVal.ballOp .f = .t := rfl

private theorem DCVal.ballOp_t : DCVal.ballOp .t = .t := rfl

private theorem DCVal.ballOp_conjVal_one : DCVal.ballOp (.conjVal 1) = .t := rfl

private theorem DCVal.ballOp_conjVal_ge_two {m : ℕ} (hm : 2 ≤ m) :
    DCVal.ballOp (.conjVal m) = .f := by
  have h1 : ¬ m ≤ 1 := by omega
  simp [DCVal.ballOp, DCVal.negOp, DCVal.andOp, h1, hm]

private theorem DCVal.ballOp_pos_one : DCVal.ballOp (.pos 1) = .f := rfl

private theorem DCVal.ballOp_negVal_one : DCVal.ballOp (.negVal 1) = .f := rfl

private theorem DCVal.ballOp_pos_ge_two {m : ℕ} (hm : 2 ≤ m) :
    DCVal.ballOp (.pos m) = .pos (m - 1) := by
  have h1 : ¬ m ≤ 1 := by omega
  simp [DCVal.ballOp, DCVal.negOp, DCVal.andOp, h1]

private theorem DCVal.ballOp_negVal_ge_two {m : ℕ} (hm : 2 ≤ m) :
    DCVal.ballOp (.negVal m) = .pos (m - 1) := by
  have h1 : ¬ m ≤ 1 := by omega
  simp [DCVal.ballOp, DCVal.negOp, DCVal.andOp, h1]

private theorem DCVal.iterBallOp_t (k : ℕ) : DCVal.iterBallOp k .t = .t := by
  induction k with
  | zero => rfl
  | succ k ih => simp [DCVal.iterBallOp, ih, DCVal.ballOp_t]

private theorem DCVal.iterBallOp_f_succ (k : ℕ) : DCVal.iterBallOp (k + 1) .f = .t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [DCVal.iterBallOp, ih, DCVal.ballOp_t]

private theorem DCVal.iterBallOp_conjVal_one_succ (k : ℕ) :
    DCVal.iterBallOp (k + 1) (.conjVal 1) = .t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [DCVal.iterBallOp, ih, DCVal.ballOp_t]

private theorem DCVal.iterBallOp_pos_lt :
    ∀ (k m : ℕ), 1 ≤ k → k < m → DCVal.iterBallOp k (.pos m) = .pos (m - k)
  | 1, m, _, hlt => by
      simpa [DCVal.iterBallOp] using DCVal.ballOp_pos_ge_two (by omega)
  | k + 2, m, _, hlt => by
      have ih := DCVal.iterBallOp_pos_lt (k + 1) m (by omega) (by omega)
      rw [DCVal.iterBallOp, ih, DCVal.ballOp_pos_ge_two (by omega)]
      congr 1

private theorem DCVal.iterBallOp_pos_self :
    ∀ (m : ℕ), 1 ≤ m → DCVal.iterBallOp m (.pos m) = .f
  | 1, _ => rfl
  | m + 2, _ => by
      have ih := DCVal.iterBallOp_pos_lt (m + 1) (m + 2) (by omega) (by omega)
      have hsub : m + 2 - (m + 1) = 1 := by omega
      rw [hsub] at ih
      rw [DCVal.iterBallOp, ih, DCVal.ballOp_pos_one]

private theorem DCVal.iterBallOp_negVal_self (m : ℕ) (hm : 1 ≤ m) :
    DCVal.iterBallOp m (.negVal m) = .f := by
  cases m with
  | zero => omega
  | succ k =>
      cases k with
      | zero => rfl
      | succ j =>
          have hstep : DCVal.iterBallOp 1 (.negVal (j + 2)) = .pos (j + 1) :=
            DCVal.ballOp_negVal_ge_two (by omega)
          have hrem : ∀ r, DCVal.iterBallOp (r + 1) (.negVal (j + 2)) =
              DCVal.iterBallOp r (.pos (j + 1)) := by
            intro r
            induction r with
            | zero => exact hstep
            | succ r ihr =>
                rw [DCVal.iterBallOp, ihr]
                rfl
          rw [hrem (j + 1)]
          exact DCVal.iterBallOp_pos_self (j + 1) (by omega)

private theorem DCVal.desig_eval_daCostaWellBehaved_iff {Atom : Type u}
    (v : Atom → DCVal) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (A : PCFormula Atom),
      (DCVal.eval v (A.daCostaWellBehaved n)).desig = true ↔
        ∀ k, 1 ≤ k → k ≤ n → (DCVal.iterBallOp k (DCVal.eval v A)).desig = true
  | 1, _, A => by
      simp only [PCFormula.daCostaWellBehaved, DCVal.eval_daCostaIterBall]
      constructor
      · intro h k hk1 hk2
        obtain rfl : k = 1 := by omega
        exact h
      · intro h
        exact h 1 le_rfl le_rfl
  | k + 2, _, A => by
      have ih := DCVal.desig_eval_daCostaWellBehaved_iff v (k + 1) (by omega) A
      simp only [PCFormula.daCostaWellBehaved, DCVal.eval, DCVal.desig_andOp,
        Bool.and_eq_true, ih, DCVal.eval_daCostaIterBall]
      constructor
      · rintro ⟨h1, h2⟩ j hj1 hj2
        rcases eq_or_lt_of_le hj2 with rfl | hlt
        · exact h2
        · exact h1 j hj1 (by omega)
      · exact fun h ↦ ⟨fun j hj1 hj2 ↦ h j hj1 (by omega), h (k + 2) (by omega) le_rfl⟩

/-- Characterization of designated $N$-well-behaved values in `DCVal`: among `Bounded N` values
($N \ge 1$), only `.f`, `.t`, and `.conjVal 1` satisfy $x^{(N)}$. -/
private theorem DCVal.wellBehaved_iff_classical {Atom : Type u}
    {N : ℕ} (hN : 1 ≤ N) {v : Atom → DCVal} {A : PCFormula Atom}
    (hb : (DCVal.eval v A).Bounded N) :
    (DCVal.eval v (A.daCostaWellBehaved N)).desig = true ↔
      DCVal.eval v A = .f ∨ DCVal.eval v A = .t ∨ DCVal.eval v A = .conjVal 1 := by
  rw [DCVal.desig_eval_daCostaWellBehaved_iff v N hN A]
  rcases hx : DCVal.eval v A with _ | _ | m | m | m
  · simp only [true_or, iff_true]
    intro k hk1 _
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [DCVal.iterBallOp_f_succ]
    rfl
  · simp only [or_true, true_or, iff_true]
    intro k _ _
    rw [DCVal.iterBallOp_t]
    rfl
  · rw [hx] at hb
    simp only [reduceCtorEq, or_self, iff_false, not_forall]
    refine ⟨m, hb.1, hb.2, ?_⟩
    rw [DCVal.iterBallOp_pos_self m hb.1]
    decide
  · rw [hx] at hb
    simp only [reduceCtorEq, or_self, iff_false, not_forall]
    refine ⟨m, hb.1, hb.2, ?_⟩
    rw [DCVal.iterBallOp_negVal_self m hb.1]
    decide
  · rw [hx] at hb
    rcases eq_or_lt_of_le hb.1 with rfl | hm2
    · simp only [or_true, iff_true]
      intro k hk1 _
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [DCVal.iterBallOp_conjVal_one_succ]
      rfl
    · have hne1 : 1 ≠ m := by omega
      simp only [reduceCtorEq, DCVal.conjVal.injEq, hne1.symm, or_self, iff_false, not_forall]
      refine ⟨1, le_rfl, hN, ?_⟩
      change (DCVal.ballOp (.conjVal m)).desig ≠ true
      rw [DCVal.ballOp_conjVal_ge_two hm2]
      decide

private theorem DCVal.sound {Atom : Type u} {N : ℕ} (hN : 1 ≤ N)
    {Γ : Set (PCFormula Atom)} (v : Atom → DCVal) (hv : ∀ p, (v p).Bounded N)
    (hΓ : ∀ B ∈ Γ, (DCVal.eval v B).desig = true)
    {A : PCFormula Atom} (hd : DaCostaDerivable N Γ A) :
    (DCVal.eval v A).desig = true := by
  induction hd with
  | hyp h => exact hΓ _ h
  | mp _ _ ih₁ ih₂ =>
      simp only [DCVal.eval, DCVal.desig_impOp, Bool.not_eq_true', Bool.or_eq_true] at ih₁
      rcases ih₁ with hna | hb
      · rw [ih₂] at hna; nomatch hna
      · exact hb
  | axK A B =>
      simp only [DCVal.eval, DCVal.desig_impOp]
      cases (DCVal.eval v A).desig <;> cases (DCVal.eval v B).desig <;> rfl
  | axS A B C =>
      simp only [DCVal.eval, DCVal.desig_impOp]
      cases (DCVal.eval v A).desig <;> cases (DCVal.eval v B).desig <;>
        cases (DCVal.eval v C).desig <;> rfl
  | andElimL A B =>
      simp only [DCVal.eval, DCVal.desig_impOp, DCVal.desig_andOp]
      cases (DCVal.eval v A).desig <;> cases (DCVal.eval v B).desig <;> rfl
  | andElimR A B =>
      simp only [DCVal.eval, DCVal.desig_impOp, DCVal.desig_andOp]
      cases (DCVal.eval v A).desig <;> cases (DCVal.eval v B).desig <;> rfl
  | andIntro A B =>
      simp only [DCVal.eval, DCVal.desig_impOp, DCVal.desig_andOp]
      cases (DCVal.eval v A).desig <;> cases (DCVal.eval v B).desig <;> rfl
  | orIntroL A B =>
      simp only [DCVal.eval, DCVal.desig_impOp, DCVal.desig_orOp]
      cases (DCVal.eval v A).desig <;> cases (DCVal.eval v B).desig <;> rfl
  | orIntroR A B =>
      simp only [DCVal.eval, DCVal.desig_impOp, DCVal.desig_orOp]
      cases (DCVal.eval v A).desig <;> cases (DCVal.eval v B).desig <;> rfl
  | orElim A B C =>
      simp only [DCVal.eval, DCVal.desig_impOp, DCVal.desig_orOp]
      cases (DCVal.eval v A).desig <;> cases (DCVal.eval v B).desig <;>
        cases (DCVal.eval v C).desig <;> rfl
  | peirce A B =>
      simp only [DCVal.eval, DCVal.desig_impOp]
      cases (DCVal.eval v A).desig <;> cases (DCVal.eval v B).desig <;> rfl
  | lem A =>
      simp only [DCVal.eval, DCVal.desig_orOp]
      cases DCVal.eval v A <;> rfl
  | dne A =>
      simp only [DCVal.eval, DCVal.desig_impOp]
      rcases h : DCVal.eval v A with _ | _ | m | m | m <;> simp [DCVal.negOp, DCVal.desig]
  | gentleReductio A B =>
      simp only [DCVal.eval, DCVal.desig_impOp]
      by_cases hwb : (DCVal.eval v (B.daCostaWellBehaved N)).desig = true
      · have hB_cls := (DCVal.wellBehaved_iff_classical hN (DCVal.bounded_eval hN hv B)).mp hwb
        simp only [hwb, Bool.not_true, Bool.false_or]
        rcases hA : DCVal.eval v A with _ | _ | m | m | m <;>
          rcases hB_cls with hB | hB | hB <;>
          simp [hB, DCVal.negOp, DCVal.desig]
      · simp [hwb]
  | propAnd A B =>
      simp only [DCVal.eval, DCVal.desig_impOp, DCVal.desig_andOp]
      by_cases hAB : ((DCVal.eval v (A.daCostaWellBehaved N)).desig &&
          (DCVal.eval v (B.daCostaWellBehaved N)).desig) = true
      · simp only [Bool.and_eq_true] at hAB
        have hA_cls := (DCVal.wellBehaved_iff_classical hN (DCVal.bounded_eval hN hv A)).mp hAB.1
        have hB_cls := (DCVal.wellBehaved_iff_classical hN (DCVal.bounded_eval hN hv B)).mp hAB.2
        simp only [hAB.1, hAB.2, Bool.and_self, Bool.not_true, Bool.false_or]
        apply (DCVal.wellBehaved_iff_classical hN (DCVal.bounded_eval hN hv (A.and B))).mpr
        simp only [DCVal.eval]
        rcases hA_cls with hA | hA | hA <;> rcases hB_cls with hB | hB | hB <;>
          simp [hA, hB, DCVal.andOp]
      · simp [hAB]
  | propOr A B =>
      simp only [DCVal.eval, DCVal.desig_impOp, DCVal.desig_andOp]
      by_cases hAB : ((DCVal.eval v (A.daCostaWellBehaved N)).desig &&
          (DCVal.eval v (B.daCostaWellBehaved N)).desig) = true
      · simp only [Bool.and_eq_true] at hAB
        simp only [hAB.1, hAB.2, Bool.and_self, Bool.not_true, Bool.false_or]
        apply (DCVal.wellBehaved_iff_classical hN (DCVal.bounded_eval hN hv (A.or B))).mpr
        simp only [DCVal.eval, DCVal.orOp]
        split_ifs <;> simp
      · simp [hAB]
  | propImp A B =>
      simp only [DCVal.eval, DCVal.desig_impOp, DCVal.desig_andOp]
      by_cases hAB : ((DCVal.eval v (A.daCostaWellBehaved N)).desig &&
          (DCVal.eval v (B.daCostaWellBehaved N)).desig) = true
      · simp only [Bool.and_eq_true] at hAB
        simp only [hAB.1, hAB.2, Bool.and_self, Bool.not_true, Bool.false_or]
        apply (DCVal.wellBehaved_iff_classical hN (DCVal.bounded_eval hN hv (A.imp B))).mpr
        simp only [DCVal.eval, DCVal.impOp]
        split_ifs <;> simp
      · simp [hAB]

/-- Strict non-trivialization across consecutive levels of da Costa's hierarchy: for every
`n : ℕ` and atom `p : Atom`, `daCostaCriticalSet (.atom p) n` does NOT trivialize $C_{n+1}$
(specifically, `(.atom p).daCostaIterBall (n + 1)` is not derivable). -/
theorem iterBall_notMem_daCostaConsequence_succ {Atom : Type u} (n : ℕ) (p : Atom) :
    (PCFormula.atom p).daCostaIterBall (n + 1) ∉
      daCostaConsequence Atom (n + 1) (daCostaCriticalSet (.atom p) n) := by
  intro hd
  let v : Atom → DCVal := fun _ ↦ .pos (n + 1)
  have hN : 1 ≤ n + 1 := by omega
  have hv : ∀ q, (v q).Bounded (n + 1) := fun _ ↦ ⟨hN, le_rfl⟩
  have hΓ : ∀ B ∈ daCostaCriticalSet (.atom p) n, (DCVal.eval v B).desig = true := by
    intro B hB
    cases n with
    | zero =>
        rcases hB with rfl | rfl <;> rfl
    | succ k =>
        rcases hB with rfl | rfl | rfl
        · rfl
        · rfl
        · rw [DCVal.desig_eval_daCostaWellBehaved_iff v (k + 1) (by omega) (.atom p)]
          intro j hj1 hjk
          change (DCVal.iterBallOp j (.pos (k + 2))).desig = true
          rw [DCVal.iterBallOp_pos_lt j (k + 2) hj1 (by omega)]
          rfl
  have hsnd := DCVal.sound hN v hv hΓ hd
  rw [DCVal.eval_daCostaIterBall] at hsnd
  change (DCVal.iterBallOp (n + 1) (.pos (n + 1))).desig = true at hsnd
  rw [DCVal.iterBallOp_pos_self (n + 1) hN] at hsnd
  nomatch hsnd

/-- For every `n : ℕ` and atom `p : Atom`, `daCostaCriticalSet (.atom p) n` does not trivialize
$C_{n+1}$. -/
theorem not_trivializes_daCostaCriticalSet_succ {Atom : Type u} (n : ℕ) (p : Atom) :
    ¬ Trivializes (daCostaConsequence Atom (n + 1)) (daCostaCriticalSet (.atom p) n) := by
  rw [trivializes_iff]
  intro hall
  exact iterBall_notMem_daCostaConsequence_succ n p (hall _)

/-- Over any nonempty atom type, every calculus $C_{n+1}$ ($n \in \mathbb{N}$, i.e. $C_1, C_2,
\dots$) in da Costa's hierarchy is paraconsistent. -/
theorem isParaconsistent_daCostaConsequence_succ (Atom : Type u) [Nonempty Atom] (n : ℕ) :
    IsParaconsistent (daCostaConsequence Atom (n + 1)) PCFormula.neg :=
  let ⟨p⟩ := ‹Nonempty Atom›
  ⟨daCostaCriticalSet (.atom p) n,
    isInconsistentSet_daCostaCriticalSet (.atom p) n,
    not_trivializes_daCostaCriticalSet_succ n p⟩

/-- Over any nonempty atom type, every calculus $C_{n+1}$ ($n \in \mathbb{N}$) is a Logic of
Formal Inconsistency with respect to its cumulative well-behavedness operator
$A \mapsto A^{(n+1)}$. -/
theorem isLFI_daCostaConsequence_succ (Atom : Type u) [Nonempty Atom] (n : ℕ) :
    IsLFI (daCostaConsequence Atom (n + 1)) PCFormula.neg
      (fun A ↦ A.daCostaWellBehaved (n + 1)) where
  paraconsistent := isParaconsistent_daCostaConsequence_succ Atom n
  consistent_pos_non_trivial := by
    let ⟨p⟩ := ‹Nonempty Atom›
    have hN : 1 ≤ n + 1 := by omega
    let ap : PCFormula Atom := PCFormula.atom p
    refine ⟨{ap, ap.daCostaWellBehaved (n + 1)}, ap,
      Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl, ?_⟩
    rw [trivializes_iff]
    intro hall
    have hsnd := DCVal.sound hN (fun _ ↦ .t) (fun _ ↦ trivial)
      (fun B hB ↦ by
        rcases hB with rfl | rfl
        · rfl
        · exact (DCVal.wellBehaved_iff_classical (v := fun _ ↦ .t) (A := ap) hN trivial).mpr
            (Or.inr (Or.inl rfl)))
      (hall (.neg ap))
    nomatch hsnd
  consistent_neg_non_trivial := by
    let ⟨p⟩ := ‹Nonempty Atom›
    have hN : 1 ≤ n + 1 := by omega
    let ap : PCFormula Atom := PCFormula.atom p
    refine ⟨{.neg ap, ap.daCostaWellBehaved (n + 1)}, ap,
      Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl, ?_⟩
    rw [trivializes_iff]
    intro hall
    have hsnd := DCVal.sound hN (fun _ ↦ .f) (fun _ ↦ trivial)
      (fun B hB ↦ by
        rcases hB with rfl | rfl
        · rfl
        · exact (DCVal.wellBehaved_iff_classical (v := fun _ ↦ .f) (A := ap) hN trivial).mpr
            (Or.inl rfl))
      (hall ap)
    nomatch hsnd
  gently_explosive := isGentlyExplosive_daCostaConsequence Atom (n + 1)

end PaperLib.Logic
