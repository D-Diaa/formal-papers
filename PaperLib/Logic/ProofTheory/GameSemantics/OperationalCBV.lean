module

public import PaperLib.Computability.LambdaCalculus.CallByValue.Reduction
public import PaperLib.Logic.TransitionSystem.InternalPi.Syntax
public import PaperLib.Logic.Bisimulation.Expansion
import Mathlib.Data.Finset.Insert

/-!
# Operational Game Semantics for the Call-by-Value Lambda Calculus

This module formalizes the alternating and concurrent operational game semantics (AOGS and COGS)
labeled transition systems for the untyped call-by-value ($\mathrm{CBV}$) $\lambda$-calculus,
sharing `InternalPi.Action (Var ⊕ Cont)` with the polyadic internal $\pi$-calculus and building on
the weak bisimulation and trace equivalence framework of `PaperLib.Logic.Bisimulation.Expansion`.

## Main definitions

- `PaperLib.GameSemantics.OperationalCBV.OgsName`, `OgsAction`, `pa`, `oa`, `pq`, `oq`, `ioq`:
  two-sorted variable/continuation names and operational game moves.
- `PaperLib.GameSemantics.OperationalCBV.EnvEntry`, `OgsEnv`, `Polarity`, `OgsEnv.contStruct`:
  environments, lookup/splitting operations, continuation structures, and polarity.
- `PaperLib.GameSemantics.OperationalCBV.AogsConf`, `AogsStep`, `aogsLTS`, `AogsWeakBisim`,
  `AogsTraceEquiv`: alternating operational game configurations, transitions, and equivalences.
- `PaperLib.GameSemantics.OperationalCBV.RunningTerm`, `CogsConf`, `CogsConf.ofAogs`, `CogsStep`,
  `cogsLTS`, `CogsWeakBisim`, `CogsTraceEquiv`: concurrent operational game configurations,
  canonical embedding from AOGS, transitions, and equivalences.

## Main results

- `PaperLib.GameSemantics.OperationalCBV.AogsStep.ofAogs_toCogs`: every alternating step lifts
  along `CogsConf.ofAogs` to a concurrent step.
- `PaperLib.GameSemantics.OperationalCBV.AogsStep.support_eq`, `AogsStep.bn_disjoint_support`,
  `CogsStep.support_eq`, `CogsStep.bn_disjoint_support`: exact support growth and bound-name
  freshness along transitions.
- `PaperLib.GameSemantics.OperationalCBV.AogsStep.alternating`, `AogsStep.tau_deterministic`,
  `AogsStep.no_visible_of_step`: polarity alternation and silent determinism of AOGS.
- `PaperLib.GameSemantics.OperationalCBV.not_aogsTraceEquiv_idTerm_omega`,
  `not_aogsWeakBisim_idTerm_omega`, `not_cogsTraceEquiv_idTerm_omega`,
  `not_cogsWeakBisim_idTerm_omega`: separation of the identity term from $\Omega$.

All proofs use only standard Lean axioms.

## References

- J. D. Laird, *A game semantics of names and pointers*, Annals of Pure and Applied Logic
  (2007), DOI: `10.1016/j.apal.2007.10.006`.
- S. Abramsky, D. M. Gabbay, and T. S. E. Maibaum (eds.), *Handbook of Logic in Computer
  Science, Vol. 3: Semantic Structures*, Oxford: Clarendon Press, 1994, ISBN `0-19-853762-X`.
-/

public section

namespace PaperLib.GameSemantics.OperationalCBV

open LambdaCalculus.CBV

universe u v

/-! ### Two-Sorted Names and OGS Actions -/

/-- Two-sorted OGS names: variable names (`Sum.inl`) and continuation names (`Sum.inr`). -/
abbrev OgsName (Var : Type u) (Cont : Type v) : Type (max u v) := Var ⊕ Cont

/-- OGS transition actions, reusing `InternalPi.Action (Var ⊕ Cont)` directly. -/
abbrev OgsAction (Var : Type u) (Cont : Type v) : Type (max u v) := InternalPi.Action (Var ⊕ Cont)

section Actions
variable {Var : Type u} {Cont : Type v}

/-- Player answer $\bar{p}(x)$ returning fresh variable $x$ along continuation $p$. -/
def pa (p : Cont) (x : Var) : OgsAction Var Cont := .bout (.inr p) [.inl x]

/-- Opponent answer $p(x)$ supplying fresh variable $x$ along continuation $p$. -/
def oa (p : Cont) (x : Var) : OgsAction Var Cont := .inp (.inr p) [.inl x]

/-- Player question $\bar{x}(y, q)$ invoking $x$ with fresh argument $y$ and continuation $q$. -/
def pq (x y : Var) (q : Cont) : OgsAction Var Cont := .bout (.inl x) [.inl y, .inr q]

/-- Opponent question $x(y, p)$ invoking $x$ with fresh argument $y$ and continuation $p$. -/
def oq (x y : Var) (p : Cont) : OgsAction Var Cont := .inp (.inl x) [.inl y, .inr p]

/-- Initial Opponent question $(p)$ introducing the initial continuation name $p$. -/
def ioq (p : Cont) : OgsAction Var Cont := .abs [.inr p]

/-- Unfolding equation for `pa`. -/
theorem pa_def (p : Cont) (x : Var) : pa p x = .bout (.inr p) [.inl x] := by rfl

/-- Simplification lemma for `pa`. -/
@[simp] theorem pa_eq (p : Cont) (x : Var) : pa p x = .bout (.inr p) [.inl x] := by rfl

/-- Unfolding equation for `oa`. -/
theorem oa_def (p : Cont) (x : Var) : oa p x = .inp (.inr p) [.inl x] := by rfl

/-- Simplification lemma for `oa`. -/
@[simp] theorem oa_eq (p : Cont) (x : Var) : oa p x = .inp (.inr p) [.inl x] := by rfl

/-- Unfolding equation for `pq`. -/
theorem pq_def (x y : Var) (q : Cont) : pq x y q = .bout (.inl x) [.inl y, .inr q] := by rfl

/-- Simplification lemma for `pq`. -/
@[simp] theorem pq_eq (x y : Var) (q : Cont) : pq x y q = .bout (.inl x) [.inl y, .inr q] := by rfl

/-- Unfolding equation for `oq`. -/
theorem oq_def (x y : Var) (p : Cont) : oq x y p = .inp (.inl x) [.inl y, .inr p] := by rfl

/-- Simplification lemma for `oq`. -/
@[simp] theorem oq_eq (x y : Var) (p : Cont) : oq x y p = .inp (.inl x) [.inl y, .inr p] := by rfl

/-- Unfolding equation for `ioq`. -/
theorem ioq_def (p : Cont) : ioq (Var := Var) p = .abs [.inr p] := by rfl

/-- Simplification lemma for `ioq`. -/
@[simp] theorem ioq_eq (p : Cont) : ioq (Var := Var) p = .abs [.inr p] := by rfl

end Actions

/-! ### Environments, Continuation Structures, and Polarity -/

/-- A single entry of an OGS environment: `[x ↦ V]` or `[q ↦ (E, p)]`. -/
inductive EnvEntry (Var : Type u) (Cont : Type v) : Type (max u v)
  /-- Value binding `[x ↦ V]`. -/ | val (x : Var) (V : Val Var)
  /-- Continuation binding `[q ↦ (E, p)]`. -/ | cont (q : Cont) (E : EvalCtx Var) (p : Cont)

/-- Finite OGS environment represented as a list of entries. -/
abbrev OgsEnv (Var : Type u) (Cont : Type v) : Type (max u v) := List (EnvEntry Var Cont)

/-- Name polarity in an OGS configuration: Opponent (`O`) or Player (`P`). -/
inductive Polarity : Type
  /-- Opponent polarity. -/ | O
  /-- Player polarity. -/ | P
  deriving DecidableEq

namespace EnvEntry
variable {Var : Type u} {Cont : Type v}

/-- Domain key (`Var ⊕ Cont`) bound by an environment entry. -/
def key : EnvEntry Var Cont → OgsName Var Cont
  | .val x _ => .inl x | .cont q _ _ => .inr q

/-- Key of a value binding. -/
@[simp] theorem key_val (x : Var) (V : Val Var) :
    (EnvEntry.val x V : EnvEntry Var Cont).key = .inl x := by rfl

/-- Key of a continuation binding. -/
@[simp] theorem key_cont (q : Cont) (E : EvalCtx Var) (p : Cont) :
    (EnvEntry.cont q E p : EnvEntry Var Cont).key = .inr q := by rfl

section DecEq
variable [DecidableEq Var] [DecidableEq Cont]
/-- Free names appearing on the right-hand side of an environment entry. -/
def rhsNames : EnvEntry Var Cont → Finset (OgsName Var Cont)
  | .val _ V => V.fv.image Sum.inl | .cont _ E p => insert (.inr p) (E.fv.image Sum.inl)

/-- Right-hand side names of a value binding. -/
@[simp] theorem rhsNames_val (x : Var) (V : Val Var) :
    (EnvEntry.val x V : EnvEntry Var Cont).rhsNames = V.fv.image Sum.inl := by rfl

/-- Right-hand side names of a continuation binding. -/
@[simp] theorem rhsNames_cont (q : Cont) (E : EvalCtx Var) (p : Cont) :
    (EnvEntry.cont q E p : EnvEntry Var Cont).rhsNames =
      insert (.inr p) (E.fv.image Sum.inl) := by rfl
end DecEq
end EnvEntry

namespace OgsEnv
variable {Var : Type u} {Cont : Type v}

section Dom
variable [DecidableEq Var] [DecidableEq Cont]
/-- Finite domain of keys bound in an environment `γ`. -/
def dom (γ : OgsEnv Var Cont) : Finset (OgsName Var Cont) := (γ.map EnvEntry.key).toFinset

/-- Definitional expansion of `OgsEnv.dom`. -/
theorem dom_def (γ : OgsEnv Var Cont) : dom γ = (γ.map EnvEntry.key).toFinset := by rfl

/-- Empty environment has empty domain. -/
@[simp] theorem dom_nil : dom ([] : OgsEnv Var Cont) = ∅ := by rfl

/-- Consing an entry inserts its key into the domain. -/
@[simp] theorem dom_cons (e : EnvEntry Var Cont) (γ : OgsEnv Var Cont) :
    dom (e :: γ) = insert e.key (dom γ) := by simp [dom_def]

/-- Membership characterization for `OgsEnv.dom`. -/
theorem mem_dom_iff {γ : OgsEnv Var Cont} {a : OgsName Var Cont} :
    a ∈ dom γ ↔ ∃ e ∈ γ, e.key = a := by simp [dom_def]

/-- Domain of a concatenated environment is the union of the domains. -/
theorem dom_append (γ₁ γ₂ : OgsEnv Var Cont) : dom (γ₁ ++ γ₂) = dom γ₁ ∪ dom γ₂ := by
  simp [dom_def]
end Dom

section LookupVal
variable [DecidableEq Var]
/-- First-match lookup of a value binding `[x ↦ V]` in `γ`. -/
@[expose] def lookupVal : OgsEnv Var Cont → Var → Option (Val Var)
  | [], _ => none
  | .val y V :: rest, x => if y = x then some V else lookupVal rest x
  | .cont _ _ _ :: rest, x => lookupVal rest x

/-- Value lookup in the empty environment returns `none`. -/
@[simp] theorem lookupVal_nil (x : Var) : lookupVal ([] : OgsEnv Var Cont) x = none := by rfl

/-- Value lookup at a head value entry. -/
@[simp] theorem lookupVal_cons_val (y x : Var) (V : Val Var) (γ : OgsEnv Var Cont) :
    lookupVal (EnvEntry.val y V :: γ) x = if y = x then some V else lookupVal γ x := by rfl

/-- Value lookup skips continuation entries. -/
@[simp] theorem lookupVal_cons_cont (q p : Cont) (E : EvalCtx Var) (γ : OgsEnv Var Cont)
    (x : Var) : lookupVal (EnvEntry.cont q E p :: γ) x = lookupVal γ x := by rfl
end LookupVal

section LookupCont
variable [DecidableEq Cont]
/-- First-match lookup of a continuation binding `[q ↦ (E, p)]` in `γ`. -/
@[expose] def lookupCont : OgsEnv Var Cont → Cont → Option (EvalCtx Var × Cont)
  | [], _ => none
  | .val _ _ :: rest, q => lookupCont rest q
  | .cont r E p :: rest, q => if r = q then some (E, p) else lookupCont rest q

/-- Continuation lookup in the empty environment returns `none`. -/
@[simp] theorem lookupCont_nil (q : Cont) : lookupCont ([] : OgsEnv Var Cont) q = none := by rfl

/-- Continuation lookup skips value entries. -/
@[simp] theorem lookupCont_cons_val (x : Var) (V : Val Var) (γ : OgsEnv Var Cont) (q : Cont) :
    lookupCont (EnvEntry.val x V :: γ) q = lookupCont γ q := by rfl

/-- Continuation lookup at a head continuation entry. -/
@[simp] theorem lookupCont_cons_cont (r p q : Cont) (E : EvalCtx Var) (γ : OgsEnv Var Cont) :
    lookupCont (EnvEntry.cont r E p :: γ) q = if r = q then some (E, p) else lookupCont γ q := by
  rfl

/-- Removes the first continuation binding for `q` from `γ`. -/
@[expose] def removeCont : OgsEnv Var Cont → Cont → OgsEnv Var Cont
  | [], _ => []
  | .val y V :: rest, q => .val y V :: removeCont rest q
  | .cont r E p :: rest, q => if r = q then rest else .cont r E p :: removeCont rest q

/-- Removing a continuation from the empty environment yields `[]`. -/
@[simp] theorem removeCont_nil (q : Cont) : removeCont ([] : OgsEnv Var Cont) q = [] := by rfl

/-- Removing a continuation preserves a head value entry. -/
@[simp] theorem removeCont_cons_val (x : Var) (V : Val Var) (γ : OgsEnv Var Cont) (q : Cont) :
    removeCont (EnvEntry.val x V :: γ) q = .val x V :: removeCont γ q := by rfl

/-- Removing a continuation at a head continuation entry. -/
@[simp] theorem removeCont_cons_cont (r p q : Cont) (E : EvalCtx Var) (γ : OgsEnv Var Cont) :
    removeCont (EnvEntry.cont r E p :: γ) q =
      if r = q then γ else .cont r E p :: removeCont γ q := by rfl
end LookupCont

/-- Order-independent predicate asserting that `[x ↦ V]` belongs to `γ`. -/
def HasVal (γ : OgsEnv Var Cont) (x : Var) (V : Val Var) : Prop := EnvEntry.val x V ∈ γ

/-- Definitional expansion of `OgsEnv.HasVal`. -/
theorem hasVal_def (γ : OgsEnv Var Cont) (x : Var) (V : Val Var) :
    HasVal γ x V = (EnvEntry.val x V ∈ γ) := by rfl

/-- Membership characterization of `OgsEnv.HasVal`. -/
@[simp] theorem hasVal_iff (γ : OgsEnv Var Cont) (x : Var) (V : Val Var) :
    HasVal γ x V ↔ EnvEntry.val x V ∈ γ := Iff.rfl

/-- If `lookupVal` finds `V` at `x`, then `HasVal γ x V` holds. -/
theorem HasVal.of_lookupVal [DecidableEq Var] {γ : OgsEnv Var Cont} {x : Var} {V : Val Var}
    (h : lookupVal γ x = some V) : HasVal γ x V := by
  induction γ with
  | nil => simp at h
  | cons e rest ih =>
    cases e with
    | val y W =>
      simp only [lookupVal_cons_val] at h
      split_ifs at h with hyx
      · subst hyx; injection h with hWV; subst hWV; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
    | cont => simp only [lookupVal_cons_cont] at h; exact List.mem_cons_of_mem _ (ih h)

/-- Order-independent splitting `SplitCont γ q E p γ'`, representing
$\gamma = \gamma' \cdot [q \mapsto (E, p)]$ by extracting `[q ↦ (E, p)]` from any position. -/
inductive SplitCont : OgsEnv Var Cont → Cont → EvalCtx Var → Cont → OgsEnv Var Cont → Prop
  /-- Split at the head of the environment. -/
  | here (q : Cont) (E : EvalCtx Var) (p : Cont) (rest : OgsEnv Var Cont) :
      SplitCont (.cont q E p :: rest) q E p rest
  /-- Split inside the tail of the environment. -/
  | there (e : EnvEntry Var Cont) {γ γ' : OgsEnv Var Cont} {q p : Cont} {E : EvalCtx Var} :
      SplitCont γ q E p γ' → SplitCont (e :: γ) q E p (e :: γ')

/-- A split continuation entry belongs to the original environment. -/
theorem SplitCont.mem {γ γ' : OgsEnv Var Cont} {q p : Cont} {E : EvalCtx Var}
    (h : SplitCont γ q E p γ') : EnvEntry.cont q E p ∈ γ := by
  induction h with
  | here => exact List.mem_cons_self
  | there _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Any continuation entry present in `γ` can be split out. -/
theorem SplitCont.of_mem {γ : OgsEnv Var Cont} {q p : Cont} {E : EvalCtx Var}
    (h : EnvEntry.cont q E p ∈ γ) : ∃ γ', SplitCont γ q E p γ' := by
  induction γ with
  | nil => cases h
  | cons e rest ih =>
    cases h with
    | head => exact ⟨rest, .here q E p rest⟩
    | tail _ hmem => obtain ⟨γ', hsplit⟩ := ih hmem; exact ⟨e :: γ', .there e hsplit⟩

/-- A successful `lookupCont` witnesses a `SplitCont` with remainder `removeCont γ q`. -/
theorem SplitCont.of_lookupCont [DecidableEq Cont] {γ : OgsEnv Var Cont} {q p : Cont}
    {E : EvalCtx Var} (h : lookupCont γ q = some (E, p)) :
    SplitCont γ q E p (removeCont γ q) := by
  induction γ with
  | nil => simp at h
  | cons e rest ih =>
    cases e with
    | val => simp only [lookupCont_cons_val] at h; rw [removeCont_cons_val]; exact .there _ (ih h)
    | cont r E' p' =>
      simp only [lookupCont_cons_cont] at h; rw [removeCont_cons_cont]
      split_ifs at h with hrq
      · subst hrq; injection h with hpair; injection hpair with hE hp
        subst hE; subst hp; rw [ite_eq_left_iff.mpr (fun hn => (hn rfl).elim)]
        exact .here r E' p' rest
      · rw [ite_eq_right_iff.mpr (fun heq => (hrq heq).elim)]; exact .there _ (ih h)

/-- Splitting a continuation removes its key from the domain (up to duplicates). -/
theorem SplitCont.dom_eq [DecidableEq Var] [DecidableEq Cont]
    {γ γ' : OgsEnv Var Cont} {q p : Cont} {E : EvalCtx Var}
    (h : SplitCont γ q E p γ') : dom γ = insert (.inr q) (dom γ') := by
  induction h with
  | here => simp
  | there _ _ ih => simp only [dom_cons, ih]; exact Finset.insert_comm _ _ _

/-- Splitting a continuation shrinks the domain monotonically. -/
theorem SplitCont.subset_dom [DecidableEq Var] [DecidableEq Cont]
    {γ γ' : OgsEnv Var Cont} {q p : Cont} {E : EvalCtx Var}
    (h : SplitCont γ q E p γ') : dom γ' ⊆ dom γ := by
  rw [h.dom_eq]; exact Finset.subset_insert _ _

/-- Splitting a continuation decreases the list length by one. -/
theorem SplitCont.length_eq {γ γ' : OgsEnv Var Cont} {q p : Cont} {E : EvalCtx Var}
    (h : SplitCont γ q E p γ') : γ.length = γ'.length + 1 := by
  induction h with | here => rfl | there _ _ ih => simp [ih]

/-- Continuation structure $\mathrm{cs}(\gamma) = \{(q, p) \mid \exists E,\, [q \mapsto (E, p)]
\in \gamma\}$. -/
def contStruct (γ : OgsEnv Var Cont) : SetRel Cont Cont :=
  {pair | ∃ E : EvalCtx Var, EnvEntry.cont pair.1 E pair.2 ∈ γ}

/-- Definitional expansion of `OgsEnv.contStruct`. -/
theorem contStruct_def (γ : OgsEnv Var Cont) :
    contStruct γ = {pair | ∃ E : EvalCtx Var, EnvEntry.cont pair.1 E pair.2 ∈ γ} := by rfl

/-- Membership characterization for `OgsEnv.contStruct`. -/
theorem mem_contStruct_iff {γ : OgsEnv Var Cont} {q p : Cont} :
    (q, p) ∈ contStruct γ ↔ ∃ E : EvalCtx Var, EnvEntry.cont q E p ∈ γ := Iff.rfl

/-- Empty environment has empty continuation structure. -/
@[simp] theorem contStruct_nil : contStruct ([] : OgsEnv Var Cont) = ∅ := by
  ext ⟨q, p⟩; simp [mem_contStruct_iff]

/-- An environment has empty continuation structure iff it has no continuation entries. -/
theorem contStruct_eq_empty_iff (γ : OgsEnv Var Cont) :
    contStruct γ = ∅ ↔ ∀ q E p, EnvEntry.cont q E p ∉ γ := by
  constructor
  · intro h q E p hmem; have : (q, p) ∈ contStruct γ := ⟨E, hmem⟩; rw [h] at this; exact this
  · intro h; ext ⟨q, p⟩; simp only [mem_contStruct_iff, Set.mem_empty_iff_false, iff_false,
      not_exists]; exact fun E => h q E p

section ContNames
variable [DecidableEq Cont]
/-- Finite set of all continuation names occurring in `contStruct γ` (keys and targets). -/
def contNames : OgsEnv Var Cont → Finset Cont
  | [] => ∅
  | .val _ _ :: rest => contNames rest
  | .cont q _ p :: rest => insert q (insert p (contNames rest))

/-- Empty environment has no continuation names. -/
@[simp] theorem contNames_nil : contNames ([] : OgsEnv Var Cont) = ∅ := by rfl

/-- Value entries do not contribute to `contNames`. -/
@[simp] theorem contNames_cons_val (x : Var) (V : Val Var) (γ : OgsEnv Var Cont) :
    contNames (EnvEntry.val x V :: γ) = contNames γ := by rfl

/-- Continuation entry `[q ↦ (E, p)]` contributes `q` and `p` to `contNames`. -/
@[simp] theorem contNames_cons_cont (q p : Cont) (E : EvalCtx Var) (γ : OgsEnv Var Cont) :
    contNames (EnvEntry.cont q E p :: γ) = insert q (insert p (contNames γ)) := by rfl

/-- `c ∈ contNames γ` iff `c` occurs on either side of some pair in `contStruct γ`. -/
theorem mem_contNames_iff {γ : OgsEnv Var Cont} {c : Cont} :
    c ∈ contNames γ ↔ ∃ r : Cont, (c, r) ∈ contStruct γ ∨ (r, c) ∈ contStruct γ := by
  induction γ with
  | nil => simp
  | cons e rest ih =>
    cases e with
    | val =>
      simp only [contNames_cons_val, ih, mem_contStruct_iff, List.mem_cons, reduceCtorEq, false_or]
    | cont q E p =>
      simp only [contNames_cons_cont, Finset.mem_insert, ih, mem_contStruct_iff, List.mem_cons,
        EnvEntry.cont.injEq]
      constructor
      · rintro (rfl | rfl | ⟨r, ⟨E', h⟩ | ⟨E', h⟩⟩)
        · exact ⟨p, Or.inl ⟨E, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
        · exact ⟨q, Or.inr ⟨E, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
        · exact ⟨r, Or.inl ⟨E', Or.inr h⟩⟩
        · exact ⟨r, Or.inr ⟨E', Or.inr h⟩⟩
      · rintro ⟨r, ⟨E', ⟨rfl, _, _⟩ | h⟩ | ⟨E', ⟨_, _, rfl⟩ | h⟩⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨r, Or.inl ⟨E', h⟩⟩)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨r, Or.inr ⟨E', h⟩⟩)
end ContNames
end OgsEnv

/-! ### Alternating Operational Game Semantics (AOGS) -/

/-- Configurations of the alternating operational game semantics (AOGS). -/
inductive AogsConf (Var : Type u) (Cont : Type v) : Type (max u v)
  /-- Active configuration $\langle M, p, \gamma, \phi \rangle$. -/
  | active (M : Term Var) (p : Cont) (γ : OgsEnv Var Cont) (φ : Finset (OgsName Var Cont))
  /-- Passive configuration $\langle \gamma, \phi \rangle$. -/
  | passive (γ : OgsEnv Var Cont) (φ : Finset (OgsName Var Cont))
  /-- Initial configuration $\langle [? \mapsto M], \phi \rangle$. -/
  | init (M : Term Var) (φ : Finset (OgsName Var Cont))

namespace AogsConf
variable {Var : Type u} {Cont : Type v}

/-- Name-support $\phi$ of an AOGS configuration. -/
def support : AogsConf Var Cont → Finset (OgsName Var Cont)
  | .active _ _ _ φ => φ | .passive _ φ => φ | .init _ φ => φ

/-- Support of an active AOGS configuration. -/
@[simp] theorem support_active (M p γ φ) :
    (AogsConf.active M p γ φ : AogsConf Var Cont).support = φ := by rfl

/-- Support of a passive AOGS configuration. -/
@[simp] theorem support_passive (γ φ) :
    (AogsConf.passive γ φ : AogsConf Var Cont).support = φ := by rfl

/-- Support of an initial AOGS configuration. -/
@[simp] theorem support_init (M φ) :
    (AogsConf.init M φ : AogsConf Var Cont).support = φ := by rfl

/-- Underlying environment $\gamma$ of an AOGS configuration (`[]` for initial configurations). -/
@[expose] def env : AogsConf Var Cont → OgsEnv Var Cont
  | .active _ _ γ _ => γ | .passive γ _ => γ | .init _ _ => []

/-- Environment of an active AOGS configuration. -/
@[simp] theorem env_active (M p γ φ) :
    (AogsConf.active M p γ φ : AogsConf Var Cont).env = γ := by rfl

/-- Environment of a passive AOGS configuration. -/
@[simp] theorem env_passive (γ φ) :
    (AogsConf.passive γ φ : AogsConf Var Cont).env = γ := by rfl

/-- Environment of an initial AOGS configuration. -/
@[simp] theorem env_init (M φ) :
    (AogsConf.init M φ : AogsConf Var Cont).env = [] := by rfl

/-- Predicate characterizing active AOGS configurations. -/
def IsActive : AogsConf Var Cont → Prop
  | .active _ _ _ _ => True | .passive _ _ => False | .init _ _ => False

/-- Active configurations satisfy `IsActive`. -/
@[simp] theorem isActive_active (M p γ φ) :
    (AogsConf.active M p γ φ : AogsConf Var Cont).IsActive := trivial

/-- Passive configurations are not active. -/
@[simp] theorem not_isActive_passive (γ φ) :
    ¬ (AogsConf.passive γ φ : AogsConf Var Cont).IsActive := id

/-- Initial configurations are not active. -/
@[simp] theorem not_isActive_init (M φ) :
    ¬ (AogsConf.init M φ : AogsConf Var Cont).IsActive := id

/-- Predicate characterizing passive AOGS configurations (including initial configurations). -/
@[expose] def IsPassive : AogsConf Var Cont → Prop
  | .active _ _ _ _ => False | .passive _ _ => True | .init _ _ => True

/-- Active configurations are not passive. -/
@[simp] theorem not_isPassive_active (M p γ φ) :
    ¬ (AogsConf.active M p γ φ : AogsConf Var Cont).IsPassive := id

/-- Passive configurations satisfy `IsPassive`. -/
@[simp] theorem isPassive_passive (γ φ) :
    (AogsConf.passive γ φ : AogsConf Var Cont).IsPassive := trivial

/-- Initial configurations are passive. -/
@[simp] theorem isPassive_init (M φ) :
    (AogsConf.init M φ : AogsConf Var Cont).IsPassive := trivial

/-- An AOGS configuration is active iff it is not passive. -/
theorem isActive_iff_not_isPassive (F : AogsConf Var Cont) : F.IsActive ↔ ¬ F.IsPassive := by
  cases F <;> simp

section PolarityValid
variable [DecidableEq Var] [DecidableEq Cont]

/-- Available continuation names in the support: toplevel (when active) or in `contStruct γ`. -/
@[expose] def availableConts : AogsConf Var Cont → Finset Cont
  | .active _ p γ φ =>
      (insert p (OgsEnv.contNames γ)).filter (fun c => (.inr c : OgsName Var Cont) ∈ φ)
  | .passive γ φ => (OgsEnv.contNames γ).filter (fun c => (.inr c : OgsName Var Cont) ∈ φ)
  | .init _ _ => ∅

/-- Available continuations of an active AOGS configuration. -/
@[simp] theorem availableConts_active (M p γ φ) :
    (AogsConf.active M p γ φ : AogsConf Var Cont).availableConts =
      (insert p (OgsEnv.contNames γ)).filter (fun c => (.inr c : OgsName Var Cont) ∈ φ) := by rfl

/-- Available continuations of a passive AOGS configuration. -/
@[simp] theorem availableConts_passive (γ φ) :
    (AogsConf.passive γ φ : AogsConf Var Cont).availableConts =
      (OgsEnv.contNames γ).filter (fun c => (.inr c : OgsName Var Cont) ∈ φ) := by rfl

/-- Initial AOGS configurations have no available continuation names. -/
@[simp] theorem availableConts_init (M φ) :
    (AogsConf.init M φ : AogsConf Var Cont).availableConts = ∅ := by rfl

/-- Polarity function $\mathcal{L}_{\mathcal{F}}$ of an AOGS configuration: names in
$\mathrm{dom}(\gamma) \cap \phi$ are P-names (`some .P`), available names in
$\phi \setminus \mathrm{dom}(\gamma)$ are O-names (`some .O`), and all others map to `none`. -/
def polarity (F : AogsConf Var Cont) (a : OgsName Var Cont) : Option Polarity :=
  if a ∈ F.support then
    if a ∈ OgsEnv.dom F.env then some .P
    else match a with
      | .inl _ => some .O
      | .inr c => if c ∈ F.availableConts then some .O else none
  else none

/-- Definitional expansion of `AogsConf.polarity`. -/
theorem polarity_def (F : AogsConf Var Cont) (a : OgsName Var Cont) :
    F.polarity a =
      if a ∈ F.support then
        if a ∈ OgsEnv.dom F.env then some .P
        else match a with
          | .inl _ => some .O
          | .inr c => if c ∈ F.availableConts then some .O else none
      else none := by rfl

/-- Names outside the support have polarity `none`. -/
theorem polarity_eq_none_of_notMem_support {F : AogsConf Var Cont} {a : OgsName Var Cont}
    (h : a ∉ F.support) : F.polarity a = none := by simp [polarity_def, h]

/-- Polarity of a name in an initial AOGS configuration. -/
@[simp] theorem polarity_init (M φ a) :
    (AogsConf.init M φ : AogsConf Var Cont).polarity a =
      if a ∈ φ then match a with | .inl _ => some .O | .inr _ => none else none := by
  cases a <;> simp [polarity_def]

/-- Well-formedness (validity) of an AOGS configuration: $\mathrm{dom}(\gamma) \subseteq \phi$,
$\mathrm{fv}(M)$ and (when active) $p$ are O-names, and all names in `e.rhsNames` for $e \in \gamma$
are O-names. -/
@[expose] def IsWellFormed (F : AogsConf Var Cont) : Prop :=
  OgsEnv.dom F.env ⊆ F.support ∧
  (∀ e ∈ F.env, ∀ a ∈ e.rhsNames, F.polarity a = some .O) ∧
  match F with
  | .active M p _ _ => (∀ x ∈ M.fv, F.polarity (.inl x) = some .O) ∧ F.polarity (.inr p) = some .O
  | .passive _ _ => True
  | .init M _ => ∀ x ∈ M.fv, F.polarity (.inl x) = some .O

/-- Well-formedness criterion for an active AOGS configuration. -/
@[simp] theorem isWellFormed_active (M p γ φ) :
    (AogsConf.active M p γ φ : AogsConf Var Cont).IsWellFormed ↔
      OgsEnv.dom γ ⊆ φ ∧
      (∀ e ∈ γ, ∀ a ∈ e.rhsNames, (AogsConf.active M p γ φ).polarity a = some .O) ∧
      (∀ x ∈ M.fv, (AogsConf.active M p γ φ).polarity (.inl x) = some .O) ∧
      (AogsConf.active M p γ φ).polarity (.inr p) = some .O := Iff.rfl

/-- Well-formedness criterion for a passive AOGS configuration. -/
@[simp] theorem isWellFormed_passive (γ φ) :
    (AogsConf.passive γ φ : AogsConf Var Cont).IsWellFormed ↔
      OgsEnv.dom γ ⊆ φ ∧
      ∀ e ∈ γ, ∀ a ∈ e.rhsNames, (AogsConf.passive γ φ).polarity a = some .O := by
  change (OgsEnv.dom γ ⊆ φ ∧
    (∀ e ∈ γ, ∀ a ∈ e.rhsNames, (AogsConf.passive γ φ).polarity a = some .O) ∧ True) ↔ _
  simp

/-- Well-formedness criterion for an initial AOGS configuration: all `x ∈ M.fv` lie in `φ`. -/
@[simp] theorem isWellFormed_init (M φ) :
    (AogsConf.init M φ : AogsConf Var Cont).IsWellFormed ↔
      ∀ x ∈ M.fv, (.inl x : OgsName Var Cont) ∈ φ := by
  change (OgsEnv.dom ([] : OgsEnv Var Cont) ⊆ φ ∧
    (∀ e ∈ ([] : OgsEnv Var Cont), ∀ a ∈ e.rhsNames,
      (AogsConf.init M φ : AogsConf Var Cont).polarity a = some .O) ∧
    ∀ x ∈ M.fv, (AogsConf.init M φ : AogsConf Var Cont).polarity (.inl x) = some .O) ↔ _
  simp

/-- In a well-formed AOGS configuration, the environment domain lies in the support. -/
theorem IsWellFormed.dom_subset {F : AogsConf Var Cont} (h : F.IsWellFormed) :
    OgsEnv.dom F.env ⊆ F.support := h.1

/-- In a well-formed AOGS configuration, every right-hand side name in `F.env` has O-polarity. -/
theorem IsWellFormed.rhs_polarity {F : AogsConf Var Cont} (h : F.IsWellFormed)
    {e : EnvEntry Var Cont} (he : e ∈ F.env) {a : OgsName Var Cont} (ha : a ∈ e.rhsNames) :
    F.polarity a = some .O := h.2.1 e he a ha

end PolarityValid

/-- Singleton AOGS configuration: active with empty environment, or passive with one entry. -/
@[expose] def IsSingleton : AogsConf Var Cont → Prop
  | .active _ _ γ _ => γ = [] | .passive γ _ => γ.length = 1 | .init _ _ => False

/-- Active configuration is singleton iff its environment is empty. -/
@[simp] theorem isSingleton_active (M p γ φ) :
    (AogsConf.active M p γ φ : AogsConf Var Cont).IsSingleton ↔ γ = [] := Iff.rfl

/-- Passive configuration is singleton iff its environment has length `1`. -/
@[simp] theorem isSingleton_passive (γ φ) :
    (AogsConf.passive γ φ : AogsConf Var Cont).IsSingleton ↔ γ.length = 1 := Iff.rfl

/-- Initial AOGS configuration is not singleton. -/
@[simp] theorem not_isSingleton_init (M φ) :
    ¬ (AogsConf.init M φ : AogsConf Var Cont).IsSingleton := id

/-- Strongly passive AOGS configuration: passive with empty continuation structure. -/
def IsStronglyPassive (F : AogsConf Var Cont) : Prop :=
  F.IsPassive ∧ OgsEnv.contStruct F.env = ∅

/-- Definitional expansion of `AogsConf.IsStronglyPassive`. -/
theorem isStronglyPassive_def (F : AogsConf Var Cont) :
    F.IsStronglyPassive = (F.IsPassive ∧ OgsEnv.contStruct F.env = ∅) := by rfl

/-- Active AOGS configuration is not strongly passive. -/
@[simp] theorem not_isStronglyPassive_active (M p γ φ) :
    ¬ (AogsConf.active M p γ φ : AogsConf Var Cont).IsStronglyPassive := by
  simp [isStronglyPassive_def]

/-- Passive AOGS configuration is strongly passive iff its continuation structure is empty. -/
@[simp] theorem isStronglyPassive_passive (γ φ) :
    (AogsConf.passive γ φ : AogsConf Var Cont).IsStronglyPassive ↔ OgsEnv.contStruct γ = ∅ := by
  simp [isStronglyPassive_def]

/-- Initial AOGS configuration is strongly passive. -/
@[simp] theorem isStronglyPassive_init (M φ) :
    (AogsConf.init M φ : AogsConf Var Cont).IsStronglyPassive := by simp [isStronglyPassive_def]

end AogsConf

/-- Six-rule labeled transition relation for alternating operational game semantics (AOGS). -/
inductive AogsStep {Var : Type u} {Cont : Type v}
    [DecidableEq Var] [DecidableEq Cont] [Infinite Var] :
    OgsAction Var Cont → AogsConf Var Cont → AogsConf Var Cont → Prop
  /-- Rule `(Pτ)`: internal call-by-value step of the active term. -/
  | ptau {M N : Term Var} (p : Cont) (γ : OgsEnv Var Cont) (φ : Finset (OgsName Var Cont))
      (hstep : LambdaCalculus.CBV.Step M N) :
      AogsStep .tau (.active M p γ φ) (.active N p γ φ)
  /-- Rule `(PA)`: Player answer returning fresh `x` for value `V` along `p`. -/
  | pa (V : Val Var) (p : Cont) (γ : OgsEnv Var Cont) (φ : Finset (OgsName Var Cont)) (x : Var)
      (hx : (.inl x : OgsName Var Cont) ∉ φ) :
      AogsStep (pa p x) (.active V.toTerm p γ φ) (.passive (.val x V :: γ) (insert (.inl x) φ))
  /-- Rule `(PQ)`: Player question on stuck callback `E[x V]` with fresh `y, q`. -/
  | pq (E : EvalCtx Var) (x : Var) (V : Val Var) (p : Cont) (γ : OgsEnv Var Cont)
      (φ : Finset (OgsName Var Cont)) (y : Var) (q : Cont)
      (hy : (.inl y : OgsName Var Cont) ∉ φ) (hq : (.inr q : OgsName Var Cont) ∉ φ) :
      AogsStep (pq x y q)
        (.active (E.plug (.app (.var x) V.toTerm)) p γ φ)
        (.passive (.cont q E p :: .val y V :: γ) (insert (.inr q) (insert (.inl y) φ)))
  /-- Rule `(OA)`: Opponent answer interrogating and garbage-collecting `[q ↦ (E, p)]`. -/
  | oa {γ γ' : OgsEnv Var Cont} {q p : Cont} {E : EvalCtx Var}
      (φ : Finset (OgsName Var Cont)) (x : Var)
      (hsplit : OgsEnv.SplitCont γ q E p γ') (hx : (.inl x : OgsName Var Cont) ∉ φ) :
      AogsStep (oa q x) (.passive γ φ) (.active (E.plug (.var x)) p γ' (insert (.inl x) φ))
  /-- Rule `(OQ)`: Opponent question interrogating `[x ↦ V]` in `γ`. -/
  | oq {γ : OgsEnv Var Cont} {x : Var} {V : Val Var}
      (φ : Finset (OgsName Var Cont)) (y : Var) (p : Cont)
      (hval : OgsEnv.HasVal γ x V)
      (hy : (.inl y : OgsName Var Cont) ∉ φ) (hp : (.inr p : OgsName Var Cont) ∉ φ) :
      AogsStep (oq x y p) (.passive γ φ)
        (.active (.app V.toTerm (.var y)) p γ (insert (.inr p) (insert (.inl y) φ)))
  /-- Rule `(IOQ)`: initial Opponent question supplying fresh continuation `p`. -/
  | ioq (M : Term Var) (φ : Finset (OgsName Var Cont)) (p : Cont)
      (hp : (.inr p : OgsName Var Cont) ∉ φ) :
      AogsStep (ioq p) (.init M φ) (.active M p [] (insert (.inr p) φ))

section AogsLTS
variable {Var : Type u} {Cont : Type v} [DecidableEq Var] [DecidableEq Cont] [Infinite Var]

/-- Alternating OGS LTS as an action-indexed `SetRel` family. -/
def aogsLTS : OgsAction Var Cont → SetRel (AogsConf Var Cont) (AogsConf Var Cont) :=
  fun μ => {pair | AogsStep μ pair.1 pair.2}

/-- Definitional expansion of `aogsLTS`. -/
theorem aogsLTS_def (μ : OgsAction Var Cont) :
    (aogsLTS μ : SetRel (AogsConf Var Cont) (AogsConf Var Cont)) =
      {pair | AogsStep μ pair.1 pair.2} := by rfl

/-- Membership characterization for `aogsLTS`. -/
@[simp] theorem mem_aogsLTS_iff {μ : OgsAction Var Cont} {F₁ F₂ : AogsConf Var Cont} :
    (F₁, F₂) ∈ aogsLTS μ ↔ AogsStep μ F₁ F₂ := Iff.rfl

/-- Weak bisimilarity on alternating OGS configurations. -/
abbrev AogsWeakBisim : AogsConf Var Cont → AogsConf Var Cont → Prop :=
  SetRel.WeakBisim aogsLTS .tau

/-- Weak trace equivalence on alternating OGS configurations. -/
abbrev AogsTraceEquiv : AogsConf Var Cont → AogsConf Var Cont → Prop :=
  SetRel.WeakTraceEquiv aogsLTS .tau

end AogsLTS

/-! ### Concurrent Operational Game Semantics (COGS) -/

/-- Running terms of concurrent OGS: finite lists of threads `(p, M)`. -/
abbrev RunningTerm (Var : Type u) (Cont : Type v) : Type (max u v) := List (Cont × Term Var)

namespace RunningTerm
variable {Var : Type u} {Cont : Type v}

section Dom
variable [DecidableEq Cont]
/-- Finite domain of continuation names assigned to threads in `A`. -/
def dom (A : RunningTerm Var Cont) : Finset Cont := (A.map Prod.fst).toFinset

/-- Definitional expansion of `RunningTerm.dom`. -/
theorem dom_def (A : RunningTerm Var Cont) : dom A = (A.map Prod.fst).toFinset := by rfl

/-- Empty running term has empty domain. -/
@[simp] theorem dom_nil : dom ([] : RunningTerm Var Cont) = ∅ := by rfl

/-- Consing a thread inserts its continuation name into the domain. -/
@[simp] theorem dom_cons (p : Cont) (M : Term Var) (A : RunningTerm Var Cont) :
    dom ((p, M) :: A) = insert p (dom A) := by simp [dom_def]

/-- Membership characterization for `RunningTerm.dom`. -/
theorem mem_dom_iff {A : RunningTerm Var Cont} {p : Cont} :
    p ∈ dom A ↔ ∃ M : Term Var, (p, M) ∈ A := by simp [dom_def]
end Dom

/-- Order-independent splitting `Split A p M A'`, representing $A = A' \cdot [p \mapsto M]$. -/
inductive Split : RunningTerm Var Cont → Cont → Term Var → RunningTerm Var Cont → Prop
  /-- Split at the head thread. -/
  | here (p : Cont) (M : Term Var) (rest : RunningTerm Var Cont) : Split ((p, M) :: rest) p M rest
  /-- Split inside the tail threads. -/
  | there (e : Cont × Term Var) {A A' : RunningTerm Var Cont} {p : Cont} {M : Term Var} :
      Split A p M A' → Split (e :: A) p M (e :: A')

/-- A split thread belongs to the original running term. -/
theorem Split.mem {A A' : RunningTerm Var Cont} {p : Cont} {M : Term Var}
    (h : Split A p M A') : (p, M) ∈ A := by
  induction h with
  | here => exact List.mem_cons_self
  | there _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Any thread in `A` can be split out. -/
theorem Split.of_mem {A : RunningTerm Var Cont} {p : Cont} {M : Term Var}
    (h : (p, M) ∈ A) : ∃ A', Split A p M A' := by
  induction A with
  | nil => cases h
  | cons e rest ih =>
    cases h with
    | head => exact ⟨rest, .here p M rest⟩
    | tail _ hmem => obtain ⟨A', hsplit⟩ := ih hmem; exact ⟨e :: A', .there e hsplit⟩

/-- Splitting a thread removes its continuation from the domain (up to duplicates). -/
theorem Split.dom_eq [DecidableEq Cont] {A A' : RunningTerm Var Cont} {p : Cont} {M : Term Var}
    (h : Split A p M A') : dom A = insert p (dom A') := by
  induction h with
  | here => simp
  | there e _ ih =>
    cases e with | mk q N => simp only [dom_cons, ih]; exact Finset.insert_comm _ _ _

/-- Splitting a thread decreases the list length by one. -/
theorem Split.length_eq {A A' : RunningTerm Var Cont} {p : Cont} {M : Term Var}
    (h : Split A p M A') : A.length = A'.length + 1 := by
  induction h with | here => rfl | there _ _ ih => simp [ih]

end RunningTerm

/-- Configurations of the concurrent operational game semantics (COGS). -/
inductive CogsConf (Var : Type u) (Cont : Type v) : Type (max u v)
  /-- Running concurrent configuration $\langle A, \gamma, \phi \rangle$. -/
  | run (A : RunningTerm Var Cont) (γ : OgsEnv Var Cont) (φ : Finset (OgsName Var Cont))
  /-- Initial concurrent configuration $\langle [? \mapsto M], \phi \rangle$. -/
  | init (M : Term Var) (φ : Finset (OgsName Var Cont))

namespace CogsConf
variable {Var : Type u} {Cont : Type v}

/-- Canonical embedding of AOGS configurations into COGS configurations. -/
@[expose] def ofAogs : AogsConf Var Cont → CogsConf Var Cont
  | .active M p γ φ => .run [(p, M)] γ φ | .passive γ φ => .run [] γ φ | .init M φ => .init M φ

/-- Embedding of an active AOGS configuration into COGS. -/
@[simp] theorem ofAogs_active (M : Term Var) (p : Cont) (γ : OgsEnv Var Cont)
    (φ : Finset (OgsName Var Cont)) :
    ofAogs (AogsConf.active M p γ φ) = .run [(p, M)] γ φ := by rfl

/-- Embedding of a passive AOGS configuration into COGS. -/
@[simp] theorem ofAogs_passive (γ : OgsEnv Var Cont) (φ : Finset (OgsName Var Cont)) :
    ofAogs (AogsConf.passive γ φ) = .run [] γ φ := by rfl

/-- Embedding of an initial AOGS configuration into COGS. -/
@[simp] theorem ofAogs_init (M : Term Var) (φ : Finset (OgsName Var Cont)) :
    ofAogs (AogsConf.init M φ : AogsConf Var Cont) = .init M φ := by rfl

/-- The canonical embedding `CogsConf.ofAogs` is injective. -/
theorem ofAogs_injective : Function.Injective (@ofAogs Var Cont) := by
  intro F₁ F₂ h
  cases F₁ <;> cases F₂ <;> simp only [ofAogs_active, ofAogs_passive, ofAogs_init] at h <;>
    cases h <;> rfl

/-- Name-support $\phi$ of a concurrent OGS configuration. -/
def support : CogsConf Var Cont → Finset (OgsName Var Cont)
  | .run _ _ φ => φ | .init _ φ => φ

/-- Support of a running COGS configuration. -/
@[simp] theorem support_run (A : RunningTerm Var Cont) (γ : OgsEnv Var Cont)
    (φ : Finset (OgsName Var Cont)) : (CogsConf.run A γ φ).support = φ := by rfl

/-- Support of an initial COGS configuration. -/
@[simp] theorem support_init (M : Term Var) (φ : Finset (OgsName Var Cont)) :
    (CogsConf.init M φ : CogsConf Var Cont).support = φ := by rfl

/-- `CogsConf.ofAogs` preserves name-support. -/
@[simp] theorem support_ofAogs (F : AogsConf Var Cont) : (ofAogs F).support = F.support := by
  cases F <;> rfl

section Polarity
variable [DecidableEq Var] [DecidableEq Cont]

/-- Available continuation names in the support: those in `RunningTerm.dom A` or `contNames γ`. -/
@[expose] def availableConts : CogsConf Var Cont → Finset Cont
  | .run A γ φ =>
      (RunningTerm.dom A ∪ OgsEnv.contNames γ).filter (fun c => (.inr c : OgsName Var Cont) ∈ φ)
  | .init _ _ => ∅

/-- Available continuations of a running COGS configuration. -/
@[simp] theorem availableConts_run (A : RunningTerm Var Cont) (γ : OgsEnv Var Cont)
    (φ : Finset (OgsName Var Cont)) :
    (CogsConf.run A γ φ).availableConts =
      (RunningTerm.dom A ∪ OgsEnv.contNames γ).filter
        (fun c => (.inr c : OgsName Var Cont) ∈ φ) := by rfl

/-- Initial COGS configurations have no available continuation names. -/
@[simp] theorem availableConts_init (M : Term Var) (φ : Finset (OgsName Var Cont)) :
    (CogsConf.init M φ : CogsConf Var Cont).availableConts = ∅ := by rfl

/-- `CogsConf.ofAogs` preserves available continuation names. -/
@[simp] theorem availableConts_ofAogs (F : AogsConf Var Cont) :
    (ofAogs F).availableConts = F.availableConts := by
  cases F <;> simp

/-- Polarity function of a COGS configuration: names in the support belonging to `OgsEnv.dom γ`
or `RunningTerm.dom A` are P-names (`some .P`); remaining available names are O-names. -/
def polarity : CogsConf Var Cont → OgsName Var Cont → Option Polarity
  | .run A γ φ, a =>
      if a ∈ φ then
        if a ∈ OgsEnv.dom γ ∨ a ∈ (RunningTerm.dom A).image Sum.inr then some .P
        else match a with
          | .inl _ => some .O
          | .inr c => if c ∈ OgsEnv.contNames γ then some .O else none
      else none
  | .init _ φ, a =>
      if a ∈ φ then match a with | .inl _ => some .O | .inr _ => none else none

/-- Polarity of a name in a running COGS configuration. -/
@[simp] theorem polarity_run (A : RunningTerm Var Cont) (γ : OgsEnv Var Cont)
    (φ : Finset (OgsName Var Cont)) (a : OgsName Var Cont) :
    (CogsConf.run A γ φ).polarity a =
      if a ∈ φ then
        if a ∈ OgsEnv.dom γ ∨ a ∈ (RunningTerm.dom A).image Sum.inr then some .P
        else match a with
          | .inl _ => some .O
          | .inr c => if c ∈ OgsEnv.contNames γ then some .O else none
      else none := by rfl

/-- Polarity of a name in an initial COGS configuration. -/
@[simp] theorem polarity_init (M : Term Var) (φ : Finset (OgsName Var Cont))
    (a : OgsName Var Cont) :
    (CogsConf.init M φ : CogsConf Var Cont).polarity a =
      if a ∈ φ then match a with | .inl _ => some .O | .inr _ => none else none := by rfl

end Polarity

/-- Singleton COGS configuration: `A.length + γ.length = 1`. -/
@[expose] def IsSingleton : CogsConf Var Cont → Prop
  | .run A γ _ => A.length + γ.length = 1 | .init _ _ => False

/-- Running COGS configuration is singleton iff `A.length + γ.length = 1`. -/
@[simp] theorem isSingleton_run (A : RunningTerm Var Cont) (γ : OgsEnv Var Cont)
    (φ : Finset (OgsName Var Cont)) :
    (CogsConf.run A γ φ).IsSingleton ↔ A.length + γ.length = 1 := Iff.rfl

/-- Initial COGS configuration is not singleton. -/
@[simp] theorem not_isSingleton_init (M : Term Var) (φ : Finset (OgsName Var Cont)) :
    ¬ (CogsConf.init M φ : CogsConf Var Cont).IsSingleton := id

/-- `CogsConf.ofAogs` reflects and preserves singleton configurations. -/
@[simp] theorem isSingleton_ofAogs (F : AogsConf Var Cont) :
    (ofAogs F).IsSingleton ↔ F.IsSingleton := by
  cases F with | active => simp [List.length_eq_zero_iff] | passive => simp | init => simp

/-- Strongly passive COGS configuration: empty running term and empty continuation structure. -/
def IsStronglyPassive : CogsConf Var Cont → Prop
  | .run A γ _ => A = [] ∧ OgsEnv.contStruct γ = ∅ | .init _ _ => True

/-- Strong passivity criterion for a running COGS configuration. -/
@[simp] theorem isStronglyPassive_run (A : RunningTerm Var Cont) (γ : OgsEnv Var Cont)
    (φ : Finset (OgsName Var Cont)) :
    (CogsConf.run A γ φ).IsStronglyPassive ↔ A = [] ∧ OgsEnv.contStruct γ = ∅ := Iff.rfl

/-- Initial COGS configuration is strongly passive. -/
@[simp] theorem isStronglyPassive_init (M : Term Var) (φ : Finset (OgsName Var Cont)) :
    (CogsConf.init M φ : CogsConf Var Cont).IsStronglyPassive := trivial

/-- `CogsConf.ofAogs` reflects and preserves strong passivity. -/
@[simp] theorem isStronglyPassive_ofAogs (F : AogsConf Var Cont) :
    (ofAogs F).IsStronglyPassive ↔ F.IsStronglyPassive := by cases F <;> simp

end CogsConf

/-- Six-rule labeled transition relation for concurrent operational game semantics (COGS). -/
inductive CogsStep {Var : Type u} {Cont : Type v}
    [DecidableEq Var] [DecidableEq Cont] [Infinite Var] :
    OgsAction Var Cont → CogsConf Var Cont → CogsConf Var Cont → Prop
  /-- Rule `(Pτ)`: internal call-by-value step of one thread in `A`. -/
  | ptau {A A' : RunningTerm Var Cont} {p : Cont} {M N : Term Var}
      (γ : OgsEnv Var Cont) (φ : Finset (OgsName Var Cont))
      (hA : RunningTerm.Split A p M A') (hstep : LambdaCalculus.CBV.Step M N) :
      CogsStep .tau (.run A γ φ) (.run ((p, N) :: A') γ φ)
  /-- Rule `(PA)`: Player answer from value thread `[p ↦ V]` with fresh `x`. -/
  | pa {A A' : RunningTerm Var Cont} {p : Cont} {V : Val Var}
      (γ : OgsEnv Var Cont) (φ : Finset (OgsName Var Cont)) (x : Var)
      (hA : RunningTerm.Split A p V.toTerm A') (hx : (.inl x : OgsName Var Cont) ∉ φ) :
      CogsStep (pa p x) (.run A γ φ) (.run A' (.val x V :: γ) (insert (.inl x) φ))
  /-- Rule `(PQ)`: Player question from callback thread `[p ↦ E[x V]]` with fresh `y, q`. -/
  | pq {A A' : RunningTerm Var Cont} {p : Cont} {E : EvalCtx Var} {x : Var} {V : Val Var}
      (γ : OgsEnv Var Cont) (φ : Finset (OgsName Var Cont)) (y : Var) (q : Cont)
      (hA : RunningTerm.Split A p (E.plug (.app (.var x) V.toTerm)) A')
      (hy : (.inl y : OgsName Var Cont) ∉ φ) (hq : (.inr q : OgsName Var Cont) ∉ φ) :
      CogsStep (pq x y q) (.run A γ φ)
        (.run A' (.cont q E p :: .val y V :: γ) (insert (.inr q) (insert (.inl y) φ)))
  /-- Rule `(OA)`: Opponent answer interrogating and garbage-collecting `[q ↦ (E, p)]`. -/
  | oa (A : RunningTerm Var Cont) {γ γ' : OgsEnv Var Cont} {q p : Cont} {E : EvalCtx Var}
      (φ : Finset (OgsName Var Cont)) (x : Var)
      (hsplit : OgsEnv.SplitCont γ q E p γ') (hx : (.inl x : OgsName Var Cont) ∉ φ) :
      CogsStep (oa q x) (.run A γ φ) (.run ((p, E.plug (.var x)) :: A) γ' (insert (.inl x) φ))
  /-- Rule `(OQ)`: Opponent question interrogating `[x ↦ V]` in `γ`, spawning `[p ↦ V y]`. -/
  | oq (A : RunningTerm Var Cont) {γ : OgsEnv Var Cont} {x : Var} {V : Val Var}
      (φ : Finset (OgsName Var Cont)) (y : Var) (p : Cont)
      (hval : OgsEnv.HasVal γ x V)
      (hy : (.inl y : OgsName Var Cont) ∉ φ) (hp : (.inr p : OgsName Var Cont) ∉ φ) :
      CogsStep (oq x y p) (.run A γ φ)
        (.run ((p, .app V.toTerm (.var y)) :: A) γ (insert (.inr p) (insert (.inl y) φ)))
  /-- Rule `(IOQ)`: initial Opponent question supplying fresh continuation `p`. -/
  | ioq (M : Term Var) (φ : Finset (OgsName Var Cont)) (p : Cont)
      (hp : (.inr p : OgsName Var Cont) ∉ φ) :
      CogsStep (ioq p) (.init M φ) (.run [(p, M)] [] (insert (.inr p) φ))

section CogsLTS
variable {Var : Type u} {Cont : Type v} [DecidableEq Var] [DecidableEq Cont] [Infinite Var]

/-- Concurrent OGS LTS as an action-indexed `SetRel` family. -/
def cogsLTS : OgsAction Var Cont → SetRel (CogsConf Var Cont) (CogsConf Var Cont) :=
  fun μ => {pair | CogsStep μ pair.1 pair.2}

/-- Definitional expansion of `cogsLTS`. -/
theorem cogsLTS_def (μ : OgsAction Var Cont) :
    (cogsLTS μ : SetRel (CogsConf Var Cont) (CogsConf Var Cont)) =
      {pair | CogsStep μ pair.1 pair.2} := by rfl

/-- Membership characterization for `cogsLTS`. -/
@[simp] theorem mem_cogsLTS_iff {μ : OgsAction Var Cont} {F₁ F₂ : CogsConf Var Cont} :
    (F₁, F₂) ∈ cogsLTS μ ↔ CogsStep μ F₁ F₂ := Iff.rfl

/-- Weak bisimilarity on concurrent OGS configurations. -/
abbrev CogsWeakBisim : CogsConf Var Cont → CogsConf Var Cont → Prop :=
  SetRel.WeakBisim cogsLTS .tau

/-- Weak trace equivalence on concurrent OGS configurations. -/
abbrev CogsTraceEquiv : CogsConf Var Cont → CogsConf Var Cont → Prop :=
  SetRel.WeakTraceEquiv cogsLTS .tau

end CogsLTS

/-! ### Structural Properties of AOGS and COGS Transitions -/

section Structural
variable {Var : Type u} {Cont : Type v} [DecidableEq Var] [DecidableEq Cont] [Infinite Var]

/-- Every alternating OGS step lifts to a concurrent OGS step along `CogsConf.ofAogs`. -/
theorem AogsStep.ofAogs_toCogs {μ : OgsAction Var Cont} {F₁ F₂ : AogsConf Var Cont}
    (h : AogsStep μ F₁ F₂) : CogsStep μ (CogsConf.ofAogs F₁) (CogsConf.ofAogs F₂) := by
  cases h with
  | ptau p γ φ hstep => exact .ptau γ φ (.here p _ []) hstep
  | pa V p γ φ x hx => exact .pa γ φ x (.here p _ []) hx
  | pq E x V p γ φ y q hy hq => exact .pq γ φ y q (.here p _ []) hy hq
  | oa φ x hsplit hx => exact .oa [] φ x hsplit hx
  | oq φ y p hval hy hp => exact .oq [] φ y p hval hy hp
  | ioq M φ p hp => exact .ioq M φ p hp

/-- An alternating OGS step augments the support by the bound names of the action. -/
theorem AogsStep.support_eq {μ : OgsAction Var Cont} {F₁ F₂ : AogsConf Var Cont}
    (h : AogsStep μ F₁ F₂) : F₂.support = F₁.support ∪ μ.bn.toFinset := by
  cases h <;> ext a <;> simp [or_comm, or_left_comm, or_assoc]

/-- Name-support grows monotonically along alternating OGS transitions. -/
theorem AogsStep.support_subset {μ : OgsAction Var Cont} {F₁ F₂ : AogsConf Var Cont}
    (h : AogsStep μ F₁ F₂) : F₁.support ⊆ F₂.support := by
  rw [h.support_eq]; exact Finset.subset_union_left

/-- Every bound name introduced by an alternating OGS step is fresh for the source support. -/
theorem AogsStep.bn_disjoint_support {μ : OgsAction Var Cont} {F₁ F₂ : AogsConf Var Cont}
    (h : AogsStep μ F₁ F₂) {b : OgsName Var Cont} (hb : b ∈ μ.bn) : b ∉ F₁.support := by
  cases h <;>
    simp only [pa_def, oa_def, pq_def, oq_def, ioq_def, InternalPi.Action.bn_tau,
      InternalPi.Action.bn_bout, InternalPi.Action.bn_inp, InternalPi.Action.bn_abs,
      List.mem_cons, List.not_mem_nil, or_false] at hb
  · subst hb; assumption
  · rcases hb with rfl | rfl <;> assumption
  · subst hb; assumption
  · rcases hb with rfl | rfl <;> assumption
  · subst hb; assumption

/-- Silent alternating OGS transitions stay within active configurations. -/
theorem AogsStep.tau_active {F₁ F₂ : AogsConf Var Cont} (h : AogsStep .tau F₁ F₂) :
    F₁.IsActive ∧ F₂.IsActive := by cases h; exact ⟨trivial, trivial⟩

/-- Visible alternating OGS transitions are bipartite between active (output) and passive
(input or initial-question) configurations. -/
theorem AogsStep.alternating {μ : OgsAction Var Cont} {F₁ F₂ : AogsConf Var Cont}
    (h : AogsStep μ F₁ F₂) (hvis : μ.isVisible) :
    (F₁.IsActive → F₂.IsPassive ∧ μ.isOutput) ∧
    (F₁.IsPassive → F₂.IsActive ∧ (μ.isInput ∨ ∃ p : Cont, μ = OperationalCBV.ioq p)) := by
  cases h with
  | ptau => exact absurd hvis InternalPi.Action.isVisible_tau
  | pa => exact ⟨fun _ => ⟨trivial, by simp⟩, fun hp => hp.elim⟩
  | pq => exact ⟨fun _ => ⟨trivial, by simp⟩, fun hp => hp.elim⟩
  | oa => exact ⟨fun ha => ha.elim, fun _ => ⟨trivial, Or.inl (by simp)⟩⟩
  | oq => exact ⟨fun ha => ha.elim, fun _ => ⟨trivial, Or.inl (by simp)⟩⟩
  | ioq _ _ p _ => exact ⟨fun ha => ha.elim, fun _ => ⟨trivial, Or.inr ⟨p, rfl⟩⟩⟩

/-- Silent transitions in alternating OGS are deterministic. -/
theorem AogsStep.tau_deterministic {F F₁ F₂ : AogsConf Var Cont}
    (h₁ : AogsStep .tau F F₁) (h₂ : AogsStep .tau F F₂) : F₁ = F₂ := by
  cases h₁ with | ptau p γ φ hs₁ => cases h₂ with | ptau _ _ _ hs₂ => rw [hs₁.deterministic hs₂]

/-- An active AOGS configuration whose term steps cannot perform a visible action. -/
theorem AogsStep.no_visible_of_step {M N : Term Var} {p : Cont} {γ : OgsEnv Var Cont}
    {φ : Finset (OgsName Var Cont)} {μ : OgsAction Var Cont} {F' : AogsConf Var Cont}
    (hstep : LambdaCalculus.CBV.Step M N) (h : AogsStep μ (.active M p γ φ) F') : μ = .tau := by
  cases h with
  | ptau => rfl
  | pa V => exact absurd (Term.isVal_toTerm V) hstep.not_isVal
  | pq E x V => exact absurd ((Term.isStuck_def _).mpr ⟨E, x, V, rfl⟩) hstep.not_isStuck

/-- A concurrent OGS step augments the support by the bound names of the action. -/
theorem CogsStep.support_eq {μ : OgsAction Var Cont} {F₁ F₂ : CogsConf Var Cont}
    (h : CogsStep μ F₁ F₂) : F₂.support = F₁.support ∪ μ.bn.toFinset := by
  cases h <;> ext a <;> simp [or_comm, or_left_comm, or_assoc]

/-- Name-support grows monotonically along concurrent OGS transitions. -/
theorem CogsStep.support_subset {μ : OgsAction Var Cont} {F₁ F₂ : CogsConf Var Cont}
    (h : CogsStep μ F₁ F₂) : F₁.support ⊆ F₂.support := by
  rw [h.support_eq]; exact Finset.subset_union_left

/-- Every bound name introduced by a concurrent OGS step is fresh for the source support. -/
theorem CogsStep.bn_disjoint_support {μ : OgsAction Var Cont} {F₁ F₂ : CogsConf Var Cont}
    (h : CogsStep μ F₁ F₂) {b : OgsName Var Cont} (hb : b ∈ μ.bn) : b ∉ F₁.support := by
  cases h <;>
    simp only [pa_def, oa_def, pq_def, oq_def, ioq_def, InternalPi.Action.bn_tau,
      InternalPi.Action.bn_bout, InternalPi.Action.bn_inp, InternalPi.Action.bn_abs,
      List.mem_cons, List.not_mem_nil, or_false] at hb
  · subst hb; assumption
  · rcases hb with rfl | rfl <;> assumption
  · subst hb; assumption
  · rcases hb with rfl | rfl <;> assumption
  · subst hb; assumption

end Structural

/-! ### Canonical Convergent and Divergent Witnesses -/

private theorem tauStar_eq_of_only_loop {A X : Type*} {τ : A} {T : A → SetRel X X}
    {x y : X} (hloop : ∀ z, (x, z) ∈ T τ → z = x) (h : (x, y) ∈ SetRel.tauStar T τ) :
    y = x := by
  obtain ⟨n, hn⟩ := SetRel.mem_tauStar_iff_exists_tauSteps.mp h
  induction n with
  | zero => rw [SetRel.tauSteps_zero] at hn; exact hn.symm
  | succ _ ih =>
    obtain ⟨z, hs, hr⟩ := SetRel.mem_tauSteps_succ_iff.mp hn
    rw [hloop z hs] at hr; exact ih hr

private theorem not_hasWeakTrace_pair {A X : Type*} {τ a b : A} {T : A → SetRel X X}
    {x₀ x₁ : X} (ha : a ≠ τ) (hb : b ≠ τ)
    (hτ₀ : ∀ z, (x₀, z) ∈ T τ → z = x₀)
    (hstep₁ : ∀ z, (x₀, z) ∈ T a → z = x₁)
    (hloop₁ : ∀ μ z, (x₁, z) ∈ T μ → μ = τ ∧ z = x₁) :
    ¬ SetRel.HasWeakTrace T τ x₀ [a, b] := by
  rw [SetRel.hasWeakTrace_iff]
  rintro ⟨F, htrace⟩
  rcases SetRel.mem_weakWordStep_cons_iff.mp htrace with ⟨F₁, F₂, hτ₁, hopt, hrest⟩
  have hF₁ := tauStar_eq_of_only_loop hτ₀ hτ₁
  subst hF₁
  rcases hopt with hs₁ | ⟨habs, _⟩
  · have hF₂ := hstep₁ F₂ hs₁
    subst hF₂
    rw [SetRel.weakWordStep_singleton, SetRel.mem_weakStep_of_ne hb] at hrest
    rcases hrest with ⟨G₁, _, hτ₂, hsb, _⟩
    have hG₁ := tauStar_eq_of_only_loop (fun z hz => (hloop₁ τ z hz).2) hτ₂
    subst hG₁
    exact hb (hloop₁ b _ hsb).1
  · exact ha habs

section Witnesses
variable {Var : Type u} {Cont : Type v} [DecidableEq Var] [DecidableEq Cont] [Infinite Var]

/-- The initial configuration of `idTerm x` performs `ioq p` followed by `pa p y`. -/
theorem aogs_idTerm_ioq_pa (x y : Var) (p : Cont) :
    AogsStep (ioq p) (.init (idTerm x) ∅) (.active (idTerm x) p [] {.inr p}) ∧
    AogsStep (pa p y) (.active (idTerm x) p [] {.inr p})
      (.passive [.val y (.lam x (.var x))] (insert (.inl y) {.inr p})) := by
  refine ⟨by simpa using AogsStep.ioq (idTerm x) (∅ : Finset (OgsName Var Cont)) p (by simp), ?_⟩
  simpa [idTerm_def] using AogsStep.pa (.lam x (.var x)) p ([] : OgsEnv Var Cont)
    ({.inr p} : Finset (OgsName Var Cont)) y (by simp)

/-- The identity term exhibits the visible weak trace `[ioq p, pa p y]` in AOGS. -/
theorem aogs_idTerm_hasWeakTrace (x y : Var) (p : Cont) :
    SetRel.HasWeakTrace aogsLTS .tau (.init (idTerm x) ∅) [ioq p, pa p y] := by
  obtain ⟨h₁, h₂⟩ := aogs_idTerm_ioq_pa x y p
  rw [SetRel.hasWeakTrace_iff]
  refine ⟨.passive [.val y (.lam x (.var x))] (insert (.inl y) {.inr p}), ?_⟩
  rw [SetRel.mem_weakWordStep_cons_iff]
  refine ⟨.init (idTerm x) ∅, .active (idTerm x) p [] {.inr p},
    Relation.ReflTransGen.refl, Or.inl (mem_aogsLTS_iff.mpr h₁), ?_⟩
  rw [SetRel.weakWordStep_singleton]
  exact SetRel.mem_weakStep_of_step InternalPi.Action.tau (mem_aogsLTS_iff.mpr h₂)

/-- Every AOGS transition from the active configuration of `omega x` is a silent self-loop. -/
theorem aogs_omega_only_tau (x : Var) (p : Cont) {μ : OgsAction Var Cont}
    {F' : AogsConf Var Cont} (h : AogsStep μ (.active (omega x) p [] {.inr p}) F') :
    μ = .tau ∧ F' = .active (omega x) p [] {.inr p} := by
  have hμ : μ = .tau := h.no_visible_of_step (omega_step x)
  subst hμ; exact ⟨rfl, h.tau_deterministic (.ptau p [] {.inr p} (omega_step x))⟩

/-- The active configuration of `omega x` diverges silently in AOGS. -/
theorem aogs_omega_diverges (x : Var) (p : Cont) :
    SetRel.Diverges aogsLTS .tau (.active (omega x) p [] {.inr p}) :=
  SetRel.Diverges.of_tauLoop (mem_aogsLTS_iff.mpr (.ptau p [] {.inr p} (omega_step x)))

/-- `omega x` cannot perform the visible weak trace `[ioq p, pa p y]` in AOGS. -/
theorem aogs_omega_not_hasWeakTrace_pa (x y : Var) (p : Cont) :
    ¬ SetRel.HasWeakTrace aogsLTS .tau (.init (omega x) ∅) [ioq p, pa p y] :=
  not_hasWeakTrace_pair (x₁ := AogsConf.active (omega x) p [] {.inr p}) (by simp) (by simp)
    (fun _ hz => by cases (mem_aogsLTS_iff.mp hz))
    (fun _ hz => by cases (mem_aogsLTS_iff.mp hz); simp)
    (fun _ _ hz => aogs_omega_only_tau x p (mem_aogsLTS_iff.mp hz))

/-- `idTerm x` and `omega x` are not weakly trace equivalent in AOGS. -/
theorem not_aogsTraceEquiv_idTerm_omega (x y : Var) (p : Cont) :
    ¬ AogsTraceEquiv (.init (idTerm x) ∅) (.init (omega x) ∅ : AogsConf Var Cont) := by
  intro heq
  have hvis : ∀ a ∈ ([ioq p, pa p y] : List (OgsAction Var Cont)), a ≠ .tau := by
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp
  exact aogs_omega_not_hasWeakTrace_pa x y p
    (((SetRel.weakTraceEquiv_iff.mp heq) [ioq p, pa p y] hvis).mp (aogs_idTerm_hasWeakTrace x y p))

/-- `idTerm x` and `omega x` are not weakly bisimilar in AOGS. -/
theorem not_aogsWeakBisim_idTerm_omega (x y : Var) (p : Cont) :
    ¬ AogsWeakBisim (.init (idTerm x) ∅) (.init (omega x) ∅ : AogsConf Var Cont) :=
  fun h => not_aogsTraceEquiv_idTerm_omega x y p h.weakTraceEquiv

private theorem cogs_omega_only_tau (x : Var) (p : Cont) {μ : OgsAction Var Cont}
    {F' : CogsConf Var Cont} (h : CogsStep μ (.run [(p, omega x)] [] {.inr p}) F') :
    μ = .tau ∧ F' = .run [(p, omega x)] [] {.inr p} := by
  cases h with
  | ptau _ _ hA hstep =>
    cases hA with
    | here => exact ⟨rfl, by rw [hstep.deterministic (omega_step x)]⟩
    | there _ hA' => cases hA'
  | pa _ _ _ hA _ =>
    have hmem := hA.mem; simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    exact absurd (by rw [← hmem.2]; exact Term.isVal_toTerm _) (omega_step x).not_isVal
  | pq _ _ _ _ hA _ _ =>
    have hmem := hA.mem; simp only [List.mem_singleton, Prod.mk.injEq] at hmem
    exact absurd ((Term.isStuck_def _).mpr ⟨_, _, _, hmem.2.symm⟩) (omega_step x).not_isStuck
  | oa _ _ _ hsplit _ => cases hsplit
  | oq _ _ _ _ hval _ _ => cases hval

/-- `idTerm x` and `omega x` are not weakly trace equivalent in COGS. -/
theorem not_cogsTraceEquiv_idTerm_omega (x y : Var) (p : Cont) :
    ¬ CogsTraceEquiv (.init (idTerm x) ∅) (.init (omega x) ∅ : CogsConf Var Cont) := by
  intro heq
  obtain ⟨h₁, h₂⟩ := aogs_idTerm_ioq_pa x y p
  have hc₁ : CogsStep (ioq p) (.init (idTerm x) ∅)
      (CogsConf.ofAogs (.active (idTerm x) p [] {.inr p})) := h₁.ofAogs_toCogs
  have hid : SetRel.HasWeakTrace cogsLTS .tau (.init (idTerm x) ∅) [ioq p, pa p y] := by
    rw [SetRel.hasWeakTrace_iff]
    refine ⟨CogsConf.ofAogs (.passive [.val y (.lam x (.var x))] (insert (.inl y) {.inr p})), ?_⟩
    rw [SetRel.mem_weakWordStep_cons_iff]
    refine ⟨.init (idTerm x) ∅, CogsConf.ofAogs (.active (idTerm x) p [] {.inr p}),
      Relation.ReflTransGen.refl, Or.inl (mem_cogsLTS_iff.mpr hc₁), ?_⟩
    rw [SetRel.weakWordStep_singleton]
    exact SetRel.mem_weakStep_of_step InternalPi.Action.tau
      (mem_cogsLTS_iff.mpr h₂.ofAogs_toCogs)
  have hvis : ∀ a ∈ ([ioq p, pa p y] : List (OgsAction Var Cont)), a ≠ .tau := by
    intro a ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> simp
  have hω := ((SetRel.weakTraceEquiv_iff.mp heq) [ioq p, pa p y] hvis).mp hid
  exact not_hasWeakTrace_pair (x₁ := CogsConf.run [(p, omega x)] [] {.inr p}) (by simp) (by simp)
    (fun _ hz => by cases (mem_cogsLTS_iff.mp hz))
    (fun _ hz => by cases (mem_cogsLTS_iff.mp hz); simp)
    (fun _ _ hz => cogs_omega_only_tau x p (mem_cogsLTS_iff.mp hz)) hω

/-- `idTerm x` and `omega x` are not weakly bisimilar in COGS. -/
theorem not_cogsWeakBisim_idTerm_omega (x y : Var) (p : Cont) :
    ¬ CogsWeakBisim (.init (idTerm x) ∅) (.init (omega x) ∅ : CogsConf Var Cont) :=
  fun h => not_cogsTraceEquiv_idTerm_omega x y p h.weakTraceEquiv

end Witnesses

end PaperLib.GameSemantics.OperationalCBV
