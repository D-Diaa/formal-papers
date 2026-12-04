module

public import PaperLib.Logic.Modal.FirstOrderModal.Syntax

/-!
# Modal Description Logic $\mathsf{S5}_{\mathcal{ALC}^u}$: Syntax, Closures, and Ontologies

This module defines the syntax of the modal description logic $\mathsf{S5}_{\mathcal{ALC}^u}$
over arbitrary universe-polymorphic concept-name and role-name types `C R : Type u` under
standard Lean axioms:
- Primitive inductive concepts `ALCS.Concept` and derived connectives (`bot`, `or`, `imp`, `iff`,
  `forallRole`, `forallUniv`, `box`, `conjList`, `disjList`, `finsetConj`, `finsetDisj`).
- Atomic signatures over `C ⊕ R` (`sigSet`, `sig`), concept/role projections (`conceptNameSet`,
  `roleNameSet`, `conceptNames`, `roleNames`), and functorial renaming `mapNames`.
- Single negation `singleNeg`, structural subconcepts `subformulas`, single-negation closure
  `singleNegClosure`, subclosure `subClosure`, closure cardinality `closureSize`,
  quantifier/modal subclosures `subExistsUnivClosure` and `subDiaClosure`, and modal nesting
  depth `modalDepth`.
- Concept inclusions `ALCS.ConceptInclusion`, finite ontologies `ALCS.Ontology` with
  internalized concept `Ontology.toConcept`, and syntactic bridges `ofFOM` and `toFOM` with
  `FirstOrderModal.Formula`.

## Main declarations

- `ALCS.Concept`, `ALCS.Concept.bot`, `ALCS.Concept.or`, `ALCS.Concept.imp`, `ALCS.Concept.iff`,
  `ALCS.Concept.forallRole`, `ALCS.Concept.forallUniv`, `ALCS.Concept.box`,
  `ALCS.Concept.conjList`, `ALCS.Concept.disjList`, `ALCS.Concept.finsetConj`,
  `ALCS.Concept.finsetDisj`: primitive and derived $\mathsf{S5}_{\mathcal{ALC}^u}$ concepts.
- `ALCS.Concept.sigSet`, `ALCS.Concept.sig`, `ALCS.Concept.conceptNameSet`,
  `ALCS.Concept.roleNameSet`, `ALCS.Concept.conceptNames`, `ALCS.Concept.roleNames`,
  `ALCS.Concept.mapNames`: signatures and functorial renaming.
- `ALCS.Concept.singleNeg`, `ALCS.Concept.subformulas`, `ALCS.Concept.singleNegClosure`,
  `ALCS.Concept.subClosure`, `ALCS.Concept.closureSize`, `ALCS.Concept.IsExistsUniv`,
  `ALCS.Concept.subExistsUnivClosure`, `ALCS.Concept.IsDia`, `ALCS.Concept.subDiaClosure`,
  `ALCS.Concept.modalDepth`: subformula closures and modal depth.
- `ALCS.ConceptInclusion`, `ALCS.Ontology`, `ALCS.Ontology.toConcept`, `ALCS.Concept.ofFOM`,
  `ALCS.Concept.toFOM`: concept inclusions, finite ontologies, and $\mathsf{FOM}^1$ bridges.
-/

@[expose] public section

universe u v w

namespace ALCS

/-- Concepts of the modal description logic $\mathsf{S5}_{\mathcal{ALC}^u}$ over concept-name
type `C : Type u` and role-name type `R : Type u`. -/
inductive Concept (C R : Type u) : Type u where
  /-- Concept name $A$ for $A : C$. -/
  | atom (a : C) : Concept C R
  /-- Top concept $\top$. -/
  | top : Concept C R
  /-- Concept conjunction $C \sqcap D$. -/
  | and (c d : Concept C R) : Concept C R
  /-- Concept negation $\neg C$. -/
  | neg (c : Concept C R) : Concept C R
  /-- Existential role restriction $\exists r. C$ for $r : R$. -/
  | existsRole (r : R) (c : Concept C R) : Concept C R
  /-- Existential universal-role restriction $\exists U. C$. -/
  | existsUniv (c : Concept C R) : Concept C R
  /-- Modal possibility $\Diamond C$. -/
  | dia (c : Concept C R) : Concept C R
  deriving DecidableEq, Repr

namespace Concept

section Connectives

variable {C R : Type u}

/-- Default concept $\top$. -/
instance instInhabited : Inhabited (Concept C R) := ⟨.top⟩

/-- Every concept type `Concept C R` is nontrivial ($\top \ne \neg \top$). -/
instance instNontrivial : Nontrivial (Concept C R) := ⟨⟨.top, .neg .top, nofun⟩⟩

/-- Derived bottom concept $\bot \coloneqq \neg \top$. -/
def bot : Concept C R := .neg .top

/-- Definitional expansion of `Concept.bot`. -/
lemma bot_def : (bot : Concept C R) = .neg .top := rfl

/-- Derived concept disjunction $C \sqcup D \coloneqq \neg(\neg C \sqcap \neg D)$. -/
def or (c d : Concept C R) : Concept C R := .neg (.and (.neg c) (.neg d))

/-- Definitional expansion of `Concept.or`. -/
lemma or_def (c d : Concept C R) : c.or d = .neg (.and (.neg c) (.neg d)) := rfl

/-- Derived concept implication $C \to D \coloneqq \neg(C \sqcap \neg D)$. -/
def imp (c d : Concept C R) : Concept C R := .neg (.and c (.neg d))

/-- Definitional expansion of `Concept.imp`. -/
lemma imp_def (c d : Concept C R) : c.imp d = .neg (.and c (.neg d)) := rfl

/-- Derived concept equivalence $C \leftrightarrow D \coloneqq (C \to D) \sqcap (D \to C)$. -/
def iff (c d : Concept C R) : Concept C R := .and (c.imp d) (d.imp c)

/-- Definitional expansion of `Concept.iff`. -/
lemma iff_def (c d : Concept C R) : c.iff d = .and (c.imp d) (d.imp c) := rfl

/-- Derived universal role restriction $\forall r. C \coloneqq \neg \exists r. \neg C$. -/
def forallRole (r : R) (c : Concept C R) : Concept C R := .neg (.existsRole r (.neg c))

/-- Definitional expansion of `Concept.forallRole`. -/
lemma forallRole_def (r : R) (c : Concept C R) :
    forallRole r c = .neg (.existsRole r (.neg c)) := rfl

/-- Derived universal-role value restriction $\forall U. C \coloneqq \neg \exists U. \neg C$. -/
def forallUniv (c : Concept C R) : Concept C R := .neg (.existsUniv (.neg c))

/-- Definitional expansion of `Concept.forallUniv`. -/
lemma forallUniv_def (c : Concept C R) : c.forallUniv = .neg (.existsUniv (.neg c)) := rfl

/-- Derived modal necessity $\Box C \coloneqq \neg \Diamond \neg C$. -/
def box (c : Concept C R) : Concept C R := .neg (.dia (.neg c))

/-- Definitional expansion of `Concept.box`. -/
lemma box_def (c : Concept C R) : c.box = .neg (.dia (.neg c)) := rfl

/-- Finite conjunction $\bigsqcap_{c \in l} c$ of a list of concepts, defaulting to $\top$. -/
def conjList (l : List (Concept C R)) : Concept C R := l.foldr .and .top

/-- Definitional expansion of `Concept.conjList`. -/
lemma conjList_def (l : List (Concept C R)) : conjList l = l.foldr .and .top := rfl

/-- Empty list conjunction equals $\top$. -/
@[simp, grind =] theorem conjList_nil : conjList ([] : List (Concept C R)) = .top := rfl

/-- Cons clause for `Concept.conjList`. -/
@[simp, grind =] theorem conjList_cons (c : Concept C R) (l : List (Concept C R)) :
    conjList (c :: l) = .and c (conjList l) := rfl

/-- Finite disjunction $\bigsqcup_{c \in l} c$ of a list of concepts, defaulting to $\bot$. -/
def disjList (l : List (Concept C R)) : Concept C R := l.foldr .or .bot

/-- Definitional expansion of `Concept.disjList`. -/
lemma disjList_def (l : List (Concept C R)) : disjList l = l.foldr .or .bot := rfl

/-- Empty list disjunction equals $\bot$. -/
@[simp, grind =] theorem disjList_nil : disjList ([] : List (Concept C R)) = bot := rfl

/-- Cons clause for `Concept.disjList`. -/
@[simp, grind =] theorem disjList_cons (c : Concept C R) (l : List (Concept C R)) :
    disjList (c :: l) = or c (disjList l) := rfl

/-- Finite-set conjunction via canonical list fold. -/
noncomputable def finsetConj (S : Finset (Concept C R)) : Concept C R :=
  S.toList.foldr .and .top

/-- Definitional expansion of `Concept.finsetConj`. -/
lemma finsetConj_def (S : Finset (Concept C R)) :
    finsetConj S = S.toList.foldr .and .top := rfl

/-- `finsetConj S` equals `conjList S.toList`. -/
theorem finsetConj_eq_conjList (S : Finset (Concept C R)) :
    finsetConj S = conjList S.toList := rfl

/-- Empty finite-set conjunction equals $\top$. -/
@[simp, grind =] theorem finsetConj_empty : finsetConj (∅ : Finset (Concept C R)) = .top := by
  simp [finsetConj_def]

/-- Finite-set disjunction via canonical list fold. -/
noncomputable def finsetDisj (S : Finset (Concept C R)) : Concept C R :=
  S.toList.foldr .or .bot

/-- Definitional expansion of `Concept.finsetDisj`. -/
lemma finsetDisj_def (S : Finset (Concept C R)) :
    finsetDisj S = S.toList.foldr .or .bot := rfl

/-- `finsetDisj S` equals `disjList S.toList`. -/
theorem finsetDisj_eq_disjList (S : Finset (Concept C R)) :
    finsetDisj S = disjList S.toList := rfl

/-- Empty finite-set disjunction equals $\bot$. -/
@[simp, grind =] theorem finsetDisj_empty : finsetDisj (∅ : Finset (Concept C R)) = bot := by
  simp [finsetDisj_def]

end Connectives

section Signatures

variable {C R : Type u}

/-- Signature set $\mathrm{sig}(c) \subseteq C \oplus R$ of concept and role names in `c`. -/
def sigSet : Concept C R → Set (C ⊕ R)
  | .atom a => {Sum.inl a}
  | .top => ∅
  | .and c d => c.sigSet ∪ d.sigSet
  | .neg c => c.sigSet
  | .existsRole r c => insert (Sum.inr r) c.sigSet
  | .existsUniv c => c.sigSet
  | .dia c => c.sigSet

/-- Definitional expansion of `Concept.sigSet`. -/
lemma sigSet_def (c : Concept C R) :
    c.sigSet = match c with
      | .atom a => {Sum.inl a}
      | .top => ∅
      | .and x y => x.sigSet ∪ y.sigSet
      | .neg x => x.sigSet
      | .existsRole r x => insert (Sum.inr r) x.sigSet
      | .existsUniv x => x.sigSet
      | .dia x => x.sigSet := by
  cases c <;> rfl

/-- `sigSet` on `.atom`. -/
@[simp, grind =] theorem sigSet_atom (a : C) :
    (atom a : Concept C R).sigSet = {Sum.inl a} := rfl

/-- `sigSet` on `.top`. -/
@[simp, grind =] theorem sigSet_top : (top : Concept C R).sigSet = ∅ := rfl

/-- `sigSet` on `.and`. -/
@[simp, grind =] theorem sigSet_and (c d : Concept C R) :
    (c.and d).sigSet = c.sigSet ∪ d.sigSet := rfl

/-- `sigSet` on `.neg`. -/
@[simp, grind =] theorem sigSet_neg (c : Concept C R) : c.neg.sigSet = c.sigSet := rfl

/-- `sigSet` on `.existsRole`. -/
@[simp, grind =] theorem sigSet_existsRole (r : R) (c : Concept C R) :
    (existsRole r c).sigSet = insert (Sum.inr r) c.sigSet := rfl

/-- `sigSet` on `.existsUniv`. -/
@[simp, grind =] theorem sigSet_existsUniv (c : Concept C R) :
    c.existsUniv.sigSet = c.sigSet := rfl

/-- `sigSet` on `.dia`. -/
@[simp, grind =] theorem sigSet_dia (c : Concept C R) : c.dia.sigSet = c.sigSet := rfl

/-- `sigSet` on `bot`. -/
@[simp, grind =] theorem sigSet_bot : (bot : Concept C R).sigSet = ∅ := rfl

/-- `sigSet` on `or`. -/
@[simp, grind =] theorem sigSet_or (c d : Concept C R) :
    (c.or d).sigSet = c.sigSet ∪ d.sigSet := rfl

/-- `sigSet` on `imp`. -/
@[simp, grind =] theorem sigSet_imp (c d : Concept C R) :
    (c.imp d).sigSet = c.sigSet ∪ d.sigSet := rfl

/-- `sigSet` on `iff`. -/
@[simp, grind =] theorem sigSet_iff (c d : Concept C R) :
    (c.iff d).sigSet = c.sigSet ∪ d.sigSet := by
  simp [iff_def, Set.union_comm]

/-- `sigSet` on `forallRole`. -/
@[simp, grind =] theorem sigSet_forallRole (r : R) (c : Concept C R) :
    (forallRole r c).sigSet = insert (Sum.inr r) c.sigSet := rfl

/-- `sigSet` on `forallUniv`. -/
@[simp, grind =] theorem sigSet_forallUniv (c : Concept C R) :
    c.forallUniv.sigSet = c.sigSet := rfl

/-- `sigSet` on `box`. -/
@[simp, grind =] theorem sigSet_box (c : Concept C R) : c.box.sigSet = c.sigSet := rfl

/-- Membership characterization for `(conjList l).sigSet`. -/
@[simp, grind =] theorem mem_sigSet_conjList_iff {l : List (Concept C R)} {x : C ⊕ R} :
    x ∈ (conjList l).sigSet ↔ ∃ c ∈ l, x ∈ c.sigSet := by
  induction l with | nil => simp | cons c tl ih => simp [ih]

/-- Membership characterization for `(disjList l).sigSet`. -/
@[simp, grind =] theorem mem_sigSet_disjList_iff {l : List (Concept C R)} {x : C ⊕ R} :
    x ∈ (disjList l).sigSet ↔ ∃ c ∈ l, x ∈ c.sigSet := by
  induction l with | nil => simp | cons c tl ih => simp [ih]

/-- Membership characterization for `(finsetConj S).sigSet`. -/
@[simp, grind =] theorem mem_sigSet_finsetConj_iff {S : Finset (Concept C R)} {x : C ⊕ R} :
    x ∈ (finsetConj S).sigSet ↔ ∃ c ∈ S, x ∈ c.sigSet := by
  simp [finsetConj_eq_conjList, Finset.mem_toList]

/-- Membership characterization for `(finsetDisj S).sigSet`. -/
@[simp, grind =] theorem mem_sigSet_finsetDisj_iff {S : Finset (Concept C R)} {x : C ⊕ R} :
    x ∈ (finsetDisj S).sigSet ↔ ∃ c ∈ S, x ∈ c.sigSet := by
  simp [finsetDisj_eq_disjList, Finset.mem_toList]

/-- Finite signature `c.sig : Finset (C ⊕ R)` of concept and role names occurring in `c`. -/
def sig [DecidableEq C] [DecidableEq R] : Concept C R → Finset (C ⊕ R)
  | .atom a => {Sum.inl a}
  | .top => ∅
  | .and c d => c.sig ∪ d.sig
  | .neg c => c.sig
  | .existsRole r c => insert (Sum.inr r) c.sig
  | .existsUniv c => c.sig
  | .dia c => c.sig

/-- Definitional expansion of `Concept.sig`. -/
lemma sig_def [DecidableEq C] [DecidableEq R] (c : Concept C R) :
    c.sig = match c with
      | .atom a => {Sum.inl a}
      | .top => ∅
      | .and x y => x.sig ∪ y.sig
      | .neg x => x.sig
      | .existsRole r x => insert (Sum.inr r) x.sig
      | .existsUniv x => x.sig
      | .dia x => x.sig := by
  cases c <;> rfl

/-- `sig` on `.atom`. -/
@[simp, grind =] theorem sig_atom [DecidableEq C] [DecidableEq R] (a : C) :
    (atom a : Concept C R).sig = {Sum.inl a} := rfl

/-- `sig` on `.top`. -/
@[simp, grind =] theorem sig_top [DecidableEq C] [DecidableEq R] :
    (top : Concept C R).sig = ∅ := rfl

/-- `sig` on `.and`. -/
@[simp, grind =] theorem sig_and [DecidableEq C] [DecidableEq R] (c d : Concept C R) :
    (c.and d).sig = c.sig ∪ d.sig := rfl

/-- `sig` on `.neg`. -/
@[simp, grind =] theorem sig_neg [DecidableEq C] [DecidableEq R] (c : Concept C R) :
    c.neg.sig = c.sig := rfl

/-- `sig` on `.existsRole`. -/
@[simp, grind =] theorem sig_existsRole [DecidableEq C] [DecidableEq R] (r : R)
    (c : Concept C R) : (existsRole r c).sig = insert (Sum.inr r) c.sig := rfl

/-- `sig` on `.existsUniv`. -/
@[simp, grind =] theorem sig_existsUniv [DecidableEq C] [DecidableEq R] (c : Concept C R) :
    c.existsUniv.sig = c.sig := rfl

/-- `sig` on `.dia`. -/
@[simp, grind =] theorem sig_dia [DecidableEq C] [DecidableEq R] (c : Concept C R) :
    c.dia.sig = c.sig := rfl

/-- `sig` on `bot`. -/
@[simp, grind =] theorem sig_bot [DecidableEq C] [DecidableEq R] :
    (bot : Concept C R).sig = ∅ := rfl

/-- `sig` on `or`. -/
@[simp, grind =] theorem sig_or [DecidableEq C] [DecidableEq R] (c d : Concept C R) :
    (c.or d).sig = c.sig ∪ d.sig := rfl

/-- `sig` on `imp`. -/
@[simp, grind =] theorem sig_imp [DecidableEq C] [DecidableEq R] (c d : Concept C R) :
    (c.imp d).sig = c.sig ∪ d.sig := rfl

/-- `sig` on `iff`. -/
@[simp, grind =] theorem sig_iff [DecidableEq C] [DecidableEq R] (c d : Concept C R) :
    (c.iff d).sig = c.sig ∪ d.sig := by
  simp [iff_def, Finset.union_comm]

/-- `sig` on `forallRole`. -/
@[simp, grind =] theorem sig_forallRole [DecidableEq C] [DecidableEq R] (r : R)
    (c : Concept C R) : (forallRole r c).sig = insert (Sum.inr r) c.sig := rfl

/-- `sig` on `forallUniv`. -/
@[simp, grind =] theorem sig_forallUniv [DecidableEq C] [DecidableEq R] (c : Concept C R) :
    c.forallUniv.sig = c.sig := rfl

/-- `sig` on `box`. -/
@[simp, grind =] theorem sig_box [DecidableEq C] [DecidableEq R] (c : Concept C R) :
    c.box.sig = c.sig := rfl

/-- Coercion of `c.sig` to `Set (C ⊕ R)` equals `c.sigSet`. -/
@[simp, grind =] theorem coe_sig [DecidableEq C] [DecidableEq R] (c : Concept C R) :
    (c.sig : Set (C ⊕ R)) = c.sigSet := by
  induction c with
  | atom _ | top => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih | dia _ ih => simp [ih]

/-- Equivalence between membership in `c.sigSet` and membership in `c.sig`. -/
theorem mem_sigSet_iff_mem_sig [DecidableEq C] [DecidableEq R] {c : Concept C R}
    {x : C ⊕ R} : x ∈ c.sigSet ↔ x ∈ c.sig := by
  rw [← coe_sig]; rfl

/-- Every concept uses finitely many concept and role names. -/
theorem sigSet_finite (c : Concept C R) : c.sigSet.Finite := by
  classical
  rw [← coe_sig]
  exact Finset.finite_toSet c.sig

/-- Concept-name projection of `c.sigSet`. -/
def conceptNameSet (c : Concept C R) : Set C := Sum.inl ⁻¹' c.sigSet

/-- Definitional expansion of `Concept.conceptNameSet`. -/
lemma conceptNameSet_def (c : Concept C R) : c.conceptNameSet = Sum.inl ⁻¹' c.sigSet := rfl

/-- Membership characterization for `Concept.conceptNameSet`. -/
@[simp, grind =] theorem mem_conceptNameSet_iff {c : Concept C R} {a : C} :
    a ∈ c.conceptNameSet ↔ Sum.inl a ∈ c.sigSet := Iff.rfl

/-- Role-name projection of `c.sigSet`. -/
def roleNameSet (c : Concept C R) : Set R := Sum.inr ⁻¹' c.sigSet

/-- Definitional expansion of `Concept.roleNameSet`. -/
lemma roleNameSet_def (c : Concept C R) : roleNameSet c = Sum.inr ⁻¹' c.sigSet := rfl

/-- Membership characterization for `Concept.roleNameSet`. -/
@[simp, grind =] theorem mem_roleNameSet_iff {c : Concept C R} {r : R} :
    r ∈ c.roleNameSet ↔ Sum.inr r ∈ c.sigSet := Iff.rfl

/-- Finite set of concept names occurring in `c`. -/
def conceptNames [DecidableEq C] : Concept C R → Finset C
  | .atom a => {a}
  | .top => ∅
  | .and c d => c.conceptNames ∪ d.conceptNames
  | .neg c => c.conceptNames
  | .existsRole _ c => c.conceptNames
  | .existsUniv c => c.conceptNames
  | .dia c => c.conceptNames

/-- Definitional expansion of `Concept.conceptNames`. -/
lemma conceptNames_def [DecidableEq C] (c : Concept C R) :
    c.conceptNames = match c with
      | .atom a => {a}
      | .top => ∅
      | .and x y => x.conceptNames ∪ y.conceptNames
      | .neg x => x.conceptNames
      | .existsRole _ x => x.conceptNames
      | .existsUniv x => x.conceptNames
      | .dia x => x.conceptNames := by
  cases c <;> rfl

/-- Membership characterization for `Concept.conceptNames`. -/
@[simp, grind =] theorem mem_conceptNames_iff [DecidableEq C] {c : Concept C R} {a : C} :
    a ∈ c.conceptNames ↔ a ∈ c.conceptNameSet := by
  induction c with
  | atom _ | top => simp [conceptNames]
  | and _ _ ih₁ ih₂ => simp [conceptNames, ih₁, ih₂]
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih | dia _ ih => simp [conceptNames, ih]

/-- Finite set of role names occurring in `c`. -/
def roleNames [DecidableEq R] : Concept C R → Finset R
  | .atom _ => ∅
  | .top => ∅
  | .and c d => c.roleNames ∪ d.roleNames
  | .neg c => c.roleNames
  | .existsRole r c => insert r c.roleNames
  | .existsUniv c => c.roleNames
  | .dia c => c.roleNames

/-- Definitional expansion of `Concept.roleNames`. -/
lemma roleNames_def [DecidableEq R] (c : Concept C R) :
    c.roleNames = match c with
      | .atom _ => ∅
      | .top => ∅
      | .and x y => x.roleNames ∪ y.roleNames
      | .neg x => x.roleNames
      | .existsRole r x => insert r x.roleNames
      | .existsUniv x => x.roleNames
      | .dia x => x.roleNames := by
  cases c <;> rfl

/-- Membership characterization for `Concept.roleNames`. -/
@[simp, grind =] theorem mem_roleNames_iff [DecidableEq R] {c : Concept C R} {r : R} :
    r ∈ c.roleNames ↔ r ∈ c.roleNameSet := by
  induction c with
  | atom _ | top => simp [roleNames]
  | and _ _ ih₁ ih₂ => simp [roleNames, ih₁, ih₂]
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih | dia _ ih => simp [roleNames, ih]

end Signatures

section Renaming

variable {C R : Type u} {C' R' : Type v} {C'' R'' : Type w}

/-- Functorial renaming of concept names `fC : C → C'` and role names `fR : R → R'` in `c`. -/
def mapNames (fC : C → C') (fR : R → R') : Concept C R → Concept C' R'
  | .atom a => .atom (fC a)
  | .top => .top
  | .and c d => .and (c.mapNames fC fR) (d.mapNames fC fR)
  | .neg c => .neg (c.mapNames fC fR)
  | .existsRole r c => .existsRole (fR r) (c.mapNames fC fR)
  | .existsUniv c => .existsUniv (c.mapNames fC fR)
  | .dia c => .dia (c.mapNames fC fR)

/-- Definitional expansion of `Concept.mapNames`. -/
lemma mapNames_def (fC : C → C') (fR : R → R') (c : Concept C R) :
    c.mapNames fC fR = match c with
      | .atom a => .atom (fC a)
      | .top => .top
      | .and x y => .and (x.mapNames fC fR) (y.mapNames fC fR)
      | .neg x => .neg (x.mapNames fC fR)
      | .existsRole r x => .existsRole (fR r) (x.mapNames fC fR)
      | .existsUniv x => .existsUniv (x.mapNames fC fR)
      | .dia x => .dia (x.mapNames fC fR) := by
  cases c <;> rfl

/-- `mapNames` on `.atom`. -/
@[simp, grind =] theorem mapNames_atom (fC : C → C') (fR : R → R') (a : C) :
    (atom a : Concept C R).mapNames fC fR = .atom (fC a) := rfl

/-- `mapNames` on `.top`. -/
@[simp, grind =] theorem mapNames_top (fC : C → C') (fR : R → R') :
    (top : Concept C R).mapNames fC fR = .top := rfl

/-- `mapNames` on `.and`. -/
@[simp, grind =] theorem mapNames_and (fC : C → C') (fR : R → R') (c d : Concept C R) :
    (c.and d).mapNames fC fR = (c.mapNames fC fR).and (d.mapNames fC fR) := rfl

/-- `mapNames` on `.neg`. -/
@[simp, grind =] theorem mapNames_neg (fC : C → C') (fR : R → R') (c : Concept C R) :
    c.neg.mapNames fC fR = (c.mapNames fC fR).neg := rfl

/-- `mapNames` on `.existsRole`. -/
@[simp, grind =] theorem mapNames_existsRole (fC : C → C') (fR : R → R') (r : R)
    (c : Concept C R) :
    (existsRole r c).mapNames fC fR = .existsRole (fR r) (c.mapNames fC fR) := rfl

/-- `mapNames` on `.existsUniv`. -/
@[simp, grind =] theorem mapNames_existsUniv (fC : C → C') (fR : R → R') (c : Concept C R) :
    c.existsUniv.mapNames fC fR = (c.mapNames fC fR).existsUniv := rfl

/-- `mapNames` on `.dia`. -/
@[simp, grind =] theorem mapNames_dia (fC : C → C') (fR : R → R') (c : Concept C R) :
    c.dia.mapNames fC fR = (c.mapNames fC fR).dia := rfl

/-- `mapNames` on derived `bot`, `or`, `imp`, `iff`, `forallRole`, `forallUniv`, `box`. -/
@[simp, grind =] theorem mapNames_bot (fC : C → C') (fR : R → R') :
    (bot : Concept C R).mapNames fC fR = bot := rfl

/-- `mapNames` commutes with `or`. -/
@[simp, grind =] theorem mapNames_or (fC : C → C') (fR : R → R') (c d : Concept C R) :
    (c.or d).mapNames fC fR = (c.mapNames fC fR).or (d.mapNames fC fR) := rfl

/-- `mapNames` commutes with `imp`. -/
@[simp, grind =] theorem mapNames_imp (fC : C → C') (fR : R → R') (c d : Concept C R) :
    (c.imp d).mapNames fC fR = (c.mapNames fC fR).imp (d.mapNames fC fR) := rfl

/-- `mapNames` commutes with `iff`. -/
@[simp, grind =] theorem mapNames_iff (fC : C → C') (fR : R → R') (c d : Concept C R) :
    (c.iff d).mapNames fC fR = (c.mapNames fC fR).iff (d.mapNames fC fR) := rfl

/-- `mapNames` commutes with `forallRole`. -/
@[simp, grind =] theorem mapNames_forallRole (fC : C → C') (fR : R → R') (r : R)
    (c : Concept C R) :
    (forallRole r c).mapNames fC fR = forallRole (fR r) (c.mapNames fC fR) := rfl

/-- `mapNames` commutes with `forallUniv`. -/
@[simp, grind =] theorem mapNames_forallUniv (fC : C → C') (fR : R → R') (c : Concept C R) :
    c.forallUniv.mapNames fC fR = (c.mapNames fC fR).forallUniv := rfl

/-- `mapNames` commutes with `box`. -/
@[simp, grind =] theorem mapNames_box (fC : C → C') (fR : R → R') (c : Concept C R) :
    c.box.mapNames fC fR = (c.mapNames fC fR).box := rfl

/-- Renaming along identity maps leaves a concept unchanged. -/
@[simp, grind =] theorem mapNames_id (c : Concept C R) : c.mapNames id id = c := by
  induction c with
  | atom _ | top => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih | dia _ ih => simp [ih]

/-- Functorial composition law for `Concept.mapNames`. -/
@[simp, grind =] theorem mapNames_comp (gC : C' → C'') (gR : R' → R'')
    (fC : C → C') (fR : R → R') (c : Concept C R) :
    (c.mapNames fC fR).mapNames gC gR = c.mapNames (gC ∘ fC) (gR ∘ fR) := by
  induction c with
  | atom _ | top => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih | dia _ ih => simp [ih]

/-- Signature set of `c.mapNames fC fR` equals `(Sum.map fC fR) '' c.sigSet`. -/
@[simp, grind =] theorem sigSet_mapNames (fC : C → C') (fR : R → R') (c : Concept C R) :
    (c.mapNames fC fR).sigSet = Sum.map fC fR '' c.sigSet := by
  induction c with
  | atom _ | top => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, Set.image_union]
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih | dia _ ih => simp [ih]

/-- Finite signature of `c.mapNames fC fR` equals `c.sig.image (Sum.map fC fR)`. -/
@[simp, grind =] theorem sig_mapNames [DecidableEq C] [DecidableEq R]
    [DecidableEq C'] [DecidableEq R'] (fC : C → C') (fR : R → R') (c : Concept C R) :
    (c.mapNames fC fR).sig = c.sig.image (Sum.map fC fR) := by
  induction c with
  | atom _ | top => simp
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, Finset.image_union]
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih | dia _ ih => simp [ih]

end Renaming

section SubformulasAndClosure

variable {C R : Type u}

/-- Single negation $\sim c$: strips one leading negation if present, else prepends $\neg$. -/
def singleNeg : Concept C R → Concept C R
  | .neg d => d
  | d => .neg d

/-- Definitional expansion of `Concept.singleNeg`. -/
lemma singleNeg_def (c : Concept C R) :
    c.singleNeg = match c with | .neg d => d | d => .neg d := by
  cases c <;> rfl

/-- Single negation of `.neg d` is `d`. -/
@[simp, grind =] theorem singleNeg_neg (d : Concept C R) : (neg d).singleNeg = d := rfl

/-- Single negation preserves `sigSet`. -/
@[simp, grind =] theorem sigSet_singleNeg (c : Concept C R) :
    c.singleNeg.sigSet = c.sigSet := by
  cases c <;> rfl

/-- Single negation preserves `sig`. -/
@[simp, grind =] theorem sig_singleNeg [DecidableEq C] [DecidableEq R] (c : Concept C R) :
    c.singleNeg.sig = c.sig := by
  cases c <;> rfl

/-- Finite set of structural subconcepts of `c`. -/
def subformulas [DecidableEq C] [DecidableEq R] : Concept C R → Finset (Concept C R)
  | .atom a => {.atom a}
  | .top => {.top}
  | .and c d => insert (.and c d) (c.subformulas ∪ d.subformulas)
  | .neg c => insert (.neg c) c.subformulas
  | .existsRole r c => insert (.existsRole r c) c.subformulas
  | .existsUniv c => insert (.existsUniv c) c.subformulas
  | .dia c => insert (.dia c) c.subformulas

/-- Definitional expansion of `Concept.subformulas`. -/
lemma subformulas_def [DecidableEq C] [DecidableEq R] (c : Concept C R) :
    c.subformulas = match c with
      | .atom a => {.atom a}
      | .top => {.top}
      | .and x y => insert (.and x y) (x.subformulas ∪ y.subformulas)
      | .neg x => insert (.neg x) x.subformulas
      | .existsRole r x => insert (.existsRole r x) x.subformulas
      | .existsUniv x => insert (.existsUniv x) x.subformulas
      | .dia x => insert (.dia x) x.subformulas := by
  cases c <;> rfl

/-- `subformulas` on `.atom`. -/
@[simp, grind =] theorem subformulas_atom [DecidableEq C] [DecidableEq R] (a : C) :
    (atom a : Concept C R).subformulas = {.atom a} := rfl

/-- `subformulas` on `.top`. -/
@[simp, grind =] theorem subformulas_top [DecidableEq C] [DecidableEq R] :
    (top : Concept C R).subformulas = {.top} := rfl

/-- `subformulas` on `.and`. -/
@[simp, grind =] theorem subformulas_and [DecidableEq C] [DecidableEq R] (c d : Concept C R) :
    (c.and d).subformulas = insert (.and c d) (c.subformulas ∪ d.subformulas) := rfl

/-- `subformulas` on `.neg`. -/
@[simp, grind =] theorem subformulas_neg [DecidableEq C] [DecidableEq R] (c : Concept C R) :
    c.neg.subformulas = insert (.neg c) c.subformulas := rfl

/-- `subformulas` on `.existsRole`. -/
@[simp, grind =] theorem subformulas_existsRole [DecidableEq C] [DecidableEq R] (r : R)
    (c : Concept C R) :
    (existsRole r c).subformulas = insert (.existsRole r c) c.subformulas := rfl

/-- `subformulas` on `.existsUniv`. -/
@[simp, grind =] theorem subformulas_existsUniv [DecidableEq C] [DecidableEq R]
    (c : Concept C R) : c.existsUniv.subformulas = insert (.existsUniv c) c.subformulas := rfl

/-- `subformulas` on `.dia`. -/
@[simp, grind =] theorem subformulas_dia [DecidableEq C] [DecidableEq R] (c : Concept C R) :
    c.dia.subformulas = insert (.dia c) c.subformulas := rfl

/-- Every concept belongs to its own structural subconcept set. -/
theorem mem_subformulas_self [DecidableEq C] [DecidableEq R] (c : Concept C R) :
    c ∈ c.subformulas := by
  cases c <;> simp

/-- Transitivity of structural subconcept membership. -/
theorem subformulas_trans [DecidableEq C] [DecidableEq R] {x y c : Concept C R}
    (hxy : x ∈ y.subformulas) (hyc : y ∈ c.subformulas) : x ∈ c.subformulas := by
  induction c with
  | atom _ | top =>
    simp only [subformulas_atom, subformulas_top, Finset.mem_singleton] at hyc
    subst hyc; exact hxy
  | and _ _ ih₁ ih₂ =>
    simp only [subformulas_and, Finset.mem_insert, Finset.mem_union] at hyc ⊢
    rcases hyc with rfl | h₁ | h₂
    · simpa using hxy
    · exact Or.inr (Or.inl (ih₁ h₁))
    · exact Or.inr (Or.inr (ih₂ h₂))
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih | dia _ ih =>
    simp only [subformulas_neg, subformulas_existsRole, subformulas_existsUniv,
      subformulas_dia, Finset.mem_insert] at hyc ⊢
    rcases hyc with rfl | hmem
    · simpa using hxy
    · exact Or.inr (ih hmem)

/-- Every structural subconcept of `c` has signature contained in `c.sig`. -/
theorem sig_subset_of_mem_subformulas [DecidableEq C] [DecidableEq R] {d c : Concept C R}
    (h : d ∈ c.subformulas) : d.sig ⊆ c.sig := by
  induction c with
  | atom _ | top =>
    simp only [subformulas_atom, subformulas_top, Finset.mem_singleton] at h
    subst h; exact Finset.Subset.rfl
  | and _ _ ih₁ ih₂ =>
    simp only [subformulas_and, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · exact Finset.Subset.rfl
    · exact (ih₁ h₁).trans Finset.subset_union_left
    · exact (ih₂ h₂).trans Finset.subset_union_right
  | neg _ ih | existsUniv _ ih | dia _ ih =>
    simp only [subformulas_neg, subformulas_existsUniv, subformulas_dia, Finset.mem_insert] at h
    rcases h with rfl | hmem
    · exact Finset.Subset.rfl
    · exact ih hmem
  | existsRole r _ ih =>
    simp only [subformulas_existsRole, Finset.mem_insert] at h
    rcases h with rfl | hmem
    · exact Finset.Subset.rfl
    · exact (ih hmem).trans (Finset.subset_insert _ _)

/-- Closure of a finite concept set `S` under single negation `singleNeg`. -/
def singleNegClosure [DecidableEq C] [DecidableEq R] (S : Finset (Concept C R)) :
    Finset (Concept C R) :=
  S ∪ S.image singleNeg

/-- Definitional expansion of `Concept.singleNegClosure`. -/
lemma singleNegClosure_def [DecidableEq C] [DecidableEq R] (S : Finset (Concept C R)) :
    singleNegClosure S = S ∪ S.image singleNeg := rfl

/-- Membership characterization for `Concept.singleNegClosure`. -/
@[simp, grind =] theorem mem_singleNegClosure_iff [DecidableEq C] [DecidableEq R]
    {S : Finset (Concept C R)} {d : Concept C R} :
    d ∈ singleNegClosure S ↔ d ∈ S ∨ ∃ x ∈ S, x.singleNeg = d := by
  simp [singleNegClosure_def]

/-- `S` is a subset of `singleNegClosure S`. -/
theorem subset_singleNegClosure [DecidableEq C] [DecidableEq R] (S : Finset (Concept C R)) :
    S ⊆ singleNegClosure S :=
  Finset.subset_union_left

/-- If `d ∈ S`, then `d.singleNeg ∈ singleNegClosure S`. -/
theorem singleNeg_mem_singleNegClosure [DecidableEq C] [DecidableEq R]
    {S : Finset (Concept C R)} {d : Concept C R} (h : d ∈ S) :
    d.singleNeg ∈ singleNegClosure S :=
  mem_singleNegClosure_iff.mpr (Or.inr ⟨d, h, rfl⟩)

/-- Subconcept single-negation closure $\mathrm{sub}(c)$ of `c`. -/
def subClosure [DecidableEq C] [DecidableEq R] (c : Concept C R) : Finset (Concept C R) :=
  singleNegClosure c.subformulas

/-- Definitional expansion of `Concept.subClosure`. -/
lemma subClosure_def [DecidableEq C] [DecidableEq R] (c : Concept C R) :
    c.subClosure = singleNegClosure c.subformulas := rfl

/-- Every structural subconcept of `c` belongs to `c.subClosure`. -/
theorem subformula_mem_subClosure [DecidableEq C] [DecidableEq R] {d c : Concept C R}
    (h : d ∈ c.subformulas) : d ∈ c.subClosure :=
  subset_singleNegClosure c.subformulas h

/-- Every concept belongs to its own subclosure `c.subClosure`. -/
theorem mem_subClosure_self [DecidableEq C] [DecidableEq R] (c : Concept C R) :
    c ∈ c.subClosure :=
  subformula_mem_subClosure (mem_subformulas_self c)

/-- The subclosure `c.subClosure` is closed under `singleNeg`. -/
theorem singleNeg_mem_subClosure [DecidableEq C] [DecidableEq R] {d c : Concept C R}
    (h : d ∈ c.subClosure) : d.singleNeg ∈ c.subClosure := by
  rw [subClosure_def, mem_singleNegClosure_iff] at h
  rcases h with hmem | ⟨x, hx, rfl⟩
  · exact singleNeg_mem_singleNegClosure hmem
  · cases x with
    | neg y =>
      exact singleNeg_mem_singleNegClosure
        (subformulas_trans (by simp [mem_subformulas_self]) hx)
    | atom _ | top | and _ _ | existsRole _ _ | existsUniv _ | dia _ =>
      exact subformula_mem_subClosure hx

private lemma mem_subformulas_of_mem_subClosure_nonneg [DecidableEq C] [DecidableEq R]
    {d c : Concept C R} (h : d ∈ c.subClosure) (hnn : ∀ x, d ≠ .neg x) :
    d ∈ c.subformulas := by
  rw [subClosure_def, mem_singleNegClosure_iff] at h
  rcases h with hmem | ⟨x, hx, heq⟩
  · exact hmem
  · cases x with
    | neg y =>
      simp only [singleNeg_neg] at heq
      subst heq
      exact subformulas_trans (by simp [mem_subformulas_self]) hx
    | atom _ | top | and _ _ | existsRole _ _ | existsUniv _ | dia _ =>
      exact absurd heq.symm (hnn _)

/-- Any conjunct of a conjunction in `c.subClosure` belongs to `c.subClosure`. -/
theorem mem_subClosure_of_and_mem [DecidableEq C] [DecidableEq R] {d₁ d₂ c : Concept C R}
    (h : .and d₁ d₂ ∈ c.subClosure) : d₁ ∈ c.subClosure ∧ d₂ ∈ c.subClosure := by
  have hand : .and d₁ d₂ ∈ c.subformulas := mem_subformulas_of_mem_subClosure_nonneg h nofun
  exact ⟨subformula_mem_subClosure (subformulas_trans (by simp [mem_subformulas_self]) hand),
    subformula_mem_subClosure (subformulas_trans (by simp [mem_subformulas_self]) hand)⟩

/-- Any body `d` of `.neg d ∈ c.subClosure` belongs to `c.subClosure`. -/
theorem mem_subClosure_of_neg_mem [DecidableEq C] [DecidableEq R] {d c : Concept C R}
    (h : .neg d ∈ c.subClosure) : d ∈ c.subClosure := by
  simpa only [singleNeg_neg] using singleNeg_mem_subClosure h

/-- Any body `d` of `.existsRole r d ∈ c.subClosure` belongs to `c.subClosure`. -/
theorem mem_subClosure_of_existsRole_mem [DecidableEq C] [DecidableEq R] {r : R}
    {d c : Concept C R} (h : .existsRole r d ∈ c.subClosure) : d ∈ c.subClosure := by
  have hex : .existsRole r d ∈ c.subformulas :=
    mem_subformulas_of_mem_subClosure_nonneg h nofun
  exact subformula_mem_subClosure (subformulas_trans (by simp [mem_subformulas_self]) hex)

/-- Any body `d` of `.existsUniv d ∈ c.subClosure` belongs to `c.subClosure`. -/
theorem mem_subClosure_of_existsUniv_mem [DecidableEq C] [DecidableEq R] {d c : Concept C R}
    (h : .existsUniv d ∈ c.subClosure) : d ∈ c.subClosure := by
  have hex : .existsUniv d ∈ c.subformulas :=
    mem_subformulas_of_mem_subClosure_nonneg h nofun
  exact subformula_mem_subClosure (subformulas_trans (by simp [mem_subformulas_self]) hex)

/-- Any body `d` of `.dia d ∈ c.subClosure` belongs to `c.subClosure`. -/
theorem mem_subClosure_of_dia_mem [DecidableEq C] [DecidableEq R] {d c : Concept C R}
    (h : .dia d ∈ c.subClosure) : d ∈ c.subClosure := by
  have hdia : .dia d ∈ c.subformulas := mem_subformulas_of_mem_subClosure_nonneg h nofun
  exact subformula_mem_subClosure (subformulas_trans (by simp [mem_subformulas_self]) hdia)

/-- Every concept in `c.subClosure` has signature contained in `c.sig`. -/
theorem sig_subset_of_mem_subClosure [DecidableEq C] [DecidableEq R] {d c : Concept C R}
    (h : d ∈ c.subClosure) : d.sig ⊆ c.sig := by
  rw [subClosure_def, mem_singleNegClosure_iff] at h
  rcases h with hmem | ⟨x, hx, rfl⟩
  · exact sig_subset_of_mem_subformulas hmem
  · rw [sig_singleNeg]; exact sig_subset_of_mem_subformulas hx

/-- Closure size $|c| \coloneqq |\mathrm{sub}(c)|$ of `c`. -/
def closureSize [DecidableEq C] [DecidableEq R] (c : Concept C R) : ℕ := c.subClosure.card

/-- Definitional expansion of `Concept.closureSize`. -/
lemma closureSize_def [DecidableEq C] [DecidableEq R] (c : Concept C R) :
    c.closureSize = c.subClosure.card := rfl

/-- Every concept has strictly positive closure size. -/
theorem closureSize_pos [DecidableEq C] [DecidableEq R] (c : Concept C R) :
    0 < c.closureSize :=
  Finset.card_pos.mpr ⟨c, mem_subClosure_self c⟩

/-- Closure size is at most twice the number of structural subconcepts. -/
theorem closureSize_le [DecidableEq C] [DecidableEq R] (c : Concept C R) :
    c.closureSize ≤ 2 * c.subformulas.card := by
  rw [closureSize_def, subClosure_def, singleNegClosure_def]
  calc
    (c.subformulas ∪ c.subformulas.image singleNeg).card
      ≤ c.subformulas.card + (c.subformulas.image singleNeg).card := Finset.card_union_le _ _
    _ ≤ c.subformulas.card + c.subformulas.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * c.subformulas.card := (Nat.two_mul _).symm

/-- Predicate testing whether a concept has an outermost universal-role quantifier `.existsUniv`.
-/
def IsExistsUniv : Concept C R → Prop
  | .existsUniv _ => True
  | _ => False

/-- Definitional expansion of `Concept.IsExistsUniv`. -/
lemma isExistsUniv_def (c : Concept C R) :
    c.IsExistsUniv = match c with | .existsUniv _ => True | _ => False := by
  cases c <;> rfl

/-- Decidability of `Concept.IsExistsUniv`. -/
instance instDecidablePredIsExistsUniv : DecidablePred (IsExistsUniv (C := C) (R := R))
  | .existsUniv _ => isTrue trivial
  | .atom _ | .top | .and _ _ | .neg _ | .existsRole _ _ | .dia _ => isFalse id

/-- Universal-role existential concepts satisfy `IsExistsUniv`. -/
@[simp] theorem isExistsUniv_existsUniv (c : Concept C R) : c.existsUniv.IsExistsUniv := trivial

/-- Single-negation closure of the `.existsUniv`-concepts in `S`. -/
def subExistsUnivClosure [DecidableEq C] [DecidableEq R] (S : Finset (Concept C R)) :
    Finset (Concept C R) :=
  singleNegClosure (S.filter IsExistsUniv)

/-- Definitional expansion of `Concept.subExistsUnivClosure`. -/
lemma subExistsUnivClosure_def [DecidableEq C] [DecidableEq R] (S : Finset (Concept C R)) :
    subExistsUnivClosure S = singleNegClosure (S.filter IsExistsUniv) := rfl

/-- Membership characterization for `Concept.subExistsUnivClosure`. -/
@[simp, grind =] theorem mem_subExistsUnivClosure_iff [DecidableEq C] [DecidableEq R]
    {S : Finset (Concept C R)} {d : Concept C R} :
    d ∈ subExistsUnivClosure S ↔
      (d ∈ S ∧ d.IsExistsUniv) ∨ ∃ x ∈ S, x.IsExistsUniv ∧ x.singleNeg = d := by
  simp [subExistsUnivClosure_def, and_assoc]

/-- Predicate testing whether a concept has an outermost diamond modality `.dia _`. -/
def IsDia : Concept C R → Prop
  | .dia _ => True
  | _ => False

/-- Definitional expansion of `Concept.IsDia`. -/
lemma isDia_def (c : Concept C R) :
    c.IsDia = match c with | .dia _ => True | _ => False := by
  cases c <;> rfl

/-- Decidability of `Concept.IsDia`. -/
instance instDecidablePredIsDia : DecidablePred (IsDia (C := C) (R := R))
  | .dia _ => isTrue trivial
  | .atom _ | .top | .and _ _ | .neg _ | .existsRole _ _ | .existsUniv _ => isFalse id

/-- Diamond concepts satisfy `IsDia`. -/
@[simp] theorem isDia_dia (c : Concept C R) : c.dia.IsDia := trivial

/-- Single-negation closure of the diamond concepts in `S`. -/
def subDiaClosure [DecidableEq C] [DecidableEq R] (S : Finset (Concept C R)) :
    Finset (Concept C R) :=
  singleNegClosure (S.filter IsDia)

/-- Definitional expansion of `Concept.subDiaClosure`. -/
lemma subDiaClosure_def [DecidableEq C] [DecidableEq R] (S : Finset (Concept C R)) :
    subDiaClosure S = singleNegClosure (S.filter IsDia) := rfl

/-- Membership characterization for `Concept.subDiaClosure`. -/
@[simp, grind =] theorem mem_subDiaClosure_iff [DecidableEq C] [DecidableEq R]
    {S : Finset (Concept C R)} {d : Concept C R} :
    d ∈ subDiaClosure S ↔
      (d ∈ S ∧ d.IsDia) ∨ ∃ x ∈ S, x.IsDia ∧ x.singleNeg = d := by
  simp [subDiaClosure_def, and_assoc]

/-- Modal operator nesting depth $\mathrm{md}(c) \in \mathbb{N}$ (nesting of $\Diamond$). -/
def modalDepth : Concept C R → ℕ
  | .atom _ => 0
  | .top => 0
  | .and c d => max c.modalDepth d.modalDepth
  | .neg c => c.modalDepth
  | .existsRole _ c => c.modalDepth
  | .existsUniv c => c.modalDepth
  | .dia c => c.modalDepth + 1

/-- Definitional expansion of `Concept.modalDepth`. -/
lemma modalDepth_def (c : Concept C R) :
    c.modalDepth = match c with
      | .atom _ => 0
      | .top => 0
      | .and x y => max x.modalDepth y.modalDepth
      | .neg x => x.modalDepth
      | .existsRole _ x => x.modalDepth
      | .existsUniv x => x.modalDepth
      | .dia x => x.modalDepth + 1 := by
  cases c <;> rfl

/-- `modalDepth` on `.atom`. -/
@[simp, grind =] theorem modalDepth_atom (a : C) : (atom a : Concept C R).modalDepth = 0 := rfl

/-- `modalDepth` on `.top`. -/
@[simp, grind =] theorem modalDepth_top : (top : Concept C R).modalDepth = 0 := rfl

/-- `modalDepth` on `.and`. -/
@[simp, grind =] theorem modalDepth_and (c d : Concept C R) :
    (c.and d).modalDepth = max c.modalDepth d.modalDepth := rfl

/-- `modalDepth` on `.neg`. -/
@[simp, grind =] theorem modalDepth_neg (c : Concept C R) : c.neg.modalDepth = c.modalDepth := rfl

/-- `modalDepth` on `.existsRole`. -/
@[simp, grind =] theorem modalDepth_existsRole (r : R) (c : Concept C R) :
    (existsRole r c).modalDepth = c.modalDepth := rfl

/-- `modalDepth` on `.existsUniv`. -/
@[simp, grind =] theorem modalDepth_existsUniv (c : Concept C R) :
    c.existsUniv.modalDepth = c.modalDepth := rfl

/-- `modalDepth` on `.dia`. -/
@[simp, grind =] theorem modalDepth_dia (c : Concept C R) :
    c.dia.modalDepth = c.modalDepth + 1 := rfl

/-- `modalDepth` on derived `bot`, `or`, `imp`, `iff`, `forallRole`, `forallUniv`, `box`. -/
@[simp, grind =] theorem modalDepth_bot : (bot : Concept C R).modalDepth = 0 := rfl

/-- `modalDepth` on `or`. -/
@[simp, grind =] theorem modalDepth_or (c d : Concept C R) :
    (c.or d).modalDepth = max c.modalDepth d.modalDepth := rfl

/-- `modalDepth` on `imp`. -/
@[simp, grind =] theorem modalDepth_imp (c d : Concept C R) :
    (c.imp d).modalDepth = max c.modalDepth d.modalDepth := rfl

/-- `modalDepth` on `iff`. -/
@[simp, grind =] theorem modalDepth_iff (c d : Concept C R) :
    (c.iff d).modalDepth = max c.modalDepth d.modalDepth := by
  simp [iff_def, max_comm]

/-- `modalDepth` on `forallRole`. -/
@[simp, grind =] theorem modalDepth_forallRole (r : R) (c : Concept C R) :
    (forallRole r c).modalDepth = c.modalDepth := rfl

/-- `modalDepth` on `forallUniv`. -/
@[simp, grind =] theorem modalDepth_forallUniv (c : Concept C R) :
    c.forallUniv.modalDepth = c.modalDepth := rfl

/-- `modalDepth` on `box`. -/
@[simp, grind =] theorem modalDepth_box (c : Concept C R) :
    c.box.modalDepth = c.modalDepth + 1 := rfl

/-- Modal depth of `singleNeg c` equals `c.modalDepth`. -/
@[simp, grind =] theorem modalDepth_singleNeg (c : Concept C R) :
    c.singleNeg.modalDepth = c.modalDepth := by
  cases c <;> rfl

/-- `(conjList l).modalDepth ≤ k` iff every concept in `l` has modal depth at most `k`. -/
theorem modalDepth_conjList_le_iff {l : List (Concept C R)} {k : ℕ} :
    (conjList l).modalDepth ≤ k ↔ ∀ c ∈ l, c.modalDepth ≤ k := by
  induction l with
  | nil => simp
  | cons c tl ih => rw [conjList_cons, modalDepth_and, max_le_iff, ih]; simp

/-- `(finsetConj S).modalDepth ≤ k` iff every concept in `S` has modal depth at most `k`. -/
theorem modalDepth_finsetConj_le_iff {S : Finset (Concept C R)} {k : ℕ} :
    (finsetConj S).modalDepth ≤ k ↔ ∀ c ∈ S, c.modalDepth ≤ k := by
  rw [finsetConj_eq_conjList, modalDepth_conjList_le_iff]; simp only [Finset.mem_toList]

/-- Structural subconcepts have modal depth bounded by the parent concept's modal depth. -/
theorem modalDepth_le_of_mem_subformulas [DecidableEq C] [DecidableEq R] {d c : Concept C R}
    (h : d ∈ c.subformulas) : d.modalDepth ≤ c.modalDepth := by
  induction c with
  | atom _ | top =>
    simp only [subformulas_atom, subformulas_top, Finset.mem_singleton] at h
    subst h; exact le_rfl
  | and _ _ ih₁ ih₂ =>
    simp only [subformulas_and, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h₁ | h₂
    · exact le_rfl
    · exact le_trans (ih₁ h₁) (le_max_left _ _)
    · exact le_trans (ih₂ h₂) (le_max_right _ _)
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih =>
    simp only [subformulas_neg, subformulas_existsRole, subformulas_existsUniv,
      Finset.mem_insert] at h
    rcases h with rfl | hmem; exacts [le_rfl, ih hmem]
  | dia _ ih =>
    simp only [subformulas_dia, Finset.mem_insert] at h
    rcases h with rfl | hmem; exacts [le_rfl, le_trans (ih hmem) (Nat.le_succ _)]

/-- Every concept in `c.subClosure` has modal depth at most `c.modalDepth`. -/
theorem modalDepth_le_of_mem_subClosure [DecidableEq C] [DecidableEq R] {d c : Concept C R}
    (h : d ∈ c.subClosure) : d.modalDepth ≤ c.modalDepth := by
  rw [subClosure_def, mem_singleNegClosure_iff] at h
  rcases h with hmem | ⟨x, hx, rfl⟩
  · exact modalDepth_le_of_mem_subformulas hmem
  · rw [modalDepth_singleNeg]; exact modalDepth_le_of_mem_subformulas hx

/-- `mapNames` preserves modal depth. -/
@[simp, grind =] theorem modalDepth_mapNames {C' R' : Type v} (fC : C → C') (fR : R → R')
    (c : Concept C R) : (c.mapNames fC fR).modalDepth = c.modalDepth := by
  induction c with
  | atom _ | top => rfl
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | neg _ ih | existsRole _ _ ih | existsUniv _ ih | dia _ ih => simp [ih]

/-- Non-vacuity witness: for every `k : ℕ`, there is a concept of modal depth `k + 1`. -/
theorem exists_concept_pos_modalDepth (C R : Type u) (k : ℕ) :
    ∃ c : Concept C R, c.modalDepth = k + 1 := by
  induction k with
  | zero => exact ⟨.dia .top, rfl⟩
  | succ k ih => obtain ⟨c, hc⟩ := ih; exact ⟨.dia c, by simp [hc]⟩

end SubformulasAndClosure

section FOMBridge

variable {C R : Type u}

/-- Embed a one-variable first-order modal formula `FirstOrderModal.Formula C` into
`ALCS.Concept C R`, mapping `.ex` to `.existsUniv`. -/
def ofFOM : FirstOrderModal.Formula C → Concept C R
  | .atom p => .atom p
  | .top => .top
  | .neg φ => .neg (ofFOM φ)
  | .and φ ψ => .and (ofFOM φ) (ofFOM ψ)
  | .ex φ => .existsUniv (ofFOM φ)
  | .dia φ => .dia (ofFOM φ)

/-- Definitional expansion of `Concept.ofFOM`. -/
lemma ofFOM_def (φ : FirstOrderModal.Formula C) :
    (ofFOM φ : Concept C R) = match φ with
      | .atom p => .atom p
      | .top => .top
      | .neg ψ => .neg (ofFOM ψ)
      | .and ψ χ => .and (ofFOM ψ) (ofFOM χ)
      | .ex ψ => .existsUniv (ofFOM ψ)
      | .dia ψ => .dia (ofFOM ψ) := by
  cases φ <;> rfl

/-- `ofFOM` on `.atom`. -/
@[simp, grind =] theorem ofFOM_atom (p : C) : (ofFOM (.atom p) : Concept C R) = .atom p := rfl

/-- `ofFOM` on `.top`. -/
@[simp, grind =] theorem ofFOM_top : (ofFOM .top : Concept C R) = .top := rfl

/-- `ofFOM` on `.neg`. -/
@[simp, grind =] theorem ofFOM_neg (φ : FirstOrderModal.Formula C) :
    (ofFOM φ.neg : Concept C R) = (ofFOM φ).neg := rfl

/-- `ofFOM` on `.and`. -/
@[simp, grind =] theorem ofFOM_and (φ ψ : FirstOrderModal.Formula C) :
    (ofFOM (φ.and ψ) : Concept C R) = (ofFOM φ).and (ofFOM ψ) := rfl

/-- `ofFOM` on `.ex`. -/
@[simp, grind =] theorem ofFOM_ex (φ : FirstOrderModal.Formula C) :
    (ofFOM φ.ex : Concept C R) = (ofFOM φ).existsUniv := rfl

/-- `ofFOM` on `.dia`. -/
@[simp, grind =] theorem ofFOM_dia (φ : FirstOrderModal.Formula C) :
    (ofFOM φ.dia : Concept C R) = (ofFOM φ).dia := rfl

/-- `ofFOM` on `bot`. -/
@[simp, grind =] theorem ofFOM_bot : (ofFOM FirstOrderModal.Formula.bot : Concept C R) = bot := rfl

/-- `ofFOM` on `or`. -/
@[simp, grind =] theorem ofFOM_or (φ ψ : FirstOrderModal.Formula C) :
    (ofFOM (φ.or ψ) : Concept C R) = (ofFOM φ).or (ofFOM ψ) := rfl

/-- `ofFOM` on `imp`. -/
@[simp, grind =] theorem ofFOM_imp (φ ψ : FirstOrderModal.Formula C) :
    (ofFOM (φ.imp ψ) : Concept C R) = (ofFOM φ).imp (ofFOM ψ) := rfl

/-- `ofFOM` on `iff`. -/
@[simp, grind =] theorem ofFOM_iff (φ ψ : FirstOrderModal.Formula C) :
    (ofFOM (φ.iff ψ) : Concept C R) = (ofFOM φ).iff (ofFOM ψ) := rfl

/-- `ofFOM` on `all`. -/
@[simp, grind =] theorem ofFOM_all (φ : FirstOrderModal.Formula C) :
    (ofFOM φ.all : Concept C R) = (ofFOM φ).forallUniv := rfl

/-- `ofFOM` on `box`. -/
@[simp, grind =] theorem ofFOM_box (φ : FirstOrderModal.Formula C) :
    (ofFOM φ.box : Concept C R) = (ofFOM φ).box := rfl

/-- Signature set of `ofFOM φ` equals `Sum.inl '' φ.sigSet`. -/
@[simp, grind =] theorem sigSet_ofFOM (φ : FirstOrderModal.Formula C) :
    (ofFOM φ : Concept C R).sigSet = Sum.inl '' φ.sigSet := by
  induction φ with
  | atom _ | top => simp
  | neg _ ih | ex _ ih | dia _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂, Set.image_union]

/-- Convert a role-free concept `c : Concept C PEmpty` to a `FirstOrderModal.Formula C`. -/
def toFOM : Concept C PEmpty → FirstOrderModal.Formula C
  | .atom a => .atom a
  | .top => .top
  | .and c d => .and (toFOM c) (toFOM d)
  | .neg c => .neg (toFOM c)
  | .existsRole r _ => r.elim
  | .existsUniv c => .ex (toFOM c)
  | .dia c => .dia (toFOM c)

/-- Definitional expansion of `Concept.toFOM`. -/
lemma toFOM_def (c : Concept C PEmpty) :
    c.toFOM = match c with
      | .atom a => .atom a
      | .top => .top
      | .and x y => .and x.toFOM y.toFOM
      | .neg x => .neg x.toFOM
      | .existsRole r _ => r.elim
      | .existsUniv x => .ex x.toFOM
      | .dia x => .dia x.toFOM := by
  cases c <;> rfl

/-- Left inverse identity: `toFOM (ofFOM φ) = φ`. -/
@[simp, grind =] theorem toFOM_ofFOM (φ : FirstOrderModal.Formula C) :
    (ofFOM φ : Concept C PEmpty).toFOM = φ := by
  induction φ with
  | atom _ | top => rfl
  | neg _ ih | ex _ ih | dia _ ih => simp [toFOM, ih]
  | and _ _ ih₁ ih₂ => simp [toFOM, ih₁, ih₂]

/-- Right inverse identity on role-free concepts: `ofFOM (toFOM c) = c`. -/
@[simp, grind =] theorem ofFOM_toFOM (c : Concept C PEmpty) :
    ofFOM c.toFOM = c := by
  induction c with
  | atom _ | top => rfl
  | and _ _ ih₁ ih₂ => simp [toFOM, ih₁, ih₂]
  | neg _ ih | existsUniv _ ih | dia _ ih => simp [toFOM, ih]
  | existsRole r _ => exact r.elim

end FOMBridge

end Concept

/-- General concept inclusion (GCI) $C \sqsubseteq D$ in $\mathsf{S5}_{\mathcal{ALC}^u}$. -/
structure ConceptInclusion (C R : Type u) : Type u where
  /-- Left-hand side concept $C$. -/
  lhs : Concept C R
  /-- Right-hand side concept $D$. -/
  rhs : Concept C R
  deriving DecidableEq, Repr

namespace ConceptInclusion

variable {C R : Type u} {C' R' : Type v}

/-- Default concept inclusion $\top \sqsubseteq \top$. -/
instance instInhabited : Inhabited (ConceptInclusion C R) := ⟨⟨.top, .top⟩⟩

/-- Every concept-inclusion type is nontrivial. -/
instance instNontrivial : Nontrivial (ConceptInclusion C R) :=
  ⟨⟨⟨.top, .top⟩, ⟨.top, .neg .top⟩, by intro h; cases h⟩⟩

/-- Signature set $\mathrm{sig}(C \sqsubseteq D) = \mathrm{sig}(C) \cup \mathrm{sig}(D)$. -/
def sigSet (ci : ConceptInclusion C R) : Set (C ⊕ R) :=
  ci.lhs.sigSet ∪ ci.rhs.sigSet

/-- Definitional expansion of `ConceptInclusion.sigSet`. -/
lemma sigSet_def (ci : ConceptInclusion C R) :
    ci.sigSet = ci.lhs.sigSet ∪ ci.rhs.sigSet := rfl

/-- Unfolding characterization of `ConceptInclusion.sigSet`. -/
@[simp, grind =] theorem sigSet_mk (c d : Concept C R) :
    ({ lhs := c, rhs := d } : ConceptInclusion C R).sigSet = c.sigSet ∪ d.sigSet := rfl

/-- Finite signature of a concept inclusion. -/
def sig [DecidableEq C] [DecidableEq R] (ci : ConceptInclusion C R) : Finset (C ⊕ R) :=
  ci.lhs.sig ∪ ci.rhs.sig

/-- Definitional expansion of `ConceptInclusion.sig`. -/
lemma sig_def [DecidableEq C] [DecidableEq R] (ci : ConceptInclusion C R) :
    ci.sig = ci.lhs.sig ∪ ci.rhs.sig := rfl

/-- Coercion of `ci.sig` to `Set (C ⊕ R)` equals `ci.sigSet`. -/
@[simp, grind =] theorem coe_sig [DecidableEq C] [DecidableEq R] (ci : ConceptInclusion C R) :
    (ci.sig : Set (C ⊕ R)) = ci.sigSet := by
  simp [sig_def, sigSet_def]

/-- Equivalence between membership in `ci.sigSet` and membership in `ci.sig`. -/
theorem mem_sigSet_iff_mem_sig [DecidableEq C] [DecidableEq R] {ci : ConceptInclusion C R}
    {x : C ⊕ R} : x ∈ ci.sigSet ↔ x ∈ ci.sig := by
  rw [← coe_sig]; rfl

/-- Functorial renaming on concept inclusions. -/
def mapNames (fC : C → C') (fR : R → R') (ci : ConceptInclusion C R) :
    ConceptInclusion C' R' :=
  ⟨ci.lhs.mapNames fC fR, ci.rhs.mapNames fC fR⟩

/-- Definitional expansion of `ConceptInclusion.mapNames`. -/
lemma mapNames_def (fC : C → C') (fR : R → R') (ci : ConceptInclusion C R) :
    ci.mapNames fC fR = ⟨ci.lhs.mapNames fC fR, ci.rhs.mapNames fC fR⟩ := rfl

/-- Renaming along `id` fixes every concept inclusion. -/
@[simp, grind =] theorem mapNames_id (ci : ConceptInclusion C R) : ci.mapNames id id = ci := by
  cases ci; simp [mapNames_def]

/-- Signature set of `ci.mapNames fC fR`. -/
@[simp, grind =] theorem sigSet_mapNames (fC : C → C') (fR : R → R') (ci : ConceptInclusion C R) :
    (ci.mapNames fC fR).sigSet = Sum.map fC fR '' ci.sigSet := by
  simp [mapNames_def, sigSet_def, Set.image_union]

/-- Concept encoding $\forall U. (\neg C \sqcup D)$ of a concept inclusion $C \sqsubseteq D$. -/
def toConcept (ci : ConceptInclusion C R) : Concept C R :=
  Concept.forallUniv (ci.lhs.neg.or ci.rhs)

/-- Definitional expansion of `ConceptInclusion.toConcept`. -/
lemma toConcept_def (ci : ConceptInclusion C R) :
    ci.toConcept = Concept.forallUniv (ci.lhs.neg.or ci.rhs) := rfl

/-- Signature set of `ci.toConcept` equals `ci.sigSet`. -/
@[simp, grind =] theorem sigSet_toConcept (ci : ConceptInclusion C R) :
    ci.toConcept.sigSet = ci.sigSet := by
  simp [toConcept_def, sigSet_def]

/-- Non-vacuity witness for `ConceptInclusion.sigSet`. -/
theorem exists_nontrivial_sigSet :
    ∃ ci : ConceptInclusion ℕ ℕ, (Sum.inl 0) ∈ ci.sigSet ∧ (Sum.inr 1) ∈ ci.sigSet :=
  ⟨⟨.atom 0, .existsRole 1 .top⟩, Or.inl rfl, Or.inr (Or.inl rfl)⟩

end ConceptInclusion

/-- Finite $\mathsf{S5}_{\mathcal{ALC}^u}$ ontology (TBox), represented as a finite set of
concept inclusions. -/
abbrev Ontology (C R : Type u) := Finset (ConceptInclusion C R)

namespace Ontology

variable {C R : Type u}

/-- Signature set
$\mathrm{sig}(\mathcal{O}) = \bigcup_{\alpha \in \mathcal{O}} \mathrm{sig}(\alpha)$
of an ontology. -/
def sigSet (O : Ontology C R) : Set (C ⊕ R) :=
  ⋃ α ∈ (O : Set (ConceptInclusion C R)), α.sigSet

/-- Definitional expansion of `Ontology.sigSet`. -/
lemma sigSet_def (O : Ontology C R) :
    O.sigSet = ⋃ α ∈ (O : Set (ConceptInclusion C R)), α.sigSet := rfl

/-- Membership characterization for `Ontology.sigSet`. -/
@[simp, grind =] theorem mem_sigSet_iff {O : Ontology C R} {x : C ⊕ R} :
    x ∈ O.sigSet ↔ ∃ α ∈ O, x ∈ α.sigSet := by
  simp [sigSet_def]

/-- Signature set of the empty ontology is empty. -/
@[simp, grind =] theorem sigSet_empty : (∅ : Ontology C R).sigSet = ∅ := by
  ext x; simp

/-- Signature set of `insert α O`. -/
@[simp, grind =] theorem sigSet_insert [DecidableEq C] [DecidableEq R] (α : ConceptInclusion C R)
    (O : Ontology C R) : (insert α O).sigSet = α.sigSet ∪ O.sigSet := by
  ext x; simp

/-- Signature set of `O₁ ∪ O₂`. -/
@[simp, grind =] theorem sigSet_union [DecidableEq C] [DecidableEq R] (O₁ O₂ : Ontology C R) :
    (O₁ ∪ O₂).sigSet = O₁.sigSet ∪ O₂.sigSet := by
  ext x
  simp only [mem_sigSet_iff, Finset.mem_union, Set.mem_union]
  constructor
  · rintro ⟨α, h₁ | h₂, hx⟩
    · exact Or.inl ⟨α, h₁, hx⟩
    · exact Or.inr ⟨α, h₂, hx⟩
  · rintro (⟨α, h₁, hx⟩ | ⟨α, h₂, hx⟩)
    · exact ⟨α, Or.inl h₁, hx⟩
    · exact ⟨α, Or.inr h₂, hx⟩

/-- Finite signature $\mathrm{sig}(\mathcal{O}) : \mathrm{Finset}\,(C \oplus R)$ of an
ontology. -/
def sig [DecidableEq C] [DecidableEq R] (O : Ontology C R) : Finset (C ⊕ R) :=
  O.biUnion ConceptInclusion.sig

/-- Definitional expansion of `Ontology.sig`. -/
lemma sig_def [DecidableEq C] [DecidableEq R] (O : Ontology C R) :
    O.sig = O.biUnion ConceptInclusion.sig := rfl

/-- Membership characterization for `Ontology.sig`. -/
@[simp, grind =] theorem mem_sig_iff [DecidableEq C] [DecidableEq R] {O : Ontology C R}
    {x : C ⊕ R} : x ∈ O.sig ↔ ∃ α ∈ O, x ∈ α.sig := by
  simp [sig_def]

/-- Coercion of `O.sig` to `Set (C ⊕ R)` equals `O.sigSet`. -/
@[simp, grind =] theorem coe_sig [DecidableEq C] [DecidableEq R] (O : Ontology C R) :
    (O.sig : Set (C ⊕ R)) = O.sigSet := by
  ext x; simp [ConceptInclusion.mem_sigSet_iff_mem_sig]

/-- Equivalence between membership in `O.sigSet` and membership in `O.sig`. -/
theorem mem_sigSet_iff_mem_sig [DecidableEq C] [DecidableEq R] {O : Ontology C R} {x : C ⊕ R} :
    x ∈ O.sigSet ↔ x ∈ O.sig := by
  rw [← coe_sig]; rfl

/-- Every finite ontology has a finite signature set. -/
theorem sigSet_finite (O : Ontology C R) : O.sigSet.Finite := by
  classical
  rw [← coe_sig]
  exact Finset.finite_toSet O.sig

/-- Internalized ontology concept
$\mathcal{O}^c \coloneqq \bigsqcap_{C \sqsubseteq D \in \mathcal{O}} \forall U. (\neg C \sqcup D)$.
-/
noncomputable def toConcept (O : Ontology C R) : Concept C R :=
  Concept.conjList (O.toList.map ConceptInclusion.toConcept)

/-- Definitional expansion of `Ontology.toConcept`. -/
lemma toConcept_def (O : Ontology C R) :
    O.toConcept = Concept.conjList (O.toList.map ConceptInclusion.toConcept) := rfl

/-- Empty ontology encodes to `.top`. -/
@[simp, grind =] theorem toConcept_empty : (∅ : Ontology C R).toConcept = .top := by
  simp [toConcept_def]

/-- Signature set of `O.toConcept` equals `O.sigSet`. -/
@[simp, grind =] theorem sigSet_toConcept (O : Ontology C R) : O.toConcept.sigSet = O.sigSet := by
  ext x; simp [toConcept_def, Finset.mem_toList]

/-- Non-vacuity witness for `Ontology.toConcept` and `Ontology.sigSet`. -/
theorem exists_nontrivial_toConcept :
    ∃ O : Ontology ℕ ℕ, O.toConcept ≠ .top ∧ (Sum.inl 0) ∈ O.sigSet := by
  refine ⟨{⟨.atom 0, .atom 1⟩}, ?_, ?_⟩
  · intro h
    have hsig : ({⟨.atom 0, .atom 1⟩} : Ontology ℕ ℕ).toConcept.sigSet =
        (Concept.top : Concept ℕ ℕ).sigSet := congrArg Concept.sigSet h
    rw [sigSet_toConcept, Concept.sigSet_top] at hsig
    have hmem : (Sum.inl 0 : ℕ ⊕ ℕ) ∈ ({⟨.atom 0, .atom 1⟩} : Ontology ℕ ℕ).sigSet := by simp
    rw [hsig] at hmem
    exact hmem
  · simp

end Ontology

end ALCS
