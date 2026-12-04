module

public import Mathlib.ModelTheory.Semantics

/-!
# The Logic of Functional Dependence and the Guarded Fragment

This module develops the syntax, dependence-model semantics, and compositional translation linking
the Logic of Functional Dependence ($\mathrm{LFD}$) and the equality-free Guarded Fragment
($\mathrm{GF}$) of first-order logic over a first-order language $L$.

## Main declarations

- `FirstOrder.Language.AgreeOn`, `FirstOrder.Language.agreeSet`: agreement of variable assignments
  $s, s' : V \to M$ on a finite set of variables $X \subseteq V$, and the finite agreement set
  $V^{s, s'} = \{v \in V \mid s(v) = s'(v)\}$.
- `FirstOrder.Language.LFDFormula`: syntax of $\mathrm{LFD}$ formulas with relational atoms,
  explicit local functional dependence atoms $D_X y$, Boolean connectives, and local existential
  dependence quantifiers $\mathbb{E}_X \varphi$, together with derived connectives (`bot`, `or`,
  `imp`, `iff`, `forallDep`, `bigAnd`, `bigOr`, `finsetAnd`, `finsetOr`, `depClique`, `mutualDep`),
  free variables (`LFDFormula.freeVars`), relational vocabulary (`LFDFormula.relVocab`),
  quantifier-free and dependence-free predicates (`LFDFormula.IsQuantifierFree`,
  `LFDFormula.IsDepFree`), and syntactic size (`LFDFormula.size`).
- `FirstOrder.Language.DepSpace`, `FirstOrder.Language.DepModel`: dependence models
  $\mathbb{M} = (M, A)$ consisting of a nonempty set $A \subseteq M^V$ of admissible assignments
  over an $L$-structure $M$.
- `FirstOrder.Language.LFDFormula.Realize`, `FirstOrder.Language.LFDFormula.realize_congr`:
  dependence-model satisfaction relation $\mathbb{M}, s \models \varphi$ and variable locality.
- `FirstOrder.Language.DepModel.ofStructure`,
  `FirstOrder.Language.DepModel.realize_dep_ofStructure_iff`: full-assignment dependence models
  $F(M) = (M, M^V)$ induced by standard structures and characterization of $D_X y$ on $F(M)$.
- `FirstOrder.Language.DepModel.IsDistinguished`, `FirstOrder.Language.DepModel.toDistinguished`,
  `FirstOrder.Language.DepModel.realize_toDistinguished_iff`: distinguished dependence models where
  distinct variables have disjoint value ranges, and the canonical distinguished lift $\mathbb{M}^d$
  preserving $\mathrm{LFD}$ truth.
- `FirstOrder.Language.GFGuard`, `FirstOrder.Language.GFFormula`: atomic relational guards and
  guarded-fragment formulas with guarded existential quantification
  $\exists Y (G \land \varphi)$, free variables (`GFFormula.freeVars`), well-guardedness
  (`GFFormula.WellGuarded`), self-guardedness (`GFFormula.IsSelfGuarded`), standard semantics
  (`GFFormula.Realize`), and variable locality (`GFFormula.realize_congr`).
- `FirstOrder.Language.GFFormula.toLFD`, `FirstOrder.Language.GFFormula.toLFDHat`,
  `FirstOrder.Language.DepModel.toStructure`: the compositional variable-indexed translation
  $\tau_\rho : \mathrm{GF} \to \mathrm{LFD}$, the fixed-variable translation
  $\widehat{\tau} : \mathrm{GF} \to \mathrm{LFD}$, and the model transformation $G(\mathbb{M})$.
- `FirstOrder.Language.DepModel.realize_toLFD_iff_toStructure_realize`: equivalence
  $\mathbb{M}, s \models \tau_\rho(\varphi) \iff G(\mathbb{M}), s \circ \rho \models \varphi$ for
  distinguished dependence models $\mathbb{M}$ and well-guarded $\mathrm{GF}$ formulas $\varphi$.
- `FirstOrder.Language.DepModel.distinguishedOfStructure`,
  `FirstOrder.Language.GFFormula.realize_toStructure_distinguishedOfStructure_iff`,
  `FirstOrder.Language.GFFormula.realize_toLFD_distinguishedOfStructure_iff`,
  `FirstOrder.Language.GFFormula.isSatisfiable_iff_exists_toLFD_isSatisfiable`: the distinguished
  dependence model associated to a standard structure, invariance of $\mathrm{GF}$ satisfaction
  between $M$ and $G(\mathbb{M}_d)$, and the resulting equisatisfiability reduction between
  $\mathrm{GF}$ and $\mathrm{LFD}$.
-/

@[expose] public section

namespace FirstOrder.Language

universe u v w w' z

section AgreeOn

variable {V : Type w} {Var : Type w'} {M : Type z}

/-- Two variable assignments $s, s' : V \to M$ agree on a finite set of variables $X \subseteq V$
(written $s =_X s'$) if $s(v) = s'(v)$ for all $v \in X$. -/
def AgreeOn (X : Finset V) (s s' : V → M) : Prop := ∀ v ∈ X, s v = s' v

theorem agreeOn_def (X : Finset V) (s s' : V → M) :
    AgreeOn X s s' ↔ ∀ v ∈ X, s v = s' v := Iff.rfl
@[simp] theorem agreeOn_empty (s s' : V → M) : AgreeOn (∅ : Finset V) s s' :=
  fun _ hv ↦ False.elim (Finset.notMem_empty _ hv)
@[simp, grind =] theorem agreeOn_singleton (v : V) (s s' : V → M) :
    AgreeOn ({v} : Finset V) s s' ↔ s v = s' v := by simp [AgreeOn]

variable [DecidableEq V] in
@[simp, grind =] theorem agreeOn_insert (v : V) (X : Finset V) (s s' : V → M) :
    AgreeOn (insert v X) s s' ↔ s v = s' v ∧ AgreeOn X s s' := by simp [AgreeOn, forall_eq_or_imp]

variable [DecidableEq V] in
@[simp, grind =] theorem agreeOn_union (X Y : Finset V) (s s' : V → M) :
    AgreeOn (X ∪ Y) s s' ↔ AgreeOn X s s' ∧ AgreeOn Y s s' := by simp [AgreeOn, or_imp, forall_and]

@[refl, simp] theorem agreeOn_refl (X : Finset V) (s : V → M) : AgreeOn X s s := fun _ _ ↦ rfl
theorem AgreeOn.symm {X : Finset V} {s s' : V → M} (h : AgreeOn X s s') : AgreeOn X s' s :=
  fun v hv ↦ (h v hv).symm
theorem agreeOn_comm (X : Finset V) (s s' : V → M) : AgreeOn X s s' ↔ AgreeOn X s' s :=
  ⟨AgreeOn.symm, AgreeOn.symm⟩
theorem AgreeOn.trans {X : Finset V} {s₁ s₂ s₃ : V → M}
    (h₁₂ : AgreeOn X s₁ s₂) (h₂₃ : AgreeOn X s₂ s₃) : AgreeOn X s₁ s₃ :=
  fun v hv ↦ (h₁₂ v hv).trans (h₂₃ v hv)
theorem AgreeOn.mono {X Y : Finset V} {s s' : V → M} (hXY : X ⊆ Y) (h : AgreeOn Y s s') :
    AgreeOn X s s' := fun v hv ↦ h v (hXY hv)

variable [DecidableEq V] in
@[simp, grind =] theorem agreeOn_image (X : Finset Var) (ρ : Var → V) (s s' : V → M) :
    AgreeOn (X.image ρ) s s' ↔ AgreeOn X (s ∘ ρ) (s' ∘ ρ) := by simp [AgreeOn]

/-- For assignments $s, s' : V \to M$ over a finite variable type $V$, `agreeSet s s'` is the
finite set $V^{s, s'} = \{v \in V \mid s(v) = s'(v)\}$ of variables on which $s$ and $s'$ agree. -/
def agreeSet [Fintype V] [DecidableEq M] (s s' : V → M) : Finset V :=
  Finset.univ.filter (fun v ↦ s v = s' v)

theorem agreeSet_def [Fintype V] [DecidableEq M] (s s' : V → M) :
    agreeSet s s' = Finset.univ.filter (fun v ↦ s v = s' v) := rfl
@[simp, grind =] theorem mem_agreeSet [Fintype V] [DecidableEq M] {s s' : V → M} {v : V} :
    v ∈ agreeSet s s' ↔ s v = s' v := by simp [agreeSet]
@[simp] theorem agreeSet_self [Fintype V] [DecidableEq M] (s : V → M) :
    agreeSet s s = Finset.univ := by ext v; simp [agreeSet]
theorem agreeSet_comm [Fintype V] [DecidableEq M] (s s' : V → M) :
    agreeSet s s' = agreeSet s' s := by ext v; simp [agreeSet, eq_comm]
@[simp, grind =] theorem subset_agreeSet_iff [Fintype V] [DecidableEq M]
    {X : Finset V} {s s' : V → M} : X ⊆ agreeSet s s' ↔ AgreeOn X s s' := by
  simp [Finset.subset_iff, AgreeOn]
theorem agreeOn_agreeSet [Fintype V] [DecidableEq M] (s s' : V → M) :
    AgreeOn (agreeSet s s') s s' := subset_agreeSet_iff.mp Finset.Subset.rfl

end AgreeOn

/-! ### Syntax of the Logic of Functional Dependence (`LFDFormula`) -/

/-- Formulas of the Logic of Functional Dependence ($\mathrm{LFD}$) over a first-order language $L$
and variable type $V$. -/
inductive LFDFormula (L : Language.{u, v}) (V : Type w) : Type (max u v w)
  /-- The propositional constant $\top$. -/
  | top : LFDFormula L V
  /-- An $n$-ary relational atom $R(v_1, \ldots, v_n)$. -/
  | rel {n : ℕ} (R : L.Relations n) (ts : Fin n → V) : LFDFormula L V
  /-- A local functional dependence atom $D_X y$ asserting that $y$ is locally determined by $X$. -/
  | dep (X : Finset V) (y : V) : LFDFormula L V
  /-- Boolean negation $\neg \varphi$. -/
  | not (φ : LFDFormula L V) : LFDFormula L V
  /-- Boolean conjunction $\varphi \land \psi$. -/
  | and (φ ψ : LFDFormula L V) : LFDFormula L V
  /-- Local existential dependence quantifier $\mathbb{E}_X \varphi$ varying variables outside
  $X$. -/
  | existsDep (X : Finset V) (φ : LFDFormula L V) : LFDFormula L V

namespace LFDFormula

variable {L : Language.{u, v}} {V : Type w}

/-- The falsity constant $\bot := \neg \top$ in $\mathrm{LFD}$. -/
def bot : LFDFormula L V := .not .top
theorem bot_def : (bot : LFDFormula L V) = .not .top := rfl

/-- Disjunction $\varphi \lor \psi := \neg (\neg \varphi \land \neg \psi)$ in $\mathrm{LFD}$. -/
def or (φ ψ : LFDFormula L V) : LFDFormula L V := .not (.and (.not φ) (.not ψ))
theorem or_def (φ ψ : LFDFormula L V) : φ.or ψ = .not (.and (.not φ) (.not ψ)) := rfl

/-- Material implication $\varphi \to \psi := \neg (\varphi \land \neg \psi)$ in $\mathrm{LFD}$. -/
def imp (φ ψ : LFDFormula L V) : LFDFormula L V := .not (.and φ (.not ψ))
theorem imp_def (φ ψ : LFDFormula L V) : φ.imp ψ = .not (.and φ (.not ψ)) := rfl

/-- Bi-implication $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$ in
$\mathrm{LFD}$. -/
def iff (φ ψ : LFDFormula L V) : LFDFormula L V := .and (.imp φ ψ) (.imp ψ φ)
theorem iff_def (φ ψ : LFDFormula L V) : φ.iff ψ = .and (.imp φ ψ) (.imp ψ φ) := rfl

/-- Universal dependence quantifier $\mathbb{A}_X \varphi := \neg \mathbb{E}_X \neg \varphi$ in
$\mathrm{LFD}$. -/
def forallDep (X : Finset V) (φ : LFDFormula L V) : LFDFormula L V :=
  .not (.existsDep X (.not φ))
theorem forallDep_def (X : Finset V) (φ : LFDFormula L V) :
    forallDep X φ = .not (.existsDep X (.not φ)) := rfl

/-- Finite conjunction $\bigwedge_{\varphi \in l} \varphi$ over a list of $\mathrm{LFD}$
formulas. -/
def bigAnd (l : List (LFDFormula L V)) : LFDFormula L V := l.foldr .and .top
theorem bigAnd_def (l : List (LFDFormula L V)) : bigAnd l = l.foldr .and .top := rfl
@[simp, grind =] theorem bigAnd_nil : (bigAnd [] : LFDFormula L V) = .top := rfl
@[simp, grind =] theorem bigAnd_cons (φ : LFDFormula L V) (l : List (LFDFormula L V)) :
    bigAnd (φ :: l) = .and φ (bigAnd l) := rfl

/-- Finite disjunction $\bigvee_{\varphi \in l} \varphi$ over a list of $\mathrm{LFD}$
formulas. -/
def bigOr (l : List (LFDFormula L V)) : LFDFormula L V := l.foldr .or .bot
theorem bigOr_def (l : List (LFDFormula L V)) : bigOr l = l.foldr .or .bot := rfl
@[simp, grind =] theorem bigOr_nil : (bigOr [] : LFDFormula L V) = .bot := rfl
@[simp, grind =] theorem bigOr_cons (φ : LFDFormula L V) (l : List (LFDFormula L V)) :
    bigOr (φ :: l) = .or φ (bigOr l) := rfl

/-- Finite conjunction $\bigwedge_{i \in S} f(i)$ indexed by a `Finset`. -/
noncomputable def finsetAnd {ι : Type*} (S : Finset ι) (f : ι → LFDFormula L V) :
    LFDFormula L V := bigAnd (S.toList.map f)
theorem finsetAnd_def {ι : Type*} (S : Finset ι) (f : ι → LFDFormula L V) :
    finsetAnd S f = bigAnd (S.toList.map f) := rfl

/-- Finite disjunction $\bigvee_{i \in S} f(i)$ indexed by a `Finset`. -/
noncomputable def finsetOr {ι : Type*} (S : Finset ι) (f : ι → LFDFormula L V) :
    LFDFormula L V := bigOr (S.toList.map f)
theorem finsetOr_def {ι : Type*} (S : Finset ι) (f : ι → LFDFormula L V) :
    finsetOr S f = bigOr (S.toList.map f) := rfl

/-- Set-level functional dependence shorthand $D_X Y := \bigwedge_{y \in Y} D_X y$. -/
noncomputable def depClique (X Y : Finset V) : LFDFormula L V := finsetAnd Y (fun y ↦ .dep X y)
theorem depClique_def (X Y : Finset V) :
    depClique (L := L) X Y = finsetAnd Y (fun y ↦ .dep X y) := rfl

/-- Pairwise mutual single-variable dependence
$\bigwedge_{x \in X} \bigwedge_{x' \in X} D_{\{x\}} x'$ across a finite variable set $X$. -/
noncomputable def mutualDep (X : Finset V) : LFDFormula L V :=
  finsetAnd X (fun x ↦ finsetAnd X (fun x' ↦ .dep {x} x'))
theorem mutualDep_def (X : Finset V) :
    mutualDep (L := L) X = finsetAnd X (fun x ↦ finsetAnd X (fun x' ↦ .dep {x} x')) := rfl

section FreeVars
variable [DecidableEq V]

/-- Free variables of an $\mathrm{LFD}$ formula $\varphi$. -/
def freeVars : LFDFormula L V → Finset V
  | .top => ∅
  | .rel _ ts => Finset.univ.image ts
  | .dep X y => insert y X
  | .not φ => φ.freeVars
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .existsDep X _ => X

@[simp, grind =] theorem freeVars_top : (.top : LFDFormula L V).freeVars = ∅ := rfl
@[simp, grind =] theorem freeVars_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → V) :
    (rel R ts).freeVars = Finset.univ.image ts := rfl
@[simp, grind =] theorem freeVars_dep (X : Finset V) (y : V) :
    (dep X y : LFDFormula L V).freeVars = insert y X := rfl
@[simp, grind =] theorem freeVars_not (φ : LFDFormula L V) : (not φ).freeVars = φ.freeVars := rfl
@[simp, grind =] theorem freeVars_and (φ ψ : LFDFormula L V) :
    (and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] theorem freeVars_existsDep (X : Finset V) (φ : LFDFormula L V) :
    (existsDep X φ).freeVars = X := rfl
@[simp, grind =] theorem freeVars_bot : (bot : LFDFormula L V).freeVars = ∅ := rfl
@[simp, grind =] theorem freeVars_or (φ ψ : LFDFormula L V) :
    (φ.or ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] theorem freeVars_imp (φ ψ : LFDFormula L V) :
    (φ.imp ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] theorem freeVars_forallDep (X : Finset V) (φ : LFDFormula L V) :
    (forallDep X φ).freeVars = X := rfl

end FreeVars

/-- The set of relation symbols (bundled with arity) occurring in an $\mathrm{LFD}$ formula. -/
def relVocab : LFDFormula L V → Set (Σ n, L.Relations n)
  | .top => ∅
  | .rel R _ => {⟨_, R⟩}
  | .dep _ _ => ∅
  | .not φ => φ.relVocab
  | .and φ ψ => φ.relVocab ∪ ψ.relVocab
  | .existsDep _ φ => φ.relVocab

@[simp, grind =] theorem relVocab_top : (.top : LFDFormula L V).relVocab = ∅ := rfl
@[simp, grind =] theorem relVocab_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → V) :
    (rel R ts).relVocab = {⟨n, R⟩} := rfl
@[simp, grind =] theorem relVocab_dep (X : Finset V) (y : V) :
    (dep X y : LFDFormula L V).relVocab = ∅ := rfl
@[simp, grind =] theorem relVocab_not (φ : LFDFormula L V) : (not φ).relVocab = φ.relVocab := rfl
@[simp, grind =] theorem relVocab_and (φ ψ : LFDFormula L V) :
    (and φ ψ).relVocab = φ.relVocab ∪ ψ.relVocab := rfl
@[simp, grind =] theorem relVocab_existsDep (X : Finset V) (φ : LFDFormula L V) :
    (existsDep X φ).relVocab = φ.relVocab := rfl
@[simp, grind =] theorem relVocab_bot : (bot : LFDFormula L V).relVocab = ∅ := rfl
@[simp, grind =] theorem relVocab_or (φ ψ : LFDFormula L V) :
    (φ.or ψ).relVocab = φ.relVocab ∪ ψ.relVocab := rfl
@[simp, grind =] theorem relVocab_imp (φ ψ : LFDFormula L V) :
    (φ.imp ψ).relVocab = φ.relVocab ∪ ψ.relVocab := rfl
@[simp, grind =] theorem relVocab_forallDep (X : Finset V) (φ : LFDFormula L V) :
    (forallDep X φ).relVocab = φ.relVocab := rfl

/-- An $\mathrm{LFD}$ formula is quantifier-free if it contains no occurrences of `existsDep`. -/
def IsQuantifierFree : LFDFormula L V → Prop
  | .top => True
  | .rel _ _ => True
  | .dep _ _ => True
  | .not φ => φ.IsQuantifierFree
  | .and φ ψ => φ.IsQuantifierFree ∧ ψ.IsQuantifierFree
  | .existsDep _ _ => False

@[simp] theorem isQuantifierFree_top : (.top : LFDFormula L V).IsQuantifierFree := trivial
@[simp] theorem isQuantifierFree_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → V) :
    (rel R ts).IsQuantifierFree := trivial
@[simp] theorem isQuantifierFree_dep (X : Finset V) (y : V) :
    (dep X y : LFDFormula L V).IsQuantifierFree := trivial
@[simp, grind =] theorem isQuantifierFree_not (φ : LFDFormula L V) :
    (not φ).IsQuantifierFree ↔ φ.IsQuantifierFree := Iff.rfl
@[simp, grind =] theorem isQuantifierFree_and (φ ψ : LFDFormula L V) :
    (and φ ψ).IsQuantifierFree ↔ φ.IsQuantifierFree ∧ ψ.IsQuantifierFree := Iff.rfl
@[simp] theorem not_isQuantifierFree_existsDep (X : Finset V) (φ : LFDFormula L V) :
    ¬ (existsDep X φ).IsQuantifierFree := not_false

/-- An $\mathrm{LFD}$ formula is dependence-free (belonging to the dual $\mathrm{CRS}$ fragment) if
it contains no `dep` atoms. -/
def IsDepFree : LFDFormula L V → Prop
  | .top => True
  | .rel _ _ => True
  | .dep _ _ => False
  | .not φ => φ.IsDepFree
  | .and φ ψ => φ.IsDepFree ∧ ψ.IsDepFree
  | .existsDep _ φ => φ.IsDepFree

@[simp] theorem isDepFree_top : (.top : LFDFormula L V).IsDepFree := trivial
@[simp] theorem isDepFree_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → V) :
    (rel R ts).IsDepFree := trivial
@[simp] theorem not_isDepFree_dep (X : Finset V) (y : V) :
    ¬ (dep X y : LFDFormula L V).IsDepFree := not_false
@[simp, grind =] theorem isDepFree_not (φ : LFDFormula L V) :
    (not φ).IsDepFree ↔ φ.IsDepFree := Iff.rfl
@[simp, grind =] theorem isDepFree_and (φ ψ : LFDFormula L V) :
    (and φ ψ).IsDepFree ↔ φ.IsDepFree ∧ ψ.IsDepFree := Iff.rfl
@[simp, grind =] theorem isDepFree_existsDep (X : Finset V) (φ : LFDFormula L V) :
    (existsDep X φ).IsDepFree ↔ φ.IsDepFree := Iff.rfl
@[simp] theorem isDepFree_bot : (bot : LFDFormula L V).IsDepFree := trivial
@[simp, grind =] theorem isDepFree_or (φ ψ : LFDFormula L V) :
    (φ.or ψ).IsDepFree ↔ φ.IsDepFree ∧ ψ.IsDepFree := Iff.rfl
@[simp, grind =] theorem isDepFree_bigOr (l : List (LFDFormula L V)) :
    (bigOr l).IsDepFree ↔ ∀ φ ∈ l, φ.IsDepFree := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]
@[simp, grind =] theorem isDepFree_finsetOr {ι : Type*} (S : Finset ι) (f : ι → LFDFormula L V) :
    (finsetOr S f).IsDepFree ↔ ∀ i ∈ S, (f i).IsDepFree := by simp [finsetOr]

/-- Syntactic size (number of AST nodes) of an $\mathrm{LFD}$ formula. -/
def size : LFDFormula L V → ℕ
  | .top => 1
  | .rel _ _ => 1
  | .dep _ _ => 1
  | .not φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .existsDep _ φ => φ.size + 1

@[simp, grind =] theorem size_top : (.top : LFDFormula L V).size = 1 := rfl
@[simp, grind =] theorem size_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → V) :
    (rel R ts).size = 1 := rfl
@[simp, grind =] theorem size_dep (X : Finset V) (y : V) :
    (dep X y : LFDFormula L V).size = 1 := rfl
@[simp, grind =] theorem size_not (φ : LFDFormula L V) : (not φ).size = φ.size + 1 := rfl
@[simp, grind =] theorem size_and (φ ψ : LFDFormula L V) :
    (and φ ψ).size = φ.size + ψ.size + 1 := rfl
@[simp, grind =] theorem size_existsDep (X : Finset V) (φ : LFDFormula L V) :
    (existsDep X φ).size = φ.size + 1 := rfl
theorem size_pos (φ : LFDFormula L V) : 0 < φ.size := by cases φ <;> simp [size]

end LFDFormula

/-! ### Dependence Models (`DepModel`) and $\mathrm{LFD}$ Semantics (`LFDFormula.Realize`) -/

/-- A dependence assignment space (dependence model) $\mathbb{M} = (M, A)$ over a first-order
$L$-structure $M$ and variable type $V$, consisting of a nonempty team $A \subseteq M^V$ of
admissible variable assignments. -/
@[ext]
structure DepSpace (L : Language.{u, v}) (V : Type w) (M : Type z) [L.Structure M] where
  /-- The team $A \subseteq M^V$ of admissible variable assignments. -/
  admissible : Set (V → M)
  /-- The set of admissible variable assignments is nonempty. -/
  admissible_nonempty : admissible.Nonempty

/-- A dependence model $\mathbb{M} = (M, A)$ over a first-order $L$-structure $M$ and variable
type $V$. -/
abbrev DepModel (L : Language.{u, v}) (V : Type w) (M : Type z) [L.Structure M] := DepSpace L V M

namespace LFDFormula

variable {L : Language.{u, v}} {V : Type w} {M : Type z} [L.Structure M]

/-- Satisfaction $\mathbb{M}, s \models \varphi$ of an $\mathrm{LFD}$ formula $\varphi$ in a
dependence model $\mathbb{M}$ at an assignment $s : V \to M$. -/
def Realize (𝕄 : DepModel L V M) (s : V → M) : LFDFormula L V → Prop
  | .top => True
  | .rel R ts => Structure.RelMap R (s ∘ ts)
  | .dep X y => ∀ s' ∈ 𝕄.admissible, AgreeOn X s s' → s y = s' y
  | .not φ => ¬ φ.Realize 𝕄 s
  | .and φ ψ => φ.Realize 𝕄 s ∧ ψ.Realize 𝕄 s
  | .existsDep X φ => ∃ s' ∈ 𝕄.admissible, AgreeOn X s s' ∧ φ.Realize 𝕄 s'

@[simp] theorem realize_top (𝕄 : DepModel L V M) (s : V → M) :
    (.top : LFDFormula L V).Realize 𝕄 s := trivial
@[simp, grind =] theorem realize_rel (𝕄 : DepModel L V M) (s : V → M) {n : ℕ} (R : L.Relations n)
    (ts : Fin n → V) : (rel R ts).Realize 𝕄 s ↔ Structure.RelMap R (s ∘ ts) := Iff.rfl
@[simp, grind =] theorem realize_dep (𝕄 : DepModel L V M) (s : V → M) (X : Finset V) (y : V) :
    (dep X y).Realize 𝕄 s ↔ ∀ s' ∈ 𝕄.admissible, AgreeOn X s s' → s y = s' y := Iff.rfl
@[simp, grind =] theorem realize_not (𝕄 : DepModel L V M) (s : V → M) (φ : LFDFormula L V) :
    (not φ).Realize 𝕄 s ↔ ¬ φ.Realize 𝕄 s := Iff.rfl
@[simp, grind =] theorem realize_and (𝕄 : DepModel L V M) (s : V → M) (φ ψ : LFDFormula L V) :
    (and φ ψ).Realize 𝕄 s ↔ φ.Realize 𝕄 s ∧ ψ.Realize 𝕄 s := Iff.rfl
@[simp, grind =] theorem realize_existsDep (𝕄 : DepModel L V M) (s : V → M) (X : Finset V)
    (φ : LFDFormula L V) :
    (existsDep X φ).Realize 𝕄 s ↔
      ∃ s' ∈ 𝕄.admissible, AgreeOn X s s' ∧ φ.Realize 𝕄 s' := Iff.rfl
@[simp] theorem realize_bot (𝕄 : DepModel L V M) (s : V → M) :
    ¬ (bot : LFDFormula L V).Realize 𝕄 s := fun h ↦ h trivial
@[simp, grind =] theorem realize_or (𝕄 : DepModel L V M) (s : V → M) (φ ψ : LFDFormula L V) :
    (φ.or ψ).Realize 𝕄 s ↔ φ.Realize 𝕄 s ∨ ψ.Realize 𝕄 s := by
  simp [or, imp_iff_not_or]
@[simp, grind =] theorem realize_imp (𝕄 : DepModel L V M) (s : V → M) (φ ψ : LFDFormula L V) :
    (φ.imp ψ).Realize 𝕄 s ↔ (φ.Realize 𝕄 s → ψ.Realize 𝕄 s) := by simp [imp]
@[simp, grind =] theorem realize_iff (𝕄 : DepModel L V M) (s : V → M) (φ ψ : LFDFormula L V) :
    (φ.iff ψ).Realize 𝕄 s ↔ (φ.Realize 𝕄 s ↔ ψ.Realize 𝕄 s) := by
  simp [iff, _root_.iff_iff_implies_and_implies]
@[simp, grind =] theorem realize_forallDep (𝕄 : DepModel L V M) (s : V → M) (X : Finset V)
    (φ : LFDFormula L V) :
    (forallDep X φ).Realize 𝕄 s ↔
      ∀ s' ∈ 𝕄.admissible, AgreeOn X s s' → φ.Realize 𝕄 s' := by simp [forallDep]
@[simp, grind =] theorem realize_bigAnd (𝕄 : DepModel L V M) (s : V → M)
    (l : List (LFDFormula L V)) :
    (bigAnd l).Realize 𝕄 s ↔ ∀ φ ∈ l, φ.Realize 𝕄 s := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]
@[simp, grind =] theorem realize_bigOr (𝕄 : DepModel L V M) (s : V → M)
    (l : List (LFDFormula L V)) :
    (bigOr l).Realize 𝕄 s ↔ ∃ φ ∈ l, φ.Realize 𝕄 s := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]
@[simp, grind =] theorem realize_finsetAnd {ι : Type*} (𝕄 : DepModel L V M) (s : V → M)
    (S : Finset ι) (f : ι → LFDFormula L V) :
    (finsetAnd S f).Realize 𝕄 s ↔ ∀ i ∈ S, (f i).Realize 𝕄 s := by simp [finsetAnd]
@[simp, grind =] theorem realize_finsetOr {ι : Type*} (𝕄 : DepModel L V M) (s : V → M)
    (S : Finset ι) (f : ι → LFDFormula L V) :
    (finsetOr S f).Realize 𝕄 s ↔ ∃ i ∈ S, (f i).Realize 𝕄 s := by simp [finsetOr]
@[simp, grind =] theorem realize_depClique (𝕄 : DepModel L V M) (s : V → M) (X Y : Finset V) :
    (depClique X Y).Realize 𝕄 s ↔
      ∀ y ∈ Y, ∀ s' ∈ 𝕄.admissible, AgreeOn X s s' → s y = s' y := by simp [depClique]
@[simp, grind =] theorem realize_mutualDep (𝕄 : DepModel L V M) (s : V → M) (X : Finset V) :
    (mutualDep X).Realize 𝕄 s ↔
      ∀ x ∈ X, ∀ x' ∈ X, ∀ s' ∈ 𝕄.admissible, s x = s' x → s x' = s' x' := by simp [mutualDep]

/-- The $\mathrm{LFD}$ Projection Law: $D_X y$ holds at every assignment whenever $y \in X$. -/
theorem realize_dep_of_mem (𝕄 : DepModel L V M) (s : V → M) {X : Finset V} {y : V}
    (hy : y ∈ X) : (dep X y).Realize 𝕄 s := fun _ _ h ↦ h y hy

/-- The $\mathrm{LFD}$ Transitivity Law: if $D_X Y$ and $D_Y Z$ hold at $s$, then $D_X Z$ holds at
$s$. -/
theorem realize_depClique_trans (𝕄 : DepModel L V M) (s : V → M) {X Y Z : Finset V}
    (hXY : (depClique X Y).Realize 𝕄 s) (hYZ : (depClique Y Z).Realize 𝕄 s) :
    (depClique X Z).Realize 𝕄 s := by
  rw [realize_depClique] at hXY hYZ ⊢
  exact fun z hz s' hs' hX ↦ hYZ z hz s' hs' fun y hy ↦ hXY y hy s' hs' hX

variable [DecidableEq V] in
/-- **Variable Locality for $\mathrm{LFD}$**: the truth value of an $\mathrm{LFD}$ formula $\varphi$
at an assignment $s$ depends only on the restriction of $s$ to `φ.freeVars`. -/
theorem realize_congr {𝕄 : DepModel L V M} {φ : LFDFormula L V} {s s' : V → M}
    (h : AgreeOn φ.freeVars s s') : φ.Realize 𝕄 s ↔ φ.Realize 𝕄 s' := by
  induction φ with
  | top => rfl
  | rel R ts =>
    have hts : s ∘ ts = s' ∘ ts :=
      funext fun i ↦ h (ts i) (Finset.mem_image_of_mem ts (Finset.mem_univ i))
    simp [hts]
  | dep X y =>
    simp only [freeVars_dep, agreeOn_insert] at h
    simp only [realize_dep, h.1]
    exact forall₂_congr fun t _ ↦ by
      rw [show AgreeOn X s t ↔ AgreeOn X s' t from ⟨h.2.symm.trans, h.2.trans⟩]
  | not φ ih => exact not_congr (ih h)
  | and φ ψ ihφ ihψ =>
    simp only [freeVars_and, agreeOn_union] at h
    exact and_congr (ihφ h.1) (ihψ h.2)
  | existsDep X φ _ =>
    simp only [freeVars_existsDep] at h
    exact exists_congr fun t ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
      ⟨h.symm.trans, h.trans⟩

/-- An $\mathrm{LFD}$ formula $\varphi$ over $L$ and $V$ is satisfiable if there exist an
$L$-structure $M$, a dependence model $\mathbb{M}$ on $M$, and an admissible assignment
$s \in \mathbb{M}.\mathrm{admissible}$ such that $\mathbb{M}, s \models \varphi$. -/
def IsSatisfiable (φ : LFDFormula L V) : Prop :=
  ∃ (M : Type w) (_ : L.Structure M) (𝕄 : DepModel L V M), ∃ s ∈ 𝕄.admissible, φ.Realize 𝕄 s

theorem isSatisfiable_def (φ : LFDFormula L V) :
    φ.IsSatisfiable ↔
      ∃ (M : Type w) (_ : L.Structure M) (𝕄 : DepModel L V M),
        ∃ s ∈ 𝕄.admissible, φ.Realize 𝕄 s := Iff.rfl

/-- Semantic consequence $\varphi \models_{\mathrm{LFD}} \psi$ between $\mathrm{LFD}$ formulas over
all dependence models and admissible assignments. -/
def Entails (φ ψ : LFDFormula L V) : Prop :=
  ∀ (M : Type w) [L.Structure M] (𝕄 : DepModel L V M),
    ∀ s ∈ 𝕄.admissible, φ.Realize 𝕄 s → ψ.Realize 𝕄 s

theorem entails_def (φ ψ : LFDFormula L V) :
    φ.Entails ψ ↔
      ∀ (M : Type w) [L.Structure M] (𝕄 : DepModel L V M),
        ∀ s ∈ 𝕄.admissible, φ.Realize 𝕄 s → ψ.Realize 𝕄 s := Iff.rfl

end LFDFormula

/-! ### Full-Assignment Standard Models (`DepModel.ofStructure`) -/

namespace DepModel

variable (L : Language.{u, v}) (V : Type w) (M : Type z) [L.Structure M]

/-- The full-assignment dependence model $F(M) = (M, M^V)$ induced by a nonempty standard
first-order $L$-structure $M$, in which every assignment $s : V \to M$ is admissible. -/
def ofStructure [Nonempty M] : DepModel L V M where
  admissible := Set.univ
  admissible_nonempty := ⟨fun _ ↦ Classical.arbitrary M, Set.mem_univ _⟩

variable {L V M}

@[simp, grind =] theorem admissible_ofStructure [Nonempty M] :
    (ofStructure L V M).admissible = Set.univ := rfl
theorem mem_admissible_ofStructure [Nonempty M] (s : V → M) :
    s ∈ (ofStructure L V M).admissible := Set.mem_univ s

/-- In the full-assignment dependence model $F(M) = (M, M^V)$, a dependence atom $D_X y$ holds at an
assignment $s$ if and only if $y \in X$ or the domain $M$ is a subsingleton. -/
theorem realize_dep_ofStructure_iff [Nonempty M] (X : Finset V) (y : V) (s : V → M) :
    (LFDFormula.dep X y : LFDFormula L V).Realize (ofStructure L V M) s ↔
      y ∈ X ∨ Subsingleton M := by
  classical
  constructor
  · intro h
    by_cases hy : y ∈ X
    · exact Or.inl hy
    · refine Or.inr ⟨fun a b ↦ ?_⟩
      let s₁ : V → M := fun v ↦ if v = y then a else s v
      let s₂ : V → M := fun v ↦ if v = y then b else s v
      have h₁ : AgreeOn X s s₁ := fun v hv ↦ by simp [s₁, show v ≠ y from fun e ↦ hy (e ▸ hv)]
      have h₂ : AgreeOn X s s₂ := fun v hv ↦ by simp [s₂, show v ≠ y from fun e ↦ hy (e ▸ hv)]
      have ha : s y = a := by simpa [s₁] using h s₁ (Set.mem_univ s₁) h₁
      have hb : s y = b := by simpa [s₂] using h s₂ (Set.mem_univ s₂) h₂
      exact ha.symm.trans hb
  · rintro (hy | hSub)
    · exact LFDFormula.realize_dep_of_mem _ s hy
    · exact fun s' _ _ ↦ Subsingleton.elim (s y) (s' y)

/-! ### Distinguished Dependence Models (`DepModel.IsDistinguished`, Proposition 2.9) -/

/-- A dependence model $\mathbb{M} = (M, A)$ is *distinguished* if distinct variables have disjoint
value ranges across all admissible assignments: whenever $s, s' \in A$ and $s(u) = s'(v)$, we have
$u = v$. -/
def IsDistinguished (𝕄 : DepModel L V M) : Prop :=
  ∀ s ∈ 𝕄.admissible, ∀ s' ∈ 𝕄.admissible, ∀ u v : V, s u = s' v → u = v

theorem isDistinguished_def (𝕄 : DepModel L V M) :
    𝕄.IsDistinguished ↔
      ∀ s ∈ 𝕄.admissible, ∀ s' ∈ 𝕄.admissible, ∀ u v : V, s u = s' v → u = v := Iff.rfl

theorem IsDistinguished.eq_of_eq {𝕄 : DepModel L V M} (hDist : 𝕄.IsDistinguished)
    {s s' : V → M} (hs : s ∈ 𝕄.admissible) (hs' : s' ∈ 𝕄.admissible) {u v : V}
    (h : s u = s' v) : u = v := hDist s hs s' hs' u v h

theorem IsDistinguished.injective {𝕄 : DepModel L V M} (hDist : 𝕄.IsDistinguished)
    {s : V → M} (hs : s ∈ 𝕄.admissible) : Function.Injective s :=
  fun _ _ huv ↦ hDist.eq_of_eq hs hs huv

variable (L V M) in
/-- The lifted $L$-structure on $M \times V$ pulling relational interpretations back along
`Prod.fst : M × V → M`, used for the distinguished model transformation $\mathbb{M} \mapsto
\mathbb{M}^d$. -/
@[instance_reducible]
noncomputable def liftDistinguishedStructure [Nonempty V] : L.Structure (M × V) where
  funMap f d := (Structure.funMap f (Prod.fst ∘ d), Classical.arbitrary V)
  RelMap R d := Structure.RelMap R (Prod.fst ∘ d)

attribute [local instance] liftDistinguishedStructure

/-- The variable-tagged assignment $s^d : v \mapsto (s(v), v)$ in $M \times V$. -/
def tagAssignment (s : V → M) : V → M × V := fun v ↦ (s v, v)

@[simp, grind =] theorem tagAssignment_apply (s : V → M) (v : V) :
    tagAssignment s v = (s v, v) := rfl
@[simp, grind =] theorem fst_comp_tagAssignment (s : V → M) :
    Prod.fst ∘ tagAssignment s = s := rfl
@[simp, grind =] theorem agreeOn_tagAssignment_iff (X : Finset V) (s s' : V → M) :
    AgreeOn X (tagAssignment s) (tagAssignment s') ↔ AgreeOn X s s' := by
  simp [AgreeOn, tagAssignment]

/-- The distinguished dependence model $\mathbb{M}^d = (M \times V, \{s^d \mid s \in A\})$
associated to any dependence model $\mathbb{M} = (M, A)$. -/
noncomputable def toDistinguished (𝕄 : DepModel L V M) [Nonempty V] : DepModel L V (M × V) where
  admissible := tagAssignment '' 𝕄.admissible
  admissible_nonempty := 𝕄.admissible_nonempty.image tagAssignment

/-- For any dependence model $\mathbb{M}$, its variable-tagged lift $\mathbb{M}^d$ is a
distinguished dependence model. -/
theorem isDistinguished_toDistinguished (𝕄 : DepModel L V M) [Nonempty V] :
    𝕄.toDistinguished.IsDistinguished := by
  rintro _ ⟨s, _, rfl⟩ _ ⟨s', _, rfl⟩ _ _ huv
  exact congrArg Prod.snd huv

/-- **Distinguished Model Property of $\mathrm{LFD}$**: every dependence model $\mathbb{M}$
satisfies the exact same $\mathrm{LFD}$ formulas at $s \in \mathbb{M}.\mathrm{admissible}$ as its
distinguished lift $\mathbb{M}^d$ at $s^d$. -/
@[simp, grind =]
theorem realize_toDistinguished_iff (𝕄 : DepModel L V M) [Nonempty V]
    (s : V → M) (φ : LFDFormula L V) :
    φ.Realize 𝕄.toDistinguished (tagAssignment s) ↔ φ.Realize 𝕄 s := by
  induction φ generalizing s with
  | top => rfl
  | rel R ts => rfl
  | dep X y => simp [LFDFormula.Realize, toDistinguished]
  | not φ ih => exact not_congr (ih s)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ s) (ihψ s)
  | existsDep X φ ih =>
    simp only [LFDFormula.Realize, toDistinguished, Set.mem_image, exists_exists_and_eq_and,
      agreeOn_tagAssignment_iff]
    exact exists_congr fun s' ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ih s'

end DepModel

/-- An $\mathrm{LFD}$ formula is satisfiable in a dependence model if and only if it is satisfiable
in a distinguished dependence model. -/
theorem LFDFormula.isSatisfiable_iff_exists_distinguished {L : Language.{u, v}} {V : Type w}
    [Nonempty V] (φ : LFDFormula L V) :
    φ.IsSatisfiable ↔
      ∃ (M : Type w) (_ : L.Structure M) (𝕄 : DepModel L V M),
        𝕄.IsDistinguished ∧ ∃ s ∈ 𝕄.admissible, φ.Realize 𝕄 s := by
  constructor
  · rintro ⟨M, _, 𝕄, s, hs, hφ⟩
    let _ : L.Structure (M × V) := DepModel.liftDistinguishedStructure L V M
    exact ⟨M × V, inferInstance, 𝕄.toDistinguished, 𝕄.isDistinguished_toDistinguished,
      DepModel.tagAssignment s, Set.mem_image_of_mem _ hs,
      (𝕄.realize_toDistinguished_iff s φ).mpr hφ⟩
  · rintro ⟨M, _, 𝕄, _, s, hs, hφ⟩
    exact ⟨M, inferInstance, 𝕄, s, hs, hφ⟩

/-! ### Guarded Fragment Syntax and Semantics (`GFGuard`, `GFFormula`) -/

/-- An atomic relational guard $G = R(x_1, \ldots, x_n)$ in the Guarded Fragment over a language $L$
and variable type `Var`. -/
structure GFGuard (L : Language.{u, v}) (Var : Type w') : Type (max u v w') where
  /-- Arity $n$ of the guard relation symbol. -/
  n : ℕ
  /-- The $n$-ary relation symbol $R \in L.\mathrm{Relations}\ n$. -/
  R : L.Relations n
  /-- The tuple of argument variables $(x_1, \ldots, x_n)$. -/
  ts : Fin n → Var

namespace GFGuard

variable {L : Language.{u, v}} {Var : Type w'} {V : Type w} {M : Type z}

/-- The finite set of variables occurring in an atomic guard $G = R(x_1, \ldots, x_n)$. -/
def vars [DecidableEq Var] (G : GFGuard L Var) : Finset Var := Finset.univ.image G.ts

variable [DecidableEq Var] in
theorem vars_def (G : GFGuard L Var) : G.vars = Finset.univ.image G.ts := rfl
variable [DecidableEq Var] in
@[simp, grind =] theorem mem_vars {G : GFGuard L Var} {x : Var} :
    x ∈ G.vars ↔ ∃ i : Fin G.n, G.ts i = x := by simp [vars]
variable [DecidableEq Var] in
theorem ts_mem_vars (G : GFGuard L Var) (i : Fin G.n) : G.ts i ∈ G.vars :=
  Finset.mem_image_of_mem G.ts (Finset.mem_univ i)

/-- Standard first-order satisfaction $M, g \models G$ of an atomic guard $G$ at an assignment
$g : \mathrm{Var} \to M$. -/
def Realize [L.Structure M] (g : Var → M) (G : GFGuard L Var) : Prop :=
  Structure.RelMap G.R (g ∘ G.ts)

theorem realize_def [L.Structure M] (g : Var → M) (G : GFGuard L Var) :
    G.Realize g ↔ Structure.RelMap G.R (g ∘ G.ts) := Iff.rfl
@[simp, grind =] theorem realize_mk [L.Structure M] (g : Var → M) {n : ℕ} (R : L.Relations n)
    (ts : Fin n → Var) : (GFGuard.mk n R ts).Realize g ↔ Structure.RelMap R (g ∘ ts) := Iff.rfl

variable [DecidableEq Var] in
/-- Variable locality for an atomic guard $G$. -/
theorem realize_congr [L.Structure M] {G : GFGuard L Var} {g g' : Var → M}
    (h : AgreeOn G.vars g g') : G.Realize g ↔ G.Realize g' := by
  have hts : g ∘ G.ts = g' ∘ G.ts := funext fun i ↦ h (G.ts i) (G.ts_mem_vars i)
  simp [Realize, hts]

/-- Translation of an atomic guard $G = R(x_1, \ldots, x_n)$ along a variable map
$\rho : \mathrm{Var} \to V$ to the $\mathrm{LFD}$ relational atom
$R(\rho(x_1), \ldots, \rho(x_n))$. -/
def toLFD (ρ : Var → V) (G : GFGuard L Var) : LFDFormula L V := .rel G.R (ρ ∘ G.ts)

theorem toLFD_def (ρ : Var → V) (G : GFGuard L Var) : G.toLFD ρ = .rel G.R (ρ ∘ G.ts) := rfl
@[simp, grind =] theorem realize_toLFD [L.Structure M] (𝕄 : DepModel L V M) (s : V → M)
    (ρ : Var → V) (G : GFGuard L Var) :
    (G.toLFD ρ).Realize 𝕄 s ↔ G.Realize (s ∘ ρ) := Iff.rfl
@[simp] theorem isDepFree_toLFD (ρ : Var → V) (G : GFGuard L Var) :
    (G.toLFD ρ).IsDepFree := trivial

end GFGuard

/-- Formulas of the equality-free Guarded Fragment ($\mathrm{GF}$) over a first-order language $L$
and variable type `Var`. -/
inductive GFFormula (L : Language.{u, v}) (Var : Type w') : Type (max u v w')
  /-- The propositional constant $\top$. -/
  | top : GFFormula L Var
  /-- An $n$-ary relational atom $R(x_1, \ldots, x_n)$. -/
  | rel {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) : GFFormula L Var
  /-- Boolean negation $\neg \varphi$. -/
  | not (φ : GFFormula L Var) : GFFormula L Var
  /-- Boolean conjunction $\varphi \land \psi$. -/
  | and (φ ψ : GFFormula L Var) : GFFormula L Var
  /-- Guarded existential quantification $\exists Y (G \land \varphi)$ binding the finite variable
  set $Y$ under the atomic guard $G$. -/
  | existsGuarded (Y : Finset Var) (G : GFGuard L Var) (φ : GFFormula L Var) : GFFormula L Var

namespace GFFormula

variable {L : Language.{u, v}} {Var : Type w'} {V : Type w} {M : Type z}

/-- The falsity constant $\bot := \neg \top$ in $\mathrm{GF}$. -/
def bot : GFFormula L Var := .not .top
theorem bot_def : (bot : GFFormula L Var) = .not .top := rfl

/-- Disjunction $\varphi \lor \psi := \neg (\neg \varphi \land \neg \psi)$ in $\mathrm{GF}$. -/
def or (φ ψ : GFFormula L Var) : GFFormula L Var := .not (.and (.not φ) (.not ψ))
theorem or_def (φ ψ : GFFormula L Var) : φ.or ψ = .not (.and (.not φ) (.not ψ)) := rfl

/-- Material implication $\varphi \to \psi := \neg (\varphi \land \neg \psi)$ in $\mathrm{GF}$. -/
def imp (φ ψ : GFFormula L Var) : GFFormula L Var := .not (.and φ (.not ψ))
theorem imp_def (φ ψ : GFFormula L Var) : φ.imp ψ = .not (.and φ (.not ψ)) := rfl

/-- Bi-implication $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land (\psi \to \varphi)$ in
$\mathrm{GF}$. -/
def iff (φ ψ : GFFormula L Var) : GFFormula L Var := .and (.imp φ ψ) (.imp ψ φ)
theorem iff_def (φ ψ : GFFormula L Var) : φ.iff ψ = .and (.imp φ ψ) (.imp ψ φ) := rfl

/-- Guarded universal quantification $\forall Y (G \to \varphi) := \neg \exists Y (G \land \neg
\varphi)$ in $\mathrm{GF}$. -/
def forallGuarded (Y : Finset Var) (G : GFGuard L Var) (φ : GFFormula L Var) : GFFormula L Var :=
  .not (.existsGuarded Y G (.not φ))
theorem forallGuarded_def (Y : Finset Var) (G : GFGuard L Var) (φ : GFFormula L Var) :
    forallGuarded Y G φ = .not (.existsGuarded Y G (.not φ)) := rfl

section DecidableVar
variable [DecidableEq Var]

/-- Free variables of a $\mathrm{GF}$ formula $\varphi$. -/
def freeVars : GFFormula L Var → Finset Var
  | .top => ∅
  | .rel _ ts => Finset.univ.image ts
  | .not φ => φ.freeVars
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .existsGuarded Y G φ => (G.vars ∪ φ.freeVars) \ Y

@[simp, grind =] theorem freeVars_top : (.top : GFFormula L Var).freeVars = ∅ := rfl
@[simp, grind =] theorem freeVars_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) :
    (rel R ts).freeVars = Finset.univ.image ts := rfl
@[simp, grind =] theorem freeVars_not (φ : GFFormula L Var) : (not φ).freeVars = φ.freeVars := rfl
@[simp, grind =] theorem freeVars_and (φ ψ : GFFormula L Var) :
    (and φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] theorem freeVars_existsGuarded (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) : (existsGuarded Y G φ).freeVars = (G.vars ∪ φ.freeVars) \ Y := rfl
@[simp, grind =] theorem freeVars_bot : (bot : GFFormula L Var).freeVars = ∅ := rfl
@[simp, grind =] theorem freeVars_or (φ ψ : GFFormula L Var) :
    (φ.or ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] theorem freeVars_imp (φ ψ : GFFormula L Var) :
    (φ.imp ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] theorem freeVars_forallGuarded (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) : (forallGuarded Y G φ).freeVars = (G.vars ∪ φ.freeVars) \ Y := rfl

/-- A $\mathrm{GF}$ formula is *well-guarded* if at every guarded existential quantifier
$\exists Y (G \land \varphi)$, both the free variables of the body $\varphi$ and the quantified
variables $Y$ are contained in the guard variables `G.vars`. -/
def WellGuarded : GFFormula L Var → Prop
  | .top => True
  | .rel _ _ => True
  | .not φ => φ.WellGuarded
  | .and φ ψ => φ.WellGuarded ∧ ψ.WellGuarded
  | .existsGuarded Y G φ => φ.freeVars ⊆ G.vars ∧ Y ⊆ G.vars ∧ φ.WellGuarded

@[simp] theorem wellGuarded_top : (.top : GFFormula L Var).WellGuarded := trivial
@[simp] theorem wellGuarded_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) :
    (rel R ts).WellGuarded := trivial
@[simp, grind =] theorem wellGuarded_not (φ : GFFormula L Var) :
    (not φ).WellGuarded ↔ φ.WellGuarded := Iff.rfl
@[simp, grind =] theorem wellGuarded_and (φ ψ : GFFormula L Var) :
    (and φ ψ).WellGuarded ↔ φ.WellGuarded ∧ ψ.WellGuarded := Iff.rfl
@[simp, grind =] theorem wellGuarded_existsGuarded (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) :
    (existsGuarded Y G φ).WellGuarded ↔
      φ.freeVars ⊆ G.vars ∧ Y ⊆ G.vars ∧ φ.WellGuarded := Iff.rfl

/-- Maximum number of distinct variables occurring in any guard atom inside a $\mathrm{GF}$
formula. -/
def maxGuardCard : GFFormula L Var → ℕ
  | .top => 0
  | .rel _ _ => 0
  | .not φ => φ.maxGuardCard
  | .and φ ψ => max φ.maxGuardCard ψ.maxGuardCard
  | .existsGuarded _ G φ => max G.vars.card φ.maxGuardCard

@[simp, grind =] theorem maxGuardCard_top : (.top : GFFormula L Var).maxGuardCard = 0 := rfl
@[simp, grind =] theorem maxGuardCard_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) :
    (rel R ts).maxGuardCard = 0 := rfl
@[simp, grind =] theorem maxGuardCard_not (φ : GFFormula L Var) :
    (not φ).maxGuardCard = φ.maxGuardCard := rfl
@[simp, grind =] theorem maxGuardCard_and (φ ψ : GFFormula L Var) :
    (and φ ψ).maxGuardCard = max φ.maxGuardCard ψ.maxGuardCard := rfl
@[simp, grind =] theorem maxGuardCard_existsGuarded (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) :
    (existsGuarded Y G φ).maxGuardCard = max G.vars.card φ.maxGuardCard := rfl

end DecidableVar

/-- A $\mathrm{GF}$ formula is *self-guarded* if it is either a relational atom or a guarded
existential formula $\exists Y (G \land \varphi)$. -/
def IsSelfGuarded : GFFormula L Var → Prop
  | .top => False
  | .rel _ _ => True
  | .not _ => False
  | .and _ _ => False
  | .existsGuarded _ _ _ => True

@[simp] theorem not_isSelfGuarded_top : ¬ (.top : GFFormula L Var).IsSelfGuarded := not_false
@[simp] theorem isSelfGuarded_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) :
    (rel R ts).IsSelfGuarded := trivial
@[simp] theorem not_isSelfGuarded_not (φ : GFFormula L Var) : ¬ (not φ).IsSelfGuarded := not_false
@[simp] theorem not_isSelfGuarded_and (φ ψ : GFFormula L Var) :
    ¬ (and φ ψ).IsSelfGuarded := not_false
@[simp] theorem isSelfGuarded_existsGuarded (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) : (existsGuarded Y G φ).IsSelfGuarded := trivial

/-- The relational vocabulary (set of relation symbols with arity) occurring in a $\mathrm{GF}$
formula. -/
def relVocab : GFFormula L Var → Set (Σ n, L.Relations n)
  | .top => ∅
  | .rel R _ => {⟨_, R⟩}
  | .not φ => φ.relVocab
  | .and φ ψ => φ.relVocab ∪ ψ.relVocab
  | .existsGuarded _ G φ => {⟨G.n, G.R⟩} ∪ φ.relVocab

@[simp, grind =] theorem relVocab_top : (.top : GFFormula L Var).relVocab = ∅ := rfl
@[simp, grind =] theorem relVocab_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) :
    (rel R ts).relVocab = {⟨n, R⟩} := rfl
@[simp, grind =] theorem relVocab_not (φ : GFFormula L Var) : (not φ).relVocab = φ.relVocab := rfl
@[simp, grind =] theorem relVocab_and (φ ψ : GFFormula L Var) :
    (and φ ψ).relVocab = φ.relVocab ∪ ψ.relVocab := rfl
@[simp, grind =] theorem relVocab_existsGuarded (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) : (existsGuarded Y G φ).relVocab = {⟨G.n, G.R⟩} ∪ φ.relVocab := rfl

/-- Standard first-order satisfaction $M, g \models \varphi$ of a $\mathrm{GF}$ formula $\varphi$ in
an $L$-structure $M$ at an assignment $g : \mathrm{Var} \to M$. -/
def Realize [L.Structure M] (g : Var → M) : GFFormula L Var → Prop
  | .top => True
  | .rel R ts => Structure.RelMap R (g ∘ ts)
  | .not φ => ¬ φ.Realize g
  | .and φ ψ => φ.Realize g ∧ ψ.Realize g
  | .existsGuarded Y G φ =>
      ∃ g' : Var → M, (∀ z ∉ Y, g' z = g z) ∧ G.Realize g' ∧ φ.Realize g'

@[simp] theorem realize_top [L.Structure M] (g : Var → M) :
    (.top : GFFormula L Var).Realize g := trivial
@[simp, grind =] theorem realize_rel [L.Structure M] (g : Var → M) {n : ℕ} (R : L.Relations n)
    (ts : Fin n → Var) : (rel R ts).Realize g ↔ Structure.RelMap R (g ∘ ts) := Iff.rfl
@[simp, grind =] theorem realize_not [L.Structure M] (g : Var → M) (φ : GFFormula L Var) :
    (not φ).Realize g ↔ ¬ φ.Realize g := Iff.rfl
@[simp, grind =] theorem realize_and [L.Structure M] (g : Var → M) (φ ψ : GFFormula L Var) :
    (and φ ψ).Realize g ↔ φ.Realize g ∧ ψ.Realize g := Iff.rfl
@[simp, grind =] theorem realize_existsGuarded [L.Structure M] (g : Var → M) (Y : Finset Var)
    (G : GFGuard L Var) (φ : GFFormula L Var) :
    (existsGuarded Y G φ).Realize g ↔
      ∃ g' : Var → M, (∀ z ∉ Y, g' z = g z) ∧ G.Realize g' ∧ φ.Realize g' := Iff.rfl
@[simp] theorem realize_bot [L.Structure M] (g : Var → M) :
    ¬ (bot : GFFormula L Var).Realize g := fun h ↦ h trivial
@[simp, grind =] theorem realize_or [L.Structure M] (g : Var → M) (φ ψ : GFFormula L Var) :
    (φ.or ψ).Realize g ↔ φ.Realize g ∨ ψ.Realize g := by
  simp [or, imp_iff_not_or]
@[simp, grind =] theorem realize_imp [L.Structure M] (g : Var → M) (φ ψ : GFFormula L Var) :
    (φ.imp ψ).Realize g ↔ (φ.Realize g → ψ.Realize g) := by simp [imp]
@[simp, grind =] theorem realize_iff [L.Structure M] (g : Var → M) (φ ψ : GFFormula L Var) :
    (φ.iff ψ).Realize g ↔ (φ.Realize g ↔ ψ.Realize g) := by
  simp [iff, _root_.iff_iff_implies_and_implies]
@[simp, grind =] theorem realize_forallGuarded [L.Structure M] (g : Var → M) (Y : Finset Var)
    (G : GFGuard L Var) (φ : GFFormula L Var) :
    (forallGuarded Y G φ).Realize g ↔
      ∀ g' : Var → M, (∀ z ∉ Y, g' z = g z) → G.Realize g' → φ.Realize g' := by
  simp [forallGuarded]

variable [DecidableEq Var] in
private lemma agreeOn_if_mem_sdiff {Y A : Finset Var} {g' g : Var → M}
    (h : AgreeOn (A \ Y) g g') :
    AgreeOn A g' (fun z ↦ if z ∈ Y then g' z else g z) := fun z hz ↦ by
  by_cases hzY : z ∈ Y
  · simp [hzY]
  · simp [hzY, (h z (Finset.mem_sdiff.mpr ⟨hz, hzY⟩)).symm]

variable [DecidableEq Var] in
/-- **Variable Locality for $\mathrm{GF}$**: the truth value of a $\mathrm{GF}$ formula $\varphi$ at
an assignment $g$ depends only on the restriction of $g$ to `φ.freeVars`. -/
theorem realize_congr [L.Structure M] {φ : GFFormula L Var} {g₁ g₂ : Var → M}
    (h : AgreeOn φ.freeVars g₁ g₂) : φ.Realize g₁ ↔ φ.Realize g₂ := by
  induction φ generalizing g₁ g₂ with
  | top => rfl
  | rel R ts =>
    have hts : g₁ ∘ ts = g₂ ∘ ts :=
      funext fun i ↦ h (ts i) (Finset.mem_image_of_mem ts (Finset.mem_univ i))
    simp [hts]
  | not φ ih => exact not_congr (ih h)
  | and φ ψ ihφ ihψ =>
    simp only [freeVars_and, agreeOn_union] at h
    exact and_congr (ihφ h.1) (ihψ h.2)
  | existsGuarded Y G φ ih =>
    simp only [freeVars_existsGuarded] at h
    have step : ∀ {a b : Var → M}, AgreeOn ((G.vars ∪ φ.freeVars) \ Y) a b →
        (existsGuarded Y G φ).Realize a → (existsGuarded Y G φ).Realize b := by
      rintro a b hab ⟨g', hg', hG, hφ⟩
      have hbg' : AgreeOn ((G.vars ∪ φ.freeVars) \ Y) b g' :=
        fun z hz ↦ (hab z hz).symm.trans (hg' z (Finset.mem_sdiff.mp hz).2).symm
      have hU := agreeOn_if_mem_sdiff hbg'
      refine ⟨fun z ↦ if z ∈ Y then g' z else b z, fun z hz ↦ by simp [hz],
        (G.realize_congr (hU.mono Finset.subset_union_left)).mp hG,
        (ih (hU.mono Finset.subset_union_right)).mp hφ⟩
    exact ⟨step h, step h.symm⟩

variable [DecidableEq Var] in
/-- Guarded existential quantification $\exists Y (G \land \varphi)$ holds at $g$ if and only if
there is an assignment $g'$ agreeing with $g$ on the retained free variables
$(G.\mathrm{vars} \cup \varphi.\mathrm{freeVars}) \setminus Y$ such that $G$ and $\varphi$ hold at
$g'$. -/
theorem realize_existsGuarded_iff_agreeOn [L.Structure M] (g : Var → M) (Y : Finset Var)
    (G : GFGuard L Var) (φ : GFFormula L Var) :
    (existsGuarded Y G φ).Realize g ↔
      ∃ g' : Var → M,
        AgreeOn ((G.vars ∪ φ.freeVars) \ Y) g g' ∧ G.Realize g' ∧ φ.Realize g' := by
  rw [realize_existsGuarded]
  constructor
  · rintro ⟨g', hg', hG, hφ⟩
    exact ⟨g', fun z hz ↦ (hg' z (Finset.mem_sdiff.mp hz).2).symm, hG, hφ⟩
  · rintro ⟨g', hAgree, hG, hφ⟩
    have hU := agreeOn_if_mem_sdiff hAgree
    exact ⟨fun z ↦ if z ∈ Y then g' z else g z, fun z hz ↦ by simp [hz],
      (G.realize_congr (hU.mono Finset.subset_union_left)).mp hG,
      (φ.realize_congr (hU.mono Finset.subset_union_right)).mp hφ⟩

/-- A $\mathrm{GF}$ formula $\varphi$ over $L$ and `Var` is satisfiable on standard models if there
exist a nonempty $L$-structure $M$ and an assignment $g : \mathrm{Var} \to M$ such that
$M, g \models \varphi$. -/
def IsSatisfiable (φ : GFFormula L Var) : Prop :=
  ∃ (M : Type w') (_ : L.Structure M) (_ : Nonempty M) (g : Var → M), φ.Realize g

theorem isSatisfiable_def (φ : GFFormula L Var) :
    φ.IsSatisfiable ↔
      ∃ (M : Type w') (_ : L.Structure M) (_ : Nonempty M) (g : Var → M), φ.Realize g := by rfl

/-- Semantic consequence $\varphi \models_{\mathrm{GF}} \psi$ between $\mathrm{GF}$ formulas over
all standard first-order structures. -/
def Entails (φ ψ : GFFormula L Var) : Prop :=
  ∀ (M : Type w') [L.Structure M] [Nonempty M] (g : Var → M), φ.Realize g → ψ.Realize g

theorem entails_def (φ ψ : GFFormula L Var) :
    φ.Entails ψ ↔
      ∀ (M : Type w') [L.Structure M] [Nonempty M] (g : Var → M), φ.Realize g → ψ.Realize g := by
  rfl

end GFFormula

/-! ### Compositional Translations $\tau_\rho$ (`GFFormula.toLFD`) and $\widehat{\tau}$
(`GFFormula.toLFDHat`), and Model Operation $G(\mathbb{M})$ (`DepModel.toStructure`) -/

section Translation

variable {L : Language.{u, v}} {Var : Type w'} {V : Type w} {M : Type z}

/-- Extension of a variable mapping $\rho : \mathrm{Var} \to V$ on a finite set of bound variables
$Y \subseteq \mathrm{Var}$ by a local rebinding $f : Y \to V$. -/
def extendRho [DecidableEq Var] (ρ : Var → V) (Y : Finset Var) (f : ↥Y → V) : Var → V :=
  fun z ↦ if hz : z ∈ Y then f ⟨z, hz⟩ else ρ z

variable [DecidableEq Var] in
@[simp, grind =]
theorem extendRho_of_mem (ρ : Var → V) (Y : Finset Var) (f : ↥Y → V) {z : Var} (hz : z ∈ Y) :
    extendRho ρ Y f z = f ⟨z, hz⟩ := by simp [extendRho, hz]

variable [DecidableEq Var] in
@[simp, grind =]
theorem extendRho_of_notMem (ρ : Var → V) (Y : Finset Var) (f : ↥Y → V) {z : Var} (hz : z ∉ Y) :
    extendRho ρ Y f z = ρ z := by simp [extendRho, hz]

namespace GFFormula

section ToLFD
variable [DecidableEq Var] [DecidableEq V] [Fintype V]

/-- The compositional translation $\tau_\rho : \mathrm{GF} \to \mathrm{LFD}$ along a variable
substitution $\rho : \mathrm{Var} \to V$, translating guarded existential quantification
$\exists Y (G \land \varphi)$ to the finite disjunction over all rebindings $\rho'$ on $Y$ of
$\mathbb{E}_{\rho(X)} (\tau_{\rho'}(G) \land \tau_{\rho'}(\varphi))$, where
$X = (G.\mathrm{vars} \cup \varphi.\mathrm{freeVars}) \setminus Y$. -/
noncomputable def toLFD (ρ : Var → V) : GFFormula L Var → LFDFormula L V
  | .top => .top
  | .rel R ts => .rel R (ρ ∘ ts)
  | .not φ => .not (φ.toLFD ρ)
  | .and φ ψ => .and (φ.toLFD ρ) (ψ.toLFD ρ)
  | .existsGuarded Y G φ =>
      let X := (G.vars ∪ φ.freeVars) \ Y
      LFDFormula.finsetOr Finset.univ fun f : ↥Y → V ↦
        let ρ' := extendRho ρ Y f
        LFDFormula.existsDep (X.image ρ) (.and (G.toLFD ρ') (φ.toLFD ρ'))

@[simp, grind =] theorem toLFD_top (ρ : Var → V) : (.top : GFFormula L Var).toLFD ρ = .top := rfl
@[simp, grind =] theorem toLFD_rel (ρ : Var → V) {n : ℕ} (R : L.Relations n) (ts : Fin n → Var) :
    (rel R ts).toLFD ρ = .rel R (ρ ∘ ts) := rfl
@[simp, grind =] theorem toLFD_not (ρ : Var → V) (φ : GFFormula L Var) :
    (not φ).toLFD ρ = .not (φ.toLFD ρ) := rfl
@[simp, grind =] theorem toLFD_and (ρ : Var → V) (φ ψ : GFFormula L Var) :
    (and φ ψ).toLFD ρ = .and (φ.toLFD ρ) (ψ.toLFD ρ) := rfl

theorem toLFD_existsGuarded (ρ : Var → V) (Y : Finset Var) (G : GFGuard L Var)
    (φ : GFFormula L Var) :
    (existsGuarded Y G φ).toLFD ρ =
      LFDFormula.finsetOr Finset.univ fun f : ↥Y → V ↦
        LFDFormula.existsDep (((G.vars ∪ φ.freeVars) \ Y).image ρ)
          (.and (G.toLFD (extendRho ρ Y f)) (φ.toLFD (extendRho ρ Y f))) := rfl

/-- The compositional translation $\tau_\rho(\varphi)$ lands in the dependence-atom-free (dual
$\mathrm{CRS}$) fragment of $\mathrm{LFD}$. -/
@[simp]
theorem isDepFree_toLFD (ρ : Var → V) (φ : GFFormula L Var) : (φ.toLFD ρ).IsDepFree := by
  induction φ generalizing ρ with
  | top | rel _ _ => trivial
  | not φ ih => exact ih ρ
  | and φ ψ ihφ ihψ => exact ⟨ihφ ρ, ihψ ρ⟩
  | existsGuarded Y G φ ih =>
    simp only [toLFD_existsGuarded, LFDFormula.isDepFree_finsetOr, LFDFormula.isDepFree_existsDep,
      LFDFormula.isDepFree_and, GFGuard.isDepFree_toLFD, true_and]
    exact fun f _ ↦ ih (extendRho ρ Y f)

@[grind =]
theorem realize_toLFD_existsGuarded [L.Structure M] (𝕄 : DepModel L V M) (s : V → M)
    (ρ : Var → V) (Y : Finset Var) (G : GFGuard L Var) (φ : GFFormula L Var) :
    ((existsGuarded Y G φ).toLFD ρ).Realize 𝕄 s ↔
      ∃ (f : ↥Y → V) (t : V → M),
        t ∈ 𝕄.admissible ∧
          AgreeOn (((G.vars ∪ φ.freeVars) \ Y).image ρ) s t ∧
            G.Realize (t ∘ extendRho ρ Y f) ∧
              (φ.toLFD (extendRho ρ Y f)).Realize 𝕄 t := by
  simp [toLFD_existsGuarded]

end ToLFD

section ToLFDHat
variable [DecidableEq V]

/-- Fixed-variable compositional translation $\widehat{\tau} : \mathrm{GF}(V) \to \mathrm{LFD}(V)$
mapping $\exists Y (G \land \varphi)$ directly to
$\mathbb{E}_{(G.\mathrm{vars} \cup \varphi.\mathrm{freeVars}) \setminus Y} (G \land
\widehat{\tau}(\varphi))$. -/
def toLFDHat : GFFormula L V → LFDFormula L V
  | .top => .top
  | .rel R ts => .rel R ts
  | .not φ => .not φ.toLFDHat
  | .and φ ψ => .and φ.toLFDHat ψ.toLFDHat
  | .existsGuarded Y G φ =>
      .existsDep ((G.vars ∪ φ.freeVars) \ Y) (.and (.rel G.R G.ts) φ.toLFDHat)

@[simp, grind =] theorem toLFDHat_top : (.top : GFFormula L V).toLFDHat = .top := rfl
@[simp, grind =] theorem toLFDHat_rel {n : ℕ} (R : L.Relations n) (ts : Fin n → V) :
    (rel R ts).toLFDHat = .rel R ts := rfl
@[simp, grind =] theorem toLFDHat_not (φ : GFFormula L V) :
    (not φ).toLFDHat = .not φ.toLFDHat := rfl
@[simp, grind =] theorem toLFDHat_and (φ ψ : GFFormula L V) :
    (and φ ψ).toLFDHat = .and φ.toLFDHat ψ.toLFDHat := rfl
@[simp, grind =] theorem toLFDHat_existsGuarded (Y : Finset V) (G : GFGuard L V)
    (φ : GFFormula L V) :
    (existsGuarded Y G φ).toLFDHat =
      .existsDep ((G.vars ∪ φ.freeVars) \ Y) (.and (.rel G.R G.ts) φ.toLFDHat) := rfl

/-- On the full-assignment dependence model $F(M) = (M, M^V)$ induced by any nonempty $L$-structure
$M$, the fixed-variable translation $\widehat{\tau}(\varphi)$ is equivalent to standard
$\mathrm{GF}$ satisfaction of $\varphi$ at every assignment $s : V \to M$. -/
@[simp, grind =]
theorem realize_toLFDHat_ofStructure_iff [L.Structure M] [Nonempty M] (φ : GFFormula L V)
    (s : V → M) :
    φ.toLFDHat.Realize (DepModel.ofStructure L V M) s ↔ φ.Realize s := by
  induction φ generalizing s with
  | top | rel _ _ => rfl
  | not φ ih => exact not_congr (ih s)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ s) (ihψ s)
  | existsGuarded Y G φ ih =>
    rw [toLFDHat_existsGuarded, LFDFormula.realize_existsDep, realize_existsGuarded_iff_agreeOn]
    exact exists_congr fun s' ↦ by simp [GFGuard.Realize, ih s']

end ToLFDHat

end GFFormula

/-! ### The Model Operation $G(\mathbb{M})$ (`DepModel.toStructure`) and Equivalence on
Distinguished Models -/

namespace DepModel

variable [L.Structure M]

/-- The standard model transformation $G(\mathbb{M})$ associated to a dependence model
$\mathbb{M} = (M, A)$, retaining only those relational facts $R(d_1, \ldots, d_n)$ of $M$ whose
elements all lie in the range of a single admissible assignment $s \in A$. -/
@[instance_reducible]
def toStructure (𝕄 : DepModel L V M) : L.Structure M where
  funMap := Structure.funMap
  RelMap R d := Structure.RelMap R d ∧ ∃ s ∈ 𝕄.admissible, ∀ i, d i ∈ Set.range s

@[simp]
theorem toStructure_relMap (𝕄 : DepModel L V M) {n : ℕ} (R : L.Relations n) (d : Fin n → M) :
    @Structure.RelMap L M 𝕄.toStructure n R d ↔
      Structure.RelMap R d ∧ ∃ s ∈ 𝕄.admissible, ∀ i, d i ∈ Set.range s := Iff.rfl

@[simp]
theorem realize_guard_toStructure (𝕄 : DepModel L V M) (g : Var → M) (G : GFGuard L Var) :
    @GFGuard.Realize L Var M 𝕄.toStructure g G ↔
      G.Realize g ∧ ∃ s ∈ 𝕄.admissible, ∀ i : Fin G.n, g (G.ts i) ∈ Set.range s := Iff.rfl

variable [DecidableEq Var] [DecidableEq V] [Fintype V] in
/-- **Fundamental Equivalence Theorem for $\tau_\rho$ and $G(\mathbb{M})$**: for every distinguished
dependence model $\mathbb{M} = (M, A)$, admissible assignment $s \in A$, well-guarded $\mathrm{GF}$
formula $\varphi$, and variable map $\rho : \mathrm{Var} \to V$,
$\mathbb{M}, s \models \tau_\rho(\varphi) \iff G(\mathbb{M}), s \circ \rho \models \varphi$. -/
theorem realize_toLFD_iff_toStructure_realize (𝕄 : DepModel L V M)
    (hDist : 𝕄.IsDistinguished) {s : V → M} (hs : s ∈ 𝕄.admissible)
    {φ : GFFormula L Var} (hφ : φ.WellGuarded) (ρ : Var → V) :
    (φ.toLFD ρ).Realize 𝕄 s ↔
      @GFFormula.Realize L Var M 𝕄.toStructure (s ∘ ρ) φ := by
  induction φ generalizing s ρ with
  | top => rfl
  | rel R ts =>
    simp only [GFFormula.toLFD_rel, LFDFormula.realize_rel, GFFormula.realize_rel,
      toStructure_relMap]
    exact ⟨fun h ↦ ⟨h, s, hs, fun i ↦ ⟨ρ (ts i), rfl⟩⟩, fun h ↦ h.1⟩
  | not φ ih => exact not_congr (ih hs hφ ρ)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ hs hφ.1 ρ) (ihψ hs hφ.2 ρ)
  | existsGuarded Y G φ ih =>
    rcases hφ with ⟨hφ_sub, hY_sub, hφ⟩
    let X : Finset Var := (G.vars ∪ φ.freeVars) \ Y
    rw [GFFormula.realize_toLFD_existsGuarded,
      @GFFormula.realize_existsGuarded_iff_agreeOn L Var M _ 𝕄.toStructure (s ∘ ρ) Y G φ]
    constructor
    · rintro ⟨f, t, ht, hAgree, hG, hφ_t⟩
      let ρ' := extendRho ρ Y f
      refine ⟨t ∘ ρ', fun z hz ↦ ?_, ?_, (ih ht hφ ρ').mp hφ_t⟩
      · simp [ρ', extendRho_of_notMem _ _ _ (Finset.mem_sdiff.mp hz).2,
          hAgree (ρ z) (Finset.mem_image_of_mem ρ hz)]
      · rw [realize_guard_toStructure]
        exact ⟨hG, t, ht, fun i ↦ ⟨ρ' (G.ts i), rfl⟩⟩
    · rintro ⟨g', hAgree, hG_struct, hφ_g'⟩
      rw [realize_guard_toStructure] at hG_struct
      rcases hG_struct with ⟨hG, t, ht, hRange⟩
      have hG_mem : ∀ z ∈ G.vars, ∃ v : V, t v = g' z := fun z hz ↦ by
        rcases GFGuard.mem_vars.mp hz with ⟨i, rfl⟩; exact hRange i
      let f : ↥Y → V := fun y ↦ Classical.choose (hG_mem y.1 (hY_sub y.2))
      have hf : ∀ y : ↥Y, t (f y) = g' y.1 := fun y ↦
        Classical.choose_spec (hG_mem y.1 (hY_sub y.2))
      let ρ' := extendRho ρ Y f
      have hX_sub : X ⊆ G.vars := fun z hz ↦
        (Finset.mem_union.mp (Finset.mem_sdiff.mp hz).1).elim id fun h ↦ hφ_sub h
      have hst_X : ∀ z ∈ X, s (ρ z) = t (ρ z) := fun z hz ↦ by
        obtain ⟨v, hv⟩ := hG_mem z (hX_sub hz)
        have hst : s (ρ z) = t v := (hAgree z hz).trans hv.symm
        exact (hDist.eq_of_eq hs ht hst) ▸ hst
      have hAgree_t_g' : AgreeOn G.vars (t ∘ ρ') g' := fun z hzG ↦ by
        by_cases hzY : z ∈ Y
        · simp [ρ', extendRho_of_mem _ _ _ hzY, hf ⟨z, hzY⟩]
        · have hzX : z ∈ X := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hzG, hzY⟩
          calc
            t (ρ' z) = t (ρ z) := by simp [ρ', extendRho_of_notMem _ _ _ hzY]
            _ = s (ρ z) := (hst_X z hzX).symm
            _ = g' z := hAgree z hzX
      refine ⟨f, t, ht, fun v hv ↦ ?_, (G.realize_congr hAgree_t_g').mpr hG, ?_⟩
      · rcases Finset.mem_image.mp hv with ⟨z, hz, rfl⟩; exact hst_X z hz
      · rw [ih ht hφ ρ']
        exact (@GFFormula.realize_congr L Var M _ 𝕄.toStructure φ (t ∘ ρ') g'
          (hAgree_t_g'.mono hφ_sub)).mpr hφ_g'

/-! ### Distinguished Lift of a Standard Structure (`DepModel.distinguishedOfStructure`) and
Equisatisfiability -/

variable (L V M) in
/-- The distinguished $L$-structure $M'$ on carrier $M \times V$ associated to a standard
$L$-structure $M$, in which a tuple $((m_1, u_1), \ldots, (m_k, u_k))$ belongs to $R^{M'}$ if and
only if $(m_1, \ldots, m_k) \in R^M$ and $m_i \ne m_j \implies u_i \ne u_j$ for all $i, j$. -/
@[instance_reducible]
noncomputable def distinguishedStructure [Nonempty V] : L.Structure (M × V) where
  funMap f d := (Structure.funMap f (Prod.fst ∘ d), Classical.arbitrary V)
  RelMap R d :=
    Structure.RelMap R (Prod.fst ∘ d) ∧ ∀ i j, (d i).1 ≠ (d j).1 → (d i).2 ≠ (d j).2

attribute [local instance] distinguishedStructure

variable (L V M) in
/-- The distinguished dependence model $\mathbb{M}_d = (M \times V, A)$ associated to a nonempty
standard $L$-structure $M$, where
$A = \{t : V \to M \times V \mid \forall v \in V,\ (t(v))_2 = v\}$. -/
noncomputable def distinguishedOfStructure [Nonempty M] [Nonempty V] : DepModel L V (M × V) where
  admissible := {t : V → M × V | ∀ v, (t v).2 = v}
  admissible_nonempty := ⟨fun v ↦ (Classical.arbitrary M, v), fun _ ↦ rfl⟩

@[simp, grind =]
theorem mem_admissible_distinguishedOfStructure [Nonempty M] [Nonempty V] (t : V → M × V) :
    t ∈ (distinguishedOfStructure L V M).admissible ↔ ∀ v, (t v).2 = v := Iff.rfl

/-- The dependence model `distinguishedOfStructure L V M` is distinguished. -/
theorem isDistinguished_distinguishedOfStructure [Nonempty M] [Nonempty V] :
    (distinguishedOfStructure L V M).IsDistinguished := fun _ hs _ hs' u v huv ↦
  (hs u).symm.trans ((congrArg Prod.snd huv).trans (hs' v))

/-- In $G(\mathbb{M}_d)$ for $\mathbb{M}_d = \mathrm{distinguishedOfStructure}\ L\ V\ M$, a tuple
$d : \mathrm{Fin}\ n \to M \times V$ satisfies $R^{G(\mathbb{M}_d)}$ if and only if it satisfies
$R^{M'}$, because every tuple with $(d_i)_1 \ne (d_j)_1 \implies (d_i)_2 \ne (d_j)_2$ lies in the
range of some admissible assignment $t \in \mathbb{M}_d.\mathrm{admissible}$. -/
theorem toStructure_distinguishedOfStructure_relMap [Nonempty M] [Nonempty V]
    {n : ℕ} (R : L.Relations n) (d : Fin n → M × V) :
    @Structure.RelMap L (M × V) (distinguishedOfStructure L V M).toStructure n R d ↔
      Structure.RelMap R (Prod.fst ∘ d) ∧ ∀ i j, (d i).1 ≠ (d j).1 → (d i).2 ≠ (d j).2 := by
  classical
  change (Structure.RelMap R (Prod.fst ∘ d) ∧ ∀ i j, (d i).1 ≠ (d j).1 → (d i).2 ≠ (d j).2) ∧
      (∃ s ∈ (distinguishedOfStructure L V M).admissible, ∀ i, d i ∈ Set.range s) ↔ _
  rw [and_iff_left_iff_imp]
  rintro ⟨_, hSep⟩
  let m₀ : M := Classical.arbitrary M
  let t : V → M × V := fun v ↦
    if h : ∃ i : Fin n, (d i).2 = v then ((d (Classical.choose h)).1, v) else (m₀, v)
  refine ⟨t, fun v ↦ by dsimp [t]; split_ifs <;> rfl, fun i ↦ ⟨(d i).2, ?_⟩⟩
  have hi : ∃ j : Fin n, (d j).2 = (d i).2 := ⟨i, rfl⟩
  have ht_eq : t (d i).2 = ((d (Classical.choose hi)).1, (d i).2) := by simp [t, hi]
  rw [ht_eq]
  refine Prod.ext (by_contra fun hNe ↦ hSep _ i hNe (Classical.choose_spec hi)) rfl

theorem realize_guard_toStructure_distinguishedOfStructure [Nonempty M] [Nonempty V]
    (g : Var → M × V) (G : GFGuard L Var) :
    @GFGuard.Realize L Var (M × V) (distinguishedOfStructure L V M).toStructure g G ↔
      Structure.RelMap G.R (Prod.fst ∘ g ∘ G.ts) ∧
        ∀ i j, (g (G.ts i)).1 ≠ (g (G.ts j)).1 → (g (G.ts i)).2 ≠ (g (G.ts j)).2 :=
  toStructure_distinguishedOfStructure_relMap G.R (g ∘ G.ts)

end DepModel

namespace GFFormula

attribute [local instance] DepModel.distinguishedStructure

/-- Predicate asserting that an assignment $g_d : \mathrm{Var} \to M \times V$ in
$G(\mathbb{M}_d)$ projects onto $g : \mathrm{Var} \to M$ on $S \subseteq \mathrm{Var}$ and assigns
distinct $\mathrm{LFD}$ variable coordinates to variables in $S$ having distinct values under
$g$. -/
def MatchesDistinguished (S : Finset Var) (g_d : Var → M × V) (g : Var → M) : Prop :=
  (∀ x ∈ S, (g_d x).1 = g x) ∧
    (∀ x ∈ S, ∀ y ∈ S, g x ≠ g y → (g_d x).2 ≠ (g_d y).2)

theorem MatchesDistinguished.mono {S₁ S₂ : Finset Var} {g_d : Var → M × V} {g : Var → M}
    (hSub : S₁ ⊆ S₂) (h : MatchesDistinguished S₂ g_d g) :
    MatchesDistinguished S₁ g_d g :=
  ⟨fun x hx ↦ h.1 x (hSub hx), fun x hx y hy ↦ h.2 x (hSub hx) y (hSub hy)⟩

private lemma exists_injection_sdiff_of_card_le [DecidableEq Var] [DecidableEq V] [Fintype V]
    {X W : Finset Var} (hXW : X ⊆ W) (hCard : W.card ≤ Fintype.card V) (u : Var → V) :
    ∃ e : ↥(W \ X) → V,
      Function.Injective e ∧ ∀ z : ↥(W \ X), e z ∉ X.image u := by
  let usedV : Finset V := X.image u
  have hUsed : usedV.card ≤ X.card := Finset.card_image_le
  have hW : (W \ X).card + X.card = W.card := Finset.card_sdiff_add_card_eq_card hXW
  have hCompl : (Finset.univ \ usedV).card = Fintype.card V - usedV.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ usedV), Finset.card_univ]
  have hLe : Fintype.card ↥(W \ X) ≤ Fintype.card ↥(Finset.univ \ usedV) := by
    rw [Fintype.card_coe, Fintype.card_coe]; omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hLe
  exact ⟨fun z ↦ (emb z).1, fun z₁ z₂ hEq ↦ emb.injective (Subtype.ext hEq),
    fun z ↦ (Finset.mem_sdiff.mp (emb z).2).2⟩

/-- **Guarded Bisimulation Invariance between $G(\mathbb{M}_d)$ and $M$**: if $V$ has cardinality at
least the maximum guard variable count of a well-guarded $\mathrm{GF}$ formula $\varphi$, then for
any assignments $g_d : \mathrm{Var} \to M \times V$ and $g : \mathrm{Var} \to M$ matching on
`φ.freeVars`, $G(\mathbb{M}_d), g_d \models \varphi \iff M, g \models \varphi$. -/
theorem realize_toStructure_distinguishedOfStructure_iff
    [L.Structure M] [Nonempty M] [Nonempty V] [DecidableEq Var] [Fintype V]
    {φ : GFFormula L Var} (hφ : φ.WellGuarded) (hCard : φ.maxGuardCard ≤ Fintype.card V)
    {g_d : Var → M × V} {g : Var → M} (hMatch : MatchesDistinguished φ.freeVars g_d g) :
    @GFFormula.Realize L Var (M × V) (DepModel.distinguishedOfStructure L V M).toStructure g_d φ ↔
      φ.Realize g := by
  classical
  induction φ generalizing g_d g with
  | top => rfl
  | rel R ts =>
    simp only [realize_rel, DepModel.toStructure_distinguishedOfStructure_relMap]
    have hFst : Prod.fst ∘ g_d ∘ ts = g ∘ ts :=
      funext fun i ↦ hMatch.1 (ts i) (Finset.mem_image_of_mem ts (Finset.mem_univ i))
    rw [hFst, and_iff_left_iff_imp]
    intro _ i j hNe
    have hi : ts i ∈ (rel R ts).freeVars := Finset.mem_image_of_mem ts (Finset.mem_univ i)
    have hj : ts j ∈ (rel R ts).freeVars := Finset.mem_image_of_mem ts (Finset.mem_univ j)
    refine hMatch.2 (ts i) hi (ts j) hj ?_
    rwa [← hMatch.1 (ts i) hi, ← hMatch.1 (ts j) hj]
  | not φ ih => exact not_congr (ih hφ hCard hMatch)
  | and φ ψ ihφ ihψ =>
    simp only [maxGuardCard_and, Nat.max_le] at hCard
    exact and_congr (ihφ hφ.1 hCard.1 (hMatch.mono Finset.subset_union_left))
      (ihψ hφ.2 hCard.2 (hMatch.mono Finset.subset_union_right))
  | existsGuarded Y G φ ih =>
    rcases hφ with ⟨hφ_sub, hY_sub, hφ⟩
    simp only [maxGuardCard_existsGuarded, Nat.max_le] at hCard
    rcases hCard with ⟨hCardG, hCardφ⟩
    let X : Finset Var := (G.vars ∪ φ.freeVars) \ Y
    have hX_sub : X ⊆ G.vars := fun z hz ↦
      (Finset.mem_union.mp (Finset.mem_sdiff.mp hz).1).elim id fun h ↦ hφ_sub h
    simp only [realize_existsGuarded]
    constructor
    · rintro ⟨g_d', hg_d', hG_d, hφ_d⟩
      let g' : Var → M := fun z ↦ if z ∈ Y then (g_d' z).1 else g z
      have hg' : ∀ z ∉ Y, g' z = g z := fun z hz ↦ by simp [g', hz]
      have hFstG : ∀ z ∈ G.vars, (g_d' z).1 = g' z := fun z hzG ↦ by
        by_cases hzY : z ∈ Y
        · simp [g', hzY]
        · simp [g', hzY, hg_d' z hzY,
            hMatch.1 z (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hzG, hzY⟩)]
      rw [DepModel.realize_guard_toStructure_distinguishedOfStructure] at hG_d
      rcases hG_d with ⟨hG_rel, hG_sep⟩
      have hG_g' : G.Realize g' := by
        have hEq : Prod.fst ∘ g_d' ∘ G.ts = g' ∘ G.ts :=
          funext fun i ↦ hFstG (G.ts i) (G.ts_mem_vars i)
        simpa [GFGuard.Realize, hEq] using hG_rel
      have hMatchG : MatchesDistinguished G.vars g_d' g' := by
        refine ⟨hFstG, fun x hx y hy hNe ↦ ?_⟩
        rcases GFGuard.mem_vars.mp hx with ⟨i, rfl⟩
        rcases GFGuard.mem_vars.mp hy with ⟨j, rfl⟩
        refine hG_sep i j ?_
        rwa [hFstG (G.ts i) hx, hFstG (G.ts j) hy]
      exact ⟨g', hg', hG_g', (ih hφ hCardφ (hMatchG.mono hφ_sub)).mp hφ_d⟩
    · rintro ⟨g', hg', hG_g', hφ_g'⟩
      obtain ⟨e, he_inj, he_notMem⟩ :=
        exists_injection_sdiff_of_card_le hX_sub hCardG (fun x ↦ (g_d x).2)
      let v₀ : V := Classical.arbitrary V
      let g_d' : Var → M × V := fun z ↦
        if hz : z ∈ G.vars \ X then (g' z, e ⟨z, hz⟩)
        else if z ∈ Y then (g' z, v₀)
        else g_d z
      have hMemX : ∀ z ∈ G.vars, z ∉ G.vars \ X → z ∈ X := fun z hzG hzD ↦ by
        by_contra h; exact hzD (Finset.mem_sdiff.mpr ⟨hzG, h⟩)
      have hg_d' : ∀ z ∉ Y, g_d' z = g_d z := fun z hzY ↦ by
        have hzDiff : z ∉ G.vars \ X := fun hz ↦
          (Finset.mem_sdiff.mp hz).2 (Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hz).1, hzY⟩)
        simp only [g_d', hzDiff, ↓reduceDIte, hzY, ↓reduceIte]
      have hMatchG : MatchesDistinguished G.vars g_d' g' := by
        refine ⟨fun z hzG ↦ ?_, fun x hxG y hyG hNe ↦ ?_⟩
        · by_cases hzDiff : z ∈ G.vars \ X
          · simp only [g_d', hzDiff, ↓reduceDIte]
          · have hzX : z ∈ X := hMemX z hzG hzDiff
            have hzY : z ∉ Y := (Finset.mem_sdiff.mp hzX).2
            rw [hg_d' z hzY, hMatch.1 z hzX, hg' z hzY]
        · have hxy : x ≠ y := fun hEq ↦ hNe (hEq ▸ rfl)
          by_cases hxDiff : x ∈ G.vars \ X <;> by_cases hyDiff : y ∈ G.vars \ X
          · have hx_eq : (g_d' x).2 = e ⟨x, hxDiff⟩ := by simp only [g_d', hxDiff, ↓reduceDIte]
            have hy_eq : (g_d' y).2 = e ⟨y, hyDiff⟩ := by simp only [g_d', hyDiff, ↓reduceDIte]
            rw [hx_eq, hy_eq]
            exact fun hEq ↦ hxy (congrArg Subtype.val (he_inj hEq))
          · have hyX : y ∈ X := hMemX y hyG hyDiff
            have hx_eq : (g_d' x).2 = e ⟨x, hxDiff⟩ := by simp only [g_d', hxDiff, ↓reduceDIte]
            rw [hx_eq, hg_d' y (Finset.mem_sdiff.mp hyX).2]
            exact fun hEq ↦ he_notMem ⟨x, hxDiff⟩ (hEq ▸ Finset.mem_image_of_mem _ hyX)
          · have hxX : x ∈ X := hMemX x hxG hxDiff
            have hy_eq : (g_d' y).2 = e ⟨y, hyDiff⟩ := by simp only [g_d', hyDiff, ↓reduceDIte]
            rw [hg_d' x (Finset.mem_sdiff.mp hxX).2, hy_eq]
            exact fun hEq ↦ he_notMem ⟨y, hyDiff⟩ (hEq.symm ▸ Finset.mem_image_of_mem _ hxX)
          · have hxX : x ∈ X := hMemX x hxG hxDiff
            have hyX : y ∈ X := hMemX y hyG hyDiff
            have hxY : x ∉ Y := (Finset.mem_sdiff.mp hxX).2
            have hyY : y ∉ Y := (Finset.mem_sdiff.mp hyX).2
            rw [hg_d' x hxY, hg_d' y hyY]
            refine hMatch.2 x hxX y hyX ?_
            rwa [← hg' x hxY, ← hg' y hyY]
      have hG_d : @GFGuard.Realize L Var (M × V)
          (DepModel.distinguishedOfStructure L V M).toStructure g_d' G := by
        rw [DepModel.realize_guard_toStructure_distinguishedOfStructure]
        have hEq : Prod.fst ∘ g_d' ∘ G.ts = g' ∘ G.ts :=
          funext fun i ↦ hMatchG.1 (G.ts i) (G.ts_mem_vars i)
        refine ⟨by simpa [GFGuard.Realize, hEq] using hG_g', fun i j hNe ↦ ?_⟩
        have hi : G.ts i ∈ G.vars := G.ts_mem_vars i
        have hj : G.ts j ∈ G.vars := G.ts_mem_vars j
        refine hMatchG.2 (G.ts i) hi (G.ts j) hj ?_
        rwa [← hMatchG.1 (G.ts i) hi, ← hMatchG.1 (G.ts j) hj]
      exact ⟨g_d', hg_d', hG_d, (ih hφ hCardφ (hMatchG.mono hφ_sub)).mpr hφ_g'⟩

/-- **Compositional Translation Correctness over Standard Structures**: for any nonempty standard
$L$-structure $M$, well-guarded $\mathrm{GF}$ formula $\varphi$ with
$\varphi.\mathrm{maxGuardCard} \le |V|$, assignment $g : \mathrm{Var} \to M$, variable map
$\rho : \mathrm{Var} \to V$, and admissible assignment
$t \in (\mathrm{distinguishedOfStructure}\ L\ V\ M).\mathrm{admissible}$ matching $g$ on
`φ.freeVars`, we have $\mathbb{M}_d, t \models \tau_\rho(\varphi) \iff M, g \models \varphi$. -/
theorem realize_toLFD_distinguishedOfStructure_iff
    [L.Structure M] [Nonempty M] [Nonempty V] [DecidableEq Var] [DecidableEq V] [Fintype V]
    {φ : GFFormula L Var} (hφ : φ.WellGuarded) (hCard : φ.maxGuardCard ≤ Fintype.card V)
    {g : Var → M} {ρ : Var → V} {t : V → M × V}
    (ht : t ∈ (DepModel.distinguishedOfStructure L V M).admissible)
    (hFst : ∀ x ∈ φ.freeVars, (t (ρ x)).1 = g x)
    (hSep : ∀ x ∈ φ.freeVars, ∀ y ∈ φ.freeVars, g x ≠ g y → ρ x ≠ ρ y) :
    (φ.toLFD ρ).Realize (DepModel.distinguishedOfStructure L V M) t ↔ φ.Realize g := by
  rw [DepModel.realize_toLFD_iff_toStructure_realize
    (DepModel.distinguishedOfStructure L V M)
    DepModel.isDistinguished_distinguishedOfStructure ht hφ ρ]
  refine realize_toStructure_distinguishedOfStructure_iff hφ hCard ⟨hFst, ?_⟩
  intro x hx y hy hNe
  change (t (ρ x)).2 ≠ (t (ρ y)).2
  rw [ht (ρ x), ht (ρ y)]
  exact hSep x hx y hy hNe

/-- For any nonempty standard $L$-structure $M$, well-guarded $\mathrm{GF}$ formula $\varphi$ with
$|\varphi.\mathrm{freeVars}| \le |V|$ and $\varphi.\mathrm{maxGuardCard} \le |V|$, and assignment
$g : \mathrm{Var} \to M$, there exist a variable map $\rho : \mathrm{Var} \to V$ and an admissible
assignment $t \in (\mathrm{distinguishedOfStructure}\ L\ V\ M).\mathrm{admissible}$ such that
$\mathbb{M}_d, t \models \tau_\rho(\varphi) \iff M, g \models \varphi$. -/
theorem exists_distinguished_realize_toLFD_iff
    [L.Structure M] [Nonempty M] [Nonempty V] [DecidableEq Var] [DecidableEq V] [Fintype V]
    {φ : GFFormula L Var} (hφ : φ.WellGuarded)
    (hFreeCard : φ.freeVars.card ≤ Fintype.card V)
    (hGuardCard : φ.maxGuardCard ≤ Fintype.card V) (g : Var → M) :
    ∃ (ρ : Var → V) (t : V → M × V),
      t ∈ (DepModel.distinguishedOfStructure L V M).admissible ∧
        ((φ.toLFD ρ).Realize (DepModel.distinguishedOfStructure L V M) t ↔ φ.Realize g) := by
  have hLe : Fintype.card ↥φ.freeVars ≤ Fintype.card V := by simpa using hFreeCard
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hLe
  let v₀ : V := Classical.arbitrary V
  let m₀ : M := Classical.arbitrary M
  let ρ : Var → V := fun x ↦ if hx : x ∈ φ.freeVars then emb ⟨x, hx⟩ else v₀
  let t : V → M × V := fun v ↦
    if h : ∃ x : ↥φ.freeVars, emb x = v then (g (Classical.choose h).1, v) else (m₀, v)
  have ht : t ∈ (DepModel.distinguishedOfStructure L V M).admissible := by
    intro v; dsimp [t]; split_ifs <;> rfl
  refine ⟨ρ, t, ht, realize_toLFD_distinguishedOfStructure_iff hφ hGuardCard ht ?_ ?_⟩
  · intro x hx
    have hρ : ρ x = emb ⟨x, hx⟩ := by simp only [ρ, hx, ↓reduceDIte]
    have hEx : ∃ y : ↥φ.freeVars, emb y = emb ⟨x, hx⟩ := ⟨⟨x, hx⟩, rfl⟩
    have hChoose : Classical.choose hEx = ⟨x, hx⟩ :=
      emb.injective (Classical.choose_spec hEx)
    have ht_eq : t (emb ⟨x, hx⟩) = (g (Classical.choose hEx).1, emb ⟨x, hx⟩) := by
      simp only [t, hEx, ↓reduceDIte]
    rw [hρ, ht_eq, hChoose]
  · intro x hx y hy hNe hρEq
    have hxy : x ≠ y := fun hEq ↦ hNe (hEq ▸ rfl)
    have hρx : ρ x = emb ⟨x, hx⟩ := by simp only [ρ, hx, ↓reduceDIte]
    have hρy : ρ y = emb ⟨y, hy⟩ := by simp only [ρ, hy, ↓reduceDIte]
    rw [hρx, hρy] at hρEq
    exact hxy (congrArg Subtype.val (emb.injective hρEq))

/-- **Equisatisfiability of $\mathrm{GF}$ and $\mathrm{LFD}$ via $\tau_\rho$**: when `Var : Type w`
and `V : Type w` share universe $w$, a well-guarded $\mathrm{GF}$ formula $\varphi$ with
$|\varphi.\mathrm{freeVars}| \le |V|$ and $\varphi.\mathrm{maxGuardCard} \le |V|$ is satisfiable on
standard models if and only if $\tau_\rho(\varphi)$ is satisfiable on dependence models for some
variable map $\rho : \mathrm{Var} \to V$. -/
theorem isSatisfiable_iff_exists_toLFD_isSatisfiable {Var : Type w}
    [DecidableEq Var] [DecidableEq V] [Fintype V] [Nonempty V]
    {φ : GFFormula L Var} (hφ : φ.WellGuarded)
    (hFreeCard : φ.freeVars.card ≤ Fintype.card V)
    (hGuardCard : φ.maxGuardCard ≤ Fintype.card V) :
    φ.IsSatisfiable ↔ ∃ ρ : Var → V, (φ.toLFD ρ).IsSatisfiable := by
  constructor
  · rintro ⟨M, _, _, g, hg⟩
    obtain ⟨ρ, t, ht, hIff⟩ :=
      exists_distinguished_realize_toLFD_iff (M := M) (V := V) hφ hFreeCard hGuardCard g
    exact ⟨ρ, M × V, DepModel.distinguishedStructure L V M,
      DepModel.distinguishedOfStructure L V M, t, ht, hIff.mpr hg⟩
  · rintro ⟨ρ, hSat⟩
    rw [LFDFormula.isSatisfiable_iff_exists_distinguished] at hSat
    rcases hSat with ⟨M, _, 𝕄, hDist, s, hs, hReal⟩
    have hNonemptyM : Nonempty M := ⟨s (Classical.arbitrary V)⟩
    refine ⟨M, 𝕄.toStructure, hNonemptyM, s ∘ ρ, ?_⟩
    exact (𝕄.realize_toLFD_iff_toStructure_realize hDist hs hφ ρ).mp hReal

end GFFormula

end Translation

end FirstOrder.Language
