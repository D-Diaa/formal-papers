module

public import PaperLib.Logic.ProofTheory.FunctionalInterpretation.StarCalculus

/-!
# Intrinsically-Typed Witnessing Term Tuples and Star-Set Combinators

This module develops intrinsically-typed witnessing term tuples and cast-free multi-argument
lambda abstraction, tuple application, and finite-set combinators over the star-calculus:

- Cast-free reverse-append context helpers `TupleVal.appendRev`, `StarVar.liftRev`,
  `StarTerm.weakenRev`, and multi-argument abstraction `StarTerm.lams`, avoiding propositional
  type casts via `List.reverseAux`.
- `FunctionalInterpretation.StarTermTuple` and `FunctionalInterpretation.ClosedStarTermTuple`:
  heterogeneous tuples of intrinsically-typed star-calculus terms with semantic evaluation
  `StarTermTuple.eval`, `ClosedStarTermTuple.eval`, admissibility preservation
  `WitDomain.tupleMem_closedEval`, renaming, weakening, simultaneous substitution, concatenation,
  projections, and canonical default term tuples.
- Variable tuple extraction (`StarTermTuple.varsRevPrefix`, `StarTermTuple.varsRevSplitLeft`,
  `StarTermTuple.varsRevSplitRight`, and three-way splitters `varsRevSplit3₁`–`varsRevSplit3₃`),
  multi-argument application (`StarTerm.apps`), tuple application
  (`StarTermTuple.applyTermTuple`), and tuple abstraction (`StarTermTuple.lamsTuple`).
- Star-set tuple combinators `StarTermTuple.singletonTermTuple`,
  `StarTermTuple.unionTermTuple`, `StarTerm.tupleBiUnion`, and `StarTermTuple.biUnionTermTuple`,
  together with closed tuple combinators (`ClosedStarTermTuple.idTuple`, `constTuple`,
  `compTuple`, `projLeftTuple`, `projRightTuple`, `singletonFunTuple`).

## Main declarations

- `FunctionalInterpretation.TupleVal.appendRev`, `FunctionalInterpretation.StarVar.liftRev`,
  `FunctionalInterpretation.StarTerm.weakenRev`, `FunctionalInterpretation.StarTerm.lams`.
- `FunctionalInterpretation.StarTermTuple`, `FunctionalInterpretation.ClosedStarTermTuple`,
  `FunctionalInterpretation.StarTermTuple.eval`,
  `FunctionalInterpretation.ClosedStarTermTuple.eval`,
  `FunctionalInterpretation.WitDomain.tupleMem_closedEval`.
- `FunctionalInterpretation.StarTermTuple.rename`, `FunctionalInterpretation.StarTermTuple.weaken`,
  `FunctionalInterpretation.StarTermTuple.weakenRev`,
  `FunctionalInterpretation.StarTermTuple.ofClosed`,
  `FunctionalInterpretation.StarTermTuple.subst`, `FunctionalInterpretation.StarTermTuple.subst0`,
  `FunctionalInterpretation.StarTermTuple.append`,
  `FunctionalInterpretation.StarTermTuple.splitLeft`,
  `FunctionalInterpretation.StarTermTuple.splitRight`,
  `FunctionalInterpretation.StarTermTuple.defaultTermTuple`.
- `FunctionalInterpretation.StarTermTuple.varsRevPrefix`,
  `FunctionalInterpretation.StarTermTuple.varsRevSplitLeft`,
  `FunctionalInterpretation.StarTermTuple.varsRevSplitRight`,
  `FunctionalInterpretation.StarTermTuple.varsRevSplit3₁`,
  `FunctionalInterpretation.StarTermTuple.varsRevSplit3₂`,
  `FunctionalInterpretation.StarTermTuple.varsRevSplit3₃`,
  `FunctionalInterpretation.StarTerm.apps`,
  `FunctionalInterpretation.StarTermTuple.applyTermTuple`,
  `FunctionalInterpretation.StarTermTuple.lamsTuple`.
- `FunctionalInterpretation.StarTermTuple.singletonTermTuple`,
  `FunctionalInterpretation.StarTermTuple.unionTermTuple`,
  `FunctionalInterpretation.StarTerm.tupleBiUnion`,
  `FunctionalInterpretation.StarTermTuple.biUnionTermTuple`,
  `FunctionalInterpretation.ClosedStarTermTuple.idTuple`,
  `FunctionalInterpretation.ClosedStarTermTuple.constTuple`,
  `FunctionalInterpretation.ClosedStarTermTuple.compTuple`,
  `FunctionalInterpretation.ClosedStarTermTuple.projLeftTuple`,
  `FunctionalInterpretation.ClosedStarTermTuple.projRightTuple`,
  `FunctionalInterpretation.ClosedStarTermTuple.singletonFunTuple`.
-/

@[expose] public section

namespace FunctionalInterpretation

universe u v w

/-! ### Cast-free reverse-append context helpers -/

namespace TupleVal

variable {W : Type u} {G : W → Type v} {Γ σs : List (StarType W)} {σ : StarType W}

/-- Reverse-appending a tuple `a : TupleVal G σs` onto an environment `γ : TupleVal G Γ`,
producing an environment in the cast-free context `σs.reverseAux Γ`. -/
def appendRev : {σs Γ : List (StarType W)} →
    TupleVal G σs → TupleVal G Γ → TupleVal G (σs.reverseAux Γ)
  | [], _, _, γ => γ
  | σ :: σs, Γ, (x, a), γ => appendRev (σs := σs) (Γ := σ :: Γ) a (x, γ)

/-- Unfolding lemma for `TupleVal.appendRev` on an empty prefix tuple. -/
@[simp] lemma appendRev_nil (a : TupleVal G []) (γ : TupleVal G Γ) :
    appendRev a γ = γ := rfl

/-- Unfolding lemma for `TupleVal.appendRev` on a cons prefix tuple. -/
@[simp] lemma appendRev_cons (x : σ.eval G) (a : TupleVal G σs) (γ : TupleVal G Γ) :
    appendRev (σs := σ :: σs) (x, a) γ = appendRev (Γ := σ :: Γ) a (x, γ) := rfl

/-- Pointwise membership distributes over `TupleVal.appendRev`. -/
@[simp] theorem allMem_appendRev (P : ∀ τ : StarType W, τ.eval G → Prop)
    (a : TupleVal G σs) (γ : TupleVal G Γ) :
    allMem P (appendRev a γ) ↔ allMem P a ∧ allMem P γ := by
  induction σs generalizing Γ with
  | nil => simp
  | cons σ σs ih =>
    rcases a with ⟨x, a⟩
    exact (ih (Γ := σ :: Γ) a (x, γ)).trans
      ⟨fun ⟨ha, hx, hγ⟩ ↦ ⟨⟨hx, ha⟩, hγ⟩, fun ⟨⟨hx, ha⟩, hγ⟩ ↦ ⟨ha, hx, hγ⟩⟩

end TupleVal

namespace StarVar

variable {W : Type u} {G : W → Type v} {Γ σs : List (StarType W)} {σ τ : StarType W}

/-- Shifting a context variable past a reversed prefix `σs` into `σs.reverseAux Γ`. -/
def liftRev : (σs : List (StarType W)) → {Γ : List (StarType W)} → {τ : StarType W} →
    StarVar Γ τ → StarVar (σs.reverseAux Γ) τ
  | [], _, _, v => v
  | _ :: σs, _, _, v => liftRev σs (.there v)

/-- Unfolding lemma for `StarVar.liftRev` on an empty prefix. -/
@[simp] lemma liftRev_nil (v : StarVar Γ τ) : liftRev [] v = v := rfl

/-- Unfolding lemma for `StarVar.liftRev` on a cons prefix. -/
@[simp] lemma liftRev_cons (σ : StarType W) (σs : List (StarType W)) (v : StarVar Γ τ) :
    liftRev (σ :: σs) v = liftRev σs (.there v) := rfl

/-- Evaluating a reverse-lifted variable in `TupleVal.appendRev a γ` ignores `a`. -/
@[simp] theorem eval_liftRev (σs : List (StarType W)) (v : StarVar Γ τ)
    (a : TupleVal G σs) (γ : TupleVal G Γ) :
    (liftRev σs v).eval (TupleVal.appendRev a γ) = v.eval γ := by
  induction σs generalizing Γ with
  | nil => rfl
  | cons σ σs ih =>
    rcases a with ⟨x, a⟩
    exact ih (StarVar.there (σ := σ) v) a (x, γ)

end StarVar

private theorem evalEnv_liftRev {W : Type u} {G : W → Type v}
    (σs : List (StarType W)) {Γ : List (StarType W)}
    (a : TupleVal G σs) (γ : TupleVal G Γ) :
    StarRen.evalEnv (StarVar.liftRev σs) (TupleVal.appendRev a γ) = γ := by
  induction Γ generalizing σs with
  | nil => cases γ; rfl
  | cons τ Γ ih =>
    rcases γ with ⟨y, γ⟩
    exact Prod.ext (StarVar.eval_liftRev σs .here a (y, γ)) (ih (τ :: σs) (y, a) γ)

namespace StarTerm

variable {W : Type u} {G : W → Type v} {C : StarType W → Type w}
variable {Γ σs : List (StarType W)} {σ τ : StarType W}

/-- Weakening a star-calculus term into the cast-free context `σs.reverseAux Γ`. -/
def weakenRev (σs : List (StarType W)) (t : StarTerm C Γ τ) :
    StarTerm C (σs.reverseAux Γ) τ :=
  t.rename (StarVar.liftRev σs)

/-- Unfolding lemma for `StarTerm.weakenRev`. -/
lemma weakenRev_def (σs : List (StarType W)) (t : StarTerm C Γ τ) :
    t.weakenRev σs = t.rename (StarVar.liftRev σs) := rfl

/-- Evaluating `t.weakenRev σs` in `TupleVal.appendRev a γ` ignores `a`. -/
@[simp] theorem eval_weakenRev (I : StarTargetInterp G C) (σs : List (StarType W))
    (t : StarTerm C Γ τ) (a : TupleVal G σs) (γ : TupleVal G Γ) :
    (t.weakenRev σs).eval I (TupleVal.appendRev a γ) = t.eval I γ := by
  rw [weakenRev_def, eval_rename, evalEnv_liftRev]

/-- Iterated lambda abstraction binding a reversed tuple of arguments `σs`. -/
def lams : {σs Γ : List (StarType W)} → {τ : StarType W} →
    StarTerm C (σs.reverseAux Γ) τ → StarTerm C Γ (arrowList σs τ)
  | [], _, _, t => t
  | _ :: _, _, _, t => .lam (lams t)

/-- Unfolding lemma for `StarTerm.lams` on an empty argument list. -/
@[simp] lemma lams_nil (t : StarTerm C Γ τ) : lams (σs := []) t = t := rfl

/-- Unfolding lemma for `StarTerm.lams` on a cons argument list. -/
@[simp] lemma lams_cons (t : StarTerm C ((σ :: σs).reverseAux Γ) τ) :
    lams (σs := σ :: σs) t = .lam (lams (σs := σs) t) := rfl

/-- Applying the evaluation of `lams t` to a tuple `a` evaluates `t` at `appendRev a γ`. -/
@[simp] theorem eval_lams (I : StarTargetInterp G C)
    (t : StarTerm C (σs.reverseAux Γ) τ) (a : TupleVal G σs) (γ : TupleVal G Γ) :
    TupleVal.applyArrowList ((lams t).eval I γ) a = t.eval I (TupleVal.appendRev a γ) := by
  induction σs generalizing Γ with
  | nil => rfl
  | cons σ σs ih =>
    rcases a with ⟨x, a⟩
    exact ih t a (x, γ)

end StarTerm

/-! ### Intrinsically-typed witnessing term tuples -/

/-- Heterogeneous tuples of intrinsically-typed star-calculus terms in a common context `Γ`. -/
inductive StarTermTuple {W : Type u} (C : StarType W → Type v) (Γ : List (StarType W)) :
    List (StarType W) → Type (max u v)
  /-- The empty term tuple. -/
  | nil : StarTermTuple C Γ []
  /-- Prepending a star-calculus term to a term tuple. -/
  | cons {τ : StarType W} {τs : List (StarType W)} :
      StarTerm C Γ τ → StarTermTuple C Γ τs → StarTermTuple C Γ (τ :: τs)

/-- Closed witnessing term tuples with empty typing context. -/
abbrev ClosedStarTermTuple {W : Type u} (C : StarType W → Type v)
    (τs : List (StarType W)) : Type (max u v) :=
  StarTermTuple C [] τs

section TermTupleSyntax

variable {W : Type u} {C : StarType W → Type v}
variable {Γ Δ αs βs γs σs τs : List (StarType W)} {σ τ : StarType W}

namespace StarTermTuple

/-- Applying a variable renaming component-wise to a term tuple. -/
def rename (ρ : StarRen Γ Δ) : {τs : List (StarType W)} →
    StarTermTuple C Γ τs → StarTermTuple C Δ τs
  | [], .nil => .nil
  | _ :: _, .cons t ts => .cons (t.rename ρ) (rename ρ ts)

/-- Unfolding lemma for `StarTermTuple.rename` on `.nil`. -/
@[simp] lemma rename_nil (ρ : StarRen Γ Δ) :
    (nil (C := C) (Γ := Γ)).rename ρ = .nil := rfl

/-- Unfolding lemma for `StarTermTuple.rename` on `.cons`. -/
@[simp] lemma rename_cons (ρ : StarRen Γ Δ) (t : StarTerm C Γ τ) (ts : StarTermTuple C Γ τs) :
    (cons t ts).rename ρ = .cons (t.rename ρ) (ts.rename ρ) := rfl

/-- Weakening a term tuple into an extended context `σ :: Γ`. -/
def weaken (ts : StarTermTuple C Γ τs) : StarTermTuple C (σ :: Γ) τs :=
  ts.rename StarRen.shift

/-- Unfolding lemma for `StarTermTuple.weaken`. -/
lemma weaken_def (ts : StarTermTuple C Γ τs) :
    ts.weaken (σ := σ) = ts.rename StarRen.shift := rfl

/-- Unfolding lemma for `StarTermTuple.weaken` on `.nil`. -/
@[simp] lemma weaken_nil : (nil (C := C) (Γ := Γ)).weaken (σ := σ) = .nil := rfl

/-- Unfolding lemma for `StarTermTuple.weaken` on `.cons`. -/
@[simp] lemma weaken_cons (t : StarTerm C Γ τ) (ts : StarTermTuple C Γ τs) :
    (cons t ts).weaken (σ := σ) = .cons t.weaken ts.weaken := rfl

/-- Weakening a term tuple into the cast-free context `σs.reverseAux Γ`. -/
def weakenRev (σs : List (StarType W)) (ts : StarTermTuple C Γ τs) :
    StarTermTuple C (σs.reverseAux Γ) τs :=
  ts.rename (StarVar.liftRev σs)

/-- Unfolding lemma for `StarTermTuple.weakenRev`. -/
lemma weakenRev_def (σs : List (StarType W)) (ts : StarTermTuple C Γ τs) :
    ts.weakenRev σs = ts.rename (StarVar.liftRev σs) := rfl

/-- Unfolding lemma for `StarTermTuple.weakenRev` on `.nil`. -/
@[simp] lemma weakenRev_nil (σs : List (StarType W)) :
    (nil (C := C) (Γ := Γ)).weakenRev σs = .nil := rfl

/-- Unfolding lemma for `StarTermTuple.weakenRev` on `.cons`. -/
@[simp] lemma weakenRev_cons (σs : List (StarType W)) (t : StarTerm C Γ τ)
    (ts : StarTermTuple C Γ τs) :
    (cons t ts).weakenRev σs = .cons (t.weakenRev σs) (ts.weakenRev σs) := rfl

/-- Embedding a closed term tuple into an arbitrary context `Γ`. -/
def ofClosed (ts : ClosedStarTermTuple C τs) : StarTermTuple C Γ τs :=
  ts.rename (StarRen.empty Γ)

/-- Unfolding lemma for `StarTermTuple.ofClosed`. -/
lemma ofClosed_def (ts : ClosedStarTermTuple C τs) :
    ofClosed (Γ := Γ) ts = ts.rename (StarRen.empty Γ) := rfl

/-- Unfolding lemma for `StarTermTuple.ofClosed` on `.nil`. -/
@[simp] lemma ofClosed_nil : ofClosed (C := C) (Γ := Γ) .nil = .nil := rfl

/-- Unfolding lemma for `StarTermTuple.ofClosed` on `.cons`. -/
@[simp] lemma ofClosed_cons (t : ClosedStarTerm C τ) (ts : ClosedStarTermTuple C τs) :
    ofClosed (Γ := Γ) (.cons t ts) = .cons (StarTerm.ofClosed t) (ofClosed ts) := rfl

/-- Applying a simultaneous substitution component-wise to a term tuple. -/
def subst (θ : StarSubst C Γ Δ) : {τs : List (StarType W)} →
    StarTermTuple C Γ τs → StarTermTuple C Δ τs
  | [], .nil => .nil
  | _ :: _, .cons t ts => .cons (t.subst θ) (subst θ ts)

/-- Unfolding lemma for `StarTermTuple.subst` on `.nil`. -/
@[simp] lemma subst_nil (θ : StarSubst C Γ Δ) :
    (nil (C := C) (Γ := Γ)).subst θ = .nil := rfl

/-- Unfolding lemma for `StarTermTuple.subst` on `.cons`. -/
@[simp] lemma subst_cons (θ : StarSubst C Γ Δ) (t : StarTerm C Γ τ) (ts : StarTermTuple C Γ τs) :
    (cons t ts).subst θ = .cons (t.subst θ) (ts.subst θ) := rfl

/-- Substituting a term `u` for the head variable in every component of a term tuple. -/
def subst0 (ts : StarTermTuple C (σ :: Γ) τs) (u : StarTerm C Γ σ) : StarTermTuple C Γ τs :=
  ts.subst (StarSubst.single u)

/-- Unfolding lemma for `StarTermTuple.subst0`. -/
lemma subst0_def (ts : StarTermTuple C (σ :: Γ) τs) (u : StarTerm C Γ σ) :
    ts.subst0 u = ts.subst (StarSubst.single u) := rfl

/-- Unfolding lemma for `StarTermTuple.subst0` on `.nil`. -/
@[simp] lemma subst0_nil (u : StarTerm C Γ σ) : (nil (Γ := σ :: Γ)).subst0 u = .nil := rfl

/-- Unfolding lemma for `StarTermTuple.subst0` on `.cons`. -/
@[simp] lemma subst0_cons (t : StarTerm C (σ :: Γ) τ) (ts : StarTermTuple C (σ :: Γ) τs)
    (u : StarTerm C Γ σ) :
    (cons t ts).subst0 u = .cons (t.subst0 u) (ts.subst0 u) := rfl

/-- Concatenation of two witnessing term tuples in a common context `Γ`. -/
def append : {σs τs : List (StarType W)} →
    StarTermTuple C Γ σs → StarTermTuple C Γ τs → StarTermTuple C Γ (σs ++ τs)
  | [], _, .nil, bs => bs
  | _ :: _, _, .cons t ts, bs => .cons t (append ts bs)

/-- Unfolding lemma for `StarTermTuple.append` on `.nil`. -/
@[simp] lemma append_nil (bs : StarTermTuple C Γ τs) : append .nil bs = bs := rfl

/-- Unfolding lemma for `StarTermTuple.append` on `.cons`. -/
@[simp] lemma append_cons (t : StarTerm C Γ τ) (ts : StarTermTuple C Γ σs)
    (bs : StarTermTuple C Γ τs) :
    append (.cons t ts) bs = .cons t (append ts bs) := rfl

/-- Left projection from a concatenated witnessing term tuple. -/
def splitLeft : {σs τs : List (StarType W)} →
    StarTermTuple C Γ (σs ++ τs) → StarTermTuple C Γ σs
  | [], _, _ => .nil
  | _ :: _, _, .cons t ts => .cons t (splitLeft ts)

/-- Unfolding lemma for `StarTermTuple.splitLeft` on an empty left prefix. -/
@[simp] lemma splitLeft_nil (ts : StarTermTuple C Γ τs) :
    splitLeft (σs := []) ts = .nil := rfl

/-- Unfolding lemma for `StarTermTuple.splitLeft` on a cons left prefix. -/
@[simp] lemma splitLeft_cons (t : StarTerm C Γ σ) (ts : StarTermTuple C Γ (σs ++ τs)) :
    splitLeft (σs := σ :: σs) (.cons t ts) = .cons t (splitLeft ts) := rfl

/-- `splitLeft` recovers the left operand of `append`. -/
@[simp] theorem splitLeft_append (as : StarTermTuple C Γ σs) (bs : StarTermTuple C Γ τs) :
    splitLeft (append as bs) = as := by
  induction as with
  | nil => rfl
  | cons t ts ih => simp [ih]

/-- Right projection from a concatenated witnessing term tuple. -/
def splitRight : {σs τs : List (StarType W)} →
    StarTermTuple C Γ (σs ++ τs) → StarTermTuple C Γ τs
  | [], _, ts => ts
  | _ :: _, _, .cons _ ts => splitRight ts

/-- Unfolding lemma for `StarTermTuple.splitRight` on an empty left prefix. -/
@[simp] lemma splitRight_nil (ts : StarTermTuple C Γ τs) :
    splitRight (σs := []) ts = ts := rfl

/-- Unfolding lemma for `StarTermTuple.splitRight` on a cons left prefix. -/
@[simp] lemma splitRight_cons (t : StarTerm C Γ σ) (ts : StarTermTuple C Γ (σs ++ τs)) :
    splitRight (σs := σ :: σs) (.cons t ts) = splitRight ts := rfl

/-- `splitRight` recovers the right operand of `append`. -/
@[simp] theorem splitRight_append (as : StarTermTuple C Γ σs) (bs : StarTermTuple C Γ τs) :
    splitRight (append as bs) = bs := by
  induction as with
  | nil => rfl
  | cons t ts ih => simp [ih]

/-- Canonical default term tuple at any witnessing type list `τs`. -/
def defaultTermTuple : (τs : List (StarType W)) → StarTermTuple C Γ τs
  | [] => .nil
  | τ :: τs => .cons (StarTerm.defaultTerm τ) (defaultTermTuple τs)

/-- Unfolding lemma for `defaultTermTuple` on the empty list. -/
@[simp] lemma defaultTermTuple_nil :
    defaultTermTuple (C := C) (Γ := Γ) [] = .nil := rfl

/-- Unfolding lemma for `defaultTermTuple` on a cons list. -/
@[simp] lemma defaultTermTuple_cons (τ : StarType W) (τs : List (StarType W)) :
    defaultTermTuple (C := C) (Γ := Γ) (τ :: τs) =
      .cons (StarTerm.defaultTerm τ) (defaultTermTuple τs) := rfl

/-! ### Variable extraction, multi-argument abstraction, and tuple application -/

/-- Extracting the variable tuple corresponding to the reversed prefix `σs` in
`σs.reverseAux Γ`. -/
def varsRevPrefix : (σs Γ : List (StarType W)) → StarTermTuple C (σs.reverseAux Γ) σs
  | [], _ => .nil
  | σ :: σs, Γ => .cons (.var (StarVar.liftRev σs .here)) (varsRevPrefix σs (σ :: Γ))

/-- Unfolding lemma for `varsRevPrefix` on an empty prefix. -/
@[simp] lemma varsRevPrefix_nil (Γ : List (StarType W)) :
    varsRevPrefix (C := C) [] Γ = .nil := rfl

/-- Unfolding lemma for `varsRevPrefix` on a cons prefix. -/
@[simp] lemma varsRevPrefix_cons (σ : StarType W) (σs Γ : List (StarType W)) :
    varsRevPrefix (C := C) (σ :: σs) Γ =
      .cons (.var (StarVar.liftRev σs .here)) (varsRevPrefix σs (σ :: Γ)) := rfl

/-- Extracting the left component `αs` from a reversed two-part prefix `(αs ++ βs).reverseAux Γ`. -/
def varsRevSplitLeft (αs βs Γ : List (StarType W)) :
    StarTermTuple C ((αs ++ βs).reverseAux Γ) αs :=
  (varsRevPrefix (αs ++ βs) Γ).splitLeft

/-- Unfolding lemma for `varsRevSplitLeft`. -/
lemma varsRevSplitLeft_def (αs βs Γ : List (StarType W)) :
    varsRevSplitLeft (C := C) αs βs Γ = (varsRevPrefix (αs ++ βs) Γ).splitLeft := rfl

/-- Extracting the right component `βs` from a reversed two-part prefix
`(αs ++ βs).reverseAux Γ`. -/
def varsRevSplitRight (αs βs Γ : List (StarType W)) :
    StarTermTuple C ((αs ++ βs).reverseAux Γ) βs :=
  (varsRevPrefix (αs ++ βs) Γ).splitRight

/-- Unfolding lemma for `varsRevSplitRight`. -/
lemma varsRevSplitRight_def (αs βs Γ : List (StarType W)) :
    varsRevSplitRight (C := C) αs βs Γ = (varsRevPrefix (αs ++ βs) Γ).splitRight := rfl

/-- Extracting the first component `αs` from `(αs ++ βs ++ γs).reverseAux Γ`. -/
def varsRevSplit3₁ (αs βs γs Γ : List (StarType W)) :
    StarTermTuple C ((αs ++ βs ++ γs).reverseAux Γ) αs :=
  ((varsRevPrefix (αs ++ βs ++ γs) Γ).splitLeft).splitLeft

/-- Unfolding lemma for `varsRevSplit3₁`. -/
lemma varsRevSplit3₁_def (αs βs γs Γ : List (StarType W)) :
    varsRevSplit3₁ (C := C) αs βs γs Γ =
      ((varsRevPrefix (αs ++ βs ++ γs) Γ).splitLeft).splitLeft := rfl

/-- Extracting the second component `βs` from `(αs ++ βs ++ γs).reverseAux Γ`. -/
def varsRevSplit3₂ (αs βs γs Γ : List (StarType W)) :
    StarTermTuple C ((αs ++ βs ++ γs).reverseAux Γ) βs :=
  ((varsRevPrefix (αs ++ βs ++ γs) Γ).splitLeft).splitRight

/-- Unfolding lemma for `varsRevSplit3₂`. -/
lemma varsRevSplit3₂_def (αs βs γs Γ : List (StarType W)) :
    varsRevSplit3₂ (C := C) αs βs γs Γ =
      ((varsRevPrefix (αs ++ βs ++ γs) Γ).splitLeft).splitRight := rfl

/-- Extracting the third component `γs` from `(αs ++ βs ++ γs).reverseAux Γ`. -/
def varsRevSplit3₃ (αs βs γs Γ : List (StarType W)) :
    StarTermTuple C ((αs ++ βs ++ γs).reverseAux Γ) γs :=
  (varsRevPrefix (αs ++ βs ++ γs) Γ).splitRight

/-- Unfolding lemma for `varsRevSplit3₃`. -/
lemma varsRevSplit3₃_def (αs βs γs Γ : List (StarType W)) :
    varsRevSplit3₃ (C := C) αs βs γs Γ = (varsRevPrefix (αs ++ βs ++ γs) Γ).splitRight := rfl

end StarTermTuple

namespace StarTerm

/-- Iterated application of a curried star-calculus term to a tuple of argument terms. -/
def apps : {σs : List (StarType W)} → {τ : StarType W} →
    StarTerm C Γ (arrowList σs τ) → StarTermTuple C Γ σs → StarTerm C Γ τ
  | [], _, f, .nil => f
  | _ :: _, _, f, .cons x xs => apps (.app f x) xs

/-- Unfolding lemma for `StarTerm.apps` on an empty argument tuple. -/
@[simp] lemma apps_nil (f : StarTerm C Γ τ) : apps (σs := []) f .nil = f := rfl

/-- Unfolding lemma for `StarTerm.apps` on a cons argument tuple. -/
@[simp] lemma apps_cons (f : StarTerm C Γ (arrowList (σ :: σs) τ))
    (x : StarTerm C Γ σ) (xs : StarTermTuple C Γ σs) :
    apps f (.cons x xs) = apps (.app f x) xs := rfl

end StarTerm

namespace StarTermTuple

/-- Component-wise application of a tuple of curried function terms to an argument term tuple. -/
def applyTermTuple : {σs τs : List (StarType W)} →
    StarTermTuple C Γ (funTuple σs τs) → StarTermTuple C Γ σs → StarTermTuple C Γ τs
  | _, [], .nil, _ => .nil
  | _, _ :: _, .cons f fs, xs => .cons (StarTerm.apps f xs) (applyTermTuple fs xs)

/-- Unfolding lemma for `applyTermTuple` on an empty function tuple. -/
@[simp] lemma applyTermTuple_nil (xs : StarTermTuple C Γ σs) :
    applyTermTuple (τs := []) .nil xs = .nil := rfl

/-- Unfolding lemma for `applyTermTuple` on a cons function tuple. -/
@[simp] lemma applyTermTuple_cons (f : StarTerm C Γ (arrowList σs τ))
    (fs : StarTermTuple C Γ (funTuple σs τs)) (xs : StarTermTuple C Γ σs) :
    applyTermTuple (τs := τ :: τs) (.cons f fs) xs =
      .cons (StarTerm.apps f xs) (applyTermTuple fs xs) := rfl

/-- Component-wise multi-argument lambda abstraction over a reversed argument prefix `σs`. -/
def lamsTuple : {σs Γ τs : List (StarType W)} →
    StarTermTuple C (σs.reverseAux Γ) τs → StarTermTuple C Γ (funTuple σs τs)
  | _, _, [], .nil => .nil
  | _, _, _ :: _, .cons t ts => .cons (StarTerm.lams t) (lamsTuple ts)

/-- Unfolding lemma for `lamsTuple` on `.nil`. -/
@[simp] lemma lamsTuple_nil :
    lamsTuple (C := C) (σs := σs) (Γ := Γ) (τs := []) .nil = .nil := rfl

/-- Unfolding lemma for `lamsTuple` on `.cons`. -/
@[simp] lemma lamsTuple_cons (t : StarTerm C (σs.reverseAux Γ) τ)
    (ts : StarTermTuple C (σs.reverseAux Γ) τs) :
    lamsTuple (τs := τ :: τs) (.cons t ts) = .cons (StarTerm.lams t) (lamsTuple ts) := rfl

/-! ### Star-set term tuple combinators -/

/-- Component-wise singleton formation on a witnessing term tuple. -/
def singletonTermTuple : {τs : List (StarType W)} →
    StarTermTuple C Γ τs → StarTermTuple C Γ (starTuple τs)
  | [], .nil => .nil
  | _ :: _, .cons t ts => .cons (.singleton t) (singletonTermTuple ts)

/-- Unfolding lemma for `singletonTermTuple` on `.nil`. -/
@[simp] lemma singletonTermTuple_nil :
    singletonTermTuple (C := C) (Γ := Γ) .nil = .nil := rfl

/-- Unfolding lemma for `singletonTermTuple` on `.cons`. -/
@[simp] lemma singletonTermTuple_cons (t : StarTerm C Γ τ) (ts : StarTermTuple C Γ τs) :
    singletonTermTuple (.cons t ts) = .cons (.singleton t) (singletonTermTuple ts) := rfl

/-- Component-wise binary finite-set union on witnessing term tuples. -/
def unionTermTuple : {τs : List (StarType W)} →
    StarTermTuple C Γ (starTuple τs) → StarTermTuple C Γ (starTuple τs) →
    StarTermTuple C Γ (starTuple τs)
  | [], .nil, .nil => .nil
  | _ :: _, .cons s ss, .cons t ts => .cons (.union s t) (unionTermTuple ss ts)

/-- Unfolding lemma for `unionTermTuple` on `.nil`. -/
@[simp] lemma unionTermTuple_nil :
    unionTermTuple (C := C) (Γ := Γ) (τs := []) .nil .nil = .nil := rfl

/-- Unfolding lemma for `unionTermTuple` on `.cons`. -/
@[simp] lemma unionTermTuple_cons (s t : StarTerm C Γ (.star τ))
    (ss ts : StarTermTuple C Γ (starTuple τs)) :
    unionTermTuple (τs := τ :: τs) (.cons s ss) (.cons t ts) =
      .cons (.union s t) (unionTermTuple ss ts) := rfl

end StarTermTuple

namespace StarTerm

/-- Iterated indexed union term $\bigcup_{\boldsymbol{x} \in \boldsymbol{S}} f(\boldsymbol{x})$
producing a single star-type term. -/
def tupleBiUnion : {Γ σs : List (StarType W)} → {τ : StarType W} →
    StarTermTuple C Γ (starTuple σs) → StarTerm C Γ (arrowList σs (.star τ)) →
    StarTerm C Γ (.star τ)
  | _, [], _, .nil, f => f
  | _, _ :: _, _, .cons s ss, f =>
      .biUnion s (.lam (tupleBiUnion ss.weaken (.app f.weaken (.var .here))))

/-- Unfolding lemma for `StarTerm.tupleBiUnion` on an empty index tuple. -/
@[simp] lemma tupleBiUnion_nil (f : StarTerm C Γ (.star τ)) :
    tupleBiUnion (σs := []) .nil f = f := rfl

/-- Unfolding lemma for `StarTerm.tupleBiUnion` on a cons index tuple. -/
@[simp] lemma tupleBiUnion_cons (s : StarTerm C Γ (.star σ))
    (ss : StarTermTuple C Γ (starTuple σs)) (f : StarTerm C Γ (arrowList (σ :: σs) (.star τ))) :
    tupleBiUnion (σs := σ :: σs) (.cons s ss) f =
      .biUnion s (.lam (tupleBiUnion ss.weaken (.app f.weaken (.var .here)))) := rfl

end StarTerm

namespace StarTermTuple

/-- Component-wise indexed finite-set union on witnessing term tuples. -/
def biUnionTermTuple : {σs τs : List (StarType W)} →
    StarTermTuple C Γ (starTuple σs) → StarTermTuple C Γ (funTuple σs (starTuple τs)) →
    StarTermTuple C Γ (starTuple τs)
  | _, [], _, .nil => .nil
  | _, _ :: _, S, .cons f fs => .cons (StarTerm.tupleBiUnion S f) (biUnionTermTuple S fs)

/-- Unfolding lemma for `biUnionTermTuple` on an empty codomain tuple. -/
@[simp] lemma biUnionTermTuple_nil (S : StarTermTuple C Γ (starTuple σs)) :
    biUnionTermTuple (τs := []) S .nil = .nil := rfl

/-- Unfolding lemma for `biUnionTermTuple` on a cons codomain tuple. -/
@[simp] lemma biUnionTermTuple_cons (S : StarTermTuple C Γ (starTuple σs))
    (f : StarTerm C Γ (arrowList σs (.star τ)))
    (fs : StarTermTuple C Γ (funTuple σs (starTuple τs))) :
    biUnionTermTuple (τs := τ :: τs) S (.cons f fs) =
      .cons (StarTerm.tupleBiUnion S f) (biUnionTermTuple S fs) := rfl

end StarTermTuple

namespace ClosedStarTermTuple

/-- Closed identity tuple combinator $\boldsymbol{a} \mapsto \boldsymbol{a}$. -/
def idTuple (σs : List (StarType W)) : ClosedStarTermTuple C (funTuple σs σs) :=
  StarTermTuple.lamsTuple (StarTermTuple.varsRevPrefix σs [])

/-- Unfolding lemma for `idTuple`. -/
lemma idTuple_def (σs : List (StarType W)) :
    idTuple (C := C) σs = StarTermTuple.lamsTuple (StarTermTuple.varsRevPrefix σs []) := rfl

/-- Closed constant tuple combinator $\boldsymbol{a} \mapsto \boldsymbol{t}$. -/
def constTuple (σs : List (StarType W)) (t : ClosedStarTermTuple C τs) :
    ClosedStarTermTuple C (funTuple σs τs) :=
  StarTermTuple.lamsTuple (StarTermTuple.ofClosed t)

/-- Unfolding lemma for `constTuple`. -/
lemma constTuple_def (σs : List (StarType W)) (t : ClosedStarTermTuple C τs) :
    constTuple σs t = StarTermTuple.lamsTuple (StarTermTuple.ofClosed t) := rfl

/-- Closed composition combinator
$\boldsymbol{a} \mapsto \boldsymbol{g}(\boldsymbol{f}(\boldsymbol{a}))$. -/
def compTuple (g : ClosedStarTermTuple C (funTuple βs γs))
    (f : ClosedStarTermTuple C (funTuple αs βs)) :
    ClosedStarTermTuple C (funTuple αs γs) :=
  StarTermTuple.lamsTuple
    (StarTermTuple.applyTermTuple (StarTermTuple.ofClosed g)
      (StarTermTuple.applyTermTuple (StarTermTuple.ofClosed f)
        (StarTermTuple.varsRevPrefix αs [])))

/-- Unfolding lemma for `compTuple`. -/
lemma compTuple_def (g : ClosedStarTermTuple C (funTuple βs γs))
    (f : ClosedStarTermTuple C (funTuple αs βs)) :
    compTuple g f = StarTermTuple.lamsTuple
      (StarTermTuple.applyTermTuple (StarTermTuple.ofClosed g)
        (StarTermTuple.applyTermTuple (StarTermTuple.ofClosed f)
          (StarTermTuple.varsRevPrefix αs []))) := rfl

/-- Closed left projection combinator $(\boldsymbol{a}, \boldsymbol{b}) \mapsto \boldsymbol{a}$. -/
def projLeftTuple (αs βs : List (StarType W)) :
    ClosedStarTermTuple C (funTuple (αs ++ βs) αs) :=
  StarTermTuple.lamsTuple (StarTermTuple.varsRevSplitLeft αs βs [])

/-- Unfolding lemma for `projLeftTuple`. -/
lemma projLeftTuple_def (αs βs : List (StarType W)) :
    projLeftTuple (C := C) αs βs =
      StarTermTuple.lamsTuple (StarTermTuple.varsRevSplitLeft αs βs []) := rfl

/-- Closed right projection combinator $(\boldsymbol{a}, \boldsymbol{b}) \mapsto \boldsymbol{b}$. -/
def projRightTuple (αs βs : List (StarType W)) :
    ClosedStarTermTuple C (funTuple (αs ++ βs) βs) :=
  StarTermTuple.lamsTuple (StarTermTuple.varsRevSplitRight αs βs [])

/-- Unfolding lemma for `projRightTuple`. -/
lemma projRightTuple_def (αs βs : List (StarType W)) :
    projRightTuple (C := C) αs βs =
      StarTermTuple.lamsTuple (StarTermTuple.varsRevSplitRight αs βs []) := rfl

/-- Closed singleton-lifting combinator $\boldsymbol{a} \mapsto \{\boldsymbol{a}\}$. -/
def singletonFunTuple (σs : List (StarType W)) :
    ClosedStarTermTuple C (funTuple σs (starTuple σs)) :=
  StarTermTuple.lamsTuple
    (StarTermTuple.singletonTermTuple (StarTermTuple.varsRevPrefix σs []))

/-- Unfolding lemma for `singletonFunTuple`. -/
lemma singletonFunTuple_def (σs : List (StarType W)) :
    singletonFunTuple (C := C) σs = StarTermTuple.lamsTuple
      (StarTermTuple.singletonTermTuple (StarTermTuple.varsRevPrefix σs [])) := rfl

end ClosedStarTermTuple

end TermTupleSyntax

/-! ### Semantic evaluation and admissibility laws for term tuples -/

section TermTupleSemantics

variable {W : Type u} {G : W → Type v} {C : StarType W → Type w}
variable {Γ Δ αs βs γs σs τs : List (StarType W)} {σ τ : StarType W}

namespace StarTermTuple

/-- Semantic evaluation of a witnessing term tuple into `TupleVal G τs`. -/
def eval (I : StarTargetInterp G C) : {τs : List (StarType W)} →
    StarTermTuple C Γ τs → TupleVal G Γ → TupleVal G τs
  | [], .nil, _ => PUnit.unit
  | _ :: _, .cons t ts, γ => (t.eval I γ, ts.eval I γ)

/-- Unfolding lemma for `StarTermTuple.eval` on `.nil`. -/
@[simp] lemma eval_nil (I : StarTargetInterp G C) (γ : TupleVal G Γ) :
    (nil (C := C) (Γ := Γ)).eval I γ = PUnit.unit := rfl

/-- Unfolding lemma for `StarTermTuple.eval` on `.cons`. -/
@[simp] lemma eval_cons (I : StarTargetInterp G C)
    (t : StarTerm C Γ τ) (ts : StarTermTuple C Γ τs) (γ : TupleVal G Γ) :
    (cons t ts).eval I γ = (t.eval I γ, ts.eval I γ) := rfl

end StarTermTuple

namespace ClosedStarTermTuple

/-- Semantic evaluation of a closed witnessing term tuple in the empty environment. -/
def eval (I : StarTargetInterp G C) (t : ClosedStarTermTuple C τs) : TupleVal G τs :=
  StarTermTuple.eval I t PUnit.unit

/-- Unfolding lemma for `ClosedStarTermTuple.eval`. -/
lemma eval_def (I : StarTargetInterp G C) (t : ClosedStarTermTuple C τs) :
    ClosedStarTermTuple.eval I t = StarTermTuple.eval I t PUnit.unit := rfl

/-- Unfolding lemma for `ClosedStarTermTuple.eval` on `.nil`. -/
@[simp] lemma eval_nil (I : StarTargetInterp G C) :
    ClosedStarTermTuple.eval I (StarTermTuple.nil (C := C)) = PUnit.unit := rfl

/-- Unfolding lemma for `ClosedStarTermTuple.eval` on `.cons`. -/
@[simp] lemma eval_cons (I : StarTargetInterp G C)
    (t : ClosedStarTerm C τ) (ts : ClosedStarTermTuple C τs) :
    ClosedStarTermTuple.eval I (StarTermTuple.cons t ts) =
      (t.eval I, ClosedStarTermTuple.eval I ts) := rfl

end ClosedStarTermTuple

namespace WitDomain

variable {I : StarTargetInterp G C}

/-- Evaluating any witnessing term tuple on an admissible environment yields an admissible
value tuple. -/
theorem tupleMem_eval (D : WitDomain I) (ts : StarTermTuple C Γ τs) {γ : TupleVal G Γ}
    (hγ : D.tupleMem γ) : D.tupleMem (ts.eval I γ) := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨D.closed_eval t γ hγ, ih⟩

/-- Every closed witnessing term tuple evaluates to an admissible value tuple in `D`. -/
theorem tupleMem_closedEval (D : WitDomain I) (t : ClosedStarTermTuple C τs) :
    D.tupleMem (t.eval I) :=
  D.tupleMem_eval t (γ := PUnit.unit) trivial

end WitDomain

namespace StarTermTuple

/-- Semantic evaluation of a term tuple commutes with variable renaming. -/
@[simp] theorem eval_rename (I : StarTargetInterp G C)
    (ρ : StarRen Γ Δ) (ts : StarTermTuple C Γ τs) (δ : TupleVal G Δ) :
    (ts.rename ρ).eval I δ = ts.eval I (StarRen.evalEnv ρ δ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [ih]

/-- Semantic evaluation of a weakened term tuple ignores the head variable. -/
@[simp] theorem eval_weaken (I : StarTargetInterp G C)
    (ts : StarTermTuple C Γ τs) (x : σ.eval G) (γ : TupleVal G Γ) :
    (ts.weaken (σ := σ)).eval I (x, γ) = ts.eval I γ := by
  induction ts with
  | nil => rfl
  | cons t ts ih => exact Prod.ext (StarTerm.eval_weaken I t x γ) ih

/-- Semantic evaluation of `ts.weakenRev σs` at `TupleVal.appendRev a γ` ignores `a`. -/
@[simp] theorem eval_weakenRev (I : StarTargetInterp G C) (σs : List (StarType W))
    (ts : StarTermTuple C Γ τs) (a : TupleVal G σs) (γ : TupleVal G Γ) :
    (ts.weakenRev σs).eval I (TupleVal.appendRev a γ) = ts.eval I γ := by
  rw [weakenRev_def, eval_rename, evalEnv_liftRev]

/-- Semantic evaluation of an embedded closed term tuple ignores the surrounding environment. -/
@[simp] theorem eval_ofClosed (I : StarTargetInterp G C)
    (ts : ClosedStarTermTuple C τs) (γ : TupleVal G Γ) :
    (ofClosed (Γ := Γ) ts).eval I γ = ts.eval I := by
  rw [ofClosed_def, eval_rename, ClosedStarTermTuple.eval_def]
  rfl

/-- Semantic evaluation of a term tuple commutes with simultaneous substitution. -/
@[simp] theorem eval_subst (I : StarTargetInterp G C)
    (θ : StarSubst C Γ Δ) (ts : StarTermTuple C Γ τs) (δ : TupleVal G Δ) :
    (ts.subst θ).eval I δ = ts.eval I (StarSubst.evalEnv I θ δ) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [ih]

/-- Semantic evaluation of head-variable substitution on a term tuple. -/
@[simp] theorem eval_subst0 (I : StarTargetInterp G C)
    (ts : StarTermTuple C (σ :: Γ) τs) (u : StarTerm C Γ σ) (γ : TupleVal G Γ) :
    (ts.subst0 u).eval I γ = ts.eval I (u.eval I γ, γ) := by
  rw [subst0_def, eval_subst, StarSubst.evalEnv_single]

/-- Semantic evaluation commutes with term tuple concatenation. -/
@[simp] theorem eval_append (I : StarTargetInterp G C)
    (as : StarTermTuple C Γ σs) (bs : StarTermTuple C Γ τs) (γ : TupleVal G Γ) :
    (append as bs).eval I γ = TupleVal.append (as.eval I γ) (bs.eval I γ) := by
  induction as with
  | nil => rfl
  | cons t ts ih => simp [ih]

/-- Semantic evaluation commutes with `splitLeft`. -/
@[simp] theorem eval_splitLeft (I : StarTargetInterp G C)
    (ts : StarTermTuple C Γ (σs ++ τs)) (γ : TupleVal G Γ) :
    (splitLeft (σs := σs) ts).eval I γ = TupleVal.splitLeft (ts.eval I γ) := by
  induction σs with
  | nil => rfl
  | cons σ σs ih =>
    cases ts with
    | cons t ts => exact Prod.ext rfl (ih ts)

/-- Semantic evaluation commutes with `splitRight`. -/
@[simp] theorem eval_splitRight (I : StarTargetInterp G C)
    (ts : StarTermTuple C Γ (σs ++ τs)) (γ : TupleVal G Γ) :
    (splitRight (σs := σs) ts).eval I γ = TupleVal.splitRight (ts.eval I γ) := by
  induction σs with
  | nil => rfl
  | cons σ σs ih =>
    cases ts with
    | cons t ts => exact ih ts

/-- Semantic evaluation of `defaultTermTuple τs` coincides with `TupleVal.defaultTuple`. -/
@[simp] theorem eval_defaultTermTuple (I : StarTargetInterp G C)
    (τs : List (StarType W)) (γ : TupleVal G Γ) :
    (defaultTermTuple (C := C) (Γ := Γ) τs).eval I γ =
      TupleVal.defaultTuple I.defaultGroundVal τs := by
  induction τs with
  | nil => rfl
  | cons τ τs ih => simp [ih]

/-- Semantic evaluation of `varsRevPrefix σs Γ` at `TupleVal.appendRev a γ` recovers `a`. -/
@[simp] theorem eval_varsRevPrefix (I : StarTargetInterp G C)
    (σs Γ : List (StarType W)) (a : TupleVal G σs) (γ : TupleVal G Γ) :
    (varsRevPrefix (C := C) σs Γ).eval I (TupleVal.appendRev a γ) = a := by
  induction σs generalizing Γ with
  | nil => cases a; rfl
  | cons σ σs ih =>
    rcases a with ⟨x, a⟩
    exact Prod.ext (StarVar.eval_liftRev σs .here a (x, γ)) (ih (σ :: Γ) a (x, γ))

/-- Semantic evaluation of `varsRevSplitLeft` at `appendRev (append a b) γ` recovers `a`. -/
@[simp] theorem eval_varsRevSplitLeft (I : StarTargetInterp G C)
    (αs βs Γ : List (StarType W)) (a : TupleVal G αs) (b : TupleVal G βs) (γ : TupleVal G Γ) :
    (varsRevSplitLeft (C := C) αs βs Γ).eval I
      (TupleVal.appendRev (TupleVal.append a b) γ) = a := by
  simp [varsRevSplitLeft_def]

/-- Semantic evaluation of `varsRevSplitRight` at `appendRev (append a b) γ` recovers `b`. -/
@[simp] theorem eval_varsRevSplitRight (I : StarTargetInterp G C)
    (αs βs Γ : List (StarType W)) (a : TupleVal G αs) (b : TupleVal G βs) (γ : TupleVal G Γ) :
    (varsRevSplitRight (C := C) αs βs Γ).eval I
      (TupleVal.appendRev (TupleVal.append a b) γ) = b := by
  simp [varsRevSplitRight_def]

/-- Semantic evaluation of `varsRevSplit3₁` at `appendRev (append (append a b) c) γ`
recovers `a`. -/
@[simp] theorem eval_varsRevSplit3₁ (I : StarTargetInterp G C)
    (αs βs γs Γ : List (StarType W))
    (a : TupleVal G αs) (b : TupleVal G βs) (c : TupleVal G γs) (γ : TupleVal G Γ) :
    (varsRevSplit3₁ (C := C) αs βs γs Γ).eval I
      (TupleVal.appendRev (TupleVal.append (TupleVal.append a b) c) γ) = a := by
  simp [varsRevSplit3₁_def]

/-- Semantic evaluation of `varsRevSplit3₂` at `appendRev (append (append a b) c) γ`
recovers `b`. -/
@[simp] theorem eval_varsRevSplit3₂ (I : StarTargetInterp G C)
    (αs βs γs Γ : List (StarType W))
    (a : TupleVal G αs) (b : TupleVal G βs) (c : TupleVal G γs) (γ : TupleVal G Γ) :
    (varsRevSplit3₂ (C := C) αs βs γs Γ).eval I
      (TupleVal.appendRev (TupleVal.append (TupleVal.append a b) c) γ) = b := by
  simp [varsRevSplit3₂_def]

/-- Semantic evaluation of `varsRevSplit3₃` at `appendRev (append (append a b) c) γ`
recovers `c`. -/
@[simp] theorem eval_varsRevSplit3₃ (I : StarTargetInterp G C)
    (αs βs γs Γ : List (StarType W))
    (a : TupleVal G αs) (b : TupleVal G βs) (c : TupleVal G γs) (γ : TupleVal G Γ) :
    (varsRevSplit3₃ (C := C) αs βs γs Γ).eval I
      (TupleVal.appendRev (TupleVal.append (TupleVal.append a b) c) γ) = c := by
  simp [varsRevSplit3₃_def]

end StarTermTuple

namespace StarTerm

/-- Semantic evaluation of `StarTerm.apps` equals `TupleVal.applyArrowList`. -/
@[simp] theorem eval_apps (I : StarTargetInterp G C)
    (f : StarTerm C Γ (arrowList σs τ)) (xs : StarTermTuple C Γ σs) (γ : TupleVal G Γ) :
    (apps f xs).eval I γ = TupleVal.applyArrowList (f.eval I γ) (xs.eval I γ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

/-- Semantic evaluation of `StarTerm.tupleBiUnion` equals `TupleVal.tupleBiUnion`. -/
@[simp] theorem eval_tupleBiUnion (I : StarTargetInterp G C)
    (S : StarTermTuple C Γ (starTuple σs)) (f : StarTerm C Γ (arrowList σs (.star τ)))
    (γ : TupleVal G Γ) :
    (tupleBiUnion S f).eval I γ = TupleVal.tupleBiUnion (S.eval I γ) (f.eval I γ) := by
  induction σs generalizing Γ with
  | nil => cases S; rfl
  | cons σ σs ih =>
    cases S with
    | cons s ss =>
      change NonemptyFinSet.biUnion (s.eval I γ)
          (fun x ↦ (tupleBiUnion (σs := σs) ss.weaken
            (.app f.weaken (.var .here))).eval I (x, γ)) =
        NonemptyFinSet.biUnion (s.eval I γ)
          (fun x ↦ TupleVal.tupleBiUnion (σs := σs) (ss.eval I γ) ((f.eval I γ) x))
      congr 1
      funext x
      rw [ih ss.weaken (.app f.weaken (.var .here)) (x, γ)]
      have hss : (ss.weaken (σ := σ)).eval I (x, γ) = ss.eval I γ :=
        StarTermTuple.eval_weaken I ss x γ
      have hf : (StarTerm.app f.weaken (.var .here)).eval I (x, γ) = (f.eval I γ) x :=
        congrFun (StarTerm.eval_weaken I f x γ) x
      exact congrArg₂ (TupleVal.tupleBiUnion (σs := σs)) hss hf

end StarTerm

namespace StarTermTuple

/-- Semantic evaluation of `applyTermTuple` equals `TupleVal.applyTuple`. -/
@[simp] theorem eval_applyTermTuple (I : StarTargetInterp G C)
    (fs : StarTermTuple C Γ (funTuple σs τs)) (xs : StarTermTuple C Γ σs) (γ : TupleVal G Γ) :
    (applyTermTuple fs xs).eval I γ = TupleVal.applyTuple (fs.eval I γ) (xs.eval I γ) := by
  induction τs with
  | nil => cases fs; rfl
  | cons τ τs ih =>
    cases fs with
    | cons f fs => exact Prod.ext (StarTerm.eval_apps I f xs γ) (ih fs)

/-- Applying the evaluation of `lamsTuple ts` to `a` evaluates `ts` at `appendRev a γ`. -/
@[simp] theorem eval_lamsTuple (I : StarTargetInterp G C)
    (ts : StarTermTuple C (σs.reverseAux Γ) τs) (a : TupleVal G σs) (γ : TupleVal G Γ) :
    TupleVal.applyTuple ((lamsTuple ts).eval I γ) a = ts.eval I (TupleVal.appendRev a γ) := by
  induction τs with
  | nil => cases ts; rfl
  | cons τ τs ih =>
    cases ts with
    | cons t ts => exact Prod.ext (StarTerm.eval_lams I t a γ) (ih ts)

/-- Semantic evaluation of `singletonTermTuple` equals `TupleVal.singletonTuple`. -/
@[simp] theorem eval_singletonTermTuple (I : StarTargetInterp G C)
    (xs : StarTermTuple C Γ τs) (γ : TupleVal G Γ) :
    (singletonTermTuple xs).eval I γ = TupleVal.singletonTuple (xs.eval I γ) := by
  induction xs with
  | nil => rfl
  | cons t ts ih => exact Prod.ext rfl ih

/-- Semantic evaluation of `unionTermTuple` equals `TupleVal.unionTuple`. -/
@[simp] theorem eval_unionTermTuple (I : StarTargetInterp G C)
    (S T : StarTermTuple C Γ (starTuple τs)) (γ : TupleVal G Γ) :
    (unionTermTuple S T).eval I γ = TupleVal.unionTuple (S.eval I γ) (T.eval I γ) := by
  induction τs with
  | nil => cases S; cases T; rfl
  | cons τ τs ih =>
    cases S with
    | cons s ss =>
      cases T with
      | cons t ts => exact Prod.ext rfl (ih ss ts)

/-- Semantic evaluation of `biUnionTermTuple` equals `TupleVal.biUnionTuple`. -/
@[simp] theorem eval_biUnionTermTuple (I : StarTargetInterp G C)
    (S : StarTermTuple C Γ (starTuple σs)) (fs : StarTermTuple C Γ (funTuple σs (starTuple τs)))
    (γ : TupleVal G Γ) :
    (biUnionTermTuple S fs).eval I γ = TupleVal.biUnionTuple (S.eval I γ) (fs.eval I γ) := by
  induction τs with
  | nil => cases fs; rfl
  | cons τ τs ih =>
    cases fs with
    | cons f fs => exact Prod.ext (StarTerm.eval_tupleBiUnion I S f γ) (ih fs)

end StarTermTuple

namespace ClosedStarTermTuple

/-- Applying the closed evaluation of `lamsTuple ts` to `a` evaluates `ts` at
`appendRev a PUnit.unit`. -/
@[simp] theorem eval_lamsTuple (I : StarTargetInterp G C)
    (ts : StarTermTuple C (σs.reverseAux []) τs) (a : TupleVal G σs) :
    TupleVal.applyTuple (ClosedStarTermTuple.eval I (StarTermTuple.lamsTuple ts)) a =
      ts.eval I (TupleVal.appendRev a (PUnit.unit : TupleVal G [])) :=
  StarTermTuple.eval_lamsTuple (Γ := []) I ts a PUnit.unit

/-- Semantic action of `idTuple`: applying `idTuple σs` to `a` returns `a`. -/
@[simp] theorem eval_idTuple (I : StarTargetInterp G C) (σs : List (StarType W))
    (a : TupleVal G σs) :
    TupleVal.applyTuple ((idTuple (C := C) σs).eval I) a = a := by
  rw [idTuple_def, eval_lamsTuple]
  exact StarTermTuple.eval_varsRevPrefix I σs [] a PUnit.unit

/-- Semantic action of `constTuple`: applying `constTuple σs t` to `a` returns `t.eval I`. -/
@[simp] theorem eval_constTuple (I : StarTargetInterp G C) (σs : List (StarType W))
    (t : ClosedStarTermTuple C τs) (a : TupleVal G σs) :
    TupleVal.applyTuple ((constTuple σs t).eval I) a = t.eval I := by
  rw [constTuple_def, eval_lamsTuple]
  exact StarTermTuple.eval_ofClosed I t _

/-- Semantic action of `compTuple`: applying `compTuple g f` to `a` evaluates `g (f a)`. -/
@[simp] theorem eval_compTuple (I : StarTargetInterp G C)
    (g : ClosedStarTermTuple C (funTuple βs γs)) (f : ClosedStarTermTuple C (funTuple αs βs))
    (a : TupleVal G αs) :
    TupleVal.applyTuple ((compTuple g f).eval I) a =
      TupleVal.applyTuple (g.eval I) (TupleVal.applyTuple (f.eval I) a) := by
  rw [compTuple_def, eval_lamsTuple, StarTermTuple.eval_applyTermTuple,
    StarTermTuple.eval_ofClosed, StarTermTuple.eval_applyTermTuple, StarTermTuple.eval_ofClosed]
  exact congrArg (fun x ↦ TupleVal.applyTuple (g.eval I) (TupleVal.applyTuple (f.eval I) x))
    (StarTermTuple.eval_varsRevPrefix I αs [] a PUnit.unit)

/-- Semantic action of `projLeftTuple` on a concatenated tuple `append a b`. -/
@[simp] theorem eval_projLeftTuple (I : StarTargetInterp G C)
    (αs βs : List (StarType W)) (a : TupleVal G αs) (b : TupleVal G βs) :
    TupleVal.applyTuple ((projLeftTuple (C := C) αs βs).eval I) (TupleVal.append a b) = a := by
  rw [projLeftTuple_def, eval_lamsTuple]
  exact StarTermTuple.eval_varsRevSplitLeft I αs βs [] a b PUnit.unit

/-- Semantic action of `projRightTuple` on a concatenated tuple `append a b`. -/
@[simp] theorem eval_projRightTuple (I : StarTargetInterp G C)
    (αs βs : List (StarType W)) (a : TupleVal G αs) (b : TupleVal G βs) :
    TupleVal.applyTuple ((projRightTuple (C := C) αs βs).eval I) (TupleVal.append a b) = b := by
  rw [projRightTuple_def, eval_lamsTuple]
  exact StarTermTuple.eval_varsRevSplitRight I αs βs [] a b PUnit.unit

/-- Semantic action of `singletonFunTuple`: applying `singletonFunTuple σs` to `a` returns `{a}`. -/
@[simp] theorem eval_singletonFunTuple (I : StarTargetInterp G C) (σs : List (StarType W))
    (a : TupleVal G σs) :
    TupleVal.applyTuple ((singletonFunTuple (C := C) σs).eval I) a =
      TupleVal.singletonTuple a := by
  rw [singletonFunTuple_def, eval_lamsTuple, StarTermTuple.eval_singletonTermTuple]
  exact congrArg TupleVal.singletonTuple
    (StarTermTuple.eval_varsRevPrefix I σs [] a PUnit.unit)

end ClosedStarTermTuple

end TermTupleSemantics

end FunctionalInterpretation
