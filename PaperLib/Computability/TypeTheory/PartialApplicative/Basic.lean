module

public import PaperLib.Computability.TypeTheory.CombinatoryAlgebra
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.PFun

import Mathlib.Algebra.Group.Nat.Defs

/-!
# Partial Applicative Structures

This module develops the general theory of partial applicative structures (PASs) on an arbitrary
carrier type $R$, modeled via partial binary application
`PaperLib.Computability.PartialApplicative.papp : R → R →. R`, under standard Lean axioms.
We define represented partial endofunctions `[r] := PartialApplicative.rep P r`, applicative
terms `PartialApplicative.Term` with strict call-by-value evaluation `Term.eval`, strict Kleene
equality `PartialApplicative.StrictEq`, canonical constructors (`ofMul`, `ofOption`, `pi2`),
standard structural, monoidal, and combinatory predicates, core algebraic and combinatory laws
(triviality consequences, submonoid characterization of `HasId ∧ HasComp`, right-identity
extensionality, associativity-induced composition, identity equivalence under commutativity, and
$K$/$S$/PCA combinator laws), bridges from `Monoid` and `CombinatoryAlgebra`, and separating
witnesses.

## Main definitions

- `PaperLib.Computability.PartialApplicative`, `PaperLib.Computability.PartialApplicative.rep`,
  `PaperLib.Computability.PartialApplicative.Term`,
  `PaperLib.Computability.PartialApplicative.Term.eval`,
  `PaperLib.Computability.PartialApplicative.StrictEq`: core structure, represented partial maps,
  applicative syntax and evaluation, and strict equality on `Part`.
- `PartialApplicative.ofMul`, `PartialApplicative.ofOption`, `PartialApplicative.pi2`: canonical
  constructors from total binary multiplications, option-valued maps, and second projection.
- `PartialApplicative.IsFinite`, `PartialApplicative.IsTotal`, `PartialApplicative.IsTrivial`,
  `PartialApplicative.HasConst`, `PartialApplicative.HasId`, `PartialApplicative.HasExt`,
  `PartialApplicative.HasComp`, `PartialApplicative.HasRightId`, `PartialApplicative.IsAssoc`,
  `PartialApplicative.IsAb`, `PartialApplicative.HasK`, `PartialApplicative.HasS`,
  `PartialApplicative.IsPCA`, `PartialApplicative.IsMonoidPAS`: structural, monoidal, and
  combinatory predicates with `_def` and `_iff` APIs.

## Main results

- `PartialApplicative.hasId_and_hasComp_iff_submonoid`: characterization of `HasId ∧ HasComp` as
  `Set.range P.rep` containing `PFun.id R` and being closed under `PFun.comp`.
- `PartialApplicative.HasRightId.hasExt`, `PartialApplicative.IsTotal.rep_comp_eq_of_isAssoc`,
  `PartialApplicative.hasId_and_isAb_iff_hasRightId_and_isAb`: right-identity, associativity, and
  commutativity laws.
- `PartialApplicative.HasK.hasConst`, `PartialApplicative.HasK.nonempty`,
  `PartialApplicative.IsPCA.hasId`, `PartialApplicative.IsPCA.hasComp`: combinatory completeness
  laws for $K$ and partial combinatory algebras.
- `PartialApplicative.ofMul_isMonoidPAS`, `PartialApplicative.ofMul_isPCA`,
  `PartialApplicative.ofMul_engeler_isPCA`, `PartialApplicative.exists_nontrivial_isPCA`,
  `PartialApplicative.ofMul_nat_isMonoidPAS`, `PartialApplicative.pi2_bool_isTotal`,
  `PartialApplicative.not_pi2_bool_hasExt`, `PartialApplicative.partialHeadNat`: bridges to
  `Monoid` and `CombinatoryAlgebra` and concrete separating witnesses.

## References

- J. van Oosten, *Realizability: An Introduction to its Categorical Side*, Studies in Logic and
  the Foundations of Mathematics 152, Elsevier, 2008, ISBN 978-0-444-51584-1.
- S. Feferman, *A language and axioms for explicit mathematics*, Lecture Notes in Mathematics,
  1975, DOI 10.1007/bfb0062852.
- M. J. Beeson, *Foundations of Constructive Mathematics*, Springer-Verlag, 1985,
  DOI 10.1007/978-3-642-68952-9.
- E. Engeler, *Algebras and combinators*, Algebra Universalis, 1981, DOI 10.1007/bf02483849.
- H. P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, North-Holland, 1984,
  ISBN 0-444-87508-5.
- J. R. Hindley and J. P. Seldin, *Lambda-Calculus and Combinators: An Introduction*, Cambridge
  University Press, 2008, ISBN 978-0-521-89885-0.
-/

public section

universe u

namespace PaperLib.Computability

/-- A partial applicative structure (PAS) on a carrier type $R$ equips $R$ with a partial binary
application operation `papp : R → R →. R`. -/
@[ext]
structure PartialApplicative (R : Type u) where
  /-- Partial binary application $(a, b) \mapsto a \cdot b$. -/
  papp : R → R →. R

namespace PartialApplicative

section Core

variable {R : Type u}

/-- Pointwise extensionality for partial applicative structures. -/
theorem ext_apply {P Q : PartialApplicative R} (h : ∀ a b : R, P.papp a b = Q.papp a b) :
    P = Q :=
  PartialApplicative.ext (funext fun a ↦ funext (h a))

/-- The partial endofunction $[r] : R \rightharpoonup R$ represented by $r \in R$, given by
$[r](a) = r \cdot a$. -/
def rep (P : PartialApplicative R) (r : R) : R →. R := P.papp r

lemma rep_def (P : PartialApplicative R) (r : R) : P.rep r = P.papp r := by rfl

@[simp, grind =] lemma rep_apply (P : PartialApplicative R) (r a : R) : P.rep r a = P.papp r a := by
  rfl

/-- Closed applicative terms built from atomic constants in $R$ and binary application. -/
inductive Term (R : Type u) : Type u
  /-- An atomic element $r \in R$. -/
  | atom : R → Term R
  /-- Binary formal application $t_1\, t_2$. -/
  | app : Term R → Term R → Term R
  deriving Repr, DecidableEq

namespace Term

/-- Strict call-by-value evaluation of an applicative term in a PAS `P`. -/
def eval (P : PartialApplicative R) : Term R → Part R
  | .atom r => Part.some r
  | .app t₁ t₂ => (t₁.eval P).bind fun a ↦ (t₂.eval P).bind fun b ↦ P.papp a b

@[simp, grind =] lemma eval_atom (P : PartialApplicative R) (r : R) :
    (Term.atom r).eval P = Part.some r := by rfl

@[simp, grind =] lemma eval_app (P : PartialApplicative R) (t₁ t₂ : Term R) :
    (Term.app t₁ t₂).eval P =
      (t₁.eval P).bind fun a ↦ (t₂.eval P).bind fun b ↦ P.papp a b := by rfl

/-- Membership characterization for evaluating an atomic term. -/
lemma mem_eval_atom_iff (P : PartialApplicative R) (r x : R) :
    x ∈ (Term.atom r).eval P ↔ x = r := Part.mem_some_iff

/-- Membership characterization for evaluating an application term. -/
lemma mem_eval_app_iff (P : PartialApplicative R) (t₁ t₂ : Term R) (x : R) :
    x ∈ (Term.app t₁ t₂).eval P ↔ ∃ a ∈ t₁.eval P, ∃ b ∈ t₂.eval P, x ∈ P.papp a b := by
  simp only [eval_app, Part.mem_bind_iff]

end Term

/-- Strict (directed) equality on partial values `Part α`: both `x` and `y` are defined and have
the same value. -/
def StrictEq {α : Type*} (x y : Part α) : Prop := ∃ v : α, v ∈ x ∧ v ∈ y

@[grind =] lemma strictEq_iff {α : Type*} (x y : Part α) :
    StrictEq x y ↔ ∃ v : α, v ∈ x ∧ v ∈ y := Iff.rfl

/-- Symmetry of strict equality. -/
lemma StrictEq.symm {α : Type*} {x y : Part α} (h : StrictEq x y) : StrictEq y x :=
  let ⟨v, hx, hy⟩ := h; ⟨v, hy, hx⟩

/-- Transitivity of strict equality. -/
lemma StrictEq.trans {α : Type*} {x y z : Part α} (hxy : StrictEq x y) (hyz : StrictEq y z) :
    StrictEq x z := by
  rcases hxy with ⟨v, hx, hy⟩
  rcases hyz with ⟨_, hy', hz⟩
  exact ⟨v, hx, Part.mem_unique hy hy' ▸ hz⟩

/-- Strict equality implies Kleene equality in `Part α`. -/
lemma StrictEq.eq {α : Type*} {x y : Part α} (h : StrictEq x y) : x = y :=
  let ⟨_, hx, hy⟩ := h; Part.mem_right_unique hx hy

/-- Left definedness from strict equality. -/
lemma StrictEq.dom_left {α : Type*} {x y : Part α} (h : StrictEq x y) : x.Dom :=
  let ⟨v, hx, _⟩ := h; Part.dom_iff_mem.mpr ⟨v, hx⟩

/-- Right definedness from strict equality. -/
lemma StrictEq.dom_right {α : Type*} {x y : Part α} (h : StrictEq x y) : y.Dom :=
  h.symm.dom_left

/-- Strict equality holds iff the left operand is defined and equals the right operand. -/
lemma strictEq_iff_dom_and_eq {α : Type*} (x y : Part α) : StrictEq x y ↔ x.Dom ∧ x = y :=
  ⟨fun h ↦ ⟨h.dom_left, h.eq⟩, fun ⟨hx, hxy⟩ ↦ hxy ▸ ⟨x.get hx, Part.get_mem hx, Part.get_mem hx⟩⟩

/-- Self strict equality holds if and only if the partial value is defined. -/
lemma strictEq_self_iff {α : Type*} (x : Part α) : StrictEq x x ↔ x.Dom := by
  simp [strictEq_iff, Part.dom_iff_mem]

/-- Strict equality with `Part.some a` on the left reduces to membership in the right argument. -/
lemma strictEq_some_left {α : Type*} (a : α) (y : Part α) :
    StrictEq (Part.some a) y ↔ a ∈ y :=
  ⟨fun ⟨_, hv, hy⟩ ↦ (Part.mem_some_iff.mp hv) ▸ hy, fun hy ↦ ⟨a, Part.mem_some a, hy⟩⟩

/-- Strict equality with `Part.some a` on the right reduces to membership in the left argument. -/
lemma strictEq_some_right {α : Type*} (x : Part α) (a : α) :
    StrictEq x (Part.some a) ↔ a ∈ x :=
  ⟨fun ⟨_, hx, hv⟩ ↦ (Part.mem_some_iff.mp hv) ▸ hx, fun hx ↦ ⟨a, hx, Part.mem_some a⟩⟩

private lemma mem_bind_pfun {α β : Type*} (x : Part α) (f : α →. β) (b : β) :
    b ∈ x.bind f ↔ ∃ a ∈ x, b ∈ f a := Part.mem_bind_iff

private lemma bind_some_pfun {α β : Type*} (a : α) (f : α →. β) :
    (Part.some a).bind f = f a := Part.bind_some a f

end Core

section Constructors

/-- Canonical total partial applicative structure induced by a magma multiplication `[Mul R]`. -/
def ofMul (R : Type u) [Mul R] : PartialApplicative R := ⟨fun a b ↦ Part.some (a * b)⟩

lemma ofMul_def (R : Type u) [Mul R] : ofMul R = ⟨fun a b ↦ Part.some (a * b)⟩ := by rfl

@[simp, grind =] lemma ofMul_papp (R : Type u) [Mul R] (a b : R) :
    (ofMul R).papp a b = Part.some (a * b) := by rfl

lemma ofMul_rep (R : Type u) [Mul R] (r b : R) :
    (ofMul R).rep r b = Part.some (r * b) := by rfl

/-- Partial applicative structure constructed from an `Option`-valued binary operation. -/
def ofOption {R : Type u} (f : R → R → Option R) : PartialApplicative R :=
  ⟨fun a b ↦ Part.ofOption (f a b)⟩

lemma ofOption_def {R : Type u} (f : R → R → Option R) :
    ofOption f = ⟨fun a b ↦ Part.ofOption (f a b)⟩ := by rfl

@[simp, grind =] lemma ofOption_papp {R : Type u} (f : R → R → Option R) (a b : R) :
    (ofOption f).papp a b = Part.ofOption (f a b) := by rfl

/-- Membership characterization for application in `ofOption f`. -/
lemma mem_ofOption_papp_iff {R : Type u} (f : R → R → Option R) (a b c : R) :
    c ∈ (ofOption f).papp a b ↔ c ∈ f a b := Part.mem_ofOption

/-- The total second-projection partial applicative structure $(a, b) \mapsto b$ on $R$. -/
def pi2 (R : Type u) : PartialApplicative R := ⟨fun _ b ↦ Part.some b⟩

lemma pi2_def (R : Type u) : pi2 R = ⟨fun _ b ↦ Part.some b⟩ := by rfl

@[simp, grind =] lemma pi2_papp (R : Type u) (a b : R) :
    (pi2 R).papp a b = Part.some b := by rfl

@[simp] lemma pi2_rep (R : Type u) (r : R) : (pi2 R).rep r = PFun.id R := by rfl

end Constructors

section Predicates

variable {R : Type u} (P : PartialApplicative R)

/-- Finiteness of the underlying carrier `R` (equivalently, of the graph of `P.papp`) of a
partial applicative structure. -/
def IsFinite (P : PartialApplicative R) : Prop :=
  Finite (Σ a : R, {f : R →. R // f = P.papp a})

@[simp, grind =] lemma isFinite_iff : P.IsFinite ↔ Finite R :=
  Equiv.finite_iff
    ⟨fun s ↦ s.1, fun a ↦ ⟨a, ⟨P.papp a, rfl⟩⟩,
      fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl, fun _ ↦ rfl⟩

/-- Totality: `P.papp a b` is defined for all $a, b \in R$. -/
@[expose] def IsTotal : Prop := ∀ a b : R, (P.papp a b).Dom

lemma isTotal_def : P.IsTotal = ∀ a b : R, (P.papp a b).Dom := by rfl

@[grind =] lemma isTotal_iff : P.IsTotal ↔ ∀ a b : R, (P.papp a b).Dom := Iff.rfl

/-- Triviality: the carrier `R` is a subsingleton and `a ∈ P.papp a a` for all $a \in R$. -/
def IsTrivial : Prop := Subsingleton R ∧ ∀ a : R, a ∈ P.papp a a

lemma isTrivial_def : P.IsTrivial = (Subsingleton R ∧ ∀ a : R, a ∈ P.papp a a) := by rfl

@[grind =] lemma isTrivial_iff :
    P.IsTrivial ↔ Subsingleton R ∧ ∀ a : R, a ∈ P.papp a a := Iff.rfl

/-- Under `[Nonempty R]`, `Subsingleton R` is equivalent to `Nonempty (Unique R)`. -/
lemma subsingleton_iff_nonempty_unique [Nonempty R] : Subsingleton R ↔ Nonempty (Unique R) := by
  refine ⟨fun _ ↦ ?_, fun ⟨u⟩ ↦ ⟨fun a b ↦ (u.uniq a).trans (u.uniq b).symm⟩⟩
  obtain ⟨r₀⟩ := ‹Nonempty R›
  exact ⟨⟨⟨r₀⟩, fun a ↦ Subsingleton.elim a r₀⟩⟩

/-- Under `[Nonempty R]`, `P.IsTrivial` is equivalent to `Nonempty (Unique R)` together with
`∀ a : R, a ∈ P.papp a a`. -/
lemma isTrivial_iff_nonempty_unique [Nonempty R] :
    P.IsTrivial ↔ Nonempty (Unique R) ∧ ∀ a : R, a ∈ P.papp a a := by
  rw [isTrivial_iff, subsingleton_iff_nonempty_unique]

/-- In a trivial partial applicative structure, every application `P.papp a b` is `Part.some a`. -/
lemma IsTrivial.papp_eq_some {P : PartialApplicative R} (h : P.IsTrivial) (a b : R) :
    P.papp a b = Part.some a := by
  have _ : Subsingleton R := h.1
  rw [Subsingleton.elim b a]
  exact Part.eq_some_iff.mpr (h.2 a)

/-- Existence of constant combinators: every $a \in R$ is represented by some constant function
$[c]$. -/
def HasConst : Prop := ∀ a : R, ∃ c : R, ∀ b : R, a ∈ P.papp c b

lemma hasConst_def : P.HasConst = ∀ a : R, ∃ c : R, ∀ b : R, a ∈ P.papp c b := by rfl

@[grind =] lemma hasConst_iff :
    P.HasConst ↔ ∀ a : R, ∃ c : R, ∀ b : R, a ∈ P.papp c b := Iff.rfl

/-- Existence of a left identity $i \in R$ satisfying $i \cdot a \simeq a$ for all $a \in R$. -/
def HasId : Prop := ∃ i : R, ∀ a : R, a ∈ P.papp i a

lemma hasId_def : P.HasId = ∃ i : R, ∀ a : R, a ∈ P.papp i a := by rfl

@[grind =] lemma hasId_iff : P.HasId ↔ ∃ i : R, ∀ a : R, a ∈ P.papp i a := Iff.rfl

/-- Extensionality: elements representing the same partial function coincide ($[r] = [s] \implies
r = s$). -/
def HasExt : Prop := ∀ r s : R, P.rep r = P.rep s → r = s

lemma hasExt_def : P.HasExt = ∀ r s : R, P.rep r = P.rep s → r = s := by rfl

@[grind =] lemma hasExt_iff : P.HasExt ↔ ∀ r s : R, P.rep r = P.rep s → r = s := Iff.rfl

/-- Closure under composition of represented partial functions: $[s] \circ [r] = [t]$ for some
$t \in R$. -/
def HasComp : Prop := ∀ r s : R, ∃ t : R, (P.rep s).comp (P.rep r) = P.rep t

lemma hasComp_def : P.HasComp = ∀ r s : R, ∃ t : R, (P.rep s).comp (P.rep r) = P.rep t := by rfl

@[grind =] lemma hasComp_iff :
    P.HasComp ↔ ∀ r s : R, ∃ t : R, (P.rep s).comp (P.rep r) = P.rep t := Iff.rfl

/-- Existence of a right identity $j \in R$ satisfying $a \cdot j \simeq a$ for all $a \in R$. -/
def HasRightId : Prop := ∃ j : R, ∀ a : R, a ∈ P.papp a j

lemma hasRightId_def : P.HasRightId = ∃ j : R, ∀ a : R, a ∈ P.papp a j := by rfl

@[grind =] lemma hasRightId_iff : P.HasRightId ↔ ∃ j : R, ∀ a : R, a ∈ P.papp a j := Iff.rfl

/-- Associativity of partial application: $a \cdot (b \cdot c) \simeq (a \cdot b) \cdot c$. -/
def IsAssoc : Prop :=
  ∀ a b c : R, (P.papp b c).bind (P.papp a) = (P.papp a b).bind (fun x ↦ P.papp x c)

lemma isAssoc_def :
    P.IsAssoc =
      ∀ a b c : R, (P.papp b c).bind (P.papp a) = (P.papp a b).bind (fun x ↦ P.papp x c) := by
  rfl

@[grind =] lemma isAssoc_iff :
    P.IsAssoc ↔
      ∀ a b c : R, (P.papp b c).bind (P.papp a) = (P.papp a b).bind (fun x ↦ P.papp x c) := Iff.rfl

/-- Commutativity (abelianness) of partial application: $a \cdot b \simeq b \cdot a$. -/
def IsAb : Prop := ∀ a b : R, P.papp a b = P.papp b a

lemma isAb_def : P.IsAb = ∀ a b : R, P.papp a b = P.papp b a := by rfl

@[grind =] lemma isAb_iff : P.IsAb ↔ ∀ a b : R, P.papp a b = P.papp b a := Iff.rfl

/-- Existence of a $K$-combinator $k \in R$ satisfying $(k \cdot a) \cdot b \simeq a$ strictly. -/
def HasK : Prop := ∃ k : R, ∀ a b : R, a ∈ (P.papp k a).bind (fun ka ↦ P.papp ka b)

lemma hasK_def :
    P.HasK = ∃ k : R, ∀ a b : R, a ∈ (P.papp k a).bind (fun ka ↦ P.papp ka b) := by rfl

@[grind =] lemma hasK_iff :
    P.HasK ↔ ∃ k : R, ∀ a b : R, a ∈ (P.papp k a).bind (fun ka ↦ P.papp ka b) := Iff.rfl

/-- Existence of an $S$-combinator $s \in R$ such that $(s \cdot a) \cdot b$ is always defined and
$((s \cdot a) \cdot b) \cdot c \simeq (a \cdot c) \cdot (b \cdot c)$ for all $a, b, c \in R$. -/
def HasS : Prop :=
  ∃ s : R,
    (∀ a b : R, ((P.papp s a).bind (fun sa ↦ P.papp sa b)).Dom) ∧
      ∀ a b c : R,
        ((P.papp s a).bind (fun sa ↦ P.papp sa b)).bind (fun sab ↦ P.papp sab c) =
          (P.papp a c).bind (fun ac ↦ (P.papp b c).bind (P.papp ac))

lemma hasS_def :
    P.HasS =
      ∃ s : R,
        (∀ a b : R, ((P.papp s a).bind (fun sa ↦ P.papp sa b)).Dom) ∧
          ∀ a b c : R,
            ((P.papp s a).bind (fun sa ↦ P.papp sa b)).bind (fun sab ↦ P.papp sab c) =
              (P.papp a c).bind (fun ac ↦ (P.papp b c).bind (P.papp ac)) := by rfl

@[grind =] lemma hasS_iff :
    P.HasS ↔
      ∃ s : R,
        (∀ a b : R, ((P.papp s a).bind (fun sa ↦ P.papp sa b)).Dom) ∧
          ∀ a b c : R,
            ((P.papp s a).bind (fun sa ↦ P.papp sa b)).bind (fun sab ↦ P.papp sab c) =
              (P.papp a c).bind (fun ac ↦ (P.papp b c).bind (P.papp ac)) := Iff.rfl

/-- A partial combinatory algebra (PCA) is a PAS admitting both $K$ and $S$ combinators. -/
def IsPCA : Prop := P.HasK ∧ P.HasS

lemma isPCA_def : P.IsPCA = (P.HasK ∧ P.HasS) := by rfl

@[simp, grind =] lemma isPCA_iff : P.IsPCA ↔ P.HasK ∧ P.HasS := Iff.rfl

/-- A monoid partial applicative structure is total, associative, and admits both right and left
identities. -/
def IsMonoidPAS : Prop := P.IsTotal ∧ P.IsAssoc ∧ P.HasRightId ∧ P.HasId

lemma isMonoidPAS_def :
    P.IsMonoidPAS = (P.IsTotal ∧ P.IsAssoc ∧ P.HasRightId ∧ P.HasId) := by rfl

@[grind =] lemma isMonoidPAS_iff :
    P.IsMonoidPAS ↔ P.IsTotal ∧ P.IsAssoc ∧ P.HasRightId ∧ P.HasId := Iff.rfl

/-- Term-evaluation characterization of `PartialApplicative.HasK`. -/
lemma hasK_iff_term :
    P.HasK ↔ ∃ k : R, ∀ a b : R, a ∈ (Term.app (.app (.atom k) (.atom a)) (.atom b)).eval P := by
  simp [hasK_iff]

/-- Term-evaluation characterization of `PartialApplicative.HasS`. -/
lemma hasS_iff_term :
    P.HasS ↔
      ∃ s : R,
        (∀ a b : R, ((Term.app (.app (.atom s) (.atom a)) (.atom b)).eval P).Dom) ∧
          ∀ a b c : R,
            (Term.app (.app (.app (.atom s) (.atom a)) (.atom b)) (.atom c)).eval P =
              (Term.app (.app (.atom a) (.atom c)) (.app (.atom b) (.atom c))).eval P := by
  simp [hasS_iff]

/-- Term-evaluation characterization of `PartialApplicative.IsAssoc`. -/
lemma isAssoc_iff_term :
    P.IsAssoc ↔
      ∀ a b c : R,
        (Term.app (.atom a) (.app (.atom b) (.atom c))).eval P =
          (Term.app (.app (.atom a) (.atom b)) (.atom c)).eval P := by
  simp [isAssoc_iff]

/-- Every applicative term evaluates to a defined value in a total PAS. -/
theorem Term.eval_dom_of_isTotal {P : PartialApplicative R} (hTot : P.IsTotal) :
    ∀ t : Term R, (t.eval P).Dom
  | .atom r => Part.some_dom r
  | .app t₁ t₂ => by
    rcases Part.dom_iff_mem.mp (Term.eval_dom_of_isTotal hTot t₁) with ⟨a, ha⟩
    rcases Part.dom_iff_mem.mp (Term.eval_dom_of_isTotal hTot t₂) with ⟨b, hb⟩
    rw [Term.eval_app, Part.bind_of_mem ha, Part.bind_of_mem hb]
    exact hTot a b

end Predicates

section TrivialImplications

variable {R : Type u} {P : PartialApplicative R}

/-- A trivial partial applicative structure on a nonempty carrier has a left identity. -/
theorem IsTrivial.hasId [Nonempty R] (h : P.IsTrivial) : P.HasId := by
  obtain ⟨r₀⟩ := ‹Nonempty R›
  have _ : Subsingleton R := h.1
  exact ⟨r₀, fun a ↦ by rw [h.papp_eq_some r₀ a, Subsingleton.elim r₀ a]; exact Part.mem_some a⟩

/-- A trivial partial applicative structure has all constant combinators. -/
theorem IsTrivial.hasConst (h : P.IsTrivial) : P.HasConst :=
  fun a ↦ ⟨a, fun b ↦ by rw [h.papp_eq_some a b]; exact Part.mem_some a⟩

/-- A trivial partial applicative structure is closed under composition of represented maps. -/
theorem IsTrivial.hasComp (h : P.IsTrivial) : P.HasComp := by
  refine fun r s ↦ ⟨r, ?_⟩
  ext a b
  have _ : Subsingleton R := h.1
  simp only [PFun.comp_apply, rep_apply, h.papp_eq_some, bind_some_pfun, Part.mem_some_iff]
  rw [Subsingleton.elim s r]

/-- A trivial partial applicative structure is extensional. -/
theorem IsTrivial.hasExt (h : P.IsTrivial) : P.HasExt :=
  let _ : Subsingleton R := h.1; fun r s _ ↦ Subsingleton.elim r s

/-- A trivial partial applicative structure is total. -/
theorem IsTrivial.isTotal (h : P.IsTrivial) : P.IsTotal :=
  fun a b ↦ by rw [h.papp_eq_some a b]; exact Part.some_dom a

/-- A trivial partial applicative structure is associative. -/
theorem IsTrivial.isAssoc (h : P.IsTrivial) : P.IsAssoc := fun a b c ↦ by
  simp only [h.papp_eq_some, bind_some_pfun, Part.bind_some]

/-- A trivial partial applicative structure is abelian. -/
theorem IsTrivial.isAb (h : P.IsTrivial) : P.IsAb := fun a b ↦ by
  have _ : Subsingleton R := h.1; rw [Subsingleton.elim b a]

/-- A trivial partial applicative structure on a nonempty carrier has a right identity. -/
theorem IsTrivial.hasRightId [Nonempty R] (h : P.IsTrivial) : P.HasRightId := by
  obtain ⟨r₀⟩ := ‹Nonempty R›
  exact ⟨r₀, fun a ↦ by rw [h.papp_eq_some a r₀]; exact Part.mem_some a⟩

/-- A trivial partial applicative structure on a nonempty carrier has a $K$ combinator. -/
theorem IsTrivial.hasK [Nonempty R] (h : P.IsTrivial) : P.HasK := by
  obtain ⟨r₀⟩ := ‹Nonempty R›
  have _ : Subsingleton R := h.1
  refine ⟨r₀, fun a b ↦ ?_⟩
  simp only [h.papp_eq_some, Part.bind_some, Part.mem_some_iff]
  exact Subsingleton.elim a r₀

/-- A trivial partial applicative structure on a nonempty carrier has an $S$ combinator. -/
theorem IsTrivial.hasS [Nonempty R] (h : P.IsTrivial) : P.HasS := by
  obtain ⟨r₀⟩ := ‹Nonempty R›
  have _ : Subsingleton R := h.1
  refine ⟨r₀, fun a b ↦ ?_, fun a b c ↦ ?_⟩
  · simp only [h.papp_eq_some, Part.bind_some, Part.some_dom]
  · simp only [h.papp_eq_some, Part.bind_some, bind_some_pfun, Part.some_inj]
    exact Subsingleton.elim r₀ a

/-- A trivial partial applicative structure on a nonempty carrier is a PCA. -/
theorem IsTrivial.isPCA [Nonempty R] (h : P.IsTrivial) : P.IsPCA := ⟨h.hasK, h.hasS⟩

/-- A trivial partial applicative structure has a finite carrier. -/
theorem IsTrivial.isFinite (h : P.IsTrivial) : P.IsFinite := by
  rw [isFinite_iff]
  have _ : Subsingleton R := h.1
  by_cases hne : Nonempty R
  · obtain ⟨r₀⟩ := hne
    exact Finite.intro ⟨fun _ ↦ (0 : Fin 1), fun _ ↦ r₀,
      fun a ↦ Subsingleton.elim r₀ a, fun i ↦ Subsingleton.elim _ i⟩
  · exact Finite.intro ⟨fun a ↦ False.elim (hne ⟨a⟩), Fin.elim0,
      fun a ↦ False.elim (hne ⟨a⟩), fun i ↦ i.elim0⟩

/-- A trivial partial applicative structure on a nonempty carrier is a monoid PAS. -/
theorem IsTrivial.isMonoidPAS [Nonempty R] (h : P.IsTrivial) : P.IsMonoidPAS :=
  ⟨h.isTotal, h.isAssoc, h.hasRightId, h.hasId⟩

end TrivialImplications

section SubmonoidCharacterization

variable {R : Type u} (P : PartialApplicative R)

/-- `P.HasId` holds if and only if the partial identity `PFun.id R` lies in `Set.range P.rep`. -/
theorem hasId_iff_id_mem_range_rep : P.HasId ↔ PFun.id R ∈ Set.range P.rep := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, PFun.ext fun a b ↦ ?_⟩
    simp only [rep_apply, PFun.id_apply, Part.mem_some_iff]
    exact ⟨fun hb ↦ Part.mem_unique hb (hi a), fun hb ↦ hb ▸ hi a⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, fun a ↦ ?_⟩
    have hia : P.rep i a = PFun.id R a := congr_fun hi a
    rw [rep_apply, PFun.id_apply] at hia
    exact hia ▸ Part.mem_some a

/-- `P.HasComp` holds if and only if `Set.range P.rep` is closed under `PFun.comp`. -/
theorem hasComp_iff_comp_closed_range_rep :
    P.HasComp ↔
      ∀ f ∈ Set.range P.rep, ∀ g ∈ Set.range P.rep, f.comp g ∈ Set.range P.rep := by
  constructor
  · rintro hComp _ ⟨s, rfl⟩ _ ⟨r, rfl⟩
    obtain ⟨t, ht⟩ := hComp r s; exact ⟨t, ht.symm⟩
  · intro hClosed r s
    obtain ⟨t, ht⟩ := hClosed (P.rep s) ⟨s, rfl⟩ (P.rep r) ⟨r, rfl⟩; exact ⟨t, ht.symm⟩

/-- Submonoid characterization: `P.HasId ∧ P.HasComp` holds if and only if `Set.range P.rep`
contains `PFun.id R` and is closed under `PFun.comp`. -/
theorem hasId_and_hasComp_iff_submonoid :
    (P.HasId ∧ P.HasComp) ↔
      PFun.id R ∈ Set.range P.rep ∧
        ∀ f ∈ Set.range P.rep, ∀ g ∈ Set.range P.rep, f.comp g ∈ Set.range P.rep := by
  rw [hasId_iff_id_mem_range_rep, hasComp_iff_comp_closed_range_rep]

end SubmonoidCharacterization

section RightIdAssocAb

variable {R : Type u} {P : PartialApplicative R}

/-- Any partial applicative structure with a right identity is extensional. -/
theorem HasRightId.hasExt (h : P.HasRightId) : P.HasExt := by
  obtain ⟨j, hj⟩ := h
  intro r s hrs
  have hr : r ∈ P.papp r j := hj r
  have hrsj : P.papp r j = P.papp s j := congr_fun hrs j
  exact Part.mem_unique (hrsj ▸ hr) (hj s)

/-- Under associativity, if $t \in s \cdot r$, then $[s] \circ [r] = [t]$. -/
theorem IsAssoc.rep_comp_eq_of_mem (hAssoc : P.IsAssoc) {r s t : R} (ht : t ∈ P.papp s r) :
    (P.rep s).comp (P.rep r) = P.rep t := by
  ext x y
  have hLHS : y ∈ (P.rep s).comp (P.rep r) x ↔ y ∈ (P.papp r x).bind (P.papp s) := Iff.rfl
  rw [hLHS, hAssoc s r x, rep_apply, Part.mem_bind_iff]
  exact ⟨fun ⟨u, hu, hy⟩ ↦ (Part.mem_unique hu ht) ▸ hy, fun hy ↦ ⟨t, ht, hy⟩⟩

/-- In a total associative partial applicative structure, $[s] \circ [r] = [s \cdot r]$. -/
theorem IsTotal.rep_comp_eq_of_isAssoc (hTot : P.IsTotal) (hAssoc : P.IsAssoc) (r s : R) :
    (P.rep s).comp (P.rep r) = P.rep ((P.papp s r).get (hTot s r)) :=
  hAssoc.rep_comp_eq_of_mem (Part.get_mem (hTot s r))

/-- Every total associative partial applicative structure satisfies `HasComp`. -/
theorem IsTotal.hasComp_of_isAssoc (hTot : P.IsTotal) (hAssoc : P.IsAssoc) : P.HasComp :=
  fun r s ↦ ⟨(P.papp s r).get (hTot s r), hTot.rep_comp_eq_of_isAssoc hAssoc r s⟩

/-- In an abelian PAS, a left identity is also a right identity. -/
theorem HasId.hasRightId_of_isAb (hId : P.HasId) (hAb : P.IsAb) : P.HasRightId :=
  let ⟨i, hi⟩ := hId; ⟨i, fun a ↦ (hAb a i).symm ▸ hi a⟩

/-- In an abelian PAS, a right identity is also a left identity. -/
theorem HasRightId.hasId_of_isAb (hRId : P.HasRightId) (hAb : P.IsAb) : P.HasId :=
  let ⟨j, hj⟩ := hRId; ⟨j, fun a ↦ (hAb j a).symm ▸ hj a⟩

/-- In the presence of commutativity `IsAb`, left identity and right identity are equivalent. -/
theorem hasId_and_isAb_iff_hasRightId_and_isAb (P : PartialApplicative R) :
    (P.HasId ∧ P.IsAb) ↔ (P.HasRightId ∧ P.IsAb) :=
  ⟨fun ⟨hId, hAb⟩ ↦ ⟨hId.hasRightId_of_isAb hAb, hAb⟩,
    fun ⟨hRId, hAb⟩ ↦ ⟨hRId.hasId_of_isAb hAb, hAb⟩⟩

end RightIdAssocAb

section CombinatorsAndPCA

variable {R : Type u} {P : PartialApplicative R}

/-- Existence of a $K$ combinator implies existence of all constant combinators. -/
theorem HasK.hasConst (h : P.HasK) : P.HasConst := by
  obtain ⟨k, hk⟩ := h
  intro a
  obtain ⟨ka, hka, _⟩ := Part.mem_bind_iff.mp (hk a a)
  refine ⟨ka, fun b ↦ ?_⟩
  obtain ⟨ka', hka', hka'b⟩ := Part.mem_bind_iff.mp (hk a b)
  rwa [Part.mem_unique hka' hka] at hka'b

/-- Any partial applicative structure admitting a $K$ combinator has a nonempty carrier. -/
lemma HasK.nonempty (h : P.HasK) : Nonempty R := let ⟨k, _⟩ := h; ⟨k⟩

/-- Every partial combinatory algebra admits a left identity $I = (S \cdot K) \cdot K$. -/
theorem IsPCA.hasId (h : P.IsPCA) : P.HasId := by
  obtain ⟨⟨k, hk⟩, ⟨s, hsDom, hsEq⟩⟩ := h
  have hskk_dom : ((P.papp s k).bind (fun sk ↦ P.papp sk k)).Dom := hsDom k k
  let i : R := ((P.papp s k).bind (fun sk ↦ P.papp sk k)).get hskk_dom
  have hi_mem : i ∈ (P.papp s k).bind (fun sk ↦ P.papp sk k) := Part.get_mem hskk_dom
  refine ⟨i, fun a ↦ ?_⟩
  obtain ⟨ka, hka, _⟩ := Part.mem_bind_iff.mp (hk a a)
  have hka_ka : a ∈ P.papp ka ka := by
    obtain ⟨ka', hka', h'⟩ := Part.mem_bind_iff.mp (hk a ka)
    rwa [Part.mem_unique hka' hka] at h'
  have h_rhs : a ∈ (P.papp k a).bind (fun ac ↦ (P.papp k a).bind (P.papp ac)) :=
    Part.mem_bind_iff.mpr ⟨ka, hka, mem_bind_pfun _ _ _ |>.mpr ⟨ka, hka, hka_ka⟩⟩
  rw [← hsEq k k a] at h_rhs
  rcases Part.mem_bind_iff.mp h_rhs with ⟨i', hi', hi'a⟩
  exact (Part.mem_unique hi' hi_mem) ▸ hi'a

/-- Every partial combinatory algebra is closed under composition of represented maps via
$t = (S \cdot (K \cdot s)) \cdot r$. -/
theorem IsPCA.hasComp (h : P.IsPCA) : P.HasComp := by
  obtain ⟨⟨k, hk⟩, ⟨S, hSDom, hSEq⟩⟩ := h
  intro r s
  obtain ⟨ks, hks, _⟩ := Part.mem_bind_iff.mp (hk s s)
  have hks_const : ∀ x : R, s ∈ P.papp ks x := fun x ↦ by
    obtain ⟨ks', hks', h'⟩ := Part.mem_bind_iff.mp (hk s x)
    rwa [Part.mem_unique hks' hks] at h'
  have ht_dom : ((P.papp S ks).bind (fun sks ↦ P.papp sks r)).Dom := hSDom ks r
  let t : R := ((P.papp S ks).bind (fun sks ↦ P.papp sks r)).get ht_dom
  have ht_mem : t ∈ (P.papp S ks).bind (fun sks ↦ P.papp sks r) := Part.get_mem ht_dom
  refine ⟨t, PFun.ext fun x y ↦ ?_⟩
  have h_lhs : y ∈ P.papp t x ↔
      y ∈ ((P.papp S ks).bind (fun sks ↦ P.papp sks r)).bind (fun sab ↦ P.papp sab x) := by
    rw [Part.mem_bind_iff]
    exact ⟨fun hy ↦ ⟨t, ht_mem, hy⟩, fun ⟨t', ht', hy⟩ ↦ (Part.mem_unique ht' ht_mem) ▸ hy⟩
  have h_rhs : y ∈ (P.papp ks x).bind (fun ac ↦ (P.papp r x).bind (P.papp ac)) ↔
      y ∈ (P.rep s).comp (P.rep r) x := by
    simp only [PFun.comp_apply, rep_apply, Part.mem_bind_iff, mem_bind_pfun]
    exact ⟨fun ⟨ac, hac, u, hu, hy⟩ ↦ ⟨u, hu, (Part.mem_unique hac (hks_const x)) ▸ hy⟩,
      fun ⟨u, hu, hy⟩ ↦ ⟨s, hks_const x, u, hu, hy⟩⟩
  have h_eval_mem :
      y ∈ ((P.papp S ks).bind (fun sks ↦ P.papp sks r)).bind (fun sab ↦ P.papp sab x) ↔
        y ∈ (P.papp ks x).bind (fun ac ↦ (P.papp r x).bind (P.papp ac)) := by
    rw [hSEq ks r x]
  exact h_rhs.symm.trans (h_eval_mem.symm.trans h_lhs.symm)

end CombinatorsAndPCA

section BridgesAndWitnesses

/-- Every `Monoid M` induces a monoid partial applicative structure via `ofMul M`. -/
theorem ofMul_isMonoidPAS (M : Type u) [Monoid M] : (ofMul M).IsMonoidPAS := by
  refine ⟨fun _ _ ↦ Part.some_dom _, fun a b c ↦ ?_, ⟨1, fun a ↦ ?_⟩, ⟨1, fun a ↦ ?_⟩⟩
  · simp only [ofMul_papp, bind_some_pfun, Part.bind_some, Part.some_inj]
    exact (mul_assoc a b c).symm
  · simp only [ofMul_papp, mul_one, Part.mem_some_iff]
  · simp only [ofMul_papp, one_mul, Part.mem_some_iff]

/-- Every total `CombinatoryAlgebra A` induces a partial combinatory algebra via `ofMul A`. -/
theorem ofMul_isPCA (A : Type u) [CombinatoryAlgebra A] : (ofMul A).IsPCA := by
  constructor
  · refine ⟨CombinatoryAlgebra.kComb, fun a b ↦ ?_⟩
    simp only [ofMul_papp, Part.bind_some, CombinatoryAlgebra.kComb_mul_mul, Part.mem_some_iff]
  · refine ⟨CombinatoryAlgebra.sComb, fun a b ↦ ?_, fun a b c ↦ ?_⟩
    · simp only [ofMul_papp, Part.bind_some, Part.some_dom]
    · simp only [ofMul_papp, Part.bind_some, bind_some_pfun,
        CombinatoryAlgebra.sComb_mul_mul_mul]

section EngelerWitnesses

open scoped EngelerBasis

/-- Engeler's power-set graph model on `Set (EngelerBasis α)` yields a PCA via `ofMul`. -/
theorem ofMul_engeler_isPCA (α : Type*) : (ofMul (Set (EngelerBasis α))).IsPCA :=
  ofMul_isPCA (Set (EngelerBasis α))

/-- Over any nonempty atom type `α`, Engeler's graph-model PCA is not trivial. -/
theorem not_ofMul_engeler_isTrivial (α : Type*) [Nonempty α] :
    ¬ (ofMul (Set (EngelerBasis α))).IsTrivial := fun h ↦ by
  have _ : Subsingleton (Set (EngelerBasis α)) := h.1
  exact false_of_nontrivial_of_subsingleton (Set (EngelerBasis α))

/-- Non-vacuity witness: there exists a nontrivial PCA that is not trivial, realized by Engeler's
graph model over `ℕ`. -/
theorem exists_nontrivial_isPCA :
    ∃ (R : Type) (P : PartialApplicative R), Nontrivial R ∧ P.IsPCA ∧ ¬ P.IsTrivial := by
  classical
  exact ⟨Set (EngelerBasis ℕ), ofMul (Set (EngelerBasis ℕ)), inferInstance,
    ofMul_engeler_isPCA ℕ, not_ofMul_engeler_isTrivial ℕ⟩

end EngelerWitnesses

/-- Natural-number multiplication gives a monoid partial applicative structure `(ofMul ℕ)`. -/
theorem ofMul_nat_isMonoidPAS : (ofMul ℕ).IsMonoidPAS := ofMul_isMonoidPAS ℕ

/-- Natural-number multiplication `(ofMul ℕ)` does not admit constant combinators. -/
theorem not_ofMul_nat_hasConst : ¬ (ofMul ℕ).HasConst := by
  rintro h
  obtain ⟨c, hc⟩ := h 1
  have h0 := hc 0
  simp only [ofMul_papp, Nat.mul_zero, Part.mem_some_iff] at h0
  exact Nat.zero_ne_one h0.symm

/-- Natural-number multiplication `(ofMul ℕ)` is not a partial combinatory algebra. -/
theorem not_ofMul_nat_isPCA : ¬ (ofMul ℕ).IsPCA := fun h ↦ not_ofMul_nat_hasConst h.1.hasConst

/-- The second-projection PAS on `Bool` is total. -/
theorem pi2_bool_isTotal : (pi2 Bool).IsTotal := fun _ b ↦ Part.some_dom b

/-- The second-projection PAS on `Bool` is not extensional. -/
theorem not_pi2_bool_hasExt : ¬ (pi2 Bool).HasExt := fun h ↦
  Bool.false_ne_true (h false true rfl)

/-- The second-projection PAS on `Bool` is associative. -/
theorem pi2_bool_isAssoc : (pi2 Bool).IsAssoc := fun _ _ _ ↦ by
  simp only [pi2_papp, bind_some_pfun, Part.bind_some]

/-- The second-projection PAS on `Bool` has a left identity. -/
theorem pi2_bool_hasId : (pi2 Bool).HasId := ⟨false, fun a ↦ Part.mem_some a⟩

/-- The second-projection PAS on `Bool` is closed under composition of represented maps. -/
theorem pi2_bool_hasComp : (pi2 Bool).HasComp :=
  pi2_bool_isTotal.hasComp_of_isAssoc pi2_bool_isAssoc

/-- The second-projection PAS on `Bool` does not have a right identity. -/
theorem not_pi2_bool_hasRightId : ¬ (pi2 Bool).HasRightId := fun h ↦
  not_pi2_bool_hasExt h.hasExt

/-- The second-projection PAS on `PUnit` is trivial. -/
theorem pi2_punit_isTrivial : (pi2 PUnit).IsTrivial := ⟨inferInstance, fun a ↦ Part.mem_some a⟩

/-- The nowhere-defined PAS on `PUnit` is not trivial even though `Subsingleton PUnit` holds. -/
theorem none_punit_not_isTrivial :
    ¬ ({ papp := fun (_ _ : PUnit) ↦ Part.none } : PartialApplicative PUnit).IsTrivial :=
  fun ⟨_, h⟩ ↦ Part.notMem_none PUnit.unit (h PUnit.unit)

/-- Partial head-dispatch PAS on `ℕ`: `(0, b) ↦ some b`, undefined for `a ≠ 0`. -/
def partialHeadNat : PartialApplicative ℕ :=
  ofOption fun a b ↦ if a = 0 then some b else none

/-- `partialHeadNat` has a left identity (`0`) and is closed under composition, while failing
both totality and extensionality. -/
theorem partialHeadNat_separates_total_and_ext :
    partialHeadNat.HasId ∧ partialHeadNat.HasComp ∧
      ¬ partialHeadNat.IsTotal ∧ ¬ partialHeadNat.HasExt := by
  refine ⟨⟨0, fun a ↦ ?_⟩, fun r s ↦ ?_, fun hTot ↦ ?_, fun hExt ↦ ?_⟩
  · simp [partialHeadNat]
  · by_cases hr : r = 0
    · refine ⟨s, PFun.ext fun x y ↦ ?_⟩
      simp only [PFun.comp_apply, mem_bind_pfun, rep_apply, partialHeadNat, ofOption_papp,
        hr, ↓reduceIte, Part.mem_coe, Option.mem_def]
      exact ⟨fun ⟨_, rfl, hy⟩ ↦ hy, fun hy ↦ ⟨x, rfl, hy⟩⟩
    · refine ⟨1, PFun.ext fun x y ↦ ?_⟩
      simp [partialHeadNat, mem_bind_pfun, hr]
  · have hdom := hTot 1 0
    simp [partialHeadNat] at hdom
  · have hrep : partialHeadNat.rep 1 = partialHeadNat.rep 2 := by ext x y; simp [partialHeadNat]
    have h12 := hExt 1 2 hrep
    omega

end BridgesAndWitnesses

end PartialApplicative

end PaperLib.Computability

end
