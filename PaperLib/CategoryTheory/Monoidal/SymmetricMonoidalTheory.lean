module

public import PaperLib.CategoryTheory.Monoidal.PropCategory

/-!
# Symmetric Monoidal Theories and Free / Quotient PROPs

This module formalizes presentations of PROPs by generators and equations (symmetric monoidal
theories), their inductive deductive congruence closure, and the resulting universal quotient PROP
together with its universal mapping property into arbitrary PROPs.

## Main definitions

* `CategoryTheory.SmtSignature`: a signature of generating operations indexed by input and output
  arities `(m, n) : ℕ × ℕ`.
* `CategoryTheory.SmtTerm` and `CategoryTheory.SmtTerm.eval`: the inductive term algebra of a
  symmetric monoidal signature and its canonical interpretation in any `CategoryTheory.PropObj`.
* `CategoryTheory.SymmetricMonoidalTheory` and `CategoryTheory.SmtRel`: a presentation `(Σ, E)`
  and its inductive symmetric monoidal congruence closure (`SMTeq`).
* `CategoryTheory.SymmetricMonoidalTheory.toProp`: the quotient PROP constructed from a symmetric
  monoidal theory via `Quot`.
* `CategoryTheory.SymmetricMonoidalTheory.liftProp` and
  `CategoryTheory.SymmetricMonoidalTheory.liftPropHom`: the universal interpretation map and PROP
  morphism out of `T.toProp`.
-/

universe v w

namespace CategoryTheory

@[expose] public section

/-! ### Signatures of symmetric monoidal theories -/

/-- A signature for a symmetric monoidal theory, specifying generating operations of each
input arity `m` and output arity `n`. -/
structure SmtSignature : Type (v + 1) where
  /-- Generating operations with `m` inputs and `n` outputs. -/
  Gen : ℕ → ℕ → Type v

namespace SmtSignature

/-- The empty signature with no generating operations. -/
def empty : SmtSignature.{0} where
  Gen _ _ := PEmpty

instance : Inhabited SmtSignature.{0} :=
  ⟨SmtSignature.empty⟩

@[simp]
theorem empty_gen (m n : ℕ) : SmtSignature.empty.Gen m n = PEmpty :=
  rfl

end SmtSignature

/-! ### Symmetric monoidal terms and canonical evaluation -/

/-- Inductive syntax of symmetric monoidal terms over a signature `sig`. -/
inductive SmtTerm (sig : SmtSignature.{v}) : ℕ → ℕ → Type v where
  /-- A generating operation from the signature `sig`. -/
  | gen {m n : ℕ} (g : sig.Gen m n) : SmtTerm sig m n
  /-- Identity wire bundle on `n` strands. -/
  | id (n : ℕ) : SmtTerm sig n n
  /-- Block symmetry crossing `m` strands past `n` strands. -/
  | sym (m n : ℕ) : SmtTerm sig (m + n) (n + m)
  /-- Diagrammatic (left-to-right) composition of terms. -/
  | comp {m n k : ℕ} : SmtTerm sig m n → SmtTerm sig n k → SmtTerm sig m k
  /-- Parallel monoidal product of terms. -/
  | tensor {m n p q : ℕ} : SmtTerm sig m n → SmtTerm sig p q → SmtTerm sig (m + p) (n + q)
  /-- Explicit arity transport along equalities of natural-number input and output arities. -/
  | cast {m m' n n' : ℕ} (hm : m = m') (hn : n = n') : SmtTerm sig m n → SmtTerm sig m' n'

namespace SmtTerm

variable {sig : SmtSignature.{v}}

/-- Single-wire identity term `1 → 1`. -/
abbrev id1 : SmtTerm sig 1 1 := SmtTerm.id 1

/-- Empty-wire identity term `0 → 0`. -/
abbrev id0 : SmtTerm sig 0 0 := SmtTerm.id 0

/-- Elementary two-wire symmetry term `2 → 2`. -/
abbrev twist : SmtTerm sig 2 2 := SmtTerm.sym 1 1

/-- Canonical evaluation of symmetric monoidal terms into a PROP `S` given an assignment `I`
of morphisms in `S` to the generators of `sig`. -/
def eval {S : PropObj.{w}} (I : ∀ {m n : ℕ}, sig.Gen m n → S.Hom m n) :
    ∀ {m n : ℕ}, SmtTerm sig m n → S.Hom m n
  | _, _, .gen g => I g
  | _, _, .id n => S.id n
  | _, _, .sym m n => S.sym m n
  | _, _, .comp s t => S.comp (eval I s) (eval I t)
  | _, _, .tensor s t => S.tensor (eval I s) (eval I t)
  | _, _, .cast hm hn s => PropObj.castMor hm hn (eval I s)

@[simp]
theorem eval_gen {S : PropObj.{w}} (I : ∀ {m n : ℕ}, sig.Gen m n → S.Hom m n)
    {m n : ℕ} (g : sig.Gen m n) :
    eval I (.gen g) = I g :=
  rfl

@[simp]
theorem eval_id {S : PropObj.{w}} (I : ∀ {m n : ℕ}, sig.Gen m n → S.Hom m n) (n : ℕ) :
    eval I (.id n) = S.id n :=
  rfl

@[simp]
theorem eval_sym {S : PropObj.{w}} (I : ∀ {m n : ℕ}, sig.Gen m n → S.Hom m n) (m n : ℕ) :
    eval I (.sym m n) = S.sym m n :=
  rfl

@[simp]
theorem eval_comp {S : PropObj.{w}} (I : ∀ {m n : ℕ}, sig.Gen m n → S.Hom m n)
    {m n k : ℕ} (s : SmtTerm sig m n) (t : SmtTerm sig n k) :
    eval I (.comp s t) = S.comp (eval I s) (eval I t) :=
  rfl

@[simp]
theorem eval_tensor {S : PropObj.{w}} (I : ∀ {m n : ℕ}, sig.Gen m n → S.Hom m n)
    {m n p q : ℕ} (s : SmtTerm sig m n) (t : SmtTerm sig p q) :
    eval I (.tensor s t) = S.tensor (eval I s) (eval I t) :=
  rfl

@[simp]
theorem eval_cast {S : PropObj.{w}} (I : ∀ {m n : ℕ}, sig.Gen m n → S.Hom m n)
    {m m' n n' : ℕ} (hm : m = m') (hn : n = n') (s : SmtTerm sig m n) :
    eval I (.cast hm hn s) = PropObj.castMor hm hn (eval I s) :=
  rfl

theorem eval_id1 {S : PropObj.{w}} (I : ∀ {m n : ℕ}, sig.Gen m n → S.Hom m n) :
    eval I (id1 (sig := sig)) = S.id 1 :=
  rfl

theorem eval_id0 {S : PropObj.{w}} (I : ∀ {m n : ℕ}, sig.Gen m n → S.Hom m n) :
    eval I (id0 (sig := sig)) = S.id 0 :=
  rfl

theorem eval_twist {S : PropObj.{w}} (I : ∀ {m n : ℕ}, sig.Gen m n → S.Hom m n) :
    eval I (twist (sig := sig)) = S.sym 1 1 :=
  rfl

/-- Evaluation of symmetric monoidal terms commutes with PROP morphisms. -/
@[simp]
theorem map_eval {S T : PropObj.{w}} (F : PropHom S T)
    (I : ∀ {m n : ℕ}, sig.Gen m n → S.Hom m n) {m n : ℕ} (s : SmtTerm sig m n) :
    F.map (eval I s) = eval (fun g => F.map (I g)) s := by
  induction s with
  | gen g => rfl
  | id n => exact F.map_id n
  | sym m n => exact F.map_sym m n
  | comp s t ihs iht => simp only [eval_comp, F.map_comp, ihs, iht]
  | tensor s t ihs iht => simp only [eval_tensor, F.map_tensor, ihs, iht]
  | cast hm hn s ihs => simp only [eval_cast, PropHom.map_castMor, ihs]

end SmtTerm

/-! ### Symmetric monoidal theories and deductive congruence closure -/

/-- A family of defining equations between parallel symmetric monoidal terms over `sig`. -/
abbrev SmtRelEqn (sig : SmtSignature.{v}) : Type v :=
  ∀ {m n : ℕ}, SmtTerm sig m n → SmtTerm sig m n → Prop

/-- A symmetric monoidal theory: a signature `sig` equipped with a relation `eqns` of defining
equations between parallel terms. -/
structure SymmetricMonoidalTheory : Type (v + 1) where
  /-- Generating operations of the theory. -/
  sig : SmtSignature.{v}
  /-- Defining equations between parallel terms. -/
  eqns : ∀ {m n : ℕ}, SmtTerm sig m n → SmtTerm sig m n → Prop

namespace SymmetricMonoidalTheory

/-- The free symmetric monoidal theory on a signature `sig` with no defining equations. -/
def ofSignature (sig : SmtSignature.{v}) : SymmetricMonoidalTheory.{v} where
  sig := sig
  eqns _ _ := False

@[simp]
theorem ofSignature_sig (sig : SmtSignature.{v}) : (ofSignature sig).sig = sig :=
  rfl

@[simp]
theorem ofSignature_eqns (sig : SmtSignature.{v}) {m n : ℕ} (s t : SmtTerm sig m n) :
    (ofSignature sig).eqns s t = False :=
  rfl

/-- The empty symmetric monoidal theory with no generators and no equations. -/
def empty : SymmetricMonoidalTheory.{0} :=
  ofSignature SmtSignature.empty

@[simp]
theorem empty_sig : SymmetricMonoidalTheory.empty.sig = SmtSignature.empty :=
  rfl

@[simp]
theorem empty_eqns {m n : ℕ} (s t : SmtTerm SmtSignature.empty m n) :
    SymmetricMonoidalTheory.empty.eqns s t = False :=
  rfl

end SymmetricMonoidalTheory

/-- Inductive deductive congruence closure (`SMTeq`) generated by a relation `E` together with
the strict symmetric monoidal category axioms and arity-transport coherence laws. -/
inductive SmtRel (sig : SmtSignature.{v})
    (E : ∀ {m n : ℕ}, SmtTerm sig m n → SmtTerm sig m n → Prop) :
    ∀ {m n : ℕ}, SmtTerm sig m n → SmtTerm sig m n → Prop where
  /-- Inclusion of a defining equation from `E`. -/
  | of_eqn {m n : ℕ} {s t : SmtTerm sig m n} (h : E s t) : SmtRel sig @E s t
  /-- Reflexivity of equational deduction. -/
  | refl {m n : ℕ} (s : SmtTerm sig m n) : SmtRel sig @E s s
  /-- Symmetry of equational deduction. -/
  | symm {m n : ℕ} {s t : SmtTerm sig m n} (h : SmtRel sig @E s t) : SmtRel sig @E t s
  /-- Transitivity of equational deduction. -/
  | trans {m n : ℕ} {s t u : SmtTerm sig m n}
      (h₁ : SmtRel sig @E s t) (h₂ : SmtRel sig @E t u) : SmtRel sig @E s u
  /-- Congruence of diagrammatic composition. -/
  | comp_congr {m n k : ℕ} {s₁ s₂ : SmtTerm sig m n} {t₁ t₂ : SmtTerm sig n k}
      (hs : SmtRel sig @E s₁ s₂) (ht : SmtRel sig @E t₁ t₂) :
      SmtRel sig @E (.comp s₁ t₁) (.comp s₂ t₂)
  /-- Congruence of parallel monoidal product. -/
  | tensor_congr {m n p q : ℕ} {s₁ s₂ : SmtTerm sig m n} {t₁ t₂ : SmtTerm sig p q}
      (hs : SmtRel sig @E s₁ s₂) (ht : SmtRel sig @E t₁ t₂) :
      SmtRel sig @E (.tensor s₁ t₁) (.tensor s₂ t₂)
  /-- Congruence of arity transport. -/
  | cast_congr {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
      {s t : SmtTerm sig m n} (h : SmtRel sig @E s t) :
      SmtRel sig @E (.cast hm hn s) (.cast hm hn t)
  /-- Trivial arity transport along `rfl` is the identity. -/
  | cast_rfl {m n : ℕ} (s : SmtTerm sig m n) : SmtRel sig @E (.cast rfl rfl s) s
  /-- Composition of two consecutive arity transports. -/
  | cast_trans {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
      (hm₁ : m₁ = m₂) (hm₂ : m₂ = m₃) (hn₁ : n₁ = n₂) (hn₂ : n₂ = n₃)
      (s : SmtTerm sig m₁ n₁) :
      SmtRel sig @E (.cast hm₂ hn₂ (.cast hm₁ hn₁ s))
        (.cast (hm₁.trans hm₂) (hn₁.trans hn₂) s)
  /-- Left identity law for composition. -/
  | id_comp {m n : ℕ} (s : SmtTerm sig m n) : SmtRel sig @E (.comp (.id m) s) s
  /-- Right identity law for composition. -/
  | comp_id {m n : ℕ} (s : SmtTerm sig m n) : SmtRel sig @E (.comp s (.id n)) s
  /-- Associativity of composition. -/
  | comp_assoc {m n k l : ℕ}
      (s : SmtTerm sig m n) (t : SmtTerm sig n k) (u : SmtTerm sig k l) :
      SmtRel sig @E (.comp (.comp s t) u) (.comp s (.comp t u))
  /-- Parallel product of identities is the identity. -/
  | tensor_id (m n : ℕ) : SmtRel sig @E (.tensor (.id m) (.id n)) (.id (m + n))
  /-- Bifunctoriality (interchange law) of `tensor` and `comp`. -/
  | interchange {m₁ n₁ k₁ m₂ n₂ k₂ : ℕ}
      (s₁ : SmtTerm sig m₁ n₁) (t₁ : SmtTerm sig n₁ k₁)
      (s₂ : SmtTerm sig m₂ n₂) (t₂ : SmtTerm sig n₂ k₂) :
      SmtRel sig @E (.tensor (.comp s₁ t₁) (.comp s₂ t₂))
        (.comp (.tensor s₁ s₂) (.tensor t₁ t₂))
  /-- Strict left unit law for `tensor` with `id 0`. -/
  | tensor_zero_left {m n : ℕ} (s : SmtTerm sig m n) :
      SmtRel sig @E (.cast (Nat.zero_add m) (Nat.zero_add n) (.tensor (.id 0) s)) s
  /-- Strict right unit law for `tensor` with `id 0`. -/
  | tensor_zero_right {m n : ℕ} (s : SmtTerm sig m n) :
      SmtRel sig @E (.tensor s (.id 0)) s
  /-- Strict associativity of `tensor`. -/
  | tensor_assoc {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
      (s₁ : SmtTerm sig m₁ n₁) (s₂ : SmtTerm sig m₂ n₂) (s₃ : SmtTerm sig m₃ n₃) :
      SmtRel sig @E (.cast (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc n₁ n₂ n₃)
        (.tensor (.tensor s₁ s₂) s₃)) (.tensor s₁ (.tensor s₂ s₃))
  /-- Involution law for block symmetries. -/
  | sym_inv (m n : ℕ) : SmtRel sig @E (.comp (.sym m n) (.sym n m)) (.id (m + n))
  /-- Naturality of block symmetries with respect to `tensor`. -/
  | sym_nat {m n p q : ℕ} (s : SmtTerm sig m n) (t : SmtTerm sig p q) :
      SmtRel sig @E (.comp (.tensor s t) (.sym n q)) (.comp (.sym m p) (.tensor t s))
  /-- Left unit law for block symmetry with `0`. -/
  | sym_zero_left (n : ℕ) :
      SmtRel sig @E (.cast (Nat.zero_add n) rfl (.sym 0 n)) (.id n)
  /-- Hexagon axiom for block symmetry on the right factor. -/
  | sym_add_right (m n k : ℕ) :
      SmtRel sig @E
        (.comp (.cast (Nat.add_assoc m n k) (Nat.add_assoc n m k)
            (.tensor (.sym m n) (.id k)))
          (.tensor (.id n) (.sym m k)))
        (.cast rfl (Nat.add_assoc n k m) (.sym m (n + k)))

namespace SmtRel

/-- Soundness of equational deduction: any interpretation `I` of generators into a PROP `S`
that validates all defining equations in `E` assigns equal morphisms to `SmtRel`-equivalent
terms. -/
theorem eval_eq {sig : SmtSignature.{v}}
    {E : ∀ {m n : ℕ}, SmtTerm sig m n → SmtTerm sig m n → Prop} {S : PropObj.{w}}
    (I : ∀ {m n : ℕ}, sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm sig m n}, E s t → SmtTerm.eval I s = SmtTerm.eval I t)
    {m n : ℕ} {s t : SmtTerm sig m n} (h : SmtRel sig E s t) :
    SmtTerm.eval I s = SmtTerm.eval I t := by
  induction h with
  | of_eqn h => exact hE h
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_congr _ _ ih₁ ih₂ => simp only [SmtTerm.eval_comp, ih₁, ih₂]
  | tensor_congr _ _ ih₁ ih₂ => simp only [SmtTerm.eval_tensor, ih₁, ih₂]
  | cast_congr hm hn _ ih => simp only [SmtTerm.eval_cast, ih]
  | cast_rfl _ => exact PropObj.castMor_rfl _
  | cast_trans hm₁ hm₂ hn₁ hn₂ _ => exact PropObj.castMor_castMor hm₁ hm₂ hn₁ hn₂ _
  | id_comp _ => exact S.id_comp _
  | comp_id _ => exact S.comp_id _
  | comp_assoc _ _ _ => exact S.comp_assoc _ _ _
  | tensor_id m n => exact S.tensor_id m n
  | interchange _ _ _ _ => exact S.interchange _ _ _ _
  | tensor_zero_left _ => exact S.tensor_zero_left _
  | tensor_zero_right _ => exact S.tensor_zero_right _
  | tensor_assoc _ _ _ => exact S.tensor_assoc _ _ _
  | sym_inv m n => exact S.sym_inv m n
  | sym_nat _ _ => exact S.sym_nat _ _
  | sym_zero_left n => exact S.sym_zero_left n
  | sym_add_right m n k => exact S.sym_add_right m n k

/-- The setoid on `SmtTerm sig m n` induced by `SmtRel sig E`. -/
def setoid (sig : SmtSignature.{v})
    (E : ∀ {m n : ℕ}, SmtTerm sig m n → SmtTerm sig m n → Prop)
    (m n : ℕ) : Setoid (SmtTerm sig m n) where
  r := SmtRel sig E
  iseqv :=
    { refl := SmtRel.refl
      symm := SmtRel.symm
      trans := SmtRel.trans }

end SmtRel

/-! ### The quotient PROP presented by a symmetric monoidal theory -/

namespace SymmetricMonoidalTheory

/-- The quotient PROP generated by a symmetric monoidal theory `T`, whose `(m, n)`-morphisms
are `SmtTerm T.sig m n` modulo `SmtRel T.sig T.eqns`. -/
def toProp (T : SymmetricMonoidalTheory.{v}) : PropObj.{v} where
  Hom m n := Quot (SmtRel T.sig T.eqns (m := m) (n := n))
  id n := Quot.mk (SmtRel T.sig T.eqns) (.id n)
  comp := Quot.lift₂
    (fun s t => Quot.mk (SmtRel T.sig T.eqns) (SmtTerm.comp s t))
    (fun _ _ _ h => Quot.sound (SmtRel.comp_congr (SmtRel.refl _) h))
    (fun _ _ _ h => Quot.sound (SmtRel.comp_congr h (SmtRel.refl _)))
  id_comp := Quot.ind fun s => Quot.sound (SmtRel.id_comp s)
  comp_id := Quot.ind fun s => Quot.sound (SmtRel.comp_id s)
  comp_assoc := Quot.ind fun s => Quot.ind fun t => Quot.ind fun u =>
    Quot.sound (SmtRel.comp_assoc s t u)
  tensor := Quot.lift₂
    (fun s t => Quot.mk (SmtRel T.sig T.eqns) (SmtTerm.tensor s t))
    (fun _ _ _ h => Quot.sound (SmtRel.tensor_congr (SmtRel.refl _) h))
    (fun _ _ _ h => Quot.sound (SmtRel.tensor_congr h (SmtRel.refl _)))
  tensor_id m n := Quot.sound (SmtRel.tensor_id m n)
  interchange := Quot.ind fun s₁ => Quot.ind fun t₁ => Quot.ind fun s₂ => Quot.ind fun t₂ =>
    Quot.sound (SmtRel.interchange s₁ t₁ s₂ t₂)
  tensor_zero_left := Quot.ind fun s =>
    let hcast : ∀ {a b c d : ℕ} (hm : a = b) (hn : c = d) (u : SmtTerm T.sig a c),
        PropObj.castMor (Hom := fun x y => Quot (SmtRel T.sig T.eqns (m := x) (n := y))) hm hn
          (Quot.mk (SmtRel T.sig T.eqns) u) =
        Quot.mk (SmtRel T.sig T.eqns) (.cast hm hn u) := by
      intro a b c d hm hn u
      subst hm; subst hn
      exact (Quot.sound (SmtRel.cast_rfl u)).symm
    (hcast (Nat.zero_add _) (Nat.zero_add _) _).trans (Quot.sound (SmtRel.tensor_zero_left s))
  tensor_zero_right := Quot.ind fun s => Quot.sound (SmtRel.tensor_zero_right s)
  tensor_assoc := Quot.ind fun s₁ => Quot.ind fun s₂ => Quot.ind fun s₃ =>
    let hcast : ∀ {a b c d : ℕ} (hm : a = b) (hn : c = d) (u : SmtTerm T.sig a c),
        PropObj.castMor (Hom := fun x y => Quot (SmtRel T.sig T.eqns (m := x) (n := y))) hm hn
          (Quot.mk (SmtRel T.sig T.eqns) u) =
        Quot.mk (SmtRel T.sig T.eqns) (.cast hm hn u) := by
      intro a b c d hm hn u
      subst hm; subst hn
      exact (Quot.sound (SmtRel.cast_rfl u)).symm
    (hcast (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _) _).trans
      (Quot.sound (SmtRel.tensor_assoc s₁ s₂ s₃))
  sym m n := Quot.mk (SmtRel T.sig T.eqns) (.sym m n)
  sym_inv m n := Quot.sound (SmtRel.sym_inv m n)
  sym_nat := Quot.ind fun s => Quot.ind fun t => Quot.sound (SmtRel.sym_nat s t)
  sym_zero_left n :=
    let hcast : ∀ {a b c d : ℕ} (hm : a = b) (hn : c = d) (u : SmtTerm T.sig a c),
        PropObj.castMor (Hom := fun x y => Quot (SmtRel T.sig T.eqns (m := x) (n := y))) hm hn
          (Quot.mk (SmtRel T.sig T.eqns) u) =
        Quot.mk (SmtRel T.sig T.eqns) (.cast hm hn u) := by
      intro a b c d hm hn u
      subst hm; subst hn
      exact (Quot.sound (SmtRel.cast_rfl u)).symm
    (hcast (Nat.zero_add n) rfl _).trans (Quot.sound (SmtRel.sym_zero_left n))
  sym_add_right m n k :=
    let hcast : ∀ {a b c d : ℕ} (hm : a = b) (hn : c = d) (u : SmtTerm T.sig a c),
        PropObj.castMor (Hom := fun x y => Quot (SmtRel T.sig T.eqns (m := x) (n := y))) hm hn
          (Quot.mk (SmtRel T.sig T.eqns) u) =
        Quot.mk (SmtRel T.sig T.eqns) (.cast hm hn u) := by
      intro a b c d hm hn u
      subst hm; subst hn
      exact (Quot.sound (SmtRel.cast_rfl u)).symm
    let hL := congrArg
      (fun x => Quot.lift₂ (fun s t => Quot.mk (SmtRel T.sig T.eqns) (SmtTerm.comp s t))
        (fun _ _ _ h => Quot.sound (SmtRel.comp_congr (SmtRel.refl _) h))
        (fun _ _ _ h => Quot.sound (SmtRel.comp_congr h (SmtRel.refl _)))
        x (Quot.mk (SmtRel T.sig T.eqns) (SmtTerm.tensor (.id n) (.sym m k))))
      (hcast (Nat.add_assoc m n k) (Nat.add_assoc n m k) (.tensor (.sym m n) (.id k)))
    hL.trans ((Quot.sound (SmtRel.sym_add_right m n k)).trans
      (hcast rfl (Nat.add_assoc n k m) (.sym m (n + k))).symm)

theorem toProp_hom_def (T : SymmetricMonoidalTheory.{v}) (m n : ℕ) :
    T.toProp.Hom m n = Quot (SmtRel T.sig T.eqns (m := m) (n := n)) :=
  rfl

/-- The equivalence class in `T.toProp.Hom m n` represented by a term `s : SmtTerm T.sig m n`. -/
def ofTerm (T : SymmetricMonoidalTheory.{v}) {m n : ℕ} (s : SmtTerm T.sig m n) :
    T.toProp.Hom m n :=
  Quot.mk _ s

theorem ofTerm_def (T : SymmetricMonoidalTheory.{v}) {m n : ℕ} (s : SmtTerm T.sig m n) :
    T.ofTerm s = Quot.mk (SmtRel T.sig T.eqns) s :=
  rfl

/-- The canonical morphism in `T.toProp.Hom m n` corresponding to a generator
`g : T.sig.Gen m n`. -/
def ofGen (T : SymmetricMonoidalTheory.{v}) {m n : ℕ} (g : T.sig.Gen m n) :
    T.toProp.Hom m n :=
  T.ofTerm (.gen g)

theorem ofGen_def (T : SymmetricMonoidalTheory.{v}) {m n : ℕ} (g : T.sig.Gen m n) :
    T.ofGen g = T.ofTerm (.gen g) :=
  rfl

/-- Induction principle for morphisms in `T.toProp`. -/
theorem hom_ind (T : SymmetricMonoidalTheory.{v}) {m n : ℕ} {P : T.toProp.Hom m n → Prop}
    (h : ∀ s : SmtTerm T.sig m n, P (T.ofTerm s)) (f : T.toProp.Hom m n) : P f :=
  Quot.ind h f

/-- Every morphism in `T.toProp.Hom m n` is represented by at least one syntax term. -/
theorem exists_ofTerm (T : SymmetricMonoidalTheory.{v}) {m n : ℕ}
    (f : T.toProp.Hom m n) : ∃ s : SmtTerm T.sig m n, T.ofTerm s = f :=
  Quot.exists_rep f

theorem ofTerm_sound (T : SymmetricMonoidalTheory.{v}) {m n : ℕ} {s t : SmtTerm T.sig m n}
    (h : SmtRel T.sig T.eqns s t) : T.ofTerm s = T.ofTerm t :=
  Quot.sound h

theorem ofTerm_eq_of_eqn (T : SymmetricMonoidalTheory.{v}) {m n : ℕ} {s t : SmtTerm T.sig m n}
    (h : T.eqns s t) : T.ofTerm s = T.ofTerm t :=
  Quot.sound (SmtRel.of_eqn h)

/-- Two terms represent the same morphism in `T.toProp` if and only if they are related by
`SmtRel T.sig T.eqns`. -/
theorem ofTerm_eq_iff (T : SymmetricMonoidalTheory.{v}) {m n : ℕ}
    (s t : SmtTerm T.sig m n) :
    T.ofTerm s = T.ofTerm t ↔ SmtRel T.sig T.eqns s t :=
  ⟨fun h => Quotient.exact (s := SmtRel.setoid T.sig T.eqns m n) h, T.ofTerm_sound⟩

@[simp]
theorem ofTerm_cast_rfl (T : SymmetricMonoidalTheory.{v}) {m n : ℕ}
    (s : SmtTerm T.sig m n) :
    T.ofTerm (.cast rfl rfl s) = T.ofTerm s :=
  Quot.sound (SmtRel.cast_rfl s)

@[simp]
theorem toProp_id (T : SymmetricMonoidalTheory.{v}) (n : ℕ) :
    T.toProp.id n = T.ofTerm (.id n) :=
  rfl

@[simp]
theorem toProp_comp (T : SymmetricMonoidalTheory.{v}) {m n k : ℕ}
    (s : SmtTerm T.sig m n) (t : SmtTerm T.sig n k) :
    T.toProp.comp (T.ofTerm s) (T.ofTerm t) = T.ofTerm (.comp s t) :=
  rfl

@[simp]
theorem toProp_tensor (T : SymmetricMonoidalTheory.{v}) {m n p q : ℕ}
    (s : SmtTerm T.sig m n) (t : SmtTerm T.sig p q) :
    T.toProp.tensor (T.ofTerm s) (T.ofTerm t) = T.ofTerm (.tensor s t) :=
  rfl

@[simp]
theorem toProp_sym (T : SymmetricMonoidalTheory.{v}) (m n : ℕ) :
    T.toProp.sym m n = T.ofTerm (.sym m n) :=
  rfl

@[simp]
theorem castMor_ofTerm (T : SymmetricMonoidalTheory.{v}) {m m' n n' : ℕ}
    (hm : m = m') (hn : n = n') (s : SmtTerm T.sig m n) :
    PropObj.castMor (Hom := T.toProp.Hom) hm hn (T.ofTerm s) = T.ofTerm (.cast hm hn s) := by
  subst hm; subst hn
  exact (Quot.sound (SmtRel.cast_rfl s)).symm

@[simp]
theorem toProp_castHom_ofTerm (T : SymmetricMonoidalTheory.{v}) {m m' n n' : ℕ}
    (hm : m = m') (hn : n = n') (s : SmtTerm T.sig m n) :
    T.toProp.castHom hm hn (T.ofTerm s) = T.ofTerm (.cast hm hn s) :=
  castMor_ofTerm T hm hn s

theorem ofTerm_comp_congr (T : SymmetricMonoidalTheory.{v}) {m n k : ℕ}
    {s₁ s₂ : SmtTerm T.sig m n} {t₁ t₂ : SmtTerm T.sig n k}
    (hs : T.ofTerm s₁ = T.ofTerm s₂) (ht : T.ofTerm t₁ = T.ofTerm t₂) :
    T.ofTerm (.comp s₁ t₁) = T.ofTerm (.comp s₂ t₂) := by
  simp only [← toProp_comp, hs, ht]

theorem ofTerm_tensor_congr (T : SymmetricMonoidalTheory.{v}) {m n p q : ℕ}
    {s₁ s₂ : SmtTerm T.sig m n} {t₁ t₂ : SmtTerm T.sig p q}
    (hs : T.ofTerm s₁ = T.ofTerm s₂) (ht : T.ofTerm t₁ = T.ofTerm t₂) :
    T.ofTerm (.tensor s₁ t₁) = T.ofTerm (.tensor s₂ t₂) := by
  simp only [← toProp_tensor, hs, ht]

theorem ofTerm_cast_congr (T : SymmetricMonoidalTheory.{v}) {m m' n n' : ℕ}
    (hm : m = m') (hn : n = n') {s₁ s₂ : SmtTerm T.sig m n}
    (hs : T.ofTerm s₁ = T.ofTerm s₂) :
    T.ofTerm (.cast hm hn s₁) = T.ofTerm (.cast hm hn s₂) := by
  simp only [← castMor_ofTerm, hs]

/-- Evaluating a term into `T.toProp` via `T.ofGen` recovers its quotient class `T.ofTerm s`. -/
@[simp]
theorem eval_ofGen (T : SymmetricMonoidalTheory.{v}) {m n : ℕ} (s : SmtTerm T.sig m n) :
    SmtTerm.eval (S := T.toProp) (fun g => T.ofGen g) s = T.ofTerm s := by
  induction s with
  | gen _ => rfl
  | id _ => rfl
  | sym _ _ => rfl
  | comp _ _ ihs iht => simp only [SmtTerm.eval_comp, ihs, iht, toProp_comp]
  | tensor _ _ ihs iht => simp only [SmtTerm.eval_tensor, ihs, iht, toProp_tensor]
  | cast hm hn _ ihs => simp only [SmtTerm.eval_cast, ihs, castMor_ofTerm]

/-! ### Universal mapping property of `T.toProp` -/

/-- Universal interpretation map from `T.toProp` into an arbitrary PROP `S`, induced by any
assignment `I` of generators that validates the equations `T.eqns`. -/
def liftProp {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{w}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t)
    {m n : ℕ} : T.toProp.Hom m n → S.Hom m n :=
  Quot.lift (SmtTerm.eval I) (fun _ _ h => SmtRel.eval_eq I hE h)

theorem liftProp_def {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{w}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t)
    {m n : ℕ} (f : T.toProp.Hom m n) :
    liftProp I hE f =
      Quot.lift (SmtTerm.eval I) (fun _ _ h => SmtRel.eval_eq I hE h) f :=
  rfl

@[simp]
theorem liftProp_ofTerm {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{w}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t)
    {m n : ℕ} (s : SmtTerm T.sig m n) :
    liftProp I hE (T.ofTerm s) = SmtTerm.eval I s :=
  rfl

@[simp]
theorem liftProp_ofGen {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{w}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t)
    {m n : ℕ} (g : T.sig.Gen m n) :
    liftProp I hE (T.ofGen g) = I g :=
  rfl

theorem liftProp_id {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{w}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t)
    (n : ℕ) :
    liftProp I hE (T.toProp.id n) = S.id n :=
  rfl

theorem liftProp_comp {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{w}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t)
    {m n k : ℕ} (f : T.toProp.Hom m n) (g : T.toProp.Hom n k) :
    liftProp I hE (T.toProp.comp f g) = S.comp (liftProp I hE f) (liftProp I hE g) := by
  induction f using Quot.ind with
  | _ s =>
    induction g using Quot.ind with
    | _ t => rfl

theorem liftProp_tensor {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{w}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t)
    {m n p q : ℕ} (f : T.toProp.Hom m n) (g : T.toProp.Hom p q) :
    liftProp I hE (T.toProp.tensor f g) = S.tensor (liftProp I hE f) (liftProp I hE g) := by
  induction f using Quot.ind with
  | _ s =>
    induction g using Quot.ind with
    | _ t => rfl

theorem liftProp_sym {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{w}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t)
    (m n : ℕ) :
    liftProp I hE (T.toProp.sym m n) = S.sym m n :=
  rfl

theorem liftProp_castMor {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{w}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t)
    {m m' n n' : ℕ} (hm : m = m') (hn : n = n') (f : T.toProp.Hom m n) :
    liftProp I hE (PropObj.castMor (Hom := T.toProp.Hom) hm hn f) =
      PropObj.castMor (Hom := S.Hom) hm hn (liftProp I hE f) := by
  subst hm; subst hn; rfl

theorem liftProp_adjSym {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{w}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t)
    {n : ℕ} (i : Fin (n - 1)) :
    liftProp I hE (T.toProp.adjSym i) = S.adjSym i := by
  simp only [PropObj.adjSym_def, liftProp_castMor, liftProp_tensor, liftProp_id, liftProp_sym]

/-- Uniqueness of the universal interpretation `liftProp` across arbitrary universes. -/
theorem liftProp_unique {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{w}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t)
    (F : ∀ {m n : ℕ}, T.toProp.Hom m n → S.Hom m n)
    (hid : ∀ n : ℕ, F (T.toProp.id n) = S.id n)
    (hcomp : ∀ {m n k : ℕ} (f : T.toProp.Hom m n) (g : T.toProp.Hom n k),
      F (T.toProp.comp f g) = S.comp (F f) (F g))
    (htensor : ∀ {m n p q : ℕ} (f : T.toProp.Hom m n) (g : T.toProp.Hom p q),
      F (T.toProp.tensor f g) = S.tensor (F f) (F g))
    (hsym : ∀ m n : ℕ, F (T.toProp.sym m n) = S.sym m n)
    (hgen : ∀ {m n : ℕ} (g : T.sig.Gen m n), F (T.ofGen g) = I g)
    {m n : ℕ} (f : T.toProp.Hom m n) :
    F f = liftProp I hE f := by
  induction f using Quot.ind with
  | _ s =>
    change F (T.ofTerm s) = SmtTerm.eval I s
    induction s with
    | gen g => exact hgen g
    | id n => exact hid n
    | sym m n => exact hsym m n
    | comp s t ihs iht =>
      rw [← toProp_comp, hcomp, ihs, iht, SmtTerm.eval_comp]
    | tensor s t ihs iht =>
      rw [← toProp_tensor, htensor, ihs, iht, SmtTerm.eval_tensor]
    | cast hm hn s ihs =>
      subst hm; subst hn
      rw [ofTerm_cast_rfl, ihs, SmtTerm.eval_cast, PropObj.castMor_rfl]

/-- Universal PROP morphism `T.toProp ⟶ S` induced by a model of `T` in a PROP `S` of the
same universe. -/
def liftPropHom {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{v}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t) :
    PropHom T.toProp S where
  map := liftProp I hE
  map_id := liftProp_id I hE
  map_comp := liftProp_comp I hE
  map_tensor := liftProp_tensor I hE
  map_sym := liftProp_sym I hE

theorem liftPropHom_def {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{v}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t) :
    liftPropHom I hE =
      ⟨liftProp I hE, liftProp_id I hE, liftProp_comp I hE, liftProp_tensor I hE,
        liftProp_sym I hE⟩ :=
  rfl

@[simp]
theorem liftPropHom_map {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{v}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t)
    {m n : ℕ} (f : T.toProp.Hom m n) :
    (liftPropHom I hE).map f = liftProp I hE f :=
  rfl

theorem liftPropHom_ofTerm {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{v}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t)
    {m n : ℕ} (s : SmtTerm T.sig m n) :
    (liftPropHom I hE).map (T.ofTerm s) = SmtTerm.eval I s :=
  rfl

theorem liftPropHom_ofGen {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{v}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t)
    {m n : ℕ} (g : T.sig.Gen m n) :
    (liftPropHom I hE).map (T.ofGen g) = I g :=
  rfl

/-- Uniqueness of the universal PROP morphism out of `T.toProp`: any PROP morphism agreeing
with `I` on generators equals `liftPropHom I hE`. -/
theorem liftPropHom_unique {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{v}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t)
    (F : PropHom T.toProp S)
    (hF : ∀ {m n : ℕ} (g : T.sig.Gen m n), F.map (T.ofGen g) = I g) :
    F = liftPropHom I hE :=
  PropHom.ext (funext fun _ => funext fun _ => funext fun f =>
    liftProp_unique I hE F.map F.map_id F.map_comp F.map_tensor F.map_sym hF f)

/-- Restrict a PROP morphism `F : PropHom T.toProp S` to an assignment of generators of `T`. -/
def modelOfPropHom {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{v}}
    (F : PropHom T.toProp S) {m n : ℕ} (g : T.sig.Gen m n) : S.Hom m n :=
  F.map (T.ofGen g)

@[simp]
theorem modelOfPropHom_apply {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{v}}
    (F : PropHom T.toProp S) {m n : ℕ} (g : T.sig.Gen m n) :
    modelOfPropHom F g = F.map (T.ofGen g) :=
  rfl

theorem modelOfPropHom_eval {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{v}}
    (F : PropHom T.toProp S) {m n : ℕ} (s : SmtTerm T.sig m n) :
    SmtTerm.eval (modelOfPropHom F) s = F.map (T.ofTerm s) := by
  induction s with
  | gen _ => rfl
  | id n => exact (F.map_id n).symm
  | sym m n => exact (F.map_sym m n).symm
  | comp s t ihs iht =>
    rw [SmtTerm.eval_comp, ihs, iht, ← F.map_comp, toProp_comp]
  | tensor s t ihs iht =>
    rw [SmtTerm.eval_tensor, ihs, iht, ← F.map_tensor, toProp_tensor]
  | cast hm hn s ihs =>
    rw [SmtTerm.eval_cast, ihs, ← PropHom.map_castMor, castMor_ofTerm]

theorem modelOfPropHom_sound {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{v}}
    (F : PropHom T.toProp S) {m n : ℕ} {s t : SmtTerm T.sig m n} (h : T.eqns s t) :
    SmtTerm.eval (modelOfPropHom F) s = SmtTerm.eval (modelOfPropHom F) t := by
  rw [modelOfPropHom_eval, modelOfPropHom_eval, T.ofTerm_eq_of_eqn h]

@[simp]
theorem liftPropHom_modelOfPropHom {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{v}}
    (F : PropHom T.toProp S) :
    liftPropHom (modelOfPropHom F) (modelOfPropHom_sound F) = F :=
  (liftPropHom_unique (modelOfPropHom F) (modelOfPropHom_sound F) F (fun _ => rfl)).symm

theorem modelOfPropHom_liftPropHom {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{v}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t)
    {m n : ℕ} (g : T.sig.Gen m n) :
    modelOfPropHom (liftPropHom I hE) g = I g :=
  rfl

/-- Two PROP morphisms out of `T.toProp` are equal if and only if they agree on all
generators of `T`. -/
theorem propHom_ext_gen {T : SymmetricMonoidalTheory.{v}} {S : PropObj.{v}}
    {F G : PropHom T.toProp S}
    (h : ∀ {m n : ℕ} (g : T.sig.Gen m n), F.map (T.ofGen g) = G.map (T.ofGen g)) :
    F = G := by
  rw [← liftPropHom_modelOfPropHom F, ← liftPropHom_modelOfPropHom G]
  congr 1
  funext m n g
  exact h g

/-- Post-composing `liftPropHom I hE` with a PROP morphism `G : PropHom S R` equals
`liftPropHom` applied to the post-composed generator assignment. -/
theorem comp_liftPropHom {T : SymmetricMonoidalTheory.{v}} {S R : PropObj.{v}}
    (I : ∀ {m n : ℕ}, T.sig.Gen m n → S.Hom m n)
    (hE : ∀ {m n : ℕ} {s t : SmtTerm T.sig m n},
      T.eqns s t → SmtTerm.eval I s = SmtTerm.eval I t)
    (G : PropHom S R) :
    PropHom.comp (liftPropHom I hE) G =
      liftPropHom (fun g => G.map (I g)) (fun {m n s t} h => by
        simp only [← SmtTerm.map_eval, hE h]) := by
  apply propHom_ext_gen
  intro m n g
  rfl

/-- The universal PROP morphism induced by the canonical generator inclusion `T.ofGen` into
`T.toProp` is the identity PROP morphism on `T.toProp`. -/
@[simp]
theorem liftPropHom_ofGen_self (T : SymmetricMonoidalTheory.{v}) :
    liftPropHom (fun {m n} (g : T.sig.Gen m n) => T.ofGen g)
      (fun {m n s t} h => by simp only [eval_ofGen, T.ofTerm_eq_of_eqn h]) =
      PropHom.id T.toProp :=
  (liftPropHom_unique _ _ (PropHom.id T.toProp) (fun _ => rfl)).symm

end SymmetricMonoidalTheory

/-! ### Non-vacuity and faithfulness witnesses -/

private theorem finFun_castMor_apply {m m' n n' : ℕ} (hm : m = m') (hn : n = n')
    (f : Fin m → Fin n) (x : Fin m') :
    PropObj.castMor (Hom := fun a b => Fin a → Fin b) hm hn f x =
      Fin.cast hn (f (Fin.cast hm.symm x)) := by
  subst hm; subst hn; rfl

/-- Concrete PROP of finite functions `Fin m → Fin n`, used to witness non-triviality of free
symmetric monoidal theories. -/
private def finFunProp : PropObj.{0} where
  Hom m n := Fin m → Fin n
  id _ := fun i => i
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  tensor {m n p q} f g :=
    Fin.addCases (fun i => Fin.castAdd q (f i)) (fun j => Fin.natAdd n (g j))
  tensor_id m n := by
    funext x
    refine Fin.addCases ?_ ?_ x <;> intro i <;> simp
  interchange f₁ g₁ f₂ g₂ := by
    funext x
    refine Fin.addCases ?_ ?_ x <;> intro i <;> simp
  tensor_zero_left f := by
    funext x
    rw [finFun_castMor_apply]
    have hx : Fin.cast (Nat.zero_add _).symm x = Fin.natAdd 0 x := by ext; simp
    rw [hx, Fin.addCases_right]
    ext
    simp
  tensor_zero_right f := by
    funext x
    refine Fin.addCases (fun i => ?_) (fun j => Fin.elim0 j) x
    rw [Fin.addCases_left]
    ext
    simp
  tensor_assoc {m₁ n₁ m₂ n₂ m₃ n₃} f₁ f₂ f₃ := by
    funext x
    rw [finFun_castMor_apply]
    refine Fin.addCases (fun i => ?_)
      (fun jk => Fin.addCases (fun j => ?_) (fun k => ?_) jk) x
    · have h : Fin.cast (Nat.add_assoc m₁ m₂ m₃).symm (Fin.castAdd (m₂ + m₃) i) =
          Fin.castAdd m₃ (Fin.castAdd m₂ i) := Fin.ext rfl
      rw [h, Fin.addCases_left]
      dsimp only
      rw [Fin.addCases_left, Fin.addCases_left]
      exact Fin.ext rfl
    · have h : Fin.cast (Nat.add_assoc m₁ m₂ m₃).symm (Fin.natAdd m₁ (Fin.castAdd m₃ j)) =
          Fin.castAdd m₃ (Fin.natAdd m₁ j) := Fin.ext rfl
      rw [h, Fin.addCases_left]
      dsimp only
      rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_left]
      exact Fin.ext rfl
    · have h : Fin.cast (Nat.add_assoc m₁ m₂ m₃).symm (Fin.natAdd m₁ (Fin.natAdd m₂ k)) =
          Fin.natAdd (m₁ + m₂) k := Fin.ext (Nat.add_assoc m₁ m₂ k.val).symm
      rw [h, Fin.addCases_right, Fin.addCases_right]
      dsimp only
      rw [Fin.addCases_right]
      exact Fin.ext (Nat.add_assoc n₁ n₂ (f₃ k).val)
  sym m n :=
    Fin.addCases (fun i => Fin.natAdd n i) (fun j => Fin.castAdd m j)
  sym_inv m n := by
    funext x
    refine Fin.addCases ?_ ?_ x <;> intro i <;> simp
  sym_nat f g := by
    funext x
    refine Fin.addCases ?_ ?_ x <;> intro i <;> simp
  sym_zero_left n := by
    funext x
    rw [finFun_castMor_apply]
    have hx : Fin.cast (Nat.zero_add n).symm x = Fin.natAdd 0 x := by ext; simp
    rw [hx, Fin.addCases_right]
    ext
    simp
  sym_add_right m n k := by
    funext x
    simp only [Function.comp_apply, finFun_castMor_apply, Fin.cast_refl, id_eq]
    refine Fin.addCases (fun i => ?_)
      (fun jk => Fin.addCases (fun j => ?_) (fun l => ?_) jk) x
    · have h1 : Fin.cast (Nat.add_assoc m n k).symm (Fin.castAdd (n + k) i) =
          Fin.castAdd k (Fin.castAdd n i) := Fin.ext rfl
      have h2 : Fin.cast (Nat.add_assoc n m k) (Fin.castAdd k (Fin.natAdd n i)) =
          Fin.natAdd n (Fin.castAdd k i) := Fin.ext rfl
      rw [h1, Fin.addCases_left, Fin.addCases_left, h2, Fin.addCases_right, Fin.addCases_left,
        Fin.addCases_left]
      exact Fin.ext (Nat.add_assoc n k i.val).symm
    · have h1 : Fin.cast (Nat.add_assoc m n k).symm (Fin.natAdd m (Fin.castAdd k j)) =
          Fin.castAdd k (Fin.natAdd m j) := Fin.ext rfl
      have h2 : Fin.cast (Nat.add_assoc n m k) (Fin.castAdd k (Fin.castAdd m j)) =
          Fin.castAdd (m + k) j := Fin.ext rfl
      rw [h1, Fin.addCases_left, Fin.addCases_right, h2, Fin.addCases_left, Fin.addCases_right]
      exact Fin.ext rfl
    · have h1 : Fin.cast (Nat.add_assoc m n k).symm (Fin.natAdd m (Fin.natAdd n l)) =
          Fin.natAdd (m + n) l := Fin.ext (Nat.add_assoc m n l.val).symm
      have h2 : Fin.cast (Nat.add_assoc n m k) (Fin.natAdd (n + m) l) =
          Fin.natAdd n (Fin.natAdd m l) := Fin.ext (Nat.add_assoc n m l.val)
      rw [h1, Fin.addCases_right, h2, Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
      exact Fin.ext rfl

/-- In the free PROP on the empty signature, the elementary braiding `sym 1 1` is distinct
from `id 2`. -/
theorem SymmetricMonoidalTheory.empty_sym_one_one_ne_id :
    SymmetricMonoidalTheory.empty.toProp.sym 1 1 ≠ SymmetricMonoidalTheory.empty.toProp.id 2 := by
  intro h
  have hfun := congrArg
    (SymmetricMonoidalTheory.liftProp (S := finFunProp) (fun g => PEmpty.elim g)
      (fun {m n s t} heq => False.elim heq)) h
  rw [SymmetricMonoidalTheory.toProp_sym, SymmetricMonoidalTheory.toProp_id,
    SymmetricMonoidalTheory.liftProp_ofTerm, SymmetricMonoidalTheory.liftProp_ofTerm,
    SmtTerm.eval_sym, SmtTerm.eval_id] at hfun
  have h0 := congrFun hfun (Fin.castAdd 1 ⟨0, Nat.zero_lt_one⟩)
  change Fin.addCases (fun i : Fin 1 => Fin.natAdd 1 i) (fun j : Fin 1 => Fin.castAdd 1 j)
    (Fin.castAdd 1 ⟨0, Nat.zero_lt_one⟩) = Fin.castAdd 1 ⟨0, Nat.zero_lt_one⟩ at h0
  rw [Fin.addCases_left] at h0
  have hval : (1 : ℕ) = 0 := congrArg Fin.val h0
  exact Nat.one_ne_zero hval

/-- Non-vacuity and faithfulness witness: there exists a symmetric monoidal theory whose
quotient PROP distinguishes `sym 1 1` from `id 2`. -/
theorem exists_nontrivial_smt_quotient :
    ∃ T : SymmetricMonoidalTheory.{0}, T.toProp.sym 1 1 ≠ T.toProp.id 2 :=
  ⟨SymmetricMonoidalTheory.empty, SymmetricMonoidalTheory.empty_sym_one_one_ne_id⟩

end

end CategoryTheory
