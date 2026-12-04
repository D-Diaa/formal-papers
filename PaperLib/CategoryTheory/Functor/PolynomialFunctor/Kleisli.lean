module

public import PaperLib.CategoryTheory.Functor.PolynomialFunctor.FreeMonad

/-!
# Kleisli Substitution and Effect Implementation Composition

This module develops Kleisli tree substitution `PaperLib.PFunctor.Free.interpret`, the Kleisli
category operations on effect implementations `PaperLib.PFunctor.Impl` (`Impl.id`, `Impl.comp`,
`Impl.compSigma`, `Impl.sum`), monad-morphism and category laws, and functoriality of
`Impl.ofLens`.

## Main declarations

- `PaperLib.PFunctor.Free.interpret`: monadic tree substitution along a Kleisli implementation
  `f : Impl P Q`, with `@[simp, grind =]` simplification lemmas `interpret_pure`,
  `interpret_callBind`, `interpret_call`, `interpret_bind`, `interpret_map`, `interpret_id`,
  `interpret_comp`, `interpret_liftSumInl`, and `interpret_liftSumInr`.
- `PaperLib.PFunctor.Impl.id`, `PaperLib.PFunctor.Impl.comp`, `PaperLib.PFunctor.Impl.compSigma`,
  `PaperLib.PFunctor.Impl.sum`: identity, sequential composition, multi-ary sigma composition, and
  binary coproduct of implementations, with category laws (`Impl.id_comp`, `Impl.comp_id`,
  `Impl.comp_assoc`), multi-ary associativity (`Impl.comp_compSigma`), sum functoriality
  (`Impl.sum_id`, `Impl.sum_comp`), and lens functoriality (`Impl.ofLens_id`, `Impl.ofLens_comp`).
-/

public section

namespace PaperLib.PFunctor

open _root_.PFunctor

universe uA uB uC uD uE uF uG uH u₁ v w

section InterpretSection

namespace Free

/-- Interpret a free program `x : Free P E` over `Q` by substituting `f a : Free Q (P.B a)` for
each operation call `a : P.A`. -/
@[expose]
def interpret {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}} {E : Type v}
    (x : Free P E) (f : Impl P Q) : Free Q E :=
  match x with
  | .pure e => .pure e
  | .callBind a k => (f a).bind (fun b ↦ interpret (k b) f)

@[simp, grind =] lemma interpret_pure {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} {E : Type v} (e : E) (f : Impl P Q) :
    (pure e : Free P E).interpret f = pure e := rfl

@[simp, grind =] lemma interpret_callBind {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} {E : Type v} (a : P.A) (k : P.B a → Free P E) (f : Impl P Q) :
    (callBind a k).interpret f = (f a).bind (fun b ↦ (k b).interpret f) := rfl

@[simp, grind =] lemma interpret_call {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} (a : P.A) (f : Impl P Q) :
    (call a).interpret f = f a := by
  rw [call_def, interpret_callBind]
  simp only [interpret_pure, bind_pure]

@[simp, grind =] theorem interpret_bind {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} {C : Type v} {D : Type w} (x : Free P C) (k : C → Free P D)
    (f : Impl P Q) :
    (x.bind k).interpret f = (x.interpret f).bind (fun c ↦ (k c).interpret f) := by
  induction x with
  | pure _ => rfl
  | callBind a cont ih =>
    simp only [callBind_bind, interpret_callBind, bind_assoc, ih]

private lemma bind_map {P : _root_.PFunctor.{uA, uB}} {C : Type v} {D : Type w} {E : Type uE}
    (y : Free P C) (k : C → Free P D) (g : D → E) :
    (y.bind k).map g = y.bind (fun c ↦ (k c).map g) := by
  induction y with
  | pure _ => rfl
  | callBind _ _ ih => simp only [callBind_bind, map_callBind, ih]

@[simp, grind =] theorem interpret_map {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} {C : Type v} {D : Type w} (g : C → D) (x : Free P C)
    (f : Impl P Q) :
    (x.map g).interpret f = (x.interpret f).map g := by
  induction x with
  | pure _ => rfl
  | callBind a cont ih =>
    simp only [map_callBind, interpret_callBind, ih, bind_map]

end Free

end InterpretSection

section ImplCategorySection

namespace Impl

/-- Identity Kleisli implementation on `P`, issuing a single generic call `Free.call a` for each
operation `a : P.A`. -/
@[expose]
def id (P : _root_.PFunctor.{uA, uB}) : Impl P P :=
  fun a ↦ Free.call a

@[simp, grind =] lemma id_apply (P : _root_.PFunctor.{uA, uB}) (a : P.A) :
    Impl.id P a = Free.call a := rfl

/-- Sequential Kleisli composition `Impl.comp f g` of implementations `f : Impl P Q` and
`g : Impl Q R`. -/
@[expose]
def comp {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}}
    {R : _root_.PFunctor.{uE, uF}} (f : Impl P Q) (g : Impl Q R) : Impl P R :=
  fun a ↦ (f a).interpret g

@[simp, grind =] lemma comp_apply {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}}
    {R : _root_.PFunctor.{uE, uF}} (f : Impl P Q) (g : Impl Q R) (a : P.A) :
    comp f g a = (f a).interpret g := rfl

/-- Multi-ary Kleisli composition `Impl.compSigma U f g` of an implementation
`f : Impl P (sigma U Q)` with a `U`-indexed family of implementations
`g : ∀ u : U, Impl (Q u) R`. -/
@[expose]
def compSigma (U : Type w) {P : _root_.PFunctor.{uA, uB}} {Q : U → _root_.PFunctor.{uC, uD}}
    {R : _root_.PFunctor.{uE, uF}} (f : Impl P (sigma U Q))
    (g : ∀ u : U, Impl (Q u) R) : Impl P R :=
  comp f (fun ⟨u, q⟩ ↦ g u q)

@[simp, grind =] lemma compSigma_apply (U : Type w) {P : _root_.PFunctor.{uA, uB}}
    {Q : U → _root_.PFunctor.{uC, uD}} {R : _root_.PFunctor.{uE, uF}}
    (f : Impl P (sigma U Q)) (g : ∀ u : U, Impl (Q u) R) (a : P.A) :
    compSigma U f g a = (f a).interpret (fun ⟨u, q⟩ ↦ g u q) := rfl

/-- Direct sum (binary coproduct) `Impl.sum f g` of implementations `f : Impl P₁ Q₁` and
`g : Impl P₂ Q₂`. -/
@[expose]
def sum {P₁ : _root_.PFunctor.{uA, uB}} {P₂ : _root_.PFunctor.{uC, uB}}
    {Q₁ : _root_.PFunctor.{uD, uE}} {Q₂ : _root_.PFunctor.{uF, uE}}
    (f : Impl P₁ Q₁) (g : Impl P₂ Q₂) : Impl (PFunctor.sum P₁ P₂) (PFunctor.sum Q₁ Q₂)
  | .inl a => Free.liftSumInl (f a)
  | .inr c => Free.liftSumInr (g c)

@[simp, grind =] lemma sum_inl {P₁ : _root_.PFunctor.{uA, uB}} {P₂ : _root_.PFunctor.{uC, uB}}
    {Q₁ : _root_.PFunctor.{uD, uE}} {Q₂ : _root_.PFunctor.{uF, uE}}
    (f : Impl P₁ Q₁) (g : Impl P₂ Q₂) (a : P₁.A) :
    Impl.sum f g (.inl a) = Free.liftSumInl (f a) := rfl

@[simp, grind =] lemma sum_inr {P₁ : _root_.PFunctor.{uA, uB}} {P₂ : _root_.PFunctor.{uC, uB}}
    {Q₁ : _root_.PFunctor.{uD, uE}} {Q₂ : _root_.PFunctor.{uF, uE}}
    (f : Impl P₁ Q₁) (g : Impl P₂ Q₂) (c : P₂.A) :
    Impl.sum f g (.inr c) = Free.liftSumInr (g c) := rfl

end Impl

/-- Interpreting a free program along the identity implementation `Impl.id P` is the identity. -/
@[simp, grind =] theorem Free.interpret_id {P : _root_.PFunctor.{uA, uB}} {E : Type v}
    (x : Free P E) :
    x.interpret (Impl.id P) = x := by
  induction x with
  | pure _ => rfl
  | callBind a cont ih =>
    simp only [Free.interpret_callBind, Impl.id_apply, Free.call_bind, ih]

/-- Sequential interpretation along `f : Impl P Q` followed by `g : Impl Q R` equals
interpretation along the Kleisli composite `Impl.comp f g`. -/
@[simp, grind =] theorem Free.interpret_comp {P : _root_.PFunctor.{uA, uB}}
    {Q : _root_.PFunctor.{uC, uD}} {R : _root_.PFunctor.{uE, uF}} {E : Type v} (x : Free P E)
    (f : Impl P Q) (g : Impl Q R) :
    (x.interpret f).interpret g = x.interpret (Impl.comp f g) := by
  induction x with
  | pure _ => rfl
  | callBind a cont ih =>
    simp only [Free.interpret_callBind, Free.interpret_bind, Impl.comp_apply, ih]

/-- Interpreting a left-lifted program `Free.liftSumInl x` along `Impl.sum f g` lifts the
interpretation `x.interpret f`. -/
@[simp, grind =] theorem Free.interpret_liftSumInl {P₁ : _root_.PFunctor.{uA, uB}}
    {P₂ : _root_.PFunctor.{uC, uB}} {Q₁ : _root_.PFunctor.{uD, uE}} {Q₂ : _root_.PFunctor.{uF, uE}}
    {C : Type v} (x : Free P₁ C) (f : Impl P₁ Q₁) (g : Impl P₂ Q₂) :
    (Free.liftSumInl (Q := P₂) x).interpret (Impl.sum f g) =
      Free.liftSumInl (Q := Q₂) (x.interpret f) := by
  induction x with
  | pure _ => rfl
  | callBind a cont ih =>
    simp only [Free.liftSumInl_callBind, Free.interpret_callBind, Impl.sum_inl, ih]
    rw [← Free.liftSumInl_bind]
    rfl

/-- Interpreting a right-lifted program `Free.liftSumInr x` along `Impl.sum f g` lifts the
interpretation `x.interpret g`. -/
@[simp, grind =] theorem Free.interpret_liftSumInr {P₁ : _root_.PFunctor.{uA, uB}}
    {P₂ : _root_.PFunctor.{uC, uB}} {Q₁ : _root_.PFunctor.{uD, uE}} {Q₂ : _root_.PFunctor.{uF, uE}}
    {C : Type v} (x : Free P₂ C) (f : Impl P₁ Q₁) (g : Impl P₂ Q₂) :
    (Free.liftSumInr (P := P₁) x).interpret (Impl.sum f g) =
      Free.liftSumInr (P := Q₁) (x.interpret g) := by
  induction x with
  | pure _ => rfl
  | callBind c cont ih =>
    simp only [Free.liftSumInr_callBind, Free.interpret_callBind, Impl.sum_inr, ih]
    rw [← Free.liftSumInr_bind]
    rfl

namespace Impl

/-- Left identity law for Kleisli composition of implementations. -/
@[simp, grind =] theorem id_comp {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}}
    (f : Impl P Q) :
    comp (Impl.id P) f = f := by
  funext a
  simp only [comp_apply, id_apply, Free.interpret_call]

/-- Right identity law for Kleisli composition of implementations. -/
@[simp, grind =] theorem comp_id {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}}
    (f : Impl P Q) :
    comp f (Impl.id Q) = f := by
  funext a
  simp only [comp_apply, Free.interpret_id]

/-- Associativity of Kleisli composition of implementations. -/
theorem comp_assoc {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}}
    {R : _root_.PFunctor.{uE, uF}} {S : _root_.PFunctor.{uG, uH}}
    (f : Impl P Q) (g : Impl Q R) (h : Impl R S) :
    comp (comp f g) h = comp f (comp g h) := by
  funext a
  simp only [comp_apply, Free.interpret_comp]

/-- Postcomposing a multi-ary sigma composite `Impl.compSigma U f g` with `h : Impl R S`
distributes `h` across each component implementation `g u`. -/
theorem comp_compSigma (U : Type w) {P : _root_.PFunctor.{uA, uB}}
    {Q : U → _root_.PFunctor.{uC, uD}} {R : _root_.PFunctor.{uE, uF}}
    {S : _root_.PFunctor.{uG, uH}}
    (f : Impl P (sigma U Q)) (g : ∀ u : U, Impl (Q u) R) (h : Impl R S) :
    comp (compSigma U f g) h = compSigma U f (fun u ↦ comp (g u) h) := by
  funext a
  simp only [comp_apply, compSigma_apply, Free.interpret_comp]
  rfl

/-- Direct sum of identity implementations is the identity implementation on the sum
polynomial. -/
@[simp, grind =] theorem sum_id (P₁ : _root_.PFunctor.{uA, uB}) (P₂ : _root_.PFunctor.{uC, uB}) :
    Impl.sum (Impl.id P₁) (Impl.id P₂) = Impl.id (PFunctor.sum P₁ P₂) := by
  funext x
  cases x with
  | inl a =>
    simp only [sum_inl, id_apply, Free.call_def, Free.liftSumInl_callBind, Free.liftSumInl_pure]
  | inr c =>
    simp only [sum_inr, id_apply, Free.call_def, Free.liftSumInr_callBind, Free.liftSumInr_pure]

/-- Functoriality of `Impl.sum` with respect to Kleisli composition. -/
theorem sum_comp {P₁ : _root_.PFunctor.{uA, uB}} {P₂ : _root_.PFunctor.{uC, uB}}
    {Q₁ : _root_.PFunctor.{uD, uE}} {Q₂ : _root_.PFunctor.{uF, uE}}
    {R₁ : _root_.PFunctor.{uG, uH}} {R₂ : _root_.PFunctor.{u₁, uH}}
    (f₁ : Impl P₁ Q₁) (f₂ : Impl P₂ Q₂) (g₁ : Impl Q₁ R₁) (g₂ : Impl Q₂ R₂) :
    comp (Impl.sum f₁ f₂) (Impl.sum g₁ g₂) = Impl.sum (comp f₁ g₁) (comp f₂ g₂) := by
  funext x
  cases x with
  | inl a => simp only [comp_apply, sum_inl, Free.interpret_liftSumInl]
  | inr c => simp only [comp_apply, sum_inr, Free.interpret_liftSumInr]

/-- Embedding lenses into Kleisli implementations preserves identities. -/
@[simp, grind =] theorem ofLens_id (P : _root_.PFunctor.{uA, uB}) :
    ofLens (Lens.id P) = Impl.id P := by
  funext a
  simp only [ofLens_apply, Lens.id_fwd, Lens.id_bwd, id_apply, Free.call_def]

/-- Embedding lenses into Kleisli implementations respects composition (reversing categorical
`Lens.comp` order into diagrammatic `Impl.comp` order). -/
theorem ofLens_comp {P : _root_.PFunctor.{uA, uB}} {Q : _root_.PFunctor.{uC, uD}}
    {R : _root_.PFunctor.{uE, uF}} (g : Lens Q R) (f : Lens P Q) :
    ofLens (g.comp f) = comp (ofLens f) (ofLens g) := by
  funext a
  simp only [ofLens_apply, Lens.comp_fwd, Lens.comp_bwd, comp_apply, Free.interpret_callBind,
    Free.interpret_pure, Free.callBind_bind, Free.pure_bind]

end Impl

end ImplCategorySection

end PaperLib.PFunctor
