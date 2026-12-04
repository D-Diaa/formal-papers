module

public import PaperLib.Logic.AnswerSet.Relational
public import Mathlib.ModelTheory.LanguageMap
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax

import Mathlib.Tactic.FinCases

/-!
# First-Order Language Embedding and Relativized Model Theory for Relational Instances

This module bridges `PaperLib.RelModelTheory.RelSignature` and
`PaperLib.RelModelTheory.RelInstance` into Mathlib's `FirstOrder.Language` framework under
standard Lean axioms. It defines the relational language `relLanguage sig` equipped with the
built-in unary domain predicate `RelSym.top`, its constant expansion `relLanguageWithConst`,
quantifier relativization `BoundedFormula.relativizeUnary` and `BoundedFormula.relativizeTop`,
the unique-name carrier `RelInstance.Carrier` with canonical structure `instStructureCarrier`,
isomorphism invariance of sentence satisfaction `Iso.modelsSentence_iff`, and non-vacuity
witnesses over the infinite successor chain `chainInstance`.

## Main definitions

- `PaperLib.RelLanguage.RelSym`, `PaperLib.RelLanguage.relLanguage`,
  `PaperLib.RelLanguage.relLanguageWithConst`,
  `PaperLib.RelLanguage.relLanguageWithConst.topRel`: relational first-order language and
  distinguished domain predicate `⊤`.
- `PaperLib.RelLanguage.BoundedFormula.relativizeUnary`,
  `PaperLib.RelLanguage.Sentence.relativizeUnary`,
  `PaperLib.RelLanguage.BoundedFormula.relativizeTop`,
  `PaperLib.RelLanguage.Sentence.relativizeTop`: quantifier relativization to a unary
  domain predicate.
- `PaperLib.RelModelTheory.RelInstance.Carrier`, `PaperLib.RelModelTheory.RelInstance.ofTerm`,
  `PaperLib.RelModelTheory.RelInstance.Carrier.MemDomain`,
  `PaperLib.RelModelTheory.RelInstance.instStructureCarrier`,
  `PaperLib.RelModelTheory.RelInstance.topEquivDomain`,
  `PaperLib.RelModelTheory.RelInstance.ModelsFormula`,
  `PaperLib.RelModelTheory.RelInstance.ModelsSentence`,
  `PaperLib.RelModelTheory.RelInstance.ModelsTheory`: unique-name carrier, structure, and
  relativized satisfaction semantics.
- Witnesses: `PaperLib.RelModelTheory.chainSerialSentence`,
  `PaperLib.RelModelTheory.chainLoopSentence`.

## Main results

- `PaperLib.RelLanguage.BoundedFormula.realize_relativizeUnary_ex`: existential
  realization characterization under unary relativization.
- `PaperLib.RelModelTheory.RelInstance.Iso.toLanguageEquiv`,
  `PaperLib.RelModelTheory.RelInstance.Iso.modelsSentence_iff`,
  `PaperLib.RelModelTheory.RelInstance.Isomorphic.modelsSentence_iff`: lifting instance
  isomorphisms to first-order language equivalences and isomorphism invariance of relativized
  sentence satisfaction.
- `PaperLib.RelModelTheory.chainInstance_models_serial`,
  `PaperLib.RelModelTheory.chainInstance_not_models_loop`: non-vacuity separation witnesses on
  `chainInstance`.

## References

- S. Abiteboul, R. Hull, V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995,
  ISBN: `0-201-53771-0`.
- L. Libkin, *Elements of Finite Model Theory*, Springer-Verlag, Berlin, 2004,
  DOI: `10.1007/978-3-662-07003-1`.
- W. Hodges, *Model Theory*, Encyclopedia of Mathematics and its Applications **42**,
  Cambridge University Press, 1993, DOI: `10.1017/cbo9780511551574`.
-/

public section

namespace PaperLib.RelLanguage

open FirstOrder FirstOrder.Language PaperLib.RelModelTheory

universe u v w

/-- Relation symbols of the first-order language associated to a relational signature `sig`:
all predicate symbols `sig.Pred` together with the distinguished unary domain predicate `top`. -/
inductive RelSym (sig : RelSignature.{u}) : ℕ → Type u
  /-- A predicate symbol from `sig` of arity `sig.arity P`. -/
  | pred (P : sig.Pred) : RelSym sig (sig.arity P)
  /-- The distinguished unary domain predicate `⊤`. -/
  | top : RelSym sig 1

/-- First-order relational language associated to `sig`, with no function symbols and relation
symbols `RelSym sig`. -/
@[expose] def relLanguage (sig : RelSignature.{u}) : Language.{0, u} where
  Functions _ := Empty
  Relations := RelSym sig

/-- Definitional unfolding of `PaperLib.RelLanguage.relLanguage`. -/
theorem relLanguage_def (sig : RelSignature.{u}) :
    relLanguage sig = ⟨fun _ ↦ Empty, RelSym sig⟩ := rfl

/-- First-order relational language associated to `sig` expanded with constant symbols `C`. -/
abbrev relLanguageWithConst (sig : RelSignature.{u}) (C : Type v) : Language.{v, u} :=
  (relLanguage sig)[[C]]

/-- Definitional unfolding of `PaperLib.RelLanguage.relLanguageWithConst`. -/
theorem relLanguageWithConst_def (sig : RelSignature.{u}) (C : Type v) :
    relLanguageWithConst sig C = (relLanguage sig)[[C]] := rfl

section RelativizeUnary

variable {L : Language.{u, v}} {α : Type w}

/-- Relativize all quantifiers of a bounded `L`-formula `φ` to a distinguished unary relation
symbol `topRel : L.Relations 1`. Every `∀' ψ` becomes
`∀' ((.rel topRel ![&n]) ⟹ BoundedFormula.relativizeUnary topRel ψ)`. Because `∃' ψ` is
`∼(∀' (∼ψ))`, existential quantifiers automatically restrict to `topRel`. -/
@[expose] def BoundedFormula.relativizeUnary (topRel : L.Relations 1) :
    ∀ {n : ℕ}, L.BoundedFormula α n → L.BoundedFormula α n
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal t₁ t₂
  | _, .rel R ts => .rel R ts
  | _, .imp φ ψ =>
    (BoundedFormula.relativizeUnary topRel φ).imp (BoundedFormula.relativizeUnary topRel ψ)
  | n, .all φ =>
    (_root_.FirstOrder.Language.BoundedFormula.imp
      (_root_.FirstOrder.Language.BoundedFormula.rel topRel ![Term.var (Sum.inr (Fin.last n))])
      (BoundedFormula.relativizeUnary topRel φ)).all

/-- Definitional unfolding of `BoundedFormula.relativizeUnary`. -/
theorem BoundedFormula.relativizeUnary_def (topRel : L.Relations 1) {n : ℕ}
    (φ : L.BoundedFormula α n) :
    BoundedFormula.relativizeUnary topRel φ = match φ with
      | .falsum => .falsum
      | .equal t₁ t₂ => .equal t₁ t₂
      | .rel R ts => .rel R ts
      | .imp φ₁ φ₂ =>
        (BoundedFormula.relativizeUnary topRel φ₁).imp (BoundedFormula.relativizeUnary topRel φ₂)
      | @_root_.FirstOrder.Language.BoundedFormula.all _ _ m ψ =>
        (_root_.FirstOrder.Language.BoundedFormula.imp
          (_root_.FirstOrder.Language.BoundedFormula.rel topRel
            ![Term.var (Sum.inr (Fin.last m))])
          (BoundedFormula.relativizeUnary topRel ψ)).all := by
  cases φ <;> rfl

/-- `relativizeUnary` fixes `BoundedFormula.falsum`. -/
@[simp, grind =]
theorem BoundedFormula.relativizeUnary_falsum (topRel : L.Relations 1) {n : ℕ} :
    BoundedFormula.relativizeUnary topRel
      (_root_.FirstOrder.Language.BoundedFormula.falsum : L.BoundedFormula α n) = .falsum := rfl

/-- `relativizeUnary` fixes `⊥`. -/
@[simp, grind =]
theorem BoundedFormula.relativizeUnary_bot (topRel : L.Relations 1) {n : ℕ} :
    BoundedFormula.relativizeUnary topRel (⊥ : L.BoundedFormula α n) = ⊥ := rfl

/-- `relativizeUnary` fixes equality atoms. -/
@[simp, grind =]
theorem BoundedFormula.relativizeUnary_equal (topRel : L.Relations 1) {n : ℕ}
    (t₁ t₂ : L.Term (α ⊕ Fin n)) :
    BoundedFormula.relativizeUnary topRel
      (_root_.FirstOrder.Language.BoundedFormula.equal t₁ t₂) = .equal t₁ t₂ := rfl

/-- `relativizeUnary` fixes relation atoms. -/
@[simp, grind =]
theorem BoundedFormula.relativizeUnary_rel (topRel : L.Relations 1) {n k : ℕ}
    (R : L.Relations k) (ts : Fin k → L.Term (α ⊕ Fin n)) :
    BoundedFormula.relativizeUnary topRel
      (_root_.FirstOrder.Language.BoundedFormula.rel R ts) = .rel R ts := rfl

/-- `relativizeUnary` distributes over `BoundedFormula.imp`. -/
@[simp, grind =]
theorem BoundedFormula.relativizeUnary_imp (topRel : L.Relations 1) {n : ℕ}
    (φ ψ : L.BoundedFormula α n) :
    BoundedFormula.relativizeUnary topRel (φ.imp ψ) =
      (BoundedFormula.relativizeUnary topRel φ).imp
        (BoundedFormula.relativizeUnary topRel ψ) := rfl

/-- `relativizeUnary` commutes with negation `∼`. -/
@[simp, grind =]
theorem BoundedFormula.relativizeUnary_not (topRel : L.Relations 1) {n : ℕ}
    (φ : L.BoundedFormula α n) :
    BoundedFormula.relativizeUnary topRel φ.not =
      (BoundedFormula.relativizeUnary topRel φ).not := rfl

/-- `relativizeUnary` guards `BoundedFormula.all` by `topRel`. -/
@[simp, grind =]
theorem BoundedFormula.relativizeUnary_all (topRel : L.Relations 1) {n : ℕ}
    (φ : L.BoundedFormula α (n + 1)) :
    BoundedFormula.relativizeUnary topRel φ.all =
      (_root_.FirstOrder.Language.BoundedFormula.imp
        (_root_.FirstOrder.Language.BoundedFormula.rel topRel
          ![Term.var (Sum.inr (Fin.last n))])
        (BoundedFormula.relativizeUnary topRel φ)).all := rfl

/-- `relativizeUnary` restricts `BoundedFormula.ex` to `topRel`. -/
theorem BoundedFormula.realize_relativizeUnary_ex {M : Type*} [L.Structure M]
    (topRel : L.Relations 1) {n : ℕ} (φ : L.BoundedFormula α (n + 1))
    (v : α → M) (xs : Fin n → M) :
    (BoundedFormula.relativizeUnary topRel φ.ex).Realize v xs ↔
      ∃ m : M, Structure.RelMap topRel ![m] ∧
        (BoundedFormula.relativizeUnary topRel φ).Realize v (Fin.snoc xs m) := by
  change (BoundedFormula.relativizeUnary topRel φ.not.all.not).Realize v xs ↔ _
  simp only [BoundedFormula.relativizeUnary_not, BoundedFormula.relativizeUnary_all,
    _root_.FirstOrder.Language.BoundedFormula.Realize]
  have hguard (m : M) :
      (fun i : Fin 1 ↦
        Term.realize (L := L) (Sum.elim v (Fin.snoc xs m))
          (![Term.var (Sum.inr (Fin.last n))] i)) = ![m] := by
    funext i
    fin_cases i
    simp [Fin.snoc_last]
  simp only [hguard]
  exact ⟨fun h ↦ by_contra fun hn ↦ h fun m hm hq ↦ hn ⟨m, hm, hq⟩,
    fun ⟨m, hm, hq⟩ h ↦ h m hm hq⟩

/-- Relativize a first-order `L`-sentence to `topRel : L.Relations 1`. -/
@[expose] def Sentence.relativizeUnary (topRel : L.Relations 1) (φ : L.Sentence) : L.Sentence :=
  BoundedFormula.relativizeUnary topRel φ

/-- Definitional unfolding of `Sentence.relativizeUnary`. -/
theorem Sentence.relativizeUnary_def (topRel : L.Relations 1) (φ : L.Sentence) :
    Sentence.relativizeUnary topRel φ = BoundedFormula.relativizeUnary topRel φ := rfl

/-- Distinguished domain predicate symbol `⊤` in `relLanguageWithConst sig C`. -/
@[expose] def relLanguageWithConst.topRel (sig : RelSignature.{u}) (C : Type v) :
    (relLanguageWithConst sig C).Relations 1 :=
  Sum.inl RelSym.top

/-- Definitional unfolding of `PaperLib.RelLanguage.relLanguageWithConst.topRel`. -/
theorem relLanguageWithConst.topRel_def (sig : RelSignature.{u}) (C : Type v) :
    relLanguageWithConst.topRel sig C = Sum.inl RelSym.top := rfl

/-- Quantifier relativization to the domain predicate `⊤` in `relLanguageWithConst sig C`. -/
@[expose] def BoundedFormula.relativizeTop {sig : RelSignature.{u}} {C : Type v} {α : Type w}
    {n : ℕ} (φ : (relLanguageWithConst sig C).BoundedFormula α n) :
    (relLanguageWithConst sig C).BoundedFormula α n :=
  BoundedFormula.relativizeUnary (relLanguageWithConst.topRel sig C) φ

/-- Definitional unfolding of `BoundedFormula.relativizeTop`. -/
theorem BoundedFormula.relativizeTop_def {sig : RelSignature.{u}} {C : Type v} {α : Type w}
    {n : ℕ} (φ : (relLanguageWithConst sig C).BoundedFormula α n) :
    BoundedFormula.relativizeTop φ =
      BoundedFormula.relativizeUnary (relLanguageWithConst.topRel sig C) φ := rfl

/-- Quantifier relativization to `⊤` for sentences in `relLanguageWithConst sig C`. -/
@[expose] def Sentence.relativizeTop {sig : RelSignature.{u}} {C : Type v}
    (φ : (relLanguageWithConst sig C).Sentence) :
    (relLanguageWithConst sig C).Sentence :=
  BoundedFormula.relativizeUnary (relLanguageWithConst.topRel sig C) φ

/-- Definitional unfolding of `Sentence.relativizeTop`. -/
theorem Sentence.relativizeTop_def {sig : RelSignature.{u}} {C : Type v}
    (φ : (relLanguageWithConst sig C).Sentence) :
    Sentence.relativizeTop φ =
      BoundedFormula.relativizeUnary (relLanguageWithConst.topRel sig C) φ := rfl

end RelativizeUnary

end PaperLib.RelLanguage

namespace PaperLib.RelModelTheory

open FirstOrder FirstOrder.Language
open PaperLib.RelLanguage (RelSym relLanguage relLanguageWithConst
  relLanguageWithConst.topRel)

namespace RelInstance

universe u v w w₁ w₂

variable {sig : RelSignature.{u}} {C : Type v} {N : Type w} {N₁ : Type w₁} {N₂ : Type w₂}

/-- Canonical carrier type for the first-order structure associated to `I : RelInstance sig C N`.
Keeping all constants `.const c` distinct satisfies the unique name assumption while allowing
constants outside `I.domain` (where `⊤` evaluates to false), and `.base` guarantees `Nonempty`
even when `I.domain = ∅` and `C = Empty`. -/
inductive Carrier (I : RelInstance sig C N) : Type (max v w)
  /-- A constant symbol `c : C` (possibly outside `I.domain`). -/
  | const (c : C) : Carrier I
  /-- A null element `n : N` belonging to `I.domain`. -/
  | null (n : N) (hn : Sum.inr n ∈ I.domain) : Carrier I
  /-- Auxiliary witness point outside `I.domain`, ensuring nonemptiness. -/
  | base : Carrier I

@[expose] instance instNonemptyCarrier (I : RelInstance sig C N) : Nonempty (Carrier I) :=
  ⟨Carrier.base⟩

/-- Embed a domain term `t ∈ I.domain` into `I.Carrier`. -/
@[expose] def ofTerm (I : RelInstance sig C N) (t : C ⊕ N) (ht : t ∈ I.domain) : Carrier I :=
  match t, ht with
  | .inl c, _ => .const c
  | .inr n, hn => .null n hn

/-- `ofTerm` maps constants `.inl c` to `.const c`. -/
@[simp]
theorem ofTerm_inl (I : RelInstance sig C N) (c : C) (hc : Sum.inl c ∈ I.domain) :
    I.ofTerm (.inl c) hc = .const c := rfl

/-- `ofTerm` maps nulls `.inr n` to `.null n hn`. -/
@[simp]
theorem ofTerm_inr (I : RelInstance sig C N) (n : N) (hn : Sum.inr n ∈ I.domain) :
    I.ofTerm (.inr n) hn = .null n hn := rfl

/-- `I.ofTerm` is injective on `I.domain`. -/
theorem ofTerm_injective (I : RelInstance sig C N) :
    Function.Injective (fun x : I.domain ↦ I.ofTerm x.1 x.2) := by
  rintro ⟨x1 | x1, hx1⟩ ⟨x2 | x2, hx2⟩ heq
  · simp only [ofTerm_inl, Carrier.const.injEq] at heq
    subst heq
    rfl
  · simp at heq
  · simp at heq
  · simp only [ofTerm_inr, Carrier.null.injEq] at heq
    subst heq
    rfl

/-- Characterization of when a point `x : I.Carrier` belongs to the image of `I.domain`. -/
@[expose] def Carrier.MemDomain (I : RelInstance sig C N) : Carrier I → Prop
  | .const c => Sum.inl c ∈ I.domain
  | .null _ _ => True
  | .base => False

/-- Definitional unfolding of `Carrier.MemDomain` on `.const c`. -/
@[simp]
theorem Carrier.memDomain_const (I : RelInstance sig C N) (c : C) :
    Carrier.MemDomain I (.const c) ↔ Sum.inl c ∈ I.domain := Iff.rfl

/-- Definitional unfolding of `Carrier.MemDomain` on `.null n hn`. -/
@[simp]
theorem Carrier.memDomain_null (I : RelInstance sig C N) (n : N) (hn : Sum.inr n ∈ I.domain) :
    Carrier.MemDomain I (.null n hn) ↔ True := Iff.rfl

/-- Definitional unfolding of `Carrier.MemDomain` on `.base`. -/
@[simp]
theorem Carrier.memDomain_base (I : RelInstance sig C N) :
    Carrier.MemDomain I (.base) ↔ False := Iff.rfl

/-- `x.MemDomain` holds iff `x` lies in the range of `I.ofTerm`. -/
theorem Carrier.memDomain_iff_exists_ofTerm (I : RelInstance sig C N) (x : Carrier I) :
    x.MemDomain ↔ ∃ (t : C ⊕ N) (ht : t ∈ I.domain), I.ofTerm t ht = x := by
  cases x with
  | const c =>
    refine ⟨fun hc ↦ ⟨.inl c, hc, rfl⟩, ?_⟩
    rintro ⟨t | t, ht, heq⟩
    · simp only [ofTerm_inl, Carrier.const.injEq] at heq
      exact heq ▸ ht
    · simp at heq
  | null n hn =>
    exact ⟨fun _ ↦ ⟨.inr n, hn, rfl⟩, fun _ ↦ trivial⟩
  | base =>
    refine ⟨fun h ↦ h.elim, ?_⟩
    rintro ⟨t | t, _, heq⟩ <;> simp at heq

/-- Canonical `(relLanguageWithConst sig C).Structure` on `I.Carrier`, interpreting each constant
`c : C` as `Carrier.const c`, each `P : sig.Pred` by `I.facts`, and `RelSym.top` by
`Carrier.MemDomain`. -/
instance instStructureCarrier (I : RelInstance sig C N) :
    (relLanguageWithConst sig C).Structure (Carrier I) where
  funMap {n} f :=
    match n, f with
    | _, .inl r => Empty.elim r
    | 0, .inr c => fun _ ↦ .const c
  RelMap {n} r xs :=
    match n, r with
    | _, .inl (.pred P) =>
      ∃ (t : Fin (sig.arity P) → C ⊕ N)
        (hmem : (⟨P, t⟩ : RelAtom sig (C ⊕ N)) ∈ I.facts),
        ∀ i, xs i = I.ofTerm (t i) (I.mem_domain_of_mem_facts hmem i)
    | _, .inl .top => Carrier.MemDomain I (xs 0)
    | _, .inr r => Empty.elim r

/-- Evaluation of constant symbols in `I.Carrier`. -/
@[simp]
theorem funMap_const (I : RelInstance sig C N) (c : C) (xs : Fin 0 → Carrier I) :
    Structure.funMap (L := relLanguageWithConst sig C) (n := 0) (Sum.inr c) xs =
      Carrier.const c := rfl

/-- Evaluation of constant terms in `I.Carrier`. -/
@[simp]
theorem realize_con (I : RelInstance sig C N) {α : Type*} (v : α → Carrier I) (c : C) :
    Term.realize (L := relLanguageWithConst sig C) v (Constants.term (Sum.inr c)) =
      Carrier.const c := rfl

/-- Interpretation of predicate symbols `P : sig.Pred` in `I.Carrier`. -/
theorem relMap_pred_iff (I : RelInstance sig C N) (P : sig.Pred)
    (xs : Fin (sig.arity P) → Carrier I) :
    Structure.RelMap (L := relLanguageWithConst sig C) (Sum.inl (RelSym.pred P)) xs ↔
      ∃ (t : Fin (sig.arity P) → C ⊕ N)
        (hmem : (⟨P, t⟩ : RelAtom sig (C ⊕ N)) ∈ I.facts),
        ∀ i, xs i = I.ofTerm (t i) (I.mem_domain_of_mem_facts hmem i) := Iff.rfl

/-- Interpretation of predicate symbols on `I.ofTerm`-mapped tuples simplifies directly to
membership in `I.facts`. -/
theorem relMap_pred_ofTerm_iff (I : RelInstance sig C N) (P : sig.Pred)
    (t : Fin (sig.arity P) → C ⊕ N) (ht : ∀ i, t i ∈ I.domain) :
    Structure.RelMap (L := relLanguageWithConst sig C) (Sum.inl (RelSym.pred P))
        (fun i ↦ I.ofTerm (t i) (ht i)) ↔
      (⟨P, t⟩ : RelAtom sig (C ⊕ N)) ∈ I.facts := by
  rw [relMap_pred_iff]
  constructor
  · rintro ⟨t', hmem, hxs⟩
    have hteq : t = t' := funext fun i ↦ by
      have hinj : (⟨t i, ht i⟩ : I.domain) = ⟨t' i, I.mem_domain_of_mem_facts hmem i⟩ :=
        I.ofTerm_injective (hxs i)
      exact congrArg Subtype.val hinj
    rwa [hteq]
  · intro hmem
    exact ⟨t, hmem, fun _ ↦ rfl⟩

/-- Interpretation of the domain predicate `top` in `I.Carrier`. -/
@[simp]
theorem relMap_top_iff (I : RelInstance sig C N) (x : Carrier I) :
    Structure.RelMap (L := relLanguageWithConst sig C) (relLanguageWithConst.topRel sig C) ![x] ↔
      x.MemDomain := Iff.rfl

/-- Canonical bijection between `{x : I.Carrier // RelMap top ![x]}` and `I.domain`. -/
@[expose] noncomputable def topEquivDomain (I : RelInstance sig C N) :
    {x : Carrier I //
      Structure.RelMap (L := relLanguageWithConst sig C)
        (relLanguageWithConst.topRel sig C) ![x]} ≃ I.domain where
  toFun x :=
    ⟨Classical.choose ((Carrier.memDomain_iff_exists_ofTerm I x.1).mp x.2),
      Classical.choose ((Classical.choose_spec
        ((Carrier.memDomain_iff_exists_ofTerm I x.1).mp x.2)))⟩
  invFun d :=
    ⟨I.ofTerm d.1 d.2, by
      rw [relMap_top_iff]
      exact (Carrier.memDomain_iff_exists_ofTerm I _).mpr ⟨d.1, d.2, rfl⟩⟩
  left_inv x := by
    ext
    exact Classical.choose_spec
      (Classical.choose_spec ((Carrier.memDomain_iff_exists_ofTerm I x.1).mp x.2))
  right_inv d := by
    have hx := Classical.choose_spec
      (Classical.choose_spec ((Carrier.memDomain_iff_exists_ofTerm I (I.ofTerm d.1 d.2)).mp
        ((Carrier.memDomain_iff_exists_ofTerm I _).mpr ⟨d.1, d.2, rfl⟩)))
    exact I.ofTerm_injective hx

/-- Inverse evaluation of `topEquivDomain` on domain terms. -/
@[simp]
theorem topEquivDomain_symm_apply (I : RelInstance sig C N) (d : I.domain) :
    (I.topEquivDomain.symm d).1 = I.ofTerm d.1 d.2 := rfl

/-- Forward round-trip from `topEquivDomain` via `ofTerm`. -/
@[simp]
theorem ofTerm_topEquivDomain (I : RelInstance sig C N)
    (x : {x : Carrier I //
      Structure.RelMap (L := relLanguageWithConst sig C)
        (relLanguageWithConst.topRel sig C) ![x]}) :
    I.ofTerm (I.topEquivDomain x).1 (I.topEquivDomain x).2 = x.1 :=
  Classical.choose_spec
    (Classical.choose_spec ((Carrier.memDomain_iff_exists_ofTerm I x.1).mp x.2))

private theorem Iso.ofTerm_map_aux {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (e : Iso I J) (t : C ⊕ N₁) (ht : t ∈ I.domain) :
    (match I.ofTerm t ht with
      | .const c => .const c
      | .null n hn => J.ofTerm (e.toEquiv ⟨.inr n, hn⟩).1 (e.toEquiv ⟨.inr n, hn⟩).2
      | .base => .base) =
      J.ofTerm (e.toEquiv ⟨t, ht⟩).1 (e.toEquiv ⟨t, ht⟩).2 := by
  cases t with
  | inl c =>
    have hc : (e.toEquiv ⟨.inl c, ht⟩).1 = .inl c := e.map_const c ht
    rw [ofTerm_inl]
    dsimp only
    rcases heq : e.toEquiv ⟨.inl c, ht⟩ with ⟨t', ht'⟩
    have htc : t' = .inl c := by rw [heq] at hc; exact hc
    subst htc
    rfl
  | inr n => rfl

/-- Any isomorphism `e : Iso I J` between relational instances induces an `L`-structure
equivalence `I.Carrier ≃[relLanguageWithConst sig C] J.Carrier`. -/
@[expose] def Iso.toLanguageEquiv {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (e : Iso I J) :
    Carrier I ≃[relLanguageWithConst sig C] Carrier J where
  toFun
    | .const c => .const c
    | .null n hn => J.ofTerm (e.toEquiv ⟨.inr n, hn⟩).1 (e.toEquiv ⟨.inr n, hn⟩).2
    | .base => .base
  invFun
    | .const c => .const c
    | .null n hn =>
      I.ofTerm (e.symm.toEquiv ⟨.inr n, hn⟩).1 (e.symm.toEquiv ⟨.inr n, hn⟩).2
    | .base => .base
  left_inv x := by
    cases x with
    | const c => rfl
    | null n hn =>
      dsimp only
      rw [Iso.ofTerm_map_aux e.symm]
      change I.ofTerm (e.toEquiv.symm (e.toEquiv ⟨.inr n, hn⟩)).1 _ = _
      simp
    | base => rfl
  right_inv y := by
    cases y with
    | const c => rfl
    | null n hn =>
      dsimp only
      rw [Iso.ofTerm_map_aux e]
      change J.ofTerm (e.toEquiv (e.toEquiv.symm ⟨.inr n, hn⟩)).1 _ = _
      simp
    | base => rfl
  map_fun' {n} f xs := by
    cases n with
    | zero =>
      rcases f with f | c
      · exact Empty.elim f
      · rfl
    | succ k =>
      rcases f with f | c
      · exact Empty.elim f
      · exact isEmptyElim c
  map_rel' {n} r xs := by
    rcases r with r | r
    · cases r with
      | top =>
        change Carrier.MemDomain J (match xs 0 with
          | .const c => .const c
          | .null n hn => J.ofTerm (e.toEquiv ⟨.inr n, hn⟩).1 (e.toEquiv ⟨.inr n, hn⟩).2
          | .base => .base) ↔ Carrier.MemDomain I (xs 0)
        cases h0 : xs 0 with
        | const c =>
          simp only [Carrier.memDomain_const]
          exact (e.mem_domain_inl_iff c).symm
        | null n hn =>
          simp only [Carrier.memDomain_null, iff_true]
          exact (Carrier.memDomain_iff_exists_ofTerm J _).mpr ⟨_, _, rfl⟩
        | base => simp
      | pred P =>
        simp only [relMap_pred_iff]
        constructor
        · rintro ⟨t', hmem', hxs⟩
          let t : Fin (sig.arity P) → C ⊕ N₁ := fun i ↦
            (e.symm.toEquiv ⟨t' i, J.mem_domain_of_mem_facts hmem' i⟩).1
          have hmem : (⟨P, t⟩ : RelAtom sig (C ⊕ N₁)) ∈ I.facts :=
            (e.symm.map_fact_iff (J.mem_domain_of_mem_facts hmem')).mp hmem'
          refine ⟨t, hmem, fun i ↦ ?_⟩
          have hi := hxs i
          dsimp only [Function.comp_apply] at hi
          have hback := congrArg (fun y : Carrier J ↦ (match y with
            | Carrier.const c => Carrier.const c
            | Carrier.null n hn =>
              I.ofTerm (e.symm.toEquiv ⟨.inr n, hn⟩).1 (e.symm.toEquiv ⟨.inr n, hn⟩).2
            | Carrier.base => Carrier.base : Carrier I)) hi
          have hleft : (match (match xs i with
              | Carrier.const c => Carrier.const c
              | Carrier.null n hn =>
                J.ofTerm (e.toEquiv ⟨.inr n, hn⟩).1 (e.toEquiv ⟨.inr n, hn⟩).2
              | Carrier.base => Carrier.base) with
            | Carrier.const c => Carrier.const c
            | Carrier.null n hn =>
              I.ofTerm (e.symm.toEquiv ⟨.inr n, hn⟩).1 (e.symm.toEquiv ⟨.inr n, hn⟩).2
            | Carrier.base => Carrier.base : Carrier I) = xs i := by
            cases hxi : xs i with
            | const c => rfl
            | null m hm =>
              dsimp only
              rw [Iso.ofTerm_map_aux e.symm]
              change I.ofTerm (e.toEquiv.symm (e.toEquiv ⟨.inr m, hm⟩)).1 _ = _
              simp
            | base => rfl
          rw [hleft, Iso.ofTerm_map_aux e.symm] at hback
          exact hback
        · rintro ⟨t, hmem, hxs⟩
          let t' : Fin (sig.arity P) → C ⊕ N₂ := fun i ↦
            (e.toEquiv ⟨t i, I.mem_domain_of_mem_facts hmem i⟩).1
          have hmem' : (⟨P, t'⟩ : RelAtom sig (C ⊕ N₂)) ∈ J.facts :=
            (e.map_fact_iff (I.mem_domain_of_mem_facts hmem)).mp hmem
          refine ⟨t', hmem', fun i ↦ ?_⟩
          dsimp only [Function.comp_apply]
          rw [hxs i, Iso.ofTerm_map_aux e]
    · exact Empty.elim r

/-- Satisfaction of a `(relLanguageWithConst sig C)`-formula in an instance `I` via quantifier
relativization to `⊤`. -/
@[expose] def ModelsFormula {α : Type*} (I : RelInstance sig C N)
    (φ : (relLanguageWithConst sig C).Formula α) (v : α → Carrier I) : Prop :=
  Formula.Realize (PaperLib.RelLanguage.BoundedFormula.relativizeTop φ) v

/-- Definitional unfolding of `RelInstance.ModelsFormula`. -/
theorem modelsFormula_def {α : Type*} (I : RelInstance sig C N)
    (φ : (relLanguageWithConst sig C).Formula α) (v : α → Carrier I) :
    I.ModelsFormula φ v =
      Formula.Realize (PaperLib.RelLanguage.BoundedFormula.relativizeTop φ) v := rfl

/-- Characterization of `RelInstance.ModelsFormula`. -/
@[grind =]
theorem modelsFormula_iff {α : Type*} (I : RelInstance sig C N)
    (φ : (relLanguageWithConst sig C).Formula α) (v : α → Carrier I) :
    I.ModelsFormula φ v ↔
      Formula.Realize (PaperLib.RelLanguage.BoundedFormula.relativizeTop φ) v := Iff.rfl

/-- Satisfaction of a `(relLanguageWithConst sig C)`-sentence in an instance `I` via quantifier
relativization to `⊤`. -/
@[expose] def ModelsSentence (I : RelInstance sig C N) (Φ : (relLanguageWithConst sig C).Sentence) :
    Prop :=
  Carrier I ⊨ PaperLib.RelLanguage.Sentence.relativizeTop Φ

/-- Definitional unfolding of `RelInstance.ModelsSentence`. -/
theorem modelsSentence_def (I : RelInstance sig C N)
    (Φ : (relLanguageWithConst sig C).Sentence) :
    I.ModelsSentence Φ =
      (Carrier I ⊨ PaperLib.RelLanguage.Sentence.relativizeTop Φ) := rfl

/-- Characterization of `RelInstance.ModelsSentence`. -/
@[grind =]
theorem modelsSentence_iff (I : RelInstance sig C N)
    (Φ : (relLanguageWithConst sig C).Sentence) :
    I.ModelsSentence Φ ↔
      Carrier I ⊨ PaperLib.RelLanguage.Sentence.relativizeTop Φ := Iff.rfl

/-- Satisfaction of a set of sentences in an instance `I`. -/
@[expose] def ModelsTheory (I : RelInstance sig C N) (T : (relLanguageWithConst sig C).Theory) :
    Prop :=
  ∀ Φ ∈ T, I.ModelsSentence Φ

/-- Definitional unfolding of `RelInstance.ModelsTheory`. -/
theorem modelsTheory_def (I : RelInstance sig C N) (T : (relLanguageWithConst sig C).Theory) :
    I.ModelsTheory T = ∀ Φ ∈ T, I.ModelsSentence Φ := rfl

/-- Characterization of `RelInstance.ModelsTheory`. -/
@[grind =]
theorem modelsTheory_iff (I : RelInstance sig C N) (T : (relLanguageWithConst sig C).Theory) :
    I.ModelsTheory T ↔ ∀ Φ ∈ T, I.ModelsSentence Φ := Iff.rfl

/-- First-order sentence satisfaction on relational instances is preserved and reflected by
isomorphisms. -/
theorem Iso.modelsSentence_iff {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (e : Iso I J) (Φ : (relLanguageWithConst sig C).Sentence) :
    I.ModelsSentence Φ ↔ J.ModelsSentence Φ := by
  simp only [RelInstance.modelsSentence_iff]
  exact StrongHomClass.realize_sentence e.toLanguageEquiv
    (PaperLib.RelLanguage.Sentence.relativizeTop Φ)

/-- Isomorphic relational instances satisfy the same first-order sentences. -/
theorem Isomorphic.modelsSentence_iff {I : RelInstance sig C N₁} {J : RelInstance sig C N₂}
    (h : I.Isomorphic J) (Φ : (relLanguageWithConst sig C).Sentence) :
    I.ModelsSentence Φ ↔ J.ModelsSentence Φ :=
  let ⟨e⟩ := h
  e.modelsSentence_iff Φ

end RelInstance

/-! ### 5. Model-Theoretic Non-Vacuity Witnesses -/

section Witnesses

/-- The seriality sentence `∀ x, ∃ y, S(x, y)` in `relLanguageWithConst chainSig Empty`. -/
@[expose] def chainSerialSentence : (relLanguageWithConst chainSig Empty).Sentence :=
  BoundedFormula.all (BoundedFormula.ex
    (BoundedFormula.rel (Sum.inl (RelSym.pred ())) ![Term.var (.inr 0), Term.var (.inr 1)]))

/-- Definitional unfolding of `PaperLib.RelModelTheory.chainSerialSentence`. -/
theorem chainSerialSentence_def :
    chainSerialSentence = BoundedFormula.all (BoundedFormula.ex
      (BoundedFormula.rel (Sum.inl (RelSym.pred ()))
        ![Term.var (.inr 0), Term.var (.inr 1)])) := rfl

/-- `chainInstance` satisfies the seriality sentence `∀ x, ∃ y, S(x, y)`. -/
theorem chainInstance_models_serial : chainInstance.ModelsSentence chainSerialSentence := by
  rw [RelInstance.modelsSentence_iff, PaperLib.RelLanguage.Sentence.relativizeTop_def]
  rw [chainSerialSentence, PaperLib.RelLanguage.BoundedFormula.relativizeUnary_all]
  intro x
  simp only [BoundedFormula.Realize]
  intro hxtop
  rw [PaperLib.RelLanguage.BoundedFormula.realize_relativizeUnary_ex]
  have hxdom : x.MemDomain := by
    have hvec :
        (fun i : Fin 1 ↦
          Term.realize (L := relLanguageWithConst chainSig Empty)
            (Sum.elim (default : Empty → chainInstance.Carrier)
              (Fin.snoc (default : Fin 0 → chainInstance.Carrier) x))
            (![Term.var (Sum.inr (Fin.last 0))] i)) = ![x] := by
      funext i
      fin_cases i
      simp [Fin.snoc]
    rw [hvec] at hxtop
    exact (RelInstance.relMap_top_iff chainInstance x).mp hxtop
  obtain ⟨t, ht, hxt⟩ :=
    (RelInstance.Carrier.memDomain_iff_exists_ofTerm chainInstance x).mp hxdom
  rcases t with e | n
  · exact e.elim
  · refine ⟨chainInstance.ofTerm (.inr (n + 1)) (sum_inr_mem_chainInstance_domain (n + 1)), ?_, ?_⟩
    · rw [RelInstance.relMap_top_iff]
      exact (RelInstance.Carrier.memDomain_iff_exists_ofTerm chainInstance _).mpr
        ⟨.inr (n + 1), sum_inr_mem_chainInstance_domain (n + 1), rfl⟩
    · dsimp [PaperLib.RelLanguage.BoundedFormula.relativizeUnary, BoundedFormula.Realize]
      refine ⟨![Sum.inr n, Sum.inr (n + 1)], ⟨n, rfl⟩, ?_⟩
      intro i
      rcases i with ⟨i, hi⟩
      have hi2 : i < 2 := hi
      match i, hi2 with
      | 0, _ => exact hxt.symm
      | 1, _ => rfl

/-- The self-loop existence sentence `∃ x, S(x, x)` in `relLanguageWithConst chainSig Empty`. -/
@[expose] def chainLoopSentence : (relLanguageWithConst chainSig Empty).Sentence :=
  BoundedFormula.ex
    (BoundedFormula.rel (Sum.inl (RelSym.pred ())) ![Term.var (.inr 0), Term.var (.inr 0)])

/-- Definitional unfolding of `PaperLib.RelModelTheory.chainLoopSentence`. -/
theorem chainLoopSentence_def :
    chainLoopSentence = BoundedFormula.ex
      (BoundedFormula.rel (Sum.inl (RelSym.pred ()))
        ![Term.var (.inr 0), Term.var (.inr 0)]) := rfl

/-- `chainInstance` does not satisfy `∃ x, S(x, x)` (it is loopless). -/
theorem chainInstance_not_models_loop : ¬ chainInstance.ModelsSentence chainLoopSentence := by
  rw [RelInstance.modelsSentence_iff, PaperLib.RelLanguage.Sentence.relativizeTop_def,
    Sentence.Realize, Formula.Realize]
  change ¬ (PaperLib.RelLanguage.BoundedFormula.relativizeUnary
      (relLanguageWithConst.topRel chainSig Empty)
      (BoundedFormula.ex (BoundedFormula.rel (Sum.inl (RelSym.pred ()))
        ![Term.var (.inr 0), Term.var (.inr 0)]))).Realize
      (default : Empty → chainInstance.Carrier) (default : Fin 0 → chainInstance.Carrier)
  rw [PaperLib.RelLanguage.BoundedFormula.realize_relativizeUnary_ex]
  rintro ⟨x, _, hrel⟩
  dsimp [PaperLib.RelLanguage.BoundedFormula.relativizeUnary, BoundedFormula.Realize]
    at hrel
  rcases hrel with ⟨t, ⟨n, hmem⟩, hxs⟩
  have ht : t = ![Sum.inr n, Sum.inr (n + 1)] := eq_of_heq (RelAtom.ext_iff.mp hmem).2
  subst ht
  have h0 : x = chainInstance.ofTerm (Sum.inr n) (sum_inr_mem_chainInstance_domain n) := by
    have := hxs ⟨0, by rw [chainSig_arity]; omega⟩
    simpa [Fin.snoc] using this
  have h1 : x = chainInstance.ofTerm (Sum.inr (n + 1))
      (sum_inr_mem_chainInstance_domain (n + 1)) := by
    have := hxs ⟨1, by rw [chainSig_arity]; omega⟩
    simpa [Fin.snoc] using this
  have hsum : (Sum.inr n : Empty ⊕ ℕ) = Sum.inr (n + 1) := by
    have hinj : (⟨Sum.inr n, sum_inr_mem_chainInstance_domain n⟩ : chainInstance.domain) =
        ⟨Sum.inr (n + 1), sum_inr_mem_chainInstance_domain (n + 1)⟩ :=
      chainInstance.ofTerm_injective (h0.symm.trans h1)
    exact congrArg Subtype.val hinj
  have hne : n = n + 1 := Sum.inr.inj hsum
  omega

end Witnesses

end PaperLib.RelModelTheory
