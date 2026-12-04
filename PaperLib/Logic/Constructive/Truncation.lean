module

public import Mathlib.Data.Quot

import Mathlib.Data.Nat.Find

/-!
# Universe-Polymorphic Constructive Propositions, Propositional Truncation, and Taboos

This module provides a constructive universe-polymorphic propositional universe `Constructive.HProp`
(`Subsingleton` types in `Type u`) built on Mathlib's `Trunc` (`Quot (fun _ _ ↦ True)`), together
with intuitionistic connectives (`∧ʰ`, `∨ʰ`, `→ʰ`, `¬ʰ`, `∀ʰ`, `∃ʰ`, `↔ʰ`), finite choice for
propositional truncations (`Constructive.finChoiceTrunc`), weak-constancy factoring into sets,
synthetic decidability and semidecidability (`Constructive.IsDecidable`,
`Constructive.SemiDecData`, `Constructive.IsSemiDec`), and canonical constructive principles
(`Constructive.LPO`, `Constructive.WLPO`, `Constructive.MP`, `Constructive.CountableChoice`).

All definitions and theorems in this module avoid `Classical.choice` and depend only on `propext`
and `Quot.sound` (or no axioms at all).

## Main declarations

- `Constructive.HProp`: universe-polymorphic propositions (`Type u` paired with `Subsingleton`).
- `Constructive.HProp.ofProp`, `Constructive.HProp.hUnit`, `Constructive.HProp.hEmpty`,
  `Constructive.HProp.hAnd`, `Constructive.HProp.hImp`, `Constructive.HProp.hNot`,
  `Constructive.HProp.hOr`, `Constructive.HProp.hForall`, `Constructive.HProp.hExists`,
  `Constructive.HProp.hIff`, `Constructive.HProp.hTrunc`: constructive logical connectives.
- `Constructive.finChoiceTrunc`, `Constructive.truncLiftWeaklyConst`: finite choice for
  propositional truncations and weak-constancy elimination into arbitrary types.
- `Constructive.IsDecidable`, `Constructive.SemiDecData`, `Constructive.IsSemiDec`: synthetic
  decidability and semidecidability predicates.
- `Constructive.LPO`, `Constructive.WLPO`, `Constructive.MP`, `Constructive.CountableChoice`:
  Bishop's Limited Principle of Omniscience, Weak LPO, Markov's Principle, and Countable Choice.
-/

public section

namespace Constructive

universe u v w

/-- A constructive proposition in universe `u`: a type `carrier : Type u` equipped with a
`Subsingleton` proof that it has at most one inhabitant. -/
structure HProp : Type (u + 1) where
  /-- Underlying carrier type. -/
  carrier : Type u
  /-- Proof irrelevance witness ensuring at most one inhabitant. -/
  isProp : Subsingleton carrier

/-- Coercion viewing `P : HProp.{u}` as a `Type u`. -/
instance instCoeSortHProp : CoeSort HProp.{u} (Type u) where
  coe P := P.carrier

/-- Every `P : HProp.{u}` is a `Subsingleton`. -/
instance instSubsingletonHPropCoe (P : HProp.{u}) : Subsingleton P := P.isProp

/-- Two proofs of `P : HProp.{u}` are equal. -/
theorem HProp.subsingleton_elim {P : HProp.{u}} (x y : P) : x = y :=
  Subsingleton.elim x y

namespace HProp

/-- Lift a Lean `Prop` into `HProp.{0}` via `PLift`. -/
@[expose] def ofProp (p : Prop) : HProp.{0} :=
  ⟨PLift p, inferInstance⟩

/-- Bridge from `HProp.{u}` to Lean's `Prop` via `Nonempty`. -/
@[expose] def Holds (P : HProp.{u}) : Prop :=
  Nonempty P

/-- Definitional characterization of `HProp.Holds`. -/
theorem holds_def (P : HProp.{u}) : P.Holds = Nonempty P := rfl

/-- Characterization of `(ofProp p).Holds`. -/
@[simp, grind =] theorem ofProp_holds_iff (p : Prop) : (ofProp p).Holds ↔ p :=
  ⟨fun ⟨⟨h⟩⟩ ↦ h, fun h ↦ ⟨⟨h⟩⟩⟩

/-- Introduction helper for `ofProp p`. -/
@[expose] def ofPropIntro {p : Prop} (h : p) : ofProp p := ⟨h⟩

/-- Elimination helper for `ofProp p`. -/
theorem ofPropElim {p : Prop} (h : ofProp p) : p := h.down

/-- Universe-lift a constructive proposition `P : HProp.{u}` to `HProp.{max u v}`. -/
@[expose] def ulift (P : HProp.{u}) : HProp.{max u v} :=
  ⟨ULift.{v, u} P, inferInstance⟩

/-- The true proposition in `HProp.{0}`. -/
@[expose] def hUnit : HProp.{0} :=
  ⟨PUnit, inferInstance⟩

/-- Canonical inhabitant of `hUnit`. -/
@[expose] def hUnitIntro : hUnit := PUnit.unit

/-- The false proposition in `HProp.{0}`. -/
@[expose] def hEmpty : HProp.{0} :=
  ⟨PEmpty, inferInstance⟩

/-- Elimination out of `hEmpty` into any type. -/
@[expose] def hEmptyElim {α : Sort w} (e : hEmpty) : α :=
  PEmpty.elim e

/-- Constructive conjunction `P × Q`. -/
@[expose] def hAnd (P : HProp.{u}) (Q : HProp.{v}) : HProp.{max u v} :=
  ⟨P × Q, inferInstance⟩

/-- Constructive implication `P → Q`. -/
@[expose] def hImp (P : HProp.{u}) (Q : HProp.{v}) : HProp.{max u v} :=
  ⟨P → Q, inferInstance⟩

/-- Constructive negation `P → PEmpty`. -/
@[expose] def hNot (P : HProp.{u}) : HProp.{u} :=
  ⟨P → PEmpty.{u + 1}, inferInstance⟩

/-- Constructive disjunction `Trunc (P ⊕ Q)`. -/
@[expose] def hOr (P : HProp.{u}) (Q : HProp.{v}) : HProp.{max u v} :=
  ⟨Trunc (P ⊕ Q), Trunc.instSubsingletonTrunc⟩

/-- Constructive universal quantification `∀ x : X, P x`. -/
@[expose] def hForall {X : Type u} (P : X → HProp.{v}) : HProp.{max u v} :=
  ⟨∀ x : X, P x, inferInstance⟩

/-- Constructive existential quantification `Trunc (Σ x : X, P x)`. -/
@[expose] def hExists {X : Type u} (P : X → HProp.{v}) : HProp.{max u v} :=
  ⟨Trunc (Σ x : X, P x), Trunc.instSubsingletonTrunc⟩

/-- Constructive logical equivalence `(P → Q) × (Q → P)`. -/
@[expose] def hIff (P : HProp.{u}) (Q : HProp.{v}) : HProp.{max u v} :=
  ⟨(P → Q) × (Q → P), inferInstance⟩

/-- Propositional truncation of an arbitrary type `A : Type u` as an `HProp.{u}`. -/
@[expose] def hTrunc (A : Type u) : HProp.{u} :=
  ⟨Trunc A, Trunc.instSubsingletonTrunc⟩

/-- Scoped conjunction notation on `HProp`. -/
scoped[Constructive] infixr:35 " ∧ʰ " => Constructive.HProp.hAnd
/-- Scoped disjunction notation on `HProp`. -/
scoped[Constructive] infixr:30 " ∨ʰ " => Constructive.HProp.hOr
/-- Scoped implication notation on `HProp`. -/
scoped[Constructive] infixr:25 " →ʰ " => Constructive.HProp.hImp
/-- Scoped logical equivalence notation on `HProp`. -/
scoped[Constructive] infixr:20 " ↔ʰ " => Constructive.HProp.hIff
/-- Scoped negation notation on `HProp`. -/
scoped[Constructive] prefix:40 "¬ʰ " => Constructive.HProp.hNot

/-- Left injection into `P ∨ʰ Q`. -/
@[expose] def hOrInl {P : HProp.{u}} {Q : HProp.{v}} (hp : P) : hOr P Q :=
  Trunc.mk (Sum.inl hp)

/-- Right injection into `P ∨ʰ Q`. -/
@[expose] def hOrInr {P : HProp.{u}} {Q : HProp.{v}} (hq : Q) : hOr P Q :=
  Trunc.mk (Sum.inr hq)

/-- Elimination of `P ∨ʰ Q` into any `HProp` `R`. -/
@[expose] def hOrElim {P : HProp.{u}} {Q : HProp.{v}} {R : HProp.{w}}
    (h : hOr P Q) (hl : P → R) (hr : Q → R) : R :=
  Trunc.lift (fun s ↦ match s with | .inl p => hl p | .inr q => hr q)
    (fun _ _ ↦ Subsingleton.elim _ _) h

/-- Introduction for `hExists P`. -/
@[expose] def hExistsIntro {X : Type u} {P : X → HProp.{v}} (x : X) (hx : P x) :
    hExists P :=
  Trunc.mk ⟨x, hx⟩

/-- Elimination of `hExists P` into any `HProp` `R`. -/
@[expose] def hExistsElim {X : Type u} {P : X → HProp.{v}} {R : HProp.{w}}
    (h : hExists P) (f : ∀ x : X, P x → R) : R :=
  Trunc.lift (fun ⟨x, hx⟩ ↦ f x hx) (fun _ _ ↦ Subsingleton.elim _ _) h

/-- Reflexivity of `↔ʰ`. -/
@[expose] def hIffRefl (P : HProp.{u}) : hIff P P :=
  ⟨id, id⟩

/-- Symmetry of `↔ʰ`. -/
@[expose] def hIffSymm {P : HProp.{u}} {Q : HProp.{v}} (h : hIff P Q) : hIff Q P :=
  ⟨h.2, h.1⟩

/-- Transitivity of `↔ʰ`. -/
@[expose] def hIffTrans {P : HProp.{u}} {Q : HProp.{v}} {R : HProp.{w}}
    (h₁ : hIff P Q) (h₂ : hIff Q R) : hIff P R :=
  ⟨fun p ↦ h₂.1 (h₁.1 p), fun r ↦ h₁.2 (h₂.2 r)⟩

/-- Equivalence of `ofProp p` and `ofProp q` from `p ↔ q`. -/
@[expose] def hIffOfPropIff {p q : Prop} (h : p ↔ q) : hIff (ofProp p) (ofProp q) :=
  ⟨fun hp ↦ ⟨h.mp hp.down⟩, fun hq ↦ ⟨h.mpr hq.down⟩⟩

/-- Forward map of `hIff`. -/
@[expose] def hIffMp {P : HProp.{u}} {Q : HProp.{v}} (h : hIff P Q) : P → Q := h.1

/-- Backward map of `hIff`. -/
@[expose] def hIffMpr {P : HProp.{u}} {Q : HProp.{v}} (h : hIff P Q) : Q → P := h.2

/-- Congruence of `hAnd` under `hIff`. -/
@[expose] def hAndCongr {P₁ P₂ Q₁ Q₂ : HProp.{u}}
    (hp : hIff P₁ P₂) (hq : hIff Q₁ Q₂) : hIff (hAnd P₁ Q₁) (hAnd P₂ Q₂) :=
  ⟨fun ⟨a, b⟩ ↦ ⟨hp.1 a, hq.1 b⟩, fun ⟨a, b⟩ ↦ ⟨hp.2 a, hq.2 b⟩⟩

/-- Congruence of `hOr` under `hIff`. -/
@[expose] def hOrCongr {P₁ P₂ Q₁ Q₂ : HProp.{u}}
    (hp : hIff P₁ P₂) (hq : hIff Q₁ Q₂) : hIff (hOr P₁ Q₁) (hOr P₂ Q₂) :=
  ⟨fun h ↦ hOrElim h (fun p ↦ hOrInl (hp.1 p)) (fun q ↦ hOrInr (hq.1 q)),
   fun h ↦ hOrElim h (fun p ↦ hOrInl (hp.2 p)) (fun q ↦ hOrInr (hq.2 q))⟩

/-- Congruence of `hNot` under `hIff`. -/
@[expose] def hNotCongr {P₁ P₂ : HProp.{u}} (hp : hIff P₁ P₂) :
    hIff (hNot P₁) (hNot P₂) :=
  ⟨fun hn p₂ ↦ hn (hp.2 p₂), fun hn p₁ ↦ hn (hp.1 p₁)⟩

/-- Congruence of `hForall` under pointwise `hIff`. -/
@[expose] def hForallCongr {X : Type u} {P Q : X → HProp.{v}}
    (h : ∀ x, hIff (P x) (Q x)) : hIff (hForall P) (hForall Q) :=
  ⟨fun hp x ↦ (h x).1 (hp x), fun hq x ↦ (h x).2 (hq x)⟩

/-- Congruence of `hExists` under pointwise `hIff`. -/
@[expose] def hExistsCongr {X : Type u} {P Q : X → HProp.{v}}
    (h : ∀ x, hIff (P x) (Q x)) : hIff (hExists P) (hExists Q) :=
  ⟨fun he ↦ hExistsElim he (fun x px ↦ hExistsIntro x ((h x).1 px)),
   fun he ↦ hExistsElim he (fun x qx ↦ hExistsIntro x ((h x).2 qx))⟩

/-- Bridge from `hIff (ofProp p) (ofProp q)` to `p ↔ q`. -/
theorem hIff_ofProp_iff {p q : Prop} : (hIff (ofProp p) (ofProp q)).Holds ↔ (p ↔ q) :=
  ⟨fun ⟨⟨f, g⟩⟩ ↦ ⟨fun hp ↦ (f ⟨hp⟩).down, fun hq ↦ (g ⟨hq⟩).down⟩,
   fun h ↦ ⟨hIffOfPropIff h⟩⟩

/-- Elimination of `hTrunc A` into an `HProp` `R`. -/
@[expose] def hTruncElim {A : Type u} {R : HProp.{v}} (h : hTrunc A) (f : A → R) : R :=
  Trunc.lift f (fun _ _ ↦ Subsingleton.elim _ _) h

/-- Universe equivalence for `hNot`: `PEmpty.{u + 1}` and `PEmpty.{v + 1}` give equivalent
negations. -/
@[expose] def hNotElim {P : HProp.{u}} {α : Sort w} (hn : hNot P) (hp : P) : α :=
  PEmpty.elim (hn hp)

end HProp

open scoped Constructive

/-- A function `f : A → B` is *weakly constant* if `f a = f b` for all `a, b : A`. -/
@[expose] def WeaklyConstant {A : Type u} {B : Type v} (f : A → B) : Prop :=
  ∀ a b : A, f a = f b

/-- Every weakly constant function `f : A → B` factors uniquely through `Trunc A`. -/
@[expose] def truncLiftWeaklyConst {A : Type u} {B : Type v} (f : A → B)
    (hf : WeaklyConstant f) : Trunc A → B :=
  Trunc.lift f hf

/-- Computation rule for `truncLiftWeaklyConst` on `Trunc.mk a`. -/
@[simp, grind =] theorem truncLiftWeaklyConst_mk {A : Type u} {B : Type v} (f : A → B)
    (hf : WeaklyConstant f) (a : A) : truncLiftWeaklyConst f hf (Trunc.mk a) = f a := rfl

/-- On any `Trunc A`, `truncLiftWeaklyConst f hf q` equals `f a` for every `a : A`. -/
theorem truncLiftWeaklyConst_eq {A : Type u} {B : Type v} (f : A → B)
    (hf : WeaklyConstant f) (q : Trunc A) (a : A) :
    truncLiftWeaklyConst f hf q = f a := by
  have hq : q = Trunc.mk a := Trunc.eq q (Trunc.mk a)
  rw [hq, truncLiftWeaklyConst_mk]

/-- Binary propositional truncation product `(Trunc A × Trunc B) → Trunc (A × B)`. -/
@[expose] def truncProd {A : Type u} {B : Type v} (qa : Trunc A) (qb : Trunc B) :
    Trunc (A × B) :=
  Trunc.bind qa fun a ↦ Trunc.map (fun b ↦ (a, b)) qb

/-- Finite choice for propositional truncation over `Fin n`:
`(∀ i : Fin n, Trunc (A i)) → Trunc (∀ i : Fin n, A i)`, proved constructively without
`Classical.choice`. -/
@[expose] def finChoiceTrunc : ∀ {n : ℕ} {A : Fin n → Type u},
    (∀ i : Fin n, Trunc (A i)) → Trunc (∀ i : Fin n, A i)
  | 0, _, _ => Trunc.mk fun i ↦ Fin.elim0 i
  | n + 1, A, h =>
    Trunc.bind (finChoiceTrunc fun i : Fin n ↦ h i.castSucc) fun rest ↦
      Trunc.map (fun last (i : Fin (n + 1)) ↦
        if hi : i.val < n then
          cast (congrArg A (Fin.ext rfl)) (rest ⟨i.val, hi⟩)
        else
          cast (congrArg A (Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega))) last)
        (h (Fin.last n))

/-- Reduction of `finChoiceTrunc` at `0`. -/
@[simp] theorem finChoiceTrunc_zero {A : Fin 0 → Type u}
    (h : ∀ i : Fin 0, Trunc (A i)) :
    finChoiceTrunc (A := A) h = Trunc.mk (fun i ↦ Fin.elim0 i) :=
  Trunc.eq _ _

/-- Constructive decidability of `P : HProp.{u}`: `P ∨ʰ ¬ʰ P`. -/
@[expose] def IsDecidable (P : HProp.{u}) : HProp.{u} :=
  P ∨ʰ ¬ʰ P

/-- Definitional unfolding of `IsDecidable`. -/
theorem isDecidable_def (P : HProp.{u}) : IsDecidable P = (P ∨ʰ ¬ʰ P) := rfl

/-- Constructive semidecidability witness data for `P : HProp.{u}`: a binary sequence
`s : ℕ → Bool` such that `P ↔ʰ ∃ʰ i, s i = true`. -/
@[expose] def SemiDecData (P : HProp.{u}) : Type u :=
  Σ s : ℕ → Bool, P ↔ʰ HProp.hExists (fun i : ℕ ↦ HProp.ofProp (s i = true))

/-- Constructive semidecidability of `P : HProp.{u}`: the propositional truncation of
`SemiDecData P`. -/
@[expose] def IsSemiDec (P : HProp.{u}) : HProp.{u} :=
  HProp.hTrunc (SemiDecData P)

/-- Definitional unfolding of `IsSemiDec`. -/
theorem isSemiDec_def (P : HProp.{u}) : IsSemiDec P = HProp.hTrunc (SemiDecData P) := rfl

/-- Bishop's Limited Principle of Omniscience (`LPO`): every binary sequence either contains `true`
or is constantly `false`. -/
@[expose] def LPO : HProp.{0} :=
  HProp.hForall fun s : ℕ → Bool ↦
    HProp.hExists (fun i : ℕ ↦ HProp.ofProp (s i = true)) ∨ʰ
      HProp.hForall (fun i : ℕ ↦ HProp.ofProp (s i = false))

/-- Weak Limited Principle of Omniscience (`WLPO`): for every binary sequence `s`, it is decidable
whether `s` is constantly `false`. -/
@[expose] def WLPO : HProp.{0} :=
  HProp.hForall fun s : ℕ → Bool ↦
    IsDecidable (HProp.hForall fun i : ℕ ↦ HProp.ofProp (s i = false))

/-- Markov's Principle (`MP`): if a binary sequence is not constantly `false`, then it contains
`true`. -/
@[expose] def MP : HProp.{0} :=
  HProp.hForall fun s : ℕ → Bool ↦
    ¬ʰ (HProp.hForall fun i : ℕ ↦ HProp.ofProp (s i = false)) →ʰ
      HProp.hExists (fun i : ℕ ↦ HProp.ofProp (s i = true))

/-- Countable Choice at universe `u`: `∀ B : ℕ → Type u, (∀ n, Trunc (B n)) → Trunc (∀ n, B n)`. -/
@[expose] def CountableChoice : HProp.{u + 1} :=
  ⟨∀ (B : ℕ → Type u), (∀ n, Trunc (B n)) → Trunc (∀ n, B n), inferInstance⟩

/-- Universe lowering for `CountableChoice`: `CountableChoice.{max u v}` implies
`CountableChoice.{u}`. -/
def CountableChoice.down (hCC : CountableChoice.{max u v}) : CountableChoice.{u} :=
  fun B h ↦
    Trunc.map (fun g n ↦ (g n).down)
      (hCC (fun n ↦ ULift.{v, u} (B n)) fun n ↦ Trunc.map ULift.up (h n))

/-- Every constructively decidable proposition `P` is semidecidable. -/
def IsDecidable.toIsSemiDec {P : HProp.{u}} (hd : IsDecidable P) : IsSemiDec P :=
  HProp.hOrElim hd
    (fun hp ↦ Trunc.mk ⟨fun _ ↦ true,
      ⟨fun _ ↦ HProp.hExistsIntro 0 ⟨rfl⟩, fun _ ↦ hp⟩⟩)
    (fun hnp ↦ Trunc.mk ⟨fun _ ↦ false,
      ⟨fun hp ↦ HProp.hNotElim hnp hp,
       fun he ↦ HProp.hExistsElim (R := P) he fun _ hi ↦ by cases hi.down⟩⟩)

/-- `LPO` holds if and only if every semidecidable proposition in universe `0` is decidable. -/
def lpoIffForallIsSemiDecIsDecidable :
    LPO ↔ʰ HProp.hForall (fun P : HProp.{0} ↦ IsSemiDec P →ʰ IsDecidable P) := by
  refine ⟨fun hLPO P hP ↦ ?_, fun hAll s ↦ ?_⟩
  · refine HProp.hTruncElim hP fun ⟨s, hs⟩ ↦ ?_
    refine HProp.hOrElim (hLPO s)
      (fun hex ↦ HProp.hOrInl (hs.2 hex))
      (fun hfalse ↦ HProp.hOrInr fun hp ↦ ?_)
    exact HProp.hExistsElim (R := HProp.hEmpty) (hs.1 hp) fun i hi ↦
      False.elim (Bool.false_ne_true (by simpa [(hfalse i).down] using hi.down))
  · let P : HProp.{0} := HProp.hExists (fun i : ℕ ↦ HProp.ofProp (s i = true))
    have hsemi : IsSemiDec P := Trunc.mk ⟨s, HProp.hIffRefl P⟩
    refine HProp.hOrElim (hAll P hsemi)
      (fun hp ↦ HProp.hOrInl hp)
      (fun hnp ↦ HProp.hOrInr fun i ↦ ?_)
    refine ⟨?_⟩
    cases hsi : s i with
    | false => rfl
    | true => exact False.elim (PEmpty.elim (hnp (HProp.hExistsIntro i ⟨hsi⟩)))

/-- Under Markov's principle `MP`, if both `P` and `¬ʰ P` are semidecidable, then `P` is
decidable. -/
def mpSemidecNotSemidecToDecidable (hMP : MP) {P : HProp.{u}}
    (hP : IsSemiDec P) (hnP : IsSemiDec (¬ʰ P)) : IsDecidable P := by
  refine HProp.hTruncElim hP fun ⟨s, hs⟩ ↦ ?_
  refine HProp.hTruncElim hnP fun ⟨s', hs'⟩ ↦ ?_
  let t : ℕ → Bool := fun n ↦ if n % 2 = 0 then s (n / 2) else s' (n / 2)
  have hnotfalse : ¬ʰ HProp.hForall (fun j : ℕ ↦ HProp.ofProp (t j = false)) := by
    intro hfalse
    have hsf : ∀ i, s i = false := fun i ↦ by
      have h := (hfalse (2 * i)).down
      have hmod : (2 * i) % 2 = 0 := by omega
      have hdiv : (2 * i) / 2 = i := by omega
      simpa [t, hmod, hdiv] using h
    have hs'f : ∀ i, s' i = false := fun i ↦ by
      have h := (hfalse (2 * i + 1)).down
      have hmod : (2 * i + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * i + 1) / 2 = i := by omega
      simpa [t, hmod, hdiv] using h
    have hnP_holds : ¬ʰ P := fun hp ↦
      HProp.hExistsElim (R := ⟨PEmpty.{u + 1}, inferInstance⟩) (hs.1 hp) fun i hi ↦
        False.elim (Bool.false_ne_true (by simpa [hsf i] using hi.down))
    exact PEmpty.elim (HProp.hExistsElim (R := ⟨PEmpty.{u + 1}, inferInstance⟩)
      (hs'.1 hnP_holds) fun i hi ↦
        False.elim (Bool.false_ne_true (by simpa [hs'f i] using hi.down)))
  refine HProp.hExistsElim (hMP t hnotfalse) fun j hj ↦ ?_
  if hmod : j % 2 = 0 then
    have hsi : s (j / 2) = true := by simpa [t, hmod] using hj.down
    exact HProp.hOrInl (hs.2 (HProp.hExistsIntro (j / 2) ⟨hsi⟩))
  else
    have hs'i : s' (j / 2) = true := by simpa [t, hmod] using hj.down
    exact HProp.hOrInr (hs'.2 (HProp.hExistsIntro (j / 2) ⟨hs'i⟩))

/-- Non-vacuity witness: `hUnit` is constructively decidable. -/
theorem isDecidable_hUnit : Nonempty (IsDecidable HProp.hUnit) :=
  ⟨HProp.hOrInl HProp.hUnitIntro⟩

/-- Non-vacuity witness: `hEmpty` is constructively decidable. -/
theorem isDecidable_hEmpty : Nonempty (IsDecidable HProp.hEmpty) :=
  ⟨HProp.hOrInr fun e ↦ PEmpty.elim e⟩

/-- Non-vacuity witness: bounded decidable existential `(k = k)` is semidecidable. -/
theorem isSemiDec_nat_eq (k : ℕ) :
    Nonempty (IsSemiDec (HProp.ofProp (k = k))) :=
  ⟨Trunc.mk ⟨fun _ ↦ true, ⟨fun _ ↦ HProp.hExistsIntro 0 ⟨rfl⟩, fun _ ↦ ⟨rfl⟩⟩⟩⟩

/-- Constructive bridge for natural numbers: `∃ i : ℕ, s i = true` in `Prop` produces a
truncated witness `HExists (fun i ↦ ofProp (s i = true))` without `Classical.choice`, via
well-founded minimization (`Nat.find`). -/
def hExistsOfExistsBoolEqTrue (s : ℕ → Bool)
    (h : ∃ i : ℕ, s i = true) :
    HProp.hExists (fun i : ℕ ↦ HProp.ofProp (s i = true)) :=
  let i : ℕ := Nat.find h
  have hi : s i = true := Nat.find_spec h
  HProp.hExistsIntro i ⟨hi⟩

/-- Equivalence between `HProp.ofProp (∃ i, s i = true)` and `HExists (fun i ↦ ofProp (s i = true))`
without `Classical.choice`. -/
def ofPropExistsBoolIffHExists (s : ℕ → Bool) :
    HProp.ofProp (∃ i : ℕ, s i = true) ↔ʰ
      HProp.hExists (fun i : ℕ ↦ HProp.ofProp (s i = true)) :=
  ⟨fun h ↦ hExistsOfExistsBoolEqTrue s h.down,
   fun h ↦ ⟨Trunc.lift (fun ⟨i, hi⟩ ↦ ⟨i, hi.down⟩) (fun _ _ ↦ rfl) h⟩⟩

end Constructive
