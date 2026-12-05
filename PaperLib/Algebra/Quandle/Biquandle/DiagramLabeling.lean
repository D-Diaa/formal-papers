module

public import PaperLib.Algebra.Quandle.Biquandle.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Oriented Link Diagram Labelings, the Fundamental Biquandle, and Reidemeister Invariance

This module develops oriented link diagrams, semiarc $X$-labelings, the biquandle counting
invariant $\Phi_X^{\mathbb{Z}}(D)$, the fundamental biquandle $\mathcal{B}(D)$ with its universal
bijection $\mathrm{Hom}_{\mathrm{BQ}}(\mathcal{B}(D), X) \simeq \mathcal{L}(D, X)$, local and
global oriented Reidemeister bijections, Reidemeister invariance of the counting invariant, and
component-parity counting formulas for the two-element biquandles $X_1$ and $X_2$.

## Main declarations

- `PaperLib.Biquandle.CrossingIncidence`, `PaperLib.Biquandle.CrossingIncidence.IsLocallyValid`,
  `PaperLib.Biquandle.CrossingIncidence.isLocallyValid_iff`,
  `PaperLib.Biquandle.CrossingIncidence.isLocallyValid_pos_iff`,
  `PaperLib.Biquandle.CrossingIncidence.isLocallyValid_neg_iff`: crossing semiarc incidences and
  local biquandle labeling validity.
- `PaperLib.Biquandle.OrientedDiagram`, `PaperLib.Biquandle.OrientedDiagram.IsSemiarcLabeling`,
  `PaperLib.Biquandle.OrientedDiagram.SemiarcLabeling`, `PaperLib.Biquandle.countingInvariant`,
  `PaperLib.Biquandle.countingInvariant_def`: oriented link diagrams, semiarc $X$-labelings, and
  the biquandle counting invariant.
- `PaperLib.Biquandle.FundamentalBiquandle`,
  `PaperLib.Biquandle.FundamentalBiquandle.instBiquandle`,
  `PaperLib.Biquandle.FundamentalBiquandle.gen`,
  `PaperLib.Biquandle.FundamentalBiquandle.gen_isSemiarcLabeling`,
  `PaperLib.Biquandle.biquandleHomEquivSemiarcLabeling`: the fundamental biquandle
  $\mathcal{B}(D)$ of an oriented diagram and its universal property.
- `PaperLib.Biquandle.reidemeister1RightPosEquiv`, `PaperLib.Biquandle.reidemeister1RightNegEquiv`,
  `PaperLib.Biquandle.reidemeister1LeftPosEquiv`, `PaperLib.Biquandle.reidemeister1LeftNegEquiv`,
  `PaperLib.Biquandle.reidemeister2ParPosNegEquiv`,
  `PaperLib.Biquandle.reidemeister2ParNegPosEquiv`,
  `PaperLib.Biquandle.reidemeister2AntiPosNegEquiv`,
  `PaperLib.Biquandle.reidemeister2AntiNegPosEquiv`, `PaperLib.Biquandle.reidemeister3PosEquiv`:
  local Reidemeister I, II, and III labeling bijections.
- `PaperLib.Biquandle.DiagramIso`, `PaperLib.Biquandle.ReidemeisterMove`,
  `PaperLib.Biquandle.IsReidemeisterEquivalent`,
  `PaperLib.Biquandle.ReidemeisterMove.semiarcLabelingEquiv`,
  `PaperLib.Biquandle.countingInvariant_eq_of_isReidemeisterEquivalent`: global Reidemeister moves
  on oriented diagrams and invariance of the counting invariant.
- `PaperLib.Biquandle.IsConsistentComponentLabeling`,
  `PaperLib.Biquandle.ConsistentComponentLabeling`,
  `PaperLib.Biquandle.card_consistentComponentLabeling_twoElemBiquandle₁`,
  `PaperLib.Biquandle.card_consistentComponentLabeling_twoElemBiquandle₂_of_even`,
  `PaperLib.Biquandle.card_consistentComponentLabeling_twoElemBiquandle₂_of_not_even`:
  component-parity counting formulas for $X_1$ and $X_2$.
- `PaperLib.Biquandle.exists_nontrivial_isSemiarcLabeling`,
  `PaperLib.Biquandle.exists_nontrivial_not_isSemiarcLabeling`: positive and negative witnesses on
  `[Nontrivial]` biquandle carriers.
-/

public section

namespace PaperLib.Biquandle

/-! ### Crossing Incidences and Local Biquandle Labeling Validity -/

/-- The local semiarc incidence of a classical crossing in an oriented link diagram with semiarc
type `S`: incoming and outgoing over-semiarcs `overIn`, `overOut`, incoming and outgoing
under-semiarcs `underIn`, `underOut`, and sign `isPositive` (`true` for $+$, `false` for $-$). -/
@[ext]
structure CrossingIncidence (S : Type*) where
  /-- Incoming overcrossing semiarc. -/
  overIn : S
  /-- Outgoing overcrossing semiarc. -/
  overOut : S
  /-- Incoming undercrossing semiarc. -/
  underIn : S
  /-- Outgoing undercrossing semiarc. -/
  underOut : S
  /-- Crossing sign: `true` for a positive crossing, `false` for a negative crossing. -/
  isPositive : Bool
  deriving DecidableEq

namespace CrossingIncidence

variable {S T X : Type*}

/-- Functorial pushforward of a `CrossingIncidence` along a map `g : S → T` on semiarcs. -/
@[expose] def map (g : S → T) (c : CrossingIncidence S) : CrossingIncidence T where
  overIn := g c.overIn
  overOut := g c.overOut
  underIn := g c.underIn
  underOut := g c.underOut
  isPositive := c.isPositive

@[simp, grind =] theorem map_overIn (g : S → T) (c : CrossingIncidence S) :
    (c.map g).overIn = g c.overIn := rfl

@[simp, grind =] theorem map_overOut (g : S → T) (c : CrossingIncidence S) :
    (c.map g).overOut = g c.overOut := rfl

@[simp, grind =] theorem map_underIn (g : S → T) (c : CrossingIncidence S) :
    (c.map g).underIn = g c.underIn := rfl

@[simp, grind =] theorem map_underOut (g : S → T) (c : CrossingIncidence S) :
    (c.map g).underOut = g c.underOut := rfl

@[simp, grind =] theorem map_isPositive (g : S → T) (c : CrossingIncidence S) :
    (c.map g).isPositive = c.isPositive := rfl

@[simp] theorem map_id (c : CrossingIncidence S) : c.map id = c := rfl

@[simp] theorem map_map {U : Type*} (h : T → U) (g : S → T) (c : CrossingIncidence S) :
    (c.map g).map h = c.map (h ∘ g) := rfl

section Biquandle

variable [Biquandle X]

/-- Local validity of a semiarc assignment `f : S → X` at a crossing `c`:
at a positive crossing (`c.isPositive = true`),
$f(\mathrm{overIn}) = f(\mathrm{overOut})_{f(\mathrm{underIn})}$ and
$f(\mathrm{underOut}) = f(\mathrm{underIn})^{f(\mathrm{overOut})}$;
at a negative crossing (`c.isPositive = false`),
$f(\mathrm{overOut}) = f(\mathrm{overIn})_{f(\mathrm{underOut})}$ and
$f(\mathrm{underIn}) = f(\mathrm{underOut})^{f(\mathrm{overIn})}$. -/
@[expose] def IsLocallyValid (c : CrossingIncidence S) (f : S → X) : Prop :=
  if c.isPositive then
    f c.overIn = underAct (f c.overOut) (f c.underIn) ∧
      f c.underOut = overAct (f c.underIn) (f c.overOut)
  else
    f c.overOut = underAct (f c.overIn) (f c.underOut) ∧
      f c.underIn = overAct (f c.underOut) (f c.overIn)

/-- Definitional unfolding of `CrossingIncidence.IsLocallyValid`. -/
theorem isLocallyValid_def (c : CrossingIncidence S) (f : S → X) :
    c.IsLocallyValid f =
      (if c.isPositive then
        f c.overIn = underAct (f c.overOut) (f c.underIn) ∧
          f c.underOut = overAct (f c.underIn) (f c.overOut)
      else
        f c.overOut = underAct (f c.overIn) (f c.underOut) ∧
          f c.underIn = overAct (f c.underOut) (f c.overIn)) := rfl

/-- Characterization of `CrossingIncidence.IsLocallyValid`. -/
@[grind =] theorem isLocallyValid_iff (c : CrossingIncidence S) (f : S → X) :
    c.IsLocallyValid f ↔
      if c.isPositive then
        f c.overIn = underAct (f c.overOut) (f c.underIn) ∧
          f c.underOut = overAct (f c.underIn) (f c.overOut)
      else
        f c.overOut = underAct (f c.overIn) (f c.underOut) ∧
          f c.underIn = overAct (f c.underOut) (f c.overIn) := Iff.rfl

@[grind =] theorem isLocallyValid_pos_iff {c : CrossingIncidence S} (hc : c.isPositive = true)
    (f : S → X) :
    c.IsLocallyValid f ↔
      f c.overIn = underAct (f c.overOut) (f c.underIn) ∧
        f c.underOut = overAct (f c.underIn) (f c.overOut) := by
  simp [IsLocallyValid, hc]

@[grind =] theorem isLocallyValid_neg_iff {c : CrossingIncidence S}
    (hc : c.isPositive = false) (f : S → X) :
    c.IsLocallyValid f ↔
      f c.overOut = underAct (f c.overIn) (f c.underOut) ∧
        f c.underIn = overAct (f c.underOut) (f c.overIn) := by
  simp [IsLocallyValid, hc]

/-- Decidability of `CrossingIncidence.IsLocallyValid` when `X` has decidable equality. -/
instance instDecidableIsLocallyValid [DecidableEq X] (c : CrossingIncidence S) (f : S → X) :
    Decidable (c.IsLocallyValid f) := by
  unfold IsLocallyValid; infer_instance

theorem isLocallyValid_map (g : S → T) (c : CrossingIncidence S) (f : T → X) :
    (c.map g).IsLocallyValid f ↔ c.IsLocallyValid (f ∘ g) := by
  cases h : c.isPositive <;> simp [IsLocallyValid, h, map]

/-- Pushing a locally valid labeling forward along a `BiquandleHom` preserves local validity. -/
theorem IsLocallyValid.comp_hom {Y : Type*} [Biquandle Y] {c : CrossingIncidence S} {f : S → X}
    (hf : c.IsLocallyValid f) (φ : BiquandleHom X Y) :
    c.IsLocallyValid (φ ∘ f) := by
  cases h : c.isPositive
  · obtain ⟨h1, h2⟩ := (isLocallyValid_neg_iff h f).mp hf
    exact (isLocallyValid_neg_iff h (φ ∘ f)).mpr
      ⟨by simp [Function.comp_apply, h1], by simp [Function.comp_apply, h2]⟩
  · obtain ⟨h1, h2⟩ := (isLocallyValid_pos_iff h f).mp hf
    exact (isLocallyValid_pos_iff h (φ ∘ f)).mpr
      ⟨by simp [Function.comp_apply, h1], by simp [Function.comp_apply, h2]⟩

end Biquandle

end CrossingIncidence

/-! ### Oriented Link Diagrams, Semiarc Labelings, and the Counting Invariant -/

/-- An **oriented link diagram** consisting of finite types of semiarcs and classical crossings
together with the crossing-semiarc incidence map. -/
structure OrientedDiagram where
  /-- Finite type of semiarcs of the diagram. -/
  Semiarc : Type
  /-- Finiteness of `Semiarc`. -/
  [fintypeSemiarc : Fintype Semiarc]
  /-- Decidable equality on `Semiarc`. -/
  [decEqSemiarc : DecidableEq Semiarc]
  /-- Finite type of classical crossings of the diagram. -/
  Crossing : Type
  /-- Finiteness of `Crossing`. -/
  [fintypeCrossing : Fintype Crossing]
  /-- Decidable equality on `Crossing`. -/
  [decEqCrossing : DecidableEq Crossing]
  /-- Crossing incidence assigning to each crossing its four incident semiarcs and sign. -/
  inc : Crossing → CrossingIncidence Semiarc

attribute [instance] OrientedDiagram.fintypeSemiarc OrientedDiagram.decEqSemiarc
  OrientedDiagram.fintypeCrossing OrientedDiagram.decEqCrossing

namespace OrientedDiagram

variable (D : OrientedDiagram)

/-- Predicate asserting that `f : D.Semiarc → X` satisfies the local biquandle labeling rules at
every crossing of `D`. -/
@[expose] def IsSemiarcLabeling {X : Type*} [Biquandle X] (f : D.Semiarc → X) : Prop :=
  ∀ c : D.Crossing, (D.inc c).IsLocallyValid f

/-- Definitional unfolding of `OrientedDiagram.IsSemiarcLabeling`. -/
theorem isSemiarcLabeling_def {X : Type*} [Biquandle X] (f : D.Semiarc → X) :
    D.IsSemiarcLabeling f = ∀ c : D.Crossing, (D.inc c).IsLocallyValid f := rfl

/-- Characterization of `OrientedDiagram.IsSemiarcLabeling`. -/
@[grind =] theorem isSemiarcLabeling_iff {X : Type*} [Biquandle X] (f : D.Semiarc → X) :
    D.IsSemiarcLabeling f ↔ ∀ c : D.Crossing, (D.inc c).IsLocallyValid f := Iff.rfl

/-- Decidability of `OrientedDiagram.IsSemiarcLabeling` when `X` has decidable equality. -/
instance instDecidableIsSemiarcLabeling {X : Type*} [Biquandle X] [DecidableEq X]
    (f : D.Semiarc → X) : Decidable (D.IsSemiarcLabeling f) := by
  unfold IsSemiarcLabeling; infer_instance

/-- The type $\mathcal{L}(D, X)$ of semiarc $X$-labelings of an oriented link diagram `D`. -/
@[ext]
structure SemiarcLabeling (X : Type*) [Biquandle X] where
  /-- Underlying semiarc assignment `D.Semiarc → X`. -/
  toFun : D.Semiarc → X
  /-- Proof that `toFun` satisfies local biquandle labeling rules at all crossings of `D`. -/
  isSemiarcLabeling : D.IsSemiarcLabeling toFun

namespace SemiarcLabeling

/-- Equivalence between `D.SemiarcLabeling X` and `{f : D.Semiarc → X // ...}`. -/
@[expose] def subtypeEquiv (D : OrientedDiagram) (X : Type*) [Biquandle X] :
    D.SemiarcLabeling X ≃ {f : D.Semiarc → X // D.IsSemiarcLabeling f} where
  toFun f := ⟨f.toFun, f.isSemiarcLabeling⟩
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section API

variable {D : OrientedDiagram} {X Y : Type*} [Biquandle X] [Biquandle Y]

/-- `FunLike` instance for `OrientedDiagram.SemiarcLabeling`. -/
instance instFunLike : FunLike (D.SemiarcLabeling X) D.Semiarc X where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (f : D.SemiarcLabeling X) : f.toFun = f := rfl

@[simp] theorem coe_mk (f : D.Semiarc → X) (hf : D.IsSemiarcLabeling f) :
    ⇑(mk f hf : D.SemiarcLabeling X) = f := rfl

/-- Decidable equality on `D.SemiarcLabeling X` when `X` has decidable equality. -/
instance instDecidableEq [DecidableEq X] : DecidableEq (D.SemiarcLabeling X) :=
  (subtypeEquiv D X).decidableEq

/-- Finite enumeration of `D.SemiarcLabeling X` when `X` is a finite biquandle. -/
instance instFintype [Fintype X] [DecidableEq X] : Fintype (D.SemiarcLabeling X) :=
  Fintype.ofEquiv {f : D.Semiarc → X // D.IsSemiarcLabeling f} (subtypeEquiv D X).symm

/-- Pushforward of a semiarc labeling along a biquandle homomorphism `φ : BiquandleHom X Y`. -/
@[expose] def mapHom (φ : BiquandleHom X Y) (f : D.SemiarcLabeling X) : D.SemiarcLabeling Y where
  toFun := φ ∘ f
  isSemiarcLabeling c := (f.isSemiarcLabeling c).comp_hom φ

@[simp, grind =] theorem mapHom_apply (φ : BiquandleHom X Y) (f : D.SemiarcLabeling X)
    (s : D.Semiarc) : f.mapHom φ s = φ (f s) := rfl

end API

end SemiarcLabeling

end OrientedDiagram

/-- The **biquandle counting invariant** $\Phi_X^{\mathbb{Z}}(D) = |\mathcal{L}(D, X)|$ of an
oriented link diagram `D` with respect to a finite biquandle `X`. -/
@[expose] def countingInvariant (D : OrientedDiagram) (X : Type*) [Biquandle X] [Fintype X]
    [DecidableEq X] : ℕ :=
  Fintype.card (D.SemiarcLabeling X)

/-- Definitional unfolding of `PaperLib.Biquandle.countingInvariant`. -/
theorem countingInvariant_def (D : OrientedDiagram) (X : Type*) [Biquandle X] [Fintype X]
    [DecidableEq X] :
    countingInvariant D X = Fintype.card (D.SemiarcLabeling X) := rfl

/-! ### The Fundamental Biquandle $\mathcal{B}(D)$ and Its Universal Property -/

namespace FundamentalBiquandle

/-- Free formal biquandle terms on `D.Semiarc` closed under forward operations (`over`, `under`)
and inverse operations (`overInv`, `underInv`, `switchInv₁`, `switchInv₂`). -/
inductive Term (D : OrientedDiagram) : Type
  | var : D.Semiarc → Term D
  | over : Term D → Term D → Term D
  | under : Term D → Term D → Term D
  | overInv : Term D → Term D → Term D
  | underInv : Term D → Term D → Term D
  | switchInv₁ : Term D → Term D → Term D
  | switchInv₂ : Term D → Term D → Term D

namespace Term

/-- Evaluates a formal biquandle term in a biquandle `X` along `f : D.Semiarc → X`. -/
@[expose]
noncomputable def eval {D : OrientedDiagram} {X : Type*} [Biquandle X] (f : D.Semiarc → X) :
    Term D → X
  | var s => f s
  | over t₁ t₂ => overAct (eval f t₁) (eval f t₂)
  | under t₁ t₂ => underAct (eval f t₁) (eval f t₂)
  | overInv t₁ t₂ => (overEquiv (eval f t₂)).symm (eval f t₁)
  | underInv t₁ t₂ => (underEquiv (eval f t₂)).symm (eval f t₁)
  | switchInv₁ t₁ t₂ => ((switchEquiv X).symm (eval f t₁, eval f t₂)).1
  | switchInv₂ t₁ t₂ => ((switchEquiv X).symm (eval f t₁, eval f t₂)).2

@[simp] theorem eval_var {D : OrientedDiagram} {X : Type*} [Biquandle X] (f : D.Semiarc → X)
    (s : D.Semiarc) : eval f (var s) = f s := rfl

@[simp] theorem eval_over {D : OrientedDiagram} {X : Type*} [Biquandle X] (f : D.Semiarc → X)
    (t₁ t₂ : Term D) : eval f (over t₁ t₂) = overAct (eval f t₁) (eval f t₂) := rfl

@[simp] theorem eval_under {D : OrientedDiagram} {X : Type*} [Biquandle X] (f : D.Semiarc → X)
    (t₁ t₂ : Term D) : eval f (under t₁ t₂) = underAct (eval f t₁) (eval f t₂) := rfl

end Term

/-- Congruence on `Term D` generated by the biquandle axioms (i)–(iii), two-sided cancellation
laws for the inverse operations, and the crossing relations of `D`. -/
inductive Rel (D : OrientedDiagram) : Term D → Term D → Prop
  | refl (t : Term D) : Rel D t t
  | symm {t₁ t₂ : Term D} : Rel D t₁ t₂ → Rel D t₂ t₁
  | trans {t₁ t₂ t₃ : Term D} : Rel D t₁ t₂ → Rel D t₂ t₃ → Rel D t₁ t₃
  | congr_over {a₁ a₂ b₁ b₂ : Term D} :
      Rel D a₁ a₂ → Rel D b₁ b₂ → Rel D (.over a₁ b₁) (.over a₂ b₂)
  | congr_under {a₁ a₂ b₁ b₂ : Term D} :
      Rel D a₁ a₂ → Rel D b₁ b₂ → Rel D (.under a₁ b₁) (.under a₂ b₂)
  | congr_overInv {a₁ a₂ b₁ b₂ : Term D} :
      Rel D a₁ a₂ → Rel D b₁ b₂ → Rel D (.overInv a₁ b₁) (.overInv a₂ b₂)
  | congr_underInv {a₁ a₂ b₁ b₂ : Term D} :
      Rel D a₁ a₂ → Rel D b₁ b₂ → Rel D (.underInv a₁ b₁) (.underInv a₂ b₂)
  | congr_switchInv₁ {a₁ a₂ b₁ b₂ : Term D} :
      Rel D a₁ a₂ → Rel D b₁ b₂ →
      Rel D (.switchInv₁ a₁ b₁) (.switchInv₁ a₂ b₂)
  | congr_switchInv₂ {a₁ a₂ b₁ b₂ : Term D} :
      Rel D a₁ a₂ → Rel D b₁ b₂ →
      Rel D (.switchInv₂ a₁ b₁) (.switchInv₂ a₂ b₂)
  | diag (x : Term D) : Rel D (.over x x) (.under x x)
  | over_overInv (x y : Term D) : Rel D (.over (.overInv x y) y) x
  | overInv_over (x y : Term D) : Rel D (.overInv (.over x y) y) x
  | under_underInv (y x : Term D) : Rel D (.under (.underInv y x) x) y
  | underInv_under (y x : Term D) : Rel D (.underInv (.under y x) x) y
  | switch_left₁ (x y : Term D) : Rel D (.switchInv₁ (.under y x) (.over x y)) x
  | switch_left₂ (x y : Term D) : Rel D (.switchInv₂ (.under y x) (.over x y)) y
  | switch_right₁ (u v : Term D) :
      Rel D (.under (.switchInv₂ u v) (.switchInv₁ u v)) u
  | switch_right₂ (u v : Term D) :
      Rel D (.over (.switchInv₁ u v) (.switchInv₂ u v)) v
  | exch_over_over (x y z : Term D) :
      Rel D (.over (.over x y) (.over z y)) (.over (.over x z) (.under y z))
  | exch_over_under (x y z : Term D) :
      Rel D (.under (.over x y) (.over z y)) (.over (.under x z) (.under y z))
  | exch_under_under (x y z : Term D) :
      Rel D (.under (.under x y) (.under z y)) (.under (.under x z) (.over y z))
  | crossing_pos_over {c : D.Crossing} (hc : (D.inc c).isPositive = true) :
      Rel D (.var (D.inc c).overIn) (.under (.var (D.inc c).overOut) (.var (D.inc c).underIn))
  | crossing_pos_under {c : D.Crossing} (hc : (D.inc c).isPositive = true) :
      Rel D (.var (D.inc c).underOut) (.over (.var (D.inc c).underIn) (.var (D.inc c).overOut))
  | crossing_neg_over {c : D.Crossing} (hc : (D.inc c).isPositive = false) :
      Rel D (.var (D.inc c).overOut) (.under (.var (D.inc c).overIn) (.var (D.inc c).underOut))
  | crossing_neg_under {c : D.Crossing} (hc : (D.inc c).isPositive = false) :
      Rel D (.var (D.inc c).underIn) (.over (.var (D.inc c).underOut) (.var (D.inc c).overIn))

/-- Setoid on `Term D` defined by `FundamentalBiquandle.Rel D`. -/
@[expose] def termSetoid (D : OrientedDiagram) : Setoid (Term D) where
  r := Rel D
  iseqv := ⟨Rel.refl, Rel.symm, Rel.trans⟩

/-- Evaluates congruent formal biquandle terms to equal elements along any valid semiarc
labeling. -/
theorem eval_eq_of_rel {D : OrientedDiagram} {X : Type*} [Biquandle X]
    (f : D.SemiarcLabeling X) {t₁ t₂ : Term D} (h : Rel D t₁ t₂) :
    Term.eval f t₁ = Term.eval f t₂ := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congr_over _ _ ih₁ ih₂ => exact congrArg₂ overAct ih₁ ih₂
  | congr_under _ _ ih₁ ih₂ => exact congrArg₂ underAct ih₁ ih₂
  | congr_overInv _ _ ih₁ ih₂ => dsimp [Term.eval]; rw [ih₁, ih₂]
  | congr_underInv _ _ ih₁ ih₂ => dsimp [Term.eval]; rw [ih₁, ih₂]
  | congr_switchInv₁ _ _ ih₁ ih₂ => dsimp [Term.eval]; rw [ih₁, ih₂]
  | congr_switchInv₂ _ _ ih₁ ih₂ => dsimp [Term.eval]; rw [ih₁, ih₂]
  | diag x => exact diag_eq _
  | over_overInv x y => exact overAct_overEquiv_symm _ _
  | overInv_over x y => exact overEquiv_symm_overAct _ _
  | under_underInv y x => exact underAct_underEquiv_symm _ _
  | underInv_under y x => exact underEquiv_symm_underAct _ _
  | switch_left₁ x y => dsimp [Term.eval]; rw [switchEquiv_symm_pair]
  | switch_left₂ x y => dsimp [Term.eval]; rw [switchEquiv_symm_pair]
  | switch_right₁ u v => exact underAct_switchEquiv_symm (_, _)
  | switch_right₂ u v => exact overAct_switchEquiv_symm (_, _)
  | exch_over_over x y z => exact exchange_over_over _ _ _
  | exch_over_under x y z => exact exchange_over_under _ _ _
  | exch_under_under x y z => exact exchange_under_under _ _ _
  | @crossing_pos_over c hc =>
    exact ((CrossingIncidence.isLocallyValid_pos_iff hc f).mp (f.isSemiarcLabeling c)).1
  | @crossing_pos_under c hc =>
    exact ((CrossingIncidence.isLocallyValid_pos_iff hc f).mp (f.isSemiarcLabeling c)).2
  | @crossing_neg_over c hc =>
    exact ((CrossingIncidence.isLocallyValid_neg_iff hc f).mp (f.isSemiarcLabeling c)).1
  | @crossing_neg_under c hc =>
    exact ((CrossingIncidence.isLocallyValid_neg_iff hc f).mp (f.isSemiarcLabeling c)).2

end FundamentalBiquandle

/-- The **fundamental biquandle** $\mathcal{B}(D)$ of an oriented link diagram `D`, constructed as
the quotient of formal biquandle terms on `D.Semiarc` by the biquandle axioms and crossing
relations of `D`. -/
@[expose] def FundamentalBiquandle (D : OrientedDiagram) : Type :=
  Quotient (FundamentalBiquandle.termSetoid D)

namespace FundamentalBiquandle

variable {D : OrientedDiagram}

/-- Canonical quotient map from formal terms `Term D` to `FundamentalBiquandle D`. -/
@[expose] def mkQ (D : OrientedDiagram) (t : Term D) : FundamentalBiquandle D :=
  Quotient.mk (termSetoid D) t

private theorem mkQ_sound {t₁ t₂ : Term D} (h : Rel D t₁ t₂) : mkQ D t₁ = mkQ D t₂ :=
  Quotient.sound (s := termSetoid D) h

/-- Canonical generator map `D.Semiarc → FundamentalBiquandle D`. -/
@[expose] def gen (D : OrientedDiagram) (s : D.Semiarc) : FundamentalBiquandle D :=
  mkQ D (.var s)

/-- Canonical biquandle structure on `FundamentalBiquandle D`. -/
instance instBiquandle (D : OrientedDiagram) : Biquandle (FundamentalBiquandle D) where
  overAct := Quotient.lift₂ (fun a b ↦ mkQ D (.over a b))
    (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (s := termSetoid D) (Rel.congr_over h₁ h₂))
  underAct := Quotient.lift₂ (fun a b ↦ mkQ D (.under a b))
    (fun _ _ _ _ h₁ h₂ ↦ Quotient.sound (s := termSetoid D) (Rel.congr_under h₁ h₂))
  isBiquandle := by
    let lBin (op : Term D → Term D → Term D)
        (hc : ∀ {a₁ a₂ b₁ b₂},
          Rel D a₁ a₂ → Rel D b₁ b₂ → Rel D (op a₁ b₁) (op a₂ b₂)) :
        FundamentalBiquandle D → FundamentalBiquandle D → FundamentalBiquandle D :=
      Quotient.lift₂ (fun a b ↦ mkQ D (op a b))
        (fun _ _ _ _ h₁ h₂ ↦ mkQ_sound (hc h₁ h₂))
    refine ⟨Quotient.ind fun a ↦ mkQ_sound (Rel.diag a), ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · exact fun y ↦ Function.bijective_iff_has_inverse.mpr
        ⟨fun x ↦ lBin Term.overInv Rel.congr_overInv x y,
          fun x ↦ Quotient.ind₂ (fun a b ↦ mkQ_sound (Rel.overInv_over a b)) x y,
          fun x ↦ Quotient.ind₂ (fun a b ↦ mkQ_sound (Rel.over_overInv a b)) x y⟩
    · exact fun x ↦ Function.bijective_iff_has_inverse.mpr
        ⟨fun y ↦ lBin Term.underInv Rel.congr_underInv y x,
          fun y ↦ Quotient.ind₂ (fun b a ↦ mkQ_sound (Rel.underInv_under b a)) y x,
          fun y ↦ Quotient.ind₂ (fun b a ↦ mkQ_sound (Rel.under_underInv b a)) y x⟩
    · refine Function.bijective_iff_has_inverse.mpr
        ⟨fun p ↦ (lBin Term.switchInv₁ Rel.congr_switchInv₁ p.1 p.2,
          lBin Term.switchInv₂ Rel.congr_switchInv₂ p.1 p.2), ?_, ?_⟩
      · rintro ⟨x, y⟩
        exact Quotient.ind₂ (fun a b ↦ Prod.ext (mkQ_sound (Rel.switch_left₁ a b))
          (mkQ_sound (Rel.switch_left₂ a b))) x y
      · rintro ⟨u, v⟩
        exact Quotient.ind₂ (fun a b ↦ Prod.ext (mkQ_sound (Rel.switch_right₁ a b))
          (mkQ_sound (Rel.switch_right₂ a b))) u v
    · intro x y z
      induction x using Quotient.ind with | _ a =>
        exact Quotient.ind₂ (fun b c ↦ mkQ_sound (Rel.exch_over_over a b c)) y z
    · intro x y z
      induction x using Quotient.ind with | _ a =>
        exact Quotient.ind₂ (fun b c ↦ mkQ_sound (Rel.exch_over_under a b c)) y z
    · intro x y z
      induction x using Quotient.ind with | _ a =>
        exact Quotient.ind₂ (fun b c ↦ mkQ_sound (Rel.exch_under_under a b c)) y z

/-- The canonical generator assignment `gen D` is a valid semiarc labeling of `D` in
`FundamentalBiquandle D`. -/
theorem gen_isSemiarcLabeling (D : OrientedDiagram) : D.IsSemiarcLabeling (gen D) := fun c ↦ by
  cases hc : (D.inc c).isPositive
  · exact (CrossingIncidence.isLocallyValid_neg_iff hc (gen D)).mpr
      ⟨mkQ_sound (Rel.crossing_neg_over hc), mkQ_sound (Rel.crossing_neg_under hc)⟩
  · exact (CrossingIncidence.isLocallyValid_pos_iff hc (gen D)).mpr
      ⟨mkQ_sound (Rel.crossing_pos_over hc), mkQ_sound (Rel.crossing_pos_under hc)⟩

/-- Universal semiarc labeling of `D` with values in `FundamentalBiquandle D`. -/
@[expose]
def universalLabeling (D : OrientedDiagram) : D.SemiarcLabeling (FundamentalBiquandle D) :=
  ⟨gen D, gen_isSemiarcLabeling D⟩

@[simp, grind =] theorem universalLabeling_apply (D : OrientedDiagram) (s : D.Semiarc) :
    universalLabeling D s = gen D s := rfl

/-- Descends a semiarc $X$-labeling `f : D.SemiarcLabeling X` to a biquandle homomorphism
`FundamentalBiquandle D → X`. -/
@[expose] noncomputable def lift {X : Type*} [Biquandle X] (f : D.SemiarcLabeling X) :
    BiquandleHom (FundamentalBiquandle D) X where
  toFun := Quotient.lift (Term.eval f) (fun _ _ h ↦ eval_eq_of_rel f h)
  map_overAct' x y := Quotient.ind₂ (fun _ _ ↦ rfl) x y
  map_underAct' x y := Quotient.ind₂ (fun _ _ ↦ rfl) x y

@[simp, grind =] theorem lift_gen {X : Type*} [Biquandle X] (f : D.SemiarcLabeling X)
    (s : D.Semiarc) : lift f (gen D s) = f s := rfl

private theorem mkQ_switchInv (t₁ t₂ : Term D) :
    (mkQ D (.switchInv₁ t₁ t₂), mkQ D (.switchInv₂ t₁ t₂)) =
      (switchEquiv (FundamentalBiquandle D)).symm (mkQ D t₁, mkQ D t₂) := by
  apply (switchEquiv (FundamentalBiquandle D)).injective
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (mkQ_sound (Rel.switch_right₁ t₁ t₂))
    (mkQ_sound (Rel.switch_right₂ t₁ t₂))

private theorem hom_eq_eval {X : Type*} [Biquandle X] (φ : BiquandleHom (FundamentalBiquandle D) X)
    (t : Term D) :
    φ (mkQ D t) = Term.eval ((universalLabeling D).mapHom φ) t := by
  induction t with
  | var _ => rfl
  | over t₁ t₂ ih₁ ih₂ =>
    change φ (overAct (mkQ D t₁) (mkQ D t₂)) = _; simp [ih₁, ih₂]
  | under t₁ t₂ ih₁ ih₂ =>
    change φ (underAct (mkQ D t₁) (mkQ D t₂)) = _; simp [ih₁, ih₂]
  | overInv t₁ t₂ ih₁ ih₂ =>
    have hq : mkQ D (.overInv t₁ t₂) = (overEquiv (mkQ D t₂)).symm (mkQ D t₁) := by
      apply (overEquiv (mkQ D t₂)).injective
      rw [Equiv.apply_symm_apply]; exact mkQ_sound (Rel.over_overInv t₁ t₂)
    rw [hq, φ.map_overEquiv_symm, ih₁, ih₂]; rfl
  | underInv t₁ t₂ ih₁ ih₂ =>
    have hq : mkQ D (.underInv t₁ t₂) = (underEquiv (mkQ D t₂)).symm (mkQ D t₁) := by
      apply (underEquiv (mkQ D t₂)).injective
      rw [Equiv.apply_symm_apply]; exact mkQ_sound (Rel.under_underInv t₁ t₂)
    rw [hq, φ.map_underEquiv_symm, ih₁, ih₂]; rfl
  | switchInv₁ t₁ t₂ ih₁ ih₂ =>
    have h1 := congrArg Prod.fst (φ.map_switchEquiv_symm (mkQ D t₁, mkQ D t₂))
    rw [← mkQ_switchInv t₁ t₂] at h1; dsimp only at h1; rw [h1, ih₁, ih₂]; rfl
  | switchInv₂ t₁ t₂ ih₁ ih₂ =>
    have h2 := congrArg Prod.snd (φ.map_switchEquiv_symm (mkQ D t₁, mkQ D t₂))
    rw [← mkQ_switchInv t₁ t₂] at h2; dsimp only at h2; rw [h2, ih₁, ih₂]; rfl

end FundamentalBiquandle

/-- **Universal property of the fundamental biquandle**: restriction along the canonical semiarc
generators `FundamentalBiquandle.gen D` establishes a bijection
$\mathrm{Hom}_{\mathrm{BQ}}(\mathcal{B}(D), X) \simeq \mathcal{L}(D, X)$ for every biquandle `X`. -/
@[expose] noncomputable def biquandleHomEquivSemiarcLabeling (D : OrientedDiagram) (X : Type*)
    [Biquandle X] : BiquandleHom (FundamentalBiquandle D) X ≃ D.SemiarcLabeling X where
  toFun φ := (FundamentalBiquandle.universalLabeling D).mapHom φ
  invFun := FundamentalBiquandle.lift
  left_inv φ := by
    ext x
    induction x using Quotient.ind with
    | _ t => exact (FundamentalBiquandle.hom_eq_eval φ t).symm
  right_inv f := by ext s; rfl

@[simp, grind =] theorem biquandleHomEquivSemiarcLabeling_apply (D : OrientedDiagram) (X : Type*)
    [Biquandle X] (φ : BiquandleHom (FundamentalBiquandle D) X) (s : D.Semiarc) :
    biquandleHomEquivSemiarcLabeling D X φ s = φ (FundamentalBiquandle.gen D s) := rfl

@[simp, grind =] theorem biquandleHomEquivSemiarcLabeling_symm_apply_gen (D : OrientedDiagram)
    (X : Type*) [Biquandle X] (f : D.SemiarcLabeling X) (s : D.Semiarc) :
    (biquandleHomEquivSemiarcLabeling D X).symm f (FundamentalBiquandle.gen D s) = f s := rfl

/-! ### Local Oriented Reidemeister Bijections -/

section LocalReidemeister

variable (X : Type*) [Biquandle X]

/-- Positive right-curl Reidemeister I bijection: `(x, ℓ, x')` at positive crossing
`over: ℓ → x'`, `under: x → ℓ` (`ℓ = (x')_x`, `ℓ = x^{x'}`) bijects with `x : X`
(`x' = x`, `ℓ = x^x`). -/
@[expose] noncomputable def reidemeister1RightPosEquiv :
    {t : X × X × X // t.2.1 = underAct t.2.2 t.1 ∧ t.2.1 = overAct t.1 t.2.2} ≃ X where
  toFun t := t.1.1
  invFun x := ⟨(x, overAct x x, x), ⟨diag_eq x, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨x, ℓ, y⟩, h1, h2⟩; dsimp only at h1 h2
    exact Subtype.ext (by simp [eq_of_overAct_eq_underAct (h2.symm.trans h1), h2])
  right_inv _ := rfl

@[simp] theorem reidemeister1RightPosEquiv_apply
    (t : {t : X × X × X // t.2.1 = underAct t.2.2 t.1 ∧ t.2.1 = overAct t.1 t.2.2}) :
    reidemeister1RightPosEquiv X t = t.1.1 := rfl

@[simp] theorem reidemeister1RightPosEquiv_symm_apply (x : X) :
    ((reidemeister1RightPosEquiv X).symm x).1 = (x, overAct x x, x) := rfl

/-- Negative right-curl Reidemeister I bijection: `(x, ℓ, x')` at negative crossing
`over: x → ℓ`, `under: ℓ → x'` (`ℓ = x_{x'}`, `ℓ = (x')^x`) bijects with `x : X`
(`x' = x`, `ℓ = x^x`). -/
@[expose] noncomputable def reidemeister1RightNegEquiv :
    {t : X × X × X // t.2.1 = underAct t.1 t.2.2 ∧ t.2.1 = overAct t.2.2 t.1} ≃ X where
  toFun t := t.1.1
  invFun x := ⟨(x, overAct x x, x), ⟨diag_eq x, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨x, ℓ, y⟩, h1, h2⟩; dsimp only at h1 h2
    exact Subtype.ext (by simp [eq_of_overAct_eq_underAct (h2.symm.trans h1), h2])
  right_inv _ := rfl

@[simp] theorem reidemeister1RightNegEquiv_apply
    (t : {t : X × X × X // t.2.1 = underAct t.1 t.2.2 ∧ t.2.1 = overAct t.2.2 t.1}) :
    reidemeister1RightNegEquiv X t = t.1.1 := rfl

@[simp] theorem reidemeister1RightNegEquiv_symm_apply (x : X) :
    ((reidemeister1RightNegEquiv X).symm x).1 = (x, overAct x x, x) := rfl

/-- Positive left-curl Reidemeister I bijection: `(x, ℓ, x')` at positive crossing
`over: x → ℓ`, `under: ℓ → x'` (`x = ℓ_ℓ`, `x' = ℓ^ℓ`) bijects with `x : X`
(`x' = x`, `ℓ = δ⁻¹(x)`). -/
@[expose] noncomputable def reidemeister1LeftPosEquiv :
    {t : X × X × X // t.1 = underAct t.2.1 t.2.1 ∧ t.2.2 = overAct t.2.1 t.2.1} ≃ X where
  toFun t := t.1.1
  invFun x := ⟨(x, (diagEquiv X).symm x, x),
    ⟨(underAct_diagEquiv_symm x).symm, (overAct_diagEquiv_symm x).symm⟩⟩
  left_inv := by
    rintro ⟨⟨x, ℓ, y⟩, h1, h2⟩; dsimp only at h1 h2
    have hℓ : (diagEquiv X).symm x = ℓ := by rw [h1, diagEquiv_symm_underAct]
    have hy : y = x := by rw [h2, h1, diag_eq]
    exact Subtype.ext (by simp [hℓ, hy])
  right_inv _ := rfl

@[simp] theorem reidemeister1LeftPosEquiv_apply
    (t : {t : X × X × X // t.1 = underAct t.2.1 t.2.1 ∧ t.2.2 = overAct t.2.1 t.2.1}) :
    reidemeister1LeftPosEquiv X t = t.1.1 := rfl

@[simp] theorem reidemeister1LeftPosEquiv_symm_apply (x : X) :
    ((reidemeister1LeftPosEquiv X).symm x).1 = (x, (diagEquiv X).symm x, x) := rfl

/-- Negative left-curl Reidemeister I bijection: `(x, ℓ, x')` at negative crossing
`over: ℓ → x'`, `under: x → ℓ` (`x' = ℓ_ℓ`, `x = ℓ^ℓ`) bijects with `x : X`
(`x' = x`, `ℓ = δ⁻¹(x)`). -/
@[expose] noncomputable def reidemeister1LeftNegEquiv :
    {t : X × X × X // t.2.2 = underAct t.2.1 t.2.1 ∧ t.1 = overAct t.2.1 t.2.1} ≃ X where
  toFun t := t.1.1
  invFun x := ⟨(x, (diagEquiv X).symm x, x),
    ⟨(underAct_diagEquiv_symm x).symm, (overAct_diagEquiv_symm x).symm⟩⟩
  left_inv := by
    rintro ⟨⟨x, ℓ, y⟩, h1, h2⟩; dsimp only at h1 h2
    have hℓ : (diagEquiv X).symm x = ℓ := by rw [h2, diagEquiv_symm_overAct]
    have hy : y = x := by rw [h1, h2, diag_eq]
    exact Subtype.ext (by simp [hℓ, hy])
  right_inv _ := rfl

@[simp] theorem reidemeister1LeftNegEquiv_apply
    (t : {t : X × X × X // t.2.2 = underAct t.2.1 t.2.1 ∧ t.1 = overAct t.2.1 t.2.1}) :
    reidemeister1LeftNegEquiv X t = t.1.1 := rfl

@[simp] theorem reidemeister1LeftNegEquiv_symm_apply (x : X) :
    ((reidemeister1LeftNegEquiv X).symm x).1 = (x, (diagEquiv X).symm x, x) := rfl

/-- Parallel positive-then-negative Reidemeister II bijection: incoming `(x, y)`, interior `(m, n)`,
and outgoing `(x', y')` at positive `(over: y → m, under: x → n)` and negative
`(over: m → y', under: n → x')` correspond bijectively to `(x, y) : X × X` with
`(x', y') = (x, y)`. -/
@[expose] noncomputable def reidemeister2ParPosNegEquiv :
    {t : (X × X) × (X × X) × (X × X) //
      (t.1.2 = underAct t.2.1.1 t.1.1 ∧ t.2.1.2 = overAct t.1.1 t.2.1.1) ∧
      (t.2.2.2 = underAct t.2.1.1 t.2.2.1 ∧ t.2.1.2 = overAct t.2.2.1 t.2.1.1)} ≃ X × X where
  toFun t := t.1.1
  invFun p :=
    let m := (underEquiv p.1).symm p.2
    ⟨(p, (m, overAct p.1 m), p), ⟨⟨(underAct_underEquiv_symm p.2 p.1).symm, rfl⟩,
      ⟨(underAct_underEquiv_symm p.2 p.1).symm, rfl⟩⟩⟩
  left_inv := by
    rintro ⟨⟨⟨x, y⟩, ⟨m, n⟩, ⟨x', y'⟩⟩, ⟨hm, hn⟩, ⟨hy', hn'⟩⟩
    dsimp only at hm hn hy' hn'
    have hx' : x' = x := (bijective_overAct m).1 (hn'.symm.trans hn)
    have hm' : (underEquiv x).symm y = m := by rw [hm, underEquiv_symm_underAct]
    have hy'' : y' = y := by rw [hy', hx', hm]
    exact Subtype.ext (by simp [hx', hm', hn, hy''])
  right_inv _ := rfl

@[simp] theorem reidemeister2ParPosNegEquiv_apply
    (t : {t : (X × X) × (X × X) × (X × X) //
      (t.1.2 = underAct t.2.1.1 t.1.1 ∧ t.2.1.2 = overAct t.1.1 t.2.1.1) ∧
      (t.2.2.2 = underAct t.2.1.1 t.2.2.1 ∧ t.2.1.2 = overAct t.2.2.1 t.2.1.1)}) :
    reidemeister2ParPosNegEquiv X t = t.1.1 := rfl

/-- Parallel negative-then-positive Reidemeister II bijection: incoming `(x, y)`, interior `(m, n)`,
and outgoing `(x', y')` at negative `(over: y → m, under: x → n)` and positive
`(over: m → y', under: n → x')` correspond bijectively to `(x, y) : X × X` with
`(x', y') = (x, y)`. -/
@[expose] noncomputable def reidemeister2ParNegPosEquiv :
    {t : (X × X) × (X × X) × (X × X) //
      (t.2.1.1 = underAct t.1.2 t.2.1.2 ∧ t.1.1 = overAct t.2.1.2 t.1.2) ∧
      (t.2.1.1 = underAct t.2.2.2 t.2.1.2 ∧ t.2.2.1 = overAct t.2.1.2 t.2.2.2)} ≃ X × X where
  toFun t := t.1.1
  invFun p :=
    let n := (overEquiv p.2).symm p.1
    ⟨(p, (underAct p.2 n, n), p), ⟨⟨rfl, (overAct_overEquiv_symm p.1 p.2).symm⟩,
      ⟨rfl, (overAct_overEquiv_symm p.1 p.2).symm⟩⟩⟩
  left_inv := by
    rintro ⟨⟨⟨x, y⟩, ⟨m, n⟩, ⟨x', y'⟩⟩, ⟨hm, hn⟩, ⟨hm', hx'⟩⟩
    dsimp only at hm hn hm' hx'
    have hy' : y' = y := (bijective_underAct n).1 (hm'.symm.trans hm)
    have hn' : (overEquiv y).symm x = n := by rw [hn, overEquiv_symm_overAct]
    have hx'' : x' = x := by rw [hx', hy', hn]
    exact Subtype.ext (by simp [hy', hn', hm, hx''])
  right_inv _ := rfl

@[simp] theorem reidemeister2ParNegPosEquiv_apply
    (t : {t : (X × X) × (X × X) × (X × X) //
      (t.2.1.1 = underAct t.1.2 t.2.1.2 ∧ t.1.1 = overAct t.2.1.2 t.1.2) ∧
      (t.2.1.1 = underAct t.2.2.2 t.2.1.2 ∧ t.2.2.1 = overAct t.2.1.2 t.2.2.2)}) :
    reidemeister2ParNegPosEquiv X t = t.1.1 := rfl

/-- Antiparallel positive-and-negative Reidemeister II bijection (switch forward):
positive `(over: m → y', under: x → n)` and negative `(over: y → m, under: n → x')` give
`S(x, y') = (m, n) = S(x', y)`, forcing `(x', y') = (x, y)` via `switchEquiv X`. -/
@[expose] noncomputable def reidemeister2AntiPosNegEquiv :
    {t : (X × X) × (X × X) × (X × X) //
      (t.2.1.1 = underAct t.2.2.2 t.1.1 ∧ t.2.1.2 = overAct t.1.1 t.2.2.2) ∧
      (t.2.1.1 = underAct t.1.2 t.2.2.1 ∧ t.2.1.2 = overAct t.2.2.1 t.1.2)} ≃ X × X where
  toFun t := t.1.1
  invFun p := ⟨(p, switchEquiv X p, p), ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  left_inv := by
    rintro ⟨⟨⟨x, y⟩, ⟨m, n⟩, ⟨x', y'⟩⟩, ⟨hm1, hn1⟩, ⟨hm2, hn2⟩⟩
    dsimp only at hm1 hn1 hm2 hn2
    have hsw : switchEquiv X (x, y') = switchEquiv X (x', y) :=
      Prod.ext (hm1.symm.trans hm2) (hn1.symm.trans hn2)
    have hp := (switchEquiv X).injective hsw
    have hx : x' = x := (congrArg Prod.fst hp).symm
    have hy : y' = y := congrArg Prod.snd hp
    exact Subtype.ext (by simp [hx, hy, hm1, hn1, switchEquiv_apply])
  right_inv _ := rfl

@[simp] theorem reidemeister2AntiPosNegEquiv_apply
    (t : {t : (X × X) × (X × X) × (X × X) //
      (t.2.1.1 = underAct t.2.2.2 t.1.1 ∧ t.2.1.2 = overAct t.1.1 t.2.2.2) ∧
      (t.2.1.1 = underAct t.1.2 t.2.2.1 ∧ t.2.1.2 = overAct t.2.2.1 t.1.2)}) :
    reidemeister2AntiPosNegEquiv X t = t.1.1 := rfl

/-- Antiparallel negative-and-positive Reidemeister II bijection (switch inverse):
positive `(over: y → n, under: m → x)` and negative `(over: n → y', under: x' → m)` give
`(y, x) = S(m, n) = (y', x')` with `(m, n) = S⁻¹(y, x)`. -/
@[expose] noncomputable def reidemeister2AntiNegPosEquiv :
    {t : (X × X) × (X × X) × (X × X) //
      (t.1.2 = underAct t.2.1.2 t.2.1.1 ∧ t.1.1 = overAct t.2.1.1 t.2.1.2) ∧
      (t.2.2.2 = underAct t.2.1.2 t.2.1.1 ∧ t.2.2.1 = overAct t.2.1.1 t.2.1.2)} ≃ X × X where
  toFun t := t.1.1
  invFun p :=
    let mn := (switchEquiv X).symm (p.2, p.1)
    ⟨(p, mn, p), ⟨⟨(underAct_switchEquiv_symm (p.2, p.1)).symm,
        (overAct_switchEquiv_symm (p.2, p.1)).symm⟩,
      ⟨(underAct_switchEquiv_symm (p.2, p.1)).symm,
        (overAct_switchEquiv_symm (p.2, p.1)).symm⟩⟩⟩
  left_inv := by
    rintro ⟨⟨⟨x, y⟩, ⟨m, n⟩, ⟨x', y'⟩⟩, ⟨hy, hx⟩, ⟨hy', hx'⟩⟩
    dsimp only at hy hx hy' hx'
    have hx'' : x' = x := hx'.trans hx.symm
    have hy'' : y' = y := hy'.trans hy.symm
    have hmn : (switchEquiv X).symm (y, x) = (m, n) := by
      rw [hy, hx, switchEquiv_symm_pair]
    exact Subtype.ext (by simp [hx'', hy'', hmn])
  right_inv _ := rfl

@[simp] theorem reidemeister2AntiNegPosEquiv_apply
    (t : {t : (X × X) × (X × X) × (X × X) //
      (t.1.2 = underAct t.2.1.2 t.2.1.1 ∧ t.1.1 = overAct t.2.1.1 t.2.1.2) ∧
      (t.2.2.2 = underAct t.2.1.2 t.2.1.1 ∧ t.2.2.1 = overAct t.2.1.1 t.2.1.2)}) :
    reidemeister2AntiNegPosEquiv X t = t.1.1 := rfl

/-- Local validity of the left-hand side of the positive Reidemeister III move on top incoming
boundary `inB = (inL, inM, inR)`, interior `(m₁, m₂, m₃)`, and bottom outgoing boundary
`outB = (outL, outM, outR)`: positive crossings `(over: inM → m₁, under: inL → m₂)`,
`(over: inR → m₃, under: m₂ → outR)`, and `(over: m₃ → outL, under: m₁ → outM)`. -/
@[expose] def IsR3LeftValid (inB m outB : X × X × X) : Prop :=
  (inB.2.1 = underAct m.1 inB.1 ∧ m.2.1 = overAct inB.1 m.1) ∧
  (inB.2.2 = underAct m.2.2 m.2.1 ∧ outB.2.2 = overAct m.2.1 m.2.2) ∧
  (m.2.2 = underAct outB.1 m.1 ∧ outB.2.1 = overAct m.1 outB.1)

/-- Definitional unfolding of `PaperLib.Biquandle.IsR3LeftValid`. -/
theorem isR3LeftValid_def (inB m outB : X × X × X) :
    IsR3LeftValid X inB m outB =
      ((inB.2.1 = underAct m.1 inB.1 ∧ m.2.1 = overAct inB.1 m.1) ∧
       (inB.2.2 = underAct m.2.2 m.2.1 ∧ outB.2.2 = overAct m.2.1 m.2.2) ∧
       (m.2.2 = underAct outB.1 m.1 ∧ outB.2.1 = overAct m.1 outB.1)) := rfl

@[grind =] theorem isR3LeftValid_iff (inB m outB : X × X × X) :
    IsR3LeftValid X inB m outB ↔
      (inB.2.1 = underAct m.1 inB.1 ∧ m.2.1 = overAct inB.1 m.1) ∧
      (inB.2.2 = underAct m.2.2 m.2.1 ∧ outB.2.2 = overAct m.2.1 m.2.2) ∧
      (m.2.2 = underAct outB.1 m.1 ∧ outB.2.1 = overAct m.1 outB.1) := Iff.rfl

/-- Local validity of the right-hand side of the positive Reidemeister III move on top incoming
boundary `inB = (inL, inM, inR)`, interior `(n₁, n₂, n₃)`, and bottom outgoing boundary
`outB = (outL, outM, outR)`: positive crossings `(over: inR → n₁, under: inM → n₂)`,
`(over: n₁ → outL, under: inL → n₃)`, and `(over: n₂ → outM, under: n₃ → outR)`. -/
@[expose] def IsR3RightValid (inB n outB : X × X × X) : Prop :=
  (inB.2.2 = underAct n.1 inB.2.1 ∧ n.2.1 = overAct inB.2.1 n.1) ∧
  (n.1 = underAct outB.1 inB.1 ∧ n.2.2 = overAct inB.1 outB.1) ∧
  (n.2.1 = underAct outB.2.1 n.2.2 ∧ outB.2.2 = overAct n.2.2 outB.2.1)

/-- Definitional unfolding of `PaperLib.Biquandle.IsR3RightValid`. -/
theorem isR3RightValid_def (inB n outB : X × X × X) :
    IsR3RightValid X inB n outB =
      ((inB.2.2 = underAct n.1 inB.2.1 ∧ n.2.1 = overAct inB.2.1 n.1) ∧
       (n.1 = underAct outB.1 inB.1 ∧ n.2.2 = overAct inB.1 outB.1) ∧
       (n.2.1 = underAct outB.2.1 n.2.2 ∧ outB.2.2 = overAct n.2.2 outB.2.1)) := rfl

@[grind =] theorem isR3RightValid_iff (inB n outB : X × X × X) :
    IsR3RightValid X inB n outB ↔
      (inB.2.2 = underAct n.1 inB.2.1 ∧ n.2.1 = overAct inB.2.1 n.1) ∧
      (n.1 = underAct outB.1 inB.1 ∧ n.2.2 = overAct inB.1 outB.1) ∧
      (n.2.1 = underAct outB.2.1 n.2.2 ∧ outB.2.2 = overAct n.2.2 outB.2.1) := Iff.rfl

/-- Positive Reidemeister III bijection: valid labelings of the left-hand and right-hand 3-crossing
braid tangles correspond bijectively while preserving all six boundary semiarc labels
`((inL, inM, inR), (outL, outM, outR))`. -/
@[expose] noncomputable def reidemeister3PosEquiv :
    {t : (X × X × X) × (X × X × X) × (X × X × X) // IsR3LeftValid X t.1 t.2.1 t.2.2} ≃
    {t : (X × X × X) × (X × X × X) × (X × X × X) // IsR3RightValid X t.1 t.2.1 t.2.2} where
  toFun t :=
    let x := t.1.1.1; let y := t.1.2.1.1; let z := t.1.2.2.1
    ⟨((x, underAct y x, underAct (underAct z x) (underAct y x)),
      (underAct z x, overAct (underAct y x) (underAct z x), overAct x z),
      (z, overAct y z, overAct (overAct x z) (overAct y z))),
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨(exchange_over_under y z x).symm, rfl⟩⟩⟩
  invFun t :=
    let x := t.1.1.1; let y := (underEquiv x).symm t.1.1.2.1; let z := t.1.2.2.1
    ⟨((x, underAct y x, underAct (underAct z y) (overAct x y)),
      (y, overAct x y, underAct z y),
      (z, overAct y z, overAct (overAct x y) (underAct z y))),
      ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩
  left_inv t := by
    obtain ⟨⟨⟨x, y₀, z₀⟩, ⟨y, m₂, m₃⟩, ⟨z, y₃, x₃⟩⟩, h⟩ := t
    obtain ⟨⟨hy₀, hm₂⟩, ⟨hz₀, hx₃⟩, ⟨hm₃, hy₃⟩⟩ := h
    dsimp only at hy₀ hm₂ hz₀ hx₃ hm₃ hy₃
    have hy : (underEquiv x).symm (underAct y x) = y := underEquiv_symm_underAct y x
    apply Subtype.ext
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_))
      (Prod.ext (Prod.ext hy (Prod.ext ?_ ?_)) (Prod.ext rfl (Prod.ext ?_ ?_)))
    · change underAct ((underEquiv x).symm (underAct y x)) x = y₀; rw [hy, hy₀]
    · change underAct (underAct z ((underEquiv x).symm (underAct y x)))
        (overAct x ((underEquiv x).symm (underAct y x))) = z₀
      rw [hy, ← hm₃, ← hm₂, hz₀]
    · change overAct x ((underEquiv x).symm (underAct y x)) = m₂; rw [hy, hm₂]
    · change underAct z ((underEquiv x).symm (underAct y x)) = m₃; rw [hy, hm₃]
    · change overAct ((underEquiv x).symm (underAct y x)) z = y₃; rw [hy, hy₃]
    · change overAct (overAct x ((underEquiv x).symm (underAct y x)))
        (underAct z ((underEquiv x).symm (underAct y x))) = x₃
      rw [hy, ← hm₂, ← hm₃, hx₃]
  right_inv t := by
    obtain ⟨⟨⟨x, y₀, z₀⟩, ⟨n₁, n₂, n₃⟩, ⟨z, y₃, x₃⟩⟩, h⟩ := t
    obtain ⟨⟨hz₀, hn₂⟩, ⟨hn₁, hn₃⟩, ⟨hn₂', hx₃⟩⟩ := h
    dsimp only at hz₀ hn₂ hn₁ hn₃ hn₂' hx₃
    set y := (underEquiv x).symm y₀
    have hy₀ : underAct y x = y₀ := underAct_underEquiv_symm y₀ x
    have hy₃ : overAct y z = y₃ := by
      apply (bijective_underAct (overAct x z)).1
      change underAct (overAct y z) (overAct x z) = underAct y₃ (overAct x z)
      rw [exchange_over_under y z x, hy₀, ← hn₁, ← hn₂, hn₂', hn₃]
    apply Subtype.ext
    refine Prod.ext (Prod.ext rfl (Prod.ext hy₀ ?_))
      (Prod.ext (Prod.ext hn₁.symm (Prod.ext ?_ hn₃.symm)) (Prod.ext rfl (Prod.ext hy₃ ?_)))
    · change underAct (underAct z x) (underAct y x) = z₀; rw [hy₀, ← hn₁, hz₀]
    · change overAct (underAct y x) (underAct z x) = n₂; rw [hy₀, ← hn₁, hn₂]
    · change overAct (overAct x z) (overAct y z) = x₃; rw [hy₃, ← hn₃, hx₃]

/-- `reidemeister3PosEquiv` preserves all three incoming and all three outgoing boundary labels. -/
theorem reidemeister3PosEquiv_boundary
    (t : {t : (X × X × X) × (X × X × X) × (X × X × X) // IsR3LeftValid X t.1 t.2.1 t.2.2}) :
    ((reidemeister3PosEquiv X t).1.1, (reidemeister3PosEquiv X t).1.2.2) =
      (t.1.1, t.1.2.2) := by
  obtain ⟨⟨⟨x, y₀, z₀⟩, ⟨y, m₂, m₃⟩, ⟨z, y₃, x₃⟩⟩,
    ⟨hy₀, hm₂⟩, ⟨hz₀, hx₃⟩, ⟨hm₃, hy₃⟩⟩ := t
  dsimp only [reidemeister3PosEquiv, Equiv.coe_fn_mk] at hy₀ hm₂ hz₀ hx₃ hm₃ hy₃ ⊢
  refine Prod.ext (Prod.ext rfl (Prod.ext hy₀.symm ?_)) (Prod.ext rfl (Prod.ext hy₃.symm ?_))
  · rw [hz₀, hm₃, hm₂]; exact exchange_under_under z x y
  · rw [hx₃, hm₂, hm₃]; exact exchange_over_over x z y

/-- The inverse of `reidemeister3PosEquiv` preserves all six boundary semiarc labels. -/
theorem reidemeister3PosEquiv_symm_boundary
    (t : {t : (X × X × X) × (X × X × X) × (X × X × X) //
      IsR3RightValid X t.1 t.2.1 t.2.2}) :
    (((reidemeister3PosEquiv X).symm t).1.1, ((reidemeister3PosEquiv X).symm t).1.2.2) =
      (t.1.1, t.1.2.2) := by
  have h := reidemeister3PosEquiv_boundary X ((reidemeister3PosEquiv X).symm t)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

end LocalReidemeister

/-! ### Global Oriented Reidemeister Moves and Invariance of the Counting Invariant -/

section GlobalReidemeister

/-- An isomorphism of oriented link diagrams consisting of bijections on semiarcs and crossings
preserving every crossing's semiarc incidence and sign. -/
structure DiagramIso (D₁ D₂ : OrientedDiagram) where
  /-- Bijection between semiarc types. -/
  semiarcEquiv : D₁.Semiarc ≃ D₂.Semiarc
  /-- Bijection between crossing types. -/
  crossingEquiv : D₁.Crossing ≃ D₂.Crossing
  /-- Compatibility of crossing incidences with `semiarcEquiv` and `crossingEquiv`. -/
  map_inc : ∀ c : D₁.Crossing, D₂.inc (crossingEquiv c) = (D₁.inc c).map semiarcEquiv

/-- A diagram isomorphism induces a bijection on semiarc $X$-labelings. -/
@[expose] def DiagramIso.semiarcLabelingEquiv {D₁ D₂ : OrientedDiagram} (e : DiagramIso D₁ D₂)
    (X : Type*) [Biquandle X] : D₁.SemiarcLabeling X ≃ D₂.SemiarcLabeling X where
  toFun f := ⟨f ∘ e.semiarcEquiv.symm, fun c ↦ by
    have hc := e.map_inc (e.crossingEquiv.symm c)
    rw [Equiv.apply_symm_apply] at hc
    rw [hc, CrossingIncidence.isLocallyValid_map]
    simpa [Function.comp_def] using f.isSemiarcLabeling (e.crossingEquiv.symm c)⟩
  invFun g := ⟨g ∘ e.semiarcEquiv, fun c ↦ by
    have hg := g.isSemiarcLabeling (e.crossingEquiv c)
    rwa [e.map_inc c, CrossingIncidence.isLocallyValid_map] at hg⟩
  left_inv f := by ext s; change f (e.semiarcEquiv.symm (e.semiarcEquiv s)) = f s; simp
  right_inv g := by ext s; change g (e.semiarcEquiv (e.semiarcEquiv.symm s)) = g s; simp

@[simp] theorem DiagramIso.semiarcLabelingEquiv_apply {D₁ D₂ : OrientedDiagram}
    (e : DiagramIso D₁ D₂) (X : Type*) [Biquandle X] (f : D₁.SemiarcLabeling X)
    (s : D₂.Semiarc) :
    e.semiarcLabelingEquiv X f s = f (e.semiarcEquiv.symm s) := rfl

@[simp] theorem DiagramIso.semiarcLabelingEquiv_symm_apply {D₁ D₂ : OrientedDiagram}
    (e : DiagramIso D₁ D₂) (X : Type*) [Biquandle X] (g : D₂.SemiarcLabeling X)
    (s : D₁.Semiarc) :
    (e.semiarcLabelingEquiv X).symm g s = g (e.semiarcEquiv s) := rfl

/-- Orientation and crossing-sign variant of a local Reidemeister I curl. -/
inductive R1Variant
  | rightPos | rightNeg | leftPos | leftNeg
  deriving DecidableEq

/-- Orientation and crossing-sign variant of a local Reidemeister II bigon. -/
inductive R2Variant
  | parPosNeg | parNegPos | antiPosNeg | antiNegPos
  deriving DecidableEq

/-- Local crossing incidence of a Reidemeister I curl of variant `v` attached to semiarc `s₀`
(with `Sum.inl s₀` incoming, `Sum.inr 0` the curl loop, and `Sum.inr 1` outgoing). -/
@[expose] def r1Crossing {S : Type} (v : R1Variant) (s₀ : S) : CrossingIncidence (S ⊕ Fin 2) :=
  match v with
  | .rightPos => ⟨.inr 0, .inr 1, .inl s₀, .inr 0, true⟩
  | .rightNeg => ⟨.inl s₀, .inr 0, .inr 0, .inr 1, false⟩
  | .leftPos => ⟨.inl s₀, .inr 0, .inr 0, .inr 1, true⟩
  | .leftNeg => ⟨.inr 0, .inr 1, .inl s₀, .inr 0, false⟩

/-- Pair of local crossing incidences of a Reidemeister II bigon of variant `v` attached to
`s₁, s₂` (incoming `inl s₁, inl s₂`, interior `inr 0, inr 1`, outgoing `inr 2, inr 3`). -/
@[expose] def r2Crossings {S : Type} (v : R2Variant) (s₁ s₂ : S) :
    Fin 2 → CrossingIncidence (S ⊕ Fin 4) :=
  match v with
  | .parPosNeg =>
    ![⟨.inl s₂, .inr 0, .inl s₁, .inr 1, true⟩, ⟨.inr 0, .inr 3, .inr 1, .inr 2, false⟩]
  | .parNegPos =>
    ![⟨.inl s₂, .inr 0, .inl s₁, .inr 1, false⟩, ⟨.inr 0, .inr 3, .inr 1, .inr 2, true⟩]
  | .antiPosNeg =>
    ![⟨.inr 0, .inr 3, .inl s₁, .inr 1, true⟩, ⟨.inl s₂, .inr 0, .inr 1, .inr 2, false⟩]
  | .antiNegPos =>
    ![⟨.inl s₂, .inr 1, .inr 0, .inl s₁, true⟩, ⟨.inr 1, .inr 3, .inr 2, .inr 0, false⟩]

/-- The three local positive crossings of the left-hand side of a Reidemeister III move on
boundary `(inB, outB)` with interior semiarcs `Sum.inr 0, 1, 2`. -/
@[expose] def r3LeftCrossings {S : Type} (inB outB : S × S × S) :
    Fin 3 → CrossingIncidence (S ⊕ Fin 3) :=
  ![⟨.inl inB.2.1, .inr 0, .inl inB.1, .inr 1, true⟩,
    ⟨.inl inB.2.2, .inr 2, .inr 1, .inl outB.2.2, true⟩,
    ⟨.inr 2, .inl outB.1, .inr 0, .inl outB.2.1, true⟩]

/-- The three local positive crossings of the right-hand side of a Reidemeister III move on
boundary `(inB, outB)` with interior semiarcs `Sum.inr 0, 1, 2`. -/
@[expose] def r3RightCrossings {S : Type} (inB outB : S × S × S) :
    Fin 3 → CrossingIncidence (S ⊕ Fin 3) :=
  ![⟨.inl inB.2.2, .inr 0, .inl inB.2.1, .inr 1, true⟩,
    ⟨.inr 0, .inl outB.1, .inl inB.1, .inr 2, true⟩,
    ⟨.inr 1, .inl outB.2.1, .inr 2, .inl outB.2.2, true⟩]

/-- Oriented diagram before a Reidemeister I move on `s₀`, collapsing `Sum.inr ()` to `s₀`. -/
@[expose]
def r1SourceDiagram {S C : Type} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (s₀ : S) (extInc : C → CrossingIncidence (S ⊕ Unit)) : OrientedDiagram :=
  ⟨S, C, fun c ↦ (extInc c).map (Sum.elim id (fun _ ↦ s₀))⟩

/-- Oriented diagram after a Reidemeister I curl insertion of variant `v` on `s₀`. -/
@[expose]
def r1TargetDiagram {S C : Type} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (v : R1Variant) (s₀ : S) (extInc : C → CrossingIncidence (S ⊕ Unit)) : OrientedDiagram :=
  ⟨S ⊕ Fin 2, C ⊕ Unit,
    Sum.elim (fun c ↦ (extInc c).map (Sum.map id (fun _ ↦ (1 : Fin 2))))
      (fun _ ↦ r1Crossing v s₀)⟩

/-- Oriented diagram before a Reidemeister II insertion on `(s₁, s₂)`. -/
@[expose]
def r2SourceDiagram {S C : Type} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (s₁ s₂ : S) (extInc : C → CrossingIncidence (S ⊕ Fin 2)) : OrientedDiagram :=
  ⟨S, C, fun c ↦ (extInc c).map (Sum.elim id (fun i ↦ if i = 0 then s₁ else s₂))⟩

/-- Oriented diagram after a Reidemeister II bigon insertion of variant `v` on `(s₁, s₂)`. -/
@[expose]
def r2TargetDiagram {S C : Type} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (v : R2Variant) (s₁ s₂ : S) (extInc : C → CrossingIncidence (S ⊕ Fin 2)) :
    OrientedDiagram :=
  ⟨S ⊕ Fin 4, C ⊕ Fin 2,
    Sum.elim (fun c ↦ (extInc c).map (Sum.map id (fun i ↦ if i = 0 then (2 : Fin 4) else 3)))
      (r2Crossings v s₁ s₂)⟩

/-- Oriented diagram on the left-hand side of a positive Reidemeister III move. -/
@[expose]
def r3LeftDiagram {S C : Type} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (inB outB : S × S × S) (extInc : C → CrossingIncidence S) : OrientedDiagram :=
  ⟨S ⊕ Fin 3, C ⊕ Fin 3,
    Sum.elim (fun c ↦ (extInc c).map Sum.inl) (r3LeftCrossings inB outB)⟩

/-- Oriented diagram on the right-hand side of a positive Reidemeister III move. -/
@[expose]
def r3RightDiagram {S C : Type} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
    (inB outB : S × S × S) (extInc : C → CrossingIncidence S) : OrientedDiagram :=
  ⟨S ⊕ Fin 3, C ⊕ Fin 3,
    Sum.elim (fun c ↦ (extInc c).map Sum.inl) (r3RightCrossings inB outB)⟩

/-- Elementary oriented Reidemeister moves on oriented link diagrams: diagram isomorphisms,
oriented Reidemeister I curls (all four variants), oriented Reidemeister II bigons (all four
variants), and the positive Reidemeister III braid move. -/
inductive ReidemeisterMove : OrientedDiagram → OrientedDiagram → Type 1
  /-- Relabeling isomorphism of oriented link diagrams. -/
  | iso {D₁ D₂ : OrientedDiagram} : DiagramIso D₁ D₂ → ReidemeisterMove D₁ D₂
  /-- Oriented Reidemeister I move inserting a local curl of variant `v` on semiarc `s₀`. -/
  | r1 {S C : Type} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
      (v : R1Variant) (s₀ : S) (extInc : C → CrossingIncidence (S ⊕ Unit)) :
      ReidemeisterMove (r1SourceDiagram s₀ extInc) (r1TargetDiagram v s₀ extInc)
  /-- Oriented Reidemeister II move inserting a local bigon of variant `v` on `(s₁, s₂)`. -/
  | r2 {S C : Type} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
      (v : R2Variant) (s₁ s₂ : S) (extInc : C → CrossingIncidence (S ⊕ Fin 2)) :
      ReidemeisterMove (r2SourceDiagram s₁ s₂ extInc) (r2TargetDiagram v s₁ s₂ extInc)
  /-- Oriented positive Reidemeister III move replacing a left 3-crossing tangle by its right
  counterpart while fixing all ambient crossings and boundary semiarcs. -/
  | r3Pos {S C : Type} [Fintype S] [DecidableEq S] [Fintype C] [DecidableEq C]
      (inB outB : S × S × S) (extInc : C → CrossingIncidence S) :
      ReidemeisterMove (r3LeftDiagram inB outB extInc) (r3RightDiagram inB outB extInc)

/-- Two oriented link diagrams are **Reidemeister equivalent** if they are connected by the
equivalence relation generated by `ReidemeisterMove`. -/
@[expose] def IsReidemeisterEquivalent : OrientedDiagram → OrientedDiagram → Prop :=
  Relation.EqvGen (fun D₁ D₂ ↦ Nonempty (ReidemeisterMove D₁ D₂))

theorem IsReidemeisterEquivalent.refl (D : OrientedDiagram) : IsReidemeisterEquivalent D D :=
  Relation.EqvGen.refl D

theorem IsReidemeisterEquivalent.symm {D₁ D₂ : OrientedDiagram}
    (h : IsReidemeisterEquivalent D₁ D₂) : IsReidemeisterEquivalent D₂ D₁ :=
  Relation.EqvGen.symm D₁ D₂ h

theorem IsReidemeisterEquivalent.trans {D₁ D₂ D₃ : OrientedDiagram}
    (h₁ : IsReidemeisterEquivalent D₁ D₂) (h₂ : IsReidemeisterEquivalent D₂ D₃) :
    IsReidemeisterEquivalent D₁ D₃ :=
  Relation.EqvGen.trans D₁ D₂ D₃ h₁ h₂

theorem IsReidemeisterEquivalent.of_move {D₁ D₂ : OrientedDiagram}
    (m : ReidemeisterMove D₁ D₂) : IsReidemeisterEquivalent D₁ D₂ :=
  Relation.EqvGen.rel D₁ D₂ ⟨m⟩

end GlobalReidemeister

section GlobalReidemeisterLift

private theorem isLocallyValid_of_map_eq {S T₁ T₂ X : Type*} [Biquandle X]
    {c : CrossingIncidence S} {g₁ : S → T₁} {g₂ : S → T₂}
    {f₁ : T₁ → X} {f₂ : T₂ → X}
    (hcomp : f₂ ∘ g₂ = f₁ ∘ g₁) (h : (c.map g₁).IsLocallyValid f₁) :
    (c.map g₂).IsLocallyValid f₂ := by
  rw [CrossingIncidence.isLocallyValid_map] at h ⊢
  rwa [hcomp]

private noncomputable def r1LiftEquiv {S C : Type} [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C] {X : Type*} [Biquandle X] {v : R1Variant} {s₀ : S}
    {extInc : C → CrossingIncidence (S ⊕ Unit)}
    (P : X × X × X → Prop)
    (hP : ∀ g : S ⊕ Fin 2 → X,
      (r1Crossing v s₀).IsLocallyValid g ↔ P (g (.inl s₀), g (.inr 0), g (.inr 1)))
    (e : {t : X × X × X // P t} ≃ X)
    (he : ∀ t, e t = t.1.1)
    (hes : ∀ x, (e.symm x).1.1 = x ∧ (e.symm x).1.2.2 = x) :
    (r1SourceDiagram s₀ extInc).SemiarcLabeling X ≃
      (r1TargetDiagram v s₀ extInc).SemiarcLabeling X :=
  have hinv_of : ∀ g : (r1TargetDiagram v s₀ extInc).SemiarcLabeling X,
      (e.symm (g (.inl s₀))).1 = (g (.inl s₀), g (.inr 0), g (.inr 1)) := fun g ↦ by
    have hloc := (hP g).mp (g.isSemiarcLabeling (.inr ()))
    have := congrArg Subtype.val (e.symm_apply_apply ⟨_, hloc⟩)
    rwa [he] at this
  { toFun := fun f ↦
      let g : S ⊕ Fin 2 → X := Sum.elim f (Fin.cases (e.symm (f s₀)).1.2.1 (fun _ ↦ f s₀))
      ⟨g, fun c ↦ by
        cases c with
        | inl c =>
          exact isLocallyValid_of_map_eq (by funext u; cases u <;> rfl) (f.isSemiarcLabeling c)
        | inr _ =>
          change (r1Crossing v s₀).IsLocallyValid g
          rw [hP]
          have htri : (g (.inl s₀), g (.inr 0), g (.inr 1)) = (e.symm (f s₀)).1 :=
            Prod.ext (hes (f s₀)).1.symm (Prod.ext rfl (hes (f s₀)).2.symm)
          rw [htri]; exact (e.symm (f s₀)).2⟩
    invFun := fun g ↦
      have hout : g (.inr 1) = g (.inl s₀) := by rw [← (hes (g (.inl s₀))).2, hinv_of g]
      ⟨g ∘ Sum.inl, fun c ↦ isLocallyValid_of_map_eq
        (by funext u; cases u with | inl _ => rfl | inr _ => exact hout.symm)
        (g.isSemiarcLabeling (.inl c))⟩
    left_inv := fun _ ↦ by ext _; rfl
    right_inv := fun g ↦ by
      have hinv := hinv_of g
      ext s; cases s with
      | inl _ => rfl
      | inr i =>
        fin_cases i
        · exact congrArg (fun t : X × X × X ↦ t.2.1) hinv
        · exact (hes (g (.inl s₀))).2.symm.trans
            (congrArg (fun t : X × X × X ↦ t.2.2) hinv) }

private noncomputable def r2LiftEquiv {S C : Type} [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C] {X : Type*} [Biquandle X] {v : R2Variant} {s₁ s₂ : S}
    {extInc : C → CrossingIncidence (S ⊕ Fin 2)}
    (P : (X × X) × (X × X) × (X × X) → Prop)
    (hP : ∀ g : S ⊕ Fin 4 → X,
      ((r2Crossings v s₁ s₂ 0).IsLocallyValid g ∧
        (r2Crossings v s₁ s₂ 1).IsLocallyValid g) ↔
        P ((g (.inl s₁), g (.inl s₂)), (g (.inr 0), g (.inr 1)),
          (g (.inr 2), g (.inr 3))))
    (e : {t : (X × X) × (X × X) × (X × X) // P t} ≃ X × X)
    (he : ∀ t, e t = t.1.1)
    (hes : ∀ p, (e.symm p).1.1 = p ∧ (e.symm p).1.2.2 = p) :
    (r2SourceDiagram s₁ s₂ extInc).SemiarcLabeling X ≃
      (r2TargetDiagram v s₁ s₂ extInc).SemiarcLabeling X :=
  have hinv_of : ∀ g : (r2TargetDiagram v s₁ s₂ extInc).SemiarcLabeling X,
      (e.symm (g (.inl s₁), g (.inl s₂))).1 =
        ((g (.inl s₁), g (.inl s₂)), (g (.inr 0), g (.inr 1)),
          (g (.inr 2), g (.inr 3))) := fun g ↦ by
    have hloc := (hP g).mp ⟨g.isSemiarcLabeling (.inr 0), g.isSemiarcLabeling (.inr 1)⟩
    have := congrArg Subtype.val (e.symm_apply_apply ⟨_, hloc⟩)
    rwa [he] at this
  { toFun := fun f ↦
      let mn := (e.symm (f s₁, f s₂)).1.2.1
      let g : S ⊕ Fin 4 → X := Sum.elim f ![mn.1, mn.2, f s₁, f s₂]
      ⟨g, fun c ↦ by
        cases c with
        | inl c =>
          exact isLocallyValid_of_map_eq
            (by funext u; cases u with | inl _ => rfl | inr i => fin_cases i <;> rfl)
            (f.isSemiarcLabeling c)
        | inr i =>
          have hboth : (r2Crossings v s₁ s₂ 0).IsLocallyValid g ∧
              (r2Crossings v s₁ s₂ 1).IsLocallyValid g := by
            rw [hP]
            have htri : ((g (.inl s₁), g (.inl s₂)), (g (.inr 0), g (.inr 1)),
                (g (.inr 2), g (.inr 3))) = (e.symm (f s₁, f s₂)).1 :=
              Prod.ext (hes (f s₁, f s₂)).1.symm (Prod.ext rfl (hes (f s₁, f s₂)).2.symm)
            rw [htri]; exact (e.symm (f s₁, f s₂)).2
          fin_cases i
          · exact hboth.1
          · exact hboth.2⟩
    invFun := fun g ↦
      have hout : (g (.inr 2), g (.inr 3)) = (g (.inl s₁), g (.inl s₂)) := by
        rw [← (hes (g (.inl s₁), g (.inl s₂))).2, hinv_of g]
      ⟨g ∘ Sum.inl, fun c ↦ isLocallyValid_of_map_eq (by
        funext u; cases u with
        | inl _ => rfl
        | inr i =>
          fin_cases i
          · exact (congrArg Prod.fst hout).symm
          · exact (congrArg Prod.snd hout).symm) (g.isSemiarcLabeling (.inl c))⟩
    left_inv := fun _ ↦ by ext _; rfl
    right_inv := fun g ↦ by
      have hinv := hinv_of g
      have hout : (g (.inr 2), g (.inr 3)) = (g (.inl s₁), g (.inl s₂)) := by
        rw [← (hes (g (.inl s₁), g (.inl s₂))).2, hinv]
      ext s; cases s with
      | inl _ => rfl
      | inr i =>
        fin_cases i
        · exact congrArg (fun t : (X × X) × (X × X) × (X × X) ↦ t.2.1.1) hinv
        · exact congrArg (fun t : (X × X) × (X × X) × (X × X) ↦ t.2.1.2) hinv
        · exact (congrArg Prod.fst hout).symm
        · exact (congrArg Prod.snd hout).symm }

private noncomputable def r3PosLiftEquiv {S C : Type} [Fintype S] [DecidableEq S]
    [Fintype C] [DecidableEq C] {X : Type*} [Biquandle X]
    (inB outB : S × S × S) (extInc : C → CrossingIncidence S) :
    (r3LeftDiagram inB outB extInc).SemiarcLabeling X ≃
      (r3RightDiagram inB outB extInc).SemiarcLabeling X where
  toFun f :=
    let inX := (f (.inl inB.1), f (.inl inB.2.1), f (.inl inB.2.2))
    let mX := (f (.inr 0), f (.inr 1), f (.inr 2))
    let outX := (f (.inl outB.1), f (.inl outB.2.1), f (.inl outB.2.2))
    have hleft : IsR3LeftValid X inX mX outX :=
      ⟨(CrossingIncidence.isLocallyValid_pos_iff rfl f).mp (f.isSemiarcLabeling (.inr 0)),
       (CrossingIncidence.isLocallyValid_pos_iff rfl f).mp (f.isSemiarcLabeling (.inr 1)),
       (CrossingIncidence.isLocallyValid_pos_iff rfl f).mp (f.isSemiarcLabeling (.inr 2))⟩
    let res := reidemeister3PosEquiv X ⟨(inX, mX, outX), hleft⟩
    let n := res.1.2.1
    let g : S ⊕ Fin 3 → X := Sum.elim (f ∘ Sum.inl) ![n.1, n.2.1, n.2.2]
    have hbd := reidemeister3PosEquiv_boundary X ⟨(inX, mX, outX), hleft⟩
    have hbd1 : res.1.1 = inX := congrArg Prod.fst hbd
    have hbd2 : res.1.2.2 = outX := congrArg Prod.snd hbd
    have hright : IsR3RightValid X inX n outX := by rw [← hbd1, ← hbd2]; exact res.2
    ⟨g, fun c ↦ by
      cases c with
      | inl c => exact isLocallyValid_of_map_eq rfl (f.isSemiarcLabeling (.inl c))
      | inr i =>
        fin_cases i
        · exact (CrossingIncidence.isLocallyValid_pos_iff rfl g).mpr hright.1
        · exact (CrossingIncidence.isLocallyValid_pos_iff rfl g).mpr hright.2.1
        · exact (CrossingIncidence.isLocallyValid_pos_iff rfl g).mpr hright.2.2⟩
  invFun g :=
    let inX := (g (.inl inB.1), g (.inl inB.2.1), g (.inl inB.2.2))
    let nX := (g (.inr 0), g (.inr 1), g (.inr 2))
    let outX := (g (.inl outB.1), g (.inl outB.2.1), g (.inl outB.2.2))
    have hright : IsR3RightValid X inX nX outX :=
      ⟨(CrossingIncidence.isLocallyValid_pos_iff rfl g).mp (g.isSemiarcLabeling (.inr 0)),
       (CrossingIncidence.isLocallyValid_pos_iff rfl g).mp (g.isSemiarcLabeling (.inr 1)),
       (CrossingIncidence.isLocallyValid_pos_iff rfl g).mp (g.isSemiarcLabeling (.inr 2))⟩
    let res := (reidemeister3PosEquiv X).symm ⟨(inX, nX, outX), hright⟩
    let m := res.1.2.1
    let f : S ⊕ Fin 3 → X := Sum.elim (g ∘ Sum.inl) ![m.1, m.2.1, m.2.2]
    have hbd := reidemeister3PosEquiv_symm_boundary X ⟨(inX, nX, outX), hright⟩
    have hbd1 : res.1.1 = inX := congrArg Prod.fst hbd
    have hbd2 : res.1.2.2 = outX := congrArg Prod.snd hbd
    have hleft : IsR3LeftValid X inX m outX := by rw [← hbd1, ← hbd2]; exact res.2
    ⟨f, fun c ↦ by
      cases c with
      | inl c => exact isLocallyValid_of_map_eq rfl (g.isSemiarcLabeling (.inl c))
      | inr i =>
        fin_cases i
        · exact (CrossingIncidence.isLocallyValid_pos_iff rfl f).mpr hleft.1
        · exact (CrossingIncidence.isLocallyValid_pos_iff rfl f).mpr hleft.2.1
        · exact (CrossingIncidence.isLocallyValid_pos_iff rfl f).mpr hleft.2.2⟩
  left_inv f := by
    ext s; cases s with
    | inl _ => rfl
    | inr i =>
      have h0 : f (.inl inB.2.1) = underAct (f (.inr 0)) (f (.inl inB.1)) ∧
          f (.inr 1) = overAct (f (.inl inB.1)) (f (.inr 0)) :=
        (CrossingIncidence.isLocallyValid_pos_iff rfl f).mp (f.isSemiarcLabeling (.inr 0))
      have h2 : f (.inr 2) = underAct (f (.inl outB.1)) (f (.inr 0)) ∧
          f (.inl outB.2.1) = overAct (f (.inr 0)) (f (.inl outB.1)) :=
        (CrossingIncidence.isLocallyValid_pos_iff rfl f).mp (f.isSemiarcLabeling (.inr 2))
      have hy : (underEquiv (f (.inl inB.1))).symm (f (.inl inB.2.1)) = f (.inr 0) := by
        rw [h0.1, underEquiv_symm_underAct]
      fin_cases i
      · exact hy
      · change overAct (f (.inl inB.1))
            ((underEquiv (f (.inl inB.1))).symm (f (.inl inB.2.1))) = f (.inr 1)
        rw [hy]; exact h0.2.symm
      · change underAct (f (.inl outB.1))
            ((underEquiv (f (.inl inB.1))).symm (f (.inl inB.2.1))) = f (.inr 2)
        rw [hy]; exact h2.1.symm
  right_inv g := by
    ext s; cases s with
    | inl _ => rfl
    | inr i =>
      have h0 : g (.inl inB.2.2) = underAct (g (.inr 0)) (g (.inl inB.2.1)) ∧
          g (.inr 1) = overAct (g (.inl inB.2.1)) (g (.inr 0)) :=
        (CrossingIncidence.isLocallyValid_pos_iff rfl g).mp (g.isSemiarcLabeling (.inr 0))
      have h1 : g (.inr 0) = underAct (g (.inl outB.1)) (g (.inl inB.1)) ∧
          g (.inr 2) = overAct (g (.inl inB.1)) (g (.inl outB.1)) :=
        (CrossingIncidence.isLocallyValid_pos_iff rfl g).mp (g.isSemiarcLabeling (.inr 1))
      have hy : underAct ((underEquiv (g (.inl inB.1))).symm (g (.inl inB.2.1)))
          (g (.inl inB.1)) = g (.inl inB.2.1) := underAct_underEquiv_symm _ _
      fin_cases i
      · exact h1.1.symm
      · change overAct (underAct ((underEquiv (g (.inl inB.1))).symm (g (.inl inB.2.1)))
            (g (.inl inB.1))) (underAct (g (.inl outB.1)) (g (.inl inB.1))) = g (.inr 1)
        rw [hy, ← h1.1]; exact h0.2.symm
      · exact h1.2.symm

/-- Every elementary oriented Reidemeister move induces a bijection on semiarc $X$-labelings
for any biquandle `X`. -/
noncomputable def ReidemeisterMove.semiarcLabelingEquiv {D₁ D₂ : OrientedDiagram}
    (m : ReidemeisterMove D₁ D₂) (X : Type*) [Biquandle X] :
    D₁.SemiarcLabeling X ≃ D₂.SemiarcLabeling X := by
  cases m with
  | iso e => exact e.semiarcLabelingEquiv X
  | r1 v _ _ =>
    cases v
    · exact r1LiftEquiv _ (fun g ↦ CrossingIncidence.isLocallyValid_pos_iff rfl g)
        (reidemeister1RightPosEquiv X) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩)
    · exact r1LiftEquiv _ (fun g ↦ CrossingIncidence.isLocallyValid_neg_iff rfl g)
        (reidemeister1RightNegEquiv X) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩)
    · exact r1LiftEquiv _ (fun g ↦ CrossingIncidence.isLocallyValid_pos_iff rfl g)
        (reidemeister1LeftPosEquiv X) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩)
    · exact r1LiftEquiv _ (fun g ↦ CrossingIncidence.isLocallyValid_neg_iff rfl g)
        (reidemeister1LeftNegEquiv X) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩)
  | r2 v _ _ _ =>
    cases v
    · exact r2LiftEquiv _ (fun g ↦ and_congr (CrossingIncidence.isLocallyValid_pos_iff rfl g)
        (CrossingIncidence.isLocallyValid_neg_iff rfl g))
        (reidemeister2ParPosNegEquiv X) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩)
    · exact r2LiftEquiv _ (fun g ↦ and_congr (CrossingIncidence.isLocallyValid_neg_iff rfl g)
        (CrossingIncidence.isLocallyValid_pos_iff rfl g))
        (reidemeister2ParNegPosEquiv X) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩)
    · exact r2LiftEquiv _ (fun g ↦ and_congr (CrossingIncidence.isLocallyValid_pos_iff rfl g)
        (CrossingIncidence.isLocallyValid_neg_iff rfl g))
        (reidemeister2AntiPosNegEquiv X) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩)
    · exact r2LiftEquiv _ (fun g ↦ and_congr (CrossingIncidence.isLocallyValid_pos_iff rfl g)
        (CrossingIncidence.isLocallyValid_neg_iff rfl g))
        (reidemeister2AntiNegPosEquiv X) (fun _ ↦ rfl) (fun _ ↦ ⟨rfl, rfl⟩)
  | r3Pos inB outB extInc => exact r3PosLiftEquiv inB outB extInc

/-- **Reidemeister invariance of the biquandle counting invariant**: Reidemeister-equivalent
oriented link diagrams have equal counting invariants $\Phi_X^{\mathbb{Z}}(D_1) =
\Phi_X^{\mathbb{Z}}(D_2)$ for every finite biquandle `X`. -/
theorem countingInvariant_eq_of_isReidemeisterEquivalent {D₁ D₂ : OrientedDiagram}
    (h : IsReidemeisterEquivalent D₁ D₂) (X : Type*) [Biquandle X] [Fintype X] [DecidableEq X] :
    countingInvariant D₁ X = countingInvariant D₂ X := by
  induction h with
  | rel _ _ hm => obtain ⟨m⟩ := hm; exact Fintype.card_congr (m.semiarcLabelingEquiv X)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end GlobalReidemeisterLift

/-! ### Component-Parity Counting Formulas for $X_1$ and $X_2$ -/

section ComponentParity

/-- Consistency of a component-wise assignment `f : (i : Fin c) → Fin (k i + 1) → X` along `c`
link components whose `i`-th component traverses `k i` crossing endpoints under a biquandle
structure `B`: every crossing step transforms the semiarc label by forward or inverse `B.overAct`
or `B.underAct` against some crossing label `y : X` (matching all four over/under strands of
positive and negative crossings in `CrossingIncidence.IsLocallyValid`), and each component closes
up with `f i (Fin.last (k i)) = f i 0`. -/
@[expose] def IsConsistentComponentLabeling {X : Type*} {c : ℕ} (B : BiquandleStruct X)
    (k : Fin c → ℕ) (f : (i : Fin c) → Fin (k i + 1) → X) : Prop :=
  ∀ i : Fin c,
    (∀ j : Fin (k i), ∃ y : X,
      f i j.succ = B.overAct (f i j.castSucc) y ∨ f i j.succ = B.underAct (f i j.castSucc) y ∨
      f i j.castSucc = B.overAct (f i j.succ) y ∨ f i j.castSucc = B.underAct (f i j.succ) y) ∧
    f i (Fin.last (k i)) = f i 0

/-- Definitional unfolding of `PaperLib.Biquandle.IsConsistentComponentLabeling`. -/
theorem isConsistentComponentLabeling_def {X : Type*} {c : ℕ} (B : BiquandleStruct X)
    (k : Fin c → ℕ) (f : (i : Fin c) → Fin (k i + 1) → X) :
    IsConsistentComponentLabeling B k f = (∀ i : Fin c,
      (∀ j : Fin (k i), ∃ y : X,
        f i j.succ = B.overAct (f i j.castSucc) y ∨ f i j.succ = B.underAct (f i j.castSucc) y ∨
        f i j.castSucc = B.overAct (f i j.succ) y ∨ f i j.castSucc = B.underAct (f i j.succ) y) ∧
      f i (Fin.last (k i)) = f i 0) := rfl

@[grind =] theorem isConsistentComponentLabeling_iff {X : Type*} {c : ℕ}
    (B : BiquandleStruct X) (k : Fin c → ℕ) (f : (i : Fin c) → Fin (k i + 1) → X) :
    IsConsistentComponentLabeling B k f ↔ ∀ i : Fin c,
      (∀ j : Fin (k i), ∃ y : X,
        f i j.succ = B.overAct (f i j.castSucc) y ∨ f i j.succ = B.underAct (f i j.castSucc) y ∨
        f i j.castSucc = B.overAct (f i j.succ) y ∨ f i j.castSucc = B.underAct (f i j.succ) y) ∧
      f i (Fin.last (k i)) = f i 0 := Iff.rfl

/-- Decidability of `IsConsistentComponentLabeling` for finite carriers with decidable equality. -/
instance instDecidableIsConsistentComponentLabeling {X : Type*} [Fintype X] [DecidableEq X]
    {c : ℕ} (B : BiquandleStruct X) (k : Fin c → ℕ)
    (f : (i : Fin c) → Fin (k i + 1) → X) : Decidable (IsConsistentComponentLabeling B k f) := by
  unfold IsConsistentComponentLabeling; infer_instance

/-- Type of consistent component semiarc labelings along `c` components with `k i` crossing
endpoints on component `i` for a biquandle structure `B`. -/
@[expose] def ConsistentComponentLabeling {X : Type*} {c : ℕ} (B : BiquandleStruct X)
    (k : Fin c → ℕ) : Type _ :=
  {f : (i : Fin c) → Fin (k i + 1) → X // IsConsistentComponentLabeling B k f}

/-- Finiteness of `ConsistentComponentLabeling B k` for finite carriers with decidable equality. -/
instance instFintypeConsistentComponentLabeling {X : Type*} [Fintype X] [DecidableEq X]
    {c : ℕ} (B : BiquandleStruct X) (k : Fin c → ℕ) :
    Fintype (ConsistentComponentLabeling B k) := Subtype.fintype _

private theorem fin_const_of_succ {α : Type*} {m : ℕ} {g : Fin (m + 1) → α}
    (hg : ∀ j : Fin m, g j.succ = g j.castSucc) (t : Fin (m + 1)) : g t = g 0 := by
  induction t using Fin.induction with
  | zero => rfl
  | succ j ih => rw [hg j, ih]

private def parityFin2 (n : ℕ) : Fin 2 := Fin.ofNat 2 n

private theorem parityFin2_zero : parityFin2 0 = 0 := rfl

private theorem parityFin2_succ (n : ℕ) : parityFin2 (n + 1) = parityFin2 n + 1 := by
  apply Fin.ext; simp [parityFin2, Fin.val_add]

private theorem parityFin2_eq_zero_iff (n : ℕ) : parityFin2 n = 0 ↔ Even n := by
  rw [Fin.ext_iff, parityFin2, Fin.val_ofNat, Fin.val_zero, Nat.even_iff]

private theorem fin2_eq_add_parity_of_succ {m : ℕ} {g : Fin (m + 1) → Fin 2}
    (hg : ∀ j : Fin m, g j.succ = g j.castSucc + 1) (t : Fin (m + 1)) :
    g t = g 0 + parityFin2 t.val := by
  induction t using Fin.induction with
  | zero => simp [parityFin2_zero]
  | succ j ih => rw [hg j, ih, Fin.val_castSucc, Fin.val_succ, parityFin2_succ, add_assoc]

private lemma fin2_eq_add_one_of_eq_add_one {a b : Fin 2} (h : a = b + 1) : b = a + 1 := by
  fin_cases a <;> fin_cases b <;> simp_all

/-- On a `c`-component diagram with `k i` crossing endpoints on component `i`, the trivial
two-element biquandle `twoElemBiquandle₁` ($X_1$) admits $2^c$ consistent component labelings. -/
theorem card_consistentComponentLabeling_twoElemBiquandle₁ {c : ℕ} (k : Fin c → ℕ) :
    Fintype.card (ConsistentComponentLabeling twoElemBiquandle₁ k) = 2 ^ c := by
  have e : ConsistentComponentLabeling twoElemBiquandle₁ k ≃ (Fin c → Fin 2) :=
    { toFun := fun f i ↦ f.1 i 0
      invFun := fun a ↦ ⟨fun i _ ↦ a i, fun i ↦ ⟨fun _ ↦ ⟨0, Or.inl rfl⟩, rfl⟩⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun i ↦ funext fun t ↦ (fin_const_of_succ (fun j ↦
        by rcases (f.2 i).1 j with ⟨_, h | h | h | h⟩ <;> first | exact h | exact h.symm) t).symm
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- On a `c`-component diagram where every component traverses an even number `k i` of crossing
endpoints, `twoElemBiquandle₂` ($X_2$) admits $2^c$ consistent component semiarc labelings. -/
theorem card_consistentComponentLabeling_twoElemBiquandle₂_of_even {c : ℕ} (k : Fin c → ℕ)
    (hk : ∀ i : Fin c, Even (k i)) :
    Fintype.card (ConsistentComponentLabeling twoElemBiquandle₂ k) = 2 ^ c := by
  have e : ConsistentComponentLabeling twoElemBiquandle₂ k ≃ (Fin c → Fin 2) :=
    { toFun := fun f i ↦ f.1 i 0
      invFun := fun a ↦ ⟨fun i t ↦ a i + parityFin2 t.val, fun i ↦
        ⟨fun j ↦ ⟨0, Or.inl (by simp [twoElemBiquandle₂_overAct, parityFin2_succ, add_assoc])⟩,
         by simp [(parityFin2_eq_zero_iff (k i)).mpr (hk i), parityFin2_zero]⟩⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun i ↦ funext fun t ↦
        (fin2_eq_add_parity_of_succ (fun j ↦ by
          rcases (f.2 i).1 j with ⟨_, h | h | h | h⟩ <;>
            first | exact h | exact fin2_eq_add_one_of_eq_add_one h) t).symm
      right_inv := fun a ↦ by funext i; simp [parityFin2_zero] }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- On a `c`-component diagram with a component traversing an odd number of crossing endpoints,
`twoElemBiquandle₂` ($X_2$) admits no consistent component semiarc labelings. -/
theorem card_consistentComponentLabeling_twoElemBiquandle₂_of_not_even {c : ℕ}
    (k : Fin c → ℕ) (hk : ¬ ∀ i : Fin c, Even (k i)) :
    Fintype.card (ConsistentComponentLabeling twoElemBiquandle₂ k) = 0 := by
  have hEmpty : IsEmpty (ConsistentComponentLabeling twoElemBiquandle₂ k) :=
    ⟨fun f ↦ hk fun i ↦ by
      have hstep : ∀ j : Fin (k i), f.1 i j.succ = f.1 i j.castSucc + 1 := fun j ↦ by
        rcases (f.2 i).1 j with ⟨_, h | h | h | h⟩ <;>
          first | exact h | exact fin2_eq_add_one_of_eq_add_one h
      have hlast := fin2_eq_add_parity_of_succ hstep (Fin.last (k i))
      rw [(f.2 i).2, Fin.val_last] at hlast
      exact (parityFin2_eq_zero_iff (k i)).mp
        (add_left_cancel (hlast.symm.trans (add_zero _).symm))⟩
  exact @Fintype.card_eq_zero _ _ hEmpty

end ComponentParity

/-! ### Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

private def singlePosCrossingDiagram : OrientedDiagram where
  Semiarc := Fin 4
  Crossing := Unit
  inc _ := ⟨0, 1, 2, 3, true⟩

/-- Positive non-vacuity witness: for every nontrivial biquandle `X`, there exists an oriented link
diagram admitting a non-constant valid semiarc $X$-labeling. -/
theorem exists_nontrivial_isSemiarcLabeling (X : Type*) [Biquandle X] [Nontrivial X] :
    ∃ (D : OrientedDiagram) (f : D.Semiarc → X),
      D.IsSemiarcLabeling f ∧ ∃ s₁ s₂ : D.Semiarc, f s₁ ≠ f s₂ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  refine ⟨singlePosCrossingDiagram, ![underAct b a, b, a, overAct a b], ?_,
    (1 : Fin 4), (2 : Fin 4), hab.symm⟩
  intro _
  exact (CrossingIncidence.isLocallyValid_pos_iff rfl _).mpr ⟨rfl, rfl⟩

/-- Negative non-tautology witness: for every nontrivial biquandle `X`, there exists an oriented
link diagram and a semiarc assignment that fails to be a valid semiarc $X$-labeling. -/
theorem exists_nontrivial_not_isSemiarcLabeling (X : Type*) [Biquandle X] [Nontrivial X] :
    ∃ (D : OrientedDiagram) (f : D.Semiarc → X), ¬ D.IsSemiarcLabeling f := by
  obtain ⟨x, _, _⟩ := exists_pair_ne X
  obtain ⟨u, hu⟩ := exists_ne (underAct x x)
  refine ⟨singlePosCrossingDiagram, ![u, x, x, x], fun h ↦ hu ?_⟩
  exact ((CrossingIncidence.isLocallyValid_pos_iff rfl _).mp (h ())).1

end Witnesses

end PaperLib.Biquandle

