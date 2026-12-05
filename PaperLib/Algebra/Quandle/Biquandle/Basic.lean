module

public import PaperLib.Algebra.Quandle.Constructions
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Biquandles, Morphisms, Standard Families, and Finite Operation Tables

This module develops the algebraic foundations of biquandles in the right-acting exponential and
subscript convention $(x, y) \mapsto x^y$ and $(x, y) \mapsto x_y$: the biquandle axioms and
decidability on finite carriers, diagonal bijectivity and switch equivalences, homomorphisms and
isomorphisms (with automatic preservation of all four inverse operations), the exact correspondence
with quandles having trivial under-action, standard families (trivial, constant-action, $n$-fold
conjugation, and Alexander biquandles), finite block operation matrices, the complete classification
of two-element biquandles, and the three-element dihedral biquandle.

## Main declarations

- `PaperLib.Biquandle.IsBiquandle`, `PaperLib.Biquandle.isBiquandle_iff`,
  `PaperLib.Biquandle.instDecidableIsBiquandle`,
  `PaperLib.Biquandle.IsBiquandle.eq_of_overAct_eq_underAct`,
  `PaperLib.Biquandle.IsBiquandle.bijective_diag`, `PaperLib.Biquandle.IsBiquandle.overEquiv`,
  `PaperLib.Biquandle.IsBiquandle.underEquiv`, `PaperLib.Biquandle.IsBiquandle.switchEquiv`,
  `PaperLib.Biquandle.IsBiquandle.diagEquiv`: biquandle axioms on raw binary operations, diagonal
  bijectivity, and derived equivalences.
- `PaperLib.Biquandle`, `PaperLib.Biquandle.BiquandleStruct`,
  `PaperLib.Biquandle.BiquandleStruct.IsBiquandle`,
  `PaperLib.Biquandle.BiquandleStruct.toBiquandle`,
  `PaperLib.Biquandle.toStruct`, `PaperLib.Biquandle.IsBiquandleHom`,
  `PaperLib.Biquandle.BiquandleHom`, `PaperLib.Biquandle.BiquandleEquiv`: bundled typeclass, raw
  operation pairs, biquandle homomorphisms, and biquandle isomorphisms.
- `PaperLib.Biquandle.isBiquandle_ofQuandle`, `PaperLib.Biquandle.OfQuandle`,
  `PaperLib.Biquandle.OfQuandle.instBiquandle`, `PaperLib.Biquandle.toQuandle`: exact
  correspondence between left-action quandles and biquandles with trivial under-action.
- `PaperLib.Biquandle.Trivial`, `PaperLib.Biquandle.ConstAction`,
  `PaperLib.Biquandle.isBiquandle_constAction_iff`, `PaperLib.Biquandle.ConjN`,
  `PaperLib.Biquandle.conjNZeroEquivTrivial`, `PaperLib.Biquandle.conjNOneEquivOfQuandleConj`,
  `PaperLib.Biquandle.Alexander`, `PaperLib.Biquandle.alexanderOneEquivOfQuandle`: standard
  biquandle families.
- `PaperLib.Biquandle.BiquandleStruct.toBlockMatrix`,
  `PaperLib.Biquandle.BiquandleStruct.ofBlockMatrix`,
  `PaperLib.Biquandle.BiquandleStruct.blockMatrixEquiv`,
  `PaperLib.Biquandle.BiquandleStruct.toOneIndexedMatrix`, `PaperLib.Biquandle.twoElemBiquandle₁`,
  `PaperLib.Biquandle.twoElemBiquandle₂`, `PaperLib.Biquandle.isBiquandle_fin2_iff`,
  `PaperLib.Biquandle.dihedral3Biquandle`, `PaperLib.Biquandle.dihedral3Biquandle_isBiquandle`,
  `PaperLib.Biquandle.dihedral3EquivOfQuandle`, `PaperLib.Biquandle.exists_nontrivial_isBiquandle`,
  `PaperLib.Biquandle.exists_nontrivial_not_isBiquandle`: block operation matrices, classification
  on `Fin 2`, the dihedral biquandle on `Fin 3`, and `[Nontrivial]` witnesses.
-/

public section

open scoped Quandles

namespace PaperLib

/-! ### Biquandle Axioms on Raw Binary Operations -/

/-- A pair of binary operations `overAct` ($x^y$) and `underAct` ($y_x$) on a type `X` forms a
**biquandle** if for all $x, y, z \in X$:
(i) $x^x = x_x$;
(ii) the maps $x \mapsto x^y$, $y \mapsto y_x$, and $(x, y) \mapsto (y_x, x^y)$ are bijective;
(iii) the three exchange laws $(x^y)^{(z^y)} = (x^z)^{(y_z)}$,
$(x^y)_{(z^y)} = (x_z)^{(y_z)}$, and $(x_y)_{(z_y)} = (x_z)_{(y^z)}$ hold. -/
@[expose] def Biquandle.IsBiquandle {X : Type*} (overAct underAct : X → X → X) : Prop :=
  (∀ x : X, overAct x x = underAct x x) ∧
    ((∀ y : X, Function.Bijective (fun x ↦ overAct x y)) ∧
      (∀ x : X, Function.Bijective (fun y ↦ underAct y x)) ∧
      Function.Bijective (fun p : X × X ↦ (underAct p.2 p.1, overAct p.1 p.2))) ∧
    ((∀ x y z : X, overAct (overAct x y) (overAct z y) = overAct (overAct x z) (underAct y z)) ∧
      (∀ x y z : X,
        underAct (overAct x y) (overAct z y) = overAct (underAct x z) (underAct y z)) ∧
      (∀ x y z : X,
        underAct (underAct x y) (underAct z y) = underAct (underAct x z) (overAct y z)))

/-- Typeclass equipping a carrier `X` with a biquandle structure (`overAct` $x^y$ and
`underAct` $y_x$ satisfying `PaperLib.Biquandle.IsBiquandle`). -/
class Biquandle (X : Type*) where
  /-- Over-action $(x, y) \mapsto x^y$. -/
  overAct : X → X → X
  /-- Under-action $(y, x) \mapsto y_x$. -/
  underAct : X → X → X
  /-- Proof that `overAct` and `underAct` satisfy the biquandle axioms. -/
  isBiquandle : Biquandle.IsBiquandle overAct underAct

namespace Biquandle

section RawAxioms

variable {X : Type*} {overAct underAct : X → X → X}

/-- Definitional unfolding of `PaperLib.Biquandle.IsBiquandle`. -/
theorem isBiquandle_def (overAct underAct : X → X → X) :
    IsBiquandle overAct underAct =
      ((∀ x : X, overAct x x = underAct x x) ∧
        ((∀ y : X, Function.Bijective (fun x ↦ overAct x y)) ∧
          (∀ x : X, Function.Bijective (fun y ↦ underAct y x)) ∧
          Function.Bijective (fun p : X × X ↦ (underAct p.2 p.1, overAct p.1 p.2))) ∧
        ((∀ x y z : X,
            overAct (overAct x y) (overAct z y) = overAct (overAct x z) (underAct y z)) ∧
          (∀ x y z : X,
            underAct (overAct x y) (overAct z y) = overAct (underAct x z) (underAct y z)) ∧
          (∀ x y z : X,
            underAct (underAct x y) (underAct z y) = underAct (underAct x z) (overAct y z)))) :=
  rfl

/-- Characterization of `PaperLib.Biquandle.IsBiquandle` via its three axiom groups. -/
@[grind =] theorem isBiquandle_iff (overAct underAct : X → X → X) :
    IsBiquandle overAct underAct ↔
      (∀ x : X, overAct x x = underAct x x) ∧
        ((∀ y : X, Function.Bijective (fun x ↦ overAct x y)) ∧
          (∀ x : X, Function.Bijective (fun y ↦ underAct y x)) ∧
          Function.Bijective (fun p : X × X ↦ (underAct p.2 p.1, overAct p.1 p.2))) ∧
        ((∀ x y z : X,
            overAct (overAct x y) (overAct z y) = overAct (overAct x z) (underAct y z)) ∧
          (∀ x y z : X,
            underAct (overAct x y) (overAct z y) = overAct (underAct x z) (underAct y z)) ∧
          (∀ x y z : X,
            underAct (underAct x y) (underAct z y) = underAct (underAct x z) (overAct y z))) :=
  Iff.rfl

/-- Computable decidability of `Biquandle.IsBiquandle` on finite carriers. -/
instance instDecidableIsBiquandle [Fintype X] [DecidableEq X] (overAct underAct : X → X → X) :
    Decidable (IsBiquandle overAct underAct) := by
  unfold IsBiquandle Function.Bijective Function.Injective Function.Surjective
  infer_instance

namespace IsBiquandle

/-- Diagonal identity $x^x = x_x$ from `IsBiquandle`. -/
theorem diag_eq (h : IsBiquandle overAct underAct) (x : X) : overAct x x = underAct x x := h.1 x

/-- Bijectivity of $x \mapsto x^y$ from `IsBiquandle`. -/
theorem bijective_overAct (h : IsBiquandle overAct underAct) (y : X) :
    Function.Bijective (fun x ↦ overAct x y) := h.2.1.1 y

/-- Bijectivity of $y \mapsto y_x$ from `IsBiquandle`. -/
theorem bijective_underAct (h : IsBiquandle overAct underAct) (x : X) :
    Function.Bijective (fun y ↦ underAct y x) := h.2.1.2.1 x

/-- Bijectivity of the switch map $(x, y) \mapsto (y_x, x^y)$ from `IsBiquandle`. -/
theorem bijective_switch (h : IsBiquandle overAct underAct) :
    Function.Bijective (fun p : X × X ↦ (underAct p.2 p.1, overAct p.1 p.2)) := h.2.1.2.2

/-- First exchange law $(x^y)^{(z^y)} = (x^z)^{(y_z)}$ from `IsBiquandle`. -/
theorem exchange_over_over (h : IsBiquandle overAct underAct) (x y z : X) :
    overAct (overAct x y) (overAct z y) = overAct (overAct x z) (underAct y z) := h.2.2.1 x y z

/-- Second exchange law $(x^y)_{(z^y)} = (x_z)^{(y_z)}$ from `IsBiquandle`. -/
theorem exchange_over_under (h : IsBiquandle overAct underAct) (x y z : X) :
    underAct (overAct x y) (overAct z y) = overAct (underAct x z) (underAct y z) := h.2.2.2.1 x y z

/-- Third exchange law $(x_y)_{(z_y)} = (x_z)_{(y^z)}$ from `IsBiquandle`. -/
theorem exchange_under_under (h : IsBiquandle overAct underAct) (x y z : X) :
    underAct (underAct x y) (underAct z y) = underAct (underAct x z) (overAct y z) :=
  h.2.2.2.2 x y z

/-- In any biquandle, if $a^b = b_a$ then $a = b$. -/
theorem eq_of_overAct_eq_underAct (h : IsBiquandle overAct underAct) {a b : X}
    (hab : overAct a b = underAct b a) : a = b := by
  have h1 : underAct (overAct b b) (overAct a b) = underAct (underAct b a) (overAct a b) := by
    rw [h.exchange_over_under b b a, h.diag_eq (underAct b a), hab]
  have h2 : overAct b b = overAct a b := (h.bijective_underAct (overAct a b)).1 h1 |>.trans hab.symm
  exact ((h.bijective_overAct b).1 h2).symm

/-- In any biquandle, the diagonal map $x \mapsto x^x$ ($= x_x$) is bijective. -/
theorem bijective_diag (h : IsBiquandle overAct underAct) :
    Function.Bijective (fun x ↦ overAct x x) := by
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · have hp :
        (fun p : X × X ↦ (underAct p.2 p.1, overAct p.1 p.2)) (x, x) =
          (fun p : X × X ↦ (underAct p.2 p.1, overAct p.1 p.2)) (y, y) :=
      Prod.ext ((h.diag_eq x).symm.trans (hxy.trans (h.diag_eq y))) hxy
    exact congrArg Prod.fst (h.bijective_switch.1 hp)
  · obtain ⟨⟨a, b⟩, hab⟩ := h.bijective_switch.2 (z, z)
    have hba : underAct b a = z := congrArg Prod.fst hab
    have hab' : overAct a b = z := congrArg Prod.snd hab
    have heq : a = b := h.eq_of_overAct_eq_underAct (hab'.trans hba.symm)
    exact ⟨a, by rwa [← heq] at hab'⟩

/-- Over-action equivalence $x \mapsto x^y$ induced by `IsBiquandle`. -/
@[expose] noncomputable def overEquiv (h : IsBiquandle overAct underAct) (y : X) : X ≃ X :=
  Equiv.ofBijective (fun x ↦ overAct x y) (h.bijective_overAct y)

/-- Under-action equivalence $y \mapsto y_x$ induced by `IsBiquandle`. -/
@[expose] noncomputable def underEquiv (h : IsBiquandle overAct underAct) (x : X) : X ≃ X :=
  Equiv.ofBijective (fun y ↦ underAct y x) (h.bijective_underAct x)

/-- Switch equivalence $(x, y) \mapsto (y_x, x^y)$ on $X \times X$ induced by `IsBiquandle`. -/
@[expose] noncomputable def switchEquiv (h : IsBiquandle overAct underAct) : X × X ≃ X × X :=
  Equiv.ofBijective (fun p : X × X ↦ (underAct p.2 p.1, overAct p.1 p.2)) h.bijective_switch

/-- Diagonal equivalence $x \mapsto x^x$ ($= x_x$) induced by `IsBiquandle`. -/
@[expose] noncomputable def diagEquiv (h : IsBiquandle overAct underAct) : X ≃ X :=
  Equiv.ofBijective (fun x ↦ overAct x x) h.bijective_diag

@[simp, grind =] theorem overEquiv_apply (h : IsBiquandle overAct underAct) (x y : X) :
    h.overEquiv y x = overAct x y := rfl

@[simp, grind =] theorem underEquiv_apply (h : IsBiquandle overAct underAct) (y x : X) :
    h.underEquiv x y = underAct y x := rfl

@[simp, grind =] theorem switchEquiv_apply (h : IsBiquandle overAct underAct) (p : X × X) :
    h.switchEquiv p = (underAct p.2 p.1, overAct p.1 p.2) := rfl

@[simp, grind =] theorem diagEquiv_apply (h : IsBiquandle overAct underAct) (x : X) :
    h.diagEquiv x = overAct x x := rfl

end IsBiquandle
end RawAxioms

/-! ### Typeclass Accessors and Derived Equivalences -/

section TypeclassAPI

variable {X : Type*} [Biquandle X]

/-- Diagonal identity $x^x = x_x$ in a biquandle `X`. -/
theorem diag_eq (x : X) : overAct x x = underAct x x := (isBiquandle (X := X)).diag_eq x

/-- Bijectivity of $x \mapsto x^y$ in a biquandle `X`. -/
theorem bijective_overAct (y : X) : Function.Bijective (fun x : X ↦ overAct x y) :=
  (isBiquandle (X := X)).bijective_overAct y

/-- Bijectivity of $y \mapsto y_x$ in a biquandle `X`. -/
theorem bijective_underAct (x : X) : Function.Bijective (fun y : X ↦ underAct y x) :=
  (isBiquandle (X := X)).bijective_underAct x

/-- Bijectivity of the switch map $(x, y) \mapsto (y_x, x^y)$ in a biquandle `X`. -/
theorem bijective_switch :
    Function.Bijective (fun p : X × X ↦ (underAct p.2 p.1, overAct p.1 p.2)) :=
  (isBiquandle (X := X)).bijective_switch

/-- Bijectivity of the diagonal map $x \mapsto x^x$ in a biquandle `X`. -/
theorem bijective_diag : Function.Bijective (fun x : X ↦ overAct x x) :=
  (isBiquandle (X := X)).bijective_diag

/-- First exchange law $(x^y)^{(z^y)} = (x^z)^{(y_z)}$ in a biquandle `X`. -/
theorem exchange_over_over (x y z : X) :
    overAct (overAct x y) (overAct z y) = overAct (overAct x z) (underAct y z) :=
  (isBiquandle (X := X)).exchange_over_over x y z

/-- Second exchange law $(x^y)_{(z^y)} = (x_z)^{(y_z)}$ in a biquandle `X`. -/
theorem exchange_over_under (x y z : X) :
    underAct (overAct x y) (overAct z y) = overAct (underAct x z) (underAct y z) :=
  (isBiquandle (X := X)).exchange_over_under x y z

/-- Third exchange law $(x_y)_{(z_y)} = (x_z)_{(y^z)}$ in a biquandle `X`. -/
theorem exchange_under_under (x y z : X) :
    underAct (underAct x y) (underAct z y) = underAct (underAct x z) (overAct y z) :=
  (isBiquandle (X := X)).exchange_under_under x y z

/-- If $a^b = b_a$ in a biquandle `X`, then $a = b$. -/
theorem eq_of_overAct_eq_underAct {a b : X} (hab : overAct a b = underAct b a) : a = b :=
  (isBiquandle (X := X)).eq_of_overAct_eq_underAct hab

/-- Over-action equivalence $x \mapsto x^y$ on a biquandle `X`. -/
@[expose] noncomputable def overEquiv (y : X) : X ≃ X := (isBiquandle (X := X)).overEquiv y

/-- Under-action equivalence $y \mapsto y_x$ on a biquandle `X`. -/
@[expose] noncomputable def underEquiv (x : X) : X ≃ X := (isBiquandle (X := X)).underEquiv x

variable (X) in
/-- Switch equivalence $(x, y) \mapsto (y_x, x^y)$ on $X \times X$ for a biquandle `X`. -/
@[expose] noncomputable def switchEquiv : X × X ≃ X × X := (isBiquandle (X := X)).switchEquiv

variable (X) in
/-- Diagonal equivalence $x \mapsto x^x$ ($= x_x$) on a biquandle `X`. -/
@[expose] noncomputable def diagEquiv : X ≃ X := (isBiquandle (X := X)).diagEquiv

@[simp, grind =] theorem overEquiv_apply (x y : X) : overEquiv y x = overAct x y := rfl

@[simp, grind =] theorem overAct_overEquiv_symm (x y : X) : overAct ((overEquiv y).symm x) y = x :=
  (overEquiv y).apply_symm_apply x

@[simp, grind =] theorem overEquiv_symm_overAct (x y : X) : (overEquiv y).symm (overAct x y) = x :=
  (overEquiv y).symm_apply_apply x

@[simp, grind =] theorem underEquiv_apply (y x : X) : underEquiv x y = underAct y x := rfl

@[simp, grind =] theorem underAct_underEquiv_symm (y x : X) :
    underAct ((underEquiv x).symm y) x = y := (underEquiv x).apply_symm_apply y

@[simp, grind =] theorem underEquiv_symm_underAct (y x : X) :
    (underEquiv x).symm (underAct y x) = y := (underEquiv x).symm_apply_apply y

@[simp, grind =] theorem switchEquiv_apply (p : X × X) :
    switchEquiv X p = (underAct p.2 p.1, overAct p.1 p.2) := rfl

@[simp, grind =] theorem underAct_switchEquiv_symm (p : X × X) :
    underAct ((switchEquiv X).symm p).2 ((switchEquiv X).symm p).1 = p.1 :=
  congrArg Prod.fst ((switchEquiv X).apply_symm_apply p)

@[simp, grind =] theorem overAct_switchEquiv_symm (p : X × X) :
    overAct ((switchEquiv X).symm p).1 ((switchEquiv X).symm p).2 = p.2 :=
  congrArg Prod.snd ((switchEquiv X).apply_symm_apply p)

@[simp, grind =] theorem switchEquiv_symm_pair (x y : X) :
    (switchEquiv X).symm (underAct y x, overAct x y) = (x, y) :=
  (switchEquiv X).symm_apply_apply (x, y)

@[simp, grind =] theorem diagEquiv_apply (x : X) : diagEquiv X x = overAct x x := rfl

@[simp, grind =] theorem overAct_diagEquiv_symm (x : X) :
    overAct ((diagEquiv X).symm x) ((diagEquiv X).symm x) = x := (diagEquiv X).apply_symm_apply x

@[simp, grind =] theorem underAct_diagEquiv_symm (x : X) :
    underAct ((diagEquiv X).symm x) ((diagEquiv X).symm x) = x :=
  (diag_eq _).symm.trans (overAct_diagEquiv_symm x)

@[simp, grind =] theorem diagEquiv_symm_overAct (x : X) : (diagEquiv X).symm (overAct x x) = x :=
  (diagEquiv X).symm_apply_apply x

@[simp, grind =] theorem diagEquiv_symm_underAct (x : X) : (diagEquiv X).symm (underAct x x) = x :=
  by rw [← diag_eq x, diagEquiv_symm_overAct]

end TypeclassAPI

/-! ### Bundled Raw Operation Pairs (`BiquandleStruct`) -/

/-- A pair of binary operations `(overAct, underAct)` on a type `X`, not yet assumed to satisfy
the biquandle axioms. -/
@[ext]
structure BiquandleStruct (X : Type*) where
  /-- Over-action $(x, y) \mapsto x^y$. -/
  overAct : X → X → X
  /-- Under-action $(y, x) \mapsto y_x$. -/
  underAct : X → X → X

namespace BiquandleStruct

variable {X : Type*}

/-- A `BiquandleStruct X` satisfies the biquandle axioms when `Biquandle.IsBiquandle` holds for
its operations. -/
@[expose]
def IsBiquandle (B : BiquandleStruct X) : Prop := Biquandle.IsBiquandle B.overAct B.underAct

/-- Definitional unfolding of `BiquandleStruct.IsBiquandle`. -/
theorem isBiquandle_def (B : BiquandleStruct X) :
    B.IsBiquandle = Biquandle.IsBiquandle B.overAct B.underAct := rfl

/-- Characterization of `BiquandleStruct.IsBiquandle` via `Biquandle.IsBiquandle`. -/
@[simp, grind =] theorem isBiquandle_iff (B : BiquandleStruct X) :
    B.IsBiquandle ↔ Biquandle.IsBiquandle B.overAct B.underAct := Iff.rfl

/-- Computable decidability of `BiquandleStruct.IsBiquandle` on finite carriers. -/
instance instDecidableIsBiquandle [Fintype X] [DecidableEq X] (B : BiquandleStruct X) :
    Decidable B.IsBiquandle := Biquandle.instDecidableIsBiquandle B.overAct B.underAct

/-- Upgrades a `BiquandleStruct X` satisfying `IsBiquandle` to a `Biquandle X` instance. -/
@[expose, instance_reducible]
def toBiquandle (B : BiquandleStruct X) (h : B.IsBiquandle) : Biquandle X where
  overAct := B.overAct
  underAct := B.underAct
  isBiquandle := h

@[simp] theorem toBiquandle_overAct (B : BiquandleStruct X) (h : B.IsBiquandle) :
    @Biquandle.overAct X (B.toBiquandle h) = B.overAct := rfl

@[simp] theorem toBiquandle_underAct (B : BiquandleStruct X) (h : B.IsBiquandle) :
    @Biquandle.underAct X (B.toBiquandle h) = B.underAct := rfl

end BiquandleStruct

/-- Extracts the underlying `BiquandleStruct X` from a `Biquandle X` instance. -/
@[expose] def toStruct (X : Type*) [Biquandle X] : BiquandleStruct X where
  overAct := overAct
  underAct := underAct

@[simp, grind =] theorem toStruct_overAct (X : Type*) [Biquandle X] :
    (toStruct X).overAct = overAct := rfl

@[simp, grind =] theorem toStruct_underAct (X : Type*) [Biquandle X] :
    (toStruct X).underAct = underAct := rfl

/-- The underlying `BiquandleStruct X` of any `Biquandle X` satisfies `IsBiquandle`. -/
theorem toStruct_isBiquandle (X : Type*) [Biquandle X] : (toStruct X).IsBiquandle := isBiquandle

/-! ### Biquandle Homomorphisms and Isomorphisms -/

/-- Predicate asserting that `f : X → Y` intertwines raw binary operations `(overX, underX)` and
`(overY, underY)`. -/
@[expose] def IsBiquandleHom {X Y : Type*} (overX underX : X → X → X) (overY underY : Y → Y → Y)
    (f : X → Y) : Prop :=
  (∀ x y : X, f (overX x y) = overY (f x) (f y)) ∧
    (∀ x y : X, f (underX x y) = underY (f x) (f y))

/-- Definitional unfolding of `Biquandle.IsBiquandleHom`. -/
theorem isBiquandleHom_def {X Y : Type*} (overX underX : X → X → X) (overY underY : Y → Y → Y)
    (f : X → Y) :
    IsBiquandleHom overX underX overY underY f =
      ((∀ x y : X, f (overX x y) = overY (f x) (f y)) ∧
        (∀ x y : X, f (underX x y) = underY (f x) (f y))) := rfl

/-- Characterization of `PaperLib.Biquandle.IsBiquandleHom`. -/
@[grind =] theorem isBiquandleHom_iff {X Y : Type*} (overX underX : X → X → X)
    (overY underY : Y → Y → Y) (f : X → Y) :
    IsBiquandleHom overX underX overY underY f ↔
      (∀ x y : X, f (overX x y) = overY (f x) (f y)) ∧
        (∀ x y : X, f (underX x y) = underY (f x) (f y)) := Iff.rfl

/-- Bundled homomorphism between biquandles preserving both `overAct` and `underAct`. -/
structure BiquandleHom (X Y : Type*) [Biquandle X] [Biquandle Y] where
  /-- Underlying function of the biquandle homomorphism. -/
  toFun : X → Y
  /-- Preservation of the over-action $x^y$. -/
  map_overAct' : ∀ x y : X, toFun (overAct x y) = overAct (toFun x) (toFun y)
  /-- Preservation of the under-action $x_y$. -/
  map_underAct' : ∀ x y : X, toFun (underAct x y) = underAct (toFun x) (toFun y)

namespace BiquandleHom

variable {X Y Z W : Type*} [Biquandle X] [Biquandle Y] [Biquandle Z] [Biquandle W]

/-- `FunLike` instance for `BiquandleHom`. -/
instance instFunLike : FunLike (BiquandleHom X Y) X Y where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp] theorem toFun_eq_coe (f : BiquandleHom X Y) : f.toFun = f := rfl

/-- Two biquandle homomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {f g : BiquandleHom X Y} (h : ∀ x : X, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every biquandle homomorphism preserves `overAct`. -/
@[simp, grind =] theorem map_overAct (f : BiquandleHom X Y) (x y : X) :
    f (overAct x y) = overAct (f x) (f y) := f.map_overAct' x y

/-- Every biquandle homomorphism preserves `underAct`. -/
@[simp, grind =] theorem map_underAct (f : BiquandleHom X Y) (x y : X) :
    f (underAct x y) = underAct (f x) (f y) := f.map_underAct' x y

/-- Every biquandle homomorphism satisfies `IsBiquandleHom`. -/
theorem isBiquandleHom (f : BiquandleHom X Y) :
    IsBiquandleHom (overAct (X := X)) underAct overAct underAct f :=
  ⟨f.map_overAct, f.map_underAct⟩

variable (X) in
/-- Identity biquandle homomorphism on `X`. -/
@[expose] def id : BiquandleHom X X where
  toFun := _root_.id
  map_overAct' _ _ := rfl
  map_underAct' _ _ := rfl

@[simp, grind =] theorem id_apply (x : X) : id X x = x := rfl

@[simp] theorem coe_id : ⇑(id X) = _root_.id := rfl

/-- Composition of biquandle homomorphisms. -/
@[expose] def comp (g : BiquandleHom Y Z) (f : BiquandleHom X Y) : BiquandleHom X Z where
  toFun := g ∘ f
  map_overAct' x y := by simp
  map_underAct' x y := by simp

@[simp, grind =] theorem comp_apply (g : BiquandleHom Y Z) (f : BiquandleHom X Y) (x : X) :
    g.comp f x = g (f x) := rfl

@[simp] theorem coe_comp (g : BiquandleHom Y Z) (f : BiquandleHom X Y) :
    ⇑(g.comp f) = g ∘ f := rfl

@[simp] theorem comp_id (f : BiquandleHom X Y) : f.comp (id X) = f := by ext x; rfl

@[simp] theorem id_comp (f : BiquandleHom X Y) : (id Y).comp f = f := by ext x; rfl

/-- Associativity of biquandle homomorphism composition. -/
theorem comp_assoc (h : BiquandleHom Z W) (g : BiquandleHom Y Z) (f : BiquandleHom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext x; rfl

/-- Every biquandle homomorphism automatically preserves the inverse over-action. -/
@[simp, grind =] theorem map_overEquiv_symm (f : BiquandleHom X Y) (x y : X) :
    f ((overEquiv y).symm x) = (overEquiv (f y)).symm (f x) :=
  (overEquiv (f y)).injective <| by
    simp only [overEquiv_apply, overAct_overEquiv_symm, ← f.map_overAct]

/-- Every biquandle homomorphism automatically preserves the inverse under-action. -/
@[simp, grind =] theorem map_underEquiv_symm (f : BiquandleHom X Y) (y x : X) :
    f ((underEquiv x).symm y) = (underEquiv (f x)).symm (f y) :=
  (underEquiv (f x)).injective <| by
    simp only [underEquiv_apply, underAct_underEquiv_symm, ← f.map_underAct]

/-- Every biquandle homomorphism automatically intertwines the inverse switch equivalence. -/
@[simp, grind =] theorem map_switchEquiv_symm (f : BiquandleHom X Y) (p : X × X) :
    (f ((switchEquiv X).symm p).1, f ((switchEquiv X).symm p).2) =
      (switchEquiv Y).symm (f p.1, f p.2) :=
  (switchEquiv Y).injective <| by
    simp only [switchEquiv_apply, underAct_switchEquiv_symm, overAct_switchEquiv_symm,
      ← f.map_underAct, ← f.map_overAct]

/-- Every biquandle homomorphism automatically preserves the inverse diagonal equivalence. -/
@[simp, grind =] theorem map_diagEquiv_symm (f : BiquandleHom X Y) (x : X) :
    f ((diagEquiv X).symm x) = (diagEquiv Y).symm (f x) :=
  (diagEquiv Y).injective <| by
    simp only [diagEquiv_apply, overAct_diagEquiv_symm, ← f.map_overAct]

end BiquandleHom

/-- Bundled isomorphism between biquandles: a bijection preserving both `overAct` and `underAct`. -/
structure BiquandleEquiv (X Y : Type*) [Biquandle X] [Biquandle Y] extends
    X ≃ Y, BiquandleHom X Y

/-- Underlying bijection of a `BiquandleEquiv`. -/
add_decl_doc BiquandleEquiv.toEquiv

/-- Underlying `BiquandleHom` of a `BiquandleEquiv`. -/
add_decl_doc BiquandleEquiv.toBiquandleHom

namespace BiquandleEquiv

variable {X Y Z W : Type*} [Biquandle X] [Biquandle Y] [Biquandle Z] [Biquandle W]

/-- `EquivLike` instance for `BiquandleEquiv`. -/
instance instEquivLike : EquivLike (BiquandleEquiv X Y) X Y where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

@[simp] theorem toEquiv_eq_coe (e : BiquandleEquiv X Y) : e.toEquiv = e := rfl

@[simp] theorem coe_toEquiv (e : BiquandleEquiv X Y) : ⇑(e : X ≃ Y) = e := rfl

@[simp] theorem coe_toBiquandleHom (e : BiquandleEquiv X Y) : ⇑e.toBiquandleHom = e := rfl

@[simp] theorem toFun_eq_coe (e : BiquandleEquiv X Y) : e.toFun = e := rfl

/-- Two biquandle isomorphisms are equal iff they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : BiquandleEquiv X Y} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem map_overAct (e : BiquandleEquiv X Y) (x y : X) :
    e (overAct x y) = overAct (e x) (e y) := e.map_overAct' x y

@[simp, grind =] theorem map_underAct (e : BiquandleEquiv X Y) (x y : X) :
    e (underAct x y) = underAct (e x) (e y) := e.map_underAct' x y

/-- Bijectivity of a biquandle isomorphism. -/
protected theorem bijective (e : BiquandleEquiv X Y) : Function.Bijective e :=
  EquivLike.bijective e

/-- Injectivity of a biquandle isomorphism. -/
protected theorem injective (e : BiquandleEquiv X Y) : Function.Injective e :=
  EquivLike.injective e

/-- Surjectivity of a biquandle isomorphism. -/
protected theorem surjective (e : BiquandleEquiv X Y) : Function.Surjective e :=
  EquivLike.surjective e

variable (X) in
/-- Identity biquandle isomorphism on `X`. -/
@[expose, refl] def refl : BiquandleEquiv X X :=
  { Equiv.refl X with
    map_overAct' := fun _ _ ↦ rfl
    map_underAct' := fun _ _ ↦ rfl }

variable (X) in
instance instInhabited : Inhabited (BiquandleEquiv X X) := ⟨refl X⟩

@[simp, grind =] theorem refl_apply (x : X) : refl X x = x := rfl

@[simp] theorem coe_refl : ⇑(refl X) = _root_.id := rfl

/-- Inverse biquandle isomorphism: the set-theoretic inverse of a biquandle isomorphism preserves
both `overAct` and `underAct`. -/
@[expose, symm] def symm (e : BiquandleEquiv X Y) : BiquandleEquiv Y X :=
  { e.toEquiv.symm with
    map_overAct' := fun u v ↦ e.injective <| by
      change e (e.invFun (overAct u v)) = e (overAct (e.invFun u) (e.invFun v))
      rw [e.map_overAct]
      exact (e.right_inv (overAct u v)).trans
        (congrArg₂ overAct (e.right_inv u).symm (e.right_inv v).symm)
    map_underAct' := fun u v ↦ e.injective <| by
      change e (e.invFun (underAct u v)) = e (underAct (e.invFun u) (e.invFun v))
      rw [e.map_underAct]
      exact (e.right_inv (underAct u v)).trans
        (congrArg₂ underAct (e.right_inv u).symm (e.right_inv v).symm) }

@[simp] theorem coe_toEquiv_symm (e : BiquandleEquiv X Y) : ⇑(e : X ≃ Y).symm = e.symm := rfl

@[simp] theorem invFun_eq_symm (e : BiquandleEquiv X Y) : e.invFun = e.symm := rfl

@[simp, grind =] theorem symm_symm (e : BiquandleEquiv X Y) : e.symm.symm = e := rfl

@[simp, grind =] theorem symm_apply_apply (e : BiquandleEquiv X Y) (x : X) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

@[simp, grind =] theorem apply_symm_apply (e : BiquandleEquiv X Y) (y : Y) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

@[simp] theorem refl_symm : (refl X).symm = refl X := rfl

/-- Composition of biquandle isomorphisms in diagram order (`(e₁.trans e₂) x = e₂ (e₁ x)`). -/
@[expose, trans]
def trans (e₁ : BiquandleEquiv X Y) (e₂ : BiquandleEquiv Y Z) : BiquandleEquiv X Z :=
  { e₁.toEquiv.trans e₂.toEquiv with
    map_overAct' := fun x y ↦ by simp
    map_underAct' := fun x y ↦ by simp }

@[simp, grind =] theorem trans_apply (e₁ : BiquandleEquiv X Y) (e₂ : BiquandleEquiv Y Z) (x : X) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp] theorem coe_trans (e₁ : BiquandleEquiv X Y) (e₂ : BiquandleEquiv Y Z) :
    ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

@[simp, grind =] theorem trans_refl (e : BiquandleEquiv X Y) : e.trans (refl Y) = e := by
  ext x; rfl

@[simp, grind =] theorem refl_trans (e : BiquandleEquiv X Y) : (refl X).trans e = e := by
  ext x; rfl

theorem trans_assoc (e₁ : BiquandleEquiv X Y) (e₂ : BiquandleEquiv Y Z)
    (e₃ : BiquandleEquiv Z W) : (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by ext x; rfl

@[simp, grind =] theorem symm_trans_self (e : BiquandleEquiv X Y) : e.symm.trans e = refl Y := by
  ext x; simp

@[simp, grind =] theorem self_trans_symm (e : BiquandleEquiv X Y) : e.trans e.symm = refl X := by
  ext x; simp

/-- Every bijective biquandle homomorphism upgrades to a `BiquandleEquiv`. -/
@[expose] noncomputable def ofBijective (f : BiquandleHom X Y) (hf : Function.Bijective f) :
    BiquandleEquiv X Y :=
  { Equiv.ofBijective f hf with
    map_overAct' := f.map_overAct
    map_underAct' := f.map_underAct }

@[simp, grind =] theorem ofBijective_apply (f : BiquandleHom X Y) (hf : Function.Bijective f)
    (x : X) : ofBijective f hf x = f x := rfl

@[simp, grind =] theorem map_overEquiv_symm (e : BiquandleEquiv X Y) (x y : X) :
    e ((overEquiv y).symm x) = (overEquiv (e y)).symm (e x) :=
  e.toBiquandleHom.map_overEquiv_symm x y

@[simp, grind =] theorem map_underEquiv_symm (e : BiquandleEquiv X Y) (y x : X) :
    e ((underEquiv x).symm y) = (underEquiv (e x)).symm (e y) :=
  e.toBiquandleHom.map_underEquiv_symm y x

@[simp, grind =] theorem map_switchEquiv_symm (e : BiquandleEquiv X Y) (p : X × X) :
    (e ((switchEquiv X).symm p).1, e ((switchEquiv X).symm p).2) =
      (switchEquiv Y).symm (e p.1, e p.2) :=
  e.toBiquandleHom.map_switchEquiv_symm p

@[simp, grind =] theorem map_diagEquiv_symm (e : BiquandleEquiv X Y) (x : X) :
    e ((diagEquiv X).symm x) = (diagEquiv Y).symm (e x) :=
  e.toBiquandleHom.map_diagEquiv_symm x

end BiquandleEquiv

/-! ### Bridge to `Mathlib.Algebra.Quandle` and `PaperLib.Algebra.Quandle` -/

/-- Any left-action quandle `Q` defines a biquandle via `overAct x y = y ◃ x` and
`underAct y x = y`. -/
theorem isBiquandle_ofQuandle {Q : Type*} [Quandle Q] :
    IsBiquandle (fun x y : Q ↦ y ◃ x) (fun y _ : Q ↦ y) := by
  refine ⟨fun _ ↦ Quandle.fix, ⟨fun y ↦ (Rack.act' y).bijective, fun _ ↦ Function.bijective_id,
    ?_⟩, ⟨fun _ _ _ ↦ Shelf.self_distrib.symm, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨fun p : Q × Q ↦ (p.1 ◃⁻¹ p.2, p.1), ?_, ?_⟩
  · intro ⟨x, y⟩; exact Prod.ext (Rack.invAct_act_eq y x) rfl
  · intro ⟨u, v⟩; exact Prod.ext rfl (Rack.act_invAct_eq u v)

/-- Type wrapper equipping a left-action quandle `Q` with its canonical biquandle structure
(`overAct x y = ofVal (y.val ◃ x.val)`, `underAct y x = y`). -/
@[ext]
structure OfQuandle (Q : Type*) where
  /-- Wraps an element of `Q` into `Biquandle.OfQuandle Q`. -/
  ofVal ::
  /-- Extracts the underlying element of `Q`. -/
  val : Q

namespace OfQuandle

variable {Q : Type*}

@[simp] theorem val_ofVal (q : Q) : (ofVal q).val = q := rfl

@[simp] theorem ofVal_val (x : OfQuandle Q) : ofVal x.val = x := rfl

variable (Q) in
/-- Canonical bijection between `Biquandle.OfQuandle Q` and `Q`. -/
@[expose] def equiv : OfQuandle Q ≃ Q := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (x : OfQuandle Q) : equiv Q x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (q : Q) : (equiv Q).symm q = ofVal q := rfl

instance instNonempty [h : Nonempty Q] : Nonempty (OfQuandle Q) := h.map ofVal

instance instInhabited [Inhabited Q] : Inhabited (OfQuandle Q) := ⟨ofVal default⟩

instance instNontrivial [Nontrivial Q] : Nontrivial (OfQuandle Q) :=
  (equiv Q).symm.injective.nontrivial

instance instFinite [Finite Q] : Finite (OfQuandle Q) := Finite.of_equiv Q (equiv Q).symm

instance instFintype [Fintype Q] : Fintype (OfQuandle Q) := Fintype.ofEquiv Q (equiv Q).symm

instance instDecidableEq [DecidableEq Q] : DecidableEq (OfQuandle Q) := (equiv Q).decidableEq

/-- Canonical biquandle structure on `Biquandle.OfQuandle Q` for any `[Quandle Q]`. -/
instance instBiquandle [Quandle Q] : Biquandle (OfQuandle Q) where
  overAct x y := ofVal (y.val ◃ x.val)
  underAct y _ := y
  isBiquandle := by
    have hq := isBiquandle_ofQuandle (Q := Q)
    refine ⟨fun x ↦ OfQuandle.ext (hq.diag_eq x.val),
      ⟨fun y ↦ ⟨fun a b hab ↦ OfQuandle.ext ((hq.bijective_overAct y.val).1
        (congrArg OfQuandle.val hab)), fun b ↦ ?_⟩,
        fun _ ↦ Function.bijective_id, ?_⟩,
      ⟨fun x y z ↦ OfQuandle.ext (hq.exchange_over_over x.val y.val z.val),
        fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩⟩
    · obtain ⟨a, ha⟩ := (hq.bijective_overAct y.val).2 b.val
      exact ⟨ofVal a, OfQuandle.ext ha⟩
    · refine Function.bijective_iff_has_inverse.mpr
        ⟨fun p : OfQuandle Q × OfQuandle Q ↦ (ofVal (p.1.val ◃⁻¹ p.2.val), p.1), ?_, ?_⟩
      · intro ⟨x, y⟩; exact Prod.ext (OfQuandle.ext (Rack.invAct_act_eq y.val x.val)) rfl
      · intro ⟨u, v⟩; exact Prod.ext rfl (OfQuandle.ext (Rack.act_invAct_eq u.val v.val))

@[simp, grind =] theorem overAct_eq [Quandle Q] (x y : OfQuandle Q) :
    overAct x y = ofVal (y.val ◃ x.val) := rfl

@[simp, grind =] theorem underAct_eq [Quandle Q] (y x : OfQuandle Q) : underAct y x = y := rfl

end OfQuandle

/-- Every biquandle `X` with trivial under-action (`underAct y x = y`) carries a left-action
`Quandle X` structure with `y ◃ x = overAct x y` and `y ◃⁻¹ x = (overEquiv y).symm x`. -/
@[expose, instance_reducible]
noncomputable def toQuandle {X : Type*} [Biquandle X] (h : ∀ x y : X, underAct y x = y) :
    Quandle X where
  act y x := overAct x y
  self_distrib {x y z} := by
    have hex := exchange_over_over z x y
    rw [h y x] at hex
    exact hex.symm
  invAct y x := (overEquiv y).symm x
  left_inv y x := overEquiv_symm_overAct x y
  right_inv y x := overAct_overEquiv_symm x y
  fix {x} := (diag_eq x).trans (h x x)

@[simp] theorem toQuandle_act {X : Type*} [Biquandle X]
    (h : ∀ x y : X, underAct y x = y) (y x : X) :
    @Shelf.act X (toQuandle h).toShelf y x = overAct x y := rfl

@[simp] theorem toQuandle_invAct {X : Type*} [Biquandle X]
    (h : ∀ x y : X, underAct y x = y) (y x : X) :
    @Rack.invAct X (toQuandle h).toRack y x = (overEquiv y).symm x := rfl

/-! ### Standard Biquandle Families -/

/-- Type wrapper equipping any type `X` with the trivial biquandle (`overAct x _ = x`,
`underAct y _ = y`). -/
@[ext]
structure Trivial (X : Type*) where
  /-- Wraps an element of `X` into `Biquandle.Trivial X`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace Trivial

variable {X : Type*}

@[simp] theorem val_ofVal (x : X) : (ofVal x).val = x := rfl

@[simp] theorem ofVal_val (x : Trivial X) : ofVal x.val = x := rfl

variable (X) in
/-- Canonical bijection between `Biquandle.Trivial X` and `X`. -/
@[expose] def equiv : Trivial X ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (x : Trivial X) : equiv X x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (x : X) : (equiv X).symm x = ofVal x := rfl

instance instNonempty [h : Nonempty X] : Nonempty (Trivial X) := h.map ofVal

instance instInhabited [Inhabited X] : Inhabited (Trivial X) := ⟨ofVal default⟩

instance instNontrivial [Nontrivial X] : Nontrivial (Trivial X) :=
  (equiv X).symm.injective.nontrivial

instance instFinite [Finite X] : Finite (Trivial X) := Finite.of_equiv X (equiv X).symm

instance instFintype [Fintype X] : Fintype (Trivial X) := Fintype.ofEquiv X (equiv X).symm

instance instDecidableEq [DecidableEq X] : DecidableEq (Trivial X) := (equiv X).decidableEq

/-- Trivial biquandle structure on `Biquandle.Trivial X` (`x^y = x`, `y_x = y`). -/
instance instBiquandle : Biquandle (Trivial X) where
  overAct x _ := x
  underAct y _ := y
  isBiquandle := ⟨fun _ ↦ rfl,
    ⟨fun _ ↦ Function.bijective_id, fun _ ↦ Function.bijective_id,
      (Equiv.prodComm (Trivial X) (Trivial X)).bijective⟩,
    ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩⟩

@[simp, grind =] theorem overAct_eq (x y : Trivial X) : overAct x y = x := rfl

@[simp, grind =] theorem underAct_eq (y x : Trivial X) : underAct y x = y := rfl

end Trivial

/-- The constant-action operations `overAct x _ = f x` and `underAct y _ = f y` define a biquandle
if and only if `f` is bijective. -/
theorem isBiquandle_constAction_iff {X : Type*} (f : X → X) :
    IsBiquandle (fun x _ ↦ f x) (fun y _ ↦ f y) ↔ Function.Bijective f := by
  refine ⟨fun h ↦ ⟨fun x y hxy ↦ (h.bijective_overAct x).1 hxy,
      fun y ↦ (h.bijective_overAct y).2 y⟩, fun hf ↦ ?_⟩
  refine ⟨fun _ ↦ rfl, ⟨fun _ ↦ hf, fun _ ↦ hf, ?_⟩,
    ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩⟩
  exact (hf.prodMap hf).comp (Equiv.prodComm X X).bijective

/-- Type wrapper equipping a type `X` and a bijection `σ : X ≃ X` with the constant-action
biquandle (`overAct x _ = σ x`, `underAct y _ = σ y`). -/
@[ext]
structure ConstAction {X : Type*} (σ : X ≃ X) where
  /-- Wraps an element of `X` into `Biquandle.ConstAction σ`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace ConstAction

variable {X : Type*} {σ : X ≃ X}

@[simp] theorem val_ofVal (x : X) : (ofVal x : ConstAction σ).val = x := rfl

@[simp] theorem ofVal_val (x : ConstAction σ) : ofVal x.val = x := rfl

variable (σ) in
/-- Canonical bijection between `Biquandle.ConstAction σ` and `X`. -/
@[expose] def equiv : ConstAction σ ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (x : ConstAction σ) : equiv σ x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (x : X) : (equiv σ).symm x = ofVal x := rfl

instance instNonempty [h : Nonempty X] : Nonempty (ConstAction σ) := h.map ofVal

instance instInhabited [Inhabited X] : Inhabited (ConstAction σ) := ⟨ofVal default⟩

instance instNontrivial [Nontrivial X] : Nontrivial (ConstAction σ) :=
  (equiv σ).symm.injective.nontrivial

instance instFinite [Finite X] : Finite (ConstAction σ) := Finite.of_equiv X (equiv σ).symm

instance instFintype [Fintype X] : Fintype (ConstAction σ) := Fintype.ofEquiv X (equiv σ).symm

instance instDecidableEq [DecidableEq X] : DecidableEq (ConstAction σ) := (equiv σ).decidableEq

/-- Constant-action biquandle structure on `Biquandle.ConstAction σ` (`x^y = σ x`, `y_x = σ y`). -/
instance instBiquandle : Biquandle (ConstAction σ) where
  overAct x _ := ofVal (σ x.val)
  underAct y _ := ofVal (σ y.val)
  isBiquandle := (isBiquandle_constAction_iff (fun x : ConstAction σ ↦ ofVal (σ x.val))).mpr
    ((equiv σ).trans (σ.trans (equiv σ).symm)).bijective

@[simp, grind =] theorem overAct_eq (x y : ConstAction σ) : overAct x y = ofVal (σ x.val) := rfl

@[simp, grind =] theorem underAct_eq (y x : ConstAction σ) : underAct y x = ofVal (σ y.val) := rfl

end ConstAction

/-- Type wrapper equipping a group `G` and integer `n : ℤ` with the $n$-fold conjugation biquandle
(`overAct x y = y⁻¹ ^ n * x * y ^ n`, `underAct y _ = y`). -/
@[ext]
structure ConjN (G : Type*) [Group G] (n : ℤ) where
  /-- Wraps an element of `G` into `Biquandle.ConjN G n`. -/
  ofVal ::
  /-- Extracts the underlying element of `G`. -/
  val : G

namespace ConjN

variable {G : Type*} [Group G] {n : ℤ}

@[simp] theorem val_ofVal (g : G) : (ofVal g : ConjN G n).val = g := rfl

@[simp] theorem ofVal_val (x : ConjN G n) : ofVal x.val = x := rfl

variable (G n) in
/-- Canonical bijection between `Biquandle.ConjN G n` and `G`. -/
@[expose] def equiv : ConjN G n ≃ G := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (x : ConjN G n) : equiv G n x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (g : G) : (equiv G n).symm g = ofVal g := rfl

instance instNonempty : Nonempty (ConjN G n) := ⟨ofVal 1⟩

instance instInhabited : Inhabited (ConjN G n) := ⟨ofVal 1⟩

instance instNontrivial [Nontrivial G] : Nontrivial (ConjN G n) :=
  (equiv G n).symm.injective.nontrivial

instance instFinite [Finite G] : Finite (ConjN G n) := Finite.of_equiv G (equiv G n).symm

instance instFintype [Fintype G] : Fintype (ConjN G n) := Fintype.ofEquiv G (equiv G n).symm

instance instDecidableEq [DecidableEq G] : DecidableEq (ConjN G n) := (equiv G n).decidableEq

/-- $n$-fold conjugation biquandle structure on `Biquandle.ConjN G n`. -/
instance instBiquandle : Biquandle (ConjN G n) where
  overAct x y := ofVal (y.val⁻¹ ^ n * x.val * y.val ^ n)
  underAct y _ := y
  isBiquandle := by
    refine ⟨fun x ↦ ConjN.ext (by dsimp; rw [inv_zpow]; group),
      ⟨fun y ↦ Function.bijective_iff_has_inverse.mpr
          ⟨fun x ↦ ofVal (y.val ^ n * x.val * y.val⁻¹ ^ n),
            fun x ↦ ConjN.ext (by dsimp; rw [inv_zpow]; group),
            fun x ↦ ConjN.ext (by dsimp; rw [inv_zpow]; group)⟩,
        fun _ ↦ Function.bijective_id,
        Function.bijective_iff_has_inverse.mpr
          ⟨fun p ↦ (ofVal (p.1.val ^ n * p.2.val * p.1.val⁻¹ ^ n), p.1),
            fun ⟨x, y⟩ ↦ Prod.ext (ConjN.ext (by dsimp; rw [inv_zpow]; group)) rfl,
            fun ⟨u, v⟩ ↦ Prod.ext rfl (ConjN.ext (by dsimp; rw [inv_zpow]; group))⟩⟩,
      ⟨fun x y z ↦ ConjN.ext (by
          dsimp
          have hpow : (y.val⁻¹ ^ n * z.val * y.val ^ n) ^ n =
              y.val⁻¹ ^ n * z.val ^ n * y.val ^ n := by
            have hc := conj_zpow (a := y.val⁻¹ ^ n) (b := z.val) (i := n)
            simpa only [inv_zpow, inv_inv] using hc
          have hinv : (y.val⁻¹ ^ n * z.val * y.val ^ n)⁻¹ ^ n =
              y.val⁻¹ ^ n * z.val⁻¹ ^ n * y.val ^ n := by
            rw [inv_zpow, hpow, mul_inv_rev, mul_inv_rev, inv_zpow, inv_zpow, inv_inv]
            group
          rw [hpow, hinv]; simp only [inv_zpow]; group),
        fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩⟩

@[simp, grind =] theorem overAct_eq (x y : ConjN G n) :
    overAct x y = ofVal (y.val⁻¹ ^ n * x.val * y.val ^ n) := rfl

@[simp, grind =] theorem underAct_eq (y x : ConjN G n) : underAct y x = y := rfl

end ConjN

/-- Canonical biquandle isomorphism `ConjN G 0 ≃ Trivial G` at `n = 0`. -/
@[expose]
def conjNZeroEquivTrivial (G : Type*) [Group G] : BiquandleEquiv (ConjN G 0) (Trivial G) where
  toFun x := Trivial.ofVal x.val
  invFun y := ConjN.ofVal y.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_overAct' x y := by ext; simp
  map_underAct' _ _ := rfl

@[simp, grind =] theorem conjNZeroEquivTrivial_apply {G : Type*} [Group G] (x : ConjN G 0) :
    conjNZeroEquivTrivial G x = Trivial.ofVal x.val := rfl

@[simp, grind =] theorem conjNZeroEquivTrivial_symm_apply {G : Type*} [Group G] (y : Trivial G) :
    (conjNZeroEquivTrivial G).symm y = ConjN.ofVal y.val := rfl

/-- Canonical biquandle isomorphism identifying `ConjN G 1` with
`OfQuandle (Quandle.ConjN (-1) G)`. -/
@[expose] def conjNOneEquivOfQuandleConj (G : Type*) [Group G] :
    BiquandleEquiv (ConjN G 1) (OfQuandle (Quandle.ConjN (-1) G)) where
  toFun x := OfQuandle.ofVal (Quandle.ConjN.ofVal x.val)
  invFun y := ConjN.ofVal y.val.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_overAct' x y := by
    ext
    simp only [ConjN.overAct_eq, OfQuandle.overAct_eq, Quandle.ConjN.act_eq, zpow_one,
      zpow_neg_one, neg_neg]
  map_underAct' _ _ := rfl

@[simp, grind =] theorem conjNOneEquivOfQuandleConj_apply {G : Type*} [Group G] (x : ConjN G 1) :
    conjNOneEquivOfQuandleConj G x = OfQuandle.ofVal (Quandle.ConjN.ofVal x.val) := rfl

@[simp, grind =] theorem conjNOneEquivOfQuandleConj_symm_apply {G : Type*} [Group G]
    (y : OfQuandle (Quandle.ConjN (-1) G)) :
    (conjNOneEquivOfQuandleConj G).symm y = ConjN.ofVal y.val.val := rfl

/-- Type wrapper equipping an `R`-module `M` over a commutative ring `R` and units `t s : Rˣ` with
the Alexander biquandle (`overAct x y = t • x + s⁻¹ • y - t • y`, `underAct y _ = s⁻¹ • y`). -/
@[ext]
structure Alexander (R : Type*) [CommRing R] (t s : Rˣ) (M : Type*) [AddCommGroup M]
    [Module R M] where
  /-- Wraps an element of `M` into `Biquandle.Alexander R t s M`. -/
  ofVal ::
  /-- Extracts the underlying element of `M`. -/
  val : M

namespace Alexander

variable {R : Type*} [CommRing R] {t s : Rˣ} {M : Type*} [AddCommGroup M] [Module R M]

@[simp] theorem val_ofVal (m : M) : (ofVal m : Alexander R t s M).val = m := rfl

@[simp] theorem ofVal_val (x : Alexander R t s M) : ofVal x.val = x := rfl

variable (R t s M) in
/-- Canonical bijection between `Biquandle.Alexander R t s M` and `M`. -/
@[expose] def equiv : Alexander R t s M ≃ M := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply (x : Alexander R t s M) : equiv R t s M x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (m : M) : (equiv R t s M).symm m = ofVal m := rfl

instance instNonempty : Nonempty (Alexander R t s M) := ⟨ofVal 0⟩

instance instInhabited : Inhabited (Alexander R t s M) := ⟨ofVal 0⟩

instance instNontrivial [Nontrivial M] : Nontrivial (Alexander R t s M) :=
  (equiv R t s M).symm.injective.nontrivial

instance instFinite [Finite M] : Finite (Alexander R t s M) :=
  Finite.of_equiv M (equiv R t s M).symm

instance instFintype [Fintype M] : Fintype (Alexander R t s M) :=
  Fintype.ofEquiv M (equiv R t s M).symm

instance instDecidableEq [DecidableEq M] : DecidableEq (Alexander R t s M) :=
  (equiv R t s M).decidableEq

/-- Alexander biquandle structure on `Biquandle.Alexander R t s M`. -/
instance instBiquandle : Biquandle (Alexander R t s M) where
  overAct x y := ofVal ((t : R) • x.val + ((s⁻¹ : Rˣ) : R) • y.val - (t : R) • y.val)
  underAct y _ := ofVal (((s⁻¹ : Rˣ) : R) • y.val)
  isBiquandle := by
    refine ⟨fun x ↦ Alexander.ext (by dsimp; abel),
      ⟨fun y ↦ Function.bijective_iff_has_inverse.mpr
          ⟨fun x ↦ ofVal (((t⁻¹ : Rˣ) : R) • (x.val - ((s⁻¹ : Rˣ) : R) • y.val + (t : R) • y.val)),
            fun x ↦ Alexander.ext (by
              dsimp
              have h1 : (t : R) • x.val + ((s⁻¹ : Rˣ) : R) • y.val - (t : R) • y.val -
                  ((s⁻¹ : Rˣ) : R) • y.val + (t : R) • y.val = (t : R) • x.val := by abel
              rw [h1, ← mul_smul, Units.inv_mul, one_smul]),
            fun x ↦ Alexander.ext (by
              dsimp; rw [← mul_smul, Units.mul_inv, one_smul]; abel)⟩,
        fun _ ↦ Function.bijective_iff_has_inverse.mpr
          ⟨fun y ↦ ofVal ((s : R) • y.val),
            fun y ↦ Alexander.ext (by dsimp; rw [← mul_smul, Units.mul_inv, one_smul]),
            fun y ↦ Alexander.ext (by dsimp; rw [← mul_smul, Units.inv_mul, one_smul])⟩,
        Function.bijective_iff_has_inverse.mpr
          ⟨fun p ↦ (ofVal (((t⁻¹ : Rˣ) : R) •
              (p.2.val - p.1.val + ((t : R) * (s : R)) • p.1.val)), ofVal ((s : R) • p.1.val)),
            fun ⟨x, y⟩ ↦ Prod.ext (Alexander.ext (by
              dsimp
              rw [← mul_smul, mul_assoc, Units.mul_inv, mul_one]
              have h1 : (t : R) • x.val + ((s⁻¹ : Rˣ) : R) • y.val - (t : R) • y.val -
                  ((s⁻¹ : Rˣ) : R) • y.val + (t : R) • y.val = (t : R) • x.val := by abel
              rw [h1, ← mul_smul, Units.inv_mul, one_smul]))
              (Alexander.ext (by dsimp; rw [← mul_smul, Units.mul_inv, one_smul])),
            fun ⟨u, v⟩ ↦ Prod.ext
              (Alexander.ext (by dsimp; rw [← mul_smul, Units.inv_mul, one_smul]))
              (Alexander.ext (by
                dsimp
                rw [← mul_smul, Units.mul_inv, one_smul, ← mul_smul, Units.inv_mul, one_smul,
                  ← mul_smul]
                abel))⟩⟩,
      ⟨fun x y z ↦ Alexander.ext (by
          dsimp
          simp only [smul_add, smul_sub, ← mul_smul]
          rw [mul_comm ((s⁻¹ : Rˣ) : R) (t : R)]
          abel),
        fun x y z ↦ Alexander.ext (by
          dsimp
          simp only [smul_add, smul_sub, ← mul_smul]
          rw [mul_comm ((s⁻¹ : Rˣ) : R) (t : R)]),
        fun _ _ _ ↦ Alexander.ext rfl⟩⟩

@[simp, grind =] theorem overAct_eq (x y : Alexander R t s M) :
    overAct x y = ofVal ((t : R) • x.val + ((s⁻¹ : Rˣ) : R) • y.val - (t : R) • y.val) := rfl

@[simp, grind =] theorem underAct_eq (y x : Alexander R t s M) :
    underAct y x = ofVal (((s⁻¹ : Rˣ) : R) • y.val) := rfl

end Alexander

/-- At `s = 1`, the Alexander biquandle `Biquandle.Alexander R t 1 M` is isomorphic to
`Biquandle.OfQuandle (Quandle.Alexander R M t)`. -/
@[expose]
def alexanderOneEquivOfQuandle (R : Type*) [CommRing R] (t : Rˣ) (M : Type*) [AddCommGroup M]
    [Module R M] : BiquandleEquiv (Alexander R t 1 M) (OfQuandle (Quandle.Alexander R M t)) where
  toFun x := OfQuandle.ofVal (Quandle.Alexander.ofVal x.val)
  invFun y := Alexander.ofVal y.val.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_overAct' x y := by
    ext
    simp only [Alexander.overAct_eq, OfQuandle.overAct_eq, Quandle.Alexander.act_eq, inv_one,
      Units.val_one, one_smul, sub_smul, add_sub_assoc]
  map_underAct' y x := by
    ext
    simp only [Alexander.underAct_eq, OfQuandle.underAct_eq, inv_one, Units.val_one, one_smul]

@[simp, grind =] theorem alexanderOneEquivOfQuandle_apply {R : Type*} [CommRing R] (t : Rˣ)
    {M : Type*} [AddCommGroup M] [Module R M] (x : Alexander R t 1 M) :
    alexanderOneEquivOfQuandle R t M x = OfQuandle.ofVal (Quandle.Alexander.ofVal x.val) := rfl

@[simp, grind =] theorem alexanderOneEquivOfQuandle_symm_apply {R : Type*} [CommRing R] (t : Rˣ)
    {M : Type*} [AddCommGroup M] [Module R M] (y : OfQuandle (Quandle.Alexander R M t)) :
    (alexanderOneEquivOfQuandle R t M).symm y = Alexander.ofVal y.val.val := rfl

/-! ### Block Operation Matrices and Finite Classifications -/

namespace BiquandleStruct

variable {n : ℕ}

/-- Encodes a `BiquandleStruct (Fin n)` as its $n \times 2n$ block operation matrix `[over | under]`
with entries in `Fin n`. -/
@[expose] def toBlockMatrix (B : BiquandleStruct (Fin n)) : Matrix (Fin n) (Fin (n + n)) (Fin n) :=
  Matrix.of fun i j ↦
    if h : j.val < n then B.overAct i ⟨j.val, h⟩
    else B.underAct i ⟨j.val - n, by omega⟩

/-- Definitional unfolding of `BiquandleStruct.toBlockMatrix`. -/
theorem toBlockMatrix_def (B : BiquandleStruct (Fin n)) :
    B.toBlockMatrix = Matrix.of (fun i (j : Fin (n + n)) ↦
      if h : j.val < n then B.overAct i ⟨j.val, h⟩
      else B.underAct i ⟨j.val - n, by omega⟩) := rfl

@[simp, grind =] theorem toBlockMatrix_castAdd (B : BiquandleStruct (Fin n)) (i j : Fin n) :
    B.toBlockMatrix i (Fin.castAdd n j) = B.overAct i j := by
  simp only [toBlockMatrix, Matrix.of_apply, Fin.val_castAdd, j.isLt, ↓reduceDIte, Fin.eta]

@[simp, grind =] theorem toBlockMatrix_addNat (B : BiquandleStruct (Fin n)) (i j : Fin n) :
    B.toBlockMatrix i (j.addNat n) = B.underAct i j := by
  simp only [toBlockMatrix, Matrix.of_apply, Fin.val_addNat, not_lt.mpr (Nat.le_add_left n j.val),
    ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]

theorem toBlockMatrix_natAdd (B : BiquandleStruct (Fin n)) (i j : Fin n) :
    B.toBlockMatrix i (Fin.natAdd n j) = B.underAct i j := by
  simp

/-- Decodes an $n \times 2n$ block operation matrix over `Fin n` back to a
`BiquandleStruct (Fin n)`. -/
@[expose]
def ofBlockMatrix (M : Matrix (Fin n) (Fin (n + n)) (Fin n)) : BiquandleStruct (Fin n) where
  overAct i j := M i (Fin.castAdd n j)
  underAct i j := M i (Fin.natAdd n j)

@[simp, grind =] theorem ofBlockMatrix_overAct (M : Matrix (Fin n) (Fin (n + n)) (Fin n))
    (i j : Fin n) : (ofBlockMatrix M).overAct i j = M i (Fin.castAdd n j) := rfl

@[simp, grind =] theorem ofBlockMatrix_underAct (M : Matrix (Fin n) (Fin (n + n)) (Fin n))
    (i j : Fin n) : (ofBlockMatrix M).underAct i j = M i (Fin.natAdd n j) := rfl

/-- Canonical equivalence between `BiquandleStruct (Fin n)` and $n \times 2n$ block matrices over
`Fin n`. -/
@[expose] def blockMatrixEquiv (n : ℕ) :
    BiquandleStruct (Fin n) ≃ Matrix (Fin n) (Fin (n + n)) (Fin n) where
  toFun := toBlockMatrix
  invFun := ofBlockMatrix
  left_inv B := by
    ext i j
    · exact congrArg Fin.val (B.toBlockMatrix_castAdd i j)
    · exact congrArg Fin.val (B.toBlockMatrix_natAdd i j)
  right_inv M := by
    ext i j
    by_cases h : j.val < n
    · have hj : j = Fin.castAdd n ⟨j.val, h⟩ := Fin.ext rfl
      rw [hj, toBlockMatrix_castAdd, ofBlockMatrix_overAct]
    · have hj : j = Fin.natAdd n ⟨j.val - n, by omega⟩ := Fin.ext (by simp; omega)
      rw [hj, toBlockMatrix_natAdd, ofBlockMatrix_underAct]

@[simp, grind =] theorem blockMatrixEquiv_apply (B : BiquandleStruct (Fin n)) :
    blockMatrixEquiv n B = B.toBlockMatrix := rfl

@[simp, grind =] theorem blockMatrixEquiv_symm_apply (M : Matrix (Fin n) (Fin (n + n)) (Fin n)) :
    (blockMatrixEquiv n).symm M = ofBlockMatrix M := rfl

/-- $1$-indexed $n \times 2n$ block operation matrix of a `BiquandleStruct (Fin n)` with entries in
$\{1, \dots, n\} \subset \mathbb{N}$. -/
@[expose] def toOneIndexedMatrix (B : BiquandleStruct (Fin n)) : Matrix (Fin n) (Fin (n + n)) ℕ :=
  Matrix.of fun i j ↦ (B.toBlockMatrix i j).val + 1

/-- Definitional unfolding of `BiquandleStruct.toOneIndexedMatrix`. -/
theorem toOneIndexedMatrix_def (B : BiquandleStruct (Fin n)) :
    B.toOneIndexedMatrix = Matrix.of (fun i j ↦ (B.toBlockMatrix i j).val + 1) := rfl

@[simp, grind =] theorem toOneIndexedMatrix_apply (B : BiquandleStruct (Fin n)) (i : Fin n)
    (j : Fin (n + n)) : B.toOneIndexedMatrix i j = (B.toBlockMatrix i j).val + 1 := rfl

end BiquandleStruct

/-- The trivial two-element biquandle $X_1$ on `Fin 2` ($x^y = x$, $x_y = x$). -/
@[expose] def twoElemBiquandle₁ : BiquandleStruct (Fin 2) where
  overAct x _ := x
  underAct y _ := y

/-- The constant-action swap two-element biquandle $X_2$ on `Fin 2`
($x^y = x + 1$, $x_y = x + 1$). -/
@[expose] def twoElemBiquandle₂ : BiquandleStruct (Fin 2) where
  overAct x _ := x + 1
  underAct y _ := y + 1

@[simp, grind =] theorem twoElemBiquandle₁_overAct (x y : Fin 2) :
    twoElemBiquandle₁.overAct x y = x := rfl

@[simp, grind =] theorem twoElemBiquandle₁_underAct (y x : Fin 2) :
    twoElemBiquandle₁.underAct y x = y := rfl

@[simp, grind =] theorem twoElemBiquandle₂_overAct (x y : Fin 2) :
    twoElemBiquandle₂.overAct x y = x + 1 := rfl

@[simp, grind =] theorem twoElemBiquandle₂_underAct (y x : Fin 2) :
    twoElemBiquandle₂.underAct y x = y + 1 := rfl

/-- `twoElemBiquandle₁` satisfies the biquandle axioms. -/
theorem twoElemBiquandle₁_isBiquandle : twoElemBiquandle₁.IsBiquandle := by decide

/-- `twoElemBiquandle₂` satisfies the biquandle axioms. -/
theorem twoElemBiquandle₂_isBiquandle : twoElemBiquandle₂.IsBiquandle := by decide

/-- $1$-indexed $2 \times 4$ block operation matrix of `twoElemBiquandle₁` ($X_1$). -/
theorem twoElemBiquandle₁_toOneIndexedMatrix_eq :
    twoElemBiquandle₁.toOneIndexedMatrix =
      Matrix.of (fun (i : Fin 2) (_ : Fin 4) ↦ i.val + 1) := by decide

/-- $1$-indexed $2 \times 4$ block operation matrix of `twoElemBiquandle₂` ($X_2$). -/
theorem twoElemBiquandle₂_toOneIndexedMatrix_eq :
    twoElemBiquandle₂.toOneIndexedMatrix =
      Matrix.of (fun (i : Fin 2) (_ : Fin 4) ↦ (i + 1 : Fin 2).val + 1) := by decide

/-- Complete classification of two-element biquandles: a `BiquandleStruct (Fin 2)` satisfies the
biquandle axioms if and only if it equals `twoElemBiquandle₁` ($X_1$) or
`twoElemBiquandle₂` ($X_2$). -/
theorem isBiquandle_fin2_iff (B : BiquandleStruct (Fin 2)) :
    B.IsBiquandle ↔ B = twoElemBiquandle₁ ∨ B = twoElemBiquandle₂ := by
  constructor
  · intro hB
    have hneq : ∀ {a b : Fin 2}, a ≠ b → b = a + 1 := by decide
    have hadd : ∀ a : Fin 2, a + 1 + 1 = a := by decide
    have hd0 : B.underAct 0 0 = B.overAct 0 0 := (hB.diag_eq 0).symm
    have h01_diag : B.overAct 0 0 ≠ B.overAct 1 1 := fun h ↦
      absurd (hB.bijective_diag.1 h) (by decide)
    have h11 : B.overAct 1 1 = B.overAct 0 0 + 1 := hneq h01_diag
    have hd1 : B.underAct 1 1 = B.overAct 0 0 + 1 := (hB.diag_eq 1).symm.trans h11
    have h10 : B.overAct 1 0 = B.overAct 0 0 + 1 := hneq fun h ↦
      absurd ((hB.bijective_overAct 0).1 h) (by decide)
    have h01 : B.overAct 0 1 = B.overAct 0 0 := by
      have hne : B.overAct 1 1 ≠ B.overAct 0 1 := fun h ↦
        absurd ((hB.bijective_overAct 1).1 h) (by decide)
      exact (hneq hne).trans (by rw [h11, hadd])
    have hu10 : B.underAct 1 0 = B.overAct 0 0 + 1 := hneq fun h ↦
      absurd ((hB.bijective_underAct 0).1 (hd0.trans h)) (by decide)
    have hu01 : B.underAct 0 1 = B.overAct 0 0 := by
      have hne : B.underAct 1 1 ≠ B.underAct 0 1 := fun h ↦
        absurd ((hB.bijective_underAct 1).1 h) (by decide)
      exact (hneq hne).trans (by rw [hd1, hadd])
    have hcases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
    rcases hcases (B.overAct 0 0) with h00 | h00
    · left
      ext x y <;> fin_cases x <;> fin_cases y <;>
        simp [h00, h01, h10, h11, hd0, hd1, hu10, hu01]
    · right
      ext x y <;> fin_cases x <;> fin_cases y <;>
        simp [h00, h01, h10, h11, hd0, hd1, hu10, hu01]
  · rintro (rfl | rfl)
    · exact twoElemBiquandle₁_isBiquandle
    · exact twoElemBiquandle₂_isBiquandle

/-- The three-element dihedral biquandle $R_3$ on `Fin 3` ($x^y = 2y - x \bmod 3$, $y_x = y$). -/
@[expose] def dihedral3Biquandle : BiquandleStruct (Fin 3) where
  overAct x y := 2 * y - x
  underAct y _ := y

@[simp, grind =] theorem dihedral3Biquandle_overAct (x y : Fin 3) :
    dihedral3Biquandle.overAct x y = 2 * y - x := rfl

@[simp, grind =] theorem dihedral3Biquandle_underAct (y x : Fin 3) :
    dihedral3Biquandle.underAct y x = y := rfl

/-- `dihedral3Biquandle` satisfies the biquandle axioms. -/
theorem dihedral3Biquandle_isBiquandle : dihedral3Biquandle.IsBiquandle := by decide

/-- $1$-indexed $3 \times 6$ block operation matrix of `dihedral3Biquandle` ($R_3$). -/
theorem dihedral3Biquandle_toOneIndexedMatrix_eq :
    dihedral3Biquandle.toOneIndexedMatrix =
      Matrix.of (fun (i : Fin 3) (j : Fin 6) ↦
        if h : j.val < 3 then ((2 * (⟨j.val, h⟩ : Fin 3) - i).val + 1)
        else i.val + 1) := by decide

/-- Canonical biquandle isomorphism identifying `dihedral3Biquandle` on `Fin 3` with
`OfQuandle (Quandle.Dihedral 3)`. -/
@[expose] def dihedral3EquivOfQuandle :
    @BiquandleEquiv (Fin 3) (OfQuandle (Quandle.Dihedral 3))
      (dihedral3Biquandle.toBiquandle dihedral3Biquandle_isBiquandle) inferInstance :=
  @BiquandleEquiv.mk (Fin 3) (OfQuandle (Quandle.Dihedral 3))
    (dihedral3Biquandle.toBiquandle dihedral3Biquandle_isBiquandle) inferInstance
    { toFun := fun i ↦ OfQuandle.ofVal (Quandle.Dihedral.ofZMod (show ZMod 3 from i))
      invFun := fun y ↦ Quandle.Dihedral.toZMod y.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> decide)
    (fun _ _ ↦ rfl)

@[simp] theorem dihedral3EquivOfQuandle_apply (i : Fin 3) :
    dihedral3EquivOfQuandle i =
      OfQuandle.ofVal (Quandle.Dihedral.ofZMod (show ZMod 3 from i)) := rfl

@[simp] theorem dihedral3EquivOfQuandle_symm_apply (y : OfQuandle (Quandle.Dihedral 3)) :
    (@BiquandleEquiv.symm _ _ (dihedral3Biquandle.toBiquandle dihedral3Biquandle_isBiquandle)
      inferInstance dihedral3EquivOfQuandle) y = Quandle.Dihedral.toZMod y.val := rfl

/-! ### `[Nontrivial]` Positive and Negative Witnesses -/

/-- Positive witness on a nontrivial carrier (`Fin 2` with `twoElemBiquandle₂`). -/
theorem exists_nontrivial_isBiquandle :
    ∃ (X : Type) (_ : Nontrivial X) (overAct underAct : X → X → X),
      IsBiquandle overAct underAct ∧ overAct ≠ fun x _ ↦ x := by
  refine ⟨Fin 2, inferInstance, twoElemBiquandle₂.overAct, twoElemBiquandle₂.underAct,
    twoElemBiquandle₂_isBiquandle, fun h ↦ ?_⟩
  exact absurd (congrFun (congrFun h 0) 0) (by decide)

/-- Negative witness on a nontrivial carrier (`Fin 2` with constant zero operations). -/
theorem exists_nontrivial_not_isBiquandle :
    ∃ (X : Type) (_ : Nontrivial X) (overAct underAct : X → X → X),
      ¬ IsBiquandle overAct underAct := by
  refine ⟨Fin 2, inferInstance, fun _ _ ↦ 0, fun _ _ ↦ 0, fun h ↦ ?_⟩
  have h01 : (0 : Fin 2) = 1 := (h.bijective_overAct 0).1 rfl
  exact absurd h01 (by decide)

end Biquandle

end PaperLib
