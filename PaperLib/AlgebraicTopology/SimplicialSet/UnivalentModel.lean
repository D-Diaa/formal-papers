/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.CategoricalLogic.CategoryWithFamilies.HigherInductive
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Small Simplicial Kan Fibrations, Inaccessible Cardinal Towers, and Simplicial HoTT Towers

This module formulates `κ`-small simplicial sets, `κ`-small Kan fibrations, and universal Kan
natural models over `SimplexCategory`, proves foundational cardinal and fibration results under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using Lean's universe hierarchy
(existence of a strictly increasing 4-step chain of strongly inaccessible cardinals, `κ`-small
fibrancy of identity morphisms, sharpness of uncountability for inaccessibility, and sharpness of
cardinal bounds on constant Boolean fibers), and defines bundled simplicial MLTT connectives,
cumulative connective preservation, and 4-universe simplicial HoTT towers
(`PaperLib.SSet.SimplicialHoTTTower`).

## Main definitions

* `PaperLib.SSet.IsKappaSmallSSet`, `PaperLib.SSet.IsKappaSmallFibration`,
  `PaperLib.SSet.IsUniversalKanNaturalModel`: levelwise `κ`-smallness on `SSet`, `κ`-small Kan
  fibrations, and universal Kan natural models.
* `PaperLib.SSet.inaccessibleCardinalTower`: explicit 4-level tower of universe cardinals
  `Cardinal.univ.{u + i, u + 4}` in `Cardinal.{u + 4}`.
* `PaperLib.SSet.SimplicialMLTTBundle`, `PaperLib.SSet.CumulativeMLTTStep`,
  `PaperLib.SSet.SimplicialHoTTTower`: bundled MLTT connectives at a single simplicial universe
  level, strict cumulative preservation across lifts, and 4-universe simplicial models of univalent
  type theory closed under homotopy pushouts.

## Main results

* `PaperLib.SSet.inaccessibleChain_four`: strictly increasing 4-element chain of strongly
  inaccessible cardinals in `Cardinal.{u + 4}`.
* `PaperLib.SSet.isKappaSmallSSet_const_iff`: characterization of `κ`-smallness for constant
  simplicial sets.
* `PaperLib.SSet.isKappaSmallFibration_id`: every identity morphism is a `κ`-small Kan fibration
  for `1 < κ`.
* `PaperLib.SSet.not_isInaccessible_aleph0`: sharpness of uncountability in
  `Cardinal.IsInaccessible`.
* `PaperLib.SSet.not_isKappaSmallFibration_constBool_of_le_two`: sharpness of the fiber-cardinality
  bound for `κ ≤ 2` on the constant Boolean simplicial set.

## References

* [D. G. Quillen, *Homotopical Algebra*][Quillen1967] (1967), Lecture Notes in Mathematics 43, Ch.
  II, §§1–3, MR223432.
* T. Jech, *Set Theory* (2003), Springer-Verlag, Berlin, Ch. 5 & Ch. 12, ISBN 978-3-540-44085-7.
* [P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*][goerss-jardine-2009] (2009),
  Birkhäuser Verlag, Basel, Ch. I, §§1–4, doi:10.1007/978-3-0346-0189-4, ISBN 978-3-0346-0188-7,
  MR2840650.
* S. Awodey, *Natural models of homotopy type theory*, Math. Structures Comput. Sci. 28 (2018),
  no. 2, 241–286.
* K. Kapulkin and P. L. Lumsdaine,
  *The simplicial model of Univalent Foundations (after Voevodsky)*,
  J. Eur. Math. Soc. (JEMS) 23 (2021), no. 6, 2071–2126.

## Tags

simplicial set, Kan fibration, inaccessible cardinal, natural model, homotopy type theory,
univalence
-/

public section

open _root_.SSet CategoryTheory CategoryTheory.Limits
  PaperLib.CategoryTheory PaperLib.CategoryTheory.NaturalCwF Cardinal
open scoped _root_.SSet.modelCategoryQuillen

namespace PaperLib.SSet

universe u w

section SmallFibrationsAndCardinals

/-- A simplicial set `X : SSet.{w}` is `κ`-small if every simplex set `X_n` has cardinality
`< κ`. -/
@[expose] def IsKappaSmallSSet (κ : Cardinal.{w}) (X : SSet.{w}) : Prop :=
  ∀ n : SimplexCategoryᵒᵖ, #(X.obj n) < κ

/-- A morphism `p : E ⟶ B` in `SSet.{w}` is a `κ`-small Kan fibration if it is a Quillen Kan
fibration and every point-fiber `(p_n)⁻¹(b)` has cardinality `< κ`. -/
@[expose] def IsKappaSmallFibration (κ : Cardinal.{w}) {E B : SSet.{w}} (p : E ⟶ B) : Prop :=
  HomotopicalAlgebra.Fibration p ∧
    ∀ (n : SimplexCategoryᵒᵖ) (b : B.obj n), #{e : E.obj n // p.app n e = b} < κ

/-- A presheaf natural model `M` on `SimplexCategory` is a `κ`-universal Kan natural model if its
type and term presheaves are Kan complexes, `M.tp` is a `κ`-small Kan fibration, and every
`κ`-small Kan fibration in `SSet` arises as a pullback of `M.tp`. -/
@[expose] def IsUniversalKanNaturalModel (κ : Cardinal.{w})
    (M : NaturalCwF.{w, 0, 0} SimplexCategory) : Prop :=
  KanComplex M.tyObj ∧
    KanComplex M.tmObj ∧
    IsKappaSmallFibration κ M.tp ∧
    ∀ ⦃E B : SSet.{w}⦄ (p : E ⟶ B), IsKappaSmallFibration κ p →
      ∃ (χ : B ⟶ M.tyObj) (f : E ⟶ M.tmObj), IsPullback f p M.tp χ

/-- Explicit 4-element tower of universe cardinals `univ.{u+i, u+4}` inside `Cardinal.{u + 4}`. -/
@[expose] noncomputable def inaccessibleCardinalTower : Fin 4 → Cardinal.{u + 4}
  | ⟨0, _⟩ => Cardinal.univ.{u, u + 4}
  | ⟨1, _⟩ => Cardinal.univ.{u + 1, u + 4}
  | ⟨2, _⟩ => Cardinal.univ.{u + 2, u + 4}
  | ⟨3, _⟩ => Cardinal.univ.{u + 3, u + 4}

/-- Level `0` of `inaccessibleCardinalTower` is `Cardinal.univ.{u, u + 4}`. -/
@[simp]
lemma inaccessibleCardinalTower_zero :
    inaccessibleCardinalTower.{u} 0 = Cardinal.univ.{u, u + 4} :=
  rfl

/-- Level `1` of `inaccessibleCardinalTower` is `Cardinal.univ.{u + 1, u + 4}`. -/
@[simp]
lemma inaccessibleCardinalTower_one :
    inaccessibleCardinalTower.{u} 1 = Cardinal.univ.{u + 1, u + 4} :=
  rfl

/-- Level `2` of `inaccessibleCardinalTower` is `Cardinal.univ.{u + 2, u + 4}`. -/
@[simp]
lemma inaccessibleCardinalTower_two :
    inaccessibleCardinalTower.{u} 2 = Cardinal.univ.{u + 2, u + 4} :=
  rfl

/-- Level `3` of `inaccessibleCardinalTower` is `Cardinal.univ.{u + 3, u + 4}`. -/
@[simp]
lemma inaccessibleCardinalTower_three :
    inaccessibleCardinalTower.{u} 3 = Cardinal.univ.{u + 3, u + 4} :=
  rfl

/-- Lean's universe hierarchy furnishes a strictly increasing 4-element chain of strongly
inaccessible cardinals in `Cardinal.{u + 4}`. -/
theorem inaccessibleChain_four :
    (∀ i : Fin 4, (inaccessibleCardinalTower.{u} i).IsInaccessible) ∧
      StrictMono inaccessibleCardinalTower.{u} := by
  have h01 : Cardinal.univ.{u, u + 4} < Cardinal.univ.{u + 1, u + 4} := by
    simpa using Cardinal.lift_lt_univ'.{u + 1, u + 4} Cardinal.univ.{u, u + 1}
  have h12 : Cardinal.univ.{u + 1, u + 4} < Cardinal.univ.{u + 2, u + 4} := by
    simpa using Cardinal.lift_lt_univ'.{u + 2, u + 4} Cardinal.univ.{u + 1, u + 2}
  have h23 : Cardinal.univ.{u + 2, u + 4} < Cardinal.univ.{u + 3, u + 4} := by
    simpa using Cardinal.lift_lt_univ'.{u + 3, u + 4} Cardinal.univ.{u + 2, u + 3}
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> exact Cardinal.IsInaccessible.univ
  · match i, j with
    | ⟨0, _⟩, ⟨1, _⟩ => exact h01
    | ⟨0, _⟩, ⟨2, _⟩ => exact h01.trans h12
    | ⟨0, _⟩, ⟨3, _⟩ => exact (h01.trans h12).trans h23
    | ⟨1, _⟩, ⟨2, _⟩ => exact h12
    | ⟨1, _⟩, ⟨3, _⟩ => exact h12.trans h23
    | ⟨2, _⟩, ⟨3, _⟩ => exact h23
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨0, _⟩
    | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩
    | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ =>
      exact absurd (Fin.lt_def.mp hij) (by simp)

/-- A constant simplicial set on `A : Type w` is `κ`-small if and only if `#A < κ`. -/
@[simp]
theorem isKappaSmallSSet_const_iff (κ : Cardinal.{w}) (A : Type w) :
    IsKappaSmallSSet κ ((Functor.const SimplexCategoryᵒᵖ).obj A) ↔ #A < κ :=
  ⟨fun h ↦ h (Opposite.op (SimplexCategory.mk 0)), fun h _ ↦ h⟩

/-- Every identity morphism `𝟙 X` in `SSet.{w}` is a `κ`-small Kan fibration whenever `1 < κ`. -/
theorem isKappaSmallFibration_id {κ : Cardinal.{w}} (hκ : 1 < κ) (X : SSet.{w}) :
    IsKappaSmallFibration κ (𝟙 X) := by
  refine ⟨inferInstance, fun n b ↦ ?_⟩
  let eqv : {e : X.obj n // NatTrans.app (𝟙 X) n e = b} ≃ PUnit.{w + 1} :=
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ ⟨b, rfl⟩
      left_inv := fun ⟨_, h⟩ ↦ Subtype.ext h.symm
      right_inv := fun ⟨⟩ ↦ rfl }
  rw [Cardinal.mk_congr eqv, Cardinal.mk_punit]
  exact hκ

/-- Sharpness of uncountability in `Cardinal.IsInaccessible`: `ℵ₀` is regular and a strong limit,
yet not inaccessible. -/
theorem not_isInaccessible_aleph0 : ¬ Cardinal.IsInaccessible (ℵ₀ : Cardinal.{w}) :=
  fun h ↦ lt_irrefl ℵ₀ h.aleph0_lt

/-- Sharpness of the fiber-cardinality bound: when `κ ≤ 2`, the terminal projection from the
constant two-point simplicial set `(Functor.const SimplexCategoryᵒᵖ).obj (ULift Bool)` is not a
`κ`-small fibration. -/
theorem not_isKappaSmallFibration_constBool_of_le_two {κ : Cardinal.{w}} (hκ : κ ≤ 2) :
    ¬ IsKappaSmallFibration κ
      (toPtPsh ((Functor.const SimplexCategoryᵒᵖ).obj (ULift.{w, 0} Bool))) := by
  intro hf
  let C : SSet.{w} := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{w, 0} Bool)
  let n₀ : SimplexCategoryᵒᵖ := Opposite.op (SimplexCategory.mk 0)
  have hlt := hf.2 n₀ PUnit.unit
  let heqv : {e : C.obj n₀ // (toPtPsh C).app n₀ e = PUnit.unit} ≃ ULift.{w, 0} Bool :=
    { toFun := fun x ↦ x.1
      invFun := fun b ↦ ⟨b, rfl⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Cardinal.mk_congr heqv, Cardinal.mk_uLift, Cardinal.mk_bool, Cardinal.lift_two] at hlt
  exact not_lt_of_ge hκ hlt

end SmallFibrationsAndCardinals

section SimplicialTower

/-- Bundled Martin-Löf dependent type theory connectives (`Π`, `Σ`, `Id`, `𝟎`, `𝟏`, `𝟐`, `+`, `ℕ`)
on a simplicial natural model `M`. -/
structure SimplicialMLTTBundle (M : NaturalCwF.{w, 0, 0} SimplexCategory) where
  /-- Dependent product (`Π`) structure. -/
  π : M.PiStructure
  /-- Dependent sum (`Σ`) structure. -/
  ς : M.SigmaStructure
  /-- Intensional Martin-Löf identity (`Id`) structure. -/
  ι : M.IdStructure
  /-- Empty type (`𝟎`) structure. -/
  ε : M.EmptyStructure
  /-- Unit type (`𝟏`) structure. -/
  υ : M.UnitStructure
  /-- Boolean type (`𝟐`) structure. -/
  β : M.BoolStructure
  /-- Binary coproduct (`+`) structure. -/
  κp : M.CoprodStructure
  /-- Natural numbers (`ℕ`) structure with full dependent induction. -/
  ν : M.NatIndStructure

/-- Strict cumulative compatibility of all MLTT connectives across a cumulative lift
`L : CumulativeLift M₀ M₁`. -/
structure CumulativeMLTTStep {M₀ M₁ : NaturalCwF.{w, 0, 0} SimplexCategory}
    (L : CumulativeLift M₀ M₁) (B₀ : SimplicialMLTTBundle M₀)
    (B₁ : SimplicialMLTTBundle M₁) : Prop
    extends CumulativeConnectives L B₀.π B₀.ς B₀.ι B₁.π B₁.ς B₁.ι where
  /-- `L.liftTy` preserves `emptyTy`. -/
  liftTy_emptyTy (Γ : SSet.{w}) : L.liftTy (B₀.ε.emptyTy Γ) = B₁.ε.emptyTy Γ
  /-- `L.liftTy` preserves `unitTy`. -/
  liftTy_unitTy (Γ : SSet.{w}) : L.liftTy (B₀.υ.unitTy Γ) = B₁.υ.unitTy Γ
  /-- `L.liftTy` preserves `boolTy`. -/
  liftTy_boolTy (Γ : SSet.{w}) : L.liftTy (B₀.β.boolTy Γ) = B₁.β.boolTy Γ
  /-- `L.liftTy` preserves binary coproducts. -/
  liftTy_coprod {Γ : SSet.{w}} (A C : M₀.Ty Γ) :
    L.liftTy (B₀.κp.coprod A C) = B₁.κp.coprod (L.liftTy A) (L.liftTy C)
  /-- `L.liftTy` preserves `natTy`. -/
  liftTy_natTy (Γ : SSet.{w}) : L.liftTy (B₀.ν.natTy Γ) = B₁.ν.natTy Γ

/-- Bundled 4-universe simplicial model of Homotopy Type Theory in `SSet.{u + 4}` with MLTT
connectives, function extensionality, cumulative univalent universes, and homotopy pushouts. -/
class SimplicialHoTTTower where
  /-- Simplicial natural model at each universe level `0, 1, 2, 3`. -/
  M : Fin 4 → NaturalCwF.{u + 4, 0, 0} SimplexCategory
  /-- MLTT connectives at each universe level. -/
  B : ∀ i : Fin 4, SimplicialMLTTBundle (M i)
  /-- Cumulative universe inclusions `M i ↪ M (i + 1)`. -/
  L : ∀ i : Fin 3, CumulativeLift (M i.castSucc) (M i.succ)
  /-- Homotopy pushout structures at each universe level. -/
  po : ∀ i : Fin 4, (M i).HomotopyPushoutStructure (B i).π (B i).ς (B i).ι
  /-- Universal Kan natural model property at `inaccessibleCardinalTower i`. -/
  universalKan : ∀ i : Fin 4, IsUniversalKanNaturalModel (inaccessibleCardinalTower.{u} i) (M i)
  /-- Internal function extensionality at every universe level. -/
  funExt : ∀ i : Fin 4, HasFunExt (B i).π (B i).ς (B i).ι
  /-- Voevodsky univalence for every cumulative universe inclusion. -/
  univalent : ∀ i : Fin 3, (L i).IsUnivalent (B i.succ).π (B i.succ).ς (B i.succ).ι
  /-- Cumulative preservation of MLTT connectives. -/
  cumMLTT : ∀ i : Fin 3, CumulativeMLTTStep (L i) (B i.castSucc) (B i.succ)
  /-- Cumulative preservation of homotopy pushouts. -/
  cumPushout : ∀ (i : Fin 3) {Γ : SSet.{u + 4}} {S A C : (M i.castSucc).Ty Γ}
    (f : (M i.castSucc).Tm Γ ((B i.castSucc).π.arr S A))
    (g : (M i.castSucc).Tm Γ ((B i.castSucc).π.arr S C)),
    (L i).liftTy ((po i.castSucc).pushout f g) =
      (po i.succ).pushout
        (((L i).liftTm f).cast ((cumMLTT i).toCumulativeConnectives.liftTy_arr S A))
        (((L i).liftTm g).cast ((cumMLTT i).toCumulativeConnectives.liftTy_arr S C))

end SimplicialTower

end PaperLib.SSet
