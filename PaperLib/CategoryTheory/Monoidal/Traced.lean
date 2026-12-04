module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import TauCeti.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Traced Symmetric Monoidal Categories, Compact Closed Uniqueness, and Conway Operators

This module develops the theory of **traced symmetric monoidal categories** in the sense of
Joyal–Street–Verity and Hasegawa:

1. **Traced symmetric monoidal categories (`CategoryTheory.TracedSymmetricCategory`)**:
   the six-axiom axiomatization (`trace`, `tightening_left`, `tightening_right`, `sliding`,
   `vanishing_tensor`, `superposing`, `yanking`), extensionality (`TracedSymmetricCategory.ext`),
   derived unit-vanishing (`vanishing_unit`, `trace_id_unit`), isomorphism conjugation
   (`trace_conj`), trace-preserving braided strong monoidal functors (`Functor.PreservesTrace`),
   and binary product categories (`TracedSymmetricCategory.prodOf`).
2. **Compact closed categories and uniqueness of trace**:
   the canonical trace `compactClosedTrace` on any symmetric right rigid category (`ofRightRigid`),
   together with Hasegawa's uniqueness theorem showing that every trace on a symmetric right rigid
   category coincides with `compactClosedTrace` (`tracedSymmetricCategory_eq_ofRightRigid`,
   `tracedSymmetricCategory_unique_of_rightRigid`).
3. **Conway operators and Hasegawa's bijection**:
   parametrized fixed-point operators (`CategoryTheory.ConwayOperator`) on Cartesian monoidal
   categories and the strict bijection `conwayOperatorEquivTracedSymmetricCategory :
   ConwayOperator C ≃ TracedSymmetricCategory C` of Hasegawa (1997, Theorem 3.1).

## Main declarations

* `CategoryTheory.TracedSymmetricCategory`, `CategoryTheory.TracedSymmetricCategory.ext`,
  `CategoryTheory.TracedSymmetricCategory.vanishing_unit`,
  `CategoryTheory.TracedSymmetricCategory.vanishing_unit_whiskerRight`,
  `CategoryTheory.TracedSymmetricCategory.trace_id_tensorUnit`,
  `CategoryTheory.TracedSymmetricCategory.trace_id_unit`,
  `CategoryTheory.TracedSymmetricCategory.trace_conj`,
  `CategoryTheory.TracedSymmetricCategory.trace_conj_symm`,
  `CategoryTheory.TracedSymmetricCategory.prodOf`.
* `CategoryTheory.Functor.PreservesTrace`,
  `CategoryTheory.Functor.PreservesTrace.preservesTrace_iff`,
  `CategoryTheory.Functor.PreservesTrace.map_trace_of_eqToHom`,
  `CategoryTheory.Functor.PreservesTrace.map_trace_strict`.
* `CategoryTheory.compactClosedTrace`,
  `CategoryTheory.TracedSymmetricCategory.ofRightRigid`,
  `CategoryTheory.tracedSymmetricCategory_eq_ofRightRigid`,
  `CategoryTheory.tracedSymmetricCategory_unique_of_rightRigid`.
* `CategoryTheory.ConwayOperator`, `CategoryTheory.ConwayOperator.ext`,
  `CategoryTheory.TracedSymmetricCategory.ofConwayOperator`,
  `CategoryTheory.ConwayOperator.ofTracedSymmetricCategory`,
  `CategoryTheory.conwayOperatorEquivTracedSymmetricCategory`.

## References

* A. Joyal, R. Street, and D. Verity, *Traced monoidal categories*, Math. Proc. Cambridge Philos.
  Soc. 119 (1996), 447–468.
* M. Hasegawa, *Recursion from cyclic sharing: traced monoidal categories and models of cyclic
  lambda calculi*, TLCA 1997, LNCS 1210, 196–213.
* M. Hasegawa, *On traced monoidal closed categories*, Math. Struct. Comput. Sci. 19 (2009),
  217–244.
-/

@[expose] public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory.Category CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

namespace CategoryTheory

/-! ### 1. Traced symmetric monoidal categories -/

/-- A **traced symmetric monoidal category** is a symmetric monoidal category equipped with a trace
operator `trace X : (A ⊗ X ⟶ B ⊗ X) → (A ⟶ B)` satisfying left/right tightening, sliding,
tensor vanishing, superposing, and yanking. -/
class TracedSymmetricCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] where
  /-- The trace of a morphism `f : A ⊗ X ⟶ B ⊗ X` along `X`. -/
  trace (X : C) {A B : C} (f : A ⊗ X ⟶ B ⊗ X) : A ⟶ B
  /-- Naturality in the left domain parameter (`g ▷ X ≫ f`). -/
  tightening_left {A' A B X : C} (g : A' ⟶ A) (f : A ⊗ X ⟶ B ⊗ X) :
    trace X (g ▷ X ≫ f) = g ≫ trace X f
  /-- Naturality in the left codomain parameter (`f ≫ h ▷ X`). -/
  tightening_right {A B B' X : C} (f : A ⊗ X ⟶ B ⊗ X) (h : B ⟶ B') :
    trace X (f ≫ h ▷ X) = trace X f ≫ h
  /-- Dinaturality in the traced object (`f ≫ B ◁ k` vs `A ◁ k ≫ f`). -/
  sliding {A B X X' : C} (f : A ⊗ X ⟶ B ⊗ X') (k : X' ⟶ X) :
    trace X (f ≫ B ◁ k) = trace X' (A ◁ k ≫ f)
  /-- Vanishing for tensor products: tracing `X ⊗ Y` iterates tracing `Y` then `X`. -/
  vanishing_tensor {A B X Y : C} (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)) :
    trace (X ⊗ Y) f = trace X (trace Y ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv))
  /-- Superposing: tracing commutes with left tensoring by `C'`. -/
  superposing (C' : C) {A B X : C} (f : A ⊗ X ⟶ B ⊗ X) :
    trace X ((α_ C' A X).hom ≫ C' ◁ f ≫ (α_ C' B X).inv) = C' ◁ trace X f
  /-- Yanking: tracing the self-braiding `(β_ X X).hom` yields the identity `𝟙 X`. -/
  yanking (X : C) : trace X (β_ X X).hom = 𝟙 X

namespace TracedSymmetricCategory

attribute [simp, reassoc] tightening_left tightening_right
attribute [simp] yanking

section Basic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Two `TracedSymmetricCategory` structures on `C` are equal if their `trace` operations agree
on all morphisms. -/
@[ext]
theorem ext {t₁ t₂ : TracedSymmetricCategory C}
    (h : ∀ (X A B : C) (f : A ⊗ X ⟶ B ⊗ X),
      @trace C _ _ _ t₁ X A B f = @trace C _ _ _ t₂ X A B f) : t₁ = t₂ := by
  have htrace : @trace C _ _ _ t₁ = @trace C _ _ _ t₂ := by
    funext X A B f
    exact h X A B f
  cases t₁
  cases t₂
  cases htrace
  rfl

variable [TracedSymmetricCategory C]

/-- Tracing the identity morphism on `𝟙_ C ⊗ 𝟙_ C` along `𝟙_ C` yields `𝟙 (𝟙_ C)`. -/
theorem trace_id_unit : trace (𝟙_ C) (𝟙 (𝟙_ C ⊗ 𝟙_ C)) = 𝟙 (𝟙_ C) := by
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  simpa only [hβ] using yanking (𝟙_ C)

/-- Tracing the identity morphism on `A ⊗ 𝟙_ C` along `𝟙_ C` yields `𝟙 A`. -/
@[simp]
theorem trace_id_tensorUnit (A : C) : trace (𝟙_ C) (𝟙 (A ⊗ 𝟙_ C)) = 𝟙 A := by
  have hsup : trace (𝟙_ C) (𝟙 ((A ⊗ 𝟙_ C) ⊗ 𝟙_ C)) = 𝟙 (A ⊗ 𝟙_ C) := by
    have h := superposing A (𝟙 (𝟙_ C ⊗ 𝟙_ C))
    simpa only [whiskerLeft_id, Category.id_comp, Iso.hom_inv_id, trace_id_unit] using h
  have hcomp :
      trace (𝟙_ C) ((ρ_ A).inv ▷ 𝟙_ C ≫ 𝟙 ((A ⊗ 𝟙_ C) ⊗ 𝟙_ C) ≫ (ρ_ A).hom ▷ 𝟙_ C) = 𝟙 A := by
    rw [tightening_left, tightening_right, hsup, Category.id_comp, Iso.inv_hom_id]
  simpa only [Category.id_comp, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight] using hcomp

/-- Tracing `g ▷ 𝟙_ C` along the monoidal unit `𝟙_ C` recovers `g`. -/
theorem vanishing_unit_whiskerRight {A B : C} (g : A ⟶ B) :
    trace (𝟙_ C) (g ▷ 𝟙_ C) = g := by
  rw [← Category.comp_id (g ▷ 𝟙_ C), tightening_left, trace_id_tensorUnit, Category.comp_id]

/-- Vanishing for unit (derived from the six axioms): tracing `(ρ_ A).hom ≫ g ≫ (ρ_ B).inv`
along `𝟙_ C` recovers `g`. -/
@[simp]
theorem vanishing_unit {A B : C} (g : A ⟶ B) :
    trace (𝟙_ C) ((ρ_ A).hom ≫ g ≫ (ρ_ B).inv) = g := by
  have h : (ρ_ A).hom ≫ g ≫ (ρ_ B).inv = g ▷ 𝟙_ C := by
    rw [← rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h, vanishing_unit_whiskerRight]

/-- Conjugating the traced wire by an isomorphism `e : X ≅ Y` leaves the trace unchanged. -/
theorem trace_conj {A B X Y : C} (e : X ≅ Y) (f : A ⊗ X ⟶ B ⊗ X) :
    trace Y (A ◁ e.inv ≫ f ≫ B ◁ e.hom) = trace X f := by
  rw [← sliding (f ≫ B ◁ e.hom) e.inv, Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id,
    whiskerLeft_id, Category.comp_id]

/-- Symmetric form of `trace_conj` for a morphism `f : A ⊗ Y ⟶ B ⊗ Y`. -/
theorem trace_conj_symm {A B X Y : C} (e : X ≅ Y) (f : A ⊗ Y ⟶ B ⊗ Y) :
    trace X (A ◁ e.hom ≫ f ≫ B ◁ e.inv) = trace Y f :=
  trace_conj e.symm f

end Basic

end TracedSymmetricCategory

/-! ### 2. Trace-preserving braided monoidal functors -/

section Functor

open TracedSymmetricCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  [TracedSymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]
  [TracedSymmetricCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [SymmetricCategory E]
  [TracedSymmetricCategory E]

/-- A braided strong monoidal functor `F : C ⥤ D` between traced symmetric monoidal categories
**preserves trace** if `F.map (trace X f) = trace (F.obj X) (μ F A X ≫ F.map f ≫ δ F B X)`
for all `X, A, B : C` and `f : A ⊗ X ⟶ B ⊗ X`. -/
class Functor.PreservesTrace (F : C ⥤ D) [F.Braided] : Prop where
  /-- Compatibility of `F` with the trace operator via the tensorators `μ` and `δ`. -/
  map_trace (X : C) {A B : C} (f : A ⊗ X ⟶ B ⊗ X) :
    F.map (trace X f) = trace (F.obj X) (μ F A X ≫ F.map f ≫ δ F B X)

namespace Functor.PreservesTrace

/-- The identity functor preserves trace. -/
instance id : (𝟭 C).PreservesTrace where
  map_trace X _ _ f := by simp

/-- Composition of trace-preserving braided monoidal functors preserves trace. -/
instance comp (F : C ⥤ D) (G : D ⥤ E) [F.Braided] [G.Braided]
    [F.PreservesTrace] [G.PreservesTrace] : (F ⋙ G).PreservesTrace where
  map_trace X A B f := by
    simp only [Functor.comp_obj, Functor.comp_map, Functor.LaxMonoidal.comp_μ,
      Functor.OplaxMonoidal.comp_δ, map_trace, Category.assoc]
    congr 1
    simp only [← Category.assoc, ← G.map_comp]

/-- Characterization of `Functor.PreservesTrace F` in terms of `μ` and `δ`. -/
@[simp, grind =]
theorem preservesTrace_iff (F : C ⥤ D) [F.Braided] :
    F.PreservesTrace ↔
      ∀ (X A B : C) (f : A ⊗ X ⟶ B ⊗ X),
        F.map (trace X f) = trace (F.obj X) (μ F A X ≫ F.map f ≫ δ F B X) :=
  ⟨fun h X _ _ f ↦ h.map_trace X f, fun h ↦ ⟨fun X _ _ f ↦ h X _ _ f⟩⟩

/-- Strict specialization of `Functor.PreservesTrace.map_trace` when `μ` and `δ` coincide with
the coherence equalities `eqToHom`. -/
theorem map_trace_of_eqToHom (F : C ⥤ D) [F.Braided] [F.PreservesTrace]
    {A B X : C} (f : A ⊗ X ⟶ B ⊗ X)
    (hA : F.obj (A ⊗ X) = F.obj A ⊗ F.obj X)
    (hB : F.obj (B ⊗ X) = F.obj B ⊗ F.obj X)
    (hμ : μ F A X = eqToHom hA.symm)
    (hδ : δ F B X = eqToHom hB) :
    F.map (trace X f) = trace (F.obj X) (eqToHom hA.symm ≫ F.map f ≫ eqToHom hB) := by
  rw [map_trace, hμ, hδ]

/-- Strict specialization of `Functor.PreservesTrace.map_trace` for a braided monoidal functor
whose tensorators `μ F A X` and `δ F B X` agree with `eqToHom` and conjugate `F.map f` to `g`
(in particular when `F.obj (A ⊗ X) = F.obj A ⊗ F.obj X` definitionally with `μ = 𝟙`, `δ = 𝟙`). -/
theorem map_trace_strict (F : C ⥤ D) [F.Braided] [F.PreservesTrace]
    {A B X : C} (f : A ⊗ X ⟶ B ⊗ X)
    {g : F.obj A ⊗ F.obj X ⟶ F.obj B ⊗ F.obj X}
    (hA : F.obj (A ⊗ X) = F.obj A ⊗ F.obj X)
    (hB : F.obj (B ⊗ X) = F.obj B ⊗ F.obj X)
    (hμ : μ F A X = eqToHom hA.symm)
    (hδ : δ F B X = eqToHom hB)
    (hg : eqToHom hA.symm ≫ F.map f ≫ eqToHom hB = g) :
    F.map (trace X f) = trace (F.obj X) g := by
  rw [map_trace, hμ, hδ, hg]

end Functor.PreservesTrace

end Functor

/-! ### 3. Product categories -/

section Prod

open CategoryTheory.Prod

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

namespace TracedSymmetricCategory

/-- Componentwise braiding on the product category `C × D`. -/
scoped instance instBraidedCategoryProd [BraidedCategory C] [BraidedCategory D] :
    BraidedCategory (C × D) where
  braiding X Y := (β_ X.1 Y.1).prod (β_ X.2 Y.2)
  braiding_naturality_right X {_ _} f :=
    Prod.ext (braiding_naturality_right X.1 f.1) (braiding_naturality_right X.2 f.2)
  braiding_naturality_left {_ _} f Z :=
    Prod.ext (braiding_naturality_left f.1 Z.1) (braiding_naturality_left f.2 Z.2)
  hexagon_forward X Y Z :=
    Prod.ext (hexagon_forward X.1 Y.1 Z.1) (hexagon_forward X.2 Y.2 Z.2)
  hexagon_reverse X Y Z :=
    Prod.ext (hexagon_reverse X.1 Y.1 Z.1) (hexagon_reverse X.2 Y.2 Z.2)

private lemma prod_braiding_hom [BraidedCategory C] [BraidedCategory D] (X Y : C × D) :
    (β_ X Y).hom = ((β_ X.1 Y.1).hom, (β_ X.2 Y.2).hom) := rfl

private lemma prod_braiding_inv [BraidedCategory C] [BraidedCategory D] (X Y : C × D) :
    (β_ X Y).inv = ((β_ X.1 Y.1).inv, (β_ X.2 Y.2).inv) := rfl

/-- Componentwise symmetric monoidal structure on the product category `C × D`. -/
scoped instance instSymmetricCategoryProd [SymmetricCategory C] [SymmetricCategory D] :
    SymmetricCategory (C × D) where
  symmetry X Y := Prod.ext (SymmetricCategory.symmetry X.1 Y.1)
    (SymmetricCategory.symmetry X.2 Y.2)

variable [SymmetricCategory C] [SymmetricCategory D]

/-- Construct a `TracedSymmetricCategory` structure on the product category `C × D` from
traced structures on `C` and `D`. -/
@[instance_reducible]
def prodOf (tC : TracedSymmetricCategory C) (tD : TracedSymmetricCategory D) :
    TracedSymmetricCategory (C × D) where
  trace X {_ _} f := (@trace C _ _ _ tC X.1 _ _ f.1, @trace D _ _ _ tD X.2 _ _ f.2)
  tightening_left g f := Prod.ext (tC.tightening_left g.1 f.1) (tD.tightening_left g.2 f.2)
  tightening_right f h := Prod.ext (tC.tightening_right f.1 h.1) (tD.tightening_right f.2 h.2)
  sliding f k := Prod.ext (tC.sliding f.1 k.1) (tD.sliding f.2 k.2)
  vanishing_tensor f := Prod.ext (tC.vanishing_tensor f.1) (tD.vanishing_tensor f.2)
  superposing C' {_ _ _} f := Prod.ext (tC.superposing C'.1 f.1) (tD.superposing C'.2 f.2)
  yanking X := Prod.ext (tC.yanking X.1) (tD.yanking X.2)

/-- Canonical `TracedSymmetricCategory` instance on `C × D`, delegating to `prodOf`. -/
instance instProd [tC : TracedSymmetricCategory C] [tD : TracedSymmetricCategory D] :
    TracedSymmetricCategory (C × D) :=
  prodOf tC tD

/-- First component of the product trace. -/
@[simp]
theorem prod_trace_fst [TracedSymmetricCategory C] [TracedSymmetricCategory D]
    (X : C × D) {A B : C × D} (f : A ⊗ X ⟶ B ⊗ X) :
    (trace X f).1 = trace X.1 f.1 := rfl

/-- Second component of the product trace. -/
@[simp]
theorem prod_trace_snd [TracedSymmetricCategory C] [TracedSymmetricCategory D]
    (X : C × D) {A B : C × D} (f : A ⊗ X ⟶ B ⊗ X) :
    (trace X f).2 = trace X.2 f.2 := rfl

end TracedSymmetricCategory

end Prod

/-! ### 4. Compact closed categories and uniqueness of trace -/

section CompactClosed

open ExactPairing TracedSymmetricCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C]

/-- Canonical trace on a symmetric right rigid (compact closed) category, defined using
coevaluation `η_ X Xᘁ`, symmetry `(β_ X Xᘁ).hom`, and evaluation `ε_ X Xᘁ`. -/
noncomputable def compactClosedTrace (X : C) {A B : C} (f : A ⊗ X ⟶ B ⊗ X) : A ⟶ B :=
  (ρ_ A).inv ≫ A ◁ η_ X Xᘁ ≫ (α_ A X Xᘁ).inv ≫ f ▷ Xᘁ ≫ (α_ B X Xᘁ).hom ≫
    B ◁ (β_ X Xᘁ).hom ≫ B ◁ ε_ X Xᘁ ≫ (ρ_ B).hom

private lemma compactClosedTrace_tightening_left {A' A B X : C}
    (g : A' ⟶ A) (f : A ⊗ X ⟶ B ⊗ X) :
    compactClosedTrace X (g ▷ X ≫ f) = g ≫ compactClosedTrace X f := by
  dsimp only [compactClosedTrace]
  rw [comp_whiskerRight, Category.assoc, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]

private lemma compactClosedTrace_tightening_right {A B B' X : C}
    (f : A ⊗ X ⟶ B ⊗ X) (h : B ⟶ B') :
    compactClosedTrace X (f ≫ h ▷ X) = compactClosedTrace X f ≫ h := by
  dsimp only [compactClosedTrace]
  rw [comp_whiskerRight, Category.assoc, Category.assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
  simp only [Category.assoc]

private lemma compactClosedTrace_sliding {A B X X' : C}
    (f : A ⊗ X ⟶ B ⊗ X') (k : X' ⟶ X) :
    compactClosedTrace X (f ≫ B ◁ k) = compactClosedTrace X' (A ◁ k ≫ f) := by
  dsimp only [compactClosedTrace]
  have hswap :
      A ◁ k ▷ X'ᘁ ≫ (α_ A X X'ᘁ).inv = (α_ A X' X'ᘁ).inv ≫ (A ◁ k) ▷ X'ᘁ := by
    rw [whisker_assoc, Iso.inv_hom_id_assoc]
  calc
    (ρ_ A).inv ≫ A ◁ η_ X Xᘁ ≫ (α_ A X Xᘁ).inv ≫ (f ≫ B ◁ k) ▷ Xᘁ ≫ (α_ B X Xᘁ).hom ≫
        B ◁ (β_ X Xᘁ).hom ≫ B ◁ ε_ X Xᘁ ≫ (ρ_ B).hom
      = (ρ_ A).inv ≫ A ◁ η_ X Xᘁ ≫ (α_ A X Xᘁ).inv ≫ f ▷ Xᘁ ≫ (α_ B X' Xᘁ).hom ≫
          B ◁ (β_ X' Xᘁ).hom ≫ B ◁ (Xᘁ ◁ k ≫ ε_ X Xᘁ) ≫ (ρ_ B).hom := by
        rw [comp_whiskerRight, Category.assoc, whisker_assoc, Category.assoc, Category.assoc,
          Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,
          braiding_naturality_left]
        simp only [whiskerLeft_comp, Category.assoc]
    _ = (ρ_ A).inv ≫ A ◁ η_ X Xᘁ ≫ (α_ A X Xᘁ).inv ≫ f ▷ Xᘁ ≫ (α_ B X' Xᘁ).hom ≫
          B ◁ (β_ X' Xᘁ).hom ≫ B ◁ (kᘁ ▷ X' ≫ ε_ X' X'ᘁ) ≫ (ρ_ B).hom := by
        rw [rightAdjointMate_comp_evaluation]
    _ = (ρ_ A).inv ≫ A ◁ (η_ X Xᘁ ≫ X ◁ kᘁ) ≫ (α_ A X X'ᘁ).inv ≫ f ▷ X'ᘁ ≫
          (α_ B X' X'ᘁ).hom ≫ B ◁ (β_ X' X'ᘁ).hom ≫ B ◁ ε_ X' X'ᘁ ≫ (ρ_ B).hom := by
        rw [whiskerLeft_comp, Category.assoc, ← whiskerLeft_comp_assoc, ← braiding_naturality_right,
          whiskerLeft_comp_assoc, ← associator_naturality_right_assoc,
          ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]
        simp only [whiskerLeft_comp, Category.assoc]
    _ = (ρ_ A).inv ≫ A ◁ (η_ X' X'ᘁ ≫ k ▷ X'ᘁ) ≫ (α_ A X X'ᘁ).inv ≫ f ▷ X'ᘁ ≫
          (α_ B X' X'ᘁ).hom ≫ B ◁ (β_ X' X'ᘁ).hom ≫ B ◁ ε_ X' X'ᘁ ≫ (ρ_ B).hom := by
        rw [coevaluation_comp_rightAdjointMate]
    _ = _ := by
        rw [whiskerLeft_comp, Category.assoc, reassoc_of% hswap, ← comp_whiskerRight_assoc]

omit [SymmetricCategory C] in
private lemma rightDualTensorIso_coevaluation (X Y : C) :
    @ExactPairing.coevaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor ≫
      (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv = η_ (X ⊗ Y) (X ⊗ Y)ᘁ := by
  let _ : ExactPairing (X ⊗ Y) (Yᘁ ⊗ Xᘁ) := ExactPairing.tensor
  have h := @coevaluation_comp_rightAdjointMate C _ _ (X ⊗ Y) (X ⊗ Y)
    ⟨(X ⊗ Y)ᘁ⟩ ⟨Yᘁ ⊗ Xᘁ⟩ (𝟙 (X ⊗ Y))
  simpa only [rightDualTensorIso, rightDualIso, id_whiskerRight, Category.comp_id] using h

omit [SymmetricCategory C] in
private lemma rightDualTensorIso_evaluation (X Y : C) :
    (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) ≫
      @ExactPairing.evaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor =
      ε_ (X ⊗ Y) (X ⊗ Y)ᘁ := by
  let _ : ExactPairing (X ⊗ Y) (Yᘁ ⊗ Xᘁ) := ExactPairing.tensor
  have h := @rightAdjointMate_comp_evaluation C _ _ (X ⊗ Y) (X ⊗ Y)
    ⟨Yᘁ ⊗ Xᘁ⟩ ⟨(X ⊗ Y)ᘁ⟩ (𝟙 (X ⊗ Y))
  simpa only [rightDualTensorIso, rightDualIso, whiskerLeft_id, Category.id_comp] using h

private lemma compactClosedTrace_vanishing_tensor {A B X Y : C}
    (f : A ⊗ (X ⊗ Y) ⟶ B ⊗ (X ⊗ Y)) :
    compactClosedTrace (X ⊗ Y) f =
      compactClosedTrace X (compactClosedTrace Y ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv)) := by
  dsimp only [compactClosedTrace]
  rw [← rightDualTensorIso_coevaluation X Y, ← rightDualTensorIso_evaluation X Y]
  have hcancel :
      A ◁ (@ExactPairing.coevaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor ≫
        (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv) ≫ (α_ A (X ⊗ Y) (X ⊗ Y)ᘁ).inv ≫
        f ▷ (X ⊗ Y)ᘁ ≫ (α_ B (X ⊗ Y) (X ⊗ Y)ᘁ).hom ≫ B ◁ (β_ (X ⊗ Y) (X ⊗ Y)ᘁ).hom ≫
        B ◁ ((rightDualTensorIso X Y).hom ▷ (X ⊗ Y) ≫
          @ExactPairing.evaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor) =
      A ◁ (@ExactPairing.coevaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor) ≫
        (α_ A (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).inv ≫ f ▷ (Yᘁ ⊗ Xᘁ) ≫ (α_ B (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).hom ≫
        B ◁ (β_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).hom ≫
        B ◁ (@ExactPairing.evaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor) := by
    calc
      _ = A ◁ (@ExactPairing.coevaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor) ≫
            (α_ A (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).inv ≫ f ▷ (Yᘁ ⊗ Xᘁ) ≫ (α_ B (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).hom ≫
            B ◁ ((X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫ (β_ (X ⊗ Y) (X ⊗ Y)ᘁ).hom ≫
              (rightDualTensorIso X Y).hom ▷ (X ⊗ Y)) ≫
            B ◁ (@ExactPairing.evaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor) := by
        rw [whiskerLeft_comp, Category.assoc]
        congr 1
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
          associator_naturality_right_assoc]
        simp only [whiskerLeft_comp, Category.assoc]
      _ = _ := by
        rw [braiding_naturality_right_assoc, ← comp_whiskerRight, Iso.inv_hom_id,
          id_whiskerRight]
        simp only [Category.comp_id]
  rw [reassoc_of% hcancel, ExactPairing.tensor_coevaluation]
  have hbraid_ev :
      (β_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).hom ≫
        @ExactPairing.evaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor =
      𝟙 _ ⊗≫ X ◁ (((β_ Y Yᘁ).hom ≫ ε_ Y Yᘁ) ▷ Xᘁ) ⊗≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
    have h := TauCeti.braiding_comp_tensor_evaluation X Xᘁ Y Yᘁ
    have hsymm : (β_ Xᘁ Yᘁ).inv ≫ (β_ Yᘁ Xᘁ).inv = 𝟙 (Yᘁ ⊗ Xᘁ) := by
      rw [← SymmetricCategory.braiding_swap_eq_inv_braiding Yᘁ Xᘁ, Iso.inv_hom_id]
    rw [hsymm, whiskerLeft_id] at h
    exact h
  calc
    (ρ_ A).inv ≫
        A ◁ (η_ X Xᘁ ⊗≫ (X ◁ η_ Y Yᘁ) ▷ Xᘁ ⊗≫ 𝟙 _) ≫
        (α_ A (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).inv ≫
        f ▷ (Yᘁ ⊗ Xᘁ) ≫
        (α_ B (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).hom ≫
        B ◁ (β_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).hom ≫
        B ◁ (@ExactPairing.evaluation C _ _ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) ExactPairing.tensor) ≫
        (ρ_ B).hom
      = (ρ_ A).inv ≫
          A ◁ (η_ X Xᘁ ⊗≫ (X ◁ η_ Y Yᘁ) ▷ Xᘁ ⊗≫ 𝟙 _) ≫
          (α_ A (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).inv ≫
          ((α_ (A ⊗ (X ⊗ Y)) Yᘁ Xᘁ).inv ≫ (f ▷ Yᘁ) ▷ Xᘁ ≫ (α_ (B ⊗ (X ⊗ Y)) Yᘁ Xᘁ).hom) ≫
          (α_ B (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).hom ≫
          B ◁ (𝟙 _ ⊗≫ X ◁ (((β_ Y Yᘁ).hom ≫ ε_ Y Yᘁ) ▷ Xᘁ) ⊗≫
            (β_ X Xᘁ).hom ≫ ε_ X Xᘁ) ≫
          (ρ_ B).hom := by
        rw [← whiskerLeft_comp_assoc B (β_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ)).hom, hbraid_ev, whiskerRight_tensor]
    _ = (ρ_ A).inv ≫ A ◁ η_ X Xᘁ ≫ (α_ A X Xᘁ).inv ≫
          ((ρ_ (A ⊗ X)).inv ≫ (A ⊗ X) ◁ η_ Y Yᘁ ≫ (α_ (A ⊗ X) Y Yᘁ).inv ≫
            ((α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv) ▷ Yᘁ ≫ (α_ (B ⊗ X) Y Yᘁ).hom ≫
            (B ⊗ X) ◁ (β_ Y Yᘁ).hom ≫ (B ⊗ X) ◁ ε_ Y Yᘁ ≫ (ρ_ (B ⊗ X)).hom) ▷ Xᘁ ≫
          (α_ B X Xᘁ).hom ≫ B ◁ (β_ X Xᘁ).hom ≫ B ◁ ε_ X Xᘁ ≫ (ρ_ B).hom := by
        simp only [comp_whiskerRight, whiskerLeft_comp, whisker_assoc, Category.assoc]
        monoidal

private lemma compactClosedTrace_superposing (C' : C) {A B X : C}
    (f : A ⊗ X ⟶ B ⊗ X) :
    compactClosedTrace X ((α_ C' A X).hom ≫ C' ◁ f ≫ (α_ C' B X).inv) =
      C' ◁ compactClosedTrace X f := by
  have hρA : (ρ_ (C' ⊗ A)).inv = C' ◁ (ρ_ A).inv ≫ (α_ C' A (𝟙_ C)).inv := by monoidal
  have hρB : (ρ_ (C' ⊗ B)).hom = (α_ C' B (𝟙_ C)).hom ≫ C' ◁ (ρ_ B).hom := by monoidal
  have htensor : ∀ {P Q W : C} (g : W ⟶ Q),
      (C' ⊗ P) ◁ g = (α_ C' P W).hom ≫ C' ◁ P ◁ g ≫ (α_ C' P Q).inv := by
    intro P Q W g
    rw [← associator_naturality_right_assoc, Iso.hom_inv_id, Category.comp_id]
  have hαL :
      (α_ C' A (X ⊗ Xᘁ)).inv ≫ (α_ (C' ⊗ A) X Xᘁ).inv ≫ (α_ C' A X).hom ▷ Xᘁ ≫
        (α_ C' (A ⊗ X) Xᘁ).hom = C' ◁ (α_ A X Xᘁ).inv := by
    monoidal
  have hαR :
      (α_ C' (B ⊗ X) Xᘁ).inv ≫ (α_ C' B X).inv ▷ Xᘁ ≫ (α_ (C' ⊗ B) X Xᘁ).hom ≫
        (α_ C' B (X ⊗ Xᘁ)).hom = C' ◁ (α_ B X Xᘁ).hom := by
    monoidal
  dsimp only [compactClosedTrace]
  simp only [comp_whiskerRight, whisker_assoc, Category.assoc]
  rw [hρA, hρB, htensor (η_ X Xᘁ), htensor (β_ X Xᘁ).hom, htensor (ε_ X Xᘁ)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  slice_lhs 3 6 => rw [hαL]
  slice_lhs 5 8 => rw [hαR]
  simp only [← whiskerLeft_comp, Category.assoc]
  congr 1
  simp only [whiskerLeft_comp, Category.assoc]

private lemma compactClosedTrace_yanking (X : C) :
    compactClosedTrace X (β_ X X).hom = 𝟙 X := by
  dsimp only [compactClosedTrace]
  have hhex :
      (α_ X X Xᘁ).inv ≫ (β_ X X).hom ▷ Xᘁ ≫ (α_ X X Xᘁ).hom ≫ X ◁ (β_ X Xᘁ).hom =
        (β_ X (X ⊗ Xᘁ)).hom ≫ (α_ X Xᘁ X).hom := by
    rw [Iso.inv_comp_eq, ← hexagon_forward]
  slice_lhs 3 6 => rw [hhex]
  simp only [Category.assoc]
  rw [braiding_naturality_right_assoc, braiding_tensorUnit_right, Category.assoc,
    Iso.inv_hom_id_assoc]
  slice_lhs 2 4 => rw [ExactPairing.evaluation_coevaluation]
  simp

/-- A symmetric right rigid (compact closed) category carries a canonical
`TracedSymmetricCategory` structure given by `compactClosedTrace`. Not registered as a global
instance to avoid typeclass diamonds. -/
@[instance_reducible]
noncomputable def TracedSymmetricCategory.ofRightRigid : TracedSymmetricCategory C where
  trace := compactClosedTrace
  tightening_left g f := by exact compactClosedTrace_tightening_left g f
  tightening_right f h := by exact compactClosedTrace_tightening_right f h
  sliding f k := by exact compactClosedTrace_sliding f k
  vanishing_tensor f := by exact compactClosedTrace_vanishing_tensor f
  superposing C' {_ _ _} f := by exact compactClosedTrace_superposing C' f
  yanking X := by exact compactClosedTrace_yanking X

/-- The trace operation of `TracedSymmetricCategory.ofRightRigid` is `compactClosedTrace`. -/
@[simp]
theorem TracedSymmetricCategory.ofRightRigid_trace (X : C) {A B : C} (f : A ⊗ X ⟶ B ⊗ X) :
    (TracedSymmetricCategory.ofRightRigid (C := C)).trace X f = compactClosedTrace X f :=
  rfl

/-- Uniqueness of trace in compact closed categories (Hasegawa): every `TracedSymmetricCategory`
structure on a symmetric right rigid category coincides with
`TracedSymmetricCategory.ofRightRigid`. -/
theorem tracedSymmetricCategory_eq_ofRightRigid (t : TracedSymmetricCategory C) :
    t = TracedSymmetricCategory.ofRightRigid := by
  let _ : TracedSymmetricCategory C := t
  ext X A B f
  let T : X ⟶ X := t.trace Xᘁ ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ ≫ η_ X Xᘁ)
  have hformula : ∀ {P Q : C} (g : P ⊗ X ⟶ Q ⊗ X),
      compactClosedTrace X g = t.trace X (g ≫ Q ◁ T) := by
    intro P Q g
    calc
      compactClosedTrace X g
          = t.trace (𝟙_ C) ((ρ_ P).hom ≫ compactClosedTrace X g ≫ (ρ_ Q).inv) :=
        (t.vanishing_unit (compactClosedTrace X g)).symm
      _ = t.trace (𝟙_ C) (P ◁ η_ X Xᘁ ≫ (α_ P X Xᘁ).inv ≫ g ▷ Xᘁ ≫
            (α_ Q X Xᘁ).hom ≫ Q ◁ (β_ X Xᘁ).hom ≫ Q ◁ ε_ X Xᘁ) := by
        dsimp only [compactClosedTrace]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
      _ = t.trace (X ⊗ Xᘁ) ((α_ P X Xᘁ).inv ≫ g ▷ Xᘁ ≫ (α_ Q X Xᘁ).hom ≫
            Q ◁ (β_ X Xᘁ).hom ≫ Q ◁ ε_ X Xᘁ ≫ Q ◁ η_ X Xᘁ) := by
        have hsl := t.sliding
          ((α_ P X Xᘁ).inv ≫ g ▷ Xᘁ ≫ (α_ Q X Xᘁ).hom ≫ Q ◁ (β_ X Xᘁ).hom ≫ Q ◁ ε_ X Xᘁ)
          (η_ X Xᘁ)
        simpa only [Category.assoc] using hsl.symm
      _ = t.trace X (t.trace Xᘁ (g ▷ Xᘁ ≫ (α_ Q X Xᘁ).hom ≫
            Q ◁ ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ ≫ η_ X Xᘁ) ≫ (α_ Q X Xᘁ).inv)) := by
        rw [t.vanishing_tensor]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, whiskerLeft_comp]
      _ = t.trace X (g ≫ t.trace Xᘁ ((α_ Q X Xᘁ).hom ≫
            Q ◁ ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ ≫ η_ X Xᘁ) ≫ (α_ Q X Xᘁ).inv)) := by
        rw [t.tightening_left]
      _ = t.trace X (g ≫ Q ◁ T) := by
        rw [t.superposing Q ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ ≫ η_ X Xᘁ)]
  have hT : T = 𝟙 X := by
    have h1 := hformula (β_ X X).hom
    rw [compactClosedTrace_yanking, ← braiding_naturality_left, t.tightening_left, t.yanking,
      Category.comp_id] at h1
    exact h1.symm
  change t.trace X f = compactClosedTrace X f
  rw [hformula f, hT, whiskerLeft_id, Category.comp_id]

/-- Any two `TracedSymmetricCategory` structures on a symmetric right rigid category are equal. -/
theorem tracedSymmetricCategory_unique_of_rightRigid (t₁ t₂ : TracedSymmetricCategory C) :
    t₁ = t₂ :=
  (tracedSymmetricCategory_eq_ofRightRigid t₁).trans
    (tracedSymmetricCategory_eq_ofRightRigid t₂).symm

end CompactClosed

/-! ### 5. Conway operators and Hasegawa's bijection -/

section Conway

open CartesianMonoidalCategory

/-- A **Conway operator** on a Cartesian monoidal category `C` is a parametrized fixed-point
operator `fix X : (A ⊗ X ⟶ X) → (A ⟶ X)` satisfying the fixed-point equation, left naturality,
dinaturality, and the Bekič identity. -/
class ConwayOperator (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] where
  /-- Parametrized fixed point of `f : A ⊗ X ⟶ X`. -/
  fix (X : C) {A : C} (f : A ⊗ X ⟶ X) : A ⟶ X
  /-- Fixed-point equation: `fix X f = lift (𝟙 A) (fix X f) ≫ f`. -/
  fix_eq {A X : C} (f : A ⊗ X ⟶ X) : fix X f = lift (𝟙 A) (fix X f) ≫ f
  /-- Naturality in the parameter `A`: `fix X (g ▷ X ≫ f) = g ≫ fix X f`. -/
  fix_natural_left {A' A X : C} (g : A' ⟶ A) (f : A ⊗ X ⟶ X) :
    fix X (g ▷ X ≫ f) = g ≫ fix X f
  /-- Dinaturality in the fixed-point variable: `fix X (f ≫ k) = fix X' (A ◁ k ≫ f) ≫ k`. -/
  fix_dinatural {A X X' : C} (f : A ⊗ X ⟶ X') (k : X' ⟶ X) :
    fix X (f ≫ k) = fix X' (A ◁ k ≫ f) ≫ k
  /-- Bekič lemma expressing a simultaneous fixed point on `X ⊗ Y` sequentially. -/
  fix_bekic {A X Y : C} (f : A ⊗ (X ⊗ Y) ⟶ X) (g : A ⊗ (X ⊗ Y) ⟶ Y) :
    fix (X ⊗ Y) (lift f g) =
      lift (𝟙 A) (fix X (lift (𝟙 (A ⊗ X)) (fix Y ((α_ A X Y).hom ≫ g)) ≫
        (α_ A X Y).hom ≫ f)) ≫
        lift (snd A X) (fix Y ((α_ A X Y).hom ≫ g))

namespace ConwayOperator

attribute [simp, reassoc] fix_natural_left

section

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- Two `ConwayOperator` structures on `C` are equal if their `fix` operations agree on all
morphisms. -/
@[ext]
theorem ext {c₁ c₂ : ConwayOperator C}
    (h : ∀ (X A : C) (f : A ⊗ X ⟶ X),
      @fix C _ _ c₁ X A f = @fix C _ _ c₂ X A f) : c₁ = c₂ := by
  have hfix : @fix C _ _ c₁ = @fix C _ _ c₂ := by
    funext X A f
    exact h X A f
  cases c₁
  cases c₂
  cases hfix
  rfl

end

end ConwayOperator

section Hasegawa

open TracedSymmetricCategory ConwayOperator

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [SymmetricCategory C]

/-- Trace operator on a Cartesian monoidal category induced by a `ConwayOperator`:
`trace X f = lift (𝟙 A) (fix X (f ≫ snd B X)) ≫ f ≫ fst B X`. -/
@[instance_reducible]
def TracedSymmetricCategory.ofConwayOperator [ConwayOperator C] :
    TracedSymmetricCategory C where
  trace X {A B} f := lift (𝟙 A) (fix X (f ≫ snd B X)) ≫ f ≫ fst B X
  tightening_left {A' A B X} g f := by
    rw [Category.assoc, fix_natural_left, ← Category.assoc]
    have hl : lift (𝟙 A') (g ≫ fix X (f ≫ snd B X)) ≫ g ▷ X =
        g ≫ lift (𝟙 A) (fix X (f ≫ snd B X)) := by
      ext <;> simp
    rw [reassoc_of% hl, Category.assoc, Category.assoc]
  tightening_right {A B B' X} f h := by
    simp only [Category.assoc, whiskerRight_snd, whiskerRight_fst]
  sliding {A B X X'} f k := by
    rw [Category.assoc, whiskerLeft_snd, ← Category.assoc f (snd B X') k, fix_dinatural]
    have hl : lift (𝟙 A) (fix X' (A ◁ k ≫ f ≫ snd B X') ≫ k) =
        lift (𝟙 A) (fix X' ((A ◁ k ≫ f) ≫ snd B X')) ≫ A ◁ k := by
      ext <;> simp
    rw [reassoc_of% hl]
    simp only [Category.assoc, whiskerLeft_fst]
  vanishing_tensor {A B X Y} f := by
    have hfst : f ≫ snd B (X ⊗ Y) = lift (f ≫ snd B (X ⊗ Y) ≫ fst X Y)
        (f ≫ snd B (X ⊗ Y) ≫ snd X Y) := by
      ext <;> simp
    rw [hfst, fix_bekic]
    let gY : (B ⊗ X) ⊗ Y ⟶ Y := snd (B ⊗ X) Y
    let f' : (A ⊗ X) ⊗ Y ⟶ (B ⊗ X) ⊗ Y := (α_ A X Y).hom ≫ f ≫ (α_ B X Y).inv
    let y : A ⊗ X ⟶ Y := fix Y (f' ≫ gY)
    let kX : A ⊗ X ⟶ B ⊗ X := lift (𝟙 (A ⊗ X)) y ≫ f' ≫ fst (B ⊗ X) Y
    have hY : (α_ A X Y).hom ≫ f ≫ snd B (X ⊗ Y) ≫ snd X Y = f' ≫ gY := by
      simp [f', gY]
    have hX :
        lift (𝟙 (A ⊗ X)) (fix Y (f' ≫ gY)) ≫ (α_ A X Y).hom ≫ f ≫ snd B (X ⊗ Y) ≫ fst X Y =
          kX ≫ snd B X := by
      simp [kX, f', y, gY, Category.assoc]
    rw [hY, hX]
    have hcomm :
        lift (𝟙 A) (lift (𝟙 A) (fix X (kX ≫ snd B X)) ≫ lift (snd A X) y) =
          lift (𝟙 A) (fix X (kX ≫ snd B X)) ≫ lift (𝟙 (A ⊗ X)) y ≫ (α_ A X Y).hom := by
      ext <;> simp
    have hfstB : fst B (X ⊗ Y) = (α_ B X Y).inv ≫ fst (B ⊗ X) Y ≫ fst B X := by simp
    rw [← Category.assoc (lift (𝟙 A) _), hcomm, hfstB]
    simp only [Category.assoc, kX, f', y, gY]
  superposing C' {A B X} f := by
    have hα : (α_ C' A X).hom ≫ snd C' (A ⊗ X) = snd C' A ▷ X := by ext <;> simp
    have hsnd :
        ((α_ C' A X).hom ≫ C' ◁ f ≫ (α_ C' B X).inv) ≫ snd (C' ⊗ B) X =
          snd C' A ▷ X ≫ (f ≫ snd B X) := by
      rw [Category.assoc, Category.assoc, associator_inv_snd, whiskerLeft_snd_assoc,
        ← Category.assoc (α_ C' A X).hom, hα]
    rw [hsnd, fix_natural_left]
    have hfstB : (α_ C' B X).inv ≫ fst (C' ⊗ B) X =
        lift (fst C' (B ⊗ X)) (snd C' (B ⊗ X) ≫ fst B X) := by
      ext <;> simp
    ext
    · simp only [Category.assoc, whiskerLeft_fst]
      rw [← Category.assoc (α_ C' B X).inv, hfstB]
      simp
    · simp only [Category.assoc, whiskerLeft_snd]
      rw [← Category.assoc (α_ C' B X).inv, hfstB]
      simp only [lift_snd, whiskerLeft_snd_assoc]
      rw [← Category.assoc (α_ C' A X).hom, hα]
      have hcomp : lift (𝟙 (C' ⊗ A)) (snd C' A ≫ fix X (f ≫ snd B X)) ≫ snd C' A ▷ X =
          snd C' A ≫ lift (𝟙 A) (fix X (f ≫ snd B X)) := by
        ext <;> simp
      rw [← Category.assoc (lift _ _), hcomp, Category.assoc]
  yanking X := by
    have hsnd : (β_ X X).hom ≫ snd X X = fst X X := braiding_hom_snd X X
    have hfst : (β_ X X).hom ≫ fst X X = snd X X := braiding_hom_fst X X
    rw [hsnd, hfst, lift_snd]
    have hfix : lift (𝟙 X) (fix X (fst X X)) ≫ fst X X = 𝟙 X := by simp
    rw [← hfix, ← fix_eq (fst X X)]

private lemma trace_lift_fst_comp [TracedSymmetricCategory C] {P B X : C}
    (u : P ⟶ B) (v : P ⟶ X) :
    trace X (fst P X ≫ lift u v) = u := by
  rw [← whiskerLeft_toUnit_comp_rightUnitor_hom, Category.assoc, ← sliding]
  have hr : lift u v ≫ B ◁ toUnit X = u ≫ (ρ_ B).inv := by
    ext; simp
  rw [Category.assoc, hr, vanishing_unit]

omit [SymmetricCategory C] in
@[reassoc]
private lemma assoc_lift_fst (A X : C) :
    (α_ A X X).hom ≫ lift (fst A (X ⊗ X)) (snd A (X ⊗ X) ≫ fst X X) = fst (A ⊗ X) X := by
  ext <;> simp

omit [SymmetricCategory C] in
@[reassoc]
private lemma assoc_lift_snd (A X : C) :
    (α_ A X X).hom ≫ lift (fst A (X ⊗ X)) (snd A (X ⊗ X) ≫ snd X X) =
      lift (fst (A ⊗ X) X ≫ fst A X) (snd (A ⊗ X) X) := by
  ext <;> simp

omit [SymmetricCategory C] in
@[reassoc]
private lemma assoc_snd (Z A X : C) :
    (α_ Z A X).hom ≫ snd Z (A ⊗ X) =
      lift (fst (Z ⊗ A) X ≫ snd Z A) (snd (Z ⊗ A) X) := by
  ext <;> simp

private lemma trace_lift_eq [TracedSymmetricCategory C] {A X Z : C}
    (p : A ⊗ X ⟶ Z) (u : A ⊗ X ⟶ X) :
    trace X (lift p u) = lift (𝟙 A) (trace X (lift u u)) ≫ p := by
  let Δ : X ⟶ X ⊗ X := lift (𝟙 X) (𝟙 X)
  let p₁ : A ⊗ (X ⊗ X) ⟶ Z :=
    lift (fst A (X ⊗ X)) (snd A (X ⊗ X) ≫ fst X X) ≫ p
  let u₂ : A ⊗ (X ⊗ X) ⟶ X :=
    lift (fst A (X ⊗ X)) (snd A (X ⊗ X) ≫ snd X X) ≫ u
  let H : A ⊗ (X ⊗ X) ⟶ Z ⊗ X := lift p₁ u₂
  have h1 : A ◁ Δ ≫ H = lift p u := by
    ext <;> simp [Δ, H, p₁, u₂, ← Category.assoc]
  have h2 : (α_ A X X).hom ≫ (H ≫ Z ◁ Δ) ≫ (α_ Z X X).inv =
      lift p (fst A X) ▷ X ≫ (α_ Z A X).hom ≫ Z ◁ lift u u ≫ (α_ Z X X).inv := by
    dsimp only [Δ, H, p₁, u₂]
    ext
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst, associator_inv_fst_fst,
        associator_hom_fst]
      rw [assoc_lift_fst_assoc]
      simp
    · simp only [Category.assoc, lift_snd, lift_fst, whiskerLeft_snd_assoc,
        associator_inv_fst_snd, Category.comp_id]
      rw [assoc_lift_snd_assoc, assoc_snd_assoc]
      simp only [comp_lift_assoc, whiskerRight_fst_assoc, whiskerRight_snd, lift_snd]
    · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, associator_inv_snd,
        Category.comp_id]
      rw [assoc_lift_snd_assoc, assoc_snd_assoc]
      simp only [comp_lift_assoc, whiskerRight_fst_assoc, whiskerRight_snd, lift_snd]
  have h3 : trace X (lift p u) = trace X (lift p (fst A X ≫ trace X (lift u u))) := by
    rw [← h1, ← sliding, vanishing_tensor, h2, tightening_left, superposing Z (lift u u),
      lift_whiskerLeft]
  have h4 : lift p (fst A X ≫ trace X (lift u u)) =
      (lift (𝟙 A) (trace X (lift u u)) ▷ X ≫ (α_ A X X).hom ≫ A ◁ (β_ X X).hom ≫
        (α_ A X X).inv) ≫ p ▷ X := by
    have hα : (α_ A X X).inv ≫ fst (A ⊗ X) X =
        lift (fst A (X ⊗ X)) (snd A (X ⊗ X) ≫ fst X X) := by
      ext <;> simp
    ext
    · simp only [Category.assoc, lift_fst, whiskerRight_fst]
      rw [reassoc_of% hα]
      simp only [comp_lift_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc, braiding_hom_fst,
        associator_hom_fst, associator_hom_snd_snd, whiskerRight_fst_assoc, whiskerRight_snd,
        lift_fst, Category.comp_id, lift_fst_snd, Category.id_comp]
    · simp only [Category.assoc, lift_snd, whiskerRight_snd, associator_inv_snd,
        whiskerLeft_snd_assoc, braiding_hom_snd, associator_hom_snd_fst]
      simp [whiskerRight_fst_assoc]
  rw [h3, h4, tightening_right, tightening_left, superposing A (β_ X X).hom, yanking,
    whiskerLeft_id, Category.comp_id]

/-- Conway operator on a Cartesian monoidal category induced by a `TracedSymmetricCategory`
structure: `fix X f = trace X (lift f f)`. -/
@[instance_reducible]
def ConwayOperator.ofTracedSymmetricCategory [TracedSymmetricCategory C] : ConwayOperator C where
  fix X {_} f := trace X (lift f f)
  fix_eq f := by exact trace_lift_eq f f
  fix_natural_left {_ _ X} g f := by
    have h : lift (g ▷ X ≫ f) (g ▷ X ≫ f) = g ▷ X ≫ lift f f := by ext <;> simp
    rw [h, tightening_left]
  fix_dinatural {A X X'} f k := by
    have h1 : lift (f ≫ k) (f ≫ k) = (lift f f ≫ k ▷ X') ≫ X ◁ k := by ext <;> simp
    have h2 : A ◁ k ≫ lift f f ≫ k ▷ X' = lift (A ◁ k ≫ f) (A ◁ k ≫ f) ≫ k ▷ X' := by
      ext <;> simp
    rw [h1, sliding, h2, tightening_right]
  fix_bekic {A X Y} f g := by
    let f' : (A ⊗ X) ⊗ Y ⟶ X := (α_ A X Y).hom ≫ f
    let g' : (A ⊗ X) ⊗ Y ⟶ Y := (α_ A X Y).hom ≫ g
    let hY : A ⊗ X ⟶ Y := trace Y (lift g' g')
    let u : A ⊗ X ⟶ X := lift (𝟙 (A ⊗ X)) hY ≫ f'
    let hX : A ⟶ X := trace X (lift u u)
    let ΔY : Y ⟶ Y ⊗ Y := lift (𝟙 Y) (𝟙 Y)
    let p₁ : (A ⊗ X) ⊗ (Y ⊗ Y) ⟶ X :=
      lift (fst (A ⊗ X) (Y ⊗ Y)) (snd (A ⊗ X) (Y ⊗ Y) ≫ fst Y Y) ≫ f'
    let g₂ : (A ⊗ X) ⊗ (Y ⊗ Y) ⟶ Y :=
      lift (fst (A ⊗ X) (Y ⊗ Y)) (snd (A ⊗ X) (Y ⊗ Y) ≫ snd Y Y) ≫ g'
    let H : (A ⊗ X) ⊗ (Y ⊗ Y) ⟶ ((X ⊗ Y) ⊗ X) ⊗ Y := lift (lift (lift p₁ g₂) p₁) g₂
    have hp₁ : (A ⊗ X) ◁ ΔY ≫ p₁ = f' := by
      dsimp only [ΔY, p₁]
      rw [← Category.assoc, comp_lift, whiskerLeft_fst, whiskerLeft_snd_assoc, lift_fst,
        Category.comp_id, lift_fst_snd, Category.id_comp]
    have hg₂ : (A ⊗ X) ◁ ΔY ≫ g₂ = g' := by
      dsimp only [ΔY, g₂]
      rw [← Category.assoc, comp_lift, whiskerLeft_fst, whiskerLeft_snd_assoc, lift_snd,
        Category.comp_id, lift_fst_snd, Category.id_comp]
    have hinner : (α_ A X Y).hom ≫ lift (lift f g) (lift f g) ≫ (α_ (X ⊗ Y) X Y).inv =
        (A ⊗ X) ◁ ΔY ≫ H := by
      dsimp only [H]
      rw [comp_lift, comp_lift, comp_lift, hp₁, hg₂]
      ext <;> simp [f', g']
    let ψ : X ⊗ Y ⟶ ((X ⊗ Y) ⊗ X) ⊗ Y := lift (lift (𝟙 (X ⊗ Y)) (fst X Y)) (snd X Y)
    have hsplit : (α_ (A ⊗ X) Y Y).hom ≫ (H ≫ ((X ⊗ Y) ⊗ X) ◁ ΔY) ≫
        (α_ ((X ⊗ Y) ⊗ X) Y Y).inv =
        (lift f' (fst (A ⊗ X) Y) ▷ Y ≫ (α_ X (A ⊗ X) Y).hom ≫ X ◁ lift g' g' ≫
          (α_ X Y Y).inv) ≫ ψ ▷ Y := by
      have hf'_eq :
          (α_ (A ⊗ X) Y Y).hom ≫ p₁ =
            lift f' (fst (A ⊗ X) Y) ▷ Y ≫ (α_ X (A ⊗ X) Y).hom ≫ fst X ((A ⊗ X) ⊗ Y) := by
        dsimp only [p₁]
        rw [assoc_lift_fst_assoc]
        simp
      have hg'_eq :
          (α_ (A ⊗ X) Y Y).hom ≫ g₂ =
            lift f' (fst (A ⊗ X) Y) ▷ Y ≫ (α_ X (A ⊗ X) Y).hom ≫ snd X ((A ⊗ X) ⊗ Y) ≫ g' := by
        dsimp only [g₂]
        rw [assoc_lift_snd_assoc, assoc_snd_assoc]
        simp only [comp_lift_assoc, whiskerRight_fst_assoc, whiskerRight_snd, lift_snd]
      dsimp only [ΔY, H, ψ]
      ext
      · simp only [Category.assoc, associator_inv_fst_fst, whiskerLeft_fst, lift_fst,
          whiskerRight_fst, Category.id_comp]
        exact hf'_eq
      · simp only [Category.assoc, associator_inv_fst_fst, associator_inv_fst_snd,
          whiskerLeft_fst_assoc, whiskerLeft_snd_assoc, lift_fst_assoc, lift_fst, lift_snd,
          whiskerRight_fst, Category.id_comp]
        exact hg'_eq
      · simp only [Category.assoc, associator_inv_fst_fst, whiskerLeft_fst, lift_fst, lift_snd,
          whiskerRight_fst]
        exact hf'_eq
      · simp only [Category.assoc, associator_inv_fst_snd, whiskerLeft_snd_assoc, lift_fst,
          lift_snd, whiskerRight_fst, Category.comp_id]
        exact hg'_eq
      · simp only [Category.assoc, associator_inv_snd, whiskerLeft_snd_assoc, lift_snd,
          whiskerRight_snd, Category.comp_id]
        exact hg'_eq
    have hinnerY : trace (Y ⊗ Y) (H ≫ ((X ⊗ Y) ⊗ X) ◁ ΔY) =
        trace Y (trace Y (lift f' (fst (A ⊗ X) Y) ▷ Y ≫ (α_ X (A ⊗ X) Y).hom ≫
          X ◁ lift g' g' ≫ (α_ X Y Y).inv) ≫ ψ) := by
      rw [vanishing_tensor, hsplit, tightening_right]
    have htraceY1 : trace Y (lift f' (fst (A ⊗ X) Y) ▷ Y ≫ (α_ X (A ⊗ X) Y).hom ≫
        X ◁ lift g' g' ≫ (α_ X Y Y).inv) = lift f' (fst (A ⊗ X) Y ≫ hY) := by
      rw [tightening_left, superposing X (lift g' g'), lift_whiskerLeft]
    have htraceY2 : trace Y (lift f' (fst (A ⊗ X) Y ≫ hY) ≫ ψ) = lift (lift u hY) u := by
      have hψ : lift f' (fst (A ⊗ X) Y ≫ hY) ≫ ψ =
          lift (lift (lift f' (fst (A ⊗ X) Y ≫ hY)) f') (fst (A ⊗ X) Y ≫ hY) := by
        ext <;> simp [ψ]
      rw [hψ, trace_lift_eq]
      have hid : lift (𝟙 (A ⊗ X)) (trace Y (lift (fst (A ⊗ X) Y ≫ hY) (fst (A ⊗ X) Y ≫ hY))) =
          lift (𝟙 (A ⊗ X)) hY := by
        have hself : trace Y (lift (fst (A ⊗ X) Y ≫ hY) (fst (A ⊗ X) Y ≫ hY)) = hY := by
          rw [← comp_lift, trace_lift_fst_comp]
        rw [hself]
      rw [hid]
      ext <;> simp [u]
    rw [vanishing_tensor, hinner, ← sliding, hinnerY, htraceY1, htraceY2, trace_lift_eq]
    have hu : lift (𝟙 A) hX ≫ u = hX := by
      change lift (𝟙 A) (trace X (lift u u)) ≫ u = trace X (lift u u)
      exact (trace_lift_eq u u).symm
    ext
    · simp only [Category.assoc, lift_fst, lift_snd]
      exact hu
    · simp only [Category.assoc, lift_snd]
      rfl

variable (C) in
/-- Hasegawa's bijection between Conway operators and traced symmetric monoidal structures on any
symmetric Cartesian monoidal category `C`. -/
def conwayOperatorEquivTracedSymmetricCategory :
    ConwayOperator C ≃ TracedSymmetricCategory C where
  toFun c := @TracedSymmetricCategory.ofConwayOperator C _ _ _ c
  invFun t := @ConwayOperator.ofTracedSymmetricCategory C _ _ _ t
  left_inv c := by
    ext X A f
    change lift (𝟙 A) (c.fix X (lift f f ≫ snd X X)) ≫ lift f f ≫ fst X X = c.fix X f
    simp only [lift_snd, lift_fst]
    exact (c.fix_eq f).symm
  right_inv t := by
    ext X A B f
    change lift (𝟙 A) (t.trace X (lift (f ≫ snd B X) (f ≫ snd B X))) ≫ f ≫ fst B X =
      t.trace X f
    let _ : TracedSymmetricCategory C := t
    rw [← trace_lift_eq (f ≫ fst B X) (f ≫ snd B X), lift_comp_fst_snd]

/-- Applying `conwayOperatorEquivTracedSymmetricCategory C` produces
`TracedSymmetricCategory.ofConwayOperator`. -/
@[simp]
theorem conwayOperatorEquivTracedSymmetricCategory_apply [c : ConwayOperator C] :
    conwayOperatorEquivTracedSymmetricCategory C c =
      TracedSymmetricCategory.ofConwayOperator := rfl

/-- Applying `(conwayOperatorEquivTracedSymmetricCategory C).symm` produces
`ConwayOperator.ofTracedSymmetricCategory`. -/
@[simp]
theorem conwayOperatorEquivTracedSymmetricCategory_symm_apply [t : TracedSymmetricCategory C] :
    (conwayOperatorEquivTracedSymmetricCategory C).symm t =
      ConwayOperator.ofTracedSymmetricCategory := rfl

/-- Unfolding the trace of `TracedSymmetricCategory.ofConwayOperator`. -/
@[simp]
theorem TracedSymmetricCategory.ofConwayOperator_trace [ConwayOperator C]
    (X : C) {A B : C} (f : A ⊗ X ⟶ B ⊗ X) :
    (TracedSymmetricCategory.ofConwayOperator (C := C)).trace X f =
      lift (𝟙 A) (fix X (f ≫ snd B X)) ≫ f ≫ fst B X := rfl

/-- Unfolding the fixed-point operator of `ConwayOperator.ofTracedSymmetricCategory`. -/
@[simp]
theorem ConwayOperator.ofTracedSymmetricCategory_fix [TracedSymmetricCategory C]
    (X : C) {A : C} (f : A ⊗ X ⟶ X) :
    (ConwayOperator.ofTracedSymmetricCategory (C := C)).fix X f =
      trace X (lift f f) := rfl

end Hasegawa

end Conway

end CategoryTheory
