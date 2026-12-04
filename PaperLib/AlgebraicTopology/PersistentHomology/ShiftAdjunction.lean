module

public import PaperLib.AlgebraicTopology.PersistentHomology.Interleaving
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Persistence Shift Adjunction and Asymmetric Interleavings

This module develops diagram-level translation shift endofunctors and the persistence shift
adjunction over preordered additive groups, together with asymmetric `(u, v)`-interleavings over
preordered additive commutative monoids and their functorial calculus.

## Main declarations

- `CategoryTheory.Preorder.shiftDiagramFunctor`, `CategoryTheory.Preorder.shiftDiagramZeroIso`,
  `CategoryTheory.Preorder.shiftDiagramAddIso`, `CategoryTheory.Preorder.diagramShiftNatTrans`,
  `CategoryTheory.Preorder.shiftDiagramNegAddIso`, `CategoryTheory.Preorder.shiftDiagramAddNegIso`:
  whiskered shift endofunctors `X ↦ X[v]` on `Preorder.Diagram P C`, monoidal zero/addition and
  group-cancellation natural isomorphisms, and canonical nonnegative shift transitions `X ⟶ X[v]`.
- `CategoryTheory.Preorder.shiftDiagramHomEquiv`, `CategoryTheory.Preorder.shiftDiagramAdjunction`,
  `CategoryTheory.Preorder.clampedRampDiagram`, `CategoryTheory.Preorder.sublevelSetFunctor`,
  `CategoryTheory.Preorder.sublevelShiftNatTrans`: natural shift hom-equivalences, the persistence
  shift adjunction `(-)[-δ] ⊣ (-)[δ]` with explicit unit and counit components, clamped ramp strict
  shift-separation witnesses, and sublevel-set diagrams with faithful shifted morphisms.
- `CategoryTheory.AsymmetricInterleaving`, `CategoryTheory.AsymmetricInterleaving.φNatTrans`,
  `CategoryTheory.AsymmetricInterleaving.ψNatTrans`,
  `CategoryTheory.AsymmetricInterleaving.symmShiftEquiv`,
  `CategoryTheory.Interleaving.toAsymmetricZeroTwo`,
  `CategoryTheory.AsymmetricInterleaving.mono`, `CategoryTheory.AsymmetricInterleaving.symm`,
  `CategoryTheory.AsymmetricInterleaving.symmEquiv`, `CategoryTheory.AsymmetricInterleaving.trans`,
  `CategoryTheory.AsymmetricInterleaving.whiskerRight`: asymmetric `(u, v)`-interleavings on
  `Preorder.Diagram P C`, equivalence with symmetric `v`-interleavings, the `(0, 2 • v)` shift
  bridge, and functorial calculus.
-/

@[expose] public section

universe u

open PaperLib.CategoryTheory

namespace CategoryTheory

namespace Preorder

open PaperLib.CategoryTheory.Preorder

section ShiftDiagramMonoid

variable {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]
variable {C : Type*} [Category* C]

/-- Diagram-level translation shift endofunctor `X ↦ X[v]` on `Preorder.Diagram P C` sending
`X` to `p ↦ X.obj (p + v)` (definitionally equal to `(Functor.whiskeringLeft P P C).obj
(shiftFunctor v)`). -/
def shiftDiagramFunctor (v : P) : Diagram P C ⥤ Diagram P C where
  obj X :=
    { obj p := X.obj (p + v)
      map f := X.map (homOfLE (add_le_add_left f.le v))
      map_id p := (congrArg X.map (Subsingleton.elim _ (𝟙 (p + v)))).trans (X.map_id (p + v))
      map_comp f g :=
        (congrArg X.map (Subsingleton.elim _ (homOfLE (add_le_add_left f.le v) ≫
          homOfLE (add_le_add_left g.le v)))).trans (X.map_comp _ _) }
  map α :=
    { app p := α.app (p + v)
      naturality _ _ f := α.naturality (homOfLE (add_le_add_left f.le v)) }

/-- Definitional unfolding of `CategoryTheory.Preorder.shiftDiagramFunctor`. -/
lemma shiftDiagramFunctor_def (v : P) :
    shiftDiagramFunctor (C := C) v = (Functor.whiskeringLeft P P C).obj (shiftFunctor v) := rfl

/-- Object action of `shiftDiagramFunctor v` as right composition with `shiftFunctor v`. -/
@[grind =]
lemma shiftDiagramFunctor_obj (v : P) (X : Diagram P C) :
    (shiftDiagramFunctor v).obj X = shiftFunctor v ⋙ X := rfl

/-- Value of `(shiftDiagramFunctor v).obj X` at parameter `p`. -/
@[simp, grind =]
lemma shiftDiagramFunctor_obj_obj (v : P) (X : Diagram P C) (p : P) :
    ((shiftDiagramFunctor v).obj X).obj p = X.obj (p + v) := rfl

/-- Morphism action of `(shiftDiagramFunctor v).obj X` on `f : p ⟶ q`. -/
@[simp]
lemma shiftDiagramFunctor_obj_map (v : P) (X : Diagram P C) {p q : P} (f : p ⟶ q) :
    ((shiftDiagramFunctor v).obj X).map f = X.map (homOfLE (add_le_add_left f.le v)) := rfl

/-- Component of `(shiftDiagramFunctor v).map α` at parameter `p`. -/
@[simp, grind =]
lemma shiftDiagramFunctor_map_app (v : P) {X Y : Diagram P C} (α : X ⟶ Y) (p : P) :
    ((shiftDiagramFunctor v).map α).app p = α.app (p + v) := rfl

variable (P C) in
/-- Canonical natural isomorphism `shiftDiagramFunctor (0 : P) ≅ 𝟭 (Diagram P C)` induced by
`p + 0 = p`. -/
def shiftDiagramZeroIso : shiftDiagramFunctor (C := C) (0 : P) ≅ 𝟭 (Diagram P C) :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents
      (fun p ↦
        { hom := X.map (homOfLE (add_zero p).le)
          inv := X.map (homOfLE (add_zero p).ge)
          hom_inv_id := by
            dsimp only [Functor.id_obj, shiftDiagramFunctor_obj_obj]
            rw [← X.map_comp]
            exact (congrArg X.map (Subsingleton.elim _ _)).trans (X.map_id _)
          inv_hom_id := by
            dsimp only [Functor.id_obj, shiftDiagramFunctor_obj_obj]
            rw [← X.map_comp]
            exact (congrArg X.map (Subsingleton.elim _ _)).trans (X.map_id _) })
      fun {_ _} _ ↦ by
        dsimp only [shiftDiagramFunctor_obj_obj, shiftDiagramFunctor_obj_map, Functor.id_obj,
          Functor.id_map]
        rw [← X.map_comp, ← X.map_comp]
        exact congrArg X.map (Subsingleton.elim _ _))
    fun {_ _} α ↦ by
      ext p
      exact (α.naturality (homOfLE (add_zero p).le)).symm

/-- Forward component of `shiftDiagramZeroIso P C` at `X` and `p`. -/
@[simp, grind =]
lemma shiftDiagramZeroIso_hom_app_app (X : Diagram P C) (p : P) :
    ((shiftDiagramZeroIso P C).hom.app X).app p = X.map (homOfLE (add_zero p).le) := rfl

/-- Inverse component of `shiftDiagramZeroIso P C` at `X` and `p`. -/
@[simp, grind =]
lemma shiftDiagramZeroIso_inv_app_app (X : Diagram P C) (p : P) :
    ((shiftDiagramZeroIso P C).inv.app X).app p = X.map (homOfLE (add_zero p).ge) := rfl

variable (C) in
/-- Canonical natural isomorphism `shiftDiagramFunctor u ⋙ shiftDiagramFunctor w ≅
shiftDiagramFunctor (w + u)` induced by `(p + w) + u = p + (w + u)`. -/
def shiftDiagramAddIso (u w : P) :
    shiftDiagramFunctor (C := C) u ⋙ shiftDiagramFunctor (C := C) w ≅
      shiftDiagramFunctor (C := C) (w + u) :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents
      (fun p ↦
        { hom := X.map (homOfLE (add_assoc p w u).le)
          inv := X.map (homOfLE (add_assoc p w u).ge)
          hom_inv_id := by
            dsimp only [Functor.comp_obj, shiftDiagramFunctor_obj_obj]
            rw [← X.map_comp]
            exact (congrArg X.map (Subsingleton.elim _ _)).trans (X.map_id _)
          inv_hom_id := by
            dsimp only [Functor.comp_obj, shiftDiagramFunctor_obj_obj]
            rw [← X.map_comp]
            exact (congrArg X.map (Subsingleton.elim _ _)).trans (X.map_id _) })
      fun {_ _} _ ↦ by
        dsimp only [Functor.comp_obj, Functor.comp_map, shiftDiagramFunctor_obj_obj,
          shiftDiagramFunctor_obj_map]
        rw [← X.map_comp, ← X.map_comp]
        exact congrArg X.map (Subsingleton.elim _ _))
    fun {_ _} α ↦ by
      ext p
      exact (α.naturality (homOfLE (add_assoc p w u).le)).symm

/-- Forward component of `shiftDiagramAddIso C u w` at `X` and `p`. -/
@[simp, grind =]
lemma shiftDiagramAddIso_hom_app_app (u w : P) (X : Diagram P C) (p : P) :
    ((shiftDiagramAddIso C u w).hom.app X).app p = X.map (homOfLE (add_assoc p w u).le) := rfl

/-- Inverse component of `shiftDiagramAddIso C u w` at `X` and `p`. -/
@[simp, grind =]
lemma shiftDiagramAddIso_inv_app_app (u w : P) (X : Diagram P C) (p : P) :
    ((shiftDiagramAddIso C u w).inv.app X).app p = X.map (homOfLE (add_assoc p w u).ge) := rfl

/-- Internal persistence shift natural transformation `X ⟶ (shiftDiagramFunctor v).obj X`
for `0 ≤ v` in `P`, with component `X.map (homOfLE (p ≤ p + v))`. -/
def diagramShiftNatTrans (X : Diagram P C) {v : P} (hv : 0 ≤ v) :
    X ⟶ (shiftDiagramFunctor v).obj X where
  app p := X.map (homOfLE (le_add_of_nonneg_right hv))
  naturality {_ _} _ := by
    dsimp only [shiftDiagramFunctor_obj_obj, shiftDiagramFunctor_obj_map]
    rw [← X.map_comp, ← X.map_comp]
    exact congrArg X.map (Subsingleton.elim _ _)

/-- Definitional unfolding of `diagramShiftNatTrans`. -/
lemma diagramShiftNatTrans_def (X : Diagram P C) {v : P} (hv : 0 ≤ v) :
    diagramShiftNatTrans X hv =
      { app := fun q ↦ X.map (homOfLE (le_add_of_nonneg_right hv : q ≤ q + v))
        naturality := fun {_ _} f ↦ (diagramShiftNatTrans X hv).naturality f } := rfl

/-- Component of `diagramShiftNatTrans X hv` at `p`. -/
@[simp, grind =]
lemma diagramShiftNatTrans_app (X : Diagram P C) {v : P} (hv : 0 ≤ v) (p : P) :
    (diagramShiftNatTrans X hv).app p = X.map (homOfLE (le_add_of_nonneg_right hv)) := rfl

/-- Zero-shift coherence of `diagramShiftNatTrans`: `diagramShiftNatTrans X (le_refl 0)` agrees
with `(shiftDiagramZeroIso P C).inv.app X`. -/
@[simp]
theorem diagramShiftNatTrans_zero (X : Diagram P C) :
    diagramShiftNatTrans X (le_refl (0 : P)) = (shiftDiagramZeroIso P C).inv.app X := rfl

/-- Cocycle composition law for internal diagram shift natural transformations: composing
`diagramShiftNatTrans X hv₁` with `(shiftDiagramFunctor v₁).map (diagramShiftNatTrans X hv₂)` at
`p` yields `X.map (homOfLE (p ≤ (p + v₁) + v₂))`. -/
theorem diagramShiftNatTrans_comp_map (X : Diagram P C) {v₁ v₂ : P} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂)
    (p : P) :
    (diagramShiftNatTrans X hv₁ ≫ (shiftDiagramFunctor v₁).map (diagramShiftNatTrans X hv₂)).app p =
      X.map (homOfLE ((le_add_of_nonneg_right hv₁).trans (le_add_of_nonneg_right hv₂))) :=
  (X.map_comp _ _).symm.trans (congrArg X.map (Subsingleton.elim _ _))

end ShiftDiagramMonoid

section ShiftDiagramGroup

variable {G : Type*} [AddCommGroup G] [Preorder G] [IsOrderedAddMonoid G]
variable {C : Type*} [Category* C]

variable (C) in
/-- Group cancellation natural isomorphism `shiftDiagramFunctor (-δ) ⋙ shiftDiagramFunctor δ ≅
𝟭 (Diagram G C)` induced by `(r + δ) + (-δ) = r`. -/
def shiftDiagramNegAddIso (δ : G) :
    shiftDiagramFunctor (C := C) (-δ) ⋙ shiftDiagramFunctor (C := C) δ ≅ 𝟭 (Diagram G C) :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents
      (fun r ↦
        { hom := X.map (homOfLE (add_neg_cancel_right r δ).le)
          inv := X.map (homOfLE (add_neg_cancel_right r δ).ge)
          hom_inv_id := by
            dsimp only [Functor.comp_obj, Functor.id_obj, shiftDiagramFunctor_obj_obj]
            rw [← X.map_comp]
            exact (congrArg X.map (Subsingleton.elim _ _)).trans (X.map_id _)
          inv_hom_id := by
            dsimp only [Functor.comp_obj, Functor.id_obj, shiftDiagramFunctor_obj_obj]
            rw [← X.map_comp]
            exact (congrArg X.map (Subsingleton.elim _ _)).trans (X.map_id _) })
      fun {_ _} _ ↦ by
        dsimp only [Functor.comp_obj, Functor.comp_map, shiftDiagramFunctor_obj_obj,
          shiftDiagramFunctor_obj_map, Functor.id_obj, Functor.id_map]
        rw [← X.map_comp, ← X.map_comp]
        exact congrArg X.map (Subsingleton.elim _ _))
    fun {_ _} α ↦ by
      ext r
      exact (α.naturality (homOfLE (add_neg_cancel_right r δ).le)).symm

/-- Forward component of `shiftDiagramNegAddIso C δ` at `X` and `r`. -/
@[simp, grind =]
lemma shiftDiagramNegAddIso_hom_app_app (δ : G) (X : Diagram G C) (r : G) :
    ((shiftDiagramNegAddIso C δ).hom.app X).app r =
      X.map (homOfLE (add_neg_cancel_right r δ).le) := rfl

/-- Inverse component of `shiftDiagramNegAddIso C δ` at `X` and `r`. -/
@[simp, grind =]
lemma shiftDiagramNegAddIso_inv_app_app (δ : G) (X : Diagram G C) (r : G) :
    ((shiftDiagramNegAddIso C δ).inv.app X).app r =
      X.map (homOfLE (add_neg_cancel_right r δ).ge) := rfl

variable (C) in
/-- Group cancellation natural isomorphism `shiftDiagramFunctor δ ⋙ shiftDiagramFunctor (-δ) ≅
𝟭 (Diagram G C)` induced by `(r + (-δ)) + δ = r`. -/
def shiftDiagramAddNegIso (δ : G) :
    shiftDiagramFunctor (C := C) δ ⋙ shiftDiagramFunctor (C := C) (-δ) ≅ 𝟭 (Diagram G C) :=
  NatIso.ofComponents
    (fun X ↦ NatIso.ofComponents
      (fun r ↦
        { hom := X.map (homOfLE (neg_add_cancel_right r δ).le)
          inv := X.map (homOfLE (neg_add_cancel_right r δ).ge)
          hom_inv_id := by
            dsimp only [Functor.comp_obj, Functor.id_obj, shiftDiagramFunctor_obj_obj]
            rw [← X.map_comp]
            exact (congrArg X.map (Subsingleton.elim _ _)).trans (X.map_id _)
          inv_hom_id := by
            dsimp only [Functor.comp_obj, Functor.id_obj, shiftDiagramFunctor_obj_obj]
            rw [← X.map_comp]
            exact (congrArg X.map (Subsingleton.elim _ _)).trans (X.map_id _) })
      fun {_ _} _ ↦ by
        dsimp only [Functor.comp_obj, Functor.comp_map, shiftDiagramFunctor_obj_obj,
          shiftDiagramFunctor_obj_map, Functor.id_obj, Functor.id_map]
        rw [← X.map_comp, ← X.map_comp]
        exact congrArg X.map (Subsingleton.elim _ _))
    fun {_ _} α ↦ by
      ext r
      exact (α.naturality (homOfLE (neg_add_cancel_right r δ).le)).symm

/-- Forward component of `shiftDiagramAddNegIso C δ` at `X` and `r`. -/
@[simp, grind =]
lemma shiftDiagramAddNegIso_hom_app_app (δ : G) (X : Diagram G C) (r : G) :
    ((shiftDiagramAddNegIso C δ).hom.app X).app r =
      X.map (homOfLE (neg_add_cancel_right r δ).le) := rfl

/-- Inverse component of `shiftDiagramAddNegIso C δ` at `X` and `r`. -/
@[simp, grind =]
lemma shiftDiagramAddNegIso_inv_app_app (δ : G) (X : Diagram G C) (r : G) :
    ((shiftDiagramAddNegIso C δ).inv.app X).app r =
      X.map (homOfLE (neg_add_cancel_right r δ).ge) := rfl

/-- Natural hom-set bijection `((shiftDiagramFunctor (-ε)).obj X ⟶ (shiftDiagramFunctor δ).obj Y) ≃
(X ⟶ (shiftDiagramFunctor (ε + δ)).obj Y)` over a preordered additive commutative group `G`. -/
def shiftDiagramHomEquiv (ε δ : G) (X Y : Diagram G C) :
    ((shiftDiagramFunctor (-ε)).obj X ⟶ (shiftDiagramFunctor δ).obj Y) ≃
      (X ⟶ (shiftDiagramFunctor (ε + δ)).obj Y) where
  toFun α :=
    { app r :=
        X.map (homOfLE (add_neg_cancel_right r ε).ge) ≫
          α.app (r + ε) ≫
          Y.map (homOfLE (add_assoc r ε δ).le)
      naturality {r s} f := by
        let ux := X.map (homOfLE (add_neg_cancel_right r ε).ge)
        let vx := X.map (homOfLE (add_neg_cancel_right s ε).ge)
        let f' := X.map (homOfLE (add_le_add_left (add_le_add_left f.le ε) (-ε)))
        let g' := Y.map (homOfLE (add_le_add_left (add_le_add_left f.le ε) δ))
        let uy := Y.map (homOfLE (add_assoc r ε δ).le)
        let vy := Y.map (homOfLE (add_assoc s ε δ).le)
        let fy := Y.map (homOfLE (add_le_add_left f.le (ε + δ)))
        have hX : X.map f ≫ vx = ux ≫ f' :=
            (X.map_comp _ _).symm.trans
            ((congrArg X.map (Subsingleton.elim _ _)).trans (X.map_comp _ _))
        have hY : g' ≫ vy = uy ≫ fy :=
            (Y.map_comp _ _).symm.trans
            ((congrArg Y.map (Subsingleton.elim _ _)).trans (Y.map_comp _ _))
        have hα : f' ≫ α.app (s + ε) = α.app (r + ε) ≫ g' :=
          α.naturality (homOfLE (add_le_add_left f.le ε))
        calc X.map f ≫ (vx ≫ α.app (s + ε) ≫ vy)
            = (X.map f ≫ vx) ≫ (α.app (s + ε) ≫ vy) := (Category.assoc _ _ _).symm
          _ = (ux ≫ f') ≫ (α.app (s + ε) ≫ vy) := congrArg (fun k ↦ k ≫ (α.app (s + ε) ≫ vy)) hX
          _ = ux ≫ (f' ≫ (α.app (s + ε) ≫ vy)) := Category.assoc _ _ _
          _ = ux ≫ ((f' ≫ α.app (s + ε)) ≫ vy) := congrArg (ux ≫ ·) (Category.assoc _ _ _).symm
          _ = ux ≫ ((α.app (r + ε) ≫ g') ≫ vy) := congrArg (fun k ↦ ux ≫ (k ≫ vy)) hα
          _ = ux ≫ (α.app (r + ε) ≫ (g' ≫ vy)) := congrArg (ux ≫ ·) (Category.assoc _ _ _)
          _ = ux ≫ (α.app (r + ε) ≫ (uy ≫ fy)) := congrArg (fun k ↦ ux ≫ (α.app (r + ε) ≫ k)) hY
          _ = ux ≫ ((α.app (r + ε) ≫ uy) ≫ fy) := congrArg (ux ≫ ·) (Category.assoc _ _ _).symm
          _ = (ux ≫ (α.app (r + ε) ≫ uy)) ≫ fy := (Category.assoc _ _ _).symm }
  invFun β :=
    { app r :=
        β.app (r + -ε) ≫ Y.map (homOfLE ((add_assoc (r + -ε) ε δ).ge.trans
          (add_le_add_left (neg_add_cancel_right r ε).le δ)))
      naturality {r s} f := by
        let fx := X.map (homOfLE (add_le_add_left f.le (-ε)))
        let g' := Y.map (homOfLE (add_le_add_left (add_le_add_left f.le (-ε)) (ε + δ)))
        let uy := Y.map (homOfLE ((add_assoc (r + -ε) ε δ).ge.trans
          (add_le_add_left (neg_add_cancel_right r ε).le δ)))
        let vy := Y.map (homOfLE ((add_assoc (s + -ε) ε δ).ge.trans
          (add_le_add_left (neg_add_cancel_right s ε).le δ)))
        let fy := Y.map (homOfLE (add_le_add_left f.le δ))
        have hβ : fx ≫ β.app (s + -ε) = β.app (r + -ε) ≫ g' :=
          β.naturality (homOfLE (add_le_add_left f.le (-ε)))
        have hY : g' ≫ vy = uy ≫ fy :=
            (Y.map_comp _ _).symm.trans
            ((congrArg Y.map (Subsingleton.elim _ _)).trans (Y.map_comp _ _))
        calc fx ≫ (β.app (s + -ε) ≫ vy)
            = (fx ≫ β.app (s + -ε)) ≫ vy := (Category.assoc _ _ _).symm
          _ = (β.app (r + -ε) ≫ g') ≫ vy := congrArg (fun k ↦ k ≫ vy) hβ
          _ = β.app (r + -ε) ≫ (g' ≫ vy) := Category.assoc _ _ _
          _ = β.app (r + -ε) ≫ (uy ≫ fy) := congrArg (fun k ↦ β.app (r + -ε) ≫ k) hY
          _ = (β.app (r + -ε) ≫ uy) ≫ fy := (Category.assoc _ _ _).symm }
  left_inv α := by
    ext r
    let ux : ((shiftDiagramFunctor (-ε)).obj X).obj r ⟶ X.obj (r + -ε + ε + -ε) :=
      X.map (homOfLE (add_neg_cancel_right (r + -ε) ε).ge)
    let fx : X.obj (r + -ε + ε + -ε) ⟶ ((shiftDiagramFunctor (-ε)).obj X).obj r :=
      ((shiftDiagramFunctor (-ε)).obj X).map (homOfLE (neg_add_cancel_right r ε).le)
    let uy : ((shiftDiagramFunctor δ).obj Y).obj (r + -ε + ε) ⟶ Y.obj (r + -ε + (ε + δ)) :=
      Y.map (homOfLE (add_assoc (r + -ε) ε δ).le)
    let vy : Y.obj (r + -ε + (ε + δ)) ⟶ ((shiftDiagramFunctor δ).obj Y).obj r :=
      Y.map (homOfLE ((add_assoc (r + -ε) ε δ).ge.trans
          (add_le_add_left (neg_add_cancel_right r ε).le δ)))
    let fy : ((shiftDiagramFunctor δ).obj Y).obj (r + -ε + ε) ⟶
        ((shiftDiagramFunctor δ).obj Y).obj r :=
      ((shiftDiagramFunctor δ).obj Y).map (homOfLE (neg_add_cancel_right r ε).le)
    have hα : fx ≫ α.app r = α.app (r + -ε + ε) ≫ fy :=
      α.naturality (homOfLE (neg_add_cancel_right r ε).le)
    have hY : uy ≫ vy = fy :=
      (Y.map_comp _ _).symm.trans (congrArg Y.map (Subsingleton.elim _ _))
    have hX : ux ≫ fx = 𝟙 (((shiftDiagramFunctor (-ε)).obj X).obj r) :=
      (X.map_comp _ _).symm.trans ((congrArg X.map (Subsingleton.elim _ _)).trans (X.map_id _))
    exact (Category.assoc ux _ vy).trans
      ((congrArg (fun k ↦ ux ≫ k) ((Category.assoc _ uy vy).trans
        ((congrArg (fun k ↦ α.app (r + -ε + ε) ≫ k) hY).trans hα.symm))).trans
        ((Category.assoc ux fx (α.app r)).symm.trans
          ((congrArg (fun k ↦ k ≫ α.app r) hX).trans (Category.id_comp (α.app r)))))
  right_inv β := by
    ext r
    let ux : X.obj r ⟶ X.obj (r + ε + -ε) := X.map (homOfLE (add_neg_cancel_right r ε).ge)
    let gy : ((shiftDiagramFunctor (ε + δ)).obj Y).obj r ⟶
        ((shiftDiagramFunctor (ε + δ)).obj Y).obj (r + ε + -ε) :=
      ((shiftDiagramFunctor (ε + δ)).obj Y).map (homOfLE (add_neg_cancel_right r ε).ge)
    let vy : ((shiftDiagramFunctor (ε + δ)).obj Y).obj (r + ε + -ε) ⟶ Y.obj (r + ε + δ) :=
      Y.map (homOfLE ((add_assoc (r + ε + -ε) ε δ).ge.trans
          (add_le_add_left (neg_add_cancel_right (r + ε) ε).le δ)))
    let uy : Y.obj (r + ε + δ) ⟶ ((shiftDiagramFunctor (ε + δ)).obj Y).obj r :=
      Y.map (homOfLE (add_assoc r ε δ).le)
    have hβ : ux ≫ β.app (r + ε + -ε) = β.app r ≫ gy :=
      β.naturality (homOfLE (add_neg_cancel_right r ε).ge)
    have hY : gy ≫ (vy ≫ uy) = 𝟙 (((shiftDiagramFunctor (ε + δ)).obj Y).obj r) :=
      (congrArg (fun k ↦ gy ≫ k) (Y.map_comp _ _).symm).trans
        ((Y.map_comp _ _).symm.trans
          ((congrArg Y.map (Subsingleton.elim _ _)).trans (Y.map_id _)))
    exact (congrArg (fun k ↦ ux ≫ k) (Category.assoc _ vy uy)).trans
      ((Category.assoc ux (β.app (r + ε + -ε)) (vy ≫ uy)).symm.trans
        ((congrArg (fun k ↦ k ≫ (vy ≫ uy)) hβ).trans
          ((Category.assoc (β.app r) gy (vy ≫ uy)).trans
            ((congrArg (fun k ↦ β.app r ≫ k) hY).trans (Category.comp_id (β.app r))))))

/-- Component unfolding of `shiftDiagramHomEquiv`. -/
lemma shiftDiagramHomEquiv_def (ε δ : G) (X Y : Diagram G C)
    (α : (shiftDiagramFunctor (-ε)).obj X ⟶ (shiftDiagramFunctor δ).obj Y) (r : G) :
    ((shiftDiagramHomEquiv ε δ X Y α).app r) =
      X.map (homOfLE (add_neg_cancel_right r ε).ge) ≫
        α.app (r + ε) ≫
        Y.map (homOfLE (add_assoc r ε δ).le) := rfl

/-- Forward component formula for `shiftDiagramHomEquiv`. -/
@[simp, grind =]
lemma shiftDiagramHomEquiv_apply_app (ε δ : G) {X Y : Diagram G C}
    (α : (shiftDiagramFunctor (-ε)).obj X ⟶ (shiftDiagramFunctor δ).obj Y) (r : G) :
    (shiftDiagramHomEquiv ε δ X Y α).app r =
      X.map (homOfLE (add_neg_cancel_right r ε).ge) ≫
        α.app (r + ε) ≫
        Y.map (homOfLE (add_assoc r ε δ).le) := rfl

/-- Inverse component formula for `shiftDiagramHomEquiv`. -/
@[simp, grind =]
lemma shiftDiagramHomEquiv_symm_apply_app (ε δ : G) {X Y : Diagram G C}
    (β : X ⟶ (shiftDiagramFunctor (ε + δ)).obj Y) (r : G) :
    ((shiftDiagramHomEquiv ε δ X Y).symm β).app r =
      β.app (r + -ε) ≫ Y.map (homOfLE ((add_assoc (r + -ε) ε δ).ge.trans
          (add_le_add_left (neg_add_cancel_right r ε).le δ))) := rfl

/-- Left naturality of `shiftDiagramHomEquiv` with respect to `f : X' ⟶ X`. -/
theorem shiftDiagramHomEquiv_naturality_left (ε δ : G) {X' X Y : Diagram G C} (f : X' ⟶ X)
    (α : (shiftDiagramFunctor (-ε)).obj X ⟶ (shiftDiagramFunctor δ).obj Y) :
    shiftDiagramHomEquiv ε δ X' Y ((shiftDiagramFunctor (-ε)).map f ≫ α) =
      f ≫ shiftDiagramHomEquiv ε δ X Y α := by
  ext r
  let ux' := X'.map (homOfLE (add_neg_cancel_right r ε).ge)
  let ux := X.map (homOfLE (add_neg_cancel_right r ε).ge)
  let tail := α.app (r + ε) ≫ Y.map (homOfLE (add_assoc r ε δ).le)
  have hf : ux' ≫ f.app (r + ε + -ε) = f.app r ≫ ux :=
    f.naturality (homOfLE (add_neg_cancel_right r ε).ge)
  calc ux' ≫ ((f.app (r + ε + -ε) ≫ α.app (r + ε)) ≫ Y.map (homOfLE (add_assoc r ε δ).le))
      = ux' ≫ (f.app (r + ε + -ε) ≫ tail) := congrArg (fun k ↦ ux' ≫ k) (Category.assoc _ _ _)
    _ = (ux' ≫ f.app (r + ε + -ε)) ≫ tail := (Category.assoc _ _ _).symm
    _ = (f.app r ≫ ux) ≫ tail := congrArg (fun k ↦ k ≫ tail) hf
    _ = f.app r ≫ (ux ≫ tail) := Category.assoc _ _ _

/-- Right naturality of `shiftDiagramHomEquiv` with respect to `g : Y ⟶ Y'`. -/
theorem shiftDiagramHomEquiv_naturality_right (ε δ : G) {X Y Y' : Diagram G C}
    (α : (shiftDiagramFunctor (-ε)).obj X ⟶ (shiftDiagramFunctor δ).obj Y) (g : Y ⟶ Y') :
    shiftDiagramHomEquiv ε δ X Y' (α ≫ (shiftDiagramFunctor δ).map g) =
      shiftDiagramHomEquiv ε δ X Y α ≫ (shiftDiagramFunctor (ε + δ)).map g := by
  ext r
  let ux := X.map (homOfLE (add_neg_cancel_right r ε).ge)
  let uy := Y.map (homOfLE (add_assoc r ε δ).le)
  let uy' := Y'.map (homOfLE (add_assoc r ε δ).le)
  have hg : g.app (r + ε + δ) ≫ uy' = uy ≫ g.app (r + (ε + δ)) :=
    (g.naturality (homOfLE (add_assoc r ε δ).le)).symm
  calc ux ≫ ((α.app (r + ε) ≫ g.app (r + ε + δ)) ≫ uy')
      = ux ≫ (α.app (r + ε) ≫ (g.app (r + ε + δ) ≫ uy')) :=
          congrArg (fun k ↦ ux ≫ k) (Category.assoc _ _ _)
    _ = ux ≫ (α.app (r + ε) ≫ (uy ≫ g.app (r + (ε + δ)))) :=
          congrArg (fun k ↦ ux ≫ (α.app (r + ε) ≫ k)) hg
    _ = ux ≫ ((α.app (r + ε) ≫ uy) ≫ g.app (r + (ε + δ))) :=
          congrArg (fun k ↦ ux ≫ k) (Category.assoc _ _ _).symm
    _ = (ux ≫ (α.app (r + ε) ≫ uy)) ≫ g.app (r + (ε + δ)) := (Category.assoc _ _ _).symm

/-- Left naturality of `(shiftDiagramHomEquiv ε δ _ _).symm` with respect to `f : X' ⟶ X`. -/
theorem shiftDiagramHomEquiv_symm_naturality_left (ε δ : G) {X' X Y : Diagram G C} (f : X' ⟶ X)
    (β : X ⟶ (shiftDiagramFunctor (ε + δ)).obj Y) :
    (shiftDiagramHomEquiv ε δ X' Y).symm (f ≫ β) =
      (shiftDiagramFunctor (-ε)).map f ≫ (shiftDiagramHomEquiv ε δ X Y).symm β := by
  ext r
  exact Category.assoc (f.app (r + -ε)) (β.app (r + -ε))
    (Y.map (homOfLE ((add_assoc (r + -ε) ε δ).ge.trans
          (add_le_add_left (neg_add_cancel_right r ε).le δ))))

/-- Right naturality of `(shiftDiagramHomEquiv ε δ _ _).symm` with respect to `g : Y ⟶ Y'`. -/
theorem shiftDiagramHomEquiv_symm_naturality_right (ε δ : G) {X Y Y' : Diagram G C}
    (β : X ⟶ (shiftDiagramFunctor (ε + δ)).obj Y) (g : Y ⟶ Y') :
    (shiftDiagramHomEquiv ε δ X Y').symm (β ≫ (shiftDiagramFunctor (ε + δ)).map g) =
      (shiftDiagramHomEquiv ε δ X Y).symm β ≫ (shiftDiagramFunctor δ).map g := by
  ext r
  let uy := Y.map (homOfLE ((add_assoc (r + -ε) ε δ).ge.trans
          (add_le_add_left (neg_add_cancel_right r ε).le δ)))
  let uy' := Y'.map (homOfLE ((add_assoc (r + -ε) ε δ).ge.trans
          (add_le_add_left (neg_add_cancel_right r ε).le δ)))
  have hg : g.app (r + -ε + (ε + δ)) ≫ uy' = uy ≫ g.app (r + δ) :=
    (g.naturality (homOfLE ((add_assoc (r + -ε) ε δ).ge.trans
          (add_le_add_left (neg_add_cancel_right r ε).le δ)))).symm
  calc (β.app (r + -ε) ≫ g.app (r + -ε + (ε + δ))) ≫ uy'
      = β.app (r + -ε) ≫ (g.app (r + -ε + (ε + δ)) ≫ uy') := Category.assoc _ _ _
    _ = β.app (r + -ε) ≫ (uy ≫ g.app (r + δ)) := congrArg (fun k ↦ β.app (r + -ε) ≫ k) hg
    _ = (β.app (r + -ε) ≫ uy) ≫ g.app (r + δ) := (Category.assoc _ _ _).symm

variable (C) in
/-- Universal persistence shift adjunction `shiftDiagramFunctor (-δ) ⊣ shiftDiagramFunctor δ` on
`Diagram G C` over any preordered additive commutative group `G`. -/
def shiftDiagramAdjunction (δ : G) :
    shiftDiagramFunctor (C := C) (-δ) ⊣ shiftDiagramFunctor (C := C) δ :=
  Adjunction.mkOfUnitCounit
    { unit := (shiftDiagramNegAddIso C δ).inv
      counit := (shiftDiagramAddNegIso C δ).hom
      left_triangle := by
        ext X r
        exact (congrArg (X.map _ ≫ ·) (Category.id_comp _)).trans
          ((X.map_comp _ _).symm.trans ((congrArg X.map (Subsingleton.elim _ _)).trans
            (X.map_id (r + -δ))))
      right_triangle := by
        ext Y r
        exact (congrArg (Y.map _ ≫ ·) (Category.id_comp _)).trans
          ((Y.map_comp _ _).symm.trans ((congrArg Y.map (Subsingleton.elim _ _)).trans
            (Y.map_id (r + δ)))) }

/-- Unit component of `shiftDiagramAdjunction C δ` at `X` and `r`. -/
@[simp, grind =]
lemma shiftDiagramAdjunction_unit_app_app (δ : G) (X : Diagram G C) (r : G) :
    ((shiftDiagramAdjunction C δ).unit.app X).app r =
      X.map (homOfLE (add_neg_cancel_right r δ).ge) := rfl

/-- Counit component of `shiftDiagramAdjunction C δ` at `Y` and `r`. -/
@[simp, grind =]
lemma shiftDiagramAdjunction_counit_app_app (δ : G) (Y : Diagram G C) (r : G) :
    ((shiftDiagramAdjunction C δ).counit.app Y).app r =
      Y.map (homOfLE (neg_add_cancel_right r δ).le) := rfl

end ShiftDiagramGroup

section ClampedRampAndSublevel

/-- Clamped ramp persistence diagram `r ↦ max 0 (r + r)` on a linearly ordered additive
commutative group `G`. -/
def clampedRampDiagram (G : Type*) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] :
    Diagram G G where
  obj r := max 0 (r + r)
  map f := homOfLE (max_le_max le_rfl (add_le_add f.le f.le))

/-- Definitional unfolding of `clampedRampDiagram`. -/
lemma clampedRampDiagram_def (G : Type*) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] :
    clampedRampDiagram G =
      { obj := fun r ↦ max 0 (r + r)
        map := fun f ↦ homOfLE (max_le_max le_rfl (add_le_add f.le f.le)) } := rfl

/-- Object evaluation of `clampedRampDiagram G` at `r`. -/
@[simp, grind =]
lemma clampedRampDiagram_obj (G : Type*) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (r : G) :
    (clampedRampDiagram G).obj r = max 0 (r + r) := rfl

/-- Morphism action of `clampedRampDiagram G` on `f : r ⟶ s`. -/
@[simp]
lemma clampedRampDiagram_map (G : Type*) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    {r s : G} (f : r ⟶ s) :
    (clampedRampDiagram G).map f = homOfLE (max_le_max le_rfl (add_le_add f.le f.le)) := rfl

/-- Strict forward-shift separation on `clampedRampDiagram`: for `0 < δ`, shifting
`clampedRampDiagram G` by `δ` strictly alters its value at `δ`. -/
theorem shiftDiagramFunctor_clampedRampDiagram_obj_ne
    {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {δ : G} (hδ : 0 < δ) :
    ((shiftDiagramFunctor δ).obj (clampedRampDiagram G)).obj δ ≠
      (clampedRampDiagram G).obj δ := by
  have h2 : 0 ≤ δ + δ := add_nonneg hδ.le hδ.le
  have h4 : 0 ≤ (δ + δ) + (δ + δ) := add_nonneg h2 h2
  simp only [shiftDiagramFunctor_obj_obj, clampedRampDiagram_obj, max_eq_right h4, max_eq_right h2]
  exact (lt_add_of_pos_right (δ + δ) (add_pos hδ hδ)).ne'

/-- Strict backward-shift separation on `clampedRampDiagram`: for `0 < δ`, shifting
`clampedRampDiagram G` by `-δ` strictly alters its value at `δ`. -/
theorem shiftDiagramFunctor_neg_clampedRampDiagram_obj_ne
    {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {δ : G} (hδ : 0 < δ) :
    ((shiftDiagramFunctor (-δ)).obj (clampedRampDiagram G)).obj δ ≠
      (clampedRampDiagram G).obj δ := by
  have h2 : 0 ≤ δ + δ := add_nonneg hδ.le hδ.le
  simp only [shiftDiagramFunctor_obj_obj, clampedRampDiagram_obj, add_neg_cancel, add_zero,
    max_self, max_eq_right h2]
  exact (add_pos hδ hδ).ne

/-- Concrete witness on `ℤ` showing that `shiftDiagramFunctor (1 : ℤ)` strictly alters
`clampedRampDiagram ℤ` at level `1`. -/
theorem shiftDiagramFunctor_clampedRampDiagram_int_one_ne :
    ((shiftDiagramFunctor (1 : ℤ)).obj (clampedRampDiagram ℤ)).obj 1 ≠
      (clampedRampDiagram ℤ).obj 1 :=
  shiftDiagramFunctor_clampedRampDiagram_obj_ne Int.zero_lt_one

/-- Concrete witness on `ℤ` showing that `shiftDiagramFunctor (-1 : ℤ)` strictly alters
`clampedRampDiagram ℤ` at level `1`. -/
theorem shiftDiagramFunctor_neg_clampedRampDiagram_int_one_ne :
    ((shiftDiagramFunctor (-1 : ℤ)).obj (clampedRampDiagram ℤ)).obj 1 ≠
      (clampedRampDiagram ℤ).obj 1 :=
  shiftDiagramFunctor_neg_clampedRampDiagram_obj_ne Int.zero_lt_one

/-- Sublevel-set persistence diagram `p ↦ {x : S // τ x ≤ p}` in `Diagram P (Type u)` associated
with a filtration function `τ : S → P` into a preordered set `P`. -/
def sublevelSetFunctor {P : Type*} [Preorder P] {S : Type u} (τ : S → P) : Diagram P (Type u) where
  obj p := {x : S // τ x ≤ p}
  map f := TypeCat.ofHom (fun x ↦ ⟨x.1, x.2.trans f.le⟩)

/-- Definitional unfolding of `sublevelSetFunctor`. -/
lemma sublevelSetFunctor_def {P : Type*} [Preorder P] {S : Type u} (τ : S → P) :
    sublevelSetFunctor τ =
      { obj := fun p ↦ {x : S // τ x ≤ p}
        map := fun f ↦ TypeCat.ofHom (fun x ↦ ⟨x.1, x.2.trans f.le⟩) } := rfl

/-- Object evaluation of `sublevelSetFunctor τ` at `p`. -/
@[simp, grind =]
lemma sublevelSetFunctor_obj {P : Type*} [Preorder P] {S : Type u} (τ : S → P) (p : P) :
    (sublevelSetFunctor τ).obj p = {x : S // τ x ≤ p} := rfl

/-- Morphism action of `sublevelSetFunctor τ` on underlying elements. -/
@[grind =]
lemma sublevelSetFunctor_map_apply_coe {P : Type*} [Preorder P] {S : Type u} (τ : S → P)
    {p q : P} (f : p ⟶ q) (x : (sublevelSetFunctor τ).obj p) :
    (((sublevelSetFunctor τ).map f x) : {y : S // τ y ≤ q}).1 = x.1 := rfl

/-- Canonical `v`-shifted morphism `sublevelSetFunctor τ ⟶ (shiftDiagramFunctor v).obj
(sublevelSetFunctor σ)` induced by `h : S → T` satisfying `∀ x, σ (h x) ≤ τ x + v`. -/
def sublevelShiftNatTrans {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]
    {S T : Type u} (v : P) {τ : S → P} {σ : T → P} (h : S → T)
    (hle : ∀ x : S, σ (h x) ≤ τ x + v) :
    sublevelSetFunctor τ ⟶ (shiftDiagramFunctor v).obj (sublevelSetFunctor σ) where
  app _ := TypeCat.ofHom (fun x ↦ ⟨h x.1, (hle x.1).trans (add_le_add_left x.2 v)⟩)
  naturality _ _ _ := rfl

/-- Definitional unfolding of `sublevelShiftNatTrans`. -/
lemma sublevelShiftNatTrans_def {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]
    {S T : Type u} (v : P) {τ : S → P} {σ : T → P} (h : S → T)
    (hle : ∀ x : S, σ (h x) ≤ τ x + v) :
    sublevelShiftNatTrans v h hle =
      { app := fun _ ↦ TypeCat.ofHom (fun x ↦ ⟨h x.1, (hle x.1).trans (add_le_add_left x.2 v)⟩)
        naturality := fun _ _ _ ↦ rfl } := rfl

/-- Action of `sublevelShiftNatTrans v h hle` on underlying ambient elements. -/
@[grind =]
lemma sublevelShiftNatTrans_app_apply_coe {P : Type*} [AddCommMonoid P] [Preorder P]
    [IsOrderedAddMonoid P] {S T : Type u} (v : P) {τ : S → P} {σ : T → P} (h : S → T)
    (hle : ∀ x : S, σ (h x) ≤ τ x + v) (p : P) (x : (sublevelSetFunctor τ).obj p) :
    (((sublevelShiftNatTrans v h hle).app p x) : {y : T // σ y ≤ p + v}).1 = h x.1 := rfl

/-- Faithfulness of `sublevelShiftNatTrans` on active sublevels: two maps `h₁, h₂ : S → T` that
disagree at some `x : S` with `τ x ≤ p` induce distinct `v`-shifted morphisms. -/
theorem sublevelShiftNatTrans_ne_of_exists {P : Type*} [AddCommMonoid P] [Preorder P]
    [IsOrderedAddMonoid P] {S T : Type u} (v p : P) {τ : S → P} {σ : T → P} (h₁ h₂ : S → T)
    (hle₁ : ∀ x : S, σ (h₁ x) ≤ τ x + v) (hle₂ : ∀ x : S, σ (h₂ x) ≤ τ x + v)
    {x : S} (hx : τ x ≤ p) (hne : h₁ x ≠ h₂ x) :
    sublevelShiftNatTrans v h₁ hle₁ ≠ sublevelShiftNatTrans v h₂ hle₂ := fun heq ↦
  hne (congrArg (fun α ↦ (((α.app p ⟨x, hx⟩) : {y : T // σ y ≤ p + v}).1)) heq)

/-- Concrete faithfulness witness on `ℤ`: `n ↦ 2 * n` and `n ↦ 2 * n + 1` induce distinct
`1`-shifted morphisms `sublevelSetFunctor (2 * ·) ⟶ (shiftDiagramFunctor 1).obj
(sublevelSetFunctor id)`. -/
theorem sublevelShiftNatTrans_int_ne_witness :
    sublevelShiftNatTrans (1 : ℤ) (τ := fun n : ℤ ↦ 2 * n) (σ := fun n : ℤ ↦ n)
        (fun n ↦ 2 * n) (fun _ ↦ by omega) ≠
      sublevelShiftNatTrans (1 : ℤ) (τ := fun n : ℤ ↦ 2 * n) (σ := fun n : ℤ ↦ n)
        (fun n ↦ 2 * n + 1) (fun _ ↦ by omega) :=
  sublevelShiftNatTrans_ne_of_exists (1 : ℤ) 0 (fun n : ℤ ↦ 2 * n) (fun n : ℤ ↦ 2 * n + 1)
    _ _ (x := 0) le_rfl (by decide)

/-- Under the universal shift adjunction `shiftDiagramAdjunction (Type u) δ`, the transpose
`(sublevelSetFunctor τ)[-δ] ⟶ sublevelSetFunctor σ` of `sublevelShiftNatTrans δ h hle` acts on
underlying ambient elements by `x ↦ h x.1`. -/
@[grind =]
theorem shiftDiagramAdjunction_homEquiv_symm_sublevelShiftNatTrans_app_apply_coe
    {G : Type*} [AddCommGroup G] [Preorder G] [IsOrderedAddMonoid G] {S T : Type u}
    (δ r : G) {τ : S → G} {σ : T → G} (h : S → T) (hle : ∀ x : S, σ (h x) ≤ τ x + δ)
    (x : ((shiftDiagramFunctor (-δ)).obj (sublevelSetFunctor τ)).obj r) :
    ((((shiftDiagramAdjunction (Type u) δ).homEquiv
        (sublevelSetFunctor τ) (sublevelSetFunctor σ)).symm
        (sublevelShiftNatTrans δ h hle)).app r x : {y : T // σ y ≤ r}).1 = h x.1 := by
  rw [Adjunction.homEquiv_counit]
  rfl

/-- Faithfulness of the adjunction transpose of `sublevelShiftNatTrans` on active sublevels: if
`τ x ≤ r` and `h₁ x ≠ h₂ x`, then `h₁` and `h₂` induce distinct transposed natural transformations
`(shiftDiagramFunctor (-δ)).obj (sublevelSetFunctor τ) ⟶ sublevelSetFunctor σ`. -/
theorem shiftDiagramAdjunction_homEquiv_symm_sublevelShiftNatTrans_ne_of_exists
    {G : Type*} [AddCommGroup G] [Preorder G] [IsOrderedAddMonoid G] {S T : Type u}
    (δ r : G) {τ : S → G} {σ : T → G} (h₁ h₂ : S → T)
    (hle₁ : ∀ x : S, σ (h₁ x) ≤ τ x + δ) (hle₂ : ∀ x : S, σ (h₂ x) ≤ τ x + δ)
    {x : S} (hx : τ x ≤ r) (hne : h₁ x ≠ h₂ x) :
    ((shiftDiagramAdjunction (Type u) δ).homEquiv
        (sublevelSetFunctor τ) (sublevelSetFunctor σ)).symm (sublevelShiftNatTrans δ h₁ hle₁) ≠
      ((shiftDiagramAdjunction (Type u) δ).homEquiv
        (sublevelSetFunctor τ) (sublevelSetFunctor σ)).symm (sublevelShiftNatTrans δ h₂ hle₂) :=
  fun heq ↦ sublevelShiftNatTrans_ne_of_exists δ r h₁ h₂ hle₁ hle₂ hx hne
    (((shiftDiagramAdjunction (Type u) δ).homEquiv
      (sublevelSetFunctor τ) (sublevelSetFunctor σ)).symm.injective heq)

end ClampedRampAndSublevel

end Preorder

section AsymmetricInterleaving

variable {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]
variable {C : Type*} [Category* C]

/-- An asymmetric `(u, v)`-interleaving (`0 ≤ u`, `0 ≤ v`) between persistence diagrams
`F G : Preorder.Diagram P C`, consisting of natural shift families `φ_p : F(p) ⟶ G(p + u)` and
`ψ_p : G(p) ⟶ F(p + v)` whose two-step composites equal the internal persistence transitions of
shifts `u + v` and `v + u`. -/
@[ext]
structure AsymmetricInterleaving (F G : Preorder.Diagram P C) {u v : P} (hu : 0 ≤ u) (hv : 0 ≤ v)
    where
  /-- Forward family of shift morphisms `F(p) ⟶ G(p + u)`. -/
  φ : ∀ p : P, F.obj p ⟶ G.obj (p + u)
  /-- Backward family of shift morphisms `G(p) ⟶ F(p + v)`. -/
  ψ : ∀ p : P, G.obj p ⟶ F.obj (p + v)
  /-- Naturality of `φ` with respect to order transitions `p ≤ q`. -/
  naturality_φ : ∀ {p q : P} (h : p ≤ q),
    F.map (homOfLE h) ≫ φ q = φ p ≫ G.map (homOfLE (add_le_add_left h u))
  /-- Naturality of `ψ` with respect to order transitions `p ≤ q`. -/
  naturality_ψ : ∀ {p q : P} (h : p ≤ q),
    G.map (homOfLE h) ≫ ψ q = ψ p ≫ F.map (homOfLE (add_le_add_left h v))
  /-- Left interleaving triangle identity at `p : P`. -/
  φ_ψ : ∀ p : P,
    φ p ≫ ψ (p + u) =
      F.map (homOfLE ((le_add_of_nonneg_right hu).trans (le_add_of_nonneg_right hv)))
  /-- Right interleaving triangle identity at `p : P`. -/
  ψ_φ : ∀ p : P,
    ψ p ≫ φ (p + v) =
      G.map (homOfLE ((le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hu)))

attribute [reassoc] AsymmetricInterleaving.naturality_φ AsymmetricInterleaving.naturality_ψ
attribute [reassoc (attr := simp)] AsymmetricInterleaving.φ_ψ AsymmetricInterleaving.ψ_φ

/-- Bundled forward shift natural transformation `F ⟶ (Preorder.shiftDiagramFunctor u).obj G` of an
asymmetric `(u, v)`-interleaving. -/
def AsymmetricInterleaving.φNatTrans {F G : Preorder.Diagram P C} {u v : P} {hu : 0 ≤ u}
    {hv : 0 ≤ v} (I : AsymmetricInterleaving F G hu hv) :
    F ⟶ (Preorder.shiftDiagramFunctor u).obj G where
  app p := I.φ p
  naturality {_ _} f := I.naturality_φ f.le

/-- Definitional unfolding of `AsymmetricInterleaving.φNatTrans`. -/
lemma AsymmetricInterleaving.φNatTrans_def {F G : Preorder.Diagram P C} {u v : P} {hu : 0 ≤ u}
    {hv : 0 ≤ v} (I : AsymmetricInterleaving F G hu hv) :
    I.φNatTrans = { app := fun p ↦ I.φ p, naturality := fun {_ _} f ↦ I.naturality_φ f.le } := rfl

/-- Component formula for `AsymmetricInterleaving.φNatTrans` at `p`. -/
@[simp, grind =]
lemma AsymmetricInterleaving.φNatTrans_app {F G : Preorder.Diagram P C} {u v : P} {hu : 0 ≤ u}
    {hv : 0 ≤ v} (I : AsymmetricInterleaving F G hu hv) (p : P) :
    I.φNatTrans.app p = I.φ p := rfl

/-- Bundled backward shift natural transformation `G ⟶ (Preorder.shiftDiagramFunctor v).obj F` of
an asymmetric `(u, v)`-interleaving. -/
def AsymmetricInterleaving.ψNatTrans {F G : Preorder.Diagram P C} {u v : P} {hu : 0 ≤ u}
    {hv : 0 ≤ v} (I : AsymmetricInterleaving F G hu hv) :
    G ⟶ (Preorder.shiftDiagramFunctor v).obj F where
  app p := I.ψ p
  naturality {_ _} f := I.naturality_ψ f.le

/-- Definitional unfolding of `AsymmetricInterleaving.ψNatTrans`. -/
lemma AsymmetricInterleaving.ψNatTrans_def {F G : Preorder.Diagram P C} {u v : P} {hu : 0 ≤ u}
    {hv : 0 ≤ v} (I : AsymmetricInterleaving F G hu hv) :
    I.ψNatTrans = { app := fun p ↦ I.ψ p, naturality := fun {_ _} f ↦ I.naturality_ψ f.le } := rfl

/-- Component formula for `AsymmetricInterleaving.ψNatTrans` at `p`. -/
@[simp, grind =]
lemma AsymmetricInterleaving.ψNatTrans_app {F G : Preorder.Diagram P C} {u v : P} {hu : 0 ≤ u}
    {hv : 0 ≤ v} (I : AsymmetricInterleaving F G hu hv) (p : P) :
    I.ψNatTrans.app p = I.ψ p := rfl

/-- Canonical equivalence `AsymmetricInterleaving F G hv hv ≃ Interleaving F G hv`. -/
def AsymmetricInterleaving.symmShiftEquiv (F G : Preorder.Diagram P C) {v : P} (hv : 0 ≤ v) :
    AsymmetricInterleaving F G hv hv ≃ Interleaving F G hv where
  toFun I := ⟨I.φ, I.ψ, I.naturality_φ, I.naturality_ψ, I.φ_ψ, I.ψ_φ⟩
  invFun I := ⟨I.φ, I.ψ, I.naturality_φ, I.naturality_ψ, I.φ_ψ, I.ψ_φ⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `AsymmetricInterleaving.symmShiftEquiv`. -/
lemma AsymmetricInterleaving.symmShiftEquiv_def (F G : Preorder.Diagram P C) {v : P} (hv : 0 ≤ v) :
    AsymmetricInterleaving.symmShiftEquiv F G hv =
      { toFun := fun I ↦ ⟨I.φ, I.ψ, I.naturality_φ, I.naturality_ψ, I.φ_ψ, I.ψ_φ⟩
        invFun := fun I ↦ ⟨I.φ, I.ψ, I.naturality_φ, I.naturality_ψ, I.φ_ψ, I.ψ_φ⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl } := rfl

/-- Forward component identity for `AsymmetricInterleaving.symmShiftEquiv`. -/
@[simp, grind =]
lemma AsymmetricInterleaving.symmShiftEquiv_apply_φ {F G : Preorder.Diagram P C} {v : P}
    (hv : 0 ≤ v) (I : AsymmetricInterleaving F G hv hv) (p : P) :
    (AsymmetricInterleaving.symmShiftEquiv F G hv I).φ p = I.φ p := rfl

/-- Backward component identity for `AsymmetricInterleaving.symmShiftEquiv`. -/
@[simp, grind =]
lemma AsymmetricInterleaving.symmShiftEquiv_apply_ψ {F G : Preorder.Diagram P C} {v : P}
    (hv : 0 ≤ v) (I : AsymmetricInterleaving F G hv hv) (p : P) :
    (AsymmetricInterleaving.symmShiftEquiv F G hv I).ψ p = I.ψ p := rfl

/-- Forward component identity for `(AsymmetricInterleaving.symmShiftEquiv F G hv).symm`. -/
@[simp, grind =]
lemma AsymmetricInterleaving.symmShiftEquiv_symm_apply_φ {F G : Preorder.Diagram P C} {v : P}
    (hv : 0 ≤ v) (I : Interleaving F G hv) (p : P) :
    ((AsymmetricInterleaving.symmShiftEquiv F G hv).symm I).φ p = I.φ p := rfl

/-- Backward component identity for `(AsymmetricInterleaving.symmShiftEquiv F G hv).symm`. -/
@[simp, grind =]
lemma AsymmetricInterleaving.symmShiftEquiv_symm_apply_ψ {F G : Preorder.Diagram P C} {v : P}
    (hv : 0 ≤ v) (I : Interleaving F G hv) (p : P) :
    ((AsymmetricInterleaving.symmShiftEquiv F G hv).symm I).ψ p = I.ψ p := rfl

/-- Canonical `(0, v + v)`-asymmetric interleaving between `F` and
`(Preorder.shiftDiagramFunctor v).obj G` induced by `I : Interleaving F G hv`. -/
def Interleaving.toAsymmetricZeroTwo {F G : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v}
    (I : Interleaving F G hv) :
    AsymmetricInterleaving F ((Preorder.shiftDiagramFunctor v).obj G)
      (le_refl (0 : P)) (add_nonneg hv hv) where
  φ p := I.φ p ≫ G.map (homOfLE (congrArg (· + v) (add_zero p).symm).le)
  ψ p := I.ψ (p + v) ≫ F.map (homOfLE (add_assoc p v v).le)
  naturality_φ h := by
    dsimp only [Preorder.shiftDiagramFunctor_obj_obj, Preorder.shiftDiagramFunctor_obj_map]
    rw [I.naturality_φ_assoc h, Category.assoc, ← G.map_comp, ← G.map_comp]
    exact congrArg (I.φ _ ≫ ·) (congrArg G.map (Subsingleton.elim _ _))
  naturality_ψ h := by
    dsimp only [Preorder.shiftDiagramFunctor_obj_obj, Preorder.shiftDiagramFunctor_obj_map]
    rw [I.naturality_ψ_assoc (add_le_add_left h v), Category.assoc, ← F.map_comp, ← F.map_comp]
    exact congrArg (I.ψ _ ≫ ·) (congrArg F.map (Subsingleton.elim _ _))
  φ_ψ p := by
    dsimp only [Preorder.shiftDiagramFunctor_obj_obj]
    simp_rw [Category.assoc]
    rw [I.naturality_ψ_assoc (congrArg (· + v) (add_zero p).symm).le, I.φ_ψ_assoc,
      ← F.map_comp, ← F.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _)
  ψ_φ p := by
    dsimp only [Preorder.shiftDiagramFunctor_obj_obj, Preorder.shiftDiagramFunctor_obj_map]
    simp_rw [Category.assoc]
    rw [I.naturality_φ_assoc (add_assoc p v v).le, I.ψ_φ_assoc, ← G.map_comp, ← G.map_comp]
    exact congrArg G.map (Subsingleton.elim _ _)

/-- Forward component formula for `Interleaving.toAsymmetricZeroTwo`. -/
@[simp, grind =]
lemma Interleaving.toAsymmetricZeroTwo_φ {F G : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v}
    (I : Interleaving F G hv) (p : P) :
    (Interleaving.toAsymmetricZeroTwo I).φ p =
      I.φ p ≫ G.map (homOfLE ((congrArg (· + v) (add_zero p).symm).le)) := rfl

/-- Backward component formula for `Interleaving.toAsymmetricZeroTwo`. -/
@[simp, grind =]
lemma Interleaving.toAsymmetricZeroTwo_ψ {F G : Preorder.Diagram P C} {v : P} {hv : 0 ≤ v}
    (I : Interleaving F G hv) (p : P) :
    (Interleaving.toAsymmetricZeroTwo I).ψ p =
      I.ψ (p + v) ≫ F.map (homOfLE (add_assoc p v v).le) := rfl

/-- Monotonicity of asymmetric interleavings along `u ≤ u'` and `v ≤ v'`. -/
def AsymmetricInterleaving.mono {F G : Preorder.Diagram P C} {u v u' v' : P}
    {hu : 0 ≤ u} {hv : 0 ≤ v} (I : AsymmetricInterleaving F G hu hv)
    (hu' : u ≤ u') (hv' : v ≤ v') :
    AsymmetricInterleaving F G (hu.trans hu') (hv.trans hv') where
  φ p := I.φ p ≫ G.map (homOfLE (add_le_add_right hu' p))
  ψ p := I.ψ p ≫ F.map (homOfLE (add_le_add_right hv' p))
  naturality_φ h := by
    rw [I.naturality_φ_assoc h, Category.assoc, ← G.map_comp, ← G.map_comp]
    exact congrArg (I.φ _ ≫ ·) (congrArg G.map (Subsingleton.elim _ _))
  naturality_ψ h := by
    rw [I.naturality_ψ_assoc h, Category.assoc, ← F.map_comp, ← F.map_comp]
    exact congrArg (I.ψ _ ≫ ·) (congrArg F.map (Subsingleton.elim _ _))
  φ_ψ p := by
    simp_rw [Category.assoc]
    rw [I.naturality_ψ_assoc (add_le_add_right hu' p), I.φ_ψ_assoc, ← F.map_comp, ← F.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _)
  ψ_φ p := by
    simp_rw [Category.assoc]
    rw [I.naturality_φ_assoc (add_le_add_right hv' p), I.ψ_φ_assoc, ← G.map_comp, ← G.map_comp]
    exact congrArg G.map (Subsingleton.elim _ _)

/-- Forward component formula for `AsymmetricInterleaving.mono`. -/
@[simp, grind =]
lemma AsymmetricInterleaving.mono_φ {F G : Preorder.Diagram P C} {u v u' v' : P}
    {hu : 0 ≤ u} {hv : 0 ≤ v} (I : AsymmetricInterleaving F G hu hv)
    (hu' : u ≤ u') (hv' : v ≤ v') (p : P) :
    (I.mono hu' hv').φ p = I.φ p ≫ G.map (homOfLE (add_le_add_right hu' p)) := rfl

/-- Backward component formula for `AsymmetricInterleaving.mono`. -/
@[simp, grind =]
lemma AsymmetricInterleaving.mono_ψ {F G : Preorder.Diagram P C} {u v u' v' : P}
    {hu : 0 ≤ u} {hv : 0 ≤ v} (I : AsymmetricInterleaving F G hu hv)
    (hu' : u ≤ u') (hv' : v ≤ v') (p : P) :
    (I.mono hu' hv').ψ p = I.ψ p ≫ F.map (homOfLE (add_le_add_right hv' p)) := rfl

/-- Symmetry of asymmetric interleavings, swapping `(u, v)` on `(F, G)` to `(v, u)` on `(G, F)`. -/
def AsymmetricInterleaving.symm {F G : Preorder.Diagram P C} {u v : P}
    {hu : 0 ≤ u} {hv : 0 ≤ v} (I : AsymmetricInterleaving F G hu hv) :
    AsymmetricInterleaving G F hv hu where
  φ := I.ψ
  ψ := I.φ
  naturality_φ := I.naturality_ψ
  naturality_ψ := I.naturality_φ
  φ_ψ := I.ψ_φ
  ψ_φ := I.φ_ψ

/-- Forward component formula for `AsymmetricInterleaving.symm`. -/
@[simp, grind =]
lemma AsymmetricInterleaving.symm_φ {F G : Preorder.Diagram P C} {u v : P}
    {hu : 0 ≤ u} {hv : 0 ≤ v} (I : AsymmetricInterleaving F G hu hv) (p : P) :
    I.symm.φ p = I.ψ p := rfl

/-- Backward component formula for `AsymmetricInterleaving.symm`. -/
@[simp, grind =]
lemma AsymmetricInterleaving.symm_ψ {F G : Preorder.Diagram P C} {u v : P}
    {hu : 0 ≤ u} {hv : 0 ≤ v} (I : AsymmetricInterleaving F G hu hv) (p : P) :
    I.symm.ψ p = I.φ p := rfl

/-- Symmetry on asymmetric interleavings is involutive. -/
@[simp]
lemma AsymmetricInterleaving.symm_symm {F G : Preorder.Diagram P C} {u v : P}
    {hu : 0 ≤ u} {hv : 0 ≤ v} (I : AsymmetricInterleaving F G hu hv) :
    I.symm.symm = I := rfl

/-- Involutive equivalence `AsymmetricInterleaving F G hu hv ≃ AsymmetricInterleaving G F hv hu`. -/
def AsymmetricInterleaving.symmEquiv (F G : Preorder.Diagram P C) {u v : P}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    AsymmetricInterleaving F G hu hv ≃ AsymmetricInterleaving G F hv hu where
  toFun := AsymmetricInterleaving.symm
  invFun := AsymmetricInterleaving.symm
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward application of `AsymmetricInterleaving.symmEquiv`. -/
@[simp, grind =]
lemma AsymmetricInterleaving.symmEquiv_apply {F G : Preorder.Diagram P C} {u v : P}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (I : AsymmetricInterleaving F G hu hv) :
    AsymmetricInterleaving.symmEquiv F G hu hv I = I.symm := rfl

/-- Inverse application of `AsymmetricInterleaving.symmEquiv`. -/
@[simp, grind =]
lemma AsymmetricInterleaving.symmEquiv_symm_apply {F G : Preorder.Diagram P C} {u v : P}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (I : AsymmetricInterleaving G F hv hu) :
    (AsymmetricInterleaving.symmEquiv F G hu hv).symm I = I.symm := rfl

/-- Horizontal composition of a `(u₁, v₁)`-interleaving between `F` and `G` with a
`(u₂, v₂)`-interleaving between `G` and `H`. -/
def AsymmetricInterleaving.trans {F G H : Preorder.Diagram P C} {u₁ v₁ u₂ v₂ : P}
    {hu₁ : 0 ≤ u₁} {hv₁ : 0 ≤ v₁} {hu₂ : 0 ≤ u₂} {hv₂ : 0 ≤ v₂}
    (I₁ : AsymmetricInterleaving F G hu₁ hv₁) (I₂ : AsymmetricInterleaving G H hu₂ hv₂) :
    AsymmetricInterleaving F H (add_nonneg hu₁ hu₂) (add_nonneg hv₁ hv₂) where
  φ p := I₁.φ p ≫ I₂.φ (p + u₁) ≫ H.map (homOfLE (add_assoc p u₁ u₂).le)
  ψ p := I₂.ψ p ≫ I₁.ψ (p + v₂) ≫
    F.map (homOfLE ((add_right_comm p v₂ v₁).trans (add_assoc p v₁ v₂)).le)
  naturality_φ h := by
    simp_rw [Category.assoc]
    rw [I₁.naturality_φ_assoc h, I₂.naturality_φ_assoc (add_le_add_left h u₁),
      ← H.map_comp, ← H.map_comp, homOfLE_comp, homOfLE_comp]
  naturality_ψ h := by
    simp_rw [Category.assoc]
    rw [I₂.naturality_ψ_assoc h, I₁.naturality_ψ_assoc (add_le_add_left h v₂),
      ← F.map_comp, ← F.map_comp, homOfLE_comp, homOfLE_comp]
  φ_ψ p := by
    simp_rw [Category.assoc]
    rw [I₂.naturality_ψ_assoc (add_assoc p u₁ u₂).le, I₂.φ_ψ_assoc,
      I₁.naturality_ψ_assoc (add_le_add_left (add_assoc p u₁ u₂).le v₂),
      I₁.naturality_ψ_assoc ((le_add_of_nonneg_right hu₂).trans (le_add_of_nonneg_right hv₂)),
      I₁.φ_ψ_assoc]
    simp only [← F.map_comp, homOfLE_comp]
  ψ_φ p := by
    have hv : p + v₂ + v₁ ≤ p + (v₁ + v₂) :=
      ((add_right_comm p v₂ v₁).trans (add_assoc p v₁ v₂)).le
    simp_rw [Category.assoc]
    rw [I₁.naturality_φ_assoc hv, I₁.ψ_φ_assoc, I₂.naturality_φ_assoc (add_le_add_left hv u₁),
      I₂.naturality_φ_assoc ((le_add_of_nonneg_right hv₁).trans (le_add_of_nonneg_right hu₁)),
      I₂.ψ_φ_assoc]
    simp only [← H.map_comp, homOfLE_comp]

/-- Forward component formula for `AsymmetricInterleaving.trans`. -/
@[simp, grind =]
lemma AsymmetricInterleaving.trans_φ {F G H : Preorder.Diagram P C} {u₁ v₁ u₂ v₂ : P}
    {hu₁ : 0 ≤ u₁} {hv₁ : 0 ≤ v₁} {hu₂ : 0 ≤ u₂} {hv₂ : 0 ≤ v₂}
    (I₁ : AsymmetricInterleaving F G hu₁ hv₁) (I₂ : AsymmetricInterleaving G H hu₂ hv₂) (p : P) :
    (I₁.trans I₂).φ p = I₁.φ p ≫ I₂.φ (p + u₁) ≫ H.map (homOfLE (add_assoc p u₁ u₂).le) := rfl

/-- Backward component formula for `AsymmetricInterleaving.trans`. -/
@[simp, grind =]
lemma AsymmetricInterleaving.trans_ψ {F G H : Preorder.Diagram P C} {u₁ v₁ u₂ v₂ : P}
    {hu₁ : 0 ≤ u₁} {hv₁ : 0 ≤ v₁} {hu₂ : 0 ≤ u₂} {hv₂ : 0 ≤ v₂}
    (I₁ : AsymmetricInterleaving F G hu₁ hv₁) (I₂ : AsymmetricInterleaving G H hu₂ hv₂) (p : P) :
    (I₁.trans I₂).ψ p =
      I₂.ψ p ≫ I₁.ψ (p + v₂) ≫
        F.map (homOfLE ((add_right_comm p v₂ v₁).trans (add_assoc p v₁ v₂)).le) := rfl

end AsymmetricInterleaving

section AsymmetricWhiskerRight

variable {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]
variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- Right whiskering of an asymmetric `(u, v)`-interleaving along any functor `L : C ⥤ D`. -/
def AsymmetricInterleaving.whiskerRight {F G : Preorder.Diagram P C} {u v : P}
    {hu : 0 ≤ u} {hv : 0 ≤ v} (I : AsymmetricInterleaving F G hu hv) (L : C ⥤ D) :
    AsymmetricInterleaving (F ⋙ L) (G ⋙ L) hu hv where
  φ p := L.map (I.φ p)
  ψ p := L.map (I.ψ p)
  naturality_φ h := by simp only [Functor.comp_map, ← L.map_comp, I.naturality_φ h]
  naturality_ψ h := by simp only [Functor.comp_map, ← L.map_comp, I.naturality_ψ h]
  φ_ψ p := by simp only [Functor.comp_map, ← L.map_comp, I.φ_ψ p]
  ψ_φ p := by simp only [Functor.comp_map, ← L.map_comp, I.ψ_φ p]

/-- Forward component formula for `AsymmetricInterleaving.whiskerRight`. -/
@[simp, grind =]
lemma AsymmetricInterleaving.whiskerRight_φ {F G : Preorder.Diagram P C} {u v : P}
    {hu : 0 ≤ u} {hv : 0 ≤ v} (I : AsymmetricInterleaving F G hu hv) (L : C ⥤ D) (p : P) :
    (I.whiskerRight L).φ p = L.map (I.φ p) := rfl

/-- Backward component formula for `AsymmetricInterleaving.whiskerRight`. -/
@[simp, grind =]
lemma AsymmetricInterleaving.whiskerRight_ψ {F G : Preorder.Diagram P C} {u v : P}
    {hu : 0 ≤ u} {hv : 0 ≤ v} (I : AsymmetricInterleaving F G hu hv) (L : C ⥤ D) (p : P) :
    (I.whiskerRight L).ψ p = L.map (I.ψ p) := rfl

end AsymmetricWhiskerRight

end CategoryTheory
