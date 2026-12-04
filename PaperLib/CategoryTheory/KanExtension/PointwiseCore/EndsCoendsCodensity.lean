module

public import PaperLib.CategoryTheory.Limits.RelTwistedArrow.Basic
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Functor.Hom
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Functor.KanExtension.AdjunctionPreserves
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Limits.ConeCategory
public import Mathlib.CategoryTheory.Limits.Shapes.End
public import Mathlib.CategoryTheory.Limits.Types.End
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.PUnit

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Unit

/-!
# Pointwise Kan Extensions, Ends, Coends, and Codensity Monads

Core theory of ends, coends, pointwise Kan extensions, and codensity monads under standard Lean
axioms: wedges/cowedges, twisted-arrow limits/colimits, natural transformations as ends, Fubini
theorems, ninja Yoneda reductions, pointwise coend/end formulas, preservation by adjoints, Mac
Lane's fully faithful theorem, codensity monads, and realization of limits, colimits, and
adjunctions as Kan extensions.
-/

public section

namespace CategoryTheory.PointwiseKan

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite

/-! ## Wedges and Cowedges -/

section Wedges

universe v u v' u'
variable {J : Type u} [Category.{v} J] {C : Type u'} [Category.{v'} C]

/-- A wedge over `S : Jᵒᵖ ⥤ J ⥤ C`, extending `CategoryTheory.Limits.Wedge`. -/
abbrev Wedge (S : Jᵒᵖ ⥤ J ⥤ C) := Limits.Wedge S

/-- A cowedge over `S : Jᵒᵖ ⥤ J ⥤ C`, extending `CategoryTheory.Limits.Cowedge`. -/
abbrev Cowedge (S : Jᵒᵖ ⥤ J ⥤ C) := Limits.Cowedge S

namespace Wedge
variable {S : Jᵒᵖ ⥤ J ⥤ C}

/-- Construct a wedge from a vertex `pt`, projections `π`, and dinaturality. -/
abbrev mk (pt : C) (π : ∀ j : J, pt ⟶ (S.obj (op j)).obj j)
    (hπ : ∀ ⦃i j : J⦄ (f : i ⟶ j), π i ≫ (S.obj (op i)).map f = π j ≫ (S.map f.op).app j) :
    Wedge S := Limits.Wedge.mk pt π hπ

@[simp] theorem mk_ι (pt : C) (π : ∀ j : J, pt ⟶ (S.obj (op j)).obj j) (hπ) (j : J) :
    (mk pt π hπ).ι j = π j := rfl

@[reassoc] theorem condition (w : Wedge S) {i j : J} (f : i ⟶ j) :
    w.ι i ≫ (S.obj (op i)).map f = w.ι j ≫ (S.map f.op).app j := Limits.Wedge.condition w f

theorem hom_ext {w : Wedge S} (hw : IsLimit w) {X : C} {f g : X ⟶ w.pt}
    (h : ∀ j, f ≫ w.ι j = g ≫ w.ι j) : f = g := Limits.Wedge.IsLimit.hom_ext hw h

/-- Universal factorization through a limiting wedge. -/
@[expose] def lift {w : Wedge S} (hw : IsLimit w) {X : C} (f : ∀ j, X ⟶ (S.obj (op j)).obj j)
    (hf : ∀ ⦃i j : J⦄ (g : i ⟶ j), f i ≫ (S.obj (op i)).map g = f j ≫ (S.map g.op).app j) :
    X ⟶ w.pt := Limits.Wedge.IsLimit.lift hw f hf

theorem lift_def {w : Wedge S} (hw : IsLimit w) {X : C} (f : ∀ j, X ⟶ (S.obj (op j)).obj j)
    (hf) : lift hw f hf = Limits.Wedge.IsLimit.lift hw f hf := rfl

@[reassoc (attr := simp)] theorem lift_ι {w : Wedge S} (hw : IsLimit w) {X : C}
    (f : ∀ j, X ⟶ (S.obj (op j)).obj j) (hf) (j : J) :
    lift hw f hf ≫ w.ι j = f j := Limits.Wedge.IsLimit.lift_ι hw f hf j

end Wedge

namespace Cowedge
variable {S : Jᵒᵖ ⥤ J ⥤ C}

/-- Construct a cowedge from a vertex `pt`, inclusions `ι`, and dinaturality. -/
abbrev mk (pt : C) (ι : ∀ j : J, (S.obj (op j)).obj j ⟶ pt)
    (hι : ∀ ⦃i j : J⦄ (f : i ⟶ j), (S.map f.op).app i ≫ ι i = (S.obj (op j)).map f ≫ ι j) :
    Cowedge S := Limits.Cowedge.mk pt ι hι

@[simp] theorem mk_π (pt : C) (ι : ∀ j : J, (S.obj (op j)).obj j ⟶ pt) (hι) (j : J) :
    (mk pt ι hι).π j = ι j := rfl

@[reassoc] theorem condition (w : Cowedge S) {i j : J} (f : i ⟶ j) :
    (S.map f.op).app i ≫ w.π i = (S.obj (op j)).map f ≫ w.π j := Limits.Cowedge.condition w f

theorem hom_ext {w : Cowedge S} (hw : IsColimit w) {X : C} {f g : w.pt ⟶ X}
    (h : ∀ j, w.π j ≫ f = w.π j ≫ g) : f = g := Limits.Cowedge.IsColimit.hom_ext hw h

/-- Universal factorization out of a colimiting cowedge. -/
@[expose] def desc {w : Cowedge S} (hw : IsColimit w) {X : C} (f : ∀ j, (S.obj (op j)).obj j ⟶ X)
    (hf : ∀ ⦃i j : J⦄ (g : i ⟶ j), (S.map g.op).app i ≫ f i = (S.obj (op j)).map g ≫ f j) :
    w.pt ⟶ X := Limits.Cowedge.IsColimit.desc hw f hf

theorem desc_def {w : Cowedge S} (hw : IsColimit w) {X : C} (f : ∀ j, (S.obj (op j)).obj j ⟶ X)
    (hf) : desc hw f hf = Limits.Cowedge.IsColimit.desc hw f hf := rfl

@[reassoc (attr := simp)] theorem π_desc {w : Cowedge S} (hw : IsColimit w) {X : C}
    (f : ∀ j, (S.obj (op j)).obj j ⟶ X) (hf) (j : J) :
    w.π j ≫ desc hw f hf = f j := Limits.Cowedge.IsColimit.π_desc hw f hf j

end Cowedge
end Wedges

/-! ## Explicit Ends and Coends in `Type` -/

section TypeEndCoend

universe w v u
variable {J : Type u} [Category.{v} J]

/-- Any bifunctor `Jᵒᵖ ⥤ J ⥤ Type (max w u)` has an end. -/
theorem hasEnd_types (S : Jᵒᵖ ⥤ J ⥤ Type (max w u)) : HasEnd S :=
  HasLimit.mk ⟨Types.wedge S, Types.wedgeIsLimit S⟩

/-- Any bifunctor `Jᵒᵖ ⥤ J ⥤ Type (max w u)` has a coend. -/
theorem hasCoend_types (S : Jᵒᵖ ⥤ J ⥤ Type (max w u)) : HasCoend S :=
  HasColimit.mk ⟨Types.cowedge S, Types.cowedgeIsColimit S⟩

/-- Canonical isomorphism `Limits.end_ S ≅ Limits.Types.end_ S` in `Type (max w u)`. -/
noncomputable def endIsoTypesEnd (S : Jᵒᵖ ⥤ J ⥤ Type (max w u)) [HasEnd S] :
    Limits.end_ S ≅ Limits.Types.end_ S :=
  IsLimit.conePointUniqueUpToIso (limit.isLimit _) (Limits.Types.wedgeIsLimit S)

@[simp] theorem endIsoTypesEnd_hom_apply (S : Jᵒᵖ ⥤ J ⥤ Type (max w u)) [HasEnd S]
    (x : Limits.end_ S) (j : J) : ((endIsoTypesEnd S).hom x).1 j = Limits.end_.π S j x :=
  ConcreteCategory.congr_hom (IsLimit.conePointUniqueUpToIso_hom_comp
    (limit.isLimit (multicospanIndexEnd S).multicospan) (Limits.Types.wedgeIsLimit S) (.left j)) x

@[simp] theorem endIsoTypesEnd_inv_π_apply (S : Jᵒᵖ ⥤ J ⥤ Type (max w u)) [HasEnd S]
    (x : Limits.Types.end_ S) (j : J) : Limits.end_.π S j ((endIsoTypesEnd S).inv x) = x.1 j :=
  ConcreteCategory.congr_hom (IsLimit.conePointUniqueUpToIso_inv_comp
    (limit.isLimit (multicospanIndexEnd S).multicospan) (Limits.Types.wedgeIsLimit S) (.left j)) x

/-- Canonical isomorphism `Limits.coend S ≅ Limits.Types.coend S` in `Type (max w u)`. -/
noncomputable def coendIsoTypesCoend (S : Jᵒᵖ ⥤ J ⥤ Type (max w u)) [HasCoend S] :
    Limits.coend S ≅ Limits.Types.coend S :=
  IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) (Limits.Types.cowedgeIsColimit S)

@[simp] theorem coendIsoTypesCoend_hom_ι_apply (S : Jᵒᵖ ⥤ J ⥤ Type (max w u)) [HasCoend S]
    (j : J) (x : (S.obj (op j)).obj j) :
    (coendIsoTypesCoend S).hom (Limits.coend.ι S j x) = Quot.mk _ ⟨j, x⟩ :=
  ConcreteCategory.congr_hom (IsColimit.comp_coconePointUniqueUpToIso_hom
    (colimit.isColimit (multispanIndexCoend S).multispan) (Limits.Types.cowedgeIsColimit S)
    (.right j)) x

@[simp] theorem coendIsoTypesCoend_inv_quot (S : Jᵒᵖ ⥤ J ⥤ Type (max w u)) [HasCoend S]
    (j : J) (x : (S.obj (op j)).obj j) :
    (coendIsoTypesCoend S).inv (Quot.mk _ ⟨j, x⟩) = Limits.coend.ι S j x :=
  ConcreteCategory.congr_hom (IsColimit.comp_coconePointUniqueUpToIso_inv
    (colimit.isColimit (multispanIndexCoend S).multispan) (Limits.Types.cowedgeIsColimit S)
    (.right j)) x

end TypeEndCoend

/-! ## Twisted Arrow Equivalence for Ends and Coends -/

section TwistedArrow

universe v u v' u'
variable {J : Type u} [Category.{v} J] {C : Type u'} [Category.{v'} C]

/-- Twisted-arrow diagram `TwistedArrow J ⥤ C` whose limit computes `Limits.end_ S`. -/
@[expose] def twistedArrowEndDiagram (S : Jᵒᵖ ⥤ J ⥤ C) : TwistedArrow J ⥤ C where
  obj a := (S.obj (op a.left)).obj a.right
  map {g f} φ := (S.map φ.left.op).app g.right ≫ (S.obj (op f.left)).map φ.right
  map_id a := by simp
  map_comp {h g f} φ ψ := by
    simp only [TwistedArrow.comp_left, op_comp, Functor.map_comp, NatTrans.comp_app,
      TwistedArrow.comp_right, Category.assoc]
    congr 1; rw [← Category.assoc, ← (S.map ψ.left.op).naturality φ.right, Category.assoc]

@[simp] theorem twistedArrowEndDiagram_obj (S : Jᵒᵖ ⥤ J ⥤ C) (a : TwistedArrow J) :
    (twistedArrowEndDiagram S).obj a = (S.obj (op a.left)).obj a.right := rfl

@[simp] theorem twistedArrowEndDiagram_map (S : Jᵒᵖ ⥤ J ⥤ C) {g f : TwistedArrow J} (φ : g ⟶ f) :
    (twistedArrowEndDiagram S).map φ =
      (S.map φ.left.op).app g.right ≫ (S.obj (op f.left)).map φ.right := rfl

private theorem cone_pi_diag_factor {S : Jᵒᵖ ⥤ J ⥤ C} (c : Cone (twistedArrowEndDiagram S))
    (a : TwistedArrow J) :
    (c.π.app ⟨a.left, a.left, 𝟙 a.left⟩ : c.pt ⟶ (S.obj (op a.left)).obj a.left) ≫
        (S.obj (op a.left)).map a.hom = c.π.app a := by
  have h : (c.π.app ⟨a.left, a.left, 𝟙 a.left⟩ : c.pt ⟶ (S.obj (op a.left)).obj a.left) ≫
      ((S.map (𝟙 a.left).op).app a.left ≫ (S.obj (op a.left)).map a.hom) = c.π.app a :=
    c.w (TwistedArrow.homMk (𝟙 a.left) a.hom (by simp) :
      (⟨a.left, a.left, 𝟙 a.left⟩ : TwistedArrow J) ⟶ a)
  erw [op_id, Functor.map_id, NatTrans.id_app, Category.id_comp] at h; exact h

/-- Explicit bijection between wedges over `S` and cones over `twistedArrowEndDiagram S`. -/
@[expose] def wedgeEquivTwistedArrowCone (S : Jᵒᵖ ⥤ J ⥤ C) :
    Wedge S ≃ Cone (twistedArrowEndDiagram S) where
  toFun w :=
    { pt := w.pt
      π :=
        { app := fun a => w.ι a.left ≫ (S.obj (op a.left)).map a.hom
          naturality := fun {g f} φ => by
            dsimp only [const_obj_map, twistedArrowEndDiagram]; erw [Category.id_comp]
            erw [Category.assoc, ← Category.assoc ((S.obj (op g.left)).map g.hom),
              (S.map φ.left.op).naturality g.hom, Category.assoc, ← Category.assoc (w.ι g.left),
              ← Wedge.condition w φ.left, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
              φ.w] } }
  invFun c := Wedge.mk c.pt (fun j => c.π.app ⟨j, j, 𝟙 j⟩) fun {i j} f => by
    have h₁ := c.w (TwistedArrow.homMk (𝟙 i) f (by simp) :
      (⟨i, i, 𝟙 i⟩ : TwistedArrow J) ⟶ ⟨i, j, f⟩)
    have h₂ := c.w (TwistedArrow.homMk f (𝟙 j) (by simp) :
      (⟨j, j, 𝟙 j⟩ : TwistedArrow J) ⟶ ⟨i, j, f⟩)
    dsimp only [twistedArrowEndDiagram] at h₁ h₂
    simp only [TwistedArrow.homMk_left, TwistedArrow.homMk_right, op_id, Functor.map_id,
      NatTrans.id_app, Category.id_comp, Category.comp_id] at h₁ h₂
    exact h₁.trans h₂.symm
  left_inv w := by
    rcases w with ⟨pt, π⟩
    refine congrArg (Cone.mk pt) (NatTrans.ext (funext fun k => ?_))
    rcases k with (j | f)
    · let j₀ : J := j; dsimp only; erw [(S.obj (op j₀)).map_id, Category.comp_id]
      exact (Multifork.app_left_eq_ι ⟨pt, π⟩ j).symm
    · dsimp only; erw [(S.obj (op f.left)).map_id, Category.comp_id]
      exact (Multifork.app_right_eq_ι_comp_fst ⟨pt, π⟩ f).symm
  right_inv c := by
    rcases c with ⟨pt, π⟩; change Cone.mk pt _ = Cone.mk pt π; congr 1; ext a
    have h : (π.app ⟨a.left, a.left, 𝟙 a.left⟩ : pt ⟶ (S.obj (op a.left)).obj a.left) ≫
        ((S.map (𝟙 a.left).op).app a.left ≫ (S.obj (op a.left)).map a.hom) = π.app a :=
      (Cone.mk pt π).w (TwistedArrow.homMk (𝟙 a.left) a.hom (by simp) :
        (⟨a.left, a.left, 𝟙 a.left⟩ : TwistedArrow J) ⟶ a)
    erw [op_id, Functor.map_id, NatTrans.id_app, Category.id_comp] at h; exact h

@[simp] theorem wedgeEquivTwistedArrowCone_pt (S : Jᵒᵖ ⥤ J ⥤ C) (w : Wedge S) :
    (wedgeEquivTwistedArrowCone S w).pt = w.pt := rfl

@[simp] theorem wedgeEquivTwistedArrowCone_symm_pt (S : Jᵒᵖ ⥤ J ⥤ C)
    (c : Cone (twistedArrowEndDiagram S)) :
    ((wedgeEquivTwistedArrowCone S).symm c).pt = c.pt := rfl

@[simp] theorem wedgeEquivTwistedArrowCone_π_app (S : Jᵒᵖ ⥤ J ⥤ C) (w : Wedge S)
    (a : TwistedArrow J) :
    (wedgeEquivTwistedArrowCone S w).π.app a = w.ι a.left ≫ (S.obj (op a.left)).map a.hom := rfl

@[simp] theorem wedgeEquivTwistedArrowCone_symm_ι (S : Jᵒᵖ ⥤ J ⥤ C)
    (c : Cone (twistedArrowEndDiagram S)) (j : J) :
    ((wedgeEquivTwistedArrowCone S).symm c).ι j = c.π.app ⟨j, j, 𝟙 j⟩ := rfl

/-- A wedge `w` over `S` is a limit iff `(wedgeEquivTwistedArrowCone S) w` is a limit cone. -/
def wedgeIsLimitEquivTwistedArrowCone {S : Jᵒᵖ ⥤ J ⥤ C} (w : Wedge S) :
    IsLimit w ≃ IsLimit (wedgeEquivTwistedArrowCone S w) where
  toFun hw := IsLimit.mk (fun c => hw.lift ((wedgeEquivTwistedArrowCone S).symm c))
    (fun c a => by
      have hfac : hw.lift ((wedgeEquivTwistedArrowCone S).symm c) ≫
          (w.ι a.left : w.pt ⟶ (S.obj (op a.left)).obj a.left) =
          c.π.app ⟨a.left, a.left, 𝟙 a.left⟩ :=
        hw.fac ((wedgeEquivTwistedArrowCone S).symm c) (.left a.left)
      erw [← Category.assoc, hfac]; exact cone_pi_diag_factor c a)
    (fun c m hm => Wedge.hom_ext hw fun j => by
      let j₀ : J := j
      have h : m ≫ ((w.ι j₀ : w.pt ⟶ (S.obj (op j₀)).obj j₀) ≫ (S.obj (op j₀)).map (𝟙 j₀)) =
          c.π.app ⟨j₀, j₀, 𝟙 j₀⟩ := hm ⟨j₀, j₀, 𝟙 j₀⟩
      erw [(S.obj (op j₀)).map_id, Category.comp_id] at h
      exact h.trans (hw.fac ((wedgeEquivTwistedArrowCone S).symm c) (.left j₀)).symm)
  invFun hc := Multifork.IsLimit.mk w (fun w' => hc.lift (wedgeEquivTwistedArrowCone S w'))
    (fun w' j => by
      let j₀ : J := j; have h := hc.fac (wedgeEquivTwistedArrowCone S w') ⟨j₀, j₀, 𝟙 j₀⟩
      dsimp only [wedgeEquivTwistedArrowCone_π_app] at h
      erw [(S.obj (op j₀)).map_id, Category.comp_id, Category.comp_id] at h; exact h)
    (fun w' m hm => hc.hom_ext fun a => by
      have h := hc.fac (wedgeEquivTwistedArrowCone S w') a
      dsimp only [wedgeEquivTwistedArrowCone_π_app] at h ⊢
      erw [← Category.assoc, hm a.left]; exact h.symm)
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- Existence of an end of `S` is equivalent to existence of a limit of
`twistedArrowEndDiagram S`. -/
theorem hasEnd_iff_hasLimit_twistedArrow (S : Jᵒᵖ ⥤ J ⥤ C) :
    HasEnd S ↔ HasLimit (twistedArrowEndDiagram S) :=
  ⟨fun _ => ⟨⟨wedgeEquivTwistedArrowCone S (limit.cone _),
      wedgeIsLimitEquivTwistedArrowCone (limit.cone _) (limit.isLimit _)⟩⟩,
   fun _ => ⟨⟨_, (wedgeIsLimitEquivTwistedArrowCone _).symm (by
      rw [(wedgeEquivTwistedArrowCone S).apply_symm_apply]; exact limit.isLimit _)⟩⟩⟩

private noncomputable abbrev endTwistedArrowCone (S : Jᵒᵖ ⥤ J ⥤ C) [HasEnd S] :
    Cone (twistedArrowEndDiagram S) where
  pt := Limits.end_ S
  π := (wedgeEquivTwistedArrowCone S (Wedge.mk (Limits.end_ S) (Limits.end_.π S)
    (fun _ _ f => Limits.end_.condition S f))).π

/-- Canonical isomorphism `Limits.end_ S ≅ Limits.limit (twistedArrowEndDiagram S)`. -/
noncomputable def endIsoTwistedArrowLimit (S : Jᵒᵖ ⥤ J ⥤ C)
    [HasEnd S] [HasLimit (twistedArrowEndDiagram S)] :
    Limits.end_ S ≅ Limits.limit (twistedArrowEndDiagram S) where
  hom := limit.lift (twistedArrowEndDiagram S) (endTwistedArrowCone S)
  inv := Limits.end_.lift (fun j => limit.π (twistedArrowEndDiagram S) ⟨j, j, 𝟙 j⟩)
    (fun {_ _} f => Wedge.condition ((wedgeEquivTwistedArrowCone S).symm
      (limit.cone (twistedArrowEndDiagram S))) f)
  hom_inv_id := Limits.end_.hom_ext fun j => by
    rw [Category.assoc]; erw [Limits.end_.lift_π, Category.id_comp]
    have h1 : limit.lift (twistedArrowEndDiagram S) (endTwistedArrowCone S) ≫
        limit.π (twistedArrowEndDiagram S) ⟨j, j, 𝟙 j⟩ =
        Limits.end_.π S j ≫ (S.obj (op j)).map (𝟙 j) :=
      limit.lift_π (endTwistedArrowCone S) ⟨j, j, 𝟙 j⟩
    rw [(S.obj (op j)).map_id, Category.comp_id] at h1; exact h1
  inv_hom_id := limit.hom_ext fun a => by
    rw [Category.assoc, limit.lift_π, Category.id_comp]
    change Limits.end_.lift _ _ ≫ (Limits.end_.π S a.left ≫ (S.obj (op a.left)).map a.hom) = _
    rw [← Category.assoc]; erw [Limits.end_.lift_π (F := S)]
    exact cone_pi_diag_factor (limit.cone (twistedArrowEndDiagram S)) a

@[reassoc (attr := simp)] theorem endIsoTwistedArrowLimit_hom_π (S : Jᵒᵖ ⥤ J ⥤ C)
    [HasEnd S] [HasLimit (twistedArrowEndDiagram S)] (a : TwistedArrow J) :
    (endIsoTwistedArrowLimit S).hom ≫ limit.π (twistedArrowEndDiagram S) a =
      Limits.end_.π S a.left ≫ (S.obj (op a.left)).map a.hom :=
  limit.lift_π (endTwistedArrowCone S) a

@[reassoc (attr := simp)] theorem endIsoTwistedArrowLimit_inv_π (S : Jᵒᵖ ⥤ J ⥤ C)
    [HasEnd S] [HasLimit (twistedArrowEndDiagram S)] (j : J) :
    (endIsoTwistedArrowLimit S).inv ≫ Limits.end_.π S j =
      limit.π (twistedArrowEndDiagram S) ⟨j, j, 𝟙 j⟩ := by
  dsimp [endIsoTwistedArrowLimit]; exact Limits.end_.lift_π (F := S) _ _ j

/-- Twisted-arrow diagram `(TwistedArrow J)ᵒᵖ ⥤ C` whose colimit computes `Limits.coend S`. -/
@[expose] def twistedArrowCoendDiagram (S : Jᵒᵖ ⥤ J ⥤ C) : (TwistedArrow J)ᵒᵖ ⥤ C where
  obj a := (S.obj (op a.unop.right)).obj a.unop.left
  map {f g} φ :=
    (S.map φ.unop.right.op).app f.unop.left ≫ (S.obj (op g.unop.right)).map φ.unop.left
  map_id a := by simp
  map_comp {h g f} φ ψ := by
    simp only [unop_comp, TwistedArrow.comp_right, op_comp, Functor.map_comp, NatTrans.comp_app,
      TwistedArrow.comp_left, Category.assoc]
    congr 1; rw [← Category.assoc, ← (S.map ψ.unop.right.op).naturality φ.unop.left, Category.assoc]

@[simp] theorem twistedArrowCoendDiagram_obj (S : Jᵒᵖ ⥤ J ⥤ C) (a : (TwistedArrow J)ᵒᵖ) :
    (twistedArrowCoendDiagram S).obj a = (S.obj (op a.unop.right)).obj a.unop.left := rfl

@[simp] theorem twistedArrowCoendDiagram_map (S : Jᵒᵖ ⥤ J ⥤ C)
    {f g : (TwistedArrow J)ᵒᵖ} (φ : f ⟶ g) :
    (twistedArrowCoendDiagram S).map φ =
      (S.map φ.unop.right.op).app f.unop.left ≫ (S.obj (op g.unop.right)).map φ.unop.left := rfl

private theorem cocone_iota_diag_factor {S : Jᵒᵖ ⥤ J ⥤ C}
    (c : Cocone (twistedArrowCoendDiagram S)) (a : (TwistedArrow J)ᵒᵖ) :
    (S.obj (op a.unop.right)).map a.unop.hom ≫
        (c.ι.app (op ⟨a.unop.right, a.unop.right, 𝟙 _⟩) :
          (S.obj (op a.unop.right)).obj a.unop.right ⟶ c.pt) = c.ι.app a := by
  have h : ((S.map (𝟙 a.unop.right).op).app a.unop.left ≫
      (S.obj (op a.unop.right)).map a.unop.hom) ≫
      (c.ι.app (op ⟨a.unop.right, a.unop.right, 𝟙 a.unop.right⟩) :
        (S.obj (op a.unop.right)).obj a.unop.right ⟶ c.pt) = c.ι.app a :=
    c.w (op (TwistedArrow.homMk a.unop.hom (𝟙 a.unop.right) (by simp) :
      (⟨a.unop.right, a.unop.right, 𝟙 a.unop.right⟩ : TwistedArrow J) ⟶ a.unop))
  simpa only [op_id, Functor.map_id, NatTrans.id_app, Category.id_comp] using h

/-- Explicit bijection between cowedges over `S` and cocones over `twistedArrowCoendDiagram S`. -/
@[expose] def cowedgeEquivTwistedArrowCocone (S : Jᵒᵖ ⥤ J ⥤ C) :
    Cowedge S ≃ Cocone (twistedArrowCoendDiagram S) where
  toFun w :=
    { pt := w.pt
      ι :=
        { app := fun a => (S.obj (op a.unop.right)).map a.unop.hom ≫ w.π a.unop.right
          naturality := fun {f g} φ => by
            dsimp only [const_obj_map, twistedArrowCoendDiagram]; erw [Category.comp_id]
            have hnat := (S.map φ.unop.right.op).naturality (φ.unop.left ≫ g.unop.hom)
            erw [Category.assoc, ← Functor.map_comp_assoc, ← Category.assoc, ← hnat,
              Category.assoc, Cowedge.condition w φ.unop.right, ← Functor.map_comp_assoc,
              Category.assoc, φ.unop.w] } }
  invFun c := Cowedge.mk c.pt (fun j => c.ι.app (op ⟨j, j, 𝟙 j⟩)) fun {i j} f => by
    have h₁ : ((S.map (𝟙 j).op).app i ≫ (S.obj (op j)).map f) ≫
        (c.ι.app (op ⟨j, j, 𝟙 j⟩) : (S.obj (op j)).obj j ⟶ c.pt) = c.ι.app (op ⟨i, j, f⟩) :=
      c.w (op (TwistedArrow.homMk f (𝟙 j) (by simp) : (⟨j, j, 𝟙 j⟩ : TwistedArrow J) ⟶ ⟨i, j, f⟩))
    have h₂ : ((S.map f.op).app i ≫ (S.obj (op i)).map (𝟙 i)) ≫
        (c.ι.app (op ⟨i, i, 𝟙 i⟩) : (S.obj (op i)).obj i ⟶ c.pt) = c.ι.app (op ⟨i, j, f⟩) :=
      c.w (op (TwistedArrow.homMk (𝟙 i) f (by simp) : (⟨i, i, 𝟙 i⟩ : TwistedArrow J) ⟶ ⟨i, j, f⟩))
    simp only [op_id, Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id] at h₁ h₂
    exact h₂.trans h₁.symm
  left_inv w := by
    rcases w with ⟨pt, ι⟩
    refine congrArg (Cocone.mk pt) (NatTrans.ext (funext fun k => ?_))
    rcases k with (f | j)
    · dsimp only; erw [(S.obj (op f.left)).map_id, Category.id_comp]
      exact (Multicofork.fst_app_right ⟨pt, ι⟩ f).symm
    · let j₀ : J := j; dsimp only; erw [(S.obj (op j₀)).map_id, Category.id_comp]
      exact (Multicofork.π_eq_app_right ⟨pt, ι⟩ j).symm
  right_inv c := by
    rcases c with ⟨pt, ι⟩; change Cocone.mk pt _ = Cocone.mk pt ι; congr 1; ext a
    have h : ((S.map (𝟙 a.unop.right).op).app a.unop.left ≫
        (S.obj (op a.unop.right)).map a.unop.hom) ≫
        ((Cocone.mk pt ι).ι.app (op ⟨a.unop.right, a.unop.right, 𝟙 a.unop.right⟩) :
          (S.obj (op a.unop.right)).obj a.unop.right ⟶ pt) = ι.app a :=
      (Cocone.mk pt ι).w (op (TwistedArrow.homMk a.unop.hom (𝟙 a.unop.right) (by simp) :
        (⟨a.unop.right, a.unop.right, 𝟙 a.unop.right⟩ : TwistedArrow J) ⟶ a.unop))
    simp only [op_id, Functor.map_id, NatTrans.id_app, Category.id_comp] at h; exact h

@[simp] theorem cowedgeEquivTwistedArrowCocone_pt (S : Jᵒᵖ ⥤ J ⥤ C) (w : Cowedge S) :
    (cowedgeEquivTwistedArrowCocone S w).pt = w.pt := rfl

@[simp] theorem cowedgeEquivTwistedArrowCocone_symm_pt (S : Jᵒᵖ ⥤ J ⥤ C)
    (c : Cocone (twistedArrowCoendDiagram S)) :
    ((cowedgeEquivTwistedArrowCocone S).symm c).pt = c.pt := rfl

@[simp] theorem cowedgeEquivTwistedArrowCocone_ι_app (S : Jᵒᵖ ⥤ J ⥤ C) (w : Cowedge S)
    (a : (TwistedArrow J)ᵒᵖ) :
    (cowedgeEquivTwistedArrowCocone S w).ι.app a =
      (S.obj (op a.unop.right)).map a.unop.hom ≫ w.π a.unop.right := rfl

@[simp] theorem cowedgeEquivTwistedArrowCocone_symm_π (S : Jᵒᵖ ⥤ J ⥤ C)
    (c : Cocone (twistedArrowCoendDiagram S)) (j : J) :
    ((cowedgeEquivTwistedArrowCocone S).symm c).π j = c.ι.app (op ⟨j, j, 𝟙 j⟩) := rfl

/-- A cowedge `w` over `S` is a colimit iff `(cowedgeEquivTwistedArrowCocone S) w` is a
colimit cocone. -/
def cowedgeIsColimitEquivTwistedArrowCocone {S : Jᵒᵖ ⥤ J ⥤ C} (w : Cowedge S) :
    IsColimit w ≃ IsColimit (cowedgeEquivTwistedArrowCocone S w) where
  toFun hw := IsColimit.mk (fun c => hw.desc ((cowedgeEquivTwistedArrowCocone S).symm c))
    (fun c a => by
      have hfac : (w.π a.unop.right : (S.obj (op a.unop.right)).obj a.unop.right ⟶ w.pt) ≫
          hw.desc ((cowedgeEquivTwistedArrowCocone S).symm c) =
          c.ι.app (op ⟨a.unop.right, a.unop.right, 𝟙 a.unop.right⟩) :=
        hw.fac ((cowedgeEquivTwistedArrowCocone S).symm c) (.right a.unop.right)
      erw [Category.assoc, hfac]; exact cocone_iota_diag_factor c a)
    (fun c m hm => Cowedge.hom_ext hw fun j => by
      let j₀ : J := j
      have h : ((S.obj (op j₀)).map (𝟙 j₀) ≫ (w.π j₀ : (S.obj (op j₀)).obj j₀ ⟶ w.pt)) ≫ m =
          c.ι.app (op ⟨j₀, j₀, 𝟙 j₀⟩) := hm (op ⟨j₀, j₀, 𝟙 j₀⟩)
      erw [(S.obj (op j₀)).map_id, Category.id_comp] at h
      exact h.trans (hw.fac ((cowedgeEquivTwistedArrowCocone S).symm c) (.right j₀)).symm)
  invFun hc := Multicofork.IsColimit.mk w (fun w' => hc.desc (cowedgeEquivTwistedArrowCocone S w'))
    (fun w' j => by
      let j₀ : J := j; have h := hc.fac (cowedgeEquivTwistedArrowCocone S w') (op ⟨j₀, j₀, 𝟙 j₀⟩)
      dsimp only [cowedgeEquivTwistedArrowCocone_ι_app] at h
      erw [(S.obj (op j₀)).map_id, Category.id_comp, Category.id_comp] at h; exact h)
    (fun w' m hm => hc.hom_ext fun a => by
      have h := hc.fac (cowedgeEquivTwistedArrowCocone S w') a
      dsimp only [cowedgeEquivTwistedArrowCocone_ι_app] at h ⊢
      erw [Category.assoc, hm a.unop.right]; exact h.symm)
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- Existence of a coend of `S` is equivalent to existence of a colimit of
`twistedArrowCoendDiagram S`. -/
theorem hasCoend_iff_hasColimit_twistedArrow (S : Jᵒᵖ ⥤ J ⥤ C) :
    HasCoend S ↔ HasColimit (twistedArrowCoendDiagram S) :=
  ⟨fun _ => ⟨⟨cowedgeEquivTwistedArrowCocone S (colimit.cocone _),
      cowedgeIsColimitEquivTwistedArrowCocone (colimit.cocone _) (colimit.isColimit _)⟩⟩,
   fun _ => ⟨⟨_, (cowedgeIsColimitEquivTwistedArrowCocone _).symm (by
      rw [(cowedgeEquivTwistedArrowCocone S).apply_symm_apply]; exact colimit.isColimit _)⟩⟩⟩

private noncomputable abbrev coendTwistedArrowCocone (S : Jᵒᵖ ⥤ J ⥤ C) [HasCoend S] :
    Cocone (twistedArrowCoendDiagram S) where
  pt := Limits.coend S
  ι := (cowedgeEquivTwistedArrowCocone S (Cowedge.mk (Limits.coend S) (Limits.coend.ι S)
    (fun _ _ f => Limits.coend.condition S f))).ι

private noncomputable def colimitTwistedDiagIota (S : Jᵒᵖ ⥤ J ⥤ C)
    [HasColimit (twistedArrowCoendDiagram S)] (j : J) :
    (S.obj (op j)).obj j ⟶ colimit (twistedArrowCoendDiagram S) :=
  colimit.ι (twistedArrowCoendDiagram S) (op ⟨j, j, 𝟙 j⟩)

private theorem coendIsoTwistedArrowColimit_hom_cond (S : Jᵒᵖ ⥤ J ⥤ C)
    [HasColimit (twistedArrowCoendDiagram S)] ⦃i j : J⦄ (f : i ⟶ j) :
    (S.map f.op).app i ≫ colimitTwistedDiagIota S i =
      (S.obj (op j)).map f ≫ colimitTwistedDiagIota S j :=
  Cowedge.condition ((cowedgeEquivTwistedArrowCocone S).symm
    (colimit.cocone (twistedArrowCoendDiagram S))) f

/-- Canonical isomorphism `Limits.coend S ≅ Limits.colimit (twistedArrowCoendDiagram S)`. -/
noncomputable def coendIsoTwistedArrowColimit (S : Jᵒᵖ ⥤ J ⥤ C)
    [HasCoend S] [HasColimit (twistedArrowCoendDiagram S)] :
    Limits.coend S ≅ Limits.colimit (twistedArrowCoendDiagram S) where
  hom := Limits.coend.desc (colimitTwistedDiagIota S) (coendIsoTwistedArrowColimit_hom_cond S)
  inv := colimit.desc (twistedArrowCoendDiagram S) (coendTwistedArrowCocone S)
  hom_inv_id := Limits.coend.hom_ext fun j => by
    rw [Category.comp_id, ← Category.assoc, Limits.coend.ι_desc]
    have h1 : colimitTwistedDiagIota S j ≫
        colimit.desc (twistedArrowCoendDiagram S) (coendTwistedArrowCocone S) =
        (coendTwistedArrowCocone S).ι.app (op ⟨j, j, 𝟙 j⟩) :=
      colimit.ι_desc (coendTwistedArrowCocone S) (op ⟨j, j, 𝟙 j⟩)
    change _ = Limits.coend.ι S j
    have h2 : (coendTwistedArrowCocone S).ι.app (op ⟨j, j, 𝟙 j⟩) = Limits.coend.ι S j := by
      change (S.obj (op j)).map (𝟙 j) ≫ Limits.coend.ι S j = Limits.coend.ι S j
      rw [(S.obj (op j)).map_id, Category.id_comp]
    exact h1.trans h2
  inv_hom_id := colimit.hom_ext fun a => by
    rw [Category.comp_id, ← Category.assoc, colimit.ι_desc]
    have h1 : (coendTwistedArrowCocone S).ι.app a ≫
        Limits.coend.desc (colimitTwistedDiagIota S) (coendIsoTwistedArrowColimit_hom_cond S) =
        (S.obj (op a.unop.right)).map a.unop.hom ≫ colimitTwistedDiagIota S a.unop.right := by
      change ((S.obj (op a.unop.right)).map a.unop.hom ≫ Limits.coend.ι S a.unop.right) ≫ _ = _
      rw [Category.assoc, Limits.coend.ι_desc]
    exact h1.trans (cocone_iota_diag_factor (colimit.cocone (twistedArrowCoendDiagram S)) a)

@[reassoc (attr := simp)] theorem coendIsoTwistedArrowColimit_ι_hom (S : Jᵒᵖ ⥤ J ⥤ C)
    [HasCoend S] [HasColimit (twistedArrowCoendDiagram S)] (j : J) :
    Limits.coend.ι S j ≫ (coendIsoTwistedArrowColimit S).hom =
      colimit.ι (twistedArrowCoendDiagram S) (op ⟨j, j, 𝟙 j⟩) := by
  dsimp [coendIsoTwistedArrowColimit]
  exact Limits.coend.ι_desc (colimitTwistedDiagIota S) (coendIsoTwistedArrowColimit_hom_cond S) j

@[reassoc (attr := simp)] theorem coendIsoTwistedArrowColimit_ι_inv (S : Jᵒᵖ ⥤ J ⥤ C)
    [HasCoend S] [HasColimit (twistedArrowCoendDiagram S)] (a : (TwistedArrow J)ᵒᵖ) :
    colimit.ι (twistedArrowCoendDiagram S) a ≫ (coendIsoTwistedArrowColimit S).inv =
      (S.obj (op a.unop.right)).map a.unop.hom ≫ Limits.coend.ι S a.unop.right :=
  colimit.ι_desc (coendTwistedArrowCocone S) a

end TwistedArrow

/-! ## Natural Transformations as Ends -/

section EndNatTrans

universe v u v' u'
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- The hom bifunctor `Cᵒᵖ ⥤ C ⥤ Type (max v' u)` sending `(X, Y)` to `F.obj X ⟶ G.obj Y`. -/
@[expose] def homNatTransBifunctor (F G : C ⥤ D) : Cᵒᵖ ⥤ C ⥤ Type (max v' u) where
  obj X :=
    { obj := fun Y => ULift.{max v' u} (F.obj X.unop ⟶ G.obj Y)
      map := fun {Y₁ Y₂} g => TypeCat.ofHom fun α => ⟨α.down ≫ G.map g⟩
      map_id := fun _ => by ext ⟨_⟩; simp
      map_comp := fun _ _ => by ext ⟨_⟩; simp [Category.assoc] }
  map {X₁ X₂} f :=
    { app := fun _ => TypeCat.ofHom fun α => ⟨F.map f.unop ≫ α.down⟩
      naturality := fun _ _ _ => by ext ⟨_⟩; simp [Category.assoc] }
  map_id _ := by ext _ ⟨_⟩; simp
  map_comp _ _ := by ext _ ⟨_⟩; simp [Category.assoc]

theorem homNatTransBifunctor_obj_obj (F G : C ⥤ D) (X : Cᵒᵖ) (Y : C) :
    ((homNatTransBifunctor F G).obj X).obj Y = ULift.{max v' u} (F.obj X.unop ⟶ G.obj Y) := rfl

private theorem endNatTrans_hom_cond (F G : C ⥤ D) (α : F ⟶ G) ⦃X Y : C⦄ (f : X ⟶ Y) :
    TypeCat.Hom.hom (((homNatTransBifunctor F G).obj (op X)).map f) ⟨α.app X⟩ =
      TypeCat.Hom.hom (((homNatTransBifunctor F G).map f.op).app Y) ⟨α.app Y⟩ :=
  congrArg ULift.up (α.naturality f).symm

/-- Canonical isomorphism `ULift (F ⟶ G) ≅ Limits.end_ (homNatTransBifunctor F G)`. -/
@[nolint defsWithUnderscore]
noncomputable def endNatTrans_iso (F G : C ⥤ D) :
    let _ : HasEnd (homNatTransBifunctor F G) := hasEnd_types.{v'} (homNatTransBifunctor F G)
    ULift.{max v' u} (F ⟶ G) ≅ Limits.end_ (homNatTransBifunctor F G) :=
  let _ : HasEnd (homNatTransBifunctor F G) := hasEnd_types.{v'} (homNatTransBifunctor F G)
  { hom := TypeCat.ofHom fun α => (endIsoTypesEnd.{v'} (homNatTransBifunctor F G)).inv
      ⟨fun X => ⟨α.down.app X⟩, fun {X Y} f => endNatTrans_hom_cond F G α.down f⟩
    inv := TypeCat.ofHom fun x => ⟨{
      app := fun X => (Limits.end_.π (homNatTransBifunctor F G) X x).down
      naturality := fun {X Y} f => by
        have h := ConcreteCategory.congr_hom
          (Limits.end_.condition (homNatTransBifunctor F G) f) x
        exact (congrArg ULift.down h).symm }⟩
    hom_inv_id := by
      ext ⟨α⟩ X
      exact congrArg ULift.down (endIsoTypesEnd_inv_π_apply.{v'} (homNatTransBifunctor F G)
        ⟨fun Y => ⟨α.app Y⟩, fun {_ _} f => endNatTrans_hom_cond F G α f⟩ X)
    inv_hom_id := by
      apply Limits.end_.hom_ext; intro X; ext x
      exact endIsoTypesEnd_inv_π_apply.{v'} (homNatTransBifunctor F G)
        ⟨fun Y => Limits.end_.π (homNatTransBifunctor F G) Y x,
          fun {_ _} f => ConcreteCategory.congr_hom
            (Limits.end_.condition (homNatTransBifunctor F G) f) x⟩ X }

/-- Explicit bijection `(F ⟶ G) ≃ Limits.end_ (homNatTransBifunctor F G)` in `Type*`. -/
noncomputable def endNatTransEquiv (F G : C ⥤ D) :
    let _ : HasEnd (homNatTransBifunctor F G) := hasEnd_types.{v'} (homNatTransBifunctor F G)
    (F ⟶ G) ≃ Limits.end_ (homNatTransBifunctor F G) :=
  let _ : HasEnd (homNatTransBifunctor F G) := hasEnd_types.{v'} (homNatTransBifunctor F G)
  { toFun := fun α => (endNatTrans_iso F G).hom ⟨α⟩
    invFun := fun x => ((endNatTrans_iso F G).inv x).down
    left_inv := fun α => by
      have h := ConcreteCategory.congr_hom (endNatTrans_iso F G).hom_inv_id ⟨α⟩
      exact congrArg ULift.down h
    right_inv := fun x => ConcreteCategory.congr_hom (endNatTrans_iso F G).inv_hom_id x }

@[simp] theorem endNatTransEquiv_apply_π (F G : C ⥤ D) (α : F ⟶ G) (X : C) :
    let _ : HasEnd (homNatTransBifunctor F G) := hasEnd_types.{v'} (homNatTransBifunctor F G)
    (Limits.end_.π (homNatTransBifunctor F G) X (endNatTransEquiv F G α)).down = α.app X := by
  let _ : HasEnd (homNatTransBifunctor F G) := hasEnd_types.{v'} (homNatTransBifunctor F G)
  dsimp [endNatTransEquiv, endNatTrans_iso]
  exact congrArg ULift.down (endIsoTypesEnd_inv_π_apply.{v'} (homNatTransBifunctor F G) _ X)

@[simp] theorem endNatTransEquiv_symm_app (F G : C ⥤ D)
    (x : @Limits.end_ C _ (Type (max v' u)) _ (homNatTransBifunctor F G)
      (hasEnd_types.{v'} (homNatTransBifunctor F G))) (X : C) :
    ((endNatTransEquiv F G).symm x).app X =
      (let _ : HasEnd (homNatTransBifunctor F G) := hasEnd_types.{v'} (homNatTransBifunctor F G)
       (Limits.end_.π (homNatTransBifunctor F G) X x).down) := by
  let _ : HasEnd (homNatTransBifunctor F G) := hasEnd_types.{v'} (homNatTransBifunctor F G)
  dsimp [endNatTransEquiv, endNatTrans_iso]; rfl

end EndNatTrans

/-! ## Fubini Theorems for Iterated Ends and Coends -/

section Fubini

universe v₁ u₁ v₂ u₂ v₃ u₃
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E]

/-- Swap the two product factors of a four-variable bifunctor `(C × D)ᵒᵖ ⥤ (C × D) ⥤ E`. -/
abbrev fubiniSwap (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E) : (D × C)ᵒᵖ ⥤ (D × C) ⥤ E :=
  (Prod.swap D C).op ⋙ S ⋙ (whiskeringLeft (D × C) (C × D) E).obj (Prod.swap D C)

/-- Fix `(c₁, c₂)` in `Cᵒᵖ × C` to slice a four-variable functor into `Dᵒᵖ ⥤ D ⥤ E`. -/
abbrev fubiniSliceD (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E) (c₁ : Cᵒᵖ) (c₂ : C) : Dᵒᵖ ⥤ D ⥤ E where
  obj d₁ :=
    { obj := fun d₂ => (S.obj (op (c₁.unop, d₁.unop))).obj (c₂, d₂)
      map := fun {d₂ d₂'} g =>
        (S.obj (op (c₁.unop, d₁.unop))).map ((𝟙 c₂, g) : (c₂, d₂) ⟶ (c₂, d₂'))
      map_id := fun d₂ => (S.obj (op (c₁.unop, d₁.unop))).map_id (c₂, d₂)
      map_comp := fun {d₂ d₂' d₂''} f g => by
        rw [← (S.obj (op (c₁.unop, d₁.unop))).map_comp]; congr 1; simp }
  map {d₁ d₁'} g :=
    { app := fun d₂ =>
        (S.map (op ((𝟙 c₁.unop, g.unop) : (c₁.unop, d₁'.unop) ⟶ (c₁.unop, d₁.unop)))).app
          (c₂, d₂)
      naturality := fun {d₂ d₂'} h =>
        (S.map (op ((𝟙 c₁.unop, g.unop) : (c₁.unop, d₁'.unop) ⟶ (c₁.unop, d₁.unop)))).naturality
          ((𝟙 c₂, h) : (c₂, d₂) ⟶ (c₂, d₂')) }
  map_id d₁ := by
    ext d₂; change (S.map (𝟙 (op (c₁.unop, d₁.unop)))).app (c₂, d₂) = 𝟙 _
    rw [S.map_id, NatTrans.id_app]
  map_comp {d₁ d₁' d₁''} f g := by
    ext d₂; simp only [NatTrans.comp_app]; rw [← NatTrans.comp_app, ← S.map_comp]
    congr 2; apply Quiver.Hom.unop_inj; ext
    · exact (Category.id_comp _).symm
    · exact unop_comp (f := f) (g := g)

/-- Fix `(d₁, d₂)` in `Dᵒᵖ × D` to slice a four-variable functor into `Cᵒᵖ ⥤ C ⥤ E`. -/
abbrev fubiniSliceC (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E) (d₁ : Dᵒᵖ) (d₂ : D) : Cᵒᵖ ⥤ C ⥤ E :=
  fubiniSliceD (fubiniSwap S) d₁ d₂

private theorem fubini_map_split' (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E)
    {c₁ c₂ : C} {d₁ d₂ : D} (f : c₁ ⟶ c₂) (g : d₁ ⟶ d₂) :
    (S.obj (op (c₁, d₁))).map ((f, g) : (c₁, d₁) ⟶ (c₂, d₂)) =
      (S.obj (op (c₁, d₁))).map ((𝟙 c₁, g) : (c₁, d₁) ⟶ (c₁, d₂)) ≫
        (S.obj (op (c₁, d₁))).map ((f, 𝟙 d₂) : (c₁, d₂) ⟶ (c₂, d₂)) := by
  rw [← (S.obj (op (c₁, d₁))).map_comp]; congr 1
  exact Prod.ext (Category.id_comp _).symm (Category.comp_id _).symm

private theorem sliceD_dinat_obj (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E)
    [∀ c₁ c₂, HasEnd (fubiniSliceD S c₁ c₂)] (c₁ : Cᵒᵖ) {c₂ c₂' : C} (f : c₂ ⟶ c₂')
    ⦃d₁ d₂ : D⦄ (g : d₁ ⟶ d₂) :
    (Limits.end_.π (fubiniSliceD S c₁ c₂) d₁ ≫
        (S.obj (op (c₁.unop, d₁))).map ((f, 𝟙 d₁) : (c₂, d₁) ⟶ (c₂', d₁))) ≫
      ((fubiniSliceD S c₁ c₂').obj (op d₁)).map g =
      (Limits.end_.π (fubiniSliceD S c₁ c₂) d₂ ≫
        (S.obj (op (c₁.unop, d₂))).map ((f, 𝟙 d₂) : (c₂, d₂) ⟶ (c₂', d₂))) ≫
        ((fubiniSliceD S c₁ c₂').map g.op).app d₂ := by
  have hc := Limits.end_.condition (fubiniSliceD S c₁ c₂) g
  have hn := ((S.map (op ((𝟙 c₁.unop, g) : (c₁.unop, d₁) ⟶ (c₁.unop, d₂)))).naturality
    ((f, 𝟙 d₂) : (c₂, d₂) ⟶ (c₂', d₂))).symm
  have hcomm : (@CategoryStruct.comp (C × D) _ (c₂, d₁) (c₂', d₁) (c₂', d₂)
      (f, 𝟙 d₁) (𝟙 c₂', g)) = @CategoryStruct.comp (C × D) _ (c₂, d₁) (c₂, d₂) (c₂', d₂)
      (𝟙 c₂, g) (f, 𝟙 d₂) := Prod.ext (by simp) (by simp)
  dsimp only [fubiniSliceD] at hc ⊢
  have hg : g.op.unop = g := rfl
  rw [hg] at hc ⊢
  rw [Category.assoc, ← (S.obj (op (c₁.unop, d₁))).map_comp, hcomm,
    (S.obj (op (c₁.unop, d₁))).map_comp, ← Category.assoc, hc, Category.assoc, hn, ← Category.assoc]

private theorem sliceD_dinat_map (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E)
    [∀ c₁ c₂, HasEnd (fubiniSliceD S c₁ c₂)] {c₁ c₁' : Cᵒᵖ} (f : c₁ ⟶ c₁') (c₂ : C)
    ⦃d₁ d₂ : D⦄ (g : d₁ ⟶ d₂) :
    (Limits.end_.π (fubiniSliceD S c₁ c₂) d₁ ≫
        (S.map (op ((f.unop, 𝟙 d₁) : (c₁'.unop, d₁) ⟶ (c₁.unop, d₁)))).app (c₂, d₁)) ≫
      ((fubiniSliceD S c₁' c₂).obj (op d₁)).map g =
      (Limits.end_.π (fubiniSliceD S c₁ c₂) d₂ ≫
        (S.map (op ((f.unop, 𝟙 d₂) : (c₁'.unop, d₂) ⟶ (c₁.unop, d₂)))).app (c₂, d₂)) ≫
        ((fubiniSliceD S c₁' c₂).map g.op).app d₂ := by
  have hc := Limits.end_.condition (fubiniSliceD S c₁ c₂) g
  have hn := ((S.map (op ((f.unop, 𝟙 d₁) : (c₁'.unop, d₁) ⟶ (c₁.unop, d₁)))).naturality
    ((𝟙 c₂, g) : (c₂, d₁) ⟶ (c₂, d₂))).symm
  have hcomm :
      (@CategoryStruct.comp (C × D)ᵒᵖ _ (op (c₁.unop, d₂)) (op (c₁.unop, d₁))
        (op (c₁'.unop, d₁)) (op ((𝟙 c₁.unop, g) : (c₁.unop, d₁) ⟶ (c₁.unop, d₂)))
        (op ((f.unop, 𝟙 d₁) : (c₁'.unop, d₁) ⟶ (c₁.unop, d₁)))) =
      @CategoryStruct.comp (C × D)ᵒᵖ _ (op (c₁.unop, d₂)) (op (c₁'.unop, d₂))
        (op (c₁'.unop, d₁)) (op ((f.unop, 𝟙 d₂) : (c₁'.unop, d₂) ⟶ (c₁.unop, d₂)))
        (op ((𝟙 c₁'.unop, g) : (c₁'.unop, d₁) ⟶ (c₁'.unop, d₂))) := by
    apply Quiver.Hom.unop_inj; ext <;> simp
  dsimp only [fubiniSliceD] at hc ⊢
  have hg : g.op.unop = g := rfl
  rw [hg] at hc ⊢
  rw [Category.assoc, hn, ← Category.assoc, hc, Category.assoc, Category.assoc]
  congr 1; rw [← NatTrans.comp_app, ← Functor.map_comp, hcomm, Functor.map_comp, NatTrans.comp_app]

/-- Inner end in `D` as a bifunctor `Cᵒᵖ ⥤ C ⥤ E`. -/
noncomputable def iteratedEndDFunctor (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E)
    [∀ c₁ c₂, HasEnd (fubiniSliceD S c₁ c₂)] : Cᵒᵖ ⥤ C ⥤ E where
  obj c₁ :=
    { obj := fun c₂ => Limits.end_ (fubiniSliceD S c₁ c₂)
      map := fun {c₂ c₂'} f => Limits.end_.lift (F := fubiniSliceD S c₁ c₂')
        (fun d => Limits.end_.π (fubiniSliceD S c₁ c₂) d ≫
          (S.obj (op (c₁.unop, d))).map ((f, 𝟙 d) : (c₂, d) ⟶ (c₂', d)))
        (sliceD_dinat_obj S c₁ f)
      map_id := fun c₂ => Limits.end_.hom_ext fun d => by
        rw [Limits.end_.lift_π, Category.id_comp]
        have h : ((𝟙 c₂, 𝟙 d) : (c₂, d) ⟶ (c₂, d)) = 𝟙 (c₂, d) := rfl
        rw [h, Functor.map_id]; exact Category.comp_id _
      map_comp := fun {c₂ c₂' c₂''} f g => Limits.end_.hom_ext fun d => by
        rw [Limits.end_.lift_π, Category.assoc, Limits.end_.lift_π, Limits.end_.lift_π_assoc,
          Category.assoc]
        congr 1; rw [← (S.obj (op (c₁.unop, d))).map_comp]; congr 1
        exact Prod.ext rfl (Category.id_comp _).symm }
  map {c₁ c₁'} f :=
    { app := fun c₂ => Limits.end_.lift (F := fubiniSliceD S c₁' c₂)
        (fun d => Limits.end_.π (fubiniSliceD S c₁ c₂) d ≫
          (S.map (op ((f.unop, 𝟙 d) : (c₁'.unop, d) ⟶ (c₁.unop, d)))).app (c₂, d))
        (sliceD_dinat_map S f c₂)
      naturality := fun {c₂ c₂'} g => Limits.end_.hom_ext fun d => by
        dsimp only
        rw [Category.assoc, Category.assoc, Limits.end_.lift_π, Limits.end_.lift_π_assoc,
          Limits.end_.lift_π, Limits.end_.lift_π_assoc, Category.assoc, Category.assoc]
        congr 1
        exact (S.map (op ((f.unop, 𝟙 d) :
          (c₁'.unop, d) ⟶ (c₁.unop, d)))).naturality ((g, 𝟙 d) : (c₂, d) ⟶ (c₂', d)) }
  map_id c₁ := NatTrans.ext (funext fun c₂ => Limits.end_.hom_ext fun d => by
    rw [NatTrans.id_app, Limits.end_.lift_π, Category.id_comp]
    have h : ((op ((𝟙 c₁).unop, 𝟙 d)) : op (c₁.unop, d) ⟶ op (c₁.unop, d)) =
        𝟙 (op (c₁.unop, d)) := rfl
    rw [h, Functor.map_id, NatTrans.id_app]; exact Category.comp_id _)
  map_comp {c₁ c₁' c₁''} f g := NatTrans.ext (funext fun c₂ => Limits.end_.hom_ext fun d => by
    rw [NatTrans.comp_app, Limits.end_.lift_π, Category.assoc, Limits.end_.lift_π,
      Limits.end_.lift_π_assoc, Category.assoc]
    congr 1; rw [← NatTrans.comp_app, ← Functor.map_comp]; congr 2
    apply Quiver.Hom.unop_inj; ext
    · exact unop_comp (f := f) (g := g)
    · exact (Category.id_comp _).symm)

/-- Identification `((iteratedEndDFunctor S).obj c₁).obj c₂ ≅ end_ (fubiniSliceD S c₁ c₂)`. -/
noncomputable def iteratedEndDFunctorObjIso (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E)
    [∀ c₁ c₂, HasEnd (fubiniSliceD S c₁ c₂)] (c₁ : Cᵒᵖ) (c₂ : C) :
    ((iteratedEndDFunctor S).obj c₁).obj c₂ ≅ Limits.end_ (fubiniSliceD S c₁ c₂) :=
  Iso.refl _

@[reassoc (attr := simp)] theorem iteratedEndDFunctor_obj_map_π (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E)
    [∀ c₁ c₂, HasEnd (fubiniSliceD S c₁ c₂)] (c₁ : Cᵒᵖ) {c₂ c₂' : C} (f : c₂ ⟶ c₂') (d : D) :
    ((iteratedEndDFunctor S).obj c₁).map f ≫ (iteratedEndDFunctorObjIso S c₁ c₂').hom ≫
        Limits.end_.π (fubiniSliceD S c₁ c₂') d =
      (iteratedEndDFunctorObjIso S c₁ c₂).hom ≫ Limits.end_.π (fubiniSliceD S c₁ c₂) d ≫
        (S.obj (op (c₁.unop, d))).map ((f, 𝟙 d) : (c₂, d) ⟶ (c₂', d)) := by
  dsimp only [iteratedEndDFunctor, iteratedEndDFunctorObjIso, Iso.refl_hom]
  rw [Category.id_comp, Category.id_comp]
  exact Limits.end_.lift_π (F := fubiniSliceD S c₁ c₂') _ (sliceD_dinat_obj S c₁ f) d

@[reassoc (attr := simp)] theorem iteratedEndDFunctor_map_app_π (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E)
    [∀ c₁ c₂, HasEnd (fubiniSliceD S c₁ c₂)] {c₁ c₁' : Cᵒᵖ} (f : c₁ ⟶ c₁') (c₂ : C) (d : D) :
    ((iteratedEndDFunctor S).map f).app c₂ ≫ (iteratedEndDFunctorObjIso S c₁' c₂).hom ≫
        Limits.end_.π (fubiniSliceD S c₁' c₂) d =
      (iteratedEndDFunctorObjIso S c₁ c₂).hom ≫ Limits.end_.π (fubiniSliceD S c₁ c₂) d ≫
        (S.map (op ((f.unop, 𝟙 d) : (c₁'.unop, d) ⟶ (c₁.unop, d)))).app (c₂, d) := by
  dsimp only [iteratedEndDFunctor, iteratedEndDFunctorObjIso, Iso.refl_hom]
  rw [Category.id_comp, Category.id_comp]
  exact Limits.end_.lift_π (F := fubiniSliceD S c₁' c₂) _ (sliceD_dinat_map S f c₂) d

/-- Inner end in `C` as a bifunctor `Dᵒᵖ ⥤ D ⥤ E`. -/
noncomputable abbrev iteratedEndCFunctor (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E)
    [∀ d₁ d₂, HasEnd (fubiniSliceC S d₁ d₂)] : Dᵒᵖ ⥤ D ⥤ E :=
  iteratedEndDFunctor (fubiniSwap S)

/-- Identification `((iteratedEndCFunctor S).obj d₁).obj d₂ ≅ end_ (fubiniSliceC S d₁ d₂)`. -/
noncomputable abbrev iteratedEndCFunctorObjIso (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E)
    [∀ d₁ d₂, HasEnd (fubiniSliceC S d₁ d₂)] (d₁ : Dᵒᵖ) (d₂ : D) :
    ((iteratedEndCFunctor S).obj d₁).obj d₂ ≅ Limits.end_ (fubiniSliceC S d₁ d₂) :=
  iteratedEndDFunctorObjIso (fubiniSwap S) d₁ d₂

/-- Iterated end `∫_c ∫_d S(c, c, d, d)`. -/
noncomputable abbrev iteratedEndD (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E)
    [∀ c₁ c₂, HasEnd (fubiniSliceD S c₁ c₂)] [HasEnd (iteratedEndDFunctor S)] : E :=
  Limits.end_ (iteratedEndDFunctor S)

/-- Iterated end `∫_d ∫_c S(c, c, d, d)`. -/
noncomputable abbrev iteratedEndC (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E)
    [∀ d₁ d₂, HasEnd (fubiniSliceC S d₁ d₂)] [HasEnd (iteratedEndCFunctor S)] : E :=
  Limits.end_ (iteratedEndCFunctor S)

/-- Canonical isomorphism `Limits.end_ S ≅ iteratedEndD S`. -/
noncomputable def endProdIsoIteratedEndD (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E)
    [HasEnd S] [∀ c₁ c₂, HasEnd (fubiniSliceD S c₁ c₂)] [HasEnd (iteratedEndDFunctor S)] :
    Limits.end_ S ≅ iteratedEndD S where
  hom := Limits.end_.lift (F := iteratedEndDFunctor S)
    (fun c => Limits.end_.lift (F := fubiniSliceD S (op c) c) (fun d => Limits.end_.π S (c, d))
      (fun {d₁ d₂} g => Limits.end_.condition S ((𝟙 c, g) : (c, d₁) ⟶ (c, d₂))) ≫
      (iteratedEndDFunctorObjIso S (op c) c).inv)
    (fun {c₁ c₂} f => by
      rw [← Iso.cancel_iso_hom_right _ _ (iteratedEndDFunctorObjIso S (op c₁) c₂)]
      refine Limits.end_.hom_ext (F := fubiniSliceD S (op c₁) c₂) fun d => ?_
      simp only [Category.assoc, iteratedEndDFunctor_obj_map_π, iteratedEndDFunctor_map_app_π,
        Iso.inv_hom_id_assoc, Limits.end_.lift_π_assoc]
      exact Limits.end_.condition S ((f, 𝟙 d) : (c₁, d) ⟶ (c₂, d)))
  inv := Limits.end_.lift (F := S)
    (fun p => Limits.end_.π (iteratedEndDFunctor S) p.1 ≫
      (iteratedEndDFunctorObjIso S (op p.1) p.1).hom ≫
      Limits.end_.π (fubiniSliceD S (op p.1) p.1) p.2)
    (fun {p₁ p₂} fg => by
      rcases p₁ with ⟨c₁, d₁⟩; rcases p₂ with ⟨c₂, d₂⟩; rcases fg with ⟨f, g⟩
      have hcC := congrArg (· ≫ (iteratedEndDFunctorObjIso S (op c₁) c₂).hom ≫
        Limits.end_.π (fubiniSliceD S (op c₁) c₂) d₂)
        (Limits.end_.condition (iteratedEndDFunctor S) f)
      have hcD := Limits.end_.condition (fubiniSliceD S (op c₁) c₁) g
      dsimp only [fubiniSliceD] at hcD
      have hg : g.op.unop = g := rfl
      rw [hg] at hcD
      simp only [Category.assoc, iteratedEndDFunctor_obj_map_π,
        iteratedEndDFunctor_map_app_π] at hcC
      rw [Category.assoc, Category.assoc, fubini_map_split' S f g, ← Category.assoc,
        reassoc_of% hcD, Category.assoc]
      have hnat := ((S.map (op ((𝟙 c₁, g) : (c₁, d₁) ⟶ (c₁, d₂)))).naturality
        ((f, 𝟙 d₂) : (c₁, d₂) ⟶ (c₂, d₂))).symm
      rw [hnat]; dsimp only; simp only [Category.assoc]; rw [reassoc_of% hcC]
      congr 3; rw [← NatTrans.comp_app, ← Functor.map_comp]
      congr 2; apply Quiver.Hom.unop_inj; ext <;> simp)
  hom_inv_id := Limits.end_.hom_ext fun p => by
    rw [Category.assoc, Limits.end_.lift_π, Category.id_comp, Limits.end_.lift_π_assoc,
      Category.assoc, Iso.inv_hom_id_assoc, Limits.end_.lift_π]
  inv_hom_id := Limits.end_.hom_ext fun c => by
    rw [Category.assoc, Limits.end_.lift_π, Category.id_comp,
      ← Iso.cancel_iso_hom_right _ _ (iteratedEndDFunctorObjIso S (op c) c)]
    exact Limits.end_.hom_ext fun d => by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Limits.end_.lift_π]

/-- Swapping `C × D` to `D × C` preserves existence of ends. -/
theorem hasEnd_fubiniSwap (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E) [HasEnd S] :
    HasEnd (fubiniSwap S) := by
  let w : Wedge (fubiniSwap S) := Wedge.mk (Limits.end_ S) (fun p => Limits.end_.π S (p.2, p.1))
    (fun {p₁ p₂} fg => Limits.end_.condition S ((fg.2, fg.1) : (p₁.2, p₁.1) ⟶ (p₂.2, p₂.1)))
  exact HasLimit.mk ⟨w, Multifork.IsLimit.mk w
    (fun w' => Limits.end_.lift (F := S) (fun p => w'.ι (p.2, p.1))
      (fun {p₁ p₂} fg => Wedge.condition w' ((fg.2, fg.1) : (p₁.2, p₁.1) ⟶ (p₂.2, p₂.1))))
    (fun w' p => Limits.end_.lift_π (F := S) _ _ (p.2, p.1))
    (fun w' m hm => Limits.end_.hom_ext (F := S) fun p => by
      erw [Limits.end_.lift_π]; exact hm (p.2, p.1))⟩

/-- Canonical isomorphism `Limits.end_ S ≅ Limits.end_ (fubiniSwap S)`. -/
noncomputable def endSwapIso (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E) [HasEnd S] [HasEnd (fubiniSwap S)] :
    Limits.end_ S ≅ Limits.end_ (fubiniSwap S) where
  hom := Limits.end_.lift (F := fubiniSwap S) (fun p => Limits.end_.π S (p.2, p.1))
    (fun {p₁ p₂} fg => Limits.end_.condition S ((fg.2, fg.1) : (p₁.2, p₁.1) ⟶ (p₂.2, p₂.1)))
  inv := Limits.end_.lift (F := S) (fun p => Limits.end_.π (fubiniSwap S) (p.2, p.1))
    (fun {p₁ p₂} fg => Limits.end_.condition (fubiniSwap S)
      ((fg.2, fg.1) : (p₁.2, p₁.1) ⟶ (p₂.2, p₂.1)))
  hom_inv_id := Limits.end_.hom_ext fun p => by
    rw [Category.assoc, Limits.end_.lift_π, Limits.end_.lift_π, Category.id_comp]
  inv_hom_id := Limits.end_.hom_ext fun p => by
    rw [Category.assoc, Limits.end_.lift_π, Limits.end_.lift_π, Category.id_comp]

/-- Canonical isomorphism `Limits.end_ S ≅ iteratedEndC S`. -/
noncomputable def endProdIsoIteratedEndC (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E)
    [HasEnd S] [∀ d₁ d₂, HasEnd (fubiniSliceC S d₁ d₂)] [HasEnd (iteratedEndCFunctor S)] :
    Limits.end_ S ≅ iteratedEndC S :=
  have _ : HasEnd (fubiniSwap S) := hasEnd_fubiniSwap S
  endSwapIso S ≪≫ endProdIsoIteratedEndD (fubiniSwap S)

/-- Fubini theorem for ends: `∫_c ∫_d S(c, c, d, d) ≅ ∫_d ∫_c S(c, c, d, d)`. -/
@[nolint defsWithUnderscore]
noncomputable def fubini_iteratedEnd_iso (S : (C × D)ᵒᵖ ⥤ (C × D) ⥤ E)
    [HasEnd S]
    [∀ c₁ c₂, HasEnd (fubiniSliceD S c₁ c₂)] [HasEnd (iteratedEndDFunctor S)]
    [∀ d₁ d₂, HasEnd (fubiniSliceC S d₁ d₂)] [HasEnd (iteratedEndCFunctor S)] :
    iteratedEndD S ≅ iteratedEndC S :=
  (endProdIsoIteratedEndD S).symm ≪≫ endProdIsoIteratedEndC S

end Fubini

/-! ## Ninja Yoneda (Co/Yoneda) Reductions -/

section NinjaYoneda

universe w v u v₂ u₂
variable {C : Type u} [Category.{v} C] {D : Type u₂} [Category.{v₂} D]

/-- Coend bifunctor `(c₁, c₂) ↦ ULift (L c₁ ⟶ d) × F c₂` computing `(Lan_L F)(d)`. -/
@[expose] def kanCoendBifunctor (L : C ⥤ D) (F : C ⥤ Type (max w v₂ u)) (d : D) :
    Cᵒᵖ ⥤ C ⥤ Type (max w v₂ u) where
  obj c₁ :=
    { obj := fun c₂ => ULift.{max w v₂ u} (L.obj c₁.unop ⟶ d) × F.obj c₂
      map := fun {_ _} g => TypeCat.ofHom fun p => (p.1, F.map g p.2)
      map_id := fun _ => by ext ⟨_, _⟩ <;> simp
      map_comp := fun _ _ => by ext ⟨_, _⟩ <;> simp }
  map {c₁ c₁'} g :=
    { app := fun _ => TypeCat.ofHom fun p => (⟨L.map g.unop ≫ p.1.down⟩, p.2)
      naturality := fun _ _ _ => by ext ⟨_, _⟩ <;> rfl }
  map_id _ := by refine NatTrans.ext (funext fun _ => ?_); ext ⟨⟨_⟩, _⟩ <;> simp
  map_comp _ _ := by
    refine NatTrans.ext (funext fun _ => ?_); ext ⟨⟨_⟩, _⟩ <;> simp [Category.assoc]

/-- End bifunctor `(c₁, c₂) ↦ (ULift (d ⟶ L c₁) → F c₂)` computing `(Ran_L F)(d)`. -/
@[expose] def kanEndBifunctor (L : C ⥤ D) (F : C ⥤ Type (max w v₂ u)) (d : D) :
    Cᵒᵖ ⥤ C ⥤ Type (max w v₂ u) where
  obj c₁ :=
    { obj := fun c₂ => ULift.{max w v₂ u} (d ⟶ L.obj c₁.unop) → F.obj c₂
      map := fun {_ _} g => TypeCat.ofHom fun α f => F.map g (α f)
      map_id := fun _ => by ext α f; simp
      map_comp := fun _ _ => by ext α f; simp }
  map {c₁ c₁'} g :=
    { app := fun _ => TypeCat.ofHom fun α f => α ⟨f.down ≫ L.map g.unop⟩
      naturality := fun _ _ _ => by ext α f; rfl }
  map_id _ := by refine NatTrans.ext (funext fun _ => ?_); ext α ⟨f⟩; simp
  map_comp _ _ := by refine NatTrans.ext (funext fun _ => ?_); ext α ⟨f⟩; simp [Category.assoc]

/-- Bifunctor `(X, Y) ↦ (ULift (a ⟶ X) → F Y)` for the end ninja Yoneda lemma. -/
abbrev ninjaYonedaEndBifunctor (F : C ⥤ Type (max w v u)) (a : C) :
    Cᵒᵖ ⥤ C ⥤ Type (max w v u) := kanEndBifunctor.{w} (𝟭 C) F a

/-- Bifunctor `(X, Y) ↦ ULift (X ⟶ a) × F Y` for the coend (co-Yoneda) reduction. -/
abbrev ninjaYonedaCoendBifunctor (F : C ⥤ Type (max w v u)) (a : C) :
    Cᵒᵖ ⥤ C ⥤ Type (max w v u) := kanCoendBifunctor.{w} (𝟭 C) F a

/-- End ninja Yoneda reduction: `∫_c (Hom(a, c) → F c) ≅ F a`. -/
noncomputable def ninjaYonedaEndIso (F : C ⥤ Type (max w v u)) (a : C) :
    let _ : HasEnd (ninjaYonedaEndBifunctor.{w} F a) := hasEnd_types.{max w v} _
    Limits.end_ (ninjaYonedaEndBifunctor.{w} F a) ≅ F.obj a :=
  let _ : HasEnd (ninjaYonedaEndBifunctor.{w} F a) := hasEnd_types.{max w v} _
  { hom := TypeCat.ofHom fun x => Limits.end_.π (ninjaYonedaEndBifunctor.{w} F a) a x ⟨𝟙 a⟩
    inv := TypeCat.ofHom fun y => (endIsoTypesEnd.{max w v} (ninjaYonedaEndBifunctor.{w} F a)).inv
      ⟨fun _ f => F.map f.down y, fun {X Y} g => by
        funext ⟨f⟩; exact (congrArg (fun φ => φ y) (F.map_comp f g)).symm⟩
    hom_inv_id := Limits.end_.hom_ext fun c => by
      ext x; funext ⟨f⟩
      have h : F.map f (Limits.end_.π (ninjaYonedaEndBifunctor.{w} F a) a x ⟨𝟙 a⟩) =
          Limits.end_.π (ninjaYonedaEndBifunctor.{w} F a) c x ⟨𝟙 a ≫ f⟩ :=
        congrFun (congrArg (fun φ => φ x)
          (Limits.end_.condition (ninjaYonedaEndBifunctor.{w} F a) f)) ⟨𝟙 a⟩
      rw [Category.id_comp] at h
      exact (congrFun (endIsoTypesEnd_inv_π_apply.{max w v} (ninjaYonedaEndBifunctor.{w} F a) _ c)
        ⟨f⟩).trans h
    inv_hom_id := by
      ext y
      have h := congrFun (endIsoTypesEnd_inv_π_apply.{max w v} (ninjaYonedaEndBifunctor.{w} F a)
        ⟨fun _ f => F.map f.down y, fun {X Y} g => by
          funext ⟨f⟩; exact (congrArg (fun φ => φ y) (F.map_comp f g)).symm⟩ a) ⟨𝟙 a⟩
      exact h.trans (by simp) }

/-- Coend ninja Yoneda (co-Yoneda) reduction: `∫^c (Hom(c, a) × F c) ≅ F a`. -/
noncomputable def ninjaYonedaCoendIso (F : C ⥤ Type (max w v u)) (a : C) :
    let _ : HasCoend (ninjaYonedaCoendBifunctor.{w} F a) := hasCoend_types.{max w v} _
    Limits.coend (ninjaYonedaCoendBifunctor.{w} F a) ≅ F.obj a :=
  let _ : HasCoend (ninjaYonedaCoendBifunctor.{w} F a) := hasCoend_types.{max w v} _
  let fDesc : ∀ c : C, ((ninjaYonedaCoendBifunctor.{w} F a).obj (op c)).obj c ⟶ F.obj a :=
    fun _ => TypeCat.ofHom fun p => F.map p.1.down p.2
  have hfDesc : ∀ ⦃i j : C⦄ (g : i ⟶ j),
      ((ninjaYonedaCoendBifunctor.{w} F a).map g.op).app i ≫ fDesc i =
        ((ninjaYonedaCoendBifunctor.{w} F a).obj (op j)).map g ≫ fDesc j := fun {i j} g => by
    apply ConcreteCategory.hom_ext; intro ⟨⟨f⟩, y⟩
    exact congrArg (fun φ => φ y) (F.map_comp g f)
  { hom := Limits.coend.desc (F := ninjaYonedaCoendBifunctor.{w} F a) fDesc hfDesc
    inv := TypeCat.ofHom fun y => Limits.coend.ι (ninjaYonedaCoendBifunctor.{w} F a) a (⟨𝟙 a⟩, y)
    hom_inv_id := Limits.coend.hom_ext fun c => by
      rw [← Category.assoc, Limits.coend.ι_desc]; ext ⟨⟨f⟩, y⟩
      have h : Limits.coend.ι (ninjaYonedaCoendBifunctor.{w} F a) c (⟨f ≫ 𝟙 a⟩, y) =
          Limits.coend.ι (ninjaYonedaCoendBifunctor.{w} F a) a (⟨𝟙 a⟩, F.map f y) :=
        congrArg (fun φ => φ ((⟨𝟙 a⟩, y) : ULift (a ⟶ a) × F.obj c))
          (Limits.coend.condition (ninjaYonedaCoendBifunctor.{w} F a) f)
      rw [Category.comp_id] at h; exact h.symm
    inv_hom_id := by
      ext y
      have h : Limits.coend.desc (F := ninjaYonedaCoendBifunctor.{w} F a) fDesc hfDesc
          (Limits.coend.ι (ninjaYonedaCoendBifunctor.{w} F a) a (⟨𝟙 a⟩, y)) = F.map (𝟙 a) y :=
        congrArg (fun φ => φ ((⟨𝟙 a⟩, y) : ULift (a ⟶ a) × F.obj a))
          (Limits.coend.ι_desc (F := ninjaYonedaCoendBifunctor.{w} F a) fDesc hfDesc a)
      exact h.trans (by simp) }

/-- Combined ninja Yoneda theorem: both the end representation `∫_c (Hom(a, c) → F c) ≅ F a` and
the coend representation `∫^c (Hom(c, a) × F c) ≅ F a` hold canonically. -/
@[nolint defsWithUnderscore]
noncomputable def ninjaYoneda_end_coend_iso (F : C ⥤ Type (max w v u)) (a : C) :
    let _ : HasEnd (ninjaYonedaEndBifunctor.{w} F a) := hasEnd_types.{max w v} _
    let _ : HasCoend (ninjaYonedaCoendBifunctor.{w} F a) := hasCoend_types.{max w v} _
    (Limits.end_ (ninjaYonedaEndBifunctor.{w} F a) ≅ F.obj a) ×
      (Limits.coend (ninjaYonedaCoendBifunctor.{w} F a) ≅ F.obj a) :=
  (ninjaYonedaEndIso F a, ninjaYonedaCoendIso F a)

end NinjaYoneda

/-! ## Pointwise Kan Extension Formulas, Adjoint Preservation, and Fully Faithful Theorem -/

section PointwiseKanFormulas
section GeneralKan

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {H : Type u₃} [Category.{v₃} H] {H' : Type u₄} [Category.{v₄} H']

/-- Pointwise left Kan extension comma-category colimit formula
`(Lan_L F)(Y) ≅ colim ((L ↓ Y) ⟶ C ⟶ H)`. -/
noncomputable def pointwiseLeftKanIsoColimit (L : C ⥤ D) (F : C ⥤ H)
    [L.HasPointwiseLeftKanExtension F] (Y : D) :
    (L.pointwiseLeftKanExtension F).obj Y ≅ colimit (CostructuredArrow.proj L Y ⋙ F) :=
  (L.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F Y).isoColimit

/-- Pointwise right Kan extension comma-category limit formula
`(Ran_L F)(Y) ≅ lim ((Y ↓ L) ⟶ C ⟶ H)`. -/
noncomputable def pointwiseRightKanIsoLimit (L : C ⥤ D) (F : C ⥤ H)
    [L.HasPointwiseRightKanExtension F] (Y : D) :
    (L.pointwiseRightKanExtension F).obj Y ≅ limit (StructuredArrow.proj Y L ⋙ F) :=
  (L.pointwiseRightKanExtensionIsPointwiseRightKanExtension F Y).isoLimit

/-- Preservation of pointwise left Kan extensions by any left adjoint `G₁ ⊣ G₂`, together with
the canonical commutation isomorphism `Lan_L F ⋙ G₁ ≅ Lan_L (F ⋙ G₁)`. -/
theorem pointwiseLeftKan_preservedBy_leftAdjoint {G₁ : H ⥤ H'} {G₂ : H' ⥤ H} (adj : G₁ ⊣ G₂)
    (L : C ⥤ D) (F : C ⥤ H) [L.HasPointwiseLeftKanExtension F] :
    G₁.PreservesPointwiseLeftKanExtension F L ∧ G₁.PreservesLeftKanExtension F L ∧
      Nonempty (L.pointwiseLeftKanExtension F ⋙ G₁ ≅
        have _ : G₁.PreservesPointwiseLeftKanExtension F L := fun Y => by
          have _ : PreservesColimit (CostructuredArrow.proj L Y ⋙ F) G₁ :=
            (Adjunction.leftAdjoint_preservesColimits adj).preservesColimitsOfShape.preservesColimit
          exact Functor.preservesPointwiseLeftKanExtensionAtOfPreservesColimit G₁ F L Y
        L.pointwiseLeftKanExtension (F ⋙ G₁)) := by
  have _ : G₁.IsLeftAdjoint := adj.isLeftAdjoint
  have _ : G₁.PreservesPointwiseLeftKanExtension F L := fun Y => by
    have _ : PreservesColimit (CostructuredArrow.proj L Y ⋙ F) G₁ :=
      (Adjunction.leftAdjoint_preservesColimits adj).preservesColimitsOfShape.preservesColimit
    exact Functor.preservesPointwiseLeftKanExtensionAtOfPreservesColimit G₁ F L Y
  exact ⟨inferInstance, adj.preservesLeftKanExtension F L,
    ⟨Functor.pointwiseLeftKanExtensionCompIsoOfPreserves G₁ F L⟩⟩

/-- Dual preservation of pointwise right Kan extensions by any right adjoint `G₁ ⊣ G₂`. -/
theorem pointwiseRightKan_preservedBy_rightAdjoint {G₁ : H' ⥤ H} {G₂ : H ⥤ H'} (adj : G₁ ⊣ G₂)
    (L : C ⥤ D) (F : C ⥤ H) [L.HasPointwiseRightKanExtension F] :
    G₂.PreservesPointwiseRightKanExtension F L ∧ G₂.PreservesRightKanExtension F L ∧
      Nonempty (L.pointwiseRightKanExtension F ⋙ G₂ ≅
        have _ : G₂.PreservesPointwiseRightKanExtension F L := fun Y => by
          have _ : PreservesLimit (StructuredArrow.proj Y L ⋙ F) G₂ :=
            (Adjunction.rightAdjoint_preservesLimits adj).preservesLimitsOfShape.preservesLimit
          exact Functor.preservesPointwiseRightKanExtensionAtOfPreservesLimit G₂ F L Y
        L.pointwiseRightKanExtension (F ⋙ G₂)) := by
  have _ : G₂.IsRightAdjoint := adj.isRightAdjoint
  have _ : G₂.PreservesPointwiseRightKanExtension F L := fun Y => by
    have _ : PreservesLimit (StructuredArrow.proj Y L ⋙ F) G₂ :=
      (Adjunction.rightAdjoint_preservesLimits adj).preservesLimitsOfShape.preservesLimit
    exact Functor.preservesPointwiseRightKanExtensionAtOfPreservesLimit G₂ F L Y
  exact ⟨inferInstance, adj.preservesRightKanExtension F L,
    ⟨Functor.pointwiseRightKanExtensionCompIsoOfPreserves G₂ F L⟩⟩

/-- Mac Lane's theorem (left Kan extension): if `K` is fully faithful, `F ≅ K ⋙ Lan_K F`. -/
noncomputable def fullyFaithfulPointwiseLeftKanUnitIso (K : C ⥤ D) (F : C ⥤ H)
    [K.Full] [K.Faithful] [K.HasPointwiseLeftKanExtension F] :
    F ≅ K ⋙ K.pointwiseLeftKanExtension F :=
  have _ : IsIso (K.pointwiseLeftKanExtensionUnit F) :=
    (K.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F).isIso_hom
  asIso (K.pointwiseLeftKanExtensionUnit F)

/-- Mac Lane's theorem (right Kan extension): if `K` is fully faithful, `K ⋙ Ran_K F ≅ F`. -/
noncomputable def fullyFaithfulPointwiseRightKanCounitIso (K : C ⥤ D) (F : C ⥤ H)
    [K.Full] [K.Faithful] [K.HasPointwiseRightKanExtension F] :
    K ⋙ K.pointwiseRightKanExtension F ≅ F :=
  have _ : IsIso (K.pointwiseRightKanExtensionCounit F) :=
    (K.pointwiseRightKanExtensionIsPointwiseRightKanExtension F).isIso_hom
  asIso (K.pointwiseRightKanExtensionCounit F)

/-- Mac Lane's fully faithful Kan extension theorem: when `K` is fully faithful, both the pointwise
left Kan extension unit `F ⟶ K ⋙ Lan_K F` and the pointwise right Kan extension counit
`K ⋙ Ran_K F ⟶ F` are natural isomorphisms. -/
theorem fullyFaithful_kanExtension_counit_iso (K : C ⥤ D) (F : C ⥤ H) [K.Full] [K.Faithful]
    [K.HasPointwiseLeftKanExtension F] [K.HasPointwiseRightKanExtension F] :
    IsIso (K.pointwiseLeftKanExtensionUnit F) ∧ IsIso (K.pointwiseRightKanExtensionCounit F) :=
  ⟨(K.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F).isIso_hom,
   (K.pointwiseRightKanExtensionIsPointwiseRightKanExtension F).isIso_hom⟩

end GeneralKan

section TypeKanCoendEnd

universe w v₁ u₁ v₂ u₂
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- Coend formula for pointwise left Kan extensions in `Type`:
`(Lan_L F)(d) ≅ ∫^c (Hom(L c, d) × F c)`. -/
noncomputable def pointwiseLeftKanIsoCoend (L : C ⥤ D) (F : C ⥤ Type (max w v₂ u₁))
    [L.HasPointwiseLeftKanExtension F] (d : D) :
    let _ : HasCoend (kanCoendBifunctor.{w} L F d) := hasCoend_types.{max w v₂} _
    (L.pointwiseLeftKanExtension F).obj d ≅ Limits.coend (kanCoendBifunctor.{w} L F d) :=
  let _ : HasCoend (kanCoendBifunctor.{w} L F d) := hasCoend_types.{max w v₂} _
  let coc : Cocone (CostructuredArrow.proj L d ⋙ F) :=
    { pt := Limits.coend (kanCoendBifunctor.{w} L F d)
      ι := { app := fun g => TypeCat.ofHom fun x =>
               Limits.coend.ι (kanCoendBifunctor.{w} L F d) g.left (⟨g.hom⟩, x)
             naturality := fun {g₁ g₂} h => by
               ext x
               have hc : Limits.coend.ι (kanCoendBifunctor.{w} L F d) g₁.left
                   (⟨L.map h.left ≫ g₂.hom⟩, x) = Limits.coend.ι (kanCoendBifunctor.{w} L F d)
                   g₂.left (⟨g₂.hom⟩, F.map h.left x) :=
                 congrArg (fun φ => φ ((⟨g₂.hom⟩, x) : ULift (L.obj g₂.left ⟶ d) × F.obj g₁.left))
                   (Limits.coend.condition (kanCoendBifunctor.{w} L F d) h.left)
               rw [CostructuredArrow.w h] at hc; exact hc.symm } }
  let invF : ∀ c : C, ((kanCoendBifunctor.{w} L F d).obj (op c)).obj c ⟶
      colimit (CostructuredArrow.proj L d ⋙ F) := fun _ => TypeCat.ofHom fun p =>
    colimit.ι (CostructuredArrow.proj L d ⋙ F) (CostructuredArrow.mk p.1.down) p.2
  have hInv : ∀ ⦃c₁ c₂ : C⦄ (h : c₁ ⟶ c₂),
      ((kanCoendBifunctor.{w} L F d).map h.op).app c₁ ≫ invF c₁ =
        ((kanCoendBifunctor.{w} L F d).obj (op c₂)).map h ≫ invF c₂ := fun {c₁ c₂} h => by
    apply ConcreteCategory.hom_ext; intro ⟨⟨f⟩, x⟩
    exact (congrArg (fun φ => φ x) (colimit.w (CostructuredArrow.proj L d ⋙ F)
      (CostructuredArrow.homMk h (by simp : L.map h ≫ f = L.map h ≫ f) :
        CostructuredArrow.mk (L.map h ≫ f) ⟶ CostructuredArrow.mk f))).symm
  pointwiseLeftKanIsoColimit L F d ≪≫
    { hom := colimit.desc (CostructuredArrow.proj L d ⋙ F) coc
      inv := Limits.coend.desc (F := kanCoendBifunctor.{w} L F d) invF hInv
      hom_inv_id := colimit.hom_ext fun g => by
        rw [← Category.assoc, colimit.ι_desc]; ext x
        exact congrArg (fun φ => φ ((⟨g.hom⟩, x) : ULift (L.obj g.left ⟶ d) × F.obj g.left))
          (Limits.coend.ι_desc (F := kanCoendBifunctor.{w} L F d) invF hInv g.left)
      inv_hom_id := Limits.coend.hom_ext fun c => by
        rw [← Category.assoc, Limits.coend.ι_desc]; ext ⟨⟨f⟩, x⟩
        exact congrArg (fun φ => φ x) (colimit.ι_desc coc (CostructuredArrow.mk f)) }

/-- End formula for pointwise right Kan extensions in `Type`:
`(Ran_L F)(d) ≅ ∫_c (Hom(d, L c) → F c)`. -/
noncomputable def pointwiseRightKanIsoEnd (L : C ⥤ D) (F : C ⥤ Type (max w v₂ u₁))
    [L.HasPointwiseRightKanExtension F] (d : D) :
    let _ : HasEnd (kanEndBifunctor.{w} L F d) := hasEnd_types.{max w v₂} _
    (L.pointwiseRightKanExtension F).obj d ≅ Limits.end_ (kanEndBifunctor.{w} L F d) :=
  let _ : HasEnd (kanEndBifunctor.{w} L F d) := hasEnd_types.{max w v₂} _
  let homF : ∀ c : C, limit (StructuredArrow.proj d L ⋙ F) ⟶
      ((kanEndBifunctor.{w} L F d).obj (op c)).obj c := fun _ => TypeCat.ofHom fun x f =>
    limit.π (StructuredArrow.proj d L ⋙ F) (StructuredArrow.mk f.down) x
  have hHom : ∀ ⦃c₁ c₂ : C⦄ (h : c₁ ⟶ c₂),
      homF c₁ ≫ ((kanEndBifunctor.{w} L F d).obj (op c₁)).map h =
        homF c₂ ≫ ((kanEndBifunctor.{w} L F d).map h.op).app c₂ := fun {c₁ c₂} h => by
    apply ConcreteCategory.hom_ext; intro x; funext ⟨f⟩
    exact congrArg (fun φ => φ x) (limit.w (StructuredArrow.proj d L ⋙ F)
      (StructuredArrow.homMk h (by simp : f ≫ L.map h = f ≫ L.map h) :
        StructuredArrow.mk f ⟶ StructuredArrow.mk (f ≫ L.map h)))
  let con : Cone (StructuredArrow.proj d L ⋙ F) :=
    { pt := Limits.end_ (kanEndBifunctor.{w} L F d)
      π := { app := fun g => TypeCat.ofHom fun x =>
               Limits.end_.π (kanEndBifunctor.{w} L F d) g.right x ⟨g.hom⟩
             naturality := fun {g₁ g₂} h => by
               ext x
               have hc : F.map h.right (Limits.end_.π (kanEndBifunctor.{w} L F d) g₁.right x
                   ⟨g₁.hom⟩) = Limits.end_.π (kanEndBifunctor.{w} L F d) g₂.right x
                   ⟨g₁.hom ≫ L.map h.right⟩ :=
                 congrFun (congrArg (fun φ => φ x)
                   (Limits.end_.condition (kanEndBifunctor.{w} L F d) h.right)) ⟨g₁.hom⟩
               rw [StructuredArrow.w h] at hc; exact hc.symm } }
  pointwiseRightKanIsoLimit L F d ≪≫
    { hom := Limits.end_.lift (F := kanEndBifunctor.{w} L F d) homF hHom
      inv := limit.lift (StructuredArrow.proj d L ⋙ F) con
      hom_inv_id := limit.hom_ext fun g => by
        rw [Category.assoc, limit.lift_π]; ext x
        exact congrFun (congrArg (fun φ => φ x)
          (Limits.end_.lift_π (F := kanEndBifunctor.{w} L F d) homF hHom g.right)) ⟨g.hom⟩
      inv_hom_id := Limits.end_.hom_ext fun c => by
        rw [Category.assoc, Limits.end_.lift_π]; ext x; funext ⟨f⟩
        exact congrArg (fun φ => φ x) (limit.lift_π con (StructuredArrow.mk f)) }

end TypeKanCoendEnd
end PointwiseKanFormulas

/-! ## Limits, Colimits, and Adjunctions as Kan Extensions -/

section LimitsAndAdjunctionsAsKan

universe w v₁ u₁ v₂ u₂
variable {J : Type u₁} [Category.{v₁} J] {C : Type u₂} [Category.{v₂} C]

/-- Natural transformation `Functor.star J ⋙ Functor.fromPUnit c.pt ⟶ D` from a cone `c`. -/
@[expose] def coneStarNatTrans {D : J ⥤ C} (c : Cone D) :
    Functor.star.{w} J ⋙ Functor.fromPUnit.{w} c.pt ⟶ D where
  app j := c.π.app j
  naturality _ _ f := by simp

/-- Natural transformation `D ⟶ Functor.star J ⋙ Functor.fromPUnit c.pt` from a cocone `c`. -/
@[expose] def coconeStarNatTrans {D : J ⥤ C} (c : Cocone D) :
    D ⟶ Functor.star.{w} J ⋙ Functor.fromPUnit.{w} c.pt where
  app j := c.ι.app j
  naturality _ _ f := by simp

/-- Limits are right Kan extensions along `Functor.star J : J ⥤ Discrete PUnit`. -/
theorem isLimit_iff_isRightKanExtension_star {D : J ⥤ C} (c : Cone D) :
    Nonempty (IsLimit c) ↔
      (Functor.fromPUnit.{w} c.pt).IsRightKanExtension (coneStarNatTrans.{w} c) := by
  constructor
  · rintro ⟨hc⟩
    let mkCone (E : (Functor.star.{w} J).RightExtension D) : Cone D :=
      { pt := E.left.obj ⟨.unit⟩
        π := { app := fun j => E.hom.app j
               naturality := fun {i j} f => by
                 have h := E.hom.naturality f
                 have hid : E.left.map ((Functor.star.{w} J).map f) = 𝟙 _ := by
                   convert E.left.map_id ⟨.unit⟩
                 dsimp at h ⊢; rw [hid] at h; exact h } }
    refine Functor.IsRightKanExtension.mk ⟨IsTerminal.ofUniqueHom (fun E =>
      CostructuredArrow.homMk
        { app := fun _ => hc.lift (mkCone E)
          naturality := fun ⟨_⟩ ⟨_⟩ g => by rw [Subsingleton.elim g (𝟙 _)]; simp }
        (by ext j; exact hc.fac (mkCone E) j))
      (fun E m => by
        ext ⟨⟨⟩⟩; refine hc.hom_ext fun j => ?_
        have hm := congrArg (fun η => η.app j) (CostructuredArrow.w m)
        dsimp [coneStarNatTrans] at hm ⊢; exact hm.trans (hc.fac (mkCone E) j).symm)⟩
  · intro _; let F := Functor.fromPUnit.{w} c.pt
    refine ⟨IsLimit.mk (fun s => (F.liftOfIsRightKanExtension (coneStarNatTrans.{w} c)
        (Functor.fromPUnit.{w} s.pt) (coneStarNatTrans.{w} s)).app ⟨.unit⟩)
      (fun s j => congrArg (fun η => η.app j) (F.liftOfIsRightKanExtension_fac
        (coneStarNatTrans.{w} c) (Functor.fromPUnit.{w} s.pt) (coneStarNatTrans.{w} s)))
      (fun s m hm => congrArg (fun η => η.app ⟨.unit⟩) (F.hom_ext_of_isRightKanExtension
        (coneStarNatTrans.{w} c)
        { app := fun _ => m
          naturality := fun ⟨_⟩ ⟨_⟩ g => by rw [Subsingleton.elim g (𝟙 _)]; simp }
        (F.liftOfIsRightKanExtension (coneStarNatTrans.{w} c)
          (Functor.fromPUnit.{w} s.pt) (coneStarNatTrans.{w} s))
        (by rw [Functor.liftOfIsRightKanExtension_fac]; ext j; exact hm j)))⟩

/-- Colimits are left Kan extensions along `Functor.star J : J ⥤ Discrete PUnit`. -/
theorem isColimit_iff_isLeftKanExtension_star {D : J ⥤ C} (c : Cocone D) :
    Nonempty (IsColimit c) ↔
      (Functor.fromPUnit.{w} c.pt).IsLeftKanExtension (coconeStarNatTrans.{w} c) := by
  constructor
  · rintro ⟨hc⟩
    let mkCocone (E : (Functor.star.{w} J).LeftExtension D) : Cocone D :=
      { pt := E.right.obj ⟨.unit⟩
        ι := { app := fun j => E.hom.app j
               naturality := fun {i j} f => by
                 have h := E.hom.naturality f
                 have hid : E.right.map ((Functor.star.{w} J).map f) = 𝟙 _ := by
                   convert E.right.map_id ⟨.unit⟩
                 dsimp at h ⊢; rw [hid] at h; exact h } }
    refine Functor.IsLeftKanExtension.mk ⟨IsInitial.ofUniqueHom (fun E =>
      StructuredArrow.homMk
        { app := fun _ => hc.desc (mkCocone E)
          naturality := fun ⟨_⟩ ⟨_⟩ g => by rw [Subsingleton.elim g (𝟙 _)]; simp }
        (by ext j; exact hc.fac (mkCocone E) j))
      (fun E m => by
        ext ⟨⟨⟩⟩; refine hc.hom_ext fun j => ?_
        have hm := congrArg (fun η => η.app j) (StructuredArrow.w m)
        dsimp [coconeStarNatTrans] at hm ⊢; exact hm.trans (hc.fac (mkCocone E) j).symm)⟩
  · intro _; let F := Functor.fromPUnit.{w} c.pt
    refine ⟨IsColimit.mk (fun s => (F.descOfIsLeftKanExtension (coconeStarNatTrans.{w} c)
        (Functor.fromPUnit.{w} s.pt) (coconeStarNatTrans.{w} s)).app ⟨.unit⟩)
      (fun s j => congrArg (fun η => η.app j) (F.descOfIsLeftKanExtension_fac
        (coconeStarNatTrans.{w} c) (Functor.fromPUnit.{w} s.pt) (coconeStarNatTrans.{w} s)))
      (fun s m hm => congrArg (fun η => η.app ⟨.unit⟩) (F.hom_ext_of_isLeftKanExtension
        (coconeStarNatTrans.{w} c)
        ({ app := fun _ => m
           naturality := fun ⟨_⟩ ⟨_⟩ g => by rw [Subsingleton.elim g (𝟙 _)]; simp } :
          F ⟶ Functor.fromPUnit.{w} s.pt)
        (F.descOfIsLeftKanExtension (coconeStarNatTrans.{w} c)
          (Functor.fromPUnit.{w} s.pt) (coconeStarNatTrans.{w} s))
        (by rw [Functor.descOfIsLeftKanExtension_fac]; ext j; exact hm j)))⟩

/-- If `L ⊣ R`, then `R` is the (absolute) left Kan extension of `𝟭` along `L` with unit
`adj.unit`. -/
theorem adjunction_isLeftKanExtension {L : J ⥤ C} {R : C ⥤ J} (adj : L ⊣ R) :
    R.IsLeftKanExtension adj.unit :=
  Functor.IsLeftKanExtension.mk ⟨IsInitial.ofUniqueHom (fun E =>
    StructuredArrow.homMk
      { app := fun d => E.hom.app (R.obj d) ≫ E.right.map (adj.counit.app d)
        naturality := fun {d₁ d₂} f => by
          have hn := E.hom.naturality (R.map f); have hc := adj.counit.naturality f
          dsimp [whiskeringLeft] at hn hc ⊢
          rw [← Category.assoc, hn, Category.assoc, ← E.right.map_comp, hc,
            E.right.map_comp, Category.assoc] }
      (by
        ext c; have hn := E.hom.naturality (adj.unit.app c); dsimp [whiskeringLeft] at hn ⊢
        rw [← Category.assoc, hn, Category.assoc, ← E.right.map_comp,
          adj.left_triangle_components, E.right.map_id, Category.comp_id]))
    (fun E m => by
      ext d; have hm := congrArg (fun η => η.app (R.obj d)) (StructuredArrow.w m)
      have hmn := m.right.naturality (adj.counit.app d); dsimp [whiskeringLeft] at hm hmn ⊢
      rw [← hm, Category.assoc, ← hmn, ← Category.assoc, adj.right_triangle_components,
        Category.id_comp])⟩

/-- If `L ⊣ R`, then `L` is the (absolute) right Kan extension of `𝟭` along `R` with counit
`adj.counit`. -/
theorem adjunction_isRightKanExtension {L : J ⥤ C} {R : C ⥤ J} (adj : L ⊣ R) :
    L.IsRightKanExtension adj.counit :=
  Functor.IsRightKanExtension.mk ⟨IsTerminal.ofUniqueHom (fun E =>
    CostructuredArrow.homMk
      { app := fun c => E.left.map (adj.unit.app c) ≫ E.hom.app (L.obj c)
        naturality := fun {c₁ c₂} f => by
          have hn := E.hom.naturality (L.map f); have hu := adj.unit.naturality f
          dsimp [whiskeringLeft] at hn hu ⊢
          rw [Category.assoc, ← hn, ← Category.assoc, ← E.left.map_comp, hu,
            E.left.map_comp, Category.assoc] }
      (by
        ext d; have hn := E.hom.naturality (adj.counit.app d); dsimp [whiskeringLeft] at hn ⊢
        rw [Category.assoc, ← hn, ← Category.assoc, ← E.left.map_comp,
          adj.right_triangle_components, E.left.map_id, Category.id_comp]))
    (fun E m => by
      ext c; have hm := congrArg (fun η => η.app (L.obj c)) (CostructuredArrow.w m)
      have hmn := m.left.naturality (adj.unit.app c); dsimp [whiskeringLeft] at hm hmn ⊢
      rw [← hm, ← Category.assoc, hmn, Category.assoc, adj.left_triangle_components,
        Category.comp_id])⟩

/-- Converse (Mac Lane): if `R` is a left Kan extension of `𝟭` along `L` with unit `η` and `L`
preserves this left Kan extension, then `L ⊣ R`. -/
noncomputable def adjunctionOfIsLeftKanExtensionPreserved {L : J ⥤ C} {R : C ⥤ J}
    (η : 𝟭 J ⟶ L ⋙ R) [R.IsLeftKanExtension η] [L.PreservesLeftKanExtension (𝟭 J) L] : L ⊣ R :=
  let α : 𝟭 J ⋙ L ⟶ L ⋙ (R ⋙ L) := whiskerRight η L ≫ (Functor.associator L R L).hom
  have _ : (R ⋙ L).IsLeftKanExtension α := Functor.PreservesLeftKanExtension.preserves (G := L) R η
  let ε : R ⋙ L ⟶ 𝟭 C :=
    (R ⋙ L).descOfIsLeftKanExtension α (𝟭 C) (L.leftUnitor.hom ≫ L.rightUnitor.inv)
  Adjunction.mkOfUnitCounit
    { unit := η, counit := ε
      left_triangle := by
        ext c; simpa [α, ε] using congrArg (fun τ => τ.app c)
          ((R ⋙ L).descOfIsLeftKanExtension_fac α (𝟭 C) (L.leftUnitor.hom ≫ L.rightUnitor.inv))
      right_triangle := by
        let f : R ⟶ R :=
          { app := fun d => η.app (R.obj d) ≫ R.map (ε.app d)
            naturality := fun {d₁ d₂} g => by
              have hη := η.naturality (R.map g); have hε := ε.naturality g; dsimp at hη hε ⊢
              rw [← Category.assoc, hη, Category.assoc, ← R.map_comp, hε,
                R.map_comp, Category.assoc] }
        have hEq : f = 𝟙 R := R.hom_ext_of_isLeftKanExtension η f (𝟙 R) (by
          ext c; have hη := η.naturality (η.app c)
          have htri := congrArg (fun τ => τ.app c)
            ((R ⋙ L).descOfIsLeftKanExtension_fac α (𝟭 C) (L.leftUnitor.hom ≫ L.rightUnitor.inv))
          dsimp [f, α, ε] at hη htri ⊢; rw [Category.id_comp, Category.comp_id] at htri
          rw [← Category.assoc, hη, Category.assoc, ← R.map_comp, htri, R.map_id])
        ext d; simpa [f] using congrArg (fun τ => τ.app d) hEq }

end LimitsAndAdjunctionsAsKan

/-! ## Codensity Monads and Adjunction Recovery -/

section CodensityMonad
universe v₁ u₁ v₂ u₂
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- The codensity monad `T^G = Ran_G G` associated to any functor `G : C ⥤ D` admitting a right Kan
extension along itself. -/
noncomputable def codensityMonad (G : C ⥤ D) [G.HasRightKanExtension G] : Monad D :=
  let T := G.rightKanExtension G
  let ε := G.rightKanExtensionCounit G
  let η : 𝟭 D ⟶ T := T.liftOfIsRightKanExtension ε (𝟭 D) G.rightUnitor.hom
  let μ : T ⋙ T ⟶ T := T.liftOfIsRightKanExtension ε (T ⋙ T)
    ((Functor.associator G T T).inv ≫ whiskerRight ε T ≫ ε)
  have hη : ∀ c, η.app (G.obj c) ≫ ε.app c = 𝟙 (G.obj c) := fun c => by
    have h := congrArg (fun τ => τ.app c)
      (T.liftOfIsRightKanExtension_fac ε (𝟭 D) G.rightUnitor.hom)
    dsimp [η] at h ⊢; exact h
  have hμ : ∀ c, μ.app (G.obj c) ≫ ε.app c = T.map (ε.app c) ≫ ε.app c := fun c => by
    have h := congrArg (fun τ => τ.app c) (T.liftOfIsRightKanExtension_fac ε (T ⋙ T)
      ((Functor.associator G T T).inv ≫ whiskerRight ε T ≫ ε))
    dsimp [μ] at h ⊢; rw [Category.id_comp] at h; exact h
  { toFunctor := T, η := η, μ := μ
    assoc := fun X => by
      have h : whiskerLeft T μ ≫ μ = (Functor.associator T T T).inv ≫ whiskerRight μ T ≫ μ :=
        T.hom_ext_of_isRightKanExtension ε _ _ (by
          ext c; have hnat := μ.naturality (ε.app c); have hμc := hμ c
          dsimp only [whiskerLeft_app, whiskerRight_app, NatTrans.comp_app,
            Functor.associator, Functor.comp_obj, Functor.comp_map, T] at hnat hμc ⊢
          rw [Category.id_comp, Category.assoc, hμc, ← Category.assoc, ← hnat, Category.assoc,
            hμc, Category.assoc, hμc, ← (G.rightKanExtension G).map_comp_assoc, ← hμc,
            (G.rightKanExtension G).map_comp, Category.assoc, hμc])
      simpa using (congrArg (fun τ => τ.app X) h).symm
    left_unit := fun X => by
      have h : whiskerLeft T η ≫ μ = 𝟙 T :=
        T.hom_ext_of_isRightKanExtension ε _ _ (by
          ext c; have hnat := η.naturality (ε.app c)
          dsimp only [whiskerLeft_app, NatTrans.comp_app, NatTrans.id_app,
            Functor.comp_obj, Functor.id_obj, Functor.id_map, T] at hnat ⊢
          rw [Category.assoc, hμ c, ← Category.assoc, ← hnat, Category.assoc, hη c,
            Category.comp_id, Category.id_comp])
      simpa using congrArg (fun τ => τ.app X) h
    right_unit := fun X => by
      have h : whiskerRight η T ≫ μ = 𝟙 T :=
        T.hom_ext_of_isRightKanExtension ε _ _ (by
          ext c; dsimp only [whiskerLeft_app, whiskerRight_app, NatTrans.comp_app,
            NatTrans.id_app, Functor.comp_obj, T]
          rw [Category.assoc, hμ c, ← (G.rightKanExtension G).map_comp_assoc, hη c]; simp)
      simpa using congrArg (fun τ => τ.app X) h }

/-- For an adjunction `F ⊣ U`, the monad functor `F ⋙ U` is a right Kan extension of `U` along `U`
with counit `c ↦ U.map (adj.counit.app c)`. -/
theorem adjunction_toMonad_isRightKanExtension {F : D ⥤ C} {U : C ⥤ D} (adj : F ⊣ U) :
    (F ⋙ U).IsRightKanExtension
      ((Functor.associator U F U).inv ≫ whiskerRight adj.counit U ≫ U.leftUnitor.hom) :=
  Functor.IsRightKanExtension.mk ⟨IsTerminal.ofUniqueHom (fun E =>
    CostructuredArrow.homMk
      { app := fun d => E.left.map (adj.unit.app d) ≫ E.hom.app (F.obj d)
        naturality := fun {d₁ d₂} g => by
          have hn := E.hom.naturality (F.map g); have hu := adj.unit.naturality g
          dsimp [whiskeringLeft] at hn hu ⊢
          rw [Category.assoc, ← hn, ← Category.assoc, ← E.left.map_comp, hu,
            E.left.map_comp, Category.assoc] }
      (by
        ext c; have hn := E.hom.naturality (adj.counit.app c); dsimp [whiskeringLeft] at hn ⊢
        rw [Category.id_comp, Category.comp_id, Category.assoc, ← hn, ← Category.assoc,
          ← E.left.map_comp, adj.right_triangle_components, E.left.map_id, Category.id_comp]))
    (fun E m => by
      ext d; have hm := congrArg (fun τ => τ.app (F.obj d)) (CostructuredArrow.w m)
      have hmn := m.left.naturality (adj.unit.app d)
      dsimp [whiskeringLeft] at hm hmn ⊢; rw [Category.id_comp, Category.comp_id] at hm
      rw [← Category.comp_id (m.left.app d)]; change m.left.app d ≫ 𝟙 (U.obj (F.obj d)) = _
      rw [← U.map_id, ← adj.left_triangle_components d, U.map_comp, ← Category.assoc, ← hmn,
        Category.assoc, hm])⟩

/-- Every right adjoint `U` admits a right Kan extension along itself (hence a codensity monad). -/
theorem hasRightKanExtension_self_of_adjunction {F : D ⥤ C} {U : C ⥤ D} (adj : F ⊣ U) :
    U.HasRightKanExtension U :=
  have _ := adjunction_toMonad_isRightKanExtension adj
  Functor.HasRightKanExtension.mk (F ⋙ U)
    ((Functor.associator U F U).inv ≫ whiskerRight adj.counit U ≫ U.leftUnitor.hom)

/-- Codensity monad adjunction recovery: for any adjunction `F ⊣ U`, the codensity monad
`T^U = Ran_U U` is canonically isomorphic as a monad to `adj.toMonad = U ∘ F`. -/
@[nolint defsWithUnderscore]
noncomputable def codensityMonad_adjunction_recovery {F : D ⥤ C} {U : C ⥤ D} (adj : F ⊣ U)
    [U.HasRightKanExtension U] : codensityMonad U ≅ adj.toMonad :=
  let T := U.rightKanExtension U; let ε := U.rightKanExtensionCounit U
  let α : U ⋙ (F ⋙ U) ⟶ U :=
    (Functor.associator U F U).inv ≫ whiskerRight adj.counit U ≫ U.leftUnitor.hom
  have _ : (F ⋙ U).IsRightKanExtension α := adjunction_toMonad_isRightKanExtension adj
  let e : T ≅ F ⋙ U := Functor.rightKanExtensionUnique T ε (F ⋙ U) α
  have he : ∀ c, e.hom.app (U.obj c) ≫ U.map (adj.counit.app c) = ε.app c := fun c => by
    have h : whiskerLeft U e.hom ≫ α = ε := by
      dsimp only [e]; rw [Functor.rightKanExtensionUnique_hom]
      exact (F ⋙ U).liftOfIsRightKanExtension_fac α T ε
    simpa [α] using congrArg (fun τ => τ.app c) h
  MonadIso.mk e
    (fun X => by
      let ηT : 𝟭 D ⟶ T := T.liftOfIsRightKanExtension ε (𝟭 D) U.rightUnitor.hom
      have h : ηT ≫ e.hom = adj.unit := (F ⋙ U).hom_ext_of_isRightKanExtension α _ _ (by
        ext c; have hη := congrArg (fun τ => τ.app c)
          (T.liftOfIsRightKanExtension_fac ε (𝟭 D) U.rightUnitor.hom)
        dsimp [ηT, α, T, ε] at hη ⊢
        rw [Category.id_comp, Category.comp_id, Category.assoc, he c, hη,
          adj.right_triangle_components])
      exact congrArg (fun τ => τ.app X) h)
    (fun X => by
      let μT : T ⋙ T ⟶ T := T.liftOfIsRightKanExtension ε (T ⋙ T)
        ((Functor.associator U T T).inv ≫ whiskerRight ε T ≫ ε)
      let μM : (F ⋙ U) ⋙ (F ⋙ U) ⟶ F ⋙ U :=
        { app := fun Y => U.map (adj.counit.app (F.obj Y))
          naturality := fun {Y₁ Y₂} f => by
            have hc := adj.counit.naturality (F.map f); dsimp at hc ⊢
            rw [← U.map_comp, ← U.map_comp, hc] }
      have h : μT ≫ e.hom = (whiskerRight e.hom T ≫ whiskerLeft (F ⋙ U) e.hom) ≫ μM :=
        (F ⋙ U).hom_ext_of_isRightKanExtension α _ _ (by
          ext c
          have hμ : μT.app (U.obj c) ≫ ε.app c = T.map (ε.app c) ≫ ε.app c := by
            have h' := congrArg (fun τ => τ.app c) (T.liftOfIsRightKanExtension_fac ε (T ⋙ T)
              ((Functor.associator U T T).inv ≫ whiskerRight ε T ≫ ε))
            dsimp [μT, T, ε] at h' ⊢; rw [Category.id_comp] at h'; exact h'
          have hnat := e.hom.naturality (U.map (adj.counit.app c))
          have hcn := adj.counit.naturality (adj.counit.app c)
          dsimp only [whiskerLeft_app, whiskerRight_app, NatTrans.comp_app, Functor.comp_obj,
            Functor.comp_map, Functor.id_obj, Functor.id_map, μM, α, Functor.associator,
            Functor.leftUnitor] at hnat hcn ⊢
          simp only [Category.id_comp, Category.comp_id]
          rw [Category.assoc, he c, hμ, ← he c, T.map_comp, Category.assoc, Category.assoc,
            reassoc_of% hnat, ← U.map_comp, hcn, U.map_comp]; simp only [Category.assoc])
      exact congrArg (fun τ => τ.app X) h)

end CodensityMonad

/-! ## Non-Vacuity Witnesses -/

section Witnesses

/-- Non-degenerate witness instantiating ends, coends, ninja Yoneda, and codensity monad recovery
for the adjunction `(- × Bool) ⊣ (Bool → -)` on `Type 0` and a functor on `Discrete Bool`. -/
theorem witness_endsCoends_and_codensity :
    let L : Type 0 ⥤ Type 0 :=
      { obj := fun X => X × Bool, map := fun f => TypeCat.ofHom fun p => (f p.1, p.2)
        map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
    let R : Type 0 ⥤ Type 0 :=
      { obj := fun Y => Bool → Y, map := fun g => TypeCat.ofHom fun h b => g (h b)
        map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
    let F : Discrete Bool ⥤ Type 0 := Discrete.functor fun b => if b then Bool else Nat
    ∃ (adj : L ⊣ R),
      Nonempty (let _ := hasRightKanExtension_self_of_adjunction adj;
        codensityMonad R ≅ adj.toMonad) ∧
      Nonempty (let _ := hasEnd_types.{0} (homNatTransBifunctor F F);
        ULift.{0} (F ⟶ F) ≅ Limits.end_ (homNatTransBifunctor F F)) ∧
      Nonempty (let _ := hasEnd_types.{0} (ninjaYonedaEndBifunctor F ⟨true⟩);
        Limits.end_ (ninjaYonedaEndBifunctor F ⟨true⟩) ≅ F.obj ⟨true⟩) := by
  intro L R F
  let adj : L ⊣ R := Adjunction.mkOfUnitCounit
    { unit := { app := fun _ => TypeCat.ofHom fun x b => (x, b) }
      counit := { app := fun _ => TypeCat.ofHom fun p => p.1 p.2 } }
  have _ : R.HasRightKanExtension R := hasRightKanExtension_self_of_adjunction adj
  exact ⟨adj, ⟨codensityMonad_adjunction_recovery adj⟩, ⟨endNatTrans_iso F F⟩,
    ⟨ninjaYonedaEndIso F ⟨true⟩⟩⟩

end Witnesses

end CategoryTheory.PointwiseKan
