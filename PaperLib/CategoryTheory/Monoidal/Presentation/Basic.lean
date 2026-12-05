module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.CategoryTheory.Category.Basic

/-!
# Small `ℕ`-Object Categories, Strict Tensor Categories, and Presentations

Formalizes small categories over `ℕ` (`NatCat`), strict tensor categories (`StrictNatTensorCat`),
morphisms and equivalences, congruences and quotients, free categories (`FreeNatCat`), free strict
tensor categories (`FreeStrictTensorCat`), and presentations.

## Main declarations
- `PaperLib.CategoryTheory.NatCat`, `PaperLib.CategoryTheory.NatCat.NatCatObj`,
  `PaperLib.CategoryTheory.NatCat.EndMonoid`, `PaperLib.CategoryTheory.StrictNatTensorCat`,
  `PaperLib.CategoryTheory.StrictNatTensorCat.WithTensor`
- `PaperLib.CategoryTheory.NatCatHom`, `PaperLib.CategoryTheory.NatCatEquiv`,
  `PaperLib.CategoryTheory.StrictNatTensorHom`, `PaperLib.CategoryTheory.StrictNatTensorEquiv`
- `PaperLib.CategoryTheory.IsNatCatCon`, `PaperLib.CategoryTheory.natCatConGen`,
  `PaperLib.CategoryTheory.NatCatQuotient`, `PaperLib.CategoryTheory.IsStrictNatTensorCon`,
  `PaperLib.CategoryTheory.tensorConGen`, `PaperLib.CategoryTheory.StrictNatTensorQuotient`,
  `PaperLib.CategoryTheory.DiagBoolCat`
- `PaperLib.CategoryTheory.FreeNatCat`, `PaperLib.CategoryTheory.HasNatCatPresentation`,
  `PaperLib.CategoryTheory.FreeStrictTensorCat`, `PaperLib.CategoryTheory.HasTensorCatPresentation`
-/

public section
universe u v w
namespace PaperLib.CategoryTheory
open _root_.CategoryTheory

/-- A small category with object set `ℕ`, identified with morphisms, composed left-to-right. -/
class NatCat (C : Type u) where
  /-- Source object `dom a : ℕ` of a morphism `a`. -/
  dom : C → ℕ
  /-- Target object `cod a : ℕ` of a morphism `a`. -/
  cod : C → ℕ
  /-- Identity morphism `idMor n : n → n` at object `n`. -/
  idMor : ℕ → C
  /-- Left-to-right composition `a ∘ b` defined when `cod a = dom b`. -/
  comp : ∀ (a b : C), cod a = dom b → C
  dom_idMor (n : ℕ) : dom (idMor n) = n
  cod_idMor (n : ℕ) : cod (idMor n) = n
  dom_comp {a b : C} (h : cod a = dom b) : dom (comp a b h) = dom a
  cod_comp {a b : C} (h : cod a = dom b) : cod (comp a b h) = cod b
  idMor_comp (a : C) : comp (idMor (dom a)) a (cod_idMor (dom a)) = a
  comp_idMor (a : C) : comp a (idMor (cod a)) (dom_idMor (cod a)).symm = a
  comp_assoc {a b c : C} (hab : cod a = dom b) (hbc : cod b = dom c) :
    comp (comp a b hab) c ((cod_comp hab).trans hbc) =
      comp a (comp b c hbc) (hab.trans (dom_comp hbc).symm)
attribute [simp, grind =] NatCat.dom_idMor NatCat.cod_idMor NatCat.dom_comp NatCat.cod_comp
  NatCat.idMor_comp NatCat.comp_idMor
namespace NatCat
/-- Wrapper for objects of a `NatCat` to equip it with a `CategoryTheory.Category` instance. -/
@[ext] structure NatCatObj (C : Type u) : Type where
  /-- Underlying natural-number object. -/
  as : ℕ
  deriving Inhabited

/-- The endomorphism monoid of `n : ℕ` in a `NatCat` under left-to-right composition. -/
@[expose] def EndMonoid (C : Type u) [NatCat C] (n : ℕ) : Type u :=
  { a : C // dom a = n ∧ cod a = n }
section
variable {C : Type u} [NatCat C]
theorem comp_congr {a a' b b' : C} (ha : a = a') (hb : b = b') (h : cod a = dom b)
    (h' : cod a' = dom b') : comp a b h = comp a' b' h' := by subst ha hb; rfl

instance : Category (NatCatObj C) where
  Hom m n := { a : C // dom a = m.as ∧ cod a = n.as }
  id m := ⟨idMor m.as, dom_idMor m.as, cod_idMor m.as⟩
  comp f g := ⟨comp f.1 g.1 (f.2.2.trans g.2.1.symm),
    (dom_comp _).trans f.2.1, (cod_comp _).trans g.2.2⟩
  id_comp f := Subtype.ext <| (comp_congr (congrArg idMor f.2.1.symm) rfl _ _).trans (idMor_comp _)
  comp_id f := Subtype.ext <| (comp_congr rfl (congrArg idMor f.2.2.symm) _ _).trans (comp_idMor _)
  assoc _ _ _ := Subtype.ext (comp_assoc _ _)

@[ext] theorem EndMonoid.ext {n : ℕ} {a b : EndMonoid C n} (h : a.1 = b.1) : a = b := Subtype.ext h

instance (n : ℕ) : Monoid (EndMonoid C n) where
  one := ⟨idMor n, dom_idMor n, cod_idMor n⟩
  mul a b := ⟨comp a.1 b.1 (a.2.2.trans b.2.1.symm),
    (dom_comp _).trans a.2.1, (cod_comp _).trans b.2.2⟩
  one_mul a := EndMonoid.ext <|
    (comp_congr (congrArg idMor a.2.1.symm) rfl _ _).trans (idMor_comp _)
  mul_one a := EndMonoid.ext <|
    (comp_congr rfl (congrArg idMor a.2.2.symm) _ _).trans (comp_idMor _)
  mul_assoc _ _ _ := EndMonoid.ext (comp_assoc _ _)

@[simp] theorem EndMonoid.coe_one (n : ℕ) : (1 : EndMonoid C n).1 = idMor n := rfl

@[simp] theorem EndMonoid.coe_mul {n : ℕ} (a b : EndMonoid C n) :
    (a * b : EndMonoid C n).1 = comp a.1 b.1 (a.2.2.trans b.2.1.symm) := rfl

@[simp] theorem EndMonoid.dom_coe {n : ℕ} (a : EndMonoid C n) : dom a.1 = n := a.2.1

@[simp] theorem EndMonoid.cod_coe {n : ℕ} (a : EndMonoid C n) : cod a.1 = n := a.2.2
end
end NatCat
/-- A strict tensor category over `ℕ`: a `NatCat` with an associative `tensor` of unit `idMor 0`. -/
class StrictNatTensorCat (C : Type u) extends NatCat C where
  /-- Horizontal tensor product `a ⊕ b` on morphisms. -/
  tensor : C → C → C
  tensor_assoc (a b c : C) : tensor (tensor a b) c = tensor a (tensor b c)
  idMor_zero_tensor (a : C) : tensor (idMor 0) a = a
  tensor_idMor_zero (a : C) : tensor a (idMor 0) = a
  dom_tensor (a b : C) : dom (tensor a b) = dom a + dom b
  cod_tensor (a b : C) : cod (tensor a b) = cod a + cod b
  idMor_tensor_idMor (m n : ℕ) : tensor (idMor m) (idMor n) = idMor (m + n)
  tensor_comp {a b c d : C} (hab : cod a = dom b) (hcd : cod c = dom d) :
    tensor (comp a b hab) (comp c d hcd) =
      comp (tensor a c) (tensor b d) (by rw [cod_tensor, dom_tensor, hab, hcd])
attribute [simp, grind =] StrictNatTensorCat.idMor_zero_tensor StrictNatTensorCat.tensor_idMor_zero
  StrictNatTensorCat.dom_tensor StrictNatTensorCat.cod_tensor StrictNatTensorCat.idMor_tensor_idMor
namespace StrictNatTensorCat
/-- Wrapper equipping a `StrictNatTensorCat` with its monoid structure under `tensor`. -/
@[ext] structure WithTensor (C : Type u) : Type u where
  /-- Underlying morphism of `C`. -/
  val : C
section
variable {C : Type u} [StrictNatTensorCat C]
instance : Monoid (WithTensor C) where
  one := ⟨NatCat.idMor 0⟩; mul a b := ⟨tensor a.val b.val⟩
  one_mul a := WithTensor.ext (idMor_zero_tensor a.val)
  mul_one a := WithTensor.ext (tensor_idMor_zero a.val)
  mul_assoc a b c := WithTensor.ext (tensor_assoc a.val b.val c.val)

@[simp] theorem WithTensor.val_one : (1 : WithTensor C).val = NatCat.idMor 0 := rfl

@[simp] theorem WithTensor.val_mul (a b : WithTensor C) : (a * b).val = tensor a.val b.val := rfl

/-- Whenever `cod a = 0` and `dom b = 0`, `tensor a b` coincides with `comp a b`. -/
theorem tensor_eq_comp_of_cod_zero_dom_zero {a b : C}
    (hcod : NatCat.cod a = 0) (hdom : NatCat.dom b = 0) :
    tensor a b = NatCat.comp a b (hcod.trans hdom.symm) := by
  have ha : NatCat.comp a (NatCat.idMor 0) (hcod.trans (NatCat.dom_idMor 0).symm) = a :=
    (NatCat.comp_congr rfl (congrArg NatCat.idMor hcod.symm) _ _).trans (NatCat.comp_idMor a)
  have hb : NatCat.comp (NatCat.idMor 0) b ((NatCat.cod_idMor 0).trans hdom.symm) = b :=
    (NatCat.comp_congr (congrArg NatCat.idMor hdom.symm) rfl _ _).trans (NatCat.idMor_comp b)
  exact (congrArg₂ tensor ha.symm hb.symm).trans ((tensor_comp _ _).trans
    (NatCat.comp_congr (tensor_idMor_zero a) (idMor_zero_tensor b) _ _))
end
end StrictNatTensorCat
/-- An identity-on-objects functor between `NatCat`s. -/
structure NatCatHom (C : Type u) (D : Type v) [NatCat C] [NatCat D] : Type max u v where
  /-- Underlying morphism map `C → D`. -/
  toFun : C → D
  map_dom' (a : C) : NatCat.dom (toFun a) = NatCat.dom a
  map_cod' (a : C) : NatCat.cod (toFun a) = NatCat.cod a
  map_idMor' (n : ℕ) : toFun (NatCat.idMor n) = NatCat.idMor n
  map_comp' {a b : C} (h : NatCat.cod a = NatCat.dom b) :
    toFun (NatCat.comp a b h) = NatCat.comp (toFun a) (toFun b) (by rw [map_cod', map_dom', h])
namespace NatCatHom
/-- Identity `NatCatHom` on `C`. -/
@[expose] def id (C : Type u) [NatCat C] : NatCatHom C C :=
  ⟨fun a ↦ a, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
section
variable {C : Type u} {D : Type v} {E : Type w} [NatCat C] [NatCat D] [NatCat E]
instance : FunLike (NatCatHom C D) C D :=
  ⟨toFun, fun f g h ↦ by cases f; cases g; congr⟩

@[ext] theorem ext {f g : NatCatHom C D} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem map_dom (f : NatCatHom C D) (a : C) : NatCat.dom (f a) = NatCat.dom a :=
  f.map_dom' a

@[simp, grind =] theorem map_cod (f : NatCatHom C D) (a : C) : NatCat.cod (f a) = NatCat.cod a :=
  f.map_cod' a

@[simp, grind =] theorem map_idMor (f : NatCatHom C D) (n : ℕ) :
    f (NatCat.idMor n) = NatCat.idMor n := f.map_idMor' n

@[simp, grind =] theorem map_comp (f : NatCatHom C D) {a b : C} (h : NatCat.cod a = NatCat.dom b) :
    f (NatCat.comp a b h) = NatCat.comp (f a) (f b) (by rw [f.map_cod, f.map_dom, h]) :=
  f.map_comp' h

@[simp, grind =] theorem id_apply (a : C) : id C a = a := rfl

/-- Composition of `NatCatHom`s. -/
@[expose] def comp (g : NatCatHom D E) (f : NatCatHom C D) : NatCatHom C E :=
  ⟨fun a ↦ g (f a), fun a ↦ (g.map_dom _).trans (f.map_dom a),
    fun a ↦ (g.map_cod _).trans (f.map_cod a),
    fun n ↦ (congrArg g (f.map_idMor n)).trans (g.map_idMor n),
    fun h ↦ (congrArg g (f.map_comp h)).trans (g.map_comp _)⟩

@[simp, grind =] theorem comp_apply (g : NatCatHom D E) (f : NatCatHom C D) (a : C) :
    g.comp f a = g (f a) := rfl

/-- Induced monoid homomorphism on endomorphism monoids at `n`. -/
@[expose] def toEndMonoidHom (f : NatCatHom C D) (n : ℕ) :
    NatCat.EndMonoid C n →* NatCat.EndMonoid D n :=
  ⟨⟨fun a ↦ ⟨f a.1, by simp [a.2.1], by simp [a.2.2]⟩, NatCat.EndMonoid.ext (f.map_idMor n)⟩,
    fun _ _ ↦ NatCat.EndMonoid.ext (f.map_comp _)⟩

@[simp] theorem toEndMonoidHom_apply (f : NatCatHom C D) (n : ℕ) (a : NatCat.EndMonoid C n) :
    (f.toEndMonoidHom n a).1 = f a.1 := rfl
end
end NatCatHom
/-- An identity-on-objects isomorphism between `NatCat`s. -/
structure NatCatEquiv (C : Type u) (D : Type v) [NatCat C] [NatCat D] : Type max u v where
  /-- Forward category functor `C → D`. -/
  toNatCatHom : NatCatHom C D
  /-- Inverse morphism map `D → C`. -/
  invFun : D → C
  left_inv : ∀ a : C, invFun (toNatCatHom a) = a
  right_inv : ∀ b : D, toNatCatHom (invFun b) = b
namespace NatCatEquiv
/-- Identity `NatCatEquiv` on `C`. -/
@[expose] def refl (C : Type u) [NatCat C] : NatCatEquiv C C :=
  ⟨NatCatHom.id C, fun a ↦ a, fun _ ↦ rfl, fun _ ↦ rfl⟩
section
variable {C : Type u} {D : Type v} {E : Type w} [NatCat C] [NatCat D] [NatCat E]
instance : EquivLike (NatCatEquiv C D) C D :=
  ⟨fun f ↦ f.toNatCatHom, invFun, left_inv, right_inv, fun f g h1 h2 ↦ by
    cases f; cases g; simp only [mk.injEq]; exact ⟨NatCatHom.ext (congrFun h1), h2⟩⟩

@[ext] theorem ext {f g : NatCatEquiv C D} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

@[simp] theorem coe_invFun (e : NatCatEquiv C D) (b : D) : e (e.invFun b) = b := e.right_inv b

@[simp] theorem invFun_coe (e : NatCatEquiv C D) (a : C) : e.invFun (e a) = a := e.left_inv a

@[simp, grind =] theorem map_dom (e : NatCatEquiv C D) (a : C) : NatCat.dom (e a) = NatCat.dom a :=
  e.toNatCatHom.map_dom a

@[simp, grind =] theorem map_cod (e : NatCatEquiv C D) (a : C) : NatCat.cod (e a) = NatCat.cod a :=
  e.toNatCatHom.map_cod a

@[simp, grind =] theorem map_idMor (e : NatCatEquiv C D) (n : ℕ) :
    e (NatCat.idMor n) = NatCat.idMor n := e.toNatCatHom.map_idMor n

@[simp, grind =] theorem map_comp (e : NatCatEquiv C D) {a b : C}
    (h : NatCat.cod a = NatCat.dom b) :
    e (NatCat.comp a b h) = NatCat.comp (e a) (e b) (by rw [e.map_cod, e.map_dom, h]) :=
  e.toNatCatHom.map_comp h

/-- Inverse of a `NatCatEquiv`. -/
@[expose] def symm (e : NatCatEquiv C D) : NatCatEquiv D C :=
  ⟨⟨e.invFun, fun d ↦ (e.map_dom _).symm.trans (congrArg NatCat.dom (coe_invFun e d)),
      fun d ↦ (e.map_cod _).symm.trans (congrArg NatCat.cod (coe_invFun e d)),
      fun n ↦ EquivLike.injective e ((coe_invFun e _).trans (e.map_idMor n).symm),
      fun {d₁ d₂} h ↦ EquivLike.injective e <| (coe_invFun e _).trans <|
        (NatCat.comp_congr (coe_invFun e d₁) (coe_invFun e d₂) _ h).symm.trans
          (e.map_comp _).symm⟩, e, e.right_inv, e.left_inv⟩

@[simp] theorem symm_apply_apply (e : NatCatEquiv C D) (a : C) : e.symm (e a) = a := e.left_inv a

@[simp] theorem apply_symm_apply (e : NatCatEquiv C D) (b : D) : e (e.symm b) = b := e.right_inv b

/-- Composition of `NatCatEquiv`s. -/
@[expose] def trans (e₁ : NatCatEquiv C D) (e₂ : NatCatEquiv D E) : NatCatEquiv C E :=
  ⟨e₂.toNatCatHom.comp e₁.toNatCatHom, fun b ↦ e₁.invFun (e₂.invFun b),
    fun a ↦ by change e₁.invFun (e₂.invFun (e₂ (e₁ a))) = a; rw [invFun_coe, invFun_coe],
    fun c ↦ by change e₂ (e₁ (e₁.invFun (e₂.invFun c))) = c; rw [coe_invFun, coe_invFun]⟩
end
end NatCatEquiv
/-- A strict tensor functor acting as the identity on objects between `StrictNatTensorCat`s. -/
structure StrictNatTensorHom (C : Type u) (D : Type v) [StrictNatTensorCat C]
    [StrictNatTensorCat D] extends NatCatHom C D where
  map_tensor' (a b : C) :
    toFun (StrictNatTensorCat.tensor a b) = StrictNatTensorCat.tensor (toFun a) (toFun b)
namespace StrictNatTensorHom
/-- Identity `StrictNatTensorHom` on `C`. -/
@[expose] def id (C : Type u) [StrictNatTensorCat C] : StrictNatTensorHom C C :=
  ⟨NatCatHom.id C, fun _ _ ↦ rfl⟩
section
variable {C : Type u} {D : Type v} {E : Type w}
  [StrictNatTensorCat C] [StrictNatTensorCat D] [StrictNatTensorCat E]
instance : FunLike (StrictNatTensorHom C D) C D :=
  ⟨fun f ↦ f.toFun, fun f g h ↦ by cases f; cases g; congr 1; exact NatCatHom.ext (congrFun h)⟩

@[ext] theorem ext {f g : StrictNatTensorHom C D} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

@[simp, grind =] theorem map_dom (f : StrictNatTensorHom C D) (a : C) :
    NatCat.dom (f a) = NatCat.dom a := f.toNatCatHom.map_dom a

@[simp, grind =] theorem map_cod (f : StrictNatTensorHom C D) (a : C) :
    NatCat.cod (f a) = NatCat.cod a := f.toNatCatHom.map_cod a

@[simp, grind =] theorem map_idMor (f : StrictNatTensorHom C D) (n : ℕ) :
    f (NatCat.idMor n) = NatCat.idMor n := f.toNatCatHom.map_idMor n

@[simp, grind =] theorem map_comp (f : StrictNatTensorHom C D) {a b : C}
    (h : NatCat.cod a = NatCat.dom b) :
    f (NatCat.comp a b h) = NatCat.comp (f a) (f b) (by rw [f.map_cod, f.map_dom, h]) :=
  f.toNatCatHom.map_comp h

@[simp, grind =] theorem map_tensor (f : StrictNatTensorHom C D) (a b : C) :
    f (StrictNatTensorCat.tensor a b) = StrictNatTensorCat.tensor (f a) (f b) := f.map_tensor' a b

@[simp, grind =] theorem id_apply (a : C) : id C a = a := rfl

/-- Composition of `StrictNatTensorHom`s. -/
@[expose] def comp (g : StrictNatTensorHom D E) (f : StrictNatTensorHom C D) :
    StrictNatTensorHom C E :=
  ⟨g.toNatCatHom.comp f.toNatCatHom,
    fun a b ↦ (congrArg g (f.map_tensor a b)).trans (g.map_tensor (f a) (f b))⟩

@[simp, grind =] theorem comp_apply (g : StrictNatTensorHom D E) (f : StrictNatTensorHom C D)
    (a : C) : g.comp f a = g (f a) := rfl
end
end StrictNatTensorHom
/-- An identity-on-objects isomorphism between `StrictNatTensorCat`s. -/
structure StrictNatTensorEquiv (C : Type u) (D : Type v) [StrictNatTensorCat C]
    [StrictNatTensorCat D] : Type max u v where
  /-- Forward strict tensor functor `C → D`. -/
  toStrictNatTensorHom : StrictNatTensorHom C D
  /-- Inverse morphism map `D → C`. -/
  invFun : D → C
  left_inv : ∀ a : C, invFun (toStrictNatTensorHom a) = a
  right_inv : ∀ b : D, toStrictNatTensorHom (invFun b) = b
namespace StrictNatTensorEquiv
variable {C : Type u} {D : Type v} [StrictNatTensorCat C] [StrictNatTensorCat D]
instance : EquivLike (StrictNatTensorEquiv C D) C D :=
  ⟨fun f ↦ f.toStrictNatTensorHom, invFun, left_inv, right_inv, fun f g h1 h2 ↦ by
    cases f; cases g; simp only [mk.injEq]; exact ⟨StrictNatTensorHom.ext (congrFun h1), h2⟩⟩

@[ext] theorem ext {f g : StrictNatTensorEquiv C D} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp] theorem coe_invFun (e : StrictNatTensorEquiv C D) (b : D) : e (e.invFun b) = b :=
  e.right_inv b

@[simp, grind =] theorem map_tensor (e : StrictNatTensorEquiv C D) (a b : C) :
    e (StrictNatTensorCat.tensor a b) = StrictNatTensorCat.tensor (e a) (e b) :=
  e.toStrictNatTensorHom.map_tensor a b

/-- Underlying `NatCatEquiv` of a `StrictNatTensorEquiv`. -/
@[expose] def toNatCatEquiv (e : StrictNatTensorEquiv C D) : NatCatEquiv C D :=
  ⟨e.toStrictNatTensorHom.toNatCatHom, e.invFun, e.left_inv, e.right_inv⟩

/-- Inverse of a `StrictNatTensorEquiv`. -/
@[expose] def symm (e : StrictNatTensorEquiv C D) : StrictNatTensorEquiv D C :=
  ⟨⟨e.toNatCatEquiv.symm.toNatCatHom, fun d₁ d₂ ↦ EquivLike.injective e <| by
      change e (e.invFun (StrictNatTensorCat.tensor d₁ d₂)) =
        e (StrictNatTensorCat.tensor (e.invFun d₁) (e.invFun d₂))
      rw [coe_invFun, e.map_tensor, coe_invFun, coe_invFun]⟩, e, e.right_inv, e.left_inv⟩

@[simp] theorem symm_apply_apply (e : StrictNatTensorEquiv C D) (a : C) : e.symm (e a) = a :=
  e.left_inv a

@[simp] theorem apply_symm_apply (e : StrictNatTensorEquiv C D) (b : D) : e (e.symm b) = b :=
  e.right_inv b
end StrictNatTensorEquiv
/-- A congruence on a `NatCat` `C` is an equivalence relation preserving `dom`/`cod` and `comp`. -/
@[expose] def IsNatCatCon (C : Type u) [NatCat C] (r : C → C → Prop) : Prop :=
  Equivalence r ∧ (∀ ⦃a b⦄, r a b → NatCat.dom a = NatCat.dom b ∧ NatCat.cod a = NatCat.cod b) ∧
    (∀ ⦃a b c⦄ (hb : NatCat.cod a = NatCat.dom b) (hc : NatCat.cod a = NatCat.dom c),
      r b c → r (NatCat.comp a b hb) (NatCat.comp a c hc)) ∧
    (∀ ⦃a b c⦄ (ha : NatCat.cod a = NatCat.dom c) (hb : NatCat.cod b = NatCat.dom c),
      r a b → r (NatCat.comp a c ha) (NatCat.comp b c hb))

/-- The congruence on `C` generated by a relation set `Ω ⊆ C × C`. -/
inductive natCatConGen {C : Type u} [NatCat C] (Ω : Set (C × C)) : C → C → Prop
  | of {a b} : (a, b) ∈ Ω → natCatConGen Ω a b | refl (a) : natCatConGen Ω a a
  | symm {a b} : natCatConGen Ω a b → natCatConGen Ω b a
  | trans {a b c} : natCatConGen Ω a b → natCatConGen Ω b c → natCatConGen Ω a c
  | comp_left {a b c} (hb : NatCat.cod a = NatCat.dom b) (hc : NatCat.cod a = NatCat.dom c) :
      natCatConGen Ω b c → natCatConGen Ω (NatCat.comp a b hb) (NatCat.comp a c hc)
  | comp_right {a b c} (ha : NatCat.cod a = NatCat.dom c) (hb : NatCat.cod b = NatCat.dom c) :
      natCatConGen Ω a b → natCatConGen Ω (NatCat.comp a c ha) (NatCat.comp b c hb)

/-- Setoid associated to a `NatCat` congruence. -/
@[expose] def NatCatQuotient.setoid {C : Type u} [NatCat C] {r : C → C → Prop}
    (hr : IsNatCatCon C r) : Setoid C := ⟨r, hr.1⟩

/-- Quotient of a `NatCat` by a congruence `r`. -/
@[expose] def NatCatQuotient {C : Type u} [NatCat C] {r : C → C → Prop} (hr : IsNatCatCon C r) :
    Type u := @Quotient C (NatCatQuotient.setoid hr)
section Congruences
variable {C : Type u} [NatCat C]
theorem isNatCatCon_def (r : C → C → Prop) : IsNatCatCon C r = (Equivalence r ∧
    (∀ ⦃a b⦄, r a b → NatCat.dom a = NatCat.dom b ∧ NatCat.cod a = NatCat.cod b) ∧
    (∀ ⦃a b c⦄ (hb : NatCat.cod a = NatCat.dom b) (hc : NatCat.cod a = NatCat.dom c),
      r b c → r (NatCat.comp a b hb) (NatCat.comp a c hc)) ∧
    (∀ ⦃a b c⦄ (ha : NatCat.cod a = NatCat.dom c) (hb : NatCat.cod b = NatCat.dom c),
      r a b → r (NatCat.comp a c ha) (NatCat.comp b c hb))) := rfl

theorem natCatConGen.dom_cod_eq {Ω : Set (C × C)}
    (hΩ : ∀ p ∈ Ω, NatCat.dom p.1 = NatCat.dom p.2 ∧ NatCat.cod p.1 = NatCat.cod p.2) {a b : C}
    (h : natCatConGen Ω a b) : NatCat.dom a = NatCat.dom b ∧ NatCat.cod a = NatCat.cod b := by
  induction h with
  | of hp => exact hΩ _ hp | refl _ => exact ⟨rfl, rfl⟩ | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩
  | comp_left _ _ _ ih => simp [ih.2] | comp_right _ _ _ ih => simp [ih.1]

theorem natCatConGen_isNatCatCon {Ω : Set (C × C)}
    (hΩ : ∀ p ∈ Ω, NatCat.dom p.1 = NatCat.dom p.2 ∧ NatCat.cod p.1 = NatCat.cod p.2) :
    IsNatCatCon C (natCatConGen Ω) :=
  ⟨⟨natCatConGen.refl, natCatConGen.symm, natCatConGen.trans⟩,
    fun _ _ ↦ natCatConGen.dom_cod_eq hΩ, fun _ _ _ ↦ natCatConGen.comp_left,
    fun _ _ _ ↦ natCatConGen.comp_right⟩

theorem natCatConGen_le {Ω : Set (C × C)} {r : C → C → Prop} (hr : IsNatCatCon C r)
    (hΩ : ∀ p ∈ Ω, r p.1 p.2) {a b : C} (h : natCatConGen Ω a b) : r a b := by
  induction h with
  | of hp => exact hΩ _ hp | refl a => exact hr.1.refl a | symm _ ih => exact hr.1.symm ih
  | trans _ _ ih₁ ih₂ => exact hr.1.trans ih₁ ih₂ | comp_left hb hc _ ih => exact hr.2.2.1 hb hc ih
  | comp_right ha hb _ ih => exact hr.2.2.2 ha hb ih
namespace NatCatQuotient
variable {r : C → C → Prop} (hr : IsNatCatCon C r)
/-- Quotient projection `C → NatCatQuotient hr`. -/
@[expose] def mk (a : C) : NatCatQuotient hr := @Quotient.mk C (setoid hr) a

@[elab_as_elim] theorem ind {P : NatCatQuotient hr → Prop} (h : ∀ a, P (mk hr a))
    (x : NatCatQuotient hr) : P x := @Quotient.ind C (setoid hr) P h x

theorem sound {a b : C} (h : r a b) : mk hr a = mk hr b := @Quotient.sound C (setoid hr) a b h

theorem eq_iff {a b : C} : mk hr a = mk hr b ↔ r a b := @Quotient.eq C (setoid hr) a b

/-- Induced composition on `NatCatQuotient hr`. -/
noncomputable def qcomp (x y : NatCatQuotient hr)
    (h : @Quotient.lift C ℕ (setoid hr) NatCat.cod (fun _ _ h ↦ (hr.2.1 h).2) x =
      @Quotient.lift C ℕ (setoid hr) NatCat.dom (fun _ _ h ↦ (hr.2.1 h).1) y) : NatCatQuotient hr :=
  let qc := @Quotient.lift C ℕ (setoid hr) NatCat.cod fun _ _ h ↦ (hr.2.1 h).2
  let qd := @Quotient.lift C ℕ (setoid hr) NatCat.dom fun _ _ h ↦ (hr.2.1 h).1
  mk hr <| NatCat.comp (@Quotient.out C (setoid hr) x) (@Quotient.out C (setoid hr) y) <|
    (congrArg qc (@Quotient.out_eq C (setoid hr) x)).trans
      (h.trans (congrArg qd (@Quotient.out_eq C (setoid hr) y).symm))

theorem qcomp_mk {a b : C} (h : NatCat.cod a = NatCat.dom b) :
    qcomp hr (mk hr a) (mk hr b) h = mk hr (NatCat.comp a b h) := by
  have ha := @Quotient.exact C (setoid hr) _ _ (@Quotient.out_eq C (setoid hr) (mk hr a))
  have hb := @Quotient.exact C (setoid hr) _ _ (@Quotient.out_eq C (setoid hr) (mk hr b))
  have h2 := (hr.2.1 ha).2.trans h
  exact sound hr (hr.1.trans (hr.2.2.1 (h2.trans (hr.2.1 hb).1.symm) h2 hb) (hr.2.2.2 h2 h ha))

noncomputable instance : NatCat (NatCatQuotient hr) where
  dom := @Quotient.lift C ℕ (setoid hr) NatCat.dom fun _ _ h ↦ (hr.2.1 h).1
  cod := @Quotient.lift C ℕ (setoid hr) NatCat.cod fun _ _ h ↦ (hr.2.1 h).2
  idMor n := mk hr (NatCat.idMor n); comp := qcomp hr
  dom_idMor := NatCat.dom_idMor; cod_idMor := NatCat.cod_idMor
  dom_comp {x y} h := by
    induction x using ind with | _ a => induction y using ind with | _ b =>
    change NatCat.cod a = NatCat.dom b at h; rw [qcomp_mk hr h]; exact NatCat.dom_comp h
  cod_comp {x y} h := by
    induction x using ind with | _ a => induction y using ind with | _ b =>
    change NatCat.cod a = NatCat.dom b at h; rw [qcomp_mk hr h]; exact NatCat.cod_comp h
  idMor_comp := ind hr fun a ↦
    (qcomp_mk hr (NatCat.cod_idMor _)).trans (congrArg (mk hr) (NatCat.idMor_comp a))
  comp_idMor := ind hr fun a ↦
    (qcomp_mk hr (NatCat.dom_idMor _).symm).trans (congrArg (mk hr) (NatCat.comp_idMor a))
  comp_assoc {x y z} hxy hyz := by
    induction x using ind with | _ a => induction y using ind with | _ b =>
    induction z using ind with | _ c =>
    change NatCat.cod a = NatCat.dom b at hxy; change NatCat.cod b = NatCat.dom c at hyz
    have hcongr {x₁ x₂ y₁ y₂} (hx : x₁ = x₂) (hy : y₁ = y₂) {p₁ p₂} :
        qcomp hr x₁ y₁ p₁ = qcomp hr x₂ y₂ p₂ := by subst hx hy; rfl
    exact (hcongr (qcomp_mk hr hxy) rfl).trans ((qcomp_mk hr _).trans
      ((congrArg (mk hr) (NatCat.comp_assoc hxy hyz)).trans
      ((qcomp_mk hr _).symm.trans (hcongr rfl (qcomp_mk hr hyz).symm))))

@[simp] theorem dom_mk (a : C) : NatCat.dom (mk hr a) = NatCat.dom a := rfl

@[simp] theorem cod_mk (a : C) : NatCat.cod (mk hr a) = NatCat.cod a := rfl

@[simp] theorem idMor_eq (n : ℕ) :
    (NatCat.idMor n : NatCatQuotient hr) = mk hr (NatCat.idMor n) := rfl

@[simp] theorem comp_mk {a b : C} (h : NatCat.cod a = NatCat.dom b) :
    NatCat.comp (mk hr a) (mk hr b) h = mk hr (NatCat.comp a b h) := qcomp_mk hr h

/-- Canonical quotient `NatCatHom` `C → NatCatQuotient hr`. -/
@[expose] noncomputable def hom : NatCatHom C (NatCatQuotient hr) :=
  ⟨mk hr, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun h ↦ (comp_mk hr h).symm⟩

/-- Universal descent of a `NatCatHom` respecting `r` to `NatCatQuotient hr`. -/
@[expose] def lift {D : Type v} [NatCat D] (f : NatCatHom C D)
    (hf : ∀ ⦃a b : C⦄, r a b → f a = f b) : NatCatHom (NatCatQuotient hr) D :=
  ⟨@Quotient.lift C D (setoid hr) f fun _ _ h ↦ hf h, ind hr f.map_dom, ind hr f.map_cod,
    f.map_idMor, fun {x y} h ↦ by
      induction x using ind with | _ a => induction y using ind with | _ b =>
      rw [comp_mk (hr := hr) (a := a) (b := b) h]; exact f.map_comp _⟩

@[simp] theorem lift_mk {D : Type v} [NatCat D] (f : NatCatHom C D)
    (hf : ∀ ⦃a b : C⦄, r a b → f a = f b) (a : C) : lift hr f hf (mk hr a) = f a := rfl
end NatCatQuotient
namespace NatCatHom
variable {D : Type v} [NatCat D] (φ : NatCatHom C D)
/-- Kernel congruence `φ a = φ b` of a `NatCatHom`. -/
@[expose] def ker : C → C → Prop := fun a b ↦ φ a = φ b

theorem ker_def : φ.ker = fun a b ↦ φ a = φ b := rfl

@[simp, grind =] theorem ker_iff (a b : C) : φ.ker a b ↔ φ a = φ b := Iff.rfl

theorem ker_isNatCatCon : IsNatCatCon C φ.ker := ⟨⟨fun _ ↦ rfl, Eq.symm, Eq.trans⟩,
    fun a b h ↦ ⟨by rw [← φ.map_dom a, ← φ.map_dom b, h], by rw [← φ.map_cod a, ← φ.map_cod b, h]⟩,
    fun _ _ _ hb hc h ↦ (φ.map_comp hb).trans
      ((NatCat.comp_congr rfl h _ _).trans (φ.map_comp hc).symm),
    fun _ _ _ ha hb h ↦ (φ.map_comp ha).trans
      ((NatCat.comp_congr h rfl _ _).trans (φ.map_comp hb).symm)⟩

/-- Image subcategory of a `NatCatHom`. -/
abbrev range : Type v := { d : D // ∃ c : C, φ c = d }

instance : NatCat φ.range where
  dom d := NatCat.dom d.1; cod d := NatCat.cod d.1
  idMor n := ⟨NatCat.idMor n, NatCat.idMor n, φ.map_idMor n⟩
  comp d₁ d₂ h := ⟨NatCat.comp d₁.1 d₂.1 h, by
    obtain ⟨c₁, hc₁⟩ := d₁.2; obtain ⟨c₂, hc₂⟩ := d₂.2
    have hcd : NatCat.cod c₁ = NatCat.dom c₂ := by rw [← φ.map_cod c₁, ← φ.map_dom c₂, hc₁, hc₂, h]
    exact ⟨NatCat.comp c₁ c₂ hcd, (φ.map_comp hcd).trans (NatCat.comp_congr hc₁ hc₂ _ h)⟩⟩
  dom_idMor := NatCat.dom_idMor; cod_idMor := NatCat.cod_idMor
  dom_comp := NatCat.dom_comp; cod_comp := NatCat.cod_comp
  idMor_comp d := Subtype.ext (NatCat.idMor_comp d.1)
  comp_idMor d := Subtype.ext (NatCat.comp_idMor d.1)
  comp_assoc hab hbc := Subtype.ext (NatCat.comp_assoc hab hbc)

/-- Corestriction of `φ` onto `φ.range`. -/
@[expose] def toRange : NatCatHom C φ.range := ⟨fun c ↦ ⟨φ c, c, rfl⟩, φ.map_dom, φ.map_cod,
    fun n ↦ Subtype.ext (φ.map_idMor n), fun h ↦ Subtype.ext (φ.map_comp h)⟩

/-- First isomorphism equivalence `C / ker φ ≃ im φ` for `NatCatHom`. -/
noncomputable def firstIsoEquiv : NatCatEquiv (NatCatQuotient φ.ker_isNatCatCon) φ.range :=
  ⟨NatCatQuotient.lift φ.ker_isNatCatCon φ.toRange (fun _ _ h ↦ Subtype.ext h),
    fun d ↦ NatCatQuotient.mk φ.ker_isNatCatCon d.2.choose,
    NatCatQuotient.ind φ.ker_isNatCatCon fun c ↦
      (NatCatQuotient.eq_iff φ.ker_isNatCatCon).mpr (⟨φ c, c, rfl⟩ : φ.range).2.choose_spec,
    fun d ↦ Subtype.ext d.2.choose_spec⟩
end NatCatHom
end Congruences
/-- A tensor congruence on `C` is a `NatCat`-congruence closed under left and right tensoring. -/
@[expose] def IsStrictNatTensorCon (C : Type u) [StrictNatTensorCat C] (r : C → C → Prop) : Prop :=
  IsNatCatCon C r ∧
    (∀ ⦃a b c⦄, r b c → r (StrictNatTensorCat.tensor a b) (StrictNatTensorCat.tensor a c)) ∧
    (∀ ⦃a b c⦄, r a b → r (StrictNatTensorCat.tensor a c) (StrictNatTensorCat.tensor b c))

/-- The tensor congruence on `C` generated by `Ξ ⊆ C × C`. -/
inductive tensorConGen {C : Type u} [StrictNatTensorCat C] (Ξ : Set (C × C)) : C → C → Prop
  | of {a b} : (a, b) ∈ Ξ → tensorConGen Ξ a b | refl (a) : tensorConGen Ξ a a
  | symm {a b} : tensorConGen Ξ a b → tensorConGen Ξ b a
  | trans {a b c} : tensorConGen Ξ a b → tensorConGen Ξ b c → tensorConGen Ξ a c
  | comp_left {a b c} (hb : NatCat.cod a = NatCat.dom b) (hc : NatCat.cod a = NatCat.dom c) :
      tensorConGen Ξ b c → tensorConGen Ξ (NatCat.comp a b hb) (NatCat.comp a c hc)
  | comp_right {a b c} (ha : NatCat.cod a = NatCat.dom c) (hb : NatCat.cod b = NatCat.dom c) :
      tensorConGen Ξ a b → tensorConGen Ξ (NatCat.comp a c ha) (NatCat.comp b c hb)
  | tensor_left (a) {b c} : tensorConGen Ξ b c →
      tensorConGen Ξ (StrictNatTensorCat.tensor a b) (StrictNatTensorCat.tensor a c)
  | tensor_right {a b} (c) : tensorConGen Ξ a b →
      tensorConGen Ξ (StrictNatTensorCat.tensor a c) (StrictNatTensorCat.tensor b c)

/-- Quotient of a `StrictNatTensorCat` by a tensor congruence `r`. -/
@[expose] def StrictNatTensorQuotient {C : Type u} [StrictNatTensorCat C] {r : C → C → Prop}
    (hr : IsStrictNatTensorCon C r) : Type u := NatCatQuotient hr.1
section TensorCongruences
variable {C : Type u} [StrictNatTensorCat C]
theorem isStrictNatTensorCon_def (r : C → C → Prop) : IsStrictNatTensorCon C r = (IsNatCatCon C r ∧
    (∀ ⦃a b c⦄, r b c → r (StrictNatTensorCat.tensor a b) (StrictNatTensorCat.tensor a c)) ∧
    (∀ ⦃a b c⦄, r a b → r (StrictNatTensorCat.tensor a c) (StrictNatTensorCat.tensor b c))) := rfl

theorem tensorConGen.dom_cod_eq {Ξ : Set (C × C)}
    (hΞ : ∀ p ∈ Ξ, NatCat.dom p.1 = NatCat.dom p.2 ∧ NatCat.cod p.1 = NatCat.cod p.2) {a b : C}
    (h : tensorConGen Ξ a b) : NatCat.dom a = NatCat.dom b ∧ NatCat.cod a = NatCat.cod b := by
  induction h with
  | of hp => exact hΞ _ hp | refl _ => exact ⟨rfl, rfl⟩ | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩
  | comp_left _ _ _ ih => simp [ih.2] | comp_right _ _ _ ih => simp [ih.1]
  | tensor_left _ _ ih | tensor_right _ _ ih => simp [ih.1, ih.2]

theorem tensorConGen_isStrictNatTensorCon {Ξ : Set (C × C)}
    (hΞ : ∀ p ∈ Ξ, NatCat.dom p.1 = NatCat.dom p.2 ∧ NatCat.cod p.1 = NatCat.cod p.2) :
    IsStrictNatTensorCon C (tensorConGen Ξ) :=
  ⟨⟨⟨tensorConGen.refl, tensorConGen.symm, tensorConGen.trans⟩,
      fun _ _ ↦ tensorConGen.dom_cod_eq hΞ, fun _ _ _ ↦ tensorConGen.comp_left,
      fun _ _ _ ↦ tensorConGen.comp_right⟩,
    fun a _ _ ↦ tensorConGen.tensor_left a, fun _ _ c ↦ tensorConGen.tensor_right c⟩

theorem tensorConGen_le {Ξ : Set (C × C)} {r : C → C → Prop} (hr : IsStrictNatTensorCon C r)
    (hΞ : ∀ p ∈ Ξ, r p.1 p.2) {a b : C} (h : tensorConGen Ξ a b) : r a b := by
  induction h with
  | of hp => exact hΞ _ hp | refl a => exact hr.1.1.refl a | symm _ ih => exact hr.1.1.symm ih
  | trans _ _ ih₁ ih₂ => exact hr.1.1.trans ih₁ ih₂
  | comp_left hb hc _ ih => exact hr.1.2.2.1 hb hc ih
  | comp_right ha hb _ ih => exact hr.1.2.2.2 ha hb ih
  | tensor_left _ _ ih => exact hr.2.1 ih | tensor_right _ _ ih => exact hr.2.2 ih

theorem natCatConGen_le_tensorConGen {Ω : Set (C × C)} {a b : C} (h : natCatConGen Ω a b) :
    tensorConGen Ω a b := by
  induction h with
  | of hp => exact tensorConGen.of hp | refl a => exact tensorConGen.refl a
  | symm _ ih => exact tensorConGen.symm ih | trans _ _ ih₁ ih₂ => exact tensorConGen.trans ih₁ ih₂
  | comp_left hb hc _ ih => exact tensorConGen.comp_left hb hc ih
  | comp_right ha hb _ ih => exact tensorConGen.comp_right ha hb ih
namespace StrictNatTensorQuotient
variable {r : C → C → Prop} (hr : IsStrictNatTensorCon C r)
/-- Quotient projection `C → StrictNatTensorQuotient hr`. -/
@[expose] def mk (a : C) : StrictNatTensorQuotient hr := NatCatQuotient.mk hr.1 a

@[elab_as_elim] theorem ind {P : StrictNatTensorQuotient hr → Prop} (h : ∀ a, P (mk hr a))
    (x : StrictNatTensorQuotient hr) : P x := NatCatQuotient.ind hr.1 h x

theorem sound {a b : C} (h : r a b) : mk hr a = mk hr b := NatCatQuotient.sound hr.1 h

theorem eq_iff {a b : C} : mk hr a = mk hr b ↔ r a b := NatCatQuotient.eq_iff hr.1

noncomputable instance : NatCat (StrictNatTensorQuotient hr) :=
  NatCatQuotient.instNatCat hr.1

noncomputable instance : StrictNatTensorCat (StrictNatTensorQuotient hr) where
  toNatCat := instNatCat hr
  tensor := @Quotient.lift₂ C C (StrictNatTensorQuotient hr) (NatCatQuotient.setoid hr.1)
    (NatCatQuotient.setoid hr.1) (fun a b ↦ mk hr (StrictNatTensorCat.tensor a b))
    fun _ _ _ _ ha hb ↦ sound hr (hr.1.1.trans (hr.2.2 ha) (hr.2.1 hb))
  tensor_assoc x y z := ind hr (fun a ↦ ind hr (fun b ↦ ind hr (fun c ↦
    congrArg (mk hr) (StrictNatTensorCat.tensor_assoc a b c)) z) y) x
  idMor_zero_tensor := ind hr fun a ↦ congrArg (mk hr) (StrictNatTensorCat.idMor_zero_tensor a)
  tensor_idMor_zero := ind hr fun a ↦ congrArg (mk hr) (StrictNatTensorCat.tensor_idMor_zero a)
  dom_tensor x y := ind hr (fun a ↦ ind hr (fun b ↦ StrictNatTensorCat.dom_tensor a b) y) x
  cod_tensor x y := ind hr (fun a ↦ ind hr (fun b ↦ StrictNatTensorCat.cod_tensor a b) y) x
  idMor_tensor_idMor m n := congrArg (mk hr) (StrictNatTensorCat.idMor_tensor_idMor m n)
  tensor_comp {x y z w} hxy hzw := by
    induction x using ind with | _ a => induction y using ind with | _ b =>
    induction z using ind with | _ c => induction w using ind with | _ d =>
    change NatCat.cod a = NatCat.dom b at hxy; change NatCat.cod c = NatCat.dom d at hzw
    exact (congrArg₂ _ (NatCatQuotient.comp_mk hr.1 hxy) (NatCatQuotient.comp_mk hr.1 hzw)).trans
      ((congrArg (mk hr) (StrictNatTensorCat.tensor_comp hxy hzw)).trans
      (NatCatQuotient.comp_mk hr.1 _).symm)

@[simp] theorem dom_mk (a : C) : NatCat.dom (mk hr a) = NatCat.dom a := rfl

@[simp] theorem cod_mk (a : C) : NatCat.cod (mk hr a) = NatCat.cod a := rfl

@[simp] theorem idMor_eq (n : ℕ) :
    (NatCat.idMor n : StrictNatTensorQuotient hr) = mk hr (NatCat.idMor n) := rfl

@[simp] theorem comp_mk {a b : C} (h : NatCat.cod a = NatCat.dom b) :
    NatCat.comp (mk hr a) (mk hr b) h = mk hr (NatCat.comp a b h) := NatCatQuotient.comp_mk hr.1 h

@[simp] theorem tensor_mk (a b : C) :
    StrictNatTensorCat.tensor (mk hr a) (mk hr b) = mk hr (StrictNatTensorCat.tensor a b) := rfl

/-- Canonical quotient `StrictNatTensorHom` `C → StrictNatTensorQuotient hr`. -/
@[expose] noncomputable def hom : StrictNatTensorHom C (StrictNatTensorQuotient hr) :=
  ⟨NatCatQuotient.hom hr.1, fun _ _ ↦ rfl⟩

/-- Universal descent of a `StrictNatTensorHom` respecting `r`. -/
@[expose] def lift {D : Type v} [StrictNatTensorCat D] (f : StrictNatTensorHom C D)
    (hf : ∀ ⦃a b : C⦄, r a b → f a = f b) : StrictNatTensorHom (StrictNatTensorQuotient hr) D :=
  ⟨NatCatQuotient.lift hr.1 f.toNatCatHom hf,
    fun x y ↦ ind hr (fun a ↦ ind hr (fun b ↦ f.map_tensor a b) y) x⟩

@[simp] theorem lift_mk {D : Type v} [StrictNatTensorCat D] (f : StrictNatTensorHom C D)
    (hf : ∀ ⦃a b : C⦄, r a b → f a = f b) (a : C) : lift hr f hf (mk hr a) = f a := rfl
end StrictNatTensorQuotient
namespace StrictNatTensorHom
variable {D : Type v} [StrictNatTensorCat D] (Φ : StrictNatTensorHom C D)
theorem ker_isStrictNatTensorCon : IsStrictNatTensorCon C Φ.toNatCatHom.ker :=
  ⟨Φ.toNatCatHom.ker_isNatCatCon, fun a _ _ h ↦ (Φ.map_tensor a _).trans
      ((congrArg (StrictNatTensorCat.tensor (Φ a)) h).trans (Φ.map_tensor a _).symm),
    fun _ _ c h ↦ (Φ.map_tensor _ c).trans
      ((congrArg (fun d ↦ StrictNatTensorCat.tensor d (Φ c)) h).trans (Φ.map_tensor _ c).symm)⟩

instance : StrictNatTensorCat Φ.toNatCatHom.range where
  toNatCat := NatCatHom.instNatCatRange Φ.toNatCatHom
  tensor d₁ d₂ := ⟨StrictNatTensorCat.tensor d₁.1 d₂.1, by
    obtain ⟨c₁, hc₁⟩ := d₁.2; obtain ⟨c₂, hc₂⟩ := d₂.2; exact ⟨StrictNatTensorCat.tensor c₁ c₂,
      (Φ.map_tensor c₁ c₂).trans (congrArg₂ StrictNatTensorCat.tensor hc₁ hc₂)⟩⟩
  tensor_assoc d₁ d₂ d₃ := Subtype.ext (StrictNatTensorCat.tensor_assoc d₁.1 d₂.1 d₃.1)
  idMor_zero_tensor d := Subtype.ext (StrictNatTensorCat.idMor_zero_tensor d.1)
  tensor_idMor_zero d := Subtype.ext (StrictNatTensorCat.tensor_idMor_zero d.1)
  dom_tensor d₁ d₂ := StrictNatTensorCat.dom_tensor d₁.1 d₂.1
  cod_tensor d₁ d₂ := StrictNatTensorCat.cod_tensor d₁.1 d₂.1
  idMor_tensor_idMor m n := Subtype.ext (StrictNatTensorCat.idMor_tensor_idMor m n)
  tensor_comp h₁ h₂ := Subtype.ext (StrictNatTensorCat.tensor_comp h₁ h₂)

/-- First isomorphism equivalence `C / ker Φ ≃ im Φ` for `StrictNatTensorHom`. -/
noncomputable def firstIsoEquiv :
    StrictNatTensorEquiv (StrictNatTensorQuotient Φ.ker_isStrictNatTensorCon)
      Φ.toNatCatHom.range :=
  ⟨StrictNatTensorQuotient.lift Φ.ker_isStrictNatTensorCon
      ⟨Φ.toNatCatHom.toRange, fun a b ↦ Subtype.ext (Φ.map_tensor a b)⟩ (fun _ _ h ↦ Subtype.ext h),
    fun d ↦ StrictNatTensorQuotient.mk Φ.ker_isStrictNatTensorCon d.2.choose,
    StrictNatTensorQuotient.ind Φ.ker_isStrictNatTensorCon fun c ↦
      (StrictNatTensorQuotient.eq_iff Φ.ker_isStrictNatTensorCon).mpr
        (⟨Φ c, c, rfl⟩ : Φ.toNatCatHom.range).2.choose_spec, fun d ↦ Subtype.ext d.2.choose_spec⟩
end StrictNatTensorHom
end TensorCongruences
/-- Strict tensor category witnessing strictness of `natCatConGen Ω ⊂ tensorConGen Ω`. -/
inductive DiagBoolCat : Type
  | diag (n : ℕ) (ok : Bool) : DiagBoolCat | off (dom cod : ℕ) : DiagBoolCat
deriving DecidableEq
namespace DiagBoolCat
/-- Domain of a morphism in `DiagBoolCat`. -/
@[expose] def dom : DiagBoolCat → ℕ | .diag n _ => n | .off d _ => d

/-- Codomain of a morphism in `DiagBoolCat`. -/
@[expose] def cod : DiagBoolCat → ℕ | .diag n _ => n | .off _ c => c

/-- Composition in `DiagBoolCat`. -/
@[expose] def comp : DiagBoolCat → DiagBoolCat → DiagBoolCat
  | .diag m b₁, .diag _ b₂ => .diag m (b₁ && b₂) | a, b => .off (dom a) (cod b)

/-- Tensor product in `DiagBoolCat`. -/
@[expose] def tensor : DiagBoolCat → DiagBoolCat → DiagBoolCat
  | .diag m b₁, .diag n b₂ => .diag (m + n) (b₁ && b₂)
  | a, b => .off (dom a + dom b) (cod a + cod b)

instance : StrictNatTensorCat DiagBoolCat where
  dom := dom; cod := cod; idMor n := .diag n true; comp a b _ := comp a b; tensor := tensor
  dom_idMor _ := rfl; cod_idMor _ := rfl; dom_comp {a b} _ := by cases a <;> cases b <;> rfl
  cod_comp {a b} h := by cases a <;> cases b <;> simp_all [cod, dom, comp]
  idMor_comp a := by cases a <;> rfl
  comp_idMor a := by cases a with | diag => simp [comp] | off => rfl
  comp_assoc {a b c} hab hbc := by
    cases a <;> cases b <;> cases c <;> simp_all [dom, cod, comp, Bool.and_assoc]
  tensor_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp [dom, cod, tensor, Nat.add_assoc, Bool.and_assoc]
  idMor_zero_tensor a := by cases a <;> simp [tensor, dom, cod]
  tensor_idMor_zero a := by cases a <;> simp [tensor, dom, cod]
  dom_tensor a b := by cases a <;> cases b <;> rfl
  cod_tensor a b := by cases a <;> cases b <;> rfl
  idMor_tensor_idMor _ _ := rfl
  tensor_comp {a b c d} hab hcd := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp_all [dom, cod, comp, tensor, Bool.and_assoc, Bool.and_left_comm]

instance : Nontrivial DiagBoolCat := ⟨⟨.diag 0 true, .diag 1 true, by decide⟩⟩

/-- Endomorphism collapsing `diag 1 false` to `diag 1 true` while preserving category structure. -/
def collapseOne : DiagBoolCat → DiagBoolCat | .diag 1 _ => .diag 1 true | x => x

/-- In `DiagBoolCat`, `natCatConGen Ω ⊂ tensorConGen Ω` for `Ω = {(diag 1 false, diag 1 true)}`. -/
theorem natCatConGen_strict_subset_tensorConGen :
    let Ω : Set (DiagBoolCat × DiagBoolCat) := {(.diag 1 false, .diag 1 true)}
    (∀ a b, natCatConGen Ω a b → tensorConGen Ω a b) ∧
      ∃ a b, tensorConGen Ω a b ∧ ¬ natCatConGen Ω a b := by
  intro Ω; refine ⟨fun _ _ ↦ natCatConGen_le_tensorConGen, .diag 2 false, .diag 2 true,
    tensorConGen.tensor_right (.diag 1 true) (tensorConGen.of (show _ ∈ Ω from rfl)), ?_⟩
  have hd : ∀ a, dom (collapseOne a) = dom a := fun
    | .diag 0 _ | .diag 1 _ | .diag (_ + 2) _ | .off _ _ => rfl
  have hc : ∀ a, cod (collapseOne a) = cod a := fun
    | .diag 0 _ | .diag 1 _ | .diag (_ + 2) _ | .off _ _ => rfl
  let φ : NatCatHom DiagBoolCat DiagBoolCat :=
    ⟨collapseOne, hd, hc, fun | 0 | 1 | _ + 2 => rfl, fun {a b} h ↦ by
      rcases a with ⟨_ | _ | m, b₁⟩ | ⟨d₁, c₁⟩ <;> rcases b with ⟨_ | _ | n, b₂⟩ | ⟨d₂, c₂⟩ <;>
        first | rfl | cases h⟩
  exact fun h ↦ Bool.noConfusion
    (DiagBoolCat.diag.inj (natCatConGen_le φ.ker_isNatCatCon (by rintro _ rfl; rfl) h)).2
end DiagBoolCat
section FreeCategories
/-- Raw terms `(T1)`–`(T4)` over a digraph `(E, src, tgt)`. -/
inductive RawTensorExpr {E : Type u} (src tgt : E → ℕ) : Type u
  | idMor (n : ℕ) : RawTensorExpr src tgt | of (e : E) : RawTensorExpr src tgt
  | comp (s t : RawTensorExpr src tgt) : RawTensorExpr src tgt
  | tensor (s t : RawTensorExpr src tgt) : RawTensorExpr src tgt
namespace RawTensorExpr
variable {E : Type u} {src tgt : E → ℕ}
/-- Formal domain of a raw tensor expression. -/
@[expose] def dom : RawTensorExpr src tgt → ℕ
  | .idMor n => n | .of e => src e | .comp s _ => s.dom | .tensor s t => s.dom + t.dom

/-- Formal codomain of a raw tensor expression. -/
@[expose] def cod : RawTensorExpr src tgt → ℕ
  | .idMor n => n | .of e => tgt e | .comp _ t => t.cod | .tensor s t => s.cod + t.cod

/-- Well-formedness predicate ensuring composability at every `comp` node. -/
@[expose] def wf : RawTensorExpr src tgt → Prop
  | .idMor _ | .of _ => True | .comp s t => s.wf ∧ t.wf ∧ s.cod = t.dom | .tensor s t => s.wf ∧ t.wf

/-- Subtype of well-formed raw tensor expressions. -/
abbrev WFExpr (src tgt : E → ℕ) : Type u := { a : RawTensorExpr src tgt // a.wf }

/-- Composition of well-formed raw tensor expressions. -/
@[expose] def wfComp (a b : WFExpr src tgt) (h : a.1.cod = b.1.dom) : WFExpr src tgt :=
  ⟨.comp a.1 b.1, a.2, b.2, h⟩

/-- Tensor product of well-formed raw tensor expressions. -/
@[expose] def wfTensor (a b : WFExpr src tgt) : WFExpr src tgt := ⟨.tensor a.1 b.1, a.2, b.2⟩

/-- Congruence generated by the strict tensor category axioms on well-formed raw terms. -/
inductive TensorAxRel : WFExpr src tgt → WFExpr src tgt → Prop
  | refl (a) : TensorAxRel a a | symm {a b} : TensorAxRel a b → TensorAxRel b a
  | trans {a b c} : TensorAxRel a b → TensorAxRel b c → TensorAxRel a c
  | comp_left (a) {b₁ b₂} (h₁ : a.1.cod = b₁.1.dom) (h₂ : a.1.cod = b₂.1.dom) :
      TensorAxRel b₁ b₂ → TensorAxRel (wfComp a b₁ h₁) (wfComp a b₂ h₂)
  | comp_right {a₁ a₂} (b) (h₁ : a₁.1.cod = b.1.dom) (h₂ : a₂.1.cod = b.1.dom) :
      TensorAxRel a₁ a₂ → TensorAxRel (wfComp a₁ b h₁) (wfComp a₂ b h₂)
  | tensor_left (a) {b₁ b₂} : TensorAxRel b₁ b₂ → TensorAxRel (wfTensor a b₁) (wfTensor a b₂)
  | tensor_right {a₁ a₂} (b) : TensorAxRel a₁ a₂ → TensorAxRel (wfTensor a₁ b) (wfTensor a₂ b)
  | idMor_comp (a) : TensorAxRel (wfComp ⟨.idMor a.1.dom, trivial⟩ a rfl) a
  | comp_idMor (a) : TensorAxRel (wfComp a ⟨.idMor a.1.cod, trivial⟩ rfl) a
  | comp_assoc {a b c} (hab : a.1.cod = b.1.dom) (hbc : b.1.cod = c.1.dom) :
      TensorAxRel (wfComp (wfComp a b hab) c hbc) (wfComp a (wfComp b c hbc) hab)
  | tensor_assoc (a b c) : TensorAxRel (wfTensor (wfTensor a b) c) (wfTensor a (wfTensor b c))
  | idMor_zero_tensor (a) : TensorAxRel (wfTensor ⟨.idMor 0, trivial⟩ a) a
  | tensor_idMor_zero (a) : TensorAxRel (wfTensor a ⟨.idMor 0, trivial⟩) a
  | idMor_tensor_idMor (m n : ℕ) :
      TensorAxRel (wfTensor ⟨.idMor m, trivial⟩ ⟨.idMor n, trivial⟩) ⟨.idMor (m + n), trivial⟩
  | tensor_comp {a b c d} (hab : a.1.cod = b.1.dom) (hcd : c.1.cod = d.1.dom) :
      TensorAxRel (wfTensor (wfComp a b hab) (wfComp c d hcd))
        (wfComp (wfTensor a c) (wfTensor b d) (by simp [wfTensor, dom, cod, hab, hcd]))

theorem TensorAxRel.dom_cod_eq {a b : WFExpr src tgt} (h : TensorAxRel a b) :
    a.1.dom = b.1.dom ∧ a.1.cod = b.1.cod := by
  induction h with
  | refl _ | idMor_comp _ | comp_idMor _ | comp_assoc _ _ | idMor_tensor_idMor _ _
  | tensor_comp _ _ => exact ⟨rfl, rfl⟩
  | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩
  | comp_left _ _ _ _ ih => exact ⟨rfl, ih.2⟩ | comp_right _ _ _ _ ih => exact ⟨ih.1, rfl⟩
  | tensor_left _ _ ih | tensor_right _ _ ih => simp [wfTensor, dom, cod, ih.1, ih.2]
  | tensor_assoc _ _ _ => exact ⟨Nat.add_assoc _ _ _, Nat.add_assoc _ _ _⟩
  | idMor_zero_tensor _ => exact ⟨Nat.zero_add _, Nat.zero_add _⟩
  | tensor_idMor_zero _ => exact ⟨Nat.add_zero _, Nat.add_zero _⟩

/-- Setoid on well-formed raw tensor expressions induced by `TensorAxRel`. -/
@[expose] def setoid (E : Type u) (src tgt : E → ℕ) : Setoid (WFExpr src tgt) :=
  ⟨TensorAxRel, ⟨TensorAxRel.refl, TensorAxRel.symm, TensorAxRel.trans⟩⟩
end RawTensorExpr
/-- The free strict tensor category `Δ^⊛` generated by a digraph `(E, src, tgt)`. -/
@[expose] def FreeStrictTensorCat {E : Type u} (src tgt : E → ℕ) : Type u :=
  Quotient (RawTensorExpr.setoid E src tgt)
namespace FreeStrictTensorCat
variable {E : Type u} {src tgt : E → ℕ}
/-- Quotient class of a well-formed raw tensor expression. -/
@[expose] def mk (a : RawTensorExpr.WFExpr src tgt) : FreeStrictTensorCat src tgt :=
  @Quotient.mk _ (RawTensorExpr.setoid E src tgt) a

@[elab_as_elim] theorem ind {P : FreeStrictTensorCat src tgt → Prop} (h : ∀ a, P (mk a))
    (x : FreeStrictTensorCat src tgt) : P x :=
  @Quotient.ind _ (RawTensorExpr.setoid E src tgt) P h x

theorem sound {a b : RawTensorExpr.WFExpr src tgt} (h : RawTensorExpr.TensorAxRel a b) :
    mk a = mk b := @Quotient.sound _ (RawTensorExpr.setoid E src tgt) _ _ h

/-- Induced composition on `FreeStrictTensorCat`. -/
noncomputable def qcomp (x y : FreeStrictTensorCat src tgt)
    (h : @Quotient.lift _ ℕ (RawTensorExpr.setoid E src tgt) (fun a ↦ a.1.cod)
        (fun _ _ h ↦ (RawTensorExpr.TensorAxRel.dom_cod_eq h).2) x =
      @Quotient.lift _ ℕ (RawTensorExpr.setoid E src tgt) (fun a ↦ a.1.dom)
        (fun _ _ h ↦ (RawTensorExpr.TensorAxRel.dom_cod_eq h).1) y) : FreeStrictTensorCat src tgt :=
  let s := RawTensorExpr.setoid E src tgt
  let qc := @Quotient.lift _ ℕ s (fun a ↦ a.1.cod) fun _ _ h ↦ h.dom_cod_eq.2
  let qd := @Quotient.lift _ ℕ s (fun a ↦ a.1.dom) fun _ _ h ↦ h.dom_cod_eq.1
  mk <| RawTensorExpr.wfComp (@Quotient.out _ s x) (@Quotient.out _ s y) <|
    (congrArg qc (@Quotient.out_eq _ s x)).trans
      (h.trans (congrArg qd (@Quotient.out_eq _ s y).symm))

theorem qcomp_mk {a b : RawTensorExpr.WFExpr src tgt} (h : a.1.cod = b.1.dom) :
    qcomp (mk a) (mk b) h = mk (RawTensorExpr.wfComp a b h) := by
  let s := RawTensorExpr.setoid E src tgt
  have ha := @Quotient.exact _ s _ _ (@Quotient.out_eq _ s (mk a))
  have hb := @Quotient.exact _ s _ _ (@Quotient.out_eq _ s (mk b))
  have h2 := ha.dom_cod_eq.2.trans h
  exact sound (.trans (.comp_left _ (h2.trans hb.dom_cod_eq.1.symm) h2 hb) (.comp_right b h2 h ha))

noncomputable instance : StrictNatTensorCat (FreeStrictTensorCat src tgt) where
  dom := @Quotient.lift _ ℕ (RawTensorExpr.setoid E src tgt) (fun a ↦ a.1.dom)
    fun _ _ h ↦ h.dom_cod_eq.1
  cod := @Quotient.lift _ ℕ (RawTensorExpr.setoid E src tgt) (fun a ↦ a.1.cod)
    fun _ _ h ↦ h.dom_cod_eq.2
  idMor n := mk ⟨.idMor n, trivial⟩; comp := qcomp
  tensor := @Quotient.lift₂ _ _ (FreeStrictTensorCat src tgt) (RawTensorExpr.setoid E src tgt)
    (RawTensorExpr.setoid E src tgt) (fun a b ↦ mk (RawTensorExpr.wfTensor a b))
    fun _ _ _ _ ha hb ↦ sound (.trans (.tensor_right _ ha) (.tensor_left _ hb))
  dom_idMor _ := rfl; cod_idMor _ := rfl
  dom_comp {x y} h := by
    induction x using ind with | _ a => induction y using ind with | _ b =>
    change a.1.cod = b.1.dom at h; rw [qcomp_mk h]; rfl
  cod_comp {x y} h := by
    induction x using ind with | _ a => induction y using ind with | _ b =>
    change a.1.cod = b.1.dom at h; rw [qcomp_mk h]; rfl
  idMor_comp := ind fun a ↦ (qcomp_mk rfl).trans (sound (.idMor_comp a))
  comp_idMor := ind fun a ↦ (qcomp_mk rfl).trans (sound (.comp_idMor a))
  comp_assoc {x y z} hxy hyz := by
    induction x using ind with | _ a => induction y using ind with | _ b =>
    induction z using ind with | _ c =>
    change a.1.cod = b.1.dom at hxy; change b.1.cod = c.1.dom at hyz
    have hc {x₁ x₂ y₁ y₂ : FreeStrictTensorCat src tgt} (hx : x₁ = x₂) (hy : y₁ = y₂) {p₁ p₂} :
        qcomp x₁ y₁ p₁ = qcomp x₂ y₂ p₂ := by subst hx hy; rfl
    exact (hc (qcomp_mk hxy) rfl).trans ((qcomp_mk _).trans
      ((sound (.comp_assoc hxy hyz)).trans ((qcomp_mk _).symm.trans (hc rfl (qcomp_mk hyz).symm))))
  tensor_assoc x y z := ind (fun a ↦ ind (fun b ↦ ind (fun c ↦ sound (.tensor_assoc a b c)) z) y) x
  idMor_zero_tensor := ind fun a ↦ sound (.idMor_zero_tensor a)
  tensor_idMor_zero := ind fun a ↦ sound (.tensor_idMor_zero a)
  dom_tensor x y := ind (fun _ ↦ ind (fun _ ↦ rfl) y) x
  cod_tensor x y := ind (fun _ ↦ ind (fun _ ↦ rfl) y) x
  idMor_tensor_idMor m n := sound (.idMor_tensor_idMor m n)
  tensor_comp {x y z w} hxy hzw := by
    induction x using ind with | _ a => induction y using ind with | _ b =>
    induction z using ind with | _ c => induction w using ind with | _ d =>
    change a.1.cod = b.1.dom at hxy; change c.1.cod = d.1.dom at hzw
    exact (congrArg₂ _ (qcomp_mk hxy) (qcomp_mk hzw)).trans
      ((sound (.tensor_comp hxy hzw)).trans (qcomp_mk _).symm)

/-- Generator morphism in `FreeStrictTensorCat` associated to an edge `e : E`. -/
@[expose] def of (e : E) : FreeStrictTensorCat src tgt := mk ⟨.of e, trivial⟩

@[simp] theorem dom_of (e : E) : NatCat.dom (of (src := src) (tgt := tgt) e) = src e := rfl

@[simp] theorem cod_of (e : E) : NatCat.cod (of (src := src) (tgt := tgt) e) = tgt e := rfl

@[simp] theorem comp_mk {a b : RawTensorExpr.WFExpr src tgt} (h : a.1.cod = b.1.dom) :
    NatCat.comp (mk a) (mk b) h = mk (RawTensorExpr.wfComp a b h) := qcomp_mk h

@[simp] theorem tensor_mk (a b : RawTensorExpr.WFExpr src tgt) :
    StrictNatTensorCat.tensor (mk a) (mk b) = mk (RawTensorExpr.wfTensor a b) := rfl

@[elab_as_elim] theorem term_induction {P : FreeStrictTensorCat src tgt → Prop}
    (idMor : ∀ n, P (NatCat.idMor n)) (of : ∀ e, P (of e))
    (comp : ∀ {x y} (h : NatCat.cod x = NatCat.dom y), P x → P y → P (NatCat.comp x y h))
    (tensor : ∀ x y, P x → P y → P (StrictNatTensorCat.tensor x y))
    (x : FreeStrictTensorCat src tgt) : P x := ind (fun ⟨t, ht⟩ ↦ by
  induction t with
  | idMor n => exact idMor n | of e => exact of e
  | comp s t ihs iht =>
    exact (comp_mk (a := ⟨s, ht.1⟩) (b := ⟨t, ht.2.1⟩) ht.2.2) ▸ comp ht.2.2 (ihs ht.1) (iht ht.2.1)
  | tensor s t ihs iht => exact tensor (mk ⟨s, ht.1⟩) (mk ⟨t, ht.2⟩) (ihs ht.1) (iht ht.2)) x

/-- Recursive evaluator of well-formed raw tensor expressions into any `StrictNatTensorCat`. -/
@[expose] def evalRaw {C : Type v} [StrictNatTensorCat C] (f : E → C)
    (hdom : ∀ e, NatCat.dom (f e) = src e) (hcod : ∀ e, NatCat.cod (f e) = tgt e) :
    ∀ (t : RawTensorExpr src tgt), t.wf → { c : C // NatCat.dom c = t.dom ∧ NatCat.cod c = t.cod }
  | .idMor n, _ => ⟨NatCat.idMor n, NatCat.dom_idMor n, NatCat.cod_idMor n⟩
  | .of e, _ => ⟨f e, hdom e, hcod e⟩
  | .comp s t, ⟨hs, ht, hst⟩ =>
    let rs := evalRaw f hdom hcod s hs; let rt := evalRaw f hdom hcod t ht
    ⟨NatCat.comp rs.1 rt.1 (rs.2.2.trans (hst.trans rt.2.1.symm)),
      (NatCat.dom_comp _).trans rs.2.1, (NatCat.cod_comp _).trans rt.2.2⟩
  | .tensor s t, ⟨hs, ht⟩ => let rs := evalRaw f hdom hcod s hs; let rt := evalRaw f hdom hcod t ht
    ⟨StrictNatTensorCat.tensor rs.1 rt.1, by simp [RawTensorExpr.dom, rs.2.1, rt.2.1],
      by simp [RawTensorExpr.cod, rs.2.2, rt.2.2]⟩

theorem evalRaw_rel {C : Type v} [StrictNatTensorCat C] (f : E → C)
    (hdom : ∀ e, NatCat.dom (f e) = src e) (hcod : ∀ e, NatCat.cod (f e) = tgt e)
    {a b : RawTensorExpr.WFExpr src tgt} (h : RawTensorExpr.TensorAxRel a b) :
    (evalRaw f hdom hcod a.1 a.2).1 = (evalRaw f hdom hcod b.1 b.2).1 := by
  induction h with
  | refl _ => rfl | symm _ ih => exact ih.symm | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_left _ _ _ _ ih => exact NatCat.comp_congr rfl ih _ _
  | comp_right _ _ _ _ ih => exact NatCat.comp_congr ih rfl _ _
  | tensor_left _ _ ih | tensor_right _ _ ih => simp [RawTensorExpr.wfTensor, evalRaw, ih]
  | idMor_comp a => exact (NatCat.comp_congr (congrArg NatCat.idMor
      (evalRaw f hdom hcod a.1 a.2).2.1.symm) rfl _ _).trans (NatCat.idMor_comp _)
  | comp_idMor a => exact (NatCat.comp_congr rfl (congrArg NatCat.idMor
      (evalRaw f hdom hcod a.1 a.2).2.2.symm) _ _).trans (NatCat.comp_idMor _)
  | comp_assoc _ _ => exact NatCat.comp_assoc _ _
  | tensor_assoc _ _ _ => exact StrictNatTensorCat.tensor_assoc _ _ _
  | idMor_zero_tensor _ => exact StrictNatTensorCat.idMor_zero_tensor _
  | tensor_idMor_zero _ => exact StrictNatTensorCat.tensor_idMor_zero _
  | idMor_tensor_idMor m n => exact StrictNatTensorCat.idMor_tensor_idMor m n
  | tensor_comp _ _ => exact StrictNatTensorCat.tensor_comp _ _

/-- Universal lift of an edge interpretation `f : E → C` to a `StrictNatTensorHom`. -/
@[expose] def lift {C : Type v} [StrictNatTensorCat C] (f : E → C)
    (hdom : ∀ e, NatCat.dom (f e) = src e) (hcod : ∀ e, NatCat.cod (f e) = tgt e) :
    StrictNatTensorHom (FreeStrictTensorCat src tgt) C :=
  ⟨⟨@Quotient.lift _ C (RawTensorExpr.setoid E src tgt)
      (fun a ↦ (evalRaw f hdom hcod a.1 a.2).1) (fun _ _ ↦ evalRaw_rel f hdom hcod),
    ind fun a ↦ (evalRaw f hdom hcod a.1 a.2).2.1, ind fun a ↦ (evalRaw f hdom hcod a.1 a.2).2.2,
    fun _ ↦ rfl, fun {x y} h ↦ by
      induction x using ind with | _ a => induction y using ind with | _ b =>
      change a.1.cod = b.1.dom at h; rw [comp_mk h]; rfl⟩,
    fun x y ↦ ind (fun _ ↦ ind (fun _ ↦ rfl) y) x⟩

@[simp] theorem lift_of {C : Type v} [StrictNatTensorCat C] (f : E → C)
    (hdom : ∀ e, NatCat.dom (f e) = src e) (hcod : ∀ e, NatCat.cod (f e) = tgt e) (e : E) :
    lift f hdom hcod (of e) = f e := rfl

theorem lift_unique {C : Type v} [StrictNatTensorCat C] (f : E → C)
    (hdom : ∀ e, NatCat.dom (f e) = src e) (hcod : ∀ e, NatCat.cod (f e) = tgt e)
    (Φ : StrictNatTensorHom (FreeStrictTensorCat src tgt) C) (hΦ : ∀ e, Φ (of e) = f e) :
    Φ = lift f hdom hcod := by
  ext x; induction x using term_induction with
  | idMor n => rw [Φ.map_idMor, (lift f hdom hcod).map_idMor] | of e => rw [hΦ, lift_of]
  | comp h ihx ihy =>
    rw [Φ.map_comp h, (lift f hdom hcod).map_comp h]; exact NatCat.comp_congr ihx ihy _ _
  | tensor x y ihx ihy => rw [Φ.map_tensor, (lift f hdom hcod).map_tensor, ihx, ihy]
end FreeStrictTensorCat
/-- `C` has tensor presentation `TCat⟨E : Ξ⟩` via `Φ` when `Φ` is surjective with kernel
`tensorConGen Ξ`. -/
@[expose] def HasTensorCatPresentation {E : Type u} {C : Type v} [StrictNatTensorCat C]
    (src tgt : E → ℕ) (Ξ : Set (FreeStrictTensorCat src tgt × FreeStrictTensorCat src tgt))
    (Φ : StrictNatTensorHom (FreeStrictTensorCat src tgt) C) : Prop :=
  Function.Surjective Φ ∧ ∀ u v : FreeStrictTensorCat src tgt, Φ u = Φ v ↔ tensorConGen Ξ u v

theorem hasTensorCatPresentation_def {E : Type u} {C : Type v} [StrictNatTensorCat C]
    (src tgt : E → ℕ) (Ξ : Set (FreeStrictTensorCat src tgt × FreeStrictTensorCat src tgt))
    (Φ : StrictNatTensorHom (FreeStrictTensorCat src tgt) C) :
    HasTensorCatPresentation src tgt Ξ Φ = (Function.Surjective Φ ∧
      ∀ u v : FreeStrictTensorCat src tgt, Φ u = Φ v ↔ tensorConGen Ξ u v) := rfl

theorem HasTensorCatPresentation.wf {E : Type u} {C : Type v} [StrictNatTensorCat C]
    {src tgt : E → ℕ} {Ξ : Set (FreeStrictTensorCat src tgt × FreeStrictTensorCat src tgt)}
    {Φ : StrictNatTensorHom (FreeStrictTensorCat src tgt) C}
    (hΦ : HasTensorCatPresentation src tgt Ξ Φ) :
    ∀ p ∈ Ξ, NatCat.dom p.1 = NatCat.dom p.2 ∧ NatCat.cod p.1 = NatCat.cod p.2 := fun p hp ↦ by
  have heq := (hΦ.2 p.1 p.2).mpr (tensorConGen.of hp)
  exact ⟨by rw [← Φ.map_dom p.1, ← Φ.map_dom p.2, heq],
    by rw [← Φ.map_cod p.1, ← Φ.map_cod p.2, heq]⟩

/-- Equivalence `StrictNatTensorQuotient (tensorConGen Ξ) ≃ C` induced by a presentation. -/
noncomputable def HasTensorCatPresentation.quotientEquiv {E : Type u} {C : Type v}
    [StrictNatTensorCat C] {src tgt : E → ℕ}
    {Ξ : Set (FreeStrictTensorCat src tgt × FreeStrictTensorCat src tgt)}
    {Φ : StrictNatTensorHom (FreeStrictTensorCat src tgt) C}
    (hΦ : HasTensorCatPresentation src tgt Ξ Φ) :
    StrictNatTensorEquiv (StrictNatTensorQuotient (tensorConGen_isStrictNatTensorCon hΦ.wf)) C :=
  let hr := tensorConGen_isStrictNatTensorCon hΦ.wf
  ⟨StrictNatTensorQuotient.lift hr Φ (fun _ _ h ↦ (hΦ.2 _ _).mpr h),
    fun c ↦ StrictNatTensorQuotient.mk hr (hΦ.1 c).choose, StrictNatTensorQuotient.ind hr fun u ↦
      (StrictNatTensorQuotient.eq_iff hr).mpr ((hΦ.2 _ _).mp (hΦ.1 (Φ u)).choose_spec),
    fun c ↦ (hΦ.1 c).choose_spec⟩

/-- Paths from `m` to `n` in a digraph with vertex set `ℕ` and edge type `E`. -/
inductive FreeNatPath {E : Type u} (src tgt : E → ℕ) : ℕ → ℕ → Type u
  | nil (n : ℕ) : FreeNatPath src tgt n n
  | cons {m : ℕ} (e : E) (p : FreeNatPath src tgt m (src e)) : FreeNatPath src tgt m (tgt e)

/-- The free `ℕ`-object category `Γ*` generated by a digraph `(E, src, tgt)`. -/
@[ext] structure FreeNatCat {E : Type u} (src tgt : E → ℕ) : Type u where
  /-- Source object of the path. -/
  dom : ℕ
  /-- Target object of the path. -/
  cod : ℕ
  /-- Directed path from `dom` to `cod`. -/
  path : FreeNatPath src tgt dom cod
namespace FreeNatCat
variable {E : Type u} {src tgt : E → ℕ}
/-- Concatenation of paths in `FreeNatPath`. -/
@[expose] def pathComp {m k : ℕ} (p : FreeNatPath src tgt m k) :
    ∀ {n : ℕ}, FreeNatPath src tgt k n → FreeNatPath src tgt m n
  | _, .nil _ => p | _, .cons e q => .cons e (pathComp p q)

instance : NatCat (FreeNatCat src tgt) where
  dom := FreeNatCat.dom; cod := FreeNatCat.cod; idMor n := ⟨n, n, .nil n⟩
  comp a b h := ⟨a.dom, b.cod, pathComp a.path (h.symm ▸ b.path)⟩
  dom_idMor _ := rfl; cod_idMor _ := rfl; dom_comp _ := rfl; cod_comp _ := rfl
  idMor_comp := fun ⟨_, _, p⟩ ↦ by
    congr 1; induction p with | nil => rfl | cons _ _ ih => exact congrArg (FreeNatPath.cons _) ih
  comp_idMor := fun ⟨_, _, _⟩ ↦ rfl
  comp_assoc {a b c} hab hbc := by
    rcases a with ⟨ad, ac, ap⟩; rcases b with ⟨bd, bc, bp⟩; rcases c with ⟨cd, cc, cp⟩
    dsimp at hab hbc; subst hab hbc; congr 1
    induction cp with | nil => rfl | cons _ _ ih => exact congrArg (FreeNatPath.cons _) ih

/-- Single-edge morphism in `FreeNatCat` associated to `e : E`. -/
@[expose] def of (e : E) : FreeNatCat src tgt := ⟨src e, tgt e, .cons e (.nil (src e))⟩

@[simp] theorem dom_of (e : E) : NatCat.dom (of (src := src) (tgt := tgt) e) = src e := rfl

@[simp] theorem cod_of (e : E) : NatCat.cod (of (src := src) (tgt := tgt) e) = tgt e := rfl

@[simp] theorem comp_of {m : ℕ} {e : E} (p : FreeNatPath src tgt m (src e)) :
    NatCat.comp ⟨m, src e, p⟩ (of e) rfl = ⟨m, tgt e, .cons e p⟩ := rfl

/-- Recursive evaluator of directed paths into any `NatCat`. -/
@[expose] def liftGo {C : Type v} [NatCat C] (f : E → C) (hdom : ∀ e, NatCat.dom (f e) = src e)
    (hcod : ∀ e, NatCat.cod (f e) = tgt e) {m : ℕ} :
    ∀ {n : ℕ}, FreeNatPath src tgt m n → { c : C // NatCat.dom c = m ∧ NatCat.cod c = n }
  | _, .nil _ => ⟨NatCat.idMor m, NatCat.dom_idMor m, NatCat.cod_idMor m⟩
  | _, .cons e p => let r := liftGo f hdom hcod p
    ⟨NatCat.comp r.1 (f e) (r.2.2.trans (hdom e).symm),
      (NatCat.dom_comp _).trans r.2.1, (NatCat.cod_comp _).trans (hcod e)⟩

/-- Universal lift of an edge interpretation `f : E → C` to a `NatCatHom` out of `FreeNatCat`. -/
@[expose] def lift {C : Type v} [NatCat C] (f : E → C) (hdom : ∀ e, NatCat.dom (f e) = src e)
    (hcod : ∀ e, NatCat.cod (f e) = tgt e) : NatCatHom (FreeNatCat src tgt) C :=
  ⟨fun a ↦ (liftGo f hdom hcod a.path).1, fun a ↦ (liftGo f hdom hcod a.path).2.1,
    fun a ↦ (liftGo f hdom hcod a.path).2.2, fun _ ↦ rfl, fun {a b} h ↦ by
      rcases a with ⟨ad, ac, ap⟩; rcases b with ⟨bd, bc, bp⟩
      dsimp only [NatCat.cod, NatCat.dom] at h; subst h; induction bp with
      | nil =>
        exact ((NatCat.comp_congr rfl (congrArg NatCat.idMor
          (liftGo f hdom hcod ap).2.2.symm) _ _).trans (NatCat.comp_idMor _)).symm
      | cons e q ih =>
        simp only [liftGo]; rw [← NatCat.comp_assoc]; exact NatCat.comp_congr ih rfl _ _⟩

@[simp] theorem lift_of {C : Type v} [NatCat C] (f : E → C)
    (hdom : ∀ e, NatCat.dom (f e) = src e) (hcod : ∀ e, NatCat.cod (f e) = tgt e) (e : E) :
    lift f hdom hcod (of e) = f e :=
  (NatCat.comp_congr (congrArg NatCat.idMor (hdom e).symm) rfl _ _).trans (NatCat.idMor_comp _)

theorem lift_unique {C : Type v} [NatCat C] (f : E → C)
    (hdom : ∀ e, NatCat.dom (f e) = src e) (hcod : ∀ e, NatCat.cod (f e) = tgt e)
    (φ : NatCatHom (FreeNatCat src tgt) C) (hφ : ∀ e, φ (of e) = f e) : φ = lift f hdom hcod := by
  ext ⟨d, c, p⟩; induction p with
  | nil => exact (φ.map_idMor d).trans ((lift f hdom hcod).map_idMor d).symm
  | cons e q ih => rw [← comp_of q, φ.map_comp rfl, (lift f hdom hcod).map_comp rfl]; exact
      NatCat.comp_congr ih ((hφ e).trans (lift_of f hdom hcod e).symm) _ _
end FreeNatCat
/-- `C` has presentation `Cat⟨E : Ω⟩` via `φ` iff `φ` is surjective with kernel `natCatConGen Ω`. -/
@[expose] def HasNatCatPresentation {E : Type u} {C : Type v} [NatCat C] (src tgt : E → ℕ)
    (Ω : Set (FreeNatCat src tgt × FreeNatCat src tgt))
    (φ : NatCatHom (FreeNatCat src tgt) C) : Prop :=
  Function.Surjective φ ∧ ∀ u v : FreeNatCat src tgt, φ u = φ v ↔ natCatConGen Ω u v

theorem hasNatCatPresentation_def {E : Type u} {C : Type v} [NatCat C] (src tgt : E → ℕ)
    (Ω : Set (FreeNatCat src tgt × FreeNatCat src tgt)) (φ : NatCatHom (FreeNatCat src tgt) C) :
    HasNatCatPresentation src tgt Ω φ =
      (Function.Surjective φ ∧ ∀ u v : FreeNatCat src tgt, φ u = φ v ↔ natCatConGen Ω u v) := rfl

theorem HasNatCatPresentation.wf {E : Type u} {C : Type v} [NatCat C] {src tgt : E → ℕ}
    {Ω : Set (FreeNatCat src tgt × FreeNatCat src tgt)} {φ : NatCatHom (FreeNatCat src tgt) C}
    (hφ : HasNatCatPresentation src tgt Ω φ) :
    ∀ p ∈ Ω, NatCat.dom p.1 = NatCat.dom p.2 ∧ NatCat.cod p.1 = NatCat.cod p.2 := fun p hp ↦ by
  have heq := (hφ.2 p.1 p.2).mpr (natCatConGen.of hp)
  exact ⟨by rw [← φ.map_dom p.1, ← φ.map_dom p.2, heq],
    by rw [← φ.map_cod p.1, ← φ.map_cod p.2, heq]⟩

/-- Equivalence `NatCatQuotient (natCatConGen Ω) ≃ C` induced by a presentation. -/
noncomputable def HasNatCatPresentation.quotientEquiv {E : Type u} {C : Type v} [NatCat C]
    {src tgt : E → ℕ} {Ω : Set (FreeNatCat src tgt × FreeNatCat src tgt)}
    {φ : NatCatHom (FreeNatCat src tgt) C} (hφ : HasNatCatPresentation src tgt Ω φ) :
    NatCatEquiv (NatCatQuotient (natCatConGen_isNatCatCon hφ.wf)) C :=
  let hr := natCatConGen_isNatCatCon hφ.wf
  ⟨NatCatQuotient.lift hr φ (fun _ _ h ↦ (hφ.2 _ _).mpr h),
    fun c ↦ NatCatQuotient.mk hr (hφ.1 c).choose, NatCatQuotient.ind hr fun u ↦
      (NatCatQuotient.eq_iff hr).mpr ((hφ.2 _ _).mp (hφ.1 (φ u)).choose_spec),
    fun c ↦ (hφ.1 c).choose_spec⟩
end FreeCategories
end PaperLib.CategoryTheory
