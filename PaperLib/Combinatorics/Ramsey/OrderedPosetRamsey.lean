module

public import PaperLib.Combinatorics.Ramsey.GrahamRothschild
public import PaperLib.Order.Extension.LinearExtension
public import Mathlib.Order.PiLex

/-!
# Ordered Posets with Linear Extensions and the Arman--Rödl Ramsey Theorem

Partially ordered sets equipped with linear extensions (`Order.LinearExtensionOrder`), embeddings
simultaneously preserving the poset order and the chosen linear extensions
(`Order.OrderedPosetEmbedding`), subset copies (`Order.LinearExtensionOrder.IsOrderedCopy`),
proper-upper-set embeddings into lexicographic Boolean cubes, echelon parameter-word lifting, and
the Arman--Rödl Ramsey theorem (`[ArmanRodl17, Theorem 6]`, *Electron. J. Combin.* 24(4) (2017),
P4.36) under standard Lean axioms.

## Main declarations

- `Order.LinearExtensionOrder`, `Order.LinearExtensionOrder.ofLinearOrder`,
  `Order.LinearExtensionOrder.ofEquiv`, `Order.LinearExtensionOrder.enumEquiv`,
  `Order.LinearExtensionOrder.nonempty`, `Order.LinearExtensionOrder.boolCube`: linear extensions as
  orders, uniqueness on chains, bijection bridges, finite existence, and lexicographic Boolean
  cubes.
- `Order.OrderedPosetEmbedding`, `Combinatorics.ParamWord.orderedPosetEmbedding`,
  `Order.LinearExtensionOrder.IsOrderedCopy`, `Order.OrderedPosetEmbedding.imageEquiv`,
  `Order.LinearExtensionOrder.isOrderedCopy_ofLinearOrder_iff`,
  `Order.LinearExtensionOrder.isOrderedCopy_fin_iff`,
  `Order.LinearExtensionOrder.nonempty_orderIso_of_isOrderedCopy`: ordered-poset embeddings,
  parameter-word embeddings, subset copies, rigidity equivalence, chain characterization, and
  induced order isomorphisms.
- `Order.ProperUpperSet`, `Order.LinearExtensionOrder.cubeEmbedding`,
  `Order.OrderedPosetEmbedding.echelonLift`,
  `Order.OrderedPosetEmbedding.orderedPosetEmbedding_echelonLift_comp_cubeEmbedding`: proper upper
  sets, Boolean cube embedding, and parameter-word lifting.
- `Order.exists_orderedPoset_ramsey_boolCube`, `Order.exists_orderedPoset_ramsey`,
  `Order.exists_orderedPoset_ramsey_copy`: the Arman--Rödl Ramsey theorem for finite ordered posets.
-/

@[expose] public section

namespace Order

/-! ### 1. Linear Extensions as Orders (`LinearExtensionOrder`) -/

/-- A linear extension on a partially ordered type `P` bundled as an explicit `LinearOrder P`
extending the underlying partial order `x ≤ y`. -/
structure LinearExtensionOrder (P : Type*) [PartialOrder P] where
  /-- The underlying total order on `P`. -/
  toLinearOrder : LinearOrder P
  /-- Monotonicity of the identity from the partial order on `P` to `toLinearOrder`. -/
  le_of_le : ∀ ⦃x y : P⦄, x ≤ y → @LE.le P toLinearOrder.toLE x y

namespace LinearExtensionOrder

section Basic
variable {P : Type*} [PartialOrder P]

/-- Weak inequality `x ≼ y` in the linear extension `LP`. -/
def le (LP : LinearExtensionOrder P) (x y : P) : Prop := @LE.le P LP.toLinearOrder.toLE x y

/-- Strict inequality `x ≺ y` in the linear extension `LP`. -/
def lt (LP : LinearExtensionOrder P) (x y : P) : Prop := @LT.lt P LP.toLinearOrder.toLT x y

lemma le_def (LP : LinearExtensionOrder P) (x y : P) :
    LP.le x y = @LE.le P LP.toLinearOrder.toLE x y := rfl

lemma lt_def (LP : LinearExtensionOrder P) (x y : P) :
    LP.lt x y = @LT.lt P LP.toLinearOrder.toLT x y := rfl

/-- Computable decidability of `LP.le`. -/
instance instDecidableRelLe (LP : LinearExtensionOrder P) : DecidableRel LP.le :=
  LP.toLinearOrder.toDecidableLE

/-- Computable decidability of `LP.lt`. -/
instance instDecidableRelLt (LP : LinearExtensionOrder P) : DecidableRel LP.lt :=
  LP.toLinearOrder.toDecidableLT

/-- Two linear extensions on `P` are equal if and only if they agree on weak inequalities. -/
@[ext] theorem ext {L₁ L₂ : LinearExtensionOrder P} (h : ∀ x y : P, L₁.le x y ↔ L₂.le x y) :
    L₁ = L₂ := by cases L₁; cases L₂; congr; ext x y; exact h x y

@[simp] theorem le_refl (LP : LinearExtensionOrder P) (x : P) : LP.le x x :=
  LP.toLinearOrder.le_refl x

theorem le_trans {LP : LinearExtensionOrder P} {x y z : P} :
    LP.le x y → LP.le y z → LP.le x z := LP.toLinearOrder.le_trans x y z

theorem le_antisymm {LP : LinearExtensionOrder P} {x y : P} :
    LP.le x y → LP.le y x → x = y := LP.toLinearOrder.le_antisymm x y

theorem le_total (LP : LinearExtensionOrder P) (x y : P) : LP.le x y ∨ LP.le y x :=
  LP.toLinearOrder.le_total x y

@[grind =] theorem lt_iff_le_not_ge {LP : LinearExtensionOrder P} {x y : P} :
    LP.lt x y ↔ LP.le x y ∧ ¬ LP.le y x := LP.toLinearOrder.lt_iff_le_not_ge x y

theorem lt_iff_le_and_ne {LP : LinearExtensionOrder P} {x y : P} :
    LP.lt x y ↔ LP.le x y ∧ x ≠ y := @ _root_.lt_iff_le_and_ne P LP.toLinearOrder.toPartialOrder x y

@[simp] theorem lt_irrefl (LP : LinearExtensionOrder P) (x : P) : ¬ LP.lt x x :=
  @ _root_.lt_irrefl P LP.toLinearOrder.toPreorder x

@[simp, grind =] theorem not_le {LP : LinearExtensionOrder P} {x y : P} :
    ¬ LP.le x y ↔ LP.lt y x := @ _root_.not_le P LP.toLinearOrder x y

@[simp, grind =] theorem not_lt {LP : LinearExtensionOrder P} {x y : P} :
    ¬ LP.lt x y ↔ LP.le y x := @ _root_.not_lt P LP.toLinearOrder x y

theorem ne_of_lt {LP : LinearExtensionOrder P} {x y : P} (h : LP.lt x y) : x ≠ y :=
  (LP.lt_iff_le_and_ne.mp h).2

theorem lt_trans {LP : LinearExtensionOrder P} {x y z : P} :
    LP.lt x y → LP.lt y z → LP.lt x z := @ _root_.lt_trans P LP.toLinearOrder.toPreorder x y z

theorem lt_of_le_of_lt {LP : LinearExtensionOrder P} {x y z : P} :
    LP.le x y → LP.lt y z → LP.lt x z :=
  @ _root_.lt_of_le_of_lt P LP.toLinearOrder.toPreorder x y z

theorem eq_or_lt_of_le {LP : LinearExtensionOrder P} {x y : P} (h : LP.le x y) :
    x = y ∨ LP.lt x y := @ _root_.eq_or_lt_of_le P LP.toLinearOrder.toPartialOrder x y h

/-- Strict inequality in the poset `P` implies strict inequality in `LP`. -/
theorem lt_of_lt (LP : LinearExtensionOrder P) {x y : P} (h : x < y) : LP.lt x y :=
  LP.lt_iff_le_and_ne.mpr ⟨LP.le_of_le h.le, h.ne⟩

/-- Pull back a `LinearExtensionOrder P` to `Q` along an injection `f : Q → P` mapping `(· ≤ ·)`
into `LP.le`. -/
def comap {Q : Type*} [PartialOrder Q] (LP : LinearExtensionOrder P) (f : Q → P)
    (hf : Function.Injective f) (hle : ∀ ⦃x y : Q⦄, x ≤ y → LP.le (f x) (f y)) :
    LinearExtensionOrder Q where
  toLinearOrder :=
    { le := fun x y ↦ LP.le (f x) (f y), lt := fun x y ↦ LP.lt (f x) (f y)
      le_refl := fun x ↦ LP.le_refl (f x), le_trans := fun _ _ _ ↦ LP.le_trans
      lt_iff_le_not_ge := fun _ _ ↦ LP.lt_iff_le_not_ge
      le_antisymm := fun _ _ h₁ h₂ ↦ hf (LP.le_antisymm h₁ h₂)
      le_total := fun x y ↦ LP.le_total (f x) (f y)
      toDecidableLE := fun x y ↦ LP.instDecidableRelLe (f x) (f y) }
  le_of_le := hle

@[simp, grind =] lemma comap_le_iff {Q : Type*} [PartialOrder Q] (LP : LinearExtensionOrder P)
    (f : Q → P) (hf : Function.Injective f) (hle : ∀ ⦃x y : Q⦄, x ≤ y → LP.le (f x) (f y))
    {x y : Q} : (LP.comap f hf hle).le x y ↔ LP.le (f x) (f y) := Iff.rfl

@[simp, grind =] lemma comap_lt_iff {Q : Type*} [PartialOrder Q] (LP : LinearExtensionOrder P)
    (f : Q → P) (hf : Function.Injective f) (hle : ∀ ⦃x y : Q⦄, x ≤ y → LP.le (f x) (f y))
    {x y : Q} : (LP.comap f hf hle).lt x y ↔ LP.lt (f x) (f y) := Iff.rfl

/-- Restrict a `LinearExtensionOrder P` to any subset `s : Set P`. -/
def subtype (LP : LinearExtensionOrder P) (s : Set P) : LinearExtensionOrder s :=
  LP.comap Subtype.val Subtype.val_injective fun _ _ h ↦ LP.le_of_le h

@[simp, grind =] lemma subtype_le_iff (LP : LinearExtensionOrder P) (s : Set P) {x y : s} :
    (LP.subtype s).le x y ↔ LP.le x.1 y.1 := Iff.rfl

@[simp, grind =] lemma subtype_lt_iff (LP : LinearExtensionOrder P) (s : Set P) {x y : s} :
    (LP.subtype s).lt x y ↔ LP.lt x.1 y.1 := Iff.rfl

end Basic

section OfLinearOrder

/-- Every linear order `α` is canonically a linear extension of itself. -/
def ofLinearOrder (α : Type*) [LinearOrder α] : LinearExtensionOrder α :=
  ⟨‹LinearOrder α›, fun _ _ h ↦ h⟩

@[grind =] lemma ofLinearOrder_le_iff {α : Type*} [LinearOrder α] {x y : α} :
    (ofLinearOrder α).le x y ↔ x ≤ y := Iff.rfl

@[grind =] lemma ofLinearOrder_lt_iff {α : Type*} [LinearOrder α] {x y : α} :
    (ofLinearOrder α).lt x y ↔ x < y := Iff.rfl

/-- On a linear order `α`, every linear extension `L` coincides with the ambient order. -/
@[simp, grind =] theorem le_iff_of_linearOrder {α : Type*} [LinearOrder α]
    (L : LinearExtensionOrder α) {x y : α} : L.le x y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ L.le_of_le h⟩
  by_contra! hlt; exact L.lt_irrefl x (L.lt_of_le_of_lt h (L.lt_of_lt hlt))

@[simp, grind =] theorem lt_iff_of_linearOrder {α : Type*} [LinearOrder α]
    (L : LinearExtensionOrder α) {x y : α} : L.lt x y ↔ x < y := by
  rw [L.lt_iff_le_not_ge, L.le_iff_of_linearOrder, L.le_iff_of_linearOrder,
    _root_.lt_iff_le_not_ge]

/-- Every linear order admits at most one linear extension. -/
instance instSubsingletonOfLinearOrder (α : Type*) [LinearOrder α] :
    Subsingleton (LinearExtensionOrder α) where
  allEq L₁ L₂ := ext fun _ _ ↦ L₁.le_iff_of_linearOrder.trans L₂.le_iff_of_linearOrder.symm

end OfLinearOrder

section EquivBridge

/-- Construct a `LinearExtensionOrder P` by pulling back `[LinearOrder α]` along `e.symm`. -/
def ofEquiv {α P : Type*} [LinearOrder α] [PartialOrder P] (e : α ≃ P)
    (he : e.IsLinearExtension) : LinearExtensionOrder P :=
  (ofLinearOrder α).comap e.symm e.symm.injective fun _ _ h ↦ he.symm_le_of_le h

@[simp, grind =] lemma ofEquiv_le_iff {α P : Type*} [LinearOrder α] [PartialOrder P] (e : α ≃ P)
    (he : e.IsLinearExtension) {x y : P} : (ofEquiv e he).le x y ↔ e.symm x ≤ e.symm y := Iff.rfl

@[simp, grind =] lemma ofEquiv_lt_iff {α P : Type*} [LinearOrder α] [PartialOrder P] (e : α ≃ P)
    (he : e.IsLinearExtension) {x y : P} : (ofEquiv e he).lt x y ↔ e.symm x < e.symm y := Iff.rfl

/-- Every finite poset `P` admits at least one linear extension `LinearExtensionOrder P`. -/
theorem nonempty (P : Type*) [PartialOrder P] [Finite P] : Nonempty (LinearExtensionOrder P) :=
  let ⟨e, he⟩ := Equiv.exists_isLinearExtension_natCard P; ⟨ofEquiv e he⟩

/-- `Nonempty` instance on `LinearExtensionOrder P` for any finite poset `P`. -/
instance instNonempty (P : Type*) [PartialOrder P] [Finite P] : Nonempty (LinearExtensionOrder P) :=
  nonempty P

section FintypeEnum
variable {P : Type*} [PartialOrder P] [Fintype P]

/-- Canonical strictly increasing enumeration `Fin (Fintype.card P) ≃ P` of `P` under `LP`. -/
def enumEquiv (LP : LinearExtensionOrder P) : Fin (Fintype.card P) ≃ P :=
  (@Fintype.orderIsoFinOfCardEq P LP.toLinearOrder _ _ rfl).toEquiv

@[simp, grind =] theorem enumEquiv_le_iff (LP : LinearExtensionOrder P)
    {r s : Fin (Fintype.card P)} : LP.le (LP.enumEquiv r) (LP.enumEquiv s) ↔ r ≤ s :=
  (@Fintype.orderIsoFinOfCardEq P LP.toLinearOrder _ _ rfl).map_rel_iff'

@[simp, grind =] theorem enumEquiv_lt_iff (LP : LinearExtensionOrder P)
    {r s : Fin (Fintype.card P)} : LP.lt (LP.enumEquiv r) (LP.enumEquiv s) ↔ r < s := by
  rw [LP.lt_iff_le_not_ge, LP.enumEquiv_le_iff, LP.enumEquiv_le_iff, _root_.lt_iff_le_not_ge]

@[simp, grind =] theorem enumEquiv_symm_le_iff (LP : LinearExtensionOrder P) {x y : P} :
    LP.enumEquiv.symm x ≤ LP.enumEquiv.symm y ↔ LP.le x y := by
  conv_rhs => rw [← LP.enumEquiv.apply_symm_apply x, ← LP.enumEquiv.apply_symm_apply y,
    LP.enumEquiv_le_iff]

@[simp, grind =] theorem enumEquiv_symm_lt_iff (LP : LinearExtensionOrder P) {x y : P} :
    LP.enumEquiv.symm x < LP.enumEquiv.symm y ↔ LP.lt x y := by
  rw [_root_.lt_iff_le_not_ge, LP.enumEquiv_symm_le_iff, LP.enumEquiv_symm_le_iff,
    LP.lt_iff_le_not_ge]

/-- Characterization of `LP.le` via the inverse enumeration `LP.enumEquiv.symm`. -/
theorem le_iff_enumEquiv_symm_le (LP : LinearExtensionOrder P) {x y : P} :
    LP.le x y ↔ LP.enumEquiv.symm x ≤ LP.enumEquiv.symm y := LP.enumEquiv_symm_le_iff.symm

/-- `LP.enumEquiv` is an unbundled linear extension of the poset `P`. -/
theorem isLinearExtension_enumEquiv (LP : LinearExtensionOrder P) :
    LP.enumEquiv.IsLinearExtension := fun _ _ h ↦ LP.enumEquiv_le_iff.mp (LP.le_of_le h)

@[simp] theorem ofEquiv_enumEquiv (LP : LinearExtensionOrder P) :
    ofEquiv LP.enumEquiv LP.isLinearExtension_enumEquiv = LP :=
  ext fun _ _ ↦ LP.enumEquiv_symm_le_iff

@[simp] theorem enumEquiv_ofEquiv (e : Fin (Fintype.card P) ≃ P) (he : e.IsLinearExtension) :
    (ofEquiv e he).enumEquiv = e := by
  let gIso : Fin (Fintype.card P) ≃o Fin (Fintype.card P) :=
    { toEquiv := (ofEquiv e he).enumEquiv.trans e.symm
      map_rel_iff' := fun {i j} ↦ by
        change e.symm ((ofEquiv e he).enumEquiv i) ≤ e.symm ((ofEquiv e he).enumEquiv j) ↔ i ≤ j
        rw [← ofEquiv_le_iff e he, enumEquiv_le_iff] }
  have hg : gIso = OrderIso.refl _ := Subsingleton.elim _ _
  ext i; have hi : e.symm ((ofEquiv e he).enumEquiv i) = i := congrArg (fun k ↦ k i) hg
  exact e.symm.injective (hi.trans (e.symm_apply_apply i).symm)

end FintypeEnum

/-- Canonical bijection between `LinearExtensionOrder P` and unbundled linear extensions. -/
def equivSubtypeIsLinearExtension (P : Type*) [PartialOrder P] [Fintype P] :
    LinearExtensionOrder P ≃ {e : Fin (Fintype.card P) ≃ P // e.IsLinearExtension} :=
  ⟨fun LP ↦ ⟨LP.enumEquiv, LP.isLinearExtension_enumEquiv⟩, fun e ↦ ofEquiv e.1 e.2,
   fun LP ↦ LP.ofEquiv_enumEquiv, fun e ↦ Subtype.ext (enumEquiv_ofEquiv e.1 e.2)⟩

/-- `LinearExtensionOrder P` is finite whenever `P` is finite. -/
instance instFinite (P : Type*) [PartialOrder P] [Finite P] : Finite (LinearExtensionOrder P) := by
  cases nonempty_fintype P; exact Finite.of_equiv _ (equivSubtypeIsLinearExtension P).symm

end EquivBridge

/-- Universe-lift a `LinearExtensionOrder P` to `ULift.{v} P`. -/
def ulift.{v, u} {P : Type u} [PartialOrder P] (LP : LinearExtensionOrder P) :
    LinearExtensionOrder (ULift.{v} P) :=
  LP.comap ULift.down ULift.down_injective fun _ _ h ↦ LP.le_of_le h

@[simp, grind =] lemma ulift_le_iff.{v, u} {P : Type u} [PartialOrder P]
    (LP : LinearExtensionOrder P) {x y : ULift.{v} P} :
    (LP.ulift.{v}).le x y ↔ LP.le x.down y.down := Iff.rfl

@[simp, grind =] lemma ulift_lt_iff.{v, u} {P : Type u} [PartialOrder P]
    (LP : LinearExtensionOrder P) {x y : ULift.{v} P} :
    (LP.ulift.{v}).lt x y ↔ LP.lt x.down y.down := Iff.rfl

/-- The canonical lexicographic linear extension on the Boolean hypercube `Fin n → Bool` equipped
with the coordinatewise product partial order, pulling back `Lex (Fin n → Bool)` via `toLex`. -/
noncomputable def boolCube (n : ℕ) : LinearExtensionOrder (Fin n → Bool) :=
  (ofLinearOrder (Lex (Fin n → Bool))).comap toLex toLex.injective fun v₁ v₂ h ↦ by
    change toLex v₁ ≤ toLex v₂; by_contra! hlt; obtain ⟨i, -, hi⟩ := hlt
    exact not_lt_of_ge (h i) hi

@[simp, grind =] lemma boolCube_le_iff {n : ℕ} {v₁ v₂ : Fin n → Bool} :
    (boolCube n).le v₁ v₂ ↔ toLex v₁ ≤ toLex v₂ := Iff.rfl

@[simp, grind =] lemma boolCube_lt_iff {n : ℕ} {v₁ v₂ : Fin n → Bool} :
    (boolCube n).lt v₁ v₂ ↔ toLex v₁ < toLex v₂ := Iff.rfl

end LinearExtensionOrder

/-! ### 2. Ordered-Poset Embeddings, Subset Copies, and Rigidity -/

/-- An ordered-poset embedding from `(A, LA)` into `(B, LB)` is a poset order embedding
`toOrderEmbedding : A ↪o B` preserving and reflecting the linear extensions `LA` and `LB`. -/
structure OrderedPosetEmbedding {A B : Type*} [PartialOrder A] [PartialOrder B]
    (LA : LinearExtensionOrder A) (LB : LinearExtensionOrder B) where
  /-- Underlying poset order embedding `A ↪o B`. -/
  toOrderEmbedding : A ↪o B
  /-- Preservation and reflection of the linear extensions `LA` and `LB`. -/
  map_lin_le_iff' : ∀ {x y : A}, LA.le x y ↔ LB.le (toOrderEmbedding x) (toOrderEmbedding y)

namespace OrderedPosetEmbedding

variable {A B C D : Type*} [PartialOrder A] [PartialOrder B] [PartialOrder C] [PartialOrder D]
  {LA : LinearExtensionOrder A} {LB : LinearExtensionOrder B}
  {LC : LinearExtensionOrder C} {LD : LinearExtensionOrder D}

/-- `FunLike` instance coercing `OrderedPosetEmbedding LA LB` to functions `A → B`. -/
instance instFunLike : FunLike (OrderedPosetEmbedding LA LB) A B where
  coe f := f.toOrderEmbedding
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[simp, grind =] lemma coe_toOrderEmbedding (f : OrderedPosetEmbedding LA LB) :
    ⇑f.toOrderEmbedding = ⇑f := rfl

@[simp, grind =] lemma toOrderEmbedding_apply (f : OrderedPosetEmbedding LA LB) (x : A) :
    f.toOrderEmbedding x = f x := rfl

/-- Pointwise extensionality for `OrderedPosetEmbedding`. -/
@[ext] theorem ext {f g : OrderedPosetEmbedding LA LB} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every ordered-poset embedding is injective. -/
theorem injective (f : OrderedPosetEmbedding LA LB) : Function.Injective f :=
  f.toOrderEmbedding.injective

@[simp, grind =] lemma apply_eq_iff_eq (f : OrderedPosetEmbedding LA LB) {x y : A} :
    f x = f y ↔ x = y := f.injective.eq_iff

@[simp, grind =] theorem map_le_iff (f : OrderedPosetEmbedding LA LB) {x y : A} :
    f x ≤ f y ↔ x ≤ y := f.toOrderEmbedding.le_iff_le

@[simp, grind =] theorem map_lt_iff (f : OrderedPosetEmbedding LA LB) {x y : A} :
    f x < f y ↔ x < y := f.toOrderEmbedding.lt_iff_lt

@[simp, grind =] theorem map_lin_le_iff (f : OrderedPosetEmbedding LA LB) {x y : A} :
    LB.le (f x) (f y) ↔ LA.le x y := f.map_lin_le_iff'.symm

@[simp, grind =] theorem map_lin_lt_iff (f : OrderedPosetEmbedding LA LB) {x y : A} :
    LB.lt (f x) (f y) ↔ LA.lt x y := by
  rw [LB.lt_iff_le_not_ge, LA.lt_iff_le_not_ge, f.map_lin_le_iff, f.map_lin_le_iff]

/-- The identity ordered-poset embedding on `(A, LA)`. -/
def id (LA : LinearExtensionOrder A) : OrderedPosetEmbedding LA LA :=
  ⟨RelEmbedding.refl (· ≤ ·), Iff.rfl⟩

@[simp, grind =] lemma id_apply (LA : LinearExtensionOrder A) (x : A) : id LA x = x := rfl

/-- Composition of ordered-poset embeddings. -/
def comp (g : OrderedPosetEmbedding LB LC) (f : OrderedPosetEmbedding LA LB) :
    OrderedPosetEmbedding LA LC :=
  ⟨f.toOrderEmbedding.trans g.toOrderEmbedding, f.map_lin_le_iff'.trans g.map_lin_le_iff'⟩

@[simp, grind =] lemma comp_apply (g : OrderedPosetEmbedding LB LC)
    (f : OrderedPosetEmbedding LA LB) (x : A) : g.comp f x = g (f x) := rfl

/-- Associativity of `OrderedPosetEmbedding.comp`. -/
theorem comp_assoc (h : OrderedPosetEmbedding LC LD) (g : OrderedPosetEmbedding LB LC)
    (f : OrderedPosetEmbedding LA LB) : (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp, grind =] theorem id_comp (f : OrderedPosetEmbedding LA LB) : (id LB).comp f = f := rfl

@[simp, grind =] theorem comp_id (f : OrderedPosetEmbedding LA LB) : f.comp (id LA) = f := rfl

/-- Canonical ordered-poset embedding `P → ULift.{v} P` lifting universes. -/
def ulift.{v, u} {P : Type u} [PartialOrder P] (LP : LinearExtensionOrder P) :
    OrderedPosetEmbedding LP (LP.ulift.{v}) :=
  ⟨⟨⟨ULift.up, ULift.up_injective⟩, Iff.rfl⟩, Iff.rfl⟩

/-- Canonical inverse ordered-poset embedding `ULift.{v} P → P` lowering universes. -/
def uliftSymm.{v, u} {P : Type u} [PartialOrder P] (LP : LinearExtensionOrder P) :
    OrderedPosetEmbedding (LP.ulift.{v}) LP :=
  ⟨⟨⟨ULift.down, ULift.down_injective⟩, Iff.rfl⟩, Iff.rfl⟩

@[simp, grind =] lemma ulift_apply.{v, u} {P : Type u} [PartialOrder P]
    (LP : LinearExtensionOrder P) (x : P) : ulift.{v} LP x = ULift.up x := rfl

@[simp, grind =] lemma uliftSymm_apply.{v, u} {P : Type u} [PartialOrder P]
    (LP : LinearExtensionOrder P) (x : ULift.{v} P) : uliftSymm.{v} LP x = x.down := rfl

/-- Computable decidable equality on `OrderedPosetEmbedding LA LB` when `A` is a `Fintype`. -/
instance instDecidableEq [Fintype A] : DecidableEq (OrderedPosetEmbedding LA LB) :=
  let _ : DecidableEq B := LB.toLinearOrder.toDecidableEq; DFunLike.coe_injective.decidableEq

/-- Equivalence between `OrderedPosetEmbedding LA LB` and order/linear-order embeddings `A → B`. -/
def equivSubtype : OrderedPosetEmbedding LA LB ≃
    {f : A → B // (∀ x y : A, f x ≤ f y ↔ x ≤ y) ∧ (∀ x y : A, LA.le x y ↔ LB.le (f x) (f y))} :=
  ⟨fun f ↦ ⟨f, fun _ _ ↦ f.map_le_iff, fun _ _ ↦ f.map_lin_le_iff'⟩,
   fun f ↦ ⟨⟨⟨f.1, fun x y hxy ↦ LA.le_antisymm
     (f.2.2 x y |>.mpr (hxy ▸ LB.le_refl (f.1 x)))
     (f.2.2 y x |>.mpr (hxy ▸ LB.le_refl (f.1 x)))⟩, f.2.1 _ _⟩, f.2.2 _ _⟩,
   fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Computable `Fintype` instance on `OrderedPosetEmbedding LA LB` for finite decidable posets. -/
instance instFintype [Fintype A] [DecidableLE A] [Fintype B] [DecidableLE B] :
    Fintype (OrderedPosetEmbedding LA LB) :=
  let _ : DecidableEq A := LA.toLinearOrder.toDecidableEq; Fintype.ofEquiv _ equivSubtype.symm

/-- `OrderedPosetEmbedding LA LB` is finite whenever `A` and `B` are finite. -/
instance instFinite [Finite A] [Finite B] : Finite (OrderedPosetEmbedding LA LB) :=
  Finite.of_injective (⇑·) DFunLike.coe_injective

end OrderedPosetEmbedding

end Order

namespace Combinatorics.ParamWord

/-- Evaluation of a `d`-parameter word `w` of length `n` at a `d`-tuple `v : Fin d → α`. -/
def eval {α : Type*} {d n : ℕ} (w : ParamWord α d n) (v : Fin d → α) : Fin n → α :=
  fun i ↦ (w.idxFun i).elim _root_.id v

/-- Definitional characterization of `ParamWord.eval`. -/
lemma eval_def {α : Type*} {d n : ℕ} (w : ParamWord α d n) (v : Fin d → α) :
    w.eval v = fun i ↦ (w.idxFun i).elim _root_.id v := rfl

@[simp, grind =] lemma eval_apply {α : Type*} {d n : ℕ} (w : ParamWord α d n) (v : Fin d → α)
    (i : Fin n) : w.eval v i = (w.idxFun i).elim _root_.id v := rfl

@[simp, grind =] lemma eval_id {α : Type*} (d : ℕ) (v : Fin d → α) :
    (ParamWord.id α d).eval v = v := by ext i; simp [eval_apply]

/-- Evaluating a composite parameter word `w.comp u` equals iterating `w.eval` and `u.eval`. -/
theorem eval_comp {α : Type*} {d m n : ℕ} (w : ParamWord α m n) (u : ParamWord α d m)
    (v : Fin d → α) : (w.comp u).eval v = w.eval (u.eval v) := by
  ext i; rcases h : w.idxFun i with a | j <;> simp [h]

/-- Evaluation of `w : ParamWord α d n` is injective on `Fin d → α`. -/
theorem eval_injective {α : Type*} {d n : ℕ} (w : ParamWord α d n) :
    Function.Injective w.eval := by
  intro v₁ v₂ h
  ext j
  have hj : w.eval v₁ (w.firstOcc j) = w.eval v₂ (w.firstOcc j) := congrFun h (w.firstOcc j)
  simpa [eval_apply] using hj

/-- Componentwise order preservation and reflection for `ParamWord.eval` on preordered alphabets. -/
theorem eval_le_eval_iff {α : Type*} [Preorder α] {d n : ℕ} (w : ParamWord α d n)
    {v₁ v₂ : Fin d → α} : w.eval v₁ ≤ w.eval v₂ ↔ v₁ ≤ v₂ := by
  refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
  · have h' := h (w.firstOcc j)
    simpa [eval_apply] using h'
  · rcases hx : w.idxFun i with a | j
    · simp [eval_apply, hx]
    · simpa [eval_apply, hx] using h j

/-- Lexicographic order preservation and reflection for `ParamWord.eval` on linearly ordered
alphabets. -/
theorem toLex_eval_le_iff {α : Type*} [LinearOrder α] {d n : ℕ} (w : ParamWord α d n)
    {v₁ v₂ : Fin d → α} : toLex (w.eval v₁) ≤ toLex (w.eval v₂) ↔ toLex v₁ ≤ toLex v₂ := by
  have hlt_imp : ∀ {u₁ u₂ : Fin d → α}, toLex u₁ < toLex u₂ →
      toLex (w.eval u₁) < toLex (w.eval u₂) := by
    intro u₁ u₂ hlt
    obtain ⟨j₀, hpref, hj₀⟩ := hlt
    refine ⟨w.firstOcc j₀, fun i hi ↦ ?_, ?_⟩
    · rcases hx : w.idxFun i with a | j
      · simp [eval_apply, hx]
      · have hne : j ≠ j₀ := fun hjj ↦ w.idxFun_ne_inr_of_lt_firstOcc hi (hjj ▸ hx)
        have hnotgt : ¬ j₀ < j := by
          intro hgt
          obtain ⟨i', hi', hx'⟩ := w.asc hgt hx
          exact w.idxFun_ne_inr_of_lt_firstOcc (lt_trans hi' hi) hx'
        have hjlt : j < j₀ := lt_of_le_of_ne (not_lt.mp hnotgt) hne
        simpa [eval_apply, hx] using hpref j hjlt
    · simpa [eval_apply] using hj₀
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hgt
    exact not_lt_of_ge h (hlt_imp hgt)
  · rcases eq_or_lt_of_le h with heq | hlt
    · have : v₁ = v₂ := toLex.injective heq
      subst this; exact le_rfl
    · exact le_of_lt (hlt_imp hlt)

/-- Evaluating `w : Combinatorics.ParamWord Bool d n` induces an ordered-poset embedding between
the lexicographic Boolean cubes `boolCube d` and `boolCube n`. -/
noncomputable def orderedPosetEmbedding {d n : ℕ} (w : ParamWord Bool d n) :
    Order.OrderedPosetEmbedding (Order.LinearExtensionOrder.boolCube d)
      (Order.LinearExtensionOrder.boolCube n) :=
  ⟨⟨⟨w.eval, w.eval_injective⟩, w.eval_le_eval_iff⟩, w.toLex_eval_le_iff.symm⟩

private lemma orderedPosetEmbedding_apply_priv {d n : ℕ} (w : ParamWord Bool d n)
    (v : Fin d → Bool) : w.orderedPosetEmbedding v = w.eval v := rfl

@[simp, grind =] lemma orderedPosetEmbedding_apply {d n : ℕ} (w : ParamWord Bool d n)
    (v : Fin d → Bool) : w.orderedPosetEmbedding v = w.eval v :=
  orderedPosetEmbedding_apply_priv w v

@[simp, grind =] theorem orderedPosetEmbedding_id (d : ℕ) :
    (ParamWord.id Bool d).orderedPosetEmbedding =
      Order.OrderedPosetEmbedding.id (Order.LinearExtensionOrder.boolCube d) := by ext v; simp

/-- Functoriality of `Combinatorics.ParamWord.orderedPosetEmbedding` under word composition. -/
theorem orderedPosetEmbedding_comp {d m n : ℕ} (w : ParamWord Bool m n)
    (u : ParamWord Bool d m) :
    (ParamWord.comp w u).orderedPosetEmbedding =
      w.orderedPosetEmbedding.comp u.orderedPosetEmbedding := by
  ext v i
  simp only [orderedPosetEmbedding_apply, Order.OrderedPosetEmbedding.comp_apply]
  exact congrFun (w.eval_comp u v) i

end Combinatorics.ParamWord

namespace Order

section CopiesAndRigidity
variable {A B : Type*} [Fintype A] [PartialOrder A] [PartialOrder B]
  {LA : LinearExtensionOrder A} {LB : LinearExtensionOrder B}

/-- A finite subset `S : Finset B` is an ordered copy of `(A, LA)` inside `(B, LB)` if `S` is the
image of `Finset.univ` under some `f : OrderedPosetEmbedding LA LB`. -/
def LinearExtensionOrder.IsOrderedCopy (LA : LinearExtensionOrder A) (LB : LinearExtensionOrder B)
    (S : Finset B) : Prop :=
  ∃ f : OrderedPosetEmbedding LA LB, Finset.univ.map f.toOrderEmbedding.toEmbedding = S

lemma LinearExtensionOrder.isOrderedCopy_def (LA : LinearExtensionOrder A)
    (LB : LinearExtensionOrder B) (S : Finset B) : LA.IsOrderedCopy LB S =
      (∃ f : OrderedPosetEmbedding LA LB, Finset.univ.map f.toOrderEmbedding.toEmbedding = S) := rfl

@[grind =] lemma LinearExtensionOrder.isOrderedCopy_iff_map {S : Finset B} :
    LA.IsOrderedCopy LB S ↔
      ∃ f : OrderedPosetEmbedding LA LB, Finset.univ.map f.toOrderEmbedding.toEmbedding = S :=
  Iff.rfl

/-- Characterization of `LinearExtensionOrder.IsOrderedCopy` via `Finset.image`. -/
@[grind =] theorem LinearExtensionOrder.isOrderedCopy_iff_image [DecidableEq B] {S : Finset B} :
    LA.IsOrderedCopy LB S ↔ ∃ f : OrderedPosetEmbedding LA LB, Finset.univ.image f = S := by
  simp only [LinearExtensionOrder.IsOrderedCopy, Finset.map_eq_image, RelEmbedding.coe_toEmbedding,
    OrderedPosetEmbedding.coe_toOrderEmbedding]

/-- Every ordered copy `S` of `(A, LA)` in `(B, LB)` has cardinality `Fintype.card A`. -/
theorem LinearExtensionOrder.IsOrderedCopy.card_eq {S : Finset B} (hS : LA.IsOrderedCopy LB S) :
    S.card = Fintype.card A := by obtain ⟨f, rfl⟩ := hS; simp

/-- **Rigidity of ordered-poset embeddings**: two ordered-poset embeddings out of a finite ordered
poset `(A, LA)` with the same image subset in `B` are equal. -/
theorem OrderedPosetEmbedding.eq_of_map_univ_eq {f₁ f₂ : OrderedPosetEmbedding LA LB}
    (h : Finset.univ.map f₁.toOrderEmbedding.toEmbedding =
      Finset.univ.map f₂.toOrderEmbedding.toEmbedding) : f₁ = f₂ := by
  have hmem : ∀ b : B, (∃ a : A, f₁ a = b) ↔ (∃ a : A, f₂ a = b) := fun b ↦ by
    simpa only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding,
      OrderedPosetEmbedding.coe_toOrderEmbedding] using Finset.ext_iff.mp h b
  choose σ hσ using fun x : A ↦ (hmem (f₁ x)).mp ⟨x, rfl⟩
  choose τ hτ using fun y : A ↦ (hmem (f₂ y)).mpr ⟨y, rfl⟩
  let σEquiv : A ≃ A := ⟨σ, τ, fun x ↦ f₁.injective ((hτ (σ x)).trans (hσ x)),
    fun y ↦ f₂.injective ((hσ (τ y)).trans (hτ y))⟩
  let gIso : Fin (Fintype.card A) ≃o Fin (Fintype.card A) :=
    { toEquiv := LA.enumEquiv.trans (σEquiv.trans LA.enumEquiv.symm)
      map_rel_iff' := fun {i j} ↦ by
        change LA.enumEquiv.symm (σ (LA.enumEquiv i)) ≤
          LA.enumEquiv.symm (σ (LA.enumEquiv j)) ↔ i ≤ j
        rw [LA.enumEquiv_symm_le_iff, ← f₂.map_lin_le_iff, hσ, hσ, f₁.map_lin_le_iff,
          LA.enumEquiv_le_iff] }
  have hg : gIso = OrderIso.refl _ := Subsingleton.elim _ _
  ext x
  have hx : LA.enumEquiv.symm (σ (LA.enumEquiv (LA.enumEquiv.symm x))) = LA.enumEquiv.symm x :=
    congrArg (fun k ↦ k (LA.enumEquiv.symm x)) hg
  rw [Equiv.apply_symm_apply] at hx; rw [← hσ x, LA.enumEquiv.symm.injective hx]

/-- **Rigidity equivalence**: sending `f` to its image subset identifies `OrderedPosetEmbedding LA
LB` with `{S : Finset B // LA.IsOrderedCopy LB S}`. -/
noncomputable def OrderedPosetEmbedding.imageEquiv :
    OrderedPosetEmbedding LA LB ≃ {S : Finset B // LA.IsOrderedCopy LB S} where
  toFun f := ⟨Finset.univ.map f.toOrderEmbedding.toEmbedding, ⟨f, rfl⟩⟩
  invFun S := S.2.choose
  left_inv f :=
    have hp : LA.IsOrderedCopy LB (Finset.univ.map f.toOrderEmbedding.toEmbedding) := ⟨f, rfl⟩
    eq_of_map_univ_eq hp.choose_spec
  right_inv S := Subtype.ext S.2.choose_spec

@[simp, grind =] lemma OrderedPosetEmbedding.coe_imageEquiv (f : OrderedPosetEmbedding LA LB) :
    (OrderedPosetEmbedding.imageEquiv f).1 = Finset.univ.map f.toOrderEmbedding.toEmbedding := rfl

/-- **Forgetful induced-copy lemma**: every ordered copy `S : Finset B` of `(A, LA)` in `(B, LB)`
is order-isomorphic as an induced subposet `(S : Type*)` to `A`. -/
theorem LinearExtensionOrder.nonempty_orderIso_of_isOrderedCopy {S : Finset B}
    (hS : LA.IsOrderedCopy LB S) : Nonempty (A ≃o S) := by
  obtain ⟨f, hf⟩ := hS
  have hmem : ∀ a : A, f a ∈ S := fun a ↦ by
    rw [← hf]; exact Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩
  let g : A ↪o S := ⟨⟨fun a ↦ ⟨f a, hmem a⟩, fun _ _ h ↦ f.injective (congrArg Subtype.val h)⟩,
    fun {_ _} ↦ f.map_le_iff⟩
  refine ⟨RelIso.ofSurjective g fun y ↦ ?_⟩
  have hy : y.1 ∈ Finset.univ.map f.toOrderEmbedding.toEmbedding := by rw [hf]; exact y.2
  obtain ⟨a, -, ha⟩ := Finset.mem_map.mp hy; exact ⟨a, Subtype.ext ha⟩

end CopiesAndRigidity

/-- **Factorization through range inclusion**: if `h : OrderedPosetEmbedding LA LC` has range
contained in `Set.range g` for `g : OrderedPosetEmbedding LB LC`, then `h = g.comp f` for a unique
`f : OrderedPosetEmbedding LA LB`. -/
theorem OrderedPosetEmbedding.exists_comp_eq_of_range_subset {A B C : Type*} [PartialOrder A]
    [PartialOrder B] [PartialOrder C] {LA : LinearExtensionOrder A} {LB : LinearExtensionOrder B}
    {LC : LinearExtensionOrder C} {h : OrderedPosetEmbedding LA LC}
    {g : OrderedPosetEmbedding LB LC} (hsub : Set.range h ⊆ Set.range g) :
    ∃! f : OrderedPosetEmbedding LA LB, g.comp f = h := by
  choose f₀ hf₀ using fun x : A ↦ hsub ⟨x, rfl⟩
  have hf₀_inj : Function.Injective f₀ := fun x₁ x₂ heq ↦
    h.injective (by rw [← hf₀ x₁, ← hf₀ x₂, heq])
  have hf₀_le : ∀ {x₁ x₂ : A}, f₀ x₁ ≤ f₀ x₂ ↔ x₁ ≤ x₂ := fun {x₁ x₂} ↦ by
    rw [← g.map_le_iff, hf₀ x₁, hf₀ x₂, h.map_le_iff]
  have hf₀_lin : ∀ {x₁ x₂ : A}, LA.le x₁ x₂ ↔ LB.le (f₀ x₁) (f₀ x₂) := fun {x₁ x₂} ↦ by
    rw [← g.map_lin_le_iff, hf₀ x₁, hf₀ x₂, h.map_lin_le_iff]
  refine ⟨⟨⟨⟨f₀, hf₀_inj⟩, hf₀_le⟩, hf₀_lin⟩, ext hf₀, fun f' hf' ↦ ext fun x ↦ g.injective ?_⟩
  change g (f' x) = g (f₀ x); rw [hf₀ x, ← comp_apply, hf']

/-- Inside the image `S_B` of `g : OrderedPosetEmbedding LB LC`, `S_A ⊆ S_B` is an ordered copy of
`(A, LA)` in `(C, LC)` if and only if `S_A` is the image of `g.comp f` for some `f`. -/
theorem LinearExtensionOrder.isOrderedCopy_subset_iff {A B C : Type*} [Fintype A] [Fintype B]
    [PartialOrder A] [PartialOrder B] [PartialOrder C] {LA : LinearExtensionOrder A}
    {LB : LinearExtensionOrder B} {LC : LinearExtensionOrder C}
    (g : OrderedPosetEmbedding LB LC) {S_A : Finset C} :
    (S_A ⊆ (OrderedPosetEmbedding.imageEquiv g).1 ∧ LA.IsOrderedCopy LC S_A) ↔
      ∃ f : OrderedPosetEmbedding LA LB, (OrderedPosetEmbedding.imageEquiv (g.comp f)).1 = S_A := by
  refine ⟨fun ⟨hsub, hSA⟩ ↦ ?_, ?_⟩
  · obtain ⟨h, rfl⟩ := hSA
    have hrange : Set.range h ⊆ Set.range g := by
      rintro _ ⟨a, rfl⟩
      obtain ⟨b, -, hb⟩ := Finset.mem_map.mp (hsub (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩))
      exact ⟨b, hb⟩
    obtain ⟨f, hf, -⟩ := OrderedPosetEmbedding.exists_comp_eq_of_range_subset hrange
    exact ⟨f, by rw [hf]; rfl⟩
  · rintro ⟨f, rfl⟩
    refine ⟨fun c hc ↦ ?_, (OrderedPosetEmbedding.imageEquiv (g.comp f)).2⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hc
    exact Finset.mem_map.mpr ⟨f a, Finset.mem_univ (f a), rfl⟩

/-- **Chain-copy characterization**: for any finite linear order `C` and any poset `P` equipped
with `LP`, `S : Finset P` is an ordered copy of `ofLinearOrder C` in `LP` if and only if `(S : Set
P)` is a chain in `P` and `S.card = Fintype.card C`. -/
theorem LinearExtensionOrder.isOrderedCopy_ofLinearOrder_iff {C P : Type*} [LinearOrder C]
    [Fintype C] [PartialOrder P] (LP : LinearExtensionOrder P) {S : Finset P} :
    (LinearExtensionOrder.ofLinearOrder C).IsOrderedCopy LP S ↔
      IsChain (· ≤ ·) (S : Set P) ∧ S.card = Fintype.card C := by
  refine ⟨fun hS ↦ ?_, fun ⟨hchain, hcard⟩ ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := hS
    refine ⟨fun x hx y hy _ ↦ ?_, by simp⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact (_root_.le_total a b).imp f.map_le_iff.mpr f.map_le_iff.mpr
  · let eC : Fin (Fintype.card C) ≃o C := Fintype.orderIsoFinOfCardEq C rfl
    have hcardS : Fintype.card S = Fintype.card C := (Fintype.card_coe S).trans hcard
    let eS : Fin (Fintype.card C) ≃ S := (finCongr hcardS.symm).trans (LP.subtype S).enumEquiv
    let g : C → P := fun c ↦ (eS (eC.symm c)).1
    have hg_inj : Function.Injective g :=
      Subtype.val_injective.comp (eS.injective.comp eC.symm.injective)
    have hg_lin : ∀ c₁ c₂ : C, LP.le (g c₁) (g c₂) ↔ c₁ ≤ c₂ := fun c₁ c₂ ↦ by
      change (LP.subtype S).le ((LP.subtype S).enumEquiv _) ((LP.subtype S).enumEquiv _) ↔ c₁ ≤ c₂
      rw [(LP.subtype S).enumEquiv_le_iff]; exact eC.symm.le_iff_le
    have hg_poset : ∀ c₁ c₂ : C, g c₁ ≤ g c₂ ↔ c₁ ≤ c₂ := fun c₁ c₂ ↦ by
      refine ⟨fun h ↦ (hg_lin c₁ c₂).mp (LP.le_of_le h), fun h ↦ ?_⟩
      have hlin : LP.le (g c₁) (g c₂) := (hg_lin c₁ c₂).mpr h
      by_cases heq : g c₁ = g c₂
      · exact heq.le
      · rcases hchain (eS (eC.symm c₁)).2 (eS (eC.symm c₂)).2 heq with hle | hge
        · exact hle
        · exact (heq (LP.le_antisymm hlin (LP.le_of_le hge))).elim
    let f : OrderedPosetEmbedding (LinearExtensionOrder.ofLinearOrder C) LP :=
      ⟨⟨⟨g, hg_inj⟩, hg_poset _ _⟩, (hg_lin _ _).symm⟩
    refine ⟨f, Finset.ext fun p ↦ ?_⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding,
      OrderedPosetEmbedding.coe_toOrderEmbedding]
    refine ⟨fun ⟨c, hc⟩ ↦ hc ▸ (eS (eC.symm c)).2, fun hp ↦ ⟨eC (eS.symm ⟨p, hp⟩), ?_⟩⟩
    change (eS (eC.symm (eC (eS.symm ⟨p, hp⟩)))).1 = p; simp

/-- Specialization of `isOrderedCopy_ofLinearOrder_iff` to standard finite chains `Fin t`. -/
@[simp, grind =] theorem LinearExtensionOrder.isOrderedCopy_fin_iff {t : ℕ} {P : Type*}
    [PartialOrder P] (LP : LinearExtensionOrder P) {S : Finset P} :
    (LinearExtensionOrder.ofLinearOrder (Fin t)).IsOrderedCopy LP S ↔
      IsChain (· ≤ ·) (S : Set P) ∧ S.card = t := by
  simpa only [Fintype.card_fin] using LP.isOrderedCopy_ofLinearOrder_iff (C := Fin t) (S := S)

end Order

end

public section

namespace Order

/-! ### 3. Proper Upper Sets, Boolean Cube Embedding, and Echelon Lifting -/

private lemma toLex_bool_lt_iff {n : ℕ} {u v : Fin n → Bool} :
    toLex u < toLex v ↔ ∃ k : Fin n, (∀ j < k, u j = v j) ∧ u k = false ∧ v k = true := by
  refine ⟨fun ⟨k, hpref, hk⟩ ↦ ⟨k, fun j hj ↦ hpref j hj, ?_⟩,
    fun ⟨k, hpref, hu, hv⟩ ↦ ⟨k, fun j hj ↦ hpref j hj, ?_⟩⟩
  · change u k < v k at hk
    cases hu : u k <;> cases hv : v k <;> rw [hu, hv] at hk <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd hk (by decide)
  · change u k < v k; rw [hu, hv]; decide

/-- The type of nonempty proper upper sets of a finite poset `P`: finite subsets `U : Finset P`
whose coercion `(U : Set P)` is an upper set, nonempty, and distinct from `Finset.univ`. -/
abbrev ProperUpperSet (P : Type*) [PartialOrder P] [Fintype P] : Type _ :=
  {U : Finset P // IsUpperSet (U : Set P) ∧ U.Nonempty ∧ U ≠ Finset.univ}

/-- `ProperUpperSet P` is finite for every finite poset `P`. -/
theorem finite_properUpperSet (P : Type*) [PartialOrder P] [Fintype P] :
    Finite (ProperUpperSet P) := Subtype.finite

/-- A finite poset `P` admits a nonempty proper upper set if and only if `2 ≤ Fintype.card P`. -/
theorem ProperUpperSet.nonempty_iff {P : Type*} [PartialOrder P] [Fintype P] :
    Nonempty (ProperUpperSet P) ↔ 2 ≤ Fintype.card P := by
  classical
  refine ⟨fun ⟨U⟩ ↦ ?_, fun hcard ↦ ?_⟩
  · obtain ⟨a₁, ha₁⟩ := U.2.2.1
    have hnot_univ : ¬ ∀ x : P, x ∈ U.1 := fun hall ↦ U.2.2.2 (Finset.eq_univ_iff_forall.mpr hall)
    push Not at hnot_univ; obtain ⟨a₀, ha₀⟩ := hnot_univ
    exact Fintype.one_lt_card_iff.mpr ⟨a₁, a₀, fun h ↦ ha₀ (h ▸ ha₁)⟩
  · obtain ⟨LP⟩ := LinearExtensionOrder.nonempty P
    have h0 : 0 < Fintype.card P := by omega
    let u : P := LP.enumEquiv ⟨Fintype.card P - 1, Nat.sub_lt h0 zero_lt_one⟩
    have hu_max : IsMax u := LP.isLinearExtension_enumEquiv.isMax_apply_last h0
    refine ⟨⟨{u}, fun x y hxy hx ↦ ?_, Finset.singleton_nonempty u, fun huniv ↦ ?_⟩⟩
    · rw [Finset.mem_coe, Finset.mem_singleton] at hx ⊢; subst hx
      exact le_antisymm (hu_max hxy) hxy
    · have hc := congrArg Finset.card huniv
      simp only [Finset.card_singleton, Finset.card_univ] at hc; omega

section CubeEmbedding
variable {P : Type*} [PartialOrder P] [Fintype P]

private def properUpperSetVec (LP : LinearExtensionOrder P) (U : ProperUpperSet P)
    (r : Fin (Fintype.card P)) : Bool :=
  let _ : DecidableEq P := LP.toLinearOrder.toDecidableEq; decide (LP.enumEquiv r ∈ U.1)

private lemma properUpperSetVec_eq_true_iff (LP : LinearExtensionOrder P) (U : ProperUpperSet P)
    (r : Fin (Fintype.card P)) : properUpperSetVec LP U r = true ↔ LP.enumEquiv r ∈ U.1 := by
  let _ : DecidableEq P := LP.toLinearOrder.toDecidableEq; exact decide_eq_true_iff

private lemma properUpperSetVec_eq_false_iff (LP : LinearExtensionOrder P) (U : ProperUpperSet P)
    (r : Fin (Fintype.card P)) : properUpperSetVec LP U r = false ↔ LP.enumEquiv r ∉ U.1 := by
  let _ : DecidableEq P := LP.toLinearOrder.toDecidableEq; exact decide_eq_false_iff_not

private noncomputable def properUpperSetExt (LP : LinearExtensionOrder P) :
    LinearExtensionOrder (ProperUpperSet P) :=
  (LinearExtensionOrder.boolCube (Fintype.card P)).comap (properUpperSetVec LP)
    (fun U₁ U₂ h ↦ Subtype.ext <| Finset.ext fun x ↦ by
      have hx := congrFun h (LP.enumEquiv.symm x)
      have hiff : LP.enumEquiv (LP.enumEquiv.symm x) ∈ U₁.1 ↔
          LP.enumEquiv (LP.enumEquiv.symm x) ∈ U₂.1 := by
        rw [← properUpperSetVec_eq_true_iff, ← properUpperSetVec_eq_true_iff, hx]
      simpa only [Equiv.apply_symm_apply] using hiff)
    fun U₁ U₂ hsub ↦ (LinearExtensionOrder.boolCube (Fintype.card P)).le_of_le
      (x := properUpperSetVec LP U₁) (y := properUpperSetVec LP U₂) fun r ↦ by
        cases h : properUpperSetVec LP U₁ r with
        | false => exact Bool.false_le _
        | true =>
          rw [(properUpperSetVec_eq_true_iff LP U₂ r).mpr
            (hsub ((properUpperSetVec_eq_true_iff LP U₁ r).mp h))]

/-- Strictly increasing enumeration `Fin (Nat.card (ProperUpperSet P)) ≃ ProperUpperSet P` of the
nonempty proper upper sets of `P` ordered lexicographically along `LP.enumEquiv`. -/
noncomputable def LinearExtensionOrder.properUpperSetEnum (LP : LinearExtensionOrder P) :
    Fin (Nat.card (ProperUpperSet P)) ≃ ProperUpperSet P :=
  let hfin : Fintype (ProperUpperSet P) := Fintype.ofFinite (ProperUpperSet P)
  (finCongr (@Nat.card_eq_fintype_card (ProperUpperSet P) hfin)).trans
    (@LinearExtensionOrder.enumEquiv (ProperUpperSet P) _ hfin (properUpperSetExt LP))

private lemma properUpperSetEnum_lt_iff (LP : LinearExtensionOrder P)
    {j₁ j₂ : Fin (Nat.card (ProperUpperSet P))} :
    (properUpperSetExt LP).lt (LP.properUpperSetEnum j₁) (LP.properUpperSetEnum j₂) ↔ j₁ < j₂ := by
  let hfin : Fintype (ProperUpperSet P) := Fintype.ofFinite (ProperUpperSet P)
  exact @LinearExtensionOrder.enumEquiv_lt_iff (ProperUpperSet P) _ hfin (properUpperSetExt LP) _ _

private lemma properUpperSetEnum_symm_le_iff (LP : LinearExtensionOrder P)
    {U₁ U₂ : ProperUpperSet P} :
    LP.properUpperSetEnum.symm U₁ ≤ LP.properUpperSetEnum.symm U₂ ↔
      (properUpperSetExt LP).le U₁ U₂ := by
  let hfin : Fintype (ProperUpperSet P) := Fintype.ofFinite (ProperUpperSet P)
  exact @LinearExtensionOrder.enumEquiv_symm_le_iff (ProperUpperSet P) _ hfin (properUpperSetExt LP)
    U₁ U₂

private lemma properUpperSetEnum_symm_lt_iff (LP : LinearExtensionOrder P)
    {U₁ U₂ : ProperUpperSet P} :
    LP.properUpperSetEnum.symm U₁ < LP.properUpperSetEnum.symm U₂ ↔
      (properUpperSetExt LP).lt U₁ U₂ := by
  let hfin : Fintype (ProperUpperSet P) := Fintype.ofFinite (ProperUpperSet P)
  exact @LinearExtensionOrder.enumEquiv_symm_lt_iff (ProperUpperSet P) _ hfin (properUpperSetExt LP)
    U₁ U₂

/-- Indicator evaluation map sending each `x : P` to its membership tuple across
`LP.properUpperSetEnum`. -/
noncomputable def LinearExtensionOrder.cubeMap (LP : LinearExtensionOrder P) (x : P) :
    Fin (Nat.card (ProperUpperSet P)) → Bool :=
  let _ : DecidableEq P := LP.toLinearOrder.toDecidableEq
  fun k ↦ decide (x ∈ (LP.properUpperSetEnum k).1)

@[simp, grind =] lemma LinearExtensionOrder.cubeMap_eq_true_iff (LP : LinearExtensionOrder P)
    {x : P} {k : Fin (Nat.card (ProperUpperSet P))} :
    LP.cubeMap x k = true ↔ x ∈ (LP.properUpperSetEnum k).1 := by
  let _ : DecidableEq P := LP.toLinearOrder.toDecidableEq; exact decide_eq_true_iff

@[simp, grind =] lemma LinearExtensionOrder.cubeMap_eq_false_iff (LP : LinearExtensionOrder P)
    {x : P} {k : Fin (Nat.card (ProperUpperSet P))} :
    LP.cubeMap x k = false ↔ x ∉ (LP.properUpperSetEnum k).1 := by
  let _ : DecidableEq P := LP.toLinearOrder.toDecidableEq; exact decide_eq_false_iff_not

private lemma cubeMap_le_iff (LP : LinearExtensionOrder P) {x y : P} :
    LP.cubeMap x ≤ LP.cubeMap y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun hxy k ↦ ?_⟩
  · by_contra hnot; classical
    let U₀ : Finset P := Finset.univ.filter (x ≤ ·)
    have hU₀ : IsUpperSet (U₀ : Set P) ∧ U₀.Nonempty ∧ U₀ ≠ Finset.univ := by
      refine ⟨fun a b hab ha ↦ ?_, ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl⟩⟩,
        fun huniv ↦ ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢
        exact ⟨Finset.mem_univ b, _root_.le_trans ha.2 hab⟩
      · have hy : y ∈ U₀ := by rw [huniv]; exact Finset.mem_univ y
        exact hnot (Finset.mem_filter.mp hy).2
    let k := LP.properUpperSetEnum.symm ⟨U₀, hU₀⟩
    have hxk : LP.cubeMap x k = true := by
      rw [LP.cubeMap_eq_true_iff, Equiv.apply_symm_apply]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_rfl⟩
    have hyk : LP.cubeMap y k = false := by
      rw [LP.cubeMap_eq_false_iff, Equiv.apply_symm_apply]
      exact fun hy ↦ hnot (Finset.mem_filter.mp hy).2
    have hle := h k; rw [hxk, hyk] at hle
    exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hle)
  · cases hxk : LP.cubeMap x k with
    | false => exact Bool.false_le _
    | true =>
      rw [LP.cubeMap_eq_true_iff.mpr
        ((LP.properUpperSetEnum k).2.1 hxy (LP.cubeMap_eq_true_iff.mp hxk))]

private lemma toLex_cubeMap_lt_of_lt (LP : LinearExtensionOrder P) {x y : P} (hxy : LP.lt x y) :
    toLex (LP.cubeMap x) < toLex (LP.cubeMap y) := by
  have hne : LP.cubeMap x ≠ LP.cubeMap y := fun heq ↦
    LP.ne_of_lt hxy (_root_.le_antisymm ((cubeMap_le_iff LP).mp heq.le)
      ((cubeMap_le_iff LP).mp heq.ge))
  rcases lt_or_gt_of_ne (toLex_inj.ne.mpr hne) with hlt | hgt
  · exact hlt
  · exfalso
    obtain ⟨k, hpref, -, hxk⟩ := toLex_bool_lt_iff.mp hgt
    have hxU : x ∈ (LP.properUpperSetEnum k).1 := LP.cubeMap_eq_true_iff.mp hxk
    let r := LP.enumEquiv.symm x; let s := LP.enumEquiv.symm y
    have hrs : r < s := LP.enumEquiv_symm_lt_iff.mpr hxy
    classical
    let Ts : Finset P := Finset.univ.filter (fun z ↦ s ≤ LP.enumEquiv.symm z)
    have hTs : IsUpperSet (Ts : Set P) ∧ Ts.Nonempty ∧ Ts ≠ Finset.univ := by
      refine ⟨fun a b hab ha ↦ ?_, ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, le_rfl⟩⟩,
        fun huniv ↦ ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter] at ha ⊢
        exact ⟨Finset.mem_univ b,
          _root_.le_trans ha.2 (LP.isLinearExtension_enumEquiv.symm_le_of_le hab)⟩
      · have hxTs : x ∈ Ts := by rw [huniv]; exact Finset.mem_univ x
        exact not_le_of_gt hrs (Finset.mem_filter.mp hxTs).2
    let SU : Finset (Fin (Fintype.card P)) :=
      Finset.univ.filter (fun t ↦ LP.enumEquiv t ∈ (LP.properUpperSetEnum k).1)
    have hrSU : r ∈ SU := Finset.mem_filter.mpr
      ⟨Finset.mem_univ r, by simpa only [r, Equiv.apply_symm_apply] using hxU⟩
    let t₀ := SU.min' ⟨r, hrSU⟩
    have ht₀_lt_s : t₀ < s := lt_of_le_of_lt (SU.min'_le r hrSU) hrs
    have hbit_lt : (properUpperSetExt LP).lt ⟨Ts, hTs⟩ (LP.properUpperSetEnum k) := by
      refine toLex_bool_lt_iff.mpr ⟨t₀, fun t ht ↦ ?_, ?_, ?_⟩
      · have ht_not_U : LP.enumEquiv t ∉ (LP.properUpperSetEnum k).1 := fun hmem ↦
          not_le_of_gt ht (SU.min'_le t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hmem⟩))
        have ht_not_Ts : LP.enumEquiv t ∉ Ts := fun hmem ↦ by
          have hle := (Finset.mem_filter.mp hmem).2
          rw [Equiv.symm_apply_apply] at hle; exact not_le_of_gt (lt_trans ht ht₀_lt_s) hle
        rw [(properUpperSetVec_eq_false_iff LP _ t).mpr ht_not_Ts,
          (properUpperSetVec_eq_false_iff LP _ t).mpr ht_not_U]
      · refine (properUpperSetVec_eq_false_iff LP _ t₀).mpr fun hmem ↦ ?_
        have hle := (Finset.mem_filter.mp hmem).2
        rw [Equiv.symm_apply_apply] at hle; exact not_le_of_gt ht₀_lt_s hle
      · exact (properUpperSetVec_eq_true_iff LP _ t₀).mpr
          (Finset.mem_filter.mp (SU.min'_mem ⟨r, hrSU⟩)).2
    let ks := LP.properUpperSetEnum.symm ⟨Ts, hTs⟩
    have hks_lt : ks < k := by
      simpa only [Equiv.symm_apply_apply] using (properUpperSetEnum_symm_lt_iff LP).mpr hbit_lt
    have heq_ks := hpref ks hks_lt
    have hy_ks : LP.cubeMap y ks = true := by
      rw [LP.cubeMap_eq_true_iff, Equiv.apply_symm_apply]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, le_rfl⟩
    have hx_ks : LP.cubeMap x ks = false := by
      rw [LP.cubeMap_eq_false_iff, Equiv.apply_symm_apply]
      exact fun hxTs ↦ not_le_of_gt hrs (Finset.mem_filter.mp hxTs).2
    rw [hy_ks, hx_ks] at heq_ks; exact Bool.false_ne_true heq_ks.symm

private lemma toLex_cubeMap_le_iff (LP : LinearExtensionOrder P) {x y : P} :
    toLex (LP.cubeMap x) ≤ toLex (LP.cubeMap y) ↔ LP.le x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot; exact not_lt_of_ge h (toLex_cubeMap_lt_of_lt LP (LP.not_le.mp hnot))
  · rcases LP.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · exact (toLex_cubeMap_lt_of_lt LP hlt).le

/-- **Proper-upper-set Boolean cube embedding**: every finite poset `P` equipped with `LP` embeds
as an ordered poset into `LinearExtensionOrder.boolCube (Nat.card (ProperUpperSet P))`. -/
noncomputable def LinearExtensionOrder.cubeEmbedding (LP : LinearExtensionOrder P) :
    OrderedPosetEmbedding LP (LinearExtensionOrder.boolCube (Nat.card (ProperUpperSet P))) :=
  ⟨⟨⟨LP.cubeMap, fun _ _ h ↦ _root_.le_antisymm ((cubeMap_le_iff LP).mp h.le)
      ((cubeMap_le_iff LP).mp h.ge)⟩, cubeMap_le_iff LP⟩, (toLex_cubeMap_le_iff LP).symm⟩

private lemma cubeEmbedding_apply_priv (LP : LinearExtensionOrder P) (x : P) :
    LP.cubeEmbedding x = LP.cubeMap x := rfl

@[simp, grind =] lemma LinearExtensionOrder.cubeEmbedding_apply (LP : LinearExtensionOrder P)
    (x : P) : LP.cubeEmbedding x = LP.cubeMap x := cubeEmbedding_apply_priv LP x

end CubeEmbedding

section EchelonLift
variable {A B : Type*} [Fintype A] [PartialOrder A] [PartialOrder B]
  {LA : LinearExtensionOrder A} {LB : LinearExtensionOrder B}

private noncomputable def preimageFinset (f : OrderedPosetEmbedding LA LB) (V : Finset B) :
    Finset A :=
  let decB := LB.toLinearOrder.toDecidableEq
  @Finset.filter A (fun a ↦ f a ∈ V) (fun a ↦ @Finset.decidableMem B decB (f a) V) Finset.univ

private lemma mem_preimageFinset (f : OrderedPosetEmbedding LA LB) (V : Finset B) (a : A) :
    a ∈ preimageFinset f V ↔ f a ∈ V := by
  let _ : DecidableEq B := LB.toLinearOrder.toDecidableEq; simp [preimageFinset]

variable [Fintype B]

private lemma isUpperSet_preimageFinset (f : OrderedPosetEmbedding LA LB) (V : ProperUpperSet B) :
    IsUpperSet (preimageFinset f V.1 : Set A) := by
  intro a₁ a₂ ha hmem; rw [Finset.mem_coe, mem_preimageFinset] at hmem ⊢
  exact V.2.1 (f.map_le_iff.mpr ha) hmem

private noncomputable def minUpperLift (f : OrderedPosetEmbedding LA LB) (U : ProperUpperSet A) :
    ProperUpperSet B := by
  classical
  let W : Finset B := Finset.univ.filter (fun b : B ↦ ∃ a ∈ U.1, f a ≤ b)
  refine ⟨W, fun b₁ b₂ hb hmem ↦ ?_, ?_, fun huniv ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_filter] at hmem ⊢
    obtain ⟨_, a, haU, hab₁⟩ := hmem
    exact ⟨Finset.mem_univ b₂, a, haU, _root_.le_trans hab₁ hb⟩
  · obtain ⟨a₁, ha₁⟩ := U.2.2.1
    exact ⟨f a₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₁, ha₁, le_rfl⟩⟩
  · have hnot_univ : ¬ ∀ a : A, a ∈ U.1 := fun hall ↦ U.2.2.2 (Finset.eq_univ_iff_forall.mpr hall)
    push Not at hnot_univ; obtain ⟨a₀, ha₀⟩ := hnot_univ
    have hmem : f a₀ ∈ W := by rw [huniv]; exact Finset.mem_univ (f a₀)
    obtain ⟨a, haU, hle⟩ := (Finset.mem_filter.mp hmem).2
    exact ha₀ (U.2.1 (f.map_le_iff.mp hle) haU)

private lemma mem_minUpperLift_iff (f : OrderedPosetEmbedding LA LB) (U : ProperUpperSet A)
    (b : B) : b ∈ (minUpperLift f U).1 ↔ ∃ a ∈ U.1, f a ≤ b := by
  classical
  change b ∈ Finset.univ.filter (fun b : B ↦ ∃ a ∈ U.1, f a ≤ b) ↔ ∃ a ∈ U.1, f a ≤ b; simp

private lemma preimage_minUpperLift (f : OrderedPosetEmbedding LA LB) (U : ProperUpperSet A) :
    preimageFinset f (minUpperLift f U).1 = U.1 := by
  ext x; rw [mem_preimageFinset, mem_minUpperLift_iff]
  exact ⟨fun ⟨a, haU, hle⟩ ↦ U.2.1 (f.map_le_iff.mp hle) haU, fun hx ↦ ⟨x, hx, le_rfl⟩⟩

private lemma minUpperLift_subset_of_preimage_eq (f : OrderedPosetEmbedding LA LB)
    (U : ProperUpperSet A) (V : ProperUpperSet B) (hpre : preimageFinset f V.1 = U.1) :
    minUpperLift f U ≤ V := by
  intro b hb; obtain ⟨a, haU, hab⟩ := (mem_minUpperLift_iff f U b).mp hb
  exact V.2.1 hab ((mem_preimageFinset f V.1 a).mp (hpre.symm ▸ haU))

private lemma strictMono_minUpperLift (f : OrderedPosetEmbedding LA LB) {U₁ U₂ : ProperUpperSet A}
    (hlt : (properUpperSetExt LA).lt U₁ U₂) :
    (properUpperSetExt LB).lt (minUpperLift f U₁) (minUpperLift f U₂) := by
  obtain ⟨r, hpref, hr₁_b, hr₂_b⟩ := toLex_bool_lt_iff.mp hlt
  have hr₁ : LA.enumEquiv r ∉ U₁.1 := (properUpperSetVec_eq_false_iff LA U₁ r).mp hr₁_b
  have hr₂ : LA.enumEquiv r ∈ U₂.1 := (properUpperSetVec_eq_true_iff LA U₂ r).mp hr₂_b
  have hpref_mem : ∀ r' < r, (LA.enumEquiv r' ∈ U₁.1 ↔ LA.enumEquiv r' ∈ U₂.1) := fun r' hr' ↦ by
    rw [← properUpperSetVec_eq_true_iff, ← properUpperSetVec_eq_true_iff, hpref r' hr']
  let s₀ : Fin (Fintype.card B) := LB.enumEquiv.symm (f (LA.enumEquiv r))
  refine toLex_bool_lt_iff.mpr ⟨s₀, fun s hs ↦ ?_, ?_, ?_⟩
  · have hiff : LB.enumEquiv s ∈ (minUpperLift f U₁).1 ↔
        LB.enumEquiv s ∈ (minUpperLift f U₂).1 := by
      rw [mem_minUpperLift_iff, mem_minUpperLift_iff]
      refine exists_congr fun a ↦ and_congr_left fun hfa_le ↦ ?_
      have hlin_lt : LB.lt (LB.enumEquiv s) (f (LA.enumEquiv r)) :=
        LB.enumEquiv_symm_lt_iff.mp (by simpa only [Equiv.symm_apply_apply] using hs)
      have ha_lt : LA.lt a (LA.enumEquiv r) :=
        f.map_lin_lt_iff.mp (LB.lt_of_le_of_lt (LB.le_of_le hfa_le) hlin_lt)
      have hsymm_lt : LA.enumEquiv.symm a < r := by
        simpa only [Equiv.symm_apply_apply] using LA.enumEquiv_symm_lt_iff.mpr ha_lt
      simpa only [Equiv.apply_symm_apply] using hpref_mem (LA.enumEquiv.symm a) hsymm_lt
    cases hb : properUpperSetVec LB (minUpperLift f U₂) s with
    | true =>
      exact (properUpperSetVec_eq_true_iff LB _ s).mpr
        (hiff.mpr ((properUpperSetVec_eq_true_iff LB _ s).mp hb))
    | false =>
      exact (properUpperSetVec_eq_false_iff LB _ s).mpr fun hmem ↦
        (properUpperSetVec_eq_false_iff LB _ s).mp hb (hiff.mp hmem)
  · refine (properUpperSetVec_eq_false_iff LB _ s₀).mpr ?_
    rw [show LB.enumEquiv s₀ = f (LA.enumEquiv r) from Equiv.apply_symm_apply _ _,
      ← mem_preimageFinset f, preimage_minUpperLift]; exact hr₁
  · refine (properUpperSetVec_eq_true_iff LB _ s₀).mpr ?_
    rw [show LB.enumEquiv s₀ = f (LA.enumEquiv r) from Equiv.apply_symm_apply _ _,
      ← mem_preimageFinset f, preimage_minUpperLift]; exact hr₂

private noncomputable def echelonLiftAux (f : OrderedPosetEmbedding LA LB) (V : ProperUpperSet B) :
    Bool ⊕ Fin (Nat.card (ProperUpperSet A)) :=
  let _ : DecidableEq A := LA.toLinearOrder.toDecidableEq
  let pre := preimageFinset f V.1
  if hne : pre.Nonempty then
    if huniv : pre = Finset.univ then Sum.inl true
    else Sum.inr (LA.properUpperSetEnum.symm ⟨pre, isUpperSet_preimageFinset f V, hne, huniv⟩)
  else Sum.inl false

private def mkParamWordOfFirstOcc {α : Type*} {d n : ℕ} (f : Fin n → α ⊕ Fin d)
    (first : Fin d → Fin n) (hfirst : ∀ j : Fin d, f (first j) = Sum.inr j)
    (hle : ∀ (j : Fin d) (k : Fin n), f k = Sum.inr j → first j ≤ k)
    (hmono : StrictMono first) : Combinatorics.ParamWord α d n where
  idxFun := f
  surj j := ⟨first j, hfirst j⟩
  asc {_ j₁ j₂} hj hi := ⟨first j₁, lt_of_lt_of_le (hmono hj) (hle j₂ _ hi), hfirst j₁⟩

/-- **Parameter-word lift**: every `f : OrderedPosetEmbedding LA LB` between finite ordered
posets lifts to a parameter word `f.echelonLift` over `Bool` of arity
`Nat.card (ProperUpperSet A)` and length `Nat.card (ProperUpperSet B)`. -/
noncomputable def OrderedPosetEmbedding.echelonLift (f : OrderedPosetEmbedding LA LB) :
    Combinatorics.ParamWord Bool
      (Nat.card (ProperUpperSet A)) (Nat.card (ProperUpperSet B)) :=
  mkParamWordOfFirstOcc
    (fun k ↦ echelonLiftAux f (LB.properUpperSetEnum k))
    (fun j ↦ LB.properUpperSetEnum.symm (minUpperLift f (LA.properUpperSetEnum j)))
    (fun j ↦ by
      let U := LA.properUpperSetEnum j; rw [Equiv.apply_symm_apply]; dsimp only [echelonLiftAux]
      have hpre := preimage_minUpperLift f U
      have hne : (preimageFinset f (minUpperLift f U).1).Nonempty := hpre ▸ U.2.2.1
      have huniv : preimageFinset f (minUpperLift f U).1 ≠ Finset.univ := hpre ▸ U.2.2.2
      split_ifs with h₁
      · congr 1
        have hsub : (⟨preimageFinset f (minUpperLift f U).1,
            isUpperSet_preimageFinset f (minUpperLift f U), h₁, huniv⟩ : ProperUpperSet A) = U :=
          Subtype.ext hpre
        rw [hsub]; exact Equiv.symm_apply_apply _ _
      · exact (h₁ hne).elim)
    (fun j k hk ↦ by
      dsimp only [echelonLiftAux] at hk; split_ifs at hk with hne huniv; cases hk
      rw [LA.properUpperSetEnum.apply_symm_apply]
      conv_rhs => rw [← LB.properUpperSetEnum.symm_apply_apply k]
      exact (properUpperSetEnum_symm_le_iff LB).mpr ((properUpperSetExt LB).le_of_le
        (minUpperLift_subset_of_preimage_eq f _ (LB.properUpperSetEnum k) rfl)))
    (fun j₁ j₂ hj ↦ (properUpperSetEnum_symm_lt_iff LB).mpr
      (strictMono_minUpperLift f ((properUpperSetEnum_lt_iff LA).mpr hj)))

/-- **Parameter-word lifting commutation**: the ordered-poset embedding induced by `f.echelonLift`
intertwines `LA.cubeEmbedding` and `LB.cubeEmbedding`. -/
theorem OrderedPosetEmbedding.orderedPosetEmbedding_echelonLift_comp_cubeEmbedding
    (f : OrderedPosetEmbedding LA LB) :
    f.echelonLift.orderedPosetEmbedding.comp LA.cubeEmbedding = LB.cubeEmbedding.comp f := by
  ext x k
  simp only [OrderedPosetEmbedding.comp_apply, LinearExtensionOrder.cubeEmbedding_apply,
    Combinatorics.ParamWord.orderedPosetEmbedding_apply, Combinatorics.ParamWord.eval_apply]
  change (echelonLiftAux f (LB.properUpperSetEnum k)).elim _root_.id (LA.cubeMap x) =
    LB.cubeMap (f x) k
  dsimp only [echelonLiftAux]; split_ifs with hne huniv
  · simp only [Sum.elim_inl]
    have hx_pre : x ∈ preimageFinset f (LB.properUpperSetEnum k).1 := by
      rw [huniv]; exact Finset.mem_univ x
    exact (LB.cubeMap_eq_true_iff.mpr ((mem_preimageFinset f _ x).mp hx_pre)).symm
  · simp only [Sum.elim_inr]
    cases hval : LB.cubeMap (f x) k with
    | true =>
      refine LA.cubeMap_eq_true_iff.mpr ?_; rw [Equiv.apply_symm_apply]
      exact (mem_preimageFinset f _ x).mpr (LB.cubeMap_eq_true_iff.mp hval)
    | false =>
      refine LA.cubeMap_eq_false_iff.mpr ?_; rw [Equiv.apply_symm_apply]
      exact fun hx ↦ LB.cubeMap_eq_false_iff.mp hval ((mem_preimageFinset f _ x).mp hx)
  · simp only [Sum.elim_inl]
    have hempty := Finset.not_nonempty_iff_eq_empty.mp hne
    refine (LB.cubeMap_eq_false_iff.mpr fun hmem ↦ ?_).symm
    have hx_pre := (mem_preimageFinset f _ x).mpr hmem
    rw [hempty] at hx_pre; exact Finset.notMem_empty x hx_pre

end EchelonLift

/-! ### 4. The Arman--Rödl Ramsey Theorem for Ordered Posets -/

/-- **Arman--Rödl theorem in lexicographic Boolean cubes** (`[ArmanRodl17, Theorem 6]`): for any
finite posets `(A, LA)` and `(B, LB)` equipped with linear extensions and any nonempty finite color
palette `κ`, there exists `N : ℕ` such that every `κ`-coloring `χ` of
`OrderedPosetEmbedding LA (LinearExtensionOrder.boolCube N)` admits an ordered-poset embedding
`g : OrderedPosetEmbedding LB (LinearExtensionOrder.boolCube N)` and a color `c : κ` with
`χ (g.comp f) = c` for all `f : OrderedPosetEmbedding LA LB`. -/
theorem exists_orderedPoset_ramsey_boolCube
    {A : Type*} [Finite A] [PartialOrder A] (LA : LinearExtensionOrder A)
    {B : Type*} [Finite B] [PartialOrder B] (LB : LinearExtensionOrder B)
    (κ : Type*) [Finite κ] [Nonempty κ] :
    ∃ N : ℕ, ∀ χ : OrderedPosetEmbedding LA (LinearExtensionOrder.boolCube N) → κ,
      ∃ (g : OrderedPosetEmbedding LB (LinearExtensionOrder.boolCube N)) (c : κ),
        ∀ f : OrderedPosetEmbedding LA LB, χ (g.comp f) = c := by
  cases nonempty_fintype A; cases nonempty_fintype B
  by_cases hEmpty : IsEmpty (OrderedPosetEmbedding LA LB)
  · obtain ⟨c₀⟩ := ‹Nonempty κ›
    exact ⟨Nat.card (ProperUpperSet B), fun _ ↦
      ⟨LB.cubeEmbedding, c₀, fun f ↦ (hEmpty.false f).elim⟩⟩
  · obtain ⟨N, hN⟩ := Combinatorics.ParamWord.exists_mono_in_high_dimension Bool κ
      (Nat.card (ProperUpperSet A)) (Nat.card (ProperUpperSet B))
    refine ⟨N, fun χ ↦ ?_⟩
    obtain ⟨W, hW⟩ := hN (fun u ↦ χ (u.orderedPosetEmbedding.comp LA.cubeEmbedding))
    obtain ⟨c, hc⟩ := W.isMono_iff.mp hW
    refine ⟨W.orderedPosetEmbedding.comp LB.cubeEmbedding, c, fun f ↦ ?_⟩
    have hcomm : (W.orderedPosetEmbedding.comp LB.cubeEmbedding).comp f =
        (W.comp f.echelonLift).orderedPosetEmbedding.comp LA.cubeEmbedding := by
      rw [OrderedPosetEmbedding.comp_assoc,
        ← f.orderedPosetEmbedding_echelonLift_comp_cubeEmbedding,
        ← OrderedPosetEmbedding.comp_assoc,
        ← Combinatorics.ParamWord.orderedPosetEmbedding_comp]
    rw [hcomm]; exact hc f.echelonLift

/-- **Arman--Rödl Ramsey theorem for finite posets equipped with linear extensions**
(`[ArmanRodl17, Theorem 6]`, universe-polymorphic embedding form): for any finite ordered posets
`(A, LA)` and `(B, LB)` and any nonempty finite color palette `κ`, there exists a finite decidable
poset `C` equipped with a linear extension `LC` such that every `κ`-coloring of
`OrderedPosetEmbedding LA LC` is monochromatic on `{g.comp f | f : OrderedPosetEmbedding LA LB}`
for some `g : OrderedPosetEmbedding LB LC`. -/
theorem exists_orderedPoset_ramsey.{u, v, w}
    {A : Type v} [Finite A] [PartialOrder A] (LA : LinearExtensionOrder A)
    {B : Type u} [Finite B] [PartialOrder B] (LB : LinearExtensionOrder B)
    (κ : Type w) [Finite κ] [Nonempty κ] :
    ∃ (C : Type u) (_ : Fintype C) (_ : DecidableEq C) (_ : PartialOrder C) (_ : DecidableLE C)
      (LC : LinearExtensionOrder C),
      ∀ χ : OrderedPosetEmbedding LA LC → κ,
        ∃ (g : OrderedPosetEmbedding LB LC) (c : κ),
          ∀ f : OrderedPosetEmbedding LA LB, χ (g.comp f) = c := by
  obtain ⟨N, hN⟩ := exists_orderedPoset_ramsey_boolCube LA LB κ
  let C : Type u := ULift.{u} (Fin N → Bool)
  let instDecLE : DecidableLE C := fun x y ↦ inferInstanceAs (Decidable (x.down ≤ y.down))
  let LC : LinearExtensionOrder C := (LinearExtensionOrder.boolCube N).ulift.{u}
  refine ⟨C, inferInstance, inferInstance, inferInstance, instDecLE, LC, fun χ ↦ ?_⟩
  let liftC : OrderedPosetEmbedding (LinearExtensionOrder.boolCube N) LC :=
    OrderedPosetEmbedding.ulift.{u} (LinearExtensionOrder.boolCube N)
  obtain ⟨g₀, c, hg₀⟩ := hN (fun h ↦ χ (liftC.comp h))
  refine ⟨liftC.comp g₀, c, fun f ↦ ?_⟩
  rw [OrderedPosetEmbedding.comp_assoc]; exact hg₀ f

/-- **Arman--Rödl Ramsey theorem for subset copies** (`[ArmanRodl17, Theorem 6]`, subset-copy
form): for any finite ordered posets `(A, LA)` and `(B, LB)` and any nonempty finite color palette
`κ`, there exists a finite decidable poset `C` equipped with a linear extension `LC` such that
every `κ`-coloring `χ` of `{S : Finset C // LA.IsOrderedCopy LC S}` admits an ordered copy `S_B` of
`(B, LB)` in `(C, LC)` and a color `c : κ` assigning color `c` to every ordered copy `S_A ⊆ S_B` of
`(A, LA)`. -/
theorem exists_orderedPoset_ramsey_copy.{u, v, w}
    {A : Type v} [Fintype A] [PartialOrder A] (LA : LinearExtensionOrder A)
    {B : Type u} [Fintype B] [PartialOrder B] (LB : LinearExtensionOrder B)
    (κ : Type w) [Finite κ] [Nonempty κ] :
    ∃ (C : Type u) (_ : Fintype C) (_ : DecidableEq C) (_ : PartialOrder C) (_ : DecidableLE C)
      (LC : LinearExtensionOrder C),
      ∀ χ : {S : Finset C // LA.IsOrderedCopy LC S} → κ,
        ∃ (S_B : Finset C) (_ : LB.IsOrderedCopy LC S_B) (c : κ),
          ∀ (S_A : Finset C) (hSA : LA.IsOrderedCopy LC S_A),
            S_A ⊆ S_B → χ ⟨S_A, hSA⟩ = c := by
  obtain ⟨C, hFin, hDecEq, hPO, hDecLE, LC, hC⟩ := exists_orderedPoset_ramsey LA LB κ
  refine ⟨C, hFin, hDecEq, hPO, hDecLE, LC, fun χ ↦ ?_⟩
  obtain ⟨g, c, hg⟩ := hC (fun h ↦ χ (OrderedPosetEmbedding.imageEquiv h))
  refine ⟨(OrderedPosetEmbedding.imageEquiv g).1, (OrderedPosetEmbedding.imageEquiv g).2, c,
    fun S_A hSA hsub ↦ ?_⟩
  obtain ⟨f, hf⟩ := (LinearExtensionOrder.isOrderedCopy_subset_iff g).mp ⟨hsub, hSA⟩
  have hsub_eq : (⟨S_A, hSA⟩ : {S : Finset C // LA.IsOrderedCopy LC S}) =
      OrderedPosetEmbedding.imageEquiv (g.comp f) := Subtype.ext hf.symm
  rw [hsub_eq]; exact hg f

/-! ### 5. Positive and Negative Separation, Enumeration, and Threshold Witnesses -/

/-- On `Fin 2 → Bool`, `LinearExtensionOrder.boolCube 2` orders `(false, true)` strictly below
`(true, false)`, whereas pulling back along coordinate transposition yields a distinct
`LinearExtensionOrder (Fin 2 → Bool)` reversing their relative order. -/
theorem exists_distinct_linearExtensionOrder_boolCube_two :
    ∃ L₂ : LinearExtensionOrder (Fin 2 → Bool),
      L₂ ≠ LinearExtensionOrder.boolCube 2 ∧
      (LinearExtensionOrder.boolCube 2).lt
        (fun | 0 => false | 1 => true) (fun | 0 => true | 1 => false) ∧
      L₂.lt (fun | 0 => true | 1 => false) (fun | 0 => false | 1 => true) := by
  let swapVec : (Fin 2 → Bool) → (Fin 2 → Bool) := fun v i ↦ v (Equiv.swap 0 1 i)
  have hswap_inj : Function.Injective swapVec := fun u v h ↦ by
    ext i; simpa [swapVec] using congrFun h (Equiv.swap 0 1 i)
  let L₂ : LinearExtensionOrder (Fin 2 → Bool) :=
    (LinearExtensionOrder.boolCube 2).comap swapVec hswap_inj fun _ _ h ↦
      (LinearExtensionOrder.boolCube 2).le_of_le fun i ↦ h (Equiv.swap 0 1 i)
  let v₀₁ : Fin 2 → Bool := fun | 0 => false | 1 => true
  let v₁₀ : Fin 2 → Bool := fun | 0 => true | 1 => false
  have hlt₁ : (LinearExtensionOrder.boolCube 2).lt v₀₁ v₁₀ :=
    toLex_bool_lt_iff.mpr ⟨0, fun j hj ↦ (Nat.not_lt_zero j.1 hj).elim, rfl, rfl⟩
  have hlt₂ : L₂.lt v₁₀ v₀₁ :=
    toLex_bool_lt_iff.mpr ⟨0, fun j hj ↦ (Nat.not_lt_zero j.1 hj).elim, rfl, rfl⟩
  refine ⟨L₂, fun heq ↦ ?_, hlt₁, hlt₂⟩
  rw [heq] at hlt₂
  exact (LinearExtensionOrder.boolCube 2).lt_irrefl v₀₁
    ((LinearExtensionOrder.boolCube 2).lt_trans hlt₁ hlt₂)

/-- Coordinate transposition on `Fin 2 → Bool` is a nontrivial poset `OrderIso`, yet fails to lift
to `OrderedPosetEmbedding (boolCube 2) (boolCube 2)`, whereas `OrderedPosetEmbedding (boolCube 2)
(boolCube 2)` consists solely of `id`. -/
theorem exists_orderIso_not_orderedPosetEmbedding_boolCube_two :
    (∃ e : (Fin 2 → Bool) ≃o (Fin 2 → Bool),
      e ≠ OrderIso.refl (Fin 2 → Bool) ∧
      ¬ ∃ f : OrderedPosetEmbedding
          (LinearExtensionOrder.boolCube 2) (LinearExtensionOrder.boolCube 2), ⇑f = ⇑e) ∧
    ∀ f : OrderedPosetEmbedding
        (LinearExtensionOrder.boolCube 2) (LinearExtensionOrder.boolCube 2),
      f = OrderedPosetEmbedding.id (LinearExtensionOrder.boolCube 2) := by
  refine ⟨?_, fun f ↦ ?_⟩
  · let e : (Fin 2 → Bool) ≃o (Fin 2 → Bool) :=
      { toFun := fun v i ↦ v (Equiv.swap 0 1 i), invFun := fun v i ↦ v (Equiv.swap 0 1 i)
        left_inv := fun v ↦ by ext i; simp
        right_inv := fun v ↦ by ext i; simp
        map_rel_iff' := fun {v₁ v₂} ↦
          ⟨fun h i ↦ by simpa using h (Equiv.swap 0 1 i), fun h i ↦ h (Equiv.swap 0 1 i)⟩ }
    let v₀₁ : Fin 2 → Bool := fun | 0 => false | 1 => true
    let v₁₀ : Fin 2 → Bool := fun | 0 => true | 1 => false
    have hne : e ≠ OrderIso.refl (Fin 2 → Bool) := fun heq ↦ by
      have h0 := congrFun (congrArg (fun k : (Fin 2 → Bool) ≃o (Fin 2 → Bool) ↦ k v₀₁) heq) 0
      simp [e, v₀₁] at h0
    refine ⟨e, hne, fun ⟨f, hf⟩ ↦ ?_⟩
    have hlt₁ : (LinearExtensionOrder.boolCube 2).lt v₀₁ v₁₀ :=
      toLex_bool_lt_iff.mpr ⟨0, fun j hj ↦ (Nat.not_lt_zero j.1 hj).elim, rfl, rfl⟩
    have hlt_map : (LinearExtensionOrder.boolCube 2).lt (f v₀₁) (f v₁₀) :=
      f.map_lin_lt_iff.mpr hlt₁
    have hfv₀₁ : f v₀₁ = v₁₀ := by
      rw [hf]; ext ⟨i, hi⟩; rcases i with _ | _ | i <;> first | rfl | omega
    have hfv₁₀ : f v₁₀ = v₀₁ := by
      rw [hf]; ext ⟨i, hi⟩; rcases i with _ | _ | i <;> first | rfl | omega
    rw [hfv₀₁, hfv₁₀] at hlt_map
    exact (LinearExtensionOrder.boolCube 2).lt_irrefl v₀₁
      ((LinearExtensionOrder.boolCube 2).lt_trans hlt₁ hlt_map)
  · apply OrderedPosetEmbedding.eq_of_map_univ_eq
    have hcard : (Finset.univ.map f.toOrderEmbedding.toEmbedding).card =
        Fintype.card (Fin 2 → Bool) := by simp
    rw [Finset.eq_univ_of_card _ hcard]; symm
    exact Finset.eq_univ_of_forall fun v ↦ Finset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩

/-- Exact cardinality of `ProperUpperSet (Fin 2 → Bool)`: the `2`-dimensional Boolean lattice has
exactly `4` nonempty proper upper sets. -/
theorem natCard_properUpperSet_boolCube_two :
    Nat.card (ProperUpperSet (Fin 2 → Bool)) = 4 := by
  let P := Fin 2 → Bool
  let decPred : DecidablePred (fun U : Finset P ↦
      (∀ x ∈ U, ∀ y : P, x ≤ y → y ∈ U) ∧ U.Nonempty ∧ U ≠ Finset.univ) := fun _ ↦ inferInstance
  have hequiv : ProperUpperSet P ≃
      {U : Finset P // (∀ x ∈ U, ∀ y : P, x ≤ y → y ∈ U) ∧ U.Nonempty ∧ U ≠ Finset.univ} :=
    Equiv.subtypeEquivRight fun U ↦
      and_congr_left fun _ ↦ ⟨fun h x hx y hxy ↦ h hxy hx, fun h x y hxy hx ↦ h x hx y hxy⟩
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card]; decide

/-- Lower-bound witness showing that `N = 2` does not suffice in
`exists_orderedPoset_ramsey_boolCube` for `A = Fin 2`, `B = Fin 2 → Bool`, and `κ = Fin 2`. -/
theorem exists_coloring_no_mono_orderedPosetEmbedding_boolCube_two :
    ∃ χ : OrderedPosetEmbedding (LinearExtensionOrder.ofLinearOrder (Fin 2))
        (LinearExtensionOrder.boolCube 2) → Fin 2,
      ¬ ∃ (g : OrderedPosetEmbedding
            (LinearExtensionOrder.boolCube 2) (LinearExtensionOrder.boolCube 2)) (c : Fin 2),
        ∀ f : OrderedPosetEmbedding (LinearExtensionOrder.ofLinearOrder (Fin 2))
            (LinearExtensionOrder.boolCube 2), χ (g.comp f) = c := by
  refine ⟨fun f ↦ if f 1 0 then 1 else 0, ?_⟩
  rintro ⟨g, c, hg⟩
  obtain rfl : g = OrderedPosetEmbedding.id (LinearExtensionOrder.boolCube 2) :=
    exists_orderIso_not_orderedPosetEmbedding_boolCube_two.2 g
  have hbase_le : ∀ a b : Fin 2,
      (fun _ : Fin 1 ↦ decide (a = 1)) ≤ (fun _ : Fin 1 ↦ decide (b = 1)) ↔ a ≤ b := by decide
  let base : OrderedPosetEmbedding (LinearExtensionOrder.ofLinearOrder (Fin 2))
      (LinearExtensionOrder.boolCube 1) :=
    ⟨⟨⟨fun a _ ↦ decide (a = 1), by decide⟩, hbase_le _ _⟩,
     fun {a b} ↦ ⟨fun h ↦ (LinearExtensionOrder.boolCube 1).le_of_le ((hbase_le a b).mpr h),
       fun h ↦ by
         change a ≤ b; by_contra! hlt
         have hlt' : (fun _ : Fin 1 ↦ decide (b = 1)) < (fun _ : Fin 1 ↦ decide (a = 1)) :=
           lt_of_le_not_ge ((hbase_le b a).mpr hlt.le) (mt (hbase_le a b).mp (not_le_of_gt hlt))
         exact (LinearExtensionOrder.boolCube 1).lt_irrefl _
           ((LinearExtensionOrder.boolCube 1).lt_of_le_of_lt h
             ((LinearExtensionOrder.boolCube 1).lt_of_lt hlt'))⟩⟩
  let w₀ : Combinatorics.ParamWord Bool 1 2 :=
    mkParamWordOfFirstOcc (fun | 0 => Sum.inl false | 1 => Sum.inr 0)
      (fun _ ↦ 1) (by decide) (by decide) (by decide)
  let w₁ : Combinatorics.ParamWord Bool 1 2 :=
    mkParamWordOfFirstOcc (fun | 0 => Sum.inr 0 | 1 => Sum.inl false)
      (fun _ ↦ 0) (by decide) (by decide) (by decide)
  have hbase1 : base 1 0 = true := rfl
  have hc0 : (0 : Fin 2) = c := by
    have h := hg (w₀.orderedPosetEmbedding.comp base)
    dsimp only [w₀, mkParamWordOfFirstOcc] at h; simpa using h
  have hc1 : (1 : Fin 2) = c := by
    have h := hg (w₁.orderedPosetEmbedding.comp base)
    dsimp only [w₁, mkParamWordOfFirstOcc] at h; simpa [hbase1] using h
  exact absurd (hc0.trans hc1.symm) (by decide)

end Order

end
