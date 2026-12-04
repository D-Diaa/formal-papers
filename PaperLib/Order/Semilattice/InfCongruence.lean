module

public import PaperLib.Order.Semilattice.Congruence
public import Mathlib.Order.Hom.Lattice

/-!
# Meet-Semilattice Congruences, Quotients, and Order Duality

This module develops unbundled and bundled meet-semilattice congruences (`Order.IsInfCon` and
`Order.InfCon`) on a meet-semilattice `S` under standard Lean axioms, establishing their complete
lattice structure, kernel congruences of meet-homomorphisms, quotient meet-semilattices
`c.Quotient`, universal lifting, the first isomorphism theorem
`Order.InfCon.quotientKerOrderIsoRange`, and the canonical order isomorphism
`Order.InfCon.dualSupConOrderIso` between meet-semilattice congruences on `S` and join-semilattice
congruences `SupCon Sᵒᵈ` on the order dual `Sᵒᵈ`.

## Main declarations

- `Order.IsInfCon`, `Order.InfCon`, `Order.InfCon.instFunLike`, `Order.InfCon.ext`,
  `Order.InfCon.isInfCon`, `Order.IsInfCon.toInfCon`, `Order.isInfCon_iff_exists_infCon`: unbundled
  and bundled meet-semilattice congruences on `S`, relational coercion, extensionality, and bridge
  equivalences.
- `Order.InfCon.instPartialOrder`, `Order.InfCon.instBoundedOrder`, `Order.InfCon.instMin`,
  `Order.InfCon.instInfSet`, `Order.InfCon.instCompleteLattice`, `Order.InfCon.ker`: complete
  lattice structure on `Order.InfCon S` and kernel congruences of meet-homomorphisms.
- `Order.InfCon.Quotient`, `Order.InfCon.mkQuotient`, `Order.InfCon.instSemilatticeInfQuotient`,
  `Order.InfCon.mkHom`, `Order.InfCon.lift`, `Order.InfCon.quotientKerOrderIsoRange`: quotient
  meet-semilattices, universal property, and first isomorphism order isomorphism.
- `Order.InfCon.toSupConDual`, `Order.InfCon.ofSupConDual`, `Order.InfCon.dualSupConOrderIso`:
  canonical order isomorphism `Order.InfCon S ≃o SupCon Sᵒᵈ`.
- `Order.InfCon.finThreeLowerCon`, `Order.InfCon.finThreeLowerCon_ne_bot`,
  `Order.InfCon.finThreeLowerCon_ne_top`: nontrivial non-vacuity witness on `Fin 3` collapsing
  `{0, 1}` while isolating `2`.
-/

public section

namespace Order

section InfConFoundations

/-- A binary relation `r` on a meet-semilattice `S` is a *meet-semilattice congruence* if `r` is an
equivalence relation compatible with binary meets `⊓`. -/
def IsInfCon {S : Type*} [SemilatticeInf S] (r : S → S → Prop) : Prop :=
  Equivalence r ∧ ∀ ⦃a₁ b₁ a₂ b₂ : S⦄, r a₁ b₁ → r a₂ b₂ → r (a₁ ⊓ a₂) (b₁ ⊓ b₂)

/-- Definitional unfolding of `Order.IsInfCon`. -/
theorem isInfCon_def {S : Type*} [SemilatticeInf S] (r : S → S → Prop) :
    IsInfCon r =
      (Equivalence r ∧ ∀ ⦃a₁ b₁ a₂ b₂ : S⦄, r a₁ b₁ → r a₂ b₂ → r (a₁ ⊓ a₂) (b₁ ⊓ b₂)) :=
  propext Iff.rfl

@[simp, grind =]
lemma isInfCon_iff {S : Type*} [SemilatticeInf S] {r : S → S → Prop} :
    IsInfCon r ↔
      Equivalence r ∧ ∀ ⦃a₁ b₁ a₂ b₂ : S⦄, r a₁ b₁ → r a₂ b₂ → r (a₁ ⊓ a₂) (b₁ ⊓ b₂) :=
  Iff.rfl

/-- A bundled meet-semilattice congruence on `S` is an equivalence relation compatible with binary
meets `⊓`. -/
structure InfCon (S : Type*) [SemilatticeInf S] extends Setoid S where
  /-- Compatibility of the equivalence relation with binary meets `⊓`. -/
  inf' : ∀ {a₁ b₁ a₂ b₂ : S}, r a₁ b₁ → r a₂ b₂ → r (a₁ ⊓ a₂) (b₁ ⊓ b₂)

namespace InfCon

variable {S T : Type*} [SemilatticeInf S] [SemilatticeInf T]

/-- `FunLike` instance coercing a meet-semilattice congruence `c : Order.InfCon S` to its binary
relation. -/
instance instFunLike : FunLike (InfCon S) S (S → Prop) where
  coe c := c.r
  coe_injective c₁ c₂ h := by
    rcases c₁ with ⟨⟨r₁, _⟩, _⟩
    rcases c₂ with ⟨⟨r₂, _⟩, _⟩
    subst h
    rfl

/-- The underlying relation `c.r` of a meet-semilattice congruence coincides with its `FunLike`
coercion. -/
@[simp]
lemma rel_eq_coe (c : InfCon S) : c.r = c := rfl

/-- Two meet-semilattice congruences on `S` are equal if and only if they relate the same pairs of
elements. -/
@[ext]
theorem ext {c₁ c₂ : InfCon S} (h : ∀ x y : S, c₁ x y ↔ c₂ x y) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ fun x ↦ funext fun y ↦ propext (h x y)

/-- The forgetful map `Order.InfCon.toSetoid : Order.InfCon S → Setoid S` is injective. -/
theorem toSetoid_injective : Function.Injective (InfCon.toSetoid : InfCon S → Setoid S) :=
  fun _ _ h ↦ ext fun x y ↦ Setoid.ext_iff.mp h x y

/-- Reflexivity of a meet-semilattice congruence `c`. -/
@[refl]
protected theorem refl (c : InfCon S) (x : S) : c x x :=
  c.iseqv.refl x

/-- Symmetry of a meet-semilattice congruence `c`. -/
@[symm]
protected theorem symm {c : InfCon S} {x y : S} (h : c x y) : c y x :=
  c.iseqv.symm h

/-- Transitivity of a meet-semilattice congruence `c`. -/
@[trans]
protected theorem trans {c : InfCon S} {x y z : S} (h₁ : c x y) (h₂ : c y z) : c x z :=
  c.iseqv.trans h₁ h₂

/-- Compatibility of a meet-semilattice congruence `c` with binary meets `⊓`. -/
theorem inf_congr {c : InfCon S} {a₁ b₁ a₂ b₂ : S} (h₁ : c a₁ b₁) (h₂ : c a₂ b₂) :
    c (a₁ ⊓ a₂) (b₁ ⊓ b₂) :=
  c.inf' h₁ h₂

/-- Every bundled `c : Order.InfCon S` satisfies `Order.IsInfCon`. -/
theorem isInfCon (c : InfCon S) : IsInfCon (c : S → S → Prop) :=
  ⟨c.iseqv, fun _ _ _ _ h₁ h₂ ↦ c.inf_congr h₁ h₂⟩

end InfCon

/-- Bundle a binary relation satisfying `Order.IsInfCon` into an `Order.InfCon S`. -/
def IsInfCon.toInfCon {S : Type*} [SemilatticeInf S] {r : S → S → Prop} (h : IsInfCon r) :
    InfCon S where
  r := r
  iseqv := h.1
  inf' h₁ h₂ := h.2 h₁ h₂

@[simp, grind =]
lemma IsInfCon.toInfCon_apply {S : Type*} [SemilatticeInf S] {r : S → S → Prop} (h : IsInfCon r)
    (x y : S) : h.toInfCon x y ↔ r x y :=
  Iff.rfl

/-- A binary relation `r : S → S → Prop` satisfies `Order.IsInfCon r` if and only if it is the
underlying relation of some bundled `c : Order.InfCon S`. -/
theorem isInfCon_iff_exists_infCon {S : Type*} [SemilatticeInf S] {r : S → S → Prop} :
    IsInfCon r ↔ ∃ c : InfCon S, (c : S → S → Prop) = r :=
  ⟨fun h ↦ ⟨h.toInfCon, rfl⟩, fun ⟨c, hc⟩ ↦ hc ▸ c.isInfCon⟩

namespace InfCon

variable {S T : Type*} [SemilatticeInf S] [SemilatticeInf T]

/-- Partial order on `Order.InfCon S` by inclusion of binary relations. -/
instance instPartialOrder : PartialOrder (InfCon S) where
  le c₁ c₂ := ∀ ⦃x y : S⦄, c₁ x y → c₂ x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

/-- Relational inclusion characterization of `c₁ ≤ c₂` in `Order.InfCon S`. -/
@[simp, grind =]
lemma le_def {c₁ c₂ : InfCon S} : c₁ ≤ c₂ ↔ ∀ ⦃x y : S⦄, c₁ x y → c₂ x y := Iff.rfl

/-- The bottom (diagonal) and top (universal) meet-semilattice congruences on `S`. -/
instance instBoundedOrder : BoundedOrder (InfCon S) where
  bot :=
    { r := Eq
      iseqv := eq_equivalence
      inf' := fun h₁ h₂ ↦ congrArg₂ (· ⊓ ·) h₁ h₂ }
  bot_le c x _ h := h ▸ c.refl x
  top :=
    { r := fun _ _ ↦ True
      iseqv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
      inf' := fun _ _ ↦ trivial }
  le_top _ _ _ _ := trivial

/-- The bottom meet-semilattice congruence `⊥ : Order.InfCon S` is the equality relation. -/
@[simp, grind =]
theorem bot_apply (x y : S) : (⊥ : InfCon S) x y ↔ x = y := Iff.rfl

/-- The top meet-semilattice congruence `⊤ : Order.InfCon S` relates all pairs of elements. -/
@[simp, grind =]
theorem top_apply (x y : S) : (⊤ : InfCon S) x y ↔ True := Iff.rfl

/-- The underlying setoid of `⊥ : Order.InfCon S` is `⊥ : Setoid S`. -/
@[simp, grind =]
lemma toSetoid_bot : (⊥ : InfCon S).toSetoid = ⊥ := rfl

/-- The underlying setoid of `⊤ : Order.InfCon S` is `⊤ : Setoid S`. -/
@[simp, grind =]
lemma toSetoid_top : (⊤ : InfCon S).toSetoid = ⊤ := Setoid.ext fun _ _ ↦ Iff.rfl

/-- Binary meet (intersection) of meet-semilattice congruences. -/
instance instMin : Min (InfCon S) where
  min c₁ c₂ :=
    { toSetoid := c₁.toSetoid ⊓ c₂.toSetoid
      inf' := fun h₁ h₂ ↦ ⟨c₁.inf_congr h₁.1 h₂.1, c₂.inf_congr h₁.2 h₂.2⟩ }

/-- Pointwise characterization of binary meet in `Order.InfCon S`. -/
@[simp, grind =]
theorem inf_rel (c₁ c₂ : InfCon S) (x y : S) : (c₁ ⊓ c₂) x y ↔ c₁ x y ∧ c₂ x y := Iff.rfl

/-- Arbitrary infimum (intersection) of a set of meet-semilattice congruences. -/
instance instInfSet : InfSet (InfCon S) where
  sInf C :=
    { r := fun x y ↦ ∀ c ∈ C, c x y
      iseqv :=
        { refl := fun x c _ ↦ c.refl x
          symm := fun h c hc ↦ c.symm (h c hc)
          trans := fun h₁ h₂ c hc ↦ c.trans (h₁ c hc) (h₂ c hc) }
      inf' := fun h₁ h₂ c hc ↦ c.inf_congr (h₁ c hc) (h₂ c hc) }

/-- Pointwise characterization of arbitrary infimum in `Order.InfCon S`. -/
@[simp, grind =]
theorem sInf_rel (C : Set (InfCon S)) (x y : S) : sInf C x y ↔ ∀ c ∈ C, c x y := Iff.rfl

/-- Complete lattice structure on `Order.InfCon S` induced from intersection-closed `InfSet`,
reusing `instMin` and `instBoundedOrder` definitionally to avoid typeclass diamonds. -/
noncomputable instance instCompleteLattice : CompleteLattice (InfCon S) where
  inf := Min.min
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩
  top := ⊤
  le_top _ _ _ _ := trivial
  bot := ⊥
  bot_le c x _ h := h ▸ c.refl x
  __ := completeLatticeOfInf (InfCon S) fun _ ↦
    ⟨fun _ hc _ _ h ↦ h _ hc, fun _ hlb _ _ hx _ hc ↦ hlb hc hx⟩

/-- On a nontrivial meet-semilattice `S`, the diagonal and universal congruences are distinct. -/
theorem bot_ne_top [Nontrivial S] : (⊥ : InfCon S) ≠ ⊤ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne S
  intro h
  have htop : (⊤ : InfCon S) x y := trivial
  rw [← h, bot_apply] at htop
  exact hxy htop

/-- `Order.InfCon S` is nontrivial whenever `S` is nontrivial. -/
instance instNontrivial [Nontrivial S] : Nontrivial (InfCon S) :=
  ⟨⟨⊥, ⊤, bot_ne_top⟩⟩

/-- The kernel meet-semilattice congruence of a meet-homomorphism `f`. -/
def ker {F : Type*} [FunLike F S T] [InfHomClass F S T] (f : F) : InfCon S where
  r x y := f x = f y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  inf' h₁ h₂ := by simp only [map_inf, h₁, h₂]

@[simp, grind =]
lemma ker_apply {F : Type*} [FunLike F S T] [InfHomClass F S T] (f : F) (x y : S) :
    ker f x y ↔ f x = f y :=
  Iff.rfl

/-- The kernel congruence of a meet-homomorphism `f` equals `⊥` if and only if `f` is injective. -/
theorem ker_eq_bot_iff {F : Type*} [FunLike F S T] [InfHomClass F S T] (f : F) :
    ker f = ⊥ ↔ Function.Injective f := by
  simp only [InfCon.ext_iff, ker_apply, bot_apply]
  exact ⟨fun h x y hxy ↦ (h x y).mp hxy, fun hf x y ↦ ⟨fun h ↦ hf h, fun h ↦ h ▸ rfl⟩⟩

/-! ### Quotient meet-semilattices and first isomorphism theorem -/

/-- The quotient type `S / c` of a meet-semilattice `S` modulo `c : Order.InfCon S`. -/
abbrev Quotient (c : InfCon S) : Type _ := _root_.Quotient c.toSetoid

/-- The canonical projection `S → c.Quotient` sending each element to its congruence class. -/
def mkQuotient (c : InfCon S) (x : S) : c.Quotient := _root_.Quotient.mk c.toSetoid x

/-- Surjectivity of the canonical projection `c.mkQuotient`. -/
theorem mkQuotient_surjective (c : InfCon S) : Function.Surjective c.mkQuotient :=
  _root_.Quotient.mk_surjective

/-- Two elements have the same image in `c.Quotient` if and only if they are related by `c`. -/
@[simp, grind =]
theorem mkQuotient_eq_iff {c : InfCon S} {x y : S} :
    c.mkQuotient x = c.mkQuotient y ↔ c x y :=
  _root_.Quotient.eq

/-- Induced meet-semilattice structure on `c.Quotient`. -/
instance instSemilatticeInfQuotient (c : InfCon S) : SemilatticeInf c.Quotient where
  inf := _root_.Quotient.map₂ (· ⊓ ·) fun _ _ h₁ _ _ h₂ ↦ c.inf_congr h₁ h₂
  le := _root_.Quotient.lift₂ (fun a b ↦ c (a ⊓ b) a) fun _ _ _ _ ha hb ↦
    propext ⟨fun h ↦ c.trans (c.symm (c.inf_congr ha hb)) (c.trans h ha),
      fun h ↦ c.trans (c.inf_congr ha hb) (c.trans h (c.symm ha))⟩
  le_refl := by
    rintro ⟨a⟩
    change c (a ⊓ a) a
    rw [inf_idem]
  le_trans := by
    rintro ⟨a⟩ ⟨b⟩ ⟨d⟩ hab hbd
    change c (a ⊓ d) a
    have hab' : c (a ⊓ b) a := hab
    have hbd' : c (b ⊓ d) b := hbd
    have h₁ : c (a ⊓ d) ((a ⊓ b) ⊓ d) := c.symm (c.inf_congr hab' (c.refl d))
    have h₂ : c ((a ⊓ b) ⊓ d) (a ⊓ (b ⊓ d)) := by
      rw [inf_assoc]
    have h₃ : c (a ⊓ (b ⊓ d)) (a ⊓ b) := c.inf_congr (c.refl a) hbd'
    exact c.trans h₁ (c.trans h₂ (c.trans h₃ hab'))
  le_antisymm := by
    rintro ⟨a⟩ ⟨b⟩ hab hba
    have hab' : c (a ⊓ b) a := hab
    have hba' : c (b ⊓ a) b := hba
    have hba'' : c (a ⊓ b) b := by
      rw [inf_comm]
      exact hba'
    exact _root_.Quotient.sound (c.trans (c.symm hab') hba'')
  inf_le_left := by
    rintro ⟨a⟩ ⟨b⟩
    change c ((a ⊓ b) ⊓ a) (a ⊓ b)
    rw [inf_comm, ← inf_assoc, inf_idem]
  inf_le_right := by
    rintro ⟨a⟩ ⟨b⟩
    change c ((a ⊓ b) ⊓ b) (a ⊓ b)
    rw [inf_assoc, inf_idem]
  le_inf := by
    rintro ⟨z⟩ ⟨a⟩ ⟨b⟩ hza hzb
    change c (z ⊓ (a ⊓ b)) z
    have hza' : c (z ⊓ a) z := hza
    have hzb' : c (z ⊓ b) z := hzb
    rw [← inf_assoc]
    exact c.trans (c.inf_congr hza' (c.refl b)) hzb'

/-- `c.mkQuotient` commutes with binary meets `⊓`. -/
@[simp, grind =]
theorem mkQuotient_inf (c : InfCon S) (x y : S) :
    c.mkQuotient (x ⊓ y) = c.mkQuotient x ⊓ c.mkQuotient y := by
  rfl

/-- Order characterization in `c.Quotient`: `[x] ≤ [y] ↔ c (x ⊓ y) x`. -/
@[simp, grind =]
theorem mkQuotient_le_iff {c : InfCon S} {x y : S} :
    c.mkQuotient x ≤ c.mkQuotient y ↔ c (x ⊓ y) x :=
  Iff.rfl

/-- Bottom element on `c.Quotient` inherited from `OrderBot S`. -/
instance instOrderBotQuotient [OrderBot S] (c : InfCon S) : OrderBot c.Quotient where
  bot := c.mkQuotient ⊥
  bot_le := by
    rintro ⟨x⟩
    change c (⊥ ⊓ x) ⊥
    rw [bot_inf_eq]

/-- Top element on `c.Quotient` inherited from `OrderTop S`. -/
instance instOrderTopQuotient [OrderTop S] (c : InfCon S) : OrderTop c.Quotient where
  top := c.mkQuotient ⊤
  le_top := by
    rintro ⟨x⟩
    change c (x ⊓ ⊤) x
    rw [inf_top_eq]

/-- Bounded-order structure on `c.Quotient` inherited from `BoundedOrder S`. -/
instance instBoundedOrderQuotient [BoundedOrder S] (c : InfCon S) : BoundedOrder c.Quotient :=
  { instOrderBotQuotient c, instOrderTopQuotient c with }

/-- The canonical projection bundled as an `InfHom S c.Quotient`. -/
def mkHom (c : InfCon S) : InfHom S c.Quotient where
  toFun := c.mkQuotient
  map_inf' := c.mkQuotient_inf

@[simp]
lemma mkHom_apply (c : InfCon S) (x : S) : c.mkHom x = c.mkQuotient x := by
  rfl

/-- The kernel congruence of `c.mkHom` recovers `c`. -/
@[simp]
theorem ker_mkHom (c : InfCon S) : ker c.mkHom = c :=
  ext fun _ _ ↦ mkQuotient_eq_iff

/-- Universal lifting of a meet-homomorphism `f : InfHom S T` across `c ≤ ker f`. -/
def lift (c : InfCon S) (f : InfHom S T) (hc : c ≤ ker f) : InfHom c.Quotient T where
  toFun := _root_.Quotient.lift f fun _ _ h ↦ hc h
  map_inf' := by
    rintro ⟨x⟩ ⟨y⟩
    exact f.map_inf' x y

@[simp]
theorem lift_mkQuotient (c : InfCon S) (f : InfHom S T) (hc : c ≤ ker f) (x : S) :
    c.lift f hc (c.mkQuotient x) = f x := by
  rfl

/-- Uniqueness of the universal lift across `c.mkQuotient`. -/
theorem lift_unique {c : InfCon S} {f : InfHom S T} (hc : c ≤ ker f) {g : InfHom c.Quotient T}
    (hg : ∀ x : S, g (c.mkQuotient x) = f x) : g = c.lift f hc := by
  ext ⟨x⟩
  exact hg x

/-- First isomorphism theorem for meet-semilattices: `S / ker f` is order-isomorphic to
`Set.range f`. -/
noncomputable def quotientKerOrderIsoRange (f : InfHom S T) : (ker f).Quotient ≃o Set.range f :=
  RelIso.ofSurjective
    { toFun := _root_.Quotient.lift (fun x ↦ ⟨f x, x, rfl⟩) fun _ _ h ↦ Subtype.ext h
      inj' := by
        rintro ⟨x⟩ ⟨y⟩ h
        exact _root_.Quotient.sound (congrArg Subtype.val h)
      map_rel_iff' := by
        rintro ⟨x⟩ ⟨y⟩
        change f x ≤ f y ↔ ker f (x ⊓ y) x
        rw [ker_apply, map_inf, inf_eq_left] }
    (by
      rintro ⟨_, x, rfl⟩
      exact ⟨(ker f).mkQuotient x, rfl⟩)

@[simp]
theorem quotientKerOrderIsoRange_apply_mkQuotient (f : InfHom S T) (x : S) :
    (quotientKerOrderIsoRange f ((ker f).mkQuotient x) : T) = f x := by
  rfl

/-! ### Order duality with `SupCon Sᵒᵈ` and concrete witness -/

/-- Convert a meet-semilattice congruence on `S` to a join-semilattice congruence on `Sᵒᵈ`. -/
def toSupConDual (c : InfCon S) : SupCon Sᵒᵈ where
  r x y := c (OrderDual.ofDual x) (OrderDual.ofDual y)
  iseqv := ⟨fun x ↦ c.refl (OrderDual.ofDual x), fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
  sup' h₁ h₂ := c.inf_congr h₁ h₂

@[simp, grind =]
lemma toSupConDual_apply (c : InfCon S) (x y : Sᵒᵈ) :
    c.toSupConDual x y ↔ c (OrderDual.ofDual x) (OrderDual.ofDual y) :=
  Iff.rfl

/-- Convert a join-semilattice congruence on `Sᵒᵈ` to a meet-semilattice congruence on `S`. -/
def ofSupConDual (c : SupCon Sᵒᵈ) : InfCon S where
  r x y := c (OrderDual.toDual x) (OrderDual.toDual y)
  iseqv := ⟨fun x ↦ c.refl (OrderDual.toDual x), fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
  inf' h₁ h₂ := c.sup_congr h₁ h₂

@[simp, grind =]
lemma ofSupConDual_apply (c : SupCon Sᵒᵈ) (x y : S) :
    ofSupConDual c x y ↔ c (OrderDual.toDual x) (OrderDual.toDual y) :=
  Iff.rfl

/-- Canonical order isomorphism `Order.InfCon S ≃o SupCon Sᵒᵈ`. -/
def dualSupConOrderIso : InfCon S ≃o SupCon Sᵒᵈ where
  toFun := toSupConDual
  invFun := ofSupConDual
  left_inv _ := ext fun _ _ ↦ Iff.rfl
  right_inv _ := SupCon.ext fun _ _ ↦ Iff.rfl
  map_rel_iff' := ⟨fun h _ _ hxy ↦ h hxy, fun h _ _ hxy ↦ h hxy⟩

@[simp]
lemma dualSupConOrderIso_apply (c : InfCon S) : dualSupConOrderIso c = c.toSupConDual := by
  rfl

@[simp]
lemma dualSupConOrderIso_symm_apply (c : SupCon Sᵒᵈ) :
    dualSupConOrderIso.symm c = ofSupConDual c := by
  rfl

end InfCon

end InfConFoundations

section FinThreeWitness

namespace InfCon

/-- Concrete nontrivial meet-semilattice congruence on `Fin 3` collapsing `{0, 1}` and isolating
`2`. -/
def finThreeLowerCon : InfCon (Fin 3) where
  r x y := (x = 2 ↔ y = 2)
  iseqv := ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  inf' {a₁ b₁ a₂ b₂} := by
    revert a₁ b₁ a₂ b₂
    decide

@[simp]
lemma finThreeLowerCon_apply (x y : Fin 3) : finThreeLowerCon x y ↔ (x = 2 ↔ y = 2) := Iff.rfl

/-- `Order.InfCon.finThreeLowerCon` is strictly larger than `⊥` since it relates `0` and `1`. -/
theorem finThreeLowerCon_ne_bot : finThreeLowerCon ≠ ⊥ := by
  intro h
  have h01 : finThreeLowerCon 0 1 := by
    rw [finThreeLowerCon_apply]
    decide
  rw [h, bot_apply] at h01
  exact absurd h01 (by decide)

/-- `Order.InfCon.finThreeLowerCon` is strictly smaller than `⊤` since it separates `0` and `2`. -/
theorem finThreeLowerCon_ne_top : finThreeLowerCon ≠ ⊤ := by
  intro h
  have h02 : (⊤ : InfCon (Fin 3)) 0 2 := trivial
  rw [← h, finThreeLowerCon_apply] at h02
  exact absurd h02 (by decide)

end InfCon

end FinThreeWitness

end Order
