module

public import PaperLib.Order.DoubleBooleanAlgebra.Operators

/-!
# Congruences, Quotients, and Preorder Antisymmetrization for Double Boolean Algebras

Universal-algebraic quotient theory for `Order.DoubleBooleanAlgebra` and
`Order.DoubleBooleanAlgebra.DoubleBooleanOperators`:

- `DoubleBooleanCon` congruences and quotients (`mkHom`, `Order.DoubleBooleanHom.ker`, `lift`,
  `quotientIsoOfSurjective`, `IsPure.of_surjective`),
- operator congruences `DoubleBooleanOpCon` (`mkOpHom`, `DoubleBooleanOpHom.ker`, `lift`,
  `IsTopologicalDBA.of_surjective_opHom`),
- Lindenbaum–Tarski antisymmetrization quotients `DoubleBooleanPreorder` and
  `DoubleBooleanOpPreorder` (`mk_dbaLE_iff`, `isPure_of_forall`, `isTopologicalDBA_quotient`),
- finite non-vacuity and separation examples.
-/

public section

namespace Order
namespace DoubleBooleanAlgebra

open scoped DoubleBooleanAlgebra

/-! ### Congruences on double Boolean algebras -/

/-- A congruence on a double Boolean algebra `D` is an equivalence relation compatible with
`⊓`, `⊔`, `neg`, and `opp`. -/
structure DoubleBooleanCon (D : Type*) [DoubleBooleanAlgebra D] extends Setoid D where
  of ::
  inf' : ∀ {x₁ y₁ x₂ y₂ : D}, r x₁ y₁ → r x₂ y₂ → r (x₁ ⊓ x₂) (y₁ ⊓ y₂)
  sup' : ∀ {x₁ y₁ x₂ y₂ : D}, r x₁ y₁ → r x₂ y₂ → r (x₁ ⊔ x₂) (y₁ ⊔ y₂)
  neg' : ∀ {x y : D}, r x y → r (neg x) (neg y)
  opp' : ∀ {x y : D}, r x y → r (opp x) (opp y)

/-- Underlying `Setoid` of a `DoubleBooleanCon`. -/
add_decl_doc DoubleBooleanCon.toSetoid

namespace DoubleBooleanCon
section Basic
variable {D : Type*} [DoubleBooleanAlgebra D]

/-- Forgetful map `DoubleBooleanCon.toSetoid` is injective. -/
theorem toSetoid_injective : Function.Injective (DoubleBooleanCon.toSetoid (D := D)) := by
  rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ ⟨⟩; rfl

/-- Coercion of a `DoubleBooleanCon` to its underlying binary relation. -/
instance instFunLike : FunLike (DoubleBooleanCon D) D (D → Prop) where
  coe c := c.r
  coe_injective _ _ h := toSetoid_injective (Setoid.ext fun x y ↦ iff_of_eq (congrFun₂ h x y))

/-- Extensionality for double Boolean algebra congruences. -/
@[ext] theorem ext {c d : DoubleBooleanCon D} (h : ∀ x y : D, c x y ↔ d x y) : c = d :=
  DFunLike.coe_injective (funext₂ fun x y ↦ propext (h x y))

/-- Relation-inclusion ordering on congruences of `D`. -/
instance instLE : LE (DoubleBooleanCon D) := ⟨fun c d ↦ ∀ ⦃x y : D⦄, c x y → d x y⟩

/-- Partial order structure on congruences of `D` by inclusion of relations. -/
instance instPartialOrder : PartialOrder (DoubleBooleanCon D) where
  le_refl _ _ _ h := h; le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

/-- Least congruence (equality) on `D`. -/
instance instBot : Bot (DoubleBooleanCon D) where
  bot :=
    { toSetoid := ⟨(· = ·), eq_equivalence⟩
      inf' := fun h₁ h₂ ↦ congrArg₂ (· ⊓ ·) h₁ h₂, sup' := fun h₁ h₂ ↦ congrArg₂ (· ⊔ ·) h₁ h₂
      neg' := congrArg DoubleBooleanAlgebra.neg, opp' := congrArg DoubleBooleanAlgebra.opp }

@[simp, grind =] theorem bot_rel {x y : D} : (⊥ : DoubleBooleanCon D) x y ↔ x = y := Iff.rfl

/-- Greatest congruence (total relation) on `D`. -/
instance instTop : Top (DoubleBooleanCon D) where
  top :=
    { toSetoid := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
      inf' := fun _ _ ↦ trivial, sup' := fun _ _ ↦ trivial
      neg' := fun _ ↦ trivial, opp' := fun _ ↦ trivial }

@[simp] theorem top_rel (x y : D) : (⊤ : DoubleBooleanCon D) x y := trivial

/-- Bounded-order structure on congruences of `D` with least `⊥` and greatest `⊤`. -/
instance instBoundedOrder : BoundedOrder (DoubleBooleanCon D) where
  bot_le c _ _ h := h ▸ c.iseqv.1 _
  le_top _ _ _ _ := trivial

/-- Quotient carrier `D / c` of a double Boolean algebra by a congruence `c`. -/
@[expose] def Quotient (c : DoubleBooleanCon D) : Type _ := _root_.Quotient c.toSetoid

/-- Canonical projection `D → c.Quotient`. -/
@[expose] def mk (c : DoubleBooleanCon D) (x : D) : c.Quotient := _root_.Quotient.mk c.toSetoid x

/-- Induction principle for elements of `c.Quotient`. -/
protected theorem ind {c : DoubleBooleanCon D} {motive : c.Quotient → Prop}
    (h : ∀ x : D, motive (c.mk x)) (q : c.Quotient) : motive q := _root_.Quotient.ind h q

/-- Binary induction principle for elements of `c.Quotient`. -/
protected theorem ind₂ (c : DoubleBooleanCon D) {motive : c.Quotient → c.Quotient → Prop}
    (h : ∀ x y : D, motive (c.mk x) (c.mk y)) (q₁ q₂ : c.Quotient) : motive q₁ q₂ :=
  _root_.Quotient.inductionOn₂ q₁ q₂ h

/-- Ternary induction principle for elements of `c.Quotient`. -/
protected theorem ind₃ (c : DoubleBooleanCon D)
    {motive : c.Quotient → c.Quotient → c.Quotient → Prop}
    (h : ∀ x y z : D, motive (c.mk x) (c.mk y) (c.mk z)) (q₁ q₂ q₃ : c.Quotient) :
    motive q₁ q₂ q₃ := _root_.Quotient.inductionOn₃ q₁ q₂ q₃ h

/-- Soundness of the quotient projection `c.mk`. -/
protected theorem sound {c : DoubleBooleanCon D} {x y : D} (h : c x y) : c.mk x = c.mk y :=
  _root_.Quotient.sound h

/-- Exactness of the quotient projection `c.mk`. -/
protected theorem exact {c : DoubleBooleanCon D} {x y : D} (h : c.mk x = c.mk y) : c x y :=
  _root_.Quotient.exact h

@[simp, grind =] theorem mk_eq_iff (c : DoubleBooleanCon D) {x y : D} :
    c.mk x = c.mk y ↔ c x y := ⟨DoubleBooleanCon.exact, DoubleBooleanCon.sound⟩

/-- Surjectivity of the quotient projection `c.mk`. -/
theorem mk_surjective (c : DoubleBooleanCon D) : Function.Surjective c.mk :=
  fun q ↦ _root_.Quotient.inductionOn q fun x ↦ ⟨x, rfl⟩

/-- `c.Quotient` is inhabited by the class of `⊥`. -/
instance Quotient.instInhabited (c : DoubleBooleanCon D) : Inhabited c.Quotient := ⟨c.mk ⊥⟩

/-- Canonical `DoubleBooleanAlgebra` structure on `c.Quotient`. -/
instance Quotient.instDoubleBooleanAlgebra (c : DoubleBooleanCon D) :
    DoubleBooleanAlgebra c.Quotient where
  min := _root_.Quotient.lift₂ (fun x y ↦ c.mk (x ⊓ y)) fun _ _ _ _ h₁ h₂ ↦
    DoubleBooleanCon.sound (c.inf' h₁ h₂)
  max := _root_.Quotient.lift₂ (fun x y ↦ c.mk (x ⊔ y)) fun _ _ _ _ h₁ h₂ ↦
    DoubleBooleanCon.sound (c.sup' h₁ h₂)
  top := c.mk ⊤; bot := c.mk ⊥
  neg := _root_.Quotient.lift (fun x ↦ c.mk (DoubleBooleanAlgebra.neg x)) fun _ _ h ↦
    DoubleBooleanCon.sound (c.neg' h)
  opp := _root_.Quotient.lift (fun x ↦ c.mk (DoubleBooleanAlgebra.opp x)) fun _ _ h ↦
    DoubleBooleanCon.sound (c.opp' h)
  inf_self_inf := c.ind₂ fun x y ↦ congrArg c.mk (inf_self_inf x y)
  inf_comm := c.ind₂ fun x y ↦ congrArg c.mk (inf_comm x y)
  inf_assoc := c.ind₃ fun x y z ↦ congrArg c.mk (inf_assoc x y z)
  neg_inf_self := c.ind fun x ↦ congrArg c.mk (neg_inf_self x)
  inf_sup_self := c.ind₂ fun x y ↦ congrArg c.mk (inf_sup_self x y)
  inf_bSup_distrib := c.ind₃ fun x y z ↦ congrArg c.mk (inf_bSup_distrib x y z)
  inf_bSup_self := c.ind₂ fun x y ↦ congrArg c.mk (inf_bSup_self x y)
  neg_neg_inf := c.ind₂ fun x y ↦ congrArg c.mk (neg_neg_inf x y)
  inf_neg_self := c.ind fun x ↦ congrArg c.mk (inf_neg_self x)
  neg_bot := congrArg c.mk neg_bot; neg_top := congrArg c.mk neg_top
  sup_self_sup := c.ind₂ fun x y ↦ congrArg c.mk (sup_self_sup x y)
  sup_comm := c.ind₂ fun x y ↦ congrArg c.mk (sup_comm x y)
  sup_assoc := c.ind₃ fun x y z ↦ congrArg c.mk (sup_assoc x y z)
  opp_sup_self := c.ind fun x ↦ congrArg c.mk (opp_sup_self x)
  sup_inf_self := c.ind₂ fun x y ↦ congrArg c.mk (sup_inf_self x y)
  sup_bInf_distrib := c.ind₃ fun x y z ↦ congrArg c.mk (sup_bInf_distrib x y z)
  sup_bInf_self := c.ind₂ fun x y ↦ congrArg c.mk (sup_bInf_self x y)
  opp_opp_sup := c.ind₂ fun x y ↦ congrArg c.mk (opp_opp_sup x y)
  sup_opp_self := c.ind fun x ↦ congrArg c.mk (sup_opp_self x)
  opp_top := congrArg c.mk opp_top; opp_bot := congrArg c.mk opp_bot
  inf_self_sup_self := c.ind fun x ↦ congrArg c.mk (inf_self_sup_self x)

/-- Uniqueness of the `DoubleBooleanAlgebra` structure on `c.Quotient` making `c.mk` a
homomorphism. -/
theorem quotient_dba_unique (c : DoubleBooleanCon D) (inst : DoubleBooleanAlgebra c.Quotient)
    (hinf : ∀ x y : D, @Min.min _ inst.toMin (c.mk x) (c.mk y) = c.mk (x ⊓ y))
    (hsup : ∀ x y : D, @Max.max _ inst.toMax (c.mk x) (c.mk y) = c.mk (x ⊔ y))
    (hneg : ∀ x : D, @DoubleBooleanAlgebra.neg _ inst (c.mk x) = c.mk (DoubleBooleanAlgebra.neg x))
    (hopp : ∀ x : D, @DoubleBooleanAlgebra.opp _ inst (c.mk x) = c.mk (DoubleBooleanAlgebra.opp x))
    (htop : @Top.top _ inst.toTop = c.mk ⊤) (hbot : @Bot.bot _ inst.toBot = c.mk ⊥) :
    inst = Quotient.instDoubleBooleanAlgebra c := by
  exact DoubleBooleanAlgebra.ext
    (c.ind₂ fun x y ↦ hinf x y) (c.ind₂ fun x y ↦ hsup x y)
    (c.ind fun x ↦ hneg x) (c.ind fun x ↦ hopp x) htop hbot

@[simp, grind =] theorem mk_inf (c : DoubleBooleanCon D) (x y : D) :
    c.mk x ⊓ c.mk y = c.mk (x ⊓ y) := rfl

@[simp, grind =] theorem mk_sup (c : DoubleBooleanCon D) (x y : D) :
    c.mk x ⊔ c.mk y = c.mk (x ⊔ y) := rfl

@[simp, grind =] theorem mk_neg (c : DoubleBooleanCon D) (x : D) :
    DoubleBooleanAlgebra.neg (c.mk x) = c.mk (DoubleBooleanAlgebra.neg x) := rfl

@[simp, grind =] theorem mk_opp (c : DoubleBooleanCon D) (x : D) :
    DoubleBooleanAlgebra.opp (c.mk x) = c.mk (DoubleBooleanAlgebra.opp x) := rfl

@[simp, grind =] theorem mk_top (c : DoubleBooleanCon D) : c.mk ⊤ = (⊤ : c.Quotient) := rfl

@[simp, grind =] theorem mk_bot (c : DoubleBooleanCon D) : c.mk ⊥ = (⊥ : c.Quotient) := rfl

@[simp, grind =] theorem mk_dbaLE_iff (c : DoubleBooleanCon D) (x y : D) :
    c.mk x ⊑ c.mk y ↔ c (x ⊓ y) (x ⊓ x) ∧ c (x ⊔ y) (y ⊔ y) := by
  simp only [dbaLE_def, mk_inf, mk_sup, mk_eq_iff]

/-- Canonical quotient homomorphism `D → c.Quotient`. -/
@[expose] def mkHom (c : DoubleBooleanCon D) : DoubleBooleanHom D c.Quotient where
  toFun := c.mk
  map_inf' _ _ := rfl; map_sup' _ _ := rfl; map_neg' _ := rfl; map_opp' _ := rfl
  map_top' := rfl; map_bot' := rfl

@[simp, grind =] theorem mkHom_apply (c : DoubleBooleanCon D) (x : D) : c.mkHom x = c.mk x := rfl

/-- Surjectivity of the canonical quotient homomorphism `c.mkHom`. -/
theorem mkHom_surjective (c : DoubleBooleanCon D) : Function.Surjective c.mkHom := c.mk_surjective

/-- Kernel characterization of the canonical quotient homomorphism `c.mkHom`. -/
theorem mkHom_eq_iff (c : DoubleBooleanCon D) {x y : D} :
    c.mkHom x = c.mkHom y ↔ c x y := c.mk_eq_iff

end Basic
end DoubleBooleanCon
end DoubleBooleanAlgebra

namespace DoubleBooleanHom
open DoubleBooleanAlgebra

/-- Kernel congruence of a double Boolean algebra homomorphism `f : DoubleBooleanHom D E`. -/
@[expose] def ker {D E : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanAlgebra E]
    (f : DoubleBooleanHom D E) : DoubleBooleanCon D where
  r x y := f x = f y
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  inf' h₁ h₂ := by rw [map_inf, map_inf, h₁, h₂]
  sup' h₁ h₂ := by rw [map_sup, map_sup, h₁, h₂]
  neg' h := by rw [map_neg, map_neg, h]
  opp' h := by rw [map_opp, map_opp, h]

@[simp, grind =] theorem ker_rel {D E : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanAlgebra E]
    (f : DoubleBooleanHom D E) {x y : D} : f.ker x y ↔ f x = f y := Iff.rfl

end DoubleBooleanHom

namespace DoubleBooleanAlgebra
namespace DoubleBooleanCon
section Universal
variable {D E : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanAlgebra E]

/-- Universal factoring of a homomorphism `f : DoubleBooleanHom D E` satisfying `c ≤ f.ker`. -/
@[expose] def lift (c : DoubleBooleanCon D) (f : DoubleBooleanHom D E)
    (h : ∀ ⦃x y : D⦄, c x y → f x = f y) : DoubleBooleanHom c.Quotient E where
  toFun q := _root_.Quotient.liftOn q f h
  map_inf' q₁ q₂ := _root_.Quotient.inductionOn₂ q₁ q₂ fun x y ↦ f.map_inf x y
  map_sup' q₁ q₂ := _root_.Quotient.inductionOn₂ q₁ q₂ fun x y ↦ f.map_sup x y
  map_neg' q := _root_.Quotient.inductionOn q fun x ↦ f.map_neg x
  map_opp' q := _root_.Quotient.inductionOn q fun x ↦ f.map_opp x
  map_top' := f.map_top; map_bot' := f.map_bot

@[simp, grind =] theorem lift_mk (c : DoubleBooleanCon D) (f : DoubleBooleanHom D E)
    (h : ∀ ⦃x y : D⦄, c x y → f x = f y) (x : D) : c.lift f h (c.mk x) = f x := rfl

/-- Uniqueness of the universal factoring homomorphism `c.lift f h`. -/
theorem lift_unique (c : DoubleBooleanCon D) (f : DoubleBooleanHom D E)
    (h : ∀ ⦃x y : D⦄, c x y → f x = f y) (g : DoubleBooleanHom c.Quotient E)
    (hg : ∀ x : D, g (c.mk x) = f x) : g = c.lift f h :=
  DoubleBooleanHom.ext (c.ind fun x ↦ hg x)

/-- Injectivity criterion for the universal factoring homomorphism `c.lift f h`. -/
theorem lift_injective (c : DoubleBooleanCon D) (f : DoubleBooleanHom D E)
    (h : ∀ ⦃x y : D⦄, c x y → f x = f y) (hf : ∀ ⦃x y : D⦄, f x = f y → c x y) :
    Function.Injective (c.lift f h) := by
  intro q₁ q₂ hq; obtain ⟨x, rfl⟩ := c.mk_surjective q₁; obtain ⟨y, rfl⟩ := c.mk_surjective q₂
  exact (c.mk_eq_iff).mpr (hf hq)

/-- First isomorphism theorem: any surjective `DoubleBooleanHom D E` yields `f.ker.Quotient ≃ E`. -/
@[expose] noncomputable def quotientIsoOfSurjective (f : DoubleBooleanHom D E)
    (hf : Function.Surjective f) : DoubleBooleanIso f.ker.Quotient E :=
  DoubleBooleanIso.ofBijective (f.ker.lift f fun _ _ h ↦ h)
    ⟨f.ker.lift_injective f _ fun _ _ h ↦ h, fun e ↦ let ⟨x, hx⟩ := hf e; ⟨f.ker.mk x, hx⟩⟩

/-- Purity criterion on `c.Quotient` expressed directly on representatives of `D`. -/
theorem isPure_quotient_iff (c : DoubleBooleanCon D) :
    IsPure c.Quotient ↔ ∀ x : D, c (x ⊓ x) x ∨ c (x ⊔ x) x := by
  constructor
  · intro hp x; simpa only [mk_inf, mk_sup, mk_eq_iff] using
      @IsPure.inf_self_or_sup_self _ _ hp (c.mk x)
  · intro h; refine ⟨fun q ↦ ?_⟩; obtain ⟨x, rfl⟩ := c.mk_surjective q
    simpa only [mk_inf, mk_sup, mk_eq_iff] using h x

end Universal
end DoubleBooleanCon

/-- Purity is preserved under surjective double Boolean algebra homomorphisms. -/
theorem IsPure.of_surjective {D E : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanAlgebra E]
    {f : DoubleBooleanHom D E} (hf : Function.Surjective f) [IsPure D] : IsPure E := by
  refine ⟨fun y ↦ ?_⟩; obtain ⟨x, rfl⟩ := hf y
  rcases IsPure.inf_self_or_sup_self x with hx | hx
  · exact Or.inl (by rw [← f.map_inf, hx])
  · exact Or.inr (by rw [← f.map_sup, hx])

/-- Any quotient of a pure double Boolean algebra is pure. -/
instance DoubleBooleanCon.Quotient.instIsPure {D : Type*} [DoubleBooleanAlgebra D]
    (c : DoubleBooleanCon D) [IsPure D] : IsPure c.Quotient :=
  IsPure.of_surjective c.mkHom_surjective

/-! ### Operator congruences and quotients -/

/-- An operator congruence on `D` is a `DoubleBooleanCon` compatible with `opI` and `opC`. -/
structure DoubleBooleanOpCon (D : Type*) [DoubleBooleanAlgebra D] [DoubleBooleanOperators D]
    extends DoubleBooleanCon D where
  of ::
  opI' : ∀ {x y : D}, r x y → r (opI x) (opI y)
  opC' : ∀ {x y : D}, r x y → r (opC x) (opC y)

namespace DoubleBooleanOpCon
section Basic
variable {D : Type*} [DoubleBooleanAlgebra D] [DoubleBooleanOperators D]

/-- Forgetful map `DoubleBooleanOpCon.toDoubleBooleanCon` is injective. -/
theorem toDoubleBooleanCon_injective :
    Function.Injective (DoubleBooleanOpCon.toDoubleBooleanCon (D := D)) := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨⟩; rfl

/-- Coercion of a `DoubleBooleanOpCon` to its underlying binary relation. -/
instance instFunLike : FunLike (DoubleBooleanOpCon D) D (D → Prop) where
  coe c := c.r
  coe_injective _ _ h := toDoubleBooleanCon_injective <|
    DFunLike.coe_injective (funext₂ fun x y ↦ congrFun₂ h x y)

/-- Extensionality for operator congruences. -/
@[ext] theorem ext {c d : DoubleBooleanOpCon D} (h : ∀ x y : D, c x y ↔ d x y) : c = d :=
  DFunLike.coe_injective (funext₂ fun x y ↦ propext (h x y))

/-- Relation-inclusion ordering on operator congruences of `D`. -/
instance instLE : LE (DoubleBooleanOpCon D) := ⟨fun c d ↦ ∀ ⦃x y : D⦄, c x y → d x y⟩

/-- Partial order structure on operator congruences of `D` by inclusion of relations. -/
instance instPartialOrder : PartialOrder (DoubleBooleanOpCon D) where
  le_refl _ _ _ h := h; le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

/-- Least operator congruence (equality) on `D`. -/
instance instBot : Bot (DoubleBooleanOpCon D) where
  bot := { __ := (⊥ : DoubleBooleanCon D), opI' := congrArg _, opC' := congrArg _ }

@[simp, grind =] theorem bot_rel {x y : D} : (⊥ : DoubleBooleanOpCon D) x y ↔ x = y := Iff.rfl

/-- Greatest operator congruence (total relation) on `D`. -/
instance instTop : Top (DoubleBooleanOpCon D) where
  top := { __ := (⊤ : DoubleBooleanCon D), opI' := fun _ ↦ trivial, opC' := fun _ ↦ trivial }

@[simp] theorem top_rel (x y : D) : (⊤ : DoubleBooleanOpCon D) x y := trivial

/-- Bounded-order structure on operator congruences of `D` with least `⊥` and greatest `⊤`. -/
instance instBoundedOrder : BoundedOrder (DoubleBooleanOpCon D) where
  bot_le c _ _ h := h ▸ c.iseqv.1 _
  le_top _ _ _ _ := trivial

/-- Quotient carrier `D / c` for an operator congruence `c : DoubleBooleanOpCon D`. -/
@[expose] def Quotient (c : DoubleBooleanOpCon D) : Type _ := c.toDoubleBooleanCon.Quotient

/-- Canonical projection `D → c.Quotient`. -/
@[expose] def mk (c : DoubleBooleanOpCon D) (x : D) : c.Quotient := c.toDoubleBooleanCon.mk x

/-- Induction principle for elements of `c.Quotient`. -/
protected theorem ind {c : DoubleBooleanOpCon D} {motive : c.Quotient → Prop}
    (h : ∀ x : D, motive (c.mk x)) (q : c.Quotient) : motive q := c.toDoubleBooleanCon.ind h q

@[simp, grind =] theorem mk_eq_iff (c : DoubleBooleanOpCon D) {x y : D} :
    c.mk x = c.mk y ↔ c x y := c.toDoubleBooleanCon.mk_eq_iff

/-- Surjectivity of the quotient projection `c.mk`. -/
theorem mk_surjective (c : DoubleBooleanOpCon D) : Function.Surjective c.mk :=
  c.toDoubleBooleanCon.mk_surjective

/-- `c.Quotient` is inhabited by the class of `⊥`. -/
instance Quotient.instInhabited (c : DoubleBooleanOpCon D) : Inhabited c.Quotient := ⟨c.mk ⊥⟩

/-- Canonical `DoubleBooleanAlgebra` instance on `c.Quotient`. -/
instance Quotient.instDoubleBooleanAlgebra (c : DoubleBooleanOpCon D) :
    DoubleBooleanAlgebra c.Quotient :=
  DoubleBooleanCon.Quotient.instDoubleBooleanAlgebra c.toDoubleBooleanCon

/-- Any operator quotient of a pure double Boolean algebra is pure. -/
instance Quotient.instIsPure (c : DoubleBooleanOpCon D) [IsPure D] : IsPure c.Quotient :=
  DoubleBooleanCon.Quotient.instIsPure c.toDoubleBooleanCon

/-- Canonical `DoubleBooleanOperators` instance on `c.Quotient`. -/
instance Quotient.instDoubleBooleanOperators (c : DoubleBooleanOpCon D) :
    DoubleBooleanOperators c.Quotient where
  opI := _root_.Quotient.lift (fun x ↦ c.mk (DoubleBooleanAlgebra.opI x)) fun _ _ h ↦
    DoubleBooleanCon.sound (c.opI' h)
  opC := _root_.Quotient.lift (fun x ↦ c.mk (DoubleBooleanAlgebra.opC x)) fun _ _ h ↦
    DoubleBooleanCon.sound (c.opC' h)
  opI_mono {q₁ q₂} hq := by
    obtain ⟨x, rfl⟩ := c.mk_surjective q₁; obtain ⟨y, rfl⟩ := c.mk_surjective q₂
    have hinf : c (x ⊓ y) (x ⊓ x) := (c.mk_eq_iff).mp hq.1
    refine dbaLE_of_inf_eq ?_
    change c.mk (DoubleBooleanAlgebra.opI x ⊓ DoubleBooleanAlgebra.opI y) =
      c.mk (DoubleBooleanAlgebra.opI x)
    rw [← opI_inf, (c.mk_eq_iff).mpr (c.opI' hinf), opI_inf_self]
  opC_mono {q₁ q₂} hq := by
    obtain ⟨x, rfl⟩ := c.mk_surjective q₁; obtain ⟨y, rfl⟩ := c.mk_surjective q₂
    have hsup : c (x ⊔ y) (y ⊔ y) := (c.mk_eq_iff).mp hq.2
    refine dbaLE_of_sup_eq ?_
    change c.mk (DoubleBooleanAlgebra.opC x ⊔ DoubleBooleanAlgebra.opC y) =
      c.mk (DoubleBooleanAlgebra.opC y)
    rw [← opC_sup, (c.mk_eq_iff).mpr (c.opC' hsup), opC_sup_self]
  opI_inf := c.toDoubleBooleanCon.ind₂ fun x y ↦ congrArg c.mk (opI_inf x y)
  opC_sup := c.toDoubleBooleanCon.ind₂ fun x y ↦ congrArg c.mk (opC_sup x y)
  opI_neg_bot := congrArg c.mk opI_neg_bot; opC_opp_top := congrArg c.mk opC_opp_top
  opI_inf_self := c.ind fun x ↦ congrArg c.mk (opI_inf_self x)
  opC_sup_self := c.ind fun x ↦ congrArg c.mk (opC_sup_self x)

@[simp, grind =] theorem mk_opI (c : DoubleBooleanOpCon D) (x : D) :
    DoubleBooleanAlgebra.opI (c.mk x) = c.mk (DoubleBooleanAlgebra.opI x) := rfl

@[simp, grind =] theorem mk_opC (c : DoubleBooleanOpCon D) (x : D) :
    DoubleBooleanAlgebra.opC (c.mk x) = c.mk (DoubleBooleanAlgebra.opC x) := rfl

/-- Canonical quotient homomorphism `DoubleBooleanOpHom D c.Quotient`. -/
@[expose] def mkOpHom (c : DoubleBooleanOpCon D) : DoubleBooleanOpHom D c.Quotient where
  toDoubleBooleanHom := c.toDoubleBooleanCon.mkHom
  map_opI' _ := rfl; map_opC' _ := rfl

@[simp, grind =] theorem mkOpHom_apply (c : DoubleBooleanOpCon D) (x : D) :
    c.mkOpHom x = c.mk x := rfl

/-- Surjectivity of the canonical operator quotient homomorphism `c.mkOpHom`. -/
theorem mkOpHom_surjective (c : DoubleBooleanOpCon D) : Function.Surjective c.mkOpHom :=
  c.mk_surjective

end Basic
end DoubleBooleanOpCon

/-- Kernel operator congruence of a `DoubleBooleanOpHom D E`. -/
@[expose] def DoubleBooleanOpHom.ker {D E : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanOperators D] [DoubleBooleanAlgebra E] [DoubleBooleanOperators E]
    (f : DoubleBooleanOpHom D E) : DoubleBooleanOpCon D where
  __ := f.toDoubleBooleanHom.ker
  opI' {x y} h := by
    have hf : f x = f y := h; change f (opI x) = f (opI y); rw [f.map_opI, f.map_opI, hf]
  opC' {x y} h := by
    have hf : f x = f y := h; change f (opC x) = f (opC y); rw [f.map_opC, f.map_opC, hf]

@[simp, grind =] theorem DoubleBooleanOpHom.ker_rel {D E : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanOperators D] [DoubleBooleanAlgebra E] [DoubleBooleanOperators E]
    (f : DoubleBooleanOpHom D E) {x y : D} : f.ker x y ↔ f x = f y := Iff.rfl

/-- Universal factoring of a `DoubleBooleanOpHom D E` through `c.Quotient`. -/
@[expose] def DoubleBooleanOpCon.lift {D E : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanOperators D] [DoubleBooleanAlgebra E] [DoubleBooleanOperators E]
    (c : DoubleBooleanOpCon D) (f : DoubleBooleanOpHom D E)
    (h : ∀ ⦃x y : D⦄, c x y → f x = f y) : DoubleBooleanOpHom c.Quotient E where
  toDoubleBooleanHom := c.toDoubleBooleanCon.lift f.toDoubleBooleanHom h
  map_opI' q := _root_.Quotient.inductionOn q fun x ↦ f.map_opI x
  map_opC' q := _root_.Quotient.inductionOn q fun x ↦ f.map_opC x

@[simp, grind =] theorem DoubleBooleanOpCon.lift_mk {D E : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanOperators D] [DoubleBooleanAlgebra E] [DoubleBooleanOperators E]
    (c : DoubleBooleanOpCon D) (f : DoubleBooleanOpHom D E)
    (h : ∀ ⦃x y : D⦄, c x y → f x = f y) (x : D) : c.lift f h (c.mk x) = f x := rfl

/-- Uniqueness of the universal factoring operator homomorphism `c.lift f h`. -/
theorem DoubleBooleanOpCon.lift_unique {D E : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanOperators D] [DoubleBooleanAlgebra E] [DoubleBooleanOperators E]
    (c : DoubleBooleanOpCon D) (f : DoubleBooleanOpHom D E)
    (h : ∀ ⦃x y : D⦄, c x y → f x = f y) (g : DoubleBooleanOpHom c.Quotient E)
    (hg : ∀ x : D, g (c.mk x) = f x) : g = c.lift f h :=
  DoubleBooleanOpHom.ext (c.ind fun x ↦ hg x)

/-- Injectivity criterion for the universal factoring operator homomorphism `c.lift f h`. -/
theorem DoubleBooleanOpCon.lift_injective {D E : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanOperators D] [DoubleBooleanAlgebra E] [DoubleBooleanOperators E]
    (c : DoubleBooleanOpCon D) (f : DoubleBooleanOpHom D E)
    (h : ∀ ⦃x y : D⦄, c x y → f x = f y) (hf : ∀ ⦃x y : D⦄, f x = f y → c x y) :
    Function.Injective (c.lift f h) :=
  c.toDoubleBooleanCon.lift_injective f.toDoubleBooleanHom h hf

/-- Topological DBA axioms are preserved under surjective `DoubleBooleanOpHom`s. -/
theorem IsTopologicalDBA.of_surjective_opHom {D E : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanOperators D] [DoubleBooleanAlgebra E] [DoubleBooleanOperators E]
    {f : DoubleBooleanOpHom D E} (hf : Function.Surjective f) [IsTopologicalDBA D] :
    IsTopologicalDBA E where
  opI_dbaLE y := by
    obtain ⟨x, rfl⟩ := hf y; rw [← f.map_opI]; exact f.map_dbaLE (IsTopologicalDBA.opI_dbaLE x)
  dbaLE_opC y := by
    obtain ⟨x, rfl⟩ := hf y; rw [← f.map_opC]; exact f.map_dbaLE (IsTopologicalDBA.dbaLE_opC x)
  opI_opI y := by obtain ⟨x, rfl⟩ := hf y; rw [← f.map_opI, ← f.map_opI, IsTopologicalDBA.opI_opI]
  opC_opC y := by obtain ⟨x, rfl⟩ := hf y; rw [← f.map_opC, ← f.map_opC, IsTopologicalDBA.opC_opC]

/-- Any operator quotient of a topological double Boolean algebra is topological. -/
instance DoubleBooleanOpCon.Quotient.instIsTopologicalDBA {D : Type*} [DoubleBooleanAlgebra D]
    [DoubleBooleanOperators D] (c : DoubleBooleanOpCon D) [IsTopologicalDBA D] :
    IsTopologicalDBA c.Quotient := IsTopologicalDBA.of_surjective_opHom c.mkOpHom_surjective

/-! ### Antisymmetrization quotient of a double Boolean preorder (Lindenbaum–Tarski) -/

/-- A preordered double Boolean algebra structure on `α` satisfying monotonicity/antitonicity
rules, `le_of_inf_sup`, and Wille's 23 equational axioms modulo `le a b ∧ le b a`. -/
structure DoubleBooleanPreorder (α : Type*) extends Preorder α where
  of ::
  /-- Join operation on the preorder carrier. -/
  sup : α → α → α
  /-- Meet operation on the preorder carrier. -/
  inf : α → α → α
  /-- Primary negation operation on the preorder carrier. -/
  neg : α → α
  /-- Secondary opposition operation on the preorder carrier. -/
  opp : α → α
  /-- Top constant on the preorder carrier. -/
  top : α
  /-- Bottom constant on the preorder carrier. -/
  bot : α
  inf_le_inf_right : ∀ {a b c : α}, le a b → le (inf a c) (inf b c)
  inf_le_inf_left : ∀ {a b c : α}, le b c → le (inf a b) (inf a c)
  sup_le_sup_right : ∀ {a b c : α}, le a b → le (sup a c) (sup b c)
  sup_le_sup_left : ∀ {a b c : α}, le b c → le (sup a b) (sup a c)
  neg_le_neg : ∀ {a b : α}, le a b → le (neg b) (neg a)
  opp_le_opp : ∀ {a b : α}, le a b → le (opp b) (opp a)
  le_of_inf_sup : ∀ {a b : α},
    (le (inf a b) (inf a a) ∧ le (inf a a) (inf a b)) →
    (le (sup a b) (sup b b) ∧ le (sup b b) (sup a b)) → le a b
  inf_self_inf : ∀ a b : α, le (inf (inf a a) b) (inf a b) ∧ le (inf a b) (inf (inf a a) b)
  inf_comm : ∀ a b : α, le (inf a b) (inf b a) ∧ le (inf b a) (inf a b)
  inf_assoc : ∀ a b c : α,
    le (inf a (inf b c)) (inf (inf a b) c) ∧ le (inf (inf a b) c) (inf a (inf b c))
  neg_inf_self : ∀ a : α, le (neg (inf a a)) (neg a) ∧ le (neg a) (neg (inf a a))
  inf_sup_self : ∀ a b : α, le (inf a (sup a b)) (inf a a) ∧ le (inf a a) (inf a (sup a b))
  inf_bSup_distrib : ∀ a b c : α,
    le (inf a (neg (inf (neg b) (neg c)))) (neg (inf (neg (inf a b)) (neg (inf a c)))) ∧
    le (neg (inf (neg (inf a b)) (neg (inf a c)))) (inf a (neg (inf (neg b) (neg c))))
  inf_bSup_self : ∀ a b : α,
    le (inf a (neg (inf (neg a) (neg b)))) (inf a a) ∧
    le (inf a a) (inf a (neg (inf (neg a) (neg b))))
  neg_neg_inf : ∀ a b : α, le (neg (neg (inf a b))) (inf a b) ∧ le (inf a b) (neg (neg (inf a b)))
  inf_neg_self : ∀ a : α, le (inf a (neg a)) bot ∧ le bot (inf a (neg a))
  neg_bot : le (neg bot) (inf top top) ∧ le (inf top top) (neg bot)
  neg_top : le (neg top) bot ∧ le bot (neg top)
  sup_self_sup : ∀ a b : α, le (sup (sup a a) b) (sup a b) ∧ le (sup a b) (sup (sup a a) b)
  sup_comm : ∀ a b : α, le (sup a b) (sup b a) ∧ le (sup b a) (sup a b)
  sup_assoc : ∀ a b c : α,
    le (sup a (sup b c)) (sup (sup a b) c) ∧ le (sup (sup a b) c) (sup a (sup b c))
  opp_sup_self : ∀ a : α, le (opp (sup a a)) (opp a) ∧ le (opp a) (opp (sup a a))
  sup_inf_self : ∀ a b : α, le (sup a (inf a b)) (sup a a) ∧ le (sup a a) (sup a (inf a b))
  sup_bInf_distrib : ∀ a b c : α,
    le (sup a (opp (sup (opp b) (opp c)))) (opp (sup (opp (sup a b)) (opp (sup a c)))) ∧
    le (opp (sup (opp (sup a b)) (opp (sup a c)))) (sup a (opp (sup (opp b) (opp c))))
  sup_bInf_self : ∀ a b : α,
    le (sup a (opp (sup (opp a) (opp b)))) (sup a a) ∧
    le (sup a a) (sup a (opp (sup (opp a) (opp b))))
  opp_opp_sup : ∀ a b : α, le (opp (opp (sup a b))) (sup a b) ∧ le (sup a b) (opp (opp (sup a b)))
  sup_opp_self : ∀ a : α, le (sup a (opp a)) top ∧ le top (sup a (opp a))
  opp_top : le (opp top) (sup bot bot) ∧ le (sup bot bot) (opp top)
  opp_bot : le (opp bot) top ∧ le top (opp bot)
  compat : ∀ a : α,
    le (sup (inf a a) (inf a a)) (inf (sup a a) (sup a a)) ∧
    le (inf (sup a a) (sup a a)) (sup (inf a a) (inf a a))

/-- Underlying `Preorder` of a `DoubleBooleanPreorder`. -/
add_decl_doc DoubleBooleanPreorder.toPreorder

namespace DoubleBooleanPreorder
section Quotient
variable {α : Type*} (P : DoubleBooleanPreorder α)

/-- Mutual comparability `P.le a b ∧ P.le b a` on a `DoubleBooleanPreorder`. -/
@[expose] def equiv (a b : α) : Prop := P.le a b ∧ P.le b a

theorem equiv_def (a b : α) : P.equiv a b = (P.le a b ∧ P.le b a) := rfl

@[simp] theorem equiv_iff (a b : α) : P.equiv a b ↔ P.le a b ∧ P.le b a := Iff.rfl

/-- Antisymmetrization `Setoid` of `P`. -/
@[expose] def setoid : Setoid α where
  r := P.equiv
  iseqv := ⟨fun a ↦ ⟨P.le_refl a, P.le_refl a⟩, fun h ↦ ⟨h.2, h.1⟩,
    fun h₁ h₂ ↦ ⟨P.le_trans _ _ _ h₁.1 h₂.1, P.le_trans _ _ _ h₂.2 h₁.2⟩⟩

/-- Antisymmetrization quotient carrier of a `DoubleBooleanPreorder`. -/
@[expose] def Quotient : Type _ := _root_.Quotient P.setoid

/-- Canonical projection `α → P.Quotient`. -/
@[expose] def mk (a : α) : P.Quotient := _root_.Quotient.mk P.setoid a

/-- Induction principle for elements of `P.Quotient`. -/
protected theorem ind {motive : P.Quotient → Prop}
    (h : ∀ a : α, motive (P.mk a)) (q : P.Quotient) : motive q := _root_.Quotient.ind h q

/-- Binary induction principle for elements of `P.Quotient`. -/
protected theorem ind₂ {motive : P.Quotient → P.Quotient → Prop}
    (h : ∀ a b : α, motive (P.mk a) (P.mk b)) (q₁ q₂ : P.Quotient) : motive q₁ q₂ :=
  _root_.Quotient.inductionOn₂ q₁ q₂ h

/-- Ternary induction principle for elements of `P.Quotient`. -/
protected theorem ind₃ {motive : P.Quotient → P.Quotient → P.Quotient → Prop}
    (h : ∀ a b c : α, motive (P.mk a) (P.mk b) (P.mk c)) (q₁ q₂ q₃ : P.Quotient) :
    motive q₁ q₂ q₃ := _root_.Quotient.inductionOn₃ q₁ q₂ q₃ h

/-- Equality of equivalence classes in `P.Quotient` via mutual comparability in `P`. -/
@[simp, grind =] theorem mk_eq_mk_iff (a b : α) : P.mk a = P.mk b ↔ P.le a b ∧ P.le b a :=
  ⟨fun h ↦ _root_.Quotient.exact h, fun h ↦ _root_.Quotient.sound h⟩

/-- Surjectivity of the canonical antisymmetrization projection `P.mk`. -/
theorem mk_surjective : Function.Surjective P.mk :=
  fun q ↦ _root_.Quotient.inductionOn q fun a ↦ ⟨a, rfl⟩

/-- `P.Quotient` is inhabited by the class of `P.bot`. -/
instance Quotient.instInhabited : Inhabited P.Quotient := ⟨P.mk P.bot⟩

protected theorem inf_equiv {a₁ b₁ a₂ b₂ : α} (h₁ : P.equiv a₁ b₁) (h₂ : P.equiv a₂ b₂) :
    P.equiv (P.inf a₁ a₂) (P.inf b₁ b₂) :=
  ⟨P.le_trans _ _ _ (P.inf_le_inf_right h₁.1) (P.inf_le_inf_left h₂.1),
   P.le_trans _ _ _ (P.inf_le_inf_right h₁.2) (P.inf_le_inf_left h₂.2)⟩

protected theorem sup_equiv {a₁ b₁ a₂ b₂ : α} (h₁ : P.equiv a₁ b₁) (h₂ : P.equiv a₂ b₂) :
    P.equiv (P.sup a₁ a₂) (P.sup b₁ b₂) :=
  ⟨P.le_trans _ _ _ (P.sup_le_sup_right h₁.1) (P.sup_le_sup_left h₂.1),
   P.le_trans _ _ _ (P.sup_le_sup_right h₁.2) (P.sup_le_sup_left h₂.2)⟩

/-- Canonical `DoubleBooleanAlgebra` instance on `P.Quotient`. -/
instance Quotient.instDoubleBooleanAlgebra : DoubleBooleanAlgebra P.Quotient where
  min := _root_.Quotient.lift₂ (fun a b ↦ P.mk (P.inf a b)) fun _ _ _ _ h₁ h₂ ↦
    _root_.Quotient.sound (P.inf_equiv h₁ h₂)
  max := _root_.Quotient.lift₂ (fun a b ↦ P.mk (P.sup a b)) fun _ _ _ _ h₁ h₂ ↦
    _root_.Quotient.sound (P.sup_equiv h₁ h₂)
  top := P.mk P.top; bot := P.mk P.bot
  neg := _root_.Quotient.lift (fun a ↦ P.mk (P.neg a)) fun _ _ h ↦
    _root_.Quotient.sound ⟨P.neg_le_neg h.2, P.neg_le_neg h.1⟩
  opp := _root_.Quotient.lift (fun a ↦ P.mk (P.opp a)) fun _ _ h ↦
    _root_.Quotient.sound ⟨P.opp_le_opp h.2, P.opp_le_opp h.1⟩
  inf_self_inf := P.ind₂ fun a b ↦ _root_.Quotient.sound (P.inf_self_inf a b)
  inf_comm := P.ind₂ fun a b ↦ _root_.Quotient.sound (P.inf_comm a b)
  inf_assoc := P.ind₃ fun a b c ↦ _root_.Quotient.sound (P.inf_assoc a b c)
  neg_inf_self := P.ind fun a ↦ _root_.Quotient.sound (P.neg_inf_self a)
  inf_sup_self := P.ind₂ fun a b ↦ _root_.Quotient.sound (P.inf_sup_self a b)
  inf_bSup_distrib := P.ind₃ fun a b c ↦ _root_.Quotient.sound (P.inf_bSup_distrib a b c)
  inf_bSup_self := P.ind₂ fun a b ↦ _root_.Quotient.sound (P.inf_bSup_self a b)
  neg_neg_inf := P.ind₂ fun a b ↦ _root_.Quotient.sound (P.neg_neg_inf a b)
  inf_neg_self := P.ind fun a ↦ _root_.Quotient.sound (P.inf_neg_self a)
  neg_bot := _root_.Quotient.sound P.neg_bot; neg_top := _root_.Quotient.sound P.neg_top
  sup_self_sup := P.ind₂ fun a b ↦ _root_.Quotient.sound (P.sup_self_sup a b)
  sup_comm := P.ind₂ fun a b ↦ _root_.Quotient.sound (P.sup_comm a b)
  sup_assoc := P.ind₃ fun a b c ↦ _root_.Quotient.sound (P.sup_assoc a b c)
  opp_sup_self := P.ind fun a ↦ _root_.Quotient.sound (P.opp_sup_self a)
  sup_inf_self := P.ind₂ fun a b ↦ _root_.Quotient.sound (P.sup_inf_self a b)
  sup_bInf_distrib := P.ind₃ fun a b c ↦ _root_.Quotient.sound (P.sup_bInf_distrib a b c)
  sup_bInf_self := P.ind₂ fun a b ↦ _root_.Quotient.sound (P.sup_bInf_self a b)
  opp_opp_sup := P.ind₂ fun a b ↦ _root_.Quotient.sound (P.opp_opp_sup a b)
  sup_opp_self := P.ind fun a ↦ _root_.Quotient.sound (P.sup_opp_self a)
  opp_top := _root_.Quotient.sound P.opp_top; opp_bot := _root_.Quotient.sound P.opp_bot
  inf_self_sup_self := P.ind fun a ↦ _root_.Quotient.sound (P.compat a)

@[simp, grind =] theorem mk_inf (a b : α) : P.mk a ⊓ P.mk b = P.mk (P.inf a b) := rfl

@[simp, grind =] theorem mk_sup (a b : α) : P.mk a ⊔ P.mk b = P.mk (P.sup a b) := rfl

@[simp, grind =] theorem mk_neg (a : α) : DoubleBooleanAlgebra.neg (P.mk a) = P.mk (P.neg a) := rfl

@[simp, grind =] theorem mk_opp (a : α) : DoubleBooleanAlgebra.opp (P.mk a) = P.mk (P.opp a) := rfl

@[simp, grind =] theorem mk_top : P.mk P.top = (⊤ : P.Quotient) := rfl

@[simp, grind =] theorem mk_bot : P.mk P.bot = (⊥ : P.Quotient) := rfl

/-- The antisymmetrization quotient `P.Quotient` is always contextual. -/
instance Quotient.instIsContextual : IsContextual P.Quotient where
  le_antisymm {q₁ q₂} h₁₂ h₂₁ := by
    obtain ⟨a, rfl⟩ := P.mk_surjective q₁; obtain ⟨b, rfl⟩ := P.mk_surjective q₂
    have hinf₁ : P.mk (P.inf a b) = P.mk (P.inf a a) := h₁₂.1
    have hsup₁ : P.mk (P.sup a b) = P.mk (P.sup b b) := h₁₂.2
    have hinf₂ : P.mk (P.inf b a) = P.mk (P.inf b b) := h₂₁.1
    have hsup₂ : P.mk (P.sup b a) = P.mk (P.sup a a) := h₂₁.2
    rw [P.mk_eq_mk_iff] at hinf₁ hsup₁ hinf₂ hsup₂ ⊢
    exact ⟨P.le_of_inf_sup hinf₁ hsup₁, P.le_of_inf_sup hinf₂ hsup₂⟩

/-- Left projection inequality `a ⊓ b ≤ a` derived in any `DoubleBooleanPreorder`. -/
theorem inf_le_left (a b : α) : P.le (P.inf a b) a := by
  have h := inf_dbaLE_left (P.mk a) (P.mk b)
  have h₁ : P.mk (P.inf (P.inf a b) a) = P.mk (P.inf (P.inf a b) (P.inf a b)) := h.1
  have h₂ : P.mk (P.sup (P.inf a b) a) = P.mk (P.sup a a) := h.2
  rw [P.mk_eq_mk_iff] at h₁ h₂; exact P.le_of_inf_sup h₁ h₂

/-- Right injection inequality `b ≤ a ⊔ b` derived in any `DoubleBooleanPreorder`. -/
theorem le_sup_right (a b : α) : P.le b (P.sup a b) := by
  have h := dbaLE_sup_right (P.mk a) (P.mk b)
  have h₁ : P.mk (P.inf b (P.sup a b)) = P.mk (P.inf b b) := h.1
  have h₂ : P.mk (P.sup b (P.sup a b)) = P.mk (P.sup (P.sup a b) (P.sup a b)) := h.2
  rw [P.mk_eq_mk_iff] at h₁ h₂; exact P.le_of_inf_sup h₁ h₂

/-- Order reflection for the Lindenbaum–Tarski quotient: `P.mk a ⊑ P.mk b ↔ P.le a b`. -/
@[simp, grind =] theorem mk_dbaLE_iff (a b : α) : P.mk a ⊑ P.mk b ↔ P.le a b := by
  constructor
  · intro h; have h₁ : P.mk (P.inf a b) = P.mk (P.inf a a) := h.1
    have h₂ : P.mk (P.sup a b) = P.mk (P.sup b b) := h.2
    rw [P.mk_eq_mk_iff] at h₁ h₂; exact P.le_of_inf_sup h₁ h₂
  · intro hab
    refine ⟨(P.mk_eq_mk_iff _ _).mpr ⟨?_, P.inf_le_inf_left hab⟩,
      (P.mk_eq_mk_iff _ _).mpr ⟨P.sup_le_sup_right hab, ?_⟩⟩
    · have hq : P.mk (P.inf a b) = P.mk (P.inf a (P.inf a b)) := by
        rw [← mk_inf, ← mk_inf, ← mk_inf, DoubleBooleanAlgebra.inf_assoc,
          DoubleBooleanAlgebra.inf_self_inf]
      exact P.le_trans _ _ _ ((P.mk_eq_mk_iff _ _).mp hq).1
        (P.inf_le_inf_left (P.inf_le_left a b))
    · have hq : P.mk (P.sup (P.sup a b) b) = P.mk (P.sup a b) := by
        rw [← mk_sup, ← mk_sup, ← DoubleBooleanAlgebra.sup_assoc, DoubleBooleanAlgebra.sup_sup_self]
      exact P.le_trans _ _ _ (P.sup_le_sup_right (P.le_sup_right a b))
        ((P.mk_eq_mk_iff _ _).mp hq).1

/-- Characterization of purity for the antisymmetrization quotient `P.Quotient`. -/
theorem isPure_quotient_iff :
    IsPure P.Quotient ↔ ∀ a : α, P.le a (P.inf a a) ∨ P.le (P.sup a a) a := by
  constructor
  · intro hp a; rcases @IsPure.inf_self_or_sup_self _ _ hp (P.mk a) with ha | ha
    · rw [mk_inf, P.mk_eq_mk_iff] at ha; exact Or.inl ha.2
    · rw [mk_sup, P.mk_eq_mk_iff] at ha; exact Or.inr ha.1
  · intro h; refine ⟨fun q ↦ ?_⟩; obtain ⟨a, rfl⟩ := P.mk_surjective q
    rcases h a with ha | ha
    · exact Or.inl ((P.mk_eq_mk_iff _ _).mpr ⟨P.inf_le_left a a, ha⟩)
    · exact Or.inr ((P.mk_eq_mk_iff _ _).mpr ⟨ha, P.le_sup_right a a⟩)

/-- Sufficient pointwise splitting criterion making `P.Quotient` pure. -/
theorem isPure_of_forall (h : ∀ a : α, P.le a (P.inf a a) ∨ P.le (P.sup a a) a) :
    IsPure P.Quotient := P.isPure_quotient_iff.mpr h

end Quotient
end DoubleBooleanPreorder

/-- A preordered double Boolean algebra with operators `opI, opC` modulo antisymmetrization. -/
structure DoubleBooleanOpPreorder (α : Type*) extends DoubleBooleanPreorder α where
  of ::
  /-- Interior-like unary modal operator on the preorder carrier. -/
  opI : α → α
  /-- Closure-like unary modal operator on the preorder carrier. -/
  opC : α → α
  opI_mono : ∀ {a b : α}, le a b → le (opI a) (opI b)
  opC_mono : ∀ {a b : α}, le a b → le (opC a) (opC b)
  opI_inf : ∀ a b : α,
    le (opI (inf a b)) (inf (opI a) (opI b)) ∧ le (inf (opI a) (opI b)) (opI (inf a b))
  opC_sup : ∀ a b : α,
    le (opC (sup a b)) (sup (opC a) (opC b)) ∧ le (sup (opC a) (opC b)) (opC (sup a b))
  opI_neg_bot : le (opI (neg bot)) (neg bot) ∧ le (neg bot) (opI (neg bot))
  opC_opp_top : le (opC (opp top)) (opp top) ∧ le (opp top) (opC (opp top))
  opI_inf_self : ∀ a : α, le (opI (inf a a)) (opI a) ∧ le (opI a) (opI (inf a a))
  opC_sup_self : ∀ a : α, le (opC (sup a a)) (opC a) ∧ le (opC a) (opC (sup a a))

namespace DoubleBooleanOpPreorder
section Quotient
variable {α : Type*} (P : DoubleBooleanOpPreorder α)

/-- Canonical `DoubleBooleanOperators` instance on `P.toDoubleBooleanPreorder.Quotient`. -/
instance Quotient.instDoubleBooleanOperators :
    DoubleBooleanOperators P.toDoubleBooleanPreorder.Quotient where
  opI := _root_.Quotient.lift (fun a ↦ P.toDoubleBooleanPreorder.mk (P.opI a)) fun _ _ h ↦
    _root_.Quotient.sound ⟨P.opI_mono h.1, P.opI_mono h.2⟩
  opC := _root_.Quotient.lift (fun a ↦ P.toDoubleBooleanPreorder.mk (P.opC a)) fun _ _ h ↦
    _root_.Quotient.sound ⟨P.opC_mono h.1, P.opC_mono h.2⟩
  opI_mono {q₁ q₂} hq := by
    obtain ⟨a, rfl⟩ := P.toDoubleBooleanPreorder.mk_surjective q₁
    obtain ⟨b, rfl⟩ := P.toDoubleBooleanPreorder.mk_surjective q₂
    change P.toDoubleBooleanPreorder.mk (P.opI a) ⊑ P.toDoubleBooleanPreorder.mk (P.opI b)
    rw [DoubleBooleanPreorder.mk_dbaLE_iff] at hq ⊢; exact P.opI_mono hq
  opC_mono {q₁ q₂} hq := by
    obtain ⟨a, rfl⟩ := P.toDoubleBooleanPreorder.mk_surjective q₁
    obtain ⟨b, rfl⟩ := P.toDoubleBooleanPreorder.mk_surjective q₂
    change P.toDoubleBooleanPreorder.mk (P.opC a) ⊑ P.toDoubleBooleanPreorder.mk (P.opC b)
    rw [DoubleBooleanPreorder.mk_dbaLE_iff] at hq ⊢; exact P.opC_mono hq
  opI_inf := P.toDoubleBooleanPreorder.ind₂ fun a b ↦ _root_.Quotient.sound (P.opI_inf a b)
  opC_sup := P.toDoubleBooleanPreorder.ind₂ fun a b ↦ _root_.Quotient.sound (P.opC_sup a b)
  opI_neg_bot := _root_.Quotient.sound P.opI_neg_bot; opC_opp_top :=
    _root_.Quotient.sound P.opC_opp_top
  opI_inf_self := P.toDoubleBooleanPreorder.ind fun a ↦ _root_.Quotient.sound (P.opI_inf_self a)
  opC_sup_self := P.toDoubleBooleanPreorder.ind fun a ↦ _root_.Quotient.sound (P.opC_sup_self a)

@[simp, grind =] theorem mk_opI (a : α) :
    DoubleBooleanAlgebra.opI (P.toDoubleBooleanPreorder.mk a) =
      P.toDoubleBooleanPreorder.mk (P.opI a) := rfl

@[simp, grind =] theorem mk_opC (a : α) :
    DoubleBooleanAlgebra.opC (P.toDoubleBooleanPreorder.mk a) =
      P.toDoubleBooleanPreorder.mk (P.opC a) := rfl

@[simp, grind =] theorem mk_dualI (a : α) :
    DoubleBooleanAlgebra.dualI (P.toDoubleBooleanPreorder.mk a) =
      P.toDoubleBooleanPreorder.mk (P.neg (P.opI (P.neg a))) := rfl

@[simp, grind =] theorem mk_dualC (a : α) :
    DoubleBooleanAlgebra.dualC (P.toDoubleBooleanPreorder.mk a) =
      P.toDoubleBooleanPreorder.mk (P.opp (P.opC (P.opp a))) := rfl

/-- Criterion equipping the antisymmetrization quotient of `P` with `IsTopologicalDBA`. -/
theorem isTopologicalDBA_quotient (hI_le : ∀ a : α, P.le (P.opI a) a)
    (hle_C : ∀ a : α, P.le a (P.opC a))
    (hII : ∀ a : α, P.le (P.opI a) (P.opI (P.opI a)))
    (hCC : ∀ a : α, P.le (P.opC (P.opC a)) (P.opC a)) :
    IsTopologicalDBA P.toDoubleBooleanPreorder.Quotient where
  opI_dbaLE q := by
    obtain ⟨a, rfl⟩ := P.toDoubleBooleanPreorder.mk_surjective q
    rw [mk_opI, DoubleBooleanPreorder.mk_dbaLE_iff]; exact hI_le a
  dbaLE_opC q := by
    obtain ⟨a, rfl⟩ := P.toDoubleBooleanPreorder.mk_surjective q
    rw [mk_opC, DoubleBooleanPreorder.mk_dbaLE_iff]; exact hle_C a
  opI_opI q := by
    obtain ⟨a, rfl⟩ := P.toDoubleBooleanPreorder.mk_surjective q
    rw [mk_opI, mk_opI, DoubleBooleanPreorder.mk_eq_mk_iff]; exact ⟨hI_le (P.opI a), hII a⟩
  opC_opC q := by
    obtain ⟨a, rfl⟩ := P.toDoubleBooleanPreorder.mk_surjective q
    rw [mk_opC, mk_opC, DoubleBooleanPreorder.mk_eq_mk_iff]; exact ⟨hCC a, hle_C (P.opC a)⟩

end Quotient
end DoubleBooleanOpPreorder

/-! ### Concrete non-vacuity and separation witnesses -/

private def optVal : Option Bool → Bool
  | none => false
  | some b => b

@[instance_reducible]
private def optDBA : DoubleBooleanAlgebra (Option Bool) where
  min x y := some (optVal x && optVal y); max x y := some (optVal x || optVal y)
  top := some true; bot := some false; neg x := some (!optVal x); opp x := some (!optVal x)
  inf_self_inf x y := by cases x <;> cases y <;> simp [optVal]
  inf_comm x y := by cases x <;> cases y <;> simp [optVal, Bool.and_comm]
  inf_assoc x y z := by cases x <;> cases y <;> cases z <;> simp [optVal, Bool.and_assoc]
  neg_inf_self x := by cases x <;> simp [optVal]
  inf_sup_self x y := by rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl
  inf_bSup_distrib x y z := by
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rcases z with _ | (_ | _) <;> rfl
  inf_bSup_self x y := by rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl
  neg_neg_inf x y := by cases x <;> cases y <;> simp [optVal]
  inf_neg_self x := by cases x <;> simp [optVal]
  neg_bot := rfl; neg_top := rfl
  sup_self_sup x y := by cases x <;> cases y <;> simp [optVal]
  sup_comm x y := by cases x <;> cases y <;> simp [optVal, Bool.or_comm]
  sup_assoc x y z := by cases x <;> cases y <;> cases z <;> simp [optVal, Bool.or_assoc]
  opp_sup_self x := by cases x <;> simp [optVal]
  sup_inf_self x y := by rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl
  sup_bInf_distrib x y z := by
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rcases z with _ | (_ | _) <;> rfl
  sup_bInf_self x y := by rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl
  opp_opp_sup x y := by cases x <;> cases y <;> simp [optVal]
  sup_opp_self x := by cases x <;> simp [optVal]
  opp_top := rfl; opp_bot := rfl; inf_self_sup_self x := by cases x <;> simp [optVal]

/-- Concrete congruence quotient witness: on `Option Bool`, a non-pure, non-contextual
topological DBA admits a proper nontrivial operator congruence (`⊥ < c < ⊤`) whose quotient
is pure, contextual, topological, and nontrivial. -/
theorem exists_nontrivial_nonPure_opQuotient_isTopological_isPure :
    ∃ (D : DoubleBooleanAlgebra (Option Bool)) (ops : @DoubleBooleanOperators (Option Bool) D)
      (c : @DoubleBooleanOpCon (Option Bool) D ops),
      ¬ @IsPure (Option Bool) D ∧ @IsTopologicalDBA (Option Bool) D ops ∧
      c ≠ ⊥ ∧ c ≠ ⊤ ∧ Nontrivial c.Quotient ∧ IsPure c.Quotient ∧ IsTopologicalDBA c.Quotient := by
  let _ : DoubleBooleanAlgebra (Option Bool) := optDBA
  let _ : DoubleBooleanOperators (Option Bool) := trivialProjectionOperators (Option Bool)
  let _ : DoubleBooleanAlgebra Bool := BooleanAlgebra.toDoubleBooleanAlgebra
  let _ : DoubleBooleanOperators Bool := booleanAlgebraOperators Bool
  let f : DoubleBooleanOpHom (Option Bool) Bool :=
    { toFun := optVal, map_inf' := fun _ _ ↦ rfl, map_sup' := fun _ _ ↦ rfl,
      map_neg' := fun _ ↦ rfl, map_opp' := fun _ ↦ rfl, map_top' := rfl, map_bot' := rfl,
      map_opI' := fun x ↦ by rcases x with _ | (_ | _) <;> rfl,
      map_opC' := fun x ↦ by rcases x with _ | (_ | _) <;> rfl }
  let c : DoubleBooleanOpCon (Option Bool) := f.ker
  refine ⟨optDBA, trivialProjectionOperators (Option Bool), c, fun hp ↦ ?_,
    isTopologicalDBA_trivialProjectionOperators (Option Bool), fun hc ↦ ?_, fun hc ↦ ?_,
    ⟨⟨c.mk (some true), c.mk (some false), ?_⟩⟩, ?_,
    @DoubleBooleanOpCon.Quotient.instIsTopologicalDBA _ optDBA _ c
      (isTopologicalDBA_trivialProjectionOperators _)⟩
  · have h := @IsPure.inf_self_or_sup_self _ optDBA hp none
    change some false = none ∨ some false = none at h; rcases h with h | h <;> cases h
  · have hrel : (⊥ : DoubleBooleanOpCon (Option Bool)) none (some false) := by
      have : c none (some false) := rfl; rwa [hc] at this
    rw [DoubleBooleanOpCon.bot_rel] at hrel; cases hrel
  · have hrel : c (some true) (some false) := by rw [hc]; exact trivial
    exact Bool.noConfusion hrel
  · intro h; exact Bool.noConfusion ((c.mk_eq_iff).mp h)
  · change IsPure c.toDoubleBooleanCon.Quotient; rw [DoubleBooleanCon.isPure_quotient_iff]
    intro x; rcases x with _ | (_ | _) <;> exact Or.inl rfl

/-- Concrete non-antisymmetric `DoubleBooleanOpPreorder` witness whose Lindenbaum–Tarski
quotient is nontrivial, pure, contextual, topological, and has non-identity `opI` and `opC`. -/
theorem exists_nontrivial_nonAntisymm_opPreorder_quotient :
    ∃ P : DoubleBooleanOpPreorder (Set Bool × Bool),
      (∃ a b, a ≠ b ∧ P.le a b ∧ P.le b a) ∧ Nontrivial P.toDoubleBooleanPreorder.Quotient ∧
      IsPure P.toDoubleBooleanPreorder.Quotient ∧
      IsTopologicalDBA P.toDoubleBooleanPreorder.Quotient ∧
      (∃ q : P.toDoubleBooleanPreorder.Quotient, opI q ≠ q) ∧
      (∃ q : P.toDoubleBooleanPreorder.Quotient, opC q ≠ q) := by
  let _ : DoubleBooleanAlgebra (Set Bool) := BooleanAlgebra.toDoubleBooleanAlgebra
  let _ : DoubleBooleanOperators (Set Bool) := indiscreteSetOperators Bool
  let P : DoubleBooleanOpPreorder (Set Bool × Bool) :=
    { le := fun x y ↦ x.1 ⊑ y.1
      lt := fun x y ↦ x.1 ⊑ y.1 ∧ ¬ y.1 ⊑ x.1
      sup := fun x y ↦ (x.1 ⊔ y.1, false), inf := fun x y ↦ (x.1 ⊓ y.1, false)
      neg := fun x ↦ (neg x.1, false), opp := fun x ↦ (opp x.1, false)
      top := (⊤, false), bot := (⊥, false)
      opI := fun x ↦ (opI x.1, false), opC := fun x ↦ (opC x.1, false)
      le_refl := fun x ↦ dbaLE_refl x.1, le_trans := fun _ _ _ ↦ dbaLE_trans
      inf_le_inf_right := fun h ↦ inf_dbaLE_inf_right h _
      inf_le_inf_left := fun {a _ _} h ↦ by
        rw [inf_comm a.1 _, inf_comm a.1 _]; exact inf_dbaLE_inf_right h a.1
      sup_le_sup_right := fun h ↦ sup_dbaLE_sup_right h _
      sup_le_sup_left := fun {a _ _} h ↦ by
        rw [sup_comm a.1 _, sup_comm a.1 _]; exact sup_dbaLE_sup_right h a.1
      neg_le_neg := fun h ↦ ((dbaLE_iff_neg_and_opp _ _).mp h).1
      opp_le_opp := fun h ↦ ((dbaLE_iff_neg_and_opp _ _).mp h).2
      le_of_inf_sup := fun h₁ h₂ ↦ ⟨by simpa using (dbaLE_antisymm_iff.mp h₁).1,
        by simpa using (dbaLE_antisymm_iff.mp h₂).2⟩
      inf_self_inf := fun x y ↦ dbaLE_of_eq (inf_self_inf x.1 y.1)
      inf_comm := fun x y ↦ dbaLE_of_eq (inf_comm x.1 y.1)
      inf_assoc := fun x y z ↦ dbaLE_of_eq (inf_assoc x.1 y.1 z.1)
      neg_inf_self := fun x ↦ dbaLE_of_eq (neg_inf_self x.1)
      inf_sup_self := fun x y ↦ dbaLE_of_eq (inf_sup_self x.1 y.1)
      inf_bSup_distrib := fun x y z ↦ dbaLE_of_eq (inf_bSup_distrib x.1 y.1 z.1)
      inf_bSup_self := fun x y ↦ dbaLE_of_eq (inf_bSup_self x.1 y.1)
      neg_neg_inf := fun x y ↦ dbaLE_of_eq (neg_neg_inf x.1 y.1)
      inf_neg_self := fun x ↦ dbaLE_of_eq (inf_neg_self x.1)
      neg_bot := dbaLE_of_eq neg_bot, neg_top := dbaLE_of_eq neg_top
      sup_self_sup := fun x y ↦ dbaLE_of_eq (sup_self_sup x.1 y.1)
      sup_comm := fun x y ↦ dbaLE_of_eq (sup_comm x.1 y.1)
      sup_assoc := fun x y z ↦ dbaLE_of_eq (sup_assoc x.1 y.1 z.1)
      opp_sup_self := fun x ↦ dbaLE_of_eq (opp_sup_self x.1)
      sup_inf_self := fun x y ↦ dbaLE_of_eq (sup_inf_self x.1 y.1)
      sup_bInf_distrib := fun x y z ↦ dbaLE_of_eq (sup_bInf_distrib x.1 y.1 z.1)
      sup_bInf_self := fun x y ↦ dbaLE_of_eq (sup_bInf_self x.1 y.1)
      opp_opp_sup := fun x y ↦ dbaLE_of_eq (opp_opp_sup x.1 y.1)
      sup_opp_self := fun x ↦ dbaLE_of_eq (sup_opp_self x.1)
      opp_top := dbaLE_of_eq opp_top, opp_bot := dbaLE_of_eq opp_bot
      compat := fun x ↦ dbaLE_of_eq (inf_self_sup_self x.1)
      opI_mono := fun h ↦ opI_mono h, opC_mono := fun h ↦ opC_mono h
      opI_inf := fun x y ↦ dbaLE_of_eq (opI_inf x.1 y.1)
      opC_sup := fun x y ↦ dbaLE_of_eq (opC_sup x.1 y.1)
      opI_neg_bot := dbaLE_of_eq opI_neg_bot, opC_opp_top := dbaLE_of_eq opC_opp_top
      opI_inf_self := fun x ↦ dbaLE_of_eq (opI_inf_self x.1)
      opC_sup_self := fun x ↦ dbaLE_of_eq (opC_sup_self x.1) }
  have htop : IsTopologicalDBA (Set Bool) := isTopologicalDBA_indiscreteSetOperators Bool
  refine ⟨P, ⟨(∅, false), (∅, true), fun h ↦ Bool.noConfusion (congrArg Prod.snd h),
    dbaLE_refl (∅ : Set Bool), dbaLE_refl (∅ : Set Bool)⟩,
    ⟨⟨P.toDoubleBooleanPreorder.mk (Set.univ, false), P.toDoubleBooleanPreorder.mk (∅, false), ?_⟩⟩,
    P.toDoubleBooleanPreorder.isPure_of_forall fun x ↦ Or.inl (dbaLE_of_eq (inf_idem x.1).symm).1,
    P.isTopologicalDBA_quotient (fun x ↦ htop.opI_dbaLE x.1) (fun x ↦ htop.dbaLE_opC x.1)
      (fun x ↦ (dbaLE_of_eq (htop.opI_opI x.1)).2) (fun x ↦ (dbaLE_of_eq (htop.opC_opC x.1)).1),
    ⟨P.toDoubleBooleanPreorder.mk ({true}, false), ?_⟩,
    ⟨P.toDoubleBooleanPreorder.mk ({true}, false), ?_⟩⟩
  · intro h; have hle := ((P.toDoubleBooleanPreorder.mk_eq_mk_iff _ _).mp h).1
    rw [show P.le (Set.univ, false) (∅, false) ↔ (Set.univ : Set Bool) ⊑ ∅ from Iff.rfl,
      BooleanAlgebra.dbaLE_iff_le] at hle
    exact Set.empty_ne_univ (Set.subset_empty_iff.mp hle).symm
  · intro h; have hle := ((P.toDoubleBooleanPreorder.mk_eq_mk_iff _ _).mp h).2
    have hne : ({true} : Set Bool) ≠ Set.univ := fun hs ↦ by
      have : false ∈ ({true} : Set Bool) := hs ▸ Set.mem_univ false; simp at this
    change ({true} : Set Bool) ⊑ opI {true} at hle
    rw [indiscreteSetOperators_opI_of_ne_univ Bool hne, BooleanAlgebra.dbaLE_iff_le] at hle
    exact Set.singleton_ne_empty true (Set.subset_empty_iff.mp hle)
  · intro h; have hle := ((P.toDoubleBooleanPreorder.mk_eq_mk_iff _ _).mp h).1
    have hne : ({true} : Set Bool) ≠ ∅ := Set.singleton_ne_empty true
    change opC ({true} : Set Bool) ⊑ {true} at hle
    rw [indiscreteSetOperators_opC_of_ne_empty Bool hne, BooleanAlgebra.dbaLE_iff_le] at hle
    have : false ∈ ({true} : Set Bool) := hle (Set.mem_univ false); simp at this

end DoubleBooleanAlgebra
end Order
