module

public import PaperLib.Order.Heyting.DeMorganHeyting.Basic
public import PaperLib.Logic.Propositional.BasicLogic.Specialization
public import PaperLib.Logic.MatrixLogic.Consequence
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Heyting.Hom
public import Mathlib.Order.Sublattice
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.Ring.Parity

/-!
# Gödel Algebras with Involution

Formalizes **Gödel algebras with involution** ($G_\sim$-algebras), their $\Delta$/$\sim$ calculus,
chain and ternary discriminator equations, constructors (`ofLinearOrder`, products, powers, Boolean
and BL-algebra bridges), morphisms, isomorphisms, subalgebra complete lattice, unit-interval and
finite chain models (`GVChain n`), first-order signature `godelInvLang`, and logical matrices.
-/

public section

namespace PaperLib

section CoreClass

/-- A **Gödel algebra with involution** ($G_\sim$-algebra) is a De Morgan Heyting algebra
satisfying prelinearity `(a ⇨ b) ⊔ (b ⇨ a) = ⊤` and the Baaz–Monteiro $\Delta$-axioms for
`Δa := (inv a) ⇨ ⊥`. -/
class GodelInvAlgebra (A : Type*) extends DeMorganHeytingAlgebra A where
  /-- Prelinearity law: `(a ⇨ b) ⊔ (b ⇨ a) = ⊤`. -/
  prelinear : ∀ a b : A, (a ⇨ b) ⊔ (b ⇨ a) = ⊤
  /-- Heyting pseudocomplement is bounded above by the involution: `a ⇨ ⊥ ≤ inv a`. -/
  himp_bot_le_inv : ∀ a : A, a ⇨ ⊥ ≤ InvolutionLattice.inv a
  /-- Contraposition inequality under `Δ`: `Δ(a ⇨ b) ≤ Δ(inv b ⇨ inv a)`. -/
  delta_himp_le : ∀ a b : A, ((InvolutionLattice.inv (a ⇨ b)) ⇨ ⊥) ≤
    ((InvolutionLattice.inv (InvolutionLattice.inv b ⇨ InvolutionLattice.inv a)) ⇨ ⊥)
  /-- Excluded middle for `Δ`: `Δa ⊔ ¬Δa = ⊤`. -/
  delta_sup_neg_delta : ∀ a : A,
    ((InvolutionLattice.inv a) ⇨ ⊥) ⊔ (((InvolutionLattice.inv a) ⇨ ⊥) ⇨ ⊥) = ⊤
  /-- Join distributivity bound for `Δ`: `Δ(a ⊔ b) ≤ Δa ⊔ Δb`. -/
  delta_sup_le : ∀ a b : A, ((InvolutionLattice.inv (a ⊔ b)) ⇨ ⊥) ≤
    ((InvolutionLattice.inv a) ⇨ ⊥) ⊔ ((InvolutionLattice.inv b) ⇨ ⊥)
  /-- Implication distributivity bound for `Δ`: `Δ(a ⇨ b) ≤ Δa ⇨ Δb`. -/
  delta_himp_distrib : ∀ a b : A, ((InvolutionLattice.inv (a ⇨ b)) ⇨ ⊥) ≤
    ((InvolutionLattice.inv a) ⇨ ⊥) ⇨ ((InvolutionLattice.inv b) ⇨ ⊥)

attribute [simp, grind =] GodelInvAlgebra.prelinear

namespace GodelInvAlgebra

/-- Extensionality for `GodelInvAlgebra` structures on the same carrier `A`. -/
@[ext]
theorem ext {A : Type*} {G₁ G₂ : GodelInvAlgebra A}
    (hle : ∀ a b : A, G₁.le a b ↔ G₂.le a b)
    (hinv : ∀ a : A, @InvolutionLattice.inv A G₁.toInvolutionLattice a =
      @InvolutionLattice.inv A G₂.toInvolutionLattice a) : G₁ = G₂ := by
  cases G₁ with | @mk dm₁ _ _ _ _ _ _ => cases G₂ with | @mk dm₂ _ _ _ _ _ _ =>
  cases dm₁ with | @mk hey₁ inv₁ ha₁ hi₁ => cases dm₂ with | @mk hey₂ inv₂ ha₂ hi₂ =>
  have hhey : hey₁ = hey₂ := by
    cases hey₁ with | @mk g₁ b₁ c₁ hb₁ => cases hey₂ with | @mk g₂ b₂ c₂ hb₂ =>
    cases g₁ with | @mk lat₁ t₁ imp₁ lh₁ => cases g₂ with | @mk lat₂ t₂ imp₂ lh₂ =>
    cases imp₁ with | mk f₁ => cases imp₂ with | mk f₂ =>
    cases c₁ with | mk k₁ => cases c₂ with | mk k₂ =>
    obtain rfl := Lattice.ext hle; let _ := lat₁.toPartialOrder
    obtain rfl : t₁ = t₂ := Subsingleton.elim _ _
    obtain rfl : b₁ = b₂ := Subsingleton.elim _ _
    obtain rfl : f₁ = f₂ := funext fun a ↦ funext fun b ↦ le_antisymm
      ((lh₂ (f₁ a b) a b).mpr ((lh₁ (f₁ a b) a b).mp le_rfl))
      ((lh₁ (f₂ a b) a b).mpr ((lh₂ (f₂ a b) a b).mp le_rfl))
    obtain rfl : k₁ = k₂ := funext fun a ↦ (hb₁ a).symm.trans (hb₂ a); rfl
  subst hhey; obtain rfl : inv₁ = inv₂ := funext hinv; rfl

section Calculus

variable {A : Type*} [GodelInvAlgebra A]

/-- The Baaz–Monteiro projection operator `Δa := (inv a) ⇨ ⊥` in a `GodelInvAlgebra`. -/
@[expose]
def delta (a : A) : A := (InvolutionLattice.inv a) ⇨ ⊥

/-- Definitional unfolding of `GodelInvAlgebra.delta`. -/
lemma delta_def (a : A) : delta a = (InvolutionLattice.inv a) ⇨ ⊥ := rfl

private lemma himp_bot_le_inv' (a : A) : a ⇨ ⊥ ≤ InvolutionLattice.inv a :=
  GodelInvAlgebra.himp_bot_le_inv a

private lemma delta_himp_le' (a b : A) :
    delta (a ⇨ b) ≤ delta (InvolutionLattice.inv b ⇨ InvolutionLattice.inv a) :=
  GodelInvAlgebra.delta_himp_le a b

private lemma delta_sup_neg_delta' (a : A) : delta a ⊔ (delta a ⇨ ⊥) = ⊤ :=
  GodelInvAlgebra.delta_sup_neg_delta a

private lemma delta_himp_distrib' (a b : A) : delta (a ⇨ b) ≤ delta a ⇨ delta b :=
  GodelInvAlgebra.delta_himp_distrib a b

/-- Involution of `⊤` is `⊥`. -/
theorem inv_top : InvolutionLattice.inv (⊤ : A) = ⊥ := InvolutionLattice.inv_top

/-- Involution of `⊥` is `⊤`. -/
theorem inv_bot : InvolutionLattice.inv (⊥ : A) = ⊤ := InvolutionLattice.inv_bot

/-- `Δ⊤ = ⊤` in any `GodelInvAlgebra`. -/
@[grind =] theorem delta_top : delta (⊤ : A) = ⊤ := by rw [delta_def, inv_top, bot_himp]

/-- `Δ⊥ = ⊥` in any `GodelInvAlgebra`. -/
@[grind =] theorem delta_bot : delta (⊥ : A) = ⊥ := by rw [delta_def, inv_bot, top_himp]

/-- Monotonicity of `delta`: `a ≤ b → delta a ≤ delta b`. -/
theorem delta_monotone : Monotone (delta : A → A) := fun _ _ hab ↦
  himp_le_himp_right (InvolutionLattice.inv_antitone hab)

/-- `delta a ≤ a` in any `GodelInvAlgebra`. -/
theorem delta_le_self (a : A) : delta a ≤ a := by
  rw [delta_def]; simpa only [InvolutionLattice.inv_inv] using
    himp_bot_le_inv' (InvolutionLattice.inv a)

/-- `delta a = ⊤` if and only if `a = ⊤`. -/
@[grind =] theorem delta_eq_top_iff {a : A} : delta a = ⊤ ↔ a = ⊤ :=
  ⟨fun h ↦ top_le_iff.mp (h ▸ delta_le_self a), fun h ↦ by rw [h, delta_top]⟩

/-- Idempotence of `delta`: `delta (delta a) = delta a`. -/
@[grind =] theorem delta_idem (a : A) : delta (delta a) = delta a :=
  le_antisymm (delta_le_self _)
    (by simpa only [top_himp, inv_top, ← delta_def] using delta_himp_le' (⊤ : A) a)

/-- Involution of `delta a` coincides with its Heyting pseudocomplement `delta a ⇨ ⊥`. -/
theorem inv_delta (a : A) : InvolutionLattice.inv (delta a) = delta a ⇨ ⊥ := by
  refine le_antisymm ?_ (himp_bot_le_inv' (delta a)); rw [le_himp_iff]
  have hinf : InvolutionLattice.inv (delta a) ⊓ delta (delta a) = ⊥ := by
    rw [delta_def (delta a), himp_bot, inf_compl_self]
  rw [delta_idem a] at hinf; exact hinf.le

/-- `delta` distributes over binary meets: `delta (a ⊓ b) = delta a ⊓ delta b`. -/
@[grind =] theorem delta_inf (a b : A) : delta (a ⊓ b) = delta a ⊓ delta b := by
  rw [delta_def, InvolutionLattice.inv_inf, himp_bot, compl_sup, ← himp_bot, ← himp_bot,
    ← delta_def, ← delta_def]

/-- `delta` distributes over binary joins: `delta (a ⊔ b) = delta a ⊔ delta b`. -/
@[grind =] theorem delta_sup (a b : A) : delta (a ⊔ b) = delta a ⊔ delta b :=
  le_antisymm (GodelInvAlgebra.delta_sup_le a b)
    (sup_le (delta_monotone le_sup_left) (delta_monotone le_sup_right))

/-- Contraposition equality under `delta`: `delta (a ⇨ b) = delta (inv b ⇨ inv a)`. -/
@[grind =] theorem delta_himp (a b : A) :
    delta (a ⇨ b) = delta (InvolutionLattice.inv b ⇨ InvolutionLattice.inv a) :=
  le_antisymm (delta_himp_le' a b) (by
    simpa only [InvolutionLattice.inv_inv] using
      delta_himp_le' (InvolutionLattice.inv b) (InvolutionLattice.inv a))

/-- `delta (delta a ⇨ b) = delta a ⇨ delta b` in any `GodelInvAlgebra`. -/
@[grind =] theorem delta_delta_himp (a b : A) : delta (delta a ⇨ b) = delta a ⇨ delta b := by
  refine le_antisymm ((delta_himp_distrib' (delta a) b).trans (by rw [delta_idem a])) ?_
  have hid : delta (delta a ⇨ ⊥) = delta a ⇨ ⊥ := by
    rw [delta_def (delta a ⇨ ⊥), ← inv_delta a, InvolutionLattice.inv_inv, inv_delta a]
  calc delta a ⇨ delta b = (delta a ⇨ delta b) ⊓ ⊤ := (inf_top_eq _).symm
    _ = (delta a ⇨ delta b) ⊓ (delta a ⊔ (delta a ⇨ ⊥)) := by rw [delta_sup_neg_delta' a]
    _ = ((delta a ⇨ delta b) ⊓ delta a) ⊔ ((delta a ⇨ delta b) ⊓ (delta a ⇨ ⊥)) :=
      inf_sup_left _ _ _
    _ ≤ delta (delta a ⇨ b) := sup_le (himp_inf_le.trans (delta_monotone le_himp))
      (inf_le_right.trans (hid ▸ delta_monotone (himp_le_himp_left bot_le)))

/-- Prelinearity under `delta`: `delta (a ⇨ b) ⊔ delta (b ⇨ a) = ⊤`. -/
theorem delta_himp_sup (a b : A) : delta (a ⇨ b) ⊔ delta (b ⇨ a) = ⊤ := by
  rw [← delta_sup, prelinear, delta_top]

end Calculus

section LinearAndDiscriminator

variable {A : Type*} [GodelInvAlgebra A]

/-- Order-reversal equivalence of `inv` on a linearly ordered `GodelInvAlgebra`. -/
theorem inv_le_inv_iff_of_linear [Std.Total (α := A) (· ≤ ·)] (a b : A) :
    InvolutionLattice.inv a ≤ InvolutionLattice.inv b ↔ b ≤ a := by
  rcases total_of (· ≤ ·) a b with hab | hba
  · exact ⟨fun h ↦ (le_antisymm (InvolutionLattice.inv_le_inv_iff.mp h) hab).le,
      fun h ↦ InvolutionLattice.inv_antitone h⟩
  · exact ⟨fun _ ↦ hba, fun _ ↦ InvolutionLattice.inv_antitone hba⟩

/-- Strict order-reversal equivalence of `inv` on a linearly ordered `GodelInvAlgebra`. -/
theorem inv_lt_inv_iff_of_linear [Std.Total (α := A) (· ≤ ·)] (a b : A) :
    InvolutionLattice.inv a < InvolutionLattice.inv b ↔ b < a := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, inv_le_inv_iff_of_linear, inv_le_inv_iff_of_linear]

/-- In a linearly ordered `GodelInvAlgebra`, if `b < a`, then `a ⇨ b = b`. -/
theorem himp_eq_of_lt_of_linear [Std.Total (α := A) (· ≤ ·)] {a b : A} (hba : b < a) :
    a ⇨ b = b := by
  have hinf : (a ⇨ b) ⊓ a = b := by rw [himp_inf_self, inf_eq_left.mpr hba.le]
  rcases total_of (· ≤ ·) (a ⇨ b) a with hle | hge
  · rwa [inf_eq_left.mpr hle] at hinf
  · rw [inf_eq_right.mpr hge] at hinf; exact absurd hinf.symm hba.ne

/-- In a linearly ordered `GodelInvAlgebra`, `delta a` is either `⊤` or `⊥`. -/
theorem delta_eq_top_or_bot_of_linear [Std.Total (α := A) (· ≤ ·)] (a : A) :
    delta a = ⊤ ∨ delta a = ⊥ := by
  rcases total_of (· ≤ ·) (⊤ : A) a with htop | hle
  · exact Or.inl (delta_eq_top_iff.mpr (top_le_iff.mp htop))
  · by_cases ha : a = ⊤; · exact Or.inl (by rw [ha, delta_top])
    have hlt : (⊥ : A) < InvolutionLattice.inv a := by
      rw [← inv_top, inv_lt_inv_iff_of_linear]; exact lt_of_le_of_ne hle ha
    exact Or.inr (by rw [delta_def, himp_eq_of_lt_of_linear hlt])

/-- Ternary discriminator term on a `GodelInvAlgebra`. -/
@[expose]
def discrim (x y z : A) : A :=
  let d := delta ((x ⇨ y) ⊓ (y ⇨ x)); (d ⊓ z) ⊔ ((d ⇨ ⊥) ⊓ x)

/-- Definitional unfolding of `GodelInvAlgebra.discrim`. -/
lemma discrim_def (x y z : A) : discrim x y z =
    (delta ((x ⇨ y) ⊓ (y ⇨ x)) ⊓ z) ⊔ ((delta ((x ⇨ y) ⊓ (y ⇨ x)) ⇨ ⊥) ⊓ x) := rfl

/-- First discriminator equation: `discrim x x z = z`. -/
@[simp, grind =] theorem discrim_self (x z : A) : discrim x x z = z := by
  rw [discrim_def, himp_self, inf_idem, delta_top, top_inf_eq, top_himp, bot_inf_eq, sup_bot_eq]

private lemma delta_himp_eq_bot_of_lt [Std.Total (α := A) (· ≤ ·)] {u v : A} (h : u < v) :
    delta (v ⇨ u) = ⊥ :=
  (delta_eq_top_or_bot_of_linear (v ⇨ u)).resolve_left fun htop ↦
    ((himp_eq_of_lt_of_linear h).symm ▸ h.trans_le le_top).ne (delta_eq_top_iff.mp htop)

/-- Second discriminator equation on a linearly ordered `GodelInvAlgebra`. -/
theorem discrim_of_ne [Std.Total (α := A) (· ≤ ·)] {x y z : A} (hxy : x ≠ y) :
    discrim x y z = x := by
  have hd : delta ((x ⇨ y) ⊓ (y ⇨ x)) = ⊥ := by
    rw [delta_inf]; rcases total_of (· ≤ ·) x y with hle | hge
    · rw [delta_himp_eq_bot_of_lt (lt_of_le_of_ne hle hxy), inf_bot_eq]
    · rw [delta_himp_eq_bot_of_lt (lt_of_le_of_ne hge hxy.symm), bot_inf_eq]
  rw [discrim_def, hd, bot_inf_eq, bot_himp, top_inf_eq, bot_sup_eq]

end LinearAndDiscriminator

end GodelInvAlgebra

end CoreClass

section ConstructorsAndInstances

private lemma antitone_inv_bot {A : Type*} [PartialOrder A] [BoundedOrder A]
    (f : A → A) (hanti : ∀ ⦃a b : A⦄, a ≤ b → f b ≤ f a) (hinv : ∀ a : A, f (f a) = a) :
    f ⊥ = ⊤ :=
  eq_top_iff.mpr (by simpa only [hinv] using hanti (bot_le : (⊥ : A) ≤ f ⊤))

private lemma antitone_inv_absurd {A : Type*} [LinearOrder A] [BoundedOrder A]
    (f : A → A) (hanti : ∀ ⦃a b : A⦄, a ≤ b → f b ≤ f a) (hinv : ∀ a : A, f (f a) = a)
    {a b : A} (hab : ¬ a ≤ b) (hfb : f b ≤ ⊥) : False :=
  hab ((by rw [← hinv b, le_bot_iff.mp hfb, antitone_inv_bot f hanti hinv] : b = ⊤) ▸ le_top)

namespace GodelInvAlgebra

/-- Construct a `GodelInvAlgebra` from `[LinearOrder A] [BoundedOrder A]` and an antitone
involution `f : A → A`. -/
@[expose, instance_reducible]
def ofLinearOrder {A : Type*} [LinearOrder A] [BoundedOrder A]
    (f : A → A) (hanti : ∀ ⦃a b : A⦄, a ≤ b → f b ≤ f a) (hinv : ∀ a : A, f (f a) = a) :
    GodelInvAlgebra A where
  __ := (LinearOrder.toBiheytingAlgebra A).toHeytingAlgebra
  __ := (LinearOrder.toBiheytingAlgebra A).toDistribLattice
  inv := f; inv_antitone := hanti; inv_inv := hinv
  prelinear a b := by
    change (if a ≤ b then (⊤ : A) else b) ⊔ (if b ≤ a then ⊤ else a) = ⊤
    rcases le_total a b with h | h <;> simp [h]
  himp_bot_le_inv a := by
    change (if a ≤ (⊥ : A) then (⊤ : A) else ⊥) ≤ f a
    split_ifs with h; · rw [le_bot_iff.mp h, antitone_inv_bot f hanti hinv]
    exact bot_le
  delta_himp_le a b := by
    change (if f (if a ≤ b then (⊤ : A) else b) ≤ ⊥ then (⊤ : A) else ⊥) ≤
      if f (if f b ≤ f a then (⊤ : A) else f a) ≤ ⊥ then ⊤ else ⊥
    by_cases hab : a ≤ b; · simp [hab, hanti hab]
    by_cases hfb : f b ≤ ⊥; · exact False.elim (antitone_inv_absurd f hanti hinv hab hfb)
    simp [hab, hfb]
  delta_sup_neg_delta a := by
    change (if f a ≤ (⊥ : A) then (⊤ : A) else ⊥) ⊔
      (if (if f a ≤ (⊥ : A) then (⊤ : A) else ⊥) ≤ ⊥ then ⊤ else ⊥) = ⊤
    by_cases h : f a ≤ ⊥ <;> simp [h]
  delta_sup_le a b := by
    change (if f (a ⊔ b) ≤ (⊥ : A) then (⊤ : A) else ⊥) ≤
      (if f a ≤ (⊥ : A) then ⊤ else ⊥) ⊔ (if f b ≤ (⊥ : A) then ⊤ else ⊥)
    rcases le_total a b with h | h <;> simp [h]
  delta_himp_distrib a b := by
    change (if f (if a ≤ b then (⊤ : A) else b) ≤ ⊥ then (⊤ : A) else ⊥) ≤
      if (if f a ≤ (⊥ : A) then (⊤ : A) else ⊥) ≤ (if f b ≤ (⊥ : A) then (⊤ : A) else ⊥)
      then ⊤ else (if f b ≤ (⊥ : A) then ⊤ else ⊥)
    by_cases hab : a ≤ b
    · by_cases hfa : f a ≤ ⊥; · simp [hab, hfa, (hanti hab).trans hfa]
      simp [hab, hfa]
    · by_cases hfb : f b ≤ ⊥; · exact False.elim (antitone_inv_absurd f hanti hinv hab hfb)
      simp [hab, hfb]

/-- Definitional unfolding of `GodelInvAlgebra.ofLinearOrder`. -/
lemma ofLinearOrder_def {A : Type*} [LinearOrder A] [BoundedOrder A]
    (f : A → A) (hanti : ∀ ⦃a b : A⦄, a ≤ b → f b ≤ f a) (hinv : ∀ a : A, f (f a) = a) :
    ofLinearOrder f hanti hinv =
      { __ := (LinearOrder.toBiheytingAlgebra A).toHeytingAlgebra
        __ := (LinearOrder.toBiheytingAlgebra A).toDistribLattice
        inv := f, inv_antitone := hanti, inv_inv := hinv
        prelinear := (ofLinearOrder f hanti hinv).prelinear
        himp_bot_le_inv := (ofLinearOrder f hanti hinv).himp_bot_le_inv
        delta_himp_le := (ofLinearOrder f hanti hinv).delta_himp_le
        delta_sup_neg_delta := (ofLinearOrder f hanti hinv).delta_sup_neg_delta
        delta_sup_le := (ofLinearOrder f hanti hinv).delta_sup_le
        delta_himp_distrib := (ofLinearOrder f hanti hinv).delta_himp_distrib } := rfl

/-- Evaluation of `InvolutionLattice.inv` in `GodelInvAlgebra.ofLinearOrder`. -/
lemma inv_ofLinearOrder {A : Type*} [LinearOrder A] [BoundedOrder A]
    (f : A → A) (hanti : ∀ ⦃a b : A⦄, a ≤ b → f b ≤ f a) (hinv : ∀ a : A, f (f a) = a) (a : A) :
    @InvolutionLattice.inv A (ofLinearOrder f hanti hinv).toInvolutionLattice a = f a := rfl

/-- Evaluation of Heyting implication in `GodelInvAlgebra.ofLinearOrder`. -/
lemma himp_ofLinearOrder {A : Type*} [LinearOrder A] [BoundedOrder A]
    (f : A → A) (hanti : ∀ ⦃a b : A⦄, a ≤ b → f b ≤ f a) (hinv : ∀ a : A, f (f a) = a)
    (a b : A) :
    @HImp.himp A (ofLinearOrder f hanti hinv).toHImp a b = if a ≤ b then ⊤ else b := rfl

end GodelInvAlgebra

/-- Componentwise `GodelInvAlgebra` structure on a binary product `A × B`. -/
instance Prod.instGodelInvAlgebra {A B : Type*} [GodelInvAlgebra A] [GodelInvAlgebra B] :
    GodelInvAlgebra (A × B) where
  __ := Prod.instDeMorganHeytingAlgebra
  prelinear a b := Prod.ext (GodelInvAlgebra.prelinear a.1 b.1) (GodelInvAlgebra.prelinear a.2 b.2)
  himp_bot_le_inv a := ⟨GodelInvAlgebra.himp_bot_le_inv a.1, GodelInvAlgebra.himp_bot_le_inv a.2⟩
  delta_himp_le a b :=
    ⟨GodelInvAlgebra.delta_himp_le a.1 b.1, GodelInvAlgebra.delta_himp_le a.2 b.2⟩
  delta_sup_neg_delta a :=
    Prod.ext (GodelInvAlgebra.delta_sup_neg_delta a.1) (GodelInvAlgebra.delta_sup_neg_delta a.2)
  delta_sup_le a b := ⟨GodelInvAlgebra.delta_sup_le a.1 b.1, GodelInvAlgebra.delta_sup_le a.2 b.2⟩
  delta_himp_distrib a b :=
    ⟨GodelInvAlgebra.delta_himp_distrib a.1 b.1, GodelInvAlgebra.delta_himp_distrib a.2 b.2⟩

/-- Pointwise `GodelInvAlgebra` structure on an indexed function space `∀ i, A i`. -/
instance Pi.instGodelInvAlgebra {ι : Type*} {A : ι → Type*} [∀ i, GodelInvAlgebra (A i)] :
    GodelInvAlgebra (∀ i, A i) where
  __ := Pi.instDeMorganHeytingAlgebra
  prelinear a b := funext fun i ↦ GodelInvAlgebra.prelinear (a i) (b i)
  himp_bot_le_inv a i := GodelInvAlgebra.himp_bot_le_inv (a i)
  delta_himp_le a b i := GodelInvAlgebra.delta_himp_le (a i) (b i)
  delta_sup_neg_delta a := funext fun i ↦ GodelInvAlgebra.delta_sup_neg_delta (a i)
  delta_sup_le a b i := GodelInvAlgebra.delta_sup_le (a i) (b i)
  delta_himp_distrib a b i := GodelInvAlgebra.delta_himp_distrib (a i) (b i)

/-- Every `BooleanAlgebra` is canonically a `GodelInvAlgebra` with `inv a = aᶜ`. -/
instance (priority := 100) BooleanAlgebra.toGodelInvAlgebra {B : Type*} [BooleanAlgebra B] :
    GodelInvAlgebra B :=
  { __ := (inferInstance : HeytingAlgebra B), __ := (inferInstance : DistribLattice B),
    __ := (inferInstance : InvolutionLattice.DeMorganAlgebra B),
    prelinear := fun a b ↦ by
      rw [himp_eq, himp_eq]; calc (b ⊔ aᶜ) ⊔ (a ⊔ bᶜ) = (a ⊔ aᶜ) ⊔ (b ⊔ bᶜ) := by ac_rfl
        _ = ⊤ := by simp,
    himp_bot_le_inv := fun _ ↦ by simp, delta_himp_le := fun _ _ ↦ by simp [himp_eq],
    delta_sup_neg_delta := fun _ ↦ by simp, delta_sup_le := fun _ _ ↦ by simp,
    delta_himp_distrib := fun _ _ ↦ by simp [himp_eq] }

/-- In a `BooleanAlgebra`, `GodelInvAlgebra.delta a` equals `a`. -/
@[simp, grind =] lemma GodelInvAlgebra.delta_of_boolean {B : Type*} [BooleanAlgebra B] (a : B) :
    GodelInvAlgebra.delta a = a := by
  rw [delta_def, BooleanAlgebra.inv_eq_compl, himp_bot, compl_compl]

/-- Canonical `BLAlgebra` induced by any `GodelInvAlgebra`. -/
@[expose, instance_reducible]
def GodelInvAlgebra.toBLAlgebra (A : Type*) [GodelInvAlgebra A] : BLAlgebra A :=
  HeytingAlgebra.toBLAlgebra GodelInvAlgebra.prelinear

/-- Definitional unfolding of `GodelInvAlgebra.toBLAlgebra`. -/
lemma GodelInvAlgebra.toBLAlgebra_def (A : Type*) [GodelInvAlgebra A] :
    GodelInvAlgebra.toBLAlgebra A = HeytingAlgebra.toBLAlgebra GodelInvAlgebra.prelinear := rfl

/-- Multiplication in `GodelInvAlgebra.toBLAlgebra A` is lattice meet `⊓`. -/
@[simp, grind =]
lemma GodelInvAlgebra.mul_toBLAlgebra {A : Type*} [GodelInvAlgebra A] (a b : A) :
    @HMul.hMul A A A (@instHMul A (GodelInvAlgebra.toBLAlgebra A).toMul) a b = a ⊓ b := rfl

/-- Residuation in `GodelInvAlgebra.toBLAlgebra A` is Heyting implication `⇨`. -/
@[simp, grind =]
lemma GodelInvAlgebra.resid_toBLAlgebra {A : Type*} [GodelInvAlgebra A] (a b : A) :
    @BLAlgebra.resid A (GodelInvAlgebra.toBLAlgebra A) a b = a ⇨ b := rfl

/-- The canonical `BLAlgebra` induced by any `GodelInvAlgebra` is a Gödel BL-algebra. -/
theorem GodelInvAlgebra.isGodelAlgebra_toBLAlgebra (A : Type*) [GodelInvAlgebra A] :
    @BLAlgebra.IsGodelAlgebra A (GodelInvAlgebra.toBLAlgebra A) :=
  BLAlgebra.isGodelAlgebra_toBLAlgebra GodelInvAlgebra.prelinear

end ConstructorsAndInstances

section MorphismsAndSubalgebras

/-- Bundled homomorphism `f : A → B` between `GodelInvAlgebra`s. -/
structure GodelInvHom (A B : Type*) [GodelInvAlgebra A] [GodelInvAlgebra B]
    extends HeytingHom A B where
  /-- Preservation of `InvolutionLattice.inv`. -/
  map_inv' : ∀ a : A, toFun (InvolutionLattice.inv a) = InvolutionLattice.inv (toFun a)

/-- Infix notation `→gᵢ` for bundled `GodelInvHom`. -/
scoped[PaperLib.GodelInvAlgebra] infixr:25 " →gᵢ " => PaperLib.GodelInvHom

open scoped _root_.PaperLib.GodelInvAlgebra

/-- Typeclass for morphisms preserving `GodelInvAlgebra` operations. -/
class GodelInvHomClass (F A B : Type*) [GodelInvAlgebra A] [GodelInvAlgebra B]
    [FunLike F A B] : Prop extends HeytingHomClass F A B where
  /-- Preservation of `InvolutionLattice.inv`. -/
  map_inv (f : F) : ∀ a : A, f (InvolutionLattice.inv a) = InvolutionLattice.inv (f a)

attribute [simp] GodelInvHomClass.map_inv

instance {A B : Type*} [GodelInvAlgebra A] [GodelInvAlgebra B] : FunLike (A →gᵢ B) A B where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

instance {A B : Type*} [GodelInvAlgebra A] [GodelInvAlgebra B] :
    GodelInvHomClass (A →gᵢ B) A B where
  map_sup f := f.map_sup'; map_inf f := f.map_inf'; map_bot f := f.map_bot'
  map_himp f := f.map_himp'; map_inv f := f.map_inv'

/-- Every `GodelInvHomClass` morphism preserves `GodelInvAlgebra.delta`. -/
theorem GodelInvHomClass.map_delta {F A B : Type*} [GodelInvAlgebra A] [GodelInvAlgebra B]
    [FunLike F A B] [GodelInvHomClass F A B] (f : F) (a : A) :
    f (GodelInvAlgebra.delta a) = GodelInvAlgebra.delta (f a) := by
  rw [GodelInvAlgebra.delta_def, map_himp, GodelInvHomClass.map_inv, map_bot,
    ← GodelInvAlgebra.delta_def]

namespace GodelInvHom

variable {A B C : Type*} [GodelInvAlgebra A] [GodelInvAlgebra B] [GodelInvAlgebra C]

/-- Extensionality for `GodelInvHom`. -/
@[ext] lemma ext {f g : A →gᵢ B} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

@[simp, grind =] lemma coe_toHeytingHom (f : A →gᵢ B) : ⇑f.toHeytingHom = ⇑f := rfl

variable (A) in
/-- Identity homomorphism on a `GodelInvAlgebra`. -/
@[expose]
def id : A →gᵢ A where toHeytingHom := HeytingHom.id A; map_inv' _ := rfl

/-- Definitional unfolding of `GodelInvHom.id`. -/
lemma id_def : GodelInvHom.id A = ⟨HeytingHom.id A, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] lemma id_apply (a : A) : GodelInvHom.id A a = a := rfl

/-- Composition of `GodelInvHom`s. -/
@[expose]
def comp (g : B →gᵢ C) (f : A →gᵢ B) : A →gᵢ C where
  toHeytingHom := g.toHeytingHom.comp f.toHeytingHom
  map_inv' a := by
    change g (f (InvolutionLattice.inv a)) = InvolutionLattice.inv (g (f a))
    rw [GodelInvHomClass.map_inv f, GodelInvHomClass.map_inv g]

@[simp, grind =] lemma comp_apply (g : B →gᵢ C) (f : A →gᵢ B) (a : A) : g.comp f a = g (f a) := rfl

/-- Construct a `GodelInvHom` between linearly ordered `GodelInvAlgebra`s from a strictly
monotone map preserving `⊥` and `inv`. -/
@[expose]
def ofStrictMonoInv [Std.Total (α := A) (· ≤ ·)] [Std.Total (α := B) (· ≤ ·)]
    (f : A → B) (hmono : StrictMono f) (hbot : f ⊥ = ⊥)
    (hinv : ∀ x, f (InvolutionLattice.inv x) = InvolutionLattice.inv (f x)) : A →gᵢ B where
  toFun := f; map_bot' := hbot; map_inv' := hinv
  map_sup' x y := by rcases total_of (· ≤ ·) x y with h | h <;> simp [h, hmono.monotone h]
  map_inf' x y := by rcases total_of (· ≤ ·) x y with h | h <;> simp [h, hmono.monotone h]
  map_himp' x y := by
    have htop : f ⊤ = ⊤ := by
      rw [← GodelInvAlgebra.inv_bot, hinv, hbot, GodelInvAlgebra.inv_bot]
    rcases total_of (· ≤ ·) x y with h | h
    · rw [himp_eq_top_iff.mpr h, himp_eq_top_iff.mpr (hmono.monotone h), htop]
    · by_cases hxy : x = y; · subst hxy; rw [himp_self, himp_self, htop]
      have hlt : y < x := lt_of_le_of_ne h (Ne.symm hxy)
      rw [GodelInvAlgebra.himp_eq_of_lt_of_linear hlt,
        GodelInvAlgebra.himp_eq_of_lt_of_linear (hmono hlt)]

@[simp, grind =]
lemma coe_ofStrictMonoInv [Std.Total (α := A) (· ≤ ·)] [Std.Total (α := B) (· ≤ ·)]
    (f : A → B) (hmono : StrictMono f) (hbot : f ⊥ = ⊥)
    (hinv : ∀ x, f (InvolutionLattice.inv x) = InvolutionLattice.inv (f x)) :
    ⇑(ofStrictMonoInv f hmono hbot hinv) = f := rfl

end GodelInvHom

/-- Bundled isomorphism `e : A ≃ B` between `GodelInvAlgebra`s. -/
structure GodelInvEquiv (A B : Type*) [GodelInvAlgebra A] [GodelInvAlgebra B]
    extends A ≃ B where
  /-- Preservation of lattice join. -/
  map_sup' : ∀ a b : A, toFun (a ⊔ b) = toFun a ⊔ toFun b
  /-- Preservation of lattice meet. -/
  map_inf' : ∀ a b : A, toFun (a ⊓ b) = toFun a ⊓ toFun b
  /-- Preservation of `⊥`. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preservation of Heyting implication. -/
  map_himp' : ∀ a b : A, toFun (a ⇨ b) = toFun a ⇨ toFun b
  /-- Preservation of `InvolutionLattice.inv`. -/
  map_inv' : ∀ a : A, toFun (InvolutionLattice.inv a) = InvolutionLattice.inv (toFun a)

/-- Infix notation `≃gᵢ` for bundled `GodelInvEquiv`. -/
scoped[PaperLib.GodelInvAlgebra] infixr:25 " ≃gᵢ " => PaperLib.GodelInvEquiv

instance {A B : Type*} [GodelInvAlgebra A] [GodelInvAlgebra B] : EquivLike (A ≃gᵢ B) A B where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

instance {A B : Type*} [GodelInvAlgebra A] [GodelInvAlgebra B] :
    GodelInvHomClass (A ≃gᵢ B) A B where
  map_sup e := e.map_sup'; map_inf e := e.map_inf'; map_bot e := e.map_bot'
  map_himp e := e.map_himp'; map_inv e := e.map_inv'

namespace GodelInvEquiv

variable {A B C : Type*} [GodelInvAlgebra A] [GodelInvAlgebra B] [GodelInvAlgebra C]

/-- Extensionality for `GodelInvEquiv`. -/
@[ext] lemma ext {e₁ e₂ : A ≃gᵢ B} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Underlying `GodelInvHom A B` of a `GodelInvEquiv A B`. -/
@[expose]
def toGodelInvHom (e : A ≃gᵢ B) : A →gᵢ B where
  toFun := e; map_sup' := e.map_sup'; map_inf' := e.map_inf'
  map_bot' := e.map_bot'; map_himp' := e.map_himp'; map_inv' := e.map_inv'

lemma toGodelInvHom_def (e : A ≃gᵢ B) : ⇑e.toGodelInvHom = ⇑e := rfl

@[simp, grind =] lemma toGodelInvHom_apply (e : A ≃gᵢ B) (a : A) : e.toGodelInvHom a = e a := rfl

variable (A) in
/-- Reflexive `GodelInvEquiv`. -/
@[expose]
def refl : A ≃gᵢ A where
  toEquiv := Equiv.refl A
  map_sup' _ _ := rfl; map_inf' _ _ := rfl; map_bot' := rfl; map_himp' _ _ := rfl; map_inv' _ := rfl

@[simp, grind =] lemma refl_apply (a : A) : GodelInvEquiv.refl A a = a := rfl

/-- Inverse of a `GodelInvEquiv`. -/
@[expose]
def symm (e : A ≃gᵢ B) : B ≃gᵢ A where
  toEquiv := e.toEquiv.symm
  map_sup' a b := e.toEquiv.injective ((e.right_inv _).trans
    ((congrArg₂ (· ⊔ ·) (e.right_inv a).symm (e.right_inv b).symm).trans (map_sup e _ _).symm))
  map_inf' a b := e.toEquiv.injective ((e.right_inv _).trans
    ((congrArg₂ (· ⊓ ·) (e.right_inv a).symm (e.right_inv b).symm).trans (map_inf e _ _).symm))
  map_bot' := e.toEquiv.injective ((e.right_inv ⊥).trans (map_bot e).symm)
  map_himp' a b := e.toEquiv.injective ((e.right_inv _).trans
    ((congrArg₂ (· ⇨ ·) (e.right_inv a).symm (e.right_inv b).symm).trans (map_himp e _ _).symm))
  map_inv' a := e.toEquiv.injective ((e.right_inv _).trans
    ((congrArg InvolutionLattice.inv (e.right_inv a).symm).trans
      (GodelInvHomClass.map_inv e _).symm))

@[simp, grind =] lemma symm_apply_apply (e : A ≃gᵢ B) (a : A) : e.symm (e a) = a := e.left_inv a

@[simp, grind =] lemma apply_symm_apply (e : A ≃gᵢ B) (b : B) : e (e.symm b) = b := e.right_inv b

/-- Composition of `GodelInvEquiv`s. -/
@[expose]
def trans (e₁ : A ≃gᵢ B) (e₂ : B ≃gᵢ C) : A ≃gᵢ C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_sup' a b := (congrArg e₂ (map_sup e₁ a b)).trans (map_sup e₂ _ _)
  map_inf' a b := (congrArg e₂ (map_inf e₁ a b)).trans (map_inf e₂ _ _)
  map_bot' := (congrArg e₂ (map_bot e₁)).trans (map_bot e₂)
  map_himp' a b := (congrArg e₂ (map_himp e₁ a b)).trans (map_himp e₂ _ _)
  map_inv' a := (congrArg e₂ (GodelInvHomClass.map_inv e₁ a)).trans
    (GodelInvHomClass.map_inv e₂ _)

@[simp, grind =] lemma trans_apply (e₁ : A ≃gᵢ B) (e₂ : B ≃gᵢ C) (a : A) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl

/-- Underlying order isomorphism `A ≃o B` of a `GodelInvEquiv`. -/
@[expose]
def toOrderIso (e : A ≃gᵢ B) : A ≃o B where
  toFun := e; invFun := e.symm; left_inv := e.left_inv; right_inv := e.right_inv
  map_rel_iff' {a b} :=
    ⟨fun h ↦ by
      have h1 := congrArg (symm e) (inf_eq_left.mpr h)
      change (symm e) (e a ⊓ e b) = (symm e) (e a) at h1
      rw [map_inf (symm e), symm_apply_apply, symm_apply_apply] at h1; exact inf_eq_left.mp h1,
     fun h ↦ OrderHomClass.mono e h⟩

@[simp, grind =] lemma toOrderIso_apply (e : A ≃gᵢ B) (a : A) : e.toOrderIso a = e a := rfl

end GodelInvEquiv

/-- Predicate characterizing subsets `s : Set A` closed under all `GodelInvAlgebra` operations. -/
@[expose]
def IsGodelInvSubalgebra {A : Type*} [GodelInvAlgebra A] (s : Set A) : Prop :=
  ⊥ ∈ s ∧ (∀ ⦃a b : A⦄, a ∈ s → b ∈ s → a ⊔ b ∈ s) ∧
    (∀ ⦃a b : A⦄, a ∈ s → b ∈ s → a ⊓ b ∈ s) ∧
    (∀ ⦃a b : A⦄, a ∈ s → b ∈ s → a ⇨ b ∈ s) ∧
    (∀ ⦃a : A⦄, a ∈ s → InvolutionLattice.inv a ∈ s)

@[grind =] lemma isGodelInvSubalgebra_iff {A : Type*} [GodelInvAlgebra A] (s : Set A) :
    IsGodelInvSubalgebra s ↔
      ⊥ ∈ s ∧ (∀ ⦃a b : A⦄, a ∈ s → b ∈ s → a ⊔ b ∈ s) ∧
        (∀ ⦃a b : A⦄, a ∈ s → b ∈ s → a ⊓ b ∈ s) ∧
        (∀ ⦃a b : A⦄, a ∈ s → b ∈ s → a ⇨ b ∈ s) ∧
        (∀ ⦃a : A⦄, a ∈ s → InvolutionLattice.inv a ∈ s) := Iff.rfl

variable (A : Type*) [GodelInvAlgebra A] in
/-- A bundled subalgebra of a `GodelInvAlgebra A`. -/
structure GodelInvSubalgebra extends Sublattice A where
  /-- Membership of `⊥`. -/
  bot_mem' : (⊥ : A) ∈ carrier
  /-- Closure under `⇨`. -/
  himp_mem' : ∀ ⦃a b : A⦄, a ∈ carrier → b ∈ carrier → a ⇨ b ∈ carrier
  /-- Closure under `InvolutionLattice.inv`. -/
  inv_mem' : ∀ ⦃a : A⦄, a ∈ carrier → InvolutionLattice.inv a ∈ carrier

namespace GodelInvSubalgebra

variable {A : Type*} [GodelInvAlgebra A]

/-- Construct a `GodelInvSubalgebra A` from a carrier set and an `IsGodelInvSubalgebra` proof. -/
@[expose]
def ofSet (s : Set A) (hs : IsGodelInvSubalgebra s) : GodelInvSubalgebra A :=
  { carrier := s, bot_mem' := hs.1, supClosed' := fun _ ha _ hb ↦ hs.2.1 ha hb,
    infClosed' := fun _ ha _ hb ↦ hs.2.2.1 ha hb,
    himp_mem' := fun _ _ ha hb ↦ hs.2.2.2.1 ha hb, inv_mem' := fun _ ha ↦ hs.2.2.2.2 ha }

instance instSetLike : SetLike (GodelInvSubalgebra A) A where
  coe S := S.carrier
  coe_injective S T h := by cases S; cases T; congr; exact SetLike.coe_injective h

instance instPartialOrder : PartialOrder (GodelInvSubalgebra A) := .ofSetLike (GodelInvSubalgebra A)

@[ext] lemma ext {S T : GodelInvSubalgebra A} (h : ∀ a, a ∈ S ↔ a ∈ T) : S = T := SetLike.ext h

@[simp, norm_cast] lemma coe_ofSet (s : Set A) (hs : IsGodelInvSubalgebra s) :
    (ofSet s hs : Set A) = s := rfl

@[simp] lemma mem_ofSet {s : Set A} (hs : IsGodelInvSubalgebra s) {a : A} :
    a ∈ ofSet s hs ↔ a ∈ s := Iff.rfl

@[simp] lemma bot_mem (S : GodelInvSubalgebra A) : (⊥ : A) ∈ S := S.bot_mem'

lemma himp_mem {S : GodelInvSubalgebra A} {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a ⇨ b ∈ S :=
  S.himp_mem' ha hb

@[simp] lemma top_mem (S : GodelInvSubalgebra A) : (⊤ : A) ∈ S :=
  himp_self (a := (⊥ : A)) ▸ S.himp_mem S.bot_mem S.bot_mem

lemma sup_mem {S : GodelInvSubalgebra A} {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a ⊔ b ∈ S :=
  S.supClosed' ha hb

lemma inf_mem {S : GodelInvSubalgebra A} {a b : A} (ha : a ∈ S) (hb : b ∈ S) : a ⊓ b ∈ S :=
  S.infClosed' ha hb

lemma inv_mem {S : GodelInvSubalgebra A} {a : A} (ha : a ∈ S) : InvolutionLattice.inv a ∈ S :=
  S.inv_mem' ha

lemma compl_mem {S : GodelInvSubalgebra A} {a : A} (ha : a ∈ S) : aᶜ ∈ S :=
  himp_bot a ▸ S.himp_mem ha S.bot_mem

/-- Every `GodelInvSubalgebra A` inherits a `GodelInvAlgebra` structure from `A`. -/
instance instGodelInvAlgebra (S : GodelInvSubalgebra A) : GodelInvAlgebra S where
  le := (· ≤ ·); lt := (· < ·); le_refl _ := le_rfl; le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  sup a b := ⟨(a : A) ⊔ b, S.sup_mem a.2 b.2⟩; sup_le _ _ _ h₁ h₂ := sup_le h₁ h₂
  le_sup_left _ _ := le_sup_left; le_sup_right _ _ := le_sup_right
  inf a b := ⟨(a : A) ⊓ b, S.inf_mem a.2 b.2⟩; le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂
  inf_le_left _ _ := inf_le_left; inf_le_right _ _ := inf_le_right
  le_sup_inf _ _ _ := le_sup_inf; top := ⟨⊤, S.top_mem⟩; le_top _ := le_top
  bot := ⟨⊥, S.bot_mem⟩; bot_le _ := bot_le
  himp a b := ⟨(a : A) ⇨ b, S.himp_mem a.2 b.2⟩; le_himp_iff _ _ _ := le_himp_iff
  compl a := ⟨(a : A)ᶜ, S.compl_mem a.2⟩; himp_bot _ := Subtype.ext (himp_bot _)
  inv a := ⟨InvolutionLattice.inv (a : A), S.inv_mem a.2⟩
  inv_antitone _ _ h := InvolutionLattice.inv_antitone h
  inv_inv a := Subtype.ext (InvolutionLattice.inv_inv (a : A))
  prelinear a b := Subtype.ext (GodelInvAlgebra.prelinear (a : A) b)
  himp_bot_le_inv a := GodelInvAlgebra.himp_bot_le_inv (a : A)
  delta_himp_le a b := GodelInvAlgebra.delta_himp_le (a : A) b
  delta_sup_neg_delta a := Subtype.ext (GodelInvAlgebra.delta_sup_neg_delta (a : A))
  delta_sup_le a b := GodelInvAlgebra.delta_sup_le (a : A) b
  delta_himp_distrib a b := GodelInvAlgebra.delta_himp_distrib (a : A) b

@[simp, norm_cast] lemma val_top (S : GodelInvSubalgebra A) : ((⊤ : S) : A) = ⊤ := rfl

@[simp, norm_cast] lemma val_bot (S : GodelInvSubalgebra A) : ((⊥ : S) : A) = ⊥ := rfl

@[simp, norm_cast] lemma val_sup {S : GodelInvSubalgebra A} (a b : S) :
    ((a ⊔ b : S) : A) = (a : A) ⊔ b := rfl

@[simp, norm_cast] lemma val_inf {S : GodelInvSubalgebra A} (a b : S) :
    ((a ⊓ b : S) : A) = (a : A) ⊓ b := rfl

@[simp, norm_cast] lemma val_himp {S : GodelInvSubalgebra A} (a b : S) :
    ((a ⇨ b : S) : A) = (a : A) ⇨ b := rfl

@[simp, norm_cast] lemma val_compl {S : GodelInvSubalgebra A} (a : S) :
    ((aᶜ : S) : A) = (a : A)ᶜ := rfl

@[simp, norm_cast] lemma val_inv {S : GodelInvSubalgebra A} (a : S) :
    ((InvolutionLattice.inv a : S) : A) = InvolutionLattice.inv (a : A) := rfl

/-- Canonical injective inclusion homomorphism `S →gᵢ A` of a `GodelInvSubalgebra A`. -/
@[expose]
def subtype (S : GodelInvSubalgebra A) : S →gᵢ A where
  toFun := Subtype.val
  map_sup' _ _ := rfl; map_inf' _ _ := rfl; map_bot' := rfl; map_himp' _ _ := rfl; map_inv' _ := rfl

@[simp, norm_cast] lemma coe_subtype (S : GodelInvSubalgebra A) : ⇑S.subtype = Subtype.val := rfl

/-- Injectivity of `GodelInvSubalgebra.subtype`. -/
theorem subtype_injective (S : GodelInvSubalgebra A) : Function.Injective S.subtype :=
  Subtype.coe_injective

instance instTop : Top (GodelInvSubalgebra A) :=
  ⟨{ toSublattice := ⊤, bot_mem' := trivial,
     himp_mem' := fun _ _ _ _ ↦ trivial, inv_mem' := fun _ _ ↦ trivial }⟩

instance instBot : Bot (GodelInvSubalgebra A) :=
  ⟨{ carrier := {⊥, ⊤}, bot_mem' := Or.inl rfl,
     supClosed' := by rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp,
     infClosed' := by rintro _ (rfl | rfl) _ (rfl | rfl) <;> simp,
     himp_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp,
     inv_mem' := by
       rintro _ (rfl | rfl); · exact Or.inr GodelInvAlgebra.inv_bot
       exact Or.inl GodelInvAlgebra.inv_top }⟩

instance instInf : Min (GodelInvSubalgebra A) :=
  ⟨fun S T ↦ { toSublattice := S.toSublattice ⊓ T.toSublattice, bot_mem' := ⟨S.bot_mem, T.bot_mem⟩,
               himp_mem' := fun _ _ ha hb ↦ ⟨S.himp_mem ha.1 hb.1, T.himp_mem ha.2 hb.2⟩,
               inv_mem' := fun _ ha ↦ ⟨S.inv_mem ha.1, T.inv_mem ha.2⟩ }⟩

instance instInfSet : InfSet (GodelInvSubalgebra A) :=
  ⟨fun 𝒮 ↦ { carrier := ⋂ S ∈ 𝒮, (S : Set A),
             supClosed' := supClosed_iInter fun S ↦ supClosed_iInter fun _ ↦ S.supClosed',
             infClosed' := infClosed_iInter fun S ↦ infClosed_iInter fun _ ↦ S.infClosed',
             bot_mem' := Set.mem_iInter₂.mpr fun S _ ↦ S.bot_mem,
             himp_mem' := fun _ _ ha hb ↦ Set.mem_iInter₂.mpr fun S hS ↦
               S.himp_mem (Set.mem_iInter₂.mp ha S hS) (Set.mem_iInter₂.mp hb S hS),
             inv_mem' := fun _ ha ↦ Set.mem_iInter₂.mpr fun S hS ↦
               S.inv_mem (Set.mem_iInter₂.mp ha S hS) }⟩

@[simp, norm_cast] lemma coe_top : ((⊤ : GodelInvSubalgebra A) : Set A) = Set.univ := rfl

@[simp, norm_cast] lemma coe_bot : ((⊥ : GodelInvSubalgebra A) : Set A) = {⊥, ⊤} := rfl

@[simp, norm_cast] lemma coe_inf (S T : GodelInvSubalgebra A) :
    ((S ⊓ T : GodelInvSubalgebra A) : Set A) = (S : Set A) ∩ T := rfl

@[simp, norm_cast] lemma coe_sInf (𝒮 : Set (GodelInvSubalgebra A)) :
    ((sInf 𝒮 : GodelInvSubalgebra A) : Set A) = ⋂ S ∈ 𝒮, (S : Set A) := rfl

/-- Complete lattice structure on `GodelInvSubalgebra A`. -/
instance instCompleteLattice : CompleteLattice (GodelInvSubalgebra A) :=
  { bot := ⊥, bot_le := fun S _ ha ↦ by rcases ha with rfl | rfl; exacts [S.bot_mem, S.top_mem],
    top := ⊤, le_top := fun _ _ _ ↦ trivial,
    inf := (· ⊓ ·), le_inf := fun _ _ _ h₁ h₂ _ ha ↦ ⟨h₁ ha, h₂ ha⟩,
    inf_le_left := fun _ _ _ ↦ And.left, inf_le_right := fun _ _ _ ↦ And.right,
    __ := completeLatticeOfInf (GodelInvSubalgebra A)
      fun _ ↦ IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf }

end GodelInvSubalgebra

/-- Range of a `GodelInvHom` `f : A →gᵢ B` as a `GodelInvSubalgebra B`. -/
@[expose]
def GodelInvHom.range {A B : Type*} [GodelInvAlgebra A] [GodelInvAlgebra B] (f : A →gᵢ B) :
    GodelInvSubalgebra B :=
  { carrier := Set.range f, bot_mem' := ⟨⊥, map_bot f⟩,
    supClosed' := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a ⊔ b, map_sup f a b⟩,
    infClosed' := by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨a ⊓ b, map_inf f a b⟩,
    himp_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a ⇨ b, map_himp f a b⟩,
    inv_mem' := by
      rintro _ ⟨a, rfl⟩; exact ⟨InvolutionLattice.inv a, GodelInvHomClass.map_inv f a⟩ }

lemma GodelInvHom.range_def {A B : Type*} [GodelInvAlgebra A] [GodelInvAlgebra B] (f : A →gᵢ B) :
    (f.range : Set B) = Set.range f := rfl

@[simp, grind =] lemma GodelInvHom.mem_range {A B : Type*} [GodelInvAlgebra A] [GodelInvAlgebra B]
    (f : A →gᵢ B) {b : B} : b ∈ f.range ↔ ∃ a : A, f a = b := Iff.rfl

end MorphismsAndSubalgebras

section CanonicalModels

open unitInterval
open scoped _root_.PaperLib.GodelInvAlgebra

/-- Standard unit-interval `[0, 1]` equipped with an order-reversing involution `n`. -/
@[ext]
structure GodelInvUnit (n : unitInterval → unitInterval) where
  /-- Underlying element of `[0, 1]`. -/
  val : unitInterval

namespace GodelInvUnit

noncomputable instance instLinearOrder (n : unitInterval → unitInterval) :
    LinearOrder (GodelInvUnit n) :=
  LinearOrder.lift' GodelInvUnit.val (fun _ _ h ↦ GodelInvUnit.ext h)

instance instBoundedOrder (n : unitInterval → unitInterval) : BoundedOrder (GodelInvUnit n) :=
  { top := ⟨1⟩, bot := ⟨0⟩, le_top := fun x ↦ le_one x.val, bot_le := fun x ↦ nonneg x.val }

instance instNontrivial (n : unitInterval → unitInterval) : Nontrivial (GodelInvUnit n) :=
  ⟨⟨⊥, ⊤, fun h ↦ zero_ne_one (congrArg GodelInvUnit.val h)⟩⟩

/-- Canonical `GodelInvAlgebra` structure on `GodelInvUnit n`. -/
@[expose, instance_reducible]
noncomputable def godelInvAlgebra {n : unitInterval → unitInterval}
    (hanti : Antitone n) (hinv : Function.Involutive n) : GodelInvAlgebra (GodelInvUnit n) :=
  GodelInvAlgebra.ofLinearOrder (fun x ↦ ⟨n x.val⟩) (fun _ _ h ↦ hanti h)
    (fun x ↦ GodelInvUnit.ext (hinv x.val))

noncomputable instance instGodelInvAlgebra (n : unitInterval → unitInterval)
    [hanti : Fact (Antitone n)] [hinv : Fact (Function.Involutive n)] :
    GodelInvAlgebra (GodelInvUnit n) := godelInvAlgebra hanti.out hinv.out

@[simp, grind =] lemma val_inv {n : unitInterval → unitInterval} (x : GodelInvUnit n)
    [Fact (Antitone n)] [Fact (Function.Involutive n)] :
    (InvolutionLattice.inv x).val = n x.val := rfl

end GodelInvUnit

/-- Canonical `GodelInvAlgebra` instance on `unitInterval` with standard involution `1 - x`. -/
noncomputable instance instGodelInvAlgebraUnitInterval : GodelInvAlgebra unitInterval :=
  GodelInvAlgebra.ofLinearOrder unitInterval.symm
    (fun _ _ h ↦ unitInterval.symm_le_symm.mpr h) unitInterval.symm_symm

@[simp, grind =] lemma unitInterval_coe_inv (x : unitInterval) :
    ((InvolutionLattice.inv x : unitInterval) : ℝ) = 1 - x := rfl

/-- Finite Gödel chain $\mathbf{G}_n = \{0 < 1 < \dots < n - 1\}$ with `inv k = n - 1 - k`. -/
@[ext]
structure GVChain (n : ℕ) where
  /-- Underlying index in `Fin n`. -/
  val : Fin n
  deriving DecidableEq

namespace GVChain

instance instFintype (n : ℕ) : Fintype (GVChain n) :=
  Fintype.ofEquiv (Fin n) ⟨GVChain.mk, GVChain.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp] lemma card (n : ℕ) : Fintype.card (GVChain n) = n :=
  (Fintype.card_congr ⟨GVChain.val, GVChain.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans
    (Fintype.card_fin n)

instance instLinearOrder (n : ℕ) : LinearOrder (GVChain n) :=
  LinearOrder.lift' GVChain.val (fun _ _ h ↦ GVChain.ext h)

@[simp, grind =] lemma val_le_val_iff {n : ℕ} {a b : GVChain n} : a.val ≤ b.val ↔ a ≤ b := Iff.rfl

@[simp, grind =] lemma val_lt_val_iff {n : ℕ} {a b : GVChain n} : a.val < b.val ↔ a < b := Iff.rfl

instance instBoundedOrder (n : ℕ) [NeZero n] : BoundedOrder (GVChain n) :=
  { bot := ⟨0⟩, top := ⟨⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩⟩,
    bot_le := fun x ↦ Nat.zero_le x.val.val, le_top := fun x ↦ Nat.le_pred_of_lt x.val.isLt }

@[simp, grind =] lemma val_bot (n : ℕ) [NeZero n] : (⊥ : GVChain n).val.val = 0 := rfl

@[simp, grind =] lemma val_top (n : ℕ) [NeZero n] : (⊤ : GVChain n).val.val = n - 1 := rfl

/-- Involution `k ↦ n - 1 - k` on `GVChain n`. -/
@[expose]
def invFun {n : ℕ} [NeZero n] (k : GVChain n) : GVChain n :=
  ⟨⟨n - 1 - k.val.val, by have := k.val.isLt; have := NeZero.pos n; omega⟩⟩

lemma invFun_def {n : ℕ} [NeZero n] (k : GVChain n) :
    invFun k = ⟨⟨n - 1 - k.val.val, by have := k.val.isLt; have := NeZero.pos n; omega⟩⟩ := rfl

instance instGodelInvAlgebra (n : ℕ) [NeZero n] : GodelInvAlgebra (GVChain n) :=
  GodelInvAlgebra.ofLinearOrder invFun
    (fun a b h ↦ by
      have ha := a.val.isLt; have hb := b.val.isLt; have hab : a.val.val ≤ b.val.val := h
      change n - 1 - b.val.val ≤ n - 1 - a.val.val; omega)
    (fun a ↦ GVChain.ext (Fin.ext (by
      have ha := a.val.isLt; change n - 1 - (n - 1 - a.val.val) = a.val.val; omega)))

@[simp, grind =] lemma val_inv {n : ℕ} [NeZero n] (k : GVChain n) :
    (InvolutionLattice.inv k).val.val = n - 1 - k.val.val := rfl

/-- Canonical embedding `GVChain n →gᵢ unitInterval` sending `k ↦ k / (n - 1)` for `2 ≤ n`. -/
@[expose]
noncomputable def toUnitInterval {n : ℕ} [NeZero n] (hn : 2 ≤ n) : GVChain n →gᵢ unitInterval :=
  let f : GVChain n → unitInterval := fun k ↦
    ⟨(k.val.val : ℝ) / ((n : ℝ) - 1), unitInterval.div_mem (Nat.cast_nonneg _)
      (sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ n)))
      (le_sub_iff_add_le.mpr
        (by exact_mod_cast (by have := k.val.isLt; omega : k.val.val + 1 ≤ n)))⟩
  GodelInvHom.ofStrictMonoInv f
    (fun a b hab ↦ Subtype.coe_lt_coe.mp (div_lt_div_of_pos_right
      (by exact_mod_cast (hab : a.val.val < b.val.val))
      (sub_pos.mpr (by exact_mod_cast (by omega : 1 < n)))))
    (Subtype.ext (by simp [f]))
    (fun a ↦ Subtype.ext (by
      have ha := a.val.isLt
      have hne : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
      simp only [f, val_inv, unitInterval_coe_inv]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; field_simp))

@[simp, grind =] lemma coe_toUnitInterval {n : ℕ} [NeZero n] (hn : 2 ≤ n) (k : GVChain n) :
    (toUnitInterval hn k : ℝ) = (k.val.val : ℝ) / ((n : ℝ) - 1) := rfl

noncomputable instance instFintypeSubalgebra {n : ℕ} [NeZero n]
    (S : GodelInvSubalgebra (GVChain n)) : Fintype S := by
  classical exact Subtype.fintype (· ∈ S)

instance instNeZeroCardSubalgebra {n : ℕ} [NeZero n] (S : GodelInvSubalgebra (GVChain n)) :
    NeZero (Fintype.card S) := by
  let _ : Nonempty S := ⟨⟨⊥, S.bot_mem⟩⟩; exact ⟨(Fintype.card_pos (α := S)).ne'⟩

/-- Every subalgebra `S : GodelInvSubalgebra (GVChain n)` for `2 ≤ n` has at least `2` elements. -/
theorem card_subalgebra_ge_two {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (S : GodelInvSubalgebra (GVChain n)) : 2 ≤ Fintype.card S :=
  Fintype.one_lt_card_iff.mpr ⟨⟨⊥, S.bot_mem⟩, ⟨⊤, S.top_mem⟩, fun h ↦ by
    have hval := congrArg (fun x : S ↦ x.1.val.val) h
    simp only [val_bot, val_top] at hval; omega⟩

/-- Every subalgebra `S : GodelInvSubalgebra (GVChain n)` is isomorphic to
`GVChain (Fintype.card S)`. -/
@[expose]
noncomputable def subalgebraEquiv {n : ℕ} [NeZero n] (S : GodelInvSubalgebra (GVChain n)) :
    S ≃gᵢ GVChain (Fintype.card S) := by
  classical
  let e : S ≃o GVChain (Fintype.card S) := (Fintype.orderIsoFinOfCardEq S rfl).symm.trans
    ⟨⟨GVChain.mk, GVChain.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  refine
    { toEquiv := e.toEquiv, map_sup' := OrderIso.map_sup e, map_inf' := OrderIso.map_inf e,
      map_bot' := OrderIso.map_bot e,
      map_himp' := fun a b ↦ eq_of_forall_le_iff fun c ↦ by
        have he : ∀ x : S, e.toFun x = e x := fun _ ↦ rfl
        calc c ≤ e.toFun (a ⇨ b) ↔ e (e.symm c) ≤ e (a ⇨ b) := by rw [e.apply_symm_apply]; rfl
          _ ↔ e.symm c ≤ a ⇨ b := e.map_rel_iff
          _ ↔ e.symm c ⊓ a ≤ b := le_himp_iff
          _ ↔ e (e.symm c ⊓ a) ≤ e b := e.map_rel_iff.symm
          _ ↔ c ⊓ e a ≤ e b := by rw [OrderIso.map_inf, e.apply_symm_apply]
          _ ↔ c ≤ e.toFun a ⇨ e.toFun b := le_himp_iff.symm,
      map_inv' := fun a ↦ ?_ }
  let L := GVChain (Fintype.card S)
  have hlt_ne : ∀ a b : L, a < b →
      (Finset.univ.filter (· < a)).card ≠ (Finset.univ.filter (· < b)).card := fun a b hab ↦
    (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_iff.mpr fun z hz ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.trans hab⟩,
       fun heq ↦ (Finset.mem_filter.mp
          (heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab⟩)).2.false⟩)).ne
  have hcard : ∀ (τ : L → L), (∀ {u v}, u ≤ v → τ v ≤ τ u) → Function.Involutive τ →
      ∀ x, (Finset.univ.filter (· < τ x)).card = (Finset.univ.filter (x < ·)).card :=
    fun τ hanti hinv x ↦ Finset.card_bij (fun z _ ↦ τ z)
      (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp fun hle ↦
        (Finset.mem_filter.mp hz).2.not_ge (by simpa only [hinv z] using hanti hle)⟩)
      (fun _ _ _ _ h ↦ hinv.injective h)
      (fun w hw ↦ ⟨τ w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp fun hle ↦
        (Finset.mem_filter.mp hw).2.not_ge
          (by simpa only [hinv w, hinv x] using hanti hle)⟩, hinv w⟩)
  let τ₁ : L → L := fun y ↦ e (InvolutionLattice.inv (e.symm y))
  have heq := (hcard τ₁
    (fun h ↦ e.monotone (InvolutionLattice.inv_antitone (e.symm.monotone h)))
    (fun y ↦ by
      dsimp only [τ₁]; rw [e.symm_apply_apply, InvolutionLattice.inv_inv, e.apply_symm_apply])
    (e a)).trans (hcard InvolutionLattice.inv
      (fun h ↦ InvolutionLattice.inv_antitone h) InvolutionLattice.inv_inv (e a)).symm
  rcases lt_trichotomy (τ₁ (e a)) (InvolutionLattice.inv (e a)) with h | hu | h
  · exact absurd heq (hlt_ne _ _ h)
  · dsimp only [τ₁] at hu; rw [e.symm_apply_apply] at hu; exact hu
  · exact absurd heq.symm (hlt_ne _ _ h)

/-- If `Even n`, then every subalgebra `S : GodelInvSubalgebra (GVChain n)` has even cardinality. -/
theorem even_card_subalgebra_of_even {n : ℕ} [NeZero n] (heven : Even n)
    (S : GodelInvSubalgebra (GVChain n)) : Even (Fintype.card S) := by
  have hnofix : ∀ a : S, InvolutionLattice.inv a ≠ a := fun a ha ↦ by
    have hval := congrArg (fun x : S ↦ x.1.val.val) ha
    simp only [GodelInvSubalgebra.val_inv, val_inv] at hval; obtain ⟨r, rfl⟩ := heven; omega
  let P := {a : S // a < InvolutionLattice.inv a}
  refine ⟨Fintype.card P, (Fintype.card_congr (α := S) (β := P ⊕ P)
    { toFun := fun a ↦ if h : a < InvolutionLattice.inv a then Sum.inl ⟨a, h⟩
        else Sum.inr ⟨InvolutionLattice.inv a, by
          simpa only [InvolutionLattice.inv_inv] using lt_of_le_of_ne (not_lt.mp h) (hnofix a)⟩,
      invFun := Sum.elim Subtype.val (fun b ↦ InvolutionLattice.inv b.1),
      left_inv := fun a ↦ by dsimp only; split_ifs; exacts [rfl, InvolutionLattice.inv_inv a],
      right_inv := by
        rintro (⟨a, ha⟩ | ⟨b, hb⟩)
        · dsimp only; split_ifs with h; exacts [rfl, absurd ha h]
        · have hnot : ¬ (InvolutionLattice.inv b <
              InvolutionLattice.inv (InvolutionLattice.inv b)) := by
            rw [InvolutionLattice.inv_inv]; exact not_lt.mpr hb.le
          dsimp only; split_ifs with h; exacts [absurd h hnot,
            congrArg Sum.inr (Subtype.ext (InvolutionLattice.inv_inv b))] }).trans
    (Fintype.card_sum (α := P) (β := P))⟩

/-- For every `m` with `2 ≤ m ≤ n` (and `Even m` if `Even n`), `GVChain n` contains a subalgebra
of cardinality `m`. -/
theorem exists_subalgebra_card {n : ℕ} [NeZero n] (hn : 2 ≤ n) {m : ℕ}
    (hm2 : 2 ≤ m) (hmn : m ≤ n) (heven : Even n → Even m) :
    ∃ S : GodelInvSubalgebra (GVChain n), Fintype.card S = m := by
  have : NeZero m := ⟨by omega⟩
  let fVal : ℕ → ℕ := fun i ↦
    if i < m / 2 then i else if (m + 1) / 2 ≤ i then n - 1 - (m - 1 - i) else (n - 1) / 2
  have hf_props : (∀ i < m, fVal i < n) ∧ (∀ i j, i < j → j < m → fVal i < fVal j) ∧
      (∀ i < m, fVal (m - 1 - i) = n - 1 - fVal i) := by
    by_cases hm_even : Even m
    · obtain ⟨k, _⟩ := hm_even
      refine ⟨fun i hi ↦ ?_, fun i j hij hj ↦ ?_, fun i hi ↦ ?_⟩ <;>
        · dsimp only [fVal]; split_ifs <;> omega
    · obtain ⟨k, _⟩ := Nat.not_even_iff_odd.mp hm_even
      obtain ⟨r, _⟩ := Nat.not_even_iff_odd.mp fun hn' ↦ hm_even (heven hn')
      refine ⟨fun i hi ↦ ?_, fun i j hij hj ↦ ?_, fun i hi ↦ ?_⟩ <;>
        · dsimp only [fVal]; split_ifs <;> omega
  let f : GVChain m → GVChain n :=
    fun x ↦ ⟨⟨fVal x.val.val, hf_props.1 x.val.val x.val.isLt⟩⟩
  have hmono : StrictMono f := fun a b hab ↦ hf_props.2.1 a.val.val b.val.val hab b.val.isLt
  let φ : GVChain m →gᵢ GVChain n := GodelInvHom.ofStrictMonoInv f hmono
    (GVChain.ext (Fin.ext (by change fVal 0 = 0; dsimp only [fVal]; split_ifs <;> omega)))
    (fun x ↦ GVChain.ext (Fin.ext (hf_props.2.2 x.val.val x.val.isLt)))
  have hinj : Function.Injective φ := hmono.injective
  refine ⟨φ.range, (Fintype.card_congr (α := φ.range) (β := Set.range φ)
    { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }).trans
    ((Set.card_range_of_injective hinj).trans (card m))⟩

/-- Canonical embedding `GVChain 3 →gᵢ GVChain m` for odd `m ≥ 3`. -/
@[expose]
def embedThreeOfOdd {m : ℕ} [NeZero m] (hodd : Odd m) (hm : 3 ≤ m) :
    GVChain 3 →gᵢ GVChain m :=
  let fVal : ℕ → ℕ := fun i ↦ if i = 0 then 0 else if i = 1 then (m - 1) / 2 else m - 1
  GodelInvHom.ofStrictMonoInv
    (fun x : GVChain 3 ↦ ⟨⟨fVal x.val.val, by dsimp only [fVal]; split_ifs <;> omega⟩⟩)
    (fun x y (hxy : x.val.val < y.val.val) ↦ by
      have := x.val.isLt; have := y.val.isLt
      change fVal x.val.val < fVal y.val.val; dsimp only [fVal]; split_ifs <;> omega)
    (GVChain.ext (Fin.ext rfl))
    (fun x ↦ GVChain.ext (Fin.ext (by
      have := x.val.isLt; obtain ⟨r, rfl⟩ := hodd
      change fVal (3 - 1 - x.val.val) = 2 * r + 1 - 1 - fVal x.val.val
      dsimp only [fVal]; split_ifs <;> omega)))

/-- Canonical embedding `GVChain 4 →gᵢ GVChain m` for even `m ≥ 4`. -/
@[expose]
def embedFourOfEven {m : ℕ} [NeZero m] (_heven : Even m) (hm : 4 ≤ m) :
    GVChain 4 →gᵢ GVChain m :=
  let fVal : ℕ → ℕ := fun i ↦
    if i = 0 then 0 else if i = 1 then 1 else if i = 2 then m - 2 else m - 1
  GodelInvHom.ofStrictMonoInv
    (fun x : GVChain 4 ↦ ⟨⟨fVal x.val.val, by dsimp only [fVal]; split_ifs <;> omega⟩⟩)
    (fun x y (hxy : x.val.val < y.val.val) ↦ by
      have := x.val.isLt; have := y.val.isLt
      change fVal x.val.val < fVal y.val.val; dsimp only [fVal]; split_ifs <;> omega)
    (GVChain.ext (Fin.ext rfl))
    (fun x ↦ GVChain.ext (Fin.ext (by
      have := x.val.isLt
      change fVal (4 - 1 - x.val.val) = m - 1 - fVal x.val.val
      dsimp only [fVal]; split_ifs <;> omega)))

end GVChain

end CanonicalModels

section FirstOrderSignature

open scoped _root_.PaperLib.GodelInvAlgebra

namespace FirstOrder.Language

/-- First-order algebraic signature `godelInvLang` of Gödel algebras with involution. -/
@[expose]
def godelInvLang : FirstOrder.Language.{0, 0} :=
  ⟨fun | 0 => Unit | 1 => Unit | 2 => Bool | _ + 3 => Empty, fun _ ↦ Empty⟩

/-- Definitional unfolding of `FirstOrder.Language.godelInvLang`. -/
lemma godelInvLang_def : godelInvLang =
    ⟨fun | 0 => Unit | 1 => Unit | 2 => Bool | _ + 3 => Empty, fun _ ↦ Empty⟩ := rfl

instance instIsAlgebraicGodelInvLang : godelInvLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Canonical `godelInvLang.Structure A` for every `GodelInvAlgebra A`. -/
instance instStructureGodelInvLang (A : Type*) [GodelInvAlgebra A] :
    godelInvLang.Structure A :=
  { funMap := fun {n} f args ↦ match n, f with
      | 0, () => ⊥ | 1, () => InvolutionLattice.inv (args 0)
      | 2, false => args 0 ⊓ args 1 | 2, true => args 0 ⇨ args 1,
    RelMap := fun {_} r ↦ Empty.elim r }

@[simp, grind =] lemma funMap_godelInvBot {A : Type*} [GodelInvAlgebra A] (args : Fin 0 → A) :
    _root_.FirstOrder.Language.Structure.funMap (L := godelInvLang) (n := 0) () args = ⊥ := rfl

@[simp, grind =] lemma funMap_godelInvNeg {A : Type*} [GodelInvAlgebra A] (args : Fin 1 → A) :
    _root_.FirstOrder.Language.Structure.funMap (L := godelInvLang) (n := 1) () args =
      InvolutionLattice.inv (args 0) := rfl

@[simp, grind =] lemma funMap_godelInvInf {A : Type*} [GodelInvAlgebra A] (args : Fin 2 → A) :
    _root_.FirstOrder.Language.Structure.funMap (L := godelInvLang) (n := 2) false args =
      args 0 ⊓ args 1 := rfl

@[simp, grind =] lemma funMap_godelInvHImp {A : Type*} [GodelInvAlgebra A] (args : Fin 2 → A) :
    _root_.FirstOrder.Language.Structure.funMap (L := godelInvLang) (n := 2) true args =
      args 0 ⇨ args 1 := rfl

end FirstOrder.Language

/-- Every `GodelInvHom` induces a first-order `godelInvLang`-homomorphism. -/
@[expose]
def GodelInvHom.toLHom {A B : Type*} [GodelInvAlgebra A] [GodelInvAlgebra B] (f : A →gᵢ B) :
    FirstOrder.Language.Hom FirstOrder.Language.godelInvLang A B where
  toFun := f
  map_fun' {n} fn args := by
    rcases n with _ | _ | _ | n
    · exact map_bot f
    · exact GodelInvHomClass.map_inv f (args 0)
    · cases fn; exacts [map_inf f (args 0) (args 1), map_himp f (args 0) (args 1)]
    · exact Empty.elim fn
  map_rel' {_} r := Empty.elim r

@[simp, grind =] lemma GodelInvHom.toLHom_apply {A B : Type*} [GodelInvAlgebra A]
    [GodelInvAlgebra B] (f : A →gᵢ B) (a : A) : f.toLHom a = f a := rfl

/-- Canonical logical matrix `⟨{⊤}⟩` over `godelInvLang` associated with `GodelInvAlgebra A`. -/
@[expose]
def godelInvMatrix (A : Type*) [GodelInvAlgebra A] :
    MatrixLogic.LogicalMatrix FirstOrder.Language.godelInvLang A :=
  ⟨{⊤}⟩

@[grind =] lemma godelInvMatrix_def (A : Type*) [GodelInvAlgebra A] :
    godelInvMatrix A = ⟨{⊤}⟩ := rfl

/-- Nontriviality witness: `GVChain 3` is a nontrivial non-Boolean `GodelInvAlgebra`. -/
theorem exists_nontrivial_nonBoolean_godelInvAlgebra :
    ∃ (A : Type) (_ : GodelInvAlgebra A) (_ : Nontrivial A), ¬ ∀ a : A, a ⊔ aᶜ = ⊤ := by
  refine ⟨GVChain 3, inferInstance,
    ⟨⟨⊥, ⊤, fun h ↦ by have := congrArg (fun x : GVChain 3 ↦ x.val.val) h; contradiction⟩⟩,
    fun h ↦ ?_⟩
  let m : GVChain 3 := ⟨⟨1, by decide⟩⟩
  have hm := congrArg (fun x : GVChain 3 ↦ x.val.val) (h m)
  rw [← himp_bot, GodelInvAlgebra.himp_eq_of_lt_of_linear
    (by decide : (⊥ : GVChain 3) < m), sup_bot_eq] at hm
  contradiction

end FirstOrderSignature

end PaperLib
