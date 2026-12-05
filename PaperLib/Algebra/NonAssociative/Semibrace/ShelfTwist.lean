module

public import PaperLib.Algebra.Quandle.Basic
public import PaperLib.Algebra.YangBaxter.LeftQuasigroup
public import Mathlib.GroupTheory.Exponent

/-!
# Spindles, Shelf Twists, and Index--Period Formulas for Braid Solutions

Building on `PaperLib.Algebra.Quandle.Basic` and
`PaperLib.Algebra.YangBaxter.LeftQuasigroup`, this module develops idempotent left shelves
(spindles), the Doikou--Rybołowicz--Stefanelli shelf-twist characterization and graph-conjugacy
theory for left non-degenerate set-theoretic solutions of the Yang--Baxter braid equation, and the
index, period, order, and central-quotient exponent formulas for group-conjugation and right-zero
product braidings.

## Main declarations

- `PaperLib.Spindle`, `PaperLib.Shelf.IsSpindle`, `PaperLib.Quandle.toSpindle`,
  `PaperLib.UnitalShelf.toSpindle`, `PaperLib.Prod.instSpindle`, `PaperLib.Pi.instSpindle`,
  `PaperLib.Shelf.LeftProj`, `PaperLib.Spindle.exists_nontrivial_spindle_not_rack`: left spindles,
  categorical closures, left-projection spindles, and nontrivial separation from racks.
- `PaperLib.Shelf.twistRight`, `PaperLib.Shelf.twistBraiding`, `PaperLib.Shelf.IsTwist`,
  `PaperLib.Shelf.IsTwistAut`, `PaperLib.Shelf.isTwist_iff_exists_isTwistAut`,
  `PaperLib.Shelf.isYBESolution_twistBraiding_iff`,
  `PaperLib.Shelf.isLeftNondegenerate_and_isYBESolution_twistBraiding_iff`: shelf twists and the
  Doikou--Rybołowicz--Stefanelli equivalence.
- `PaperLib.Shelf.derivedBraiding`, `PaperLib.YangBaxter.IsLeftNondegenerate.derivedAct`,
  `PaperLib.YangBaxter.IsLeftNondegenerate.derivedShelf`,
  `PaperLib.YangBaxter.exists_shelf_and_isTwist_of_isLeftNondegenerate`,
  `PaperLib.Shelf.twistConjEquiv`, `PaperLib.Shelf.twistConjEquiv_twistBraiding`,
  `PaperLib.Shelf.twistBraiding_iterate_eq_conj`, `PaperLib.Shelf.twistBraiding_iterate_eq_iff`:
  derived shelf braidings, universal reconstruction of left non-degenerate braid solutions, and
  twisted graph conjugacy.
- `PaperLib.YangBaxter.HasFiniteIndexPeriod`, `PaperLib.YangBaxter.solIndex`,
  `PaperLib.YangBaxter.solPeriod`, `PaperLib.YangBaxter.solOrder`,
  `PaperLib.YangBaxter.HasFiniteIndexPeriod.solIndex_eq_zero_iff_bijective`,
  `PaperLib.YangBaxter.solIndex_eq_of_conj`, `PaperLib.YangBaxter.solPeriod_eq_of_conj`,
  `PaperLib.YangBaxter.solOrder_eq_of_conj`: index, period, and order of set-theoretic solutions
  and their invariance under conjugation in `(X × X) → (X × X)`.
- `PaperLib.YangBaxter.addConjBraiding`, `PaperLib.YangBaxter.rightZeroBraiding`,
  `PaperLib.YangBaxter.addConjBraiding_iterate_even`,
  `PaperLib.YangBaxter.addConjBraiding_iterate_odd`,
  `PaperLib.YangBaxter.hasFiniteIndexPeriod_prod_addConj_rightZero_iff`,
  `PaperLib.YangBaxter.prod_addConj_rightZero_iterate_two_mul_exponent_add_one`,
  `PaperLib.YangBaxter.prod_addConj_rightZero_iterate_two_mul_exponent_eq_id_iff`,
  `PaperLib.YangBaxter.solPeriod_prod_addConj_rightZero_of_nontrivial`,
  `PaperLib.YangBaxter.solPeriod_prod_addConj_rightZero_of_subsingleton`,
  `PaperLib.YangBaxter.solIndex_prod_addConj_rightZero_eq_zero_iff`,
  `PaperLib.YangBaxter.solIndex_prod_addConj_rightZero_eq_one_iff`,
  `PaperLib.YangBaxter.solOrder_prod_addConj_rightZero_eq_two_mul_exponent_iff`,
  `PaperLib.YangBaxter.prod_addConj_rightZero_iterate_three_eq_self_iff`,
  `PaperLib.YangBaxter.prod_addConj_rightZero_iterate_two_eq_self_iff`: closed-form iterate
  formulas and central-quotient exponent, cubic, and idempotent criteria.
-/

public section

namespace PaperLib

open scoped Quandles

/-! ### Section 1: Left Spindles -/

/-- A (left) spindle is an idempotent left shelf: a type `S` equipped with a left self-distributive
operation `◃` satisfying `x ◃ x = x` for every `x : S`. -/
class Spindle (S : Type*) [Shelf S] : Prop where
  /-- Idempotency of the shelf operation on the diagonal (`x ◃ x = x`). -/
  act_self : ∀ x : S, Shelf.act x x = x

attribute [simp, grind =] Spindle.act_self

/-- Every quandle is canonically a spindle. -/
instance (priority := 100) Quandle.toSpindle {Q : Type*} [Quandle Q] : Spindle Q where
  act_self _ := Quandle.fix

/-- Canonical `UnitalShelf` structure on a subsingleton trivial shelf `Shelf.Trivial X` equipped
with `[Unique X]`, with unit `1 = Shelf.Trivial.ofVal default`. -/
instance Shelf.Trivial.instUnitalShelf {X : Type*} [Unique X] :
    UnitalShelf (Shelf.Trivial X) where
  toShelf := inferInstance
  one := Shelf.Trivial.ofVal default
  one_act _ := rfl
  act_one a := Subsingleton.elim _ a

/-- Every unital shelf is canonically a spindle. -/
instance (priority := 100) UnitalShelf.toSpindle {S : Type*} [UnitalShelf S] :
    Spindle S where
  act_self := UnitalShelf.act_idem

/-- Coordinatewise spindle structure on a binary Cartesian product `S₁ × S₂`. -/
instance Prod.instSpindle {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] [Spindle S₁] [Spindle S₂] :
    Spindle (S₁ × S₂) where
  act_self p := Prod.ext (Spindle.act_self p.1) (Spindle.act_self p.2)

/-- Coordinatewise spindle structure on an indexed direct product `∀ i, S i`. -/
instance Pi.instSpindle {ι : Type*} {S : ι → Type*} [∀ i, Shelf (S i)] [∀ i, Spindle (S i)] :
    Spindle (∀ i, S i) where
  act_self f := funext fun i ↦ Spindle.act_self (f i)

namespace Shelf

/-- Predicate that a shelf `S` is a spindle (`∀ x : S, x ◃ x = x`). -/
@[expose] def IsSpindle (S : Type*) [Shelf S] : Prop := ∀ x : S, x ◃ x = x

theorem isSpindle_def (S : Type*) [Shelf S] : IsSpindle S = ∀ x : S, x ◃ x = x := rfl

@[grind =] theorem isSpindle_iff (S : Type*) [Shelf S] :
    IsSpindle S ↔ ∀ x : S, x ◃ x = x := Iff.rfl

/-- Type wrapper equipping any type `X` with the left-projection spindle structure `x ◃ y = x`. -/
@[ext] structure LeftProj (X : Type*) where
  /-- Wraps an element of `X` into `Shelf.LeftProj X`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace LeftProj

/-- Canonical bijection between `Shelf.LeftProj X` and `X`. -/
@[expose] def equiv (X : Type*) : LeftProj X ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equiv_apply {X : Type*} (x : LeftProj X) : equiv X x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply {X : Type*} (x : X) : (equiv X).symm x = ofVal x := rfl

/-- Left-projection shelf structure on `Shelf.LeftProj X` defined by `x ◃ y = x`. -/
instance instShelf (X : Type*) : Shelf (LeftProj X) where
  act x _ := x; self_distrib := rfl

/-- Left-projection spindle structure on `Shelf.LeftProj X` defined by `x ◃ y = x`. -/
instance instSpindle (X : Type*) : Spindle (LeftProj X) where
  act_self _ := rfl

@[simp, grind =] theorem act_eq {X : Type*} (x y : LeftProj X) : x ◃ y = x := rfl

/-- `Shelf.LeftProj X` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial {X : Type*} [Nontrivial X] : Nontrivial (LeftProj X) :=
  (equiv X).symm.injective.nontrivial

end LeftProj
end Shelf

/-- Every `Spindle` satisfies `Shelf.IsSpindle`. -/
theorem Spindle.isSpindle (S : Type*) [Shelf S] [Spindle S] : Shelf.IsSpindle S := Spindle.act_self

/-- Upgrades a `Shelf` satisfying `Shelf.IsSpindle` to a `Spindle` instance. -/
theorem Spindle.ofIsSpindle {S : Type*} [Shelf S] (h : Shelf.IsSpindle S) :
    Spindle S := { act_self := h }

/-- Shelf equivalences preserve the spindle property `Shelf.IsSpindle`. -/
theorem ShelfEquiv.isSpindle_iff {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] (e : S₁ ≃◃ S₂) :
    Shelf.IsSpindle S₁ ↔ Shelf.IsSpindle S₂ :=
  ⟨fun h y ↦ by
      have hy := congr_arg e (h (e.symm y))
      rwa [e.map_act, e.apply_symm_apply] at hy,
    fun h x ↦ e.injective (by simpa only [e.map_act] using h (e x))⟩

/-- Nontrivial separation witness: `Shelf.LeftProj Bool` is a nontrivial spindle whose underlying
shelf admits no compatible `Rack` structure. -/
theorem Spindle.exists_nontrivial_spindle_not_rack :
    ∃ (S : Type) (instS : Shelf S) (_ : @Spindle S instS),
      Nontrivial S ∧ ¬ ∃ r : Rack S, r.toShelf = instS := by
  refine ⟨Shelf.LeftProj Bool, inferInstance, inferInstance, inferInstance, fun ⟨r, hr⟩ ↦ ?_⟩
  have hinj : Function.Injective (@Shelf.act (Shelf.LeftProj Bool) r.toShelf (.ofVal true)) :=
    (@Rack.act' (Shelf.LeftProj Bool) r (.ofVal true)).injective
  rw [hr] at hinj
  have heq : Shelf.LeftProj.ofVal true = Shelf.LeftProj.ofVal false := hinj rfl
  exact Bool.noConfusion (congr_arg Shelf.LeftProj.val heq)

/-! ### Section 2: Shelf Twists and the Doikou--Rybołowicz--Stefanelli Equivalence -/

section RawTwistCalculus
variable {X : Type*}

private def rawTwistRight (op : X → X → X) (φ : X → Equiv.Perm X) (b a : X) : X :=
  (φ (φ a b)).symm (op (φ a b) a)

private def rawTwistBraiding (op : X → X → X) (φ : X → Equiv.Perm X) (p : X × X) : X × X :=
  (φ p.1 p.2, rawTwistRight op φ p.2 p.1)

private def rawDerivedBraiding (op : X → X → X) (p : X × X) : X × X := (p.2, op p.2 p.1)

private lemma apply_rawTwistRight (op : X → X → X) (φ : X → Equiv.Perm X) (a b : X) :
    φ (φ a b) (rawTwistRight op φ b a) = op (φ a b) a :=
  (φ (φ a b)).apply_symm_apply (op (φ a b) a)

private lemma isYBESolution_rawDerivedBraiding_iff (op : X → X → X) :
    YangBaxter.IsYBESolution (rawDerivedBraiding op) ↔
      ∀ x y z : X, op x (op y z) = op (op x y) (op x z) := by
  rw [YangBaxter.isYBESolution_iff_forall]
  simp only [YangBaxter.map12_apply, YangBaxter.map23_apply, rawDerivedBraiding, Prod.mk.injEq,
    true_and]
  exact ⟨fun h x y z ↦ h z y x, fun h a b c ↦ h c b a⟩

private def rawTripleConj (φ : X → Equiv.Perm X) : (X × X × X) ≃ (X × X × X) where
  toFun t := (t.1, φ t.1 t.2.1, φ t.1 (φ t.2.1 t.2.2))
  invFun t := (t.1, (φ t.1).symm t.2.1, (φ ((φ t.1).symm t.2.1)).symm ((φ t.1).symm t.2.2))
  left_inv := fun ⟨_, _, _⟩ ↦ by simp only [Equiv.symm_apply_apply]
  right_inv := fun ⟨_, _, _⟩ ↦ by simp only [Equiv.apply_symm_apply]

private lemma isYBESolution_rawTwistBraiding_iff_derived (op : X → X → X) (φ : X → Equiv.Perm X)
    (hHom : ∀ x y z : X, φ x (op y z) = op (φ x y) (φ x z))
    (hMul : ∀ a b : X, φ a * φ b = φ (φ a b) * φ (rawTwistRight op φ b a)) :
    YangBaxter.IsYBESolution (rawTwistBraiding op φ) ↔
      YangBaxter.IsYBESolution (rawDerivedBraiding op) := by
  have h12 : ∀ t : X × X × X, rawTripleConj φ (YangBaxter.map12 (rawTwistBraiding op φ) t) =
      YangBaxter.map12 (rawDerivedBraiding op) (rawTripleConj φ t) := fun ⟨x, y, z⟩ ↦ by
    have hz := (Equiv.Perm.ext_iff.mp (hMul x y) z).symm
    simp only [Equiv.Perm.coe_mul, Function.comp_apply] at hz
    simp only [YangBaxter.map12_apply, rawTwistBraiding, rawDerivedBraiding, rawTripleConj,
      Equiv.coe_fn_mk, apply_rawTwistRight, hz]
  have h23 : ∀ t : X × X × X, rawTripleConj φ (YangBaxter.map23 (rawTwistBraiding op φ) t) =
      YangBaxter.map23 (rawDerivedBraiding op) (rawTripleConj φ t) := fun ⟨x, y, z⟩ ↦ by
    simp only [YangBaxter.map23_apply, rawTwistBraiding, rawDerivedBraiding, rawTripleConj,
      Equiv.coe_fn_mk, apply_rawTwistRight, hHom]
  rw [YangBaxter.isYBESolution_iff_forall, YangBaxter.isYBESolution_iff_forall]
  refine ⟨fun h x y z ↦ (rawTripleConj φ).injective ?_,
    fun h x y z ↦ (rawTripleConj φ).injective ?_⟩
  · obtain ⟨⟨a, b, c⟩, ht⟩ := (rawTripleConj φ).surjective (x, y, z)
    rw [← ht, ← h12, ← h23, ← h12, h a b c, h23, h12, h23]
  · rw [h12, h23, h12, h23, h12, h23]
    exact h _ _ _

private lemma rawTwist_hom_and_mul_of_isYBESolution (op : X → X → X) (φ : X → Equiv.Perm X)
    (hY : YangBaxter.IsYBESolution (rawTwistBraiding op φ)) :
    (∀ x y z : X, φ x (op y z) = op (φ x y) (φ x z)) ∧
      ∀ a b : X, φ a * φ b = φ (φ a b) * φ (rawTwistRight op φ b a) := by
  obtain ⟨h1, h2, -⟩ := (YangBaxter.isYBESolution_iff_ybeLeft_ybeRight _).mp hY
  simp only [YangBaxter.ybeLeft_apply, YangBaxter.ybeRight_apply, rawTwistBraiding] at h1 h2
  have hMul : ∀ a b : X, φ a * φ b = φ (φ a b) * φ (rawTwistRight op φ b a) := fun a b ↦
    Equiv.ext fun z ↦ (h1 a b z).symm
  refine ⟨fun x u v ↦ ?_, hMul⟩
  let z := (φ v).symm u
  have hvz : φ v z = u := (φ v).apply_symm_apply u
  have eq2 := congr_arg (φ (φ x u)) (h2 x v z)
  have hab : φ (φ x v) (φ (rawTwistRight op φ v x) z) = φ x u := by rw [h1 x v z, hvz]
  have lhs_eq : φ (φ x u) (rawTwistRight op φ (φ (rawTwistRight op φ v x) z) (φ x v)) =
      op (φ x u) (φ x v) := by rw [← hab, apply_rawTwistRight]
  have rhs_eq : φ (φ x u) (φ (rawTwistRight op φ (φ v z) x) (rawTwistRight op φ z v)) =
      φ x (op u v) := by rw [hvz, h1 x u (rawTwistRight op φ z v), ← hvz, apply_rawTwistRight]
  exact (lhs_eq.symm.trans (eq2.trans rhs_eq)).symm

end RawTwistCalculus

namespace Shelf

section TwistAut
variable {X : Type*} [Shelf X]

/-- Bundled shelf-automorphism formulation of a twist `ψ : X → (X ≃◃ X)` on a shelf `X`. -/
@[expose] def IsTwistAut (ψ : X → (X ≃◃ X)) : Prop :=
  ∀ a b : X, ψ a * ψ b = ψ (ψ a b) * ψ ((ψ (ψ a b))⁻¹ (ψ a b ◃ a))

theorem isTwistAut_def (ψ : X → (X ≃◃ X)) :
    IsTwistAut ψ = ∀ a b : X, ψ a * ψ b = ψ (ψ a b) * ψ ((ψ (ψ a b))⁻¹ (ψ a b ◃ a)) := rfl

@[grind =] theorem isTwistAut_iff (ψ : X → (X ≃◃ X)) :
    IsTwistAut ψ ↔ ∀ a b : X, ψ a * ψ b = ψ (ψ a b) * ψ ((ψ (ψ a b))⁻¹ (ψ a b ◃ a)) := Iff.rfl

end TwistAut

section TwistConjPlain
variable (X : Type*)

/-- Twisted graph bijection `Θ_φ(a, b) = (a, φ_a(b))` on `X × X`. -/
@[expose] def twistConjEquiv (φ : X → Equiv.Perm X) : (X × X) ≃ (X × X) where
  toFun p := (p.1, φ p.1 p.2)
  invFun p := (p.1, (φ p.1).symm p.2)
  left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl ((φ a).symm_apply_apply b)
  right_inv := fun ⟨a, u⟩ ↦ Prod.ext rfl ((φ a).apply_symm_apply u)

theorem twistConjEquiv_def (φ : X → Equiv.Perm X) :
    twistConjEquiv X φ =
      ⟨fun p ↦ (p.1, φ p.1 p.2), fun p ↦ (p.1, (φ p.1).symm p.2),
        fun ⟨a, b⟩ ↦ Prod.ext rfl ((φ a).symm_apply_apply b),
        fun ⟨a, u⟩ ↦ Prod.ext rfl ((φ a).apply_symm_apply u)⟩ := rfl

@[simp, grind =] theorem twistConjEquiv_apply (φ : X → Equiv.Perm X) (a b : X) :
    twistConjEquiv X φ (a, b) = (a, φ a b) := rfl

@[simp, grind =] theorem twistConjEquiv_symm_apply (φ : X → Equiv.Perm X) (a u : X) :
    (twistConjEquiv X φ).symm (a, u) = (a, (φ a).symm u) := rfl

end TwistConjPlain

section Twist
variable (X : Type*) [Shelf X]

/-- Twisted right component `ρ^φ_b(a) = (φ_{φ_a(b)})⁻¹(φ_a(b) ◃ a)` associated to a shelf `X`
and a family of permutations `φ : X → Equiv.Perm X`. -/
@[expose] def twistRight (φ : X → Equiv.Perm X) (b a : X) : X := (φ (φ a b)).symm (φ a b ◃ a)

theorem twistRight_def (φ : X → Equiv.Perm X) :
    twistRight X φ = fun b a ↦ (φ (φ a b)).symm (φ a b ◃ a) := rfl

@[simp, grind =] theorem twistRight_apply (φ : X → Equiv.Perm X) (b a : X) :
    twistRight X φ b a = (φ (φ a b)).symm (φ a b ◃ a) := rfl

/-- Twist braiding `r_φ(a, b) = (φ_a(b), (φ_{φ_a(b)})⁻¹(φ_a(b) ◃ a))` on `X × X`. -/
@[expose] def twistBraiding (φ : X → Equiv.Perm X) (p : X × X) : X × X :=
  (φ p.1 p.2, twistRight X φ p.2 p.1)

theorem twistBraiding_def (φ : X → Equiv.Perm X) (p : X × X) :
    twistBraiding X φ p = (φ p.1 p.2, twistRight X φ p.2 p.1) := rfl

@[simp, grind =] theorem twistBraiding_apply (φ : X → Equiv.Perm X) (a b : X) :
    twistBraiding X φ (a, b) = (φ a b, twistRight X φ b a) := rfl

/-- Left component map `λ_a = φ_a` of `Shelf.twistBraiding X φ`. -/
theorem ybeLeft_twistBraiding (φ : X → Equiv.Perm X) (a : X) :
    YangBaxter.ybeLeft (twistBraiding X φ) a = φ a := rfl

/-- Right component map `ρ_b = twistRight X φ b` of `Shelf.twistBraiding X φ`. -/
theorem ybeRight_twistBraiding (φ : X → Equiv.Perm X) (b : X) :
    YangBaxter.ybeRight (twistBraiding X φ) b = twistRight X φ b := rfl

/-- Every shelf twist braiding `Shelf.twistBraiding X φ` is left non-degenerate. -/
theorem isLeftNondegenerate_twistBraiding (φ : X → Equiv.Perm X) :
    YangBaxter.IsLeftNondegenerate (twistBraiding X φ) :=
  (YangBaxter.isLeftNondegenerate_iff (twistBraiding X φ)).mpr fun a ↦ (φ a).bijective

@[simp, grind =] theorem leftPerm_twistBraiding (φ : X → Equiv.Perm X) (a : X) :
    (isLeftNondegenerate_twistBraiding X φ).leftPerm a = φ a := Equiv.ext fun _ ↦ rfl

/-- Doikou--Rybołowicz--Stefanelli shelf-twist predicate: `φ : X → Equiv.Perm X` is a twist of the
shelf `X` if every `φ x` preserves `◃` and `φ a * φ b = φ (φ a b) * φ (twistRight X φ b a)` in
`Equiv.Perm X` for all `a, b : X`. -/
@[expose] def IsTwist (φ : X → Equiv.Perm X) : Prop :=
  (∀ x y z : X, φ x (y ◃ z) = φ x y ◃ φ x z) ∧
    ∀ a b : X, φ a * φ b = φ (φ a b) * φ (twistRight X φ b a)

theorem isTwist_def (φ : X → Equiv.Perm X) :
    IsTwist X φ = ((∀ x y z : X, φ x (y ◃ z) = φ x y ◃ φ x z) ∧
      ∀ a b : X, φ a * φ b = φ (φ a b) * φ (twistRight X φ b a)) := rfl

@[grind =] theorem isTwist_iff (φ : X → Equiv.Perm X) :
    IsTwist X φ ↔ (∀ x y z : X, φ x (y ◃ z) = φ x y ◃ φ x z) ∧
      ∀ a b : X, φ a * φ b = φ (φ a b) * φ (twistRight X φ b a) := Iff.rfl

/-- A map `φ : X → Equiv.Perm X` satisfies `Shelf.IsTwist X φ` if and only if it lifts to a bundled
shelf-automorphism twist `ψ : X → (X ≃◃ X)` satisfying `Shelf.IsTwistAut ψ`. -/
theorem isTwist_iff_exists_isTwistAut (φ : X → Equiv.Perm X) :
    IsTwist X φ ↔
      ∃ ψ : X → (X ≃◃ X), IsTwistAut ψ ∧ ∀ a : X, ShelfEquiv.toPermHom X (ψ a) = φ a := by
  refine ⟨fun ⟨hHom, hMul⟩ ↦ ?_, fun ⟨ψ, hψ, hφ⟩ ↦ ?_⟩
  · refine ⟨fun x ↦ { φ x with map_act' := fun {y z} ↦ hHom x y z },
      fun a b ↦ ShelfEquiv.toPermHom_injective X (hMul a b), fun _ ↦ rfl⟩
  · have hval : ∀ a y : X, ψ a y = φ a y := fun a y ↦ by
      simpa only [ShelfEquiv.toPermHom_apply] using Equiv.congr_fun (hφ a) y
    have hsymm : ∀ a y : X, (ψ a)⁻¹ y = (φ a).symm y := fun a y ↦ by
      rw [ShelfEquiv.inv_apply]
      exact Equiv.congr_fun (congr_arg Equiv.symm (hφ a)) y
    refine ⟨fun x y z ↦ by simpa only [hval] using (ψ x).map_act y z, fun a b ↦ ?_⟩
    have hm := congr_arg (ShelfEquiv.toPermHom X) (hψ a b)
    simpa only [map_mul, hφ, hval, hsymm, twistRight_apply] using hm

/-- Doikou--Rybołowicz--Stefanelli equivalence: for any shelf `X` and `φ : X → Equiv.Perm X`,
`Shelf.twistBraiding X φ` satisfies the Yang--Baxter braid equation if and only if `φ` is a twist
of `X`. -/
theorem isYBESolution_twistBraiding_iff (φ : X → Equiv.Perm X) :
    YangBaxter.IsYBESolution (twistBraiding X φ) ↔ IsTwist X φ := by
  change YangBaxter.IsYBESolution (rawTwistBraiding Shelf.act φ) ↔ IsTwist X φ
  refine ⟨fun hY ↦ rawTwist_hom_and_mul_of_isYBESolution Shelf.act φ hY, fun ⟨hHom, hMul⟩ ↦ ?_⟩
  rw [isYBESolution_rawTwistBraiding_iff_derived Shelf.act φ hHom hMul,
    isYBESolution_rawDerivedBraiding_iff]
  intro x y z; exact Shelf.self_distrib

/-- Combined characterization: `Shelf.twistBraiding X φ` is a left non-degenerate braid solution if
and only if `φ` is a twist of `X`. -/
theorem isLeftNondegenerate_and_isYBESolution_twistBraiding_iff (φ : X → Equiv.Perm X) :
    (YangBaxter.IsLeftNondegenerate (twistBraiding X φ) ∧
      YangBaxter.IsYBESolution (twistBraiding X φ)) ↔ IsTwist X φ :=
  ⟨fun ⟨_, hY⟩ ↦ (isYBESolution_twistBraiding_iff X φ).mp hY,
    fun hT ↦ ⟨isLeftNondegenerate_twistBraiding X φ,
      (isYBESolution_twistBraiding_iff X φ).mpr hT⟩⟩

/-- Untwisted derived shelf braiding `r_◃(a, b) = (b, b ◃ a)` on `X × X`. -/
@[expose] def derivedBraiding (p : X × X) : X × X := (p.2, p.2 ◃ p.1)

theorem derivedBraiding_def (p : X × X) : derivedBraiding X p = (p.2, p.2 ◃ p.1) := rfl

@[simp, grind =] theorem derivedBraiding_apply (a b : X) :
    derivedBraiding X (a, b) = (b, b ◃ a) := rfl

/-- `Shelf.derivedBraiding X` coincides with `Shelf.twistBraiding X (fun _ ↦ 1)`. -/
theorem derivedBraiding_eq_twistBraiding_one :
    derivedBraiding X = twistBraiding X (fun _ ↦ 1) := funext fun ⟨_, _⟩ ↦ rfl

/-- The constant identity map `fun _ ↦ 1` is a twist of every shelf `X`. -/
theorem isTwist_one : IsTwist X (fun _ ↦ 1) := ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- For every shelf `X`, `Shelf.derivedBraiding X` satisfies the Yang--Baxter braid equation. -/
theorem isYBESolution_derivedBraiding : YangBaxter.IsYBESolution (derivedBraiding X) := by
  rw [derivedBraiding_eq_twistBraiding_one]
  exact (isYBESolution_twistBraiding_iff X (fun _ ↦ 1)).mpr (isTwist_one X)

/-- For every shelf `X`, `Shelf.derivedBraiding X` is left non-degenerate (`λ_a = id`). -/
theorem isLeftNondegenerate_derivedBraiding :
    YangBaxter.IsLeftNondegenerate (derivedBraiding X) := by
  rw [derivedBraiding_eq_twistBraiding_one]
  exact isLeftNondegenerate_twistBraiding X (fun _ ↦ 1)

/-- `Shelf.derivedBraiding X` is of diagonal type (`r(x, x) = (x, x)`) iff `X` is a spindle. -/
theorem isDiagonal_derivedBraiding_iff :
    YangBaxter.IsDiagonal (derivedBraiding X) ↔ IsSpindle X := by
  simp only [YangBaxter.isDiagonal_iff, derivedBraiding_apply, Prod.mk.injEq, true_and,
    isSpindle_iff]

/-- Fundamental intertwining identity `Θ_φ(r_φ(p)) = r_◃(Θ_φ(p))` for all `p : X × X`. -/
@[simp, grind =] theorem twistConjEquiv_twistBraiding (φ : X → Equiv.Perm X) (p : X × X) :
    twistConjEquiv X φ (twistBraiding X φ p) = derivedBraiding X (twistConjEquiv X φ p) := by
  rcases p with ⟨a, b⟩
  simp only [twistBraiding_apply, twistRight_apply, twistConjEquiv_apply, Equiv.apply_symm_apply,
    derivedBraiding_apply]

/-- Conjugation formula `(twistBraiding X φ)^[k] = Θ_φ⁻¹ ∘ (derivedBraiding X)^[k] ∘ Θ_φ` for all
iterates `k : ℕ`. -/
theorem twistBraiding_iterate_eq_conj (φ : X → Equiv.Perm X) (k : ℕ) :
    (twistBraiding X φ)^[k] =
      (twistConjEquiv X φ).symm ∘ (derivedBraiding X)^[k] ∘ twistConjEquiv X φ := by
  have hconj : ∀ q : X × X, twistConjEquiv X φ ((twistBraiding X φ)^[k] q) =
      (derivedBraiding X)^[k] (twistConjEquiv X φ q) := by
    induction k with
    | zero => intro _; rfl
    | succ m ih =>
      intro q
      rw [Function.iterate_succ', Function.comp_apply, twistConjEquiv_twistBraiding, ih,
        ← Function.comp_apply (f := derivedBraiding X), ← Function.iterate_succ']
  funext p
  exact (twistConjEquiv X φ).eq_symm_apply.mpr (hconj p)

/-- Two iterates of `Shelf.twistBraiding X φ` agree iff the same iterates of
`Shelf.derivedBraiding X` agree. -/
theorem twistBraiding_iterate_eq_iff (φ : X → Equiv.Perm X) (j l : ℕ) :
    (twistBraiding X φ)^[j] = (twistBraiding X φ)^[l] ↔
      (derivedBraiding X)^[j] = (derivedBraiding X)^[l] := by
  rw [twistBraiding_iterate_eq_conj X φ j, twistBraiding_iterate_eq_conj X φ l]
  refine ⟨fun h ↦ funext fun p ↦ ?_, fun h ↦ by rw [h]⟩
  have hp := congr_fun h ((twistConjEquiv X φ).symm p)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at hp
  exact (twistConjEquiv X φ).symm.injective hp

end Twist
end Shelf

namespace YangBaxter
open _root_.YangBaxter
section DerivedReconstruction
variable {X : Type*} {r : X × X → X × X}

/-- Left derived operation `u ▹_r a = λ_u(ρ_{λ_a⁻¹(u)}(a))` of a left non-degenerate map
`r : X × X → X × X`. -/
@[expose] noncomputable def IsLeftNondegenerate.derivedAct
    (hL : IsLeftNondegenerate r) (u a : X) : X :=
  ybeLeft r u (ybeRight r ((hL.leftPerm a).symm u) a)

theorem IsLeftNondegenerate.derivedAct_def (hL : IsLeftNondegenerate r) (u a : X) :
    IsLeftNondegenerate.derivedAct hL u a =
      ybeLeft r u (ybeRight r ((hL.leftPerm a).symm u) a) := rfl

@[simp, grind =] theorem IsLeftNondegenerate.derivedAct_apply (hL : IsLeftNondegenerate r)
    (u a : X) :
    IsLeftNondegenerate.derivedAct hL u a =
      ybeLeft r u (ybeRight r ((hL.leftPerm a).symm u) a) := rfl

private lemma IsLeftNondegenerate.rawTwistBraiding_derivedAct_eq (hL : IsLeftNondegenerate r) :
    rawTwistBraiding (IsLeftNondegenerate.derivedAct hL) hL.leftPerm = r := by
  funext ⟨a, b⟩
  refine Prod.ext rfl ?_
  change (hL.leftPerm (hL.leftPerm a b)).symm
      (ybeLeft r (hL.leftPerm a b) (ybeRight r ((hL.leftPerm a).symm (hL.leftPerm a b)) a)) =
    (r (a, b)).2
  rw [(hL.leftPerm a).symm_apply_apply b]
  exact hL.leftPerm_symm_apply_ybeLeft (hL.leftPerm a b) (ybeRight r b a)

/-- Left derived `Shelf` structure on `X` induced by a left non-degenerate braid solution `r`. -/
@[expose, instance_reducible] noncomputable def IsLeftNondegenerate.derivedShelf
    (hL : IsLeftNondegenerate r) (hY : IsYBESolution r) : Shelf X where
  act := IsLeftNondegenerate.derivedAct hL
  self_distrib {x y z} := by
    have hr : IsYBESolution (rawTwistBraiding (IsLeftNondegenerate.derivedAct hL) hL.leftPerm) := by
      rwa [IsLeftNondegenerate.rawTwistBraiding_derivedAct_eq hL]
    obtain ⟨hHom, hMul⟩ :=
      rawTwist_hom_and_mul_of_isYBESolution (IsLeftNondegenerate.derivedAct hL) hL.leftPerm hr
    have hd : IsYBESolution (rawDerivedBraiding (IsLeftNondegenerate.derivedAct hL)) :=
      (isYBESolution_rawTwistBraiding_iff_derived
        (IsLeftNondegenerate.derivedAct hL) hL.leftPerm hHom hMul).mp hr
    exact (isYBESolution_rawDerivedBraiding_iff (IsLeftNondegenerate.derivedAct hL)).mp hd x y z

/-- Evaluation of the shelf action on `hL.derivedShelf hY`. -/
theorem IsLeftNondegenerate.derivedShelf_act (hL : IsLeftNondegenerate r) (hY : IsYBESolution r)
    (u a : X) :
    @Shelf.act X (IsLeftNondegenerate.derivedShelf hL hY) u a =
      IsLeftNondegenerate.derivedAct hL u a := rfl

/-- On `hL.derivedShelf hY`, the twist braiding of `hL.leftPerm` recovers `r` identically. -/
theorem IsLeftNondegenerate.twistBraiding_leftPerm (hL : IsLeftNondegenerate r)
    (hY : IsYBESolution r) :
    @Shelf.twistBraiding X (IsLeftNondegenerate.derivedShelf hL hY) hL.leftPerm = r :=
  IsLeftNondegenerate.rawTwistBraiding_derivedAct_eq hL

/-- On `hL.derivedShelf hY`, `hL.leftPerm` is a shelf twist (`Shelf.IsTwist`). -/
theorem IsLeftNondegenerate.isTwist_leftPerm (hL : IsLeftNondegenerate r) (hY : IsYBESolution r) :
    @Shelf.IsTwist X (IsLeftNondegenerate.derivedShelf hL hY) hL.leftPerm := by
  let inst := IsLeftNondegenerate.derivedShelf hL hY
  refine (@Shelf.isYBESolution_twistBraiding_iff X inst hL.leftPerm).mp ?_
  rwa [IsLeftNondegenerate.twistBraiding_leftPerm hL hY]

/-- Universal shelf-twist reconstruction (Doikou--Rybołowicz--Stefanelli): every left
non-degenerate braid solution `r : X × X → X × X` arises as `Shelf.twistBraiding X φ` for a shelf
structure on `X` and a twist `φ : X → Equiv.Perm X`. -/
theorem exists_shelf_and_isTwist_of_isLeftNondegenerate (hL : IsLeftNondegenerate r)
    (hY : IsYBESolution r) :
    ∃ (inst : Shelf X) (φ : X → Equiv.Perm X),
      @Shelf.IsTwist X inst φ ∧ @Shelf.twistBraiding X inst φ = r :=
  ⟨IsLeftNondegenerate.derivedShelf hL hY, hL.leftPerm,
    IsLeftNondegenerate.isTwist_leftPerm hL hY, IsLeftNondegenerate.twistBraiding_leftPerm hL hY⟩

end DerivedReconstruction

/-! ### Section 3: Index, Period, and Order of Solutions -/

section IndexPeriod
variable {X Y : Type*}

private lemma iterate_eq_id_of_iterate_add_eq {α : Type*} {f : α → α} (hf : Function.Injective f)
    {i p : ℕ} (h : f^[i + p] = f^[i]) : f^[p] = id :=
  funext fun x ↦ hf.iterate i <| by
    have hx := congr_fun h x
    rwa [Function.iterate_add_apply] at hx

/-- Catino--Colazzo--Stefanelli finiteness condition on iterates of `r : X × X → X × X`: there
exist `j : ℕ` and `l ≥ 1` with `j ≠ l` and `r^[j] = r^[l]`. -/
@[expose] def HasFiniteIndexPeriod (r : X × X → X × X) : Prop :=
  ∃ j : ℕ, ∃ l : ℕ, 0 < l ∧ r^[j] = r^[l] ∧ j ≠ l

theorem hasFiniteIndexPeriod_def (r : X × X → X × X) :
    HasFiniteIndexPeriod r = (∃ j : ℕ, ∃ l : ℕ, 0 < l ∧ r^[j] = r^[l] ∧ j ≠ l) := rfl

@[grind =] theorem hasFiniteIndexPeriod_iff (r : X × X → X × X) :
    HasFiniteIndexPeriod r ↔ ∃ j : ℕ, ∃ l : ℕ, 0 < l ∧ r^[j] = r^[l] ∧ j ≠ l := Iff.rfl

/-- Equivalent strict-order formulation `∃ j < l, r^[j] = r^[l]` of `HasFiniteIndexPeriod`. -/
theorem hasFiniteIndexPeriod_iff_exists_lt (r : X × X → X × X) :
    HasFiniteIndexPeriod r ↔ ∃ j l : ℕ, j < l ∧ r^[j] = r^[l] := by
  refine ⟨fun ⟨j, l, _, heq, hne⟩ ↦ ?_, fun ⟨j, l, hjl, heq⟩ ↦ ⟨j, l, by omega, heq, hjl.ne⟩⟩
  rcases lt_or_gt_of_ne hne with hjl | hlj
  · exact ⟨j, l, hjl, heq⟩
  · exact ⟨l, j, hlj, heq.symm⟩

/-- Index `i(r)` of `r : X × X → X × X`: the least `j : ℕ` admitting `l ≥ 1` with `r^[j] = r^[l]`
and `j ≠ l`, or `0` if no such pair exists. -/
noncomputable def solIndex (r : X × X → X × X) : ℕ := by
  classical exact if h : HasFiniteIndexPeriod r then Nat.find h else 0

theorem solIndex_def (r : X × X → X × X) :
    solIndex r = (by classical exact if h : HasFiniteIndexPeriod r then Nat.find h else 0) :=
  by rfl

/-- Period `p(r)` of `r : X × X → X × X`: the least `k ≥ 1` with
`r^[solIndex r + k] = r^[solIndex r]`, or `0` if no such `k` exists. -/
noncomputable def solPeriod (r : X × X → X × X) : ℕ := by
  classical exact if h : ∃ k : ℕ, 0 < k ∧ r^[solIndex r + k] = r^[solIndex r] then Nat.find h else 0

theorem solPeriod_def (r : X × X → X × X) :
    solPeriod r = (by classical
      exact if h : ∃ k : ℕ, 0 < k ∧ r^[solIndex r + k] = r^[solIndex r] then Nat.find h else 0) :=
  by rfl

/-- Monoid order `o(r) = i(r) + p(r)` of `r : X × X → X × X` in `(X × X) → (X × X)`. -/
@[expose] noncomputable def solOrder (r : X × X → X × X) : ℕ := solIndex r + solPeriod r

theorem solOrder_def (r : X × X → X × X) : solOrder r = solIndex r + solPeriod r := rfl

section GuardedAPI
variable {r : X × X → X × X}

/-- Minimality of `solIndex r` for any distinct iterate coincidence `r^[j] = r^[l]` (`0 < l`). -/
theorem HasFiniteIndexPeriod.solIndex_le_of_iterate_eq (h : HasFiniteIndexPeriod r)
    {j l : ℕ} (hl : 0 < l) (heq : r^[j] = r^[l]) (hne : j ≠ l) : solIndex r ≤ j := by
  classical
  rw [solIndex_def, dite_eq_left h]
  exact Nat.find_min' h ⟨l, hl, heq, hne⟩

/-- Minimality of `solIndex r` when `j < l` and `r^[j] = r^[l]`. -/
theorem solIndex_le_of_lt {j l : ℕ} (hjl : j < l) (heq : r^[j] = r^[l]) : solIndex r ≤ j :=
  HasFiniteIndexPeriod.solIndex_le_of_iterate_eq ⟨j, l, by omega, heq, hjl.ne⟩ (by omega) heq hjl.ne

/-- Every map with `HasFiniteIndexPeriod r` admits a positive period at `solIndex r`. -/
theorem HasFiniteIndexPeriod.exists_period (h : HasFiniteIndexPeriod r) :
    ∃ k : ℕ, 0 < k ∧ r^[solIndex r + k] = r^[solIndex r] := by
  classical
  have hspec : ∃ l : ℕ, 0 < l ∧ r^[solIndex r] = r^[l] ∧ solIndex r ≠ l := by
    rw [solIndex_def, dite_eq_left h]; exact Nat.find_spec h
  obtain ⟨l, hl, heq, hne⟩ := hspec
  have hlt : solIndex r < l := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · exact absurd (h.solIndex_le_of_iterate_eq (by omega) heq.symm hgt.ne) (by omega)
  exact ⟨l - solIndex r, by omega, by rw [Nat.add_sub_of_le hlt.le, heq]⟩

/-- Positivity `0 < solPeriod r` under `HasFiniteIndexPeriod r`. -/
theorem HasFiniteIndexPeriod.solPeriod_pos (h : HasFiniteIndexPeriod r) : 0 < solPeriod r := by
  classical
  rw [solPeriod_def, dite_eq_left h.exists_period]
  exact (Nat.find_spec h.exists_period).1

/-- Fundamental periodicity relation `r^[solIndex r + solPeriod r] = r^[solIndex r]`. -/
theorem HasFiniteIndexPeriod.iterate_solIndex_add_solPeriod (h : HasFiniteIndexPeriod r) :
    r^[solIndex r + solPeriod r] = r^[solIndex r] := by
  classical
  have hp := h.exists_period
  have heq : solPeriod r = Nat.find hp := by rw [solPeriod_def, dite_eq_left hp]
  rw [heq]; exact (Nat.find_spec hp).2

/-- Minimality of `solPeriod r` among positive periods at `solIndex r`. -/
theorem HasFiniteIndexPeriod.solPeriod_le_of_iterate_eq (h : HasFiniteIndexPeriod r)
    {k : ℕ} (hk : 0 < k) (heq : r^[solIndex r + k] = r^[solIndex r]) : solPeriod r ≤ k := by
  classical
  have hp := h.exists_period
  rw [solPeriod_def, dite_eq_left hp]
  exact Nat.find_min' hp ⟨hk, heq⟩

/-- Divisibility property of `solPeriod r`: `solPeriod r ∣ k` whenever
`r^[solIndex r + k] = r^[solIndex r]`. -/
theorem HasFiniteIndexPeriod.solPeriod_dvd_of_iterate_eq (h : HasFiniteIndexPeriod r)
    {k : ℕ} (heq : r^[solIndex r + k] = r^[solIndex r]) : solPeriod r ∣ k := by
  have hmul : ∀ q : ℕ, r^[solIndex r + solPeriod r * q] = r^[solIndex r] := fun q ↦ by
    induction q with
    | zero => simp only [mul_zero, add_zero]
    | succ q ih =>
      have hsplit : solIndex r + solPeriod r * (q + 1) =
          solPeriod r + (solIndex r + solPeriod r * q) := by ring
      rw [hsplit, Function.iterate_add, ih, ← Function.iterate_add, Nat.add_comm (solPeriod r),
        h.iterate_solIndex_add_solPeriod]
  have hmod : r^[solIndex r + k % solPeriod r] = r^[solIndex r] := by
    have h1 : solIndex r + k = (k % solPeriod r) + (solIndex r + solPeriod r * (k / solPeriod r)) :=
      by have := Nat.div_add_mod k (solPeriod r); omega
    rw [h1, Function.iterate_add, hmul, ← Function.iterate_add, Nat.add_comm (k % solPeriod r)]
      at heq
    exact heq
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hrem
  have hlt := Nat.mod_lt k h.solPeriod_pos
  have hle := h.solPeriod_le_of_iterate_eq (Nat.pos_of_ne_zero hrem) hmod
  omega

/-- Under `HasFiniteIndexPeriod r`, `solIndex r = 0` if and only if `r` is bijective. -/
theorem HasFiniteIndexPeriod.solIndex_eq_zero_iff_bijective (h : HasFiniteIndexPeriod r) :
    solIndex r = 0 ↔ Function.Bijective r := by
  refine ⟨fun hi ↦ ?_, fun hbij ↦ ?_⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h.solPeriod_pos.ne'
    have hiter := h.iterate_solIndex_add_solPeriod
    rw [hi, zero_add, hm] at hiter
    refine ⟨Function.LeftInverse.injective (g := r^[m]) fun p ↦ ?_,
      Function.RightInverse.surjective (g := r^[m]) fun p ↦ ?_⟩
    · have hp := congr_fun hiter p; rwa [Function.iterate_succ, Function.comp_apply] at hp
    · have hp := congr_fun hiter p; rwa [Function.iterate_succ', Function.comp_apply] at hp
  · have hp_id : r^[0] = r^[solPeriod r] :=
      (iterate_eq_id_of_iterate_add_eq hbij.injective h.iterate_solIndex_add_solPeriod).symm
    have hle := h.solIndex_le_of_iterate_eq h.solPeriod_pos hp_id h.solPeriod_pos.ne
    omega

end GuardedAPI

section ConjugationInvariance
variable {r₁ : X × X → X × X} {r₂ : Y × Y → Y × Y}

/-- Pointwise intertwining of `k`-fold iterates under `e : (X × X) ≃ (Y × Y)`. -/
theorem iterate_conj_eq (e : (X × X) ≃ (Y × Y)) (he : ∀ p, e (r₁ p) = r₂ (e p)) (k : ℕ)
    (p : X × X) : e (r₁^[k] p) = r₂^[k] (e p) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ', Function.comp_apply, he, ih,
      ← Function.comp_apply (f := r₂), ← Function.iterate_succ']

/-- Intertwined maps share identical iterate coincidence relations. -/
theorem iterate_eq_iff_of_conj (e : (X × X) ≃ (Y × Y)) (he : ∀ p, e (r₁ p) = r₂ (e p))
    (j l : ℕ) : r₁^[j] = r₁^[l] ↔ r₂^[j] = r₂^[l] := by
  refine ⟨fun h ↦ funext fun q ↦ ?_, fun h ↦ funext fun p ↦ e.injective ?_⟩
  · obtain ⟨p, rfl⟩ := e.surjective q
    rw [← iterate_conj_eq e he j p, ← iterate_conj_eq e he l p, h]
  · rw [iterate_conj_eq e he j p, iterate_conj_eq e he l p, h]

/-- `HasFiniteIndexPeriod` is invariant under conjugation by `(X × X) ≃ (Y × Y)`. -/
theorem hasFiniteIndexPeriod_iff_of_conj (e : (X × X) ≃ (Y × Y))
    (he : ∀ p, e (r₁ p) = r₂ (e p)) : HasFiniteIndexPeriod r₁ ↔ HasFiniteIndexPeriod r₂ := by
  simp only [hasFiniteIndexPeriod_iff, iterate_eq_iff_of_conj e he]

/-- `solIndex` is invariant under conjugation by `(X × X) ≃ (Y × Y)`. -/
theorem solIndex_eq_of_conj (e : (X × X) ≃ (Y × Y)) (he : ∀ p, e (r₁ p) = r₂ (e p)) :
    solIndex r₁ = solIndex r₂ := by
  by_cases h₁ : HasFiniteIndexPeriod r₁
  · have h₂ : HasFiniteIndexPeriod r₂ := (hasFiniteIndexPeriod_iff_of_conj e he).mp h₁
    obtain ⟨l₁, hl₁, heq₁, hne₁⟩ :
        ∃ l : ℕ, 0 < l ∧ r₁^[solIndex r₁] = r₁^[l] ∧ solIndex r₁ ≠ l := by
      classical rw [solIndex_def, dite_eq_left h₁]; exact Nat.find_spec h₁
    obtain ⟨l₂, hl₂, heq₂, hne₂⟩ :
        ∃ l : ℕ, 0 < l ∧ r₂^[solIndex r₂] = r₂^[l] ∧ solIndex r₂ ≠ l := by
      classical rw [solIndex_def, dite_eq_left h₂]; exact Nat.find_spec h₂
    exact le_antisymm
      (h₁.solIndex_le_of_iterate_eq hl₂ ((iterate_eq_iff_of_conj e he _ _).mpr heq₂) hne₂)
      (h₂.solIndex_le_of_iterate_eq hl₁ ((iterate_eq_iff_of_conj e he _ _).mp heq₁) hne₁)
  · have h₂ : ¬ HasFiniteIndexPeriod r₂ := fun h₂ ↦
      h₁ ((hasFiniteIndexPeriod_iff_of_conj e he).mpr h₂)
    classical rw [solIndex_def, dite_eq_right h₁, solIndex_def, dite_eq_right h₂]

/-- `solPeriod` is invariant under conjugation by `(X × X) ≃ (Y × Y)`. -/
theorem solPeriod_eq_of_conj (e : (X × X) ≃ (Y × Y)) (he : ∀ p, e (r₁ p) = r₂ (e p)) :
    solPeriod r₁ = solPeriod r₂ := by
  have hi := solIndex_eq_of_conj e he
  by_cases hp₁ : ∃ k : ℕ, 0 < k ∧ r₁^[solIndex r₁ + k] = r₁^[solIndex r₁]
  · have hp₂ : ∃ k : ℕ, 0 < k ∧ r₂^[solIndex r₂ + k] = r₂^[solIndex r₂] := by
      obtain ⟨k, hk, heq⟩ := hp₁
      refine ⟨k, hk, ?_⟩; rw [← hi]; exact (iterate_eq_iff_of_conj e he _ _).mp heq
    classical
    rw [solPeriod_def, dite_eq_left hp₁, solPeriod_def, dite_eq_left hp₂]
    obtain ⟨hk₁, heq₁⟩ := Nat.find_spec hp₁
    obtain ⟨hk₂, heq₂⟩ := Nat.find_spec hp₂
    refine le_antisymm (Nat.find_min' hp₁ ⟨hk₂, ?_⟩) (Nat.find_min' hp₂ ⟨hk₁, ?_⟩)
    · rw [hi]; exact (iterate_eq_iff_of_conj e he _ _).mpr heq₂
    · rw [← hi]; exact (iterate_eq_iff_of_conj e he _ _).mp heq₁
  · have hp₂ : ¬ ∃ k : ℕ, 0 < k ∧ r₂^[solIndex r₂ + k] = r₂^[solIndex r₂] := by
      rintro ⟨k, hk, heq⟩
      refine hp₁ ⟨k, hk, ?_⟩; rw [hi]; exact (iterate_eq_iff_of_conj e he _ _).mpr heq
    classical rw [solPeriod_def, dite_eq_right hp₁, solPeriod_def, dite_eq_right hp₂]

/-- `solOrder` is invariant under conjugation by `(X × X) ≃ (Y × Y)`. -/
theorem solOrder_eq_of_conj (e : (X × X) ≃ (Y × Y)) (he : ∀ p, e (r₁ p) = r₂ (e p)) :
    solOrder r₁ = solOrder r₂ := by
  rw [solOrder_def, solOrder_def, solIndex_eq_of_conj e he, solPeriod_eq_of_conj e he]

/-- Solution equivalences `SolEquiv r₁ r₂` preserve `solIndex`. -/
theorem SolEquiv.solIndex_eq (e : SolEquiv r₁ r₂) : solIndex r₁ = solIndex r₂ :=
  solIndex_eq_of_conj (Equiv.prodCongr e.toEquiv e.toEquiv) fun ⟨x, y⟩ ↦ (e.map_sol x y).symm

/-- Solution equivalences `SolEquiv r₁ r₂` preserve `solPeriod`. -/
theorem SolEquiv.solPeriod_eq (e : SolEquiv r₁ r₂) : solPeriod r₁ = solPeriod r₂ :=
  solPeriod_eq_of_conj (Equiv.prodCongr e.toEquiv e.toEquiv) fun ⟨x, y⟩ ↦ (e.map_sol x y).symm

/-- Solution equivalences `SolEquiv r₁ r₂` preserve `solOrder`. -/
theorem SolEquiv.solOrder_eq (e : SolEquiv r₁ r₂) : solOrder r₁ = solOrder r₂ :=
  solOrder_eq_of_conj (Equiv.prodCongr e.toEquiv e.toEquiv) fun ⟨x, y⟩ ↦ (e.map_sol x y).symm

end ConjugationInvariance
end IndexPeriod
end YangBaxter

namespace Shelf
section TwistInvariants
variable (X : Type*) [Shelf X] (φ : X → Equiv.Perm X)

/-- `Shelf.twistBraiding X φ` has finite index and period iff `Shelf.derivedBraiding X` does. -/
theorem hasFiniteIndexPeriod_twistBraiding_iff :
    YangBaxter.HasFiniteIndexPeriod (twistBraiding X φ) ↔
      YangBaxter.HasFiniteIndexPeriod (derivedBraiding X) :=
  YangBaxter.hasFiniteIndexPeriod_iff_of_conj (twistConjEquiv X φ)
    (twistConjEquiv_twistBraiding X φ)

/-- The index of `Shelf.twistBraiding X φ` equals the index of `Shelf.derivedBraiding X`. -/
@[simp, grind =] theorem solIndex_twistBraiding :
    YangBaxter.solIndex (twistBraiding X φ) = YangBaxter.solIndex (derivedBraiding X) :=
  YangBaxter.solIndex_eq_of_conj (twistConjEquiv X φ) (twistConjEquiv_twistBraiding X φ)

/-- The period of `Shelf.twistBraiding X φ` equals the period of `Shelf.derivedBraiding X`. -/
@[simp, grind =] theorem solPeriod_twistBraiding :
    YangBaxter.solPeriod (twistBraiding X φ) = YangBaxter.solPeriod (derivedBraiding X) :=
  YangBaxter.solPeriod_eq_of_conj (twistConjEquiv X φ) (twistConjEquiv_twistBraiding X φ)

/-- The order of `Shelf.twistBraiding X φ` equals the order of `Shelf.derivedBraiding X`. -/
@[simp, grind =] theorem solOrder_twistBraiding :
    YangBaxter.solOrder (twistBraiding X φ) = YangBaxter.solOrder (derivedBraiding X) :=
  YangBaxter.solOrder_eq_of_conj (twistConjEquiv X φ) (twistConjEquiv_twistBraiding X φ)

end TwistInvariants
end Shelf

/-! ### Section 4: Additive-Group Conjugation, Right-Zero Braidings, and Exponent Theorems -/

namespace YangBaxter
open _root_.YangBaxter

section ProdSolAPI
variable {X X' : Type*}

/-- Direct product of two set-theoretic braid solutions is a braid solution. -/
theorem IsYBESolution.prod {r : X × X → X × X} {r' : X' × X' → X' × X'}
    (hr : IsYBESolution r) (hr' : IsYBESolution r') : IsYBESolution (prodSol r r') := by
  refine (isYBESolution_iff_forall _).mpr fun ⟨x, x'⟩ ⟨y, y'⟩ ⟨z, z'⟩ ↦ ?_
  have h1 := (isYBESolution_iff_forall r).mp hr x y z
  have h2 := (isYBESolution_iff_forall r').mp hr' x' y' z'
  simp only [map12_apply, map23_apply, prodSol_apply, Prod.mk.injEq] at h1 h2 ⊢
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2.1, h2.2.1⟩, ⟨h1.2.2, h2.2.2⟩⟩

/-- Direct product of two left non-degenerate maps is left non-degenerate. -/
theorem IsLeftNondegenerate.prod {r : X × X → X × X} {r' : X' × X' → X' × X'}
    (hr : IsLeftNondegenerate r) (hr' : IsLeftNondegenerate r') :
    IsLeftNondegenerate (prodSol r r') := by
  rw [isLeftNondegenerate_iff] at hr hr' ⊢
  rintro ⟨x, x'⟩
  have hmap : ybeLeft (prodSol r r') (x, x') = Prod.map (ybeLeft r x) (ybeLeft r' x') :=
    funext fun ⟨_, _⟩ ↦ rfl
  rw [hmap]; exact (hr x).prodMap (hr' x')

/-- Coordinatewise iterate formula for `YangBaxter.prodSol r r'`. -/
theorem prodSol_iterate (r : X × X → X × X) (r' : X' × X' → X' × X') (k : ℕ)
    (x y : X) (x' y' : X') :
    (prodSol r r')^[k] ((x, x'), (y, y')) =
      (((r^[k] (x, y)).1, (r'^[k] (x', y')).1), ((r^[k] (x, y)).2, (r'^[k] (x', y')).2)) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ', Function.comp_apply, ih, prodSol_apply,
      Prod.mk.eta, Prod.mk.eta, ← Function.comp_apply (f := r), ← Function.comp_apply (f := r'),
      ← Function.iterate_succ', ← Function.iterate_succ']

/-- Iterate equality criterion for `prodSol r r'` when both factors are nonempty. -/
theorem prodSol_iterate_eq_iff [Nonempty X] [Nonempty X']
    (r : X × X → X × X) (r' : X' × X' → X' × X') (j l : ℕ) :
    (prodSol r r')^[j] = (prodSol r r')^[l] ↔ r^[j] = r^[l] ∧ r'^[j] = r'^[l] := by
  refine ⟨fun h ↦ ⟨funext fun ⟨x, y⟩ ↦ ?_, funext fun ⟨x', y'⟩ ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ funext fun ⟨⟨x, x'⟩, ⟨y, y'⟩⟩ ↦ by
      rw [prodSol_iterate, prodSol_iterate, h1, h2]⟩
  · obtain ⟨x'₀⟩ := ‹Nonempty X'›
    have hp := congr_fun h ((x, x'₀), (y, x'₀))
    rw [prodSol_iterate, prodSol_iterate] at hp
    exact Prod.ext (congr_arg (fun p ↦ p.1.1) hp) (congr_arg (fun p ↦ p.2.1) hp)
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    have hp := congr_fun h ((x₀, x'), (x₀, y'))
    rw [prodSol_iterate, prodSol_iterate] at hp
    exact Prod.ext (congr_arg (fun p ↦ p.1.2) hp) (congr_arg (fun p ↦ p.2.2) hp)

end ProdSolAPI

section RightZeroBraiding

/-- Right-zero braiding `r_E(e₁, e₂) = (e₂, e₂)` on `E × E`. -/
@[expose] def rightZeroBraiding (E : Type*) (p : E × E) : E × E := (p.2, p.2)

theorem rightZeroBraiding_def (E : Type*) (p : E × E) : rightZeroBraiding E p = (p.2, p.2) := rfl

@[simp, grind =] theorem rightZeroBraiding_apply (E : Type*) (e₁ e₂ : E) :
    rightZeroBraiding E (e₁, e₂) = (e₂, e₂) := rfl

/-- `YangBaxter.rightZeroBraiding E` is a set-theoretic braid solution. -/
theorem isYBESolution_rightZeroBraiding (E : Type*) : IsYBESolution (rightZeroBraiding E) :=
  (isYBESolution_iff_forall _).mpr fun _ _ _ ↦ rfl

/-- `YangBaxter.rightZeroBraiding E` is left non-degenerate (`λ_{e₁} = id`). -/
theorem isLeftNondegenerate_rightZeroBraiding (E : Type*) :
    IsLeftNondegenerate (rightZeroBraiding E) :=
  (isLeftNondegenerate_iff _).mpr fun _ ↦ Function.bijective_id

/-- Positive iterates of `YangBaxter.rightZeroBraiding E` satisfy `r_E^[k] (e₁, e₂) = (e₂, e₂)` for
every `k ≥ 1`. -/
theorem rightZeroBraiding_iterate_of_pos {E : Type*} {k : ℕ} (hk : 1 ≤ k) (e₁ e₂ : E) :
    (rightZeroBraiding E)^[k] (e₁, e₂) = (e₂, e₂) := by
  cases k with
  | zero => omega
  | succ m =>
    clear hk
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ', Function.comp_apply, ih, rightZeroBraiding_apply]

private lemma rightZeroBraiding_iterate_pos_eq_id_iff {E : Type*} {k : ℕ} (hk : 1 ≤ k) :
    (rightZeroBraiding E)^[k] = id ↔ Subsingleton E := by
  refine ⟨fun h ↦ ⟨fun e₁ e₂ ↦ ?_⟩, fun _ ↦ funext fun ⟨e₁, e₂⟩ ↦ ?_⟩
  · have hp := congr_fun h (e₁, e₂)
    rw [rightZeroBraiding_iterate_of_pos hk] at hp
    exact (congr_arg Prod.fst hp).symm
  · rw [rightZeroBraiding_iterate_of_pos hk]
    exact Prod.ext (Subsingleton.elim e₂ e₁) rfl

private lemma bijective_rightZeroBraiding_iff (E : Type*) :
    Function.Bijective (rightZeroBraiding E) ↔ Subsingleton E := by
  refine ⟨fun hbij ↦ ⟨fun e₁ e₂ ↦ ?_⟩, fun _ ↦ ?_⟩
  · have heq : rightZeroBraiding E (e₁, e₂) = rightZeroBraiding E (e₂, e₂) := rfl
    exact congr_arg Prod.fst (hbij.1 heq)
  · have hid : rightZeroBraiding E = id :=
      funext fun ⟨e₁, e₂⟩ ↦ Prod.ext (Subsingleton.elim e₂ e₁) rfl
    rw [hid]; exact Function.bijective_id

end RightZeroBraiding

section AddConjBraiding
variable (G : Type*) [AddGroup G]

/-- Additive conjugation braiding `r_G(x, y) = (y, -y + x + y)` on `G × G`. -/
@[expose] def addConjBraiding (p : G × G) : G × G := (p.2, -p.2 + p.1 + p.2)

theorem addConjBraiding_def (p : G × G) : addConjBraiding G p = (p.2, -p.2 + p.1 + p.2) := rfl

@[simp, grind =] theorem addConjBraiding_apply (x y : G) :
    addConjBraiding G (x, y) = (y, -y + x + y) := rfl

/-- Explicit self-equivalence `(G × G) ≃ (G × G)` of `addConjBraiding G` with inverse
`(u, v) ↦ (u + v - u, u)`. -/
@[expose] def addConjBraidingEquiv : (G × G) ≃ (G × G) where
  toFun := addConjBraiding G
  invFun p := (p.1 + p.2 - p.1, p.1)
  left_inv := fun ⟨x, y⟩ ↦ Prod.ext
    (by simp only [addConjBraiding_apply, sub_eq_add_neg, add_assoc, add_neg_cancel_left,
          add_neg_cancel, add_zero]) rfl
  right_inv := fun ⟨u, v⟩ ↦ Prod.ext rfl
    (by simp only [addConjBraiding_apply, sub_eq_add_neg, add_assoc, neg_add_cancel_left,
          neg_add_cancel, add_zero])

theorem addConjBraidingEquiv_def :
    (addConjBraidingEquiv G : G × G → G × G) = addConjBraiding G := rfl

@[simp, grind =] theorem addConjBraidingEquiv_apply (x y : G) :
    addConjBraidingEquiv G (x, y) = (y, -y + x + y) := rfl

@[simp, grind =] theorem addConjBraidingEquiv_symm_apply (u v : G) :
    (addConjBraidingEquiv G).symm (u, v) = (u + v - u, u) := rfl

/-- `YangBaxter.addConjBraiding G` is bijective for every additive group `G`. -/
theorem bijective_addConjBraiding : Function.Bijective (addConjBraiding G) :=
  (addConjBraidingEquiv G).bijective

/-- `YangBaxter.addConjBraiding G` is left non-degenerate (`λ_x = id`). -/
theorem isLeftNondegenerate_addConjBraiding : IsLeftNondegenerate (addConjBraiding G) :=
  (isLeftNondegenerate_iff _).mpr fun _ ↦ Function.bijective_id

/-- `YangBaxter.addConjBraiding G` is right non-degenerate (`ρ_y(x) = -y + x + y`). -/
theorem isRightNondegenerate_addConjBraiding : IsRightNondegenerate (addConjBraiding G) :=
  (isRightNondegenerate_iff _).mpr fun y ↦
    ⟨Function.LeftInverse.injective (g := fun z ↦ y + z - y) fun x ↦ by
        simp only [ybeRight_apply, addConjBraiding_apply, sub_eq_add_neg, add_assoc,
          add_neg_cancel_left, add_neg_cancel, add_zero],
      Function.RightInverse.surjective (g := fun z ↦ y + z - y) fun z ↦ by
        simp only [ybeRight_apply, addConjBraiding_apply, sub_eq_add_neg, add_assoc,
          neg_add_cancel_left, neg_add_cancel, add_zero]⟩

/-- `YangBaxter.addConjBraiding G` is a set-theoretic braid solution. -/
theorem isYBESolution_addConjBraiding : IsYBESolution (addConjBraiding G) := by
  refine (isYBESolution_iff_forall _).mpr fun x y z ↦ ?_
  simp only [map12_apply, map23_apply, addConjBraiding_apply, Prod.mk.injEq, true_and]
  simp only [neg_add_rev, neg_neg, add_assoc, add_neg_cancel_left]

private lemma conj_step_of_add_eq {u v s : G} (h : u + v = s) : -v + u + v = -s + u + s := by
  have hv : v = -u + s := by rw [← h, neg_add_cancel_left]
  simp only [hv, neg_add_rev, neg_neg, add_assoc, add_neg_cancel_left]

private lemma add_addConjBraiding_iterate (k : ℕ) (x y : G) :
    ((addConjBraiding G)^[k] (x, y)).1 + ((addConjBraiding G)^[k] (x, y)).2 = x + y := by
  induction k with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ', Function.comp_apply, addConjBraiding_def, add_assoc,
      add_neg_cancel_left, ih]

private lemma addConjBraiding_iterate_pair (m : ℕ) (x y : G) :
    (addConjBraiding G)^[2 * m] (x, y) =
      (-(m • (x + y)) + x + m • (x + y), -(m • (x + y)) + y + m • (x + y)) ∧
    (addConjBraiding G)^[2 * m + 1] (x, y) =
      (-(m • (x + y)) + y + m • (x + y), -((m + 1) • (x + y)) + x + (m + 1) • (x + y)) := by
  induction m with
  | zero =>
    simp only [mul_zero, zero_add, zero_nsmul, neg_zero, add_zero, Function.iterate_zero, id_eq,
      Function.iterate_one, addConjBraiding_apply, one_nsmul, Prod.mk.injEq, true_and]
    rw [neg_add_rev]; simp only [add_assoc, neg_add_cancel_left]
  | succ m ih =>
    rcases ih with ⟨-, iho⟩
    have hsum_odd : (-(m • (x + y)) + y + m • (x + y)) +
        (-((m + 1) • (x + y)) + x + (m + 1) • (x + y)) = x + y := by
      have h := add_addConjBraiding_iterate G (2 * m + 1) x y; rwa [iho] at h
    have heven : (addConjBraiding G)^[2 * (m + 1)] (x, y) =
        (-((m + 1) • (x + y)) + x + (m + 1) • (x + y),
          -((m + 1) • (x + y)) + y + (m + 1) • (x + y)) := by
      have hidx : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
      rw [hidx, Function.iterate_succ', Function.comp_apply, iho, addConjBraiding_apply,
        Prod.mk.injEq]
      refine ⟨rfl, ?_⟩
      rw [conj_step_of_add_eq G hsum_odd, succ_nsmul, neg_add_rev (m • (x + y)) (x + y)]
      simp only [add_assoc]
    have hsum_even : (-((m + 1) • (x + y)) + x + (m + 1) • (x + y)) +
        (-((m + 1) • (x + y)) + y + (m + 1) • (x + y)) = x + y := by
      have h := add_addConjBraiding_iterate G (2 * (m + 1)) x y; rwa [heven] at h
    refine ⟨heven, ?_⟩
    rw [Function.iterate_succ', Function.comp_apply, heven, addConjBraiding_apply, Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    rw [conj_step_of_add_eq G hsum_even, succ_nsmul (a := x + y) (n := m + 1),
      neg_add_rev ((m + 1) • (x + y)) (x + y)]
    simp only [add_assoc]

/-- Closed-form even-iterate formula for `YangBaxter.addConjBraiding G`. -/
theorem addConjBraiding_iterate_even (m : ℕ) (x y : G) :
    (addConjBraiding G)^[2 * m] (x, y) =
      (-(m • (x + y)) + x + m • (x + y), -(m • (x + y)) + y + m • (x + y)) :=
  (addConjBraiding_iterate_pair G m x y).1

/-- Closed-form odd-iterate formula for `YangBaxter.addConjBraiding G`. -/
theorem addConjBraiding_iterate_odd (m : ℕ) (x y : G) :
    (addConjBraiding G)^[2 * m + 1] (x, y) =
      (-(m • (x + y)) + y + m • (x + y), -((m + 1) • (x + y)) + x + (m + 1) • (x + y)) :=
  (addConjBraiding_iterate_pair G m x y).2

private lemma addConjBraiding_iterate_odd_zero_right (m : ℕ) (x : G) :
    (addConjBraiding G)^[2 * m + 1] (x, 0) = (0, x) := by
  rw [addConjBraiding_iterate_odd, add_zero, add_zero, neg_add_cancel]
  refine Prod.ext rfl ?_
  have hcomm : x + (m + 1) • x = (m + 1) • x + x := by rw [← succ_nsmul, ← succ_nsmul']
  rw [add_assoc, hcomm, ← add_assoc, neg_add_cancel, zero_add]

private lemma addConjBraiding_iterate_odd_ne_id [Nontrivial G] (m : ℕ) :
    (addConjBraiding G)^[2 * m + 1] ≠ id := by
  obtain ⟨x, hx⟩ := exists_ne (0 : G)
  intro h
  have hx0 := congr_fun h (x, 0)
  rw [addConjBraiding_iterate_odd_zero_right, id_eq] at hx0
  exact hx (congr_arg Prod.fst hx0).symm

/-- Exact criterion for an even iterate `(addConjBraiding G)^[2 * m]` to equal `id`: `m` annihilates
every element of the central quotient `G ⧸ AddSubgroup.center G`. -/
theorem addConjBraiding_iterate_even_eq_id_iff (m : ℕ) :
    (addConjBraiding G)^[2 * m] = id ↔ ∀ q : G ⧸ AddSubgroup.center G, m • q = 0 := by
  have hcenter : (∀ x y : G,
      -(m • (x + y)) + x + m • (x + y) = x ∧ -(m • (x + y)) + y + m • (x + y) = y) ↔
      ∀ s : G, m • s ∈ AddSubgroup.center G := by
    refine ⟨fun h s ↦ AddSubgroup.mem_center_iff.mpr fun u ↦ ?_, fun h x y ↦ ?_⟩
    · have hu := (h u (-u + s)).1
      rw [add_neg_cancel_left] at hu
      have hu' := congr_arg (m • s + ·) hu
      simpa only [← add_assoc, add_neg_cancel, zero_add] using hu'
    · have hxy := AddSubgroup.mem_center_iff.mp (h (x + y))
      exact ⟨by rw [add_assoc, hxy x, ← add_assoc, neg_add_cancel, zero_add],
        by rw [add_assoc, hxy y, ← add_assoc, neg_add_cancel, zero_add]⟩
  have hquot : (∀ s : G, m • s ∈ AddSubgroup.center G) ↔
      ∀ q : G ⧸ AddSubgroup.center G, m • q = 0 := by
    refine ⟨fun h q ↦ ?_, fun h s ↦ ?_⟩
    · obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective q
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]; exact h s
    · rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
      exact h (QuotientAddGroup.mk s)
  rw [← hquot, ← hcenter]
  refine ⟨fun h x y ↦ ?_, fun h ↦ funext fun ⟨x, y⟩ ↦ ?_⟩
  · have hxy := congr_fun h (x, y)
    rw [addConjBraiding_iterate_even, id_eq, Prod.mk.injEq] at hxy; exact hxy
  · rw [addConjBraiding_iterate_even, id_eq, Prod.mk.injEq]; exact h x y

end AddConjBraiding

section ProductExponentTheorems

private lemma exponentExists_quotient_center_of_subsingleton (G : Type*) [AddGroup G]
    [Subsingleton G] : AddMonoid.ExponentExists (G ⧸ AddSubgroup.center G) :=
  ⟨1, Nat.one_pos, fun q ↦ by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [one_nsmul, QuotientAddGroup.eq_zero_iff, Subsingleton.elim g 0]
    exact zero_mem _⟩

/-- Finiteness criterion for `prodSol (addConjBraiding G) (rightZeroBraiding E)` (`[Nonempty E]`):
finite index and period hold iff `G ⧸ AddSubgroup.center G` has bounded exponent. -/
theorem hasFiniteIndexPeriod_prod_addConj_rightZero_iff (G : Type*) [AddGroup G]
    (E : Type*) [Nonempty E] :
    HasFiniteIndexPeriod (prodSol (addConjBraiding G) (rightZeroBraiding E)) ↔
      AddMonoid.ExponentExists (G ⧸ AddSubgroup.center G) := by
  rw [hasFiniteIndexPeriod_iff_exists_lt]
  refine ⟨fun ⟨j, l, hjl, heq⟩ ↦ ?_, fun hExp ↦ ?_⟩
  · have hG : (addConjBraiding G)^[j + (l - j)] = (addConjBraiding G)^[j] := by
      rw [Nat.add_sub_of_le hjl.le]
      exact (((prodSol_iterate_eq_iff (addConjBraiding G) (rightZeroBraiding E) j l).mp heq).1).symm
    have hid := iterate_eq_id_of_iterate_add_eq (bijective_addConjBraiding G).injective hG
    by_cases hsub : Subsingleton G
    · exact exponentExists_quotient_center_of_subsingleton G
    · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
      rcases Nat.even_or_odd' (l - j) with ⟨m, hm | hm⟩
      · have hm_pos : 0 < m := by omega
        rw [hm] at hid
        exact ⟨m, hm_pos, (addConjBraiding_iterate_even_eq_id_iff G m).mp hid⟩
      · rw [hm] at hid
        exact False.elim (addConjBraiding_iterate_odd_ne_id G m hid)
  · set n := AddMonoid.exponent (G ⧸ AddSubgroup.center G)
    have hn_pos : 0 < n := hExp.exponent_pos
    have hG_even : (addConjBraiding G)^[2 * n] = id :=
      (addConjBraiding_iterate_even_eq_id_iff G n).mpr AddMonoid.exponent_nsmul_eq_zero
    have hG_odd : (addConjBraiding G)^[2 * n + 1] = (addConjBraiding G)^[1] := by
      rw [Function.iterate_succ', hG_even, Function.comp_id, Function.iterate_one]
    have hE : (rightZeroBraiding E)^[2 * n + 1] = (rightZeroBraiding E)^[1] :=
      funext fun ⟨e₁, e₂⟩ ↦ by rw [rightZeroBraiding_iterate_of_pos (by omega)]; rfl
    exact ⟨1, 2 * n + 1, by omega,
      (prodSol_iterate_eq_iff (addConjBraiding G) (rightZeroBraiding E) 1 (2 * n + 1)).mpr
        ⟨hG_odd.symm, hE.symm⟩⟩

/-- Periodicity identity `r^[2 * n + 1] = r` where `n = AddMonoid.exponent (G ⧸ center G)`. -/
theorem prod_addConj_rightZero_iterate_two_mul_exponent_add_one {G E : Type*} [AddGroup G]
    (hExp : AddMonoid.ExponentExists (G ⧸ AddSubgroup.center G)) :
    (prodSol (addConjBraiding G) (rightZeroBraiding E))^[
        2 * AddMonoid.exponent (G ⧸ AddSubgroup.center G) + 1] =
      prodSol (addConjBraiding G) (rightZeroBraiding E) := by
  set n := AddMonoid.exponent (G ⧸ AddSubgroup.center G)
  have hn_pos : 0 < n := hExp.exponent_pos
  have hG_even : (addConjBraiding G)^[2 * n] = id :=
    (addConjBraiding_iterate_even_eq_id_iff G n).mpr AddMonoid.exponent_nsmul_eq_zero
  have hG_odd : (addConjBraiding G)^[2 * n + 1] = addConjBraiding G := by
    rw [Function.iterate_succ', hG_even, Function.comp_id]
  funext ⟨⟨x, e₁⟩, ⟨y, e₂⟩⟩
  rw [prodSol_iterate, hG_odd, rightZeroBraiding_iterate_of_pos (by omega), prodSol_apply,
    rightZeroBraiding_apply]

/-- Even-exponent identity criterion: `r^[2 * n] = id` iff `Subsingleton E`. -/
theorem prod_addConj_rightZero_iterate_two_mul_exponent_eq_id_iff {G E : Type*} [AddGroup G]
    (hExp : AddMonoid.ExponentExists (G ⧸ AddSubgroup.center G)) :
    (prodSol (addConjBraiding G) (rightZeroBraiding E))^[
        2 * AddMonoid.exponent (G ⧸ AddSubgroup.center G)] = id ↔ Subsingleton E := by
  set n := AddMonoid.exponent (G ⧸ AddSubgroup.center G)
  have hn_pos : 0 < n := hExp.exponent_pos
  have hG_even : (addConjBraiding G)^[2 * n] = id :=
    (addConjBraiding_iterate_even_eq_id_iff G n).mpr AddMonoid.exponent_nsmul_eq_zero
  rw [← rightZeroBraiding_iterate_pos_eq_id_iff (E := E) (k := 2 * n) (by omega)]
  refine ⟨fun h ↦ funext fun ⟨e₁, e₂⟩ ↦ ?_, fun hE ↦ funext fun ⟨⟨x, e₁⟩, ⟨y, e₂⟩⟩ ↦ ?_⟩
  · have hp := congr_fun h ((0, e₁), (0, e₂))
    rw [prodSol_iterate, id_eq] at hp
    exact Prod.ext (congr_arg (fun p ↦ p.1.2) hp) (congr_arg (fun p ↦ p.2.2) hp)
  · rw [prodSol_iterate, hG_even, hE, id_eq, id_eq, id_eq]

private lemma bijective_prod_addConj_rightZero_iff (G E : Type*) [AddGroup G] :
    Function.Bijective (prodSol (addConjBraiding G) (rightZeroBraiding E)) ↔ Subsingleton E := by
  rw [← bijective_rightZeroBraiding_iff E]
  refine ⟨fun hbij ↦ ⟨fun ⟨e₁, e₂⟩ ⟨e₁', e₂'⟩ heq ↦ ?_, fun ⟨u₁, u₂⟩ ↦ ?_⟩, fun hE ↦ ?_⟩
  · have hpair : prodSol (addConjBraiding G) (rightZeroBraiding E) ((0, e₁), (0, e₂)) =
        prodSol (addConjBraiding G) (rightZeroBraiding E) ((0, e₁'), (0, e₂')) := by
      simp only [prodSol_apply, heq]
    have hinj := hbij.1 hpair
    exact Prod.ext (congr_arg (fun p ↦ p.1.2) hinj) (congr_arg (fun p ↦ p.2.2) hinj)
  · obtain ⟨⟨⟨_, e₁⟩, ⟨_, e₂⟩⟩, hp⟩ := hbij.2 ((0, u₁), (0, u₂))
    exact ⟨(e₁, e₂), Prod.ext (congr_arg (fun p ↦ p.1.2) hp) (congr_arg (fun p ↦ p.2.2) hp)⟩
  · let shuffle : ((G × E) × (G × E)) ≃ ((G × G) × (E × E)) := Equiv.prodProdProdComm G E G E
    have hmap : prodSol (addConjBraiding G) (rightZeroBraiding E) =
        shuffle.symm ∘ Prod.map (addConjBraiding G) (rightZeroBraiding E) ∘ shuffle :=
      funext fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
    rw [hmap]
    exact shuffle.symm.bijective.comp (((bijective_addConjBraiding G).prodMap hE).comp
      shuffle.bijective)

/-- Index-zero criterion for `prodSol (addConjBraiding G) (rightZeroBraiding E)`: `solIndex r = 0`
iff `Subsingleton E`. -/
theorem solIndex_prod_addConj_rightZero_eq_zero_iff {G E : Type*} [AddGroup G]
    (hExp : AddMonoid.ExponentExists (G ⧸ AddSubgroup.center G)) :
    solIndex (prodSol (addConjBraiding G) (rightZeroBraiding E)) = 0 ↔ Subsingleton E := by
  have hper := prod_addConj_rightZero_iterate_two_mul_exponent_add_one (E := E) hExp
  have hn_pos : 0 < AddMonoid.exponent (G ⧸ AddSubgroup.center G) := hExp.exponent_pos
  have hfin : HasFiniteIndexPeriod (prodSol (addConjBraiding G) (rightZeroBraiding E)) :=
    ⟨1, 2 * AddMonoid.exponent (G ⧸ AddSubgroup.center G) + 1, by omega,
      by rw [Function.iterate_one, hper], by omega⟩
  rw [hfin.solIndex_eq_zero_iff_bijective, bijective_prod_addConj_rightZero_iff]

/-- Index-one criterion for `prodSol (addConjBraiding G) (rightZeroBraiding E)`: `solIndex r = 1`
iff `Nontrivial E`. -/
theorem solIndex_prod_addConj_rightZero_eq_one_iff {G E : Type*} [AddGroup G]
    (hExp : AddMonoid.ExponentExists (G ⧸ AddSubgroup.center G)) :
    solIndex (prodSol (addConjBraiding G) (rightZeroBraiding E)) = 1 ↔ Nontrivial E := by
  have hper := prod_addConj_rightZero_iterate_two_mul_exponent_add_one (E := E) hExp
  have hn_pos : 0 < AddMonoid.exponent (G ⧸ AddSubgroup.center G) := hExp.exponent_pos
  have hle : solIndex (prodSol (addConjBraiding G) (rightZeroBraiding E)) ≤ 1 :=
    solIndex_le_of_lt (j := 1) (l := 2 * AddMonoid.exponent (G ⧸ AddSubgroup.center G) + 1)
      (by omega) (by rw [Function.iterate_one, hper])
  have h0 := solIndex_prod_addConj_rightZero_eq_zero_iff (E := E) hExp
  refine ⟨fun h1 ↦ ?_, fun _ ↦ ?_⟩
  · have hns : ¬ Subsingleton E := fun hs ↦ by have := h0.mpr hs; omega
    by_contra hnot
    exact hns (not_nontrivial_iff_subsingleton.mp hnot)
  · have hne0 : solIndex (prodSol (addConjBraiding G) (rightZeroBraiding E)) ≠ 0 :=
      fun hz ↦ not_subsingleton E (h0.mp hz)
    omega

/-- Period formula `solPeriod r = 2 * n` when `[Nontrivial G]`, `[Nonempty E]`, and
`G ⧸ AddSubgroup.center G` has bounded exponent `n`. -/
theorem solPeriod_prod_addConj_rightZero_of_nontrivial {G E : Type*} [AddGroup G] [Nontrivial G]
    [Nonempty E] (hExp : AddMonoid.ExponentExists (G ⧸ AddSubgroup.center G)) :
    solPeriod (prodSol (addConjBraiding G) (rightZeroBraiding E)) =
      2 * AddMonoid.exponent (G ⧸ AddSubgroup.center G) := by
  have hper := prod_addConj_rightZero_iterate_two_mul_exponent_add_one (E := E) hExp
  have h0_iff := solIndex_prod_addConj_rightZero_eq_zero_iff (E := E) hExp
  have hid_iff := prod_addConj_rightZero_iterate_two_mul_exponent_eq_id_iff (E := E) hExp
  have hfin : HasFiniteIndexPeriod (prodSol (addConjBraiding G) (rightZeroBraiding E)) :=
    (hasFiniteIndexPeriod_prod_addConj_rightZero_iff G E).mpr hExp
  set r := prodSol (addConjBraiding G) (rightZeroBraiding E)
  set n := AddMonoid.exponent (G ⧸ AddSubgroup.center G)
  have hn_pos : 0 < n := hExp.exponent_pos
  have hper1 : r^[1 + 2 * n] = r^[1] := by rw [Nat.add_comm 1, Function.iterate_one]; exact hper
  have hle1 : solIndex r ≤ 1 := solIndex_le_of_lt (j := 1) (l := 1 + 2 * n) (by omega) hper1.symm
  have hupper : solPeriod r ≤ 2 * n := by
    refine hfin.solPeriod_le_of_iterate_eq (by omega) ?_
    rcases Nat.eq_zero_or_pos (solIndex r) with hi0 | hi_pos
    · rw [hi0, zero_add, Function.iterate_zero]
      exact hid_iff.mpr (h0_iff.mp hi0)
    · have hi1 : solIndex r = 1 := by omega
      rwa [hi1]
  have hp_pos : 0 < solPeriod r := hfin.solPeriod_pos
  have hG_iter : (addConjBraiding G)^[solIndex r + solPeriod r] =
      (addConjBraiding G)^[solIndex r] :=
    ((prodSol_iterate_eq_iff (addConjBraiding G) (rightZeroBraiding E) _ _).mp
      hfin.iterate_solIndex_add_solPeriod).1
  have hG_id := iterate_eq_id_of_iterate_add_eq (bijective_addConjBraiding G).injective hG_iter
  rcases Nat.even_or_odd' (solPeriod r) with ⟨m, hm | hm⟩
  · have hm_pos : 0 < m := by omega
    have hq := (addConjBraiding_iterate_even_eq_id_iff G m).mp (hm ▸ hG_id)
    have hn_le_m : n ≤ m := AddMonoid.exponent_min' m hm_pos hq
    omega
  · exact False.elim (addConjBraiding_iterate_odd_ne_id G m (hm ▸ hG_id))

/-- Order characterization when `[Nontrivial G]` and `[Nonempty E]`: `solOrder r = 2 * n` iff
`Subsingleton E`. -/
theorem solOrder_prod_addConj_rightZero_eq_two_mul_exponent_iff {G E : Type*} [AddGroup G]
    [Nontrivial G] [Nonempty E]
    (hExp : AddMonoid.ExponentExists (G ⧸ AddSubgroup.center G)) :
    solOrder (prodSol (addConjBraiding G) (rightZeroBraiding E)) =
      2 * AddMonoid.exponent (G ⧸ AddSubgroup.center G) ↔ Subsingleton E := by
  rw [solOrder_def, solPeriod_prod_addConj_rightZero_of_nontrivial hExp,
    ← solIndex_prod_addConj_rightZero_eq_zero_iff (G := G) (E := E) hExp]
  omega

/-- Period formula `solPeriod r = 1` when `[Subsingleton G]`. -/
theorem solPeriod_prod_addConj_rightZero_of_subsingleton (G E : Type*) [AddGroup G]
    [Subsingleton G] :
    solPeriod (prodSol (addConjBraiding G) (rightZeroBraiding E)) = 1 := by
  have h0_iff := solIndex_prod_addConj_rightZero_eq_zero_iff (E := E)
    (exponentExists_quotient_center_of_subsingleton G)
  set r := prodSol (addConjBraiding G) (rightZeroBraiding E)
  have hr2 : r^[2] = r^[1] := funext fun ⟨⟨x, e₁⟩, ⟨y, e₂⟩⟩ ↦ by
    rw [prodSol_iterate, prodSol_iterate, rightZeroBraiding_iterate_of_pos (by omega),
      rightZeroBraiding_iterate_of_pos (by omega)]
    exact Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) (Prod.ext (Subsingleton.elim _ _) rfl)
  have hfin : HasFiniteIndexPeriod r := ⟨1, 2, by omega, hr2.symm, by omega⟩
  have hle1 : solIndex r ≤ 1 := solIndex_le_of_lt (j := 1) (l := 2) (by omega) hr2.symm
  have hp_pos : 0 < solPeriod r := hfin.solPeriod_pos
  have hp_le : solPeriod r ≤ 1 := by
    refine hfin.solPeriod_le_of_iterate_eq Nat.one_pos ?_
    rcases Nat.eq_zero_or_pos (solIndex r) with hi0 | hi_pos
    · have hs : Subsingleton E := h0_iff.mp hi0
      rw [hi0, zero_add]
      funext ⟨⟨_, _⟩, ⟨_, _⟩⟩
      exact Prod.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
        (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
    · have hi1 : solIndex r = 1 := by omega
      rwa [hi1]
  omega

/-- Index-zero criterion when `[Subsingleton G]`: `solIndex r = 0 ↔ Subsingleton E`. -/
theorem solIndex_prod_addConj_rightZero_eq_zero_iff_of_subsingleton (G E : Type*) [AddGroup G]
    [Subsingleton G] :
    solIndex (prodSol (addConjBraiding G) (rightZeroBraiding E)) = 0 ↔ Subsingleton E :=
  solIndex_prod_addConj_rightZero_eq_zero_iff (exponentExists_quotient_center_of_subsingleton G)

/-- Index-one criterion when `[Subsingleton G]`: `solIndex r = 1 ↔ Nontrivial E`. -/
theorem solIndex_prod_addConj_rightZero_eq_one_iff_of_subsingleton (G E : Type*) [AddGroup G]
    [Subsingleton G] :
    solIndex (prodSol (addConjBraiding G) (rightZeroBraiding E)) = 1 ↔ Nontrivial E :=
  solIndex_prod_addConj_rightZero_eq_one_iff (exponentExists_quotient_center_of_subsingleton G)

/-- Cubic solution criterion (`r^[3] = r`): holds iff the additive group `G` is commutative. -/
theorem prod_addConj_rightZero_iterate_three_eq_self_iff (G : Type*) [AddGroup G]
    (E : Type*) [Nonempty E] :
    (prodSol (addConjBraiding G) (rightZeroBraiding E))^[3] =
      prodSol (addConjBraiding G) (rightZeroBraiding E) ↔ ∀ x y : G, x + y = y + x := by
  change (prodSol (addConjBraiding G) (rightZeroBraiding E))^[3] =
      (prodSol (addConjBraiding G) (rightZeroBraiding E))^[1] ↔ _
  rw [prodSol_iterate_eq_iff]
  have hE : (rightZeroBraiding E)^[3] = (rightZeroBraiding E)^[1] := funext fun ⟨_, _⟩ ↦ rfl
  simp only [hE, and_true]
  have hG : (addConjBraiding G)^[3] = (addConjBraiding G)^[1] ↔
      (addConjBraiding G)^[2 * 1] = id := by
    refine ⟨fun h ↦ iterate_eq_id_of_iterate_add_eq (bijective_addConjBraiding G).injective h,
      fun h ↦ ?_⟩
    rw [show (3 : ℕ) = 2 * 1 + 1 from rfl, Function.iterate_succ', h, Function.comp_id,
      Function.iterate_one]
  rw [hG, addConjBraiding_iterate_even_eq_id_iff]
  refine ⟨fun h x y ↦ ?_, fun h q ↦ ?_⟩
  · have hy : y ∈ AddSubgroup.center G := by
      rw [← QuotientAddGroup.eq_zero_iff]
      simpa only [one_nsmul] using h (QuotientAddGroup.mk y)
    exact AddSubgroup.mem_center_iff.mp hy x
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [one_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_center_iff]
    exact fun x ↦ h x y

/-- Idempotent solution criterion (`r^[2] = r`): holds iff `Subsingleton G`. -/
theorem prod_addConj_rightZero_iterate_two_eq_self_iff (G : Type*) [AddGroup G]
    (E : Type*) [Nonempty E] :
    (prodSol (addConjBraiding G) (rightZeroBraiding E))^[2] =
      prodSol (addConjBraiding G) (rightZeroBraiding E) ↔ Subsingleton G := by
  change (prodSol (addConjBraiding G) (rightZeroBraiding E))^[2] =
      (prodSol (addConjBraiding G) (rightZeroBraiding E))^[1] ↔ _
  rw [prodSol_iterate_eq_iff]
  have hE : (rightZeroBraiding E)^[2] = (rightZeroBraiding E)^[1] := funext fun ⟨_, _⟩ ↦ rfl
  simp only [hE, and_true]
  have hG : (addConjBraiding G)^[2] = (addConjBraiding G)^[1] ↔ addConjBraiding G = id := by
    refine ⟨fun h ↦ iterate_eq_id_of_iterate_add_eq (i := 1) (p := 1)
      (bijective_addConjBraiding G).injective h,
      fun h ↦ by simp only [h, Function.iterate_id]⟩
  rw [hG]
  refine ⟨fun h ↦ ?_, fun _ ↦ funext fun ⟨_, _⟩ ↦ Prod.ext (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)⟩
  have h0 : ∀ x : G, x = 0 := fun x ↦ by
    have hx := congr_fun h (x, 0)
    rw [addConjBraiding_apply, id_eq] at hx
    exact (congr_arg Prod.fst hx).symm
  exact ⟨fun x y ↦ (h0 x).trans (h0 y).symm⟩

end ProductExponentTheorems
end YangBaxter

end PaperLib

end
