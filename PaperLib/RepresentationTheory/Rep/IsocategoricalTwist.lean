module

public import PaperLib.RepresentationTheory.Rep.Isocategorical
public import TauCeti.CategoryTheory.Monoidal.Pivotal.FrobeniusSchur.Symmetric
public import TauCeti.RepresentationTheory.FDRep.FrobeniusSchur

import Mathlib.GroupTheory.Exponent
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Etingof–Gelaki Twists for Isocategorical Finite Groups

This module formalizes the Etingof–Gelaki twisting construction producing isocategorical finite
groups from a normal abelian subgroup `A ◁ G` and a normalized 2-cocycle `α` on the character
group `Â = (A →* kˣ)` whose `G / A`-variation is a coboundary `∂z`, together with the resulting
twisted group `TwistedGroup twist`, the explicit `k`-linear strong monoidal equivalence
`FDRep k G ≌ FDRep k (TwistedGroup twist)`, the transported symmetric braiding formula on weight
vectors, and the direct weight-space proof of second Frobenius–Schur indicator invariance
`ν₂(F(V)) = ν₂(V)`.

## Main declarations

* `FDRep.quotConjAction`, `FDRep.quotCharAction`: the left conjugation action of `G ⧸ A` on a
  normal abelian subgroup `A ◁ G` and its dual left action on `A →* kˣ`.
* `FDRep.IsocategoricalTwist`: normalized 2-cocycle `α : (A →* kˣ) → (A →* kˣ) → kˣ`,
  coboundary witness `z : (G ⧸ A) → (A →* kˣ) → kˣ`, and normalized 2-cocycle obstruction
  `b : (G ⧸ A) → (G ⧸ A) → A` satisfying `∂(z q) = q • α / α` and
  `φ (b p q) = z (p * q) φ * (z p φ * z q (p⁻¹ • φ))⁻¹`.
* `FDRep.IsocategoricalTwist.trivial`: canonical trivial twist on any normal abelian subgroup
  (together with a `[Nontrivial]` non-vacuity witness).
* `FDRep.twoCocycle_symm_inv`: `α φ φ⁻¹ = α φ⁻¹ φ` for every character `φ : A →* kˣ`.
* `FDRep.TwistedGroup`: the twisted group `G_b` with underlying type `G` and product
  `g *_b h = b(ḡ, h̄) * g * h`, with `Group`, `Fintype`, `Finite`, cardinality equality
  `Nat.card (TwistedGroup twist) = Nat.card G`, and `FDRep.twistedGroupMulEquivOfCoboundary`
  showing `TwistedGroup twist ≃* G` when `b` is a 2-coboundary.
* `FDRep.twistFunctor`, `FDRep.twistEquivalence`, `FDRep.areIsocategorical_twistedGroup`:
  explicit `k`-linear strong monoidal equivalence `FDRep k G ≌ FDRep k (TwistedGroup twist)` via
  `A`-weight projectors `Representation.charWeightProjector`.
* `FDRep.twist_transportedBraiding_apply_tmul`: on `A`-weight vectors `v ∈ V_φ`, `w ∈ W_ψ`,
  `(μ_{W,V}⁻¹ ∘ β_{F(V),F(W)} ∘ μ_{V,W})(v ⊗ w) = (α ψ φ * (α φ ψ)⁻¹) • (w ⊗ v)`.
* `FDRep.frobeniusSchurIndicator_two_twistObj`, `FDRep.frobeniusSchurIndicator_twistObj`: direct
  weight-space proof of `ν₂(F(V)) = ν₂(V)` over any algebraically closed field `k` with
  `NeZero (Nat.card A : k)` (and `FDRep.frobeniusSchurIndicator` when `|G|` is invertible).
-/

public section

open CategoryTheory MonoidalCategory BraidedCategory
open scoped TensorProduct

universe u v

namespace FDRep

section QuotientActions

variable {G : Type v} [Group G] (A : Subgroup G) [A.Normal] [IsMulCommutative A]

/-- Conjugation of `a : A` by a coset `q : G ⧸ A`, well-defined because `A` is normal and
abelian: `quotConjAction A (g : G ⧸ A) a = ⟨g * a * g⁻¹, ...⟩`. -/
def quotConjAction (q : G ⧸ A) : A →* A where
  toFun a :=
    Quotient.liftOn' q
      (fun g : G ↦ (⟨g * a.1 * g⁻¹, ‹A.Normal›.conj_mem a.1 a.2 g⟩ : A))
      (fun g₁ g₂ hrel ↦ by
        ext
        have hmem : g₁⁻¹ * g₂ ∈ A := QuotientGroup.leftRel_apply.mp hrel
        have hcomm := congrArg Subtype.val (mul_comm' (⟨g₁⁻¹ * g₂, hmem⟩ : A) a)
        change g₁⁻¹ * g₂ * a.1 = a.1 * (g₁⁻¹ * g₂) at hcomm
        have hmul : g₂ * a.1 = g₁ * a.1 * g₁⁻¹ * g₂ := by
          simpa [mul_assoc] using congrArg (g₁ * ·) hcomm
        calc g₁ * a.1 * g₁⁻¹ = (g₁ * a.1 * g₁⁻¹ * g₂) * g₂⁻¹ := by group
          _ = g₂ * a.1 * g₂⁻¹ := by rw [← hmul])
  map_one' := by
    induction q using QuotientGroup.induction_on with | H g =>
    ext; change g * (1 : G) * g⁻¹ = 1; simp
  map_mul' a b := by
    induction q using QuotientGroup.induction_on with | H g =>
    ext; change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group

@[simp] theorem quotConjAction_mk (g : G) (a : A) :
    (quotConjAction A (g : G ⧸ A) a : G) = g * a.1 * g⁻¹ := (rfl)

@[simp] theorem quotConjAction_one (a : A) : quotConjAction A 1 a = a := by
  ext; change (quotConjAction A ((1 : G) : G ⧸ A) a : G) = a.1; rw [quotConjAction_mk]; simp

@[simp] theorem quotConjAction_mul (p q : G ⧸ A) (a : A) :
    quotConjAction A (p * q) a = quotConjAction A p (quotConjAction A q a) := by
  induction p using QuotientGroup.induction_on with | H g =>
  induction q using QuotientGroup.induction_on with | H h =>
  ext; rw [← QuotientGroup.mk_mul, quotConjAction_mk, quotConjAction_mk, quotConjAction_mk]; group

@[simp] theorem quotConjAction_inv_apply (q : G ⧸ A) (a : A) :
    quotConjAction A q⁻¹ (quotConjAction A q a) = a := by
  rw [← quotConjAction_mul, inv_mul_cancel, quotConjAction_one]

@[simp] theorem quotConjAction_apply_inv (q : G ⧸ A) (a : A) :
    quotConjAction A q (quotConjAction A q⁻¹ a) = a := by
  rw [← quotConjAction_mul, mul_inv_cancel, quotConjAction_one]

/-- Dual left action of `G ⧸ A` on the character group `A →* kˣ`:
`(quotCharAction A q φ) a = φ (quotConjAction A q⁻¹ a)`. -/
def quotCharAction {k : Type u} [Field k] (q : G ⧸ A) (φ : A →* kˣ) : A →* kˣ :=
  φ.comp (quotConjAction A q⁻¹)

@[simp] theorem quotCharAction_apply {k : Type u} [Field k] (q : G ⧸ A) (φ : A →* kˣ) (a : A) :
    quotCharAction A q φ a = φ (quotConjAction A q⁻¹ a) := (rfl)

@[simp] theorem quotCharAction_one {k : Type u} [Field k] (φ : A →* kˣ) :
    quotCharAction A 1 φ = φ := by ext a; simp

@[simp] theorem quotCharAction_apply_one {k : Type u} [Field k] (q : G ⧸ A) :
    quotCharAction A q (1 : A →* kˣ) = 1 := by ext a; simp

@[simp] theorem quotCharAction_mul {k : Type u} [Field k] (p q : G ⧸ A) (φ : A →* kˣ) :
    quotCharAction A (p * q) φ = quotCharAction A p (quotCharAction A q φ) := by
  ext a; simp [mul_inv_rev]

@[simp] theorem quotCharAction_mul_char {k : Type u} [Field k] (q : G ⧸ A) (φ ψ : A →* kˣ) :
    quotCharAction A q (φ * ψ) = quotCharAction A q φ * quotCharAction A q ψ := by ext a; simp

@[simp] theorem quotCharAction_inv_char {k : Type u} [Field k] (q : G ⧸ A) (φ : A →* kˣ) :
    quotCharAction A q φ⁻¹ = (quotCharAction A q φ)⁻¹ := by ext a; simp

@[simp] theorem quotCharAction_inv_apply {k : Type u} [Field k] (q : G ⧸ A) (φ : A →* kˣ) :
    quotCharAction A q⁻¹ (quotCharAction A q φ) = φ := by
  rw [← quotCharAction_mul, inv_mul_cancel, quotCharAction_one]

@[simp] theorem quotCharAction_apply_inv {k : Type u} [Field k] (q : G ⧸ A) (φ : A →* kˣ) :
    quotCharAction A q (quotCharAction A q⁻¹ φ) = φ := by
  rw [← quotCharAction_mul, mul_inv_cancel, quotCharAction_one]

end QuotientActions

section TwistStructure

/-- An Etingof–Gelaki isocategorical twist for a normal abelian subgroup `A ◁ G` over a field `k`:
a normalized 2-cocycle `α` on `A →* kˣ`, a normalized coboundary witness `z` showing that the
`G ⧸ A`-action fixes `[α]` in `H²(Â, kˣ)`, and a normalized 2-cocycle `b : (G ⧸ A)² → A`
realizing the resulting obstruction `φ (b p q) = z (p * q) φ * (z p φ * z q (p⁻¹ • φ))⁻¹`. -/
structure IsocategoricalTwist (k : Type u) [Field k] (G : Type v) [Group G]
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] where
  /-- Normalized 2-cocycle on the character group `A →* kˣ`. -/
  α : (A →* kˣ) → (A →* kˣ) → kˣ
  /-- Coboundary witness `z : (G ⧸ A) → (A →* kˣ) → kˣ`. -/
  z : (G ⧸ A) → (A →* kˣ) → kˣ
  /-- Normalized 2-cocycle `b : (G ⧸ A) → (G ⧸ A) → A` defining the twisted group multiplication. -/
  b : (G ⧸ A) → (G ⧸ A) → A
  /-- 2-cocycle condition for `α`. -/
  α_cocycle : ∀ φ ψ θ : A →* kˣ, α φ ψ * α (φ * ψ) θ = α ψ θ * α φ (ψ * θ)
  /-- Left normalization `α 1 φ = 1`. -/
  α_one_left : ∀ φ : A →* kˣ, α 1 φ = 1
  /-- Right normalization `α φ 1 = 1`. -/
  α_one_right : ∀ φ : A →* kˣ, α φ 1 = 1
  /-- Normalization `z 1 φ = 1`. -/
  z_one_left : ∀ φ : A →* kˣ, z 1 φ = 1
  /-- Normalization `z q 1 = 1`. -/
  z_one_right : ∀ q : G ⧸ A, z q 1 = 1
  /-- Coboundary identity `∂(z q) = (q • α) / α`:
  `z q φ * z q ψ * (z q (φ * ψ))⁻¹ = α (q⁻¹ • φ) (q⁻¹ • ψ) * (α φ ψ)⁻¹`. -/
  z_coboundary : ∀ (q : G ⧸ A) (φ ψ : A →* kˣ),
    z q φ * z q ψ * (z q (φ * ψ))⁻¹ =
      α (quotCharAction A q⁻¹ φ) (quotCharAction A q⁻¹ ψ) * (α φ ψ)⁻¹
  /-- Obstruction identity linking `b` and `z`:
  `φ (b p q) = z (p * q) φ * (z p φ * z q (p⁻¹ • φ))⁻¹`. -/
  char_b : ∀ (p q : G ⧸ A) (φ : A →* kˣ),
    φ (b p q) = z (p * q) φ * (z p φ * z q (quotCharAction A p⁻¹ φ))⁻¹
  /-- Left normalization `b 1 q = 1`. -/
  b_one_left : ∀ q : G ⧸ A, b 1 q = 1
  /-- Right normalization `b p 1 = 1`. -/
  b_one_right : ∀ p : G ⧸ A, b p 1 = 1
  /-- 2-cocycle condition for `b` in `Z²(G ⧸ A, A)`. -/
  b_cocycle : ∀ p q r : G ⧸ A,
    b (p * q) r * b p q = b p (q * r) * quotConjAction A p (b q r)

/-- The trivial isocategorical twist (`α = 1`, `z = 1`, `b = 1`). -/
def IsocategoricalTwist.trivial (k : Type u) [Field k] (G : Type v) [Group G]
    (A : Subgroup G) [A.Normal] [IsMulCommutative A] : IsocategoricalTwist k G A where
  α _ _ := 1; z _ _ := 1; b _ _ := 1
  α_cocycle _ _ _ := by simp
  α_one_left _ := rfl; α_one_right _ := rfl
  z_one_left _ := rfl; z_one_right _ := rfl
  z_coboundary _ _ _ := by simp
  char_b _ _ _ := by simp
  b_one_left _ := rfl; b_one_right _ := rfl
  b_cocycle _ _ _ := by simp

variable {k : Type u} [Field k] {G : Type v} [Group G] {A : Subgroup G}
  [A.Normal] [IsMulCommutative A]

/-- Symmetry of a normalized 2-cocycle on inverse character pairs: `α φ φ⁻¹ = α φ⁻¹ φ`. -/
theorem twoCocycle_symm_inv (twist : IsocategoricalTwist k G A) (φ : A →* kˣ) :
    twist.α φ φ⁻¹ = twist.α φ⁻¹ φ := by
  have h1 : φ * φ⁻¹ = 1 := by ext a; simp
  have h2 : φ⁻¹ * φ = 1 := by ext a; simp
  have h := twist.α_cocycle φ φ⁻¹ φ
  rwa [h1, h2, twist.α_one_left, twist.α_one_right, mul_one, mul_one] at h

/-- Equivariance form of `z_coboundary` relating `(α (q • φ) (q • ψ))⁻¹` and `z q`. -/
theorem IsocategoricalTwist.inv_α_mul_inv_z (twist : IsocategoricalTwist k G A)
    (q : G ⧸ A) (φ ψ : A →* kˣ) :
    (twist.α (quotCharAction A q φ) (quotCharAction A q ψ))⁻¹ *
        ((twist.z q (quotCharAction A q φ))⁻¹ * (twist.z q (quotCharAction A q ψ))⁻¹) =
      (twist.α φ ψ)⁻¹ * (twist.z q (quotCharAction A q (φ * ψ)))⁻¹ := by
  have h := twist.z_coboundary q (quotCharAction A q φ) (quotCharAction A q ψ)
  rw [quotCharAction_inv_apply, quotCharAction_inv_apply, ← quotCharAction_mul_char] at h
  have h1 : twist.z q (quotCharAction A q φ) * twist.z q (quotCharAction A q ψ) *
        twist.α (quotCharAction A q φ) (quotCharAction A q ψ) =
      twist.α φ ψ * twist.z q (quotCharAction A q (φ * ψ)) := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using
      congrArg (· * twist.z q (quotCharAction A q (φ * ψ)) *
        twist.α (quotCharAction A q φ) (quotCharAction A q ψ)) h
  have h2 := congrArg (·⁻¹) h1
  simp only [mul_inv_rev] at h2
  simpa [mul_assoc, mul_comm, mul_left_comm] using h2

/-- Action-associativity form of `char_b` relating `z (p * q)` and `((p * q) • φ) (b p q)`. -/
theorem IsocategoricalTwist.inv_z_mul_char_b (twist : IsocategoricalTwist k G A)
    (p q : G ⧸ A) (φ : A →* kˣ) :
    (twist.z (p * q) (quotCharAction A (p * q) φ))⁻¹ *
        quotCharAction A (p * q) φ (twist.b p q) =
      (twist.z p (quotCharAction A (p * q) φ))⁻¹ * (twist.z q (quotCharAction A q φ))⁻¹ := by
  have h := twist.char_b p q (quotCharAction A (p * q) φ)
  rw [← quotCharAction_mul, inv_mul_cancel_left] at h
  rw [h, ← mul_assoc, inv_mul_cancel, one_mul, mul_inv_rev, mul_comm]

end TwistStructure

section TwistedGroup

variable {k : Type u} [Field k] {G : Type v} [Group G] {A : Subgroup G}
  [A.Normal] [IsMulCommutative A]

/-- The Etingof–Gelaki twisted group `G_b` associated to `twist : IsocategoricalTwist k G A`.
Its underlying type is `G`, with multiplication `g *_b h = b(ḡ, h̄) * g * h`. -/
structure TwistedGroup (twist : IsocategoricalTwist k G A) where
  /-- Underlying element of `G`. -/
  val : G

namespace TwistedGroup

variable {twist : IsocategoricalTwist k G A}

@[ext] theorem ext {x y : TwistedGroup twist} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Underlying bijection `TwistedGroup twist ≃ G`. -/
def equiv : TwistedGroup twist ≃ G where
  toFun := TwistedGroup.val; invFun := TwistedGroup.mk
  left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem equiv_apply (x : TwistedGroup twist) : equiv x = x.val := (rfl)

@[simp] theorem equiv_symm_apply (g : G) : (equiv (twist := twist)).symm g = ⟨g⟩ := (rfl)

/-- The twisted multiplication `x * y = ⟨(twist.b x̄ ȳ : G) * x.val * y.val⟩`. -/
instance : Mul (TwistedGroup twist) where
  mul x y := ⟨(twist.b (x.val : G ⧸ A) (y.val : G ⧸ A) : G) * x.val * y.val⟩

/-- Identity element `1 = ⟨1⟩` of `TwistedGroup twist`. -/
instance : One (TwistedGroup twist) where one := ⟨1⟩

/-- Inverse element in `TwistedGroup twist`: `⟨(twist.b ḡ⁻¹ ḡ : G)⁻¹ * g⁻¹⟩`. -/
instance : Inv (TwistedGroup twist) where
  inv x := ⟨((twist.b (x.val⁻¹ : G ⧸ A) (x.val : G ⧸ A) : A)⁻¹ : G) * x.val⁻¹⟩

@[simp] theorem mul_val (x y : TwistedGroup twist) :
    (x * y).val = (twist.b (x.val : G ⧸ A) (y.val : G ⧸ A) : G) * x.val * y.val := (rfl)

@[simp] theorem one_val : (1 : TwistedGroup twist).val = 1 := (rfl)

@[simp] theorem inv_val (x : TwistedGroup twist) :
    (x⁻¹).val = ((twist.b (x.val⁻¹ : G ⧸ A) (x.val : G ⧸ A) : A)⁻¹ : G) * x.val⁻¹ := (rfl)

omit [IsMulCommutative A] in
private theorem mk_quot_mul_subgroup (a : A) (g : G) :
    ((a.1 * g : G) : G ⧸ A) = (g : G ⧸ A) := by
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr a.2, one_mul]

private theorem mk_quot_mul (x y : TwistedGroup twist) :
    ((x * y).val : G ⧸ A) = (x.val : G ⧸ A) * (y.val : G ⧸ A) := by
  rw [mul_val, mul_assoc, mk_quot_mul_subgroup, QuotientGroup.mk_mul]

instance : Group (TwistedGroup twist) where
  mul_assoc x y z := by
    ext
    change (twist.b ((x * y).val : G ⧸ A) (z.val : G ⧸ A) : G) * (x * y).val * z.val =
      (twist.b (x.val : G ⧸ A) ((y * z).val : G ⧸ A) : G) * x.val * (y * z).val
    rw [mk_quot_mul, mk_quot_mul, mul_val, mul_val]
    have hcoc := congrArg Subtype.val
      (twist.b_cocycle (x.val : G ⧸ A) (y.val : G ⧸ A) (z.val : G ⧸ A))
    simp only [Subgroup.coe_mul, quotConjAction_mk] at hcoc
    have hlhs : (twist.b ((x.val : G ⧸ A) * (y.val : G ⧸ A)) (z.val : G ⧸ A) : G) *
          ((twist.b (x.val : G ⧸ A) (y.val : G ⧸ A) : G) * x.val * y.val) * z.val =
        ((twist.b ((x.val : G ⧸ A) * (y.val : G ⧸ A)) (z.val : G ⧸ A) : G) *
          (twist.b (x.val : G ⧸ A) (y.val : G ⧸ A) : G)) * x.val * y.val * z.val := by
      simp only [mul_assoc]
    rw [hlhs, hcoc]; group
  one_mul x := by ext; simp [mul_val, QuotientGroup.mk_one, twist.b_one_left]
  mul_one x := by ext; simp [mul_val, QuotientGroup.mk_one, twist.b_one_right]
  inv_mul_cancel x := by
    ext
    have hq : ((x⁻¹).val : G ⧸ A) = (x.val⁻¹ : G ⧸ A) := by
      change ((((twist.b (x.val⁻¹ : G ⧸ A) (x.val : G ⧸ A))⁻¹ : A).1 * x.val⁻¹ : G) : G ⧸ A) = _
      exact mk_quot_mul_subgroup _ _
    change (twist.b ((x⁻¹).val : G ⧸ A) (x.val : G ⧸ A) : G) * (x⁻¹).val * x.val = 1
    rw [hq, inv_val]; group

instance [Finite G] : Finite (TwistedGroup twist) := Finite.of_equiv G equiv.symm

instance [Fintype G] : Fintype (TwistedGroup twist) := Fintype.ofEquiv G equiv.symm

instance [DecidableEq G] : DecidableEq (TwistedGroup twist) := equiv.decidableEq

/-- `TwistedGroup twist` has the same cardinality as `G`. -/
@[simp] theorem natCard_eq (twist : IsocategoricalTwist k G A) :
    Nat.card (TwistedGroup twist) = Nat.card G := Nat.card_congr equiv

/-- The canonical inclusion `A →* TwistedGroup twist` is a group homomorphism, since `b 1 1 = 1`. -/
def ofSubgroup (twist : IsocategoricalTwist k G A) : A →* TwistedGroup twist where
  toFun a := ⟨a.1⟩
  map_one' := rfl
  map_mul' a b := by
    ext
    have ha : (a.1 : G ⧸ A) = 1 := (QuotientGroup.eq_one_iff _).mpr a.2
    have hb : (b.1 : G ⧸ A) = 1 := (QuotientGroup.eq_one_iff _).mpr b.2
    simp [mul_val, ha, hb, twist.b_one_left]

@[simp] theorem ofSubgroup_val (twist : IsocategoricalTwist k G A) (a : A) :
    (ofSubgroup twist a).val = a.1 := (rfl)

end TwistedGroup

/-- If the obstruction 2-cocycle `twist.b : (G ⧸ A)² → A` is a 2-coboundary
`b(p, q) = c(p * q)⁻¹ * c(p) * (p • c(q))` for some `c : G ⧸ A → A`, then
`TwistedGroup twist ≃* G` via `x ↦ c(x̄) * x.val`. -/
def twistedGroupMulEquivOfCoboundary (twist : IsocategoricalTwist k G A) (c : G ⧸ A → A)
    (hc : ∀ p q : G ⧸ A, twist.b p q = (c (p * q))⁻¹ * c p * quotConjAction A p (c q)) :
    TwistedGroup twist ≃* G where
  toFun x := (c (x.val : G ⧸ A) : G) * x.val
  invFun g := ⟨((c (g : G ⧸ A))⁻¹ : G) * g⟩
  left_inv x := by
    ext
    change (((c ((((c (x.val : G ⧸ A) : G) * x.val) : G) : G ⧸ A))⁻¹ : A) : G) *
        ((c (x.val : G ⧸ A) : G) * x.val) = x.val
    rw [TwistedGroup.mk_quot_mul_subgroup (c (x.val : G ⧸ A)) x.val, Subgroup.coe_inv]; group
  right_inv g := by
    change (c (((((c (g : G ⧸ A))⁻¹ : A) : G) * g : G) : G ⧸ A) : G) *
        ((((c (g : G ⧸ A))⁻¹ : A) : G) * g) = g
    rw [TwistedGroup.mk_quot_mul_subgroup (c (g : G ⧸ A))⁻¹ g, Subgroup.coe_inv]; group
  map_mul' x y := by
    have hcb := congrArg Subtype.val (hc (x.val : G ⧸ A) (y.val : G ⧸ A))
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, quotConjAction_mk] at hcb
    change (c ((x * y).val : G ⧸ A) : G) * (x * y).val =
      ((c (x.val : G ⧸ A) : G) * x.val) * ((c (y.val : G ⧸ A) : G) * y.val)
    rw [TwistedGroup.mk_quot_mul, TwistedGroup.mul_val, hcb]; group

end TwistedGroup

/-- Non-vacuity witness: the trivial twist on `Multiplicative (ZMod 2)` yields a nontrivial
twisted group isomorphic to `Multiplicative (ZMod 2)`. -/
theorem nontrivial_twistedGroup_trivial_zmodTwo (k : Type u) [Field k] :
    Nontrivial (TwistedGroup (IsocategoricalTwist.trivial k (Multiplicative (ZMod 2)) ⊤)) ∧
      Nonempty (TwistedGroup (IsocategoricalTwist.trivial k (Multiplicative (ZMod 2)) ⊤) ≃*
        Multiplicative (ZMod 2)) :=
  ⟨TwistedGroup.equiv.symm.injective.nontrivial,
    ⟨twistedGroupMulEquivOfCoboundary _ (fun _ ↦ 1)
      (fun _ _ ↦ by simp [IsocategoricalTwist.trivial])⟩⟩

section TwistEquivalence

variable {k : Type u} [Field k] {G : Type v} [Group G] {A : Subgroup G}

private theorem tensor_weight_apply {V W : FDRep k G} {φ ψ : A →* kˣ} {v : V} {w : W}
    (hv : ∀ a : A, V.ρ a.1 v = (φ a : k) • v) (hw : ∀ a : A, W.ρ a.1 w = (ψ a : k) • w)
    (a : A) :
    (V ⊗ W : FDRep k G).ρ a.1 (v ⊗ₜ[k] w) = ((φ * ψ) a : k) • (v ⊗ₜ[k] w) := by
  rw [FDRep.tensor_ρ, TensorProduct.map_tmul, hv a, hw a, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, MonoidHom.mul_apply,
    Units.val_mul, mul_comm]

private theorem weight_of_ρ_apply [A.Normal] [IsMulCommutative A] (V : FDRep k G) (g : G)
    {φ : A →* kˣ} {v : V} (hv : ∀ a : A, V.ρ a.1 v = (φ a : k) • v) (a : A) :
    V.ρ a.1 (V.ρ g v) = (quotCharAction A (g : G ⧸ A) φ a : k) • V.ρ g v := by
  let b : A := quotConjAction A (g : G ⧸ A)⁻¹ a
  have hconj : a.1 * g = g * b.1 := by
    have hb : b.1 = g⁻¹ * a.1 * g := by
      have h := quotConjAction_mk A g⁻¹ a; rw [inv_inv] at h; exact h
    rw [hb]; group
  calc V.ρ a.1 (V.ρ g v) = V.ρ (a.1 * g) v := by rw [map_mul, mul_apply_eq_comp]
    _ = V.ρ (g * b.1) v := by rw [hconj]
    _ = V.ρ g (V.ρ b.1 v) := by rw [map_mul, mul_apply_eq_comp]
    _ = (φ b : k) • V.ρ g v := by rw [hv b, map_smul]
    _ = (quotCharAction A (g : G ⧸ A) φ a : k) • V.ρ g v := rfl

private theorem tensorPowShiftIso_one_eq_conj_braiding {H : Type v} [Group H] (W : FDRep k H) :
    (TauCeti.tensorPowShiftIso W 1).hom =
      W ◁ (ρ_ W).hom ≫ (β_ W W).hom ≫ W ◁ (ρ_ W).inv := by
  rw [TauCeti.tensorPowShiftIso_hom, TauCeti.tensorPowSuccIso_succ_hom,
    TauCeti.tensorPowSuccIso_zero_hom, MonoidalCategory.whiskerLeft_comp]
  have hnat : (β_ W (W ⊗ 𝟙_ (FDRep k H))).hom ≫ (ρ_ W).hom ▷ W =
      W ◁ (ρ_ W).hom ≫ (β_ W W).hom :=
    (BraidedCategory.braiding_naturality_right W (ρ_ W).hom).symm
  rw [← Category.assoc ((α_ _ _ _).hom), triangle W W, ← Category.assoc, hnat, Category.assoc]

variable [Fintype A]

/-- The `A`-character weight projector `P_φ` on `V : FDRep k G` (via restriction to `A`). -/
noncomputable def weightProj (V : FDRep k G) (φ : A →* kˣ) : Module.End k V :=
  Representation.charWeightProjector (V.ρ.comp A.subtype) φ

private theorem weightProj_apply_weight (V : FDRep k G) (φ : A →* kˣ) (v : V) (a : A) :
    V.ρ a.1 (weightProj V φ v) = (φ a : k) • weightProj V φ v :=
  congrArg (fun l : Module.End k V ↦ l v)
    (Representation.comp_charWeightProjector (V.ρ.comp A.subtype) φ a)

private theorem hom_comp_weightProj {V W : FDRep k G} (f : V ⟶ W) (φ : A →* kˣ) :
    f.hom.hom.hom ∘ₗ weightProj V φ = weightProj W φ ∘ₗ f.hom.hom.hom := by
  ext v
  simp only [LinearMap.comp_apply, weightProj, Representation.charWeightProjector_apply,
    MonoidHom.comp_apply, Subgroup.coe_subtype, map_smul, map_sum]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
  exact congrArg (fun l : V →ₗ[k] W ↦ l v) (FDRep.hom_hom_hom_comm f a.1)

private theorem weightProj_apply_eq_self [NeZero (Nat.card A : k)] (V : FDRep k G)
    {φ : A →* kˣ} {v : V} (hv : ∀ a : A, V.ρ a.1 v = (φ a : k) • v) :
    weightProj V φ v = v := by
  rw [weightProj, Representation.charWeightProjector_apply]
  simp_rw [MonoidHom.comp_apply, Subgroup.coe_subtype, hv, smul_smul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul]
  have hA0 : (Fintype.card A : k) ≠ 0 := by
    rw [← Nat.card_eq_fintype_card]; exact NeZero.ne (Nat.card A : k)
  rw [inv_mul_cancel₀ hA0, one_smul]

private theorem weightProj_apply_eq_zero_of_ne [NeZero (Nat.card A : k)] (V : FDRep k G)
    {φ ψ : A →* kˣ} (hne : ψ ≠ φ) {v : V} (hv : ∀ a : A, V.ρ a.1 v = (φ a : k) • v) :
    weightProj V ψ v = 0 := by
  have h0 : weightProj V ψ (weightProj V φ v) = 0 := by
    unfold weightProj
    simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
      congrArg (fun f : Module.End k V ↦ f v)
        (Representation.charWeightProjector_comp_of_ne (V.ρ.comp A.subtype) hne)
  rwa [weightProj_apply_eq_self V hv] at h0

private theorem weightProj_tensor_map_eq_zero [NeZero (Nat.card A : k)] (V W : FDRep k G)
    {φ ψ θ : A →* kˣ} (hne : θ ≠ φ * ψ) :
    weightProj (V ⊗ W : FDRep k G) θ ∘ₗ
        TensorProduct.map (weightProj V φ) (weightProj W ψ) = 0 := by
  apply TensorProduct.ext'; intro v w
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  exact weightProj_apply_eq_zero_of_ne (V ⊗ W : FDRep k G) hne
    (tensor_weight_apply (weightProj_apply_weight V φ v) (weightProj_apply_weight W ψ w))

private theorem weightSum_apply_tmul [NeZero (Nat.card A : k)]
    (c : (A →* kˣ) → (A →* kˣ) → k) (V W : FDRep k G)
    {φ ψ : A →* kˣ} {v : V} {w : W}
    (hv : ∀ a : A, V.ρ a.1 v = (φ a : k) • v) (hw : ∀ a : A, W.ρ a.1 w = (ψ a : k) • w) :
    (∑ φ' : A →* kˣ, ∑ ψ' : A →* kˣ,
        c φ' ψ' • TensorProduct.map (weightProj V φ') (weightProj W ψ')) (v ⊗ₜ[k] w) =
      c φ ψ • (v ⊗ₜ[k] w) := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.map_tmul]
  rw [Finset.sum_eq_single φ]
  · rw [Finset.sum_eq_single ψ]
    · rw [weightProj_apply_eq_self V hv, weightProj_apply_eq_self W hw]
    · intro ψ' _ hne
      rw [weightProj_apply_eq_zero_of_ne W hne hw, TensorProduct.tmul_zero, smul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro φ' _ hne
    refine Finset.sum_eq_zero fun ψ' _ ↦ ?_
    rw [weightProj_apply_eq_zero_of_ne V hne hv, TensorProduct.zero_tmul, smul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private theorem ρ_mul_weightProj [A.Normal] [IsMulCommutative A] (V : FDRep k G)
    (g : G) (φ : A →* kˣ) :
    V.ρ g * weightProj V φ = weightProj V (quotCharAction A (g : G ⧸ A) φ) * V.ρ g := by
  ext v
  simp only [mul_apply_eq_comp, weightProj, Representation.charWeightProjector_apply,
    MonoidHom.comp_apply, Subgroup.coe_subtype, map_smul, map_sum]
  congr 1
  let e : A ≃ A :=
    { toFun := quotConjAction A (g : G ⧸ A)
      invFun := quotConjAction A (g : G ⧸ A)⁻¹
      left_inv := quotConjAction_inv_apply A (g : G ⧸ A)
      right_inv := quotConjAction_apply_inv A (g : G ⧸ A) }
  refine Fintype.sum_equiv e _ _ fun a ↦ ?_
  have hga : V.ρ g (V.ρ a.1 v) = V.ρ (e a).1 (V.ρ g v) := by
    have he : (e a).1 = g * a.1 * g⁻¹ := quotConjAction_mk A g a
    rw [he, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]; simp [mul_assoc]
  have hchar : quotCharAction A (g : G ⧸ A) φ (e a) = φ a := by simp [e]
  rw [hchar, hga]

/-- The monoidal constraint `f_{V,W} : F(V) ⊗ F(W) ⟶ F(V ⊗ W)` acting on `V_φ ⊗ W_ψ` by
multiplication with `(α φ ψ)⁻¹`. -/
noncomputable def twistTensorHom [A.Normal] [IsMulCommutative A]
    (twist : IsocategoricalTwist k G A) (V W : FDRep k G) :
    (V.V ⊗ W.V : FGModuleCat k) ⟶ (V.V ⊗ W.V : FGModuleCat k) :=
  FGModuleCat.ofHom <|
    ∑ φ : A →* kˣ, ∑ ψ : A →* kˣ,
      (((twist.α φ ψ)⁻¹ : kˣ) : k) • TensorProduct.map (weightProj V φ) (weightProj W ψ)

/-- The inverse monoidal constraint acting on `V_φ ⊗ W_ψ` by multiplication with `α φ ψ`. -/
noncomputable def twistTensorInv [A.Normal] [IsMulCommutative A]
    (twist : IsocategoricalTwist k G A) (V W : FDRep k G) :
    (V.V ⊗ W.V : FGModuleCat k) ⟶ (V.V ⊗ W.V : FGModuleCat k) :=
  FGModuleCat.ofHom <|
    ∑ φ : A →* kˣ, ∑ ψ : A →* kˣ,
      ((twist.α φ ψ : kˣ) : k) • TensorProduct.map (weightProj V φ) (weightProj W ψ)

private theorem twistTensorHom_apply_tmul [A.Normal] [IsMulCommutative A]
    [NeZero (Nat.card A : k)] (twist : IsocategoricalTwist k G A)
    (V W : FDRep k G) {φ ψ : A →* kˣ} {v : V} {w : W}
    (hv : ∀ a : A, V.ρ a.1 v = (φ a : k) • v) (hw : ∀ a : A, W.ρ a.1 w = (ψ a : k) • w) :
    (twistTensorHom twist V W).hom.hom (v ⊗ₜ[k] w) = (((twist.α φ ψ)⁻¹ : kˣ) : k) • (v ⊗ₜ[k] w) :=
  weightSum_apply_tmul (fun φ' ψ' ↦ (((twist.α φ' ψ')⁻¹ : kˣ) : k)) V W hv hw

private theorem twistTensorInv_apply_tmul [A.Normal] [IsMulCommutative A]
    [NeZero (Nat.card A : k)] (twist : IsocategoricalTwist k G A)
    (V W : FDRep k G) {φ ψ : A →* kˣ} {v : V} {w : W}
    (hv : ∀ a : A, V.ρ a.1 v = (φ a : k) • v) (hw : ∀ a : A, W.ρ a.1 w = (ψ a : k) • w) :
    (twistTensorInv twist V W).hom.hom (v ⊗ₜ[k] w) = ((twist.α φ ψ : kˣ) : k) • (v ⊗ₜ[k] w) :=
  weightSum_apply_tmul (fun φ' ψ' ↦ ((twist.α φ' ψ' : kˣ) : k)) V W hv hw

variable [IsAlgClosed k] [IsMulCommutative A] [NeZero (Nat.card A : k)]

@[instance_reducible]
private def commGroupOfSubgroup : CommGroup A :=
  { (inferInstance : Group A) with mul_comm := mul_comm' }

private theorem sum_charWeightProjector_subgroup {M : Type u} [AddCommGroup M] [Module k M]
    (σ : Representation k A M) :
    ∑ φ : A →* kˣ, Representation.charWeightProjector σ φ = 1 := by
  let _ : CommGroup A := commGroupOfSubgroup
  have hexp_dvd : Monoid.exponent A ∣ Nat.card A := by
    rw [Nat.card_eq_fintype_card]; exact Group.exponent_dvd_card
  have hexp_ne : ((Monoid.exponent A : ℕ) : k) ≠ 0 := fun h0 ↦ by
    rcases hexp_dvd with ⟨m, hm⟩
    exact NeZero.ne (Nat.card A : k) (by rw [hm, Nat.cast_mul, h0, zero_mul])
  have : NeZero ((Monoid.exponent A : ℕ) : k) := ⟨hexp_ne⟩
  have : HasEnoughRootsOfUnity k (Monoid.exponent A) :=
    IsSepClosed.hasEnoughRootsOfUnity k (Monoid.exponent A)
  exact Representation.sum_charWeightProjector_of_hasEnoughRootsOfUnity σ

private theorem sum_weightProj (V : FDRep k G) :
    ∑ φ : A →* kˣ, weightProj V φ = 1 :=
  sum_charWeightProjector_subgroup (V.ρ.comp A.subtype)

private theorem sum_weightProj_apply (V : FDRep k G) (v : V) :
    ∑ φ : A →* kˣ, weightProj V φ v = v := by
  simpa only [LinearMap.sum_apply, one_apply_eq_self] using
    congrArg (fun f : Module.End k V ↦ f v) (sum_weightProj (A := A) V)

variable [A.Normal]

/-- The twisted representation of `TwistedGroup twist` on the same underlying vector space `V`:
on the `A`-weight space `V_φ`, an element `g : TwistedGroup twist` acts by
`g ·_b v = (z ḡ (ḡ • φ))⁻¹ • (g • v)`. -/
noncomputable def twistRep (twist : IsocategoricalTwist k G A) (V : FDRep k G) :
    Representation k (TwistedGroup twist) V where
  toFun g :=
    ∑ φ : A →* kˣ,
      (((twist.z (g.val : G ⧸ A) (quotCharAction A (g.val : G ⧸ A) φ))⁻¹ : kˣ) : k) •
        (V.ρ g.val * weightProj V φ)
  map_one' := by
    simp only [TwistedGroup.one_val, QuotientGroup.mk_one, twist.z_one_left, inv_one,
      Units.val_one, one_smul, map_one, one_mul, sum_weightProj (A := A)]
  map_mul' g h := by
    have hq := TwistedGroup.mk_quot_mul g h
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [Finset.sum_eq_single (quotCharAction A (h.val : G ⧸ A) φ)]
    · rw [← quotCharAction_mul, mul_assoc (V.ρ g.val), ρ_mul_weightProj V h.val φ,
        ← mul_assoc (weightProj V _),
        show weightProj V _ * weightProj V _ = weightProj V _ from
          Representation.charWeightProjector_comp_self _ _,
        ← ρ_mul_weightProj V h.val φ, ← mul_assoc, ← map_mul, hq]
      have hcomm : V.ρ (g.val * h.val) * weightProj V φ =
          weightProj V (quotCharAction A ((g.val : G ⧸ A) * (h.val : G ⧸ A)) φ) *
            V.ρ (g.val * h.val) := by
        simpa [QuotientGroup.mk_mul] using ρ_mul_weightProj V (g.val * h.val) φ
      have hsub : V.ρ (twist.b (g.val : G ⧸ A) (h.val : G ⧸ A)).1 *
            weightProj V (quotCharAction A ((g.val : G ⧸ A) * (h.val : G ⧸ A)) φ) =
          ((quotCharAction A ((g.val : G ⧸ A) * (h.val : G ⧸ A)) φ
              (twist.b (g.val : G ⧸ A) (h.val : G ⧸ A)) : kˣ) : k) •
            weightProj V (quotCharAction A ((g.val : G ⧸ A) * (h.val : G ⧸ A)) φ) :=
        Representation.comp_charWeightProjector (V.ρ.comp A.subtype) _ _
      rw [TwistedGroup.mul_val, mul_assoc (twist.b _ _ : G), map_mul, mul_assoc, hcomm,
        ← mul_assoc, hsub, smul_mul_assoc, ← hcomm, smul_smul]
      congr 1
      simpa only [Units.val_mul] using
        congrArg Units.val (twist.inv_z_mul_char_b (g.val : G ⧸ A) (h.val : G ⧸ A) φ)
    · intro ψ _ hne
      rw [mul_assoc (V.ρ g.val), ρ_mul_weightProj V h.val φ, ← mul_assoc (weightProj V ψ),
        show weightProj V ψ * weightProj V _ = 0 from
          Representation.charWeightProjector_comp_of_ne _ hne,
        zero_mul, mul_zero, smul_zero]
    · intro habs; exact (habs (Finset.mem_univ _)).elim

/-- On an `A`-weight vector `v ∈ V_φ`, `twistRep twist V g v = (z ḡ (ḡ • φ))⁻¹ • V.ρ g.val v`. -/
theorem twistRep_apply_of_weight (twist : IsocategoricalTwist k G A) (V : FDRep k G)
    (g : TwistedGroup twist) {φ : A →* kˣ} {v : V}
    (hv : ∀ a : A, V.ρ a.1 v = (φ a : k) • v) :
    twistRep twist V g v =
      (((twist.z (g.val : G ⧸ A) (quotCharAction A (g.val : G ⧸ A) φ))⁻¹ : kˣ) : k) •
        V.ρ g.val v := by
  change (∑ ψ : A →* kˣ,
      (((twist.z (g.val : G ⧸ A) (quotCharAction A (g.val : G ⧸ A) ψ))⁻¹ : kˣ) : k) •
        (V.ρ g.val * weightProj V ψ)) v = _
  rw [LinearMap.sum_apply, Finset.sum_eq_single φ]
  · simp only [LinearMap.smul_apply, mul_apply_eq_comp, weightProj_apply_eq_self V hv]
  · intro ψ _ hne
    simp only [LinearMap.smul_apply, mul_apply_eq_comp,
      weightProj_apply_eq_zero_of_ne V hne hv, map_zero, smul_zero]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

/-- The twisted representation agrees with the original representation on `A`. -/
theorem twistRep_ofSubgroup (twist : IsocategoricalTwist k G A) (V : FDRep k G) (a : A) :
    twistRep twist V (TwistedGroup.ofSubgroup twist a) = V.ρ a.1 := by
  have ha : (a.1 : G ⧸ A) = 1 := (QuotientGroup.eq_one_iff _).mpr a.2
  change ∑ φ : A →* kˣ,
      (((twist.z (a.1 : G ⧸ A) (quotCharAction A (a.1 : G ⧸ A) φ))⁻¹ : kˣ) : k) •
        (V.ρ a.1 * weightProj V φ) = V.ρ a.1
  simp_rw [ha, twist.z_one_left, inv_one, Units.val_one, one_smul]
  rw [← Finset.mul_sum, sum_weightProj (A := A), mul_one]

/-- The Etingof–Gelaki twist functor `FDRep k G ⥤ FDRep k (TwistedGroup twist)`. It keeps the
underlying vector space and morphisms unchanged, twisting the group action via `twistRep`. -/
@[expose]
noncomputable def twistFunctor (twist : IsocategoricalTwist k G A) :
    FDRep k G ⥤ FDRep k (TwistedGroup twist) where
  obj V := FDRep.of (twistRep twist V)
  map {V W} f :=
    { hom := f.hom
      comm := fun g ↦ by
        apply FGModuleCat.hom_ext; ext v
        change f.hom.hom.hom ((twistRep twist V g) v) = (twistRep twist W g) (f.hom.hom.hom v)
        simp only [twistRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.sum_apply,
          LinearMap.smul_apply, mul_apply_eq_comp, map_sum, map_smul]
        refine Finset.sum_congr rfl fun φ _ ↦ congrArg _ ?_
        have h1 := congrArg (fun l : V →ₗ[k] W ↦ l v) (hom_comp_weightProj f φ)
        have h2 := congrArg (fun l : V →ₗ[k] W ↦ l (weightProj V φ v))
          (FDRep.hom_hom_hom_comm f g.val)
        simp only [LinearMap.comp_apply] at h1 h2; rw [h2, h1] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The twist functor is additive. -/
instance instAdditiveTwistFunctor (twist : IsocategoricalTwist k G A) :
    (twistFunctor twist).Additive where map_add := rfl

/-- The twist functor is `k`-linear. -/
instance instLinearTwistFunctor (twist : IsocategoricalTwist k G A) :
    (twistFunctor twist).Linear k where map_smul _ _ := rfl

private theorem twistTensorHom_comp_inv (twist : IsocategoricalTwist k G A) (V W : FDRep k G) :
    twistTensorHom twist V W ≫ twistTensorInv twist V W = 𝟙 _ := by
  apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro v w
  rw [← sum_weightProj_apply (A := A) V v, ← sum_weightProj_apply (A := A) W w,
    TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum, map_sum, FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_id,
    LinearMap.comp_apply, LinearMap.id_apply]
  refine Finset.sum_congr rfl fun φ _ ↦ Finset.sum_congr rfl fun ψ _ ↦ ?_
  rw [twistTensorHom_apply_tmul twist V W (weightProj_apply_weight V φ v)
      (weightProj_apply_weight W ψ w), map_smul,
    twistTensorInv_apply_tmul twist V W (weightProj_apply_weight V φ v)
      (weightProj_apply_weight W ψ w), smul_smul, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_smul]

private theorem twistTensorInv_comp_hom (twist : IsocategoricalTwist k G A) (V W : FDRep k G) :
    twistTensorInv twist V W ≫ twistTensorHom twist V W = 𝟙 _ := by
  apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro v w
  rw [← sum_weightProj_apply (A := A) V v, ← sum_weightProj_apply (A := A) W w,
    TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum, map_sum, FGModuleCat.hom_hom_comp, FGModuleCat.hom_hom_id,
    LinearMap.comp_apply, LinearMap.id_apply]
  refine Finset.sum_congr rfl fun φ _ ↦ Finset.sum_congr rfl fun ψ _ ↦ ?_
  rw [twistTensorInv_apply_tmul twist V W (weightProj_apply_weight V φ v)
      (weightProj_apply_weight W ψ w), map_smul,
    twistTensorHom_apply_tmul twist V W (weightProj_apply_weight V φ v)
      (weightProj_apply_weight W ψ w), smul_smul, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, one_smul]

private theorem twistTensorHom_comm (twist : IsocategoricalTwist k G A) (V W : FDRep k G)
    (g : TwistedGroup twist) :
    (twistTensorHom twist V W).hom.hom ∘ₗ
        (((twistFunctor twist).obj V ⊗ (twistFunctor twist).obj W :
            FDRep k (TwistedGroup twist)).ρ g) =
      (((twistFunctor twist).obj (V ⊗ W : FDRep k G)).ρ g) ∘ₗ
        (twistTensorHom twist V W).hom.hom := by
  apply TensorProduct.ext'; intro v w
  let v' : V := v; let w' : W := w
  change (twistTensorHom twist V W).hom.hom (twistRep twist V g v' ⊗ₜ[k] twistRep twist W g w') =
    twistRep twist (V ⊗ W : FDRep k G) g ((twistTensorHom twist V W).hom.hom (v' ⊗ₜ[k] w'))
  rw [← sum_weightProj_apply (A := A) V v', ← sum_weightProj_apply (A := A) W w']
  simp only [map_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun ψ _ ↦ Finset.sum_congr rfl fun φ _ ↦ ?_
  have hv := weightProj_apply_weight V φ v'
  have hw := weightProj_apply_weight W ψ w'
  rw [twistRep_apply_of_weight twist V g hv, twistRep_apply_of_weight twist W g hw,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
    map_smul, twistTensorHom_apply_tmul twist V W (weight_of_ρ_apply V g.val hv)
      (weight_of_ρ_apply W g.val hw), smul_smul,
    twistTensorHom_apply_tmul twist V W hv hw, map_smul,
    twistRep_apply_of_weight twist (V ⊗ W : FDRep k G) g (tensor_weight_apply hv hw), smul_smul,
    FDRep.tensor_ρ, TensorProduct.map_tmul]
  congr 1
  have hcob := congrArg Units.val (twist.inv_α_mul_inv_z (g.val : G ⧸ A) φ ψ)
  simpa only [Units.val_mul, mul_assoc, mul_comm, mul_left_comm] using hcob

/-- The tensorator isomorphism `F(V) ⊗ F(W) ≅ F(V ⊗ W)` for `twistFunctor twist`. -/
noncomputable def twistμIso (twist : IsocategoricalTwist k G A) (V W : FDRep k G) :
    (twistFunctor twist).obj V ⊗ (twistFunctor twist).obj W ≅
      (twistFunctor twist).obj (V ⊗ W) :=
  Action.mkIso
    { hom := twistTensorHom twist V W
      inv := twistTensorInv twist V W
      hom_inv_id := twistTensorHom_comp_inv twist V W
      inv_hom_id := twistTensorInv_comp_hom twist V W }
    (fun g ↦ by apply FGModuleCat.hom_ext; exact twistTensorHom_comm twist V W g)

@[simp] theorem twistμIso_hom_hom (twist : IsocategoricalTwist k G A) (V W : FDRep k G) :
    (twistμIso twist V W).hom.hom = twistTensorHom twist V W := (rfl)

@[simp] theorem twistμIso_inv_hom (twist : IsocategoricalTwist k G A) (V W : FDRep k G) :
    (twistμIso twist V W).inv.hom = twistTensorInv twist V W := (rfl)

/-- The unit isomorphism `𝟙_ ≅ F(𝟙_)` for `twistFunctor twist`. -/
noncomputable def twistεIso (twist : IsocategoricalTwist k G A) :
    𝟙_ (FDRep k (TwistedGroup twist)) ≅ (twistFunctor twist).obj (𝟙_ (FDRep k G)) :=
  Action.mkIso (Iso.refl _) fun g ↦ by
    apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
    change x = twistRep twist (𝟙_ (FDRep k G)) g x
    have htriv : ∀ a : A, (𝟙_ (FDRep k G)).ρ a.1 x = ((1 : A →* kˣ) a : k) • x := fun _ ↦ by
      rw [FDRep.tensorUnit_ρ]; simp
    rw [twistRep_apply_of_weight twist (𝟙_ (FDRep k G)) g htriv, quotCharAction_apply_one,
      twist.z_one_right, inv_one, Units.val_one, one_smul, FDRep.tensorUnit_ρ, LinearMap.id_apply]

@[simp] theorem twistεIso_hom_hom (twist : IsocategoricalTwist k G A) :
    (twistεIso twist).hom.hom = 𝟙 _ := (rfl)

omit [IsAlgClosed k] in
private theorem fgModule_associator_hom_hom (M N P : FGModuleCat.{u} k) :
    (α_ M N P).hom.hom.hom = (TensorProduct.assoc k M.obj N.obj P.obj).toLinearMap :=
  ModuleCat.hom_hom_associator

omit [IsAlgClosed k] in
private theorem fgModule_leftUnitor_hom_hom (M : FGModuleCat.{u} k) :
    (λ_ M).hom.hom.hom = (TensorProduct.lid k M.obj).toLinearMap :=
  ModuleCat.hom_hom_leftUnitor

omit [IsAlgClosed k] in
private theorem fgModule_rightUnitor_hom_hom (M : FGModuleCat.{u} k) :
    (ρ_ M).hom.hom.hom = (TensorProduct.rid k M.obj).toLinearMap :=
  ModuleCat.hom_hom_rightUnitor

private theorem twistFunctor_map_hom (twist : IsocategoricalTwist k G A) {X Y : FDRep k G}
    (f : X ⟶ Y) : ((twistFunctor twist).map f).hom = f.hom :=
  rfl

private theorem twistμIso_hom_natural_left (twist : IsocategoricalTwist k G A)
    {X Y : FDRep k G} (f : X ⟶ Y) (Z : FDRep k G) :
    ((twistFunctor twist).map f ▷ (twistFunctor twist).obj Z) ≫ (twistμIso twist Y Z).hom =
      (twistμIso twist X Z).hom ≫ (twistFunctor twist).map (f ▷ Z) := by
  apply Action.hom_ext; apply FGModuleCat.hom_ext
  simp only [Action.comp_hom, Action.whiskerRight_hom, twistFunctor_map_hom, twistμIso_hom_hom]
  apply TensorProduct.ext'; intro v w
  let v' : X := v; let w' : Z := w
  change (twistTensorHom twist Y Z).hom.hom
      (LinearMap.rTensor Z.V.obj f.hom.hom.hom (v' ⊗ₜ[k] w')) =
    LinearMap.rTensor Z.V.obj f.hom.hom.hom ((twistTensorHom twist X Z).hom.hom (v' ⊗ₜ[k] w'))
  rw [LinearMap.rTensor_tmul, ← sum_weightProj_apply (A := A) X v',
    ← sum_weightProj_apply (A := A) Z w']
  simp only [map_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun ψ _ ↦ Finset.sum_congr rfl fun φ _ ↦ ?_
  have hv := weightProj_apply_weight X φ v'; have hw := weightProj_apply_weight Z ψ w'
  have hfv : ∀ a : A, Y.ρ a.1 (f.hom.hom.hom (weightProj X φ v')) =
      (φ a : k) • f.hom.hom.hom (weightProj X φ v') := fun a ↦ by
    have h := congrArg (fun l : X →ₗ[k] Y ↦ l (weightProj X φ v')) (FDRep.hom_hom_hom_comm f a.1)
    simp only [LinearMap.comp_apply] at h; rw [← h, hv a, map_smul]
  rw [twistTensorHom_apply_tmul twist Y Z hfv hw, twistTensorHom_apply_tmul twist X Z hv hw,
    map_smul, LinearMap.rTensor_tmul]

private theorem twistμIso_hom_natural_right (twist : IsocategoricalTwist k G A)
    {X Y : FDRep k G} (Z : FDRep k G) (f : X ⟶ Y) :
    ((twistFunctor twist).obj Z ◁ (twistFunctor twist).map f) ≫ (twistμIso twist Z Y).hom =
      (twistμIso twist Z X).hom ≫ (twistFunctor twist).map (Z ◁ f) := by
  apply Action.hom_ext; apply FGModuleCat.hom_ext
  simp only [Action.comp_hom, Action.whiskerLeft_hom, twistFunctor_map_hom, twistμIso_hom_hom]
  apply TensorProduct.ext'; intro v w
  let v' : Z := v; let w' : X := w
  change (twistTensorHom twist Z Y).hom.hom
      (LinearMap.lTensor Z.V.obj f.hom.hom.hom (v' ⊗ₜ[k] w')) =
    LinearMap.lTensor Z.V.obj f.hom.hom.hom ((twistTensorHom twist Z X).hom.hom (v' ⊗ₜ[k] w'))
  rw [LinearMap.lTensor_tmul, ← sum_weightProj_apply (A := A) Z v',
    ← sum_weightProj_apply (A := A) X w']
  simp only [map_sum, TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun ψ _ ↦ Finset.sum_congr rfl fun φ _ ↦ ?_
  have hv := weightProj_apply_weight Z φ v'; have hw := weightProj_apply_weight X ψ w'
  have hfw : ∀ a : A, Y.ρ a.1 (f.hom.hom.hom (weightProj X ψ w')) =
      (ψ a : k) • f.hom.hom.hom (weightProj X ψ w') := fun a ↦ by
    have h := congrArg (fun l : X →ₗ[k] Y ↦ l (weightProj X ψ w')) (FDRep.hom_hom_hom_comm f a.1)
    simp only [LinearMap.comp_apply] at h; rw [← h, hw a, map_smul]
  rw [twistTensorHom_apply_tmul twist Z Y hv hfw, twistTensorHom_apply_tmul twist Z X hv hw,
    map_smul, LinearMap.lTensor_tmul]

private theorem twistμIso_associativity (twist : IsocategoricalTwist k G A)
    (X Y Z : FDRep k G) :
    ((twistμIso twist X Y).hom ▷ (twistFunctor twist).obj Z) ≫
        (twistμIso twist (X ⊗ Y) Z).hom ≫ (twistFunctor twist).map (α_ X Y Z).hom =
      (α_ ((twistFunctor twist).obj X) ((twistFunctor twist).obj Y)
          ((twistFunctor twist).obj Z)).hom ≫
        ((twistFunctor twist).obj X ◁ (twistμIso twist Y Z).hom) ≫
          (twistμIso twist X (Y ⊗ Z)).hom := by
  apply Action.hom_ext; apply FGModuleCat.hom_ext
  simp only [Action.comp_hom, Action.whiskerRight_hom, Action.whiskerLeft_hom,
    Action.associator_hom_hom, twistFunctor_map_hom, twistμIso_hom_hom,
    FGModuleCat.hom_hom_comp, fgModule_associator_hom_hom]
  apply TensorProduct.ext'; intro xy z
  refine xy.inductionOn (fun x y ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ by
    rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂])
  let x' : X := x; let y' : Y := y; let z' : Z := z
  change (TensorProduct.assoc k X Y Z)
      ((twistTensorHom twist (X ⊗ Y : FDRep k G) Z).hom.hom
        (LinearMap.rTensor Z.V.obj (twistTensorHom twist X Y).hom.hom ((x' ⊗ₜ[k] y') ⊗ₜ[k] z'))) =
    (twistTensorHom twist X (Y ⊗ Z : FDRep k G)).hom.hom
      (LinearMap.lTensor X.V.obj (twistTensorHom twist Y Z).hom.hom
        ((TensorProduct.assoc k X Y Z) ((x' ⊗ₜ[k] y') ⊗ₜ[k] z')))
  rw [LinearMap.rTensor_tmul, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
    ← sum_weightProj_apply (A := A) X x', ← sum_weightProj_apply (A := A) Y y',
    ← sum_weightProj_apply (A := A) Z z']
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ Finset.sum_congr rfl fun ψ _ ↦
    Finset.sum_congr rfl fun φ _ ↦ ?_
  have hx := weightProj_apply_weight X φ x'
  have hy := weightProj_apply_weight Y ψ y'
  have hz := weightProj_apply_weight Z θ z'
  rw [twistTensorHom_apply_tmul twist X Y hx hy, ← TensorProduct.smul_tmul', map_smul,
    twistTensorHom_apply_tmul twist (X ⊗ Y : FDRep k G) Z (tensor_weight_apply hx hy) hz,
    map_smul, map_smul, TensorProduct.assoc_tmul,
    twistTensorHom_apply_tmul twist Y Z hy hz, TensorProduct.tmul_smul, map_smul,
    twistTensorHom_apply_tmul twist X (Y ⊗ Z : FDRep k G) hx (tensor_weight_apply hy hz),
    smul_smul, smul_smul]
  congr 1
  have hcoc := congrArg (fun u : kˣ ↦ (u⁻¹ : kˣ).val) (twist.α_cocycle φ ψ θ)
  simp only [mul_inv_rev, Units.val_mul] at hcoc
  simpa only [mul_comm] using hcoc

private theorem twistμIso_left_unitality (twist : IsocategoricalTwist k G A)
    (X : FDRep k G) :
    (λ_ ((twistFunctor twist).obj X)).hom =
      ((twistεIso twist).hom ▷ (twistFunctor twist).obj X) ≫
        (twistμIso twist (𝟙_ (FDRep k G)) X).hom ≫ (twistFunctor twist).map (λ_ X).hom := by
  apply Action.hom_ext; apply FGModuleCat.hom_ext
  simp only [Action.comp_hom, Action.whiskerRight_hom, Action.leftUnitor_hom_hom,
    twistFunctor_map_hom, twistεIso_hom_hom, twistμIso_hom_hom,
    FGModuleCat.hom_hom_comp, fgModule_leftUnitor_hom_hom]
  apply TensorProduct.ext'; intro c x
  let c' : (𝟙_ (FDRep k G) : FDRep k G) := c; let x' : X := x
  change (TensorProduct.lid k X) (c' ⊗ₜ[k] x') =
    (TensorProduct.lid k X)
      ((twistTensorHom twist (𝟙_ (FDRep k G)) X).hom.hom
        (LinearMap.rTensor X.V.obj LinearMap.id (c' ⊗ₜ[k] x')))
  rw [LinearMap.rTensor_tmul, LinearMap.id_apply, ← sum_weightProj_apply (A := A) X x',
    TensorProduct.tmul_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ψ _ ↦ ?_
  have h1 : ∀ a : A, (𝟙_ (FDRep k G)).ρ a.1 c' = ((1 : A →* kˣ) a : k) • c' := fun _ ↦ by
    rw [FDRep.tensorUnit_ρ]; simp
  rw [twistTensorHom_apply_tmul twist (𝟙_ (FDRep k G)) X h1 (weightProj_apply_weight X ψ x'),
    twist.α_one_left, inv_one, Units.val_one, one_smul]

private theorem twistμIso_right_unitality (twist : IsocategoricalTwist k G A)
    (X : FDRep k G) :
    (ρ_ ((twistFunctor twist).obj X)).hom =
      ((twistFunctor twist).obj X ◁ (twistεIso twist).hom) ≫
        (twistμIso twist X (𝟙_ (FDRep k G))).hom ≫ (twistFunctor twist).map (ρ_ X).hom := by
  apply Action.hom_ext; apply FGModuleCat.hom_ext
  simp only [Action.comp_hom, Action.whiskerLeft_hom, Action.rightUnitor_hom_hom,
    twistFunctor_map_hom, twistεIso_hom_hom, twistμIso_hom_hom,
    FGModuleCat.hom_hom_comp, fgModule_rightUnitor_hom_hom]
  apply TensorProduct.ext'; intro x c
  let x' : X := x; let c' : (𝟙_ (FDRep k G) : FDRep k G) := c
  change (TensorProduct.rid k X) (x' ⊗ₜ[k] c') =
    (TensorProduct.rid k X)
      ((twistTensorHom twist X (𝟙_ (FDRep k G))).hom.hom
        (LinearMap.lTensor X.V.obj LinearMap.id (x' ⊗ₜ[k] c')))
  rw [LinearMap.lTensor_tmul, LinearMap.id_apply, ← sum_weightProj_apply (A := A) X x',
    TensorProduct.sum_tmul, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  have h1 : ∀ a : A, (𝟙_ (FDRep k G)).ρ a.1 c' = ((1 : A →* kˣ) a : k) • c' := fun _ ↦ by
    rw [FDRep.tensorUnit_ρ]; simp
  rw [twistTensorHom_apply_tmul twist X (𝟙_ (FDRep k G)) (weightProj_apply_weight X φ x') h1,
    twist.α_one_right, inv_one, Units.val_one, one_smul]

/-- Core strong monoidal structure on `twistFunctor twist`. -/
noncomputable def twistCoreMonoidal (twist : IsocategoricalTwist k G A) :
    (twistFunctor twist).CoreMonoidal where
  εIso := twistεIso twist
  μIso := twistμIso twist
  μIso_hom_natural_left f Z := twistμIso_hom_natural_left twist f Z
  μIso_hom_natural_right Z f := twistμIso_hom_natural_right twist Z f
  associativity X Y Z := twistμIso_associativity twist X Y Z
  left_unitality X := twistμIso_left_unitality twist X
  right_unitality X := twistμIso_right_unitality twist X

/-- Strong monoidal structure on `twistFunctor twist`. -/
noncomputable instance instMonoidalTwistFunctor (twist : IsocategoricalTwist k G A) :
    (twistFunctor twist).Monoidal :=
  (twistCoreMonoidal twist).toMonoidal

theorem twistFunctor_μIso_hom_hom (twist : IsocategoricalTwist k G A) (V W : FDRep k G) :
    (Functor.Monoidal.μIso (twistFunctor twist) V W).hom.hom = twistTensorHom twist V W := (rfl)

theorem twistFunctor_μIso_inv_hom (twist : IsocategoricalTwist k G A) (V W : FDRep k G) :
    (Functor.Monoidal.μIso (twistFunctor twist) V W).inv.hom = twistTensorInv twist V W := (rfl)

/-- Inverse untwist representation of `G` on `W : FDRep k (TwistedGroup twist)`:
on the `A`-weight space `W_φ`, `g : G` acts by `z(ḡ, ḡ • φ) • (⟨g⟩ ·_b w)`. -/
noncomputable def untwistRep (twist : IsocategoricalTwist k G A)
    (W : FDRep k (TwistedGroup twist)) : Representation k G W where
  toFun g :=
    ∑ φ : A →* kˣ,
      ((twist.z (g : G ⧸ A) (quotCharAction A (g : G ⧸ A) φ) : kˣ) : k) •
        (W.ρ ⟨g⟩ * Representation.charWeightProjector (W.ρ.comp (TwistedGroup.ofSubgroup twist)) φ)
  map_one' := by
    simp only [QuotientGroup.mk_one, twist.z_one_left, Units.val_one, one_smul]
    change ∑ φ : A →* kˣ, W.ρ (1 : TwistedGroup twist) *
        Representation.charWeightProjector (W.ρ.comp (TwistedGroup.ofSubgroup twist)) φ = 1
    simp only [map_one, one_mul]
    exact sum_charWeightProjector_subgroup (A := A) _
  map_mul' g h := by
    let PA : (A →* kˣ) → Module.End k W :=
      Representation.charWeightProjector (W.ρ.comp (TwistedGroup.ofSubgroup twist))
    have hconj : ∀ (x : G) (φ : A →* kˣ),
        W.ρ ⟨x⟩ * PA φ = PA (quotCharAction A (x : G ⧸ A) φ) * W.ρ ⟨x⟩ := fun x φ ↦ by
      ext w
      simp only [mul_apply_eq_comp, PA, Representation.charWeightProjector_apply,
        MonoidHom.comp_apply, map_smul, map_sum]
      congr 1
      let e : A ≃ A :=
        { toFun := quotConjAction A (x : G ⧸ A)
          invFun := quotConjAction A (x : G ⧸ A)⁻¹
          left_inv := quotConjAction_inv_apply A (x : G ⧸ A)
          right_inv := quotConjAction_apply_inv A (x : G ⧸ A) }
      refine Fintype.sum_equiv e _ _ fun a ↦ ?_
      have hxa : (⟨x⟩ : TwistedGroup twist) * TwistedGroup.ofSubgroup twist a =
          TwistedGroup.ofSubgroup twist (e a) * ⟨x⟩ := by
        ext
        have ha : (a.1 : G ⧸ A) = 1 := (QuotientGroup.eq_one_iff _).mpr a.2
        simp [TwistedGroup.mul_val, ha, twist.b_one_left, twist.b_one_right, e]
      have hact : W.ρ ⟨x⟩ (W.ρ (TwistedGroup.ofSubgroup twist a) w) =
          W.ρ (TwistedGroup.ofSubgroup twist (e a)) (W.ρ ⟨x⟩ w) := by
        rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hxa]
      rw [show quotCharAction A (x : G ⧸ A) φ (e a) = φ a by simp [e], hact]
    have hmul_b : (⟨g⟩ : TwistedGroup twist) * ⟨h⟩ =
        TwistedGroup.ofSubgroup twist (twist.b (g : G ⧸ A) (h : G ⧸ A)) * ⟨g * h⟩ := by
      ext
      have hb : ((twist.b (g : G ⧸ A) (h : G ⧸ A) : A).1 : G ⧸ A) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (twist.b _ _).2
      simp [TwistedGroup.mul_val, hb, twist.b_one_left, mul_assoc]
    change ∑ φ : A →* kˣ, ((twist.z ((g * h : G) : G ⧸ A)
          (quotCharAction A ((g * h : G) : G ⧸ A) φ) : kˣ) : k) • (W.ρ ⟨g * h⟩ * PA φ) =
      (∑ ψ : A →* kˣ, ((twist.z (g : G ⧸ A) (quotCharAction A (g : G ⧸ A) ψ) : kˣ) : k) •
          (W.ρ ⟨g⟩ * PA ψ)) *
      (∑ φ : A →* kˣ, ((twist.z (h : G ⧸ A) (quotCharAction A (h : G ⧸ A) φ) : kˣ) : k) •
          (W.ρ ⟨h⟩ * PA φ))
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [Finset.sum_eq_single (quotCharAction A (h : G ⧸ A) φ)]
    · rw [← quotCharAction_mul, mul_assoc (W.ρ ⟨g⟩), hconj h φ, ← mul_assoc (PA _),
        show PA _ * PA _ = PA _ from Representation.charWeightProjector_comp_self _ _,
        ← hconj h φ, ← mul_assoc, ← map_mul, hmul_b, map_mul, mul_assoc, hconj (g * h) φ,
        ← mul_assoc (W.ρ (TwistedGroup.ofSubgroup twist _)),
        show W.ρ (TwistedGroup.ofSubgroup twist (twist.b (g : G ⧸ A) (h : G ⧸ A))) *
            PA (quotCharAction A ((g * h : G) : G ⧸ A) φ) =
          ((quotCharAction A ((g * h : G) : G ⧸ A) φ
              (twist.b (g : G ⧸ A) (h : G ⧸ A)) : kˣ) : k) •
            PA (quotCharAction A ((g * h : G) : G ⧸ A) φ) from
          Representation.comp_charWeightProjector (W.ρ.comp (TwistedGroup.ofSubgroup twist)) _ _,
        smul_mul_assoc, smul_smul, ← hconj (g * h) φ]
      congr 1
      have hzb := twist.char_b (g : G ⧸ A) (h : G ⧸ A)
        (quotCharAction A ((g : G ⧸ A) * (h : G ⧸ A)) φ)
      rw [← quotCharAction_mul, inv_mul_cancel_left] at hzb
      have hzb' : twist.z ((g : G ⧸ A) * (h : G ⧸ A))
            (quotCharAction A ((g : G ⧸ A) * (h : G ⧸ A)) φ) =
          (twist.z (g : G ⧸ A) (quotCharAction A ((g : G ⧸ A) * (h : G ⧸ A)) φ) *
            twist.z (h : G ⧸ A) (quotCharAction A (h : G ⧸ A) φ)) *
            quotCharAction A ((g : G ⧸ A) * (h : G ⧸ A)) φ (twist.b (g : G ⧸ A) (h : G ⧸ A)) := by
        rw [hzb, mul_comm, inv_mul_cancel_right]
      simpa only [Units.val_mul, QuotientGroup.mk_mul] using congrArg Units.val hzb'
    · intro ψ _ hne
      rw [mul_assoc (W.ρ ⟨g⟩), hconj h φ, ← mul_assoc (PA ψ),
        show PA ψ * PA _ = 0 from Representation.charWeightProjector_comp_of_ne _ hne,
        zero_mul, mul_zero, smul_zero]
    · intro habs; exact (habs (Finset.mem_univ _)).elim

/-- The inverse untwist functor `FDRep k (TwistedGroup twist) ⥤ FDRep k G`. -/
@[expose]
noncomputable def untwistFunctor (twist : IsocategoricalTwist k G A) :
    FDRep k (TwistedGroup twist) ⥤ FDRep k G where
  obj W := FDRep.of (untwistRep twist W)
  map {W₁ W₂} f :=
    { hom := f.hom
      comm := fun g ↦ by
        apply FGModuleCat.hom_ext; ext w
        change f.hom.hom.hom ((untwistRep twist W₁ g) w) = (untwistRep twist W₂ g) (f.hom.hom.hom w)
        simp only [untwistRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.sum_apply,
          LinearMap.smul_apply, mul_apply_eq_comp, map_sum, map_smul]
        refine Finset.sum_congr rfl fun φ _ ↦ congrArg _ ?_
        have hPA : f.hom.hom.hom ∘ₗ
              Representation.charWeightProjector (W₁.ρ.comp (TwistedGroup.ofSubgroup twist)) φ =
            Representation.charWeightProjector (W₂.ρ.comp (TwistedGroup.ofSubgroup twist)) φ ∘ₗ
              f.hom.hom.hom := by
          ext v
          simp only [LinearMap.comp_apply, Representation.charWeightProjector_apply,
            MonoidHom.comp_apply, map_smul, map_sum]
          congr 1; refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
          exact congrArg (fun l : W₁ →ₗ[k] W₂ ↦ l v)
            (FDRep.hom_hom_hom_comm f (TwistedGroup.ofSubgroup twist a))
        have h1 := congrArg (fun l : W₁ →ₗ[k] W₂ ↦ l w) hPA
        have h2 := congrArg (fun l : W₁ →ₗ[k] W₂ ↦
            l (Representation.charWeightProjector (W₁.ρ.comp (TwistedGroup.ofSubgroup twist)) φ w))
          (FDRep.hom_hom_hom_comm f ⟨g⟩)
        simp only [LinearMap.comp_apply] at h1 h2; rw [h2, h1] }
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem untwistRep_twistRep (twist : IsocategoricalTwist k G A) (V : FDRep k G) :
    untwistRep twist ((twistFunctor twist).obj V) = V.ρ := by
  ext g v
  let v' : V := v
  have hPA : ∀ φ : A →* kˣ, Representation.charWeightProjector
        ((twistRep twist V).comp (TwistedGroup.ofSubgroup twist)) φ = weightProj V φ := fun φ ↦ by
    congr 1; ext a x
    exact congrArg (fun l : Module.End k V ↦ l x) (twistRep_ofSubgroup twist V a)
  change (∑ φ : A →* kˣ, ((twist.z (g : G ⧸ A) (quotCharAction A (g : G ⧸ A) φ) : kˣ) : k) •
      (twistRep twist V ⟨g⟩ * Representation.charWeightProjector
        ((twistRep twist V).comp (TwistedGroup.ofSubgroup twist)) φ)) v' = V.ρ g v'
  simp_rw [hPA]; rw [LinearMap.sum_apply]
  have hterm : ∀ φ : A →* kˣ, (((twist.z (g : G ⧸ A) (quotCharAction A (g : G ⧸ A) φ) : kˣ) : k) •
        (twistRep twist V ⟨g⟩ * weightProj V φ)) v' = V.ρ g (weightProj V φ v') := fun φ ↦ by
    simp only [LinearMap.smul_apply, mul_apply_eq_comp]
    rw [twistRep_apply_of_weight twist V ⟨g⟩ (weightProj_apply_weight V φ v'), smul_smul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  simp_rw [hterm, ← map_sum, sum_weightProj_apply (A := A)]

private theorem twistRep_untwistRep (twist : IsocategoricalTwist k G A)
    (W : FDRep k (TwistedGroup twist)) :
    twistRep twist ((untwistFunctor twist).obj W) = W.ρ := by
  ext g w
  let w' : W := w
  let PA : (A →* kˣ) → Module.End k W :=
    Representation.charWeightProjector (W.ρ.comp (TwistedGroup.ofSubgroup twist))
  have hPA : ∀ φ : A →* kˣ,
      Representation.charWeightProjector ((untwistRep twist W).comp A.subtype) φ = PA φ := by
    intro φ; congr 1; apply MonoidHom.ext; intro a
    have ha : (a.1 : G ⧸ A) = 1 := (QuotientGroup.eq_one_iff _).mpr a.2
    change ∑ ψ : A →* kˣ, ((twist.z (a.1 : G ⧸ A) (quotCharAction A (a.1 : G ⧸ A) ψ) : kˣ) : k) •
        (W.ρ ⟨a.1⟩ * PA ψ) = W.ρ (TwistedGroup.ofSubgroup twist a)
    simp_rw [ha, twist.z_one_left, Units.val_one, one_smul]
    rw [← Finset.mul_sum, sum_charWeightProjector_subgroup (A := A), mul_one]; rfl
  change (∑ φ : A →* kˣ,
      (((twist.z (g.val : G ⧸ A) (quotCharAction A (g.val : G ⧸ A) φ))⁻¹ : kˣ) : k) •
        (untwistRep twist W g.val *
          Representation.charWeightProjector ((untwistRep twist W).comp A.subtype) φ)) w' =
    W.ρ g w'
  simp_rw [hPA]; rw [LinearMap.sum_apply]
  have hterm : ∀ φ : A →* kˣ,
      ((((twist.z (g.val : G ⧸ A) (quotCharAction A (g.val : G ⧸ A) φ))⁻¹ : kˣ) : k) •
        (untwistRep twist W g.val * PA φ)) w' = W.ρ g (PA φ w') := fun φ ↦ by
    simp only [LinearMap.smul_apply, mul_apply_eq_comp]
    have hinner : untwistRep twist W g.val (PA φ w') =
        ((twist.z (g.val : G ⧸ A) (quotCharAction A (g.val : G ⧸ A) φ) : kˣ) : k) •
          W.ρ g (PA φ w') := by
      change (∑ ψ : A →* kˣ,
          ((twist.z (g.val : G ⧸ A) (quotCharAction A (g.val : G ⧸ A) ψ) : kˣ) : k) •
            (W.ρ ⟨g.val⟩ * PA ψ)) (PA φ w') = _
      rw [LinearMap.sum_apply, Finset.sum_eq_single φ]
      · simp only [LinearMap.smul_apply, mul_apply_eq_comp]
        rw [show PA φ (PA φ w') = PA φ w' by
          simpa only [LinearMap.comp_apply] using congrArg (fun l : Module.End k W ↦ l w')
            (Representation.charWeightProjector_comp_self
              (W.ρ.comp (TwistedGroup.ofSubgroup twist)) φ)]
      · intro ψ _ hne
        have h0 : PA ψ (PA φ w') = 0 := by
          simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
            congrArg (fun l : Module.End k W ↦ l w')
              (Representation.charWeightProjector_comp_of_ne
                (W.ρ.comp (TwistedGroup.ofSubgroup twist)) hne)
        simp only [LinearMap.smul_apply, mul_apply_eq_comp, h0, map_zero, smul_zero]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    rw [hinner, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  simp_rw [hterm, ← map_sum]
  rw [show ∑ φ : A →* kˣ, PA φ w' = w' by
    simpa only [LinearMap.sum_apply, one_apply_eq_self] using
      congrArg (fun l : Module.End k W ↦ l w')
        (sum_charWeightProjector_subgroup (A := A) (W.ρ.comp (TwistedGroup.ofSubgroup twist)))]

/-- The explicit `k`-linear strong monoidal equivalence `FDRep k G ≌ FDRep k (TwistedGroup twist)`
associated to an Etingof–Gelaki twist `twist : IsocategoricalTwist k G A`. -/
noncomputable def twistEquivalence (twist : IsocategoricalTwist k G A) :
    FDRep k G ≌ FDRep k (TwistedGroup twist) where
  functor := twistFunctor twist
  inverse := untwistFunctor twist
  unitIso := NatIso.ofComponents
    (fun V ↦ Action.mkIso (Iso.refl _) fun g ↦ by
      apply FGModuleCat.hom_ext
      exact (congrArg (fun ρ : Representation k G V ↦ ρ g) (untwistRep_twistRep twist V)).symm)
    (fun _ ↦ rfl)
  counitIso := NatIso.ofComponents
    (fun W ↦ Action.mkIso (Iso.refl _) fun g ↦ by
      apply FGModuleCat.hom_ext
      exact congrArg (fun ρ : Representation k (TwistedGroup twist) W ↦ ρ g)
        (twistRep_untwistRep twist W))
    (fun _ ↦ rfl)

@[simp] theorem twistEquivalence_functor (twist : IsocategoricalTwist k G A) :
    (twistEquivalence twist).functor = twistFunctor twist := (rfl)

/-! ### Transported braiding formula and direct weight-space proof of `ν₂(F(V)) = ν₂(V)` -/

/-- **Transported braiding formula**: on `A`-weight vectors `v ∈ V_φ` and `w ∈ W_ψ`, the
transported symmetric braiding `(μ_{W,V}⁻¹ ∘ β_{F(V),F(W)} ∘ μ_{V,W})(v ⊗ w)` equals
`(α ψ φ * (α φ ψ)⁻¹) • (w ⊗ v)`. -/
theorem twist_transportedBraiding_apply_tmul (twist : IsocategoricalTwist k G A)
    (V W : FDRep k G) {φ ψ : A →* kˣ} {v : V} {w : W}
    (hv : ∀ a : A, V.ρ a.1 v = (φ a : k) • v) (hw : ∀ a : A, W.ρ a.1 w = (ψ a : k) • w) :
    ((Functor.Monoidal.μIso (twistFunctor twist) V W).hom ≫
        (twistFunctor twist).map (β_ V W).hom ≫
        (Functor.Monoidal.μIso (twistFunctor twist) W V).inv).hom.hom.hom (v ⊗ₜ[k] w) =
      (((twist.α ψ φ * (twist.α φ ψ)⁻¹ : kˣ) : k)) • (w ⊗ₜ[k] v) := by
  have hcomp :
      ((Functor.Monoidal.μIso (twistFunctor twist) V W).hom ≫
          (twistFunctor twist).map (β_ V W).hom ≫
          (Functor.Monoidal.μIso (twistFunctor twist) W V).inv).hom.hom.hom (v ⊗ₜ[k] w) =
        (twistTensorInv twist W V).hom.hom
          ((TensorProduct.comm k V W) ((twistTensorHom twist V W).hom.hom (v ⊗ₜ[k] w))) := by
    simp only [Action.comp_hom, twistFunctor_μIso_hom_hom, twistFunctor_μIso_inv_hom]; rfl
  rw [hcomp, twistTensorHom_apply_tmul twist V W hv hw, map_smul, TensorProduct.comm_tmul, map_smul,
    twistTensorInv_apply_tmul twist W V hw hv, smul_smul, ← Units.val_mul, mul_comm]

/-- Direct weight-space proof that the Etingof–Gelaki twist functor preserves the categorical
second Frobenius–Schur indicator `TauCeti.frobeniusSchurIndicator k V 2` over any algebraically
closed field `k` with `(|A| : k) ≠ 0` (without requiring `k = ℂ` or `[CharZero k]`). -/
theorem frobeniusSchurIndicator_two_twistObj (twist : IsocategoricalTwist k G A) (V : FDRep k G) :
    TauCeti.frobeniusSchurIndicator k ((twistFunctor twist).obj V) 2 =
      TauCeti.frobeniusSchurIndicator k V 2 := by
  let F := twistFunctor twist
  have hF_inj : ∀ {X Y : FDRep k G} {f g : X ⟶ Y}, F.map f = F.map g → f = g :=
    fun {X Y f g} h ↦
      Action.hom_ext f g (by simpa [F, twistFunctor] using congrArg Action.Hom.hom h)
  let e1 : (𝟙_ (FDRep k G) ⟶ TauCeti.tensorPow V 2) ≃ₗ[k]
      (F.obj (𝟙_ (FDRep k G)) ⟶ F.obj (TauCeti.tensorPow V 2)) :=
    LinearEquiv.ofLinearMap (F.mapLinearMap k)
      { toFun := (twistEquivalence twist).fullyFaithfulFunctor.preimage
        map_add' := fun f g ↦ hF_inj (by
          rw [F.map_add]
          exact ((twistEquivalence twist).fullyFaithfulFunctor.map_preimage (f + g)).trans
            (congrArg₂ (· + ·)
              ((twistEquivalence twist).fullyFaithfulFunctor.map_preimage f).symm
              ((twistEquivalence twist).fullyFaithfulFunctor.map_preimage g).symm))
        map_smul' := fun r f ↦ hF_inj (by
          rw [RingHom.id_apply, F.map_smul]
          exact ((twistEquivalence twist).fullyFaithfulFunctor.map_preimage (r • f)).trans
            (congrArg (r • ·)
              ((twistEquivalence twist).fullyFaithfulFunctor.map_preimage f).symm)) }
      (LinearMap.ext fun f ↦ (twistEquivalence twist).fullyFaithfulFunctor.map_preimage f)
      (LinearMap.ext fun f ↦ (twistEquivalence twist).fullyFaithfulFunctor.preimage_map f)
  let rV : TauCeti.tensorPow V 2 ≅ V ⊗ V := whiskerLeftIso V (ρ_ V)
  let rFV : TauCeti.tensorPow (F.obj V) 2 ≅ F.obj V ⊗ F.obj V :=
    whiskerLeftIso (F.obj V) (ρ_ (F.obj V))
  let μ2 : F.obj (TauCeti.tensorPow V 2) ≅ TauCeti.tensorPow (F.obj V) 2 :=
    F.mapIso rV ≪≫ (Functor.Monoidal.μIso F V V).symm ≪≫ rFV.symm
  let L : (𝟙_ (FDRep k G) ⟶ TauCeti.tensorPow V 2) ≃ₗ[k]
      (𝟙_ (FDRep k (TwistedGroup twist)) ⟶ TauCeti.tensorPow (F.obj V) 2) :=
    e1.trans (Linear.homCongr k (Functor.Monoidal.εIso F).symm μ2)
  have hshift_comm : ∀ f : 𝟙_ (FDRep k G) ⟶ TauCeti.tensorPow V 2,
      L (f ≫ (TauCeti.tensorPowShiftIso V 1).hom) =
        L f ≫ (TauCeti.tensorPowShiftIso (F.obj V) 1).hom := by
    intro f
    have hEq : (f ≫ (TauCeti.tensorPowShiftIso V 1).hom) ≫ rV.hom =
        (f ≫ rV.hom) ≫ (β_ V V).hom := by
      simp only [rV, tensorPowShiftIso_one_eq_conj_braiding, whiskerLeftIso_hom, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
        Category.comp_id]
    have hEqF : L f ≫ (TauCeti.tensorPowShiftIso (F.obj V) 1).hom ≫ rFV.hom =
        L f ≫ rFV.hom ≫ (β_ (F.obj V) (F.obj V)).hom := by
      simp only [rFV, tensorPowShiftIso_one_eq_conj_braiding, whiskerLeftIso_hom, Category.assoc,
        ← MonoidalCategory.whiskerLeft_comp, Iso.inv_hom_id, MonoidalCategory.whiskerLeft_id,
        Category.comp_id]
    rw [← cancel_mono rFV.hom, Category.assoc, hEqF]
    have hL : ∀ g : 𝟙_ (FDRep k G) ⟶ TauCeti.tensorPow V 2,
        L g ≫ rFV.hom = (Functor.Monoidal.εIso F).hom ≫ F.map (g ≫ rV.hom) ≫
          (Functor.Monoidal.μIso F V V).inv := fun g ↦ by
      change ((Functor.Monoidal.εIso F).hom ≫ F.map g ≫ μ2.hom) ≫ rFV.hom = _
      simp only [μ2, Iso.trans_hom, Iso.symm_hom, F.mapIso_hom, F.map_comp, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    rw [hL, ← Category.assoc (L f), hL, hEq, F.map_comp, Category.assoc, Category.assoc,
      Category.assoc]
    congr 1
    apply Action.hom_ext; apply FGModuleCat.hom_ext; apply LinearMap.ext; intro r
    let r' : (𝟙_ (FDRep k G) : FDRep k G) := r
    let t : (V : Type u) ⊗[k] (V : Type u) := (f ≫ rV.hom).hom.hom.hom r'
    have ht_inv : ∀ a : A, (V ⊗ V : FDRep k G).ρ a.1 t = t := fun a ↦ by
      have hcomm := congrArg (fun l : (𝟙_ (FDRep k G)) →ₗ[k] (V ⊗ V : FDRep k G) ↦ l r')
        (FDRep.hom_hom_hom_comm (f ≫ rV.hom) a.1)
      simpa only [LinearMap.comp_apply, FDRep.tensorUnit_ρ, LinearMap.id_apply] using hcomm.symm
    have ht_proj : ∀ φ ψ : A →* kˣ, φ * ψ ≠ 1 →
        (TensorProduct.map (weightProj V φ) (weightProj V ψ)) t = 0 := fun φ ψ hne ↦ by
      have h1 : weightProj (A := A) (V ⊗ V : FDRep k G) 1 t = t :=
        weightProj_apply_eq_self (A := A) (V ⊗ V : FDRep k G) (φ := 1) fun a ↦ by
          simpa using ht_inv a
      have h0 : weightProj (A := A) (V ⊗ V : FDRep k G) 1
            ((TensorProduct.map (weightProj V φ) (weightProj V ψ)) t) = 0 := by
        have hc0 := weightProj_tensor_map_eq_zero (A := A) V V (φ := φ) (ψ := ψ) (θ := 1) hne.symm
        simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using
          congrArg (fun l : Module.End k (V ⊗ V : FDRep k G) ↦ l t) hc0
      have hcomm : weightProj (A := A) (V ⊗ V : FDRep k G) 1
            ((TensorProduct.map (weightProj V φ) (weightProj V ψ)) t) =
          (TensorProduct.map (weightProj V φ) (weightProj V ψ))
            (weightProj (A := A) (V ⊗ V : FDRep k G) 1 t) := by
        refine t.inductionOn (fun v w ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
        change Representation.charWeightProjector ((V ⊗ V : FDRep k G).ρ.comp A.subtype) 1
            (TensorProduct.map (weightProj V φ) (weightProj V ψ) (v ⊗ₜ[k] w)) =
          TensorProduct.map (weightProj V φ) (weightProj V ψ)
            (Representation.charWeightProjector ((V ⊗ V : FDRep k G).ρ.comp A.subtype) 1
              (v ⊗ₜ[k] w))
        rw [Representation.charWeightProjector_apply, Representation.charWeightProjector_apply]
        simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, map_smul, map_sum,
          TensorProduct.map_tmul, FDRep.tensor_ρ]
        congr 1; refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
        have hv1 := congrArg (fun l : Module.End k V ↦ l v)
          (Representation.comp_charWeightProjector (V.ρ.comp A.subtype) φ a)
        have hv2 := congrArg (fun l : Module.End k V ↦ l v)
          (Representation.charWeightProjector_comp_apply_group (V.ρ.comp A.subtype) φ a)
        have hw1 := congrArg (fun l : Module.End k V ↦ l w)
          (Representation.comp_charWeightProjector (V.ρ.comp A.subtype) ψ a)
        have hw2 := congrArg (fun l : Module.End k V ↦ l w)
          (Representation.charWeightProjector_comp_apply_group (V.ρ.comp A.subtype) ψ a)
        simp only [LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.coe_subtype]
          at hv1 hv2 hw1 hw2
        change (V.ρ a.1) (weightProj V φ v) ⊗ₜ[k] (V.ρ a.1) (weightProj V ψ w) =
          weightProj V φ ((V.ρ a.1) v) ⊗ₜ[k] weightProj V ψ ((V.ρ a.1) w)
        dsimp only [weightProj]; rw [hv1, ← hv2, hw1, ← hw2]
      rw [h1] at hcomm; rw [← hcomm, h0]
    have hLHS :
        (F.map (f ≫ rV.hom) ≫ F.map (β_ V V).hom ≫
          (Functor.Monoidal.μIso F V V).inv).hom.hom.hom r =
          (twistTensorInv twist V V).hom.hom ((TensorProduct.comm k V V) t) := by
      simp only [Action.comp_hom, F, twistFunctor_μIso_inv_hom]; rfl
    have hRHS :
        (F.map (f ≫ rV.hom) ≫ (Functor.Monoidal.μIso F V V).inv ≫
          (β_ (F.obj V) (F.obj V)).hom).hom.hom.hom r =
          (TensorProduct.comm k V V) ((twistTensorInv twist V V).hom.hom t) := by
      simp only [Action.comp_hom, F, twistFunctor_μIso_inv_hom]; rfl
    rw [hLHS, hRHS]
    change (∑ φ : A →* kˣ, ∑ ψ : A →* kˣ,
        ((twist.α φ ψ : kˣ) : k) • TensorProduct.map (weightProj V φ) (weightProj V ψ))
        ((TensorProduct.comm k V V) t) =
      (TensorProduct.comm k V V)
        ((∑ φ : A →* kˣ, ∑ ψ : A →* kˣ,
          ((twist.α φ ψ : kˣ) : k) • TensorProduct.map (weightProj V φ) (weightProj V ψ)) t)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ψ _ ↦ Finset.sum_congr rfl fun φ _ ↦ ?_
    have hswap : TensorProduct.map (weightProj V φ) (weightProj V ψ)
          ((TensorProduct.comm k V V) t) =
        (TensorProduct.comm k V V) (TensorProduct.map (weightProj V ψ) (weightProj V φ) t) :=
      t.inductionOn (fun v w ↦ by simp) (fun x y hx hy ↦ by simp [hx, hy])
    rw [hswap]
    by_cases hinv' : ψ * φ = 1
    · have hφ : φ = ψ⁻¹ := MonoidHom.ext fun a ↦
        eq_inv_of_mul_eq_one_right (congrArg (fun χ : A →* kˣ ↦ χ a) hinv')
      subst hφ; rw [twoCocycle_symm_inv twist ψ]
    · rw [ht_proj ψ φ hinv', map_zero, smul_zero, smul_zero]
  have hconj :
      L.conj (Linear.rightComp k (𝟙_ (FDRep k G)) (TauCeti.tensorPowShiftIso V 1).hom) =
        Linear.rightComp k (𝟙_ (FDRep k (TwistedGroup twist)))
          (TauCeti.tensorPowShiftIso (F.obj V) 1).hom :=
    LinearMap.ext fun g ↦ by
      simpa [LinearEquiv.conj_apply_apply, Linear.rightComp_apply] using hshift_comm (L.symm g)
  rw [TauCeti.frobeniusSchurIndicator_eq_trace_rightComp,
    TauCeti.frobeniusSchurIndicator_eq_trace_rightComp]
  change LinearMap.trace k _
      (Linear.rightComp k (𝟙_ (FDRep k (TwistedGroup twist)))
        (TauCeti.tensorPowShiftIso (F.obj V) 1).hom) =
    LinearMap.trace k _ (Linear.rightComp k (𝟙_ (FDRep k G)) (TauCeti.tensorPowShiftIso V 1).hom)
  rw [← hconj, LinearMap.trace_conj']

end TwistEquivalence

section IsocategoricalAndClassical

/-- **Etingof–Gelaki twist isocategoricality**: for any `twist : IsocategoricalTwist k G A` over
an algebraically closed field `k` with `(|A| : k) ≠ 0`, the groups `G` and `TwistedGroup twist`
are isocategorical over `k`. -/
theorem areIsocategorical_twistedGroup {k : Type u} [Field k] [IsAlgClosed k]
    {G : Type v} [Group G] {A : Subgroup G} [A.Normal] [IsMulCommutative A]
    [Finite A] [NeZero (Nat.card A : k)] (twist : IsocategoricalTwist k G A) :
    AreIsocategorical k G (TwistedGroup twist) := by
  let _ : Fintype A := Fintype.ofFinite A
  exact (areIsocategorical_iff k G (TwistedGroup twist)).mpr
    ⟨twistEquivalence twist, inferInstanceAs ((twistFunctor twist).Linear k),
      ⟨instMonoidalTwistFunctor twist⟩⟩

/-- In universe `0` when `|G|` is invertible in `k`, the classical second Frobenius–Schur indicator
`FDRep.frobeniusSchurIndicator` is preserved by the Etingof–Gelaki twist functor. -/
theorem frobeniusSchurIndicator_twistObj {k : Type} [Field k] [IsAlgClosed k]
    {G : Type v} [Group G] [Fintype G] {A : Subgroup G} [A.Normal] [IsMulCommutative A]
    [Fintype A] [NeZero (Nat.card A : k)] [Invertible (Nat.card G : k)]
    (twist : IsocategoricalTwist k G A) (V : FDRep k G) :
    FDRep.frobeniusSchurIndicator ((twistFunctor twist).obj V) =
      FDRep.frobeniusSchurIndicator V := by
  have : Invertible (Nat.card (TwistedGroup twist) : k) := by
    rw [TwistedGroup.natCard_eq]; infer_instance
  rw [← frobeniusSchurIndicator_fdRep_two, ← frobeniusSchurIndicator_fdRep_two]
  exact frobeniusSchurIndicator_two_twistObj twist V

end IsocategoricalAndClassical

end FDRep
