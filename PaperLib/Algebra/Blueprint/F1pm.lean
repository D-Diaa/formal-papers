/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Blueprint.Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic

import Mathlib.Tactic.Ring

/-!
# $\mathbb{F}_1^\pm$-Algebras and Idempotent Quotients

This module develops $\mathbb{F}_1^\pm$, $\mathbb{F}_1^\pm$-algebras, and idempotent quotients of
ordered blueprints:

1. **The ordered blueprint $\mathbb{F}_1^\pm$ (`F1pmElem`, `f1pm`, `F1pmPair`, `f1pmPairEquiv`)**:
   the blueprint $(\{0, 1, \epsilon\}, \mathbb{N} \oplus \mathbb{N}\epsilon,
   \langle 0 \le 1 + \epsilon \rangle)$ with $\epsilon^2 = 1$, together with the explicit
   order-preserving semiring isomorphism `f1pmPairEquiv : f1pm.Plus ≃+* F1pmPair`, separation
   `1 ≠ ε`, `1 + ε ∉ f1pm.bullet`, and `f1pmBulletEquiv : F1pmElem ≃* f1pm.bullet`.
2. **$\mathbb{F}_1^\pm$-algebras (`F1pmAlgebra`)**:
   ordered blueprints equipped with a distinguished element `ε ∈ B.bullet` satisfying `ε * ε = 1`
   and `0 ≤ 1 + ε` (equivalently, blueprint morphisms `f1pm → B` via `f1pmHomEquiv`), closed
   under quotients, algebraic hulls, and $B$-algebras (`f1pmAlgebraOfAlgebra`).
3. **Idempotent ordered blueprints (`OrderedBlueprint.idem`)**:
   the quotient $C^{\mathrm{idem}} = C \sslash \langle 1 \equiv 1 + 1 \rangle$, its universal
   semiring lift `OrderedBlueprint.idemLiftRingHom` into idempotent semirings, and the induced
   $B^{\mathrm{idem}, +}$-algebra structure `BlueprintAlgebra.instAlgebraIdem` on quotients of
   $B$-algebras.

## Main declarations

- `Blueprint.F1pmElem`, `Blueprint.f1pm`, `Blueprint.f1pmEps`, `Blueprint.F1pmPair`,
  `Blueprint.f1pmPairEquiv`, `Blueprint.one_ne_f1pmEps`, `Blueprint.one_add_f1pmEps_notMem_bullet`,
  `Blueprint.f1pmBulletEquiv`
- `Blueprint.F1pmAlgebra`, `Blueprint.f1pmAlgebraOfAlgebra`, `Blueprint.f1pmHomEquiv`
- `Blueprint.OrderedBlueprint.idem`, `Blueprint.OrderedBlueprint.idemMk`,
  `Blueprint.OrderedBlueprint.idemLiftRingHom`, `Blueprint.BlueprintAlgebra.instAlgebraHull`,
  `Blueprint.BlueprintAlgebra.instAlgebraIdem`
-/

open Function

universe u v

namespace Blueprint

section Expose1

@[expose] public noncomputable section

private lemma add_idem {S : Type*} [Add S] [Std.IdempotentOp ((· + ·) : S → S → S)]
    (x : S) : x + x = x :=
  Std.IdempotentOp.idempotent x

/-! ### 1. The Blueprint $\mathbb{F}_1^\pm$ and its Pair Representation -/

/-- Underlying pointed monoid `{0, 1, ε}` of $\mathbb{F}_1^\pm$ with $\epsilon^2 = 1$. -/
inductive F1pmElem : Type
  | /-- Absorbing zero element. -/ zero
  | /-- Multiplicative identity. -/ one
  | /-- Formal sign involution `ε` with `ε * ε = 1`. -/ eps
  deriving DecidableEq

namespace F1pmElem

instance instInhabited : Inhabited F1pmElem := ⟨zero⟩

instance instZero : Zero F1pmElem := ⟨zero⟩

instance instOne : One F1pmElem := ⟨one⟩

/-- Multiplication on `{0, 1, ε}` with `0` absorbing, `1` neutral, and `ε * ε = 1`. -/
def mul : F1pmElem → F1pmElem → F1pmElem
  | zero, _ => zero
  | _, zero => zero
  | one, x => x
  | x, one => x
  | eps, eps => one

instance instMul : Mul F1pmElem := ⟨mul⟩

/-- Explicit equivalence between `F1pmElem` and `Fin 3`. -/
def equivFin3 : F1pmElem ≃ Fin 3 where
  toFun
    | zero => 0
    | one => 1
    | eps => 2
  invFun
    | ⟨0, _⟩ => zero
    | ⟨1, _⟩ => one
    | ⟨2, _⟩ => eps
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintype : Fintype F1pmElem := Fintype.ofEquiv (Fin 3) equivFin3.symm

instance instCommMonoidWithZero : CommMonoidWithZero F1pmElem where
  mul := (· * ·)
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one := one
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  zero := zero
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl

@[simp]
theorem eps_mul_eps : eps * eps = (1 : F1pmElem) := rfl

end F1pmElem

/-- Generating relation `0 ≤ 1 + ε` on `PointedMonoidAlgebra F1pmElem`. -/
def f1pmRel : PointedMonoidAlgebra F1pmElem → PointedMonoidAlgebra F1pmElem → Prop :=
  fun a b ↦
    a = 0 ∧ b = PointedMonoidAlgebra.of F1pmElem.one + PointedMonoidAlgebra.of F1pmElem.eps

/-- The ordered blueprint $\mathbb{F}_1^\pm = (\{0, 1, \epsilon\},
\mathbb{N} \oplus \mathbb{N}\epsilon, \langle 0 \le 1 + \epsilon \rangle)$. -/
def f1pm : OrderedBlueprint.{0} :=
  OrderedBlueprint.ofMonoidQuot F1pmElem f1pmRel

instance instIsCommF1pm : f1pm.IsComm :=
  OrderedBlueprint.instIsCommOfMonoidQuot F1pmElem f1pmRel

/-- Canonical generator `ε` in `f1pm.Plus`. -/
def f1pmEps : f1pm.Plus :=
  OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel F1pmElem.eps

/-- The generator `f1pmEps` belongs to `f1pm.bullet`. -/
@[simp]
theorem f1pmEps_mem_bullet : f1pmEps ∈ f1pm.bullet :=
  OrderedBlueprint.ofMonoidQuot.mk_mem_bullet F1pmElem f1pmRel F1pmElem.eps

/-- Multiplicative involution `ε * ε = 1` in `f1pm.Plus`. -/
@[simp]
theorem f1pmEps_mul_f1pmEps : f1pmEps * f1pmEps = 1 := by
  change OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel F1pmElem.eps *
      OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel F1pmElem.eps =
    OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel 1
  rw [← map_mul, F1pmElem.eps_mul_eps]

/-- Defining sign relation `0 ≤ 1 + ε` in `f1pm.Plus`. -/
@[simp]
theorem zero_le_one_add_f1pmEps : (0 : f1pm.Plus) ≤ 1 + f1pmEps := by
  let q := OrderedBlueprint.ofMonoidQuot.quotMk F1pmElem f1pmRel
  let a : (OrderedBlueprint.ofMonoid F1pmElem).Plus := PointedMonoidAlgebra.of F1pmElem.one
  let b : (OrderedBlueprint.ofMonoid F1pmElem).Plus := PointedMonoidAlgebra.of F1pmElem.eps
  have hz : q 0 = (0 : f1pm.Plus) := q.map_zero
  have hs : q (a + b) = (1 + f1pmEps : f1pm.Plus) := by
    have ha : q (a + b) = q a + q b := q.map_add a b
    refine ha.trans ?_
    let mk1 : f1pm.Plus := OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel F1pmElem.one
    have hmk1 : mk1 = 1 := (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel).map_one
    change mk1 + f1pmEps = 1 + f1pmEps
    rw [hmk1]
  exact hz ▸ hs ▸ OrderedBlueprint.ofMonoidQuot.le_of_rel F1pmElem (a := 0) (b := a + b) ⟨rfl, rfl⟩

/-- Explicit ordered semiring representation $\mathbb{N} \oplus \mathbb{N}\epsilon$ of
`f1pm.Plus`, where `pos` is the coefficient of `1` and `neg` is the coefficient of `ε`. -/
@[ext]
structure F1pmPair : Type where
  /-- Coefficient of `1`. -/
  pos : ℕ
  /-- Coefficient of `ε`. -/
  neg : ℕ
  deriving DecidableEq

namespace F1pmPair

instance instInhabited : Inhabited F1pmPair := ⟨⟨0, 0⟩⟩

instance instZero : Zero F1pmPair := ⟨⟨0, 0⟩⟩

instance instOne : One F1pmPair := ⟨⟨1, 0⟩⟩

instance instAdd : Add F1pmPair := ⟨fun p q ↦ ⟨p.pos + q.pos, p.neg + q.neg⟩⟩

instance instMul : Mul F1pmPair :=
  ⟨fun p q ↦ ⟨p.pos * q.pos + p.neg * q.neg, p.pos * q.neg + p.neg * q.pos⟩⟩

instance instSMulNat : SMul ℕ F1pmPair := ⟨fun n p ↦ ⟨n * p.pos, n * p.neg⟩⟩

@[simp] theorem pos_zero : (0 : F1pmPair).pos = 0 := rfl

@[simp] theorem neg_zero : (0 : F1pmPair).neg = 0 := rfl

@[simp] theorem pos_one : (1 : F1pmPair).pos = 1 := rfl

@[simp] theorem neg_one : (1 : F1pmPair).neg = 0 := rfl

@[simp] theorem pos_add (p q : F1pmPair) : (p + q).pos = p.pos + q.pos := rfl

@[simp] theorem neg_add (p q : F1pmPair) : (p + q).neg = p.neg + q.neg := rfl

@[simp] theorem pos_mul (p q : F1pmPair) :
    (p * q).pos = p.pos * q.pos + p.neg * q.neg := rfl

@[simp] theorem neg_mul (p q : F1pmPair) :
    (p * q).neg = p.pos * q.neg + p.neg * q.pos := rfl

@[simp] theorem pos_nsmul (n : ℕ) (p : F1pmPair) : (n • p).pos = n * p.pos := rfl

@[simp] theorem neg_nsmul (n : ℕ) (p : F1pmPair) : (n • p).neg = n * p.neg := rfl

instance instCommSemiring : CommSemiring F1pmPair where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp [Nat.add_assoc]
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero a := by ext <;> simp
  nsmul_succ n a := by ext <;> simp [Nat.succ_mul]
  add_comm a b := by ext <;> simp [Nat.add_comm]
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp only [pos_mul, neg_mul, pos_add, neg_add] <;> ring
  right_distrib a b c := by ext <;> simp only [pos_mul, neg_mul, pos_add, neg_add] <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp only [pos_mul, neg_mul] <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  natCast n := ⟨n, 0⟩
  natCast_zero := rfl
  natCast_succ n := by ext <;> simp
  npow := npowRec
  mul_comm a b := by ext <;> simp only [pos_mul, neg_mul] <;> ring

@[simp]
theorem pos_natCast (n : ℕ) : ((n : F1pmPair).pos) = n := rfl

@[simp]
theorem neg_natCast (n : ℕ) : ((n : F1pmPair).neg) = 0 := rfl

/-- Partial order on `F1pmPair`: `(a₁, b₁) ≤ (a₂, b₂)` iff `∃ k, a₂ = a₁ + k ∧ b₂ = b₁ + k`. -/
instance instLE : LE F1pmPair where
  le p q := ∃ k : ℕ, q.pos = p.pos + k ∧ q.neg = p.neg + k

/-- Characterization of `≤` on `F1pmPair`. -/
theorem le_def {p q : F1pmPair} :
    p ≤ q ↔ ∃ k : ℕ, q.pos = p.pos + k ∧ q.neg = p.neg + k := Iff.rfl

instance instPartialOrder : PartialOrder F1pmPair where
  le_refl p := ⟨0, rfl, rfl⟩
  le_trans p q r := by
    rintro ⟨k₁, hk₁p, hk₁n⟩ ⟨k₂, hk₂p, hk₂n⟩
    exact ⟨k₁ + k₂, by rw [hk₂p, hk₁p, Nat.add_assoc], by rw [hk₂n, hk₁n, Nat.add_assoc]⟩
  le_antisymm p q := by
    rintro ⟨k₁, hk₁p, hk₁n⟩ ⟨k₂, hk₂p, hk₂n⟩
    ext <;> omega

instance instIsOrderedAddMonoid : IsOrderedAddMonoid F1pmPair where
  add_le_add_left p q := by
    rintro ⟨k, hkp, hkn⟩ r
    exact ⟨k, by simp [hkp, Nat.add_right_comm], by simp [hkn, Nat.add_right_comm]⟩

instance instMulLeftMono : MulLeftMono F1pmPair where
  elim c p q := by
    rintro ⟨k, hkp, hkn⟩
    exact ⟨(c.pos + c.neg) * k, by simp only [pos_mul, hkp, hkn]; ring,
      by simp only [neg_mul, hkp, hkn]; ring⟩

instance instMulRightMono : MulRightMono F1pmPair where
  elim c p q hpq := by
    dsimp only [Function.swap]
    rw [mul_comm p c, mul_comm q c]
    exact mul_le_mul_right hpq c

end F1pmPair

private def f1pmElemToPair : F1pmElem →*₀ F1pmPair where
  toFun
    | .zero => 0
    | .one => 1
    | .eps => ⟨0, 1⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' a b := by cases a <;> cases b <;> ext <;> rfl

private def f1pmPairForwardAux : PointedMonoidAlgebra F1pmElem →+* F1pmPair :=
  PointedMonoidAlgebra.lift f1pmElemToPair

private lemma f1pmPairForwardAux_mono {a b : PointedMonoidAlgebra F1pmElem}
    (hab : (OrderedBlueprint.ofMonoid F1pmElem).preorderGen f1pmRel a b) :
    f1pmPairForwardAux a ≤ f1pmPairForwardAux b := by
  let pOrder : SemiringPreorder F1pmPair :=
    { le := (· ≤ ·)
      refl' := le_refl
      trans' := le_trans
      add_left' := fun c {_ _} h ↦ add_le_add le_rfl h
      add_right' := fun {_ _} c h ↦ add_le_add h le_rfl
      mul_left' := fun c {_ _} h ↦ mul_le_mul_right h c
      mul_right' := fun {_ _} c h ↦ mul_le_mul_left h c }
  have hle : (OrderedBlueprint.ofMonoid F1pmElem).preorderGen f1pmRel ≤
      pOrder.comap f1pmPairForwardAux := by
    refine semiringPreorderGen_le.mpr ?_
    rintro u v (huv | ⟨rfl, rfl⟩)
    · change u = v at huv
      rw [huv]
      exact (pOrder.comap f1pmPairForwardAux).refl v
    · refine ⟨1, ?_, ?_⟩ <;> simp [f1pmPairForwardAux, f1pmElemToPair]
  exact (SemiringPreorder.comap_apply pOrder f1pmPairForwardAux a b).mp (hle hab)

private def f1pmPairForward : f1pm.Plus →+*o F1pmPair :=
  ((OrderedBlueprint.ofMonoid F1pmElem).preorderGen f1pmRel).lift f1pmPairForwardAux
    fun _ _ h ↦ f1pmPairForwardAux_mono h

private lemma f1pmPairForward_eps : f1pmPairForward f1pmEps = ⟨0, 1⟩ := by
  change f1pmPairForwardAux (PointedMonoidAlgebra.of F1pmElem.eps) = ⟨0, 1⟩
  simp [f1pmPairForwardAux, f1pmElemToPair]

private def f1pmPairBackward : F1pmPair →+* f1pm.Plus where
  toFun p := (p.pos : f1pm.Plus) + (p.neg : f1pm.Plus) * f1pmEps
  map_zero' := by simp
  map_one' := by simp
  map_add' p q := by
    simp only [F1pmPair.pos_add, F1pmPair.neg_add, Nat.cast_add, add_mul]
    rw [add_add_add_comm]
  map_mul' p q := by
    simp only [F1pmPair.pos_mul, F1pmPair.neg_mul, Nat.cast_add, Nat.cast_mul]
    have heps : (p.neg : f1pm.Plus) * f1pmEps * (q.neg * f1pmEps) = p.neg * q.neg := by
      calc (p.neg : f1pm.Plus) * f1pmEps * (q.neg * f1pmEps)
          = (p.neg * q.neg) * (f1pmEps * f1pmEps) := by
            rw [mul_assoc, mul_left_comm f1pmEps (q.neg : f1pm.Plus), ← mul_assoc, mul_assoc]
        _ = p.neg * q.neg := by rw [f1pmEps_mul_f1pmEps, mul_one]
    have hcomm : (p.neg : f1pm.Plus) * q.pos * f1pmEps =
        (p.neg : f1pm.Plus) * f1pmEps * q.pos := by
      rw [mul_assoc, mul_comm (q.pos : f1pm.Plus) f1pmEps, ← mul_assoc]
    calc ((p.pos : f1pm.Plus) * q.pos + p.neg * q.neg) +
          ((p.pos : f1pm.Plus) * q.neg + p.neg * q.pos) * f1pmEps
        = ((p.pos : f1pm.Plus) * q.pos + (p.neg * f1pmEps) * (q.neg * f1pmEps)) +
            ((p.pos : f1pm.Plus) * (q.neg * f1pmEps) + (p.neg * f1pmEps) * q.pos) := by
          rw [heps, add_mul, hcomm, mul_assoc (p.pos : f1pm.Plus)]
      _ = ((p.pos : f1pm.Plus) * q.pos + p.pos * (q.neg * f1pmEps)) +
            ((p.neg : f1pm.Plus) * f1pmEps * q.pos + (p.neg * f1pmEps) * (q.neg * f1pmEps)) := by
          rw [add_add_add_comm, add_comm ((p.neg : f1pm.Plus) * f1pmEps * (q.neg * f1pmEps))]
      _ = ((p.pos : f1pm.Plus) + p.neg * f1pmEps) * (q.pos + q.neg * f1pmEps) := by
          rw [add_mul, mul_add, mul_add]

private lemma f1pmPairBackward_mono {p q : F1pmPair} (hpq : p ≤ q) :
    f1pmPairBackward p ≤ f1pmPairBackward q := by
  rcases hpq with ⟨k, hkp, hkn⟩
  change (p.pos : f1pm.Plus) + p.neg * f1pmEps ≤ (q.pos : f1pm.Plus) + q.neg * f1pmEps
  rw [hkp, hkn, Nat.cast_add, Nat.cast_add, add_mul]
  have hk0 : (0 : f1pm.Plus) ≤ (k : f1pm.Plus) * (1 + f1pmEps) := by
    simpa only [mul_zero] using
      mul_le_mul' (le_rfl : (k : f1pm.Plus) ≤ k) zero_le_one_add_f1pmEps
  calc (p.pos : f1pm.Plus) + p.neg * f1pmEps
      = ((p.pos : f1pm.Plus) + p.neg * f1pmEps) + 0 := (add_zero _).symm
    _ ≤ ((p.pos : f1pm.Plus) + p.neg * f1pmEps) + (k : f1pm.Plus) * (1 + f1pmEps) :=
        add_le_add le_rfl hk0
    _ = ((p.pos : f1pm.Plus) + k) + ((p.neg : f1pm.Plus) * f1pmEps + k * f1pmEps) := by
        rw [mul_add, mul_one, add_add_add_comm]

private lemma f1pm_mk_zero :
    (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel F1pmElem.zero : f1pm.Plus) =
      (0 : f1pm.Plus) :=
  (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel).map_zero

private lemma f1pm_mk_one :
    (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel F1pmElem.one : f1pm.Plus) =
      (1 : f1pm.Plus) :=
  (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel).map_one

end

end Expose1

section NonExpose1

public noncomputable section

/-- Canonical semiring isomorphism `f1pm.Plus ≃+* F1pmPair`
($\mathbb{N} \oplus \mathbb{N}\epsilon$). -/
def f1pmPairEquiv : f1pm.Plus ≃+* F1pmPair :=
  RingEquiv.ofRingHom f1pmPairForward.toRingHom f1pmPairBackward
    (by
      ext p
      · simp [f1pmPairBackward, f1pmPairForward_eps]
      · simp [f1pmPairBackward, f1pmPairForward_eps])
    (by
      let g₁ : OrderedBlueprint.Hom f1pm f1pm :=
        { toOrderRingHom :=
            { toRingHom := f1pmPairBackward.comp f1pmPairForward.toRingHom
              monotone' := fun _ _ h ↦
                f1pmPairBackward_mono (OrderHomClass.monotone f1pmPairForward h) }
          map_mem_bullet' := by
            rintro x hx
            obtain ⟨d, rfl⟩ :=
              (OrderedBlueprint.ofMonoidQuot.mem_bullet_iff F1pmElem f1pmRel x).mp hx
            cases d with
            | zero =>
              rw [show F1pmElem.zero = 0 from rfl,
                map_zero (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel)]
              change f1pmPairBackward (f1pmPairForward 0) ∈ f1pm.bullet
              simp [f1pm.zero_mem_bullet]
            | one =>
              rw [show F1pmElem.one = 1 from rfl,
                map_one (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel)]
              change f1pmPairBackward (f1pmPairForward 1) ∈ f1pm.bullet
              simp [f1pm.one_mem_bullet]
            | eps =>
              change f1pmPairBackward (f1pmPairForward f1pmEps) ∈ f1pm.bullet
              rw [f1pmPairForward_eps]
              change ((0 : ℕ) : f1pm.Plus) + ((1 : ℕ) : f1pm.Plus) * f1pmEps ∈ f1pm.bullet
              simp [f1pmEps_mem_bullet] }
      have hhom : g₁ = OrderedBlueprint.Hom.id f1pm := by
        apply OrderedBlueprint.ofMonoidQuot.hom_ext
        intro d
        cases d with
        | zero =>
          change g₁ (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel 0) =
            OrderedBlueprint.Hom.id f1pm (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel 0)
          rw [map_zero (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel)]
          change f1pmPairBackward (f1pmPairForward 0) = 0
          simp
        | one =>
          change g₁ (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel 1) =
            OrderedBlueprint.Hom.id f1pm (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel 1)
          rw [map_one (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel)]
          change f1pmPairBackward (f1pmPairForward 1) = 1
          simp
        | eps =>
          change f1pmPairBackward (f1pmPairForward f1pmEps) = f1pmEps
          rw [f1pmPairForward_eps]
          change ((0 : ℕ) : f1pm.Plus) + ((1 : ℕ) : f1pm.Plus) * f1pmEps = f1pmEps
          simp
      exact congrArg (fun h : OrderedBlueprint.Hom f1pm f1pm ↦ h.toOrderRingHom.toRingHom) hhom)

/-- Evaluating `f1pmPairEquiv` on `1`. -/
@[simp, grind =]
theorem f1pmPairEquiv_one : f1pmPairEquiv 1 = 1 :=
  f1pmPairEquiv.map_one

/-- Evaluating `f1pmPairEquiv` on `f1pmEps`. -/
@[simp, grind =]
theorem f1pmPairEquiv_eps : f1pmPairEquiv f1pmEps = ⟨0, 1⟩ := by
  change f1pmPairForward f1pmEps = ⟨0, 1⟩
  exact f1pmPairForward_eps

/-- Evaluating `f1pmPairEquiv.symm` on `p`. -/
@[simp, grind =]
theorem f1pmPairEquiv_symm_apply (p : F1pmPair) :
    f1pmPairEquiv.symm p = (p.pos : f1pm.Plus) + (p.neg : f1pm.Plus) * f1pmEps := by
  rfl

/-- `f1pmPairEquiv` preserves and reflects `≤`. -/
@[simp, grind =]
theorem f1pmPairEquiv_le_iff (x y : f1pm.Plus) :
    f1pmPairEquiv x ≤ f1pmPairEquiv y ↔ x ≤ y := by
  constructor
  · intro h
    have hback := f1pmPairBackward_mono h
    change f1pmPairEquiv.symm (f1pmPairEquiv x) ≤ f1pmPairEquiv.symm (f1pmPairEquiv y) at hback
    rwa [RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at hback
  · intro h
    change f1pmPairForward x ≤ f1pmPairForward y
    exact OrderHomClass.monotone f1pmPairForward h

/-- In `f1pm.Plus`, `1 ≠ ε`. -/
theorem one_ne_f1pmEps : (1 : f1pm.Plus) ≠ f1pmEps := by
  intro h
  have hp := congrArg (fun x ↦ (f1pmPairEquiv x).pos) h
  simp at hp

/-- In `f1pm.Plus`, `1 + ε ∉ f1pm.bullet`. -/
theorem one_add_f1pmEps_notMem_bullet : (1 + f1pmEps : f1pm.Plus) ∉ f1pm.bullet := by
  intro h
  obtain ⟨d, hd⟩ := (OrderedBlueprint.ofMonoidQuot.mem_bullet_iff F1pmElem f1pmRel
    (1 + f1pmEps : f1pm.Plus)).mp h
  cases d with
  | zero =>
    have hd' : (0 : f1pm.Plus) = 1 + f1pmEps := f1pm_mk_zero.symm.trans hd
    have h0 := congrArg (fun x ↦ (f1pmPairEquiv x).pos) hd'
    simp at h0
  | one =>
    have hd' : (1 : f1pm.Plus) = 1 + f1pmEps := f1pm_mk_one.symm.trans hd
    have h0 := congrArg (fun x ↦ (f1pmPairEquiv x).neg) hd'
    simp at h0
  | eps =>
    have hd' : f1pmEps = 1 + f1pmEps := hd
    have h0 := congrArg (fun x ↦ (f1pmPairEquiv x).pos) hd'
    simp at h0

private def f1pmPairToElem (p : F1pmPair) : F1pmElem :=
  if p.pos = 0 then if p.neg = 0 then F1pmElem.zero else F1pmElem.eps else F1pmElem.one

/-- Canonical multiplicative isomorphism `F1pmElem ≃* f1pm.bullet`. -/
def f1pmBulletEquiv : F1pmElem ≃* f1pm.bullet where
  toFun d := ⟨OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel d,
    OrderedBlueprint.ofMonoidQuot.mk_mem_bullet F1pmElem f1pmRel d⟩
  invFun x := f1pmPairToElem (f1pmPairEquiv x.1)
  left_inv d := by
    cases d
    · change f1pmPairToElem (f1pmPairEquiv
        (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel F1pmElem.zero : f1pm.Plus)) =
        F1pmElem.zero
      rw [f1pm_mk_zero]
      simp [f1pmPairToElem]
    · change f1pmPairToElem (f1pmPairEquiv
        (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel F1pmElem.one : f1pm.Plus)) =
        F1pmElem.one
      rw [f1pm_mk_one]
      simp [f1pmPairToElem]
    · change f1pmPairToElem (f1pmPairEquiv f1pmEps) = F1pmElem.eps
      simp [f1pmPairToElem]
  right_inv x := by
    obtain ⟨d, hd⟩ := (OrderedBlueprint.ofMonoidQuot.mem_bullet_iff F1pmElem f1pmRel x.1).mp x.2
    apply Subtype.ext
    change (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel
        (f1pmPairToElem (f1pmPairEquiv x.1)) : f1pm.Plus) = x.1
    cases d
    · have hx0 : x.1 = (0 : f1pm.Plus) := hd.symm.trans f1pm_mk_zero
      rw [hx0, map_zero]
      simp only [f1pmPairToElem, F1pmPair.pos_zero, F1pmPair.neg_zero, ↓reduceIte]
      exact f1pm_mk_zero
    · have hx1 : x.1 = (1 : f1pm.Plus) := hd.symm.trans f1pm_mk_one
      rw [hx1, map_one]
      simp only [f1pmPairToElem, F1pmPair.pos_one, one_ne_zero, ↓reduceIte]
      exact f1pm_mk_one
    · have hxe : x.1 = f1pmEps := hd.symm
      rw [hxe, f1pmPairEquiv_eps]
      simp only [f1pmPairToElem, ↓reduceIte, one_ne_zero]
      rfl
  map_mul' a b := Subtype.ext <| map_mul (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel) a b

/-- Evaluating `f1pmBulletEquiv` on `F1pmElem.eps`. -/
@[simp, grind =]
theorem coe_f1pmBulletEquiv_eps : ((f1pmBulletEquiv F1pmElem.eps : f1pm.bullet) : f1pm.Plus) =
    f1pmEps := by
  rfl

end

end NonExpose1

section Expose2

@[expose] public noncomputable section

/-! ### 2. $\mathbb{F}_1^\pm$-Algebras -/

/-- Typeclass characterizing an $\mathbb{F}_1^\pm$-algebra: an ordered blueprint `B` equipped
with a distinguished involution `ε ∈ B.bullet` satisfying `0 ≤ 1 + ε`. -/
class F1pmAlgebra (B : OrderedBlueprint.{u}) where
  /-- Distinguished element `ε` acting as `-1`. -/
  eps : B.Plus
  /-- `ε` belongs to `B.bullet`. -/
  eps_mem_bullet' : eps ∈ B.bullet
  /-- `ε * ε = 1`. -/
  eps_mul_eps' : eps * eps = 1
  /-- The sign relation `0 ≤ 1 + ε`. -/
  zero_le_one_add_eps' : (0 : B.Plus) ≤ 1 + eps

namespace F1pmAlgebra

variable (B : OrderedBlueprint.{u}) [F1pmAlgebra B]

/-- `F1pmAlgebra.eps B` belongs to `B.bullet`. -/
@[simp]
theorem eps_mem_bullet : F1pmAlgebra.eps (B := B) ∈ B.bullet :=
  F1pmAlgebra.eps_mem_bullet'

/-- `F1pmAlgebra.eps B` squares to `1`. -/
@[simp]
theorem eps_mul_eps : F1pmAlgebra.eps (B := B) * F1pmAlgebra.eps (B := B) = 1 :=
  F1pmAlgebra.eps_mul_eps'

/-- `F1pmAlgebra.eps B ^ 2 = 1`. -/
@[simp]
theorem eps_sq : F1pmAlgebra.eps (B := B) ^ 2 = 1 := by
  rw [sq, eps_mul_eps]

/-- `0 ≤ 1 + F1pmAlgebra.eps B` in `B.Plus`. -/
@[simp]
theorem zero_le_one_add_eps : (0 : B.Plus) ≤ 1 + F1pmAlgebra.eps (B := B) :=
  F1pmAlgebra.zero_le_one_add_eps'

/-- Invertibility of `ε` inside `B.bullet`. -/
def epsUnit : B.bulletˣ where
  val := ⟨F1pmAlgebra.eps (B := B), eps_mem_bullet B⟩
  inv := ⟨F1pmAlgebra.eps (B := B), eps_mem_bullet B⟩
  val_inv := Subtype.ext (eps_mul_eps B)
  inv_val := Subtype.ext (eps_mul_eps B)

/-- Powers of `ε` lie in `B.bullet`. -/
@[simp]
theorem eps_pow_mem_bullet (k : ℕ) : F1pmAlgebra.eps (B := B) ^ k ∈ B.bullet :=
  B.bullet.pow_mem (eps_mem_bullet B) k

/-- Parity reduction for powers `ε ^ k` in an $\mathbb{F}_1^\pm$-algebra. -/
theorem eps_pow_add_two (k : ℕ) :
    F1pmAlgebra.eps (B := B) ^ (k + 2) = F1pmAlgebra.eps (B := B) ^ k := by
  rw [pow_add, eps_sq, mul_one]

/-- Even powers of `ε` equal `1`. -/
theorem eps_pow_two_mul (k : ℕ) :
    F1pmAlgebra.eps (B := B) ^ (2 * k) = 1 := by
  rw [pow_mul, eps_sq, one_pow]

/-- Any quotient ordered blueprint `B.quot r hr` inherits an $\mathbb{F}_1^\pm$-algebra
structure. -/
instance instQuot (r : SemiringPreorder B.Plus) (hr : ∀ a b : B.Plus, a ≤ b → r a b) :
    F1pmAlgebra (B.quot r hr) where
  eps := B.quotMk r hr (F1pmAlgebra.eps (B := B))
  eps_mem_bullet' := ⟨F1pmAlgebra.eps (B := B), eps_mem_bullet B, rfl⟩
  eps_mul_eps' := by
    rw [← (B.quotMk r hr).map_mul, eps_mul_eps, (B.quotMk r hr).map_one]
  zero_le_one_add_eps' := by
    rw [← (B.quotMk r hr).map_zero, ← (B.quotMk r hr).map_one, ← (B.quotMk r hr).map_add]
    exact (B.quotMk r hr).mono (zero_le_one_add_eps B)

/-- Generated quotient `B.quotGen H` inherits an $\mathbb{F}_1^\pm$-algebra structure. -/
instance instQuotGen (H : B.Plus → B.Plus → Prop) : F1pmAlgebra (B.quotGen H) :=
  instQuot B (B.preorderGen H) (B.le_preorderGen H)

/-- Algebraic hull `B.hull` inherits an $\mathbb{F}_1^\pm$-algebra structure. -/
instance instHull : F1pmAlgebra B.hull :=
  instQuot B B.hullPreorder B.le_hullPreorder

@[simp]
theorem eps_quotGen (H : B.Plus → B.Plus → Prop) :
    F1pmAlgebra.eps (B := B.quotGen H) = B.quotGenMk H (F1pmAlgebra.eps (B := B)) := rfl

@[simp]
theorem eps_hull :
    F1pmAlgebra.eps (B := B.hull) = B.hullMk (F1pmAlgebra.eps (B := B)) := rfl

end F1pmAlgebra

instance instF1pmAlgebraF1pm : F1pmAlgebra f1pm where
  eps := f1pmEps
  eps_mem_bullet' := f1pmEps_mem_bullet
  eps_mul_eps' := f1pmEps_mul_f1pmEps
  zero_le_one_add_eps' := zero_le_one_add_f1pmEps

@[simp]
theorem eps_f1pm : F1pmAlgebra.eps (B := f1pm) = f1pmEps := rfl

/-- Any $B$-algebra `A` over a commutative $\mathbb{F}_1^\pm$-algebra `B` is naturally an
$\mathbb{F}_1^\pm$-algebra via `algebraMap`. -/
@[instance_reducible]
def f1pmAlgebraOfAlgebra (B : OrderedBlueprint.{u}) (A : OrderedBlueprint.{v})
    [B.IsComm] [BlueprintAlgebra B A] [F1pmAlgebra B] : F1pmAlgebra A where
  eps := algebraMap B.Plus A.Plus (F1pmAlgebra.eps (B := B))
  eps_mem_bullet' :=
    BlueprintAlgebra.algebraMap_mem_bullet (B := B) (A := A) (F1pmAlgebra.eps_mem_bullet B)
  eps_mul_eps' := by
    rw [← map_mul, F1pmAlgebra.eps_mul_eps, map_one]
  zero_le_one_add_eps' := by
    rw [← map_zero (algebraMap B.Plus A.Plus), ← map_one (algebraMap B.Plus A.Plus), ← map_add]
    exact BlueprintAlgebra.algebraMap_mono (B := B) (A := A) (F1pmAlgebra.zero_le_one_add_eps B)

end

end Expose2

section NonExposeHom

public noncomputable section

private def f1pmToBulletHom (B : OrderedBlueprint.{u})
    (e : {e : B.Plus // e ∈ B.bullet ∧ e * e = 1 ∧ (0 : B.Plus) ≤ 1 + e}) :
    F1pmElem →*₀ B.bullet where
  toFun
    | .zero => ⟨0, B.zero_mem_bullet⟩
    | .one => ⟨1, B.one_mem_bullet⟩
    | .eps => ⟨e.1, e.2.1⟩
  map_zero' := rfl
  map_one' := rfl
  map_mul' a b := by
    cases a <;> cases b <;> apply Subtype.ext
    · exact (zero_mul (0 : B.Plus)).symm
    · exact (zero_mul (1 : B.Plus)).symm
    · exact (zero_mul e.1).symm
    · exact (mul_zero (1 : B.Plus)).symm
    · exact (one_mul (1 : B.Plus)).symm
    · exact (one_mul e.1).symm
    · exact (mul_zero e.1).symm
    · exact (mul_one e.1).symm
    · exact e.2.2.1.symm

private lemma f1pmToBulletHom_spec (B : OrderedBlueprint.{u})
    (e : {e : B.Plus // e ∈ B.bullet ∧ e * e = 1 ∧ (0 : B.Plus) ≤ 1 + e}) :
    ∀ a b : PointedMonoidAlgebra F1pmElem, f1pmRel a b →
      OrderedBlueprint.ofMonoid.lift (f1pmToBulletHom B e) a ≤
        OrderedBlueprint.ofMonoid.lift (f1pmToBulletHom B e) b := by
  rintro a b ⟨rfl, rfl⟩
  have h0 : OrderedBlueprint.ofMonoid.lift (f1pmToBulletHom B e)
      (0 : (OrderedBlueprint.ofMonoid F1pmElem).Plus) = 0 :=
    OrderedBlueprint.Hom.map_zero _
  have hadd : OrderedBlueprint.ofMonoid.lift (f1pmToBulletHom B e)
      ((PointedMonoidAlgebra.of F1pmElem.one : (OrderedBlueprint.ofMonoid F1pmElem).Plus) +
        (PointedMonoidAlgebra.of F1pmElem.eps : (OrderedBlueprint.ofMonoid F1pmElem).Plus)) =
      OrderedBlueprint.ofMonoid.lift (f1pmToBulletHom B e)
        (PointedMonoidAlgebra.of F1pmElem.one) +
      OrderedBlueprint.ofMonoid.lift (f1pmToBulletHom B e)
        (PointedMonoidAlgebra.of F1pmElem.eps) :=
    OrderedBlueprint.Hom.map_add _ _ _
  calc OrderedBlueprint.ofMonoid.lift (f1pmToBulletHom B e)
        (0 : (OrderedBlueprint.ofMonoid F1pmElem).Plus)
      = 0 := h0
    _ ≤ 1 + e.1 := e.2.2.2
    _ = OrderedBlueprint.ofMonoid.lift (f1pmToBulletHom B e)
          (PointedMonoidAlgebra.of F1pmElem.one) +
        OrderedBlueprint.ofMonoid.lift (f1pmToBulletHom B e)
          (PointedMonoidAlgebra.of F1pmElem.eps) := by
        rw [OrderedBlueprint.ofMonoid.lift_of, OrderedBlueprint.ofMonoid.lift_of]
        rfl
    _ = OrderedBlueprint.ofMonoid.lift (f1pmToBulletHom B e)
          (PointedMonoidAlgebra.of F1pmElem.one + PointedMonoidAlgebra.of F1pmElem.eps) :=
        hadd.symm

/-- Universal equivalence between morphisms `OrderedBlueprint.Hom f1pm B` and $\mathbb{F}_1^\pm$
structures on `B`. -/
def f1pmHomEquiv (B : OrderedBlueprint.{u}) :
    OrderedBlueprint.Hom f1pm B ≃
      {e : B.Plus // e ∈ B.bullet ∧ e * e = 1 ∧ (0 : B.Plus) ≤ 1 + e} where
  toFun f :=
    ⟨f f1pmEps, f.map_mem_bullet f1pmEps_mem_bullet,
      by rw [← f.map_mul, f1pmEps_mul_f1pmEps, f.map_one],
      by
        have h := f.mono zero_le_one_add_f1pmEps
        simpa [f.map_zero, f.map_add, f.map_one] using h⟩
  invFun e :=
    OrderedBlueprint.ofMonoidQuot.lift f1pmRel (f1pmToBulletHom B e) (f1pmToBulletHom_spec B e)
  left_inv f := by
    apply OrderedBlueprint.ofMonoidQuot.hom_ext
    intro d
    cases d
    · calc (OrderedBlueprint.ofMonoidQuot.lift f1pmRel
              (f1pmToBulletHom B _) _)
            (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel F1pmElem.zero)
          = (OrderedBlueprint.ofMonoidQuot.lift f1pmRel
              (f1pmToBulletHom B _) _) 0 :=
            congrArg _ (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel).map_zero
        _ = 0 := OrderedBlueprint.Hom.map_zero _
        _ = f 0 := f.map_zero.symm
        _ = f (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel F1pmElem.zero) :=
            congrArg f f1pm_mk_zero.symm
    · calc (OrderedBlueprint.ofMonoidQuot.lift f1pmRel
              (f1pmToBulletHom B _) _)
            (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel F1pmElem.one)
          = (OrderedBlueprint.ofMonoidQuot.lift f1pmRel
              (f1pmToBulletHom B _) _) 1 :=
            congrArg _ (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel).map_one
        _ = 1 := OrderedBlueprint.Hom.map_one _
        _ = f 1 := f.map_one.symm
        _ = f (OrderedBlueprint.ofMonoidQuot.mk F1pmElem f1pmRel F1pmElem.one) :=
            congrArg f f1pm_mk_one.symm
    · exact OrderedBlueprint.ofMonoidQuot.lift_mk f1pmRel _ _ F1pmElem.eps
  right_inv e := Subtype.ext <|
    OrderedBlueprint.ofMonoidQuot.lift_mk f1pmRel (f1pmToBulletHom B e)
      (f1pmToBulletHom_spec B e) F1pmElem.eps

@[simp, grind =]
theorem f1pmHomEquiv_apply (B : OrderedBlueprint.{u}) (f : OrderedBlueprint.Hom f1pm B) :
    (f1pmHomEquiv B f).1 = f f1pmEps := by rfl

@[simp, grind =]
theorem f1pmHomEquiv_symm_eps (B : OrderedBlueprint.{u})
    (e : {e : B.Plus // e ∈ B.bullet ∧ e * e = 1 ∧ (0 : B.Plus) ≤ 1 + e}) :
    (f1pmHomEquiv B).symm e f1pmEps = e.1 :=
  OrderedBlueprint.ofMonoidQuot.lift_mk f1pmRel (f1pmToBulletHom B e)
    (f1pmToBulletHom_spec B e) F1pmElem.eps

end

end NonExposeHom

section Expose2b

@[expose] public noncomputable section

/-! ### 3. Idempotent Ordered Blueprints and Quotient Algebra Instances -/

namespace OrderedBlueprint

section Idem

variable (B : OrderedBlueprint.{u})

/-- Relation generating $B^{\mathrm{idem}} = B \sslash \langle 1 \equiv 1 + 1 \rangle$. -/
def idemRel : B.Plus → B.Plus → Prop :=
  fun a b ↦ (a = 1 ∧ b = 1 + 1) ∨ (a = 1 + 1 ∧ b = 1)

/-- The idempotent ordered blueprint $B^{\mathrm{idem}} = B \sslash \langle 1 \equiv 1 + 1
\rangle$. -/
def idem : OrderedBlueprint.{u} :=
  B.quotGen B.idemRel

instance instIsCommIdem [B.IsComm] : B.idem.IsComm :=
  B.instIsCommQuotGen B.idemRel

/-- Canonical blueprint morphism $B \to B^{\mathrm{idem}}$. -/
def idemMk : Hom B B.idem :=
  B.quotGenMk B.idemRel

theorem idemMk_surjective : Function.Surjective B.idemMk :=
  B.quotGenMk_surjective B.idemRel

/-- Membership in `B.idem.bullet`. -/
@[simp, grind =]
theorem mem_idem_bullet_iff (x : B.idem.Plus) :
    x ∈ B.idem.bullet ↔ ∃ b ∈ B.bullet, B.idemMk b = x :=
  B.mem_quotGen_bullet_iff B.idemRel x

/-- In `B.idem.Plus`, addition is idempotent: `x + x = x`. -/
@[simp]
theorem idem_add_self (x : B.idem.Plus) : x + x = x := by
  have h12 : (1 : B.idem.Plus) + 1 = 1 := by
    apply le_antisymm
    · have h := B.quotGenMk_le_of_rel (H := B.idemRel) (Or.inr ⟨rfl, rfl⟩)
      change B.idemMk (1 + 1) ≤ B.idemMk 1 at h
      rwa [B.idemMk.map_add, B.idemMk.map_one] at h
    · have h := B.quotGenMk_le_of_rel (H := B.idemRel) (Or.inl ⟨rfl, rfl⟩)
      change B.idemMk 1 ≤ B.idemMk (1 + 1) at h
      rwa [B.idemMk.map_add, B.idemMk.map_one] at h
  calc x + x = 1 * x + 1 * x := by rw [one_mul]
    _ = (1 + 1) * x := (add_mul 1 1 x).symm
    _ = 1 * x := by rw [h12]
    _ = x := one_mul x

instance instStdIdempotentOpIdem :
    Std.IdempotentOp ((· + ·) : B.idem.Plus → B.idem.Plus → B.idem.Plus) :=
  ⟨B.idem_add_self⟩

instance instF1pmAlgebraIdem [F1pmAlgebra B] : F1pmAlgebra B.idem :=
  F1pmAlgebra.instQuotGen B B.idemRel

@[simp]
theorem eps_idem [F1pmAlgebra B] :
    F1pmAlgebra.eps (B := B.idem) = B.idemMk (F1pmAlgebra.eps (B := B)) := rfl

private def idemTargetPreorder {S : Type v} [Semiring S]
    [Std.IdempotentOp ((· + ·) : S → S → S)] (f : B.Plus →+* S) :
    SemiringPreorder B.Plus where
  le a b := f a + f b = f b
  refl' a := add_idem (f a)
  trans' {a b c} hab hbc := by
    calc f a + f c = f a + (f b + f c) := by rw [hbc]
      _ = (f a + f b) + f c := (add_assoc _ _ _).symm
      _ = f b + f c := by rw [hab]
      _ = f c := hbc
  add_left' c {a b} hab := by
    simp only [map_add]
    calc (f c + f a) + (f c + f b)
        = (f c + f c) + (f a + f b) := add_add_add_comm _ _ _ _
      _ = f c + f b := by rw [add_idem (f c), hab]
  add_right' {a b} c hab := by
    simp only [map_add]
    calc (f a + f c) + (f b + f c)
        = (f a + f b) + (f c + f c) := add_add_add_comm _ _ _ _
      _ = f b + f c := by rw [hab, add_idem (f c)]
  mul_left' c {a b} hab := by
    simp only [map_mul, ← mul_add, hab]
  mul_right' {a b} c hab := by
    simp only [map_mul, ← add_mul, hab]

end Idem

end OrderedBlueprint

end

end Expose2b

section NonExpose2

public noncomputable section

namespace OrderedBlueprint

section IdemLift

variable (B : OrderedBlueprint.{u})

/-- Universal semiring lift out of `B.idem.Plus` into any additively idempotent semiring `S`
from a semiring map `f : B.Plus →+* S` sending `a ≤ b` to `f a + f b = f b`. -/
def idemLiftRingHom {S : Type v} [Semiring S] [Std.IdempotentOp ((· + ·) : S → S → S)]
    (f : B.Plus →+* S) (hf : ∀ a b : B.Plus, a ≤ b → f a + f b = f b) :
    B.idem.Plus →+* S where
  toFun x := @Quotient.liftOn _ _ (B.preorderGen B.idemRel).equivCon.toSetoid x f fun a b hab ↦ by
    have hle : B.preorderGen B.idemRel ≤ B.idemTargetPreorder f := by
      refine semiringPreorderGen_le.mpr ?_
      rintro u v (huv | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hf _ _ huv
      · change f 1 + f (1 + 1) = f (1 + 1)
        rw [map_add, map_one, ← add_assoc, add_idem (1 : S), add_idem (1 : S)]
      · change f (1 + 1) + f 1 = f 1
        rw [map_add, map_one, add_assoc, add_idem (1 : S), add_idem (1 : S)]
    have h₁ : f a + f b = f b := hle hab.1
    have h₂ : f b + f a = f a := hle hab.2
    rw [← h₂, add_comm, h₁]
  map_zero' := f.map_zero
  map_one' := f.map_one
  map_add' := (B.preorderGen B.idemRel).quotient_ind₂ fun a b ↦ f.map_add a b
  map_mul' := (B.preorderGen B.idemRel).quotient_ind₂ fun a b ↦ f.map_mul a b

/-- Evaluating `B.idemLiftRingHom` on `B.idemMk a`. -/
@[simp, grind =]
theorem idemLiftRingHom_idemMk {S : Type v} [Semiring S]
    [Std.IdempotentOp ((· + ·) : S → S → S)] (f : B.Plus →+* S)
    (hf : ∀ a b : B.Plus, a ≤ b → f a + f b = f b) (a : B.Plus) :
    B.idemLiftRingHom f hf (B.idemMk a) = f a := by
  rfl

/-- Uniqueness of semiring homomorphisms out of `B.idem.Plus`. -/
@[ext]
theorem idem_ringHom_ext {S : Type v} [Semiring S] {g₁ g₂ : B.idem.Plus →+* S}
    (h : g₁.comp B.idemMk.toOrderRingHom.toRingHom =
      g₂.comp B.idemMk.toOrderRingHom.toRingHom) : g₁ = g₂ :=
  RingHom.ext fun x ↦ by
    obtain ⟨a, rfl⟩ := B.idemMk_surjective x
    exact DFunLike.congr_fun h a

end IdemLift

end OrderedBlueprint

end

end NonExpose2

section Expose3

@[expose] public noncomputable section

namespace BlueprintAlgebra

section HullIdemAlgebra

variable (B : OrderedBlueprint.{u}) (A : OrderedBlueprint.{v}) [B.IsComm] [BlueprintAlgebra B A]

/-- Induced `B.hull.Plus`-algebra structure on `A.hull.Plus`. -/
instance instAlgebraHull : Algebra B.hull.Plus A.hull.Plus :=
  RingHom.toAlgebra' (hullRingHom B A) fun x y ↦ by
    obtain ⟨b, rfl⟩ := B.hullMk_surjective x
    obtain ⟨a, rfl⟩ := A.hullMk_surjective y
    change A.hullMk (algebraMap B.Plus A.Plus b) * A.hullMk a =
      A.hullMk a * A.hullMk (algebraMap B.Plus A.Plus b)
    rw [← A.hullMk.map_mul, ← A.hullMk.map_mul, Algebra.commutes]

@[simp]
theorem algebraMap_hull (x : B.Plus) :
    algebraMap B.hull.Plus A.hull.Plus (B.hullMk x) =
      A.hullMk (algebraMap B.Plus A.Plus x) := rfl

/-- Canonical ring homomorphism `B.idem.Plus →+* A.idem.Plus`. -/
def idemRingHom : B.idem.Plus →+* A.idem.Plus :=
  (B.quotGenLift B.idemRel ((A.idemMk).comp (algebraMapHom B A)) fun _ _ hrel ↦ by
    rcases hrel with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := A.quotGenMk_le_of_rel (H := A.idemRel) (Or.inl ⟨rfl, rfl⟩)
      change A.idemMk 1 ≤ A.idemMk (1 + 1) at h
      simpa only [OrderedBlueprint.Hom.comp_apply, algebraMapHom_apply, map_one, map_add] using h
    · have h := A.quotGenMk_le_of_rel (H := A.idemRel) (Or.inr ⟨rfl, rfl⟩)
      change A.idemMk (1 + 1) ≤ A.idemMk 1 at h
      simpa only [OrderedBlueprint.Hom.comp_apply, algebraMapHom_apply, map_one, map_add]
        using h).toOrderRingHom.toRingHom

/-- Evaluating `idemRingHom` on `B.idemMk`. -/
@[simp, grind =]
theorem idemRingHom_idemMk (b : B.Plus) :
    idemRingHom B A (B.idemMk b) = A.idemMk (algebraMap B.Plus A.Plus b) := rfl

/-- Induced `B.idem.Plus`-algebra structure on `A.idem.Plus`. -/
instance instAlgebraIdem : Algebra B.idem.Plus A.idem.Plus :=
  RingHom.toAlgebra' (idemRingHom B A) fun x y ↦ by
    obtain ⟨b, rfl⟩ := B.idemMk_surjective x
    obtain ⟨a, rfl⟩ := A.idemMk_surjective y
    change A.idemMk (algebraMap B.Plus A.Plus b) * A.idemMk a =
      A.idemMk a * A.idemMk (algebraMap B.Plus A.Plus b)
    rw [← A.idemMk.map_mul, ← A.idemMk.map_mul, Algebra.commutes]

@[simp]
theorem algebraMap_idem (x : B.Plus) :
    algebraMap B.idem.Plus A.idem.Plus (B.idemMk x) =
      A.idemMk (algebraMap B.Plus A.Plus x) := rfl

end HullIdemAlgebra

end BlueprintAlgebra

end

end Expose3

end Blueprint
