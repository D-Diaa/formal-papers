/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.AffineCartier
public import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.CechCartier
public import PaperLib.AlgebraicGeometry.Picard.Ample
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
import Mathlib.Data.Nat.Choose.Dvd

/-!
# Frobenius Twist Algebra and Invertible-Sheaf Tensor Equivalences

This module provides the semilinear algebra infrastructure for Deligne–Illusie:

1. The Frobenius twist wrappers `Twisted B`, `TwistedMod M`, `CompMod M`, with `k`-algebra,
   `A₂`-algebra, smoothness, and pushout transfer, plus semilinear equivalences for Kähler
   differentials, exterior powers, and tensor products.
2. The choice-free, restriction-natural Frobenius tensor equivalence
   `(Ω ⊗[B'] TwistedMod Γ(L, U)) ≃+ (Ω ⊗[B] Γ(L^{⊗p}, U))` via `InvertibleSheaf.npowSection`.
-/

@[expose] public section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators TensorProduct MonoidalCategory

namespace AlgebraicGeometry.NoriConnectivityLefschetz

namespace DeligneIllusie

universe u

/-! ### 1. Frobenius Twist Wrapper and Semilinear Equivalences -/

section TwistedAlgebra

/-- Wrapper equipping a commutative ring `B` with twisted scalar actions (used for `B'` and `B₂'`).
-/
structure Twisted (B : Type u) where
  /-- The underlying element. -/
  val : B

/-- Wrapper equipping a `B`-module `M` with a `Twisted B`-module structure. -/
structure TwistedMod (M : Type u) where
  /-- The underlying element. -/
  val : M

@[ext]
lemma Twisted.ext {B : Type u} {x y : Twisted B} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact h

@[ext]
lemma TwistedMod.ext {M : Type u} {x y : TwistedMod M} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact h

/-- Equivalence `B ≃ Twisted B`. -/
def twistedEquiv (B : Type u) : B ≃ Twisted B where
  toFun := Twisted.mk
  invFun := Twisted.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence `M ≃ TwistedMod M`. -/
def twistedModEquiv (M : Type u) : M ≃ TwistedMod M where
  toFun := TwistedMod.mk
  invFun := TwistedMod.val
  left_inv _ := rfl
  right_inv _ := rfl

instance instCommRingTwisted {B : Type u} [CommRing B] : CommRing (Twisted B) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  mul x y := ⟨x.val * y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  npow n x := ⟨x.val ^ n⟩
  natCast n := ⟨n⟩
  intCast n := ⟨n⟩
  add_assoc a b c := Twisted.ext (add_assoc a.val b.val c.val)
  zero_add a := Twisted.ext (zero_add a.val)
  add_zero a := Twisted.ext (add_zero a.val)
  nsmul_zero a := Twisted.ext (zero_nsmul a.val)
  nsmul_succ n a := Twisted.ext (succ_nsmul a.val n)
  add_comm a b := Twisted.ext (add_comm a.val b.val)
  neg_add_cancel a := Twisted.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := Twisted.ext (sub_eq_add_neg a.val b.val)
  zsmul_zero' a := Twisted.ext (zero_zsmul a.val)
  zsmul_succ' n a := Twisted.ext (by
    change (↑(n + 1) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := Twisted.ext (by
    change Int.negSucc n • a.val = -((↑(n + 1) : ℤ) • a.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])
  left_distrib a b c := Twisted.ext (left_distrib a.val b.val c.val)
  right_distrib a b c := Twisted.ext (right_distrib a.val b.val c.val)
  zero_mul a := Twisted.ext (zero_mul a.val)
  mul_zero a := Twisted.ext (mul_zero a.val)
  mul_assoc a b c := Twisted.ext (mul_assoc a.val b.val c.val)
  one_mul a := Twisted.ext (one_mul a.val)
  mul_one a := Twisted.ext (mul_one a.val)
  npow_zero a := Twisted.ext (pow_zero a.val)
  npow_succ n a := Twisted.ext (pow_succ a.val n)
  natCast_zero := Twisted.ext Nat.cast_zero
  natCast_succ n := Twisted.ext (Nat.cast_succ n)
  intCast_ofNat n := Twisted.ext (Int.cast_natCast n)
  intCast_negSucc n := Twisted.ext (Int.cast_negSucc n)
  mul_comm a b := Twisted.ext (mul_comm a.val b.val)

/-- Canonical ring isomorphism `B ≃+* Twisted B`. -/
def toTwisted (B : Type u) [CommRing B] : B ≃+* Twisted B where
  toFun := Twisted.mk
  invFun := Twisted.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] lemma toTwisted_val {B : Type u} [CommRing B] (b : B) : (toTwisted B b).val = b := rfl

@[simp] lemma toTwisted_symm_mk {B : Type u} [CommRing B] (b : B) :
    (toTwisted B).symm ⟨b⟩ = b := rfl

instance instAddCommGroupTwistedMod {M : Type u} [AddCommGroup M] :
    AddCommGroup (TwistedMod M) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := TwistedMod.ext (add_assoc a.val b.val c.val)
  zero_add a := TwistedMod.ext (zero_add a.val)
  add_zero a := TwistedMod.ext (add_zero a.val)
  nsmul_zero a := TwistedMod.ext (zero_nsmul a.val)
  nsmul_succ n a := TwistedMod.ext (succ_nsmul a.val n)
  add_comm a b := TwistedMod.ext (add_comm a.val b.val)
  neg_add_cancel a := TwistedMod.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := TwistedMod.ext (sub_eq_add_neg a.val b.val)
  zsmul_zero' a := TwistedMod.ext (zero_zsmul a.val)
  zsmul_succ' n a := TwistedMod.ext (by
    change (↑(n + 1) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := TwistedMod.ext (by
    change Int.negSucc n • a.val = -((↑(n + 1) : ℤ) • a.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])

/-- Canonical additive equivalence `M ≃+ TwistedMod M`. -/
def toTwistedModAdd (M : Type u) [AddCommGroup M] : M ≃+ TwistedMod M where
  toFun := TwistedMod.mk
  invFun := TwistedMod.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

instance instModuleTwistedMod {B M : Type u} [CommRing B] [AddCommGroup M] [Module B M] :
    Module (Twisted B) (TwistedMod M) where
  smul b m := ⟨b.val • m.val⟩
  one_smul m := TwistedMod.ext (one_smul B m.val)
  mul_smul a b m := TwistedMod.ext (mul_smul a.val b.val m.val)
  smul_zero a := TwistedMod.ext (smul_zero a.val)
  smul_add a m₁ m₂ := TwistedMod.ext (smul_add a.val m₁.val m₂.val)
  add_smul a b m := TwistedMod.ext (add_smul a.val b.val m.val)
  zero_smul m := TwistedMod.ext (zero_smul B m.val)

/-- Semilinear equivalence along a ring isomorphism `σ : R ≃+* S`. -/
structure SemilinEquiv {R S : Type u} [CommRing R] [CommRing S] (σ : R ≃+* S)
    (M N : Type u) [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N] where
  /-- Underlying forward map. -/
  toFun : M → N
  /-- Underlying inverse map. -/
  invFun : N → M
  /-- Left inverse law. -/
  left_inv : Function.LeftInverse invFun toFun
  /-- Right inverse law. -/
  right_inv : Function.RightInverse invFun toFun
  /-- Additivity. -/
  map_add' : ∀ x y : M, toFun (x + y) = toFun x + toFun y
  /-- Compatibility with scalar multiplication along `σ`. -/
  map_smul' : ∀ (r : R) (m : M), toFun (r • m) = σ r • toFun m

instance instEquivLikeSemilinEquiv {R S M N : Type u} [CommRing R] [CommRing S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N] {σ : R ≃+* S} :
    EquivLike (SemilinEquiv σ M N) M N where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    cases e₁; cases e₂; congr

instance instAddEquivClassSemilinEquiv {R S M N : Type u} [CommRing R] [CommRing S]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N] {σ : R ≃+* S} :
    AddEquivClass (SemilinEquiv σ M N) M N where
  map_add e := e.map_add'

namespace SemilinEquiv

variable {R S M N : Type u} [CommRing R] [CommRing S]
  [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module S N] {σ : R ≃+* S}

@[simp]
lemma map_smul (e : SemilinEquiv σ M N) (r : R) (m : M) : e (r • m) = σ r • e m :=
  e.map_smul' r m

/-- Inverse semilinear equivalence along `σ.symm`. -/
def symm (e : SemilinEquiv σ M N) : SemilinEquiv σ.symm N M where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv
  map_add' x y := EquivLike.injective e <| by
    change e.toFun (e.invFun (x + y)) = e.toFun (e.invFun x + e.invFun y)
    rw [e.right_inv, e.map_add', e.right_inv, e.right_inv]
  map_smul' s n := EquivLike.injective e <| by
    change e.toFun (e.invFun (s • n)) = e.toFun (σ.symm s • e.invFun n)
    rw [e.right_inv, e.map_smul', e.right_inv, σ.apply_symm_apply]

@[simp]
lemma symm_apply_apply (e : SemilinEquiv σ M N) (m : M) : e.symm (e m) = m :=
  e.left_inv m

@[simp]
lemma apply_symm_apply (e : SemilinEquiv σ M N) (n : N) : e (e.symm n) = n :=
  e.right_inv n

end SemilinEquiv

/-- Canonical `toTwisted B`-semilinear equivalence `SemilinEquiv (toTwisted B) M (TwistedMod M)`. -/
def toTwistedMod {B M : Type u} [CommRing B] [AddCommGroup M] [Module B M] :
    SemilinEquiv (toTwisted B) M (TwistedMod M) where
  toFun := TwistedMod.mk
  invFun := TwistedMod.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Freshman's dream `(x + y) ^ p = x ^ p + y ^ p` in any commutative ring with `(p : B) = 0`
(valid even when `B` is the zero ring). -/
lemma charP_add_pow {B : Type u} [CommRing B] {p : ℕ} [hp : Fact p.Prime]
    (hpB : (p : B) = 0) (x y : B) : (x + y) ^ p = x ^ p + y ^ p := by
  rw [add_pow, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_zero, Nat.sub_self]
  have hmid : ∑ k ∈ Finset.range (p - 1),
      x ^ (k + 1) * y ^ (p - (k + 1)) * (p.choose (k + 1) : B) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hklt : k + 1 < p := by
      rw [Finset.mem_range] at hk
      have := hp.out.two_le
      omega
    obtain ⟨m, hm⟩ := Nat.Prime.dvd_choose_self hp.out (Nat.succ_ne_zero k) hklt
    rw [hm, Nat.cast_mul, hpB, zero_mul, mul_zero]
  have hlen : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.pos).symm
  have hsum : ∑ k ∈ Finset.range (p - 1),
      x ^ (k + 1) * y ^ (p - (k + 1)) * (p.choose (k + 1) : B) + y ^ p + x ^ p =
      x ^ p + y ^ p := by
    rw [hmid, zero_add, add_comm]
  have hrw : Finset.range p = Finset.range ((p - 1) + 1) := by rw [← hlen]
  calc ∑ m ∈ Finset.range p, x ^ m * y ^ (p - m) * (p.choose m : B) + x ^ p
      = ∑ m ∈ Finset.range ((p - 1) + 1), x ^ m * y ^ (p - m) * (p.choose m : B) + x ^ p := by
        rw [hrw]
    _ = ∑ k ∈ Finset.range (p - 1),
          x ^ (k + 1) * y ^ (p - (k + 1)) * (p.choose (k + 1) : B) + y ^ p + x ^ p := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one]
    _ = x ^ p + y ^ p := hsum

/-- The relative Frobenius ring homomorphism `Twisted B →+* B`, `⟨b⟩ ↦ b ^ p`, valid in any
commutative ring `B` with `(p : B) = 0` (including the zero ring). -/
def twistedRelFrob (B : Type u) [CommRing B] {p : ℕ} [hp : Fact p.Prime] (hpB : (p : B) = 0) :
    Twisted B →+* B where
  toFun x := x.val ^ p
  map_one' := one_pow p
  map_mul' x y := mul_pow x.val y.val p
  map_zero' := zero_pow hp.out.ne_zero
  map_add' x y := charP_add_pow hpB x.val y.val

/-- The twisted `k`-algebra structure on `Twisted B`, where `c : k` acts via `Frob_k⁻¹(c)`. -/
@[instance_reducible]
noncomputable def twistedAlgebraK (k B : Type u) [Field k] (p : ℕ) [ExpChar k p]
    [PerfectRing k p] [CommRing B] [Algebra k B] : Algebra k (Twisted B) :=
  ((toTwisted B).toRingHom.comp
    ((algebraMap k B).comp (frobeniusEquiv k p).symm.toRingHom)).toAlgebra

lemma twistedAlgebraK_algebraMap {k B : Type u} [Field k] {p : ℕ} [ExpChar k p]
    [PerfectRing k p] [CommRing B] [Algebra k B] (c : k) :
    @algebraMap k (Twisted B) _ _ (twistedAlgebraK k B p) c =
      toTwisted B (algebraMap k B ((frobeniusEquiv k p).symm c)) := rfl

lemma toTwisted_algebraMap_k {k B : Type u} [Field k] {p : ℕ} [ExpChar k p]
    [PerfectRing k p] [CommRing B] [Algebra k B] (c : k) :
    let _ := twistedAlgebraK k B p
    toTwisted B (algebraMap k B c) = algebraMap k (Twisted B) (c ^ p) := by
  dsimp only
  rw [twistedAlgebraK_algebraMap]
  congr 2
  exact ((frobeniusEquiv k p).symm_apply_apply c).symm

/-- The relative Frobenius algebra structure `Algebra (Twisted B) B`. -/
@[instance_reducible]
def twistedAlgebraB'B {k B : Type u} [Field k] {p : ℕ} [Fact p.Prime] (hk : (p : k) = 0)
    [CommRing B] [Algebra k B] : Algebra (Twisted B) B :=
  (twistedRelFrob B (p := p) (by rw [← map_natCast (algebraMap k B), hk, map_zero])).toAlgebra

lemma twistedScalarTowerK {k B : Type u} [Field k] {p : ℕ} [Fact p.Prime] [ExpChar k p]
    [PerfectRing k p] (hk : (p : k) = 0) [CommRing B] [Algebra k B] :
    let _ := twistedAlgebraK k B p
    let _ := twistedAlgebraB'B (k := k) (B := B) hk
    IsScalarTower k (Twisted B) B := by
  dsimp only
  let _ := twistedAlgebraK k B p
  let _ := twistedAlgebraB'B (k := k) (B := B) hk
  refine IsScalarTower.of_algebraMap_eq' ?_
  ext c
  change algebraMap k B c = (algebraMap k B ((frobeniusEquiv k p).symm c)) ^ p
  rw [← map_pow]
  exact congrArg (algebraMap k B) ((frobeniusEquiv k p).apply_symm_apply c).symm

/-- The twisted `A₂`-algebra structure on `Twisted B₂`, where `a : A₂` acts via `hW.frob⁻¹(a)`. -/
@[instance_reducible]
def twistedAlgebraA2 {p : ℕ} {A2 k B2 : Type u} [CommRing A2] [CommRing k] [Algebra A2 k]
    (hW : W2Base p A2 k) [CommRing B2] [Algebra A2 B2] : Algebra A2 (Twisted B2) :=
  ((toTwisted B2).toRingHom.comp ((algebraMap A2 B2).comp hW.frob.symm.toRingHom)).toAlgebra

/-- The reduction algebra structure `Algebra (Twisted B₂) (Twisted B)` conjugated by `toTwisted`. -/
@[instance_reducible]
def twistedAlgebraRed {B2 B : Type u} [CommRing B2] [CommRing B] [Algebra B2 B] :
    Algebra (Twisted B2) (Twisted B) :=
  (((toTwisted B).toRingHom.comp (algebraMap B2 B)).comp (toTwisted B2).symm.toRingHom).toAlgebra

lemma w2Base_red_frob_symm {p : ℕ} {A2 k : Type u} [CommRing A2] [Field k] [Algebra A2 k]
    [ExpChar k p] [PerfectRing k p] (hW : W2Base p A2 k) (a : A2) :
    algebraMap A2 k (hW.frob.symm a) = (frobeniusEquiv k p).symm (algebraMap A2 k a) := by
  apply (frobeniusEquiv k p).injective
  rw [(frobeniusEquiv k p).apply_symm_apply]
  change (algebraMap A2 k (hW.frob.symm a)) ^ p = algebraMap A2 k a
  rw [← hW.red_frob, hW.frob.apply_symm_apply]

/-- The `A₂`-algebra structure on `Twisted B` factoring through `A₂ → k → Twisted B`. -/
@[instance_reducible]
noncomputable def twistedAlgebraA2B {A2 k B : Type u} [CommRing A2] [Field k] [Algebra A2 k]
    (p : ℕ) [ExpChar k p] [PerfectRing k p] [CommRing B] [Algebra k B] :
    Algebra A2 (Twisted B) :=
  let _ := twistedAlgebraK k B p
  ((algebraMap k (Twisted B)).comp (algebraMap A2 k)).toAlgebra

lemma twistedScalarTowerA2K {A2 k B : Type u} [CommRing A2] [Field k] [Algebra A2 k]
    (p : ℕ) [ExpChar k p] [PerfectRing k p] [CommRing B] [Algebra k B] :
    let _ := twistedAlgebraK k B p
    let _ := twistedAlgebraA2B (A2 := A2) (k := k) (B := B) p
    IsScalarTower A2 k (Twisted B) := by
  dsimp only
  let _ := twistedAlgebraK k B p
  let _ := twistedAlgebraA2B (A2 := A2) (k := k) (B := B) p
  exact IsScalarTower.of_algebraMap_eq' rfl

lemma twistedScalarTowerA2B {p : ℕ} {A2 k B2 B : Type u} [CommRing A2] [Field k] [Algebra A2 k]
    [ExpChar k p] [PerfectRing k p] (hW : W2Base p A2 k)
    [CommRing B2] [CommRing B] [Algebra A2 B2] [Algebra A2 B] [Algebra k B] [Algebra B2 B]
    [IsScalarTower A2 k B] [IsScalarTower A2 B2 B] :
    let _ := twistedAlgebraK k B p
    let _ := twistedAlgebraA2 hW (B2 := B2)
    let _ := twistedAlgebraA2B (A2 := A2) (k := k) (B := B) p
    let _ := twistedAlgebraRed (B2 := B2) (B := B)
    IsScalarTower A2 (Twisted B2) (Twisted B) := by
  dsimp only
  let _ := twistedAlgebraK k B p
  let _ := twistedAlgebraA2 hW (B2 := B2)
  let _ := twistedAlgebraA2B (A2 := A2) (k := k) (B := B) p
  let _ := twistedAlgebraRed (B2 := B2) (B := B)
  refine IsScalarTower.of_algebraMap_eq' ?_
  ext a
  change algebraMap k B ((frobeniusEquiv k p).symm (algebraMap A2 k a)) =
    algebraMap B2 B (algebraMap A2 B2 (hW.frob.symm a))
  rw [← w2Base_red_frob_symm hW a, ← IsScalarTower.algebraMap_apply A2 k B,
    IsScalarTower.algebraMap_apply A2 B2 B]

/-- Smoothness over `A₂` is preserved by Frobenius twisting. -/
lemma twisted_smooth {p : ℕ} {A2 k B2 : Type u} [CommRing A2] [CommRing k] [Algebra A2 k]
    (hW : W2Base p A2 k) [CommRing B2] [Algebra A2 B2] [Algebra.Smooth A2 B2] :
    let _ := twistedAlgebraA2 hW (B2 := B2)
    Algebra.Smooth A2 (Twisted B2) := by
  dsimp only
  let _ := twistedAlgebraA2 hW (B2 := B2)
  rw [← RingHom.smooth_algebraMap]
  have hsm : (algebraMap A2 B2).Smooth := RingHom.smooth_algebraMap.mpr inferInstance
  have h1 : ((toTwisted B2).toRingHom.comp (algebraMap A2 B2)).Smooth :=
    RingHom.Smooth.respectsIso.1 (algebraMap A2 B2) (toTwisted B2) hsm
  exact RingHom.Smooth.respectsIso.2 _ hW.frob.symm h1

/-- Base change `k ⊗[A₂] B₂ ≃ B` is preserved by Frobenius twisting. -/
lemma twisted_isPushout {p : ℕ} {A2 k B2 B : Type u} [CommRing A2] [Field k] [Algebra A2 k]
    [ExpChar k p] [PerfectRing k p] (hW : W2Base p A2 k)
    [CommRing B2] [CommRing B] [Algebra A2 B2] [Algebra A2 B] [Algebra k B] [Algebra B2 B]
    [IsScalarTower A2 k B] [IsScalarTower A2 B2 B] [Algebra.IsPushout A2 k B2 B] :
    let _ := twistedAlgebraK k B p
    let _ := twistedAlgebraA2 hW (B2 := B2)
    let _ := twistedAlgebraA2B (A2 := A2) (k := k) (B := B) p
    let _ := twistedAlgebraRed (B2 := B2) (B := B)
    let _ : IsScalarTower A2 k (Twisted B) := twistedScalarTowerA2K p
    let _ : IsScalarTower A2 (Twisted B2) (Twisted B) := twistedScalarTowerA2B hW
    Algebra.IsPushout A2 k (Twisted B2) (Twisted B) := by
  dsimp only
  let _ := twistedAlgebraK k B p
  let _ := twistedAlgebraA2 hW (B2 := B2)
  let _ := twistedAlgebraA2B (A2 := A2) (k := k) (B := B) p
  let _ := twistedAlgebraRed (B2 := B2) (B := B)
  let _ : IsScalarTower A2 k (Twisted B) := twistedScalarTowerA2K p
  let _ : IsScalarTower A2 (Twisted B2) (Twisted B) := twistedScalarTowerA2B hW
  have horig : IsPushout
      (CommRingCat.ofHom (algebraMap A2 k))
      (CommRingCat.ofHom (algebraMap A2 B2))
      (CommRingCat.ofHom (algebraMap k B))
      (CommRingCat.ofHom (algebraMap B2 B)) :=
    CommRingCat.isPushout_iff_isPushout.mpr inferInstance
  have htw : IsPushout
      (CommRingCat.ofHom (algebraMap A2 k))
      (CommRingCat.ofHom (algebraMap A2 (Twisted B2)))
      (CommRingCat.ofHom (algebraMap k (Twisted B)))
      (CommRingCat.ofHom (algebraMap (Twisted B2) (Twisted B))) := by
    refine CategoryTheory.IsPushout.of_iso horig
      hW.frob.toCommRingCatIso (frobeniusEquiv k p).toCommRingCatIso
      (toTwisted B2).toCommRingCatIso (toTwisted B).toCommRingCatIso ?_ ?_ ?_ ?_
    · ext a
      exact (hW.red_frob a).symm
    · ext a
      change algebraMap A2 B2 a = algebraMap A2 B2 (hW.frob.symm (hW.frob a))
      rw [hW.frob.symm_apply_apply]
    · ext c
      change algebraMap k B c =
        algebraMap k B ((frobeniusEquiv k p).symm (frobeniusEquiv k p c))
      rw [(frobeniusEquiv k p).symm_apply_apply]
    · ext x
      rfl
  exact CommRingCat.isPushout_iff_isPushout.mp htw

/-- Functorial lift of a `k`-algebra hom `f : B₁ →ₐ[k] B₂` to `Twisted B₁ →ₐ[k] Twisted B₂`. -/
noncomputable def twistedAlgHomK {k B₁ B₂ : Type u} [Field k] (p : ℕ) [ExpChar k p]
    [PerfectRing k p] [CommRing B₁] [CommRing B₂] [Algebra k B₁] [Algebra k B₂]
    (f : B₁ →ₐ[k] B₂) :
    let _ := twistedAlgebraK k B₁ p
    let _ := twistedAlgebraK k B₂ p
    Twisted B₁ →ₐ[k] Twisted B₂ :=
  let _ := twistedAlgebraK k B₁ p
  let _ := twistedAlgebraK k B₂ p
  { ((toTwisted B₂).toRingHom.comp f.toRingHom).comp (toTwisted B₁).symm.toRingHom with
    commutes' := fun c ↦ Twisted.ext <| by
      change f (algebraMap k B₁ ((frobeniusEquiv k p).symm c)) =
        algebraMap k B₂ ((frobeniusEquiv k p).symm c)
      rw [f.commutes] }

/-- Functorial lift of an `A₂`-algebra hom `f : B2₁ →ₐ[A2] B2₂` to
`Twisted B2₁ →ₐ[A2] Twisted B2₂`. -/
noncomputable def twistedAlgHomA2 {p : ℕ} {A2 k B2₁ B2₂ : Type u} [CommRing A2] [CommRing k]
    [Algebra A2 k] (hW : W2Base p A2 k) [CommRing B2₁] [CommRing B2₂] [Algebra A2 B2₁]
    [Algebra A2 B2₂] (f : B2₁ →ₐ[A2] B2₂) :
    let _ := twistedAlgebraA2 hW (B2 := B2₁)
    let _ := twistedAlgebraA2 hW (B2 := B2₂)
    Twisted B2₁ →ₐ[A2] Twisted B2₂ :=
  let _ := twistedAlgebraA2 hW (B2 := B2₁)
  let _ := twistedAlgebraA2 hW (B2 := B2₂)
  { ((toTwisted B2₂).toRingHom.comp f.toRingHom).comp (toTwisted B2₁).symm.toRingHom with
    commutes' := fun a ↦ Twisted.ext <| by
      change f (algebraMap A2 B2₁ (hW.frob.symm a)) =
        algebraMap A2 B2₂ (hW.frob.symm a)
      rw [f.commutes] }

lemma twistedAlgHomA2_etale {p : ℕ} {A2 k B2₁ B2₂ : Type u} [CommRing A2] [CommRing k]
    [Algebra A2 k] (hW : W2Base p A2 k) [CommRing B2₁] [CommRing B2₂] [Algebra A2 B2₁]
    [Algebra A2 B2₂] (f : B2₁ →ₐ[A2] B2₂) (hf : f.toRingHom.Etale) :
    let _ := twistedAlgebraA2 hW (B2 := B2₁)
    let _ := twistedAlgebraA2 hW (B2 := B2₂)
    (twistedAlgHomA2 hW f).toRingHom.Etale := by
  dsimp only
  let _ := twistedAlgebraA2 hW (B2 := B2₁)
  let _ := twistedAlgebraA2 hW (B2 := B2₂)
  have h1 : ((toTwisted B2₂).toRingHom.comp f.toRingHom).Etale :=
    RingHom.Etale.respectsIso.1 f.toRingHom (toTwisted B2₂) hf
  exact RingHom.Etale.respectsIso.2 _ (toTwisted B2₁).symm h1

/-- Wrapper for viewing an `S`-module `N` as an `R`-module via a ring homomorphism `σ : R →+* S`. -/
structure CompMod {R S : Type u} [CommRing R] [CommRing S] (σ : R →+* S) (N : Type u) where
  /-- The underlying element. -/
  val : N

@[ext]
lemma CompMod.ext {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {N : Type u}
    {x y : CompMod σ N} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact h

instance instAddCommGroupCompMod {R S N : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
    [AddCommGroup N] : AddCommGroup (CompMod σ N) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := CompMod.ext (add_assoc a.val b.val c.val)
  zero_add a := CompMod.ext (zero_add a.val)
  add_zero a := CompMod.ext (add_zero a.val)
  nsmul_zero a := CompMod.ext (zero_nsmul a.val)
  nsmul_succ n a := CompMod.ext (succ_nsmul a.val n)
  add_comm a b := CompMod.ext (add_comm a.val b.val)
  neg_add_cancel a := CompMod.ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := CompMod.ext (sub_eq_add_neg a.val b.val)
  zsmul_zero' a := CompMod.ext (zero_zsmul a.val)
  zsmul_succ' n a := CompMod.ext (by
    change (↑(n + 1) : ℤ) • a.val = (n : ℤ) • a.val + a.val
    rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul])
  zsmul_neg' n a := CompMod.ext (by
    change Int.negSucc n • a.val = -((↑(n + 1) : ℤ) • a.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_add, Nat.cast_one])

instance instModuleCompMod {R S N : Type u} [CommRing R] [CommRing S] (σ : R →+* S)
    [AddCommGroup N] [Module S N] : Module R (CompMod σ N) where
  smul r x := ⟨σ r • x.val⟩
  one_smul x := CompMod.ext (by change σ 1 • x.val = x.val; rw [map_one, one_smul])
  mul_smul r₁ r₂ x := CompMod.ext (by
    change σ (r₁ * r₂) • x.val = σ r₁ • (σ r₂ • x.val)
    rw [map_mul, mul_smul])
  smul_zero r := CompMod.ext (smul_zero _)
  smul_add r x y := CompMod.ext (smul_add _ _ _)
  add_smul r₁ r₂ x := CompMod.ext (by
    change σ (r₁ + r₂) • x.val = σ r₁ • x.val + σ r₂ • x.val
    rw [map_add, add_smul])
  zero_smul x := CompMod.ext (by change σ 0 • x.val = 0; rw [map_zero, zero_smul])

/-- Semilinear equivalence `SemilinEquiv (toTwisted B) Ω[B⁄k] Ω[Twisted B⁄k]`
sending `D b ↦ D ⟨b⟩`. -/
noncomputable def kaehlerTwistedEquiv (k B : Type u) [Field k] (p : ℕ) [ExpChar k p]
    [PerfectRing k p] [CommRing B] [Algebra k B] :
    let _ := twistedAlgebraK k B p
    SemilinEquiv (toTwisted B) Ω[B⁄k] Ω[Twisted B⁄k] := by
  let _ := twistedAlgebraK k B p
  let _ : Module k (CompMod (toTwisted B).toRingHom Ω[Twisted B⁄k]) :=
    Module.compHom _ (algebraMap k B)
  have _ : IsScalarTower k B (CompMod (toTwisted B).toRingHom Ω[Twisted B⁄k]) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let d1 : Derivation k B (CompMod (toTwisted B).toRingHom Ω[Twisted B⁄k]) :=
    { toFun := fun b ↦ ⟨KaehlerDifferential.D k (Twisted B) (toTwisted B b)⟩
      map_add' := fun x y ↦ CompMod.ext (by
        change KaehlerDifferential.D k (Twisted B) (toTwisted B (x + y)) =
          KaehlerDifferential.D k (Twisted B) (toTwisted B x) +
            KaehlerDifferential.D k (Twisted B) (toTwisted B y)
        rw [map_add, map_add])
      map_smul' := fun c x ↦ CompMod.ext (by
        change KaehlerDifferential.D k (Twisted B) (toTwisted B (c • x)) =
          toTwisted B (algebraMap k B c) • KaehlerDifferential.D k (Twisted B) (toTwisted B x)
        rw [Algebra.smul_def, map_mul, toTwisted_algebraMap_k (p := p), ← Algebra.smul_def,
          (KaehlerDifferential.D k (Twisted B)).map_smul, algebraMap_smul])
      map_one_eq_zero' := CompMod.ext (by
        change KaehlerDifferential.D k (Twisted B) 1 = 0
        exact Derivation.map_one_eq_zero _)
      leibniz' := fun x y ↦ CompMod.ext (by
        change KaehlerDifferential.D k (Twisted B) (toTwisted B x * toTwisted B y) =
          toTwisted B x • KaehlerDifferential.D k (Twisted B) (toTwisted B y) +
            toTwisted B y • KaehlerDifferential.D k (Twisted B) (toTwisted B x)
        exact Derivation.leibniz _ _ _) }
  let fwd : Ω[B⁄k] →ₗ[B] CompMod (toTwisted B).toRingHom Ω[Twisted B⁄k] :=
    d1.liftKaehlerDifferential
  let _ : Module k (CompMod (toTwisted B).symm.toRingHom Ω[B⁄k]) :=
    Module.compHom _ (algebraMap k (Twisted B))
  have _ : IsScalarTower k (Twisted B) (CompMod (toTwisted B).symm.toRingHom Ω[B⁄k]) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let d2 : Derivation k (Twisted B) (CompMod (toTwisted B).symm.toRingHom Ω[B⁄k]) :=
    { toFun := fun x ↦ ⟨KaehlerDifferential.D k B ((toTwisted B).symm x)⟩
      map_add' := fun x y ↦ CompMod.ext (by
        change KaehlerDifferential.D k B ((toTwisted B).symm (x + y)) =
          KaehlerDifferential.D k B ((toTwisted B).symm x) +
            KaehlerDifferential.D k B ((toTwisted B).symm y)
        rw [map_add, map_add])
      map_smul' := fun c x ↦ CompMod.ext (by
        change KaehlerDifferential.D k B ((toTwisted B).symm (c • x)) =
          (toTwisted B).symm (algebraMap k (Twisted B) c) •
            KaehlerDifferential.D k B ((toTwisted B).symm x)
        rw [Algebra.smul_def, map_mul, twistedAlgebraK_algebraMap, (toTwisted B).symm_apply_apply,
          ← Algebra.smul_def, (KaehlerDifferential.D k B).map_smul, algebraMap_smul])
      map_one_eq_zero' := CompMod.ext (by
        change KaehlerDifferential.D k B 1 = 0
        exact Derivation.map_one_eq_zero _)
      leibniz' := fun x y ↦ CompMod.ext (by
        change KaehlerDifferential.D k B ((toTwisted B).symm x * (toTwisted B).symm y) =
          (toTwisted B).symm x • KaehlerDifferential.D k B ((toTwisted B).symm y) +
            (toTwisted B).symm y • KaehlerDifferential.D k B ((toTwisted B).symm x)
        exact Derivation.leibniz _ _ _) }
  let bwd : Ω[Twisted B⁄k] →ₗ[Twisted B] CompMod (toTwisted B).symm.toRingHom Ω[B⁄k] :=
    d2.liftKaehlerDifferential
  refine
    { toFun := fun ω ↦ (fwd ω).val
      invFun := fun ω ↦ (bwd ω).val
      map_add' := fun x y ↦ congrArg CompMod.val (fwd.map_add x y)
      map_smul' := fun r x ↦ congrArg CompMod.val (fwd.map_smul r x)
      left_inv := fun ω ↦ ?_
      right_inv := fun ω ↦ ?_ }
  · dsimp only
    have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D k B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, rfl⟩ := hz
      have h1 : (fwd (KaehlerDifferential.D k B b)).val =
          KaehlerDifferential.D k (Twisted B) (toTwisted B b) :=
        congrArg CompMod.val (Derivation.liftKaehlerDifferential_comp_D d1 b)
      have h2 : (bwd (KaehlerDifferential.D k (Twisted B) (toTwisted B b))).val =
          KaehlerDifferential.D k B b :=
        (congrArg CompMod.val (Derivation.liftKaehlerDifferential_comp_D d2 (toTwisted B b))).trans
          (congrArg (KaehlerDifferential.D k B) ((toTwisted B).symm_apply_apply b))
      rw [h1, h2]
    | zero =>
      rw [map_zero]
      change (bwd 0).val = 0
      rw [map_zero]
      rfl
    | add x y _ _ hx hy =>
      change (bwd (fwd (x + y)).val).val = x + y
      rw [map_add]
      change (bwd ((fwd x).val + (fwd y).val)).val = x + y
      rw [map_add]
      exact congrArg₂ (· + ·) hx hy
    | smul r x _ hx =>
      change (bwd (fwd (r • x)).val).val = r • x
      rw [map_smul]
      change (bwd (toTwisted B r • (fwd x).val)).val = r • x
      rw [map_smul]
      change (toTwisted B).symm (toTwisted B r) • (bwd (fwd x).val).val = r • x
      rw [(toTwisted B).symm_apply_apply, hx]
  · dsimp only
    have hω : ω ∈ Submodule.span (Twisted B) (Set.range (KaehlerDifferential.D k (Twisted B))) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hω using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, rfl⟩ := hz
      have h1 : (bwd (KaehlerDifferential.D k (Twisted B) x)).val =
          KaehlerDifferential.D k B ((toTwisted B).symm x) :=
        congrArg CompMod.val (Derivation.liftKaehlerDifferential_comp_D d2 x)
      have h2 : (fwd (KaehlerDifferential.D k B ((toTwisted B).symm x))).val =
          KaehlerDifferential.D k (Twisted B) x :=
        (congrArg CompMod.val
          (Derivation.liftKaehlerDifferential_comp_D d1 ((toTwisted B).symm x))).trans
          (congrArg (KaehlerDifferential.D k (Twisted B)) ((toTwisted B).apply_symm_apply x))
      rw [h1, h2]
    | zero =>
      rw [map_zero]
      change (fwd 0).val = 0
      rw [map_zero]
      rfl
    | add x y _ _ hx hy =>
      change (fwd (bwd (x + y)).val).val = x + y
      rw [map_add]
      change (fwd ((bwd x).val + (bwd y).val)).val = x + y
      rw [map_add]
      exact congrArg₂ (· + ·) hx hy
    | smul r x _ hx =>
      change (fwd (bwd (r • x)).val).val = r • x
      rw [map_smul]
      change (fwd ((toTwisted B).symm r • (bwd x).val)).val = r • x
      rw [map_smul]
      change toTwisted B ((toTwisted B).symm r) • (fwd (bwd x).val).val = r • x
      rw [(toTwisted B).apply_symm_apply, hx]

lemma kaehlerTwistedEquiv_D {k B : Type u} [Field k] {p : ℕ} [ExpChar k p]
    [PerfectRing k p] [CommRing B] [Algebra k B] (b : B) :
    let _ := twistedAlgebraK k B p
    kaehlerTwistedEquiv k B p (KaehlerDifferential.D k B b) =
      KaehlerDifferential.D k (Twisted B) (toTwisted B b) := by
  dsimp only
  let _ := twistedAlgebraK k B p
  let _ : Module k (CompMod (toTwisted B).toRingHom Ω[Twisted B⁄k]) :=
    Module.compHom _ (algebraMap k B)
  have _ : IsScalarTower k B (CompMod (toTwisted B).toRingHom Ω[Twisted B⁄k]) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  exact congrArg CompMod.val (Derivation.liftKaehlerDifferential_comp_D _ b)

lemma kaehlerTwistedEquiv_natural {k B₁ B₂ : Type u} [Field k] {p : ℕ}
    [ExpChar k p] [PerfectRing k p] [CommRing B₁] [CommRing B₂] [Algebra k B₁] [Algebra k B₂]
    (f : B₁ →ₐ[k] B₂) (ω : Ω[B₁⁄k]) :
    let _ := twistedAlgebraK k B₁ p
    let _ := twistedAlgebraK k B₂ p
    kaehlerMapAlgHom (twistedAlgHomK p f) (kaehlerTwistedEquiv k B₁ p ω) =
      kaehlerTwistedEquiv k B₂ p (kaehlerMapAlgHom f ω) := by
  dsimp only
  let _ := twistedAlgebraK k B₁ p
  let _ := twistedAlgebraK k B₂ p
  have hω : ω ∈ Submodule.span B₁ (Set.range (KaehlerDifferential.D k B₁)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨b, rfl⟩ := hz
    rw [kaehlerTwistedEquiv_D, kaehlerMapAlgHom_D, kaehlerMapAlgHom_D, kaehlerTwistedEquiv_D]
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul r x _ hx =>
    rw [(kaehlerTwistedEquiv k B₁ p).map_smul, kaehlerMapAlgHom_smul, hx, kaehlerMapAlgHom_smul,
      (kaehlerTwistedEquiv k B₂ p).map_smul]
    rfl

/-- Semilinear equivalence of exterior powers induced by a `σ`-semilinear equivalence `e`. -/
noncomputable def exteriorPowerSemilinEquiv {R S M N : Type u} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {σ : R ≃+* S} (e : SemilinEquiv σ M N) (a : ℕ) :
    SemilinEquiv σ (⋀[R]^a M) (⋀[S]^a N) := by
  let altFwd : M [⋀^Fin a]→ₗ[R] CompMod σ.toRingHom (⋀[S]^a N) :=
    { toFun := fun v ↦ ⟨exteriorPower.ιMulti S a (fun j ↦ e (v j))⟩
      map_update_add' := fun v i x y ↦ CompMod.ext (by
        have h1 : (fun j ↦ e (Function.update v i (x + y) j)) =
            Function.update (fun j ↦ e (v j)) i (e x + e y) := by
          funext j; by_cases h : j = i <;> simp [h]
        have h2 : (fun j ↦ e (Function.update v i x j)) =
            Function.update (fun j ↦ e (v j)) i (e x) := by
          funext j; by_cases h : j = i <;> simp [h]
        have h3 : (fun j ↦ e (Function.update v i y j)) =
            Function.update (fun j ↦ e (v j)) i (e y) := by
          funext j; by_cases h : j = i <;> simp [h]
        change exteriorPower.ιMulti S a (fun j ↦ e (Function.update v i (x + y) j)) =
          exteriorPower.ιMulti S a (fun j ↦ e (Function.update v i x j)) +
            exteriorPower.ιMulti S a (fun j ↦ e (Function.update v i y j))
        rw [h1, h2, h3, AlternatingMap.map_update_add])
      map_update_smul' := fun v i r x ↦ CompMod.ext (by
        have h1 : (fun j ↦ e (Function.update v i (r • x) j)) =
            Function.update (fun j ↦ e (v j)) i (σ r • e x) := by
          funext j; by_cases h : j = i <;> simp [h]
        have h2 : (fun j ↦ e (Function.update v i x j)) =
            Function.update (fun j ↦ e (v j)) i (e x) := by
          funext j; by_cases h : j = i <;> simp [h]
        change exteriorPower.ιMulti S a (fun j ↦ e (Function.update v i (r • x) j)) =
          σ r • exteriorPower.ιMulti S a (fun j ↦ e (Function.update v i x j))
        rw [h1, h2, AlternatingMap.map_update_smul])
      map_eq_zero_of_eq' := fun v i j hv hij ↦ CompMod.ext (by
        exact (exteriorPower.ιMulti S a).map_eq_zero_of_eq (fun l ↦ e (v l))
          (congrArg e hv) hij) }
  let altBwd : N [⋀^Fin a]→ₗ[S] CompMod σ.symm.toRingHom (⋀[R]^a M) :=
    { toFun := fun v ↦ ⟨exteriorPower.ιMulti R a (fun j ↦ e.symm (v j))⟩
      map_update_add' := fun v i x y ↦ CompMod.ext (by
        have h1 : (fun j ↦ e.symm (Function.update v i (x + y) j)) =
            Function.update (fun j ↦ e.symm (v j)) i (e.symm x + e.symm y) := by
          funext j; by_cases h : j = i <;> simp [h]
        have h2 : (fun j ↦ e.symm (Function.update v i x j)) =
            Function.update (fun j ↦ e.symm (v j)) i (e.symm x) := by
          funext j; by_cases h : j = i <;> simp [h]
        have h3 : (fun j ↦ e.symm (Function.update v i y j)) =
            Function.update (fun j ↦ e.symm (v j)) i (e.symm y) := by
          funext j; by_cases h : j = i <;> simp [h]
        change exteriorPower.ιMulti R a (fun j ↦ e.symm (Function.update v i (x + y) j)) =
          exteriorPower.ιMulti R a (fun j ↦ e.symm (Function.update v i x j)) +
            exteriorPower.ιMulti R a (fun j ↦ e.symm (Function.update v i y j))
        rw [h1, h2, h3, AlternatingMap.map_update_add])
      map_update_smul' := fun v i s x ↦ CompMod.ext (by
        have h1 : (fun j ↦ e.symm (Function.update v i (s • x) j)) =
            Function.update (fun j ↦ e.symm (v j)) i (σ.symm s • e.symm x) := by
          funext j; by_cases h : j = i <;> simp [h]
        have h2 : (fun j ↦ e.symm (Function.update v i x j)) =
            Function.update (fun j ↦ e.symm (v j)) i (e.symm x) := by
          funext j; by_cases h : j = i <;> simp [h]
        change exteriorPower.ιMulti R a (fun j ↦ e.symm (Function.update v i (s • x) j)) =
          σ.symm s • exteriorPower.ιMulti R a (fun j ↦ e.symm (Function.update v i x j))
        rw [h1, h2, AlternatingMap.map_update_smul])
      map_eq_zero_of_eq' := fun v i j hv hij ↦ CompMod.ext (by
        exact (exteriorPower.ιMulti R a).map_eq_zero_of_eq (fun l ↦ e.symm (v l))
          (congrArg e.symm hv) hij) }
  let fwd : (⋀[R]^a M) →ₗ[R] CompMod σ.toRingHom (⋀[S]^a N) :=
    exteriorPower.alternatingMapLinearEquiv altFwd
  let bwd : (⋀[S]^a N) →ₗ[S] CompMod σ.symm.toRingHom (⋀[R]^a M) :=
    exteriorPower.alternatingMapLinearEquiv altBwd
  refine
    { toFun := fun x ↦ (fwd x).val
      invFun := fun y ↦ (bwd y).val
      map_add' := fun x y ↦ congrArg CompMod.val (fwd.map_add x y)
      map_smul' := fun r x ↦ congrArg CompMod.val (fwd.map_smul r x)
      left_inv := fun x ↦ ?_
      right_inv := fun y ↦ ?_ }
  · dsimp only
    have hx : x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R a)) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, rfl⟩ := hz
      have h1 : (fwd (exteriorPower.ιMulti R a v)).val =
          exteriorPower.ιMulti S a (fun j ↦ e (v j)) :=
        congrArg CompMod.val (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti altFwd v)
      have h2 : (bwd (exteriorPower.ιMulti S a (fun j ↦ e (v j)))).val =
          exteriorPower.ιMulti R a v :=
        (congrArg CompMod.val
          (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti altBwd (fun j ↦ e (v j)))).trans
          (congrArg (exteriorPower.ιMulti R a) (funext fun j ↦ e.symm_apply_apply (v j)))
      rw [h1, h2]
    | zero =>
      rw [map_zero]
      change (bwd 0).val = 0
      rw [map_zero]
      rfl
    | add x₁ x₂ _ _ h₁ h₂ =>
      change (bwd (fwd (x₁ + x₂)).val).val = x₁ + x₂
      rw [map_add]
      change (bwd ((fwd x₁).val + (fwd x₂).val)).val = x₁ + x₂
      rw [map_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | smul r x₁ _ h₁ =>
      change (bwd (fwd (r • x₁)).val).val = r • x₁
      rw [map_smul]
      change (bwd (σ r • (fwd x₁).val)).val = r • x₁
      rw [map_smul]
      change σ.symm (σ r) • (bwd (fwd x₁).val).val = r • x₁
      rw [σ.symm_apply_apply, h₁]
  · dsimp only
    have hy : y ∈ Submodule.span S (Set.range (exteriorPower.ιMulti S a)) := by
      rw [exteriorPower.ιMulti_span]; trivial
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨v, rfl⟩ := hz
      have h1 : (bwd (exteriorPower.ιMulti S a v)).val =
          exteriorPower.ιMulti R a (fun j ↦ e.symm (v j)) :=
        congrArg CompMod.val (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti altBwd v)
      have h2 : (fwd (exteriorPower.ιMulti R a (fun j ↦ e.symm (v j)))).val =
          exteriorPower.ιMulti S a v :=
        (congrArg CompMod.val
          (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti altFwd
            (fun j ↦ e.symm (v j)))).trans
          (congrArg (exteriorPower.ιMulti S a) (funext fun j ↦ e.apply_symm_apply (v j)))
      rw [h1, h2]
    | zero =>
      rw [map_zero]
      change (fwd 0).val = 0
      rw [map_zero]
      rfl
    | add y₁ y₂ _ _ h₁ h₂ =>
      change (fwd (bwd (y₁ + y₂)).val).val = y₁ + y₂
      rw [map_add]
      change (fwd ((bwd y₁).val + (bwd y₂).val)).val = y₁ + y₂
      rw [map_add]
      exact congrArg₂ (· + ·) h₁ h₂
    | smul s y₁ _ h₁ =>
      change (fwd (bwd (s • y₁)).val).val = s • y₁
      rw [map_smul]
      change (fwd (σ.symm s • (bwd y₁).val)).val = s • y₁
      rw [map_smul]
      change σ (σ.symm s) • (fwd (bwd y₁).val).val = s • y₁
      rw [σ.apply_symm_apply, h₁]

lemma exteriorPowerSemilinEquiv_ιMulti {R S M N : Type u} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {σ : R ≃+* S} (e : SemilinEquiv σ M N) (a : ℕ) (v : Fin a → M) :
    exteriorPowerSemilinEquiv e a (exteriorPower.ιMulti R a v) =
      exteriorPower.ιMulti S a (fun j ↦ e (v j)) :=
  congrArg CompMod.val (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v)

/-- Semilinear equivalence
`SemilinEquiv (toTwisted B) (⋀[B]^a Ω[B⁄k]) (⋀[Twisted B]^a Ω[Twisted B⁄k])`. -/
noncomputable def extPowerTwistedEquiv (k B : Type u) [Field k] (p : ℕ)
    [ExpChar k p] [PerfectRing k p] [CommRing B] [Algebra k B] (a : ℕ) :
    let _ := twistedAlgebraK k B p
    SemilinEquiv (toTwisted B) (⋀[B]^a Ω[B⁄k]) (⋀[Twisted B]^a Ω[Twisted B⁄k]) :=
  let _ := twistedAlgebraK k B p
  exteriorPowerSemilinEquiv (kaehlerTwistedEquiv k B p) a

lemma extPowerTwistedEquiv_natural {k B₁ B₂ : Type u} [Field k] {p : ℕ}
    [ExpChar k p] [PerfectRing k p] [CommRing B₁] [CommRing B₂] [Algebra k B₁] [Algebra k B₂]
    (f : B₁ →ₐ[k] B₂) (a : ℕ) (ω : ⋀[B₁]^a Ω[B₁⁄k]) :
    let _ := twistedAlgebraK k B₁ p
    let _ := twistedAlgebraK k B₂ p
    CechCartier.extFormHom (twistedAlgHomK p f) a (extPowerTwistedEquiv k B₁ p a ω) =
      extPowerTwistedEquiv k B₂ p a (CechCartier.extFormHom f a ω) := by
  dsimp only
  let _ := twistedAlgebraK k B₁ p
  let _ := twistedAlgebraK k B₂ p
  have hω : ω ∈ Submodule.span B₁ (Set.range (exteriorPower.ιMulti B₁ a)) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨v, rfl⟩ := hz
    rw [CechCartier.extFormHom_ιMulti, extPowerTwistedEquiv, extPowerTwistedEquiv,
      exteriorPowerSemilinEquiv_ιMulti, exteriorPowerSemilinEquiv_ιMulti,
      CechCartier.extFormHom_ιMulti]
    congr 1
    funext j
    exact kaehlerTwistedEquiv_natural f (v j)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul r x _ hx =>
    rw [(extPowerTwistedEquiv k B₁ p a).map_smul, CechCartier.extFormHom_smul, hx,
      CechCartier.extFormHom_smul, (extPowerTwistedEquiv k B₂ p a).map_smul]
    rfl

/-- Additive equivalence `(M₁ ⊗[R] M₂) ≃+ (N₁ ⊗[S] N₂)` induced by two `σ`-semilinear
equivalences `e₁, e₂`. -/
noncomputable def tensorSemilinEquiv {R S M₁ M₂ N₁ N₂ : Type u} [CommRing R] [CommRing S]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₁] [Module S N₁] [AddCommGroup N₂] [Module S N₂]
    {σ : R ≃+* S} (e₁ : SemilinEquiv σ M₁ N₁) (e₂ : SemilinEquiv σ M₂ N₂) :
    (M₁ ⊗[R] M₂) ≃+ (N₁ ⊗[S] N₂) := by
  let bilFwd : M₁ →ₗ[R] M₂ →ₗ[R] CompMod σ.toRingHom (N₁ ⊗[S] N₂) :=
    LinearMap.mk₂ R (fun x y ↦ ⟨e₁ x ⊗ₜ[S] e₂ y⟩)
      (fun x₁ x₂ y ↦ CompMod.ext (by
        change e₁ (x₁ + x₂) ⊗ₜ[S] e₂ y = e₁ x₁ ⊗ₜ[S] e₂ y + e₁ x₂ ⊗ₜ[S] e₂ y
        rw [map_add, TensorProduct.add_tmul]))
      (fun r x y ↦ CompMod.ext (by
        change e₁ (r • x) ⊗ₜ[S] e₂ y = σ r • (e₁ x ⊗ₜ[S] e₂ y)
        rw [e₁.map_smul, TensorProduct.smul_tmul']))
      (fun x y₁ y₂ ↦ CompMod.ext (by
        change e₁ x ⊗ₜ[S] e₂ (y₁ + y₂) = e₁ x ⊗ₜ[S] e₂ y₁ + e₁ x ⊗ₜ[S] e₂ y₂
        rw [map_add, TensorProduct.tmul_add]))
      (fun r x y ↦ CompMod.ext (by
        change e₁ x ⊗ₜ[S] e₂ (r • y) = σ r • (e₁ x ⊗ₜ[S] e₂ y)
        rw [e₂.map_smul, TensorProduct.tmul_smul]))
  let bilBwd : N₁ →ₗ[S] N₂ →ₗ[S] CompMod σ.symm.toRingHom (M₁ ⊗[R] M₂) :=
    LinearMap.mk₂ S (fun x y ↦ ⟨e₁.symm x ⊗ₜ[R] e₂.symm y⟩)
      (fun x₁ x₂ y ↦ CompMod.ext (by
        change e₁.symm (x₁ + x₂) ⊗ₜ[R] e₂.symm y =
          e₁.symm x₁ ⊗ₜ[R] e₂.symm y + e₁.symm x₂ ⊗ₜ[R] e₂.symm y
        rw [map_add, TensorProduct.add_tmul]))
      (fun s x y ↦ CompMod.ext (by
        change e₁.symm (s • x) ⊗ₜ[R] e₂.symm y = σ.symm s • (e₁.symm x ⊗ₜ[R] e₂.symm y)
        rw [e₁.symm.map_smul, TensorProduct.smul_tmul']))
      (fun x y₁ y₂ ↦ CompMod.ext (by
        change e₁.symm x ⊗ₜ[R] e₂.symm (y₁ + y₂) =
          e₁.symm x ⊗ₜ[R] e₂.symm y₁ + e₁.symm x ⊗ₜ[R] e₂.symm y₂
        rw [map_add, TensorProduct.tmul_add]))
      (fun s x y ↦ CompMod.ext (by
        change e₁.symm x ⊗ₜ[R] e₂.symm (s • y) = σ.symm s • (e₁.symm x ⊗ₜ[R] e₂.symm y)
        rw [e₂.symm.map_smul, TensorProduct.tmul_smul]))
  let fwd := TensorProduct.lift bilFwd
  let bwd := TensorProduct.lift bilBwd
  refine
    { toFun := fun z ↦ (fwd z).val
      invFun := fun z ↦ (bwd z).val
      map_add' := fun x y ↦ congrArg CompMod.val (fwd.map_add x y)
      left_inv := fun z ↦ ?_
      right_inv := fun z ↦ ?_ }
  · dsimp only
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      have h1 : (fwd (x ⊗ₜ[R] y)).val = e₁ x ⊗ₜ[S] e₂ y := rfl
      have h2 : (bwd (e₁ x ⊗ₜ[S] e₂ y)).val = e₁.symm (e₁ x) ⊗ₜ[R] e₂.symm (e₂ y) := rfl
      rw [h1, h2, e₁.symm_apply_apply, e₂.symm_apply_apply]
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add]
      change (bwd ((fwd z₁).val + (fwd z₂).val)).val = z₁ + z₂
      rw [map_add]
      exact congrArg₂ (· + ·) h₁ h₂
  · dsimp only
    induction z using TensorProduct.inductionOn with
    | tmul x y =>
      have h1 : (bwd (x ⊗ₜ[S] y)).val = e₁.symm x ⊗ₜ[R] e₂.symm y := rfl
      have h2 : (fwd (e₁.symm x ⊗ₜ[R] e₂.symm y)).val = e₁ (e₁.symm x) ⊗ₜ[S] e₂ (e₂.symm y) := rfl
      rw [h1, h2, e₁.apply_symm_apply, e₂.apply_symm_apply]
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add]
      change (fwd ((bwd z₁).val + (bwd z₂).val)).val = z₁ + z₂
      rw [map_add]
      exact congrArg₂ (· + ·) h₁ h₂

@[simp]
lemma tensorSemilinEquiv_tmul {R S M₁ M₂ N₁ N₂ : Type u} [CommRing R] [CommRing S]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₁] [Module S N₁] [AddCommGroup N₂] [Module S N₂]
    {σ : R ≃+* S} (e₁ : SemilinEquiv σ M₁ N₁) (e₂ : SemilinEquiv σ M₂ N₂) (x : M₁) (y : M₂) :
    tensorSemilinEquiv e₁ e₂ (x ⊗ₜ[R] y) = e₁ x ⊗ₜ[S] e₂ y := rfl

end TwistedAlgebra

/-! ### 2. Choice-Free Frobenius Tensor Equivalence for Invertible Sheaves -/

section FrobeniusInvertibleTensor

variable {Y : Scheme.{u}}

/-- A nowhere-vanishing section `s ∈ Γ(L, U)` of an invertible sheaf gives a `Γ(Y, U)`-linear
isomorphism `Γ(Y, U) ≃ₗ[Γ(Y, U)] Γ(L, U)`, `r ↦ r • s`. -/
noncomputable def smulLinearEquivOfIsNowhereVanishing (L : InvertibleSheaf Y) {U : Y.Opens}
    (s : Γ(L.obj, U)) (hs : L.obj.IsNowhereVanishing s) :
    Γ(Y, U) ≃ₗ[Γ(Y, U)] Γ(L.obj, U) :=
  LinearEquiv.ofBijective
    { toFun := fun r ↦ r • s
      map_add' := fun r₁ r₂ ↦ add_smul r₁ r₂ s
      map_smul' := fun r₁ r₂ ↦ by simp [mul_smul] }
    ⟨Scheme.Modules.injective_smul_of_le_nonvanishingLocus
        (Scheme.Modules.isNowhereVanishing_iff_le.mp hs),
      Scheme.Modules.surjective_smul_of_le_nonvanishingLocus
        (Scheme.Modules.isNowhereVanishing_iff_le.mp hs)⟩

lemma smulLinearEquivOfIsNowhereVanishing_apply (L : InvertibleSheaf Y) {U : Y.Opens}
    (s : Γ(L.obj, U)) (hs : L.obj.IsNowhereVanishing s) (r : Γ(Y, U)) :
    smulLinearEquivOfIsNowhereVanishing L s hs r = r • s := rfl

/-- `InvertibleSheaf.npowSection` is homogeneous of degree `k`: `(r • m)^⊗k = r^k • m^⊗k`. -/
lemma npowSection_smul (L : InvertibleSheaf Y) (k : ℕ) (U : Y.Opens)
    (r : Γ(Y, U)) (m : Γ(L.obj, U)) :
    InvertibleSheaf.npowSection L k U (r • m) = r ^ k • InvertibleSheaf.npowSection L k U m := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul, InvertibleSheaf.npowSection_zero, InvertibleSheaf.npowSection_zero]
  | succ k ih =>
    rw [InvertibleSheaf.npowSection_succ, InvertibleSheaf.npowSection_succ, ih,
      InvertibleSheaf.tmulSection_smul_left, InvertibleSheaf.tmulSection_smul_right,
      smul_smul, ← pow_succ]
    rfl

lemma npowSection_zero_section (L : InvertibleSheaf Y) {p : ℕ} (hp : 0 < p) (U : Y.Opens) :
    InvertibleSheaf.npowSection L p U 0 = 0 := by
  have h := npowSection_smul L p U 0 (0 : Γ(L.obj, U))
  rw [zero_smul, zero_pow hp.ne', zero_smul] at h
  exact h

/-- Over a ring of characteristic `p`, `npowSection L p U` is additive on any open `U` carrying a
nowhere-vanishing section of `L`. -/
lemma npowSection_add (L : InvertibleSheaf Y) {p : ℕ} [hp : Fact p.Prime] {U : Y.Opens}
    (hpU : (p : Γ(Y, U)) = 0) {s : Γ(L.obj, U)} (hs : L.obj.IsNowhereVanishing s)
    (m₁ m₂ : Γ(L.obj, U)) :
    InvertibleSheaf.npowSection L p U (m₁ + m₂) =
      InvertibleSheaf.npowSection L p U m₁ + InvertibleSheaf.npowSection L p U m₂ := by
  let e := smulLinearEquivOfIsNowhereVanishing L s hs
  obtain ⟨r₁, rfl⟩ := e.surjective m₁
  obtain ⟨r₂, rfl⟩ := e.surjective m₂
  change InvertibleSheaf.npowSection L p U (r₁ • s + r₂ • s) =
    InvertibleSheaf.npowSection L p U (r₁ • s) + InvertibleSheaf.npowSection L p U (r₂ • s)
  rw [← add_smul, npowSection_smul, npowSection_smul, npowSection_smul, charP_add_pow hpU,
    add_smul]

/-- Choice-free, restriction-natural Frobenius tensor equivalence
`(Ω ⊗[Twisted Γ(Y, U)] TwistedMod Γ(L, U)) ≃+ (Ω ⊗[Γ(Y, U)] Γ(L^{⊗p}, U))`
sending `ω ⊗ₜ ⟨m⟩ ↦ ω ⊗ₜ npowSection L p U m`, whenever `L` has a nowhere-vanishing section on `U`
and `(p : Γ(Y, U)) = 0`. -/
noncomputable def frobFormTensorEquiv (L : InvertibleSheaf Y) {p : ℕ} [hp : Fact p.Prime]
    {U : Y.Opens} (hpU : (p : Γ(Y, U)) = 0)
    (hloc : ∃ s : Γ(L.obj, U), L.obj.IsNowhereVanishing s)
    (Ω : Type u) [AddCommGroup Ω] [Module Γ(Y, U) Ω] :
    let _ : Algebra (Twisted Γ(Y, U)) Γ(Y, U) := (twistedRelFrob Γ(Y, U) hpU).toAlgebra
    let _ : Module (Twisted Γ(Y, U)) Ω := Module.compHom Ω (twistedRelFrob Γ(Y, U) hpU)
    (Ω ⊗[Twisted Γ(Y, U)] TwistedMod Γ(L.obj, U)) ≃+
      (Ω ⊗[Γ(Y, U)] Γ((L.npow p).obj, U)) := by
  let _ : Algebra (Twisted Γ(Y, U)) Γ(Y, U) := (twistedRelFrob Γ(Y, U) hpU).toAlgebra
  let _ : Module (Twisted Γ(Y, U)) Ω := Module.compHom Ω (twistedRelFrob Γ(Y, U) hpU)
  let s : Γ(L.obj, U) := Classical.choose hloc
  have hs : L.obj.IsNowhereVanishing s := Classical.choose_spec hloc
  have hsp : (L.npow p).obj.IsNowhereVanishing (InvertibleSheaf.npowSection L p U s) := by
    rw [Scheme.Modules.isNowhereVanishing_iff,
      InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L hp.out.pos]
    exact Scheme.Modules.isNowhereVanishing_iff.mp hs
  let eL := smulLinearEquivOfIsNowhereVanishing L s hs
  let eLp := smulLinearEquivOfIsNowhereVanishing (L.npow p)
    (InvertibleSheaf.npowSection L p U s) hsp
  let bilFwd : Ω →ₗ[Twisted Γ(Y, U)] TwistedMod Γ(L.obj, U) →ₗ[Twisted Γ(Y, U)]
      CompMod (twistedRelFrob Γ(Y, U) hpU) (Ω ⊗[Γ(Y, U)] Γ((L.npow p).obj, U)) :=
    LinearMap.mk₂ (Twisted Γ(Y, U))
      (fun ω m ↦ ⟨ω ⊗ₜ[Γ(Y, U)] InvertibleSheaf.npowSection L p U m.val⟩)
      (fun ω₁ ω₂ m ↦ CompMod.ext (TensorProduct.add_tmul _ _ _))
      (fun b' ω m ↦ CompMod.ext (TensorProduct.smul_tmul' (b'.val ^ p) ω _))
      (fun ω m₁ m₂ ↦ CompMod.ext (by
        change ω ⊗ₜ[Γ(Y, U)] InvertibleSheaf.npowSection L p U (m₁.val + m₂.val) =
          ω ⊗ₜ[Γ(Y, U)] InvertibleSheaf.npowSection L p U m₁.val +
            ω ⊗ₜ[Γ(Y, U)] InvertibleSheaf.npowSection L p U m₂.val
        rw [npowSection_add L hpU hs, TensorProduct.tmul_add]))
      (fun b' ω m ↦ CompMod.ext (by
        change ω ⊗ₜ[Γ(Y, U)] InvertibleSheaf.npowSection L p U (b'.val • m.val) =
          b'.val ^ p • (ω ⊗ₜ[Γ(Y, U)] InvertibleSheaf.npowSection L p U m.val)
        rw [npowSection_smul, TensorProduct.tmul_smul]))
  let fwd := TensorProduct.lift bilFwd
  let _ : IsScalarTower (Twisted Γ(Y, U)) Γ(Y, U) Ω :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ : Module Γ(Y, U) (Ω ⊗[Twisted Γ(Y, U)] TwistedMod Γ(L.obj, U)) :=
    TensorProduct.leftModule
  let bilBwd : Ω →ₗ[Γ(Y, U)] Γ((L.npow p).obj, U) →ₗ[Γ(Y, U)]
      (Ω ⊗[Twisted Γ(Y, U)] TwistedMod Γ(L.obj, U)) :=
    LinearMap.mk₂ Γ(Y, U)
      (fun ω t ↦ (eLp.symm t • ω) ⊗ₜ[Twisted Γ(Y, U)] TwistedMod.mk s)
      (fun ω₁ ω₂ t ↦ by rw [smul_add, TensorProduct.add_tmul])
      (fun r ω t ↦ by
        change (eLp.symm t • (r • ω)) ⊗ₜ[Twisted Γ(Y, U)] TwistedMod.mk s =
          (r • (eLp.symm t • ω)) ⊗ₜ[Twisted Γ(Y, U)] TwistedMod.mk s
        rw [smul_comm])
      (fun ω t₁ t₂ ↦ by rw [map_add, add_smul, TensorProduct.add_tmul])
      (fun r ω t ↦ by
        change (eLp.symm (r • t) • ω) ⊗ₜ[Twisted Γ(Y, U)] TwistedMod.mk s =
          (r • (eLp.symm t • ω)) ⊗ₜ[Twisted Γ(Y, U)] TwistedMod.mk s
        rw [eLp.symm.map_smul, smul_eq_mul, mul_smul])
  let bwd := TensorProduct.lift bilBwd
  refine
    { toFun := fun z ↦ (fwd z).val
      invFun := fun z ↦ bwd z
      map_add' := fun x y ↦ congrArg CompMod.val (fwd.map_add x y)
      left_inv := fun z ↦ ?_
      right_inv := fun z ↦ ?_ }
  · dsimp only
    induction z using TensorProduct.inductionOn with
    | tmul ω m =>
      obtain ⟨r, hr⟩ := eL.surjective m.val
      have hm : m = TwistedMod.mk (r • s) := TwistedMod.ext hr.symm
      rw [hm]
      have h1 : (fwd (ω ⊗ₜ[Twisted Γ(Y, U)] TwistedMod.mk (r • s))).val =
          ω ⊗ₜ[Γ(Y, U)] (r ^ p • InvertibleSheaf.npowSection L p U s) := by
        change ω ⊗ₜ[Γ(Y, U)] InvertibleSheaf.npowSection L p U (r • s) = _
        rw [npowSection_smul]
      rw [h1]
      have h2 : bwd (ω ⊗ₜ[Γ(Y, U)] (r ^ p • InvertibleSheaf.npowSection L p U s)) =
          (r ^ p • ω) ⊗ₜ[Twisted Γ(Y, U)] TwistedMod.mk s := by
        change (eLp.symm (eLp (r ^ p)) • ω) ⊗ₜ[Twisted Γ(Y, U)] TwistedMod.mk s = _
        rw [eLp.symm_apply_apply]
      rw [h2]
      have h3 : (r ^ p • ω) ⊗ₜ[Twisted Γ(Y, U)] TwistedMod.mk s =
          (Twisted.mk r • ω) ⊗ₜ[Twisted Γ(Y, U)] TwistedMod.mk s := rfl
      rw [h3, TensorProduct.smul_tmul]
      rfl
    | add z₁ z₂ h₁ h₂ =>
      change bwd (fwd (z₁ + z₂)).val = z₁ + z₂
      rw [map_add]
      change bwd ((fwd z₁).val + (fwd z₂).val) = z₁ + z₂
      rw [map_add, h₁, h₂]
  · dsimp only
    induction z using TensorProduct.inductionOn with
    | tmul ω t =>
      have h1 : bwd (ω ⊗ₜ[Γ(Y, U)] t) =
          (eLp.symm t • ω) ⊗ₜ[Twisted Γ(Y, U)] TwistedMod.mk s := rfl
      rw [h1]
      change (eLp.symm t • ω) ⊗ₜ[Γ(Y, U)] InvertibleSheaf.npowSection L p U s = ω ⊗ₜ[Γ(Y, U)] t
      rw [TensorProduct.smul_tmul]
      congr 1
      exact eLp.apply_symm_apply t
    | add z₁ z₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) h₁ h₂

@[simp]
lemma frobFormTensorEquiv_tmul (L : InvertibleSheaf Y) {p : ℕ} [Fact p.Prime] {U : Y.Opens}
    (hpU : (p : Γ(Y, U)) = 0) (hloc : ∃ s : Γ(L.obj, U), L.obj.IsNowhereVanishing s)
    (Ω : Type u) [AddCommGroup Ω] [Module Γ(Y, U) Ω] (ω : Ω) (m : Γ(L.obj, U)) :
    let _ : Algebra (Twisted Γ(Y, U)) Γ(Y, U) := (twistedRelFrob Γ(Y, U) hpU).toAlgebra
    let _ : Module (Twisted Γ(Y, U)) Ω := Module.compHom Ω (twistedRelFrob Γ(Y, U) hpU)
    frobFormTensorEquiv L hpU hloc Ω (ω ⊗ₜ[Twisted Γ(Y, U)] TwistedMod.mk m) =
      ω ⊗ₜ[Γ(Y, U)] InvertibleSheaf.npowSection L p U m := by
  dsimp only
  rfl

end FrobeniusInvertibleTensor

end DeligneIllusie

end AlgebraicGeometry.NoriConnectivityLefschetz
