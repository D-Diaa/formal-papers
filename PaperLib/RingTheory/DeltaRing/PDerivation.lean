module

public import PaperLib.AlgebraicGeometry.Prismatization.DeltaRing

import Mathlib.Data.Nat.Choose.Dvd
import TauCeti.Algebra.Ring.FrobeniusLift

/-!
# Joyal–Buium Relative `p`-Derivations and `δ`-Ring Equivalence

Given commutative rings `A` and `B`, a ring homomorphism `f : A →+* B`, and `p : ℕ`, a relative
Joyal–Buium `p`-derivation along `f` (`PDerivation p f`) is a map `D : A → B` satisfying `D 0 = 0`,
`D 1 = 0`, `D (a + b) = D a + D b - DeltaRing.carry p (f a) (f b)`, and the relative `p`-Leibniz
law `D (a * b) = f a ^ p * D b + f b ^ p * D a + (p : B) * D a * D b`.

We establish boundary and anti-diagonal evaluations and interval reindexing for `DeltaRing.carry`,
iterated Frobenius congruence modulo `p` (both unconditionally for maps `x ↦ x ^ p + p * d x` and
via `TauCeti.dvd_pow_apply_sub_pow_pow`), the attached Frobenius lift
`PDerivation.attachedFrobenius` and its upgrade `PDerivation.attachedPhi : A →+* B` at prime `p`,
universal integer and natural Fermat quotient formulas, domain characteristic triviality,
precomposition and postcomposition functoriality (`PDerivation.comp`, `PDerivation.map`),
ring-equivalence transport (`PDerivation.congrRingEquiv`, `PDerivation.congrId`), `p`-torsion-free
uniqueness and reconstruction (`PDerivation.eq_of_isSMulRegular`, `PDerivation.ofFrobeniusLift`),
the canonical equivalence `DeltaRing.equivPDerivation : DeltaRing p A ≃ PDerivation p (.id A)`
together with `δ`-compatibility characterizations, uniqueness and initiality of `(ℤ, δ_ℤ)`
(`DeltaRing.instUniqueInt`, `DeltaRingHom.ofInt`, `DeltaRingHom.instUniqueFromInt`), and nontrivial
witnesses over `ℤ` and `ZMod p`.

## Main declarations

* `DeltaRing.carry_eq_sum_Ico`, `DeltaRing.carry_zero_p`, `DeltaRing.carry_one`,
  `DeltaRing.carry_two`, `DeltaRing.carry_three`, `DeltaRing.mul_choose_div_self`,
  `DeltaRing.carry_neg_self_of_odd`, `DeltaRing.carry_two_neg_self`,
  `DeltaRing.dvd_iterate_pow_add_mul_sub_pow`, `DeltaRing.dvd_iterate_frobeniusLift_sub_pow`.
* `PDerivation`, `PDerivation.map_add_add_carry`, `PDerivation.map_neg`, `PDerivation.map_sub`,
  `PDerivation.map_sub_eq_add_carry`.
* `PDerivation.attachedFrobenius`, `PDerivation.attachedPhi`, `PDerivation.mul_map_mul`,
  `PDerivation.mul_apply_mul`, `PDerivation.mul_apply_add_add_pow_sub`,
  `PDerivation.dvd_pow_sub_self`, `PDerivation.int_dvd_sub_pow`, `PDerivation.apply_natCast`,
  `PDerivation.apply_intCast`, `PDerivation.apply_natCast_p`,
  `PDerivation.subsingleton_codomain_of_natCast_eq_zero`,
  `PDerivation.subsingleton_of_natCast_eq_zero`.
* `PDerivation.comp`, `PDerivation.map`, `PDerivation.congrRingEquiv`, `PDerivation.congrId`,
  `PDerivation.attachedFrobenius_congrId`, `PDerivation.attachedPhi_congrId`,
  `PDerivation.eq_of_isSMulRegular`, `PDerivation.ofFrobeniusLift`.
* `DeltaRing.equivPDerivation`, `DeltaRing.forall_mem_compatSubring_iff_pDerivation`,
  `DeltaRing.compatSubring_eq_top_iff_pDerivation`, `DeltaRing.map_delta_iff_map_frobeniusLift`,
  `DeltaRing.instUniqueInt`, `PDerivation.instUniqueInt`, `DeltaRing.delta_int_natCast_p_lt_zero`,
  `DeltaRing.delta_int_two_lt_zero`, `DeltaRingHom.ofInt`, `DeltaRingHom.instUniqueFromInt`,
  `PDerivation.intPDerivation`, `PDerivation.not_exists_pDerivation_int_coe_eq_zero`,
  `PDerivation.intToZModPDerivation`.
-/

@[expose] public section

open scoped DeltaRing

namespace DeltaRing

section CarryAndIterates

/-- Reindexing of `DeltaRing.carry p x y` over the half-open interval `Finset.Ico 1 p`. -/
theorem carry_eq_sum_Ico (p : ℕ) {A : Type*} [CommSemiring A] (x y : A) :
    carry p x y = ∑ i ∈ Finset.Ico 1 p, ((p.choose i / p : ℕ) : A) * x ^ i * y ^ (p - i) := by
  rw [carry_def, show Finset.Ioo 0 p = Finset.Ico 1 p by
    ext i; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega]

/-- At `p = 0`, the carry polynomial `DeltaRing.carry 0 x y` vanishes identically. -/
@[simp, grind =]
theorem carry_zero_p {A : Type*} [CommSemiring A] (x y : A) : carry 0 x y = 0 := by
  rw [carry_def]; simp

/-- At `p = 1`, the carry polynomial `DeltaRing.carry 1 x y` vanishes identically. -/
@[simp, grind =]
theorem carry_one {A : Type*} [CommSemiring A] (x y : A) : carry 1 x y = 0 := by
  rw [carry_def, show Finset.Ioo 0 1 = ∅ by ext i; simp; omega, Finset.sum_empty]

/-- At the prime `p = 2`, the carry polynomial `DeltaRing.carry 2 x y` equals `x * y`. -/
@[simp, grind =]
theorem carry_two {A : Type*} [CommSemiring A] (x y : A) : carry 2 x y = x * y := by
  rw [carry_def, show Finset.Ioo 0 2 = {1} by ext i; simp; omega, Finset.sum_singleton,
    show (2 : ℕ).choose 1 / 2 = 1 from rfl]
  simp

/-- At the prime `p = 3`, `DeltaRing.carry 3 x y = x ^ 2 * y + x * y ^ 2`. -/
@[simp, grind =]
theorem carry_three {A : Type*} [CommSemiring A] (x y : A) :
    carry 3 x y = x ^ 2 * y + x * y ^ 2 := by
  rw [carry_def, show Finset.Ioo 0 3 = {1, 2} by ext i; simp; omega,
    Finset.sum_pair (by omega : (1 : ℕ) ≠ 2), show (3 : ℕ).choose 1 / 3 = 1 from rfl,
    show (3 : ℕ).choose 2 / 3 = 1 from rfl]
  simp [add_comm]

/-- At a prime `p`, every interior binomial coefficient `p.choose i` (`0 < i < p`) is an exact
multiple of `p`: `p * (p.choose i / p) = p.choose i`. -/
theorem mul_choose_div_self {p i : ℕ} (hp : p.Prime) (hi : i ∈ Finset.Ioo 0 p) :
    p * (p.choose i / p) = p.choose i := by
  rcases Finset.mem_Ioo.mp hi with ⟨hi0, hip⟩
  exact Nat.mul_div_cancel' (Nat.Prime.dvd_choose_self hp hi0.ne' hip)

/-- For odd `p`, the carry polynomial vanishes on the anti-diagonal `(z, -z)`. -/
theorem carry_neg_self_of_odd {p : ℕ} (hp : Odd p) {A : Type*} [CommRing A] (z : A) :
    carry p z (-z) = 0 := by
  obtain ⟨k, rfl⟩ := hp
  have hsplit : Finset.Ioo 0 (2 * k + 1) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (2 * k) := by
    ext i; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (2 * k)) := by
    rw [Finset.disjoint_left]; intro i hi₁ hi₂; simp only [Finset.mem_Icc] at hi₁ hi₂; omega
  rw [carry_def, hsplit, Finset.sum_union hdisj]
  have hreindex :
      ∑ j ∈ Finset.Icc (k + 1) (2 * k),
        (((2 * k + 1).choose j / (2 * k + 1) : ℕ) : A) * z ^ j * (-z) ^ (2 * k + 1 - j) =
      ∑ i ∈ Finset.Icc 1 k,
        (((2 * k + 1).choose i / (2 * k + 1) : ℕ) : A) * z ^ (2 * k + 1 - i) * (-z) ^ i := by
    refine Finset.sum_nbij (2 * k + 1 - ·)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).2; omega,
        by have := (Finset.mem_Icc.mp hj).1; omega⟩)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := Finset.mem_Icc.mp hj₁; have := Finset.mem_Icc.mp hj₂; dsimp only at h; omega)
      (fun i hi ↦ ⟨2 * k + 1 - i, Finset.mem_coe.mpr (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hi).2; omega,
          by have := (Finset.mem_Icc.mp hi).1; omega⟩),
        by have := (Finset.mem_Icc.mp hi).2; dsimp only; omega⟩)
      fun j hj ↦ ?_
    have hjle : j ≤ 2 * k + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
    rw [Nat.choose_symm hjle, Nat.sub_sub_self hjle]
  rw [hreindex, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik : i ≤ k := (Finset.mem_Icc.mp hi).2
  have hcancel : z ^ i * (-z) ^ (2 * k + 1 - i) + z ^ (2 * k + 1 - i) * (-z) ^ i = 0 := by
    have hpow : z ^ i * z ^ (2 * k + 1 - i) = z ^ (2 * k + 1) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [neg_pow z (2 * k + 1 - i), neg_pow z i]
    rcases Nat.even_or_odd i with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [Even.neg_one_pow ⟨m, rfl⟩, Odd.neg_one_pow ⟨k - m, by omega⟩]
      linear_combination -hpow + hpow
    · rw [Odd.neg_one_pow ⟨m, rfl⟩, Even.neg_one_pow ⟨k - m, by omega⟩]
      linear_combination hpow - hpow
  calc
    (((2 * k + 1).choose i / (2 * k + 1) : ℕ) : A) * z ^ i * (-z) ^ (2 * k + 1 - i) +
        (((2 * k + 1).choose i / (2 * k + 1) : ℕ) : A) * z ^ (2 * k + 1 - i) * (-z) ^ i =
      (((2 * k + 1).choose i / (2 * k + 1) : ℕ) : A) *
        (z ^ i * (-z) ^ (2 * k + 1 - i) + z ^ (2 * k + 1 - i) * (-z) ^ i) := by ring
    _ = 0 := by rw [hcancel, mul_zero]

/-- At `p = 2`, the anti-diagonal carry `DeltaRing.carry 2 z (-z)` equals `-z ^ 2`. -/
theorem carry_two_neg_self {A : Type*} [CommRing A] (z : A) : carry 2 z (-z) = -z ^ 2 := by
  rw [carry_two, mul_neg, sq]

/-- Unconditional iterate congruence: for any `p : ℕ`, commutative ring `A`, map `d : A → A`,
`n : ℕ`, and `a : A`, `(p : A)` divides `(fun x ↦ x ^ p + (p : A) * d x)^[n] a - a ^ p ^ n`. -/
theorem dvd_iterate_pow_add_mul_sub_pow (p : ℕ) {A : Type*} [CommRing A] (d : A → A) (n : ℕ)
    (a : A) : (p : A) ∣ (fun x ↦ x ^ p + (p : A) * d x)^[n] a - a ^ p ^ n := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · cases n with
    | zero => simp
    | succ n =>
      simp [Function.iterate_succ_apply', zero_pow (Nat.succ_ne_zero n)]
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ, pow_mul]
      have h1 : (p : A) ∣
          ((fun x ↦ x ^ p + (p : A) * d x)^[n] a) ^ p - (a ^ p ^ n) ^ p :=
        ih.trans (sub_dvd_pow_sub_pow _ _ p)
      have h2 : (p : A) ∣ (p : A) * d ((fun x ↦ x ^ p + (p : A) * d x)^[n] a) :=
        dvd_mul_right _ _
      simpa only [add_sub_right_comm] using dvd_add h1 h2

/-- For every `n : ℕ` and `a : A` in a `δ`-ring `A` at `p`, `(p : A)` divides
`(frobeniusLift p)^[n] a - a ^ p ^ n`. -/
theorem dvd_iterate_frobeniusLift_sub_pow {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    [DeltaRing p A] (n : ℕ) (a : A) :
    (p : A) ∣ (frobeniusLift p)^[n] a - a ^ p ^ n := by
  have hpow : ∀ k : ℕ, ⇑(frobeniusLift p ^ k : A →+* A) = (frobeniusLift p)^[k] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      ext x; rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, Function.iterate_succ_apply', ← ih]
  rw [← congrFun (hpow n) a]
  exact TauCeti.dvd_pow_apply_sub_pow_pow (fun x ↦ ⟨delta p x, frobeniusLift_sub_pow x⟩) n a

end CarryAndIterates

end DeltaRing

/-- A relative Joyal–Buium `p`-derivation along a ring homomorphism `f : A →+* B` at a natural
number `p` is a map `D : A → B` sending `0` and `1` to `0` and satisfying the additive carry
identity and the `f`-relative `p`-Leibniz identity. -/
structure PDerivation (p : ℕ) {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) where
  /-- Underlying function of a relative `p`-derivation. -/
  toFun : A → B
  /-- A relative `p`-derivation maps `0` to `0`. -/
  map_zero' : toFun 0 = 0
  /-- A relative `p`-derivation maps `1` to `0`. -/
  map_one' : toFun 1 = 0
  /-- Additive carry law along `f` for a relative `p`-derivation. -/
  map_add' : ∀ a b : A, toFun (a + b) = toFun a + toFun b - DeltaRing.carry p (f a) (f b)
  /-- Multiplicative `p`-Leibniz law along `f` for a relative `p`-derivation. -/
  map_mul' : ∀ a b : A,
    toFun (a * b) = f a ^ p * toFun b + f b ^ p * toFun a + (p : B) * toFun a * toFun b

namespace PDerivation

section CoreLaws

variable {p : ℕ} {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B}

/-- Function-coercion instance for relative `p`-derivations `PDerivation p f`. -/
instance instFunLike : FunLike (PDerivation p f) A B where
  coe D := D.toFun
  coe_injective D₁ D₂ h := by cases D₁; cases D₂; congr

/-- Coercion from `PDerivation p f` to `A → B` is injective. -/
theorem coe_injective : Function.Injective ((↑) : PDerivation p f → A → B) :=
  DFunLike.coe_injective

/-- Coercing a `PDerivation.mk` structure to a function recovers its underlying map. -/
@[simp, grind =]
theorem coe_mk (g : A → B) (h0 : g 0 = 0) (h1 : g 1 = 0)
    (hadd : ∀ a b : A, g (a + b) = g a + g b - DeltaRing.carry p (f a) (f b))
    (hmul : ∀ a b : A, g (a * b) = f a ^ p * g b + f b ^ p * g a + (p : B) * g a * g b) :
    ⇑(mk (p := p) (f := f) g h0 h1 hadd hmul) = g := rfl

/-- Two relative `p`-derivations along `f` agreeing pointwise are equal. -/
@[ext]
theorem ext {D₁ D₂ : PDerivation p f} (h : ∀ a : A, D₁ a = D₂ a) : D₁ = D₂ :=
  DFunLike.ext D₁ D₂ h

/-- Every relative `p`-derivation maps `0` to `0`. -/
@[simp, grind =]
theorem map_zero (D : PDerivation p f) : D 0 = 0 := D.map_zero'

/-- Every relative `p`-derivation maps `1` to `0`. -/
@[simp, grind =]
theorem map_one (D : PDerivation p f) : D 1 = 0 := D.map_one'

/-- Additive carry law `D (a + b) = D a + D b - DeltaRing.carry p (f a) (f b)`. -/
theorem map_add (D : PDerivation p f) (a b : A) :
    D (a + b) = D a + D b - DeltaRing.carry p (f a) (f b) := D.map_add' a b

/-- Rearranged additive carry identity `D (a + b) + DeltaRing.carry p (f a) (f b) = D a + D b`. -/
theorem map_add_add_carry (D : PDerivation p f) (a b : A) :
    D (a + b) + DeltaRing.carry p (f a) (f b) = D a + D b := by
  rw [D.map_add, sub_add_cancel]

/-- Multiplicative `p`-Leibniz law for `D : PDerivation p f`. -/
theorem map_mul (D : PDerivation p f) (a b : A) :
    D (a * b) = f a ^ p * D b + f b ^ p * D a + (p : B) * D a * D b := D.map_mul' a b

/-- Value of a relative `p`-derivation `D` at `-a`. -/
theorem map_neg (D : PDerivation p f) (a : A) :
    D (-a) = DeltaRing.carry p (f a) (-f a) - D a := by
  have h := D.map_add_add_carry a (-a)
  rw [add_neg_cancel, D.map_zero, _root_.map_neg] at h
  linear_combination -h

/-- Value of a relative `p`-derivation `D` at `a - b`. -/
theorem map_sub (D : PDerivation p f) (a b : A) :
    D (a - b) =
      D a - D b + DeltaRing.carry p (f b) (-f b) - DeltaRing.carry p (f a) (-f b) := by
  rw [sub_eq_add_neg, D.map_add, D.map_neg, _root_.map_neg]; ring

/-- Value of a relative `p`-derivation `D` at `a - b` in single-carry form:
`D (a - b) = D a - D b + DeltaRing.carry p (f (a - b)) (f b)`. -/
theorem map_sub_eq_add_carry (D : PDerivation p f) (a b : A) :
    D (a - b) = D a - D b + DeltaRing.carry p (f (a - b)) (f b) := by
  have h := D.map_add_add_carry (a - b) b
  rw [sub_add_cancel] at h
  linear_combination -h

end CoreLaws

section AttachedFrobenius

variable {p : ℕ} {A B : Type*} [CommRing A] [CommRing B] {f : A →+* B}

/-- The Frobenius-lift map `a ↦ f a ^ p + (p : B) * D a` attached to `D : PDerivation p f`. -/
def attachedFrobenius (D : PDerivation p f) (a : A) : B := f a ^ p + (p : B) * D a

/-- Function-level formula for `PDerivation.attachedFrobenius`. -/
theorem attachedFrobenius_def (D : PDerivation p f) :
    D.attachedFrobenius = fun a ↦ f a ^ p + (p : B) * D a := rfl

/-- Pointwise evaluation of `PDerivation.attachedFrobenius`. -/
@[simp, grind =]
theorem attachedFrobenius_apply (D : PDerivation p f) (a : A) :
    D.attachedFrobenius a = f a ^ p + (p : B) * D a := rfl

/-- Difference identity `D.attachedFrobenius a - f a ^ p = (p : B) * D a`. -/
theorem attachedFrobenius_sub_pow (D : PDerivation p f) (a : A) :
    D.attachedFrobenius a - f a ^ p = (p : B) * D a := add_sub_cancel_left _ _

/-- For every `p : ℕ`, `D.attachedFrobenius 1 = 1`. -/
theorem attachedFrobenius_one (D : PDerivation p f) : D.attachedFrobenius 1 = 1 := by simp

/-- Whenever `p ≠ 0`, `D.attachedFrobenius 0 = 0`. -/
theorem attachedFrobenius_zero (D : PDerivation p f) (hp : p ≠ 0) :
    D.attachedFrobenius 0 = 0 := by
  rw [attachedFrobenius_apply, _root_.map_zero, zero_pow hp, D.map_zero, mul_zero, add_zero]

/-- For every `p : ℕ`, `PDerivation.attachedFrobenius` is multiplicative. -/
theorem attachedFrobenius_mul (D : PDerivation p f) (a b : A) :
    D.attachedFrobenius (a * b) = D.attachedFrobenius a * D.attachedFrobenius b := by
  rw [attachedFrobenius_apply, attachedFrobenius_apply, attachedFrobenius_apply, _root_.map_mul,
    mul_pow, D.map_mul]
  ring

/-- At a prime `p`, `PDerivation.attachedFrobenius` is additive. -/
theorem attachedFrobenius_add (D : PDerivation p f) (hp : p.Prime) (a b : A) :
    D.attachedFrobenius (a + b) = D.attachedFrobenius a + D.attachedFrobenius b := by
  have : Fact p.Prime := ⟨hp⟩
  rw [attachedFrobenius_apply, attachedFrobenius_apply, attachedFrobenius_apply, _root_.map_add,
    DeltaRing.add_pow_eq_add_pow_add_p_mul_carry, D.map_add]
  ring

/-- At a prime `p`, `PDerivation.attachedFrobenius` upgrades to a bundled ring homomorphism
`A →+* B` lifting the `p`-th power map along `f` modulo `p`. -/
def attachedPhi (D : PDerivation p f) (hp : p.Prime) : A →+* B where
  toFun := D.attachedFrobenius
  map_zero' := D.attachedFrobenius_zero hp.ne_zero
  map_one' := D.attachedFrobenius_one
  map_add' := D.attachedFrobenius_add hp
  map_mul' := D.attachedFrobenius_mul

/-- Underlying function characterization of `PDerivation.attachedPhi`. -/
theorem attachedPhi_def (D : PDerivation p f) (hp : p.Prime) :
    ⇑(D.attachedPhi hp) = D.attachedFrobenius := rfl

/-- Pointwise evaluation of `PDerivation.attachedPhi`. -/
@[simp, grind =]
theorem attachedPhi_apply (D : PDerivation p f) (hp : p.Prime) (a : A) :
    D.attachedPhi hp a = f a ^ p + (p : B) * D a := rfl

/-- Unconditional `p`-scaled `p`-Leibniz product identity for `D : PDerivation p f`. -/
theorem mul_map_mul (D : PDerivation p f) (a b : A) :
    (p : B) * D (a * b) = (p : B) * (f a ^ p * D b + f b ^ p * D a + (p : B) * D a * D b) :=
  congrArg ((p : B) * ·) (D.map_mul a b)

/-- Unconditional `p`-scaled multiplicative identity for `D : PDerivation p f`. -/
theorem mul_apply_mul (D : PDerivation p f) (x y : A) :
    (p : B) * D (x * y) =
      (f x ^ p + (p : B) * D x) * (f y ^ p + (p : B) * D y) - f (x * y) ^ p := by
  rw [D.map_mul, _root_.map_mul, mul_pow]; ring

/-- At a prime `p`, `p`-scaled additivity eliminates `DeltaRing.carry`:
`(p : B) * D (x + y) + (f (x + y) ^ p - f x ^ p - f y ^ p) = (p : B) * (D x + D y)`. -/
theorem mul_apply_add_add_pow_sub (D : PDerivation p f) (hp : p.Prime) (x y : A) :
    (p : B) * D (x + y) + (f (x + y) ^ p - f x ^ p - f y ^ p) = (p : B) * (D x + D y) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [D.map_add, _root_.map_add, DeltaRing.add_pow_eq_add_pow_add_p_mul_carry]; ring

/-- Fermat's little theorem in `ℕ`: at a prime `p`, `p` divides `n ^ p - n` for all `n : ℕ`. -/
theorem dvd_pow_sub_self {p : ℕ} (hp : p.Prime) (n : ℕ) : p ∣ n ^ p - n := by
  have : Fact p.Prime := ⟨hp⟩
  have hle : n ≤ n ^ p := Nat.le_self_pow hp.ne_zero n
  rw [← Int.natCast_dvd_natCast, Int.ofNat_sub hle, Nat.cast_pow,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

/-- Fermat's little theorem in `ℤ`: at a prime `p`, `(p : ℤ)` divides `n - n ^ p` for all
`n : ℤ`. -/
theorem int_dvd_sub_pow {p : ℕ} (hp : p.Prime) (n : ℤ) : (p : ℤ) ∣ n - n ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.pow_card, sub_self]

/-- Universal integer Fermat quotient formula for any `D : PDerivation p f` at a prime `p`:
`D (n : A) = (((n - n ^ p) / p : ℤ) : B)`. -/
theorem apply_intCast (D : PDerivation p f) (hp : p.Prime) (n : ℤ) :
    D (n : A) = (((n - n ^ p) / (p : ℤ) : ℤ) : B) := by
  have : Fact p.Prime := ⟨hp⟩
  let S : AddSubgroup ℤ :=
    { carrier := {m : ℤ | D (m : A) = ((DeltaRing.delta p m : ℤ) : B)}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb ↦ by
        change D ((a + b : ℤ) : A) = ((DeltaRing.delta p (a + b) : ℤ) : B)
        have ha' : D (a : A) = ((DeltaRing.delta p a : ℤ) : B) := ha
        have hb' : D (b : A) = ((DeltaRing.delta p b : ℤ) : B) := hb
        have hδ := congrArg (Int.castRingHom B) (DeltaRing.delta_add (p := p) a b)
        simp only [_root_.map_sub, _root_.map_add, DeltaRing.map_carry, eq_intCast] at hδ
        rw [Int.cast_add, D.map_add, ha', hb', _root_.map_intCast, _root_.map_intCast, hδ]
      neg_mem' := fun {a} ha ↦ by
        change D ((-a : ℤ) : A) = ((DeltaRing.delta p (-a) : ℤ) : B)
        have ha' : D (a : A) = ((DeltaRing.delta p a : ℤ) : B) := ha
        have hδ := congrArg (Int.castRingHom B) (DeltaRing.delta_neg (p := p) a)
        simp only [_root_.map_sub, DeltaRing.map_carry, _root_.map_neg, eq_intCast] at hδ
        rw [Int.cast_neg, D.map_neg, ha', _root_.map_intCast, hδ] }
  have h1 : (1 : ℤ) ∈ S := by
    change D ((1 : ℤ) : A) = ((DeltaRing.delta p (1 : ℤ) : ℤ) : B); simp
  have hn : n • (1 : ℤ) ∈ S := S.zsmul_mem h1 n
  rwa [smul_eq_mul, mul_one] at hn

/-- Universal natural-number Fermat quotient formula for any `D : PDerivation p f` at a prime `p`:
`D (n : A) = -(((n ^ p - n) / p : ℕ) : B)`. -/
theorem apply_natCast (D : PDerivation p f) (hp : p.Prime) (n : ℕ) :
    D (n : A) = -(((n ^ p - n) / p : ℕ) : B) := by
  have hle : n ≤ n ^ p := Nat.le_self_pow hp.ne_zero n
  obtain ⟨k, hk⟩ := dvd_pow_sub_self hp n
  have hk_div : (n ^ p - n) / p = k := by rw [hk, Nat.mul_div_cancel_left k hp.pos]
  have hint : ((n : ℤ) - (n : ℤ) ^ p) / (p : ℤ) = -(k : ℤ) := by
    have hsub : (n : ℤ) - (n : ℤ) ^ p = (p : ℤ) * -(k : ℤ) := by
      have hkZ : ((n ^ p - n : ℕ) : ℤ) = (p : ℤ) * (k : ℤ) := by exact_mod_cast hk
      rw [Int.ofNat_sub hle, Nat.cast_pow] at hkZ
      linear_combination -hkZ
    rw [hsub, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  rw [← Int.cast_natCast n, D.apply_intCast hp (n : ℤ), hint, hk_div, Int.cast_neg,
    Int.cast_natCast]

/-- At a prime `p`, every relative `p`-derivation `D : PDerivation p f` satisfies
`D (p : A) = 1 - (p : B) ^ (p - 1)`. -/
@[simp, grind =]
theorem apply_natCast_p (D : PDerivation p f) (hp : p.Prime) :
    D (p : A) = 1 - (p : B) ^ (p - 1) := by
  have hpow : (p : ℤ) ^ p = (p : ℤ) * (p : ℤ) ^ (p - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
  have hdiv : ((p : ℤ) - (p : ℤ) ^ p) / (p : ℤ) = 1 - (p : ℤ) ^ (p - 1) := by
    rw [show (p : ℤ) - (p : ℤ) ^ p = (p : ℤ) * (1 - (p : ℤ) ^ (p - 1)) by rw [hpow]; ring,
      Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  rw [← Int.cast_natCast p, D.apply_intCast hp (p : ℤ), hdiv]; push_cast; rfl

/-- If `D : PDerivation p f` at a prime `p` and `(p : A) = 0` in the domain `A`, then the codomain
`B` is `Subsingleton`. -/
theorem subsingleton_codomain_of_natCast_eq_zero (D : PDerivation p f) (hp : p.Prime)
    (hp0 : (p : A) = 0) : Subsingleton B := by
  have hpB : (p : B) = 0 := by rw [← _root_.map_natCast f, hp0, _root_.map_zero]
  have h := D.apply_natCast_p hp
  rw [hp0, D.map_zero, hpB, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), sub_zero] at h
  exact subsingleton_of_zero_eq_one h

/-- If `f : A →+* B` is injective, `D : PDerivation p f` at a prime `p`, and `(p : B) = 0`, then
`B` is `Subsingleton`. -/
theorem subsingleton_codomain_of_injective_of_natCast_eq_zero (D : PDerivation p f)
    (hf : Function.Injective f) (hp : p.Prime) (hp0 : (p : B) = 0) : Subsingleton B :=
  D.subsingleton_codomain_of_natCast_eq_zero hp
    (hf (by rw [_root_.map_natCast, hp0, _root_.map_zero]))

/-- For a self-`p`-derivation `D : PDerivation p (RingHom.id A)` at a prime `p`, `(p : A) = 0`
implies `Subsingleton A`. -/
theorem subsingleton_of_natCast_eq_zero (D : PDerivation p (RingHom.id A)) (hp : p.Prime)
    (hp0 : (p : A) = 0) : Subsingleton A :=
  D.subsingleton_codomain_of_natCast_eq_zero hp hp0

/-- If `B` is nontrivial and `D : PDerivation p f` at a prime `p`, then `(p : A) ≠ 0`. -/
theorem natCast_ne_zero_of_nontrivial [Nontrivial B] (D : PDerivation p f) (hp : p.Prime) :
    (p : A) ≠ 0 := fun hp0 ↦ by
  have := D.subsingleton_codomain_of_natCast_eq_zero hp hp0
  exact false_of_nontrivial_of_subsingleton B

end AttachedFrobenius

section Functoriality

variable {p : ℕ} {A B C D' : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D']
  {f : A →+* B}

/-- Precomposition of `D : PDerivation p f` with `g : C →+* A`, producing a relative
`p`-derivation along `f.comp g`. -/
def comp (D : PDerivation p f) (g : C →+* A) : PDerivation p (f.comp g) where
  toFun c := D (g c)
  map_zero' := by rw [_root_.map_zero, D.map_zero]
  map_one' := by rw [_root_.map_one, D.map_one]
  map_add' x y := by rw [_root_.map_add, D.map_add, RingHom.comp_apply, RingHom.comp_apply]
  map_mul' x y := by rw [_root_.map_mul, D.map_mul, RingHom.comp_apply, RingHom.comp_apply]

/-- Function-level formula for `PDerivation.comp`. -/
theorem comp_def (D : PDerivation p f) (g : C →+* A) : ⇑(D.comp g) = D ∘ g := rfl

/-- Pointwise evaluation of `PDerivation.comp`. -/
@[simp, grind =]
theorem comp_apply (D : PDerivation p f) (g : C →+* A) (c : C) : D.comp g c = D (g c) := rfl

/-- Precomposing a relative `p`-derivation with `RingHom.id` leaves it unchanged. -/
@[simp, grind =]
theorem comp_id (D : PDerivation p f) : D.comp (RingHom.id A) = D := by ext; rfl

/-- Associativity of precomposition for relative `p`-derivations. -/
theorem comp_assoc (D : PDerivation p f) (g : C →+* A) (k : D' →+* C) :
    (D.comp g).comp k = D.comp (g.comp k) := rfl

/-- Compatibility of `PDerivation.attachedFrobenius` with precomposition `PDerivation.comp`. -/
@[grind =]
theorem attachedFrobenius_comp (D : PDerivation p f) (g : C →+* A) (c : C) :
    (D.comp g).attachedFrobenius c = D.attachedFrobenius (g c) := rfl

/-- Compatibility of `PDerivation.attachedPhi` with precomposition `PDerivation.comp`. -/
theorem attachedPhi_comp (D : PDerivation p f) (g : C →+* A) (hp : p.Prime) :
    (D.comp g).attachedPhi hp = (D.attachedPhi hp).comp g := rfl

/-- Postcomposition of `D : PDerivation p f` with `h : B →+* C`, producing a relative
`p`-derivation along `h.comp f`. -/
def map (D : PDerivation p f) (h : B →+* C) : PDerivation p (h.comp f) where
  toFun a := h (D a)
  map_zero' := by rw [D.map_zero, _root_.map_zero]
  map_one' := by rw [D.map_one, _root_.map_zero]
  map_add' x y := by
    rw [D.map_add, _root_.map_sub, _root_.map_add, DeltaRing.map_carry, RingHom.comp_apply,
      RingHom.comp_apply]
  map_mul' x y := by
    simp only [D.map_mul, _root_.map_add, _root_.map_mul, _root_.map_pow, _root_.map_natCast,
      RingHom.comp_apply]

/-- Function-level formula for `PDerivation.map`. -/
theorem map_def (D : PDerivation p f) (h : B →+* C) : ⇑(D.map h) = h ∘ D := rfl

/-- Pointwise evaluation of `PDerivation.map`. -/
@[simp, grind =]
theorem map_apply (D : PDerivation p f) (h : B →+* C) (a : A) : D.map h a = h (D a) := rfl

/-- Postcomposing a relative `p`-derivation with `RingHom.id` leaves it unchanged. -/
@[simp, grind =]
theorem id_map (D : PDerivation p f) : D.map (RingHom.id B) = D := by ext; rfl

/-- Associativity of postcomposition for relative `p`-derivations. -/
theorem map_comp (D : PDerivation p f) (h : B →+* C) (k : C →+* D') :
    (D.map h).map k = D.map (k.comp h) := rfl

/-- Precomposition and postcomposition of relative `p`-derivations commute. -/
theorem map_comp_comm (D : PDerivation p f) (g : C →+* A) (h : B →+* D') :
    (D.comp g).map h = (D.map h).comp g := rfl

/-- Compatibility of `PDerivation.attachedFrobenius` with postcomposition `PDerivation.map`. -/
theorem attachedFrobenius_map (D : PDerivation p f) (h : B →+* C) (a : A) :
    (D.map h).attachedFrobenius a = h (D.attachedFrobenius a) := by
  simp [attachedFrobenius_apply]

/-- Compatibility of `PDerivation.attachedPhi` with postcomposition `PDerivation.map`. -/
theorem attachedPhi_map (D : PDerivation p f) (h : B →+* C) (hp : p.Prime) :
    (D.map h).attachedPhi hp = h.comp (D.attachedPhi hp) := by
  ext a; exact D.attachedFrobenius_map h a

end Functoriality

section CongrAndTorsionFree

variable {p : ℕ} {A A' B B' C : Type*} [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
  [CommRing C] {f : A →+* B}

/-- Transport of relative `p`-derivations along ring equivalences `eA : A ≃+* A'` and
`eB : B ≃+* B'`. -/
def congrRingEquiv (eA : A ≃+* A') (eB : B ≃+* B') :
    PDerivation p f ≃ PDerivation p (((eB : B →+* B').comp f).comp (eA.symm : A' →+* A)) where
  toFun D := (D.map (eB : B →+* B')).comp (eA.symm : A' →+* A)
  invFun D' :=
    { toFun := fun a ↦ eB.symm (D' (eA a))
      map_zero' := by rw [_root_.map_zero, D'.map_zero, _root_.map_zero]
      map_one' := by rw [_root_.map_one, D'.map_one, _root_.map_zero]
      map_add' := fun x y ↦ by
        rw [_root_.map_add, D'.map_add, _root_.map_sub, _root_.map_add, DeltaRing.map_carry]
        simp
      map_mul' := fun x y ↦ by
        rw [_root_.map_mul, D'.map_mul]
        simp }
  left_inv D := by ext a; change eB.symm (eB (D (eA.symm (eA a)))) = D a; simp
  right_inv D' := by ext a'; change eB (eB.symm (D' (eA (eA.symm a')))) = D' a'; simp

/-- Forward-map characterization of `PDerivation.congrRingEquiv`. -/
theorem congrRingEquiv_def (eA : A ≃+* A') (eB : B ≃+* B') (D : PDerivation p f) :
    congrRingEquiv eA eB D = (D.map (eB : B →+* B')).comp (eA.symm : A' →+* A) := rfl

/-- Pointwise evaluation of the forward map of `PDerivation.congrRingEquiv`. -/
@[simp, grind =]
theorem congrRingEquiv_apply (eA : A ≃+* A') (eB : B ≃+* B') (D : PDerivation p f) (a' : A') :
    congrRingEquiv eA eB D a' = eB (D (eA.symm a')) := rfl

/-- Pointwise evaluation of the inverse map of `PDerivation.congrRingEquiv`. -/
@[simp, grind =]
theorem congrRingEquiv_symm_apply (eA : A ≃+* A') (eB : B ≃+* B')
    (D' : PDerivation p (((eB : B →+* B').comp f).comp (eA.symm : A' →+* A))) (a : A) :
    (congrRingEquiv eA eB).symm D' a = eB.symm (D' (eA a)) := rfl

/-- Transport of self-`p`-derivations along a ring equivalence `e : A ≃+* B`. -/
def congrId (e : A ≃+* B) : PDerivation p (RingHom.id A) ≃ PDerivation p (RingHom.id B) where
  toFun D :=
    { toFun := fun b ↦ e (D (e.symm b))
      map_zero' := by rw [_root_.map_zero, D.map_zero, _root_.map_zero]
      map_one' := by rw [_root_.map_one, D.map_one, _root_.map_zero]
      map_add' := fun x y ↦ by
        rw [_root_.map_add, D.map_add, _root_.map_sub, _root_.map_add, DeltaRing.map_carry]
        simp
      map_mul' := fun x y ↦ by rw [_root_.map_mul, D.map_mul]; simp }
  invFun D' :=
    { toFun := fun a ↦ e.symm (D' (e a))
      map_zero' := by rw [_root_.map_zero, D'.map_zero, _root_.map_zero]
      map_one' := by rw [_root_.map_one, D'.map_one, _root_.map_zero]
      map_add' := fun x y ↦ by
        rw [_root_.map_add, D'.map_add, _root_.map_sub, _root_.map_add, DeltaRing.map_carry]
        simp
      map_mul' := fun x y ↦ by rw [_root_.map_mul, D'.map_mul]; simp }
  left_inv D := by ext a; simp
  right_inv D' := by ext b; simp

/-- Function-level characterization of `PDerivation.congrId`. -/
theorem congrId_def (e : A ≃+* B) (D : PDerivation p (RingHom.id A)) :
    ⇑(congrId e D) = fun b ↦ e (D (e.symm b)) := rfl

/-- Pointwise evaluation of the forward map of `PDerivation.congrId`. -/
@[simp, grind =]
theorem congrId_apply (e : A ≃+* B) (D : PDerivation p (RingHom.id A)) (b : B) :
    congrId e D b = e (D (e.symm b)) := rfl

/-- Pointwise evaluation of the inverse map of `PDerivation.congrId`. -/
@[simp, grind =]
theorem congrId_symm_apply (e : A ≃+* B) (D' : PDerivation p (RingHom.id B)) (a : A) :
    (congrId e).symm D' a = e.symm (D' (e a)) := rfl

/-- Conjugation `PDerivation.congrId` along `RingEquiv.refl` is the identity equivalence. -/
@[simp, grind =]
theorem congrId_refl :
    congrId (RingEquiv.refl A) = Equiv.refl (PDerivation p (RingHom.id A)) := by ext; rfl

/-- Symmetry of `PDerivation.congrId` corresponds to inverting the ring equivalence. -/
theorem congrId_symm (e : A ≃+* B) : (congrId (p := p) e).symm = congrId e.symm := rfl

/-- Functoriality of `PDerivation.congrId` under composition of ring equivalences. -/
theorem congrId_trans (e₁ : A ≃+* B) (e₂ : B ≃+* C) :
    (congrId (p := p) e₁).trans (congrId e₂) = congrId (e₁.trans e₂) := by ext; rfl

/-- Pointwise compatibility of `PDerivation.attachedFrobenius` with conjugation `congrId`. -/
@[grind =]
theorem attachedFrobenius_congrId (e : A ≃+* B) (D : PDerivation p (RingHom.id A)) (b : B) :
    (congrId e D).attachedFrobenius b = e (D.attachedFrobenius (e.symm b)) := by
  simp [attachedFrobenius_apply]

/-- Compatibility of `PDerivation.attachedPhi` with conjugation `PDerivation.congrId`. -/
theorem attachedPhi_congrId (e : A ≃+* B) (D : PDerivation p (RingHom.id A)) (hp : p.Prime) :
    (congrId e D).attachedPhi hp =
      (e : A →+* B).comp ((D.attachedPhi hp).comp (e.symm : B →+* A)) := by
  ext b
  exact attachedFrobenius_congrId e D b

/-- When `(p : B)` is scalar-regular on `B`, a relative `p`-derivation `D : PDerivation p f` is
uniquely determined by `D.attachedFrobenius`. -/
theorem eq_of_isSMulRegular (hp : IsSMulRegular B (p : B)) {D₁ D₂ : PDerivation p f}
    (h : D₁.attachedFrobenius = D₂.attachedFrobenius) : D₁ = D₂ := by
  ext a
  have ha : f a ^ p + (p : B) * D₁ a = f a ^ p + (p : B) * D₂ a := congrFun h a
  exact hp (by simpa only [smul_eq_mul] using add_left_cancel ha)

private theorem eq_of_isSMulRegular_natCast_mul (hp : IsSMulRegular B (p : B)) {x y : B}
    (h : (p : B) * x = (p : B) * y) : x = y :=
  hp (by simpa only [smul_eq_mul] using h)

/-- Constructs `PDerivation p f` at a prime `p` when `(p : B)` is scalar-regular on `B` from a
ring homomorphism `φ : A →+* B` and a map `d : A → B` satisfying `φ a = f a ^ p + p * d a`. -/
def ofFrobeniusLift (hp_prime : p.Prime) (hp : IsSMulRegular B (p : B)) (φ : A →+* B)
    (d : A → B) (hd : ∀ a : A, φ a = f a ^ p + (p : B) * d a) : PDerivation p f where
  toFun := d
  map_zero' := by
    have h0 := hd 0
    rw [_root_.map_zero, _root_.map_zero, zero_pow hp_prime.ne_zero, zero_add] at h0
    exact eq_of_isSMulRegular_natCast_mul hp (by rw [← h0, mul_zero])
  map_one' := by
    have h1 := hd 1
    rw [_root_.map_one, _root_.map_one, one_pow] at h1
    exact eq_of_isSMulRegular_natCast_mul hp (by linear_combination -h1)
  map_add' x y := by
    have : Fact p.Prime := ⟨hp_prime⟩
    have hxy := hd (x + y)
    rw [_root_.map_add, _root_.map_add, hd x, hd y,
      DeltaRing.add_pow_eq_add_pow_add_p_mul_carry] at hxy
    exact eq_of_isSMulRegular_natCast_mul hp (by linear_combination -hxy)
  map_mul' x y := by
    have hxy := hd (x * y)
    rw [_root_.map_mul, _root_.map_mul, hd x, hd y, mul_pow] at hxy
    exact eq_of_isSMulRegular_natCast_mul hp (by linear_combination -hxy)

/-- Underlying function characterization of `PDerivation.ofFrobeniusLift`. -/
theorem ofFrobeniusLift_def (hp_prime : p.Prime) (hp : IsSMulRegular B (p : B)) (φ : A →+* B)
    (d : A → B) (hd : ∀ a : A, φ a = f a ^ p + (p : B) * d a) :
    ⇑(ofFrobeniusLift hp_prime hp φ d hd) = d := rfl

/-- Pointwise evaluation of `PDerivation.ofFrobeniusLift`. -/
@[simp, grind =]
theorem ofFrobeniusLift_apply (hp_prime : p.Prime) (hp : IsSMulRegular B (p : B)) (φ : A →+* B)
    (d : A → B) (hd : ∀ a : A, φ a = f a ^ p + (p : B) * d a) (a : A) :
    ofFrobeniusLift hp_prime hp φ d hd a = d a := rfl

/-- `PDerivation.attachedPhi` recovers `φ` on `PDerivation.ofFrobeniusLift`. -/
@[simp, grind =]
theorem attachedPhi_ofFrobeniusLift (hp_prime : p.Prime) (hp : IsSMulRegular B (p : B))
    (φ : A →+* B) (d : A → B) (hd : ∀ a : A, φ a = f a ^ p + (p : B) * d a) :
    (ofFrobeniusLift hp_prime hp φ d hd).attachedPhi hp_prime = φ := by
  ext a; exact (hd a).symm

end CongrAndTorsionFree

end PDerivation

namespace DeltaRing

section EquivPDerivation

/-- Canonical equivalence between `DeltaRing p A` structures at a prime `p` and self-`p`-derivations
`PDerivation p (RingHom.id A)`. -/
def equivPDerivation (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] :
    DeltaRing p A ≃ PDerivation p (RingHom.id A) where
  toFun inst :=
    { toFun := @delta p _ A _ inst
      map_zero' := @delta_zero p _ A _ inst
      map_one' := @delta_one p _ A _ inst
      map_add' := @delta_add p _ A _ inst
      map_mul' := @delta_mul p _ A _ inst }
  invFun D :=
    { delta' := D
      delta_zero' := D.map_zero
      delta_one' := D.map_one
      delta_add' := D.map_add
      delta_mul' := D.map_mul }
  left_inv inst := by cases inst; rfl
  right_inv D := by cases D; rfl

/-- Underlying function characterization of `DeltaRing.equivPDerivation`. -/
theorem equivPDerivation_def (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    (inst : DeltaRing p A) :
    ⇑(equivPDerivation p A inst) = @delta p _ A _ inst := rfl

/-- Pointwise evaluation of `DeltaRing.equivPDerivation` recovers `DeltaRing.delta`. -/
@[simp, grind =]
theorem equivPDerivation_apply {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    (inst : DeltaRing p A) (a : A) :
    equivPDerivation p A inst a = @delta p _ A _ inst a := rfl

/-- `DeltaRing.delta` on the `δ`-ring structure `(DeltaRing.equivPDerivation p A).symm D` agrees
pointwise with `D`. -/
@[simp]
theorem equivPDerivation_symm_apply_delta {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    (D : PDerivation p (RingHom.id A)) (a : A) :
    @delta p _ A _ ((equivPDerivation p A).symm D) a = D a := rfl

/-- `PDerivation.attachedPhi` on `DeltaRing.equivPDerivation p A inst` equals
`DeltaRing.frobeniusLift p`. -/
theorem attachedPhi_equivPDerivation {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    (inst : DeltaRing p A) :
    (equivPDerivation p A inst).attachedPhi Fact.out = @frobeniusLift p _ A _ inst := rfl

/-- `DeltaRing.frobeniusLift` on `(DeltaRing.equivPDerivation p A).symm D` equals
`D.attachedPhi Fact.out`. -/
theorem frobeniusLift_equivPDerivation_symm {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
    (D : PDerivation p (RingHom.id A)) :
    @frobeniusLift p _ A _ ((equivPDerivation p A).symm D) = D.attachedPhi Fact.out := rfl

/-- A ring homomorphism `f : A →+* B` between `δ`-rings commutes with `DeltaRing.delta p` on all
elements if and only if precomposing `B`'s `p`-derivation with `f` equals postcomposing `A`'s
`p`-derivation with `f`. -/
theorem forall_mem_compatSubring_iff_pDerivation {p : ℕ} [Fact p.Prime] {A B : Type*}
    [CommRing A] [CommRing B] [DeltaRing p A] [DeltaRing p B] (f : A →+* B) :
    (∀ x : A, f (delta p x) = delta p (f x)) ↔
      (equivPDerivation p B inferInstance).comp f =
        (equivPDerivation p A inferInstance).map f := by
  rw [PDerivation.ext_iff]
  exact forall_congr' fun x ↦ eq_comm

/-- `DeltaRing.compatSubring p f = ⊤` if and only if `(equivPDerivation p B _).comp f` and
`(equivPDerivation p A _).map f` coincide in `PDerivation p f`. -/
theorem compatSubring_eq_top_iff_pDerivation {p : ℕ} [Fact p.Prime] {A B : Type*}
    [CommRing A] [CommRing B] [DeltaRing p A] [DeltaRing p B] (f : A →+* B) :
    compatSubring p f = ⊤ ↔
      (equivPDerivation p B inferInstance).comp f =
        (equivPDerivation p A inferInstance).map f := by
  rw [Subring.eq_top_iff']
  simp_rw [mem_compatSubring_iff]
  exact forall_mem_compatSubring_iff_pDerivation f

/-- When `(p : B)` is scalar-regular on `B`, a ring homomorphism `f : A →+* B` between `δ`-rings
commutes with `DeltaRing.delta p` if and only if it commutes with `DeltaRing.frobeniusLift p`. -/
theorem map_delta_iff_map_frobeniusLift {p : ℕ} [Fact p.Prime] {A B : Type*} [CommRing A]
    [CommRing B] [DeltaRing p A] [DeltaRing p B] (hp : IsSMulRegular B (p : B)) (f : A →+* B) :
    (∀ a : A, f (delta p a) = delta p (f a)) ↔
      ∀ a : A, f (frobeniusLift p a) = frobeniusLift p (f a) := by
  rw [forall_mem_compatSubring_iff_pDerivation]
  have hcomp : ∀ a : A,
      ((equivPDerivation p B inferInstance).comp f).attachedFrobenius a =
        frobeniusLift p (f a) := fun _ ↦ rfl
  have hmap : ∀ a : A,
      ((equivPDerivation p A inferInstance).map f).attachedFrobenius a =
        f (frobeniusLift p a) := fun a ↦ by
    rw [PDerivation.attachedFrobenius_map, PDerivation.attachedFrobenius_apply,
      RingHom.id_apply, equivPDerivation_apply, ← frobeniusLift_apply]
  refine ⟨fun h a ↦ ?_, fun h ↦ PDerivation.eq_of_isSMulRegular hp (funext fun a ↦ ?_)⟩
  · rw [← hmap a, ← hcomp a, h]
  · rw [hcomp a, hmap a, h a]

/-- Uniqueness of the `δ`-ring structure on `ℤ` at any prime `p`. -/
instance instUniqueInt (p : ℕ) [Fact p.Prime] : Unique (DeltaRing p ℤ) where
  default := instInt p
  uniq inst := by
    ext n
    have h := @delta_intCast p _ ℤ _ inst n
    rwa [Int.cast_id, Int.cast_id, ← delta_int_def] at h

/-- On `ℤ`, `DeltaRing.delta p (p : ℤ) < 0` at every prime `p`. -/
theorem delta_int_natCast_p_lt_zero (p : ℕ) [Fact p.Prime] : delta p (p : ℤ) < 0 := by
  have hp : p.Prime := Fact.out
  rw [delta_natCast_p]
  have hle : (2 : ℤ) ≤ (p : ℤ) ^ (p - 1) := by
    have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
    calc
      (2 : ℤ) ≤ (p : ℤ) ^ 1 := by simpa using hp2
      _ ≤ (p : ℤ) ^ (p - 1) := pow_le_pow_right₀ (by omega) (Nat.sub_pos_of_lt hp.one_lt)
  omega

/-- On `ℤ`, `DeltaRing.delta p (2 : ℤ) < 0` at every prime `p`. -/
theorem delta_int_two_lt_zero (p : ℕ) [Fact p.Prime] : delta p (2 : ℤ) < 0 := by
  have hp : p.Prime := Fact.out
  have hsub := frobeniusLift_sub_pow (p := p) (2 : ℤ)
  rw [frobeniusLift_int, RingHom.id_apply] at hsub
  have h4 : (4 : ℤ) ≤ (2 : ℤ) ^ p := by
    calc
      (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      _ ≤ (2 : ℤ) ^ p := pow_le_pow_right₀ (by omega) hp.two_le
  have hmul : (p : ℤ) * delta p (2 : ℤ) < 0 := by linarith
  have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  nlinarith

end EquivPDerivation

end DeltaRing

namespace DeltaRingHom

/-- The initial `δ`-ring homomorphism `ℤ →δ[p] A` into any `δ`-ring `A` at a prime `p`. -/
def ofInt (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [DeltaRing p A] : ℤ →δ[p] A where
  toRingHom := Int.castRingHom A
  map_delta' n := by
    change ((DeltaRing.delta p n : ℤ) : A) = DeltaRing.delta p (n : A)
    rw [DeltaRing.delta_intCast, DeltaRing.delta_int_def]

/-- Function-level characterization of `DeltaRingHom.ofInt`. -/
theorem ofInt_def (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [DeltaRing p A] :
    ⇑(ofInt p A) = Int.cast := rfl

/-- Pointwise evaluation of the initial `δ`-ring homomorphism `DeltaRingHom.ofInt`. -/
@[simp, grind =]
theorem ofInt_apply {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A] (n : ℤ) :
    ofInt p A n = (n : A) := rfl

/-- Initiality of `(ℤ, δ_ℤ)`: there is a unique `δ`-ring homomorphism `ℤ →δ[p] A`. -/
instance instUniqueFromInt (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] [DeltaRing p A] :
    Unique (ℤ →δ[p] A) where
  default := ofInt p A
  uniq f := by
    ext n
    exact eq_intCast f n

end DeltaRingHom

namespace PDerivation

section Witnesses

variable (p : ℕ) [Fact p.Prime]

/-- Canonical nontrivial `p`-derivation on `ℤ` sending `n` to `(n - n ^ p) / p`. -/
def intPDerivation : PDerivation p (RingHom.id ℤ) :=
  DeltaRing.equivPDerivation p ℤ inferInstance

/-- Function-level characterization of `PDerivation.intPDerivation`. -/
theorem intPDerivation_def :
    intPDerivation p = DeltaRing.equivPDerivation p ℤ inferInstance := rfl

/-- Pointwise evaluation of `PDerivation.intPDerivation` on `n : ℤ`. -/
@[grind =]
theorem intPDerivation_apply (n : ℤ) : intPDerivation p n = (n - n ^ p) / (p : ℤ) := rfl

/-- Uniqueness of the self-`p`-derivation on `ℤ` at any prime `p`. -/
instance instUniqueInt : Unique (PDerivation p (RingHom.id ℤ)) where
  default := intPDerivation p
  uniq D := by
    ext n
    have hn := D.apply_intCast Fact.out n
    rwa [Int.cast_id, Int.cast_id, ← intPDerivation_apply] at hn

/-- `PDerivation.intPDerivation p` is nonzero on `ℤ`: its value at `(p : ℤ)` is nonzero. -/
theorem intPDerivation_apply_p_ne_zero : intPDerivation p (p : ℤ) ≠ 0 :=
  (DeltaRing.delta_int_natCast_p_lt_zero p).ne

/-- Negative witness on the nontrivial ring `ℤ`: the identically zero map `0 : ℤ → ℤ` never
satisfies the `p`-derivation axioms at any prime `p`. -/
theorem not_exists_pDerivation_int_coe_eq_zero :
    ¬ ∃ D : PDerivation p (RingHom.id ℤ), (D : ℤ → ℤ) = 0 := by
  rintro ⟨D, hD⟩
  rw [Subsingleton.elim D (intPDerivation p)] at hD
  exact intPDerivation_apply_p_ne_zero p (congrFun hD (p : ℤ))

/-- Relative mod-`p` Fermat quotient `p`-derivation along `Int.castRingHom (ZMod p)` into the
nontrivial characteristic-`p` ring `ZMod p`. -/
def intToZModPDerivation : PDerivation p ((Int.castRingHom (ZMod p)).comp (RingHom.id ℤ)) :=
  (intPDerivation p).map (Int.castRingHom (ZMod p))

/-- Explicit evaluation of `PDerivation.intToZModPDerivation` on `n : ℤ`. -/
theorem intToZModPDerivation_def (n : ℤ) :
    intToZModPDerivation p n = (((n - n ^ p) / (p : ℤ) : ℤ) : ZMod p) := rfl

/-- Although `(p : ZMod p) = 0`, `PDerivation.intToZModPDerivation p` maps `(p : ℤ)` to `1 ≠ 0`
in the nontrivial ring `ZMod p`. -/
theorem intToZModPDerivation_apply_p :
    Nontrivial (ZMod p) ∧ (p : ZMod p) = 0 ∧ intToZModPDerivation p (p : ℤ) = 1 := by
  have hp : p.Prime := Fact.out
  refine ⟨inferInstance, CharP.cast_eq_zero (ZMod p) p, ?_⟩
  rw [intToZModPDerivation_def, ← Int.cast_natCast p]
  have h := (intPDerivation p).apply_natCast_p hp
  rw [intPDerivation_apply] at h
  have hcast := congrArg (Int.castRingHom (ZMod p)) h
  simpa [CharP.cast_eq_zero (ZMod p) p, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)] using hcast

end Witnesses

end PDerivation
