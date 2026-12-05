module

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Setoid.Basic

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Algebra.Ring.InjSurj
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Rationals and Approximate Rationals

This module develops arbitrary-precision binary floating-point representations (`Dyadic`), their
canonical quotient ring (`DyadicRat`), and the Bauer–Kavkler / Krebbers–Spitters typeclass
interface for approximate rationals (`AppRationals`) supporting directed-precision division and
bit-length compression:

1. **Arbitrary-precision dyadic representations (`Dyadic`)**: integer mantissa–exponent pairs
   `(mant, expo)` representing `mant * 2 ^ expo ∈ ℚ`, together with exact ring operations
   (`zero`, `one`, `ofInt`, `neg`, `add`, `sub`, `mul`), binary exponent shifting (`shiftl`), and
   homomorphism identities into `ℚ`.
2. **Quotient ring of dyadic rationals (`DyadicRat`)**: the quotient `Dyadic / Setoid.ker toRat`
   equipped with its injective embedding into `ℚ`, `CommRing`, `LinearOrder`, and
   `IsStrictOrderedRing` structures, binary shifting `DyadicRat.shiftl`, and density in `ℚ`.
3. **Approximate rationals (`AppDiv`, `AppApprox`, `AppRationals`)**: universe-polymorphic
   typeclasses axiomatizing an ordered commutative ring embedding strictly monotonically and
   densely into `ℚ` with rounding operations `appDiv x y k` and `appApprox x k` accurate within
   `2 ^ k`.
4. **Canonical instances**: exact instances for `ℚ` and precision-truncated instances for
   `DyadicRat` via `Dyadic.approx` and `Dyadic.div`.

## Main declarations

- `FloatingPoint.Dyadic`, `FloatingPoint.Dyadic.toRat`, `FloatingPoint.Dyadic.zero`,
  `FloatingPoint.Dyadic.one`, `FloatingPoint.Dyadic.ofInt`, `FloatingPoint.Dyadic.neg`,
  `FloatingPoint.Dyadic.mul`, `FloatingPoint.Dyadic.add`, `FloatingPoint.Dyadic.sub`,
  `FloatingPoint.Dyadic.shiftl`, `FloatingPoint.Dyadic.le_iff`,
  `FloatingPoint.instDecidableRelLeDyadic`, and their `toRat` homomorphism lemmas.
- `FloatingPoint.DyadicRat`, `FloatingPoint.DyadicRat.mk`, `FloatingPoint.DyadicRat.toRat`,
  `FloatingPoint.DyadicRat.toRat_injective`, `FloatingPoint.DyadicRat.toRatRingHom`,
  `FloatingPoint.DyadicRat.shiftl`, `FloatingPoint.DyadicRat.toRat_shiftl`, and
  `FloatingPoint.DyadicRat.dense`.
- `FloatingPoint.AppDiv`, `FloatingPoint.AppApprox`, `FloatingPoint.AppRationals`,
  `FloatingPoint.AppRationals.toQ_injective`, `FloatingPoint.AppRationals.toQ_le_iff`,
  `FloatingPoint.AppRationals.toQ_lt_iff`.
- `FloatingPoint.Dyadic.approx`, `FloatingPoint.Dyadic.div`,
  `FloatingPoint.Dyadic.abs_toRat_approx_sub_le`, `FloatingPoint.Dyadic.abs_toRat_div_sub_le`,
  and canonical `AppRationals` instances for `ℚ` and `DyadicRat`.
-/

public section

namespace FloatingPoint

/-! ### Arbitrary-precision dyadic representations -/

section DyadicRepresentation

/-- An arbitrary-precision dyadic representation consisting of an integer mantissa `mant` and
a binary exponent `expo`, denoting `mant * 2 ^ expo : ℚ`. -/
@[ext] structure Dyadic where
  /-- Integer mantissa (significand). -/
  mant : ℤ
  /-- Binary exponent. -/
  expo : ℤ

/-- Rational value `mant * 2 ^ expo` denoted by a dyadic representation. -/
@[expose] def Dyadic.toRat (d : Dyadic) : ℚ :=
  (d.mant : ℚ) * (2 : ℚ) ^ d.expo

theorem Dyadic.toRat_def (d : Dyadic) :
    d.toRat = (d.mant : ℚ) * (2 : ℚ) ^ d.expo := rfl

@[simp] theorem Dyadic.toRat_mk (m e : ℤ) :
    (Dyadic.mk m e).toRat = (m : ℚ) * (2 : ℚ) ^ e := rfl

/-- Canonical zero dyadic representation `0 * 2 ^ 0`. -/
@[expose] def Dyadic.zero : Dyadic := ⟨0, 0⟩

theorem Dyadic.zero_def : Dyadic.zero = ⟨0, 0⟩ := rfl

/-- Canonical unit dyadic representation `1 * 2 ^ 0`. -/
@[expose] def Dyadic.one : Dyadic := ⟨1, 0⟩

theorem Dyadic.one_def : Dyadic.one = ⟨1, 0⟩ := rfl

/-- Embed an integer `z` as the dyadic representation `z * 2 ^ 0`. -/
@[expose] def Dyadic.ofInt (z : ℤ) : Dyadic := ⟨z, 0⟩

theorem Dyadic.ofInt_def (z : ℤ) : Dyadic.ofInt z = ⟨z, 0⟩ := rfl

/-- Negation on dyadic representations, negating the mantissa while preserving the exponent. -/
@[expose] def Dyadic.neg (d : Dyadic) : Dyadic := ⟨-d.mant, d.expo⟩

theorem Dyadic.neg_def (d : Dyadic) : d.neg = ⟨-d.mant, d.expo⟩ := rfl

/-- Exact multiplication on dyadic representations. -/
@[expose] def Dyadic.mul (d₁ d₂ : Dyadic) : Dyadic :=
  ⟨d₁.mant * d₂.mant, d₁.expo + d₂.expo⟩

theorem Dyadic.mul_def (d₁ d₂ : Dyadic) :
    d₁.mul d₂ = ⟨d₁.mant * d₂.mant, d₁.expo + d₂.expo⟩ := rfl

/-- Exact addition on dyadic representations by aligning exponents to `min d₁.expo d₂.expo`. -/
@[expose] def Dyadic.add (d₁ d₂ : Dyadic) : Dyadic :=
  if d₁.expo ≤ d₂.expo then
    ⟨d₁.mant + d₂.mant * (2 : ℤ) ^ (d₂.expo - d₁.expo).toNat, d₁.expo⟩
  else
    ⟨d₁.mant * (2 : ℤ) ^ (d₁.expo - d₂.expo).toNat + d₂.mant, d₂.expo⟩

theorem Dyadic.add_def (d₁ d₂ : Dyadic) :
    d₁.add d₂ =
      if d₁.expo ≤ d₂.expo then
        ⟨d₁.mant + d₂.mant * (2 : ℤ) ^ (d₂.expo - d₁.expo).toNat, d₁.expo⟩
      else
        ⟨d₁.mant * (2 : ℤ) ^ (d₁.expo - d₂.expo).toNat + d₂.mant, d₂.expo⟩ := rfl

/-- Exact subtraction on dyadic representations. -/
@[expose] def Dyadic.sub (d₁ d₂ : Dyadic) : Dyadic := d₁.add d₂.neg

theorem Dyadic.sub_def (d₁ d₂ : Dyadic) : d₁.sub d₂ = d₁.add d₂.neg := rfl

/-- Binary exponent shift `d * 2 ^ k` on dyadic representations. -/
@[expose] def Dyadic.shiftl (d : Dyadic) (k : ℤ) : Dyadic :=
  ⟨d.mant, d.expo + k⟩

theorem Dyadic.shiftl_def (d : Dyadic) (k : ℤ) :
    d.shiftl k = ⟨d.mant, d.expo + k⟩ := rfl

instance : Zero Dyadic := ⟨Dyadic.zero⟩

instance : One Dyadic := ⟨Dyadic.one⟩

instance : Neg Dyadic := ⟨Dyadic.neg⟩

instance : Add Dyadic := ⟨Dyadic.add⟩

instance : Sub Dyadic := ⟨Dyadic.sub⟩

instance : Mul Dyadic := ⟨Dyadic.mul⟩

@[simp] theorem Dyadic.toRat_zero : Dyadic.zero.toRat = 0 := by
  simp [Dyadic.zero_def]

@[simp] theorem Dyadic.toRat_zero_inst : (0 : Dyadic).toRat = 0 :=
  Dyadic.toRat_zero

@[simp] theorem Dyadic.toRat_one : Dyadic.one.toRat = 1 := by
  simp [Dyadic.one_def]

@[simp] theorem Dyadic.toRat_one_inst : (1 : Dyadic).toRat = 1 :=
  Dyadic.toRat_one

@[simp] theorem Dyadic.toRat_ofInt (z : ℤ) : (Dyadic.ofInt z).toRat = (z : ℚ) := by
  simp [Dyadic.ofInt_def]

@[simp] theorem Dyadic.toRat_neg (d : Dyadic) : d.neg.toRat = -d.toRat := by
  simp [Dyadic.neg_def, Dyadic.toRat_def, neg_mul]

@[simp] theorem Dyadic.toRat_neg_inst (d : Dyadic) : (-d).toRat = -d.toRat :=
  Dyadic.toRat_neg d

@[simp] theorem Dyadic.toRat_mul (d₁ d₂ : Dyadic) :
    (d₁.mul d₂).toRat = d₁.toRat * d₂.toRat := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  simp only [Dyadic.mul_def, Dyadic.toRat_def, Int.cast_mul, zpow_add₀ h2]
  ring

@[simp] theorem Dyadic.toRat_mul_inst (d₁ d₂ : Dyadic) :
    (d₁ * d₂).toRat = d₁.toRat * d₂.toRat :=
  Dyadic.toRat_mul d₁ d₂

@[simp] theorem Dyadic.toRat_add (d₁ d₂ : Dyadic) :
    (d₁.add d₂).toRat = d₁.toRat + d₂.toRat := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  rw [Dyadic.add_def]
  split_ifs with h
  · have hs : ((d₂.expo - d₁.expo).toNat : ℤ) = d₂.expo - d₁.expo :=
      Int.toNat_of_nonneg (sub_nonneg.mpr h)
    have hp : (2 : ℚ) ^ (d₂.expo - d₁.expo).toNat * (2 : ℚ) ^ d₁.expo = (2 : ℚ) ^ d₂.expo := by
      rw [← zpow_natCast, hs, ← zpow_add₀ h2, sub_add_cancel]
    simp only [Dyadic.toRat_def, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    calc ((d₁.mant : ℚ) + (d₂.mant : ℚ) * (2 : ℚ) ^ (d₂.expo - d₁.expo).toNat) *
          (2 : ℚ) ^ d₁.expo
        = (d₁.mant : ℚ) * (2 : ℚ) ^ d₁.expo +
          (d₂.mant : ℚ) * ((2 : ℚ) ^ (d₂.expo - d₁.expo).toNat * (2 : ℚ) ^ d₁.expo) := by ring
      _ = (d₁.mant : ℚ) * (2 : ℚ) ^ d₁.expo + (d₂.mant : ℚ) * (2 : ℚ) ^ d₂.expo := by rw [hp]
  · have h' : d₂.expo ≤ d₁.expo := le_of_not_ge h
    have hs : ((d₁.expo - d₂.expo).toNat : ℤ) = d₁.expo - d₂.expo :=
      Int.toNat_of_nonneg (sub_nonneg.mpr h')
    have hp : (2 : ℚ) ^ (d₁.expo - d₂.expo).toNat * (2 : ℚ) ^ d₂.expo = (2 : ℚ) ^ d₁.expo := by
      rw [← zpow_natCast, hs, ← zpow_add₀ h2, sub_add_cancel]
    simp only [Dyadic.toRat_def, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    calc ((d₁.mant : ℚ) * (2 : ℚ) ^ (d₁.expo - d₂.expo).toNat + (d₂.mant : ℚ)) *
          (2 : ℚ) ^ d₂.expo
        = (d₁.mant : ℚ) * ((2 : ℚ) ^ (d₁.expo - d₂.expo).toNat * (2 : ℚ) ^ d₂.expo) +
          (d₂.mant : ℚ) * (2 : ℚ) ^ d₂.expo := by ring
      _ = (d₁.mant : ℚ) * (2 : ℚ) ^ d₁.expo + (d₂.mant : ℚ) * (2 : ℚ) ^ d₂.expo := by rw [hp]

@[simp] theorem Dyadic.toRat_add_inst (d₁ d₂ : Dyadic) :
    (d₁ + d₂).toRat = d₁.toRat + d₂.toRat :=
  Dyadic.toRat_add d₁ d₂

@[simp] theorem Dyadic.toRat_sub (d₁ d₂ : Dyadic) :
    (d₁.sub d₂).toRat = d₁.toRat - d₂.toRat := by
  simp [Dyadic.sub_def, sub_eq_add_neg]

@[simp] theorem Dyadic.toRat_sub_inst (d₁ d₂ : Dyadic) :
    (d₁ - d₂).toRat = d₁.toRat - d₂.toRat :=
  Dyadic.toRat_sub d₁ d₂

@[simp] theorem Dyadic.toRat_shiftl (d : Dyadic) (k : ℤ) :
    (d.shiftl k).toRat = d.toRat * (2 : ℚ) ^ k := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  simp only [Dyadic.shiftl_def, Dyadic.toRat_def, zpow_add₀ h2]
  ring

/-- Order comparison on dyadic representations via rational valuation `d₁.toRat ≤ d₂.toRat`. -/
instance : LE Dyadic where
  le d₁ d₂ := d₁.toRat ≤ d₂.toRat

/-- Characterization of `≤` on `Dyadic` representations. -/
theorem Dyadic.le_iff (d₁ d₂ : Dyadic) : d₁ ≤ d₂ ↔ d₁.toRat ≤ d₂.toRat :=
  Iff.rfl

/-- Decidable comparison procedure on `Dyadic` representations. -/
instance instDecidableRelLeDyadic : DecidableRel (· ≤ · : Dyadic → Dyadic → Prop) :=
  fun d₁ d₂ ↦ inferInstanceAs (Decidable (d₁.toRat ≤ d₂.toRat))

end DyadicRepresentation

/-! ### Canonical quotient of dyadic rationals -/

section DyadicQuotient

/-- Canonical quotient type of dyadic rationals, identifying representations with equal rational
values. -/
@[expose] def DyadicRat : Type :=
  Quotient (Setoid.ker Dyadic.toRat)

/-- Project a dyadic representation to its equivalence class in `DyadicRat`. -/
@[expose] def DyadicRat.mk (d : Dyadic) : DyadicRat :=
  Quotient.mk (Setoid.ker Dyadic.toRat) d

/-- Canonical embedding of `DyadicRat` into `ℚ`. -/
@[expose] def DyadicRat.toRat : DyadicRat → ℚ :=
  Quotient.lift Dyadic.toRat fun _ _ h ↦ h

@[simp] theorem DyadicRat.toRat_mk (d : Dyadic) :
    (DyadicRat.mk d).toRat = d.toRat := rfl

/-- `DyadicRat.toRat` is injective. -/
theorem DyadicRat.toRat_injective : Function.Injective DyadicRat.toRat := by
  intro x y h
  refine Quotient.inductionOn₂ x y (fun a b hab ↦ Quotient.sound hab) h

@[simp] theorem DyadicRat.toRat_inj {x y : DyadicRat} :
    x.toRat = y.toRat ↔ x = y :=
  DyadicRat.toRat_injective.eq_iff

/-- Induction principle on `DyadicRat` along `DyadicRat.mk`. -/
theorem DyadicRat.ind {motive : DyadicRat → Prop}
    (h : ∀ d : Dyadic, motive (DyadicRat.mk d)) (x : DyadicRat) : motive x :=
  Quotient.ind h x

instance : Zero DyadicRat := ⟨DyadicRat.mk Dyadic.zero⟩

instance : One DyadicRat := ⟨DyadicRat.mk Dyadic.one⟩

instance : NatCast DyadicRat := ⟨fun n ↦ DyadicRat.mk (Dyadic.ofInt n)⟩

instance : IntCast DyadicRat := ⟨fun z ↦ DyadicRat.mk (Dyadic.ofInt z)⟩

instance : Neg DyadicRat :=
  ⟨Quotient.map Dyadic.neg fun _ _ h ↦ by
    change _ = _
    simp only [Dyadic.toRat_neg]
    exact congrArg Neg.neg h⟩

instance : Add DyadicRat :=
  ⟨Quotient.map₂ Dyadic.add fun _ _ h₁ _ _ h₂ ↦ by
    change _ = _
    simp only [Dyadic.toRat_add]
    exact congrArg₂ HAdd.hAdd h₁ h₂⟩

instance : Sub DyadicRat :=
  ⟨Quotient.map₂ Dyadic.sub fun _ _ h₁ _ _ h₂ ↦ by
    change _ = _
    simp only [Dyadic.toRat_sub]
    exact congrArg₂ HSub.hSub h₁ h₂⟩

instance : Mul DyadicRat :=
  ⟨Quotient.map₂ Dyadic.mul fun _ _ h₁ _ _ h₂ ↦ by
    change _ = _
    simp only [Dyadic.toRat_mul]
    exact congrArg₂ HMul.hMul h₁ h₂⟩

instance : SMul ℕ DyadicRat := ⟨fun n x ↦ (n : DyadicRat) * x⟩

instance : SMul ℤ DyadicRat := ⟨fun z x ↦ (z : DyadicRat) * x⟩

instance : Pow DyadicRat ℕ := ⟨fun x n ↦ npowRec n x⟩

@[simp] theorem DyadicRat.toRat_zero : (0 : DyadicRat).toRat = 0 :=
  Dyadic.toRat_zero

@[simp] theorem DyadicRat.toRat_one : (1 : DyadicRat).toRat = 1 :=
  Dyadic.toRat_one

@[simp] theorem DyadicRat.toRat_natCast (n : ℕ) : (n : DyadicRat).toRat = (n : ℚ) := by
  change (Dyadic.ofInt n).toRat = (n : ℚ)
  simp

@[simp] theorem DyadicRat.toRat_intCast (z : ℤ) : (z : DyadicRat).toRat = (z : ℚ) :=
  Dyadic.toRat_ofInt z

@[simp] theorem DyadicRat.toRat_neg (x : DyadicRat) : (-x).toRat = -x.toRat :=
  Quotient.inductionOn x Dyadic.toRat_neg

@[simp] theorem DyadicRat.toRat_add (x y : DyadicRat) : (x + y).toRat = x.toRat + y.toRat :=
  Quotient.inductionOn₂ x y Dyadic.toRat_add

@[simp] theorem DyadicRat.toRat_sub (x y : DyadicRat) : (x - y).toRat = x.toRat - y.toRat :=
  Quotient.inductionOn₂ x y Dyadic.toRat_sub

@[simp] theorem DyadicRat.toRat_mul (x y : DyadicRat) : (x * y).toRat = x.toRat * y.toRat :=
  Quotient.inductionOn₂ x y Dyadic.toRat_mul

instance : CommRing DyadicRat :=
  DyadicRat.toRat_injective.commRing DyadicRat.toRat
    DyadicRat.toRat_zero DyadicRat.toRat_one
    DyadicRat.toRat_add DyadicRat.toRat_mul
    DyadicRat.toRat_neg DyadicRat.toRat_sub
    (fun (n : ℕ) (x : DyadicRat) ↦ by
      change ((n : DyadicRat) * x).toRat = n • x.toRat
      simp [nsmul_eq_mul])
    (fun (z : ℤ) (x : DyadicRat) ↦ by
      change ((z : DyadicRat) * x).toRat = z • x.toRat
      simp [zsmul_eq_mul])
    (fun x ↦ Nat.rec (by rw [pow_zero]; exact DyadicRat.toRat_one) fun n ih ↦ by
      change ((x ^ n) * x).toRat = x.toRat ^ (n + 1)
      rw [DyadicRat.toRat_mul, ih, pow_succ])
    DyadicRat.toRat_natCast DyadicRat.toRat_intCast

instance : LinearOrder DyadicRat :=
  LinearOrder.lift' DyadicRat.toRat DyadicRat.toRat_injective

instance : IsStrictOrderedRing DyadicRat :=
  Function.Injective.isStrictOrderedRing DyadicRat.toRat
    DyadicRat.toRat_zero DyadicRat.toRat_one
    DyadicRat.toRat_add DyadicRat.toRat_mul
    Iff.rfl Iff.rfl

/-- Canonical ring homomorphism from `DyadicRat` into `ℚ`. -/
@[expose] def DyadicRat.toRatRingHom : DyadicRat →+* ℚ where
  toFun := DyadicRat.toRat
  map_one' := DyadicRat.toRat_one
  map_mul' := DyadicRat.toRat_mul
  map_zero' := DyadicRat.toRat_zero
  map_add' := DyadicRat.toRat_add

@[simp] theorem DyadicRat.toRatRingHom_apply (x : DyadicRat) :
    DyadicRat.toRatRingHom x = x.toRat := rfl

@[simp] theorem DyadicRat.toRat_le_iff {x y : DyadicRat} :
    x.toRat ≤ y.toRat ↔ x ≤ y := Iff.rfl

@[simp] theorem DyadicRat.toRat_lt_iff {x y : DyadicRat} :
    x.toRat < y.toRat ↔ x < y := Iff.rfl

/-- `DyadicRat.toRat` is strictly monotone. -/
theorem DyadicRat.toRat_strictMono : StrictMono DyadicRat.toRat :=
  fun _ _ h ↦ h

/-- Binary exponent shift `x * 2 ^ k` on `DyadicRat`. -/
@[expose] def DyadicRat.shiftl (x : DyadicRat) (k : ℤ) : DyadicRat :=
  Quotient.map (fun d ↦ d.shiftl k)
    (fun _ _ h ↦ by
      change _ = _
      simp only [Dyadic.toRat_shiftl]
      exact congrArg (· * (2 : ℚ) ^ k) h) x

@[simp] theorem DyadicRat.shiftl_mk (d : Dyadic) (k : ℤ) :
    (DyadicRat.mk d).shiftl k = DyadicRat.mk (d.shiftl k) := rfl

@[simp] theorem DyadicRat.toRat_shiftl (x : DyadicRat) (k : ℤ) :
    (x.shiftl k).toRat = x.toRat * (2 : ℚ) ^ k :=
  Quotient.inductionOn x fun d ↦ Dyadic.toRat_shiftl d k

private lemma abs_floor_mul_zpow_sub_le (r : ℚ) (k : ℤ) :
    |(⌊r * (2 : ℚ) ^ (-k)⌋ : ℚ) * (2 : ℚ) ^ k - r| ≤ (2 : ℚ) ^ k := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hk_pos : (0 : ℚ) < (2 : ℚ) ^ k := zpow_pos (by norm_num) k
  have h_inv : (2 : ℚ) ^ (-k) * (2 : ℚ) ^ k = 1 := by
    rw [← zpow_add₀ h2, neg_add_cancel, zpow_zero]
  have h_lo : (⌊r * (2 : ℚ) ^ (-k)⌋ : ℚ) ≤ r * (2 : ℚ) ^ (-k) := Int.floor_le _
  have h_hi : r * (2 : ℚ) ^ (-k) < (⌊r * (2 : ℚ) ^ (-k)⌋ : ℚ) + 1 := Int.lt_floor_add_one _
  have h_mul_lo : (⌊r * (2 : ℚ) ^ (-k)⌋ : ℚ) * (2 : ℚ) ^ k ≤ r := by
    calc (⌊r * (2 : ℚ) ^ (-k)⌋ : ℚ) * (2 : ℚ) ^ k
        ≤ (r * (2 : ℚ) ^ (-k)) * (2 : ℚ) ^ k :=
          mul_le_mul_of_nonneg_right h_lo (le_of_lt hk_pos)
      _ = r * ((2 : ℚ) ^ (-k) * (2 : ℚ) ^ k) := by ring
      _ = r := by rw [h_inv, mul_one]
  have h_mul_hi : r < (⌊r * (2 : ℚ) ^ (-k)⌋ : ℚ) * (2 : ℚ) ^ k + (2 : ℚ) ^ k := by
    calc r = r * ((2 : ℚ) ^ (-k) * (2 : ℚ) ^ k) := by rw [h_inv, mul_one]
      _ = (r * (2 : ℚ) ^ (-k)) * (2 : ℚ) ^ k := by ring
      _ < ((⌊r * (2 : ℚ) ^ (-k)⌋ : ℚ) + 1) * (2 : ℚ) ^ k :=
          mul_lt_mul_of_pos_right h_hi hk_pos
      _ = (⌊r * (2 : ℚ) ^ (-k)⌋ : ℚ) * (2 : ℚ) ^ k + (2 : ℚ) ^ k := by ring
  rw [abs_le]
  constructor <;> linarith

/-- Dyadic rationals are dense in `ℚ`: for every `q : ℚ` and `ε > 0`, there exists
`d : DyadicRat` with `|d.toRat - q| ≤ ε`. -/
theorem DyadicRat.dense (q ε : ℚ) (hε : 0 < ε) :
    ∃ d : DyadicRat, |d.toRat - q| ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
  have hn_lt_pow : (n : ℚ) < (2 : ℚ) ^ (n : ℤ) := by
    rw [zpow_natCast]
    exact_mod_cast Nat.lt_two_pow_self (n := n)
  have h_inv_lt : ε⁻¹ < (2 : ℚ) ^ (n : ℤ) := lt_trans hn hn_lt_pow
  have h_pow_le : (2 : ℚ) ^ (-(n : ℤ)) ≤ ε := by
    rw [zpow_neg]
    have h_pos : (0 : ℚ) < ε⁻¹ := inv_pos.mpr hε
    have h_le := inv_anti₀ h_pos (le_of_lt h_inv_lt)
    rwa [inv_inv] at h_le
  let k : ℤ := -(n : ℤ)
  let d : DyadicRat := DyadicRat.mk ⟨⌊q * (2 : ℚ) ^ (-k)⌋, k⟩
  refine ⟨d, ?_⟩
  have h_bound := abs_floor_mul_zpow_sub_le q k
  have hd : d.toRat = (⌊q * (2 : ℚ) ^ (-k)⌋ : ℚ) * (2 : ℚ) ^ k := rfl
  rw [hd]
  exact le_trans h_bound h_pow_le

end DyadicQuotient

/-! ### Approximate rationals typeclass interface -/

section ApproximateRationals

universe u

/-- Directed-precision approximate division `appDiv x y k`, approximating `x / y` to within
`2 ^ k`. -/
class AppDiv (AQ : Type u) where
  /-- Approximate division of `x` by `y` at binary error tolerance `2 ^ k`. -/
  appDiv : AQ → AQ → ℤ → AQ

/-- Directed-precision compression `appApprox x k`, approximating `x` to within `2 ^ k`. -/
class AppApprox (AQ : Type u) where
  /-- Compress `x` to an element within binary error tolerance `2 ^ k`. -/
  appApprox : AQ → ℤ → AQ

/-- Bauer–Kavkler / Krebbers–Spitters typeclass of approximate rationals: an ordered commutative
ring embedding strictly monotonically and densely into `ℚ`, equipped with division and compression
accurate to within `2 ^ k`. -/
class AppRationals (AQ : Type u) [CommRing AQ] [LinearOrder AQ] [IsStrictOrderedRing AQ]
    [AppDiv AQ] [AppApprox AQ] where
  /-- Exact embedding into `ℚ` as a ring homomorphism. -/
  toQ : AQ →+* ℚ
  /-- `toQ` preserves strict order. -/
  toQ_strictMono : StrictMono toQ
  /-- The image of `AQ` is dense in `ℚ`. -/
  aq_dense : ∀ (q : ℚ) (ε : ℚ), 0 < ε → ∃ x : AQ, |toQ x - q| ≤ ε
  /-- `AppDiv.appDiv x y k` approximates `x / y` within `2 ^ k`. -/
  aq_div : ∀ (x y : AQ) (k : ℤ),
    |toQ (AppDiv.appDiv x y k) - toQ x / toQ y| ≤ (2 : ℚ) ^ k
  /-- `AppApprox.appApprox x k` approximates `x` within `2 ^ k`. -/
  aq_compress : ∀ (x : AQ) (k : ℤ),
    |toQ (AppApprox.appApprox x k) - toQ x| ≤ (2 : ℚ) ^ k

theorem AppRationals.toQ_injective (AQ : Type u) [CommRing AQ] [LinearOrder AQ]
    [IsStrictOrderedRing AQ] [AppDiv AQ] [AppApprox AQ] [AppRationals AQ] :
    Function.Injective (AppRationals.toQ (AQ := AQ)) :=
  AppRationals.toQ_strictMono.injective

theorem AppRationals.toQ_le_iff {AQ : Type u} [CommRing AQ] [LinearOrder AQ]
    [IsStrictOrderedRing AQ] [AppDiv AQ] [AppApprox AQ] [AppRationals AQ] {x y : AQ} :
    AppRationals.toQ x ≤ AppRationals.toQ y ↔ x ≤ y :=
  AppRationals.toQ_strictMono.le_iff_le

theorem AppRationals.toQ_lt_iff {AQ : Type u} [CommRing AQ] [LinearOrder AQ]
    [IsStrictOrderedRing AQ] [AppDiv AQ] [AppApprox AQ] [AppRationals AQ] {x y : AQ} :
    AppRationals.toQ x < AppRationals.toQ y ↔ x < y :=
  AppRationals.toQ_strictMono.lt_iff_lt

end ApproximateRationals

/-! ### Canonical `AppRationals` instances on `ℚ` and `DyadicRat` -/

section Instances

instance : AppDiv ℚ where
  appDiv x y _ := x / y

instance : AppApprox ℚ where
  appApprox x _ := x

@[simp] theorem Rat.appDiv_eq (x y : ℚ) (k : ℤ) :
    AppDiv.appDiv x y k = x / y := rfl

@[simp] theorem Rat.appApprox_eq (x : ℚ) (k : ℤ) :
    AppApprox.appApprox x k = x := rfl

instance : AppRationals ℚ where
  toQ := RingHom.id ℚ
  toQ_strictMono := strictMono_id
  aq_dense q ε hε := ⟨q, by simp [le_of_lt hε]⟩
  aq_div x y k := by
    simp only [RingHom.id_apply, Rat.appDiv_eq, sub_self, abs_zero]
    exact zpow_nonneg (by norm_num) k
  aq_compress x k := by
    simp only [RingHom.id_apply, Rat.appApprox_eq, sub_self, abs_zero]
    exact zpow_nonneg (by norm_num) k

@[simp] theorem Rat.toQ_eq : AppRationals.toQ (AQ := ℚ) = RingHom.id ℚ := rfl

/-- Compress a dyadic representation `d` to binary exponent at least `k` by arithmetic right
shift when `d.expo < k`. -/
@[expose] def Dyadic.approx (d : Dyadic) (k : ℤ) : Dyadic :=
  if k ≤ d.expo then d else ⟨d.mant / (2 : ℤ) ^ (k - d.expo).toNat, k⟩

theorem Dyadic.approx_def (d : Dyadic) (k : ℤ) :
    d.approx k = if k ≤ d.expo then d else ⟨d.mant / (2 : ℤ) ^ (k - d.expo).toNat, k⟩ := rfl

/-- For every `d : Dyadic` and `k : ℤ`, `(d.approx k).toRat` equals
`⌊d.toRat * 2 ^ (-k)⌋ * 2 ^ k`. -/
theorem Dyadic.toRat_approx (d : Dyadic) (k : ℤ) :
    (d.approx k).toRat = (⌊d.toRat * (2 : ℚ) ^ (-k)⌋ : ℚ) * (2 : ℚ) ^ k := by
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have h_inv : (2 : ℚ) ^ (-k) * (2 : ℚ) ^ k = 1 := by
    rw [← zpow_add₀ h2, neg_add_cancel, zpow_zero]
  by_cases hk : k ≤ d.expo
  · rw [Dyadic.approx_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]
    set s : ℕ := (d.expo - k).toNat
    have hs : (s : ℤ) = d.expo - k := Int.toNat_of_nonneg (sub_nonneg.mpr hk)
    have h_int : d.toRat * (2 : ℚ) ^ (-k) = ((d.mant * (2 : ℤ) ^ s : ℤ) : ℚ) := by
      rw [Dyadic.toRat_def, mul_assoc, ← zpow_add₀ h2, ← sub_eq_add_neg, ← hs, zpow_natCast]
      push_cast
      ring
    rw [h_int, Int.floor_intCast, ← h_int, mul_assoc, h_inv, mul_one]
  · rw [Dyadic.approx_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hk), Dyadic.toRat_mk]
    have hk' : d.expo < k := lt_of_not_ge hk
    set s : ℕ := (k - d.expo).toNat
    have hs : (s : ℤ) = k - d.expo := Int.toNat_of_nonneg (sub_nonneg.mpr (le_of_lt hk'))
    have h_quot : (d.mant : ℚ) / ((2 ^ s : ℕ) : ℚ) = d.toRat * (2 : ℚ) ^ (-k) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, hs, Dyadic.toRat_def, div_eq_mul_inv,
        ← zpow_neg, neg_sub]
      calc (d.mant : ℚ) * (2 : ℚ) ^ (d.expo - k)
          = (d.mant : ℚ) * ((2 : ℚ) ^ d.expo * (2 : ℚ) ^ (-k)) := by
              rw [← zpow_add₀ h2, sub_eq_add_neg]
        _ = ((d.mant : ℚ) * (2 : ℚ) ^ d.expo) * (2 : ℚ) ^ (-k) := by ring
    have h_floor : ⌊d.toRat * (2 : ℚ) ^ (-k)⌋ = d.mant / (2 : ℤ) ^ s := by
      rw [← h_quot, Rat.floor_intCast_div_natCast, Nat.cast_pow, Nat.cast_ofNat]
    rw [h_floor]

/-- `Dyadic.approx d k` approximates `d` to within `2 ^ k`. -/
theorem Dyadic.abs_toRat_approx_sub_le (d : Dyadic) (k : ℤ) :
    |(d.approx k).toRat - d.toRat| ≤ (2 : ℚ) ^ k := by
  rw [Dyadic.toRat_approx]
  exact abs_floor_mul_zpow_sub_le d.toRat k

/-- Directed-precision dyadic division approximating `d₁ / d₂` within `2 ^ k` via floor at
exponent `k`. -/
@[expose] def Dyadic.div (d₁ d₂ : Dyadic) (k : ℤ) : Dyadic :=
  ⟨⌊(d₁.toRat / d₂.toRat) * (2 : ℚ) ^ (-k)⌋, k⟩

theorem Dyadic.div_def (d₁ d₂ : Dyadic) (k : ℤ) :
    d₁.div d₂ k = ⟨⌊(d₁.toRat / d₂.toRat) * (2 : ℚ) ^ (-k)⌋, k⟩ := rfl

@[simp] theorem Dyadic.toRat_div (d₁ d₂ : Dyadic) (k : ℤ) :
    (d₁.div d₂ k).toRat = (⌊(d₁.toRat / d₂.toRat) * (2 : ℚ) ^ (-k)⌋ : ℚ) * (2 : ℚ) ^ k := rfl

/-- `Dyadic.div d₁ d₂ k` approximates `d₁ / d₂` to within `2 ^ k`. -/
theorem Dyadic.abs_toRat_div_sub_le (d₁ d₂ : Dyadic) (k : ℤ) :
    |(d₁.div d₂ k).toRat - d₁.toRat / d₂.toRat| ≤ (2 : ℚ) ^ k :=
  abs_floor_mul_zpow_sub_le (d₁.toRat / d₂.toRat) k

instance : AppApprox DyadicRat where
  appApprox x k :=
    Quotient.map (fun d ↦ d.approx k)
      (fun _ _ h ↦ by
        change (Dyadic.approx _ k).toRat = (Dyadic.approx _ k).toRat
        simp only [Dyadic.toRat_approx]
        exact congrArg (fun r ↦ (⌊r * (2 : ℚ) ^ (-k)⌋ : ℚ) * (2 : ℚ) ^ k) h) x

instance : AppDiv DyadicRat where
  appDiv x y k :=
    Quotient.map₂ (fun d₁ d₂ ↦ d₁.div d₂ k)
      (fun _ _ h₁ _ _ h₂ ↦ by
        change (Dyadic.div _ _ k).toRat = (Dyadic.div _ _ k).toRat
        simp only [Dyadic.toRat_div]
        exact congrArg (fun r ↦ (⌊r * (2 : ℚ) ^ (-k)⌋ : ℚ) * (2 : ℚ) ^ k)
          (congrArg₂ HDiv.hDiv h₁ h₂)) x y

@[simp] theorem DyadicRat.appApprox_mk (d : Dyadic) (k : ℤ) :
    AppApprox.appApprox (DyadicRat.mk d) k = DyadicRat.mk (d.approx k) := rfl

@[simp] theorem DyadicRat.appDiv_mk (d₁ d₂ : Dyadic) (k : ℤ) :
    AppDiv.appDiv (DyadicRat.mk d₁) (DyadicRat.mk d₂) k = DyadicRat.mk (d₁.div d₂ k) := rfl

instance : AppRationals DyadicRat where
  toQ := DyadicRat.toRatRingHom
  toQ_strictMono := DyadicRat.toRat_strictMono
  aq_dense := DyadicRat.dense
  aq_div x y k := Quotient.inductionOn₂ x y fun d₁ d₂ ↦ d₁.abs_toRat_div_sub_le d₂ k
  aq_compress x k := Quotient.inductionOn x fun d ↦ d.abs_toRat_approx_sub_le k

@[simp] theorem DyadicRat.toQ_eq :
    AppRationals.toQ (AQ := DyadicRat) = DyadicRat.toRatRingHom := rfl

end Instances

end FloatingPoint
