module

public import PaperLib.NumberTheory.Padics.MoritaGamma
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import TauCeti.NumberTheory.MulChar.Basic
public import TauCeti.NumberTheory.Padics.PadicIntegers
public import TauCeti.NumberTheory.Padics.RatCast
public import TauCeti.NumberTheory.Padics.RingHoms
public import TauCeti.RingTheory.Henselian.Basic
public import TauCeti.RingTheory.Henselian.Teichmuller

import Mathlib.Algebra.Order.Floor.BigOperators
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# Teichmüller Multiplicative Characters, Hermite's Identity, and Morita's Multiplication Formula

Teichmüller unit lifts and multiplicative characters on `ZMod p`, cyclic enumeration of
`MulChar (ZMod p) R` over integral domains containing `ℤ_[p]`, canonical embedding
`PaperLib.PadicInt.GrossKoblitz.ofRat` of `p`-integral rationals into `ℤ_[p]`, Hermite's floor and
fractional-part sum identities on `ℚ`, and the Gauss--Morita multiplication formula for
`PadicInt.moritaGamma` at rational arguments with denominator `p - 1` together with its modulo-`1`
shifts and sextic/cubic ratio for `p > 3`.

## Main declarations

* `PaperLib.PadicInt.teichmullerUnits`, `PaperLib.PadicInt.teichmullerMulChar`: Henselian
  Teichmüller lift `(ZMod p)ˣ →* ℤ_[p]ˣ` and character `MulChar (ZMod p) ℤ_[p]`, with reduction,
  torsion, parity, quadratic-character bridge, and cyclic enumeration of `MulChar (ZMod p) R`.
* `PaperLib.PadicInt.GrossKoblitz.ofRat`: canonical embedding of `p`-integral rationals
  `{q : ℚ | ¬ p ∣ q.den}` into `ℤ_[p]`, with denominator preservation under ring operations,
  `Int.fract`, and coprime division.
* `PaperLib.Rat.sum_floor_add_div`, `PaperLib.Rat.sum_fract_add_div`: Hermite's floor and
  fractional-part sums on `ℚ`.
* `PaperLib.PadicInt.prod_moritaGamma_div_sub_one`,
  `PaperLib.PadicInt.moritaGamma_fract_mul_div_sub_one`,
  `PaperLib.PadicInt.moritaGamma_fract_neg_mul_div_sub_one`,
  `PaperLib.PadicInt.moritaGamma_sixth_mul_five_sixths_eq`: Gauss--Morita multiplication formula,
  modulo-`1` shifts, and sextic/cubic identity for `p > 3`.
-/

public section

/-! ### 1. Teichmüller Unit Lift and Multiplicative Character API -/

namespace PaperLib.PadicInt

open _root_.PadicInt

section Teichmuller

variable (p : ℕ) [hp : Fact p.Prime]

/-- The Henselian Teichmüller unit lift `(ZMod p)ˣ →* ℤ_[p]ˣ`, sending each nonzero residue class
modulo `p` to the unique `(p - 1)`-st root of unity in `ℤ_[p]ˣ` reducing to it modulo `p`. -/
noncomputable def teichmullerUnits : (ZMod p)ˣ →* ℤ_[p]ˣ :=
  (TauCeti.teichmuller ℤ_[p]).comp (Units.mapEquiv residueField.symm.toMulEquiv).toMonoidHom

/-- Definitional unfolding of `PadicInt.teichmullerUnits`. -/
theorem teichmullerUnits_def : teichmullerUnits p =
    (TauCeti.teichmuller ℤ_[p]).comp (Units.mapEquiv residueField.symm.toMulEquiv).toMonoidHom := by
  rfl

/-- `PadicInt.teichmullerUnits p` is injective. -/
theorem teichmullerUnits_injective : Function.Injective (teichmullerUnits p) :=
  (TauCeti.teichmuller_injective ℤ_[p]).comp (Units.mapEquiv residueField.symm.toMulEquiv).injective

variable {p}

@[simp, grind =] theorem toZMod_teichmullerUnits (u : (ZMod p)ˣ) :
    ((teichmullerUnits p u : ℤ_[p]ˣ) : ℤ_[p]).toZMod = (u : ZMod p) := by
  have h := RingHom.congr_fun (toZMod_eq_residueField_comp_residue (p := p))
    ((teichmullerUnits p u : ℤ_[p]ˣ) : ℤ_[p])
  simpa [teichmullerUnits_def] using h

@[simp, grind =] theorem teichmullerUnits_pow_sub_one (u : (ZMod p)ˣ) :
    teichmullerUnits p u ^ (p - 1) = 1 := by
  rw [teichmullerUnits_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have h := TauCeti.teichmuller_pow_card_sub_one ℤ_[p]
    (Units.mapEquiv residueField.symm.toMulEquiv u)
  rwa [card_residueField p] at h

theorem teichmullerUnits_eq_iff {x : (ZMod p)ˣ} {u : ℤ_[p]ˣ} :
    teichmullerUnits p x = u ↔ u ^ (p - 1) = 1 ∧ (u : ℤ_[p]).toZMod = (x : ZMod p) := by
  rw [teichmullerUnits_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TauCeti.teichmuller_eq_iff, card_residueField p]
  refine and_congr_right' ?_
  have h := RingHom.congr_fun (toZMod_eq_residueField_comp_residue (p := p)) (u : ℤ_[p])
  rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at h
  exact ⟨fun hr ↦ by rw [h, hr]; simp, fun ht ↦ residueField.injective (by rw [← h, ht]; simp)⟩

@[simp] theorem teichmullerUnits_two (x : (ZMod 2)ˣ) : teichmullerUnits 2 x = 1 := by
  rw [Subsingleton.elim x 1, map_one]

@[simp] theorem teichmullerUnits_neg_one (hp2 : p ≠ 2) : teichmullerUnits p (-1) = -1 :=
  teichmullerUnits_eq_iff.mpr
    ⟨(Nat.Odd.sub_odd (hp.out.odd_of_ne_two hp2) odd_one).neg_one_pow, by simp⟩

variable (p) in
/-- The Teichmüller multiplicative character `ω_p : MulChar (ZMod p) ℤ_[p]`, extending
`PadicInt.teichmullerUnits p` by zero at `0`. -/
noncomputable def teichmullerMulChar : MulChar (ZMod p) ℤ_[p] :=
  MulChar.ofUnitHom (teichmullerUnits p)

variable (p) in
/-- Definitional unfolding of `PadicInt.teichmullerMulChar`. -/
theorem teichmullerMulChar_def : teichmullerMulChar p = MulChar.ofUnitHom (teichmullerUnits p) := by
  rfl

@[simp, grind =] theorem teichmullerMulChar_zero : teichmullerMulChar p 0 = 0 := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩; exact (teichmullerMulChar p).map_zero

@[simp, grind =] theorem teichmullerMulChar_coe_unit (u : (ZMod p)ˣ) :
    teichmullerMulChar p (u : ZMod p) = ((teichmullerUnits p u : ℤ_[p]ˣ) : ℤ_[p]) := by
  rw [teichmullerMulChar_def, MulChar.ofUnitHom_coe]

/-- On any nonzero `x : ZMod p`, `teichmullerMulChar p x` lifts via `Units.mk0 x hx`. -/
theorem teichmullerMulChar_of_ne_zero {x : ZMod p} (hx : x ≠ 0) :
    teichmullerMulChar p x = ((teichmullerUnits p (Units.mk0 x hx) : ℤ_[p]ˣ) : ℤ_[p]) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  conv_lhs => rw [← Units.val_mk0 hx]
  exact teichmullerMulChar_coe_unit (Units.mk0 x hx)

/-- Reducing `teichmullerMulChar p x` modulo `p` recovers `x` for all `x : ZMod p`. -/
@[simp, grind =] theorem toZMod_teichmullerMulChar (x : ZMod p) :
    (teichmullerMulChar p x).toZMod = x := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  by_cases hx : x = 0
  · subst hx; simp
  · rw [teichmullerMulChar_of_ne_zero hx, toZMod_teichmullerUnits, Units.val_mk0]

/-- On any nonzero residue `x : ZMod p`, `teichmullerMulChar p x ^ (p - 1) = 1`. -/
theorem teichmullerMulChar_pow_sub_one {x : ZMod p} (hx : x ≠ 0) :
    teichmullerMulChar p x ^ (p - 1) = 1 := by
  rw [teichmullerMulChar_of_ne_zero hx, ← Units.val_pow_eq_pow_val,
    teichmullerUnits_pow_sub_one, Units.val_one]

/-- Every value of `teichmullerMulChar p` equals its own `p`-th power in `ℤ_[p]`. -/
theorem teichmullerMulChar_pow_prime (x : ZMod p) :
    teichmullerMulChar p x ^ p = teichmullerMulChar p x := by
  by_cases hx : x = 0
  · subst hx; rw [teichmullerMulChar_zero, zero_pow hp.out.ne_zero]
  · calc teichmullerMulChar p x ^ p
        = teichmullerMulChar p x ^ (p - 1 + 1) := by rw [Nat.sub_add_cancel hp.out.one_lt.le]
      _ = teichmullerMulChar p x := by rw [pow_succ, teichmullerMulChar_pow_sub_one hx, one_mul]

/-- For an odd prime `p ≠ 2`, `teichmullerMulChar p (-1) = -1`. -/
theorem teichmullerMulChar_neg_one (hp2 : p ≠ 2) : teichmullerMulChar p (-1) = -1 := by
  rw [show (-1 : ZMod p) = ((-1 : (ZMod p)ˣ) : ZMod p) by simp,
    teichmullerMulChar_coe_unit, teichmullerUnits_neg_one hp2, Units.val_neg, Units.val_one]

/-- **Quadratic character bridge**: for an odd prime `p ≠ 2` and every `x : ZMod p`,
`(teichmullerMulChar p ^ ((p - 1) / 2)) x = (quadraticChar (ZMod p) x : ℤ_[p])`. -/
theorem teichmullerMulChar_pow_half (hp2 : p ≠ 2) (x : ZMod p) :
    (teichmullerMulChar p ^ ((p - 1) / 2)) x = (quadraticChar (ZMod p) x : ℤ_[p]) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hgt2 : 2 < p := lt_of_le_of_ne hp.out.two_le (Ne.symm hp2)
  have hhalf_pos : 0 < (p - 1) / 2 := by omega
  by_cases hx : x = 0
  · subst hx; rw [MulChar.pow_apply' _ hhalf_pos.ne', teichmullerMulChar_zero,
      zero_pow hhalf_pos.ne', quadraticChar_zero, Int.cast_zero]
  · rw [MulChar.pow_apply' _ hhalf_pos.ne']
    set z : ℤ_[p] := teichmullerMulChar p x ^ ((p - 1) / 2)
    have hmul2 : (p - 1) / 2 * 2 = p - 1 :=
      Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.Odd.sub_odd (hp.out.odd_of_ne_two hp2) odd_one))
    have hz_sq : z ^ 2 = 1 := by rw [← pow_mul, hmul2, teichmullerMulChar_pow_sub_one hx]
    have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
    have hz_mod : z.toZMod = (quadraticChar (ZMod p) x : ℤ_[p]).toZMod := by
      rw [map_pow, toZMod_teichmullerMulChar, map_intCast,
        quadraticChar_eq_pow_of_char_ne_two' hchar x, ZMod.card p,
        show p / 2 = (p - 1) / 2 by omega]
    have hne : (1 : ZMod p) ≠ (-1 : ZMod p) := (Ring.neg_one_ne_one_of_char_ne_two hchar).symm
    rcases sq_eq_one_iff.mp hz_sq with hz1 | hz1 <;>
      rcases quadraticChar_dichotomy hx with hq1 | hq1
    · rw [hz1, hq1, Int.cast_one]
    · rw [hz1, hq1, Int.cast_neg, Int.cast_one, map_one, map_neg, map_one] at hz_mod
      exact (hne hz_mod).elim
    · rw [hz1, hq1, Int.cast_one, map_neg, map_one] at hz_mod; exact (hne hz_mod.symm).elim
    · rw [hz1, hq1, Int.cast_neg, Int.cast_one]

variable (p) in
/-- `teichmullerMulChar p` has exact multiplicative order `p - 1` in `MulChar (ZMod p) ℤ_[p]`. -/
theorem orderOf_teichmullerMulChar : orderOf (teichmullerMulChar p) = p - 1 := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hpow : teichmullerMulChar p ^ (p - 1) = 1 := by
    ext u; rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, teichmullerMulChar_coe_unit,
      ← Units.val_pow_eq_pow_val, teichmullerUnits_pow_sub_one, Units.val_one]
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out] at hg
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow) ?_
  rw [← hg, orderOf_dvd_iff_pow_eq_one]
  have heval := MulChar.ext_iff.mp (pow_orderOf_eq_one (teichmullerMulChar p)) g
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, teichmullerMulChar_coe_unit,
    ← Units.val_pow_eq_pow_val, ← map_pow] at heval
  exact teichmullerUnits_injective p (Units.ext (by simpa using heval))

/-- Over any integral domain `R` admitting an injective ring homomorphism `ι : ℤ_[p] →+* R`, the
powers `j ↦ ((teichmullerMulChar p).ringHomComp ι) ^ (j : ℕ)` (`j : Fin (p - 1)`) biject onto
`MulChar (ZMod p) R`. -/
theorem bijective_teichmullerMulChar_pow {R : Type*} [CommRing R] [IsDomain R]
    {ι : ℤ_[p] →+* R} (hι : Function.Injective ι) :
    Function.Bijective
      (fun j : Fin (p - 1) ↦ ((teichmullerMulChar p).ringHomComp ι) ^ (j : ℕ)) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have : NeZero (Fintype.card (ZMod p)ˣ) := ⟨by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    exact Nat.sub_ne_zero_of_lt hp.out.one_lt⟩
  let e := MulChar.equiv_rootsOfUnity (ZMod p) R
  let _ : Finite (MulChar (ZMod p) R) := Finite.of_equiv _ e.symm.toEquiv
  let _ : Fintype (MulChar (ZMod p) R) := Fintype.ofFinite _
  set ω : MulChar (ZMod p) R := (teichmullerMulChar p).ringHomComp ι
  have hord : orderOf ω = p - 1 := by
    rw [MulChar.orderOf_ringHomComp hι, orderOf_teichmullerMulChar]
  have hinj : Function.Injective (fun j : Fin (p - 1) ↦ ω ^ (j : ℕ)) := fun i j hij ↦ by
    ext
    have key : ∀ {a b : ℕ}, a ≤ b → b < p - 1 → ω ^ a = ω ^ b → a = b := fun {a b} hab hblt heq ↦ by
      have h1 : ω ^ (b - a) = 1 := mul_right_cancel (b := ω ^ a)
        (by rw [← pow_add, Nat.sub_add_cancel hab, one_mul, heq])
      have h0 := Nat.eq_zero_of_dvd_of_lt (hord ▸ orderOf_dvd_of_pow_eq_one h1) (by omega)
      omega
    rcases le_total i.1 j.1 with hle | hle
    · exact key hle j.2 hij
    · exact (key hle i.2 hij.symm).symm
  have hle1 : p - 1 ≤ Fintype.card (MulChar (ZMod p) R) := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
  have hle2 : Fintype.card (MulChar (ZMod p) R) ≤ p - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e.toEquiv]
    exact (card_rootsOfUnity R (Fintype.card (ZMod p)ˣ)).trans_eq
      (by rw [ZMod.card_units_eq_totient, Nat.totient_prime hp.out])
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin]; omega⟩

/-- Over any integral domain `R` admitting an injective ring homomorphism `ι : ℤ_[p] →+* R`, the
inverse powers `j ↦ ((teichmullerMulChar p).ringHomComp ι)⁻¹ ^ (j : ℕ)` (`j : Fin (p - 1)`) biject
onto `MulChar (ZMod p) R`. -/
theorem bijective_teichmullerMulChar_inv_pow {R : Type*} [CommRing R] [IsDomain R]
    {ι : ℤ_[p] →+* R} (hι : Function.Injective ι) :
    Function.Bijective
      (fun j : Fin (p - 1) ↦ ((teichmullerMulChar p).ringHomComp ι)⁻¹ ^ (j : ℕ)) := by
  have hcomp : (fun j : Fin (p - 1) ↦ ((teichmullerMulChar p).ringHomComp ι)⁻¹ ^ (j : ℕ)) =
      (Equiv.inv (MulChar (ZMod p) R)) ∘
        (fun j : Fin (p - 1) ↦ ((teichmullerMulChar p).ringHomComp ι) ^ (j : ℕ)) := by
    ext j : 1; simp [inv_pow]
  exact hcomp ▸ (Equiv.inv _).bijective.comp (bijective_teichmullerMulChar_pow hι)

/-- Reindexing a sum over `MulChar (ZMod p) R` as a sum over `Finset.range (p - 1)` along powers of
`(teichmullerMulChar p).ringHomComp ι`. -/
theorem sum_univ_mulChar_eq_sum_range_teichmuller_pow {R M : Type*} [CommRing R] [IsDomain R]
    [Fintype (MulChar (ZMod p) R)] [AddCommMonoid M] {ι : ℤ_[p] →+* R} (hι : Function.Injective ι)
    (F : MulChar (ZMod p) R → M) :
    ∑ χ : MulChar (ZMod p) R, F χ =
      ∑ j ∈ Finset.range (p - 1), F (((teichmullerMulChar p).ringHomComp ι) ^ j) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_bijective _ (bijective_teichmullerMulChar_pow hι) _ _ fun _ ↦ rfl).symm

/-- Reindexing a sum over `MulChar (ZMod p) R` as a sum over `Finset.range (p - 1)` along inverse
powers `((teichmullerMulChar p).ringHomComp ι)⁻¹ ^ j`. -/
theorem sum_univ_mulChar_eq_sum_range_teichmuller_inv_pow {R M : Type*} [CommRing R] [IsDomain R]
    [Fintype (MulChar (ZMod p) R)] [AddCommMonoid M] {ι : ℤ_[p] →+* R} (hι : Function.Injective ι)
    (F : MulChar (ZMod p) R → M) :
    ∑ χ : MulChar (ZMod p) R, F χ =
      ∑ j ∈ Finset.range (p - 1), F (((teichmullerMulChar p).ringHomComp ι)⁻¹ ^ j) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_bijective _ (bijective_teichmullerMulChar_inv_pow hι) _ _ fun _ ↦ rfl).symm

end Teichmuller

/-! ### 2. Canonical Embedding `PadicInt.GrossKoblitz.ofRat` of `p`-Integral Rationals -/

namespace GrossKoblitz

section OfRat

variable {p : ℕ} [hp : Fact p.Prime]

/-- Canonical embedding of a `p`-integral rational number `q : ℚ` (`¬ p ∣ q.den`) into `ℤ_[p]`. -/
noncomputable def ofRat (q : ℚ) (hq : ¬ p ∣ q.den) : ℤ_[p] :=
  ⟨(q : ℚ_[p]), Padic.norm_rat_le_one hq⟩

/-- Definitional unfolding of `PadicInt.GrossKoblitz.ofRat`. -/
theorem ofRat_def (q : ℚ) (hq : ¬ p ∣ q.den) :
    ofRat q hq = (⟨(q : ℚ_[p]), Padic.norm_rat_le_one hq⟩ : ℤ_[p]) := by rfl

@[simp, grind =] theorem coe_ofRat (q : ℚ) (hq : ¬ p ∣ q.den) :
    ((ofRat q hq : ℤ_[p]) : ℚ_[p]) = (q : ℚ_[p]) := by rfl

@[simp] theorem ofRat_inj {q₁ q₂ : ℚ} {h₁ : ¬ p ∣ q₁.den} {h₂ : ¬ p ∣ q₂.den} :
    ofRat q₁ h₁ = ofRat q₂ h₂ ↔ q₁ = q₂ := Subtype.ext_iff.trans Rat.cast_inj

private lemma norm_rat_le_one_iff {q : ℚ} : ‖(q : ℚ_[p])‖ ≤ 1 ↔ ¬ p ∣ q.den := by
  refine ⟨fun h hdvd ↦ ?_, Padic.norm_rat_le_one⟩
  have hlt := (PadicInt.norm_int_lt_one_iff_dvd (p := p) q.den).mpr
    (Int.natCast_dvd_natCast.mpr hdvd)
  rw [Int.cast_natCast] at hlt
  exact hlt.ne (PadicInt.isUnit_iff.mp (PadicInt.isUnit_den q h))

/-- A natural number cast to `ℚ` has denominator `1`, hence not divisible by `p`. -/
theorem not_dvd_den_natCast (n : ℕ) : ¬ p ∣ (n : ℚ).den := Rat.den_natCast n ▸ hp.out.not_dvd_one

/-- An integer cast to `ℚ` has denominator `1`, hence not divisible by `p`. -/
theorem not_dvd_den_intCast (n : ℤ) : ¬ p ∣ (n : ℚ).den := Rat.den_intCast n ▸ hp.out.not_dvd_one

omit hp in
/-- Negating a `p`-integral rational preserves `¬ p ∣ den`. -/
theorem not_dvd_den_neg {q : ℚ} (hq : ¬ p ∣ q.den) : ¬ p ∣ (-q).den := by rwa [Rat.den_neg_eq_den]

/-- Adding two `p`-integral rationals preserves `¬ p ∣ den`. -/
theorem not_dvd_den_add {q₁ q₂ : ℚ} (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den) :
    ¬ p ∣ (q₁ + q₂).den := by
  rw [← norm_rat_le_one_iff (p := p), Rat.cast_add]; exact (ofRat q₁ h₁ + ofRat q₂ h₂).2

/-- Subtracting two `p`-integral rationals preserves `¬ p ∣ den`. -/
theorem not_dvd_den_sub {q₁ q₂ : ℚ} (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den) :
    ¬ p ∣ (q₁ - q₂).den := by rw [sub_eq_add_neg]; exact not_dvd_den_add h₁ (not_dvd_den_neg h₂)

/-- Multiplying two `p`-integral rationals preserves `¬ p ∣ den`. -/
theorem not_dvd_den_mul {q₁ q₂ : ℚ} (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den) :
    ¬ p ∣ (q₁ * q₂).den := by
  rw [← norm_rat_le_one_iff (p := p), Rat.cast_mul]; exact (ofRat q₁ h₁ * ofRat q₂ h₂).2

/-- Taking the fractional part `Int.fract q = q - ⌊q⌋` preserves `¬ p ∣ den`. -/
theorem not_dvd_den_fract {q : ℚ} (hq : ¬ p ∣ q.den) : ¬ p ∣ (Int.fract q).den :=
  not_dvd_den_sub hq (not_dvd_den_intCast ⌊q⌋)

/-- Dividing a `p`-integral rational by `m : ℕ` with `¬ p ∣ m` preserves `¬ p ∣ den`. -/
theorem not_dvd_den_div_natCast {q : ℚ} (hq : ¬ p ∣ q.den) {m : ℕ} (hm : ¬ p ∣ m) :
    ¬ p ∣ (q / (m : ℚ)).den := by
  rw [← norm_rat_le_one_iff (p := p), Rat.cast_div, Rat.cast_natCast, norm_div]
  have hm1 : ‖(m : ℚ_[p])‖ = 1 := by
    simpa only [PadicInt.coe_natCast, PadicInt.norm_def] using
      (PadicInt.norm_natCast_eq_one_iff (p := p) (n := m)).mpr (hp.out.coprime_iff_not_dvd.mpr hm)
  rw [hm1, div_one]; exact Padic.norm_rat_le_one hq

/-- Dividing a `p`-integral rational by `p - 1` preserves `¬ p ∣ den`. -/
theorem not_dvd_den_div_prime_sub_one {q : ℚ} (hq : ¬ p ∣ q.den) :
    ¬ p ∣ (q / ((p : ℚ) - 1)).den := by
  rw [show ((p : ℚ) - 1) = ((p - 1 : ℕ) : ℚ) by rw [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]]
  refine not_dvd_den_div_natCast hq fun hdvd ↦ ?_
  have := hp.out.two_le; have := Nat.le_of_dvd (by omega) hdvd; omega

@[simp, grind =] theorem ofRat_zero (h : ¬ p ∣ (0 : ℚ).den := not_dvd_den_natCast 0) :
    ofRat (0 : ℚ) h = (0 : ℤ_[p]) := Subtype.ext (by simp)

@[simp, grind =] theorem ofRat_one (h : ¬ p ∣ (1 : ℚ).den := not_dvd_den_natCast 1) :
    ofRat (1 : ℚ) h = (1 : ℤ_[p]) := Subtype.ext (by simp)

@[simp, grind =] theorem ofRat_natCast (n : ℕ) (h : ¬ p ∣ (n : ℚ).den := not_dvd_den_natCast n) :
    ofRat (n : ℚ) h = (n : ℤ_[p]) := Subtype.ext (by simp)

@[simp, grind =] theorem ofRat_intCast (n : ℤ) (h : ¬ p ∣ (n : ℚ).den := not_dvd_den_intCast n) :
    ofRat (n : ℚ) h = (n : ℤ_[p]) := Subtype.ext (by simp)

theorem ofRat_neg {q : ℚ} (hq : ¬ p ∣ q.den) (hneg : ¬ p ∣ (-q).den := not_dvd_den_neg hq) :
    ofRat (-q) hneg = -ofRat q hq := Subtype.ext (by simp)

theorem ofRat_add {q₁ q₂ : ℚ} (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den)
    (hadd : ¬ p ∣ (q₁ + q₂).den := not_dvd_den_add h₁ h₂) :
    ofRat (q₁ + q₂) hadd = ofRat q₁ h₁ + ofRat q₂ h₂ := Subtype.ext (by simp)

theorem ofRat_sub {q₁ q₂ : ℚ} (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den)
    (hsub : ¬ p ∣ (q₁ - q₂).den := not_dvd_den_sub h₁ h₂) :
    ofRat (q₁ - q₂) hsub = ofRat q₁ h₁ - ofRat q₂ h₂ := Subtype.ext (by simp)

theorem ofRat_mul {q₁ q₂ : ℚ} (h₁ : ¬ p ∣ q₁.den) (h₂ : ¬ p ∣ q₂.den)
    (hmul : ¬ p ∣ (q₁ * q₂).den := not_dvd_den_mul h₁ h₂) :
    ofRat (q₁ * q₂) hmul = ofRat q₁ h₁ * ofRat q₂ h₂ := Subtype.ext (by simp)

/-- Dividing by `m : ℕ` (`¬ p ∣ m`) in `ℚ` corresponds to multiplying by `((isUnit m).unit)⁻¹` in
`ℤ_[p]`. -/
theorem ofRat_div_natCast {q : ℚ} (hq : ¬ p ∣ q.den) {m : ℕ} (hm : ¬ p ∣ m)
    (hdiv : ¬ p ∣ (q / (m : ℚ)).den := not_dvd_den_div_natCast hq hm) :
    ofRat (q / (m : ℚ)) hdiv =
      ofRat q hq * ((((isUnit_natCast_iff.mpr hm).unit)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) := by
  have hm0 : m ≠ 0 := fun h ↦ hm (h ▸ dvd_zero p)
  set u : ℤ_[p]ˣ := (isUnit_natCast_iff.mpr hm).unit
  apply u.isUnit.mul_right_cancel
  rw [mul_assoc, Units.inv_mul, mul_one, (isUnit_natCast_iff.mpr hm).unit_spec,
    ← ofRat_natCast m, ← ofRat_mul]
  exact ofRat_inj.mpr (div_mul_cancel₀ q (Nat.cast_ne_zero.mpr hm0))

end OfRat

end GrossKoblitz

end PaperLib.PadicInt

/-! ### 3. Hermite's Floor and Fractional-Part Sum Identities on `ℚ` -/

namespace PaperLib.Rat

/-- **Hermite's floor identity on `ℚ`**: for every `x : ℚ` and positive `m : ℕ`,
`∑ h ∈ Finset.range m, ⌊x + h / m⌋ = ⌊m * x⌋`. -/
theorem sum_floor_add_div (x : ℚ) {m : ℕ} (hm : 0 < m) :
    ∑ h ∈ Finset.range m, ⌊x + (h : ℚ) / m⌋ = ⌊(m : ℚ) * x⌋ := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  calc ∑ h ∈ Finset.range m, ⌊x + (h : ℚ) / m⌋
      = ∑ h ∈ Finset.range m, (⌊(m : ℚ) * x⌋ + (h : ℤ)) / (m : ℤ) :=
        Finset.sum_congr rfl fun h _ ↦ by
          rw [← Int.floor_add_natCast, ← Int.floor_div_natCast]; congr 1; field_simp
    _ = ⌊(m : ℚ) * x⌋ := Int.sum_range_add_ediv _ hm

/-- **Hermite's fractional-part sum identity on `ℚ`**: for every `x : ℚ` and positive `m : ℕ`,
`∑ h ∈ Finset.range m, Int.fract (x + h / m) = Int.fract (m * x) + (m - 1) / 2`. -/
theorem sum_fract_add_div (x : ℚ) {m : ℕ} (hm : 0 < m) :
    ∑ h ∈ Finset.range m, Int.fract (x + (h : ℚ) / m) =
      Int.fract ((m : ℚ) * x) + ((m - 1 : ℚ) / 2) := by
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum_nat : (∑ h ∈ Finset.range m, (h : ℚ)) = (m : ℚ) * ((m : ℚ) - 1) / 2 := by
    have h2q : ((∑ i ∈ Finset.range m, i) * 2 : ℚ) = ((m * (m - 1) : ℕ) : ℚ) := by
      exact_mod_cast Finset.sum_range_id_mul_two m
    rw [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_one] at h2q; push_cast at h2q; linarith
  simp_rw [Int.fract]
  rw [Finset.sum_sub_distrib, ← Int.cast_sum, sum_floor_add_div x hm, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, hsum_nat, ← div_eq_mul_inv]; field_simp; ring

end PaperLib.Rat

/-! ### 4. Gauss--Morita Multiplication Formula and Modulo-`1` Fractional-Part Shifts -/

namespace PaperLib.PadicInt

open _root_.PadicInt

section MoritaMultiplication

open GrossKoblitz

variable {p : ℕ} [hp : Fact p.Prime]

private lemma moritaGamma_ofRat_congr {q₁ q₂ : ℚ} {h₁ : ¬ p ∣ q₁.den} {h₂ : ¬ p ∣ q₂.den}
    (hq : q₁ = q₂) : moritaGamma (ofRat q₁ h₁) = moritaGamma (ofRat q₂ h₂) :=
  congrArg moritaGamma (ofRat_inj.mpr hq)

private noncomputable def moritaGammaRatio {m : ℕ} (hm : ¬ p ∣ m) (z : ℤ_[p]) : ℤ_[p]ˣ :=
  (∏ h ∈ Finset.range m, moritaGammaUnits
      ((z + (h : ℤ_[p])) * ((((isUnit_natCast_iff.mpr hm).unit)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]))) *
    (moritaGammaUnits z * ∏ h ∈ Finset.Ico 1 m, moritaGammaUnits
      ((h : ℤ_[p]) * ((((isUnit_natCast_iff.mpr hm).unit)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])))⁻¹

private lemma continuous_moritaGammaRatio {m : ℕ} (hm : ¬ p ∣ m) :
    Continuous (moritaGammaRatio (p := p) hm) := by
  refine Continuous.mul ?_ (Continuous.inv (moritaGammaUnits.continuous.mul continuous_const))
  set ui : ℤ_[p] := ((((isUnit_natCast_iff.mpr hm).unit)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  have hprod : Continuous (∏ h ∈ Finset.range m, fun z : ℤ_[p] ↦
      moritaGammaUnits ((z + (h : ℤ_[p])) * ui)) :=
    Finset.prod_induction _ (fun f : ℤ_[p] → ℤ_[p]ˣ ↦ Continuous f)
      (fun _ _ hf hg ↦ hf.mul hg) continuous_const fun _ _ ↦
        moritaGammaUnits.continuous.comp ((continuous_id.add continuous_const).mul continuous_const)
  have hfun : (∏ h ∈ Finset.range m, fun z : ℤ_[p] ↦ moritaGammaUnits ((z + (h : ℤ_[p])) * ui)) =
      (fun z : ℤ_[p] ↦ ∏ h ∈ Finset.range m, moritaGammaUnits ((z + (h : ℤ_[p])) * ui)) :=
    funext fun z ↦ Finset.prod_apply z _ _
  exact hfun ▸ hprod

private lemma moritaGammaRatio_zero {m : ℕ} (hm0 : 0 < m) (hm : ¬ p ∣ m) :
    moritaGammaRatio (p := p) hm 0 = 1 := by
  have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  dsimp only [moritaGammaRatio]; rw [hrange, Finset.prod_insert (by simp)]
  simp only [Nat.cast_zero, add_zero, zero_mul, zero_add]; exact mul_inv_cancel _

private lemma moritaGammaRatio_add_one {m : ℕ} (hm0 : 0 < m) (hm : ¬ p ∣ m) (z : ℤ_[p]) :
    moritaGammaRatio (p := p) hm (z + 1) =
      if IsUnit z then ((isUnit_natCast_iff.mpr hm).unit)⁻¹ * moritaGammaRatio hm z
      else moritaGammaRatio hm z := by
  set u : ℤ_[p]ˣ := (isUnit_natCast_iff.mpr hm).unit
  set ui : ℤ_[p] := ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  have hu_val : (u : ℤ_[p]) = (m : ℤ_[p]) := (isUnit_natCast_iff.mpr hm).unit_spec
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm0.ne'
  have hnum_succ : (∏ h ∈ Finset.range (k + 1), moritaGammaUnits ((z + 1 + (h : ℤ_[p])) * ui)) =
      (∏ h ∈ Finset.range k, moritaGammaUnits ((z + ((h + 1 : ℕ) : ℤ_[p])) * ui)) *
        moritaGammaUnits (z * ui + 1) := by
    rw [Finset.prod_range_succ]; congr 1
    · refine Finset.prod_congr rfl fun h _ ↦ ?_; push_cast; ring_nf
    · congr 1
      have hmul : ((k + 1 : ℕ) : ℤ_[p]) * ui = 1 := by rw [← hu_val]; exact Units.mul_inv u
      calc (z + 1 + (k : ℤ_[p])) * ui = z * ui + ((k + 1 : ℕ) : ℤ_[p]) * ui := by push_cast; ring
        _ = z * ui + 1 := by rw [hmul]
  have hnum_z : (∏ h ∈ Finset.range (k + 1), moritaGammaUnits ((z + (h : ℤ_[p])) * ui)) =
      (∏ h ∈ Finset.range k, moritaGammaUnits ((z + ((h + 1 : ℕ) : ℤ_[p])) * ui)) *
        moritaGammaUnits (z * ui) := by
    rw [Finset.prod_range_succ']; simp only [Nat.cast_zero, add_zero]
  set P : ℤ_[p]ˣ := ∏ h ∈ Finset.range k, moritaGammaUnits ((z + ((h + 1 : ℕ) : ℤ_[p])) * ui)
  set Q : ℤ_[p]ˣ := ∏ h ∈ Finset.Ico 1 (k + 1), moritaGammaUnits ((h : ℤ_[p]) * ui)
  have hstep_eq : ∀ c : ℤ_[p]ˣ, moritaGamma (z * ui + 1) * moritaGamma z =
      (c : ℤ_[p]) * (moritaGamma (z * ui) * moritaGamma (z + 1)) →
      moritaGammaRatio (p := p) hm (z + 1) = c * moritaGammaRatio hm z := fun c hc ↦ by
    have hunit_step : moritaGammaUnits (z * ui + 1) * moritaGammaUnits z =
        c * (moritaGammaUnits (z * ui) * moritaGammaUnits (z + 1)) :=
      Units.ext (by simpa only [Units.val_mul, val_moritaGammaUnits] using hc)
    change (∏ h ∈ Finset.range (k + 1), moritaGammaUnits ((z + 1 + (h : ℤ_[p])) * ui)) *
        (moritaGammaUnits (z + 1) * Q)⁻¹ =
      c * ((∏ h ∈ Finset.range (k + 1), moritaGammaUnits ((z + (h : ℤ_[p])) * ui)) *
        (moritaGammaUnits z * Q)⁻¹)
    rw [hnum_succ, hnum_z]
    apply mul_right_cancel (b := moritaGammaUnits (z + 1) * Q * moritaGammaUnits z)
    calc P * moritaGammaUnits (z * ui + 1) * (moritaGammaUnits (z + 1) * Q)⁻¹ *
          (moritaGammaUnits (z + 1) * Q * moritaGammaUnits z)
        = P * (c * (moritaGammaUnits (z * ui) * moritaGammaUnits (z + 1))) := by
            simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]; rw [hunit_step]
      _ = c * P * moritaGammaUnits (z * ui) * moritaGammaUnits (z + 1) *
            ((moritaGammaUnits z * Q)⁻¹ * (moritaGammaUnits z * Q)) := by
            rw [inv_mul_cancel, mul_one]; ac_rfl
      _ = c * (P * moritaGammaUnits (z * ui) * (moritaGammaUnits z * Q)⁻¹) *
            (moritaGammaUnits (z + 1) * Q * moritaGammaUnits z) := by ac_rfl
  by_cases hz : IsUnit z
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hz).elim]; refine hstep_eq u⁻¹ ?_
    rw [moritaGamma_add_one_of_isUnit (hz.mul u⁻¹.isUnit), moritaGamma_add_one_of_isUnit hz]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hz h).elim]
    have hpz : (p : ℤ_[p]) ∣ z := not_isUnit_iff_dvd.mp hz
    simpa only [one_mul] using hstep_eq 1 (by
      rw [moritaGamma_add_one_of_dvd (dvd_mul_of_dvd_left hpz _), moritaGamma_add_one_of_dvd hpz,
        Units.val_one]; ring)

private lemma moritaGammaRatio_natCast_succ {m : ℕ} (hm0 : 0 < m) (hm : ¬ p ∣ m) (k : ℕ) :
    moritaGammaRatio (p := p) hm ((k + 1 : ℕ) : ℤ_[p]) =
      ((isUnit_natCast_iff.mpr hm).unit) ^ (-((k : ℤ) - ((k / p : ℕ) : ℤ))) := by
  induction k with
  | zero => simpa [not_isUnit_zero, moritaGammaRatio_zero hm0 hm] using
      moritaGammaRatio_add_one (p := p) hm0 hm 0
  | succ k ih =>
    rw [show ((k + 1 + 1 : ℕ) : ℤ_[p]) = ((k + 1 : ℕ) : ℤ_[p]) + 1 by push_cast; ring,
      moritaGammaRatio_add_one hm0 hm]
    by_cases hdvd : p ∣ k + 1
    · have hnot : ¬ IsUnit ((k + 1 : ℕ) : ℤ_[p]) := mt isUnit_natCast_iff.mp (not_not.mpr hdvd)
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim, ih]
      obtain ⟨q, hq⟩ := hdvd
      rcases q with _ | q
      · omega
      have hkp : k = (p - 1) + p * q := by
        have := hp.out.pos; have : p * (q + 1) = p + p * q := by ring
        omega
      have hdiv0 : k / p = q := by
        rw [hkp, Nat.add_mul_div_left _ _ hp.out.pos,
          Nat.div_eq_of_lt (by have := hp.out.pos; omega), zero_add]
      rw [hq, Nat.mul_div_right _ hp.out.pos, hdiv0]; congr 1; omega
    · have his : IsUnit ((k + 1 : ℕ) : ℤ_[p]) := isUnit_natCast_iff.mpr hdvd
      rw [ite_eq_left_iff.mpr fun h ↦ (h his).elim, ih]
      have hmod_lt : k % p + 1 < p := by
        have := Nat.mod_lt k hp.out.pos
        have : k % p + 1 ≠ p := fun heq ↦ hdvd ⟨k / p + 1, by have := Nat.div_add_mod k p; linarith⟩
        omega
      have hdiv : (k + 1) / p = k / p := by
        rw [show k + 1 = (k % p + 1) + p * (k / p) by have := Nat.div_add_mod k p; linarith,
          Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt hmod_lt, zero_add]
      rw [hdiv, show -(((k + 1 : ℕ) : ℤ) - ((k / p : ℕ) : ℤ)) =
        -1 + -((k : ℤ) - ((k / p : ℕ) : ℤ)) by push_cast; ring, zpow_add, zpow_neg_one]

private lemma dvd_pow_sub_one_of_dvd_sub_one {v : ℤ_[p]ˣ} (hv : (p : ℤ_[p]) ∣ (v : ℤ_[p]) - 1)
    (k : ℕ) : (p : ℤ_[p]) ^ (k + 1) ∣ ((v ^ (p ^ k) : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
  induction k with
  | zero => simpa using hv
  | succ k ih =>
    set y : ℤ_[p] := ((v ^ (p ^ k) : ℤ_[p]ˣ) : ℤ_[p]) - 1
    have hy : ((v ^ (p ^ (k + 1)) : ℤ_[p]ˣ) : ℤ_[p]) - 1 = (y + 1) ^ p - 1 := by
      rw [pow_succ, pow_mul, Units.val_pow_eq_pow_val,
        show ((v ^ (p ^ k) : ℤ_[p]ˣ) : ℤ_[p]) = y + 1 by simp [y]]
    change (p : ℤ_[p]) ^ (k + 2) ∣ _; rw [hy, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
      add_sub_cancel_right]
    rw [show Finset.range p = Finset.range ((p - 1) + 1) by
        rw [Nat.sub_add_cancel hp.out.one_lt.le], Finset.sum_range_succ']
    simp only [zero_add, pow_one, Nat.choose_one_right]
    refine dvd_add (Finset.dvd_sum fun i _ ↦ ?_) ?_
    · have hy2 : (p : ℤ_[p]) ^ (k + 2) ∣ y ^ 2 :=
        (pow_dvd_pow (p : ℤ_[p]) (by omega : k + 2 ≤ 2 * (k + 1))).trans
          (by rw [pow_mul', sq, sq]; exact mul_dvd_mul ih ih)
      rw [show i + 1 + 1 = 2 + i by omega, pow_add y 2 i]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hy2 _) _
    · rw [show k + 2 = (k + 1) + 1 by rfl, pow_succ]; exact mul_dvd_mul ih dvd_rfl

private lemma tendsto_zpow_one_of_dvd_sub_one {v : ℤ_[p]ˣ} (hv : (p : ℤ_[p]) ∣ (v : ℤ_[p]) - 1)
    {e : ℕ → ℤ} (he : Filter.Tendsto (fun k ↦ (p : ℤ_[p]) * (e k : ℤ_[p])) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ v ^ e k) Filter.atTop (nhds 1) := by
  rw [Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff]
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨m, hm_lt⟩ := exists_pow_neg_lt p hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp he) _
    (zpow_pos (Nat.cast_pos.mpr hp.out.pos : (0 : ℝ) < p) (-((m + 1 : ℕ) : ℤ)))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hle : ‖(p : ℤ_[p]) * (e k : ℤ_[p])‖ ≤ (p : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
    simpa [dist_zero_right] using (hN k hk).le
  have hdvd_mul : (p : ℤ_[p]) ^ (m + 1) ∣ (p : ℤ_[p]) * (e k : ℤ_[p]) :=
    Ideal.mem_span_singleton.mp ((norm_le_pow_iff_mem_span_pow _ (m + 1)).mp hle)
  rw [pow_succ'] at hdvd_mul
  have hdvd_e : (p : ℤ_[p]) ^ m ∣ (e k : ℤ_[p]) :=
    (mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ_[p]) ≠ 0)).mp hdvd_mul
  obtain ⟨d, hd⟩ := (pow_p_dvd_int_iff m (e k)).mp hdvd_e
  have hmod1 : toZModPow (m + 1) ((v ^ (p ^ m) : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    rw [eq_comm, ← map_one (toZModPow (p := p) (m + 1)), toZModPow_eq_iff_dvd_sub]
    exact dvd_pow_sub_one_of_dvd_sub_one hv m
  have hu1 : unitsToZModPow (m + 1) (v ^ (p ^ m)) = 1 :=
    Units.ext (by simpa only [coe_unitsToZModPow_apply, Units.val_one] using hmod1)
  have hud1 : unitsToZModPow (m + 1) (v ^ e k) = 1 := by
    rw [hd, ← Nat.cast_pow, zpow_mul, zpow_natCast, map_zpow, hu1, one_zpow]
  have hdvd_ek : (p : ℤ_[p]) ^ (m + 1) ∣ ((v ^ e k : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
    have hval := congrArg (Units.val : (ZMod (p ^ (m + 1)))ˣ → _) hud1
    rw [coe_unitsToZModPow_apply, Units.val_one] at hval
    rwa [← toZModPow_eq_iff_dvd_sub, map_one, eq_comm]
  have hnorm_le : ‖((v ^ e k : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(m : ℤ)) :=
    ((norm_le_pow_iff_mem_span_pow _ (m + 1)).mpr (Ideal.mem_span_singleton.mpr hdvd_ek)).trans
      (zpow_le_zpow_right₀ (by exact_mod_cast hp.out.one_lt.le) (by omega))
  simpa [Function.comp_apply, dist_eq_norm] using hnorm_le.trans_lt hm_lt

/-- **Gauss--Morita multiplication formula for `PadicInt.moritaGamma`** (unit-power form): for
`0 < m` with `¬ p ∣ m`, `r ≤ p - 1`, and `x = r / (p - 1) : ℚ`,
`∏ h ∈ range m, Γ_p((x + h) / m) = ω_p(m) ^ (r - (p - 1)) * Γ_p(x) * ∏ h ∈ Ico 1 m, Γ_p(h / m)`. -/
theorem prod_moritaGamma_div_sub_one {m r : ℕ} (hm0 : 0 < m) (hm : ¬ p ∣ m) (hr : r ≤ p - 1)
    (hx : ¬ p ∣ ((r : ℚ) / (p - 1)).den := not_dvd_den_div_prime_sub_one (not_dvd_den_natCast r))
    (hxm : ∀ h : ℕ, ¬ p ∣ ((((r : ℚ) / (p - 1)) + h) / m).den :=
      fun h ↦ not_dvd_den_div_natCast (not_dvd_den_add hx (not_dvd_den_natCast h)) hm)
    (hhm : ∀ h : ℕ, ¬ p ∣ ((h : ℚ) / m).den :=
      fun h ↦ not_dvd_den_div_natCast (not_dvd_den_natCast h) hm) :
    (∏ h ∈ Finset.range m, moritaGamma (ofRat ((((r : ℚ) / (p - 1)) + h) / m) (hxm h))) =
      (((teichmullerUnits p (ZMod.unitOfCoprime m (hp.out.coprime_iff_not_dvd.mpr hm).symm)) ^
          ((r : ℤ) - (p - 1 : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) *
        moritaGamma (ofRat ((r : ℚ) / (p - 1)) hx) *
        ∏ h ∈ Finset.Ico 1 m, moritaGamma (ofRat ((h : ℚ) / m) (hhm h)) := by
  set xp : ℤ_[p] := ofRat ((r : ℚ) / (p - 1)) hx
  set u : ℤ_[p]ˣ := (isUnit_natCast_iff.mpr hm).unit
  set ui : ℤ_[p] := ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  set ωm : ℤ_[p]ˣ :=
    teichmullerUnits p (ZMod.unitOfCoprime m (hp.out.coprime_iff_not_dvd.mpr hm).symm)
  have harg1 (h : ℕ) : ofRat ((((r : ℚ) / (p - 1)) + h) / m) (hxm h) = (xp + (h : ℤ_[p])) * ui := by
    rw [ofRat_div_natCast (not_dvd_den_add hx (not_dvd_den_natCast h)) hm,
      ofRat_add hx (not_dvd_den_natCast h), ofRat_natCast]
  have harg2 (h : ℕ) : ofRat ((h : ℚ) / m) (hhm h) = (h : ℤ_[p]) * ui := by
    rw [ofRat_div_natCast (not_dvd_den_natCast h) hm, ofRat_natCast]
  suffices hratio : moritaGammaRatio hm xp = ωm ^ ((r : ℤ) - (p - 1 : ℤ)) by
    dsimp only [moritaGammaRatio] at hratio
    have hval := congrArg (Units.coeHom ℤ_[p]) (mul_inv_eq_iff_eq_mul.mp hratio)
    simp only [map_mul, map_prod, Units.coeHom_apply, val_moritaGammaUnits, ← mul_assoc] at hval
    simpa only [harg1, harg2] using hval
  have hω_pow : ωm ^ ((p - 1 : ℕ) : ℤ) = 1 := by rw [zpow_natCast, teichmullerUnits_pow_sub_one]
  have hω_exp : ωm ^ ((r : ℤ) - (p - 1 : ℤ)) = ωm ^ (r : ℤ) := by
    rw [show ((r : ℤ) - (p - 1 : ℤ)) = (r : ℤ) - ((p - 1 : ℕ) : ℤ) by
      have := hp.out.one_lt.le; omega, zpow_sub, hω_pow, inv_one, mul_one]
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · rw [show xp = 0 by simp [xp], moritaGammaRatio_zero hm0 hm, hω_exp, Nat.cast_zero, zpow_zero]
  · set vm : ℤ_[p]ˣ := u * ωm⁻¹
    have hu_decomp : u = ωm * vm := by simp [vm, mul_left_comm]
    have hvm_dvd : (p : ℤ_[p]) ∣ (vm : ℤ_[p]) - 1 := by
      have : NeZero p := ⟨hp.out.ne_zero⟩
      rw [← toZMod_eq_zero_iff_dvd, map_sub, map_one, sub_eq_zero]
      refine (ZMod.unitOfCoprime m (hp.out.coprime_iff_not_dvd.mpr hm).symm).isUnit.mul_right_cancel
        ?_
      have h1 : (vm : ℤ_[p]) * (ωm : ℤ_[p]) = (m : ℤ_[p]) := by
        rw [← Units.val_mul, show vm * ωm = u by simp [vm], (isUnit_natCast_iff.mpr hm).unit_spec]
      calc toZMod (vm : ℤ_[p]) * (m : ZMod p)
          = toZMod (vm : ℤ_[p]) * toZMod (ωm : ℤ_[p]) := by
              rw [toZMod_teichmullerUnits, ZMod.coe_unitOfCoprime]
        _ = 1 * (m : ZMod p) := by rw [← map_mul, h1, map_natCast, one_mul]
    have hp2_q : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
    have hp1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
    have h1p_xp : (1 - (p : ℤ_[p])) * xp = -(r : ℤ_[p]) := by
      have hq : (1 - (p : ℚ)) * ((r : ℚ) / ((p : ℚ) - 1)) = -(r : ℚ) := by field_simp; ring
      have hqp := congrArg (Rat.cast : ℚ → ℚ_[p]) hq; push_cast at hqp; dsimp only [xp]
      exact Subtype.ext (by simpa only [PadicInt.coe_mul, PadicInt.coe_sub, PadicInt.coe_one,
        PadicInt.coe_natCast, PadicInt.coe_neg, coe_ofRat, Rat.cast_div, Rat.cast_natCast,
        Rat.cast_sub, Rat.cast_one] using hqp)
    have happr1 : xp.appr 1 = p - r := by
      rw [appr_eq_iff_norm_sub_le xp (by rw [pow_one]; have := hp.out.two_le; omega),
        norm_le_pow_iff_mem_span_pow, pow_one, Ideal.mem_span_singleton]
      refine ⟨xp - 1, ?_⟩
      rw [Nat.cast_sub (by have := hp.out.one_lt; omega)]; linear_combination h1p_xp
    let n : ℕ → ℕ := fun k ↦ xp.appr (k + 1)
    have hn_mod (k : ℕ) : n k % p = p - r := by
      simpa only [pow_one, happr1] using xp.appr_mod_pow (m := 1) (n := k + 1) (by omega)
    have hn_pos (k : ℕ) : 1 ≤ n k := by have := Nat.mod_le (n k) p; have := hn_mod k; omega
    have hnk_eq (k : ℕ) : n k - 1 = p * ((n k - 1) / p) + (p - 1 - r) := by
      set A : ℕ := p * (n k / p)
      have hdiv : A + (p - r) = n k := by simpa only [A, hn_mod k] using Nat.div_add_mod (n k) p
      have hpr_lt : p - 1 - r < p := by have := hp.out.two_le; omega
      have hsub : n k - 1 = (p - 1 - r) + A := by omega
      have hqk : (n k - 1) / p = n k / p := by
        rw [hsub, Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt hpr_lt, zero_add]
      rw [hqk]; omega
    let e : ℕ → ℤ := fun k ↦ -(((n k - 1 : ℕ) : ℤ) - (((n k - 1) / p : ℕ) : ℤ))
    have hcast_pq (k : ℕ) :
        (p : ℤ) * (((n k - 1) / p : ℕ) : ℤ) + ((p : ℤ) - 1 - (r : ℤ)) = (n k : ℤ) - 1 := by
      have hq : (p : ℤ) * (((n k - 1) / p : ℕ) : ℤ) + ((p - 1 - r : ℕ) : ℤ) =
          ((n k - 1 : ℕ) : ℤ) := by exact_mod_cast (hnk_eq k).symm
      rwa [Nat.cast_sub hr, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one,
        Nat.cast_sub (hn_pos k), Nat.cast_one] at hq
    have he_mod (k : ℕ) : ωm ^ e k = ωm ^ (r : ℤ) := by
      have he_eq : e k = (r : ℤ) - ((p - 1 : ℕ) : ℤ) * ((((n k - 1) / p : ℕ) : ℤ) + 1) := by
        dsimp only [e]
        rw [Nat.cast_sub (hn_pos k), Nat.cast_one, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one]
        linarith [hcast_pq k]
      rw [he_eq, zpow_sub, zpow_mul, hω_pow, one_zpow, inv_one, mul_one]
    have hpe_eq (k : ℕ) :
        (p : ℤ_[p]) * (e k : ℤ_[p]) = (1 - (p : ℤ_[p])) * (n k : ℤ_[p]) + (r : ℤ_[p]) := by
      have hz : (p : ℤ) * e k = (1 - (p : ℤ)) * (n k : ℤ) + (r : ℤ) := by
        dsimp only [e]; rw [Nat.cast_sub (hn_pos k), Nat.cast_one]; linarith [hcast_pq k]
      exact_mod_cast hz
    have hseq : Filter.Tendsto (fun k ↦ (n k : ℤ_[p])) Filter.atTop (nhds xp) :=
      xp.tendsto_appr.comp (Filter.tendsto_add_atTop_nat 1)
    have hpe_tendsto :
        Filter.Tendsto (fun k ↦ (p : ℤ_[p]) * (e k : ℤ_[p])) Filter.atTop (nhds 0) := by
      simp_rw [hpe_eq]
      have hlim := ((tendsto_const_nhds (x := 1 - (p : ℤ_[p]))).mul hseq).add
        (tendsto_const_nhds (x := (r : ℤ_[p])))
      rwa [h1p_xp, neg_add_cancel] at hlim
    have hG_step (k : ℕ) : moritaGammaRatio hm (n k : ℤ_[p]) = ωm ^ (r : ℤ) * vm ^ e k := by
      rw [show (n k : ℤ_[p]) = (((n k - 1) + 1 : ℕ) : ℤ_[p]) by rw [Nat.sub_add_cancel (hn_pos k)],
        moritaGammaRatio_natCast_succ hm0 hm (n k - 1)]
      change u ^ e k = _; rw [hu_decomp, mul_zpow, he_mod k]
    have hG_rhs : Filter.Tendsto (fun k ↦ moritaGammaRatio hm (n k : ℤ_[p])) Filter.atTop
        (nhds (ωm ^ (r : ℤ))) := by
      simp_rw [hG_step]; simpa using (tendsto_const_nhds (x := ωm ^ (r : ℤ))).mul
        (tendsto_zpow_one_of_dvd_sub_one hvm_dvd hpe_tendsto)
    rw [hω_exp]
    exact tendsto_nhds_unique (((continuous_moritaGammaRatio hm).tendsto xp).comp hseq) hG_rhs

/-- Equivalent `teichmullerMulChar` form of `PadicInt.prod_moritaGamma_div_sub_one`. -/
theorem prod_moritaGamma_div_sub_one_eq_teichmullerMulChar_pow {m r : ℕ} (hm0 : 0 < m)
    (hm : ¬ p ∣ m) (hr : r ≤ p - 1)
    (hx : ¬ p ∣ ((r : ℚ) / (p - 1)).den := not_dvd_den_div_prime_sub_one (not_dvd_den_natCast r))
    (hxm : ∀ h : ℕ, ¬ p ∣ ((((r : ℚ) / (p - 1)) + h) / m).den :=
      fun h ↦ not_dvd_den_div_natCast (not_dvd_den_add hx (not_dvd_den_natCast h)) hm)
    (hhm : ∀ h : ℕ, ¬ p ∣ ((h : ℚ) / m).den :=
      fun h ↦ not_dvd_den_div_natCast (not_dvd_den_natCast h) hm) :
    (∏ h ∈ Finset.range m, moritaGamma (ofRat ((((r : ℚ) / (p - 1)) + h) / m) (hxm h))) =
      (teichmullerMulChar p m) ^ r * moritaGamma (ofRat ((r : ℚ) / (p - 1)) hx) *
        ∏ h ∈ Finset.Ico 1 m, moritaGamma (ofRat ((h : ℚ) / m) (hhm h)) := by
  rw [prod_moritaGamma_div_sub_one hm0 hm hr hx hxm hhm]; congr 2
  set ωm := teichmullerUnits p (ZMod.unitOfCoprime m (hp.out.coprime_iff_not_dvd.mpr hm).symm)
  have hω1 : ωm ^ ((p - 1 : ℕ) : ℤ) = 1 := by rw [zpow_natCast, teichmullerUnits_pow_sub_one]
  rw [show ((r : ℤ) - (p - 1 : ℤ)) = (r : ℤ) - ((p - 1 : ℕ) : ℤ) by
      have := hp.out.one_lt.le; omega,
    zpow_sub, hω1, inv_one, mul_one, zpow_natCast, Units.val_pow_eq_pow_val,
    ← teichmullerMulChar_coe_unit, ZMod.coe_unitOfCoprime]

/-- **Positive modulo-`1` fractional-part specialization** of Morita's multiplication formula: for
`0 < t` with `¬ p ∣ t` and `j ≤ p - 2`,
`(teichmullerMulChar p t) ^ (t * j) * Γ_p(⟨(t * j) / (p - 1)⟩) * ∏ h ∈ Ico 1 t, Γ_p(h / t) =
  ∏ h ∈ range t, Γ_p(⟨h / t + j / (p - 1)⟩)`. -/
theorem moritaGamma_fract_mul_div_sub_one {t j : ℕ} (ht0 : 0 < t) (ht : ¬ p ∣ t) (hj : j ≤ p - 2)
    (hfr : ¬ p ∣ (Int.fract ((t * j : ℚ) / (p - 1))).den := not_dvd_den_fract
      (not_dvd_den_div_prime_sub_one
        (not_dvd_den_mul (not_dvd_den_natCast t) (not_dvd_den_natCast j))))
    (hht : ∀ h : ℕ, ¬ p ∣ ((h : ℚ) / t).den :=
      fun h ↦ not_dvd_den_div_natCast (not_dvd_den_natCast h) ht)
    (hrhs : ∀ h : ℕ, ¬ p ∣ (Int.fract ((h : ℚ) / t + (j : ℚ) / (p - 1))).den := fun h ↦
      not_dvd_den_fract (not_dvd_den_add (hht h)
        (not_dvd_den_div_prime_sub_one (not_dvd_den_natCast j)))) :
    (teichmullerMulChar p t) ^ (t * j) *
        moritaGamma (ofRat (Int.fract ((t * j : ℚ) / (p - 1))) hfr) *
        (∏ h ∈ Finset.Ico 1 t, moritaGamma (ofRat ((h : ℚ) / t) (hht h))) =
      ∏ h ∈ Finset.range t,
        moritaGamma (ofRat (Int.fract ((h : ℚ) / t + (j : ℚ) / (p - 1))) (hrhs h)) := by
  have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hp2_q : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp1_pos_q : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have hp1_ne : (p : ℚ) - 1 ≠ 0 := hp1_pos_q.ne'
  have ht_pos_q : (0 : ℚ) < t := by exact_mod_cast ht0
  have ht_ne : (t : ℚ) ≠ 0 := ht_pos_q.ne'
  have hj_lt : j < p - 1 := by have := hp.out.two_le; omega
  set q : ℕ := (t * j) / (p - 1)
  set r : ℕ := (t * j) % (p - 1)
  have hq_lt : q < t := (Nat.div_lt_iff_lt_mul hp1_pos).mpr (Nat.mul_lt_mul_of_pos_left hj_lt ht0)
  have hq_le : q ≤ t := hq_lt.le
  have hr_lt : r < p - 1 := Nat.mod_lt _ hp1_pos
  have htj_eq : ((t : ℚ) * (j : ℚ)) / ((p : ℚ) - 1) = (q : ℚ) + (r : ℚ) / ((p : ℚ) - 1) := by
    have hdiv_q : (((p - 1 : ℕ) : ℚ) * (q : ℚ) + (r : ℚ)) = (t : ℚ) * (j : ℚ) := by
      exact_mod_cast Nat.div_add_mod (t * j) (p - 1)
    rw [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at hdiv_q; rw [← hdiv_q]; field_simp
  have hxr0 : 0 ≤ (r : ℚ) / ((p : ℚ) - 1) := div_nonneg (Nat.cast_nonneg r) hp1_pos_q.le
  have hxr1 : (r : ℚ) / ((p : ℚ) - 1) < 1 := by
    rw [div_lt_one hp1_pos_q]
    have h1 : (r : ℚ) < ((p - 1 : ℕ) : ℚ) := by exact_mod_cast hr_lt
    rwa [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at h1
  have hfract_tj : Int.fract ((t * j : ℚ) / (p - 1)) = (r : ℚ) / (p - 1) := by
    rw [htj_eq, add_comm, ← Int.cast_natCast q, Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨hxr0, hxr1⟩]
  have hpow_eq : (teichmullerMulChar p t) ^ (t * j) = (teichmullerMulChar p t) ^ r := by
    have hne0 : (t : ZMod p) ≠ 0 := fun h0 ↦ ht ((ZMod.natCast_eq_zero_iff t p).mp h0)
    rw [(Nat.div_add_mod (t * j) (p - 1)).symm, pow_add, pow_mul,
      teichmullerMulChar_pow_sub_one hne0, one_pow, one_mul]
  have hx_den : ¬ p ∣ ((r : ℚ) / (p - 1)).den :=
    not_dvd_den_div_prime_sub_one (not_dvd_den_natCast r)
  have hxm_den : ∀ b : ℕ, ¬ p ∣ ((((r : ℚ) / (p - 1)) + b) / t).den :=
    fun b ↦ not_dvd_den_div_natCast (not_dvd_den_add hx_den (not_dvd_den_natCast b)) ht
  rw [hpow_eq, moritaGamma_ofRat_congr (h₂ := hx_den) hfract_tj,
    ← prod_moritaGamma_div_sub_one_eq_teichmullerMulChar_pow ht0 ht hr_lt.le hx_den hxm_den hht]
  have hlt1 : ∀ b : ℕ, b < t → (((r : ℚ) / (p - 1)) + b) / t < 1 := fun b hb ↦ by
    rw [div_lt_one ht_pos_q]
    have hbq : ((b + 1 : ℕ) : ℚ) ≤ t := by exact_mod_cast hb
    push_cast at hbq; linarith
  have hj_div : (j : ℚ) / ((p : ℚ) - 1) = ((q : ℚ) + (r : ℚ) / ((p : ℚ) - 1)) / t := by
    rw [← htj_eq]; field_simp
  conv_lhs => rw [show Finset.range t = Finset.range (q + (t - q)) by
    rw [Nat.add_sub_cancel' hq_le], Finset.prod_range_add]
  conv_rhs => rw [show Finset.range t = Finset.range (t - q + q) by
    rw [Nat.sub_add_cancel hq_le], Finset.prod_range_add]
  rw [mul_comm]; congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ moritaGamma_ofRat_congr ?_
    have hqi : q + i < t := by have := Finset.mem_range.mp hi; omega
    have hrew : (i : ℚ) / t + (j : ℚ) / (p - 1) =
        (((r : ℚ) / (p - 1)) + ((q + i : ℕ) : ℚ)) / t := by
      rw [hj_div, Nat.cast_add]; field_simp; ring
    rw [hrew, Int.fract_eq_self.mpr ⟨div_nonneg (by positivity) ht_pos_q.le, hlt1 (q + i) hqi⟩]
  · refine Finset.prod_congr rfl fun i hi ↦ moritaGamma_ofRat_congr ?_
    have hit : i < t := lt_trans (Finset.mem_range.mp hi) hq_lt
    have hrew : ((t - q + i : ℕ) : ℚ) / t + (j : ℚ) / (p - 1) =
        (((r : ℚ) / (p - 1)) + i) / t + (1 : ℤ) := by
      rw [Nat.cast_add, Nat.cast_sub hq_le, hj_div]; push_cast; field_simp; ring
    rw [hrew, Int.fract_add_intCast,
      Int.fract_eq_self.mpr ⟨div_nonneg (by positivity) ht_pos_q.le, hlt1 i hit⟩]

/-- **Negative modulo-`1` fractional-part specialization** of Morita's multiplication formula: for
`0 < t` with `¬ p ∣ t` and `j ≤ p - 2`,
`ω_p(t) ^ (-(t * j)) * Γ_p(⟨-(t * j) / (p - 1)⟩) * ∏ h ∈ Ico 1 t, Γ_p(h / t) =
  ∏ h ∈ Icc 1 t, Γ_p(⟨h / t - j / (p - 1)⟩)`. -/
theorem moritaGamma_fract_neg_mul_div_sub_one {t j : ℕ} (ht0 : 0 < t) (ht : ¬ p ∣ t)
    (hj : j ≤ p - 2)
    (hfr : ¬ p ∣ (Int.fract (-(t * j : ℚ) / (p - 1))).den := not_dvd_den_fract
      (not_dvd_den_div_prime_sub_one
        (not_dvd_den_neg (not_dvd_den_mul (not_dvd_den_natCast t) (not_dvd_den_natCast j)))))
    (hht : ∀ h : ℕ, ¬ p ∣ ((h : ℚ) / t).den :=
      fun h ↦ not_dvd_den_div_natCast (not_dvd_den_natCast h) ht)
    (hrhs : ∀ h : ℕ, ¬ p ∣ (Int.fract ((h : ℚ) / t - (j : ℚ) / (p - 1))).den := fun h ↦
      not_dvd_den_fract (not_dvd_den_sub (hht h)
        (not_dvd_den_div_prime_sub_one (not_dvd_den_natCast j)))) :
    (((teichmullerUnits p (ZMod.unitOfCoprime t (hp.out.coprime_iff_not_dvd.mpr ht).symm)) ^
        (-(t * j : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) *
      moritaGamma (ofRat (Int.fract (-(t * j : ℚ) / (p - 1))) hfr) *
      (∏ h ∈ Finset.Ico 1 t, moritaGamma (ofRat ((h : ℚ) / t) (hht h))) =
      ∏ h ∈ Finset.Icc 1 t,
        moritaGamma (ofRat (Int.fract ((h : ℚ) / t - (j : ℚ) / (p - 1))) (hrhs h)) := by
  have ht_pos_q : (0 : ℚ) < t := by exact_mod_cast ht0
  have ht_ne : (t : ℚ) ≠ 0 := ht_pos_q.ne'
  have hIcc : Finset.Icc 1 t = insert t (Finset.Ico 1 t) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · rw [hIcc, Finset.prod_insert (by simp),
      moritaGamma_ofRat_congr (q₁ := Int.fract (-(t * (0 : ℕ) : ℚ) / (p - 1)))
        (q₂ := 0) (h₂ := not_dvd_den_natCast 0) (by simp),
      moritaGamma_ofRat_congr (q₁ := Int.fract ((t : ℚ) / t - ((0 : ℕ) : ℚ) / (p - 1)))
        (q₂ := 0) (h₂ := not_dvd_den_natCast 0) (by rw [div_self ht_ne]; simp),
      ofRat_zero, moritaGamma_zero, Nat.cast_zero, mul_zero, neg_zero, zpow_zero, Units.val_one,
      one_mul, one_mul, one_mul]
    refine Finset.prod_congr rfl fun h hh ↦ moritaGamma_ofRat_congr ?_
    rw [Finset.mem_Ico] at hh
    rw [Nat.cast_zero, zero_div, sub_zero, Int.fract_eq_self.mpr
      ⟨div_nonneg (Nat.cast_nonneg h) ht_pos_q.le,
        (div_lt_one ht_pos_q).mpr (by exact_mod_cast hh.2)⟩]
  · have hj_le1 : j ≤ p - 1 := by omega
    set j' : ℕ := p - 1 - j
    have hj'_le : j' ≤ p - 2 := by omega
    have hjj' : j' + j = p - 1 := Nat.sub_add_cancel hj_le1
    have hp2_q : (2 : ℚ) ≤ p := by exact_mod_cast hp.out.two_le
    have hp1_ne : (p : ℚ) - 1 ≠ 0 := by linarith
    have hj'_div : (j' : ℚ) / ((p : ℚ) - 1) = 1 - (j : ℚ) / ((p : ℚ) - 1) := by
      have hq : (j' : ℚ) + (j : ℚ) = (p : ℚ) - 1 := by
        have h1 : ((j' + j : ℕ) : ℚ) = ((p - 1 : ℕ) : ℚ) := by exact_mod_cast hjj'
        rwa [Nat.cast_add, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at h1
      rw [eq_sub_iff_add_eq, ← add_div, hq, div_self hp1_ne]
    have hfr' : ¬ p ∣ (Int.fract ((t * j' : ℚ) / (p - 1))).den :=
      not_dvd_den_fract (not_dvd_den_div_prime_sub_one
        (not_dvd_den_mul (not_dvd_den_natCast t) (not_dvd_den_natCast j')))
    have hpos_spec := moritaGamma_fract_mul_div_sub_one (p := p) ht0 ht hj'_le hfr' hht
    have hpow : (((teichmullerUnits p (ZMod.unitOfCoprime t
        (hp.out.coprime_iff_not_dvd.mpr ht).symm)) ^ (-(t * j : ℤ)) : ℤ_[p]ˣ) : ℤ_[p]) =
        (teichmullerMulChar p t) ^ (t * j') := by
      set ωt := teichmullerUnits p (ZMod.unitOfCoprime t (hp.out.coprime_iff_not_dvd.mpr ht).symm)
      have hω1 : ωt ^ ((p - 1 : ℕ) : ℤ) = 1 := by rw [zpow_natCast, teichmullerUnits_pow_sub_one]
      have hexp : -(t * j : ℤ) = ((t * j' : ℕ) : ℤ) - ((p - 1 : ℕ) : ℤ) * (t : ℤ) := by
        have hmul_z : ((t * j' : ℕ) : ℤ) + (t : ℤ) * (j : ℤ) = ((p - 1 : ℕ) : ℤ) * (t : ℤ) := by
          exact_mod_cast (show t * j' + t * j = (p - 1) * t by rw [← mul_add, hjj', mul_comm])
        linarith
      rw [hexp, zpow_sub, zpow_mul, hω1, one_zpow, inv_one, mul_one, zpow_natCast,
        Units.val_pow_eq_pow_val, ← teichmullerMulChar_coe_unit, ZMod.coe_unitOfCoprime]
    have hfr_eq : moritaGamma (ofRat (Int.fract (-(t * j : ℚ) / (p - 1))) hfr) =
        moritaGamma (ofRat (Int.fract ((t * j' : ℚ) / (p - 1))) hfr') :=
      moritaGamma_ofRat_congr (by
        have hrew : (t * j' : ℚ) / (p - 1) = (-(t * j : ℚ) / (p - 1)) + (t : ℤ) := by
          calc (t * j' : ℚ) / (p - 1) = (t : ℚ) * ((j' : ℚ) / (p - 1)) := by ring
            _ = (-(t * j : ℚ) / (p - 1)) + (t : ℤ) := by rw [hj'_div]; push_cast; ring
        rw [hrew, Int.fract_add_intCast])
    have hrange : Finset.range t = insert 0 (Finset.Ico 1 t) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hpow, hfr_eq, hpos_spec, hrange, hIcc, Finset.prod_insert (by simp),
      Finset.prod_insert (by simp)]
    congr 1
    · exact moritaGamma_ofRat_congr
        (by rw [Nat.cast_zero, zero_div, zero_add, div_self ht_ne, hj'_div])
    · refine Finset.prod_congr rfl fun h _ ↦ moritaGamma_ofRat_congr ?_
      rw [hj'_div, show (h : ℚ) / t + (1 - (j : ℚ) / (p - 1)) =
        ((h : ℚ) / t - (j : ℚ) / (p - 1)) + (1 : ℤ) by push_cast; ring, Int.fract_add_intCast]

private lemma not_dvd_six_of_three_lt (hp3 : 3 < p) : ¬ p ∣ 6 := fun hdvd ↦ by
  rcases hp.out.dvd_mul.mp (show p ∣ 2 * 3 from hdvd) with h2 | h3
  · have := Nat.le_of_dvd (by omega) h2; omega
  · have := Nat.le_of_dvd (by omega) h3; omega

omit hp in
private lemma not_dvd_three_of_three_lt (hp3 : 3 < p) : ¬ p ∣ 3 := fun hd ↦ by
  have := Nat.le_of_dvd (by omega) hd; omega

/-- **Sextic/cubic identity for Morita's `p`-adic Gamma function**: for every prime `p > 3`,
`Γ_p(1 / 6) * Γ_p(5 / 6) = (3 / p) * (Γ_p(1 / 3) * Γ_p(2 / 3))` in `ℤ_[p]`. -/
theorem moritaGamma_sixth_mul_five_sixths_eq (hp3 : 3 < p)
    (h16 : ¬ p ∣ (1 / 6 : ℚ).den := by
      simpa using not_dvd_den_div_natCast (not_dvd_den_natCast 1) (not_dvd_six_of_three_lt hp3))
    (h56 : ¬ p ∣ (5 / 6 : ℚ).den := by
      simpa using not_dvd_den_div_natCast (not_dvd_den_natCast 5) (not_dvd_six_of_three_lt hp3))
    (h13 : ¬ p ∣ (1 / 3 : ℚ).den := by
      simpa using not_dvd_den_div_natCast (not_dvd_den_natCast 1) (not_dvd_three_of_three_lt hp3))
    (h23 : ¬ p ∣ (2 / 3 : ℚ).den := by
      simpa using not_dvd_den_div_natCast (not_dvd_den_natCast 2) (not_dvd_three_of_three_lt hp3)) :
    moritaGamma (ofRat (1 / 6) h16) * moritaGamma (ofRat (5 / 6) h56) =
      (quadraticChar (ZMod p) 3 : ℤ_[p]) *
        (moritaGamma (ofRat (1 / 3) h13) * moritaGamma (ofRat (2 / 3) h23)) := by
  have hp2 : p ≠ 2 := by omega
  have ht3 : ¬ p ∣ 3 := not_dvd_three_of_three_lt hp3
  set j : ℕ := (p - 1) / 2
  have hj_pos : 0 < j := by omega
  have hj_mul : 2 * j = p - 1 := (mul_comm 2 j).trans
    (Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.Odd.sub_odd (hp.out.odd_of_ne_two hp2) odd_one)))
  have hj_div : (j : ℚ) / ((p : ℚ) - 1) = 1 / 2 := by
    have hj_ne_q : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hj_pos.ne'
    have h2j : (2 : ℚ) * (j : ℚ) = (p : ℚ) - 1 := by
      have hq : ((2 * j : ℕ) : ℚ) = ((p - 1 : ℕ) : ℚ) := by exact_mod_cast hj_mul
      rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at hq
    rw [← h2j]; field_simp
  have hspec := moritaGamma_fract_mul_div_sub_one (p := p) (t := 3) (j := j) (by omega) ht3
    (by omega)
  rw [show Finset.Ico (1 : ℕ) 3 = {1, 2} by decide, show Finset.range 3 = {0, 1, 2} by decide,
    Finset.prod_pair (by decide), Finset.prod_insert (by decide),
    Finset.prod_pair (by decide)] at hspec
  have hhalf_den : ¬ p ∣ (1 / 2 : ℚ).den := not_dvd_den_div_natCast (p := p) (not_dvd_den_natCast 1)
    (m := 2) fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega
  have h3_ne0 : (3 : ZMod p) ≠ 0 := fun h0 ↦ ht3 ((ZMod.natCast_eq_zero_iff 3 p).mp h0)
  have hω3 : (teichmullerMulChar p (3 : ℕ)) ^ (3 * j) = (quadraticChar (ZMod p) 3 : ℤ_[p]) := by
    have hpow : (teichmullerMulChar p 3) ^ (3 * j) = ((teichmullerMulChar p ^ j) 3) ^ 3 := by
      rw [MulChar.pow_apply' _ hj_pos.ne', ← pow_mul, mul_comm]
    rw [Nat.cast_ofNat, hpow, teichmullerMulChar_pow_half hp2 3, ← Int.cast_pow,
      show 3 = 2 + 1 by rfl, pow_add, pow_one, quadraticChar_sq_one h3_ne0, one_mul]
  rw [hω3,
    moritaGamma_ofRat_congr (q₁ := Int.fract (((3 : ℕ) * (j : ℚ)) / (p - 1))) (h₂ := hhalf_den) (by
      rw [show ((3 : ℕ) * (j : ℚ)) / (p - 1) = 3 * ((j : ℚ) / (p - 1)) by push_cast; ring, hj_div,
        show (3 : ℚ) * (1 / 2) = 1 / 2 + (1 : ℤ) by norm_num, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩),
    moritaGamma_ofRat_congr (q₁ := Int.fract (((0 : ℕ) : ℚ) / (3 : ℕ) + (j : ℚ) / (p - 1)))
      (h₂ := hhalf_den) (by rw [hj_div]; norm_num),
    moritaGamma_ofRat_congr (q₁ := Int.fract (((1 : ℕ) : ℚ) / (3 : ℕ) + (j : ℚ) / (p - 1)))
      (h₂ := h56) (by rw [hj_div, show ((1 : ℕ) : ℚ) / (3 : ℕ) + 1 / 2 = 5 / 6 by norm_num]
                      exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩),
    moritaGamma_ofRat_congr (q₁ := Int.fract (((2 : ℕ) : ℚ) / (3 : ℕ) + (j : ℚ) / (p - 1)))
      (h₂ := h16) (by
        rw [hj_div, show ((2 : ℕ) : ℚ) / (3 : ℕ) + 1 / 2 = 1 / 6 + (1 : ℤ) by norm_num,
          Int.fract_add_intCast]; exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩),
    moritaGamma_ofRat_congr (q₁ := ((1 : ℕ) : ℚ) / (3 : ℕ)) (h₂ := h13) (by norm_num),
    moritaGamma_ofRat_congr (q₁ := ((2 : ℕ) : ℚ) / (3 : ℕ)) (h₂ := h23) (by norm_num)] at hspec
  apply (isUnit_moritaGamma (ofRat (1 / 2) hhalf_den)).mul_left_cancel
  linear_combination -hspec

end MoritaMultiplication

/-! ### 5. Concrete `5`-adic Verification and Sharpness of `¬ p ∣ m` -/

section NonVacuityAndSharpness

open GrossKoblitz

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Concrete `5`-adic verification (`p = 5`, `m = 2`, `r = 2`)**: `Γ_5(1 / 4) * Γ_5(3 / 4)`
equals both `(teichmullerMulChar 5 2) ^ 2 * Γ_5(1 / 2) ^ 2` and `1`, with
`(teichmullerMulChar 5 2) ^ 2 = -1`. -/
theorem moritaGamma_five_fourth_mul_three_fourths
    (h14 : ¬ 5 ∣ (1 / 4 : ℚ).den := by
      simpa using not_dvd_den_div_natCast (p := 5) (not_dvd_den_natCast 1) (m := 4) (by decide))
    (h34 : ¬ 5 ∣ (3 / 4 : ℚ).den := by
      simpa using not_dvd_den_div_natCast (p := 5) (not_dvd_den_natCast 3) (m := 4) (by decide))
    (h12 : ¬ 5 ∣ (1 / 2 : ℚ).den := by
      simpa using not_dvd_den_div_natCast (p := 5) (not_dvd_den_natCast 1) (m := 2) (by decide)) :
    moritaGamma (p := 5) (ofRat (1 / 4) h14) * moritaGamma (p := 5) (ofRat (3 / 4) h34) =
      (teichmullerMulChar 5 2) ^ 2 * moritaGamma (p := 5) (ofRat (1 / 2) h12) ^ 2 ∧
    (teichmullerMulChar 5 2) ^ 2 = (-1 : ℤ_[5]) ∧
    moritaGamma (p := 5) (ofRat (1 / 4) h14) * moritaGamma (p := 5) (ofRat (3 / 4) h34) = 1 := by
  have hmult := prod_moritaGamma_div_sub_one_eq_teichmullerMulChar_pow (p := 5) (m := 2) (r := 2)
    (by decide) (by decide) (by decide)
  rw [show Finset.range 2 = {0, 1} by decide, show Finset.Ico 1 2 = {1} by decide,
    Finset.prod_pair (by decide), Finset.prod_singleton,
    moritaGamma_ofRat_congr (p := 5) (q₁ := (((2 : ℕ) : ℚ) / ((5 : ℕ) - 1) + (0 : ℕ)) / (2 : ℕ))
      (h₂ := h14) (by norm_num),
    moritaGamma_ofRat_congr (p := 5) (q₁ := (((2 : ℕ) : ℚ) / ((5 : ℕ) - 1) + (1 : ℕ)) / (2 : ℕ))
      (h₂ := h34) (by norm_num),
    moritaGamma_ofRat_congr (p := 5) (q₁ := ((2 : ℕ) : ℚ) / ((5 : ℕ) - 1))
      (h₂ := h12) (by norm_num),
    moritaGamma_ofRat_congr (p := 5) (q₁ := ((1 : ℕ) : ℚ) / (2 : ℕ)) (h₂ := h12) (by norm_num),
    Nat.cast_ofNat] at hmult
  have hω2 : (teichmullerMulChar 5 2) ^ 2 = (-1 : ℤ_[5]) := by
    have h := teichmullerMulChar_pow_half (p := 5) (by decide) 2
    rw [show (5 - 1) / 2 = 2 by decide, MulChar.pow_apply' _ (by decide)] at h
    rw [h, show quadraticChar (ZMod 5) 2 = -1 by decide, Int.cast_neg, Int.cast_one]
  have hrefl : moritaGamma (p := 5) (ofRat (1 / 4) h14) *
      moritaGamma (p := 5) (ofRat (3 / 4) h34) = 1 := by
    have hsub : 1 - ofRat (p := 5) (1 / 4) h14 = ofRat (3 / 4) h34 := by
      rw [← ofRat_one (p := 5), ← ofRat_sub]; exact ofRat_inj.mpr (by norm_num)
    rw [← hsub, moritaGamma_mul_one_sub (by decide)]
    have happr : (ofRat (p := 5) (1 / 4) h14).appr 1 = 4 := by
      rw [appr_eq_iff_norm_sub_le _ (by decide : 4 < 5 ^ 1), norm_le_pow_iff_mem_span_pow,
        pow_one, Ideal.mem_span_singleton]
      have h4 : ((4 : ℕ) : ℤ_[5]) * ofRat (1 / 4) h14 = 1 := by
        rw [← ofRat_natCast 4, ← ofRat_mul, ← ofRat_one]; exact ofRat_inj.mpr (by norm_num)
      refine ⟨ofRat (1 / 4) h14 - 1, ?_⟩; push_cast at h4 ⊢; linear_combination -h4
    rw [moritaReflectionRep_def, happr]; norm_num
  exact ⟨by linear_combination hmult, hω2, hrefl⟩

/-- **Sharpness of `¬ p ∣ m` in Morita's multiplication formula**: whenever `p ∣ m` and `1 ≤ r`,
`(teichmullerMulChar p m) ^ r = 0` while every product of `moritaGamma` values is a `p`-adic unit,
so no assignment of arguments in `ℤ_[p]` can satisfy the `(teichmullerMulChar p m) ^ r` identity. -/
theorem prod_moritaGamma_ne_teichmullerMulChar_pow_of_dvd {p m r : ℕ} [Fact p.Prime]
    (hm : p ∣ m) (hr : 1 ≤ r) (f : ℕ → ℤ_[p]) (z : ℤ_[p]) (g : ℕ → ℤ_[p]) :
    (∏ h ∈ Finset.range m, moritaGamma (f h)) ≠
      (teichmullerMulChar p m) ^ r * moritaGamma z * ∏ h ∈ Finset.Ico 1 m, moritaGamma (g h) := by
  have hm0 : (m : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff m p).mpr hm
  rw [hm0, teichmullerMulChar_zero, zero_pow (by omega), zero_mul, zero_mul]
  exact Finset.prod_ne_zero_iff.mpr fun h _ ↦ (isUnit_moritaGamma (f h)).ne_zero
end NonVacuityAndSharpness
end PaperLib.PadicInt
end
