module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Residue

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Tame Discrete Valuation Symbol and Steinberg Compatibility

For a field `F` equipped with a multiplicative `ℤ`-valuation `v : Valuation F ℤᵐ⁰`, the **tame
symbol** sends `a, b : Fˣ` to the residue class in `(IsLocalRing.ResidueField v.valuationSubring)ˣ`
of the valuation-zero unit `(-1) ^ (v.ord a * v.ord b) * a ^ v.ord b * b ^ (-v.ord a)`.

Following J. Milnor (*Introduction to Algebraic K-Theory*, Section 11, Lemma 11.4 and Theorem 11.6)
and J. Tate (*Inventiones Mathematicae* 36, 1976), this module constructs the tame symbol for
arbitrary `ℤᵐ⁰`-valued valuations, proves its bimultiplicative calculus, skew-symmetry, uniformizer
surjectivity, and Steinberg compatibility `∂_v(a, 1 - a) = 1`, specializes it to curve places
`TauCeti.Place k F` and constant-field norms with bridges to `TauCeti.Place.normResidueOrOne` and
principal-divisor support finiteness, constructs the `p`-adic tame symbol `ℚˣ → ℚˣ → (ZMod p)ˣ`,
and proves on `ℚ` at `p = 3`, `a = 1 / 3` that omitting `(-1) ^ (v.ord a * v.ord b)` breaks the
Steinberg relation.

## Main declarations

* `Algebra.KTheory.valuationResidueUnit`, `Algebra.KTheory.tameUnit`,
  `Algebra.KTheory.ord_tameUnit`: residue units of valuation-zero elements and the signed tame unit.
* `Algebra.KTheory.valuationTameSymbol`, `Algebra.KTheory.valuationTameSymbolHomLeft`,
  `Algebra.KTheory.valuationTameSymbolHomRight`: the tame symbol and its partial homomorphisms.
* `Algebra.KTheory.valuationTameSymbol_neg_self`, `Algebra.KTheory.valuationTameSymbol_symm`,
  `Algebra.KTheory.valuationTameSymbol_surjective_of_ord_eq_one`,
  `Algebra.KTheory.valuationTameSymbol_one_sub`: Steinberg identity, skew-symmetry, uniformizer
  surjectivity, and Milnor's Lemma 11.4 (`∂_v(a, 1 - a) = 1`).
* `Algebra.KTheory.placeTameSymbol`, `Algebra.KTheory.normPlaceTameSymbol`,
  `Algebra.KTheory.normPlaceTameSymbol_of_ord_left_eq_zero`,
  `Algebra.KTheory.normPlaceTameSymbol_of_ord_right_eq_zero`,
  `Algebra.KTheory.normPlaceTameSymbol_eq_div_of_ord_eq_zero_or`,
  `Algebra.KTheory.support_placeTameSymbol_subset`: curve-place tame symbols, norm-residue bridges,
  and finiteness of place support.
* `Algebra.KTheory.padicValuationZ`, `Algebra.KTheory.padicResidueFieldRingEquiv`,
  `Algebra.KTheory.padicTameSymbol`, `Algebra.KTheory.padicTameSymbol_surjective`,
  `Algebra.KTheory.finite_primes_padicTameSymbol_ne_one`,
  `Algebra.KTheory.unsignedTameSymbol_not_steinberg`: the `p`-adic tame symbol onto `(ZMod p)ˣ`
  (Milnor, Theorem 11.6) and the `p = 3` unsigned counterexample.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72, Princeton
  University Press, 1971, Section 11 (Lemma 11.4 and Theorem 11.6).
* J. Tate, *Relations between K₂ and Galois cohomology*, Inventiones Mathematicae 36 (1976),
  257–274.
-/

public section
open scoped WithZero
namespace PaperLib.Algebra.KTheory

/-! ### 1. Residue units and the signed tame unit of a discrete valuation -/
section ValuationUnits
variable {F : Type*} [Field F]

/-- A unit of `F` has multiplicative valuation `1` if and only if its additive order is `0`. -/
theorem valuation_eq_one_iff_ord_eq_zero (v : Valuation F ℤᵐ⁰) (u : Fˣ) :
    v (u : F) = 1 ↔ v.ord (u : F) = 0 := by
  rw [v.ord_eq_iff_valuation_eq_exp_neg (v.ne_zero_iff.mpr u.ne_zero), neg_zero, WithZero.exp_zero]

/-- Every unit of `F` of additive order zero belongs to `v.valuationSubring.unitGroup`. -/
theorem mem_unitGroup_of_ord_eq_zero (v : Valuation F ℤᵐ⁰) {u : Fˣ}
    (hu : v.ord (u : F) = 0) : u ∈ v.valuationSubring.unitGroup :=
  (Valuation.mem_unitGroup_iff F v u).mpr ((valuation_eq_one_iff_ord_eq_zero v u).mpr hu)

/-- The unit `-1 : Fˣ` always has valuation order zero. -/
theorem ord_neg_one_unit (v : Valuation F ℤᵐ⁰) : v.ord ((-1 : Fˣ) : F) = 0 := by
  rw [Units.val_neg, Units.val_one, v.ord_neg, v.ord_one]

private theorem ord_units_mul (v : Valuation F ℤᵐ⁰) (a b : Fˣ) :
    v.ord ((a * b : Fˣ) : F) = v.ord (a : F) + v.ord (b : F) := by
  rw [Units.val_mul]
  exact v.ord_mul (v.ne_zero_iff.mpr a.ne_zero) (v.ne_zero_iff.mpr b.ne_zero)

theorem ord_units_mul_eq_zero (v : Valuation F ℤᵐ⁰) {a b : Fˣ}
    (ha : v.ord (a : F) = 0) (hb : v.ord (b : F) = 0) : v.ord ((a * b : Fˣ) : F) = 0 := by
  rw [ord_units_mul, ha, hb, add_zero]

theorem ord_units_inv_eq_zero (v : Valuation F ℤᵐ⁰) {a : Fˣ}
    (ha : v.ord (a : F) = 0) : v.ord ((a⁻¹ : Fˣ) : F) = 0 := by
  rw [Units.val_inv_eq_inv_val, v.ord_inv, ha, neg_zero]

theorem ord_units_zpow_eq_zero (v : Valuation F ℤᵐ⁰) {a : Fˣ}
    (ha : v.ord (a : F) = 0) (n : ℤ) : v.ord ((a ^ n : Fˣ) : F) = 0 := by
  rw [Units.val_zpow_eq_zpow_val, v.ord_zpow, ha, mul_zero]

/-- The residue-field unit attached to an element `u : Fˣ` of valuation order zero. -/
noncomputable def valuationResidueUnit (v : Valuation F ℤᵐ⁰) (u : Fˣ)
    (hu : v.ord (u : F) = 0) : (IsLocalRing.ResidueField v.valuationSubring)ˣ :=
  v.valuationSubring.unitGroupToResidueFieldUnits ⟨u, mem_unitGroup_of_ord_eq_zero v hu⟩

@[simp] theorem coe_valuationResidueUnit (v : Valuation F ℤᵐ⁰) (u : Fˣ) (hu : v.ord (u : F) = 0) :
    (valuationResidueUnit v u hu : IsLocalRing.ResidueField v.valuationSubring) =
      IsLocalRing.residue v.valuationSubring
        ⟨(u : F), (v.mem_valuationSubring_iff_ord_nonneg).mpr hu.ge⟩ := by rfl

theorem valuationResidueUnit_congr (v : Valuation F ℤᵐ⁰) {u₁ u₂ : Fˣ} (h : u₁ = u₂)
    (hu₁ : v.ord (u₁ : F) = 0) (hu₂ : v.ord (u₂ : F) = 0) :
    valuationResidueUnit v u₁ hu₁ = valuationResidueUnit v u₂ hu₂ := by
  subst h
  rfl

@[simp] theorem valuationResidueUnit_one (v : Valuation F ℤᵐ⁰) :
    valuationResidueUnit v 1 (v.ord_one) = 1 :=
  map_one v.valuationSubring.unitGroupToResidueFieldUnits

theorem valuationResidueUnit_mul (v : Valuation F ℤᵐ⁰) {u₁ u₂ : Fˣ}
    (hu₁ : v.ord (u₁ : F) = 0) (hu₂ : v.ord (u₂ : F) = 0) :
    valuationResidueUnit v (u₁ * u₂) (ord_units_mul_eq_zero v hu₁ hu₂) =
      valuationResidueUnit v u₁ hu₁ * valuationResidueUnit v u₂ hu₂ :=
  map_mul v.valuationSubring.unitGroupToResidueFieldUnits
    ⟨u₁, mem_unitGroup_of_ord_eq_zero v hu₁⟩ ⟨u₂, mem_unitGroup_of_ord_eq_zero v hu₂⟩

theorem valuationResidueUnit_inv (v : Valuation F ℤᵐ⁰) {u : Fˣ} (hu : v.ord (u : F) = 0) :
    valuationResidueUnit v u⁻¹ (ord_units_inv_eq_zero v hu) = (valuationResidueUnit v u hu)⁻¹ :=
  map_inv v.valuationSubring.unitGroupToResidueFieldUnits ⟨u, mem_unitGroup_of_ord_eq_zero v hu⟩

theorem valuationResidueUnit_zpow (v : Valuation F ℤᵐ⁰) {u : Fˣ}
    (hu : v.ord (u : F) = 0) (n : ℤ) :
    valuationResidueUnit v (u ^ n) (ord_units_zpow_eq_zero v hu n) =
      valuationResidueUnit v u hu ^ n :=
  map_zpow v.valuationSubring.unitGroupToResidueFieldUnits ⟨u, mem_unitGroup_of_ord_eq_zero v hu⟩ n

/-- Every unit of the residue field lifts to an element `u : Fˣ` of valuation order zero. -/
theorem valuationResidueUnit_surjective (v : Valuation F ℤᵐ⁰)
    (r : (IsLocalRing.ResidueField v.valuationSubring)ˣ) :
    ∃ u : Fˣ, ∃ hu : v.ord (u : F) = 0, valuationResidueUnit v u hu = r := by
  obtain ⟨⟨u, hu_mem⟩, hr⟩ := v.valuationSubring.surjective_unitGroupToResidueFieldUnits r
  rw [Valuation.mem_unitGroup_iff, valuation_eq_one_iff_ord_eq_zero] at hu_mem
  exact ⟨u, hu_mem, hr⟩

/-- Any principal unit `u : Fˣ` satisfying `v (u - 1) < 1` has valuation order zero. -/
theorem ord_eq_zero_of_valuation_sub_one_lt_one (v : Valuation F ℤᵐ⁰) {u : Fˣ}
    (h : v ((u : F) - 1) < 1) : v.ord (u : F) = 0 := by
  rw [← valuation_eq_one_iff_ord_eq_zero]
  have h1 : v (((u : F) - 1) + 1) = 1 := by
    rw [add_comm, v.map_one_add_of_lt h]
  rwa [sub_add_cancel] at h1

/-- Principal units map to `1` in the residue-field unit group. -/
theorem valuationResidueUnit_eq_one_of_valuation_sub_one_lt_one (v : Valuation F ℤᵐ⁰) {u : Fˣ}
    (h : v ((u : F) - 1) < 1) (hu : v.ord (u : F) = 0) : valuationResidueUnit v u hu = 1 := by
  ext
  rw [coe_valuationResidueUnit, Units.val_one, ← map_one (IsLocalRing.residue v.valuationSubring),
    ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  exact h

theorem valuationResidueUnit_eq_one_iff (v : Valuation F ℤᵐ⁰) {u : Fˣ} (hu : v.ord (u : F) = 0) :
    valuationResidueUnit v u hu = 1 ↔ v ((u : F) - 1) < 1 := by
  rw [Units.ext_iff, coe_valuationResidueUnit, Units.val_one,
    ← map_one (IsLocalRing.residue v.valuationSubring), ← sub_eq_zero, ← map_sub,
    IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
  rfl

private theorem even_mul_sub_one (n : ℤ) : Even (n * (n - 1)) := by
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k - 1), by ring⟩
  · exact ⟨(2 * k + 1) * k, by ring⟩

private theorem neg_one_zpow_mul_sub_one (n : ℤ) : (-1 : Fˣ) ^ (n * (n - 1)) = 1 := by
  obtain ⟨k, hk⟩ := even_mul_sub_one n
  rw [hk, ← two_mul, zpow_mul]
  simp

private theorem neg_one_zpow_neg (n : ℤ) : (-1 : Fˣ) ^ (-n) = (-1 : Fˣ) ^ n := by
  rw [zpow_neg, ← inv_zpow]
  have hinv : (-1 : Fˣ)⁻¹ = (-1 : Fˣ) := Units.ext (by simp)
  rw [hinv]

/-- **The signed tame unit** `(-1) ^ (v.ord a * v.ord b) * a ^ v.ord b * b ^ (-v.ord a)` in `Fˣ`
attached to `v : Valuation F ℤᵐ⁰` and `a, b : Fˣ` (Milnor, Section 11). -/
noncomputable def tameUnit (v : Valuation F ℤᵐ⁰) (a b : Fˣ) : Fˣ :=
  (-1 : Fˣ) ^ (v.ord (a : F) * v.ord (b : F)) * a ^ v.ord (b : F) * b ^ (-v.ord (a : F))

theorem tameUnit_def (v : Valuation F ℤᵐ⁰) (a b : Fˣ) :
    tameUnit v a b =
      (-1 : Fˣ) ^ (v.ord (a : F) * v.ord (b : F)) * a ^ v.ord (b : F) * b ^ (-v.ord (a : F)) := by
  rfl

/-- The signed tame unit `tameUnit v a b` always has valuation order `0`. -/
theorem ord_tameUnit (v : Valuation F ℤᵐ⁰) (a b : Fˣ) : v.ord (tameUnit v a b : F) = 0 := by
  rw [tameUnit_def, ord_units_mul, ord_units_mul, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, v.ord_zpow, v.ord_zpow, v.ord_zpow,
    ord_neg_one_unit]
  ring

/-- Because `tameUnit v a b` has order zero, `(tameUnit v a b : F) ∈ v.valuationSubring`. -/
theorem coe_tameUnit_mem_valuationSubring (v : Valuation F ℤᵐ⁰) (a b : Fˣ) :
    (tameUnit v a b : F) ∈ v.valuationSubring :=
  (v.mem_valuationSubring_iff_ord_nonneg).mpr (ord_tameUnit v a b).ge

/-- The inverse of `tameUnit v a b` also lies in `v.valuationSubring`. -/
theorem coe_inv_tameUnit_mem_valuationSubring (v : Valuation F ℤᵐ⁰) (a b : Fˣ) :
    ((tameUnit v a b)⁻¹ : Fˣ).1 ∈ v.valuationSubring :=
  (v.mem_valuationSubring_iff_ord_nonneg).mpr (ord_units_inv_eq_zero v (ord_tameUnit v a b)).ge

theorem tameUnit_mul_left (v : Valuation F ℤᵐ⁰) (a₁ a₂ b : Fˣ) :
    tameUnit v (a₁ * a₂) b = tameUnit v a₁ b * tameUnit v a₂ b := by
  rw [tameUnit_def, tameUnit_def, tameUnit_def, ord_units_mul, add_mul, zpow_add, mul_zpow,
    neg_add, zpow_add, mul_mul_mul_comm ((-1 : Fˣ) ^ _) ((-1 : Fˣ) ^ _),
    mul_mul_mul_comm (_ * _) (_ * _)]

theorem tameUnit_mul_right (v : Valuation F ℤᵐ⁰) (a b₁ b₂ : Fˣ) :
    tameUnit v a (b₁ * b₂) = tameUnit v a b₁ * tameUnit v a b₂ := by
  rw [tameUnit_def, tameUnit_def, tameUnit_def, ord_units_mul, mul_add, zpow_add, zpow_add,
    mul_zpow, mul_mul_mul_comm ((-1 : Fˣ) ^ _) ((-1 : Fˣ) ^ _),
    mul_mul_mul_comm (_ * _) (_ * _)]

@[simp] theorem tameUnit_one_left (v : Valuation F ℤᵐ⁰) (b : Fˣ) : tameUnit v 1 b = 1 := by
  simp [tameUnit_def]

@[simp] theorem tameUnit_one_right (v : Valuation F ℤᵐ⁰) (a : Fˣ) : tameUnit v a 1 = 1 := by
  simp [tameUnit_def]

theorem tameUnit_inv_left (v : Valuation F ℤᵐ⁰) (a b : Fˣ) :
    tameUnit v a⁻¹ b = (tameUnit v a b)⁻¹ := by
  apply mul_left_cancel (a := tameUnit v a b)
  rw [← tameUnit_mul_left, mul_inv_cancel, tameUnit_one_left, mul_inv_cancel]

theorem tameUnit_inv_right (v : Valuation F ℤᵐ⁰) (a b : Fˣ) :
    tameUnit v a b⁻¹ = (tameUnit v a b)⁻¹ := by
  apply mul_left_cancel (a := tameUnit v a b)
  rw [← tameUnit_mul_right, mul_inv_cancel, tameUnit_one_right, mul_inv_cancel]

theorem tameUnit_zpow_left (v : Valuation F ℤᵐ⁰) (a b : Fˣ) (n : ℤ) :
    tameUnit v (a ^ n) b = tameUnit v a b ^ n :=
  map_zpow (MonoidHom.mk' (fun x ↦ tameUnit v x b) fun x y ↦ tameUnit_mul_left v x y b) a n

theorem tameUnit_zpow_right (v : Valuation F ℤᵐ⁰) (a b : Fˣ) (n : ℤ) :
    tameUnit v a (b ^ n) = tameUnit v a b ^ n :=
  map_zpow (MonoidHom.mk' (fun y ↦ tameUnit v a y) fun x y ↦ tameUnit_mul_right v a x y) b n

theorem tameUnit_symm (v : Valuation F ℤᵐ⁰) (a b : Fˣ) :
    tameUnit v b a = (tameUnit v a b)⁻¹ := by
  rw [tameUnit_def, tameUnit_def, mul_inv_rev, mul_inv_rev, ← zpow_neg, ← zpow_neg, ← zpow_neg,
    neg_neg, neg_one_zpow_neg, mul_comm (v.ord (b : F)) (v.ord (a : F))]
  simp only [mul_assoc, mul_comm]

/-- Steinberg identity `{a, -a} = 1` at the `tameUnit` level in `Fˣ`. -/
@[simp]
theorem tameUnit_neg_self (v : Valuation F ℤᵐ⁰) (a : Fˣ) : tameUnit v a (-a) = 1 := by
  have hneg : (-a : Fˣ) = (-1 : Fˣ) * a := by
    ext
    simp
  have hord : v.ord ((-a : Fˣ) : F) = v.ord (a : F) := by rw [Units.val_neg, v.ord_neg]
  set n := v.ord (a : F)
  rw [tameUnit_def, hord, hneg, mul_zpow,
    mul_mul_mul_comm ((-1 : Fˣ) ^ (n * n)) (a ^ n) ((-1 : Fˣ) ^ (-n)) (a ^ (-n)),
    ← zpow_add, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  have hexp : n * n + -n = n * (n - 1) := by ring
  rw [hexp]
  exact neg_one_zpow_mul_sub_one n

theorem tameUnit_self (v : Valuation F ℤᵐ⁰) (a : Fˣ) :
    tameUnit v a a = (-1 : Fˣ) ^ v.ord (a : F) := by
  have ha : a = (-1 : Fˣ) * (-a) := by
    ext
    simp
  conv_lhs => rw [show tameUnit v a a = tameUnit v a ((-1 : Fˣ) * (-a)) by rw [← ha]]
  rw [tameUnit_mul_right, tameUnit_neg_self, mul_one, tameUnit_def, ord_neg_one_unit, mul_zero,
    zpow_zero, zpow_zero, one_mul, one_mul, neg_one_zpow_neg]

theorem tameUnit_of_ord_left_eq_zero {v : Valuation F ℤᵐ⁰} {a : Fˣ}
    (ha : v.ord (a : F) = 0) (b : Fˣ) : tameUnit v a b = a ^ v.ord (b : F) := by
  simp [tameUnit_def, ha]

theorem tameUnit_of_ord_right_eq_zero {v : Valuation F ℤᵐ⁰} (a : Fˣ) {b : Fˣ}
    (hb : v.ord (b : F) = 0) : tameUnit v a b = b ^ (-v.ord (a : F)) := by
  simp [tameUnit_def, hb]

theorem tameUnit_of_ord_eq_zero {v : Valuation F ℤᵐ⁰} {a b : Fˣ}
    (ha : v.ord (a : F) = 0) (hb : v.ord (b : F) = 0) : tameUnit v a b = 1 := by
  simp [tameUnit_def, ha, hb]

end ValuationUnits

/-! ### 2. The tame discrete valuation symbol and Steinberg compatibility -/

section ValuationTameSymbol

variable {F : Type*} [Field F]

/-- **The tame discrete valuation symbol** `∂_v(a, b)` in
`(IsLocalRing.ResidueField v.valuationSubring)ˣ`, defined as the residue unit of `tameUnit v a b`
(Milnor, *Introduction to Algebraic K-Theory*, Section 11, Lemma 11.4). -/
noncomputable def valuationTameSymbol (v : Valuation F ℤᵐ⁰) (a b : Fˣ) :
    (IsLocalRing.ResidueField v.valuationSubring)ˣ :=
  valuationResidueUnit v (tameUnit v a b) (ord_tameUnit v a b)

@[simp] theorem coe_valuationTameSymbol (v : Valuation F ℤᵐ⁰) (a b : Fˣ) :
    (valuationTameSymbol v a b : IsLocalRing.ResidueField v.valuationSubring) =
      IsLocalRing.residue v.valuationSubring
        ⟨(tameUnit v a b : F), coe_tameUnit_mem_valuationSubring v a b⟩ := by rfl

theorem valuationTameSymbol_mul_left (v : Valuation F ℤᵐ⁰) (a₁ a₂ b : Fˣ) :
    valuationTameSymbol v (a₁ * a₂) b =
      valuationTameSymbol v a₁ b * valuationTameSymbol v a₂ b := by
  rw [valuationTameSymbol, valuationTameSymbol, valuationTameSymbol, ← valuationResidueUnit_mul]
  exact valuationResidueUnit_congr v (tameUnit_mul_left v a₁ a₂ b) _ _

theorem valuationTameSymbol_mul_right (v : Valuation F ℤᵐ⁰) (a b₁ b₂ : Fˣ) :
    valuationTameSymbol v a (b₁ * b₂) =
      valuationTameSymbol v a b₁ * valuationTameSymbol v a b₂ := by
  rw [valuationTameSymbol, valuationTameSymbol, valuationTameSymbol, ← valuationResidueUnit_mul]
  exact valuationResidueUnit_congr v (tameUnit_mul_right v a b₁ b₂) _ _

@[simp] theorem valuationTameSymbol_one_left (v : Valuation F ℤᵐ⁰) (b : Fˣ) :
    valuationTameSymbol v 1 b = 1 := by
  rw [valuationTameSymbol, ← valuationResidueUnit_one v]
  exact valuationResidueUnit_congr v (tameUnit_one_left v b) _ _

@[simp] theorem valuationTameSymbol_one_right (v : Valuation F ℤᵐ⁰) (a : Fˣ) :
    valuationTameSymbol v a 1 = 1 := by
  rw [valuationTameSymbol, ← valuationResidueUnit_one v]
  exact valuationResidueUnit_congr v (tameUnit_one_right v a) _ _

/-- `valuationTameSymbol` bundled as a multiplicative homomorphism in its first argument. -/
noncomputable def valuationTameSymbolHomLeft (v : Valuation F ℤᵐ⁰) (b : Fˣ) :
    Fˣ →* (IsLocalRing.ResidueField v.valuationSubring)ˣ where
  toFun a := valuationTameSymbol v a b
  map_one' := valuationTameSymbol_one_left v b
  map_mul' a₁ a₂ := valuationTameSymbol_mul_left v a₁ a₂ b

@[simp] theorem valuationTameSymbolHomLeft_apply (v : Valuation F ℤᵐ⁰) (b a : Fˣ) :
    valuationTameSymbolHomLeft v b a = valuationTameSymbol v a b := by rfl

/-- `valuationTameSymbol` bundled as a multiplicative homomorphism in its second argument. -/
noncomputable def valuationTameSymbolHomRight (v : Valuation F ℤᵐ⁰) (a : Fˣ) :
    Fˣ →* (IsLocalRing.ResidueField v.valuationSubring)ˣ where
  toFun b := valuationTameSymbol v a b
  map_one' := valuationTameSymbol_one_right v a
  map_mul' b₁ b₂ := valuationTameSymbol_mul_right v a b₁ b₂

@[simp] theorem valuationTameSymbolHomRight_apply (v : Valuation F ℤᵐ⁰) (a b : Fˣ) :
    valuationTameSymbolHomRight v a b = valuationTameSymbol v a b := by rfl

theorem valuationTameSymbol_inv_left (v : Valuation F ℤᵐ⁰) (a b : Fˣ) :
    valuationTameSymbol v a⁻¹ b = (valuationTameSymbol v a b)⁻¹ :=
  map_inv (valuationTameSymbolHomLeft v b) a

theorem valuationTameSymbol_inv_right (v : Valuation F ℤᵐ⁰) (a b : Fˣ) :
    valuationTameSymbol v a b⁻¹ = (valuationTameSymbol v a b)⁻¹ :=
  map_inv (valuationTameSymbolHomRight v a) b

theorem valuationTameSymbol_div_left (v : Valuation F ℤᵐ⁰) (a₁ a₂ b : Fˣ) :
    valuationTameSymbol v (a₁ / a₂) b =
      valuationTameSymbol v a₁ b / valuationTameSymbol v a₂ b :=
  map_div (valuationTameSymbolHomLeft v b) a₁ a₂

theorem valuationTameSymbol_div_right (v : Valuation F ℤᵐ⁰) (a b₁ b₂ : Fˣ) :
    valuationTameSymbol v a (b₁ / b₂) =
      valuationTameSymbol v a b₁ / valuationTameSymbol v a b₂ :=
  map_div (valuationTameSymbolHomRight v a) b₁ b₂

theorem valuationTameSymbol_zpow_left (v : Valuation F ℤᵐ⁰) (a b : Fˣ) (n : ℤ) :
    valuationTameSymbol v (a ^ n) b = valuationTameSymbol v a b ^ n :=
  map_zpow (valuationTameSymbolHomLeft v b) a n

theorem valuationTameSymbol_zpow_right (v : Valuation F ℤᵐ⁰) (a b : Fˣ) (n : ℤ) :
    valuationTameSymbol v a (b ^ n) = valuationTameSymbol v a b ^ n :=
  map_zpow (valuationTameSymbolHomRight v a) b n

/-- **Steinberg identity** `∂_v(a, -a) = 1` for the tame symbol. -/
@[simp]
theorem valuationTameSymbol_neg_self (v : Valuation F ℤᵐ⁰) (a : Fˣ) :
    valuationTameSymbol v a (-a) = 1 := by
  rw [valuationTameSymbol, ← valuationResidueUnit_one v]
  exact valuationResidueUnit_congr v (tameUnit_neg_self v a) _ _

/-- **Skew-symmetry** of the tame symbol: `∂_v(b, a) = ∂_v(a, b)⁻¹`. -/
theorem valuationTameSymbol_symm (v : Valuation F ℤᵐ⁰) (a b : Fˣ) :
    valuationTameSymbol v b a = (valuationTameSymbol v a b)⁻¹ := by
  rw [valuationTameSymbol, valuationTameSymbol, ← valuationResidueUnit_inv]
  exact valuationResidueUnit_congr v (tameUnit_symm v a b) _ _

theorem valuationTameSymbol_self (v : Valuation F ℤᵐ⁰) (a : Fˣ) :
    valuationTameSymbol v a a = valuationTameSymbol v a (-1) := by
  have ha : a = (-1 : Fˣ) * (-a) := by
    ext
    simp
  conv_lhs => rw [
    show valuationTameSymbol v a a = valuationTameSymbol v a ((-1 : Fˣ) * (-a)) by rw [← ha]]
  rw [valuationTameSymbol_mul_right, valuationTameSymbol_neg_self, mul_one]

theorem valuationTameSymbol_of_ord_left_eq_zero {v : Valuation F ℤᵐ⁰} {a : Fˣ}
    (ha : v.ord (a : F) = 0) (b : Fˣ) :
    valuationTameSymbol v a b = valuationResidueUnit v a ha ^ v.ord (b : F) := by
  rw [valuationTameSymbol, ← valuationResidueUnit_zpow v ha (v.ord (b : F))]
  exact valuationResidueUnit_congr v (tameUnit_of_ord_left_eq_zero ha b) _ _

theorem valuationTameSymbol_of_ord_right_eq_zero {v : Valuation F ℤᵐ⁰} (a : Fˣ) {b : Fˣ}
    (hb : v.ord (b : F) = 0) :
    valuationTameSymbol v a b = valuationResidueUnit v b hb ^ (-v.ord (a : F)) := by
  rw [valuationTameSymbol, ← valuationResidueUnit_zpow v hb (-v.ord (a : F))]
  exact valuationResidueUnit_congr v (tameUnit_of_ord_right_eq_zero a hb) _ _

theorem valuationTameSymbol_of_ord_eq_zero {v : Valuation F ℤᵐ⁰} {a b : Fˣ}
    (ha : v.ord (a : F) = 0) (hb : v.ord (b : F) = 0) : valuationTameSymbol v a b = 1 := by
  rw [valuationTameSymbol_of_ord_left_eq_zero ha b, hb, zpow_zero]

theorem valuationTameSymbol_unit_uniformizer {v : Valuation F ℤᵐ⁰} {u π : Fˣ}
    (hu : v.ord (u : F) = 0) (hπ : v.ord (π : F) = 1) :
    valuationTameSymbol v u π = valuationResidueUnit v u hu := by
  rw [valuationTameSymbol_of_ord_left_eq_zero hu π, hπ, zpow_one]

theorem valuationTameSymbol_uniformizer_unit {v : Valuation F ℤᵐ⁰} {u π : Fˣ}
    (hu : v.ord (u : F) = 0) (hπ : v.ord (π : F) = 1) :
    valuationTameSymbol v π u = (valuationResidueUnit v u hu)⁻¹ := by
  rw [valuationTameSymbol_of_ord_right_eq_zero π hu, hπ, zpow_neg_one]

theorem valuationTameSymbol_uniformizer_self {v : Valuation F ℤᵐ⁰} {π : Fˣ}
    (hπ : v.ord (π : F) = 1) :
    valuationTameSymbol v π π = valuationResidueUnit v (-1) (ord_neg_one_unit v) := by
  rw [valuationTameSymbol_self,
    valuationTameSymbol_of_ord_right_eq_zero π (ord_neg_one_unit v), hπ, zpow_neg_one,
    ← valuationResidueUnit_inv]
  refine valuationResidueUnit_congr v ?_ _ _
  ext
  simp

/-- At `π : Fˣ` of order `1`, `u ↦ valuationTameSymbol v u π` is surjective already on
`v.valuationSubring.unitGroup`. -/
theorem valuationTameSymbol_unitGroup_surjective_of_ord_eq_one {v : Valuation F ℤᵐ⁰} {π : Fˣ}
    (hπ : v.ord (π : F) = 1) :
    Function.Surjective (fun u : v.valuationSubring.unitGroup ↦ valuationTameSymbol v u.1 π) := by
  intro r
  obtain ⟨u, hu, rfl⟩ := valuationResidueUnit_surjective v r
  exact ⟨⟨u, mem_unitGroup_of_ord_eq_zero v hu⟩, valuationTameSymbol_unit_uniformizer hu hπ⟩

/-- At `π : Fˣ` of order `1`, `u ↦ valuationTameSymbol v u π` is surjective onto
`(IsLocalRing.ResidueField v.valuationSubring)ˣ`. -/
theorem valuationTameSymbol_surjective_of_ord_eq_one {v : Valuation F ℤᵐ⁰} {π : Fˣ}
    (hπ : v.ord (π : F) = 1) :
    Function.Surjective (fun u : Fˣ ↦ valuationTameSymbol v u π) := by
  intro r
  obtain ⟨u, hu⟩ := valuationTameSymbol_unitGroup_surjective_of_ord_eq_one hπ r
  exact ⟨u.1, hu⟩

private theorem valuationTameSymbol_one_sub_of_ord_pos (v : Valuation F ℤᵐ⁰) {a : Fˣ}
    (ha_pos : 0 < v.ord (a : F)) (ha : (1 : F) - a ≠ 0) :
    valuationTameSymbol v a (Units.mk0 ((1 : F) - a) ha) = 1 := by
  let b : Fˣ := Units.mk0 ((1 : F) - a) ha
  have hva : v (a : F) < 1 := by
    rw [v.valuation_eq_exp_neg_ord (v.ne_zero_iff.mpr a.ne_zero), ← WithZero.exp_zero,
      WithZero.exp_lt_exp]
    omega
  have hvb : v ((b : F) - 1) < 1 := by
    have hsub : (b : F) - 1 = -(a : F) := by simp [b]
    rw [hsub, v.map_neg]
    exact hva
  have hb_ord : v.ord (b : F) = 0 := ord_eq_zero_of_valuation_sub_one_lt_one v hvb
  rw [valuationTameSymbol_of_ord_right_eq_zero a hb_ord,
    valuationResidueUnit_eq_one_of_valuation_sub_one_lt_one v hvb hb_ord, one_zpow]

/-- **Steinberg relation for the tame symbol** (Milnor, *Introduction to Algebraic K-Theory*,
Lemma 11.4): for every `a : Fˣ` with `(1 : F) - a ≠ 0`, `valuationTameSymbol v a (1 - a) = 1`. -/
theorem valuationTameSymbol_one_sub (v : Valuation F ℤᵐ⁰) (a : Fˣ) (ha : (1 : F) - a ≠ 0) :
    valuationTameSymbol v a (Units.mk0 ((1 : F) - a) ha) = 1 := by
  rcases lt_trichotomy (v.ord (a : F)) 0 with ha_neg | ha_zero | ha_pos
  · have ha' : (1 : F) - ((a⁻¹ : Fˣ) : F) ≠ 0 := by
      intro h0
      rw [Units.val_inv_eq_inv_val] at h0
      have hainv : (1 : F) = (a : F)⁻¹ := sub_eq_zero.mp h0
      exact ha (sub_eq_zero.mpr (inv_eq_one.mp hainv.symm).symm)
    have hinv_pos : 0 < v.ord ((a⁻¹ : Fˣ) : F) := by
      rw [Units.val_inv_eq_inv_val, v.ord_inv]
      omega
    have hfac : Units.mk0 ((1 : F) - a) ha =
        (-a) * Units.mk0 ((1 : F) - ((a⁻¹ : Fˣ) : F)) ha' := by
      ext
      simp only [Units.val_mul, Units.val_neg, Units.val_mk0, Units.val_inv_eq_inv_val]
      rw [mul_sub, mul_one, neg_mul, mul_inv_cancel₀ a.ne_zero]
      ring
    have ha_inv_inv : a = (a⁻¹)⁻¹ := (inv_inv a).symm
    rw [hfac, valuationTameSymbol_mul_right, valuationTameSymbol_neg_self, one_mul]
    conv_lhs => rw [
      show valuationTameSymbol v a (Units.mk0 ((1 : F) - ((a⁻¹ : Fˣ) : F)) ha') =
        valuationTameSymbol v (a⁻¹)⁻¹ (Units.mk0 ((1 : F) - ((a⁻¹ : Fˣ) : F)) ha') by
        rw [← ha_inv_inv]]
    rw [valuationTameSymbol_inv_left,
      valuationTameSymbol_one_sub_of_ord_pos v hinv_pos ha', inv_one]
  · let b : Fˣ := Units.mk0 ((1 : F) - a) ha
    have hva : v (a : F) = 1 := (valuation_eq_one_iff_ord_eq_zero v a).mpr ha_zero
    have hvb_le : v (b : F) ≤ 1 := by
      calc v ((1 : F) - a) ≤ max (v 1) (v (a : F)) := v.map_sub 1 (a : F)
        _ = 1 := by rw [v.map_one, hva, max_self]
    have hb_nonneg : 0 ≤ v.ord (b : F) := (v.mem_valuationSubring_iff_ord_nonneg).mp hvb_le
    rcases eq_or_lt_of_le hb_nonneg with hb_zero | hb_pos
    · exact valuationTameSymbol_of_ord_eq_zero ha_zero hb_zero.symm
    · have hva_sub : v ((a : F) - 1) < 1 := by
        rw [v.map_sub_swap]
        change v (b : F) < 1
        rw [v.valuation_eq_exp_neg_ord (v.ne_zero_iff.mpr b.ne_zero), ← WithZero.exp_zero,
          WithZero.exp_lt_exp]
        omega
      rw [valuationTameSymbol_of_ord_left_eq_zero ha_zero b,
        valuationResidueUnit_eq_one_of_valuation_sub_one_lt_one v hva_sub ha_zero, one_zpow]
  · exact valuationTameSymbol_one_sub_of_ord_pos v ha_pos ha

/-- Symmetric Steinberg relation: if `(a : F) + b = 1`, then `valuationTameSymbol v a b = 1`. -/
theorem valuationTameSymbol_eq_one_of_add_eq_one (v : Valuation F ℤᵐ⁰) {a b : Fˣ}
    (hab : (a : F) + b = 1) : valuationTameSymbol v a b = 1 := by
  have hb_eq : (b : F) = (1 : F) - a := eq_sub_of_add_eq' hab
  have ha : (1 : F) - a ≠ 0 := by
    rw [← hb_eq]
    exact b.ne_zero
  have hb_unit : b = Units.mk0 ((1 : F) - a) ha := Units.ext hb_eq
  rw [hb_unit]
  exact valuationTameSymbol_one_sub v a ha

end ValuationTameSymbol

/-! ### 3. Curve place specialization, norm-tame symbol, and finiteness of support -/

section PlaceTameSymbol

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

theorem ord_place_tameUnit (P : TauCeti.Place k F) (a b : Fˣ) :
    P.ord (tameUnit P.valuation a b : F) = 0 := by
  rw [← P.ord_valuation]
  exact ord_tameUnit P.valuation a b

/-- Canonical ring isomorphism identifying the residue field of `P.valuation.valuationSubring`
with `P.ResidueField`. -/
noncomputable def placeResidueRingEquiv (P : TauCeti.Place k F) :
    IsLocalRing.ResidueField P.valuation.valuationSubring ≃+* P.ResidueField :=
  P.integers_def ▸ RingEquiv.refl (IsLocalRing.ResidueField P.integers)

private theorem ringEquiv_of_eq_residue {A B : ValuationSubring F} (h : A = B) (x : B) :
    (h ▸ RingEquiv.refl (IsLocalRing.ResidueField A) :
      IsLocalRing.ResidueField B ≃+* IsLocalRing.ResidueField A)
        (IsLocalRing.residue B x) =
      IsLocalRing.residue A ⟨(x : F), h ▸ x.2⟩ := by
  subst h
  rfl

private theorem map_valuationResidueUnit_eq_place_residueUnit (P : TauCeti.Place k F) (u : Fˣ)
    (hu : P.valuation.ord (u : F) = 0) :
    Units.mapEquiv (placeResidueRingEquiv P).toMulEquiv
      (valuationResidueUnit P.valuation u hu) =
      P.residueUnit u (by rwa [← P.ord_valuation]) := by
  ext
  simp only [Units.coe_mapEquiv, coe_valuationResidueUnit, TauCeti.Place.coe_residueUnit,
    placeResidueRingEquiv]
  exact ringEquiv_of_eq_residue P.integers_def _

/-- **The tame symbol at a place `P : TauCeti.Place k F`**, taking values in `P.ResidueFieldˣ`. -/
noncomputable def placeTameSymbol (P : TauCeti.Place k F) (a b : Fˣ) : P.ResidueFieldˣ :=
  P.residueUnit (tameUnit P.valuation a b) (ord_place_tameUnit P a b)

@[simp] theorem coe_placeTameSymbol (P : TauCeti.Place k F) (a b : Fˣ) :
    (placeTameSymbol P a b : P.ResidueField) =
      IsLocalRing.residue P.integers
        ⟨(tameUnit P.valuation a b : F),
          P.mem_integers_iff_ord_nonneg.mpr (ord_place_tameUnit P a b).ge⟩ :=
  P.coe_residueUnit (tameUnit P.valuation a b) (ord_place_tameUnit P a b)

theorem placeTameSymbol_eq_map_valuationTameSymbol (P : TauCeti.Place k F) (a b : Fˣ) :
    placeTameSymbol P a b =
      Units.mapEquiv (placeResidueRingEquiv P).toMulEquiv
        (valuationTameSymbol P.valuation a b) :=
  (map_valuationResidueUnit_eq_place_residueUnit P (tameUnit P.valuation a b)
    (ord_tameUnit P.valuation a b)).symm

theorem placeTameSymbol_mul_left (P : TauCeti.Place k F) (a₁ a₂ b : Fˣ) :
    placeTameSymbol P (a₁ * a₂) b = placeTameSymbol P a₁ b * placeTameSymbol P a₂ b := by
  rw [placeTameSymbol_eq_map_valuationTameSymbol, placeTameSymbol_eq_map_valuationTameSymbol,
    placeTameSymbol_eq_map_valuationTameSymbol, valuationTameSymbol_mul_left, map_mul]

theorem placeTameSymbol_mul_right (P : TauCeti.Place k F) (a b₁ b₂ : Fˣ) :
    placeTameSymbol P a (b₁ * b₂) = placeTameSymbol P a b₁ * placeTameSymbol P a b₂ := by
  rw [placeTameSymbol_eq_map_valuationTameSymbol, placeTameSymbol_eq_map_valuationTameSymbol,
    placeTameSymbol_eq_map_valuationTameSymbol, valuationTameSymbol_mul_right, map_mul]

@[simp] theorem placeTameSymbol_one_left (P : TauCeti.Place k F) (b : Fˣ) :
    placeTameSymbol P 1 b = 1 := by
  rw [placeTameSymbol_eq_map_valuationTameSymbol, valuationTameSymbol_one_left, map_one]

@[simp] theorem placeTameSymbol_one_right (P : TauCeti.Place k F) (a : Fˣ) :
    placeTameSymbol P a 1 = 1 := by
  rw [placeTameSymbol_eq_map_valuationTameSymbol, valuationTameSymbol_one_right, map_one]

theorem placeTameSymbol_inv_left (P : TauCeti.Place k F) (a b : Fˣ) :
    placeTameSymbol P a⁻¹ b = (placeTameSymbol P a b)⁻¹ := by
  rw [placeTameSymbol_eq_map_valuationTameSymbol, placeTameSymbol_eq_map_valuationTameSymbol,
    valuationTameSymbol_inv_left, map_inv]

theorem placeTameSymbol_inv_right (P : TauCeti.Place k F) (a b : Fˣ) :
    placeTameSymbol P a b⁻¹ = (placeTameSymbol P a b)⁻¹ := by
  rw [placeTameSymbol_eq_map_valuationTameSymbol, placeTameSymbol_eq_map_valuationTameSymbol,
    valuationTameSymbol_inv_right, map_inv]

theorem placeTameSymbol_zpow_left (P : TauCeti.Place k F) (a b : Fˣ) (n : ℤ) :
    placeTameSymbol P (a ^ n) b = placeTameSymbol P a b ^ n := by
  rw [placeTameSymbol_eq_map_valuationTameSymbol, placeTameSymbol_eq_map_valuationTameSymbol,
    valuationTameSymbol_zpow_left, map_zpow]

theorem placeTameSymbol_zpow_right (P : TauCeti.Place k F) (a b : Fˣ) (n : ℤ) :
    placeTameSymbol P a (b ^ n) = placeTameSymbol P a b ^ n := by
  rw [placeTameSymbol_eq_map_valuationTameSymbol, placeTameSymbol_eq_map_valuationTameSymbol,
    valuationTameSymbol_zpow_right, map_zpow]

/-- **Steinberg relation at a curve place**: `placeTameSymbol P a (1 - a) = 1`. -/
theorem placeTameSymbol_one_sub (P : TauCeti.Place k F) (a : Fˣ) (ha : (1 : F) - a ≠ 0) :
    placeTameSymbol P a (Units.mk0 ((1 : F) - a) ha) = 1 := by
  rw [placeTameSymbol_eq_map_valuationTameSymbol, valuationTameSymbol_one_sub, map_one]

theorem placeTameSymbol_symm (P : TauCeti.Place k F) (a b : Fˣ) :
    placeTameSymbol P b a = (placeTameSymbol P a b)⁻¹ := by
  rw [placeTameSymbol_eq_map_valuationTameSymbol, placeTameSymbol_eq_map_valuationTameSymbol,
    valuationTameSymbol_symm, map_inv]

@[simp] theorem placeTameSymbol_neg_self (P : TauCeti.Place k F) (a : Fˣ) :
    placeTameSymbol P a (-a) = 1 := by
  rw [placeTameSymbol_eq_map_valuationTameSymbol, valuationTameSymbol_neg_self, map_one]

theorem placeTameSymbol_of_ord_left_eq_zero {P : TauCeti.Place k F} {a : Fˣ}
    (ha : P.ord (a : F) = 0) (b : Fˣ) :
    placeTameSymbol P a b = P.residueUnit a ha ^ P.ord (b : F) := by
  have ha' : P.valuation.ord (a : F) = 0 := by rwa [P.ord_valuation]
  rw [placeTameSymbol_eq_map_valuationTameSymbol,
    valuationTameSymbol_of_ord_left_eq_zero ha' b, map_zpow, P.ord_valuation,
    map_valuationResidueUnit_eq_place_residueUnit P a ha']

theorem placeTameSymbol_of_ord_right_eq_zero {P : TauCeti.Place k F} (a : Fˣ) {b : Fˣ}
    (hb : P.ord (b : F) = 0) :
    placeTameSymbol P a b = P.residueUnit b hb ^ (-P.ord (a : F)) := by
  have hb' : P.valuation.ord (b : F) = 0 := by rwa [P.ord_valuation]
  rw [placeTameSymbol_eq_map_valuationTameSymbol,
    valuationTameSymbol_of_ord_right_eq_zero a hb', map_zpow, P.ord_valuation,
    map_valuationResidueUnit_eq_place_residueUnit P b hb']

theorem placeTameSymbol_of_ord_eq_zero {P : TauCeti.Place k F} {a b : Fˣ}
    (ha : P.ord (a : F) = 0) (hb : P.ord (b : F) = 0) : placeTameSymbol P a b = 1 := by
  rw [placeTameSymbol_of_ord_left_eq_zero ha b, hb, zpow_zero]

/-- Evaluating `placeTameSymbol P u π` at a unit `u` and uniformizer `π` recovers
`P.residueUnit u hu`. -/
theorem placeTameSymbol_uniformizer {P : TauCeti.Place k F} {u π : Fˣ}
    (hu : P.ord (u : F) = 0) (hπ : P.ord (π : F) = 1) :
    placeTameSymbol P u π = P.residueUnit u hu := by
  rw [placeTameSymbol_of_ord_left_eq_zero hu π, hπ, zpow_one]

theorem placeTameSymbol_uniformizer_right {P : TauCeti.Place k F} {u π : Fˣ}
    (hu : P.ord (u : F) = 0) (hπ : P.ord (π : F) = 1) :
    placeTameSymbol P π u = (P.residueUnit u hu)⁻¹ := by
  rw [placeTameSymbol_of_ord_right_eq_zero π hu, hπ, zpow_neg_one]

/-- Every place `P` admits a uniformizer `π : Fˣ` making `u ↦ placeTameSymbol P u π` surjective
onto `P.ResidueFieldˣ`. -/
theorem exists_surjective_placeTameSymbol (P : TauCeti.Place k F) :
    ∃ π : Fˣ, Function.Surjective (fun u : Fˣ ↦ placeTameSymbol P u π) := by
  obtain ⟨t, ht0, ht1⟩ := P.exists_ne_zero_ord_eq 1
  refine ⟨Units.mk0 t ht0, fun r ↦ ?_⟩
  have hπ' : P.valuation.ord ((Units.mk0 t ht0 : Fˣ) : F) = 1 := by
    rw [P.ord_valuation, Units.val_mk0]
    exact ht1
  obtain ⟨u, hu⟩ :=
    valuationTameSymbol_surjective_of_ord_eq_one hπ'
      ((Units.mapEquiv (placeResidueRingEquiv P).toMulEquiv).symm r)
  refine ⟨u, ?_⟩
  dsimp only at hu ⊢
  rw [placeTameSymbol_eq_map_valuationTameSymbol, hu, MulEquiv.apply_symm_apply]

/-- **The constant-field norm-tame symbol** `N_{F_P / k}(∂_P(a, b)) ∈ kˣ` at a curve place `P`.
Following `TauCeti.Place.normResidue`, `TauCeti.Algebra.normUnits k` is total and coincides with
the classical field norm at every place of an algebraic function field. -/
noncomputable def normPlaceTameSymbol (P : TauCeti.Place k F) (a b : Fˣ) : kˣ :=
  TauCeti.Algebra.normUnits k (placeTameSymbol P a b)

@[simp]
theorem coe_normPlaceTameSymbol (P : TauCeti.Place k F) (a b : Fˣ) :
    (normPlaceTameSymbol P a b : k) = Algebra.norm k (placeTameSymbol P a b : P.ResidueField) :=
  TauCeti.Algebra.coe_normUnits k (placeTameSymbol P a b)

theorem normPlaceTameSymbol_mul_left (P : TauCeti.Place k F) (a₁ a₂ b : Fˣ) :
    normPlaceTameSymbol P (a₁ * a₂) b =
      normPlaceTameSymbol P a₁ b * normPlaceTameSymbol P a₂ b := by
  rw [normPlaceTameSymbol, normPlaceTameSymbol, normPlaceTameSymbol,
    placeTameSymbol_mul_left, map_mul]

theorem normPlaceTameSymbol_mul_right (P : TauCeti.Place k F) (a b₁ b₂ : Fˣ) :
    normPlaceTameSymbol P a (b₁ * b₂) =
      normPlaceTameSymbol P a b₁ * normPlaceTameSymbol P a b₂ := by
  rw [normPlaceTameSymbol, normPlaceTameSymbol, normPlaceTameSymbol,
    placeTameSymbol_mul_right, map_mul]

theorem normPlaceTameSymbol_one_sub (P : TauCeti.Place k F) (a : Fˣ) (ha : (1 : F) - a ≠ 0) :
    normPlaceTameSymbol P a (Units.mk0 ((1 : F) - a) ha) = 1 := by
  rw [normPlaceTameSymbol, placeTameSymbol_one_sub, map_one]

theorem normPlaceTameSymbol_symm (P : TauCeti.Place k F) (a b : Fˣ) :
    normPlaceTameSymbol P b a = (normPlaceTameSymbol P a b)⁻¹ := by
  rw [normPlaceTameSymbol, normPlaceTameSymbol, placeTameSymbol_symm, map_inv]

@[simp] theorem normPlaceTameSymbol_neg_self (P : TauCeti.Place k F) (a : Fˣ) :
    normPlaceTameSymbol P a (-a) = 1 := by
  rw [normPlaceTameSymbol, placeTameSymbol_neg_self, map_one]

theorem normPlaceTameSymbol_of_ord_eq_zero {P : TauCeti.Place k F} {a b : Fˣ}
    (ha : P.ord (a : F) = 0) (hb : P.ord (b : F) = 0) : normPlaceTameSymbol P a b = 1 := by
  rw [normPlaceTameSymbol, placeTameSymbol_of_ord_eq_zero ha hb, map_one]

private theorem normUnits_residueUnit_eq_normResidue (P : TauCeti.Place k F) {a : Fˣ}
    (ha : P.ord (a : F) = 0) :
    TauCeti.Algebra.normUnits k (P.residueUnit a ha) = P.normResidue a ha := by
  ext
  rw [TauCeti.Algebra.coe_normUnits, P.coe_normResidue]

/-- **First bridge to `TauCeti.Place.normResidueOrOne`**: when `P.ord a = 0`,
`normPlaceTameSymbol P a b = P.normResidueOrOne a ^ P.ord b`. -/
theorem normPlaceTameSymbol_of_ord_left_eq_zero {P : TauCeti.Place k F} {a : Fˣ}
    (ha : P.ord (a : F) = 0) (b : Fˣ) :
    normPlaceTameSymbol P a b = P.normResidueOrOne a ^ P.ord (b : F) := by
  rw [normPlaceTameSymbol, placeTameSymbol_of_ord_left_eq_zero ha b, map_zpow,
    normUnits_residueUnit_eq_normResidue P ha, P.normResidueOrOne_of_ord_eq_zero ha]

/-- **Second bridge to `TauCeti.Place.normResidueOrOne`**: when `P.ord b = 0`,
`normPlaceTameSymbol P a b = P.normResidueOrOne b ^ (-P.ord a)`. -/
theorem normPlaceTameSymbol_of_ord_right_eq_zero {P : TauCeti.Place k F} (a : Fˣ) {b : Fˣ}
    (hb : P.ord (b : F) = 0) :
    normPlaceTameSymbol P a b = P.normResidueOrOne b ^ (-P.ord (a : F)) := by
  rw [normPlaceTameSymbol, placeTameSymbol_of_ord_right_eq_zero a hb, map_zpow,
    normUnits_residueUnit_eq_normResidue P hb, P.normResidueOrOne_of_ord_eq_zero hb]

/-- **Disjoint-support Weil-reciprocity local factor identity**: whenever `P.ord a = 0` or
`P.ord b = 0`, `normPlaceTameSymbol P a b` equals
`P.normResidueOrOne a ^ P.ord b / P.normResidueOrOne b ^ P.ord a`. -/
theorem normPlaceTameSymbol_eq_div_of_ord_eq_zero_or {P : TauCeti.Place k F} {a b : Fˣ}
    (h : P.ord (a : F) = 0 ∨ P.ord (b : F) = 0) :
    normPlaceTameSymbol P a b =
      P.normResidueOrOne a ^ P.ord (b : F) / P.normResidueOrOne b ^ P.ord (a : F) := by
  rcases h with ha | hb
  · by_cases hb0 : P.ord (b : F) = 0
    · rw [normPlaceTameSymbol_of_ord_eq_zero ha hb0, ha, hb0, zpow_zero, zpow_zero, div_one]
    · rw [normPlaceTameSymbol_of_ord_left_eq_zero ha b, P.normResidueOrOne_of_ord_ne_zero hb0,
        one_zpow, div_one]
  · by_cases ha0 : P.ord (a : F) = 0
    · rw [normPlaceTameSymbol_of_ord_eq_zero ha0 hb, ha0, hb, zpow_zero, zpow_zero, div_one]
    · rw [normPlaceTameSymbol_of_ord_right_eq_zero a hb, P.normResidueOrOne_of_ord_ne_zero ha0,
        one_zpow, one_div, zpow_neg]

/-- Evaluating `normPlaceTameSymbol` at a nonzero constant `c : kˣ` and a uniformizer `π` at `P`
gives `c ^ P.degree`. -/
theorem normPlaceTameSymbol_algebraMap_uniformizer (P : TauCeti.Place k F) (c : kˣ) {π : Fˣ}
    (hπ : P.ord (π : F) = 1) :
    normPlaceTameSymbol P (Units.map (algebraMap k F).toMonoidHom c) π = c ^ P.degree := by
  let uc : Fˣ := Units.map (algebraMap k F).toMonoidHom c
  have huc : P.ord (uc : F) = 0 := P.ord_algebraMap c
  rw [normPlaceTameSymbol, placeTameSymbol_uniformizer huc hπ]
  ext
  rw [TauCeti.Algebra.coe_normUnits, P.coe_residueUnit, Units.val_pow_eq_pow_val,
    P.degree_eq_finrank]
  have hres : IsLocalRing.residue P.integers ⟨(uc : F), P.mem_integers_iff_ord_nonneg.mpr huc.ge⟩ =
      algebraMap k P.ResidueField c := by
    rw [P.algebraMap_residueField]
    rfl
  rw [hres, Algebra.norm_algebraMap]

/-- **Support containment on a function field**: every place `P` where `placeTameSymbol P a b ≠ 1`
lies in the union of the supports of `div a` and `div b`. -/
theorem support_placeTameSymbol_subset (hF : TauCeti.IsFunctionField k F) (a b : Fˣ) :
    {P : TauCeti.Place k F | placeTameSymbol P a b ≠ 1} ⊆
      ((TauCeti.Divisor.principal hF a).support : Set (TauCeti.Place k F)) ∪
        ((TauCeti.Divisor.principal hF b).support : Set (TauCeti.Place k F)) := by
  intro P hP
  rw [Set.mem_union, Finset.mem_coe, Finset.mem_coe, TauCeti.Divisor.mem_support_principal_iff,
    TauCeti.Divisor.mem_support_principal_iff]
  by_contra! h0
  exact hP (placeTameSymbol_of_ord_eq_zero h0.1 h0.2)

theorem finite_setOf_placeTameSymbol_ne_one (hF : TauCeti.IsFunctionField k F) (a b : Fˣ) :
    {P : TauCeti.Place k F | placeTameSymbol P a b ≠ 1}.Finite :=
  ((Finset.finite_toSet _).union (Finset.finite_toSet _)).subset
    (support_placeTameSymbol_subset hF a b)

theorem support_normPlaceTameSymbol_subset (hF : TauCeti.IsFunctionField k F) (a b : Fˣ) :
    {P : TauCeti.Place k F | normPlaceTameSymbol P a b ≠ 1} ⊆
      ((TauCeti.Divisor.principal hF a).support : Set (TauCeti.Place k F)) ∪
        ((TauCeti.Divisor.principal hF b).support : Set (TauCeti.Place k F)) := by
  intro P hP
  refine support_placeTameSymbol_subset hF a b fun h1 ↦ hP ?_
  rw [normPlaceTameSymbol, h1, map_one]

theorem finite_setOf_normPlaceTameSymbol_ne_one (hF : TauCeti.IsFunctionField k F) (a b : Fˣ) :
    {P : TauCeti.Place k F | normPlaceTameSymbol P a b ≠ 1}.Finite :=
  ((Finset.finite_toSet _).union (Finset.finite_toSet _)).subset
    (support_normPlaceTameSymbol_subset hF a b)

end PlaceTameSymbol

/-- Non-vacuity and surjectivity on `RatFunc k`: at `TauCeti.Place.infty k`, `normPlaceTameSymbol`
is surjective onto `kˣ`. -/
theorem normPlaceTameSymbol_infty_surjective (k : Type*) [Field k] :
    Function.Surjective (Function.uncurry (normPlaceTameSymbol (TauCeti.Place.infty k))) := by
  intro c
  obtain ⟨t, ht0, ht1⟩ := (TauCeti.Place.infty k).exists_ne_zero_ord_eq 1
  refine ⟨(Units.map (algebraMap k (RatFunc k)).toMonoidHom c, Units.mk0 t ht0), ?_⟩
  have hπ : (TauCeti.Place.infty k).ord ((Units.mk0 t ht0 : (RatFunc k)ˣ) : RatFunc k) = 1 := by
    rw [Units.val_mk0]
    exact ht1
  simp only [Function.uncurry_apply_pair]
  rw [normPlaceTameSymbol_algebraMap_uniformizer (TauCeti.Place.infty k) c hπ,
    TauCeti.Place.degree_infty, pow_one]

/-! ### 4. The `p`-adic tame symbol on `ℚ` (Milnor, Theorem 11.6) and sharpness counterexample -/

section PadicTameSymbol

/-- **The normalized multiplicative `p`-adic valuation on `ℚ`**, taking values in `ℤᵐ⁰`. -/
noncomputable def padicValuationZ (p : ℕ) [Fact p.Prime] : Valuation ℚ ℤᵐ⁰ :=
  Rat.padicValuation p

theorem ord_padicValuationZ_of_ne_zero {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    (padicValuationZ p).ord q = padicValRat p q := by
  simp [padicValuationZ, Valuation.ord_def, Rat.padicValuation, hq]

@[simp] theorem ord_padicValuationZ_self (p : ℕ) [Fact p.Prime] :
    (padicValuationZ p).ord (p : ℚ) = 1 := by
  simp [padicValuationZ, Valuation.ord_def]

theorem ord_padicValuationZ_intCast_eq_zero {p : ℕ} [Fact p.Prime] {m : ℤ}
    (hm : ¬ (p : ℤ) ∣ m) : (padicValuationZ p).ord (m : ℚ) = 0 := by
  have hv : Rat.padicValuation p (m : ℚ) = 1 := by
    rw [Rat.padicValuation_cast, Int.padicValuation_eq_one_iff]
    exact hm
  simp [padicValuationZ, Valuation.ord_def, hv]

theorem padicValuationZ_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (padicValuationZ p) :=
  Rat.surjective_padicValuation p

/-- The residue field of `(padicValuationZ p).valuationSubring` has characteristic `p`. -/
theorem charP_padicResidueField (p : ℕ) [Fact p.Prime] :
    CharP (IsLocalRing.ResidueField (padicValuationZ p).valuationSubring) p := by
  refine ⟨fun n ↦ ?_⟩
  let A := (padicValuationZ p).valuationSubring
  have hcast : ((n : A) : ℚ) = (n : ℚ) := by rfl
  have hres : (n : IsLocalRing.ResidueField A) = IsLocalRing.residue A (n : A) :=
    (map_natCast (IsLocalRing.residue A) n).symm
  rw [hres, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff, hcast]
  change Rat.padicValuation p (n : ℚ) < 1 ↔ p ∣ n
  rw [Rat.padicValuation_natCast, Int.padicValuation_lt_one_iff, Int.natCast_dvd_natCast]

/-- Canonical ring embedding from `ZMod p` into the `p`-adic residue field. -/
noncomputable def zmodToPadicResidueField (p : ℕ) [Fact p.Prime] :
    ZMod p →+* IsLocalRing.ResidueField (padicValuationZ p).valuationSubring :=
  let _ : CharP (IsLocalRing.ResidueField (padicValuationZ p).valuationSubring) p :=
    charP_padicResidueField p
  ZMod.castHom dvd_rfl (IsLocalRing.ResidueField (padicValuationZ p).valuationSubring)

theorem zmodToPadicResidueField_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (zmodToPadicResidueField p) := by
  let A := (padicValuationZ p).valuationSubring
  intro r
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
  let m : ℤ := (x : ℚ).num
  let n : ℕ := (x : ℚ).den
  have hnp : ¬ p ∣ n := (Rat.padicValuation_le_one_iff).mp x.2
  have hn0 : (n : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hφn : zmodToPadicResidueField p (n : ZMod p) ≠ 0 :=
    (map_ne_zero_iff (zmodToPadicResidueField p) (zmodToPadicResidueField p).injective).mpr hn0
  have hxn : x * (n : A) = (m : A) := Subtype.ext (Rat.mul_den_eq_num (x : ℚ))
  refine ⟨(m : ZMod p) / (n : ZMod p), ?_⟩
  apply mul_right_cancel₀ hφn
  rw [← map_mul, div_mul_cancel₀ _ hn0, map_intCast, map_natCast]
  have hm : (m : IsLocalRing.ResidueField A) = IsLocalRing.residue A (m : A) :=
    (map_intCast (IsLocalRing.residue A) m).symm
  have hn : (n : IsLocalRing.ResidueField A) = IsLocalRing.residue A (n : A) :=
    (map_natCast (IsLocalRing.residue A) n).symm
  rw [hm, hn, ← hxn, map_mul]

/-- Canonical ring isomorphism identifying the residue field of
`(padicValuationZ p).valuationSubring` with `ZMod p`. -/
noncomputable def padicResidueFieldRingEquiv (p : ℕ) [Fact p.Prime] :
    IsLocalRing.ResidueField (padicValuationZ p).valuationSubring ≃+* ZMod p :=
  (RingEquiv.ofBijective (zmodToPadicResidueField p)
    ⟨(zmodToPadicResidueField p).injective, zmodToPadicResidueField_surjective p⟩).symm

theorem padicResidueFieldRingEquiv_residue_intCast (p : ℕ) [Fact p.Prime] (m : ℤ) :
    padicResidueFieldRingEquiv p
      (IsLocalRing.residue (padicValuationZ p).valuationSubring m) = (m : ZMod p) := by
  simp

/-- **The `p`-adic tame symbol on `ℚ`** taking values in `(ZMod p)ˣ` (Milnor, Theorem 11.6). -/
noncomputable def padicTameSymbol (p : ℕ) [Fact p.Prime] (a b : ℚˣ) : (ZMod p)ˣ :=
  Units.mapEquiv (padicResidueFieldRingEquiv p).toMulEquiv
    (valuationTameSymbol (padicValuationZ p) a b)

theorem padicTameSymbol_mul_left (p : ℕ) [Fact p.Prime] (a₁ a₂ b : ℚˣ) :
    padicTameSymbol p (a₁ * a₂) b = padicTameSymbol p a₁ b * padicTameSymbol p a₂ b := by
  rw [padicTameSymbol, padicTameSymbol, padicTameSymbol, valuationTameSymbol_mul_left, map_mul]

theorem padicTameSymbol_mul_right (p : ℕ) [Fact p.Prime] (a b₁ b₂ : ℚˣ) :
    padicTameSymbol p a (b₁ * b₂) = padicTameSymbol p a b₁ * padicTameSymbol p a b₂ := by
  rw [padicTameSymbol, padicTameSymbol, padicTameSymbol, valuationTameSymbol_mul_right, map_mul]

theorem padicTameSymbol_one_sub (p : ℕ) [Fact p.Prime] (a : ℚˣ) (ha : (1 : ℚ) - a ≠ 0) :
    padicTameSymbol p a (Units.mk0 ((1 : ℚ) - a) ha) = 1 := by
  rw [padicTameSymbol, valuationTameSymbol_one_sub, map_one]

theorem padicTameSymbol_symm (p : ℕ) [Fact p.Prime] (a b : ℚˣ) :
    padicTameSymbol p b a = (padicTameSymbol p a b)⁻¹ := by
  rw [padicTameSymbol, padicTameSymbol, valuationTameSymbol_symm, map_inv]

@[simp] theorem padicTameSymbol_neg_self (p : ℕ) [Fact p.Prime] (a : ℚˣ) :
    padicTameSymbol p a (-a) = 1 := by
  rw [padicTameSymbol, valuationTameSymbol_neg_self, map_one]

/-- For `m : ℤ` coprime to `p`, `padicTameSymbol p (m, p)` evaluates to `(m : ZMod p)`. -/
theorem coe_padicTameSymbol_int_prime (p : ℕ) [hp : Fact p.Prime] {m : ℤ}
    (hm0 : (m : ℚ) ≠ 0) (hm : ¬ (p : ℤ) ∣ m) :
    (padicTameSymbol p (Units.mk0 (m : ℚ) hm0)
      (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero)) : ZMod p) = (m : ZMod p) := by
  have hu : (padicValuationZ p).ord ((Units.mk0 (m : ℚ) hm0 : ℚˣ) : ℚ) = 0 := by
    rw [Units.val_mk0]
    exact ord_padicValuationZ_intCast_eq_zero hm
  have hπ : (padicValuationZ p).ord
      ((Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero) : ℚˣ) : ℚ) = 1 := by
    rw [Units.val_mk0]
    exact ord_padicValuationZ_self p
  rw [padicTameSymbol, valuationTameSymbol_unit_uniformizer hu hπ]
  simp only [Units.coe_mapEquiv, coe_valuationResidueUnit, Units.val_mk0]
  have hsub :
      (⟨(m : ℚ), ((padicValuationZ p).mem_valuationSubring_iff_ord_nonneg).mpr
        (ord_padicValuationZ_intCast_eq_zero hm).ge⟩ :
        (padicValuationZ p).valuationSubring) = (m : (padicValuationZ p).valuationSubring) :=
    Subtype.ext rfl
  rw [hsub]
  exact padicResidueFieldRingEquiv_residue_intCast p m

/-- **Surjectivity of the `p`-adic tame symbol** (Milnor, Theorem 11.6): for every prime `p`,
`u ↦ padicTameSymbol p u p` is surjective onto `(ZMod p)ˣ`. -/
theorem padicTameSymbol_surjective (p : ℕ) [hp : Fact p.Prime] :
    Function.Surjective (fun u : ℚˣ ↦
      padicTameSymbol p u (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero))) := by
  intro r
  have hπ : (padicValuationZ p).ord
      ((Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.out.ne_zero) : ℚˣ) : ℚ) = 1 := by
    rw [Units.val_mk0]
    exact ord_padicValuationZ_self p
  obtain ⟨u, hu⟩ :=
    valuationTameSymbol_surjective_of_ord_eq_one hπ
      ((Units.mapEquiv (padicResidueFieldRingEquiv p).toMulEquiv).symm r)
  refine ⟨u, ?_⟩
  dsimp only at hu ⊢
  rw [padicTameSymbol, hu, MulEquiv.apply_symm_apply]

private theorem ord_padicValuationZ_eq_zero_of_not_dvd_num_den {p : ℕ} [Fact p.Prime] {u : ℚˣ}
    (hnum : ¬ p ∣ (u : ℚ).num.natAbs) (hden : ¬ p ∣ (u : ℚ).den) :
    (padicValuationZ p).ord (u : ℚ) = 0 := by
  have hnum_z : ¬ (p : ℤ) ∣ (u : ℚ).num := by rwa [Int.ofNat_dvd_left]
  have hden_z : ¬ (p : ℤ) ∣ ((u : ℚ).den : ℤ) := by rwa [Int.natCast_dvd_natCast]
  have h1 : (padicValuationZ p).ord ((u : ℚ).num : ℚ) = 0 :=
    ord_padicValuationZ_intCast_eq_zero hnum_z
  have h2 : (padicValuationZ p).ord (((u : ℚ).den : ℤ) : ℚ) = 0 :=
    ord_padicValuationZ_intCast_eq_zero hden_z
  have hnum0 : ((u : ℚ).num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr u.ne_zero)
  have hden0 : ((u : ℚ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (u : ℚ).pos.ne'
  conv_lhs => rw [← Rat.num_div_den (u : ℚ)]
  rw [(padicValuationZ p).ord_div hnum0 hden0, h1]
  rw [Int.cast_natCast] at h2
  rw [h2, sub_zero]

/-- **Finite prime support on `ℚˣ`** (Milnor, Theorem 11.6): for any `a, b : ℚˣ`, the set of
primes `p` where `padicTameSymbol p a b ≠ 1` is finite. -/
theorem finite_primes_padicTameSymbol_ne_one (a b : ℚˣ) :
    {p : ℕ | ∃ hp : Fact p.Prime, @padicTameSymbol p hp a b ≠ 1}.Finite := by
  let S : Finset ℕ :=
    (a : ℚ).num.natAbs.primeFactors ∪ (a : ℚ).den.primeFactors ∪
      (b : ℚ).num.natAbs.primeFactors ∪ (b : ℚ).den.primeFactors
  refine S.finite_toSet.subset fun p hp ↦ ?_
  rcases hp with ⟨hp_fact, hne⟩
  let _ : Fact p.Prime := hp_fact
  by_contra hnot
  have han0 : (a : ℚ).num.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr a.ne_zero)
  have had0 : (a : ℚ).den ≠ 0 := (a : ℚ).pos.ne'
  have hbn0 : (b : ℚ).num.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr b.ne_zero)
  have hbd0 : (b : ℚ).den ≠ 0 := (b : ℚ).pos.ne'
  have ha_ord : (padicValuationZ p).ord (a : ℚ) = 0 :=
    ord_padicValuationZ_eq_zero_of_not_dvd_num_den
      (fun hd ↦ hnot (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp_fact.out, hd, han0⟩))))))
      (fun hd ↦ hnot (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp_fact.out, hd, had0⟩))))))
  have hb_ord : (padicValuationZ p).ord (b : ℚ) = 0 :=
    ord_padicValuationZ_eq_zero_of_not_dvd_num_den
      (fun hd ↦ hnot (Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp_fact.out, hd, hbn0⟩)))))
      (fun hd ↦ hnot (Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp_fact.out, hd, hbd0⟩))))
  apply hne
  rw [padicTameSymbol, valuationTameSymbol_of_ord_eq_zero ha_ord hb_ord, map_one]

/-- Concrete evaluation at `p = 5`: `padicTameSymbol 5 (2, 5) = 2` in `ZMod 5`. -/
theorem coe_padicTameSymbol_five_two_five :
    (@padicTameSymbol 5 ⟨by decide⟩ (Units.mk0 (2 : ℚ) (by norm_num))
      (Units.mk0 (5 : ℚ) (by norm_num)) : ZMod 5) = 2 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  simpa using coe_padicTameSymbol_int_prime 5 (m := 2) (by norm_num) (by decide)

/-- Concrete order-4 witness at `p = 5`: `padicTameSymbol 5 (2, 5)` has order `4` in `(ZMod 5)ˣ`. -/
theorem orderOf_padicTameSymbol_five_two_five :
    orderOf (@padicTameSymbol 5 ⟨by decide⟩ (Units.mk0 (2 : ℚ) (by norm_num))
      (Units.mk0 (5 : ℚ) (by norm_num))) = 4 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hu_eq :
      @padicTameSymbol 5 ⟨by decide⟩ (Units.mk0 (2 : ℚ) (by norm_num))
        (Units.mk0 (5 : ℚ) (by norm_num)) = Units.mk0 (2 : ZMod 5) (by decide) :=
    Units.ext coe_padicTameSymbol_five_two_five
  rw [hu_eq, orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm4 hm0 ↦ ?_⟩
  interval_cases m
  · decide
  · decide
  · decide

/-- Concrete Gauss–Steinberg arithmetic witness on `ℚˣ`: at `p = 3` and `p = 5`, `∂_5(3, 5) = 3`
and `∂_3(5, 3) = 2` generate `(ZMod 5)ˣ` and `(ZMod 3)ˣ`, while `(-2/3, 5/3)` is trivial at
`p = 2, 3, 5`. -/
private theorem padicTameSymbol_gauss_steinberg_witness :
    (@padicTameSymbol 5 ⟨by decide⟩ (Units.mk0 (3 : ℚ) (by norm_num))
      (Units.mk0 (5 : ℚ) (by norm_num)) : ZMod 5) = 3 ∧
    (padicTameSymbol 3 (Units.mk0 (5 : ℚ) (by norm_num))
      (Units.mk0 (3 : ℚ) (by norm_num)) : ZMod 3) = 2 ∧
    @padicTameSymbol 5 ⟨by decide⟩ (Units.mk0 (-2 / 3 : ℚ) (by norm_num))
      (Units.mk0 ((1 : ℚ) - (-2 / 3 : ℚ)) (by norm_num)) = 1 ∧
    padicTameSymbol 3 (Units.mk0 (-2 / 3 : ℚ) (by norm_num))
      (Units.mk0 ((1 : ℚ) - (-2 / 3 : ℚ)) (by norm_num)) = 1 ∧
    padicTameSymbol 2 (Units.mk0 (-2 / 3 : ℚ) (by norm_num))
      (Units.mk0 ((1 : ℚ) - (-2 / 3 : ℚ)) (by norm_num)) = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using coe_padicTameSymbol_int_prime 5 (m := 3) (by norm_num) (by decide)
  · have h35 :
        (padicTameSymbol 3 (Units.mk0 (5 : ℚ) (by norm_num))
          (Units.mk0 (3 : ℚ) (by norm_num)) : ZMod 3) = (5 : ZMod 3) := by
      simpa using coe_padicTameSymbol_int_prime 3 (m := 5) (by norm_num) (by decide)
    rw [h35]
    decide
  · exact @padicTameSymbol_one_sub 5 ⟨by decide⟩
      (Units.mk0 (-2 / 3 : ℚ) (by norm_num)) (by norm_num)
  · exact padicTameSymbol_one_sub 3 (Units.mk0 (-2 / 3 : ℚ) (by norm_num)) (by norm_num)
  · exact padicTameSymbol_one_sub 2 (Units.mk0 (-2 / 3 : ℚ) (by norm_num)) (by norm_num)

/-! ### 5. Sharpness counterexample: failure of Steinberg without `(-1) ^ (v(a) v(b))` -/

section UnsignedSharpness

variable {F : Type*} [Field F]

/-- **The unsigned naive tame unit** `a ^ v.ord b * b ^ (-v.ord a)`, omitting
`(-1) ^ (v.ord a * v.ord b)`. -/
noncomputable def unsignedTameUnit (v : Valuation F ℤᵐ⁰) (a b : Fˣ) : Fˣ :=
  a ^ v.ord (b : F) * b ^ (-v.ord (a : F))

theorem ord_unsignedTameUnit (v : Valuation F ℤᵐ⁰) (a b : Fˣ) :
    v.ord (unsignedTameUnit v a b : F) = 0 := by
  rw [unsignedTameUnit, ord_units_mul, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val, v.ord_zpow, v.ord_zpow]
  ring

/-- **The unsigned naive valuation symbol** `residue(a ^ v.ord b * b ^ (-v.ord a))`. -/
noncomputable def unsignedTameSymbol (v : Valuation F ℤᵐ⁰) (a b : Fˣ) :
    (IsLocalRing.ResidueField v.valuationSubring)ˣ :=
  valuationResidueUnit v (unsignedTameUnit v a b) (ord_unsignedTameUnit v a b)

/-- Discrepancy between `valuationTameSymbol` and `unsignedTameSymbol`: they differ by the residue
unit of `(-1) ^ (v.ord a * v.ord b)`. -/
theorem valuationTameSymbol_eq_sign_mul_unsignedTameSymbol (v : Valuation F ℤᵐ⁰) (a b : Fˣ) :
    valuationTameSymbol v a b =
      valuationResidueUnit v (-1) (ord_neg_one_unit v) ^ (v.ord (a : F) * v.ord (b : F)) *
        unsignedTameSymbol v a b := by
  rw [valuationTameSymbol, unsignedTameSymbol,
    ← valuationResidueUnit_zpow v (ord_neg_one_unit v) (v.ord (a : F) * v.ord (b : F)),
    ← valuationResidueUnit_mul]
  refine valuationResidueUnit_congr v ?_ _ _
  rw [tameUnit_def, unsignedTameUnit, mul_assoc]

end UnsignedSharpness

/-- At `p = 3` and `a = 1 / 3` (`1 - a = 2 / 3`), `(1 / 3) ^ (-1) * (2 / 3) ^ 1 = 2 ≡ -1 (mod 3)`,
so the unsigned symbol evaluates to `2 ≠ 1` in `ZMod 3`. -/
theorem padic_unsignedTameSymbol_three_one_div_three :
    padicResidueFieldRingEquiv 3
      (unsignedTameSymbol (padicValuationZ 3)
        (Units.mk0 (1 / 3 : ℚ) (by norm_num))
        (Units.mk0 ((1 : ℚ) - (1 / 3 : ℚ)) (by norm_num)) :
        IsLocalRing.ResidueField (padicValuationZ 3).valuationSubring) = (2 : ZMod 3) := by
  let a : ℚˣ := Units.mk0 (1 / 3 : ℚ) (by norm_num)
  let b : ℚˣ := Units.mk0 ((1 : ℚ) - (1 / 3 : ℚ)) (by norm_num)
  have hord3 : (padicValuationZ 3).ord (3 : ℚ) = 1 := by exact_mod_cast ord_padicValuationZ_self 3
  have hord2 : (padicValuationZ 3).ord (2 : ℚ) = 0 := by
    exact_mod_cast ord_padicValuationZ_intCast_eq_zero (p := 3) (m := 2) (by decide)
  have ha_ord : (padicValuationZ 3).ord (a : ℚ) = -1 := by
    change (padicValuationZ 3).ord (1 / 3 : ℚ) = -1
    rw [(padicValuationZ 3).ord_div (by norm_num) (by norm_num),
      (padicValuationZ 3).ord_one, hord3]
    ring
  have hb_ord : (padicValuationZ 3).ord (b : ℚ) = -1 := by
    have hb_val : (b : ℚ) = 2 / 3 := by norm_num [b]
    rw [hb_val, (padicValuationZ 3).ord_div (by norm_num) (by norm_num), hord2, hord3]
    ring
  have hunit : unsignedTameUnit (padicValuationZ 3) a b = Units.mk0 (2 : ℚ) (by norm_num) := by
    rw [unsignedTameUnit, ha_ord, hb_ord]
    ext
    simp only [a, b, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0]
    norm_num
  have hu2 : (padicValuationZ 3).ord ((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ) : ℚ) = 0 := by
    rw [Units.val_mk0]
    exact hord2
  have hsym : unsignedTameSymbol (padicValuationZ 3) a b =
      valuationResidueUnit (padicValuationZ 3) (Units.mk0 (2 : ℚ) (by norm_num)) hu2 :=
    valuationResidueUnit_congr (padicValuationZ 3) hunit _ _
  rw [hsym, coe_valuationResidueUnit]
  have hsub :
      (⟨((Units.mk0 (2 : ℚ) (by norm_num) : ℚˣ) : ℚ),
        ((padicValuationZ 3).mem_valuationSubring_iff_ord_nonneg).mpr hu2.ge⟩ :
        (padicValuationZ 3).valuationSubring) =
      ((2 : ℤ) : (padicValuationZ 3).valuationSubring) := Subtype.ext rfl
  rw [hsub, padicResidueFieldRingEquiv_residue_intCast]
  rfl

/-- Explicit `p = 3`, `a = 1 / 3` counterexample showing that `unsignedTameSymbol` violates the
Steinberg relation `symbol a (1 - a) = 1`. -/
theorem unsignedTameSymbol_three_one_div_three_ne_one :
    unsignedTameSymbol (padicValuationZ 3)
      (Units.mk0 (1 / 3 : ℚ) (by norm_num))
      (Units.mk0 ((1 : ℚ) - (1 / 3 : ℚ)) (by norm_num)) ≠ 1 := by
  intro h1
  have hmap := padic_unsignedTameSymbol_three_one_div_three
  rw [h1, Units.val_one, map_one] at hmap
  exact absurd hmap (by decide)

/-- **Sharpness of the sign factor `(-1) ^ (v(a) v(b))`**: omitting the sign from the tame symbol
breaks the Steinberg relation already on `ℚ` at `p = 3`, `a = 1 / 3`, `1 - a = 2 / 3`. -/
theorem unsignedTameSymbol_not_steinberg :
    ∃ (p : ℕ) (hp : Fact p.Prime) (a : ℚˣ) (ha : (1 : ℚ) - a ≠ 0),
      @unsignedTameSymbol ℚ _ (@padicValuationZ p hp) a (Units.mk0 ((1 : ℚ) - a) ha) ≠ 1 :=
  ⟨3, inferInstance, Units.mk0 (1 / 3 : ℚ) (by norm_num), by norm_num,
    unsignedTameSymbol_three_one_div_three_ne_one⟩

end PadicTameSymbol

end PaperLib.Algebra.KTheory
