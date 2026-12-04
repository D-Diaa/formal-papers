/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimal Weierstrass Models, Reduction Types, and Potential Good Reduction

Canonical theory of integral and minimal Weierstrass models of elliptic curves over the fraction
field `K` of a discrete valuation ring `R` with residue field `k = IsLocalRing.ResidueField R`,
built directly on Mathlib's `WeierstrassCurve`, `VariableChange`, `IsShortNF`, and `IsMinimal`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. Additive DVR valuation (`dvrOrder`, `intOrder`, `natAddVal`) compatible with `addVal R` and
   `padicValInt p` on `ℤ_[p]`.
2. Invariant scaling laws `v(Δ') = v(Δ) - 12 v(u)`, `v(c₄') = v(c₄) - 4 v(u)`,
   `v(c₆') = v(c₆) - 6 v(u)`, `j`-invariance, and `v(j) + v(Δ) = 3 v(c₄)`.
3. Minimal models, Silverman criteria (`v(Δ) < 12`, `v(c₄) < 4`, `v(c₆) < 6`), uniqueness up to
   unique `VariableChange R`, invariance of `minimalDiscVal`, and functoriality of `reduction`.
4. `ReductionType` (`good`, `multiplicative`, `additive`), `FineReductionType`, smoothness over
   `ResidueField R`, tangent quadratic separability iff `c₄ ≠ 0`, and split multiplicative
   reduction iff `IsSquare (-c₆ / c₄)` in `char k ≠ 2`.
5. Potential good and potentially multiplicative reduction (Silverman VII.5.5) over ramified
   extensions in `char k ≠ 2, 3`.
6. Short Weierstrass normalization and exact minimality `¬ (ϖ ^ 4 ∣ A ∧ ϖ ^ 6 ∣ B)` for `2, 3 ∈ Rˣ`.

## Main definitions

* `dvrOrder`, `intOrder`, `uOrder`, `natAddVal`, `minimalDiscVal`, `ReductionType`,
  `FineReductionType`, `reductionType`, `fineReductionType`, `tangentQuadratic`,
  `IsRamifiedExtension`, `shortWeierstrass`, `quadTwistShort`.

## Main results

* `dvrOrder_variableChange_Δ`, `dvrOrder_variableChange_c₄`, `dvrOrder_variableChange_c₆`,
  `dvrOrder_j_add_Δ`, `pow_uniformizer_dvd_iff`, `integralModel_baseChange_R`,
  `isMinimal_iff_dvrOrder_le`, `isMinimal_of_dvrOrder_Δ_lt_twelve`,
  `isMinimal_of_dvrOrder_c₄_lt_four`, `isMinimal_of_dvrOrder_c₆_lt_six`,
  `existsUnique_variableChange_of_isMinimal`, `hasGoodReduction_iff_smooth_of_char_ne_two_three`,
  `separable_tangentQuadratic_iff_c₄_ne_zero`, `hasSplitMultiplicativeReduction_iff_isSquare`,
  `dvrOrder_j_nonneg_iff`, `dvrOrder_j_eq_neg_Δ_of_multiplicative`,
  `exists_good_reduction_of_dvrOrder_j_nonneg`,
  `exists_multiplicative_reduction_of_dvrOrder_j_neg`, `shortWeierstrass_isMinimal_iff_not_dvd`,
  `addVal_padicInt_eq_valuation`, `isUnit_intCast_padicInt_iff`.

## References

* J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM **106**, Springer (2009),
  Chapter VII, ISBN 978-0-387-09493-9.
* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM **151**,
  Springer (1994), Chapter IV §8–§11, ISBN 978-0-387-94328-2.
* P. Deligne, *Courbes elliptiques: formulaire d'après J. Tate*, Lecture Notes in Math. **476**
  (1975), 53–73.

## Tags

elliptic curve, Weierstrass curve, minimal model, discrete valuation ring, good reduction,
multiplicative reduction, additive reduction, j-invariant, potential good reduction
-/

public section

open scoped WeierstrassCurve.Affine WithZero
open IsDiscreteValuationRing IsLocalRing Polynomial WeierstrassCurve

namespace PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction

/-! ### 1. Additive DVR Valuation on `R` and `Frac(R)` -/

section AdditiveValuation

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- The additive discrete valuation `K → WithTop ℤ` induced by the maximal ideal of a discrete
valuation ring `R`, mapping `0 ↦ ⊤` and a uniformizer `ϖ ↦ 1`. -/
@[expose]
noncomputable def dvrOrder (x : K) : WithTop ℤ :=
  match (IsDiscreteValuationRing.maximalIdeal R).valuation K x with
  | 0 => ⊤
  | WithZero.coe u => ((-Multiplicative.toAdd u : ℤ) : WithTop ℤ)

/-- The finite integer additive valuation of a nonzero element `x ∈ K`, returning `0` at `x = 0`. -/
@[expose] noncomputable def intOrder (x : K) : ℤ :=
  match (IsDiscreteValuationRing.maximalIdeal R).valuation K x with
  | 0 => 0
  | WithZero.coe u => -Multiplicative.toAdd u

/-- The integer additive valuation `v(u)` of the scaling unit `C.u ∈ Kˣ`. -/
@[expose] noncomputable def uOrder (C : VariableChange K) : ℤ := intOrder R (C.u : K)

/-- The finite natural-number additive valuation of `r ∈ R`, returning `0` at `r = 0`. -/
@[expose] noncomputable def natAddVal (r : R) : ℕ := (IsDiscreteValuationRing.addVal R r).toNat

private def withZeroToWithTop : WithZero (Multiplicative ℤ) → WithTop ℤ
  | 0 => ⊤
  | WithZero.coe u => ((-Multiplicative.toAdd u : ℤ) : WithTop ℤ)

private lemma withZeroToWithTop_mul (a b : WithZero (Multiplicative ℤ)) :
    withZeroToWithTop (a * b) = withZeroToWithTop a + withZeroToWithTop b := by
  cases a with
  | zero => simp [withZeroToWithTop]
  | coe u =>
    cases b with
    | zero => simp [withZeroToWithTop]
    | coe v =>
      change withZeroToWithTop (WithZero.coe (u * v)) = _
      simp only [withZeroToWithTop, toAdd_mul, neg_add_rev, WithTop.coe_add]; rw [add_comm]

private lemma withZeroToWithTop_le_iff {a b : WithZero (Multiplicative ℤ)} :
    withZeroToWithTop a ≤ withZeroToWithTop b ↔ b ≤ a := by
  cases a with
  | zero => cases b <;> simp [withZeroToWithTop]
  | coe u =>
    cases b with
    | zero => simp [withZeroToWithTop]
    | coe v =>
      change (((-Multiplicative.toAdd u : ℤ) : WithTop ℤ) ≤
        ((-Multiplicative.toAdd v : ℤ) : WithTop ℤ)) ↔ _
      rw [WithTop.coe_le_coe, neg_le_neg_iff, WithZero.coe_le_coe]; rfl

private lemma withZeroToWithTop_eq_iff {a b : WithZero (Multiplicative ℤ)} :
    withZeroToWithTop a = withZeroToWithTop b ↔ a = b := by
  rw [le_antisymm_iff, le_antisymm_iff, withZeroToWithTop_le_iff, withZeroToWithTop_le_iff,
    and_comm]

private lemma nsmul_coe_withTop (n : ℕ) (z : ℤ) :
    n • (z : WithTop ℤ) = (((n : ℤ) * z : ℤ) : WithTop ℤ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, ih, ← WithTop.coe_add]; congr 1; push_cast; ring

private lemma nsmul_top_withTop {n : ℕ} (hn : n ≠ 0) : n • (⊤ : WithTop ℤ) = ⊤ := by
  cases n with | zero => exact (hn rfl).elim | succ _ => rw [succ_nsmul, WithTop.add_top]

/-- The additive DVR order of `0` is `⊤`. -/
@[simp] theorem dvrOrder_zero : dvrOrder R (0 : K) = ⊤ := by
  change withZeroToWithTop _ = ⊤; rw [map_zero]; rfl

/-- The additive DVR order of `1` is `0`. -/
@[simp] theorem dvrOrder_one : dvrOrder R (1 : K) = 0 := by
  change withZeroToWithTop _ = 0; rw [map_one]; rfl

/-- An element of `K` has additive DVR order `⊤` if and only if it is zero. -/
theorem dvrOrder_eq_top_iff {x : K} : dvrOrder R x = ⊤ ↔ x = 0 := by
  change withZeroToWithTop _ = withZeroToWithTop 0 ↔ _
  rw [withZeroToWithTop_eq_iff, Valuation.zero_iff]

/-- For nonzero `x ∈ K`, `dvrOrder R x` coerces from `intOrder R x : ℤ`. -/
theorem dvrOrder_eq_coe_intOrder {x : K} (hx : x ≠ 0) :
    dvrOrder R x = (intOrder R x : WithTop ℤ) := by
  unfold dvrOrder intOrder
  have hv : (IsDiscreteValuationRing.maximalIdeal R).valuation K x ≠ 0 := by
    simpa [Valuation.zero_iff] using hx
  cases h : (IsDiscreteValuationRing.maximalIdeal R).valuation K x with
  | zero => exact (hv h).elim
  | coe _ => rfl

/-- `dvrOrder` reverses the ordering of the multiplicative DVR valuation. -/
theorem dvrOrder_le_dvrOrder_iff {x y : K} :
    dvrOrder R x ≤ dvrOrder R y ↔
      (IsDiscreteValuationRing.maximalIdeal R).valuation K y ≤
        (IsDiscreteValuationRing.maximalIdeal R).valuation K x :=
  withZeroToWithTop_le_iff

/-- `dvrOrder` converts multiplication to addition in `WithTop ℤ`. -/
theorem dvrOrder_mul (x y : K) : dvrOrder R (x * y) = dvrOrder R x + dvrOrder R y := by
  change withZeroToWithTop _ = _; rw [map_mul, withZeroToWithTop_mul]; rfl

/-- `dvrOrder` converts natural powers to scalar multiplication. -/
theorem dvrOrder_pow (x : K) (n : ℕ) : dvrOrder R (x ^ n) = n • dvrOrder R x := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, dvrOrder_mul, ih, succ_nsmul]

/-- Negation preserves `dvrOrder`. -/
@[simp] theorem dvrOrder_neg (x : K) : dvrOrder R (-x) = dvrOrder R x := by
  change withZeroToWithTop _ = _; rw [Valuation.map_neg]; rfl

/-- `intOrder` is additive on products of nonzero elements of `K`. -/
theorem intOrder_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    intOrder R (x * y) = intOrder R x + intOrder R y := by
  have h := dvrOrder_mul R x y
  rw [dvrOrder_eq_coe_intOrder R (mul_ne_zero hx hy), dvrOrder_eq_coe_intOrder R hx,
    dvrOrder_eq_coe_intOrder R hy, ← WithTop.coe_add] at h
  exact WithTop.coe_injective h

/-- The integer additive valuation of `x ^ k` is `k * intOrder R x` for `k : ℤ` and nonzero `x`. -/
theorem intOrder_zpow {x : K} (hx : x ≠ 0) (k : ℤ) : intOrder R (x ^ k) = k * intOrder R x := by
  have h1 : intOrder R (1 : K) = 0 := by
    have h := dvrOrder_one (R := R) (K := K)
    rw [dvrOrder_eq_coe_intOrder R one_ne_zero] at h; exact WithTop.coe_injective h
  have hinv : ∀ {y : K}, y ≠ 0 → intOrder R y⁻¹ = -intOrder R y := fun hy => by
    have h := intOrder_mul R hy (inv_ne_zero hy); rw [mul_inv_cancel₀ hy, h1] at h; linarith
  have hpow : ∀ n : ℕ, intOrder R (x ^ n) = n * intOrder R x := fun n => by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ, intOrder_mul R (pow_ne_zero n hx) hx, ih]; push_cast; ring
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hpow n
  | negSucc n =>
    rw [zpow_negSucc, hinv (pow_ne_zero _ hx), hpow, Int.negSucc_eq]; push_cast; ring

/-- Strong ultrametric inequality for `dvrOrder`. -/
theorem min_le_dvrOrder_add (x y : K) : min (dvrOrder R x) (dvrOrder R y) ≤ dvrOrder R (x + y) := by
  have h := Valuation.map_add ((IsDiscreteValuationRing.maximalIdeal R).valuation K) x y
  rcases le_total (dvrOrder R x) (dvrOrder R y) with hxy | hyx
  · rw [min_eq_left hxy, dvrOrder_le_dvrOrder_iff]
    exact h.trans (max_le le_rfl ((dvrOrder_le_dvrOrder_iff R).mp hxy))
  · rw [min_eq_right hyx, dvrOrder_le_dvrOrder_iff]
    exact h.trans (max_le ((dvrOrder_le_dvrOrder_iff R).mp hyx) le_rfl)

/-- Ultrametric strict dominance: if `v(x) < v(y)`, then `v(x + y) = v(x)`. -/
theorem dvrOrder_add_eq_left {x y : K} (h : dvrOrder R x < dvrOrder R y) :
    dvrOrder R (x + y) = dvrOrder R x :=
  le_antisymm (by
    by_contra hlt; push Not at hlt
    have hneg := min_le_dvrOrder_add R (x + y) (-y)
    rw [add_neg_cancel_right, dvrOrder_neg] at hneg; exact (lt_min hlt h).not_ge hneg)
    ((min_eq_left h.le).symm.trans_le (min_le_dvrOrder_add R x y))

/-- Ultrametric equality: unequal valuations yield `v(x + y) = min (v(x)) (v(y))`. -/
theorem dvrOrder_add_eq_min {x y : K} (h : dvrOrder R x ≠ dvrOrder R y) :
    dvrOrder R (x + y) = min (dvrOrder R x) (dvrOrder R y) := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [min_eq_left hlt.le, dvrOrder_add_eq_left R hlt]
  · rw [add_comm, min_eq_right hgt.le, dvrOrder_add_eq_left R hgt]

private lemma dvrOrder_pos_iff_val_lt_one {x : K} :
    0 < dvrOrder R x ↔ (IsDiscreteValuationRing.maximalIdeal R).valuation K x < 1 := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge]
  change (withZeroToWithTop 1 ≤ withZeroToWithTop _ ∧ ¬withZeroToWithTop _ ≤ withZeroToWithTop 1) ↔
    _
  rw [withZeroToWithTop_le_iff, withZeroToWithTop_le_iff]

private lemma dvrOrder_eq_zero_iff_val_eq_one {x : K} :
    dvrOrder R x = 0 ↔ (IsDiscreteValuationRing.maximalIdeal R).valuation K x = 1 := by
  change withZeroToWithTop _ = withZeroToWithTop 1 ↔ _; exact withZeroToWithTop_eq_iff

/-- An element of `K` has nonnegative `dvrOrder` if and only if it lies in the image of `R`. -/
theorem dvrOrder_nonneg_iff {x : K} : 0 ≤ dvrOrder R x ↔ ∃ r : R, algebraMap R K r = x := by
  have hle : 0 ≤ dvrOrder R x ↔ (IsDiscreteValuationRing.maximalIdeal R).valuation K x ≤ 1 := by
    change withZeroToWithTop 1 ≤ withZeroToWithTop _ ↔ _; exact withZeroToWithTop_le_iff
  rw [hle]
  exact ⟨IsDiscreteValuationRing.exists_lift_of_le_one,
    fun ⟨r, hr⟩ => hr ▸ IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ r⟩

/-- An element of `K` has `dvrOrder` zero if and only if it is the image of a unit of `R`. -/
theorem dvrOrder_eq_zero_iff {x : K} : dvrOrder R x = 0 ↔ ∃ u : Rˣ, algebraMap R K u = x := by
  rw [dvrOrder_eq_zero_iff_val_eq_one]
  refine ⟨fun hx => ?_, fun ⟨u, hu⟩ => ?_⟩
  · have hmem : x ∈ MonoidHom.mker ((IsDiscreteValuationRing.maximalIdeal R).valuation K) := hx
    rw [IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid] at hmem
    rcases hmem with ⟨u, hu, rfl⟩; exact ⟨hu.unit, rfl⟩
  · have hmem : algebraMap R K u ∈ (IsUnit.submonoid R).map (algebraMap R K) := ⟨u, u.isUnit, rfl⟩
    rw [← IsDiscreteValuationRing.mker_valuation_eq_isUnitSubmonoid] at hmem; exact hu ▸ hmem

/-- For nonzero `r ∈ R`, `IsDiscreteValuationRing.addVal R r` coerces from `natAddVal R r`. -/
theorem addVal_eq_coe_natAddVal {r : R} (hr : r ≠ 0) :
    IsDiscreteValuationRing.addVal R r = (natAddVal R r : ℕ∞) := by
  unfold natAddVal
  exact (ENat.natCast_toNat (by rwa [ne_eq, IsDiscreteValuationRing.addVal_eq_top_iff])).symm

/-- Ultrametric equality on `R`: unequal `addVal` implies `addVal (a + b) = min`. -/
theorem addVal_add_eq_min {a b : R}
    (h : IsDiscreteValuationRing.addVal R a ≠ IsDiscreteValuationRing.addVal R b) :
    IsDiscreteValuationRing.addVal R (a + b) =
      min (IsDiscreteValuationRing.addVal R a) (IsDiscreteValuationRing.addVal R b) := by
  have hlt_eq : ∀ {x y : R},
      IsDiscreteValuationRing.addVal R x < IsDiscreteValuationRing.addVal R y →
      IsDiscreteValuationRing.addVal R (x + y) = IsDiscreteValuationRing.addVal R x :=
    fun {x y} hxy => le_antisymm (by
      by_contra hgt; push Not at hgt
      have hstep := IsDiscreteValuationRing.addVal_add (a := x + y) (b := -y)
      have hneg : IsDiscreteValuationRing.addVal R (-y) = IsDiscreteValuationRing.addVal R y := by
        rw [show -y = (-1 : R) * y by ring, IsDiscreteValuationRing.addVal_mul,
          IsDiscreteValuationRing.addVal_eq_zero_iff.mpr isUnit_one.neg, zero_add]
      rw [add_neg_cancel_right, hneg] at hstep; exact (lt_min hgt hxy).not_ge hstep)
      ((min_eq_left hxy.le).symm.trans_le (IsDiscreteValuationRing.addVal_add (a := x) (b := y)))
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [min_eq_left hlt.le, hlt_eq hlt]
  · rw [add_comm, min_eq_right hgt.le, hlt_eq hgt]

/-- On the image of `R →+* K`, `dvrOrder R` coincides with `IsDiscreteValuationRing.addVal R`. -/
theorem dvrOrder_algebraMap (r : R) :
    dvrOrder R (algebraMap R K r) =
      ENat.recTopCoe ⊤ (fun n : ℕ => ((n : ℤ) : WithTop ℤ))
        (IsDiscreteValuationRing.addVal R r) := by
  change withZeroToWithTop _ = _
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDiscreteValuationRing.intValuation_maximalIdeal]
  cases IsDiscreteValuationRing.addVal R r with
  | top => simp [withZeroToWithTop]
  | coe n =>
    simp only [ENat.recTopCoe_natCast]
    change withZeroToWithTop (WithZero.coe (Multiplicative.ofAdd (n : ℤ))⁻¹) = _
    simp [withZeroToWithTop]

/-- For nonzero `r ∈ R`, `dvrOrder R (algebraMap R K r)` equals `natAddVal R r`. -/
theorem dvrOrder_algebraMap_of_ne_zero {r : R} (hr : r ≠ 0) :
    dvrOrder R (algebraMap R K r) = ((natAddVal R r : ℤ) : WithTop ℤ) := by
  rw [dvrOrder_algebraMap, addVal_eq_coe_natAddVal R hr]; rfl

/-- Any uniformizer `ϖ` of `R` has `intOrder R` equal to `1`. -/
theorem intOrder_algebraMap_uniformizer {ϖ : R} (hϖ : Irreducible ϖ) :
    intOrder R (algebraMap R K ϖ) = 1 := by
  have hne : algebraMap R K ϖ ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff (algebraMap R K) (IsFractionRing.injective R K)]; exact hϖ.ne_zero
  have h : dvrOrder R (algebraMap R K ϖ) = 1 := by
    rw [dvrOrder_algebraMap, IsDiscreteValuationRing.addVal_uniformizer hϖ]; rfl
  rw [dvrOrder_eq_coe_intOrder R hne] at h; exact WithTop.coe_injective h

/-- Strict upper bound comparison between `dvrOrder R` and `addVal R`. -/
theorem dvrOrder_algebraMap_lt_iff {r : R} {n : ℕ} :
    dvrOrder R (algebraMap R K r) < (n : ℤ) ↔ IsDiscreteValuationRing.addVal R r < n := by
  rw [dvrOrder_algebraMap]
  cases IsDiscreteValuationRing.addVal R r with
  | top => simp
  | coe _ => simp only [ENat.recTopCoe_natCast, WithTop.coe_lt_coe, Nat.cast_lt]

/-- Divisibility by `ϖ ^ n` is equivalent to `n ≤ addVal R r`. -/
theorem pow_uniformizer_dvd_iff {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ) (r : R) :
    ϖ ^ n ∣ r ↔ (n : ℕ∞) ≤ IsDiscreteValuationRing.addVal R r := by
  rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hϖ.addVal_pow]

end AdditiveValuation

/-! ### 2. Transformation Laws of Weierstrass Invariants under `VariableChange` -/

section VariableChangeLaws

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma dvrOrder_unit_inv_pow (u : Kˣ) (n : ℕ) :
    dvrOrder R ((u⁻¹ : Kˣ).val ^ n) = ((-(n : ℤ) * intOrder R (u : K) : ℤ) : WithTop ℤ) := by
  rw [Units.val_inv_eq_inv_val,
    show (u : K)⁻¹ ^ n = (u : K) ^ (-(n : ℤ)) by rw [zpow_neg, zpow_natCast, inv_pow],
    dvrOrder_eq_coe_intOrder R (zpow_ne_zero _ u.ne_zero), intOrder_zpow R u.ne_zero]

private lemma intOrder_of_scale {x y : K} {u : Kˣ} {n : ℕ} (hx : x ≠ 0)
    (hxy : y = (u⁻¹ : Kˣ).val ^ n * x) :
    intOrder R y = intOrder R x - n * intOrder R (u : K) := by
  have hy : y ≠ 0 := by rw [hxy]; exact mul_ne_zero (pow_ne_zero n u⁻¹.ne_zero) hx
  have h : dvrOrder R y = dvrOrder R x + ((-(n : ℤ) * intOrder R (u : K) : ℤ) : WithTop ℤ) := by
    rw [hxy, dvrOrder_mul, add_comm, dvrOrder_unit_inv_pow]
  rw [dvrOrder_eq_coe_intOrder R hy, dvrOrder_eq_coe_intOrder R hx, ← WithTop.coe_add] at h
  have h' := WithTop.coe_injective h; linarith

/-- Additive transformation law for `c₄`: `v(c₄') = v(c₄) - 4 v(u)`. -/
theorem dvrOrder_variableChange_c₄ (C : VariableChange K) (W : WeierstrassCurve K) :
    dvrOrder R (C • W).c₄ = dvrOrder R W.c₄ + ((-4 * uOrder R C : ℤ) : WithTop ℤ) := by
  rw [WeierstrassCurve.variableChange_c₄, dvrOrder_mul, add_comm, dvrOrder_unit_inv_pow R C.u 4]
  rfl

/-- Additive transformation law for `c₆`: `v(c₆') = v(c₆) - 6 v(u)`. -/
theorem dvrOrder_variableChange_c₆ (C : VariableChange K) (W : WeierstrassCurve K) :
    dvrOrder R (C • W).c₆ = dvrOrder R W.c₆ + ((-6 * uOrder R C : ℤ) : WithTop ℤ) := by
  rw [WeierstrassCurve.variableChange_c₆, dvrOrder_mul, add_comm, dvrOrder_unit_inv_pow R C.u 6]
  rfl

/-- Additive transformation law for `Δ`: `v(Δ') = v(Δ) - 12 v(u)`. -/
theorem dvrOrder_variableChange_Δ (C : VariableChange K) (W : WeierstrassCurve K) :
    dvrOrder R (C • W).Δ = dvrOrder R W.Δ + ((-12 * uOrder R C : ℤ) : WithTop ℤ) := by
  rw [WeierstrassCurve.variableChange_Δ, dvrOrder_mul, add_comm, dvrOrder_unit_inv_pow R C.u 12]
  rfl

/-- Finite integer scaling law `v(Δ') = v(Δ) - 12 v(u)` when `W.Δ ≠ 0`. -/
theorem intOrder_variableChange_Δ (C : VariableChange K) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0) :
    intOrder R (C • W).Δ = intOrder R W.Δ - 12 * uOrder R C :=
  by simpa [uOrder] using intOrder_of_scale R hΔ (WeierstrassCurve.variableChange_Δ W C)

/-- Finite integer scaling law `v(c₄') = v(c₄) - 4 v(u)` when `W.c₄ ≠ 0`. -/
theorem intOrder_variableChange_c₄ (C : VariableChange K) (W : WeierstrassCurve K)
    (hc₄ : W.c₄ ≠ 0) : intOrder R (C • W).c₄ = intOrder R W.c₄ - 4 * uOrder R C :=
  by simpa [uOrder] using intOrder_of_scale R hc₄ (WeierstrassCurve.variableChange_c₄ W C)

/-- Finite integer scaling law `v(c₆') = v(c₆) - 6 v(u)` when `W.c₆ ≠ 0`. -/
theorem intOrder_variableChange_c₆ (C : VariableChange K) (W : WeierstrassCurve K)
    (hc₆ : W.c₆ ≠ 0) : intOrder R (C • W).c₆ = intOrder R W.c₆ - 6 * uOrder R C :=
  by simpa [uOrder] using intOrder_of_scale R hc₆ (WeierstrassCurve.variableChange_c₆ W C)

/-- Invariance of `dvrOrder R W.j` under admissible variable changes. -/
theorem dvrOrder_variableChange_j (C : VariableChange K) (W : WeierstrassCurve K) [W.IsElliptic] :
    dvrOrder R (C • W).j = dvrOrder R W.j := by
  rw [WeierstrassCurve.variableChange_j]

/-- Fundamental additive identity `v(j) + v(Δ) = 3 v(c₄)` for every elliptic curve over `K`. -/
theorem dvrOrder_j_add_Δ (W : WeierstrassCurve K) [W.IsElliptic] :
    dvrOrder R W.j + dvrOrder R W.Δ = 3 • dvrOrder R W.c₄ := by
  rw [← dvrOrder_mul, ← dvrOrder_pow, WeierstrassCurve.j, ← WeierstrassCurve.coe_Δ',
    mul_assoc, mul_comm (W.c₄ ^ 3), ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_mul]

/-- Finite integer formula `v(j) = 3 v(c₄) - v(Δ)` when `W.c₄ ≠ 0`. -/
theorem intOrder_j_eq_of_c₄_ne_zero (W : WeierstrassCurve K) [W.IsElliptic] (hc₄ : W.c₄ ≠ 0) :
    intOrder R W.j = 3 * intOrder R W.c₄ - intOrder R W.Δ := by
  have hj : W.j ≠ 0 := by rwa [ne_eq, WeierstrassCurve.j_eq_zero_iff]
  have h := dvrOrder_j_add_Δ R W
  rw [dvrOrder_eq_coe_intOrder R hj, dvrOrder_eq_coe_intOrder R W.isUnit_Δ.ne_zero,
    dvrOrder_eq_coe_intOrder R hc₄, ← WithTop.coe_add, nsmul_coe_withTop] at h
  have h' := WithTop.coe_injective h; push_cast at h'; linarith

end VariableChangeLaws

/-! ### 3. Integral Models, Minimal Models, Sufficient Criteria & `Rˣ`-Uniqueness -/

section MinimalModels

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A Weierstrass curve over `K` is integral over `R` iff all five coefficients have `v(aᵢ) ≥ 0`. -/
theorem isIntegral_iff_dvrOrder_nonneg (W : WeierstrassCurve K) :
    W.IsIntegral R ↔
      0 ≤ dvrOrder R W.a₁ ∧ 0 ≤ dvrOrder R W.a₂ ∧ 0 ≤ dvrOrder R W.a₃ ∧
        0 ≤ dvrOrder R W.a₄ ∧ 0 ≤ dvrOrder R W.a₆ := by
  constructor
  · intro _
    exact ⟨(dvrOrder_nonneg_iff R).mpr ⟨_, W.integralModel_a₁_eq R⟩,
      (dvrOrder_nonneg_iff R).mpr ⟨_, W.integralModel_a₂_eq R⟩,
      (dvrOrder_nonneg_iff R).mpr ⟨_, W.integralModel_a₃_eq R⟩,
      (dvrOrder_nonneg_iff R).mpr ⟨_, W.integralModel_a₄_eq R⟩,
      (dvrOrder_nonneg_iff R).mpr ⟨_, W.integralModel_a₆_eq R⟩⟩
  · rintro ⟨h₁, h₂, h₃, h₄, h₆⟩
    exact WeierstrassCurve.isIntegral_of_exists_lift R
      ((dvrOrder_nonneg_iff R).mp h₁) ((dvrOrder_nonneg_iff R).mp h₂)
      ((dvrOrder_nonneg_iff R).mp h₃) ((dvrOrder_nonneg_iff R).mp h₄)
      ((dvrOrder_nonneg_iff R).mp h₆)

/-- The invariants `c₄`, `c₆`, and `Δ` of an integral model all have nonnegative `dvrOrder`. -/
theorem dvrOrder_invariants_nonneg_of_isIntegral (W : WeierstrassCurve K) [W.IsIntegral R] :
    0 ≤ dvrOrder R W.c₄ ∧ 0 ≤ dvrOrder R W.c₆ ∧ 0 ≤ dvrOrder R W.Δ :=
  ⟨(dvrOrder_nonneg_iff R).mpr ⟨_, W.integralModel_c₄_eq R⟩,
    (dvrOrder_nonneg_iff R).mpr ⟨_, W.integralModel_c₆_eq R⟩,
    (dvrOrder_nonneg_iff R).mpr ⟨_, W.integralModel_Δ_eq R⟩⟩

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- The base change of any `WeierstrassCurve R` to `K` is integral over `R`. -/
theorem isIntegral_baseChange_R (W₀ : WeierstrassCurve R) : (W₀⁄K).IsIntegral R := ⟨⟨W₀, rfl⟩⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- The integral model of `W₀⁄K` recovers `W₀` uniquely. -/
theorem integralModel_baseChange_R (W₀ : WeierstrassCurve R) [(W₀⁄K).IsIntegral R] :
    (W₀⁄K).integralModel R = W₀ :=
  WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    (WeierstrassCurve.baseChange_integralModel_eq R (W₀⁄K))

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- An `R`-integral variable change preserves `IsIntegral R`. -/
theorem isIntegral_variableChange_baseChange (CR : VariableChange R) (W : WeierstrassCurve K)
    [W.IsIntegral R] : ((CR.baseChange K) • W).IsIntegral R := by
  refine ⟨⟨CR • W.integralModel R, ?_⟩⟩
  rw [WeierstrassCurve.baseChange, ← WeierstrassCurve.map_variableChange,
    ← WeierstrassCurve.baseChange, ← VariableChange.baseChange,
    WeierstrassCurve.baseChange_integralModel_eq]

/-- Additive characterization of `IsMinimal R W`: `W` is minimal iff it is integral and minimizes
`dvrOrder R Δ` among all isomorphic integral models. -/
theorem isMinimal_iff_dvrOrder_le (W : WeierstrassCurve K) :
    W.IsMinimal R ↔
      W.IsIntegral R ∧
        ∀ C : VariableChange K, (C • W).IsIntegral R → dvrOrder R W.Δ ≤ dvrOrder R (C • W).Δ := by
  rw [WeierstrassCurve.isMinimal_iff]
  refine ⟨fun hmin => ?_, fun ⟨hW, hle⟩ => ⟨by simpa using hW, fun C hC _ => ?_⟩⟩
  · have hW : W.IsIntegral R := by simpa using hmin.1
    refine ⟨hW, fun C hC => ?_⟩; rw [dvrOrder_le_dvrOrder_iff]
    have hle : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W) :=
      (le_total _ _).elim id (hmin.2 hC)
    have hcoe : (valuation_Δ_aux R (C • W) : WithZero (Multiplicative ℤ)) ≤
        (valuation_Δ_aux R W : WithZero (Multiplicative ℤ)) := by
      simpa using Subtype.coe_le_coe.mpr hle
    rwa [valuation_Δ_aux_eq_of_isIntegral R (C • W), valuation_Δ_aux_eq_of_isIntegral R W] at hcoe
  · have hval := (dvrOrder_le_dvrOrder_iff R).mp (hle C hC)
    rw [← Subtype.coe_le_coe]; dsimp only
    rwa [one_smul, valuation_Δ_aux_eq_of_isIntegral R (C • W), valuation_Δ_aux_eq_of_isIntegral R W]

/-- Every Weierstrass curve over `K` admits a minimal integral model minimizing `dvrOrder R Δ`. -/
theorem exists_minimal_model (W : WeierstrassCurve K) :
    ∃ C : VariableChange K, (C • W).IsMinimal R ∧
      ∀ C' : VariableChange K, (C' • W).IsIntegral R →
        dvrOrder R (C • W).Δ ≤ dvrOrder R (C' • W).Δ := by
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_isMinimal R W
  exact ⟨C, hC, fun C' hC' => by
    simpa [mul_smul] using
      ((isMinimal_iff_dvrOrder_le R (C • W)).mp hC).2 (C' * C⁻¹) (by simpa [mul_smul] using hC')⟩

private lemma isMinimal_of_inv_lt (W : WeierstrassCurve K) [hW : W.IsIntegral R] {v : WithTop ℤ}
    {k : ℤ} (hk : 0 < k) (hv : v < k)
    (hstep : ∀ C : VariableChange K, (C • W).IsIntegral R →
      (0 : WithTop ℤ) ≤ v + ((-k * uOrder R C : ℤ) : WithTop ℤ)) : W.IsMinimal R := by
  rw [isMinimal_iff_dvrOrder_le]
  refine ⟨hW, fun C hC => ?_⟩; rw [dvrOrder_variableChange_Δ]
  have hnonneg := hstep C hC
  have hu : uOrder R C ≤ 0 := by
    cases v with
    | top => simp at hv
    | coe _ =>
      rw [WithTop.coe_lt_coe] at hv
      rw [← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe] at hnonneg; nlinarith
  cases dvrOrder R W.Δ with
  | top => simp
  | coe _ => rw [← WithTop.coe_add, WithTop.coe_le_coe]; linarith

/-- Sufficient minimality criterion (Silverman VII.1.1): integral with `v(Δ) < 12` is minimal. -/
theorem isMinimal_of_dvrOrder_Δ_lt_twelve (W : WeierstrassCurve K) [W.IsIntegral R]
    (hΔ : dvrOrder R W.Δ < (12 : ℤ)) : W.IsMinimal R :=
  isMinimal_of_inv_lt R W (by norm_num) hΔ fun C _ => by
    have h := (dvrOrder_invariants_nonneg_of_isIntegral R (C • W)).2.2
    rwa [dvrOrder_variableChange_Δ] at h

/-- Sufficient minimality criterion (Silverman VII.1.1): integral with `v(c₄) < 4` is minimal. -/
theorem isMinimal_of_dvrOrder_c₄_lt_four (W : WeierstrassCurve K) [W.IsIntegral R]
    (hc₄ : dvrOrder R W.c₄ < (4 : ℤ)) : W.IsMinimal R :=
  isMinimal_of_inv_lt R W (by norm_num) hc₄ fun C _ => by
    have h := (dvrOrder_invariants_nonneg_of_isIntegral R (C • W)).1
    rwa [dvrOrder_variableChange_c₄] at h

/-- Sufficient minimality criterion (Silverman VII.1.1): integral with `v(c₆) < 6` is minimal. -/
theorem isMinimal_of_dvrOrder_c₆_lt_six (W : WeierstrassCurve K) [W.IsIntegral R]
    (hc₆ : dvrOrder R W.c₆ < (6 : ℤ)) : W.IsMinimal R :=
  isMinimal_of_inv_lt R W (by norm_num) hc₆ fun C _ => by
    have h := (dvrOrder_invariants_nonneg_of_isIntegral R (C • W)).2.1
    rwa [dvrOrder_variableChange_c₆] at h

/-- Any two isomorphic minimal models of a curve over `K` have identical discriminant valuation. -/
theorem dvrOrder_Δ_eq_of_isMinimal {W W' : WeierstrassCurve K} [hW : WeierstrassCurve.IsMinimal R W]
    [hW' : WeierstrassCurve.IsMinimal R W'] {C : VariableChange K} (hC : C • W = W') :
    dvrOrder R W.Δ = dvrOrder R W'.Δ := by
  have h1 := ((isMinimal_iff_dvrOrder_le R W).mp hW).2 C (hC ▸ inferInstance)
  have h2 := ((isMinimal_iff_dvrOrder_le R W').mp hW').2 C⁻¹
    (by rw [← hC, inv_smul_smul]; exact inferInstance)
  rw [hC] at h1; rw [show C⁻¹ • W' = W by rw [← hC, inv_smul_smul]] at h2; exact le_antisymm h1 h2

/-- **Uniqueness of minimal Weierstrass models up to `Rˣ`-isomorphism** (Silverman VII.1.3(b)):
any `K`-variable change between two minimal elliptic curves descends uniquely to `VariableChange R`
(so `u ∈ Rˣ` and `r, s, t ∈ R`). -/
theorem existsUnique_variableChange_of_isMinimal {W W' : WeierstrassCurve K} [W.IsElliptic]
    [WeierstrassCurve.IsMinimal R W] [WeierstrassCurve.IsMinimal R W'] {C : VariableChange K}
    (hC : C • W = W') : ∃! CR : VariableChange R, CR.baseChange K = C := by
  have hΔeq := dvrOrder_Δ_eq_of_isMinimal R hC; have hΔne : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
  have hΔscale := intOrder_variableChange_Δ R C W hΔne
  have hintEq : intOrder R W.Δ = intOrder R W'.Δ := by
    have hΔne' : W'.Δ ≠ 0 := by
      rw [← hC, variableChange_Δ]; exact mul_ne_zero (pow_ne_zero 12 C.u⁻¹.ne_zero) hΔne
    rw [dvrOrder_eq_coe_intOrder R hΔne, dvrOrder_eq_coe_intOrder R hΔne'] at hΔeq
    exact WithTop.coe_injective hΔeq
  rw [hC, ← hintEq] at hΔscale
  have huOrd : dvrOrder R (C.u : K) = 0 := by
    dsimp only [uOrder] at hΔscale
    rw [dvrOrder_eq_coe_intOrder R C.u.ne_zero]; exact congrArg WithTop.some (by linarith)
  obtain ⟨u, hu⟩ := (dvrOrder_eq_zero_iff R).mp huOrd
  obtain ⟨CR, hCR⟩ := WeierstrassCurve.variableChange_integral_of_u_integral hC hu
  exact ⟨CR, hCR, fun CR' hCR' =>
    VariableChange.map_injective (IsFractionRing.injective R K) (hCR'.trans hCR.symm)⟩

private lemma uOrder_baseChange (CR : VariableChange R) : uOrder R (CR.baseChange K) = 0 := by
  have h : dvrOrder R ((CR.baseChange K).u : K) = 0 := (dvrOrder_eq_zero_iff R).mpr ⟨CR.u, rfl⟩
  rw [dvrOrder_eq_coe_intOrder R (CR.baseChange K).u.ne_zero] at h; exact WithTop.coe_injective h

/-- Applying an `R`-integral variable change preserves minimality. -/
theorem isMinimal_variableChange_baseChange_iff (CR : VariableChange R) (W : WeierstrassCurve K) :
    ((CR.baseChange K) • W).IsMinimal R ↔ W.IsMinimal R := by
  have hΔsame : dvrOrder R ((CR.baseChange K) • W).Δ = dvrOrder R W.Δ := by
    rw [dvrOrder_variableChange_Δ, uOrder_baseChange]; simp
  refine ⟨fun hmin => ?_, fun hmin => ?_⟩
  · rw [isMinimal_iff_dvrOrder_le] at hmin ⊢
    have hmul : (CR⁻¹).baseChange K * CR.baseChange K = 1 := by
      change VariableChange.mapHom (algebraMap R K) CR⁻¹ *
        VariableChange.mapHom (algebraMap R K) CR = 1
      rw [← map_mul, inv_mul_cancel, map_one]
    have hWint : W.IsIntegral R := by
      simpa [← mul_smul, hmul] using @isIntegral_variableChange_baseChange R _ K _ _ CR⁻¹ _ hmin.1
    refine ⟨hWint, fun C hC => ?_⟩; rw [← hΔsame]
    simpa [mul_smul] using hmin.2 (C * (CR.baseChange K)⁻¹) (by simpa [mul_smul] using hC)
  · rw [isMinimal_iff_dvrOrder_le] at hmin ⊢
    refine ⟨@isIntegral_variableChange_baseChange R _ K _ _ CR _ hmin.1, fun C hC => ?_⟩
    rw [hΔsame]; simpa [mul_smul] using hmin.2 (C * CR.baseChange K) (by simpa [mul_smul] using hC)

/-- An `R`-integral variable change preserves `dvrOrder` of `c₄`, `c₆`, and `Δ`. -/
theorem dvrOrder_invariants_variableChange_baseChange (CR : VariableChange R)
    (W : WeierstrassCurve K) :
    dvrOrder R ((CR.baseChange K) • W).c₄ = dvrOrder R W.c₄ ∧
      dvrOrder R ((CR.baseChange K) • W).c₆ = dvrOrder R W.c₆ ∧
      dvrOrder R ((CR.baseChange K) • W).Δ = dvrOrder R W.Δ := by
  have hu0 := uOrder_baseChange R (K := K) CR
  exact ⟨by rw [dvrOrder_variableChange_c₄, hu0]; simp,
    by rw [dvrOrder_variableChange_c₆, hu0]; simp,
    by rw [dvrOrder_variableChange_Δ, hu0]; simp⟩

/-- An `R`-integral variable change induces the reduced `k`-variable change on `W.reduction R`. -/
theorem reduction_variableChange_baseChange (CR : VariableChange R) (W : WeierstrassCurve K)
    [W.IsMinimal R] [((CR.baseChange K) • W).IsMinimal R] :
    ((CR.baseChange K) • W).reduction R = (CR.map (IsLocalRing.residue R)) • (W.reduction R) := by
  simp only [WeierstrassCurve.reduction, WeierstrassCurve.map_variableChange]; congr 1
  apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
  have h1 : (((CR.baseChange K) • W).integralModel R).map (algebraMap R K) =
      (CR.baseChange K) • W := WeierstrassCurve.baseChange_integralModel_eq R _
  have h2 : (CR • W.integralModel R).map (algebraMap R K) = (CR.baseChange K) • W := by
    rw [← WeierstrassCurve.map_variableChange, ← VariableChange.baseChange,
      ← WeierstrassCurve.baseChange, WeierstrassCurve.baseChange_integralModel_eq]
  exact h1.trans h2.symm

/-- The minimal discriminant valuation `v(Δ_min) ∈ ℕ` of an elliptic curve over `K`. -/
@[expose] noncomputable def minimalDiscVal (W : WeierstrassCurve K) : ℕ :=
  natAddVal R ((W.minimal R).integralModel R).Δ

private lemma natAddVal_Δ_eq_of_isMinimal (W W' : WeierstrassCurve K)
    [WeierstrassCurve.IsElliptic W] [WeierstrassCurve.IsElliptic W']
    [WeierstrassCurve.IsMinimal R W] [WeierstrassCurve.IsMinimal R W']
    {C : VariableChange K} (hC : C • W = W') :
    natAddVal R (W.integralModel R).Δ = natAddVal R (W'.integralModel R).Δ := by
  have hne : ∀ (U : WeierstrassCurve K) [U.IsElliptic] [U.IsIntegral R],
      (U.integralModel R).Δ ≠ 0 := fun U hE _ h0 => by
    have h := U.integralModel_Δ_eq R; rw [h0, map_zero] at h; exact hE.isUnit.ne_zero h.symm
  have hEq := dvrOrder_Δ_eq_of_isMinimal R hC
  rw [← W.integralModel_Δ_eq R, ← W'.integralModel_Δ_eq R,
    dvrOrder_algebraMap_of_ne_zero R (hne W), dvrOrder_algebraMap_of_ne_zero R (hne W')] at hEq
  exact Int.ofNat.inj (WithTop.coe_injective hEq)

/-- On a minimal elliptic curve `W`, `minimalDiscVal R W = natAddVal R (W.integralModel R).Δ`. -/
theorem minimalDiscVal_eq_of_isMinimal (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal R] :
    minimalDiscVal R W = natAddVal R (W.integralModel R).Δ := by
  have _ : (W.minimal R).IsElliptic :=
    (inferInstance : ((W.exists_isMinimal R).choose • W).IsElliptic)
  exact (natAddVal_Δ_eq_of_isMinimal R W (W.minimal R) rfl).symm

/-- `minimalDiscVal R W` is invariant under every `K`-variable change `C`. -/
theorem minimalDiscVal_variableChange (C : VariableChange K) (W : WeierstrassCurve K)
    [W.IsElliptic] : minimalDiscVal R (C • W) = minimalDiscVal R W := by
  have h1 : (((C • W).exists_isMinimal R).choose * C * (W.exists_isMinimal R).choose⁻¹) •
      (W.minimal R) = (C • W).minimal R := by
    simp only [WeierstrassCurve.minimal, mul_smul, inv_smul_smul]
  have _ : (W.minimal R).IsElliptic :=
    (inferInstance : ((W.exists_isMinimal R).choose • W).IsElliptic)
  have _ : ((C • W).minimal R).IsElliptic :=
    (inferInstance : (((C • W).exists_isMinimal R).choose • (C • W)).IsElliptic)
  exact (natAddVal_Δ_eq_of_isMinimal R (W.minimal R) ((C • W).minimal R) h1).symm

end MinimalModels

/-! ### 4. Reduction Type Classification and Singular Fiber Geometry -/

section ReductionTypes

/-- Coarse reduction type of an elliptic curve over a DVR: good, multiplicative, or additive. -/
inductive ReductionType : Type
  | good | multiplicative | additive
  deriving DecidableEq

/-- Fine reduction type distinguishing split vs nonsplit multiplicative reduction. -/
inductive FineReductionType : Type
  | good | splitMultiplicative | nonsplitMultiplicative | additive
  deriving DecidableEq

/-- Forgets the split/nonsplit distinction on multiplicative reduction. -/
@[expose] def FineReductionType.toReductionType : FineReductionType → ReductionType
  | .good => .good
  | .splitMultiplicative => .multiplicative
  | .nonsplitMultiplicative => .multiplicative
  | .additive => .additive

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Coarse reduction type of `W` over `K`, computed on its minimal model. -/
@[expose] noncomputable def reductionType (W : WeierstrassCurve K) : ReductionType := by
  classical
  exact if dvrOrder R (W.minimal R).Δ = 0 then .good
    else if dvrOrder R (W.minimal R).c₄ = 0 then .multiplicative else .additive

/-- Fine reduction type of `W` over `K`, separating split and nonsplit multiplicative reduction. -/
@[expose] noncomputable def fineReductionType (W : WeierstrassCurve K) : FineReductionType := by
  classical
  exact if dvrOrder R (W.minimal R).Δ = 0 then .good
    else if (W.minimal R).HasSplitMultiplicativeReduction R then .splitMultiplicative
    else if dvrOrder R (W.minimal R).c₄ = 0 then .nonsplitMultiplicative else .additive

/-- Forgetting splitness on `fineReductionType` recovers `reductionType`. -/
theorem fineReductionType_toReductionType (W : WeierstrassCurve K) :
    (fineReductionType R W).toReductionType = reductionType R W := by
  classical
  unfold fineReductionType reductionType
  by_cases hΔ : dvrOrder R (W.minimal R).Δ = 0
  · simp [hΔ, FineReductionType.toReductionType]
  · by_cases hsplit : (W.minimal R).HasSplitMultiplicativeReduction R
    · have hc₄ := (dvrOrder_eq_zero_iff_val_eq_one R).mpr hsplit.multiplicativeReduction
      simp [hΔ, hsplit, hc₄, FineReductionType.toReductionType]
    · by_cases hc₄ : dvrOrder R (W.minimal R).c₄ = 0 <;>
        simp [hΔ, hsplit, hc₄, FineReductionType.toReductionType]

/-- Additive valuation characterization of good reduction. -/
theorem hasGoodReduction_iff_dvrOrder (W : WeierstrassCurve K) [hW : W.IsMinimal R] :
    W.HasGoodReduction R ↔ dvrOrder R W.Δ = 0 := by
  rw [WeierstrassCurve.hasGoodReduction_iff, dvrOrder_eq_zero_iff_val_eq_one]
  exact and_iff_right hW

/-- Additive valuation characterization of multiplicative reduction. -/
theorem hasMultiplicativeReduction_iff_dvrOrder (W : WeierstrassCurve K) [hW : W.IsMinimal R] :
    W.HasMultiplicativeReduction R ↔ 0 < dvrOrder R W.Δ ∧ dvrOrder R W.c₄ = 0 := by
  rw [WeierstrassCurve.hasMultiplicativeReduction_iff, dvrOrder_pos_iff_val_lt_one,
    dvrOrder_eq_zero_iff_val_eq_one]; exact and_iff_right hW

/-- Additive valuation characterization of additive reduction. -/
theorem hasAdditiveReduction_iff_dvrOrder (W : WeierstrassCurve K) [hW : W.IsMinimal R] :
    W.HasAdditiveReduction R ↔ 0 < dvrOrder R W.Δ ∧ 0 < dvrOrder R W.c₄ := by
  rw [WeierstrassCurve.hasAdditiveReduction_iff, dvrOrder_pos_iff_val_lt_one,
    dvrOrder_pos_iff_val_lt_one]; exact and_iff_right hW

/-- Any two isomorphic minimal elliptic curves have the same `dvrOrder R c₄` and `dvrOrder R c₆`. -/
theorem dvrOrder_c₄_c₆_eq_of_isMinimal {W W' : WeierstrassCurve K} [W.IsElliptic]
    [WeierstrassCurve.IsMinimal R W] [WeierstrassCurve.IsMinimal R W'] {C : VariableChange K}
    (hC : C • W = W') :
    dvrOrder R W.c₄ = dvrOrder R W'.c₄ ∧ dvrOrder R W.c₆ = dvrOrder R W'.c₆ := by
  obtain ⟨CR, hCR, _⟩ := existsUnique_variableChange_of_isMinimal R hC
  rw [← hC, ← hCR]; have h := dvrOrder_invariants_variableChange_baseChange R CR W
  exact ⟨h.1.symm, h.2.1.symm⟩

private lemma minimal_orders_eq (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal R] :
    dvrOrder R (W.minimal R).Δ = dvrOrder R W.Δ ∧
      dvrOrder R (W.minimal R).c₄ = dvrOrder R W.c₄ := by
  have hEq : (W.exists_isMinimal R).choose • W = W.minimal R := rfl
  exact ⟨(dvrOrder_Δ_eq_of_isMinimal R hEq).symm, (dvrOrder_c₄_c₆_eq_of_isMinimal R hEq).1.symm⟩

/-- `reductionType R W = .good` agrees with `W.HasGoodReduction R` on minimal models. -/
theorem reductionType_eq_good_iff (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal R] :
    reductionType R W = .good ↔ W.HasGoodReduction R := by
  classical
  obtain ⟨hΔ, _⟩ := minimal_orders_eq R W
  rw [hasGoodReduction_iff_dvrOrder, ← hΔ]; unfold reductionType; split_ifs with h1 h2 <;> simp [h1]

/-- `reductionType R W = .multiplicative` agrees with `W.HasMultiplicativeReduction R`. -/
theorem reductionType_eq_multiplicative_iff (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsMinimal R] : reductionType R W = .multiplicative ↔ W.HasMultiplicativeReduction R := by
  classical
  obtain ⟨hΔ, hc₄⟩ := minimal_orders_eq R W
  have hΔ0 := (dvrOrder_invariants_nonneg_of_isIntegral R (W.minimal R)).2.2
  rw [hasMultiplicativeReduction_iff_dvrOrder, ← hΔ, ← hc₄]; unfold reductionType
  split_ifs with h1 h2
  · simp [h1]
  · simp [lt_of_le_of_ne hΔ0 (Ne.symm h1), h2]
  · simp [h2]

/-- `reductionType R W = .additive` agrees with `W.HasAdditiveReduction R`. -/
theorem reductionType_eq_additive_iff (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal R] :
    reductionType R W = .additive ↔ W.HasAdditiveReduction R := by
  classical
  obtain ⟨hΔ, hc₄⟩ := minimal_orders_eq R W
  obtain ⟨hc₄0, _, hΔ0⟩ := dvrOrder_invariants_nonneg_of_isIntegral R (W.minimal R)
  rw [hasAdditiveReduction_iff_dvrOrder, ← hΔ, ← hc₄]; unfold reductionType
  split_ifs with h1 h2
  · simp [h1]
  · simp [h2]
  · simp [lt_of_le_of_ne hΔ0 (Ne.symm h1), lt_of_le_of_ne hc₄0 (Ne.symm h2)]

/-- `reductionType R W` is invariant under every `K`-variable change `C`. -/
theorem reductionType_variableChange (C : VariableChange K) (W : WeierstrassCurve K)
    [W.IsElliptic] : reductionType R (C • W) = reductionType R W := by
  classical
  have h1 : (((C • W).exists_isMinimal R).choose * C * (W.exists_isMinimal R).choose⁻¹) •
      (W.minimal R) = (C • W).minimal R := by
    simp only [WeierstrassCurve.minimal, mul_smul, inv_smul_smul]
  have _ : (W.minimal R).IsElliptic :=
    (inferInstance : ((W.exists_isMinimal R).choose • W).IsElliptic)
  unfold reductionType
  rw [dvrOrder_Δ_eq_of_isMinimal R h1, (dvrOrder_c₄_c₆_eq_of_isMinimal R h1).1]

/-- Good reduction implies every affine point of the reduced cubic over `ResidueField R` is
nonsingular. -/
theorem nonsingular_reduction_of_hasGoodReduction (W : WeierstrassCurve K) [W.IsMinimal R]
    (hgood : W.HasGoodReduction R) {x y : ResidueField R}
    (heq : (W.reduction R).toAffine.Equation x y) :
    (W.reduction R).toAffine.Nonsingular x y := by
  have _ : (W.reduction R).IsElliptic :=
    (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction R).mp hgood
  exact (WeierstrassCurve.Affine.equation_iff_nonsingular (W := W.reduction R)).mp heq

section ResidueGeometry

variable {F : Type*} [Field F]

/-- The tangent-cone quadratic `T² + a₁ T - a₂ ∈ F[X]` at `(0, 0)` for a singular Weierstrass
curve over `F` (`a₃ = a₄ = a₆ = 0`). -/
@[expose]
noncomputable def tangentQuadratic (W : WeierstrassCurve F) : F[X] :=
  X ^ 2 + C W.a₁ * X - C W.a₂

/-- At a singular point `(0, 0)` (`a₃ = a₄ = a₆ = 0`), `Δ = 0`, `c₄ = b₂²`, and `c₆ = -b₂³`. -/
theorem invariants_of_singular_origin (W : WeierstrassCurve F)
    (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = 0) :
    W.Δ = 0 ∧ W.c₄ = W.b₂ ^ 2 ∧ W.c₆ = -W.b₂ ^ 3 :=
  ⟨by simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, ha₃, ha₄, ha₆],
   by simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ha₃, ha₄],
   by simp [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      ha₃, ha₄, ha₆]⟩

/-- In all characteristics, a Weierstrass curve over `F` singular at `(0, 0)` is nodal (separable
tangent quadratic `T² + a₁ T - a₂`) iff `c₄ ≠ 0`, and cuspidal iff `c₄ = 0`. -/
theorem separable_tangentQuadratic_iff_c₄_ne_zero (W : WeierstrassCurve F)
    (ha₃ : W.a₃ = 0) (ha₄ : W.a₄ = 0) (ha₆ : W.a₆ = 0) :
    (tangentQuadratic W).Separable ↔ W.c₄ ≠ 0 := by
  rw [(invariants_of_singular_origin W ha₃ ha₄ ha₆).2.1, ne_eq, sq_eq_zero_iff,
    WeierstrassCurve.b₂, Polynomial.Separable]
  have hdeg : (tangentQuadratic W).derivative = C (2 : F) * X + C W.a₁ := by
    unfold tangentQuadratic; simp [derivative_sub, derivative_add, derivative_pow, derivative_mul,
      derivative_C, derivative_X, C_ofNat]
  constructor
  · rintro ⟨p, q, hpq⟩ hb₂
    by_cases h2 : (2 : F) = 0
    · have ha₁ : W.a₁ = 0 := by
        have h4 : (4 : F) = 0 := by linear_combination 2 * h2
        rw [h4, zero_mul, add_zero, sq_eq_zero_iff] at hb₂; exact hb₂
      rw [hdeg, h2, ha₁, C_0, zero_mul, add_zero, mul_zero, add_zero] at hpq
      have hdegQ : (tangentQuadratic W).natDegree = 2 := by unfold tangentQuadratic; compute_degree!
      have hle := Polynomial.natDegree_le_of_dvd ⟨p, by rw [mul_comm, hpq]⟩ one_ne_zero
      simp [hdegQ] at hle
    · let r : F := -W.a₁ / 2
      have hrootQ : (tangentQuadratic W).eval r = 0 := by
        unfold tangentQuadratic
        simp only [eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X, r]
        field_simp [h2]; linear_combination -hb₂
      have hrootD : (tangentQuadratic W).derivative.eval r = 0 := by
        rw [hdeg]; simp only [eval_add, eval_mul, eval_C, eval_X, r]; field_simp [h2]; ring
      have hev := congrArg (Polynomial.eval r) hpq
      simp only [eval_add, eval_mul, eval_one, hrootQ, hrootD, mul_zero, add_zero] at hev
      exact zero_ne_one hev
  · intro hb₂
    by_cases h2 : (2 : F) = 0
    · have ha₁ : W.a₁ ≠ 0 := fun h0 => hb₂ (by linear_combination 2 * W.a₂ * h2 + W.a₁ * h0)
      refine ⟨0, C W.a₁⁻¹, ?_⟩
      rw [hdeg, h2, C_0, zero_mul, zero_add, zero_mul, zero_add, ← C_mul,
        inv_mul_cancel₀ ha₁, C_1]
    · let b : F := W.a₁ ^ 2 + 4 * W.a₂
      refine ⟨C (-(4 / b)), C (2 / b) * X + C (W.a₁ / b), ?_⟩
      rw [hdeg]; unfold tangentQuadratic
      have hc2 : -(4 / b) + (2 / b) * 2 = 0 := by field_simp [hb₂]; ring
      have hc1 : -(4 / b) * W.a₁ + (2 / b) * W.a₁ + (W.a₁ / b) * 2 = 0 := by field_simp [hb₂]; ring
      have hc0 : -(-(4 / b) * W.a₂) + (W.a₁ / b) * W.a₁ = 1 := by
        dsimp only [b]; field_simp [hb₂]; ring
      calc C (-(4 / b)) * (X ^ 2 + C W.a₁ * X - C W.a₂) +
            (C (2 / b) * X + C (W.a₁ / b)) * (C 2 * X + C W.a₁)
          = C (-(4 / b) + (2 / b) * 2) * X ^ 2 +
            C (-(4 / b) * W.a₁ + (2 / b) * W.a₁ + (W.a₁ / b) * 2) * X +
            C (-(-(4 / b) * W.a₂) + (W.a₁ / b) * W.a₁) := by
              simp only [map_add, map_mul, map_neg]; ring
        _ = 1 := by rw [hc2, hc1, hc0, C_0, C_1]; ring

/-- When `char F ≠ 2, 3`, any singular Weierstrass curve (`W.Δ = 0`) has an explicit `F`-rational
singular point `(x₀, y₀)`. -/
theorem exists_singular_point_of_Δ_eq_zero (W : WeierstrassCurve F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hΔ : W.Δ = 0) :
    ∃ x y : F, W.toAffine.Equation x y ∧ ¬W.toAffine.Nonsingular x y := by
  classical
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have h12 : (12 : F) ≠ 0 := by rw [show (12 : F) = 4 * 3 by norm_num]; exact mul_ne_zero h4 h3
  have h24 : (24 : F) ≠ 0 := by rw [show (24 : F) = 2 * 12 by norm_num]; exact mul_ne_zero h2 h12
  have h216 : (216 : F) ≠ 0 := by
    rw [show (216 : F) = 2 ^ 3 * 3 ^ 3 by norm_num]
    exact mul_ne_zero (pow_ne_zero 3 h2) (pow_ne_zero 3 h3)
  have hc_rel : W.c₄ ^ 3 = W.c₆ ^ 2 := by
    have h := W.c_relation; rw [hΔ, mul_zero] at h; linear_combination -h
  let b₂' : F := if W.c₄ = 0 then 0 else -W.c₆ / W.c₄
  have hb₂'sq : b₂' ^ 2 = W.c₄ := by
    by_cases hc₄ : W.c₄ = 0 <;> simp only [b₂', hc₄, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    field_simp [hc₄]; linear_combination -hc_rel
  have hb₂'cube : -b₂' ^ 3 = W.c₆ := by
    by_cases hc₄ : W.c₄ = 0
    · have hc₆ : W.c₆ = 0 := by
        rw [hc₄, zero_pow (by decide : 3 ≠ 0)] at hc_rel; exact sq_eq_zero_iff.mp hc_rel.symm
      simp [b₂', hc₄, hc₆]
    · simp only [b₂', hc₄, ↓reduceIte]; field_simp [hc₄]; linear_combination -W.c₆ * hc_rel
  let x₀ : F := (b₂' - W.b₂) / 12; let y₀ : F := -(W.a₁ * x₀ + W.a₃) / 2
  let C : VariableChange F := ⟨1, x₀, -W.a₁ / 2, -(W.a₃ + x₀ * W.a₁) / 2⟩
  have ha₁' : (C • W).a₁ = 0 := by
    simp only [variableChange_a₁, C, inv_one, Units.val_one, one_mul]; field_simp [h2]; ring
  have ha₃' : (C • W).a₃ = 0 := by
    simp only [variableChange_a₃, C, inv_one, Units.val_one, one_pow, one_mul]
    field_simp [h2]; ring
  have hb₂_eq : (C • W).b₂ = b₂' := by
    simp only [variableChange_b₂, C, x₀, inv_one, Units.val_one, one_pow, one_mul]
    field_simp [h12]; ring
  have hb₄' : (C • W).b₄ = 0 := by
    have heq : (C • W).c₄ = W.c₄ := by simpa [C] using variableChange_c₄ W C
    rw [WeierstrassCurve.c₄, hb₂_eq, hb₂'sq] at heq
    exact (mul_eq_zero.mp (by linear_combination -heq : 24 * (C • W).b₄ = 0)).resolve_left h24
  have hb₆' : (C • W).b₆ = 0 := by
    have heq : (C • W).c₆ = W.c₆ := by simpa [C] using variableChange_c₆ W C
    rw [WeierstrassCurve.c₆, hb₂_eq, hb₄', hb₂'cube, mul_zero, add_zero] at heq
    exact (mul_eq_zero.mp (by linear_combination -heq : 216 * (C • W).b₆ = 0)).resolve_left h216
  have ha₄' : (C • W).a₄ = 0 :=
    (mul_eq_zero.mp (by simpa [WeierstrassCurve.b₄, ha₁', ha₃'] using hb₄')).resolve_left h2
  have ha₆' : (C • W).a₆ = 0 :=
    (mul_eq_zero.mp (by simpa [WeierstrassCurve.b₆, ha₃'] using hb₆')).resolve_left h4
  have hT : VariableChange.mk 1 x₀ 0 y₀ • W = VariableChange.mk 1 0 (W.a₁ / 2) 0 • (C • W) := by
    rw [← mul_smul]; congr 1
    ext <;> simp only [VariableChange.mul_def, C, y₀, one_mul, mul_one, one_pow,
      Units.val_one, add_zero, zero_mul, zero_add] <;> field_simp [h2] <;> ring
  exact ⟨x₀, y₀, by
      rw [Affine.equation_iff_variableChange, Affine.equation_zero, hT, variableChange_a₆,
        ha₁', ha₃', ha₄', ha₆']; simp,
    by rw [Affine.nonsingular_iff_variableChange, Affine.nonsingular_zero, hT, variableChange_a₃,
        variableChange_a₄, ha₁', ha₃', ha₄']; simp⟩

end ResidueGeometry

/-- Over a DVR with residue characteristic `≠ 2, 3`, a minimal Weierstrass curve has good reduction
if and only if its reduced cubic over `ResidueField R` is smooth. -/
theorem hasGoodReduction_iff_smooth_of_char_ne_two_three (W : WeierstrassCurve K) [W.IsMinimal R]
    (h2 : (2 : ResidueField R) ≠ 0) (h3 : (3 : ResidueField R) ≠ 0) :
    W.HasGoodReduction R ↔
      ∀ x y : ResidueField R,
        (W.reduction R).toAffine.Equation x y → (W.reduction R).toAffine.Nonsingular x y := by
  constructor
  · intro hgood _ _ heq; exact nonsingular_reduction_of_hasGoodReduction R W hgood heq
  · intro hsmooth
    rw [WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction,
      WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
    intro hΔ0
    obtain ⟨x, y, heq, hns⟩ := exists_singular_point_of_Δ_eq_zero (W.reduction R) h2 h3 hΔ0
    exact hns (hsmooth x y heq)

/-- **Split multiplicative criterion in `char k ≠ 2`**: a minimal model with multiplicative
reduction has split multiplicative reduction iff `-c₆ / c₄` is a square in `ResidueField R`. -/
theorem hasSplitMultiplicativeReduction_iff_isSquare (W : WeierstrassCurve K)
    [hM : W.HasMultiplicativeReduction R] (h2 : (2 : ResidueField R) ≠ 0) :
    W.HasSplitMultiplicativeReduction R ↔ IsSquare (-(W.reduction R).c₆ / (W.reduction R).c₄) := by
  set I := W.integralModel R; set Wbar := W.reduction R
  have hc₄_ne : Wbar.c₄ ≠ 0 := by
    have hnot : I.c₄ ∉ IsLocalRing.maximalIdeal R :=
      (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K)
        (IsDiscreteValuationRing.maximalIdeal R)).mp
        (by rw [W.integralModel_c₄_eq R]; exact hM.multiplicativeReduction)
    simpa [Wbar, WeierstrassCurve.reduction, WeierstrassCurve.map_c₄,
      IsLocalRing.residue_eq_zero_iff] using hnot
  set P : (ResidueField R)[X] := C Wbar.c₄ * X ^ 2 + C (Wbar.a₁ * Wbar.c₄) * X -
      C (54 * Wbar.b₆ - 3 * Wbar.b₂ * Wbar.b₄ + Wbar.a₂ * Wbar.c₄)
  have hP : Polynomial.map (algebraMap R (ResidueField R))
      (C I.c₄ * X ^ 2 + C (I.a₁ * I.c₄) * X -
        C (54 * I.b₆ - 3 * I.b₂ * I.b₄ + I.a₂ * I.c₄)) = P := by
    have hEq : (algebraMap R (ResidueField R)) = IsLocalRing.residue R := rfl
    dsimp only [P]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, map_sub, map_add, map_mul, map_ofNat, hEq, Wbar,
      WeierstrassCurve.reduction, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
      WeierstrassCurve.map_c₄, Polynomial.map_ofNat]; rfl
  have hdisc : (Wbar.a₁ * Wbar.c₄) ^ 2 +
      4 * Wbar.c₄ * (54 * Wbar.b₆ - 3 * Wbar.b₂ * Wbar.b₄ + Wbar.a₂ * Wbar.c₄) =
      -Wbar.c₄ * Wbar.c₆ := by simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, b₂]; ring
  have hdegP : P.natDegree = 2 := by dsimp only [P]; compute_degree!
  rw [WeierstrassCurve.hasSplitMultiplicativeReduction_iff]
  constructor
  · rintro ⟨_, hsplits⟩
    change (Polynomial.map (algebraMap R (ResidueField R)) _).Splits at hsplits; rw [hP] at hsplits
    have hcard : P.roots.card = 2 := by
      rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, hdegP]
    obtain ⟨t, ht⟩ := Multiset.exists_mem_of_ne_zero (s := P.roots)
      (fun h0 => by rw [h0] at hcard; simp at hcard)
    have hroot : P.eval t = 0 :=
      (Polynomial.mem_roots (fun h0 => by rw [h0] at hdegP; simp at hdegP)).mp ht
    have hsq : (2 * Wbar.c₄ * t + Wbar.a₁ * Wbar.c₄) ^ 2 = -Wbar.c₄ * Wbar.c₆ := by
      have hev : 4 * Wbar.c₄ * P.eval t =
          (2 * Wbar.c₄ * t + Wbar.a₁ * Wbar.c₄) ^ 2 + Wbar.c₄ * Wbar.c₆ := by
        dsimp only [P]; simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
        linear_combination -hdisc
      rw [hroot, mul_zero] at hev; linear_combination -hev
    exact ⟨(2 * Wbar.c₄ * t + Wbar.a₁ * Wbar.c₄) / Wbar.c₄, by
      rw [← sq, div_pow, hsq]; field_simp [hc₄_ne]⟩
  · rintro ⟨s, hs⟩
    refine ⟨hM, ?_⟩; rw [hP]
    let t₁ : ResidueField R := (s - Wbar.a₁) / 2; let t₂ : ResidueField R := (-s - Wbar.a₁) / 2
    have h4c : 4 * Wbar.c₄ ≠ 0 := mul_ne_zero
      (by rw [show (4 : ResidueField R) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2) hc₄_ne
    have hs2 : s ^ 2 * Wbar.c₄ = -Wbar.c₆ := by rw [sq, ← hs, div_mul_cancel₀ _ hc₄_ne]
    have hc1 : -(Wbar.c₄ * (t₁ + t₂)) = Wbar.a₁ * Wbar.c₄ := by
      dsimp [t₁, t₂]; field_simp [h2]; ring
    have hc0 : Wbar.c₄ * (t₁ * t₂) =
        -(54 * Wbar.b₆ - 3 * Wbar.b₂ * Wbar.b₄ + Wbar.a₂ * Wbar.c₄) := by
      apply mul_left_cancel₀ h4c
      rw [show 4 * Wbar.c₄ * (Wbar.c₄ * (t₁ * t₂)) =
        (Wbar.a₁ * Wbar.c₄) ^ 2 - Wbar.c₄ * (s ^ 2 * Wbar.c₄) by
          dsimp [t₁, t₂]; field_simp [h2]; ring, hs2]
      linear_combination hdisc
    have hfact : P = C Wbar.c₄ * ((X - C t₁) * (X - C t₂)) := by
      calc P = C Wbar.c₄ * X ^ 2 + C (-(Wbar.c₄ * (t₁ + t₂))) * X + C (Wbar.c₄ * (t₁ * t₂)) := by
              rw [hc1, hc0]; dsimp only [P]; simp only [map_neg]; ring
        _ = C Wbar.c₄ * ((X - C t₁) * (X - C t₂)) := by simp only [map_neg, map_mul, map_add]; ring
    rw [hfact]
    exact (Polynomial.Splits.C Wbar.c₄).mul
      ((Polynomial.Splits.X_sub_C t₁).mul (Polynomial.Splits.X_sub_C t₂))

end ReductionTypes

/-! ### 5. Potential Good Reduction, Ramified Extensions, and `j`-Invariant Criterion -/

section PotentialGoodReduction

/-- A field extension `K →+* K'` of DVR fraction fields has ramification index `e ≥ 1` if
`dvrOrder R' (f x) = e • dvrOrder R x` for all `x ∈ K`. -/
@[expose] def IsRamifiedExtension {R R' : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    {K K' : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    [Field K'] [Algebra R' K'] [IsFractionRing R' K'] (f : K →+* K') (e : ℕ) : Prop :=
  1 ≤ e ∧ ∀ x : K, dvrOrder R' (f x) = e • dvrOrder R x

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Silverman VII.5.5 (`j`-invariant integrality criterion)**: `v(j) ≥ 0 ↔ v(Δ) ≤ 3 v(c₄)`. -/
theorem dvrOrder_j_nonneg_iff (W : WeierstrassCurve K) [W.IsElliptic] :
    0 ≤ dvrOrder R W.j ↔ dvrOrder R W.Δ ≤ 3 • dvrOrder R W.c₄ := by
  have h := dvrOrder_j_add_Δ R W
  rw [dvrOrder_eq_coe_intOrder R W.isUnit_Δ.ne_zero] at h ⊢
  cases hj : dvrOrder R W.j with
  | top => rw [hj, WithTop.top_add] at h; rw [← h]; exact ⟨fun _ => le_top, fun _ => le_top⟩
  | coe _ =>
    rw [hj, ← WithTop.coe_add] at h
    rw [← h, ← WithTop.coe_zero, WithTop.coe_le_coe, WithTop.coe_le_coe]
    constructor <;> intro hle <;> linarith

/-- Strict negative `j`-valuation characterization: `v(j) < 0 ↔ 3 v(c₄) < v(Δ)`. -/
theorem dvrOrder_j_neg_iff (W : WeierstrassCurve K) [W.IsElliptic] :
    dvrOrder R W.j < 0 ↔ 3 • dvrOrder R W.c₄ < dvrOrder R W.Δ := by
  rw [← not_le, ← not_le, dvrOrder_j_nonneg_iff]

/-- Good reduction always forces an integral `j`-invariant (`v(j) ≥ 0`). -/
theorem dvrOrder_j_nonneg_of_good (W : WeierstrassCurve K) [W.IsElliptic] [W.IsMinimal R]
    (hgood : W.HasGoodReduction R) : 0 ≤ dvrOrder R W.j := by
  rw [dvrOrder_j_nonneg_iff, (hasGoodReduction_iff_dvrOrder R W).mp hgood]
  calc (0 : WithTop ℤ) = 3 • (0 : WithTop ℤ) := by simp
    _ ≤ 3 • dvrOrder R W.c₄ :=
      nsmul_le_nsmul_right (dvrOrder_invariants_nonneg_of_isIntegral R W).1 3

/-- Multiplicative reduction yields `v(j) = -v(Δ) < 0`. -/
theorem dvrOrder_j_eq_neg_Δ_of_multiplicative (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsMinimal R] (hmult : W.HasMultiplicativeReduction R) :
    dvrOrder R W.j = (-intOrder R W.Δ : ℤ) ∧ dvrOrder R W.j < 0 := by
  obtain ⟨hΔpos, hc₄zero⟩ := (hasMultiplicativeReduction_iff_dvrOrder R W).mp hmult
  have hc₄ne : W.c₄ ≠ 0 := fun h0 => by
    rw [h0, dvrOrder_zero] at hc₄zero; exact WithTop.top_ne_zero hc₄zero
  have hjne : W.j ≠ 0 := by rwa [ne_eq, WeierstrassCurve.j_eq_zero_iff]
  have hint_c₄ : intOrder R W.c₄ = 0 := by
    rw [dvrOrder_eq_coe_intOrder R hc₄ne] at hc₄zero; exact WithTop.coe_injective hc₄zero
  have hint_j : intOrder R W.j = -intOrder R W.Δ := by
    rw [intOrder_j_eq_of_c₄_ne_zero R W hc₄ne, hint_c₄]; ring
  rw [dvrOrder_eq_coe_intOrder R hjne, hint_j]
  refine ⟨rfl, ?_⟩
  rw [dvrOrder_eq_coe_intOrder R W.isUnit_Δ.ne_zero, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    at hΔpos
  rw [← WithTop.coe_zero, WithTop.coe_lt_coe]; linarith

/-- For a semistable minimal model, `v(j) < 0` iff `v(c₄) = 0 < v(Δ)` (multiplicative). -/
theorem dvrOrder_j_neg_iff_multiplicative_of_semistable (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsMinimal R] (hsemi : W.HasGoodReduction R ∨ W.HasMultiplicativeReduction R) :
    dvrOrder R W.j < 0 ↔ dvrOrder R W.c₄ = 0 ∧ 0 < dvrOrder R W.Δ := by
  constructor
  · intro hj
    rcases hsemi with hgood | hmult
    · exact (hj.not_ge (dvrOrder_j_nonneg_of_good R W hgood)).elim
    · exact ((hasMultiplicativeReduction_iff_dvrOrder R W).mp hmult).symm
  · rintro ⟨hc₄, hΔ⟩
    exact (dvrOrder_j_eq_neg_Δ_of_multiplicative R W
      ((hasMultiplicativeReduction_iff_dvrOrder R W).mpr ⟨hΔ, hc₄⟩)).2

private lemma dvrOrder_ramified_j {R' K' : Type*}
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    {f : K →+* K'} {e : ℕ} (hram : IsRamifiedExtension (R := R) (R' := R') f e)
    (W : WeierstrassCurve K) [W.IsElliptic] (C' : VariableChange K') [(W.map f).IsElliptic] :
    dvrOrder R' (C' • W.map f).j = e • dvrOrder R W.j := by
  rw [dvrOrder_variableChange_j, show (W.map f).j = f W.j by
    simp only [WeierstrassCurve.j, WeierstrassCurve.map_c₄, map_mul, map_pow,
      Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', WeierstrassCurve.map_Δ, map_inv₀], hram.2]

/-- Necessary direction of Silverman VII.5.5: acquiring good reduction over a ramified extension
forces `v(j) ≥ 0`. -/
theorem dvrOrder_j_nonneg_of_ramified_good {R' K' : Type*}
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    {f : K →+* K'} {e : ℕ} (hram : IsRamifiedExtension (R := R) (R' := R') f e)
    (W : WeierstrassCurve K) [W.IsElliptic]
    {C' : VariableChange K'} [hgood : (C' • W.map f).HasGoodReduction R'] :
    0 ≤ dvrOrder R W.j := by
  have _ : (W.map f).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]; exact W.isUnit_Δ.map f
  have hj' := dvrOrder_j_nonneg_of_good R' (C' • W.map f) hgood
  rw [dvrOrder_ramified_j R hram W C'] at hj'
  cases hj : dvrOrder R W.j with
  | top => exact le_top
  | coe _ =>
    rw [hj, nsmul_coe_withTop, ← WithTop.coe_zero, WithTop.coe_le_coe] at hj'
    have he : (0 : ℤ) < e := by exact_mod_cast hram.1
    rw [← WithTop.coe_zero, WithTop.coe_le_coe]; nlinarith [he]

/-- Necessary direction for potentially multiplicative reduction: acquiring multiplicative reduction
over a ramified extension forces `v(j) < 0`. -/
theorem dvrOrder_j_neg_of_ramified_multiplicative {R' K' : Type*}
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    {f : K →+* K'} {e : ℕ} (hram : IsRamifiedExtension (R := R) (R' := R') f e)
    (W : WeierstrassCurve K) [W.IsElliptic]
    {C' : VariableChange K'} [hmult : (C' • W.map f).HasMultiplicativeReduction R'] :
    dvrOrder R W.j < 0 := by
  have _ : (W.map f).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.map_Δ]; exact W.isUnit_Δ.map f
  have hj' := (dvrOrder_j_eq_neg_Δ_of_multiplicative R' (C' • W.map f) hmult).2
  rw [dvrOrder_ramified_j R hram W C'] at hj'
  cases hj : dvrOrder R W.j with
  | top => rw [hj, nsmul_top_withTop (by have := hram.1; omega)] at hj'; exact (not_top_lt hj').elim
  | coe _ =>
    rw [hj, nsmul_coe_withTop, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hj'
    have he : (0 : ℤ) < e := by exact_mod_cast hram.1
    rw [← WithTop.coe_zero, WithTop.coe_lt_coe]; nlinarith [he]

end PotentialGoodReduction

/-! ### 6. Short Weierstrass Normalization & Exact Minimality Criterion in `char k ≠ 2, 3` -/

section ShortWeierstrass

/-- Short Weierstrass curve `Y² = X³ + A X + B` over a commutative ring `R`. -/
@[expose] def shortWeierstrass {R : Type*} [CommRing R] (A B : R) : WeierstrassCurve R :=
  ⟨0, 0, 0, A, B⟩

/-- Quadratic twist `Y² = X³ + d² A X + d³ B` of a short Weierstrass curve by `d`. -/
@[expose] def quadTwistShort {R : Type*} [CommRing R] (d A B : R) : WeierstrassCurve R :=
  shortWeierstrass (d ^ 2 * A) (d ^ 3 * B)

/-- Unfolding lemma for `quadTwistShort` into `shortWeierstrass`. -/
@[simp] theorem quadTwistShort_eq {R : Type*} [CommRing R] (d A B : R) :
    quadTwistShort d A B = shortWeierstrass (d ^ 2 * A) (d ^ 3 * B) := rfl

/-- Every `shortWeierstrass A B` is in Mathlib's `WeierstrassCurve.IsShortNF`. -/
instance instIsShortNF_shortWeierstrass {R : Type*} [CommRing R] (A B : R) :
    (shortWeierstrass A B).IsShortNF := ⟨rfl, rfl, rfl⟩
/-- The `a₄` coefficient of `shortWeierstrass A B` is `A`. -/
@[simp] theorem shortWeierstrass_a₄ {R : Type*} [CommRing R] (A B : R) :
    (shortWeierstrass A B).a₄ = A := rfl
/-- The `a₆` coefficient of `shortWeierstrass A B` is `B`. -/
@[simp] theorem shortWeierstrass_a₆ {R : Type*} [CommRing R] (A B : R) :
    (shortWeierstrass A B).a₆ = B := rfl

/-- Mapping a short Weierstrass curve over a ring homomorphism maps `(A, B)`. -/
theorem shortWeierstrass_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A B : R) :
    (shortWeierstrass A B).map f = shortWeierstrass (f A) (f B) := by
  ext <;> simp [shortWeierstrass, WeierstrassCurve.map]

/-- Exact invariant formulas `c₄ = -48 A`, `c₆ = -864 B`, `Δ = -16 (4 A³ + 27 B²)`. -/
theorem shortWeierstrass_invariants {R : Type*} [CommRing R] (A B : R) :
    (shortWeierstrass A B).c₄ = -48 * A ∧ (shortWeierstrass A B).c₆ = -864 * B ∧
      (shortWeierstrass A B).Δ = -16 * (4 * A ^ 3 + 27 * B ^ 2) :=
  ⟨c₄_of_isShortNF _, c₆_of_isShortNF _, Δ_of_isShortNF _⟩

/-- Quadratic twist by `d` scales `(c₄, c₆, Δ)` by `(d², d³, d⁶)`. -/
theorem quadTwistShort_invariants {R : Type*} [CommRing R] (d A B : R) :
    (quadTwistShort d A B).c₄ = d ^ 2 * (shortWeierstrass A B).c₄ ∧
      (quadTwistShort d A B).c₆ = d ^ 3 * (shortWeierstrass A B).c₆ ∧
      (quadTwistShort d A B).Δ = d ^ 6 * (shortWeierstrass A B).Δ := by
  rcases shortWeierstrass_invariants (d ^ 2 * A) (d ^ 3 * B) with ⟨h1, h2, h3⟩
  rcases shortWeierstrass_invariants A B with ⟨g1, g2, g3⟩
  exact ⟨by unfold quadTwistShort; rw [h1, g1]; ring, by unfold quadTwistShort; rw [h2, g2]; ring,
    by unfold quadTwistShort; rw [h3, g3]; ring⟩

/-- When `2, 3 ∈ Rˣ`, the tame constants `4, 16, 27, -48, -864, -16, 1728` are units in `R`. -/
theorem isUnit_tame_constants (R : Type*) [CommRing R] (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) :
    IsUnit (4 : R) ∧ IsUnit (16 : R) ∧ IsUnit (27 : R) ∧
      IsUnit (-48 : R) ∧ IsUnit (-864 : R) ∧ IsUnit (-16 : R) ∧ IsUnit (1728 : R) := by
  have h16 : IsUnit (16 : R) := by rw [show (16 : R) = 2 ^ 4 by norm_num]; exact h2.pow 4
  exact ⟨by rw [show (4 : R) = 2 ^ 2 by norm_num]; exact h2.pow 2, h16,
    by rw [show (27 : R) = 3 ^ 3 by norm_num]; exact h3.pow 3,
    by rw [show (-48 : R) = -(2 ^ 4 * 3) by norm_num]; exact ((h2.pow 4).mul h3).neg,
    by rw [show (-864 : R) = -(2 ^ 5 * 3 ^ 3) by norm_num]; exact ((h2.pow 5).mul (h3.pow 3)).neg,
    h16.neg, by rw [show (1728 : R) = 2 ^ 6 * 3 ^ 3 by norm_num]; exact (h2.pow 6).mul (h3.pow 3)⟩

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Over a DVR `R`, `2, 3 ∈ Rˣ` iff `2, 3 ≠ 0` in `ResidueField R`. -/
theorem isUnit_two_three_iff_residue :
    (IsUnit (2 : R) ∧ IsUnit (3 : R)) ↔ ((2 : ResidueField R) ≠ 0 ∧ (3 : ResidueField R) ≠ 0) := by
  have h : ∀ n : ℕ, IsUnit (n : R) ↔ (n : ResidueField R) ≠ 0 := fun n => by
    rw [← map_natCast (IsLocalRing.residue R) n, ne_eq, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  simpa using and_congr (h 2) (h 3)

/-- Under `2, 3 ∈ Rˣ`, `addVal R` of `(c₄, c₆, Δ)` of `shortWeierstrass A B` matches `A`, `B`,
and `4 A³ + 27 B²`. -/
theorem addVal_shortWeierstrass_invariants (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R)) (A B : R) :
    addVal R (shortWeierstrass A B).c₄ = addVal R A ∧
      addVal R (shortWeierstrass A B).c₆ = addVal R B ∧
      addVal R (shortWeierstrass A B).Δ = addVal R (4 * A ^ 3 + 27 * B ^ 2) := by
  obtain ⟨_, _, _, h48, h864, hm16, _⟩ := isUnit_tame_constants R h2 h3
  obtain ⟨hc4, hc6, hD⟩ := shortWeierstrass_invariants A B
  exact ⟨by rw [hc4, addVal_mul, addVal_eq_zero_iff.mpr h48, zero_add],
    by rw [hc6, addVal_mul, addVal_eq_zero_iff.mpr h864, zero_add],
    by rw [hD, addVal_mul, addVal_eq_zero_iff.mpr hm16, zero_add]⟩

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- Every integral model over a DVR `R` with `2, 3 ∈ Rˣ` is `R`-isomorphic to an integral short
Weierstrass model `y² = x³ + A x + B`. -/
theorem exists_integral_shortWeierstrass (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (W : WeierstrassCurve K) [W.IsIntegral R] :
    ∃ (CR : VariableChange R) (A B : R), (CR.baseChange K) • W = (shortWeierstrass A B)⁄K := by
  let _ : Invertible (2 : R) := h2.invertible
  let _ : Invertible (3 : R) := h3.invertible
  let I := W.integralModel R; let CR : VariableChange R := I.toShortNF
  have hS : (CR • I).IsShortNF := I.toShortNF_spec
  refine ⟨CR, (CR • I).a₄, (CR • I).a₆, ?_⟩
  have hEq : CR • I = shortWeierstrass (CR • I).a₄ (CR • I).a₆ :=
    WeierstrassCurve.ext hS.a₁ hS.a₂ hS.a₃ rfl rfl
  change (CR.baseChange K) • W = (shortWeierstrass (CR • I).a₄ (CR • I).a₆).map (algebraMap R K)
  rw [← hEq, ← WeierstrassCurve.map_variableChange, ← VariableChange.baseChange]
  exact congrArg (CR.baseChange K • ·) (WeierstrassCurve.baseChange_integralModel_eq R W).symm

/-- **Exact Short Weierstrass Minimality Theorem (Silverman VII.1.1 / IV.9.4)**: over a DVR `R`
with `2, 3 ∈ Rˣ` and uniformizer `ϖ`, an elliptic curve `y² = x³ + A x + B` is minimal iff
`¬ (ϖ ^ 4 ∣ A ∧ ϖ ^ 6 ∣ B)`. -/
theorem shortWeierstrass_isMinimal_iff_not_dvd (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    {ϖ : R} (hϖ : Irreducible ϖ) (A B : R) [((shortWeierstrass A B)⁄K).IsElliptic] :
    ((shortWeierstrass A B)⁄K).IsMinimal R ↔ ¬(ϖ ^ 4 ∣ A ∧ ϖ ^ 6 ∣ B) := by
  set W : WeierstrassCurve K := (shortWeierstrass A B)⁄K
  have _ : W.IsIntegral R := isIntegral_baseChange_R R (shortWeierstrass A B)
  obtain ⟨hc₄, hc₆, _⟩ := addVal_shortWeierstrass_invariants R h2 h3 A B
  rw [pow_uniformizer_dvd_iff R hϖ 4 A, pow_uniformizer_dvd_iff R hϖ 6 B]
  constructor
  · intro hmin ⟨hA4, hB6⟩
    obtain ⟨A', hA'⟩ := (pow_uniformizer_dvd_iff R hϖ 4 A).mpr hA4
    obtain ⟨B', hB'⟩ := (pow_uniformizer_dvd_iff R hϖ 6 B).mpr hB6
    have hϖK : algebraMap R K ϖ ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff (algebraMap R K) (IsFractionRing.injective R K)]; exact hϖ.ne_zero
    let C : VariableChange K := ⟨Units.mk0 (algebraMap R K ϖ) hϖK, 0, 0, 0⟩
    have hCW : C • W = (shortWeierstrass A' B')⁄K := by
      ext <;> simp only [C, W, shortWeierstrass, variableChange_a₁, variableChange_a₂,
        variableChange_a₃, variableChange_a₄, variableChange_a₆, WeierstrassCurve.baseChange,
        WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, mul_zero, zero_mul, sub_zero, add_zero,
        zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0), Units.val_inv_eq_inv_val,
        Units.val_mk0, hA', hB', map_zero, map_mul, map_pow] <;> field_simp [hϖK]
    have hCWint : (C • W).IsIntegral R := hCW ▸ isIntegral_baseChange_R R (shortWeierstrass A' B')
    have hle := ((isMinimal_iff_dvrOrder_le R W).mp hmin).2 C hCWint
    have hΔne : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    have hscale := intOrder_variableChange_Δ R C W hΔne
    have hu1 : uOrder R C = 1 := intOrder_algebraMap_uniformizer R hϖ
    have hΔne' : (C • W).Δ ≠ 0 := by
      rw [variableChange_Δ]; exact mul_ne_zero (pow_ne_zero 12 C.u⁻¹.ne_zero) hΔne
    rw [dvrOrder_eq_coe_intOrder R hΔne, dvrOrder_eq_coe_intOrder R hΔne',
      WithTop.coe_le_coe] at hle; omega
  · intro hnot; rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with hA | hB
    · exact isMinimal_of_dvrOrder_c₄_lt_four R W (by
        rw [show W.c₄ = algebraMap R K (shortWeierstrass A B).c₄ by
          simp [W, WeierstrassCurve.baseChange]]
        exact (dvrOrder_algebraMap_lt_iff R (n := 4)).mpr (hc₄ ▸ hA))
    · exact isMinimal_of_dvrOrder_c₆_lt_six R W (by
        rw [show W.c₆ = algebraMap R K (shortWeierstrass A B).c₆ by
          simp [W, WeierstrassCurve.baseChange]]
        exact (dvrOrder_algebraMap_lt_iff R (n := 6)).mpr (hc₆ ▸ hB))

/-- Valuation form of the exact short Weierstrass minimality criterion in `char k ≠ 2, 3`. -/
theorem shortWeierstrass_isMinimal_iff_addVal (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (A B : R) [((shortWeierstrass A B)⁄K).IsElliptic] :
    ((shortWeierstrass A B)⁄K).IsMinimal R ↔
      IsDiscreteValuationRing.addVal R A < 4 ∨ IsDiscreteValuationRing.addVal R B < 6 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [shortWeierstrass_isMinimal_iff_not_dvd R h2 h3 hϖ A B,
    pow_uniformizer_dvd_iff R hϖ 4 A, pow_uniformizer_dvd_iff R hϖ 6 B,
    not_and_or, not_le, not_le]; rfl

private lemma dvrOrder_shortNF_invariants (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (Ws : WeierstrassCurve K) [Ws.IsShortNF] :
    dvrOrder R Ws.a₄ = dvrOrder R Ws.c₄ ∧
      dvrOrder R Ws.a₆ = dvrOrder R Ws.c₆ ∧ dvrOrder R (1728 : K) = 0 := by
  obtain ⟨_, _, _, h48, h864, _, h1728⟩ := isUnit_tame_constants R h2 h3
  have hunit : ∀ {r : R}, IsUnit r → dvrOrder R (algebraMap R K r) = 0 := fun hu => by
    rw [dvrOrder_algebraMap, IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu]; rfl
  exact ⟨by rw [c₄_of_isShortNF, dvrOrder_mul,
      show (-48 : K) = algebraMap R K (-48 : R) by rw [map_neg, map_ofNat], hunit h48, zero_add],
    by rw [c₆_of_isShortNF, dvrOrder_mul,
      show (-864 : K) = algebraMap R K (-864 : R) by rw [map_neg, map_ofNat], hunit h864, zero_add],
    by rw [show (1728 : K) = algebraMap R K (1728 : R) by rw [map_ofNat]]; exact hunit h1728⟩

private lemma exists_shortNF_same_Δ (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ Cs : VariableChange K, (Cs • W).IsShortNF ∧ intOrder R (Cs • W).Δ = intOrder R W.Δ := by
  let _ : Invertible (2 : K) :=
    (show IsUnit (2 : K) by rw [← map_ofNat (algebraMap R K) 2]; exact h2.map _).invertible
  let _ : Invertible (3 : K) :=
    (show IsUnit (3 : K) by rw [← map_ofNat (algebraMap R K) 3]; exact h3.map _).invertible
  refine ⟨W.toShortNF, W.toShortNF_spec, ?_⟩
  have h1 : W.toShortNF.u = 1 := by
    simp [WeierstrassCurve.toShortNF, WeierstrassCurve.toCharNeTwoNF, VariableChange.mul_def]
  have hu0 : uOrder R W.toShortNF = 0 := by
    have h0 : dvrOrder R (1 : K) = 0 := dvrOrder_one R
    rw [dvrOrder_eq_coe_intOrder R one_ne_zero] at h0
    simpa [uOrder, h1] using WithTop.coe_injective h0
  simpa [hu0] using intOrder_variableChange_Δ R W.toShortNF W W.isUnit_Δ.ne_zero

private lemma isIntegral_scale_shortNF {R' K' : Type*}
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    {f : K →+* K'} {e : ℕ} (hram : IsRamifiedExtension (R := R) (R' := R') f e)
    (Ws : WeierstrassCurve K) [Ws.IsShortNF] (k : ℤ)
    (hA : (0 : WithTop ℤ) ≤ e • dvrOrder R Ws.c₄ + ((-4 * k : ℤ) : WithTop ℤ))
    (hB : (0 : WithTop ℤ) ≤ e • dvrOrder R Ws.c₆ + ((-6 * k : ℤ) : WithTop ℤ)) :
    ∃ u' : K'ˣ, intOrder R' (u' : K') = k ∧
      (VariableChange.mk u' 0 0 0 • Ws.map f).IsIntegral R' := by
  obtain ⟨ϖ', hϖ'⟩ := IsDiscreteValuationRing.exists_irreducible R'
  have hϖ'K : algebraMap R' K' ϖ' ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff (algebraMap R' K') (IsFractionRing.injective R' K')]
    exact hϖ'.ne_zero
  let u' : K'ˣ := Units.mk0 (algebraMap R' K' ϖ' ^ k) (zpow_ne_zero k hϖ'K)
  have hu : intOrder R' (u' : K') = k := by
    simp only [u', Units.val_mk0, intOrder_zpow R' hϖ'K k,
      intOrder_algebraMap_uniformizer R' hϖ', mul_one]
  obtain ⟨hordA, hordB, _⟩ := dvrOrder_shortNF_invariants R h2 h3 Ws
  refine ⟨u', hu, (isIntegral_iff_dvrOrder_nonneg R' _).mpr ⟨by simp [variableChange_a₁],
    by simp [variableChange_a₂], by simp [variableChange_a₃], ?_, ?_⟩⟩
  · simp only [variableChange_a₄, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, a₁_of_isShortNF, a₂_of_isShortNF,
      a₃_of_isShortNF, map_zero, mul_zero, sub_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
    rw [dvrOrder_mul, add_comm, dvrOrder_unit_inv_pow R' u' 4, hu, hram.2, hordA]; exact hA
  · simp only [variableChange_a₆, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, a₁_of_isShortNF,
      a₂_of_isShortNF, a₃_of_isShortNF, map_zero, mul_zero, zero_mul, sub_zero, add_zero,
      zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0)]
    rw [dvrOrder_mul, add_comm, dvrOrder_unit_inv_pow R' u' 6, hu, hram.2, hordB]; exact hB

/-- **Sufficient direction of Silverman VII.5.5 in `char k ≠ 2, 3`**: if `0 ≤ v(j)`, then over
any ramified extension `(R', K')` of index `e ≥ 1` with `12 ∣ e v(Δ)`, `W` acquires good reduction.
-/
theorem exists_good_reduction_of_dvrOrder_j_nonneg {R' K' : Type*}
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    {f : K →+* K'} {e : ℕ} (hram : IsRamifiedExtension (R := R) (R' := R') f e)
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hj : 0 ≤ dvrOrder R W.j) (hdiv : (12 : ℤ) ∣ (e : ℤ) * intOrder R W.Δ) :
    ∃ C' : VariableChange K', (C' • W.map f).HasGoodReduction R' := by
  obtain ⟨Cs, _, hΔorderWs⟩ := exists_shortNF_same_Δ R h2 h3 W
  set Ws := Cs • W
  have hΔWs : Ws.Δ ≠ 0 := (inferInstance : Ws.IsElliptic).isUnit.ne_zero
  obtain ⟨k, hk⟩ := hdiv; rw [← hΔorderWs] at hk
  have hord_c₄_ge :=
    (dvrOrder_j_nonneg_iff R Ws).mp (by simpa [Ws, dvrOrder_variableChange_j] using hj)
  obtain ⟨_, _, h1728_ord⟩ := dvrOrder_shortNF_invariants R h2 h3 Ws
  have hord_c₆_ge : dvrOrder R Ws.Δ ≤ 2 • dvrOrder R Ws.c₆ := by
    have hstep := min_le_dvrOrder_add R (Ws.c₄ ^ 3) (-(1728 * Ws.Δ))
    rw [← show Ws.c₆ ^ 2 = Ws.c₄ ^ 3 + -(1728 * Ws.Δ) by linear_combination Ws.c_relation,
      dvrOrder_pow, dvrOrder_pow, dvrOrder_neg, dvrOrder_mul, h1728_ord, zero_add] at hstep
    exact (le_min hord_c₄_ge le_rfl).trans hstep
  have hbound : ∀ {w : WithTop ℤ} {c m : ℕ}, 0 < c → (c : ℤ) * m = 12 →
      dvrOrder R Ws.Δ ≤ c • w → (0 : WithTop ℤ) ≤ e • w + ((-(m : ℤ) * k : ℤ) : WithTop ℤ) := by
    intro w c m hc hcm hle
    cases w with
    | top => rw [nsmul_top_withTop (by have := hram.1; omega), WithTop.top_add]; exact le_top
    | coe v =>
      rw [dvrOrder_eq_coe_intOrder R hΔWs, nsmul_coe_withTop, WithTop.coe_le_coe] at hle
      rw [nsmul_coe_withTop, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe]
      have hc' : (0 : ℤ) < c := by exact_mod_cast hc
      have he0 : (0 : ℤ) ≤ e := by exact_mod_cast Nat.zero_le e
      have hmul : (c : ℤ) * ((e : ℤ) * v + -(m : ℤ) * k) =
          (e : ℤ) * ((c : ℤ) * v - intOrder R Ws.Δ) := by linear_combination -k * hcm + hk
      nlinarith [hc', he0]
  obtain ⟨u', hu', hInt'⟩ := isIntegral_scale_shortNF R h2 h3 hram Ws k
    (by simpa using hbound (c := 3) (m := 4) (by decide) (by norm_num) hord_c₄_ge)
    (by simpa using hbound (c := 2) (m := 6) (by decide) (by norm_num) hord_c₆_ge)
  let Cu' : VariableChange K' := ⟨u', 0, 0, 0⟩
  have hΔ'zero : dvrOrder R' (Cu' • Ws.map f).Δ = 0 := by
    rw [dvrOrder_variableChange_Δ, WeierstrassCurve.map_Δ, hram.2,
      dvrOrder_eq_coe_intOrder R hΔWs, nsmul_coe_withTop, ← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_eq_coe]; have : uOrder R' Cu' = k := hu'; linarith
  have hMin' := @isMinimal_of_dvrOrder_Δ_lt_twelve R' _ _ _ K' _ _ _ (Cu' • Ws.map f) hInt'
    (by rw [hΔ'zero]; norm_cast)
  refine ⟨Cu' * Cs.map f, ?_⟩; rw [mul_smul, WeierstrassCurve.map_variableChange]
  exact (@hasGoodReduction_iff_dvrOrder R' _ _ _ K' _ _ _ (Cu' • Ws.map f) hMin').mpr hΔ'zero

/-- **Potentially multiplicative reduction in `char k ≠ 2, 3`**: if `v(j) < 0`, then over any
ramified extension `(R', K')` of even ramification index `2 ∣ e`, `W` acquires multiplicative
reduction. -/
theorem exists_multiplicative_reduction_of_dvrOrder_j_neg {R' K' : Type*}
    [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    [Field K'] [Algebra R' K'] [IsFractionRing R' K']
    (h2 : IsUnit (2 : R)) (h3 : IsUnit (3 : R))
    {f : K →+* K'} {e : ℕ} (hram : IsRamifiedExtension (R := R) (R' := R') f e)
    (heven : 2 ∣ e) (W : WeierstrassCurve K) [W.IsElliptic] (hj : dvrOrder R W.j < 0) :
    ∃ C' : VariableChange K', (C' • W.map f).HasMultiplicativeReduction R' := by
  obtain ⟨Cs, _, _⟩ := exists_shortNF_same_Δ R h2 h3 W; set Ws := Cs • W
  have hΔWs : Ws.Δ ≠ 0 := (inferInstance : Ws.IsElliptic).isUnit.ne_zero
  have hlt := (dvrOrder_j_neg_iff R Ws).mp (by simpa [Ws, dvrOrder_variableChange_j] using hj)
  have hc₄ne : Ws.c₄ ≠ 0 := fun h0 => by
    rw [h0, dvrOrder_zero, nsmul_top_withTop (by decide : 3 ≠ 0)] at hlt; exact not_top_lt hlt
  obtain ⟨_, _, h1728_ord⟩ := dvrOrder_shortNF_invariants R h2 h3 Ws
  have hrel_ord : 2 • dvrOrder R Ws.c₆ = 3 • dvrOrder R Ws.c₄ := by
    have hlt' : dvrOrder R (Ws.c₄ ^ 3) < dvrOrder R (-(1728 * Ws.Δ)) := by
      rw [dvrOrder_pow, dvrOrder_neg, dvrOrder_mul, h1728_ord, zero_add]; exact hlt
    rw [← dvrOrder_pow, show Ws.c₆ ^ 2 = Ws.c₄ ^ 3 + -(1728 * Ws.Δ) by
      linear_combination Ws.c_relation, dvrOrder_add_eq_left R hlt', dvrOrder_pow]
  have hc₆ne : Ws.c₆ ≠ 0 := fun h0 => by
    rw [h0, dvrOrder_zero, nsmul_top_withTop (by decide : 2 ≠ 0),
      dvrOrder_eq_coe_intOrder R hc₄ne, nsmul_coe_withTop] at hrel_ord
    exact WithTop.top_ne_coe hrel_ord
  have h2c6 : 2 * intOrder R Ws.c₆ = 3 * intOrder R Ws.c₄ := by
    rw [dvrOrder_eq_coe_intOrder R hc₆ne, dvrOrder_eq_coe_intOrder R hc₄ne,
      nsmul_coe_withTop, nsmul_coe_withTop] at hrel_ord
    have h' := WithTop.coe_injective hrel_ord; push_cast at h'; exact h'
  obtain ⟨m, hm⟩ := heven; have hm_pos : (0 : ℤ) < m := by have := hram.1; omega
  have he2m : (e : ℤ) = 2 * (m : ℤ) := by exact_mod_cast hm
  obtain ⟨q, hq⟩ : (2 : ℤ) ∣ intOrder R Ws.c₄ := ⟨intOrder R Ws.c₆ - intOrder R Ws.c₄, by omega⟩
  have hc6q : intOrder R Ws.c₆ = 3 * q := by omega
  obtain ⟨u', hu', hInt'⟩ := isIntegral_scale_shortNF R h2 h3 hram Ws ((m : ℤ) * q)
    (by rw [dvrOrder_eq_coe_intOrder R hc₄ne, nsmul_coe_withTop, ← WithTop.coe_add,
      ← WithTop.coe_zero, WithTop.coe_le_coe, he2m, hq]; linarith)
    (by rw [dvrOrder_eq_coe_intOrder R hc₆ne, nsmul_coe_withTop, ← WithTop.coe_add,
      ← WithTop.coe_zero, WithTop.coe_le_coe, he2m, hc6q]; linarith)
  let Cu' : VariableChange K' := ⟨u', 0, 0, 0⟩
  have hc₄'zero : dvrOrder R' (Cu' • Ws.map f).c₄ = 0 := by
    rw [dvrOrder_variableChange_c₄, WeierstrassCurve.map_c₄, hram.2,
      dvrOrder_eq_coe_intOrder R hc₄ne, nsmul_coe_withTop, ← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_eq_coe, he2m, hq]; have : uOrder R' Cu' = (m : ℤ) * q := hu'; rw [this]; ring
  have hΔ'pos : 0 < dvrOrder R' (Cu' • Ws.map f).Δ := by
    rw [dvrOrder_variableChange_Δ, WeierstrassCurve.map_Δ, hram.2, dvrOrder_eq_coe_intOrder R hΔWs,
      nsmul_coe_withTop, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_lt_coe, he2m]
    rw [dvrOrder_eq_coe_intOrder R hc₄ne, dvrOrder_eq_coe_intOrder R hΔWs,
      nsmul_coe_withTop, WithTop.coe_lt_coe] at hlt; push_cast at hlt
    have : uOrder R' Cu' = (m : ℤ) * q := hu'; rw [this]; nlinarith
  have hMin' := @isMinimal_of_dvrOrder_c₄_lt_four R' _ _ _ K' _ _ _ (Cu' • Ws.map f) hInt'
    (by rw [hc₄'zero]; norm_cast)
  refine ⟨Cu' * Cs.map f, ?_⟩; rw [mul_smul, WeierstrassCurve.map_variableChange]
  exact (@hasMultiplicativeReduction_iff_dvrOrder R' _ _ _ K' _ _ _ (Cu' • Ws.map f) hMin').mpr
    ⟨hΔ'pos, hc₄'zero⟩

end ShortWeierstrass

/-! ### 7. Concrete Specialization to `ℤ_[p]` and `ℚ_[p]` -/

section PadicSpecialization

variable (p : ℕ) [hp : Fact p.Prime]

/-- On `ℤ_[p]`, `addVal` of a nonzero element coincides with `PadicInt.valuation`. -/
theorem addVal_padicInt_eq_valuation {x : ℤ_[p]} (hx : x ≠ 0) :
    IsDiscreteValuationRing.addVal ℤ_[p] x = x.valuation :=
  IsDiscreteValuationRing.addVal_def x (PadicInt.unitCoeff hx) PadicInt.irreducible_p
    x.valuation (PadicInt.unitCoeff_spec hx)

/-- On `ℤ_[p]`, `addVal` of a nonzero integer `z : ℤ` equals `padicValInt p z`. -/
theorem addVal_padicInt_intCast {z : ℤ} (hz : z ≠ 0) :
    IsDiscreteValuationRing.addVal ℤ_[p] (z : ℤ_[p]) = (padicValInt p z : ℕ∞) := by
  rw [addVal_padicInt_eq_valuation p (fun h0 => hz ((PadicInt.intCast_eq z 0).mp h0))]
  have hval : ((z : ℤ_[p]).valuation : ℤ) = padicValInt p z := by
    rw [← PadicInt.valuation_coe, PadicInt.coe_intCast, Padic.valuation_intCast]
  exact_mod_cast hval

/-- On `ℤ_[p]`, `natAddVal` of a nonzero integer `z : ℤ` equals `padicValInt p z`. -/
theorem natAddVal_padicInt_intCast {z : ℤ} (hz : z ≠ 0) :
    natAddVal ℤ_[p] (z : ℤ_[p]) = padicValInt p z := by
  have h := addVal_eq_coe_natAddVal ℤ_[p] (fun h0 => hz ((PadicInt.intCast_eq z 0).mp h0))
  rw [addVal_padicInt_intCast p hz] at h; exact (Nat.cast_inj.mp h).symm

/-- An integer `z : ℤ` is a unit in `ℤ_[p]` if and only if `p ∤ z`. -/
theorem isUnit_intCast_padicInt_iff {z : ℤ} : IsUnit (z : ℤ_[p]) ↔ ¬((p : ℤ) ∣ z) := by
  rw [← PadicInt.norm_int_lt_one_iff_dvd, ← PadicInt.mem_nonunits, mem_nonunits_iff, not_not]

/-- `2` is a unit in `ℤ_[p]` for every prime `p ≠ 2`. -/
theorem isUnit_two_padicInt (hp2 : p ≠ 2) : IsUnit (2 : ℤ_[p]) :=
  (isUnit_intCast_padicInt_iff p (z := 2)).mpr fun hdvd => by
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) (Int.ofNat_dvd.mp hdvd)
    have hge : 2 ≤ p := hp.out.two_le; omega

/-- `3` is a unit in `ℤ_[p]` for every prime `p ≠ 3`. -/
theorem isUnit_three_padicInt (hp3 : p ≠ 3) : IsUnit (3 : ℤ_[p]) :=
  (isUnit_intCast_padicInt_iff p (z := 3)).mpr fun hdvd =>
    ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp (Int.ofNat_dvd.mp hdvd)).elim hp.out.ne_one hp3

end PadicSpecialization

end PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction
